#!/usr/bin/env python3
"""Search for a regular pentagon dissection with lambda=l+m*t, t=(sqrt(5)-1)/2.

Save pentagon_verify.py in this directory. Install numpy and z3-solver or
use NumPy and a system libz3. Run, for example,

    python pentagon_search.py -1 3 9
    python pentagon_search.py 0 2 9 --output candidate.json

The first two integers encode lambda. The third is a finite depth for the
line arrangement. Failure at any depth is inconclusive. All floating-point
proposals are independently checked over the exact ring before output.
Optional JSON fields are [l, m, B, cells], as for pentagon_verify.verify.
"""
import argparse
import cmath
import collections
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import numpy as np
from pentagon_verify import add, sub, mul, rot, delta, sign, verify

t = (math.sqrt(5)-1)/2
xi = cmath.exp(2j*math.pi/5)
r = xi*xi
EPS = 1e-8
zero = (0,0)

def value(x):
    return float(x[0]) + t*float(x[1])

def height(i, k, p):
    """In the rotated coordinates u+v*xi, use v or -2u-tv as a line coordinate."""
    a,b,c,d = rot(p,-k)
    return sub((-2*a,-2*b),mul((0,1),(c,d))) if i else (c,d)

def forward(line, motion):
    """Push a line by I, T, s, sT, or T^-1 in the plane of radius 4*lambda."""
    i,k,h = line
    if motion in (1,3):
        k = (k+2)%5
        h = add(h,height(i,k,delta((1,0))))
    if motion == 4:
        h = sub(h,height(i,k,delta((1,0))))
        k = (k-2)%5
    if motion in (2,3):
        k = (-k)%5
        if not i:
            h = sub(zero,h)
    return i,k,h

def parameters(line):
    i,k,h = line
    return (-2 if i else -1j/xi.imag) * xi**(-k), value(h)

def lines(L, depth):
    R = value(L)*4
    # Perimeter plus the mirror. Omitting the latter loses an entire direction orbit.
    front = {(1,k,mul(L,(4,4))) for k in range(5)} | {(0,0,zero)}
    seen = set()
    for _ in range(depth):
        seen |= front
        new = {forward(h,m) for h in front for m in (1,2,4)} - seen
        front = {(i,k,h) for i,k,h in new if
                 (-2*R-EPS <= value(h) <= R*(1+t)+EPS if i else abs(value(h)) <= R+EPS)}
    return sorted(seen | front)

def cells_of(R, grid):
    cells = [[R*xi**k for k in range(5)]]
    for line in grid:
        a,b = parameters(line)
        out = []
        for cell in cells:
            v = [(x*a).real-b for x in cell]
            if min(v)>-EPS or max(v)<EPS:
                out.append(cell)
                continue
            p,q = [],[]
            for j,x in enumerate(cell):
                if (v[j]>EPS and v[j-1]<-EPS) or (v[j]<-EPS and v[j-1]>EPS):
                    y = x+(cell[j-1]-x)*(v[j]/(v[j]-v[j-1]))
                    p.append(y)
                    q.append(y)
                if v[j]>=-EPS:
                    p.append(x)
                if v[j]<=EPS:
                    q.append(x)
            out.extend([p,q])
        cells = out
    return cells

def centroids(cells):
    return np.array([sum(c)/len(c) for c in cells])

def clauses(L, grid):
    R = 4*value(L)
    d = 1-xi**4
    cells = cells_of(R,grid)
    x = centroids(cells)
    ok = np.all((((r*x+d)/R)[:,None]*np.array([xi**k for k in range(5)])).real
                > -(1+t)/2-1e-10,axis=1)
    allowed = [c for c,keep in zip(cells,ok) if keep]
    # A cell is identified by its strip number in each direction.
    groups = collections.defaultdict(set)
    for i,k,h in grid:
        groups[i,k].add(value(h))
    strips = [(parameters((i,k,zero))[0],np.array(sorted(v))) for (i,k),v in groups.items()]
    def labels(x):
        return np.stack([np.searchsorted(v,(x*a).real) for a,v in strips],axis=-1).astype(np.int32)
    index = {q.tobytes():i for i,q in enumerate(labels(x[ok]))}
    if len(index)!=len(allowed):
        raise ArithmeticError('unresolved cells')
    # The four overlaid grids make each preimage label constant on every test cell.
    overlay = sorted({forward(h,g) for h in grid for g in range(4)})
    y = centroids(cells_of(R,overlay))
    y = y[y.imag>0]
    sy = y.conjugate()
    preimages = np.stack([y,sy,(y-d)/r,(sy-d)/r],axis=1)
    rows = np.array([index.get(v.tobytes(),-1) for v in labels(preimages.ravel())])
    return allowed, np.unique(np.sort(rows.reshape((-1,4)),axis=1),axis=0)

def system_solver(program, nvars):
    import ctypes as ct
    import ctypes.util
    import re
    lib = ct.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
    def api(name, ret, *args):
        f = getattr(lib,'Z3_'+name)
        f.argtypes = args
        f.restype = ret
        return f
    v,p = ct.c_void_p,ct.c_char_p
    cfg = api('mk_config',v)()
    ctx = api('mk_context',v,v)(cfg)
    run = api('eval_smtlib2_string',p,v,p)
    try:
        status = run(ctx,(program+'\n(check-sat)').encode()).decode().strip()
        if status!='sat':
            return status
        names = ' '.join(f'a{j}' for j in range(nvars))
        raw = run(ctx,f'(get-value ({names}))'.encode()).decode()
        return {int(j) for j in re.findall(r'a([0-9]+)\s+true',raw)}
    finally:
        api('del_context',None,v)(ctx)
        api('del_config',None,v)(cfg)

def solve(nvars,rows,timeout):
    terms = [f'(declare-const a{j} Bool)' for j in range(nvars)]
    for row in rows:
        keys = [f'a{j}' for j in row if j>=0]
        if not keys:
            return 'empty clause'
        terms.append('(assert (or '+' '.join(keys)+'))')
        # Keep repeated preimages. If a variable occurs twice it must be false.
        for u,v in itertools.combinations(keys,2):
            terms.append(f'(assert (or (not {u}) (not {v})))')
    try:
        import z3
    except ImportError:
        header = [f'(set-option :timeout {timeout})','(set-option :sat.random_seed 3)',
                  '(set-logic QF_FD)']
        return system_solver('\n'.join(header+terms), nvars)
    solver = z3.SolverFor('QF_FD')
    solver.set(timeout=timeout,random_seed=3)
    solver.from_string('\n'.join(terms))
    status = solver.check()
    if status!=z3.sat:
        return str(status)
    model = solver.model()
    return {j for j in range(nvars) if z3.is_true(model.eval(z3.Bool(f'a{j}')))}

def exact_cells(grid,selected):
    """Intersect two actual supporting lines in Q(t), validating the recovered vertex."""
    def det(a,b,c,d):
        return sub(mul(a,d),mul(b,c))
    def divide(x,y):
        c,d = y
        return tuple(Fraction(v,c*c-c*d-d*d) for v in mul(x,(c-d,-d)))
    lines = [(parameters((i,k,h)), height(i,k,(1,0,0,0)), height(i,k,(0,0,1,0)),h)
             for i,k,h in grid]
    cache = {}
    def recover(p):
        if p in cache:
            return cache[p]
        matches = [(a,b,h) for (w,y),a,b,h in lines if abs((w*p).real-y)<1e-7]
        for (a,b,h),(c,d,g) in itertools.combinations(matches,2):
            D = det(a,b,c,d)
            if D == zero:
                continue
            q = divide(det(h,b,g,d),D)+divide(det(a,h,c,g),D)
            if abs(value(q[:2])+xi*value(q[2:])-p)<1e-7:
                cache[p] = q
                return q
        raise ArithmeticError('could not reconstruct a vertex')
    faces = [[recover(p) for p in c] for c in selected]
    B = math.lcm(*(v.denominator for p in cache.values() for v in p))
    return B, [[tuple(int(v*B) for v in p) for p in c] for c in faces]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('l','m','depth'):
        parser.add_argument(name,type=int)
    parser.add_argument('--timeout',type=int,default=15000,help='Z3 timeout in milliseconds')
    parser.add_argument('--output',type=Path,help='new JSON file, written only after exact verification')
    args = parser.parse_args()
    L = args.l,args.m
    if sign(L)<=0 or args.depth<1 or args.timeout<1:
        parser.error('positive lambda, depth and timeout required')
    if sign(sub(mul((2,0),L),(1,1)))<=0:
        print('Excluded by the pentagon bound a < t/2.')
        return
    grid = lines(L,args.depth)
    cells, rows = clauses(L,grid)
    print(f'lines={len(grid)}, variables={len(cells)}, constraints={len(rows)}',flush=True)
    answer = solve(len(cells),rows,args.timeout)
    if isinstance(answer,str):
        print('No certificate at this depth:',answer,'(inconclusive for unrestricted dissections)')
        return
    B,faces = exact_cells(grid,[cells[j] for j in sorted(answer)])
    n = verify(*L,B,faces)
    print(f'Exact certificate OK, {n} convex cells in Q, B={B}.')
    if args.output:
        with args.output.open('x',encoding='utf8') as f:
            json.dump([*L,B,faces],f)

if __name__=='__main__':
    main()
