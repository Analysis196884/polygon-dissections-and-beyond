#!/usr/bin/env python3
"""Glide-reflection dissections of a regular polygon. Python 3.9+, no dependencies.

    python glide_tiles.py
    python glide_tiles.py --draw 5 --svg pentagon.svg
    python glide_tiles.py --draw 9 --style short --rings 2 --svg rings.svg
    python glide_tiles.py --draw 9 --style sweep --step 6 --svg step6.svg
    python glide_tiles.py --draw 8 --style arc --m 5 --svg arc.svg

Running with no arguments proves the finite part of the equal-side construction
(5 <= n < 100 excluding 6) by integer interval arithmetic. It then checks some
drawings numerically, separately from the proof. The proof for n >= 100, the
other constructions and the boundary-cancellation lemma are in the companion
note. The images and numeric routines use floating point only for illustration.

Background: Fedor Kuyanov's glide reflection and dtq1997's nonagon example,
https://github.com/dtq1997/polygon-dissection/blob/main/gallery/9-27/rhombi.txt
"""
import argparse
import cmath
from collections import Counter
import math
from pathlib import Path

def need(b, s):
    if not b:
        raise ArithmeticError(s)

# Every interval [a,b] represents [a/D,b/D]. All operations round outwards.
D = 10**45

def const(k):
    return (k*D,k*D)
def minus(x):
    return (-x[1],-x[0])
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def sub(x,y):
    return add(x,minus(y))
def mul(x,y):
    z=[u*v for u in x for v in y]
    return (min(z)//D,-(-max(z)//D))
def scale(x,k):
    return (x[0]*k,x[1]*k) if k>=0 else scale(minus(x),-k)
def divi(x,k):
    need(k>0,"integer denominator")
    return (x[0]//k,-(-x[1]//k))
def div(x,y):
    need(y[0]>0,"positive interval denominator")
    return mul(x,(D*D//y[1], -(-D*D//y[0])))
def widen(x,e):
    return (x[0]-e,x[1]+e)

def atan_inverse(k):
    # Alternating series for arctan(1/k). Bound the first omitted term.
    r=const(0)
    for i in range(45):
        r=add(r,divi(const((-1)**i),(2*i+1)*k**(2*i+1)))
    need(91*k**91>D,"arctan error")
    return widen(r,1)
PI=sub(scale(atan_inverse(5),16),scale(atan_inverse(239),4))  # Machin
def series(x,odd):
    need(max(map(abs,x))<=4*D,"trig argument range")
    # Taylor polynomial through degree 63. Derivatives bounded by 1.
    r=t=x if odd else const(1)
    q=minus(mul(x,x))
    for j in range(2+int(odd),64,2):
        t=divi(mul(t,q),j*(j-1))
        r=add(r,t)
    need(4**64*D<math.factorial(64),"Taylor error")
    return widen(r,1)
def sn(x): return series(x,True)
def cs(x): return series(x,False)

def links(n): return (3*n+1)//4-2
def approximation(n):
    # Used only to propose a bracket. No float enters any sign decision.
    u=math.pi/n
    d=(.5+math.cos(2*u))/math.sin(u)
    N=links(n)
    lo,hi=0.,math.pi/N
    for _ in range(70):
        x=(lo+hi)/2
        if math.sin(N*x)>d*math.sin(x):
            lo=x
        else:
            hi=x
    return (lo+hi)/2

def certify(n):
    need(n==5 or 7<=n<100,"finite theorem range")
    N=links(n)
    u=divi(PI,n)
    theta=scale(u,2)
    d=div(add(divi(const(1),2),cs(theta)),sn(u))
    need(d[0]>0 and d[1]<N*D,"0 < chord < N")
    den=10**13
    guess=round(approximation(n)*den)
    x=((guess-1)*(D//den),(guess+1)*(D//den))
    def sign_test(t):
        q=(t,t)
        return sub(sn(scale(q,N)),mul(d,sn(q)))
    need(0<x[0]<x[1] and N*x[1]<PI[0],"first sine branch")
    need(sign_test(x[0])[0]>0 and sign_test(x[1])[1]<0,"root bracket")
    H=divi(scale(div(cs(u),sn(u)),3),2)
    alpha=sub(sub(divi(PI,2),u),scale(x,N-1))
    need(alpha[0]>0 and alpha[1]<theta[0],"endpoint angles")
    # Increasing heights from C=1 to B=v+exp(-2iu), then to v.
    X,Y=[const(1)],[const(0)]
    for j in range(N):
        a=add(alpha,scale(x,2*j))
        X.append(add(X[-1],cs(a)))
        Y.append(add(Y[-1],sn(a)))
    X.append(divi(const(3),2))
    Y.append(H)
    for h in range(N+1):
        need(Y[h][1]<Y[h+1][0],"strictly increasing height")
    margin=D
    for k in range(1,N+1):
        yy=sub(H,Y[k])
        need(0<yy[0]<=yy[1]<H[0],"reflected height")
        possible=[]
        for j in range(N+1):
            if yy[1]<Y[j][0] or yy[0]>Y[j+1][1]:
                continue
            # If the height could occur in this segment, enclose its
            # interpolated x-coordinate. Both neighbours are kept at a tie.
            t=div(sub(yy,Y[j]),sub(Y[j+1],Y[j]))
            xr=add(X[j],mul(t,sub(X[j+1],X[j])))
            delta=sub(X[k],xr)
            possible.append(D//2-max(abs(c) for c in delta))
        need(possible and min(possible)>0,"width at every breakpoint")
        margin=min(margin,min(possible))
    if n==9:
        # Upper and lower bounds to certify the exact 12 exchanges in Fig. 9.
        # In particular the clipped path equals the 9-sided one at c=1.52
        # and the 13-sided one at c=2.40. All comparisons are with intervals.
        A=add(const(1),cs(theta))
        B=sn(theta)
        ax=[const(1),A,add(A,divi(const(1),2)),add(X[-2],cs(scale(theta,2))),X[-2]]
        ay=[const(0),B,add(B,sn(divi(PI,3))),sub(Y[-2],sn(scale(theta,2))),Y[-2]]
        for x0,y0 in zip(ax[1:-1],ay[1:-1]):
            possible=[]
            for j in range(N):
                if y0[1]<Y[j][0] or y0[0]>Y[j+1][1]:continue
                t=div(sub(y0,Y[j]),sub(Y[j+1],Y[j]))
                possible.append(sub(add(X[j],mul(t,sub(X[j+1],X[j]))),x0))
            need(possible and min(x[0] for x in possible)>0,'9-side path < 13-side path')
        def projection(k,x0,y0):
            a=scale(u,k)
            return add(mul(cs(a),sub(x0,divi(const(3),4))),mul(sn(a),sub(y0,divi(H,2))))
        for x0,y0 in zip(X[:-1],Y[:-1]):
            for k in range(-4,5):
                need(projection(k,x0,y0)[1]*5<12*D,'c <= 2.40')
        # On each lower segment one fixed normal or the average of
        # two normals majorizes the required 1.52 at both endpoints.
        for j,(a,b) in enumerate([(-3,-3),(-2,-1),(0,-1),(1,1)]):
            for i in (j,j+1):
                need(25*(projection(a,ax[i],ay[i])[0]+projection(b,ax[i],ay[i])[0])>76*D,'c > 1.52')
    return margin

# Everything below this line concerns illustration and diagnostic checks only.
def frame(n,m=3):
    r=cmath.exp(2j*math.pi/n)
    p=(m-1)//2
    v=m/(1-r)
    return r,v,p
def form(n,y,m=3):
    r,v,p=frame(n,m)
    return [v]+y+[p+(z-v).conjugate() for z in y]
def equilateral(n):
    if n<5 or n==6:
        raise ValueError("Use n=5 or n>=7 for equal sides.")
    u=math.pi/n
    x=approximation(n)
    N=links(n)
    a=math.pi/2-u-(N-1)*x
    y=[1+0j]
    for j in range(N):
        y.append(y[-1]+cmath.exp(1j*(a+2*j*x)))
    return form(n,y[::-1])
def short(n,flip=False):
    if n%3 or n<9:
        raise ValueError("Use a multiple of 3 at least 9.")
    if flip and n==12:
        raise ValueError("The flip at n=12 gives collinear sides. Use short.")
    r,v,p=frame(n)
    row=[v]
    for j in range(1,n//3):
        row.append(row[-1]+r**(-j))
    u=cmath.exp(1j*math.pi/3)
    tip=row[-1]-u
    arc=[tip,tip-u.conjugate()]
    if flip:
        w=-r**(n//3-1)
        arc=[tip+u+w,tip+w,tip,tip+w.conjugate()]
    return row+arc+[z-1 for z in row[-2::-1]]
def nine_profile():
    """C to B to v, before cancellation of the lower seam on the 9-gon."""
    r,v,_=frame(9)
    D2=1+r
    V2=v+1/r+1/(r*r)
    return [1+0j,D2,D2+cmath.exp(1j*math.pi/3),V2,v+1/r,v]
def clip9(c):
    """Apply the polygonal level set in section 9 of the note."""
    f=nine_profile()
    g=equilateral(9)[links(9)+1::-1]
    v=f[-1]
    o=v/2
    H=v.imag
    def lines(q):
        out=[]
        for a,b in zip(q,q[1:]):
            t=(b-a).real/(b-a).imag
            out.append((a.imag,b.imag,t,a.real-t*a.imag))
        return out
    low,high=lines(f),lines(g)
    caps=[]
    for k in range(-4,5):
        a=cmath.exp(1j*math.pi*k/9)
        caps.append((0.,H,-a.imag/a.real,o.real+(c+o.imag*a.imag)/a.real))
    def value(ls,y):
        return min(a*y+b for l,h,a,b in ls if l-1e-9<=y<=h+1e-9)
    levels=[0.,H]+[z.imag for z in f+g]
    lines_all=low+high+caps
    for i,a in enumerate(lines_all):
        for b in lines_all[:i]:
            if abs(a[2]-b[2])<1.e-8:continue
            y=(b[3]-a[3])/(a[2]-b[2])
            if max(a[0],b[0])<y<min(a[1],b[1]):levels.append(y)
    out=[]
    for y in sorted(levels):
        if out and abs(out[-1].imag-y)<1.e-8:continue
        x=max(value(low,y),min(value(high,y),value(caps,y)))
        z=x+1j*y
        if len(out)>1 and abs(((z-out[-1])/(out[-1]-out[-2])).imag)<1.e-7:out.pop()
        out.append(z)
    shape=form(9,out[-2::-1])
    while len(shape)>4 and abs(shape[len(shape)//2-1]-shape[len(shape)//2+1])<1.e-7:
        i=len(shape)//2
        shape=shape[:i]+shape[i+2:]
    # If the last retraced segment ends partway along its opposite,
    # the original tip C is not a vertex of the reduced boundary.
    i=len(shape)//2
    ratio=(shape[i-1]-shape[i])/(shape[i+1]-shape[i])
    if abs(ratio.imag)<1e-8 and ratio.real>0:
        shape.pop(i)
    return shape
def sweep9(step):
    if not 0<=step<=12:
        raise ValueError('The step must be 0..12.')
    if step==0:return short(9)
    if step==1:return short(9,True)
    return clip9((step+18)*.08)
def bend8(h):
    """Vary one angular parameter while keeping four links of length 1."""
    t=approximation(8)
    a=3*t+h
    b=math.acos(math.cos(t)+math.cos(3*t)-math.cos(a))
    mu=3*math.pi/8
    pts=[1+0j]
    for angle in [mu-a,mu-b,mu+b,mu+a]:
        pts.append(pts[-1]+cmath.exp(1j*angle))
    return form(8,pts[::-1])
def test_width(n,shape):
    e=len(shape)//2
    path=shape[e::-1]
    H=path[-1].imag
    need(all(a.imag<b.imag for a,b in zip(path,path[1:])), 'monotonicity')
    for z in path[1:-1]:
        y=H-z.imag
        w=next(a+(b-a)*(y-a.imag)/(b.imag-a.imag)
               for a,b in zip(path,path[1:]) if a.imag<=y<=b.imag)
        need(abs(z.real-w.real)<.5-1e-7,'interior margin')

def arc(n,m=5):
    if n<6 or m not in (3,5,7,9):
        raise ValueError("For arc use n>=6 and m in 3,5,7,9.")
    r,v,p=frame(n,m)
    B=v+p/r
    C=complex(p)
    H=v.imag
    R=abs(C-v/2)
    L=cmath.phase(C-v/2)
    U=cmath.phase(B-v/2)
    def point(a):return v/2+R*cmath.exp(1j*a)
    # Include the horizontal reflection of B and its S-reflection.
    def make(k):
        angles=[L+(U-L)*j/k for j in range(k+1)]+[-U,cmath.phase(r.conjugate())+U]
        angles=sorted(angles)
        pts=[]
        for a in angles:
            z=point(a)
            if not pts or abs(z-pts[-1])>1.e-9:
                pts.append(z)
        return pts
    def good(pts):
        # Horizontal deficit of each chord, maximum where its slope
        # equals the circle's slope.
        for z,w in zip(pts,pts[1:]):
            slope=(w-z).real/(w-z).imag
            y=H/2-R*slope/math.hypot(1,slope)
            err=v.real/2+math.sqrt(max(0,R*R-(y-H/2)**2))-z.real-slope*(y-z.imag)
            if err>=.49:
                return False
        return True
    k=2
    while not good(make(k)):
        k+=1
    return form(n,make(k)[::-1],m)
def pieces(n,shape,m=3,rings=1):
    r,v,p=frame(n,m)
    for j in range(rings):
        f=shape
        for i in range(m*(2*j+1)):
            for k in range(n):
                yield (j,i,k),[r**k*(j*v+z) for z in f]
            f=[p+(z-v).conjugate() for z in f]
def outline(n,m=3,rings=1):
    r,v,p=frame(n,m)
    return [rings*v*r**k for k in range(n)]
def simple_check(shape):
    """A secondary check for degenerate edges, retracing and intersections."""
    def cross(a,b):return (a.conjugate()*b).imag
    near=1.e-10
    loop=list(zip(shape,shape[1:]+shape[:1]))
    for i,(a,b) in enumerate(loop):
        need(abs(b-a)>near,'collapsed segment')
        need(abs(cross(a-shape[i-1],b-a))>near,'collinear consecutive sides')
        for j in range(i+2,len(loop)):
            if i==0 and j==len(loop)-1:continue
            x,y=loop[j]
            if max(min(x.real,y.real),min(a.real,b.real))>min(max(x.real,y.real),max(a.real,b.real))+near:continue
            if max(min(x.imag,y.imag),min(a.imag,b.imag))>min(max(x.imag,y.imag),max(a.imag,b.imag))+near:continue
            if cross(y-x,a-x)*cross(y-x,b-x)>near:continue
            if cross(b-a,x-a)*cross(b-a,y-a)>near:continue
            raise ArithmeticError('possible segment intersection')
def numerical_check(n,shape,m=3,rings=1,unit=False):
    # Check an entire picture including T-junctions; this check is NOT
    # used to establish the theorem.
    simple_check(shape)
    if unit:
        for a,b,c in zip(shape[-1:]+shape[:-1],shape,shape[1:]+shape[:1]):
            need(abs(abs(a-b)-1)<1.e-7,"unit edges")
            need(abs(((b-a).conjugate()*(c-b)).imag)>1.e-7,"straight corner")
    def pt(z):return (round(z.real,7),round(z.imag,7))
    edges=Counter()
    def append(f,s):
        pairs=list(zip(f,f[1:]+f[:1]))
        if sum((a.conjugate()*b).imag for a,b in pairs)<0:s=-s
        for a,b in pairs:
            d=(b-a)/abs(b-a)
            if d.real<-1.e-7 or abs(d.real)<=1.e-7 and d.imag<0:d=-d
            edges[pt(a),pt(d)]-=s
            edges[pt(b),pt(d)]+=s
    append(outline(n,m,rings),-1)
    for key,f in pieces(n,shape,m,rings):append(f,1)
    need(not any(edges.values()),"nonzero approximate boundary")
def svg(n,shape,m=3,rings=1):
    R=abs(outline(n,m,rings)[0])
    colors=['#18796f','#85c2ae','#eba758','#b8513f','#3c7395','#a0c4dc','#c68dac']
    def xy(z):return f'{460+438*z.real/R:.6f},{460-438*z.imag/R:.6f}'
    a=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 920">',f'<title>Regular {n}-gon, {m*n*rings*rings} congruent pieces</title>']
    for (j,i,k),f in pieces(n,shape,m,rings):
        c=colors[(k*3+i+2*j)%len(colors)]
        a.append(f'<polygon points="{" ".join(map(xy,f))}" fill="{c}" stroke="#153847" stroke-width="1.1" stroke-linejoin="round"/>')
    return '\n'.join(a+['</svg>'])
def main():
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument('--draw',type=int)
    opts.add_argument('--style',choices=['equal','short','flip','arc','sweep'],default='equal')
    opts.add_argument('--step',type=int,default=0,choices=range(13))
    opts.add_argument('--rings',type=int,default=1)
    opts.add_argument('--m',type=int,default=3)
    opts.add_argument('--svg',type=Path)
    a=opts.parse_args()
    if a.draw is None:
        results={n:certify(n) for n in range(5,100) if n!=6}
        low=min(results,key=results.get)
        print('PROVED by integer intervals:',len(results),'cases, n=5 and 7..99')
        print('Smallest certified interior breakpoint margin at n =',low, 'exceeds', (results[low]*10**6//D)/10**6)
        for n in [5,7,8,9,10,11,12,13,15,18,23,37]:
            numerical_check(n,equilateral(n),rings=2,unit=True)
        for n in [9,12,15,18,21,24,27,30]:
            numerical_check(n,short(n),rings=2,unit=True)
            if n!=12:numerical_check(n,short(n,True),rings=2,unit=True)
        for n in [6,7,8,9,12,17]:
            for m in [3,5,7,9]:numerical_check(n,arc(n,m),m,2)
        for i in range(13):
            numerical_check(9,sweep9(i),rings=2)
        for a,b in [(clip9(1.52),short(9,True)),(sweep9(12),equilateral(9))]:
            need(len(a)==len(b) and max(abs(x-y) for x,y in zip(a,b))<1.e-7,'wrong endpoint')
        for i in range(-28,10):
            f=bend8(.005*i)
            numerical_check(8,f,rings=2,unit=True)
            test_width(8,f)
        print('Illustrations: numerical boundary checks passed.')
        return
    if a.rings<1 or a.svg is None:opts.error('provide --svg FILE and a positive number of rings')
    n,m=a.draw,a.m
    if a.style!='arc' and m!=3:opts.error('only arc takes m other than 3')
    if a.style=='sweep' and n!=9:opts.error('sweep uses --draw 9')
    f={'sweep':lambda:sweep9(a.step),'equal':lambda:equilateral(n),'short':lambda:short(n),'flip':lambda:short(n,True),'arc':lambda:arc(n,m)}[a.style]()
    numerical_check(n,f,m,a.rings,a.style not in ('arc','sweep'))
    with a.svg.open('x',encoding='utf-8') as dest:
        dest.write(svg(n,f,m,a.rings))
    print(len(f),'corners per tile,',m*n*a.rings*a.rings,'tiles')
if __name__=='__main__': main()
