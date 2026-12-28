"""Reproduce the finite grid counts and the example clause using NumPy.
The matching of cells by rounded positions is for identifying variables only.
check_new.py verifies the dissection independently using exact arithmetic.
"""
from pathlib import Path
import json
import numpy as np
import pentagon_search as p
def key(c):
    return tuple(sorted((round(z.real,6),round(z.imag,6)) for z in c))
l,m,B,faces=json.loads(Path(__file__).with_name('pentagon-new.json').read_text())
for d in (0,3,5):
    grid=p.lines((l,m),d)
    print('depth, lines, cells:',d,len(grid),len(p.cells_of(4*p.value((l,m)),grid)))
grid=p.lines((l,m),9)
cells, rows=p.clauses((l,m),grid)
assert (len(grid),len(cells),len(rows))==(138,3255,2568)
selected={key([(p.value(v[:2])+p.xi*p.value(v[2:]))/B for v in c]) for c in faces}
flags=np.array([key(c) in selected for c in cells]+[False],dtype=int)
assert flags.sum()==len(faces)
assert np.all(flags[rows].sum(axis=1)==1)
row=[0,591,2048,3077]
assert np.any(np.all(rows==row,axis=1))
print('lines, variables, equations:',len(grid),len(cells),len(rows))
print('column indices:',row,'values:',flags[row])
