from math import *
def save(name,w,h,e):
 open('figs/'+name+'.svg','w').write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}">'+''.join(e)+'</svg>')
def line(x,y,X,Y,c='#476475',sw=1,d=''):
 return f'<line x1="{x}" y1="{y}" x2="{X}" y2="{Y}" stroke="{c}" stroke-width="{sw}" {d}/>'
def label(x,y,t,c='#183446',sz=13,pos='middle'):
 return f'<text x="{x}" y="{y}" fill="{c}" font-size="{sz}" font-family="DejaVu Sans" text-anchor="{pos}">{t}</text>'
def circle(x,y,r,c):
 return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
def poly(ps,c):
 return '<polygon points="'+' '.join(f'{x},{y}' for x,y in ps)+f'" fill="{c}"/>'
t='#0a776d';o='#ca511f';g='#aac0c7'
e=[];beta=2*cos(2*pi/7);A=beta-1
for j,m in enumerate([6,18,60,180]):
 y=17+31*j
 e+=[label(65,y+4,'N = '+str(m),pos='end'),line(82,y,582,y,g)]
 for k in range(-m,m+1):e.append(circle(82+500*((k*A)%1),y,2.35 if j<3 else 1.65,t))
e+=[line(332,0,332,124,o,1.6,'stroke-dasharray="4 3"'),circle(332,142,4,o),label(344,146,'1/2',o,12,'start'),label(82,146,'0'),label(582,146,'1')]
save('orbit',600,153,e)
e=[]
for i in range(3):
 x=33+i*204;y=9;L=136
 a=(x,y);b=(x+L,y);c=(x+L,y+L);d=(x,y+L)
 e.append(poly([a,b,d],['#72b8ab','#eef4f5','#72b8ab'][i]))
 e.append(poly([b,c,d],['#eef4f5','#efb785','#72b8ab'][i]))
 for p,q in [(a,b),(b,c),(c,d),(d,a)]:e.append(line(*p,*q))
 e.extend([line(*d,*b,'#718c96',1,'stroke-dasharray="4 3"'),label(x+40,54,['1','0','1'][i]),label(x+96,110,['0','1','1'][i]),label(x+68,168,['h','s h','h + s h'][i]),label(x-9,14,'y'),label(x+L+8,y+L,'x')])
 if i<2:e.append(label(x+170,80,['+','='][i],sz=21))
save('torus',610,174,e)
e=[]
for i in range(2):
 x=74+290*i; y=64
 a=[(x,y),(x+120,y),(x+120,y+84),(x,y+84)];b=[(u+54,v-44)for u,v in a]
 for X in [a,b]:e.append(poly(X,'#ccede5' if i==0 or X==a else '#ffe0c5'))
 for Y in [a,b]:
  for p,q in zip(Y,Y[1:]+Y[:1]):e.append(line(*p,*q,t if i==0 or Y==a else o,2))
 for j,(p,q) in enumerate(zip(a,b)):
  e.append(line(*p,*q,'#617689',1.7,'stroke-dasharray="3 3"'))
  for k,v in enumerate([p,q]):
   e.extend([circle(*v,5,t if i==0 or k==0 else o),label(v[0]+(19 if j in (1,2) else -19),v[1]+4,['000','100','110','010'][j][0:2]+str(k),sz=12)])
 e.append(label(x+83,177,['z','m  +  σ₃ m'][i],sz=15))
save('cube',616,186,e)
