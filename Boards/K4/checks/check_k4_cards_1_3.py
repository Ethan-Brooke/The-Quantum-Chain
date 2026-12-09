# K4 cards 1 and 3, checked numerically against a direct simulation of the walk.
import numpy as np, random
R=6; S=2*R+1; IP=np.array([1,1j,-1,-1j]); idx=np.arange(-R,R+1)
X,Y,Z=np.meshgrid(idx,idx,idx,indexing='ij')
def rows(n,word,p,q,side):
    out=[]
    for slot in (0,1):
        a=np.zeros((S,S,S),complex); b=np.zeros_like(a); c=tuple(v+R for v in p)
        (a if slot==0 else b)[c]=1
        for k in word:
            ap=a+1j*b; bp=a-1j*b
            a=np.roll(IP[n[k]%4]*ap,1,axis=k); b=IP[(-n[k])%4]*np.roll(bp,-1,axis=k)
        cq=tuple(v+R for v in q)
        out.append((a if side=='+' else b)[cq])
    return np.array(out)
def table(n,word,p,q,side):
    r=rows(n,word,p,q,side); return np.outer(np.conj(r),r)
def hand(A,B,C): return np.trace(A@B@C).imag
# Card 1: h[-n] = -h[n] for random links and random words of ticks.
bad=0
for t in range(200):
    n=[np.random.randint(0,4,(S,S,S)) for _ in range(3)]
    nb=[(-m)%4 for m in n]
    ws=[[random.randrange(3) for _ in range(random.randrange(0,5))] for _ in range(3)]
    qs=[tuple(random.randint(-1,1) for _ in range(3)) for _ in range(3)]
    ss=[random.choice('+-') for _ in range(3)]
    p=(0,0,0)
    h=hand(*[table(n,ws[i],p,qs[i],ss[i]) for i in range(3)])
    hb=hand(*[table(nb,ws[i],p,qs[i],ss[i]) for i in range(3)])
    if abs(h+hb)>1e-9: bad+=1
print("card 1, h[-n] = -h[n] on 200 random links and words; mismatches:",bad)
# Card 1, step 1: r[n] = eps * D * conj(r[-n]) with |eps| = 1 and D = diag(1, -1).
bad=0; D=np.array([1,-1])
for t in range(200):
    n=[np.random.randint(0,4,(S,S,S)) for _ in range(3)]; nb=[(-m)%4 for m in n]
    w=[random.randrange(3) for _ in range(random.randrange(1,6))]
    q=tuple(random.randint(-1,1) for _ in range(3)); s_=random.choice('+-')
    r=rows(n,w,(0,0,0),q,s_); rb=rows(nb,w,(0,0,0),q,s_)
    v=D*np.conj(rb)
    if np.allclose(v,0) and np.allclose(r,0): continue
    k=np.argmax(abs(v)); eps=r[k]/v[k]
    if abs(abs(eps)-1)>1e-9 or not np.allclose(r,eps*v): bad+=1
print("card 1, r[n] = eps D conj(r[-n]) on 200 random links and words; mismatches:",bad)
# Card 3: the tube form.
tube=[np.zeros((S,S,S),int), np.where(Y%2==0,((X+1)//2)%4,0), np.zeros((S,S,S),int)]
def F12(n,x1,x2,x3=0):
    i,j,k=x1+R,x2+R,x3+R
    return (n[0][i,j,k]+n[1][i+1,j,k]-n[0][i,j+1,k]-n[1][i,j,k])%4
ok=all(F12(tube,a,b)==(1 if a%2==0 and b%2==0 else 0) for a in range(-R,R-1) for b in range(-R,R-1))
print("card 3, F12 = 1 exactly on plaquettes with x1, x2 even:",ok)
ok2=all(sum(F12(tube,a-da,b-db)%2 for da in (0,1) for db in (0,1))==1 for a in range(-R+2,R-2) for b in range(-R+2,R-2))
print("card 3, each site is a corner of exactly one odd plaquette, so kappa = 1/4:",ok2)
cb=[np.zeros((S,S,S),int), np.zeros((S,S,S),int), np.zeros((S,S,S),int)]
h1=np.where((X%4==1)|(X%4==2),1,0); cb[1]=np.where(Y%4==0,h1,np.where(Y%4==2,(-h1)%4,0))
loop=[1,0,1,0]
def h_at(n,p):
    q1=(p[0]+1,p[1],p[2])
    return hand(table(n,[],p,p,'+'),table(n,[0],p,q1,'+'),table(n,loop,p,p,'-'))
print("card 3, hand at the origin and one cell over (x2 + 2): tube",round(h_at(tube,(0,0,0)),9),round(h_at(tube,(0,2,0)),9),
      "| checkerboard",round(h_at(cb,(0,0,0)),9),round(h_at(cb,(0,2,0)),9))
