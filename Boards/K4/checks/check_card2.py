# Numeric check of the plaquette card: random Z4 links; word W1 W2 W1 W2 (first W2), read back at x on the minus side.
import numpy as np, random
R=4; S=2*R+1; IP=np.array([1,1j,-1,-1j])
def run(n,word,start_slot):
    a=np.zeros((S,S,S),complex); b=np.zeros_like(a); c=(R,R,R)
    (a if start_slot==0 else b)[c]=1
    for k in word:
        ap=a+1j*b; bp=a-1j*b
        a=np.roll(IP[n[k]%4]*ap,1,axis=k); b=IP[(-n[k])%4]*np.roll(bp,-1,axis=k)
    return a[c],b[c]
def F(n,x):  # F_12 at lower corner x (Lean axes 0,1)
    X,Y=x
    return (n[0][X,Y,R]+n[1][(X+1)%S,Y,R]-n[0][X,(Y+1)%S,R]-n[1][X,Y,R])%4
bad=0
for trial in range(300):
    n=[np.random.randint(0,4,(S,S,S)) for _ in range(3)]
    word=[1,0,1,0]
    r1=run(n,word,0)[1]; r2=run(n,word,1)[1]       # minus side
    T12=np.conj(r1)*r2
    # hand with T_empty, T_1 (one tick along axis 0 read ahead, plus side)
    a0=np.array([1,0]); 
    t1a=run(n,[0],0); t1b=run(n,[0],1)
    # read at x+e1 on plus side: need values at c+e0
    def readahead(slot):
        a=np.zeros((S,S,S),complex); b=np.zeros_like(a); c=(R,R,R); (a if slot==0 else b)[c]=1
        ap=a+1j*b; a=np.roll(IP[n[0]%4]*ap,1,axis=0); return a[R+1,R,R]
    r=np.array([readahead(0),readahead(1)]); T1=np.outer(np.conj(r),r)
    T0=np.outer(np.conj(a0),a0); T=np.outer(np.conj([r1,r2]),[r1,r2])
    h=np.trace(T0@T1@T).imag
    Phi=(F(n,(R,R))+F(n,(R,R-1)))%4
    pred=-2*IP[Phi].imag
    if abs(h-pred)>1e-9 or abs(T12.real-pred)>1e-9: bad+=1
print("trials 300, mismatches:",bad)
bad=0
for trial in range(300):
    n=[np.random.randint(0,4,(S,S,S)) for _ in range(3)]
    r1=run(n,[1,0,1,0],0)[1]; r2=run(n,[1,0,1,0],1)[1]
    X=IP[F(n,(R,R-1))]; Y=IP[(-F(n,(R,R)))%4]
    if abs(r1-(1j*X-1j*Y))>1e-9 or abs(r2-(X+Y))>1e-9: bad+=1
print("row formulas, mismatches:",bad)
