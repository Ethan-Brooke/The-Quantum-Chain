# Map cards 1 and 3, checked numerically.
import numpy as np, random
rng=np.random.default_rng(3); IP=np.array([1,1j,-1,-1j])
# Card 1: through any links, the record weights over every site and both sides sum to 2^t times |f|^2 + |b|^2.
R=7; S=2*R+1; bad=0
for trial in range(200):
    n=[rng.integers(0,4,(S,S,S)) for _ in range(3)]
    t=int(rng.integers(0,7)); word=[int(rng.integers(0,3)) for _ in range(t)]
    f,b0=rng.normal(size=2)+1j*rng.normal(size=2)
    a=np.zeros((S,S,S),complex); b=np.zeros_like(a); a[R,R,R]=f; b[R,R,R]=b0
    for k in word:
        ap=a+1j*b; bp=a-1j*b
        a=np.roll(IP[n[k]%4]*ap,1,axis=k); b=IP[(-n[k])%4]*np.roll(bp,-1,axis=k)
    total=(abs(a)**2+abs(b)**2).sum()
    if abs(total-2**t*(abs(f)**2+abs(b0)**2))>1e-8*max(1,total): bad+=1
print("card 1, weight conservation up to 2^t on 200 random links and words; mismatches:",bad)
# Card 3: a positive unital functional on M_n is the trace against a density matrix read off the matrix units.
bad=0
for trial in range(300):
    n_=int(rng.integers(1,5)); G=rng.normal(size=(n_,n_))+1j*rng.normal(size=(n_,n_))
    rho0=G@G.conj().T; rho0/=np.trace(rho0)
    phi=lambda A: np.trace(rho0@A)                      # a state on M_n
    E=lambda i,j: np.eye(n_)[:,[i]]@np.eye(n_)[[j],:]   # matrix units
    rho=np.array([[phi(E(j,i)) for j in range(n_)] for i in range(n_)])   # rho_ij = phi(E_ji)
    A=rng.normal(size=(n_,n_))+1j*rng.normal(size=(n_,n_))
    ok=np.allclose(rho,rho.conj().T) and np.linalg.eigvalsh(rho).min()>-1e-12 and abs(np.trace(rho)-1)<1e-12 and abs(np.trace(rho@A)-phi(A))<1e-10
    if not ok: bad+=1
print("card 3, rho read off the matrix units reproduces the state, 300 random states; mismatches:",bad)
