# K1 card: the ledger form and the orientation form, checked on random bilinear pairings.
import numpy as np
rng=np.random.default_rng(1); bad=0
for t in range(500):
    d=rng.integers(1,6)
    M=rng.normal(size=(d,d))            # <e, s> = e . M s on coordinates
    Th=rng.normal(size=(d,d))           # theta: states to effects, linear
    C=lambda e,s: e@M@s
    g=lambda s,u:(C(Th@s,u)+C(Th@u,s))/2
    w=lambda s,u:(C(Th@s,u)-C(Th@u,s))/2
    s,u=rng.normal(size=d),rng.normal(size=d); a=rng.normal()
    checks=[abs(C(Th@s,u)-(g(s,u)+w(s,u))), abs(g(s,u)-g(u,s)), abs(w(s,u)+w(u,s)), abs(w(s,s)),
            abs(g(s,s)-C(Th@s,s)), abs(g(s+u,s+u)+g(s-u,s-u)-2*g(s,s)-2*g(u,u)), abs(g(a*s,u)-a*g(s,u))]
    if max(checks)>1e-9: bad+=1
    # positive definiteness: make the diagonal faithful and nonnegative, then g's matrix is positive definite
    P=Th.T@M; Gs=(P+P.T)/2
    A=rng.normal(size=(d,d)); Mpd=np.linalg.inv(Th.T)@(A@A.T+np.eye(d))   # makes <theta s, s> = s.(AA^T+1)s > 0
    P2=Th.T@Mpd; G2=(P2+P2.T)/2
    if np.linalg.eigvalsh(G2).min()<=0: bad+=1
print("K1 card, 500 random pairings: mismatches", bad)
