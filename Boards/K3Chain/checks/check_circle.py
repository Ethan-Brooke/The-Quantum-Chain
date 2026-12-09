# The circle card: the turn carried by one hop over a link of number 1 + 3i, and how its powers fill the circle.
import cmath, math
z = complex(1, 3)
u = z / z.conjugate()
print("turn of one hop:", u, " which is (-4 + 3i)/5:", abs(u - complex(-4, 3) / 5) < 1e-15, " |u| =", abs(u))
theta = cmath.phase(u) / (2 * math.pi)
for N in (10, 100, 1000, 10000):
    pts = sorted(((n * theta) % 1.0) for n in range(N))
    gap = max([b - a for a, b in zip(pts, pts[1:])] + [1 - pts[-1] + pts[0]])
    print(f"first {N:>5} powers: the widest gap on the circle is {gap * 360:.4f} degrees")
# u is not a root of unity: in the Gaussian integers, (1+3i)^n = (1-3i)^n would force 1+3i and 1-3i to share
# prime factors; 1+3i = (1+i)(2+i) and 1-3i = (1-i)(2-i), and 2+i, 2-i are not associates.
print("2+i and 2-i associates?", any(complex(2, 1) * w == complex(2, -1) for w in (1, -1, 1j, -1j)))
