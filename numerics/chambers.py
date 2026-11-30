"""Round 10: exact absolutely continuous rational-flux approximants of μ_A (Chambers densities).

For a prime q, μ_q := (1/q) Σ_{p<q} N_{p/q}, where N_{p/q} is the integrated density of states of the
periodic critical almost Mathieu operator (H_θ u)(n) = u(n+1)+u(n-1)+2cos 2π(θ+np/q) u(n) averaged over θ.
Chambers: tr(transfer matrix over one period at θ) = D_p(E) - 2cos(2πqθ), with D_p independent of θ.
Bloch: E ∈ spec(H_θ, Bloch k) iff D_p(E) = 2cos(qk) + 2cos(2πqθ), and (qk, 2πqθ) is uniform on T²,
so N_{p/q} has density f_{p,q}(E) = (1/q)|D_p'(E)| ρ₀(D_p(E)), ρ₀ = density of 2cos a + 2cos b
= K(sqrt(1-x²/16))/(2π²). Hence μ_q = f_q dE with
        f_q = (1/q) [ρ₀(E) + Σ_{p=1}^{q-1} (1/q) |D_p'(E)| ρ₀(D_p(E))].
Moments: ∫E^k dμ_q = τ(A^k) exactly once k²/16 < q (walk areas are < q in modulus).
We sample E ~ μ_q (Bloch eigenvalues at random θ, k, p) and evaluate f_q(E) exactly at the samples.
Printed (Monte Carlo, ± one standard error):
  Ent(μ_q | ρ) = ∫ f log(f/ρ) dE, ρ = arcsine density 1/(π√(16-E²)), and its part on |E| ≥ 0.5;
  ∫ f^{3/2} ρ^{-1/2} dE;  weighted ∫ (E²/16)² f²/ρ dE;  μ_q(f_q > K, |E| ≥ 0.5) for K = 5,10,20,50,100.
Numerical evidence only.  Usage: python3 chambers.py q samples
"""
import sys, numpy as np
q = int(sys.argv[1]); S = int(sys.argv[2])
rng = np.random.default_rng(q)

def Kell(kp):
    """Complete elliptic integral K as a function of the complementary modulus k' (AGM)."""
    a = np.ones_like(kp); b = kp.copy()
    for _ in range(40):
        a, b = (a + b) / 2, np.sqrt(a * b)
    return np.pi / (2 * a)

def rho0(x):
    x = np.asarray(x, float); out = np.zeros_like(x); m = (np.abs(x) < 4) & (x != 0)
    out[m] = Kell(np.abs(x[m]) / 4) / (2 * np.pi ** 2); return out

def D_and_dD(E, p):
    """D_p(E) = tr M_0(E) + 2, and D_p'(E); returns (D, dD, ok) with ok False where |D| is huge."""
    a, b, c, d = np.ones_like(E), np.zeros_like(E), np.zeros_like(E), np.ones_like(E)
    da, db, dc, dd = (np.zeros_like(E) for _ in range(4))
    logs = np.zeros_like(E)
    for n in range(1, q + 1):
        v = E - 2 * np.cos(2 * np.pi * n * p / q)
        # new = [[v,-1],[1,0]] @ [[a,b],[c,d]]
        na, nb, nc, nd = v * a - c, v * b - d, a, b
        nda, ndb, ndc, ndd = a + v * da - dc, b + v * db - dd, da, db
        a, b, c, d, da, db, dc, dd = na, nb, nc, nd, nda, ndb, ndc, ndd
        s = np.maximum.reduce([np.abs(a), np.abs(b), np.abs(c), np.abs(d)])
        big = s > 1e50
        if big.any():
            f = np.where(big, 1e-50, 1.0)
            a, b, c, d, da, db, dc, dd = (x * f for x in (a, b, c, d, da, db, dc, dd))
            logs = logs + np.where(big, 50 * np.log(10), 0.0)
    ok = logs == 0
    return a + d + 2, da + dd, ok

def f_q(E):
    tot = rho0(E)
    for p in range(1, q):
        D, dD, ok = D_and_dD(E, p)
        tot = tot + np.where(ok & (np.abs(D) < 4), np.abs(dD) * rho0(np.where(ok, D, 0)) / q, 0.0)
    return tot / q

def sample(S):
    out = np.empty(S); n = np.arange(q)
    for s in range(S):
        p = rng.integers(q); th, k = rng.random(2)
        if p == 0:
            out[s] = 2 * np.cos(2 * np.pi * th) + 2 * np.cos(2 * np.pi * k); continue
        H = np.diag(2 * np.cos(2 * np.pi * (th + n * p / q))).astype(complex)
        H += np.diag(np.ones(q - 1), 1) + np.diag(np.ones(q - 1), -1)
        H[0, q - 1] += np.exp(-2j * np.pi * k); H[q - 1, 0] += np.exp(2j * np.pi * k)
        out[s] = np.linalg.eigvalsh(H)[rng.integers(q)]
    return out

E = sample(S)
F = f_q(E)
rho = 1 / (np.pi * np.sqrt(16 - E ** 2))
L = np.log(F / rho)
def mc(x):
    return f"{x.mean():.4f} ± {x.std(ddof=1) / np.sqrt(len(x)):.4f}"
far = np.abs(E) >= 0.5
print(f"q = {q}, samples = {S}, min f_q at samples {F.min():.3g}, max {F.max():.3g}")
print(f"  moments E[E^2], E[E^4], E[E^6]: {np.mean(E**2):.3f} {np.mean(E**4):.2f} {np.mean(E**6):.1f}  (exact 4, 28, 232)")
print(f"  Ent(μ_q|ρ)              {mc(L)}")
print(f"  Ent part on |E|≥0.5     {mc(L * far)}")
print(f"  ∫ f^(3/2) ρ^(-1/2)      {mc(np.sqrt(F / rho))}")
print(f"  ∫ (E²/16)² f²/ρ         {mc((E**2/16)**2 * F / rho)}")
print("  μ_q(f>K, |E|≥0.5), K=5,10,20,50,100: " + " ".join(f"{np.mean((F > K) & far):.4f}" for K in (5, 10, 20, 50, 100)))
