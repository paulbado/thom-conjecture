"""Round 10: band-width distribution of the critical almost Mathieu operator at flux p/q (q prime).
Each of the q bands of N_{p/q} carries IDS mass 1/q, so μ_q = (1/q)Σ_p N_{p/q} gives every band of
every p the same mass 1/q². On a band of width w the density of N_{p/q} averages (1/q)/w, so the
local density of μ_q there is ≈ 1/(q² w) (plus overlapping bands of other p).
Band edges: D_p(E) = 4 at Bloch phases (0,0) and D_p(E) = -4 at θ = 1/(2q), k = 1/2.
Prints quantiles of q²w over all (p, band), and the share of bands with q²w < c.
Usage: python3 bandwidths.py q [q ...]"""
import sys, numpy as np
def widths(p, q):
    n = np.arange(q)
    def ev(th, k):
        H = np.diag(2 * np.cos(2 * np.pi * (th + n * p / q))).astype(complex)
        H += np.diag(np.ones(q - 1), 1) + np.diag(np.ones(q - 1), -1)
        H[0, q - 1] += np.exp(-2j * np.pi * k); H[q - 1, 0] += np.exp(2j * np.pi * k)
        return np.linalg.eigvalsh(H)
    a, b = ev(0, 0), ev(1 / (2 * q), 0.5)
    return np.abs(a - b), (a + b) / 2
for q in map(int, sys.argv[1:]):
    res = [widths(p, q) for p in range(1, q)]
    w = np.concatenate([r[0] for r in res]); cen = np.concatenate([r[1] for r in res])
    s = q * q * w
    qs = np.quantile(s, [0.1, 0.25, 0.5, 0.75, 0.9])
    sh = " ".join(f"{np.mean(s < c):.3f}" for c in (1, 0.1, 0.01, 1e-4, 1e-8))
    print(f"q={q:4d} total width·q/(q-1) {q*w.sum()/(q-1):.3f}; q²w quantiles 10/25/50/75/90%: "
          + " ".join(f"{x:.3g}" for x in qs) + f"; share q²w < 1, 0.1, 0.01, 1e-4, 1e-8: {sh}"
          + f"; mean log(q²w) {np.mean(np.log(np.maximum(s, 1e-300))):.3f}")
    for lo, hi in ((0, 0.5), (0.5, 1.5), (1.5, 2.5), (2.5, 4)):
        m = (np.abs(cen) >= lo) & (np.abs(cen) < hi)
        print(f"     |E| in [{lo},{hi}): bands {m.sum():6d}, share q²w < 1, 0.01, 1e-4: "
              + " ".join(f"{np.mean(s[m] < c):.3f}" for c in (1, 0.01, 1e-4))
              + f", mean log(q²w) {np.mean(np.log(np.maximum(s[m], 1e-300))):.3f}")
