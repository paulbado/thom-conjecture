"""Round 12: cross-validated maximal density of sigma_W at the level-spacing scale, by energy region.

Same model as strip_wegner.py.  Samples are split in two halves A, B.  For each region |E| >= eps
the windows (width c/W) with the 20 largest densities in A are re-evaluated in B: this removes the
upward bias of a maximum over many noisy windows.  Prints that unbiased maximum, the 99% quantile
of the window densities, and (for comparison) the mean density 1/8 scale.
"""
import numpy as np, sys

def sample(W, S, rng):
    j = np.arange(W); off = np.ones(W - 1)
    out = np.empty((S, W))
    for s in range(S):
        th, al = rng.random(), rng.random()
        H = np.diag(2 * np.cos(2 * np.pi * (th + j * al))) + np.diag(off, 1) + np.diag(off, -1)
        out[s] = np.linalg.eigvalsh(H)
    return out

def dens(ev, W, c):
    h = c / W
    edges = np.arange(-4.0, 4.0 + h, h)
    cnt = np.histogram(ev.ravel(), edges)[0]
    return (edges[:-1] + edges[1:]) / 2, cnt / (ev.size * h)

if __name__ == "__main__":
    c = float(sys.argv[1]); S = int(sys.argv[2]); Ws = [int(a) for a in sys.argv[3:]]
    rng = np.random.default_rng(1212)
    print(f"c = {c}, S = {S} per half")
    print("W  eps  cv_max  argmax_E  q99  q50")
    for W in Ws:
        A, B = sample(W, S, rng), sample(W, S, rng)
        x, dA = dens(A, W, c); _, dB = dens(B, W, c)
        for eps in [0.25, 0.5, 1.0, 2.0]:
            k = np.abs(x) >= eps
            top = np.argsort(np.where(k, dA, -1))[-20:]
            i = top[np.argmax(dB[top])]
            d = (dA + dB)[k] / 2
            print(f"{W:5d} {eps:4.2f}  {dB[i]:.3f}  {x[i]:+.3f}  {np.quantile(d, .99):.3f}  {np.quantile(d, .5):.3f}", flush=True)
