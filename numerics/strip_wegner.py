"""Round 12: the Wegner estimate at the level-spacing scale for the strip model.

sigma_W = E_{theta,alpha} (1/W) sum_k delta_{E_k},  E_k = eigenvalues of the W x W matrix
H_W(theta, alpha) = J + diag(2 cos 2 pi (theta + j alpha)), j = 0..W-1, J = Dirichlet path Laplacian.
(The Lean strip measure sigma_{W,N} is the Riemann sum of this over the grid (theta,alpha) in (Z/N)^2/N.)

Fejer domination (Lean: ThomStrip.fejer_dom) gives F_n^{mu_A} <= 2 F_n^{sigma_{2W}} for n <= 2W, so mu_A << Leb
follows if sigma_W is uniformly integrable *at its own scale* ~ 1/W, away from E = 0.

For window size c/W this script prints, on |E| >= EPS:
  T(K) = sum of sigma_W(I) over windows I with sigma_W(I)/|I| > K    (UI tail; must -> 0 as K -> oo uniformly in W)
and, for the eigenvalues falling in windows with density > KMECH, the share with small phase velocity
|d_theta E| < 0.1 * median and with small flux velocity |d_alpha E| < 0.1 * median (Hellmann-Feynman).
Monte Carlo: S samples of (theta, alpha); Poisson noise per window ~ 1/sqrt(S c d).
"""
import numpy as np, sys

EPS = 0.5
KS = [2, 3, 5, 10, 20]
KMECH = 3

def run(W, S, c, rng):
    j = np.arange(W)
    off = np.ones(W - 1)
    ev_all, vth_all, val_all = [], [], []
    for _ in range(S):
        th, al = rng.random(), rng.random()
        ph = 2 * np.pi * (th + j * al)
        H = np.diag(2 * np.cos(ph)) + np.diag(off, 1) + np.diag(off, -1)
        ev, U = np.linalg.eigh(H)
        u2 = U ** 2
        s = -4 * np.pi * np.sin(ph)
        vth_all.append(s @ u2)
        val_all.append((s * j) @ u2)
        ev_all.append(ev)
    ev = np.concatenate(ev_all); vth = np.abs(np.concatenate(vth_all)); val = np.abs(np.concatenate(val_all))
    wgt = 1.0 / (S * W)
    h = c / W
    edges = np.arange(-4.0, 4.0 + h, h)
    idx = np.clip(np.searchsorted(edges, ev) - 1, 0, len(edges) - 2)
    mass = np.bincount(idx, minlength=len(edges) - 1) * wgt
    centers = (edges[:-1] + edges[1:]) / 2
    keep = np.abs(centers) >= EPS
    dens = mass / h
    tails = [mass[keep & (dens > K)].sum() for K in KS]
    hot = keep[idx] & (dens[idx] > KMECH)
    mth, mal = np.median(vth), np.median(val)
    sth = vth < 0.1 * mth; sal = val < 0.1 * mal
    def share(m):
        return (m & hot).sum() / max(hot.sum(), 1), (m & keep[idx]).sum() / max(keep[idx].sum(), 1)
    return dict(tails=tails, maxd=dens[keep].max(), mth=mth, mal=mal,
                th=share(sth), al=share(sal), both=share(sth & sal),
                noise=1 / np.sqrt(S * c))

if __name__ == "__main__":
    c = float(sys.argv[1]) if len(sys.argv) > 1 else 4.0
    Ws = [int(a) for a in sys.argv[2:]] or [32, 64, 128, 256, 512]
    rng = np.random.default_rng(12)
    print(f"window c/W with c = {c}; |E| >= {EPS}; T(K) for K = {KS}")
    print("W  S  rel.noise  " + "  ".join(f"T({K})" for K in KS) +
          "  max_dens  med|dthE|  med|daE|  [hot/all share: |dthE| small, |daE| small, both]")
    for W in Ws:
        S = max(400, int(4e5 / W))
        r = run(W, S, c, rng)
        print(f"{W:4d} {S:5d}  {r['noise']:.3f}  " + "  ".join(f"{t:.4f}" for t in r['tails']) +
              f"  {r['maxd']:.2f}  {r['mth']:.3g}  {r['mal']:.3g}  "
              f"[{r['th'][0]:.2f}/{r['th'][1]:.2f}, {r['al'][0]:.2f}/{r['al'][1]:.2f}, {r['both'][0]:.3f}/{r['both'][1]:.3f}]",
              flush=True)
