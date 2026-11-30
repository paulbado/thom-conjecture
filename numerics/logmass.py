"""Round 11: logarithmic mass of nu_N near 0, for N an odd prime.

nu_N is the normalized eigenvalue counting measure of A on H_3(Z/N).  By the chain decomposition
(ThomLean/ZeroLevel/Chain.lean) its spectrum is the union of the spectra of the N^2 chiral chains
H_{p,t}.  For p != 0, H_{p,t+p} is a cyclic shift of H_{p,t}, so its spectrum does not depend on t;
hence nu_N = N^-3 [ N * sum_{p!=0} spec H_{p,0} + sum_t spec H_{0,t} ].

Prints, for delta in DELTAS,  L_delta(N) = int_{|E|<delta} |log|E|| d nu_N,
the exact value  int log|E| d nu_N = 2 log 2 / N  (Lean: ThomRound11.integral_log_nuQ_eq) as a check,
and the smallest |eigenvalue|.

Double precision cannot resolve the smallest eigenvalues (they are rounded up to ~1e-16), so the
computed L_delta are lower bounds.  The exact identity gives the total rounding defect
  defect = int log|E| d nu_N (computed) - 2 log 2 / N  >= 0 (essentially),
and since it comes from eigenvalues below ~1e-14, L_delta + defect is the corrected value for every
delta >= 1e-4 (column Lc_1e-4).
"""
import numpy as np, sys

DELTAS = [1e-1, 1e-2, 1e-3, 1e-4]

def chain(N, p, t):
    n = np.arange(N)
    b = 1 + np.exp(2j*np.pi*((t + p*(n+1)) % N)/N)      # bond c(n) between n and n+1
    H = np.zeros((N, N), complex)
    H[(n+1) % N, n] = b                                   # (H xi)(l) = c(l-1) xi(l-1) + ...
    H[n, (n+1) % N] = np.conj(b)
    return H

def spectrum(N):
    ev, w = [], []
    for p in range(1, N):
        ev.append(np.linalg.eigvalsh(chain(N, p, 0))); w.append(np.full(N, float(N)))
    for t in range(N):
        ev.append(np.linalg.eigvalsh(chain(N, 0, t))); w.append(np.ones(N))
    return np.concatenate(ev), np.concatenate(w) / N**3

if __name__ == "__main__":
    Ns = [int(a) for a in sys.argv[1:]] or [31, 61, 101, 151, 211, 307, 401]
    print("N  check(int log|E| * N / (2 log2))  min|E|  " + "  ".join(f"L_{d:g}" for d in DELTAS)
          + "  defect  Lc_1e-4")
    for N in Ns:
        ev, w = spectrum(N)
        a = np.abs(ev)
        lg = np.log(a)
        chk = np.sum(w*lg) * N / (2*np.log(2))
        Ls = [np.sum(w[a < d] * -lg[a < d]) for d in DELTAS]
        defect = np.sum(w*lg) - 2*np.log(2)/N
        print(f"{N:4d}  {chk:.6f}  {a.min():.3e}  " + "  ".join(f"{L:.5f}" for L in Ls)
              + f"  {defect:.5f}  {Ls[-1] + defect:.5f}", flush=True)
