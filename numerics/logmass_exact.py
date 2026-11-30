"""Round 11: exact accounting of the eigenvalues of nu_N that double precision cannot resolve.

For p != 0 and N prime, |det H_{p,t}| = 4 exactly (Lean: ThomRound11.det_chain_of_ne).  So for each
chain, sum over the unresolved eigenvalues (|lambda_num| < THR) of log|lambda_true| equals
log 4 - sum over the resolved ones of log|lambda|.  This gives the exact log-mass of nu_N carried by
eigenvalues below THR, without resolving them individually:

  M_N = N^-2 * sum_{p != 0} ( sum_resolved log|lambda| - log 4 )   (>= 0, the escaping log-mass)

(the p = 0 chains are circulants whose eigenvalues 2|1+psi(t)| cos(.) are resolved).
Also prints the count of unresolved eigenvalues per chain and their mean log|lambda|.
With argument --verify, checks one chain against mpmath at 80 digits.
"""
import numpy as np, sys
from logmass import chain

THR = 1e-12

def run(N):
    counts, defects = [], []
    for p in range(1, N):
        ev = np.linalg.eigvalsh(chain(N, p, 0))
        a = np.abs(ev)
        res = a >= THR
        counts.append(int((~res).sum()))
        defects.append(np.log(a[res]).sum() - np.log(4.0))   # = -sum_unresolved log|lambda_true|
    counts, defects = np.array(counts), np.array(defects)
    M = defects.sum() / N**2
    k = counts.sum()
    meanlog = -defects[counts > 0].sum() / k if k else float('nan')
    return counts, M, meanlog

def verify(N, p):
    import mpmath as mp
    mp.mp.dps = 80
    Hm = mp.matrix(N, N)
    for l in range(N):
        b = 1 + mp.exp(2j * mp.pi * ((p * (l + 1)) % N) / N)
        Hm[(l + 1) % N, l] = b
        Hm[l, (l + 1) % N] = mp.conj(b)
    E = mp.eighe(Hm, eigvals_only=True)
    a = sorted(abs(x) for x in E)
    return a

if __name__ == "__main__":
    if sys.argv[1:2] == ["--verify"]:
        N, p = int(sys.argv[2]), int(sys.argv[3])
        a = verify(N, p)
        print("mpmath smallest |lambda|:", [mp_str for mp_str in map(lambda x: f"{float(x):.3e}", a[:4])])
        print("mpmath sum log|lambda| =", float(sum(__import__('mpmath').log(x) for x in a)), " log4 =", np.log(4))
        ev = np.abs(np.linalg.eigvalsh(chain(N, p, 0)))
        print("numpy smallest |lambda|:", [f"{x:.3e}" for x in sorted(ev)[:4]])
        sys.exit()
    Ns = [int(a) for a in sys.argv[1:]] or [61, 101, 151, 211, 307, 401, 503, 601]
    print("N  chains_with_unresolved/(N-1)  max_unresolved_per_chain  mean_log|lambda|_unresolved  M_N  N*M_N")
    for N in Ns:
        c, M, ml = run(N)
        print(f"{N:4d}  {np.mean(c > 0):.3f}  {c.max()}  {ml:.2f}  {M:.5f}  {N*M:.3f}", flush=True)
