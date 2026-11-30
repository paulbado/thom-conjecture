import ThomLean.Round11.CyclicDet
import ThomLean.Round10.DetLower
import ThomLean.Round9.LogDet

/-!
# Round 11: exact determinants of the finite Heisenberg quotients

For an odd prime `N = n+1`:

* `det_adjC_eq` : `det A_N = ∏_{p,t} det H_{p,t}` (block decomposition by the chain vectors
  `F^{p,t}_{δ_l}`, which are orthogonal with norm `N²`, `ThomZeroLevel.ip_Fv`, and intertwine `A`
  with the chain operators, `ThomZeroLevel.cAdj_Fv`);
* `det_chain` : `det H_{p,t} = ∏ c + conj ∏ c` (`ThomRound11.det_cyc`);
* `prod_bond_of_ne` : for `p ≠ 0`, `∏_n c(n) = ∏_{m ∈ ℤ/N} (1 + ψ m) = 2`, so `det H_{p,t} = 4`;
* `norm_det_chain_zero` : for `p = 0`, `|det H_{0,t}| = 2 |1 + ψ t|^N`;
* `log_abs_det_adj` : `log |det A_N| = 2 N² log 2`;
* `integral_log_nuQ_eq` : **`∫ log|E| dν_N = 2 log 2 / N`** exactly.

So the finite-volume Fuglede–Kadison determinants converge to `1` at rate `2 log 2 / N`; together with
`ThomRound10.integral_log_muA_nonneg` this reduces `Δ(A) = 1` to the absence of escaping
logarithmic mass at `0` (no `log`-mass of `ν_N` concentrating at `0`), which is **not** proved.
-/

noncomputable section

namespace ThomRound11

open ThomHeisenberg ThomExistence ThomZeroLevel ThomNoAtoms
open MeasureTheory Matrix Finset ComplexConjugate

set_option linter.unusedSectionVars false

variable {n : ℕ}

local notation "N" => n + 1

/-- Complexified adjacency matrix of `H₃(ℤ/N)`. -/
def adjC (n : ℕ) : Matrix (QPt (n + 1)) (QPt (n + 1)) ℂ :=
  (adj (quotAct (n + 1))).map (fun x : ℝ => (x : ℂ))

/-- Columns: the chain vectors `F^{p,t}_{δ_l}`, indexed by `(p,t,l)`. -/
def Bm (n : ℕ) : Matrix (QPt (n + 1)) (QPt (n + 1)) ℂ := fun g k =>
  Fv k.1 k.2.1 (Pi.single k.2.2 1) g

/-- Block-diagonal chain matrix. -/
def Dm (n : ℕ) : Matrix (QPt (n + 1)) (QPt (n + 1)) ℂ := fun k k' =>
  if k.1 = k'.1 ∧ k.2.1 = k'.2.1 then cyc (bond k.1 k.2.1) k.2.2 k'.2.2 else 0

lemma chainH_single (p t l' x : ZMod (n + 1)) :
    chainH p t (Pi.single l' 1) x = cyc (bond p t) x l' := by
  simp only [chainH, cyc, Pi.single_apply, @eq_comm _ l']
  by_cases h1 : x - 1 = l' <;> by_cases h2 : x + 1 = l' <;> simp [h1, h2]

lemma Fv_apply (p t : ZMod (n + 1)) (ξ : ZMod (n + 1) → ℂ) (g : QPt (n + 1)) :
    Fv p t ξ g = ξ (-g.1 - g.2.1) * ψ (phase p t g) := rfl

/-- **Intertwining as matrices**: `A B = B D`. -/
theorem adjC_mul_Bm (hodd : Odd (n + 1)) : adjC n * Bm n = Bm n * Dm n := by
  ext g k'
  obtain ⟨p', t', l'⟩ := k'
  have lhs : (adjC n * Bm n) g (p', t', l') =
      cAdj (quotAct (n + 1)) (Fv p' t' (Pi.single l' 1)) g := by
    rw [cAdj_eq]; simp [adjC, Bm, Matrix.mul_apply]
  rw [lhs, cAdj_Fv hodd, Fv_apply, chainH_single]
  simp only [Matrix.mul_apply, Bm, Dm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p']
  · rw [Finset.sum_eq_single t']
    · simp only [and_self, ite_true, Fv_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (-g.1 - g.2.1)]
      · simp; ring
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro t _ ht; simp [ht]
    · simp
  · intro p _ hp; simp [hp]
  · simp

/-- **Orthogonality as matrices**: `Bᴴ B = N² · 1`. -/
theorem conjTranspose_Bm_mul : (Bm n)ᴴ * Bm n = ((n + 1 : ℕ) : ℂ) ^ 2 • (1 : Matrix _ _ ℂ) := by
  ext k k'
  obtain ⟨p, t, l⟩ := k
  obtain ⟨p', t', l'⟩ := k'
  have h := ip_Fv p t p' t' (Pi.single l (1 : ℂ)) (Pi.single l' 1)
  have hip : ip (Pi.single l (1 : ℂ)) (Pi.single l' (1 : ℂ)) = if l = l' then 1 else 0 := by
    simp only [ip, Pi.single_apply]
    by_cases hl : l = l'
    · subst hl; rw [Finset.sum_eq_single l] <;> simp_all
    · rw [Finset.sum_eq_zero]; · simp [hl]
      intro x _; by_cases hx : x = l <;> simp_all
  rw [hip] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, Bm, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Prod.mk.injEq, RCLike.star_def]
  simp only [ip] at h
  rw [h]
  push_cast
  by_cases hp : p = p' <;> by_cases ht : t = t' <;> by_cases hl : l = l' <;> simp [hp, ht, hl]

lemma det_Bm_ne_zero : (Bm n).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (conjTranspose_Bm_mul (n := n))
  rw [det_mul, det_conjTranspose, h, mul_zero, det_smul, det_one, mul_one] at this
  have hN : ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
  exact pow_ne_zero _ hN this.symm

theorem det_adjC_eq_det_Dm (hodd : Odd (n + 1)) : (adjC n).det = (Dm n).det := by
  have h := congrArg Matrix.det (adjC_mul_Bm hodd)
  rw [det_mul, det_mul, mul_comm] at h
  exact mul_left_cancel₀ det_Bm_ne_zero h

/-- Reindexing `(p,t,l) ↦ (l,(p,t))`. -/
def eIdx (n : ℕ) : QPt (n + 1) ≃ ZMod (n + 1) × (ZMod (n + 1) × ZMod (n + 1)) where
  toFun k := (k.2.2, (k.1, k.2.1))
  invFun k := (k.2.1, k.2.2, k.1)
  left_inv _k := rfl
  right_inv _k := rfl

theorem det_Dm : (Dm n).det = ∏ pt : ZMod (n + 1) × ZMod (n + 1), (cyc (bond pt.1 pt.2)).det := by
  have : Dm n = (blockDiagonal fun pt : ZMod (n + 1) × ZMod (n + 1) => cyc (bond pt.1 pt.2)).submatrix
      (eIdx n) (eIdx n) := by
    ext k k'
    obtain ⟨p, t, l⟩ := k
    obtain ⟨p', t', l'⟩ := k'
    simp only [Dm, submatrix_apply, eIdx, Equiv.coe_fn_mk, blockDiagonal_apply, Prod.mk.injEq]
  rw [this, det_submatrix_equiv_self, det_blockDiagonal]

/-- **Block decomposition of the determinant.** -/
theorem det_adjC_eq (hodd : Odd (n + 1)) :
    (adjC n).det = ∏ pt : ZMod (n + 1) × ZMod (n + 1), (cyc (bond pt.1 pt.2)).det := by
  rw [det_adjC_eq_det_Dm hodd, det_Dm]

/-- `ψ 1 = exp(2πi/N)` is a primitive `N`-th root of unity. -/
lemma isPrimitiveRoot_psi_one : IsPrimitiveRoot (ψ (1 : ZMod (n + 1))) (n + 1) := by
  have h : ZMod.stdAddChar ((1 : ℤ) : ZMod (n + 1)) = _ := ZMod.stdAddChar_coe 1
  simp only [Int.cast_one, mul_one] at h
  rw [show (ψ (1 : ZMod (n + 1))) = ZMod.stdAddChar (1 : ZMod (n + 1)) from rfl, h]
  have := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  push_cast at this ⊢
  exact this

lemma psi_natCast (k : ℕ) : ψ ((k : ZMod (n + 1))) = ψ (1 : ZMod (n + 1)) ^ k := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one]

/-- `∏_{m ∈ ℤ/N} (1 + ψ m) = 2` for odd `N`. -/
theorem prod_one_add_psi (hodd : Odd (n + 1)) :
    ∏ m : ZMod (n + 1), (1 + ψ m) = 2 := by
  have h := ThomRound9.prod_one_add_root hodd (isPrimitiveRoot_psi_one (n := n))
  rw [← h, ← Fin.prod_univ_eq_prod_range (fun k => 1 + ψ (1 : ZMod (n + 1)) ^ k) (n + 1)]
  refine Finset.prod_congr rfl fun m _ => ?_
  show 1 + ψ m = 1 + ψ (1 : ZMod (n + 1)) ^ (m : Fin (n + 1)).val
  rw [← psi_natCast]
  congr 2
  exact (ZMod.natCast_zmod_val m).symm

lemma one_add_psi_ne_zero (hodd : Odd (n + 1)) (m : ZMod (n + 1)) : 1 + ψ m ≠ 0 := by
  intro h
  have := prod_one_add_psi hodd
  rw [Finset.prod_eq_zero (Finset.mem_univ m) h] at this
  norm_num at this

/-- **Determinant of a chain block.** -/
theorem det_chain (hodd : Odd (n + 1)) (hn : 2 ≤ n) (p t : ZMod (n + 1)) :
    (cyc (bond p t)).det = ∏ l, bond p t l + conj (∏ l, bond p t l) :=
  det_cyc hodd hn _

/-- For `p ≠ 0` (`N` prime) the bonds run over all `1 + ψ m`, so `∏_n c(n) = 2`. -/
theorem prod_bond_of_ne [Fact (Nat.Prime (n + 1))] (hodd : Odd (n + 1)) {p : ZMod (n + 1)}
    (hp : p ≠ 0) (t : ZMod (n + 1)) : ∏ l, bond p t l = 2 := by
  have hinj : Function.Injective (fun l : ZMod (n + 1) => t + p * (l + 1)) := by
    intro a b hab
    have := mul_left_cancel₀ hp (add_left_cancel hab)
    exact add_right_cancel this
  have hbij := (Finite.injective_iff_bijective).1 hinj
  rw [← prod_one_add_psi hodd]
  exact Fintype.prod_bijective _ hbij _ _ fun l => rfl

theorem det_chain_of_ne [Fact (Nat.Prime (n + 1))] (hodd : Odd (n + 1)) (hn : 2 ≤ n)
    {p : ZMod (n + 1)} (hp : p ≠ 0) (t : ZMod (n + 1)) : (cyc (bond p t)).det = 4 := by
  rw [det_chain hodd hn, prod_bond_of_ne hodd hp, map_ofNat]
  norm_num

/-- `(1 + ψ t)^N` is real: `1 + ψ t = ψ(ht) (ψ(-ht) + ψ(ht))` with `h = 1/2`. -/
lemma conj_one_add_psi_pow (hodd : Odd (n + 1)) (t : ZMod (n + 1)) :
    conj ((1 + ψ t) ^ (n + 1)) = (1 + ψ t) ^ (n + 1) := by
  set h := half (n + 1)
  have hh : 2 * h = 1 := two_mul_half hodd
  set c := ψ (-(h * t)) + ψ (h * t)
  have hc : conj c = c := by
    simp only [c, map_add, ← AddChar.map_neg_eq_conj, neg_neg]; ring
  have hfac : 1 + ψ t = ψ (h * t) * c := by
    simp only [c, mul_add, ← AddChar.map_add_eq_mul]
    rw [add_neg_cancel, AddChar.map_zero_eq_one]
    congr 2
    linear_combination (-t) * hh
  have hpow : ψ (h * t) ^ (n + 1) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp
  rw [hfac, mul_pow, hpow, one_mul, map_pow, hc]

/-- For `p = 0`: `|det H_{0,t}| = 2 |1 + ψ t|^N`. -/
theorem norm_det_chain_zero (hodd : Odd (n + 1)) (hn : 2 ≤ n) (t : ZMod (n + 1)) :
    ‖(cyc (bond 0 t)).det‖ = 2 * ‖1 + ψ t‖ ^ (n + 1) := by
  have hb : ∏ l, bond (0 : ZMod (n + 1)) t l = (1 + ψ t) ^ (n + 1) := by
    simp [bond, Finset.prod_const, ZMod.card]
  rw [det_chain hodd hn, hb, conj_one_add_psi_pow hodd, ← two_mul, norm_mul, norm_pow]
  norm_num

lemma sum_log_norm_one_add_psi (hodd : Odd (n + 1)) :
    ∑ t : ZMod (n + 1), Real.log ‖1 + ψ t‖ = Real.log 2 := by
  rw [← Real.log_prod (fun t _ => norm_ne_zero_iff.2 (one_add_psi_ne_zero hodd t)),
    ← norm_prod, prod_one_add_psi hodd]
  norm_num

lemma det_adj_cast : (((adj (quotAct (n + 1))).det : ℝ) : ℂ) = (adjC n).det :=
  RingHom.map_det Complex.ofRealHom (adj (quotAct (n + 1)))

/-- **Exact log-determinant**: `log |det A_N| = 2 N² log 2` for an odd prime `N ≥ 3`. -/
theorem log_abs_det_adj [Fact (Nat.Prime (n + 1))] (hodd : Odd (n + 1)) (hn : 2 ≤ n) :
    Real.log |(adj (quotAct (n + 1))).det| = 2 * ((n : ℝ) + 1) ^ 2 * Real.log 2 := by
  have hnorm : |(adj (quotAct (n + 1))).det| = ‖(adjC n).det‖ := by
    rw [← det_adj_cast, Complex.norm_real, Real.norm_eq_abs]
  have hne : ∀ pt : ZMod (n + 1) × ZMod (n + 1), ‖(cyc (bond pt.1 pt.2)).det‖ ≠ 0 := by
    rintro ⟨p, t⟩
    by_cases hp : p = 0
    · subst hp
      rw [norm_det_chain_zero hodd hn]
      exact mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (one_add_psi_ne_zero hodd t)))
    · rw [det_chain_of_ne hodd hn hp]; norm_num
  rw [hnorm, det_adjC_eq hodd, norm_prod, Real.log_prod (fun pt _ => hne pt),
    Fintype.sum_prod_type, Fintype.sum_eq_add_sum_compl (0 : ZMod (n + 1))]
  have h0 : ∑ t : ZMod (n + 1), Real.log ‖(cyc (bond 0 t)).det‖ =
      2 * ((n : ℝ) + 1) * Real.log 2 := by
    simp_rw [norm_det_chain_zero hodd hn]
    have : ∀ t : ZMod (n + 1), Real.log (2 * ‖1 + ψ t‖ ^ (n + 1)) =
        Real.log 2 + ((n : ℝ) + 1) * Real.log ‖1 + ψ t‖ := by
      intro t
      rw [Real.log_mul two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (one_add_psi_ne_zero hodd t))),
        Real.log_pow]
      push_cast; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_log_norm_one_add_psi hodd, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  have h1 : ∑ p ∈ ({0}ᶜ : Finset (ZMod (n + 1))), ∑ t : ZMod (n + 1),
      Real.log ‖(cyc (bond p t)).det‖ = ((n : ℝ)) * ((n : ℝ) + 1) * Real.log 4 := by
    rw [Finset.sum_congr rfl (g := fun _ => ((n : ℝ) + 1) * Real.log 4)]
    · rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton, ZMod.card, nsmul_eq_mul]
      simp; ring
    · intro p hp
      have hp' : p ≠ 0 := by simpa using hp
      simp_rw [det_chain_of_ne hodd hn hp']
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      norm_num
  rw [h0, h1, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- **Exact finite-volume Fuglede–Kadison determinant**: for an odd prime `N = n + 1 ≥ 3`,
`∫ log|E| dν_N = 2 log 2 / N`. -/
theorem integral_log_nuQ_eq [Fact (Nat.Prime (n + 1))] (hodd : Odd (n + 1)) (hn : 2 ≤ n) :
    ∫ E, Real.log |E| ∂ThomZeroLevel.nuQ n = 2 * Real.log 2 / ((n : ℝ) + 1) := by
  rw [ThomRound10.integral_nuQ_avg n (g := fun E => Real.log |E|)
    (Real.measurable_log.comp continuous_abs.measurable)]
  set hA := adj_isHermitian (quotAct_rev (n + 1))
  have hdet : (adj (quotAct (n + 1))).det = ∏ j, hA.eigenvalues j := by
    rw [hA.det_eq_prod_eigenvalues]; simp
  have hne : ∀ j, |hA.eigenvalues j| ≠ 0 := by
    intro j h
    have h0 : (adj (quotAct (n + 1))).det = 0 := by
      rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ j) (abs_eq_zero.1 h)
    have := log_abs_det_adj hodd hn
    rw [h0, abs_zero, Real.log_zero] at this
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 < 2 * ((n : ℝ) + 1) ^ 2 * Real.log 2 := by positivity
    linarith
  rw [← Real.log_prod (fun j _ => hne j), ← Finset.abs_prod, ← hdet, log_abs_det_adj hodd hn]
  field_simp

end ThomRound11
