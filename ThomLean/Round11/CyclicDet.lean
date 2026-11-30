import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Round 11: determinant of an odd cyclic chiral chain

For odd `N = n+1 ≥ 3` and bonds `b : ℤ/N → ℂ`, the cyclic chiral matrix
`cyc b l l' = [l' = l-1] b(l-1) + [l' = l+1] conj(b l)` (zero diagonal, the matrix of the chain
operator `(Hξ)(l) = b(l-1) ξ(l-1) + conj(b l) ξ(l+1)`) has

`det (cyc b) = ∏_l b l + conj (∏_l b l) = 2 Re ∏_l b l`  (`det_cyc`).

Only the two rotations contribute to the Leibniz expansion (`perm_shift_cases`): a permutation
moving every site by `±1` moves `k` sites by `+1` with `2k ≡ N ≡ 0`, so `k ∈ {0, N}`; both
rotations are `N`-cycles, of sign `+1` for odd `N`.
-/

noncomputable section

namespace ThomRound11

open Matrix Finset ComplexConjugate

variable {n : ℕ}

/-- The cyclic chiral matrix on `ℤ/(n+1)`. -/
def cyc (b : ZMod (n + 1) → ℂ) : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℂ := fun l l' =>
  (if l' = l - 1 then b (l - 1) else 0) + (if l' = l + 1 then conj (b l) else 0)

lemma one_ne_neg_one (hn : 2 ≤ n) : (1 : ZMod (n + 1)) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (n + 1)) = 0 := by
    have : (2 : ZMod (n + 1)) = 0 := by linear_combination h
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- A permutation moving every site by `±1` is one of the two rotations (odd `N ≥ 3`). -/
theorem perm_shift_cases (hodd : Odd (n + 1)) (σ : Equiv.Perm (ZMod (n + 1)))
    (hσ : ∀ i, σ i = i + 1 ∨ σ i = i - 1) :
    (∀ i, σ i = i + 1) ∨ (∀ i, σ i = i - 1) := by
  classical
  set S := univ.filter (fun i => σ i = i + 1)
  have hsum : ∑ i, (σ i - i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => i), sub_self]
  have hsplit : ∑ i, (σ i - i) = (S.card : ZMod (n + 1)) - ((univ.filter
      (fun i => ¬ σ i = i + 1)).card : ZMod (n + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => σ i = i + 1)]
    have h1 : ∑ i ∈ S, (σ i - i) = ∑ _i ∈ S, (1 : ZMod (n + 1)) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]; ring
    have h2 : ∑ i ∈ univ.filter (fun i => ¬ σ i = i + 1), (σ i - i) =
        ∑ _i ∈ univ.filter (fun i => ¬ σ i = i + 1), (-1 : ZMod (n + 1)) :=
      Finset.sum_congr rfl fun i hi => by
        rcases hσ i with h | h
        · exact absurd h (Finset.mem_filter.1 hi).2
        · rw [h]; ring
    rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hcard : S.card + (univ.filter (fun i => ¬ σ i = i + 1)).card = n + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have hk : ((2 * S.card : ℕ) : ZMod (n + 1)) = 0 := by
    have hN : (n : ZMod (n + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
    have e : (S.card : ZMod (n + 1)) + ((univ.filter (fun i => ¬ σ i = i + 1)).card : ZMod (n + 1))
        = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod (n + 1)) hcard
      push_cast at this
      rw [this, hN]
    rw [hsplit] at hsum
    push_cast
    linear_combination hsum + e
  rw [ZMod.natCast_eq_zero_iff] at hk
  have hcop : Nat.Coprime (n + 1) 2 := hodd.coprime_two_right
  have hdvd : n + 1 ∣ S.card := hcop.dvd_of_dvd_mul_left hk
  have hle : S.card ≤ n + 1 := by
    have := Finset.card_le_univ S; simpa [ZMod.card] using this
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · right
    intro i
    rcases hσ i with h | h
    · have : i ∈ S := Finset.mem_filter.2 ⟨mem_univ _, h⟩
      rw [Finset.card_eq_zero] at h0; simp [h0] at this
    · exact h
  · left
    have hS : S.card = n + 1 := le_antisymm hle (Nat.le_of_dvd hpos hdvd)
    have hSu : S = univ := Finset.eq_univ_of_card S (by simpa [ZMod.card] using hS)
    intro i
    have : i ∈ S := by rw [hSu]; exact mem_univ _
    exact (Finset.mem_filter.1 this).2

lemma addRight_pow (a : ZMod (n + 1)) (k : ℕ) :
    (Equiv.addRight a) ^ k = Equiv.addRight (k • a) := by
  induction k with
  | zero => ext i; simp
  | succ k ih => rw [pow_succ, ih]; ext i; simp [add_assoc]; ring

/-- The rotation has sign `1`: it has odd order `n+1`. -/
lemma sign_addRight_one (hodd : Odd (n + 1)) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod (n + 1))) = 1 := by
  have hpow : (Equiv.addRight (1 : ZMod (n + 1))) ^ (n + 1) = 1 := by
    rw [addRight_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self]; ext i; simp
  have h := congrArg Equiv.Perm.sign hpow
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (1 : ZMod (n + 1)))) with h1 | h1
  · exact h1
  · rw [h1, hodd.neg_one_pow] at h
    exact absurd h (by decide)

lemma addRight_neg_one_eq :
    (Equiv.addRight (-1 : ZMod (n + 1))) = (Equiv.addRight (1 : ZMod (n + 1)))⁻¹ := by
  ext i; simp [sub_eq_add_neg]

lemma sign_addRight_neg_one (hodd : Odd (n + 1)) :
    Equiv.Perm.sign (Equiv.addRight (-1 : ZMod (n + 1))) = 1 := by
  rw [addRight_neg_one_eq, Equiv.Perm.sign_inv, sign_addRight_one hodd]

/-- **Determinant of the odd cyclic chiral chain.** -/
theorem det_cyc (hodd : Odd (n + 1)) (hn : 2 ≤ n) (b : ZMod (n + 1) → ℂ) :
    (cyc b).det = ∏ l, b l + conj (∏ l, b l) := by
  classical
  have h1 := one_ne_neg_one hn
  have h2ne : ∀ i : ZMod (n + 1), i + 1 ≠ i - 1 := fun i h => h1 (by linear_combination h)
  have h2ne' : ∀ i : ZMod (n + 1), i ≠ i + 1 + 1 := fun i h => by
    have : (1 : ZMod (n + 1)) + 1 = 0 := by linear_combination -h
    exact h1 (by linear_combination this)
  set σ₁ := Equiv.addRight (1 : ZMod (n + 1))
  set σ₂ := Equiv.addRight (-1 : ZMod (n + 1))
  have hne12 : σ₁ ≠ σ₂ := by
    intro h; apply h1
    have := congrArg (fun σ : Equiv.Perm (ZMod (n + 1)) => σ 0) h
    simpa [σ₁, σ₂] using this
  rw [det_apply]
  rw [Finset.sum_eq_add_of_mem σ₁ σ₂ (mem_univ _) (mem_univ _) hne12]
  · -- the two rotations
    have e1 : ∏ i, cyc b (σ₁ i) i = ∏ l, b l := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hb : ¬ (i = i + 1 + 1) := h2ne' i
      show (if i = (i + 1) - 1 then b ((i + 1) - 1) else 0) +
        (if i = (i + 1) + 1 then conj (b (i + 1)) else 0) = b i
      rw [add_sub_cancel_right, if_pos rfl, if_neg hb, add_zero]
    have e2 : ∏ i, cyc b (σ₂ i) i = ∏ l, conj (b l) := by
      have : ∀ i, cyc b (σ₂ i) i = conj (b (i - 1)) := by
        intro i
        have ha : ¬ (i = i + -1 - 1) := by
          intro h; apply h2ne' (i + -1 - 1); linear_combination -h
        have hb : i = i + -1 + 1 := by ring
        show (if i = (i + -1) - 1 then b ((i + -1) - 1) else 0) +
          (if i = (i + -1) + 1 then conj (b (i + -1)) else 0) = conj (b (i - 1))
        rw [if_neg ha, if_pos hb, zero_add, show i + -1 = i - 1 by ring]
      rw [Finset.prod_congr rfl fun i _ => this i]
      exact (Equiv.subRight (1 : ZMod (n + 1))).prod_comp (fun l => conj (b l))
    rw [e1, e2, sign_addRight_one hodd, sign_addRight_neg_one hodd, map_prod]
    simp
  · -- every other permutation contributes `0`
    intro σ _ hσ
    have hnot : ¬ ∀ i, σ i = i + 1 ∨ σ i = i - 1 := by
      intro h
      rcases perm_shift_cases hodd σ h with h' | h'
      · exact hσ.1 (Equiv.ext fun i => by simp [σ₁, h' i])
      · exact hσ.2 (Equiv.ext fun i => by simp [σ₂, h' i, sub_eq_add_neg])
    push Not at hnot
    obtain ⟨i, hi1, hi2⟩ := hnot
    have hz : cyc b (σ i) i = 0 := by
      have ha : ¬ (i = σ i - 1) := fun h => hi1 (by linear_combination -h)
      have hb : ¬ (i = σ i + 1) := fun h => hi2 (by linear_combination -h)
      show (if i = σ i - 1 then b (σ i - 1) else 0) +
        (if i = σ i + 1 then conj (b (σ i)) else 0) = 0
      rw [if_neg ha, if_neg hb, add_zero]
    rw [Finset.prod_eq_zero (f := fun j => cyc b (σ j) j) (mem_univ i) hz, smul_zero]

end ThomRound11
