import ThomLean.ZeroLevel.LogSq
import ThomLean.UpperBound.LogMoment
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Round 10: the Fuglede–Kadison determinant of `A` is at least `1`

`∫ log|E| dμ_A ≥ 0`, i.e. `Δ(A) ≥ 1`, unconditionally.

* `prod_ne_zero_eig_ge_one` (generic): the adjacency matrix of a finite Schreier graph has
  integer entries, so its characteristic polynomial has integer coefficients and the product of
  its nonzero eigenvalues is (up to sign) a nonzero integer coefficient: `∏_{λ≠0} |λ| ≥ 1`.
  Hence `∑_j log|λ_j| ≥ 0` (Lean's `log 0 = 0` drops the zero eigenvalues).
* `integral_nuQ_avg`: by transitivity (`ThomNoAtoms.specMeasure_map_eq`), the vertex measure of
  `H₃(ℤ/N)` is the normalized eigenvalue counting measure.
* `integral_log_nuQ_nonneg`: `∫ log|E| dν_N ≥ 0` for every finite quotient.
* `integral_logTrunc_muA_nonneg`: passing to the limit in the continuous truncations
  `g_T(E) = log max(|E|, e^{-T})`; the zero eigenvalues cost `T ν_N({0}) → 0` since `μ_A` has no
  atom at `0` (upper semicontinuity on compact sets, `le_measureReal_of_moments`).
* `integral_log_muA_nonneg`: dominated convergence, using `∫ log(1/|E|) dμ_A < ∞` (round 8).

This is the residually-finite case of Lück's determinant conjecture (Schick; known), here made
formal for `A`. The reverse inequality `≤ 0` (hence `Δ(A) = 1`) is **not** proved in Lean.
-/

noncomputable section

namespace ThomRound10

set_option linter.unusedSectionVars false

open ThomHeisenberg ThomChebyshev ThomBridge ThomExistence ThomNoAtoms ThomZeroLevel
open ThomLowerBound MeasureTheory Matrix Polynomial Filter Topology Set Real

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V] {act : V → Step → V}
variable (hrev : ∀ p s, act (act p s) (stepInv s) = p)

/-- The integer adjacency matrix. -/
def adjZ (act : V → Step → V) : Matrix V V ℤ := fun p q => ∑ s : Step, if act p s = q then 1 else 0

lemma adj_eq_map : adj act = (adjZ act).map (Int.castRingHom ℝ) := by
  ext p q; simp [adj, adjZ]

/-- **Integrality**: the product of the nonzero eigenvalues has modulus at least `1`. -/
theorem prod_ne_zero_eig_ge_one :
    1 ≤ ∏ j ∈ Finset.univ.filter (fun j => (adj_isHermitian hrev).eigenvalues j ≠ 0),
      |(adj_isHermitian hrev).eigenvalues j| := by
  set ev := (adj_isHermitian hrev).eigenvalues with hev
  set S := Finset.univ.filter (fun j => ev j = 0)
  set T := Finset.univ.filter (fun j => ev j ≠ 0)
  set Q : ℝ[X] := ∏ j ∈ T, (X - C (ev j))
  have hchar : (adj act).charpoly = X ^ S.card * Q := by
    rw [(adj_isHermitian hrev).charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id, ← hev]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => ev j = 0)]
    congr 1
    rw [Finset.prod_congr rfl (fun j hj => by
      rw [(Finset.mem_filter.1 hj).2, map_zero, sub_zero]), Finset.prod_const]
  have hcoef : (adj act).charpoly.coeff S.card = ∏ j ∈ T, (-ev j) := by
    rw [hchar, mul_comm, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_eval_zero, eval_prod]
    simp
  have hint : (adj act).charpoly.coeff S.card =
      (((adjZ act).charpoly.coeff S.card : ℤ) : ℝ) := by
    rw [adj_eq_map, charpoly_map, coeff_map]; rfl
  set z := (adjZ act).charpoly.coeff S.card
  have hne : (∏ j ∈ T, (-ev j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj => neg_ne_zero.2 (Finset.mem_filter.1 hj).2
  have hz : z ≠ 0 := by
    intro h; apply hne; rw [← hcoef, hint, h, Int.cast_zero]
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  calc (1 : ℝ) ≤ |(z : ℝ)| := hz1
    _ = |∏ j ∈ T, (-ev j)| := by rw [← hint, hcoef]
    _ = ∏ j ∈ T, |ev j| := by rw [Finset.abs_prod]; simp

/-- `∑_j log|λ_j| ≥ 0`. -/
theorem sum_log_eig_nonneg :
    0 ≤ ∑ j, Real.log |(adj_isHermitian hrev).eigenvalues j| := by
  set ev := (adj_isHermitian hrev).eigenvalues
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => ev j ≠ 0)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ ev j ≠ 0), Real.log |ev j| = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [not_not.1 (Finset.mem_filter.1 hj).2]; simp
  rw [h0, add_zero, ← Real.log_prod]
  · exact Real.log_nonneg (prod_ne_zero_eig_ge_one hrev)
  · intro j hj; exact abs_ne_zero.2 (Finset.mem_filter.1 hj).2

/-- Integral of a measurable function against a vertex spectral measure. -/
lemma integral_specMeasure {g : ℝ → ℝ} (hg : Measurable g) (p : V) :
    ∫ E, g E ∂((specMeasure hrev p).map Subtype.val) =
      ∑ j, eigU hrev p j ^ 2 * g ((adj_isHermitian hrev).eigenvalues j) := by
  rw [integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable, specMeasure,
    integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
      Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure_nnreal

end Generic

/-- **Averaging**: `∫ g dν_N = N⁻³ ∑_j g(λ_j)` for the quotient `H₃(ℤ/(n+1))`. -/
theorem integral_nuQ_avg (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ E, g E ∂nuQ n = (1 / ((n : ℝ) + 1) ^ 3) *
      ∑ j, g ((adj_isHermitian (quotAct_rev (n + 1))).eigenvalues j) := by
  set hrev := quotAct_rev (n + 1)
  have hall : ∀ p : QPt (n + 1), ∫ E, g E ∂((specMeasure hrev p).map Subtype.val) =
      ∫ E, g E ∂nuQ n := by
    intro p
    show _ = ∫ E, g E ∂((specMeasure hrev 0).map Subtype.val)
    rw [specMeasure_map_eq]
  have hsum : ∑ p : QPt (n + 1), ∫ E, g E ∂((specMeasure hrev p).map Subtype.val) =
      ∑ j, g ((adj_isHermitian hrev).eigenvalues j) := by
    simp_rw [integral_specMeasure hrev hg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, eigU_col_sq, one_mul]
  have hcard : (Fintype.card (QPt (n + 1)) : ℝ) = ((n : ℝ) + 1) ^ 3 := by
    simp only [QPt, Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [← hsum]
  simp_rw [hall]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp

/-- `∫ log|E| dν_N ≥ 0` for every finite Heisenberg quotient. -/
theorem integral_log_nuQ_nonneg (n : ℕ) : 0 ≤ ∫ E, Real.log |E| ∂nuQ n := by
  rw [integral_nuQ_avg n (g := fun E => Real.log |E|) (Real.measurable_log.comp continuous_abs.measurable)]
  exact mul_nonneg (by positivity) (sum_log_eig_nonneg (quotAct_rev (n + 1)))

/-- The continuous truncation `g_T(E) = log max(|E|, e^{-T})`. -/
def logTrunc (T : ℝ) (E : ℝ) : ℝ := Real.log (max |E| (Real.exp (-T)))

lemma max_pos' (T E : ℝ) : 0 < max |E| (Real.exp (-T)) :=
  lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)

lemma continuous_logTrunc (T : ℝ) : Continuous (logTrunc T) :=
  (continuous_abs.max continuous_const).log fun E => (max_pos' T E).ne'

/-- `g_T ≥ log|·| - T 1_{0}`. -/
lemma logTrunc_ge (T : ℝ) (E : ℝ) :
    Real.log |E| - T * ({0} : Set ℝ).indicator 1 E ≤ logTrunc T E := by
  by_cases h : E = 0
  · subst h; simp [logTrunc, max_eq_right (Real.exp_pos _).le]
  · rw [indicator_of_notMem (by simpa using h), mul_zero, sub_zero]
    exact Real.log_le_log (abs_pos.2 h) (le_max_left _ _)

/-- `∫ g_T dν_N ≥ -T ν_N({0})`. -/
theorem integral_logTrunc_nuQ_ge (n : ℕ) (T : ℝ) :
    -T * (nuQ n).real {0} ≤ ∫ E, logTrunc T E ∂nuQ n := by
  set hrev := quotAct_rev (n + 1)
  set ev := (adj_isHermitian hrev).eigenvalues
  have hlog := integral_log_nuQ_nonneg n
  have h1 : ∫ E, logTrunc T E ∂nuQ n = ∑ j, eigU hrev 0 j ^ 2 * logTrunc T (ev j) :=
    integral_specMeasure hrev (continuous_logTrunc T).measurable 0
  have h2 : ∫ E, Real.log |E| ∂nuQ n = ∑ j, eigU hrev 0 j ^ 2 * Real.log |ev j| :=
    integral_specMeasure hrev (Real.measurable_log.comp continuous_abs.measurable) 0
  have h3 : (nuQ n).real {0} = ∑ j, eigU hrev 0 j ^ 2 * ({0} : Set ℝ).indicator 1 (ev j) :=
    specMeasure_real hrev 0 (measurableSet_singleton 0)
  rw [h1]
  rw [h2] at hlog
  have : ∑ j, eigU hrev 0 j ^ 2 * (Real.log |ev j| - T * ({0} : Set ℝ).indicator 1 (ev j)) ≤
      ∑ j, eigU hrev 0 j ^ 2 * logTrunc T (ev j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (logTrunc_ge T _) (sq_nonneg _)
  have heq : ∑ j, eigU hrev 0 j ^ 2 * (Real.log |ev j| - T * ({0} : Set ℝ).indicator 1 (ev j)) =
      ∑ j, eigU hrev 0 j ^ 2 * Real.log |ev j| - T * (nuQ n).real {0} := by
    rw [h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- The quotient measures put vanishing mass on `{0}`. -/
lemma nuQ_zero_eventually_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, (nuQ n).real {0} < c := by
  have := isSpectralMeasureA_muA.isProb
  by_contra h
  rw [not_eventually] at h
  have hfreq : ∃ᶠ n in atTop, c ≤ (nuQ n).real {0} := h.mono fun n hn => not_lt.1 hn
  have := le_measureReal_of_moments muA isSpectralMeasureA_muA.carried nuQ nuQ_carried
    nuQ_moments isCompact_singleton hfreq
  rw [Measure.real, muA_no_atoms, ENNReal.toReal_zero] at this
  linarith

/-- **Truncated inequality**: `∫ log max(|E|, e^{-T}) dμ_A ≥ 0` for every `T ≥ 0`. -/
theorem integral_logTrunc_muA_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ E, logTrunc T E ∂muA := by
  have := isSpectralMeasureA_muA.isProb
  have hcar := isSpectralMeasureA_muA.carried
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 3
  have hδ : 0 < δ := by positivity
  set g := logTrunc T
  have hgc : Continuous g := continuous_logTrunc T
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (4 * x))
    (hgc.comp (continuous_const.mul continuous_id)).continuousOn δ hδ
  have hPE : ∀ E ∈ Icc (-4 : ℝ) 4, |polyFun P E - g E| < δ := by
    intro E hE
    have := hP (E / 4) ⟨by linarith [hE.1], by linarith [hE.2]⟩
    simpa [polyFun, show 4 * (E / 4) = E by ring] using this
  have hcT : 0 < δ / (T + 1) := by positivity
  obtain ⟨n, hn0, hnm⟩ := ((nuQ_zero_eventually_lt hcT).and (nuQ_moments P)).exists
  -- `∫ g dμ ≥ ∫ P dμ - δ = ∫ P dν - δ ≥ ∫ g dν - 2δ ≥ -T ν{0} - 2δ`
  have hcmp : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], CarriedBy4 ρ →
      |∫ E, polyFun P E ∂ρ - ∫ E, g E ∂ρ| ≤ δ := by
    intro ρ _ hρ
    have hPint : Integrable (polyFun P) ρ := integrable_of_continuous hρ (continuous_polyFun P)
    have hgint : Integrable g ρ := integrable_of_continuous hρ hgc
    rw [← integral_sub hPint hgint]
    calc |∫ E, (polyFun P E - g E) ∂ρ| ≤ ∫ E, |polyFun P E - g E| ∂ρ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _E, δ ∂ρ := integral_mono_ae (hPint.sub hgint).abs (integrable_const δ)
          ((ae_mem_of_carried hρ).mono fun E hE => (hPE E hE).le)
      _ = δ := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hA := hcmp muA hcar
  have hB := hcmp (nuQ n) (nuQ_carried n)
  have hC := integral_logTrunc_nuQ_ge n T
  have hT0 : T * (nuQ n).real {0} ≤ δ := by
    have h0 : 0 ≤ (nuQ n).real {0} := measureReal_nonneg
    have : (nuQ n).real {0} * (T + 1) ≤ δ := by
      have := (lt_div_iff₀ (by linarith : (0:ℝ) < T + 1)).1 hn0; linarith
    nlinarith
  rw [abs_le] at hA hB
  have : δ + δ + δ = ε := by simp only [δ]; ring
  linarith

/-- `log|·|` is `μ_A`-integrable (round 8: `∫ log(1/|E|) dμ_A < ∞` near `0`). -/
theorem integrable_log_muA : Integrable (fun E => Real.log |E|) muA := by
  have := isSpectralMeasureA_muA.isProb
  have hcar := isSpectralMeasureA_muA.carried
  set I := Ioo (-1 : ℝ) 1
  have hfin := ThomUpper.logMoment_lt_top (s := 1) one_pos (by norm_num)
  have hbint : IntegrableOn (fun E => Real.log (1 / |E|)) I muA := by
    refine ⟨(Real.measurable_log.comp (measurable_const.div continuous_abs.measurable)).aestronglyMeasurable,
      ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine setLIntegral_congr_fun measurableSet_Ioo fun E hE => ?_
    simp only [ThomUpper.logF, Real.rpow_one]
    rw [Real.eNorm_eq_ofReal (ThomUpper.log_inv_abs_nonneg hE)]
  have hbound : Integrable (fun E => I.indicator (fun E => Real.log (1 / |E|)) E + Real.log 4)
      muA := (hbint.integrable_indicator measurableSet_Ioo).add (integrable_const _)
  refine hbound.mono' (Real.measurable_log.comp continuous_abs.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_mem_of_carried hcar] with E hE
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [Real.norm_eq_abs]
  by_cases hI : E ∈ I
  · rw [indicator_of_mem hI]
    have h0 := ThomUpper.log_inv_abs_nonneg hI
    rw [one_div, Real.log_inv] at h0 ⊢
    have : Real.log |E| ≤ 0 := by linarith
    rw [abs_of_nonpos this]; linarith
  · rw [indicator_of_notMem hI, zero_add]
    have h1 : 1 ≤ |E| := by
      by_contra h; push Not at h; exact hI (abs_lt.1 h)
    have h4 : |E| ≤ 4 := abs_le.2 hE
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    exact Real.log_le_log (by linarith) h4

/-- **`Δ(A) ≥ 1`**: `∫ log|E| dμ_A ≥ 0`. -/
theorem integral_log_muA_nonneg : 0 ≤ ∫ E, Real.log |E| ∂muA := by
  have := isSpectralMeasureA_muA.isProb
  have hcar := isSpectralMeasureA_muA.carried
  have hlim : Tendsto (fun n : ℕ => ∫ E, logTrunc n E ∂muA) atTop
      (𝓝 (∫ E, Real.log |E| ∂muA)) := by
    refine tendsto_integral_of_dominated_convergence (fun E => abs (Real.log (abs E)))
      (fun n => (continuous_logTrunc n).aestronglyMeasurable) integrable_log_muA.abs ?_ ?_
    · intro n
      have hne : ∀ᵐ E ∂muA, E ≠ 0 := by
        rw [ae_iff]; simp [muA_no_atoms 0]
      filter_upwards [hne] with E hE
      rw [Real.norm_eq_abs]
      unfold logTrunc
      by_cases h : Real.exp (-(n : ℝ)) ≤ |E|
      · rw [max_eq_left h]
      · push Not at h
        rw [max_eq_right h.le, Real.log_exp]
        have : Real.log |E| < -(n : ℝ) := by
          rw [Real.log_lt_iff_lt_exp (abs_pos.2 hE)]; exact h
        rw [abs_of_nonpos (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]),
          abs_of_neg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])]
        linarith
    · have hne : ∀ᵐ E ∂muA, E ≠ 0 := by
        rw [ae_iff]; simp [muA_no_atoms 0]
      filter_upwards [hne] with E hE
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (-Real.log (abs E))) fun n hn => ?_
      unfold logTrunc
      rw [max_eq_left]
      have h1 : -Real.log |E| ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
      calc Real.exp (-(n : ℝ)) ≤ Real.exp (Real.log |E|) := Real.exp_le_exp.2 (by linarith)
        _ = |E| := Real.exp_log (abs_pos.2 hE)
  exact ge_of_tendsto' hlim fun n => integral_logTrunc_muA_nonneg (by positivity)

end ThomRound10
