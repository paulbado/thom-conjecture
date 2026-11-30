import ThomLean.Round11.Block

/-!
# Round 11: `Δ(A) = 1` is equivalent to the absence of escaping logarithmic mass

Write `g_T(E) = log max(|E|, e^{-T})` (`ThomRound10.logTrunc`) and, for the finite quotient
`H₃(ℤ/(n+1))`,

`escLog T n = ∫ g_T dν_n - ∫ log|E| dν_n  ( = ∫_{|E|<e^{-T}} (-T - log|E|) dν_n ≥ 0 )`,

the logarithmic mass of `ν_n` below the scale `e^{-T}`.

* `tendsto_integral_nuQ` : `∫ g dν_n → ∫ g dμ_A` for every continuous `g` (moments + Weierstrass).
* `tendsto_escLog` : along odd primes `N = n+1 → ∞`, `escLog T n → ∫ g_T dμ_A`, because
  `∫ log|E| dν_n = 2 log 2 / N → 0` exactly (`ThomRound11.integral_log_nuQ_eq`).
* `tendsto_integral_logTrunc_muA` : `∫ g_T dμ_A → ∫ log|E| dμ_A` as `T → ∞`.
* **`integral_log_muA_eq_zero_iff`** : `∫ log|E| dμ_A = 0` (i.e. `Δ(A) = 1`) iff for every `ε > 0`
  there is a scale `e^{-T}` below which `ν_N` carries log-mass `< ε` for all large primes `N`.

This is an unconditional reformulation, not a proof of `Δ(A) = 1`: the uniform smallness of the
log-mass of `ν_N` at `0` is **not** proved here.
-/

noncomputable section

namespace ThomRound11

open ThomHeisenberg ThomChebyshev ThomBridge ThomExistence ThomNoAtoms ThomZeroLevel ThomRound10
open MeasureTheory Polynomial Filter Topology Set

/-- **Weak convergence** `ν_n → μ_A` against continuous test functions. -/
theorem tendsto_integral_nuQ {g : ℝ → ℝ} (hgc : Continuous g) :
    Tendsto (fun n => ∫ E, g E ∂nuQ n) atTop (𝓝 (∫ E, g E ∂muA)) := by
  have := isSpectralMeasureA_muA.isProb
  have hcar := isSpectralMeasureA_muA.carried
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (4 * x))
    (hgc.comp (continuous_const.mul continuous_id)).continuousOn δ hδ
  have hPE : ∀ E ∈ Icc (-4 : ℝ) 4, |polyFun P E - g E| < δ := by
    intro E hE
    have := hP (E / 4) ⟨by linarith [hE.1], by linarith [hE.2]⟩
    simpa [polyFun, show 4 * (E / 4) = E by ring] using this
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
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (nuQ_moments P)
  refine ⟨n₀, fun n hn => ?_⟩
  have hA := hcmp muA hcar
  have hB := hcmp (nuQ n) (nuQ_carried n)
  have hm := hn₀ n hn
  rw [Real.dist_eq]
  rw [abs_le] at hA hB
  rw [abs_lt]
  have : δ + δ < ε := by simp only [δ]; linarith
  constructor <;> linarith

/-- Logarithmic mass of `ν_n` below the scale `e^{-T}`. -/
def escLog (T : ℝ) (n : ℕ) : ℝ := ∫ E, logTrunc T E ∂nuQ n - ∫ E, Real.log |E| ∂nuQ n

lemma odd_of_prime {N : ℕ} (hp : N.Prime) (h3 : 3 ≤ N) : Odd N :=
  hp.eq_two_or_odd'.resolve_left (by omega)

/-- **Escaping log-mass converges** along odd primes: `escLog T n → ∫ g_T dμ_A`. -/
theorem tendsto_escLog {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hp : ∀ k, (s k + 1).Prime)
    (h2 : ∀ k, 2 ≤ s k) (T : ℝ) :
    Tendsto (fun k => escLog T (s k)) atTop (𝓝 (∫ E, logTrunc T E ∂muA)) := by
  have h1 := (tendsto_integral_nuQ (continuous_logTrunc T)).comp hs
  have hlog : ∀ k, ∫ E, Real.log |E| ∂nuQ (s k) = 2 * Real.log 2 / ((s k : ℝ) + 1) := by
    intro k
    have : Fact (Nat.Prime (s k + 1)) := ⟨hp k⟩
    exact integral_log_nuQ_eq (odd_of_prime (hp k) (by have := h2 k; omega)) (h2 k)
  have h0 : Tendsto (fun k => 2 * Real.log 2 / ((s k : ℝ) + 1)) atTop (𝓝 0) := by
    have : Tendsto (fun k => (s k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hs)
    exact this.const_div_atTop _
  have := h1.sub h0
  rw [sub_zero] at this
  refine this.congr fun k => ?_
  simp only [escLog, Function.comp, hlog]

/-- `∫ g_T dμ_A → ∫ log|E| dμ_A` as `T → ∞` (dominated convergence). -/
theorem tendsto_integral_logTrunc_muA :
    Tendsto (fun n : ℕ => ∫ E, logTrunc n E ∂muA) atTop (𝓝 (∫ E, Real.log |E| ∂muA)) := by
  have := isSpectralMeasureA_muA.isProb
  have hne : ∀ᵐ E ∂muA, E ≠ 0 := by
    rw [ae_iff]; simp [muA_no_atoms 0]
  refine tendsto_integral_of_dominated_convergence (fun E => abs (Real.log (abs E)))
    (fun n => (continuous_logTrunc n).aestronglyMeasurable) integrable_log_muA.abs ?_ ?_
  · intro n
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
  · filter_upwards [hne] with E hE
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (-Real.log (abs E))) fun n hn => ?_
    unfold logTrunc
    rw [max_eq_left]
    have h1 : -Real.log |E| ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    calc Real.exp (-(n : ℝ)) ≤ Real.exp (Real.log |E|) := Real.exp_le_exp.2 (by linarith)
      _ = |E| := Real.exp_log (abs_pos.2 hE)

lemma integral_log_le_logTrunc_muA (T : ℝ) :
    ∫ E, Real.log |E| ∂muA ≤ ∫ E, logTrunc T E ∂muA := by
  have := isSpectralMeasureA_muA.isProb
  have hcar := isSpectralMeasureA_muA.carried
  have hne : ∀ᵐ E ∂muA, E ≠ 0 := by
    rw [ae_iff]; simp [muA_no_atoms 0]
  refine integral_mono_ae integrable_log_muA
    (integrable_of_continuous hcar (continuous_logTrunc T)) ?_
  filter_upwards [hne] with E hE
  exact Real.log_le_log (abs_pos.2 hE) (le_max_left _ _)

/-- **`Δ(A) = 1` iff no logarithmic mass escapes to `0`** (along any sequence of odd primes). -/
theorem integral_log_muA_eq_zero_iff {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hp : ∀ k, (s k + 1).Prime) (h2 : ∀ k, 2 ≤ s k) :
    ∫ E, Real.log |E| ∂muA = 0 ↔ ∀ ε > 0, ∃ T : ℕ, ∀ᶠ k in atTop, escLog T (s k) < ε := by
  constructor
  · intro h ε hε
    have hT := tendsto_integral_logTrunc_muA
    rw [h] at hT
    obtain ⟨T, hT⟩ := (hT.eventually (gt_mem_nhds hε)).exists
    exact ⟨T, (tendsto_escLog hs hp h2 T).eventually (gt_mem_nhds hT)⟩
  · intro h
    refine le_antisymm ?_ integral_log_muA_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨T, hT⟩ := h ε hε
    have hle : ∫ E, logTrunc T E ∂muA ≤ ε :=
      le_of_tendsto (tendsto_escLog hs hp h2 T) (hT.mono fun k hk => hk.le)
    linarith [integral_log_le_logTrunc_muA T]

end ThomRound11
