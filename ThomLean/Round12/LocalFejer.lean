import ThomLean.Dirichlet.Strip
import ThomLean.WeightedL2

/-!
# Round 12: the weakest strip criterion for `μ_A ≪ Leb`

* `measureReal_compact_le_of_setIntegral_fejer` : if `∫_U F_N^μ dρ ≤ K` for all `N`, then
  `μ(C) ≤ K` for every compact `C ⊆ U` (weak convergence of Fejér means).
* `LocalFejerUI F` : the Fejér densities `F n` are uniformly integrable against the arcsine law on
  open sets away from `0`, uniformly in `n`.
* `ac_restrict_of_localFejerUI` : `LocalFejerUI (fejer μ)` gives `μ|_{|E|>ε} ≪ Leb` for all `ε > 0`.
* `muA_ac_of_stripFejerUI` : **if the strip measures `σ_{2n+2}` are locally uniformly integrable
  at their own Fejér scale `n` away from `0`, then `μ_A ≪ Leb`** (via `ThomStrip.fejer_dom`).
* `muA_ac_of_stripWegner` : the same from a bound `F_n^{σ_{2n+2}} ≤ C(ε)` on `{|E| > ε}`
  (a Wegner estimate at the level-spacing scale).

The hypotheses are **open**. Numerically (`numerics/strip_wegner.py`, `strip_maxdens.py`) the strip
densities at scale `1/W` stay below `1` on `|E| ≥ 1/2` for `W ≤ 1024`.
-/

noncomputable section

namespace ThomRound12

open ThomHeisenberg ThomExistence ThomBridge ThomChebyshev ThomStrip ThomWeightedL2
open MeasureTheory Real Set Filter Topology Polynomial

/-- Weak convergence of Fejér means, in the form `μ(C) ≤ sup_N ∫_U F_N dρ` for `C ⊆ U`. -/
theorem measureReal_compact_le_of_setIntegral_fejer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : CarriedBy4 μ) {C U : Set ℝ} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) {K : ℝ}
    (hK : ∀ N, ∫ E in U, fejer μ N E ∂arcsine ≤ K) : μ.real C ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isCompact hC hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hCU)
  set g : ℝ → ℝ := fun E => 1 - f E with hgdef
  have hgc : Continuous g := continuous_const.sub f.continuous
  have hgC : ∀ E ∈ C, g E = 1 := fun E hE => by simp [g, hf0 hE]
  have hgU : ∀ E, E ∉ U → g E = 0 := fun E hE => by
    have : f E = 1 := hf1 (show E ∈ Uᶜ from hE)
    simp [g, this]
  have hg01 : ∀ E, 0 ≤ g E ∧ g E ≤ 1 := fun E =>
    ⟨by simp only [g]; linarith [(hf01 E).2], by simp only [g]; linarith [(hf01 E).1]⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (4 * x))
    (hgc.comp (continuous_const.mul continuous_id)).continuousOn δ hδ
  have hPE : ∀ E ∈ Icc (-4 : ℝ) 4, |polyFun P E - g E| < δ := by
    intro E hE
    have := hP (E / 4) ⟨by linarith [hE.1], by linarith [hE.2]⟩
    simpa [polyFun, show 4 * (E / 4) = E by ring] using this
  have hcarr : ∀ᵐ E ∂μ, E ∈ Icc (-4 : ℝ) 4 := ae_mem_of_carried hμ
  have hPint : Integrable (polyFun P) μ := integrable_of_continuous hμ (continuous_polyFun P)
  have hgint : Integrable g μ := integrable_of_continuous hμ hgc
  have h1 : μ.real C ≤ ∫ E, g E ∂μ := by
    rw [← integral_indicator_one hC.measurableSet]
    refine integral_mono ((integrable_indicator_iff hC.measurableSet).mpr
      (integrableOn_const (measure_ne_top _ _))) hgint fun E => ?_
    by_cases hE : E ∈ C
    · simp [hE, hgC E hE]
    · simp [hE, (hg01 E).1]
  have h2 : ∫ E, g E ∂μ ≤ ∫ E, polyFun P E ∂μ + δ := by
    have : ∫ E, g E ∂μ ≤ ∫ E, (polyFun P E + δ) ∂μ :=
      integral_mono_ae hgint (hPint.add (integrable_const δ)) (hcarr.mono fun E hE => by
        have := hPE E hE; rw [abs_lt] at this; linarith)
    rwa [integral_add hPint (integrable_const δ), integral_const, smul_eq_mul, probReal_univ,
      one_mul] at this
  have h3 : ∀ N, ∫ E, fejer μ N E * polyFun P E ∂arcsine ≤ K + δ := by
    intro N
    set F := fejer μ N
    have hF : Continuous F := continuous_fejer μ N
    have hiF : Integrable F arcsine := integrable_of_continuous_arcsine hF
    have hint1 : Integrable (fun E => F E * polyFun P E) arcsine :=
      integrable_of_continuous_arcsine (hF.mul (continuous_polyFun P))
    have hint2 : Integrable (fun E => U.indicator F E + δ * F E) arcsine :=
      (hiF.indicator hU.measurableSet).add (hiF.const_mul δ)
    have hpt : ∀ E ∈ Icc (-4 : ℝ) 4, F E * polyFun P E ≤ U.indicator F E + δ * F E := by
      intro E hE
      have hF0 : 0 ≤ F E := fejer_nonneg μ hμ N hE
      have hb := hPE E hE
      rw [abs_lt] at hb
      by_cases hEU : E ∈ U
      · rw [indicator_of_mem hEU]
        have : polyFun P E ≤ 1 + δ := by linarith [(hg01 E).2]
        nlinarith
      · rw [indicator_of_notMem hEU]
        have : polyFun P E ≤ δ := by linarith [hgU E hEU]
        nlinarith
    calc ∫ E, F E * polyFun P E ∂arcsine ≤ ∫ E, (U.indicator F E + δ * F E) ∂arcsine :=
          integral_mono_ae hint1 hint2 (ae_arcsine_mem_Icc.mono fun E hE => hpt E hE)
      _ = ∫ E in U, F E ∂arcsine + δ := by
          rw [integral_add (hiF.indicator hU.measurableSet) (hiF.const_mul δ),
            integral_indicator hU.measurableSet, integral_const_mul, integral_fejer, mul_one]
      _ ≤ K + δ := by linarith [hK N]
  have hlim := tendsto_integral_fejer_mul_poly μ hμ P
  have h4 : ∫ E, polyFun P E ∂μ ≤ K + δ := le_of_tendsto' hlim h3
  have : δ + δ = ε := by simp only [δ]; ring
  linarith

/-- **Local uniform integrability** of a family of densities against the arcsine law, on open
sets away from `0`, uniformly in `n`. -/
def LocalFejerUI (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ n : ℕ, ∀ U : Set ℝ, IsOpen U →
    U ⊆ {E | ε < |E|} → ∫ E in U, F n E ∂arcsine ≤ M * arcsine.real U + η

/-- `LocalFejerUI (fejer μ)` gives `μ|_{|E|>ε} ≪ Leb`. -/
theorem ac_restrict_of_localFejerUI (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : CarriedBy4 μ)
    (h : LocalFejerUI (fejer μ)) {ε : ℝ} (hε : 0 < ε) :
    μ.restrict {E | ε < |E|} ≪ volume := by
  set S := {E : ℝ | ε < |E|}
  have hSo : IsOpen S := isOpen_lt continuous_const continuous_abs
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol => ?_
  rw [Measure.restrict_apply hA]
  set A' := A ∩ S
  have hA' : MeasurableSet A' := hA.inter hSo.measurableSet
  have hρA : arcsine A' = 0 := arcsine_ac (measure_mono_null inter_subset_left hvol)
  have key : ∀ η : ℝ, 0 < η → μ.real A' ≤ 3 * η := by
    intro η hη
    obtain ⟨M, hM⟩ := h ε hε η hη
    set M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨U, hAU, hU, hρU⟩ := Set.exists_isOpen_lt_of_lt A' (ENNReal.ofReal (η / M'))
      (by rw [hρA]; exact ENNReal.ofReal_pos.mpr (by positivity))
    set U' := U ∩ S
    have hU' : IsOpen U' := hU.inter hSo
    obtain ⟨C, hCA, hC, hμC⟩ := hA'.exists_isCompact_lt_add (μ := μ) (measure_ne_top μ A')
      (ENNReal.ofReal_pos.mpr (half_pos hη)).ne'
    have hCU : C ⊆ U' := fun E hE => ⟨hAU (hCA hE), (hCA hE).2⟩
    have hρU' : arcsine.real U' ≤ η / M' := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono inter_subset_left).trans hρU.le)
    have hK : ∀ N, ∫ E in U', fejer μ N E ∂arcsine ≤ M' * (η / M') + η := by
      intro N
      have := hM N U' hU' inter_subset_right
      have hρ0 : 0 ≤ arcsine.real U' := measureReal_nonneg
      have : M * arcsine.real U' ≤ M' * (η / M') :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0).trans
          (mul_le_mul_of_nonneg_left hρU' hM'.le)
      linarith
    have hCb := measureReal_compact_le_of_setIntegral_fejer μ hμ hC hU' hCU hK
    have hAC : μ.real A' ≤ μ.real C + η / 2 := by
      rw [Measure.real, Measure.real]
      calc (μ A').toReal ≤ (μ C + ENNReal.ofReal (η / 2)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
              hμC.le
        _ = (μ C).toReal + η / 2 := by
            rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (by positivity)]
    have : M' * (η / M') = η := by field_simp
    linarith
  have h0 : μ.real A' ≤ 0 := le_of_forall_pos_le_add fun η hη => by
    have := key (η / 3) (by positivity); linarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ A')).mp (le_antisymm h0 measureReal_nonneg)

/-- `LocalFejerUI (fejer μ_A) ⇒ μ_A ≪ Leb`. -/
theorem muA_ac_of_localFejerUI (h : LocalFejerUI (fejer muA)) : muA ≪ volume := by
  have := isSpectralMeasureA_muA.isProb
  refine muA_ac_iff_local.mpr fun ε hε => ?_
  have h1 := ac_restrict_of_localFejerUI muA isSpectralMeasureA_muA.carried h (half_pos hε)
  have hsub : {E : ℝ | ε ≤ |E|} ⊆ {E | ε / 2 < |E|} := fun E hE => by
    simp only [mem_ofPred_eq] at hE ⊢; linarith
  exact (Measure.restrict_mono hsub le_rfl).absolutelyContinuous.trans h1

/-- The strip measure at the Fejér scale `n`: `σ_{2n+2, (2n+3)²}`. -/
abbrev stripAt (n : ℕ) : Measure ℝ := stripMeasure (2 * (n + 1)) ((2 * (n + 1) + 1) ^ 2)

/-- **Strip criterion (weakest form).** If the strip Fejér densities at their own scale are
locally uniformly integrable away from `0`, then `μ_A ≪ Leb`. The hypothesis is **open**. -/
theorem muA_ac_of_stripFejerUI (h : LocalFejerUI fun n => fejer (stripAt n) n) :
    muA ≪ volume := by
  have := isSpectralMeasureA_muA.isProb
  refine muA_ac_of_localFejerUI fun ε hε η hη => ?_
  obtain ⟨M, hM⟩ := h ε hε (η / 2) (by positivity)
  refine ⟨2 * M, fun n U hU hUS => ?_⟩
  have hdom := fun E (hE : E ∈ Icc (-4 : ℝ) 4) =>
    (fejer_dom (W := n + 1) (N := (2 * (n + 1) + 1) ^ 2) n (by omega) le_rfl hE).2
  have hi1 : Integrable (fejer muA n) arcsine :=
    integrable_of_continuous_arcsine (continuous_fejer _ n)
  have hi2 : Integrable (fun E => 2 * fejer (stripAt n) n E) arcsine :=
    (integrable_of_continuous_arcsine (continuous_fejer _ n)).const_mul 2
  have hle : ∫ E in U, fejer muA n E ∂arcsine ≤ ∫ E in U, 2 * fejer (stripAt n) n E ∂arcsine :=
    setIntegral_mono_ae_restrict hi1.integrableOn hi2.integrableOn
      ((ae_restrict_of_ae ae_arcsine_mem_Icc).mono fun E hE => hdom E hE)
  rw [integral_const_mul] at hle
  have := hM n U hU hUS
  linarith

/-- **Wegner estimate at the level-spacing scale** (open): on `{|E| > ε}` the strip Fejér
densities at their own scale are bounded uniformly in the scale. -/
def StripWegner : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∀ E ∈ Icc (-4 : ℝ) 4, ε < |E| → fejer (stripAt n) n E ≤ C

/-- `StripWegner ⇒ μ_A ≪ Leb`. -/
theorem muA_ac_of_stripWegner (h : StripWegner) : muA ≪ volume := by
  refine muA_ac_of_stripFejerUI fun ε hε η hη => ?_
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun n U hU hUS => ?_⟩
  have hi : Integrable (fejer (stripAt n) n) arcsine :=
    integrable_of_continuous_arcsine (continuous_fejer _ n)
  have hle : ∫ E in U, fejer (stripAt n) n E ∂arcsine ≤ ∫ _E in U, C ∂arcsine :=
    setIntegral_mono_ae_restrict hi.integrableOn (integrableOn_const (measure_ne_top _ _))
      (by
        show ∀ᵐ E ∂(arcsine.restrict U), fejer (stripAt n) n E ≤ C
        rw [ae_restrict_iff' hU.measurableSet]
        filter_upwards [ae_arcsine_mem_Icc] with E hE hEU
        exact hC n E hE (hUS hEU))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
  linarith

end ThomRound12
