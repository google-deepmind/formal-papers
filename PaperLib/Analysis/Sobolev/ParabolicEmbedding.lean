module

public import PaperLib.Analysis.Sobolev.DirichletInterpolation
public import PaperLib.MeasureTheory.Function.MixedLp

import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.SpecificLimits.FastGeometric

/-!
# Parabolic Space-Time Sobolev Embeddings and Level-Set De Giorgi Bounds

Space-time multiplicative and additive Sobolev embeddings on the parabolic energy space `V_2(Q_T)`
with homogeneous lateral Dirichlet slices in `W^{1,2}_0(Ω, μ)`, together with superlevel
Chebyshev--Hölder truncation estimates and the Ladyzhenskaya--Solonnikov--Ural'ceva single-term and
two-term parabolic level-set De Giorgi essential-supremum bounds across all spatial dimensions
`n = Module.finrank ℝ E ≥ 1` and all admissible parabolic exponent pairs `(q, r)` (including the
one-dimensional endpoint `q = ∞`).

## Main declarations

* `TauCeti.eParabolicV2Norm`, `TauCeti.parabolicV2Norm`, `TauCeti.parabolicSobolevConst`,
  `TauCeti.HasParabolicW1p0Slices`, `TauCeti.HasParabolicV2Truncation`: parabolic `V_2` energy
  seminorms, Sobolev constant, slice regularity, and upper-truncation regularity.
* `TauCeti.eLpNorm_slice_le_dirichletGN_interp`, `TauCeti.eMixedLpNorm_le_dirichletGN_interp`,
  `TauCeti.eMixedLpNorm_le_parabolic_gn`, `TauCeti.eLpNorm_slice_le_parabolic_gn`,
  `TauCeti.memMixedLp_of_hasParabolicW1p0Slices`, `TauCeti.mixedLpNorm_le_parabolic_gn`,
  `TauCeti.eMixedLpNorm_le_add_and_eParabolicV2Norm`, `TauCeti.eMixedLpNorm_le_parabolicV2Norm`,
  `TauCeti.mixedLpNorm_le_add_and_parabolicV2Norm`, `TauCeti.mixedLpNorm_le_parabolicV2Norm`:
  space-time multiplicative and Young-weighted additive parabolic Sobolev embeddings.
* `TauCeti.posPartAboveFun`, `TauCeti.superlevelSet`, `TauCeti.parabolicLevelMeasure`,
  `TauCeti.eMixedLpNorm_indicator_superlevelSet_le`,
  `TauCeti.mixedLpNorm_indicator_superlevelSet_le`,
  `TauCeti.mixedLpNorm_indicator_superlevelSet_eq_parabolicLevelMeasure_rpow`: upper truncations,
  superlevel sets, Chebyshev--Hölder bridges, and integral level-measure identification.
* `TauCeti.parabolicDeGiorgiBound`, `TauCeti.ae_le_parabolicDeGiorgiBound_prod`,
  `TauCeti.ae_le_parabolicDeGiorgiBound`,
  `TauCeti.ae_le_parabolicDeGiorgiBound_of_parabolicLevelMeasure`,
  `TauCeti.parabolicDeGiorgiTwoTermBound`, `TauCeti.ae_le_parabolicDeGiorgiTwoTermBound_prod`,
  `TauCeti.ae_le_parabolicDeGiorgiTwoTermBound`, `TauCeti.parabolicV2Norm_le_of_sq_le_twoTerm`,
  `TauCeti.ae_le_parabolicDeGiorgiTwoTermBound_of_sq`,
  `TauCeti.ae_le_parabolicDeGiorgiBound_of_twoTerm_zero_left`: single-term and two-term parabolic
  level-set De Giorgi essential-supremum bounds.
* `TauCeti.exists_euclideanSpace_parabolic_embedding_and_deGiorgi_pos`,
  `TauCeti.exists_not_eLpNorm_top_le_parabolicDeGiorgiBound_of_upper_truncation`: Euclidean
  non-vacuity witness and one-sided upper-truncation sharpness counterexample.

## References

* Emilia Anna Alfano, Luisa Fattorusso, Lubomira Softova, *Boundedness of the solutions of a
  kind of nonlinear parabolic systems*, arXiv:2201.13166 (2022) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Parabolic `V_2` energy norm and slice interface -/

section ParabolicV2Norm

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Extended-real parabolic `V_2(μ × ν)` energy seminorm `‖u‖_{2, ∞; μ × ν} + ‖Du‖_{2; μ × ν}`. -/
@[expose] def eParabolicV2Norm [TopologicalSpace E] [ENorm E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) : ℝ≥0∞ :=
  eMixedLpNorm u 2 ∞ μ ν + eLpNorm Du 2 (μ.prod ν)

/-- Real-valued parabolic `V_2(μ × ν)` energy seminorm
`mixedLpNorm u 2 ∞ μ ν + (eLpNorm Du 2 (μ.prod ν)).toReal`. -/
@[expose] def parabolicV2Norm [TopologicalSpace E] [ENorm E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) : ℝ :=
  mixedLpNorm u 2 ∞ μ ν + (eLpNorm Du 2 (μ.prod ν)).toReal

theorem eParabolicV2Norm_def [TopologicalSpace E] [ENorm E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) :
    eParabolicV2Norm u Du μ ν = eMixedLpNorm u 2 ∞ μ ν + eLpNorm Du 2 (μ.prod ν) := rfl

theorem parabolicV2Norm_def [TopologicalSpace E] [ENorm E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) :
    parabolicV2Norm u Du μ ν = mixedLpNorm u 2 ∞ μ ν + (eLpNorm Du 2 (μ.prod ν)).toReal := rfl

@[simp] theorem parabolicV2Norm_nonneg [TopologicalSpace E] [ENorm E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) :
    0 ≤ parabolicV2Norm u Du μ ν :=
  add_nonneg (mixedLpNorm_nonneg u 2 ∞ μ ν) ENNReal.toReal_nonneg

@[simp, grind =] theorem eParabolicV2Norm_zero [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : Measure α) (ν : Measure β) :
    eParabolicV2Norm (0 : α × β → ℝ) (0 : α × β → E) μ ν = 0 := by simp [eParabolicV2Norm]

@[simp, grind =] theorem parabolicV2Norm_zero [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : Measure α) (ν : Measure β) :
    parabolicV2Norm (0 : α × β → ℝ) (0 : α × β → E) μ ν = 0 := by simp [parabolicV2Norm]

@[simp, grind =] theorem eParabolicV2Norm_neg [NormedAddCommGroup E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) :
    eParabolicV2Norm (-u) (-Du) μ ν = eParabolicV2Norm u Du μ ν := by simp [eParabolicV2Norm]

@[simp, grind =] theorem parabolicV2Norm_neg [NormedAddCommGroup E]
    (u : α × β → ℝ) (Du : α × β → E) (μ : Measure α) (ν : Measure β) :
    parabolicV2Norm (-u) (-Du) μ ν = parabolicV2Norm u Du μ ν := by simp [parabolicV2Norm]

/-- Almost-everywhere congruence of `eParabolicV2Norm` on `μ.prod ν`. -/
theorem eParabolicV2Norm_congr_ae [TopologicalSpace E] [ENorm E] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {u₁ u₂ : α × β → ℝ} {Du₁ Du₂ : α × β → E}
    (hu : u₁ =ᵐ[μ.prod ν] u₂) (hDu : Du₁ =ᵐ[μ.prod ν] Du₂) :
    eParabolicV2Norm u₁ Du₁ μ ν = eParabolicV2Norm u₂ Du₂ μ ν := by
  rw [eParabolicV2Norm_def, eParabolicV2Norm_def, eMixedLpNorm_congr_ae hu, eLpNorm_congr_ae hDu]

/-- Almost-everywhere congruence of `parabolicV2Norm` on `μ.prod ν`. -/
theorem parabolicV2Norm_congr_ae [TopologicalSpace E] [ENorm E] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {u₁ u₂ : α × β → ℝ} {Du₁ Du₂ : α × β → E}
    (hu : u₁ =ᵐ[μ.prod ν] u₂) (hDu : Du₁ =ᵐ[μ.prod ν] Du₂) :
    parabolicV2Norm u₁ Du₁ μ ν = parabolicV2Norm u₂ Du₂ μ ν := by
  rw [parabolicV2Norm_def, parabolicV2Norm_def, mixedLpNorm_congr_ae hu, eLpNorm_congr_ae hDu]

/-- Positive homogeneity of `eParabolicV2Norm` under scalar multiplication. -/
theorem eParabolicV2Norm_const_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (c : ℝ) {u : α × β → ℝ} {Du : α × β → E}
    (hu : AEStronglyMeasurable u (μ.prod ν)) :
    eParabolicV2Norm (c • u) (c • Du) μ ν = ‖c‖ₑ * eParabolicV2Norm u Du μ ν := by
  rw [eParabolicV2Norm_def, eParabolicV2Norm_def, eMixedLpNorm_const_smul c hu,
    eLpNorm_const_smul c Du, mul_add]

/-- Positive homogeneity of `parabolicV2Norm` under scalar multiplication. -/
theorem parabolicV2Norm_const_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (c : ℝ) {u : α × β → ℝ} {Du : α × β → E}
    (hu : AEStronglyMeasurable u (μ.prod ν)) :
    parabolicV2Norm (c • u) (c • Du) μ ν = ‖c‖ * parabolicV2Norm u Du μ ν := by
  rw [parabolicV2Norm_def, parabolicV2Norm_def, mixedLpNorm_const_smul c hu,
    eLpNorm_const_smul c Du, ENNReal.toReal_mul, toReal_eNorm, mul_add]

/-- Identification `ENNReal.ofReal (parabolicV2Norm u Du μ ν) = eParabolicV2Norm u Du μ ν` under
finite `V_2` norms. -/
theorem ofReal_parabolicV2Norm [TopologicalSpace E] [ENorm E] {μ : Measure α} {ν : Measure β}
    {u : α × β → ℝ} {Du : α × β → E} (hu : MemMixedLp u 2 ∞ μ ν) (hDu : MemLp Du 2 (μ.prod ν)) :
    ENNReal.ofReal (parabolicV2Norm u Du μ ν) = eParabolicV2Norm u Du μ ν := by
  rw [parabolicV2Norm_def, ENNReal.ofReal_add (mixedLpNorm_nonneg u 2 ∞ μ ν) ENNReal.toReal_nonneg,
    ofReal_mixedLpNorm hu, ENNReal.ofReal_toReal hDu.eLpNorm_ne_top, eParabolicV2Norm_def]

end ParabolicV2Norm

/-! ### Space-time multiplicative and additive parabolic Sobolev embeddings -/

private lemma parabolic_pair_props {n : ℕ} {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair n q r) :
    q ≠ 0 ∧ r ≠ 0 ∧ 2 * (r⁻¹).toReal ≤ 1 ∧ (0 < dirichletGNAlpha n q ∨ r = ∞) ∧
      (r ≠ ∞ → ENNReal.ofReal (2 * (r⁻¹).toReal) * r = 2) := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num) hqr.2.1).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by norm_num) hqr.2.2.1).ne'
  have hθ1 : 2 * (r⁻¹).toReal ≤ 1 := by
    rw [← hqr.isDirichletGNExponent.2]; exact hqr.isDirichletGNExponent.1.dirichletGNAlpha_le_one
  refine ⟨hq0, hr0, hθ1, ?_, fun hr_top ↦ ?_⟩
  · rcases eq_or_ne r ∞ with rfl | hr_top
    · exact Or.inr rfl
    · left
      have hr_pos := ENNReal.toReal_pos hr0 hr_top
      rw [hqr.isDirichletGNExponent.2, ENNReal.toReal_inv]; positivity
  · have hr_pos := ENNReal.toReal_pos hr0 hr_top
    rw [ENNReal.toReal_inv]; nth_rw 2 [← ENNReal.ofReal_toReal hr_top]
    rw [← ENNReal.ofReal_mul (by positivity), show 2 * r.toReal⁻¹ * r.toReal = 2 by field_simp]
    norm_num

section ParabolicSobolevEmbeddings

variable {E β : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace β]
  {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {ν : Measure β}

/-- Canonical spatial-to-parabolic Sobolev embedding constant `β(E, μ, q) > 0` on
`W^{1,2}_0(Ω, μ)`, equal to `dirichletGNConst mu q hq` and independent of `Ω`, `ν`, and `r`. -/
@[expose] def parabolicSobolevConst (mu : Measure E) [mu.IsAddHaarMeasure] (q : ℝ≥0∞)
    (hq : IsDirichletGNExponent (finrank ℝ E) q) : ℝ :=
  dirichletGNConst mu q hq

theorem parabolicSobolevConst_def (mu : Measure E) [mu.IsAddHaarMeasure] (q : ℝ≥0∞)
    (hq : IsDirichletGNExponent (finrank ℝ E) q) :
    parabolicSobolevConst mu q hq = dirichletGNConst mu q hq := rfl

/-- Strict positivity of `parabolicSobolevConst mu q hq`. -/
theorem parabolicSobolevConst_pos {q : ℝ≥0∞} (hq : IsDirichletGNExponent (finrank ℝ E) q) :
    0 < parabolicSobolevConst mu q hq := dirichletGNConst_pos hq

/-- Predicate asserting that `(u, Du)` is measurable on `(mu.restrict Omega) × ν` and admits
`ν`-almost-everywhere slices `U t ∈ W^{1,2}_0(Ω, μ)` matching `u(·, t)` and `Du(·, t)` a.e. -/
@[expose] def HasParabolicW1p0Slices (u : E × β → ℝ) (Du : E × β → E)
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (ν : Measure β) : Prop :=
  AEStronglyMeasurable u ((mu.restrict Omega).prod ν) ∧
  AEStronglyMeasurable Du ((mu.restrict Omega).prod ν) ∧
  ∃ U : β → W1p mu Omega 2, ∀ᵐ t ∂ν, U t ∈ w1p0Submodule mu Omega 2 ∧
    (fun x ↦ u (x, t)) =ᵐ[mu.restrict Omega] W1p.value (U t) ∧
    (fun x ↦ Du (x, t)) =ᵐ[mu.restrict Omega] W1p.gradient (U t)

theorem hasParabolicW1p0Slices_def (u : E × β → ℝ) (Du : E × β → E)
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (ν : Measure β) :
    HasParabolicW1p0Slices u Du mu Omega ν =
      (AEStronglyMeasurable u ((mu.restrict Omega).prod ν) ∧
       AEStronglyMeasurable Du ((mu.restrict Omega).prod ν) ∧
       ∃ U : β → W1p mu Omega 2, ∀ᵐ t ∂ν, U t ∈ w1p0Submodule mu Omega 2 ∧
         (fun x ↦ u (x, t)) =ᵐ[mu.restrict Omega] W1p.value (U t) ∧
         (fun x ↦ Du (x, t)) =ᵐ[mu.restrict Omega] W1p.gradient (U t)) := rfl

@[simp, grind =] theorem hasParabolicW1p0Slices_iff {u : E × β → ℝ} {Du : E × β → E} :
    HasParabolicW1p0Slices u Du mu Omega ν ↔
      AEStronglyMeasurable u ((mu.restrict Omega).prod ν) ∧
      AEStronglyMeasurable Du ((mu.restrict Omega).prod ν) ∧
      ∃ U : β → W1p mu Omega 2, ∀ᵐ t ∂ν, U t ∈ w1p0Submodule mu Omega 2 ∧
        (fun x ↦ u (x, t)) =ᵐ[mu.restrict Omega] W1p.value (U t) ∧
        (fun x ↦ Du (x, t)) =ᵐ[mu.restrict Omega] W1p.gradient (U t) := Iff.rfl

/-- The zero space-time pair `(0, 0)` satisfies `HasParabolicW1p0Slices`. -/
theorem HasParabolicW1p0Slices.zero :
    HasParabolicW1p0Slices (0 : E × β → ℝ) (0 : E × β → E) mu Omega ν := by
  refine ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero, fun _ ↦ 0,
    Eventually.of_forall fun _ ↦ ⟨Submodule.zero_mem _, ?_, ?_⟩⟩
  · rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 (mu.restrict Omega)).symm
  · rw [map_zero]
    exact (Lp.coeFn_zero E 2 (mu.restrict Omega)).symm

/-- Almost-everywhere invariance of `HasParabolicW1p0Slices` on `(mu.restrict Omega).prod ν`. -/
theorem HasParabolicW1p0Slices.congr_ae [SFinite ν] {u₁ u₂ : E × β → ℝ} {Du₁ Du₂ : E × β → E}
    (h : HasParabolicW1p0Slices u₁ Du₁ mu Omega ν)
    (hu : u₁ =ᵐ[(mu.restrict Omega).prod ν] u₂) (hDu : Du₁ =ᵐ[(mu.restrict Omega).prod ν] Du₂) :
    HasParabolicW1p0Slices u₂ Du₂ mu Omega ν := by
  rcases h with ⟨hu_m, hDu_m, U, hU⟩
  refine ⟨hu_m.congr hu, hDu_m.congr hDu, U, ?_⟩
  filter_upwards [hU,
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu),
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hDu)]
    with t ⟨hUt, hut, hDut⟩ hu_eq hDu_eq
  exact ⟨hUt, Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hu_eq) hut,
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hDu_eq) hDut⟩

/-- Positive-part truncation stability of `HasParabolicW1p0Slices` for `0 ≤ k`. -/
theorem HasParabolicW1p0Slices.posPartAbove {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν) {k : ℝ} (hk : 0 ≤ k) :
    HasParabolicW1p0Slices (fun z ↦ max (u z - k) 0) ({z | k < u z}.indicator Du) mu Omega ν := by
  rcases h with ⟨hu_m, hDu_m, U, hU⟩
  refine ⟨((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hu_m, hDu_m.indicator₀ (nullMeasurableSet_lt aemeasurable_const hu_m.aemeasurable),
    fun t ↦ W1p.posPartAbove ENNReal.ofNat_ne_top hk (U t), ?_⟩
  filter_upwards [hU] with t ⟨hUt, hut, hDut⟩
  refine ⟨W1p.posPartAbove_mem_w1p0Submodule ENNReal.ofNat_ne_top hk hUt, ?_, ?_⟩
  · filter_upwards [hut, W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk (U t)] with x hx hv
    rw [hx, hv]
  · filter_upwards [hut, hDut, W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk (U t)]
      with x hx hdx hg
    rw [hg]; by_cases hlt : k < u (x, t)
    · simp [Set.indicator_of_mem, hlt, hx ▸ hlt, hdx]
    · simp [Set.indicator_of_notMem, hlt, hx ▸ hlt]

private lemma eLpNorm_mul_rpow_le_of_mem_Icc {A B : β → ℝ≥0∞}
    (hA : AEStronglyMeasurable A ν) (hB : AEStronglyMeasurable B ν)
    {r : ℝ≥0∞} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαr : 0 < α ∨ r = ∞) :
    eLpNorm (fun t ↦ A t ^ (1 - α) * B t ^ α) r ν ≤
      eLpNorm A ∞ ν ^ (1 - α) * eLpNorm B (ENNReal.ofReal α * r) ν ^ α := by
  rcases eq_or_lt_of_le (sub_nonneg.mpr hα1) with h1α_zero | h1α_pos
  · obtain rfl : α = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hα0 with hα_zero | hα_pos
    · obtain rfl : α = 0 := hα_zero.symm
      exact hαr.elim (fun hlt ↦ (lt_irrefl 0 hlt).elim) fun hr ↦ by subst hr; simp
    · have htr : ENNReal.HolderTriple ∞ r r := ⟨by simp⟩
      refine (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := ∞) (q := r) (r := r)
        (hA.aemeasurable.pow_const (1 - α)).aestronglyMeasurable
        (hB.aemeasurable.pow_const α).aestronglyMeasurable).trans_eq ?_
      rw [show eLpNorm (fun t ↦ A t ^ (1 - α)) ∞ ν = eLpNorm A ∞ ν ^ (1 - α) by
          simpa only [eNorm_eq_self, ENNReal.top_mul', ENNReal.ofReal_eq_zero, h1α_pos.not_ge,
            ite_false] using eLpNorm_eNorm_rpow A hA h1α_pos (p := ∞),
        show eLpNorm (fun t ↦ B t ^ α) r ν = eLpNorm B (ENNReal.ofReal α * r) ν ^ α by
          simpa only [eNorm_eq_self, mul_comm r] using eLpNorm_eNorm_rpow B hB hα_pos (p := r)]

/-- **Slice-indexed `α`-interpolated space-time Gagliardo--Nirenberg inequality** for any family
`U : β → W1p mu Omega 2` with `ν`-a.e. `U t ∈ W^{1,2}_0(Ω, μ)` and `0 < α` or `r = ∞`. -/
theorem eLpNorm_slice_le_dirichletGN_interp {U : β → W1p mu Omega 2}
    (hU0 : ∀ᵐ t ∂ν, U t ∈ w1p0Submodule mu Omega 2)
    {q : ℝ≥0∞} (hq : IsDirichletGNExponent (finrank ℝ E) q) (r : ℝ≥0∞)
    (hαr : 0 < dirichletGNAlpha (finrank ℝ E) q ∨ r = ∞)
    (hUq_m : AEStronglyMeasurable
      (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) q (mu.restrict Omega)) ν)
    (hU2_m : AEStronglyMeasurable
      (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) 2 (mu.restrict Omega)) ν)
    (hDU_m : AEStronglyMeasurable (fun t ↦ ‖W1p.gradient (U t)‖ₑ) ν) :
    let α := dirichletGNAlpha (finrank ℝ E) q
    eLpNorm (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) q (mu.restrict Omega)) r ν ≤
      ENNReal.ofReal (dirichletGNConst mu q hq) *
        eLpNorm (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) 2 (mu.restrict Omega)) ∞ ν ^ (1 - α) *
        eLpNorm (fun t ↦ ‖W1p.gradient (U t)‖ₑ) (ENNReal.ofReal α * r) ν ^ α := by
  intro α
  have hα := hq.dirichletGNAlpha_mem_Icc
  set K := ENNReal.ofReal (dirichletGNConst mu q hq)
  set A : β → ℝ≥0∞ := fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) 2 (mu.restrict Omega)
  set B : β → ℝ≥0∞ := fun t ↦ ‖W1p.gradient (U t)‖ₑ
  have hpt : ∀ᵐ t ∂ν, eLpNorm (W1p.value (U t) : E → ℝ) q (mu.restrict Omega) ≤
      K * (A t ^ (1 - α) * B t ^ α) :=
    hU0.mono fun _ ht ↦ by simpa only [K, A, B, α, mul_assoc] using
      eLpNorm_value_le_dirichletGNConst hq ht
  have hAB_m : AEStronglyMeasurable (fun t ↦ A t ^ (1 - α) * B t ^ α) ν :=
    ((hU2_m.aemeasurable.pow_const (1 - α)).mul
      (hDU_m.aemeasurable.pow_const α)).aestronglyMeasurable
  calc eLpNorm (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) q (mu.restrict Omega)) r ν
      ≤ eLpNorm (fun t ↦ K * (A t ^ (1 - α) * B t ^ α)) r ν :=
          eLpNorm_mono_eNorm_ae hUq_m (by simpa only [eNorm_eq_self] using hpt)
    _ = K * eLpNorm (fun t ↦ A t ^ (1 - α) * B t ^ α) r ν := by
          simpa only [eNorm_eq_self] using eLpNorm_const_mul_ennreal (c := K) (p := r) hAB_m
    _ ≤ K * eLpNorm A ∞ ν ^ (1 - α) * eLpNorm B (ENNReal.ofReal α * r) ν ^ α :=
          (mul_le_mul_right (eLpNorm_mul_rpow_le_of_mem_Icc hU2_m hDU_m hα.1 hα.2 hαr) K).trans_eq
            (mul_assoc _ _ _).symm

/-- **General `α`-interpolated space-time Gagliardo--Nirenberg inequality** for `(u, Du)` with
`W^{1,2}_0(Ω, μ)` slices: `‖u‖_{q, r} ≤ C_q * ‖u‖_{2, ∞}^{1 - α} * ‖Du‖_{2, α r}^α`. -/
theorem eMixedLpNorm_le_dirichletGN_interp [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν)
    {q : ℝ≥0∞} (hq : IsDirichletGNExponent (finrank ℝ E) q) (r : ℝ≥0∞)
    (hαr : 0 < dirichletGNAlpha (finrank ℝ E) q ∨ r = ∞) :
    let α := dirichletGNAlpha (finrank ℝ E) q
    eMixedLpNorm u q r (mu.restrict Omega) ν ≤
      ENNReal.ofReal (dirichletGNConst mu q hq) *
        eMixedLpNorm u 2 ∞ (mu.restrict Omega) ν ^ (1 - α) *
        eMixedLpNorm Du 2 (ENNReal.ofReal α * r) (mu.restrict Omega) ν ^ α := by
  intro α
  rcases h with ⟨hu_m, hDu_m, U, hU⟩
  have hU_ae (p : ℝ≥0∞) : (fun t ↦ eLpNorm (fun x ↦ u (x, t)) p (mu.restrict Omega)) =ᵐ[ν]
      fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) p (mu.restrict Omega) :=
    hU.mono fun _ ht ↦ eLpNorm_congr_ae ht.2.1
  have hDU_ae : (fun t ↦ eLpNorm (fun x ↦ Du (x, t)) 2 (mu.restrict Omega)) =ᵐ[ν]
      fun t ↦ ‖W1p.gradient (U t)‖ₑ :=
    hU.mono fun _ ht ↦ by dsimp only; rw [eLpNorm_congr_ae ht.2.2, Lp.eNorm_def]
  rw [eMixedLpNorm_def, eLpNorm_congr_ae (hU_ae q), eMixedLpNorm_def, eLpNorm_congr_ae (hU_ae 2),
    eMixedLpNorm_def, eLpNorm_congr_ae hDU_ae]
  exact eLpNorm_slice_le_dirichletGN_interp (hU.mono fun _ ht ↦ ht.1) hq r hαr
    ((hu_m.eLpNorm_prod_left (p := q)).congr (hU_ae q))
    ((hu_m.eLpNorm_prod_left (p := 2)).congr (hU_ae 2))
    ((hDu_m.eLpNorm_prod_left (p := 2)).congr hDU_ae)

/-- **Multiplicative parabolic Sobolev embedding in `ℝ≥0∞`** across all dimensions
`n = finrank ℝ E ≥ 1` and all admissible parabolic exponent pairs `(q, r)` (including `r = 2`,
`r = ∞`, and `q = ∞` when `n = 1`):
`‖u‖_{q, r} ≤ C_q * ‖u‖_{2, ∞}^{1 - 2 / r} * ‖Du‖_{2, 2}^{2 / r}`. -/
theorem eMixedLpNorm_le_parabolic_gn [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν)
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    eMixedLpNorm u q r (mu.restrict Omega) ν ≤
      ENNReal.ofReal (parabolicSobolevConst mu q hqr.isDirichletGNExponent.1) *
        eMixedLpNorm u 2 ∞ (mu.restrict Omega) ν ^ (1 - 2 * (r⁻¹).toReal) *
        eLpNorm Du 2 ((mu.restrict Omega).prod ν) ^ (2 * (r⁻¹).toReal) := by
  obtain ⟨_, _, _, hαr, hmul⟩ := parabolic_pair_props hqr
  obtain ⟨hq, hα_eq⟩ := hqr.isDirichletGNExponent
  have hinterp := eMixedLpNorm_le_dirichletGN_interp h hq r hαr
  dsimp only at hinterp; rw [hα_eq] at hinterp
  rcases eq_or_ne r ∞ with rfl | hr_top
  · simpa only [parabolicSobolevConst_def, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero,
      sub_zero, ENNReal.rpow_zero, mul_one] using hinterp
  · rwa [hmul hr_top, eMixedLpNorm_eq_eLpNorm_prod h.2.1 2] at hinterp

/-- Slice-indexed multiplicative parabolic Sobolev embedding in `ℝ≥0∞` across all admissible
parabolic exponent pairs `(q, r)`. -/
theorem eLpNorm_slice_le_parabolic_gn {U : β → W1p mu Omega 2}
    (hU0 : ∀ᵐ t ∂ν, U t ∈ w1p0Submodule mu Omega 2)
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r)
    (hUq_m : AEStronglyMeasurable
      (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) q (mu.restrict Omega)) ν)
    (hU2_m : AEStronglyMeasurable
      (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) 2 (mu.restrict Omega)) ν)
    (hDU_m : AEStronglyMeasurable (fun t ↦ ‖W1p.gradient (U t)‖ₑ) ν) :
    eLpNorm (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) q (mu.restrict Omega)) r ν ≤
      ENNReal.ofReal (parabolicSobolevConst mu q hqr.isDirichletGNExponent.1) *
        eLpNorm (fun t ↦ eLpNorm (W1p.value (U t) : E → ℝ) 2 (mu.restrict Omega)) ∞ ν ^
          (1 - 2 * (r⁻¹).toReal) *
        eLpNorm (fun t ↦ ‖W1p.gradient (U t)‖ₑ) 2 ν ^ (2 * (r⁻¹).toReal) := by
  obtain ⟨_, _, _, hαr, hmul⟩ := parabolic_pair_props hqr
  obtain ⟨hq, hα_eq⟩ := hqr.isDirichletGNExponent
  have hinterp := eLpNorm_slice_le_dirichletGN_interp hU0 hq r hαr hUq_m hU2_m hDU_m
  dsimp only at hinterp; rw [hα_eq] at hinterp
  rcases eq_or_ne r ∞ with rfl | hr_top
  · simpa only [parabolicSobolevConst_def, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero,
      sub_zero, ENNReal.rpow_zero, mul_one] using hinterp
  · rwa [hmul hr_top] at hinterp

/-- Automatic `L^{q, r}` space-time integrability of any `(u, Du)` with `W^{1,2}_0(Ω, μ)` slices
and finite `V_2` norm (`u ∈ L^{2, ∞}` and `Du ∈ L^2`), for every admissible parabolic pair `(q, r)`.
-/
theorem memMixedLp_of_hasParabolicW1p0Slices [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν) (hu : MemMixedLp u 2 ∞ (mu.restrict Omega) ν)
    (hDu : MemLp Du 2 ((mu.restrict Omega).prod ν))
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    MemMixedLp u q r (mu.restrict Omega) ν := by
  have hθ0 : 0 ≤ 2 * (r⁻¹).toReal := by positivity
  exact ⟨h.1, (eMixedLpNorm_le_parabolic_gn h hqr).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (parabolic_pair_props hqr).2.2.1)
        hu.eMixedLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg hθ0 hDu.eLpNorm_ne_top))⟩

/-- **Real-valued multiplicative parabolic Sobolev embedding** across all admissible parabolic
exponent pairs `(q, r)`. -/
theorem mixedLpNorm_le_parabolic_gn [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν) (hu : MemMixedLp u 2 ∞ (mu.restrict Omega) ν)
    (hDu : MemLp Du 2 ((mu.restrict Omega).prod ν))
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    mixedLpNorm u q r (mu.restrict Omega) ν ≤
      parabolicSobolevConst mu q hqr.isDirichletGNExponent.1 *
        mixedLpNorm u 2 ∞ (mu.restrict Omega) ν ^ (1 - 2 * (r⁻¹).toReal) *
        (eLpNorm Du 2 ((mu.restrict Omega).prod ν)).toReal ^ (2 * (r⁻¹).toReal) := by
  have hθ0 : 0 ≤ 2 * (r⁻¹).toReal := by positivity
  have hnt := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r :=
      parabolicSobolevConst mu q hqr.isDirichletGNExponent.1))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (parabolic_pair_props hqr).2.2.1)
        hu.eMixedLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hθ0 hDu.eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hnt (eMixedLpNorm_le_parabolic_gn h hqr)
  rwa [← mixedLpNorm_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (parabolicSobolevConst_pos hqr.isDirichletGNExponent.1).le,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← mixedLpNorm_def] at hreal

/-- **Extended-real Young-weighted and `V_2` additive parabolic Sobolev embeddings** across all
admissible parabolic pairs `(q, r)` (including `r = 2` and `r = ∞`). -/
theorem eMixedLpNorm_le_add_and_eParabolicV2Norm [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν)
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    let Cq := ENNReal.ofReal (parabolicSobolevConst mu q hqr.isDirichletGNExponent.1)
    let θ := 2 * (r⁻¹).toReal
    eMixedLpNorm u q r (mu.restrict Omega) ν ≤
        Cq * ENNReal.ofReal θ * eLpNorm Du 2 ((mu.restrict Omega).prod ν) +
          Cq * ENNReal.ofReal (1 - θ) * eMixedLpNorm u 2 ∞ (mu.restrict Omega) ν ∧
      Cq * ENNReal.ofReal θ * eLpNorm Du 2 ((mu.restrict Omega).prod ν) +
          Cq * ENNReal.ofReal (1 - θ) * eMixedLpNorm u 2 ∞ (mu.restrict Omega) ν ≤
        Cq * eParabolicV2Norm u Du (mu.restrict Omega) ν := by
  intro Cq θ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (parabolic_pair_props hqr).2.2.1
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hamgm := ENNReal.geom_mean_le_arith_mean2_weighted (NNReal.mk (1 - θ) h1θ0)
    (NNReal.mk θ hθ0) (eMixedLpNorm u 2 ∞ (mu.restrict Omega) ν)
    (eLpNorm Du 2 ((mu.restrict Omega).prod ν)) (NNReal.eq (sub_add_cancel 1 θ))
  refine ⟨(eMixedLpNorm_le_parabolic_gn h hqr).trans ?_, ?_⟩
  · rw [mul_assoc Cq]
    exact (mul_le_mul_right hamgm Cq).trans_eq (by
      rw [ENNReal.ofReal_eq_coe_nnreal hθ0, ENNReal.ofReal_eq_coe_nnreal h1θ0]; ring)
  · have hle1 : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.mpr hθ1
    have hle2 : ENNReal.ofReal (1 - θ) ≤ 1 := ENNReal.ofReal_le_one.mpr (sub_le_self 1 hθ0)
    rw [eParabolicV2Norm_def, mul_add, add_comm (Cq * eMixedLpNorm _ _ _ _ _)]
    exact add_le_add
      ((by gcongr : Cq * ENNReal.ofReal θ * _ ≤ Cq * 1 * _).trans_eq (by rw [mul_one]))
      ((by gcongr : Cq * ENNReal.ofReal (1 - θ) * _ ≤ Cq * 1 * _).trans_eq (by rw [mul_one]))

/-- Direct `ℝ≥0∞` parabolic `V_2` Sobolev embedding `‖u‖_{q, r} ≤ C_q * ‖(u, Du)‖_{V_2}`. -/
theorem eMixedLpNorm_le_parabolicV2Norm [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν)
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    eMixedLpNorm u q r (mu.restrict Omega) ν ≤
      ENNReal.ofReal (parabolicSobolevConst mu q hqr.isDirichletGNExponent.1) *
        eParabolicV2Norm u Du (mu.restrict Omega) ν :=
  (eMixedLpNorm_le_add_and_eParabolicV2Norm h hqr).1.trans
    (eMixedLpNorm_le_add_and_eParabolicV2Norm h hqr).2

/-- **Real-valued Young-weighted and `V_2` additive parabolic Sobolev embeddings** across all
admissible parabolic pairs `(q, r)` (including `r = 2` and `r = ∞`). -/
theorem mixedLpNorm_le_add_and_parabolicV2Norm [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν) (hu : MemMixedLp u 2 ∞ (mu.restrict Omega) ν)
    (hDu : MemLp Du 2 ((mu.restrict Omega).prod ν))
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    let Cq := parabolicSobolevConst mu q hqr.isDirichletGNExponent.1
    let θ := 2 * (r⁻¹).toReal
    mixedLpNorm u q r (mu.restrict Omega) ν ≤
        Cq * θ * (eLpNorm Du 2 ((mu.restrict Omega).prod ν)).toReal +
          Cq * (1 - θ) * mixedLpNorm u 2 ∞ (mu.restrict Omega) ν ∧
      Cq * θ * (eLpNorm Du 2 ((mu.restrict Omega).prod ν)).toReal +
          Cq * (1 - θ) * mixedLpNorm u 2 ∞ (mu.restrict Omega) ν ≤
        Cq * parabolicV2Norm u Du (mu.restrict Omega) ν := by
  intro Cq θ
  have hCq : 0 ≤ Cq := (parabolicSobolevConst_pos hqr.isDirichletGNExponent.1).le
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (parabolic_pair_props hqr).2.2.1
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (p₁ := mixedLpNorm u 2 ∞ (mu.restrict Omega) ν)
    (p₂ := (eLpNorm Du 2 ((mu.restrict Omega).prod ν)).toReal)
    (sub_nonneg.mpr hθ1) hθ0 (mixedLpNorm_nonneg _ _ _ _ _) ENNReal.toReal_nonneg
    (sub_add_cancel 1 θ)
  refine ⟨(mixedLpNorm_le_parabolic_gn h hu hDu hqr).trans ?_, ?_⟩
  · rw [mul_assoc Cq]; exact (mul_le_mul_of_nonneg_left hamgm hCq).trans_eq (by ring)
  · exact (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCq hθ1) ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCq (sub_le_self 1 hθ0))
        (mixedLpNorm_nonneg _ _ _ _ _))).trans_eq (by rw [parabolicV2Norm_def]; ring)

/-- Direct real-valued parabolic `V_2` Sobolev embedding
`mixedLpNorm u q r (mu.restrict Omega) ν ≤ C_q * parabolicV2Norm u Du (mu.restrict Omega) ν`. -/
theorem mixedLpNorm_le_parabolicV2Norm [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (h : HasParabolicW1p0Slices u Du mu Omega ν) (hu : MemMixedLp u 2 ∞ (mu.restrict Omega) ν)
    (hDu : MemLp Du 2 ((mu.restrict Omega).prod ν))
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    mixedLpNorm u q r (mu.restrict Omega) ν ≤
      parabolicSobolevConst mu q hqr.isDirichletGNExponent.1 *
        parabolicV2Norm u Du (mu.restrict Omega) ν :=
  (mixedLpNorm_le_add_and_parabolicV2Norm h hu hDu hqr).1.trans
    (mixedLpNorm_le_add_and_parabolicV2Norm h hu hDu hqr).2

end ParabolicSobolevEmbeddings

/-! ### Superlevel truncations, Chebyshev--Hölder bridges, and level measures -/

section SuperlevelChebyshev

/-- Pointwise upper truncation `u^k(z) = max(u(z) - k, 0)` of `u` above level `k : ℝ`. -/
@[expose] def posPartAboveFun {α : Type*} (k : ℝ) (u : α → ℝ) : α → ℝ := fun z ↦ max (u z - k) 0

theorem posPartAboveFun_def {α : Type*} (k : ℝ) (u : α → ℝ) :
    posPartAboveFun k u = fun z ↦ max (u z - k) 0 := rfl

@[simp, grind =] theorem posPartAboveFun_apply {α : Type*} (k : ℝ) (u : α → ℝ) (z : α) :
    posPartAboveFun k u z = max (u z - k) 0 := rfl

theorem posPartAboveFun_nonneg {α : Type*} (k : ℝ) (u : α → ℝ) (z : α) :
    0 ≤ posPartAboveFun k u z := le_max_right _ _

@[simp, grind =] theorem posPartAboveFun_zero_input {α : Type*} {k : ℝ} (hk : 0 ≤ k) :
    posPartAboveFun k (0 : α → ℝ) = 0 := by ext z; simp [posPartAboveFun, hk]

/-- Strict superlevel set `{z | k < u z}` of `u` above level `k : ℝ`. -/
@[expose] def superlevelSet {α : Type*} (k : ℝ) (u : α → ℝ) : Set α := {z | k < u z}

theorem superlevelSet_def {α : Type*} (k : ℝ) (u : α → ℝ) :
    superlevelSet k u = {z | k < u z} := rfl

@[simp, grind =] theorem mem_superlevelSet_iff {α : Type*} {k : ℝ} {u : α → ℝ} {z : α} :
    z ∈ superlevelSet k u ↔ k < u z := Iff.rfl

/-- Antitonicity of `superlevelSet k u` in the truncation level `k`. -/
theorem superlevelSet_antitone {α : Type*} (u : α → ℝ) :
    Antitone fun k ↦ superlevelSet k u := fun _ _ hkl _ hz ↦ hkl.trans_lt hz

/-- Integral parabolic level measure `μ(k) = ∫ t, (μ.real {x | k < u(x, t)})^{r / q} ∂ν`. -/
@[expose] def parabolicLevelMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (u : α × β → ℝ) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) : ℝ → ℝ :=
  fun k ↦ ∫ t, (μ.real {x | k < u (x, t)}) ^ (r.toReal * (q⁻¹).toReal) ∂ν

theorem parabolicLevelMeasure_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (u : α × β → ℝ) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) (k : ℝ) :
    parabolicLevelMeasure u q r μ ν k =
      ∫ t, (μ.real {x | k < u (x, t)}) ^ (r.toReal * (q⁻¹).toReal) ∂ν := rfl

@[simp] theorem parabolicLevelMeasure_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (u : α × β → ℝ) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) (k : ℝ) :
    0 ≤ parabolicLevelMeasure u q r μ ν k :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg measureReal_nonneg _

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- `AEStronglyMeasurable` preservation under `posPartAboveFun k`. -/
theorem aestronglyMeasurable_posPartAboveFun {u : α → ℝ} {μ₀ : Measure α}
    (hu : AEStronglyMeasurable u μ₀) (k : ℝ) :
    AEStronglyMeasurable (posPartAboveFun k u) μ₀ :=
  ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hu

/-- Null measurability of `superlevelSet k u` for `AEStronglyMeasurable` `u`. -/
theorem nullMeasurableSet_superlevelSet {u : α → ℝ} {μ₀ : Measure α}
    (hu : AEStronglyMeasurable u μ₀) (k : ℝ) :
    NullMeasurableSet (superlevelSet k u) μ₀ :=
  nullMeasurableSet_lt aemeasurable_const hu.aemeasurable

/-- `AEStronglyMeasurable` of the unit indicator of `superlevelSet k u`. -/
theorem aestronglyMeasurable_indicator_superlevelSet {u : α → ℝ} {μ₀ : Measure α}
    (hu : AEStronglyMeasurable u μ₀) (k : ℝ) :
    AEStronglyMeasurable ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) μ₀ :=
  aestronglyMeasurable_const.indicator₀ (nullMeasurableSet_superlevelSet hu k)

/-- **Chebyshev--Hölder superlevel bridge in `ℝ≥0∞`**: for `k ≤ h`,
`ENNReal.ofReal (h - k) * ‖𝟏_{u > h}‖_{q, r} ≤ ‖u^k‖_{q, r}`. -/
theorem eMixedLpNorm_indicator_superlevelSet_le [SFinite μ] [SFinite ν] {u : α × β → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {k h : ℝ} (hkh : k ≤ h) (q r : ℝ≥0∞) :
    ENNReal.ofReal (h - k) *
        eMixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      eMixedLpNorm (posPartAboveFun k u) q r μ ν := by
  have h1m := aestronglyMeasurable_indicator_superlevelSet hu h
  rw [← Real.eNorm_eq_ofReal (sub_nonneg.mpr hkh), ← eMixedLpNorm_const_smul (h - k) h1m q r]
  refine eMixedLpNorm_mono_ae (h1m.const_smul (h - k)) (Eventually.of_forall fun z ↦ ?_) q r
  by_cases hz : z ∈ superlevelSet h u
  · have hlt : h < u z := hz; have hpos : 0 ≤ u z - k := by linarith
    rw [Pi.smul_apply, Set.indicator_of_mem hz, smul_eq_mul, mul_one, posPartAboveFun_apply,
      max_eq_left hpos, Real.norm_of_nonneg (sub_nonneg.mpr hkh), Real.norm_of_nonneg hpos]
    linarith
  · rw [Pi.smul_apply, Set.indicator_of_notMem hz, smul_zero, norm_zero]; exact norm_nonneg _

/-- Antitonicity of `eMixedLpNorm` of the superlevel indicator in the level parameter. -/
theorem eMixedLpNorm_indicator_superlevelSet_antitone [SFinite μ] [SFinite ν] {u : α × β → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {k h : ℝ} (hkh : k ≤ h) (q r : ℝ≥0∞) :
    eMixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      eMixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν := by
  refine eMixedLpNorm_mono_ae (aestronglyMeasurable_indicator_superlevelSet hu h)
    (Eventually.of_forall fun z ↦ ?_) q r
  by_cases hz : h < u z
  · have hzk : k < u z := hkh.trans_lt hz; simp [superlevelSet, hz, hzk]
  · simp [superlevelSet, hz]

/-- Universal product-measure upper bound on `eMixedLpNorm` of the superlevel indicator. -/
theorem eMixedLpNorm_indicator_superlevelSet_le_univ [SFinite μ] [SFinite ν]
    {u : α × β → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν)) (k : ℝ) (q r : ℝ≥0∞) :
    eMixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      (μ univ) ^ (q⁻¹).toReal * (ν univ) ^ (r⁻¹).toReal := by
  refine (eMixedLpNorm_mono_ae (aestronglyMeasurable_indicator_superlevelSet hu k)
    (Eventually.of_forall fun z ↦ ?_) q r).trans
    (eMixedLpNorm_indicator_prod_le MeasurableSet.univ MeasurableSet.univ q r)
  by_cases hz : k < u z <;> simp [superlevelSet, hz]

/-- Finite-measure `MemMixedLp` membership of the superlevel indicator. -/
theorem memMixedLp_indicator_superlevelSet [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : α × β → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν)) (k : ℝ) (q r : ℝ≥0∞) :
    MemMixedLp ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν :=
  ⟨aestronglyMeasurable_indicator_superlevelSet hu k,
    (eMixedLpNorm_indicator_superlevelSet_le_univ hu k q r).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top μ univ))
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top ν univ)))⟩

/-- Real-valued product-measure upper bound on `mixedLpNorm` of the superlevel indicator. -/
theorem mixedLpNorm_indicator_superlevelSet_le_univ [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : α × β → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν)) (k : ℝ) (q r : ℝ≥0∞) :
    mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      (μ.real univ) ^ (q⁻¹).toReal * (ν.real univ) ^ (r⁻¹).toReal := by
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top μ univ))
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top ν univ)))
    (eMixedLpNorm_indicator_superlevelSet_le_univ hu k q r)
  rwa [← mixedLpNorm_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← measureReal_def, ← measureReal_def] at hle

/-- Antitonicity of `mixedLpNorm` of the superlevel indicator in the level parameter. -/
theorem mixedLpNorm_indicator_superlevelSet_antitone [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : α × β → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν)) {k h : ℝ} (hkh : k ≤ h) (q r : ℝ≥0∞) :
    mixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν :=
  ENNReal.toReal_mono (memMixedLp_indicator_superlevelSet hu k q r).eMixedLpNorm_ne_top
    (eMixedLpNorm_indicator_superlevelSet_antitone hu hkh q r)

/-- **Real-valued Chebyshev--Hölder superlevel bridge**: for `k ≤ h` and `u^k ∈ L^{q, r}(μ × ν)`,
`(h - k) * mixedLpNorm (𝟏_{u > h}) q r μ ν ≤ mixedLpNorm (u^k) q r μ ν`. -/
theorem mixedLpNorm_indicator_superlevelSet_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : α × β → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν)) {k h : ℝ} (hkh : k ≤ h)
    {q r : ℝ≥0∞} (huk : MemMixedLp (posPartAboveFun k u) q r μ ν) :
    (h - k) * mixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      mixedLpNorm (posPartAboveFun k u) q r μ ν := by
  have hreal := ENNReal.toReal_mono huk.eMixedLpNorm_ne_top
    (eMixedLpNorm_indicator_superlevelSet_le hu hkh q r)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hkh), ← mixedLpNorm_def,
    ← mixedLpNorm_def] at hreal

/-- Vanishing of `mixedLpNorm ((superlevelSet k u).indicator (fun _ ↦ 1)) q r μ ν` (`q ≠ 0`,
`r ≠ 0`) on a finite-measure product space implies `u ≤ k` almost everywhere on `μ.prod ν`. -/
theorem ae_le_of_mixedLpNorm_indicator_superlevelSet_eq_zero [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : α × β → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν)) {k : ℝ} {q r : ℝ≥0∞}
    (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hzero : mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν = 0) :
    ∀ᵐ z ∂μ.prod ν, u z ≤ k := by
  have he_zero : eMixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν = 0 := by
    rw [← ofReal_mixedLpNorm (memMixedLp_indicator_superlevelSet hu k q r), hzero,
      ENNReal.ofReal_zero]
  rw [eMixedLpNorm_def, eLpNorm_eq_zero_iff hr0] at he_zero
  obtain ⟨S, hSm, hS_ae⟩ := nullMeasurableSet_superlevelSet hu k
  have hS_sw : ∀ᵐ z ∂ν.prod μ, (z.swap ∈ superlevelSet k u) = (z.swap ∈ S) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hS_ae.mono fun _ hz ↦ propext (by simpa [eq_iff_iff] using hz))
  have hsec_null : ∀ᵐ t ∂ν, μ {x | (x, t) ∈ S} = 0 := by
    filter_upwards [he_zero, Measure.ae_ae_of_ae_prod hS_sw] with t ht hst
    rw [Pi.zero_apply, eLpNorm_eq_zero_iff hq0] at ht; rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ht, hst] with x hx0 hxeq hxS
    have hxk : (x, t) ∈ superlevelSet k u := hxeq.mpr hxS; simp [hxk] at hx0
  have hprod_null : (μ.prod ν) (superlevelSet k u) = 0 := by
    rw [measure_congr hS_ae, ← Measure.measurePreserving_swap.measure_preimage
      hSm.nullMeasurableSet, Measure.prod_apply (measurable_swap hSm)]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_swap hSm))).mpr
      hsec_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hprod_null] with z hz using not_lt.mp hz

/-- Identification of `mixedLpNorm ((superlevelSet k u).indicator (fun _ ↦ 1)) q r μ ν` with
`(parabolicLevelMeasure u q r μ ν k) ^ (1 / r.toReal)` for finite positive exponents `q, r`. -/
theorem mixedLpNorm_indicator_superlevelSet_eq_parabolicLevelMeasure_rpow
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α × β → ℝ} (hu : Measurable u) (k : ℝ)
    {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν =
      (parabolicLevelMeasure u q r μ ν k) ^ (1 / r.toReal) := by
  have hD : MeasurableSet (superlevelSet k u) := measurableSet_lt measurable_const hu
  rw [mixedLpNorm_def, eMixedLpNorm_indicator_set hD hq0 hq hr0 hr, ← ENNReal.toReal_rpow]
  congr 1
  have hexp : r.toReal / q.toReal = r.toReal * (q⁻¹).toReal := by
    rw [ENNReal.toReal_inv, div_eq_mul_inv]
  have hint : Integrable (fun t ↦ (μ.real {x | k < u (x, t)}) ^ (r.toReal * (q⁻¹).toReal)) ν :=
    Integrable.of_bound ((ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_right hD)).pow_const _).aestronglyMeasurable
      ((μ.real univ) ^ (r.toReal * (q⁻¹).toReal)) (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)]
        exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (subset_univ _))
          (by positivity))
  rw [show ∫⁻ t, (μ ((fun x ↦ (x, t)) ⁻¹' superlevelSet k u)) ^ (r.toReal / q.toReal) ∂ν =
      ENNReal.ofReal (parabolicLevelMeasure u q r μ ν k) by
    rw [parabolicLevelMeasure_def, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg measureReal_nonneg _)]
    refine lintegral_congr fun _ ↦ ?_
    rw [hexp, measureReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by positivity), ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl,
    ENNReal.toReal_ofReal (parabolicLevelMeasure_nonneg u q r μ ν k)]

end SuperlevelChebyshev

/-! ### Ladyzhenskaya--Solonnikov--Ural'ceva single-term and two-term De Giorgi bounds -/

section ParabolicDeGiorgi

/-- **Ladyzhenskaya--Solonnikov--Ural'ceva explicit parabolic De Giorgi bound**:
`2 M₀ [1 + 2^{2 / κ + 1 / κ²} (β C)^{1 + 1 / κ} T^{(1 + κ) / r} |Ω|^{(1 + κ) / q}]`. -/
@[expose] def parabolicDeGiorgiBound (M₀ β C κ T volOmega : ℝ) (q r : ℝ≥0∞) : ℝ :=
  2 * M₀ * (1 + (2 : ℝ) ^ (2 / κ + 1 / κ ^ 2) * (β * C) ^ (1 + 1 / κ) *
    T ^ ((1 + κ) * (r⁻¹).toReal) * volOmega ^ ((1 + κ) * (q⁻¹).toReal))

theorem parabolicDeGiorgiBound_def (M₀ β C κ T volOmega : ℝ) (q r : ℝ≥0∞) :
    parabolicDeGiorgiBound M₀ β C κ T volOmega q r =
      2 * M₀ * (1 + (2 : ℝ) ^ (2 / κ + 1 / κ ^ 2) * (β * C) ^ (1 + 1 / κ) *
        T ^ ((1 + κ) * (r⁻¹).toReal) * volOmega ^ ((1 + κ) * (q⁻¹).toReal)) := rfl

@[simp, grind =] theorem parabolicDeGiorgiBound_zero_left (β C κ T volOmega : ℝ) (q r : ℝ≥0∞) :
    parabolicDeGiorgiBound 0 β C κ T volOmega q r = 0 := by simp [parabolicDeGiorgiBound]

/-- Nonnegativity of `parabolicDeGiorgiBound` for nonnegative inputs. -/
theorem parabolicDeGiorgiBound_nonneg {M₀ β C κ T volOmega : ℝ}
    (hM₀ : 0 ≤ M₀) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hT : 0 ≤ T) (hvol : 0 ≤ volOmega) (q r : ℝ≥0∞) :
    0 ≤ parabolicDeGiorgiBound M₀ β C κ T volOmega q r := by
  rw [parabolicDeGiorgiBound_def]; positivity

private lemma ae_le_of_mixedLpNorm_indicator_superlevelSet_nonpos {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α × γ → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {k : ℝ} {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hle : mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤ 0) :
    ∀ᵐ z ∂μ.prod ν, u z ≤ k :=
  ae_le_of_mixedLpNorm_indicator_superlevelSet_eq_zero hu hq0 hr0
    (le_antisymm hle (mixedLpNorm_nonneg _ _ _ _ _))

private lemma ae_le_zero_of_forall_pos_ae_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {K : ℝ} (h : ∀ M : ℝ, 0 < M → ∀ᵐ z ∂μ, u z ≤ M * K) :
    ∀ᵐ z ∂μ, u z ≤ 0 := by
  have hall : ∀ n : ℕ, ∀ᵐ z ∂μ, u z ≤ (1 / ((n : ℝ) + 1)) * K := fun n ↦ h _ (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * K) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K
  filter_upwards [ae_all_iff.mpr hall] with z hz using ge_of_tendsto' hlim hz

private lemma dyadic_level_properties {M₁ : ℝ} (hM₁ : 0 < M₁) :
    let km : ℕ → ℝ := fun m ↦ M₁ * (2 - (2 ^ m : ℝ)⁻¹)
    km 0 = M₁ ∧ (∀ m, M₁ ≤ km m) ∧ (∀ m, km m ≤ km (m + 1)) ∧ (∀ m, km m ≤ 2 * M₁) ∧
      (∀ m, km (m + 1) - km m = M₁ * (2 ^ (m + 1) : ℝ)⁻¹) ∧
      (∀ m, km m / (km (m + 1) - km m) ≤ 4 * (2 : ℝ) ^ m) := by
  intro km
  have hk_le : ∀ m, km m ≤ 2 * M₁ := fun m ↦ by
    have : 0 ≤ (2 ^ m : ℝ)⁻¹ := by positivity
    dsimp only [km]; nlinarith
  have hgap : ∀ m, km (m + 1) - km m = M₁ * (2 ^ (m + 1) : ℝ)⁻¹ := fun m ↦ by
    dsimp only [km]; rw [pow_succ]; field_simp; ring
  refine ⟨by simp [km]; ring, fun m ↦ ?_, fun m ↦ ?_, hk_le, hgap, fun m ↦ ?_⟩
  · have : (2 ^ m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    dsimp only [km]; nlinarith
  · have : (2 ^ (m + 1) : ℝ)⁻¹ ≤ (2 ^ m : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ m))
    dsimp only [km]; nlinarith
  · rw [hgap m, div_le_iff₀ (by positivity)]
    exact (hk_le m).trans_eq (by rw [pow_succ]; field_simp; ring)

private lemma le_zero_two_mul_of_dyadic_chebyshev {y : ℝ → ℝ} (hy_nn : ∀ k, 0 ≤ y k)
    (hy_anti : Antitone y) {M₁ A κ : ℝ} (hM₁ : 0 < M₁) (hA : 0 < A) (hκ : 0 < κ)
    (hyM₁ : y M₁ ≤ A ^ (-κ⁻¹) * (2 : ℝ) ^ (-(κ ^ 2)⁻¹))
    (hstep : ∀ k h, M₁ ≤ k → k ≤ h → (h - k) * y h ≤ (A / 4) * k * y k ^ (1 + κ)) :
    y (2 * M₁) ≤ 0 := by
  obtain ⟨hk0, hk_ge, hk_mono, hk_le, hgap, hrat⟩ := dyadic_level_properties hM₁
  set km : ℕ → ℝ := fun m ↦ M₁ * (2 - (2 ^ m : ℝ)⁻¹)
  have hrec : ∀ m, y (km (m + 1)) ≤ A * (2 : ℝ) ^ m * y (km m) ^ (1 + κ) := fun m ↦ by
    have hs := hstep (km m) (km (m + 1)) (hk_ge m) (hk_mono m)
    rw [mul_comm _ (y _), ← le_div_iff₀ (by rw [hgap m]; positivity),
      show A / 4 * km m * y (km m) ^ (1 + κ) / (km (m + 1) - km m) =
        (A / 4) * (km m / (km (m + 1) - km m)) * y (km m) ^ (1 + κ) by ring] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrat m) (by positivity))
      (Real.rpow_nonneg (hy_nn _) _)).trans_eq (by ring))
  have hlim := tendsto_atTop_zero_of_le_mul_pow_mul_rpow (fun m ↦ hy_nn (km m)) one_lt_two hκ
    (by simpa only [km, hk0] using hyM₁) hrec
  exact ge_of_tendsto' hlim fun m ↦ hy_anti (hk_le m)

private lemma ae_le_parabolicDeGiorgiBound_pos {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α × γ → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    {M₀ β C κ : ℝ} (hM₀ : 0 < M₀) (hβ : 0 < β) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hcheb : ∀ k h, M₀ ≤ k → k ≤ h →
      (h - k) * mixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
        β * C * k *
          (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν) ^ (1 + κ)) :
    ∀ᵐ z ∂μ.prod ν, u z ≤ parabolicDeGiorgiBound M₀ β C κ (ν.real univ) (μ.real univ) q r := by
  set y : ℝ → ℝ := fun k ↦ mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν
  set Y₀ : ℝ := (ν.real univ) ^ (r⁻¹).toReal * (μ.real univ) ^ (q⁻¹).toReal
  have hY₀_nn : 0 ≤ Y₀ := by positivity
  have hy_nn : ∀ k, 0 ≤ y k := fun _ ↦ mixedLpNorm_nonneg _ _ _ _ _
  have hy_le_Y₀ : y M₀ ≤ Y₀ :=
    (mixedLpNorm_indicator_superlevelSet_le_univ hu M₀ q r).trans_eq (mul_comm _ _)
  set δ : ℝ := (2 : ℝ) ^ (2 / κ + 1 / κ ^ 2) * (β * C) ^ (1 + 1 / κ) * Y₀ ^ (1 + κ)
  have hδ_nn : 0 ≤ δ := by have : 0 ≤ β * C := mul_nonneg hβ.le hC; positivity
  set M₁ : ℝ := M₀ * (1 + δ)
  have hM₁_ge : M₀ ≤ M₁ := le_mul_of_one_le_right hM₀.le (by linarith)
  have hM₁_pos : 0 < M₁ := hM₀.trans_le hM₁_ge
  have h2M₁_eq : 2 * M₁ = parabolicDeGiorgiBound M₀ β C κ (ν.real univ) (μ.real univ) q r := by
    dsimp only [M₁, δ]
    rw [parabolicDeGiorgiBound_def, show Y₀ ^ (1 + κ) =
        (ν.real univ) ^ ((1 + κ) * (r⁻¹).toReal) * (μ.real univ) ^ ((1 + κ) * (q⁻¹).toReal) by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul measureReal_nonneg,
        ← Real.rpow_mul measureReal_nonneg, mul_comm (r⁻¹).toReal, mul_comm (q⁻¹).toReal]]; ring
  rw [← h2M₁_eq]
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hstep := hcheb M₀ (2 * M₁) le_rfl (by linarith)
    simp only [mul_zero, zero_mul] at hstep
    exact ae_le_of_mixedLpNorm_indicator_superlevelSet_nonpos hu hq0 hr0
      (nonpos_of_mul_nonpos_right hstep (by linarith))
  · rcases eq_or_lt_of_le hY₀_nn with hY₀_zero | hY₀_pos
    · exact ae_le_of_mixedLpNorm_indicator_superlevelSet_nonpos hu hq0 hr0
        ((mixedLpNorm_indicator_superlevelSet_antitone hu (by linarith : M₀ ≤ 2 * M₁) q r).trans
          (hy_le_Y₀.trans hY₀_zero.symm.le))
    · have hβC_pos : 0 < β * C := mul_pos hβ hC_pos
      have hδ_pos : 0 < δ := by positivity
      have hyM₁ : y M₁ ≤ (4 * β * C) ^ (-κ⁻¹) * (2 : ℝ) ^ (-(κ ^ 2)⁻¹) := by
        have hstep0 := (hcheb M₀ M₁ le_rfl hM₁_ge).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy_nn M₀) hy_le_Y₀ (by positivity))
            (by positivity))
        rw [show M₁ - M₀ = M₀ * δ by simp only [M₁]; ring, mul_comm _ (y M₁),
          ← le_div_iff₀ (by positivity)] at hstep0
        refine hstep0.trans_eq ?_
        rw [div_eq_iff (by positivity : M₀ * δ ≠ 0),
          show (4 * β * C) ^ (-κ⁻¹) = (2 : ℝ) ^ (-2 / κ) * (β * C) ^ (-κ⁻¹) by
            rw [show 4 * β * C = (2 : ℝ) ^ (2 : ℝ) * (β * C) by norm_num; ring,
              Real.mul_rpow (by positivity) hβC_pos.le, ← Real.rpow_mul zero_le_two,
              show (2 : ℝ) * -κ⁻¹ = -2 / κ by ring]]
        have h2_comb : (2 : ℝ) ^ (-2 / κ) * (2 : ℝ) ^ (-(κ ^ 2)⁻¹) *
            (2 : ℝ) ^ (2 / κ + 1 / κ ^ 2) = 1 := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
            show -2 / κ + -(κ ^ 2)⁻¹ + (2 / κ + 1 / κ ^ 2) = 0 by ring, Real.rpow_zero]
        have hβC_comb : (β * C) ^ (-κ⁻¹) * (β * C) ^ (1 + 1 / κ) = β * C := by
          rw [← Real.rpow_add hβC_pos, show -κ⁻¹ + (1 + 1 / κ) = 1 by rw [one_div]; ring,
            Real.rpow_one]
        dsimp only [δ]
        calc β * C * M₀ * Y₀ ^ (1 + κ)
            = ((2 : ℝ) ^ (-2 / κ) * (2 : ℝ) ^ (-(κ ^ 2)⁻¹) * (2 : ℝ) ^ (2 / κ + 1 / κ ^ 2)) *
                ((β * C) ^ (-κ⁻¹) * (β * C) ^ (1 + 1 / κ)) * M₀ * Y₀ ^ (1 + κ) := by
              rw [h2_comb, hβC_comb, one_mul]
          _ = _ := by ring
      exact ae_le_of_mixedLpNorm_indicator_superlevelSet_nonpos hu hq0 hr0
        (le_zero_two_mul_of_dyadic_chebyshev hy_nn
          (fun _ _ hab ↦ mixedLpNorm_indicator_superlevelSet_antitone hu hab q r)
          hM₁_pos (by positivity) hκ hyM₁ fun k h hk hkh ↦
          (hcheb k h (hM₁_ge.trans hk) hkh).trans_eq (by ring))

/-- **General single-term parabolic De Giorgi essential-supremum bound** on a finite-measure
product space `μ × ν` (including `M₀ = 0` and `q = ∞`). -/
theorem ae_le_parabolicDeGiorgiBound_prod {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α × γ → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    {M₀ β C κ : ℝ} (hM₀ : 0 ≤ M₀) (hβ : 0 < β) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hemb : ∀ k, M₀ ≤ k → MemMixedLp (posPartAboveFun k u) q r μ ν)
    (hv2 : ∀ k, M₀ ≤ k →
      mixedLpNorm (posPartAboveFun k u) q r μ ν ≤
        β * C * k *
          (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ ν) ^ (1 + κ)) :
    ∀ᵐ z ∂μ.prod ν, u z ≤ parabolicDeGiorgiBound M₀ β C κ (ν.real univ) (μ.real univ) q r := by
  have hcheb := fun k h (hk : M₀ ≤ k) (hkh : k ≤ h) ↦
    (mixedLpNorm_indicator_superlevelSet_le hu hkh (hemb k hk)).trans (hv2 k hk)
  rcases eq_or_lt_of_le hM₀ with rfl | hM₀_pos
  · rw [parabolicDeGiorgiBound_zero_left]
    refine ae_le_zero_of_forall_pos_ae_le_mul (K := 2 * (1 + (2 : ℝ) ^ (2 / κ + 1 / κ ^ 2) *
      (β * C) ^ (1 + 1 / κ) * (ν.real univ) ^ ((1 + κ) * (r⁻¹).toReal) *
      (μ.real univ) ^ ((1 + κ) * (q⁻¹).toReal))) fun M hM ↦ ?_
    filter_upwards [ae_le_parabolicDeGiorgiBound_pos hu hq0 hr0 hM hβ hC hκ
      fun k h hk hkh ↦ hcheb k h (hM.le.trans hk) hkh] with z hz
    simpa only [parabolicDeGiorgiBound_def, mul_assoc, mul_left_comm (2 : ℝ)] using hz
  · exact ae_le_parabolicDeGiorgiBound_pos hu hq0 hr0 hM₀_pos hβ hC hκ hcheb

/-- Explicit essential-supremum bound for the two-term parabolic level-set De Giorgi inequality. -/
@[expose] def parabolicDeGiorgiTwoTermBound
    (M₀ β₁ β₂ C₁ C₂ κ₁ κ₂ T volOmega : ℝ) (q₁ r₁ q₂ r₂ : ℝ≥0∞) : ℝ :=
  let κ := min κ₁ κ₂
  let D := 4 * (β₁ + β₂) * (C₁ + C₂) + 1
  let S₀ := C₁ * (T ^ (r₁⁻¹).toReal * volOmega ^ (q₁⁻¹).toReal) ^ (1 + κ₁) +
    C₂ * (T ^ (r₂⁻¹).toReal * volOmega ^ (q₂⁻¹).toReal) ^ (1 + κ₂)
  2 * M₀ * (1 + (β₁ + β₂) * S₀ * D ^ (1 / κ) * (2 : ℝ) ^ (1 + 1 / κ ^ 2))

theorem parabolicDeGiorgiTwoTermBound_def
    (M₀ β₁ β₂ C₁ C₂ κ₁ κ₂ T volOmega : ℝ) (q₁ r₁ q₂ r₂ : ℝ≥0∞) :
    parabolicDeGiorgiTwoTermBound M₀ β₁ β₂ C₁ C₂ κ₁ κ₂ T volOmega q₁ r₁ q₂ r₂ =
      2 * M₀ * (1 + (β₁ + β₂) *
        (C₁ * (T ^ (r₁⁻¹).toReal * volOmega ^ (q₁⁻¹).toReal) ^ (1 + κ₁) +
          C₂ * (T ^ (r₂⁻¹).toReal * volOmega ^ (q₂⁻¹).toReal) ^ (1 + κ₂)) *
        (4 * (β₁ + β₂) * (C₁ + C₂) + 1) ^ (1 / min κ₁ κ₂) *
        (2 : ℝ) ^ (1 + 1 / (min κ₁ κ₂) ^ 2)) := rfl

@[simp, grind =] theorem parabolicDeGiorgiTwoTermBound_zero_left
    (β₁ β₂ C₁ C₂ κ₁ κ₂ T volOmega : ℝ) (q₁ r₁ q₂ r₂ : ℝ≥0∞) :
    parabolicDeGiorgiTwoTermBound 0 β₁ β₂ C₁ C₂ κ₁ κ₂ T volOmega q₁ r₁ q₂ r₂ = 0 := by
  simp [parabolicDeGiorgiTwoTermBound]

private lemma ae_le_parabolicDeGiorgiTwoTermBound_pos {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α × γ → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {q₁ r₁ q₂ r₂ : ℝ≥0∞} (hq₁0 : q₁ ≠ 0) (hr₁0 : r₁ ≠ 0)
    {M₀ β₁ β₂ C₁ C₂ κ₁ κ₂ : ℝ} (hM₀ : 0 < M₀) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hcheb₁ : ∀ k h, M₀ ≤ k → k ≤ h →
      (h - k) * mixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁ μ ν ≤
        β₁ * k * (C₁ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁ μ ν) ^
            (1 + κ₁) +
          C₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂ μ ν) ^
            (1 + κ₂)))
    (hcheb₂ : ∀ k h, M₀ ≤ k → k ≤ h →
      (h - k) * mixedLpNorm ((superlevelSet h u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂ μ ν ≤
        β₂ * k * (C₁ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁ μ ν) ^
            (1 + κ₁) +
          C₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂ μ ν) ^
            (1 + κ₂))) :
    ∀ᵐ z ∂μ.prod ν, u z ≤ parabolicDeGiorgiTwoTermBound M₀ β₁ β₂ C₁ C₂ κ₁ κ₂
      (ν.real univ) (μ.real univ) q₁ r₁ q₂ r₂ := by
  set y₁ : ℝ → ℝ := fun k ↦ mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁ μ ν
  set y₂ : ℝ → ℝ := fun k ↦ mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂ μ ν
  set Y₁ : ℝ := (ν.real univ) ^ (r₁⁻¹).toReal * (μ.real univ) ^ (q₁⁻¹).toReal
  set Y₂ : ℝ := (ν.real univ) ^ (r₂⁻¹).toReal * (μ.real univ) ^ (q₂⁻¹).toReal
  have hy₁_nn : ∀ k, 0 ≤ y₁ k := fun _ ↦ mixedLpNorm_nonneg _ _ _ _ _
  have hy₂_nn : ∀ k, 0 ≤ y₂ k := fun _ ↦ mixedLpNorm_nonneg _ _ _ _ _
  have hy₁_Y₁ : y₁ M₀ ≤ Y₁ :=
    (mixedLpNorm_indicator_superlevelSet_le_univ hu M₀ q₁ r₁).trans_eq (mul_comm _ _)
  have hy₂_Y₂ : y₂ M₀ ≤ Y₂ :=
    (mixedLpNorm_indicator_superlevelSet_le_univ hu M₀ q₂ r₂).trans_eq (mul_comm _ _)
  set κ : ℝ := min κ₁ κ₂
  have hκ_pos : 0 < κ := lt_min hκ₁ hκ₂
  set D : ℝ := 4 * (β₁ + β₂) * (C₁ + C₂) + 1
  have hD_ge1 : 1 ≤ D := by
    have : 0 ≤ 4 * (β₁ + β₂) * (C₁ + C₂) := by positivity
    dsimp only [D]; linarith
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  set S₀ : ℝ := C₁ * Y₁ ^ (1 + κ₁) + C₂ * Y₂ ^ (1 + κ₂)
  have hS₀_nn : 0 ≤ S₀ := by positivity
  set δ : ℝ := (β₁ + β₂) * S₀ * D ^ (1 / κ) * (2 : ℝ) ^ (1 + 1 / κ ^ 2)
  have hδ_nn : 0 ≤ δ := by positivity
  set M₁ : ℝ := M₀ * (1 + δ)
  have hM₁_ge : M₀ ≤ M₁ := le_mul_of_one_le_right hM₀.le (by linarith)
  have hM₁_pos : 0 < M₁ := hM₀.trans_le hM₁_ge
  have h2M₁_eq : 2 * M₁ = parabolicDeGiorgiTwoTermBound M₀ β₁ β₂ C₁ C₂ κ₁ κ₂
      (ν.real univ) (μ.real univ) q₁ r₁ q₂ r₂ := by
    simp only [parabolicDeGiorgiTwoTermBound_def, M₁, δ, S₀, D, κ, Y₁, Y₂]; ring
  rw [← h2M₁_eq]
  have hS_M₀ : C₁ * y₁ M₀ ^ (1 + κ₁) + C₂ * y₂ M₀ ^ (1 + κ₂) ≤ S₀ :=
    add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy₁_nn M₀) hy₁_Y₁ (by positivity)) hC₁)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy₂_nn M₀) hy₂_Y₂ (by positivity)) hC₂)
  rcases eq_or_lt_of_le hS₀_nn with hS₀_zero | hS₀_pos
  · have hstep := (hcheb₁ M₀ (2 * M₁) le_rfl (by linarith)).trans
      ((mul_le_mul_of_nonneg_left hS_M₀ (by positivity)).trans_eq (by rw [← hS₀_zero, mul_zero]))
    exact ae_le_of_mixedLpNorm_indicator_superlevelSet_nonpos hu hq₁0 hr₁0
      (nonpos_of_mul_nonpos_right hstep (by linarith))
  · have hδ_pos : 0 < δ := by positivity
    have hsum_step0 : (M₁ - M₀) * (y₁ M₁ + y₂ M₁) ≤ (β₁ + β₂) * M₀ * S₀ := by
      have h1 := (hcheb₁ M₀ M₁ le_rfl hM₁_ge).trans
        (mul_le_mul_of_nonneg_left hS_M₀ (by positivity))
      have h2 := (hcheb₂ M₀ M₁ le_rfl hM₁_ge).trans
        (mul_le_mul_of_nonneg_left hS_M₀ (by positivity))
      linarith
    have hZ0_exact : y₁ M₁ + y₂ M₁ ≤ D ^ (-κ⁻¹) * (2 : ℝ) ^ (-1 - (κ ^ 2)⁻¹) := by
      rw [show M₁ - M₀ = M₀ * δ by simp only [M₁]; ring, mul_comm _ (y₁ M₁ + y₂ M₁),
        ← le_div_iff₀ (by positivity)] at hsum_step0
      refine hsum_step0.trans_eq ?_
      rw [div_eq_iff (by positivity : M₀ * δ ≠ 0)]
      have hD_comb : D ^ (-κ⁻¹) * D ^ (1 / κ) = 1 := by
        rw [← Real.rpow_add hD_pos, one_div, neg_add_cancel, Real.rpow_zero]
      have h2_comb : (2 : ℝ) ^ (-1 - (κ ^ 2)⁻¹) * (2 : ℝ) ^ (1 + 1 / κ ^ 2) = 1 := by
        rw [← Real.rpow_add two_pos, show -1 - (κ ^ 2)⁻¹ + (1 + 1 / κ ^ 2) = 0 by ring,
          Real.rpow_zero]
      dsimp only [δ]
      calc (β₁ + β₂) * M₀ * S₀
          = (β₁ + β₂) * M₀ * S₀ * (D ^ (-κ⁻¹) * D ^ (1 / κ)) *
              ((2 : ℝ) ^ (-1 - (κ ^ 2)⁻¹) * (2 : ℝ) ^ (1 + 1 / κ ^ 2)) := by
            rw [hD_comb, h2_comb, mul_one, mul_one]
        _ = _ := by ring
    have hZ0_le_one : y₁ M₁ + y₂ M₁ ≤ 1 := by
      have hD_le1 : D ^ (-κ⁻¹) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hD_ge1 (neg_nonpos.mpr (inv_nonneg.mpr hκ_pos.le))
      have hexp_np : -1 - (κ ^ 2)⁻¹ ≤ 0 := by linarith [show 0 ≤ (κ ^ 2)⁻¹ by positivity]
      exact hZ0_exact.trans ((mul_le_mul hD_le1
        (Real.rpow_le_one_of_one_le_of_nonpos one_le_two hexp_np) (by positivity)
        zero_le_one).trans_eq (one_mul 1))
    set Zf : ℝ → ℝ := fun k ↦ y₁ k + y₂ k
    have hZf_anti : Antitone Zf := fun _ _ hab ↦ add_le_add
      (mixedLpNorm_indicator_superlevelSet_antitone hu hab q₁ r₁)
      (mixedLpNorm_indicator_superlevelSet_antitone hu hab q₂ r₂)
    have hZ2_nonpos : Zf (2 * M₁) ≤ 0 :=
      le_zero_two_mul_of_dyadic_chebyshev (fun k ↦ add_nonneg (hy₁_nn k) (hy₂_nn k)) hZf_anti
        hM₁_pos hD_pos hκ_pos
        (hZ0_exact.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)))
        fun k h hk hkh ↦ by
          have hZk_le1 : Zf k ≤ 1 := (hZf_anti hk).trans hZ0_le_one
          have hpow {y γ : ℝ} (hy0 : 0 ≤ y) (hyZ : y ≤ Zf k) (hγ : κ ≤ γ) :
              y ^ (1 + γ) ≤ Zf k ^ (1 + κ) :=
            (Real.rpow_le_rpow_of_exponent_ge' hy0 (hyZ.trans hZk_le1) (by positivity)
              (add_le_add_right hγ 1)).trans (Real.rpow_le_rpow hy0 hyZ (by positivity))
          have hcomb : C₁ * y₁ k ^ (1 + κ₁) + C₂ * y₂ k ^ (1 + κ₂) ≤ (C₁ + C₂) * Zf k ^ (1 + κ) :=
            (add_le_add
              (mul_le_mul_of_nonneg_left (hpow (hy₁_nn k) (le_add_of_nonneg_right (hy₂_nn k))
                (min_le_left κ₁ κ₂)) hC₁)
              (mul_le_mul_of_nonneg_left (hpow (hy₂_nn k) (le_add_of_nonneg_left (hy₁_nn k))
                (min_le_right κ₁ κ₂)) hC₂)).trans_eq (add_mul _ _ _).symm
          have hs1 := hcheb₁ k h (hM₁_ge.trans hk) hkh
          have hs2 := hcheb₂ k h (hM₁_ge.trans hk) hkh
          have hsum : (h - k) * Zf h ≤ (β₁ + β₂) * k * ((C₁ + C₂) * Zf k ^ (1 + κ)) :=
            (by dsimp only [Zf]; linarith : (h - k) * Zf h ≤
              (β₁ + β₂) * k * (C₁ * y₁ k ^ (1 + κ₁) + C₂ * y₂ k ^ (1 + κ₂))).trans
              (mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by positivity) (hM₁_pos.le.trans hk)))
          have hD4 : (β₁ + β₂) * (C₁ + C₂) ≤ D / 4 := by dsimp only [D]; linarith
          exact hsum.trans ((by ring : (β₁ + β₂) * k * ((C₁ + C₂) * Zf k ^ (1 + κ)) =
            (β₁ + β₂) * (C₁ + C₂) * (k * Zf k ^ (1 + κ))) ▸
            (mul_le_mul_of_nonneg_right hD4
              (mul_nonneg (hM₁_pos.le.trans hk) (Real.rpow_nonneg (add_nonneg (hy₁_nn k)
                (hy₂_nn k)) _))).trans_eq (by ring))
    exact ae_le_of_mixedLpNorm_indicator_superlevelSet_nonpos hu hq₁0 hr₁0
      ((le_add_of_nonneg_right (hy₂_nn _)).trans hZ2_nonpos)

/-- **General two-term parabolic De Giorgi essential-supremum bound** on a finite-measure product
space `μ × ν` (including `M₀ = 0` and `qᵢ = ∞`). -/
theorem ae_le_parabolicDeGiorgiTwoTermBound_prod {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : α × γ → ℝ}
    (hu : AEStronglyMeasurable u (μ.prod ν)) {q₁ r₁ q₂ r₂ : ℝ≥0∞} (hq₁0 : q₁ ≠ 0) (hr₁0 : r₁ ≠ 0)
    {M₀ β₁ β₂ C₁ C₂ κ₁ κ₂ : ℝ} (hM₀ : 0 ≤ M₀) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hemb₁ : ∀ k, M₀ ≤ k → MemMixedLp (posPartAboveFun k u) q₁ r₁ μ ν)
    (hemb₂ : ∀ k, M₀ ≤ k → MemMixedLp (posPartAboveFun k u) q₂ r₂ μ ν)
    (hv₁ : ∀ k, M₀ ≤ k →
      mixedLpNorm (posPartAboveFun k u) q₁ r₁ μ ν ≤
        β₁ * k * (C₁ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁ μ ν) ^
            (1 + κ₁) +
          C₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂ μ ν) ^
            (1 + κ₂)))
    (hv₂ : ∀ k, M₀ ≤ k →
      mixedLpNorm (posPartAboveFun k u) q₂ r₂ μ ν ≤
        β₂ * k * (C₁ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁ μ ν) ^
            (1 + κ₁) +
          C₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂ μ ν) ^
            (1 + κ₂))) :
    ∀ᵐ z ∂μ.prod ν, u z ≤ parabolicDeGiorgiTwoTermBound M₀ β₁ β₂ C₁ C₂ κ₁ κ₂
      (ν.real univ) (μ.real univ) q₁ r₁ q₂ r₂ := by
  have hcheb₁ := fun k h (hk : M₀ ≤ k) (hkh : k ≤ h) ↦
    (mixedLpNorm_indicator_superlevelSet_le hu hkh (hemb₁ k hk)).trans (hv₁ k hk)
  have hcheb₂ := fun k h (hk : M₀ ≤ k) (hkh : k ≤ h) ↦
    (mixedLpNorm_indicator_superlevelSet_le hu hkh (hemb₂ k hk)).trans (hv₂ k hk)
  rcases eq_or_lt_of_le hM₀ with rfl | hM₀_pos
  · rw [parabolicDeGiorgiTwoTermBound_zero_left]
    refine ae_le_zero_of_forall_pos_ae_le_mul (K := 2 * (1 + (β₁ + β₂) *
      (C₁ * ((ν.real univ) ^ (r₁⁻¹).toReal * (μ.real univ) ^ (q₁⁻¹).toReal) ^ (1 + κ₁) +
        C₂ * ((ν.real univ) ^ (r₂⁻¹).toReal * (μ.real univ) ^ (q₂⁻¹).toReal) ^ (1 + κ₂)) *
      (4 * (β₁ + β₂) * (C₁ + C₂) + 1) ^ (1 / min κ₁ κ₂) *
      (2 : ℝ) ^ (1 + 1 / (min κ₁ κ₂) ^ 2))) fun M hM ↦ ?_
    filter_upwards [ae_le_parabolicDeGiorgiTwoTermBound_pos hu hq₁0 hr₁0 hM hβ₁ hβ₂
      hC₁ hC₂ hκ₁ hκ₂ (fun k h hk hkh ↦ hcheb₁ k h (hM.le.trans hk) hkh)
      (fun k h hk hkh ↦ hcheb₂ k h (hM.le.trans hk) hkh)] with z hz
    simpa only [parabolicDeGiorgiTwoTermBound_def, mul_assoc, mul_left_comm (2 : ℝ)] using hz
  · exact ae_le_parabolicDeGiorgiTwoTermBound_pos hu hq₁0 hr₁0 hM₀_pos hβ₁ hβ₂
      hC₁ hC₂ hκ₁ hκ₂ hcheb₁ hcheb₂

/-- Quadratic-to-linear bridge: a squared two-term `V_2` truncation bound
`V_2(u^k)^2 ≤ k^2 * (D₁ * y₁(k)^{2(1 + κ₁)} + D₂ * y₂(k)^{2(1 + κ₂)})` implies the linear bound
with constants `√D₁` and `√D₂`. -/
theorem parabolicV2Norm_le_of_sq_le_twoTerm {α γ E : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [TopologicalSpace E] [ENorm E]
    {u : α × γ → ℝ} {Du : α × γ → E} {μ : Measure α} {ν : Measure γ}
    {k D₁ D₂ y₁ y₂ κ₁ κ₂ : ℝ} (hk : 0 ≤ k) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hsq : parabolicV2Norm u Du μ ν ^ 2 ≤
      k ^ 2 * (D₁ * y₁ ^ (2 * (1 + κ₁)) + D₂ * y₂ ^ (2 * (1 + κ₂)))) :
    parabolicV2Norm u Du μ ν ≤
      k * (Real.sqrt D₁ * y₁ ^ (1 + κ₁) + Real.sqrt D₂ * y₂ ^ (1 + κ₂)) := by
  set a := D₁ * y₁ ^ (2 * (1 + κ₁)); set b := D₂ * y₂ ^ (2 * (1 + κ₂))
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hsqrt_add : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  have hterm {D y : ℝ} (κ : ℝ) (hD : 0 ≤ D) (hy : 0 ≤ y) :
      Real.sqrt (D * y ^ (2 * (1 + κ))) = Real.sqrt D * y ^ (1 + κ) := by
    rw [Real.sqrt_mul hD, mul_comm 2 (1 + κ), Real.rpow_mul hy,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sqrt_sq (Real.rpow_nonneg hy _)]
  calc parabolicV2Norm u Du μ ν
      = Real.sqrt (parabolicV2Norm u Du μ ν ^ 2) :=
        (Real.sqrt_sq (parabolicV2Norm_nonneg u Du μ ν)).symm
    _ ≤ Real.sqrt (k ^ 2 * (a + b)) := Real.sqrt_le_sqrt hsq
    _ = k * Real.sqrt (a + b) := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
    _ ≤ k * (Real.sqrt a + Real.sqrt b) := mul_le_mul_of_nonneg_left hsqrt_add hk
    _ = k * (Real.sqrt D₁ * y₁ ^ (1 + κ₁) + Real.sqrt D₂ * y₂ ^ (1 + κ₂)) := by
      rw [hterm κ₁ hD₁ hy₁, hterm κ₂ hD₂ hy₂]

private lemma cylinder_measureReal_univ {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mu : Measure E} {Omega : Opens E} (hOmega : mu Omega < ∞) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    IsFiniteMeasure (mu.restrict (Omega : Set E)) ∧
      IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo t₀ t₁)) ∧
      ((volume : Measure ℝ).restrict (Ioo t₀ t₁)).real univ = t₁ - t₀ ∧
      (mu.restrict (Omega : Set E)).real univ = mu.real Omega := by
  refine ⟨isFiniteMeasure_restrict.mpr hOmega.ne,
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top), ?_, ?_⟩
  · rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  · rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]

section CylinderDeGiorgi

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- Bundled finite-`V_2` upper-truncation regularity above level `k : ℝ` on `(Ω, μ) × ν`. -/
@[expose] def HasParabolicV2Truncation {β : Type*} [MeasurableSpace β] (u : E × β → ℝ)
    (Du_k : E × β → E) (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (ν : Measure β)
    (k : ℝ) : Prop :=
  HasParabolicW1p0Slices (posPartAboveFun k u) Du_k mu Omega ν ∧
  MemMixedLp (posPartAboveFun k u) 2 ∞ (mu.restrict Omega) ν ∧
  MemLp Du_k 2 ((mu.restrict Omega).prod ν)

theorem hasParabolicV2Truncation_def {β : Type*} [MeasurableSpace β] (u : E × β → ℝ)
    (Du_k : E × β → E) (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (ν : Measure β)
    (k : ℝ) :
    HasParabolicV2Truncation u Du_k mu Omega ν k =
      (HasParabolicW1p0Slices (posPartAboveFun k u) Du_k mu Omega ν ∧
       MemMixedLp (posPartAboveFun k u) 2 ∞ (mu.restrict Omega) ν ∧
       MemLp Du_k 2 ((mu.restrict Omega).prod ν)) := rfl

@[simp, grind =] theorem hasParabolicV2Truncation_iff {β : Type*} [MeasurableSpace β]
    {u : E × β → ℝ} {Du_k : E × β → E} {ν : Measure β} {k : ℝ} :
    HasParabolicV2Truncation u Du_k mu Omega ν k ↔
      HasParabolicW1p0Slices (posPartAboveFun k u) Du_k mu Omega ν ∧
      MemMixedLp (posPartAboveFun k u) 2 ∞ (mu.restrict Omega) ν ∧
      MemLp Du_k 2 ((mu.restrict Omega).prod ν) := Iff.rfl

/-- Trivial `HasParabolicV2Truncation` regularity when `posPartAboveFun k u = 0`. -/
theorem HasParabolicV2Truncation.of_posPartAboveFun_eq_zero {β : Type*} [MeasurableSpace β]
    {u : E × β → ℝ} {ν : Measure β} {k : ℝ} (h0 : posPartAboveFun k u = 0) :
    HasParabolicV2Truncation u 0 mu Omega ν k := by
  rw [hasParabolicV2Truncation_iff, h0]
  exact ⟨HasParabolicW1p0Slices.zero, MemMixedLp.zero, MemLp.zero⟩

/-- Automatic upper-truncation regularity on `(Ω, μ) × ν` for any `(u, Du)` with `W^{1,2}_0(Ω, μ)`
slices and finite `V_2` norm (`0 ≤ k`). -/
theorem HasParabolicV2Truncation.of_hasParabolicW1p0Slices {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {u : E × β → ℝ} {Du : E × β → E}
    (hs : HasParabolicW1p0Slices u Du mu Omega ν) (hu : MemMixedLp u 2 ∞ (mu.restrict Omega) ν)
    (hDu : MemLp Du 2 ((mu.restrict Omega).prod ν)) {k : ℝ} (hk : 0 ≤ k) :
    HasParabolicV2Truncation u ({z | k < u z}.indicator Du) mu Omega ν k := by
  refine ⟨hs.posPartAbove hk, ?_, MemLp.indicator (nullMeasurableSet_superlevelSet hs.1 k) hDu⟩
  refine hu.of_le (aestronglyMeasurable_posPartAboveFun hs.1 k) (Eventually.of_forall fun z ↦ ?_)
  rw [posPartAboveFun_apply, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (by linarith [le_abs_self (u z)]) (abs_nonneg _)

private lemma HasParabolicV2Truncation.memMixedLp_and_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {u : E × β → ℝ} {Du_k : E × β → E} {k : ℝ}
    (h : HasParabolicV2Truncation u Du_k mu Omega ν k)
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) :
    MemMixedLp (posPartAboveFun k u) q r (mu.restrict Omega) ν ∧
      mixedLpNorm (posPartAboveFun k u) q r (mu.restrict Omega) ν ≤
        parabolicSobolevConst mu q hqr.isDirichletGNExponent.1 *
          parabolicV2Norm (posPartAboveFun k u) Du_k (mu.restrict Omega) ν :=
  ⟨memMixedLp_of_hasParabolicW1p0Slices h.1 h.2.1 h.2.2 hqr,
    mixedLpNorm_le_parabolicV2Norm h.1 h.2.1 h.2.2 hqr⟩

/-- **Single-term Ladyzhenskaya--Solonnikov--Ural'ceva parabolic level-set De Giorgi bound** on a
space-time cylinder `Ω × (t₀, t₁)` for any admissible parabolic Sobolev pair `(q, r)` (including
`q = ∞` in dimension `1`), `M₀ ≥ 0`, and `κ > 0`. -/
theorem ae_le_parabolicDeGiorgiBound (hOmega : mu Omega < ∞) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r) {u : E × ℝ → ℝ}
    {Du_k : ℝ → E × ℝ → E}
    (hu : AEStronglyMeasurable u ((mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁))))
    {M₀ C κ : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C) (hκ : 0 < κ)
    (htrunc : ∀ k, M₀ ≤ k →
      HasParabolicV2Truncation u (Du_k k) mu Omega (volume.restrict (Ioo t₀ t₁)) k)
    (hv2 : ∀ k, M₀ ≤ k →
      parabolicV2Norm (posPartAboveFun k u) (Du_k k) (mu.restrict Omega)
          (volume.restrict (Ioo t₀ t₁)) ≤
        C * k * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r
          (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (1 + κ)) :
    ∀ᵐ z ∂(mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁)),
      u z ≤ parabolicDeGiorgiBound M₀ (parabolicSobolevConst mu q hqr.isDirichletGNExponent.1) C κ
        (t₁ - t₀) (mu.real Omega) q r := by
  obtain ⟨hfin_Ω, hfin_T, hν_u, hμ_u⟩ := cylinder_measureReal_univ hOmega ht
  obtain ⟨hq0, hr0, _⟩ := parabolic_pair_props hqr
  have hβ := parabolicSobolevConst_pos (mu := mu) hqr.isDirichletGNExponent.1
  rw [← hν_u, ← hμ_u]
  exact ae_le_parabolicDeGiorgiBound_prod hu hq0 hr0 hM₀ hβ hC hκ
    (fun k hk ↦ ((htrunc k hk).memMixedLp_and_le hqr).1)
    fun k hk ↦ (((htrunc k hk).memMixedLp_and_le hqr).2).trans
      ((mul_le_mul_of_nonneg_left (hv2 k hk) hβ.le).trans_eq (by ring))

/-- Integral-level-measure specialization of the single-term parabolic De Giorgi bound in terms of
`μ(k) = ∫ t in Ioo t₀ t₁, (mu.real {x ∈ Ω | k < u(x, t)})^{r / q}` when `q ≠ ∞` and `r ≠ ∞`. -/
theorem ae_le_parabolicDeGiorgiBound_of_parabolicLevelMeasure (hOmega : mu Omega < ∞)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ E) q r)
    (hq_top : q ≠ ∞) (hr_top : r ≠ ∞) {u : E × ℝ → ℝ} (hu_meas : Measurable u)
    {Du_k : ℝ → E × ℝ → E} {M₀ C κ : ℝ} (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C) (hκ : 0 < κ)
    (htrunc : ∀ k, M₀ ≤ k →
      HasParabolicV2Truncation u (Du_k k) mu Omega (volume.restrict (Ioo t₀ t₁)) k)
    (hv2 : ∀ k, M₀ ≤ k →
      parabolicV2Norm (posPartAboveFun k u) (Du_k k) (mu.restrict Omega)
          (volume.restrict (Ioo t₀ t₁)) ≤
        C * k * (parabolicLevelMeasure u q r (mu.restrict Omega)
          (volume.restrict (Ioo t₀ t₁)) k) ^ ((1 + κ) / r.toReal)) :
    ∀ᵐ z ∂(mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁)),
      u z ≤ parabolicDeGiorgiBound M₀ (parabolicSobolevConst mu q hqr.isDirichletGNExponent.1) C κ
        (t₁ - t₀) (mu.real Omega) q r := by
  obtain ⟨hfin_Ω, hfin_T, _, _⟩ := cylinder_measureReal_univ hOmega ht
  obtain ⟨hq0, hr0, _⟩ := parabolic_pair_props hqr
  refine ae_le_parabolicDeGiorgiBound hOmega ht hqr hu_meas.aestronglyMeasurable
    hM₀ hC hκ htrunc fun k hk ↦ (hv2 k hk).trans_eq ?_
  rw [mixedLpNorm_indicator_superlevelSet_eq_parabolicLevelMeasure_rpow hu_meas k
    hq0 hq_top hr0 hr_top, ← Real.rpow_mul (parabolicLevelMeasure_nonneg _ _ _ _ _ _),
    one_div_mul_eq_div]

/-- **Two-term parabolic level-set De Giorgi theorem** on `Ω × (t₀, t₁)` across all dimensions
`n ≥ 1` and all admissible parabolic pairs `(q₁, r₁)`, `(q₂, r₂)` (including `qᵢ = ∞` at `n = 1`)
and `M₀ ≥ 0`. -/
theorem ae_le_parabolicDeGiorgiTwoTermBound (hOmega : mu Omega < ∞) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {q₁ r₁ q₂ r₂ : ℝ≥0∞} (hqr₁ : IsParabolicSobolevPair (finrank ℝ E) q₁ r₁)
    (hqr₂ : IsParabolicSobolevPair (finrank ℝ E) q₂ r₂) {u : E × ℝ → ℝ} {Du_k : ℝ → E × ℝ → E}
    (hu : AEStronglyMeasurable u ((mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁))))
    {M₀ C₁ C₂ κ₁ κ₂ : ℝ} (hM₀ : 0 ≤ M₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (htrunc : ∀ k, M₀ ≤ k →
      HasParabolicV2Truncation u (Du_k k) mu Omega (volume.restrict (Ioo t₀ t₁)) k)
    (hv2 : ∀ k, M₀ ≤ k →
      parabolicV2Norm (posPartAboveFun k u) (Du_k k) (mu.restrict Omega)
          (volume.restrict (Ioo t₀ t₁)) ≤
        k * (C₁ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁
              (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (1 + κ₁) +
            C₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂
              (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (1 + κ₂))) :
    ∀ᵐ z ∂(mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁)),
      u z ≤ parabolicDeGiorgiTwoTermBound M₀
        (parabolicSobolevConst mu q₁ hqr₁.isDirichletGNExponent.1)
        (parabolicSobolevConst mu q₂ hqr₂.isDirichletGNExponent.1)
        C₁ C₂ κ₁ κ₂ (t₁ - t₀) (mu.real Omega) q₁ r₁ q₂ r₂ := by
  obtain ⟨hfin_Ω, hfin_T, hν_u, hμ_u⟩ := cylinder_measureReal_univ hOmega ht
  obtain ⟨hq₁0, hr₁0, _⟩ := parabolic_pair_props hqr₁
  have hβ₁ := parabolicSobolevConst_pos (mu := mu) hqr₁.isDirichletGNExponent.1
  have hβ₂ := parabolicSobolevConst_pos (mu := mu) hqr₂.isDirichletGNExponent.1
  rw [← hν_u, ← hμ_u]
  exact ae_le_parabolicDeGiorgiTwoTermBound_prod hu hq₁0 hr₁0 hM₀ hβ₁ hβ₂ hC₁ hC₂ hκ₁ hκ₂
    (fun k hk ↦ ((htrunc k hk).memMixedLp_and_le hqr₁).1)
    (fun k hk ↦ ((htrunc k hk).memMixedLp_and_le hqr₂).1)
    (fun k hk ↦ (((htrunc k hk).memMixedLp_and_le hqr₁).2).trans
      ((mul_le_mul_of_nonneg_left (hv2 k hk) hβ₁.le).trans_eq (by ring)))
    (fun k hk ↦ (((htrunc k hk).memMixedLp_and_le hqr₂).2).trans
      ((mul_le_mul_of_nonneg_left (hv2 k hk) hβ₂.le).trans_eq (by ring)))

/-- Squared two-term parabolic level-set De Giorgi bound on `Ω × (t₀, t₁)`. -/
theorem ae_le_parabolicDeGiorgiTwoTermBound_of_sq (hOmega : mu Omega < ∞) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {q₁ r₁ q₂ r₂ : ℝ≥0∞} (hqr₁ : IsParabolicSobolevPair (finrank ℝ E) q₁ r₁)
    (hqr₂ : IsParabolicSobolevPair (finrank ℝ E) q₂ r₂) {u : E × ℝ → ℝ} {Du_k : ℝ → E × ℝ → E}
    (hu : AEStronglyMeasurable u ((mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁))))
    {M₀ D₁ D₂ κ₁ κ₂ : ℝ} (hM₀ : 0 ≤ M₀) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (htrunc : ∀ k, M₀ ≤ k →
      HasParabolicV2Truncation u (Du_k k) mu Omega (volume.restrict (Ioo t₀ t₁)) k)
    (hv2_sq : ∀ k, M₀ ≤ k →
      parabolicV2Norm (posPartAboveFun k u) (Du_k k) (mu.restrict Omega)
          (volume.restrict (Ioo t₀ t₁)) ^ 2 ≤
        k ^ 2 * (D₁ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁
              (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (2 * (1 + κ₁)) +
            D₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂
              (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (2 * (1 + κ₂)))) :
    ∀ᵐ z ∂(mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁)),
      u z ≤ parabolicDeGiorgiTwoTermBound M₀
        (parabolicSobolevConst mu q₁ hqr₁.isDirichletGNExponent.1)
        (parabolicSobolevConst mu q₂ hqr₂.isDirichletGNExponent.1)
        (Real.sqrt D₁) (Real.sqrt D₂) κ₁ κ₂ (t₁ - t₀) (mu.real Omega) q₁ r₁ q₂ r₂ :=
  ae_le_parabolicDeGiorgiTwoTermBound hOmega ht hqr₁ hqr₂ hu
    hM₀ (Real.sqrt_nonneg D₁) (Real.sqrt_nonneg D₂) hκ₁ hκ₂ htrunc fun k hk ↦
    parabolicV2Norm_le_of_sq_le_twoTerm (hM₀.trans hk) hD₁ hD₂
      (mixedLpNorm_nonneg _ _ _ _ _) (mixedLpNorm_nonneg _ _ _ _ _) (hv2_sq k hk)

/-- When the first coefficient vanishes (`C₁ = 0`), the two-term truncation hypothesis reduces
directly to the single-term parabolic De Giorgi bound for `(q₂, r₂, κ₂, C₂)`, completely
independent of `(q₁, r₁, κ₁)`. -/
theorem ae_le_parabolicDeGiorgiBound_of_twoTerm_zero_left (hOmega : mu Omega < ∞)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (q₁ r₁ : ℝ≥0∞) {q₂ r₂ : ℝ≥0∞}
    (hqr₂ : IsParabolicSobolevPair (finrank ℝ E) q₂ r₂) {u : E × ℝ → ℝ} {Du_k : ℝ → E × ℝ → E}
    (hu : AEStronglyMeasurable u ((mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁))))
    {M₀ C₂ : ℝ} (κ₁ : ℝ) {κ₂ : ℝ} (hM₀ : 0 ≤ M₀) (hC₂ : 0 ≤ C₂) (hκ₂ : 0 < κ₂)
    (htrunc : ∀ k, M₀ ≤ k →
      HasParabolicV2Truncation u (Du_k k) mu Omega (volume.restrict (Ioo t₀ t₁)) k)
    (hv2 : ∀ k, M₀ ≤ k →
      parabolicV2Norm (posPartAboveFun k u) (Du_k k) (mu.restrict Omega)
          (volume.restrict (Ioo t₀ t₁)) ≤
        k * ((0 : ℝ) * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₁ r₁
              (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (1 + κ₁) +
            C₂ * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q₂ r₂
              (mu.restrict Omega) (volume.restrict (Ioo t₀ t₁))) ^ (1 + κ₂))) :
    ∀ᵐ z ∂(mu.restrict Omega).prod (volume.restrict (Ioo t₀ t₁)),
      u z ≤ parabolicDeGiorgiBound M₀ (parabolicSobolevConst mu q₂ hqr₂.isDirichletGNExponent.1)
        C₂ κ₂ (t₁ - t₀) (mu.real Omega) q₂ r₂ :=
  ae_le_parabolicDeGiorgiBound hOmega ht hqr₂ hu hM₀ hC₂ hκ₂ htrunc
    fun k hk ↦ (hv2 k hk).trans_eq (by ring)

end CylinderDeGiorgi

end ParabolicDeGiorgi

/-! ### Non-vacuity and upper-truncation sharpness witnesses -/

section Witnesses

/-- Active positive witness on `EuclideanSpace ℝ (Fin n)`: for every admissible parabolic pair
`(q, r)` (which forces `1 ≤ n`), on `B_1(0) × (0, 1)` there exists a smooth space-time pair
`(u, Du)` with `W^{1,2}_0(B_1(0))` slices, strictly positive `mixedLpNorm u q r` and
`parabolicV2Norm u Du`, and active parabolic Sobolev and De Giorgi bounds. -/
theorem exists_euclideanSpace_parabolic_embedding_and_deGiorgi_pos {n : ℕ}
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ (EuclideanSpace ℝ (Fin n))) q r) :
    let E := EuclideanSpace ℝ (Fin n)
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let μ_Ω := (volume : Measure E).restrict Omega
    let ν_T := (volume : Measure ℝ).restrict (Ioo 0 1)
    ∃ (u : E × ℝ → ℝ) (Du : E × ℝ → E),
      HasParabolicW1p0Slices u Du volume Omega ν_T ∧
      MemMixedLp u 2 ∞ μ_Ω ν_T ∧ MemLp Du 2 (μ_Ω.prod ν_T) ∧
      0 < mixedLpNorm u q r μ_Ω ν_T ∧ 0 < parabolicV2Norm u Du μ_Ω ν_T ∧
      (∀ᵐ z ∂μ_Ω.prod ν_T, u z ≤ parabolicDeGiorgiBound 1
        (parabolicSobolevConst (volume : Measure E) q hqr.isDirichletGNExponent.1)
        0 1 1 ((volume : Measure E).real Omega) q r) := by
  intro E Omega μ_Ω ν_T
  obtain ⟨hfin_Ω, hfin_T, _, _⟩ := cylinder_measureReal_univ (mu := (volume : Measure E))
    (Omega := Omega) Metric.isBounded_ball.measure_lt_top zero_le_one
  obtain ⟨hq0, hr0, _⟩ := parabolic_pair_props hqr
  obtain ⟨g, hgs, hgc, hg, hgrange, hg0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Omega.isOpen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let u₀ : W1p (volume : Measure E) Omega 2 := W1p.ofTestFunctionₗ volume Omega 2 phi
  let u : E × ℝ → ℝ := fun z ↦ g z.1 * 1
  let Du : E × ℝ → E := fun z ↦ (1 : ℝ) • _root_.gradient g z.1
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : Continuous (_root_.gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hg.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hu_m : AEStronglyMeasurable u (μ_Ω.prod ν_T) :=
    ((hg_cont.comp continuous_fst).mul continuous_const).aestronglyMeasurable
  have hDu_cont : Continuous Du := (continuous_const (y := (1 : ℝ))).smul (hdg_cont.comp
    continuous_fst)
  have hDu_m : AEStronglyMeasurable Du (μ_Ω.prod ν_T) := hDu_cont.aestronglyMeasurable
  have hslices : HasParabolicW1p0Slices u Du volume Omega ν_T := by
    refine ⟨hu_m, hDu_m, fun _ ↦ u₀, Eventually.of_forall fun _ ↦
      ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule phi, ?_, ?_⟩⟩
    · filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 phi] with x hx
      dsimp only [u, u₀]; rw [mul_one, W1p.value_ofTestFunctionₗ]; exact hx.symm
    · filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 phi]
        with x hx
      dsimp only [Du, u₀]; rw [one_smul, W1p.gradient_ofTestFunctionₗ]; exact hx.symm
  have hg_mem2 : MemLp g 2 μ_Ω :=
    (hg_cont.memLp_of_hasCompactSupport hgc).mono_measure Measure.restrict_le_self
  have hdg_mem2 : MemLp (_root_.gradient g) 2 μ_Ω :=
    (hdg_cont.memLp_of_hasCompactSupport
      (hgc.fderiv (𝕜 := ℝ) |>.comp_left (map_zero _))).mono_measure Measure.restrict_le_self
  have hu_mem : MemMixedLp u 2 ∞ μ_Ω ν_T := ⟨hu_m, by
    rw [eMixedLpNorm_prod_mul aestronglyMeasurable_const 2 ∞]
    exact ENNReal.mul_lt_top hg_mem2.eLpNorm_lt_top (memLp_const (1 : ℝ)).eLpNorm_lt_top⟩
  have hDu_mem : MemLp Du 2 (μ_Ω.prod ν_T) := (memMixedLp_same_iff (by norm_num)).mp ⟨hDu_m, by
    rw [show Du = fun z : E × ℝ ↦ (1 : ℝ) • _root_.gradient g z.1 from rfl,
      eMixedLpNorm_prod_smul aestronglyMeasurable_const 2 2]
    exact ENNReal.mul_lt_top hdg_mem2.eLpNorm_lt_top (memLp_const (1 : ℝ)).eLpNorm_lt_top⟩
  have hq_mem := memMixedLp_of_hasParabolicW1p0Slices hslices hu_mem hDu_mem hqr
  have hg_pos_q : 0 < eLpNorm g q μ_Ω := by
    rw [pos_iff_ne_zero]; intro h0
    have := Measure.eqOn_open_of_ae_eq ((eLpNorm_eq_zero_iff hq0).mp h0) Omega.isOpen
      hg_cont.continuousOn continuousOn_const (Metric.mem_ball_self zero_lt_one)
    simp [hg0] at this
  have h1_pos_r : 0 < eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) r ν_T := by
    have hν0 : ν_T ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun m : Measure ℝ ↦ m univ) h0
      simp [ν_T, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo] at h
    rw [eLpNorm_const (1 : ℝ) hr0 hν0, eNorm_one, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; simp
  have hu_pos_qr : 0 < mixedLpNorm u q r μ_Ω ν_T := by
    rw [mixedLpNorm_def]; refine ENNReal.toReal_pos ?_ hq_mem.eMixedLpNorm_ne_top
    rw [eMixedLpNorm_prod_mul aestronglyMeasurable_const q r]
    exact (ENNReal.mul_pos hg_pos_q.ne' h1_pos_r.ne').ne'
  have hv2_pos : 0 < parabolicV2Norm u Du μ_Ω ν_T :=
    pos_of_mul_pos_right (hu_pos_qr.trans_le
      (mixedLpNorm_le_parabolicV2Norm hslices hu_mem hDu_mem hqr))
      (parabolicSobolevConst_pos hqr.isDirichletGNExponent.1).le
  have htrunc0 : ∀ k : ℝ, 1 ≤ k → posPartAboveFun k u = 0 := fun k hk ↦ by
    ext z; have := (hgrange ⟨z.1, rfl⟩).2
    simp only [posPartAboveFun_apply, u, mul_one, Pi.zero_apply, max_eq_right_iff]; linarith
  have hdeg := ae_le_parabolicDeGiorgiBound Metric.isBounded_ball.measure_lt_top
    (t₀ := 0) (t₁ := 1) zero_le_one hqr hu_m zero_le_one le_rfl zero_lt_one (Du_k := fun _ ↦ 0)
    (fun k hk ↦ HasParabolicV2Truncation.of_posPartAboveFun_eq_zero (htrunc0 k hk))
    (fun k hk ↦ by rw [htrunc0 k hk, parabolicV2Norm_zero]; simp)
  exact ⟨u, Du, hslices, hu_mem, hDu_mem, hu_pos_qr, hv2_pos, by simpa only [sub_zero] using hdeg⟩

/-- **One-sided upper-truncation sharpness counterexample**: on `EuclideanSpace ℝ (Fin n)` and
`B_1(0) × (0, 1)`, for every admissible parabolic pair `(q, r)` (which forces `1 ≤ n`), a smooth
nonpositive bump `u ≤ 0` satisfies all upper-truncation hypotheses of
`ae_le_parabolicDeGiorgiBound` above `M₀ = 1` with `C = 0` (so `u ≤ 2` almost everywhere), yet
violates the two-sided `L^∞` bound `eLpNorm u ∞ ≤ 2`. -/
theorem exists_not_eLpNorm_top_le_parabolicDeGiorgiBound_of_upper_truncation {n : ℕ}
    {q r : ℝ≥0∞} (hqr : IsParabolicSobolevPair (finrank ℝ (EuclideanSpace ℝ (Fin n))) q r) :
    let E := EuclideanSpace ℝ (Fin n)
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let μ_Ω := (volume : Measure E).restrict Omega
    let ν_T := (volume : Measure ℝ).restrict (Ioo 0 1)
    let β_c := parabolicSobolevConst (volume : Measure E) q hqr.isDirichletGNExponent.1
    ∃ (u : E × ℝ → ℝ) (Du_k : ℝ → E × ℝ → E),
      AEStronglyMeasurable u (μ_Ω.prod ν_T) ∧
      (∀ k, 1 ≤ k → HasParabolicV2Truncation u (Du_k k) volume Omega ν_T k) ∧
      (∀ k, 1 ≤ k → parabolicV2Norm (posPartAboveFun k u) (Du_k k) μ_Ω ν_T ≤
        0 * k * (mixedLpNorm ((superlevelSet k u).indicator fun _ ↦ (1 : ℝ)) q r μ_Ω ν_T) ^
          (1 + (1 : ℝ))) ∧
      (∀ᵐ z ∂μ_Ω.prod ν_T,
        u z ≤ parabolicDeGiorgiBound 1 β_c 0 1 1 ((volume : Measure E).real Omega) q r) ∧
      ¬ eLpNorm u ∞ (μ_Ω.prod ν_T) ≤
        ENNReal.ofReal
          (parabolicDeGiorgiBound 1 β_c 0 1 1 ((volume : Measure E).real Omega) q r) := by
  intro E Omega μ_Ω ν_T β_c
  obtain ⟨g, _, _, hg, hgrange, hg0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Omega.isOpen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  let u : E × ℝ → ℝ := fun z ↦ -4 * g z.1
  have hg_cont : Continuous g := hg.continuous
  have hu_m : AEStronglyMeasurable u (μ_Ω.prod ν_T) :=
    (continuous_const.mul (hg_cont.comp continuous_fst)).aestronglyMeasurable
  have htrunc0 : ∀ k : ℝ, 1 ≤ k → posPartAboveFun k u = 0 := fun k hk ↦ by
    ext z; have := (hgrange ⟨z.1, rfl⟩).1
    simp only [posPartAboveFun_apply, u, Pi.zero_apply, max_eq_right_iff]; linarith
  have hbnd_eq : parabolicDeGiorgiBound 1 β_c 0 1 1 ((volume : Measure E).real Omega) q r = 2 := by
    rw [parabolicDeGiorgiBound_def, mul_zero, Real.zero_rpow (by positivity)]; ring
  have hae_le : ∀ᵐ z ∂μ_Ω.prod ν_T, u z ≤ 2 := Eventually.of_forall fun z ↦ by
    have := (hgrange ⟨z.1, rfl⟩).1; dsimp [u]; linarith
  refine ⟨u, fun _ ↦ 0, hu_m,
    fun k hk ↦ HasParabolicV2Truncation.of_posPartAboveFun_eq_zero (htrunc0 k hk),
    fun k hk ↦ by rw [htrunc0 k hk, parabolicV2Norm_zero]; simp, hbnd_eq.symm ▸ hae_le, ?_⟩
  rw [hbnd_eq, eLpNorm_exponent_top hu_m]; intro hle
  have hae_norm : ∀ᵐ z ∂μ_Ω.prod ν_T, ‖u z‖ₑ ≤ ENNReal.ofReal 2 :=
    ae_le_eLpNormEssSup.mono fun _ hz ↦ hz.trans hle
  let U : Set E := Omega ∩ {x : E | 3 / 4 < g x}
  have hU_open : IsOpen U := Omega.isOpen.inter (isOpen_lt continuous_const hg_cont)
  have h0U : (0 : E) ∈ U :=
    ⟨Metric.mem_ball_self zero_lt_one, by simp only [mem_ofPred_eq, hg0]; norm_num⟩
  have hμU_pos : 0 < μ_Ω U := by
    rw [Measure.restrict_apply hU_open.measurableSet,
      inter_eq_self_of_subset_left inter_subset_left]
    exact hU_open.measure_pos volume ⟨0, h0U⟩
  have hν_pos : 0 < ν_T (Ioo 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]; simp
  have hprod_pos : 0 < (μ_Ω.prod ν_T) (U ×ˢ Ioo 0 1) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos hμU_pos.ne' hν_pos.ne'
  have hsub : U ×ˢ Ioo (0 : ℝ) 1 ⊆ {z : E × ℝ | ¬ ‖u z‖ₑ ≤ ENNReal.ofReal 2} := by
    rintro ⟨x, t⟩ ⟨⟨_, hxg⟩, _⟩ hle_z
    have hxg' : (3 / 4 : ℝ) < g x := hxg
    have hgt : (2 : ℝ) < ‖u (x, t)‖ := by
      change (2 : ℝ) < ‖-4 * g x‖
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    exact not_le_of_gt (ofReal_norm (u (x, t)) ▸
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr hgt) hle_z
  exact hprod_pos.ne' (measure_mono_null hsub hae_norm)

end Witnesses

end TauCeti
