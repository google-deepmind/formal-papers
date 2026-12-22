/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.BallPartition
public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceMihlin

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Local Interior Parametrix Chart and Shared Localization Bounds on the Unit Ball

This module provides shared scale-weighted localization bounds for higher-order elliptic operators
together with the interior local chart theorem on the unit ball:

1. `weighted_sum_complexWkpCompL_le`: scale-weighted Sobolev chain-rule estimate
   `∑ μ^{2m - |β|} ‖D^β (v ∘ Φ)‖ ≤ C ∑ μ^{2m - |γ|} ‖D^γ v‖` for `μ ≥ 1`.
2. `norm_shifted_ellipticOpLpL_eq_of_support_subset`: equality of weak-derivative and shifted
   elliptic operator `L^p` norms under extension by zero across a support-contained open set where
   two coefficient families agree.
3. `norm_shifted_ellipticOpLpL_cutoff_le`: scale-weighted commutator bound for
   `(L_a + μ^{2m}) (η u)`.
4. `exists_interiorChart_parametrix_and_apriori`: around every interior point
   `x₀ ∈ Metric.ball 0 1`, produces an open neighborhood `W ⊆ Metric.ball 0 1` on which any smooth
   cutoff pair `(η, χ)` yields a local right parametrix with `O(μ⁻¹)` remainder and a chart-wise
   `μ`-weighted a priori Sobolev estimate.

All results are proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### 1. Shared Localization and Scale-Weighted Sobolev Bounds -/

section SharedLocalization

private lemma norm_weakMultiDeriv_restrictL_le {N k : ℕ} {U V : Opens (Euc N)} (hUV : U ≤ V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp volume V p k) :
    ‖weakMultiDeriv α hα (ComplexWkp.restrictL hUV k u)‖ ≤ ‖weakMultiDeriv α hα u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (weakMultiDeriv_restrictL hUV α hα u)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (hUV : (U : Set (Euc N)) ⊆ V) le_rfl)

private lemma norm_eq_of_ae_indicator {N : ℕ} {U V : Opens (Euc N)} (hUV : U ≤ V) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : Lp ℂ p (volume.restrict (U : Set (Euc N)))}
    {g : Lp ℂ p (volume.restrict (V : Set (Euc N)))}
    (hae : (g : Euc N → ℂ) =ᵐ[volume.restrict (V : Set (Euc N))]
      (U : Set (Euc N)).indicator (f : Euc N → ℂ)) :
    ‖g‖ = ‖f‖ := by
  have heq : g = extendByZeroLpₗᵢ ℂ volume U.isOpen.measurableSet.nullMeasurableSet
      (hUV : (U : Set (Euc N)) ⊆ V) f :=
    Lp.ext (hae.trans (coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := volume)
      U.isOpen.measurableSet.nullMeasurableSet (hUV : (U : Set (Euc N)) ⊆ V) f).symm)
  rw [heq, LinearIsometry.norm_map]

private lemma isStronglyEllipticConst_of_on {N m : ℕ} {S : Set (Euc N)}
    {a : MultiIndex N → Euc N → ℂ} (hell : IsStronglyEllipticOn S m a) {x : Euc N} (hx : x ∈ S) :
    IsStronglyEllipticConst m (fun α ↦ a α x) := by
  rw [isStronglyEllipticOn_def] at hell
  rw [isStronglyEllipticConst_iff]
  obtain ⟨lam, hlam, hb⟩ := hell
  refine ⟨lam, hlam, fun ξ ↦ ?_⟩
  have hsym : constPrincipalSymbol m (fun α ↦ a α x) ξ = principalSymbol m a x ξ := by
    rw [constPrincipalSymbol_def, principalSymbol_def]
  rw [hsym]
  exact hb x hx ξ

private lemma exists_ae_norm_le_of_memLp_top {N : ℕ} {μ : Measure (Euc N)} {f : Euc N → ℂ}
    (hf : MemLp f ⊤ μ) : ∃ M : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  have hne : eLpNormEssSup f μ ≠ ⊤ := by
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt
    · exact hlt.ne
    · exact hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  exact ENNReal.toReal_mono hne hx

/-- Piecewise extension of an `L^∞` function on an open set `S` by a constant `c` outside `S`
remains in `L^∞(Ω)` for every open set `Ω`. -/
theorem memLp_top_piecewise_const {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S : Set (EuclideanSpace ℝ (Fin N))} [DecidablePred (· ∈ S)] (hS : IsOpen S)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : MemLp f ⊤ (volume.restrict S)) (c : ℂ) :
    MemLp (fun x ↦ if x ∈ S then f x else c) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ if x ∈ S then f x else c)
      (volume.restrict (Ω : Set (Euc N))) := by
    have h1 : AEStronglyMeasurable (S.indicator f) (volume.restrict (Ω : Set (Euc N))) :=
      ((aestronglyMeasurable_indicator_iff hS.measurableSet).2
        hf.aestronglyMeasurable).mono_measure Measure.restrict_le_self
    have h2 : AEStronglyMeasurable (Sᶜ.indicator (fun _ : Euc N ↦ c))
        (volume.restrict (Ω : Set (Euc N))) :=
      aestronglyMeasurable_const.indicator hS.measurableSet.compl
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx])
  obtain ⟨M, hM⟩ := exists_ae_norm_le_of_memLp_top hf
  refine memLp_top_of_bound hmeas (max M ‖c‖) ?_
  have hS_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (Euc N)), x ∈ S → ‖f x‖ ≤ M :=
    ae_restrict_of_ae ((ae_restrict_iff' hS.measurableSet).1 hM)
  filter_upwards [hS_ae] with x hx
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte]
    exact (hx hxS).trans (le_max_left _ _)
  · simp only [hxS, ↓reduceIte]
    exact le_max_right _ _

private lemma opNorm_mul_holderL_le' {N : ℕ} {μ : Measure (Euc N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp ℂ ⊤ μ) : ‖(ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ p p a‖ ≤ ‖a‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun g ↦ ?_
  calc _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a‖ * ‖g‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ a g
    _ ≤ 1 * ‖a‖ * ‖g‖ := by gcongr
    _ = ‖a‖ * ‖g‖ := by rw [one_mul]

private lemma coeFn_sum_lp' {N : ℕ} {ι : Type} {μ : Measure (Euc N)} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, F i : Lp ℂ p μ) : Euc N → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (F i : Euc N → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ p μ
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ t, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Scale-weighted higher-order Sobolev chain-rule bound under a change of variables `Φ : U → V`
for all `μ ≥ 1`. -/
theorem weighted_sum_complexWkpCompL_le {N m : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ}, 1 ≤ μ → ∀ v : ComplexWkp volume V p (2 * m),
      ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree β.val) *
          ‖weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (complexWkpCompL hp hΦ v)‖ ≤
      C * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) v‖ := by
  let s := multiIndicesLe N (2 * m)
  let νU := volume.restrict (U : Set (Euc N))
  let Mcoeff : ℝ := ∑ β ∈ s.attach, ∑ γ ∈ (multiIndicesLe N (MultiIndex.degree β.val)).attach,
    ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖
  refine ⟨Mcoeff * ‖compLpComplex (p := p) hΦ‖, by positivity, fun {μ} hμ1 v ↦ ?_⟩
  let W : ℝ := ∑ γ ∈ s.attach,
    μ ^ (2 * m - MultiIndex.degree γ.val) * ‖weakMultiDeriv γ.val
        (mem_multiIndicesLe.1 γ.property) v‖
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hterm : ∀ β : {β // β ∈ s},
      μ ^ (2 * m - MultiIndex.degree β.val) *
        ‖weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (complexWkpCompL hp hΦ v)‖ ≤
      (∑ γ ∈ (multiIndicesLe N (MultiIndex.degree β.val)).attach,
        ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖) *
        ‖compLpComplex (p := p) hΦ‖ * W := fun β ↦ by
    let sβ := multiIndicesLe N (MultiIndex.degree β.val)
    let Tγ : {γ // γ ∈ sβ} → Lp ℂ p νU := fun γ ↦
      ((ContinuousLinearMap.mul ℂ ℂ).holderL νU ⊤ p p
        ((memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _))
        (compLpComplex (p := p) hΦ (weakMultiDeriv γ.val
          ((mem_multiIndicesLe.1 γ.property).trans (mem_multiIndicesLe.1 β.property)) v))
    have heq : weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (complexWkpCompL hp hΦ v) =
        ∑ γ ∈ sβ.attach, Tγ γ := by
      refine Lp.ext ?_
      have ht : ∀ᵐ x ∂νU, ∀ γ : {γ // γ ∈ sβ},
          (Tγ γ : Euc N → ℂ) x =
            ((chainRuleCoeff Φ β.val γ.val x : ℝ) : ℂ) *
              weakMultiDeriv γ.val ((mem_multiIndicesLe.1 γ.property).trans
                  (mem_multiIndicesLe.1 β.property))
                v (Φ x) :=
        ae_all_iff.2 fun γ ↦ by
          filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p)
              ((memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _)
              (compLpComplex (p := p) hΦ (weakMultiDeriv γ.val _ v)),
            (memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).coeFn_toLp,
            compLpComplex_ae (p := p) hΦ (weakMultiDeriv γ.val _ v)] with x h1 h2 h3
          simpa [Tγ, h2, h3] using h1
      filter_upwards [weakMultiDeriv_complexWkpCompL_ae hp hΦ v β.val
          (mem_multiIndicesLe.1 β.property),
        coeFn_sum_lp' sβ.attach Tγ, ht] with x h1 h2 h3
      rw [h1, h2]
      exact Finset.sum_congr rfl fun γ _ ↦ (h3 γ).symm
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    have hγ_le_β : MultiIndex.degree γ.val ≤ MultiIndex.degree β.val :=
        mem_multiIndicesLe.1 γ.property
    have hγ_le : MultiIndex.degree γ.val ≤ 2 * m := hγ_le_β.trans (mem_multiIndicesLe.1 β.property)
    have hpow : μ ^ (2 * m - MultiIndex.degree β.val) ≤ μ ^ (2 * m - MultiIndex.degree γ.val) :=
      pow_le_pow_right₀ hμ1 (by omega)
    have hsingle : μ ^ (2 * m - MultiIndex.degree γ.val) * ‖weakMultiDeriv γ.val hγ_le v‖ ≤ W :=
      Finset.single_le_sum (f := fun δ : {δ // δ ∈ s} ↦
        μ ^ (2 * m - MultiIndex.degree δ.val) * ‖weakMultiDeriv δ.val
            (mem_multiIndicesLe.1 δ.property) v‖)
        (fun _ _ ↦ by positivity) (Finset.mem_attach _ ⟨γ.val, mem_multiIndicesLe.2 hγ_le⟩)
    have hTγ : ‖Tγ γ‖ ≤
        ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖ *
          (‖compLpComplex (p := p) hΦ‖ * ‖weakMultiDeriv γ.val hγ_le v‖) := by
      let cLp := (memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _
      have h1 := ContinuousLinearMap.le_opNorm
        ((ContinuousLinearMap.mul ℂ ℂ).holderL νU ⊤ p p cLp)
        (compLpComplex (p := p) hΦ (weakMultiDeriv γ.val hγ_le v))
      have h2 := opNorm_mul_holderL_le' (p := p) cLp
      have h3 := ContinuousLinearMap.le_opNorm (compLpComplex (p := p) hΦ)
        (weakMultiDeriv γ.val hγ_le v)
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
    calc μ ^ (2 * m - MultiIndex.degree β.val) * ‖Tγ γ‖
        ≤ μ ^ (2 * m - MultiIndex.degree β.val) *
            (‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖ *
              (‖compLpComplex (p := p) hΦ‖ * ‖weakMultiDeriv γ.val hγ_le v‖)) :=
          mul_le_mul_of_nonneg_left hTγ (by positivity)
      _ = ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖ *
            ‖compLpComplex (p := p) hΦ‖ *
            (μ ^ (2 * m - MultiIndex.degree β.val) * ‖weakMultiDeriv γ.val hγ_le v‖) := by ring
      _ ≤ ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖ *
            ‖compLpComplex (p := p) hΦ‖ *
            (μ ^ (2 * m - MultiIndex.degree γ.val) * ‖weakMultiDeriv γ.val hγ_le v‖) := by gcongr
      _ ≤ ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖ *
            ‖compLpComplex (p := p) hΦ‖ * W := by gcongr
  calc ∑ β ∈ s.attach, μ ^ (2 * m - MultiIndex.degree β.val) *
          ‖weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (complexWkpCompL hp hΦ v)‖
      ≤ ∑ β ∈ s.attach, (∑ γ ∈ (multiIndicesLe N (MultiIndex.degree β.val)).attach,
          ‖(memLp_top_chainRuleCoeff hΦ β.val γ.val (mem_multiIndicesLe.1 β.property)).toLp _‖) *
          ‖compLpComplex (p := p) hΦ‖ * W := Finset.sum_le_sum fun β _ ↦ hterm β
    _ = Mcoeff * ‖compLpComplex (p := p) hΦ‖ * W := by
        dsimp only [Mcoeff]
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = Mcoeff * ‖compLpComplex (p := p) hΦ‖ *
          ∑ γ ∈ s.attach, μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) v‖ := by ring

/-- When `v` on `V` is the extension by zero of `u` on `U ⊆ V`, `u` vanishes a.e. outside a closed
set `K` whose intersections with `U` and `V` lie inside an open set `W`, and two elliptic
coefficient families `a, b` agree on `W`, all weak derivatives and shifted operators have equal
`L^p` norms on `U` and `V`. -/
theorem norm_shifted_ellipticOpLpL_eq_of_support_subset {N m : ℕ}
    {W U V : Opens (EuclideanSpace ℝ (Fin N))}
    (hWU : W ≤ U) (hWV : W ≤ V) (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hb : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m →
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin N))), a α x = b α x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsClosed K)
    (hKU : (U : Set (EuclideanSpace ℝ (Fin N))) ∩ K ⊆ W)
    (hKV : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ K ⊆ W) (μ : ℝ)
    {u : ComplexWkp volume U p (2 * m)} {v : ComplexWkp volume V p (2 * m)}
    (huK : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))),
      x ∉ K → ComplexWkp.toLp u x = 0)
    (hvu : (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
      (U : Set (EuclideanSpace ℝ (Fin N))).indicator (ComplexWkp.toLp u)) :
    (∀ α (hα : MultiIndex.degree α ≤ 2 * m),
      ‖weakMultiDeriv α hα u‖ = ‖weakMultiDeriv α hα v‖) ∧
    ‖ellipticOpLpL V p m b hb v + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp v‖ =
      ‖ellipticOpLpL U p m a ha u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u‖ := by
  let uW : ComplexWkp volume W p (2 * m) := ComplexWkp.restrictL hWU (2 * m) u
  have huW_K : ∀ᵐ x ∂volume.restrict (W : Set (Euc N)), x ∉ K → ComplexWkp.toLp uW x = 0 := by
    filter_upwards [ComplexWkp.toLp_restrictL_ae hWU (2 * m) u,
      ae_restrict_of_ae_restrict_of_subset (hWU : (W : Set (Euc N)) ⊆ U) huK] with x h1 h2 hnot
    rw [h1, h2 hnot]
  have hu_ind : (ComplexWkp.toLp u : Euc N → ℂ) =ᵐ[volume.restrict (U : Set (Euc N))]
      (W : Set (Euc N)).indicator (ComplexWkp.toLp uW) := by
    have hW_ae : ∀ᵐ x ∂volume.restrict (U : Set (Euc N)),
        x ∈ (W : Set (Euc N)) → ComplexWkp.toLp uW x = ComplexWkp.toLp u x :=
      ae_restrict_of_ae ((ae_restrict_iff' W.isOpen.measurableSet).1
        (ComplexWkp.toLp_restrictL_ae hWU (2 * m) u))
    filter_upwards [huK, hW_ae, ae_restrict_mem U.isOpen.measurableSet] with x hxK hxW hxU
    by_cases hmem : x ∈ (W : Set (Euc N))
    · rw [Set.indicator_of_mem hmem, hxW hmem]
    · rw [Set.indicator_of_notMem hmem]
      exact hxK fun hKmem ↦ hmem (hKU ⟨hxU, hKmem⟩)
  have hv_ind : (ComplexWkp.toLp v : Euc N → ℂ) =ᵐ[volume.restrict (V : Set (Euc N))]
      (W : Set (Euc N)).indicator (ComplexWkp.toLp uW) := by
    have hU_ae : ∀ᵐ x ∂volume.restrict (V : Set (Euc N)),
        x ∈ (U : Set (Euc N)) →
          ComplexWkp.toLp u x = (W : Set (Euc N)).indicator (ComplexWkp.toLp uW) x :=
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hu_ind)
    filter_upwards [hvu, hU_ae] with x h1 h2
    rw [h1]
    by_cases hxU : x ∈ (U : Set (Euc N))
    · rw [Set.indicator_of_mem hxU, h2 hxU]
    · have hxW : x ∉ (W : Set (Euc N)) := fun h ↦ hxU (hWU h)
      rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxW]
  have hd_u : ∀ α (hα : MultiIndex.degree α ≤ 2 * m),
      (weakMultiDeriv α hα u : Euc N → ℂ) =ᵐ[volume.restrict (U : Set (Euc N))]
        (W : Set (Euc N)).indicator (weakMultiDeriv α hα uW : Euc N → ℂ) := fun α hα ↦
    weakMultiDeriv_ae_eq_indicator_of_isClosed hK hKU huW_K hu_ind α hα
  have hd_v : ∀ α (hα : MultiIndex.degree α ≤ 2 * m),
      (weakMultiDeriv α hα v : Euc N → ℂ) =ᵐ[volume.restrict (V : Set (Euc N))]
        (W : Set (Euc N)).indicator (weakMultiDeriv α hα uW : Euc N → ℂ) := fun α hα ↦
    weakMultiDeriv_ae_eq_indicator_of_isClosed hK hKV huW_K hv_ind α hα
  refine ⟨fun α hα ↦ ?_, ?_⟩
  · rw [norm_eq_of_ae_indicator hWU (hd_u α hα), norm_eq_of_ae_indicator hWV (hd_v α hα)]
  · refine norm_eq_of_ae_indicator hUV ?_
    let s := multiIndicesLe N (2 * m)
    let Lu : Lp ℂ p (volume.restrict (U : Set (Euc N))) :=
      ellipticOpLpL U p m a ha u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u
    let Lv : Lp ℂ p (volume.restrict (V : Set (Euc N))) :=
      ellipticOpLpL V p m b hb v + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp v
    have hU_ae : ∀ᵐ x ∂volume.restrict (V : Set (Euc N)), x ∈ (U : Set (Euc N)) →
        (Lu : Euc N → ℂ) x =
          (-1 : ℂ) ^ m * ∑ α ∈ s.attach,
            a α.val x * (W : Set (Euc N)).indicator
              (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) uW : Euc N → ℂ) x +
          (μ : ℂ) ^ (2 * m) * (W : Set (Euc N)).indicator (ComplexWkp.toLp uW) x := by
      refine ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 ?_)
      filter_upwards [Lp.coeFn_add (ellipticOpLpL U p m a ha u)
          (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u),
        coeFn_ellipticOpLpL_ae U p m a ha u,
        Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp u),
        ae_all_iff.2 fun α : {α // α ∈ s} ↦ hd_u α.val (mem_multiIndicesLe.1 α.property),
        hu_ind] with x h1 h2 h3 h4 h5
      change (ellipticOpLpL U p m a ha u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u :
        Lp ℂ p (volume.restrict (U : Set (Euc N)))) x = _
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h5]
      congr 2
      exact Finset.sum_congr rfl fun α _ ↦ by rw [h4 α]
    filter_upwards [Lp.coeFn_add (ellipticOpLpL V p m b hb v)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp v),
      coeFn_ellipticOpLpL_ae V p m b hb v,
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp v),
      ae_all_iff.2 fun α : {α // α ∈ s} ↦ hd_v α.val (mem_multiIndicesLe.1 α.property),
      hv_ind, hU_ae] with x h1 h2 h3 h4 h5 h6
    change (Lv : Euc N → ℂ) x = (U : Set (Euc N)).indicator (Lu : Euc N → ℂ) x
    dsimp only [Lv]
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h5]
    by_cases hxW : x ∈ (W : Set (Euc N))
    · have hxU : x ∈ (U : Set (Euc N)) := hWU hxW
      rw [Set.indicator_of_mem hxU, h6 hxU]
      congr 2
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [h4 α, hab α.val (mem_multiIndicesLe.1 α.property) x hxW]
    · have hsum0 : ∑ α ∈ s.attach,
          b α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) v x = 0 :=
        Finset.sum_eq_zero fun α _ ↦ by rw [h4 α, Set.indicator_of_notMem hxW, mul_zero]
      rw [hsum0, Set.indicator_of_notMem hxW, mul_zero, mul_zero, add_zero]
      by_cases hxU : x ∈ (U : Set (Euc N))
      · rw [Set.indicator_of_mem hxU, h6 hxU, Set.indicator_of_notMem hxW, mul_zero, add_zero]
        have hsum0' : ∑ α ∈ s.attach, a α.val x *
            (W : Set (Euc N)).indicator
              (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) uW : Euc N → ℂ) x = 0 :=
          Finset.sum_eq_zero fun α _ ↦ by rw [Set.indicator_of_notMem hxW, mul_zero]
        rw [hsum0', mul_zero]
      · rw [Set.indicator_of_notMem hxU]

/-- Scale-weighted commutator estimate for the shifted elliptic operator `(L_a + μ^{2m}) (η u)`. -/
theorem norm_shifted_ellipticOpLpL_cutoff_le {N m : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    ∃ Kη : ℝ, 0 ≤ Kη ∧ ∀ {μ : ℝ}, 1 ≤ μ → ∀ u u_η : ComplexWkp volume U p (2 * m),
      (ComplexWkp.toLp u_η : EuclideanSpace ℝ (Fin N) → ℂ)
        =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
        (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x) →
      ‖ellipticOpLpL U p m a ha u_η + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η‖ ≤
        ‖mulCutoffLpL U p hη hη_cpt‖ *
            ‖ellipticOpLpL U p m a ha u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u‖ +
          (Kη / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖ := by
  obtain ⟨Kη, hKη_nn, hKη_le⟩ := norm_ellipticCommutatorL_le U p a ha hη hη_cpt
  refine ⟨Kη, hKη_nn, fun {μ} hμ1 u u_η hu_η ↦ ?_⟩
  have h1 := ellipticOpLpL_cutoff_eq_add_commutator U p a ha hη hη_cpt hu_η
  have h2 : ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η =
      mulCutoffLpL U p hη hη_cpt (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp u_η), hu_η,
      coeFn_mulCutoffLpL_ae U p hη hη_cpt (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u),
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp u)] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3, hx4, Pi.smul_apply, smul_eq_mul]
    ring
  have hcomm : ellipticOpLpL U p m a ha u_η + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η =
      mulCutoffLpL U p hη hη_cpt
        (ellipticOpLpL U p m a ha u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) +
      ellipticCommutatorL U p a ha hη hη_cpt u := by
    rw [h1, h2, map_add]
    abel
  rw [hcomm]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) (hKη_le hμ1 u))

end SharedLocalization

/-! ### 2. Interior Local Chart: Right Parametrix and A Priori Estimate -/

section InteriorChart

private lemma interiorChart_right_parametrix_main {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Opens (Euc N)) (a b : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))))
    {W : Set (Euc N)} (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ x ∈ W, a α x = b α x)
    {η χ : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1})) (hχW : tsupport χ ⊆ W) (hηW : tsupport η ⊆ W)
    (μ : ℝ) (f : Lp ℂ p (volume.restrict (B : Set (Euc N))))
    (w : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m))
    (hsolve : ellipticOpLpL ⊤ p m b hb_bdd w + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w =
      extendByZeroLpₗᵢ ℂ volume B.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (mulCutoffLpL B p hη hη_cpt f))
    (q : ComplexWkp volume B p (2 * m))
    (hq : (ComplexWkp.toLp q : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      fun x ↦ (χ x : ℂ) * ComplexWkp.toLp w x) :
    mulCutoffLpL B p hχ hχ_cpt
        (ellipticOpLpL B p m a ha_bdd (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) w)) +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp q =
      mulCutoffLpL B p hη hη_cpt f := by
  let wB := ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) w
  refine Lp.ext ?_
  have hBsub : (B : Set (Euc N)) ⊆ ((⊤ : Opens (Euc N)) : Set (Euc N)) := subset_univ _
  have hsolve_ae : ((ellipticOpLpL ⊤ p m b hb_bdd w +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w :
        Lp ℂ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))) : Euc N → ℂ)
      =ᵐ[volume.restrict (B : Set (Euc N))] fun x ↦ (η x : ℂ) * f x := by
    rw [hsolve]
    filter_upwards [coeFn_extendByZeroLpₗᵢ_restrict (𝕜 := ℂ) (μ := volume)
        B.isOpen.measurableSet.nullMeasurableSet (subset_univ _) (mulCutoffLpL B p hη hη_cpt f),
      coeFn_mulCutoffLpL_ae B p hη hη_cpt f] with x hx1 hx2
    rw [hx1, hx2]
  have htop_ae : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
      ((-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          b α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) w x) +
        (μ : ℂ) ^ (2 * m) * ComplexWkp.toLp w x = (η x : ℂ) * f x := by
    have hLb_B := ae_restrict_of_ae_restrict_of_subset hBsub
      (coeFn_ellipticOpLpL_ae ⊤ p m b hb_bdd w)
    have hadd_top := ae_restrict_of_ae_restrict_of_subset hBsub
      (Lp.coeFn_add (ellipticOpLpL ⊤ p m b hb_bdd w) (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w))
    have hsmul_top := ae_restrict_of_ae_restrict_of_subset hBsub
      (Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp w))
    filter_upwards [hLb_B, hadd_top, hsmul_top, hsolve_ae] with x hLb haddT hsmulT hsol
    rw [← hLb, ← hsol, haddT, Pi.add_apply, hsmulT, Pi.smul_apply, smul_eq_mul]
  have hderiv_ae : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
      ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
        weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) wB x =
          weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) w x :=
    ae_all_iff.2 fun α ↦ weakMultiDeriv_restrictL (le_top : B ≤ ⊤) α.val
      (mem_multiIndicesLe.1 α.property) w
  have hlhs_ae : ((mulCutoffLpL B p hχ hχ_cpt (ellipticOpLpL B p m a ha_bdd wB) +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp q :
        Lp ℂ p (volume.restrict (B : Set (Euc N)))) : Euc N → ℂ)
      =ᵐ[volume.restrict (B : Set (Euc N))] fun x ↦
        (χ x : ℂ) * ((-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) wB x) +
        (μ : ℂ) ^ (2 * m) * ((χ x : ℂ) * ComplexWkp.toLp w x) := by
    filter_upwards [Lp.coeFn_add (mulCutoffLpL B p hχ hχ_cpt (ellipticOpLpL B p m a ha_bdd wB))
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp q),
      coeFn_mulCutoffLpL_ae B p hχ hχ_cpt (ellipticOpLpL B p m a ha_bdd wB),
      coeFn_ellipticOpLpL_ae B p m a ha_bdd wB,
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp q), hq]
      with x haddL hMχ hLa hsmulQ hq'
    rw [haddL, Pi.add_apply, hMχ, hLa, hsmulQ, Pi.smul_apply, smul_eq_mul, hq']
  filter_upwards [hlhs_ae, htop_ae, hderiv_ae, coeFn_mulCutoffLpL_ae B p hη hη_cpt f]
    with x hlhs htop hd hMη
  rw [hlhs, hMη]
  by_cases hxW : x ∈ W
  · have hsum_eq : ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) wB x =
        ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          b α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) w x :=
      Finset.sum_congr rfl fun α _ ↦ by rw [hab α.val (mem_multiIndicesLe.1 α.property) x hxW, hd α]
    have hstep : (χ x : ℂ) * ((-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) wB x) +
        (μ : ℂ) ^ (2 * m) * ((χ x : ℂ) * ComplexWkp.toLp w x) =
        (χ x : ℂ) * ((η x : ℂ) * f x) := by
      rw [hsum_eq, ← htop]
      ring
    rw [hstep]
    by_cases hη0 : η x = 0
    · simp only [hη0, Complex.ofReal_zero, zero_mul, mul_zero]
    · have hχ1 : χ x = 1 := interior_subset (hηχ (subset_tsupport η hη0))
      simp only [hχ1, Complex.ofReal_one, one_mul]
  · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxW (hχW hmem)
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxW (hηW hmem)
    simp only [hχ0, hη0, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]

private lemma interiorChart_right_parametrix_apply {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Opens (Euc N)) (a b : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))))
    {W : Set (Euc N)} (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ x ∈ W, a α x = b α x)
    {η χ : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1})) (hχW : tsupport χ ⊆ W) (hηW : tsupport η ⊆ W)
    (μ : ℝ) (f : Lp ℂ p (volume.restrict (B : Set (Euc N))))
    (w : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m))
    (hsolve : ellipticOpLpL ⊤ p m b hb_bdd w + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w =
      extendByZeroLpₗᵢ ℂ volume B.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (mulCutoffLpL B p hη hη_cpt f))
    (q : ComplexWkp volume B p (2 * m))
    (hq : (ComplexWkp.toLp q : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      fun x ↦ (χ x : ℂ) * ComplexWkp.toLp w x) :
    ellipticOpLpL B p m a ha_bdd q + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp q =
      mulCutoffLpL B p hη hη_cpt f +
        ellipticCommutatorL B p a ha_bdd hχ hχ_cpt
          (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) w) := by
  have hqw_ae : (ComplexWkp.toLp q : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      fun x ↦ (χ x : ℂ) * ComplexWkp.toLp (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) w) x := by
    filter_upwards [hq, ComplexWkp.toLp_restrictL_ae (le_top : B ≤ ⊤) (2 * m) w] with x h1 h2
    rw [h1, h2]
  have hcomm := ellipticOpLpL_cutoff_eq_add_commutator B p a ha_bdd hχ hχ_cpt hqw_ae
  have hmain := interiorChart_right_parametrix_main B a b ha_bdd hb_bdd hab hη hη_cpt hχ hχ_cpt
    hηχ hχW hηW μ f w hsolve q hq
  rw [hcomm, add_right_comm, hmain]

private lemma interiorChart_right_parametrix {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (B : Opens (Euc N)) (a b : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))))
    {W : Set (Euc N)} (hW_sub_B : W ⊆ (B : Set (Euc N)))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ x ∈ W, a α x = b α x)
    {η χ : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1})) (hχW : tsupport χ ⊆ W)
    {C₀ μ Kχ : ℝ} (hC₀ : 0 ≤ C₀) (hμ1 : 1 ≤ μ) (hKχ_nn : 0 ≤ Kχ)
    (hKχ_le : ∀ {μ' : ℝ}, 1 ≤ μ' → ∀ u : ComplexWkp volume B p (2 * m),
      ‖ellipticCommutatorL B p a ha_bdd hχ hχ_cpt u‖ ≤
        (Kχ / μ') * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ' ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖)
    (R : Lp ℂ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) →L[ℂ]
      ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m))
    (hR_right : ∀ f, ellipticOpLpL ⊤ p m b hb_bdd (R f) +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f) = f)
    (hR_est : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
      μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f)‖ ≤ (2 * C₀) * ‖f‖) :
    ∃ (Q : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
        dirichletDomainSubmodule volume B p m)
      (K : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
        Lp ℂ p (volume.restrict (B : Set (Euc N)))),
      (∀ f, ellipticOpLpL B p m a ha_bdd (Q f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
        mulCutoffLpL B p hη hη_cpt f + K f) ∧
      ‖K‖ ≤ (Kχ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
        ‖mulCutoffLpL B p hη hη_cpt‖) / μ := by
  have hχB : tsupport χ ⊆ (B : Set (Euc N)) := hχW.trans hW_sub_B
  have hηW : tsupport η ⊆ W :=
    hηχ.trans ((interior_subset.trans fun x hx ↦ subset_tsupport χ (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; simp [hx])).trans hχW)
  obtain ⟨Tχ, hTχ⟩ := exists_mulCutoffInteriorL (B := B) (m := m) (p := p) hp_top hχ hχ_cpt hχB
  let extB : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
      Lp ℂ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) :=
    (extendByZeroLpₗᵢ ℂ volume B.isOpen.measurableSet.nullMeasurableSet
      (subset_univ _)).toContinuousLinearMap
  let fMap := R.comp (extB.comp (mulCutoffLpL B p hη hη_cpt))
  let Q := Tχ.comp fMap
  let K := (ellipticCommutatorL B p a ha_bdd hχ hχ_cpt).comp
    ((ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m)).comp fMap)
  refine ⟨Q, K, fun f ↦ ?_, ?_⟩
  · exact interiorChart_right_parametrix_apply B a b ha_bdd hb_bdd hab hη hη_cpt hχ hχ_cpt hηχ
      hχW hηW μ f (fMap f) (hR_right (extB (mulCutoffLpL B p hη hη_cpt f))) (Q f).val
      (hTχ (fMap f))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hnorm_ext : ‖extB (mulCutoffLpL B p hη hη_cpt f)‖ ≤
        ‖mulCutoffLpL B p hη hη_cpt‖ * ‖f‖ := by
      change ‖extendByZeroLpₗᵢ ℂ volume B.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (mulCutoffLpL B p hη hη_cpt f)‖ ≤ _
      rw [LinearIsometry.norm_map]
      exact ContinuousLinearMap.le_opNorm _ f
    have hsum : ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property)
            (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) (fMap f))‖ ≤
        ((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * (‖mulCutoffLpL B p hη hη_cpt‖ * ‖f‖)) := by
      have hcard := Finset.sum_le_card_nsmul (multiIndicesLe N (2 * m)).attach
        (fun γ ↦ μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property)
            (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) (fMap f))‖)
        ((2 * C₀) * (‖mulCutoffLpL B p hη hη_cpt‖ * ‖f‖)) fun γ _ ↦
        (mul_le_mul_of_nonneg_left
          (norm_weakMultiDeriv_restrictL_le (le_top : B ≤ ⊤) γ.val (mem_multiIndicesLe.1 γ.property)
            (fMap f)) (by positivity)).trans
          ((hR_est γ.val (mem_multiIndicesLe.1 γ.property) (extB
              (mulCutoffLpL B p hη hη_cpt f))).trans
            (mul_le_mul_of_nonneg_left hnorm_ext (by positivity)))
      simpa only [Finset.card_attach, nsmul_eq_mul] using hcard
    calc ‖K f‖
        ≤ (Kχ / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property)
                (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) (fMap f))‖ :=
          hKχ_le hμ1 _
      _ ≤ (Kχ / μ) * (((multiIndicesLe N (2 * m)).card : ℝ) *
            ((2 * C₀) * (‖mulCutoffLpL B p hη hη_cpt‖ * ‖f‖))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((Kχ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
            ‖mulCutoffLpL B p hη hη_cpt‖) / μ) * ‖f‖ := by ring

private lemma interiorChart_apriori {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Opens (Euc N)) (a b : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))))
    {W : Set (Euc N)} (hW_open : IsOpen W)
    (hW_sub_B : W ⊆ (B : Set (Euc N)))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ x ∈ W, a α x = b α x)
    {η : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hηW : tsupport η ⊆ W) {C₀ μ Kη : ℝ} (hC₀ : 0 ≤ C₀)
    (hKη : ∀ u u_η : ComplexWkp volume B p (2 * m),
      (ComplexWkp.toLp u_η : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
        (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x) →
      ‖ellipticOpLpL B p m a ha_bdd u_η + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η‖ ≤
        ‖mulCutoffLpL B p hη hη_cpt‖ *
            ‖ellipticOpLpL B p m a ha_bdd u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u‖ +
          (Kη / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖)
    (R : Lp ℂ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) →L[ℂ]
      ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m))
    (hR_left : ∀ u, R (ellipticOpLpL ⊤ p m b hb_bdd u +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) = u)
    (hR_est : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
      μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f)‖ ≤ (2 * C₀) * ‖f‖)
    (u u_η : dirichletDomainSubmodule volume B p m)
    (hu_η : (ComplexWkp.toLp u_η.val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x)) :
    ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
    (((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
      ‖mulCutoffLpL B p hη hη_cpt‖) *
        ‖ellipticOpLpL B p m a ha_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
    ((((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * Kη) / μ) *
      ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ := by
  let Wopen : Opens (Euc N) := ⟨W, hW_open⟩
  have huη_supp : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
      x ∉ tsupport η → ComplexWkp.toLp u_η.val x = 0 :=
    hu_η.mono fun x hx hnot ↦ by
      rw [hx]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hnot]
      simp only [Complex.ofReal_zero, zero_mul]
  obtain ⟨u_top, hu_top_ae⟩ := exists_complexWkp_toLp_ae_eq_indicator_of_isClosed
    (V := (⊤ : Opens (Euc N))) (isClosed_tsupport η)
    (fun _ hx ↦ hW_sub_B (hηW hx.2)) (2 * m) u_η.val huη_supp
  obtain ⟨hderiv_eq, hshifted_eq⟩ := norm_shifted_ellipticOpLpL_eq_of_support_subset
    (W := Wopen) (U := B) (V := ⊤) hW_sub_B le_top le_top a b ha_bdd hb_bdd hab
    (isClosed_tsupport η) (fun _ hx ↦ hηW hx.2) (fun _ hx ↦ hηW hx.2) μ huη_supp hu_top_ae
  have hsum_le : ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
      ((multiIndicesLe N (2 * m)).card : ℝ) *
        ((2 * C₀) * ‖ellipticOpLpL B p m a ha_bdd u_η.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η.val‖) := by
    have hcard := Finset.sum_le_card_nsmul (multiIndicesLe N (2 * m)).attach
      (fun γ ↦ μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖)
      ((2 * C₀) * ‖ellipticOpLpL B p m a ha_bdd u_η.val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η.val‖) fun γ _ ↦ by
      rw [hderiv_eq γ.val (mem_multiIndicesLe.1 γ.property), ← hR_left u_top, ← hshifted_eq]
      exact hR_est γ.val (mem_multiIndicesLe.1 γ.property) _
    simpa only [Finset.card_attach, nsmul_eq_mul] using hcard
  calc ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖
      ≤ ((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * (‖mulCutoffLpL B p hη hη_cpt‖ *
            ‖ellipticOpLpL B p m a ha_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
          (Kη / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hKη u.val u_η.val hu_η) (by positivity)) (by positivity))
    _ = (((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
          ‖mulCutoffLpL B p hη hη_cpt‖) *
          ‖ellipticOpLpL B p m a ha_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
        ((((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * Kη) / μ) *
          ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ := by ring

private lemma exists_interior_small_osc_ball {N m : ℕ} (hN : 1 ≤ N)
    (a : MultiIndex N → Euc N → ℂ)
    (ha_cont : ∀ α, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc N) 1))
    {x₀ : Euc N} (hx₀ : x₀ ∈ Metric.ball (0 : Euc N) 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ Metric.ball (0 : Euc N) 1 ∧
      ∀ α, MultiIndex.degree α = 2 * m → ∀ x ∈ Metric.ball x₀ r, ‖a α x - a α x₀‖ ≤ ε₀ := by
  classical
  have hcont_at : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousAt (a α) x₀ := fun α hα ↦
    (ha_cont α hα).continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀)
      Metric.ball_subset_closedBall)
  have hex_r : ∀ α : {α // α ∈ multiIndicesEq N (2 * m)},
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball x₀ r, ‖a α.val x - a α.val x₀‖ ≤ ε₀ := fun α ↦ by
    obtain ⟨δ, hδ, hδb⟩ :=
      Metric.continuousAt_iff.1 (hcont_at α.val (mem_multiIndicesEq.1 α.property)) ε₀ hε₀
    exact ⟨δ, hδ, fun x hx ↦ by
      have hdist := hδb hx
      rw [dist_eq_norm] at hdist
      exact hdist.le⟩
  choose rα hrα_pos hrα_le using hex_r
  obtain ⟨rB, hrB_pos, hrB_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x₀ hx₀
  let α₀ : MultiIndex N := Pi.single ⟨0, hN⟩ (2 * m)
  have hα₀_mem : α₀ ∈ multiIndicesEq N (2 * m) :=
    mem_multiIndicesEq.2 (by simp [α₀, MultiIndex.degree_def])
  let r : ℝ := (multiIndicesEq N (2 * m)).attach.inf'
    (Finset.attach_nonempty_iff.2 ⟨α₀, hα₀_mem⟩) (fun α ↦ min rB (rα α))
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).2 fun α _ ↦ lt_min hrB_pos (hrα_pos α)
  have hr_le_B : r ≤ rB :=
    (Finset.inf'_le _ (Finset.mem_attach _ ⟨α₀, hα₀_mem⟩)).trans (min_le_left _ _)
  refine ⟨r, hr_pos, (Metric.ball_subset_ball hr_le_B).trans hrB_sub, fun α hα x hx ↦ ?_⟩
  have hα_mem : α ∈ multiIndicesEq N (2 * m) := mem_multiIndicesEq.2 hα
  have hr_le : r ≤ rα ⟨α, hα_mem⟩ :=
    (Finset.inf'_le _ (Finset.mem_attach _ ⟨α, hα_mem⟩)).trans (min_le_right _ _)
  exact hrα_le ⟨α, hα_mem⟩ x (Metric.ball_subset_ball hr_le hx)

private lemma wholeSpace_const_resolvent_on_top {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex N → ℂ) (hc : IsStronglyEllipticConst m c)
    (Dtop : ClosedSubmodule ℂ (ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m)))
    (hDtop : Dtop.toSubmodule = ⊤) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {μ : ℝ}, 0 < μ →
      ∃ R₀ : Lp ℂ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) →L[ℂ] Dtop,
        (∀ f, ellipticOpLpL ⊤ p m (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
            (fun α _ ↦ by
              by_cases h : MultiIndex.degree α = 2 * m
              · simpa only [h, ↓reduceIte] using memLp_top_const (c α)
              · simpa only [h, ↓reduceIte] using memLp_top_const (0 : ℂ)) (R₀ f).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R₀ f).val = f) ∧
        (∀ u : Dtop, R₀ (ellipticOpLpL ⊤ p m
            (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
            (fun α _ ↦ by
              by_cases h : MultiIndex.degree α = 2 * m
              · simpa only [h, ↓reduceIte] using memLp_top_const (c α)
              · simpa only [h, ↓reduceIte] using memLp_top_const (0 : ℂ)) u.val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
        (∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
          μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R₀ f).val‖ ≤ C₀ * ‖f‖) := by
  obtain ⟨C₀, hC₀_pos, hR₀_est⟩ :=
    exists_const_norm_weakMultiDeriv_wholeSpaceConstResolvent_le hN hm hp1 hp_top c hc
  let toDtop : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m) →L[ℂ] Dtop :=
    ⟨{ toFun := fun u ↦ ⟨u, show u ∈ Dtop.toSubmodule by rw [hDtop]; trivial⟩,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      continuous_induced_rng.2 continuous_id⟩
  refine ⟨C₀, hC₀_pos, fun {μ} hμ ↦
    ⟨toDtop.comp (wholeSpaceConstResolvent hN hm hp1 hp_top c hc hμ),
      fun f ↦ ellipticOpLpL_wholeSpaceConstResolvent_add_smul hN hm hp1 hp_top c hc hμ _
        (fun _ ↦ rfl) _ f,
      fun u ↦ Subtype.ext (wholeSpaceConstResolvent_ellipticOpLpL_add_smul hN hm hp1 hp_top c hc
        hμ _ (fun _ ↦ rfl) _ u.val),
      fun α hα f ↦ hR₀_est hμ α hα f⟩⟩

private lemma exists_interior_var_resolvent {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (a : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc N) 1)))
    (ha_cont : ∀ α, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc N) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : Euc N) 1) m a)
    {x₀ : Euc N} (hx₀ : x₀ ∈ Metric.ball (0 : Euc N) 1) :
    ∃ (W : Set (Euc N)) (b : MultiIndex N → Euc N → ℂ)
      (hb_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
        MemLp (b α) ⊤ (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))))
      (C₀ μ₁ : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ Metric.ball (0 : Euc N) 1 ∧
      (∀ α, MultiIndex.degree α ≤ 2 * m → ∀ x ∈ W, a α x = b α x) ∧
      0 < C₀ ∧ 1 ≤ μ₁ ∧ ∀ {μ : ℝ}, μ₁ ≤ μ →
        ∃ R : Lp ℂ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) →L[ℂ]
            ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m),
          (∀ f, ellipticOpLpL ⊤ p m b hb_bdd (R f) +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f) = f) ∧
          (∀ u, R (ellipticOpLpL ⊤ p m b hb_bdd u +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) = u) ∧
          (∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f)‖ ≤ (2 * C₀) * ‖f‖) := by
  classical
  let c : MultiIndex N → ℂ := fun α ↦ a α x₀
  have hc : IsStronglyEllipticConst m c := isStronglyEllipticConst_of_on hell hx₀
  let Dtop : ClosedSubmodule ℂ (ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m)) :=
    ⟨⊤, isClosed_univ⟩
  obtain ⟨C₀, hC₀_pos, hR₀_top⟩ :=
    wholeSpace_const_resolvent_on_top hN hm hp1 hp_top c hc Dtop rfl
  let ε₀ : ℝ := 1 / (4 * (((multiIndicesLe N (2 * m)).card : ℝ) + 1) * C₀)
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨r, hr_pos, hr_sub, hr_osc⟩ :=
    exists_interior_small_osc_ball hN a ha_cont hx₀ hε₀_pos
  let W : Set (Euc N) := Metric.ball x₀ r
  let b : MultiIndex N → Euc N → ℂ :=
    fun α x ↦ if x ∈ W then a α x else if MultiIndex.degree α = 2 * m then c α else 0
  have hb_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) :=
    fun α hα ↦ memLp_top_piecewise_const Metric.isOpen_ball
      ((ha_bdd α hα).mono_measure (Measure.restrict_mono hr_sub le_rfl)) _
  have hb_osc : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ∀ᵐ x ∂volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)),
        ‖b α x - c α‖ ≤ ε₀ := fun α hα ↦ Eventually.of_forall fun x ↦ by
    by_cases hxW : x ∈ W
    · simp only [b, hxW, ↓reduceIte]
      exact hr_osc α hα x hxW
    · simp only [b, hxW, hα, ↓reduceIte, sub_self, norm_zero, hε₀_pos.le]
  obtain ⟨μ₁, hμ₁_ge, hR_var⟩ :=
    variable_coeff_resolvent_of_const_resolvent hm (⊤ : Opens (Euc N)) Dtop c hC₀_pos
      hR₀_top b hb_bdd hb_osc
  refine ⟨W, b, hb_bdd, C₀, μ₁, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, hr_sub,
    fun α _ x hxW ↦ by simp only [b, hxW, ↓reduceIte], hC₀_pos, hμ₁_ge, fun {μ} hμ ↦ ?_⟩
  obtain ⟨R, hR_right, hR_left, hR_est⟩ := hR_var hμ
  exact ⟨Dtop.toSubmodule.subtypeL.comp R, hR_right,
    fun u ↦ congrArg Subtype.val (hR_left ⟨u, trivial⟩), hR_est⟩

/-- Around every interior point `x₀ ∈ Metric.ball 0 1`, there exists an open neighborhood
`W ⊆ Metric.ball 0 1` on which any smooth cutoff pair `(η, χ)` with
`tsupport η ⊆ interior (χ ⁻¹' {1})` and `tsupport χ ⊆ W` admits both a local right parametrix
with `O(μ⁻¹)` remainder and a chart-wise `μ`-weighted Sobolev a priori estimate. -/
theorem exists_interiorChart_parametrix_and_apriori {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
    (ha_cont : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) m a)
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ W : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 ∧
      ∀ {η χ : EuclideanSpace ℝ (Fin N) → ℝ}
        (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η),
        ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport η ⊆ interior (χ ⁻¹' {1}) → tsupport χ ⊆ W →
        ∃ (μ₁ C_K C₁ C₂ : ℝ), 1 ≤ μ₁ ∧ 0 ≤ C_K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ {μ : ℝ}, μ₁ ≤ μ →
            (∃ (Q : Lp ℂ p (volume.restrict
                  (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) →L[ℂ]
                dirichletDomainSubmodule volume
                  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, Metric.isOpen_ball⟩ p m)
              (K : Lp ℂ p (volume.restrict
                  (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) →L[ℂ]
                Lp ℂ p (volume.restrict
                  (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))),
              (∀ f,
                ellipticOpLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p m a ha_bdd (Q f).val +
                  ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
                  mulCutoffLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p hη hη_cpt f + K f) ∧
              ‖K‖ ≤ C_K / μ) ∧
            (∀ u u_η : dirichletDomainSubmodule volume
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, Metric.isOpen_ball⟩ p m,
              (ComplexWkp.toLp u_η.val : EuclideanSpace ℝ (Fin N) → ℂ)
                =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)]
                (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x) →
              ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
              C₁ * ‖ellipticOpLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
                  ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
              (C₂ / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖) := by
  let B : Opens (Euc N) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨W, b, hb_bdd, C₀, μ₁, hW_open, hx₀W, hW_sub_B, hab, hC₀_pos, hμ₁_ge, hR_var⟩ :=
    exists_interior_var_resolvent hN hm hp1 hp_top a ha_bdd ha_cont hell hx₀
  refine ⟨W, hW_open, hx₀W, hW_sub_B, fun {η χ} hη hη_cpt hχ hχ_cpt hηχ hχW ↦ ?_⟩
  have hηW : tsupport η ⊆ W :=
    hηχ.trans ((interior_subset.trans fun x hx ↦ subset_tsupport χ (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; simp [hx])).trans hχW)
  obtain ⟨Kχ, hKχ_nn, hKχ_le⟩ := norm_ellipticCommutatorL_le B p a ha_bdd hχ hχ_cpt
  obtain ⟨Kη, hKη_nn, hKη_le⟩ := norm_shifted_ellipticOpLpL_cutoff_le B p a ha_bdd hη hη_cpt
  refine ⟨μ₁,
    Kχ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * ‖mulCutoffLpL B p hη hη_cpt‖,
    ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * ‖mulCutoffLpL B p hη hη_cpt‖,
    ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * Kη,
    hμ₁_ge, by positivity, by positivity, by positivity, fun {μ} hμ ↦ ?_⟩
  have hμ1 : 1 ≤ μ := hμ₁_ge.trans hμ
  obtain ⟨R, hR_right, hR_left, hR_est⟩ := hR_var hμ
  exact ⟨interiorChart_right_parametrix hp_top B a b ha_bdd hb_bdd hW_sub_B hab
      hη hη_cpt hχ hχ_cpt hηχ hχW hC₀_pos.le hμ1 hKχ_nn hKχ_le R hR_right hR_est,
    fun u u_η hu_η ↦ interiorChart_apriori B a b ha_bdd hb_bdd hW_open hW_sub_B hab
      hη hη_cpt hηW hC₀_pos.le (hKη_le hμ1) R hR_left hR_est u u_η hu_η⟩

end InteriorChart

end HigherOrderElliptic
