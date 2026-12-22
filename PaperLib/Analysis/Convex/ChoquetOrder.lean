/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ChoquetRepresentation
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Zorn
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Choquet Convex Dilation Order and Maximality Theorem

Formalization under standard Lean axioms of the Choquet convex dilation order on finite Borel
measures supported on a compact convex subset `K` of a locally convex real topological vector space
`E`, Choquet's inductive-chain lemma, existence of maximal dominating measures, and Choquet's
maximality theorem showing that every maximal measure on a second-countable compact convex set
concentrates full measure on the extreme points of `K`:

1. **Convex functions on subsets (`Convex.ConvexOnSubtype`)**: intrinsic subtype convexity on
   `K → ℝ`, with `Convex.convexOnSubtype_def`, closure under constants, addition, nonnegative
   scalar multiplication, pointwise suprema, continuous linear functionals, and restrictions of
   `ConvexOn ℝ K` ambient functions.
2. **Epigraph separation (`Convex.upperConcaveEnvelope_neg_eq_neg_of_convex`)**: via geometric
   Hahn--Banach separation in `E × ℝ`, every continuous convex function `f : C(K, ℝ)` on a
   closed (in particular compact Hausdorff) convex subset `K` satisfies
   `upperConcaveEnvelope K (-f) = -f`.
3. **Choquet convex dilation order (`Convex.choquetLe`)**: equality of total mass and continuous
   linear barycenters together with `∫ f ∂μ₁ ≤ ∫ f ∂μ₂` for all continuous `ConvexOnSubtype K`
   functions `f : C(K, ℝ)`, equivalent nonnegative/pure-convex forms, and antisymmetry.
4. **Inductive-chain bound and Zorn maximality (`Convex.exists_isUpperBound_chain_choquetLe`,
   `Convex.exists_maximal_choquetLe`)**: Prokhorov weak compactness yields upper bounds for
   nonempty `choquetLe K`-chains and hence a maximal measure dominating any `μ₀`.
5. **Choquet's maximality theorem (`Convex.maximal_choquetLe_measure_extremePoints_compl_eq_zero`,
   `Convex.exists_maximal_choquetLe_extremePoints`,
   `Convex.exists_maximal_choquetLe_extremePoints_ambient`)**: for second-countable compact convex
   `K` in a Hausdorff locally convex space, every `choquetLe K`-maximal finite measure gives full
   measure to `Subtype.val ⁻¹' K.extremePoints ℝ`, and every finite measure supported on `K` is
   dominated in Choquet order by such an extreme-point measure.
6. **Non-vacuity and sharpness witnesses**: concrete unit-interval dilation comparing `δ_{1/2}`
   to `(1 / 2) δ_0 + (1 / 2) δ_1`, direct proof of maximality of `(1 / 2) (δ_0 + δ_1)`,
   failure of extreme-point concentration without maximality, and a `Fin 2 → ℝ` witness.

## Main declarations

* `Convex.ConvexOnSubtype`, `Convex.convexOnSubtype_def`, `Convex.convexOnSubtype_iff`,
  `Convex.ConvexOnSubtype.of_convexOn`, `Convex.convexOnSubtype_const`,
  `Convex.convexOnSubtype_strongDual`, `Convex.convexOnSubtype_neg_strongDual`,
  `Convex.convexOnSubtype_smul_strongDual`, `Convex.ConvexOnSubtype.add`,
  `Convex.ConvexOnSubtype.smul_of_nonneg`, `Convex.ConvexOnSubtype.sup`.
* `Convex.upperConcaveEnvelope_neg_eq_neg_of_closed_convex`,
  `Convex.upperConcaveEnvelope_neg_eq_neg_of_convex`,
  `Convex.upperConcaveEnvelope_eq_of_concave`.
* `Convex.choquetLe`, `Convex.choquetLe_def`, `Convex.choquetLe_iff`,
  `Convex.choquetLe_mass_eq`, `Convex.choquetLe_integral_strongDual_eq`,
  `Convex.choquetLe_integral_le_of_convex`, `Convex.choquetLe_iff_forall_convex`,
  `Convex.choquetLe_iff_nonneg`, `Convex.choquetLe_refl`, `Convex.choquetLe_trans`,
  `Convex.choquetLe_antisymm`, `Convex.choquetLe_antisymm_of_secondCountable`.
* `Convex.exists_isUpperBound_chain_choquetLe`, `Convex.exists_maximal_choquetLe`,
  `Convex.exists_maximal_eq_choquetLe`.
* `Convex.maximal_choquetLe_measure_extremePoints_compl_eq_zero`,
  `Convex.maximal_choquetLe_measure_extremePoints_eq`,
  `Convex.exists_maximal_choquetLe_extremePoints`,
  `Convex.exists_maximal_choquetLe_extremePoints_ambient`.
* `Convex.choquetLe_dirac_half_unitInterval`, `Convex.isMax_midpoint_avg_unitInterval`,
  `Convex.dirac_half_unitInterval_extremePoints_measure_zero`,
  `Convex.choquetOrder_unitSquare_halfMass_fin2`.

## References

* Chiara Amorino, Arnaud Gloter, *Factorization by extremal privacy mechanisms: new insights
  into efficiency*, arXiv:2507.21769 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported Topology NNReal ENNReal

namespace Convex

/-! ### Section 1: Convex Functions on Subsets -/

section ConvexOnSubtype

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- Intrinsic convexity of a real-valued function `f : K → ℝ` defined on a subset `K : Set E`. -/
def ConvexOnSubtype (K : Set E) (f : K → ℝ) : Prop :=
  ∀ (x y : K) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (hxy : a • x.val + b • y.val ∈ K) → f ⟨a • x.val + b • y.val, hxy⟩ ≤ a * f x + b * f y

/-- Characterization of `Convex.ConvexOnSubtype`. -/
theorem convexOnSubtype_iff (K : Set E) (f : K → ℝ) :
    ConvexOnSubtype K f ↔
      ∀ (x y : K) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (hxy : a • x.val + b • y.val ∈ K) → f ⟨a • x.val + b • y.val, hxy⟩ ≤ a * f x + b * f y :=
  Iff.rfl

/-- Definitional unfolding of `Convex.ConvexOnSubtype`. -/
theorem convexOnSubtype_def (K : Set E) (f : K → ℝ) :
    ConvexOnSubtype K f =
      (∀ (x y : K) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (hxy : a • x.val + b • y.val ∈ K) → f ⟨a • x.val + b • y.val, hxy⟩ ≤ a * f x + b * f y) :=
  propext (convexOnSubtype_iff K f)

/-- Restricting an ambient function satisfying `ConvexOn ℝ K g` yields `ConvexOnSubtype K`. -/
theorem ConvexOnSubtype.of_convexOn {K : Set E} {g : E → ℝ} (hg : ConvexOn ℝ K g) :
    ConvexOnSubtype K (fun y : K ↦ g y.val) := by
  intro x y a b ha hb hab _
  simpa [smul_eq_mul] using hg.2 x.property y.property ha hb hab

/-- Constant functions on `K` satisfy `ConvexOnSubtype K`. -/
theorem convexOnSubtype_const (K : Set E) (c : ℝ) :
    ConvexOnSubtype K (fun _ : K ↦ c) := by
  intro _ _ a b _ _ hab _
  dsimp only
  have hc : c = a * c + b * c := calc
    c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := by ring
  exact hc.le

/-- Pointwise sum of two `ConvexOnSubtype K` functions is `ConvexOnSubtype K`. -/
theorem ConvexOnSubtype.add {K : Set E} {f g : K → ℝ}
    (hf : ConvexOnSubtype K f) (hg : ConvexOnSubtype K g) :
    ConvexOnSubtype K (fun y : K ↦ f y + g y) := by
  intro x y a b ha hb hab hxy
  have h1 := hf x y a b ha hb hab hxy
  have h2 := hg x y a b ha hb hab hxy
  linarith

/-- Nonnegative scalar multiple of a `ConvexOnSubtype K` function is `ConvexOnSubtype K`. -/
theorem ConvexOnSubtype.smul_of_nonneg {K : Set E} {f : K → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ConvexOnSubtype K f) :
    ConvexOnSubtype K (fun y : K ↦ c * f y) := by
  intro x y a b ha hb hab hxy
  have h1 := mul_le_mul_of_nonneg_left (hf x y a b ha hb hab hxy) hc
  linarith

/-- Pointwise supremum of two `ConvexOnSubtype K` functions is `ConvexOnSubtype K`. -/
theorem ConvexOnSubtype.sup {K : Set E} {f g : K → ℝ}
    (hf : ConvexOnSubtype K f) (hg : ConvexOnSubtype K g) :
    ConvexOnSubtype K (fun y : K ↦ f y ⊔ g y) := by
  intro x y a b ha hb hab hxy
  refine sup_le ?_ ?_
  · exact (hf x y a b ha hb hab hxy).trans
      (add_le_add (mul_le_mul_of_nonneg_left le_sup_left ha)
        (mul_le_mul_of_nonneg_left le_sup_left hb))
  · exact (hg x y a b ha hb hab hxy).trans
      (add_le_add (mul_le_mul_of_nonneg_left le_sup_right ha)
        (mul_le_mul_of_nonneg_left le_sup_right hb))

end ConvexOnSubtype

section ConvexOnSubtypeContinuous

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- Restriction of any continuous linear functional to `K` satisfies `ConvexOnSubtype K`. -/
theorem convexOnSubtype_strongDual (K : Set E) (l : StrongDual ℝ E) :
    ConvexOnSubtype K (fun y : K ↦ l y.val) := by
  intro x y a b _ _ _ _
  simp only [map_add, map_smul, smul_eq_mul, le_refl]

end ConvexOnSubtypeContinuous

section ConvexOnSubtypeContinuousGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Negated restriction of a continuous linear functional satisfies `ConvexOnSubtype K`. -/
theorem convexOnSubtype_neg_strongDual (K : Set E) (l : StrongDual ℝ E) :
    ConvexOnSubtype K (fun y : K ↦ -(l y.val)) := by
  simpa only [neg_apply] using convexOnSubtype_strongDual K (-l)

/-- Scalar multiple of a continuous linear functional restricted to `K` satisfies
`ConvexOnSubtype K` for any scalar `c : ℝ`. -/
theorem convexOnSubtype_smul_strongDual (K : Set E) (c : ℝ) (l : StrongDual ℝ E) :
    ConvexOnSubtype K (fun y : K ↦ c * l y.val) := by
  simpa only [smul_apply, smul_eq_mul] using convexOnSubtype_strongDual K (c • l)

end ConvexOnSubtypeContinuousGroup

/-! ### Section 2: Upper Concave Envelopes of Continuous Concave Functions -/

section UpperConcaveEnvelopeConcave

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- On a closed convex subset `K` of a locally convex real topological vector space, every
continuous convex function `f : C(K, ℝ)` bounded below on `K` satisfies
`upperConcaveEnvelope K (-f) y = -f y`. -/
theorem upperConcaveEnvelope_neg_eq_neg_of_closed_convex
    {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {f : C(K, ℝ)} (hf_conv : ConvexOnSubtype K f)
    (hf_bdd : BddBelow (Set.range (f : K → ℝ))) (y : K) :
    upperConcaveEnvelope K (fun z : K ↦ -f z) y = -f y := by
  have hneg_bdd : BddAbove (Set.range (fun z : K ↦ -f z)) := by
    obtain ⟨m, hm⟩ := hf_bdd
    refine ⟨-m, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact neg_le_neg (hm (Set.mem_range_self z))
  refine le_antisymm ?_ (le_upperConcaveEnvelope hneg_bdd y)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let epi : Set (E × ℝ) := { p : E × ℝ | ∃ hx : p.1 ∈ K, f ⟨p.1, hx⟩ ≤ p.2 }
  have hepi_conv : Convex ℝ epi := by
    rintro ⟨x₁, t₁⟩ ⟨hx₁, ht₁⟩ ⟨x₂, t₂⟩ ⟨hx₂, ht₂⟩ a b ha hb hab
    have hmem : a • x₁ + b • x₂ ∈ K := hK_conv hx₁ hx₂ ha hb hab
    refine ⟨hmem, ?_⟩
    have hf_le := hf_conv ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ a b ha hb hab hmem
    have hmul := add_le_add (mul_le_mul_of_nonneg_left ht₁ ha) (mul_le_mul_of_nonneg_left ht₂ hb)
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hf_le.trans hmul
  have hepi_closed : IsClosed epi := by
    let ι : K × ℝ → E × ℝ := fun p ↦ (p.1.val, p.2)
    let epiK : Set (K × ℝ) := { p : K × ℝ | f p.1 ≤ p.2 }
    have hι_closed : IsClosedEmbedding ι :=
      (IsClosedEmbedding.subtypeVal hK_closed).prodMap IsClosedEmbedding.id
    have hepiK_closed : IsClosed epiK :=
      isClosed_le (f.continuous.comp continuous_fst) continuous_snd
    have himg : ι '' epiK = epi := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨⟨⟨z, hz⟩, s⟩, hzs, hzx⟩
        simp only [ι, Prod.mk.injEq] at hzx
        obtain ⟨rfl, rfl⟩ := hzx
        exact ⟨hz, hzs⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨(⟨x, hx⟩, t), hfx, rfl⟩
    rw [← himg]
    exact hι_closed.isClosed_iff_image_isClosed.mp hepiK_closed
  have hnot_mem : (y.val, f y - ε) ∉ epi := by
    rintro ⟨hx, hle⟩
    have hfy : f ⟨y.val, hx⟩ = f y := congrArg f (Subtype.ext rfl)
    linarith
  obtain ⟨L, u, hLu_lt, hLu_gt⟩ :=
    geometric_hahn_banach_point_closed hepi_conv hepi_closed hnot_mem
  let L₁ : StrongDual ℝ E :=
    { toLinearMap := L.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
      cont := L.continuous.comp (continuous_id.prodMk continuous_const) }
  let β : ℝ := L (0, 1)
  have hL_decomp : ∀ (x : E) (t : ℝ), L (x, t) = L₁ x + β * t := fun x t ↦ by
    have hpair : (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, map_smul, smul_eq_mul]
    simp [L₁, β, mul_comm]
  have hβ_pos : 0 < β := by
    by_contra hβ_le
    push Not at hβ_le
    rcases eq_or_lt_of_le hβ_le with hβ_zero | hβ_neg
    · have h1 : L₁ y.val < u := by
        simpa [hL_decomp, hβ_zero] using hLu_lt
      have h2 : u < L₁ y.val := by
        simpa [hL_decomp, hβ_zero] using hLu_gt (y.val, f y) ⟨y.property, le_rfl⟩
      linarith
    · let t : ℝ := max (f y) ((u - L₁ y.val) / β)
      have ht_mem : (y.val, t) ∈ epi := ⟨y.property, le_max_left _ _⟩
      have hgt : u < L₁ y.val + β * t := by
        simpa [hL_decomp] using hLu_gt (y.val, t) ht_mem
      have hmul : β * t ≤ β * ((u - L₁ y.val) / β) :=
        mul_le_mul_of_nonpos_left (le_max_right _ _) hβ_neg.le
      rw [mul_div_cancel₀ _ hβ_neg.ne] at hmul
      linarith
  let l : StrongDual ℝ E := β⁻¹ • L₁
  let c : ℝ := -(β⁻¹ * u)
  have hmaj : ∀ z : K, -f z ≤ l z.val + c := fun z ↦ by
    have hz_gt : u < L₁ z.val + β * f z := by
      simpa [hL_decomp] using hLu_gt (z.val, f z) ⟨z.property, le_rfl⟩
    have hz_div := mul_lt_mul_of_pos_left hz_gt (inv_pos.mpr hβ_pos)
    have hsimp : β⁻¹ * (L₁ z.val + β * f z) = β⁻¹ * L₁ z.val + f z := by field_simp
    rw [hsimp] at hz_div
    have hl_eq : l z.val = β⁻¹ * L₁ z.val := by simp [l, smul_eq_mul]
    linarith
  have hy_lt : l y.val + c < -f y + ε := by
    have hy_lt' : L₁ y.val + β * (f y - ε) < u := by
      simpa [hL_decomp] using hLu_lt
    have hy_div := mul_lt_mul_of_pos_left hy_lt' (inv_pos.mpr hβ_pos)
    have hsimp : β⁻¹ * (L₁ y.val + β * (f y - ε)) = β⁻¹ * L₁ y.val + f y - ε := by
      field_simp
      ring
    rw [hsimp] at hy_div
    have hl_eq : l y.val = β⁻¹ * L₁ y.val := by simp [l, smul_eq_mul]
    linarith
  exact (upperConcaveEnvelope_le hmaj y).trans_lt hy_lt

/-- On a compact convex subset `K` of a Hausdorff locally convex real topological vector space,
every continuous convex function `f : C(K, ℝ)` satisfies
`upperConcaveEnvelope K (-f) y = -f y`. -/
theorem upperConcaveEnvelope_neg_eq_neg_of_convex [T2Space E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {f : C(K, ℝ)} (hf_conv : ConvexOnSubtype K f) (y : K) :
    upperConcaveEnvelope K (fun z : K ↦ -f z) y = -f y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hf_bdd : BddBelow (Set.range (f : K → ℝ)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image f.continuous).bddBelow
  exact upperConcaveEnvelope_neg_eq_neg_of_closed_convex hK_conv hK_comp.isClosed hf_conv hf_bdd y

/-- On a compact convex subset `K` of a Hausdorff locally convex real topological vector space,
every continuous concave function `g : C(K, ℝ)` (meaning `-g` is `ConvexOnSubtype K`) coincides
with its upper concave envelope on `K`. -/
theorem upperConcaveEnvelope_eq_of_concave [T2Space E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {g : C(K, ℝ)} (hg_conc : ConvexOnSubtype K (fun z : K ↦ -g z)) (y : K) :
    upperConcaveEnvelope K g y = g y := by
  simpa using upperConcaveEnvelope_neg_eq_neg_of_convex hK_conv hK_comp (f := -g) hg_conc y

end UpperConcaveEnvelopeConcave

/-! ### Section 3: Choquet Convex Dilation Order -/

section MeasureHelpers

private lemma integrable_continuousMap_finiteMeasure {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {K : Set E} [CompactSpace K]
    (μ : FiniteMeasure K) (f : C(K, ℝ)) :
    Integrable f (μ : Measure K) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma real_univ_eq_mass {Ω : Type*} [MeasurableSpace Ω] (μ : FiniteMeasure Ω) :
    (μ : Measure Ω).real Set.univ = (μ.mass : ℝ) := by
  rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

private lemma continuous_integral_continuousMap_arg {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {K : Set E} [CompactSpace K]
    (μ : FiniteMeasure K) :
    Continuous (fun h : C(K, ℝ) ↦ ∫ z : K, h z ∂μ) := by
  refine Metric.continuous_iff.mpr fun h ε hε ↦ ?_
  let C : ℝ := (μ : Measure K).real Set.univ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun h' hh' ↦ ?_⟩
  have hdiff :
      |∫ z : K, h' z ∂μ - ∫ z : K, h z ∂μ| = |∫ z : K, (h' z - h z) ∂μ| := by
    rw [← integral_sub (integrable_continuousMap_finiteMeasure μ h')
      (integrable_continuousMap_finiteMeasure μ h)]
  rw [Real.dist_eq, hdiff]
  have hle1 : |∫ z : K, (h' z - h z) ∂μ| ≤ ∫ z : K, |h' z - h z| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z : K ↦ h' z - h z)
  have hle2 : ∫ z : K, |h' z - h z| ∂μ ≤ ∫ _ : K, dist h' h ∂μ := by
    refine integral_mono
      ((integrable_continuousMap_finiteMeasure μ h').sub
        (integrable_continuousMap_finiteMeasure μ h)).abs
      (integrable_const (dist h' h)) fun z ↦ ?_
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := h') (g := h) z
  have hle3 : ∫ _ : K, dist h' h ∂μ = (μ : Measure K).real Set.univ * dist h' h := by
    rw [integral_const, smul_eq_mul]
  have hC_lt : (μ : Measure K).real Set.univ * dist h' h < C * (ε / C) := by
    have hmul1 : (μ : Measure K).real Set.univ * dist h' h ≤
        (μ : Measure K).real Set.univ * (ε / C) :=
      mul_le_mul_of_nonneg_left hh'.le measureReal_nonneg
    have hmul2 : (μ : Measure K).real Set.univ * (ε / C) < C * (ε / C) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hC_pos)
    exact hmul1.trans_lt hmul2
  rw [mul_div_cancel₀ _ hC_pos.ne'] at hC_lt
  exact (hle1.trans (hle2.trans hle3.le)).trans_lt hC_lt

end MeasureHelpers

section ChoquetOrder

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [MeasurableSpace E]

/-- The Choquet convex dilation order `μ₁ ≤[K] μ₂` on finite Borel measures supported on `K`:
`μ₁` and `μ₂` have equal total mass, equal integrals against every `StrongDual ℝ E`, and satisfy
`∫ y, f y ∂μ₁ ≤ ∫ y, f y ∂μ₂` for every continuous convex function `f : C(K, ℝ)`. -/
def choquetLe (K : Set E) (μ₁ μ₂ : FiniteMeasure K) : Prop :=
  μ₁.mass = μ₂.mass ∧
    (∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ₁ = ∫ y : K, l y.val ∂μ₂) ∧
    (∀ f : C(K, ℝ), ConvexOnSubtype K f → ∫ y : K, f y ∂μ₁ ≤ ∫ y : K, f y ∂μ₂)

/-- Characterization of `Convex.choquetLe`. -/
theorem choquetLe_iff (K : Set E) (μ₁ μ₂ : FiniteMeasure K) :
    choquetLe K μ₁ μ₂ ↔
      μ₁.mass = μ₂.mass ∧
        (∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ₁ = ∫ y : K, l y.val ∂μ₂) ∧
        (∀ f : C(K, ℝ), ConvexOnSubtype K f → ∫ y : K, f y ∂μ₁ ≤ ∫ y : K, f y ∂μ₂) :=
  Iff.rfl

/-- Definitional unfolding of `Convex.choquetLe`. -/
theorem choquetLe_def (K : Set E) (μ₁ μ₂ : FiniteMeasure K) :
    choquetLe K μ₁ μ₂ =
      (μ₁.mass = μ₂.mass ∧
        (∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ₁ = ∫ y : K, l y.val ∂μ₂) ∧
        (∀ f : C(K, ℝ), ConvexOnSubtype K f → ∫ y : K, f y ∂μ₁ ≤ ∫ y : K, f y ∂μ₂)) :=
  propext (choquetLe_iff K μ₁ μ₂)

/-- Reflexivity of `Convex.choquetLe`. -/
theorem choquetLe_refl (K : Set E) (μ : FiniteMeasure K) : choquetLe K μ μ :=
  ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `Convex.choquetLe`. -/
theorem choquetLe_trans (K : Set E) {μ₁ μ₂ μ₃ : FiniteMeasure K}
    (h₁₂ : choquetLe K μ₁ μ₂) (h₂₃ : choquetLe K μ₂ μ₃) :
    choquetLe K μ₁ μ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun l ↦ (h₁₂.2.1 l).trans (h₂₃.2.1 l),
    fun f hf ↦ (h₁₂.2.2 f hf).trans (h₂₃.2.2 f hf)⟩

/-- Total mass equality extracted from `choquetLe`. -/
theorem choquetLe_mass_eq {K : Set E} {μ₁ μ₂ : FiniteMeasure K} (h : choquetLe K μ₁ μ₂) :
    μ₁.mass = μ₂.mass := h.1

/-- Continuous linear barycenter equality extracted from `choquetLe`. -/
theorem choquetLe_integral_strongDual_eq {K : Set E} {μ₁ μ₂ : FiniteMeasure K}
    (h : choquetLe K μ₁ μ₂) (l : StrongDual ℝ E) :
    ∫ y : K, l y.val ∂μ₁ = ∫ y : K, l y.val ∂μ₂ := h.2.1 l

/-- Convex-function integral inequality extracted from `choquetLe`. -/
theorem choquetLe_integral_le_of_convex {K : Set E} {μ₁ μ₂ : FiniteMeasure K}
    (h : choquetLe K μ₁ μ₂) {f : C(K, ℝ)} (hf : ConvexOnSubtype K f) :
    ∫ y : K, f y ∂μ₁ ≤ ∫ y : K, f y ∂μ₂ := h.2.2 f hf

end ChoquetOrder

section ChoquetOrderAmbient

/-- On any subset `K : Set E`, `choquetLe K μ₁ μ₂` holds if and only if
`∫ f ∂μ₁ ≤ ∫ f ∂μ₂` for every continuous `ConvexOnSubtype K` function `f : C(K, ℝ)`. -/
theorem choquetLe_iff_forall_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [MeasurableSpace E]
    (K : Set E) (μ₁ μ₂ : FiniteMeasure K) :
    choquetLe K μ₁ μ₂ ↔
      ∀ f : C(K, ℝ), ConvexOnSubtype K f → ∫ y : K, f y ∂μ₁ ≤ ∫ y : K, f y ∂μ₂ := by
  refine ⟨fun h ↦ h.2.2, fun hconv ↦ ?_⟩
  have hmass : μ₁.mass = μ₂.mass := by
    have h1 := hconv (ContinuousMap.const K 1) (convexOnSubtype_const K 1)
    have hneg1 := hconv (ContinuousMap.const K (-1)) (convexOnSubtype_const K (-1))
    simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one,
      mul_neg] at h1 hneg1
    have hreal : (μ₁ : Measure K).real Set.univ = (μ₂ : Measure K).real Set.univ := by linarith
    exact NNReal.coe_injective (by rw [← real_univ_eq_mass, ← real_univ_eq_mass, hreal])
  refine ⟨hmass, fun l ↦ ?_, hconv⟩
  let lf : C(K, ℝ) := ⟨fun y : K ↦ l y.val, l.continuous.comp continuous_subtypeVal⟩
  have h1 : ∫ y : K, l y.val ∂μ₁ ≤ ∫ y : K, l y.val ∂μ₂ :=
    hconv lf (convexOnSubtype_strongDual K l)
  have h2 : ∫ y : K, (-l) y.val ∂μ₁ ≤ ∫ y : K, (-l) y.val ∂μ₂ :=
    hconv (-lf) (convexOnSubtype_neg_strongDual K l)
  have hn1 : ∫ y : K, (-l) y.val ∂μ₁ = - ∫ y : K, l y.val ∂μ₁ := by
    simpa using integral_neg (fun y : K ↦ l y.val) (μ := (μ₁ : Measure K))
  have hn2 : ∫ y : K, (-l) y.val ∂μ₂ = - ∫ y : K, l y.val ∂μ₂ := by
    simpa using integral_neg (fun y : K ↦ l y.val) (μ := (μ₂ : Measure K))
  linarith

/-- On compact `K` with `[OpensMeasurableSpace E]`, `choquetLe K μ₁ μ₂` is equivalent to testing
only nonnegative continuous convex functions `f : C(K, ℝ)`. -/
theorem choquetLe_iff_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {K : Set E} (hK_comp : IsCompact K) (μ₁ μ₂ : FiniteMeasure K) :
    choquetLe K μ₁ μ₂ ↔
      μ₁.mass = μ₂.mass ∧
        (∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ₁ = ∫ y : K, l y.val ∂μ₂) ∧
        (∀ f : C(K, ℝ), (∀ y : K, 0 ≤ f y) → ConvexOnSubtype K f →
          ∫ y : K, f y ∂μ₁ ≤ ∫ y : K, f y ∂μ₂) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun f _ hf ↦ h.2.2 f hf⟩, fun ⟨hmass, hlin, hnn⟩ ↦
    ⟨hmass, hlin, fun f hf ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := (isCompact_univ.image f.continuous).bddBelow
  let g : C(K, ℝ) := f - ContinuousMap.const K m
  have hg_nonneg : ∀ y : K, 0 ≤ g y := fun y ↦ sub_nonneg.mpr (hm ⟨y, mem_univ y, rfl⟩)
  have hg_conv : ConvexOnSubtype K g := hf.add (convexOnSubtype_const K (-m))
  have hle : ∫ y : K, g y ∂μ₁ ≤ ∫ y : K, g y ∂μ₂ := hnn g hg_nonneg hg_conv
  have hsub1 : ∫ y : K, g y ∂μ₁ = (∫ y : K, f y ∂μ₁) - (μ₁ : Measure K).real Set.univ * m := by
    change ∫ y : K, (f y - m) ∂μ₁ = _
    rw [integral_sub (integrable_continuousMap_finiteMeasure μ₁ f) (integrable_const m),
      integral_const, smul_eq_mul]
  have hsub2 : ∫ y : K, g y ∂μ₂ = (∫ y : K, f y ∂μ₂) - (μ₂ : Measure K).real Set.univ * m := by
    change ∫ y : K, (f y - m) ∂μ₂ = _
    rw [integral_sub (integrable_continuousMap_finiteMeasure μ₂ f) (integrable_const m),
      integral_const, smul_eq_mul]
  have hreal : (μ₁ : Measure K).real Set.univ = (μ₂ : Measure K).real Set.univ := by
    rw [real_univ_eq_mass, real_univ_eq_mass, hmass]
  have hm_eq : (μ₁ : Measure K).real Set.univ * m = (μ₂ : Measure K).real Set.univ * m := by
    rw [hreal]
  linarith

/-- Antisymmetry of `Convex.choquetLe` via the lattice form of Stone--Weierstrass on `C(K, ℝ)`,
assuming `[HasOuterApproxClosed K]` (which holds automatically whenever `[T2Space E]`,
`hK_comp : IsCompact K`, and `[SecondCountableTopology K]`). -/
theorem choquetLe_antisymm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T1Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_comp : IsCompact K) [HasOuterApproxClosed K]
    {μ₁ μ₂ : FiniteMeasure K} (h₁₂ : choquetLe K μ₁ μ₂) (h₂₁ : choquetLe K μ₂ μ₁) :
    μ₁ = μ₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let L : Set C(K, ℝ) :=
    { h : C(K, ℝ) | ∃ f g : C(K, ℝ), ConvexOnSubtype K f ∧ ConvexOnSubtype K g ∧ h = f - g }
  have hL_nonempty : L.Nonempty :=
    ⟨0, 0, 0, convexOnSubtype_const K 0, convexOnSubtype_const K 0, by simp⟩
  have hL_sup : ∀ h₁ ∈ L, ∀ h₂ ∈ L, h₁ ⊔ h₂ ∈ L := by
    rintro h₁ ⟨f₁, g₁, hf₁, hg₁, rfl⟩ h₂ ⟨f₂, g₂, hf₂, hg₂, rfl⟩
    refine ⟨(f₁ + g₂) ⊔ (f₂ + g₁), g₁ + g₂,
      (hf₁.add hg₂).sup (hf₂.add hg₁), hg₁.add hg₂, ?_⟩
    ext z
    change (f₁ z - g₁ z) ⊔ (f₂ z - g₂ z) = ((f₁ z + g₂ z) ⊔ (f₂ z + g₁ z)) - (g₁ z + g₂ z)
    rcases le_total (f₁ z - g₁ z) (f₂ z - g₂ z) with h | h
    · have h' : f₁ z + g₂ z ≤ f₂ z + g₁ z := by linarith
      rw [sup_eq_right.mpr h, sup_eq_right.mpr h']
      ring
    · have h' : f₂ z + g₁ z ≤ f₁ z + g₂ z := by linarith
      rw [sup_eq_left.mpr h, sup_eq_left.mpr h']
      ring
  have hL_inf : ∀ h₁ ∈ L, ∀ h₂ ∈ L, h₁ ⊓ h₂ ∈ L := by
    rintro h₁ ⟨f₁, g₁, hf₁, hg₁, rfl⟩ h₂ ⟨f₂, g₂, hf₂, hg₂, rfl⟩
    refine ⟨f₁ + f₂, (f₁ + g₂) ⊔ (f₂ + g₁),
      hf₁.add hf₂, (hf₁.add hg₂).sup (hf₂.add hg₁), ?_⟩
    ext z
    change (f₁ z - g₁ z) ⊓ (f₂ z - g₂ z) = (f₁ z + f₂ z) - ((f₁ z + g₂ z) ⊔ (f₂ z + g₁ z))
    rcases le_total (f₁ z - g₁ z) (f₂ z - g₂ z) with h | h
    · have h' : f₁ z + g₂ z ≤ f₂ z + g₁ z := by linarith
      rw [inf_eq_left.mpr h, sup_eq_right.mpr h']
      ring
    · have h' : f₂ z + g₁ z ≤ f₁ z + g₂ z := by linarith
      rw [inf_eq_right.mpr h, sup_eq_left.mpr h']
      ring
  have hL_sep : L.SeparatesPointsStrongly := by
    intro h x y
    by_cases hxy : x = y
    · subst hxy
      refine ⟨ContinuousMap.const K (h x), ⟨ContinuousMap.const K (h x), 0,
        convexOnSubtype_const K (h x), convexOnSubtype_const K 0, (sub_zero _).symm⟩, rfl, rfl⟩
    · have hne : x.val ≠ y.val := fun heq ↦ hxy (Subtype.ext heq)
      obtain ⟨l, hlt⟩ := geometric_hahn_banach_point_point hne
      have hden : l y.val - l x.val ≠ 0 := sub_ne_zero.mpr hlt.ne'
      let a : ℝ := (h y - h x) / (l y.val - l x.val)
      let b : ℝ := h x - a * l x.val
      let φ : C(K, ℝ) :=
        ⟨fun z : K ↦ a * l z.val + b,
          (continuous_const.mul (l.continuous.comp continuous_subtypeVal)).add continuous_const⟩
      have hφ_conv : ConvexOnSubtype K φ :=
        (convexOnSubtype_smul_strongDual K a l).add (convexOnSubtype_const K b)
      refine ⟨φ, ⟨φ, 0, hφ_conv, convexOnSubtype_const K 0, (sub_zero _).symm⟩, ?_, ?_⟩
      · change a * l x.val + (h x - a * l x.val) = h x
        ring
      · change a * l y.val + (h x - a * l x.val) = h y
        calc
          a * l y.val + (h x - a * l x.val) = a * (l y.val - l x.val) + h x := by ring
          _ = (h y - h x) + h x := by rw [div_mul_cancel₀ _ hden]
          _ = h y := by ring
  have hclosure : closure L = ⊤ :=
    ContinuousMap.sublattice_closure_eq_top L hL_nonempty hL_inf hL_sup hL_sep
  have hint_L : ∀ h ∈ L, ∫ z : K, h z ∂μ₁ = ∫ z : K, h z ∂μ₂ := by
    rintro h ⟨f, g, hf, hg, rfl⟩
    have hf_eq : ∫ z : K, f z ∂μ₁ = ∫ z : K, f z ∂μ₂ :=
      le_antisymm (h₁₂.2.2 f hf) (h₂₁.2.2 f hf)
    have hg_eq : ∫ z : K, g z ∂μ₁ = ∫ z : K, g z ∂μ₂ :=
      le_antisymm (h₁₂.2.2 g hg) (h₂₁.2.2 g hg)
    rw [FunLike.coe_sub, Pi.sub_def]
    rw [integral_sub (integrable_continuousMap_finiteMeasure μ₁ f)
        (integrable_continuousMap_finiteMeasure μ₁ g),
      integral_sub (integrable_continuousMap_finiteMeasure μ₂ f)
        (integrable_continuousMap_finiteMeasure μ₂ g),
      hf_eq, hg_eq]
  have hclosed_eq :
      IsClosed { h : C(K, ℝ) | ∫ z : K, h z ∂μ₁ = ∫ z : K, h z ∂μ₂ } :=
    isClosed_eq (continuous_integral_continuousMap_arg μ₁)
      (continuous_integral_continuousMap_arg μ₂)
  have hall_eq : ∀ h : C(K, ℝ), ∫ z : K, h z ∂μ₁ = ∫ z : K, h z ∂μ₂ := by
    have hcl := closure_minimal (show L ⊆ { h : C(K, ℝ) | ∫ z : K, h z ∂μ₁ = ∫ z : K, h z ∂μ₂ }
      from hint_L) hclosed_eq
    rw [hclosure] at hcl
    exact fun h ↦ hcl trivial
  exact FiniteMeasure.ext_of_forall_integral_eq fun f ↦ hall_eq f.toContinuousMap

/-- Antisymmetry of `Convex.choquetLe` under `[T2Space E]` and `[SecondCountableTopology K]`. -/
theorem choquetLe_antisymm_of_secondCountable {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_comp : IsCompact K) [SecondCountableTopology K]
    {μ₁ μ₂ : FiniteMeasure K} (h₁₂ : choquetLe K μ₁ μ₂) (h₂₁ : choquetLe K μ₂ μ₁) :
    μ₁ = μ₂ :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  choquetLe_antisymm hK_comp h₁₂ h₂₁

end ChoquetOrderAmbient

/-! ### Section 4: Inductive-Chain Lemma and Zorn Maximality -/

section ChainAndZorn

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Choquet's Inductive-Chain Lemma**: on a compact subset `K` of a Hausdorff space `E`, every
nonempty `choquetLe K`-chain of finite Borel measures on `K` has a `choquetLe K`-upper bound. -/
theorem exists_isUpperBound_chain_choquetLe {K : Set E} (hK_comp : IsCompact K)
    (c : Set (FiniteMeasure K)) (hc_chain : IsChain (choquetLe K) c) (hc_ne : c.Nonempty) :
    ∃ ν : FiniteMeasure K, ∀ μ ∈ c, choquetLe K μ ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨μ₀, hμ₀⟩ := hc_ne
  let S : Set (FiniteMeasure K) := { ν : FiniteMeasure K | ν.mass = μ₀.mass }
  have hS_comp : IsCompact S := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace K μ₀.mass
  let F : c → Set (FiniteMeasure K) := fun μ ↦ { ν : FiniteMeasure K | choquetLe K μ.val ν }
  have hF_closed : ∀ μ : c, IsClosed (F μ) := fun μ ↦ by
    have hmass_cl : IsClosed { ν : FiniteMeasure K | μ.val.mass = ν.mass } :=
      isClosed_eq continuous_const (by fun_prop)
    have hlin_cl :
        IsClosed (⋂ l : StrongDual ℝ E,
          { ν : FiniteMeasure K | ∫ y : K, l y.val ∂μ.val = ∫ y : K, l y.val ∂ν }) := by
      refine isClosed_iInter fun l ↦ ?_
      let lf : C(K, ℝ) := ⟨fun y : K ↦ l y.val, l.continuous.comp continuous_subtypeVal⟩
      exact isClosed_eq continuous_const (FiniteMeasure.continuous_integral_of_compactSpace lf)
    have hconv_cl :
        IsClosed (⋂ f : { f : C(K, ℝ) // ConvexOnSubtype K f },
          { ν : FiniteMeasure K | ∫ y : K, f.val y ∂μ.val ≤ ∫ y : K, f.val y ∂ν }) :=
      isClosed_iInter fun f ↦
        isClosed_le continuous_const (FiniteMeasure.continuous_integral_of_compactSpace f.val)
    have hFeq : F μ = { ν : FiniteMeasure K | μ.val.mass = ν.mass } ∩
        (⋂ l : StrongDual ℝ E,
          { ν : FiniteMeasure K | ∫ y : K, l y.val ∂μ.val = ∫ y : K, l y.val ∂ν }) ∩
        (⋂ f : { f : C(K, ℝ) // ConvexOnSubtype K f },
          { ν : FiniteMeasure K | ∫ y : K, f.val y ∂μ.val ≤ ∫ y : K, f.val y ∂ν }) := by
      ext ν
      simp only [F, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall, choquetLe_iff]
      tauto
    rw [hFeq]
    exact (hmass_cl.inter hlin_cl).inter hconv_cl
  have hF_dir : Directed (· ⊇ ·) F := by
    intro μ₁ μ₂
    by_cases h12 : μ₁.val = μ₂.val
    · refine ⟨μ₁, Subset.rfl, fun ν hν ↦ by simpa [F, h12] using hν⟩
    · rcases hc_chain μ₁.property μ₂.property h12 with hle | hle
      · exact ⟨μ₂, fun ν hν ↦ choquetLe_trans K hle hν, Subset.rfl⟩
      · exact ⟨μ₁, Subset.rfl, fun ν hν ↦ choquetLe_trans K hle hν⟩
  have hnonempty_c : Nonempty c := ⟨⟨μ₀, hμ₀⟩⟩
  have hnot_disj : ¬ Disjoint S (⋂ μ : c, F μ) := by
    intro hdisj
    obtain ⟨μ, hμ_disj⟩ := hS_comp.elim_directed_family_closed F hF_closed hdisj hF_dir
    have hμ_mass : μ.val.mass = μ₀.mass := by
      by_cases heq : μ.val = μ₀
      · rw [heq]
      · rcases hc_chain μ.property hμ₀ heq with h | h
        · exact h.1
        · exact h.1.symm
    exact (Set.disjoint_left.mp hμ_disj hμ_mass) (choquetLe_refl K μ.val)
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨ν, -, hν_mem⟩ := hnot_disj
  exact ⟨ν, fun μ hμ ↦ Set.mem_iInter.mp hν_mem ⟨μ, hμ⟩⟩

/-- **Existence of Maximal Choquet Dominators**: on a compact subset `K` of a Hausdorff space `E`,
every finite Borel measure `μ₀ : FiniteMeasure K` is dominated in `choquetLe K` by a measure `m`
maximal up to `choquetLe K`-equivalence (`∀ ν, choquetLe K m ν → choquetLe K ν m`). -/
theorem exists_maximal_choquetLe {K : Set E} (hK_comp : IsCompact K) (μ₀ : FiniteMeasure K) :
    ∃ m : FiniteMeasure K,
      choquetLe K μ₀ m ∧ ∀ ν : FiniteMeasure K, choquetLe K m ν → choquetLe K ν m := by
  let p : Preorder (FiniteMeasure K) :=
    { le := choquetLe K
      le_refl := choquetLe_refl K
      le_trans := fun _ _ _ ↦ choquetLe_trans K }
  exact @zorn_le_nonempty_Ici₀ (FiniteMeasure K) p μ₀
    (fun c _ hc y hy ↦ exists_isUpperBound_chain_choquetLe hK_comp c hc ⟨y, hy⟩)
    μ₀ (choquetLe_refl K μ₀)

/-- Under additional local convexity and `[HasOuterApproxClosed K]` (or
`[SecondCountableTopology K]`), every `μ₀ : FiniteMeasure K` is dominated by a
`choquetLe K`-maximal measure `m` satisfying `∀ ν, choquetLe K m ν → ν = m`. -/
theorem exists_maximal_eq_choquetLe [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {K : Set E} (hK_comp : IsCompact K) [HasOuterApproxClosed K]
    (μ₀ : FiniteMeasure K) :
    ∃ m : FiniteMeasure K,
      choquetLe K μ₀ m ∧ ∀ ν : FiniteMeasure K, choquetLe K m ν → ν = m := by
  obtain ⟨m, hμm, hm_max⟩ := exists_maximal_choquetLe hK_comp μ₀
  exact ⟨m, hμm, fun ν hν ↦ choquetLe_antisymm hK_comp (hm_max ν hν) hν⟩

end ChainAndZorn

/-! ### Section 5: Choquet's Maximality Theorem -/

section MaximalityTheorem

private noncomputable def choquetOrderEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (u : ℕ → StrongDual ℝ E) (x : E) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (u n x) ^ 2

private lemma summable_choquetOrderEnergy_weight :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [h]
  exact summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_choquetOrderEnergy_weight :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [h, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma summable_choquetOrderEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) {x : E} (hx : x ∈ K) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (u n x) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    summable_choquetOrderEnergy_weight
  have hsq : (u n x) ^ 2 ≤ 1 := by
    have h1 := hu_bound n x hx
    nlinarith [abs_nonneg (u n x), sq_abs (u n x)]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

private lemma choquetOrderEnergy_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) {x : E} (hx : x ∈ K) :
    0 ≤ choquetOrderEnergy u x ∧ choquetOrderEnergy u x ≤ 1 := by
  have hsum := summable_choquetOrderEnergy hu_bound hx
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  calc
    choquetOrderEnergy u x ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
      refine hsum.tsum_le_tsum (fun n ↦ ?_) summable_choquetOrderEnergy_weight
      have hsq : (u n x) ^ 2 ≤ 1 := by
        have h1 := hu_bound n x hx
        nlinarith [abs_nonneg (u n x), sq_abs (u n x)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
    _ = 1 := tsum_choquetOrderEnergy_weight

private lemma continuousOn_choquetOrderEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1) :
    ContinuousOn (choquetOrderEnergy u) K := by
  refine continuousOn_tsum (fun n ↦ ?_) summable_choquetOrderEnergy_weight fun n x hx ↦ ?_
  · exact (continuous_const.mul ((u n).continuous.pow 2)).continuousOn
  · have hsq : (u n x) ^ 2 ≤ 1 := by
      have h1 := hu_bound n x hx
      nlinarith [abs_nonneg (u n x), sq_abs (u n x)]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

private lemma strictConvexOn_choquetOrderEnergy {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK_conv : Convex ℝ K) {u : ℕ → StrongDual ℝ E}
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1)
    (hu_sep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ n : ℕ, u n x ≠ u n y) :
    StrictConvexOn ℝ K (choquetOrderEnergy u) := by
  refine ⟨hK_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconv_mem : a • x + b • y ∈ K := hK_conv hx hy ha.le hb.le hab
  have hsx := summable_choquetOrderEnergy hu_bound hx
  have hsy := summable_choquetOrderEnergy hu_bound hy
  have hsz := summable_choquetOrderEnergy hu_bound hconv_mem
  have hlin_sum := (hsx.mul_left a).add (hsy.mul_left b)
  have hdiff_sum := hlin_sum.sub hsz
  have hdiff_eq :
      a * choquetOrderEnergy u x + b * choquetOrderEnergy u y -
          choquetOrderEnergy u (a • x + b • y) =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (a * b * (u n x - u n y) ^ 2) := by
    rw [choquetOrderEnergy, choquetOrderEnergy, choquetOrderEnergy, ← hsx.tsum_mul_left,
      ← hsy.tsum_mul_left, ← (hsx.mul_left a).tsum_add (hsy.mul_left b),
      ← hlin_sum.tsum_sub hsz]
    congr 1
    ext n
    have hb_eq : b = 1 - a := by linarith
    simp only [map_add, map_smul, smul_eq_mul]
    rw [hb_eq]
    ring
  obtain ⟨k, hk⟩ := hu_sep x hx y hy hxy
  have hpos : 0 < ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (a * b * (u n x - u n y) ^ 2) := by
    have hsum_diff :
        Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (a * b * (u n x - u n y) ^ 2) := by
      refine Summable.congr hdiff_sum fun n ↦ ?_
      have hb_eq : b = 1 - a := by linarith
      simp only [map_add, map_smul, smul_eq_mul]
      rw [hb_eq]
      ring
    refine hsum_diff.tsum_pos (fun _ ↦ by positivity) k ?_
    have hsq : 0 < (u k x - u k y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk)
    positivity
  simp only [smul_eq_mul]
  linarith

private lemma exists_choquetLe_with_upperEnvelope_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (ν : FiniteMeasure K) (g₀ : C(K, ℝ)) :
    ∃ μ : FiniteMeasure K,
      choquetLe K ν μ ∧
      ∫ z : K, g₀ z ∂μ = ∫ z : K, upperConcaveEnvelope K g₀ z ∂ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hg_bdd : ∀ g : C(K, ℝ), BddAbove (Set.range (g : K → ℝ)) := fun g ↦ by
    simpa only [Set.image_univ] using (isCompact_univ.image g.continuous).bddAbove
  have hg_env_int : ∀ g : C(K, ℝ), Integrable (upperConcaveEnvelope K g) (ν : Measure K) := by
    intro g
    obtain ⟨m, hm⟩ := (isCompact_univ.image g.continuous).bddBelow
    obtain ⟨M, hM⟩ := (isCompact_univ.image g.continuous).bddAbove
    have hmeas : Measurable (upperConcaveEnvelope K g) :=
      (upperSemicontinuous_upperConcaveEnvelope (hg_bdd g)).measurable
    refine Integrable.of_mem_Icc m M hmeas.aemeasurable (Eventually.of_forall fun z ↦ ⟨?_, ?_⟩)
    · exact (hm ⟨z, mem_univ z, rfl⟩).trans (le_upperConcaveEnvelope (hg_bdd g) z)
    · exact upperConcaveEnvelope_le_const (fun w ↦ hM ⟨w, mem_univ w, rfl⟩) z
  let p : C(K, ℝ) → ℝ := fun g ↦ ∫ z : K, upperConcaveEnvelope K g z ∂ν
  have h_le_p : ∀ g : C(K, ℝ), (∫ z : K, g z ∂ν) ≤ p g := fun g ↦
    integral_mono (integrable_continuousMap_finiteMeasure ν g) (hg_env_int g)
      fun z ↦ le_upperConcaveEnvelope (hg_bdd g) z
  have hp_hom : ∀ t : ℝ, 0 < t → ∀ g : C(K, ℝ), p (t • g) = t * p g := fun t ht g ↦ by
    have heq : (upperConcaveEnvelope K (t • g : C(K, ℝ))) =
        fun z ↦ t * upperConcaveEnvelope K g z :=
      funext fun z ↦ upperConcaveEnvelope_pos_smul ht z
    change ∫ z : K, upperConcaveEnvelope K (t • g : C(K, ℝ)) z ∂ν = _
    rw [heq, integral_const_mul]
  have hp_add : ∀ g₁ g₂ : C(K, ℝ), p (g₁ + g₂) ≤ p g₁ + p g₂ := fun g₁ g₂ ↦ by
    have hle : ∀ z : K, upperConcaveEnvelope K (g₁ + g₂ : C(K, ℝ)) z ≤
        upperConcaveEnvelope K g₁ z + upperConcaveEnvelope K g₂ z := fun z ↦
      upperConcaveEnvelope_add_le (hg_bdd g₁) (hg_bdd g₂) z
    have hmono := integral_mono (hg_env_int (g₁ + g₂)) ((hg_env_int g₁).add (hg_env_int g₂)) hle
    simpa [p, integral_add (hg_env_int g₁) (hg_env_int g₂)] using hmono
  have hp_const : ∀ c : ℝ, p (ContinuousMap.const K c) = c * (ν : Measure K).real Set.univ := by
    intro c
    change ∫ z : K, upperConcaveEnvelope K (Function.const K c) z ∂ν = _
    simp_rw [upperConcaveEnvelope_const]
    simp [mul_comm]
  have hp0 : p 0 = 0 := by
    rw [show (0 : C(K, ℝ)) = ContinuousMap.const K 0 from rfl, hp_const 0, zero_mul]
  let f₀ : C(K, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' g₀ (p g₀) fun c hc ↦ by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hg₀0 : g₀ = 0 := by
        ext z
        simpa [smul_eq_mul, hc0] using congrArg (fun g : C(K, ℝ) ↦ g z) hc
      simp [hg₀0, hp0]
  have hf₀_le : ∀ g : f₀.domain, f₀ g ≤ p g.val := by
    rintro ⟨g, hg⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hg
    have hgt : g = t • g₀ := ht.symm
    subst hgt
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul, RingHom.id_apply]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h1 : t * p g₀ ≤ t * ∫ z : K, g₀ z ∂ν :=
        mul_le_mul_of_nonpos_left (h_le_p g₀) ht_neg.le
      have h2 : (∫ z : K, (t • g₀ : C(K, ℝ)) z ∂ν) ≤ p (t • g₀) := h_le_p (t • g₀)
      have h3 : (∫ z : K, (t • g₀ : C(K, ℝ)) z ∂ν) = t * ∫ z : K, g₀ z ∂ν := by
        simpa using integral_const_mul t (fun z : K ↦ g₀ z) (μ := (ν : Measure K))
      linarith
    · simp [hp0]
    · simp only [hp_hom t ht_pos g₀, le_refl]
  obtain ⟨Λ, hΛ_eq, hΛ_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add hf₀_le
  have hΛ_g₀ : Λ g₀ = p g₀ := by
    have h := hΛ_eq ⟨g₀, Submodule.mem_span_singleton_self g₀⟩
    rw [h]
    exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  have hΛ_nonneg : ∀ g : C(K, ℝ), 0 ≤ g → 0 ≤ Λ g := by
    intro g hg
    have hneg_le : p (-g) ≤ 0 := by
      have hconst : ∀ z : K, upperConcaveEnvelope K ((-g : C(K, ℝ)) : K → ℝ) z ≤ 0 := fun z ↦
        upperConcaveEnvelope_le_const (fun w ↦ by simpa using hg w) z
      exact (integral_mono (hg_env_int (-g)) (integrable_const 0) hconst).trans (by simp)
    have h1 : -Λ g ≤ p (-g) := by simpa using hΛ_le (-g)
    linarith
  let Λ_lin : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ Λ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ by
        have h : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap :=
          ContinuousMap.ext fun _ ↦ rfl
        rw [h, Λ.map_add]
      map_smul' := fun r g ↦ by
        have h : (r • g).toContinuousMap = r • g.toContinuousMap :=
          ContinuousMap.ext fun _ ↦ rfl
        rw [h, Λ.map_smul]
        simp }
  let Λ_c : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λ_lin fun g hg ↦ hΛ_nonneg g.toContinuousMap hg
  let μMeasure : Measure K := RealRMK.rieszMeasure Λ_c
  let μ : FiniteMeasure K := ⟨μMeasure, inferInstance⟩
  have hΛ_int : ∀ g : C(K, ℝ), ∫ z : K, g z ∂μ = Λ g := fun g ↦ by
    let g_cc : C_c(K, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv g
    change ∫ z : K, g_cc z ∂μMeasure = Λ_c g_cc
    exact RealRMK.integral_rieszMeasure Λ_c g_cc
  have hΛ_one : Λ 1 = (ν : Measure K).real Set.univ := by
    have hle1 : Λ 1 ≤ (ν : Measure K).real Set.univ :=
      (hΛ_le 1).trans (by rw [show (1 : C(K, ℝ)) = ContinuousMap.const K 1 from rfl,
        hp_const 1, one_mul])
    have hle2 : Λ (-1) ≤ -(ν : Measure K).real Set.univ :=
      (hΛ_le (-1)).trans (by rw [show (-1 : C(K, ℝ)) = ContinuousMap.const K (-1) from rfl,
        hp_const (-1), neg_one_mul])
    rw [map_neg] at hle2
    linarith
  have hmass : ν.mass = μ.mass := by
    have hint1 : ∫ _ : K, (1 : ℝ) ∂μ = Λ 1 := hΛ_int 1
    rw [integral_const, smul_eq_mul, mul_one, hΛ_one] at hint1
    exact NNReal.coe_injective (by rw [← real_univ_eq_mass, ← real_univ_eq_mass, hint1])
  have hlin : ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂ν = ∫ y : K, l y.val ∂μ := by
    intro l
    let gl : C(K, ℝ) := ⟨fun y : K ↦ l y.val, l.continuous.comp continuous_subtypeVal⟩
    have hgl_env : upperConcaveEnvelope K (gl : K → ℝ) = fun y : K ↦ l y.val := funext fun y ↦
      upperConcaveEnvelope_strongDual K l y
    have hneg_gl_env :
        upperConcaveEnvelope K ((-gl : C(K, ℝ)) : K → ℝ) = fun y : K ↦ (-l) y.val := by
      ext y
      have heq : ((-gl : C(K, ℝ)) : K → ℝ) = ((-l) ∘ Subtype.val : K → ℝ) := rfl
      rw [heq, upperConcaveEnvelope_strongDual]
    have h1 : Λ gl ≤ ∫ y : K, l y.val ∂ν := (hΛ_le gl).trans_eq (by simp only [p, hgl_env])
    have h2 : Λ (-gl) ≤ ∫ y : K, (-l) y.val ∂ν :=
      (hΛ_le (-gl)).trans_eq (by simp only [p, hneg_gl_env])
    have hneg_int : ∫ y : K, (-l) y.val ∂ν = - ∫ y : K, l y.val ∂ν := by
      simpa using integral_neg (fun y : K ↦ l y.val) (μ := (ν : Measure K))
    rw [map_neg, hneg_int] at h2
    have hΛ_gl : Λ gl = ∫ y : K, l y.val ∂ν := by linarith
    exact hΛ_gl.symm.trans (hΛ_int gl).symm
  have hconv : ∀ f : C(K, ℝ), ConvexOnSubtype K f → ∫ y : K, f y ∂ν ≤ ∫ y : K, f y ∂μ := by
    intro f hf
    have hneg : (⇑(-f : C(K, ℝ)) : K → ℝ) = fun z : K ↦ -f z := rfl
    have henv : ∀ z : K, upperConcaveEnvelope K (⇑(-f : C(K, ℝ))) z = -f z := fun z ↦ by
      rw [hneg]
      exact upperConcaveEnvelope_neg_eq_neg_of_convex hK_conv hK_comp hf z
    have hle : Λ (-f) ≤ p (-f) := hΛ_le (-f)
    have hp_eq : p (-f) = - ∫ z : K, f z ∂ν := by
      change ∫ z : K, upperConcaveEnvelope K (⇑(-f : C(K, ℝ))) z ∂ν = _
      simp_rw [henv]
      exact integral_neg (fun z : K ↦ f z)
    have hΛ_neg : Λ (-f) = - ∫ z : K, f z ∂μ := by rw [map_neg, ← hΛ_int f]
    linarith
  exact ⟨μ, ⟨hmass, hlin, hconv⟩, (hΛ_int g₀).trans hΛ_g₀⟩

/-- **Choquet's Maximality Theorem (Complement-Zero Form)**: on a compact convex subset `K` with
second-countable subspace topology in a Hausdorff locally convex space, any `choquetLe K`-maximal
finite Borel measure `ν : FiniteMeasure K` assigns zero measure to the complement of
`Subtype.val ⁻¹' K.extremePoints ℝ`. -/
theorem maximal_choquetLe_measure_extremePoints_compl_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) [SecondCountableTopology K]
    {ν : FiniteMeasure K} (hν_max : ∀ μ : FiniteMeasure K, choquetLe K ν μ → choquetLe K μ ν) :
    (ν : Measure K) ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ)ᶜ = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨u, hu_bound, hu_sep⟩ := exists_separating_strongDual_seq hK_comp
  let Φ : E → ℝ := choquetOrderEnergy u
  let ΦK : C(K, ℝ) :=
    ⟨fun y : K ↦ Φ y.val, continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_choquetOrderEnergy hu_bound)⟩
  have hΦ_bdd : BddAbove (Set.range (ΦK : K → ℝ)) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact (choquetOrderEnergy_bounds hu_bound y.property).2⟩
  obtain ⟨μ, hνμ, hμ_eq⟩ := exists_choquetLe_with_upperEnvelope_eq hK_conv hK_comp ν ΦK
  have hμν : choquetLe K μ ν := hν_max μ hνμ
  have hstrict : StrictConvexOn ℝ K Φ := strictConvexOn_choquetOrderEnergy hK_conv hu_bound hu_sep
  have hΦK_conv : ConvexOnSubtype K ΦK := ConvexOnSubtype.of_convexOn hstrict.convexOn
  have hμ_le_ν : ∫ z : K, ΦK z ∂μ ≤ ∫ z : K, ΦK z ∂ν := hμν.2.2 ΦK hΦK_conv
  let Φhat : K → ℝ := upperConcaveEnvelope K ΦK
  have hΦK_int : Integrable ΦK (ν : Measure K) := integrable_continuousMap_finiteMeasure ν ΦK
  have hΦhat_int : Integrable Φhat (ν : Measure K) := by
    have hmeas : Measurable Φhat :=
      (upperSemicontinuous_upperConcaveEnvelope hΦ_bdd).measurable
    refine Integrable.of_mem_Icc 0 1 hmeas.aemeasurable (Eventually.of_forall fun z ↦ ⟨?_, ?_⟩)
    · exact (choquetOrderEnergy_bounds hu_bound z.property).1.trans
        (le_upperConcaveEnvelope hΦ_bdd z)
    · exact upperConcaveEnvelope_le_const
        (fun w ↦ (choquetOrderEnergy_bounds hu_bound w.property).2) z
  have hν_le_Φhat : ∫ z : K, ΦK z ∂ν ≤ ∫ z : K, Φhat z ∂ν :=
    integral_mono hΦK_int hΦhat_int fun z ↦ le_upperConcaveEnvelope hΦ_bdd z
  have hΦhat_le_ν : ∫ z : K, Φhat z ∂ν ≤ ∫ z : K, ΦK z ∂ν := hμ_eq.symm.trans_le hμ_le_ν
  have hae_eq : ΦK =ᵐ[(ν : Measure K)] Φhat := by
    have hdiff_int : ∫ z : K, (Φhat z - ΦK z) ∂ν = 0 := by
      rw [integral_sub hΦhat_int hΦK_int]
      linarith
    have hdiff_nonneg : ∀ z : K, 0 ≤ Φhat z - ΦK z := fun z ↦
      sub_nonneg.mpr (le_upperConcaveEnvelope hΦ_bdd z)
    have hzero :=
      (integral_eq_zero_iff_of_nonneg hdiff_nonneg (hΦhat_int.sub hΦK_int)).mp hdiff_int
    filter_upwards [hzero] with z hz
    exact (sub_eq_zero.mp hz).symm
  have hcoin_sub : ∀ z : K, ΦK z = Φhat z → z.val ∈ K.extremePoints ℝ := by
    intro z hzeq
    refine mem_extremePoints_iff_left.mpr
      ⟨z.property, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    by_contra hx₁z
    have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hx₁z (by rw [← hmix, h, ← add_smul, hab, one_smul])
    have hslt : Φ z.val < a * Φ x₁ + b * Φ x₂ := by
      simpa only [← hmix, smul_eq_mul] using hstrict.2 hx₁ hx₂ hx₁₂ ha hb hab
    have h1 : Φ x₁ ≤ Φhat ⟨x₁, hx₁⟩ := le_upperConcaveEnvelope hΦ_bdd ⟨x₁, hx₁⟩
    have h2 : Φ x₂ ≤ Φhat ⟨x₂, hx₂⟩ := le_upperConcaveEnvelope hΦ_bdd ⟨x₂, hx₂⟩
    have hconc := upperConcaveEnvelope_concave hK_conv hΦ_bdd ha.le hb.le hab
      (y₁ := ⟨x₁, hx₁⟩) (y₂ := ⟨x₂, hx₂⟩)
    have hz_mk : (⟨a • x₁ + b • x₂, hK_conv hx₁ hx₂ ha.le hb.le hab⟩ : K) = z := Subtype.ext hmix
    rw [hz_mk] at hconc
    have hΦ_lt : ΦK z < Φhat z := by
      calc
        ΦK z = Φ z.val := rfl
        _ < a * Φ x₁ + b * Φ x₂ := hslt
        _ ≤ a * Φhat ⟨x₁, hx₁⟩ + b * Φhat ⟨x₂, hx₂⟩ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha.le) (mul_le_mul_of_nonneg_left h2 hb.le)
        _ ≤ Φhat z := hconc
    linarith
  have hae_ext : ∀ᵐ z ∂(ν : Measure K), z ∈ (Subtype.val : K → E) ⁻¹' K.extremePoints ℝ := by
    filter_upwards [hae_eq] with z hz
    exact hcoin_sub z hz
  exact ae_iff.mp hae_ext

/-- **Choquet's Maximality Theorem (Full-Measure Form)**: under the hypotheses of
`Convex.maximal_choquetLe_measure_extremePoints_compl_eq_zero`, the `Gδ` locus
`Subtype.val ⁻¹' K.extremePoints ℝ` has full measure `(ν : Measure K) Set.univ`. -/
theorem maximal_choquetLe_measure_extremePoints_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) [SecondCountableTopology K]
    {ν : FiniteMeasure K} (hν_max : ∀ μ : FiniteMeasure K, choquetLe K ν μ → choquetLe K μ ν) :
    (ν : Measure K) ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) = (ν : Measure K) Set.univ := by
  have hGδ : IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) :=
    hK_conv.isGδ_preimage_extremePoints hK_comp
  have hcompl : (ν : Measure K) ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ)ᶜ = 0 :=
    maximal_choquetLe_measure_extremePoints_compl_eq_zero hK_conv hK_comp hν_max
  have hadd := measure_add_measure_compl (μ := (ν : Measure K)) hGδ.measurableSet
  rw [hcompl, add_zero] at hadd
  exact hadd

/-- **Combined Choquet Domination and Extreme-Point Concentration**: every finite Borel measure
`μ₀ : FiniteMeasure K` on a second-countable compact convex subset `K` of a Hausdorff locally
convex real topological vector space is dominated in `choquetLe K` by a unique-equivalence
maximal measure `ν : FiniteMeasure K` (`∀ μ, choquetLe K ν μ → μ = ν`) concentrated on the `Gδ`
extreme-point locus `Subtype.val ⁻¹' K.extremePoints ℝ`. -/
theorem exists_maximal_choquetLe_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) [SecondCountableTopology K]
    (μ₀ : FiniteMeasure K) :
    ∃ ν : FiniteMeasure K,
      choquetLe K μ₀ ν ∧
      (∀ μ : FiniteMeasure K, choquetLe K ν μ → μ = ν) ∧
      IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) ∧
      (ν : Measure K) ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ)ᶜ = 0 ∧
      (ν : Measure K) ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) =
        (ν : Measure K) Set.univ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨ν, hμν, hν_max⟩ := exists_maximal_eq_choquetLe hK_comp μ₀
  have hGδ : IsGδ ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ) :=
    hK_conv.isGδ_preimage_extremePoints hK_comp
  have hν_eq : ∀ μ : FiniteMeasure K, choquetLe K ν μ → choquetLe K μ ν := fun μ h ↦
    (hν_max μ h) ▸ choquetLe_refl K ν
  exact ⟨ν, hμν, hν_max, hGδ,
    maximal_choquetLe_measure_extremePoints_compl_eq_zero hK_conv hK_comp hν_eq,
    maximal_choquetLe_measure_extremePoints_eq hK_conv hK_comp hν_eq⟩

private lemma mass_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μA : FiniteMeasure A) {g : A → B} (hg : Measurable g) :
    (μA.map g).mass = μA.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map,
    Measure.map_apply hg MeasurableSet.univ, preimage_univ]

/-- **Ambient Pushforward Form**: for any finite Borel measure `μ₀ : FiniteMeasure E` supported on
a second-countable compact convex subset `K` (`(μ₀ : Measure E) Kᶜ = 0`) in a Hausdorff locally
convex real topological vector space, there exists `ν : FiniteMeasure E` with `ν.mass = μ₀.mass`,
`(ν : Measure E) Kᶜ = 0`, `(ν : Measure E) (K.extremePoints ℝ)ᶜ = 0`, equal `StrongDual ℝ E`
integrals, and `∫ x, f x ∂μ₀ ≤ ∫ x, f x ∂ν` for every `f : E → ℝ` continuous and convex on `K`.
-/
theorem exists_maximal_choquetLe_extremePoints_ambient
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) [SecondCountableTopology K]
    (μ₀ : FiniteMeasure E) (hμ₀_supp : (μ₀ : Measure E) Kᶜ = 0) :
    ∃ ν : FiniteMeasure E,
      ν.mass = μ₀.mass ∧
      (ν : Measure E) Kᶜ = 0 ∧
      MeasurableSet (K.extremePoints ℝ) ∧
      (ν : Measure E) (K.extremePoints ℝ)ᶜ = 0 ∧
      (ν : Measure E) (K.extremePoints ℝ) = (ν : Measure E) Set.univ ∧
      (∀ l : StrongDual ℝ E, ∫ x : E, l x ∂μ₀ = ∫ x : E, l x ∂ν) ∧
      (∀ f : E → ℝ, ContinuousOn f K → ConvexOn ℝ K f →
        ∫ x : E, f x ∂μ₀ ≤ ∫ x : E, f x ∂ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let ι : K → E := Subtype.val
  have hι_closed : IsClosedEmbedding ι := IsClosedEmbedding.subtypeVal hK_comp.isClosed
  let μK : FiniteMeasure K := μ₀.comap ι
  have hμK_map : μK.map ι = μ₀ := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_comap,
      hι_closed.measurableEmbedding.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (by simpa [compl_def] using hμ₀_supp))
  obtain ⟨νK, hle, -, -, hcompl_K, hfull_K⟩ :=
    exists_maximal_choquetLe_extremePoints hK_conv hK_comp μK
  let ν : FiniteMeasure E := νK.map ι
  have h_ext_meas : MeasurableSet (K.extremePoints ℝ) :=
    hK_conv.measurableSet_extremePoints hK_comp
  have hmass : ν.mass = μ₀.mass := by
    calc
      ν.mass = νK.mass := mass_map_eq νK hι_closed.continuous.measurable
      _ = μK.mass := hle.1.symm
      _ = (μK.map ι).mass := (mass_map_eq μK hι_closed.continuous.measurable).symm
      _ = μ₀.mass := by rw [hμK_map]
  have hν_supp : (ν : Measure E) Kᶜ = 0 := by
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply hι_closed.continuous.measurable
      hK_comp.isClosed.measurableSet.compl]
    have hpre : ι ⁻¹' Kᶜ = ∅ := by ext y; simp [ι]
    simp [hpre]
  have hν_compl : (ν : Measure E) (K.extremePoints ℝ)ᶜ = 0 := by
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply hι_closed.continuous.measurable
      h_ext_meas.compl]
    exact hcompl_K
  have hν_full : (ν : Measure E) (K.extremePoints ℝ) = (ν : Measure E) Set.univ := by
    have hadd := measure_add_measure_compl (μ := (ν : Measure E)) h_ext_meas
    rw [hν_compl, add_zero] at hadd
    exact hadd
  have hμK_eq : (μK : Measure K).map ι = (μ₀ : Measure E) :=
    congrArg FiniteMeasure.toMeasure hμK_map
  have htransfer : ∀ (f : E → ℝ) (hf_cont : ContinuousOn f K),
      ∫ x : E, f x ∂μ₀ = ∫ y : K, f y.val ∂μK ∧
      ∫ x : E, f x ∂ν = ∫ y : K, f y.val ∂νK := by
    intro f hf_cont
    have hf_aesm : ∀ (m : FiniteMeasure E), (m : Measure E) Kᶜ = 0 →
        AEStronglyMeasurable f (m : Measure E) := fun m hm ↦ by
      have hres := hf_cont.aestronglyMeasurable (μ := (m : Measure E))
        hK_comp.isClosed.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa [compl_def] using hm))]
        at hres
    refine ⟨?_, ?_⟩
    · rw [← hμK_eq]
      exact integral_map hι_closed.continuous.aemeasurable (hμK_eq ▸ hf_aesm μ₀ hμ₀_supp)
    · rw [FiniteMeasure.toMeasure_map]
      exact integral_map hι_closed.continuous.aemeasurable (hf_aesm ν hν_supp)
  refine ⟨ν, hmass, hν_supp, h_ext_meas, hν_compl, hν_full,
    fun l ↦ ?_, fun f hf_cont hf_conv ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := htransfer l l.continuous.continuousOn
    rw [h1, h2]
    exact hle.2.1 l
  · obtain ⟨h1, h2⟩ := htransfer f hf_cont
    rw [h1, h2]
    let fK : C(K, ℝ) := ⟨fun y : K ↦ f y.val, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩
    exact hle.2.2 fK (ConvexOnSubtype.of_convexOn hf_conv)

end MaximalityTheorem

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma extremePoints_Icc_zero_one :
    (Set.Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := by
  ext x
  simp only [mem_extremePoints, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, h⟩
    by_contra hx01
    push Not at hx01
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx01.1)
    have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx01.2
    have hseg : x ∈ openSegment ℝ (0 : ℝ) 1 :=
      ⟨1 - x, x, sub_pos.mpr hx_lt1, hx_pos, by ring, by simp⟩
    exact hx01.1 (h 0 (by norm_num) 1 (by norm_num) hseg).1.symm
  · rintro (rfl | rfl)
    · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rintro x₁ ⟨hx₁0, _⟩ x₂ ⟨hx₂0, _⟩ ⟨a, b, ha, hb, -, hmix⟩
      have hsum : a * x₁ + b * x₂ = 0 := by simpa [smul_eq_mul] using hmix
      exact ⟨by nlinarith, by nlinarith⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rintro x₁ ⟨_, hx₁1⟩ x₂ ⟨_, hx₂1⟩ ⟨a, b, ha, hb, hab, hmix⟩
      have hsum : a * x₁ + b * x₂ = 1 := by simpa [smul_eq_mul] using hmix
      exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def unitIntervalDiracMid : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.dirac ⟨1 / 2, by norm_num⟩, inferInstance⟩

private noncomputable def unitIntervalDiracZero : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.dirac ⟨0, by norm_num⟩, inferInstance⟩

private noncomputable def unitIntervalDiracOne : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.dirac ⟨1, by norm_num⟩, inferInstance⟩

private noncomputable def unitIntervalMidAvg : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  (1 / 2 : ℝ≥0) • unitIntervalDiracZero + (1 / 2 : ℝ≥0) • unitIntervalDiracOne

private lemma unitIntervalMidAvg_toMeasure :
    (unitIntervalMidAvg : Measure (Set.Icc (0 : ℝ) 1)) =
      (1 / 2 : ℝ≥0) • Measure.dirac (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) +
        (1 / 2 : ℝ≥0) • Measure.dirac (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by
  rw [unitIntervalMidAvg, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_smul]
  rfl

private lemma integral_unitIntervalDiracMid (f : Set.Icc (0 : ℝ) 1 → ℝ) :
    ∫ y, f y ∂unitIntervalDiracMid = f ⟨1 / 2, by norm_num⟩ := by
  change ∫ y, f y ∂(Measure.dirac ⟨1 / 2, by norm_num⟩) = f ⟨1 / 2, by norm_num⟩
  exact integral_dirac f ⟨1 / 2, by norm_num⟩

private lemma integral_unitIntervalMidAvg {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂unitIntervalMidAvg =
      (1 / 2 : ℝ) * f ⟨0, by norm_num⟩ + (1 / 2 : ℝ) * f ⟨1, by norm_num⟩ := by
  let μ₀ : Measure (Set.Icc (0 : ℝ) 1) :=
    (1 / 2 : ℝ≥0) • Measure.dirac (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
  let μ₁ : Measure (Set.Icc (0 : ℝ) 1) :=
    (1 / 2 : ℝ≥0) • Measure.dirac (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
  have hfin0 : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hfin1 : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have hint0 : Integrable f μ₀ :=
    Integrable.of_bound hf.aestronglyMeasurable (|f ⟨0, by norm_num⟩|)
      (by simp [μ₀, Real.norm_eq_abs])
  have hint1 : Integrable f μ₁ :=
    Integrable.of_bound hf.aestronglyMeasurable (|f ⟨1, by norm_num⟩|)
      (by simp [μ₁, Real.norm_eq_abs])
  rw [unitIntervalMidAvg_toMeasure, integral_add_measure hint0 hint1]
  simp only [μ₀, μ₁, integral_smul_nnreal_measure, integral_dirac f _, NNReal.smul_def,
    smul_eq_mul]
  norm_num

/-- Positive non-vacuity witness on `[0, 1] ⊆ ℝ`: the Dirac mass at `1 / 2` is strictly dominated
in Choquet order by `(1 / 2) δ_0 + (1 / 2) δ_1`. -/
theorem choquetLe_dirac_half_unitInterval :
    let δmid : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac ⟨1 / 2, by norm_num⟩, inferInstance⟩
    let d₀ : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac ⟨0, by norm_num⟩, inferInstance⟩
    let d₁ : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac ⟨1, by norm_num⟩, inferInstance⟩
    let μavg : FiniteMeasure (Set.Icc (0 : ℝ) 1) := (1 / 2 : ℝ≥0) • d₀ + (1 / 2 : ℝ≥0) • d₁
    choquetLe (Set.Icc (0 : ℝ) 1) δmid μavg ∧ δmid ≠ μavg := by
  change choquetLe (Set.Icc (0 : ℝ) 1) unitIntervalDiracMid unitIntervalMidAvg ∧
    unitIntervalDiracMid ≠ unitIntervalMidAvg
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply NNReal.coe_injective
    have h1 : (unitIntervalDiracMid.mass : ℝ) = 1 := by
      rw [← real_univ_eq_mass]
      simp [unitIntervalDiracMid]
    have h2 : (unitIntervalMidAvg.mass : ℝ) = 1 := by
      rw [← real_univ_eq_mass, unitIntervalMidAvg_toMeasure]
      simp [measureReal_def]
      norm_num [ENNReal.toReal_add]
    linarith
  · intro l
    rw [integral_unitIntervalDiracMid,
      show (fun y : Set.Icc (0 : ℝ) 1 ↦ l y.val) = l ∘ Subtype.val from rfl,
      integral_unitIntervalMidAvg (l.continuous.comp continuous_subtypeVal).measurable]
    have h12 : (1 / 2 : ℝ) = (1 / 2 : ℝ) • (1 : ℝ) := by norm_num
    have hl0 : l 0 = 0 := map_zero l
    have hl_half : l (1 / 2 : ℝ) = (1 / 2 : ℝ) * l 1 := by
      conv_lhs => rw [h12, map_smul, smul_eq_mul]
    change l (1 / 2 : ℝ) = (1 / 2 : ℝ) * l 0 + (1 / 2 : ℝ) * l 1
    rw [hl_half, hl0, mul_zero, zero_add]
  · intro f hf
    rw [integral_unitIntervalDiracMid, integral_unitIntervalMidAvg f.continuous.measurable]
    have h12 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hle := hf ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) h12
    have hmid_pt : (⟨(1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ), h12⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨1 / 2, by norm_num⟩ := Subtype.ext (by norm_num)
    simpa [hmid_pt] using hle
  · intro heq
    have hint := congrArg
      (fun ν : FiniteMeasure (Set.Icc (0 : ℝ) 1) ↦
        ∫ y : Set.Icc (0 : ℝ) 1, y.val ^ 2 ∂(ν : Measure (Set.Icc (0 : ℝ) 1))) heq
    rw [integral_unitIntervalDiracMid,
      integral_unitIntervalMidAvg (f := fun y : Set.Icc (0 : ℝ) 1 ↦ y.val ^ 2)
        (continuous_subtypeVal.pow 2).measurable] at hint
    norm_num at hint

/-- Direct maximality witness on `[0, 1] ⊆ ℝ`: `(1 / 2) δ_0 + (1 / 2) δ_1` is `choquetLe`-maximal
and assigns full measure to the extreme points `{0, 1}`. -/
theorem isMax_midpoint_avg_unitInterval :
    let d₀ : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac ⟨0, by norm_num⟩, inferInstance⟩
    let d₁ : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac ⟨1, by norm_num⟩, inferInstance⟩
    let μavg : FiniteMeasure (Set.Icc (0 : ℝ) 1) := (1 / 2 : ℝ≥0) • d₀ + (1 / 2 : ℝ≥0) • d₁
    (∀ ν : FiniteMeasure (Set.Icc (0 : ℝ) 1),
        choquetLe (Set.Icc (0 : ℝ) 1) μavg ν → ν = μavg) ∧
      (μavg : Measure (Set.Icc (0 : ℝ) 1))
        ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1).extremePoints ℝ)ᶜ = 0 := by
  change (∀ ν : FiniteMeasure (Set.Icc (0 : ℝ) 1),
      choquetLe (Set.Icc (0 : ℝ) 1) unitIntervalMidAvg ν → ν = unitIntervalMidAvg) ∧
    (unitIntervalMidAvg : Measure (Set.Icc (0 : ℝ) 1))
      ((Subtype.val : _ → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1).extremePoints ℝ)ᶜ = 0
  refine ⟨fun ν hle ↦ ?_, ?_⟩
  · let q : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun y ↦ y.val ^ 2 - y.val, (continuous_subtypeVal.pow 2).sub continuous_subtypeVal⟩
    have hq_conv : ConvexOnSubtype (Set.Icc (0 : ℝ) 1) q := by
      have hconv_g : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 2 - x) :=
        ((even_two.convexOn_pow).sub (concaveOn_id convex_univ)).subset
          (subset_univ _) (convex_Icc 0 1)
      exact ConvexOnSubtype.of_convexOn hconv_g
    have hq_avg : ∫ y : Set.Icc (0 : ℝ) 1, q y ∂unitIntervalMidAvg = 0 := by
      rw [integral_unitIntervalMidAvg q.continuous.measurable]
      norm_num [q]
    have hq_nonneg : 0 ≤ ∫ y : Set.Icc (0 : ℝ) 1, q y ∂ν := by
      simpa [hq_avg] using hle.2.2 q hq_conv
    have hq_le_zero : ∀ y : Set.Icc (0 : ℝ) 1, q y ≤ 0 := fun y ↦ by
      have hy0 : 0 ≤ y.val := y.property.1
      have hy1 : y.val ≤ 1 := y.property.2
      change y.val ^ 2 - y.val ≤ 0
      nlinarith
    have hq_int_nonpos : ∫ y : Set.Icc (0 : ℝ) 1, q y ∂ν ≤ 0 := by
      simpa using integral_mono (integrable_continuousMap_finiteMeasure ν q)
        (integrable_const 0) hq_le_zero
    have hq_int_zero : ∫ y : Set.Icc (0 : ℝ) 1, (-q y) ∂ν = 0 := by rw [integral_neg]; linarith
    let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hae_zero : ∀ᵐ y ∂(ν : Measure (Set.Icc (0 : ℝ) 1)), y = p₀ ∨ y = p₁ := by
      have hz := (integral_eq_zero_iff_of_nonneg (fun y ↦ neg_nonneg.mpr (hq_le_zero y))
        (integrable_continuousMap_finiteMeasure ν q).neg).mp hq_int_zero
      filter_upwards [hz] with y hy
      have hy0 : y.val ^ 2 - y.val = 0 := by change -(y.val ^ 2 - y.val) = 0 at hy; linarith
      rcases mul_eq_zero.mp (by linarith : y.val * (y.val - 1) = 0) with hyz | hyo
      · exact Or.inl (Subtype.ext hyz)
      · exact Or.inr (Subtype.ext (sub_eq_zero.mp hyo))
    have hsupp :
        (ν : Measure (Set.Icc (0 : ℝ) 1)) ({p₀, p₁} : Set (Set.Icc (0 : ℝ) 1))ᶜ = 0 := by
      change (ν : Measure (Set.Icc (0 : ℝ) 1)) {y | ¬(y = p₀ ∨ y = p₁)} = 0
      rw [← ae_iff]
      exact hae_zero
    have hν_mass : (ν : Measure (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
      have h1 : (unitIntervalMidAvg.mass : ℝ) = 1 := by
        rw [← real_univ_eq_mass, unitIntervalMidAvg_toMeasure]
        simp [measureReal_def]
        norm_num [ENNReal.toReal_add]
      have h2 : (ν.mass : ℝ) = 1 := by simpa [hle.1] using h1
      rw [← ENNReal.coe_one, ← FiniteMeasure.ennreal_mass]
      have hm1 : ν.mass = 1 := NNReal.coe_injective (by simpa using h2)
      rw [hm1, ENNReal.coe_one]
    have hp₀₁_meas : MeasurableSet ({p₀, p₁} : Set (Set.Icc (0 : ℝ) 1)) :=
      (measurableSet_singleton p₁).insert p₀
    have hdisj : Disjoint ({p₀} : Set (Set.Icc (0 : ℝ) 1)) {p₁} := by simp [p₀, p₁]
    have hsplit : (ν : Measure (Set.Icc (0 : ℝ) 1)) {p₀} +
        (ν : Measure (Set.Icc (0 : ℝ) 1)) {p₁} = 1 := by
      have hadd := measure_add_measure_compl (μ := (ν : Measure (Set.Icc (0 : ℝ) 1))) hp₀₁_meas
      rw [hsupp, add_zero, hν_mass, show ({p₀, p₁} : Set _) = {p₀} ∪ {p₁} from rfl,
        measure_union hdisj (measurableSet_singleton p₁)] at hadd
      exact hadd
    have hid_eq : ∫ y : Set.Icc (0 : ℝ) 1, y.val ∂ν = 1 / 2 := by
      have hid := (hle.2.1 (ContinuousLinearMap.id ℝ ℝ)).symm
      rw [show (fun y : Set.Icc (0 : ℝ) 1 ↦ (ContinuousLinearMap.id ℝ ℝ) y.val) =
          (ContinuousLinearMap.id ℝ ℝ) ∘ Subtype.val from rfl,
        integral_unitIntervalMidAvg
          ((ContinuousLinearMap.id ℝ ℝ).continuous.comp continuous_subtypeVal).measurable]
        at hid
      simpa using hid.trans (by norm_num)
    have hint_decomp : ∫ y : Set.Icc (0 : ℝ) 1, y.val ∂ν =
        ((ν : Measure (Set.Icc (0 : ℝ) 1)) {p₁}).toReal := by
      let f_id : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun y ↦ y.val, continuous_subtypeVal⟩
      have hint_eq : ∫ y : Set.Icc (0 : ℝ) 1, f_id y ∂ν =
          ∫ y in ({p₀, p₁} : Set (Set.Icc (0 : ℝ) 1)), f_id y ∂ν := by
        rw [← integral_add_compl hp₀₁_meas (integrable_continuousMap_finiteMeasure ν f_id),
          Measure.restrict_eq_zero.mpr hsupp, integral_zero_measure, add_zero]
      change ∫ y : Set.Icc (0 : ℝ) 1, f_id y ∂ν = _
      rw [hint_eq, show ({p₀, p₁} : Set _) = {p₀} ∪ {p₁} from rfl,
        setIntegral_union hdisj (measurableSet_singleton p₁)
          (integrable_continuousMap_finiteMeasure ν f_id).integrableOn
          (integrable_continuousMap_finiteMeasure ν f_id).integrableOn]
      simp [f_id, p₀, p₁]
    have h1_val : (ν : Measure (Set.Icc (0 : ℝ) 1)) {p₁} = 1 / 2 :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
        (by simpa using (hint_decomp.symm.trans hid_eq))
    have h0_val : (ν : Measure (Set.Icc (0 : ℝ) 1)) {p₀} = 1 / 2 := by
      rw [h1_val] at hsplit
      have hsub := ENNReal.eq_sub_of_add_eq (by simp) hsplit
      simpa using hsub.trans (by norm_num)
    apply FiniteMeasure.toMeasure_injective
    ext s hs
    have hdisj_s : Disjoint (s ∩ {p₀}) (s ∩ {p₁}) :=
      hdisj.mono inter_subset_right inter_subset_right
    have hnu_s : (ν : Measure (Set.Icc (0 : ℝ) 1)) s =
        (ν : Measure (Set.Icc (0 : ℝ) 1)) (s ∩ {p₀}) +
          (ν : Measure (Set.Icc (0 : ℝ) 1)) (s ∩ {p₁}) := by
      have hpart := measure_inter_add_sdiff (μ := (ν : Measure (Set.Icc (0 : ℝ) 1))) s hp₀₁_meas
      have hdiff_zero : (ν : Measure (Set.Icc (0 : ℝ) 1)) (s \ {p₀, p₁}) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl s _) hsupp
      rw [hdiff_zero, add_zero] at hpart
      rw [← hpart, show ({p₀, p₁} : Set _) = {p₀} ∪ {p₁} from rfl,
        Set.inter_union_distrib_left s {p₀} {p₁},
        measure_union hdisj_s (hs.inter (measurableSet_singleton p₁))]
    have hpoint : ∀ (p : Set.Icc (0 : ℝ) 1), (ν : Measure (Set.Icc (0 : ℝ) 1)) {p} = 1 / 2 →
        (ν : Measure (Set.Icc (0 : ℝ) 1)) (s ∩ {p}) =
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac p s := by
      intro p hp
      by_cases hmem : p ∈ s
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem), hp,
          Measure.dirac_apply_of_mem hmem, mul_one]
        norm_num
      · rw [Set.inter_singleton_eq_empty.mpr hmem, measure_empty,
          Measure.dirac_apply' _ hs, indicator_of_notMem hmem, mul_zero]
    rw [unitIntervalMidAvg_toMeasure]
    change (ν : Measure (Set.Icc (0 : ℝ) 1)) s =
      ((1 / 2 : ℝ≥0) • Measure.dirac p₀ + (1 / 2 : ℝ≥0) • Measure.dirac p₁) s
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [hnu_s, hpoint p₀ h0_val, hpoint p₁ h1_val]
  · rw [unitIntervalMidAvg_toMeasure, extremePoints_Icc_zero_one]
    change ((1 / 2 : ℝ≥0) • Measure.dirac (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) +
      (1 / 2 : ℝ≥0) • Measure.dirac (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        ((Subtype.val : _ → ℝ) ⁻¹' ({0, 1} : Set ℝ))ᶜ = 0
    simp [Measure.dirac_apply' _ (((measurableSet_singleton (1 : ℝ)).insert 0).preimage
      measurable_subtypeVal).compl]

/-- Sharpness counterexample for Choquet's maximality theorem: dropping maximality allows a
probability measure on `[0, 1]` (namely `δ_{1/2}`) to assign zero measure to the extreme points
`{0, 1}`. -/
theorem dirac_half_unitInterval_extremePoints_measure_zero :
    let δmid : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac ⟨1 / 2, by norm_num⟩, inferInstance⟩
    δmid.mass = 1 ∧
      (δmid : Measure (Set.Icc (0 : ℝ) 1))
        ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1).extremePoints ℝ) = 0 := by
  change unitIntervalDiracMid.mass = 1 ∧
    (unitIntervalDiracMid : Measure (Set.Icc (0 : ℝ) 1))
      ((Subtype.val : _ → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1).extremePoints ℝ) = 0
  refine ⟨?_, ?_⟩
  · apply NNReal.coe_injective
    rw [← real_univ_eq_mass]
    simp [unitIntervalDiracMid]
  · rw [extremePoints_Icc_zero_one]
    have hnot : (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∉
        (Subtype.val : _ → ℝ) ⁻¹' ({0, 1} : Set ℝ) := by norm_num
    change (Measure.dirac (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      ((Subtype.val : _ → ℝ) ⁻¹' ({0, 1} : Set ℝ)) = 0
    rw [Measure.dirac_apply' _ (((measurableSet_singleton (1 : ℝ)).insert 0).preimage
      measurable_subtypeVal), indicator_of_notMem hnot]

/-- Multi-dimensional sub-probability non-vacuity witness on `[0, 1]^2 ⊆ Fin 2 → ℝ`:
for the half-mass measure `μ₀ = (1 / 2) δ_{![1/2, 1/3]}` supported on `K`, `μ₀` gives zero
measure to the extreme points `{0, 1}^2`, while Choquet order produces a maximal measure `ν` of
mass `1 / 2` dominating `μ₀` in `choquetLe K` and giving full measure to the four corners. -/
theorem choquetOrder_unitSquare_halfMass_fin2 :
    let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    ∃ hx₀ : x₀ ∈ K,
      let μ₀ : FiniteMeasure K := (1 / 2 : ℝ≥0) • ⟨Measure.dirac ⟨x₀, hx₀⟩, inferInstance⟩
      μ₀.mass = (1 / 2 : ℝ≥0) ∧
        (μ₀ : Measure K) ((Subtype.val : K → Fin 2 → ℝ) ⁻¹' K.extremePoints ℝ) = 0 ∧
        ∃ ν : FiniteMeasure K,
          choquetLe K μ₀ ν ∧
          ν.mass = (1 / 2 : ℝ≥0) ∧
          (∀ μ : FiniteMeasure K, choquetLe K ν μ → μ = ν) ∧
          (ν : Measure K) ((Subtype.val : K → Fin 2 → ℝ) ⁻¹' K.extremePoints ℝ) =
            (ν : Measure K) Set.univ := by
  dsimp only
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  have hx₀ : x₀ ∈ K := fun i _ ↦ by fin_cases i <;> norm_num [x₀]
  let μ₀ : FiniteMeasure K := (1 / 2 : ℝ≥0) • ⟨Measure.dirac ⟨x₀, hx₀⟩, inferInstance⟩
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmass : μ₀.mass = (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    have hμ₀ : (μ₀ : Measure K) = (1 / 2 : ℝ≥0) • Measure.dirac ⟨x₀, hx₀⟩ := rfl
    rw [← real_univ_eq_mass, hμ₀]
    simp [measureReal_def]
  have hext : K.extremePoints ℝ = Set.pi Set.univ fun _ ↦ ({0, 1} : Set ℝ) := by
    simp only [K, extremePoints_pi, extremePoints_Icc_zero_one]
  have hnot_ext : x₀ ∉ K.extremePoints ℝ := by
    rw [hext]
    intro h
    have h0 := h 0 (mem_univ 0)
    norm_num [x₀] at h0
  have hzero : (μ₀ : Measure K) ((Subtype.val : K → Fin 2 → ℝ) ⁻¹' K.extremePoints ℝ) = 0 := by
    have hext_meas : MeasurableSet ((Subtype.val : K → Fin 2 → ℝ) ⁻¹' K.extremePoints ℝ) :=
      (hK_conv.isGδ_preimage_extremePoints hK_comp).measurableSet
    have hnot_sub : (⟨x₀, hx₀⟩ : K) ∉ (Subtype.val : K → Fin 2 → ℝ) ⁻¹' K.extremePoints ℝ :=
      hnot_ext
    rw [show (μ₀ : Measure K) = (1 / 2 : ℝ≥0) • Measure.dirac ⟨x₀, hx₀⟩ from rfl]
    simp [Measure.dirac_apply' _ hext_meas, hnot_sub]
  obtain ⟨ν, hle, hmax, -, -, hfull⟩ :=
    exists_maximal_choquetLe_extremePoints hK_conv hK_comp μ₀
  exact ⟨hx₀, hmass, hzero, ν, hle, hle.1.symm.trans hmass, hmax, hfull⟩

end Witnesses

end Convex
