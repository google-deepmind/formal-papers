/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
public import Mathlib.MeasureTheory.Function.LpOrder
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap

import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weighted Robin–Steklov Variational Forms, Symmetry, Coercivity, and Embedding

Weighted Sobolev variational forms, Stampacchia modulus trace identity, origin-reflection
symmetry, shifted Robin coercivity, and compact weighted `L²` embedding on bounded Lipschitz
domains `\Omega \subset \mathbb{R}^m` with continuous strictly positive weight `w` on
`\overline{\Omega}`:

1. **Weights and symmetric bilinear forms**: `IsContinuousPositiveWeight`, `realInnerBilin`,
   `weightedLpInnerFormL`, `bilinAddSmul`, `exists_bilinOpNorm_bound`, `weightedGradFormL`,
   `weightedMassFormL`, `weightedBoundaryFormL`, and `weightedRobinFormL`.
2. **Stampacchia modulus trace and origin-reflection symmetry**: `euclideanFrontierTraceL_abs`,
   isometric involution `negW1pL`, and invariance of all four forms under `W1p.abs` and `negW1pL`.
3. **Coercivity and weighted `L²` embedding**: weighted Young trace inequality, shifted Robin
   coercivity, and compact dense infinite-dimensional embedding `weightedValueL` into
   `L^2(\Omega; w\,dx)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.Analysis.Sobolev
open scoped Distributions ENNReal InnerProductSpace NNReal

/-! ### 1. Continuous Positive Weights and Bundled Weighted Bilinear Forms -/

section WeightPredicate

variable {m : ℕ}

/-- A weight `w : ℝᵐ → ℝ` is continuous and strictly positive on `closure Ω`. -/
def IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContinuousOn w (closure Ω) ∧ ∀ x ∈ closure Ω, 0 < w x

/-- Definitional unfolding of `IsContinuousPositiveWeight`. -/
theorem isContinuousPositiveWeight_def (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsContinuousPositiveWeight Ω w = (ContinuousOn w (closure Ω) ∧ ∀ x ∈ closure Ω, 0 < w x) := by
  rfl

/-- Characterization of `IsContinuousPositiveWeight`. -/
@[simp, grind =]
theorem isContinuousPositiveWeight_iff {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {w : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsContinuousPositiveWeight Ω w ↔ ContinuousOn w (closure Ω) ∧ ∀ x ∈ closure Ω, 0 < w x :=
  Iff.rfl

/-- Uniform positive lower and upper bounds for a continuous positive weight on bounded `Ω`. -/
theorem IsContinuousPositiveWeight.exists_bounds {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hb : IsBounded Ω) {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw : IsContinuousPositiveWeight Ω w) :
    ∃ w₀ w₁ : ℝ, 0 < w₀ ∧ w₀ ≤ w₁ ∧ ∀ x ∈ closure Ω, w₀ ≤ w x ∧ w x ≤ w₁ := by
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hb.isCompact_closure.exists_isMinOn hne hw.1
    obtain ⟨x₁, hx₁, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne hw.1
    exact ⟨w x₀, w x₁, hw.2 x₀ hx₀, hmin hx₁, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 1, one_pos, le_rfl, fun _ hx ↦ by simp [hne] at hx⟩

/-- Essential boundedness `w ∈ L^∞(Ω)` for a continuous positive weight on bounded `Ω`. -/
theorem IsContinuousPositiveWeight.memLp_top_volume {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) {w : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) :
    MemLp w ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨w₀, w₁, hw₀, _, hbd⟩ := hw.exists_bounds hb
  refine memLp_top_of_bound
    ((hw.1.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) w₁ ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hbx := hbd x (subset_closure hx)
  rw [Real.norm_eq_abs, abs_of_pos (hw₀.trans_le hbx.1)]; exact hbx.2

/-- Essential boundedness `w ∈ L^∞(∂Ω, euclideanSurfaceMeasure Ω)` on bounded `Ω`. -/
theorem IsContinuousPositiveWeight.memLp_top_surface {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hb : IsBounded Ω) {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw : IsContinuousPositiveWeight Ω w) :
    MemLp w ⊤ (euclideanSurfaceMeasure Ω) := by
  obtain ⟨w₀, w₁, hw₀, _, hbd⟩ := hw.exists_bounds hb
  rw [euclideanSurfaceMeasure_def]
  refine memLp_top_of_bound
    ((hw.1.mono frontier_subset_closure).aestronglyMeasurable isClosed_frontier.measurableSet) w₁ ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have hbx := hbd x (frontier_subset_closure hx)
  rw [Real.norm_eq_abs, abs_of_pos (hw₀.trans_le hbx.1)]; exact hbx.2

/-- Positive witness: any positive constant is a continuous positive weight. -/
theorem isContinuousPositiveWeight_const (Ω : Set (EuclideanSpace ℝ (Fin m))) {c : ℝ}
    (hc : 0 < c) : IsContinuousPositiveWeight Ω (fun _ ↦ c) := ⟨continuousOn_const, fun _ _ ↦ hc⟩

/-- Positive witness: `x ↦ Real.exp (h ‖x‖)` is a continuous positive weight for continuous `h`. -/
theorem isContinuousPositiveWeight_exp_norm (Ω : Set (EuclideanSpace ℝ (Fin m)))
    {h : ℝ → ℝ} (hh : Continuous h) : IsContinuousPositiveWeight Ω (fun x ↦ Real.exp (h ‖x‖)) :=
  ⟨(Real.continuous_exp.comp (hh.comp continuous_norm)).continuousOn, fun _ _ ↦ Real.exp_pos _⟩

/-- Negative witness: `0` is not a continuous positive weight on any nonempty set. -/
theorem not_isContinuousPositiveWeight_zero {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Ω.Nonempty) : ¬ IsContinuousPositiveWeight Ω (fun _ ↦ (0 : ℝ)) := fun hw ↦
  let ⟨x, hx⟩ := hne; lt_irrefl (0 : ℝ) (hw.2 x (subset_closure hx))

end WeightPredicate

section LpBilinearHelpers

/-- Real inner product as an `ℝ`-bilinear continuous linear map `J →L[ℝ] J →L[ℝ] ℝ`. -/
def realInnerBilin (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J] :
    J →L[ℝ] J →L[ℝ] ℝ where
  toFun u := innerSL ℝ u
  map_add' := (innerSL ℝ).map_add
  map_smul' r u := by ext w; simp
  cont := (innerSL ℝ).continuous

/-- Pointwise scalar product `x ↦ w x • k₀` in `L^∞(μ; K)` for `w ∈ L^∞(μ)`. -/
def smulConstLp {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {μ : Measure X}
    {w : X → ℝ} (hw : MemLp w ⊤ μ) (k₀ : K) : Lp K ⊤ μ :=
  (hw.of_le_mul (c := ‖k₀‖)
    (hw.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (Eventually.of_forall fun x ↦ by
      dsimp; rw [norm_smul, Real.norm_eq_abs, mul_comm])).toLp _

/-- Almost-everywhere representative of `smulConstLp`. -/
theorem smulConstLp_ae {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {μ : Measure X}
    {w : X → ℝ} (hw : MemLp w ⊤ μ) (k₀ : K) :
    (smulConstLp hw k₀ : X → K) =ᵐ[μ] fun x ↦ w x • k₀ :=
  MemLp.coeFn_toLp _

variable {X J : Type*} [MeasurableSpace X] [NormedAddCommGroup J] [InnerProductSpace ℝ J]

/-- Continuous bilinear `L²(μ; J)` pairing `(U, V) ↦ ∫ w(x) ⟪U(x), V(x)⟫ dμ(x)` for `w ∈ L^∞(μ)`. -/
def weightedLpInnerFormL {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ) :
    Lp J 2 μ →L[ℝ] Lp J 2 μ →L[ℝ] ℝ :=
  lpBilinearMap μ (smulConstLp hw (realInnerBilin J))

/-- Definitional formula for `weightedLpInnerFormL`. -/
theorem weightedLpInnerFormL_def {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ) :
    weightedLpInnerFormL (J := J) hw = lpBilinearMap μ (smulConstLp hw (realInnerBilin J)) := by
  rfl

/-- Integral evaluation of `weightedLpInnerFormL`. -/
@[simp, grind =]
theorem weightedLpInnerFormL_apply {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ)
    (U V : Lp J 2 μ) : weightedLpInnerFormL hw U V = ∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ := by
  rw [weightedLpInnerFormL_def, lpBilinearMap_apply]
  refine integral_congr_ae <| (smulConstLp_ae hw (realInnerBilin J)).mono fun x hx ↦ ?_
  dsimp only at hx ⊢; rw [hx]
  change (w x • realInnerBilin J) (U x) (V x) = _
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma integrable_weighted_inner {μ : Measure X} {w : X → ℝ} (hw : MemLp w ⊤ μ)
    (U V : Lp J 2 μ) : Integrable (fun x ↦ w x * ⟪U x, V x⟫_ℝ) μ := by
  refine ((Lp.memLp (smulConstLp hw (realInnerBilin J))).integrable_bilinear_apply
    (Lp.memLp U) (Lp.memLp V)).congr ?_
  refine (smulConstLp_ae hw (realInnerBilin J)).mono fun x hx ↦ ?_
  dsimp only at hx ⊢; rw [hx]
  change (w x • realInnerBilin J) (U x) (V x) = _
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma const_mul_norm_sq_le_integral_weighted_inner {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) {c₀ : ℝ} (hlow : ∀ᵐ x ∂μ, c₀ ≤ w x) (U : Lp J 2 μ) :
    c₀ * ‖U‖ ^ 2 ≤ ∫ x, w x * ⟪U x, U x⟫_ℝ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  exact integral_mono_ae ((L2.integrable_inner U U).const_mul c₀)
    (integrable_weighted_inner hw U U)
    (hlow.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx real_inner_self_nonneg)

private lemma integral_weighted_inner_le_const_mul_norm_sq {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) {c₁ : ℝ} (hup : ∀ᵐ x ∂μ, w x ≤ c₁) (U : Lp J 2 μ) :
    ∫ x, w x * ⟪U x, U x⟫_ℝ ∂μ ≤ c₁ * ‖U‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  exact integral_mono_ae (integrable_weighted_inner hw U U) ((L2.integrable_inner U U).const_mul c₁)
    (hup.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx real_inner_self_nonneg)

private lemma const_mul_norm_sq_le_integral_weighted_mul {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) {c₀ : ℝ} (hlow : ∀ᵐ x ∂μ, c₀ ≤ w x) (U : Lp ℝ 2 μ) :
    c₀ * ‖U‖ ^ 2 ≤ ∫ x, w x * U x * U x ∂μ :=
  (const_mul_norm_sq_le_integral_weighted_inner hw hlow U).trans_eq <|
    integral_congr_ae <| Eventually.of_forall fun _ ↦ by
      simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

private lemma integral_weighted_mul_le_const_mul_norm_sq {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) {c₁ : ℝ} (hup : ∀ᵐ x ∂μ, w x ≤ c₁) (U : Lp ℝ 2 μ) :
    ∫ x, w x * U x * U x ∂μ ≤ c₁ * ‖U‖ ^ 2 :=
  (integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring).trans_le
    (integral_weighted_inner_le_const_mul_norm_sq hw hup U)

/-- Linear combination `A + c • B` of continuous bilinear forms on a normed `ℝ`-vector space. -/
def bilinAddSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  A + c • B

/-- Pointwise evaluation of `bilinAddSmul`. -/
@[simp, grind =]
theorem bilinAddSmul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u v : E) :
    bilinAddSmul A B c u v = A u v + c * B u v := by
  unfold bilinAddSmul; rfl

/-- Operator-norm continuity bound `|B u v| ≤ C * ‖u‖ * ‖v‖` for any continuous bilinear form `B`.
-/
theorem exists_bilinOpNorm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : E, |B u v| ≤ C * ‖u‖ * ‖v‖ :=
  ⟨‖B‖, ContinuousLinearMap.opNorm_nonneg B, fun u v ↦ by
    simpa only [Real.norm_eq_abs] using B.le_opNorm₂ u v⟩

end LpBilinearHelpers

section WeightedVolumeForms

variable {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
  (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

/-- Weighted Dirichlet gradient bilinear form `u, v ↦ ∫_Ω w(x) ⟪∇u(x), ∇v(x)⟫ dx`. -/
def weightedGradFormL : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedLpInnerFormL (J := EuclideanSpace ℝ (Fin m)) (hw.memLp_top_volume hb)).bilinearComp
    (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `weightedGradFormL`. -/
theorem weightedGradFormL_def :
    weightedGradFormL Ω hb w hw =
      (weightedLpInnerFormL (J := EuclideanSpace ℝ (Fin m)) (hw.memLp_top_volume hb)).bilinearComp
        (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))
        (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Integral evaluation of `weightedGradFormL`. -/
@[simp, grind =]
theorem weightedGradFormL_apply (u v : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [weightedGradFormL_def, ContinuousLinearMap.bilinearComp_apply, weightedLpInnerFormL_apply]

/-- Symmetry of `weightedGradFormL`. -/
theorem weightedGradFormL_symm (u v : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw u v = weightedGradFormL Ω hb w hw v u := by
  rw [weightedGradFormL_apply, weightedGradFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm]

/-- Nonnegativity of `weightedGradFormL` on the diagonal. -/
theorem weightedGradFormL_self_nonneg (u : W1p volume Ω 2) :
    0 ≤ weightedGradFormL Ω hb w hw u u := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds hb; rw [weightedGradFormL_apply]
  exact (mul_nonneg hw₀.le (sq_nonneg _)).trans <| const_mul_norm_sq_le_integral_weighted_inner
    (hw.memLp_top_volume hb)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ (hbd x (subset_closure hx)).1) _

/-- Diagonal vanishing: `weightedGradFormL Ω hb w hw u u = 0 ↔ W1p.gradient u = 0`. -/
@[grind =]
theorem weightedGradFormL_self_eq_zero_iff (u : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw u u = 0 ↔ W1p.gradient u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ by
    rw [weightedGradFormL_def, ContinuousLinearMap.bilinearComp_apply, hg, map_zero]⟩
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds hb
  have hlow := const_mul_norm_sq_le_integral_weighted_inner (hw.memLp_top_volume hb)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ (hbd x (subset_closure hx)).1)
    (W1p.gradient u)
  rw [← weightedGradFormL_apply Ω hb w hw u u, h0] at hlow
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hlow hw₀)
    (sq_nonneg _)))

/-- `weightedGradFormL` vanishes when paired with `constOneW1p` on the right. -/
@[grind =]
theorem weightedGradFormL_constOneW1p_right (u : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw u (constOneW1p Ω hb) = 0 := by
  rw [weightedGradFormL_def, ContinuousLinearMap.bilinearComp_apply, gradient_constOneW1p,
    map_zero]

/-- `weightedGradFormL` vanishes when paired with `constOneW1p` on the left. -/
@[grind =]
theorem weightedGradFormL_constOneW1p_left (u : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw (constOneW1p Ω hb) u = 0 := by
  rw [weightedGradFormL_symm, weightedGradFormL_constOneW1p_right]

/-- Weighted volume mass bilinear form `u, v ↦ ∫_Ω w(x) u(x) v(x) dx` on `W^{1,2}(Ω)`. -/
def weightedMassFormL : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedLpInnerFormL (J := ℝ) (hw.memLp_top_volume hb)).bilinearComp
    (W1p.value (mu := volume) (Omega := Ω) (p := 2))
    (W1p.value (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `weightedMassFormL`. -/
theorem weightedMassFormL_def :
    weightedMassFormL Ω hb w hw =
      (weightedLpInnerFormL (J := ℝ) (hw.memLp_top_volume hb)).bilinearComp
        (W1p.value (mu := volume) (Omega := Ω) (p := 2))
        (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Integral evaluation of `weightedMassFormL`. -/
@[simp, grind =]
theorem weightedMassFormL_apply (u v : W1p volume Ω 2) :
    weightedMassFormL Ω hb w hw u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), w x * W1p.value u x * W1p.value v x := by
  rw [weightedMassFormL_def, ContinuousLinearMap.bilinearComp_apply, weightedLpInnerFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Symmetry of `weightedMassFormL`. -/
theorem weightedMassFormL_symm (u v : W1p volume Ω 2) :
    weightedMassFormL Ω hb w hw u v = weightedMassFormL Ω hb w hw v u := by
  rw [weightedMassFormL_apply, weightedMassFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; ring

/-- Nonnegativity of `weightedMassFormL` on the diagonal. -/
theorem weightedMassFormL_self_nonneg (u : W1p volume Ω 2) :
    0 ≤ weightedMassFormL Ω hb w hw u u := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds hb; rw [weightedMassFormL_apply]
  exact (mul_nonneg hw₀.le (sq_nonneg _)).trans <| const_mul_norm_sq_le_integral_weighted_mul
    (hw.memLp_top_volume hb)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ (hbd x (subset_closure hx)).1) _

/-- Strict positivity of `weightedMassFormL` on any nonzero `u ∈ W^{1,2}(Ω)`. -/
theorem weightedMassFormL_self_pos {u : W1p volume Ω 2} (hu : u ≠ 0) :
    0 < weightedMassFormL Ω hb w hw u u := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds hb
  have hval_ne : W1p.value u ≠ 0 := fun h0 ↦ hu <| W1p.ext_value <| by rw [h0, map_zero]
  rw [weightedMassFormL_apply]
  exact (mul_pos hw₀ (sq_pos_of_pos (norm_pos_iff.mpr hval_ne))).trans_le <|
    const_mul_norm_sq_le_integral_weighted_mul (hw.memLp_top_volume hb)
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ (hbd x (subset_closure hx)).1) _

/-- Nonzero a.e.-nonnegative `u ∈ W^{1,2}(Ω)` has positive weighted mass against `constOneW1p`. -/
theorem weightedMassFormL_constOneW1p_pos_of_nonneg {u : W1p volume Ω 2} (hu : u ≠ 0)
    (hnn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u) :
    0 < weightedMassFormL Ω hb w hw u (constOneW1p Ω hb) := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds hb
  have hint : Integrable (fun x ↦ w x * W1p.value u x * W1p.value (constOneW1p Ω hb) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    (integrable_weighted_inner (hw.memLp_top_volume hb) (W1p.value u)
      (W1p.value (constOneW1p Ω hb))).congr <| Eventually.of_forall fun _ ↦ by
      simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ w x * W1p.value u x * W1p.value (constOneW1p Ω hb) x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hnn, value_constOneW1p_ae Ω hb]
      with x hx hux h1
    rw [h1, mul_one]; exact mul_nonneg (hw₀.trans_le (hbd x (subset_closure hx)).1).le hux
  rw [weightedMassFormL_apply]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hae_nn) fun h0 ↦ hu <| W1p.ext_value ?_
  rw [map_zero]; apply Lp.ext
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp h0.symm, value_constOneW1p_ae Ω hb,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))] with x hx hzx h1 hz0
  dsimp only [Pi.zero_apply] at hzx; rw [h1, mul_one] at hzx; rw [hz0, Pi.zero_apply]
  exact (mul_eq_zero.mp hzx).resolve_left (hw₀.trans_le (hbd x (subset_closure hx)).1).ne'

end WeightedVolumeForms

section WeightedBoundaryAndRobinForms

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
  (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

/-- Weighted boundary trace bilinear form `u, v ↦ ∫_{∂Ω} w(x) (γ_Ω u)(x) (γ_Ω v)(x) dσ_∂(x)`. -/
def weightedBoundaryFormL : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedLpInnerFormL (J := ℝ)
    (hw.memLp_top_surface (isBounded_of_isBoundedLipschitzDomain hΩ))).bilinearComp
    (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ)

/-- Definitional formula for `weightedBoundaryFormL`. -/
theorem weightedBoundaryFormL_def :
    weightedBoundaryFormL hΩ w hw =
      (weightedLpInnerFormL (J := ℝ)
        (hw.memLp_top_surface (isBounded_of_isBoundedLipschitzDomain hΩ))).bilinearComp
        (euclideanFrontierTraceL hΩ) (euclideanFrontierTraceL hΩ) := by rfl

/-- Integral evaluation of `weightedBoundaryFormL`. -/
@[simp, grind =]
theorem weightedBoundaryFormL_apply (u v : W1p volume Ω 2) :
    weightedBoundaryFormL hΩ w hw u v =
      ∫ x, w x * euclideanFrontierTraceL hΩ u x * euclideanFrontierTraceL hΩ v x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [weightedBoundaryFormL_def, ContinuousLinearMap.bilinearComp_apply, weightedLpInnerFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Symmetry of `weightedBoundaryFormL`. -/
theorem weightedBoundaryFormL_symm (u v : W1p volume Ω 2) :
    weightedBoundaryFormL hΩ w hw u v = weightedBoundaryFormL hΩ w hw v u := by
  rw [weightedBoundaryFormL_apply, weightedBoundaryFormL_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; ring

/-- Nonnegativity of `weightedBoundaryFormL` on the diagonal. -/
theorem weightedBoundaryFormL_self_nonneg (u : W1p volume Ω 2) :
    0 ≤ weightedBoundaryFormL hΩ w hw u u := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds (isBounded_of_isBoundedLipschitzDomain hΩ)
  rw [weightedBoundaryFormL_apply]
  refine (mul_nonneg hw₀.le (sq_nonneg _)).trans <|
    const_mul_norm_sq_le_integral_weighted_mul
      (hw.memLp_top_surface (isBounded_of_isBoundedLipschitzDomain hΩ)) ?_ _
  rw [euclideanSurfaceMeasure_def]
  exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
    (hbd x (frontier_subset_closure hx)).1

/-- Strict positivity of `weightedBoundaryFormL` on any `u` with nonzero boundary trace. -/
theorem weightedBoundaryFormL_self_pos {u : W1p volume Ω 2}
    (hu : euclideanFrontierTraceL hΩ u ≠ 0) : 0 < weightedBoundaryFormL hΩ w hw u u := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds (isBounded_of_isBoundedLipschitzDomain hΩ)
  rw [weightedBoundaryFormL_apply]
  refine (mul_pos hw₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le <|
    const_mul_norm_sq_le_integral_weighted_mul
      (hw.memLp_top_surface (isBounded_of_isBoundedLipschitzDomain hΩ)) ?_ _
  rw [euclideanSurfaceMeasure_def]
  exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
    (hbd x (frontier_subset_closure hx)).1

/-- Diagonal vanishing: `weightedBoundaryFormL hΩ w hw u u = 0 ↔ euclideanFrontierTraceL hΩ u = 0`.
-/
@[grind =]
theorem weightedBoundaryFormL_self_eq_zero_iff (u : W1p volume Ω 2) :
    weightedBoundaryFormL hΩ w hw u u = 0 ↔ euclideanFrontierTraceL hΩ u = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (weightedBoundaryFormL_self_pos hΩ w hw hne).ne' h0,
    fun htr ↦ by
      rw [weightedBoundaryFormL_def, ContinuousLinearMap.bilinearComp_apply, htr, map_zero]⟩

/-- Strict positivity of `weightedBoundaryFormL` on `constOneW1p` for nonempty `Ω`. -/
theorem weightedBoundaryFormL_constOneW1p_self_pos
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    0 < weightedBoundaryFormL hΩ w hw
      (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ))
      (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) :=
  weightedBoundaryFormL_self_pos hΩ w hw (euclideanFrontierTraceL_constOneW1p_ne_zero hΩ hne)

/-- Weighted Robin bilinear form `B_α = weightedGradFormL + α • weightedBoundaryFormL`. -/
def weightedRobinFormL (α : ℝ) : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  bilinAddSmul (weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw)
    (weightedBoundaryFormL hΩ w hw) α

/-- Definitional formula for `weightedRobinFormL`. -/
theorem weightedRobinFormL_def (α : ℝ) :
    weightedRobinFormL hΩ w hw α =
      bilinAddSmul (weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw)
        (weightedBoundaryFormL hΩ w hw) α := by
  rfl

/-- Evaluation of `weightedRobinFormL`. -/
@[simp, grind =]
theorem weightedRobinFormL_apply (α : ℝ) (u v : W1p volume Ω 2) :
    weightedRobinFormL hΩ w hw α u v =
      weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u v +
        α * weightedBoundaryFormL hΩ w hw u v := by
  rw [weightedRobinFormL_def, bilinAddSmul_apply]

/-- Symmetry of `weightedRobinFormL`. -/
theorem weightedRobinFormL_symm (α : ℝ) (u v : W1p volume Ω 2) :
    weightedRobinFormL hΩ w hw α u v = weightedRobinFormL hΩ w hw α v u := by
  rw [weightedRobinFormL_apply, weightedRobinFormL_apply]
  exact congrArg₂ (fun x y ↦ x + α * y)
    (weightedGradFormL_symm Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u v)
    (weightedBoundaryFormL_symm hΩ w hw u v)

end WeightedBoundaryAndRobinForms

/-! ### 2. Stampacchia Modulus Trace and Origin-Reflection Invariance -/

section LatticeTrace

variable {m : ℕ}

private lemma continuous_abs_lp {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Continuous (fun f : Lp ℝ 2 μ ↦ |f|) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; refine HasSolidNorm.solid ?_
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_abs (|f| - |g|), Lp.coeFn_sub |f| |g|, Lp.coeFn_abs f, Lp.coeFn_abs g,
    Lp.coeFn_abs (f - g), Lp.coeFn_sub f g] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, Pi.sub_apply, h3, h4, h5, h6, Pi.sub_apply]; exact abs_abs_sub_abs_le (f x) (g x)

private lemma dense_setOf_exists_continuous_value_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    Dense {u : W1p volume Ω 2 | ∃ f : EuclideanSpace ℝ (Fin m) → ℝ,
      Continuous f ∧ W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f} := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  obtain ⟨_, hLD, hb'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let pushL := W1p.compAffineIsometryEquivL (p := 2) e (euclideanSplitOpens_preimage_eq hm Ω)
  have hsurj : Function.Surjective pushL := fun u ↦
    ⟨W1p.compAffineIsometryEquivL (p := 2) e.symm (euclideanSplitOpens_eq_preimage hm Ω) u,
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm _ _ u⟩
  refine (hsurj.denseRange.comp (W1p.denseRange_restrictL_ofTestFunctionₗ_top ENNReal.ofNat_ne_top
    hLD hb') pushL.continuous).mono ?_
  rintro _ ⟨φ, rfl⟩; refine ⟨fun x ↦ φ (e x), φ.contDiff.continuous.comp e.continuous, ?_⟩
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set _)) (volume.restrict (euclideanSplitOpens hm Ω : Set _)) := by
    have hpre := euclideanSplitOpens_preimage_eq hm Ω
    change (Ω : Set _) = e ⁻¹' (euclideanSplitOpens hm Ω : Set _) at hpre; rw [hpre]
    exact e.measurePreserving.restrict_preimage (euclideanSplitOpens hm Ω).isOpen.measurableSet
  have hae_split : W1p.value (W1p.restrictL (le_top : euclideanSplitOpens hm Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[volume.restrict (euclideanSplitOpens hm Ω : Set _)]
      fun y ↦ (φ : _ → ℝ) y := (W1p.value_restrictL_ae _ _).trans <| by
    rw [W1p.value_ofTestFunctionₗ]
    exact (testFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
      (ae_mono (Measure.restrict_mono (Set.subset_univ _) le_rfl))
  exact (W1p.value_compAffineIsometryEquivL_ae e (euclideanSplitOpens_preimage_eq hm Ω) _).trans
    (hmp.quasiMeasurePreserving.ae hae_split)

/-- **Stampacchia modulus boundary trace identity**: `euclideanFrontierTraceL` commutes with
`W1p.abs` on bounded Lipschitz domains. -/
@[simp, grind =]
theorem euclideanFrontierTraceL_abs {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω 2) :
    euclideanFrontierTraceL hΩ (W1p.abs ENNReal.ofNat_ne_top u) =
      |euclideanFrontierTraceL hΩ u| := by
  have hclosed : IsClosed {v : W1p volume Ω 2 |
      euclideanFrontierTraceL hΩ (W1p.abs ENNReal.ofNat_ne_top v) =
        |euclideanFrontierTraceL hΩ v|} :=
    isClosed_eq ((euclideanFrontierTraceL hΩ).continuous.comp
      (W1p.continuous_abs ENNReal.ofNat_ne_top))
      ((continuous_abs_lp _).comp (euclideanFrontierTraceL hΩ).continuous)
  refine closure_minimal ?_ hclosed
    ((dense_setOf_exists_continuous_value_ae_eq hΩ).closure_eq.symm ▸ mem_univ u)
  rintro v ⟨f, hf, hvf⟩; apply Lp.ext
  have habs_val : W1p.value (W1p.abs ENNReal.ofNat_ne_top v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ |f x| :=
    (W1p.value_abs_ae ENNReal.ofNat_ne_top v).trans (hvf.mono fun _ hx ↦ congrArg abs hx)
  filter_upwards [euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ
      (continuous_abs.comp hf).continuousOn habs_val,
    Lp.coeFn_abs (euclideanFrontierTraceL hΩ v),
    euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ hf.continuousOn hvf] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

/-- Pointwise a.e. boundary trace of `W1p.abs` on `∂Ω`. -/
theorem euclideanFrontierTraceL_abs_ae {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω 2) :
    euclideanFrontierTraceL hΩ (W1p.abs ENNReal.ofNat_ne_top u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ |euclideanFrontierTraceL hΩ u x| := by
  rw [euclideanFrontierTraceL_abs]; exact Lp.coeFn_abs _

/-- Taking `W1p.abs` preserves the diagonal weighted gradient form. -/
@[grind =]
theorem weightedGradFormL_abs_self (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) (u : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw (W1p.abs ENNReal.ofNat_ne_top u)
      (W1p.abs ENNReal.ofNat_ne_top u) = weightedGradFormL Ω hb w hw u u := by
  rw [weightedGradFormL_apply, weightedGradFormL_apply]
  refine integral_congr_ae <| (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top u).mono fun _ hx ↦ ?_
  dsimp only; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx]

/-- Taking `W1p.abs` preserves the diagonal weighted mass form. -/
@[grind =]
theorem weightedMassFormL_abs_self (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) (u : W1p volume Ω 2) :
    weightedMassFormL Ω hb w hw (W1p.abs ENNReal.ofNat_ne_top u)
      (W1p.abs ENNReal.ofNat_ne_top u) = weightedMassFormL Ω hb w hw u u := by
  rw [weightedMassFormL_apply, weightedMassFormL_apply]
  refine integral_congr_ae <| (W1p.value_abs_ae ENNReal.ofNat_ne_top u).mono fun _ hx ↦ ?_
  dsimp only at hx ⊢; rw [hx, mul_assoc, abs_mul_abs_self, ← mul_assoc]

/-- Taking `W1p.abs` preserves the diagonal weighted boundary form. -/
@[grind =]
theorem weightedBoundaryFormL_abs_self {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) (u : W1p volume Ω 2) :
    weightedBoundaryFormL hΩ w hw (W1p.abs ENNReal.ofNat_ne_top u)
      (W1p.abs ENNReal.ofNat_ne_top u) = weightedBoundaryFormL hΩ w hw u u := by
  rw [weightedBoundaryFormL_apply, weightedBoundaryFormL_apply]
  refine integral_congr_ae <| (euclideanFrontierTraceL_abs_ae hΩ u).mono fun _ hx ↦ ?_
  dsimp only at hx ⊢; rw [hx, mul_assoc, abs_mul_abs_self, ← mul_assoc]

/-- Taking `W1p.abs` preserves the diagonal weighted Robin form for every `α : ℝ`. -/
@[grind =]
theorem weightedRobinFormL_abs_self {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) (α : ℝ)
    (u : W1p volume Ω 2) :
    weightedRobinFormL hΩ w hw α (W1p.abs ENNReal.ofNat_ne_top u)
      (W1p.abs ENNReal.ofNat_ne_top u) = weightedRobinFormL hΩ w hw α u u := by
  rw [weightedRobinFormL_apply, weightedRobinFormL_apply]
  exact congrArg₂ (fun x y ↦ x + α * y)
    (weightedGradFormL_abs_self Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u)
    (weightedBoundaryFormL_abs_self hΩ w hw u)

end LatticeTrace

section OriginReflection

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- Set-level preimage invariance of an origin-symmetric domain under negation. -/
theorem sym_eq_neg_preimage
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  ext x; exact ⟨fun hx ↦ hsym x hx, fun hx ↦ by have h := hsym (-x) hx; rwa [neg_neg] at h⟩

section InvolutionAPI

variable (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
  -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))

/-- Canonical linear isometric involution `u(x) ↦ u(-x)` on `W^{1,2}(Ω)` for origin-symmetric `Ω`.
-/
def negW1pL : W1p volume Ω 2 ≃ₗᵢ[ℝ] W1p volume Ω 2 :=
  let g := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv
  let T := W1p.compAffineIsometryEquivL (p := 2) g (sym_eq_neg_preimage hsym)
  have hinv : Function.Involutive T := fun u ↦
    W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g
      (sym_eq_neg_preimage hsym) (sym_eq_neg_preimage hsym) u
  { toLinearEquiv := LinearEquiv.ofInvolutive T.toLinearMap hinv
    norm_map' := fun u ↦ le_antisymm
      (W1p.norm_compAffineIsometryEquivL_le g (sym_eq_neg_preimage hsym) u)
      (calc ‖u‖ = ‖T (T u)‖ := congrArg norm (hinv u).symm
        _ ≤ ‖T u‖ := W1p.norm_compAffineIsometryEquivL_le g (sym_eq_neg_preimage hsym) (T u)) }

/-- Definitional formula for `negW1pL`. -/
theorem negW1pL_def (u : W1p volume Ω 2) :
    negW1pL hsym u = W1p.compAffineIsometryEquivL (p := 2)
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv
      (sym_eq_neg_preimage hsym) u := by rfl

/-- `negW1pL` is an involution on `W^{1,2}(Ω)`. -/
theorem negW1pL_involutive : Function.Involutive (negW1pL hsym) := fun u ↦
  W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv
    (sym_eq_neg_preimage hsym) (sym_eq_neg_preimage hsym) u

/-- Applying `negW1pL` twice returns `u`. -/
@[simp, grind =]
theorem negW1pL_apply_negW1pL (u : W1p volume Ω 2) : negW1pL hsym (negW1pL hsym u) = u :=
  negW1pL_involutive hsym u

/-- `negW1pL` is self-inverse as a linear isometry equivalence. -/
@[simp, grind =]
theorem negW1pL_symm : (negW1pL hsym).symm = negW1pL hsym := by
  ext1 u; exact (negW1pL hsym).symm_apply_eq.mpr (negW1pL_apply_negW1pL hsym u).symm

/-- Almost everywhere on `Ω`, `W1p.value (negW1pL hsym u) x = W1p.value u (-x)`. -/
theorem value_negW1pL_ae (u : W1p volume Ω 2) :
    W1p.value (negW1pL hsym u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ W1p.value u (-x) :=
  W1p.value_compAffineIsometryEquivL_ae
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv
    (sym_eq_neg_preimage hsym) u

/-- Almost everywhere on `Ω`, `W1p.gradient (negW1pL hsym u) x = -W1p.gradient u (-x)`. -/
theorem gradient_negW1pL_ae (u : W1p volume Ω 2) :
    W1p.gradient (negW1pL hsym u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ -W1p.gradient u (-x) :=
  W1p.gradient_compAffineIsometryEquivL_ae
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv
    (sym_eq_neg_preimage hsym) u

include hsym in
private lemma measurePreserving_neg_surface :
    MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m)))
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))
  have hmp_all : MeasurePreserving negE
      (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m)))
      (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))) := by
    refine ⟨negE.continuous.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply negE.continuous.measurable hs]
    have hpre : negE ⁻¹' s = negE.symm '' s := by
      ext x; exact ⟨fun hx ↦ ⟨_, hx, negE.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, mem_preimage, negE.apply_symm_apply]; exact hy⟩
    rw [hpre]; exact negE.symm.isometry.euclideanHausdorffMeasure_image s
  have himg : negE.toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hsym y hy, fun hx ↦ ⟨-x, hsym x hx, neg_neg x⟩⟩
  have hfr : negE ⁻¹' frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    nth_rw 1 [← himg, ← negE.toHomeomorph.image_frontier]; exact negE.injective.preimage_image _
  have hres := hmp_all.restrict_preimage (s := frontier (Ω : Set (EuclideanSpace ℝ (Fin m))))
    isClosed_frontier.measurableSet
  rwa [hfr, ← euclideanSurfaceMeasure_def] at hres

end InvolutionAPI

private lemma measurePreserving_neg_volume
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))
  have h1 := negE.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hpre : (Ω : Set (EuclideanSpace ℝ (Fin m))) = negE ⁻¹' (Ω : Set _) :=
    sym_eq_neg_preimage hsym
  rwa [← hpre] at h1

/-- `constOneW1p` is invariant under `negW1pL`. -/
@[simp, grind =]
theorem negW1pL_constOneW1p (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    negW1pL hsym (constOneW1p Ω hb) = constOneW1p Ω hb := by
  let g := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))).toAffineIsometryEquiv
  have hmp : MeasurePreserving g (volume.restrict (Ω : Set _)) (volume.restrict (Ω : Set _)) := by
    have h1 := g.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    rwa [← sym_eq_neg_preimage hsym] at h1
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_negW1pL_ae hsym (constOneW1p Ω hb),
    hmp.quasiMeasurePreserving.ae (value_constOneW1p_ae Ω hb), value_constOneW1p_ae Ω hb]
    with x h1 h2 h3
  rw [h1]; change W1p.value (constOneW1p Ω hb) (g x) = _; rw [h2, h3]

/-- Almost everywhere on `∂Ω`, `euclideanFrontierTraceL hΩ (negW1pL hsym u) x =
euclideanFrontierTraceL hΩ u (-x)`. -/
theorem euclideanFrontierTraceL_negW1pL_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω 2) :
    euclideanFrontierTraceL hΩ (negW1pL hsym u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ euclideanFrontierTraceL hΩ u (-x) := by
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))
  have hmp_s := measurePreserving_neg_surface hsym
  let compNeg := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ negE hmp_s
  have heq : euclideanFrontierTraceL hΩ (negW1pL hsym u) =
      compNeg (euclideanFrontierTraceL hΩ u) := by
    have hclosed := isClosed_eq ((euclideanFrontierTraceL hΩ).continuous.comp
      (negW1pL hsym).continuous) (compNeg.continuous.comp (euclideanFrontierTraceL hΩ).continuous)
    refine closure_minimal ?_ hclosed
      ((dense_setOf_exists_continuous_value_ae_eq hΩ).closure_eq.symm ▸ mem_univ u)
    rintro v ⟨f, hf, hvf⟩; apply Lp.ext
    have hmp_v := measurePreserving_neg_volume hsym
    have hneg_val : W1p.value (negW1pL hsym v) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ f (-x) :=
      (value_negW1pL_ae hsym v).trans (hmp_v.quasiMeasurePreserving.ae hvf)
    filter_upwards [euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ
        (hf.comp continuous_neg).continuousOn hneg_val,
      Lp.coeFn_compMeasurePreserving (euclideanFrontierTraceL hΩ v) hmp_s,
      hmp_s.quasiMeasurePreserving.ae
        (euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ hf.continuousOn hvf)] with x h1 h2 h3
    change _ = (Lp.compMeasurePreserving negE hmp_s (euclideanFrontierTraceL hΩ v)) x
    dsimp only [Function.comp_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3]; rfl
  rw [heq]; exact Lp.coeFn_compMeasurePreserving (euclideanFrontierTraceL hΩ u) hmp_s

private lemma integral_negE_congr {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hmp : MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) μ μ)
    {F G : EuclideanSpace ℝ (Fin m) → ℝ} (hae : F =ᵐ[μ] fun x ↦ G (-x)) :
    ∫ x, F x ∂μ = ∫ y, G y ∂μ :=
  (integral_congr_ae hae).trans <|
    hmp.integral_comp (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin m))).toHomeomorph.measurableEmbedding G

/-- Even-weight invariance of `weightedGradFormL` under `negW1pL`. -/
theorem weightedGradFormL_negW1pL (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x)
    (u v : W1p volume Ω 2) :
    weightedGradFormL Ω hb w hw (negW1pL hsym u) (negW1pL hsym v) =
      weightedGradFormL Ω hb w hw u v := by
  rw [weightedGradFormL_apply, weightedGradFormL_apply]
  refine integral_negE_congr (measurePreserving_neg_volume hsym) ?_
  filter_upwards [gradient_negW1pL_ae hsym u, gradient_negW1pL_ae hsym v,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hu hv hx
  rw [hu, hv, inner_neg_neg, hw_even x (subset_closure hx)]

/-- Even-weight invariance of `weightedMassFormL` under `negW1pL`. -/
theorem weightedMassFormL_negW1pL (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x)
    (u v : W1p volume Ω 2) :
    weightedMassFormL Ω hb w hw (negW1pL hsym u) (negW1pL hsym v) =
      weightedMassFormL Ω hb w hw u v := by
  rw [weightedMassFormL_apply, weightedMassFormL_apply]
  refine integral_negE_congr (measurePreserving_neg_volume hsym) ?_
  filter_upwards [value_negW1pL_ae hsym u, value_negW1pL_ae hsym v,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hu hv hx
  rw [hu, hv, hw_even x (subset_closure hx)]

/-- Even-weight invariance of `weightedBoundaryFormL` under `negW1pL`. -/
theorem weightedBoundaryFormL_negW1pL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x)
    (u v : W1p volume Ω 2) :
    weightedBoundaryFormL hΩ w hw (negW1pL hsym u) (negW1pL hsym v) =
      weightedBoundaryFormL hΩ w hw u v := by
  have hae_fr : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))),
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  rw [weightedBoundaryFormL_apply, weightedBoundaryFormL_apply]
  refine integral_negE_congr (measurePreserving_neg_surface hsym) ?_
  filter_upwards [euclideanFrontierTraceL_negW1pL_ae hΩ hsym u,
    euclideanFrontierTraceL_negW1pL_ae hΩ hsym v, hae_fr] with x hu hv hx
  rw [hu, hv, hw_even x (frontier_subset_closure hx)]

/-- Even-weight invariance of `weightedRobinFormL` under `negW1pL`. -/
theorem weightedRobinFormL_negW1pL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))), -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x)
    (α : ℝ) (u v : W1p volume Ω 2) :
    weightedRobinFormL hΩ w hw α (negW1pL hsym u) (negW1pL hsym v) =
      weightedRobinFormL hΩ w hw α u v := by
  rw [weightedRobinFormL_apply, weightedRobinFormL_apply]
  exact congrArg₂ (fun x y ↦ x + α * y)
    (weightedGradFormL_negW1pL (Ω := Ω) (isBounded_of_isBoundedLipschitzDomain hΩ)
      hsym w hw hw_even u v)
    (weightedBoundaryFormL_negW1pL hΩ hsym w hw hw_even u v)

end OriginReflection

/-! ### 3. Weighted Young Trace Inequality, Shifted Robin Coercivity, and `L²(Ω; w dx)` Embedding
-/

section Coercivity

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
  (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

private lemma weightedGradFormL_lower {w₀ : ℝ}
    (hlow : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w₀ ≤ w x) (u : W1p volume Ω 2) :
    w₀ * ‖W1p.gradient u‖ ^ 2 ≤
      weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u := by
  rw [weightedGradFormL_apply]
  exact const_mul_norm_sq_le_integral_weighted_inner
    (hw.memLp_top_volume (isBounded_of_isBoundedLipschitzDomain hΩ))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hlow x (subset_closure hx)) _

private lemma weightedMassFormL_lower {w₀ : ℝ}
    (hlow : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w₀ ≤ w x) (u : W1p volume Ω 2) :
    w₀ * ‖W1p.value u‖ ^ 2 ≤
      weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u := by
  rw [weightedMassFormL_apply]
  exact const_mul_norm_sq_le_integral_weighted_mul
    (hw.memLp_top_volume (isBounded_of_isBoundedLipschitzDomain hΩ))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hlow x (subset_closure hx)) _

private lemma weightedBoundaryFormL_upper {w₁ : ℝ}
    (hup : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w x ≤ w₁) (u : W1p volume Ω 2) :
    weightedBoundaryFormL hΩ w hw u u ≤ w₁ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2 := by
  rw [weightedBoundaryFormL_apply]
  refine integral_weighted_mul_le_const_mul_norm_sq
    (hw.memLp_top_surface (isBounded_of_isBoundedLipschitzDomain hΩ)) ?_ _
  rw [euclideanSurfaceMeasure_def]
  exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
    hup x (frontier_subset_closure hx)

private lemma young_trace_amgm {K δ a b : ℝ} (hδ : 0 < δ) :
    K ^ 2 * a * b ≤ δ * b ^ 2 + (K ^ 4 / (4 * δ)) * a ^ 2 := by
  have h4δ : 0 < 4 * δ := by positivity
  refine le_of_mul_le_mul_left ?_ h4δ
  have h1 : 4 * δ * (δ * b ^ 2 + (K ^ 4 / (4 * δ)) * a ^ 2) - 4 * δ * (K ^ 2 * a * b) =
      (2 * δ * b - K ^ 2 * a) ^ 2 := by
    field_simp; ring
  linarith [sq_nonneg (2 * δ * b - K ^ 2 * a)]

private lemma young_trace_step {K δ a b g t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hδ : 0 < δ) (htr : t ≤ K * √a * √b) (hnorm : b ^ 2 = a ^ 2 + g ^ 2) :
    t ^ 2 ≤ δ * g ^ 2 + (δ + K ^ 4 / (4 * δ)) * a ^ 2 := by
  have htr_sq : t ^ 2 ≤ K ^ 2 * a * b :=
    (pow_le_pow_left₀ ht htr 2).trans_eq <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hamgm : K ^ 2 * a * b ≤ δ * (a ^ 2 + g ^ 2) + (K ^ 4 / (4 * δ)) * a ^ 2 := by
    rw [← hnorm]; exact young_trace_amgm hδ
  linarith

/-- **Weighted Young trace inequality**: for every `ε > 0`, there exists `C_ε ≥ 0` such that
`∫_{∂Ω} w (γ_Ω u)² ≤ ε ∫_Ω w ‖∇u‖² + C_ε ∫_Ω w u²` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_weightedBoundaryFormL_le_mul_weightedGradFormL_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 2,
      weightedBoundaryFormL hΩ w hw u u ≤
        ε * weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u +
          C * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u := by
  obtain ⟨w₀, w₁, hw₀, hw₀₁, hbd⟩ := hw.exists_bounds (isBounded_of_isBoundedLipschitzDomain hΩ)
  have hw₁ : 0 < w₁ := hw₀.trans_le hw₀₁
  obtain ⟨K, _, htr⟩ := exists_norm_euclideanFrontierTraceL_le_mul_rpow hΩ
  let δ : ℝ := ε * w₀ / w₁; have hδ : 0 < δ := by positivity
  let C : ℝ := (w₁ / w₀) * (δ + K ^ 4 / (4 * δ))
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  have htr' : ‖euclideanFrontierTraceL hΩ u‖ ≤
      K * √‖W1p.value u‖ * √‖u‖ := by
    have h0 := htr u; rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h0
  have ht_comb := young_trace_step (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ htr'
    (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u)
  have hc1 : w₁ * δ = ε * w₀ := mul_div_cancel₀ _ hw₁.ne'
  have hc2 : w₁ * (δ + K ^ 4 / (4 * δ)) = C * w₀ := by
    dsimp only [C]; rw [mul_comm _ w₀, ← mul_assoc, mul_div_cancel₀ _ hw₀.ne', mul_comm]
  have hbu := weightedBoundaryFormL_upper hΩ w hw (fun x hx ↦ (hbd x hx).2) u
  have hgu := weightedGradFormL_lower hΩ w hw (fun x hx ↦ (hbd x hx).1) u
  have hmu := weightedMassFormL_lower hΩ w hw (fun x hx ↦ (hbd x hx).1) u
  have hwt : w₁ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2 ≤
      ε * (w₀ * ‖W1p.gradient u‖ ^ 2) + C * (w₀ * ‖W1p.value u‖ ^ 2) := by
    calc w₁ * ‖euclideanFrontierTraceL hΩ u‖ ^ 2
        ≤ w₁ * (δ * ‖W1p.gradient u‖ ^ 2 + (δ + K ^ 4 / (4 * δ)) * ‖W1p.value u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ht_comb hw₁.le
      _ = (w₁ * δ) * ‖W1p.gradient u‖ ^ 2 +
            (w₁ * (δ + K ^ 4 / (4 * δ))) * ‖W1p.value u‖ ^ 2 := by ring
      _ = ε * (w₀ * ‖W1p.gradient u‖ ^ 2) + C * (w₀ * ‖W1p.value u‖ ^ 2) := by
          rw [hc1, hc2]; ring
  exact hbu.trans <| hwt.trans <| add_le_add (mul_le_mul_of_nonneg_left hgu hε.le)
    (mul_le_mul_of_nonneg_left hmu (by positivity))

private lemma coercivity_algebra {w₀ α C ε G M_u B_u vg vv : ℝ}
    (hG_nn : 0 ≤ G) (hM_nn : 0 ≤ M_u) (hB_nn : 0 ≤ B_u) (halpha_eps : |α| * ε ≤ 1 / 2)
    (hyoung : B_u ≤ ε * G + C * M_u) (hgu : w₀ * vg ≤ G) (hmu : w₀ * vv ≤ M_u) :
    w₀ / 2 * (vv + vg) ≤ G + α * B_u + (|α| * C + 1) * M_u := by
  have h1 : -(α * B_u) ≤ |α| * B_u := by
    have hneg := mul_le_mul_of_nonneg_right (neg_le_abs α) hB_nn
    linarith
  have h2 : |α| * B_u ≤ (|α| * ε) * G + (|α| * C) * M_u := by
    have h := mul_le_mul_of_nonneg_left hyoung (abs_nonneg α)
    rwa [mul_add, ← mul_assoc, ← mul_assoc] at h
  have h3 : (|α| * ε) * G ≤ (1 / 2) * G := mul_le_mul_of_nonneg_right halpha_eps hG_nn
  have hgu2 : w₀ / 2 * vg ≤ (1 / 2) * G := by linarith
  have hmu2 : w₀ / 2 * vv ≤ (1 / 2) * M_u := by linarith
  have hM2 : (1 / 2) * M_u ≤ M_u := by linarith
  have hadd : G + α * B_u + (|α| * C + 1) * M_u =
      (1 / 2) * G + M_u + ((1 / 2) * G - (|α| * ε) * G) +
        ((|α| * ε) * G + (|α| * C) * M_u - |α| * B_u) + (|α| * B_u + α * B_u) := by ring
  linarith

/-- **Shifted weighted Robin coercivity**: for every `α : ℝ`, there exists `M > 0` such that
`bilinAddSmul (weightedRobinFormL hΩ w hw α) (weightedMassFormL Ω hΩ.isBounded w hw) M` is
coercive on `W^{1,2}(Ω)`. -/
theorem exists_pos_isCoercive_weightedRobinFormL_add_smul_mass (α : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      IsCoercive (bilinAddSmul (weightedRobinFormL hΩ w hw α)
        (weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw) M) := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds (isBounded_of_isBoundedLipschitzDomain hΩ)
  let ε : ℝ := (2 * (|α| + 1))⁻¹
  obtain ⟨C, hC, hyoung⟩ :=
    exists_weightedBoundaryFormL_le_mul_weightedGradFormL_add hΩ w hw (by positivity : 0 < ε)
  refine ⟨|α| * C + 1, by positivity, w₀ / 2, half_pos hw₀, fun u ↦ ?_⟩
  have halpha_eps : |α| * ε ≤ 1 / 2 := by
    dsimp only [ε]; rw [mul_inv_le_iff₀ (by positivity)]; linarith [abs_nonneg α]
  have halg := coercivity_algebra
    (weightedGradFormL_self_nonneg Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u)
    (weightedMassFormL_self_nonneg Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u)
    (weightedBoundaryFormL_self_nonneg hΩ w hw u)
    halpha_eps (hyoung u)
    (weightedGradFormL_lower hΩ w hw (fun x hx ↦ (hbd x hx).1) u)
    (weightedMassFormL_lower hΩ w hw (fun x hx ↦ (hbd x hx).1) u)
  have hnorm : w₀ / 2 * ‖u‖ * ‖u‖ =
      w₀ / 2 * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
    rw [mul_assoc, ← sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hrhs : bilinAddSmul (weightedRobinFormL hΩ w hw α)
        (weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw)
        (|α| * C + 1) u u =
      weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u +
        α * weightedBoundaryFormL hΩ w hw u u +
        (|α| * C + 1) * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u :=
    (bilinAddSmul_apply (weightedRobinFormL hΩ w hw α)
      (weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw)
      (|α| * C + 1) u u).trans
      (congrArg (· + (|α| * C + 1) *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u)
        (weightedRobinFormL_apply hΩ w hw α u u))
  exact hnorm.symm ▸ hrhs.symm ▸ halg

end Coercivity

section WeightedL2Embedding

variable {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
  (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

/-- Weighted Lebesgue volume measure `(volume.withDensity (ENNReal.ofReal ∘ w)).restrict Ω`. -/
def weightedVolumeMeasure : Measure (EuclideanSpace ℝ (Fin m)) :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))

/-- Definitional formula for `weightedVolumeMeasure`. -/
theorem weightedVolumeMeasure_def :
    weightedVolumeMeasure Ω w = (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin m))) := by rfl

include hb hw

/-- Upper domination of `weightedVolumeMeasure` by restricted Lebesgue volume. -/
theorem weightedVolumeMeasure_le_smul :
    ∃ w₁ : ℝ≥0∞, w₁ ≠ ⊤ ∧
      weightedVolumeMeasure Ω w ≤ w₁ • volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨_, w₁, _, _, hbd⟩ := hw.exists_bounds hb
  refine ⟨ENNReal.ofReal w₁, ENNReal.ofReal_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [weightedVolumeMeasure_def, restrict_withDensity Ω.isOpen.measurableSet,
    withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono_ae (by fun_prop) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx _
  exact ENNReal.ofReal_le_ofReal (hbd x (subset_closure hx)).2

/-- Lower domination of restricted Lebesgue volume by `weightedVolumeMeasure`. -/
theorem volume_restrict_le_smul_weightedVolumeMeasure :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≤ c • weightedVolumeMeasure Ω w := by
  obtain ⟨w₀, _, hw₀, _, hbd⟩ := hw.exists_bounds hb
  refine ⟨ENNReal.ofReal w₀⁻¹, ENNReal.ofReal_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [weightedVolumeMeasure_def, restrict_withDensity Ω.isOpen.measurableSet, smul_apply,
    smul_eq_mul, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) s =
      ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) by
        rw [setLIntegral_one]]
  refine setLIntegral_mono_ae (aemeasurable_const.mul
    (((hw.1.mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw₀.le)]
  exact ENNReal.one_le_ofReal.mpr <| (inv_mul_cancel₀ hw₀.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (hbd x (subset_closure hx)).1 (inv_nonneg.mpr hw₀.le))

/-- Equivalence of a.e. predicates under `weightedVolumeMeasure` and restricted Lebesgue volume. -/
theorem ae_weightedVolumeMeasure_iff {p : EuclideanSpace ℝ (Fin m) → Prop} :
    (∀ᵐ x ∂weightedVolumeMeasure Ω w, p x) ↔
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))), p x) := by
  obtain ⟨_, _, hle1⟩ := weightedVolumeMeasure_le_smul Ω hb w hw
  obtain ⟨_, _, hle2⟩ := volume_restrict_le_smul_weightedVolumeMeasure Ω hb w hw
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h := hle2 {x | ¬ p x}; rw [smul_apply, ae_iff.mp hp, smul_zero] at h
    exact ae_iff.mpr (le_antisymm h zero_le)
  · have h := hle1 {x | ¬ p x}; rw [smul_apply, ae_iff.mp hp, smul_zero] at h
    exact ae_iff.mpr (le_antisymm h zero_le)

/-- Canonical continuous linear equivalence `L²(Ω, dx) ≃L[ℝ] L²(Ω; w dx)`. -/
def weightedL2Equiv :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≃L[ℝ]
      Lp ℝ 2 (weightedVolumeMeasure Ω w) :=
  let h1 := (weightedVolumeMeasure_le_smul Ω hb w hw).choose_spec
  let h2 := (volume_restrict_le_smul_weightedVolumeMeasure Ω hb w hw).choose_spec
  ContinuousLinearEquiv.ofContinuousLinearMap
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h1.1 h1.2)
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h2.1 h2.2)
    (ContinuousLinearMap.ext fun f ↦ Lp.ext <|
      (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h1.1 h1.2 _).trans <|
        (ae_weightedVolumeMeasure_iff Ω hb w hw).mpr <|
          Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h2.1 h2.2 f)
    (ContinuousLinearMap.ext fun f ↦ Lp.ext <|
      (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h2.1 h2.2 _).trans <|
        (ae_weightedVolumeMeasure_iff Ω hb w hw).mp <|
          Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h1.1 h1.2 f)

/-- Definitional formula for `weightedL2Equiv` on functions. -/
theorem weightedL2Equiv_def (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    weightedL2Equiv Ω hb w hw f =
      Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2)
        (weightedVolumeMeasure_le_smul Ω hb w hw).choose_spec.1
        (weightedVolumeMeasure_le_smul Ω hb w hw).choose_spec.2 f := by rfl

/-- Almost everywhere on `Ω`, `weightedL2Equiv` preserves representatives. -/
theorem coeFn_weightedL2Equiv_ae
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    (weightedL2Equiv Ω hb w hw f : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[weightedVolumeMeasure Ω w]
      f := by
  let h1 := (weightedVolumeMeasure_le_smul Ω hb w hw).choose_spec
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) h1.1 h1.2 f

/-- Canonical continuous linear embedding `W^{1,2}(Ω) →L[ℝ] L²(Ω; w dx)`. -/
def weightedValueL : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (weightedVolumeMeasure Ω w) :=
  (weightedL2Equiv Ω hb w hw).toContinuousLinearMap.comp
    (W1p.value (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `weightedValueL`. -/
theorem weightedValueL_def :
    weightedValueL Ω hb w hw =
      (weightedL2Equiv Ω hb w hw).toContinuousLinearMap.comp
        (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Almost everywhere on `Ω`, `weightedValueL` agrees with `W1p.value`. -/
theorem coeFn_weightedValueL_ae (u : W1p volume Ω 2) :
    (weightedValueL Ω hb w hw u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[weightedVolumeMeasure Ω w]
      W1p.value u := by
  rw [weightedValueL_def, ContinuousLinearMap.comp_apply]
  exact coeFn_weightedL2Equiv_ae Ω hb w hw (W1p.value u)

/-- Inner product in `L²(Ω; w dx)` of `weightedValueL` equals `weightedMassFormL`. -/
@[simp, grind =]
theorem inner_weightedValueL (u v : W1p volume Ω 2) :
    ⟪weightedValueL Ω hb w hw u, weightedValueL Ω hb w hw v⟫_ℝ =
      weightedMassFormL Ω hb w hw u v := by
  rw [L2.inner_def, weightedMassFormL_apply]
  have h1 : ∫ x, ⟪weightedValueL Ω hb w hw u x, weightedValueL Ω hb w hw v x⟫_ℝ
        ∂weightedVolumeMeasure Ω w =
      ∫ x, W1p.value u x * W1p.value v x ∂weightedVolumeMeasure Ω w := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedValueL_ae Ω hb w hw u,
      coeFn_weightedValueL_ae Ω hb w hw v] with x hu hv
    rw [hu, hv, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [h1, weightedVolumeMeasure_def, restrict_withDensity Ω.isOpen.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀
      (((hw.1.mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hw.2 x (subset_closure hx)).le, smul_eq_mul, mul_assoc]

/-- **Dense range** of `weightedValueL` in `L²(Ω; w dx)`. -/
theorem denseRange_weightedValueL : DenseRange (weightedValueL Ω hb w hw) := by
  have hval_dense : DenseRange (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono (by
      rintro _ ⟨u, rfl⟩; exact ⟨(u : W1p volume Ω 2), (W1p0.valueL_apply u).symm⟩)
  exact (weightedL2Equiv Ω hb w hw).surjective.denseRange.comp hval_dense
    (weightedL2Equiv Ω hb w hw).continuous

/-- **Infinite-dimensionality** of `L²(Ω; w dx)` on nonempty bounded open `Ω ⊆ ℝᵐ` (`0 < m`). -/
theorem not_finiteDimensional_weightedL2 (hm : 0 < m)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; intro hfin
  have hfin_vol : FiniteDimensional ℝ
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) :=
    Module.Finite.equiv (weightedL2Equiv Ω hb w hw).symm.toLinearEquiv
  exact W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hne
    (Module.Finite.of_injective (W1p.value (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
      W1p.value_injective)

end WeightedL2Embedding

/-- **Compactness** of `weightedValueL` on bounded Lipschitz domains. -/
theorem isCompactOperator_weightedValueL {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w) :
    IsCompactOperator (weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw) :=
  (isCompactOperator_valueL_of_isBoundedLipschitzDomain hΩ).clm_comp
    (weightedL2Equiv Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw).toContinuousLinearMap

end TauCeti.PDE

end
