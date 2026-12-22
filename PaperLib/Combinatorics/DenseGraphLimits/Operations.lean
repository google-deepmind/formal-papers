module

public import TauCeti.Combinatorics.DenseGraphLimits.Counting
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs

import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Algebraic and Metric Operations on Graphons

Although the space of graphons on a probability space `(Ω, μ)` is not closed under arbitrary real
linear combinations, it supports three fundamental operations that preserve symmetry, joint
measurability, and `[0, 1]`-valuedness:

1. **Complementation and self-complementarity** (`Graphon.compl`, `Graphon.IsSelfComplementary`):
   pointwise reflection `W.compl x y = 1 - W x y`, which reverses edge presence, negates symmetric
   kernel and overlaid differences, acts as an involutive cut-distance isometry descending to
   `graphonSpaceComplEquiv : GraphonSpace Ω μ ≃ᵢ GraphonSpace Ω μ`, forces edge density `1 / 2` on
   self-complementary graphons, and satisfies Goodman's monochromatic triangle identity with its
   sharp `1 / 4` Ramsey lower bound.
2. **Convex combinations** (`Graphon.convexComb`): affine interpolation
   `(1 - t) * U x y + t * W x y` for `t ∈ [0, 1]`, commuting with pullback and complementation,
   acting linearly on underlying symmetric kernels, and satisfying joint cut-norm convexity,
   convexity of cut distance to constant graphons, and affine edge density.
3. **Tensor (Kronecker) products** (`Graphon.tensor`): multiplicative tensor product
   `(U.tensor W) p q = U p.1 q.1 * W p.2 q.2` on `(Ω₁ × Ω₂, μ₁.prod μ₂)`, multiplying constant
   parameters and homomorphism densities `t(F, U ⊗ W) = t(F, U) * t(F, W)`, commuting up to
   vanishing cut distance, and satisfying cross-carrier cut-distance subadditivity.

## Main declarations

- `TauCeti.DenseGraphLimits.Graphon.compl`, `TauCeti.DenseGraphLimits.edgeFactor_compl`,
  `TauCeti.DenseGraphLimits.Graphon.IsSelfComplementary`: complement, edge-factor formula, and
  self-complementarity predicate.
- `TauCeti.DenseGraphLimits.Graphon.convexComb`, `TauCeti.DenseGraphLimits.Graphon.tensor`,
  `TauCeti.DenseGraphLimits.edgeFactor_tensor`: `t`-convex combinations and tensor products.
- `TauCeti.DenseGraphLimits.cutNorm_compl_sub_compl`,
  `TauCeti.DenseGraphLimits.overlayDiff_compl_compl`,
  `TauCeti.DenseGraphLimits.cutDist_compl_compl`, `TauCeti.DenseGraphLimits.isometry_compl`,
  `TauCeti.DenseGraphLimits.graphonSpaceComplEquiv`,
  `TauCeti.DenseGraphLimits.Graphon.isSelfComplementary_congr`,
  `TauCeti.DenseGraphLimits.homDensity_top_fin_two_compl`,
  `TauCeti.DenseGraphLimits.Graphon.IsSelfComplementary.homDensity_top_fin_two_eq_half`:
  involutive cut-distance isometry of complementation and self-complementary edge density.
- `TauCeti.DenseGraphLimits.homDensity_top_fin_three_add_compl`,
  `TauCeti.DenseGraphLimits.one_fourth_le_homDensity_top_fin_three_add_compl`,
  `TauCeti.DenseGraphLimits.homDensity_top_fin_three_add_compl_const_half`: Goodman's monochromatic
  triangle formula and the sharp `1 / 4` Ramsey bound.
- `TauCeti.DenseGraphLimits.Graphon.toSymmKernel_convexComb`,
  `TauCeti.DenseGraphLimits.cutNorm_convexComb_sub_convexComb_le`,
  `TauCeti.DenseGraphLimits.cutNorm_convexComb_sub_le`,
  `TauCeti.DenseGraphLimits.cutDist_convexComb_const_right_le`,
  `TauCeti.DenseGraphLimits.homDensity_top_fin_two_convexComb`: kernel linearity, cut-norm and
  constant-target cut-distance convexity, and affine edge density for convex combinations.
- `TauCeti.DenseGraphLimits.Graphon.tensor_const`, `TauCeti.DenseGraphLimits.homDensity_tensor`,
  `TauCeti.DenseGraphLimits.cutDist_tensor_comm_eq_zero`,
  `TauCeti.DenseGraphLimits.cutDist_tensor_left_le`,
  `TauCeti.DenseGraphLimits.cutDist_tensor_right_le`,
  `TauCeti.DenseGraphLimits.cutDist_tensor_le_add`: homomorphism-density multiplicativity,
  commutativity up to cut distance zero, and cross-carrier cut-distance subadditivity.
- `TauCeti.DenseGraphLimits.isSelfComplementary_const_half`,
  `TauCeti.DenseGraphLimits.not_isSelfComplementary_const_zero`,
  `TauCeti.DenseGraphLimits.exists_isSelfComplementary`,
  `TauCeti.DenseGraphLimits.exists_not_isSelfComplementary`: non-vacuity and separation witnesses.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-! ### Definitions of complement, convex combination, and tensor product -/

section Definitions

namespace Graphon

section SingleCarrier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The **complement** of a graphon `W` on `(Ω, μ)`, defined pointwise by
`W.compl x y = 1 - W x y`. -/
def compl (W : Graphon Ω μ) : Graphon Ω μ where
  toFun x y := 1 - W x y
  symm' x y := by rw [W.symm]
  meas' := (measurable_const (a := (1 : ℝ))).sub W.measurable
  bdd' := ⟨1, fun x y ↦ abs_le.2 ⟨by linarith [W.le_one x y], by linarith [W.nonneg x y]⟩⟩
  mem01' x y := ⟨sub_nonneg.2 (W.le_one x y), sub_le_self _ (W.nonneg x y)⟩

/-- Underlying-function characterization of `Graphon.compl`. -/
theorem compl_def (W : Graphon Ω μ) : ⇑W.compl = fun x y ↦ 1 - W x y := by rfl

/-- Evaluating the complement graphon at `(x, y)` gives `1 - W x y`. -/
@[simp, grind =]
theorem compl_apply (W : Graphon Ω μ) (x y : Ω) : W.compl x y = 1 - W x y := by rfl

/-- A graphon `W` is **self-complementary** if its coupling cut distance to its complement
vanishes: `cutDist W W.compl = 0`. -/
def IsSelfComplementary (W : Graphon Ω μ) : Prop :=
  cutDist W W.compl = 0

/-- Definitional unfolding of `Graphon.IsSelfComplementary`. -/
theorem isSelfComplementary_def (W : Graphon Ω μ) :
    W.IsSelfComplementary = (cutDist W W.compl = 0) := by rfl

/-- A graphon is self-complementary if and only if its cut distance to its complement vanishes. -/
@[simp, grind =]
theorem isSelfComplementary_iff (W : Graphon Ω μ) :
    W.IsSelfComplementary ↔ cutDist W W.compl = 0 := by rfl

/-- The **`t`-convex combination** of two graphons `U` and `W` on a common probability space
`(Ω, μ)` for `t : I`, defined pointwise by `(1 - t) * U x y + t * W x y`. -/
def convexComb (t : I) (U W : Graphon Ω μ) : Graphon Ω μ where
  toFun x y := (1 - (t : ℝ)) * U x y + (t : ℝ) * W x y
  symm' x y := by rw [U.symm, W.symm]
  meas' := (U.measurable.const_mul (1 - (t : ℝ))).add (W.measurable.const_mul (t : ℝ))
  bdd' := ⟨1, fun x y ↦ by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
    have hlo : 0 ≤ (1 - (t : ℝ)) * U x y + (t : ℝ) * W x y :=
      add_nonneg (mul_nonneg ht1 (U.nonneg x y)) (mul_nonneg ht0 (W.nonneg x y))
    have hhi : (1 - (t : ℝ)) * U x y + (t : ℝ) * W x y ≤ 1 :=
      (add_le_add (mul_le_mul_of_nonneg_left (U.le_one x y) ht1)
        (mul_le_mul_of_nonneg_left (W.le_one x y) ht0)).trans_eq (by ring)
    exact abs_le.2 ⟨by linarith, hhi⟩⟩
  mem01' x y := by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
    exact ⟨add_nonneg (mul_nonneg ht1 (U.nonneg x y)) (mul_nonneg ht0 (W.nonneg x y)),
      (add_le_add (mul_le_mul_of_nonneg_left (U.le_one x y) ht1)
        (mul_le_mul_of_nonneg_left (W.le_one x y) ht0)).trans_eq (by ring)⟩

/-- Underlying-function characterization of `Graphon.convexComb`. -/
theorem convexComb_def (t : I) (U W : Graphon Ω μ) :
    ⇑(convexComb t U W) = fun x y ↦ (1 - (t : ℝ)) * U x y + (t : ℝ) * W x y := by rfl

/-- Evaluating `Graphon.convexComb t U W` at `(x, y)` gives `(1 - t) * U x y + t * W x y`. -/
@[simp, grind =]
theorem convexComb_apply (t : I) (U W : Graphon Ω μ) (x y : Ω) :
    convexComb t U W x y = (1 - (t : ℝ)) * U x y + (t : ℝ) * W x y := by rfl

end SingleCarrier

section ProductCarrier

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- The **tensor (Kronecker) product** of graphons `U` on `(Ω₁, μ₁)` and `W` on `(Ω₂, μ₂)`,
forming a graphon on `(Ω₁ × Ω₂, μ₁.prod μ₂)` with pointwise value `U p.1 q.1 * W p.2 q.2`. -/
def tensor (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    Graphon (Ω₁ × Ω₂) (μ₁.prod μ₂) where
  toFun p q := U p.1 q.1 * W p.2 q.2
  symm' p q := by rw [U.symm, W.symm]
  meas' := (U.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).mul
    (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  bdd' := ⟨1, fun p q ↦ by
    have hmem := unitInterval.mul_mem (U.mem_Icc p.1 q.1) (W.mem_Icc p.2 q.2)
    exact abs_le.2 ⟨by linarith [hmem.1], hmem.2⟩⟩
  mem01' p q := unitInterval.mul_mem (U.mem_Icc p.1 q.1) (W.mem_Icc p.2 q.2)

/-- Underlying-function characterization of `Graphon.tensor`. -/
theorem tensor_def (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    ⇑(U.tensor W) = fun p q ↦ U p.1 q.1 * W p.2 q.2 := by rfl

/-- Evaluating `U.tensor W` at `(p, q)` gives `U p.1 q.1 * W p.2 q.2`. -/
@[simp, grind =]
theorem tensor_apply (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (p q : Ω₁ × Ω₂) :
    U.tensor W p q = U p.1 q.1 * W p.2 q.2 := by rfl

end ProductCarrier

end Graphon

section EdgeFactorOps

variable {V : Type*}

/-- On any edge `e : Sym2 V`, the edge factor of the complement graphon `W.compl` equals
`1 - edgeFactor W x e`. -/
@[simp]
theorem edgeFactor_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) (x : V → Ω) (e : Sym2 V) :
    edgeFactor W.compl x e = 1 - edgeFactor W x e := by
  induction e using Sym2.ind with | _ a b => simp

/-- On any edge `e : Sym2 V`, the edge factor of the tensor product `U.tensor W` factors as the
product of the coordinate edge factors of `U` and `W`. -/
@[simp]
theorem edgeFactor_tensor {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (z : V → Ω₁ × Ω₂) (e : Sym2 V) :
    edgeFactor (U.tensor W) z e =
      edgeFactor U (fun v ↦ (z v).1) e * edgeFactor W (fun v ↦ (z v).2) e := by
  induction e using Sym2.ind with | _ a b => simp

end EdgeFactorOps

end Definitions

/-! ### Involutive cut-distance isometry of complementation and self-complementarity -/

section ComplementIsometry

section ConstCompl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complement of the constant graphon with parameter `p : I` is the constant graphon with
parameter `unitInterval.symm p` (`1 - p`). -/
@[simp]
theorem Graphon.compl_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) :
    (Graphon.const μ p).compl = Graphon.const μ (unitInterval.symm p) := by
  ext x y; simp

end ConstCompl

section SingleCarrier

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Graphon complementation is involutive: `(W.compl).compl = W`. -/
@[simp]
theorem Graphon.compl_compl (W : Graphon Ω μ) : W.compl.compl = W := by
  ext x y; simp

/-- Complementation commutes with pullback along a measurable map. -/
@[simp]
theorem Graphon.compl_comap (W : Graphon Ω μ) {f : Ω' → Ω} (hf : Measurable f)
    (ν : Measure Ω') [IsProbabilityMeasure ν] :
    (W.comap f hf ν).compl = W.compl.comap f hf ν := by
  ext x y; simp

/-- Subtracting two complement graphons negates the difference of their underlying symmetric
kernels. -/
theorem Graphon.toSymmKernel_compl_sub_compl (U W : Graphon Ω μ) :
    U.compl.toSymmKernel - W.compl.toSymmKernel = -(U.toSymmKernel - W.toSymmKernel) := by
  ext x y
  simp only [SymmKernel.coe_sub, SymmKernel.coe_neg, Pi.sub_apply, Pi.neg_apply,
    Graphon.coe_toSymmKernel, Graphon.compl_apply]
  ring

/-- Complementation preserves the cut norm of differences on a common probability space. -/
@[simp]
theorem cutNorm_compl_sub_compl (U W : Graphon Ω μ) :
    cutNorm μ (U.compl.toSymmKernel - W.compl.toSymmKernel) =
      cutNorm μ (U.toSymmKernel - W.toSymmKernel) := by
  rw [Graphon.toSymmKernel_compl_sub_compl, cutNorm_neg]

end SingleCarrier

section CrossCarrier

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Taking complements negates the overlaid difference kernel along every measure `π` on
`Ω₁ × Ω₂`. -/
@[simp]
theorem overlayDiff_compl_compl (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    (π : Measure (Ω₁ × Ω₂)) :
    overlayDiff U.compl W.compl π = -overlayDiff U W π := by
  ext p q
  simp only [overlayDiff_apply, SymmKernel.coe_neg, Pi.neg_apply, Graphon.compl_apply]
  ring

/-- Complementation is a cross-carrier cut-distance isometry:
`cutDist U.compl W.compl = cutDist U W`. -/
@[simp]
theorem cutDist_compl_compl (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    cutDist U.compl W.compl = cutDist U W := by
  refine le_antisymm ?_ ?_
  · refine le_cutDist U W fun π hπ ↦ ?_
    let _ := hπ.isFiniteMeasure
    exact (cutDist_le U.compl W.compl hπ).trans_eq (by rw [overlayDiff_compl_compl, cutNorm_neg])
  · refine le_cutDist U.compl W.compl fun π hπ ↦ ?_
    let _ := hπ.isFiniteMeasure
    exact (cutDist_le U W hπ).trans_eq (by rw [overlayDiff_compl_compl, cutNorm_neg])

/-- Self-complementarity is invariant across vanishing coupling cut distance, even across
distinct probability carriers. -/
theorem Graphon.isSelfComplementary_congr {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : cutDist U W = 0) : U.IsSelfComplementary ↔ W.IsSelfComplementary := by
  have hcompl : cutDist W.compl U.compl = 0 := by rw [cutDist_compl_compl, cutDist_comm, h]
  simp only [Graphon.isSelfComplementary_iff]
  constructor <;> intro hself
  · refine le_antisymm ?_ (cutDist_nonneg W W.compl)
    calc cutDist W W.compl
        ≤ cutDist W U + cutDist U W.compl := cutDist_triangle W U W.compl
      _ ≤ cutDist W U + (cutDist U U.compl + cutDist U.compl W.compl) :=
          add_le_add_right (cutDist_triangle U U.compl W.compl) _
      _ = 0 := by rw [cutDist_comm W U, h, hself, cutDist_comm U.compl W.compl, hcompl]; ring
  · refine le_antisymm ?_ (cutDist_nonneg U U.compl)
    calc cutDist U U.compl
        ≤ cutDist U W + cutDist W U.compl := cutDist_triangle U W U.compl
      _ ≤ cutDist U W + (cutDist W W.compl + cutDist W.compl U.compl) :=
          add_le_add_right (cutDist_triangle W W.compl U.compl) _
      _ = 0 := by rw [h, hself, hcompl]; ring

end CrossCarrier

section IsometryStrict

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Graphon complementation on a fixed probability carrier is an isometry for the cut-distance
pseudometric. -/
theorem isometry_compl : Isometry (Graphon.compl : Graphon Ω μ → Graphon Ω μ) :=
  Isometry.of_dist_eq fun U W ↦ by simp

end IsometryStrict

/-- The isometric involution on `GraphonSpace Ω μ` induced by graphon complementation
`[W] ↦ [W.compl]`. -/
def graphonSpaceComplEquiv (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : GraphonSpace Ω μ ≃ᵢ GraphonSpace Ω μ where
  toFun := SeparationQuotient.map Graphon.compl
  invFun := SeparationQuotient.map Graphon.compl
  left_inv := SeparationQuotient.surjective_mk.forall.2 fun W ↦ by
    simp [SeparationQuotient.map_mk isometry_compl.uniformContinuous]
  right_inv := SeparationQuotient.surjective_mk.forall.2 fun W ↦ by
    simp [SeparationQuotient.map_mk isometry_compl.uniformContinuous]
  isometry_toFun := Isometry.of_dist_eq <|
    SeparationQuotient.surjective_mk.forall₂.2 fun U W ↦ by
      simp [SeparationQuotient.map_mk isometry_compl.uniformContinuous]

section QuotientAndEdgeDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Evaluating `graphonSpaceComplEquiv` applies `SeparationQuotient.map Graphon.compl`. -/
theorem graphonSpaceComplEquiv_def :
    ⇑(graphonSpaceComplEquiv Ω μ) = SeparationQuotient.map Graphon.compl := by rfl

/-- `graphonSpaceComplEquiv` sends the quotient class of `W` to the class of `W.compl`. -/
@[simp]
theorem graphonSpaceComplEquiv_mk (W : Graphon Ω μ) :
    graphonSpaceComplEquiv Ω μ (SeparationQuotient.mk W) = SeparationQuotient.mk W.compl :=
  SeparationQuotient.map_mk isometry_compl.uniformContinuous W

/-- `graphonSpaceComplEquiv` is equal to its own inverse. -/
@[simp]
theorem graphonSpaceComplEquiv_symm :
    (graphonSpaceComplEquiv Ω μ).symm = graphonSpaceComplEquiv Ω μ := by rfl

/-- Applying `graphonSpaceComplEquiv` twice returns the original element of `GraphonSpace Ω μ`. -/
@[simp]
theorem graphonSpaceComplEquiv_apply_apply (x : GraphonSpace Ω μ) :
    graphonSpaceComplEquiv Ω μ (graphonSpaceComplEquiv Ω μ x) = x :=
  (graphonSpaceComplEquiv Ω μ).symm_apply_apply x

/-- The edge density of the complement graphon `W.compl` is `1 - t(K₂, W)`. -/
@[simp]
theorem homDensity_top_fin_two_compl (W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W.compl =
      1 - homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [homDensity_top_fin_two W.compl, homDensity_top_fin_two W]
  simp only [Graphon.compl_apply]
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_edge_integrand W)]
  simp

/-- Every self-complementary graphon has edge density `t(K₂, W) = 1 / 2`. -/
theorem Graphon.IsSelfComplementary.homDensity_top_fin_two_eq_half {W : Graphon Ω μ}
    (hW : W.IsSelfComplementary) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W = 1 / 2 := by
  have hcount := abs_homDensity_sub_le_cutDist (⊤ : SimpleGraph (Fin 2)) W W.compl
  have hzero : cutDist W W.compl = 0 := (Graphon.isSelfComplementary_iff W).mp hW
  rw [hzero, mul_zero, abs_nonpos_iff, sub_eq_zero, homDensity_top_fin_two_compl] at hcount
  linarith

end QuotientAndEdgeDensity

end ComplementIsometry

/-! ### Goodman's monochromatic triangle identity and the `1 / 4` Ramsey bound -/

section GoodmanRamsey

section GeneralGraphon

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def swap12TripleEquiv : Ω × Ω × Ω ≃ᵐ Ω × Ω × Ω :=
  ((MeasurableEquiv.prodAssoc : (Ω × Ω) × Ω ≃ᵐ Ω × Ω × Ω).symm.trans
    ((MeasurableEquiv.prodComm : Ω × Ω ≃ᵐ Ω × Ω).prodCongr (MeasurableEquiv.refl Ω))).trans
    (MeasurableEquiv.prodAssoc : (Ω × Ω) × Ω ≃ᵐ Ω × Ω × Ω)

private theorem swap12TripleEquiv_apply (p : Ω × Ω × Ω) :
    swap12TripleEquiv p = (p.2.1, p.1, p.2.2) := rfl

private theorem measurePreserving_swap12TripleEquiv :
    MeasurePreserving (swap12TripleEquiv (Ω := Ω)) (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (measurePreserving_prodAssoc μ μ μ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc μ μ μ).symm)

private def swap23TripleEquiv : Ω × Ω × Ω ≃ᵐ Ω × Ω × Ω :=
  (MeasurableEquiv.refl Ω).prodCongr (MeasurableEquiv.prodComm : Ω × Ω ≃ᵐ Ω × Ω)

private theorem swap23TripleEquiv_apply (p : Ω × Ω × Ω) :
    swap23TripleEquiv p = (p.1, p.2.2, p.2.1) := rfl

private theorem measurePreserving_swap23TripleEquiv :
    MeasurePreserving (swap23TripleEquiv (Ω := Ω)) (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (MeasurePreserving.id μ).prod Measure.measurePreserving_swap

private theorem integrable_triple_edge12 (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1) (μ.prod (μ.prod μ)) := by
  refine (integrable_const (1 : ℝ)).mono
    (W.measurable.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  simpa only [Function.comp_apply, Function.uncurry_apply_pair, Real.norm_eq_abs,
    abs_of_nonneg (W.nonneg _ _), norm_one] using W.le_one p.1 p.2.1

private theorem integral_triple_edge12 (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω, W p.1 p.2.1 ∂(μ.prod (μ.prod μ))) =
      homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [integral_prod _ (integrable_triple_edge12 W), homDensity_top_fin_two_eq_integral_integral]
  simp_rw [integral_fun_fst]
  simp [measureReal_def]

private theorem integrable_triple_cherry1 (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.1 p.2.2) (μ.prod (μ.prod μ)) := by
  refine (integrable_const (1 : ℝ)).mono
    ((W.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (W.measurable.comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg _ _),
    abs_of_nonneg (W.nonneg _ _), norm_one]
  exact (mul_le_mul (W.le_one _ _) (W.le_one _ _) (W.nonneg _ _) zero_le_one).trans_eq (one_mul _)

private theorem integral_triple_cherry1 (W : Graphon Ω μ) :
    (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      ∫ x, (∫ y, W x y ∂μ) ^ 2 ∂μ := by
  rw [integral_prod _ (integrable_triple_cherry1 W)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_prod_mul, pow_two]

/-- **Goodman's monochromatic triangle formula**: for every graphon `W` on `(Ω, μ)`, the sum of
the triangle densities of `W` and its complement `W.compl` equals
`1 - 3 * t(K₂, W) + 3 * ∫ x, (∫ y, W x y ∂μ) ^ 2 ∂μ`. -/
theorem homDensity_top_fin_three_add_compl (W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 3)) W + homDensity (⊤ : SimpleGraph (Fin 3)) W.compl =
      1 - 3 * homDensity (⊤ : SimpleGraph (Fin 2)) W +
        3 * ∫ x, (∫ y, W x y ∂μ) ^ 2 ∂μ := by
  have ht1 := integrable_triangle_integrand W
  have ht2 := integrable_triangle_integrand W.compl
  rw [homDensity_top_fin_three W, homDensity_top_fin_three W.compl, ← integral_add ht1 ht2]
  have h12 := integrable_triple_edge12 (μ := μ) W
  have h13 : Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.2) (μ.prod (μ.prod μ)) :=
    measurePreserving_swap23TripleEquiv.integrable_comp_of_integrable h12
  have h23 : Integrable (fun p : Ω × Ω × Ω ↦ W p.2.1 p.2.2) (μ.prod (μ.prod μ)) :=
    measurePreserving_swap12TripleEquiv.integrable_comp_of_integrable h13
  have hc1 := integrable_triple_cherry1 (μ := μ) W
  have hc2 : Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.2.1 p.2.2)
      (μ.prod (μ.prod μ)) := by
    refine (measurePreserving_swap12TripleEquiv.integrable_comp_of_integrable hc1).congr
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [swap12TripleEquiv_apply, W.symm p.2.1 p.1]
  have hc3 : Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.2 * W p.2.1 p.2.2)
      (μ.prod (μ.prod μ)) := by
    refine (measurePreserving_swap23TripleEquiv.integrable_comp_of_integrable hc2).congr
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [swap23TripleEquiv_apply, W.symm p.2.2 p.2.1]
  have hi13 : (∫ p : Ω × Ω × Ω, W p.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      homDensity (⊤ : SimpleGraph (Fin 2)) W := by
    rw [← integral_triple_edge12 W,
      ← measurePreserving_swap23TripleEquiv.integral_comp swap23TripleEquiv.measurableEmbedding]
    rfl
  have hi23 : (∫ p : Ω × Ω × Ω, W p.2.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      homDensity (⊤ : SimpleGraph (Fin 2)) W := by
    rw [← hi13,
      ← measurePreserving_swap12TripleEquiv.integral_comp swap12TripleEquiv.measurableEmbedding]
    rfl
  have hic2 : (∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.2.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      ∫ x, (∫ y, W x y ∂μ) ^ 2 ∂μ := by
    rw [← integral_triple_cherry1 W,
      ← measurePreserving_swap12TripleEquiv.integral_comp swap12TripleEquiv.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [swap12TripleEquiv_apply, W.symm p.1 p.2.1]
  have hic3 : (∫ p : Ω × Ω × Ω, W p.1 p.2.2 * W p.2.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      ∫ x, (∫ y, W x y ∂μ) ^ 2 ∂μ := by
    rw [← hic2,
      ← measurePreserving_swap23TripleEquiv.integral_comp swap23TripleEquiv.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [swap23TripleEquiv_apply, W.symm p.2.1 p.2.2]
  have h1 : Integrable (fun _ : Ω × Ω × Ω ↦ (1 : ℝ)) (μ.prod (μ.prod μ)) := integrable_const 1
  have hlin12 : Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 + W p.1 p.2.2) (μ.prod (μ.prod μ)) :=
    h12.add h13
  have hlin : Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 + W p.1 p.2.2 + W p.2.1 p.2.2)
      (μ.prod (μ.prod μ)) :=
    hlin12.add h23
  have h1sub : Integrable
      (fun p : Ω × Ω × Ω ↦ (1 : ℝ) - (W p.1 p.2.1 + W p.1 p.2.2 + W p.2.1 p.2.2))
      (μ.prod (μ.prod μ)) :=
    h1.sub hlin
  have hquad12 : Integrable
      (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.1 p.2.2 + W p.1 p.2.1 * W p.2.1 p.2.2)
      (μ.prod (μ.prod μ)) :=
    hc1.add hc2
  have hquad : Integrable
      (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.1 p.2.2 + W p.1 p.2.1 * W p.2.1 p.2.2 +
        W p.1 p.2.2 * W p.2.1 p.2.2) (μ.prod (μ.prod μ)) :=
    hquad12.add hc3
  have hcongr : (∫ p : Ω × Ω × Ω,
        W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2 +
          W.compl p.1 p.2.1 * W.compl p.1 p.2.2 * W.compl p.2.1 p.2.2 ∂(μ.prod (μ.prod μ))) =
      ∫ p : Ω × Ω × Ω,
        ((1 : ℝ) - (W p.1 p.2.1 + W p.1 p.2.2 + W p.2.1 p.2.2)) +
          (W p.1 p.2.1 * W p.1 p.2.2 + W p.1 p.2.1 * W p.2.1 p.2.2 +
            W p.1 p.2.2 * W p.2.1 p.2.2) ∂(μ.prod (μ.prod μ)) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by simp only [Graphon.compl_apply]; ring)
  rw [hcongr, integral_add h1sub hquad, integral_sub h1 hlin,
    integral_add hlin12 h23, integral_add h12 h13,
    integral_add hquad12 hc3, integral_add hc1 hc2,
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_triple_edge12 W, hi13, hi23, integral_triple_cherry1 W, hic2, hic3]
  ring

/-- **Two-color Ramsey lower bound for triangles**: for every graphon `W` on `(Ω, μ)`, the sum of
the triangle densities in `W` and `W.compl` is at least `1 / 4`. -/
theorem one_fourth_le_homDensity_top_fin_three_add_compl (W : Graphon Ω μ) :
    1 / 4 ≤ homDensity (⊤ : SimpleGraph (Fin 3)) W +
      homDensity (⊤ : SimpleGraph (Fin 3)) W.compl := by
  have hdeg_sq : Integrable (fun x : Ω ↦ (∫ y, W x y ∂μ) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono
      ((integrable_edge_integrand W).integral_prod_left.aestronglyMeasurable.pow 2)
      (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ ∫ y, W x y ∂μ := integral_nonneg fun y ↦ W.nonneg x y
    have hslice : Integrable (fun y ↦ W x y) μ := by
      refine (integrable_const (1 : ℝ)).mono
        (W.measurable.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      simpa only [Function.comp_apply, Function.uncurry_apply_pair, Real.norm_eq_abs,
        abs_of_nonneg (W.nonneg x y), norm_one] using W.le_one x y
    have h1 : ∫ y, W x y ∂μ ≤ 1 := by
      simpa using integral_mono hslice (integrable_const (1 : ℝ)) fun y ↦ W.le_one x y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_one]
    exact pow_le_one₀ h0 h1
  have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun x : Ω ↦ ∫ y, W x y ∂μ) Set.univ (measure_ne_top μ Set.univ) (by simpa using hdeg_sq)
  have hcs_univ : homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2 ≤ ∫ x, (∫ y, W x y ∂μ) ^ 2 ∂μ := by
    rw [homDensity_top_fin_two_eq_integral_integral]
    simpa [measureReal_def] using hcs
  rw [homDensity_top_fin_three_add_compl]
  set d := homDensity (⊤ : SimpleGraph (Fin 2)) W
  have hid : 1 - 3 * d + 3 * d ^ 2 = 1 / 4 + 3 * (d - 1 / 2) ^ 2 := by ring
  linarith [sq_nonneg (d - 1 / 2)]

end GeneralGraphon

section ConstHalf

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant half-density graphon `W_{1/2}` achieves equality `1 / 4` in the monochromatic
triangle lower bound on every probability space `(Ω, μ)`. -/
theorem homDensity_top_fin_three_add_compl_const_half (μ : Measure Ω) [IsProbabilityMeasure μ] :
    homDensity (⊤ : SimpleGraph (Fin 3)) (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩) +
      homDensity (⊤ : SimpleGraph (Fin 3))
        (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).compl = 1 / 4 := by
  have hhalf : unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩ =
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) := by
    ext; simp; norm_num
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [Graphon.compl_const, hhalf, homDensity_const, hedge]
  norm_num

end ConstHalf

end GoodmanRamsey

/-! ### Affine algebra and cut-metric convexity of convex combinations -/

section ConvexCombinations

section SameCarrier

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At `t = 0`, the convex combination `Graphon.convexComb 0 U W` equals `U`. -/
@[simp]
theorem Graphon.convexComb_zero (U W : Graphon Ω μ) : Graphon.convexComb 0 U W = U := by
  ext x y; simp

/-- At `t = 1`, the convex combination `Graphon.convexComb 1 U W` equals `W`. -/
@[simp]
theorem Graphon.convexComb_one (U W : Graphon Ω μ) : Graphon.convexComb 1 U W = W := by
  ext x y; simp

/-- Any convex combination of a graphon `W` with itself equals `W`. -/
@[simp]
theorem Graphon.convexComb_self (t : I) (W : Graphon Ω μ) : Graphon.convexComb t W W = W := by
  ext x y; simp only [Graphon.convexComb_apply]; ring

/-- Reversing the endpoints of a convex combination reflects the parameter via
`unitInterval.symm`. -/
theorem Graphon.convexComb_comm (t : I) (U W : Graphon Ω μ) :
    Graphon.convexComb t U W = Graphon.convexComb (unitInterval.symm t) W U := by
  ext x y; simp only [Graphon.convexComb_apply, unitInterval.coe_symm_eq]; ring

/-- Convex combinations commute with pullback along a measurable map. -/
@[simp]
theorem Graphon.convexComb_comap (t : I) (U W : Graphon Ω μ) {f : Ω' → Ω} (hf : Measurable f)
    (ν : Measure Ω') [IsProbabilityMeasure ν] :
    (Graphon.convexComb t U W).comap f hf ν =
      Graphon.convexComb t (U.comap f hf ν) (W.comap f hf ν) := by
  ext x y; simp

/-- Complementation distributes affinely over convex combinations. -/
@[simp]
theorem Graphon.compl_convexComb (t : I) (U W : Graphon Ω μ) :
    (Graphon.convexComb t U W).compl = Graphon.convexComb t U.compl W.compl := by
  ext x y; simp only [Graphon.compl_apply, Graphon.convexComb_apply]; ring

/-- The underlying symmetric kernel of `Graphon.convexComb t U W` is the linear combination
`(1 - t) • U.toSymmKernel + t • W.toSymmKernel`. -/
theorem Graphon.toSymmKernel_convexComb (t : I) (U W : Graphon Ω μ) :
    (Graphon.convexComb t U W).toSymmKernel =
      (1 - (t : ℝ)) • U.toSymmKernel + (t : ℝ) • W.toSymmKernel := by
  ext x y; simp

/-- **Joint cut-norm convexity**: the cut norm of a difference of `t`-convex combinations is at
most `(1 - t) * ‖U₁ - U₂‖□ + t * ‖W₁ - W₂‖□`. -/
theorem cutNorm_convexComb_sub_convexComb_le (t : I) (U₁ U₂ W₁ W₂ : Graphon Ω μ) :
    cutNorm μ ((Graphon.convexComb t U₁ W₁).toSymmKernel -
        (Graphon.convexComb t U₂ W₂).toSymmKernel) ≤
      (1 - (t : ℝ)) * cutNorm μ (U₁.toSymmKernel - U₂.toSymmKernel) +
        (t : ℝ) * cutNorm μ (W₁.toSymmKernel - W₂.toSymmKernel) := by
  have hlin : (Graphon.convexComb t U₁ W₁).toSymmKernel -
        (Graphon.convexComb t U₂ W₂).toSymmKernel =
      (1 - (t : ℝ)) • (U₁.toSymmKernel - U₂.toSymmKernel) +
        (t : ℝ) • (W₁.toSymmKernel - W₂.toSymmKernel) := by
    rw [Graphon.toSymmKernel_convexComb, Graphon.toSymmKernel_convexComb]
    module
  rw [hlin]
  refine (cutNorm_add_le μ _ _).trans_eq ?_
  rw [cutNorm_smul, cutNorm_smul, abs_of_nonneg (unitInterval.one_sub_nonneg t),
    abs_of_nonneg t.property.1]

/-- Cut-norm convexity against a single reference graphon `X` on the same carrier. -/
theorem cutNorm_convexComb_sub_le (t : I) (U W X : Graphon Ω μ) :
    cutNorm μ ((Graphon.convexComb t U W).toSymmKernel - X.toSymmKernel) ≤
      (1 - (t : ℝ)) * cutNorm μ (U.toSymmKernel - X.toSymmKernel) +
        (t : ℝ) * cutNorm μ (W.toSymmKernel - X.toSymmKernel) := by
  simpa only [Graphon.convexComb_self] using cutNorm_convexComb_sub_convexComb_le t U X W X

/-- Edge density `t(K₂, ·)` is affine under convex combinations of graphons. -/
theorem homDensity_top_fin_two_convexComb (t : I) (U W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 2)) (Graphon.convexComb t U W) =
      (1 - (t : ℝ)) * homDensity (⊤ : SimpleGraph (Fin 2)) U +
        (t : ℝ) * homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  have hU := integrable_edge_integrand U
  have hW := integrable_edge_integrand W
  rw [homDensity_top_fin_two (Graphon.convexComb t U W), homDensity_top_fin_two U,
    homDensity_top_fin_two W]
  simp only [Graphon.convexComb_apply]
  rw [integral_add (hU.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul]

end SameCarrier

section ConstRight

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Convexity of cut distance to a constant graphon**: for any constant graphon
`Graphon.const ν p` on `(Ω', ν)`, `cutDist (Graphon.convexComb t U W) (Graphon.const ν p)` is at
most `(1 - t) * cutDist U (Graphon.const ν p) + t * cutDist W (Graphon.const ν p)`. -/
theorem cutDist_convexComb_const_right_le (t : I) (U W : Graphon Ω μ) (p : I) :
    cutDist (Graphon.convexComb t U W) (Graphon.const ν p) ≤
      (1 - (t : ℝ)) * cutDist U (Graphon.const ν p) +
        (t : ℝ) * cutDist W (Graphon.const ν p) := by
  rw [cutDist_const_right, cutDist_const_right, cutDist_const_right]
  exact cutNorm_convexComb_sub_le t U W (Graphon.const μ p)

end ConstRight

end ConvexCombinations

/-! ### Multiplicativity and cut-distance subadditivity of tensor products -/

section TensorProducts

private def prodProdProdCommEquiv (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  ((MeasurableEquiv.prodAssoc : (α × β) × (γ × δ) ≃ᵐ α × β × γ × δ).trans
    ((MeasurableEquiv.refl α).prodCongr
      (((MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ β × γ × δ).symm.trans
        ((MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β).prodCongr (MeasurableEquiv.refl δ))).trans
        (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ γ × β × δ)))).trans
    (MeasurableEquiv.prodAssoc : (α × γ) × β × δ ≃ᵐ α × γ × β × δ).symm

private theorem measurePreserving_prodProdProdCommEquiv {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (prodProdProdCommEquiv α β γ δ)
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have hmid : MeasurePreserving
      ((((MeasurableEquiv.prodAssoc : (β × γ) × δ ≃ᵐ β × γ × δ).symm.trans
        ((MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β).prodCongr (MeasurableEquiv.refl δ))).trans
        (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ γ × β × δ)))
      (μb.prod (μc.prod μd)) (μc.prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μc μb μd).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μd)).comp
        (measurePreserving_prodAssoc μb μc μd).symm)
  exact (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp
    (((MeasurePreserving.id μa).prod hmid).comp
      (measurePreserving_prodAssoc μa μb (μc.prod μd)))

private def kernelTensorRight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    (K : SymmKernel α μ) (W : Graphon β ν) : SymmKernel (α × β) (μ.prod ν) where
  toFun p q := K p.1 q.1 * W p.2 q.2
  symm' p q := by rw [K.symm, W.symm]
  meas' := (K.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).mul
    (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  bdd' := by
    obtain ⟨C, hC⟩ := K.exists_bound
    refine ⟨|C|, fun p q ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg (W.nonneg p.2 q.2)]
    exact (mul_le_mul ((hC p.1 q.1).trans (le_abs_self C)) (W.le_one p.2 q.2)
      (W.nonneg p.2 q.2) (abs_nonneg C)).trans_eq (mul_one _)

private theorem kernelTensorRight_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    (K : SymmKernel α μ) (W : Graphon β ν) (p q : α × β) :
    kernelTensorRight K W p q = K p.1 q.1 * W p.2 q.2 :=
  rfl

private theorem cutNorm_kernelTensorRight_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] (K : SymmKernel α μ) (W : Graphon β ν) :
    cutNorm (μ.prod ν) (kernelTensorRight K W) ≤ cutNorm μ K := by
  set L := kernelTensorRight K W
  refine cutNorm_le (μ.prod ν) fun S hS T hT ↦ ?_
  let e := prodProdProdCommEquiv α β α β
  have he : MeasurePreserving e ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) :=
    measurePreserving_prodProdProdCommEquiv μ ν μ ν
  have hint_ind : Integrable ((S ×ˢ T).indicator fun r : (α × β) × (α × β) ↦ L r.1 r.2)
      ((μ.prod ν).prod (μ.prod ν)) :=
    L.integrable_uncurry.indicator (hS.prod hT)
  have hint_symm : Integrable (fun z : (α × α) × (β × β) ↦
      ((S ×ˢ T).indicator (fun r : (α × β) × (α × β) ↦ L r.1 r.2)) (e.symm z))
      ((μ.prod μ).prod (ν.prod ν)) :=
    he.symm.integrable_comp_of_integrable hint_ind
  have hrect : L.rectIntegral (μ.prod ν) S T =
      ∫ y : β × β, W y.1 y.2 *
        K.rectIntegral μ ((fun u ↦ (u, y.1)) ⁻¹' S) ((fun v ↦ (v, y.2)) ⁻¹' T)
          ∂(ν.prod ν) := by
    rw [SymmKernel.rectIntegral_def, ← integral_indicator (hS.prod hT),
      ← he.symm.integral_comp e.symm.measurableEmbedding,
      integral_prod_symm _ hint_symm]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hslice : MeasurableSet (((fun u ↦ (u, y.1)) ⁻¹' S) ×ˢ ((fun v ↦ (v, y.2)) ⁻¹' T)) :=
      (measurable_prodMk_right hS).prod (measurable_prodMk_right hT)
    rw [SymmKernel.rectIntegral_def, ← integral_indicator hslice, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hmem : ((x.1, y.1), (x.2, y.2)) ∈ S ×ˢ T ↔
        x ∈ ((fun u ↦ (u, y.1)) ⁻¹' S) ×ˢ ((fun v ↦ (v, y.2)) ⁻¹' T) := Iff.rfl
    change ((S ×ˢ T).indicator (fun r : (α × β) × (α × β) ↦ K r.1.1 r.2.1 * W r.1.2 r.2.2))
        ((x.1, y.1), (x.2, y.2)) =
      W y.1 y.2 * ((((fun u ↦ (u, y.1)) ⁻¹' S) ×ˢ ((fun v ↦ (v, y.2)) ⁻¹' T)).indicator
        (fun x' : α × α ↦ K x'.1 x'.2) x)
    by_cases hx : x ∈ ((fun u ↦ (u, y.1)) ⁻¹' S) ×ˢ ((fun v ↦ (v, y.2)) ⁻¹' T)
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, mul_comm]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx, mul_zero]
  rw [hrect]
  have hbound : ∀ y : β × β,
      ‖W y.1 y.2 * K.rectIntegral μ ((fun u ↦ (u, y.1)) ⁻¹' S) ((fun v ↦ (v, y.2)) ⁻¹' T)‖ ≤
        cutNorm μ K := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y.1 y.2)]
    exact (mul_le_mul (W.le_one y.1 y.2) (abs_rectIntegral_le_cutNorm μ K _ _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnorm := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (ae_of_all _ hbound)
  simpa [Real.norm_eq_abs, measureReal_def] using hnorm

section TwoCarriers

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- The tensor product of two constant graphons `W_p` and `W_q` is the constant graphon `W_{p * q}`
on `(Ω₁ × Ω₂, μ₁.prod μ₂)`. -/
@[simp]
theorem Graphon.tensor_const (p q : I) :
    (Graphon.const μ₁ p).tensor (Graphon.const μ₂ q) = Graphon.const (μ₁.prod μ₂) (p * q) := by
  ext x y; simp

/-- **Multiplicativity of homomorphism densities under tensor products**: for every finite simple
graph `F`, `t(F, U ⊗ W) = t(F, U) * t(F, W)`. -/
@[simp]
theorem homDensity_tensor {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    homDensity F (U.tensor W) = homDensity F U * homDensity F W := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω₁ Ω₂ V
  have hmp : MeasurePreserving e.symm
      ((Measure.pi fun _ : V ↦ μ₁).prod (Measure.pi fun _ : V ↦ μ₂))
      (Measure.pi fun _ : V ↦ μ₁.prod μ₂) :=
    (measurePreserving_arrowProdEquivProdArrow Ω₁ Ω₂ V (fun _ ↦ μ₁) (fun _ ↦ μ₂)).symm
  rw [homDensity_def, ← hmp.integral_comp e.symm.measurableEmbedding]
  have hsplit : ∀ p : (V → Ω₁) × (V → Ω₂),
      (∏ c ∈ F.edgeFinset, edgeFactor (U.tensor W) (e.symm p) c) =
        (∏ c ∈ F.edgeFinset, edgeFactor U p.1 c) *
          ∏ c ∈ F.edgeFinset, edgeFactor W p.2 c := by
    intro p
    have hfst : (fun v : V ↦ (e.symm p v).1) = p.1 := rfl
    have hsnd : (fun v : V ↦ (e.symm p v).2) = p.2 := rfl
    simp_rw [edgeFactor_tensor, hfst, hsnd, Finset.prod_mul_distrib]
  have hcongr : (∫ p : (V → Ω₁) × (V → Ω₂),
        (fun x ↦ ∏ c ∈ F.edgeFinset, edgeFactor (U.tensor W) x c) (e.symm p)
          ∂(Measure.pi fun _ : V ↦ μ₁).prod (Measure.pi fun _ : V ↦ μ₂)) =
      ∫ p : (V → Ω₁) × (V → Ω₂),
        (∏ c ∈ F.edgeFinset, edgeFactor U p.1 c) *
          ∏ c ∈ F.edgeFinset, edgeFactor W p.2 c
          ∂(Measure.pi fun _ : V ↦ μ₁).prod (Measure.pi fun _ : V ↦ μ₂) :=
    integral_congr_ae (ae_of_all _ hsplit)
  rw [hcongr]
  rw [integral_prod_mul (fun y : V → Ω₁ ↦ ∏ c ∈ F.edgeFinset, edgeFactor U y c)
    (fun y : V → Ω₂ ↦ ∏ c ∈ F.edgeFinset, edgeFactor W y c), homDensity_def, homDensity_def]

/-- Tensor products of graphons commute up to vanishing coupling cut distance:
`cutDist (U.tensor W) (W.tensor U) = 0`. -/
theorem cutDist_tensor_comm_eq_zero (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    cutDist (U.tensor W) (W.tensor U) = 0 := by
  have hswap : U.tensor W = (W.tensor U).comap Prod.swap measurable_swap (μ₁.prod μ₂) := by
    ext p q; simp [mul_comm]
  rw [hswap, cutDist_comm, cutDist_comap_right _ _ Measure.measurePreserving_swap, cutDist_self]

end TwoCarriers

section CrossCarrierBounds

variable {Ω₁ Ω₁' Ω₂ Ω₂' : Type*}
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂] [MeasurableSpace Ω₂']
  {μ₁ : Measure Ω₁} {μ₁' : Measure Ω₁'} {μ₂ : Measure Ω₂} {μ₂' : Measure Ω₂'}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₁']
  [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₂']

/-- Tensoring on the right with a fixed graphon `W` is `1`-Lipschitz in coupling cut distance. -/
theorem cutDist_tensor_left_le (U₁ : Graphon Ω₁ μ₁) (U₂ : Graphon Ω₁' μ₁')
    (W : Graphon Ω₂ μ₂) :
    cutDist (U₁.tensor W) (U₂.tensor W) ≤ cutDist U₁ U₂ := by
  refine le_cutDist U₁ U₂ fun π₁ hπ₁ ↦ ?_
  let _ := hπ₁.isProbabilityMeasure
  have hψ : Measurable fun w : (Ω₁ × Ω₁') × Ω₂ ↦ ((w.1.1, w.2), (w.1.2, w.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hρ : IsCoupling ((π₁.prod μ₂).map fun w ↦ ((w.1.1, w.2), (w.1.2, w.2)))
      (μ₁.prod μ₂) (μ₁'.prod μ₂) := by
    have h := hπ₁.map_prod μ₂ (f := id) (g := id) measurable_id measurable_id
    simpa only [Measure.map_id, id_eq] using h
  let ρ := (π₁.prod μ₂).map fun w ↦ ((w.1.1, w.2), (w.1.2, w.2))
  let _ := hρ.isProbabilityMeasure
  have hmp : MeasurePreserving (fun w ↦ ((w.1.1, w.2), (w.1.2, w.2))) (π₁.prod μ₂) ρ :=
    ⟨hψ, rfl⟩
  have hcomap : (overlayDiff (U₁.tensor W) (U₂.tensor W) ρ).comap
        (fun w ↦ ((w.1.1, w.2), (w.1.2, w.2))) hψ (π₁.prod μ₂) =
      kernelTensorRight (overlayDiff U₁ U₂ π₁) W := by
    ext p q
    simp only [SymmKernel.comap_apply, kernelTensorRight_apply, overlayDiff_apply,
      Graphon.tensor_apply]
    ring
  calc cutDist (U₁.tensor W) (U₂.tensor W)
      ≤ cutNorm ρ (overlayDiff (U₁.tensor W) (U₂.tensor W) ρ) :=
        cutDist_le (U₁.tensor W) (U₂.tensor W) hρ
    _ = cutNorm (π₁.prod μ₂) ((overlayDiff (U₁.tensor W) (U₂.tensor W) ρ).comap
          (fun w ↦ ((w.1.1, w.2), (w.1.2, w.2))) hψ (π₁.prod μ₂)) :=
        (cutNorm_comap hmp _).symm
    _ = cutNorm (π₁.prod μ₂) (kernelTensorRight (overlayDiff U₁ U₂ π₁) W) := by rw [hcomap]
    _ ≤ cutNorm π₁ (overlayDiff U₁ U₂ π₁) :=
        cutNorm_kernelTensorRight_le (overlayDiff U₁ U₂ π₁) W

/-- Tensoring on the left with a fixed graphon `U` is `1`-Lipschitz in coupling cut distance. -/
theorem cutDist_tensor_right_le (U : Graphon Ω₁ μ₁) (W₁ : Graphon Ω₂ μ₂)
    (W₂ : Graphon Ω₂' μ₂') :
    cutDist (U.tensor W₁) (U.tensor W₂) ≤ cutDist W₁ W₂ := by
  rw [cutDist_congr_left (cutDist_tensor_comm_eq_zero U W₁),
    cutDist_congr_right (cutDist_tensor_comm_eq_zero U W₂)]
  exact cutDist_tensor_left_le W₁ W₂ U

/-- **Cross-carrier cut-distance subadditivity of tensor products**:
`cutDist (U₁.tensor W₁) (U₂.tensor W₂) ≤ cutDist U₁ U₂ + cutDist W₁ W₂`. -/
theorem cutDist_tensor_le_add (U₁ : Graphon Ω₁ μ₁) (U₂ : Graphon Ω₁' μ₁')
    (W₁ : Graphon Ω₂ μ₂) (W₂ : Graphon Ω₂' μ₂') :
    cutDist (U₁.tensor W₁) (U₂.tensor W₂) ≤ cutDist U₁ U₂ + cutDist W₁ W₂ :=
  (cutDist_triangle (U₁.tensor W₁) (U₂.tensor W₁) (U₂.tensor W₂)).trans
    (add_le_add (cutDist_tensor_left_le U₁ U₂ W₁) (cutDist_tensor_right_le U₂ W₁ W₂))

end CrossCarrierBounds

end TensorProducts

/-! ### Non-vacuity and separation witnesses for self-complementarity -/

section Witnesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On every probability space `(Ω, μ)`, the constant half-density graphon `W_{1/2}` is
self-complementary. -/
theorem isSelfComplementary_const_half (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).IsSelfComplementary := by
  rw [Graphon.isSelfComplementary_iff, Graphon.compl_const, cutDist_const_const]
  simp; norm_num

/-- On every probability space `(Ω, μ)`, the zero constant graphon `W_0` is not
self-complementary. -/
theorem not_isSelfComplementary_const_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ (Graphon.const μ 0).IsSelfComplementary := by
  rw [Graphon.isSelfComplementary_iff, Graphon.compl_const, unitInterval.symm_zero,
    cutDist_const_const]
  norm_num

/-- Every probability space `(Ω, μ)` carries at least one self-complementary graphon. -/
theorem exists_isSelfComplementary (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ W : Graphon Ω μ, W.IsSelfComplementary :=
  ⟨Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩, isSelfComplementary_const_half μ⟩

/-- Every probability space `(Ω, μ)` carries at least one graphon that is not
self-complementary. -/
theorem exists_not_isSelfComplementary (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ W : Graphon Ω μ, ¬ W.IsSelfComplementary :=
  ⟨Graphon.const μ 0, not_isSelfComplementary_const_zero μ⟩

end Witnesses

end DenseGraphLimits

end TauCeti
