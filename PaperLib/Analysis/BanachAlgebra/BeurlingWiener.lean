/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import PaperLib.Analysis.SequenceSpace.WeightedBochnerLp
public import PaperLib.Analysis.FunctionSpace.WeightSpace.Weights
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Weighted Beurling Algebras, Discrete Young Inequality, and Bochner–Phillips–Baskakov Theorem

Weighted Banach-algebra-valued group convolution `BanachAlgebra.WeightedConvAlgebra ν B`, discrete
Young convolution `ℓ¹_ν(G; 𝕜) * ℓ^p_m(G; B) → ℓ^p_m(G; B)`, Beurling–Gelfand character
classification under GRS, noncommutative Bochner–Phillips–Baskakov `1/f` invertibility for
multidimensional Fourier series, and polynomial-weight matrix and non-GRS exponential witnesses.

## Main declarations
* `BanachAlgebra.WeightedConvAlgebra`: weighted discrete group convolution `ℓ¹_ν(G; B)` (`FunLike`,
  `ext`, isometric equivalences, completeness, `single`, Banach `⋆`-algebra).
* `BanachAlgebra.weightedConv`, `BanachAlgebra.norm_weightedConv_le`,
  `BanachAlgebra.weightedConvCLM`: weighted discrete Young inequality `‖d * f‖ ≤ C * ‖d‖ * ‖f‖`.
* `BanachAlgebra.one_le_of_hasGRSCondition`, `BanachAlgebra.evalTorus`,
  `BanachAlgebra.evalTorusHom`, `BanachAlgebra.evalTorusStarAlgHom`,
  `BanachAlgebra.norm_algHom_single_basis`, `BanachAlgebra.exists_evalTorus_eq_algHom`,
  `BanachAlgebra.isUnit_weightedScalar_iff`: Beurling–Gelfand characters and scalar Wiener theorem.
* `BanachAlgebra.scalarEmbed`, `BanachAlgebra.exists_left_inv_of_forall_isUnit_evalTorus`,
  `BanachAlgebra.isUnit_weightedConvAlgebra_iff`,
  `BanachAlgebra.isUnit_weightedConvAlgebra_comp_intVec_iff`,
  `BanachAlgebra.isUnit_weightedConvAlgebra_of_isAdmissibleWeight_iff`: noncommutative
  Bochner–Phillips–Baskakov theorem via Schur's lemma on maximal left-ideal quotients.
* `BanachAlgebra.isUnit_matrix_polyWeight_witness`,
  `BanachAlgebra.not_isUnit_matrix_polyWeight_witness`,
  `BanachAlgebra.not_isUnit_expWeight_half_shift_witness`: non-vacuity and sharpness witnesses.

## References

* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open Filter Set Topology
open scoped ENNReal BigOperators ComplexConjugate InnerProductSpace

namespace BanachAlgebra

open PaperLib
/-! ### 1. Weighted Group Convolution Banach Algebra -/
/-- The weighted group convolution space `ℓ¹_ν(G; B)` wrapping
`SequenceSpace.WeightedLp 1 ν Fact.out B` via `toConv` and `ofConv`. -/
structure WeightedConvAlgebra {G : Type*} (ν : G → ℝ) [Fact (∀ g, 0 < ν g)]
    (B : Type*) [NormedAddCommGroup B] : Type _ where
  /-- Regard a weighted `ℓ¹` family as an element of the weighted convolution algebra. -/
  toConv ::
  /-- The underlying weighted `ℓ¹` family of coordinates. -/
  ofConv : SequenceSpace.WeightedLp 1 ν Fact.out B

namespace WeightedConvAlgebra
section FunLike
variable {G : Type*} {ν : G → ℝ} [Fact (∀ g, 0 < ν g)] {B : Type*} [NormedAddCommGroup B]
instance instFunLike : FunLike (WeightedConvAlgebra ν B) G B where
  coe a := a.ofConv
  coe_injective a b h := by cases a; cases b; congr 1; exact DFunLike.coe_injective h
/-- Extensionality for `WeightedConvAlgebra`: elements agree iff all coordinates agree. -/
@[ext] theorem ext {a b : WeightedConvAlgebra ν B} (h : ∀ g, a.ofConv g = b.ofConv g) : a = b :=
  DFunLike.coe_injective (funext h)
theorem coe_def (a : WeightedConvAlgebra ν B) : (a : G → B) = a.ofConv := (rfl)
@[simp, grind =] theorem coe_apply (a : WeightedConvAlgebra ν B) (g : G) : a g = a.ofConv g := (rfl)
@[simp] theorem ofConv_toConv (f : SequenceSpace.WeightedLp 1 ν Fact.out B) :
    (toConv f : WeightedConvAlgebra ν B).ofConv = f := (rfl)
@[simp] theorem toConv_ofConv (a : WeightedConvAlgebra ν B) : toConv a.ofConv = a := (rfl)
theorem ofConv_injective :
    Function.Injective (ofConv : WeightedConvAlgebra ν B →
      SequenceSpace.WeightedLp 1 ν Fact.out B) :=
  fun _ _ h ↦ ext fun g ↦ by rw [h]
end FunLike

section BanachSpace
variable {G : Type*} {ν : G → ℝ} [Fact (∀ g, 0 < ν g)] {B : Type*} [NormedAddCommGroup B]

instance instZero : Zero (WeightedConvAlgebra ν B) := ⟨toConv 0⟩
instance instNeg : Neg (WeightedConvAlgebra ν B) := ⟨fun a ↦ toConv (-a.ofConv)⟩
instance instAdd : Add (WeightedConvAlgebra ν B) := ⟨fun a b ↦ toConv (a.ofConv + b.ofConv)⟩
instance instSub : Sub (WeightedConvAlgebra ν B) := ⟨fun a b ↦ toConv (a.ofConv - b.ofConv)⟩
instance instSMulNat : SMul ℕ (WeightedConvAlgebra ν B) := ⟨fun n a ↦ toConv (n • a.ofConv)⟩
instance instSMulInt : SMul ℤ (WeightedConvAlgebra ν B) := ⟨fun n a ↦ toConv (n • a.ofConv)⟩
instance instAddCommGroup : AddCommGroup (WeightedConvAlgebra ν B) :=
  Function.Injective.addCommGroup ofConv ofConv_injective
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

@[simp] theorem ofConv_zero_apply (g : G) : (0 : WeightedConvAlgebra ν B).ofConv g = 0 := by
  change (toConv (0 : SequenceSpace.WeightedLp 1 ν Fact.out B)).ofConv g = 0; simp
@[simp] theorem ofConv_add_apply (a b : WeightedConvAlgebra ν B) (g : G) :
    (a + b).ofConv g = a.ofConv g + b.ofConv g := by
  change (toConv (a.ofConv + b.ofConv)).ofConv g = _; simp
@[simp] theorem ofConv_neg_apply (a : WeightedConvAlgebra ν B) (g : G) :
    (-a).ofConv g = -a.ofConv g := by change (toConv (-a.ofConv)).ofConv g = _; simp
@[simp] theorem ofConv_sub_apply (a b : WeightedConvAlgebra ν B) (g : G) :
    (a - b).ofConv g = a.ofConv g - b.ofConv g := by
  change (toConv (a.ofConv - b.ofConv)).ofConv g = _; simp

section Scalar
variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 B] [IsBoundedSMul 𝕜 B]
instance instSMul : SMul 𝕜 (WeightedConvAlgebra ν B) :=
  ⟨fun c a ↦ toConv (SequenceSpace.WeightedLp.ofSummableOne (c • ⇑a.ofConv) <|
    Summable.of_nonneg_of_le
      (fun g ↦ mul_nonneg (((Fact.out : ∀ x, 0 < ν x) g).le) (norm_nonneg _))
      (fun g ↦ by
        simp only [Pi.smul_apply]
        calc ν g * ‖c • a.ofConv g‖
            ≤ ν g * (‖c‖ * ‖a.ofConv g‖) :=
              mul_le_mul_of_nonneg_left (norm_smul_le c _) (((Fact.out : ∀ x, 0 < ν x) g).le)
          _ = ‖c‖ * (ν g * ‖a.ofConv g‖) := by ring)
      ((SequenceSpace.WeightedLp.summable_mul_norm_one a.ofConv).mul_left ‖c‖))⟩
@[simp] theorem ofConv_smul_apply (c : 𝕜) (a : WeightedConvAlgebra ν B) (g : G) :
    (c • a).ofConv g = c • a.ofConv g := by
  change (toConv (SequenceSpace.WeightedLp.ofSummableOne (c • ⇑a.ofConv) _)).ofConv g = _
  simp
instance instModule : Module 𝕜 (WeightedConvAlgebra ν B) :=
  Function.Injective.module 𝕜 ⟨⟨(⇑), by rfl⟩, fun _ _ ↦ by rfl⟩
    DFunLike.coe_injective fun c a ↦ funext (ofConv_smul_apply c a)
instance instSMulCommClass {𝕜' : Type*} [NormedRing 𝕜'] [Module 𝕜' B] [IsBoundedSMul 𝕜' B]
    [SMulCommClass 𝕜' 𝕜 B] : SMulCommClass 𝕜' 𝕜 (WeightedConvAlgebra ν B) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ by simp only [ofConv_smul_apply, smul_comm]⟩
instance instIsScalarTower {𝕜' : Type*} [NormedRing 𝕜'] [Module 𝕜' B] [IsBoundedSMul 𝕜' B]
    [SMul 𝕜' 𝕜] [IsScalarTower 𝕜' 𝕜 B] : IsScalarTower 𝕜' 𝕜 (WeightedConvAlgebra ν B) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ by simp only [ofConv_smul_apply, smul_assoc]⟩
end Scalar

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedConvAlgebra ν B) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun a ↦ ‖a.ofConv‖
      map_zero' := by
        change ‖(toConv (0 : SequenceSpace.WeightedLp 1 ν Fact.out B)).ofConv‖ = 0; simp
      neg' := fun a ↦ by change ‖(toConv (-a.ofConv)).ofConv‖ = ‖a.ofConv‖; simp
      add_le' := fun a b ↦ by
        change ‖(toConv (a.ofConv + b.ofConv)).ofConv‖ ≤ ‖a.ofConv‖ + ‖b.ofConv‖
        simpa only [ofConv_toConv] using norm_add_le a.ofConv b.ofConv
      eq_zero_of_map_eq_zero' := fun _ h ↦ ofConv_injective (norm_eq_zero.mp h) }
theorem norm_def (a : WeightedConvAlgebra ν B) : ‖a‖ = ‖a.ofConv‖ := by
  change ‖a.ofConv‖ = ‖a.ofConv‖; rfl
@[simp] theorem norm_ofConv (a : WeightedConvAlgebra ν B) : ‖a.ofConv‖ = ‖a‖ := (norm_def a).symm
@[simp] theorem norm_toConv (f : SequenceSpace.WeightedLp 1 ν Fact.out B) :
    ‖(toConv f : WeightedConvAlgebra ν B)‖ = ‖f‖ := by rw [norm_def, ofConv_toConv]
instance instIsBoundedSMul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 B] [IsBoundedSMul 𝕜 B] :
    IsBoundedSMul 𝕜 (WeightedConvAlgebra ν B) :=
  IsBoundedSMul.of_norm_smul_le fun c a ↦ by
    rw [norm_def, norm_def]
    exact hasSum_le (fun g ↦ by
      rw [ofConv_smul_apply]
      calc ν g * ‖c • a.ofConv g‖
          ≤ ν g * (‖c‖ * ‖a.ofConv g‖) :=
            mul_le_mul_of_nonneg_left (norm_smul_le c _) (((Fact.out : ∀ x, 0 < ν x) g).le)
        _ = ‖c‖ * (ν g * ‖a.ofConv g‖) := by ring)
      (SequenceSpace.WeightedLp.hasSum_mul_norm_one (c • a).ofConv)
      ((SequenceSpace.WeightedLp.hasSum_mul_norm_one a.ofConv).mul_left ‖c‖)
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B] :
    NormedSpace 𝕜 (WeightedConvAlgebra ν B) where norm_smul_le := norm_smul_le

variable (ν B) in
/-- Isometric equivalence between `WeightedConvAlgebra ν B` and
`SequenceSpace.WeightedLp 1 ν Fact.out B`. -/
def isometryEquiv : WeightedConvAlgebra ν B ≃ᵢ SequenceSpace.WeightedLp 1 ν Fact.out B where
  toEquiv := ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by rw [dist_eq_norm, dist_eq_norm, norm_def]; rfl
instance instCompleteSpace [CompleteSpace B] : CompleteSpace (WeightedConvAlgebra ν B) :=
  (isometryEquiv ν B).completeSpace_iff.2 inferInstance
/-- `𝕜`-linear isometric equivalence with `SequenceSpace.WeightedLp 1 ν Fact.out B`. -/
def linearIsometryEquiv (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 B] :
    WeightedConvAlgebra ν B ≃ₗᵢ[𝕜] SequenceSpace.WeightedLp 1 ν Fact.out B where
  toLinearEquiv := ⟨⟨⟨ofConv, fun _ _ ↦ by rfl⟩, fun c a ↦
    SequenceSpace.WeightedLp.ext fun g ↦ by simp⟩, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩
  norm_map' := norm_ofConv
@[simp, grind =] theorem linearIsometryEquiv_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 B]
    (a : WeightedConvAlgebra ν B) : linearIsometryEquiv 𝕜 a = a.ofConv := by
  rw [linearIsometryEquiv]; rfl
@[simp, grind =] theorem linearIsometryEquiv_symm_apply {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 B] (f : SequenceSpace.WeightedLp 1 ν Fact.out B) :
    (linearIsometryEquiv 𝕜).symm f = toConv f := by rw [linearIsometryEquiv]; rfl
end BanachSpace
section SummabilityAndSingle
variable {G : Type*} {ν : G → ℝ} [Fact (∀ g, 0 < ν g)] {B : Type*} [NormedAddCommGroup B]
/-- Unconditional sum of weighted coordinate norms equals `‖a‖`. -/
theorem hasSum_norm (a : WeightedConvAlgebra ν B) :
    HasSum (fun g : G ↦ ν g * ‖a.ofConv g‖) ‖a‖ := by
  rw [norm_def]; exact SequenceSpace.WeightedLp.hasSum_mul_norm_one a.ofConv
theorem norm_eq_tsum (a : WeightedConvAlgebra ν B) : ‖a‖ = ∑' g : G, ν g * ‖a.ofConv g‖ :=
  (hasSum_norm a).tsum_eq.symm
theorem summable_norm_ofConv (a : WeightedConvAlgebra ν B) :
    Summable fun g : G ↦ ν g * ‖a.ofConv g‖ := (hasSum_norm a).summable
theorem norm_ofConv_apply_le (a : WeightedConvAlgebra ν B) (g : G) :
    ν g * ‖a.ofConv g‖ ≤ ‖a‖ := by
  rw [norm_def]; exact SequenceSpace.WeightedLp.norm_mul_apply_le_norm one_ne_zero a.ofConv g

/-- Point-mass element supported at `g : G` with value `b : B`. -/
def single (g : G) (b : B) : WeightedConvAlgebra ν B :=
  let := Classical.decEq G; toConv (SequenceSpace.WeightedLp.single 1 g b)
theorem single_def [DecidableEq G] (g : G) (b : B) :
    (single g b : WeightedConvAlgebra ν B) = toConv (SequenceSpace.WeightedLp.single 1 g b) := by
  ext h; simp only [single, ofConv_toConv, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]
  split_ifs <;> simp
@[simp] theorem ofConv_single [DecidableEq G] (g : G) (b : B) :
    (single g b : WeightedConvAlgebra ν B).ofConv = SequenceSpace.WeightedLp.single 1 g b := by
  rw [single_def, ofConv_toConv]
theorem ofConv_single_apply [DecidableEq G] (g h : G) (b : B) :
    (single g b : WeightedConvAlgebra ν B).ofConv h = if h = g then b else 0 := by
  rw [ofConv_single, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]
@[simp] theorem ofConv_single_self (g : G) (b : B) :
    (single g b : WeightedConvAlgebra ν B).ofConv g = b := by classical simp
theorem ofConv_single_of_ne {g h : G} (b : B) (hne : h ≠ g) :
    (single g b : WeightedConvAlgebra ν B).ofConv h = 0 := by
  classical rw [ofConv_single_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne]
@[simp] theorem single_add (g : G) (b₁ b₂ : B) :
    (single g (b₁ + b₂) : WeightedConvAlgebra ν B) = single g b₁ + single g b₂ := by
  ext h; by_cases hhg : h = g <;> simp [hhg, ofConv_single_of_ne]
@[simp] theorem single_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 B] [IsBoundedSMul 𝕜 B]
    (g : G) (c : 𝕜) (b : B) : (single g (c • b) : WeightedConvAlgebra ν B) = c • single g b := by
  ext h; rw [ofConv_smul_apply]
  by_cases hhg : h = g
  · subst hhg; simp
  · simp [ofConv_single_of_ne _ hhg]
/-- The norm of `single g b` in `WeightedConvAlgebra ν B` is `ν g * ‖b‖`. -/
@[simp] theorem norm_single (g : G) (b : B) :
    ‖(single g b : WeightedConvAlgebra ν B)‖ = ν g * ‖b‖ := by
  classical rw [norm_def, ofConv_single, SequenceSpace.WeightedLp.norm_single zero_lt_one]
/-- Unconditional expansion `a = ∑' g, single g (a.ofConv g)` in `WeightedConvAlgebra ν B`. -/
theorem hasSum_single (a : WeightedConvAlgebra ν B) :
    HasSum (fun g : G ↦ single g (a.ofConv g)) a := by
  classical
  let e : SequenceSpace.WeightedLp 1 ν Fact.out B ≃+ WeightedConvAlgebra ν B :=
    ⟨⟨toConv, ofConv, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ by rfl⟩
  have hmap := (SequenceSpace.WeightedLp.hasSum_single (p := 1) (w := ν) (hw := Fact.out) (B := B)
    ENNReal.one_ne_top a.ofConv).map e (isometryEquiv ν B).symm.continuous
  exact hmap.congr_fun fun g ↦ by
    change single g (a.ofConv g) = toConv (SequenceSpace.WeightedLp.single 1 g (a.ofConv g))
    exact single_def g (a.ofConv g)
instance instNontrivial [Nonempty G] [Nontrivial B] : Nontrivial (WeightedConvAlgebra ν B) := by
  obtain ⟨g⟩ := ‹Nonempty G›; obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  exact ⟨⟨single g b₁, single g b₂, fun h ↦ hb <| by
    simpa only [ofConv_single_self] using congrArg (·.ofConv g) h⟩⟩
end SummabilityAndSingle

section AlgebraStructure
variable {G : Type*} {ν : G → ℝ} [Fact (∀ g, 0 < ν g)] {B : Type*} [NormedRing B]

instance instOne [Zero G] : One (WeightedConvAlgebra ν B) := ⟨single 0 1⟩
theorem one_def [Zero G] : (1 : WeightedConvAlgebra ν B) = single 0 1 := by change toConv _ = _; rfl
@[simp] theorem ofConv_one_apply [Zero G] [DecidableEq G] (g : G) :
    (1 : WeightedConvAlgebra ν B).ofConv g = if g = 0 then 1 else 0 := by
  rw [one_def, ofConv_single_apply]
@[simp] theorem ofConv_one_zero [Zero G] : (1 : WeightedConvAlgebra ν B).ofConv 0 = 1 := by
  rw [one_def, ofConv_single_self]
theorem ofConv_one_of_ne [Zero G] {g : G} (hg : g ≠ 0) :
    (1 : WeightedConvAlgebra ν B).ofConv g = 0 := by rw [one_def]; exact ofConv_single_of_ne 1 hg
@[simp] theorem norm_one_eq [Zero G] :
    ‖(1 : WeightedConvAlgebra ν B)‖ = ν 0 * ‖(1 : B)‖ := by rw [one_def, norm_single]

variable [AddGroup G] [Fact (WeightSpace.IsSubmultWeight ν)]
omit [AddGroup G] [Fact (WeightSpace.IsSubmultWeight ν)] in
private theorem hν_nn (g : G) : 0 ≤ ν g := ((Fact.out : ∀ x, 0 < ν x) g).le
private def fiberEquiv (g : G) : G ≃ {p : G × G // p.1 + p.2 = g} :=
  ⟨fun h ↦ ⟨(h, -h + g), add_neg_cancel_left h g⟩, fun p ↦ p.val.1, fun _ ↦ rfl,
    fun p ↦ Subtype.ext <| Prod.ext rfl (eq_neg_add_of_add_eq p.property).symm⟩
omit [AddGroup G] [Fact (WeightSpace.IsSubmultWeight ν)] in
private theorem hasSum_weighted_norm_mul_pair (a b : WeightedConvAlgebra ν B) :
    HasSum (fun p : G × G ↦ (ν p.1 * ‖a.ofConv p.1‖) * (ν p.2 * ‖b.ofConv p.2‖)) (‖a‖ * ‖b‖) :=
  (hasSum_norm a).mul (hasSum_norm b) ((summable_norm_ofConv a).mul_of_nonneg
    (summable_norm_ofConv b) (fun _ ↦ mul_nonneg (hν_nn _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (hν_nn _) (norm_nonneg _)))
omit [Fact (WeightSpace.IsSubmultWeight ν)] in
private theorem hasSum_fiber (a b : WeightedConvAlgebra ν B) :
    HasSum (fun g : G ↦ ∑' p : {p : G × G // p.1 + p.2 = g},
      (ν p.val.1 * ‖a.ofConv p.val.1‖) * (ν p.val.2 * ‖b.ofConv p.val.2‖)) (‖a‖ * ‖b‖) :=
  (hasSum_weighted_norm_mul_pair a b).tsum_fiberwise (fun p : G × G ↦ p.1 + p.2)
private theorem conv_fiber_term_le (a b : WeightedConvAlgebra ν B) (g : G)
    (p : {p : G × G // p.1 + p.2 = g}) :
    ν g * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ ≤
      (ν p.val.1 * ‖a.ofConv p.val.1‖) * (ν p.val.2 * ‖b.ofConv p.val.2‖) := by
  have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  calc ν g * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖
      = ν (p.val.1 + p.val.2) * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ := by rw [p.property]
    _ ≤ (ν p.val.1 * ν p.val.2) * (‖a.ofConv p.val.1‖ * ‖b.ofConv p.val.2‖) :=
        mul_le_mul (hsub p.val.1 p.val.2) (_root_.norm_mul_le _ _) (norm_nonneg _)
          (mul_nonneg (hν_nn _) (hν_nn _))
    _ = (ν p.val.1 * ‖a.ofConv p.val.1‖) * (ν p.val.2 * ‖b.ofConv p.val.2‖) := by ring
/-- Summability of `‖a.ofConv p.1 * b.ofConv p.2‖` over `{p : G × G // p.1 + p.2 = g}`. -/
theorem summable_norm_ofConv_mul_fiber (a b : WeightedConvAlgebra ν B) (g : G) :
    Summable fun p : {p : G × G // p.1 + p.2 = g} ↦ ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ := by
  have hwg : 0 < ν g := (Fact.out : ∀ x, 0 < ν x) g
  simpa only [inv_mul_cancel_left₀ hwg.ne'] using (Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (hν_nn g) (norm_nonneg _)) (conv_fiber_term_le a b g)
    ((hasSum_weighted_norm_mul_pair a b).summable.subtype _)).mul_left (ν g)⁻¹
private theorem conv_fiber_norm_le (a b : WeightedConvAlgebra ν B) (g : G) :
    ν g * ‖∑' p : {p : G × G // p.1 + p.2 = g}, a.ofConv p.val.1 * b.ofConv p.val.2‖ ≤
      ∑' p : {p : G × G // p.1 + p.2 = g},
        (ν p.val.1 * ‖a.ofConv p.val.1‖) * (ν p.val.2 * ‖b.ofConv p.val.2‖) := by
  have hs := summable_norm_ofConv_mul_fiber a b g
  exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (hν_nn g)).trans <|
    (hs.tsum_mul_left (ν g)).symm.trans_le <| (hs.mul_left (ν g)).tsum_le_tsum
      (conv_fiber_term_le a b g) ((hasSum_weighted_norm_mul_pair a b).summable.subtype _)

/-- Weighted discrete group convolution on `WeightedConvAlgebra ν B`. -/
instance instMul : Mul (WeightedConvAlgebra ν B) where
  mul a b := toConv <| SequenceSpace.WeightedLp.ofSummableOne
    (fun g ↦ ∑' p : {p : G × G // p.1 + p.2 = g}, a.ofConv p.val.1 * b.ofConv p.val.2) (by
      exact Summable.of_nonneg_of_le (fun g ↦ mul_nonneg (hν_nn g) (norm_nonneg _))
        (conv_fiber_norm_le a b) (hasSum_fiber a b).summable)
@[simp, grind =] theorem ofConv_mul_apply (a b : WeightedConvAlgebra ν B) (g : G) :
    (a * b).ofConv g = ∑' p : {p : G × G // p.1 + p.2 =
        g}, a.ofConv p.val.1 * b.ofConv p.val.2 := by
  change (toConv (SequenceSpace.WeightedLp.ofSummableOne _ _)).ofConv g = _; simp
/-- On an additive group, `(a * b).ofConv g = ∑' h : G, a.ofConv h * b.ofConv (-h + g)`. -/
theorem ofConv_mul_eq_tsum_neg_add (a b : WeightedConvAlgebra ν B) (g : G) :
    (a * b).ofConv g = ∑' h : G, a.ofConv h * b.ofConv (-h + g) := by
  rw [ofConv_mul_apply]; exact
      ((fiberEquiv g).tsum_eq fun p ↦ a.ofConv p.val.1 * b.ofConv p.val.2).symm
/-- On an abelian group, `(a * b).ofConv g = ∑' h : G, a.ofConv h * b.ofConv (g - h)`. -/
theorem ofConv_mul_eq_tsum_sub {G' : Type*} [AddCommGroup G'] {ν' : G' → ℝ}
    [Fact (∀ g, 0 < ν' g)] [Fact (WeightSpace.IsSubmultWeight ν')]
    (a b : WeightedConvAlgebra ν' B) (g : G') :
    (a * b).ofConv g = ∑' h : G', a.ofConv h * b.ofConv (g - h) := by
  simpa only [neg_add_eq_sub] using ofConv_mul_eq_tsum_neg_add a b g
/-- Submultiplicativity of the weighted `ℓ¹` norm under convolution: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : WeightedConvAlgebra ν B) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  hasSum_le (fun g ↦ by simpa only [ofConv_mul_apply] using conv_fiber_norm_le a b g)
    (hasSum_norm (a * b)) (hasSum_fiber a b)

@[simp] theorem single_mul_single (g₁ g₂ : G) (b₁ b₂ : B) :
    (single g₁ b₁ : WeightedConvAlgebra ν B) * single g₂ b₂ = single (g₁ + g₂) (b₁ * b₂) := by
  ext g
  rw [ofConv_mul_eq_tsum_neg_add, tsum_eq_single g₁ fun _ hh ↦ by
    rw [ofConv_single_of_ne b₁ hh, zero_mul], ofConv_single_self]
  by_cases hg : g = g₁ + g₂
  · subst hg; simp
  · rw [ofConv_single_of_ne b₂ (fun h ↦ hg (eq_add_of_neg_add_eq h)), mul_zero,
      ofConv_single_of_ne (b₁ * b₂) hg]

variable [CompleteSpace B]
theorem summable_ofConv_mul_fiber (a b : WeightedConvAlgebra ν B) (g : G) :
    Summable fun p : {p : G × G // p.1 + p.2 = g} ↦ a.ofConv p.val.1 * b.ofConv p.val.2 :=
  (summable_norm_ofConv_mul_fiber a b g).of_norm
private theorem summable_ofConv_mul_neg_add (a b : WeightedConvAlgebra ν B) (g : G) :
    Summable fun h : G ↦ a.ofConv h * b.ofConv (-h + g) :=
  (fiberEquiv g).summable_iff.2 (summable_ofConv_mul_fiber a b g)

private theorem mul_assoc_aux (a b c : WeightedConvAlgebra ν B) : a * b * c = a * (b * c) := by
  ext g; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  have hpos : ∀ x, 0 < ν x := Fact.out
  let F : G × G → B := fun p ↦ a.ofConv p.1 * b.ofConv p.2 * c.ofConv (-p.2 + (-p.1 + g))
  have hF : Summable F := by
    have hscaled : Summable fun p : G × G ↦ ν g * ‖F p‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hpos g).le (norm_nonneg _)) (fun p ↦ by
        set w := -p.2 + (-p.1 + g)
        have hwt : ν g ≤ ν p.1 * (ν p.2 * ν w) := (by simp [w] : ν g = ν (p.1 + (p.2 + w))).trans_le
          ((hsub _ _).trans (mul_le_mul_of_nonneg_left (hsub _ _) (hpos p.1).le))
        have h1 : ν g * ‖F p‖ ≤ ν g * (‖a.ofConv p.1‖ * ‖b.ofConv p.2‖ * ‖c.ofConv w‖) :=
          mul_le_mul_of_nonneg_left ((_root_.norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg _))) (hpos g).le
        have h2 : ν g * ‖c.ofConv w‖ ≤ ν p.1 * ν p.2 * ‖c‖ :=
          (mul_le_mul_of_nonneg_right hwt (norm_nonneg _)).trans <| by
            linarith [mul_le_mul_of_nonneg_left (norm_ofConv_apply_le c w)
              (mul_nonneg (hpos p.1).le (hpos p.2).le)]
        nlinarith [norm_nonneg (a.ofConv p.1), norm_nonneg (b.ofConv p.2),
          mul_nonneg (norm_nonneg (a.ofConv p.1)) (norm_nonneg (b.ofConv p.2))])
        ((hasSum_weighted_norm_mul_pair a b).summable.mul_right ‖c‖)
    exact (by simpa only [inv_mul_cancel_left₀ (hpos g).ne'] using hscaled.mul_left (ν g)⁻¹ :
      Summable fun p : G × G ↦ ‖F p‖).of_norm
  have hrhs : (∑' p : G × G, F p) = (a * (b * c)).ofConv g := by
    rw [hF.tsum_prod, ofConv_mul_eq_tsum_neg_add]; refine tsum_congr fun u ↦ ?_
    rw [ofConv_mul_eq_tsum_neg_add, ← (summable_ofConv_mul_neg_add b c (-u + g)).tsum_mul_left]
    exact tsum_congr fun _ ↦ mul_assoc _ _ _
  let e : G × G ≃ G × G := ⟨fun q ↦ (q.2, -q.2 + q.1), fun p ↦ (p.1 + p.2, p.1),
    fun q ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hlhs : (∑' p : G × G, F p) = (a * b * c).ofConv g := by
    refine (e.tsum_eq F).symm.trans <| (e.summable_iff.2 hF).tsum_prod.trans ?_
    rw [ofConv_mul_eq_tsum_neg_add]; refine tsum_congr fun w ↦ ?_
    rw [ofConv_mul_eq_tsum_neg_add, ← (summable_ofConv_mul_neg_add a b w).tsum_mul_right]
    exact tsum_congr fun _ ↦ by simp [e, F, add_assoc]
  exact hlhs.symm.trans hrhs

/-- Unital Banach ring structure on `WeightedConvAlgebra ν B`. -/
instance instNormedRing : NormedRing (WeightedConvAlgebra ν B) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  npow := npowRec
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by
    ext g; rw [ofConv_mul_eq_tsum_neg_add, tsum_eq_single 0 fun _ hx ↦ by
      rw [ofConv_one_of_ne hx, zero_mul]]; simp
  mul_one a := by
    ext g; rw [ofConv_mul_eq_tsum_neg_add, tsum_eq_single g fun h hy ↦ by
      rw [ofConv_one_of_ne (fun h0 ↦ hy <| by
        have := congrArg (h + ·) h0; simpa only [add_neg_cancel_left, add_zero] using this.symm),
        mul_zero]]; simp
  left_distrib a b c := by
    ext g; simp only [ofConv_mul_apply, ofConv_add_apply, mul_add]
    exact (summable_ofConv_mul_fiber a b g).tsum_add (summable_ofConv_mul_fiber a c g)
  right_distrib a b c := by
    ext g; simp only [ofConv_mul_apply, ofConv_add_apply, add_mul]
    exact (summable_ofConv_mul_fiber a c g).tsum_add (summable_ofConv_mul_fiber b c g)
  zero_mul a := by ext g; simp [ofConv_mul_apply]
  mul_zero a := by ext g; simp [ofConv_mul_apply]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

/-- Unital Banach `𝕜`-algebra structure on `WeightedConvAlgebra ν B`. -/
instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 B] :
    NormedAlgebra 𝕜 (WeightedConvAlgebra ν B) :=
  { Algebra.ofModule
      (fun c a b ↦ by
        ext g; simp only [ofConv_mul_apply, ofConv_smul_apply, smul_mul_assoc]
        exact ((summable_ofConv_mul_fiber a b g).hasSum.const_smul c).tsum_eq)
      (fun c a b ↦ by
        ext g; simp only [ofConv_mul_apply, ofConv_smul_apply, mul_smul_comm]
        exact ((summable_ofConv_mul_fiber a b g).hasSum.const_smul c).tsum_eq) with
    norm_smul_le := norm_smul_le }
@[simp] theorem algebraMap_eq_single {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 B] (c : 𝕜) :
    algebraMap 𝕜 (WeightedConvAlgebra ν B) c = single 0 (algebraMap 𝕜 B c) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, Algebra.algebraMap_eq_smul_one]
end AlgebraStructure

section CommRingStructure
variable {G : Type*} [AddCommGroup G] {ν : G → ℝ} {B : Type*} [NormedCommRing B]
  [CompleteSpace B] [Fact (∀ g, 0 < ν g)] [Fact (WeightSpace.IsSubmultWeight ν)]

/-- Commutative Banach algebra structure when `G` is abelian and `B` is commutative. -/
instance instNormedCommRing : NormedCommRing (WeightedConvAlgebra ν B) where
  __ := instNormedRing
  mul_comm a b := by
    ext g; simp only [ofConv_mul_eq_tsum_sub]
    let e : G ≃ G := ⟨fun h ↦ g - h, fun h ↦ g - h, fun _ ↦ by simp, fun _ ↦ by simp⟩
    exact (e.tsum_eq _).symm.trans (tsum_congr fun _ ↦ by simp [e, mul_comm])
end CommRingStructure

section StarStructure
variable {G : Type*} [AddGroup G] {ν : G → ℝ} {B : Type*} [NormedRing B] [StarRing B]
  [NormedStarGroup B] [Fact (∀ g, 0 < ν g)] [Fact (WeightSpace.IsSymmWeight ν)]

private theorem hasSum_norm_involution (a : WeightedConvAlgebra ν B) :
    HasSum (fun g : G ↦ ν g * ‖star (a.ofConv (-g))‖) ‖a‖ :=
  ((Equiv.neg G).hasSum_iff.2 (hasSum_norm a)).congr_fun fun g ↦ by
    simp only [Function.comp_def, Equiv.neg_apply, norm_star,
      (Fact.out : WeightSpace.IsSymmWeight ν) g]

/-- Group involution on `WeightedConvAlgebra ν B`: `(star a).ofConv g = star (a.ofConv (-g))`. -/
instance instStar : Star (WeightedConvAlgebra ν B) where
  star a := toConv <| SequenceSpace.WeightedLp.ofSummableOne
    (fun g ↦ star (a.ofConv (-g))) (by exact (hasSum_norm_involution a).summable)

@[simp, grind =] theorem ofConv_star_apply (a : WeightedConvAlgebra ν B) (g : G) :
    (star a).ofConv g = star (a.ofConv (-g)) := by
  change (toConv (SequenceSpace.WeightedLp.ofSummableOne _ _)).ofConv g = _; simp
@[simp] theorem star_single (g : G) (b : B) :
    star (single g b : WeightedConvAlgebra ν B) = single (-g) (star b) := by
  ext h; rw [ofConv_star_apply]
  by_cases hhg : h = -g
  · subst hhg; simp
  · rw [ofConv_single_of_ne b (fun h0 ↦ hhg (neg_eq_iff_eq_neg.mp h0)), star_zero,
      ofConv_single_of_ne (star b) hhg]
theorem norm_star_eq (a : WeightedConvAlgebra ν B) : ‖star a‖ = ‖a‖ :=
  (hasSum_norm (star a)).unique ((hasSum_norm_involution a).congr_fun fun _ ↦ rfl)
instance instStarAddMonoid : StarAddMonoid (WeightedConvAlgebra ν B) where
  star_involutive a := by ext g; simp [ofConv_star_apply]
  star_add a b := by ext g; simp [ofConv_star_apply]
instance instNormedStarGroup : NormedStarGroup (WeightedConvAlgebra ν B) where
  norm_star_le a := (norm_star_eq a).le
instance instStarModule {𝕜 : Type*} [NormedRing 𝕜] [StarRing 𝕜] [Module 𝕜 B]
    [IsBoundedSMul 𝕜 B] [StarModule 𝕜 B] : StarModule 𝕜 (WeightedConvAlgebra ν B) where
  star_smul c a := by ext g; simp [ofConv_star_apply, star_smul]

/-- `StarRing` structure on `WeightedConvAlgebra ν B` for symmetric submultiplicative weights. -/
instance instStarRing [CompleteSpace B] [Fact (WeightSpace.IsSubmultWeight ν)] :
    StarRing (WeightedConvAlgebra ν B) where
  __ := instStarAddMonoid
  star_mul a b := by
    ext g; rw [ofConv_star_apply, ofConv_mul_apply, ofConv_mul_apply]
    let e : {p : G × G // p.1 + p.2 = -g} ≃ {q : G × G // q.1 + q.2 = g} :=
      ⟨fun p ↦ ⟨(-p.val.2, -p.val.1), by rw [← neg_add_rev, p.property, neg_neg]⟩,
        fun q ↦ ⟨(-q.val.2, -q.val.1), by rw [← neg_add_rev, q.property]⟩,
        fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩
    exact (summable_ofConv_mul_fiber a b (-g)).hasSum.star.tsum_eq.symm.trans <|
      (tsum_congr fun p ↦ by simp [e, star_mul]).trans (e.tsum_eq _)
end StarStructure

end WeightedConvAlgebra

/-! ### 2. Weighted Discrete Young Convolution Inequality -/

section YoungInequality
variable {G 𝕜 B : Type*} [AddCommGroup G] [NormedRing 𝕜] [NormedAddCommGroup B]
  [Module 𝕜 B] [IsBoundedSMul 𝕜 B] {ν m : G → ℝ} {hν : ∀ g, 0 < ν g} {hm : ∀ g, 0 < m g}

private theorem young_pointwise_bound {C : ℝ} (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    {p : ℝ≥0∞} (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B)
    (k l : G) :
    m k * ‖d (k - l) • f l‖ ≤ C * ((ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖)) := by
  have hm_k : m k ≤ C * m l * ν (k - l) := by simpa only [add_sub_cancel] using hmν l (k - l)
  calc m k * ‖d (k - l) • f l‖
      ≤ m k * (‖d (k - l)‖ * ‖f l‖) := mul_le_mul_of_nonneg_left (norm_smul_le _ _) (hm k).le
    _ ≤ (C * m l * ν (k - l)) * (‖d (k - l)‖ * ‖f l‖) :=
        mul_le_mul_of_nonneg_right hm_k (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C * ((ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖)) := by ring
omit [Module 𝕜 B] [IsBoundedSMul 𝕜 B] in
private theorem young_summable_prod {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G) :
    Summable fun l : G ↦ (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (hν _).le (norm_nonneg _))
    (mul_nonneg (hm _).le (norm_nonneg _)))
    (fun l ↦ mul_le_mul_of_nonneg_left
      (SequenceSpace.WeightedLp.norm_mul_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f l)
      (mul_nonneg (hν _).le (norm_nonneg _)))
    (((Equiv.subLeft k).summable_iff.2
      (SequenceSpace.WeightedLp.summable_mul_norm_one d)).mul_right ‖f‖)
/-- Summability of `‖d (k - l) • f l‖` for `d ∈ ℓ¹_ν(G; 𝕜)` and `f ∈ ℓ^p_m(G; B)`. -/
theorem summable_norm_weightedConv_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G) :
    Summable fun l : G ↦ ‖d (k - l) • f l‖ := by
  simpa only [inv_mul_cancel_left₀ (hm k).ne'] using (Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (hm k).le (norm_nonneg _)) (young_pointwise_bound hmν d f k)
    ((young_summable_prod d f k).mul_left C)).mul_left (m k)⁻¹
/-- Summability of the weighted discrete convolution series `∑' l, d (k - l) • f l`. -/
theorem summable_weightedConv_apply [CompleteSpace B] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G) :
    Summable fun l : G ↦ d (k - l) • f l :=
  (summable_norm_weightedConv_apply hmν d f k).of_norm
private theorem m_mul_norm_tsum_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G) :
    m k * ‖∑' l : G, d (k - l) • f l‖ ≤
      C * ∑' l : G, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) := by
  have hs := summable_norm_weightedConv_apply hmν d f k
  have hmaj := young_summable_prod d f k
  exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (hm k).le).trans <|
    (hs.tsum_mul_left (m k)).symm.trans_le <| ((hs.mul_left (m k)).tsum_le_tsum
      (young_pointwise_bound hmν d f k) (hmaj.mul_left C)).trans_eq (hmaj.tsum_mul_left C)
private theorem young_infty_pointwise {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp ∞ m hm B) (k : G) :
    m k * ‖∑' l : G, d (k - l) • f l‖ ≤ C * ‖d‖ * ‖f‖ := by
  have hd_sub : HasSum (fun l : G ↦ ν (k - l) * ‖d (k - l)‖) ‖d‖ :=
    (Equiv.subLeft k).hasSum_iff.2 (SequenceSpace.WeightedLp.hasSum_mul_norm_one d)
  have hsum_le : ∑' l : G, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) ≤ ‖d‖ * ‖f‖ :=
    ((young_summable_prod d f k).tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_left
      (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f l)
      (mul_nonneg (hν _).le (norm_nonneg _))) (hd_sub.summable.mul_right ‖f‖)).trans_eq <| by
        rw [hd_sub.summable.tsum_mul_right, hd_sub.tsum_eq]
  exact (m_mul_norm_tsum_le hmν d f k).trans <| by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum_le hC.le
omit [Module 𝕜 B] [IsBoundedSMul 𝕜 B] in
private theorem young_finite_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G)
    (s : Finset G) :
    (∑ l ∈ s, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖)) ^ p.toReal ≤
      ‖d‖ ^ (p.toReal - 1) * ∑ l ∈ s, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) ^ p.toReal := by
  set a : G → ℝ := fun x ↦ ν x * ‖d x‖; set b : G → ℝ := fun l ↦ m l * ‖f l‖; set r : ℝ := p.toReal
  have hr1 : 1 ≤ r := by
    simpa only [r, ENNReal.toReal_one] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have ha_nn : ∀ x, 0 ≤ a x := fun x ↦ mul_nonneg (hν x).le (norm_nonneg _)
  have hb_nn : ∀ l, 0 ≤ b l := fun l ↦ mul_nonneg (hm l).le (norm_nonneg _)
  set S : ℝ := ∑ l ∈ s, a (k - l)
  have hS_le_d : S ≤ ‖d‖ := by
    have hle := ((Equiv.subLeft k).summable_iff.2
      (SequenceSpace.WeightedLp.summable_mul_norm_one d)).sum_le_tsum s (fun _ _ ↦ ha_nn _)
    change S ≤ ∑' l : G, a (Equiv.subLeft k l) at hle
    rwa [(Equiv.subLeft k).tsum_eq a,
      (SequenceSpace.WeightedLp.hasSum_mul_norm_one d).tsum_eq] at hle
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ ha_nn _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ha_nn _).1 hS0.symm
    rw [Finset.sum_eq_zero fun l hl ↦ by rw [show ν (k - l) * ‖d (k - l)‖ = 0 from ha0 l hl,
        zero_mul], Real.zero_rpow hr_pos.ne']
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg d) _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ha_nn _) (Real.rpow_nonneg (hb_nn _) _))
  · have hmean := Real.arith_mean_le_rpow_mean s (fun l ↦ a (k - l) / S) b
      (fun _ _ ↦ div_nonneg (ha_nn _) hS_nn) (by rw [← Finset.sum_div, div_self hS_pos.ne'])
      (fun l _ ↦ hb_nn l) hr1
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (div_nonneg (ha_nn _) hS_nn) (hb_nn l)) hmean hr_pos.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ mul_nonneg (div_nonneg (ha_nn _) hS_nn)
      (Real.rpow_nonneg (hb_nn l) _)), one_div_mul_cancel hr_pos.ne', Real.rpow_one,
      show ∑ l ∈ s, a (k - l) / S * b l = (∑ l ∈ s, a (k - l) * b l) / S by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ l ∈ s, a (k - l) / S * b l ^ r = (∑ l ∈ s, a (k - l) * b l ^ r) / S by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ha_nn _) (hb_nn _)) hS_nn] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hS_nn r)
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hS_pos r).ne',
      show S ^ r * ((∑ l ∈ s, a (k - l) * b l ^ r) / S) = S ^ (r - 1) * ∑ l ∈ s, a (k - l) * b l ^ r
        by rw [mul_div_left_comm, div_eq_mul_inv, ← Real.rpow_neg_one S, ← Real.rpow_add hS_pos,
          sub_eq_add_neg, mul_comm]] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hS_nn hS_le_d (sub_nonneg.mpr hr1))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ha_nn _) (Real.rpow_nonneg (hb_nn _) _)))
omit [Module 𝕜 B] [IsBoundedSMul 𝕜 B] in
private theorem young_tsum_rpow_hasSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) :
    HasSum (fun k : G ↦ ‖d‖ ^ (p.toReal - 1) *
      ∑' l : G, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) ^ p.toReal) ((‖d‖ * ‖f‖) ^ p.toReal) := by
  set a : G → ℝ := fun x ↦ ν x * ‖d x‖; set r : ℝ := p.toReal
  have hr_pos : 0 < r := zero_lt_one.trans_le (by
    simpa only [r, ENNReal.toReal_one] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
  have ha_sum : Summable fun x : G ↦ ‖a x‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one d).congr fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hν x).le (norm_nonneg _))]
  have hb_has : HasSum (fun l : G ↦ (m l * ‖f l‖) ^ r) (‖f‖ ^ r) :=
    SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hr_pos f
  have hb_sum : Summable fun l : G ↦ ‖(m l * ‖f l‖) ^ r‖ := hb_has.summable.congr fun l ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (hm l).le (norm_nonneg _)) _)]
  have hconv := DiscreteConvolution.hasSum_tsum_mul_sub ha_sum hb_sum
  rw [(SequenceSpace.WeightedLp.hasSum_mul_norm_one d).tsum_eq, hb_has.tsum_eq] at hconv
  have hconv' : HasSum (fun k : G ↦ ∑' l : G, a (k - l) * (m l * ‖f l‖) ^ r) (‖d‖ * ‖f‖ ^ r) :=
    hconv.congr_fun fun k ↦ (tsum_congr fun _ ↦ by
      simp only [Equiv.subLeft_apply, sub_sub_cancel]).trans
      ((Equiv.subLeft k).tsum_eq fun y ↦ a y * (m (k - y) * ‖f (k - y)‖) ^ r)
  have hpow_eq : ‖d‖ ^ (r - 1) * (‖d‖ * ‖f‖ ^ r) = (‖d‖ * ‖f‖) ^ r := by
    rcases (norm_nonneg d).eq_or_lt with hd0 | hd_pos
    · rw [← hd0, zero_mul, mul_zero, zero_mul, Real.zero_rpow hr_pos.ne']
    · rw [← mul_assoc, ← Real.rpow_add_one hd_pos.ne', sub_add_cancel,
        Real.mul_rpow (norm_nonneg d) (norm_nonneg f)]
  simpa only [hpow_eq] using hconv'.mul_left (‖d‖ ^ (r - 1))
private theorem young_finite_pointwise {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {C : ℝ} (hC : 0 < C) (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G) :
    (m k * ‖∑' l : G, d (k - l) • f l‖) ^ p.toReal ≤
      C ^ p.toReal * (‖d‖ ^ (p.toReal - 1) *
        ∑' l : G, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) ^ p.toReal) := by
  have hr_pos : 0 < p.toReal := zero_lt_one.trans_le (by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
  have hmaj2 : Summable fun l : G ↦ (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) ^ p.toReal :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (hν _).le (norm_nonneg _))
      (Real.rpow_nonneg (mul_nonneg (hm _).le (norm_nonneg _)) _))
      (fun l ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (hm l).le
        (norm_nonneg _)) (SequenceSpace.WeightedLp.norm_mul_apply_le_norm
          (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f l) hr_pos.le)
        (mul_nonneg (hν _).le (norm_nonneg _)))
      (((Equiv.subLeft k).summable_iff.2
        (SequenceSpace.WeightedLp.summable_mul_norm_one d)).mul_right (‖f‖ ^ p.toReal))
  have htsum_lim : (∑' l : G, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖)) ^ p.toReal ≤
      ‖d‖ ^ (p.toReal - 1) * ∑' l : G, (ν (k - l) * ‖d (k - l)‖) * (m l * ‖f l‖) ^ p.toReal :=
    le_of_tendsto ((Real.continuous_rpow_const hr_pos.le).tendsto _ |>.comp
      (young_summable_prod d f k).hasSum)
      (Eventually.of_forall fun s ↦ (young_finite_rpow_le hp_top d f k s).trans <|
        mul_le_mul_of_nonneg_left (hmaj2.sum_le_tsum s fun _ _ ↦ mul_nonneg
          (mul_nonneg (hν _).le (norm_nonneg _))
          (Real.rpow_nonneg (mul_nonneg (hm _).le (norm_nonneg _)) _))
          (Real.rpow_nonneg (norm_nonneg d) _))
  exact (Real.rpow_le_rpow (mul_nonneg (hm k).le (norm_nonneg _)) (m_mul_norm_tsum_le hmν d f k)
    hr_pos.le).trans <| (Real.mul_rpow hC.le (tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg
      (hν _).le (norm_nonneg _)) (mul_nonneg (hm _).le (norm_nonneg _)))).trans_le <|
      mul_le_mul_of_nonneg_left htsum_lim (Real.rpow_nonneg hC.le _)

/-- **Weighted Discrete Young Inequality (membership)**: `d * f ∈ ℓ^p_m(G; B)`. -/
theorem memℓp_weightedConv {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) :
    Memℓp (fun k : G ↦ m k * ‖∑' l : G, d (k - l) • f l‖) p := by
  by_cases hp_top : p = ∞
  · subst hp_top
    refine memℓp_infty ⟨C * ‖d‖ * ‖f‖, ?_⟩; rintro _ ⟨k, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm k).le (norm_nonneg _))] using
      young_infty_pointwise hC hmν d f k
  · refine memℓp_gen <| Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm k).le (norm_nonneg _))]
        exact young_finite_pointwise hp_top hC hmν d f k)
      ((young_tsum_rpow_hasSum hp_top d f).summable.mul_left (C ^ p.toReal))
/-- Weighted discrete convolution `d * f ∈ ℓ^p_m(G; B)` for a `ν`-moderate weight `m`. -/
def weightedConv {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) :
    SequenceSpace.WeightedLp p m hm B :=
  SequenceSpace.WeightedLp.ofMemℓp (fun k : G ↦ ∑' l : G, d (k - l) • f l)
    (memℓp_weightedConv hC hmν d f)
theorem weightedConv_def {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) :
    weightedConv hC hmν d f =
      SequenceSpace.WeightedLp.ofMemℓp (fun k : G ↦ ∑' l : G, d (k - l) • f l)
        (memℓp_weightedConv hC hmν d f) := by rw [weightedConv]
@[simp, grind =] theorem weightedConv_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) (k : G) :
    weightedConv hC hmν d f k = ∑' l : G, d (k - l) • f l := by
  rw [weightedConv_def, SequenceSpace.WeightedLp.ofMemℓp_apply]

/-- **Weighted Discrete Young Inequality**: `‖weightedConv hC hmν d f‖ ≤ C * ‖d‖ * ‖f‖`. -/
theorem norm_weightedConv_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y)
    (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) (f : SequenceSpace.WeightedLp p m hm B) :
    ‖weightedConv hC hmν d f‖ ≤ C * ‖d‖ * ‖f‖ := by
  by_cases hp_top : p = ∞
  · subst hp_top
    exact SequenceSpace.WeightedLp.norm_le_of_forall_mul_le _
      (mul_nonneg (mul_nonneg hC.le (norm_nonneg d)) (norm_nonneg f)) fun k ↦ by
        simpa only [weightedConv_apply] using young_infty_pointwise hC hmν d f k
  · have hr_pos : 0 < p.toReal := zero_lt_one.trans_le (by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
    have hmaj := (young_tsum_rpow_hasSum hp_top d f).mul_left (C ^ p.toReal)
    rw [← Real.mul_rpow hC.le (mul_nonneg (norm_nonneg d) (norm_nonneg f)), ← mul_assoc] at hmaj
    exact (Real.rpow_le_rpow_iff (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC.le (norm_nonneg d)) (norm_nonneg f)) hr_pos).1 <|
      hasSum_le (fun k ↦ by
        simpa only [weightedConv_apply] using young_finite_pointwise hp_top hC hmν d f k)
        (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hr_pos (weightedConv hC hmν d f)) hmaj
/-- Weighted discrete convolution as a bounded operator `ℓ^p_m(G; B) →L[𝕜'] ℓ^p_m(G; B)`. -/
def weightedConvCLM [CompleteSpace B] {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜' : Type*) [NormedField 𝕜']
    [NormedSpace 𝕜' B] [SMulCommClass 𝕜 𝕜' B] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y) (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) :
    SequenceSpace.WeightedLp p m hm B →L[𝕜'] SequenceSpace.WeightedLp p m hm B :=
  LinearMap.mkContinuous ⟨⟨weightedConv hC hmν d, fun f₁ f₂ ↦ by
    ext k; simp only [weightedConv_apply, SequenceSpace.WeightedLp.add_apply, smul_add]
    exact (summable_weightedConv_apply hmν d f₁ k).tsum_add
      (summable_weightedConv_apply hmν d f₂ k)⟩,
    fun c f ↦ by
      ext k; simp only [weightedConv_apply, SequenceSpace.WeightedLp.smul_apply, smul_comm _ c]
      exact ((summable_weightedConv_apply hmν d f k).hasSum.const_smul c).tsum_eq⟩ (C * ‖d‖) fun f ↦
    (norm_weightedConv_le hC hmν d f).trans_eq (by ring)
@[simp, grind =] theorem weightedConvCLM_apply [CompleteSpace B] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (𝕜' : Type*) [NormedField 𝕜'] [NormedSpace 𝕜' B] [SMulCommClass 𝕜 𝕜' B] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y) (d : SequenceSpace.WeightedLp 1 ν hν 𝕜)
    (f : SequenceSpace.WeightedLp p m hm B) :
    weightedConvCLM 𝕜' hC hmν d f = weightedConv hC hmν d f := by rw [weightedConvCLM]; rfl
theorem norm_weightedConvCLM_le [CompleteSpace B] {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜' : Type*)
    [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' B] [SMulCommClass 𝕜 𝕜' B] {C : ℝ} (hC : 0 < C)
    (hmν : ∀ x y : G, m (x + y) ≤ C * m x * ν y) (d : SequenceSpace.WeightedLp 1 ν hν 𝕜) :
    ‖weightedConvCLM (p := p) (m := m) (hm := hm) (B := B) 𝕜' hC hmν d‖ ≤ C * ‖d‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hC.le (norm_nonneg d)) _
end YoungInequality

/-! ### 3. GRS Lower Bounds, Torus Fourier Evaluation, and Beurling–Gelfand Characters -/

section LatticeWeights
/-- A strictly positive, submultiplicative GRS weight on an additive monoid satisfies `1 ≤ w g`. -/
theorem one_le_of_hasGRSCondition {G : Type*} [AddMonoid G] {w : G → ℝ}
    (hpos : WeightSpace.IsPosWeight w) (hsub : WeightSpace.IsSubmultWeight w)
    (hgrs : WeightSpace.HasGRSCondition w) (g : G) : 1 ≤ w g := by
  have hpow : ∀ n : ℕ, 1 ≤ n → w (n • g) ≤ (w g) ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [succ_nsmul, pow_succ]
      exact (hsub (k • g) g).trans (mul_le_mul_of_nonneg_right ih (hpos g).le)
  exact le_of_tendsto (hgrs g) <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := Real.rpow_le_rpow (hpos _).le (hpow n hn) (inv_nonneg.mpr hn_pos.le)
    rwa [← Real.rpow_natCast (w g) n, ← Real.rpow_mul (hpos g).le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h1
theorem isPosWeight_comp_intVec {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsPosWeight ν) : WeightSpace.IsPosWeight (ν ∘ DiscreteConvolution.intVec) :=
  fun k ↦ hν (DiscreteConvolution.intVec k)
theorem isSubmultWeight_comp_intVec {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSubmultWeight ν) :
    WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec) := fun _ _ ↦ by
  simp only [Function.comp_apply, DiscreteConvolution.intVec_add]; exact hν _ _
theorem isSymmWeight_comp_intVec {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSymmWeight ν) :
    WeightSpace.IsSymmWeight (ν ∘ DiscreteConvolution.intVec) := fun _ ↦ by
  simp only [Function.comp_apply, DiscreteConvolution.intVec_neg]; exact hν _
theorem hasGRSCondition_comp_intVec {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.HasGRSCondition ν) :
    WeightSpace.HasGRSCondition (ν ∘ DiscreteConvolution.intVec) := fun k ↦ by
  simpa only [Function.comp_apply, DiscreteConvolution.intVec_nsmul, Nat.cast_smul_eq_nsmul] using
    hν (DiscreteConvolution.intVec k)
end LatticeWeights

section TorusEvaluation
variable {d : ℕ} {w : (Fin d → ℤ) → ℝ} [Fact (∀ k, 0 < w k)] {B : Type*}
/-- Multidimensional torus Fourier evaluation `∑' k, exp (i ⟪intVec k, ξ⟫) • a.ofConv k`. -/
def evalTorus [NormedAddCommGroup B] [SMul ℂ B] (a : WeightedConvAlgebra w B)
    (ξ : EuclideanSpace ℝ (Fin d)) : B :=
  ∑' k : Fin d → ℤ, Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k
theorem evalTorus_def [NormedAddCommGroup B] [SMul ℂ B] (a : WeightedConvAlgebra w B)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    evalTorus a ξ = ∑' k : Fin d → ℤ,
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k := by
  rw [evalTorus]

section NormedEvaluation
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
omit [NormedSpace ℂ B] in
theorem summable_norm_ofConv_of_one_le (hw : ∀ k, 1 ≤ w k) (a : WeightedConvAlgebra w B) :
    Summable fun k : Fin d → ℤ ↦ ‖a.ofConv k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)))
    (WeightedConvAlgebra.summable_norm_ofConv a)
theorem summable_norm_evalTorus_term (hw : ∀ k, 1 ≤ w k) (a : WeightedConvAlgebra w B)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℤ ↦
      ‖Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k‖ := by
  simpa only [norm_smul, DiscreteConvolution.norm_exp_I_inner_intVec, one_mul] using
    summable_norm_ofConv_of_one_le hw a
theorem summable_evalTorus_term [CompleteSpace B] (hw : ∀ k, 1 ≤ w k)
    (a : WeightedConvAlgebra w B) (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℤ ↦
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k :=
  (summable_norm_evalTorus_term hw a ξ).of_norm
@[simp] theorem evalTorus_zero (ξ : EuclideanSpace ℝ (Fin d)) :
    evalTorus (0 : WeightedConvAlgebra w B) ξ = 0 := by simp [evalTorus_def]
@[simp] theorem evalTorus_single (k : Fin d → ℤ) (b : B) (ξ : EuclideanSpace ℝ (Fin d)) :
    evalTorus (WeightedConvAlgebra.single k b : WeightedConvAlgebra w B) ξ =
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • b := by
  rw [evalTorus_def, tsum_eq_single k (fun _ hl ↦ by
    rw [WeightedConvAlgebra.ofConv_single_of_ne b hl, smul_zero]),
    WeightedConvAlgebra.ofConv_single_self]
theorem evalTorus_add [CompleteSpace B] (hw : ∀ k, 1 ≤ w k) (a b : WeightedConvAlgebra w B)
    (ξ : EuclideanSpace ℝ (Fin d)) : evalTorus (a + b) ξ = evalTorus a ξ + evalTorus b ξ := by
  simp only [evalTorus_def, WeightedConvAlgebra.ofConv_add_apply, smul_add]
  exact (summable_evalTorus_term hw a ξ).tsum_add (summable_evalTorus_term hw b ξ)
theorem evalTorus_smul [CompleteSpace B] (hw : ∀ k, 1 ≤ w k) (c : ℂ)
    (a : WeightedConvAlgebra w B) (ξ : EuclideanSpace ℝ (Fin d)) :
    evalTorus (c • a) ξ = c • evalTorus a ξ := by
  simp only [evalTorus_def, WeightedConvAlgebra.ofConv_smul_apply, smul_comm _ c]
  exact ((summable_evalTorus_term hw a ξ).hasSum.const_smul c).tsum_eq
end NormedEvaluation

section RingEvaluation
variable [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Fact (WeightSpace.IsSubmultWeight w)]
omit [CompleteSpace B] [Fact (WeightSpace.IsSubmultWeight w)] in
@[simp] theorem evalTorus_one (ξ : EuclideanSpace ℝ (Fin d)) :
    evalTorus (1 : WeightedConvAlgebra w B) ξ = 1 := by
  rw [WeightedConvAlgebra.one_def, evalTorus_single]; simp
theorem evalTorus_mul (hw : ∀ k, 1 ≤ w k) (a b : WeightedConvAlgebra w B)
    (ξ : EuclideanSpace ℝ (Fin d)) : evalTorus (a * b) ξ = evalTorus a ξ * evalTorus b ξ := by
  rw [evalTorus_def, evalTorus_def, evalTorus_def]
  refine Eq.trans (tsum_congr fun k ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub
    (summable_norm_evalTorus_term hw a ξ) (summable_norm_evalTorus_term hw b ξ)).tsum_eq
  rw [WeightedConvAlgebra.ofConv_mul_eq_tsum_sub]
  let e : (Fin d → ℤ) ≃ {p : (Fin d → ℤ) × (Fin d → ℤ) // p.1 + p.2 = k} :=
    ⟨fun m ↦ ⟨(m, k - m), add_sub_cancel m k⟩, fun p ↦ p.val.1, fun _ ↦ rfl,
      fun p ↦ Subtype.ext <| Prod.ext rfl (eq_sub_of_add_eq' p.property).symm⟩
  have hfib : Summable fun m : Fin d → ℤ ↦ a.ofConv m * b.ofConv (k - m) :=
    e.summable_iff.2 (WeightedConvAlgebra.summable_ofConv_mul_fiber a b k)
  refine (hfib.hasSum.const_smul
    (Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)))).tsum_eq.symm.trans
    (tsum_congr fun m ↦ ?_)
  rw [show Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec m, ξ⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec (k - m), ξ⟫_ℝ : ℂ)) by
    rw [← DiscreteConvolution.exp_I_inner_intVec_add, add_sub_cancel],
    mul_smul, smul_mul_smul_comm, mul_smul]
/-- Torus Fourier evaluation `evalTorus · ξ` as a unital `ℂ`-algebra homomorphism. -/
def evalTorusHom (hw : ∀ k, 1 ≤ w k) (ξ : EuclideanSpace ℝ (Fin d)) :
    WeightedConvAlgebra w B →ₐ[ℂ] B where
  toFun a := evalTorus a ξ
  map_one' := evalTorus_one ξ
  map_mul' a b := evalTorus_mul hw a b ξ
  map_zero' := evalTorus_zero ξ
  map_add' a b := evalTorus_add hw a b ξ
  commutes' c := by
    rw [WeightedConvAlgebra.algebraMap_eq_single, evalTorus_single,
      DiscreteConvolution.intVec_zero, inner_zero_left, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul]
@[simp, grind =] theorem evalTorusHom_apply (hw : ∀ k, 1 ≤ w k) (ξ : EuclideanSpace ℝ (Fin d))
    (a : WeightedConvAlgebra w B) : evalTorusHom hw ξ a = evalTorus a ξ := by rw [evalTorusHom]; rfl
end RingEvaluation

section StarEvaluation
variable [Fact (WeightSpace.IsSubmultWeight w)] [Fact (WeightSpace.IsSymmWeight w)]
private theorem one_le_of_symm (k : Fin d → ℤ) : 1 ≤ w k :=
  WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight
    (Fact.out : ∀ k, 0 < w k) Fact.out Fact.out k
omit [Fact (WeightSpace.IsSubmultWeight w)] in
@[simp] theorem evalTorus_star (a : WeightedConvAlgebra w ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    evalTorus (star a) ξ = star (evalTorus a ξ) := by
  change (∑' k : Fin d → ℤ, Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) *
      star (a.ofConv (-k))) =
    starRingEnd ℂ (∑' k : Fin d → ℤ,
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) * a.ofConv k)
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg (Fin d → ℤ)).tsum_eq _).symm.trans (tsum_congr fun k ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, RCLike.star_def]; congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    DiscreteConvolution.intVec_neg, inner_neg_left, Complex.ofReal_neg]; congr 1; ring
/-- Torus Fourier evaluation on scalar `WeightedConvAlgebra w ℂ` as a unital `⋆`-algebra hom. -/
def evalTorusStarAlgHom (ξ : EuclideanSpace ℝ (Fin d)) : WeightedConvAlgebra w ℂ →⋆ₐ[ℂ] ℂ :=
  { evalTorusHom (w := w) one_le_of_symm ξ with map_star' a := evalTorus_star a ξ }
@[simp, grind =] theorem evalTorusStarAlgHom_apply (ξ : EuclideanSpace ℝ (Fin d))
    (a : WeightedConvAlgebra w ℂ) : evalTorusStarAlgHom ξ a = evalTorus a ξ := by
  change (evalTorusHom (w := w) one_le_of_symm ξ) a = evalTorus a ξ; rw [evalTorusHom_apply]
end StarEvaluation
end TorusEvaluation

section BeurlingGelfandCharacters
variable {d : ℕ} {w : (Fin d → ℤ) → ℝ}
  [Fact (∀ k, 0 < w k)] [Fact (WeightSpace.IsSubmultWeight w)]

private theorem single_zpow_pow (z : Fin d → ℤ) (n : ℕ) :
    (WeightedConvAlgebra.single z (1 : ℂ) : WeightedConvAlgebra w ℂ) ^ n =
      WeightedConvAlgebra.single (n • z) (1 : ℂ) := by
  induction n with
  | zero => simp [WeightedConvAlgebra.one_def]
  | succ k ih => rw [pow_succ, ih, WeightedConvAlgebra.single_mul_single, one_mul, succ_nsmul]

/-- Under GRS, every unital `ℂ`-algebra homomorphism `φ : WeightedConvAlgebra w ℂ →ₐ[ℂ] ℂ`
maps each lattice basis generator `single (Pi.single j 1) 1` to the unit circle. -/
theorem norm_algHom_single_basis (hw_grs : WeightSpace.HasGRSCondition w)
    (φ : WeightedConvAlgebra w ℂ →ₐ[ℂ] ℂ) (j : Fin d) :
    ‖φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1)‖ = 1 := by
  have hnorm_le (z : Fin d → ℤ) : ‖φ (WeightedConvAlgebra.single z (1 : ℂ))‖ ≤ 1 := by
    let x : WeightedConvAlgebra w ℂ := WeightedConvAlgebra.single z 1
    have hpow_le (n : ℕ) : ‖φ x‖ ^ n ≤ w (n • z) := by
      have hspec := spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ (x ^ n))
      rwa [map_pow, norm_pow, single_zpow_pow, WeightedConvAlgebra.norm_single, norm_one,
        mul_one] at hspec
    refine ge_of_tendsto (hw_grs z) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) n) (hpow_le n)
      (inv_nonneg.mpr hn_pos.le)
    rwa [← Real.rpow_natCast ‖φ x‖ n, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hn_pos.ne',
      Real.rpow_one] at h1
  have h1 := hnorm_le (Pi.single j 1)
  have h2 : ‖φ (WeightedConvAlgebra.single (Pi.single j (-1 : ℤ)) 1)‖ ≤ 1 := by
    simpa only [Pi.single_neg] using hnorm_le (-Pi.single j 1)
  have hprod : ‖φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1)‖ *
      ‖φ (WeightedConvAlgebra.single (Pi.single j (-1 : ℤ)) 1)‖ = 1 := by
    rw [← norm_mul, ← map_mul, WeightedConvAlgebra.single_mul_single, ← Pi.single_add,
      add_neg_cancel, Pi.single_zero, mul_one, ← WeightedConvAlgebra.one_def, map_one, norm_one]
  nlinarith [norm_nonneg (φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1)),
    norm_nonneg (φ (WeightedConvAlgebra.single (Pi.single j (-1 : ℤ)) 1))]

/-- **Beurling–Gelfand Character Classification**: under the GRS condition, every unital
`ℂ`-algebra homomorphism `φ : WeightedConvAlgebra w ℂ →ₐ[ℂ] ℂ` equals `evalTorus · ξ` for some
`ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_evalTorus_eq_algHom (hw_grs : WeightSpace.HasGRSCondition w)
    (φ : WeightedConvAlgebra w ℂ →ₐ[ℂ] ℂ) :
    ∃ ξ : EuclideanSpace ℝ (Fin d), ∀ a : WeightedConvAlgebra w ℂ, φ a = evalTorus a ξ := by
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
    (fun j : Fin d ↦ Complex.arg (φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1)))
  have hbasis (j : Fin d) : φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1) =
      Complex.exp (Complex.I * (ξ j : ℂ)) := by
    have h :=
      Complex.norm_mul_exp_arg_mul_I (φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1))
    rw [norm_algHom_single_basis hw_grs φ j, Complex.ofReal_one, one_mul] at h; rw [← h, mul_comm]
  have hzpow (j : Fin d) (m : ℤ) : φ (WeightedConvAlgebra.single (Pi.single j m) 1) =
      φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1) ^ m := by
    have hne : φ (WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1) ≠ 0 := fun h0 ↦ by
      have := norm_algHom_single_basis hw_grs φ j; simp [h0] at this
    induction m using Int.induction_on with
    | zero => rw [zpow_zero, Pi.single_zero, ← WeightedConvAlgebra.one_def, map_one]
    | succ k ih =>
      rw [show (WeightedConvAlgebra.single (Pi.single j ((k : ℤ) + 1)) (1 : ℂ) :
          WeightedConvAlgebra w ℂ) = WeightedConvAlgebra.single (Pi.single j (k : ℤ)) 1 *
            WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1 by
        rw [WeightedConvAlgebra.single_mul_single, ← Pi.single_add, mul_one],
        map_mul, ih, zpow_add_one₀ hne]
    | pred k ih =>
      have h := congrArg φ (show (WeightedConvAlgebra.single (Pi.single j (-(k : ℤ))) (1 : ℂ) :
          WeightedConvAlgebra w ℂ) = WeightedConvAlgebra.single (Pi.single j (-(k : ℤ) - 1)) 1 *
            WeightedConvAlgebra.single (Pi.single j (1 : ℤ)) 1 by
        rw [WeightedConvAlgebra.single_mul_single, ← Pi.single_add, sub_add_cancel, mul_one])
      rw [map_mul, ih] at h; rw [zpow_sub_one₀ hne, h, mul_inv_cancel_right₀ hne]
  have hsingle_prod (k : Fin d → ℤ) :
      (WeightedConvAlgebra.single k (1 : ℂ) : WeightedConvAlgebra w ℂ) =
        ∏ j : Fin d, WeightedConvAlgebra.single (Pi.single j (k j)) (1 : ℂ) := by
    have hprod (s : Finset (Fin d)) :
        ∏ j ∈ s, (WeightedConvAlgebra.single (Pi.single j (k j)) (1 : ℂ) : WeightedConvAlgebra w ℂ)
          = WeightedConvAlgebra.single (∑ j ∈ s, Pi.single j (k j)) (1 : ℂ) := by
      induction s using Finset.cons_induction with
      | empty => simp [WeightedConvAlgebra.one_def]
      | cons _ _ _ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, WeightedConvAlgebra.single_mul_single, mul_one]
    rw [hprod Finset.univ]; congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsingle (k : Fin d → ℤ) (c : ℂ) : φ (WeightedConvAlgebra.single k c) =
      c * Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) := by
    rw [show (WeightedConvAlgebra.single k c : WeightedConvAlgebra w ℂ) =
        c • WeightedConvAlgebra.single k 1 by
          rw [← WeightedConvAlgebra.single_smul, smul_eq_mul, mul_one],
      AlgHom.map_smul_of_tower, smul_eq_mul, hsingle_prod k, map_prod,
      DiscreteConvolution.exp_I_inner_intVec_eq_prod]
    exact congrArg (c * ·) <| Finset.prod_congr rfl fun j _ ↦ by rw [hzpow j (k j), hbasis j]
  refine ⟨ξ, fun a ↦ ?_⟩
  let φCLM : WeightedConvAlgebra w ℂ →L[ℂ] ℂ :=
    φ.toLinearMap.mkContinuous 1 fun b ↦
      (NonUnitalAlgHom.norm_apply_le_self φ b).trans_eq (one_mul _).symm
  have hsum := (WeightedConvAlgebra.hasSum_single a).mapL φCLM
  rw [show (fun k : Fin d → ℤ ↦ φCLM (WeightedConvAlgebra.single k (a.ofConv k))) =
      fun k : Fin d → ℤ ↦
        Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k from
    funext fun k ↦ (hsingle k (a.ofConv k)).trans (by simp [smul_eq_mul, mul_comm])] at hsum
  exact hsum.tsum_eq.symm

/-- Lattice-weight specialization of `exists_evalTorus_eq_algHom`. -/
theorem exists_evalTorus_comp_intVec_eq_algHom {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))]
    (hgrs : WeightSpace.HasGRSCondition ν)
    (φ : WeightedConvAlgebra (ν ∘ DiscreteConvolution.intVec) ℂ →ₐ[ℂ] ℂ) :
    ∃ ξ : EuclideanSpace ℝ (Fin d),
      ∀ a : WeightedConvAlgebra (ν ∘ DiscreteConvolution.intVec) ℂ, φ a = evalTorus a ξ :=
  exists_evalTorus_eq_algHom (hasGRSCondition_comp_intVec hgrs) φ

/-- **Scalar Weighted Multidimensional Wiener Theorem**: under the GRS condition, an element
`a : WeightedConvAlgebra w ℂ` is a unit iff `evalTorus a ξ ≠ 0` for all
`ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem isUnit_weightedScalar_iff (hw_grs : WeightSpace.HasGRSCondition w)
    {a : WeightedConvAlgebra w ℂ} :
    IsUnit a ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), evalTorus a ξ ≠ 0 := by
  have hw1 : ∀ k, 1 ≤ w k := one_le_of_hasGRSCondition (Fact.out : ∀ k, 0 < w k) Fact.out hw_grs
  refine ⟨fun ha ξ ↦ (ha.map (evalTorusHom hw1 ξ)).ne_zero, fun hne ↦ ?_⟩
  by_contra ha
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
  obtain ⟨ξ, hξ⟩ := exists_evalTorus_eq_algHom hw_grs (WeakDual.CharacterSpace.equivAlgHom χ)
  exact hne ξ (by rw [← hξ a]; exact hχ)
end BeurlingGelfandCharacters

/-! ### 4. Weighted Noncommutative Bochner–Phillips / Baskakov Theorem -/

section BochnerPhillipsBaskakov
section ScalarEmbed
variable {G : Type*} [AddGroup G] {ν : G → ℝ} {B : Type*}
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [Fact (∀ g, 0 < ν g)] [Fact (WeightSpace.IsSubmultWeight ν)]

/-- Central unital `ℂ`-algebra embedding `WeightedConvAlgebra ν ℂ →ₐ[ℂ] WeightedConvAlgebra ν B`. -/
def scalarEmbed : WeightedConvAlgebra ν ℂ →ₐ[ℂ] WeightedConvAlgebra ν B where
  toFun f := WeightedConvAlgebra.toConv <| SequenceSpace.WeightedLp.ofSummableOne
    (fun g ↦ algebraMap ℂ B (f.ofConv g))
    (Summable.of_nonneg_of_le
      (fun g ↦ mul_nonneg (((Fact.out : ∀ x, 0 < ν x) g).le) (norm_nonneg _))
      (fun g ↦ by rw [norm_algebraMap]; nlinarith [((Fact.out : ∀ x, 0 < ν x) g).le])
      ((WeightedConvAlgebra.summable_norm_ofConv f).mul_right ‖(1 : B)‖))
  map_one' := by
    ext g; by_cases hg : g = 0
    · subst hg; simp
    · simp [WeightedConvAlgebra.ofConv_one_of_ne hg]
  map_mul' f₁ f₂ := by
    ext g; simp only [SequenceSpace.WeightedLp.ofSummableOne_apply,
      WeightedConvAlgebra.ofConv_mul_apply]
    simpa only [Function.comp_apply, map_mul] using
      ((WeightedConvAlgebra.summable_ofConv_mul_fiber f₁ f₂ g).hasSum.map
        (algebraMap ℂ B) (continuous_algebraMap ℂ B)).tsum_eq.symm
  map_zero' := by ext g; simp
  map_add' f₁ f₂ := by ext g; simp
  commutes' c := by
    ext g; rw [WeightedConvAlgebra.algebraMap_eq_single, WeightedConvAlgebra.algebraMap_eq_single]
    by_cases hg : g = 0
    · subst hg; simp
    · simp [WeightedConvAlgebra.ofConv_single_of_ne _ hg]
@[simp, grind =] theorem ofConv_scalarEmbed_apply (f : WeightedConvAlgebra ν ℂ) (g : G) :
    (scalarEmbed f : WeightedConvAlgebra ν B).ofConv g = algebraMap ℂ B (f.ofConv g) := by
  change (WeightedConvAlgebra.toConv _).ofConv g = _; simp
@[simp] theorem scalarEmbed_single (g : G) (c : ℂ) :
    (scalarEmbed (WeightedConvAlgebra.single g c) : WeightedConvAlgebra ν B) =
      WeightedConvAlgebra.single g (algebraMap ℂ B c) := by
  ext h; rw [ofConv_scalarEmbed_apply]
  by_cases hhg : h = g
  · subst hhg; simp
  · simp [WeightedConvAlgebra.ofConv_single_of_ne _ hhg]
/-- When `G` is abelian, `scalarEmbed f` lies in the center of `WeightedConvAlgebra ν B`. -/
theorem scalarEmbed_commute {G' : Type*} [AddCommGroup G'] {ν' : G' → ℝ}
    [Fact (∀ g, 0 < ν' g)] [Fact (WeightSpace.IsSubmultWeight ν')]
    (f : WeightedConvAlgebra ν' ℂ) (r : WeightedConvAlgebra ν' B) :
    scalarEmbed f * r = r * scalarEmbed f := by
  ext g; simp only [WeightedConvAlgebra.ofConv_mul_eq_tsum_sub, ofConv_scalarEmbed_apply]
  let e : G' ≃ G' := ⟨fun h ↦ g - h, fun h ↦ g - h, fun _ ↦ by simp, fun _ ↦ by simp⟩
  exact (e.tsum_eq _).symm.trans (tsum_congr fun h ↦ by
    change algebraMap ℂ B (f.ofConv (g - h)) * r.ofConv (g - (g - h)) =
      r.ofConv h * algebraMap ℂ B (f.ofConv (g - h))
    rw [sub_sub_cancel]; exact Algebra.commutes (f.ofConv (g - h)) (r.ofConv h))
end ScalarEmbed

section MainTheorem
variable {d : ℕ} {B : Type*} [NormedRing B] [CompleteSpace B] [NormedAlgebra ℂ B]
  {w : (Fin d → ℤ) → ℝ} [Fact (∀ k, 0 < w k)] [Fact (WeightSpace.IsSubmultWeight w)]

private noncomputable def leftMulQuotCLM {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (M : Ideal R) [IsClosed (M : Set R)] (z : R) : (R ⧸ M) →L[ℂ] (R ⧸ M) :=
  let L₀ : R →ₗ[ℂ] (R ⧸ M) := ⟨⟨fun x ↦ Submodule.Quotient.mk (z * x),
    fun _ _ ↦ by simp only [mul_add, Submodule.Quotient.mk_add]⟩,
    fun _ _ ↦ by simp only [RingHom.id_apply, mul_smul_comm, Submodule.Quotient.mk_smul]⟩
  ((M.restrictScalars ℂ).liftQ L₀ fun x hx ↦ by
    rw [LinearMap.mem_ker]; change (Submodule.Quotient.mk (z * x) : R ⧸ M) = 0
    rw [Submodule.Quotient.mk_eq_zero]; exact M.mul_mem_left z hx).mkContinuous ‖z‖ fun v ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt v (ε := ε / (‖z‖ + 1)) (by positivity)
      change ‖(Submodule.Quotient.mk (z * y) : R ⧸ M)‖ ≤ _
      calc ‖(Submodule.Quotient.mk (z * y) : R ⧸ M)‖
          ≤ ‖z‖ * (‖(Submodule.Quotient.mk y : R ⧸ M)‖ + ε / (‖z‖ + 1)) :=
            (Submodule.Quotient.norm_mk_le M (z * y)).trans <| (norm_mul_le z y).trans
              (mul_le_mul_of_nonneg_left hy.le (norm_nonneg z))
        _ = ‖z‖ * ‖(Submodule.Quotient.mk y : R ⧸ M)‖ + ‖z‖ / (‖z‖ + 1) * ε := by ring
        _ ≤ ‖z‖ * ‖(Submodule.Quotient.mk y : R ⧸ M)‖ + 1 * ε := by
            gcongr; exact (div_le_one (by positivity)).2 (by linarith)
        _ = ‖z‖ * ‖(Submodule.Quotient.mk y : R ⧸ M)‖ + ε := by rw [one_mul]

private theorem exists_scalar_sub_mem_of_central {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] (M : Ideal R) [hM : M.IsMaximal] {z : R} (hz : ∀ r : R, z * r = r * z) :
    ∃ c : ℂ, z - algebraMap ℂ R c ∈ M := by
  have hM_closed : IsClosed (M : Set R) := Ideal.IsMaximal.isClosed
  have hsimple : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
  have hnt : Nontrivial (R ⧸ M) := IsSimpleModule.nontrivial R (R ⧸ M)
  let T : (R ⧸ M) →L[ℂ] (R ⧸ M) := leftMulQuotCLM M z
  obtain ⟨c, hc⟩ := spectrum.nonempty T
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective] at hc
  let T_R : (R ⧸ M) →ₗ[R] (R ⧸ M) :=
    { toFun := ⇑(algebraMap ℂ ((R ⧸ M) →L[ℂ] (R ⧸ M)) c - T)
      map_add' := map_add (algebraMap ℂ ((R ⧸ M) →L[ℂ] (R ⧸ M)) c - T)
      map_smul' r v := by
        induction v using Submodule.Quotient.induction_on with | _ x =>
        change c • (Submodule.Quotient.mk (r • x) : R ⧸ M) -
            (Submodule.Quotient.mk (z * (r • x)) : R ⧸ M) =
          r • (c • (Submodule.Quotient.mk x : R ⧸ M) - (Submodule.Quotient.mk (z * x) : R ⧸ M))
        simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, smul_eq_mul]
        congr 1; rw [mul_sub, mul_smul_comm, ← mul_assoc, hz r, mul_assoc] }
  have h0 := LinearMap.congr_fun ((LinearMap.bijective_or_eq_zero T_R).resolve_left hc)
    (Submodule.Quotient.mk (1 : R))
  change c • (Submodule.Quotient.mk (1 : R) : R ⧸ M) - Submodule.Quotient.mk (z * 1) = 0 at h0
  rw [mul_one, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    ← Algebra.algebraMap_eq_smul_one, Submodule.Quotient.mk_eq_zero, ← neg_mem_iff, neg_sub] at h0
  exact ⟨c, h0⟩

/-- Under the GRS condition, if `evalTorus a ξ` is a unit in `B` for every
`ξ : EuclideanSpace ℝ (Fin d)`, then `a` admits a left inverse in `WeightedConvAlgebra w B`. -/
theorem exists_left_inv_of_forall_isUnit_evalTorus (hw_grs : WeightSpace.HasGRSCondition w)
    {a : WeightedConvAlgebra w B}
    (hunit : ∀ ξ : EuclideanSpace ℝ (Fin d), IsUnit (evalTorus a ξ)) :
    ∃ u : WeightedConvAlgebra w B, u * a = 1 := by
  by_contra hno; let R := WeightedConvAlgebra w B
  obtain ⟨M, hM, haM_le⟩ := Ideal.exists_le_maximal (Ideal.span ({a} : Set R)) fun htop ↦
    hno (Ideal.mem_span_singleton'.mp (by rw [htop]; exact Submodule.mem_top))
  have haM : a ∈ M := haM_le (Ideal.mem_span_singleton_self a)
  have hM_closed : IsClosed (M : Set R) := Ideal.IsMaximal.isClosed
  have hscalar_mem (f : WeightedConvAlgebra w ℂ) : ∃ c : ℂ, scalarEmbed f - algebraMap ℂ R c ∈ M :=
    exists_scalar_sub_mem_of_central M (scalarEmbed_commute f)
  have hscalar_uniq {f : WeightedConvAlgebra w ℂ} {c₁ c₂ : ℂ}
      (h₁ : scalarEmbed f - algebraMap ℂ R c₁ ∈ M)
      (h₂ : scalarEmbed f - algebraMap ℂ R c₂ ∈ M) : c₁ = c₂ := by
    by_contra hne
    have hm := M.mul_mem_left (algebraMap ℂ R (c₂ - c₁)⁻¹)
      (by simpa only [map_sub, sub_sub_sub_cancel_left] using M.sub_mem h₁ h₂ :
        algebraMap ℂ R (c₂ - c₁) ∈ M)
    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), map_one] at hm
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 hm)
  let χFun : WeightedConvAlgebra w ℂ → ℂ := fun f ↦ Classical.choose (hscalar_mem f)
  have hχ_spec (f) : scalarEmbed f - algebraMap ℂ R (χFun f) ∈ M :=
    Classical.choose_spec (hscalar_mem f)
  let χ : WeightedConvAlgebra w ℂ →ₐ[ℂ] ℂ :=
    { toFun := χFun
      map_one' := hscalar_uniq (hχ_spec 1) (by simp [M.zero_mem])
      map_mul' f g := hscalar_uniq (hχ_spec (f * g)) <| by
        rw [show (scalarEmbed (f * g) : R) - algebraMap ℂ R (χFun f * χFun g) =
            scalarEmbed f * (scalarEmbed g - algebraMap ℂ R (χFun g)) +
              algebraMap ℂ R (χFun g) * (scalarEmbed f - algebraMap ℂ R (χFun f)) by
          rw [map_mul, map_mul, mul_sub, mul_sub, Algebra.commutes (χFun g) (scalarEmbed f),
            ← map_mul (algebraMap ℂ R) (χFun g), mul_comm (χFun g), map_mul]; abel]
        exact M.add_mem (M.mul_mem_left _ (hχ_spec g)) (M.mul_mem_left _ (hχ_spec f))
      map_zero' := hscalar_uniq (hχ_spec 0) (by simp [M.zero_mem])
      map_add' f g := hscalar_uniq (hχ_spec (f + g)) <| by
        rw [show (scalarEmbed (f + g) : R) - algebraMap ℂ R (χFun f + χFun g) =
            (scalarEmbed f - algebraMap ℂ R (χFun f)) +
              (scalarEmbed g - algebraMap ℂ R (χFun g)) by rw [map_add, map_add]; abel]
        exact M.add_mem (hχ_spec f) (hχ_spec g)
      commutes' c := hscalar_uniq (hχ_spec _) (by
        rw [AlgHomClass.commutes, Algebra.algebraMap_self_apply, sub_self]; exact M.zero_mem) }
  obtain ⟨ξ, hξ⟩ := exists_evalTorus_eq_algHom hw_grs χ
  have hterm_mem (k : Fin d → ℤ) : WeightedConvAlgebra.single k (a.ofConv k) -
      WeightedConvAlgebra.single (0 : Fin d → ℤ)
        (Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k) ∈ M := by
    let ck : ℂ := Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ))
    have hdiff_mem : WeightedConvAlgebra.single k (1 : B) - algebraMap ℂ R ck ∈ M := by
      have h : scalarEmbed (WeightedConvAlgebra.single k 1) -
          algebraMap ℂ R (χ (WeightedConvAlgebra.single k 1)) ∈ M :=
        hχ_spec (WeightedConvAlgebra.single k 1)
      simpa only [scalarEmbed_single, map_one, hξ, evalTorus_single, smul_eq_mul, mul_one] using h
    rw [show WeightedConvAlgebra.single k (a.ofConv k) -
        WeightedConvAlgebra.single (0 : Fin d → ℤ) (ck • a.ofConv k) =
      WeightedConvAlgebra.single 0 (a.ofConv k) *
        (WeightedConvAlgebra.single k (1 : B) - algebraMap ℂ R ck) by
      rw [mul_sub, WeightedConvAlgebra.single_mul_single, zero_add, mul_one,
        ← Algebra.commutes ck (WeightedConvAlgebra.single 0 (a.ofConv k)),
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, WeightedConvAlgebra.single_smul]]
    exact M.mul_mem_left _ hdiff_mem
  have hw1 : ∀ k, 1 ≤ w k := one_le_of_hasGRSCondition (Fact.out : ∀ k, 0 < w k) Fact.out hw_grs
  let singleZeroCLM : B →L[ℂ] R := LinearMap.mkContinuous
    ⟨⟨WeightedConvAlgebra.single (0 : Fin d → ℤ), WeightedConvAlgebra.single_add 0⟩,
      WeightedConvAlgebra.single_smul 0⟩ (w 0) fun b ↦
      (WeightedConvAlgebra.norm_single (0 : Fin d → ℤ) b).le
  have hsum_ev : HasSum (fun k : Fin d → ℤ ↦ (WeightedConvAlgebra.single (0 : Fin d → ℤ)
        (Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • a.ofConv k) : R))
      (WeightedConvAlgebra.single 0 (evalTorus a ξ)) := by
    have hs := (summable_evalTorus_term hw1 a ξ).hasSum.mapL singleZeroCLM
    rw [← evalTorus_def] at hs; exact hs
  have hsingle0_mem : WeightedConvAlgebra.single (0 : Fin d → ℤ) (evalTorus a ξ) ∈ M := by
    have := M.sub_mem haM (hM_closed.mem_of_tendsto ((WeightedConvAlgebra.hasSum_single a).sub
      hsum_ev) (Eventually.of_forall fun s ↦ M.sum_mem fun k _ ↦ hterm_mem k))
    rwa [sub_sub_cancel] at this
  obtain ⟨u, hu⟩ := hunit ξ
  exact hM.ne_top ((Ideal.eq_top_iff_one M).2 <| by
    rw [show (1 : R) = WeightedConvAlgebra.single (0 : Fin d → ℤ) (↑u⁻¹ : B) *
        WeightedConvAlgebra.single 0 (evalTorus a ξ) by
      rw [WeightedConvAlgebra.single_mul_single, zero_add, ← hu, Units.inv_mul,
        WeightedConvAlgebra.one_def]]
    exact M.mul_mem_left _ hsingle0_mem)

private noncomputable local instance instBWCompleteSpaceMulOpposite : CompleteSpace Bᵐᵒᵖ :=
  (MulOpposite.opLinearIsometryEquiv ℂ B).toIsometryEquiv.completeSpace_iff.1 inferInstance

/-- **Weighted Noncommutative Bochner–Phillips / Baskakov Theorem**: under the GRS condition on
`w : (Fin d → ℤ) → ℝ`, an element `a : WeightedConvAlgebra w B` is invertible in
`WeightedConvAlgebra w B` if and only if `evalTorus a ξ` is invertible in `B` for every
`ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem isUnit_weightedConvAlgebra_iff (hw_grs : WeightSpace.HasGRSCondition w)
    {a : WeightedConvAlgebra w B} :
    IsUnit a ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), IsUnit (evalTorus a ξ) := by
  have hw1 : ∀ k, 1 ≤ w k := one_le_of_hasGRSCondition (Fact.out : ∀ k, 0 < w k) Fact.out hw_grs
  refine ⟨fun ha ξ ↦ ha.map (evalTorusHom hw1 ξ), fun hunit ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_left_inv_of_forall_isUnit_evalTorus hw_grs hunit
  let wRev : (Fin d → ℤ) → ℝ := fun k ↦ w (-k)
  have : Fact (∀ k : Fin d → ℤ, 0 < wRev k) := ⟨fun k ↦ (Fact.out : ∀ x, 0 < w x) (-k)⟩
  have : Fact (WeightSpace.IsSubmultWeight wRev) := ⟨fun k l ↦ by
    simp only [wRev, neg_add]; exact (Fact.out : WeightSpace.IsSubmultWeight w) (-k) (-l)⟩
  have hgrs_rev : WeightSpace.HasGRSCondition wRev := fun k ↦ by
    simpa only [wRev, smul_neg] using hw_grs (-k)
  let aOp : WeightedConvAlgebra wRev Bᵐᵒᵖ := WeightedConvAlgebra.toConv
    (SequenceSpace.WeightedLp.ofSummableOne (fun k ↦ MulOpposite.op (a.ofConv (-k))) (by
      exact ((Equiv.neg (Fin d → ℤ)).summable_iff.2
        (WeightedConvAlgebra.summable_norm_ofConv a)).congr fun k ↦ by
        simp only [Function.comp_apply, Equiv.neg_apply, MulOpposite.norm_op]; rfl))
  have hunit_flip : ∀ ξ : EuclideanSpace ℝ (Fin d), IsUnit (evalTorus aOp ξ) := fun ξ ↦ by
    have hev : evalTorus aOp ξ = MulOpposite.op (evalTorus a (-ξ)) := by
      rw [evalTorus_def, evalTorus_def]
      let opCLM : B →L[ℂ] Bᵐᵒᵖ :=
        (MulOpposite.opLinearIsometryEquiv ℂ B).toContinuousLinearEquiv.toContinuousLinearMap
      have hsum := ((summable_evalTorus_term hw1 a (-ξ)).hasSum.mapL opCLM).tsum_eq
      refine ((Equiv.neg (Fin d → ℤ)).tsum_eq _).symm.trans <| (tsum_congr fun k ↦ ?_).trans hsum
      rw [Equiv.neg_apply, show ∀ x : B, opCLM x = MulOpposite.op x from fun _ ↦ rfl,
        MulOpposite.op_smul]
      simp only [aOp, SequenceSpace.WeightedLp.ofSummableOne_apply, neg_neg,
        DiscreteConvolution.intVec_neg, inner_neg_left, inner_neg_right]
    rw [hev]; exact (hunit (-ξ)).op
  obtain ⟨u_op, hu_op⟩ := exists_left_inv_of_forall_isUnit_evalTorus hgrs_rev hunit_flip
  let v : WeightedConvAlgebra w B := WeightedConvAlgebra.toConv
    (SequenceSpace.WeightedLp.ofSummableOne (fun k ↦ MulOpposite.unop (u_op.ofConv (-k))) (by
      exact ((Equiv.neg (Fin d → ℤ)).summable_iff.2
        (WeightedConvAlgebra.summable_norm_ofConv u_op)).congr fun k ↦ by
        simp only [Function.comp_apply, Equiv.neg_apply, wRev, neg_neg, MulOpposite.norm_unop]))
  have hv : a * v = 1 := by
    ext g; have hmul := congrArg (fun x : WeightedConvAlgebra wRev Bᵐᵒᵖ ↦ x.ofConv (-g)) hu_op
    have h_op_eq : (u_op * aOp).ofConv (-g) = MulOpposite.op ((a * v).ofConv g) := by
      rw [WeightedConvAlgebra.ofConv_mul_apply, WeightedConvAlgebra.ofConv_mul_apply]
      let e : {p : (Fin d → ℤ) × (Fin d → ℤ) // p.1 + p.2 = -g} ≃
          {q : (Fin d → ℤ) × (Fin d → ℤ) // q.1 + q.2 = g} :=
        ⟨fun p ↦ ⟨(-p.val.2, -p.val.1), by rw [← neg_add, add_comm p.val.2 p.val.1, p.property,
            neg_neg]⟩,
          fun q ↦ ⟨(-q.val.2, -q.val.1), by rw [← neg_add, add_comm q.val.2 q.val.1, q.property]⟩,
          fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩
      exact (tsum_congr fun p ↦ by simp [e, aOp, v, MulOpposite.op_mul]).trans
        ((e.tsum_eq _).trans ((WeightedConvAlgebra.summable_ofConv_mul_fiber a v g).hasSum.map
          MulOpposite.opAddEquiv MulOpposite.continuous_op).tsum_eq)
    rw [h_op_eq] at hmul; have h0 := congrArg MulOpposite.unop hmul
    by_cases hg : g = 0
    · subst hg; simpa only [neg_zero, WeightedConvAlgebra.ofConv_one_zero, MulOpposite.unop_op,
        MulOpposite.unop_one] using h0
    · simpa only [WeightedConvAlgebra.ofConv_one_of_ne (neg_ne_zero.mpr hg),
        WeightedConvAlgebra.ofConv_one_of_ne hg, MulOpposite.unop_op,
        MulOpposite.unop_zero] using h0
  have huv : u = v := by rw [← mul_one u, ← hv, ← mul_assoc, hu, one_mul]
  exact ⟨⟨a, u, huv ▸ hv, hu⟩, rfl⟩
/-- Lattice-weight specialization of `isUnit_weightedConvAlgebra_iff`. -/
theorem isUnit_weightedConvAlgebra_comp_intVec_iff {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))]
    (hgrs : WeightSpace.HasGRSCondition ν)
    {a : WeightedConvAlgebra (ν ∘ DiscreteConvolution.intVec) B} :
    IsUnit a ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), IsUnit (evalTorus a ξ) :=
  isUnit_weightedConvAlgebra_iff (hasGRSCondition_comp_intVec hgrs)

/-- Specialization of `isUnit_weightedConvAlgebra_iff` for Gröchenig–Leinert admissible weights. -/
theorem isUnit_weightedConvAlgebra_of_isAdmissibleWeight_iff {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))]
    (hν : WeightSpace.IsAdmissibleWeight ν)
    {a : WeightedConvAlgebra (ν ∘ DiscreteConvolution.intVec) B} :
    IsUnit a ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), IsUnit (evalTorus a ξ) :=
  isUnit_weightedConvAlgebra_comp_intVec_iff hν.hasGRSCondition
end MainTheorem
end BochnerPhillipsBaskakov

/-! ### 5. Non-Vacuity and Non-GRS Sharpness Witnesses -/

section Witnesses
section MatrixWitness
open scoped Matrix.Norms.L2Operator

local instance instFactPolyOneIntVecPos :
    Fact (∀ k : Fin 1 → ℤ, 0 < (WeightSpace.polyWeight 1 ∘ DiscreteConvolution.intVec) k) :=
  ⟨isPosWeight_comp_intVec (WeightSpace.isPosWeight_polyWeight 1)⟩
local instance instFactPolyOneIntVecSubmult :
    Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight 1 ∘ DiscreteConvolution.intVec (d := 1))) :=
  ⟨isSubmultWeight_comp_intVec (WeightSpace.isSubmultWeight_polyWeight zero_le_one)⟩

/-- **Positive noncommutative witness**: on `Fin 1 → ℤ` with polynomial weight `polyWeight 1`
and `B = Matrix (Fin 2) (Fin 2) ℂ`, `single 0 !![2, 1; 0, 3] + single e₀ !![1, 1; 0, 1]` is a unit
in `WeightedConvAlgebra w B` and fails to commute with `single 0 !![0, 1; 1, 0]`. -/
theorem isUnit_matrix_polyWeight_witness :
    let w : (Fin 1 → ℤ) → ℝ := WeightSpace.polyWeight 1 ∘ DiscreteConvolution.intVec
    let e₀ : Fin 1 → ℤ := Pi.single 0 (1 : ℤ)
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, 3]
    let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let a : WeightedConvAlgebra w (Matrix (Fin 2) (Fin 2) ℂ) :=
      WeightedConvAlgebra.single (ν := w) (0 : Fin 1 → ℤ) M₀ +
        WeightedConvAlgebra.single (ν := w) e₀ M₁
    let s : WeightedConvAlgebra w (Matrix (Fin 2) (Fin 2) ℂ) :=
      WeightedConvAlgebra.single (ν := w) (0 : Fin 1 → ℤ) S
    WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1) ∧
      IsUnit a ∧ a * s ≠ s * a := by
  intro w e₀ M₀ M₁ S a s
  have hadm := WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin 1)) zero_le_one
  refine ⟨hadm, ?_, fun hcomm ↦ ?_⟩
  · rw [isUnit_weightedConvAlgebra_of_isAdmissibleWeight_iff hadm]; intro ξ
    have hw1 : ∀ k : Fin 1 → ℤ, 1 ≤ w k := fun k ↦ hadm.one_le (DiscreteConvolution.intVec k)
    let z : ℂ := Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec e₀, ξ⟫_ℝ : ℂ))
    have hz_norm : ‖z‖ = 1 := DiscreteConvolution.norm_exp_I_inner_intVec e₀ ξ
    have heval : evalTorus a ξ = !![2 + z, 1 + z; 0, 3 + z] := by
      rw [show evalTorus a ξ =
          evalTorus (WeightedConvAlgebra.single (ν := w) (0 : Fin 1 → ℤ) M₀) ξ +
          evalTorus (WeightedConvAlgebra.single (ν := w) e₀ M₁) ξ from evalTorus_add hw1 _ _ ξ,
        evalTorus_single, evalTorus_single, DiscreteConvolution.intVec_zero, inner_zero_left,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, M₁, z, mul_comm]
    rw [heval, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, mul_zero, sub_zero, isUnit_iff_ne_zero]
    refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_) <;>
      · have hn := congrArg norm (eq_neg_of_add_eq_zero_left h)
        rw [norm_neg, hz_norm] at hn; norm_num at hn
  · have h0 := congrArg
      (fun x : WeightedConvAlgebra w (Matrix (Fin 2) (Fin 2) ℂ) ↦ x.ofConv 0 0 0) hcomm
    have hne : (0 : Fin 1 → ℤ) ≠ e₀ := fun h ↦ by have := congrFun h 0; simp [e₀] at this
    have hlhs : (a * s).ofConv 0 = M₀ * S := by
      dsimp only [a, s]; rw [add_mul, WeightedConvAlgebra.single_mul_single,
        WeightedConvAlgebra.single_mul_single, zero_add, add_zero,
        WeightedConvAlgebra.ofConv_add_apply, WeightedConvAlgebra.ofConv_single_self,
        WeightedConvAlgebra.ofConv_single_of_ne _ hne, add_zero]
    have hrhs : (s * a).ofConv 0 = S * M₀ := by
      dsimp only [a, s]; rw [mul_add, WeightedConvAlgebra.single_mul_single,
        WeightedConvAlgebra.single_mul_single, zero_add, zero_add,
        WeightedConvAlgebra.ofConv_add_apply, WeightedConvAlgebra.ofConv_single_self,
        WeightedConvAlgebra.ofConv_single_of_ne _ hne, add_zero]
    rw [hlhs, hrhs] at h0
    have hcomp : (M₀ * S) 0 0 = 1 ∧ (S * M₀) 0 0 = 0 := by
      simp [M₀, S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcomp.1, hcomp.2] at h0; exact one_ne_zero h0

/-- **Negative matrix witness**: `single 0 !![1, 0; 0, 2] - single e₀ !![1, 0; 0, 0]` is not a unit
in `WeightedConvAlgebra w (Matrix (Fin 2) (Fin 2) ℂ)` because its evaluation at `ξ = 0` is singular.
-/
theorem not_isUnit_matrix_polyWeight_witness :
    let w : (Fin 1 → ℤ) → ℝ := WeightSpace.polyWeight 1 ∘ DiscreteConvolution.intVec
    let e₀ : Fin 1 → ℤ := Pi.single 0 (1 : ℤ)
    let b : WeightedConvAlgebra w (Matrix (Fin 2) (Fin 2) ℂ) :=
      WeightedConvAlgebra.single (ν := w) (0 : Fin 1 → ℤ)
          (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) -
        WeightedConvAlgebra.single (ν := w) e₀ (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    ¬ IsUnit b := by
  intro w e₀ b hb
  have hadm := WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin 1)) zero_le_one
  have hunit := (isUnit_weightedConvAlgebra_of_isAdmissibleWeight_iff hadm).1 hb 0
  have hw1 : ∀ k : Fin 1 → ℤ, 1 ≤ w k := fun k ↦ hadm.one_le (DiscreteConvolution.intVec k)
  have heval0 : evalTorus b 0 = !![(0 : ℂ), 0; 0, 2] := by
    dsimp only [b]; rw [sub_eq_add_neg, ← neg_one_smul ℂ, evalTorus_add hw1, evalTorus_smul hw1,
      evalTorus_single, evalTorus_single, inner_zero_right, inner_zero_right, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heval0, Matrix.isUnit_iff_isUnit_det] at hunit; simp [Matrix.det_fin_two] at hunit
end MatrixWitness

section ExpSharpnessWitness
local instance instFactExpIntVecPos :
    Fact (∀ k : Fin 1 → ℤ, 0 < Real.exp ‖DiscreteConvolution.intVec k‖) := ⟨fun _ ↦ Real.exp_pos _⟩
local instance instFactExpIntVecSubmult :
    Fact (WeightSpace.IsSubmultWeight
      (fun k : Fin 1 → ℤ ↦ Real.exp ‖DiscreteConvolution.intVec k‖)) :=
  ⟨fun k l ↦ by
    dsimp only; rw [DiscreteConvolution.intVec_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (norm_add_le _ _)⟩

/-- **Sharpness counterexample for the GRS hypothesis**: for `w k = Real.exp ‖intVec k‖` on
`Fin 1 → ℤ`, `1 - single e₀ (1 / 2)` has nowhere-vanishing torus Fourier transform yet is not
invertible in `WeightedConvAlgebra w ℂ`. -/
theorem not_isUnit_expWeight_half_shift_witness :
    let w : (Fin 1 → ℤ) → ℝ := fun k ↦ Real.exp ‖DiscreteConvolution.intVec k‖
    let e₀ : Fin 1 → ℤ := Pi.single 0 (1 : ℤ)
    let a : WeightedConvAlgebra w ℂ :=
      (1 : WeightedConvAlgebra w ℂ) - WeightedConvAlgebra.single (ν := w) e₀ (1 / 2 : ℂ)
    ¬ WeightSpace.HasGRSCondition w ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 1), evalTorus a ξ ≠ 0) ∧ ¬ IsUnit a := by
  intro w e₀ a
  have hw1 : ∀ k : Fin 1 → ℤ, 1 ≤ w k := fun k ↦ Real.one_le_exp (norm_nonneg _)
  have he₀_norm : ‖DiscreteConvolution.intVec e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  refine ⟨fun hgrs ↦ ?_, fun ξ h0 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hev : (fun n : ℕ ↦ (w (n • e₀)) ^ ((n : ℝ)⁻¹)) =ᶠ[atTop] fun _ : ℕ ↦ Real.exp 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [w]; rw [DiscreteConvolution.intVec_nsmul, norm_smul, Real.norm_natCast, he₀_norm,
        mul_one, ← Real.exp_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) (hgrs e₀)
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  · have heval : evalTorus a ξ =
        1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec e₀, ξ⟫_ℝ : ℂ)) := by
      dsimp only [a]; rw [sub_eq_add_neg, ← neg_one_smul ℂ, evalTorus_add hw1, evalTorus_smul hw1,
        evalTorus_one, evalTorus_single, smul_eq_mul, smul_eq_mul]; ring
    rw [heval, sub_eq_zero] at h0; have hnorm := congrArg norm h0
    rw [norm_one, norm_mul, DiscreteConvolution.norm_exp_I_inner_intVec, mul_one] at hnorm
    norm_num at hnorm
  · set v : WeightedConvAlgebra w ℂ := ↑u⁻¹
    have hrec (g : Fin 1 → ℤ) :
        v.ofConv g - (1 / 2 : ℂ) * v.ofConv (g - e₀) = (1 : WeightedConvAlgebra w ℂ).ofConv g := by
      have hg := congrArg (fun x : WeightedConvAlgebra w ℂ ↦ x.ofConv g)
        (show v * a = 1 by rw [← hu]; exact Units.inv_mul u)
      dsimp only [a] at hg
      rw [mul_sub, mul_one, WeightedConvAlgebra.ofConv_sub_apply,
        WeightedConvAlgebra.ofConv_mul_eq_tsum_sub, tsum_eq_single (g - e₀) (fun h hh ↦ by
          rw [WeightedConvAlgebra.ofConv_single_of_ne _ (fun heq ↦ hh (eq_sub_of_add_eq' (by
            simpa only [sub_add_cancel] using congrArg (· + h) heq.symm))), mul_zero]),
        sub_sub_cancel, WeightedConvAlgebra.ofConv_single_self, mul_comm] at hg
      exact hg
    have h2_le (g : Fin 1 → ℤ) : ‖(2 : ℂ) ^ (g 0)‖ ≤ w g := by
      have hnorm_g : ‖DiscreteConvolution.intVec g‖ = |(g 0 : ℝ)| := by
        conv_lhs => rw [show g = g 0 • e₀ by ext i; fin_cases i; simp [e₀]]
        rw [DiscreteConvolution.intVec_zsmul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      rw [norm_zpow, show ‖(2 : ℂ)‖ = 2 by norm_num]; dsimp only [w]; rw [hnorm_g]
      by_cases h0 : 0 ≤ g 0
      · lift g 0 to ℕ using h0 with n
        rw [zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
          show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_natCast_mul, mul_one]]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero]) n
      · exact (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans
          (Real.one_le_exp (abs_nonneg _))
    have hsum : Summable fun g : Fin 1 → ℤ ↦ v.ofConv g * (2 : ℂ) ^ (g 0) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h2_le g) (norm_nonneg _))
        (WeightedConvAlgebra.summable_norm_ofConv v)).of_norm
    let sh : (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) :=
      ⟨fun g ↦ g + e₀, fun g ↦ g - e₀, fun _ ↦ add_sub_cancel_right _ _, fun _ ↦ sub_add_cancel _ _⟩
    have hsh_eq (g : Fin 1 → ℤ) :
        (1 / 2 : ℂ) * v.ofConv (sh g - e₀) * (2 : ℂ) ^ (sh g 0) = v.ofConv g * (2 : ℂ) ^ (g 0) := by
      change (1 / 2 : ℂ) * v.ofConv (g + e₀ - e₀) * (2 : ℂ) ^ ((g + e₀) 0) = _
      rw [add_sub_cancel_right, Pi.add_apply, show e₀ 0 = 1 by simp [e₀],
        zpow_add_one₀ (show (2 : ℂ) ≠ 0 by norm_num)]; ring
    have hsum_shift : Summable fun g : Fin 1 → ℤ ↦
        (1 / 2 : ℂ) * v.ofConv (g - e₀) * (2 : ℂ) ^ (g 0) :=
      sh.summable_iff.1 (hsum.congr fun g ↦ (hsh_eq g).symm)
    have hzero : ∑' g : Fin 1 → ℤ,
        (v.ofConv g - (1 / 2 : ℂ) * v.ofConv (g - e₀)) * (2 : ℂ) ^ (g 0) = 0 := by
      simp_rw [sub_mul]
      rw [hsum.tsum_sub hsum_shift,
        ← sh.tsum_eq (fun g : Fin 1 → ℤ ↦ (1 / 2 : ℂ) * v.ofConv (g - e₀) * (2 : ℂ) ^ (g 0)),
        tsum_congr hsh_eq, sub_self]
    have hone : ∑' g : Fin 1 → ℤ,
        (v.ofConv g - (1 / 2 : ℂ) * v.ofConv (g - e₀)) * (2 : ℂ) ^ (g 0) = 1 := by
      simp_rw [hrec]; rw [tsum_eq_single (0 : Fin 1 → ℤ) (fun g hg ↦ by
        rw [WeightedConvAlgebra.ofConv_one_of_ne hg, zero_mul])]; simp
    exact zero_ne_one (hzero.symm.trans hone)
end ExpSharpnessWitness
end Witnesses
end BanachAlgebra
