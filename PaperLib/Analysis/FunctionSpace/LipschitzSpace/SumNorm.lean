module

public import PaperLib.Analysis.FunctionSpace.LipschitzSpace.VectorValued
public import PaperLib.Analysis.Normed.HermitianOperator
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Topology.ContinuousMap.BanachStone
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Norm-Sum Lipschitz Spaces and Banach Algebras

This module constructs the bounded Lipschitz mapping space `PaperLib.LipschitzSum X E` equipped
with the norm sum `‖F‖ = supNorm F + lipConst F`, where
`supNorm F = sSup (Set.range (fun x ↦ ‖F x‖))` is the uniform supremum norm and
`lipConst F = Metric.lipschitzSeminorm F` is the optimal Lipschitz constant. Unlike the maximum
norm `max ‖F‖_∞ Lip(F)`, the sum norm makes `PaperLib.LipschitzSum X A` a unital Banach algebra
whenever `X` is a pseudometric space and `A` is a Banach algebra (with `‖1‖ = 1` when `X` is
nonempty and `NormOneClass A`).

We establish the normed space, completeness, Banach algebra, and star-algebra structures on
`PaperLib.LipschitzSum X E`, canonical constructors and embeddings, and two structural rigidity
theorems for complex compact metric spaces: Hatori–Oi's characterization of unital surjective
linear isometries (`PaperLib.LipschitzSum.eq_comp_of_linearIsometryEquiv_of_map_one`) and the
Botelho–Jamison–Jiménez-Vargas–Villegas-Vallecillos characterization of Hermitian operators
(`PaperLib.LipschitzSum.isHermitianOperator_iff_exists_real_smul_id`).

## Main definitions

* `PaperLib.LipschitzSum`, `PaperLib.LipschitzSum.supNorm`, `PaperLib.LipschitzSum.lipConst`:
  bundled bounded Lipschitz mappings with the supremum and Lipschitz seminorms.
* `PaperLib.LipschitzSum.ofIsLipschitz`, `PaperLib.LipschitzSum.ofLipschitzWith`,
  `PaperLib.LipschitzSum.const`, `PaperLib.LipschitzSum.constLM`,
  `PaperLib.LipschitzSum.constLI`, `PaperLib.LipschitzSum.tensor`,
  `PaperLib.LipschitzSum.toLipschitzMap`, `PaperLib.LipschitzSum.toContinuousMap`,
  `PaperLib.LipschitzSum.mulLeftCLM`: canonical constructors, embeddings, and operators.

## Main results

* `PaperLib.LipschitzSum.norm_eq_supNorm_add_lipConst`: sum-norm identity
  `‖F‖ = F.supNorm + F.lipConst`.
* `PaperLib.LipschitzSum.instNormedAddCommGroup`, `PaperLib.LipschitzSum.instNormedSpace`,
  `PaperLib.LipschitzSum.instCompleteSpace`, `PaperLib.LipschitzSum.instNormedRing`,
  `PaperLib.LipschitzSum.instNormOneClass`, `PaperLib.LipschitzSum.instNormedAlgebra`,
  `PaperLib.LipschitzSum.instStarRing`, `PaperLib.LipschitzSum.instStarModule`: Banach space and
  Banach star-algebra instances.
* `PaperLib.LipschitzSum.eq_comp_of_linearIsometryEquiv_of_map_one`: Hatori–Oi characterization
  of unital linear isometries.
* `PaperLib.LipschitzSum.isHermitianOperator_iff_exists_real_smul_id`: characterization of
  Hermitian operators on `PaperLib.LipschitzSum X ℂ` as real multiples of the identity.
* `PaperLib.LipschitzSum.isHermitianOperator_two_smul_id_bool`,
  `PaperLib.LipschitzSum.not_isHermitianOperator_I_smul_id_bool`,
  `PaperLib.LipschitzSum.exists_nonHermitian_realMul_bool`,
  `PaperLib.LipschitzSum.exists_nonHermitian_unital_isometry_bool`: concrete witnesses on
  `PaperLib.LipschitzSum Bool ℂ`.

## References

* D. Sherbert, *Banach algebras of Lipschitz functions*, Pacific J. Math. 13 (1963), 1387–1399,
  doi:10.2140/pjm.1963.13.1387.
* D. R. Sherbert, *The structure of ideals and point derivations in Banach algebras of Lipschitz
  functions*, Trans. Amer. Math. Soc. 111 (1964), 240, doi:10.1090/s0002-9947-1964-0161177-1.
* J. A. Johnson, *Banach spaces of Lipschitz functions and vector-valued Lipschitz functions*,
  Trans. Amer. Math. Soc. 148 (1970), 147, doi:10.1090/s0002-9947-1970-0415289-8.
* J. B. Conway, *A Course in Functional Analysis*, Springer New York, 1985,
  doi:10.1007/978-1-4757-3828-5.
* F. Botelho, J. Jamison, A. Jiménez-Vargas, and M. Villegas-Vallecillos, *Hermitian operators
  on Banach algebras of Lipschitz functions*, Proc. Amer. Math. Soc. 142 (2014), 3469–3481,
  doi:10.1090/s0002-9939-2014-12048-x.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer, 2019,
  doi:10.1007/978-3-030-16489-8.
* Shiho Oi, *ISOMETRIES AND HERMITIAN OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS*,
  arXiv:2106.11546 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace PaperLib

/-! ### Core Structure, Supremum Norm, and Optimal Lipschitz Constant -/

/-- Bundled bounded globally Lipschitz mappings `X → E` equipped with the norm-sum topology
`‖F‖ = supNorm F + lipConst F`. -/
structure LipschitzSum (X E : Type*) [PseudoMetricSpace X] [SeminormedAddCommGroup E] where
  /-- The underlying function of a bounded Lipschitz mapping. -/
  toFun : X → E
  /-- Proof that `toFun` is globally Lipschitz (`Metric.IsLipschitz`). -/
  isLipschitz' : Metric.IsLipschitz toFun
  /-- Proof that `fun x ↦ ‖toFun x‖` is bounded above. -/
  bddAbove' : BddAbove (Set.range (fun x ↦ ‖toFun x‖))

namespace LipschitzSum

section Core

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Coercion of a `LipschitzSum` mapping to its underlying function. -/
instance instFunLike : FunLike (LipschitzSum X E) X E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `LipschitzSum` mapping is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzSum X E) X E where
  map_continuous f := f.isLipschitz'.continuous

@[simp] theorem toFun_eq_coe (F : LipschitzSum X E) : F.toFun = F := by rfl
theorem coe_mk (f : X → E) (hf : Metric.IsLipschitz f)
    (hb : BddAbove (Set.range (fun x ↦ ‖f x‖))) : ⇑(mk f hf hb) = f := by rfl
@[simp, grind =] theorem mk_apply (f : X → E) (hf : Metric.IsLipschitz f)
    (hb : BddAbove (Set.range (fun x ↦ ‖f x‖))) (x : X) : mk f hf hb x = f x := by rfl
@[ext] theorem ext {F G : LipschitzSum X E} (h : ∀ x, F x = G x) : F = G := DFunLike.ext F G h
/-- Two `LipschitzSum` mappings on an empty domain are equal. -/
theorem eq_of_empty [IsEmpty X] (F G : LipschitzSum X E) : F = G := ext isEmptyElim
/-- The underlying function of a `LipschitzSum` mapping satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (F : LipschitzSum X E) : Metric.IsLipschitz (F : X → E) := F.isLipschitz'
/-- The range of pointwise norms of a `LipschitzSum` mapping is bounded above. -/
theorem bddAbove (F : LipschitzSum X E) : BddAbove (Set.range (fun x ↦ ‖F x‖)) := F.bddAbove'
/-- Every `LipschitzSum` mapping is continuous. -/
protected theorem continuous (F : LipschitzSum X E) : Continuous (F : X → E) :=
  F.isLipschitz'.continuous

/-- The uniform supremum seminorm `sSup (Set.range (fun x ↦ ‖F x‖))` on `LipschitzSum X E`.
By convention `sSup ∅ = 0` when `X` is empty. -/
noncomputable def supNorm (F : LipschitzSum X E) : ℝ := sSup (Set.range (fun x ↦ ‖F x‖))
/-- Definitional unfolding of `LipschitzSum.supNorm`. -/
theorem supNorm_def (F : LipschitzSum X E) :
    F.supNorm = sSup (Set.range (fun x ↦ ‖F x‖)) := by rfl

/-- The optimal Lipschitz seminorm `Metric.lipschitzSeminorm F` on `LipschitzSum X E`. -/
noncomputable def lipConst (F : LipschitzSum X E) : ℝ := Metric.lipschitzSeminorm (F : X → E)
/-- Definitional unfolding of `LipschitzSum.lipConst`. -/
theorem lipConst_def (F : LipschitzSum X E) :
    F.lipConst = Metric.lipschitzSeminorm (F : X → E) := by rfl

/-- The supremum norm `supNorm F` is always nonnegative (including on empty domains). -/
theorem supNorm_nonneg (F : LipschitzSum X E) : 0 ≤ F.supNorm :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _
/-- The Lipschitz seminorm `lipConst F` is always nonnegative. -/
theorem lipConst_nonneg (F : LipschitzSum X E) : 0 ≤ F.lipConst :=
  Metric.lipschitzSeminorm_nonneg F
/-- Pointwise norm bound `‖F x‖ ≤ F.supNorm`. -/
theorem norm_apply_le_supNorm (F : LipschitzSum X E) (x : X) : ‖F x‖ ≤ F.supNorm :=
  le_csSup F.bddAbove ⟨x, rfl⟩
/-- Characterization of `F.supNorm ≤ C` for `0 ≤ C` by uniform pointwise bounds. -/
theorem supNorm_le_iff (F : LipschitzSum X E) {C : ℝ} (hC : 0 ≤ C) :
    F.supNorm ≤ C ↔ ∀ x : X, ‖F x‖ ≤ C :=
  ⟨fun h x ↦ (F.norm_apply_le_supNorm x).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC⟩
/-- Characterization of `F.supNorm ≤ C` on nonempty domains without assuming `0 ≤ C`. -/
theorem supNorm_le_of_nonempty [Nonempty X] (F : LipschitzSum X E) {C : ℝ} :
    F.supNorm ≤ C ↔ ∀ x : X, ‖F x‖ ≤ C :=
  ⟨fun h x ↦ (F.norm_apply_le_supNorm x).trans h, fun h ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (F.supNorm_le_iff ((norm_nonneg (F x₀)).trans (h x₀))).mpr h⟩
/-- Attainment of the optimal Lipschitz bound `dist (F x) (F y) ≤ F.lipConst * dist x y`. -/
theorem dist_apply_le_lipConst_mul_dist (F : LipschitzSum X E) (x y : X) :
    dist (F x) (F y) ≤ F.lipConst * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist F.isLipschitz x y
/-- Norm-difference form `‖F x - F y‖ ≤ F.lipConst * dist x y`. -/
theorem norm_sub_apply_le_lipConst_mul_dist (F : LipschitzSum X E) (x y : X) :
    ‖F x - F y‖ ≤ F.lipConst * dist x y := by
  rw [← dist_eq_norm]; exact F.dist_apply_le_lipConst_mul_dist x y
/-- Characterization of `F.lipConst ≤ C` for `0 ≤ C` by the global Lipschitz inequality. -/
theorem lipConst_le_iff (F : LipschitzSum X E) {C : ℝ} (hC : 0 ≤ C) :
    F.lipConst ≤ C ↔ ∀ x y : X, dist (F x) (F y) ≤ C * dist x y :=
  Metric.lipschitzSeminorm_le_iff F.isLipschitz hC

end Core

/-! ### Additive Group, Normed Space, and Banach Space Structure -/

section AddCommGroup

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Zero bounded Lipschitz mapping `x ↦ 0`. -/
instance instZero : Zero (LipschitzSum X E) where
  zero := ⟨0, Metric.isLipschitz_zero, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩
/-- Default inhabitant of `LipschitzSum X E` given by `0`. -/
instance instInhabited : Inhabited (LipschitzSum X E) where default := 0
/-- Pointwise addition of bounded Lipschitz mappings. -/
instance instAdd : Add (LipschitzSum X E) where
  add F G := ⟨F + G, F.isLipschitz.add G.isLipschitz, ⟨F.supNorm + G.supNorm, by
    rintro _ ⟨x, rfl⟩
    exact (norm_add_le _ _).trans
      (add_le_add (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x))⟩⟩
/-- Pointwise negation of a bounded Lipschitz mapping. -/
instance instNeg : Neg (LipschitzSum X E) where
  neg F := ⟨-F, F.isLipschitz.neg,
    ⟨F.supNorm, by rintro _ ⟨x, rfl⟩; simpa using F.norm_apply_le_supNorm x⟩⟩
/-- Pointwise subtraction of bounded Lipschitz mappings. -/
instance instSub : Sub (LipschitzSum X E) where
  sub F G := ⟨F - G, F.isLipschitz.sub G.isLipschitz, ⟨F.supNorm + G.supNorm, by
    rintro _ ⟨x, rfl⟩
    exact (norm_sub_le _ _).trans
      (add_le_add (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x))⟩⟩
/-- Pointwise natural-number scalar multiplication on `LipschitzSum X E`. -/
instance instSMulNat : SMul ℕ (LipschitzSum X E) where
  smul n F := ⟨fun x ↦ n • F x,
    Metric.isLipschitz_iff_exists_real.mpr ⟨(n : ℝ) * F.lipConst,
      mul_nonneg (Nat.cast_nonneg n) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← nsmul_sub, mul_assoc]
        exact (norm_nsmul_le (n := n) (a := F x - F y)).trans (mul_le_mul_of_nonneg_left
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (Nat.cast_nonneg n))⟩,
    ⟨(n : ℝ) * F.supNorm, by
      rintro _ ⟨x, rfl⟩
      exact (norm_nsmul_le (n := n) (a := F x)).trans
        (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (Nat.cast_nonneg n))⟩⟩
/-- Pointwise integer scalar multiplication on `LipschitzSum X E`. -/
instance instSMulInt : SMul ℤ (LipschitzSum X E) where
  smul n F := ⟨fun x ↦ n • F x,
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖n‖ * F.lipConst,
      mul_nonneg (norm_nonneg n) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← zsmul_sub, mul_assoc]
        exact (norm_zsmul_le n _).trans (mul_le_mul_of_nonneg_left
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg n))⟩,
    ⟨‖n‖ * F.supNorm, by
      rintro _ ⟨x, rfl⟩
      exact (norm_zsmul_le n (F x)).trans
        (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg n))⟩⟩

theorem coe_zero : ⇑(0 : LipschitzSum X E) = 0 := by rfl
@[simp, grind =] theorem zero_apply (x : X) : (0 : LipschitzSum X E) x = 0 := by rfl
theorem coe_add (F G : LipschitzSum X E) : ⇑(F + G) = ⇑F + ⇑G := by rfl
@[simp, grind =]
theorem add_apply (F G : LipschitzSum X E) (x : X) : (F + G) x = F x + G x := by rfl
theorem coe_neg (F : LipschitzSum X E) : ⇑(-F) = -⇑F := by rfl
@[simp, grind =] theorem neg_apply (F : LipschitzSum X E) (x : X) : (-F) x = -F x := by rfl
theorem coe_sub (F G : LipschitzSum X E) : ⇑(F - G) = ⇑F - ⇑G := by rfl
@[simp, grind =]
theorem sub_apply (F G : LipschitzSum X E) (x : X) : (F - G) x = F x - G x := by rfl
theorem coe_nsmul (n : ℕ) (F : LipschitzSum X E) : ⇑(n • F) = n • ⇑F := by rfl
@[simp, grind =] theorem nsmul_apply (n : ℕ) (F : LipschitzSum X E) (x : X) :
    (n • F) x = n • F x := by rfl
theorem coe_zsmul (n : ℤ) (F : LipschitzSum X E) : ⇑(n • F) = n • ⇑F := by rfl
@[simp, grind =] theorem zsmul_apply (n : ℤ) (F : LipschitzSum X E) (x : X) :
    (n • F) x = n • F x := by rfl

/-- Additive commutative group structure on `LipschitzSum X E`. -/
instance instAddCommGroup : AddCommGroup (LipschitzSum X E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun F n ↦ coe_nsmul n F) (fun F n ↦ coe_zsmul n F)

@[simp] theorem supNorm_zero : (0 : LipschitzSum X E).supNorm = 0 :=
  le_antisymm ((supNorm_le_iff _ le_rfl).mpr fun _ ↦ by simp) (supNorm_nonneg _)
@[simp] theorem lipConst_zero : (0 : LipschitzSum X E).lipConst = 0 :=
  Metric.lipschitzSeminorm_zero
@[simp] theorem supNorm_neg (F : LipschitzSum X E) : (-F).supNorm = F.supNorm := by
  simp only [supNorm_def, neg_apply, norm_neg]
@[simp] theorem lipConst_neg (F : LipschitzSum X E) : (-F).lipConst = F.lipConst :=
  Metric.lipschitzSeminorm_neg F
theorem supNorm_add_le (F G : LipschitzSum X E) : (F + G).supNorm ≤ F.supNorm + G.supNorm :=
  (supNorm_le_iff _ (add_nonneg F.supNorm_nonneg G.supNorm_nonneg)).mpr fun x ↦
    (norm_add_le _ _).trans (add_le_add (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x))
theorem lipConst_add_le (F G : LipschitzSum X E) : (F + G).lipConst ≤ F.lipConst + G.lipConst :=
  Metric.lipschitzSeminorm_add_le F.isLipschitz G.isLipschitz
theorem supNorm_sub_le (F G : LipschitzSum X E) : (F - G).supNorm ≤ F.supNorm + G.supNorm := by
  rw [sub_eq_add_neg]; exact (supNorm_add_le F (-G)).trans_eq (by rw [supNorm_neg])
theorem lipConst_sub_le (F G : LipschitzSum X E) : (F - G).lipConst ≤ F.lipConst + G.lipConst :=
  Metric.lipschitzSeminorm_sub_le F.isLipschitz G.isLipschitz

/-- Sum norm `‖F‖ = F.supNorm + F.lipConst` on `LipschitzSum X E`. -/
noncomputable instance instNorm : Norm (LipschitzSum X E) where norm F := F.supNorm + F.lipConst
/-- Definitional unfolding of the norm on `LipschitzSum X E`. -/
theorem norm_def (F : LipschitzSum X E) : ‖F‖ = F.supNorm + F.lipConst := by rfl
/-- The sum norm identity `‖F‖ = F.supNorm + F.lipConst`. -/
theorem norm_eq_supNorm_add_lipConst (F : LipschitzSum X E) :
    ‖F‖ = F.supNorm + F.lipConst := by rfl
/-- The supremum norm is bounded above by the sum norm. -/
theorem supNorm_le_norm (F : LipschitzSum X E) : F.supNorm ≤ ‖F‖ :=
  le_add_of_nonneg_right F.lipConst_nonneg
/-- The optimal Lipschitz seminorm is bounded above by the sum norm. -/
theorem lipConst_le_norm (F : LipschitzSum X E) : F.lipConst ≤ ‖F‖ :=
  le_add_of_nonneg_left F.supNorm_nonneg
/-- Pointwise norm bound `‖F x‖ ≤ ‖F‖`. -/
theorem norm_apply_le_norm (F : LipschitzSum X E) (x : X) : ‖F x‖ ≤ ‖F‖ :=
  (F.norm_apply_le_supNorm x).trans F.supNorm_le_norm
/-- Distance bound `dist (F x) (F y) ≤ ‖F‖ * dist x y`. -/
theorem dist_apply_le_norm_mul_dist (F : LipschitzSum X E) (x y : X) :
    dist (F x) (F y) ≤ ‖F‖ * dist x y :=
  (F.dist_apply_le_lipConst_mul_dist x y).trans
    (mul_le_mul_of_nonneg_right F.lipConst_le_norm dist_nonneg)

/-- Seminormed additive commutative group structure on `LipschitzSum X E` with distance
`dist F G = ‖F - G‖ = (F - G).supNorm + (F - G).lipConst`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (LipschitzSum X E) where
  __ := instAddCommGroup; __ := instNorm; dist F G := ‖F - G‖
  dist_self F := by rw [sub_self, norm_def, supNorm_zero, lipConst_zero, add_zero]
  dist_comm F G := by
    rw [show G - F = -(F - G) by abel, norm_def, norm_def, supNorm_neg, lipConst_neg]
  dist_triangle F G H := by
    rw [show F - H = (F - G) + (G - H) by abel, norm_def, norm_def, norm_def]
    linarith [supNorm_add_le (F - G) (G - H), lipConst_add_le (F - G) (G - H)]
  dist_eq F G := by
    rw [show -F + G = -(F - G) by abel, norm_def, norm_def, supNorm_neg, lipConst_neg]

/-- Distance in `LipschitzSum X E` equals `‖F - G‖`. -/
theorem dist_eq_norm_sub (F G : LipschitzSum X E) : dist F G = ‖F - G‖ := by rfl

end AddCommGroup

section NormedAndBanach

/-- Separated normed additive commutative group structure on `LipschitzSum X E` whenever `E` is
a normed additive group (without requiring `X` to be separated or nonempty). -/
noncomputable instance instNormedAddCommGroup {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] : NormedAddCommGroup (LipschitzSum X E) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {F G} hFG ↦ ext fun x ↦ by
      have hsup : (F - G).supNorm = 0 :=
        le_antisymm ((supNorm_le_norm (F - G)).trans_eq hFG) (supNorm_nonneg _)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
        simpa [sub_apply, hsup] using (F - G).norm_apply_le_supNorm x)) }

/-- Completeness of `LipschitzSum X E` whenever `E` is a complete normed additive group. -/
instance instCompleteSpace {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [CompleteSpace E] : CompleteSpace (LipschitzSum X E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb₀, hub, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hu
  have hpt : ∀ x : X, CauchySeq (fun n ↦ u n x) := fun x ↦ cauchySeq_iff_le_tendsto_0.mpr
    ⟨b, hb₀, fun n m N hn hm ↦ (by rw [dist_eq_norm, ← sub_apply] :
      dist (u n x) (u m x) = ‖(u n - u m) x‖).le.trans
      (((u n - u m).norm_apply_le_norm x).trans (hub n m N hn hm)), hb_lim⟩
  choose gFun hg_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  have htail_sup : ∀ n x, ‖u n x - gFun x‖ ≤ b n := fun n x ↦
    le_of_tendsto ((tendsto_const_nhds.sub (hg_tendsto x)).norm)
      (eventually_atTop.mpr ⟨n, fun m hm ↦
        ((u n - u m).norm_apply_le_norm x).trans (hub n m n le_rfl hm)⟩)
  have htail_lip : ∀ n x y, dist (u n x - gFun x) (u n y - gFun y) ≤ b n * dist x y :=
    fun n x y ↦ le_of_tendsto ((tendsto_const_nhds.sub (hg_tendsto x)).dist
      (tendsto_const_nhds.sub (hg_tendsto y))) (eventually_atTop.mpr ⟨n, fun m hm ↦
        ((u n - u m).dist_apply_le_norm_mul_dist x y).trans
          (mul_le_mul_of_nonneg_right (hub n m n le_rfl hm) dist_nonneg)⟩)
  have hg_bdd : BddAbove (Set.range (fun x ↦ ‖gFun x‖)) := ⟨(u 0).supNorm + b 0, by
    rintro _ ⟨x, rfl⟩
    calc ‖gFun x‖ = ‖u 0 x - (u 0 x - gFun x)‖ := by simp
      _ ≤ ‖u 0 x‖ + ‖u 0 x - gFun x‖ := norm_sub_le _ _
      _ ≤ (u 0).supNorm + b 0 := add_le_add ((u 0).norm_apply_le_supNorm x) (htail_sup 0 x)⟩
  have hg_lip : Metric.IsLipschitz gFun := by
    rw [show gFun = ⇑(u 0) - fun x ↦ u 0 x - gFun x by ext x; simp]
    exact (u 0).isLipschitz.sub (Metric.isLipschitz_iff_exists_real.mpr ⟨b 0, hb₀ 0, htail_lip 0⟩)
  let g : LipschitzSum X E := ⟨gFun, hg_lip, hg_bdd⟩
  refine ⟨g, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (by simpa using hb_lim.const_mul 2))⟩
  have hsup : (u n - g).supNorm ≤ b n :=
    (supNorm_le_iff _ (hb₀ n)).mpr fun x ↦ by simpa [g] using htail_sup n x
  have hlip : (u n - g).lipConst ≤ b n :=
    (lipConst_le_iff _ (hb₀ n)).mpr fun x y ↦ by simpa [g] using htail_lip n x y
  rw [dist_eq_norm_sub, norm_def]; linarith

end NormedAndBanach

section NormedSpace

variable {𝕜 X E : Type*} [NormedField 𝕜] [PseudoMetricSpace X] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Pointwise scalar multiplication by `𝕜` on `LipschitzSum X E`. -/
instance instSMul : SMul 𝕜 (LipschitzSum X E) where
  smul c F := ⟨fun x ↦ c • F x,
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖c‖ * F.lipConst,
      mul_nonneg (norm_nonneg c) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← smul_sub, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (F.norm_sub_apply_le_lipConst_mul_dist x y)
          (norm_nonneg c)⟩,
    ⟨‖c‖ * F.supNorm, by rintro _ ⟨x, rfl⟩; simpa [norm_smul] using
      mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg c)⟩⟩

theorem coe_smul (c : 𝕜) (F : LipschitzSum X E) : ⇑(c • F) = c • ⇑F := by rfl
@[simp, grind =]
theorem smul_apply (c : 𝕜) (F : LipschitzSum X E) (x : X) : (c • F) x = c • F x := by rfl

/-- Module structure over `𝕜` on `LipschitzSum X E`. -/
instance instModule : Module 𝕜 (LipschitzSum X E) :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨toFun, coe_zero⟩, coe_add⟩ coe_smul

/-- Scalar tower compatibility for `LipschitzSum X E`. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [SMul 𝕜₁ 𝕜₂] [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [IsScalarTower 𝕜₁ 𝕜₂ E] :
    IsScalarTower 𝕜₁ 𝕜₂ (LipschitzSum X E) where
  smul_assoc _ _ _ := ext fun _ ↦ smul_assoc _ _ _

private lemma smul_homog_aux (p : LipschitzSum X E → ℝ) (h0 : p 0 = 0)
    (hle : ∀ (c : 𝕜) (F : LipschitzSum X E), p (c • F) ≤ ‖c‖ * p F)
    (c : 𝕜) (F : LipschitzSum X E) : p (c • F) = ‖c‖ * p F := by
  rcases eq_or_ne c 0 with rfl | hc; · simp [h0]
  refine le_antisymm (hle c F) ?_
  calc ‖c‖ * p F = ‖c‖ * p (c⁻¹ • (c • F)) := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * p (c • F)) := mul_le_mul_of_nonneg_left (hle c⁻¹ _) (norm_nonneg c)
    _ = p (c • F) := by rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Absolute homogeneity of `supNorm` under scalar multiplication. -/
@[simp] theorem supNorm_smul (c : 𝕜) (F : LipschitzSum X E) :
    (c • F).supNorm = ‖c‖ * F.supNorm :=
  smul_homog_aux supNorm supNorm_zero (fun a G ↦
    (supNorm_le_iff _ (mul_nonneg (norm_nonneg a) G.supNorm_nonneg)).mpr fun x ↦ by
      simpa [norm_smul] using
        mul_le_mul_of_nonneg_left (G.norm_apply_le_supNorm x) (norm_nonneg a)) c F

/-- Absolute homogeneity of `lipConst` under scalar multiplication. -/
@[simp] theorem lipConst_smul (c : 𝕜) (F : LipschitzSum X E) :
    (c • F).lipConst = ‖c‖ * F.lipConst :=
  smul_homog_aux lipConst lipConst_zero (fun a G ↦
    (lipConst_le_iff _ (mul_nonneg (norm_nonneg a) G.lipConst_nonneg)).mpr fun x y ↦ by
      rw [dist_eq_norm, smul_apply, smul_apply, ← smul_sub, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg a))
    c F

/-- Normed space structure over `𝕜` on `LipschitzSum X E`. -/
instance instNormedSpace : NormedSpace 𝕜 (LipschitzSum X E) where
  norm_smul_le c F := by rw [norm_def, norm_def, supNorm_smul, lipConst_smul, mul_add]

end NormedSpace

/-! ### Banach Algebra and Star-Algebra Structure -/

section Algebra

private lemma dist_mul_apply_le {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) (x y : X) :
    dist (F x * G x) (F y * G y) ≤
      (F.supNorm * G.lipConst + F.lipConst * G.supNorm) * dist x y := by
  have h1 := mul_le_mul (F.norm_apply_le_supNorm x) (G.norm_sub_apply_le_lipConst_mul_dist x y)
    (norm_nonneg _) F.supNorm_nonneg
  have h2 := mul_le_mul (F.norm_sub_apply_le_lipConst_mul_dist x y) (G.norm_apply_le_supNorm y)
    (norm_nonneg _) (mul_nonneg F.lipConst_nonneg dist_nonneg)
  calc dist (F x * G x) (F y * G y)
    _ = ‖F x * (G x - G y) + (F x - F y) * G y‖ := by rw [dist_eq_norm, mul_sub, sub_mul]; abel_nf
    _ ≤ ‖F x‖ * ‖G x - G y‖ + ‖F x - F y‖ * ‖G y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ (F.supNorm * G.lipConst + F.lipConst * G.supNorm) * dist x y :=
        (add_le_add h1 h2).trans_eq (by ring)

private lemma isLipschitz_mul_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) : Metric.IsLipschitz (fun x ↦ F x * G x) :=
  Metric.isLipschitz_iff_exists_real.mpr ⟨F.supNorm * G.lipConst + F.lipConst * G.supNorm,
    add_nonneg (mul_nonneg F.supNorm_nonneg G.lipConst_nonneg)
      (mul_nonneg F.lipConst_nonneg G.supNorm_nonneg), dist_mul_apply_le F G⟩

private lemma bddAbove_mul_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) : BddAbove (Set.range (fun x ↦ ‖F x * G x‖)) :=
  ⟨F.supNorm * G.supNorm, by
    rintro _ ⟨x, rfl⟩
    exact (norm_mul_le _ _).trans
      (mul_le_mul (F.norm_apply_le_supNorm x) (G.norm_apply_le_supNorm x)
        (norm_nonneg _) F.supNorm_nonneg)⟩

private lemma bddAbove_pow_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) (n : ℕ) : BddAbove (Set.range (fun x ↦ ‖F x ^ n‖)) :=
  ⟨max ‖(1 : A)‖ (F.supNorm ^ n), by
    rintro _ ⟨x, rfl⟩; cases n with
    | zero => simp [pow_zero]
    | succ m =>
      exact (norm_pow_le' (F x) m.succ_pos).trans
        ((pow_le_pow_left₀ (norm_nonneg _) (F.norm_apply_le_supNorm x) _).trans
          (le_max_right _ _))⟩

private lemma isLipschitz_pow_aux {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) : ∀ n : ℕ, Metric.IsLipschitz (fun x ↦ F x ^ n)
  | 0 => by simpa only [pow_zero] using Metric.isLipschitz_const (X := X) (1 : A)
  | n + 1 => by
    let Fn : LipschitzSum X A := ⟨fun x ↦ F x ^ n, isLipschitz_pow_aux F n, bddAbove_pow_aux F n⟩
    rw [show (fun x ↦ F x ^ (n + 1)) = fun x ↦ Fn x * F x from funext fun x ↦ pow_succ _ _]
    exact isLipschitz_mul_aux Fn F

/-- Constant unit `1 : LipschitzSum X A`. -/
instance instOne {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A] [One A] :
    One (LipschitzSum X A) where
  one := ⟨fun _ ↦ 1, Metric.isLipschitz_const 1, ⟨‖(1 : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

theorem coe_one {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A] [One A] :
    ⇑(1 : LipschitzSum X A) = 1 := by rfl
@[simp, grind =] theorem one_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup A]
    [One A] (x : X) : (1 : LipschitzSum X A) x = 1 := by rfl

/-- Pointwise multiplication on `LipschitzSum X A`. -/
instance instMul {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] :
    Mul (LipschitzSum X A) where
  mul F G := ⟨fun x ↦ F x * G x, by exact isLipschitz_mul_aux F G, by exact bddAbove_mul_aux F G⟩

theorem coe_mul {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) : ⇑(F * G) = ⇑F * ⇑G := by rfl
@[simp, grind =] theorem mul_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F G : LipschitzSum X A) (x : X) : (F * G) x = F x * G x := by rfl

/-- Unital ring structure on `LipschitzSum X A`. -/
instance instRing {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] :
    Ring (LipschitzSum X A) where
  __ := instAddCommGroup; one := 1; mul := (· * ·)
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  left_distrib _ _ _ := ext fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := ext fun _ ↦ right_distrib _ _ _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  npow n F := ⟨fun x ↦ F x ^ n, by exact isLipschitz_pow_aux F n, by exact bddAbove_pow_aux F n⟩
  npow_zero _ := ext fun _ ↦ pow_zero _
  npow_succ _ _ := ext fun _ ↦ pow_succ _ _
  natCast n := ⟨fun _ ↦ n, Metric.isLipschitz_const (n : A),
    ⟨‖(n : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ _ := ext fun _ ↦ Nat.cast_succ _
  intCast n := ⟨fun _ ↦ n, Metric.isLipschitz_const (n : A),
    ⟨‖(n : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  intCast_ofNat _ := ext fun _ ↦ Int.cast_natCast _
  intCast_negSucc _ := ext fun _ ↦ Int.cast_negSucc _

theorem coe_pow {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) (n : ℕ) : ⇑(F ^ n) = (⇑F) ^ n := by rfl
@[simp, grind =] theorem pow_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (F : LipschitzSum X A) (n : ℕ) (x : X) : (F ^ n) x = F x ^ n := by rfl
theorem coe_natCast {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] (n : ℕ) :
    ⇑(n : LipschitzSum X A) = fun _ ↦ (n : A) := by rfl
@[simp, grind =] theorem natCast_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (n : ℕ) (x : X) : (n : LipschitzSum X A) x = n := by rfl
theorem coe_intCast {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] (n : ℤ) :
    ⇑(n : LipschitzSum X A) = fun _ ↦ (n : A) := by rfl
@[simp, grind =] theorem intCast_apply {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    (n : ℤ) (x : X) : (n : LipschitzSum X A) x = n := by rfl

/-- Commutative ring structure on `LipschitzSum X A` when `A` is commutative. -/
instance instCommRing {X A : Type*} [PseudoMetricSpace X] [SeminormedCommRing A] :
    CommRing (LipschitzSum X A) :=
  { instRing with mul_comm := fun _ _ ↦ ext fun _ ↦ mul_comm _ _ }

section NormedAlgebra

variable {X A : Type*} [PseudoMetricSpace X]

/-- Submultiplicativity of the supremum norm: `(F * G).supNorm ≤ F.supNorm * G.supNorm`. -/
theorem supNorm_mul_le [SeminormedRing A] (F G : LipschitzSum X A) :
    (F * G).supNorm ≤ F.supNorm * G.supNorm :=
  (supNorm_le_iff _ (mul_nonneg F.supNorm_nonneg G.supNorm_nonneg)).mpr fun x ↦
    (norm_mul_le _ _).trans (mul_le_mul (F.norm_apply_le_supNorm x)
      (G.norm_apply_le_supNorm x) (norm_nonneg _) F.supNorm_nonneg)

/-- Product-rule estimate for the optimal Lipschitz constant. -/
theorem lipConst_mul_le [SeminormedRing A] (F G : LipschitzSum X A) :
    (F * G).lipConst ≤ F.supNorm * G.lipConst + F.lipConst * G.supNorm :=
  (lipConst_le_iff _ (add_nonneg (mul_nonneg F.supNorm_nonneg G.lipConst_nonneg)
    (mul_nonneg F.lipConst_nonneg G.supNorm_nonneg))).mpr fun x y ↦ by
    simpa [mul_apply] using dist_mul_apply_le F G x y

theorem supNorm_one_le [SeminormedAddCommGroup A] [One A] :
    (1 : LipschitzSum X A).supNorm ≤ ‖(1 : A)‖ :=
  (supNorm_le_iff _ (norm_nonneg _)).mpr fun _ ↦ le_rfl

@[simp] theorem supNorm_one [Nonempty X] [SeminormedAddCommGroup A] [One A] [NormOneClass A] :
    (1 : LipschitzSum X A).supNorm = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm (by simpa using supNorm_one_le (X := X) (A := A))
    (by simpa using (1 : LipschitzSum X A).norm_apply_le_supNorm x₀)

@[simp] theorem lipConst_one [SeminormedAddCommGroup A] [One A] :
    (1 : LipschitzSum X A).lipConst = 0 := Metric.lipschitzSeminorm_const (1 : A)

theorem norm_one_le [SeminormedAddCommGroup A] [One A] :
    ‖(1 : LipschitzSum X A)‖ ≤ ‖(1 : A)‖ := by
  rw [norm_def, lipConst_one, add_zero]; exact supNorm_one_le

/-- Normed ring structure on `LipschitzSum X A` with `‖F * G‖ ≤ ‖F‖ * ‖G‖`. -/
noncomputable instance instNormedRing [NormedRing A] : NormedRing (LipschitzSum X A) where
  __ := instRing; __ := instNormedAddCommGroup; dist_eq := instSeminormedAddCommGroup.dist_eq
  norm_mul_le F G := by
    rw [norm_def, norm_def, norm_def]
    have hprod : 0 ≤ F.lipConst * G.lipConst := mul_nonneg F.lipConst_nonneg G.lipConst_nonneg
    linarith [supNorm_mul_le F G, lipConst_mul_le F G]

/-- Commutative normed ring structure on `LipschitzSum X A`. -/
noncomputable instance instNormedCommRing [NormedCommRing A] :
    NormedCommRing (LipschitzSum X A) where __ := instCommRing; __ := instNormedRing

/-- Unit norm `‖1‖ = 1` on `LipschitzSum X A` when `X` is nonempty and `NormOneClass A`. -/
instance instNormOneClass [Nonempty X] [SeminormedAddCommGroup A] [One A] [NormOneClass A] :
    NormOneClass (LipschitzSum X A) where
  norm_one := by rw [norm_def, supNorm_one, lipConst_one, add_zero]

/-- `𝕜`-algebra structure on `LipschitzSum X A`. -/
instance instAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] :
    Algebra 𝕜 (LipschitzSum X A) where
  algebraMap :=
    { toFun := fun c ↦
        ⟨fun _ ↦ algebraMap 𝕜 A c, Metric.isLipschitz_const _,
          ⟨‖algebraMap 𝕜 A c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
      map_one' := ext fun _ ↦ (algebraMap 𝕜 A).map_one
      map_mul' _ _ := ext fun _ ↦ (algebraMap 𝕜 A).map_mul _ _
      map_zero' := ext fun _ ↦ (algebraMap 𝕜 A).map_zero
      map_add' _ _ := ext fun _ ↦ (algebraMap 𝕜 A).map_add _ _ }
  commutes' _ _ := ext fun _ ↦ Algebra.commutes' _ _
  smul_def' _ _ := ext fun _ ↦ Algebra.smul_def' _ _

@[simp] theorem algebraMap_apply {𝕜 : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    (c : 𝕜) (x : X) : algebraMap 𝕜 (LipschitzSum X A) c x = algebraMap 𝕜 A c := by rfl

/-- Normed `𝕜`-algebra structure on `LipschitzSum X A`. -/
noncomputable instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] : NormedAlgebra 𝕜 (LipschitzSum X A) where
  __ := instAlgebra; __ := instNormedSpace

end NormedAlgebra

end Algebra

section Star

variable {X E : Type*} [PseudoMetricSpace X]

/-- Pointwise star operation on `LipschitzSum X E`. -/
instance instStarAddMonoid [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E] :
    StarAddMonoid (LipschitzSum X E) where
  star F := ⟨fun x ↦ star (F x),
    Metric.isLipschitz_iff_exists_real.mpr ⟨F.lipConst, F.lipConst_nonneg, fun x y ↦ by
      simpa [dist_eq_norm, ← star_sub, _root_.norm_star] using
        F.norm_sub_apply_le_lipConst_mul_dist x y⟩,
    ⟨F.supNorm, by rintro _ ⟨x, rfl⟩; simpa [_root_.norm_star] using F.norm_apply_le_supNorm x⟩⟩
  star_involutive F := ext fun x ↦ star_star (F x)
  star_add F G := ext fun x ↦ star_add (F x) (G x)

theorem coe_star [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    (F : LipschitzSum X E) : ⇑(star F) = star (⇑F) := by rfl
@[simp, grind =] theorem star_apply [SeminormedAddCommGroup E] [StarAddMonoid E]
    [NormedStarGroup E] (F : LipschitzSum X E) (x : X) : (star F) x = star (F x) := by rfl
@[simp] theorem supNorm_star [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    (F : LipschitzSum X E) : (star F).supNorm = F.supNorm := by
  simp only [supNorm_def, star_apply, _root_.norm_star]
@[simp] theorem lipConst_star [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    (F : LipschitzSum X E) : (star F).lipConst = F.lipConst := by
  simp only [lipConst_def, Metric.lipschitzSeminorm_def, star_apply]
  congr 1; ext L; simp [dist_eq_norm, ← star_sub, _root_.norm_star]
theorem norm_star [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E]
    (F : LipschitzSum X E) : ‖star F‖ = ‖F‖ := by
  rw [norm_def, norm_def, supNorm_star, lipConst_star]

/-- Normed star-group structure on `LipschitzSum X E`. -/
instance instNormedStarGroup [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E] :
    NormedStarGroup (LipschitzSum X E) where norm_star_le F := le_of_eq (norm_star F)
/-- Star-ring structure on `LipschitzSum X A`. -/
instance instStarRing {A : Type*} [SeminormedRing A] [StarRing A] [NormedStarGroup A] :
    StarRing (LipschitzSum X A) :=
  { instStarAddMonoid with star_mul := fun F G ↦ ext fun x ↦ star_mul (F x) (G x) }
/-- Star-module structure over `𝕜` on `LipschitzSum X E`. -/
instance instStarModule {𝕜 : Type*} [NormedField 𝕜] [StarRing 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [StarAddMonoid E] [NormedStarGroup E] [StarModule 𝕜 E] :
    StarModule 𝕜 (LipschitzSum X E) where
  star_smul k F := ext fun x ↦ star_smul k (F x)

end Star

/-! ### Canonical Constructors, Embeddings, and Tensor Elements -/

section ConstructorsAndMaps

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Construct a `LipschitzSum X E` on a compact space `X` from any globally Lipschitz function. -/
def ofIsLipschitz [CompactSpace X] (f : X → E) (hf : Metric.IsLipschitz f) : LipschitzSum X E :=
  ⟨f, hf, (isCompact_range hf.continuous.norm).bddAbove⟩
theorem ofIsLipschitz_def [CompactSpace X] (f : X → E) (hf : Metric.IsLipschitz f) :
    ofIsLipschitz f hf = ⟨f, hf, (isCompact_range hf.continuous.norm).bddAbove⟩ := by rfl
@[simp, grind =] theorem ofIsLipschitz_apply [CompactSpace X] (f : X → E)
    (hf : Metric.IsLipschitz f) (x : X) : ofIsLipschitz f hf x = f x := by rfl

/-- Construct a `LipschitzSum X E` on a compact space `X` from `LipschitzWith K f`. -/
def ofLipschitzWith [CompactSpace X] {K : ℝ≥0} (f : X → E) (hf : LipschitzWith K f) :
    LipschitzSum X E := ofIsLipschitz f hf.isLipschitz
theorem ofLipschitzWith_def [CompactSpace X] {K : ℝ≥0} (f : X → E) (hf : LipschitzWith K f) :
    ofLipschitzWith f hf = ofIsLipschitz f hf.isLipschitz := by rfl
@[simp, grind =] theorem ofLipschitzWith_apply [CompactSpace X] {K : ℝ≥0} (f : X → E)
    (hf : LipschitzWith K f) (x : X) : ofLipschitzWith f hf x = f x := by rfl
theorem lipConst_ofLipschitzWith_le [CompactSpace X] {K : ℝ≥0} (f : X → E)
    (hf : LipschitzWith K f) : (ofLipschitzWith f hf).lipConst ≤ K :=
  Metric.lipschitzSeminorm_le_coe hf

/-- Constant mapping `x ↦ c` in `LipschitzSum X E`. -/
def const (c : E) : LipschitzSum X E :=
  ⟨fun _ ↦ c, Metric.isLipschitz_const c, ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
theorem const_def (c : E) : const (X := X) c =
    ⟨fun _ ↦ c, Metric.isLipschitz_const c, ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ := by rfl
@[simp, grind =] theorem const_apply (c : E) (x : X) : const (X := X) c x = c := by rfl
@[simp] theorem lipConst_const (c : E) : (const (X := X) c).lipConst = 0 :=
  Metric.lipschitzSeminorm_const c
theorem supNorm_const_le (c : E) : (const (X := X) c).supNorm ≤ ‖c‖ :=
  (supNorm_le_iff _ (norm_nonneg c)).mpr fun _ ↦ le_rfl
@[simp] theorem supNorm_const [Nonempty X] (c : E) : (const (X := X) c).supNorm = ‖c‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm (supNorm_const_le c) ((const (X := X) c).norm_apply_le_supNorm x₀)
theorem norm_const_le (c : E) : ‖const (X := X) c‖ ≤ ‖c‖ := by
  rw [norm_def, lipConst_const, add_zero]; exact supNorm_const_le c
@[simp] theorem norm_const [Nonempty X] (c : E) : ‖const (X := X) c‖ = ‖c‖ := by
  rw [norm_def, supNorm_const, lipConst_const, add_zero]

end ConstructorsAndMaps

section ConstMaps

/-- Continuous linear inclusion of constants `E →L[𝕜] LipschitzSum X E`. -/
noncomputable def constLM (𝕜 X E : Type*) [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] : E →L[𝕜] LipschitzSum X E :=
  LinearMap.mkContinuous
    ({ toFun := const (X := X), map_add' := fun _ _ ↦ by ext; rfl
       map_smul' := fun _ _ ↦ by ext; rfl } : E →ₗ[𝕜] LipschitzSum X E)
    1 fun c ↦ by change ‖const (X := X) c‖ ≤ 1 * ‖c‖; rw [one_mul]; exact norm_const_le c
theorem constLM_def (𝕜 X E : Type*) [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] :
    constLM 𝕜 X E = LinearMap.mkContinuous
      ({ toFun := const (X := X), map_add' := fun _ _ ↦ by ext; rfl
         map_smul' := fun _ _ ↦ by ext; rfl } : E →ₗ[𝕜] LipschitzSum X E)
      1 fun c ↦ by change ‖const (X := X) c‖ ≤ 1 * ‖c‖; rw [one_mul]; exact norm_const_le c := by
  rfl
@[simp, grind =] theorem constLM_apply (𝕜 X E : Type*) [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] (c : E) :
    constLM 𝕜 X E c = const c := by rfl

/-- Linear isometric inclusion of constants `E →ₗᵢ[𝕜] LipschitzSum X E` when `X` is nonempty. -/
noncomputable def constLI (𝕜 X E : Type*) [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [Nonempty X] : E →ₗᵢ[𝕜] LipschitzSum X E where
  toFun := const (X := X)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' c := norm_const c
theorem constLI_def (𝕜 X E : Type*) [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [Nonempty X] :
    constLI 𝕜 X E =
      { toFun := const (X := X),
        map_add' := fun _ _ ↦ by ext; rfl,
        map_smul' := fun _ _ ↦ by ext; rfl,
        norm_map' := norm_const } := by rfl
@[simp, grind =] theorem constLI_apply (𝕜 X E : Type*) [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] [Nonempty X] (c : E) :
    constLI 𝕜 X E c = const c := by rfl

end ConstMaps

section TensorAndForget

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

section Tensor

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- Elementary tensor `x ↦ f x • e` in `LipschitzSum X E`. -/
def tensor (f : LipschitzSum X 𝕜) (e : E) : LipschitzSum X E :=
  ⟨fun x ↦ f x • e,
    Metric.isLipschitz_iff_exists_real.mpr ⟨f.lipConst * ‖e‖,
      mul_nonneg f.lipConst_nonneg (norm_nonneg e), fun x y ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (f.norm_sub_apply_le_lipConst_mul_dist x y)
          (norm_nonneg e)⟩,
    ⟨f.supNorm * ‖e‖, by rintro _ ⟨x, rfl⟩; simpa [norm_smul] using
      mul_le_mul_of_nonneg_right (f.norm_apply_le_supNorm x) (norm_nonneg e)⟩⟩
theorem tensor_def (f : LipschitzSum X 𝕜) (e : E) :
    (tensor f e : X → E) = fun x ↦ f x • e := by rfl
@[simp, grind =]
theorem tensor_apply (f : LipschitzSum X 𝕜) (e : E) (x : X) : tensor f e x = f x • e := by rfl

private lemma mul_norm_eq_of_bounds {a b c : ℝ} (hc : 0 ≤ c) (h0 : c = 0 → a = 0)
    (hle : a ≤ b * c) (hge : 0 < c → b ≤ a / c) : a = b * c := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · simp [← hc0, h0 hc0.symm]
  exact le_antisymm hle ((le_div_iff₀ hcpos).mp (hge hcpos))

@[simp] theorem supNorm_tensor (f : LipschitzSum X 𝕜) (e : E) :
    (tensor f e).supNorm = f.supNorm * ‖e‖ :=
  mul_norm_eq_of_bounds (norm_nonneg e)
    (fun he0 ↦ le_antisymm ((supNorm_le_iff _ le_rfl).mpr fun x ↦ by simp [norm_smul, he0])
      (supNorm_nonneg _))
    ((supNorm_le_iff _ (mul_nonneg f.supNorm_nonneg (norm_nonneg e))).mpr fun x ↦ by
      simpa [norm_smul] using
        mul_le_mul_of_nonneg_right (f.norm_apply_le_supNorm x) (norm_nonneg e))
    (fun hepos ↦ (f.supNorm_le_iff (div_nonneg (supNorm_nonneg _) hepos.le)).mpr fun x ↦ by
      rw [le_div_iff₀ hepos, ← norm_smul]; exact (tensor f e).norm_apply_le_supNorm x)

@[simp] theorem lipConst_tensor (f : LipschitzSum X 𝕜) (e : E) :
    (tensor f e).lipConst = f.lipConst * ‖e‖ :=
  mul_norm_eq_of_bounds (norm_nonneg e)
    (fun he0 ↦ le_antisymm ((lipConst_le_iff _ le_rfl).mpr fun x y ↦ by
      simp [dist_eq_norm, ← sub_smul, norm_smul, he0]) (lipConst_nonneg _))
    ((lipConst_le_iff _ (mul_nonneg f.lipConst_nonneg (norm_nonneg e))).mpr fun x y ↦ by
      rw [dist_eq_norm, tensor_apply, tensor_apply, ← sub_smul, norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (f.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg e))
    (fun hepos ↦ (f.lipConst_le_iff (div_nonneg (lipConst_nonneg _) hepos.le)).mpr fun x y ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ hepos, dist_eq_norm, ← norm_smul, sub_smul,
        ← dist_eq_norm]
      exact (tensor f e).dist_apply_le_lipConst_mul_dist x y)

@[simp] theorem norm_tensor (f : LipschitzSum X 𝕜) (e : E) : ‖tensor f e‖ = ‖f‖ * ‖e‖ := by
  rw [norm_def, norm_def, supNorm_tensor, lipConst_tensor, add_mul]

end Tensor

/-- Forgetful map into the seminormed unpointed Lipschitz space `LipschitzMap X E`. -/
def toLipschitzMap (F : LipschitzSum X E) : LipschitzMap X E := ⟨F, F.isLipschitz⟩
theorem toLipschitzMap_def (F : LipschitzSum X E) :
    F.toLipschitzMap = ⟨F, F.isLipschitz⟩ := by rfl
@[simp, grind =] theorem toLipschitzMap_apply (F : LipschitzSum X E) (x : X) :
    F.toLipschitzMap x = F x := by rfl
@[simp] theorem norm_toLipschitzMap_eq_lipConst (F : LipschitzSum X E) :
    ‖F.toLipschitzMap‖ = F.lipConst := by rfl
theorem norm_toLipschitzMap_le (F : LipschitzSum X E) : ‖F.toLipschitzMap‖ ≤ ‖F‖ :=
  F.lipConst_le_norm

/-- Forgetful map into the space of continuous functions `C(X, E)`. -/
def toContinuousMap (F : LipschitzSum X E) : C(X, E) := ⟨F, F.continuous⟩
theorem toContinuousMap_def (F : LipschitzSum X E) :
    F.toContinuousMap = ⟨F, F.continuous⟩ := by rfl
@[simp, grind =] theorem toContinuousMap_apply (F : LipschitzSum X E) (x : X) :
    F.toContinuousMap x = F x := by rfl
theorem toContinuousMap_injective : Injective (toContinuousMap (X := X) (E := E)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
@[simp] theorem norm_toContinuousMap_eq_supNorm [CompactSpace X] (F : LipschitzSum X E) :
    ‖F.toContinuousMap‖ = F.supNorm := by
  rw [ContinuousMap.norm_eq_iSup_norm, supNorm_def]; rfl

/-- Left multiplication by `g : LipschitzSum X A` as a continuous linear endomorphism. -/
noncomputable def mulLeftCLM {𝕜 A : Type*} [NormedField 𝕜] [NormedCommRing A]
    [NormedAlgebra 𝕜 A] (g : LipschitzSum X A) : LipschitzSum X A →L[𝕜] LipschitzSum X A :=
  LinearMap.mkContinuous
    ({ toFun := fun F ↦ g * F, map_add' := fun _ _ ↦ mul_add g _ _
       map_smul' := fun _ _ ↦ by simp } : LipschitzSum X A →ₗ[𝕜] LipschitzSum X A)
    ‖g‖ (fun F ↦ norm_mul_le g F)
theorem mulLeftCLM_def {𝕜 A : Type*} [NormedField 𝕜] [NormedCommRing A]
    [NormedAlgebra 𝕜 A] (g : LipschitzSum X A) :
    mulLeftCLM (𝕜 := 𝕜) g = LinearMap.mkContinuous
      ({ toFun := fun F ↦ g * F, map_add' := fun _ _ ↦ mul_add g _ _
         map_smul' := fun _ _ ↦ by simp } : LipschitzSum X A →ₗ[𝕜] LipschitzSum X A)
      ‖g‖ (fun F ↦ norm_mul_le g F) := by rfl
@[simp, grind =] theorem mulLeftCLM_apply {𝕜 A : Type*} [NormedField 𝕜] [NormedCommRing A]
    [NormedAlgebra 𝕜 A] (g F : LipschitzSum X A) (x : X) :
    mulLeftCLM (𝕜 := 𝕜) g F x = g x * F x := by rfl

end TensorAndForget

/-! ### Hatori–Oi Characterization of Unital Linear Isometries -/

section HatoriOi

private noncomputable def compReal {X : Type*} [PseudoMetricSpace X] (φ : ℂ → ℝ)
    (hsub : ∀ z w, φ (z - w) = φ z - φ w) (hφ : ∀ z, |φ z| ≤ ‖z‖) (f : LipschitzSum X ℂ) :
    LipschitzSum X ℝ :=
  ⟨fun x ↦ φ (f x), Metric.isLipschitz_iff_exists_real.mpr ⟨f.lipConst, f.lipConst_nonneg,
    fun x y ↦ by
      rw [Real.dist_eq, ← hsub]; exact (hφ _).trans (f.norm_sub_apply_le_lipConst_mul_dist x y)⟩,
    ⟨f.supNorm, by
      rintro _ ⟨x, rfl⟩
      simpa [Real.norm_eq_abs] using (hφ _).trans (f.norm_apply_le_supNorm x)⟩⟩

private noncomputable def rePart {X : Type*} [PseudoMetricSpace X] (f : LipschitzSum X ℂ) :
    LipschitzSum X ℝ := compReal Complex.re Complex.sub_re Complex.abs_re_le_norm f
private noncomputable def imPart {X : Type*} [PseudoMetricSpace X] (f : LipschitzSum X ℂ) :
    LipschitzSum X ℝ := compReal Complex.im Complex.sub_im Complex.abs_im_le_norm f
private noncomputable def ofReal {X : Type*} [PseudoMetricSpace X] (u : LipschitzSum X ℝ) :
    LipschitzSum X ℂ :=
  ⟨fun x ↦ (u x : ℂ), Metric.isLipschitz_iff_exists_real.mpr ⟨u.lipConst, u.lipConst_nonneg,
    fun x y ↦ by simpa [dist_eq_norm, ← Complex.ofReal_sub, Real.norm_eq_abs] using
      u.dist_apply_le_lipConst_mul_dist x y⟩,
    ⟨u.supNorm, by rintro _ ⟨x, rfl⟩; simpa [Complex.norm_real] using u.norm_apply_le_supNorm x⟩⟩

@[simp] private lemma rePart_apply {X : Type*} [PseudoMetricSpace X] (f : LipschitzSum X ℂ)
    (x : X) : rePart f x = (f x).re := by rfl
@[simp] private lemma imPart_apply {X : Type*} [PseudoMetricSpace X] (f : LipschitzSum X ℂ)
    (x : X) : imPart f x = (f x).im := by rfl
@[simp] private lemma ofReal_apply {X : Type*} [PseudoMetricSpace X] (u : LipschitzSum X ℝ)
    (x : X) : ofReal u x = (u x : ℂ) := by rfl

private lemma ofReal_re_add_I_smul_im {X : Type*} [PseudoMetricSpace X] (f : LipschitzSum X ℂ) :
    f = ofReal (rePart f) + Complex.I • ofReal (imPart f) := by
  ext x; simp [mul_comm Complex.I, Complex.re_add_im]

private lemma lipConst_add_const_one {X : Type*} [PseudoMetricSpace X] (g : LipschitzSum X ℂ)
    (c : ℂ) : (g + c • (1 : LipschitzSum X ℂ)).lipConst = g.lipConst := by
  simp only [lipConst_def, Metric.lipschitzSeminorm_def]; congr 1; ext L; simp [dist_eq_norm]

private lemma bddAbove_real {X : Type*} [PseudoMetricSpace X] (u : LipschitzSum X ℝ) :
    BddAbove (Set.range (u : X → ℝ)) :=
  ⟨u.supNorm, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (u.norm_apply_le_supNorm x)⟩

private lemma supNorm_real_eq_max_sup_neg {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (u : LipschitzSum X ℝ) :
    u.supNorm = max (sSup (Set.range (u : X → ℝ))) (sSup (Set.range (fun x ↦ -u x))) := by
  refine le_antisymm (u.supNorm_le_of_nonempty.mpr fun x ↦ ?_) (max_le
    (Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (u.norm_apply_le_supNorm x))
      u.supNorm_nonneg)
    (Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact (neg_le_abs _).trans (u.norm_apply_le_supNorm x))
      u.supNorm_nonneg))
  have hbn : BddAbove (Set.range (fun x ↦ -u x)) :=
    ⟨u.supNorm, by rintro _ ⟨y, rfl⟩; exact (neg_le_abs _).trans (u.norm_apply_le_supNorm y)⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(le_csSup hbn ⟨x, rfl⟩).trans (le_max_right (sSup (Set.range ⇑u)) _)],
    (le_csSup (bddAbove_real u) ⟨x, rfl⟩).trans (le_max_left _ _)⟩

private lemma tendsto_supNorm_add_smul_one_sub {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (g : LipschitzSum X ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun r : ℝ ↦ (g + (r • ζ) • (1 : LipschitzSum X ℂ)).supNorm - r) atTop
      (𝓝 (sSup (Set.range (fun x ↦ (g x).re * ζ.re + (g x).im * ζ.im)))) := by
  let a : X → ℝ := fun x ↦ (g x).re * ζ.re + (g x).im * ζ.im
  let b : X → ℝ := fun x ↦ (star ζ * g x).im
  have ha_eq : ∀ x, a x = (star ζ * g x).re := fun x ↦ by simp [a, Complex.mul_re, mul_comm]
  have hn : ∀ x, ‖star ζ * g x‖ ≤ g.supNorm := fun x ↦ by
    simpa [_root_.norm_star, hζ] using g.norm_apply_le_supNorm x
  have ha_le : ∀ x, |a x| ≤ g.supNorm := fun x ↦ (ha_eq x ▸ Complex.abs_re_le_norm _).trans (hn x)
  have hb_le : ∀ x, |b x| ≤ g.supNorm := fun x ↦ (Complex.abs_im_le_norm _).trans (hn x)
  have hnorm_pt : ∀ (r : ℝ) (x : X),
      ‖(g + (r • ζ) • (1 : LipschitzSum X ℂ)) x‖ = Real.sqrt ((r + a x) ^ 2 + b x ^ 2) :=
    fun r x ↦ by
      have hmul : star ζ * ζ = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hζ]; norm_num
      have h1 : ‖g x + (r : ℂ) * ζ‖ = ‖star ζ * g x + (r : ℂ)‖ := by
        rw [← one_mul ‖g x + (r : ℂ) * ζ‖, ← hζ, ← _root_.norm_star, ← norm_mul, mul_add,
          ← mul_assoc, mul_comm (star ζ) (r : ℂ), mul_assoc, hmul, mul_one]
      rw [add_apply, smul_apply, one_apply, smul_eq_mul, mul_one, Complex.real_smul, h1,
        Complex.norm_def, Complex.normSq_apply, show (star ζ * g x + (r : ℂ)).re = r + a x by
          simp [ha_eq x, add_comm], show (star ζ * g x + (r : ℂ)).im = b x by simp [b], sq, sq]
  let S : ℝ := sSup (Set.range a)
  have hbdd : BddAbove (Set.range a) :=
    ⟨g.supNorm, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (ha_le x)⟩
  have h_lower : ∀ r : ℝ, g.supNorm < r →
      S ≤ (g + (r • ζ) • (1 : LipschitzSum X ℂ)).supNorm - r := fun r hr ↦ by
    refine csSup_le (Set.range_nonempty a) fun _ ⟨x, hx⟩ ↦ ?_; rw [← hx]
    have hpos : 0 ≤ r + a x := by linarith [(abs_le.mp (ha_le x)).1]
    have hle : r + a x ≤ ‖(g + (r • ζ) • (1 : LipschitzSum X ℂ)) x‖ := by
      rw [hnorm_pt r x]; nth_rw 1 [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    linarith [(g + (r • ζ) • (1 : LipschitzSum X ℂ)).norm_apply_le_supNorm x]
  have h_upper : ∀ r : ℝ, g.supNorm < r → (g + (r • ζ) • (1 : LipschitzSum X ℂ)).supNorm - r ≤
      S + g.supNorm ^ 2 / (2 * (r - g.supNorm)) := fun r hr ↦ by
    set eps : ℝ := g.supNorm ^ 2 / (2 * (r - g.supNorm))
    have hden : 0 < r - g.supNorm := sub_pos.mpr hr
    have heps : 0 ≤ eps := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hden.le)
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hS_ge : -g.supNorm ≤ S := le_trans (abs_le.mp (ha_le x₀)).1 (le_csSup hbdd ⟨x₀, rfl⟩)
    have hsup : (g + (r • ζ) • (1 : LipschitzSum X ℂ)).supNorm ≤ r + S + eps := by
      refine (supNorm_le_iff _ (by linarith)).mpr fun x ↦ ?_; rw [hnorm_pt r x]
      have hax_le : a x ≤ S := le_csSup hbdd ⟨x, rfl⟩
      have hu_ge : r - g.supNorm ≤ r + a x := by linarith [(abs_le.mp (ha_le x)).1]
      have hb_sq : b x ^ 2 ≤ g.supNorm ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb_le x) 2
      have h1 : 2 * (r - g.supNorm) * eps = g.supNorm ^ 2 := by dsimp [eps]; field_simp [hden.ne']
      have hcross : g.supNorm ^ 2 ≤ 2 * (r + a x) * eps := by
        nlinarith [mul_le_mul_of_nonneg_right hu_ge heps]
      have hsq : (r + a x) ^ 2 + b x ^ 2 ≤ (r + a x + eps) ^ 2 := by nlinarith [sq_nonneg eps]
      exact (Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩).trans (by linarith)
    linarith
  have hsub : Tendsto (fun r : ℝ ↦ 2 * (r - g.supNorm)) atTop atTop :=
    tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨g.supNorm + M / 2, fun r hr ↦ by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsub))
    (eventually_atTop.mpr ⟨g.supNorm + 1, fun r hr ↦ h_lower r (by linarith [g.supNorm_nonneg])⟩)
    (eventually_atTop.mpr ⟨g.supNorm + 1, fun r hr ↦ h_upper r (by linarith [g.supNorm_nonneg])⟩)

private lemma sSup_comp_linearIsometry_eq_add_diff {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [Nonempty X₁] [PseudoMetricSpace X₂] [Nonempty X₂]
    (P : LipschitzSum X₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum X₂ ℂ) (hP1 : P 1 = 1)
    (f : LipschitzSum X₁ ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    sSup (Set.range (fun y ↦ (P f y).re * ζ.re + (P f y).im * ζ.im)) =
      sSup (Set.range (fun x ↦ (f x).re * ζ.re + (f x).im * ζ.im)) +
        (f.lipConst - (P f).lipConst) := by
  have heq : ∀ r : ℝ, (P f + (r • ζ) • (1 : LipschitzSum X₂ ℂ)).supNorm - r + (P f).lipConst =
      (f + (r • ζ) • (1 : LipschitzSum X₁ ℂ)).supNorm - r + f.lipConst := fun r ↦ by
    have hnorm := P.norm_map (f + (r • ζ) • 1)
    rw [map_add, map_smul, hP1, norm_def, norm_def, lipConst_add_const_one,
      lipConst_add_const_one] at hnorm; linarith
  linarith [tendsto_nhds_unique ((tendsto_supNorm_add_smul_one_sub (P f) hζ).add_const
    (P f).lipConst) (((tendsto_supNorm_add_smul_one_sub f hζ).add_const f.lipConst).congr
      fun r ↦ (heq r).symm)]

private lemma real_image_step1 {Y₁ Y₂ : Type*} [PseudoMetricSpace Y₁] [Nonempty Y₁]
    [PseudoMetricSpace Y₂] [Nonempty Y₂]
    (Q : LipschitzSum Y₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum Y₂ ℂ) (hQ1 : Q 1 = 1) (g : LipschitzSum Y₁ ℝ) :
    let δ := (ofReal g).lipConst - (Q (ofReal g)).lipConst
    sSup (Set.range (rePart (Q (ofReal g)) : Y₂ → ℝ)) = sSup (Set.range (g : Y₁ → ℝ)) + δ ∧
      sSup (Set.range (imPart (Q (ofReal g)) : Y₂ → ℝ)) = δ ∧
      (imPart (Q (ofReal g))).supNorm = δ := by
  intro δ
  have hs1 := sSup_comp_linearIsometry_eq_add_diff Q hQ1 (ofReal g) (ζ := 1) (by simp)
  have hsI := sSup_comp_linearIsometry_eq_add_diff Q hQ1 (ofReal g) (ζ := Complex.I) (by simp)
  have hsmI := sSup_comp_linearIsometry_eq_add_diff Q hQ1 (ofReal g) (ζ := -Complex.I) (by simp)
  simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ofReal_apply,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_add, Complex.neg_re,
    Complex.neg_im, neg_zero, mul_neg] at hs1 hsI hsmI
  rw [show sSup (Set.range (fun _ : Y₁ ↦ (0 : ℝ))) = 0 by simp, zero_add] at hsI hsmI
  exact ⟨hs1, hsI, by rw [supNorm_real_eq_max_sup_neg,
    show sSup (Set.range (imPart (Q (ofReal g)) : Y₂ → ℝ)) = δ from hsI,
    show sSup (Set.range (fun y ↦ -imPart (Q (ofReal g)) y)) = δ from hsmI, max_self]⟩

private lemma real_image_of_real {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [Nonempty X₁]
    [PseudoMetricSpace X₂] [Nonempty X₂]
    (P : LipschitzSum X₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum X₂ ℂ) (hP1 : P 1 = 1) (f : LipschitzSum X₁ ℝ) :
    imPart (P (ofReal f)) = 0 ∧ (P (ofReal f)).lipConst = (ofReal f).lipConst ∧
      (P (ofReal f)).supNorm = (ofReal f).supNorm := by
  have hP1' : P.symm 1 = 1 := by rw [← hP1, P.symm_apply_apply]
  let u := rePart (P (ofReal f)); let v := imPart (P (ofReal f))
  let a₁ := rePart (P.symm (ofReal u)); let b₁ := imPart (P.symm (ofReal u))
  let a₂ := rePart (P.symm (ofReal v)); let b₂ := imPart (P.symm (ofReal v))
  obtain ⟨hu_sup, hv_sup, hv_norm⟩ := real_image_step1 P hP1 f
  obtain ⟨ha₁_sup, _, hb₁_norm⟩ := real_image_step1 P.symm hP1' u
  obtain ⟨ha₂_sup, _, hb₂_norm⟩ := real_image_step1 P.symm hP1' v
  have hdec : ofReal f = ofReal (a₁ - b₂) + Complex.I • ofReal (b₁ + a₂) := by
    rw [← P.symm_apply_apply (ofReal f), ofReal_re_add_I_smul_im (P (ofReal f)), map_add,
      map_smul, ofReal_re_add_I_smul_im (P.symm (ofReal u)),
      ofReal_re_add_I_smul_im (P.symm (ofReal v))]
    ext x; simp only [add_apply, smul_apply, ofReal_apply, sub_apply, smul_eq_mul]; push_cast
    linear_combination (b₂ x : ℂ) * Complex.I_sq
  have ha_eq : ∀ x, a₁ x = f x + b₂ x ∧ a₂ x = -b₁ x := fun x ↦ by
    have hre := congrArg Complex.re (DFunLike.congr_fun hdec x)
    have him := congrArg Complex.im (DFunLike.congr_fun hdec x)
    simp only [ofReal_apply, add_apply, smul_apply, sub_apply, smul_eq_mul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im] at hre him
    exact ⟨by linarith, by linarith⟩
  have h_a₂_le : sSup (Set.range (a₂ : X₁ → ℝ)) ≤ b₁.supNorm := Real.sSup_le (by
    rintro _ ⟨x, rfl⟩; rw [(ha_eq x).2]; exact (neg_le_abs _).trans (b₁.norm_apply_le_supNorm x))
    b₁.supNorm_nonneg
  have h_a₁_le : sSup (Set.range (a₁ : X₁ → ℝ)) ≤ sSup (Set.range (f : X₁ → ℝ)) + b₂.supNorm :=
    csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, (ha_eq x).1]; exact add_le_add (le_csSup (bddAbove_real f) ⟨x, rfl⟩)
        ((le_abs_self _).trans (b₂.norm_apply_le_supNorm x))
  have hv0 : v.supNorm = 0 := le_antisymm (by linarith) v.supNorm_nonneg
  have hv_zero : v = 0 := ext fun y ↦ abs_nonpos_iff.mp
    (by simpa [Real.norm_eq_abs, hv0] using v.norm_apply_le_supNorm y)
  have hnorm := P.norm_map (ofReal f); rw [norm_def, norm_def] at hnorm
  exact ⟨hv_zero, by linarith, by linarith⟩

private lemma supNorm_map_le {Y₁ Y₂ : Type*} [PseudoMetricSpace Y₁] [Nonempty Y₁]
    [PseudoMetricSpace Y₂] [CompactSpace Y₂] [Nonempty Y₂]
    (Q : LipschitzSum Y₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum Y₂ ℂ) (hQ1 : Q 1 = 1) (g : LipschitzSum Y₁ ℂ) :
    (Q g).supNorm ≤ g.supNorm := by
  obtain ⟨y₀, -, hy₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (Q g).continuous.norm.continuousOn
  have hmax : (Q g).supNorm = ‖Q g y₀‖ := le_antisymm
    ((supNorm_le_iff _ (norm_nonneg _)).mpr fun y ↦ hy₀ (mem_univ y))
    ((Q g).norm_apply_le_supNorm y₀)
  rcases eq_or_ne (Q g y₀) 0 with h0 | hne
  · rw [hmax, h0, norm_zero]; exact g.supNorm_nonneg
  set ζ : ℂ := (‖Q g y₀‖ : ℂ) / Q g y₀
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, div_self (norm_ne_zero_iff.mpr hne)]
  let g₁ := rePart (ζ • g); let g₂ := imPart (ζ • g)
  obtain ⟨_, _, hsup₁⟩ := real_image_of_real Q hQ1 g₁
  obtain ⟨him₂, _, _⟩ := real_image_of_real Q hQ1 g₂
  have hre_eq : (Q g).supNorm = (Q (ofReal g₁) y₀).re := by
    have hval := congrArg Complex.re (DFunLike.congr_fun
      (by rw [ofReal_re_add_I_smul_im (ζ • g), map_add, map_smul] :
        Q (ζ • g) = Q (ofReal g₁) + Complex.I • Q (ofReal g₂)) y₀)
    have hL : (Q (ζ • g) y₀).re = (Q g).supNorm := by
      rw [map_smul, smul_apply, smul_eq_mul,
        show ζ * Q g y₀ = ((Q g).supNorm : ℂ) by dsimp [ζ]; rw [div_mul_cancel₀ _ hne, hmax],
        Complex.ofReal_re]
    have him₂_y : (Q (ofReal g₂) y₀).im = 0 := DFunLike.congr_fun him₂ y₀
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, him₂_y] at hval; linarith
  calc (Q g).supNorm = (Q (ofReal g₁) y₀).re := hre_eq
    _ ≤ (Q (ofReal g₁)).supNorm := (Complex.re_le_norm _).trans ((Q _).norm_apply_le_supNorm y₀)
    _ = (ofReal g₁).supNorm := hsup₁
    _ ≤ g.supNorm := (supNorm_le_iff _ g.supNorm_nonneg).mpr fun x ↦ by
        calc ‖(ofReal g₁) x‖ = |(ζ * g x).re| := by
              rw [ofReal_apply, Complex.norm_real, Real.norm_eq_abs, rePart_apply, smul_apply,
                smul_eq_mul]
          _ ≤ ‖g x‖ := (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hζ_norm, one_mul])
          _ ≤ g.supNorm := g.norm_apply_le_supNorm x

private lemma supNorm_and_lipConst_map_eq {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [CompactSpace X₁]
    [Nonempty X₁] [PseudoMetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    (P : LipschitzSum X₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum X₂ ℂ) (hP1 : P 1 = 1) (f : LipschitzSum X₁ ℂ) :
    (P f).supNorm = f.supNorm ∧ (P f).lipConst = f.lipConst := by
  have hP1' : P.symm 1 = 1 := by rw [← hP1, P.symm_apply_apply]
  have hsup : (P f).supNorm = f.supNorm := le_antisymm (supNorm_map_le P hP1 f)
    (by simpa [P.symm_apply_apply] using supNorm_map_le P.symm hP1' (P f))
  have hnorm := P.norm_map f; rw [norm_def, norm_def, hsup] at hnorm; exact ⟨hsup, by linarith⟩

private noncomputable def toContinuousMapLM (X : Type*) [PseudoMetricSpace X] :
    LipschitzSum X ℂ →ₗ[ℂ] C(X, ℂ) :=
  { toFun := toContinuousMap, map_add' := fun _ _ ↦ by ext; rfl,
    map_smul' := fun _ _ ↦ by ext; rfl }

private noncomputable def distLipschitzSum {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (x₀ : X) : LipschitzSum X ℂ :=
  ofIsLipschitz (fun x ↦ (dist x x₀ : ℂ)) <| Metric.isLipschitz_iff_exists_real.mpr
    ⟨1, zero_le_one, fun a b ↦ by
      simpa [dist_eq_norm, ← Complex.ofReal_sub, Real.norm_eq_abs, one_mul] using
        abs_dist_sub_le a b x₀⟩

private lemma denseRange_toContinuousMapLM (X : Type*) [MetricSpace X] [CompactSpace X] :
    DenseRange (toContinuousMapLM X) := by
  let S : StarSubalgebra ℂ C(X, ℂ) :=
    { carrier := Set.range (toContinuousMapLM X)
      mul_mem' := by rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩; exact ⟨F * G, by ext; rfl⟩
      one_mem' := ⟨1, by ext; rfl⟩
      add_mem' := by rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩; exact ⟨F + G, by ext; rfl⟩
      zero_mem' := ⟨0, by ext; rfl⟩
      algebraMap_mem' := fun c ↦ ⟨const c, by ext; rfl⟩
      star_mem' := by rintro _ ⟨F, rfl⟩; exact ⟨star F, by ext; rfl⟩ }
  have hsep : S.SeparatesPoints := fun x₁ x₂ hne ↦
    ⟨(distLipschitzSum x₁).toContinuousMap, ⟨_, ⟨distLipschitzSum x₁, rfl⟩, rfl⟩, fun h ↦ by
      change (dist x₁ x₁ : ℂ) = (dist x₂ x₁ : ℂ) at h; rw [dist_self, Complex.ofReal_zero] at h
      exact hne (dist_eq_zero.mp (Complex.ofReal_eq_zero.mp h.symm)).symm⟩
  rw [denseRange_iff_closure_range]; change closure (S : Set C(X, ℂ)) = Set.univ
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep]; rfl

private lemma dist_le_dist_of_comp {Y₁ Y₂ : Type*} [MetricSpace Y₁] [CompactSpace Y₁]
    [PseudoMetricSpace Y₂] (P : LipschitzSum Y₁ ℂ →ₗᵢ[ℂ] LipschitzSum Y₂ ℂ)
    (hpres : ∀ f : LipschitzSum Y₁ ℂ, (P f).lipConst = f.lipConst)
    (ψ : Y₂ → Y₁) (hcomp : ∀ (f : LipschitzSum Y₁ ℂ) (y : Y₂), P f y = f (ψ y))
    (y₁ y₂ : Y₂) : dist (ψ y₁) (ψ y₂) ≤ dist y₁ y₂ := by
  let f := distLipschitzSum (ψ y₁)
  have hf_lip : f.lipConst ≤ 1 := (f.lipConst_le_iff zero_le_one).mpr fun a b ↦ by
    simpa [f, distLipschitzSum, dist_eq_norm, ← Complex.ofReal_sub, Real.norm_eq_abs, one_mul]
      using abs_dist_sub_le a b (ψ y₁)
  calc dist (ψ y₁) (ψ y₂) = dist (P f y₂) (P f y₁) := by
        rw [hcomp f y₂, hcomp f y₁]; simp [f, distLipschitzSum, dist_eq_norm, dist_comm]
    _ ≤ (P f).lipConst * dist y₂ y₁ := (P f).dist_apply_le_lipConst_mul_dist y₂ y₁
    _ ≤ 1 * dist y₂ y₁ := mul_le_mul_of_nonneg_right ((hpres f).symm ▸ hf_lip) dist_nonneg
    _ = dist y₁ y₂ := by rw [one_mul, dist_comm]

/-- **Hatori–Oi characterization of unital linear isometries**: if `X₁` and `X₂` are nonempty
compact metric spaces and `P : LipschitzSum X₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum X₂ ℂ` satisfies `P 1 = 1`,
then there exists a surjective metric isometry `φ : X₂ ≃ᵢ X₁` such that `P f y = f (φ y)` for
all `f : LipschitzSum X₁ ℂ` and `y : X₂`. -/
theorem eq_comp_of_linearIsometryEquiv_of_map_one
    {X₁ X₂ : Type*} [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    (P : LipschitzSum X₁ ℂ ≃ₗᵢ[ℂ] LipschitzSum X₂ ℂ) (hP1 : P 1 = 1) :
    ∃ φ : X₂ ≃ᵢ X₁, ∀ (f : LipschitzSum X₁ ℂ) (y : X₂), P f y = f (φ y) := by
  have hpres := supNorm_and_lipConst_map_eq P hP1
  have hnorm_eq : ∀ f : LipschitzSum X₁ ℂ,
      ‖toContinuousMapLM X₂ (P f)‖ = ‖toContinuousMapLM X₁ f‖ := fun f ↦ by
    change ‖(P f).toContinuousMap‖ = ‖f.toContinuousMap‖
    rw [norm_toContinuousMap_eq_supNorm, norm_toContinuousMap_eq_supNorm, (hpres f).1]
  let Q : C(X₁, ℂ) ≃ₗᵢ[ℂ] C(X₂, ℂ) := P.toLinearEquiv.extendOfIsometry (toContinuousMapLM X₁)
    (toContinuousMapLM X₂) (denseRange_toContinuousMapLM X₁) (denseRange_toContinuousMapLM X₂)
    hnorm_eq
  have hQ_eq : ∀ f : LipschitzSum X₁ ℂ, Q f.toContinuousMap = (P f).toContinuousMap := fun f ↦
    P.toLinearEquiv.extendOfIsometry_eq (toContinuousMapLM X₁) (toContinuousMapLM X₂)
      (denseRange_toContinuousMapLM X₁) (denseRange_toContinuousMapLM X₂) hnorm_eq f
  have hQ1 : Q 1 = 1 := by
    rw [show (1 : C(X₁, ℂ)) = (1 : LipschitzSum X₁ ℂ).toContinuousMap by ext; rfl, hQ_eq 1, hP1]
    ext; rfl
  let φ₀ : X₂ ≃ₜ X₁ := ContinuousMap.banachStoneHomeomorph Q
  have hcomp : ∀ (f : LipschitzSum X₁ ℂ) (y : X₂), P f y = f (φ₀ y) := fun f y ↦ by
    have h1 : P f y = Q f.toContinuousMap y := (DFunLike.congr_fun (hQ_eq f) y).symm
    rw [h1, ContinuousMap.apply_eq_banachStoneWeight_mul Q f.toContinuousMap y,
      ContinuousMap.banachStoneWeight_eq_apply_one Q, hQ1]
    change (1 : C(X₂, ℂ)) y * f.toContinuousMap (φ₀ y) = f (φ₀ y); simp
  have hcomp_inv : ∀ (g : LipschitzSum X₂ ℂ) (x : X₁), P.symm g x = g (φ₀.symm x) := fun g x ↦ by
    have h := hcomp (P.symm g) (φ₀.symm x)
    rw [P.apply_symm_apply, φ₀.apply_symm_apply] at h; exact h.symm
  have hpres_inv : ∀ g : LipschitzSum X₂ ℂ, (P.symm g).lipConst = g.lipConst := fun g ↦ by
    have h := (hpres (P.symm g)).2; rw [P.apply_symm_apply] at h; exact h.symm
  refine ⟨⟨φ₀.toEquiv, isometry_iff_dist_eq.mpr fun y₁ y₂ ↦ le_antisymm
    (dist_le_dist_of_comp P.toLinearIsometry (fun f ↦ (hpres f).2) φ₀ hcomp y₁ y₂)
    (by
      simpa [φ₀.symm_apply_apply] using dist_le_dist_of_comp P.symm.toLinearIsometry hpres_inv
        φ₀.symm hcomp_inv (φ₀ y₁) (φ₀ y₂))⟩, hcomp⟩

end HatoriOi

/-! ### Botelho–Jamison–Jiménez-Vargas–Villegas-Vallecillos Characterization -/

section HermitianOperators

private noncomputable def bjjmvFunctional {X : Type*} [MetricSpace X] (x' : X) {a b : X}
    (hab : a ≠ b) (θ : ℝ) : StrongDual ℂ (LipschitzSum X ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ f x' + Complex.exp (Complex.I * (θ : ℂ)) * (f a - f b) / (dist a b : ℂ)
       map_add' := fun _ _ ↦ by simp only [add_apply]; ring
       map_smul' := fun _ _ ↦ by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
      LipschitzSum X ℂ →ₗ[ℂ] ℂ)
    1 fun f ↦ by
      have hd : 0 < dist a b := dist_pos.mpr hab
      have hdiv : ‖Complex.exp (Complex.I * (θ : ℂ)) * (f a - f b) / (dist a b : ℂ)‖ =
          ‖f a - f b‖ / dist a b := by
        rw [norm_div, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hd.le]
      calc ‖f x' + Complex.exp (Complex.I * (θ : ℂ)) * (f a - f b) / (dist a b : ℂ)‖
        _ ≤ ‖f x'‖ + ‖f a - f b‖ / dist a b := (norm_add_le _ _).trans_eq (by rw [hdiv])
        _ ≤ f.supNorm + f.lipConst * dist a b / dist a b := add_le_add
            (f.norm_apply_le_supNorm x')
            (div_le_div_of_nonneg_right (f.norm_sub_apply_le_lipConst_mul_dist a b) hd.le)
        _ = 1 * ‖f‖ := by rw [mul_div_cancel_right₀ _ hd.ne', one_mul, norm_def]

private lemma bjjmvFunctional_mem_dualitySet {X : Type*} [MetricSpace X] [Nonempty X] (x' : X)
    {a b : X} (hab : a ≠ b) (θ : ℝ) :
    bjjmvFunctional x' hab θ ∈ TauCeti.dualitySet ℂ (1 : LipschitzSum X ℂ) := by
  rw [TauCeti.mem_dualitySet_iff_norm_le, norm_one, RCLike.ofReal_one, one_pow]
  refine ⟨?_, LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  change (1 : LipschitzSum X ℂ) x' + Complex.exp (Complex.I * (θ : ℂ)) *
    ((1 : LipschitzSum X ℂ) a - (1 : LipschitzSum X ℂ) b) / (dist a b : ℂ) = 1
  simp

private lemma apply_one_eq_real_smul_of_isHermitianOperator {X : Type*} [MetricSpace X]
    [Nontrivial X] {T : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ}
    (hT : NormedSpace.IsHermitianOperator T) :
    ∃ c : ℝ, T 1 = (c : ℂ) • (1 : LipschitzSum X ℂ) := by
  have him : ∀ (x' a b : X), a ≠ b → ∀ (θ : ℝ), ((T 1) x' +
      Complex.exp (Complex.I * (θ : ℂ)) * ((T 1) a - (T 1) b) / (dist a b : ℂ)).im = 0 :=
    fun x' a b hab θ ↦ NormedSpace.isHermitianOperator_iff_forall_dualitySet.mp hT 1
      (bjjmvFunctional x' hab θ) (bjjmvFunctional_mem_dualitySet x' hab θ)
  have him_zero : ∀ x' : X, ((T 1) x').im = 0 := fun x' ↦ by
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have h0 := him x' a b hab 0; have hpi := him x' a b hab Real.pi
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I, neg_one_mul, neg_div] at hpi
    simp only [Complex.add_im, Complex.neg_im] at h0 hpi; linarith
  have hconst : ∀ a b : X, (T 1) a = (T 1) b := fun a b ↦ by
    rcases eq_or_ne a b with rfl | hab; · rfl
    set w : ℂ := ((T 1) a - (T 1) b) / (dist a b : ℂ)
    have h0 := him a a b hab 0; have hhalf := him a a b hab (Real.pi / 2)
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    rw [show Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp, mul_div_assoc] at hhalf
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (Complex.ext (by simpa [w, him_zero a] using hhalf)
      (by simpa [w, him_zero a] using h0))).resolve_right
      (Complex.ofReal_ne_zero.mpr (dist_pos.mpr hab).ne'))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨((T 1) x₀).re, ext fun x ↦ ?_⟩
  rw [hconst x x₀]; apply Complex.ext <;> simp [him_zero x₀]

private lemma one_le_norm_sub_id_of_isometry_ne_id {X : Type*} [MetricSpace X] [CompactSpace X]
    {U : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ} {φ : X ≃ᵢ X}
    (hU : ∀ (f : LipschitzSum X ℂ) (y : X), U f y = f (φ y)) (hφ : φ ≠ IsometryEquiv.refl X) :
    1 ≤ ‖U - ContinuousLinearMap.id ℂ (LipschitzSum X ℂ)‖ := by
  obtain ⟨x, hx⟩ : ∃ x : X, φ x ≠ x := by
    by_contra h; push Not at h; exact hφ (IsometryEquiv.ext h)
  let d : ℝ := dist x (φ x)
  have hd : 0 < d := dist_pos.mpr hx.symm
  let h : X → ℝ := fun y ↦ max 0 (1 - dist y x / d)
  have hh0 : ∀ y, 0 ≤ h y := fun _ ↦ le_max_left _ _
  have hh1 : ∀ y, h y ≤ 1 := fun y ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hd.le))
  have hhx : h x = 1 := by simp [h]
  have hhphi : h (φ x) = 0 := by simp [h, d, dist_comm, div_self hd.ne']
  have hlip : ∀ y z, dist (h y : ℂ) (h z : ℂ) ≤ (1 / d) * dist y z := fun y z ↦ by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      one_div_mul_eq_div]
    have h1 : |h y - h z| ≤ |(1 - dist y x / d) - (1 - dist z x / d)| := by
      dsimp only [h]; rw [max_comm 0 _, max_comm 0 _]; exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(1 - dist y x / d) - (1 - dist z x / d)| = |dist z x - dist y x| / d := by
      rw [show (1 - dist y x / d) - (1 - dist z x / d) = (dist z x - dist y x) / d by ring,
        abs_div, abs_of_pos hd]
    exact (h1.trans_eq h2).trans
      (div_le_div_of_nonneg_right (by simpa [dist_comm] using abs_dist_sub_le z y x) hd.le)
  let f : LipschitzSum X ℂ := ofIsLipschitz (fun y ↦ (h y : ℂ))
    (Metric.isLipschitz_iff_exists_real.mpr ⟨1 / d, div_nonneg zero_le_one hd.le, hlip⟩)
  let V := U - ContinuousLinearMap.id ℂ (LipschitzSum X ℂ)
  have hf_sup : f.supNorm ≤ 1 := (supNorm_le_iff _ zero_le_one).mpr fun y ↦ by
    simpa [f, Complex.norm_real, abs_of_nonneg (hh0 y)] using hh1 y
  have hf_lip : f.lipConst ≤ 1 / d := (lipConst_le_iff _ (div_nonneg zero_le_one hd.le)).mpr hlip
  have hf_pos : 0 < ‖f‖ := by
    linarith [f.norm_apply_le_norm x, show (1 : ℝ) ≤ ‖f x‖ by simp [f, hhx]]
  have hx_val : (V f) x = -1 := by
    simp [V, _root_.sub_apply, sub_apply, hU f x, f, hhphi, hhx]
  have hdiff_sup : 1 ≤ (V f).supNorm := by simpa [hx_val] using (V f).norm_apply_le_supNorm x
  have hdiff_lip : 1 / d ≤ (V f).lipConst := by
    have hphi_val : (V f) (φ x) = (h (φ (φ x)) : ℂ) := by
      simp [V, _root_.sub_apply, sub_apply, hU f (φ x), f, hhphi]
    have h_dist_ge : 1 ≤ dist ((V f) x) ((V f) (φ x)) := by
      rw [hx_val, hphi_val, dist_eq_norm,
        show (-1 : ℂ) - (h (φ (φ x)) : ℂ) = -((1 + h (φ (φ x)) : ℝ) : ℂ) by push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hh0 (φ (φ x))])]
      linarith [hh0 (φ (φ x))]
    exact (div_le_iff₀ hd).mpr (by
      simpa [one_div_mul_eq_div, d] using
        h_dist_ge.trans ((V f).dist_apply_le_lipConst_mul_dist x _))
  have h_lower : ‖f‖ ≤ ‖V f‖ := by rw [norm_def, norm_def]; linarith
  exact (le_mul_iff_one_le_left hf_pos).mp (h_lower.trans (V.le_opNorm f))

private lemma isHermitianOperator_real_smul_id {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    NormedSpace.IsHermitianOperator ((c : ℂ) • ContinuousLinearMap.id ℂ (LipschitzSum X ℂ)) := by
  rw [NormedSpace.isHermitianOperator_iff]; rintro z hz
  obtain ⟨f, hf, φ, hφ, rfl⟩ := NormedSpace.mem_spatialNumericalRange_iff.mp hz
  simp [show φ f = 1 by simpa [hf] using (TauCeti.mem_dualitySet_iff.mp hφ).1]

/-- **Botelho–Jamison–Jiménez-Vargas–Villegas-Vallecillos characterization of Hermitian
operators**: a continuous `ℂ`-linear operator `T` on `LipschitzSum X ℂ` (for a compact metric
space `X`) is Hermitian if and only if `T = (c : ℂ) • id` for some `c : ℝ`. -/
theorem isHermitianOperator_iff_exists_real_smul_id {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ) :
    NormedSpace.IsHermitianOperator T ↔
      ∃ c : ℝ, T = (c : ℂ) • ContinuousLinearMap.id ℂ (LipschitzSum X ℂ) := by
  constructor
  · intro hT
    rcases isEmpty_or_nonempty X with _ | hNe
    · exact ⟨0, ContinuousLinearMap.ext fun _ ↦ eq_of_empty _ _⟩
    let _ := hNe
    rcases subsingleton_or_nontrivial X with _ | _
    · obtain ⟨x₀⟩ := hNe; obtain ⟨φ, hφ⟩ := TauCeti.dualitySet_nonempty ℂ (1 : LipschitzSum X ℂ)
      let c : ℂ := (T 1) x₀
      have hT1_eq : T 1 = c • (1 : LipschitzSum X ℂ) := by
        ext x; rw [Subsingleton.elim x x₀]; simp [c]
      have hphi1 : φ 1 = 1 := by simpa [norm_one] using (TauCeti.mem_dualitySet_iff.mp hφ).1
      have him_c : c.im = 0 := by
        have hz : φ (T 1) ∈ NormedSpace.spatialNumericalRange ℂ T :=
          NormedSpace.mem_spatialNumericalRange_iff.mpr ⟨1, norm_one, φ, hφ, rfl⟩
        simpa [show φ (T 1) = c by rw [hT1_eq, map_smul, hphi1, smul_eq_mul, mul_one]] using
          NormedSpace.isHermitianOperator_iff.mp hT _ hz
      refine ⟨c.re, ContinuousLinearMap.ext fun F ↦ ?_⟩
      have hF : F = (F x₀) • (1 : LipschitzSum X ℂ) := by ext x; rw [Subsingleton.elim x x₀]; simp
      have hT1_re : T 1 = (c.re : ℂ) • (1 : LipschitzSum X ℂ) := by
        rw [hT1_eq]; congr 1; apply Complex.ext <;> simp [him_c]
      conv_lhs => rw [hF]
      rw [T.map_smul, hT1_re, smul_comm, ← hF]; rfl
    · obtain ⟨c, hc⟩ := apply_one_eq_real_smul_of_isHermitianOperator hT
      let T₀ := T - (c : ℂ) • ContinuousLinearMap.id ℂ (LipschitzSum X ℂ)
      have hT₀_herm : NormedSpace.IsHermitianOperator T₀ :=
        hT.sub (isHermitianOperator_real_smul_id c)
      let E : ℝ → (LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ) :=
        fun t ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • T₀)
      have hU_one : ∀ t : ℝ, hT₀_herm.exp_linearIsometryEquiv t 1 = 1 := fun t ↦ by
        rw [hT₀_herm.exp_linearIsometryEquiv_apply]
        exact ContinuousLinearMap.exp_apply_of_apply_eq_zero
          (by rw [_root_.smul_apply, show T₀ 1 = 0 by simp [T₀, hc], smul_zero])
      have hU_near : ∀ᶠ t : ℝ in 𝓝 0, E t = 1 := by
        have hcont : Continuous E := (NormedSpace.contDiff_exp (𝕂 := ℂ) (k := ⊤)).continuous.comp
          ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
        have h1c : Continuous fun _ : ℝ ↦ (1 : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ) :=
          continuous_const
        have htend : Tendsto (fun t : ℝ ↦ ‖E t - 1‖) (𝓝 0) (𝓝 0) := by
          simpa [show E 0 - 1 = 0 by simp [E]] using (hcont.sub h1c).norm.tendsto 0
        filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with t ht
        obtain ⟨φ_t, hφ_t⟩ := eq_comp_of_linearIsometryEquiv_of_map_one
          (hT₀_herm.exp_linearIsometryEquiv t) (hU_one t)
        have hφ_id : φ_t = IsometryEquiv.refl X := by
          by_contra hne
          have h1 := one_le_norm_sub_id_of_isometry_ne_id (U :=
            (hT₀_herm.exp_linearIsometryEquiv t : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ))
            (fun f y ↦ by simpa using hφ_t f y) hne
          rw [hT₀_herm.coe_exp_linearIsometryEquiv t, ← ContinuousLinearMap.one_def] at h1
          linarith
        ext f y; have hy := hφ_t f y; rwa [hT₀_herm.exp_linearIsometryEquiv_apply, hφ_id] at hy
      have hderiv_const : HasDerivAt E 0 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ))
          |>.congr_of_eventuallyEq hU_near
      have hderiv_exp : HasDerivAt E (Complex.I • T₀) 0 := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (t • (Complex.I • T₀))) = E := by
          ext t : 1
          change NormedSpace.exp (t • (Complex.I • T₀)) =
            NormedSpace.exp ((Complex.I * (t : ℂ)) • T₀)
          congr 1; rw [← algebraMap_smul ℂ t (Complex.I • T₀), smul_smul, mul_comm]; simp
        simpa [heq] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • T₀) (0 : ℝ)
      have hT₀ : T₀ = 0 := by
        simpa [smul_smul] using congrArg ((-Complex.I) • ·) (hderiv_exp.unique hderiv_const)
      exact ⟨c, sub_eq_zero.mp hT₀⟩
  · rintro ⟨c, rfl⟩; exact isHermitianOperator_real_smul_id c

end HermitianOperators

/-! ### Concrete Witnesses on `LipschitzSum Bool ℂ` -/

section Witnesses

@[instance_reducible]
private noncomputable def discreteBoolMetric : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ by simp) (fun a b ↦ by cases a <;> cases b <;> simp)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun _ ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦
      (by by_contra hne; simp [hne] at hy; linarith : x = y) ▸ hx⟩,
      fun _ ↦ isOpen_discrete _⟩)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

private lemma discreteBool_isLipschitz (g : Bool → ℂ) :
    let _ := discreteBoolMetric; Metric.IsLipschitz g := by
  let _ := discreteBoolMetric
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖g true - g false‖, norm_nonneg _, fun a b ↦ ?_⟩
  have htf : dist true false = (1 : ℝ) := rfl
  have hft : dist false true = (1 : ℝ) := rfl
  cases a <;> cases b <;> simp [dist_eq_norm, norm_sub_rev, htf, hft]

/-- Positive Hermitian witness on `LipschitzSum Bool ℂ`: `(2 : ℂ) • id` is Hermitian. -/
theorem isHermitianOperator_two_smul_id_bool (m : MetricSpace Bool) :
    let _ := m
    NormedSpace.IsHermitianOperator ((2 : ℂ) • ContinuousLinearMap.id ℂ (LipschitzSum Bool ℂ)) :=
  by intro _; exact (isHermitianOperator_iff_exists_real_smul_id _).mpr ⟨2, by simp⟩

/-- Negative scalar-multiple witness on `LipschitzSum Bool ℂ`: `Complex.I • id` is not
Hermitian. -/
theorem not_isHermitianOperator_I_smul_id_bool (m : MetricSpace Bool) :
    let _ := m
    ¬ NormedSpace.IsHermitianOperator
      (Complex.I • ContinuousLinearMap.id ℂ (LipschitzSum Bool ℂ)) := by
  intro _ h; obtain ⟨c, hc⟩ := (isHermitianOperator_iff_exists_real_smul_id _).mp h
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun hc 1) true
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_apply, one_apply,
    smul_eq_mul, mul_one] at h1
  simpa using congrArg Complex.im h1

/-- Concrete witness separating `LipschitzSum Bool ℂ` from `C(Bool, ℂ)`: multiplication by the
real-valued sign function `true ↦ 1`, `false ↦ -1` is not Hermitian under the sum norm. -/
theorem exists_nonHermitian_realMul_bool :
    ∃ (m : MetricSpace Bool), let _ := m
      ∃ g : LipschitzSum Bool ℂ, (∀ b : Bool, (g b).im = 0) ∧
        ¬ NormedSpace.IsHermitianOperator (mulLeftCLM (𝕜 := ℂ) g) := by
  refine ⟨discreteBoolMetric, ?_⟩; let _ := discreteBoolMetric
  let g : LipschitzSum Bool ℂ :=
    ofIsLipschitz (fun b : Bool ↦ if b then (1 : ℂ) else -1) (discreteBool_isLipschitz _)
  refine ⟨g, fun b ↦ by cases b <;> simp [g], ?_⟩
  rw [isHermitianOperator_iff_exists_real_smul_id]; rintro ⟨c, hc⟩
  have ht := DFunLike.congr_fun (DFunLike.congr_fun hc 1) true
  have hf := DFunLike.congr_fun (DFunLike.congr_fun hc 1) false
  simp only [mulLeftCLM_apply, one_apply, mul_one, _root_.smul_apply,
    ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, g, ofIsLipschitz_apply, ite_true,
    Bool.false_eq_true, ite_false] at ht hf
  exact absurd (ht.trans hf.symm) (by norm_num)

/-- Concrete witness for unital linear isometries on `LipschitzSum Bool ℂ`: the coordinate swap
`b ↦ !b` induces a unital surjective `ℂ`-linear isometry `P ≠ id` that is not Hermitian. -/
theorem exists_nonHermitian_unital_isometry_bool :
    ∃ (m : MetricSpace Bool), let _ := m
      ∃ P : LipschitzSum Bool ℂ ≃ₗᵢ[ℂ] LipschitzSum Bool ℂ, P 1 = 1 ∧
        P.toLinearIsometry.toContinuousLinearMap ≠
          ContinuousLinearMap.id ℂ (LipschitzSum Bool ℂ) ∧
        ¬ NormedSpace.IsHermitianOperator P.toLinearIsometry.toContinuousLinearMap := by
  refine ⟨discreteBoolMetric, ?_⟩; let _ := discreteBoolMetric
  let flip : LipschitzSum Bool ℂ → LipschitzSum Bool ℂ := fun f ↦
    ofIsLipschitz (fun b : Bool ↦ f (!b)) (discreteBool_isLipschitz _)
  have hflip_le : ∀ f, ‖flip f‖ ≤ ‖f‖ := fun f ↦ by
    rw [norm_def, norm_def]
    exact add_le_add
      ((supNorm_le_iff _ f.supNorm_nonneg).mpr fun b ↦ f.norm_apply_le_supNorm (!b))
      ((lipConst_le_iff _ f.lipConst_nonneg).mpr fun a b ↦ by
        rw [← show dist (!a) (!b) = dist a b by cases a <;> cases b <;> rfl]
        exact f.dist_apply_le_lipConst_mul_dist (!a) (!b))
  have hflip2 : ∀ f, flip (flip f) = f := fun f ↦ by ext b; simp [flip]
  let P : LipschitzSum Bool ℂ ≃ₗᵢ[ℂ] LipschitzSum Bool ℂ :=
    { toFun := flip, invFun := flip, left_inv := hflip2, right_inv := hflip2,
      map_add' := fun _ _ ↦ by ext b; dsimp only [flip]; simp
      map_smul' := fun _ _ ↦ by ext b; dsimp only [flip]; simp
      norm_map' := fun f ↦
        le_antisymm (hflip_le f) (by simpa [hflip2 f] using hflip_le (flip f)) }
  have hP1 : P 1 = 1 := by ext b; simp [P, flip]
  have hP_ne : P.toLinearIsometry.toContinuousLinearMap ≠
      ContinuousLinearMap.id ℂ (LipschitzSum Bool ℂ) := fun h ↦ by
    let e : LipschitzSum Bool ℂ :=
      ofIsLipschitz (fun b : Bool ↦ if b then (1 : ℂ) else 0) (discreteBool_isLipschitz _)
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun h e) false
    change flip e false = e false at h0; simp [flip, e] at h0
  refine ⟨P, hP1, hP_ne, ?_⟩
  rw [isHermitianOperator_iff_exists_real_smul_id]; rintro ⟨c, hc⟩
  have h1 : P 1 = (c : ℂ) • (1 : LipschitzSum Bool ℂ) := DFunLike.congr_fun hc 1
  rw [hP1] at h1
  have hc1 : (c : ℂ) = 1 := by simpa using (DFunLike.congr_fun h1 true).symm
  rw [hc1, one_smul] at hc; exact hP_ne hc

end Witnesses

end LipschitzSum

end PaperLib
