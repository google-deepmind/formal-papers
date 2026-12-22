/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.Normed.Ring.Completion
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization

/-!
# Enveloping $C^*$-Completions and Integer Crossed Products

Provides matrix-unit lifting out of `CompactStabilization A`, a universe-preserving universal
enveloping $C^*$-completion `EnvelopingCStar R B hB` defined via the supremum over bounded
$C^*$-seminorms, integer iterates `autPow α n` of a $\ast$-automorphism, and the full integer
crossed product `IntCrossedProduct A α` ($A \rtimes_\alpha \mathbb{Z}$) with its universal
property and functoriality.

## Main declarations

- Matrix-unit lifting out of compact stabilization: `CompactStabilization.liftFinMatOfSingle`,
  `CompactStabilization.liftOfSingle`, `CompactStabilization.liftOfSingle_single`.
- Bounded $C^*$-seminorms and universe-preserving enveloping $C^*$-completion:
  `BoundedCStarSeminorm`, `univSeminorm`, `EnvelopingPre`, `EnvelopingCStar`,
  `EnvelopingCStar.of`, `EnvelopingCStar.denseRange_of`, `EnvelopingCStar.hom_ext`,
  `EnvelopingCStar.nonUnitalHom_ext`, `EnvelopingCStar.lift`, `EnvelopingCStar.lift_of`,
  `EnvelopingCStar.nontrivial_of_hom`.
- Integer powers of a $\ast$-automorphism: `autNatPow`, `autPow`, `autPow_add`, `autPow_equi`.
- Twisted Laurent polynomials and full integer crossed product $A \rtimes_\alpha \mathbb{Z}$:
  `CrossedPoly`, `CrossedPoly.single`, `CrossedPoly.l1Bound`, `CrossedPoly.liftAlg`,
  `IntCrossedProduct`, `IntCrossedProduct.ofA`, `IntCrossedProduct.unitaryU`,
  `IntCrossedProduct.lift`, `IntCrossedProduct.hom_ext`, `IntCrossedProduct.map`,
  `IntCrossedProduct.map_id`, `IntCrossedProduct.map_comp`, `IntCrossedProduct.nontrivial_refl`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra

namespace CStarAlgebra

/-! ### Matrix-Unit Lifting out of `CompactStabilization` -/

namespace CompactStabilization

/-- Construct a non-unital $\ast$-homomorphism out of `FinMat A` from its action on matrix units. -/
def liftFinMatOfSingle {A D : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra D] (f : ℕ → ℕ → A → D)
    (hadd : ∀ i j a b, f i j (a + b) = f i j a + f i j b)
    (hsmul : ∀ i j (c : ℂ) a, f i j (c • a) = c • f i j a)
    (hmul : ∀ i j k l a b, f i j a * f k l b = if j = k then f i l (a * b) else 0)
    (hstar : ∀ i j a, star (f i j a) = f j i (star a)) :
    FinMat A →⋆ₙₐ[ℂ] D := by
  have hzero : ∀ i j, f i j 0 = 0 := fun i j ↦ by
    have h := hsmul i j 0 0
    simpa only [zero_smul] using h
  let φ : FinMat A → D := fun X ↦ X.toFinsupp.sum fun p a ↦ f p.1 p.2 a
  have hφ_single : ∀ i j a, φ (FinMat.single i j a) = f i j a := fun i j a ↦ by
    change (Finsupp.single (i, j) a).sum (fun p b ↦ f p.1 p.2 b) = f i j a
    exact Finsupp.sum_single_index (hzero i j)
  have hφ_add : ∀ X Y : FinMat A, φ (X + Y) = φ X + φ Y := fun X Y ↦ by
    change (X.toFinsupp + Y.toFinsupp).sum (fun p a ↦ f p.1 p.2 a) = φ X + φ Y
    exact Finsupp.sum_add_index' (fun p ↦ hzero p.1 p.2) (fun p a b ↦ hadd p.1 p.2 a b)
  have hφ_zero : φ 0 = 0 := by
    change (0 : (ℕ × ℕ) →₀ A).sum (fun p a ↦ f p.1 p.2 a) = 0
    exact Finsupp.sum_zero_index
  have hφ_sum : ∀ (s : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → FinMat A),
      φ (∑ k ∈ s, g k) = ∑ k ∈ s, φ (g k) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hφ_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hφ_add, ih, Finset.sum_insert ha]
  refine
    { toFun := φ
      map_zero' := hφ_zero
      map_add' := hφ_add
      map_smul' := fun c X ↦ by
        conv_lhs => rw [FinMat.sum_single X, Finset.smul_sum]
        conv_rhs => rw [FinMat.sum_single X]
        rw [hφ_sum, hφ_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← FinMat.single_smul, hφ_single, hφ_single, hsmul]
        rfl
      map_mul' := fun X Y ↦ by
        conv_lhs => rw [FinMat.sum_single X, FinMat.sum_single Y]
        rw [Finset.sum_mul_sum, hφ_sum]
        conv_rhs => rw [FinMat.sum_single X, FinMat.sum_single Y]
        rw [hφ_sum, hφ_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hφ_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [FinMat.single_mul_single, hφ_single, hφ_single, hmul]
        split_ifs
        · exact hφ_single _ _ _
        · exact hφ_zero
      map_star' := fun X ↦ by
        conv_lhs => rw [FinMat.sum_single X]
        rw [star_sum, hφ_sum]
        conv_rhs => rw [FinMat.sum_single X]
        rw [hφ_sum, star_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [FinMat.star_single, hφ_single, hφ_single, hstar] }

/-- Universal extension out of `CompactStabilization A` specified on matrix units `single i j a`. -/
def liftOfSingle {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (f : ℕ → ℕ → A → D)
    (hadd : ∀ i j a b, f i j (a + b) = f i j a + f i j b)
    (hsmul : ∀ i j (c : ℂ) a, f i j (c • a) = c • f i j a)
    (hmul : ∀ i j k l a b, f i j a * f k l b = if j = k then f i l (a * b) else 0)
    (hstar : ∀ i j a, star (f i j a) = f j i (star a)) :
    CompactStabilization A →⋆ₙₐ[ℂ] D :=
  lift (liftFinMatOfSingle f hadd hsmul hmul hstar)

/-- Evaluation of `liftOfSingle` on a matrix unit `single A i j a`. -/
@[simp]
lemma liftOfSingle_single {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (f : ℕ → ℕ → A → D)
    (hadd : ∀ i j a b, f i j (a + b) = f i j a + f i j b)
    (hsmul : ∀ i j (c : ℂ) a, f i j (c • a) = c • f i j a)
    (hmul : ∀ i j k l a b, f i j a * f k l b = if j = k then f i l (a * b) else 0)
    (hstar : ∀ i j a, star (f i j a) = f j i (star a))
    (i j : ℕ) (a : A) :
    liftOfSingle f hadd hsmul hmul hstar (single A i j a) = f i j a := by
  have hzero : f i j 0 = 0 := by
    have h := hsmul i j 0 0
    simpa only [zero_smul] using h
  rw [liftOfSingle, single, lift_ofFinMat]
  change (Finsupp.single (i, j) a).sum (fun p b ↦ f p.1 p.2 b) = f i j a
  exact Finsupp.sum_single_index hzero

end CompactStabilization

/-! ### Universe-Preserving Enveloping $C^*$-Completion -/

section Enveloping

universe u w

/-- A $C^*$-seminorm on a unital complex $\ast$-algebra `R` bounded pointwise by `B`. -/
structure BoundedCStarSeminorm (R : Type u) [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (B : R → ℝ) where
  /-- Underlying real-valued seminorm function. -/
  toFun : R → ℝ
  /-- Vanishes at zero. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity. -/
  add_le' : ∀ x y, toFun (x + y) ≤ toFun x + toFun y
  /-- Absolute homogeneity. -/
  smul_eq' : ∀ (c : ℂ) (x : R), toFun (c • x) = ‖c‖ * toFun x
  /-- Submultiplicativity. -/
  mul_le' : ∀ x y, toFun (x * y) ≤ toFun x * toFun y
  /-- Star invariance. -/
  star_eq' : ∀ x, toFun (star x) = toFun x
  /-- The $C^*$-identity. -/
  star_mul_self' : ∀ x, toFun (star x * x) = toFun x * toFun x
  /-- Pointwise domination by `B`. -/
  le_bound' : ∀ x, toFun x ≤ B x

namespace BoundedCStarSeminorm

variable {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {B : R → ℝ}

/-- Every bounded $C^*$-seminorm takes nonnegative values. -/
lemma nonneg (p : BoundedCStarSeminorm R B) (x : R) : 0 ≤ p.toFun x := by
  have hneg : p.toFun (-x) = p.toFun x := by
    have h := p.smul_eq' (-1 : ℂ) x
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h
  have h0 : 0 ≤ p.toFun x + p.toFun (-x) := by
    have h := p.add_le' x (-x)
    simpa only [add_neg_cancel, p.map_zero'] using h
  linarith

/-- The zero $C^*$-seminorm, valid whenever `B` is pointwise nonnegative. -/
def zero (hB : ∀ x, 0 ≤ B x) : BoundedCStarSeminorm R B where
  toFun _ := 0
  map_zero' := rfl
  add_le' _ _ := by norm_num
  smul_eq' _ _ := by simp
  mul_le' _ _ := by norm_num
  star_eq' _ := rfl
  star_mul_self' _ := by norm_num
  le_bound' := hB

/-- Pullback $C^*$-seminorm induced by a unital $\ast$-homomorphism into any $C^*$-algebra. -/
def ofStarAlgHom {D : Type w} [CStarAlgebra D]
    (φ : R →⋆ₐ[ℂ] D) (hφ : ∀ x, ‖φ x‖ ≤ B x) : BoundedCStarSeminorm R B where
  toFun x := ‖φ x‖
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
  smul_eq' c x := by rw [map_smul, norm_smul]
  mul_le' x y := by rw [map_mul]; exact norm_mul_le _ _
  star_eq' x := by rw [map_star, norm_star]
  star_mul_self' x := by rw [map_mul, map_star, CStarRing.norm_star_mul_self]
  le_bound' := hφ

end BoundedCStarSeminorm

/-- The universal $C^*$-seminorm on `R` bounded by `B`. -/
def univSeminorm (R : Type u) [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (B : R → ℝ) (x : R) : ℝ :=
  sSup {r : ℝ | ∃ p : BoundedCStarSeminorm R B, p.toFun x = r}

section UnivSeminormProps

variable {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {B : R → ℝ}

/-- The set of seminorm values at `x` is bounded above by `B x`. -/
lemma univSeminorm_bddAbove (x : R) :
    BddAbove {r : ℝ | ∃ p : BoundedCStarSeminorm R B, p.toFun x = r} :=
  ⟨B x, fun _ ⟨p, hp⟩ ↦ hp ▸ p.le_bound' x⟩

/-- The set of seminorm values at `x` is nonempty when `B` is pointwise nonnegative. -/
lemma univSeminorm_nonempty (hB : ∀ x, 0 ≤ B x) (x : R) :
    {r : ℝ | ∃ p : BoundedCStarSeminorm R B, p.toFun x = r}.Nonempty :=
  ⟨0, BoundedCStarSeminorm.zero hB, rfl⟩

/-- Every `B`-bounded $C^*$-seminorm is dominated pointwise by `univSeminorm R B`. -/
lemma le_univSeminorm (p : BoundedCStarSeminorm R B) (x : R) :
    p.toFun x ≤ univSeminorm R B x :=
  le_csSup (univSeminorm_bddAbove x) ⟨p, rfl⟩

/-- The universal $C^*$-seminorm is pointwise nonnegative. -/
lemma univSeminorm_nonneg (hB : ∀ x, 0 ≤ B x) (x : R) : 0 ≤ univSeminorm R B x :=
  le_trans (BoundedCStarSeminorm.zero hB |>.nonneg x)
    (le_univSeminorm (BoundedCStarSeminorm.zero hB) x)

/-- Upper bound characterization for `univSeminorm R B x` as a supremum over bounded seminorms. -/
lemma univSeminorm_le_iff (hB : ∀ x, 0 ≤ B x) {x : R} {M : ℝ} :
    univSeminorm R B x ≤ M ↔ ∀ p : BoundedCStarSeminorm R B, p.toFun x ≤ M :=
  ⟨fun h p ↦ le_trans (le_univSeminorm p x) h,
   fun h ↦ csSup_le (univSeminorm_nonempty hB x) fun _ ⟨p, hp⟩ ↦ hp ▸ h p⟩

/-- The universal $C^*$-seminorm vanishes at `0`. -/
lemma univSeminorm_zero (hB : ∀ x, 0 ≤ B x) : univSeminorm R B 0 = 0 :=
  le_antisymm ((univSeminorm_le_iff hB).mpr fun p ↦ le_of_eq p.map_zero')
    (univSeminorm_nonneg hB 0)

/-- Subadditivity of `univSeminorm R B`. -/
lemma univSeminorm_add_le (hB : ∀ x, 0 ≤ B x) (x y : R) :
    univSeminorm R B (x + y) ≤ univSeminorm R B x + univSeminorm R B y :=
  (univSeminorm_le_iff hB).mpr fun p ↦
    (p.add_le' x y).trans (add_le_add (le_univSeminorm p x) (le_univSeminorm p y))

/-- Symmetry under negation for `univSeminorm R B`. -/
lemma univSeminorm_neg (x : R) :
    univSeminorm R B (-x) = univSeminorm R B x := by
  have hneg : ∀ p : BoundedCStarSeminorm R B, p.toFun (-x) = p.toFun x := fun p ↦ by
    have h := p.smul_eq' (-1 : ℂ) x
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h
  simp only [univSeminorm, hneg]

/-- Absolute homogeneity of `univSeminorm R B`. -/
lemma univSeminorm_smul (hB : ∀ x, 0 ≤ B x) (c : ℂ) (x : R) :
    univSeminorm R B (c • x) = ‖c‖ * univSeminorm R B x := by
  by_cases hc : c = 0
  · subst hc; simp [univSeminorm_zero hB]
  · refine le_antisymm ?_ ?_
    · exact (univSeminorm_le_iff hB).mpr fun p ↦ by
        rw [p.smul_eq']
        exact mul_le_mul_of_nonneg_left (le_univSeminorm p x) (norm_nonneg c)
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine (univSeminorm_le_iff hB).mpr fun p ↦ ?_
      rw [le_div_iff₀' hcpos, ← p.smul_eq' c x]
      exact le_univSeminorm p (c • x)

/-- Submultiplicativity of `univSeminorm R B`. -/
lemma univSeminorm_mul_le (hB : ∀ x, 0 ≤ B x) (x y : R) :
    univSeminorm R B (x * y) ≤ univSeminorm R B x * univSeminorm R B y :=
  (univSeminorm_le_iff hB).mpr fun p ↦
    (p.mul_le' x y).trans
      (mul_le_mul (le_univSeminorm p x) (le_univSeminorm p y)
        (p.nonneg y) (univSeminorm_nonneg hB x))

/-- Star invariance of `univSeminorm R B`. -/
lemma univSeminorm_star (x : R) : univSeminorm R B (star x) = univSeminorm R B x := by
  simp only [univSeminorm, BoundedCStarSeminorm.star_eq']

/-- The $C^*$-inequality
`univSeminorm R B x * univSeminorm R B x ≤ univSeminorm R B (star x * x)`. -/
lemma univSeminorm_star_mul_self (hB : ∀ x, 0 ≤ B x) (x : R) :
    univSeminorm R B x * univSeminorm R B x ≤ univSeminorm R B (star x * x) := by
  have hsqrt : univSeminorm R B x ≤ Real.sqrt (univSeminorm R B (star x * x)) := by
    refine (univSeminorm_le_iff hB).mpr fun p ↦ ?_
    have hsq : p.toFun x * p.toFun x ≤ univSeminorm R B (star x * x) := by
      rw [← p.star_mul_self' x]; exact le_univSeminorm p (star x * x)
    rw [← Real.sqrt_mul_self (p.nonneg x)]
    exact Real.sqrt_le_sqrt hsq
  calc univSeminorm R B x * univSeminorm R B x
      ≤ Real.sqrt (univSeminorm R B (star x * x)) *
          Real.sqrt (univSeminorm R B (star x * x)) :=
        mul_self_le_mul_self (univSeminorm_nonneg hB x) hsqrt
    _ = univSeminorm R B (star x * x) :=
        Real.mul_self_sqrt (univSeminorm_nonneg hB (star x * x))

end UnivSeminormProps

/-- Type synonym of `R` equipped with the universal $C^*$-seminorm bounded by `B`. -/
def EnvelopingPre (R : Type u) (_B : R → ℝ) (_hB : ∀ x, 0 ≤ _B x) : Type u := R

namespace EnvelopingPre

variable {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  {B : R → ℝ} {hB : ∀ x, 0 ≤ B x}

/-- Map from `R` into `EnvelopingPre R B hB`. -/
def toPre : R ≃ EnvelopingPre R B hB := Equiv.refl R

/-- Underlying element of `R`. -/
def ofPre : EnvelopingPre R B hB ≃ R := Equiv.refl R

/-- Ring structure on `EnvelopingPre R B hB` transported from `R`. -/
instance instRing : Ring (EnvelopingPre R B hB) := inferInstanceAs (Ring R)

/-- $\ast$-ring structure on `EnvelopingPre R B hB` transported from `R`. -/
instance instStarRing : StarRing (EnvelopingPre R B hB) := inferInstanceAs (StarRing R)

/-- Complex module structure on `EnvelopingPre R B hB` transported from `R`. -/
instance instModule : Module ℂ (EnvelopingPre R B hB) := inferInstanceAs (Module ℂ R)

/-- Complex algebra structure on `EnvelopingPre R B hB` transported from `R`. -/
instance instAlgebra : Algebra ℂ (EnvelopingPre R B hB) := inferInstanceAs (Algebra ℂ R)

/-- Complex $\ast$-module structure on `EnvelopingPre R B hB` transported from `R`. -/
instance instStarModule : StarModule ℂ (EnvelopingPre R B hB) := inferInstanceAs (StarModule ℂ R)

/-- Additive group seminorm given by `univSeminorm`. -/
def addGroupSeminorm : AddGroupSeminorm (EnvelopingPre R B hB) where
  toFun x := univSeminorm R B (ofPre x)
  map_zero' := univSeminorm_zero hB
  add_le' x y := univSeminorm_add_le hB (ofPre x) (ofPre y)
  neg' x := univSeminorm_neg (B := B) (ofPre x)

/-- Seminormed additive commutative group structure on `EnvelopingPre R B hB` induced by
`univSeminorm`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (EnvelopingPre R B hB) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (EnvelopingPre R B hB) _ addGroupSeminorm

/-- Definitional characterization of the seminorm on `EnvelopingPre R B hB`. -/
lemma norm_def (x : EnvelopingPre R B hB) : ‖x‖ = univSeminorm R B (ofPre x) := rfl

/-- Seminormed ring structure on `EnvelopingPre R B hB` from submultiplicativity of
`univSeminorm`. -/
instance instSeminormedRing : SeminormedRing (EnvelopingPre R B hB) where
  __ : SeminormedAddCommGroup (EnvelopingPre R B hB) := inferInstance
  __ : Ring (EnvelopingPre R B hB) := inferInstance
  norm_mul_le x y := univSeminorm_mul_le hB (ofPre x) (ofPre y)

/-- Complex normed space structure on `EnvelopingPre R B hB`. -/
instance instNormedSpace : NormedSpace ℂ (EnvelopingPre R B hB) where
  __ : Module ℂ (EnvelopingPre R B hB) := inferInstance
  norm_smul_le c x := (univSeminorm_smul hB c (ofPre x)).le

/-- Uniform continuity of scalar multiplication by constants on `EnvelopingPre R B hB`. -/
instance instUniformContinuousConstSMul : UniformContinuousConstSMul ℂ (EnvelopingPre R B hB) where
  uniformContinuous_const_smul c := by
    have hlip : LipschitzWith ‖c‖₊ (fun x : EnvelopingPre R B hB ↦ c • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_def, norm_def]
        exact (univSeminorm_smul hB c (ofPre (x - y))).le
    exact hlip.uniformContinuous

/-- Normed star group structure on `EnvelopingPre R B hB`. -/
instance instNormedStarGroup : NormedStarGroup (EnvelopingPre R B hB) where
  norm_star_le x := (univSeminorm_star (B := B) (ofPre x)).le

end EnvelopingPre

/-- The universal enveloping $C^*$-algebra of a unital $\ast$-algebra `R` with bounding
function `B`. Lives in the same universe `u` as `R`. -/
abbrev EnvelopingCStar (R : Type u) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (B : R → ℝ) (hB : ∀ x, 0 ≤ B x) : Type u :=
  UniformSpace.Completion (EnvelopingPre R B hB)

namespace EnvelopingCStar

variable {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  {B : R → ℝ} {hB : ∀ x, 0 ≤ B x}

/-- Normed complex algebra structure on the completion `EnvelopingCStar R B hB`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (UniformSpace.Completion (EnvelopingPre R B hB)) where
  __ : Algebra ℂ (UniformSpace.Completion (EnvelopingPre R B hB)) := inferInstance
  norm_smul_le := norm_smul_le

/-- $C^*$-ring structure on the completion `EnvelopingCStar R B hB`. -/
instance instCStarRing : CStarRing (UniformSpace.Completion (EnvelopingPre R B hB)) :=
  UniformSpace.Completion.cstarRing fun x ↦ univSeminorm_star_mul_self hB (EnvelopingPre.ofPre x)

/-- Unital complex $C^*$-algebra structure on the completion `EnvelopingCStar R B hB`. -/
instance instCStarAlgebra : CStarAlgebra (UniformSpace.Completion (EnvelopingPre R B hB)) where

/-- Canonical unital $\ast$-homomorphism `R →⋆ₐ[ℂ] EnvelopingCStar R B hB`. -/
def of : R →⋆ₐ[ℂ] EnvelopingCStar R B hB where
  toFun x :=
    ((EnvelopingPre.toPre (B := B) (hB := hB) x : EnvelopingPre R B hB) :
      UniformSpace.Completion (EnvelopingPre R B hB))
  map_one' := UniformSpace.Completion.coe_one (α := EnvelopingPre R B hB)
  map_mul' _ _ := UniformSpace.Completion.coe_mul _ _
  map_zero' := UniformSpace.Completion.coe_zero (α := EnvelopingPre R B hB)
  map_add' _ _ := UniformSpace.Completion.coe_add _ _
  commutes' c := by
    change ((algebraMap ℂ (EnvelopingPre R B hB) c : EnvelopingPre R B hB) :
      UniformSpace.Completion (EnvelopingPre R B hB)) = _
    rw [Algebra.algebraMap_eq_smul_one, UniformSpace.Completion.coe_smul,
      UniformSpace.Completion.coe_one, Algebra.algebraMap_eq_smul_one]
  map_star' _ := UniformSpace.Completion.coe_star _

/-- The canonical homomorphism `of : R →⋆ₐ[ℂ] EnvelopingCStar R B hB` has dense range. -/
lemma denseRange_of : DenseRange (of (R := R) (B := B) (hB := hB)) :=
  UniformSpace.Completion.denseRange_coe (α := EnvelopingPre R B hB)

/-- Unital $\ast$-homomorphisms out of `EnvelopingCStar R B hB` are uniquely determined on the
image of `of`. -/
lemma hom_ext {D : Type w} [CStarAlgebra D]
    {φ ψ : EnvelopingCStar R B hB →⋆ₐ[ℂ] D} (h : ∀ x : R, φ (of x) = ψ (of x)) :
    φ = ψ := by
  refine StarAlgHom.ext fun z ↦ ?_
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous φ) (map_continuous ψ)
  | ih x => exact h (EnvelopingPre.ofPre x)

/-- Non-unital $\ast$-homomorphisms out of `EnvelopingCStar R B hB` are uniquely determined on the
image of `of`. -/
lemma nonUnitalHom_ext {D : Type w} [NonUnitalCStarAlgebra D]
    {φ ψ : EnvelopingCStar R B hB →⋆ₙₐ[ℂ] D} (h : ∀ x : R, φ (of x) = ψ (of x)) :
    φ = ψ := by
  refine NonUnitalStarAlgHom.ext fun z ↦ ?_
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous φ) (map_continuous ψ)
  | ih x => exact h (EnvelopingPre.ofPre x)

/-- Universal property of `EnvelopingCStar`: any unital $\ast$-homomorphism `φ : R →⋆ₐ[ℂ] D`
bounded by `B` into a $C^*$-algebra `D` in any universe extends uniquely to `EnvelopingCStar`. -/
def lift {D : Type w} [CStarAlgebra D]
    (φ : R →⋆ₐ[ℂ] D) (hφ : ∀ x, ‖φ x‖ ≤ B x) :
    EnvelopingCStar R B hB →⋆ₐ[ℂ] D := by
  let p : BoundedCStarSeminorm R B := BoundedCStarSeminorm.ofStarAlgHom φ hφ
  let φ' : EnvelopingPre R B hB → D := fun x ↦ φ (EnvelopingPre.ofPre x)
  have hlip : LipschitzWith 1 φ' := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖φ (EnvelopingPre.ofPre x) - φ (EnvelopingPre.ofPre y)‖ ≤
      univSeminorm R B (EnvelopingPre.ofPre (x - y))
    rw [← map_sub]
    exact le_univSeminorm p (EnvelopingPre.ofPre (x - y))
  have huc : UniformContinuous φ' := hlip.uniformContinuous
  refine
    { toFun := UniformSpace.Completion.extension φ'
      map_one' := by
        change UniformSpace.Completion.extension φ'
          ((1 : EnvelopingPre R B hB) : UniformSpace.Completion (EnvelopingPre R B hB)) = 1
        rw [UniformSpace.Completion.extension_coe huc]
        exact map_one φ
      map_zero' := by
        change UniformSpace.Completion.extension φ'
          ((0 : EnvelopingPre R B hB) : UniformSpace.Completion (EnvelopingPre R B hB)) = 0
        rw [UniformSpace.Completion.extension_coe huc]
        exact map_zero φ
      map_add' := fun x y ↦ by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_add)
            ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
              (UniformSpace.Completion.continuous_extension.comp continuous_snd))
        | ih a b =>
          rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc]
          exact map_add φ _ _
      map_mul' := fun x y ↦ by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_mul)
            ((UniformSpace.Completion.continuous_extension.comp continuous_fst).mul
              (UniformSpace.Completion.continuous_extension.comp continuous_snd))
        | ih a b =>
          rw [← UniformSpace.Completion.coe_mul, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc]
          exact map_mul φ _ _
      commutes' := fun c ↦ by
        change UniformSpace.Completion.extension φ'
          (algebraMap ℂ (UniformSpace.Completion (EnvelopingPre R B hB)) c) = algebraMap ℂ D c
        rw [Algebra.algebraMap_eq_smul_one, ← UniformSpace.Completion.coe_one,
          ← UniformSpace.Completion.coe_smul, UniformSpace.Completion.extension_coe huc]
        change φ (c • 1) = algebraMap ℂ D c
        rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun x ↦ by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_star)
            (continuous_star.comp UniformSpace.Completion.continuous_extension)
        | ih a =>
          rw [← UniformSpace.Completion.coe_star, UniformSpace.Completion.extension_coe huc,
            UniformSpace.Completion.extension_coe huc]
          exact map_star φ _ }

/-- The universal lift `lift φ hφ` agrees with `φ` on the canonical image `of x`. -/
@[simp]
lemma lift_of {D : Type w} [CStarAlgebra D]
    (φ : R →⋆ₐ[ℂ] D) (hφ : ∀ x, ‖φ x‖ ≤ B x) (x : R) :
    lift (hB := hB) φ hφ (of x) = φ x := by
  let p : BoundedCStarSeminorm R B := BoundedCStarSeminorm.ofStarAlgHom φ hφ
  let φ' : EnvelopingPre R B hB → D := fun y ↦ φ (EnvelopingPre.ofPre y)
  have hlip : LipschitzWith 1 φ' := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖φ (EnvelopingPre.ofPre a) - φ (EnvelopingPre.ofPre b)‖ ≤
      univSeminorm R B (EnvelopingPre.ofPre (a - b))
    rw [← map_sub]
    exact le_univSeminorm p (EnvelopingPre.ofPre (a - b))
  exact UniformSpace.Completion.extension_coe hlip.uniformContinuous (EnvelopingPre.toPre x)

/-- If `R` admits a `B`-bounded unital $\ast$-homomorphism into a nontrivial $C^*$-algebra `D`,
then `EnvelopingCStar R B hB` is nontrivial. -/
lemma nontrivial_of_hom {D : Type w} [CStarAlgebra D] [Nontrivial D]
    (φ : R →⋆ₐ[ℂ] D) (hφ : ∀ x, ‖φ x‖ ≤ B x) :
    Nontrivial (EnvelopingCStar R B hB) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h10 : (1 : D) = 0 := by
    have hlift := congrArg (lift (hB := hB) φ hφ) h
    simpa only [map_one, map_zero] using hlift
  exact one_ne_zero h10

end EnvelopingCStar

end Enveloping

/-! ### Integer Powers of a $\ast$-Automorphism -/

section AutPow

variable {A : Type*} [CStarAlgebra A]

/-- Natural-number iterate of a $\ast$-automorphism. -/
def autNatPow (α : A ≃⋆ₐ[ℂ] A) : ℕ → (A ≃⋆ₐ[ℂ] A)
  | 0 => StarAlgEquiv.refl ℂ A
  | n + 1 => α.trans (autNatPow α n)

/-- The zeroth natural-number iterate `autNatPow α 0` acts as the identity. -/
lemma autNatPow_zero (α : A ≃⋆ₐ[ℂ] A) (a : A) : autNatPow α 0 a = a := rfl

/-- Right-recursion formula for `autNatPow α (n + 1)`. -/
lemma autNatPow_succ (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) (a : A) :
    autNatPow α (n + 1) a = autNatPow α n (α a) := rfl

/-- Left-recursion formula for `autNatPow α (n + 1)`. -/
lemma autNatPow_succ' (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) (a : A) :
    autNatPow α (n + 1) a = α (autNatPow α n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [autNatPow_succ, ih (α a), ← autNatPow_succ]

/-- Additivity law $\alpha^{m + n}(a) = \alpha^m(\alpha^n(a))$ for natural-number iterates. -/
lemma autNatPow_add (α : A ≃⋆ₐ[ℂ] A) (m n : ℕ) (a : A) :
    autNatPow α (m + n) a = autNatPow α m (autNatPow α n a) := by
  induction m generalizing a with
  | zero => simp [autNatPow_zero]
  | succ m ih => rw [Nat.succ_add, autNatPow_succ', ih, ← autNatPow_succ']

/-- Cancellation law $\alpha^n(\alpha^{-n}(a)) = a$ for natural-number iterates. -/
lemma autNatPow_symm_cancel (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) (a : A) :
    autNatPow α n (autNatPow α.symm n a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [autNatPow_succ, autNatPow_succ', α.apply_symm_apply, ih]

/-- Cancellation law $\alpha^{-n}(\alpha^n(a)) = a$ for natural-number iterates. -/
lemma autNatPow_symm_cancel' (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) (a : A) :
    autNatPow α.symm n (autNatPow α n a) = a := by
  have h := autNatPow_symm_cancel α.symm n a
  simpa only [StarAlgEquiv.symm_symm] using h

/-- Integer iterate $\alpha^n$ of a $\ast$-automorphism `α : A ≃⋆ₐ[ℂ] A`. -/
def autPow (α : A ≃⋆ₐ[ℂ] A) : ℤ → (A ≃⋆ₐ[ℂ] A)
  | Int.ofNat n => autNatPow α n
  | Int.negSucc n => autNatPow α.symm (n + 1)

/-- The zeroth integer iterate `autPow α 0` is the identity automorphism. -/
@[simp]
lemma autPow_zero (α : A ≃⋆ₐ[ℂ] A) : autPow α 0 = StarAlgEquiv.refl ℂ A := rfl

/-- The first integer iterate `autPow α 1` acts as `α`. -/
@[simp]
lemma autPow_one (α : A ≃⋆ₐ[ℂ] A) (a : A) : autPow α 1 a = α a := rfl

/-- The minus-one integer iterate `autPow α (-1)` acts as `α.symm`. -/
@[simp]
lemma autPow_neg_one (α : A ≃⋆ₐ[ℂ] A) (a : A) : autPow α (-1) a = α.symm a := rfl

/-- Step-up formula $\alpha^{n + 1}(a) = \alpha(\alpha^n(a))$ for integer iterates. -/
lemma autPow_add_one (α : A ≃⋆ₐ[ℂ] A) (n : ℤ) (a : A) :
    autPow α (n + 1) a = α (autPow α n a) := by
  cases n with
  | ofNat k => exact autNatPow_succ' α k a
  | negSucc k =>
    cases k with
    | zero =>
      change a = α (α.symm a)
      exact (α.apply_symm_apply a).symm
    | succ k =>
      have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [h]
      change autNatPow α.symm (k + 1) a = α (autNatPow α.symm (k + 2) a)
      rw [autNatPow_succ' α.symm (k + 1) a, α.apply_symm_apply]

/-- Step-down formula $\alpha^{n - 1}(a) = \alpha^{-1}(\alpha^n(a))$ for integer iterates. -/
lemma autPow_sub_one (α : A ≃⋆ₐ[ℂ] A) (n : ℤ) (a : A) :
    autPow α (n - 1) a = α.symm (autPow α n a) := by
  have h := congrArg α.symm (autPow_add_one α (n - 1) a)
  rw [sub_add_cancel, α.symm_apply_apply] at h
  exact h.symm

/-- Group-action law $\alpha^{m + n}(a) = \alpha^m(\alpha^n(a))$ for integer iterates. -/
lemma autPow_add (α : A ≃⋆ₐ[ℂ] A) (m n : ℤ) (a : A) :
    autPow α (m + n) a = autPow α m (autPow α n a) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + n = (k + n) + 1 by ring, autPow_add_one, ih, ← autPow_add_one]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 + n = (-k + n) - 1 by ring, autPow_sub_one, ih, ← autPow_sub_one]

/-- Left inverse identity $\alpha^{-n}(\alpha^n(a)) = a$ for integer iterates. -/
lemma autPow_neg_apply (α : A ≃⋆ₐ[ℂ] A) (n : ℤ) (a : A) :
    autPow α (-n) (autPow α n a) = a := by
  rw [← autPow_add, neg_add_cancel, autPow_zero]; rfl

/-- Right inverse identity $\alpha^n(\alpha^{-n}(a)) = a$ for integer iterates. -/
lemma autPow_apply_neg (α : A ≃⋆ₐ[ℂ] A) (n : ℤ) (a : A) :
    autPow α n (autPow α (-n) a) = a := by
  rw [← autPow_add, add_neg_cancel, autPow_zero]; rfl

/-- An equivariant unital $\ast$-homomorphism intertwines all integer powers of the
automorphisms. -/
lemma autPow_equi {B : Type*} [CStarAlgebra B] {α : A ≃⋆ₐ[ℂ] A} {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) (n : ℤ) (a : A) :
    f (autPow α n a) = autPow β n (f a) := by
  have hfsym : ∀ b, f (α.symm b) = β.symm (f b) := fun b ↦ by
    apply β.injective
    change β (f (α.symm b)) = β (β.symm (f b))
    rw [β.apply_symm_apply, ← hf, α.apply_symm_apply]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [autPow_add_one, autPow_add_one, hf, ih]
  | pred k ih => rw [autPow_sub_one, autPow_sub_one, hfsym, ih]

end AutPow

/-! ### Integer Crossed Product $A \rtimes_\alpha \mathbb{Z}$ -/

section IntCrossedProduct

universe u w

/-- Algebraic twisted Laurent polynomial $\ast$-algebra $\mathbb{Z} \to_0 A$ representing
formal sums $\sum_n \iota(f(n)) u^n$ with $u \iota(a) = \iota(\alpha(a)) u$. -/
structure CrossedPoly (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) : Type u where
  /-- Coefficient finitely supported function on `ℤ`. -/
  toFinsupp : ℤ →₀ A

namespace CrossedPoly

variable {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}

/-- Two twisted Laurent polynomials are equal iff their underlying coefficient functions agree. -/
@[ext]
lemma ext {f g : CrossedPoly A α} (h : f.toFinsupp = g.toFinsupp) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- Single monomial $\iota(a) u^n$. -/
def single (n : ℤ) (a : A) : CrossedPoly A α := ⟨Finsupp.single n a⟩

/-- Zero element of `CrossedPoly A α`. -/
instance instZero : Zero (CrossedPoly A α) := ⟨⟨0⟩⟩

/-- Pointwise addition on `CrossedPoly A α`. -/
instance instAdd : Add (CrossedPoly A α) := ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

/-- Pointwise negation on `CrossedPoly A α`. -/
instance instNeg : Neg (CrossedPoly A α) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

/-- Pointwise subtraction on `CrossedPoly A α`. -/
instance instSub : Sub (CrossedPoly A α) := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

/-- Pointwise complex scalar multiplication on `CrossedPoly A α`. -/
instance instSMul : SMul ℂ (CrossedPoly A α) := ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩

/-- Additive commutative group structure on `CrossedPoly A α` inherited from `ℤ →₀ A`. -/
instance instAddCommGroup : AddCommGroup (CrossedPoly A α) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `CrossedPoly A α` inherited from `ℤ →₀ A`. -/
instance instModule : Module ℂ (CrossedPoly A α) where
  one_smul _ := ext (one_smul ℂ _)
  mul_smul c d _ := ext (mul_smul c d _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c d _ := ext (add_smul c d _)
  zero_smul _ := ext (zero_smul ℂ _)

/-- A monomial with zero coefficient is zero. -/
lemma single_zero (n : ℤ) : single (α := α) n 0 = 0 := ext (Finsupp.single_zero _)

/-- Monomials of the same degree add in their coefficients. -/
lemma single_add (n : ℤ) (a b : A) :
    single (α := α) n (a + b) = single n a + single n b := ext (Finsupp.single_add _ _ _)

/-- Scalar multiplication acts on the coefficient of a monomial. -/
lemma single_smul (n : ℤ) (c : ℂ) (a : A) :
    single (α := α) n (c • a) = c • single n a := ext (Finsupp.smul_single c n a).symm

/-- Linear induction principle for `CrossedPoly A α` from `0`, monomials `single n a`, and
addition. -/
lemma induction_linear {p : CrossedPoly A α → Prop}
    (h0 : p 0) (hs : ∀ n a, p (single n a)) (hadd : ∀ f g, p f → p g → p (f + g))
    (f : CrossedPoly A α) : p f := by
  rcases f with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add n a g _ _ ih => exact hadd (single n a) ⟨g⟩ (hs n a) ih

/-- Multiplicative identity `single 0 1` of `CrossedPoly A α`. -/
instance instOne : One (CrossedPoly A α) := ⟨single 0 1⟩

/-- Twisted convolution product on `CrossedPoly A α` induced by `α`. -/
instance instMul : Mul (CrossedPoly A α) :=
  ⟨fun f g ↦
    ⟨f.toFinsupp.sum fun m a ↦ g.toFinsupp.sum fun n b ↦
      Finsupp.single (m + n) (a * autPow α m b)⟩⟩

/-- Twisted involution on `CrossedPoly A α` sending $\iota(a) u^m$ to
$\iota(\alpha^{-m}(a^*)) u^{-m}$. -/
instance instStar : Star (CrossedPoly A α) :=
  ⟨fun f ↦
    ⟨f.toFinsupp.sum fun m a ↦ Finsupp.single (-m) (autPow α (-m) (star a))⟩⟩

/-- Product of two monomials in `CrossedPoly A α`. -/
lemma single_mul_single (m n : ℤ) (a b : A) :
    single (α := α) m a * single n b = single (m + n) (a * autPow α m b) := by
  refine ext ?_
  change (Finsupp.single m a).sum (fun i x ↦ (Finsupp.single n b).sum fun j y ↦
    Finsupp.single (i + j) (x * autPow α i y)) = Finsupp.single (m + n) (a * autPow α m b)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Adjoint of a monomial in `CrossedPoly A α`. -/
lemma star_single (m : ℤ) (a : A) :
    star (single (α := α) m a) = single (-m) (autPow α (-m) (star a)) := by
  refine ext ?_
  change (Finsupp.single m a).sum (fun i x ↦ Finsupp.single (-i) (autPow α (-i) (star x))) = _
  rw [Finsupp.sum_single_index (by simp)]
  rfl

/-- Left distributivity for the twisted multiplication on `CrossedPoly A α`. -/
lemma left_distrib' (f g h : CrossedPoly A α) : f * (g + h) = f * g + f * h := by
  refine ext ?_
  change f.toFinsupp.sum (fun m a ↦ (g.toFinsupp + h.toFinsupp).sum fun n b ↦
    Finsupp.single (m + n) (a * autPow α m b)) = _
  have hinner : ∀ m a, (g.toFinsupp + h.toFinsupp).sum (fun n b ↦
      Finsupp.single (m + n) (a * autPow α m b)) =
      (g.toFinsupp.sum fun n b ↦ Finsupp.single (m + n) (a * autPow α m b)) +
      (h.toFinsupp.sum fun n b ↦ Finsupp.single (m + n) (a * autPow α m b)) := fun m a ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])
  simp_rw [hinner]
  exact Finsupp.sum_add

/-- Right distributivity for the twisted multiplication on `CrossedPoly A α`. -/
lemma right_distrib' (f g h : CrossedPoly A α) : (f + g) * h = f * h + g * h := by
  refine ext ?_
  change (f.toFinsupp + g.toFinsupp).sum (fun m a ↦ h.toFinsupp.sum fun n b ↦
    Finsupp.single (m + n) (a * autPow α m b)) = _
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun m a₁ a₂ ↦ ?_)
  have h1 : ∀ n b, Finsupp.single (m + n) ((a₁ + a₂) * autPow α m b) =
      Finsupp.single (m + n) (a₁ * autPow α m b) +
        Finsupp.single (m + n) (a₂ * autPow α m b) :=
    fun n b ↦ by rw [add_mul, Finsupp.single_add]
  simp_rw [h1]
  exact Finsupp.sum_add

/-- Left absorption of zero in `CrossedPoly A α`. -/
lemma zero_mul' (f : CrossedPoly A α) : 0 * f = 0 := by
  refine ext ?_
  change (0 : ℤ →₀ A).sum (fun m a ↦ f.toFinsupp.sum fun n b ↦
    Finsupp.single (m + n) (a * autPow α m b)) = 0
  exact Finsupp.sum_zero_index

/-- Right absorption of zero in `CrossedPoly A α`. -/
lemma mul_zero' (f : CrossedPoly A α) : f * 0 = 0 :=
  ext (by change f.toFinsupp.sum (fun _ _ ↦ (0 : ℤ →₀ A).sum _) = 0; simp)

/-- Associativity of twisted multiplication on `CrossedPoly A α`. -/
lemma mul_assoc' (f g h : CrossedPoly A α) : f * g * h = f * (g * h) := by
  induction f using induction_linear with
  | h0 => simp only [zero_mul']
  | hadd f₁ f₂ ih₁ ih₂ => simp only [right_distrib', ih₁, ih₂]
  | hs m a =>
    induction g using induction_linear with
    | h0 => simp only [mul_zero', zero_mul']
    | hadd g₁ g₂ ih₁ ih₂ => simp only [left_distrib', right_distrib', ih₁, ih₂]
    | hs n b =>
      induction h using induction_linear with
      | h0 => simp only [mul_zero']
      | hadd h₁ h₂ ih₁ ih₂ => simp only [left_distrib', ih₁, ih₂]
      | hs k c =>
        simp only [single_mul_single, map_mul, ← autPow_add, mul_assoc, add_assoc]

/-- Left identity law for `1 = single 0 1` in `CrossedPoly A α`. -/
lemma one_mul' (f : CrossedPoly A α) : 1 * f = f := by
  induction f using induction_linear with
  | h0 => exact mul_zero' 1
  | hadd f₁ f₂ ih₁ ih₂ => rw [left_distrib', ih₁, ih₂]
  | hs n b =>
    change single (α := α) 0 1 * single n b = single n b
    rw [single_mul_single, zero_add, autPow_zero]
    change single n (1 * b) = single n b
    rw [one_mul]

/-- Right identity law for `1 = single 0 1` in `CrossedPoly A α`. -/
lemma mul_one' (f : CrossedPoly A α) : f * 1 = f := by
  induction f using induction_linear with
  | h0 => exact zero_mul' 1
  | hadd f₁ f₂ ih₁ ih₂ => rw [right_distrib', ih₁, ih₂]
  | hs m a =>
    change single (α := α) m a * single 0 1 = single m a
    rw [single_mul_single, add_zero, map_one, mul_one]

/-- Unital ring structure on `CrossedPoly A α`. -/
instance instRing : Ring (CrossedPoly A α) where
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

/-- Left $\mathbb{C}$-linearity of multiplication in `CrossedPoly A α`. -/
lemma smul_mul_assoc' (c : ℂ) (f g : CrossedPoly A α) :
    (c • f) * g = c • (f * g) := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp only [smul_add, add_mul, ih₁, ih₂]
  | hs m a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, smul_add, ih₁, ih₂]
    | hs n b =>
      rw [← single_smul, single_mul_single, single_mul_single, smul_mul_assoc, single_smul]

/-- Right $\mathbb{C}$-linearity of multiplication in `CrossedPoly A α`. -/
lemma mul_smul_comm' (c : ℂ) (f g : CrossedPoly A α) :
    f * (c • g) = c • (f * g) := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, smul_add, ih₁, ih₂]
  | hs m a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ ih₁ ih₂ => simp only [smul_add, mul_add, ih₁, ih₂]
    | hs n b =>
      rw [← single_smul, single_mul_single, single_mul_single, map_smul, mul_smul_comm, single_smul]

/-- Unital complex algebra structure on `CrossedPoly A α`. -/
instance instAlgebra : Algebra ℂ (CrossedPoly A α) :=
  Algebra.ofModule smul_mul_assoc' mul_smul_comm'

/-- Additivity of the involution on `CrossedPoly A α`. -/
lemma star_add' (f g : CrossedPoly A α) : star (f + g) = star f + star g := by
  refine ext ?_
  change (f.toFinsupp + g.toFinsupp).sum
    (fun m a ↦ Finsupp.single (-m) (autPow α (-m) (star a))) = _
  exact Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [star_add, map_add, Finsupp.single_add])

/-- The involution on `CrossedPoly A α` fixes `0`. -/
lemma star_zero' : star (0 : CrossedPoly A α) = 0 := by
  refine ext ?_
  change (0 : ℤ →₀ A).sum (fun m a ↦ Finsupp.single (-m) (autPow α (-m) (star a))) = 0
  exact Finsupp.sum_zero_index

/-- $\ast$-ring structure on `CrossedPoly A α`. -/
instance instStarRing : StarRing (CrossedPoly A α) where
  star_involutive f := by
    induction f using induction_linear with
    | h0 => simp [star_zero']
    | hadd f₁ f₂ ih₁ ih₂ => rw [star_add', star_add', ih₁, ih₂]
    | hs m a =>
      rw [star_single, star_single, neg_neg, map_star, autPow_apply_neg, star_star]
  star_mul f g := by
    induction f using induction_linear with
    | h0 => simp [star_zero']
    | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, mul_add, star_add', ih₁, ih₂]
    | hs m a =>
      induction g using induction_linear with
      | h0 => simp [star_zero']
      | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, add_mul, star_add', ih₁, ih₂]
      | hs n b =>
        rw [single_mul_single, star_single, star_single, star_single, single_mul_single,
          star_mul, map_mul, ← map_star, neg_add_rev, ← autPow_add, ← autPow_add]
        have h1 : -n + -m + m = -n := by ring
        rw [h1]
  star_add := star_add'

/-- Complex $\ast$-module structure on `CrossedPoly A α`. -/
instance instStarModule : StarModule ℂ (CrossedPoly A α) where
  star_smul c f := by
    induction f using induction_linear with
    | h0 => simp
    | hadd f₁ f₂ ih₁ ih₂ => simp only [smul_add, star_add, ih₁, ih₂]
    | hs m a =>
      rw [← single_smul, star_single, star_single, star_smul, map_smul, single_smul]

/-- The $\ell^1$ bounding function on `CrossedPoly A α`. -/
def l1Bound (f : CrossedPoly A α) : ℝ :=
  ∑ n ∈ f.toFinsupp.support, ‖f.toFinsupp n‖

/-- The $\ell^1$ bound `l1Bound` is pointwise nonnegative. -/
lemma l1Bound_nonneg (f : CrossedPoly A α) : 0 ≤ l1Bound f :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Expansion of a twisted Laurent polynomial as a finite sum of monomials over its support. -/
lemma eq_sum_single (f : CrossedPoly A α) :
    f = ∑ n ∈ f.toFinsupp.support, single n (f.toFinsupp n) := by
  refine ext ?_
  have hsum : ∀ (s : Finset ℤ) (g : ℤ → CrossedPoly A α),
      (∑ n ∈ s, g n).toFinsupp = ∑ n ∈ s, (g n).toFinsupp := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hsum]
  exact (Finsupp.sum_single f.toFinsupp).symm

/-- Universal algebraic homomorphism from `CrossedPoly A α` determined by a covariant pair. -/
def liftAlg {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (U : D)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hcov : ∀ a, U * ρ a = ρ (α a) * U) : CrossedPoly A α →⋆ₐ[ℂ] D := by
  let uUnit : Dˣ := ⟨U, star U, hU2, hU1⟩
  have hstar_zpow : ∀ n : ℤ, star ((uUnit ^ n : Dˣ).val) = (uUnit ^ (-n) : Dˣ).val := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add, zpow_one, Units.val_mul, star_mul, ih]
      have h1 : star (uUnit : Dˣ).val = (uUnit ^ (-1 : ℤ) : Dˣ).val := by
        rw [zpow_neg_one]; rfl
      rw [h1, ← Units.val_mul, ← zpow_add]
      congr 2; ring
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, star_mul, ih]
      have h1 : star (uUnit⁻¹ : Dˣ).val = (uUnit ^ (1 : ℤ) : Dˣ).val := by
        rw [zpow_one]; exact star_star U
      rw [h1, ← Units.val_mul, ← zpow_add]
      congr 2; ring
  have hcov_sym : ∀ a, star U * ρ a = ρ (α.symm a) * star U := fun a ↦ by
    calc star U * ρ a
        = star U * (ρ (α (α.symm a)) * U) * star U := by
          simp only [α.apply_symm_apply, mul_assoc, hU2, mul_one]
      _ = star U * (U * ρ (α.symm a)) * star U := by rw [← hcov]
      _ = ρ (α.symm a) * star U := by rw [← mul_assoc (star U), hU1, one_mul]
  have hcov_zpow : ∀ (n : ℤ) (a : A),
      (uUnit ^ n : Dˣ).val * ρ a = ρ (autPow α n a) * (uUnit ^ n : Dˣ).val := fun n a ↦ by
    induction n using Int.induction_on generalizing a with
    | zero => simp
    | succ k ih =>
      rw [zpow_add, zpow_one, Units.val_mul, mul_assoc]
      change (uUnit ^ (k : ℤ) : Dˣ).val * (U * ρ a) = _
      rw [hcov, ← mul_assoc, ih, mul_assoc]
      congr 1
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, mul_assoc]
      change (uUnit ^ (-(k : ℤ)) : Dˣ).val * (star U * ρ a) = _
      rw [hcov_sym, ← mul_assoc, ih, mul_assoc]
      congr 1
      have hcomm : autPow α (-(k : ℤ)) (α.symm a) = autPow α (-(k : ℤ) + -1) a := by
        rw [autPow_add, autPow_neg_one]
      rw [hcomm]
  let φ : CrossedPoly A α → D := fun f ↦ f.toFinsupp.sum fun n a ↦ ρ a * (uUnit ^ n : Dˣ).val
  have hφ_single : ∀ n a, φ (single n a) = ρ a * (uUnit ^ n : Dˣ).val := fun n a ↦
    Finsupp.sum_single_index (by simp)
  have hφ_add : ∀ f g, φ (f + g) = φ f + φ g := fun f g ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
  have hφ_zero : φ 0 = 0 := Finsupp.sum_zero_index
  refine
    { toFun := φ
      map_one' := by change φ (single 0 1) = 1; rw [hφ_single]; simp
      map_zero' := hφ_zero
      map_add' := hφ_add
      commutes' := fun c ↦ by
        change φ (c • single 0 1) = algebraMap ℂ D c
        rw [← single_smul, hφ_single, map_smul, map_one, zpow_zero, Units.val_one, mul_one,
          Algebra.algebraMap_eq_smul_one]
      map_mul' := fun f g ↦ by
        induction f using induction_linear with
        | h0 => simp [hφ_zero]
        | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, hφ_add, ih₁, ih₂]
        | hs m a =>
          induction g using induction_linear with
          | h0 => simp [hφ_zero]
          | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, hφ_add, ih₁, ih₂]
          | hs n b =>
            rw [single_mul_single, hφ_single, hφ_single, hφ_single, map_mul]
            calc ρ a * ρ (autPow α m b) * (uUnit ^ (m + n) : Dˣ).val
                = ρ a * (ρ (autPow α m b) * (uUnit ^ m : Dˣ).val) * (uUnit ^ n : Dˣ).val := by
                  rw [zpow_add, Units.val_mul]; simp only [mul_assoc]
              _ = ρ a * ((uUnit ^ m : Dˣ).val * ρ b) * (uUnit ^ n : Dˣ).val := by
                  rw [← hcov_zpow]
              _ = (ρ a * (uUnit ^ m : Dˣ).val) * (ρ b * (uUnit ^ n : Dˣ).val) := by
                  simp only [mul_assoc]
      map_star' := fun f ↦ by
        induction f using induction_linear with
        | h0 => simp [hφ_zero]
        | hadd f₁ f₂ ih₁ ih₂ => simp only [star_add, hφ_add, ih₁, ih₂]
        | hs m a =>
          rw [star_single, hφ_single, hφ_single, star_mul, hstar_zpow, ← map_star, hcov_zpow] }

/-- Evaluation of `liftAlg` on a single monomial `single n a`. -/
lemma liftAlg_single {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (U : D)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hcov : ∀ a, U * ρ a = ρ (α a) * U) (n : ℤ) (a : A) :
    liftAlg ρ U hU1 hU2 hcov (single n a) =
      ρ a * ((⟨U, star U, hU2, hU1⟩ : Dˣ) ^ n : Dˣ).val := by
  change (Finsupp.single n a).sum (fun k b ↦ ρ b * ((⟨U, star U, hU2, hU1⟩ : Dˣ) ^ k : Dˣ).val) = _
  exact Finsupp.sum_single_index (by simp)

/-- The algebraic lift `liftAlg` is bounded pointwise by the $\ell^1$ bound `l1Bound`. -/
lemma liftAlg_norm_le {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (U : D)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hcov : ∀ a, U * ρ a = ρ (α a) * U) (f : CrossedPoly A α) :
    ‖liftAlg ρ U hU1 hU2 hcov f‖ ≤ l1Bound f := by
  have hone : ‖(1 : D)‖ ≤ 1 := by
    have hsq : ‖(1 : D)‖ * ‖(1 : D)‖ = ‖(1 : D)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
    nlinarith [norm_nonneg (1 : D)]
  let uUnit : Dˣ := ⟨U, star U, hU2, hU1⟩
  have hnorm_U : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hU1]; exact hone
    nlinarith [norm_nonneg U]
  have hnorm_zpow : ∀ n : ℤ, ‖(uUnit ^ n : Dˣ).val‖ ≤ 1 := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simpa using hone
    | succ k ih =>
      rw [zpow_add, zpow_one, Units.val_mul]
      exact (norm_mul_le _ _).trans (by
        nlinarith [norm_nonneg (uUnit ^ (k : ℤ) : Dˣ).val, norm_nonneg U])
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
      have hs : ‖(uUnit⁻¹ : Dˣ).val‖ ≤ 1 := by
        change ‖star U‖ ≤ 1; rw [norm_star]; exact hnorm_U
      exact (norm_mul_le _ _).trans (by
        nlinarith [norm_nonneg (uUnit ^ (-(k : ℤ)) : Dˣ).val, norm_nonneg (uUnit⁻¹ : Dˣ).val])
  change ‖∑ n ∈ f.toFinsupp.support, ρ (f.toFinsupp n) * (uUnit ^ n : Dˣ).val‖ ≤
    ∑ n ∈ f.toFinsupp.support, ‖f.toFinsupp n‖
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  have hρ : ‖ρ (f.toFinsupp n)‖ ≤ ‖f.toFinsupp n‖ := NonUnitalStarAlgHom.norm_apply_le ρ _
  exact (norm_mul_le _ _).trans (by nlinarith [hnorm_zpow n, norm_nonneg (ρ (f.toFinsupp n))])

end CrossedPoly

/-- The full integer crossed product $A \rtimes_\alpha \mathbb{Z}$, in the same universe `u`
as `A`. -/
abbrev IntCrossedProduct (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) : Type u :=
  EnvelopingCStar (CrossedPoly A α) CrossedPoly.l1Bound CrossedPoly.l1Bound_nonneg

namespace IntCrossedProduct

/-- Canonical unital $\ast$-homomorphism $A \to A \rtimes_\alpha \mathbb{Z}$. -/
def ofA (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] IntCrossedProduct A α where
  toFun a := EnvelopingCStar.of (CrossedPoly.single (α := α) 0 a)
  map_one' := map_one EnvelopingCStar.of
  map_mul' a b := by
    rw [← map_mul, CrossedPoly.single_mul_single, zero_add, autPow_zero]; rfl
  map_zero' := by rw [CrossedPoly.single_zero, map_zero]
  map_add' a b := by rw [CrossedPoly.single_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, CrossedPoly.single_smul, map_smul]
    change c • EnvelopingCStar.of (1 : CrossedPoly A α) = _
    rw [map_one, Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [← map_star, CrossedPoly.star_single, neg_zero, autPow_zero]; rfl

/-- Canonical implementing unitary $u \in A \rtimes_\alpha \mathbb{Z}$. -/
def unitaryU (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    IntCrossedProduct A α :=
  EnvelopingCStar.of (CrossedPoly.single (α := α) 1 1)

/-- Left-unitary identity $u^* u = 1$ for the canonical implementing unitary `unitaryU A α`. -/
lemma unitaryU_star_mul {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    star (unitaryU A α) * unitaryU A α = 1 := by
  rw [unitaryU, ← map_star, ← map_mul, CrossedPoly.star_single, CrossedPoly.single_mul_single]
  simp only [star_one, map_one, neg_add_cancel, mul_one]
  exact map_one EnvelopingCStar.of

/-- Right-unitary identity $u u^* = 1$ for the canonical implementing unitary `unitaryU A α`. -/
lemma unitaryU_mul_star {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    unitaryU A α * star (unitaryU A α) = 1 := by
  rw [unitaryU, ← map_star, ← map_mul, CrossedPoly.star_single, CrossedPoly.single_mul_single]
  simp only [star_one, map_one, add_neg_cancel, mul_one]
  exact map_one EnvelopingCStar.of

/-- Covariance relation $u \iota_A(a) = \iota_A(\alpha(a)) u$ in `IntCrossedProduct A α`. -/
lemma unitaryU_mul_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    unitaryU A α * ofA A α a = ofA A α (α a) * unitaryU A α := by
  change EnvelopingCStar.of (CrossedPoly.single (α := α) 1 1) *
      EnvelopingCStar.of (CrossedPoly.single (α := α) 0 a) =
    EnvelopingCStar.of (CrossedPoly.single (α := α) 0 (α a)) *
      EnvelopingCStar.of (CrossedPoly.single (α := α) 1 1)
  rw [← map_mul, ← map_mul, CrossedPoly.single_mul_single, CrossedPoly.single_mul_single]
  simp

/-- Universal property of $A \rtimes_\alpha \mathbb{Z}$ for any target $C^*$-algebra `D`. -/
def lift {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (U : D)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hcov : ∀ a, U * ρ a = ρ (α a) * U) :
    IntCrossedProduct A α →⋆ₐ[ℂ] D :=
  EnvelopingCStar.lift (CrossedPoly.liftAlg ρ U hU1 hU2 hcov)
    (CrossedPoly.liftAlg_norm_le ρ U hU1 hU2 hcov)

/-- The universal lift `lift` evaluates on `ofA A α a` to `ρ a`. -/
@[simp]
lemma lift_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (U : D)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hcov : ∀ a, U * ρ a = ρ (α a) * U) (a : A) :
    lift ρ U hU1 hU2 hcov (ofA A α a) = ρ a := by
  change EnvelopingCStar.lift _ _ (EnvelopingCStar.of (CrossedPoly.single (α := α) 0 a)) = ρ a
  rw [EnvelopingCStar.lift_of, CrossedPoly.liftAlg_single, zpow_zero, Units.val_one, mul_one]

/-- The universal lift `lift` maps the canonical unitary `unitaryU A α` to `U`. -/
@[simp]
lemma lift_unitaryU {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (U : D)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hcov : ∀ a, U * ρ a = ρ (α a) * U) :
    lift ρ U hU1 hU2 hcov (unitaryU A α) = U := by
  rw [lift, unitaryU, EnvelopingCStar.lift_of, CrossedPoly.liftAlg_single, map_one, one_mul,
    zpow_one]

/-- Image of a single monomial `CrossedPoly.single n a` in `IntCrossedProduct A α` expressed in
terms of `ofA A α a` and powers of `unitaryU A α` or its adjoint. -/
lemma of_single {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (n : ℤ) (a : A) :
    EnvelopingCStar.of (B := CrossedPoly.l1Bound) (hB := CrossedPoly.l1Bound_nonneg)
      (CrossedPoly.single (α := α) n a) =
      ofA A α a * (if 0 ≤ n then unitaryU A α ^ n.toNat
        else star (unitaryU A α) ^ (-n).toNat) := by
  have hpow : ∀ k : ℕ,
      EnvelopingCStar.of (B := CrossedPoly.l1Bound) (hB := CrossedPoly.l1Bound_nonneg)
        (CrossedPoly.single (α := α) (k : ℤ) 1) = unitaryU A α ^ k := by
    intro k
    induction k with
    | zero => exact map_one EnvelopingCStar.of
    | succ k ih =>
      rw [pow_succ, ← ih, unitaryU, ← map_mul, CrossedPoly.single_mul_single]
      simp [Nat.cast_add, Nat.cast_one]
  have hnegpow : ∀ k : ℕ,
      EnvelopingCStar.of (B := CrossedPoly.l1Bound) (hB := CrossedPoly.l1Bound_nonneg)
        (CrossedPoly.single (α := α) (-(k : ℤ)) 1) = star (unitaryU A α) ^ k := by
    intro k
    induction k with
    | zero => exact map_one EnvelopingCStar.of
    | succ k ih =>
      rw [pow_succ, ← ih, unitaryU, ← map_star, ← map_mul,
        CrossedPoly.star_single, CrossedPoly.single_mul_single]
      simp only [star_one, map_one, mul_one]
      have hk : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + -1 := by push_cast; ring
      rw [hk]
  have hsplit : CrossedPoly.single (α := α) n a =
      CrossedPoly.single 0 a * CrossedPoly.single n 1 := by
    rw [CrossedPoly.single_mul_single, zero_add, autPow_zero]
    change CrossedPoly.single n a = CrossedPoly.single n (a * 1)
    rw [mul_one]
  rw [hsplit, map_mul]
  change ofA A α a * _ = _
  congr 1
  split_ifs with hn
  · rw [← hpow n.toNat, Int.toNat_of_nonneg hn]
  · have hnn : 0 ≤ -n := by omega
    have heq : -(((-n).toNat : ℕ) : ℤ) = n := by rw [Int.toNat_of_nonneg hnn, neg_neg]
    rw [← hnegpow (-n).toNat, heq]

/-- Unital $\ast$-homomorphisms out of `IntCrossedProduct A α` are uniquely determined by their
values on `ofA A α` and `unitaryU A α`. -/
lemma hom_ext {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    {φ ψ : IntCrossedProduct A α →⋆ₐ[ℂ] D}
    (hA : ∀ a, φ (ofA A α a) = ψ (ofA A α a))
    (hU : φ (unitaryU A α) = ψ (unitaryU A α)) : φ = ψ := by
  refine EnvelopingCStar.hom_ext fun f ↦ ?_
  rw [CrossedPoly.eq_sum_single f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [of_single, map_mul, map_mul, hA]
  congr 1
  split_ifs
  · rw [map_pow, map_pow, hU]
  · rw [map_pow, map_pow, map_star, map_star, hU]

/-- Functoriality of $A \rtimes_\alpha \mathbb{Z}$ for an equivariant unital $\ast$-homomorphism. -/
def map {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type w} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    IntCrossedProduct A α →⋆ₐ[ℂ] IntCrossedProduct B β :=
  lift ((ofA B β).comp f) (unitaryU B β) unitaryU_star_mul unitaryU_mul_star fun a ↦ by
    simp only [StarAlgHom.comp_apply, unitaryU_mul_ofA, hf]

/-- The functorial map `map f hf` intertwines the canonical inclusions `ofA`. -/
@[simp]
lemma map_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type w} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) (a : A) :
    map f hf (ofA A α a) = ofA B β (f a) :=
  lift_ofA _ _ _ _ _ a

/-- The functorial map `map f hf` sends the implementing unitary `unitaryU A α` to
`unitaryU B β`. -/
@[simp]
lemma map_unitaryU {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type w} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    map f hf (unitaryU A α) = unitaryU B β :=
  lift_unitaryU _ _ _ _ _

/-- The crossed-product functor sends the identity morphism to the identity. -/
lemma map_id (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    map (α := α) (β := α) (StarAlgHom.id ℂ A) (fun _ ↦ by simp) =
      StarAlgHom.id ℂ (IntCrossedProduct A α) :=
  hom_ext (fun _ ↦ by simp) (by simp)

/-- The crossed-product functor preserves composition of equivariant unital
$\ast$-homomorphisms. -/
lemma map_comp {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B C : Type u} [CStarAlgebra B] [CStarAlgebra C]
    {β : B ≃⋆ₐ[ℂ] B} {γ : C ≃⋆ₐ[ℂ] C}
    (g : B →⋆ₐ[ℂ] C) (hg : ∀ b, g (β b) = γ (g b))
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    map (g.comp f) (fun a ↦ by simp [hf, hg]) = (map g hg).comp (map f hf) :=
  hom_ext (fun _ ↦ by simp) (by simp)

/-- The integer crossed product by the identity automorphism of a nontrivial $C^*$-algebra is
nontrivial. -/
lemma nontrivial_refl {A : Type u} [CStarAlgebra A] [Nontrivial A] :
    Nontrivial (IntCrossedProduct A (StarAlgEquiv.refl ℂ A)) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  let π : IntCrossedProduct A (StarAlgEquiv.refl ℂ A) →⋆ₐ[ℂ] A :=
    lift (StarAlgHom.id ℂ A) 1 (by simp) (by simp) (fun a ↦ by simp)
  have h10 : (1 : A) = 0 := by
    have hπ := congrArg π h
    simpa only [map_one, map_zero] using hπ
  exact one_ne_zero h10

end IntCrossedProduct

end IntCrossedProduct

end CStarAlgebra

end
