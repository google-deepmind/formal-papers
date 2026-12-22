module

public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.CStarAlgebra.State.Spectrum
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Extended Lip-Seminorms and Rieffel's Compact Quantum Metric Spaces

Rieffel's theory of extended Lip-seminorms on complex $C^*$-algebras, their induced
Monge–Kantorovich extended pseudometric on the topological dual and state space, and Rieffel's
compact quantum metric space criterion.

## Main declarations

* `CStarAlgebra.ExtendedLipSeminorm`, `ExtendedLipSeminorm.lipschitzSubmodule`,
  `ExtendedLipSeminorm.closedUnitBall`, `ExtendedLipSeminorm.selfAdjointUnitBall`,
  `ExtendedLipSeminorm.centeredSelfAdjointUnitBall`: extended Lip-seminorms $L : A \to [0, \infty]$,
  Lipschitz domain $\mathcal{A}_L$, and Lip-unit balls.
* `ExtendedLipSeminorm.IsLeibniz`, `ExtendedLipSeminorm.VanishesOnScalars`,
  `ExtendedLipSeminorm.lipschitzNonUnitalStarSubalgebra`,
  `ExtendedLipSeminorm.lipschitzStarSubalgebra`, `ExtendedLipSeminorm.lipGraphNNNorm`: Leibniz
  Lip-seminorms, $*$-subalgebras, and submultiplicative graph norm $\|a\|_L = \|a\| + L(a)$.
* `ExtendedLipSeminorm.mongeKantorovichEDist`, `ExtendedLipSeminorm.mongeKantorovichDist`,
  `ExtendedLipSeminorm.stateSpacePseudoEMetric`, `ExtendedLipSeminorm.stateSpaceEMetric`,
  `ExtendedLipSeminorm.stateSpaceMetricTopology`, `ExtendedLipSeminorm.stateSpaceMetricSpace`,
  `ExtendedLipSeminorm.IsCompactQuantumMetric`: Monge–Kantorovich extended and real-valued
  metrics $\rho_L$, state-space metric topology, and compact quantum metric predicate.
* `ExtendedLipSeminorm.mongeKantorovichEDist_lt_top_of_stateSpaceMetricTopology`,
  `ExtendedLipSeminorm.isCompactQuantumMetric_iff_totallyBounded`,
  `CStarAlgebra.twoPointLipSeminorm`, `CStarAlgebra.sumTwoPointLipSeminorm`: automatic finiteness,
  Rieffel's compact quantum metric space criterion, and `ℂ × ℂ` positive and negative witnesses.
-/

public section
noncomputable section
open Set Filter WeakDual
open scoped ENNReal NNReal Topology Uniformity BoundedContinuousFunction ComplexOrder
  ComplexStarModule

namespace CStarAlgebra

/-- An **extended Lip-seminorm** on a $\mathbb{C}$-module with involution and seminormed ring
structure: `L : A → ℝ≥0∞` satisfying `L 0 = 0`, subadditivity, complex scalar homogeneity, and
involutive invariance. -/
structure ExtendedLipSeminorm (A : Type*) [NonUnitalSeminormedRing A] [Module ℂ A] [Star A] where
  /-- The underlying `ℝ≥0∞`-valued function on `A`. -/
  toFun : A → ℝ≥0∞
  /-- An extended Lip-seminorm vanishes at `0`. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity `L (a + b) ≤ L a + L b`. -/
  map_add_le' : ∀ a b : A, toFun (a + b) ≤ toFun a + toFun b
  /-- Complex scalar homogeneity `L (c • a) = ‖c‖₊ * L a` (with `0 * ⊤ = 0` in `ℝ≥0∞`). -/
  map_smul_eq_mul' : ∀ (c : ℂ) (a : A), toFun (c • a) = (‖c‖₊ : ℝ≥0∞) * toFun a
  /-- Involutive invariance `L (star a) = L a`. -/
  map_star' : ∀ a : A, toFun (star a) = toFun a

namespace ExtendedLipSeminorm

section Basic
variable {A : Type*} [NonUnitalSeminormedRing A] [Module ℂ A] [Star A]
/-- Coercion of an `ExtendedLipSeminorm` to a function `A → ℝ≥0∞`. -/
instance instFunLike : FunLike (ExtendedLipSeminorm A) A ℝ≥0∞ where
  coe L := L.toFun
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

/-- Two extended Lip-seminorms on `A` are equal if they agree on every element of `A`. -/
@[ext] theorem ext {L₁ L₂ : ExtendedLipSeminorm A} (h : ∀ a : A, L₁ a = L₂ a) : L₁ = L₂ :=
  DFunLike.ext L₁ L₂ h

/-- The underlying function of `ExtendedLipSeminorm.mk f ...` is `f`. -/
@[simp, grind =] theorem coe_mk (f : A → ℝ≥0∞) (h₀ h_add h_smul h_star) :
    ⇑(mk f h₀ h_add h_smul h_star) = f := rfl

/-- Evaluating `ExtendedLipSeminorm.mk f ...` at `a` returns `f a`. -/
@[grind =] theorem mk_apply (f : A → ℝ≥0∞) (h₀ h_add h_smul h_star) (a : A) :
    (mk f h₀ h_add h_smul h_star) a = f a := rfl

/-- Every extended Lip-seminorm vanishes at `0`. -/
@[simp, grind =] theorem map_zero (L : ExtendedLipSeminorm A) : L 0 = 0 := L.map_zero'

/-- Every extended Lip-seminorm is invariant under the involution `star`. -/
@[simp, grind =] theorem map_star (L : ExtendedLipSeminorm A) (a : A) : L (star a) = L a :=
  L.map_star' a

/-- Complex scalar homogeneity `L (c • a) = ‖c‖₊ * L a` of an extended Lip-seminorm. -/
@[simp, grind =] theorem map_smul (L : ExtendedLipSeminorm A) (c : ℂ) (a : A) :
    L (c • a) = (‖c‖₊ : ℝ≥0∞) * L a := L.map_smul_eq_mul' c a

/-- Subadditivity `L (a + b) ≤ L a + L b` of an extended Lip-seminorm. -/
theorem map_add_le (L : ExtendedLipSeminorm A) (a b : A) : L (a + b) ≤ L a + L b :=
  L.map_add_le' a b

/-- Every extended Lip-seminorm is invariant under negation `L (-a) = L a`. -/
@[simp, grind =] theorem map_neg (L : ExtendedLipSeminorm A) (a : A) : L (-a) = L a := by
  simpa using L.map_smul (-1 : ℂ) a

/-- Subadditivity on differences `L (a - b) ≤ L a + L b`. -/
theorem map_sub_le (L : ExtendedLipSeminorm A) (a b : A) : L (a - b) ≤ L a + L b := by
  simpa [sub_eq_add_neg] using L.map_add_le a (-b)

/-- Symmetry on differences `L (a - b) = L (b - a)`. -/
theorem map_sub_rev (L : ExtendedLipSeminorm A) (a b : A) : L (a - b) = L (b - a) := by
  rw [← neg_sub, L.map_neg]

/-- The identically zero extended Lip-seminorm on `A`. -/
instance instZero : Zero (ExtendedLipSeminorm A) where
  zero := ⟨0, rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ rfl⟩

/-- The zero extended Lip-seminorm evaluates to `0` at every element of `A`. -/
@[simp, grind =] theorem zero_apply (a : A) : (0 : ExtendedLipSeminorm A) a = 0 := rfl

/-- `ExtendedLipSeminorm A` is inhabited by `0`. -/
instance instInhabited : Inhabited (ExtendedLipSeminorm A) := ⟨0⟩

/-- The **Lipschitz domain** $\mathcal{A}_L = \{a \in A : L(a) < \infty\}$ as a
$\mathbb{C}$-submodule. -/
@[expose]
def lipschitzSubmodule (L : ExtendedLipSeminorm A) : Submodule ℂ A where
  carrier := {a : A | L a < ⊤}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (L.map_add_le a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)
  smul_mem' c {a} ha := by
    rw [Set.mem_ofPred_eq, L.map_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top ha

/-- Definitional characterization of the underlying set of `L.lipschitzSubmodule`. -/
theorem lipschitzSubmodule_def (L : ExtendedLipSeminorm A) :
    (L.lipschitzSubmodule : Set A) = {a : A | L a < ⊤} := rfl

/-- An element `a` belongs to `L.lipschitzSubmodule` if and only if `L a < ⊤`. -/
@[simp, grind =] theorem mem_lipschitzSubmodule_iff {L : ExtendedLipSeminorm A} {a : A} :
    a ∈ L.lipschitzSubmodule ↔ L a < ⊤ := Iff.rfl

/-- `L.lipschitzSubmodule` is closed under the involution `star`. -/
@[grind =] theorem star_mem_lipschitzSubmodule_iff {L : ExtendedLipSeminorm A} {a : A} :
    star a ∈ L.lipschitzSubmodule ↔ a ∈ L.lipschitzSubmodule := by simp

/-- The **closed Lip-unit ball** $\mathcal{B}_L = \{a \in A : L(a) \le 1\}$. -/
@[expose]
def closedUnitBall (L : ExtendedLipSeminorm A) : Set A := {a : A | L a ≤ 1}

/-- Definitional characterization of `L.closedUnitBall`. -/
theorem closedUnitBall_def (L : ExtendedLipSeminorm A) :
    L.closedUnitBall = {a : A | L a ≤ 1} := rfl

/-- An element `a` belongs to `L.closedUnitBall` if and only if `L a ≤ 1`. -/
@[simp, grind =] theorem mem_closedUnitBall_iff {L : ExtendedLipSeminorm A} {a : A} :
    a ∈ L.closedUnitBall ↔ L a ≤ 1 := Iff.rfl

/-- The zero element belongs to `L.closedUnitBall`. -/
theorem zero_mem_closedUnitBall (L : ExtendedLipSeminorm A) : (0 : A) ∈ L.closedUnitBall :=
  by simp

/-- Every element of the closed Lip-unit ball belongs to the Lipschitz domain. -/
theorem closedUnitBall_subset_lipschitzSubmodule (L : ExtendedLipSeminorm A) :
    L.closedUnitBall ⊆ (L.lipschitzSubmodule : Set A) :=
  fun _ ha ↦ ha.trans_lt ENNReal.one_lt_top

/-- The **self-adjoint Lip-unit ball**
$\mathcal{B}_L^{\mathrm{sa}} = \{a \in A : a^* = a,\; L(a) \le 1\}$. -/
@[expose]
def selfAdjointUnitBall (L : ExtendedLipSeminorm A) : Set A := {a : A | IsSelfAdjoint a ∧ L a ≤ 1}

/-- Definitional characterization of `L.selfAdjointUnitBall`. -/
theorem selfAdjointUnitBall_def (L : ExtendedLipSeminorm A) :
    L.selfAdjointUnitBall = {a : A | IsSelfAdjoint a ∧ L a ≤ 1} := rfl

/-- An element `a` belongs to `L.selfAdjointUnitBall` if and only if `IsSelfAdjoint a ∧ L a ≤ 1`. -/
@[simp, grind =] theorem mem_selfAdjointUnitBall_iff {L : ExtendedLipSeminorm A} {a : A} :
    a ∈ L.selfAdjointUnitBall ↔ IsSelfAdjoint a ∧ L a ≤ 1 := Iff.rfl

/-- The **state-centered self-adjoint Lip-unit ball**
$\mathcal{B}_{L,\mu}^{\mathrm{sa}} = \{a - \mu(a) 1_A : a \in \mathcal{B}_L^{\mathrm{sa}}\}$. -/
@[expose]
def centeredSelfAdjointUnitBall [One A] (L : ExtendedLipSeminorm A) (μ : WeakDual ℂ A) : Set A :=
  (fun a : A ↦ a - μ a • (1 : A)) '' L.selfAdjointUnitBall

/-- Definitional characterization of `L.centeredSelfAdjointUnitBall μ`. -/
theorem centeredSelfAdjointUnitBall_def [One A] (L : ExtendedLipSeminorm A) (μ : WeakDual ℂ A) :
    L.centeredSelfAdjointUnitBall μ =
      (fun a : A ↦ a - μ a • (1 : A)) '' L.selfAdjointUnitBall := rfl

/-- Membership characterization of the `μ`-centered self-adjoint Lip-unit ball. -/
@[grind =] theorem mem_centeredSelfAdjointUnitBall_iff [One A] {L : ExtendedLipSeminorm A}
    {μ : WeakDual ℂ A} {b : A} :
    b ∈ L.centeredSelfAdjointUnitBall μ ↔
      ∃ a ∈ L.selfAdjointUnitBall, a - μ a • (1 : A) = b := by rfl

/-- An extended Lip-seminorm `L` satisfies the **Leibniz inequality** if
`L (a * b) ≤ ‖a‖₊ * L b + L a * ‖b‖₊` for all `a, b : A`. -/
@[expose]
def IsLeibniz (L : ExtendedLipSeminorm A) : Prop :=
  ∀ a b : A, L (a * b) ≤ (‖a‖₊ : ℝ≥0∞) * L b + L a * (‖b‖₊ : ℝ≥0∞)

/-- Definitional characterization of `L.IsLeibniz`. -/
theorem isLeibniz_def (L : ExtendedLipSeminorm A) :
    L.IsLeibniz = ∀ a b : A, L (a * b) ≤ (‖a‖₊ : ℝ≥0∞) * L b + L a * (‖b‖₊ : ℝ≥0∞) := rfl

/-- Equivalence unfolding `L.IsLeibniz` to the pointwise Leibniz inequality. -/
@[grind =] theorem isLeibniz_iff {L : ExtendedLipSeminorm A} :
    L.IsLeibniz ↔ ∀ a b : A, L (a * b) ≤ (‖a‖₊ : ℝ≥0∞) * L b + L a * (‖b‖₊ : ℝ≥0∞) := Iff.rfl

/-- An extended Lip-seminorm on a unital carrier **vanishes on scalars** if `L 1 = 0`. -/
@[expose]
def VanishesOnScalars [One A] (L : ExtendedLipSeminorm A) : Prop := L 1 = 0

/-- Definitional characterization of `L.VanishesOnScalars`. -/
theorem vanishesOnScalars_def [One A] (L : ExtendedLipSeminorm A) :
    L.VanishesOnScalars = (L 1 = 0) := rfl

/-- An extended Lip-seminorm satisfies `L.VanishesOnScalars` if and only if `L 1 = 0`. -/
@[simp, grind =] theorem vanishesOnScalars_iff [One A] {L : ExtendedLipSeminorm A} :
    L.VanishesOnScalars ↔ L 1 = 0 := Iff.rfl

/-- If `L` vanishes on `1`, then `L (c • 1) = 0` for every complex scalar `c`. -/
theorem map_smul_one_eq_zero [One A] {L : ExtendedLipSeminorm A}
    (hL : L.VanishesOnScalars) (c : ℂ) : L (c • (1 : A)) = 0 := by rw [L.map_smul, hL, mul_zero]

/-- Adding a scalar multiple of `1` leaves `L` invariant when `L` vanishes on scalars. -/
theorem map_add_smul_one [One A] {L : ExtendedLipSeminorm A}
    (hL : L.VanishesOnScalars) (a : A) (c : ℂ) : L (a + c • (1 : A)) = L a := by
  refine le_antisymm (by simpa [L.map_smul_one_eq_zero hL] using L.map_add_le a (c • (1 : A))) ?_
  calc L a = L ((a + c • (1 : A)) - c • (1 : A)) := by rw [add_sub_cancel_right]
    _ ≤ L (a + c • (1 : A)) + L (c • (1 : A)) := L.map_sub_le _ _
    _ = L (a + c • (1 : A)) := by rw [L.map_smul_one_eq_zero hL, add_zero]

/-- Subtracting a scalar multiple of `1` leaves `L` invariant when `L` vanishes on scalars. -/
theorem map_sub_smul_one [One A] {L : ExtendedLipSeminorm A}
    (hL : L.VanishesOnScalars) (a : A) (c : ℂ) : L (a - c • (1 : A)) = L a := by
  simpa [sub_eq_add_neg, neg_smul] using L.map_add_smul_one hL a (-c)

/-- The **extended graph Lip-norm** `‖a‖_L = ‖a‖₊ + L a` valued in `ℝ≥0∞`. -/
def lipGraphNNNorm (L : ExtendedLipSeminorm A) (a : A) : ℝ≥0∞ := (‖a‖₊ : ℝ≥0∞) + L a

/-- Evaluation formula for the extended graph Lip-norm `L.lipGraphNNNorm a`. -/
@[simp, grind =] theorem lipGraphNNNorm_apply (L : ExtendedLipSeminorm A) (a : A) :
    L.lipGraphNNNorm a = (‖a‖₊ : ℝ≥0∞) + L a := by rfl

/-- Under the Leibniz inequality, the graph Lip-norm `‖a‖_L = ‖a‖₊ + L a` is submultiplicative. -/
theorem lipGraphNNNorm_mul_le {L : ExtendedLipSeminorm A} (hL : L.IsLeibniz) (a b : A) :
    L.lipGraphNNNorm (a * b) ≤ L.lipGraphNNNorm a * L.lipGraphNNNorm b := by
  simp only [lipGraphNNNorm_apply]
  have h1 : (‖a * b‖₊ : ℝ≥0∞) ≤ (‖a‖₊ : ℝ≥0∞) * (‖b‖₊ : ℝ≥0∞) := mod_cast nnNorm_mul_le a b
  calc (‖a * b‖₊ : ℝ≥0∞) + L (a * b)
      ≤ (‖a‖₊ : ℝ≥0∞) * (‖b‖₊ : ℝ≥0∞) + ((‖a‖₊ : ℝ≥0∞) * L b + L a * (‖b‖₊ : ℝ≥0∞)) :=
        add_le_add h1 (hL a b)
    _ ≤ (‖a‖₊ : ℝ≥0∞) * (‖b‖₊ : ℝ≥0∞) + ((‖a‖₊ : ℝ≥0∞) * L b + L a * (‖b‖₊ : ℝ≥0∞)) +
          L a * L b := le_self_add
    _ = ((‖a‖₊ : ℝ≥0∞) + L a) * ((‖b‖₊ : ℝ≥0∞) + L b) := by ring

end Basic

section NormedStar
variable {A : Type*} [NonUnitalSeminormedRing A] [StarAddMonoid A] [NormedStarGroup A] [Module ℂ A]
/-- The graph Lip-norm `‖a‖_L = ‖a‖₊ + L a` is invariant under the involution `star`. -/
@[grind =] theorem lipGraphNNNorm_star (L : ExtendedLipSeminorm A) (a : A) :
    L.lipGraphNNNorm (star a) = L.lipGraphNNNorm a := by simp [lipGraphNNNorm_apply]

end NormedStar

section StarModule
variable {A : Type*} [NonUnitalSeminormedRing A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
/-- An extended Lip-seminorm is contractive on the Cartesian real part `ℜ a = (a + a^*) / 2`. -/
theorem map_realPart_le (L : ExtendedLipSeminorm A) (a : A) : L (ℜ a : A) ≤ L a := by
  have h1 : (ℜ a : A) = ((2 : ℂ)⁻¹) • (a + star a) := by
    rw [realPart_apply_coe, ← Complex.coe_smul]; push_cast; rfl
  have hnorm : (‖(2 : ℂ)⁻¹‖₊ : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by simp [ENNReal.coe_inv]
  rw [h1, L.map_smul, hnorm]
  calc (2 : ℝ≥0∞)⁻¹ * L (a + star a)
      ≤ (2 : ℝ≥0∞)⁻¹ * (L a + L (star a)) := by gcongr; exact L.map_add_le a (star a)
    _ = (2 : ℝ≥0∞)⁻¹ * (2 * L a) := by rw [L.map_star, two_mul]
    _ = L a := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

/-- An extended Lip-seminorm is contractive on the Cartesian imaginary part
`ℑ a = (a - a^*) / (2 i)`. -/
theorem map_imaginaryPart_le (L : ExtendedLipSeminorm A) (a : A) : L (ℑ a : A) ≤ L a := by
  rw [show (ℑ a : A) = (ℜ ((-Complex.I) • a) : A) by simp [neg_smul]]
  exact (L.map_realPart_le ((-Complex.I) • a)).trans_eq (by simp)

end StarModule

section NonUnitalStarSubalgebra
variable {A : Type*} [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A]
/-- Under the Leibniz inequality, the Lipschitz domain $\mathcal{A}_L$ is a nonunital
$*$-subalgebra of `A`. -/
def lipschitzNonUnitalStarSubalgebra {L : ExtendedLipSeminorm A} (hL : L.IsLeibniz) :
    NonUnitalStarSubalgebra ℂ A where
  toSubmodule := L.lipschitzSubmodule
  mul_mem' {a b} ha hb := (hL a b).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hb, ENNReal.mul_lt_top ha ENNReal.coe_lt_top⟩)
  star_mem' {a} ha := by simpa [lipschitzSubmodule] using ha

/-- An element `a` belongs to `L.lipschitzNonUnitalStarSubalgebra hL` if and only if
`L a < ⊤`. -/
@[simp, grind =]
theorem mem_lipschitzNonUnitalStarSubalgebra_iff {L : ExtendedLipSeminorm A} (hL : L.IsLeibniz)
    {a : A} : a ∈ L.lipschitzNonUnitalStarSubalgebra hL ↔ L a < ⊤ := Iff.rfl

end NonUnitalStarSubalgebra

section UnitalStarSubalgebra
variable {A : Type*} [SeminormedRing A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
/-- Under the Leibniz inequality and `L 1 < ⊤`, the Lipschitz domain $\mathcal{A}_L$ is a unital
$*$-subalgebra of `A`. -/
def lipschitzStarSubalgebra {L : ExtendedLipSeminorm A} (hL : L.IsLeibniz) (h1 : L 1 < ⊤) :
    StarSubalgebra ℂ A where
  carrier := {a : A | L a < ⊤}
  mul_mem' {a b} ha hb := (hL a b).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hb, ENNReal.mul_lt_top ha ENNReal.coe_lt_top⟩)
  add_mem' {a b} ha hb := (L.map_add_le a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, L.map_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h1
  star_mem' {a} ha := by simpa using ha

/-- An element `a` belongs to `L.lipschitzStarSubalgebra hL h1` if and only if `L a < ⊤`. -/
@[simp, grind =] theorem mem_lipschitzStarSubalgebra_iff {L : ExtendedLipSeminorm A}
    (hL : L.IsLeibniz) (h1 : L 1 < ⊤) {a : A} :
    a ∈ L.lipschitzStarSubalgebra hL h1 ↔ L a < ⊤ := Iff.rfl

end UnitalStarSubalgebra

section DualMetric
variable {A : Type*} [NonUnitalSeminormedRing A] [NormedSpace ℂ A] [Star A]
/-- The **Monge–Kantorovich extended pseudometric**
$\rho_L(\varphi, \psi) = \sup\{|\varphi(a) - \psi(a)| : L(a) \le 1\}$ on `WeakDual ℂ A`. -/
def mongeKantorovichEDist (L : ExtendedLipSeminorm A) (φ ψ : WeakDual ℂ A) : ℝ≥0∞ :=
  sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.closedUnitBall)

/-- Definitional characterization of `L.mongeKantorovichEDist φ ψ`. -/
theorem mongeKantorovichEDist_def (L : ExtendedLipSeminorm A) (φ ψ : WeakDual ℂ A) :
    L.mongeKantorovichEDist φ ψ =
      sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.closedUnitBall) := by rfl

/-- Evaluation differences on `L.closedUnitBall` are bounded by `L.mongeKantorovichEDist`. -/
theorem nnnorm_sub_apply_le_mongeKantorovichEDist {L : ExtendedLipSeminorm A}
    {φ ψ : WeakDual ℂ A} {a : A} (ha : a ∈ L.closedUnitBall) :
    (‖φ a - ψ a‖₊ : ℝ≥0∞) ≤ L.mongeKantorovichEDist φ ψ := le_sSup ⟨a, ha, rfl⟩

/-- Reflexivity $\rho_L(\varphi, \varphi) = 0$ of the Monge–Kantorovich extended pseudometric. -/
@[simp, grind =] theorem mongeKantorovichEDist_self (L : ExtendedLipSeminorm A) (φ : WeakDual ℂ A) :
    L.mongeKantorovichEDist φ φ = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨a, _, rfl⟩; simp

/-- Symmetry $\rho_L(\varphi, \psi) = \rho_L(\psi, \varphi)$ of the Monge–Kantorovich extended
pseudometric. -/
theorem mongeKantorovichEDist_comm (L : ExtendedLipSeminorm A) (φ ψ : WeakDual ℂ A) :
    L.mongeKantorovichEDist φ ψ = L.mongeKantorovichEDist ψ φ := by
  have h : (fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) = (fun a : A ↦ (‖ψ a - φ a‖₊ : ℝ≥0∞)) := by
    ext a; rw [← nnNorm_neg, neg_sub]
  rw [mongeKantorovichEDist_def, mongeKantorovichEDist_def, h]

/-- Triangle inequality $\rho_L(\varphi, \chi) \le \rho_L(\varphi, \psi) + \rho_L(\psi, \chi)$. -/
theorem mongeKantorovichEDist_triangle (L : ExtendedLipSeminorm A) (φ ψ χ : WeakDual ℂ A) :
    L.mongeKantorovichEDist φ χ ≤
      L.mongeKantorovichEDist φ ψ + L.mongeKantorovichEDist ψ χ := by
  refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩; dsimp only
  have h1 : ‖φ a - χ a‖₊ ≤ ‖φ a - ψ a‖₊ + ‖ψ a - χ a‖₊ := by
    simpa [sub_add_sub_cancel] using nnNorm_add_le (φ a - ψ a) (ψ a - χ a)
  exact (mod_cast h1 : (‖φ a - χ a‖₊ : ℝ≥0∞) ≤ _).trans
    (add_le_add (nnnorm_sub_apply_le_mongeKantorovichEDist ha)
      (nnnorm_sub_apply_le_mongeKantorovichEDist ha))

/-- Translation invariance $\rho_L(\varphi + \eta, \psi + \eta) = \rho_L(\varphi, \psi)$. -/
@[simp, grind =]
theorem mongeKantorovichEDist_add_right (L : ExtendedLipSeminorm A) (φ ψ η : WeakDual ℂ A) :
    L.mongeKantorovichEDist (φ + η) (ψ + η) = L.mongeKantorovichEDist φ ψ := by
  have h : (fun a : A ↦ (‖(φ + η) a - (ψ + η) a‖₊ : ℝ≥0∞)) =
      (fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) := by
    ext a
    rw [show (φ + η) a - (ψ + η) a = φ a - ψ a from by change (φ a + η a) - (ψ a + η a) = _; ring]
  rw [mongeKantorovichEDist_def, mongeKantorovichEDist_def, h]

/-- Complex scalar homogeneity $\rho_L(c \varphi, c \psi) = |c|\,\rho_L(\varphi, \psi)$. -/
@[simp, grind =]
theorem mongeKantorovichEDist_smul (L : ExtendedLipSeminorm A) (c : ℂ) (φ ψ : WeakDual ℂ A) :
    L.mongeKantorovichEDist (c • φ) (c • ψ) = (‖c‖₊ : ℝ≥0∞) * L.mongeKantorovichEDist φ ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hfun : ∀ a : A, (‖(c • φ) a - (c • ψ) a‖₊ : ℝ≥0∞) =
        (‖c‖₊ : ℝ≥0∞) * (‖φ a - ψ a‖₊ : ℝ≥0∞) := fun a ↦ by
      rw [show (c • φ) a = c * φ a from rfl, show (c • ψ) a = c * ψ a from rfl,
        ← mul_sub, nnNorm_mul, ENNReal.coe_mul]
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [hfun a]
      exact mul_le_mul_right (nnnorm_sub_apply_le_mongeKantorovichEDist ha) _
    · rw [mongeKantorovichEDist_def, ENNReal.mul_sSup]
      refine iSup₂_le fun x hx ↦ ?_
      rcases hx with ⟨a, ha, rfl⟩
      rw [← hfun a]; exact nnnorm_sub_apply_le_mongeKantorovichEDist ha

/-- The Monge–Kantorovich extended pseudometric is lower semicontinuous on
`WeakDual ℂ A × WeakDual ℂ A` with respect to the product weak-$*$ topology. -/
theorem lowerSemicontinuous_mongeKantorovichEDist (L : ExtendedLipSeminorm A) :
    LowerSemicontinuous fun p : WeakDual ℂ A × WeakDual ℂ A ↦ L.mongeKantorovichEDist p.1 p.2 := by
  have heq : (fun p : WeakDual ℂ A × WeakDual ℂ A ↦ L.mongeKantorovichEDist p.1 p.2) =
      fun p ↦ ⨆ x : L.closedUnitBall, (‖p.1 x.val - p.2 x.val‖₊ : ℝ≥0∞) := by
    ext p; rw [mongeKantorovichEDist_def, sSup_image, iSup_subtype']
  rw [heq]
  refine lowerSemicontinuous_iSup fun x ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_coe.comp <| continuous_nnNorm.comp <|
    (WeakDual.continuous_eval continuous_fst x.val).sub
      (WeakDual.continuous_eval continuous_snd x.val)

/-- Dual Lipschitz pairing bound: for every `a` with `0 < L a < ⊤`,
`‖φ a - ψ a‖₊ ≤ L a * ρ_L(φ, ψ)`. -/
theorem nnnorm_sub_apply_le_mul_mongeKantorovichEDist (L : ExtendedLipSeminorm A)
    (φ ψ : WeakDual ℂ A) {a : A} (ha_pos : 0 < L a) (ha_top : L a < ⊤) :
    (‖φ a - ψ a‖₊ : ℝ≥0∞) ≤ L a * L.mongeKantorovichEDist φ ψ := by
  set r : ℝ≥0 := (L a).toNNReal
  have hr_coe : (r : ℝ≥0∞) = L a := ENNReal.coe_toNNReal ha_top.ne
  have hr_pos : 0 < r := by exact_mod_cast hr_coe.symm ▸ ha_pos
  have hrc_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hr_pos.ne')
  let b : A := (((r : ℝ) : ℂ)⁻¹) • a
  have hnorm_r : ‖((r : ℝ) : ℂ)‖₊ = r := by ext; simp
  have hb : b ∈ L.closedUnitBall := by
    rw [mem_closedUnitBall_iff, L.map_smul, nnNorm_inv, hnorm_r, ENNReal.coe_inv hr_pos.ne',
      hr_coe, ENNReal.inv_mul_cancel ha_pos.ne' ha_top.ne]
  have hab : a = ((r : ℝ) : ℂ) • b := by simp [b, smul_smul, mul_inv_cancel₀ hrc_ne]
  have hmap : φ a - ψ a = ((r : ℝ) : ℂ) * (φ b - ψ b) := by
    rw [hab, _root_.map_smul φ, _root_.map_smul ψ, smul_eq_mul, smul_eq_mul, mul_sub]
  rw [hmap, nnNorm_mul, hnorm_r, ENNReal.coe_mul, hr_coe]
  exact mul_le_mul_right (nnnorm_sub_apply_le_mongeKantorovichEDist hb) (L a)

/-- If `L a = 0` and `ρ_L(φ, ψ) < ⊤`, then `φ a = ψ a`. -/
theorem apply_eq_of_map_eq_zero (L : ExtendedLipSeminorm A) {φ ψ : WeakDual ℂ A}
    (hdist : L.mongeKantorovichEDist φ ψ < ⊤) {a : A} (ha : L a = 0) : φ a = ψ a := by
  by_contra hne
  have hnn_ne : (‖φ a - ψ a‖₊ : ℝ≥0∞) ≠ 0 := by simp [sub_ne_zero.mpr hne]
  obtain ⟨n : ℕ, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hdist.ne hnn_ne).ne
  have hle := nnnorm_sub_apply_le_mongeKantorovichEDist (φ := φ) (ψ := ψ)
    (show (n : ℂ) • a ∈ L.closedUnitBall by simp [ha])
  have h1 : (‖φ ((n : ℂ) • a) - ψ ((n : ℂ) • a)‖₊ : ℝ≥0∞) =
      (n : ℝ≥0∞) * (‖φ a - ψ a‖₊ : ℝ≥0∞) := by
    rw [_root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, nnNorm_mul,
      ENNReal.coe_mul]
    simp
  exact not_lt_of_ge (h1 ▸ hle)
    ((ENNReal.div_lt_iff (Or.inl hnn_ne) (Or.inl ENNReal.coe_ne_top)).mp hn)

/-- When the Lipschitz domain $\mathcal{A}_L$ is norm-dense in `A`, the Monge–Kantorovich extended
pseudometric separates points of `WeakDual ℂ A`: `ρ_L(φ, ψ) = 0 ↔ φ = ψ`. -/
theorem mongeKantorovichEDist_eq_zero_iff {L : ExtendedLipSeminorm A}
    (hdense : Dense (L.lipschitzSubmodule : Set A)) {φ ψ : WeakDual ℂ A} :
    L.mongeKantorovichEDist φ ψ = 0 ↔ φ = ψ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ L.mongeKantorovichEDist_self φ⟩
  have htop : L.mongeKantorovichEDist φ ψ < ⊤ := by rw [h0]; exact ENNReal.zero_lt_top
  have heq_on : EqOn (toStrongDual φ) (toStrongDual ψ) (L.lipschitzSubmodule : Set A) := by
    intro a ha
    have ha' : L a < ⊤ := ha
    rcases eq_zero_or_pos (L a) with ha0 | hapos
    · exact apply_eq_of_map_eq_zero L htop ha0
    · have hle := nnnorm_sub_apply_le_mul_mongeKantorovichEDist L φ ψ hapos ha'
      rwa [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero, sub_eq_zero]
        at hle
  have heq_univ : EqOn (toStrongDual φ) (toStrongDual ψ) univ := by
    rw [← hdense.closure_eq]
    exact heq_on.closure (toStrongDual φ).continuous (toStrongDual ψ).continuous
  exact DFunLike.ext _ _ fun a ↦ heq_univ (mem_univ a)

end DualMetric

section StateSpaceTopology
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
/-- The Monge–Kantorovich extended pseudometric space structure on `TauCeti.stateSpace A`
(defined as a reducible `def` rather than a global `instance` to avoid a topology diamond with the
relative weak-$*$ topology). -/
@[expose, instance_reducible]
def stateSpacePseudoEMetric (L : ExtendedLipSeminorm A) :
    PseudoEMetricSpace (TauCeti.stateSpace A) :=
  PseudoEMetricSpace.ofEDist (fun φ ψ ↦ L.mongeKantorovichEDist φ.val ψ.val)
    (fun φ ↦ L.mongeKantorovichEDist_self φ.val)
    (fun φ ψ ↦ L.mongeKantorovichEDist_comm φ.val ψ.val)
    (fun φ ψ χ ↦ L.mongeKantorovichEDist_triangle φ.val ψ.val χ.val)

/-- When the Lipschitz domain $\mathcal{A}_L$ is norm-dense in `A`, the Monge–Kantorovich extended
pseudometric defines an `EMetricSpace` structure on `TauCeti.stateSpace A`. -/
@[expose, instance_reducible]
def stateSpaceEMetric {L : ExtendedLipSeminorm A}
    (hdense : Dense (L.lipschitzSubmodule : Set A)) : EMetricSpace (TauCeti.stateSpace A) :=
  { L.stateSpacePseudoEMetric with
    eq_of_edist_eq_zero := fun h ↦ Subtype.ext ((L.mongeKantorovichEDist_eq_zero_iff hdense).mp h) }

/-- The topology on `TauCeti.stateSpace A` induced by `L.mongeKantorovichEDist`. -/
@[expose, instance_reducible]
def stateSpaceMetricTopology (L : ExtendedLipSeminorm A) :
    TopologicalSpace (TauCeti.stateSpace A) :=
  L.stateSpacePseudoEMetric.toUniformSpace.toTopologicalSpace

/-- An extended Lip-seminorm `L` makes $(A, L)$ a **compact quantum metric space** in Rieffel's
sense if `L.mongeKantorovichEDist` is finite on `TauCeti.stateSpace A × TauCeti.stateSpace A` and
induces the relative weak-$*$ topology on `TauCeti.stateSpace A`. -/
@[expose]
def IsCompactQuantumMetric (L : ExtendedLipSeminorm A) : Prop :=
  (∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
    L.mongeKantorovichEDist φ ψ < ⊤) ∧
    L.stateSpaceMetricTopology = (inferInstance : TopologicalSpace (TauCeti.stateSpace A))

/-- Definitional characterization of `L.IsCompactQuantumMetric`. -/
theorem isCompactQuantumMetric_def (L : ExtendedLipSeminorm A) :
    L.IsCompactQuantumMetric =
      ((∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
        L.mongeKantorovichEDist φ ψ < ⊤) ∧
        L.stateSpaceMetricTopology =
          (inferInstance : TopologicalSpace (TauCeti.stateSpace A))) := by
  rfl

/-- Equivalence unfolding `L.IsCompactQuantumMetric` to finiteness of `L.mongeKantorovichEDist` on
`TauCeti.stateSpace A` and agreement with the relative weak-$*$ topology. -/
@[grind =] theorem isCompactQuantumMetric_iff {L : ExtendedLipSeminorm A} :
    L.IsCompactQuantumMetric ↔
      (∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
        L.mongeKantorovichEDist φ ψ < ⊤) ∧
        L.stateSpaceMetricTopology =
          (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) := by
  rfl

/-- The real-valued Monge–Kantorovich distance `(L.mongeKantorovichEDist φ.1 ψ.1).toReal` on
`TauCeti.stateSpace A`. -/
@[expose]
def mongeKantorovichDist (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) : ℝ :=
  (L.mongeKantorovichEDist φ.val ψ.val).toReal

/-- Definitional unfolding of `ExtendedLipSeminorm.mongeKantorovichDist`. -/
theorem mongeKantorovichDist_def (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    L.mongeKantorovichDist φ ψ = (L.mongeKantorovichEDist φ.val ψ.val).toReal := rfl

/-- Reflexivity of the real-valued Monge–Kantorovich distance on states. -/
@[simp]
theorem mongeKantorovichDist_self (L : ExtendedLipSeminorm A) (φ : TauCeti.stateSpace A) :
    L.mongeKantorovichDist φ φ = 0 := by
  simp [mongeKantorovichDist_def]

/-- Symmetry of the real-valued Monge–Kantorovich distance on states. -/
theorem mongeKantorovichDist_comm (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    L.mongeKantorovichDist φ ψ = L.mongeKantorovichDist ψ φ := by
  simp only [mongeKantorovichDist_def, L.mongeKantorovichEDist_comm]

/-- Nonnegativity of the real-valued Monge–Kantorovich distance on states. -/
theorem mongeKantorovichDist_nonneg (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    0 ≤ L.mongeKantorovichDist φ ψ :=
  ENNReal.toReal_nonneg

/-- Real-valued supremum formula for `L.mongeKantorovichDist φ ψ` when `L.mongeKantorovichEDist`
is finite at `(φ, ψ)`. -/
theorem mongeKantorovichDist_eq_sSup (L : ExtendedLipSeminorm A) {φ ψ : TauCeti.stateSpace A}
    (hlt : L.mongeKantorovichEDist φ.val ψ.val < ⊤) :
    BddAbove {r : ℝ | ∃ a : A, L a ≤ 1 ∧
        r = ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖} ∧
      L.mongeKantorovichDist φ ψ =
        sSup {r : ℝ | ∃ a : A, L a ≤ 1 ∧
          r = ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖} := by
  have hbdd : BddAbove {r : ℝ | ∃ a : A, L a ≤ 1 ∧
      r = ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖} := by
    refine ⟨L.mongeKantorovichDist φ ψ, ?_⟩
    rintro r ⟨a, ha, rfl⟩
    have hle : (‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖₊ : ℝ≥0∞) ≤
        L.mongeKantorovichEDist φ.val ψ.val :=
      L.nnnorm_sub_apply_le_mongeKantorovichEDist ha
    rw [mongeKantorovichDist_def, ← ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    simpa [ENNReal.coe_nnreal_eq] using hle
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · have hle_e : L.mongeKantorovichEDist φ.val ψ.val ≤
        ENNReal.ofReal (sSup {r : ℝ | ∃ a : A, L a ≤ 1 ∧
          r = ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖}) := by
      rw [L.mongeKantorovichEDist_def]
      refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      have hmem : ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖ ∈
          {r : ℝ | ∃ b : A, L b ≤ 1 ∧ r = ‖(φ.val : WeakDual ℂ A) b - (ψ.val : WeakDual ℂ A) b‖} :=
        ⟨a, ha, rfl⟩
      have hreal : ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖ ≤
          sSup {r : ℝ | ∃ b : A, L b ≤ 1 ∧
            r = ‖(φ.val : WeakDual ℂ A) b - (ψ.val : WeakDual ℂ A) b‖} :=
        le_csSup hbdd hmem
      simpa [ENNReal.coe_nnreal_eq] using ENNReal.ofReal_le_ofReal hreal
    rw [mongeKantorovichDist_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (Real.sSup_nonneg (by rintro r ⟨a, _, rfl⟩; exact norm_nonneg _)) hle_e
  · refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro r ⟨a, ha, rfl⟩
    have hle : (‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖₊ : ℝ≥0∞) ≤
        L.mongeKantorovichEDist φ.val ψ.val :=
      L.nnnorm_sub_apply_le_mongeKantorovichEDist ha
    rw [mongeKantorovichDist_def, ← ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    simpa [ENNReal.coe_nnreal_eq] using hle

/-- Whenever the Monge–Kantorovich topology on `TauCeti.stateSpace A` equals the weak-$*$
topology, `L.mongeKantorovichEDist` is automatically finite on all pairs of states (since
`TauCeti.stateSpace A` is convex, hence connected). -/
theorem mongeKantorovichEDist_lt_top_of_stateSpaceMetricTopology [StarOrderedRing A]
    (L : ExtendedLipSeminorm A)
    (htop :
      L.stateSpaceMetricTopology = (inferInstance : TopologicalSpace (TauCeti.stateSpace A)))
    (φ ψ : TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ.val ψ.val < ⊤ := by
  let S : Set (TauCeti.stateSpace A) := {χ | L.mongeKantorovichEDist φ.val χ.val < ⊤}
  have hopen_S : @IsOpen _ L.stateSpaceMetricTopology S := by
    rw [@EMetric.isOpen_iff (TauCeti.stateSpace A) S L.stateSpacePseudoEMetric]
    intro χ hχ
    refine ⟨1, zero_lt_one, fun ω hω ↦ ?_⟩
    have hω' : L.mongeKantorovichEDist χ.val ω.val < 1 :=
      L.mongeKantorovichEDist_comm ω.val χ.val ▸
        (@Metric.mem_eball _ L.stateSpacePseudoEMetric.toEDist χ ω 1).mp hω
    exact (L.mongeKantorovichEDist_triangle φ.val χ.val ω.val).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hχ, hω'.trans ENNReal.one_lt_top⟩)
  have hopen_Sc : @IsOpen _ L.stateSpaceMetricTopology Sᶜ := by
    rw [@EMetric.isOpen_iff (TauCeti.stateSpace A) Sᶜ L.stateSpacePseudoEMetric]
    intro χ hχ
    refine ⟨1, zero_lt_one, fun ω hω ↦ ?_⟩
    intro hlt
    apply hχ
    have hω' : L.mongeKantorovichEDist ω.val χ.val < 1 :=
      (@Metric.mem_eball _ L.stateSpacePseudoEMetric.toEDist χ ω 1).mp hω
    have htri : L.mongeKantorovichEDist φ.val χ.val ≤
        L.mongeKantorovichEDist φ.val ω.val + L.mongeKantorovichEDist ω.val χ.val :=
      L.mongeKantorovichEDist_triangle φ.val ω.val χ.val
    exact htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt, hω'.trans ENNReal.one_lt_top⟩)
  have hclopen_m : @IsClopen (TauCeti.stateSpace A) L.stateSpaceMetricTopology S :=
    ⟨@IsClosed.mk _ L.stateSpaceMetricTopology S hopen_Sc, hopen_S⟩
  have hclopen : IsClopen S :=
    @Eq.ndrec (TopologicalSpace (TauCeti.stateSpace A)) L.stateSpaceMetricTopology
      (fun t ↦ @IsClopen (TauCeti.stateSpace A) t S) hclopen_m _ htop
  let γ : Set.Icc (0 : ℝ) 1 → TauCeti.stateSpace A := fun t ↦
    ⟨(1 - (t : ℝ)) • φ.val + (t : ℝ) • ψ.val,
      TauCeti.convex_stateSpace φ.property ψ.property (sub_nonneg.mpr t.property.2) t.property.1
        (sub_add_cancel 1 (t : ℝ))⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have hfn : (fun t : Set.Icc (0 : ℝ) 1 ↦ (1 - (t : ℝ)) • φ.val + (t : ℝ) • ψ.val) =
        fun t : Set.Icc (0 : ℝ) 1 ↦
          ((1 - (t : ℝ) : ℝ) : ℂ) • φ.val + ((t : ℝ) : ℂ) • ψ.val := by
      funext t
      exact congrArg₂ (· + ·) (WeakDual.real_smul_eq_coe_smul _ _)
        (WeakDual.real_smul_eq_coe_smul _ _)
    rw [hfn]
    fun_prop
  have h0_mem : ⟨(0 : ℝ), le_rfl, zero_le_one⟩ ∈ γ ⁻¹' S := by
    have hγ0 : γ ⟨(0 : ℝ), le_rfl, zero_le_one⟩ = φ := by
      refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
      change (((1 - (0 : ℝ)) • φ.val + (0 : ℝ) • ψ.val) a) = φ.val a
      simp
    rw [Set.mem_preimage, hγ0]
    simp [S]
  have hsub : γ ⁻¹' S = Set.univ := (hclopen.preimage hγ_cont).eq_univ ⟨_, h0_mem⟩
  have h1_mem : ⟨(1 : ℝ), zero_le_one, le_rfl⟩ ∈ γ ⁻¹' S := hsub ▸ Set.mem_univ _
  have hγ1 : γ ⟨(1 : ℝ), zero_le_one, le_rfl⟩ = ψ := by
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
    change (((1 - (1 : ℝ)) • φ.val + (1 : ℝ) • ψ.val) a) = ψ.val a
    simp
  rw [Set.mem_preimage, hγ1] at h1_mem
  exact h1_mem

/-- The genuine `MetricSpace` on `TauCeti.stateSpace A` induced by `L.mongeKantorovichEDist`
when `L.IsCompactQuantumMetric` holds and `L.lipschitzSubmodule` is norm-dense in `A`
(exposed as a reducible definition to avoid a topology diamond with the subtype weak-$*$
topology). -/
@[expose, instance_reducible]
def stateSpaceMetricSpace (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A)) :
    MetricSpace (TauCeti.stateSpace A) :=
  @EMetricSpace.toMetricSpace (TauCeti.stateSpace A)
    (L.stateSpaceEMetric hdense)
    fun φ ψ ↦ (hcqms.1 φ.val φ.property ψ.val ψ.property).ne

/-- Distance formula for `ExtendedLipSeminorm.stateSpaceMetricSpace`. -/
@[simp]
theorem stateSpaceMetricSpace_dist (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A))
    (φ ψ : TauCeti.stateSpace A) :
    @dist _ (L.stateSpaceMetricSpace hcqms hdense).toDist φ ψ = L.mongeKantorovichDist φ ψ := rfl

/-- The `MetricSpace` `L.stateSpaceMetricSpace` induces the weak-$*$ subspace topology on
`TauCeti.stateSpace A`. -/
theorem stateSpaceMetricSpace_topologicalSpace_eq (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A)) :
    (L.stateSpaceMetricSpace hcqms hdense).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) :=
  hcqms.2

end StateSpaceTopology

section RieffelCriterion
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
private lemma apply_eq_re_of_mem_stateSpace {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) {x : A} (hx : IsSelfAdjoint x) : φ x = ((φ x).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (TauCeti.isSelfAdjoint_apply_of_mem_stateSpace hφ hx)).symm

private lemma apply_realPart_of_mem_stateSpace {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (x : A) : φ (ℜ x : A) = ((φ x).re : ℂ) := by
  rw [apply_eq_re_of_mem_stateSpace hφ (ℜ x).property,
    TauCeti.re_apply_realPart_of_mem_stateSpace hφ x]

private lemma sub_apply_sub_smul_one {φ ψ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (hψ : ψ ∈ TauCeti.stateSpace A) (a : A) (c : ℂ) :
    φ (a - c • (1 : A)) - ψ (a - c • (1 : A)) = φ a - ψ a := by
  rw [map_sub, map_sub, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul,
    TauCeti.map_one_of_mem_stateSpace hφ, TauCeti.map_one_of_mem_stateSpace hψ]
  ring

/-- Self-adjoint reduction: for states `φ, ψ ∈ TauCeti.stateSpace A` on a unital $C^*$-algebra `A`,
the Monge–Kantorovich extended distance `L.mongeKantorovichEDist φ ψ` is already attained over the
self-adjoint Lip-unit ball `L.selfAdjointUnitBall`. -/
theorem mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall
    (L : ExtendedLipSeminorm A) {φ ψ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (hψ : ψ ∈ TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ ψ =
      sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) := by
  refine le_antisymm (sSup_le ?_) (sSup_le fun _ ⟨a, ha, h⟩ ↦
    h ▸ nnnorm_sub_apply_le_mongeKantorovichEDist ha.2)
  rintro _ ⟨a, ha, rfl⟩; dsimp only
  set z : ℂ := φ a - ψ a
  rcases eq_or_ne z 0 with hz0 | hzne
  · rw [hz0]; simp
  · let u : ℂ := star z / ((‖z‖ : ℝ) : ℂ)
    have hnorm_z : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzne)
    have hu_nnnorm : (‖u‖₊ : ℝ≥0∞) = 1 :=
      ENNReal.coe_eq_one.mpr <| NNReal.eq (by simp [u, div_self (norm_ne_zero_iff.mpr hzne)])
    have huz : u * z = ((‖z‖ : ℝ) : ℂ) := by
      dsimp [u]; rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm_z]
    let b : A := (ℜ (u • a) : A)
    have hb_mem : b ∈ L.selfAdjointUnitBall := ⟨(ℜ (u • a)).property,
      (L.map_realPart_le (u • a)).trans
        ((L.map_smul u a).trans_le (by simpa [hu_nnnorm] using ha))⟩
    have hval : φ b - ψ b = ((‖z‖ : ℝ) : ℂ) := by
      rw [apply_realPart_of_mem_stateSpace hφ (u • a), apply_realPart_of_mem_stateSpace hψ (u • a)]
      have hlin : φ (u • a) - ψ (u • a) = u * z := by
        rw [_root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
      exact_mod_cast (show (φ (u • a)).re - (ψ (u • a)).re = ‖z‖ by
        rw [← Complex.sub_re, hlin, huz, Complex.ofReal_re])
    have hnn : (‖φ b - ψ b‖₊ : ℝ≥0∞) = (‖z‖₊ : ℝ≥0∞) := by
      congr 1; ext; change ‖φ b - ψ b‖ = ‖z‖
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact hnn ▸ le_sSup ⟨b, hb_mem, rfl⟩

/-- Quotient diameter bound: if every element `a ∈ L.selfAdjointUnitBall` lies within norm distance
`R` of scalar multiples of `1`, then `L.mongeKantorovichEDist φ ψ ≤ ENNReal.ofReal (2 * R)` for
all states `φ, ψ ∈ TauCeti.stateSpace A`. -/
theorem mongeKantorovichEDist_le_two_mul_of_quotient_bound (L : ExtendedLipSeminorm A) {R : ℝ}
    (hbound : ∀ a ∈ L.selfAdjointUnitBall,
      sInf ((fun c : ℂ ↦ ‖a - c • (1 : A)‖) '' Set.univ) ≤ R)
    {φ ψ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (hψ : ψ ∈ TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ ψ ≤ ENNReal.ofReal (2 * R) := by
  rw [mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall L hφ hψ]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩; dsimp only
  rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have hlt : sInf ((fun c : ℂ ↦ ‖a - c • (1 : A)‖) '' Set.univ) < R + ε / 2 :=
    (hbound a ha).trans_lt (by linarith)
  have hbdd : BddBelow ((fun c : ℂ ↦ ‖a - c • (1 : A)‖) '' Set.univ) :=
    ⟨0, by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_, ⟨c, -, rfl⟩, hc⟩ := (csInf_lt_iff hbdd (univ_nonempty.image _)).mp hlt
  calc ‖φ a - ψ a‖ = ‖φ (a - c • (1 : A)) - ψ (a - c • (1 : A))‖ := by
        rw [sub_apply_sub_smul_one hφ hψ a c]
    _ ≤ ‖φ (a - c • (1 : A))‖ + ‖ψ (a - c • (1 : A))‖ := norm_sub_le _ _
    _ ≤ ‖a - c • (1 : A)‖ + ‖a - c • (1 : A)‖ :=
        add_le_add (TauCeti.norm_apply_le_of_mem_stateSpace hφ _)
          (TauCeti.norm_apply_le_of_mem_stateSpace hψ _)
    _ < (R + ε / 2) + (R + ε / 2) := add_lt_add hc hc
    _ = 2 * R + ε := by ring

omit [StarOrderedRing A] in
private lemma metricTopology_le_weakStar (L : ExtendedLipSeminorm A)
    (hdense : Dense (L.lipschitzSubmodule : Set A))
    (hfin : ∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
      L.mongeKantorovichEDist φ ψ < ⊤) :
    L.stateSpaceMetricTopology ≤ (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) := by
  have hev : ∀ x : A, @Continuous (TauCeti.stateSpace A) ℂ L.stateSpaceMetricTopology _
      (fun φ ↦ φ.val x) := by
    intro x
    rw [@continuous_iff_continuousAt (TauCeti.stateSpace A) ℂ L.stateSpaceMetricTopology _]
    intro φ
    change Tendsto (fun ψ : TauCeti.stateSpace A ↦ ψ.val x)
      (@nhds (TauCeti.stateSpace A) L.stateSpaceMetricTopology φ) (𝓝 (φ.val x))
    rw [(@Metric.nhds_basis_eball (TauCeti.stateSpace A) φ L.stateSpacePseudoEMetric).tendsto_iff
      Metric.nhds_basis_ball]
    intro ε hε
    obtain ⟨a, ha_mem, hax⟩ := Metric.mem_closure_iff.mp
      (show x ∈ closure (L.lipschitzSubmodule : Set A) by rw [hdense.closure_eq]; exact mem_univ x)
      (ε / 3) (by positivity)
    rw [dist_eq_norm] at hax
    have ha_lt : L a < ⊤ := ha_mem
    rcases eq_zero_or_pos (L a) with ha0 | hapos
    · refine ⟨1, one_pos, fun ψ _ ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, show ψ.val x - φ.val x = ψ.val (x - a) - φ.val (x - a) by
        rw [map_sub, map_sub,
          apply_eq_of_map_eq_zero L (hfin ψ.val ψ.property φ.val φ.property) ha0]; ring]
      calc ‖ψ.val (x - a) - φ.val (x - a)‖ ≤ ‖ψ.val (x - a)‖ + ‖φ.val (x - a)‖ := norm_sub_le _ _
        _ ≤ ‖x - a‖ + ‖x - a‖ := add_le_add (TauCeti.norm_apply_le_of_mem_stateSpace ψ.property _)
            (TauCeti.norm_apply_le_of_mem_stateSpace φ.property _)
        _ < ε / 3 + ε / 3 := add_lt_add hax hax
        _ < ε := by linarith
    · let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 3) / L a
      refine ⟨δ, ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ha_lt.ne,
        fun ψ hψ ↦ ?_⟩
      have hmul_lt : L a * L.mongeKantorovichEDist ψ.val φ.val < ENNReal.ofReal (ε / 3) :=
        (ENNReal.mul_lt_mul_right hapos.ne' ha_lt.ne hψ).trans_eq
          (ENNReal.mul_div_cancel hapos.ne' ha_lt.ne)
      have ha_diff_enn :=
        (nnnorm_sub_apply_le_mul_mongeKantorovichEDist L ψ.val φ.val hapos ha_lt).trans_lt hmul_lt
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm] at ha_diff_enn
      have ha_diff := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp ha_diff_enn
      rw [Metric.mem_ball, dist_eq_norm,
        show ψ.val x - φ.val x = ψ.val (x - a) + (ψ.val a - φ.val a) - φ.val (x - a) by
          rw [map_sub, map_sub]; ring]
      have h1 := (TauCeti.norm_apply_le_of_mem_stateSpace ψ.property (x - a)).trans_lt hax
      have h3 := (TauCeti.norm_apply_le_of_mem_stateSpace φ.property (x - a)).trans_lt hax
      have h4 := (norm_sub_le (ψ.val (x - a) + (ψ.val a - φ.val a)) (φ.val (x - a))).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      linarith
  have hval : @Continuous (TauCeti.stateSpace A) (WeakDual ℂ A) L.stateSpaceMetricTopology _
      Subtype.val :=
    @WeakDual.continuous_of_continuous_eval (TauCeti.stateSpace A) ℂ A _ _ _ _ _ _ _
      L.stateSpaceMetricTopology Subtype.val hev
  rw [TopologicalSpace.le_def]
  rintro s hs
  obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hs
  exact @IsOpen.preimage (TauCeti.stateSpace A) (WeakDual ℂ A) L.stateSpaceMetricTopology _
    Subtype.val hval U hU_open

/-- Sufficiency in Rieffel's compact quantum metric space criterion: if `L.lipschitzSubmodule` is
norm-dense in `A` and `L.centeredSelfAdjointUnitBall μ` is norm-totally bounded for a functional
`μ : WeakDual ℂ A`, then `L.IsCompactQuantumMetric` holds and `L.mongeKantorovichEDist` is
uniformly bounded on `TauCeti.stateSpace A × TauCeti.stateSpace A`. -/
theorem isCompactQuantumMetric_of_totallyBounded
    (L : ExtendedLipSeminorm A) (hdense : Dense (L.lipschitzSubmodule : Set A))
    {μ : WeakDual ℂ A} (htb : TotallyBounded (L.centeredSelfAdjointUnitBall μ)) :
    L.IsCompactQuantumMetric ∧
      ∃ B : ℝ≥0, ∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
        L.mongeKantorovichEDist φ ψ ≤ B := by
  obtain ⟨C, hC⟩ := htb.isBounded.subset_closedBall (0 : A)
  let R : ℝ := max C 0
  have hquot : ∀ a ∈ L.selfAdjointUnitBall,
      sInf ((fun c : ℂ ↦ ‖a - c • (1 : A)‖) '' Set.univ) ≤ R := by
    intro a ha
    have hmem : a - μ a • (1 : A) ∈ Metric.closedBall (0 : A) C := hC ⟨a, ha, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hbdd : BddBelow ((fun c : ℂ ↦ ‖a - c • (1 : A)‖) '' Set.univ) :=
      ⟨0, by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _⟩
    exact (csInf_le hbdd (mem_image_of_mem _ (mem_univ (μ a)))).trans
      (hmem.trans (le_max_left C 0))
  let B : ℝ≥0 := ⟨2 * R, mul_nonneg zero_le_two (le_max_right C 0)⟩
  have hB_bound : ∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
      L.mongeKantorovichEDist φ ψ ≤ B := fun φ hφ ψ hψ ↦ by
    rw [ENNReal.coe_nnreal_eq]
    exact mongeKantorovichEDist_le_two_mul_of_quotient_bound L hquot hφ hψ
  have hfin : ∀ φ ∈ TauCeti.stateSpace A, ∀ ψ ∈ TauCeti.stateSpace A,
      L.mongeKantorovichEDist φ ψ < ⊤ := fun φ hφ ψ hψ ↦
    (hB_bound φ hφ ψ hψ).trans_lt ENNReal.coe_lt_top
  refine ⟨⟨hfin, le_antisymm (metricTopology_le_weakStar L hdense hfin) ?_⟩, B, hB_bound⟩
  rw [TopologicalSpace.le_def]
  intro s hs
  rw [isOpen_iff_mem_nhds]
  intro φ hφs
  obtain ⟨ε, hε, hεs⟩ :=
    (@Metric.nhds_basis_eball (TauCeti.stateSpace A) φ L.stateSpacePseudoEMetric).mem_iff.mp
      ((@isOpen_iff_mem_nhds (TauCeti.stateSpace A) L.stateSpaceMetricTopology s).mp hs φ hφs)
  obtain ⟨r : ℝ≥0, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0)
  have hr3_pos : (0 : ℝ) < (r : ℝ) / 3 := by positivity
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (r / 3) hr3_pos
  have hnhds : ∀ᶠ ψ : TauCeti.stateSpace A in 𝓝 φ, ∀ b ∈ t, ‖ψ.val b - φ.val b‖ < (r : ℝ) / 3 := by
    rw [ht_fin.eventually_all]
    intro b _
    exact (continuous_norm.comp ((WeakDual.continuous_eval continuous_subtypeVal b).sub
      continuous_const)).tendsto φ (gt_mem_nhds (by simpa using hr3_pos))
  filter_upwards [hnhds] with ψ hψ
  refine hεs (lt_of_le_of_lt ?_ hrε)
  change L.mongeKantorovichEDist ψ.val φ.val ≤ r
  rw [mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall L ψ.property φ.property]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩; dsimp only
  let b : A := a - μ a • (1 : A)
  obtain ⟨b₀, hb₀t, hdist_b⟩ := mem_iUnion₂.mp (ht_cov ⟨a, ha, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hdist_b
  refine ENNReal.coe_le_coe.mpr ?_
  change ‖ψ.val a - φ.val a‖ ≤ r
  rw [← sub_apply_sub_smul_one ψ.property φ.property a (μ a),
    show ψ.val b - φ.val b = ψ.val (b - b₀) + (ψ.val b₀ - φ.val b₀) - φ.val (b - b₀) by
      rw [map_sub ψ.val b b₀, map_sub φ.val b b₀]; ring]
  have h1 := (TauCeti.norm_apply_le_of_mem_stateSpace ψ.property (b - b₀)).trans hdist_b.le
  have h2 := (hψ b₀ hb₀t).le
  have h3 := (TauCeti.norm_apply_le_of_mem_stateSpace φ.property (b - b₀)).trans hdist_b.le
  have h4 := (norm_sub_le (ψ.val (b - b₀) + (ψ.val b₀ - φ.val b₀)) (φ.val (b - b₀))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Necessity in Rieffel's compact quantum metric space criterion: if `L.IsCompactQuantumMetric`
holds on a unital $C^*$-algebra `A`, then for every state `ν ∈ TauCeti.stateSpace A` the
`ν`-centered self-adjoint Lip-unit ball `L.centeredSelfAdjointUnitBall ν` is norm-totally bounded
in `A`. -/
theorem totallyBounded_of_isCompactQuantumMetric
    (L : ExtendedLipSeminorm A) (hcqms : L.IsCompactQuantumMetric)
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    TotallyBounded (L.centeredSelfAdjointUnitBall ν) := by
  have hcomp_state : CompactSpace (TauCeti.stateSpace A) :=
    isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace
  obtain ⟨hfin, htop⟩ := hcqms
  let pm := L.stateSpacePseudoEMetric
  let S : Set A := L.centeredSelfAdjointUnitBall ν
  have hS_sa : ∀ b ∈ S, IsSelfAdjoint b := by
    rintro _ ⟨a, ⟨ha_sa, _⟩, rfl⟩
    have hνa : IsSelfAdjoint (ν a) := TauCeti.isSelfAdjoint_apply_of_mem_stateSpace hν ha_sa
    exact ha_sa.sub (by rw [IsSelfAdjoint, star_smul, star_one, hνa.star_eq])
  have hS0 : ∀ b ∈ S, (ν b).re = 0 := by
    rintro _ ⟨a, _, rfl⟩
    rw [map_sub, _root_.map_smul, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hν,
      mul_one, sub_self, Complex.zero_re]
  have hSlip : ∀ b ∈ S, ∀ φ ψ : TauCeti.stateSpace A,
      ENNReal.ofReal |(φ.val b).re - (ψ.val b).re| ≤ L.mongeKantorovichEDist φ.val ψ.val := by
    rintro _ ⟨a, ⟨_, ha_le⟩, rfl⟩ φ ψ
    rw [← Complex.sub_re, sub_apply_sub_smul_one φ.property ψ.property a (ν a)]
    calc ENNReal.ofReal |(φ.val a - ψ.val a).re|
        ≤ ENNReal.ofReal ‖φ.val a - ψ.val a‖ := ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
      _ = (‖φ.val a - ψ.val a‖₊ : ℝ≥0∞) := by rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      _ ≤ L.mongeKantorovichEDist φ.val ψ.val := nnnorm_sub_apply_le_mongeKantorovichEDist ha_le
  let Φ : A → ((TauCeti.stateSpace A) →ᵇ ℝ) := fun x ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun φ ↦ (φ.val x).re,
        Complex.continuous_re.comp (WeakDual.continuous_eval continuous_subtypeVal x)⟩
  have hΦ_apply : ∀ (x : A) (φ : TauCeti.stateSpace A), Φ x φ = (φ.val x).re := fun _ _ ↦ rfl
  have hΦ_dist : ∀ b₁ ∈ S, ∀ b₂ ∈ S, dist (Φ b₁) (Φ b₂) = dist b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂
    have hsub_sa : IsSelfAdjoint (b₁ - b₂) := (hS_sa b₁ hb₁).sub (hS_sa b₂ hb₂)
    have : IsStarNormal (b₁ - b₂) := hsub_sa.isStarNormal
    rw [dist_eq_norm b₁ b₂]
    refine le_antisymm ?_ ?_
    · refine (BoundedContinuousFunction.dist_le (norm_nonneg (b₁ - b₂))).mpr fun φ ↦ ?_
      rw [hΦ_apply, hΦ_apply, Real.dist_eq, ← Complex.sub_re, ← map_sub]
      have habs : |(φ.val (b₁ - b₂)).re| = ‖φ.val (b₁ - b₂)‖ := by
        conv_rhs => rw [apply_eq_re_of_mem_stateSpace φ.property hsub_sa, Complex.norm_real,
          Real.norm_eq_abs]
      rw [habs]
      exact TauCeti.norm_apply_le_of_mem_stateSpace φ.property _
    · rw [TauCeti.norm_eq_iSup_norm_apply_stateSpace_of_isStarNormal (b₁ - b₂)]
      have : Nonempty (TauCeti.stateSpace A) := ⟨⟨ν, hν⟩⟩
      refine ciSup_le fun φ ↦ ?_
      have habs : ‖φ.val (b₁ - b₂)‖ = dist (Φ b₁ φ) (Φ b₂ φ) := by
        rw [hΦ_apply, hΦ_apply, Real.dist_eq, ← Complex.sub_re, ← map_sub]
        conv_lhs => rw [apply_eq_re_of_mem_stateSpace φ.property hsub_sa, Complex.norm_real,
          Real.norm_eq_abs]
      rw [habs]; exact BoundedContinuousFunction.dist_coe_le_dist φ
  have hopen_ball : ∀ (φ : TauCeti.stateSpace A) (ε : ℝ≥0∞),
      IsOpen {ψ : TauCeti.stateSpace A | L.mongeKantorovichEDist φ.val ψ.val < ε} := by
    intro φ ε
    have heq : {ψ : TauCeti.stateSpace A | L.mongeKantorovichEDist φ.val ψ.val < ε} =
        @Metric.eball (TauCeti.stateSpace A) pm.toEDist φ ε := by
      ext ψ; simp only [Set.mem_ofPred_eq, Metric.mem_eball]
      change L.mongeKantorovichEDist φ.val ψ.val < ε ↔ L.mongeKantorovichEDist ψ.val φ.val < ε
      rw [L.mongeKantorovichEDist_comm]
    rw [heq]
    exact @Eq.ndrec (TopologicalSpace (TauCeti.stateSpace A)) L.stateSpaceMetricTopology
      (fun τ ↦ @IsOpen (TauCeti.stateSpace A) τ
        (@Metric.eball (TauCeti.stateSpace A) pm.toEDist φ ε))
      (@Metric.isOpen_eball (TauCeti.stateSpace A) φ pm ε)
      (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) htop
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun φ : TauCeti.stateSpace A ↦
      {ψ : TauCeti.stateSpace A | L.mongeKantorovichEDist φ.val ψ.val < 1})
    (fun φ ↦ hopen_ball φ 1) fun φ _ ↦ mem_iUnion.mpr ⟨φ, by simp⟩
  let fsup : TauCeti.stateSpace A → ℝ≥0∞ := fun ω ↦ L.mongeKantorovichEDist ω.val ν
  let D : ℝ≥0∞ := t.sup fsup + 1
  have hD_lt : D < ⊤ := ENNReal.add_lt_top.mpr
    ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr ENNReal.top_ne_zero)).mpr fun φ _ ↦
      hfin φ.val φ.property ν hν, ENNReal.one_lt_top⟩
  let M : ℝ := D.toReal
  have hD_le : ∀ φ : TauCeti.stateSpace A, L.mongeKantorovichEDist φ.val ν ≤ ENNReal.ofReal M := by
    intro φ; rw [ENNReal.ofReal_toReal hD_lt.ne]
    obtain ⟨χ, hχt, hχφ⟩ := mem_iUnion₂.mp (ht (mem_univ φ))
    calc L.mongeKantorovichEDist φ.val ν
        ≤ L.mongeKantorovichEDist φ.val χ.val + L.mongeKantorovichEDist χ.val ν :=
          L.mongeKantorovichEDist_triangle φ.val χ.val ν
      _ = L.mongeKantorovichEDist χ.val φ.val + fsup χ := by rw [L.mongeKantorovichEDist_comm]
      _ ≤ 1 + t.sup fsup := add_le_add (le_of_lt hχφ) (Finset.le_sup hχt)
      _ = D := add_comm _ _
  have hin_s : ∀ (f : (TauCeti.stateSpace A) →ᵇ ℝ) (φ : TauCeti.stateSpace A),
      f ∈ Φ '' S → f φ ∈ Metric.closedBall (0 : ℝ) M := by
    rintro _ φ ⟨b, hb, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hΦ_apply,
      ← sub_zero (φ.val b).re, ← hS0 b hb]
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((hSlip b hb φ ⟨ν, hν⟩).trans (hD_le φ))
  have hequi : Equicontinuous ((↑) : (Φ '' S) → TauCeti.stateSpace A → ℝ) := by
    intro φ; rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
    refine ⟨{ψ : TauCeti.stateSpace A | L.mongeKantorovichEDist φ.val ψ.val < ENNReal.ofReal
      (ε / 3)},
      IsOpen.mem_nhds (hopen_ball φ _) (by simp [hε]), ?_⟩
    rintro ψ₁ hψ₁ ψ₂ hψ₂ ⟨_, ⟨b, hb, rfl⟩⟩
    have hd12 : L.mongeKantorovichEDist ψ₁.val ψ₂.val < ENNReal.ofReal (2 * ε / 3) := by
      calc L.mongeKantorovichEDist ψ₁.val ψ₂.val
          ≤ L.mongeKantorovichEDist ψ₁.val φ.val + L.mongeKantorovichEDist φ.val ψ₂.val :=
            L.mongeKantorovichEDist_triangle _ _ _
        _ = L.mongeKantorovichEDist φ.val ψ₁.val + L.mongeKantorovichEDist φ.val ψ₂.val := by
            rw [L.mongeKantorovichEDist_comm ψ₁.val φ.val]
        _ < ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := ENNReal.add_lt_add hψ₁ hψ₂
        _ = ENNReal.ofReal (2 * ε / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
      ((hSlip b hb ψ₁ ψ₂).trans_lt hd12)
    change dist (Φ b ψ₁) (Φ b ψ₂) < ε
    rw [hΦ_apply, hΦ_apply, Real.dist_eq]; linarith
  have hcomp_cl : IsCompact (closure (Φ '' S)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) (Φ '' S) hin_s hequi
  have hΦ_iso : Isometry (S.domRestrict Φ) :=
    Isometry.of_dist_eq fun b₁ b₂ ↦ hΦ_dist b₁ b₁.property b₂ b₂.property
  have htb_univ : TotallyBounded (univ : Set S) :=
    (totallyBounded_image_iff hΦ_iso.isUniformInducing).mp (by
      rw [image_univ, range_domRestrict]
      exact totallyBounded_closure.mp hcomp_cl.totallyBounded)
  simpa using htb_univ.image isUniformEmbedding_subtypeVal.uniformContinuous

/-- **Rieffel's Compact Quantum Metric Space Criterion**: for an extended Lip-seminorm `L` on a
unital $C^*$-algebra `A` with norm-dense Lipschitz domain and a base state
`μ ∈ TauCeti.stateSpace A`, `L.IsCompactQuantumMetric` holds if and only if the `μ`-centered
self-adjoint Lip-unit ball `L.centeredSelfAdjointUnitBall μ` is norm-totally bounded in `A`. -/
theorem isCompactQuantumMetric_iff_totallyBounded
    (L : ExtendedLipSeminorm A) (hdense : Dense (L.lipschitzSubmodule : Set A))
    {μ : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) :
    L.IsCompactQuantumMetric ↔ TotallyBounded (L.centeredSelfAdjointUnitBall μ) :=
  ⟨fun hcqms ↦ totallyBounded_of_isCompactQuantumMetric L hcqms hμ,
    fun htb ↦ (isCompactQuantumMetric_of_totallyBounded L hdense htb).1⟩

end RieffelCriterion

end ExtendedLipSeminorm

section TwoPointWitness

/-- The discrete two-point Lip-seminorm `L (z, w) = ‖z - w‖₊` on the unital $C^*$-algebra
`ℂ × ℂ`. -/
@[expose]
def twoPointLipSeminorm : ExtendedLipSeminorm (ℂ × ℂ) where
  toFun p := (‖p.1 - p.2‖₊ : ℝ≥0∞)
  map_zero' := by simp
  map_add_le' p q := mod_cast (show ‖(p.1 + q.1) - (p.2 + q.2)‖₊ ≤ ‖p.1 - p.2‖₊ + ‖q.1 - q.2‖₊ by
    simpa [add_sub_add_comm] using nnNorm_add_le (p.1 - p.2) (q.1 - q.2))
  map_smul_eq_mul' c p := by simp [← mul_sub, ENNReal.coe_mul]
  map_star' p := congrArg ENNReal.ofNNReal
    (show ‖star p.1 - star p.2‖₊ = ‖p.1 - p.2‖₊ by rw [← star_sub, nnNorm_star])

/-- Evaluation formula for `twoPointLipSeminorm`. -/
@[simp, grind =]
theorem twoPointLipSeminorm_apply (p : ℂ × ℂ) : twoPointLipSeminorm p = (‖p.1 - p.2‖₊ : ℝ≥0∞) := rfl

/-- `twoPointLipSeminorm` vanishes on the identity `(1, 1)` of `ℂ × ℂ`. -/
theorem vanishesOnScalars_twoPointLipSeminorm : twoPointLipSeminorm.VanishesOnScalars := by
  simp

/-- `twoPointLipSeminorm` satisfies the Leibniz inequality on `ℂ × ℂ`. -/
theorem isLeibniz_twoPointLipSeminorm : twoPointLipSeminorm.IsLeibniz := by
  intro p q; simp only [twoPointLipSeminorm_apply]
  exact_mod_cast (show ‖p.1 * q.1 - p.2 * q.2‖ ≤ ‖p‖ * ‖q.1 - q.2‖ + ‖p.1 - p.2‖ * ‖q‖ by
    rw [show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + (p.1 - p.2) * q.2 by ring]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ‖p.1‖ ‖p.2‖) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right ‖q.1‖ ‖q.2‖) (norm_nonneg _))))

/-- The Lipschitz domain of `twoPointLipSeminorm` is the entire algebra `ℂ × ℂ`, hence dense. -/
theorem dense_lipschitzSubmodule_twoPointLipSeminorm :
    Dense (twoPointLipSeminorm.lipschitzSubmodule : Set (ℂ × ℂ)) := by
  refine dense_iff_closure_eq.mpr ?_
  rw [show (twoPointLipSeminorm.lipschitzSubmodule : Set (ℂ × ℂ)) = univ by
    ext p; simp [ENNReal.coe_lt_top], closure_univ]

/-- The first coordinate projection state `(z, w) ↦ z` on `ℂ × ℂ`. -/
def fstTwoPointState : WeakDual ℂ (ℂ × ℂ) := StrongDual.toWeakDual (.fst ℂ ℂ ℂ)

/-- The second coordinate projection state `(z, w) ↦ w` on `ℂ × ℂ`. -/
def sndTwoPointState : WeakDual ℂ (ℂ × ℂ) := StrongDual.toWeakDual (.snd ℂ ℂ ℂ)

/-- Evaluation formula for `fstTwoPointState`. -/
@[simp, grind =] theorem fstTwoPointState_apply (p : ℂ × ℂ) : fstTwoPointState p = p.1 := by rfl

/-- Evaluation formula for `sndTwoPointState`. -/
@[simp, grind =] theorem sndTwoPointState_apply (p : ℂ × ℂ) : sndTwoPointState p = p.2 := by rfl

/-- `fstTwoPointState` belongs to `TauCeti.stateSpace (ℂ × ℂ)`. -/
theorem fstTwoPointState_mem_stateSpace : fstTwoPointState ∈ TauCeti.stateSpace (ℂ × ℂ) :=
  TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ha.1, rfl⟩

/-- `sndTwoPointState` belongs to `TauCeti.stateSpace (ℂ × ℂ)`. -/
theorem sndTwoPointState_mem_stateSpace : sndTwoPointState ∈ TauCeti.stateSpace (ℂ × ℂ) :=
  TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ha.2, rfl⟩

/-- The Monge–Kantorovich distance between the two coordinate states of `ℂ × ℂ` under
`twoPointLipSeminorm` is `1`. -/
theorem mongeKantorovichEDist_twoPointLipSeminorm_fst_snd :
    twoPointLipSeminorm.mongeKantorovichEDist fstTwoPointState sndTwoPointState = 1 := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩; simpa using hp
  · simpa using twoPointLipSeminorm.nnnorm_sub_apply_le_mongeKantorovichEDist
      (φ := fstTwoPointState) (ψ := sndTwoPointState)
      (show ((1 : ℂ), (0 : ℂ)) ∈ twoPointLipSeminorm.closedUnitBall by simp)

/-- `twoPointLipSeminorm` makes `ℂ × ℂ` a compact quantum metric space (positive witness). -/
theorem isCompactQuantumMetric_twoPointLipSeminorm :
    twoPointLipSeminorm.IsCompactQuantumMetric := by
  rw [twoPointLipSeminorm.isCompactQuantumMetric_iff_totallyBounded
    dense_lipschitzSubmodule_twoPointLipSeminorm fstTwoPointState_mem_stateSpace]
  refine (isCompact_closedBall (0 : ℂ × ℂ) 1).totallyBounded.subset ?_
  rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖p - fstTwoPointState p • (1 : ℂ × ℂ)‖ ≤ 1
  rw [show p - fstTwoPointState p • (1 : ℂ × ℂ) = (0, p.2 - p.1) by ext <;> simp,
    Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_sub_rev]
  rw [twoPointLipSeminorm_apply] at hp
  exact_mod_cast hp

/-- The zero extended Lip-seminorm on `ℂ × ℂ` is **not** a compact quantum metric space, since
its closed unit ball is all of `ℂ × ℂ` and the Monge–Kantorovich distance between distinct
coordinate states is `⊤` (negative witness). -/
theorem not_isCompactQuantumMetric_zero_twoPoint :
    ¬ (0 : ExtendedLipSeminorm (ℂ × ℂ)).IsCompactQuantumMetric := by
  rintro ⟨hfin, _⟩
  refine (hfin fstTwoPointState fstTwoPointState_mem_stateSpace
    sndTwoPointState sndTwoPointState_mem_stateSpace).ne ?_
  by_contra hne_top
  obtain ⟨n : ℕ, hn⟩ := ENNReal.exists_nat_gt hne_top
  let p : ℂ × ℂ := ((n : ℂ), 0)
  have hle := (0 : ExtendedLipSeminorm (ℂ × ℂ)).nnnorm_sub_apply_le_mongeKantorovichEDist
    (φ := fstTwoPointState) (ψ := sndTwoPointState)
    (show p ∈ (0 : ExtendedLipSeminorm (ℂ × ℂ)).closedUnitBall by simp)
  rw [show (‖fstTwoPointState p - sndTwoPointState p‖₊ : ℝ≥0∞) = n by simp [p]] at hle
  exact not_lt_of_ge hle hn

/-- The coordinate-sum extended Lip-seminorm `L (z, w) = ‖z + w‖₊` on the unital $C^*$-algebra
`ℂ × ℂ`, witnessing that an extended Lip-seminorm need not be Leibniz or vanish on scalars. -/
def sumTwoPointLipSeminorm : ExtendedLipSeminorm (ℂ × ℂ) where
  toFun p := (‖p.1 + p.2‖₊ : ℝ≥0∞)
  map_zero' := by simp
  map_add_le' p q := mod_cast (show ‖(p.1 + q.1) + (p.2 + q.2)‖₊ ≤ ‖p.1 + p.2‖₊ + ‖q.1 + q.2‖₊ by
    simpa [add_add_add_comm] using nnNorm_add_le (p.1 + p.2) (q.1 + q.2))
  map_smul_eq_mul' c p := by simp [← mul_add, ENNReal.coe_mul]
  map_star' p := congrArg ENNReal.ofNNReal
    (show ‖star p.1 + star p.2‖₊ = ‖p.1 + p.2‖₊ by rw [← star_add, nnNorm_star])

/-- Evaluation formula for `sumTwoPointLipSeminorm`. -/
@[simp, grind =]
theorem sumTwoPointLipSeminorm_apply (p : ℂ × ℂ) :
    sumTwoPointLipSeminorm p = (‖p.1 + p.2‖₊ : ℝ≥0∞) := by rfl

/-- `sumTwoPointLipSeminorm` does **not** satisfy the Leibniz inequality on `ℂ × ℂ`, evaluated at
`a = b = (1, -1)` (negative witness). -/
theorem not_isLeibniz_sumTwoPointLipSeminorm : ¬ sumTwoPointLipSeminorm.IsLeibniz := by
  intro h
  have hle := h ((1 : ℂ), (-1 : ℂ)) ((1 : ℂ), (-1 : ℂ))
  have hpos : (0 : ℝ≥0∞) < sumTwoPointLipSeminorm (((1 : ℂ), (-1 : ℂ)) * ((1 : ℂ), (-1 : ℂ))) := by
    simp only [sumTwoPointLipSeminorm_apply, Prod.fst_mul, Prod.snd_mul, mul_one, mul_neg,
      neg_neg]
    norm_num
  have hrhs :
      (‖((1 : ℂ), (-1 : ℂ))‖₊ : ℝ≥0∞) * sumTwoPointLipSeminorm ((1 : ℂ), (-1 : ℂ)) +
        sumTwoPointLipSeminorm ((1 : ℂ), (-1 : ℂ)) * (‖((1 : ℂ), (-1 : ℂ))‖₊ : ℝ≥0∞) = 0 := by
    simp
  exact not_lt_of_ge (hle.trans_eq hrhs) hpos

/-- `sumTwoPointLipSeminorm` does **not** vanish on scalars, since it takes a nonzero value at the
identity `(1, 1)` of `ℂ × ℂ` (negative witness). -/
theorem not_vanishesOnScalars_sumTwoPointLipSeminorm :
    ¬ sumTwoPointLipSeminorm.VanishesOnScalars := by
  rw [ExtendedLipSeminorm.vanishesOnScalars_iff]
  change (‖(1 : ℂ) + 1‖₊ : ℝ≥0∞) ≠ 0
  norm_num

end TwoPointWitness

end CStarAlgebra
