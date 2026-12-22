module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.UnitInterval

/-!
# Weights, Semi-Cyclic GNS Construction, and Norm Lower Semicontinuity on $C^*$-Algebras

This module develops the foundational theory of weights on possibly non-unital complex
$C^*$-algebras `A`:
* `CStarAlgebra.IsSubadditiveWeight` and `CStarAlgebra.IsWeight`: subadditive and additive
  weights $\varphi : A \to [0, \infty]$ on the positive cone $A_+$, with positive real homogeneity
  and monotonicity.
* `CStarAlgebra.weightLeftIdeal`, `CStarAlgebra.weightDomain`, and
  `CStarAlgebra.weightLinearOnDomain`: the left ideal
  $\mathfrak{N}_\varphi = \{x \in A : \varphi(x^* x) < \infty\}$, its $*$-subalgebra domain
  $\mathfrak{M}_\varphi = \mathrm{span}_{\mathbb{C}}\{y^* x : x, y \in \mathfrak{N}_\varphi\}$
  (satisfying $\mathfrak{M}_\varphi \cap A_+ = \{a \in A_+ : \varphi(a) < \infty\}$), and the
  unique positive linear extension $\dot{\varphi} : \mathfrak{M}_\varphi \to \mathbb{C}$.
* `CStarAlgebra.WeightPreGNS`, `CStarAlgebra.WeightGNSSpace`, `CStarAlgebra.weightGNSMap`, and
  `CStarAlgebra.weightGNSRep`: the semi-cyclic Gelfand–Naimark–Segal Hilbert space
  $\mathcal{H}_\varphi$, canonical dense-range map
  $\Lambda_\varphi : \mathfrak{N}_\varphi \to \mathcal{H}_\varphi$, and nondegenerate
  $*$-representation $\pi_\varphi : A \to \mathcal{B}(\mathcal{H}_\varphi)$.
* `CStarAlgebra.IsNormLowerSemicontinuous` and
  `CStarAlgebra.isNormLowerSemicontinuous_of_isClosed_graph_weightGNSMap`: norm lower
  semicontinuity of $\varphi$ on $A_+$ and the closed-graph criterion via $\Lambda_\varphi$.
* `CStarAlgebra.weightOfPositiveLinearMap` and concrete witnesses for norm lower semicontinuous
  and non-lower-semicontinuous weights.

## Main declarations

* `CStarAlgebra.IsSubadditiveWeight`, `CStarAlgebra.isSubadditiveWeight_def`,
  `CStarAlgebra.isSubadditiveWeight_iff`
* `CStarAlgebra.IsWeight`, `CStarAlgebra.isWeight_def`, `CStarAlgebra.isWeight_iff`,
  `CStarAlgebra.IsWeight.isSubadditiveWeight`, `CStarAlgebra.IsWeight.mono`,
  `CStarAlgebra.IsWeight.smul_real`
* `CStarAlgebra.weightLeftIdeal`, `CStarAlgebra.mem_weightLeftIdeal_iff`,
  `CStarAlgebra.mul_mem_weightLeftIdeal`, `CStarAlgebra.le_norm_sq_mul_weightLeftIdeal`
* `CStarAlgebra.weightDomain`, `CStarAlgebra.star_mul_mem_weightDomain`,
  `CStarAlgebra.mem_weightDomain_of_nonneg_of_lt_top`,
  `CStarAlgebra.lt_top_of_mem_weightDomain_of_nonneg`
* `CStarAlgebra.weightLinearOnDomain`, `CStarAlgebra.weightLinearOnDomain_apply_nonneg`
* `CStarAlgebra.WeightPreGNS`, `CStarAlgebra.WeightGNSSpace`, `CStarAlgebra.weightGNSMap`,
  `CStarAlgebra.inner_weightGNSMap`, `CStarAlgebra.norm_sq_weightGNSMap`,
  `CStarAlgebra.denseRange_weightGNSMap`, `CStarAlgebra.weightGNSRep`,
  `CStarAlgebra.weightGNSRep_apply_weightGNSMap`
* `CStarAlgebra.IsNormLowerSemicontinuous`, `CStarAlgebra.isNormLowerSemicontinuous_def`,
  `CStarAlgebra.isNormLowerSemicontinuous_iff`,
  `CStarAlgebra.IsNormLowerSemicontinuous.le_liminf`,
  `CStarAlgebra.isNormLowerSemicontinuous_iff_forall_tendsto`,
  `CStarAlgebra.isNormLowerSemicontinuous_iff_isClosed_sublevel`,
  `CStarAlgebra.isNormLowerSemicontinuous_of_isClosed_graph_weightGNSMap`
* `CStarAlgebra.weightOfPositiveLinearMap`,
  `CStarAlgebra.isNormLowerSemicontinuous_weightOfPositiveLinearMap`

## References

* David P. Blecher, Ikhan Choi, *A solution to Haagerup's problem: Normality of weights is
  commutatively determined*, arXiv:2610.35774 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProductSpace NNReal

namespace CStarAlgebra

/-! ### Subadditive Weights and Weights -/

section WeightDefs

/-- A map `φ : A → ℝ≥0∞` on a possibly non-unital complex $C^*$-algebra `A` is a **subadditive
weight** if it vanishes at `0` and is monotone, subadditive, and $\mathbb{R}_{\ge 0}$-positively
homogeneous on the positive cone `A₊ = {x : A | 0 ≤ x}`. -/
@[expose] def IsSubadditiveWeight (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) : Prop :=
  φ 0 = 0 ∧
    (∀ {x y : A}, 0 ≤ x → x ≤ y → φ x ≤ φ y) ∧
    (∀ {x y : A}, 0 ≤ x → 0 ≤ y → φ (x + y) ≤ φ x + φ y) ∧
    (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)

/-- Definitional unfolding of `CStarAlgebra.IsSubadditiveWeight`. -/
theorem isSubadditiveWeight_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) :
    IsSubadditiveWeight A φ = (
      φ 0 = 0 ∧
      (∀ {x y : A}, 0 ≤ x → x ≤ y → φ x ≤ φ y) ∧
      (∀ {x y : A}, 0 ≤ x → 0 ≤ y → φ (x + y) ≤ φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)) := rfl

/-- Defining equivalence for `CStarAlgebra.IsSubadditiveWeight`. -/
@[grind =]
theorem isSubadditiveWeight_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {φ : A → ℝ≥0∞} :
    IsSubadditiveWeight A φ ↔
      φ 0 = 0 ∧
      (∀ {x y : A}, 0 ≤ x → x ≤ y → φ x ≤ φ y) ∧
      (∀ {x y : A}, 0 ≤ x → 0 ≤ y → φ (x + y) ≤ φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x) := Iff.rfl

namespace IsSubadditiveWeight

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] {φ : A → ℝ≥0∞}

/-- A subadditive weight vanishes at `0`. -/
theorem map_zero (hφ : IsSubadditiveWeight A φ) : φ 0 = 0 := hφ.1

/-- Monotonicity of a subadditive weight on `A₊`. -/
theorem mono (hφ : IsSubadditiveWeight A φ) {x y : A} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ x ≤ φ y := hφ.2.1 hx hxy

/-- Subadditivity of a subadditive weight on `A₊`. -/
theorem map_add_le (hφ : IsSubadditiveWeight A φ) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    φ (x + y) ≤ φ x + φ y := hφ.2.2.1 hx hy

/-- Positive $\mathbb{R}_{\ge 0}$-homogeneity of a subadditive weight on `A₊`. -/
theorem map_smul (hφ : IsSubadditiveWeight A φ) (r : ℝ≥0) {x : A} (hx : 0 ≤ x) :
    φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x := hφ.2.2.2 r hx

/-- Positive $\mathbb{R}_{\ge 0}$-homogeneity of a subadditive weight under real scalar
multiplication. -/
theorem smul_real (hφ : IsSubadditiveWeight A φ) {r : ℝ} (hr : 0 ≤ r) {x : A} (hx : 0 ≤ x) :
    φ (r • x) = ENNReal.ofReal r * φ x := by
  lift r to ℝ≥0 using hr
  have hsm : (r : ℝ) • x = (r : ℂ) • x := by rw [← Complex.coe_smul]
  rw [hsm, hφ.map_smul r hx, ENNReal.ofReal_coe_nnreal]

end IsSubadditiveWeight

/-- A map `φ : A → ℝ≥0∞` on a possibly non-unital complex $C^*$-algebra `A` is a **weight** if it
vanishes at `0` and is additive and $\mathbb{R}_{\ge 0}$-positively homogeneous on the positive
cone `A₊ = {x : A | 0 ≤ x}`. -/
@[expose] def IsWeight (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] (φ : A → ℝ≥0∞) :
    Prop :=
  φ 0 = 0 ∧
    (∀ {x y : A}, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
    (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)

/-- Definitional unfolding of `CStarAlgebra.IsWeight`. -/
theorem isWeight_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] (φ : A → ℝ≥0∞) :
    IsWeight A φ = (
      φ 0 = 0 ∧
      (∀ {x y : A}, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)) := rfl

/-- Defining equivalence for `CStarAlgebra.IsWeight`. -/
@[grind =]
theorem isWeight_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] {φ : A → ℝ≥0∞} :
    IsWeight A φ ↔
      φ 0 = 0 ∧
      (∀ {x y : A}, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : A}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x) := Iff.rfl

namespace IsWeight

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] {φ : A → ℝ≥0∞}

/-- A weight vanishes at `0`. -/
theorem map_zero (hφ : IsWeight A φ) : φ 0 = 0 := hφ.1

/-- Additivity of a weight on `A₊`. -/
theorem map_add (hφ : IsWeight A φ) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    φ (x + y) = φ x + φ y := hφ.2.1 hx hy

/-- Positive $\mathbb{R}_{\ge 0}$-homogeneity of a weight on `A₊`. -/
theorem map_smul (hφ : IsWeight A φ) (r : ℝ≥0) {x : A} (hx : 0 ≤ x) :
    φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x := hφ.2.2 r hx

/-- Positive $\mathbb{R}_{\ge 0}$-homogeneity of a weight under real scalar multiplication. -/
theorem smul_real (hφ : IsWeight A φ) {r : ℝ} (hr : 0 ≤ r) {x : A} (hx : 0 ≤ x) :
    φ (r • x) = ENNReal.ofReal r * φ x := by
  lift r to ℝ≥0 using hr
  have hsm : (r : ℝ) • x = (r : ℂ) • x := by rw [← Complex.coe_smul]
  rw [hsm, hφ.map_smul r hx, ENNReal.ofReal_coe_nnreal]

/-- Finite additivity of a weight on sums of nonnegative elements. -/
theorem map_sum (hφ : IsWeight A φ) [StarOrderedRing A] {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hφ.map_zero]
  | @insert a s has ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs
    rw [Finset.sum_insert has, Finset.sum_insert has, hφ.map_add ha hsum, ih hs]

/-- Every weight on a star-ordered $C^*$-algebra `A` is a subadditive weight. -/
theorem isSubadditiveWeight [StarOrderedRing A] (hφ : IsWeight A φ) :
    IsSubadditiveWeight A φ := by
  refine ⟨hφ.1, fun {x y} hx hxy ↦ ?_, fun hx hy ↦ (hφ.2.1 hx hy).le, hφ.2.2⟩
  rw [← add_sub_cancel x y, hφ.2.1 hx (sub_nonneg.mpr hxy)]
  exact le_self_add

/-- Monotonicity of a weight on `A₊`. -/
theorem mono [StarOrderedRing A] (hφ : IsWeight A φ) {x y : A} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ x ≤ φ y :=
  hφ.isSubadditiveWeight.mono hx hxy

end IsWeight

end WeightDefs

/-! ### Left Ideal and Domain of Definition -/

section Domain

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma nnreal_smul_nonneg (r : ℝ≥0) {x : A} (hx : 0 ≤ x) :
    0 ≤ (r : ℂ) • x := by
  have heq : (r : ℂ) • x = (r : ℝ) • x := by rw [Complex.coe_smul]
  rw [heq]
  exact smul_nonneg r.coe_nonneg hx

private lemma star_add_mul_self_le_two_smul (x y : A) :
    star (x + y) * (x + y) ≤ (2 : ℝ) • (star x * x + star y * y) := by
  rw [← sub_nonneg]
  have hdiff : (2 : ℝ) • (star x * x + star y * y) - star (x + y) * (x + y) =
      star (x - y) * (x - y) := by
    rw [two_smul, star_add, star_sub]
    noncomm_ring
  exact hdiff ▸ star_mul_self_nonneg (x - y)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma star_smul_mul_self (c : ℂ) (x : A) :
    star (c • x) * (c • x) = (‖c‖ ^ 2 : ℝ) • (star x * x) := by
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.coe_smul]

/-- Left-multiplication bound for weights: `φ ((a * x)⋆ * (a * x)) ≤ ‖a‖^2 * φ (x⋆ * x)`. -/
theorem le_norm_sq_mul_weightLeftIdeal {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (a x : A) :
    φ (star (a * x) * (a * x)) ≤ ENNReal.ofReal (‖a‖ ^ 2) * φ (star x * x) := by
  have hle : star (a * x) * (a * x) ≤ (‖a‖ ^ 2 : ℝ) • (star x * x) := by
    calc
      star (a * x) * (a * x) = star x * (star a * a) * x := by
        rw [star_mul]
        noncomm_ring
      _ ≤ ‖star a * a‖ • (star x * x) :=
        CStarAlgebra.star_left_conjugate_le_norm_smul x (star a * a)
          (star_mul_self_nonneg a).isSelfAdjoint
      _ = (‖a‖ ^ 2 : ℝ) • (star x * x) := by
        rw [CStarRing.norm_star_mul_self, sq]
  calc
    φ (star (a * x) * (a * x)) ≤ φ ((‖a‖ ^ 2 : ℝ) • (star x * x)) :=
      hφ.mono (star_mul_self_nonneg _) hle
    _ = ENNReal.ofReal (‖a‖ ^ 2) * φ (star x * x) :=
      hφ.smul_real (sq_nonneg _) (star_mul_self_nonneg _)

end

/-- The left ideal of square-integrable elements $\mathfrak{N}_\varphi = \{x \in A :
\varphi(x^* x) < \infty\}$ associated to a weight `φ`, bundled as a `Submodule ℂ A`. -/
def weightLeftIdeal (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) : Submodule ℂ A where
  carrier := {x : A | φ (star x * x) < ⊤}
  add_mem' {x y} hx hy := by
    change φ (star (x + y) * (x + y)) < ⊤
    have hsum : φ (star x * x + star y * y) < ⊤ := by
      rw [hφ.map_add (star_mul_self_nonneg x) (star_mul_self_nonneg y)]
      exact ENNReal.add_lt_top.mpr ⟨hx, hy⟩
    have h2 : φ ((2 : ℝ) • (star x * x + star y * y)) < ⊤ := by
      have hxy := add_nonneg (star_mul_self_nonneg x) (star_mul_self_nonneg y)
      rw [hφ.smul_real (by norm_num) hxy]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum
    exact (hφ.mono (star_mul_self_nonneg _) (star_add_mul_self_le_two_smul x y)).trans_lt h2
  zero_mem' := by
    change φ (star (0 : A) * 0) < ⊤
    simp [hφ.map_zero]
  smul_mem' c {x} hx := by
    change φ (star (c • x) * (c • x)) < ⊤
    rw [star_smul_mul_self, hφ.smul_real (sq_nonneg _) (star_mul_self_nonneg x)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Membership characterization for `CStarAlgebra.weightLeftIdeal`. -/
@[simp, grind =]
theorem mem_weightLeftIdeal_iff {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} {x : A} :
    x ∈ weightLeftIdeal A φ hφ ↔ φ (star x * x) < ⊤ := Iff.rfl

/-- Underlying set of `CStarAlgebra.weightLeftIdeal`. -/
theorem coe_weightLeftIdeal (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) :
    (weightLeftIdeal A φ hφ : Set A) = {x : A | φ (star x * x) < ⊤} := by
  ext x
  exact mem_weightLeftIdeal_iff

/-- `weightLeftIdeal A φ hφ` is closed under left multiplication by arbitrary elements of `A`. -/
theorem mul_mem_weightLeftIdeal {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (a : A) {x : A}
    (hx : x ∈ weightLeftIdeal A φ hφ) : a * x ∈ weightLeftIdeal A φ hφ := by
  rw [mem_weightLeftIdeal_iff] at hx ⊢
  exact (le_norm_sq_mul_weightLeftIdeal hφ a x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma four_smul_star_mul_eq (u v : A) :
    (4 : ℂ) • (star u * v) =
      star (u + v) * (u + v) - star (u - v) * (u - v) -
        Complex.I • (star (u + Complex.I • v) * (u + Complex.I • v)) +
        Complex.I • (star (u - Complex.I • v) * (u - Complex.I • v)) := by
  simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
    add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc,
    neg_mul, smul_neg, smul_smul, Complex.I_mul_I]
  module

end

/-- The domain of definition $\mathfrak{M}_\varphi = \mathrm{span}_{\mathbb{C}}\{b^* a :
a, b \in \mathfrak{N}_\varphi\}$ of a weight `φ`, bundled as a `NonUnitalStarSubalgebra ℂ A`. -/
noncomputable def weightDomain (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) : NonUnitalStarSubalgebra ℂ A where
  __ := Submodule.span ℂ
    {z : A | ∃ a b : A, a ∈ weightLeftIdeal A φ hφ ∧ b ∈ weightLeftIdeal A φ hφ ∧ z = star b * a}
  mul_mem' {x y} hx hy := by
    let S : Set A :=
      {z : A | ∃ a b : A, a ∈ weightLeftIdeal A φ hφ ∧ b ∈ weightLeftIdeal A φ hφ ∧
        z = star b * a}
    change x ∈ Submodule.span ℂ S at hx
    change y ∈ Submodule.span ℂ S at hy
    change x * y ∈ Submodule.span ℂ S
    refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ Submodule.span ℂ S)
      ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    intro u hu
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    refine Submodule.span_induction
      (p := fun v _ ↦ (star b * a) * v ∈ Submodule.span ℂ S)
      ?_ (by simp) (fun v w _ _ hv hw ↦ by rw [mul_add]; exact Submodule.add_mem _ hv hw)
      (fun c v _ hv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv) hy
    intro v hv
    obtain ⟨c, d, hc, hd, rfl⟩ := hv
    refine Submodule.subset_span ⟨(a * star d) * c, b, ?_, hb, by simp [mul_assoc]⟩
    exact mul_mem_weightLeftIdeal hφ (a * star d) hc
  star_mem' {x} hx := by
    let S : Set A :=
      {z : A | ∃ a b : A, a ∈ weightLeftIdeal A φ hφ ∧ b ∈ weightLeftIdeal A φ hφ ∧
        z = star b * a}
    change x ∈ Submodule.span ℂ S at hx
    change star x ∈ Submodule.span ℂ S
    refine Submodule.span_induction (p := fun u _ ↦ star u ∈ Submodule.span ℂ S)
      ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [star_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx
    intro u hu
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    exact Submodule.subset_span ⟨b, a, hb, ha, by simp⟩

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The underlying `ℂ`-submodule of `CStarAlgebra.weightDomain`. -/
theorem weightDomain_toSubmodule (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) :
    (weightDomain A φ hφ).toSubmodule =
      Submodule.span ℂ {z : A | ∃ a b : A,
        a ∈ weightLeftIdeal A φ hφ ∧ b ∈ weightLeftIdeal A φ hφ ∧ z = star b * a} := by
  ext x
  exact Iff.rfl

/-- For `a, b ∈ weightLeftIdeal A φ hφ`, the product `star b * a` lies in
`weightDomain A φ hφ`. -/
theorem star_mul_mem_weightDomain {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) {a b : A}
    (ha : a ∈ weightLeftIdeal A φ hφ) (hb : b ∈ weightLeftIdeal A φ hφ) :
    star b * a ∈ weightDomain A φ hφ :=
  Submodule.subset_span ⟨a, b, ha, hb, rfl⟩

/-- Any nonnegative element `a` with `φ a < ⊤` has `CFC.sqrt a ∈ weightLeftIdeal A φ hφ` and
therefore belongs to `weightDomain A φ hφ`. -/
theorem mem_weightDomain_of_nonneg_of_lt_top {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) {a : A}
    (ha : 0 ≤ a) (hfin : φ a < ⊤) : a ∈ weightDomain A φ hφ := by
  have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  have hN : CFC.sqrt a ∈ weightLeftIdeal A φ hφ := by
    rw [mem_weightLeftIdeal_iff, hsq]
    exact hfin
  rw [← hsq]
  exact star_mul_mem_weightDomain hφ hN hN

private lemma weightDomain_eq_span_star_mul_self (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) :
    (weightDomain A φ hφ).toSubmodule =
      Submodule.span ℂ {z : A | ∃ x : A, x ∈ weightLeftIdeal A φ hφ ∧ z = star x * x} := by
  apply le_antisymm
  · rw [weightDomain_toSubmodule]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    let L := weightLeftIdeal A φ hφ
    have h1 : star (b + a) * (b + a) ∈ Submodule.span ℂ
        {z : A | ∃ x : A, x ∈ L ∧ z = star x * x} :=
      Submodule.subset_span ⟨b + a, L.add_mem hb ha, rfl⟩
    have h2 : star (b - a) * (b - a) ∈ Submodule.span ℂ
        {z : A | ∃ x : A, x ∈ L ∧ z = star x * x} :=
      Submodule.subset_span ⟨b - a, L.sub_mem hb ha, rfl⟩
    have h3 : star (b + Complex.I • a) * (b + Complex.I • a) ∈ Submodule.span ℂ
        {z : A | ∃ x : A, x ∈ L ∧ z = star x * x} :=
      Submodule.subset_span ⟨b + Complex.I • a, L.add_mem hb (L.smul_mem Complex.I ha), rfl⟩
    have h4 : star (b - Complex.I • a) * (b - Complex.I • a) ∈ Submodule.span ℂ
        {z : A | ∃ x : A, x ∈ L ∧ z = star x * x} :=
      Submodule.subset_span ⟨b - Complex.I • a, L.sub_mem hb (L.smul_mem Complex.I ha), rfl⟩
    have hpol : (4 : ℂ) • (star b * a) ∈
        Submodule.span ℂ {z : A | ∃ x : A, x ∈ L ∧ z = star x * x} := by
      rw [four_smul_star_mul_eq b a]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2)
        (Submodule.smul_mem _ Complex.I h3)) (Submodule.smul_mem _ Complex.I h4)
    have hq := Submodule.smul_mem _ (4⁻¹ : ℂ) hpol
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hq
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact star_mul_mem_weightDomain hφ hx hx

private lemma exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint {φ : A → ℝ≥0∞}
    (hφ : IsWeight A φ) {h : A} (hh : h ∈ weightDomain A φ hφ) (hsa : IsSelfAdjoint h) :
    ∃ u v : weightDomain A φ hφ, 0 ≤ u ∧ 0 ≤ v ∧ h = u.val - v.val ∧ φ u.val < ⊤ ∧ φ v.val < ⊤ := by
  classical
  have hh_span : h ∈ Submodule.span ℂ
      {z : A | ∃ x : A, x ∈ weightLeftIdeal A φ hφ ∧ z = star x * x} := by
    rw [← weightDomain_eq_span_star_mul_self φ hφ]
    exact hh
  obtain ⟨c, s, hs_sub, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hh_span
  let rPos : A → ℝ := fun z ↦ max (c z).re 0
  let rNeg : A → ℝ := fun z ↦ max (-(c z).re) 0
  let uVal : A := ∑ z ∈ s, (rPos z : ℂ) • z
  let vVal : A := ∑ z ∈ s, (rNeg z : ℂ) • z
  have hz_mem (z : A) (hz : z ∈ s) : z ∈ weightDomain A φ hφ := by
    obtain ⟨x, hx, rfl⟩ := hs_sub hz
    exact star_mul_mem_weightDomain hφ hx hx
  have hz_nonneg (z : A) (hz : z ∈ s) : 0 ≤ z := by
    obtain ⟨x, _, rfl⟩ := hs_sub hz
    exact star_mul_self_nonneg x
  have hz_fin (z : A) (hz : z ∈ s) : φ z < ⊤ := by
    obtain ⟨x, hx, rfl⟩ := hs_sub hz
    exact hx
  have hu_mem : uVal ∈ weightDomain A φ hφ :=
    (weightDomain A φ hφ).sum_mem fun z hz ↦
      (weightDomain A φ hφ).smul_mem _ (hz_mem z hz)
  have hv_mem : vVal ∈ weightDomain A φ hφ :=
    (weightDomain A φ hφ).sum_mem fun z hz ↦
      (weightDomain A φ hφ).smul_mem _ (hz_mem z hz)
  have hu_nonneg : 0 ≤ uVal := Finset.sum_nonneg fun z hz ↦ by
    rw [Complex.coe_smul]
    exact smul_nonneg (le_max_right _ _) (hz_nonneg z hz)
  have hv_nonneg : 0 ≤ vVal := Finset.sum_nonneg fun z hz ↦ by
    rw [Complex.coe_smul]
    exact smul_nonneg (le_max_right _ _) (hz_nonneg z hz)
  have h_eq : h = uVal - vVal := by
    have hre : h = (2⁻¹ : ℝ) • (h + star h) := by
      rw [hsa.star_eq, ← two_smul ℝ h, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    have hsum_eq : (2⁻¹ : ℝ) • (h + star h) = ∑ z ∈ s, ((c z).re : ℂ) • z := by
      rw [← hsum, star_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_sa : star z = z := (hz_nonneg z hz).isSelfAdjoint.star_eq
      rw [star_smul, hz_sa, ← add_smul, Complex.star_def, Complex.add_conj,
        Complex.coe_smul, smul_smul]
      have hmul : (2⁻¹ : ℝ) * (2 * (c z).re) = (c z).re := by ring
      rw [hmul, ← Complex.coe_smul]
    rw [hre, hsum_eq]
    simp only [uVal, vVal, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← sub_smul]
    congr 1
    have hr : (c z).re = rPos z - rNeg z := by
      simp only [rPos, rNeg]
      rcases le_total 0 (c z).re with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    rw [hr, Complex.ofReal_sub]
  have hsum_fin (w : A → ℝ) (hw : ∀ z ∈ s, 0 ≤ w z) :
      φ (∑ z ∈ s, (w z : ℂ) • z) < ⊤ := by
    have hsm_nn (z : A) (hz : z ∈ s) : 0 ≤ (w z : ℂ) • z := by
      rw [Complex.coe_smul]
      exact smul_nonneg (hw z hz) (hz_nonneg z hz)
    rw [hφ.map_sum s _ hsm_nn]
    refine ENNReal.sum_lt_top.mpr fun z hz ↦ ?_
    rw [Complex.coe_smul, hφ.smul_real (hw z hz) (hz_nonneg z hz)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hz_fin z hz)
  exact ⟨⟨uVal, hu_mem⟩, ⟨vVal, hv_mem⟩, hu_nonneg, hv_nonneg, h_eq,
    hsum_fin rPos fun z _ ↦ le_max_right _ _, hsum_fin rNeg fun z _ ↦ le_max_right _ _⟩

/-- Every nonnegative element in `weightDomain A φ hφ` has finite weight `φ x < ⊤`. -/
theorem lt_top_of_mem_weightDomain_of_nonneg {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) {x : A}
    (hx_mem : x ∈ weightDomain A φ hφ) (hx_pos : 0 ≤ x) : φ x < ⊤ := by
  obtain ⟨u, v, -, hv, heq, hu_fin, -⟩ :=
    exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint hφ hx_mem hx_pos.isSelfAdjoint
  have hle : x ≤ u.val := by
    rw [heq]
    exact sub_le_self u.val hv
  exact (hφ.mono hx_pos hle).trans_lt hu_fin

/-- A nonnegative element `a : A` lies in `weightDomain A φ hφ` if and only if `φ a < ⊤`. -/
theorem mem_weightDomain_iff_of_nonneg {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) {a : A}
    (ha : 0 ≤ a) : a ∈ weightDomain A φ hφ ↔ φ a < ⊤ :=
  ⟨fun h ↦ lt_top_of_mem_weightDomain_of_nonneg hφ h ha,
   fun h ↦ mem_weightDomain_of_nonneg_of_lt_top hφ ha h⟩

/-! ### Linear Extension on the Domain -/

private noncomputable def weightDomainRealPart {φ : A → ℝ≥0∞} {hφ : IsWeight A φ}
    (x : weightDomain A φ hφ) : weightDomain A φ hφ :=
  (2⁻¹ : ℂ) • (x + star x)

private noncomputable def weightDomainImagPart {φ : A → ℝ≥0∞} {hφ : IsWeight A φ}
    (x : weightDomain A φ hφ) : weightDomain A φ hφ :=
  (-Complex.I * 2⁻¹) • (x - star x)

private lemma isSelfAdjoint_weightDomainRealPart {φ : A → ℝ≥0∞} {hφ : IsWeight A φ}
    (x : weightDomain A φ hφ) : IsSelfAdjoint (weightDomainRealPart x : A) := by
  rw [isSelfAdjoint_iff]
  change star ((2⁻¹ : ℂ) • (x.val + star x.val)) = (2⁻¹ : ℂ) • (x.val + star x.val)
  rw [star_smul, star_add, star_star, add_comm]
  congr 1
  simp

private lemma isSelfAdjoint_weightDomainImagPart {φ : A → ℝ≥0∞} {hφ : IsWeight A φ}
    (x : weightDomain A φ hφ) : IsSelfAdjoint (weightDomainImagPart x : A) := by
  rw [isSelfAdjoint_iff]
  change star ((-Complex.I * 2⁻¹) • (x.val - star x.val)) =
    (-Complex.I * 2⁻¹) • (x.val - star x.val)
  rw [star_smul, star_sub, star_star, Complex.star_def, map_mul, map_neg, Complex.conj_I,
    neg_neg, ← neg_sub (star x.val) x.val, smul_neg, ← neg_smul, neg_mul]
  congr 1
  simp [map_ofNat]

private noncomputable def weightRealFun {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (h : weightDomain A φ hφ) : ℝ := by
  classical
  exact if hsa : IsSelfAdjoint (h : A) then
    let uv := exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint hφ h.property hsa
    (φ uv.choose.val).toReal - (φ uv.choose_spec.choose.val).toReal
  else 0

private lemma weightRealFun_eq_sub {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    {h u v : weightDomain A φ hφ} (hu : 0 ≤ u) (hv : 0 ≤ v) (heq : (h : A) = u.val - v.val) :
    weightRealFun hφ h = (φ u.val).toReal - (φ v.val).toReal := by
  classical
  have hsa : IsSelfAdjoint (h : A) :=
    heq ▸ (Subtype.coe_le_coe.mpr hu).isSelfAdjoint.sub (Subtype.coe_le_coe.mpr hv).isSelfAdjoint
  unfold weightRealFun
  split_ifs
  set uv := exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint hφ h.property hsa
  let u₀ := uv.choose
  let v₀ := uv.choose_spec.choose
  obtain ⟨hu₀, hv₀, heq₀, -, -⟩ := uv.choose_spec.choose_spec
  have hsum : u₀.val + v.val = u.val + v₀.val := by
    rw [← sub_add_cancel u₀.val v₀.val, heq₀.symm.trans heq]; abel
  have hφ_eq : φ (u₀.val + v.val) = φ (u.val + v₀.val) := congrArg φ hsum
  rw [hφ.map_add hu₀ hv, hφ.map_add hu hv₀] at hφ_eq
  have h1 : φ u₀.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ u₀.property hu₀).ne
  have h2 : φ v.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ v.property hv).ne
  have h3 : φ u.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ u.property hu).ne
  have h4 : φ v₀.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ v₀.property hv₀).ne
  have hreal := congrArg ENNReal.toReal hφ_eq
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_add h3 h4] at hreal
  change (φ u₀.val).toReal - (φ v₀.val).toReal = (φ u.val).toReal - (φ v.val).toReal
  linarith

private lemma weightRealFun_add {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    {h₁ h₂ : weightDomain A φ hφ} (hsa₁ : IsSelfAdjoint (h₁ : A))
    (hsa₂ : IsSelfAdjoint (h₂ : A)) :
    weightRealFun hφ (h₁ + h₂) = weightRealFun hφ h₁ + weightRealFun hφ h₂ := by
  obtain ⟨u₁, v₁, hu₁, hv₁, heq₁, -, -⟩ :=
    exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint hφ h₁.property hsa₁
  obtain ⟨u₂, v₂, hu₂, hv₂, heq₂, -, -⟩ :=
    exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint hφ h₂.property hsa₂
  have heq₁₂ : ((h₁ + h₂ : weightDomain A φ hφ) : A) = (u₁ + u₂).val - (v₁ + v₂).val := by
    change h₁.val + h₂.val = (u₁.val + u₂.val) - (v₁.val + v₂.val); rw [heq₁, heq₂]; abel
  have hu₁₂ : 0 ≤ u₁ + u₂ := add_nonneg hu₁ hu₂
  have hv₁₂ : 0 ≤ v₁ + v₂ := add_nonneg hv₁ hv₂
  rw [weightRealFun_eq_sub hφ hu₁₂ hv₁₂ heq₁₂, weightRealFun_eq_sub hφ hu₁ hv₁ heq₁,
    weightRealFun_eq_sub hφ hu₂ hv₂ heq₂]
  have hfu1 : φ u₁.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ u₁.property hu₁).ne
  have hfu2 : φ u₂.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ u₂.property hu₂).ne
  have hfv1 : φ v₁.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ v₁.property hv₁).ne
  have hfv2 : φ v₂.val ≠ ⊤ := (lt_top_of_mem_weightDomain_of_nonneg hφ v₂.property hv₂).ne
  change (φ (u₁.val + u₂.val)).toReal - (φ (v₁.val + v₂.val)).toReal =
    ((φ u₁.val).toReal - (φ v₁.val).toReal) + ((φ u₂.val).toReal - (φ v₂.val).toReal)
  rw [hφ.map_add hu₁ hu₂, hφ.map_add hv₁ hv₂, ENNReal.toReal_add hfu1 hfu2,
    ENNReal.toReal_add hfv1 hfv2]
  ring

private lemma weightRealFun_smul {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (r : ℝ) {h : weightDomain A φ hφ} (hsa : IsSelfAdjoint (h : A)) :
    weightRealFun hφ ((r : ℂ) • h) = r * weightRealFun hφ h := by
  obtain ⟨u, v, hu, hv, heq, -, -⟩ :=
    exists_sub_nonneg_of_mem_weightDomain_of_isSelfAdjoint hφ h.property hsa
  rw [weightRealFun_eq_sub hφ hu hv heq]
  rcases le_total 0 r with hr | hr
  · have hru : 0 ≤ (r : ℂ) • u := nnreal_smul_nonneg ⟨r, hr⟩ hu
    have hrv : 0 ≤ (r : ℂ) • v := nnreal_smul_nonneg ⟨r, hr⟩ hv
    have heqr : (((r : ℂ) • h : weightDomain A φ hφ) : A) =
        ((r : ℂ) • u).val - ((r : ℂ) • v).val := by
      change (r : ℂ) • h.val = (r : ℂ) • u.val - (r : ℂ) • v.val; rw [heq, smul_sub]
    rw [weightRealFun_eq_sub hφ hru hrv heqr]
    change (φ ((r : ℂ) • u.val)).toReal - (φ ((r : ℂ) • v.val)).toReal =
      r * ((φ u.val).toReal - (φ v.val).toReal)
    simp_rw [Complex.coe_smul]
    rw [hφ.smul_real hr hu, hφ.smul_real hr hv,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
    ring
  · have hrn : 0 ≤ -r := neg_nonneg.mpr hr
    have hru : 0 ≤ ((-r : ℝ) : ℂ) • u := nnreal_smul_nonneg ⟨-r, hrn⟩ hu
    have hrv : 0 ≤ ((-r : ℝ) : ℂ) • v := nnreal_smul_nonneg ⟨-r, hrn⟩ hv
    have heqr : (((r : ℂ) • h : weightDomain A φ hφ) : A) =
        (((-r : ℝ) : ℂ) • v).val - (((-r : ℝ) : ℂ) • u).val := by
      change (r : ℂ) • h.val = ((-r : ℝ) : ℂ) • v.val - ((-r : ℝ) : ℂ) • u.val
      rw [heq, Complex.ofReal_neg, neg_smul, neg_smul, smul_sub]; abel
    rw [weightRealFun_eq_sub hφ hrv hru heqr]
    change (φ (((-r : ℝ) : ℂ) • v.val)).toReal - (φ (((-r : ℝ) : ℂ) • u.val)).toReal =
      r * ((φ u.val).toReal - (φ v.val).toReal)
    simp_rw [Complex.coe_smul]
    rw [hφ.smul_real hrn hv, hφ.smul_real hrn hu,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrn]
    ring

private noncomputable def weightDomainFun {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x : weightDomain A φ hφ) : ℂ :=
  ⟨weightRealFun hφ (weightDomainRealPart x), weightRealFun hφ (weightDomainImagPart x)⟩

private lemma weightDomainFun_add {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x y : weightDomain A φ hφ) :
    weightDomainFun hφ (x + y) = weightDomainFun hφ x + weightDomainFun hφ y := by
  have hre : weightDomainRealPart (x + y) = weightDomainRealPart x + weightDomainRealPart y := by
    ext
    change (2⁻¹ : ℂ) • ((x.val + y.val) + star (x.val + y.val)) =
      (2⁻¹ : ℂ) • (x.val + star x.val) + (2⁻¹ : ℂ) • (y.val + star y.val)
    rw [star_add]; module
  have him : weightDomainImagPart (x + y) = weightDomainImagPart x + weightDomainImagPart y := by
    ext
    change (-Complex.I * 2⁻¹) • ((x.val + y.val) - star (x.val + y.val)) =
      (-Complex.I * 2⁻¹) • (x.val - star x.val) + (-Complex.I * 2⁻¹) • (y.val - star y.val)
    rw [star_add]; module
  simp only [weightDomainFun, hre, him,
    weightRealFun_add hφ (isSelfAdjoint_weightDomainRealPart x)
      (isSelfAdjoint_weightDomainRealPart y),
    weightRealFun_add hφ (isSelfAdjoint_weightDomainImagPart x)
      (isSelfAdjoint_weightDomainImagPart y)]
  rfl

private lemma weightDomainFun_real_smul {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (r : ℝ) (x : weightDomain A φ hφ) :
    weightDomainFun hφ ((r : ℂ) • x) = (r : ℂ) * weightDomainFun hφ x := by
  have hre : weightDomainRealPart ((r : ℂ) • x) = (r : ℂ) • weightDomainRealPart x := by
    ext
    change (2⁻¹ : ℂ) • ((r : ℂ) • x.val + star ((r : ℂ) • x.val)) =
      (r : ℂ) • ((2⁻¹ : ℂ) • (x.val + star x.val))
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_smul, smul_smul,
      mul_comm]
  have him : weightDomainImagPart ((r : ℂ) • x) = (r : ℂ) • weightDomainImagPart x := by
    ext
    change (-Complex.I * 2⁻¹) • ((r : ℂ) • x.val - star ((r : ℂ) • x.val)) =
      (r : ℂ) • ((-Complex.I * 2⁻¹) • (x.val - star x.val))
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub, smul_smul, smul_smul,
      mul_comm]
  simp only [weightDomainFun, hre, him,
    weightRealFun_smul hφ r (isSelfAdjoint_weightDomainRealPart x),
    weightRealFun_smul hφ r (isSelfAdjoint_weightDomainImagPart x)]
  apply Complex.ext <;> simp

private lemma weightDomainFun_I_smul {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x : weightDomain A φ hφ) :
    weightDomainFun hφ (Complex.I • x) = Complex.I * weightDomainFun hφ x := by
  have hre : weightDomainRealPart (Complex.I • x) = (-1 : ℂ) • weightDomainImagPart x := by
    ext
    change (2⁻¹ : ℂ) • (Complex.I • x.val + star (Complex.I • x.val)) =
      (-1 : ℂ) • ((-Complex.I * 2⁻¹) • (x.val - star x.val))
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, ← smul_add,
      ← sub_eq_add_neg, smul_smul, smul_smul]
    congr 1; ring
  have him : weightDomainImagPart (Complex.I • x) = weightDomainRealPart x := by
    ext
    change (-Complex.I * 2⁻¹) • (Complex.I • x.val - star (Complex.I • x.val)) =
      (2⁻¹ : ℂ) • (x.val + star x.val)
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, ← smul_add,
      smul_smul]
    have hc : (-Complex.I * 2⁻¹) * Complex.I = (2⁻¹ : ℂ) := by
      linear_combination -(2⁻¹ : ℂ) * Complex.I_mul_I
    rw [hc]
  simp only [weightDomainFun, hre, him, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    weightRealFun_smul hφ (-1) (isSelfAdjoint_weightDomainImagPart x)]
  apply Complex.ext <;> simp

private lemma weightDomainFun_nonneg {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    {x : weightDomain A φ hφ} (hx : 0 ≤ x) :
    weightDomainFun hφ x = ((φ x.val).toReal : ℂ) := by
  have hsa : IsSelfAdjoint x.val := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint
  have hre : weightDomainRealPart x = x := by
    ext
    change (2⁻¹ : ℂ) • (x.val + star x.val) = x.val
    rw [hsa.star_eq, ← two_smul ℂ x.val, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have him : weightDomainImagPart x = 0 := by
    ext
    change (-Complex.I * 2⁻¹) • (x.val - star x.val) = 0
    rw [hsa.star_eq, sub_self, smul_zero]
  change (⟨weightRealFun hφ (weightDomainRealPart x),
      weightRealFun hφ (weightDomainImagPart x)⟩ : ℂ) = ((φ x.val).toReal : ℂ)
  have hz : (0 : weightDomain A φ hφ) ≤ 0 := le_rfl
  rw [hre, him, weightRealFun_eq_sub hφ hx hz (by simp), weightRealFun_eq_sub hφ hz hz (by simp)]
  apply Complex.ext <;> simp [hφ.map_zero]

end

/-- The unique positive linear functional `weightDomain A φ hφ →ₚ[ℂ] ℂ` extending `φ` from
`(weightDomain A φ hφ)₊` to `weightDomain A φ hφ`. -/
noncomputable def weightLinearOnDomain (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) : weightDomain A φ hφ →ₚ[ℂ] ℂ where
  toFun := weightDomainFun hφ
  map_add' := weightDomainFun_add hφ
  map_smul' c x := by
    have hsm : c • x = (c.re : ℂ) • x + Complex.I • ((c.im : ℂ) • x) := by
      ext
      change c • x.val = (c.re : ℂ) • x.val + Complex.I • ((c.im : ℂ) • x.val)
      rw [smul_smul, ← add_smul]
      nth_rw 1 [← Complex.re_add_im c]
      simp [mul_comm]
    rw [hsm, weightDomainFun_add, weightDomainFun_I_smul, weightDomainFun_real_smul,
      weightDomainFun_real_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    calc
      (c.re : ℂ) * weightDomainFun hφ x + Complex.I * ((c.im : ℂ) * weightDomainFun hφ x) =
          ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * weightDomainFun hφ x := by ring
      _ = c * weightDomainFun hφ x := by rw [Complex.re_add_im c]
  monotone' {x y} hxy := by
    have hsub : (0 : weightDomain A φ hφ) ≤ y - x := sub_nonneg.mpr hxy
    have hlin : weightDomainFun hφ y - weightDomainFun hφ x = weightDomainFun hφ (y - x) := by
      nth_rw 1 [← sub_add_cancel y x]
      rw [weightDomainFun_add]
      abel
    rw [← sub_nonneg, hlin, weightDomainFun_nonneg hφ hsub, Complex.le_def]
    exact ⟨ENNReal.toReal_nonneg, rfl⟩

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On nonnegative elements `x ∈ weightDomain A φ hφ`, `weightLinearOnDomain A φ hφ x` equals
`((φ x.1).toReal : ℂ)`. -/
@[simp]
theorem weightLinearOnDomain_apply_nonneg {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    {x : weightDomain A φ hφ} (hx : 0 ≤ x) :
    weightLinearOnDomain A φ hφ x = ((φ x.val).toReal : ℂ) :=
  weightDomainFun_nonneg hφ hx

/-- On nonnegative elements `x ∈ weightDomain A φ hφ`, `ENNReal.ofReal` of the real part of
`weightLinearOnDomain A φ hφ x` recovers `φ x.1`. -/
theorem ennreal_ofReal_weightLinearOnDomain_nonneg {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    {x : weightDomain A φ hφ} (hx : 0 ≤ x) :
    ENNReal.ofReal (weightLinearOnDomain A φ hφ x).re = φ x.val := by
  rw [weightLinearOnDomain_apply_nonneg hφ hx, Complex.ofReal_re,
    ENNReal.ofReal_toReal (lt_top_of_mem_weightDomain_of_nonneg hφ x.property hx).ne]

/-- `weightLinearOnDomain A φ hφ` preserves `star`. -/
theorem weightLinearOnDomain_map_star {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x : weightDomain A φ hφ) :
    weightLinearOnDomain A φ hφ (star x) = star (weightLinearOnDomain A φ hφ x) := by
  have hre : weightDomainRealPart (star x) = weightDomainRealPart x := by
    ext
    change (2⁻¹ : ℂ) • (star x.val + star (star x.val)) = (2⁻¹ : ℂ) • (x.val + star x.val)
    rw [star_star, add_comm]
  have him : weightDomainImagPart (star x) = (-1 : ℂ) • weightDomainImagPart x := by
    ext
    change (-Complex.I * 2⁻¹) • (star x.val - star (star x.val)) =
      (-1 : ℂ) • ((-Complex.I * 2⁻¹) • (x.val - star x.val))
    rw [star_star, smul_smul, ← neg_sub x.val (star x.val), smul_neg]
    simp
  change (⟨weightRealFun hφ (weightDomainRealPart (star x)),
      weightRealFun hφ (weightDomainImagPart (star x))⟩ : ℂ) =
    star ⟨weightRealFun hφ (weightDomainRealPart x), weightRealFun hφ (weightDomainImagPart x)⟩
  rw [hre, him, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    weightRealFun_smul hφ (-1) (isSelfAdjoint_weightDomainImagPart x)]
  apply Complex.ext <;> simp

end

end Domain

/-! ### Semi-Cyclic GNS Construction -/

section SemiCyclicGNS

/-- Wrapper around `weightLeftIdeal A φ hφ` equipped with the pre-inner product induced by
`weightLinearOnDomain A φ hφ`. -/
@[ext]
structure WeightPreGNS (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) where
  /-- Underlying element of `weightLeftIdeal A φ hφ`. -/
  val : weightLeftIdeal A φ hφ

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} :
    Add (WeightPreGNS A φ hφ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} : Zero (WeightPreGNS A φ hφ) := ⟨⟨0⟩⟩

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} : Neg (WeightPreGNS A φ hφ) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} :
    Sub (WeightPreGNS A φ hφ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} :
    SMul ℂ (WeightPreGNS A φ hφ) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} : AddCommGroup (WeightPreGNS A φ hφ) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} : Module ℂ (WeightPreGNS A φ hφ) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul a b x := by ext; exact mul_smul _ _ _
  smul_zero a := by ext; exact smul_zero _
  smul_add a x y := by ext; exact smul_add _ _ _
  add_smul a b x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

/-- Pre-inner product core on `WeightPreGNS A φ hφ` induced by `weightLinearOnDomain A φ hφ`. -/
noncomputable abbrev weightPreGNSCore {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) :
    PreInnerProductSpace.Core ℂ (WeightPreGNS A φ hφ) where
  inner x y := weightLinearOnDomain A φ hφ
    ⟨star x.val.val * y.val.val, star_mul_mem_weightDomain hφ y.val.property x.val.property⟩
  conj_inner_symm x y := by
    have hst : star (⟨star y.val.val * x.val.val,
        star_mul_mem_weightDomain hφ x.val.property y.val.property⟩ : weightDomain A φ hφ) =
        ⟨star x.val.val * y.val.val,
          star_mul_mem_weightDomain hφ y.val.property x.val.property⟩ := by
      ext; simp
    change (starRingEnd ℂ) (weightLinearOnDomain A φ hφ _) = weightLinearOnDomain A φ hφ _
    rw [← Complex.star_def, ← weightLinearOnDomain_map_star hφ, hst]
  re_inner_nonneg x := by
    have hnn : (0 : weightDomain A φ hφ) ≤ ⟨star x.val.val * x.val.val,
        star_mul_mem_weightDomain hφ x.val.property x.val.property⟩ :=
      star_mul_self_nonneg x.val.val
    rw [weightLinearOnDomain_apply_nonneg hφ hnn, RCLike.re_to_complex, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  add_left x y z := by
    have hadd : (⟨star (x + y).val.val * z.val.val,
        star_mul_mem_weightDomain hφ z.val.property (x + y).val.property⟩ : weightDomain A φ hφ) =
        ⟨star x.val.val * z.val.val, star_mul_mem_weightDomain hφ z.val.property x.val.property⟩ +
        ⟨star y.val.val * z.val.val,
          star_mul_mem_weightDomain hφ z.val.property y.val.property⟩ := by
      ext
      change star (x.val.val + y.val.val) * z.val.val =
        star x.val.val * z.val.val + star y.val.val * z.val.val
      rw [star_add, add_mul]
    change weightLinearOnDomain A φ hφ _ =
      weightLinearOnDomain A φ hφ _ + weightLinearOnDomain A φ hφ _
    rw [hadd, map_add]
  smul_left x y c := by
    have hsm : (⟨star (c • x).val.val * y.val.val,
        star_mul_mem_weightDomain hφ y.val.property (c • x).val.property⟩ : weightDomain A φ hφ) =
        (star c) • ⟨star x.val.val * y.val.val,
          star_mul_mem_weightDomain hφ y.val.property x.val.property⟩ := by
      ext
      change star (c • x.val.val) * y.val.val = (star c) • (star x.val.val * y.val.val)
      rw [star_smul, smul_mul_assoc]
    change weightLinearOnDomain A φ hφ _ = (starRingEnd ℂ c) * weightLinearOnDomain A φ hφ _
    rw [hsm, map_smul, smul_eq_mul, Complex.star_def]

noncomputable instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} :
    SeminormedAddCommGroup (WeightPreGNS A φ hφ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := weightPreGNSCore hφ)

noncomputable instance {φ : A → ℝ≥0∞} {hφ : IsWeight A φ} :
    InnerProductSpace ℂ (WeightPreGNS A φ hφ) :=
  InnerProductSpace.ofCore (weightPreGNSCore hφ)

private lemma weightPreGNS_inner {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x y : WeightPreGNS A φ hφ) :
    ⟪x, y⟫_ℂ = weightLinearOnDomain A φ hφ
      ⟨star x.val.val * y.val.val, star_mul_mem_weightDomain hφ y.val.property x.val.property⟩ :=
        rfl

private lemma weightPreGNS_norm_sq {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x : WeightPreGNS A φ hφ) :
    ‖x‖ ^ 2 = (φ (star x.val.val * x.val.val)).toReal := by
  have hre : ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_ℂ := InnerProductSpace.norm_sq_eq_re_inner x
  have hnn : (0 : weightDomain A φ hφ) ≤ ⟨star x.val.val * x.val.val,
      star_mul_mem_weightDomain hφ x.val.property x.val.property⟩ :=
    star_mul_self_nonneg x.val.val
  rw [hre, weightPreGNS_inner hφ, weightLinearOnDomain_apply_nonneg hφ hnn, RCLike.re_to_complex,
    Complex.ofReal_re]

end

/-- The Hilbert space completion $\mathcal{H}_\varphi$ of `WeightPreGNS A φ hφ` associated with a
weight `φ`. -/
abbrev WeightGNSSpace (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) :=
  UniformSpace.Completion (WeightPreGNS A φ hφ)

/-- The canonical linear map $\Lambda_\varphi : \mathfrak{N}_\varphi \to \mathcal{H}_\varphi$
sending `x ∈ weightLeftIdeal A φ hφ` into the semi-cyclic GNS Hilbert space. -/
noncomputable def weightGNSMap (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) :
    weightLeftIdeal A φ hφ →ₗ[ℂ] WeightGNSSpace A φ hφ where
  toFun x := ((⟨x⟩ : WeightPreGNS A φ hφ) : WeightGNSSpace A φ hφ)
  map_add' x y := UniformSpace.Completion.coe_add (⟨x⟩ : WeightPreGNS A φ hφ) ⟨y⟩
  map_smul' c x := UniformSpace.Completion.coe_smul c (⟨x⟩ : WeightPreGNS A φ hφ)

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Inner product formula for `weightGNSMap`. -/
@[simp]
theorem inner_weightGNSMap {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x y : weightLeftIdeal A φ hφ) :
    ⟪weightGNSMap A φ hφ x, weightGNSMap A φ hφ y⟫_ℂ =
      weightLinearOnDomain A φ hφ
        ⟨star x.val * y.val, star_mul_mem_weightDomain hφ y.property x.property⟩ := by
  change ⟪((⟨x⟩ : WeightPreGNS A φ hφ) : WeightGNSSpace A φ hφ),
      ((⟨y⟩ : WeightPreGNS A φ hφ) : WeightGNSSpace A φ hφ)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe, weightPreGNS_inner]

/-- Hilbert norm squared of `weightGNSMap A φ hφ x`. -/
@[simp]
theorem norm_sq_weightGNSMap {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (x : weightLeftIdeal A φ hφ) :
    ‖weightGNSMap A φ hφ x‖ ^ 2 = (φ (star x.val * x.val)).toReal := by
  change ‖((⟨x⟩ : WeightPreGNS A φ hφ) : WeightGNSSpace A φ hφ)‖ ^ 2 = _
  rw [UniformSpace.Completion.norm_coe, weightPreGNS_norm_sq hφ]

/-- `weightGNSMap A φ hφ` has dense range in `WeightGNSSpace A φ hφ`. -/
theorem denseRange_weightGNSMap {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) :
    DenseRange (weightGNSMap A φ hφ) := by
  have hsurj :
      Function.Surjective (fun x : weightLeftIdeal A φ hφ ↦ (⟨x⟩ : WeightPreGNS A φ hφ)) :=
    fun y ↦ ⟨y.val, rfl⟩
  exact (UniformSpace.Completion.denseRange_coe (α := WeightPreGNS A φ hφ)).comp hsurj.denseRange
    (UniformSpace.Completion.continuous_coe (WeightPreGNS A φ hφ))

private noncomputable def leftMulPreGNS {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (a : A) :
    WeightPreGNS A φ hφ →L[ℂ] WeightPreGNS A φ hφ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨⟨a * x.val.val, mul_mem_weightLeftIdeal hφ a x.val.property⟩⟩
      map_add' := fun x y ↦ by
        ext; change a * (x.val.val + y.val.val) = a * x.val.val + a * y.val.val; exact mul_add _ _ _
      map_smul' := fun c x ↦ by
        ext; change a * (c • x.val.val) = c • (a * x.val.val); exact mul_smul_comm _ _ _ }
    ‖a‖ fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg x)), mul_pow,
        weightPreGNS_norm_sq hφ, weightPreGNS_norm_sq hφ]
      have hfin_prod : ENNReal.ofReal (‖a‖ ^ 2) * φ (star x.val.val * x.val.val) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mem_weightLeftIdeal_iff.mp x.val.property).ne
      have hto := ENNReal.toReal_mono hfin_prod (le_norm_sq_mul_weightLeftIdeal hφ a x.val.val)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hto

private lemma leftMulPreGNS_apply {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (a : A)
    (x : WeightPreGNS A φ hφ) :
    (leftMulPreGNS hφ a x).val.val = a * x.val.val := rfl

end

/-- The semi-cyclic GNS non-unital $*$-representation $\pi_\varphi : A \to
\mathcal{B}(\mathcal{H}_\varphi)$ induced by a weight `φ`. -/
noncomputable def weightGNSRep (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A → ℝ≥0∞) (hφ : IsWeight A φ) :
    A →⋆ₙₐ[ℂ] (WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) where
  toFun a := (leftMulPreGNS hφ a).completion
  map_zero' := by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_const
    | ih x =>
      rw [ContinuousLinearMap.completion_apply_coe, zero_apply]
      have hz : leftMulPreGNS hφ 0 x = 0 := by ext; change 0 * x.val.val = 0; exact zero_mul _
      rw [hz, UniformSpace.Completion.coe_zero]
  map_add' a b := by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (ContinuousLinearMap.continuous _)
        ((ContinuousLinearMap.continuous _).add (ContinuousLinearMap.continuous _))
    | ih x =>
      simp only [add_apply, ContinuousLinearMap.completion_apply_coe]
      have hadd : leftMulPreGNS hφ (a + b) x = leftMulPreGNS hφ a x + leftMulPreGNS hφ b x := by
        ext; change (a + b) * x.val.val = a * x.val.val + b * x.val.val; exact add_mul _ _ _
      rw [hadd, UniformSpace.Completion.coe_add]
  map_mul' a b := by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih x =>
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.completion_apply_coe]
      have hmul : leftMulPreGNS hφ (a * b) x =
          leftMulPreGNS hφ a (leftMulPreGNS hφ b x) := by
        ext; simp [leftMulPreGNS_apply, mul_assoc]
      rw [hmul]
  map_smul' c a := by
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih x =>
      simp only [smul_apply, ContinuousLinearMap.completion_apply_coe]
      have hsm : leftMulPreGNS hφ (c • a) x = c • leftMulPreGNS hφ a x := by
        ext; change (c • a) * x.val.val = c • (a * x.val.val); exact smul_mul_assoc _ _ _
      rw [hsm, UniformSpace.Completion.coe_smul]
      rfl
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff ((leftMulPreGNS hφ (star a)).completion)
      ((leftMulPreGNS hφ a).completion)).mpr ?_
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      refine isClosed_eq
        (continuous_inner.comp
          (((ContinuousLinearMap.continuous _).comp continuous_fst).prodMk continuous_snd))
        (continuous_inner.comp
          (continuous_fst.prodMk ((ContinuousLinearMap.continuous _).comp continuous_snd)))
    | ih x y =>
      simp only [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe,
        weightPreGNS_inner]
      congr 1; ext; simp [leftMulPreGNS_apply, star_mul, mul_assoc]

/-- Action of `weightGNSRep A φ hφ a` on vectors in the range of `weightGNSMap A φ hφ`. -/
@[simp]
theorem weightGNSRep_apply_weightGNSMap {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (a : A) (x : weightLeftIdeal A φ hφ) :
    weightGNSRep A φ hφ a (weightGNSMap A φ hφ x) =
      weightGNSMap A φ hφ ⟨a * x.val, mul_mem_weightLeftIdeal hφ a x.property⟩ := by
  change (leftMulPreGNS hφ a).completion ((⟨x⟩ : WeightPreGNS A φ hφ) : WeightGNSSpace A φ hφ) =
    ((⟨⟨a * x.val, mul_mem_weightLeftIdeal hφ a x.property⟩⟩ : WeightPreGNS A φ hφ) :
      WeightGNSSpace A φ hφ)
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

end SemiCyclicGNS

/-! ### Norm Lower Semicontinuity and Closed-Graph Criterion -/

section NormLSC

/-- A map `φ : A → ℝ≥0∞` is **norm lower semicontinuous** if its restriction to the positive cone
`A₊ = {a : A | 0 ≤ a}` is lower semicontinuous with respect to the norm topology. -/
@[expose] def IsNormLowerSemicontinuous (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) : Prop :=
  LowerSemicontinuous (fun x : {a : A // 0 ≤ a} ↦ φ x.val)

/-- Definitional unfolding of `CStarAlgebra.IsNormLowerSemicontinuous`. -/
theorem isNormLowerSemicontinuous_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (φ : A → ℝ≥0∞) :
    IsNormLowerSemicontinuous A φ =
      LowerSemicontinuous (fun x : {a : A // 0 ≤ a} ↦ φ x.val) := rfl

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- Defining equivalence for `CStarAlgebra.IsNormLowerSemicontinuous`. -/
@[grind =]
theorem isNormLowerSemicontinuous_iff {φ : A → ℝ≥0∞} :
    IsNormLowerSemicontinuous A φ ↔
      LowerSemicontinuous (fun x : {a : A // 0 ≤ a} ↦ φ x.val) := Iff.rfl

/-- Filter `liminf` inequality for norm lower semicontinuous maps on `A₊`. -/
theorem IsNormLowerSemicontinuous.le_liminf {φ : A → ℝ≥0∞}
    (hφ : IsNormLowerSemicontinuous A φ) {ι : Type*} {l : Filter ι} (x : ι → A) (a : A)
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hlim : Tendsto x l (𝓝 a)) :
    φ a ≤ liminf (fun i ↦ φ (x i)) l := by
  by_contra! hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hev : ∀ᶠ z : {b : A // 0 ≤ b} in 𝓝 ⟨a, ha⟩, y < φ z.val := hφ ⟨a, ha⟩ y hy2
  have htend : Tendsto (fun i ↦ (⟨x i, hx i⟩ : {b : A // 0 ≤ b})) l (𝓝 ⟨a, ha⟩) :=
    tendsto_subtype_rng.mpr hlim
  exact hy1.not_ge
    (le_liminf_of_le (by isBoundedDefault) ((htend.eventually hev).mono fun _ h ↦ h.le))

/-- Sublevel sets `{a : A | 0 ≤ a ∧ φ a ≤ c}` characterize norm lower semicontinuity when
`StarOrderedRing A` holds (so `A₊` is norm closed). -/
theorem isNormLowerSemicontinuous_iff_isClosed_sublevel [StarOrderedRing A] {φ : A → ℝ≥0∞} :
    IsNormLowerSemicontinuous A φ ↔ ∀ c : ℝ≥0∞, IsClosed {a : A | 0 ≤ a ∧ φ a ≤ c} := by
  rw [isNormLowerSemicontinuous_iff, lowerSemicontinuous_iff_isClosed_preimage]
  have hemb : Topology.IsClosedEmbedding (Subtype.val : {a : A // 0 ≤ a} → A) :=
    CStarAlgebra.isClosed_nonneg.isClosedEmbedding_subtypeVal
  refine forall_congr' fun c ↦ ?_
  rw [hemb.isClosed_iff_image_isClosed]
  have him : (Subtype.val '' ((fun x : {a : A // 0 ≤ a} ↦ φ x.val) ⁻¹' Set.Iic c)) =
      {a : A | 0 ≤ a ∧ φ a ≤ c} := by
    ext a
    simp [Set.mem_image, and_comm]
  rw [him]

/-- Sequential `liminf` characterization of norm lower semicontinuity. -/
theorem isNormLowerSemicontinuous_iff_forall_tendsto [StarOrderedRing A] {φ : A → ℝ≥0∞} :
    IsNormLowerSemicontinuous A φ ↔
      ∀ (x : ℕ → A) (a : A), (∀ n, 0 ≤ x n) → 0 ≤ a →
        Tendsto x atTop (𝓝 a) → φ a ≤ liminf (fun n ↦ φ (x n)) atTop := by
  refine ⟨fun hφ x a hx ha hlim ↦ hφ.le_liminf x a hx ha hlim, fun hseq ↦ ?_⟩
  rw [isNormLowerSemicontinuous_iff_isClosed_sublevel]
  intro c
  refine IsSeqClosed.isClosed fun {x} {a} hx_mem hlim ↦ ?_
  have hx_pos : ∀ n, 0 ≤ x n := fun n ↦ (hx_mem n).1
  have hx_le : ∀ n, φ (x n) ≤ c := fun n ↦ (hx_mem n).2
  have ha_pos : 0 ≤ a := CStarAlgebra.isClosed_nonneg.mem_of_tendsto hlim
    (Filter.Eventually.of_forall hx_pos)
  refine ⟨ha_pos, (hseq x a hx_pos ha_pos hlim).trans ?_⟩
  exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦
    let ⟨n, hn⟩ := (hb.and (Filter.Eventually.of_forall hx_le)).exists
    hn.1.trans hn.2

/-- **Closed-graph criterion for norm lower semicontinuity**: if the graph of
`weightGNSMap A φ hφ : weightLeftIdeal A φ hφ → WeightGNSSpace A φ hφ` is closed in
`A × WeightGNSSpace A φ hφ`, then `φ` is norm lower semicontinuous on `A₊`. -/
theorem isNormLowerSemicontinuous_of_isClosed_graph_weightGNSMap [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : IsWeight A φ)
    (hclosed : IsClosed
      {p : A × WeightGNSSpace A φ hφ |
        ∃ x : weightLeftIdeal A φ hφ, p = (x.val, weightGNSMap A φ hφ x)}) :
    IsNormLowerSemicontinuous A φ := by
  rw [isNormLowerSemicontinuous_iff_isClosed_sublevel]
  intro c
  refine IsSeqClosed.isClosed fun {aSeq} {a} ha_mem hlim ↦ ?_
  have haSeq : ∀ n, 0 ≤ aSeq n := fun n ↦ (ha_mem n).1
  have hφ_le : ∀ n, φ (aSeq n) ≤ c := fun n ↦ (ha_mem n).2
  have ha : 0 ≤ a := CStarAlgebra.isClosed_nonneg.mem_of_tendsto hlim
    (Filter.Eventually.of_forall haSeq)
  refine ⟨ha, ?_⟩
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  let xSeq : ℕ → A := fun n ↦ CFC.sqrt (aSeq n)
  let x : A := CFC.sqrt a
  have hxSeq_mul (n : ℕ) : star (xSeq n) * xSeq n = aSeq n := by
    rw [(CFC.sqrt_nonneg (aSeq n)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self (aSeq n) (haSeq n)]
  have hx_mul : star x * x = a := by
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  have hxSeq_mem (n : ℕ) : xSeq n ∈ weightLeftIdeal A φ hφ := by
    rw [mem_weightLeftIdeal_iff, hxSeq_mul n]
    exact (hφ_le n).trans_lt hc.lt_top
  let u : ℕ → weightLeftIdeal A φ hφ := fun n ↦ ⟨xSeq n, hxSeq_mem n⟩
  let ξSeq : ℕ → WeightGNSSpace A φ hφ := fun n ↦ weightGNSMap A φ hφ (u n)
  let R : ℝ := √c.toReal
  have hnorm_ξ (n : ℕ) : ‖ξSeq n‖ ≤ R := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
    dsimp [ξSeq, u]
    rw [norm_sq_weightGNSMap hφ, hxSeq_mul n]
    exact ENNReal.toReal_mono hc (hφ_le n)
  have htend_x : Tendsto xSeq atTop (𝓝 x) :=
    ((CFC.continuousOn_sqrt (A := A)).continuousWithinAt ha).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within aSeq hlim
        (Filter.Eventually.of_forall haSeq))
  let H := WeightGNSSpace A φ hφ
  let fSeq : ℕ → WeakDual ℂ H :=
    fun n ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (ξSeq n))
  have hf_mem : Filter.map fSeq atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hmem :
        InnerProductSpace.toDual ℂ H (ξSeq n) ∈ Metric.closedBall (0 : StrongDual ℂ H) R := by
      rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
      exact hnorm_ξ n
    exact hmem
  obtain ⟨f₀, hf₀_ball, hf₀_cl⟩ :=
    (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := H) 0 R).exists_clusterPt hf_mem
  let ξ : H := (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual f₀)
  have hξ_norm : ‖ξ‖ ≤ R := by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hf₀_ball
    change ‖(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual f₀)‖ ≤ R
    rwa [LinearIsometryEquiv.norm_map]
  have hξ_cl (N : ℕ) : ξ ∈ closure (convexHull ℝ (Set.range fun k : ℕ ↦ ξSeq (N + k))) := by
    by_contra hnot
    obtain ⟨g, t, hg_lt, ht_lt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (convex_convexHull ℝ _).closure isClosed_closure hnot
    let η : H := (InnerProductSpace.toDual ℂ H).symm g
    have hg_eq (v : H) : g v = ⟪η, v⟫_ℂ := (InnerProductSpace.toDual_symm_apply (x := v)).symm
    have hcont_ev : Continuous (fun f : WeakDual ℂ H ↦ (f η).re) :=
      Complex.continuous_re.comp (WeakDual.continuous_eval continuous_id η)
    have hf₀_ev : (f₀ η).re = (⟪ξ, η⟫_ℂ).re := by
      have h1 : f₀ η = WeakDual.toStrongDual f₀ η := rfl
      rw [h1, ← InnerProductSpace.toDual_symm_apply]
    have hξ_re : t < (f₀ η).re := by
      rw [hf₀_ev, ← Complex.conj_re, inner_conj_symm, ← hg_eq ξ]
      exact ht_lt
    have hcl_re : ClusterPt (f₀ η).re
        (Filter.map (fun f : WeakDual ℂ H ↦ (f η).re) (Filter.map fSeq atTop)) :=
      hf₀_cl.map hcont_ev.continuousAt tendsto_id
    rw [Filter.map_map] at hcl_re
    have hfreq : ∃ᶠ n in atTop, t < (fSeq n η).re :=
      hcl_re.frequently (Ioi_mem_nhds hξ_re)
    obtain ⟨n, hn_lt, hnN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    have hf_re : (fSeq (N + k) η).re = (g (ξSeq (N + k))).re := by
      have h1 : fSeq (N + k) η = ⟪ξSeq (N + k), η⟫_ℂ := rfl
      rw [h1, hg_eq, ← Complex.conj_re, inner_conj_symm]
    have hlt : (g (ξSeq (N + k))).re < t :=
      hg_lt _ (subset_closure (subset_convexHull ℝ _ ⟨k, rfl⟩))
    linarith
  have hgraph_cl : (x, ξ) ∈
      closure {p : A × H | ∃ y : weightLeftIdeal A φ hφ, p = (y.val, weightGNSMap A φ hφ y)} := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := mem_nhds_prod_iff.mp hU
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.mp hU₂
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_x ε hε
    simp_rw [dist_eq_norm] at hN
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp (hξ_cl N) ε hε
    rw [convexHull_range_eq_exists_affineCombination] at hz_mem
    obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hz_mem
    rw [Finset.affineCombination_eq_linear_combination s _ w hw₁] at hz_dist
    let y : weightLeftIdeal A φ hφ := ∑ k ∈ s, (w k : ℂ) • u (N + k)
    have hy_map : weightGNSMap A φ hφ y = ∑ k ∈ s, w k • ξSeq (N + k) := by
      simp [y, ξSeq]
    have hz_dist' : dist (weightGNSMap A φ hφ y) ξ < ε := by
      rw [hy_map, dist_comm]
      exact hz_dist
    have hy_dist : dist y.val x < ε := by
      rw [dist_eq_norm]
      have hdiff : y.val - x = ∑ k ∈ s, w k • (xSeq (N + k) - x) := by
        have hxsum : (∑ k ∈ s, w k) • x = x := by rw [hw₁, one_smul]
        calc
          y.val - x = (∑ k ∈ s, (w k : ℂ) • xSeq (N + k)) - (∑ k ∈ s, w k) • x := by
            simp [y, u, hxsum]
          _ = (∑ k ∈ s, w k • xSeq (N + k)) - (∑ k ∈ s, w k • x) := by
            simp_rw [Complex.coe_smul, Finset.sum_smul]
          _ = ∑ k ∈ s, w k • (xSeq (N + k) - x) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      rw [hdiff]
      obtain ⟨k₀, hk₀, hwk₀⟩ : ∃ k₀ ∈ s, 0 < w k₀ := by
        by_contra! hall
        linarith [Finset.sum_eq_zero fun k hk ↦ le_antisymm (hall k hk) (hw₀ k hk)]
      calc
        ‖∑ k ∈ s, w k • (xSeq (N + k) - x)‖ ≤ ∑ k ∈ s, ‖w k • (xSeq (N + k) - x)‖ :=
          norm_sum_le s _
        _ = ∑ k ∈ s, w k * ‖xSeq (N + k) - x‖ :=
          Finset.sum_congr rfl fun k hk ↦ by rw [norm_smul, Real.norm_of_nonneg (hw₀ k hk)]
        _ < ∑ k ∈ s, w k * ε := Finset.sum_lt_sum
          (fun k hk ↦ mul_le_mul_of_nonneg_left (hN (N + k) (Nat.le_add_right N k)).le (hw₀ k hk))
          ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hN (N + k₀) (Nat.le_add_right N k₀)) hwk₀⟩
        _ = ε := by rw [← Finset.sum_mul, hw₁, one_mul]
    refine ⟨(y.val, weightGNSMap A φ hφ y), ?_, ⟨y, rfl⟩⟩
    exact hU_sub ⟨hb₁ (Metric.mem_ball.mpr (hy_dist.trans_le (min_le_left _ _))),
      hb₂ (Metric.mem_ball.mpr (hz_dist'.trans_le (min_le_right _ _)))⟩
  rw [hclosed.closure_eq] at hgraph_cl
  obtain ⟨y, hy_eq⟩ := hgraph_cl
  have hy1 : y.val = x := congrArg Prod.fst hy_eq.symm
  have hy2 : weightGNSMap A φ hφ y = ξ := congrArg Prod.snd hy_eq.symm
  have hx_lt : φ a < ⊤ := by
    rw [← hx_mul, ← hy1]
    exact mem_weightLeftIdeal_iff.mp y.property
  refine (ENNReal.toReal_le_toReal hx_lt.ne hc).mp ?_
  calc
    (φ a).toReal = (φ (star y.val * y.val)).toReal := by rw [hy1, hx_mul]
    _ = ‖weightGNSMap A φ hφ y‖ ^ 2 := (norm_sq_weightGNSMap hφ y).symm
    _ = ‖ξ‖ ^ 2 := by rw [hy2]
    _ ≤ R ^ 2 := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr hξ_norm
    _ = c.toReal := Real.sq_sqrt ENNReal.toReal_nonneg

end

end NormLSC

/-! ### Positive Linear Functional Weights and Concrete Witnesses -/

section Witnesses

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Weight on `A` induced by a positive linear functional `ω : A →ₚ[ℂ] ℂ`, equal to
`ENNReal.ofReal (ω a).re` on `A₊` and `⊤` outside `A₊`. -/
noncomputable def weightOfPositiveLinearMap (ω : A →ₚ[ℂ] ℂ) : A → ℝ≥0∞ := by
  classical
  exact fun a ↦ if 0 ≤ a then ENNReal.ofReal (ω a).re else ⊤

omit [StarOrderedRing A] in
/-- On nonnegative elements `a`, `weightOfPositiveLinearMap A ω a` equals
`ENNReal.ofReal (ω a).re`. -/
@[simp]
theorem weightOfPositiveLinearMap_apply_nonneg (ω : A →ₚ[ℂ] ℂ) {a : A} (ha : 0 ≤ a) :
    weightOfPositiveLinearMap A ω a = ENNReal.ofReal (ω a).re := by
  classical
  unfold weightOfPositiveLinearMap
  split_ifs
  rfl

/-- `weightOfPositiveLinearMap A ω` is a weight on `A`. -/
theorem isWeight_weightOfPositiveLinearMap (ω : A →ₚ[ℂ] ℂ) :
    IsWeight A (weightOfPositiveLinearMap A ω) := by
  rw [isWeight_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [weightOfPositiveLinearMap_apply_nonneg A ω le_rfl, map_zero, Complex.zero_re,
      ENNReal.ofReal_zero]
  · intro x y hx hy
    rw [weightOfPositiveLinearMap_apply_nonneg A ω (add_nonneg hx hy),
      weightOfPositiveLinearMap_apply_nonneg A ω hx,
      weightOfPositiveLinearMap_apply_nonneg A ω hy, map_add, Complex.add_re]
    exact ENNReal.ofReal_add (Complex.nonneg_iff.mp (ω.map_nonneg hx)).1
      (Complex.nonneg_iff.mp (ω.map_nonneg hy)).1
  · intro r x hx
    have hrx : 0 ≤ (r : ℂ) • x := by rw [Complex.coe_smul]; exact smul_nonneg r.coe_nonneg hx
    rw [weightOfPositiveLinearMap_apply_nonneg A ω hrx,
      weightOfPositiveLinearMap_apply_nonneg A ω hx, map_smul, Complex.coe_smul,
      Complex.smul_re, smul_eq_mul, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Every weight induced by a positive linear functional is norm lower semicontinuous. -/
theorem isNormLowerSemicontinuous_weightOfPositiveLinearMap (ω : A →ₚ[ℂ] ℂ) :
    IsNormLowerSemicontinuous A (weightOfPositiveLinearMap A ω) := by
  rw [isNormLowerSemicontinuous_iff]
  have hfun : (fun x : {a : A // 0 ≤ a} ↦ weightOfPositiveLinearMap A ω x.val) =
      fun x : {a : A // 0 ≤ a} ↦ ENNReal.ofReal (ω x.val).re := by
    ext x; exact weightOfPositiveLinearMap_apply_nonneg A ω x.property
  rw [hfun]
  exact (ENNReal.continuous_ofReal.comp
    (Complex.continuous_re.comp ((map_continuous ω).comp continuous_subtypeVal)))
    |>.lowerSemicontinuous

section ContinuousMapWitness

open scoped ComplexOrder

private noncomputable def evalPointStarAlgHom (t : unitInterval) :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun h := h t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private noncomputable def evalOnePositiveMap : C(unitInterval, ℂ) →ₚ[ℂ] ℂ where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' {_ _} hfg := OrderHomClass.mono (evalPointStarAlgHom 1) hfg

/-- Concrete positive witness: evaluation at `1` induces a norm lower semicontinuous weight on the
commutative unital $C^*$-algebra `C(unitInterval, ℂ)`. -/
theorem exists_isWeight_and_isNormLowerSemicontinuous_continuousMap :
    ∃ φ : C(unitInterval, ℂ) → ℝ≥0∞,
      IsWeight C(unitInterval, ℂ) φ ∧ IsNormLowerSemicontinuous C(unitInterval, ℂ) φ :=
  ⟨weightOfPositiveLinearMap C(unitInterval, ℂ) evalOnePositiveMap,
    isWeight_weightOfPositiveLinearMap C(unitInterval, ℂ) evalOnePositiveMap,
    isNormLowerSemicontinuous_weightOfPositiveLinearMap C(unitInterval, ℂ) evalOnePositiveMap⟩

private def vanishesNearZero (f : C(unitInterval, ℂ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : unitInterval, (t : ℝ) ≤ ε → f t = 0

private lemma eval_nonneg {f : C(unitInterval, ℂ)} (hf : 0 ≤ f) (t : unitInterval) : 0 ≤ f t :=
  OrderHomClass.mono (evalPointStarAlgHom t) hf

private lemma continuousMap_nonneg_of_real (f : C(unitInterval, ℝ)) (hf : ∀ t, 0 ≤ f t) :
    0 ≤ (⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ :
      C(unitInterval, ℂ)) := by
  let g : C(unitInterval, ℂ) :=
    ⟨fun t ↦ (√(f t) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
  have hsq : star g * g =
      ⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ := by
    ext t
    simp only [mul_apply, ContinuousMap.star_apply, ContinuousMap.coe_mk,
      Complex.star_def, Complex.conj_ofReal, g]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hf t)]
  exact hsq ▸ star_mul_self_nonneg g

/-- Concrete non-LSC witness: on `C(unitInterval, ℂ)`, the indicator weight assigning `0` to
functions vanishing on a neighborhood of `0` and `⊤` elsewhere is a weight that is not norm
lower semicontinuous. -/
theorem exists_isWeight_and_not_isNormLowerSemicontinuous_continuousMap :
    ∃ φ : C(unitInterval, ℂ) → ℝ≥0∞,
      IsWeight C(unitInterval, ℂ) φ ∧ ¬ IsNormLowerSemicontinuous C(unitInterval, ℂ) φ := by
  classical
  let φ : C(unitInterval, ℂ) → ℝ≥0∞ := fun f ↦ if vanishesNearZero f then 0 else ⊤
  refine ⟨φ, ?_, ?_⟩
  · rw [isWeight_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hz : vanishesNearZero (0 : C(unitInterval, ℂ)) := ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩
      simp [φ, hz]
    · intro x y hx hy
      have hadd_iff : vanishesNearZero (x + y) ↔ vanishesNearZero x ∧ vanishesNearZero y := by
        refine ⟨fun ⟨ε, hε, hsum⟩ ↦ ⟨⟨ε, hε, fun t ht ↦ le_antisymm
            ((le_add_of_nonneg_right (eval_nonneg hy t)).trans_eq (hsum t ht))
            (eval_nonneg hx t)⟩,
          ⟨ε, hε, fun t ht ↦ le_antisymm
            ((le_add_of_nonneg_left (eval_nonneg hx t)).trans_eq (hsum t ht))
            (eval_nonneg hy t)⟩⟩,
          fun ⟨⟨ε₁, hε₁, hx₁⟩, ⟨ε₂, hε₂, hy₂⟩⟩ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦ by
            simp [hx₁ t (ht.trans (min_le_left _ _)), hy₂ t (ht.trans (min_le_right _ _))]⟩⟩
      by_cases hvx : vanishesNearZero x <;> by_cases hvy : vanishesNearZero y <;>
        simp [φ, hadd_iff, hvx, hvy]
    · intro r x _
      rcases eq_or_ne r 0 with rfl | hr
      · simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_smul, ENNReal.coe_zero, zero_mul, φ]
        exact ite_eq_left_iff.mpr fun h ↦ (h ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩).elim
      · have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hr)
        have hr_e : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr
        have hsv_iff : vanishesNearZero ((r : ℂ) • x) ↔ vanishesNearZero x := by
          refine ⟨fun ⟨ε, hε, hsm⟩ ↦ ⟨ε, hε, fun t ht ↦ ?_⟩,
            fun ⟨ε, hε, hxε⟩ ↦ ⟨ε, hε, fun t ht ↦ ?_⟩⟩
          · exact (mul_eq_zero.mp (hsm t ht : (r : ℂ) * x t = 0)).resolve_left hr_c
          · simp [hxε t ht]
        by_cases hv : vanishesNearZero x
        · simp only [φ, hsv_iff, hv, ↓reduceIte, mul_zero]
        · simp only [φ, hsv_iff, hv, ↓reduceIte, ENNReal.mul_top hr_e]
  · intro hlsc
    let aR : C(unitInterval, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩
    let fR : ℕ → C(unitInterval, ℝ) := fun n ↦
      ⟨fun t ↦ max ((t : ℝ) - ((n : ℝ) + 1)⁻¹) 0,
        (continuous_subtypeVal.sub continuous_const).max continuous_const⟩
    let a : C(unitInterval, ℂ) :=
      ⟨fun t ↦ (aR t : ℂ), Complex.continuous_ofReal.comp aR.continuous⟩
    let fSeq : ℕ → C(unitInterval, ℂ) := fun n ↦
      ⟨fun t ↦ (fR n t : ℂ), Complex.continuous_ofReal.comp (fR n).continuous⟩
    have ha_nn : 0 ≤ a := continuousMap_nonneg_of_real aR fun t ↦ t.property.1
    have hf_nn (n : ℕ) : 0 ≤ fSeq n :=
      continuousMap_nonneg_of_real (fR n) fun _ ↦ le_max_right _ _
    have hlim : Tendsto fSeq atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro t
      rw [sub_apply]
      have hsub : fSeq n t - a t = (((fR n t - aR t) : ℝ) : ℂ) := by simp [fSeq, a]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have hbound : |fR n t - aR t| ≤ ((n : ℝ) + 1)⁻¹ := by
        dsimp [fR, aR]
        rcases le_total ((n : ℝ) + 1)⁻¹ (t : ℝ) with ht | ht
        · rw [max_eq_left (sub_nonneg.mpr ht), sub_sub_cancel_left, abs_neg,
            abs_of_nonneg (by positivity)]
        · rw [max_eq_right (sub_nonpos.mpr ht), zero_sub, abs_neg, abs_of_nonneg t.property.1]
          exact ht
      exact hbound.trans_lt (hinv.trans_lt (by simpa [one_div] using hN))
    have hφ_f (n : ℕ) : φ (fSeq n) = 0 := by
      have hv : vanishesNearZero (fSeq n) :=
        ⟨((n : ℝ) + 1)⁻¹, by positivity, fun t ht ↦ by
          simp [fSeq, fR, max_eq_right (sub_nonpos.mpr ht)]⟩
      simp [φ, hv]
    have hφ_a : φ a = ⊤ := by
      have hnv : ¬ vanishesNearZero a := by
        rintro ⟨ε, hε, haε⟩
        let δ : ℝ := min ε 1
        have hδ_pos : 0 < δ := lt_min hε zero_lt_one
        have h0 := haε ⟨δ, hδ_pos.le, min_le_right _ _⟩ (min_le_left _ _)
        exact (by simp [a, aR, Complex.ofReal_eq_zero, hδ_pos.ne'] : a ⟨δ, _⟩ ≠ 0) h0
      simp [φ, hnv]
    have hle := hlsc.le_liminf fSeq a hf_nn ha_nn hlim
    simp_rw [hφ_f] at hle
    rw [hφ_a, liminf_const] at hle
    exact (lt_top_iff_ne_top.mpr ENNReal.zero_ne_top).not_ge hle

end ContinuousMapWitness

end Witnesses

end CStarAlgebra
