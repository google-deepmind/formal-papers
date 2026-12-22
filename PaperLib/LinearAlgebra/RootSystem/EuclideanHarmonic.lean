module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Euclidean Root Systems, Harmonic Root Products, and Weyl-Chamber Barrier Equations

Finite reduced root systems in `EuclideanSpace ℝ ι`, Weyl groups, multiplicity functions,
positive systems, open Weyl chambers, Dunkl--Xu harmonicity, cross-orbit orthogonality,
multiplicity-weighted rational identities, barrier equations, and types $A_1, A_{d-1}, B_d$.

## References

* Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi, *Strong solution and approximation of
  time-dependent radial Dunkl processes with multiplicative noise*, arXiv:2410.10457 (2024)
  (source licensed under CC BY 4.0).
-/

public section
namespace EuclideanRootSystem
open scoped InnerProductSpace BigOperators

section Reflections
variable {ι : Type*} [Fintype ι]

/-- Reflection $\sigma_\alpha(x) = x - \frac{2\langle\alpha,x\rangle}{\|\alpha\|^2}\alpha$ across
`α⊥` in `EuclideanSpace ℝ ι` (and `x` when `α = 0`). -/
noncomputable def euclideanReflection (α x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - ((2 * ⟪α, x⟫_ℝ) / ‖α‖ ^ 2) • α
/-- Definitional unfolding of `euclideanReflection`. -/
lemma euclideanReflection_def (α x : EuclideanSpace ℝ ι) :
    euclideanReflection α x = x - ((2 * ⟪α, x⟫_ℝ) / ‖α‖ ^ 2) • α := by rfl
/-- Reflecting across `0` is the identity. -/
@[simp] lemma euclideanReflection_zero_left (x : EuclideanSpace ℝ ι) :
    euclideanReflection (0 : EuclideanSpace ℝ ι) x = x := by simp [euclideanReflection]
/-- Reflecting `0` yields `0`. -/
@[simp] lemma euclideanReflection_zero (α : EuclideanSpace ℝ ι) :
    euclideanReflection α 0 = 0 := by simp [euclideanReflection]
/-- Additivity of `euclideanReflection α`. -/
lemma euclideanReflection_add (α x y : EuclideanSpace ℝ ι) :
    euclideanReflection α (x + y) = euclideanReflection α x + euclideanReflection α y := by
  simp only [euclideanReflection, inner_add_right]; rw [mul_add, add_div, add_smul]; abel
/-- Real scalar homogeneity of `euclideanReflection α`. -/
lemma euclideanReflection_smul (α : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanReflection α (c • x) = c • euclideanReflection α x := by
  simp only [euclideanReflection, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring
/-- Negating the normal vector leaves `euclideanReflection` unchanged. -/
@[simp] lemma euclideanReflection_neg_left (α x : EuclideanSpace ℝ ι) :
    euclideanReflection (-α) x = euclideanReflection α x := by
  simp [euclideanReflection, inner_neg_left, mul_neg, neg_div, neg_smul]
/-- `euclideanReflection α` commutes with negation. -/
@[simp] lemma euclideanReflection_neg_right (α x : EuclideanSpace ℝ ι) :
    euclideanReflection α (-x) = -euclideanReflection α x := by
  simpa using euclideanReflection_smul α (-1) x
/-- Reflecting a nonzero vector `α` across `α⊥` negates `α`. -/
lemma euclideanReflection_self {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    euclideanReflection α α = -α := by
  rw [euclideanReflection, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)), two_smul]; abel
/-- Reflecting `-α` across `α⊥` yields `α` when `α ≠ 0`. -/
lemma euclideanReflection_neg_self {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    euclideanReflection α (-α) = α := by
  rw [euclideanReflection_neg_right, euclideanReflection_self hα, neg_neg]
/-- Vectors orthogonal to `α` are fixed by `euclideanReflection α`. -/
lemma euclideanReflection_eq_self_of_inner_eq_zero {α x : EuclideanSpace ℝ ι}
    (h : ⟪α, x⟫_ℝ = 0) : euclideanReflection α x = x := by simp [euclideanReflection, h]
/-- Fixed-point characterization of `euclideanReflection α` for `α ≠ 0`. -/
lemma euclideanReflection_eq_self_iff {α x : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    euclideanReflection α x = x ↔ ⟪α, x⟫_ℝ = 0 := by
  refine ⟨fun h ↦ ?_, euclideanReflection_eq_self_of_inner_eq_zero⟩
  have hc := (smul_eq_zero.mp (sub_eq_self.mp h)).resolve_right hα
  linarith [(div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))]
/-- Inner product of `α` with `euclideanReflection α x` when `α ≠ 0`. -/
lemma inner_left_euclideanReflection {α x : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    ⟪α, euclideanReflection α x⟫_ℝ = -⟪α, x⟫_ℝ := by
  rw [euclideanReflection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))]; ring
/-- `euclideanReflection α` is an involution. -/
lemma euclideanReflection_involutive (α : EuclideanSpace ℝ ι) :
    Function.Involutive (euclideanReflection α) := fun x ↦ by
  by_cases hα : α = 0; · simp [hα]
  rw [euclideanReflection, inner_left_euclideanReflection hα, euclideanReflection,
    show (2 * -⟪α, x⟫_ℝ) / ‖α‖ ^ 2 = -((2 * ⟪α, x⟫_ℝ) / ‖α‖ ^ 2) by ring, neg_smul,
    sub_neg_eq_add, sub_add_cancel]
/-- Applying `euclideanReflection α` twice returns the original vector. -/
@[simp] lemma euclideanReflection_euclideanReflection (α x : EuclideanSpace ℝ ι) :
    euclideanReflection α (euclideanReflection α x) = x := euclideanReflection_involutive α x
/-- Symmetry of `euclideanReflection α` with respect to the Euclidean inner product. -/
lemma inner_euclideanReflection_left (α x y : EuclideanSpace ℝ ι) :
    ⟪euclideanReflection α x, y⟫_ℝ = ⟪x, euclideanReflection α y⟫_ℝ := by
  simp only [euclideanReflection, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]; rw [real_inner_comm x α]; ring
/-- `euclideanReflection α` preserves the Euclidean inner product. -/
lemma inner_euclideanReflection (α x y : EuclideanSpace ℝ ι) :
    ⟪euclideanReflection α x, euclideanReflection α y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_euclideanReflection_left, euclideanReflection_euclideanReflection]
/-- `euclideanReflection α` preserves the Euclidean norm. -/
@[simp] lemma norm_euclideanReflection (α x : EuclideanSpace ℝ ι) :
    ‖euclideanReflection α x‖ = ‖x‖ := by
  have hsq : ‖euclideanReflection α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_euclideanReflection]
  nlinarith [norm_nonneg (euclideanReflection α x), norm_nonneg x]
/-- The orthogonal reflection `euclideanReflection α` bundled as a `LinearIsometryEquiv`. -/
noncomputable def euclideanReflectionₗᵢ (α : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun := euclideanReflection α; map_add' := euclideanReflection_add α
  map_smul' := euclideanReflection_smul α; invFun := euclideanReflection α
  left_inv := euclideanReflection_involutive α; right_inv := euclideanReflection_involutive α
  norm_map' := norm_euclideanReflection α
/-- Coercion of `euclideanReflectionₗᵢ α` to a function. -/
@[simp] lemma euclideanReflectionₗᵢ_apply (α x : EuclideanSpace ℝ ι) :
    euclideanReflectionₗᵢ α x = euclideanReflection α x := by rfl
/-- `euclideanReflectionₗᵢ α` is self-inverse as an equivalence. -/
@[simp] lemma euclideanReflectionₗᵢ_symm (α : EuclideanSpace ℝ ι) :
    (euclideanReflectionₗᵢ α).symm = euclideanReflectionₗᵢ α := by ext x; rfl
/-- `euclideanReflectionₗᵢ α` is self-inverse in the linear isometry group. -/
@[simp] lemma euclideanReflectionₗᵢ_inv (α : EuclideanSpace ℝ ι) :
    (euclideanReflectionₗᵢ α)⁻¹ = euclideanReflectionₗᵢ α := by ext x; rfl
/-- Squaring `euclideanReflectionₗᵢ α` gives `1`. -/
@[simp] lemma euclideanReflectionₗᵢ_mul_self (α : EuclideanSpace ℝ ι) :
    euclideanReflectionₗᵢ α * euclideanReflectionₗᵢ α = 1 := by
  ext x; simp [LinearIsometryEquiv.mul_def]
end Reflections

section RootSystems
variable {ι : Type*} [Fintype ι] {R Rpos : Finset (EuclideanSpace ℝ ι)} {α β : EuclideanSpace ℝ ι}

/-- Finite reduced root system in `EuclideanSpace ℝ ι`: nonzero roots, scalar multiples in `R`
restricted to `±1`, and closure under all root reflections. -/
def IsEuclideanRootSystem (R : Finset (EuclideanSpace ℝ ι)) : Prop :=
  (∀ α ∈ R, α ≠ 0) ∧ (∀ α ∈ R, ∀ c : ℝ, c • α ∈ R → c = 1 ∨ c = -1) ∧
    (∀ α ∈ R, ∀ β ∈ R, euclideanReflection α β ∈ R)
/-- Unfolding `IsEuclideanRootSystem`. -/
lemma isEuclideanRootSystem_iff (R : Finset (EuclideanSpace ℝ ι)) :
    IsEuclideanRootSystem R ↔ (∀ α ∈ R, α ≠ 0) ∧ (∀ α ∈ R, ∀ c : ℝ, c • α ∈ R → c = 1 ∨ c = -1) ∧
      (∀ α ∈ R, ∀ β ∈ R, euclideanReflection α β ∈ R) := Iff.rfl

namespace IsEuclideanRootSystem
/-- Every root in `R` is nonzero. -/
lemma ne_zero (hR : IsEuclideanRootSystem R) (hα : α ∈ R) : α ≠ 0 := hR.1 α hα
/-- Proportional roots in a reduced Euclidean root system differ by `±1`. -/
lemma smul_eq_one_or_neg_one (hR : IsEuclideanRootSystem R) (hα : α ∈ R) {c : ℝ}
    (hc : c • α ∈ R) : c = 1 ∨ c = -1 := hR.2.1 α hα c hc
/-- Root systems are closed under root reflections. -/
lemma reflection_mem (hR : IsEuclideanRootSystem R) (hα : α ∈ R) (hβ : β ∈ R) :
    euclideanReflection α β ∈ R := hR.2.2 α hα β hβ
/-- Root systems are closed under negation. -/
lemma neg_mem (hR : IsEuclideanRootSystem R) (hα : α ∈ R) : -α ∈ R :=
  euclideanReflection_self (hR.ne_zero hα) ▸ hR.reflection_mem hα hα
/-- Negation invariance of root membership. -/
lemma neg_mem_iff (hR : IsEuclideanRootSystem R) : -α ∈ R ↔ α ∈ R :=
  ⟨fun h ↦ neg_neg α ▸ hR.neg_mem h, hR.neg_mem⟩
/-- Root-reflection invariance of root membership. -/
lemma reflection_mem_iff (hR : IsEuclideanRootSystem R) (hα : α ∈ R) :
    euclideanReflection α β ∈ R ↔ β ∈ R :=
  ⟨fun h ↦ by simpa using hR.reflection_mem hα h, hR.reflection_mem hα⟩
end IsEuclideanRootSystem

/-- The Weyl group generated by the root reflections `euclideanReflectionₗᵢ α` for `α ∈ R`. -/
noncomputable def weylGroup (R : Finset (EuclideanSpace ℝ ι)) :
    Subgroup (EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :=
  Subgroup.closure {g | ∃ α ∈ R, g = euclideanReflectionₗᵢ α}
/-- Definitional unfolding of `weylGroup`. -/
lemma weylGroup_def (R : Finset (EuclideanSpace ℝ ι)) :
    weylGroup R = Subgroup.closure {g | ∃ α ∈ R, g = euclideanReflectionₗᵢ α} := by rfl
/-- Every root reflection belongs to `weylGroup R`. -/
lemma euclideanReflectionₗᵢ_mem_weylGroup (hα : α ∈ R) : euclideanReflectionₗᵢ α ∈ weylGroup R :=
  Subgroup.subset_closure ⟨α, hα, rfl⟩
/-- Elements of `weylGroup R` preserve membership in `R`. -/
lemma IsEuclideanRootSystem.weylGroup_mem_iff (hR : IsEuclideanRootSystem R)
    {w : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι} (hw : w ∈ weylGroup R) :
    ∀ β, (w β ∈ R ↔ β ∈ R) := by
  induction hw using Subgroup.closure_induction with
  | mem g hg => rcases hg with ⟨α, hα, rfl⟩; intro β; simpa using hR.reflection_mem_iff hα
  | one => intro β; simp
  | mul x y _ _ hx hy => intro β; simp [LinearIsometryEquiv.mul_def, hx, hy]
  | inv x _ hx => intro β; simpa using (hx (x⁻¹ β)).symm
/-- Forward invariance of `R` under `weylGroup R`. -/
lemma IsEuclideanRootSystem.weylGroup_mem (hR : IsEuclideanRootSystem R)
    {w : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι} (hw : w ∈ weylGroup R) (hβ : β ∈ R) :
    w β ∈ R := (hR.weylGroup_mem_iff hw β).mpr hβ

/-- `k` is a Weyl-invariant multiplicity function on `R` (constant on `weylGroup R`-orbits). -/
def IsMultiplicityFun (R : Finset (EuclideanSpace ℝ ι)) (k : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ w ∈ weylGroup R, ∀ α ∈ R, k (w α) = k α
/-- Unfolding `IsMultiplicityFun`. -/
lemma isMultiplicityFun_iff (R : Finset (EuclideanSpace ℝ ι)) (k : EuclideanSpace ℝ ι → ℝ) :
    IsMultiplicityFun R k ↔ ∀ w ∈ weylGroup R, ∀ α ∈ R, k (w α) = k α := Iff.rfl
/-- Weyl-group invariance of `k` on `R` is equivalent to invariance under root reflections. -/
lemma isMultiplicityFun_iff_reflection (hR : IsEuclideanRootSystem R)
    (k : EuclideanSpace ℝ ι → ℝ) :
    IsMultiplicityFun R k ↔ ∀ α ∈ R, ∀ β ∈ R, k (euclideanReflection α β) = k β := by
  refine ⟨fun hk α hα β hβ ↦ hk _ (euclideanReflectionₗᵢ_mem_weylGroup hα) β hβ, fun hk w hw ↦ ?_⟩
  induction hw using Subgroup.closure_induction with
  | mem g hg => rcases hg with ⟨α, hα, rfl⟩; exact hk α hα
  | one => intro β _; simp
  | mul x y _ hy ihx ihy =>
    intro β hβ; simp [LinearIsometryEquiv.mul_def, ihx _ (hR.weylGroup_mem hy hβ), ihy _ hβ]
  | inv x hx ihx =>
    intro β hβ; simpa using (ihx _ (hR.weylGroup_mem (Subgroup.inv_mem _ hx) hβ)).symm
/-- Multiplicity functions take equal values on opposite roots `±α`. -/
lemma IsMultiplicityFun.neg (hR : IsEuclideanRootSystem R) {k : EuclideanSpace ℝ ι → ℝ}
    (hk : IsMultiplicityFun R k) (hα : α ∈ R) : k (-α) = k α :=
  euclideanReflection_self (hR.ne_zero hα) ▸ (isMultiplicityFun_iff_reflection hR k).mp hk α hα α hα

/-- `Rpos` is a positive system of `R` if it is cut out by `⟪β, ·⟫_ℝ > 0` for a regular `β`. -/
def IsPositiveSystem (R Rpos : Finset (EuclideanSpace ℝ ι)) : Prop :=
  ∃ β : EuclideanSpace ℝ ι, (∀ α ∈ R, ⟪β, α⟫_ℝ ≠ 0) ∧ Rpos = R.filter (fun α ↦ 0 < ⟪β, α⟫_ℝ)
/-- Unfolding `IsPositiveSystem`. -/
lemma isPositiveSystem_iff (R Rpos : Finset (EuclideanSpace ℝ ι)) :
    IsPositiveSystem R Rpos ↔ ∃ β : EuclideanSpace ℝ ι,
      (∀ α ∈ R, ⟪β, α⟫_ℝ ≠ 0) ∧ Rpos = R.filter (fun α ↦ 0 < ⟪β, α⟫_ℝ) := Iff.rfl
/-- The open Weyl chamber $\{x \mid \forall \alpha \in R_+, \langle \alpha, x \rangle > 0\}$. -/
def openWeylChamber (Rpos : Finset (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ α ∈ Rpos, 0 < ⟪α, x⟫_ℝ}
/-- Membership in `openWeylChamber Rpos`. -/
@[simp] lemma mem_openWeylChamber_iff {x : EuclideanSpace ℝ ι} :
    x ∈ openWeylChamber Rpos ↔ ∀ α ∈ Rpos, 0 < ⟪α, x⟫_ℝ := Iff.rfl

namespace IsPositiveSystem
/-- Every positive system is contained in `R`. -/
lemma subset (hpos : IsPositiveSystem R Rpos) : Rpos ⊆ R :=
  let ⟨_, _, h⟩ := hpos; h ▸ Finset.filter_subset _ _
/-- No positive root has its negation in `Rpos`. -/
lemma neg_notMem (hpos : IsPositiveSystem R Rpos) (hα : α ∈ Rpos) : -α ∉ Rpos := by
  rcases hpos with ⟨_, _, rfl⟩
  simp only [Finset.mem_filter, inner_neg_right, Left.neg_pos_iff] at hα ⊢; intro hneg; linarith
/-- Every root in `R` lies either in `Rpos` or in `-Rpos`. -/
lemma mem_or_neg_mem (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hα : α ∈ R) : α ∈ Rpos ∨ -α ∈ Rpos := by
  rcases hpos with ⟨β, hβ, rfl⟩; rcases lt_or_gt_of_ne (hβ α hα) with hlt | hgt
  · exact Or.inr (Finset.mem_filter.mpr ⟨hR.neg_mem hα, by simpa [inner_neg_right] using hlt⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hα, hgt⟩)
/-- `Rpos` and `-Rpos` are disjoint. -/
lemma disjoint_neg [DecidableEq (EuclideanSpace ℝ ι)] (hpos : IsPositiveSystem R Rpos) :
    Disjoint Rpos (Rpos.image (- ·)) := Finset.disjoint_left.mpr fun _ hα hα' ↦
  let ⟨_, hγ, heq⟩ := Finset.mem_image.mp hα'; hpos.neg_notMem hγ (heq ▸ hα)
/-- `R` is the union of `Rpos` and `-Rpos`. -/
lemma union_neg [DecidableEq (EuclideanSpace ℝ ι)] (hR : IsEuclideanRootSystem R)
    (hpos : IsPositiveSystem R Rpos) : Rpos ∪ Rpos.image (- ·) = R := by
  ext α; simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨?_, fun hα ↦ (hpos.mem_or_neg_mem hR hα).imp id fun h ↦ ⟨-α, h, neg_neg α⟩⟩
  rintro (h | ⟨γ, hγ, rfl⟩); exacts [hpos.subset h, hR.neg_mem (hpos.subset hγ)]
/-- A positive system partitions `R` into equal halves, so `2 * Rpos.card = R.card`. -/
lemma card_two_mul (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) :
    2 * Rpos.card = R.card := by classical
  have hcard := Finset.card_union_of_disjoint hpos.disjoint_neg
  rw [hpos.union_neg hR, Finset.card_image_of_injective _ neg_injective] at hcard; omega
/-- The open Weyl chamber of any positive system of a root system is nonempty. -/
lemma openWeylChamber_nonempty (hpos : IsPositiveSystem R Rpos) :
    (openWeylChamber Rpos).Nonempty := by
  rcases hpos with ⟨β, _, rfl⟩
  exact ⟨β, fun α hα ↦ real_inner_comm β α ▸ (Finset.mem_filter.mp hα).2⟩
end IsPositiveSystem

/-- The open Weyl chamber associated to any finite set of vectors is open. -/
lemma isOpen_openWeylChamber (Rpos : Finset (EuclideanSpace ℝ ι)) : IsOpen (openWeylChamber Rpos) :=
  (show openWeylChamber Rpos = ⋂ α ∈ Rpos, {x : EuclideanSpace ℝ ι | 0 < ⟪α, x⟫_ℝ} by ext; simp) ▸
    Rpos.finite_toSet.isOpen_biInter fun _ _ ↦
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
/-- The open Weyl chamber associated to any finite set of vectors is convex. -/
lemma convex_openWeylChamber (Rpos : Finset (EuclideanSpace ℝ ι)) :
    Convex ℝ (openWeylChamber Rpos) := fun x hx y hy a b ha hb hab α hα ↦ by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hy α hα
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx α hα)) (mul_nonneg hb (hy α hα).le)
end RootSystems

section Harmonicity
variable {ι : Type*} [Fintype ι]

/-- The linear polynomial $\ell_\alpha(X) = \sum_{i \in \iota} \alpha_i X_i$. -/
noncomputable def rootLinearPoly (α : EuclideanSpace ℝ ι) : MvPolynomial ι ℝ :=
  ∑ i : ι, MvPolynomial.C (α i) * MvPolynomial.X i
/-- Definitional unfolding of `rootLinearPoly`. -/
lemma rootLinearPoly_def (α : EuclideanSpace ℝ ι) :
    rootLinearPoly α = ∑ i : ι, MvPolynomial.C (α i) * MvPolynomial.X i := by rfl
/-- Evaluating `rootLinearPoly α` at `x` gives `⟪α, x⟫_ℝ`. -/
@[simp] lemma eval_rootLinearPoly (α x : EuclideanSpace ℝ ι) :
    MvPolynomial.eval (fun i ↦ x i) (rootLinearPoly α) = ⟪α, x⟫_ℝ := by
  simp only [rootLinearPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Partial derivative of `rootLinearPoly α` with respect to `X i`. -/
@[simp] lemma pderiv_rootLinearPoly (i : ι) (α : EuclideanSpace ℝ ι) :
    MvPolynomial.pderiv i (rootLinearPoly α) = MvPolynomial.C (α i) := by classical
  simp only [rootLinearPoly, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]
/-- `rootLinearPoly α` is homogeneous of degree `1`. -/
lemma isHomogeneous_rootLinearPoly (α : EuclideanSpace ℝ ι) :
    MvPolynomial.IsHomogeneous (rootLinearPoly α) 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using MvPolynomial.isHomogeneous_C_mul_X _ i
/-- `rootLinearPoly α` is nonzero whenever `α ≠ 0`. -/
lemma rootLinearPoly_ne_zero {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) : rootLinearPoly α ≠ 0 :=
  fun h ↦ hα (inner_self_eq_zero.mp (by rw [← eval_rootLinearPoly, h]; simp))
/-- The product polynomial $\prod_{\alpha \in R_+} \langle \alpha, X \rangle$ over `Rpos`. -/
noncomputable def rootProdPoly (Rpos : Finset (EuclideanSpace ℝ ι)) : MvPolynomial ι ℝ :=
  ∏ α ∈ Rpos, rootLinearPoly α
/-- Definitional unfolding of `rootProdPoly`. -/
lemma rootProdPoly_def (Rpos : Finset (EuclideanSpace ℝ ι)) :
    rootProdPoly Rpos = ∏ α ∈ Rpos, rootLinearPoly α := by rfl
/-- Evaluating `rootProdPoly Rpos` at `x` gives $\prod_{\alpha \in R_+}\langle\alpha, x\rangle$. -/
@[simp] lemma eval_rootProdPoly (Rpos : Finset (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    MvPolynomial.eval (fun i ↦ x i) (rootProdPoly Rpos) = ∏ α ∈ Rpos, ⟪α, x⟫_ℝ := by
  simp [rootProdPoly]
/-- `rootProdPoly Rpos` is homogeneous of degree `Rpos.card`. -/
lemma isHomogeneous_rootProdPoly (Rpos : Finset (EuclideanSpace ℝ ι)) :
    MvPolynomial.IsHomogeneous (rootProdPoly Rpos) Rpos.card := by
  simpa [rootProdPoly] using MvPolynomial.IsHomogeneous.prod Rpos rootLinearPoly (fun _ ↦ 1)
    fun α _ ↦ isHomogeneous_rootLinearPoly α

private lemma even_card_of_involutive_no_fixed {α : Type*} (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x) (hf_ne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩; · exact ⟨0, by simp [← hn]⟩
    have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hf_ne a ha, hf_mem a ha⟩)
    have h2 := Finset.card_erase_add_one ha
    have ht : (s.erase a).erase (f a) ⊆ s :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    rcases ih _ (by omega) _ (fun x hx ↦ Finset.mem_erase.mpr
        ⟨fun hfx ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          (by rw [← hf_inv x (ht hx), hfx, hf_inv a ha]), Finset.mem_erase.mpr
            ⟨fun hfx ↦ (Finset.mem_erase.mp hx).1 (by rw [← hf_inv x (ht hx), hfx]),
              hf_mem x (ht hx)⟩⟩)
      (fun x hx ↦ hf_inv x (ht hx)) (fun x hx ↦ hf_ne x (ht hx)) rfl with ⟨k, _⟩
    exact ⟨k + 1, by omega⟩
private lemma eq_self_or_neg_of_reflection_eq_neg {R : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) {γ α : EuclideanSpace ℝ ι} (hγ : γ ∈ R) (hα : α ∈ R)
    (h : euclideanReflection γ α = -α) : α = γ ∨ α = -γ := by
  have hsmul : (⟪γ, α⟫_ℝ / ‖γ‖ ^ 2) • γ = α := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h
    simp only [euclideanReflection, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul] at hi ⊢
    linarith [show (2 * ⟪γ, α⟫_ℝ / ‖γ‖ ^ 2) * γ i = 2 * ((⟪γ, α⟫_ℝ / ‖γ‖ ^ 2) * γ i) by ring]
  rcases hR.smul_eq_one_or_neg_one hγ (hsmul.symm ▸ hα) with hc | hc <;> [left; right] <;>
    simpa [hc] using hsmul.symm
private lemma prod_of_invol {α : Type*} {s : Finset α} {f : α → α} {g : α → ℝ}
    (hf : ∀ a ∈ s, f a ∈ s) (hinv : ∀ a ∈ s, f (f a) = a) : ∏ a ∈ s, g (f a) = ∏ a ∈ s, g a :=
  Finset.prod_bij (fun a _ ↦ f a) hf (fun a ha b hb h ↦ by rw [← hinv a ha, ← hinv b hb, h])
    (fun b hb ↦ ⟨f b, hf b hb, hinv b hb⟩) (fun _ _ ↦ rfl)
private lemma prod_reflection_pos_sign {R Rpos O Opos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hO_sub : O ⊆ R)
    (hO_refl : ∀ γ ∈ R, ∀ α ∈ O, euclideanReflection γ α ∈ O)
    (hOpos : ∀ α, α ∈ Opos ↔ α ∈ O ∧ α ∈ Rpos) {γ : EuclideanSpace ℝ ι} (hγ : γ ∈ R)
    (x : EuclideanSpace ℝ ι) :
    ∏ α ∈ Opos, ⟪α, euclideanReflection γ x⟫_ℝ =
      (if γ ∈ O then -1 else 1) * ∏ α ∈ Opos, ⟪α, x⟫_ℝ := by classical
  have hO_neg : ∀ α ∈ O, -α ∈ O := fun α hα ↦
    euclideanReflection_self (hR.ne_zero (hO_sub hα)) ▸ hO_refl α (hO_sub hα) α hα
  have hO_or : ∀ α ∈ O, α ∈ Opos ∨ -α ∈ Opos := fun α hα ↦ (hpos.mem_or_neg_mem hR (hO_sub hα)).imp
    (fun h ↦ (hOpos α).mpr ⟨hα, h⟩) (fun h ↦ (hOpos (-α)).mpr ⟨hO_neg α hα, h⟩)
  have hOpos_neg : ∀ α ∈ Opos, -α ∉ Opos := fun α hα hneg ↦
    hpos.neg_notMem ((hOpos α).mp hα).2 ((hOpos (-α)).mp hneg).2
  have hOpos_sub_O : Opos ⊆ O := fun α hα ↦ ((hOpos α).mp hα).1
  let S := Opos.filter (fun α ↦ euclideanReflection γ α ∉ Opos)
  let T := Opos.filter (fun α ↦ euclideanReflection γ α ∈ Opos)
  have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hST_union : S ∪ T = Opos := by ext α; simp [S, T]; tauto
  have hneg_mem_S : ∀ α ∈ S, -euclideanReflection γ α ∈ S := fun α hα ↦ by
    have h1 := Finset.mem_filter.mp hα
    exact Finset.mem_filter.mpr ⟨(hO_or _ (hO_refl γ hγ α (hOpos_sub_O h1.1))).resolve_left h1.2,
      by simpa using hOpos_neg α h1.1⟩
  have hS : ∏ α ∈ S, ⟪euclideanReflection γ α, x⟫_ℝ = (-1 : ℝ) ^ S.card * ∏ α ∈ S, ⟪α, x⟫_ℝ := by
    rw [Finset.prod_congr rfl fun α _ ↦ show ⟪euclideanReflection γ α, x⟫_ℝ =
        (-1 : ℝ) * ⟪-euclideanReflection γ α, x⟫_ℝ by simp [inner_neg_left],
      Finset.prod_mul_distrib, Finset.prod_const,
      prod_of_invol (g := fun α ↦ ⟪α, x⟫_ℝ) hneg_mem_S (fun _ _ ↦ by simp)]
  have hT : ∏ α ∈ T, ⟪euclideanReflection γ α, x⟫_ℝ = ∏ α ∈ T, ⟪α, x⟫_ℝ :=
    prod_of_invol (f := euclideanReflection γ) (g := fun α ↦ ⟪α, x⟫_ℝ)
      (fun α hα ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hα).2,
        by simpa using (Finset.mem_filter.mp hα).1⟩) (fun _ _ ↦ by simp)
  rw [Finset.prod_congr rfl (fun α _ ↦ (inner_euclideanReflection_left γ α x).symm),
    ← hST_union, Finset.prod_union hST_disj, Finset.prod_union hST_disj, hS, hT, mul_assoc]; congr 1
  have hfixed : ∀ α ∈ S, -euclideanReflection γ α = α → α = γ ∨ α = -γ := fun α hα heq ↦
    eq_self_or_neg_of_reflection_eq_neg hR hγ (hO_sub (hOpos_sub_O (Finset.mem_filter.mp hα).1))
      (by simpa using congrArg Neg.neg heq)
  by_cases hγO : γ ∈ O
  · simp only [hγO, ↓reduceIte]; let δ := if γ ∈ Opos then γ else -γ
    have hδp : δ ∈ Opos := by
      by_cases h : γ ∈ Opos; · simp [δ, h]
      · simpa [δ, h] using (hO_or γ hγO).resolve_left h
    have hδ_fix : -euclideanReflection γ δ = δ := by
      by_cases h : γ ∈ Opos <;> simp [δ, h, euclideanReflection_self (hR.ne_zero hγ),
        euclideanReflection_neg_self (hR.ne_zero hγ)]
    have hδS : δ ∈ S := Finset.mem_filter.mpr ⟨hδp, fun hm ↦ hOpos_neg _ hm (by rwa [hδ_fix])⟩
    have hδuniq : ∀ α ∈ S, α = γ ∨ α = -γ → α = δ := fun α hα hor ↦ by
      by_cases h : γ ∈ Opos <;> simp only [δ, h, ↓reduceIte]
      · exact hor.resolve_right fun heq ↦ hOpos_neg γ h (heq ▸ (Finset.mem_filter.mp hα).1)
      · exact hor.resolve_left fun heq ↦ h (heq ▸ (Finset.mem_filter.mp hα).1)
    have heven := even_card_of_involutive_no_fixed (S.erase δ) (fun α ↦ -euclideanReflection γ α)
      (fun α hα ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hα).1 (by
        simpa [hδ_fix] using congrArg (fun v ↦ -euclideanReflection γ v) heq),
        hneg_mem_S α (Finset.mem_of_mem_erase hα)⟩) (fun _ _ ↦ by simp) (fun α hα heq ↦
        (Finset.mem_erase.mp hα).1 (hδuniq α (Finset.mem_of_mem_erase hα)
          (hfixed α (Finset.mem_of_mem_erase hα) heq)))
    rw [← Finset.card_erase_add_one hδS, pow_succ, heven.neg_one_pow, one_mul]
  · simp only [hγO, ↓reduceIte]
    exact (even_card_of_involutive_no_fixed S (fun α ↦ -euclideanReflection γ α) hneg_mem_S
      (fun _ _ ↦ by simp) fun α hα heq ↦ by
        have hαO := hOpos_sub_O (Finset.mem_filter.mp hα).1
        rcases hfixed α hα heq with rfl | rfl <;>
          [exact hγO hαO; exact hγO (by simpa using hO_neg (-γ) hαO)]).neg_one_pow
/-- Reflecting across any root $\gamma \in R$ negates `eval _ (rootProdPoly Rpos)`. -/
theorem eval_rootProdPoly_reflection {R Rpos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    {γ : EuclideanSpace ℝ ι} (hγ : γ ∈ R) (x : EuclideanSpace ℝ ι) :
    MvPolynomial.eval (fun i ↦ euclideanReflection γ x i) (rootProdPoly Rpos) =
      -MvPolynomial.eval (fun i ↦ x i) (rootProdPoly Rpos) := by
  simpa [hγ, eval_rootProdPoly] using prod_reflection_pos_sign hR hpos Finset.Subset.rfl
    (fun δ hδ α hα ↦ hR.reflection_mem hδ hα)
    (fun α ↦ ⟨fun h ↦ ⟨hpos.subset h, h⟩, fun h ↦ h.2⟩) hγ x

private noncomputable def reflMat [DecidableEq ι] (γ : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  (if i = j then 1 else 0) - 2 * γ i * γ j / ‖γ‖ ^ 2
private lemma reflMat_symm [DecidableEq ι] (γ : EuclideanSpace ℝ ι) (i j : ι) :
    reflMat γ i j = reflMat γ j i := by simp only [reflMat, eq_comm]; ring
private lemma sum_reflMat_mul_reflMat [DecidableEq ι] {γ : EuclideanSpace ℝ ι} (hγ : γ ≠ 0)
    (j k : ι) : ∑ i : ι, reflMat γ i j * reflMat γ i k = if j = k then 1 else 0 := by
  have hnorm : ‖γ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hγ)
  have hsq : ∑ i : ι, γ i * γ i = ‖γ‖ ^ 2 :=
    EuclideanSpace.real_norm_sq_eq γ ▸ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  simp_rw [show ∀ i : ι, reflMat γ i j * reflMat γ i k =
      ((if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0)) -
        (if i = j then 1 else 0) * (2 * γ i * γ k / ‖γ‖ ^ 2) -
        (if i = k then 1 else 0) * (2 * γ i * γ j / ‖γ‖ ^ 2) +
        (γ i * γ i) * (4 * γ j * γ k / (‖γ‖ ^ 2 * ‖γ‖ ^ 2)) from
      fun _ ↦ by simp only [reflMat]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsq,
    show ∑ i : ι, (if i = j then (1 : ℝ) else 0) * (if i = k then 1 else 0) =
      if j = k then 1 else 0 by rw [Finset.sum_eq_single j] <;> simp +contextual,
    show ∑ i : ι, (if i = j then (1 : ℝ) else 0) * (2 * γ i * γ k / ‖γ‖ ^ 2) =
      2 * γ j * γ k / ‖γ‖ ^ 2 by rw [Finset.sum_eq_single j] <;> simp +contextual,
    show ∑ i : ι, (if i = k then (1 : ℝ) else 0) * (2 * γ i * γ j / ‖γ‖ ^ 2) =
      2 * γ k * γ j / ‖γ‖ ^ 2 by rw [Finset.sum_eq_single k] <;> simp +contextual]
  field_simp [hnorm]; ring
private noncomputable def reflectionAlgHom [DecidableEq ι] (γ : EuclideanSpace ℝ ι) :
    MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  MvPolynomial.aeval fun i ↦ ∑ j : ι, MvPolynomial.C (reflMat γ i j) * MvPolynomial.X j
private lemma eval_reflectionAlgHom [DecidableEq ι] (γ x : EuclideanSpace ℝ ι)
    (p : MvPolynomial ι ℝ) : MvPolynomial.eval (fun i ↦ x i) (reflectionAlgHom γ p) =
      MvPolynomial.eval (fun i ↦ euclideanReflection γ x i) p := by
  have hfun : ∀ i : ι, MvPolynomial.eval (fun j ↦ x j)
      (∑ j : ι, MvPolynomial.C (reflMat γ i j) * MvPolynomial.X j) =
      euclideanReflection γ x i := fun i ↦ by
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, reflMat, sub_mul,
      Finset.sum_sub_distrib]
    rw [show ∑ j : ι, (if i = j then (1 : ℝ) else 0) * x j = x i by
        rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm],
      show ∑ j : ι, 2 * γ i * γ j / ‖γ‖ ^ 2 * x j = (2 * ⟪γ, x⟫_ℝ / ‖γ‖ ^ 2) * γ i by
        rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring,
      euclideanReflection]; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [reflectionAlgHom]; induction p using MvPolynomial.induction_on with
  | C => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ i hp => simp [hp, hfun i]
private lemma pderiv_reflectionAlgHom [DecidableEq ι] (γ : EuclideanSpace ℝ ι) (i : ι)
    (p : MvPolynomial ι ℝ) : MvPolynomial.pderiv i (reflectionAlgHom γ p) =
      ∑ j : ι, MvPolynomial.C (reflMat γ j i) * reflectionAlgHom γ (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp [reflectionAlgHom]
  | add _ _ hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, hp,
      show MvPolynomial.pderiv i (reflectionAlgHom γ (MvPolynomial.X k)) =
          MvPolynomial.C (reflMat γ k i) by
        simp only [reflectionAlgHom, MvPolynomial.aeval_X, map_sum, MvPolynomial.pderiv_C_mul,
          MvPolynomial.pderiv_X]
        rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]]
    simp_rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, mul_add,
      Finset.sum_add_distrib]
    rw [show ∑ j : ι, MvPolynomial.C (reflMat γ j i) *
        (reflectionAlgHom γ (MvPolynomial.pderiv j p) * reflectionAlgHom γ (MvPolynomial.X k)) =
        (∑ j : ι, MvPolynomial.C (reflMat γ j i) * reflectionAlgHom γ (MvPolynomial.pderiv j p)) *
          reflectionAlgHom γ (MvPolynomial.X k) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1; rw [Finset.sum_eq_single k] <;>
      simp +contextual [Pi.single_eq_of_ne, eq_comm, mul_comm]
private lemma sum_reflMat_bilinear [DecidableEq ι] {γ : EuclideanSpace ℝ ι} (hγ : γ ≠ 0)
    (F : ι → ι → MvPolynomial ι ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, MvPolynomial.C (reflMat γ j i) * (MvPolynomial.C (reflMat γ k i) *
      F j k) = ∑ j : ι, F j j := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  simp_rw [show ∀ k : ι, ∑ i : ι, MvPolynomial.C (reflMat γ j i) *
      (MvPolynomial.C (reflMat γ k i) * F j k) = MvPolynomial.C (if j = k then 1 else 0) * F j k
    from fun k ↦ by
      simp_rw [show ∀ i, MvPolynomial.C (reflMat γ j i) * (MvPolynomial.C (reflMat γ k i) *
        F j k) = MvPolynomial.C (reflMat γ i j * reflMat γ i k) * F j k from fun i ↦ by
        rw [reflMat_symm γ j i, reflMat_symm γ k i, ← mul_assoc, ← map_mul],
        ← Finset.sum_mul, ← map_sum, sum_reflMat_mul_reflMat hγ]]
  rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
private lemma sum_pderiv_mul_pderiv_reflectionAlgHom [DecidableEq ι] {γ : EuclideanSpace ℝ ι}
    (hγ : γ ≠ 0) (p q : MvPolynomial ι ℝ) :
    ∑ i : ι, MvPolynomial.pderiv i (reflectionAlgHom γ p) *
        MvPolynomial.pderiv i (reflectionAlgHom γ q) =
      reflectionAlgHom γ (∑ i : ι, MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) := by
  rw [show ∑ i : ι, MvPolynomial.pderiv i (reflectionAlgHom γ p) *
      MvPolynomial.pderiv i (reflectionAlgHom γ q) = ∑ i : ι, ∑ j : ι, ∑ k : ι,
        MvPolynomial.C (reflMat γ j i) * (MvPolynomial.C (reflMat γ k i) *
          (reflectionAlgHom γ (MvPolynomial.pderiv j p) *
            reflectionAlgHom γ (MvPolynomial.pderiv k q))) by
      simp_rw [pderiv_reflectionAlgHom, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring, sum_reflMat_bilinear hγ, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (map_mul ..).symm
private lemma laplacian_reflectionAlgHom [DecidableEq ι] {γ : EuclideanSpace ℝ ι} (hγ : γ ≠ 0)
    (p : MvPolynomial ι ℝ) :
    ∑ i : ι, MvPolynomial.pderiv i (MvPolynomial.pderiv i (reflectionAlgHom γ p)) =
      reflectionAlgHom γ (∑ i : ι, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
  simp_rw [pderiv_reflectionAlgHom, map_sum, MvPolynomial.pderiv_C_mul, pderiv_reflectionAlgHom,
    Finset.mul_sum, sum_reflMat_bilinear hγ]
private lemma sum_erase_eq_sum_subtype [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (i₀ : ι) (f : ι → M) : ∑ j ∈ Finset.univ.erase i₀, f j = ∑ k : {j : ι // j ≠ i₀}, f k.val :=
  Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun s _ ↦ ⟨s.val, Finset.mem_erase.mpr ⟨s.property, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
private lemma rootLinearPoly_dvd_of_eval_zero {α : EuclideanSpace ℝ ι} (hα : α ≠ 0)
    {q : MvPolynomial ι ℝ}
    (hq : ∀ x : EuclideanSpace ℝ ι, ⟪α, x⟫_ℝ = 0 → MvPolynomial.eval (fun i ↦ x i) q = 0) :
    rootLinearPoly α ∣ q := by classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, α i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hα (by ext i; exact h i)
  let e : ι ≃ Option {j : ι // j ≠ i₀} :=
    { toFun := fun j ↦ if hj : j = i₀ then none else some ⟨j, hj⟩, invFun :=
      fun o ↦ o.elim i₀ (·.val)
      left_inv := fun j ↦ by by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun | none => by simp | some s => by simp [s.property] }
  let φ := (MvPolynomial.renameEquiv ℝ e).trans (MvPolynomial.optionEquivLeft ℝ {j : ι // j ≠ i₀})
  let rest : MvPolynomial {j : ι // j ≠ i₀} ℝ :=
    ∑ j : {j : ι // j ≠ i₀}, MvPolynomial.C (-(α j.val / α i₀)) * MvPolynomial.X j
  have hφ_lin : φ (rootLinearPoly α) =
      Polynomial.C (MvPolynomial.C (α i₀)) * (Polynomial.X - Polynomial.C rest) := by
    rw [rootLinearPoly, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), map_add, map_mul, map_sum,
      sum_erase_eq_sum_subtype i₀ (fun j ↦ φ (MvPolynomial.C (α j) * MvPolynomial.X j)),
      show ∑ k : {j : ι // j ≠ i₀}, φ (MvPolynomial.C (α k.val) * MvPolynomial.X k.val) =
        Polynomial.C (∑ k : {j : ι // j ≠ i₀}, MvPolynomial.C (α k.val) * MvPolynomial.X k) by
        rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [φ, e, k.property],
      mul_sub, ← Polynomial.C_mul, show MvPolynomial.C (α i₀) * rest =
        -(∑ k : {j : ι // j ≠ i₀}, MvPolynomial.C (α k.val) * MvPolynomial.X k) by
        simp only [rest, Finset.mul_sum, ← mul_assoc, ← map_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← neg_mul, ← map_neg]; congr 2; field_simp [hi₀],
      map_neg, sub_neg_eq_add]; simp [φ, e]
  have heval_zero : Polynomial.eval rest (φ q) = 0 := by
    apply MvPolynomial.funext; intro y; let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦
      if hj : j = i₀ then -(∑ k : {k : ι // k ≠ i₀}, (α k.val / α i₀) * y k) else y ⟨j, hj⟩
    have hinner : ⟪α, x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        sum_erase_eq_sum_subtype i₀ (fun j ↦ ⟪α j, x j⟫_ℝ),
        Finset.sum_congr rfl fun k _ ↦ show ⟪α k.val, x k.val⟫_ℝ =
          y k * α k.val by simp [x, k.property]]
      simp only [RCLike.inner_apply, conj_trivial, x, ↓reduceDIte, neg_mul, Finset.sum_mul]
      simp_rw [show ∀ k : {k : ι // k ≠ i₀}, α k.val / α i₀ * y k * α i₀ = y k * α k.val from
        fun _ ↦ by field_simp [hi₀]]; ring
    have hbridge : ∀ p : MvPolynomial ι ℝ, MvPolynomial.eval y (Polynomial.eval rest (φ p)) =
        MvPolynomial.eval (fun j ↦ x j) p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C => simp [φ] | add _ _ hp₁ hp₂ => simp [hp₁, hp₂]
      | mul_X p₁ j hp₁ =>
        rw [map_mul, Polynomial.eval_mul, map_mul, map_mul, hp₁]; congr 1; by_cases hj : j = i₀
        · subst hj; simp [φ, e, rest, x, neg_mul, Finset.sum_neg_distrib]
        · simp [φ, e, hj, x]
    rw [hbridge q, hq x hinner, map_zero]
  rcases Polynomial.dvd_iff_isRoot.mpr heval_zero with ⟨r, hr⟩
  refine ⟨φ.symm (Polynomial.C (MvPolynomial.C (α i₀)⁻¹) * r), φ.injective ?_⟩
  rw [map_mul, hφ_lin, AlgEquiv.apply_symm_apply, hr]
  have h1 : Polynomial.C (MvPolynomial.C (α i₀)) * Polynomial.C (MvPolynomial.C (α i₀)⁻¹) =
      (1 : Polynomial (MvPolynomial {j : ι // j ≠ i₀} ℝ)) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hi₀, map_one, map_one]
  linear_combination -((Polynomial.X - Polynomial.C rest) * r) * h1
private lemma irreducible_rootLinearPoly {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    Irreducible (rootLinearPoly α) := by
  have hne := rootLinearPoly_ne_zero hα
  have hdeg : (rootLinearPoly α).totalDegree = 1 := (isHomogeneous_rootLinearPoly α).totalDegree hne
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun a b hab ↦ ?_⟩
  · have htd := MvPolynomial.totalDegree_mul_of_isDomain hne u⁻¹.ne_zero
    rw [hdeg, ← hu, u.mul_inv, MvPolynomial.totalDegree_one] at htd; omega
  · have ha_ne : a ≠ 0 := fun ha ↦ hne (by simp [hab, ha])
    have hb_ne : b ≠ 0 := fun hb ↦ hne (by simp [hab, hb])
    have htd := MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne; rw [← hab, hdeg] at htd
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha0 | hb0 <;> [left; right]
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha0
      exact ha0 ▸ (IsUnit.mk0 (a.coeff 0) fun h ↦ ha_ne (by rw [ha0, h, map_zero])).map _
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hb0
      exact hb0 ▸ (IsUnit.mk0 (b.coeff 0) fun h ↦ hb_ne (by rw [hb0, h, map_zero])).map _
private lemma not_associated_rootLinearPoly {α β : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hnot : ∀ c : ℝ, c • α ≠ β) :
    ¬Associated (rootLinearPoly α) (rootLinearPoly β) := by
  rintro ⟨u, hu⟩; have hneα := rootLinearPoly_ne_zero hα; have hneβ := rootLinearPoly_ne_zero hβ
  have htd := MvPolynomial.totalDegree_mul_of_isDomain hneα u.ne_zero
  rw [hu, (isHomogeneous_rootLinearPoly α).totalDegree hneα,
    (isHomogeneous_rootLinearPoly β).totalDegree hneβ] at htd
  have hu0 : (u : MvPolynomial ι ℝ).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hu0
  refine hnot ((u : MvPolynomial ι ℝ).coeff 0) (by
    ext i; have hpd := congrArg (MvPolynomial.pderiv i) hu
    rw [hu0, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      pderiv_rootLinearPoly, pderiv_rootLinearPoly, ← map_mul] at hpd
    simpa [mul_comm] using MvPolynomial.C_injective _ _ hpd)
private lemma eq_zero_of_antisym_rootProd [DecidableEq ι] {R Rpos S : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hS : S ⊆ Rpos)
    {q : MvPolynomial ι ℝ} {d : ℕ} (hq_hom : MvPolynomial.IsHomogeneous q d) (hd : d < S.card)
    (hanti : ∀ γ ∈ S, reflectionAlgHom γ q = -q) : q = 0 := by classical
  have hdvd : rootProdPoly S ∣ q := by
    rw [rootProdPoly]
    refine Finset.prod_dvd_of_isRelPrime (fun α hα β hβ hab r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ?_)
      fun γ hγ ↦ rootLinearPoly_dvd_of_eval_zero (hR.ne_zero (hpos.subset (hS hγ))) fun x hx ↦ ?_
    · rcases (irreducible_rootLinearPoly (hR.ne_zero (hpos.subset (hS hα)))).isUnit_or_isUnit
          he₁ with hu | he₁u; · exact hu
      rcases (irreducible_rootLinearPoly (hR.ne_zero (hpos.subset (hS hβ)))).isUnit_or_isUnit
          he₂ with hu | he₂u; · exact hu
      refine absurd (Associated.trans (Associated.symm ⟨he₁u.unit, by simpa using he₁.symm⟩)
          ⟨he₂u.unit, by simpa using he₂.symm⟩) (not_associated_rootLinearPoly
          (hR.ne_zero (hpos.subset (hS hα))) (hR.ne_zero (hpos.subset (hS hβ))) fun c hc ↦ ?_)
      rcases hR.smul_eq_one_or_neg_one (hpos.subset (hS hα))
          (hc ▸ hpos.subset (hS hβ)) with rfl | rfl
      · exact hab (by simpa using hc)
      · rw [neg_one_smul] at hc; exact hpos.neg_notMem (hS hα) (hc ▸ hS hβ)
    · have hev := congrArg (MvPolynomial.eval (fun i ↦ x i)) (hanti γ hγ)
      rw [eval_reflectionAlgHom, euclideanReflection_eq_self_of_inner_eq_zero hx, map_neg] at hev
      linarith
  have hS_ne : rootProdPoly S ≠ 0 := by
    rcases hpos.openWeylChamber_nonempty with ⟨x, hx⟩; intro h0
    have hval : ∏ α ∈ S, ⟪α, x⟫_ℝ = 0 := by rw [← eval_rootProdPoly, h0, map_zero]
    linarith [Finset.prod_pos fun α hα ↦ hx α (hS hα)]
  by_contra hq_ne; have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hq_ne
  rw [(isHomogeneous_rootProdPoly S).totalDegree hS_ne] at hle; have := hq_hom.totalDegree_le; omega
/-- Dunkl--Xu polynomial harmonicity: the formal Laplacian of `rootProdPoly Rpos` vanishes. -/
theorem laplacian_rootProdPoly_eq_zero {R Rpos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) :
    ∑ i : ι, MvPolynomial.pderiv i (MvPolynomial.pderiv i (rootProdPoly Rpos)) = 0 := by
  classical
  by_cases hcard : Rpos.card < 2
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdeg1 : (MvPolynomial.pderiv i (rootProdPoly Rpos)).totalDegree = 0 := by
      have := ((isHomogeneous_rootProdPoly Rpos).pderiv (i := i)).totalDegree_le; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg1; rw [hdeg1, MvPolynomial.pderiv_C]
  · refine eq_zero_of_antisym_rootProd hR hpos Finset.Subset.rfl
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
        simpa [Nat.sub_sub] using ((isHomogeneous_rootProdPoly Rpos).pderiv (i := i)).pderiv)
      (by omega) fun γ hγ ↦ ?_
    have hγR := hpos.subset hγ
    have hrefl_p : reflectionAlgHom γ (rootProdPoly Rpos) = -rootProdPoly Rpos :=
      MvPolynomial.funext fun y ↦ by
        simpa using (eval_reflectionAlgHom γ (WithLp.toLp 2 y) (rootProdPoly Rpos)).trans
          (eval_rootProdPoly_reflection hR hpos hγR (WithLp.toLp 2 y))
    have hlap := laplacian_reflectionAlgHom (hR.ne_zero hγR) (rootProdPoly Rpos)
    rw [hrefl_p] at hlap; simpa using hlap.symm
private lemma pderiv_rootProdPoly (Rpos : Finset (EuclideanSpace ℝ ι)) (i : ι) :
    MvPolynomial.pderiv i (rootProdPoly Rpos) =
      ∑ α ∈ Rpos, MvPolynomial.C (α i) * rootProdPoly (Rpos.erase α) := by classical
  induction Rpos using Finset.induction_on with
  | empty => simp [rootProdPoly]
  | insert a s ha ih =>
    rw [rootProdPoly, Finset.prod_insert ha, MvPolynomial.pderiv_mul, pderiv_rootLinearPoly,
      ← rootProdPoly_def, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp only [rootProdPoly, Finset.erase_insert_of_ne (fun h : a = β ↦ ha (h ▸ hβ)),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring
private lemma pderiv_pderiv_rootProdPoly (Rpos : Finset (EuclideanSpace ℝ ι)) (i : ι) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv i (rootProdPoly Rpos)) = ∑ α ∈ Rpos,
      ∑ β ∈ Rpos.erase α, MvPolynomial.C (α i * β i) * rootProdPoly ((Rpos.erase α).erase β) := by
  classical
  rw [pderiv_rootProdPoly, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [MvPolynomial.pderiv_C_mul, pderiv_rootProdPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← map_mul]
/-- Unweighted rational harmonicity identity on `openWeylChamber Rpos`. -/
theorem sum_norm_sq_div_inner_sq_eq {R Rpos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ openWeylChamber Rpos) :
    ∑ α ∈ Rpos, ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 =
      ∑ α ∈ Rpos, ∑ β ∈ Rpos, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) := by classical
  have hlap := congrArg (MvPolynomial.eval (fun i ↦ x i)) (laplacian_rootProdPoly_eq_zero hR hpos)
  rw [map_zero, map_sum] at hlap; have hexpand : ∑ i : ι, MvPolynomial.eval (fun j ↦ x j)
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i (rootProdPoly Rpos))) =
      (∏ γ ∈ Rpos, ⟪γ, x⟫_ℝ) *
        ∑ α ∈ Rpos, ∑ β ∈ Rpos.erase α, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) := by
    simp_rw [pderiv_pderiv_rootProdPoly, map_sum, map_mul, MvPolynomial.eval_C, eval_rootProdPoly]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [← Finset.sum_mul, show ∑ i : ι, α i * β i = ⟪α, β⟫_ℝ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
      ← Finset.mul_prod_erase Rpos _ hα, ← Finset.mul_prod_erase (Rpos.erase α) _ hβ]
    field_simp [(hx α hα).ne', (hx β (Finset.mem_of_mem_erase hβ)).ne']
  have hoff := (mul_eq_zero.mp (hexpand ▸ hlap)).resolve_left
    (Finset.prod_pos fun γ hγ ↦ hx γ hγ).ne'
  rw [Finset.sum_congr rfl fun α hα ↦ show ∑ β ∈ Rpos, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) =
      ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 + ∑ β ∈ Rpos.erase α, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) by
      rw [← Finset.add_sum_erase _ _ hα, real_inner_self_eq_norm_sq, ← sq ⟪α, x⟫_ℝ],
    Finset.sum_add_distrib, hoff, add_zero]
private lemma hasFDerivAt_prod_inner (s : Finset (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z ↦ ∏ α ∈ s, ⟪α, z⟫_ℝ)
      (∑ α ∈ s, (∏ β ∈ s.erase α, ⟪β, y⟫_ℝ) • innerSL ℝ α) y := by classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) y
  | insert a t ha ih =>
    rw [show (fun z ↦ ∏ α ∈ insert a t, ⟪α, z⟫_ℝ) =
      (⇑(innerSL ℝ a) * fun z ↦ ∏ α ∈ t, ⟪α, z⟫_ℝ) by ext z; simp [Finset.prod_insert ha]]
    convert (innerSL ℝ a).hasFDerivAt.mul ih using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1; refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h : a = β ↦ ha (h ▸ hβ)), Finset.prod_insert (by simp [ha]),
      smul_smul, innerSL_apply_apply]
/-- Analytic harmonicity: the Euclidean Laplacian of $x \mapsto \prod_{\alpha \in R_+}
\langle \alpha, x \rangle$ vanishes identically on `EuclideanSpace ℝ ι`. -/
theorem analytic_laplacian_rootProd_eq_zero {R Rpos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ ι ↦ ∏ α ∈ Rpos, ⟪α, x⟫_ℝ) = 0 := by classical
  let e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.basisFun ι ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]; ext x
  simp only [Pi.zero_apply]
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ∏ α ∈ Rpos, ⟪α, y⟫_ℝ) =
      fun y ↦ ∑ α ∈ Rpos, (∏ β ∈ Rpos.erase α, ⟪β, y⟫_ℝ) • innerSL ℝ α := by
    ext y v; rw [(hasFDerivAt_prod_inner Rpos y).fderiv]
  have hterm : ∀ i : ι, iteratedFDeriv ℝ 2 (fun y ↦ ∏ α ∈ Rpos, ⟪α, y⟫_ℝ) x ![e i, e i] =
      MvPolynomial.eval (fun j ↦ x j)
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i (rootProdPoly Rpos))) := fun i ↦ by
    rw [iteratedFDeriv_two_apply, hfderiv, (HasFDerivAt.fun_sum fun α _ ↦
      (hasFDerivAt_prod_inner (Rpos.erase α) x).smul_const (innerSL ℝ α)).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pderiv_pderiv_rootProdPoly, map_sum, map_mul, MvPolynomial.eval_C,
      eval_rootProdPoly]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [real_inner_comm (e i) α, EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι),
      real_inner_comm (e i) β, EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι)]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum, laplacian_rootProdPoly_eq_zero hR hpos,
    map_zero]
/-- Any reflection-invariant subset of a Euclidean root system is a Euclidean root system. -/
lemma IsEuclideanRootSystem.subset_of_reflection_invariant {R O : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hO_sub : O ⊆ R)
    (hO_refl : ∀ α ∈ O, ∀ β ∈ O, euclideanReflection α β ∈ O) : IsEuclideanRootSystem O :=
  ⟨fun _ hα ↦ hR.ne_zero (hO_sub hα),
   fun _ hα _ hc ↦ hR.smul_eq_one_or_neg_one (hO_sub hα) (hO_sub hc), hO_refl⟩
/-- Intersecting a positive system with `O ⊆ R` yields a positive system for `O`. -/
lemma IsPositiveSystem.inter_subset {R Rpos O Opos : Finset (EuclideanSpace ℝ ι)}
    (hpos : IsPositiveSystem R Rpos) (hO_sub : O ⊆ R)
    (hOpos : ∀ α, α ∈ Opos ↔ α ∈ O ∧ α ∈ Rpos) : IsPositiveSystem O Opos := by
  rcases hpos with ⟨β, hβ, rfl⟩; refine ⟨β, fun α hα ↦ hβ α (hO_sub hα), by
    ext α; rw [hOpos, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun ⟨hO, _, hlt⟩ ↦ ⟨hO, hlt⟩, fun ⟨hO, hlt⟩ ↦ ⟨hO, hO_sub hO, hlt⟩⟩⟩
/-- Cross-orbit gradient orthogonality for disjoint reflection-invariant subsets `O₁, O₂ ⊆ R`. -/
theorem sum_pderiv_mul_pderiv_eq_zero {R Rpos O₁ O₂ O₁pos O₂pos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hO₁_sub : O₁ ⊆ R) (hO₂_sub : O₂ ⊆ R) (hdisj : Disjoint O₁ O₂)
    (hO₁_inv : ∀ γ ∈ R, ∀ α ∈ O₁, euclideanReflection γ α ∈ O₁)
    (hO₂_inv : ∀ γ ∈ R, ∀ α ∈ O₂, euclideanReflection γ α ∈ O₂)
    (hO₁pos : ∀ α, α ∈ O₁pos ↔ α ∈ O₁ ∧ α ∈ Rpos) (hO₂pos : ∀ α, α ∈ O₂pos ↔ α ∈ O₂ ∧ α ∈ Rpos) :
    ∑ i : ι, MvPolynomial.pderiv i (rootProdPoly O₁pos) *
        MvPolynomial.pderiv i (rootProdPoly O₂pos) = 0 := by classical
  by_cases h1 : O₁pos.card = 0; · simp [Finset.card_eq_zero.mp h1, rootProdPoly]
  by_cases h2 : O₂pos.card = 0; · simp [Finset.card_eq_zero.mp h2, rootProdPoly]
  have hU_disj : Disjoint O₁pos O₂pos := Finset.disjoint_left.mpr fun α ha hb ↦
    Finset.disjoint_left.mp hdisj ((hO₁pos α).mp ha).1 ((hO₂pos α).mp hb).1
  have hU_sub : O₁pos ∪ O₂pos ⊆ Rpos := fun α hα ↦
    (Finset.mem_union.mp hα).elim (fun h ↦ ((hO₁pos α).mp h).2) fun h ↦ ((hO₂pos α).mp h).2
  refine eq_zero_of_antisym_rootProd hR hpos hU_sub (MvPolynomial.IsHomogeneous.sum _ _ _
    fun _ _ ↦ (isHomogeneous_rootProdPoly O₁pos).pderiv.mul
      (isHomogeneous_rootProdPoly O₂pos).pderiv)
    (by rw [Finset.card_union_of_disjoint hU_disj]; omega) fun γ hγ ↦ ?_
  have hγR := hpos.subset (hU_sub hγ)
  have hrefl : ∀ (O Op : Finset (EuclideanSpace ℝ ι)), O ⊆ R →
      (∀ δ ∈ R, ∀ α ∈ O, euclideanReflection δ α ∈ O) → (∀ α, α ∈ Op ↔ α ∈ O ∧ α ∈ Rpos) →
      reflectionAlgHom γ (rootProdPoly Op) = (if γ ∈ O then (-1 : ℝ) else 1) • rootProdPoly Op :=
    fun O Op hOs hOi hOp ↦ MvPolynomial.funext fun y ↦ by
      have hy : y = fun i ↦ (WithLp.toLp 2 y) i := rfl
      rw [hy, eval_reflectionAlgHom, eval_rootProdPoly,
        prod_reflection_pos_sign hR hpos hOs hOi hOp hγR (WithLp.toLp 2 y), Algebra.smul_def,
        MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, eval_rootProdPoly]
  have hsign : (if γ ∈ O₁ then (-1 : ℝ) else 1) * (if γ ∈ O₂ then (-1 : ℝ) else 1) = -1 := by
    rcases Finset.mem_union.mp hγ with hγ₁ | hγ₂
    · have h1m := ((hO₁pos γ).mp hγ₁).1; simp [h1m, Finset.disjoint_left.mp hdisj h1m]
    · have h2m := ((hO₂pos γ).mp hγ₂).1; simp [h2m, Finset.disjoint_right.mp hdisj h2m]
  have hgrad := sum_pderiv_mul_pderiv_reflectionAlgHom (hR.ne_zero hγR)
    (rootProdPoly O₁pos) (rootProdPoly O₂pos)
  rw [hrefl O₁ O₁pos hO₁_sub hO₁_inv hO₁pos, hrefl O₂ O₂pos hO₂_sub hO₂_inv hO₂pos] at hgrad
  rw [← hgrad, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(MvPolynomial.pderiv i).map_smul, (MvPolynomial.pderiv i).map_smul,
      smul_mul_smul_comm, hsign, neg_one_smul]
/-- Cross-orbit rational orthogonality on `openWeylChamber Rpos` for disjoint reflection-invariant
subsets `O₁, O₂ ⊆ R`. -/
theorem sum_cross_orbit_inner_div_eq_zero {R Rpos O₁ O₂ O₁pos O₂pos : Finset (EuclideanSpace ℝ ι)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hO₁_sub : O₁ ⊆ R) (hO₂_sub : O₂ ⊆ R) (hdisj : Disjoint O₁ O₂)
    (hO₁_inv : ∀ γ ∈ R, ∀ α ∈ O₁, euclideanReflection γ α ∈ O₁)
    (hO₂_inv : ∀ γ ∈ R, ∀ α ∈ O₂, euclideanReflection γ α ∈ O₂)
    (hO₁pos : ∀ α, α ∈ O₁pos ↔ α ∈ O₁ ∧ α ∈ Rpos) (hO₂pos : ∀ α, α ∈ O₂pos ↔ α ∈ O₂ ∧ α ∈ Rpos)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ openWeylChamber Rpos) :
    ∑ α ∈ O₁pos, ∑ β ∈ O₂pos, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) = 0 := by classical
  have h1s : O₁pos ⊆ Rpos := fun α hα ↦ ((hO₁pos α).mp hα).2
  have h2s : O₂pos ⊆ Rpos := fun β hβ ↦ ((hO₂pos β).mp hβ).2
  have hgrad := congrArg (MvPolynomial.eval (fun i ↦ x i))
    (sum_pderiv_mul_pderiv_eq_zero hR hpos hO₁_sub hO₂_sub hdisj hO₁_inv hO₂_inv hO₁pos hO₂pos)
  rw [map_zero, map_sum] at hgrad; have hexpand : ∑ i : ι, MvPolynomial.eval (fun j ↦ x j)
        (MvPolynomial.pderiv i (rootProdPoly O₁pos) * MvPolynomial.pderiv i (rootProdPoly O₂pos)) =
      (∏ α ∈ O₁pos, ⟪α, x⟫_ℝ) * (∏ β ∈ O₂pos, ⟪β, x⟫_ℝ) *
        ∑ α ∈ O₁pos, ∑ β ∈ O₂pos, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) := by
    simp_rw [map_mul, pderiv_rootProdPoly, map_sum, map_mul, MvPolynomial.eval_C,
      eval_rootProdPoly, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp_rw [show ∀ i : ι, α i * (∏ γ ∈ O₁pos.erase α, ⟪γ, x⟫_ℝ) *
      (β i * ∏ δ ∈ O₂pos.erase β, ⟪δ, x⟫_ℝ) = (β i * α i) *
      ((∏ γ ∈ O₁pos.erase α, ⟪γ, x⟫_ℝ) * (∏ δ ∈ O₂pos.erase β, ⟪δ, x⟫_ℝ)) from fun _ ↦ by ring,
      ← Finset.sum_mul, show ∑ i : ι, β i * α i = ⟪α, β⟫_ℝ by rw [PiLp.inner_apply]; simp,
      ← Finset.mul_prod_erase O₁pos _ hα, ← Finset.mul_prod_erase O₂pos _ hβ]
    field_simp [(hx α (h1s hα)).ne', (hx β (h2s hβ)).ne']
  exact (mul_eq_zero.mp (hexpand ▸ hgrad)).resolve_left (mul_ne_zero
    (Finset.prod_pos fun α hα ↦ hx α (h1s hα)).ne' (Finset.prod_pos fun β hβ ↦ hx β (h2s hβ)).ne')
/-- Multiplicity-weighted rational harmonicity identity on `openWeylChamber Rpos` for any
Weyl-invariant multiplicity function `k`. -/
theorem sum_multiplicity_norm_sq_div_inner_sq_eq {R Rpos : Finset (EuclideanSpace ℝ ι)}
    {k : EuclideanSpace ℝ ι → ℝ} (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos)
    (hk : IsMultiplicityFun R k) {x : EuclideanSpace ℝ ι} (hx : x ∈ openWeylChamber Rpos) :
    ∑ α ∈ Rpos, k α * ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 =
      ∑ α ∈ Rpos, ∑ β ∈ Rpos, k β * ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) := by classical
  let vals : Finset ℝ := R.image k; let level (c : ℝ) := R.filter (fun α ↦ k α = c)
  let levelPos (c : ℝ) := level c ∩ Rpos
  have hlevel_sub : ∀ c, level c ⊆ R := fun _ ↦ Finset.filter_subset _ _
  have hlevel_inv : ∀ c, ∀ γ ∈ R, ∀ α ∈ level c, euclideanReflection γ α ∈ level c :=
    fun c γ hγ α hα ↦ Finset.mem_filter.mpr ⟨hR.reflection_mem hγ (Finset.mem_filter.mp hα).1, by
      rw [(isMultiplicityFun_iff_reflection hR k).mp hk γ hγ α (Finset.mem_filter.mp hα).1,
        (Finset.mem_filter.mp hα).2]⟩
  have hlevel_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (level c₁) (level c₂) := fun _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpart : Rpos = vals.biUnion levelPos := by
    ext α; simp only [vals, levelPos, level, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨k α, ⟨α, hpos.subset h, rfl⟩, ⟨hpos.subset h, rfl⟩, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  have hdisj_pos : Set.PairwiseDisjoint (vals : Set ℝ) levelPos := fun c₁ _ c₂ _ hne ↦
    (hlevel_disj c₁ c₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsplit : ∀ f : EuclideanSpace ℝ ι → ℝ, ∑ α ∈ Rpos, k α * f α =
      ∑ c ∈ vals, c * ∑ α ∈ levelPos c, f α := fun f ↦ by
    rw [hpart, Finset.sum_biUnion hdisj_pos]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ hα ↦ by
      rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hα).1).2]
  have hlhs : ∑ α ∈ Rpos, k α * ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 =
      ∑ c ∈ vals, c * ∑ α ∈ levelPos c, ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 := by
    simpa [mul_div_assoc] using hsplit (fun α ↦ ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2)
  have hrhs : ∑ α ∈ Rpos, ∑ β ∈ Rpos, k β * ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) =
      ∑ c₁ ∈ vals, ∑ c₂ ∈ vals,
        c₂ * ∑ α ∈ levelPos c₁, ∑ β ∈ levelPos c₂, ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ) := by
    nth_rw 1 [hpart]; rw [Finset.sum_biUnion hdisj_pos]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [mul_div_assoc, hsplit]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_; rw [Finset.sum_eq_single c₁]
  · rw [sum_norm_sq_div_inner_sq_eq (hR.subset_of_reflection_invariant (hlevel_sub c₁)
      (fun α hα β hβ ↦ hlevel_inv c₁ α (hlevel_sub c₁ hα) β hβ))
      (hpos.inter_subset (hlevel_sub c₁) (fun _ ↦ Finset.mem_inter))
      (fun α hα ↦ hx α (Finset.mem_inter.mp hα).2)]
  · intro c₂ _ hne; rw [sum_cross_orbit_inner_div_eq_zero hR hpos (hlevel_sub c₁) (hlevel_sub c₂)
      (hlevel_disj c₁ c₂ hne.symm) (hlevel_inv c₁) (hlevel_inv c₂) (fun _ ↦ Finset.mem_inter)
      (fun _ ↦ Finset.mem_inter) hx, mul_zero]
  · exact fun hnot ↦ absurd hc₁ hnot
end Harmonicity

section BarrierEquation
variable {ι : Type*} [Fintype ι] {Rpos : Finset (EuclideanSpace ℝ ι)} {c : EuclideanSpace ℝ ι → ℝ}

/-- Contraction estimate $\|y_1 - y_2\| \le \|x_1 - x_2\|$ for the Weyl-chamber barrier equation. -/
theorem norm_sub_le_of_weylChamber_implicit_eq (hc : ∀ α ∈ Rpos, 0 < c α)
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ ι}
    (hy₁ : y₁ ∈ openWeylChamber Rpos) (hy₂ : y₂ ∈ openWeylChamber Rpos)
    (heq₁ : y₁ = x₁ + ∑ α ∈ Rpos, (c α / ⟪α, y₁⟫_ℝ) • α)
    (heq₂ : y₂ = x₂ + ∑ α ∈ Rpos, (c α / ⟪α, y₂⟫_ℝ) • α) : ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ := by
  have hdiff : y₁ - y₂ = (x₁ - x₂) + ∑ α ∈ Rpos, (c α / ⟪α, y₁⟫_ℝ - c α / ⟪α, y₂⟫_ℝ) • α := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; nth_rw 1 [heq₁, heq₂]; abel
  have hsum : ∑ α ∈ Rpos, (c α / ⟪α, y₁⟫_ℝ - c α / ⟪α, y₂⟫_ℝ) * ⟪α, y₁ - y₂⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun α hα ↦ by
      have ha := hy₁ α hα; have hb := hy₂ α hα
      rw [inner_sub_right, show (c α / ⟪α, y₁⟫_ℝ - c α / ⟪α, y₂⟫_ℝ) * (⟪α, y₁⟫_ℝ - ⟪α, y₂⟫_ℝ) =
        -(c α * (⟪α, y₁⟫_ℝ - ⟪α, y₂⟫_ℝ) ^ 2 / (⟪α, y₁⟫_ℝ * ⟪α, y₂⟫_ℝ)) by
        field_simp [ha.ne', hb.ne']; ring]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hc α hα).le (sq_nonneg _)) (mul_pos ha hb).le)
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := by
    calc ‖y₁ - y₂‖ ^ 2 = ⟪y₁ - y₂, y₁ - y₂⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x₁ - x₂, y₁ - y₂⟫_ℝ +
            ∑ α ∈ Rpos, (c α / ⟪α, y₁⟫_ℝ - c α / ⟪α, y₂⟫_ℝ) * ⟪α, y₁ - y₂⟫_ℝ := by
          nth_rw 1 [hdiff]; rw [inner_add_left, sum_inner]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left]
      _ ≤ ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := by linarith [real_inner_le_norm (x₁ - x₂) (y₁ - y₂)]
  nlinarith [norm_nonneg (y₁ - y₂), norm_nonneg (x₁ - x₂)]
/-- Existence and uniqueness in `openWeylChamber Rpos` for the logarithmic barrier equation
$y = x + \sum_{\alpha \in R_+} \frac{c(\alpha)}{\langle \alpha, y \rangle} \alpha$. -/
theorem existsUnique_weylChamber_implicit_eq (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) (x : EuclideanSpace ℝ ι) :
    ∃! y, y ∈ openWeylChamber Rpos ∧ y = x + ∑ α ∈ Rpos, (c α / ⟪α, y⟫_ℝ) • α := by classical
  let U (y : EuclideanSpace ℝ ι) : ℝ := (1 / 2) * ‖y - x‖ ^ 2 - ∑ α ∈ Rpos, c α * Real.log ⟪α, y⟫_ℝ
  rcases hne with ⟨y₀, hy₀⟩; let M : ℝ := U y₀; let A : ℝ := ∑ α ∈ Rpos, c α * ‖α‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun α hα ↦ mul_nonneg (hc α hα).le (norm_nonneg α)
  let R : ℝ := max ‖y₀ - x‖ (2 * A + 2 * |M| + 2 * A * ‖x‖ + 2)
  let δ (α : EuclideanSpace ℝ ι) : ℝ := min ⟪α, y₀⟫_ℝ (Real.exp (-(|M| + A * (R + ‖x‖)) / c α))
  let K := Metric.closedBall x R ∩ ⋂ α ∈ Rpos, {y : EuclideanSpace ℝ ι | δ α ≤ ⟪α, y⟫_ℝ}
  have hlog_le : ∀ {y : EuclideanSpace ℝ ι}, y ∈ openWeylChamber Rpos → ∀ α ∈ Rpos,
      c α * Real.log ⟪α, y⟫_ℝ ≤ c α * ‖α‖ * (‖y - x‖ + ‖x‖) := fun {y} hy α hα ↦ by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hc α hα).le
    exact (by linarith [Real.log_le_sub_one_of_pos (hy α hα)] : Real.log ⟪α, y⟫_ℝ ≤ ⟪α, y⟫_ℝ).trans
      ((real_inner_le_norm α y).trans (mul_le_mul_of_nonneg_left
        (by simpa [sub_add_cancel] using norm_add_le (y - x) x) (norm_nonneg α)))
  have hsub_K : ∀ {y : EuclideanSpace ℝ ι}, y ∈ openWeylChamber Rpos → U y ≤ M → y ∈ K := by
    intro y hy hUy; have hsum_le : ∑ α ∈ Rpos, c α * Real.log ⟪α, y⟫_ℝ ≤ A * (‖y - x‖ + ‖x‖) :=
      (Finset.sum_le_sum fun α hα ↦ hlog_le hy α hα).trans_eq (Finset.sum_mul ..).symm
    have hnorm : ‖y - x‖ ≤ R := by
      by_contra hgt; push Not at hgt
      have h1 : 2 * A + 2 * |M| + 2 * A * ‖x‖ + 2 < ‖y - x‖ := (le_max_right _ _).trans_lt hgt
      have hq : 2 * |M| + 2 * A * ‖x‖ + 2 < ‖y - x‖ - 2 * A := by linarith
      dsimp only [U] at hUy
      nlinarith [hA, le_abs_self M, mul_nonneg hA (norm_nonneg x), h1, hq, hsum_le, abs_nonneg M]
    refine ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm,
      Set.mem_iInter₂.mpr fun α hα ↦ ?_⟩
    have herase : ∑ β ∈ Rpos.erase α, c β * Real.log ⟪β, y⟫_ℝ ≤ A * (R + ‖x‖) := by
      have hR_nn : 0 ≤ R + ‖x‖ :=
        add_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg x)
      refine (Finset.sum_le_sum fun β hβ ↦ (hlog_le hy _ (Finset.mem_of_mem_erase hβ)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hnorm le_rfl)
          (mul_nonneg (hc _ (Finset.mem_of_mem_erase hβ)).le (norm_nonneg β)))).trans ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β hβ _ ↦
        mul_nonneg (mul_nonneg (hc β hβ).le (norm_nonneg β)) hR_nn).trans_eq
        (Finset.sum_mul ..).symm
    have hsplit := (Finset.add_sum_erase Rpos (fun β ↦ c β * Real.log ⟪β, y⟫_ℝ) hα).symm
    have hlog_ge : -(|M| + A * (R + ‖x‖)) / c α ≤ Real.log ⟪α, y⟫_ℝ := (div_le_iff₀ (hc α hα)).mpr
      (by have : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
          have hM := le_abs_self M; dsimp only [U] at hUy; linarith)
    exact show δ α ≤ ⟪α, y⟫_ℝ from (min_le_right _ _).trans
      (by rw [← Real.exp_log (hy α hα)]; exact Real.exp_le_exp.mpr hlog_ge)
  have hy₀K : y₀ ∈ K := ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _,
    Set.mem_iInter₂.mpr fun _ _ ↦ show δ _ ≤ _ from min_le_left _ _⟩
  have hK_sub : K ⊆ openWeylChamber Rpos := fun y hy α hα ↦
    lt_of_lt_of_le (lt_min (hy₀ α hα) (Real.exp_pos _)) (Set.mem_iInter₂.mp hy.2 α hα)
  have hK_compact : IsCompact K := (isCompact_closedBall x R).inter_right
    (isClosed_biInter fun _ _ ↦ isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hU_cont : ContinuousOn U K :=
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn.sub
      (continuousOn_finsetSum Rpos fun α _ ↦ continuousOn_const.mul
        ((continuous_const.inner continuous_id).continuousOn.log fun y hy ↦ (hK_sub hy α ‹_›).ne'))
  rcases hK_compact.exists_isMinOn ⟨y₀, hy₀K⟩ hU_cont with ⟨y, hyK, hy_min⟩
  have hy_ch : y ∈ openWeylChamber Rpos := hK_sub hyK
  have hy_glob : IsMinOn U (openWeylChamber Rpos) y := fun z hz ↦
    if hUz : U z ≤ M then hy_min (hsub_K hz hUz) else (hy_min hy₀K).trans (le_of_not_ge hUz)
  have hderiv : HasFDerivAt U (innerSL ℝ (y - x) -
      ∑ α ∈ Rpos, (c α / ⟪α, y⟫_ℝ) • innerSL ℝ α) y := by
    have h1 := ((hasFDerivAt_id y).sub_const x).norm_sq.const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) • (2 • ((innerSL ℝ) (id y - x)).comp (ContinuousLinearMap.id ℝ _)) =
        innerSL ℝ (y - x) by ext v; simp] at h1
    exact h1.sub (HasFDerivAt.fun_sum fun α hα ↦ by
      simpa [innerSL_apply_apply, smul_smul, div_eq_mul_inv] using
        ((innerSL ℝ α).hasFDerivAt.log (hy_ch α hα).ne').const_mul (c α))
  have hv_eq : y - x - ∑ α ∈ Rpos, (c α / ⟪α, y⟫_ℝ) • α = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have h0 := congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦
      L (y - x - ∑ α ∈ Rpos, (c α / ⟪α, y⟫_ℝ) • α))
      ((hy_glob.isLocalMin ((isOpen_openWeylChamber Rpos).mem_nhds hy_ch)).hasFDerivAt_eq_zero
        hderiv)
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, zero_apply] at h0
    rw [inner_sub_left, sum_inner]; simpa [real_inner_smul_left] using h0
  have heq : y = x + ∑ α ∈ Rpos, (c α / ⟪α, y⟫_ℝ) • α :=
    sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact hv_eq)
  exact ⟨y, ⟨hy_ch, heq⟩, fun z ⟨hz_ch, hz_eq⟩ ↦ sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa using norm_sub_le_of_weylChamber_implicit_eq hc hz_ch hy_ch hz_eq heq)
    (norm_nonneg _)))⟩
/-- Unique solution $y \in \mathrm{openWeylChamber}(R_+)$ of the Weyl-chamber barrier equation
(defaulting to `x` outside the valid parameter domain). -/
noncomputable def weylChamberImplicitSol (Rpos : Finset (EuclideanSpace ℝ ι))
    (c : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  @dite _ ((openWeylChamber Rpos).Nonempty ∧ ∀ α ∈ Rpos, 0 < c α) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_weylChamber_implicit_eq h.1 h.2 x).exists.choose) (fun _ ↦ x)
/-- `weylChamberImplicitSol` takes values in `openWeylChamber Rpos`. -/
lemma weylChamberImplicitSol_mem (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) (x : EuclideanSpace ℝ ι) :
    weylChamberImplicitSol Rpos c x ∈ openWeylChamber Rpos := by
  rw [weylChamberImplicitSol, dite_eq_left_of_eq_true (eq_true ⟨hne, hc⟩)]
  exact (existsUnique_weylChamber_implicit_eq hne hc x).exists.choose_spec.1
/-- `weylChamberImplicitSol` satisfies the Weyl-chamber barrier fixed-point equation. -/
lemma weylChamberImplicitSol_eq (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) (x : EuclideanSpace ℝ ι) : weylChamberImplicitSol Rpos c x =
      x + ∑ α ∈ Rpos, (c α / ⟪α, weylChamberImplicitSol Rpos c x⟫_ℝ) • α := by
  rw [weylChamberImplicitSol, dite_eq_left_of_eq_true (eq_true ⟨hne, hc⟩)]
  exact (existsUnique_weylChamber_implicit_eq hne hc x).exists.choose_spec.2
/-- Uniqueness of `weylChamberImplicitSol` among solutions in `openWeylChamber Rpos`. -/
lemma weylChamberImplicitSol_unique (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) {x y : EuclideanSpace ℝ ι} (hy : y ∈ openWeylChamber Rpos)
    (heq : y = x + ∑ α ∈ Rpos, (c α / ⟪α, y⟫_ℝ) • α) : y = weylChamberImplicitSol Rpos c x :=
  (existsUnique_weylChamber_implicit_eq hne hc x).unique ⟨hy, heq⟩
    ⟨weylChamberImplicitSol_mem hne hc x, weylChamberImplicitSol_eq hne hc x⟩
/-- `weylChamberImplicitSol` is non-expansive (`‖S(x₁) - S(x₂)‖ ≤ ‖x₁ - x₂‖`). -/
theorem norm_weylChamberImplicitSol_sub_le (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) (x₁ x₂ : EuclideanSpace ℝ ι) :
    ‖weylChamberImplicitSol Rpos c x₁ - weylChamberImplicitSol Rpos c x₂‖ ≤ ‖x₁ - x₂‖ :=
  norm_sub_le_of_weylChamber_implicit_eq hc (weylChamberImplicitSol_mem hne hc x₁)
    (weylChamberImplicitSol_mem hne hc x₂) (weylChamberImplicitSol_eq hne hc x₁)
    (weylChamberImplicitSol_eq hne hc x₂)
/-- `weylChamberImplicitSol` is `1`-Lipschitz. -/
theorem lipschitzWith_weylChamberImplicitSol (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) : LipschitzWith 1 (weylChamberImplicitSol Rpos c) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [dist_eq_norm] using norm_weylChamberImplicitSol_sub_le hne hc x₁ x₂
/-- `weylChamberImplicitSol` is continuous. -/
theorem continuous_weylChamberImplicitSol (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) : Continuous (weylChamberImplicitSol Rpos c) :=
  (lipschitzWith_weylChamberImplicitSol hne hc).continuous
/-- `weylChamberImplicitSol` is Borel measurable. -/
theorem measurable_weylChamberImplicitSol (hne : (openWeylChamber Rpos).Nonempty)
    (hc : ∀ α ∈ Rpos, 0 < c α) : Measurable (weylChamberImplicitSol Rpos c) :=
  (continuous_weylChamberImplicitSol hne hc).measurable
end BarrierEquation

section ClassicalRootSystems
private noncomputable abbrev eVec {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)
private lemma inner_eVec {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪eVec i, x⟫_ℝ = x i := by simp [eVec, EuclideanSpace.inner_single_left]
private lemma norm_sq_eVec {d : ℕ} (i : Fin d) : ‖eVec i‖ ^ 2 = 1 := by simp [eVec]
private lemma norm_sq_signed_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) {s₁ s₂ : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) : ‖s₁ • eVec i + s₂ • eVec j‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_eVec, eVec, PiLp.single_apply,
    hij, hij.symm, ↓reduceIte]; rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
private lemma refl_eVec {d : ℕ} (i m : Fin d) :
    euclideanReflection (eVec i) (eVec m) = (if m = i then (-1 : ℝ) else 1) • eVec m := by
  have he : eVec i ≠ 0 := fun h ↦ by have := norm_sq_eVec i; simp [h] at this
  by_cases hm : m = i; · subst hm; simp [euclideanReflection_self he]
  · simp [hm, euclideanReflection_eq_self_of_inner_eq_zero, inner_eVec, eVec, Ne.symm hm]
private lemma refl_signed_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (m : Fin d) : euclideanReflection (eVec i + s • eVec j) (eVec m) =
      (if m = i ∨ m = j then -s else 1) • eVec (Equiv.swap i j m) := by
  have hnorm : ‖eVec i + s • eVec j‖ ^ 2 = 2 := by
    simpa using norm_sq_signed_pair hij (Or.inl rfl) hs
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [euclideanReflection, hnorm, mul_div_cancel_left₀ _ two_ne_zero]; by_cases hm1 : m = i
  · subst hm1; simp only [true_or, ↓reduceIte, Equiv.swap_apply_left]
    rw [show ⟪eVec m + s • eVec j, eVec m⟫_ℝ = 1 by
      simp [inner_add_left, real_inner_smul_left, inner_eVec, eVec, hij.symm], one_smul,
      sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul]
  · by_cases hm2 : m = j
    · subst hm2; simp only [or_true, ↓reduceIte, Equiv.swap_apply_right]
      rw [show ⟪eVec i + s • eVec m, eVec m⟫_ℝ = s by
        simp [inner_add_left, real_inner_smul_left, inner_eVec, eVec, hij]]
      simp [smul_add, smul_smul, hs2]
    · simp [hm1, hm2, Equiv.swap_apply_of_ne_of_ne hm1 hm2, inner_add_left,
        real_inner_smul_left, inner_eVec, eVec, Ne.symm hm1, Ne.symm hm2]
private lemma refl_sub_eVec {d : ℕ} {i j : Fin d} (hij : i ≠ j) (m : Fin d) :
    euclideanReflection (eVec i - eVec j) (eVec m) = eVec (Equiv.swap i j m) := by
  simpa [sub_eq_add_neg] using refl_signed_pair hij (Or.inr rfl) m

/-- Positive roots $\{e_i - e_j \mid i < j\}$ of type $A_{d-1}$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeAPos (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 < p.2).image
    fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 1
/-- Root system $\{e_i - e_j \mid i \ne j\}$ of type $A_{d-1}$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeA (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2).image
    fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 1
/-- Membership in `rootSystemTypeAPos d`. -/
lemma mem_rootSystemTypeAPos_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} : α ∈ rootSystemTypeAPos d ↔
    ∃ i j : Fin d, i < j ∧ α = EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 := by
  simp [rootSystemTypeAPos, eq_comm]
/-- Membership in `rootSystemTypeA d`. -/
lemma mem_rootSystemTypeA_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} : α ∈ rootSystemTypeA d ↔
    ∃ i j : Fin d, i ≠ j ∧ α = EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 := by
  simp [rootSystemTypeA, eq_comm]
/-- For every `d`, `rootSystemTypeA d` is a finite reduced Euclidean root system. -/
theorem isEuclideanRootSystem_typeA (d : ℕ) : IsEuclideanRootSystem (rootSystemTypeA d) := by
  have hnorm : ∀ α ∈ rootSystemTypeA d, ‖α‖ ^ 2 = 2 := fun α hα ↦ by
    rcases mem_rootSystemTypeA_iff.mp hα with ⟨i, j, hij, rfl⟩
    simpa [sub_eq_add_neg] using norm_sq_signed_pair hij (Or.inl rfl) (Or.inr rfl)
  refine ⟨fun α hα h0 ↦ by have := hnorm α hα; simp [h0] at this, fun α hα c hc ↦ ?_,
    fun α hα β hβ ↦ ?_⟩
  · have h1 := hnorm α hα; have h2 := hnorm (c • α) hc
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1] at h2
    exact sq_eq_one_iff.mp (by linarith)
  · rcases mem_rootSystemTypeA_iff.mp hα with ⟨i, j, hij, rfl⟩
    rcases mem_rootSystemTypeA_iff.mp hβ with ⟨a, b, hab, rfl⟩
    change euclideanReflection (eVec i - eVec j) (eVec a - eVec b) ∈ _
    rw [sub_eq_add_neg (eVec a), euclideanReflection_add, euclideanReflection_neg_right,
      refl_sub_eVec hij, refl_sub_eVec hij, ← sub_eq_add_neg]
    exact mem_rootSystemTypeA_iff.mpr ⟨_, _, (Equiv.swap i j).injective.ne hab, rfl⟩
/-- `rootSystemTypeAPos d` is a positive system for `rootSystemTypeA d`. -/
theorem isPositiveSystem_typeA (d : ℕ) :
    IsPositiveSystem (rootSystemTypeA d) (rootSystemTypeAPos d) := by
  let β : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ -((i : ℕ) : ℝ)
  have hβ : ∀ i j : Fin d, ⟪β, EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1⟫_ℝ =
      ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := fun i j ↦ by
    change ⟪β, eVec i - eVec j⟫_ℝ = _; rw [real_inner_comm, inner_sub_left, inner_eVec, inner_eVec]
    simp [β]; ring
  refine ⟨β, fun α hα ↦ ?_, ?_⟩
  · rcases mem_rootSystemTypeA_iff.mp hα with ⟨i, j, hij, rfl⟩
    exact hβ i j ▸ sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij.symm))
  · ext α; rw [mem_rootSystemTypeAPos_iff, Finset.mem_filter, mem_rootSystemTypeA_iff]
    refine ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨⟨i, j, hij.ne, h⟩, ?_⟩, fun ⟨⟨i, j, _, h⟩, hlt⟩ ↦ ⟨i, j, ?_, h⟩⟩
    · rw [h, hβ]; exact sub_pos.mpr (by exact_mod_cast hij)
    · rw [h, hβ] at hlt; exact_mod_cast sub_pos.mp hlt
/-- Characterization of the open Weyl chamber of type $A_{d-1}$. -/
lemma mem_openWeylChamber_typeA_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ openWeylChamber (rootSystemTypeAPos d) ↔ ∀ i j : Fin d, i < j → x j < x i := by
  simp only [mem_openWeylChamber_iff, mem_rootSystemTypeAPos_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h _ hα ↦ ?_⟩
  · have h0 := h _ ⟨i, j, hij, rfl⟩; change 0 < ⟪eVec i - eVec j, x⟫_ℝ at h0
    rw [inner_sub_left, inner_eVec, inner_eVec] at h0; linarith
  · rcases hα with ⟨i, j, hij, rfl⟩; change 0 < ⟪eVec i - eVec j, x⟫_ℝ
    rw [inner_sub_left, inner_eVec, inner_eVec]; linarith [h i j hij]

/-- Short positive roots $\{e_i\}$ of type $B_d$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeBShortPos (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)
/-- Short roots $\{\pm e_i\}$ of type $B_d$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeBShort (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (({1, -1} : Finset ℝ) ×ˢ Finset.univ).image
    fun p : ℝ × Fin d ↦ p.1 • EuclideanSpace.single p.2 (1 : ℝ)
/-- Long positive roots $\{e_i \pm e_j \mid i < j\}$ of type $B_d$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeBLongPos (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  rootSystemTypeAPos d ∪
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 < p.2).image
      fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 1
/-- Long roots $\{\pm e_i \pm e_j \mid i \ne j\}$ of type $B_d$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeBLong (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2) ×ˢ
    (({1, -1} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ))).image
    fun p ↦ p.2.1 • EuclideanSpace.single p.1.1 (1 : ℝ) + p.2.2 • EuclideanSpace.single p.1.2 1
/-- Positive roots of type $B_d$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeBPos (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  rootSystemTypeBLongPos d ∪ rootSystemTypeBShortPos d
/-- Root system of type $B_d$ in $\mathbb{R}^d$. -/
noncomputable def rootSystemTypeB (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  rootSystemTypeBLong d ∪ rootSystemTypeBShort d
/-- Membership in `rootSystemTypeBShort d`. -/
lemma mem_rootSystemTypeBShort_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ rootSystemTypeBShort d ↔
      ∃ (i : Fin d) (s : ℝ), (s = 1 ∨ s = -1) ∧ α = s • EuclideanSpace.single i 1 := by
  simp only [rootSystemTypeBShort, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨s, i, hs, hα⟩ ↦ ⟨i, s, hs, hα.symm⟩, fun ⟨i, s, hs, hα⟩ ↦ ⟨s, i, hs, hα.symm⟩⟩
/-- Membership in `rootSystemTypeBLong d`. -/
lemma mem_rootSystemTypeBLong_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ rootSystemTypeBLong d ↔ ∃ (i j : Fin d) (s₁ s₂ : ℝ), i ≠ j ∧ (s₁ = 1 ∨ s₁ = -1) ∧
      (s₂ = 1 ∨ s₂ = -1) ∧ α = s₁ • EuclideanSpace.single i 1 + s₂ • EuclideanSpace.single j 1 := by
  simp only [rootSystemTypeBLong, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  exact ⟨fun ⟨i, j, s₁, s₂, ⟨hij, hs₁, hs₂⟩, hα⟩ ↦ ⟨i, j, s₁, s₂, hij, hs₁, hs₂, hα.symm⟩,
    fun ⟨i, j, s₁, s₂, hij, hs₁, hs₂, hα⟩ ↦ ⟨i, j, s₁, s₂, ⟨hij, hs₁, hs₂⟩, hα.symm⟩⟩
private lemma norm_sq_typeBShort {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBShort d) : ‖α‖ ^ 2 = 1 := by
  rcases mem_rootSystemTypeBShort_iff.mp hα with ⟨i, _, rfl | rfl, rfl⟩ <;> simp
private lemma norm_sq_typeBLong {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBLong d) : ‖α‖ ^ 2 = 2 := by
  rcases mem_rootSystemTypeBLong_iff.mp hα with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
  exact norm_sq_signed_pair hij hs₁ hs₂
private lemma typeB_refl_signed_perm {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeB d) : ∃ (π : Equiv.Perm (Fin d)) (ε : Fin d → ℝ),
      (∀ m, ε m = 1 ∨ ε m = -1) ∧ ∀ m, euclideanReflection α (eVec m) = ε m • eVec (π m) := by
  rcases Finset.mem_union.mp hα with hl | hs
  · rcases mem_rootSystemTypeBLong_iff.mp hl with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    refine ⟨Equiv.swap i j, fun m ↦ if m = i ∨ m = j then -(s₁ * s₂) else 1, fun m ↦ ?_, fun m ↦ ?_⟩
    · by_cases h : m = i ∨ m = j <;> [rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl; skip]
        <;> simp [h]
    · have hs12 : s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
      rw [show s₁ • eVec i + s₂ • eVec j = s₁ • (eVec i + (s₁ * s₂) • eVec j) by
        rcases hs₁ with rfl | rfl <;> simp [smul_add, smul_smul]]
      rcases hs₁ with rfl | rfl <;>
        [skip; rw [neg_one_smul, euclideanReflection_neg_left]] <;>
        simpa using refl_signed_pair hij hs12 m
  · rcases mem_rootSystemTypeBShort_iff.mp hs with ⟨i, _, rfl | rfl, rfl⟩ <;>
      exact ⟨1, fun m ↦ if m = i then -1 else 1, fun m ↦ by by_cases hm : m = i <;> simp [hm],
        fun m ↦ by simpa using refl_eVec i m⟩

/-- For every `d`, `rootSystemTypeB d` is a finite reduced Euclidean root system. -/
theorem isEuclideanRootSystem_typeB (d : ℕ) : IsEuclideanRootSystem (rootSystemTypeB d) := by
  have hnorm_ne : ∀ α ∈ rootSystemTypeB d, α ≠ 0 := fun α hα h0 ↦ by
    rcases Finset.mem_union.mp hα with hl | hs <;>
      [have := norm_sq_typeBLong hl; have := norm_sq_typeBShort hs] <;> simp [h0] at this
  have hne_sl : ∀ {i a b : Fin d} {s s₁ s₂ c : ℝ}, a ≠ b → (s₁ = 1 ∨ s₁ = -1) →
      (s₂ = 1 ∨ s₂ = -1) → c • (s • eVec i) ≠ s₁ • eVec a + s₂ • eVec b := by
    intro i a b s s₁ s₂ c hab hs₁ hs₂ heq; have hk : ∃ k : Fin d, k ≠ i ∧ (k = a ∨ k = b) :=
      if ha : a = i then ⟨b, ha ▸ hab.symm, Or.inr rfl⟩ else ⟨a, ha, Or.inl rfl⟩
    rcases hk with ⟨k, hki, rfl | rfl⟩ <;> have h0 := congrArg (fun v ↦ v k) heq <;>
      simp [eVec, hki, hab, hab.symm] at h0 <;>
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num at h0
  have hsq1 : ∀ {u : EuclideanSpace ℝ (Fin d)} {k c : ℝ}, 0 < k →
      ‖u‖ ^ 2 = k → ‖c • u‖ ^ 2 = k → c = 1 ∨ c = -1 := fun hk h1 h2 ↦ by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1] at h2
    exact sq_eq_one_iff.mp (mul_left_cancel₀ hk.ne' (by linarith))
  refine ⟨hnorm_ne, fun α hα c hc ↦ ?_, fun α hα β hβ ↦ ?_⟩
  · have hc0 : c ≠ 0 := fun h0 ↦ hnorm_ne (c • α) hc (by simp [h0])
    rcases Finset.mem_union.mp hα with hl | hs <;> rcases Finset.mem_union.mp hc with hcl | hcs
    · exact hsq1 two_pos (norm_sq_typeBLong hl) (norm_sq_typeBLong hcl)
    · rcases mem_rootSystemTypeBLong_iff.mp hl with ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩
      rcases mem_rootSystemTypeBShort_iff.mp hcs with ⟨i, s, _, heq⟩
      exact absurd (by rw [← heq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        : c⁻¹ • (s • eVec i) = _) (hne_sl hab hs₁ hs₂)
    · rcases mem_rootSystemTypeBShort_iff.mp hs with ⟨i, s, _, rfl⟩
      rcases mem_rootSystemTypeBLong_iff.mp hcl with ⟨a, b, s₁, s₂, hab, hs₁, hs₂, heq⟩
      exact absurd heq (hne_sl hab hs₁ hs₂)
    · exact hsq1 one_pos (norm_sq_typeBShort hs) (norm_sq_typeBShort hcs)
  · rcases typeB_refl_signed_perm hα with ⟨π, ε, hε, hπ⟩
    rcases Finset.mem_union.mp hβ with hl | hs
    · rcases mem_rootSystemTypeBLong_iff.mp hl with ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩
      refine Finset.mem_union_left _ (mem_rootSystemTypeBLong_iff.mpr ⟨π a, π b, s₁ * ε a, s₂ * ε b,
        π.injective.ne hab, ?_, ?_, by
          change euclideanReflection α (s₁ • eVec a + s₂ • eVec b) = _
          rw [euclideanReflection_add, euclideanReflection_smul, euclideanReflection_smul, hπ, hπ]
          simp [smul_smul]⟩)
      · rcases hs₁ with rfl | rfl <;> rcases hε a with h | h <;> simp [h]
      · rcases hs₂ with rfl | rfl <;> rcases hε b with h | h <;> simp [h]
    · rcases mem_rootSystemTypeBShort_iff.mp hs with ⟨a, s, hsa, rfl⟩
      refine Finset.mem_union_right _ (mem_rootSystemTypeBShort_iff.mpr ⟨π a, s * ε a, ?_, by
        change euclideanReflection α (s • eVec a) = _
        rw [euclideanReflection_smul, hπ, smul_smul]⟩)
      rcases hsa with rfl | rfl <;> rcases hε a with h | h <;> simp [h]
/-- Unfolding of `rootSystemTypeBPos d` as long plus short positive roots. -/
lemma rootSystemTypeBPos_eq_union (d : ℕ) :
    rootSystemTypeBPos d = rootSystemTypeBLongPos d ∪ rootSystemTypeBShortPos d := by rfl
/-- Unfolding of `rootSystemTypeB d` as long plus short roots. -/
lemma rootSystemTypeB_eq_union (d : ℕ) :
    rootSystemTypeB d = rootSystemTypeBLong d ∪ rootSystemTypeBShort d := by rfl
/-- Membership in `rootSystemTypeBPos d`. -/
lemma mem_rootSystemTypeBPos_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ rootSystemTypeBPos d ↔
      (∃ i j : Fin d, i < j ∧
        α = EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1) ∨
      (∃ i j : Fin d, i < j ∧
        α = EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1) ∨
      ∃ i : Fin d, α = EuclideanSpace.single i (1 : ℝ) := by
  simp only [rootSystemTypeBPos, rootSystemTypeBLongPos, rootSystemTypeBShortPos,
    Finset.mem_union, mem_rootSystemTypeAPos_iff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, eq_comm]; exact or_assoc
/-- `rootSystemTypeBPos d` is a positive system for `rootSystemTypeB d`. -/
theorem isPositiveSystem_typeB (d : ℕ) :
    IsPositiveSystem (rootSystemTypeB d) (rootSystemTypeBPos d) := by
  let β : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ (d : ℝ) - ((i : ℕ) : ℝ)
  have hβ_pos : ∀ i : Fin d, 0 < β i := fun i ↦ sub_pos.mpr (by exact_mod_cast i.isLt)
  have hβ_lt : ∀ {i j : Fin d}, i < j → β j < β i := fun hij ↦ by
    simp only [β]; linarith [(Nat.cast_lt (α := ℝ)).mpr hij]
  have hβ_in : ∀ i : Fin d, ⟪β, eVec i⟫_ℝ = β i := fun i ↦ by rw [real_inner_comm, inner_eVec]
  refine ⟨β, fun α hα ↦ ?_, Finset.Subset.antisymm (fun α hα ↦ Finset.mem_filter.mpr ?_)
    fun α hα ↦ ?_⟩
  · rcases Finset.mem_union.mp hα with hl | hs
    · rcases mem_rootSystemTypeBLong_iff.mp hl with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
      change ⟪β, s₁ • eVec i + s₂ • eVec j⟫_ℝ ≠ 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hβ_in, hβ_in]
      rcases lt_or_gt_of_ne hij with h | h <;> [have hlt := hβ_lt h; have hlt := hβ_lt h] <;>
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> linarith [hβ_pos i, hβ_pos j]
    · rcases mem_rootSystemTypeBShort_iff.mp hs with ⟨i, _, rfl | rfl, rfl⟩ <;>
        (change ⟪β, _ • eVec i⟫_ℝ ≠ 0; rw [real_inner_smul_right, hβ_in]; linarith [hβ_pos i])
  · rcases mem_rootSystemTypeBPos_iff.mp hα with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨Finset.mem_union_left _ (mem_rootSystemTypeBLong_iff.mpr ⟨i, j, 1, -1, hij.ne,
        Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩),
        by rw [inner_sub_right, hβ_in, hβ_in]; linarith [hβ_lt hij]⟩
    · exact ⟨Finset.mem_union_left _ (mem_rootSystemTypeBLong_iff.mpr ⟨i, j, 1, 1, hij.ne,
        Or.inl rfl, Or.inl rfl, by simp⟩),
        by rw [inner_add_right, hβ_in, hβ_in]; linarith [hβ_pos i, hβ_pos j]⟩
    · exact ⟨Finset.mem_union_right _ (mem_rootSystemTypeBShort_iff.mpr
        ⟨i, 1, Or.inl rfl, by simp⟩), by rw [hβ_in]; exact hβ_pos i⟩
  · rcases Finset.mem_filter.mp hα with ⟨hαB, hlt⟩; rcases Finset.mem_union.mp hαB with hl | hs
    · rcases mem_rootSystemTypeBLong_iff.mp hl with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
      change 0 < ⟪β, s₁ • eVec i + s₂ • eVec j⟫_ℝ at hlt
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hβ_in, hβ_in] at hlt
      rw [mem_rootSystemTypeBPos_iff]; rcases lt_or_gt_of_ne hij with h | h <;>
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        try linarith [hβ_lt h, hβ_pos i, hβ_pos j]
      exacts [Or.inr (Or.inl ⟨i, j, h, by simp⟩), Or.inl ⟨i, j, h, by simp [sub_eq_add_neg]⟩,
        Or.inr (Or.inl ⟨j, i, h, by simp [add_comm]⟩),
        Or.inl ⟨j, i, h, by simp [sub_eq_add_neg, add_comm]⟩]
    · rcases mem_rootSystemTypeBShort_iff.mp hs with ⟨i, _, rfl | rfl, rfl⟩
      · exact mem_rootSystemTypeBPos_iff.mpr (Or.inr (Or.inr ⟨i, by simp⟩))
      · change 0 < ⟪β, (-1 : ℝ) • eVec i⟫_ℝ at hlt
        rw [real_inner_smul_right, hβ_in] at hlt; linarith [hβ_pos i]
/-- Characterization of the open Weyl chamber of type $B_d$. -/
lemma mem_openWeylChamber_typeB_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ openWeylChamber (rootSystemTypeBPos d) ↔
      (∀ i j : Fin d, i < j → x j < x i) ∧ ∀ i : Fin d, 0 < x i := by
  simp only [mem_openWeylChamber_iff, mem_rootSystemTypeBPos_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun ⟨hord, hpos⟩ α hα ↦ ?_⟩
  · have h0 := h _ (Or.inl ⟨i, j, hij, rfl⟩)
    rw [inner_sub_left, inner_eVec, inner_eVec] at h0; linarith
  · simpa [inner_eVec] using h _ (Or.inr (Or.inr ⟨i, rfl⟩))
  · rcases hα with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · rw [inner_sub_left, inner_eVec, inner_eVec]; linarith [hord i j hij]
    · rw [inner_add_left, inner_eVec, inner_eVec]; linarith [hpos i, hpos j]
    · simpa [inner_eVec] using hpos i
/-- Positive root system $\{e_0\}$ of type $A_1$ in $\mathbb{R}^1$. -/
noncomputable def rootSystemA1Pos : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {EuclideanSpace.single 0 (1 : ℝ)}
/-- Root system $\{e_0, -e_0\}$ of type $A_1$ in $\mathbb{R}^1$. -/
noncomputable def rootSystemA1 : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {EuclideanSpace.single 0 (1 : ℝ), -EuclideanSpace.single 0 (1 : ℝ)}
private lemma rootSystemA1_eq_typeB : rootSystemA1 = rootSystemTypeB 1 := by
  ext α; simp only [rootSystemA1, rootSystemTypeB, Finset.mem_union, mem_rootSystemTypeBLong_iff,
    mem_rootSystemTypeBShort_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl) <;> [exact Or.inr ⟨0, 1, Or.inl rfl, by simp⟩;
      exact Or.inr ⟨0, -1, Or.inr rfl, by simp⟩]
  · rintro (⟨i, j, _, _, hij, _⟩ | ⟨i, _, rfl | rfl, rfl⟩)
    · exact absurd (Subsingleton.elim i j) hij
    · exact Or.inl (by simp [Fin.eq_zero i])
    · exact Or.inr (by simp [Fin.eq_zero i])
private lemma rootSystemA1Pos_eq_typeBPos : rootSystemA1Pos = rootSystemTypeBPos 1 := by
  ext α; simp only [rootSystemA1Pos, rootSystemTypeBPos, rootSystemTypeBLongPos,
    rootSystemTypeBShortPos, mem_rootSystemTypeAPos_iff, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ Or.inr ⟨0, h.symm⟩, by
    rintro ((⟨i, j, hij, _⟩ | ⟨⟨i, j⟩, hij, _⟩) | ⟨i, rfl⟩) <;>
      first | exact absurd (Subsingleton.elim i j) hij.ne | simp [Fin.eq_zero i]⟩
/-- `rootSystemA1` is a finite reduced Euclidean root system in `ℝ¹`. -/
theorem isEuclideanRootSystem_A1 : IsEuclideanRootSystem rootSystemA1 :=
  rootSystemA1_eq_typeB ▸ isEuclideanRootSystem_typeB 1
/-- `rootSystemA1Pos` is a positive system for `rootSystemA1`. -/
theorem isPositiveSystem_A1 : IsPositiveSystem rootSystemA1 rootSystemA1Pos :=
  rootSystemA1_eq_typeB ▸ rootSystemA1Pos_eq_typeBPos ▸ isPositiveSystem_typeB 1
/-- Characterization of the open Weyl chamber of type $A_1$. -/
lemma mem_openWeylChamber_A1_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ openWeylChamber rootSystemA1Pos ↔ 0 < x 0 := by
  simp [openWeylChamber, rootSystemA1Pos, inner_eVec]

/-- The Weyl group of `rootSystemTypeB d` preserves the short roots `±e_i`. -/
lemma weylGroup_typeB_mem_short_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _}
    (hw : w ∈ weylGroup (rootSystemTypeB d)) {α : EuclideanSpace ℝ (Fin d)} :
    w α ∈ rootSystemTypeBShort d ↔ α ∈ rootSystemTypeBShort d := by
  have h1 : ∀ β, β ∈ rootSystemTypeBShort d ↔ β ∈ rootSystemTypeB d ∧ ‖β‖ ^ 2 = 1 := fun β ↦
    ⟨fun h ↦ ⟨Finset.mem_union_right _ h, norm_sq_typeBShort h⟩, fun ⟨hb, hn⟩ ↦
      (Finset.mem_union.mp hb).resolve_left fun hl ↦ by linarith [norm_sq_typeBLong hl]⟩
  rw [h1, h1, (isEuclideanRootSystem_typeB d).weylGroup_mem_iff hw, w.norm_map]
/-- The Weyl group of `rootSystemTypeB d` preserves the long roots `±e_i ± e_j`. -/
lemma weylGroup_typeB_mem_long_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _}
    (hw : w ∈ weylGroup (rootSystemTypeB d)) {α : EuclideanSpace ℝ (Fin d)} :
    w α ∈ rootSystemTypeBLong d ↔ α ∈ rootSystemTypeBLong d := by
  have h1 : ∀ β, β ∈ rootSystemTypeBLong d ↔ β ∈ rootSystemTypeB d ∧ ‖β‖ ^ 2 = 2 := fun β ↦
    ⟨fun h ↦ ⟨Finset.mem_union_left _ h, norm_sq_typeBLong h⟩, fun ⟨hb, hn⟩ ↦
      (Finset.mem_union.mp hb).resolve_right fun hs ↦ by linarith [norm_sq_typeBShort hs]⟩
  rw [h1, h1, (isEuclideanRootSystem_typeB d).weylGroup_mem_iff hw, w.norm_map]
private lemma mem_weylGroup_typeB_eVec {d : ℕ} (i : Fin d) :
    euclideanReflectionₗᵢ (eVec i) ∈ weylGroup (rootSystemTypeB d) :=
  euclideanReflectionₗᵢ_mem_weylGroup
    (Finset.mem_union_right _ (mem_rootSystemTypeBShort_iff.mpr ⟨i, 1, Or.inl rfl, by simp⟩))
private lemma mem_weylGroup_typeB_sub {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    euclideanReflectionₗᵢ (eVec i - eVec j) ∈ weylGroup (rootSystemTypeB d) :=
  euclideanReflectionₗᵢ_mem_weylGroup (Finset.mem_union_left _ (mem_rootSystemTypeBLong_iff.mpr
    ⟨i, j, 1, -1, hij, Or.inl rfl, Or.inr rfl, by simp [eVec, sub_eq_add_neg]⟩))
/-- The Weyl group of `rootSystemTypeB d` acts transitively on the short roots `±e_i`. -/
theorem weylGroup_typeB_transitive_short {d : ℕ} {α β : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBShort d) (hβ : β ∈ rootSystemTypeBShort d) :
    ∃ w ∈ weylGroup (rootSystemTypeB d), w α = β := by
  have hto : ∀ γ ∈ rootSystemTypeBShort d, ∃ (i : Fin d) (w : _),
      w ∈ weylGroup (rootSystemTypeB d) ∧ w γ = eVec i := fun γ hγ ↦ by
    rcases mem_rootSystemTypeBShort_iff.mp hγ with ⟨i, _, rfl | rfl, rfl⟩
    · exact ⟨i, 1, Subgroup.one_mem _, by simp [eVec]⟩
    · refine ⟨i, euclideanReflectionₗᵢ (eVec i), mem_weylGroup_typeB_eVec i, ?_⟩
      change euclideanReflectionₗᵢ (eVec i) ((-1 : ℝ) • eVec i) = eVec i
      rw [neg_one_smul, map_neg, euclideanReflectionₗᵢ_apply, refl_eVec]; simp
  rcases hto α hα with ⟨i, w₁, hw₁, h1⟩; rcases hto β hβ with ⟨j, w₂, hw₂, h2⟩
  have hswap : ∃ u ∈ weylGroup (rootSystemTypeB d), u (eVec i) = eVec j :=
    if hij : i = j then ⟨1, Subgroup.one_mem _, by subst hij; rfl⟩ else
      ⟨euclideanReflectionₗᵢ (eVec i - eVec j), mem_weylGroup_typeB_sub hij,
        by simpa [Equiv.swap_apply_left] using refl_sub_eVec hij i⟩
  rcases hswap with ⟨u, hu, hsw⟩
  exact ⟨w₂⁻¹ * (u * w₁), Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₂) (Subgroup.mul_mem _ hu hw₁),
    by simp [LinearIsometryEquiv.mul_def, h1, hsw, ← h2]⟩
/-- The Weyl group of `rootSystemTypeB d` acts transitively on the long roots `±e_i ± e_j`. -/
theorem weylGroup_typeB_transitive_long {d : ℕ} {α β : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBLong d) (hβ : β ∈ rootSystemTypeBLong d) :
    ∃ w ∈ weylGroup (rootSystemTypeB d), w α = β := by
  have hpos : ∀ γ ∈ rootSystemTypeBLong d, ∃ (a b : Fin d) (w : _), a ≠ b ∧
      w ∈ weylGroup (rootSystemTypeB d) ∧ w γ = eVec a + eVec b := fun γ hγ ↦ by
    rcases mem_rootSystemTypeBLong_iff.mp hγ with ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩
    have hstep : ∀ {c e : Fin d} {t : ℝ}, c ≠ e → (t = 1 ∨ t = -1) →
        ∃ w ∈ weylGroup (rootSystemTypeB d), ∀ r : ℝ,
          w (t • eVec c + r • eVec e) = eVec c + r • eVec e := by
      rintro c e _ hce (rfl | rfl); · exact ⟨1, Subgroup.one_mem _, fun _ ↦ by simp⟩
      · refine ⟨euclideanReflectionₗᵢ (eVec c), mem_weylGroup_typeB_eVec c, fun r ↦ ?_⟩
        rw [map_add, map_smul, map_smul, euclideanReflectionₗᵢ_apply, euclideanReflectionₗᵢ_apply,
          refl_eVec, refl_eVec]; simp [hce.symm]
    rcases hstep hab hs₁ with ⟨w₁, hw₁, hw1eq⟩; rcases hstep hab.symm hs₂ with ⟨w₂, hw₂, hw2eq⟩
    refine ⟨a, b, w₂ * w₁, hab, Subgroup.mul_mem _ hw₂ hw₁, ?_⟩
    change (w₂ * w₁) (s₁ • eVec a + s₂ • eVec b) = eVec a + eVec b
    rw [LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply, hw1eq, add_comm,
      ← one_smul ℝ (eVec a), hw2eq, one_smul, add_comm]
  have hsw : ∀ (q p r : Fin d), q ≠ p → q ≠ r →
      ∃ u ∈ weylGroup (rootSystemTypeB d), u (eVec q + eVec p) = eVec q + eVec r := by
    intro q p r hqp hqr; by_cases hpr : p = r; · subst hpr; exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨euclideanReflectionₗᵢ (eVec p - eVec r), mem_weylGroup_typeB_sub hpr, by
        simp [euclideanReflection_add, refl_sub_eVec hpr, Equiv.swap_apply_of_ne_of_ne hqp hqr,
          Equiv.swap_apply_left]⟩
  rcases hpos α hα with ⟨a, b, w₁, hab, hw₁, h1⟩; rcases hpos β hβ with ⟨c, e, w₂, hce, hw₂, h2⟩
  have hmid : ∃ u ∈ weylGroup (rootSystemTypeB d), u (eVec a + eVec b) = eVec c + eVec e := by
    by_cases hbc : b = c
    · subst hbc; rcases hsw b a e hab.symm hce with ⟨u, hu, hueq⟩
      exact ⟨u, hu, by rw [add_comm (eVec a), hueq]⟩
    · rcases hsw b a c hab.symm hbc with ⟨u₁, hu₁, hu1eq⟩
      rcases hsw c b e (Ne.symm hbc) hce with ⟨u₂, hu₂, hu2eq⟩
      exact ⟨u₂ * u₁, Subgroup.mul_mem _ hu₂ hu₁, by
        rw [LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply, add_comm (eVec a),
          hu1eq, add_comm (eVec b), hu2eq]⟩
  rcases hmid with ⟨u, hu, hueq⟩
  exact ⟨w₂⁻¹ * (u * w₁), Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₂)
    (Subgroup.mul_mem _ hu hw₁), by simp [LinearIsometryEquiv.mul_def, h1, hueq, ← h2]⟩
/-- Two-parameter multiplicity function on type $B_d$, taking value `k₁` on long roots
($\|\alpha\|^2 = 2$) and `k₂` on short roots ($\|\alpha\|^2 = 1$). -/
noncomputable def typeBMultiplicity (d : ℕ) (k₁ k₂ : ℝ) (α : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖α‖ ^ 2 = 2 then k₁ else k₂
/-- Definitional unfolding of `typeBMultiplicity`. -/
lemma typeBMultiplicity_def (d : ℕ) (k₁ k₂ : ℝ) (α : EuclideanSpace ℝ (Fin d)) :
    typeBMultiplicity d k₁ k₂ α = if ‖α‖ ^ 2 = 2 then k₁ else k₂ := by rfl
/-- Value of `typeBMultiplicity` on long roots of $B_d$. -/
lemma typeBMultiplicity_of_mem_long {d : ℕ} (k₁ k₂ : ℝ) {α : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBLong d) : typeBMultiplicity d k₁ k₂ α = k₁ := by
  simp [typeBMultiplicity, norm_sq_typeBLong hα]
/-- Value of `typeBMultiplicity` on short roots of $B_d$. -/
lemma typeBMultiplicity_of_mem_short {d : ℕ} (k₁ k₂ : ℝ) {α : EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ rootSystemTypeBShort d) : typeBMultiplicity d k₁ k₂ α = k₂ := by
  simp [typeBMultiplicity, norm_sq_typeBShort hα]
/-- Every two-parameter function `typeBMultiplicity d k₁ k₂` is Weyl-invariant on `B_d`. -/
theorem isMultiplicityFun_typeB_twoParam (d : ℕ) (k₁ k₂ : ℝ) :
    IsMultiplicityFun (rootSystemTypeB d) (typeBMultiplicity d k₁ k₂) :=
  fun _ _ _ _ ↦ by simp [typeBMultiplicity]
/-- Concrete witness on $B_2$ showing that `typeBMultiplicity 2 1 2` is a Weyl-invariant
multiplicity function taking two distinct values on long and short positive roots. -/
theorem typeB2_twoParam_witness : IsEuclideanRootSystem (rootSystemTypeB 2) ∧
    IsPositiveSystem (rootSystemTypeB 2) (rootSystemTypeBPos 2) ∧
    IsMultiplicityFun (rootSystemTypeB 2) (typeBMultiplicity 2 1 2) ∧
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single 1 1) ∈
      rootSystemTypeBPos 2 ∧ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ rootSystemTypeBPos 2 ∧
    typeBMultiplicity 2 1 2
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single 1 1) = 1 ∧
    typeBMultiplicity 2 1 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 :=
  ⟨isEuclideanRootSystem_typeB 2, isPositiveSystem_typeB 2, isMultiplicityFun_typeB_twoParam 2 1 2,
    mem_rootSystemTypeBPos_iff.mpr (Or.inl ⟨0, 1, by decide, rfl⟩),
    mem_rootSystemTypeBPos_iff.mpr (Or.inr (Or.inr ⟨0, rfl⟩)),
    typeBMultiplicity_of_mem_long 1 2 (mem_rootSystemTypeBLong_iff.mpr
      ⟨0, 1, 1, -1, by decide, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩),
    typeBMultiplicity_of_mem_short 1 2
      (mem_rootSystemTypeBShort_iff.mpr ⟨0, 1, Or.inl rfl, by simp⟩)⟩
end ClassicalRootSystems
end EuclideanRootSystem
