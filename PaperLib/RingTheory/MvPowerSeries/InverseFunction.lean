module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Substitution

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Multivariate Formal Inverse and Implicit Function Theorems

Following Bourbaki (*Algebra II*, Chapter IV, §4, nos. 7–8), we develop the differential and
compositional calculus of formal power series families over an arbitrary commutative ring `R`,
culminating in the multivariate formal inverse function theorem, the characterization of
substitution `R`-algebra automorphisms of `MvPowerSeries σ R`, and the multivariate formal implicit
function theorem.

## Main declarations

- `MvPowerSeries.originJacobian`, `MvPowerSeries.substComp`, `MvPowerSeries.IsFormalCoordAuto`:
  origin Jacobian matrix `J(f)_{i, j} = coeff₀(∂_j f_i) = coeff_{e_j}(f_i)`, compositional
  substitution of power series families, and formal coordinate automorphisms.
- `MvPowerSeries.originJacobian_X`, `MvPowerSeries.linearFamily`,
  `MvPowerSeries.homogeneousComponent_one_eq_linearFamily`,
  `MvPowerSeries.originJacobian_substComp`: linear series families `L_A`, degree-`1` homogeneous
  part `L_{J(f)}`, and the matrix chain rule `J(f ∘_subst g) = J(f) * J(g)`.
- `MvPowerSeries.formalCoordInv`, `MvPowerSeries.formalCoordAlgEquiv`,
  `MvPowerSeries.isFormalCoordAuto_iff_isUnit_det`, `MvPowerSeries.isFormalCoordAuto_tfae`:
  successive-approximation compositional inverse, substitution `R`-algebra automorphism, and
  four-way `List.TFAE` formal inverse function theorem.
- `MvPowerSeries.shearQuadAuto`, `MvPowerSeries.not_exists_coe_eq_formalCoordInv_shearQuadAuto`,
  `MvPowerSeries.not_isFormalCoordAuto_two_mul_X_int`: non-polynomial inverse of `X_{i₀} + X_{i₀}^2`
  over nontrivial `R` and failure of `IsFormalCoordAuto` for `2 X` over `ℤ`.
- `MvPowerSeries.verticalOriginJacobian`, `MvPowerSeries.horizontalOriginJacobian`,
  `MvPowerSeries.implicitSolution`, `MvPowerSeries.existsUnique_implicitSolution`,
  `MvPowerSeries.originJacobian_implicitSolution`: multivariate formal implicit function theorem and
  origin Jacobian formula `J(g) = -J_Y(F)⁻¹ * J_X(F)`.

## References

* Mario DeFranco, *On the Jacobian Conjecture and ideal membership for degree $d$-linear maps*,
  arXiv:2111.03771 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

/-! ### Origin Jacobian matrix, formal composition, and formal coordinate automorphisms -/

section Defs

variable {σ τ υ R : Type*} [CommRing R]

/-- The **origin Jacobian matrix** `J(f) ∈ M_{σ × τ}(R)` of `f : σ → MvPowerSeries τ R`, with
`(i, j)`-entry `constantCoeff (pderiv j (f i))`. -/
noncomputable def originJacobian (f : σ → MvPowerSeries τ R) : Matrix σ τ R :=
  Matrix.of fun i j ↦ constantCoeff (pderiv j (f i))

/-- Definitional formula for `MvPowerSeries.originJacobian`. -/
theorem originJacobian_def (f : σ → MvPowerSeries τ R) :
    originJacobian f = Matrix.of fun i j ↦ constantCoeff (pderiv j (f i)) := by rfl

/-- The `(i, j)`-entry of `originJacobian f` is `constantCoeff (pderiv j (f i))`. -/
@[simp, grind =] theorem originJacobian_apply (f : σ → MvPowerSeries τ R) (i : σ) (j : τ) :
    originJacobian f i j = constantCoeff (pderiv j (f i)) := by rfl

/-- The `(i, j)`-entry of `originJacobian f` is `coeff (single j 1) (f i)`. -/
theorem originJacobian_eq_coeff_single (f : σ → MvPowerSeries τ R) (i : σ) (j : τ) :
    originJacobian f i j = coeff (Finsupp.single j 1) (f i) := by
  simp [originJacobian_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

/-- The origin Jacobian matrix of the zero family is `0`. -/
@[simp, grind =] theorem originJacobian_zero : originJacobian (0 : σ → MvPowerSeries τ R) = 0 := by
  ext; simp

/-- The **formal composite** `f ∘_subst g : σ → MvPowerSeries υ R` of `f` and `g`, defined
componentwise by `(substComp f g) i = subst g (f i)`. -/
noncomputable def substComp (f : σ → MvPowerSeries τ R) (g : τ → MvPowerSeries υ R) :
    σ → MvPowerSeries υ R := fun i ↦ subst g (f i)

/-- Definitional formula for `MvPowerSeries.substComp`. -/
theorem substComp_def (f : σ → MvPowerSeries τ R) (g : τ → MvPowerSeries υ R) :
    substComp f g = fun i ↦ subst g (f i) := by rfl

/-- Componentwise evaluation of `substComp f g` at an index `i`. -/
@[simp, grind =] theorem substComp_apply (f : σ → MvPowerSeries τ R) (g : τ → MvPowerSeries υ R)
    (i : σ) : substComp f g i = subst g (f i) := by rfl

/-- Substituting a constant-free family over finite `τ` preserves constant coefficients. -/
theorem constantCoeff_substComp [Finite τ] (f : σ → MvPowerSeries τ R)
    {g : τ → MvPowerSeries υ R} (hg : ∀ k, constantCoeff (g k) = 0) (i : σ) :
    constantCoeff (substComp f g i) = constantCoeff (f i) := by
  simpa using constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero hg) hg (f i)

/-- Associativity of `substComp` for constant-free families over finite intermediate index types. -/
theorem substComp_assoc {ω : Type*} [Finite τ] [Finite υ]
    (f : σ → MvPowerSeries τ R) {g : τ → MvPowerSeries υ R} {h : υ → MvPowerSeries ω R}
    (hg : ∀ k, constantCoeff (g k) = 0) (hh : ∀ l, constantCoeff (h l) = 0) :
    substComp (substComp f g) h = substComp f (substComp g h) :=
  funext fun i ↦ subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg)
    (hasSubst_of_constantCoeff_zero hh) (f i)

/-- Right identity law `f ∘_subst X = f` for formal composition. -/
@[simp, grind =] theorem substComp_X_right (f : σ → MvPowerSeries τ R) : substComp f X = f :=
  funext fun i ↦ by simp [substComp_apply, subst_self]

/-- Left identity law `X ∘_subst g = g` for a constant-free family `g` indexed by finite `σ`. -/
theorem X_substComp [Finite σ] {g : σ → MvPowerSeries τ R}
    (hg : ∀ i, constantCoeff (g i) = 0) : substComp X g = g := by
  funext i; rw [substComp_apply]; exact subst_X (hasSubst_of_constantCoeff_zero hg) i

/-- A family `f : σ → MvPowerSeries σ R` is a **formal coordinate automorphism** if `f` is
constant-free and admits a constant-free two-sided compositional inverse `g`. -/
def IsFormalCoordAuto (f : σ → MvPowerSeries σ R) : Prop :=
  (∀ i, constantCoeff (f i) = 0) ∧ ∃ g : σ → MvPowerSeries σ R,
    (∀ i, constantCoeff (g i) = 0) ∧ substComp f g = X ∧ substComp g f = X

/-- Definitional expansion of `MvPowerSeries.IsFormalCoordAuto`. -/
theorem isFormalCoordAuto_def (f : σ → MvPowerSeries σ R) :
    IsFormalCoordAuto f = ((∀ i, constantCoeff (f i) = 0) ∧ ∃ g : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (g i) = 0) ∧ substComp f g = X ∧ substComp g f = X) := by rfl

/-- Characterization of `MvPowerSeries.IsFormalCoordAuto` as existence of a constant-free
two-sided formal compositional inverse. -/
@[grind =] theorem isFormalCoordAuto_iff {f : σ → MvPowerSeries σ R} :
    IsFormalCoordAuto f ↔ (∀ i, constantCoeff (f i) = 0) ∧ ∃ g : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (g i) = 0) ∧ substComp f g = X ∧ substComp g f = X := Iff.rfl

/-- The identity coordinate family `X` is a formal coordinate automorphism. -/
theorem isFormalCoordAuto_X : IsFormalCoordAuto (X : σ → MvPowerSeries σ R) :=
  ⟨fun _ ↦ constantCoeff_X _, X, fun _ ↦ constantCoeff_X _,
    substComp_X_right X, substComp_X_right X⟩

/-- Formal coordinate automorphisms are closed under `substComp`. -/
theorem IsFormalCoordAuto.substComp [Finite σ] {f g : σ → MvPowerSeries σ R}
    (hf : IsFormalCoordAuto f) (hg : IsFormalCoordAuto g) :
    IsFormalCoordAuto (MvPowerSeries.substComp f g) := by
  rcases hf with ⟨hf₀, f', hf'₀, hff', hf'f⟩
  rcases hg with ⟨hg₀, g', hg'₀, hgg', hg'g⟩
  have hgf' : ∀ i, constantCoeff (MvPowerSeries.substComp g' f' i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp g' hf'₀, hg'₀]
  have hfg : ∀ i, constantCoeff (MvPowerSeries.substComp f g i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp f hg₀, hf₀]
  refine ⟨hfg, MvPowerSeries.substComp g' f', hgf', ?_, ?_⟩
  · rw [substComp_assoc f hg₀ hgf', ← substComp_assoc g hg'₀ hf'₀, hgg', X_substComp hf'₀, hff']
  · rw [substComp_assoc g' hf'₀ hfg, ← substComp_assoc f' hf₀ hg₀, hf'f, X_substComp hg₀, hg'g]

end Defs

/-! ### Linear series families and the matrix chain rule at the origin -/

section ChainRule

variable {σ τ υ R : Type*} [CommRing R]

/-- The origin Jacobian matrix of the identity coordinate family `X` is `1`. -/
@[simp] theorem originJacobian_X [DecidableEq σ] :
    originJacobian (X : σ → MvPowerSeries σ R) = 1 := by
  ext i j
  rw [originJacobian_eq_coeff_single, coeff_X, Matrix.one_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (Finsupp.single_left_inj (one_ne_zero (α := ℕ)) |>.mp h₁.symm) h₂
  · exact absurd (h₂ ▸ rfl) h₁
  · rfl

/-- The **linear power series family** `L_A : σ → MvPowerSeries τ R` associated to `A`, with `i`-th
component `∑ j : τ, C (A i j) * X j`. -/
noncomputable def linearFamily [Fintype τ] (A : Matrix σ τ R) : σ → MvPowerSeries τ R :=
  fun i ↦ ∑ j : τ, C (A i j) * X j

/-- Definitional formula for `MvPowerSeries.linearFamily`. -/
theorem linearFamily_def [Fintype τ] (A : Matrix σ τ R) :
    linearFamily A = fun i ↦ ∑ j : τ, C (A i j) * X j := by rfl

/-- Componentwise formula for `linearFamily A` at an index `i`. -/
@[simp, grind =] theorem linearFamily_apply [Fintype τ] (A : Matrix σ τ R) (i : σ) :
    linearFamily A i = ∑ j : τ, C (A i j) * X j := by rfl

/-- Every component of `linearFamily A` has zero constant coefficient. -/
theorem constantCoeff_linearFamily [Fintype τ] (A : Matrix σ τ R) (i : σ) :
    constantCoeff (linearFamily A i) = 0 := by simp [linearFamily_apply]

/-- Each component of `linearFamily A` is homogeneous of degree `1`. -/
theorem isHomogeneous_one_linearFamily [Fintype τ] (A : Matrix σ τ R) (i : σ) :
    IsHomogeneous (linearFamily A i) 1 := by
  classical
  intro d hd
  rw [linearFamily_apply, map_sum] at hd
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero] at hj
  split_ifs at hj with hdj
  · subst hdj; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  · exact (hj rfl).elim

/-- The origin Jacobian matrix of `linearFamily A` recovers `A`. -/
@[simp] theorem originJacobian_linearFamily [Fintype τ] (A : Matrix σ τ R) :
    originJacobian (linearFamily A) = A := by
  classical
  ext i j
  rw [originJacobian_eq_coeff_single, linearFamily_apply, map_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 :=
      fun h ↦ hk (Finsupp.single_left_inj (one_ne_zero (α := ℕ)) |>.mp h.symm)
    simp [coeff_C_mul, coeff_X, hne]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- The linear power series family associated to the identity matrix `1` is the coordinate
family `X`. -/
@[simp] theorem linearFamily_one [Fintype σ] [DecidableEq σ] :
    linearFamily (1 : Matrix σ σ R) = X := by
  funext i
  rw [linearFamily_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply_ne' hj]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Composing linear series families multiplies matrices: `L_A ∘_subst L_B = L_{A * B}`. -/
theorem substComp_linearFamily_linearFamily [Fintype τ] [Fintype υ]
    (A : Matrix σ τ R) (B : Matrix τ υ R) :
    substComp (linearFamily A) (linearFamily B) = linearFamily (A * B) := by
  have hB : HasSubst (linearFamily B) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_linearFamily B)
  funext i
  rw [substComp_apply, linearFamily_apply, ← substAlgHom_apply hB, map_sum]
  have hterm : ∀ j : τ, substAlgHom hB (C (A i j) * X j) =
      ∑ k : υ, C (A i j * B j k) * X k := fun j ↦ by
    rw [map_mul, substAlgHom_apply, subst_C, substAlgHom_X, linearFamily_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul C]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply, map_sum, Finset.sum_mul]

/-- The degree-`1` homogeneous component of `f i` equals `linearFamily (originJacobian f) i`. -/
theorem homogeneousComponent_one_eq_linearFamily [Fintype τ]
    (f : σ → MvPowerSeries τ R) (i : σ) :
    homogeneousComponent 1 (f i) = linearFamily (originJacobian f) i := by
  classical
  ext d
  rw [coeff_homogeneousComponent, linearFamily_apply, map_sum]
  by_cases hd : d.degree = 1
  · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd
    rw [ite_eq_left hd, Finset.sum_eq_single j]
    · simp [← originJacobian_eq_coeff_single]
    · intro k _ hk
      have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 :=
        fun h ↦ hk (Finsupp.single_left_inj (one_ne_zero (α := ℕ)) |>.mp h.symm)
      simp [coeff_C_mul, coeff_X, hne]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hd]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    have hne : d ≠ Finsupp.single k 1 := fun h ↦ hd (by simp [h])
    simp [coeff_C_mul, coeff_X, hne]

/-- **Matrix chain rule at the origin**: `originJacobian (substComp f g) = originJacobian f *
originJacobian g` for finite `τ` and constant-free `g`. -/
theorem originJacobian_substComp [Fintype τ] (f : σ → MvPowerSeries τ R)
    {g : τ → MvPowerSeries υ R} (hg : ∀ k, constantCoeff (g k) = 0) :
    originJacobian (substComp f g) = originJacobian f * originJacobian g := by
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg
  ext i l
  rw [originJacobian_apply, substComp_apply, pderiv_subst hgs, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, constantCoeff_subst_of_constantCoeff_zero hgs hg]
  rfl

end ChainRule

/-! ### Multivariate formal inverse function theorem and algebra automorphisms -/

section ApproxHelpers

variable {σ R : Type*} [CommRing R]

private noncomputable def approxInv (f : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | n + 1 => fun i ↦ approxInv f n i -
      homogeneousComponent (n + 2) (subst (approxInv f n) (f i) - X i)

private lemma le_order_sub_homogeneousComponent {g : MvPowerSeries σ R} {m : ℕ}
    (hg : ((m : ℕ) : ℕ∞) ≤ g.order) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (g - homogeneousComponent m g).order := by
  refine succ_le_order_of_homogeneousComponent_eq_zero ?_ ?_
  · refine le_order_sub hg (nat_le_order fun d hd ↦ ?_)
    rw [coeff_homogeneousComponent, ite_eq_right (ne_of_lt hd)]
  · ext d
    rw [LinearMap.map_sub, map_sub, coeff_homogeneousComponent, coeff_homogeneousComponent,
      coeff_homogeneousComponent]
    split_ifs <;> simp_all

private lemma coeff_approxInv_eq_of_le (f : σ → MvPowerSeries σ R) (i : σ)
    {d : σ →₀ ℕ} {n m : ℕ} (hd : d.degree ≤ n + 1) (hnm : n ≤ m) :
    coeff d (approxInv f m i) = coeff d (approxInv f n i) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [approxInv, map_sub, coeff_homogeneousComponent, ite_eq_right (by omega), sub_zero, ih]

private noncomputable def normalizedInv (f : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i d ↦ coeff d (approxInv f d.degree i)

private lemma coeff_normalizedInv (f : σ → MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (normalizedInv f i) = coeff d (approxInv f d.degree i) := by rfl

private lemma le_order_normalizedInv_sub_approxInv (f : σ → MvPowerSeries σ R)
    (n : ℕ) (i : σ) : ((n + 2 : ℕ) : ℕ∞) ≤ (normalizedInv f i - approxInv f n i).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [map_sub, coeff_normalizedInv, sub_eq_zero]
  rcases le_or_gt d.degree n with hdn | hnd
  · exact (coeff_approxInv_eq_of_le f i (by omega) hdn).symm
  · exact coeff_approxInv_eq_of_le f i (by omega) hnd.le

end ApproxHelpers

section NormalizedIFT

variable {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]

private lemma two_le_order_sub_X {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hJ : originJacobian f = 1) (i : σ) :
    ((2 : ℕ) : ℕ∞) ≤ (f i - X i).order := by
  cases nonempty_fintype σ
  have h1 : ((1 : ℕ) : ℕ∞) ≤ (f i - X i).order := by
    simpa using one_le_order_iff_constCoeff_eq_zero.mpr (by simp [hf₀ i])
  refine succ_le_order_of_homogeneousComponent_eq_zero h1 ?_
  rw [LinearMap.map_sub, homogeneousComponent_one_eq_linearFamily, hJ, linearFamily_one,
    homogeneousComponent_one_X, sub_self]

private lemma approxInv_spec {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hJ : originJacobian f = 1) (n : ℕ) :
    (∀ i, constantCoeff (approxInv f n i) = 0) ∧
      (∀ i, ((n + 2 : ℕ) : ℕ∞) ≤ (subst (approxInv f n) (f i) - X i).order) := by
  induction n with
  | zero =>
    exact ⟨fun i ↦ by simp [approxInv], fun i ↦ by
      simpa [approxInv, subst_self] using two_le_order_sub_X hf₀ hJ i⟩
  | succ n ih =>
    obtain ⟨hc₀, hord⟩ := ih
    have hc₁ : ∀ i, constantCoeff (approxInv f (n + 1) i) = 0 := fun i ↦ by
      simp [approxInv, hc₀ i, constantCoeff_homogeneousComponent (by omega : n + 2 ≠ 0)]
    refine ⟨hc₁, fun i ↦ ?_⟩
    set g := approxInv f n
    set g' := approxInv f (n + 1)
    set e : σ → MvPowerSeries σ R := fun j ↦ homogeneousComponent (n + 2) (subst g (f j) - X j)
    have hg_subst : HasSubst g := hasSubst_of_constantCoeff_zero hc₀
    have hg'_subst : HasSubst g' := hasSubst_of_constantCoeff_zero hc₁
    have hdiff : ∀ j, ((n + 2 : ℕ) : ℕ∞) ≤ (g' j - g j).order := fun j ↦ by
      rw [show g' j - g j = -e j by simp [g', g, approxInv, e], order_neg]
      exact nat_le_order fun d hd ↦ by rw [coeff_homogeneousComponent, ite_eq_right (ne_of_lt hd)]
    let r : MvPowerSeries σ R := f i - X i
    have hf_eq : f i = X i + r := by simp [r]
    have hstep : subst g' (f i) - X i =
        (subst g (f i) - X i - e i) + (subst g' r - subst g r) := by
      have h1 : subst g' (f i) = g' i + subst g' r := by
        rw [hf_eq, subst_add hg'_subst, subst_X hg'_subst]
      have h2 : subst g (f i) = g i + subst g r := by
        rw [hf_eq, subst_add hg_subst, subst_X hg_subst]
      have hg'i : g' i = g i - e i := rfl
      rw [h1, h2, hg'i]; ring
    rw [hstep]
    refine le_order_add (le_order_sub_homogeneousComponent (hord i)) ?_
    have hlip := le_order_subst_sub_subst (n := n + 2) (k := 2) (two_le_order_sub_X hf₀ hJ i)
      hg'_subst hg_subst hc₁ hc₀ hdiff
    rwa [show n + 2 + 2 - 1 = n + 1 + 2 by omega] at hlip

private lemma constantCoeff_normalizedInv {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hJ : originJacobian f = 1) (i : σ) :
    constantCoeff (normalizedInv f i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_normalizedInv, map_zero,
    coeff_zero_eq_constantCoeff_apply]
  exact (approxInv_spec hf₀ hJ 0).1 i

private lemma substComp_normalizedInv {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hJ : originJacobian f = 1) :
    substComp f (normalizedInv f) = X := by
  funext i; ext d
  set n := d.degree
  have hgn₀ : ∀ j, constantCoeff (approxInv f n j) = 0 := (approxInv_spec hf₀ hJ n).1
  have hg₀ : ∀ j, constantCoeff (normalizedInv f j) = 0 := constantCoeff_normalizedInv hf₀ hJ
  have hfi : ((1 : ℕ) : ℕ∞) ≤ (f i).order := by
    simpa using one_le_order_iff_constCoeff_eq_zero.mpr (hf₀ i)
  have hlip' : ((n + 2 : ℕ) : ℕ∞) ≤
      (subst (normalizedInv f) (f i) - subst (approxInv f n) (f i)).order := by
    simpa using le_order_subst_sub_subst (n := n + 2) (k := 1) hfi
      (hasSubst_of_constantCoeff_zero hg₀) (hasSubst_of_constantCoeff_zero hgn₀)
      hg₀ hgn₀ (le_order_normalizedInv_sub_approxInv f n)
  have htot : ((n + 2 : ℕ) : ℕ∞) ≤ (subst (normalizedInv f) (f i) - X i).order := by
    rw [show subst (normalizedInv f) (f i) - X i =
        (subst (normalizedInv f) (f i) - subst (approxInv f n) (f i)) +
          (subst (approxInv f n) (f i) - X i) by ring]
    exact le_order_add hlip' ((approxInv_spec hf₀ hJ n).2 i)
  have hzero : coeff d (subst (normalizedInv f) (f i) - X i) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < n + 2)) htot)
  rwa [substComp_apply, ← sub_eq_zero, ← map_sub]

end NormalizedIFT

section FiniteIFT

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

private lemma preconditionedInv_spec {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (∀ j, constantCoeff (normalizedInv (substComp f (linearFamily (originJacobian f)⁻¹)) j) = 0) ∧
      originJacobian (substComp f (linearFamily (originJacobian f)⁻¹)) = 1 ∧
      substComp (substComp f (linearFamily (originJacobian f)⁻¹))
        (normalizedInv (substComp f (linearFamily (originJacobian f)⁻¹))) = X := by
  set B := (originJacobian f)⁻¹
  set fHat := substComp f (linearFamily B)
  have hfHat₀ : ∀ j, constantCoeff (fHat j) = 0 := fun j ↦ by
    rw [constantCoeff_substComp f (constantCoeff_linearFamily B), hf₀]
  have hfHatJ : originJacobian fHat = 1 := by
    rw [originJacobian_substComp f (constantCoeff_linearFamily B), originJacobian_linearFamily]
    exact Matrix.mul_nonsing_inv (originJacobian f) hdet
  exact ⟨constantCoeff_normalizedInv hfHat₀ hfHatJ, hfHatJ,
    substComp_normalizedInv hfHat₀ hfHatJ⟩

/-- Explicit compositional inverse family of `f : σ → MvPowerSeries σ R`, defined by right-linear
preconditioning `f ∘_subst L_{J(f)⁻¹}` followed by degree-by-degree successive approximation. -/
noncomputable def formalCoordInv (f : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  substComp (linearFamily (originJacobian f)⁻¹)
    (normalizedInv (substComp f (linearFamily (originJacobian f)⁻¹)))

/-- Factorization of `formalCoordInv f` through the right-preconditioned normalized family. -/
theorem formalCoordInv_def {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    formalCoordInv f = substComp (linearFamily (originJacobian f)⁻¹)
      (formalCoordInv (substComp f (linearFamily (originJacobian f)⁻¹))) := by
  obtain ⟨hgHat₀, hfHatJ, -⟩ := preconditionedInv_spec hf₀ hdet
  have hnorm_eq : formalCoordInv (substComp f (linearFamily (originJacobian f)⁻¹)) =
      normalizedInv (substComp f (linearFamily (originJacobian f)⁻¹)) := by
    rw [formalCoordInv, hfHatJ, inv_one, linearFamily_one, substComp_X_right, X_substComp hgHat₀]
  rw [hnorm_eq, formalCoordInv]

/-- Under `∀ i, constantCoeff (f i) = 0` and `IsUnit (originJacobian f).det`, every component of
`formalCoordInv f` has zero constant coefficient. -/
theorem constantCoeff_formalCoordInv {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) (i : σ) :
    constantCoeff (formalCoordInv f i) = 0 := by
  obtain ⟨hgHat₀, -, -⟩ := preconditionedInv_spec hf₀ hdet
  rw [formalCoordInv, constantCoeff_substComp _ hgHat₀, constantCoeff_linearFamily]

/-- Right compositional inverse identity `f ∘_subst formalCoordInv f = X`. -/
theorem substComp_formalCoordInv_right {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    substComp f (formalCoordInv f) = X := by
  obtain ⟨hgHat₀, -, hinv⟩ := preconditionedInv_spec hf₀ hdet
  rw [formalCoordInv, ← substComp_assoc f (constantCoeff_linearFamily _) hgHat₀]
  exact hinv

/-- The origin Jacobian matrix of `formalCoordInv f` is `(originJacobian f)⁻¹`. -/
theorem originJacobian_formalCoordInv {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    originJacobian (formalCoordInv f) = (originJacobian f)⁻¹ := by
  have hmul : originJacobian f * originJacobian (formalCoordInv f) = 1 := by
    rw [← originJacobian_substComp f (constantCoeff_formalCoordInv hf₀ hdet),
      substComp_formalCoordInv_right hf₀ hdet, originJacobian_X]
  rw [← Matrix.one_mul (originJacobian (formalCoordInv f)),
    ← Matrix.nonsing_inv_mul (originJacobian f) hdet, Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Left compositional inverse identity `formalCoordInv f ∘_subst f = X`. -/
theorem substComp_formalCoordInv_left {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    substComp (formalCoordInv f) f = X := by
  set g := formalCoordInv f
  have hg₀ : ∀ i, constantCoeff (g i) = 0 := constantCoeff_formalCoordInv hf₀ hdet
  have hfg : substComp f g = X := substComp_formalCoordInv_right hf₀ hdet
  have hJg : originJacobian f * originJacobian g = 1 := by
    rw [← originJacobian_substComp f hg₀, hfg, originJacobian_X]
  have hdet_g : IsUnit (originJacobian g).det := Matrix.isUnit_det_of_left_inverse hJg
  set h := formalCoordInv g
  have hh₀ : ∀ i, constantCoeff (h i) = 0 := constantCoeff_formalCoordInv hg₀ hdet_g
  have hgh : substComp g h = X := substComp_formalCoordInv_right hg₀ hdet_g
  have hf_eq_h : h = f := by
    rw [← X_substComp hh₀, ← hfg, substComp_assoc f hg₀ hh₀, hgh, substComp_X_right]
  rwa [← hf_eq_h]

/-- Any constant-free right compositional inverse of `f` equals `formalCoordInv f`. -/
theorem eq_formalCoordInv_of_substComp_right {f g : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hfg : substComp f g = X) : g = formalCoordInv f := by
  have hJ : originJacobian f * originJacobian g = 1 := by
    rw [← originJacobian_substComp f hg₀, hfg, originJacobian_X]
  have hdet : IsUnit (originJacobian f).det := Matrix.isUnit_det_of_right_inverse hJ
  rw [← X_substComp hg₀, ← substComp_formalCoordInv_left hf₀ hdet,
    substComp_assoc (formalCoordInv f) hf₀ hg₀, hfg, substComp_X_right]

/-- Any constant-free left compositional inverse of `f` equals `formalCoordInv f`. -/
theorem eq_formalCoordInv_of_substComp_left {f g : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hgf : substComp g f = X) :
    g = formalCoordInv f := by
  have hJ : originJacobian g * originJacobian f = 1 := by
    rw [← originJacobian_substComp g hf₀, hgf, originJacobian_X]
  have hdet : IsUnit (originJacobian f).det := Matrix.isUnit_det_of_left_inverse hJ
  have hinv₀ := constantCoeff_formalCoordInv hf₀ hdet
  rw [← substComp_X_right g, ← substComp_formalCoordInv_right hf₀ hdet,
    ← substComp_assoc g hf₀ hinv₀, hgf, X_substComp hinv₀]

/-- Existence and uniqueness of the constant-free two-sided compositional inverse of `f`. -/
theorem existsUnique_formalCoordInv {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    ∃! g : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (g i) = 0) ∧ substComp f g = X ∧ substComp g f = X := by
  refine ⟨formalCoordInv f, ⟨constantCoeff_formalCoordInv hf₀ hdet,
    substComp_formalCoordInv_right hf₀ hdet, substComp_formalCoordInv_left hf₀ hdet⟩, ?_⟩
  rintro g ⟨hg₀, hfg, -⟩
  exact eq_formalCoordInv_of_substComp_right hf₀ hg₀ hfg

/-- The formal coordinate inverse of the identity coordinate family `X` is `X`. -/
@[simp] theorem formalCoordInv_X : formalCoordInv (X : σ → MvPowerSeries σ R) = X :=
  (eq_formalCoordInv_of_substComp_right (fun _ ↦ constantCoeff_X _)
    (fun _ ↦ constantCoeff_X _) (substComp_X_right X)).symm

/-- The substitution `R`-algebra automorphism `h ↦ subst f h` of `MvPowerSeries σ R` associated to
a constant-free family `f` with `IsUnit (originJacobian f).det`. -/
noncomputable def formalCoordAlgEquiv {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_of_constantCoeff_zero hf₀))
    (substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hf₀ hdet)))
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hf₀ hdet))
        (hasSubst_of_constantCoeff_zero hf₀)]
      change subst (substComp (formalCoordInv f) f) h = h
      rw [substComp_formalCoordInv_left hf₀ hdet, subst_self, id_eq])
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hf₀)
        (hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hf₀ hdet))]
      change subst (substComp f (formalCoordInv f)) h = h
      rw [substComp_formalCoordInv_right hf₀ hdet, subst_self, id_eq])

/-- Underlying `R`-algebra homomorphism of `MvPowerSeries.formalCoordAlgEquiv`. -/
theorem formalCoordAlgEquiv_def {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (formalCoordAlgEquiv hf₀ hdet : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) =
      substAlgHom (hasSubst_of_constantCoeff_zero hf₀) := by rw [formalCoordAlgEquiv]; rfl

/-- Evaluation formula for `formalCoordAlgEquiv hf₀ hdet` on a power series `h`. -/
@[simp, grind =] theorem formalCoordAlgEquiv_apply {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det)
    (h : MvPowerSeries σ R) : formalCoordAlgEquiv hf₀ hdet h = subst f h := by
  change (formalCoordAlgEquiv hf₀ hdet : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) h = subst f h
  rw [formalCoordAlgEquiv_def, substAlgHom_apply]

/-- Evaluation formula for `(formalCoordAlgEquiv hf₀ hdet).symm` on a power series `h`. -/
@[simp, grind =] theorem formalCoordAlgEquiv_symm_apply {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det)
    (h : MvPowerSeries σ R) :
    (formalCoordAlgEquiv hf₀ hdet).symm h = subst (formalCoordInv f) h := by
  rw [formalCoordAlgEquiv]
  exact substAlgHom_apply
    (hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hf₀ hdet)) h

/-- Evaluating `formalCoordAlgEquiv hf₀ hdet` on `X i` yields `f i`. -/
theorem formalCoordAlgEquiv_X {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) (i : σ) :
    formalCoordAlgEquiv hf₀ hdet (X i) = f i :=
  (formalCoordAlgEquiv_apply hf₀ hdet (X i)).trans (subst_X (hasSubst_of_constantCoeff_zero hf₀) i)

/-- Evaluating `(formalCoordAlgEquiv hf₀ hdet).symm` on `X i` yields `formalCoordInv f i`. -/
theorem formalCoordAlgEquiv_symm_X {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) (i : σ) :
    (formalCoordAlgEquiv hf₀ hdet).symm (X i) = formalCoordInv f i :=
  (formalCoordAlgEquiv_symm_apply hf₀ hdet (X i)).trans
    (subst_X (hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hf₀ hdet)) i)

/-- **Jacobian characterization of formal coordinate automorphisms**: `IsFormalCoordAuto f` holds
if and only if every `f i` is constant-free and `IsUnit (originJacobian f).det`. -/
theorem isFormalCoordAuto_iff_isUnit_det {f : σ → MvPowerSeries σ R} :
    IsFormalCoordAuto f ↔
      (∀ i, constantCoeff (f i) = 0) ∧ IsUnit (originJacobian f).det := by
  constructor
  · rintro ⟨hf₀, g, hg₀, hfg, -⟩
    have hJ : originJacobian f * originJacobian g = 1 := by
      rw [← originJacobian_substComp f hg₀, hfg, originJacobian_X]
    exact ⟨hf₀, Matrix.isUnit_det_of_right_inverse hJ⟩
  · rintro ⟨hf₀, hdet⟩
    exact ⟨hf₀, formalCoordInv f, constantCoeff_formalCoordInv hf₀ hdet,
      substComp_formalCoordInv_right hf₀ hdet, substComp_formalCoordInv_left hf₀ hdet⟩

/-- **Multivariate formal inverse function theorem (`List.TFAE`)**: equivalence of
`IsUnit (originJacobian f).det`, right inverse, unique inverse, and bijective `subst f`. -/
theorem isFormalCoordAuto_tfae {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, constantCoeff (f i) = 0) :
    [IsUnit (originJacobian f).det,
      ∃ g : σ → MvPowerSeries σ R, (∀ i, constantCoeff (g i) = 0) ∧ substComp f g = X,
      ∃! g : σ → MvPowerSeries σ R,
        (∀ i, constantCoeff (g i) = 0) ∧ substComp f g = X ∧ substComp g f = X,
      Function.Bijective (subst f : MvPowerSeries σ R → MvPowerSeries σ R)].TFAE := by
  tfae_have 1 → 3 := fun hdet ↦ existsUnique_formalCoordInv hf₀ hdet
  tfae_have 3 → 2
  | ⟨g, ⟨hg₀, hfg, _⟩, _⟩ => ⟨g, hg₀, hfg⟩
  tfae_have 2 → 1
  | ⟨g, hg₀, hfg⟩ => by
    have hJ : originJacobian f * originJacobian g = 1 := by
      rw [← originJacobian_substComp f hg₀, hfg, originJacobian_X]
    exact Matrix.isUnit_det_of_right_inverse hJ
  tfae_have 1 → 4 := fun hdet ↦ by
    have heq : (subst f : MvPowerSeries σ R → MvPowerSeries σ R) =
        ⇑(formalCoordAlgEquiv hf₀ hdet) :=
      funext fun h ↦ (formalCoordAlgEquiv_apply hf₀ hdet h).symm
    rw [heq]; exact (formalCoordAlgEquiv hf₀ hdet).bijective
  tfae_have 4 → 1 := fun hbij ↦ by
    choose g hg using fun i : σ ↦ hbij.2 (X i)
    have hfs : HasSubst f := hasSubst_of_constantCoeff_zero hf₀
    have hg₀ : ∀ i, constantCoeff (g i) = 0 := fun i ↦ by
      simpa [constantCoeff_subst_of_constantCoeff_zero hfs hf₀] using congrArg constantCoeff (hg i)
    have hgf : substComp g f = X := funext hg
    have hJ : originJacobian g * originJacobian f = 1 := by
      rw [← originJacobian_substComp g hf₀, hgf, originJacobian_X]
    exact Matrix.isUnit_det_of_left_inverse hJ
  tfae_finish

end FiniteIFT

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section ShearAuto

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-- The quadratic shear perturbation `X_{i₀} + X_{i₀}^2` (fixing `X j` for `j ≠ i₀`). -/
noncomputable def shearQuadAuto (i₀ : σ) : σ → MvPowerSeries σ R :=
  Function.update X i₀ (X i₀ + X i₀ ^ 2)

/-- Definitional formula for `MvPowerSeries.shearQuadAuto`. -/
theorem shearQuadAuto_def (i₀ : σ) :
    shearQuadAuto (R := R) i₀ = Function.update X i₀ (X i₀ + X i₀ ^ 2) := by rw [shearQuadAuto]

/-- At the distinguished coordinate `i₀`, `shearQuadAuto i₀` equals `X i₀ + X i₀ ^ 2`. -/
@[simp, grind =] theorem shearQuadAuto_apply_self (i₀ : σ) :
    shearQuadAuto (R := R) i₀ i₀ = X i₀ + X i₀ ^ 2 := by simp [shearQuadAuto_def]

/-- At any coordinate `j ≠ i₀`, `shearQuadAuto i₀` fixes `X j`. -/
@[simp, grind =] theorem shearQuadAuto_apply_of_ne {i₀ j : σ} (hj : j ≠ i₀) :
    shearQuadAuto (R := R) i₀ j = X j := by simp [shearQuadAuto_def, hj]

/-- Every component of `shearQuadAuto i₀` has zero constant coefficient. -/
@[simp] theorem constantCoeff_shearQuadAuto (i₀ j : σ) :
    constantCoeff (shearQuadAuto (R := R) i₀ j) = 0 := by by_cases hj : j = i₀ <;> simp [hj]

/-- The origin Jacobian matrix of `shearQuadAuto i₀` is the identity matrix `1`. -/
@[simp] theorem originJacobian_shearQuadAuto (i₀ : σ) :
    originJacobian (shearQuadAuto (R := R) i₀) = 1 := by
  have hsq : ∀ k : σ, coeff (Finsupp.single k 1) ((X i₀ : MvPowerSeries σ R) * X i₀) = 0 :=
    fun k ↦ by
      have hX : ((1 : ℕ) : ℕ∞) ≤ (X i₀ : MvPowerSeries σ R).order :=
        one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i₀)
      exact coeff_of_lt_order (lt_of_lt_of_le (by norm_num) ((add_le_add hX hX).trans le_order_mul))
  ext j k
  by_cases hj : j = i₀
  · subst hj
    rw [originJacobian_eq_coeff_single, shearQuadAuto_apply_self, map_add, sq, hsq k, add_zero,
      ← originJacobian_eq_coeff_single, originJacobian_X]
  · rw [originJacobian_apply, shearQuadAuto_apply_of_ne hj, ← originJacobian_apply,
      originJacobian_X]

end ShearAuto

section FiniteWitnesses

/-- The quadratic perturbation `shearQuadAuto i₀` is a formal coordinate automorphism. -/
theorem isFormalCoordAuto_shearQuadAuto {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    (i₀ : σ) : IsFormalCoordAuto (shearQuadAuto (R := R) i₀) := by
  cases nonempty_fintype σ
  exact isFormalCoordAuto_iff_isUnit_det.mpr ⟨constantCoeff_shearQuadAuto i₀, by simp⟩

section PolyWitness

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Over any nontrivial commutative ring `R`, `formalCoordInv (shearQuadAuto i₀) i₀` is **not** the
coercion of any multivariate polynomial `P : MvPolynomial σ R`. -/
theorem not_exists_coe_eq_formalCoordInv_shearQuadAuto [Nontrivial R] (i₀ : σ) :
    ¬ ∃ P : MvPolynomial σ R,
      (P : MvPowerSeries σ R) = formalCoordInv (shearQuadAuto (R := R) i₀) i₀ := by
  rintro ⟨P, hP⟩
  set g := formalCoordInv (shearQuadAuto (R := R) i₀)
  have hf₀ := constantCoeff_shearQuadAuto (R := R) i₀
  have hdet : IsUnit (originJacobian (shearQuadAuto (R := R) i₀)).det := by simp
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero (constantCoeff_formalCoordInv hf₀ hdet)
  have hrel : g i₀ + g i₀ ^ 2 = X i₀ := by
    have hcomp := congrFun (substComp_formalCoordInv_right hf₀ hdet) i₀
    rwa [substComp_apply, shearQuadAuto_apply_self, subst_add hgs, subst_pow hgs,
      subst_X hgs] at hcomp
  rw [← hP, ← MvPolynomial.coe_pow, ← MvPolynomial.coe_add, ← MvPolynomial.coe_X,
    MvPolynomial.coe_inj] at hrel
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let k := R ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let Q : MvPolynomial σ k := MvPolynomial.map (Ideal.Quotient.mk m) P
  have hQ : Q + Q ^ 2 = MvPolynomial.X i₀ := by
    simpa [Q] using congrArg (MvPolynomial.map (Ideal.Quotient.mk m)) hrel
  have hQ0 : Q ≠ 0 := fun hQz ↦ by
    rw [hQz] at hQ
    have hdeg0 := congrArg MvPolynomial.totalDegree (by simpa using hQ : 0 = MvPolynomial.X i₀)
    simp at hdeg0
  have hdeg2 : (Q ^ 2).totalDegree = 2 * Q.totalDegree := by
    rw [sq, MvPolynomial.totalDegree_mul_of_isDomain hQ0 hQ0, two_mul]
  rcases Nat.eq_zero_or_pos Q.totalDegree with hd0 | hdpos
  · have hle : (Q + Q ^ 2).totalDegree ≤ 0 :=
      (MvPolynomial.totalDegree_add Q (Q ^ 2)).trans (by simp [hd0, hdeg2])
    rw [hQ, MvPolynomial.totalDegree_X] at hle; omega
  · have hlt : Q.totalDegree < (Q ^ 2).totalDegree := by omega
    have hdeg_sum : (Q + Q ^ 2).totalDegree = 2 * Q.totalDegree := by
      rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt, hdeg2]
    rw [hQ, MvPolynomial.totalDegree_X] at hdeg_sum; omega

end PolyWitness

/-- Over `ℤ` and nonempty finite `σ`, `fun i ↦ 2 * X i` fails `IsFormalCoordAuto`. -/
theorem not_isFormalCoordAuto_two_mul_X_int {σ : Type*} [Finite σ] [Nonempty σ] :
    ¬ IsFormalCoordAuto (fun i : σ ↦ (2 : MvPowerSeries σ ℤ) * X i) := by
  classical
  cases nonempty_fintype σ
  rw [isFormalCoordAuto_iff_isUnit_det]
  rintro ⟨-, hdet⟩
  have hJ : originJacobian (fun i : σ ↦ (2 : MvPowerSeries σ ℤ) * X i) = (2 : ℤ) • 1 := by
    ext i j
    rw [originJacobian_eq_coeff_single, show (2 : MvPowerSeries σ ℤ) = C 2 by simp,
      coeff_C_mul, ← originJacobian_eq_coeff_single, originJacobian_X, Matrix.smul_apply,
      smul_eq_mul]
  rw [hJ, Matrix.det_smul, Matrix.det_one, mul_one,
    isUnit_pow_iff Fintype.card_ne_zero, Int.isUnit_iff] at hdet
  omega

/-- Non-vacuity positive witness: over nontrivial `R` and nonempty finite `σ`, there exists a
non-identity formal coordinate automorphism. -/
theorem exists_isFormalCoordAuto {σ R : Type*} [CommRing R] [Finite σ] [Nontrivial R]
    [Nonempty σ] : ∃ f : σ → MvPowerSeries σ R, IsFormalCoordAuto f ∧ f ≠ X := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  refine ⟨shearQuadAuto i₀, isFormalCoordAuto_shearQuadAuto i₀, fun h ↦ ?_⟩
  have hc := congrArg (coeff (Finsupp.single i₀ 2)) (congrFun h i₀)
  simp [shearQuadAuto_apply_self, coeff_X_pow] at hc

/-- Non-tautology negative witness: over nontrivial `R` and nonempty finite `σ`, the zero family is
constant-free yet fails `IsFormalCoordAuto`. -/
theorem exists_not_isFormalCoordAuto {σ R : Type*} [CommRing R] [Finite σ] [Nontrivial R]
    [Nonempty σ] :
    ∃ f : σ → MvPowerSeries σ R, (∀ i, constantCoeff (f i) = 0) ∧ ¬ IsFormalCoordAuto f := by
  classical
  cases nonempty_fintype σ
  refine ⟨0, fun _ ↦ map_zero _, fun h ↦ ?_⟩
  have hdet := (isFormalCoordAuto_iff_isUnit_det.mp h).2
  rw [originJacobian_zero, Matrix.det_zero] at hdet; exact not_isUnit_zero hdet

end FiniteWitnesses

/-! ### Multivariate formal implicit function theorem -/

section ImplicitJacobian

variable {σ τ R : Type*} [CommRing R]

/-- The **vertical origin Jacobian matrix** `J_Y(F) ∈ M_{τ × τ}(R)` of `F : τ → MvPowerSeries
(σ ⊕ τ) R` with respect to the vertical variables `Sum.inr l`. -/
noncomputable def verticalOriginJacobian (F : τ → MvPowerSeries (σ ⊕ τ) R) : Matrix τ τ R :=
  Matrix.of fun k l ↦ constantCoeff (pderiv (Sum.inr l) (F k))

/-- Definitional formula for `MvPowerSeries.verticalOriginJacobian`. -/
theorem verticalOriginJacobian_def (F : τ → MvPowerSeries (σ ⊕ τ) R) :
    verticalOriginJacobian F =
      Matrix.of fun k l ↦ constantCoeff (pderiv (Sum.inr l) (F k)) := by rfl

/-- The `(k, l)`-entry of `verticalOriginJacobian F` is
`constantCoeff (pderiv (Sum.inr l) (F k))`. -/
@[simp, grind =] theorem verticalOriginJacobian_apply (F : τ → MvPowerSeries (σ ⊕ τ) R)
    (k l : τ) : verticalOriginJacobian F k l = constantCoeff (pderiv (Sum.inr l) (F k)) := by rfl

/-- The `(k, l)`-entry of `verticalOriginJacobian F` is `coeff (single (Sum.inr l) 1) (F k)`. -/
theorem verticalOriginJacobian_eq_coeff_single (F : τ → MvPowerSeries (σ ⊕ τ) R) (k l : τ) :
    verticalOriginJacobian F k l = coeff (Finsupp.single (Sum.inr l) 1) (F k) := by
  simp [verticalOriginJacobian_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

/-- The **horizontal origin Jacobian matrix** `J_X(F) ∈ M_{τ × σ}(R)` of `F : τ → MvPowerSeries
(σ ⊕ τ) R` with respect to the base variables `Sum.inl i`. -/
noncomputable def horizontalOriginJacobian (F : τ → MvPowerSeries (σ ⊕ τ) R) : Matrix τ σ R :=
  Matrix.of fun k i ↦ constantCoeff (pderiv (Sum.inl i) (F k))

/-- Definitional formula for `MvPowerSeries.horizontalOriginJacobian`. -/
theorem horizontalOriginJacobian_def (F : τ → MvPowerSeries (σ ⊕ τ) R) :
    horizontalOriginJacobian F = Matrix.of fun k i ↦ constantCoeff (pderiv (Sum.inl i) (F k)) := by
  rfl

/-- The `(k, i)`-entry of `horizontalOriginJacobian F` is
`constantCoeff (pderiv (Sum.inl i) (F k))`. -/
@[simp, grind =] theorem horizontalOriginJacobian_apply (F : τ → MvPowerSeries (σ ⊕ τ) R) (k : τ)
    (i : σ) : horizontalOriginJacobian F k i = constantCoeff (pderiv (Sum.inl i) (F k)) := by rfl

/-- The `(k, i)`-entry of `horizontalOriginJacobian F` is `coeff (single (Sum.inl i) 1) (F k)`. -/
theorem horizontalOriginJacobian_eq_coeff_single (F : τ → MvPowerSeries (σ ⊕ τ) R)
    (k : τ) (i : σ) :
    horizontalOriginJacobian F k i = coeff (Finsupp.single (Sum.inl i) 1) (F k) := by
  simp [horizontalOriginJacobian_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

private lemma originJacobian_sumElim_X_inl [DecidableEq σ]
    (F : τ → MvPowerSeries (σ ⊕ τ) R) :
    originJacobian (Sum.elim (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R)) F) =
      Matrix.fromBlocks 1 0 (horizontalOriginJacobian F) (verticalOriginJacobian F) := by
  classical
  ext (i | k) (j | l)
  · rw [originJacobian_eq_coeff_single, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.one_apply, coeff_X]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd
        (Sum.inl_injective (Finsupp.single_left_inj (one_ne_zero (α := ℕ)) |>.mp h₁.symm)) h₂
    · exact absurd (h₂ ▸ rfl) h₁
    · rfl
  · rw [originJacobian_eq_coeff_single, Sum.elim_inl, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, coeff_X, ite_eq_right]
    exact fun h ↦ Sum.inl_ne_inr (Finsupp.single_left_inj (one_ne_zero (α := ℕ)) |>.mp h.symm)
  · simp [originJacobian_apply, horizontalOriginJacobian_apply]
  · simp [originJacobian_apply, verticalOriginJacobian_apply]

private lemma originJacobian_substComp_sumElim_X [Finite σ] [Fintype τ]
    (F : τ → MvPowerSeries (σ ⊕ τ) R) {g : τ → MvPowerSeries σ R}
    (hg₀ : ∀ k, constantCoeff (g k) = 0) :
    originJacobian (substComp F (Sum.elim X g)) =
      horizontalOriginJacobian F + verticalOriginJacobian F * originJacobian g := by
  classical
  cases nonempty_fintype σ
  have hXg₀ : ∀ s : σ ⊕ τ, constantCoeff (Sum.elim (X : σ → MvPowerSeries σ R) g s) = 0 := by
    rintro (i | k) <;> simp [hg₀]
  rw [originJacobian_substComp F hXg₀]
  ext k j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, originJacobian_apply,
    Sum.elim_inl, Sum.elim_inr, horizontalOriginJacobian_apply, verticalOriginJacobian_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [pderiv_X_of_ne hij, map_zero, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

end ImplicitJacobian

section ImplicitFunction

variable {σ τ R : Type*} [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq τ]

private noncomputable def augmentedFamily (F : τ → MvPowerSeries (σ ⊕ τ) R) :
    σ ⊕ τ → MvPowerSeries (σ ⊕ τ) R := Sum.elim (fun i ↦ X (Sum.inl i)) F

private noncomputable def augmentedInv (F : τ → MvPowerSeries (σ ⊕ τ) R) :
    σ ⊕ τ → MvPowerSeries (σ ⊕ τ) R := by
  classical exact formalCoordInv (augmentedFamily F)

private lemma augmentedInv_spec {F : τ → MvPowerSeries (σ ⊕ τ) R}
    (hF₀ : ∀ k, constantCoeff (F k) = 0) (hdet : IsUnit (verticalOriginJacobian F).det) :
    (∀ s, constantCoeff (augmentedFamily F s) = 0) ∧
      (∀ s, constantCoeff (augmentedInv F s) = 0) ∧
      substComp (augmentedFamily F) (augmentedInv F) = X ∧
      substComp (augmentedInv F) (augmentedFamily F) = X := by
  classical
  have hH₀ : ∀ s, constantCoeff (augmentedFamily F s) = 0 := by
    rintro (i | l) <;> simp [augmentedFamily, hF₀]
  have hHdet : IsUnit (originJacobian (augmentedFamily F)).det := by
    rw [augmentedFamily, originJacobian_sumElim_X_inl, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact hdet
  refine ⟨hH₀, fun s ↦ ?_, ?_, ?_⟩
  · simpa [augmentedInv] using constantCoeff_formalCoordInv hH₀ hHdet s
  · simpa [augmentedInv] using substComp_formalCoordInv_right hH₀ hHdet
  · simpa [augmentedInv] using substComp_formalCoordInv_left hH₀ hHdet

/-- The **formal implicit solution** `implicitSolution F : τ → MvPowerSeries σ R` to the system
`F_k(X, Y) = 0`, obtained by inverting `(X_σ, F)` on `σ ⊕ τ` and specializing `Y_τ ↦ 0`. -/
noncomputable def implicitSolution (F : τ → MvPowerSeries (σ ⊕ τ) R) : τ → MvPowerSeries σ R :=
  fun k ↦ subst (Sum.elim (X : σ → MvPowerSeries σ R) 0) (augmentedInv F (Sum.inr k))

/-- Explicit formula for `MvPowerSeries.implicitSolution` in terms of `formalCoordInv`. -/
theorem implicitSolution_def [DecidableEq σ] (F : τ → MvPowerSeries (σ ⊕ τ) R) :
    implicitSolution F = fun k ↦ subst (Sum.elim (X : σ → MvPowerSeries σ R) 0)
      (formalCoordInv (Sum.elim (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R)) F)
        (Sum.inr k)) := by
  funext k; rw [implicitSolution, augmentedInv, augmentedFamily]; congr!

/-- Componentwise formula for `implicitSolution F` at an index `k`. -/
@[simp, grind =] theorem implicitSolution_apply [DecidableEq σ]
    (F : τ → MvPowerSeries (σ ⊕ τ) R) (k : τ) :
    implicitSolution F k = subst (Sum.elim (X : σ → MvPowerSeries σ R) 0)
      (formalCoordInv (Sum.elim (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R)) F)
        (Sum.inr k)) := by rw [implicitSolution_def]

/-- Under `∀ k, constantCoeff (F k) = 0` and `IsUnit (verticalOriginJacobian F).det`, every
component of `implicitSolution F` has zero constant coefficient. -/
theorem constantCoeff_implicitSolution {F : τ → MvPowerSeries (σ ⊕ τ) R}
    (hF₀ : ∀ k, constantCoeff (F k) = 0) (hdet : IsUnit (verticalOriginJacobian F).det)
    (k : τ) : constantCoeff (implicitSolution F k) = 0 := by
  obtain ⟨-, hG₀, -, -⟩ := augmentedInv_spec hF₀ hdet
  have hπ₀ : ∀ s : σ ⊕ τ, constantCoeff (Sum.elim (X : σ → MvPowerSeries σ R) 0 s) = 0 := by
    rintro (i | l) <;> simp
  rw [implicitSolution,
    constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero hπ₀) hπ₀,
    hG₀ (Sum.inr k), map_zero]

/-- Substituting `(X, implicitSolution F)` into each `F k` vanishes identically. -/
theorem subst_sumElim_implicitSolution {F : τ → MvPowerSeries (σ ⊕ τ) R}
    (hF₀ : ∀ k, constantCoeff (F k) = 0) (hdet : IsUnit (verticalOriginJacobian F).det)
    (k : τ) : subst (Sum.elim X (implicitSolution F)) (F k) = 0 := by
  obtain ⟨-, hG₀, hHG, -⟩ := augmentedInv_spec hF₀ hdet
  have hGs : HasSubst (augmentedInv F) := hasSubst_of_constantCoeff_zero hG₀
  have hG_inl : ∀ i : σ, augmentedInv F (Sum.inl i) = X (Sum.inl i) := fun i ↦ by
    simpa [substComp_apply, augmentedFamily, subst_X hGs] using congrFun hHG (Sum.inl i)
  set π : σ ⊕ τ → MvPowerSeries σ R := Sum.elim X 0
  have hπs : HasSubst π := hasSubst_of_constantCoeff_zero (by rintro (i | l) <;> simp [π])
  have hπG : (fun s ↦ subst π (augmentedInv F s)) = Sum.elim X (implicitSolution F) := by
    funext s; rcases s with i | l
    · simp [hG_inl i, subst_X hπs, π]
    · rfl
  have hFk := congrFun hHG (Sum.inr k)
  simp only [substComp_apply, augmentedFamily, Sum.elim_inr] at hFk
  have happly := congrArg (subst π) hFk
  rwa [subst_comp_subst_apply hGs hπs, hπG, subst_X hπs] at happly

/-- Any constant-free `g : τ → MvPowerSeries σ R` satisfying `∀ k, subst (Sum.elim X g) (F k) = 0`
equals `implicitSolution F`. -/
theorem eq_implicitSolution_of_subst_sumElim_eq_zero {F : τ → MvPowerSeries (σ ⊕ τ) R}
    (hF₀ : ∀ k, constantCoeff (F k) = 0) (hdet : IsUnit (verticalOriginJacobian F).det)
    {g : τ → MvPowerSeries σ R} (hg₀ : ∀ k, constantCoeff (g k) = 0)
    (hFg : ∀ k, subst (Sum.elim X g) (F k) = 0) : g = implicitSolution F := by
  obtain ⟨hH₀, -, -, hGH⟩ := augmentedInv_spec hF₀ hdet
  set ι : σ → MvPowerSeries (σ ⊕ τ) R := fun i ↦ X (Sum.inl i)
  have hι₀ : ∀ i, constantCoeff (ι i) = 0 := fun _ ↦ constantCoeff_X _
  have hιs : HasSubst ι := hasSubst_of_constantCoeff_zero hι₀
  set S : σ ⊕ τ → MvPowerSeries (σ ⊕ τ) R := fun s ↦ subst ι (Sum.elim X g s)
  have hXg₀ : ∀ s : σ ⊕ τ, constantCoeff (Sum.elim (X : σ → MvPowerSeries σ R) g s) = 0 := by
    rintro (i | l) <;> simp [hg₀]
  have hXgs : HasSubst (Sum.elim X g) := hasSubst_of_constantCoeff_zero hXg₀
  have hS₀ : ∀ s, constantCoeff (S s) = 0 := fun s ↦ by
    rw [constantCoeff_subst_of_constantCoeff_zero hιs hι₀, hXg₀ s, map_zero]
  have hSs : HasSubst S := hasSubst_of_constantCoeff_zero hS₀
  set P0 : σ ⊕ τ → MvPowerSeries (σ ⊕ τ) R :=
    Sum.elim (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R)) 0
  have hP0s : HasSubst P0 := hasSubst_of_constantCoeff_zero (by rintro (i | l) <;> simp [P0])
  have hHS : substComp (augmentedFamily F) S = P0 := by
    funext s; rcases s with i | l
    · simp [substComp_apply, augmentedFamily, S, P0, subst_X hSs, subst_X hιs, ι]
    · simp only [substComp_apply, augmentedFamily, P0, Sum.elim_inr, Pi.zero_apply]
      rw [← subst_comp_subst_apply hXgs hιs (F l), hFg l, ← substAlgHom_apply hιs, map_zero]
  have hGS : substComp (augmentedInv F) P0 = S := by
    rw [← hHS, ← substComp_assoc (augmentedInv F) hH₀ hS₀, hGH, X_substComp hS₀]
  set π : σ ⊕ τ → MvPowerSeries σ R := Sum.elim X 0
  have hπs : HasSubst π := hasSubst_of_constantCoeff_zero (by rintro (i | l) <;> simp [π])
  funext k
  have hk := congrArg (subst π) (congrFun hGS (Sum.inr k))
  have hlhs : subst π (substComp (augmentedInv F) P0 (Sum.inr k)) = implicitSolution F k := by
    rw [substComp_apply, subst_comp_subst_apply hP0s hπs]
    have hcomp_π : (fun s ↦ subst π (P0 s)) = π := by
      funext s; rcases s with i | l
      · simp [P0, subst_X hπs, π]
      · simp only [P0, Sum.elim_inr, Pi.zero_apply, π]
        rw [← substAlgHom_apply hπs, map_zero]
    rw [hcomp_π, implicitSolution]
  have hrhs : subst π (S (Sum.inr k)) = g k := by
    simp only [S, Sum.elim_inr]
    rw [subst_comp_subst_apply hιs hπs]
    have hπ_ι : (fun i : σ ↦ subst π (ι i)) = X := funext fun i ↦ by simp [ι, subst_X hπs, π]
    rw [hπ_ι, subst_self, id_eq]
  exact hrhs.symm.trans (hk.symm.trans hlhs)

/-- Origin Jacobian formula `J(g) = -J_Y(F)⁻¹ * J_X(F)` for `implicitSolution F`. -/
theorem originJacobian_implicitSolution {F : τ → MvPowerSeries (σ ⊕ τ) R}
    (hF₀ : ∀ k, constantCoeff (F k) = 0) (hdet : IsUnit (verticalOriginJacobian F).det) :
    originJacobian (implicitSolution F) =
      -(verticalOriginJacobian F)⁻¹ * horizontalOriginJacobian F := by
  have hcomp_zero : substComp F (Sum.elim X (implicitSolution F)) = 0 :=
    funext (subst_sumElim_implicitSolution hF₀ hdet)
  have hJ0 : horizontalOriginJacobian F +
      verticalOriginJacobian F * originJacobian (implicitSolution F) = 0 := by
    rw [← originJacobian_substComp_sumElim_X F (constantCoeff_implicitSolution hF₀ hdet),
      hcomp_zero, originJacobian_zero]
  have hmul : verticalOriginJacobian F * originJacobian (implicitSolution F) =
      -horizontalOriginJacobian F :=
    add_eq_zero_iff_eq_neg.mp (add_comm (horizontalOriginJacobian F) _ ▸ hJ0)
  rw [← Matrix.one_mul (originJacobian (implicitSolution F)),
    ← Matrix.nonsing_inv_mul (verticalOriginJacobian F) hdet, Matrix.mul_assoc, hmul,
    Matrix.mul_neg, Matrix.neg_mul]

end ImplicitFunction

/-- **Multivariate formal implicit function theorem**: if `F : τ → MvPowerSeries (σ ⊕ τ) R` has
vanishing constant coefficients and `IsUnit (verticalOriginJacobian F).det`, there exists a unique
constant-free `g : τ → MvPowerSeries σ R` such that `∀ k, subst (Sum.elim X g) (F k) = 0`. -/
theorem existsUnique_implicitSolution {σ τ R : Type*} [CommRing R] [Finite σ] [Fintype τ]
    [DecidableEq τ] {F : τ → MvPowerSeries (σ ⊕ τ) R}
    (hF₀ : ∀ k, constantCoeff (F k) = 0) (hdet : IsUnit (verticalOriginJacobian F).det) :
    ∃! g : τ → MvPowerSeries σ R,
      (∀ k, constantCoeff (g k) = 0) ∧ ∀ k, subst (Sum.elim X g) (F k) = 0 := by
  cases nonempty_fintype σ
  refine ⟨implicitSolution F, ⟨constantCoeff_implicitSolution hF₀ hdet,
    subst_sumElim_implicitSolution hF₀ hdet⟩, ?_⟩
  rintro g ⟨hg₀, hFg⟩
  exact eq_implicitSolution_of_subst_sumElim_eq_zero hF₀ hdet hg₀ hFg

end MvPowerSeries
