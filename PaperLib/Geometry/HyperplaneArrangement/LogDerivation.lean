module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.DecomposableArrangements.Flats
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.Derivation.Basic

/-!
# Logarithmic Derivations of Central Hyperplane Arrangements

Commutative-algebraic foundations of logarithmic derivations of finite central hyperplane
arrangements `A : Finset (ℙ K (Module.Dual K (σ → K)))` in coordinate spaces `σ → K` over an
arbitrary field `K` (and over a commutative semiring or ring whenever field division is unused).

## Main declarations

* Linear forms & `Q(A)`: `linearPoly`, `eval_linearPoly`, `linearPoly_injective`,
  `pderiv_linearPoly`, `isHomogeneous_linearPoly`, `totalDegree_linearPoly_of_ne_zero`,
  `irreducible_linearPoly`, `prime_linearPoly`, `associated_linearPoly_iff`,
  `dvd_linearPoly_iff_eq`, `definingPoly`, `isHomogeneous_definingPoly`,
  `totalDegree_definingPoly`, `eval_definingPoly_eq_zero_iff`, `squarefree_definingPoly`,
  `associated_definingPoly_of_forms`.
* Coordinate, Euler & homogeneous derivations: `coordDeriv`, `deriv_eq_coordDeriv`, `deriv_ext_X`,
  `deriv_apply_linearPoly`, `derivEquivFun`, `eulerDeriv`, `eulerDeriv_of_isHomogeneous`,
  `IsHomogeneousDeriv`, `homogComponentDeriv`, `sum_homogComponentDeriv`.
* Logarithmic derivation module `D(A)`: `logDerSubmodule`, `mem_logDerSubmodule_iff`,
  `mem_logDerSubmodule_iff_dvd_multiple`, `mem_logDerSubmodule_iff_dvd_definingPoly`,
  `logDerSubmodule_antitone`, `eulerDeriv_mem_logDerSubmodule`,
  `homogComponentDeriv_mem_logDerSubmodule`.
* Saito matrix & `GL`-equivariance: `saitoMatrix`, `definingPoly_dvd_det_saitoMatrix`,
  `isHomogeneous_det_saitoMatrix`, `coordAlgEquiv`, `coordAlgEquiv_isHomogeneous`,
  `transportDeriv`, `isHomogeneousDeriv_transportDeriv`, `mem_logDerSubmodule_transportDeriv_iff`,
  `saitoMatrix_transportDeriv`, `det_saitoMatrix_transportDeriv`,
  `associated_det_saitoMatrix_transportDeriv`.
* Non-vacuity witnesses: `exists_mem_and_notMem_logDerSubmodule`,
  `exists_logDerSubmodule_det_saitoMatrix_ne_zero`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization
open MvPolynomial (C X pderiv homogeneousComponent)
open PaperLib.Projectivization (hyperplane mem_hyperplane_iff_rep)

private lemma pi_eq_sum_single {K σ : Type*} [CommSemiring K] [Fintype σ] [DecidableEq σ]
    (v : σ → K) : v = ∑ i : σ, v i • Pi.single i (1 : K) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private lemma derivation_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]

private lemma prime_dvd_finset_prod_iff {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | cons a s ha ih => rw [Finset.prod_cons, hp.dvd_mul, ih]; simp

private lemma eq_C_of_isUnit {K σ : Type*} [Field K] {u : MvPolynomial σ K} (hu : IsUnit u) :
    ∃ c : Kˣ, u = C (c : K) := by
  have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu.ne_zero).mp hu)
  exact ⟨Units.mk0 (u.coeff 0) fun h ↦ hu.ne_zero (by rw [heq, h, map_zero]), heq⟩

private lemma squarefree_mul_of_prime_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (ha : Prime a) (hndvd : ¬ (a ∣ b)) (hb : Squarefree b) : Squarefree (a * b) := by
  rintro x ⟨y, hxy⟩
  have hax : ¬ (a ∣ x) := by
    rintro ⟨z, rfl⟩; exact hndvd ⟨z * z * y, mul_left_cancel₀ ha.ne_zero (by rw [hxy]; ring)⟩
  have hay : a ∣ y :=
    ((ha.dvd_or_dvd ⟨b, by rw [← mul_assoc, hxy]⟩).resolve_left hax |> ha.dvd_or_dvd).resolve_left
      hax
  obtain ⟨w, rfl⟩ := hay; exact hb x ⟨w, mul_left_cancel₀ ha.ne_zero (by rw [hxy]; ring)⟩

private lemma homogeneousComponent_mul_of_isHomogeneous_one {K σ : Type*} [CommSemiring K]
    {p q : MvPolynomial σ K} (hp : p.IsHomogeneous 1) (d : ℕ) :
    p ∣ homogeneousComponent d (p * q) := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
  rw [Finset.mul_sum, map_sum]
  refine Finset.dvd_sum fun k _ ↦ ?_
  have hmem : p * homogeneousComponent k q ∈ MvPolynomial.homogeneousSubmodule σ K (1 + k) :=
    hp.mul (MvPolynomial.homogeneousComponent_isHomogeneous k q)
  rw [MvPolynomial.homogeneousComponent_of_mem hmem]
  split_ifs
  · exact dvd_mul_right p _
  · exact dvd_zero p

/-! ### Linear polynomials -/

section LinearPolySemiring
variable {K σ : Type*} [CommSemiring K] [Fintype σ]

/-- The homogeneous degree-one polynomial representing `α : Module.Dual K (σ → K)`. -/
noncomputable def linearPoly (α : Module.Dual K (σ → K)) : MvPolynomial σ K := by
  classical exact ∑ i : σ, C (α (Pi.single i 1)) * X i

/-- Definitional unfolding of `linearPoly` with an explicit `DecidableEq σ` instance. -/
lemma linearPoly_def [DecidableEq σ] (α : Module.Dual K (σ → K)) :
    linearPoly α = ∑ i : σ, C (α (Pi.single i 1)) * X i := by
  simp only [linearPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3; ext j; by_cases h : j = i <;> simp [h]

@[simp, grind =] theorem eval_linearPoly (v : σ → K) (α : Module.Dual K (σ → K)) :
    MvPolynomial.eval v (linearPoly α) = α v := by
  classical
  rw [linearPoly_def, map_sum]; conv_rhs => rw [pi_eq_sum_single v, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm, smul_eq_mul]

@[simp, grind =] theorem linearPoly_zero : linearPoly (0 : Module.Dual K (σ → K)) = 0 := by
  classical simp [linearPoly_def]

@[simp, grind =] theorem linearPoly_add (α β : Module.Dual K (σ → K)) :
    linearPoly (α + β) = linearPoly α + linearPoly β := by
  classical simp [linearPoly_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem linearPoly_smul (c : K) (α : Module.Dual K (σ → K)) :
    linearPoly (c • α) = C c * linearPoly α := by
  classical simp [linearPoly_def, Finset.mul_sum, mul_assoc]

@[simp, grind =] theorem linearPoly_proj (i : σ) :
    linearPoly (LinearMap.proj (R := K) i : Module.Dual K (σ → K)) = X i := by
  classical
  rw [linearPoly_def, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `linearPoly` is injective on `Module.Dual K (σ → K)`. -/
theorem linearPoly_injective : Function.Injective (linearPoly (K := K) (σ := σ)) := fun α β h ↦
  LinearMap.ext fun v ↦ by rw [← eval_linearPoly v α, ← eval_linearPoly v β, h]

@[simp, grind =] theorem linearPoly_eq_iff {α β : Module.Dual K (σ → K)} :
    linearPoly α = linearPoly β ↔ α = β := linearPoly_injective.eq_iff

@[simp, grind =] theorem linearPoly_eq_zero_iff {α : Module.Dual K (σ → K)} :
    linearPoly α = 0 ↔ α = 0 := by rw [← linearPoly_zero (K := K) (σ := σ), linearPoly_eq_iff]

@[simp, grind =] theorem pderiv_linearPoly [DecidableEq σ] (i : σ) (α : Module.Dual K (σ → K)) :
    pderiv i (linearPoly α) = C (α (Pi.single i 1)) := by
  rw [linearPoly_def, map_sum, Finset.sum_eq_single i]
  · simp [Derivation.leibniz]
  · intro j _ hji; simp [Derivation.leibniz, Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every `linearPoly α` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearPoly (α : Module.Dual K (σ → K)) : (linearPoly α).IsHomogeneous 1 := by
  classical rw [linearPoly_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ i

/-- Every nonzero linear functional has a linear polynomial of total degree `1`. -/
theorem totalDegree_linearPoly_of_ne_zero {α : Module.Dual K (σ → K)} (hα : α ≠ 0) :
    (linearPoly α).totalDegree = 1 :=
  (isHomogeneous_linearPoly α).totalDegree (mt linearPoly_eq_zero_iff.mp hα)

end LinearPolySemiring

section LinearPolyRing
variable {K σ : Type*} [CommRing K] [Fintype σ]

@[simp, grind =] theorem linearPoly_neg (α : Module.Dual K (σ → K)) :
    linearPoly (-α) = -linearPoly α := by classical simp [linearPoly_def, Finset.sum_neg_distrib]

@[simp, grind =] theorem linearPoly_sub (α β : Module.Dual K (σ → K)) :
    linearPoly (α - β) = linearPoly α - linearPoly β := by
  rw [sub_eq_add_neg, linearPoly_add, linearPoly_neg, sub_eq_add_neg]

end LinearPolyRing

/-! ### Factorization of linear forms and defining polynomial `Q(A)` -/

section LinearPolyField
variable {K σ : Type*} [Field K] [Fintype σ]

/-- Over any field `K`, the linear polynomial of a nonzero functional is irreducible. -/
theorem irreducible_linearPoly {α : Module.Dual K (σ → K)} (hα : α ≠ 0) :
    Irreducible (linearPoly α) := by
  have hp : linearPoly α ≠ 0 := mt linearPoly_eq_zero_iff.mp hα
  have hdeg : (linearPoly α).totalDegree = 1 := totalDegree_linearPoly_of_ne_zero hα
  refine ⟨by rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hp, hdeg]; exact one_ne_zero, ?_⟩
  intro a b hab
  have ha : a ≠ 0 := fun h ↦ hp (by simp [hab, h])
  have hb : b ≠ 0 := fun h ↦ hp (by simp [hab, h])
  have hsum : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
  rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero ha,
    MvPolynomial.isUnit_iff_totalDegree_eq_zero hb]; omega

/-- Over any field `K`, the linear polynomial of a nonzero functional is prime. -/
theorem prime_linearPoly {α : Module.Dual K (σ → K)} (hα : α ≠ 0) : Prime (linearPoly α) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_linearPoly hα)

/-- Over any field `K`, two nonzero linear polynomials are associated iff their functionals
define the same point in dual projective space. -/
theorem associated_linearPoly_iff {α β : Module.Dual K (σ → K)} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Associated (linearPoly α) (linearPoly β) ↔
      Projectivization.mk K α hα = Projectivization.mk K β hβ := by
  constructor
  · rintro ⟨u, hu⟩; obtain ⟨c, hc⟩ := eq_C_of_isUnit u.isUnit
    have hlin : (c : K) • α = β :=
      linearPoly_injective (by rw [linearPoly_smul, ← hc, mul_comm, hu])
    exact (Projectivization.mk_eq_mk_iff K α β hα hβ).mpr
      ⟨c⁻¹, by rw [← hlin, ← Units.smul_def, inv_smul_smul]⟩
  · intro h; obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K α β hα hβ).mp h
    refine ⟨Units.map (C : K →+* MvPolynomial σ K).toMonoidHom c⁻¹, ?_⟩
    change linearPoly α * C ((c⁻¹ : Kˣ) : K) = linearPoly β
    rw [mul_comm, ← linearPoly_smul, ← hc, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

/-- Over any field `K`, one nonzero linear polynomial divides another iff their functionals
define the same point in dual projective space. -/
theorem dvd_linearPoly_iff_eq {α β : Module.Dual K (σ → K)} (hα : α ≠ 0) (hβ : β ≠ 0) :
    linearPoly α ∣ linearPoly β ↔ Projectivization.mk K α hα = Projectivization.mk K β hβ := by
  refine ⟨fun ⟨q, hq⟩ ↦ (associated_linearPoly_iff hα hβ).mp ?_,
    fun h ↦ ((associated_linearPoly_iff hα hβ).mpr h).dvd⟩
  have hαp : linearPoly α ≠ 0 := mt linearPoly_eq_zero_iff.mp hα
  have hq0 : q ≠ 0 := fun h ↦ mt linearPoly_eq_zero_iff.mp hβ (by simp [hq, h])
  have hsum : (linearPoly α).totalDegree + q.totalDegree = (linearPoly β).totalDegree := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hαp hq0, ← hq]
  rw [totalDegree_linearPoly_of_ne_zero hα, totalDegree_linearPoly_of_ne_zero hβ] at hsum
  obtain ⟨u, rfl⟩ := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr (by omega)
  exact ⟨u, hq.symm⟩

/-- The defining polynomial `Q(A) = ∏ H ∈ A, linearPoly H.rep` of a finite central arrangement. -/
noncomputable def definingPoly (A : Finset (ℙ K (Module.Dual K (σ → K)))) : MvPolynomial σ K :=
  ∏ H ∈ A, linearPoly H.rep

/-- Definitional unfolding of `definingPoly`. -/
lemma definingPoly_def (A : Finset (ℙ K (Module.Dual K (σ → K)))) :
    definingPoly A = ∏ H ∈ A, linearPoly H.rep := by rfl

@[simp, grind =] theorem definingPoly_empty :
    definingPoly (∅ : Finset (ℙ K (Module.Dual K (σ → K)))) = 1 := Finset.prod_empty

@[simp] theorem definingPoly_insert [DecidableEq (ℙ K (Module.Dual K (σ → K)))]
    {A : Finset (ℙ K (Module.Dual K (σ → K)))} {H : ℙ K (Module.Dual K (σ → K))} (hH : H ∉ A) :
    definingPoly (insert H A) = linearPoly H.rep * definingPoly A := Finset.prod_insert hH

/-- The defining polynomial of any finite arrangement is nonzero. -/
theorem definingPoly_ne_zero (A : Finset (ℙ K (Module.Dual K (σ → K)))) : definingPoly A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun H _ ↦ mt linearPoly_eq_zero_iff.mp H.rep_ne_zero

/-- The defining polynomial `definingPoly A` is homogeneous of degree `A.card`. -/
theorem isHomogeneous_definingPoly (A : Finset (ℙ K (Module.Dual K (σ → K)))) :
    (definingPoly A).IsHomogeneous A.card := by
  rw [definingPoly_def]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using MvPolynomial.IsHomogeneous.prod A
    (fun H ↦ linearPoly H.rep) (fun _ ↦ 1) (fun H _ ↦ isHomogeneous_linearPoly H.rep)

@[simp, grind =] theorem totalDegree_definingPoly (A : Finset (ℙ K (Module.Dual K (σ → K)))) :
    (definingPoly A).totalDegree = A.card :=
  (isHomogeneous_definingPoly A).totalDegree (definingPoly_ne_zero A)

/-- `definingPoly A` vanishes at `v` iff `v ∈ hyperplane H` for some `H ∈ A`. -/
theorem eval_definingPoly_eq_zero_iff (A : Finset (ℙ K (Module.Dual K (σ → K)))) (v : σ → K) :
    MvPolynomial.eval v (definingPoly A) = 0 ↔ ∃ H ∈ A, v ∈ hyperplane H := by
  rw [definingPoly_def, map_prod, Finset.prod_eq_zero_iff]
  exact exists_congr fun H ↦ and_congr_right fun _ ↦ by
    rw [eval_linearPoly, mem_hyperplane_iff_rep]

private lemma linearPoly_not_dvd_definingPoly_of_notMem
    {A : Finset (ℙ K (Module.Dual K (σ → K)))} {H : ℙ K (Module.Dual K (σ → K))} (hH : H ∉ A) :
    ¬ (linearPoly H.rep ∣ definingPoly A) := by
  intro hdvd
  rw [definingPoly_def, prime_dvd_finset_prod_iff (prime_linearPoly H.rep_ne_zero)] at hdvd
  obtain ⟨H', hH'A, hdvd'⟩ := hdvd
  have hmk := (dvd_linearPoly_iff_eq H.rep_ne_zero H'.rep_ne_zero).mp hdvd'
  rw [H.mk_rep, H'.mk_rep] at hmk; exact hH (hmk ▸ hH'A)

/-- Over any field `K`, the defining polynomial `definingPoly A` is squarefree. -/
theorem squarefree_definingPoly (A : Finset (ℙ K (Module.Dual K (σ → K)))) :
    Squarefree (definingPoly A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert H A hH ih =>
    rw [definingPoly_insert hH]
    exact squarefree_mul_of_prime_not_dvd (prime_linearPoly H.rep_ne_zero)
      (linearPoly_not_dvd_definingPoly_of_notMem hH) ih

/-- Replacing each `H.rep` by a nonzero scalar multiple yields a product associated to `Q(A)`. -/
theorem associated_definingPoly_of_forms {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {f : ℙ K (Module.Dual K (σ → K)) → Module.Dual K (σ → K)}
    (hf : ∀ H ∈ A, ∃ c : Kˣ, f H = c • H.rep) :
    Associated (∏ H ∈ A, linearPoly (f H)) (definingPoly A) := by
  classical
  rw [definingPoly_def]
  induction A using Finset.induction_on with
  | empty => simp
  | insert H A hH ih =>
    rw [Finset.prod_insert hH, Finset.prod_insert hH]
    obtain ⟨c, hc⟩ := hf H (Finset.mem_insert_self H A)
    have hhead : Associated (linearPoly (f H)) (linearPoly H.rep) := by
      rw [hc, Units.smul_def, linearPoly_smul, mul_comm]
      exact associated_mul_unit_left (linearPoly H.rep) (C (c : K)) (c.isUnit.map C)
    exact hhead.mul_mul (ih fun H' hH' ↦ hf H' (Finset.mem_insert_of_mem hH'))

private lemma definingPoly_dvd_of_forall_linearPoly_dvd
    {A : Finset (ℙ K (Module.Dual K (σ → K)))} {p : MvPolynomial σ K}
    (h : ∀ H ∈ A, linearPoly H.rep ∣ p) : definingPoly A ∣ p := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert H A hH ih =>
    rw [definingPoly_insert hH]
    obtain ⟨q, hq⟩ := ih fun H' hH' ↦ h H' (Finset.mem_insert_of_mem hH')
    rcases (prime_linearPoly H.rep_ne_zero).dvd_or_dvd
        (hq ▸ h H (Finset.mem_insert_self H A)) with hA | ⟨r, rfl⟩
    · exact absurd hA (linearPoly_not_dvd_definingPoly_of_notMem hH)
    · exact ⟨r, by rw [hq]; ring⟩

end LinearPolyField

/-! ### Coordinate derivations, Euler derivation, and homogeneous derivations -/

section DerivationsGeneral
variable {K σ : Type*} [CommSemiring K]

/-- Two `K`-derivations of `MvPolynomial σ K` agree if they agree on all variables `X i`. -/
theorem deriv_ext_X {θ₁ θ₂ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (h : ∀ i : σ, θ₁ (X i) = θ₂ (X i)) : θ₁ = θ₂ := MvPolynomial.derivation_ext h

/-- A derivation `θ` is homogeneous of degree `d` if each `θ (X i)` is homogeneous of degree `d`. -/
def IsHomogeneousDeriv (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : ℕ) : Prop :=
  ∀ i : σ, (θ (X i)).IsHomogeneous d

@[grind =] theorem isHomogeneousDeriv_iff
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ} :
    IsHomogeneousDeriv θ d ↔ ∀ i : σ, (θ (X i)).IsHomogeneous d := Iff.rfl

/-- The zero derivation is homogeneous of every degree `d`. -/
theorem isHomogeneousDeriv_zero (d : ℕ) :
    IsHomogeneousDeriv (0 : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) d :=
  fun _ ↦ MvPolynomial.isHomogeneous_zero _ _ d

/-- Sums of derivations homogeneous of degree `d` are homogeneous of degree `d`. -/
theorem isHomogeneousDeriv_add {θ₁ θ₂ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    {d : ℕ} (h₁ : IsHomogeneousDeriv θ₁ d) (h₂ : IsHomogeneousDeriv θ₂ d) :
    IsHomogeneousDeriv (θ₁ + θ₂) d := fun i ↦ (h₁ i).add (h₂ i)

/-- Multiplying a degree-`d` derivation by a degree-`m` polynomial gives degree `m + d`. -/
theorem isHomogeneousDeriv_smul {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    {p : MvPolynomial σ K} {m d : ℕ} (hp : p.IsHomogeneous m) (hθ : IsHomogeneousDeriv θ d) :
    IsHomogeneousDeriv (p • θ) (m + d) :=
  fun i ↦ by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; exact hp.mul (hθ i)

/-- A degree-`d` homogeneous derivation maps any degree-`n` polynomial to degree `d + (n - 1)`. -/
theorem isHomogeneousDeriv_apply_of_isHomogeneous
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d n : ℕ}
    (hθ : IsHomogeneousDeriv θ d) {p : MvPolynomial σ K} (hp : p.IsHomogeneous n) :
    (θ p).IsHomogeneous (d + (n - 1)) := by
  classical
  let D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) := ∑ i ∈ p.vars, θ (X i) • pderiv i
  have hDp : θ p = D p := MvPolynomial.derivation_eq_of_forall_mem_vars fun i hi ↦ by
    rw [derivation_sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
    · intro hni; exact (hni hi).elim
  rw [hDp, derivation_sum_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ (hθ i).mul hp.pderiv

end DerivationsGeneral

section DerivationsFintype
variable {K σ : Type*} [CommSemiring K] [Fintype σ]

/-- The `K`-derivation `∑ i, f i • ∂/∂Xᵢ` determined by its values `f` on variables `X i`. -/
noncomputable def coordDeriv (f : σ → MvPolynomial σ K) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) := ∑ i : σ, f i • pderiv i

/-- Definitional unfolding of `coordDeriv`. -/
lemma coordDeriv_def (f : σ → MvPolynomial σ K) :
    coordDeriv f = ∑ i : σ, f i • pderiv i := by rfl

/-- Applying `coordDeriv f` to `p` gives `∑ i, f i * pderiv i p`. -/
theorem coordDeriv_apply (f : σ → MvPolynomial σ K) (p : MvPolynomial σ K) :
    coordDeriv f p = ∑ i : σ, f i * pderiv i p := by
  rw [coordDeriv_def, derivation_sum_apply]; rfl

@[simp, grind =] theorem coordDeriv_X (f : σ → MvPolynomial σ K) (i : σ) :
    coordDeriv f (X i) = f i := by
  classical
  rw [coordDeriv_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp, grind =] theorem coordDeriv_zero : coordDeriv (0 : σ → MvPolynomial σ K) = 0 :=
  deriv_ext_X fun i ↦ by simp

@[simp, grind =] theorem coordDeriv_add (f g : σ → MvPolynomial σ K) :
    coordDeriv (f + g) = coordDeriv f + coordDeriv g := deriv_ext_X fun i ↦ by simp

@[simp, grind =] theorem coordDeriv_smul (p : MvPolynomial σ K) (f : σ → MvPolynomial σ K) :
    coordDeriv (p • f) = p • coordDeriv f := deriv_ext_X fun i ↦ by simp

/-- Every `K`-derivation equals `coordDeriv (fun i ↦ θ (X i))`. -/
theorem deriv_eq_coordDeriv (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    θ = coordDeriv (fun i ↦ θ (X i)) := deriv_ext_X fun i ↦ by simp

/-- Value of a derivation `θ` on `linearPoly α` expanded in coordinates. -/
theorem deriv_apply_linearPoly [DecidableEq σ]
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (α : Module.Dual K (σ → K)) :
    θ (linearPoly α) = ∑ i : σ, C (α (Pi.single i 1)) * θ (X i) := by
  rw [linearPoly_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]

/-- Value of `coordDeriv f` on `linearPoly α`. -/
theorem coordDeriv_linearPoly [DecidableEq σ] (f : σ → MvPolynomial σ K)
    (α : Module.Dual K (σ → K)) :
    coordDeriv f (linearPoly α) = ∑ i : σ, C (α (Pi.single i 1)) * f i := by
  rw [deriv_apply_linearPoly]; exact Finset.sum_congr rfl fun i _ ↦ by rw [coordDeriv_X]

/-- The `MvPolynomial σ K`-linear equivalence identifying `θ` with `fun i ↦ θ (X i)`. -/
noncomputable def derivEquivFun :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) ≃ₗ[MvPolynomial σ K]
      (σ → MvPolynomial σ K) where
  toFun θ i := θ (X i); invFun := coordDeriv
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv θ := (deriv_eq_coordDeriv θ).symm; right_inv f := funext fun i ↦ coordDeriv_X f i

@[simp, grind =] theorem derivEquivFun_apply
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (i : σ) :
    derivEquivFun θ i = θ (X i) := by rfl

@[simp, grind =] theorem derivEquivFun_symm_apply (f : σ → MvPolynomial σ K) :
    derivEquivFun.symm f = coordDeriv f := by rfl

variable (K σ) in
/-- The Euler derivation `θ_E = ∑ i, X i • ∂/∂Xᵢ` on `MvPolynomial σ K`. -/
noncomputable def eulerDeriv : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  coordDeriv fun i ↦ X i

variable (K σ) in
/-- Definitional unfolding of `eulerDeriv`. -/
lemma eulerDeriv_def : eulerDeriv K σ = coordDeriv (fun i ↦ X i) := by rfl

@[simp, grind =] theorem eulerDeriv_X (i : σ) : eulerDeriv K σ (X i) = X i :=
  coordDeriv_X (fun j ↦ X j) i

@[simp, grind =] theorem eulerDeriv_linearPoly (α : Module.Dual K (σ → K)) :
    eulerDeriv K σ (linearPoly α) = linearPoly α := by
  classical rw [deriv_apply_linearPoly, linearPoly_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eulerDeriv_X]

/-- **Euler's homogeneous identity**: `eulerDeriv` multiplies degree-`d` polynomials by `d`. -/
theorem eulerDeriv_of_isHomogeneous {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    eulerDeriv K σ p = d • p := by
  rw [eulerDeriv_def, coordDeriv_apply]; exact hp.sum_X_mul_pderiv

/-- The Euler derivation is homogeneous of degree `1`. -/
theorem isHomogeneousDeriv_eulerDeriv : IsHomogeneousDeriv (eulerDeriv K σ) 1 :=
  fun i ↦ by rw [eulerDeriv_X]; exact MvPolynomial.isHomogeneous_X K i

/-- A degree-`d` homogeneous derivation maps linear polynomials to degree-`d` polynomials. -/
theorem isHomogeneousDeriv_apply_linearPoly
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ}
    (hθ : IsHomogeneousDeriv θ d) (α : Module.Dual K (σ → K)) :
    (θ (linearPoly α)).IsHomogeneous d := by
  classical rw [deriv_apply_linearPoly]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ (hθ i).C_mul _

/-- The degree-`d` homogeneous component of a `K`-derivation `θ`. -/
noncomputable def homogComponentDeriv (d : ℕ)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  coordDeriv fun i ↦ homogeneousComponent d (θ (X i))

/-- Definitional unfolding of `homogComponentDeriv`. -/
lemma homogComponentDeriv_def (d : ℕ) (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    homogComponentDeriv d θ = coordDeriv (fun i ↦ homogeneousComponent d (θ (X i))) := by rfl

@[simp, grind =] theorem homogComponentDeriv_X (d : ℕ)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (i : σ) :
    homogComponentDeriv d θ (X i) = homogeneousComponent d (θ (X i)) := coordDeriv_X _ i

/-- `homogComponentDeriv d θ` is homogeneous of degree `d`. -/
theorem isHomogeneousDeriv_homogComponentDeriv (d : ℕ)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    IsHomogeneousDeriv (homogComponentDeriv d θ) d :=
  fun i ↦ by rw [homogComponentDeriv_X]; exact MvPolynomial.homogeneousComponent_isHomogeneous d _

/-- On any `linearPoly α`, `homogComponentDeriv d θ` matches `homogeneousComponent d`. -/
theorem homogComponentDeriv_apply_linearPoly (d : ℕ)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (α : Module.Dual K (σ → K)) :
    homogComponentDeriv d θ (linearPoly α) = homogeneousComponent d (θ (linearPoly α)) := by
  classical rw [deriv_apply_linearPoly, deriv_apply_linearPoly, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [homogComponentDeriv_X, MvPolynomial.homogeneousComponent_C_mul]

/-- Every derivation `θ` equals the sum of its homogeneous components up to any bound `N`. -/
theorem sum_homogComponentDeriv (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    {N : ℕ} (hN : ∀ i : σ, (θ (X i)).totalDegree ≤ N) :
    ∑ d ∈ Finset.range (N + 1), homogComponentDeriv d θ = θ := by
  refine deriv_ext_X fun i ↦ ?_
  rw [derivation_sum_apply]; simp only [homogComponentDeriv_X]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (hN i) 1))]
  · exact MvPolynomial.sum_homogeneousComponent (φ := θ (X i))
  · intro d _ hd; rw [Finset.mem_range] at hd
    exact MvPolynomial.homogeneousComponent_eq_zero d (θ (X i)) (by omega)

/-- Every derivation `θ` equals the sum of its homogeneous components up to the max degree. -/
theorem sum_homogComponentDeriv_sup (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    ∑ d ∈ Finset.range (Finset.univ.sup (fun i ↦ (θ (X i)).totalDegree) + 1),
        homogComponentDeriv d θ = θ :=
  sum_homogComponentDeriv θ fun i ↦
    Finset.le_sup (f := fun j ↦ (θ (X j)).totalDegree) (Finset.mem_univ i)

end DerivationsFintype

/-! ### Logarithmic derivation module `D(A)` -/

section LogDerSubmodule
variable {K σ : Type*} [Field K] [Fintype σ]

/-- The `MvPolynomial σ K`-submodule `D(A)` of logarithmic derivations tangent to a finite central
hyperplane arrangement `A`. -/
noncomputable def logDerSubmodule (A : Finset (ℙ K (Module.Dual K (σ → K)))) :
    Submodule (MvPolynomial σ K) (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) where
  carrier := {θ | ∀ H ∈ A, linearPoly H.rep ∣ θ (linearPoly H.rep)}
  add_mem' {θ₁ θ₂} h₁ h₂ H hH := by
    rw [FunLike.coe_add, Pi.add_apply]; exact dvd_add (h₁ H hH) (h₂ H hH)
  zero_mem' H _ := by simp
  smul_mem' p {θ} hθ H hH := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hθ H hH) p

@[simp, grind =] theorem mem_logDerSubmodule_iff {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerSubmodule A ↔ ∀ H ∈ A, linearPoly H.rep ∣ θ (linearPoly H.rep) := Iff.rfl

/-- Scaling a functional by a nonzero scalar preserves logarithmic tangency divisibility. -/
theorem dvd_deriv_linearPoly_smul_iff {c : K} (hc : c ≠ 0) (α : Module.Dual K (σ → K))
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    linearPoly (c • α) ∣ θ (linearPoly (c • α)) ↔ linearPoly α ∣ θ (linearPoly α) := by
  rw [linearPoly_smul, Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero,
    smul_eq_mul]
  exact mul_dvd_mul_iff_left (by simp [hc])

/-- Logarithmic tangency along `H` is independent of the choice of nonzero representative `α`. -/
theorem dvd_deriv_linearPoly_iff_of_mk_eq {H : ℙ K (Module.Dual K (σ → K))}
    {α : Module.Dual K (σ → K)} (hα : α ≠ 0) (hH : Projectivization.mk K α hα = H)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    linearPoly α ∣ θ (linearPoly α) ↔ linearPoly H.rep ∣ θ (linearPoly H.rep) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K α H.rep hα H.rep_ne_zero).mp
    (by rw [hH, H.mk_rep])
  rw [← hc, Units.smul_def]; exact dvd_deriv_linearPoly_smul_iff c.ne_zero H.rep θ

/-- Membership in `logDerSubmodule A` holds iff divisibility holds for all nonzero `c • H.rep`. -/
theorem mem_logDerSubmodule_iff_dvd_multiple {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerSubmodule A ↔
      ∀ H ∈ A, ∀ c : K, c ≠ 0 → linearPoly (c • H.rep) ∣ θ (linearPoly (c • H.rep)) := by
  rw [mem_logDerSubmodule_iff]
  exact ⟨fun h H hH c hc ↦ (dvd_deriv_linearPoly_smul_iff hc H.rep θ).mpr (h H hH),
    fun h H hH ↦ by simpa using h H hH 1 one_ne_zero⟩

/-- Over **every** field `K`, `θ ∈ logDerSubmodule A ↔ definingPoly A ∣ θ (definingPoly A)`. -/
theorem mem_logDerSubmodule_iff_dvd_definingPoly {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerSubmodule A ↔ definingPoly A ∣ θ (definingPoly A) := by
  classical
  let f : ℙ K (Module.Dual K (σ → K)) → MvPolynomial σ K := fun H ↦ linearPoly H.rep
  have hleib : θ (definingPoly A) = ∑ H ∈ A, (∏ H' ∈ A.erase H, f H') * θ (f H) := by
    rw [definingPoly_def, Derivation.leibniz_prod]
    exact Finset.sum_congr rfl fun H _ ↦ smul_eq_mul _ _
  refine ⟨fun hθ ↦ definingPoly_dvd_of_forall_linearPoly_dvd fun H₀ hH₀ ↦ ?_, fun hdvd ↦ ?_⟩
  · rw [hleib]; refine Finset.dvd_sum fun H _ ↦ ?_
    by_cases heq : H = H₀
    · rw [heq]; exact dvd_mul_of_dvd_right (mem_logDerSubmodule_iff.mp hθ H₀ hH₀) _
    · exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm heq, hH₀⟩)) _
  · rw [mem_logDerSubmodule_iff]; intro H hH
    have hH_dvd_θQ : f H ∣ θ (definingPoly A) := (Finset.dvd_prod_of_mem f hH).trans hdvd
    have hrest : f H ∣ ∑ H' ∈ A.erase H, (∏ H'' ∈ A.erase H', f H'') * θ (f H') :=
      Finset.dvd_sum fun H' hH' ↦ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem f
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hH').symm, hH⟩)) _
    rw [hleib, ← Finset.add_sum_erase _ _ hH] at hH_dvd_θQ
    rcases (prime_linearPoly H.rep_ne_zero).dvd_or_dvd ((dvd_add_left hrest).mp hH_dvd_θQ) with
      hprod | hres
    · exact absurd hprod (linearPoly_not_dvd_definingPoly_of_notMem (Finset.notMem_erase H A))
    · exact hres

@[simp, grind =] theorem logDerSubmodule_empty :
    logDerSubmodule (∅ : Finset (ℙ K (Module.Dual K (σ → K)))) = ⊤ := by ext θ; simp

/-- Enlarging an arrangement shrinks its logarithmic derivation module. -/
theorem logDerSubmodule_antitone : Antitone (logDerSubmodule (K := K) (σ := σ)) :=
  fun _ _ hsub _ hθ H hH ↦ hθ H (hsub hH)

/-- The Euler derivation belongs to `logDerSubmodule A` for every central arrangement `A`. -/
theorem eulerDeriv_mem_logDerSubmodule (A : Finset (ℙ K (Module.Dual K (σ → K)))) :
    eulerDeriv K σ ∈ logDerSubmodule A := by
  rw [mem_logDerSubmodule_iff]; intro H _; rw [eulerDeriv_linearPoly]

/-- Every homogeneous component of a logarithmic derivation is again logarithmic. -/
theorem homogComponentDeriv_mem_logDerSubmodule {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : θ ∈ logDerSubmodule A) (d : ℕ) : homogComponentDeriv d θ ∈ logDerSubmodule A := by
  rw [mem_logDerSubmodule_iff] at hθ ⊢; intro H hH
  obtain ⟨q, hq⟩ := hθ H hH; rw [homogComponentDeriv_apply_linearPoly, hq]
  exact homogeneousComponent_mul_of_isHomogeneous_one (isHomogeneous_linearPoly H.rep) d

end LogDerSubmodule

/-! ### Saito matrix and divisibility -/

section SaitoMatrix
variable {K σ : Type*}

/-- The Saito matrix of a `σ`-indexed family of derivations `θ`, with `(i, j)`-entry `θ j (X i)`. -/
noncomputable def saitoMatrix [CommSemiring K]
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Matrix σ σ (MvPolynomial σ K) := Matrix.of fun i j ↦ θ j (X i)

/-- Definitional unfolding of `saitoMatrix`. -/
lemma saitoMatrix_def [CommSemiring K]
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    saitoMatrix θ = Matrix.of fun i j ↦ θ j (X i) := by rfl

@[simp, grind =] theorem saitoMatrix_apply [CommSemiring K]
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (i j : σ) :
    saitoMatrix θ i j = θ j (X i) := by rfl

/-- If each `θ j` is homogeneous of degree `d j`, then `(saitoMatrix θ).det` is homogeneous of
degree `∑ j, d j`. -/
theorem isHomogeneous_det_saitoMatrix [CommRing K] [Fintype σ] [DecidableEq σ]
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j : σ, IsHomogeneousDeriv (θ j) (d j)) :
    (saitoMatrix θ).det.IsHomogeneous (∑ j : σ, d j) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  have hprod : (∏ j : σ, saitoMatrix θ (π j) j).IsHomogeneous (∑ j : σ, d j) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ saitoMatrix θ (π j) j) d
      fun j _ ↦ hθ j (π j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · simpa using hprod
  · simpa using hprod.neg

private lemma linearPoly_dvd_det_saitoMatrix [Field K] [Fintype σ] [DecidableEq σ]
    {α : Module.Dual K (σ → K)} (hα : α ≠ 0)
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j : σ, linearPoly α ∣ θ j (linearPoly α)) : linearPoly α ∣ (saitoMatrix θ).det := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : σ, α (Pi.single i₀ 1) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hα (LinearMap.ext fun v ↦ by rw [← eval_linearPoly v α, linearPoly_def]; simp [hall])
  set c : K := α (Pi.single i₀ 1)
  let E : Matrix σ σ (MvPolynomial σ K) :=
    (1 : Matrix σ σ (MvPolynomial σ K)).updateRow i₀ fun k ↦ C (α (Pi.single k 1))
  have hEdet : E.det = C c := by
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm σ)]
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [Finset.prod_eq_single i₀]
      · simp [E, c]
      · intro i _ hi; simp [E, Matrix.updateRow_ne hi]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    · intro π _ hπ
      have ⟨j, hj1, hj2⟩ : ∃ j : σ, π j ≠ i₀ ∧ π j ≠ j := by
        by_cases h0 : π i₀ = i₀
        · have ⟨j, hj⟩ : ∃ j : σ, π j ≠ j := by
            by_contra hall; push Not at hall; exact hπ (Equiv.ext hall)
          exact ⟨j, fun hjeq ↦ hj (π.injective (hjeq.trans h0.symm) ▸ h0), hj⟩
        · exact ⟨i₀, h0, h0⟩
      have hzero : E (π j) j = 0 := by simp [E, Matrix.updateRow_ne hj1, Matrix.one_apply_ne hj2]
      rw [Finset.prod_eq_zero (f := fun i ↦ E (π i) i) (Finset.mem_univ j) hzero, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ 1)).elim
  have hEM : ∀ j : σ, (E * saitoMatrix θ) i₀ j = θ j (linearPoly α) := fun j ↦ by
    rw [Matrix.mul_apply, deriv_apply_linearPoly]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [E]
  have hdvd_EM : linearPoly α ∣ (E * saitoMatrix θ).det := by
    rw [Matrix.det_apply]; refine Finset.dvd_sum fun π _ ↦ ?_
    have hdvd_prod : linearPoly α ∣ ∏ i : σ, (E * saitoMatrix θ) (π i) i :=
      (by rw [π.apply_symm_apply, hEM]; exact hθ (π.symm i₀) :
          linearPoly α ∣ (E * saitoMatrix θ) (π (π.symm i₀)) (π.symm i₀)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ (π.symm i₀)))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hdvd_prod
    · simpa using dvd_neg.mpr hdvd_prod
  rw [Matrix.det_mul, hEdet] at hdvd_EM
  exact ((Units.mk0 c hi₀).isUnit.map C).dvd_mul_left.mp (mul_comm (C c) _ ▸ hdvd_EM)

/-- **Saito divisibility**: over any field `K`, if every `θ j ∈ logDerSubmodule A`, then
`definingPoly A ∣ (saitoMatrix θ).det`. -/
theorem definingPoly_dvd_det_saitoMatrix [Field K] [Fintype σ] [DecidableEq σ]
    {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j : σ, θ j ∈ logDerSubmodule A) : definingPoly A ∣ (saitoMatrix θ).det :=
  definingPoly_dvd_of_forall_linearPoly_dvd fun H hH ↦
    linearPoly_dvd_det_saitoMatrix H.rep_ne_zero fun j ↦ (mem_logDerSubmodule_iff.mp (hθ j)) H hH

end SaitoMatrix

/-! ### Change of variables and `GL`-equivariance -/

section ChangeOfVariables
variable {K σ τ υ : Type*}

section CoordAlgHomHelpers
variable [CommSemiring K]

private noncomputable def coordAlgHom [Fintype τ] (f : (τ → K) →ₗ[K] (σ → K)) :
    MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  MvPolynomial.aeval fun i ↦ linearPoly ((LinearMap.proj (R := K) i).comp f)

private lemma coordAlgHom_X [Fintype τ] (f : (τ → K) →ₗ[K] (σ → K)) (i : σ) :
    coordAlgHom f (X i) = linearPoly ((LinearMap.proj (R := K) i).comp f) := MvPolynomial.aeval_X ..

private lemma eval_coordAlgHom [Fintype τ] (f : (τ → K) →ₗ[K] (σ → K)) (w : τ → K)
    (p : MvPolynomial σ K) : MvPolynomial.eval w (coordAlgHom f p) = MvPolynomial.eval (f w) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [coordAlgHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [coordAlgHom_X, hp]

private lemma coordAlgHom_linearPoly [Fintype σ] [Fintype τ] (f : (τ → K) →ₗ[K] (σ → K))
    (α : Module.Dual K (σ → K)) : coordAlgHom f (linearPoly α) = linearPoly (α.comp f) := by
  classical
  have heq : α.comp f = ∑ i : σ, α (Pi.single i 1) • (LinearMap.proj (R := K) i).comp f :=
    LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      rw [← eval_linearPoly (f w) α, linearPoly_def, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hsum : linearPoly (α.comp f) =
      ∑ i : σ, C (α (Pi.single i 1)) * linearPoly ((LinearMap.proj (R := K) i).comp f) := by
    rw [heq]
    induction (Finset.univ : Finset σ) using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, linearPoly_add, linearPoly_smul, ih]
  rw [hsum, linearPoly_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      coordAlgHom_X]

private lemma coordAlgHom_id [Fintype σ] :
    coordAlgHom (LinearMap.id : (σ → K) →ₗ[K] (σ → K)) = AlgHom.id K (MvPolynomial σ K) :=
  MvPolynomial.algHom_ext fun i ↦ by simp [coordAlgHom_X]

private lemma coordAlgHom_comp [Fintype τ] [Fintype υ] (g : (υ → K) →ₗ[K] (τ → K))
    (f : (τ → K) →ₗ[K] (σ → K)) : (coordAlgHom g).comp (coordAlgHom f) = coordAlgHom (f.comp g) :=
  MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, coordAlgHom_X, coordAlgHom_linearPoly]; rfl

private lemma toLinearMap_comp_symm {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) :
    e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
  LinearMap.ext fun w ↦ e.apply_symm_apply w

private lemma toLinearMap_symm_comp {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) :
    e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
  LinearMap.ext fun v ↦ e.symm_apply_apply v

end CoordAlgHomHelpers

section SemiringChange
variable [CommSemiring K] [Fintype σ] [Fintype τ] [Fintype υ]

/-- The `K`-algebra equivalence induced by `e : (σ → K) ≃ₗ[K] (τ → K)`, satisfying
`eval (e v) (coordAlgEquiv e p) = eval v p`. -/
noncomputable def coordAlgEquiv (e : (σ → K) ≃ₗ[K] (τ → K)) :
    MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K :=
  AlgEquiv.ofAlgHom (coordAlgHom e.symm.toLinearMap) (coordAlgHom e.toLinearMap)
    (by rw [coordAlgHom_comp, toLinearMap_comp_symm e, coordAlgHom_id])
    (by rw [coordAlgHom_comp, toLinearMap_symm_comp e, coordAlgHom_id])

@[simp, grind =] theorem coordAlgEquiv_X (e : (σ → K) ≃ₗ[K] (τ → K)) (i : σ) :
    coordAlgEquiv e (X i) = linearPoly ((LinearMap.proj (R := K) i).comp e.symm.toLinearMap) :=
  coordAlgHom_X e.symm.toLinearMap i

@[simp, grind =] theorem coordAlgEquiv_symm (e : (σ → K) ≃ₗ[K] (τ → K)) :
    (coordAlgEquiv e).symm = coordAlgEquiv e.symm := by rfl

@[simp, grind =] theorem coordAlgEquiv_refl :
    coordAlgEquiv (LinearEquiv.refl K (σ → K)) = AlgEquiv.refl :=
  AlgEquiv.ext fun p ↦ by
    change coordAlgHom LinearMap.id p = p; rw [coordAlgHom_id, AlgHom.id_apply]

/-- `coordAlgEquiv` is covariant with respect to composition of linear equivalences. -/
theorem coordAlgEquiv_trans (e₁ : (σ → K) ≃ₗ[K] (τ → K)) (e₂ : (τ → K) ≃ₗ[K] (υ → K)) :
    coordAlgEquiv (e₁.trans e₂) = (coordAlgEquiv e₁).trans (coordAlgEquiv e₂) :=
  AlgEquiv.ext fun p ↦ by
    change coordAlgHom (e₁.trans e₂).symm.toLinearMap p =
      coordAlgHom e₂.symm.toLinearMap (coordAlgHom e₁.symm.toLinearMap p)
    rw [← AlgHom.comp_apply, coordAlgHom_comp]; rfl

@[simp, grind =] theorem eval_coordAlgEquiv_apply (e : (σ → K) ≃ₗ[K] (τ → K)) (w : τ → K)
    (p : MvPolynomial σ K) :
    MvPolynomial.eval w (coordAlgEquiv e p) = MvPolynomial.eval (e.symm w) p :=
  eval_coordAlgHom e.symm.toLinearMap w p

/-- Evaluation equivariance at `e v`: `eval (e v) (coordAlgEquiv e p) = eval v p`. -/
theorem eval_coordAlgEquiv (e : (σ → K) ≃ₗ[K] (τ → K)) (v : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (e v) (coordAlgEquiv e p) = MvPolynomial.eval v p := by
  rw [eval_coordAlgEquiv_apply, e.symm_apply_apply]

@[simp, grind =] theorem coordAlgEquiv_linearPoly (e : (σ → K) ≃ₗ[K] (τ → K))
    (α : Module.Dual K (σ → K)) :
    coordAlgEquiv e (linearPoly α) = linearPoly (α.comp e.symm.toLinearMap) :=
  coordAlgHom_linearPoly e.symm.toLinearMap α

/-- `coordAlgEquiv e` preserves homogeneity of every degree `d`. -/
theorem coordAlgEquiv_isHomogeneous (e : (σ → K) ≃ₗ[K] (τ → K)) {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (coordAlgEquiv e p).IsHomogeneous d := by
  change (MvPolynomial.aeval
    (fun i ↦ linearPoly ((LinearMap.proj (R := K) i).comp e.symm.toLinearMap)) p).IsHomogeneous d
  simpa only [one_mul] using
    hp.aeval (fun i ↦ linearPoly ((LinearMap.proj (R := K) i).comp e.symm.toLinearMap))
      (fun i ↦ isHomogeneous_linearPoly _)

/-- `coordAlgEquiv e` preserves and reflects homogeneity of degree `d`. -/
theorem coordAlgEquiv_isHomogeneous_iff (e : (σ → K) ≃ₗ[K] (τ → K)) {p : MvPolynomial σ K}
    {d : ℕ} : (coordAlgEquiv e p).IsHomogeneous d ↔ p.IsHomogeneous d :=
  ⟨fun h ↦ by simpa [← coordAlgEquiv_symm] using coordAlgEquiv_isHomogeneous e.symm h,
    coordAlgEquiv_isHomogeneous e⟩

/-- Pushforward (conjugation) of a `K`-derivation along `coordAlgEquiv e`. -/
noncomputable def transportDeriv (e : (σ → K) ≃ₗ[K] (τ → K))
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Derivation K (MvPolynomial τ K) (MvPolynomial τ K) where
  toLinearMap :=
    ((coordAlgEquiv e).toLinearMap.comp θ.toLinearMap).comp (coordAlgEquiv e.symm).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change coordAlgEquiv e (θ (coordAlgEquiv e.symm (a * b))) =
      a • coordAlgEquiv e (θ (coordAlgEquiv e.symm b)) +
        b • coordAlgEquiv e (θ (coordAlgEquiv e.symm a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      ← coordAlgEquiv_symm e, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul,
      smul_eq_mul]

@[simp, grind =] theorem transportDeriv_apply (e : (σ → K) ≃ₗ[K] (τ → K))
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (q : MvPolynomial τ K) :
    transportDeriv e θ q = coordAlgEquiv e (θ (coordAlgEquiv e.symm q)) := by rfl

/-- Naturality of `transportDeriv` with respect to `coordAlgEquiv`. -/
theorem transportDeriv_apply_coordAlgEquiv (e : (σ → K) ≃ₗ[K] (τ → K))
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    transportDeriv e θ (coordAlgEquiv e p) = coordAlgEquiv e (θ p) := by
  rw [transportDeriv_apply, ← coordAlgEquiv_symm, AlgEquiv.symm_apply_apply]

@[simp, grind =] theorem transportDeriv_zero (e : (σ → K) ≃ₗ[K] (τ → K)) :
    transportDeriv e (0 : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) = 0 := by ext q; simp

@[simp, grind =] theorem transportDeriv_add (e : (σ → K) ≃ₗ[K] (τ → K))
    (θ₁ θ₂ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    transportDeriv e (θ₁ + θ₂) = transportDeriv e θ₁ + transportDeriv e θ₂ := by
  ext q; simp [map_add]

@[simp, grind =] theorem transportDeriv_smul (e : (σ → K) ≃ₗ[K] (τ → K)) (p : MvPolynomial σ K)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    transportDeriv e (p • θ) = coordAlgEquiv e p • transportDeriv e θ := by ext q; simp [map_mul]

@[simp, grind =] theorem transportDeriv_refl
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    transportDeriv (LinearEquiv.refl K (σ → K)) θ = θ := by ext q; simp

/-- `transportDeriv` is covariant with respect to composition of linear equivalences. -/
theorem transportDeriv_trans (e₁ : (σ → K) ≃ₗ[K] (τ → K)) (e₂ : (τ → K) ≃ₗ[K] (υ → K))
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    transportDeriv (e₁.trans e₂) θ = transportDeriv e₂ (transportDeriv e₁ θ) := by
  ext q; have hsymm : (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl
  simp only [transportDeriv_apply, coordAlgEquiv_trans, hsymm, AlgEquiv.trans_apply]

@[simp, grind =] theorem transportDeriv_symm (e : (σ → K) ≃ₗ[K] (τ → K))
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    transportDeriv e.symm (transportDeriv e θ) = θ := by
  rw [← transportDeriv_trans, LinearEquiv.self_trans_symm, transportDeriv_refl]

/-- `transportDeriv e` preserves and reflects homogeneous derivations of degree `d`. -/
theorem isHomogeneousDeriv_transportDeriv (e : (σ → K) ≃ₗ[K] (τ → K))
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ} :
    IsHomogeneousDeriv (transportDeriv e θ) d ↔ IsHomogeneousDeriv θ d := by
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hback : IsHomogeneousDeriv (transportDeriv e.symm (transportDeriv e θ)) d := fun j ↦ by
      rw [transportDeriv_apply, coordAlgEquiv_X]
      exact coordAlgEquiv_isHomogeneous e.symm (isHomogeneousDeriv_apply_linearPoly h _)
    rw [transportDeriv_symm] at hback; exact hback i
  · rw [transportDeriv_apply, coordAlgEquiv_X]
    exact coordAlgEquiv_isHomogeneous e (isHomogeneousDeriv_apply_linearPoly h _)

end SemiringChange

section RingChange
variable [CommRing K] [Fintype σ] [DecidableEq σ]

/-- Under `e : (σ → K) ≃ₗ[K] (σ → K)`, the Saito matrix transforms by left multiplication by the
constant matrix `LinearMap.toMatrix' e.toLinearMap`. -/
theorem saitoMatrix_transportDeriv (e : (σ → K) ≃ₗ[K] (σ → K))
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    saitoMatrix (fun j ↦ transportDeriv e (θ j)) =
      (LinearMap.toMatrix' e.toLinearMap).map C * (saitoMatrix θ).map (coordAlgEquiv e) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [saitoMatrix_apply, transportDeriv_apply, coordAlgEquiv_X, deriv_apply_linearPoly,
    Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, saitoMatrix_apply, map_mul, LinearMap.toMatrix'_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_symm, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    MvPolynomial.algebraMap_eq]; rfl

/-- The Saito determinant transforms under `e : (σ → K) ≃ₗ[K] (σ → K)` by `C (det e)`. -/
theorem det_saitoMatrix_transportDeriv (e : (σ → K) ≃ₗ[K] (σ → K))
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    (saitoMatrix (fun j ↦ transportDeriv e (θ j))).det =
      C (LinearMap.toMatrix' e.toLinearMap).det * coordAlgEquiv e (saitoMatrix θ).det := by
  rw [saitoMatrix_transportDeriv, Matrix.det_mul]
  congr 1
  · exact (RingHom.map_det (C : K →+* MvPolynomial σ K) (LinearMap.toMatrix' e.toLinearMap)).symm
  · exact (AlgEquiv.map_det (coordAlgEquiv e) (saitoMatrix θ)).symm

/-- The Saito determinant of transported derivations is associated to the transported Saito
determinant, with unit factor `C (det e)`. -/
theorem associated_det_saitoMatrix_transportDeriv (e : (σ → K) ≃ₗ[K] (σ → K))
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Associated (saitoMatrix (fun j ↦ transportDeriv e (θ j))).det
      (coordAlgEquiv e (saitoMatrix θ).det) := by
  rw [det_saitoMatrix_transportDeriv, mul_comm]
  have hmul : (LinearMap.toMatrix' e.toLinearMap).det *
      (LinearMap.toMatrix' e.symm.toLinearMap).det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp, toLinearMap_comp_symm e,
      LinearMap.toMatrix'_id, Matrix.det_one]
  exact associated_mul_unit_left _ _ ((isUnit_iff_exists_inv.mpr ⟨_, hmul⟩).map C)

end RingChange

section FieldChange
variable [Field K] [Fintype σ] [Fintype τ]

/-- Divisibility invariance of a single linear polynomial under `transportDeriv e`. -/
theorem dvd_transportDeriv_linearPoly_iff (e : (σ → K) ≃ₗ[K] (τ → K))
    (α : Module.Dual K (σ → K)) (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    linearPoly (α.comp e.symm.toLinearMap) ∣
        transportDeriv e θ (linearPoly (α.comp e.symm.toLinearMap)) ↔
      linearPoly α ∣ θ (linearPoly α) := by
  rw [← coordAlgEquiv_linearPoly e α, transportDeriv_apply_coordAlgEquiv]
  exact map_dvd_iff (coordAlgEquiv e)

/-- Membership in `logDerSubmodule` is invariant under coordinate change for any target `B`
representing the dual image of `A`. -/
theorem mem_logDerSubmodule_transportDeriv_iff_of_mem_iff (e : (σ → K) ≃ₗ[K] (τ → K))
    {A : Finset (ℙ K (Module.Dual K (σ → K)))} {B : Finset (ℙ K (Module.Dual K (τ → K)))}
    (hB : ∀ H' : ℙ K (Module.Dual K (τ → K)), H' ∈ B ↔
      ∃ H ∈ A, Projectivization.map e.symm.dualMap.toLinearMap e.symm.dualMap.injective H = H')
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    transportDeriv e θ ∈ logDerSubmodule B ↔ θ ∈ logDerSubmodule A := by
  have hmk_eq (H : ℙ K (Module.Dual K (σ → K))) : ∃ hne : H.rep.comp e.symm.toLinearMap ≠ 0,
      Projectivization.mk K (H.rep.comp e.symm.toLinearMap) hne =
        Projectivization.map e.symm.dualMap.toLinearMap e.symm.dualMap.injective H := by
    refine ⟨(LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr H.rep_ne_zero, ?_⟩
    conv_rhs => rw [← H.mk_rep]
    rw [Projectivization.map_mk]; rfl
  simp only [mem_logDerSubmodule_iff]
  refine ⟨fun h H hH ↦ ?_, fun h H' hH'B ↦ ?_⟩
  · obtain ⟨hne, hmk⟩ := hmk_eq H
    exact (dvd_transportDeriv_linearPoly_iff e H.rep θ).mp
      ((dvd_deriv_linearPoly_iff_of_mk_eq hne hmk _).mpr (h _ ((hB _).mpr ⟨H, hH, rfl⟩)))
  · obtain ⟨H, hH, rfl⟩ := (hB H').mp hH'B; obtain ⟨hne, hmk⟩ := hmk_eq H
    exact (dvd_deriv_linearPoly_iff_of_mk_eq hne hmk _).mp
      ((dvd_transportDeriv_linearPoly_iff e H.rep θ).mpr (h H hH))

/-- Membership in `logDerSubmodule` is invariant under coordinate change acting on `A` by
`Finset.map` along the dual projective map. -/
theorem mem_logDerSubmodule_transportDeriv_iff (e : (σ → K) ≃ₗ[K] (τ → K))
    {A : Finset (ℙ K (Module.Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    transportDeriv e θ ∈ logDerSubmodule (A.map
      ⟨Projectivization.map e.symm.dualMap.toLinearMap e.symm.dualMap.injective,
        Projectivization.map_injective e.symm.dualMap.toLinearMap e.symm.dualMap.injective⟩) ↔
      θ ∈ logDerSubmodule A :=
  mem_logDerSubmodule_transportDeriv_iff_of_mem_iff e fun H' ↦ by simp [Finset.mem_map]

end FieldChange
end ChangeOfVariables

/-! ### Non-vacuity and active witnesses on `Fin 2 → K` -/

section Witnesses
variable {K : Type*} [Field K]

private lemma projZero_ne_zero :
    (LinearMap.proj (R := K) (0 : Fin 2) : Module.Dual K (Fin 2 → K)) ≠ 0 := by
  intro h; have h0 := DFunLike.congr_fun h (Pi.single 0 (1 : K)); simp [Pi.single_eq_same] at h0

/-- Over any field `K`, for `{x₀ = 0}` in `Fin 2 → K`, `eulerDeriv` lies in `logDerSubmodule`
whereas `∂/∂X₀` does not. -/
theorem exists_mem_and_notMem_logDerSubmodule :
    ∃ A : Finset (ℙ K (Module.Dual K (Fin 2 → K))), A.card = 1 ∧
      eulerDeriv K (Fin 2) ∈ logDerSubmodule A ∧ pderiv (0 : Fin 2) ∉ logDerSubmodule A := by
  let H₀ := Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) projZero_ne_zero
  refine ⟨{H₀}, Finset.card_singleton H₀, eulerDeriv_mem_logDerSubmodule {H₀}, fun hmem ↦ ?_⟩
  have hdvd := (dvd_deriv_linearPoly_iff_of_mk_eq projZero_ne_zero rfl (pderiv 0)).mpr
    ((mem_logDerSubmodule_iff.mp hmem) H₀ (Finset.mem_singleton_self H₀))
  rw [linearPoly_proj, MvPolynomial.pderiv_X_self] at hdvd
  exact (irreducible_linearPoly (K := K) projZero_ne_zero).not_isUnit
    (by simpa using isUnit_of_dvd_one hdvd)

/-- Over any field `K`, `(eulerDeriv, ∂/∂X₁)` lies in `logDerSubmodule {x₀ = 0}` and has Saito
determinant `X 0 ≠ 0`. -/
theorem exists_logDerSubmodule_det_saitoMatrix_ne_zero :
    ∃ (A : Finset (ℙ K (Module.Dual K (Fin 2 → K))))
      (θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)),
      A.card = 1 ∧ (∀ j, θ j ∈ logDerSubmodule A) ∧
        (saitoMatrix θ).det = X 0 ∧ (saitoMatrix θ).det ≠ 0 := by
  let H₀ := Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) projZero_ne_zero
  let θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    fun j ↦ if j = 0 then eulerDeriv K (Fin 2) else pderiv (1 : Fin 2)
  have hmem : ∀ j : Fin 2, θ j ∈ logDerSubmodule {H₀} := by
    intro j; fin_cases j
    · simp [θ]
    · rw [mem_logDerSubmodule_iff]; intro H hH
      rw [Finset.mem_singleton.mp hH, ← dvd_deriv_linearPoly_iff_of_mk_eq projZero_ne_zero rfl]
      change linearPoly (LinearMap.proj (R := K) (0 : Fin 2)) ∣
        pderiv (1 : Fin 2) (linearPoly (LinearMap.proj (R := K) (0 : Fin 2)))
      rw [linearPoly_proj, MvPolynomial.pderiv_X_of_ne (by decide)]; exact dvd_zero _
  have hdet : (saitoMatrix θ).det = X 0 := by
    rw [Matrix.det_fin_two]; simp [saitoMatrix_apply, θ, Pi.single_eq_of_ne]
  exact ⟨{H₀}, θ, Finset.card_singleton H₀, hmem, hdet, hdet ▸ MvPolynomial.X_ne_zero 0⟩

end Witnesses

end HyperplaneArrangement
