module

public import TauCeti.Algebra.Module.LocalizedModule.Map
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Borel Hyperplane Localization and Localized-Module Injectivity

This module develops the commutative-algebraic and module-localization foundations of Borel
localization at maximal hyperplane subgroups of elementary abelian groups and tori:

1. **Proportionality of Linear Functionals and Dual Subspace Separation**:
   Scalar proportionality of linear functionals with nested kernels over a field
   (`LinearMap.exists_smul_eq_of_ker_le`, `LinearMap.ker_le_ker_iff_eq_of_ne_zero`), dual
   separation of points and arbitrary subspaces of a vector space
   (`Submodule.exists_dual_le_ker_and_apply_eq_one_of_notMem`,
   `Submodule.exists_dual_le_ker_and_not_le_ker_of_not_le`), and standard-basis detection on
   finite products (`LinearMap.exists_apply_finsupp_single_ne_zero`).
2. **Homogeneous Linear Forms and Principal Hyperplane Prime Ideals**:
   Decidability-free homogeneous linear polynomials `MvPolynomial.hyperplaneLinearForm` associated
   to linear functionals `(ι → R) →ₗ[R] R`, evaluation compatibility
   (`MvPolynomial.eval_hyperplaneLinearForm`), and
   primality of the principal hyperplane ideal `MvPolynomial.hyperplaneIdeal` over a field
   (`MvPolynomial.hyperplaneIdeal_isPrime`).
3. **Hyperplane Complements, Subspace Annihilator Ideals, and Associated Subgroup Families**:
   Prime-complement multiplicative submonoids (`MvPolynomial.hyperplaneComplSet`,
   `MvPolynomial.hyperplaneComplSubmonoid`), linear annihilator ideals of submodules
   (`MvPolynomial.subspaceAnnihilatorIdeal`), equality with the hyperplane ideal on kernels
   (`MvPolynomial.subspaceAnnihilatorIdeal_ker_eq_hyperplaneIdeal`), and the exact characterization
   and non-vacuity witnesses for the associated subgroup family
   (`MvPolynomial.associatedSubgroupFamily`, `MvPolynomial.mem_associatedSubgroupFamily_iff_not_le`,
   `MvPolynomial.ker_mem_associatedSubgroupFamily_iff_ne`,
   `MvPolynomial.exists_mem_associatedSubgroupFamily`,
   `MvPolynomial.exists_notMem_associatedSubgroupFamily`).
4. **Borel Localization Injectivity and Finite-Product Vanishing**:
   Injectivity criteria on `S`-torsion-free elements, global injectivity under `IsSMulRegular`,
   uniqueness and isomorphism comparison for `IsLocalizedModule.map`, finite-product vanishing for
   commutative `R`-algebra homomorphisms (`IsLocalizedModule.eq_zero_of_map_injective`,
   `IsLocalizedModule.prod_eq_zero_of_map_injective`,
   `IsLocalizedModule.prod_eq_zero_of_linearEquiv`), and concrete specializations to
   `MvPolynomial.hyperplaneComplSubmonoid` over `MvPolynomial ι F`.

## Main declarations

- `LinearMap.exists_smul_eq_of_ker_le`, `LinearMap.ker_le_ker_iff_eq_of_ne_zero`: scalar
  proportionality and kernel equality for nonzero linear functionals over a field.
- `Submodule.exists_dual_le_ker_and_apply_eq_one_of_notMem`,
  `Submodule.exists_dual_le_ker_and_not_le_ker_of_not_le`: dual functionals separating a point or a
  subspace from a subspace in an arbitrary vector space over a field.
- `LinearMap.exists_apply_finsupp_single_ne_zero`: detection of nonzero linear functionals on
  `ι → R` via `Finsupp.single i 1` without decidable equality on `ι`.
- `MvPolynomial.hyperplaneLinearForm`, `MvPolynomial.hyperplaneIdeal`,
  `MvPolynomial.hyperplaneIdeal_isPrime`:
  homogeneous linear polynomials, principal hyperplane ideals, and their primality over a field.
- `MvPolynomial.hyperplaneComplSet`, `MvPolynomial.hyperplaneComplSubmonoid`,
  `MvPolynomial.subspaceAnnihilatorIdeal`, `MvPolynomial.associatedSubgroupFamily`: hyperplane
  complement submonoids, subspace annihilator ideals, and associated subgroup families.
- `IsLocalizedModule.exists_smul_eq_zero_of_map_injective`,
  `IsLocalizedModule.eq_zero_of_map_injective`,
  `IsLocalizedModule.map_eq_of_comm`, `IsLocalizedModule.map_bijective_of_linearEquiv`,
  `IsLocalizedModule.map_injective_of_linearEquiv`,
  `IsLocalizedModule.eq_zero_of_linearEquiv_of_map_eq_zero`,
  `IsLocalizedModule.injective_of_linearEquiv`,
  `IsLocalizedModule.prod_eq_zero_of_map_injective`,
  `IsLocalizedModule.prod_eq_zero_of_pullback_eq_zero`,
  `IsLocalizedModule.prod_eq_zero_of_linearEquiv`: general Borel localization injectivity and
  finite-product vanishing under `IsLocalizedModule`.
- `MvPolynomial.isSMulRegular_of_mem_hyperplaneComplSubmonoid`,
  `MvPolynomial.injective_of_hyperplaneComplSubmonoid_map_injective`,
  `MvPolynomial.prod_eq_zero_of_hyperplaneComplSubmonoid_map_injective`,
  `MvPolynomial.injective_mvPolynomial_of_hyperplaneComplSubmonoid_map_injective`,
  `MvPolynomial.prod_eq_zero_mvPolynomial_of_hyperplaneComplSubmonoid_map_injective`: hyperplane
  complement Borel localization injectivity and finite-product vanishing over `MvPolynomial ι F`.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

/-! ### Proportionality of linear functionals and dual subspace separation -/

namespace LinearMap

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If two linear functionals `φ, ψ : V →ₗ[F] F` on a vector space over a field `F` satisfy
`φ ≠ 0` and `LinearMap.ker φ ≤ LinearMap.ker ψ`, then `ψ = c • φ` for some scalar `c : F`. -/
theorem exists_smul_eq_of_ker_le {φ ψ : V →ₗ[F] F} (hφ : φ ≠ 0)
    (hle : LinearMap.ker φ ≤ LinearMap.ker ψ) :
    ∃ c : F, ψ = c • φ := by
  have hne : ∃ v : V, φ v ≠ 0 := by
    by_contra! h0
    exact hφ (LinearMap.ext h0)
  rcases hne with ⟨v₀, hv₀⟩
  refine ⟨ψ v₀ * (φ v₀)⁻¹, LinearMap.ext fun x ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  have hx : x - (φ x * (φ v₀)⁻¹) • v₀ ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀,
      mul_one, sub_self]
  have hψx := LinearMap.mem_ker.mp (hle hx)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hψx
  rw [hψx]
  ring

/-- For nonzero linear functionals `φ_H, φ_K : V →ₗ[F] F` on a vector space over a field `F`,
`LinearMap.ker φ_H ≤ LinearMap.ker φ_K` holds if and only if
`LinearMap.ker φ_H = LinearMap.ker φ_K`. -/
theorem ker_le_ker_iff_eq_of_ne_zero {φ_H φ_K : V →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (hφ_K : φ_K ≠ 0) :
    LinearMap.ker φ_H ≤ LinearMap.ker φ_K ↔ LinearMap.ker φ_H = LinearMap.ker φ_K := by
  refine ⟨fun hle ↦ le_antisymm hle ?_, le_of_eq⟩
  rcases exists_smul_eq_of_ker_le hφ_H hle with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    rintro rfl
    exact hφ_K (zero_smul F φ_H)
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hx
  exact LinearMap.mem_ker.mpr (hx.resolve_left hc)

end Field

section FinsuppSingle

variable {ι R : Type*} [Finite ι] [Semiring R]

/-- Every nonzero `R`-linear functional `φ : (ι → R) →ₗ[R] R` on a finite product over a semiring
`R` takes a nonzero value at some standard basis vector `Finsupp.single i 1`. -/
theorem exists_apply_finsupp_single_ne_zero {φ : (ι → R) →ₗ[R] R} (hφ : φ ≠ 0) :
    ∃ i : ι, φ (Finsupp.single i 1) ≠ 0 := by
  cases nonempty_fintype ι
  classical
  by_contra! hall
  refine hφ (LinearMap.ext fun x ↦ ?_)
  have hx : x = ∑ i : ι, x i • (Finsupp.single i 1 : ι → R) := by
    ext j
    simp [Finsupp.single_apply]
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hall i, smul_zero]

end FinsuppSingle

end LinearMap

namespace Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If `K` is a subspace of an `F`-vector space `V` over a field `F` and `x ∉ K`, then there
exists a linear functional `ψ : V →ₗ[F] F` vanishing on `K` (`K ≤ LinearMap.ker ψ`) with
`ψ x = 1`. -/
theorem exists_dual_le_ker_and_apply_eq_one_of_notMem {K : Submodule F V} {x : V}
    (hx : x ∉ K) :
    ∃ ψ : V →ₗ[F] F, K ≤ LinearMap.ker ψ ∧ ψ x = 1 := by
  obtain ⟨ψ₀, hψ₀x, hψ₀K⟩ := K.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(ψ₀ x)⁻¹ • ψ₀, fun y hy ↦ ?_, ?_⟩
  · have hy0 : ψ₀ y = 0 := (Submodule.mem_bot F).mp (hψ₀K ▸ Submodule.mem_map_of_mem hy)
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, hy0, smul_zero]
  · simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψ₀x]

/-- If `H` and `K` are subspaces of an `F`-vector space `V` over a field `F` with `¬ (H ≤ K)`,
then there exists a linear functional `ψ : V →ₗ[F] F` vanishing on `K` (`K ≤ LinearMap.ker ψ`)
that does not vanish on all of `H` (`¬ (H ≤ LinearMap.ker ψ)`). -/
theorem exists_dual_le_ker_and_not_le_ker_of_not_le {H K : Submodule F V}
    (hnot : ¬ (H ≤ K)) :
    ∃ ψ : V →ₗ[F] F, K ≤ LinearMap.ker ψ ∧ ¬ (H ≤ LinearMap.ker ψ) := by
  rw [not_le_iff_exists_mem_notMem] at hnot
  rcases hnot with ⟨x, hxH, hxK⟩
  obtain ⟨ψ, hψK, hψx⟩ := exists_dual_le_ker_and_apply_eq_one_of_notMem hxK
  exact ⟨ψ, hψK, fun hle ↦ one_ne_zero (hψx ▸ LinearMap.mem_ker.mp (hle hxH))⟩

end Submodule

/-! ### Homogeneous linear forms and principal hyperplane ideals in `MvPolynomial` -/

namespace MvPolynomial

section LinearFormSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The homogeneous linear polynomial `∑ i, C (φ (Finsupp.single i 1)) * X i` in
`MvPolynomial ι R` representing an `R`-linear functional `φ : (ι → R) →ₗ[R] R` on a finite
product over a commutative semiring `R`. -/
noncomputable def hyperplaneLinearForm (φ : (ι → R) →ₗ[R] R) : MvPolynomial ι R :=
  ∑ i : ι, C (φ (Finsupp.single i 1)) * X i

/-- Unfolding identity for `MvPolynomial.hyperplaneLinearForm`. -/
theorem hyperplaneLinearForm_def (φ : (ι → R) →ₗ[R] R) :
    hyperplaneLinearForm φ = ∑ i : ι, C (φ (Finsupp.single i 1)) * X i := by
  rfl

/-- The homogeneous linear polynomial of the zero functional is `0`. -/
@[simp, grind =]
theorem hyperplaneLinearForm_zero : hyperplaneLinearForm (0 : (ι → R) →ₗ[R] R) = 0 := by
  simp [hyperplaneLinearForm]

/-- `MvPolynomial.hyperplaneLinearForm` preserves addition of `R`-linear functionals. -/
theorem hyperplaneLinearForm_add (φ ψ : (ι → R) →ₗ[R] R) :
    hyperplaneLinearForm (φ + ψ) = hyperplaneLinearForm φ + hyperplaneLinearForm ψ := by
  simp only [hyperplaneLinearForm, LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `MvPolynomial.hyperplaneLinearForm` commutes with scalar multiplication by `c : R`. -/
theorem hyperplaneLinearForm_smul (c : R) (φ : (ι → R) →ₗ[R] R) :
    hyperplaneLinearForm (c • φ) = c • hyperplaneLinearForm φ := by
  rw [hyperplaneLinearForm, hyperplaneLinearForm, smul_eq_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- Evaluating `MvPolynomial.hyperplaneLinearForm φ` at any tuple `x : ι → R` recovers `φ x`. -/
@[simp, grind =]
theorem eval_hyperplaneLinearForm (φ : (ι → R) →ₗ[R] R) (x : ι → R) :
    eval x (hyperplaneLinearForm φ) = φ x := by
  classical
  have hx : x = ∑ i : ι, x i • (Finsupp.single i 1 : ι → R) := by
    ext j
    simp [Finsupp.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [hyperplaneLinearForm, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul,
    mul_comm]

/-- Evaluating `MvPolynomial.hyperplaneLinearForm φ` in a commutative `R`-algebra `A` along
`g : ι → A`
computes the weighted sum `∑ i, algebraMap R A (φ (Finsupp.single i 1)) * g i`. -/
theorem aeval_hyperplaneLinearForm {A : Type*} [CommSemiring A] [Algebra R A]
    (g : ι → A) (φ : (ι → R) →ₗ[R] R) :
    aeval g (hyperplaneLinearForm φ) = ∑ i : ι, algebraMap R A (φ (Finsupp.single i 1)) * g i := by
  simp [hyperplaneLinearForm]

/-- The principal hyperplane ideal `Ideal.span {hyperplaneLinearForm φ}` in `MvPolynomial ι R` cut
out by an
`R`-linear functional `φ : (ι → R) →ₗ[R] R`. -/
noncomputable def hyperplaneIdeal (φ : (ι → R) →ₗ[R] R) : Ideal (MvPolynomial ι R) :=
  Ideal.span {hyperplaneLinearForm φ}

/-- Unfolding identity for `MvPolynomial.hyperplaneIdeal`. -/
theorem hyperplaneIdeal_def (φ : (ι → R) →ₗ[R] R) :
    hyperplaneIdeal φ = Ideal.span {hyperplaneLinearForm φ} := by
  rfl

/-- The hyperplane ideal of the zero functional is the bottom ideal `⊥`. -/
@[simp, grind =]
theorem hyperplaneIdeal_zero : hyperplaneIdeal (0 : (ι → R) →ₗ[R] R) = ⊥ := by
  simp [hyperplaneIdeal]

/-- The linear polynomial `MvPolynomial.hyperplaneLinearForm φ` belongs to
`MvPolynomial.hyperplaneIdeal φ`. -/
theorem hyperplaneLinearForm_mem_hyperplaneIdeal (φ : (ι → R) →ₗ[R] R) :
    hyperplaneLinearForm φ ∈ hyperplaneIdeal φ :=
  Ideal.subset_span (Set.mem_singleton _)

/-- A polynomial `f` belongs to `MvPolynomial.hyperplaneIdeal φ` if and only if
`MvPolynomial.hyperplaneLinearForm φ` divides `f`. -/
@[simp, grind =]
theorem mem_hyperplaneIdeal_iff (φ : (ι → R) →ₗ[R] R) (f : MvPolynomial ι R) :
    f ∈ hyperplaneIdeal φ ↔ hyperplaneLinearForm φ ∣ f :=
  Ideal.mem_span_singleton

/-- Every polynomial `f ∈ MvPolynomial.hyperplaneIdeal φ` vanishes at every point
`x ∈ LinearMap.ker φ`. -/
theorem eval_eq_zero_of_mem_hyperplaneIdeal {φ : (ι → R) →ₗ[R] R} {f : MvPolynomial ι R}
    (hf : f ∈ hyperplaneIdeal φ) {x : ι → R} (hx : x ∈ LinearMap.ker φ) :
    eval x f = 0 := by
  rcases (mem_hyperplaneIdeal_iff φ f).mp hf with ⟨q, rfl⟩
  rw [map_mul, eval_hyperplaneLinearForm, LinearMap.mem_ker.mp hx, zero_mul]

end LinearFormSemiring

section LinearFormRing

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- `MvPolynomial.hyperplaneLinearForm` commutes with negation of `R`-linear functionals. -/
theorem hyperplaneLinearForm_neg (φ : (ι → R) →ₗ[R] R) :
    hyperplaneLinearForm (-φ) = -hyperplaneLinearForm φ := by
  simp only [hyperplaneLinearForm, LinearMap.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

/-- `MvPolynomial.hyperplaneLinearForm` preserves subtraction of `R`-linear functionals. -/
theorem hyperplaneLinearForm_sub (φ ψ : (ι → R) →ₗ[R] R) :
    hyperplaneLinearForm (φ - ψ) = hyperplaneLinearForm φ - hyperplaneLinearForm ψ := by
  rw [sub_eq_add_neg, hyperplaneLinearForm_add, hyperplaneLinearForm_neg, ← sub_eq_add_neg]

end LinearFormRing

/-! ### Hyperplane complements, subspace annihilator ideals, and associated subgroup families -/

section AnnihilatorSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The complement `(hyperplaneIdeal φ_H)ᶜ` in `MvPolynomial ι R` of the principal hyperplane
ideal at `φ_H : (ι → R) →ₗ[R] R`. -/
noncomputable def hyperplaneComplSet (φ_H : (ι → R) →ₗ[R] R) : Set (MvPolynomial ι R) :=
  (hyperplaneIdeal φ_H : Set (MvPolynomial ι R))ᶜ

/-- Unfolding identity for `MvPolynomial.hyperplaneComplSet`. -/
theorem hyperplaneComplSet_def (φ_H : (ι → R) →ₗ[R] R) :
    hyperplaneComplSet φ_H = (hyperplaneIdeal φ_H : Set (MvPolynomial ι R))ᶜ := by
  rfl

/-- Membership characterization for `MvPolynomial.hyperplaneComplSet`. -/
@[simp, grind =]
theorem mem_hyperplaneComplSet_iff (φ_H : (ι → R) →ₗ[R] R) (f : MvPolynomial ι R) :
    f ∈ hyperplaneComplSet φ_H ↔ f ∉ hyperplaneIdeal φ_H :=
  Iff.rfl

/-- For an `R`-submodule `K ≤ (ι → R)`, the linear annihilator ideal in `MvPolynomial ι R`
generated by all homogeneous linear forms `MvPolynomial.hyperplaneLinearForm ψ` attached to
`R`-linear
functionals `ψ : (ι → R) →ₗ[R] R` vanishing on `K` (`K ≤ LinearMap.ker ψ`). -/
noncomputable def subspaceAnnihilatorIdeal (K : Submodule R (ι → R)) :
    Ideal (MvPolynomial ι R) :=
  Ideal.span {f : MvPolynomial ι R | ∃ ψ : (ι → R) →ₗ[R] R,
    K ≤ LinearMap.ker ψ ∧ f = hyperplaneLinearForm ψ}

/-- Unfolding identity for `MvPolynomial.subspaceAnnihilatorIdeal`. -/
theorem subspaceAnnihilatorIdeal_def (K : Submodule R (ι → R)) :
    subspaceAnnihilatorIdeal K =
      Ideal.span {f : MvPolynomial ι R | ∃ ψ : (ι → R) →ₗ[R] R,
        K ≤ LinearMap.ker ψ ∧ f = hyperplaneLinearForm ψ} := by
  rfl

/-- The linear annihilator ideal of the full module `⊤` is the bottom ideal `⊥`. -/
@[simp, grind =]
theorem subspaceAnnihilatorIdeal_top :
    subspaceAnnihilatorIdeal (⊤ : Submodule R (ι → R)) = ⊥ := by
  rw [eq_bot_iff, subspaceAnnihilatorIdeal_def, Ideal.span_le]
  rintro f ⟨ψ, htop, rfl⟩
  have hψ : ψ = 0 := LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (htop Submodule.mem_top)
  simp [hψ]

/-- The linear annihilator ideal of the zero submodule `⊥` is generated by all homogeneous linear
forms `MvPolynomial.hyperplaneLinearForm ψ`. -/
theorem subspaceAnnihilatorIdeal_bot :
    subspaceAnnihilatorIdeal (⊥ : Submodule R (ι → R)) =
      Ideal.span (Set.range (hyperplaneLinearForm (ι := ι) (R := R))) := by
  rw [subspaceAnnihilatorIdeal_def]
  congr 1
  ext f
  simp [eq_comm]

/-- Whenever an `R`-linear functional `ψ : (ι → R) →ₗ[R] R` vanishes on `K`, its homogeneous
linear polynomial `MvPolynomial.hyperplaneLinearForm ψ` belongs to
`MvPolynomial.subspaceAnnihilatorIdeal K`. -/
theorem hyperplaneLinearForm_mem_subspaceAnnihilatorIdeal {K : Submodule R (ι → R)}
    {ψ : (ι → R) →ₗ[R] R} (hK : K ≤ LinearMap.ker ψ) :
    hyperplaneLinearForm ψ ∈ subspaceAnnihilatorIdeal K :=
  Ideal.subset_span ⟨ψ, hK, rfl⟩

/-- Every polynomial `f ∈ MvPolynomial.subspaceAnnihilatorIdeal K` evaluates to `0` at every point
`x ∈ K`. -/
theorem eval_eq_zero_of_mem_subspaceAnnihilatorIdeal {K : Submodule R (ι → R)}
    {f : MvPolynomial ι R} (hf : f ∈ subspaceAnnihilatorIdeal K) {x : ι → R} (hx : x ∈ K) :
    eval x f = 0 := by
  have hle : subspaceAnnihilatorIdeal K ≤ RingHom.ker (eval x) := by
    rw [subspaceAnnihilatorIdeal_def, Ideal.span_le]
    rintro g ⟨ψ, hK, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, eval_hyperplaneLinearForm]
    exact LinearMap.mem_ker.mp (hK hx)
  exact RingHom.mem_ker.mp (hle hf)

/-- The assignment `K ↦ MvPolynomial.subspaceAnnihilatorIdeal K` is antitone on `R`-submodules of
`ι → R`. -/
theorem subspaceAnnihilatorIdeal_antitone :
    Antitone (subspaceAnnihilatorIdeal (ι := ι) (R := R)) := by
  intro K₁ K₂ hle
  rw [subspaceAnnihilatorIdeal_def, Ideal.span_le]
  rintro f ⟨ψ, hK₂, rfl⟩
  exact hyperplaneLinearForm_mem_subspaceAnnihilatorIdeal (le_trans hle hK₂)

/-- The family of `R`-submodules `K ≤ (ι → R)` associated to `φ_H`, consisting of all `K` whose
subspace annihilator ideal meets `MvPolynomial.hyperplaneComplSet φ_H`. -/
noncomputable def associatedSubgroupFamily (φ_H : (ι → R) →ₗ[R] R) : Set (Submodule R (ι → R)) :=
  {K : Submodule R (ι → R) |
    (hyperplaneComplSet φ_H ∩ (subspaceAnnihilatorIdeal K : Set (MvPolynomial ι R))).Nonempty}

/-- Unfolding identity for `MvPolynomial.associatedSubgroupFamily`. -/
theorem associatedSubgroupFamily_def (φ_H : (ι → R) →ₗ[R] R) :
    associatedSubgroupFamily φ_H =
      {K : Submodule R (ι → R) |
        (hyperplaneComplSet φ_H ∩
          (subspaceAnnihilatorIdeal K : Set (MvPolynomial ι R))).Nonempty} := by
  rfl

/-- Membership characterization for `MvPolynomial.associatedSubgroupFamily`. -/
@[simp, grind =]
theorem mem_associatedSubgroupFamily_iff (φ_H : (ι → R) →ₗ[R] R) (K : Submodule R (ι → R)) :
    K ∈ associatedSubgroupFamily φ_H ↔
      (hyperplaneComplSet φ_H ∩ (subspaceAnnihilatorIdeal K : Set (MvPolynomial ι R))).Nonempty :=
  Iff.rfl

/-- The full submodule `⊤` never belongs to `MvPolynomial.associatedSubgroupFamily φ_H` because
`0 ∈ MvPolynomial.hyperplaneIdeal φ_H`. -/
theorem top_notMem_associatedSubgroupFamily (φ_H : (ι → R) →ₗ[R] R) :
    (⊤ : Submodule R (ι → R)) ∉ associatedSubgroupFamily φ_H := by
  rintro ⟨f, hf_compl, hf_ann⟩
  rw [subspaceAnnihilatorIdeal_top, SetLike.mem_coe, Submodule.mem_bot] at hf_ann
  subst hf_ann
  exact hf_compl (hyperplaneIdeal φ_H).zero_mem

end AnnihilatorSemiring

/-! ### Primality of hyperplane ideals and characterization over fields -/

section FieldHyperplanes

variable {ι F : Type*} [Fintype ι] [Field F]

/-- For any nonzero `F`-linear functional `φ : (ι → F) →ₗ[F] F` over a field `F`, the principal
hyperplane ideal `MvPolynomial.hyperplaneIdeal φ` is a prime ideal of `MvPolynomial ι F`. -/
theorem hyperplaneIdeal_isPrime {φ : (ι → F) →ₗ[F] F} (hφ : φ ≠ 0) :
    (hyperplaneIdeal φ).IsPrime := by
  classical
  rcases LinearMap.exists_apply_finsupp_single_ne_zero hφ with ⟨i₀, hi₀⟩
  let g : ι → MvPolynomial ι F := fun j ↦
    if j = i₀ then X i₀ - C (φ (Finsupp.single i₀ 1))⁻¹ * hyperplaneLinearForm φ else X j
  let π : MvPolynomial ι F →ₐ[F] MvPolynomial ι F := aeval g
  have hπ_ell : π (hyperplaneLinearForm φ) = 0 := by
    calc
      π (hyperplaneLinearForm φ) = ∑ i : ι, C (φ (Finsupp.single i 1)) * g i := by
        rw [hyperplaneLinearForm_def, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [π]
      _ = C (φ (Finsupp.single i₀ 1)) * g i₀ +
          ∑ x ∈ Finset.univ.erase i₀, C (φ (Finsupp.single x 1)) * g x :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      _ = 0 := by
        have hgi₀ : g i₀ = X i₀ - C (φ (Finsupp.single i₀ 1))⁻¹ * hyperplaneLinearForm φ := by
          simp [g]
        have hrest : ∑ x ∈ Finset.univ.erase i₀, C (φ (Finsupp.single x 1)) * g x =
            hyperplaneLinearForm φ - C (φ (Finsupp.single i₀ 1)) * X i₀ := by
          rw [hyperplaneLinearForm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            add_sub_cancel_left]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
        rw [hgi₀, hrest, mul_sub, ← mul_assoc, ← C.map_mul, mul_inv_cancel₀ hi₀, C_1, one_mul]
        ring
  have hq (f : MvPolynomial ι F) :
      Ideal.Quotient.mk (hyperplaneIdeal φ) (π f) = Ideal.Quotient.mk (hyperplaneIdeal φ) f := by
    have hmk0 : Ideal.Quotient.mk (hyperplaneIdeal φ) (hyperplaneLinearForm φ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hyperplaneLinearForm_mem_hyperplaneIdeal φ)
    have halg : (Ideal.Quotient.mkₐ F (hyperplaneIdeal φ)).comp π =
        Ideal.Quotient.mkₐ F (hyperplaneIdeal φ) := algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, π, aeval_X, g]
      split_ifs with hj
      · subst hj
        rw [map_sub, map_mul, Ideal.Quotient.mkₐ_eq_mk, hmk0, mul_zero, sub_zero]
      · rfl
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun halg f
  have hker : hyperplaneIdeal φ = RingHom.ker π.toRingHom := le_antisymm
    (by rwa [hyperplaneIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker])
    fun f hf ↦ by
      have hf0 : π f = 0 := hf
      have hqf := hq f
      rwa [hf0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hqf
  rw [hker]
  exact RingHom.ker_isPrime π.toRingHom

/-- For any nonzero linear functional `φ_H : (ι → F) →ₗ[F] F` over a field `F`, the complement of
`MvPolynomial.hyperplaneIdeal φ_H` as a multiplicative submonoid of `MvPolynomial ι F`. -/
noncomputable def hyperplaneComplSubmonoid {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0) :
    Submonoid (MvPolynomial ι F) :=
  @Ideal.primeCompl _ _ (hyperplaneIdeal φ_H) (hyperplaneIdeal_isPrime hφ_H)

/-- Unfolding identity for `MvPolynomial.hyperplaneComplSubmonoid`. -/
theorem hyperplaneComplSubmonoid_def {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0) :
    hyperplaneComplSubmonoid hφ_H =
      @Ideal.primeCompl _ _ (hyperplaneIdeal φ_H) (hyperplaneIdeal_isPrime hφ_H) := by
  rfl

/-- Membership characterization for `MvPolynomial.hyperplaneComplSubmonoid`. -/
@[simp, grind =]
theorem mem_hyperplaneComplSubmonoid_iff {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (f : MvPolynomial ι F) :
    f ∈ hyperplaneComplSubmonoid hφ_H ↔ f ∉ hyperplaneIdeal φ_H :=
  Iff.rfl

/-- Coercing `MvPolynomial.hyperplaneComplSubmonoid hφ_H` to a set recovers
`MvPolynomial.hyperplaneComplSet φ_H`. -/
@[simp, grind =]
theorem coe_hyperplaneComplSubmonoid {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0) :
    (hyperplaneComplSubmonoid hφ_H : Set (MvPolynomial ι F)) = hyperplaneComplSet φ_H := by
  rfl

/-- For any nonzero linear functional `φ_H : (ι → F) →ₗ[F] F`, the multiplicative identity `1`
belongs to `MvPolynomial.hyperplaneComplSubmonoid hφ_H`. -/
theorem one_mem_hyperplaneComplSubmonoid {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0) :
    (1 : MvPolynomial ι F) ∈ hyperplaneComplSubmonoid hφ_H :=
  (hyperplaneComplSubmonoid hφ_H).one_mem

/-- Negative witness for `MvPolynomial.hyperplaneComplSubmonoid`: the defining linear form
`MvPolynomial.hyperplaneLinearForm φ_H` does not belong to
`MvPolynomial.hyperplaneComplSubmonoid hφ_H`. -/
theorem hyperplaneLinearForm_notMem_hyperplaneComplSubmonoid {φ_H : (ι → F) →ₗ[F] F}
    (hφ_H : φ_H ≠ 0) :
    hyperplaneLinearForm φ_H ∉ hyperplaneComplSubmonoid hφ_H := by
  rw [mem_hyperplaneComplSubmonoid_iff, not_not]
  exact hyperplaneLinearForm_mem_hyperplaneIdeal φ_H

/-- The multiplicative submonoid `MvPolynomial.hyperplaneComplSubmonoid hφ_H` lies in the center of
`MvPolynomial ι F`. -/
theorem hyperplaneComplSubmonoid_le_center {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0) :
    hyperplaneComplSubmonoid hφ_H ≤ Submonoid.center (MvPolynomial ι F) := by
  intro f _
  rw [Submonoid.mem_center_iff]
  intro g
  exact mul_comm g f

/-- Every element of `MvPolynomial.hyperplaneComplSubmonoid hφ_H` is a non-zero-divisor of the
polynomial domain `MvPolynomial ι F`. -/
theorem hyperplaneComplSubmonoid_le_nonZeroDivisors {φ_H : (ι → F) →ₗ[F] F}
    (hφ_H : φ_H ≠ 0) :
    hyperplaneComplSubmonoid hφ_H ≤ nonZeroDivisors (MvPolynomial ι F) :=
  have : (hyperplaneIdeal φ_H).IsPrime := hyperplaneIdeal_isPrime hφ_H
  Ideal.primeCompl_le_nonZeroDivisors (hyperplaneIdeal φ_H)

/-- Over a field `F`, for any nonzero linear functional `φ_H : (ι → F) →ₗ[F] F`, the subspace
annihilator ideal of the hyperplane `LinearMap.ker φ_H` equals `MvPolynomial.hyperplaneIdeal φ_H`.
-/
theorem subspaceAnnihilatorIdeal_ker_eq_hyperplaneIdeal {φ_H : (ι → F) →ₗ[F] F}
    (hφ_H : φ_H ≠ 0) :
    subspaceAnnihilatorIdeal (LinearMap.ker φ_H) = hyperplaneIdeal φ_H := by
  refine le_antisymm ?_ ?_
  · rw [subspaceAnnihilatorIdeal_def, Ideal.span_le]
    rintro g ⟨ψ, hle, rfl⟩
    rcases LinearMap.exists_smul_eq_of_ker_le hφ_H hle with ⟨c, rfl⟩
    rw [SetLike.mem_coe, mem_hyperplaneIdeal_iff, hyperplaneLinearForm_smul, smul_eq_C_mul]
    exact ⟨C c, mul_comm _ _⟩
  · rw [hyperplaneIdeal_def, Ideal.span_le, Set.singleton_subset_iff]
    exact hyperplaneLinearForm_mem_subspaceAnnihilatorIdeal le_rfl

/-- Exact characterization of `MvPolynomial.associatedSubgroupFamily` over a field `F`: for a
nonzero linear functional `φ_H : (ι → F) →ₗ[F] F` and a subspace `K ≤ (ι → F)`, one has
`K ∈ associatedSubgroupFamily φ_H` if and only if `¬ (LinearMap.ker φ_H ≤ K)`. -/
theorem mem_associatedSubgroupFamily_iff_not_le {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (K : Submodule F (ι → F)) :
    K ∈ associatedSubgroupFamily φ_H ↔ ¬ (LinearMap.ker φ_H ≤ K) := by
  rw [mem_associatedSubgroupFamily_iff]
  constructor
  · rintro ⟨f, hf_not, hf_mem⟩ hle
    apply hf_not
    rw [← subspaceAnnihilatorIdeal_ker_eq_hyperplaneIdeal hφ_H]
    exact subspaceAnnihilatorIdeal_antitone hle hf_mem
  · intro hnot
    rcases Submodule.exists_dual_le_ker_and_not_le_ker_of_not_le hnot with ⟨ψ, hKψ, hnot_ker⟩
    refine ⟨hyperplaneLinearForm ψ, ?_, hyperplaneLinearForm_mem_subspaceAnnihilatorIdeal hKψ⟩
    rw [mem_hyperplaneComplSet_iff]
    intro hmem
    apply hnot_ker
    intro x hx
    rw [LinearMap.mem_ker, ← eval_hyperplaneLinearForm]
    exact eval_eq_zero_of_mem_hyperplaneIdeal hmem hx

/-- Maximal-hyperplane characterization of `MvPolynomial.associatedSubgroupFamily`: for nonzero
linear functionals `φ_H, φ_K : (ι → F) →ₗ[F] F` over a field `F`, `LinearMap.ker φ_K` belongs to
`MvPolynomial.associatedSubgroupFamily φ_H` if and only if `LinearMap.ker φ_H ≠ LinearMap.ker φ_K`.
-/
theorem ker_mem_associatedSubgroupFamily_iff_ne {φ_H φ_K : (ι → F) →ₗ[F] F}
    (hφ_H : φ_H ≠ 0) (hφ_K : φ_K ≠ 0) :
    LinearMap.ker φ_K ∈ associatedSubgroupFamily φ_H ↔
      LinearMap.ker φ_H ≠ LinearMap.ker φ_K := by
  rw [mem_associatedSubgroupFamily_iff_not_le hφ_H,
    LinearMap.ker_le_ker_iff_eq_of_ne_zero hφ_H hφ_K]

/-- The zero subspace `⊥ ≤ (ι → F)` belongs to `MvPolynomial.associatedSubgroupFamily φ_H` if and
only if `LinearMap.ker φ_H ≠ ⊥`. -/
theorem bot_mem_associatedSubgroupFamily_of_ne_zero {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0) :
    (⊥ : Submodule F (ι → F)) ∈ associatedSubgroupFamily φ_H ↔ LinearMap.ker φ_H ≠ ⊥ := by
  rw [mem_associatedSubgroupFamily_iff_not_le hφ_H, le_bot_iff]

private lemma proj_fin_two_ne_zero (i : Fin 2) :
    (LinearMap.proj i : (Fin 2 → F) →ₗ[F] F) ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun h0 (Pi.single i 1)
  simp at h1

private lemma ker_proj_fin_two_ne_bot (i j : Fin 2) (hij : i ≠ j) :
    LinearMap.ker (LinearMap.proj i : (Fin 2 → F) →ₗ[F] F) ≠ ⊥ := by
  intro hbot
  have hmem : (Pi.single j 1 : Fin 2 → F) ∈
      LinearMap.ker (LinearMap.proj i : (Fin 2 → F) →ₗ[F] F) := by
    simp [LinearMap.mem_ker, hij]
  rw [hbot, Submodule.mem_bot] at hmem
  have hj := congr_fun hmem j
  simp at hj

private lemma ker_proj_fin_two_ne_top (i : Fin 2) :
    LinearMap.ker (LinearMap.proj i : (Fin 2 → F) →ₗ[F] F) ≠ ⊤ := by
  intro htop
  have hmem : (Pi.single i 1 : Fin 2 → F) ∈ (⊤ : Submodule F (Fin 2 → F)) := Submodule.mem_top
  rw [← htop, LinearMap.mem_ker] at hmem
  simp at hmem

/-- Positive non-vacuity witness: over any field `F`, on `Fin 2 → F` there exist a nonzero linear
functional `φ_H` and a proper nonzero hyperplane subspace `K` belonging to
`MvPolynomial.associatedSubgroupFamily φ_H`. -/
theorem exists_mem_associatedSubgroupFamily :
    ∃ (φ_H : (Fin 2 → F) →ₗ[F] F) (K : Submodule F (Fin 2 → F)),
      φ_H ≠ 0 ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ K ∈ associatedSubgroupFamily φ_H := by
  refine ⟨LinearMap.proj 0, LinearMap.ker (LinearMap.proj 1), proj_fin_two_ne_zero 0,
    ker_proj_fin_two_ne_bot 1 0 (by decide), ker_proj_fin_two_ne_top 1, ?_⟩
  rw [ker_mem_associatedSubgroupFamily_iff_ne (proj_fin_two_ne_zero 0) (proj_fin_two_ne_zero 1)]
  intro heq
  have hmem : (Pi.single 1 1 : Fin 2 → F) ∈
      LinearMap.ker (LinearMap.proj (0 : Fin 2) : (Fin 2 → F) →ₗ[F] F) := by
    simp [LinearMap.mem_ker]
  rw [heq, LinearMap.mem_ker] at hmem
  simp at hmem

/-- Negative non-tautology witness: over any field `F`, on `Fin 2 → F` there exist a nonzero linear
functional `φ_H` and a proper nonzero hyperplane subspace `K` not belonging to
`MvPolynomial.associatedSubgroupFamily φ_H`. -/
theorem exists_notMem_associatedSubgroupFamily :
    ∃ (φ_H : (Fin 2 → F) →ₗ[F] F) (K : Submodule F (Fin 2 → F)),
      φ_H ≠ 0 ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ K ∉ associatedSubgroupFamily φ_H := by
  refine ⟨LinearMap.proj 0, LinearMap.ker (LinearMap.proj 0), proj_fin_two_ne_zero 0,
    ker_proj_fin_two_ne_bot 0 1 (by decide), ker_proj_fin_two_ne_top 0, ?_⟩
  rw [ker_mem_associatedSubgroupFamily_iff_ne (proj_fin_two_ne_zero 0) (proj_fin_two_ne_zero 0)]
  exact not_not.mpr rfl

end FieldHyperplanes

end MvPolynomial

/-! ### General `IsLocalizedModule` Borel localization injectivity and finite-product vanishing -/

namespace IsLocalizedModule

section ModuleInjectivity

variable {R M_X M_X' M_XH M_XH' : Type*} [CommSemiring R]
  [AddCommMonoid M_X] [Module R M_X] [AddCommMonoid M_X'] [Module R M_X']
  [AddCommMonoid M_XH] [Module R M_XH] [AddCommMonoid M_XH'] [Module R M_XH']
  (S : Submonoid R) (fX : M_X →ₗ[R] M_X') [IsLocalizedModule S fX]
  (fXH : M_XH →ₗ[R] M_XH') [IsLocalizedModule S fXH] (ι_star : M_X →ₗ[R] M_XH)

/-- If `ι_star : M_X →ₗ[R] M_XH` induces an injective localized map via `IsLocalizedModule.map`,
then every element `x ∈ M_X` with `ι_star x = 0` is annihilated by some multiplier `s ∈ S`. -/
theorem exists_smul_eq_zero_of_map_injective
    (hinj : Function.Injective (IsLocalizedModule.map S fX fXH ι_star))
    {x : M_X} (hx : ι_star x = 0) :
    ∃ s ∈ S, s • x = 0 := by
  have hmap : IsLocalizedModule.map S fX fXH ι_star (fX x) =
      IsLocalizedModule.map S fX fXH ι_star (fX 0) := by
    simp only [IsLocalizedModule.map_apply, hx, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S fX).mp (hinj hmap)
  rw [smul_zero] at hc
  exact ⟨c.val, c.property, hc⟩

/-- Borel localization injectivity on `S`-torsion-free elements: if `IsLocalizedModule.map` at
`ι_star` is injective and `x : M_X` satisfies `∀ s ∈ S, s • x = 0 → x = 0`, then `ι_star x = 0`
implies `x = 0`. -/
theorem eq_zero_of_map_injective
    (hinj : Function.Injective (IsLocalizedModule.map S fX fXH ι_star))
    {x : M_X} (htors : ∀ s ∈ S, s • x = 0 → x = 0) (hx : ι_star x = 0) :
    x = 0 := by
  rcases exists_smul_eq_zero_of_map_injective S fX fXH ι_star hinj hx with ⟨s, hs, hsx⟩
  exact htors s hs hsx

/-- Any `R`-linear map `g : M_X' →ₗ[R] M_XH'` between `S`-localized modules satisfying
`g (fX x) = fXH (ι_star x)` for all `x : M_X` coincides with
`IsLocalizedModule.map S fX fXH ι_star`. -/
theorem map_eq_of_comm
    (g : M_X' →ₗ[R] M_XH') (hg : ∀ x : M_X, g (fX x) = fXH (ι_star x)) :
    IsLocalizedModule.map S fX fXH ι_star = g := by
  apply IsLocalizedModule.ext S fX (IsLocalizedModule.map_units fXH)
  ext x
  simp only [LinearMap.comp_apply, IsLocalizedModule.map_apply, hg x]

/-- If an `R`-linear equivalence `e : M_X' ≃ₗ[R] M_XH'` between `S`-localized modules commutes with
`ι_star : M_X →ₗ[R] M_XH` via `e (fX x) = fXH (ι_star x)`, then
`IsLocalizedModule.map S fX fXH ι_star` is bijective. -/
theorem map_bijective_of_linearEquiv
    (e : M_X' ≃ₗ[R] M_XH') (he : ∀ x : M_X, e (fX x) = fXH (ι_star x)) :
    Function.Bijective (IsLocalizedModule.map S fX fXH ι_star) := by
  rw [map_eq_of_comm S fX fXH ι_star e.toLinearMap he]
  exact e.bijective

/-- If an `R`-linear equivalence `e : M_X' ≃ₗ[R] M_XH'` between `S`-localized modules commutes with
`ι_star : M_X →ₗ[R] M_XH` via `e (fX x) = fXH (ι_star x)`, then
`IsLocalizedModule.map S fX fXH ι_star` is injective. -/
theorem map_injective_of_linearEquiv
    (e : M_X' ≃ₗ[R] M_XH') (he : ∀ x : M_X, e (fX x) = fXH (ι_star x)) :
    Function.Injective (IsLocalizedModule.map S fX fXH ι_star) :=
  (map_bijective_of_linearEquiv S fX fXH ι_star e he).injective

/-- Borel localization injectivity on `S`-torsion-free elements under a commuting `R`-linear
equivalence `e : M_X' ≃ₗ[R] M_XH'` of `S`-localized modules: if `ι_star x = 0` and `x` has no
nontrivial `S`-torsion, then `x = 0`. -/
theorem eq_zero_of_linearEquiv_of_map_eq_zero
    (e : M_X' ≃ₗ[R] M_XH') (he : ∀ y : M_X, e (fX y) = fXH (ι_star y))
    {x : M_X} (htors : ∀ s ∈ S, s • x = 0 → x = 0) (hx : ι_star x = 0) :
    x = 0 :=
  eq_zero_of_map_injective S fX fXH ι_star
    (map_injective_of_linearEquiv S fX fXH ι_star e he) htors hx

/-- Global Borel localization injectivity under a commuting `R`-linear equivalence
`e : M_X' ≃ₗ[R] M_XH'` of `S`-localized modules when every `s ∈ S` acts regularly on `M_X`. -/
theorem injective_of_linearEquiv
    (e : M_X' ≃ₗ[R] M_XH') (he : ∀ x : M_X, e (fX x) = fXH (ι_star x))
    (hreg : ∀ s ∈ S, IsSMulRegular M_X s) :
    Function.Injective ι_star :=
  injective_of_map_injective S fX fXH (fun s ↦ hreg s.val s.property)
    (map_injective_of_linearEquiv S fX fXH ι_star e he)

end ModuleInjectivity

section AlgebraProdVanishing

variable {R A_X M_X' A_XH M_XH' : Type*} [CommSemiring R]
  [CommSemiring A_X] [Algebra R A_X] [AddCommMonoid M_X'] [Module R M_X']
  [CommSemiring A_XH] [Algebra R A_XH] [AddCommMonoid M_XH'] [Module R M_XH']
  (S : Submonoid R) (fX : A_X →ₗ[R] M_X') [IsLocalizedModule S fX]
  (fXH : A_XH →ₗ[R] M_XH') [IsLocalizedModule S fXH] (ι_star : A_X →ₐ[R] A_XH)

/-- Finite-product Borel localization vanishing for commutative `R`-algebras: if
`ι_star : A_X →ₐ[R] A_XH` has injective localized `R`-linear map `IsLocalizedModule.map` and the
finite product `∏ i ∈ I, η i` has no nontrivial `S`-torsion, then `∏ i ∈ I, ι_star (η i) = 0`
implies `∏ i ∈ I, η i = 0`. -/
theorem prod_eq_zero_of_map_injective
    (hinj : Function.Injective (IsLocalizedModule.map S fX fXH ι_star.toLinearMap))
    {α : Type*} (I : Finset α) (η : α → A_X)
    (htors : ∀ s ∈ S, s • (∏ i ∈ I, η i) = 0 → ∏ i ∈ I, η i = 0)
    (hzero : ∏ i ∈ I, ι_star (η i) = 0) :
    ∏ i ∈ I, η i = 0 := by
  have hmap : ι_star.toLinearMap (∏ i ∈ I, η i) = 0 := by
    rw [AlgHom.toLinearMap_apply, map_prod, hzero]
  exact eq_zero_of_map_injective S fX fXH ι_star.toLinearMap hinj htors hmap

/-- Single-factor pullback Borel localization vanishing for commutative `R`-algebras: if
`ι_star : A_X →ₐ[R] A_XH` has injective localized `R`-linear map, `∏ i ∈ I, η i` has no nontrivial
`S`-torsion, and `ι_star (η i) = 0` for some `i ∈ I`, then `∏ i ∈ I, η i = 0`. -/
theorem prod_eq_zero_of_pullback_eq_zero
    (hinj : Function.Injective (IsLocalizedModule.map S fX fXH ι_star.toLinearMap))
    {α : Type*} (I : Finset α) (η : α → A_X)
    (htors : ∀ s ∈ S, s • (∏ i ∈ I, η i) = 0 → ∏ i ∈ I, η i = 0)
    (hzero : ∃ i ∈ I, ι_star (η i) = 0) :
    ∏ i ∈ I, η i = 0 := by
  rcases hzero with ⟨i, hi, hi0⟩
  exact prod_eq_zero_of_map_injective S fX fXH ι_star hinj I η htors (Finset.prod_eq_zero hi hi0)

/-- Finite-product Borel localization vanishing under a commuting `R`-linear equivalence
`e : M_X' ≃ₗ[R] M_XH'` between `S`-localized modules of commutative `R`-algebras. -/
theorem prod_eq_zero_of_linearEquiv
    (e : M_X' ≃ₗ[R] M_XH') (he : ∀ x : A_X, e (fX x) = fXH (ι_star x))
    {α : Type*} (I : Finset α) (η : α → A_X)
    (htors : ∀ s ∈ S, s • (∏ i ∈ I, η i) = 0 → ∏ i ∈ I, η i = 0)
    (hzero : ∏ i ∈ I, ι_star (η i) = 0) :
    ∏ i ∈ I, η i = 0 :=
  prod_eq_zero_of_map_injective S fX fXH ι_star
    (map_injective_of_linearEquiv S fX fXH ι_star.toLinearMap e he) I η htors hzero

end AlgebraProdVanishing

end IsLocalizedModule

/-! ### Hyperplane complement Borel localization over `MvPolynomial ι F` -/

namespace MvPolynomial

variable {ι F : Type*} [Fintype ι] [Field F]

/-- Every polynomial `s ∈ MvPolynomial.hyperplaneComplSubmonoid hφ_H` at a nonzero linear
functional `φ_H : (ι → F) →ₗ[F] F` acts regularly by scalar multiplication on `MvPolynomial ι F`. -/
theorem isSMulRegular_of_mem_hyperplaneComplSubmonoid {φ_H : (ι → F) →ₗ[F] F}
    (hφ_H : φ_H ≠ 0) {s : MvPolynomial ι F} (hs : s ∈ hyperplaneComplSubmonoid hφ_H) :
    IsSMulRegular (MvPolynomial ι F) s := by
  intro x y hxy
  dsimp only [smul_eq_mul] at hxy
  have hsub : s * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
  exact sub_eq_zero.mp
    ((mem_nonZeroDivisors_iff.mp (hyperplaneComplSubmonoid_le_nonZeroDivisors hφ_H hs)).1
      (x - y) hsub)

/-- Hyperplane Borel localization injectivity for `MvPolynomial ι F`-modules: if
`ι_star : M_X →ₗ[MvPolynomial ι F] M_XH` has injective localization at
`MvPolynomial.hyperplaneComplSubmonoid hφ_H` and every `s ∈ hyperplaneComplSubmonoid hφ_H` acts
regularly on `M_X`, then `ι_star` is globally injective. -/
theorem injective_of_hyperplaneComplSubmonoid_map_injective
    {M_X M_X' M_XH M_XH' : Type*}
    [AddCommMonoid M_X] [Module (MvPolynomial ι F) M_X]
    [AddCommMonoid M_X'] [Module (MvPolynomial ι F) M_X']
    [AddCommMonoid M_XH] [Module (MvPolynomial ι F) M_XH]
    [AddCommMonoid M_XH'] [Module (MvPolynomial ι F) M_XH']
    {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (fX : M_X →ₗ[MvPolynomial ι F] M_X')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fX]
    (fXH : M_XH →ₗ[MvPolynomial ι F] M_XH')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fXH]
    (ι_star : M_X →ₗ[MvPolynomial ι F] M_XH)
    (hinj : Function.Injective
      (IsLocalizedModule.map (hyperplaneComplSubmonoid hφ_H) fX fXH ι_star))
    (hreg : ∀ s ∈ hyperplaneComplSubmonoid hφ_H, IsSMulRegular M_X s) :
    Function.Injective ι_star :=
  IsLocalizedModule.injective_of_map_injective (hyperplaneComplSubmonoid hφ_H) fX fXH
    (fun s ↦ hreg s.val s.property) hinj

/-- Hyperplane Borel localization finite-product vanishing for commutative
`MvPolynomial ι F`-algebras: if `ι_star : A_X →ₐ[MvPolynomial ι F] A_XH` has injective localization
at `MvPolynomial.hyperplaneComplSubmonoid hφ_H` and every `s ∈ hyperplaneComplSubmonoid hφ_H` acts
regularly on `A_X`, then `∏ i ∈ I, ι_star (η i) = 0` implies `∏ i ∈ I, η i = 0`. -/
theorem prod_eq_zero_of_hyperplaneComplSubmonoid_map_injective
    {A_X M_X' A_XH M_XH' : Type*}
    [CommSemiring A_X] [Algebra (MvPolynomial ι F) A_X]
    [AddCommMonoid M_X'] [Module (MvPolynomial ι F) M_X']
    [CommSemiring A_XH] [Algebra (MvPolynomial ι F) A_XH]
    [AddCommMonoid M_XH'] [Module (MvPolynomial ι F) M_XH']
    {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (fX : A_X →ₗ[MvPolynomial ι F] M_X')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fX]
    (fXH : A_XH →ₗ[MvPolynomial ι F] M_XH')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fXH]
    (ι_star : A_X →ₐ[MvPolynomial ι F] A_XH)
    (hinj : Function.Injective
      (IsLocalizedModule.map (hyperplaneComplSubmonoid hφ_H) fX fXH ι_star.toLinearMap))
    (hreg : ∀ s ∈ hyperplaneComplSubmonoid hφ_H, IsSMulRegular A_X s)
    {α : Type*} (I : Finset α) (η : α → A_X)
    (hzero : ∏ i ∈ I, ι_star (η i) = 0) :
    ∏ i ∈ I, η i = 0 :=
  IsLocalizedModule.prod_eq_zero_of_map_injective (hyperplaneComplSubmonoid hφ_H) fX fXH ι_star hinj
    I η (fun s hs hs0 ↦ hreg s hs (hs0.trans (smul_zero s).symm)) hzero

/-- Unconditional hyperplane Borel localization injectivity on the polynomial ring
`MvPolynomial ι F`: any `MvPolynomial ι F`-linear map
`ι_star : MvPolynomial ι F →ₗ[MvPolynomial ι F] M_XH` whose localization at
`MvPolynomial.hyperplaneComplSubmonoid hφ_H` is injective is globally injective. -/
theorem injective_mvPolynomial_of_hyperplaneComplSubmonoid_map_injective
    {M_X' M_XH M_XH' : Type*}
    [AddCommMonoid M_X'] [Module (MvPolynomial ι F) M_X']
    [AddCommMonoid M_XH] [Module (MvPolynomial ι F) M_XH]
    [AddCommMonoid M_XH'] [Module (MvPolynomial ι F) M_XH']
    {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (fX : MvPolynomial ι F →ₗ[MvPolynomial ι F] M_X')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fX]
    (fXH : M_XH →ₗ[MvPolynomial ι F] M_XH')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fXH]
    (ι_star : MvPolynomial ι F →ₗ[MvPolynomial ι F] M_XH)
    (hinj : Function.Injective
      (IsLocalizedModule.map (hyperplaneComplSubmonoid hφ_H) fX fXH ι_star)) :
    Function.Injective ι_star :=
  injective_of_hyperplaneComplSubmonoid_map_injective hφ_H fX fXH ι_star hinj fun _ hs ↦
    isSMulRegular_of_mem_hyperplaneComplSubmonoid hφ_H hs

/-- Unconditional hyperplane Borel localization finite-product vanishing on `MvPolynomial ι F`: for
any `MvPolynomial ι F`-algebra homomorphism `ι_star : MvPolynomial ι F →ₐ[MvPolynomial ι F] A_XH`
whose localization at `MvPolynomial.hyperplaneComplSubmonoid hφ_H` is injective,
`∏ i ∈ I, ι_star (η i) = 0` implies `∏ i ∈ I, η i = 0`. -/
theorem prod_eq_zero_mvPolynomial_of_hyperplaneComplSubmonoid_map_injective
    {M_X' A_XH M_XH' : Type*}
    [AddCommMonoid M_X'] [Module (MvPolynomial ι F) M_X']
    [CommSemiring A_XH] [Algebra (MvPolynomial ι F) A_XH]
    [AddCommMonoid M_XH'] [Module (MvPolynomial ι F) M_XH']
    {φ_H : (ι → F) →ₗ[F] F} (hφ_H : φ_H ≠ 0)
    (fX : MvPolynomial ι F →ₗ[MvPolynomial ι F] M_X')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fX]
    (fXH : A_XH →ₗ[MvPolynomial ι F] M_XH')
    [IsLocalizedModule (hyperplaneComplSubmonoid hφ_H) fXH]
    (ι_star : MvPolynomial ι F →ₐ[MvPolynomial ι F] A_XH)
    (hinj : Function.Injective
      (IsLocalizedModule.map (hyperplaneComplSubmonoid hφ_H) fX fXH ι_star.toLinearMap))
    {α : Type*} (I : Finset α) (η : α → MvPolynomial ι F)
    (hzero : ∏ i ∈ I, ι_star (η i) = 0) :
    ∏ i ∈ I, η i = 0 :=
  prod_eq_zero_of_hyperplaneComplSubmonoid_map_injective hφ_H fX fXH ι_star hinj
    (fun _ hs ↦ isSMulRegular_of_mem_hyperplaneComplSubmonoid hφ_H hs) I η hzero

end MvPolynomial
