module

public import PaperLib.Algebra.MonoidAlgebra.Laurent
public import PaperLib.RingTheory.Derivation.Simple
public import PaperLib.RingTheory.Noetherian.MonoidFinite
public import TauCeti.RingTheory.Derivation.Basic

import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent

/-!
# Locally Finite Derivations, Constant Subalgebras, and Isotropy Groups of Laurent Algebras

Given a commutative algebra `A` over a commutative ring `R` and a derivation `D : Derivation R A A`,
this module develops the general theory of constant subalgebras, derivation isotropy subgroups, and
locally finite derivations, together with the complete classification on multivariate Laurent
polynomial algebras `AddMonoidAlgebra R (ι → ℤ)`:

1. **Constant subalgebras and isotropy groups** (`Derivation.constantSubalgebra`,
   `Derivation.autIsotropySubgroup`): `D.constantSubalgebra` is the `R`-subalgebra
   `{a ∈ A | D a = 0}` extending `D.constantSubsemiring` and `D.constantSubring`;
   `D.autIsotropySubgroup` is the subgroup `{ρ ∈ Aut_R(A) | ∀ a, ρ (D a) = D (ρ a)}` of `A ≃ₐ[R] A`,
   with an equalizer subalgebra closed under unit inversion so commutation reduces to algebra
   generators, together with compatibility lemmas for `Derivation.conjAlgEquiv`.
2. **Locally finite derivations** (`Derivation.IsLocallyFiniteDeriv`): `D` is locally finite if for
   every `a : A`, `PaperLib.LinearMap.IsEndoFinite D.toLinearMap a`, equivalently
   `span_R {D^[m] a | m ∈ ℕ}` is finitely generated (finite-dimensional over a field), equivalently
   `a` is annihilated by a monic polynomial in `D.toLinearMap`. Preserved under scalar
   multiplication and `Derivation.conjAlgEquiv` conjugation.
3. **Weighted Euler derivations and Zhao's classification theorem**
   (`AddMonoidAlgebra.laurentPartialDeriv`, `AddMonoidAlgebra.laurentEulerDeriv`,
   `AddMonoidAlgebra.laurentWeightedEulerDeriv`,
   `AddMonoidAlgebra.isLocallyFiniteDeriv_iff_exists_eq_laurentWeightedEulerDeriv`): over any
   characteristic-zero field `k` and finite index set `ι`, a `k`-derivation of
   `AddMonoidAlgebra k (ι → ℤ)` is locally finite if and only if it equals
   `laurentWeightedEulerDeriv k μ` for a unique weight vector `μ : ι → k`.
4. **Isotropy condition, weight kernel, and constant subalgebra**
   (`AddMonoidAlgebra.laurentAut_mem_autIsotropySubgroup_iff`,
   `AddMonoidAlgebra.laurentWeightKernel`,
   `AddMonoidAlgebra.laurentWeightKernelAlgEquivConstantSubalgebra`): characterization of
   `laurentAut λ M ∈ (laurentWeightedEulerDeriv R μ).autIsotropySubgroup` via `μ^T M = μ^T` and
   identification of `ker D_μ` with the monoid algebra of `L_μ = {ℓ : ι → ℤ | μ^T ℓ = 0}`, plus
   positive and negative witnesses on `ℚ[x_0^{±1}, x_1^{±1}]`.

## Main declarations

- `Derivation.constantSubalgebra`, `Derivation.isotropyEqualizerSubalgebra`,
  `Derivation.autIsotropySubgroup`: constant subalgebras and isotropy groups of derivations.
- `Derivation.IsLocallyFiniteDeriv`, `Derivation.isLocallyFiniteDeriv_iff_forall_iterate_fg`,
  `Derivation.isLocallyFiniteDeriv_iff_forall_finiteDimensional`,
  `Derivation.isLocallyFiniteDeriv_iff_exists_monic_aeval_eq_zero`,
  `AlgEquiv.isLocallyFiniteDeriv_derivation_iff`,
  `Derivation.isLocallyFiniteDeriv_conjAlgEquiv_iff`:
  general theory of locally finite derivations and conjugation invariance.
- `AddMonoidAlgebra.laurentPartialDeriv`, `AddMonoidAlgebra.laurentEulerDeriv`,
  `AddMonoidAlgebra.laurentWeightedEulerDeriv`, `AddMonoidAlgebra.coeff_laurentWeightedEulerDeriv`,
  `AddMonoidAlgebra.laurentWeightedEulerDeriv_isLocallyFiniteDeriv`,
  `AddMonoidAlgebra.isLocallyFiniteDeriv_iff_exists_eq_laurentWeightedEulerDeriv`,
  `AddMonoidAlgebra.existsUnique_eq_laurentWeightedEulerDeriv_of_isLocallyFiniteDeriv`:
  weighted Euler derivations and Zhao's classification theorem.
- `AddMonoidAlgebra.laurentAut_mem_autIsotropySubgroup_iff`, `AddMonoidAlgebra.laurentWeightKernel`,
  `AddMonoidAlgebra.mem_constantSubalgebra_laurentWeightedEulerDeriv_iff`,
  `AddMonoidAlgebra.laurentWeightKernelAlgEquivConstantSubalgebra`: isotropy characterization and
  kernel structure of weighted Euler derivations.

## References

* Anderson Porto, Marcelo Veloso, *On the Isotropy Groups of Locally Finite Derivations of
  Laurent Polynomial Algebras*, arXiv:2610.12777 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Constant subalgebras, isotropy subgroups, and locally finite derivations -/

namespace Derivation

section ConstantAndIsotropy

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The constant `R`-subalgebra `A^D = {a ∈ A | D a = 0}` of a derivation `D : Derivation R A A`. -/
def constantSubalgebra (D : Derivation R A A) : Subalgebra R A where
  __ := D.constantSubsemiring
  algebraMap_mem' := D.map_algebraMap

/-- Definitional unfolding of `Derivation.constantSubalgebra`. -/
theorem constantSubalgebra_def (D : Derivation R A A) :
    (D.constantSubalgebra : Set A) = {a : A | D a = 0} := rfl

@[simp, grind =]
theorem mem_constantSubalgebra_iff {D : Derivation R A A} {a : A} :
    a ∈ D.constantSubalgebra ↔ D a = 0 := Iff.rfl

/-- Scalar images of `R` lie in `D.constantSubalgebra`. -/
theorem algebraMap_mem_constantSubalgebra (D : Derivation R A A) (r : R) :
    algebraMap R A r ∈ D.constantSubalgebra := D.map_algebraMap r

/-- The underlying subsemiring of `D.constantSubalgebra` is `D.constantSubsemiring`. -/
theorem toSubsemiring_constantSubalgebra (D : Derivation R A A) :
    D.constantSubalgebra.toSubsemiring = D.constantSubsemiring := rfl

/-- As an `R`-submodule, `D.constantSubalgebra` coincides with `LinearMap.ker D.toLinearMap`. -/
theorem toSubmodule_constantSubalgebra (D : Derivation R A A) :
    Subalgebra.toSubmodule D.constantSubalgebra = LinearMap.ker D.toLinearMap := rfl

/-- The `R`-subalgebra of elements on which `ρ : A ≃ₐ[R] A` commutes with `D : Derivation R A A`. -/
def isotropyEqualizerSubalgebra (ρ : A ≃ₐ[R] A) (D : Derivation R A A) : Subalgebra R A where
  carrier := {a : A | ρ (D a) = D (ρ a)}
  zero_mem' := by simp
  one_mem' := by simp
  algebraMap_mem' r := by simp
  add_mem' {a b} ha hb := by
    change ρ (D (a + b)) = D (ρ (a + b))
    rw [D.map_add, map_add, ha, hb, map_add, D.map_add]
  mul_mem' {a b} ha hb := by
    change ρ (D (a * b)) = D (ρ (a * b))
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ha, hb, map_mul,
      D.leibniz, smul_eq_mul, smul_eq_mul]

/-- Definitional unfolding of `Derivation.isotropyEqualizerSubalgebra`. -/
theorem isotropyEqualizerSubalgebra_def (ρ : A ≃ₐ[R] A) (D : Derivation R A A) :
    (isotropyEqualizerSubalgebra ρ D : Set A) = {a : A | ρ (D a) = D (ρ a)} := rfl

@[simp, grind =]
theorem mem_isotropyEqualizerSubalgebra_iff {ρ : A ≃ₐ[R] A} {D : Derivation R A A} {a : A} :
    a ∈ isotropyEqualizerSubalgebra ρ D ↔ ρ (D a) = D (ρ a) := Iff.rfl

/-- The isotropy subgroup `Aut_D(A) = {ρ ∈ Aut_R(A) | ρ ∘ D = D ∘ ρ}` of a derivation
`D : Derivation R A A`. -/
def autIsotropySubgroup (D : Derivation R A A) : Subgroup (A ≃ₐ[R] A) where
  carrier := {ρ : A ≃ₐ[R] A | ∀ a : A, ρ (D a) = D (ρ a)}
  one_mem' _ := rfl
  mul_mem' {ρ₁ ρ₂} h₁ h₂ a := by
    change ρ₁ (ρ₂ (D a)) = D (ρ₁ (ρ₂ a))
    rw [h₂ a, h₁ (ρ₂ a)]
  inv_mem' {ρ} h a := by
    change ρ.symm (D a) = D (ρ.symm a)
    exact ρ.injective (by rw [ρ.apply_symm_apply, h (ρ.symm a), ρ.apply_symm_apply])

/-- Definitional unfolding of `Derivation.autIsotropySubgroup`. -/
theorem autIsotropySubgroup_def (D : Derivation R A A) :
    (D.autIsotropySubgroup : Set (A ≃ₐ[R] A)) = {ρ : A ≃ₐ[R] A | ∀ a : A, ρ (D a) = D (ρ a)} := rfl

@[grind =]
theorem mem_autIsotropySubgroup_iff {D : Derivation R A A} {ρ : A ≃ₐ[R] A} :
    ρ ∈ D.autIsotropySubgroup ↔ ∀ a : A, ρ (D a) = D (ρ a) := Iff.rfl

/-- Membership in `D.autIsotropySubgroup` expressed as commutation of `R`-linear maps. -/
theorem mem_autIsotropySubgroup_iff_comp {D : Derivation R A A} {ρ : A ≃ₐ[R] A} :
    ρ ∈ D.autIsotropySubgroup ↔
      (ρ : A →ₗ[R] A).comp D.toLinearMap = D.toLinearMap.comp (ρ : A →ₗ[R] A) := by
  simp only [mem_autIsotropySubgroup_iff, LinearMap.ext_iff, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, coeFn_coe]

/-- Every `R`-algebra automorphism belongs to the isotropy group of the zero derivation. -/
@[simp]
theorem autIsotropySubgroup_zero : (0 : Derivation R A A).autIsotropySubgroup = ⊤ := by
  ext ρ; simp [mem_autIsotropySubgroup_iff]

/-- Commuting with `D` passes to scalar multiples `c • D`. -/
theorem mem_autIsotropySubgroup_smul {D : Derivation R A A} {ρ : A ≃ₐ[R] A} (c : R)
    (hρ : ρ ∈ D.autIsotropySubgroup) : ρ ∈ (c • D).autIsotropySubgroup := fun a ↦ by
  simp [hρ a]

/-- To check `ρ ∈ D.autIsotropySubgroup`, it suffices to check `ρ (D a) = D (ρ a)` on a generating
set `s` of `A` as an `R`-algebra. -/
theorem mem_autIsotropySubgroup_iff_eq_on_adjoin_eq_top {D : Derivation R A A} {ρ : A ≃ₐ[R] A}
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    ρ ∈ D.autIsotropySubgroup ↔ ∀ a ∈ s, ρ (D a) = D (ρ a) := by
  refine ⟨fun h a _ ↦ h a, fun h a ↦ ?_⟩
  have hle : (⊤ : Subalgebra R A) ≤ isotropyEqualizerSubalgebra ρ D := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact h
  exact hle Algebra.mem_top

end ConstantAndIsotropy

section ConstantRing

/-- Over a commutative ring `R` and commutative ring algebra `A`, the underlying subring of
`D.constantSubalgebra` is `D.constantSubring`. -/
theorem toSubring_constantSubalgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) :
    D.constantSubalgebra.toSubring = D.constantSubring := rfl

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- If `c * u = 1` in `A` and `c ∈ D.constantSubalgebra`, then `u ∈ D.constantSubalgebra`. -/
theorem inv_mem_constantSubalgebra_of_mul_eq_one {D : Derivation R A A} {c u : A}
    (hcu : c * u = 1) (hc : c ∈ D.constantSubalgebra) : u ∈ D.constantSubalgebra :=
  inv_mem_constantSubring_of_mul_eq_one hcu hc

/-- For any unit `c` belonging to `D.constantSubalgebra`, `Ring.inverse c` belongs to
`D.constantSubalgebra`. -/
theorem inv_mem_constantSubalgebra_of_isUnit {D : Derivation R A A} {c : A} (hu : IsUnit c)
    (hc : c ∈ D.constantSubalgebra) : Ring.inverse c ∈ D.constantSubalgebra :=
  inv_mem_constantSubring_of_isUnit hu hc

/-- If `a * b = 1` in a commutative ring and `a ∈ isotropyEqualizerSubalgebra ρ D`, then `b` also
lies in `isotropyEqualizerSubalgebra ρ D`. -/
theorem inv_mem_isotropyEqualizerSubalgebra_of_mul_eq_one {ρ : A ≃ₐ[R] A} {D : Derivation R A A}
    {a b : A} (hab : a * b = 1) (ha : a ∈ isotropyEqualizerSubalgebra ρ D) :
    b ∈ isotropyEqualizerSubalgebra ρ D := by
  rw [mem_isotropyEqualizerSubalgebra_iff] at ha ⊢
  have hinv {x y : A} (hxy : x * y = 1) : D x = -(x ^ 2 * D y) := by
    have h1 := congrArg D hxy
    rw [D.leibniz, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
    have h2 : x * (x * D y) + D x = 0 := by
      calc
        x * (x * D y) + D x = x * (x * D y) + (x * y) * D x := by rw [hxy, one_mul]
        _ = x * (x * D y + y * D x) := by rw [mul_assoc, ← mul_add]
        _ = 0 := by rw [h1, mul_zero]
    rw [← mul_assoc, ← sq] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hba : b * a = 1 := mul_comm a b ▸ hab
  have hrba : ρ b * ρ a = 1 := by rw [← map_mul, hba, map_one]
  rw [hinv hba, hinv hrba]
  simp only [map_neg, map_mul, map_pow, ha]

end ConstantRing

section LocallyFiniteSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- A derivation `D : Derivation R A A` is *locally finite* (`Derivation.IsLocallyFiniteDeriv D`)
if for every `a : A`, the trajectory submodule `span_R {D^[m] a | m ∈ ℕ}` is finitely generated
over `R` (i.e., `PaperLib.LinearMap.IsEndoFinite D.toLinearMap a`). -/
def IsLocallyFiniteDeriv (D : Derivation R A A) : Prop :=
  ∀ a : A, PaperLib.LinearMap.IsEndoFinite D.toLinearMap a

/-- Definitional unfolding of `Derivation.IsLocallyFiniteDeriv`. -/
theorem isLocallyFiniteDeriv_def (D : Derivation R A A) :
    D.IsLocallyFiniteDeriv = ∀ a : A, PaperLib.LinearMap.IsEndoFinite D.toLinearMap a := rfl

@[grind =]
theorem isLocallyFiniteDeriv_iff {D : Derivation R A A} :
    D.IsLocallyFiniteDeriv ↔ ∀ a : A, PaperLib.LinearMap.IsEndoFinite D.toLinearMap a := Iff.rfl

/-- Characterization of local finiteness via finite generation of `span_R {D^[m] a | m ∈ ℕ}`. -/
theorem isLocallyFiniteDeriv_iff_forall_iterate_fg {D : Derivation R A A} :
    D.IsLocallyFiniteDeriv ↔
      ∀ a : A, (Submodule.span R (Set.range fun m : ℕ ↦ (⇑D)^[m] a)).FG := by
  refine forall_congr' fun a ↦ ?_
  rw [PaperLib.LinearMap.isEndoFinite_iff]
  have hr : (Set.range fun m : ℕ ↦ (D.toLinearMap ^ m) a) =
      Set.range fun m : ℕ ↦ (⇑D)^[m] a := by
    ext x
    simp only [Set.mem_range, _root_.pow_apply_eq_iterate]
    rfl
  rw [hr]

/-- The zero derivation is locally finite. -/
@[simp]
theorem isLocallyFiniteDeriv_zero : (0 : Derivation R A A).IsLocallyFiniteDeriv := fun a ↦ by
  rw [PaperLib.LinearMap.isEndoFinite_iff_exists_pow_eq_sum]
  exact ⟨1, fun _ ↦ 0, by simp⟩

end LocallyFiniteSemiring

section LocallyFiniteFieldRing

/-- Over a field `k` and commutative ring algebra `A`, `D` is locally finite if and only if
`span_k {D^[m] a | m ∈ ℕ}` is finite-dimensional for every `a : A`. -/
theorem isLocallyFiniteDeriv_iff_forall_finiteDimensional {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {D : Derivation k A A} :
    D.IsLocallyFiniteDeriv ↔
      ∀ a : A, FiniteDimensional k (Submodule.span k (Set.range fun m : ℕ ↦ (⇑D)^[m] a)) := by
  rw [isLocallyFiniteDeriv_iff_forall_iterate_fg]
  exact forall_congr' fun a ↦ Submodule.fg_iff_finiteDimensional _

end LocallyFiniteFieldRing

section LocallyFiniteRing

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]

/-- Over any commutative ring `R`, `D` is locally finite if and only if every `a : A` is
annihilated by some monic polynomial in `D.toLinearMap`. -/
theorem isLocallyFiniteDeriv_iff_exists_monic_aeval_eq_zero {D : Derivation R A A} :
    D.IsLocallyFiniteDeriv ↔
      ∀ a : A, ∃ P : Polynomial R, P.Monic ∧ Polynomial.aeval D.toLinearMap P a = 0 := by
  refine forall_congr' fun a ↦ ?_
  rw [PaperLib.LinearMap.isEndoFinite_iff_exists_pow_eq_sum]
  constructor
  · rintro ⟨n, c, hc⟩
    let Q : Polynomial R := ∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i
    have hQ : Q.degree < n := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    have heq : Polynomial.X ^ n - Q =
        Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (-c i) * Polynomial.X ^ i := by
      simp only [Q, sub_eq_add_neg, ← Finset.sum_neg_distrib, neg_mul, Polynomial.C_neg]
    refine ⟨Polynomial.X ^ n - Q, Polynomial.monic_X_pow_sub hQ, ?_⟩
    rw [heq]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← add_smul, add_neg_cancel, zero_smul]
  · rintro ⟨P, hP, ha⟩
    refine ⟨P.natDegree, fun i ↦ -P.coeff i, ?_⟩
    have hlead : P =
        (∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff i) * Polynomial.X ^ i) +
          Polynomial.X ^ P.natDegree := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      rw [Finset.sum_range_succ, hP.coeff_natDegree, Polynomial.C_1, one_mul]
    rw [hlead] at ha
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply] at ha
    let y : A := ∑ i ∈ Finset.range P.natDegree, P.coeff i • (D.toLinearMap ^ i) a
    let z : A := ∑ i ∈ Finset.range P.natDegree, (-P.coeff i) • (D.toLinearMap ^ i) a
    have hyz : y + z = 0 := by
      simp only [y, z, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← add_smul, add_neg_cancel, zero_smul]
    have hny : (-1 : R) • y + y = 0 := by
      nth_rw 2 [← one_smul R y]
      rw [← add_smul, neg_add_cancel, zero_smul]
    calc
      (D.toLinearMap ^ P.natDegree) a
        = 0 + (D.toLinearMap ^ P.natDegree) a := (zero_add _).symm
      _ = ((-1 : R) • y + y) + (D.toLinearMap ^ P.natDegree) a := by rw [hny]
      _ = (-1 : R) • y + (y + (D.toLinearMap ^ P.natDegree) a) := add_assoc _ _ _
      _ = (-1 : R) • y + 0 := by rw [ha]
      _ = (-1 : R) • y + (y + z) := by rw [hyz]
      _ = ((-1 : R) • y + y) + z := (add_assoc _ _ _).symm
      _ = 0 + z := by rw [hny]
      _ = z := zero_add z

/-- Scalar multiples preserve local finiteness over any commutative ring. -/
theorem IsLocallyFiniteDeriv.smul {D : Derivation R A A} (hD : D.IsLocallyFiniteDeriv) (c : R) :
    (c • D).IsLocallyFiniteDeriv := by
  intro a
  obtain ⟨n, f, hf⟩ := PaperLib.LinearMap.isEndoFinite_iff_exists_pow_eq_sum.mp (hD a)
  rw [PaperLib.LinearMap.isEndoFinite_iff_exists_pow_eq_sum]
  refine ⟨n, fun i ↦ c ^ (n - i) * f i, ?_⟩
  have hpow (m : ℕ) : ((c • D).toLinearMap ^ m) a = c ^ m • (D.toLinearMap ^ m) a := by
    rw [Derivation.coe_smul_linearMap, smul_pow, LinearMap.smul_apply]
  rw [hpow n, hf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only
  rw [hpow i, smul_smul, smul_smul, mul_comm (c ^ (n - i)) (f i), mul_assoc, ← pow_add,
    Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi)), mul_comm]

end LocallyFiniteRing

section LocallyFiniteField

/-- Over a field `k`, `D` is locally finite if and only if every `a : A` is annihilated by a nonzero
polynomial in `D.toLinearMap`. -/
theorem isLocallyFiniteDeriv_iff_exists_ne_zero_aeval_eq_zero {k A : Type*} [Field k]
    [CommSemiring A]
    [Algebra k A] {D : Derivation k A A} :
    D.IsLocallyFiniteDeriv ↔
      ∀ a : A, ∃ P : Polynomial k, P ≠ 0 ∧ Polynomial.aeval D.toLinearMap P a = 0 := by
  rw [isLocallyFiniteDeriv_iff_exists_monic_aeval_eq_zero]
  refine forall_congr' fun a ↦ ⟨fun ⟨P, hP, ha⟩ ↦ ⟨P, hP.ne_zero, ha⟩, ?_⟩
  rintro ⟨P, hP, ha⟩
  refine ⟨Polynomial.C P.leadingCoeff⁻¹ * P, ?_, ?_⟩
  · rw [mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hP
  · rw [map_mul, mul_apply_eq_comp, ha, map_zero]

end LocallyFiniteField

end Derivation

namespace Derivation

section Conjugation

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

@[simp]
theorem conjAlgEquiv_symm_conjAlgEquiv (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    (D.conjAlgEquiv e).conjAlgEquiv e.symm = D := by
  ext a; simp

end Conjugation

end Derivation

namespace AlgEquiv

section Conjugation

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- Intertwining a derivation along `e : A ≃ₐ[R] B` preserves local finiteness. -/
theorem isLocallyFiniteDeriv_derivation_iff (e : A ≃ₐ[R] B) {D : Derivation R A A}
    {E : Derivation R B B} (he : ∀ a : A, e (D a) = E (e a)) :
    D.IsLocallyFiniteDeriv ↔ E.IsLocallyFiniteDeriv := by
  have he_symm : ∀ b : B, e.symm (E b) = D (e.symm b) := fun b ↦
    e.injective (by rw [e.apply_symm_apply, he (e.symm b), e.apply_symm_apply])
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · have hb := (h (e.symm b)).map (e : A →ₗ[R] B) he
    simpa only [toLinearMap_apply, apply_symm_apply] using hb
  · have ha := (h (e a)).map (e.symm : B →ₗ[R] A) he_symm
    simpa only [toLinearMap_apply, symm_apply_apply] using ha

/-- `ρ ∈ Aut_R(A)` belongs to `D.autIsotropySubgroup` iff its conjugate belongs to
`(D.conjAlgEquiv e).autIsotropySubgroup`. -/
theorem conj_mem_autIsotropySubgroup_iff (e : A ≃ₐ[R] B) (D : Derivation R A A) (ρ : A ≃ₐ[R] A) :
    (e.symm.trans (ρ.trans e)) ∈ (D.conjAlgEquiv e).autIsotropySubgroup ↔
      ρ ∈ D.autIsotropySubgroup := by
  simp only [Derivation.mem_autIsotropySubgroup_iff, AlgEquiv.trans_apply,
    Derivation.conjAlgEquiv_apply]
  refine ⟨fun h a ↦ e.injective ?_, fun h b ↦ ?_⟩
  · have hb := h (e a)
    simpa only [symm_apply_apply] using hb
  · simp only [symm_apply_apply]
    exact congrArg e (h (e.symm b))

end Conjugation

end AlgEquiv

namespace Derivation

section ConjugationLocallyFinite

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- Conjugating a derivation by an `AlgEquiv` preserves and reflects local finiteness. -/
@[simp]
theorem isLocallyFiniteDeriv_conjAlgEquiv_iff (D : Derivation R A A) (e : A ≃ₐ[R] B) :
    (D.conjAlgEquiv e).IsLocallyFiniteDeriv ↔ D.IsLocallyFiniteDeriv :=
  (e.isLocallyFiniteDeriv_derivation_iff fun a ↦ by simp).symm

end ConjugationLocallyFinite

end Derivation

/-! ### 2. Euler derivations, Zhao's theorem, isotropy condition, and constant subalgebras -/

namespace AddMonoidAlgebra

open scoped Matrix

private theorem derivation_ext_single {R M : Type*} [CommRing R] [AddCommMonoid M]
    {D₁ D₂ : Derivation R (AddMonoidAlgebra R M) (AddMonoidAlgebra R M)}
    (h : ∀ m r, D₁ (single m r) = D₂ (single m r)) : D₁ = D₂ :=
  Derivation.coe_injective <|
    congrArg (DFunLike.coe : (AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M) → _) <|
      lhom_ext' fun m ↦ LinearMap.ext (h m)

section EulerDerivations

variable (R : Type*) {ι : Type*} [CommRing R]

/-- Formal partial derivative `∂/∂x_i` on the multivariate Laurent polynomial algebra
`AddMonoidAlgebra R (ι → ℤ)`. -/
noncomputable def laurentPartialDeriv [DecidableEq ι] (i : ι) :
    Derivation R (AddMonoidAlgebra R (ι → ℤ)) (AddMonoidAlgebra R (ι → ℤ)) :=
  let L : AddMonoidAlgebra R (ι → ℤ) →ₗ[R] AddMonoidAlgebra R (ι → ℤ) :=
    (Finsupp.lsum R fun α : ι → ℤ ↦
      ((α i : R) • lsingle (R := R) (α - Pi.single i 1))).comp
        (coeffLinearEquiv R).toLinearMap
  Derivation.mk' L fun f₁ f₂ ↦ by
    have hs (α : ι → ℤ) (r : R) :
        L (single α r) = single (α - Pi.single i 1) (r * (α i : R)) := by
      simp [L, smul_single, mul_comm]
    induction f₁ using induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ => rw [add_mul, map_add, map_add, ha₁, ha₂, add_smul, smul_add]; abel
    | single α₁ r₁ =>
      induction f₂ using induction_linear with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, hb₁, hb₂, smul_add, add_smul]; abel
      | single α₂ r₂ =>
        rw [single_mul_single, hs, hs, hs]
        simp only [smul_eq_mul, single_mul_single]
        have h₁ : α₁ + (α₂ - Pi.single i 1) = α₁ + α₂ - Pi.single i 1 := by abel
        have h₂ : α₂ + (α₁ - Pi.single i 1) = α₁ + α₂ - Pi.single i 1 := by abel
        rw [h₁, h₂, ← single_add]
        congr 1
        simp only [Pi.add_apply, Int.cast_add]
        ring

@[simp, grind =]
theorem laurentPartialDeriv_single [DecidableEq ι] (i : ι) (α : ι → ℤ) (c : R) :
    laurentPartialDeriv R i (single α c) = single (α - Pi.single i 1) (c * (α i : R)) := by
  simp [laurentPartialDeriv, smul_single, mul_comm]

@[simp, grind =]
theorem laurentPartialDeriv_laurentX [DecidableEq ι] (i j : ι) :
    laurentPartialDeriv R i (laurentX R j) = if j = i then 1 else 0 := by
  rw [laurentX_def, laurentPartialDeriv_single, one_mul]
  split_ifs with h
  · subst h; rw [Pi.single_eq_same, Int.cast_one, sub_self, one_def]
  · rw [Pi.single_eq_of_ne (Ne.symm h), Int.cast_zero, single_zero]

/-- The `i`-th Euler derivation `E_i = x_i ∂/∂x_i` on `AddMonoidAlgebra R (ι → ℤ)`. -/
noncomputable def laurentEulerDeriv [DecidableEq ι] (i : ι) :
    Derivation R (AddMonoidAlgebra R (ι → ℤ)) (AddMonoidAlgebra R (ι → ℤ)) :=
  laurentX R i • laurentPartialDeriv R i

/-- Definitional unfolding of `AddMonoidAlgebra.laurentEulerDeriv`. -/
theorem laurentEulerDeriv_def [DecidableEq ι] (i : ι) :
    laurentEulerDeriv R i = laurentX R i • laurentPartialDeriv R i := rfl

@[simp, grind =]
theorem laurentEulerDeriv_single [DecidableEq ι] (i : ι) (α : ι → ℤ) (c : R) :
    laurentEulerDeriv R i (single α c) = single α (c * (α i : R)) := by
  rw [laurentEulerDeriv_def, smul_apply, smul_eq_mul, laurentX_def,
    laurentPartialDeriv_single, single_mul_single, add_sub_cancel, one_mul]

@[simp, grind =]
theorem laurentEulerDeriv_laurentX [DecidableEq ι] (i j : ι) :
    laurentEulerDeriv R i (laurentX R j) = if j = i then laurentX R j else 0 := by
  rw [laurentX_def, laurentEulerDeriv_single, one_mul]
  split_ifs with h
  · subst h; rw [Pi.single_eq_same, Int.cast_one]
  · rw [Pi.single_eq_of_ne (Ne.symm h), Int.cast_zero, single_zero]

/-- Weighted Euler derivation `D_μ = ∑ i, μ_i E_i` on `AddMonoidAlgebra R (ι → ℤ)`, sending
`x^α` to `(∑ i, μ_i α_i) x^α`. -/
noncomputable def laurentWeightedEulerDeriv [Fintype ι] (μ : ι → R) :
    Derivation R (AddMonoidAlgebra R (ι → ℤ)) (AddMonoidAlgebra R (ι → ℤ)) :=
  let w : (ι → ℤ) → R := fun α ↦ ∑ i : ι, μ i * (α i : R)
  let L : AddMonoidAlgebra R (ι → ℤ) →ₗ[R] AddMonoidAlgebra R (ι → ℤ) :=
    (Finsupp.lsum R fun α : ι → ℤ ↦ w α • lsingle (R := R) α).comp
      (coeffLinearEquiv R).toLinearMap
  Derivation.mk' L fun f₁ f₂ ↦ by
    have hs (α : ι → ℤ) (r : R) : L (single α r) = single α (r * w α) := by
      simp [L, smul_single, mul_comm]
    induction f₁ using induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ => rw [add_mul, map_add, map_add, ha₁, ha₂, add_smul, smul_add]; abel
    | single α₁ r₁ =>
      induction f₂ using induction_linear with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, hb₁, hb₂, smul_add, add_smul]; abel
      | single α₂ r₂ =>
        rw [single_mul_single, hs, hs, hs]
        simp only [smul_eq_mul, single_mul_single, add_comm α₂ α₁, ← single_add]
        congr 1
        simp only [w, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
        ring

@[simp, grind =]
theorem laurentWeightedEulerDeriv_single [Fintype ι] (μ : ι → R) (α : ι → ℤ) (c : R) :
    laurentWeightedEulerDeriv R μ (single α c) = single α (c * ∑ i : ι, μ i * (α i : R)) := by
  simp [laurentWeightedEulerDeriv, smul_single, mul_comm]

/-- Monic monomial evaluation `D_μ(x^α) = (∑ i, μ_i α_i) • x^α`. -/
theorem laurentWeightedEulerDeriv_single_one [Fintype ι] (μ : ι → R) (α : ι → ℤ) :
    laurentWeightedEulerDeriv R μ (single α 1) = (∑ i : ι, μ i * (α i : R)) • single α 1 := by
  rw [laurentWeightedEulerDeriv_single, one_mul, smul_single, smul_eq_mul, mul_one]

@[simp, grind =]
theorem laurentWeightedEulerDeriv_laurentX [Fintype ι] [DecidableEq ι] (μ : ι → R) (i : ι) :
    laurentWeightedEulerDeriv R μ (laurentX R i) = μ i • laurentX R i := by
  rw [laurentX_def, laurentWeightedEulerDeriv_single_one]
  simp [Pi.single_apply]

/-- Sum decomposition `D_μ = ∑ i, μ_i • E_i`. -/
theorem laurentWeightedEulerDeriv_eq_sum [Fintype ι] [DecidableEq ι] (μ : ι → R) :
    laurentWeightedEulerDeriv R μ = ∑ i : ι, μ i • laurentEulerDeriv R i := by
  refine derivation_ext_single fun α c ↦ ?_
  have hsum (s : Finset ι) :
      (∑ i ∈ s, μ i • laurentEulerDeriv R i) (single α c) =
        single α (∑ i ∈ s, μ i * (c * (α i : R))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply, ih, smul_apply,
        laurentEulerDeriv_single, smul_single, smul_eq_mul, single_add]
  rw [laurentWeightedEulerDeriv_single, hsum Finset.univ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem laurentWeightedEulerDeriv_zero [Fintype ι] :
    laurentWeightedEulerDeriv R (0 : ι → R) = 0 := by
  refine derivation_ext_single fun α c ↦ by simp

/-- Weight additivity `D_{μ + ν} = D_μ + D_ν`. -/
theorem laurentWeightedEulerDeriv_add [Fintype ι] (μ ν : ι → R) :
    laurentWeightedEulerDeriv R (μ + ν) =
      laurentWeightedEulerDeriv R μ + laurentWeightedEulerDeriv R ν := by
  refine derivation_ext_single fun α c ↦ ?_
  simp only [laurentWeightedEulerDeriv_single, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    mul_add, add_apply, ← single_add]

/-- Scalar linearity `D_{r • μ} = r • D_μ`. -/
theorem laurentWeightedEulerDeriv_smul [Fintype ι] (r : R) (μ : ι → R) :
    laurentWeightedEulerDeriv R (r • μ) = r • laurentWeightedEulerDeriv R μ := by
  refine derivation_ext_single fun α c ↦ ?_
  simp only [laurentWeightedEulerDeriv_single, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, smul_apply, smul_single]
  congr 1
  ring

/-- Over any commutative ring `R`, `laurentWeightedEulerDeriv R μ = 0 ↔ μ = 0`. -/
theorem laurentWeightedEulerDeriv_eq_zero_iff [Fintype ι] {μ : ι → R} :
    laurentWeightedEulerDeriv R μ = 0 ↔ μ = 0 := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ laurentWeightedEulerDeriv_zero R⟩
  have hx := congrArg (fun f : AddMonoidAlgebra R (ι → ℤ) ↦ f.coeff (Pi.single i 1))
    (Derivation.congr_fun h (single (Pi.single i (1 : ℤ)) (1 : R)))
  rw [laurentWeightedEulerDeriv_single, one_mul, coeff_single, Finsupp.single_eq_same,
    FunLike.coe_zero, Pi.zero_apply, coeff_zero, zero_apply,
    Fintype.sum_eq_single i (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, Int.cast_zero, mul_zero]),
    Pi.single_eq_same, Int.cast_one, mul_one] at hx
  exact hx

/-- Over any commutative ring `R`, `μ ↦ laurentWeightedEulerDeriv R μ` is injective. -/
theorem laurentWeightedEulerDeriv_injective [Fintype ι] :
    Function.Injective (laurentWeightedEulerDeriv R (ι := ι)) := fun μ ν h ↦ by
  have hsub : laurentWeightedEulerDeriv R (μ - ν) = 0 := by
    rw [sub_eq_add_neg, laurentWeightedEulerDeriv_add, ← neg_one_smul R ν,
      laurentWeightedEulerDeriv_smul, neg_one_smul, h, add_neg_cancel]
  exact sub_eq_zero.mp ((laurentWeightedEulerDeriv_eq_zero_iff R).mp hsub)

/-- Coefficient formula for `laurentWeightedEulerDeriv R μ` on any Laurent polynomial. -/
@[simp, grind =]
theorem coeff_laurentWeightedEulerDeriv [Fintype ι] (μ : ι → R)
    (f : AddMonoidAlgebra R (ι → ℤ)) (α : ι → ℤ) :
    (laurentWeightedEulerDeriv R μ f).coeff α = f.coeff α * ∑ i : ι, μ i * (α i : R) := by
  classical
  induction f using induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, coeff_add, coeff_add, add_apply, add_apply, ha, hb, add_mul]
  | single β r =>
    rw [laurentWeightedEulerDeriv_single, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

/-- Iterated action of `laurentWeightedEulerDeriv R μ` on a monomial `single α c`. -/
@[simp]
theorem iterate_laurentWeightedEulerDeriv_single [Fintype ι] (μ : ι → R) (m : ℕ) (α : ι → ℤ)
    (c : R) :
    (⇑(laurentWeightedEulerDeriv R μ))^[m] (single α c) =
      single α (c * (∑ i : ι, μ i * (α i : R)) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, laurentWeightedEulerDeriv_single, pow_succ, mul_assoc]

private theorem laurentWeightedEulerDeriv_sub_smul_support_subset [Fintype ι] (μ : ι → R) (w₀ : R)
    (s : Finset (ι → ℤ)) (g : AddMonoidAlgebra R (ι → ℤ)) (hg : g.coeff.support ⊆ s) :
    ((laurentWeightedEulerDeriv R μ g - w₀ • g).coeff.support) ⊆ s := by
  intro β hβ
  rw [Finsupp.mem_support_iff, coeff_sub, coeff_smul, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_laurentWeightedEulerDeriv] at hβ
  have hsupp : g.coeff β ≠ 0 := by
    intro h0
    apply hβ
    simp [h0]
  exact hg (Finsupp.mem_support_iff.mpr hsupp)

private theorem aeval_prod_sub_laurentWeightedEulerDeriv [Fintype ι] (μ : ι → R)
    (s : Finset (ι → ℤ)) :
    ∀ g : AddMonoidAlgebra R (ι → ℤ), g.coeff.support ⊆ s →
      Polynomial.aeval (laurentWeightedEulerDeriv R μ).toLinearMap
        (∏ α ∈ s, (Polynomial.X - Polynomial.C (∑ i : ι, μ i * (α i : R)))) g = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have hg0 : g = 0 := by
      ext β
      by_contra h
      exact Finset.notMem_empty β (hg (Finsupp.mem_support_iff.mpr h))
    rw [hg0, map_zero]
  | insert α s hα ih =>
    intro g hg
    let w : (ι → ℤ) → R := fun β ↦ ∑ i : ι, μ i * (β i : R)
    let T := laurentWeightedEulerDeriv R μ
    let P_s : Polynomial R := ∏ β ∈ s, (Polynomial.X - Polynomial.C (w β))
    have hprod : (∏ β ∈ insert α s, (Polynomial.X - Polynomial.C (w β))) =
        P_s * (Polynomial.X - Polynomial.C (w α)) := by
      rw [Finset.prod_insert hα, mul_comm]
    rw [hprod, map_mul, mul_apply_eq_comp]
    let g_α : AddMonoidAlgebra R (ι → ℤ) := single α (g.coeff α)
    let g' : AddMonoidAlgebra R (ι → ℤ) := g - g_α
    have hsplit : g = g_α + g' := (add_sub_cancel g_α g).symm
    have hkill :
        Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C (w α)) g_α = 0 := by
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply]
      change T g_α - w α • g_α = 0
      rw [sub_eq_zero, laurentWeightedEulerDeriv_single, smul_single, smul_eq_mul, mul_comm]
    have hg' : g'.coeff.support ⊆ s := by
      intro β hβ
      rw [Finsupp.mem_support_iff, coeff_sub, FunLike.coe_sub, Pi.sub_apply] at hβ
      rcases eq_or_ne β α with rfl | hne
      · simp [g_α] at hβ
      · have hmem : β ∈ insert α s :=
          hg (Finsupp.mem_support_iff.mpr fun h0 ↦ hβ (by simp [g_α, coeff_single, hne.symm, h0]))
        exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hstep_supp :
        (Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C (w α)) g').coeff.support ⊆
          s := by
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply]
      change (T g' - w α • g').coeff.support ⊆ s
      exact laurentWeightedEulerDeriv_sub_smul_support_subset R μ (w α) s g' hg'
    have hkill' :
        Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C (w α)) g =
          Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C (w α)) g' := by
      rw [hsplit, map_add, hkill, zero_add]
    rw [hkill']
    exact ih _ hstep_supp

/-- Every weighted Euler derivation `laurentWeightedEulerDeriv R μ` is locally finite over any
commutative ring `R`. -/
theorem laurentWeightedEulerDeriv_isLocallyFiniteDeriv [Fintype ι] (μ : ι → R) :
    (laurentWeightedEulerDeriv R μ).IsLocallyFiniteDeriv := by
  rw [Derivation.isLocallyFiniteDeriv_iff_exists_monic_aeval_eq_zero]
  intro f
  refine ⟨∏ α ∈ f.coeff.support, (Polynomial.X - Polynomial.C (∑ i : ι, μ i * (α i : R))),
    Polynomial.monic_prod_X_sub_C _ _, ?_⟩
  exact aeval_prod_sub_laurentWeightedEulerDeriv R μ f.coeff.support f Set.Subset.rfl

/-- Conjugating a weighted Euler derivation by `laurentAut scale M` pulls the weight vector back
by `Mᵀ`, i.e., `(laurentAut scale M)⁻¹ ∘ D_μ ∘ laurentAut scale M = D_{μ^T M}`. -/
theorem conjAlgEquiv_laurentAut_laurentWeightedEulerDeriv [Fintype ι] [DecidableEq ι]
    (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) (μ : ι → R) :
    (laurentWeightedEulerDeriv R μ).conjAlgEquiv (laurentAut scale M).symm =
      laurentWeightedEulerDeriv R (Matrix.vecMul μ (M.val.map Int.cast)) := by
  refine derivation_ext_single fun α c ↦ ?_
  rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm, laurentAut_single, smul_single,
    smul_eq_mul, mul_one, laurentWeightedEulerDeriv_single, laurentWeightedEulerDeriv_single]
  have hdot : (∑ i : ι, μ i * ((M.val *ᵥ α) i : R)) =
      ∑ j : ι, Matrix.vecMul μ (M.val.map Int.cast) j * (α j : R) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMul, Int.cast_sum, Int.cast_mul,
      Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot]
  have hr : ((laurentAut scale M).symm
      (single (M.val *ᵥ α) (c * (scalePow scale α : R) *
        ∑ j : ι, Matrix.vecMul μ (M.val.map Int.cast) j * (α j : R)))) =
      ((c * ∑ j : ι, Matrix.vecMul μ (M.val.map Int.cast) j * (α j : R)) •
        ((laurentAut scale M).symm ((scalePow scale α : R) • single (M.val *ᵥ α) 1))) := by
    rw [← map_smul, smul_single, smul_single, smul_eq_mul, smul_eq_mul, mul_one]
    congr 2
    ring
  rw [hr, ← one_mul (scalePow scale α : R), ← laurentAut_single (R := R) scale M α 1,
    AlgEquiv.symm_apply_apply, smul_single, smul_eq_mul, mul_one]

end EulerDerivations

/-! ### 3. Zhao's classification theorem in characteristic zero -/

section ZhaoTheorem

private lemma coeff_single_mul {k M : Type*} [CommSemiring k] [AddCommGroup M]
    (γ δ : M) (r₀ : k) (h : AddMonoidAlgebra k M) :
    (single γ r₀ * h).coeff δ = r₀ * h.coeff (δ - γ) := by
  classical
  induction h using induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mul_add, coeff_add, coeff_add, add_apply, add_apply, ha, hb, mul_add]
  | single s r =>
    rw [single_mul_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have heq : δ = γ + s ↔ δ - γ = s :=
      ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [← h, add_sub_cancel]⟩
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · simp

private lemma deriv_fin_no_positive_lex_support {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (D : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ)))
    (hD : D.IsLocallyFiniteDeriv)
    (g : (Fin n → ℤ) →+ AddMonoidAlgebra k (Fin n → ℤ))
    (hg : ∀ α c, D (single α c) = c • (single α 1 * g α))
    (S : Finset (Fin n → ℤ)) (hS_mem : ∀ α, (g α).coeff.support ⊆ S)
    (v : Fin n → ℤ) (hv_pos : toLex (0 : Fin n → ℤ) < toLex v)
    (hv_max : ∀ s ∈ S, toLex s ≤ toLex v)
    (hv_mem : ∃ i₀ : Fin n, v ∈ (g (Pi.single i₀ 1)).coeff.support) :
    False := by
  obtain ⟨i₀, hi₀⟩ := hv_mem
  let L : (Fin n → ℤ) →+ k :=
    { toFun := fun α ↦ (g α).coeff v
      map_zero' := by simp
      map_add' := fun α β ↦ by rw [map_add, coeff_add, add_apply] }
  have hLi₀ : L (Pi.single i₀ 1) ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  have hiter (β : Fin n → ℤ) (m : ℕ) :
      (∀ γ ∈ ((⇑D)^[m] (single β 1)).coeff.support, toLex γ ≤ toLex (β + m • v)) ∧
        ((⇑D)^[m] (single β 1)).coeff (β + m • v) =
          ∏ j ∈ Finset.range m, L (β + j • v) := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_smul, add_zero, Finset.range_zero,
        Finset.prod_empty]
      refine ⟨fun γ hγ ↦ ?_, by simp⟩
      have hγβ : γ = β := by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hγ) (Finsupp.single_eq_of_ne hne)
      subst hγβ; exact le_rfl
    | succ m ih =>
      set f := (⇑D)^[m] (single β 1)
      have hf_sum : f = ∑ γ ∈ f.coeff.support, single γ (f.coeff γ) := by
        simpa [Finsupp.sum] using (f.sum_coeff_single).symm
      have hDf : D f = ∑ γ ∈ f.coeff.support, f.coeff γ • (single γ 1 * g γ) := by
        conv_lhs => rw [hf_sum, map_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [hg γ (f.coeff γ)]
      have hsupp : ∀ δ ∈ (D f).coeff.support, toLex δ ≤ toLex (β + (m + 1) • v) := by
        intro δ hδ
        rw [hDf, Finsupp.mem_support_iff, coeff_sum, FunLike.coe_sum, Finset.sum_apply] at hδ
        obtain ⟨γ, hγf, hγnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
        rw [coeff_smul_apply, smul_eq_mul, coeff_single_mul, one_mul] at hγnz
        have hsmem : δ - γ ∈ S :=
          hS_mem γ (Finsupp.mem_support_iff.mpr fun h0 ↦ hγnz (by simp [h0]))
        have hle1 : toLex γ ≤ toLex (β + m • v) := ih.1 γ hγf
        have hle2 : toLex (δ - γ) ≤ toLex v := hv_max (δ - γ) hsmem
        have hsum : toLex γ + toLex (δ - γ) ≤ toLex (β + m • v) + toLex v :=
          add_le_add hle1 hle2
        have hvec1 : toLex γ + toLex (δ - γ) = toLex δ := by
          change γ + (δ - γ) = δ
          rw [add_sub_cancel]
        have hvec2 : toLex (β + m • v) + toLex v = toLex (β + (m + 1) • v) := by
          change β + m • v + v = β + (m + 1) • v
          rw [add_nsmul, one_smul, add_assoc]
        rwa [hvec1, hvec2] at hsum
      have hcoeff : (D f).coeff (β + (m + 1) • v) =
          ∏ j ∈ Finset.range (m + 1), L (β + j • v) := by
        rw [hDf, coeff_sum, FunLike.coe_sum, Finset.sum_apply, Finset.prod_range_succ,
          ← ih.2, Finset.sum_eq_single (β + m • v)]
        · rw [coeff_smul_apply, smul_eq_mul, coeff_single_mul, one_mul,
            show β + (m + 1) • v - (β + m • v) = v by
              rw [add_nsmul, one_smul]; abel]
          rfl
        · intro γ hγf hne
          rw [coeff_smul_apply, smul_eq_mul, coeff_single_mul, one_mul]
          by_cases hzero : (g γ).coeff (β + (m + 1) • v - γ) = 0
          · exact mul_eq_zero_of_right _ hzero
          · exfalso
            have hs : toLex (β + (m + 1) • v - γ) ≤ toLex v :=
              hv_max _ (hS_mem γ (Finsupp.mem_support_iff.mpr hzero))
            have hle_back : toLex (β + m • v) ≤ toLex γ := by
              have h1 := add_le_add_right hs (toLex γ)
              have h2L : toLex γ + toLex (β + (m + 1) • v - γ) =
                  toLex v + toLex (β + m • v) := by
                change γ + (β + (m + 1) • v - γ) = v + (β + m • v)
                rw [add_sub_cancel, add_nsmul, one_smul, add_comm v, add_assoc]
              have h2R : toLex γ + toLex v = toLex v + toLex γ := by
                change γ + v = v + γ
                exact add_comm γ v
              exact le_of_add_le_add_left (h2R ▸ h2L ▸ h1)
            exact hne (toLex.injective (le_antisymm (ih.1 γ hγf) hle_back))
        · intro hnot
          have hc0 : f.coeff (β + m • v) = 0 := Finsupp.notMem_support_iff.mp hnot
          rw [coeff_smul_apply, smul_eq_mul, hc0, zero_mul]
      rw [Function.iterate_succ_apply']
      exact ⟨hsupp, hcoeff⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → ℤ, ∀ j : ℕ, L (β + j • v) ≠ 0 := by
    by_cases hall : ∀ j : ℕ, L (Pi.single i₀ 1 + j • v) ≠ 0
    · exact ⟨Pi.single i₀ 1, hall⟩
    · push Not at hall
      obtain ⟨k₀, hk₀⟩ := hall
      have hLv : L v ≠ 0 := by
        intro h0
        apply hLi₀
        rw [map_add, map_nsmul, h0, smul_zero, add_zero] at hk₀
        exact hk₀
      refine ⟨Pi.single i₀ 1 + (k₀ + 1) • v, fun j ↦ ?_⟩
      have hadd : Pi.single i₀ 1 + (k₀ + 1) • v + j • v =
          (Pi.single i₀ 1 + k₀ • v) + (j + 1) • v := by
        rw [add_nsmul, one_smul, add_nsmul, one_smul]; abel
      rw [hadd, map_add, hk₀, zero_add, map_nsmul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) hLv
  obtain ⟨N, hN_pos, a, hrel⟩ :=
    PaperLib.LinearMap.isEndoFinite_iff_exists_pos_pow_eq_sum.mp (hD (single β 1))
  have hpow_it (m : ℕ) : (D.toLinearMap ^ m) (single β 1) = (⇑D)^[m] (single β 1) := by
    rw [_root_.pow_apply_eq_iterate]
    rfl
  simp_rw [hpow_it] at hrel
  have hLHS : ((⇑D)^[N] (single β 1)).coeff (β + N • v) ≠ 0 := by
    rw [(hiter β N).2]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j
  have hRHS : (∑ j ∈ Finset.range N, a j • (⇑D)^[j] (single β 1)).coeff (β + N • v) = 0 := by
    rw [coeff_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [coeff_smul_apply, smul_eq_mul]
    have hjlt : j < N := Finset.mem_range.mp hj
    have hlt : toLex (β + j • v) < toLex (β + N • v) := by
      obtain ⟨idx, hidx_eq, hidx_pos⟩ := hv_pos
      change (0 : ℤ) < v idx at hidx_pos
      refine ⟨idx, fun l hl ↦ ?_, ?_⟩
      · have hvl : v l = 0 := by
          have h0 := hidx_eq l hl
          change (0 : ℤ) = v l at h0
          exact h0.symm
        change β l + j • v l = β l + N • v l
        simp [hvl]
      · change β idx + (j : ℤ) * v idx < β idx + (N : ℤ) * v idx
        have hjN : (j : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hjlt
        nlinarith
    have hnot : β + N • v ∉ ((⇑D)^[j] (single β 1)).coeff.support := fun hmem ↦
      not_le_of_gt hlt ((hiter β j).1 _ hmem)
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  exact hLHS (hrel ▸ hRHS)

private theorem isLocallyFinite_fin_implies_exists_eq {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (D : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ)))
    (hD : D.IsLocallyFiniteDeriv) :
    ∃ μ : Fin n → k, D = laurentWeightedEulerDeriv k μ := by
  let gOf (E : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ))) :
      (Fin n → ℤ) →+ AddMonoidAlgebra k (Fin n → ℤ) :=
    { toFun := fun α ↦ single (-α) 1 * E (single α 1)
      map_zero' := by rw [neg_zero, ← one_def, one_mul, E.map_one_eq_zero]
      map_add' := fun α β ↦ by
        have hadd : single (α + β) (1 : k) = single α 1 * single β 1 := by
          rw [single_mul_single, mul_one]
        have hneg : single (-(α + β)) (1 : k) = single (-α) 1 * single (-β) 1 := by
          rw [single_mul_single, mul_one, neg_add]
        have h1 : single (-α) (1 : k) * single α 1 = 1 := by
          rw [single_mul_single, neg_add_cancel, mul_one, one_def]
        have h2 : single (-β) (1 : k) * single β 1 = 1 := by
          rw [single_mul_single, neg_add_cancel, mul_one, one_def]
        rw [hadd, hneg, E.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
        calc
          single (-α) 1 * single (-β) 1 * (single α 1 * E (single β 1)) +
              single (-α) 1 * single (-β) 1 * (single β 1 * E (single α 1))
            = (single (-α) 1 * single α 1) * (single (-β) 1 * E (single β 1)) +
                (single (-β) 1 * single β 1) * (single (-α) 1 * E (single α 1)) := by ring
          _ = single (-β) 1 * E (single β 1) + single (-α) 1 * E (single α 1) := by
                rw [h1, h2, one_mul, one_mul]
          _ = single (-α) 1 * E (single α 1) + single (-β) 1 * E (single β 1) := add_comm _ _ }
  have hsingle (E : Derivation k (AddMonoidAlgebra k (Fin n → ℤ)) (AddMonoidAlgebra k (Fin n → ℤ)))
      (α : Fin n → ℤ) (c : k) : E (single α c) = c • (single α 1 * gOf E α) := by
    have hmul : single α (1 : k) * single (-α) 1 = 1 := by
      rw [single_mul_single, add_neg_cancel, mul_one, one_def]
    calc
      E (single α c)
        = E (c • single α 1) := by rw [smul_single, smul_eq_mul, mul_one]
      _ = c • (1 * E (single α 1)) := by rw [E.map_smul, one_mul]
      _ = c • ((single α 1 * single (-α) 1) * E (single α 1)) := by rw [hmul]
      _ = c • (single α 1 * gOf E α) := by rw [mul_assoc]; rfl
  let g := gOf D
  let S : Finset (Fin n → ℤ) :=
    (Finset.univ : Finset (Fin n)).biUnion fun i ↦ (g (Pi.single i 1)).coeff.support
  have hS_mem : ∀ α : Fin n → ℤ, (g α).coeff.support ⊆ S := by
    intro α γ hγ
    have hα : α = ∑ i : Fin n, α i • Pi.single i (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hgα : g α = ∑ i : Fin n, α i • g (Pi.single i 1) := by
      conv_lhs => rw [hα, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_zsmul g (α i) _
    rw [Finsupp.mem_support_iff, hgα, coeff_sum, FunLike.coe_sum, Finset.sum_apply] at hγ
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have hi' : (g (Pi.single i 1)).coeff γ ≠ 0 := fun h0 ↦ hi (by
      rw [coeff_smul_apply, h0, smul_zero])
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hi'⟩
  have hS_zero : ∀ s ∈ S, s = 0 := by
    by_contra hnz
    push Not at hnz
    by_cases hpos : ∃ s ∈ S, toLex (0 : Fin n → ℤ) < toLex s
    · have hS_ne : (S.image toLex).Nonempty := by
        obtain ⟨s, hs, _⟩ := hpos
        exact ⟨toLex s, Finset.mem_image_of_mem _ hs⟩
      obtain ⟨v, hvS, hvm⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image toLex) hS_ne)
      have hv_max : ∀ s ∈ S, toLex s ≤ toLex v := fun s hs ↦ by
        rw [hvm]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs)
      obtain ⟨s, hs, hspos⟩ := hpos
      have hv_pos : toLex (0 : Fin n → ℤ) < toLex v := lt_of_lt_of_le hspos (hv_max s hs)
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_biUnion.mp hvS
      exact deriv_fin_no_positive_lex_support D hD g (hsingle D) S hS_mem v hv_pos hv_max
        ⟨i₀, hi₀⟩
    · push Not at hpos
      obtain ⟨s₀, hs₀, hs₀_ne⟩ := hnz
      have hs₀_neg : toLex s₀ < toLex (0 : Fin n → ℤ) :=
        lt_of_le_of_ne (not_lt.mp (hpos s₀ hs₀)) fun h ↦ hs₀_ne (toLex.injective h)
      let σ := laurentAut (R := k) (1 : Fin n → kˣ) (-1 : Matrix.GeneralLinearGroup (Fin n) ℤ)
      let D' := D.conjAlgEquiv σ
      have hD' : D'.IsLocallyFiniteDeriv := (D.isLocallyFiniteDeriv_conjAlgEquiv_iff σ).mpr hD
      have hσ_single (β : Fin n → ℤ) (r : k) : σ (single β r) = single (-β) r := by
        change laurentAut (R := k) 1 (-1 : Matrix.GeneralLinearGroup (Fin n) ℤ) (single β r) = _
        rw [laurentAut_single, scalePow_one, Units.val_one, mul_one]
        have hm : ((-1 : Matrix.GeneralLinearGroup (Fin n) ℤ).val) *ᵥ β = -β := by
          ext i
          change ((-1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ β) i = (-β) i
          simp [Matrix.neg_mulVec, Matrix.one_mulVec]
        rw [hm, smul_single, smul_eq_mul, mul_one]
      have hσ_symm_single (α : Fin n → ℤ) (r : k) : σ.symm (single α r) = single (-α) r :=
        σ.symm_apply_eq.mpr (by rw [hσ_single, neg_neg])
      have hg'_eq (α : Fin n → ℤ) : gOf D' α = -σ (g α) := by
        have hstep : gOf D' α = σ (single α 1 * D (single (-α) 1)) := by
          change single (-α) 1 * (D.conjAlgEquiv σ) (single α 1) = _
          rw [Derivation.conjAlgEquiv_apply]
          calc
            single (-α) (1 : k) * σ (D (σ.symm (single α 1)))
              = σ (single α 1) * σ (D (σ.symm (single α 1))) := by rw [hσ_single α 1]
            _ = σ (single α 1) * σ (D (single (-α) 1)) := by rw [hσ_symm_single α 1]
            _ = σ (single α 1 * D (single (-α) 1)) := (map_mul _ _ _).symm
        have hgneg : single α (1 : k) * D (single (-α) 1) = g (-α) := by
          change _ = gOf D (-α)
          simp [gOf]
        rw [hstep, hgneg, g.map_neg, map_neg]
      have hcoeff_σ (f : AddMonoidAlgebra k (Fin n → ℤ)) (γ : Fin n → ℤ) :
          (σ f).coeff γ = f.coeff (-γ) := by
        induction f using induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, coeff_add, coeff_add, add_apply, add_apply, ha, hb]
        | single δ r =>
          rw [hσ_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
          have heq : γ = -δ ↔ -γ = δ :=
            ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (heq.mp h1) h2
          · exact absurd (heq.mpr h2) h1
          · rfl
      have hcoeff_g' (α γ : Fin n → ℤ) : (gOf D' α).coeff γ = -(g α).coeff (-γ) := by
        rw [hg'_eq, coeff_neg, neg_apply, hcoeff_σ]
      let S' : Finset (Fin n → ℤ) := S.image Neg.neg
      have hS'_mem : ∀ α : Fin n → ℤ, (gOf D' α).coeff.support ⊆ S' := by
        intro α γ hγ
        rw [Finsupp.mem_support_iff, hcoeff_g', neg_ne_zero] at hγ
        have hmem : -γ ∈ S := hS_mem α (Finsupp.mem_support_iff.mpr hγ)
        exact Finset.mem_image.mpr ⟨-γ, hmem, neg_neg γ⟩
      have hs₀'_pos : toLex (0 : Fin n → ℤ) < toLex (-s₀) := neg_pos.mpr hs₀_neg
      have hS'_ne : (S'.image toLex).Nonempty :=
        ⟨toLex (-s₀), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hs₀)⟩
      obtain ⟨v', hv'S, hv'm⟩ := Finset.mem_image.mp (Finset.max'_mem (S'.image toLex) hS'_ne)
      have hv'_max : ∀ s' ∈ S', toLex s' ≤ toLex v' := fun s' hs' ↦ by
        rw [hv'm]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs')
      have hv'_pos : toLex (0 : Fin n → ℤ) < toLex v' :=
        lt_of_lt_of_le hs₀'_pos (hv'_max (-s₀) (Finset.mem_image_of_mem _ hs₀))
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hv'S
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_biUnion.mp hwS
      have hi₀' : -w ∈ (gOf D' (Pi.single i₀ 1)).coeff.support := by
        rw [Finsupp.mem_support_iff, hcoeff_g', neg_neg, neg_ne_zero]
        exact Finsupp.mem_support_iff.mp hi₀
      exact deriv_fin_no_positive_lex_support D' hD' (gOf D') (hsingle D') S' hS'_mem (-w)
        hv'_pos hv'_max ⟨i₀, hi₀'⟩
  let μ : Fin n → k := fun i ↦ (g (Pi.single i 1)).coeff 0
  have hgi (i : Fin n) : g (Pi.single i 1) = single 0 (μ i) := by
    ext γ
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with hγ
    · subst hγ; rfl
    · by_contra hne
      exact hγ (hS_zero γ (hS_mem (Pi.single i 1) (Finsupp.mem_support_iff.mpr hne)))
  have hgα (α : Fin n → ℤ) : g α = single 0 (∑ i : Fin n, μ i * (α i : k)) := by
    have hα : α = ∑ i : Fin n, α i • Pi.single i (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc
      g α = ∑ i : Fin n, α i • g (Pi.single i 1) := by
            conv_lhs => rw [hα, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ map_zsmul g (α i) _
      _ = ∑ i : Fin n, single (0 : Fin n → ℤ) (μ i * (α i : k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hgi i, smul_single, zsmul_eq_mul, mul_comm]
      _ = single 0 (∑ i : Fin n, μ i * (α i : k)) := by
            induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, single_add]
  refine ⟨μ, derivation_ext_single fun α c ↦ ?_⟩
  rw [hsingle D α c, hgα α, single_mul_single, add_zero, one_mul, smul_single, smul_eq_mul,
    laurentWeightedEulerDeriv_single]

/-- **Zhao's theorem on locally finite derivations of Laurent polynomial algebras**: over any
characteristic-zero field `k` and finite index set `ι`, a `k`-derivation `D` of
`AddMonoidAlgebra k (ι → ℤ)` is locally finite if and only if `D = laurentWeightedEulerDeriv k μ`
for some weight vector `μ : ι → k`. -/
theorem isLocallyFiniteDeriv_iff_exists_eq_laurentWeightedEulerDeriv {k ι : Type*} [Field k]
    [CharZero k] [Fintype ι]
    (D : Derivation k (AddMonoidAlgebra k (ι → ℤ)) (AddMonoidAlgebra k (ι → ℤ))) :
    D.IsLocallyFiniteDeriv ↔ ∃ μ : ι → k, D = laurentWeightedEulerDeriv k μ := by
  refine ⟨fun hD ↦ ?_, ?_⟩
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let eAdd : (ι → ℤ) ≃+ (Fin (Fintype.card ι) → ℤ) :=
      { toFun := fun α ↦ α ∘ e.symm
        invFun := fun β ↦ β ∘ e
        left_inv := fun α ↦ by ext i; simp
        right_inv := fun β ↦ by ext j; simp
        map_add' := fun _ _ ↦ rfl }
    let Φ : AddMonoidAlgebra k (ι → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin (Fintype.card ι) → ℤ) :=
      domCongr k k eAdd
    have hconj : (D.conjAlgEquiv Φ).IsLocallyFiniteDeriv :=
      (D.isLocallyFiniteDeriv_conjAlgEquiv_iff Φ).mpr hD
    obtain ⟨ν, hν⟩ := isLocallyFinite_fin_implies_exists_eq (D.conjAlgEquiv Φ) hconj
    refine ⟨ν ∘ e, derivation_ext_single fun α c ↦ ?_⟩
    have hD_apply := congrArg (fun E ↦ Φ.symm (E (single (eAdd α) c))) hν
    simp only [Derivation.conjAlgEquiv_apply, laurentWeightedEulerDeriv_single] at hD_apply
    have hΦ_single (γ : ι → ℤ) (r : k) : Φ (single γ r) = single (eAdd γ) r := by
      simp [Φ, domCongr_single]
    have hΦ_symm (γ : ι → ℤ) (r : k) : Φ.symm (single (eAdd γ) r) = single γ r := by
      rw [← hΦ_single, AlgEquiv.symm_apply_apply]
    have hsum : (∑ j : Fin (Fintype.card ι), ν j * (eAdd α j : k)) =
        ∑ i : ι, (ν ∘ e) i * (α i : k) :=
      (Fintype.sum_equiv e (fun i ↦ (ν ∘ e) i * (α i : k))
        (fun j ↦ ν j * (eAdd α j : k)) fun i ↦ by simp [eAdd]).symm
    rw [hΦ_symm, AlgEquiv.symm_apply_apply] at hD_apply
    rw [hD_apply, hΦ_symm, hsum, laurentWeightedEulerDeriv_single]
  · rintro ⟨μ, rfl⟩
    exact laurentWeightedEulerDeriv_isLocallyFiniteDeriv k μ

/-- Over any characteristic-zero field `k` and finite index set `ι`, every locally finite
`k`-derivation `D` of `AddMonoidAlgebra k (ι → ℤ)` equals `laurentWeightedEulerDeriv k μ` for a
unique weight vector `μ : ι → k`. -/
theorem existsUnique_eq_laurentWeightedEulerDeriv_of_isLocallyFiniteDeriv {k ι : Type*} [Field k]
    [CharZero k] [Fintype ι]
    {D : Derivation k (AddMonoidAlgebra k (ι → ℤ)) (AddMonoidAlgebra k (ι → ℤ))}
    (hD : D.IsLocallyFiniteDeriv) :
    ∃! μ : ι → k, D = laurentWeightedEulerDeriv k μ := by
  obtain ⟨μ, hμ⟩ := (isLocallyFiniteDeriv_iff_exists_eq_laurentWeightedEulerDeriv D).mp hD
  exact ⟨μ, hμ, fun ν hν ↦ laurentWeightedEulerDeriv_injective k (hν.symm.trans hμ)⟩

end ZhaoTheorem

/-! ### 4. Isotropy characterization and constant subalgebra -/

section IsotropyAndKernel

variable (R : Type*) {ι : Type*} [CommRing R]

/-- A monomial–matrix automorphism `laurentAut scale M` commutes with
`laurentWeightedEulerDeriv R μ` if and only if `∑ i, μ_i M_{ij} = μ_j` for every `j`. -/
theorem laurentAut_mem_autIsotropySubgroup_iff [Fintype ι] [DecidableEq ι]
    (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) (μ : ι → R) :
    laurentAut scale M ∈ (laurentWeightedEulerDeriv R μ).autIsotropySubgroup ↔
      ∀ j : ι, ∑ i : ι, μ i * (M.val i j : R) = μ j := by
  refine ⟨fun h j ↦ ?_, fun h a ↦ ?_⟩
  · have hx := h (laurentX R j)
    rw [laurentWeightedEulerDeriv_laurentX, map_smul, laurentAut_laurentX, smul_smul,
      Derivation.map_smul, laurentWeightedEulerDeriv_single, smul_single, smul_single,
      smul_eq_mul, smul_eq_mul, mul_one] at hx
    have hcoeff := congrArg (fun f : AddMonoidAlgebra R (ι → ℤ) ↦ f.coeff (M.val.col j)) hx
    simp only [coeff_single, Finsupp.single_eq_same] at hcoeff
    have hcol : ∑ i : ι, μ i * (M.val.col j i : R) = ∑ i : ι, μ i * (M.val i j : R) := rfl
    rw [hcol, one_mul] at hcoeff
    calc
      ∑ i : ι, μ i * (M.val i j : R)
        = (((scale j)⁻¹ : Rˣ) : R) * ((scale j : R) * ∑ i : ι, μ i * (M.val i j : R)) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = (((scale j)⁻¹ : Rˣ) : R) * (μ j * (scale j : R)) := by rw [← hcoeff]
      _ = μ j := by
            rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  · have hvec : Matrix.vecMul μ (M.val.map Int.cast) = μ := by
      ext j
      simpa [Matrix.vecMul, dotProduct] using h j
    have hconj := conjAlgEquiv_laurentAut_laurentWeightedEulerDeriv R scale M μ
    rw [hvec] at hconj
    have hev := congrArg (laurentAut scale M) (Derivation.congr_fun hconj a)
    rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at hev
    exact hev.symm

/-- Matrix formulation of `AddMonoidAlgebra.laurentAut_mem_autIsotropySubgroup_iff`:
`laurentAut scale M ∈ D_μ.autIsotropySubgroup` iff `μ^T M = μ^T`. -/
theorem laurentAut_mem_autIsotropySubgroup_iff_vecMul [Fintype ι] [DecidableEq ι]
    (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) (μ : ι → R) :
    laurentAut scale M ∈ (laurentWeightedEulerDeriv R μ).autIsotropySubgroup ↔
      Matrix.vecMul μ (M.val.map Int.cast) = μ := by
  rw [laurentAut_mem_autIsotropySubgroup_iff]
  simp only [funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- The integer lattice `L_μ = {ℓ : ι → ℤ | ∑ i, μ_i ℓ_i = 0}` of weight relations associated with
`μ : ι → R`. -/
def laurentWeightKernel [Fintype ι] (μ : ι → R) : Submodule ℤ (ι → ℤ) where
  carrier := {ℓ : ι → ℤ | ∑ i : ι, μ i * (ℓ i : R) = 0}
  zero_mem' := by simp
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
  smul_mem' c {ℓ} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    have hmul : ∑ i : ι, μ i * ((c • ℓ) i : R) = (c : R) * ∑ i : ι, μ i * (ℓ i : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Int.cast_mul]
      ring
    rw [hmul, h, mul_zero]

/-- Definitional unfolding of `AddMonoidAlgebra.laurentWeightKernel`. -/
theorem laurentWeightKernel_def [Fintype ι] (μ : ι → R) :
    (laurentWeightKernel R μ : Set (ι → ℤ)) = {ℓ : ι → ℤ | ∑ i : ι, μ i * (ℓ i : R) = 0} := rfl

/-- `laurentWeightKernel R μ` is the kernel of the `ℤ`-linear map `ℓ ↦ ∑ i, μ_i ℓ_i`. -/
theorem laurentWeightKernel_eq_ker [Fintype ι] (μ : ι → R) :
    laurentWeightKernel R μ =
      LinearMap.ker
        ({ toFun := fun ℓ : ι → ℤ ↦ ∑ i : ι, μ i * (ℓ i : R)
           map_add' := fun ℓ₁ ℓ₂ ↦ by
             simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
           map_smul' := fun c ℓ ↦ by
             simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Int.cast_mul, RingHom.id_apply,
               Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ ↦ ?_
             ring } : (ι → ℤ) →ₗ[ℤ] R) := rfl

end IsotropyAndKernel

section KernelAlgebra

@[simp, grind =]
theorem mem_laurentWeightKernel_iff {R ι : Type*} [CommRing R] [Fintype ι] {μ : ι → R}
    {ℓ : ι → ℤ} :
    ℓ ∈ laurentWeightKernel R μ ↔ ∑ i : ι, μ i * (ℓ i : R) = 0 := Iff.rfl

variable (R : Type*) {ι : Type*} [CommRing R]

/-- Over an integral domain `R`, a Laurent polynomial `f` lies in the constant subalgebra of
`laurentWeightedEulerDeriv R μ` if and only if every exponent in its support lies in
`laurentWeightKernel R μ`. -/
theorem mem_constantSubalgebra_laurentWeightedEulerDeriv_iff [IsDomain R] [Fintype ι]
    (μ : ι → R) {f : AddMonoidAlgebra R (ι → ℤ)} :
    f ∈ (laurentWeightedEulerDeriv R μ).constantSubalgebra ↔
      ∀ α ∈ f.coeff.support, α ∈ laurentWeightKernel R μ := by
  rw [Derivation.mem_constantSubalgebra_iff]
  constructor
  · intro hf α hα
    have hc0 := congrArg (fun g : AddMonoidAlgebra R (ι → ℤ) ↦ g.coeff α) hf
    rw [coeff_laurentWeightedEulerDeriv, coeff_zero, zero_apply] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (Finsupp.mem_support_iff.mp hα)
  · intro h
    ext α
    rw [coeff_laurentWeightedEulerDeriv, coeff_zero, zero_apply]
    by_cases hα : α ∈ f.coeff.support
    · rw [mem_laurentWeightKernel_iff.mp (h α hα), mul_zero]
    · rw [Finsupp.notMem_support_iff.mp hα, zero_mul]

/-- Canonical `R`-algebra homomorphism from the monoid algebra of `laurentWeightKernel R μ` into
the constant subalgebra of `laurentWeightedEulerDeriv R μ`. -/
noncomputable def laurentWeightKernelAlgHom [Fintype ι] (μ : ι → R) :
    AddMonoidAlgebra R (laurentWeightKernel R μ) →ₐ[R]
      (laurentWeightedEulerDeriv R μ).constantSubalgebra where
  toFun g :=
    ⟨mapDomain (laurentWeightKernel R μ).subtype g, by
      rw [Derivation.mem_constantSubalgebra_iff]
      induction g using induction_linear with
      | zero => simp
      | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, add_zero]
      | single ℓ r =>
        rw [mapDomain_single, Submodule.coe_subtype, laurentWeightedEulerDeriv_single,
          mem_laurentWeightKernel_iff.mp ℓ.property, mul_zero, single_zero]⟩
  map_one' := Subtype.ext (by simp [one_def])
  map_mul' a b := Subtype.ext (mapDomain_mul (laurentWeightKernel R μ).subtype.toAddMonoidHom a b)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (mapDomain_add (laurentWeightKernel R μ).subtype.toAddMonoidHom a b)
  commutes' r := Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one, one_def])

@[simp]
theorem coe_laurentWeightKernelAlgHom_single [Fintype ι] (μ : ι → R)
    (ℓ : laurentWeightKernel R μ) (r : R) :
    ((laurentWeightKernelAlgHom R μ (single ℓ r) :
        (laurentWeightedEulerDeriv R μ).constantSubalgebra) :
        AddMonoidAlgebra R (ι → ℤ)) = single (ℓ : ι → ℤ) r := by
  simp [laurentWeightKernelAlgHom, mapDomain_single]

/-- Over an integral domain `R`, the constant subalgebra of `laurentWeightedEulerDeriv R μ` is
isomorphic as an `R`-algebra to `AddMonoidAlgebra R (laurentWeightKernel R μ)`. -/
noncomputable def laurentWeightKernelAlgEquivConstantSubalgebra [IsDomain R] [Fintype ι]
    (μ : ι → R) :
    AddMonoidAlgebra R (laurentWeightKernel R μ) ≃ₐ[R]
      (laurentWeightedEulerDeriv R μ).constantSubalgebra := by
  refine AlgEquiv.ofBijective (laurentWeightKernelAlgHom R μ) ⟨fun a b h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hcoe := congrArg (fun x : (laurentWeightedEulerDeriv R μ).constantSubalgebra ↦
      (x : AddMonoidAlgebra R (ι → ℤ))) h
    change mapDomain (laurentWeightKernel R μ).subtype a =
      mapDomain (laurentWeightKernel R μ).subtype b at hcoe
    exact mapDomain_injective Subtype.val_injective hcoe
  · have hsub := (mem_constantSubalgebra_laurentWeightedEulerDeriv_iff R μ).mp hf
    classical
    refine ⟨∑ α ∈ f.coeff.support.attach,
        single ⟨α.val, hsub α.val α.property⟩ (f.coeff α.val), ?_⟩
    rw [Subtype.ext_iff]
    ext β
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, coeff_sum, FunLike.coe_sum,
      Finset.sum_apply]
    simp only [coe_laurentWeightKernelAlgHom_single]
    by_cases hβ : β ∈ f.coeff.support
    · rw [Finset.sum_eq_single ⟨β, hβ⟩]
      · simp
      · intro x _ hne
        rw [coeff_single, Finsupp.single_apply, ite_eq_right (fun h ↦ hne (Subtype.ext h.symm))]
      · exact fun h ↦ absurd (Finset.mem_attach _ ⟨β, hβ⟩) h
    · rw [Finsupp.notMem_support_iff.mp hβ]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ x.property) hβ
        · rfl

@[simp]
theorem laurentWeightKernelAlgEquivConstantSubalgebra_single [IsDomain R] [Fintype ι]
    (μ : ι → R) (ℓ : laurentWeightKernel R μ) (r : R) :
    ((laurentWeightKernelAlgEquivConstantSubalgebra R μ (single ℓ r) :
        (laurentWeightedEulerDeriv R μ).constantSubalgebra) :
        AddMonoidAlgebra R (ι → ℤ)) = single (ℓ : ι → ℤ) r :=
  coe_laurentWeightKernelAlgHom_single R μ ℓ r

end KernelAlgebra

/-! ### 5. Domain-authentic positive and negative witnesses on `ℚ[x_0^{±1}, x_1^{±1}]` -/

section Witnesses

/-- Positive witness: `laurentWeightedEulerDeriv ℚ ![1, 2]` is a nonzero locally finite
derivation on `ℚ[x_0^{±1}, x_1^{±1}]`, and `[1, 2]^T • [-2, 1]^T = 0` witnesses a nontrivial
constant Laurent monomial. -/
theorem laurentWeightedEulerDeriv_isLocallyFiniteDeriv_rat :
    let μ : Fin 2 → ℚ := ![1, 2]
    (laurentWeightedEulerDeriv ℚ μ).IsLocallyFiniteDeriv ∧
      laurentWeightedEulerDeriv ℚ μ ≠ 0 ∧
      single (![-2, 1] : Fin 2 → ℤ) (1 : ℚ) ∈ (laurentWeightedEulerDeriv ℚ μ).constantSubalgebra :=
  by
  intro μ
  refine ⟨laurentWeightedEulerDeriv_isLocallyFiniteDeriv ℚ μ, ?_, ?_⟩
  · intro h
    have hx := congrArg (fun μ' : Fin 2 → ℚ ↦ μ' 0) ((laurentWeightedEulerDeriv_eq_zero_iff ℚ).mp h)
    norm_num [μ] at hx
  · rw [Derivation.mem_constantSubalgebra_iff, laurentWeightedEulerDeriv_single]
    simp [μ, Fin.sum_univ_two]

/-- Negative witness: the non-Euler derivation `x_0 • ∂/∂x_1` on `ℚ[x_0^{±1}, x_1^{±1}]` is not
locally finite (`¬ D.IsLocallyFiniteDeriv`), as seen on `x_1^{-1}`. -/
theorem not_isLocallyFiniteDeriv_laurentX_smul_laurentPartialDeriv_rat :
    ¬ (laurentX ℚ (0 : Fin 2) • laurentPartialDeriv ℚ (1 : Fin 2)).IsLocallyFiniteDeriv := by
  set D : Derivation ℚ (AddMonoidAlgebra ℚ (Fin 2 → ℤ)) (AddMonoidAlgebra ℚ (Fin 2 → ℤ)) :=
    laurentX ℚ (0 : Fin 2) • laurentPartialDeriv ℚ (1 : Fin 2)
  have hsingle (α : Fin 2 → ℤ) (c : ℚ) :
      D (single α c) = single (α + ![1, -1]) (c * (α 1 : ℚ)) := by
    rw [smul_apply, smul_eq_mul, laurentX_def, laurentPartialDeriv_single,
      single_mul_single, one_mul]
    have hexp : Pi.single (0 : Fin 2) (1 : ℤ) + (α - Pi.single 1 1) = α + ![1, -1] := by
      ext i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]
    rw [hexp]
  have hiter (m : ℕ) : ∃ c : ℚ, c ≠ 0 ∧
      (⇑D)^[m] (single (![0, -1] : Fin 2 → ℤ) 1) = single ![(m : ℤ), -((m : ℤ) + 1)] c := by
    induction m with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc, hm⟩ := ih
      refine ⟨c * (-((m : ℤ) + 1) : ℤ), mul_ne_zero hc (Int.cast_ne_zero.mpr (by omega)), ?_⟩
      rw [Function.iterate_succ_apply', hm, hsingle]
      have h1 : (![(m : ℤ), -((m : ℤ) + 1)] : Fin 2 → ℤ) 1 = -((m : ℤ) + 1) := rfl
      have hexp : ![(m : ℤ), -((m : ℤ) + 1)] + (![1, -1] : Fin 2 → ℤ) =
          ![((m + 1 : ℕ) : ℤ), -(((m + 1 : ℕ) : ℤ) + 1)] := by
        ext i; fin_cases i <;> simp; ring
      rw [h1, hexp]
  intro hD
  obtain ⟨N, -, a, hrel⟩ :=
    PaperLib.LinearMap.isEndoFinite_iff_exists_pos_pow_eq_sum.mp
      (hD (single (![0, -1] : Fin 2 → ℤ) 1))
  have hpow_it (m : ℕ) :
      (D.toLinearMap ^ m) (single (![0, -1] : Fin 2 → ℤ) 1) =
        (⇑D)^[m] (single (![0, -1] : Fin 2 → ℤ) 1) := by
    rw [_root_.pow_apply_eq_iterate]
    rfl
  simp_rw [hpow_it] at hrel
  obtain ⟨cN, hcN, hDN⟩ := hiter N
  have hLHS := congrArg (fun f : AddMonoidAlgebra ℚ (Fin 2 → ℤ) ↦
    f.coeff ![(N : ℤ), -((N : ℤ) + 1)]) hrel
  rw [hDN, coeff_single, Finsupp.single_eq_same, coeff_sum, FunLike.coe_sum,
    Finset.sum_apply] at hLHS
  have hRHS : (∑ j ∈ Finset.range N, (a j • (⇑D)^[j] (single (![0, -1] : Fin 2 → ℤ) 1)).coeff
      ![(N : ℤ), -((N : ℤ) + 1)]) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨cj, -, hDj⟩ := hiter j
    rw [coeff_smul_apply, smul_eq_mul, hDj, coeff_single, Finsupp.single_apply]
    have hne : ![(j : ℤ), -((j : ℤ) + 1)] ≠ ![(N : ℤ), -((N : ℤ) + 1)] := fun h ↦ by
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero, Int.natCast_inj] at h0
      exact (Finset.mem_range.mp hj).ne h0
    rw [ite_eq_right hne.symm, mul_zero]
  exact hcN (hLHS.trans hRHS)

end Witnesses

end AddMonoidAlgebra
end
