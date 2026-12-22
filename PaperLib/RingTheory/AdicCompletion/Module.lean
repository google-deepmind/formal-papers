module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.Flat.ProjectiveDimension

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Finite Modules, Free Bases, and Projective Descent along Adic Completions

Let `R` be a commutative ring, `I : Ideal R` an ideal, and `M` an `R`-module with `I`-adic
completion `AdicCompletion I M` over the completed `R`-algebra `AdicCompletion I R`. Building on
`Mathlib.RingTheory.AdicCompletion.AsTensorProduct`,
`Mathlib.RingTheory.AdicCompletion.Completeness`, `Mathlib.RingTheory.AdicCompletion.LocalRing`,
`TauCeti.RingTheory.AdicCompletion.Finite`, `TauCeti.RingTheory.AdicCompletion.Flat.Basic`,
`TauCeti.RingTheory.AdicCompletion.Noetherian`, and `TauCeti.RingTheory.Flat.ProjectiveDimension`,
this module establishes four foundational groups of results on `AdicCompletion`:

1. **Finite free modules and completed bases over arbitrary commutative rings**:
   `AdicCompletion.subsingleton_iff` and `AdicCompletion.nontrivial_iff` characterize vanishing and
   nontriviality of `AdicCompletion I R` by `I = ⊤` and `I ≠ ⊤`. For any `R`-module `M` admitting a
   finite basis `b : Module.Basis ι R M`, `AdicCompletion.ofTensorProduct_bijective_of_basis` and
   `AdicCompletion.ofTensorProduct_bijective_of_finite_free` show that the canonical comparison map
   `AdicCompletion.ofTensorProduct I M` is bijective without Noetherian or `[DecidableEq ι]`
   hypotheses, packaged as `AdicCompletion.ofTensorProductEquivOfBasis` and
   `AdicCompletion.ofTensorProductEquivOfFiniteFree`. Transporting `b.baseChange` yields the
   completed basis `AdicCompletion.basis`, freeness `AdicCompletion.free_of_finite_free`,
   and guarded `Module.finrank`
   invariance (`AdicCompletion.finrank_eq_card_basis`, `AdicCompletion.finrank_eq_of_finite_free`,
   `AdicCompletion.finrank_eq_of_nontrivial`, `AdicCompletion.finrank_eq_of_ne_top`).
2. **Module truncation isomorphisms for finitely generated ideals**:
   When `I` is finitely generated, `AdicCompletion.restrictScalars_map_pow_smul_top` and
   `AdicCompletion.restrictScalars_map_pow_smul_top_eq_ker_eval` identify the `R`-submodule
   underlying `(I.map (algebraMap R (AdicCompletion I R))) ^ n • ⊤` with `I ^ n • ⊤` and
   `(AdicCompletion.eval I M n).ker`, inducing the canonical `R`-linear truncation equivalence
   `AdicCompletion.quotientPowSMulTopLinearEquiv` and bijectivity of the reduction of
   `AdicCompletion.of I M` (`AdicCompletion.mapQ_of_pow_smul_top_bijective`).
3. **Ascent, Jacobson descent, and local freeness over Noetherian rings**:
   Over a Noetherian ring `R`, completion of a finite `R`-module `M` is finitely presented
   (`AdicCompletion.finitePresentation_of_finite`), preserves flatness and projectivity
   (`AdicCompletion.flat_of_flat`, `AdicCompletion.projective_of_projective`), and does not
   increase projective dimension (`AdicCompletion.projectiveDimension_le`). When
   `I ≤ (⊥ : Ideal R).jacobson`, scalar extension reflects finiteness on arbitrary modules
   (`AdicCompletion.finite_tensorProduct_iff_of_le_jacobson`), and completion preserves and reflects
   flatness (`AdicCompletion.flat_iff_of_le_jacobson`), projectivity
   (`AdicCompletion.projective_iff_of_le_jacobson`), and projective dimension
   (`AdicCompletion.projectiveDimension_eq_of_le_jacobson`) on finite modules. Over a Noetherian
   local ring `(R, 𝔪)`, maximal-ideal completion detects flatness, projectivity, projective
   dimension, and freeness (`AdicCompletion.free_maximalIdeal_iff`) while preserving finite rank
   (`AdicCompletion.finrank_maximalIdeal_eq`,
   `AdicCompletion.finrank_maximalIdeal_eq_of_free_adicCompletion`).
4. **Nontriviality and sharpness witnesses**:
   Concrete witnesses on `Localization.AtPrime (Ideal.span {(2 : ℤ)})`, the infinite-rank free
   `ℤ`-module `ℕ →₀ ℤ` at `(2)`, and the non-Jacobson idempotent ideal `((1, 0))` in `ℤ × ZMod 4`
   certify non-vacuity and sharpness of the finite-rank and Jacobson-containment hypotheses.

## Main declarations

- `AdicCompletion.subsingleton_iff`, `AdicCompletion.nontrivial_iff`
- `AdicCompletion.ofTensorProduct_bijective_of_basis`,
  `AdicCompletion.ofTensorProduct_bijective_of_finite_free`,
  `AdicCompletion.ofTensorProductEquivOfBasis`,
  `AdicCompletion.ofTensorProductEquivOfFiniteFree`
- `AdicCompletion.basis`, `AdicCompletion.free_of_finite_free`,
  `AdicCompletion.finrank_eq_card_basis`, `AdicCompletion.finrank_eq_card_basis_of_nontrivial`,
  `AdicCompletion.finrank_eq_card_basis_of_ne_top`, `AdicCompletion.finrank_eq_of_finite_free`,
  `AdicCompletion.finrank_eq_of_nontrivial`, `AdicCompletion.finrank_eq_of_ne_top`
- `AdicCompletion.restrictScalars_map_pow_smul_top`,
  `AdicCompletion.restrictScalars_map_pow_smul_top_eq_ker_eval`,
  `AdicCompletion.quotientPowSMulTopLinearEquiv`,
  `AdicCompletion.mapQ_of_pow_smul_top_bijective`
- `AdicCompletion.finitePresentation_of_finite`, `AdicCompletion.flat_of_flat`,
  `AdicCompletion.projective_of_projective`, `AdicCompletion.projectiveDimension_le`,
  `AdicCompletion.finite_tensorProduct_iff_of_le_jacobson`,
  `AdicCompletion.flat_iff_of_le_jacobson`, `AdicCompletion.projective_iff_of_le_jacobson`,
  `AdicCompletion.projectiveDimension_eq_of_le_jacobson`
- `AdicCompletion.flat_maximalIdeal_iff`, `AdicCompletion.projective_maximalIdeal_iff`,
  `AdicCompletion.projectiveDimension_maximalIdeal_eq`, `AdicCompletion.free_maximalIdeal_iff`,
  `AdicCompletion.finrank_maximalIdeal_eq`,
  `AdicCompletion.finrank_maximalIdeal_eq_of_free_adicCompletion`
- `AdicCompletion.nontrivial_free_finrank_two_localization_two`,
  `AdicCompletion.nontrivial_finite_not_projective_quotient_maximalIdeal_localization_two`,
  `AdicCompletion.free_and_not_surjective_ofTensorProduct_finsupp_nat_int`,
  `AdicCompletion.free_completion_and_not_flat_prod_int_zmod`
-/

public section

noncomputable section

open TensorProduct IsLocalRing CategoryTheory

namespace AdicCompletion

/-! ### 1. Finite Free Modules and Completed Bases -/

section SubsingletonAndNontrivial

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- The `I`-adic completion `AdicCompletion I R` of a commutative ring `R` is a subsingleton if and
only if `I = ⊤`. -/
@[simp, grind =]
theorem subsingleton_iff : Subsingleton (AdicCompletion I R) ↔ I = ⊤ := by
  constructor
  · intro _
    rw [← Ideal.Quotient.subsingleton_iff]
    exact (evalOneₐ_surjective I).subsingleton
  · rintro rfl
    refine ⟨fun x y ↦ ext fun n ↦ ?_⟩
    have htop : ((⊤ : Ideal R) ^ n • ⊤ : Ideal R) = ⊤ := by simp
    have : Subsingleton (R ⧸ ((⊤ : Ideal R) ^ n • ⊤ : Ideal R)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact Subsingleton.elim _ _

/-- The `I`-adic completion `AdicCompletion I R` of a commutative ring `R` is nontrivial if and only
if `I ≠ ⊤`. -/
@[simp, grind =]
theorem nontrivial_iff : Nontrivial (AdicCompletion I R) ↔ I ≠ ⊤ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff]

end SubsingletonAndNontrivial

section FiniteFree

variable {R : Type*} [CommRing R] (I : Ideal R)
variable {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}

/-- For any `R`-module `M` admitting a basis `b : Module.Basis ι R M` indexed by a finite type `ι`
over an arbitrary commutative ring `R`, the canonical comparison map
`AdicCompletion.ofTensorProduct I M` is bijective. -/
theorem ofTensorProduct_bijective_of_basis (b : Module.Basis ι R M) [Finite ι] :
    Function.Bijective (ofTensorProduct I M) := by
  have hcomm := ofTensorProduct_naturality I b.equivFun.toLinearMap
  have hmap : Function.Bijective (map I b.equivFun.toLinearMap) :=
    (congr I b.equivFun).bijective
  have hten : Function.Bijective
      (AlgebraTensorModule.map
        (LinearMap.id : AdicCompletion I R →ₗ[AdicCompletion I R] AdicCompletion I R)
        b.equivFun.toLinearMap) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl (AdicCompletion I R) (AdicCompletion I R))
      b.equivFun).bijective
  have hcomp : Function.Bijective (map I b.equivFun.toLinearMap ∘ ofTensorProduct I M) := by
    change Function.Bijective (⇑(map I b.equivFun.toLinearMap ∘ₗ ofTensorProduct I M))
    rw [hcomm]
    exact (ofTensorProduct_bijective_of_pi_of_fintype I ι).comp hten
  exact (Function.Bijective.of_comp_iff' hmap (ofTensorProduct I M)).mp hcomp

variable (M) in
/-- For any finitely generated free `R`-module `M` over an arbitrary commutative ring `R`, the
canonical comparison map `AdicCompletion.ofTensorProduct I M` is bijective. -/
theorem ofTensorProduct_bijective_of_finite_free [Module.Finite R M] [Module.Free R M] :
    Function.Bijective (ofTensorProduct I M) :=
  ofTensorProduct_bijective_of_basis I (Module.Free.chooseBasis R M)

/-- The canonical `AdicCompletion I R`-linear isomorphism
`AdicCompletion I R ⊗[R] M ≃ₗ[AdicCompletion I R] AdicCompletion I M` associated to a finite
`R`-basis `b : Module.Basis ι R M`. -/
def ofTensorProductEquivOfBasis (b : Module.Basis ι R M) [Finite ι] :
    AdicCompletion I R ⊗[R] M ≃ₗ[AdicCompletion I R] AdicCompletion I M :=
  LinearEquiv.ofBijective (ofTensorProduct I M) (ofTensorProduct_bijective_of_basis I b)

/-- Explicit characterization of `AdicCompletion.ofTensorProductEquivOfBasis` as a linear map. -/
theorem ofTensorProductEquivOfBasis_def (b : Module.Basis ι R M) [Finite ι] :
    (ofTensorProductEquivOfBasis I b).toLinearMap = ofTensorProduct I M := by
  rfl

/-- Applying `AdicCompletion.ofTensorProductEquivOfBasis` agrees with
`AdicCompletion.ofTensorProduct`. -/
@[simp, grind =]
theorem ofTensorProductEquivOfBasis_apply (b : Module.Basis ι R M) [Finite ι]
    (x : AdicCompletion I R ⊗[R] M) :
    ofTensorProductEquivOfBasis I b x = ofTensorProduct I M x := by
  rfl

/-- Action of `AdicCompletion.ofTensorProductEquivOfBasis` on a pure tensor `r ⊗ₜ m`. -/
theorem ofTensorProductEquivOfBasis_tmul (b : Module.Basis ι R M) [Finite ι]
    (r : AdicCompletion I R) (m : M) :
    ofTensorProductEquivOfBasis I b (r ⊗ₜ[R] m) = r • of I M m := by
  rfl

/-- The inverse of `AdicCompletion.ofTensorProductEquivOfBasis` sends `of I M m` to `1 ⊗ₜ m`. -/
@[simp, grind =]
theorem ofTensorProductEquivOfBasis_symm_of (b : Module.Basis ι R M) [Finite ι] (m : M) :
    (ofTensorProductEquivOfBasis I b).symm (of I M m) = 1 ⊗ₜ[R] m :=
  (ofTensorProductEquivOfBasis I b).symm_apply_eq.mpr (by simp)

variable (M) in
/-- The canonical `AdicCompletion I R`-linear isomorphism
`AdicCompletion I R ⊗[R] M ≃ₗ[AdicCompletion I R] AdicCompletion I M` for a finite free `R`-module
`M` over an arbitrary commutative ring `R`. -/
def ofTensorProductEquivOfFiniteFree [Module.Finite R M] [Module.Free R M] :
    AdicCompletion I R ⊗[R] M ≃ₗ[AdicCompletion I R] AdicCompletion I M :=
  ofTensorProductEquivOfBasis I (Module.Free.chooseBasis R M)

/-- Explicit characterization of `AdicCompletion.ofTensorProductEquivOfFiniteFree` as a linear
map. -/
theorem ofTensorProductEquivOfFiniteFree_def [Module.Finite R M] [Module.Free R M] :
    (ofTensorProductEquivOfFiniteFree I M).toLinearMap = ofTensorProduct I M := by
  rfl

/-- Applying `AdicCompletion.ofTensorProductEquivOfFiniteFree` agrees with
`AdicCompletion.ofTensorProduct`. -/
@[simp, grind =]
theorem ofTensorProductEquivOfFiniteFree_apply [Module.Finite R M] [Module.Free R M]
    (x : AdicCompletion I R ⊗[R] M) :
    ofTensorProductEquivOfFiniteFree I M x = ofTensorProduct I M x := by
  rfl

/-- Action of `AdicCompletion.ofTensorProductEquivOfFiniteFree` on a pure tensor `r ⊗ₜ m`. -/
theorem ofTensorProductEquivOfFiniteFree_tmul [Module.Finite R M] [Module.Free R M]
    (r : AdicCompletion I R) (m : M) :
    ofTensorProductEquivOfFiniteFree I M (r ⊗ₜ[R] m) = r • of I M m := by
  rfl

/-- The inverse of `AdicCompletion.ofTensorProductEquivOfFiniteFree` sends `of I M m` to
`1 ⊗ₜ m`. -/
@[simp, grind =]
theorem ofTensorProductEquivOfFiniteFree_symm_of [Module.Finite R M] [Module.Free R M] (m : M) :
    (ofTensorProductEquivOfFiniteFree I M).symm (of I M m) = 1 ⊗ₜ[R] m :=
  (ofTensorProductEquivOfFiniteFree I M).symm_apply_eq.mpr (by simp)

/-- Given a finite `R`-basis `b : Module.Basis ι R M`, the completed family `i ↦ of I M (b i)` is an
`AdicCompletion I R`-basis of `AdicCompletion I M`. -/
def basis (b : Module.Basis ι R M) [Finite ι] :
    Module.Basis ι (AdicCompletion I R) (AdicCompletion I M) :=
  (b.baseChange (AdicCompletion I R)).map (ofTensorProductEquivOfBasis I b)

/-- Explicit construction of `AdicCompletion.basis` via scalar extension and
`AdicCompletion.ofTensorProductEquivOfBasis`. -/
theorem basis_def (b : Module.Basis ι R M) [Finite ι] :
    basis I b = (b.baseChange (AdicCompletion I R)).map (ofTensorProductEquivOfBasis I b) := by
  rfl

/-- The `i`-th vector of the completed basis `AdicCompletion.basis I b` is `of I M (b i)`. -/
@[simp, grind =]
theorem basis_apply (b : Module.Basis ι R M) [Finite ι] (i : ι) :
    basis I b i = of I M (b i) := by
  simp [basis]

/-- The `i`-th coordinate of `of I M m` in the completed basis `AdicCompletion.basis I b` is the
image in `AdicCompletion I R` of `b.repr m i`. -/
@[simp, grind =]
theorem basis_repr_of (b : Module.Basis ι R M) [Finite ι] (m : M) (i : ι) :
    (basis I b).repr (of I M m) i = algebraMap R (AdicCompletion I R) (b.repr m i) := by
  simp [basis, Algebra.algebraMap_eq_smul_one]

/-- The `I`-adic completion of a finitely generated free `R`-module over any commutative ring `R` is
free over `AdicCompletion I R`. -/
instance free_of_finite_free [Module.Finite R M] [Module.Free R M] :
    Module.Free (AdicCompletion I R) (AdicCompletion I M) :=
  Module.Free.of_basis (basis I (Module.Free.chooseBasis R M))

/-- When `AdicCompletion I R` satisfies the strong rank condition, the rank of `AdicCompletion I M`
over `AdicCompletion I R` for a module `M` equipped with a finite basis `b : Module.Basis ι R M`
equals `Fintype.card ι`. -/
theorem finrank_eq_card_basis [StrongRankCondition (AdicCompletion I R)]
    (b : Module.Basis ι R M) [Fintype ι] :
    Module.finrank (AdicCompletion I R) (AdicCompletion I M) = Fintype.card ι :=
  Module.finrank_eq_card_basis (basis I b)

/-- When `AdicCompletion I R` is nontrivial, the rank of `AdicCompletion I M` over
`AdicCompletion I R` for a module `M` equipped with a finite basis `b : Module.Basis ι R M` equals
`Fintype.card ι`. -/
theorem finrank_eq_card_basis_of_nontrivial [Nontrivial (AdicCompletion I R)]
    (b : Module.Basis ι R M) [Fintype ι] :
    Module.finrank (AdicCompletion I R) (AdicCompletion I M) = Fintype.card ι :=
  finrank_eq_card_basis I b

variable {I} in
/-- When `I ≠ ⊤`, the rank of `AdicCompletion I M` over `AdicCompletion I R` for a module `M`
equipped with a finite basis `b : Module.Basis ι R M` equals `Fintype.card ι`. -/
theorem finrank_eq_card_basis_of_ne_top (hI : I ≠ ⊤)
    (b : Module.Basis ι R M) [Fintype ι] :
    Module.finrank (AdicCompletion I R) (AdicCompletion I M) = Fintype.card ι := by
  have : Nontrivial (AdicCompletion I R) := nontrivial_iff.mpr hI
  exact finrank_eq_card_basis I b

variable (M) in
/-- When both `R` and `AdicCompletion I R` satisfy the strong rank condition, `I`-adic completion
preserves the `Module.finrank` of any finitely generated free `R`-module `M`. -/
theorem finrank_eq_of_finite_free [StrongRankCondition R]
    [StrongRankCondition (AdicCompletion I R)] [Module.Finite R M] [Module.Free R M] :
    Module.finrank (AdicCompletion I R) (AdicCompletion I M) = Module.finrank R M := by
  rw [finrank_eq_card_basis I (Module.Free.chooseBasis R M),
    Module.finrank_eq_card_chooseBasisIndex]

variable (M) in
/-- When `AdicCompletion I R` is nontrivial, `I`-adic completion preserves the `Module.finrank` of
any finitely generated free `R`-module `M`. -/
theorem finrank_eq_of_nontrivial [Nontrivial (AdicCompletion I R)]
    [Module.Finite R M] [Module.Free R M] :
    Module.finrank (AdicCompletion I R) (AdicCompletion I M) = Module.finrank R M := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R (AdicCompletion I R))
  exact finrank_eq_of_finite_free I M

variable {I} (M) in
/-- When `I ≠ ⊤`, `I`-adic completion preserves the `Module.finrank` of any finitely generated free
`R`-module `M`. -/
theorem finrank_eq_of_ne_top (hI : I ≠ ⊤) [Module.Finite R M] [Module.Free R M] :
    Module.finrank (AdicCompletion I R) (AdicCompletion I M) = Module.finrank R M := by
  have : Nontrivial (AdicCompletion I R) := nontrivial_iff.mpr hI
  exact finrank_eq_of_nontrivial I M

end FiniteFree

/-! ### 2. Module Truncation Isomorphisms for Finitely Generated Ideals -/

section QuotientPow

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- For any ideal `I` of `R`, any `R`-module `M`, and any `n : ℕ`, restricting scalars to `R`
identifies the extended-ideal power submodule
`(I.map (algebraMap R (AdicCompletion I R))) ^ n • ⊤` of `AdicCompletion I M` with
`I ^ n • (⊤ : Submodule R (AdicCompletion I M))`. -/
theorem restrictScalars_map_pow_smul_top (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    ((I.map (algebraMap R (AdicCompletion I R))) ^ n •
      (⊤ : Submodule (AdicCompletion I R) (AdicCompletion I M))).restrictScalars R =
      I ^ n • (⊤ : Submodule R (AdicCompletion I M)) := by
  rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]

/-- When `I` is finitely generated, the `R`-submodule underlying the extended-ideal power submodule
`(I.map (algebraMap R (AdicCompletion I R))) ^ n • ⊤` of `AdicCompletion I M` equals the kernel of
`AdicCompletion.eval I M n`. -/
theorem restrictScalars_map_pow_smul_top_eq_ker_eval (hI : I.FG) (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) :
    ((I.map (algebraMap R (AdicCompletion I R))) ^ n •
      (⊤ : Submodule (AdicCompletion I R) (AdicCompletion I M))).restrictScalars R =
      (eval I M n).ker := by
  rw [restrictScalars_map_pow_smul_top, pow_smul_top_eq_ker_eval hI]

/-- For a finitely generated ideal `I`, any `R`-module `M`, and any `n : ℕ`, the level-`n`
evaluation map `AdicCompletion.eval I M n` descends to a canonical `R`-linear equivalence
`(AdicCompletion I M ⧸ I ^ n • ⊤) ≃ₗ[R] (M ⧸ I ^ n • ⊤)`. -/
def quotientPowSMulTopLinearEquiv (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (AdicCompletion I M ⧸ (I ^ n • (⊤ : Submodule R (AdicCompletion I M)))) ≃ₗ[R]
      (M ⧸ (I ^ n • (⊤ : Submodule R M))) :=
  (Submodule.quotEquivOfEq _ _ (pow_smul_top_eq_ker_eval hI)).trans
    ((eval I M n).quotKerEquivOfSurjective (eval_surjective I M n))

/-- Explicit definition of `AdicCompletion.quotientPowSMulTopLinearEquiv` via
`Submodule.quotEquivOfEq` and `LinearMap.quotKerEquivOfSurjective`. -/
theorem quotientPowSMulTopLinearEquiv_def (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    quotientPowSMulTopLinearEquiv hI M n =
      (Submodule.quotEquivOfEq _ _ (pow_smul_top_eq_ker_eval hI)).trans
        ((eval I M n).quotKerEquivOfSurjective (eval_surjective I M n)) := by
  rfl

/-- `AdicCompletion.quotientPowSMulTopLinearEquiv` sends the residue class of `x` to
`AdicCompletion.eval I M n x`. -/
@[simp, grind =]
theorem quotientPowSMulTopLinearEquiv_mk (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) (x : AdicCompletion I M) :
    quotientPowSMulTopLinearEquiv hI M n (Submodule.Quotient.mk x) = eval I M n x := by
  simp [quotientPowSMulTopLinearEquiv]

/-- The inverse of `AdicCompletion.quotientPowSMulTopLinearEquiv` sends the residue class of `m` to
the residue class of `AdicCompletion.of I M m`. -/
@[simp, grind =]
theorem quotientPowSMulTopLinearEquiv_symm_mk (hI : I.FG) (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) (m : M) :
    (quotientPowSMulTopLinearEquiv hI M n).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (of I M m) :=
  (quotientPowSMulTopLinearEquiv hI M n).injective (by simp [eval_of])

/-- For a finitely generated ideal `I`, the `R`-linear map
`(M ⧸ I ^ n • ⊤) →ₗ[R] (AdicCompletion I M ⧸ I ^ n • ⊤)` induced by `AdicCompletion.of I M` is
bijective and coincides with `(AdicCompletion.quotientPowSMulTopLinearEquiv hI M n).symm`. -/
theorem mapQ_of_pow_smul_top_bijective (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    Function.Bijective
      (Submodule.mapQ (I ^ n • (⊤ : Submodule R M))
        (I ^ n • (⊤ : Submodule R (AdicCompletion I M))) (of I M)
        (Submodule.smul_top_le_comap_smul_top (I ^ n) (of I M))) := by
  have heq :
      Submodule.mapQ (I ^ n • (⊤ : Submodule R M))
          (I ^ n • (⊤ : Submodule R (AdicCompletion I M))) (of I M)
          (Submodule.smul_top_le_comap_smul_top (I ^ n) (of I M)) =
        (quotientPowSMulTopLinearEquiv hI M n).symm.toLinearMap :=
    Submodule.linearMap_qext _ (LinearMap.ext fun m ↦ by simp)
  rw [heq]
  exact (quotientPowSMulTopLinearEquiv hI M n).symm.bijective

end QuotientPow

/-! ### 3. Ascent and Jacobson Descent of Finiteness, Projectivity, Flatness, and Rank -/

section NoetherianAscentAndDescent

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

section Ascent

variable (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]

/-- Over a Noetherian commutative ring `R`, the `I`-adic completion of any finitely generated
`R`-module `N` is finitely presented over the Noetherian ring `AdicCompletion I R`. -/
instance finitePresentation_of_finite {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] :
    Module.FinitePresentation (AdicCompletion I R) (AdicCompletion I N) :=
  Module.finitePresentation_of_finite (AdicCompletion I R) (AdicCompletion I N)

/-- Over a Noetherian commutative ring `R`, the `I`-adic completion of a finite flat `R`-module `M`
is flat over `AdicCompletion I R`. -/
instance flat_of_flat [Module.Finite R M] [Module.Flat R M] :
    Module.Flat (AdicCompletion I R) (AdicCompletion I M) :=
  Module.Flat.of_linearEquiv (ofTensorProductEquivOfFiniteNoetherian I M).symm

/-- Over a Noetherian commutative ring `R`, the `I`-adic completion of a finite projective
`R`-module `M` is projective over `AdicCompletion I R`. -/
instance projective_of_projective [Module.Finite R M] [Module.Projective R M] :
    Module.Projective (AdicCompletion I R) (AdicCompletion I M) :=
  Module.Projective.of_equiv (ofTensorProductEquivOfFiniteNoetherian I M)

/-- Over a Noetherian commutative ring `R`, `I`-adic completion does not increase the projective
dimension of a finitely generated `R`-module `M`. -/
theorem projectiveDimension_le [Module.Finite R M] :
    projectiveDimension (ModuleCat.of (AdicCompletion I R) (AdicCompletion I M)) ≤
      projectiveDimension (ModuleCat.of R M) := by
  rw [projectiveDimension_eq_of_iso (ofTensorProductEquivOfFiniteNoetherian I M).toModuleIso.symm]
  exact ModuleCat.projectiveDimension_tensorProduct_le (AdicCompletion I R) M

end Ascent

section JacobsonDescent

variable {I : Ideal R}

/-- Over a Noetherian commutative ring `R` with `I ≤ (⊥ : Ideal R).jacobson`, an arbitrary
`R`-module `N` is finitely generated over `R` if and only if its scalar extension
`AdicCompletion I R ⊗[R] N` is finitely generated over `AdicCompletion I R`. -/
theorem finite_tensorProduct_iff_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson)
    (N : Type*) [AddCommGroup N] [Module R N] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I R ⊗[R] N) ↔ Module.Finite R N := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  exact ⟨fun _ ↦ Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (AdicCompletion I R),
    fun _ ↦ inferInstance⟩

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- Over a Noetherian commutative ring `R` with `I ≤ (⊥ : Ideal R).jacobson`, the `I`-adic
completion of a finitely generated `R`-module `M` is flat over `AdicCompletion I R` if and only if
`M` is flat over `R`. -/
theorem flat_iff_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) [Module.Finite R M] :
    Module.Flat (AdicCompletion I R) (AdicCompletion I M) ↔ Module.Flat R M := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : Module.Flat (AdicCompletion I R) (AdicCompletion I R ⊗[R] M) :=
    Module.Flat.of_linearEquiv (ofTensorProductEquivOfFiniteNoetherian I M)
  exact Module.Flat.of_flat_tensorProduct R M (AdicCompletion I R)

/-- Over a Noetherian commutative ring `R` with `I ≤ (⊥ : Ideal R).jacobson`, the `I`-adic
completion of a finitely generated `R`-module `M` is projective over `AdicCompletion I R` if and
only if `M` is projective over `R`. -/
theorem projective_iff_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) [Module.Finite R M] :
    Module.Projective (AdicCompletion I R) (AdicCompletion I M) ↔ Module.Projective R M := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  rw [← Module.Projective.iff_projective_tensorProduct (R := R) (M := M) (AdicCompletion I R)]
  let e := ofTensorProductEquivOfFiniteNoetherian I M
  exact ⟨fun _ ↦ .of_equiv e.symm, fun _ ↦ .of_equiv e⟩

/-- Over a Noetherian commutative ring `R` with `I ≤ (⊥ : Ideal R).jacobson`, `I`-adic completion
preserves the projective dimension of every finitely generated `R`-module `M`. -/
theorem projectiveDimension_eq_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson)
    [Module.Finite R M] :
    projectiveDimension (ModuleCat.of (AdicCompletion I R) (AdicCompletion I M)) =
      projectiveDimension (ModuleCat.of R M) := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  rw [projectiveDimension_eq_of_iso (ofTensorProductEquivOfFiniteNoetherian I M).toModuleIso.symm]
  exact ModuleCat.projectiveDimension_tensorProduct (AdicCompletion I R) M

end JacobsonDescent

section LocalSpecialization

variable [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Over a Noetherian local ring `R`, the `(maximalIdeal R)`-adic completion of a finite `R`-module
`M` is flat over `AdicCompletion (maximalIdeal R) R` if and only if `M` is flat over `R`. -/
@[simp]
theorem flat_maximalIdeal_iff [Module.Finite R M] :
    Module.Flat (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) ↔
      Module.Flat R M :=
  flat_iff_of_le_jacobson (IsLocalRing.maximalIdeal_le_jacobson ⊥)

/-- Over a Noetherian local ring `R`, the `(maximalIdeal R)`-adic completion of a finite `R`-module
`M` is projective over `AdicCompletion (maximalIdeal R) R` if and only if `M` is projective over
`R`. -/
@[simp]
theorem projective_maximalIdeal_iff [Module.Finite R M] :
    Module.Projective (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) ↔
      Module.Projective R M :=
  projective_iff_of_le_jacobson (IsLocalRing.maximalIdeal_le_jacobson ⊥)

/-- Over a Noetherian local ring `R`, `(maximalIdeal R)`-adic completion preserves the projective
dimension of every finite `R`-module `M`. -/
@[simp]
theorem projectiveDimension_maximalIdeal_eq [Module.Finite R M] :
    projectiveDimension
        (ModuleCat.of (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M)) =
      projectiveDimension (ModuleCat.of R M) :=
  projectiveDimension_eq_of_le_jacobson (IsLocalRing.maximalIdeal_le_jacobson ⊥)

/-- Over a Noetherian local ring `R`, the `(maximalIdeal R)`-adic completion of a finite `R`-module
`M` is free over `AdicCompletion (maximalIdeal R) R` if and only if `M` is free over `R`. -/
@[simp]
theorem free_maximalIdeal_iff [Module.Finite R M] :
    Module.Free (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) ↔
      Module.Free R M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : Module.Flat R M := (flat_maximalIdeal_iff (M := M)).mp inferInstance
  exact Module.free_of_flat_of_isLocalRing

variable (R M) in
/-- Over a Noetherian local ring `R`, if the `(maximalIdeal R)`-adic completion of a finite
`R`-module `M` is free over `AdicCompletion (maximalIdeal R) R`, then `M` is free over `R` of the
same finite rank. -/
theorem finrank_maximalIdeal_eq_of_free_adicCompletion [Module.Finite R M]
    [Module.Free (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M)] :
    Module.finrank (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) =
      Module.finrank R M := by
  have : Module.Free R M := (free_maximalIdeal_iff (M := M)).mp inferInstance
  exact finrank_eq_of_ne_top M (maximalIdeal.isMaximal R).ne_top

end LocalSpecialization

end NoetherianAscentAndDescent

section LocalFinrank

/-- Over any commutative local ring `R`, `(maximalIdeal R)`-adic completion preserves
`Module.finrank` for every finitely generated free `R`-module `M`. -/
theorem finrank_maximalIdeal_eq (R : Type*) [CommRing R] [IsLocalRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    Module.finrank (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) =
      Module.finrank R M :=
  finrank_eq_of_ne_top M (maximalIdeal.isMaximal R).ne_top

end LocalFinrank

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section SharpnessWitnesses

/-- Primality of the principal ideal `(2)` in `ℤ`, used for the local witnesses on `ℤ_{(2)}`. -/
scoped instance instIsPrimeSpanTwoIntAdic : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two

/-- Positive nontrivial witness on `R = Localization.AtPrime (Ideal.span {(2 : ℤ)})`: the
maximal-ideal completion of the rank-`2` free module `Fin 2 → R` is nontrivial and free of
`Module.finrank` equal to `2` over `AdicCompletion (maximalIdeal R) R`. -/
theorem nontrivial_free_finrank_two_localization_two :
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let I := maximalIdeal R
    Nontrivial (AdicCompletion I (Fin 2 → R)) ∧
      Module.Free (AdicCompletion I R) (AdicCompletion I (Fin 2 → R)) ∧
      Module.finrank (AdicCompletion I R) (AdicCompletion I (Fin 2 → R)) = 2 := by
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let I := maximalIdeal R
  have hntR : Nontrivial (AdicCompletion I R) :=
    nontrivial_iff.mpr (maximalIdeal.isMaximal R).ne_top
  have hntPi : Nontrivial (Fin 2 → AdicCompletion I R) := inferInstance
  exact ⟨(piEquivFin I 2).toEquiv.nontrivial, inferInstance, by
    rw [finrank_maximalIdeal_eq, Module.finrank_fin_fun]⟩

/-- Negative non-tautology witness on `R = Localization.AtPrime (Ideal.span {(2 : ℤ)})`: for the
residue module `M = R ⧸ maximalIdeal R`, the completion `AdicCompletion (maximalIdeal R) M` is
nontrivial and finitely generated over `AdicCompletion (maximalIdeal R) R`, yet neither projective
nor free over `AdicCompletion (maximalIdeal R) R`. -/
theorem nontrivial_finite_not_projective_quotient_maximalIdeal_localization_two :
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let I := maximalIdeal R
    let M := R ⧸ I
    Nontrivial (AdicCompletion I M) ∧
      Module.Finite (AdicCompletion I R) (AdicCompletion I M) ∧
      ¬ Module.Projective (AdicCompletion I R) (AdicCompletion I M) ∧
      ¬ Module.Free (AdicCompletion I R) (AdicCompletion I M) := by
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let I := maximalIdeal R
  let M := R ⧸ I
  have hsmul : I ^ 1 • (⊤ : Submodule R M) = ⊥ := by
    rw [pow_one, Submodule.eq_bot_iff]
    intro x hx
    refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun u v hu hv ↦ by simp [hu, hv])
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right z I hr
  have hcomp : IsAdicComplete I M := TauCeti.isAdicComplete_of_pow_smul_eq_bot hsmul
  have hntM₀ : Nontrivial M :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal R).ne_top
  have hntM : Nontrivial (AdicCompletion I M) :=
    (ofLinearEquiv I M).symm.toEquiv.nontrivial
  have hnot_flat_R : ¬ Module.Flat R M := by
    intro _
    have h2ne : (2 : R) ≠ 0 := by
      have hinj : Function.Injective (algebraMap ℤ R) :=
        IsLocalization.injective R (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
      intro h0
      exact (by decide : (2 : ℤ) ≠ 0) (hinj (by simpa using h0))
    have h2mem : (2 : R) ∈ I := by
      have : algebraMap ℤ R 2 ∈ Ideal.map (algebraMap ℤ R) (Ideal.span {(2 : ℤ)}) :=
        Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ))
      rwa [Localization.AtPrime.map_eq_maximalIdeal, map_ofNat] at this
    have hreg : IsSMulRegular M (2 : R) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h2ne)
    have hzero : (2 : R) • (1 : M) = (2 : R) • (0 : M) := by
      rw [smul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using h2mem)
    exact one_ne_zero (hreg hzero)
  have hnot_proj : ¬ Module.Projective (AdicCompletion I R) (AdicCompletion I M) := by
    rw [projective_maximalIdeal_iff]
    exact fun _ ↦ hnot_flat_R inferInstance
  have hnot_free : ¬ Module.Free (AdicCompletion I R) (AdicCompletion I M) :=
    fun _ ↦ hnot_proj inferInstance
  exact ⟨hntM, inferInstance, hnot_proj, hnot_free⟩

/-- Infinite-rank sharpness witness: the countable-rank free `ℤ`-module `ℕ →₀ ℤ` is free over `ℤ`,
yet at `I = Ideal.span {(2 : ℤ)}` the canonical comparison map
`AdicCompletion.ofTensorProduct I (ℕ →₀ ℤ)` is not surjective because the diagonal Cauchy sequence
`n ↦ ∑ j ∈ Finset.range n, Finsupp.single j (2 ^ j)` has infinitely many nonzero `2`-adic
coordinates. -/
theorem free_and_not_surjective_ofTensorProduct_finsupp_nat_int :
    Module.Free ℤ (ℕ →₀ ℤ) ∧
      ¬ Function.Surjective (ofTensorProduct (Ideal.span {(2 : ℤ)}) (ℕ →₀ ℤ)) := by
  refine ⟨inferInstance, fun hsurj ↦ ?_⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let seq : ℕ → ℕ →₀ ℤ := fun n ↦ ∑ j ∈ Finset.range n, Finsupp.single j ((2 : ℤ) ^ j)
  have hcauchy : ∀ n, seq n ≡ seq (n + 1) [SMOD (I ^ n • ⊤ : Submodule ℤ (ℕ →₀ ℤ))] := by
    intro n
    rw [SModEq.sub_mem, ← neg_mem_iff, neg_sub]
    have hsub : seq (n + 1) - seq n = (2 : ℤ) ^ n • Finsupp.single n (1 : ℤ) := by
      simp [seq, Finset.sum_range_succ]
    rw [hsub]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (2 : ℤ)) n) Submodule.mem_top
  let y : AdicCompletion I (ℕ →₀ ℤ) :=
    mk I (ℕ →₀ ℤ) (AdicCauchySequence.mk I (ℕ →₀ ℤ) seq hcauchy)
  obtain ⟨t, ht⟩ := hsurj y
  have hbound : ∀ z : AdicCompletion I ℤ ⊗[ℤ] (ℕ →₀ ℤ), ∃ N : ℕ, ∀ k ≥ N,
      map I (FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) k) (ofTensorProduct I (ℕ →₀ ℤ) z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      refine ⟨x.support.sup id + 1, fun k hk ↦ ?_⟩
      have hxk : x k = 0 := by
        by_contra hne
        have hle : k ≤ x.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        omega
      rw [ofTensorProduct_tmul, map_smul, map_of]
      simp [hxk]
    | add s₁ s₂ ih₁ ih₂ =>
      obtain ⟨N₁, h₁⟩ := ih₁
      obtain ⟨N₂, h₂⟩ := ih₂
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      rw [map_add, map_add, h₁ k (le_of_max_le_left hk), h₂ k (le_of_max_le_right hk), add_zero]
  obtain ⟨N, hN⟩ := hbound t
  have hyN : map I (FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) N) y = 0 := ht ▸ hN N le_rfl
  have hval : (map I (FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) N) y).val (N + 1) = 0 := by
    rw [hyN]
    rfl
  have hcalc : (map I (FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) N) y).val (N + 1) =
      Submodule.mkQ (I ^ (N + 1) • ⊤ : Submodule ℤ ℤ) ((2 : ℤ) ^ N) := by
    simp only [y, map_mk, mk_apply_coe, AdicCauchySequence.map_apply_coe,
      FunLike.evalLinearMap_apply]
    congr 1
    change (FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) N)
      (∑ j ∈ Finset.range (N + 1), Finsupp.single j ((2 : ℤ) ^ j)) = (2 : ℤ) ^ N
    rw [map_sum, Finset.sum_eq_single N]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem
  rw [hcalc, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul,
    Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hval
  obtain ⟨c, hc⟩ := hval
  have hpos : (0 : ℤ) < (2 : ℤ) ^ N := by positivity
  have heq : (2 : ℤ) ^ N * (1 - 2 * c) = 0 := by
    have hpow : (2 : ℤ) ^ (N + 1) = (2 : ℤ) ^ N * 2 := pow_succ (2 : ℤ) N
    rw [hpow] at hc
    rw [mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
  rcases mul_eq_zero.mp heq with h0 | h1
  · exact hpos.ne' h0
  · omega

/-- Non-Jacobson sharpness witness: over the Noetherian product ring `R = ℤ × ZMod 4`, the
idempotent ideal `I = Ideal.span {((1 : ℤ), (0 : ZMod 4))}` does not lie in the Jacobson radical of
`R`, and the cyclic finite `R`-module `M = R ⧸ Ideal.span {((2 : ℤ), (0 : ZMod 4))}` has nontrivial
free (hence projective) `I`-adic completion over `AdicCompletion I R`, whereas `M` is neither flat
nor projective over `R`. -/
theorem free_completion_and_not_flat_prod_int_zmod :
    let R := ℤ × ZMod 4
    let I : Ideal R := Ideal.span {((1 : ℤ), (0 : ZMod 4))}
    let M := R ⧸ Ideal.span {((2 : ℤ), (0 : ZMod 4))}
    IsNoetherianRing R ∧
      Module.Finite R M ∧
      Nontrivial (AdicCompletion I R) ∧
      Module.Free (AdicCompletion I R) (AdicCompletion I M) ∧
      Module.Projective (AdicCompletion I R) (AdicCompletion I M) ∧
      ¬ Module.Flat R M ∧
      ¬ Module.Projective R M := by
  let R := ℤ × ZMod 4
  let I : Ideal R := Ideal.span {((1 : ℤ), (0 : ZMod 4))}
  let J : Ideal R := Ideal.span {((2 : ℤ), (0 : ZMod 4))}
  let M := R ⧸ J
  have hnoethZ4 : IsNoetherianRing (ZMod 4) :=
    isNoetherianRing_of_surjective ℤ (ZMod 4) (Int.castRingHom (ZMod 4)) ZMod.intCast_surjective
  have hnoeth : IsNoetherianRing R := inferInstance
  have hfin : Module.Finite R M := inferInstance
  have hIne : I ≠ ⊤ := by
    intro htop
    have hmem : ((0 : ℤ), (1 : ZMod 4)) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨⟨a, b⟩, hab⟩ := hmem
    have h2 : (1 : ZMod 4) = 0 := by simpa using congrArg Prod.snd hab
    exact (by decide : (1 : ZMod 4) ≠ 0) h2
  have hntR : Nontrivial (AdicCompletion I R) := nontrivial_iff.mpr hIne
  have hJtop (n : ℕ) : (I ^ n • ⊤ : Submodule R J) = ⊤ := by
    rcases n with _ | n
    · simp
    · rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have he1 : ((1 : ℤ), (0 : ZMod 4)) ∈ I ^ (n + 1) := by
        have hpow : (((1 : ℤ), (0 : ZMod 4)) : R) ^ (n + 1) = ((1 : ℤ), (0 : ZMod 4)) := by
          ext <;> simp
        rw [← hpow]
        exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (n + 1)
      have heq : (⟨(a, b) * ((2 : ℤ), (0 : ZMod 4)), hx⟩ : J) =
          (((1 : ℤ), (0 : ZMod 4)) : R) • (⟨(a, b) * ((2 : ℤ), (0 : ZMod 4)), hx⟩ : J) := by
        ext <;> simp
      rw [heq]
      exact Submodule.smul_mem_smul he1 Submodule.mem_top
  have hsubJ : Subsingleton (AdicCompletion I J) := by
    refine ⟨fun x y ↦ ext fun n ↦ ?_⟩
    have : Subsingleton (J ⧸ (I ^ n • ⊤ : Submodule R J)) :=
      Submodule.Quotient.subsingleton_iff.mpr (hJtop n)
    exact Subsingleton.elim _ _
  let π : R →ₗ[R] M := Submodule.mkQ J
  have hexact : Function.Exact (map I J.subtype) (map I π) :=
    map_exact J.injective_subtype (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J)
  have hsurj : Function.Surjective (map I π) :=
    map_surjective I (Submodule.mkQ_surjective J)
  have hinj : Function.Injective (map I π) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨w, rfl⟩ := (hexact z).mp hz
    rw [Subsingleton.elim w 0, LinearMap.map_zero]
    exact Submodule.zero_mem _
  let eM : AdicCompletion I R ≃ₗ[AdicCompletion I R] AdicCompletion I M :=
    LinearEquiv.ofBijective (map I π) ⟨hinj, hsurj⟩
  have hfree : Module.Free (AdicCompletion I R) (AdicCompletion I M) :=
    Module.Free.of_equiv eM
  have hproj : Module.Projective (AdicCompletion I R) (AdicCompletion I M) :=
    inferInstance
  have hnot_flat : ¬ Module.Flat R M := by
    intro _
    have hregR : (((2 : ℤ), (1 : ZMod 4)) : R) ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff_right]
      rintro ⟨a, b⟩ hab
      have ha : a * (2 : ℤ) = 0 := congrArg Prod.fst hab
      have hb : b * (1 : ZMod 4) = 0 := congrArg Prod.snd hab
      ext
      · exact (mul_eq_zero.mp ha).resolve_right (by decide)
      · simpa using hb
    have hregM : IsSMulRegular M (((2 : ℤ), (1 : ZMod 4)) : R) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors hregR
    let m₀ : M := Ideal.Quotient.mk J ((1 : ℤ), (0 : ZMod 4))
    have hm₀_zero :
        (((2 : ℤ), (1 : ZMod 4)) : R) • m₀ = (((2 : ℤ), (1 : ZMod 4)) : R) • (0 : M) := by
      rw [smul_zero]
      change Ideal.Quotient.mk J (((2 : ℤ), (1 : ZMod 4)) * ((1 : ℤ), (0 : ZMod 4))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hmul : (((2 : ℤ), (1 : ZMod 4)) * ((1 : ℤ), (0 : ZMod 4)) : R) =
          ((2 : ℤ), (0 : ZMod 4)) := by ext <;> simp
      rw [hmul]
      exact Ideal.mem_span_singleton_self _
    have hm₀_eq := hregM hm₀_zero
    change Ideal.Quotient.mk J ((1 : ℤ), (0 : ZMod 4)) = 0 at hm₀_eq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm₀_eq
    obtain ⟨⟨c, d⟩, hcd⟩ := hm₀_eq
    have hc : (2 : ℤ) * c = 1 := by
      have h1 := congrArg Prod.fst hcd
      exact h1.symm
    omega
  have hnot_proj : ¬ Module.Projective R M := fun _ ↦ hnot_flat inferInstance
  exact ⟨hnoeth, hfin, hntR, hfree, hproj, hnot_flat, hnot_proj⟩

end SharpnessWitnesses

end AdicCompletion
