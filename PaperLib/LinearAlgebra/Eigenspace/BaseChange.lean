module


public import TauCeti.LinearAlgebra.Charpoly.Roots
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Quotient

import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Flat Scalar Extension and Faithfully Flat Descent of Generalized Eigenspaces

Let `R` be a commutative ring, `A` a commutative `R`-algebra, `M` an `R`-module, and
`f : Module.End R M` an `R`-linear endomorphism. Extending scalars along `R → A` sends submodules
`p ≤ M` to `p.baseChange A ≤ A ⊗[R] M` and endomorphisms `f` to `f.baseChange A`. This module
develops the behavior of generalized eigenspaces, generalized eigenranges, eigenvalues,
stabilization indices, and ground-ring spanning under arbitrary, flat, and faithfully flat scalar
extensions:

1. **Unconditional base change and flat-cokernel eigenspaces**:
   shifted powers, polynomial evaluation, unconditional generalized-eigenspace inclusions across
   `ℕ∞`, unconditional commutation of finite-order generalized eigenranges and eigenrange
   cokernels, and generalized-eigenspace commutation over *arbitrary* (possibly non-flat)
   algebras whenever `M ⧸ f.genEigenrange μ k` is flat over `R`.
2. **Flat scalar extension at arbitrary index `k : ℕ∞`**:
   commutation of `genEigenspace` across `ℕ∞` and `maxGenEigenspace` without Noetherian
   hypotheses, together with canonical `A`-linear equivalences
   `A ⊗[R] f.genEigenspace μ k ≃ₗ[A] genEigenspace (f.baseChange A) (algebraMap R A μ) k`.
3. **Faithfully flat descent**:
   descent of pure-tensor generalized-eigenspace membership, uniform/ordinary/generalized
   eigenvalues, generalized-eigenspace inclusions and equalities, Noetherian stabilization indices
   `maxUnifEigenspaceIndex`, and ground-ring generalized-eigenspace spanning.
4. **Sharpness and nontrivial witnesses**:
   failure of eigenspace commutation for `2 • 1` along `ℤ → ZMod 2`, contrasted with universal
   non-flat-algebra commutation and faithfully flat descent for the split projection `fstProjEndo`
   on `ℤ × ℤ`.

## Main declarations

- `Submodule.baseChange_eq_bot_iff`, `Submodule.baseChange_eq_top_iff`,
  `Submodule.baseChange_ne_bot_iff`: faithfully flat descent of bottom and top submodules.
- `Module.End.baseChange_sub_smul_one_pow`, `Module.End.baseChange_aeval`: scalar extension of
  shifted powers and polynomial evaluations of endomorphisms.
- `Module.End.baseChange_genEigenspace_le`, `Module.End.genEigenrange_nat_baseChange`,
  `Module.End.quotientGenEigenrangeNatBaseChangeEquiv`: unconditional generalized-eigenspace
  inclusion, finite-index eigenrange commutation, and eigenrange-cokernel isomorphism.
- `Module.End.genEigenspace_nat_baseChange_of_flat_quotient_genEigenrange`,
  `Module.End.genEigenspace_nat_baseChange_of_isCompl_of_flat`: non-flat-algebra generalized
  eigenspace base change under flat eigenrange cokernels or flat Fitting complements.
- `Module.End.genEigenspace_baseChange_of_flat`, `Module.End.maxGenEigenspace_baseChange_of_flat`,
  `Module.End.genEigenspaceBaseChangeEquiv`, `Module.End.eigenspaceBaseChangeEquiv`,
  `Module.End.maxGenEigenspaceBaseChangeEquiv`: flat base change at arbitrary index `k : ℕ∞`.
- `Module.End.one_tmul_mem_genEigenspace_baseChange_iff`,
  `Module.End.hasUnifEigenvalue_baseChange_iff`,
  `Module.End.hasEigenvalue_baseChange_algebraMap_iff`,
  `Module.End.hasGenEigenvalue_baseChange_iff`, `Module.End.genEigenspace_baseChange_le_iff`,
  `Module.End.genEigenspace_baseChange_eq_iff`, `Module.End.maxUnifEigenspaceIndex_baseChange`,
  `Module.End.biSup_genEigenspace_baseChange_eq_top_iff`,
  `Module.End.iSup_genEigenspace_baseChange_eq_top_iff`,
  `Module.End.iSup_eigenspace_baseChange_eq_top_iff`,
  `Module.End.iSup_maxGenEigenspace_baseChange_eq_top_iff`: faithfully flat spectral descent.
- `Module.End.eigenspace_baseChange_zmod_two_ne_baseChange_eigenspace`,
  `Module.End.fstProjEndo`, `Module.End.eigenspace_fstProjEndo_baseChange_eq`: sharpness of
  flatness and nontrivial positive witnesses.
-/

@[expose] public section

open scoped TensorProduct

/-! ### Unconditional kernel inclusion and faithfully flat submodule descent -/

namespace LinearMap

variable {R M N : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- For an arbitrary coefficient algebra `A`, the scalar extension of the kernel of an `R`-linear
map `f : M →ₗ[R] N` is contained in the kernel of `f.baseChange A`. -/
theorem baseChange_ker_le (f : M →ₗ[R] N) :
    (LinearMap.ker f).baseChange A ≤ LinearMap.ker (f.baseChange A) := by
  rw [Submodule.baseChange_le_iff_le_comap]
  intro m hm
  change f.baseChange A (1 ⊗ₜ[R] m) = 0
  rw [baseChange_tmul, mem_ker.mp hm, TensorProduct.tmul_zero]

end LinearMap

namespace Submodule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [Module.FaithfullyFlat R A]
  [AddCommGroup M] [Module R M]

/-- Over a faithfully flat `R`-algebra `A`, the scalar extension `p.baseChange A` of a submodule
`p ≤ M` is `⊥` if and only if `p = ⊥`. -/
@[simp, grind =]
theorem baseChange_eq_bot_iff {p : Submodule R M} :
    p.baseChange A = ⊥ ↔ p = ⊥ := by
  rw [← baseChange_bot (R := R) (M := M) (A := A), baseChange_inj]

/-- Over a faithfully flat `R`-algebra `A`, the scalar extension `p.baseChange A` of a submodule
`p ≤ M` is `⊤` if and only if `p = ⊤`. -/
@[simp, grind =]
theorem baseChange_eq_top_iff {p : Submodule R M} :
    p.baseChange A = ⊤ ↔ p = ⊤ := by
  rw [← baseChange_top (R := R) (M := M) (A := A), baseChange_inj]

/-- Over a faithfully flat `R`-algebra `A`, the scalar extension `p.baseChange A` of a submodule
`p ≤ M` is nonzero if and only if `p` is nonzero. -/
theorem baseChange_ne_bot_iff {p : Submodule R M} :
    p.baseChange A ≠ ⊥ ↔ p ≠ ⊥ :=
  not_congr baseChange_eq_bot_iff

end Submodule

namespace Module.End

/-! ### Unconditional base change of shifted powers, eigenranges, and flat-cokernel eigenspaces -/

section Unconditional

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Extending scalars commutes with shifting an `R`-linear endomorphism `f` by `μ • 1`. -/
theorem baseChange_sub_smul_one (f : End R M) (μ : R) :
    (f - μ • (1 : End R M)).baseChange A =
      f.baseChange A - (algebraMap R A μ) • (1 : End A (A ⊗[R] M)) := by
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_one,
    algebraMap_smul]

/-- Extending scalars commutes with `k`-th powers of the shifted endomorphism `f - μ • 1`. -/
theorem baseChange_sub_smul_one_pow (f : End R M) (μ : R) (k : ℕ) :
    (((f - μ • (1 : End R M)) ^ k).baseChange A) =
      (f.baseChange A - (algebraMap R A μ) • (1 : End A (A ⊗[R] M))) ^ k := by
  rw [LinearMap.baseChange_pow, baseChange_sub_smul_one]

/-- Extending scalars commutes with polynomial evaluation on an endomorphism `f : End R M`:
`(Polynomial.aeval f p).baseChange A` agrees with evaluating `p.map (algebraMap R A)` at
`f.baseChange A`. -/
theorem baseChange_aeval (f : End R M) (p : Polynomial R) :
    (Polynomial.aeval f p).baseChange A =
      Polynomial.aeval (f.baseChange A) (p.map (algebraMap R A)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.baseChange_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, LinearMap.baseChange_smul, LinearMap.baseChange_pow,
      smul_mul_assoc, one_mul, smul_assoc, one_smul]

/-- Unconditionally over any commutative `R`-algebra `A`, the scalar extension of the generalized
eigenspace `f.genEigenspace μ k` is contained in the generalized eigenspace of `f.baseChange A` at
`algebraMap R A μ` for every index `k : ℕ∞`. -/
theorem baseChange_genEigenspace_le (f : End R M) (μ : R) (k : ℕ∞) :
    (f.genEigenspace μ k).baseChange A ≤
      genEigenspace (f.baseChange A) (algebraMap R A μ) k := by
  rw [genEigenspace_eq_iSup_genEigenspace_nat, genEigenspace_eq_iSup_genEigenspace_nat,
    Submodule.baseChange_iSup]
  refine iSup_mono fun ⟨m, _⟩ ↦ ?_
  rw [genEigenspace_nat, genEigenspace_nat, ← baseChange_sub_smul_one_pow]
  exact LinearMap.baseChange_ker_le A _

/-- Unconditionally over any commutative `R`-algebra `A`, `(f.eigenspace μ).baseChange A` is
contained in `eigenspace (f.baseChange A) (algebraMap R A μ)`. -/
theorem baseChange_eigenspace_le (f : End R M) (μ : R) :
    (f.eigenspace μ).baseChange A ≤ eigenspace (f.baseChange A) (algebraMap R A μ) :=
  baseChange_genEigenspace_le f μ 1

/-- Unconditionally over any commutative `R`-algebra `A`, `(f.maxGenEigenspace μ).baseChange A` is
contained in `maxGenEigenspace (f.baseChange A) (algebraMap R A μ)`. -/
theorem baseChange_maxGenEigenspace_le (f : End R M) (μ : R) :
    (f.maxGenEigenspace μ).baseChange A ≤
      maxGenEigenspace (f.baseChange A) (algebraMap R A μ) :=
  baseChange_genEigenspace_le f μ ⊤

/-- If `x ∈ f.genEigenspace μ k`, then every pure tensor `a ⊗ₜ[R] x` lies in
`genEigenspace (f.baseChange A) (algebraMap R A μ) k`. -/
theorem tmul_mem_genEigenspace_baseChange {f : End R M} {μ : R} {k : ℕ∞} {x : M}
    (hx : x ∈ f.genEigenspace μ k) (a : A) :
    a ⊗ₜ[R] x ∈ genEigenspace (f.baseChange A) (algebraMap R A μ) k :=
  baseChange_genEigenspace_le f μ k (Submodule.tmul_mem_baseChange_of_mem a hx)

/-- If `x ∈ f.eigenspace μ`, then every pure tensor `a ⊗ₜ[R] x` lies in
`eigenspace (f.baseChange A) (algebraMap R A μ)`. -/
theorem tmul_mem_eigenspace_baseChange {f : End R M} {μ : R} {x : M}
    (hx : x ∈ f.eigenspace μ) (a : A) :
    a ⊗ₜ[R] x ∈ eigenspace (f.baseChange A) (algebraMap R A μ) :=
  tmul_mem_genEigenspace_baseChange hx a

/-- If `x ∈ f.maxGenEigenspace μ`, then every pure tensor `a ⊗ₜ[R] x` lies in
`maxGenEigenspace (f.baseChange A) (algebraMap R A μ)`. -/
theorem tmul_mem_maxGenEigenspace_baseChange {f : End R M} {μ : R} {x : M}
    (hx : x ∈ f.maxGenEigenspace μ) (a : A) :
    a ⊗ₜ[R] x ∈ maxGenEigenspace (f.baseChange A) (algebraMap R A μ) :=
  tmul_mem_genEigenspace_baseChange hx a

/-- Because tensoring with `A` is right-exact, finite-order generalized eigenranges commute
unconditionally with scalar extension along any commutative `R`-algebra `A`. -/
theorem genEigenrange_nat_baseChange (f : End R M) (μ : R) (k : ℕ) :
    genEigenrange (f.baseChange A) (algebraMap R A μ) k =
      (f.genEigenrange μ k).baseChange A := by
  rw [genEigenrange_nat, genEigenrange_nat, ← baseChange_sub_smul_one_pow,
    LinearMap.range_baseChange]

/-- Unconditionally over any commutative `R`-algebra `A`, `(f.genEigenrange μ k).baseChange A` is
contained in `genEigenrange (f.baseChange A) (algebraMap R A μ) k` for every `k : ℕ∞`. -/
theorem baseChange_genEigenrange_le (f : End R M) (μ : R) (k : ℕ∞) :
    (f.genEigenrange μ k).baseChange A ≤
      genEigenrange (f.baseChange A) (algebraMap R A μ) k := by
  refine le_iInf₂ fun m hm ↦ ?_
  rw [← genEigenrange_nat, genEigenrange_nat_baseChange]
  refine Submodule.baseChange_mono A ?_
  rw [genEigenrange_nat]
  exact iInf₂_le m hm

/-- The canonical unconditional `A`-linear isomorphism between `A ⊗[R] (M ⧸ f.genEigenrange μ k)`
and `(A ⊗[R] M) ⧸ genEigenrange (f.baseChange A) (algebraMap R A μ) k` at finite `k : ℕ`. -/
noncomputable def quotientGenEigenrangeNatBaseChangeEquiv
    (f : End R M) (μ : R) (k : ℕ) :
    A ⊗[R] (M ⧸ f.genEigenrange μ k) ≃ₗ[A]
      (A ⊗[R] M) ⧸ genEigenrange (f.baseChange A) (algebraMap R A μ) k :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A)
      (Submodule.quotEquivOfEq _ _ genEigenrange_nat)).trans <|
    (((f - μ • (1 : End R M)) ^ k).cokernelBaseChangeEquiv (S := A)).trans <|
      Submodule.quotEquivOfEq _ _ (by
        rw [baseChange_sub_smul_one_pow, ← genEigenrange_nat])

/-- Definitional unfolding of `quotientGenEigenrangeNatBaseChangeEquiv`. -/
theorem quotientGenEigenrangeNatBaseChangeEquiv_def (f : End R M) (μ : R) (k : ℕ) :
    quotientGenEigenrangeNatBaseChangeEquiv (A := A) f μ k =
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A)
          (Submodule.quotEquivOfEq _ _ genEigenrange_nat)).trans <|
        (((f - μ • (1 : End R M)) ^ k).cokernelBaseChangeEquiv (S := A)).trans <|
          Submodule.quotEquivOfEq _ _ (by
            rw [baseChange_sub_smul_one_pow, ← genEigenrange_nat])) :=
  rfl

/-- `quotientGenEigenrangeNatBaseChangeEquiv` sends `a ⊗ₜ [m]` to `[a ⊗ₜ m]`. -/
@[simp, grind =]
theorem quotientGenEigenrangeNatBaseChangeEquiv_tmul_mk
    (f : End R M) (μ : R) (k : ℕ) (a : A) (m : M) :
    quotientGenEigenrangeNatBaseChangeEquiv f μ k (a ⊗ₜ[R] Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (a ⊗ₜ[R] m) := by
  simp [quotientGenEigenrangeNatBaseChangeEquiv_def]

/-- The inverse of `quotientGenEigenrangeNatBaseChangeEquiv` sends `[a ⊗ₜ m]` to `a ⊗ₜ [m]`. -/
@[simp, grind =]
theorem quotientGenEigenrangeNatBaseChangeEquiv_symm_mk_tmul
    (f : End R M) (μ : R) (k : ℕ) (a : A) (m : M) :
    (quotientGenEigenrangeNatBaseChangeEquiv f μ k).symm (Submodule.Quotient.mk (a ⊗ₜ[R] m)) =
      a ⊗ₜ[R] Submodule.Quotient.mk m := by
  rw [LinearEquiv.symm_apply_eq]
  simp

/-- When `M ⧸ f.genEigenrange μ k` at a finite exponent `k : ℕ` is flat as an `R`-module, the
order-`k` generalized eigenspace commutes with scalar extension to *every* commutative `R`-algebra
`A`, with no flatness assumption on `A`. -/
theorem genEigenspace_nat_baseChange_of_flat_quotient_genEigenrange
    (f : End R M) (μ : R) (k : ℕ) [Module.Flat R (M ⧸ f.genEigenrange μ k)] :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k =
      (f.genEigenspace μ k).baseChange A := by
  have : Module.Flat R (M ⧸ LinearMap.range ((f - μ • (1 : End R M)) ^ k)) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ genEigenrange_nat).symm
  rw [genEigenspace_nat, genEigenspace_nat, ← baseChange_sub_smul_one_pow,
    LinearMap.ker_baseChange_of_flat_quotient_range]

/-- When `M` splits as `f.genEigenspace μ k ⊕ f.genEigenrange μ k` at finite `k : ℕ` and
`f.genEigenspace μ k` is flat over `R`, the order-`k` generalized eigenspace commutes with scalar
extension to *every* commutative `R`-algebra `A`, with no flatness assumption on `A`. -/
theorem genEigenspace_nat_baseChange_of_isCompl_of_flat
    (f : End R M) (μ : R) (k : ℕ)
    (h : IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k))
    [Module.Flat R (f.genEigenspace μ k)] :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k =
      (f.genEigenspace μ k).baseChange A := by
  have : Module.Flat R (M ⧸ f.genEigenrange μ k) :=
    Module.Flat.of_linearEquiv
      (Submodule.quotientEquivOfIsCompl (f.genEigenrange μ k) (f.genEigenspace μ k) h.symm)
  exact genEigenspace_nat_baseChange_of_flat_quotient_genEigenrange f μ k

end Unconditional

/-! ### Flat scalar extension at arbitrary index `k : ℕ∞` -/

section Flat

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.Flat R A]

/-- Over a flat commutative `R`-algebra `A`, generalized eigenspaces commute with scalar extension
at every index `k : ℕ∞` (finite or `⊤`), with no Noetherian hypothesis on `M`. -/
theorem genEigenspace_baseChange_of_flat (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k =
      (f.genEigenspace μ k).baseChange A := by
  rw [genEigenspace_eq_iSup_genEigenspace_nat, genEigenspace_eq_iSup_genEigenspace_nat,
    Submodule.baseChange_iSup]
  congr with ⟨m, _⟩
  rw [genEigenspace_nat, genEigenspace_nat, ← baseChange_sub_smul_one_pow,
    LinearMap.ker_baseChange_of_flat]

/-- Over a flat commutative `R`-algebra `A`, the maximal generalized eigenspace commutes with
scalar extension with no Noetherian hypothesis on `M`. -/
theorem maxGenEigenspace_baseChange_of_flat (f : End R M) (μ : R) :
    maxGenEigenspace (f.baseChange A) (algebraMap R A μ) =
      (f.maxGenEigenspace μ).baseChange A :=
  genEigenspace_baseChange_of_flat f μ ⊤

/-- Over a flat commutative `R`-algebra `A`, the supremum of generalized eigenspaces of
`f.baseChange A` over `s : Set R` equals the scalar extension of `⨆ μ ∈ s, f.genEigenspace μ k`. -/
theorem baseChange_biSup_genEigenspace_of_flat (f : End R M) (s : Set R) (k : ℕ∞) :
    (⨆ μ ∈ s, genEigenspace (f.baseChange A) (algebraMap R A μ) k) =
      (⨆ μ ∈ s, f.genEigenspace μ k).baseChange A := by
  simp_rw [Submodule.baseChange_iSup, genEigenspace_baseChange_of_flat]

/-- Over a flat commutative `R`-algebra `A`, the supremum of generalized eigenspaces of
`f.baseChange A` over `R` equals the scalar extension of `⨆ μ : R, f.genEigenspace μ k`. -/
theorem baseChange_iSup_genEigenspace_of_flat (f : End R M) (k : ℕ∞) :
    (⨆ μ : R, genEigenspace (f.baseChange A) (algebraMap R A μ) k) =
      (⨆ μ : R, f.genEigenspace μ k).baseChange A := by
  simp_rw [Submodule.baseChange_iSup, genEigenspace_baseChange_of_flat]

/-- Over a flat commutative `R`-algebra `A`, the canonical `A`-linear isomorphism
`A ⊗[R] f.genEigenspace μ k ≃ₗ[A] genEigenspace (f.baseChange A) (algebraMap R A μ) k` sending
`a ⊗ₜ x` to `a ⊗ₜ (x : M)` for any index `k : ℕ∞`. -/
noncomputable def genEigenspaceBaseChangeEquiv (f : End R M) (μ : R) (k : ℕ∞) :
    A ⊗[R] f.genEigenspace μ k ≃ₗ[A]
      genEigenspace (f.baseChange A) (algebraMap R A μ) k :=
  (Submodule.toBaseChange.toLinearEquiv A (f.genEigenspace μ k)).trans
    (LinearEquiv.ofEq _ _ (genEigenspace_baseChange_of_flat (A := A) f μ k).symm)

/-- Definitional unfolding of `genEigenspaceBaseChangeEquiv`. -/
theorem genEigenspaceBaseChangeEquiv_def (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspaceBaseChangeEquiv (A := A) f μ k =
      (Submodule.toBaseChange.toLinearEquiv A (f.genEigenspace μ k)).trans
        (LinearEquiv.ofEq _ _ (genEigenspace_baseChange_of_flat (A := A) f μ k).symm) :=
  rfl

/-- `genEigenspaceBaseChangeEquiv` acts on pure tensors `a ⊗ₜ x` as `a ⊗ₜ (x : M)`. -/
@[simp, grind =]
theorem coe_genEigenspaceBaseChangeEquiv_tmul
    (f : End R M) (μ : R) (k : ℕ∞) (a : A) (x : f.genEigenspace μ k) :
    ((genEigenspaceBaseChangeEquiv f μ k (a ⊗ₜ[R] x) : A ⊗[R] M)) = a ⊗ₜ[R] (x : M) :=
  rfl

/-- The inverse of `genEigenspaceBaseChangeEquiv` sends `⟨a ⊗ₜ x, _⟩` to `a ⊗ₜ x`. -/
@[simp, grind =]
theorem genEigenspaceBaseChangeEquiv_symm_tmul
    (f : End R M) (μ : R) (k : ℕ∞) (a : A) (x : f.genEigenspace μ k) :
    (genEigenspaceBaseChangeEquiv f μ k).symm
      ⟨a ⊗ₜ[R] (x : M), tmul_mem_genEigenspace_baseChange x.property a⟩ = a ⊗ₜ[R] x := by
  apply (genEigenspaceBaseChangeEquiv f μ k).injective
  ext
  simp

/-- Over a flat commutative `R`-algebra `A`, the canonical `A`-linear isomorphism
`A ⊗[R] f.eigenspace μ ≃ₗ[A] eigenspace (f.baseChange A) (algebraMap R A μ)`. -/
noncomputable def eigenspaceBaseChangeEquiv (f : End R M) (μ : R) :
    A ⊗[R] f.eigenspace μ ≃ₗ[A] eigenspace (f.baseChange A) (algebraMap R A μ) :=
  genEigenspaceBaseChangeEquiv f μ 1

/-- Definitional unfolding of `eigenspaceBaseChangeEquiv`. -/
theorem eigenspaceBaseChangeEquiv_def (f : End R M) (μ : R) :
    eigenspaceBaseChangeEquiv (A := A) f μ = genEigenspaceBaseChangeEquiv (A := A) f μ 1 :=
  rfl

/-- `eigenspaceBaseChangeEquiv` acts on pure tensors `a ⊗ₜ x` as `a ⊗ₜ (x : M)`. -/
@[simp, grind =]
theorem coe_eigenspaceBaseChangeEquiv_tmul
    (f : End R M) (μ : R) (a : A) (x : f.eigenspace μ) :
    ((eigenspaceBaseChangeEquiv f μ (a ⊗ₜ[R] x) : A ⊗[R] M)) = a ⊗ₜ[R] (x : M) :=
  rfl

/-- The inverse of `eigenspaceBaseChangeEquiv` sends `⟨a ⊗ₜ x, _⟩` to `a ⊗ₜ x`. -/
@[simp, grind =]
theorem eigenspaceBaseChangeEquiv_symm_tmul
    (f : End R M) (μ : R) (a : A) (x : f.eigenspace μ) :
    (eigenspaceBaseChangeEquiv f μ).symm
      ⟨a ⊗ₜ[R] (x : M), tmul_mem_eigenspace_baseChange x.property a⟩ = a ⊗ₜ[R] x :=
  genEigenspaceBaseChangeEquiv_symm_tmul f μ 1 a x

/-- Over a flat commutative `R`-algebra `A`, the canonical `A`-linear isomorphism
`A ⊗[R] f.maxGenEigenspace μ ≃ₗ[A] maxGenEigenspace (f.baseChange A) (algebraMap R A μ)`, with no
Noetherian hypothesis on `M`. -/
noncomputable def maxGenEigenspaceBaseChangeEquiv (f : End R M) (μ : R) :
    A ⊗[R] f.maxGenEigenspace μ ≃ₗ[A]
      maxGenEigenspace (f.baseChange A) (algebraMap R A μ) :=
  genEigenspaceBaseChangeEquiv f μ ⊤

/-- Definitional unfolding of `maxGenEigenspaceBaseChangeEquiv`. -/
theorem maxGenEigenspaceBaseChangeEquiv_def (f : End R M) (μ : R) :
    maxGenEigenspaceBaseChangeEquiv (A := A) f μ = genEigenspaceBaseChangeEquiv (A := A) f μ ⊤ :=
  rfl

/-- `maxGenEigenspaceBaseChangeEquiv` acts on pure tensors `a ⊗ₜ x` as `a ⊗ₜ (x : M)`. -/
@[simp, grind =]
theorem coe_maxGenEigenspaceBaseChangeEquiv_tmul
    (f : End R M) (μ : R) (a : A) (x : f.maxGenEigenspace μ) :
    ((maxGenEigenspaceBaseChangeEquiv f μ (a ⊗ₜ[R] x) : A ⊗[R] M)) = a ⊗ₜ[R] (x : M) :=
  rfl

/-- The inverse of `maxGenEigenspaceBaseChangeEquiv` sends `⟨a ⊗ₜ x, _⟩` to `a ⊗ₜ x`. -/
@[simp, grind =]
theorem maxGenEigenspaceBaseChangeEquiv_symm_tmul
    (f : End R M) (μ : R) (a : A) (x : f.maxGenEigenspace μ) :
    (maxGenEigenspaceBaseChangeEquiv f μ).symm
      ⟨a ⊗ₜ[R] (x : M), tmul_mem_maxGenEigenspace_baseChange x.property a⟩ = a ⊗ₜ[R] x :=
  genEigenspaceBaseChangeEquiv_symm_tmul f μ ⊤ a x

end Flat

/-! ### Faithfully flat descent of eigenvalues, stabilization indices, and spanning -/

section NoetherianStabilization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]

/-- Over a Noetherian `R`-module `M`, the stabilization index `f.maxUnifEigenspaceIndex μ` is at
most `k` if and only if `f.genEigenspace μ k = f.genEigenspace μ ⊤`. -/
theorem maxUnifEigenspaceIndex_le_iff (f : End R M) (μ : R) (k : ℕ) :
    f.maxUnifEigenspaceIndex μ ≤ k ↔ f.genEigenspace μ k = f.genEigenspace μ ⊤ := by
  constructor
  · intro hk
    rw [genEigenspace_top_eq_maxUnifEigenspaceIndex]
    exact genEigenspace_eq_genEigenspace_maxUnifEigenspaceIndex_of_le f μ hk
  · intro hk
    refine Nat.sInf_le fun m hm ↦ le_antisymm ?_ ?_
    · exact (f.genEigenspace μ).monotone (WithTop.coeOrderHom.monotone hm)
    · change f.genEigenspace μ m ≤ f.genEigenspace μ k
      rw [hk]
      exact (f.genEigenspace μ).monotone le_top

end NoetherianStabilization

section FaithfullyFlat

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]
  [AddCommGroup M] [Module R M]

/-- Over a faithfully flat commutative `R`-algebra `A`, `1 ⊗ₜ[R] m` belongs to
`genEigenspace (f.baseChange A) (algebraMap R A μ) k` if and only if `m ∈ f.genEigenspace μ k`. -/
@[simp, grind =]
theorem one_tmul_mem_genEigenspace_baseChange_iff
    (f : End R M) (μ : R) (k : ℕ∞) (m : M) :
    (1 : A) ⊗ₜ[R] m ∈ genEigenspace (f.baseChange A) (algebraMap R A μ) k ↔
      m ∈ f.genEigenspace μ k := by
  rw [genEigenspace_baseChange_of_flat, Submodule.one_tmul_mem_baseChange_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, `genEigenspace (f.baseChange A)` vanishes
if and only if `f.genEigenspace` vanishes. -/
@[simp, grind =]
theorem genEigenspace_baseChange_eq_bot_iff (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k = ⊥ ↔
      f.genEigenspace μ k = ⊥ := by
  rw [genEigenspace_baseChange_of_flat, Submodule.baseChange_eq_bot_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, `genEigenspace (f.baseChange A)` is `⊤`
if and only if `f.genEigenspace` is `⊤`. -/
@[simp, grind =]
theorem genEigenspace_baseChange_eq_top_iff (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k = ⊤ ↔
      f.genEigenspace μ k = ⊤ := by
  rw [genEigenspace_baseChange_of_flat, Submodule.baseChange_eq_top_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, `algebraMap R A μ` is a uniform generalized
eigenvalue of `f.baseChange A` at index `k : ℕ∞` if and only if `μ` is a uniform generalized
eigenvalue of `f` at index `k`. -/
@[simp, grind =]
theorem hasUnifEigenvalue_baseChange_iff (f : End R M) (μ : R) (k : ℕ∞) :
    HasUnifEigenvalue (f.baseChange A) (algebraMap R A μ) k ↔ f.HasUnifEigenvalue μ k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, ne_eq, ne_eq, genEigenspace_baseChange_eq_bot_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, `algebraMap R A μ` is an eigenvalue of
`f.baseChange A` if and only if `μ` is an eigenvalue of `f`. -/
theorem hasEigenvalue_baseChange_algebraMap_iff (f : End R M) (μ : R) :
    HasEigenvalue (f.baseChange A) (algebraMap R A μ) ↔ f.HasEigenvalue μ :=
  hasUnifEigenvalue_baseChange_iff f μ 1

/-- Over a faithfully flat commutative `R`-algebra `A`, `algebraMap R A μ` is an order-`k`
generalized eigenvalue of `f.baseChange A` if and only if `μ` is an order-`k` generalized
eigenvalue of `f`. -/
theorem hasGenEigenvalue_baseChange_iff (f : End R M) (μ : R) (k : ℕ) :
    HasGenEigenvalue (f.baseChange A) (algebraMap R A μ) k ↔ f.HasGenEigenvalue μ k :=
  hasUnifEigenvalue_baseChange_iff f μ k

/-- Over a faithfully flat commutative `R`-algebra `A`, generalized-eigenspace inclusions across
indices `k, l : ℕ∞` descend from `f.baseChange A` to `f`. -/
theorem genEigenspace_baseChange_le_iff (f : End R M) (μ : R) (k l : ℕ∞) :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k ≤
        genEigenspace (f.baseChange A) (algebraMap R A μ) l ↔
      f.genEigenspace μ k ≤ f.genEigenspace μ l := by
  rw [genEigenspace_baseChange_of_flat, genEigenspace_baseChange_of_flat,
    Submodule.baseChange_le_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, generalized-eigenspace equalities across
indices `k, l : ℕ∞` descend from `f.baseChange A` to `f`. -/
theorem genEigenspace_baseChange_eq_iff (f : End R M) (μ : R) (k l : ℕ∞) :
    genEigenspace (f.baseChange A) (algebraMap R A μ) k =
        genEigenspace (f.baseChange A) (algebraMap R A μ) l ↔
      f.genEigenspace μ k = f.genEigenspace μ l := by
  rw [genEigenspace_baseChange_of_flat, genEigenspace_baseChange_of_flat,
    Submodule.baseChange_inj]

/-- Over a faithfully flat commutative `R`-algebra `A` when `M` is Noetherian over `R` and
`A ⊗[R] M` is Noetherian over `A`, the stabilization index `maxUnifEigenspaceIndex` is preserved by
scalar extension. -/
theorem maxUnifEigenspaceIndex_baseChange
    [IsNoetherian R M] [IsNoetherian A (A ⊗[R] M)] (f : End R M) (μ : R) :
    maxUnifEigenspaceIndex (f.baseChange A) (algebraMap R A μ) =
      f.maxUnifEigenspaceIndex μ := by
  refine le_antisymm ?_ ?_
  · rw [maxUnifEigenspaceIndex_le_iff, genEigenspace_baseChange_eq_iff,
      ← maxUnifEigenspaceIndex_le_iff]
  · rw [maxUnifEigenspaceIndex_le_iff, ← genEigenspace_baseChange_eq_iff (A := A),
      ← maxUnifEigenspaceIndex_le_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, the generalized eigenspaces of
`f.baseChange A` indexed by `s : Set R` span `A ⊗[R] M` if and only if the corresponding
generalized eigenspaces of `f` span `M`. -/
theorem biSup_genEigenspace_baseChange_eq_top_iff (f : End R M) (s : Set R) (k : ℕ∞) :
    (⨆ μ ∈ s, genEigenspace (f.baseChange A) (algebraMap R A μ) k) = ⊤ ↔
      (⨆ μ ∈ s, f.genEigenspace μ k) = ⊤ := by
  rw [baseChange_biSup_genEigenspace_of_flat, Submodule.baseChange_eq_top_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, the generalized eigenspaces of
`f.baseChange A` over all scalars in `R` span `A ⊗[R] M` if and only if the generalized eigenspaces
of `f` over `R` span `M`. -/
theorem iSup_genEigenspace_baseChange_eq_top_iff (f : End R M) (k : ℕ∞) :
    (⨆ μ : R, genEigenspace (f.baseChange A) (algebraMap R A μ) k) = ⊤ ↔
      (⨆ μ : R, f.genEigenspace μ k) = ⊤ := by
  rw [baseChange_iSup_genEigenspace_of_flat, Submodule.baseChange_eq_top_iff]

/-- Over a faithfully flat commutative `R`-algebra `A`, the eigenspaces of `f.baseChange A` at
ground-ring scalars span `A ⊗[R] M` if and only if the eigenspaces of `f` span `M`. -/
theorem iSup_eigenspace_baseChange_eq_top_iff (f : End R M) :
    (⨆ μ : R, eigenspace (f.baseChange A) (algebraMap R A μ)) = ⊤ ↔
      (⨆ μ : R, f.eigenspace μ) = ⊤ :=
  iSup_genEigenspace_baseChange_eq_top_iff f 1

/-- Over a faithfully flat commutative `R`-algebra `A`, the maximal generalized eigenspaces of
`f.baseChange A` at ground-ring scalars span `A ⊗[R] M` if and only if the maximal generalized
eigenspaces of `f` span `M`. -/
theorem iSup_maxGenEigenspace_baseChange_eq_top_iff (f : End R M) :
    (⨆ μ : R, maxGenEigenspace (f.baseChange A) (algebraMap R A μ)) = ⊤ ↔
      (⨆ μ : R, f.maxGenEigenspace μ) = ⊤ :=
  iSup_genEigenspace_baseChange_eq_top_iff f ⊤

end FaithfullyFlat

/-! ### Sharpness counterexamples and concrete nontrivial witnesses -/

section CounterexamplesAndWitnesses

/-- Multiplication by `2` on `ℤ` is injective, so its `0`-eigenspace is trivial. -/
theorem eigenspace_two_smul_one_int_zero :
    eigenspace ((2 : ℤ) • (1 : End ℤ ℤ)) 0 = ⊥ := by
  ext x
  simp

/-- Extending the `0`-eigenspace of `2 • (1 : End ℤ ℤ)` along `ℤ → ZMod 2` gives `⊥`. -/
theorem baseChange_eigenspace_two_smul_one_int_zero :
    (eigenspace ((2 : ℤ) • (1 : End ℤ ℤ)) 0).baseChange (ZMod 2) = ⊥ := by
  rw [eigenspace_two_smul_one_int_zero, Submodule.baseChange_bot]

/-- After base change along `ℤ → ZMod 2`, `2 • (1 : End ℤ ℤ)` becomes `0`, so its `0`-eigenspace is
all of `ZMod 2 ⊗[ℤ] ℤ`. -/
theorem eigenspace_baseChange_zmod_two_smul_one_int_zero :
    eigenspace (((2 : ℤ) • (1 : End ℤ ℤ)).baseChange (ZMod 2)) 0 = ⊤ := by
  have hzero : (((2 : ℤ) • (1 : End ℤ ℤ)).baseChange (ZMod 2)) = 0 := by
    rw [LinearMap.baseChange_smul, ← algebraMap_smul (ZMod 2) (2 : ℤ)]
    have h2 : algebraMap ℤ (ZMod 2) 2 = 0 := by decide
    rw [h2, zero_smul]
  rw [hzero, eigenspace_zero, LinearMap.ker_zero]

/-- The tensor product `ZMod 2 ⊗[ℤ] ℤ` is nontrivial because right tensoring with `ℤ` is an
equivalence with `ZMod 2`. -/
theorem nontrivial_zmod_two_tensor_int : Nontrivial (ZMod 2 ⊗[ℤ] ℤ) :=
  (TensorProduct.rid ℤ (ZMod 2)).toEquiv.nontrivial

/-- In `ZMod 2 ⊗[ℤ] ℤ`, the top submodule is distinct from the bottom submodule. -/
theorem top_ne_bot_zmod_two_tensor_int :
    (⊤ : Submodule (ZMod 2) (ZMod 2 ⊗[ℤ] ℤ)) ≠ ⊥ := by
  have := nontrivial_zmod_two_tensor_int
  exact top_ne_bot

/-- Sharpness of flatness in `eigenspace_baseChange_of_flat`: for `R = ℤ`, `A = ZMod 2`, `M = ℤ`,
and `f = 2 • 1`, `eigenspace (f.baseChange (ZMod 2)) 0` strictly exceeds
`(f.eigenspace 0).baseChange (ZMod 2)`. -/
theorem eigenspace_baseChange_zmod_two_ne_baseChange_eigenspace :
    eigenspace (((2 : ℤ) • (1 : End ℤ ℤ)).baseChange (ZMod 2)) 0 ≠
      (eigenspace ((2 : ℤ) • (1 : End ℤ ℤ)) 0).baseChange (ZMod 2) := by
  rw [eigenspace_baseChange_zmod_two_smul_one_int_zero,
    baseChange_eigenspace_two_smul_one_int_zero]
  exact top_ne_bot_zmod_two_tensor_int

/-- The idempotent first-coordinate projection `(x, y) ↦ (x, 0)` on `ℤ × ℤ`, serving as a
nontrivial split witness for flat-cokernel non-flat-algebra base change and faithfully flat
spectral descent. -/
def fstProjEndo : End ℤ (ℤ × ℤ) :=
  LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ

/-- Definitional unfolding of `fstProjEndo`. -/
theorem fstProjEndo_def :
    fstProjEndo = LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ :=
  rfl

/-- Coordinatewise evaluation of `fstProjEndo` on `ℤ × ℤ`. -/
@[simp, grind =]
theorem fstProjEndo_apply (p : ℤ × ℤ) :
    fstProjEndo p = (p.1, 0) :=
  rfl

/-- The `0`-eigenspace of `fstProjEndo` on `ℤ × ℤ` is `{0} × ℤ`. -/
theorem eigenspace_fstProjEndo_zero :
    fstProjEndo.eigenspace 0 = LinearMap.range (LinearMap.inr ℤ ℤ ℤ) := by
  ext ⟨x, y⟩
  simp [Prod.ext_iff, eq_comm]

/-- The order-`1` generalized `0`-eigenrange of `fstProjEndo` on `ℤ × ℤ` is `ℤ × {0}`. -/
theorem genEigenrange_fstProjEndo_zero_one :
    fstProjEndo.genEigenrange 0 (1 : ℕ) = LinearMap.range (LinearMap.inl ℤ ℤ ℤ) := by
  rw [genEigenrange_nat (k := 1), pow_one, zero_smul, sub_zero]
  ext ⟨x, y⟩
  simp [Prod.ext_iff, eq_comm]

/-- On `ℤ × ℤ`, `fstProjEndo.genEigenspace 0 1` and `fstProjEndo.genEigenrange 0 1` are
complementary direct summands. -/
theorem isCompl_genEigenspace_genEigenrange_fstProjEndo :
    IsCompl (fstProjEndo.genEigenspace 0 (1 : ℕ)) (fstProjEndo.genEigenrange 0 (1 : ℕ)) := by
  change IsCompl (fstProjEndo.eigenspace 0) (fstProjEndo.genEigenrange 0 (1 : ℕ))
  rw [eigenspace_fstProjEndo_zero, genEigenrange_fstProjEndo_zero_one]
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro ⟨x, y⟩ ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    rw [LinearMap.inr_apply] at hb
    rw [LinearMap.inl_apply] at ha
    rw [← hb] at ha
    simp only [Prod.mk.injEq] at ha
    rw [← hb, ← ha.2]
    rfl
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    have hsplit : ((x, y) : ℤ × ℤ) = (0, y) + (x, 0) := by simp
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨x, rfl⟩

/-- The `0`-eigenspace of `fstProjEndo` on `ℤ × ℤ` is isomorphic to `ℤ` and therefore flat over
`ℤ`. -/
theorem flat_genEigenspace_fstProjEndo_zero_one :
    Module.Flat ℤ (fstProjEndo.genEigenspace 0 (1 : ℕ)) := by
  have heq : fstProjEndo.genEigenspace 0 (1 : ℕ) = LinearMap.range (LinearMap.inr ℤ ℤ ℤ) :=
    eigenspace_fstProjEndo_zero
  have hinj : Function.Injective (LinearMap.inr ℤ ℤ ℤ) := fun a b h ↦ by
    simpa [Prod.ext_iff] using h
  have e : ℤ ≃ₗ[ℤ] fstProjEndo.genEigenspace 0 (1 : ℕ) :=
    (LinearEquiv.ofInjective (LinearMap.inr ℤ ℤ ℤ) hinj).trans
      (LinearEquiv.ofEq _ _ heq.symm)
  exact Module.Flat.of_linearEquiv e.symm

/-- Because `fstProjEndo` admits a flat Fitting complement on `ℤ × ℤ`, its `0`-eigenspace commutes
with base change to *every* commutative `ℤ`-algebra `A` (including non-flat algebras such as
`ZMod 2`). -/
theorem eigenspace_fstProjEndo_baseChange_eq (A : Type*) [CommRing A] [Algebra ℤ A] :
    eigenspace (fstProjEndo.baseChange A) 0 = (fstProjEndo.eigenspace 0).baseChange A := by
  have := flat_genEigenspace_fstProjEndo_zero_one
  simpa using genEigenspace_nat_baseChange_of_isCompl_of_flat (A := A) fstProjEndo 0 1
    isCompl_genEigenspace_genEigenrange_fstProjEndo

/-- Active nontriviality witness for `eigenspace_fstProjEndo_baseChange_eq` at the non-flat algebra
`A = ZMod 2`: the base-changed `0`-eigenspace is nonzero (`≠ ⊥`). -/
theorem eigenspace_fstProjEndo_baseChange_zmod_two_ne_bot :
    eigenspace (fstProjEndo.baseChange (ZMod 2)) 0 ≠ ⊥ := by
  intro hbot
  have hmem : (1 : ZMod 2) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ) ∈
      eigenspace (fstProjEndo.baseChange (ZMod 2)) 0 := by
    have h01 : ((0, 1) : ℤ × ℤ) ∈ fstProjEndo.eigenspace 0 := by simp
    simpa using tmul_mem_eigenspace_baseChange (A := ZMod 2) h01 1
  rw [hbot, Submodule.mem_bot] at hmem
  have hπ := congrArg
    (fun z ↦ TensorProduct.rid ℤ (ZMod 2) ((LinearMap.snd ℤ ℤ ℤ).baseChange (ZMod 2) z)) hmem
  simp at hπ

/-- Active properness witness at the non-flat algebra `A = ZMod 2`: the base-changed `0`-eigenspace
of `fstProjEndo` is strictly smaller than `⊤`. -/
theorem eigenspace_fstProjEndo_baseChange_zmod_two_ne_top :
    eigenspace (fstProjEndo.baseChange (ZMod 2)) 0 ≠ ⊤ := by
  intro htop
  have hmem : (1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ) ∈
      eigenspace (fstProjEndo.baseChange (ZMod 2)) 0 := by
    rw [htop]
    trivial
  rw [mem_eigenspace_iff, zero_smul, LinearMap.baseChange_tmul, fstProjEndo_apply] at hmem
  have hπ := congrArg
    (fun z ↦ TensorProduct.rid ℤ (ZMod 2) ((LinearMap.fst ℤ ℤ ℤ).baseChange (ZMod 2) z)) hmem
  simp at hπ

/-- Positive nontrivial witness for faithfully flat eigenvalue preservation along `ℤ → Polynomial ℤ`
on `ℤ × ℤ`: `0` is an eigenvalue of `fstProjEndo.baseChange (Polynomial ℤ)`. -/
theorem hasEigenvalue_fstProjEndo_baseChange_polynomial_zero :
    HasEigenvalue (fstProjEndo.baseChange (Polynomial ℤ)) 0 := by
  simpa using (hasEigenvalue_baseChange_algebraMap_iff (A := Polynomial ℤ) fstProjEndo 0).mpr <|
    hasEigenvalue_of_hasEigenvector (x := (0, 1)) ⟨by simp, by decide⟩

/-- Negative nontrivial witness for faithfully flat eigenvalue reflection along `ℤ → Polynomial ℤ`
on `ℤ × ℤ`: `2` is not an eigenvalue of `fstProjEndo.baseChange (Polynomial ℤ)`. -/
theorem not_hasEigenvalue_fstProjEndo_baseChange_polynomial_two :
    ¬ HasEigenvalue (fstProjEndo.baseChange (Polynomial ℤ)) 2 := by
  have h2 : (2 : Polynomial ℤ) = algebraMap ℤ (Polynomial ℤ) 2 := by simp
  rw [h2, hasEigenvalue_baseChange_algebraMap_iff]
  intro h
  obtain ⟨⟨x, y⟩, hmem, hne⟩ := h.exists_hasEigenvector
  rw [mem_eigenspace_iff, fstProjEndo_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
    Prod.mk.injEq] at hmem
  exact hne (Prod.ext (show x = 0 by omega) (show y = 0 by omega))

/-- Nontrivial faithfully flat spanning witness along `ℤ → Polynomial ℤ`: the `0`- and
`1`-eigenspaces of `fstProjEndo.baseChange (Polynomial ℤ)` span `Polynomial ℤ ⊗[ℤ] (ℤ × ℤ)`. -/
theorem iSup_eigenspace_fstProjEndo_baseChange_polynomial_eq_top :
    (⨆ μ ∈ ({0, 1} : Set ℤ),
      eigenspace (fstProjEndo.baseChange (Polynomial ℤ)) (algebraMap ℤ (Polynomial ℤ) μ)) = ⊤ := by
  rw [biSup_genEigenspace_baseChange_eq_top_iff fstProjEndo ({0, 1} : Set ℤ) 1, eq_top_iff]
  rintro ⟨x, y⟩ -
  have hsplit : ((x, y) : ℤ × ℤ) = (0, y) + (x, 0) := by simp
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  · exact le_biSup (fun μ ↦ fstProjEndo.eigenspace μ)
      (by simp : (0 : ℤ) ∈ ({0, 1} : Set ℤ)) (by simp)
  · exact le_biSup (fun μ ↦ fstProjEndo.eigenspace μ)
      (by simp : (1 : ℤ) ∈ ({0, 1} : Set ℤ)) (by simp)

end CounterexamplesAndWitnesses

end Module.End
