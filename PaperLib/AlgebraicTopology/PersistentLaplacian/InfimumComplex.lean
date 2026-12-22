module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Finsupp.Supported

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.Fin.VecNotation

/-!
# Infimum Chain Complexes of Graded Submodule Families

This module develops the general theory of the infimum chain complex associated to a graded family
of submodules `F n ≤ X n` inside an ambient nonnegatively graded chain complex `(X, d)` over a
ring `R`. The degree-`n` infimum submodule `infSubmodule F d n` is `F 0` in degree `0` and
`F (n + 1) ⊓ (F n).comap (d n)` in degree `n + 1`; it is the largest graded subcomplex of `(X, d)`
contained in `F`. We construct its categorical chain complex in `ChainComplex (ModuleCat R) ℕ`,
its concrete cycle-over-boundary homology quotient together with the canonical `R`-linear
isomorphism to categorical homology, functoriality under graded chain maps preserving `F`,
subset-spanned `Finsupp` and `EuclideanSpace ℝ` specializations, and concrete non-vacuity and
sharpness witnesses on `Fin 3`.

## Main declarations

- `AlgebraicTopology.infSubmodule`, `AlgebraicTopology.infSubmodule_def`,
  `AlgebraicTopology.mem_infSubmodule_zero`, `AlgebraicTopology.mem_infSubmodule_succ`,
  `AlgebraicTopology.infSubmodule_le`, `AlgebraicTopology.d_mem_infSubmodule`,
  `AlgebraicTopology.le_infSubmodule_of_subcomplex`, `AlgebraicTopology.infSubmodule_mono`,
  `AlgebraicTopology.infSubmodule_eq_of_closed`.
- `AlgebraicTopology.infBoundary`, `AlgebraicTopology.infBoundary_def`,
  `AlgebraicTopology.coe_infBoundary`, `AlgebraicTopology.infBoundary_comp_infBoundary`,
  `AlgebraicTopology.infChainComplex`, `AlgebraicTopology.infChainComplex_def`,
  `AlgebraicTopology.infChainComplex_X`, `AlgebraicTopology.infChainComplex_d`.
- `AlgebraicTopology.InfPrevSubmodule`, `AlgebraicTopology.infOutBoundary`,
  `AlgebraicTopology.infOutBoundary_def`, `AlgebraicTopology.infOutBoundary_zero`,
  `AlgebraicTopology.infOutBoundary_succ`, `AlgebraicTopology.infOutBoundary_comp_infBoundary`,
  `AlgebraicTopology.InfHomology`, `AlgebraicTopology.infChainComplexHomologyEquiv`.
- `AlgebraicTopology.infMap`, `AlgebraicTopology.infMap_def`, `AlgebraicTopology.coe_infMap`,
  `AlgebraicTopology.infMap_id`, `AlgebraicTopology.infMap_comp`,
  `AlgebraicTopology.infBoundary_comp_infMap`, `AlgebraicTopology.infChainMap`,
  `AlgebraicTopology.infChainMap_def`, `AlgebraicTopology.infChainMap_f`,
  `AlgebraicTopology.infChainMap_id`, `AlgebraicTopology.infChainMap_comp`,
  `AlgebraicTopology.infCycleMap`, `AlgebraicTopology.infCycleMap_def`,
  `AlgebraicTopology.coe_infCycleMap`, `AlgebraicTopology.infHomologyMap`,
  `AlgebraicTopology.infHomologyMap_def`, `AlgebraicTopology.infHomologyMap_mk`,
  `AlgebraicTopology.infHomologyMap_id`, `AlgebraicTopology.infHomologyMap_comp`.
- `AlgebraicTopology.subsetSpan`, `AlgebraicTopology.subsetSpan_def`,
  `AlgebraicTopology.mem_subsetSpan_iff`, `AlgebraicTopology.subsetSpan_mono`,
  `AlgebraicTopology.finsuppEquivEuclideanSpace`,
  `AlgebraicTopology.finsuppEquivEuclideanSpace_def`,
  `AlgebraicTopology.finsuppEquivEuclideanSpace_apply`,
  `AlgebraicTopology.finsuppEquivEuclideanSpace_symm_apply`,
  `AlgebraicTopology.inner_finsuppEquivEuclideanSpace_single`.
- `AlgebraicTopology.finThreeBoundary`,
  `AlgebraicTopology.finThreeBoundary_comp_finThreeBoundary`,
  `AlgebraicTopology.exists_infSubmodule_lt_finThree`,
  `AlgebraicTopology.exists_infSubmodule_eq_finThree`.

## References

* Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei, *Persistent hyperdigraph homology and persistent
  hyperdigraph Laplacians*, arXiv:2304.00345 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory

open scoped InnerProductSpace

universe u v

namespace AlgebraicTopology

/-! ### 1. Infimum submodules, maximality, and the infimum chain complex -/

section InfSubmodule

variable {R : Type v} [Ring R] {X : ℕ → Type u}
  [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]

/-- Degree-`n` infimum submodule `Inf_n(F, d)` of a graded submodule family `F` inside a graded
ambient complex `(X, d)`: `F 0` in degree `0`, and `F (n + 1) ⊓ (F n).comap (d n)` in degree
`n + 1`. -/
def infSubmodule (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n) :
    ∀ n, Submodule R (X n)
  | 0 => F 0
  | n + 1 => F (n + 1) ⊓ (F n).comap (d n)

/-- Definitional unfolding of `AlgebraicTopology.infSubmodule`. -/
theorem infSubmodule_def (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n) (n : ℕ) :
    infSubmodule F d n =
      match n with
      | 0 => F 0
      | m + 1 => F (m + 1) ⊓ (F m).comap (d m) := by
  cases n <;> rfl

/-- Membership characterization for `infSubmodule F d 0`. -/
@[simp, grind =]
theorem mem_infSubmodule_zero (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    {x : X 0} :
    x ∈ infSubmodule F d 0 ↔ x ∈ F 0 :=
  Iff.rfl

/-- Membership characterization for `infSubmodule F d (n + 1)`. -/
@[simp, grind =]
theorem mem_infSubmodule_succ (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    {n : ℕ} {x : X (n + 1)} :
    x ∈ infSubmodule F d (n + 1) ↔ x ∈ F (n + 1) ∧ d n x ∈ F n :=
  Iff.rfl

/-- Every infimum submodule `infSubmodule F d n` is contained in `F n`. -/
theorem infSubmodule_le (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n) (n : ℕ) :
    infSubmodule F d n ≤ F n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact inf_le_left

/-- When `d n ∘ d (n + 1) = 0` for all `n`, the ambient differential maps `infSubmodule F d (n + 1)`
into `infSubmodule F d n`. -/
theorem d_mem_infSubmodule (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) {n : ℕ} {x : X (n + 1)}
    (hx : x ∈ infSubmodule F d (n + 1)) :
    d n x ∈ infSubmodule F d n := by
  cases n with
  | zero =>
    exact ((mem_infSubmodule_succ F d).mp hx).2
  | succ m =>
    rw [mem_infSubmodule_succ] at hx ⊢
    refine ⟨hx.2, ?_⟩
    have hzero : d m (d (m + 1) x) = 0 := congrArg (fun f ↦ f x) (hd m)
    rw [hzero]
    exact Submodule.zero_mem _

/-- Maximality of the infimum complex: any graded submodule family `S` contained in `F` and closed
under `d` satisfies `S n ≤ infSubmodule F d n` for every `n`. -/
theorem le_infSubmodule_of_subcomplex (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (S : ∀ n, Submodule R (X n))
    (hSF : ∀ n, S n ≤ F n) (hSd : ∀ n {x}, x ∈ S (n + 1) → d n x ∈ S n) (n : ℕ) :
    S n ≤ infSubmodule F d n := by
  cases n with
  | zero => exact hSF 0
  | succ m =>
    intro x hx
    rw [mem_infSubmodule_succ]
    exact ⟨hSF (m + 1) hx, hSF m (hSd m hx)⟩

/-- Monotonicity of `infSubmodule` in the graded submodule family `F`. -/
theorem infSubmodule_mono {F G : ∀ n, Submodule R (X n)} (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hFG : ∀ n, F n ≤ G n) (n : ℕ) :
    infSubmodule F d n ≤ infSubmodule G d n := by
  cases n with
  | zero => exact hFG 0
  | succ m =>
    intro x hx
    rw [mem_infSubmodule_succ] at hx ⊢
    exact ⟨hFG (m + 1) hx.1, hFG m hx.2⟩

/-- If `F` is already closed under `d`, then `infSubmodule F d n = F n` for all `n`. -/
theorem infSubmodule_eq_of_closed (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hclosed : ∀ n {x}, x ∈ F (n + 1) → d n x ∈ F n) (n : ℕ) :
    infSubmodule F d n = F n :=
  le_antisymm (infSubmodule_le F d n)
    (le_infSubmodule_of_subcomplex F d F (fun _ ↦ le_rfl) hclosed n)

/-- Degree-`n` restricted boundary operator on the infimum submodules:
`infSubmodule F d (n + 1) →ₗ[R] infSubmodule F d n`. -/
def infBoundary (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    infSubmodule F d (n + 1) →ₗ[R] infSubmodule F d n :=
  ((d n).domRestrict (infSubmodule F d (n + 1))).codRestrict (infSubmodule F d n) fun x ↦
    d_mem_infSubmodule F d hd x.property

/-- Definitional unfolding of `AlgebraicTopology.infBoundary`. -/
theorem infBoundary_def (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    infBoundary F d hd n =
      ((d n).domRestrict (infSubmodule F d (n + 1))).codRestrict (infSubmodule F d n) fun x ↦
        d_mem_infSubmodule F d hd x.property :=
  rfl

/-- Underlying value of `infBoundary F d hd n x` in `X n`. -/
@[simp, grind =]
theorem coe_infBoundary (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) (x : infSubmodule F d (n + 1)) :
    (infBoundary F d hd n x : X n) = d n x :=
  rfl

/-- Nilpotency of the restricted boundary operators on the infimum complex. -/
@[simp, grind =]
theorem infBoundary_comp_infBoundary (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    (infBoundary F d hd n).comp (infBoundary F d hd (n + 1)) = 0 := by
  ext x
  exact congrArg (fun f ↦ f x.val) (hd n)

end InfSubmodule

/-! ### 2. Categorical infimum chain complex and concrete homology quotient -/

section InfChainComplex

variable {R : Type v} [Ring R] {X : ℕ → Type u}
  [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]

/-- Categorical infimum chain complex associated to `(F, d)` in
`ChainComplex (ModuleCat.{max u v} R) ℕ`, using `ULift.{v}` to place each `infSubmodule F d n`
into universe `max u v`. -/
def infChainComplex (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of
    (fun n ↦ ModuleCat.of R (ULift.{v} (infSubmodule F d n)))
    (fun n ↦ ModuleCat.ofHom
      ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
        ((infBoundary F d hd n).comp (ULift.moduleEquiv (R := R)).toLinearMap)))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      exact congrArg (fun f ↦ f x.down.val) (hd n))

/-- Definitional unfolding of `AlgebraicTopology.infChainComplex`. -/
theorem infChainComplex_def (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    infChainComplex F d hd =
      ChainComplex.of
        (fun n ↦ ModuleCat.of R (ULift.{v} (infSubmodule F d n)))
        (fun n ↦ ModuleCat.ofHom
          ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
            ((infBoundary F d hd n).comp (ULift.moduleEquiv (R := R)).toLinearMap)))
        (fun n ↦ by
          apply ModuleCat.hom_ext
          ext x
          exact congrArg (fun f ↦ f x.down.val) (hd n)) :=
  rfl

/-- Degree-`n` object of `AlgebraicTopology.infChainComplex`. -/
@[simp, grind =]
theorem infChainComplex_X (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    (infChainComplex F d hd).X n = ModuleCat.of R (ULift.{v} (infSubmodule F d n)) :=
  rfl

/-- Differential `(infChainComplex F d hd).d (n + 1) n` expressed via `infBoundary`. -/
@[simp]
theorem infChainComplex_d (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    (infChainComplex F d hd).d (n + 1) n =
      eqToHom (infChainComplex_X F d hd (n + 1)) ≫
        ModuleCat.ofHom
          ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
            ((infBoundary F d hd n).comp (ULift.moduleEquiv (R := R)).toLinearMap)) ≫
          eqToHom (infChainComplex_X F d hd n).symm := by
  simp only [infChainComplex, ChainComplex.of_d]
  rfl

/-- Target module family for the outgoing boundary of the infimum complex in degree `n`:
`PEmpty →₀ R` (zero module) in degree `0` and `ULift.{v} (infSubmodule F d n)` in degree `n + 1`. -/
def InfPrevSubmodule (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n) :
    ℕ → Type (max u v)
  | 0 => PEmpty.{u + 1} →₀ R
  | n + 1 => ULift.{v} (infSubmodule F d n)

/-- `AddCommGroup` instance on `InfPrevSubmodule F d n`. -/
instance instAddCommGroupInfPrevSubmodule (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) : (n : ℕ) → AddCommGroup (InfPrevSubmodule F d n)
  | 0 => inferInstanceAs (AddCommGroup (PEmpty.{u + 1} →₀ R))
  | m + 1 => inferInstanceAs (AddCommGroup (ULift.{v} (infSubmodule F d m)))

/-- `Module R` instance on `InfPrevSubmodule F d n`. -/
instance instModuleInfPrevSubmodule (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) : (n : ℕ) → Module R (InfPrevSubmodule F d n)
  | 0 => inferInstanceAs (Module R (PEmpty.{u + 1} →₀ R))
  | m + 1 => inferInstanceAs (Module R (ULift.{v} (infSubmodule F d m)))

/-- Outgoing boundary map of the infimum complex in degree `n`: `0` in degree `0`, and
`infBoundary F d hd n` (composed with `ULift.up`) in degree `n + 1`. -/
def infOutBoundary (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    (n : ℕ) → infSubmodule F d n →ₗ[R] InfPrevSubmodule F d n
  | 0 => 0
  | n + 1 => (ULift.moduleEquiv (R := R)).symm.toLinearMap.comp (infBoundary F d hd n)

/-- Definitional unfolding of `AlgebraicTopology.infOutBoundary`. -/
theorem infOutBoundary_def (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    infOutBoundary F d hd n =
      match n with
      | 0 => 0
      | m + 1 => (ULift.moduleEquiv (R := R)).symm.toLinearMap.comp (infBoundary F d hd m) := by
  cases n <;> rfl

/-- In degree `0`, `infOutBoundary F d hd 0` is the zero linear map. -/
@[simp, grind =]
theorem infOutBoundary_zero (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    infOutBoundary F d hd 0 = 0 :=
  rfl

/-- In degree `n + 1`, `infOutBoundary F d hd (n + 1)` is `infBoundary F d hd n` composed with
`ULift.up`. -/
@[simp, grind =]
theorem infOutBoundary_succ (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    infOutBoundary F d hd (n + 1) =
      (ULift.moduleEquiv (R := R)).symm.toLinearMap.comp (infBoundary F d hd n) :=
  rfl

/-- Kernel membership characterization for `infOutBoundary F d hd (n + 1)`. -/
theorem mem_ker_infOutBoundary_succ (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) (x : infSubmodule F d (n + 1)) :
    x ∈ LinearMap.ker (infOutBoundary F d hd (n + 1)) ↔ infBoundary F d hd n x = 0 := by
  rw [LinearMap.mem_ker]
  change ULift.up (infBoundary F d hd n x) = ULift.up 0 ↔ infBoundary F d hd n x = 0
  exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ congrArg ULift.up h⟩

/-- The outgoing infimum boundary composed with the incoming infimum boundary vanishes in every
degree `n`. -/
@[simp, grind =]
theorem infOutBoundary_comp_infBoundary (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    (n : ℕ) → (infOutBoundary F d hd n).comp (infBoundary F d hd n) = 0
  | 0 => LinearMap.zero_comp _
  | n + 1 => by
    ext x
    change ULift.up (infBoundary F d hd n (infBoundary F d hd (n + 1) x)) = ULift.up 0
    refine congrArg ULift.up (Subtype.ext ?_)
    exact congrArg (fun f ↦ f x.val) (hd n)

/-- Concrete degree-`n` homology module `ker ∂_n^out / im ∂_n` of the infimum chain complex
associated to `(F, d)`. -/
abbrev InfHomology (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) : Type u :=
  LinearMap.ker (infOutBoundary F d hd n) ⧸
    (LinearMap.range (infBoundary F d hd n)).comap
      (LinearMap.ker (infOutBoundary F d hd n)).subtype

private theorem d_apply_eq_infBoundary (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    (n : ℕ) (w : (infChainComplex F d hd).X (n + 1)) :
    ((eqToIso (infChainComplex_X F d hd n)).toLinearEquiv.trans (ULift.moduleEquiv (R := R)))
      (((infChainComplex F d hd).d (n + 1) n).hom w) =
    infBoundary F d hd n
      (((eqToIso (infChainComplex_X F d hd (n + 1))).toLinearEquiv.trans
        (ULift.moduleEquiv (R := R))) w) := by
  have hd_eq :
      (infChainComplex F d hd).d (n + 1) n ≫ eqToHom (infChainComplex_X F d hd n) =
        eqToHom (infChainComplex_X F d hd (n + 1)) ≫
          ModuleCat.ofHom
            ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
              ((infBoundary F d hd n).comp (ULift.moduleEquiv (R := R)).toLinearMap)) := by
    rw [infChainComplex_d, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  exact congrArg (ULift.moduleEquiv (R := R)) (congr(($hd_eq).hom w))

/-- Canonical `R`-linear isomorphism between the `n`-th categorical homology of
`infChainComplex F d hd` and the concrete quotient `InfHomology F d hd n`. -/
def infChainComplexHomologyEquiv (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    (n : ℕ) → ((infChainComplex F d hd).homology n : Type (max u v)) ≃ₗ[R]
      InfHomology F d hd n
  | 0 =>
    let C := infChainComplex F d hd
    let S' := C.sc' 1 0 0
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 : (C.X 0 : Type (max u v)) ≃ₗ[R] infSubmodule F d 0 :=
      (eqToIso (infChainComplex_X F d hd 0)).toLinearEquiv.trans (ULift.moduleEquiv (R := R))
    let eX1 : (C.X 1 : Type (max u v)) ≃ₗ[R] infSubmodule F d 1 :=
      (eqToIso (infChainComplex_X F d hd 1)).toLinearEquiv.trans (ULift.moduleEquiv (R := R))
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R] LinearMap.ker (infOutBoundary F d hd 0) :=
      { toFun := fun x ↦ ⟨eX0 x.val, LinearMap.mem_ker.mpr rfl⟩
        invFun := fun y ↦ ⟨eX0.symm y.val, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y.val) = 0
          rw [hd0]
          rfl)⟩
        left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX1 w, ?_⟩
        have hw' : (C.d 1 0).hom w = x := congrArg Subtype.val hw
        have hy' : eX0 x = y := congrArg Subtype.val hxy
        have hstep : eX0 ((C.d 1 0).hom w) = infBoundary F d hd 0 (eX1 w) :=
          d_apply_eq_infBoundary F d hd 0 w
        rw [← hstep, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX0.symm y, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y) = 0
          rw [hd0]
          rfl)⟩, ⟨eX1.symm u, Subtype.ext ?_⟩, Subtype.ext (eX0.apply_symm_apply y)⟩
        apply eX0.injective
        change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
        have hstep : eX0 ((C.d 1 0).hom (eX1.symm u)) = infBoundary F d hd 0 (eX1 (eX1.symm u)) :=
          d_apply_eq_infBoundary F d hd 0 (eX1.symm u)
        rw [hstep, eX1.apply_symm_apply, eX0.apply_symm_apply, hu]))
  | n + 1 =>
    let C := infChainComplex F d hd
    let S' := C.sc' (n + 2) (n + 1) n
    let e0 : C.homology (n + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 : (C.X n : Type (max u v)) ≃ₗ[R] infSubmodule F d n :=
      (eqToIso (infChainComplex_X F d hd n)).toLinearEquiv.trans (ULift.moduleEquiv (R := R))
    let eX1 : (C.X (n + 1) : Type (max u v)) ≃ₗ[R] infSubmodule F d (n + 1) :=
      (eqToIso (infChainComplex_X F d hd (n + 1))).toLinearEquiv.trans (ULift.moduleEquiv (R := R))
    let eX2 : (C.X (n + 2) : Type (max u v)) ≃ₗ[R] infSubmodule F d (n + 2) :=
      (eqToIso (infChainComplex_X F d hd (n + 2))).toLinearEquiv.trans (ULift.moduleEquiv (R := R))
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
        LinearMap.ker (infOutBoundary F d hd (n + 1)) :=
      { toFun := fun x ↦ ⟨eX1 x.val, (mem_ker_infOutBoundary_succ F d hd n _).mpr (by
          have hstep : eX0 ((C.d (n + 1) n).hom x.val) = infBoundary F d hd n (eX1 x.val) :=
            d_apply_eq_infBoundary F d hd n x.val
          rw [← hstep]
          have hx : (C.d (n + 1) n).hom x.val = 0 := LinearMap.mem_ker.mp x.property
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.val, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y.val)) = eX0 0
          have hstep : eX0 ((C.d (n + 1) n).hom (eX1.symm y.val)) =
              infBoundary F d hd n (eX1 (eX1.symm y.val)) :=
            d_apply_eq_infBoundary F d hd n (eX1.symm y.val)
          rw [hstep, eX1.apply_symm_apply, map_zero]
          exact (mem_ker_infOutBoundary_succ F d hd n y.val).mp y.property)⟩
        left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX2 w, ?_⟩
        have hw' : (C.d (n + 2) (n + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : eX1 x = y := congrArg Subtype.val hxy
        have hstep : eX1 ((C.d (n + 2) (n + 1)).hom w) = infBoundary F d hd (n + 1) (eX2 w) :=
          d_apply_eq_infBoundary F d hd (n + 1) w
        rw [← hstep, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y)) = eX0 0
          have hstep : eX0 ((C.d (n + 1) n).hom (eX1.symm y)) =
              infBoundary F d hd n (eX1 (eX1.symm y)) :=
            d_apply_eq_infBoundary F d hd n (eX1.symm y)
          rw [hstep, eX1.apply_symm_apply, map_zero]
          exact (mem_ker_infOutBoundary_succ F d hd n y).mp hy)⟩,
          ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
        have hstep : eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) =
            infBoundary F d hd (n + 1) (eX2 (eX2.symm u)) :=
          d_apply_eq_infBoundary F d hd (n + 1) (eX2.symm u)
        rw [hstep, eX2.apply_symm_apply, eX1.apply_symm_apply, hu]))

end InfChainComplex

/-! ### 3. Functoriality on infimum complexes and infimum homology -/

section Functoriality

variable {R : Type v} [Ring R]
  {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
  {X' : ℕ → Type u} [∀ n, AddCommGroup (X' n)] [∀ n, Module R (X' n)]
  {X'' : ℕ → Type u} [∀ n, AddCommGroup (X'' n)] [∀ n, Module R (X'' n)]

/-- Degree-`n` linear map `infSubmodule F d n →ₗ[R] infSubmodule F' d' n` induced by a graded
chain map `f` mapping `F` into `F'`. -/
def infMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) :
    infSubmodule F d n →ₗ[R] infSubmodule F' d' n :=
  ((f n).domRestrict (infSubmodule F d n)).codRestrict (infSubmodule F' d' n) fun x ↦ by
    cases n with
    | zero =>
      exact hmap 0 ⟨x.val, (mem_infSubmodule_zero F d).mp x.property, rfl⟩
    | succ m =>
      have hx := (mem_infSubmodule_succ F d).mp x.property
      rw [mem_infSubmodule_succ]
      refine ⟨hmap (m + 1) ⟨x.val, hx.1, rfl⟩, ?_⟩
      change d' m (f (m + 1) x.val) ∈ F' m
      have hc : d' m (f (m + 1) x.val) = f m (d m x.val) := congrArg (fun g ↦ g x.val) (hcomm m)
      rw [hc]
      exact hmap m ⟨d m x.val, hx.2, rfl⟩

/-- Definitional unfolding of `AlgebraicTopology.infMap`. -/
theorem infMap_def {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) (x : infSubmodule F d n) :
    infMap f hcomm hmap n x =
      ⟨f n x.val, (infMap f hcomm hmap n x).property⟩ :=
  rfl

/-- Underlying value of `infMap f hcomm hmap n x` in `X' n`. -/
@[simp, grind =]
theorem coe_infMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) (x : infSubmodule F d n) :
    (infMap f hcomm hmap n x : X' n) = f n x :=
  rfl

/-- `infMap` on the identity chain map is the identity linear map. -/
@[simp, grind =]
theorem infMap_id (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n) (n : ℕ) :
    infMap (F := F) (d := d) (F' := F) (d' := d) (fun _ ↦ LinearMap.id)
      (fun _ ↦ by ext; rfl) (fun _ ↦ by simp) n = LinearMap.id := by
  ext x
  rfl

/-- `infMap` preserves composition of graded chain maps. -/
@[simp, grind =]
theorem infMap_comp {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    {F'' : ∀ n, Submodule R (X'' n)} {d'' : ∀ n, X'' (n + 1) →ₗ[R] X'' n}
    (f : ∀ n, X n →ₗ[R] X' n) (g : ∀ n, X' n →ₗ[R] X'' n)
    (hcomm_f : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap_f : ∀ n, (F n).map (f n) ≤ F' n)
    (hcomm_g : ∀ n, (d'' n).comp (g (n + 1)) = (g n).comp (d' n))
    (hmap_g : ∀ n, (F' n).map (g n) ≤ F'' n) (n : ℕ) :
    (infMap g hcomm_g hmap_g n).comp (infMap f hcomm_f hmap_f n) =
      infMap (fun k ↦ (g k).comp (f k))
        (fun k ↦ by
          rw [← LinearMap.comp_assoc, hcomm_g k, LinearMap.comp_assoc, hcomm_f k,
            ← LinearMap.comp_assoc])
        (fun k ↦ by
          rw [Submodule.map_comp]
          exact (Submodule.map_mono (hmap_f k)).trans (hmap_g k)) n := by
  ext x
  rfl

/-- `infMap` commutes with `infBoundary`. -/
theorem infBoundary_comp_infMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) :
    (infBoundary F' d' hd' n).comp (infMap f hcomm hmap (n + 1)) =
      (infMap f hcomm hmap n).comp (infBoundary F d hd n) := by
  ext x
  exact congrArg (fun g ↦ g x.val) (hcomm n)

/-- Categorical chain map `infChainComplex F d hd ⟶ infChainComplex F' d' hd'` induced by `f`. -/
def infChainMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) :
    infChainComplex F d hd ⟶ infChainComplex F' d' hd' :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
        ((infMap f hcomm hmap n).comp (ULift.moduleEquiv (R := R)).toLinearMap)))
    (fun n ↦ by
      simp only [infChainComplex, ChainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x
      exact congrArg (fun g ↦ g x.down.val) (hcomm n))

/-- Definitional unfolding of `AlgebraicTopology.infChainMap`. -/
theorem infChainMap_def {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) :
    infChainMap hd hd' f hcomm hmap =
      ChainComplex.ofHom
        (fun n ↦ ModuleCat.ofHom
          ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
            ((infMap f hcomm hmap n).comp (ULift.moduleEquiv (R := R)).toLinearMap)))
        (fun n ↦ by
          simp only [infChainComplex, ChainComplex.of_d]
          apply ModuleCat.hom_ext
          ext x
          exact congrArg (fun g ↦ g x.down.val) (hcomm n)) :=
  rfl

/-- Degree-`n` component of `AlgebraicTopology.infChainMap`. -/
@[simp, grind =]
theorem infChainMap_f {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) :
    (infChainMap hd hd' f hcomm hmap).f n =
      ModuleCat.ofHom
        ((ULift.moduleEquiv (R := R)).symm.toLinearMap.comp
          ((infMap f hcomm hmap n).comp (ULift.moduleEquiv (R := R)).toLinearMap)) :=
  rfl

/-- `infChainMap` on the identity chain map is the identity morphism on `infChainComplex`. -/
@[simp]
theorem infChainMap_id (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) :
    infChainMap (F := F) (d := d) hd (F' := F) (d' := d) hd (fun _ ↦ LinearMap.id)
      (fun _ ↦ by ext; rfl) (fun _ ↦ by simp) = 𝟙 (infChainComplex F d hd) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- `infChainMap` preserves composition of graded chain maps. -/
@[simp]
theorem infChainMap_comp {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    {F'' : ∀ n, Submodule R (X'' n)} {d'' : ∀ n, X'' (n + 1) →ₗ[R] X'' n}
    (hd'' : ∀ n, (d'' n).comp (d'' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n) (g : ∀ n, X' n →ₗ[R] X'' n)
    (hcomm_f : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap_f : ∀ n, (F n).map (f n) ≤ F' n)
    (hcomm_g : ∀ n, (d'' n).comp (g (n + 1)) = (g n).comp (d' n))
    (hmap_g : ∀ n, (F' n).map (g n) ≤ F'' n) :
    infChainMap hd hd' f hcomm_f hmap_f ≫ infChainMap hd' hd'' g hcomm_g hmap_g =
      infChainMap hd hd'' (fun k ↦ (g k).comp (f k))
        (fun k ↦ by
          rw [← LinearMap.comp_assoc, hcomm_g k, LinearMap.comp_assoc, hcomm_f k,
            ← LinearMap.comp_assoc])
        (fun k ↦ by
          rw [Submodule.map_comp]
          exact (Submodule.map_mono (hmap_f k)).trans (hmap_g k)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Induced `R`-linear map on infimum cycle submodules
`ker (infOutBoundary F d hd n) →ₗ[R] ker (infOutBoundary F' d' hd' n)`. -/
def infCycleMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) :
    LinearMap.ker (infOutBoundary F d hd n) →ₗ[R] LinearMap.ker (infOutBoundary F' d' hd' n) :=
  ((infMap f hcomm hmap n).domRestrict (LinearMap.ker (infOutBoundary F d hd n))).codRestrict
    (LinearMap.ker (infOutBoundary F' d' hd' n)) fun x ↦ by
      cases n with
      | zero => exact LinearMap.mem_ker.mpr rfl
      | succ m =>
        rw [mem_ker_infOutBoundary_succ]
        change infBoundary F' d' hd' m (infMap f hcomm hmap (m + 1) x.val) = 0
        have hx : infBoundary F d hd m x.val = 0 :=
          (mem_ker_infOutBoundary_succ F d hd m x.val).mp x.property
        have hstep := congrArg (fun g ↦ g x.val) (infBoundary_comp_infMap hd hd' f hcomm hmap m)
        simpa [hx] using hstep

/-- Definitional unfolding of `AlgebraicTopology.infCycleMap`. -/
theorem infCycleMap_def {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ)
    (x : LinearMap.ker (infOutBoundary F d hd n)) :
    infCycleMap hd hd' f hcomm hmap n x =
      ⟨infMap f hcomm hmap n x.val, (infCycleMap hd hd' f hcomm hmap n x).property⟩ :=
  rfl

/-- Underlying value of `infCycleMap hd hd' f hcomm hmap n x` in `infSubmodule F' d' n`. -/
@[simp, grind =]
theorem coe_infCycleMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ)
    (x : LinearMap.ker (infOutBoundary F d hd n)) :
    (infCycleMap hd hd' f hcomm hmap n x : infSubmodule F' d' n) = infMap f hcomm hmap n x.val :=
  rfl

/-- Induced `R`-linear map `InfHomology F d hd n →ₗ[R] InfHomology F' d' hd' n` on concrete
infimum homology quotients. -/
def infHomologyMap {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) :
    InfHomology F d hd n →ₗ[R] InfHomology F' d' hd' n :=
  Submodule.mapQ _ _ (infCycleMap hd hd' f hcomm hmap n) fun x hx ↦ by
    rcases hx with ⟨w, hw⟩
    refine ⟨infMap f hcomm hmap (n + 1) w, ?_⟩
    have hstep := congrArg (fun g ↦ g w) (infBoundary_comp_infMap hd hd' f hcomm hmap n)
    exact hstep.trans (congrArg (infMap f hcomm hmap n) hw)

/-- Definitional unfolding of `AlgebraicTopology.infHomologyMap`. -/
theorem infHomologyMap_def {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ) :
    infHomologyMap hd hd' f hcomm hmap n =
      Submodule.mapQ _ _ (infCycleMap hd hd' f hcomm hmap n) (fun x hx ↦ by
        rcases hx with ⟨w, hw⟩
        refine ⟨infMap f hcomm hmap (n + 1) w, ?_⟩
        have hstep := congrArg (fun g ↦ g w) (infBoundary_comp_infMap hd hd' f hcomm hmap n)
        exact hstep.trans (congrArg (infMap f hcomm hmap n) hw)) :=
  rfl

/-- Action of `AlgebraicTopology.infHomologyMap` on a homology class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem infHomologyMap_mk {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n)
    (hcomm : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap : ∀ n, (F n).map (f n) ≤ F' n) (n : ℕ)
    (x : LinearMap.ker (infOutBoundary F d hd n)) :
    infHomologyMap hd hd' f hcomm hmap n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (infCycleMap hd hd' f hcomm hmap n x) :=
  rfl

/-- `infHomologyMap` on the identity chain map is the identity linear map on `InfHomology`. -/
@[simp, grind =]
theorem infHomologyMap_id (F : ∀ n, Submodule R (X n)) (d : ∀ n, X (n + 1) →ₗ[R] X n)
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (n : ℕ) :
    infHomologyMap (F := F) (d := d) hd (F' := F) (d' := d) hd (fun _ ↦ LinearMap.id)
      (fun _ ↦ by ext; rfl) (fun _ ↦ by simp) n = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext x
  rfl

/-- `infHomologyMap` preserves composition of graded chain maps. -/
@[simp, grind =]
theorem infHomologyMap_comp {F : ∀ n, Submodule R (X n)} {d : ∀ n, X (n + 1) →ₗ[R] X n}
    (hd : ∀ n, (d n).comp (d (n + 1)) = 0)
    {F' : ∀ n, Submodule R (X' n)} {d' : ∀ n, X' (n + 1) →ₗ[R] X' n}
    (hd' : ∀ n, (d' n).comp (d' (n + 1)) = 0)
    {F'' : ∀ n, Submodule R (X'' n)} {d'' : ∀ n, X'' (n + 1) →ₗ[R] X'' n}
    (hd'' : ∀ n, (d'' n).comp (d'' (n + 1)) = 0)
    (f : ∀ n, X n →ₗ[R] X' n) (g : ∀ n, X' n →ₗ[R] X'' n)
    (hcomm_f : ∀ n, (d' n).comp (f (n + 1)) = (f n).comp (d n))
    (hmap_f : ∀ n, (F n).map (f n) ≤ F' n)
    (hcomm_g : ∀ n, (d'' n).comp (g (n + 1)) = (g n).comp (d' n))
    (hmap_g : ∀ n, (F' n).map (g n) ≤ F'' n) (n : ℕ) :
    (infHomologyMap hd' hd'' g hcomm_g hmap_g n).comp
        (infHomologyMap hd hd' f hcomm_f hmap_f n) =
      infHomologyMap hd hd'' (fun k ↦ (g k).comp (f k))
        (fun k ↦ by
          rw [← LinearMap.comp_assoc, hcomm_g k, LinearMap.comp_assoc, hcomm_f k,
            ← LinearMap.comp_assoc])
        (fun k ↦ by
          rw [Submodule.map_comp]
          exact (Submodule.map_mono (hmap_f k)).trans (hmap_g k)) n := by
  apply Submodule.linearMap_qext
  ext x
  rfl

end Functoriality

/-! ### 4. Subset-spanned `Finsupp` submodules and Euclidean specialization -/

section SubsetSpanAndEuclidean

/-- Submodule of `α n →₀ R` spanned by the basis vectors `Finsupp.single a 1` for `a ∈ E n`. -/
def subsetSpan (R : Type v) [Semiring R] {α : ℕ → Type u} (E : ∀ n, Set (α n)) (n : ℕ) :
    Submodule R (α n →₀ R) :=
  Submodule.span R ((fun a ↦ Finsupp.single a (1 : R)) '' E n)

/-- Definitional unfolding of `AlgebraicTopology.subsetSpan`. -/
theorem subsetSpan_def (R : Type v) [Semiring R] {α : ℕ → Type u} (E : ∀ n, Set (α n)) (n : ℕ) :
    subsetSpan R E n = Submodule.span R ((fun a ↦ Finsupp.single a (1 : R)) '' E n) :=
  rfl

/-- An element `x : α n →₀ R` lies in `subsetSpan R E n` if and only if its support is contained
in `E n`. -/
@[simp, grind =]
theorem mem_subsetSpan_iff (R : Type v) [Semiring R] {α : ℕ → Type u} (E : ∀ n, Set (α n))
    (n : ℕ) {x : α n →₀ R} :
    x ∈ subsetSpan R E n ↔ ∀ a ∈ x.support, a ∈ E n := by
  rw [subsetSpan_def, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported, Set.subset_def]
  simp only [Finset.mem_coe]

/-- Monotonicity of `subsetSpan R` in the subset `E n ⊆ E' n`. -/
theorem subsetSpan_mono (R : Type v) [Semiring R] {α : ℕ → Type u} {E E' : ∀ n, Set (α n)}
    {n : ℕ} (h : E n ⊆ E' n) :
    subsetSpan R E n ≤ subsetSpan R E' n :=
  Submodule.span_mono (Set.image_mono h)

/-- Canonical `ℝ`-linear equivalence between finitely supported real functions `β →₀ ℝ` on a
`Fintype β` and `EuclideanSpace ℝ β`. -/
def finsuppEquivEuclideanSpace (β : Type u) [Fintype β] :
    (β →₀ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ β :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ β).trans (WithLp.linearEquiv 2 ℝ (β → ℝ)).symm

/-- Definitional unfolding of `AlgebraicTopology.finsuppEquivEuclideanSpace`. -/
theorem finsuppEquivEuclideanSpace_def (β : Type u) [Fintype β] :
    finsuppEquivEuclideanSpace β =
      (Finsupp.linearEquivFunOnFinite ℝ ℝ β).trans (WithLp.linearEquiv 2 ℝ (β → ℝ)).symm :=
  rfl

/-- Coordinate evaluation of `finsuppEquivEuclideanSpace β x` at `a : β`. -/
@[simp, grind =]
theorem finsuppEquivEuclideanSpace_apply (β : Type u) [Fintype β] (x : β →₀ ℝ) (a : β) :
    finsuppEquivEuclideanSpace β x a = x a :=
  rfl

/-- Coordinate evaluation of `(finsuppEquivEuclideanSpace β).symm v` at `a : β`. -/
@[simp, grind =]
theorem finsuppEquivEuclideanSpace_symm_apply (β : Type u) [Fintype β]
    (v : EuclideanSpace ℝ β) (a : β) :
    (finsuppEquivEuclideanSpace β).symm v a = v a :=
  rfl

/-- Under `finsuppEquivEuclideanSpace β`, the basis vectors `Finsupp.single a 1` form an
orthonormal family in `EuclideanSpace ℝ β`. -/
@[simp, grind =]
theorem inner_finsuppEquivEuclideanSpace_single (β : Type u) [Fintype β] [DecidableEq β]
    (a b : β) :
    ⟪finsuppEquivEuclideanSpace β (Finsupp.single a 1),
      finsuppEquivEuclideanSpace β (Finsupp.single b 1)⟫_ℝ =
      if a = b then (1 : ℝ) else 0 := by
  have hsingle : ∀ c : β,
      finsuppEquivEuclideanSpace β (Finsupp.single c 1) = EuclideanSpace.single c (1 : ℝ) := by
    intro c
    ext i
    rw [finsuppEquivEuclideanSpace_apply, PiLp.single_apply, Finsupp.single_apply]
  rw [hsingle a, hsingle b, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
    one_mul, PiLp.single_apply, eq_comm]

end SubsetSpanAndEuclidean

/-! ### 5. Concrete non-vacuity and sharpness witnesses on `Fin 3` -/

section FinThreeWitnesses

/-- Oriented triangle boundary operator on the graded free module `n ↦ (Fin 3 →₀ ℝ)`: degree `0`
maps the three basis edges `0, 1, 2` to `e₁ - e₀`, `e₂ - e₁`, `e₂ - e₀`, and higher degrees
vanish. -/
def finThreeBoundary : ℕ → (Fin 3 →₀ ℝ) →ₗ[ℝ] (Fin 3 →₀ ℝ)
  | 0 =>
    Finsupp.linearCombination ℝ ![
      Finsupp.single (1 : Fin 3) 1 - Finsupp.single (0 : Fin 3) 1,
      Finsupp.single (2 : Fin 3) 1 - Finsupp.single (1 : Fin 3) 1,
      Finsupp.single (2 : Fin 3) 1 - Finsupp.single (0 : Fin 3) 1
    ]
  | _ + 1 => 0

/-- Chain-complex condition `finThreeBoundary n ∘ finThreeBoundary (n + 1) = 0`. -/
theorem finThreeBoundary_comp_finThreeBoundary :
    ∀ n, (finThreeBoundary n).comp (finThreeBoundary (n + 1)) = 0
  | 0 => LinearMap.comp_zero _
  | _ + 1 => LinearMap.comp_zero _

private def finThreeNonClosedFamily : ℕ → Set (Fin 3)
  | 0 => {(0 : Fin 3)}
  | 1 => {(0 : Fin 3)}
  | _ + 2 => ∅

private def finThreeClosedFamily : ℕ → Set (Fin 3)
  | 0 => {(0 : Fin 3), (1 : Fin 3)}
  | 1 => {(0 : Fin 3)}
  | _ + 2 => ∅

/-- Sharpness witness on `Fin 3`: for the oriented edge boundary `finThreeBoundary`, there exists
a subset-spanned submodule family `F = subsetSpan ℝ E` such that `infSubmodule F finThreeBoundary 1`
is strictly smaller than `F 1` (because edge `0 ↦ e₁ - e₀` is included without vertex `1`). -/
theorem exists_infSubmodule_lt_finThree :
    ∃ E : ℕ → Set (Fin 3),
      infSubmodule (subsetSpan ℝ E) finThreeBoundary 1 < subsetSpan ℝ E 1 := by
  refine ⟨finThreeNonClosedFamily, ?_⟩
  refine lt_of_le_of_ne (infSubmodule_le _ _ 1) fun heq ↦ ?_
  have hmemF : Finsupp.single (0 : Fin 3) (1 : ℝ) ∈ subsetSpan ℝ finThreeNonClosedFamily 1 := by
    rw [mem_subsetSpan_iff]
    intro a ha
    have ha0 : a = 0 := by simpa using Finsupp.support_single_subset ha
    simp [ha0, finThreeNonClosedFamily]
  have hmemInf :
      Finsupp.single (0 : Fin 3) (1 : ℝ) ∈
        infSubmodule (subsetSpan ℝ finThreeNonClosedFamily) finThreeBoundary 1 :=
    heq.symm ▸ hmemF
  have hdmem :
      finThreeBoundary 0 (Finsupp.single (0 : Fin 3) (1 : ℝ)) ∈
        subsetSpan ℝ finThreeNonClosedFamily 0 :=
    ((mem_infSubmodule_succ _ _).mp hmemInf).2
  rw [mem_subsetSpan_iff] at hdmem
  have hval : finThreeBoundary 0 (Finsupp.single (0 : Fin 3) (1 : ℝ)) (1 : Fin 3) = 1 := by
    simp [finThreeBoundary]
  have hsupp : (1 : Fin 3) ∈ (finThreeBoundary 0 (Finsupp.single (0 : Fin 3) (1 : ℝ))).support := by
    rw [Finsupp.mem_support_iff, hval]
    exact one_ne_zero
  have h10 : (1 : Fin 3) ∈ finThreeNonClosedFamily 0 := hdmem 1 hsupp
  simp [finThreeNonClosedFamily] at h10

/-- Non-vacuity witness on `Fin 3`: for the oriented edge boundary `finThreeBoundary`, there exists
a subset-spanned submodule family `F = subsetSpan ℝ E` with `F 1 ≠ ⊥` such that
`infSubmodule F finThreeBoundary n = F n` for every `n : ℕ`. -/
theorem exists_infSubmodule_eq_finThree :
    ∃ E : ℕ → Set (Fin 3), subsetSpan ℝ E 1 ≠ ⊥ ∧
      ∀ n, infSubmodule (subsetSpan ℝ E) finThreeBoundary n = subsetSpan ℝ E n := by
  refine ⟨finThreeClosedFamily, ?_, ?_⟩
  · intro hbot
    have hmem : Finsupp.single (0 : Fin 3) (1 : ℝ) ∈ subsetSpan ℝ finThreeClosedFamily 1 := by
      rw [mem_subsetSpan_iff]
      intro a ha
      have ha0 : a = 0 := by simpa using Finsupp.support_single_subset ha
      simp [ha0, finThreeClosedFamily]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun f : Fin 3 →₀ ℝ ↦ f 0) hmem
    simp at h0
  · intro n
    refine infSubmodule_eq_of_closed _ _ (fun m x hx ↦ ?_) n
    cases m with
    | zero =>
      rw [mem_subsetSpan_iff] at hx ⊢
      intro a ha
      rw [Finsupp.mem_support_iff] at ha
      have hx_eq : x = Finsupp.single (0 : Fin 3) (x 0) := by
        ext i
        by_cases hi : i = 0
        · simp [hi]
        · rw [Finsupp.single_apply, ite_eq_right hi]
          by_contra hxi
          have hmem : i ∈ finThreeClosedFamily 1 := hx i (Finsupp.mem_support_iff.mpr hxi)
          exact hi (by simpa [finThreeClosedFamily] using hmem)
      rw [hx_eq] at ha
      have hdx : finThreeBoundary 0 (Finsupp.single (0 : Fin 3) (x 0)) =
          x 0 • (Finsupp.single (1 : Fin 3) (1 : ℝ) - Finsupp.single (0 : Fin 3) 1) := by
        simp [finThreeBoundary]
      rw [hdx] at ha
      fin_cases a
      · simp [finThreeClosedFamily]
      · simp [finThreeClosedFamily]
      · exfalso
        apply ha
        simp
    | succ k =>
      change (0 : Fin 3 →₀ ℝ) ∈ subsetSpan ℝ finThreeClosedFamily (k + 1)
      exact Submodule.zero_mem _

end FinThreeWitnesses

end AlgebraicTopology
