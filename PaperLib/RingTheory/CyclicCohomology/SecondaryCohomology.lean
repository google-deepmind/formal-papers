module

public import PaperLib.RingTheory.CyclicCohomology.SecondaryCochains
public import PaperLib.Algebra.Homology.CocyclicExactSequence
public import TauCeti.RingTheory.CyclicCohomology.Hochschild
public import TauCeti.RingTheory.CyclicCohomology.Cohomology
public import TauCeti.RingTheory.HochschildCohomology.Complex
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Secondary Hochschild and Cyclic Cohomology

This file develops the theory of secondary Hochschild and cyclic cohomology of an algebra triple
`ε : AlgebraTriple R A B` with coefficients in an `R`-module `M`: cocycle and coboundary
submodules, categorical complexes and cohomology (`secondaryHochschildCohomology`,
`secondaryCyclicCohomology`), degree-`0` and degree-`1` characterizations (including commutative
triples), Connes' secondary SBI long exact sequence (`secondaryToHochschild`, `secondaryConnesB`,
`secondaryPeriodicity`, `secondaryPeriodicityRat`), and the base-ring (`B = R`) reduction to
ordinary Hochschild and cyclic cohomology.

## References

* Kylie Bennett, Elizabeth Heil, Jacob Laubacher, *Secondary Hochschild cohomology and
  derivations*, arXiv:2302.11620 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open TensorProduct CategoryTheory
open Homology (CocyclicCochainComplex)

namespace RingTheory

private def subtypeLinearEquiv {R E₁ E₂ : Type*} [Semiring R] [AddCommMonoid E₁] [Module R E₁]
    [AddCommMonoid E₂] [Module R E₂] (e : E₁ ≃ₗ[R] E₂) (p : Submodule R E₁)
    (q : Submodule R E₂) (h : ∀ x, x ∈ p ↔ e x ∈ q) : p ≃ₗ[R] q where
  toFun x := ⟨e x.val, (h x.val).1 x.property⟩
  invFun y := ⟨e.symm y.val, (h _).2 (by rw [LinearEquiv.apply_symm_apply]; exact y.property)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-! ### 1. Secondary Cohomology Definitions and Basic API -/

section Submodules

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : AlgebraTriple R A B) (M : Type*) [AddCommGroup M]
  [Module R M]

/-- The submodule of secondary Hochschild `n`-cocycles for an algebra triple `ε`. -/
abbrev secondaryHochschildCocycles (n : ℕ) : Submodule R (SecondaryCochain R A B M n) :=
  (secondaryCocyclicComplex ε M).hochschildCocycles n

/-- The submodule of secondary Hochschild `n`-coboundaries for an algebra triple `ε`. -/
abbrev secondaryHochschildCoboundaries (n : ℕ) : Submodule R (SecondaryCochain R A B M n) :=
  (secondaryCocyclicComplex ε M).hochschildCoboundaries n

/-- The submodule of secondary cyclic `n`-cochains for an algebra triple `ε`. -/
abbrev secondaryCyclicCochains (n : ℕ) : Submodule R (SecondaryCochain R A B M n) :=
  (secondaryCocyclicComplex ε M).cyclicCochains n

/-- The submodule of secondary cyclic `n`-cocycles for an algebra triple `ε`. -/
abbrev secondaryCyclicCocycles (n : ℕ) : Submodule R (secondaryCyclicCochains ε M n) :=
  (secondaryCocyclicComplex ε M).cyclicCocycles n

/-- The submodule of secondary cyclic `n`-coboundaries for an algebra triple `ε`. -/
abbrev secondaryCyclicCoboundaries (n : ℕ) : Submodule R (secondaryCyclicCochains ε M n) :=
  (secondaryCocyclicComplex ε M).cyclicCoboundaries n

end Submodules

section CohomologyDefs

variable {R A B : Type*} [CommRing R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : AlgebraTriple R A B) (M : Type*) [AddCommGroup M]
  [Module R M]

/-- The secondary Hochschild cochain complex of an algebra triple `ε` in `ModuleCat R`. -/
abbrev secondaryHochschildComplex : CochainComplex (ModuleCat R) ℕ :=
  (secondaryCocyclicComplex ε M).hochschildComplex

/-- The degree-`n` secondary Hochschild cohomology module `HHⁿ(A, B, ε; M)`. -/
abbrev secondaryHochschildCohomology (n : ℕ) : ModuleCat R :=
  (secondaryCocyclicComplex ε M).hochschildCohomology n

/-- The secondary cyclic cochain complex of an algebra triple `ε` in `ModuleCat R`. -/
abbrev secondaryCyclicComplex : CochainComplex (ModuleCat R) ℕ :=
  (secondaryCocyclicComplex ε M).cyclicComplex

/-- The degree-`n` secondary cyclic cohomology module `HCⁿ(A, B, ε; M)`. -/
abbrev secondaryCyclicCohomology (n : ℕ) : ModuleCat R :=
  (secondaryCocyclicComplex ε M).cyclicCohomology n

namespace secondaryHochschildCohomology

/-- The secondary Hochschild cohomology class of a secondary Hochschild `n`-cocycle. -/
abbrev mk (n : ℕ) : secondaryHochschildCocycles ε M n →ₗ[R] secondaryHochschildCohomology ε M n :=
  CocyclicCochainComplex.hochschildCohomology.mk (secondaryCocyclicComplex ε M) n

/-- Every secondary Hochschild cohomology class is represented by a cocycle. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk ε M n) :=
  CocyclicCochainComplex.hochschildCohomology.mk_surjective _ n

/-- A secondary Hochschild cocycle represents zero iff it is a coboundary. -/
theorem mk_eq_zero_iff (n : ℕ) (f : secondaryHochschildCocycles ε M n) : mk ε M n f = 0 ↔
    (f : SecondaryCochain R A B M n) ∈ secondaryHochschildCoboundaries ε M n :=
  CocyclicCochainComplex.hochschildCohomology.mk_eq_zero_iff (C := secondaryCocyclicComplex ε M) n f

/-- Two secondary Hochschild cocycles have the same class iff their difference is a coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (f g : secondaryHochschildCocycles ε M n) : mk ε M n f = mk ε M n g ↔
    (f : SecondaryCochain R A B M n) - g ∈ secondaryHochschildCoboundaries ε M n :=
  CocyclicCochainComplex.hochschildCohomology.mk_eq_mk_iff (C := secondaryCocyclicComplex ε M) n f g

/-- Identification of degree-zero secondary Hochschild cohomology with `0`-cocycles. -/
abbrev zeroEquiv : secondaryHochschildCocycles ε M 0 ≃ₗ[R] secondaryHochschildCohomology ε M 0 :=
  CocyclicCochainComplex.hochschildCohomology.zeroEquiv (secondaryCocyclicComplex ε M)

/-- The equivalence `zeroEquiv` sends a `0`-cocycle to its cohomology class. -/
theorem zeroEquiv_apply (f : secondaryHochschildCocycles ε M 0) : zeroEquiv ε M f = mk ε M 0 f :=
  CocyclicCochainComplex.hochschildCohomology.zeroEquiv_apply
    (C := secondaryCocyclicComplex ε M) f

variable {ε M} {N : Type*} [AddCommGroup N] [Module R N]

/-- Two linear maps out of secondary Hochschild cohomology agree iff they agree on classes. -/
theorem linearMap_ext {n : ℕ} {f g : secondaryHochschildCohomology ε M n →ₗ[R] N}
    (h : f ∘ₗ mk ε M n = g ∘ₗ mk ε M n) : f = g :=
  CocyclicCochainComplex.hochschildCohomology.linearMap_ext (C := secondaryCocyclicComplex ε M) h

/-- A linear map on secondary Hochschild cocycles vanishing on coboundaries descends. -/
abbrev desc (n : ℕ) (f : secondaryHochschildCocycles ε M n →ₗ[R] N)
    (hf : ∀ x : secondaryHochschildCocycles ε M n,
      (x : SecondaryCochain R A B M n) ∈ secondaryHochschildCoboundaries ε M n → f x = 0) :
    secondaryHochschildCohomology ε M n →ₗ[R] N :=
  CocyclicCochainComplex.hochschildCohomology.desc (C := secondaryCocyclicComplex ε M) n f hf

/-- Evaluating `desc` on the class of a secondary Hochschild cocycle recovers `f`. -/
theorem desc_mk (n : ℕ) (f : secondaryHochschildCocycles ε M n →ₗ[R] N)
    (hf : ∀ x : secondaryHochschildCocycles ε M n,
      (x : SecondaryCochain R A B M n) ∈ secondaryHochschildCoboundaries ε M n → f x = 0)
    (x : secondaryHochschildCocycles ε M n) : desc n f hf (mk ε M n x) = f x :=
  CocyclicCochainComplex.hochschildCohomology.desc_mk (C := secondaryCocyclicComplex ε M) n f hf x

/-- Composing `desc` with `mk` recovers the original map on secondary Hochschild cocycles. -/
theorem desc_comp_mk (n : ℕ) (f : secondaryHochschildCocycles ε M n →ₗ[R] N)
    (hf : ∀ x : secondaryHochschildCocycles ε M n,
      (x : SecondaryCochain R A B M n) ∈ secondaryHochschildCoboundaries ε M n → f x = 0) :
    desc n f hf ∘ₗ mk ε M n = f :=
  CocyclicCochainComplex.hochschildCohomology.desc_comp_mk
    (C := secondaryCocyclicComplex ε M) n f hf

end secondaryHochschildCohomology

namespace secondaryCyclicCohomology

/-- The secondary cyclic cohomology class of a secondary cyclic `n`-cocycle. -/
abbrev mk (n : ℕ) : secondaryCyclicCocycles ε M n →ₗ[R] secondaryCyclicCohomology ε M n :=
  CocyclicCochainComplex.cyclicCohomology.mk (secondaryCocyclicComplex ε M) n

/-- Every secondary cyclic cohomology class is represented by a secondary cyclic cocycle. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk ε M n) :=
  CocyclicCochainComplex.cyclicCohomology.mk_surjective _ n

/-- A secondary cyclic cocycle represents zero iff it is a secondary cyclic coboundary. -/
theorem mk_eq_zero_iff (n : ℕ) (f : secondaryCyclicCocycles ε M n) : mk ε M n f = 0 ↔
    (f : secondaryCyclicCochains ε M n) ∈ secondaryCyclicCoboundaries ε M n :=
  CocyclicCochainComplex.cyclicCohomology.mk_eq_zero_iff (C := secondaryCocyclicComplex ε M) n f

/-- Two secondary cyclic cocycles have the same class iff their difference is a coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (f g : secondaryCyclicCocycles ε M n) : mk ε M n f = mk ε M n g ↔
    (f : secondaryCyclicCochains ε M n) - g ∈ secondaryCyclicCoboundaries ε M n :=
  CocyclicCochainComplex.cyclicCohomology.mk_eq_mk_iff (C := secondaryCocyclicComplex ε M) n f g

/-- Identification of degree-zero secondary cyclic cohomology with cyclic `0`-cocycles. -/
abbrev zeroEquiv : secondaryCyclicCocycles ε M 0 ≃ₗ[R] secondaryCyclicCohomology ε M 0 :=
  CocyclicCochainComplex.cyclicCohomology.zeroEquiv (secondaryCocyclicComplex ε M)

/-- The equivalence `zeroEquiv` sends a cyclic `0`-cocycle to its cohomology class. -/
theorem zeroEquiv_apply (f : secondaryCyclicCocycles ε M 0) : zeroEquiv ε M f = mk ε M 0 f :=
  CocyclicCochainComplex.cyclicCohomology.zeroEquiv_apply
    (C := secondaryCocyclicComplex ε M) f

variable {ε M} {N : Type*} [AddCommGroup N] [Module R N]

/-- Two linear maps out of secondary cyclic cohomology agree iff they agree on classes. -/
theorem linearMap_ext {n : ℕ} {f g : secondaryCyclicCohomology ε M n →ₗ[R] N}
    (h : f ∘ₗ mk ε M n = g ∘ₗ mk ε M n) : f = g :=
  CocyclicCochainComplex.cyclicCohomology.linearMap_ext (C := secondaryCocyclicComplex ε M) h

/-- A linear map on secondary cyclic cocycles vanishing on cyclic coboundaries descends. -/
abbrev desc (n : ℕ) (f : secondaryCyclicCocycles ε M n →ₗ[R] N)
    (hf : ∀ x : secondaryCyclicCocycles ε M n,
      (x : secondaryCyclicCochains ε M n) ∈ secondaryCyclicCoboundaries ε M n → f x = 0) :
    secondaryCyclicCohomology ε M n →ₗ[R] N :=
  CocyclicCochainComplex.cyclicCohomology.desc (C := secondaryCocyclicComplex ε M) n f hf

/-- Evaluating `desc` on the class of a secondary cyclic cocycle recovers `f`. -/
theorem desc_mk (n : ℕ) (f : secondaryCyclicCocycles ε M n →ₗ[R] N)
    (hf : ∀ x : secondaryCyclicCocycles ε M n,
      (x : secondaryCyclicCochains ε M n) ∈ secondaryCyclicCoboundaries ε M n → f x = 0)
    (x : secondaryCyclicCocycles ε M n) : desc n f hf (mk ε M n x) = f x :=
  CocyclicCochainComplex.cyclicCohomology.desc_mk (C := secondaryCocyclicComplex ε M) n f hf x

/-- Composing `desc` with `mk` recovers the original map on secondary cyclic cocycles. -/
theorem desc_comp_mk (n : ℕ) (f : secondaryCyclicCocycles ε M n →ₗ[R] N)
    (hf : ∀ x : secondaryCyclicCocycles ε M n,
      (x : secondaryCyclicCochains ε M n) ∈ secondaryCyclicCoboundaries ε M n → f x = 0) :
    desc n f hf ∘ₗ mk ε M n = f :=
  CocyclicCochainComplex.cyclicCohomology.desc_comp_mk (C := secondaryCocyclicComplex ε M) n f hf

end secondaryCyclicCohomology

end CohomologyDefs

/-! ### 2. Low-Degree Characterizations and Commutative Triples -/

/-- The `R`-submodule of `M`-valued `R`-linear trace maps `g : A →ₗ[R] M`. -/
def secondaryTraceSubmodule (R A M : Type*) [CommSemiring R] [AddCommMonoid A] [Mul A]
    [Module R A] [AddCommMonoid M] [Module R M] : Submodule R (A →ₗ[R] M) where
  carrier := { g : A →ₗ[R] M | ∀ x y : A, g (x * y) = g (y * x) }
  zero_mem' _ _ := rfl
  add_mem' {g₁ g₂} h₁ h₂ x y := by simp [h₁ x y, h₂ x y]
  smul_mem' r {g} hg x y := by simp [hg x y]

/-- Membership in `secondaryTraceSubmodule R A M` characterizes `R`-linear traces on `A`. -/
theorem mem_secondaryTraceSubmodule_iff {R A M : Type*} [CommSemiring R] [AddCommMonoid A]
    [Mul A] [Module R A] [AddCommMonoid M] [Module R M] {g : A →ₗ[R] M} :
    g ∈ secondaryTraceSubmodule R A M ↔ ∀ x y : A, g (x * y) = g (y * x) := Iff.rfl

section LowDegree

variable {R A B M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] {ε : AlgebraTriple R A B} [AddCommGroup M] [Module R M]

private lemma finTwo_eq_vec {α : Type*} (a : Fin 2 → α) : a = ![a 0, a 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma finThree_eq_vec {α : Type*} (a : Fin 3 → α) : a = ![a 0, a 1, a 2] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma upperTriOne_eq_const {α : Type*} (b : UpperTriIdx 1 → α) : b = fun _ ↦ b default :=
  funext fun p ↦ congrArg b (Subsingleton.elim p default)

/-- A degree-`0` secondary cochain is a cocycle iff it satisfies the `ε`-twisted trace law. -/
theorem mem_secondaryHochschildCocycles_zero_iff {f : SecondaryCochain R A B M 0} :
    f ∈ secondaryHochschildCocycles ε M 0 ↔ ∀ (a b : A) (α : B),
      f ((⨂ₜ[R] _, a * ε α * b) ⊗ₜ[R] (⨂ₜ[R] _, (1 : B))) =
        f ((⨂ₜ[R] _, b * ε α * a) ⊗ₜ[R] (⨂ₜ[R] _, (1 : B))) := by
  rw [CocyclicCochainComplex.mem_hochschildCocycles_iff]
  refine ⟨fun h a b α ↦ ?_, fun h ↦ secondaryTensor_ext fun a b ↦ ?_⟩
  · have := LinearMap.congr_fun h ((⨂ₜ[R] i, ![a, b] i) ⊗ₜ[R] (⨂ₜ[R] _, α))
    rwa [secondaryCoboundary_zero_apply, LinearMap.zero_apply, sub_eq_zero] at this
  · rw [finTwo_eq_vec a, upperTriOne_eq_const b, secondaryCoboundary_zero_apply,
      LinearMap.zero_apply, sub_eq_zero]; exact h (a 0) (a 1) (b default)

/-- For any triple `ε`, a degree-`0` cochain is a cocycle iff it is an ordinary trace on `A`. -/
theorem mem_secondaryHochschildCocycles_zero_iff_comm {f : SecondaryCochain R A B M 0} :
    f ∈ secondaryHochschildCocycles ε M 0 ↔ ∀ a b : A,
      f ((⨂ₜ[R] _, a * b) ⊗ₜ[R] (⨂ₜ[R] _, (1 : B))) =
        f ((⨂ₜ[R] _, b * a) ⊗ₜ[R] (⨂ₜ[R] _, (1 : B))) := by
  rw [mem_secondaryHochschildCocycles_zero_iff]
  refine ⟨fun h a b ↦ by simpa [ε.coe_one, mul_one] using h a b 1, fun h a b α ↦ ?_⟩
  rw [h (a * ε α) b, ε.comm_mul a α, ← mul_assoc]

private lemma isEmpty_upperTriZero_eq_const (b : UpperTriIdx 0 → B) :
    (⨂ₜ[R] p, isEmptyElim p) = (⨂ₜ[R] p, b p) := congrArg _ (funext isEmptyElim)

/-- Under `secondaryCochainZeroEquiv`, a `0`-cochain maps to a trace iff it is a cocycle. -/
theorem secondaryCochainZeroEquiv_mem_trace_iff (f : SecondaryCochain R A B M 0) :
    secondaryCochainZeroEquiv R A B M f ∈ secondaryTraceSubmodule R A M ↔
      f ∈ secondaryHochschildCocycles ε M 0 := by
  rw [mem_secondaryTraceSubmodule_iff, mem_secondaryHochschildCocycles_zero_iff_comm]
  exact forall₂_congr fun x y ↦ by
    simp [secondaryCochainZeroEquiv_apply, isEmpty_upperTriZero_eq_const (fun _ ↦ (1 : B))]

/-- A degree-`1` secondary cochain is a cocycle iff it satisfies the `3`-term cocycle identity. -/
theorem mem_secondaryHochschildCocycles_one_iff {f : SecondaryCochain R A B M 1} :
    f ∈ secondaryHochschildCocycles ε M 1 ↔ ∀ (a b c : A) (b₃ : UpperTriIdx 2 → B),
      f ((⨂ₜ[R] i, ![a * ε (b₃ ⟨(0, 1), by decide⟩) * b, c] i) ⊗ₜ[R]
          (⨂ₜ[R] _, b₃ ⟨(0, 2), by decide⟩ * b₃ ⟨(1, 2), by decide⟩)) -
        f ((⨂ₜ[R] i, ![a, b * ε (b₃ ⟨(1, 2), by decide⟩) * c] i) ⊗ₜ[R]
            (⨂ₜ[R] _, b₃ ⟨(0, 1), by decide⟩ * b₃ ⟨(0, 2), by decide⟩)) +
        f ((⨂ₜ[R] i, ![c * ε (b₃ ⟨(0, 2), by decide⟩) * a, b] i) ⊗ₜ[R]
            (⨂ₜ[R] _, b₃ ⟨(0, 1), by decide⟩ * b₃ ⟨(1, 2), by decide⟩)) = 0 := by
  rw [CocyclicCochainComplex.mem_hochschildCocycles_iff]
  refine ⟨fun h a b c b₃ ↦ ?_, fun h ↦ secondaryTensor_ext fun a b₃ ↦ ?_⟩
  · have := LinearMap.congr_fun h ((⨂ₜ[R] i, ![a, b, c] i) ⊗ₜ[R] (⨂ₜ[R] q, b₃ q))
    rwa [secondaryCoboundary_one_apply, LinearMap.zero_apply] at this
  · rw [finThree_eq_vec a, secondaryCoboundary_one_apply, LinearMap.zero_apply]
    exact h (a 0) (a 1) (a 2) b₃

/-- A degree-`1` secondary cochain is cyclic iff it is antisymmetric in its two `A`-arguments. -/
theorem mem_secondaryCyclicCochains_one_iff {f : SecondaryCochain R A B M 1} :
    f ∈ secondaryCyclicCochains ε M 1 ↔ ∀ (a b : A) (α : B),
      f ((⨂ₜ[R] i, ![a, b] i) ⊗ₜ[R] (⨂ₜ[R] _, α)) =
        -f ((⨂ₜ[R] i, ![b, a] i) ⊗ₜ[R] (⨂ₜ[R] _, α)) := by
  rw [CocyclicCochainComplex.mem_cyclicCochains_iff]
  refine ⟨fun h a b α ↦ ?_, fun h ↦ secondaryTensor_ext fun a p ↦ ?_⟩
  · have := LinearMap.congr_fun h ((⨂ₜ[R] i, ![b, a] i) ⊗ₜ[R] (⨂ₜ[R] _, α))
    rw [secondaryCyclicOp_one_apply] at this; exact neg_eq_iff_eq_neg.1 this
  · rw [finTwo_eq_vec a, upperTriOne_eq_const p, secondaryCyclicOp_one_apply]
    exact (h (a 0) (a 1) (p default)).symm

end LowDegree

section ZeroEquiv

variable {R A B : Type*} [CommRing R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : AlgebraTriple R A B) (M : Type*) [AddCommGroup M]
  [Module R M]

/-- Degree-`0` secondary Hochschild cohomology `HH⁰(A, B, ε; M)` is isomorphic to traces on `A`. -/
def secondaryHochschildCohomologyZeroEquiv :
    secondaryHochschildCohomology ε M 0 ≃ₗ[R] secondaryTraceSubmodule R A M :=
  (secondaryHochschildCohomology.zeroEquiv ε M).symm.trans
    (subtypeLinearEquiv (secondaryCochainZeroEquiv R A B M) _ _
      fun f ↦ (secondaryCochainZeroEquiv_mem_trace_iff f).symm)

/-- Under `secondaryHochschildCohomologyZeroEquiv`, a `0`-cocycle maps to its trace value. -/
@[simp] theorem secondaryHochschildCohomologyZeroEquiv_apply
    (f : secondaryHochschildCocycles ε M 0) :
    (secondaryHochschildCohomologyZeroEquiv ε M
      (secondaryHochschildCohomology.mk ε M 0 f) : A →ₗ[R] M) =
      secondaryCochainZeroEquiv R A B M f.val := by
  have h := (secondaryHochschildCohomology.zeroEquiv ε M).symm_apply_apply f
  rw [secondaryHochschildCohomology.zeroEquiv_apply] at h
  simp [secondaryHochschildCohomologyZeroEquiv, subtypeLinearEquiv, h]

/-- Inverse of `secondaryHochschildCohomologyZeroEquiv` on an `M`-valued trace `g`. -/
@[simp] theorem secondaryHochschildCohomologyZeroEquiv_symm_apply
    (g : secondaryTraceSubmodule R A M) :
    (secondaryHochschildCohomologyZeroEquiv ε M).symm g = secondaryHochschildCohomology.mk ε M 0
      ⟨(secondaryCochainZeroEquiv R A B M).symm g.val,
        (secondaryCochainZeroEquiv_mem_trace_iff _).1
          (by rw [LinearEquiv.apply_symm_apply]; exact g.property)⟩ := by
  apply (secondaryHochschildCohomologyZeroEquiv ε M).injective; rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext; simp [secondaryHochschildCohomologyZeroEquiv_apply]

end ZeroEquiv

section CommutativeTriple

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : B →ₐ[R] A) (M : Type*) [AddCommGroup M] [Module R M]

/-- For a commutative algebra `A`, the degree-`0` secondary coboundary vanishes identically. -/
theorem secondaryCoboundary_zero_eq_zero_of_comm :
    (secondaryCocyclicComplex (AlgebraTriple.ofComm ε) M).coboundary 0 = 0 := by
  refine LinearMap.ext fun f ↦ secondaryTensor_ext fun a b ↦ ?_
  rw [finTwo_eq_vec a, upperTriOne_eq_const b, secondaryCoboundary_zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, show a 0 * (AlgebraTriple.ofComm ε) (b default) * a 1 =
      a 1 * (AlgebraTriple.ofComm ε) (b default) * a 0 by ac_rfl, sub_self]

/-- For a commutative algebra `A`, there are no nonzero secondary Hochschild `1`-coboundaries. -/
@[simp] theorem secondaryHochschildCoboundaries_one_of_comm :
    secondaryHochschildCoboundaries (AlgebraTriple.ofComm ε) M 1 = ⊥ := by
  dsimp only [secondaryHochschildCoboundaries]
  rw [CocyclicCochainComplex.hochschildCoboundaries_succ,
    secondaryCoboundary_zero_eq_zero_of_comm ε M, LinearMap.range_zero]

/-- For a commutative algebra `A`, there are no nonzero secondary cyclic `1`-coboundaries. -/
@[simp] theorem secondaryCyclicCoboundaries_one_of_comm :
    secondaryCyclicCoboundaries (AlgebraTriple.ofComm ε) M 1 = ⊥ := by
  dsimp only [secondaryCyclicCoboundaries]; rw [CocyclicCochainComplex.cyclicCoboundaries_succ]
  suffices (secondaryCocyclicComplex (AlgebraTriple.ofComm ε) M).cyclicCoboundary 0 = 0 by
    rw [this, LinearMap.range_zero]
  exact LinearMap.ext fun f ↦ Subtype.ext <| by
    rw [CocyclicCochainComplex.coe_cyclicCoboundary_apply,
      secondaryCoboundary_zero_eq_zero_of_comm ε M, LinearMap.zero_apply, LinearMap.zero_apply,
      ZeroMemClass.coe_zero]

end CommutativeTriple

section CommutativeRingTriple

variable {R A B : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : B →ₐ[R] A) (M : Type*) [AddCommGroup M] [Module R M]

/-- For commutative `A`, degree-`1` secondary Hochschild cohomology equals `1`-cocycles. -/
def secondaryHochschildCohomologyOneEquivCocycles :
    secondaryHochschildCohomology (AlgebraTriple.ofComm ε) M 1 ≃ₗ[R]
      secondaryHochschildCocycles (AlgebraTriple.ofComm ε) M 1 :=
  (LinearEquiv.ofBijective (secondaryHochschildCohomology.mk (AlgebraTriple.ofComm ε) M 1)
    ⟨(injective_iff_map_eq_zero _).2 fun _ hf ↦ Subtype.ext <| by
        simpa [secondaryHochschildCohomology.mk_eq_zero_iff] using hf,
      secondaryHochschildCohomology.mk_surjective (AlgebraTriple.ofComm ε) M 1⟩).symm

/-- `secondaryHochschildCohomologyOneEquivCocycles` maps a `1`-cocycle class to its cocycle. -/
@[simp] theorem secondaryHochschildCohomologyOneEquivCocycles_apply_mk
    (f : secondaryHochschildCocycles (AlgebraTriple.ofComm ε) M 1) :
    secondaryHochschildCohomologyOneEquivCocycles ε M
      (secondaryHochschildCohomology.mk (AlgebraTriple.ofComm ε) M 1 f) = f :=
  LinearEquiv.symm_apply_apply _ f

/-- Inverse of `secondaryHochschildCohomologyOneEquivCocycles` sends a `1`-cocycle to its class. -/
@[simp] theorem secondaryHochschildCohomologyOneEquivCocycles_symm_apply
    (f : secondaryHochschildCocycles (AlgebraTriple.ofComm ε) M 1) :
    (secondaryHochschildCohomologyOneEquivCocycles ε M).symm f =
      secondaryHochschildCohomology.mk (AlgebraTriple.ofComm ε) M 1 f := by rfl

/-- For commutative `A`, degree-`1` secondary cyclic cohomology equals cyclic `1`-cocycles. -/
def secondaryCyclicCohomologyOneEquivCocycles :
    secondaryCyclicCohomology (AlgebraTriple.ofComm ε) M 1 ≃ₗ[R]
      secondaryCyclicCocycles (AlgebraTriple.ofComm ε) M 1 :=
  (LinearEquiv.ofBijective (secondaryCyclicCohomology.mk (AlgebraTriple.ofComm ε) M 1)
    ⟨(injective_iff_map_eq_zero _).2 fun _ hf ↦ Subtype.ext <| by
        simpa [secondaryCyclicCohomology.mk_eq_zero_iff] using hf,
      secondaryCyclicCohomology.mk_surjective (AlgebraTriple.ofComm ε) M 1⟩).symm

/-- `secondaryCyclicCohomologyOneEquivCocycles` maps a cyclic `1`-cocycle class to its cocycle. -/
@[simp] theorem secondaryCyclicCohomologyOneEquivCocycles_apply_mk
    (f : secondaryCyclicCocycles (AlgebraTriple.ofComm ε) M 1) :
    secondaryCyclicCohomologyOneEquivCocycles ε M
      (secondaryCyclicCohomology.mk (AlgebraTriple.ofComm ε) M 1 f) = f :=
  LinearEquiv.symm_apply_apply _ f

/-- Inverse of `secondaryCyclicCohomologyOneEquivCocycles` sends a `1`-cocycle to its class. -/
@[simp] theorem secondaryCyclicCohomologyOneEquivCocycles_symm_apply
    (f : secondaryCyclicCocycles (AlgebraTriple.ofComm ε) M 1) :
    (secondaryCyclicCohomologyOneEquivCocycles ε M).symm f =
      secondaryCyclicCohomology.mk (AlgebraTriple.ofComm ε) M 1 f := by rfl

end CommutativeRingTriple

/-! ### 3. Secondary Connes SBI Long Exact Sequence -/

section SBISequence

variable {R A B : Type*} [CommRing R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : AlgebraTriple R A B) (M : Type*) [AddCommGroup M]
  [Module R M]

/-- The comparison map `I^* : HCⁿ(A, B, ε; M) ⟶ HHⁿ(A, B, ε; M)` in Connes' SBI sequence. -/
def secondaryToHochschild (n : ℕ) :
    secondaryCyclicCohomology ε M n ⟶ secondaryHochschildCohomology ε M n :=
  (secondaryCocyclicComplex ε M).toHochschild n

/-- Unfolding lemma for `secondaryToHochschild`. -/
theorem secondaryToHochschild_def (n : ℕ) : secondaryToHochschild ε M n =
    (secondaryCocyclicComplex ε M).toHochschild n := by rfl

/-- `secondaryToHochschild` sends the cyclic class of a cyclic cocycle to its Hochschild class. -/
@[simp] theorem secondaryToHochschild_mk {n : ℕ} (f : secondaryCyclicCocycles ε M n) :
    secondaryToHochschild ε M n (secondaryCyclicCohomology.mk ε M n f) =
      secondaryHochschildCohomology.mk ε M n
        ⟨f, CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles f.property⟩ :=
  (secondaryCocyclicComplex ε M).toHochschild_mk f

/-- Connes' boundary map `B^* : HHⁿ⁺¹(A, B, ε; M) ⟶ HCⁿ(A, B, ε; M)`. -/
def secondaryConnesB (n : ℕ) :
    secondaryHochschildCohomology ε M (n + 1) ⟶ secondaryCyclicCohomology ε M n :=
  (secondaryExtraDegeneracy ε M).connesBMap n

/-- Unfolding lemma for `secondaryConnesB`. -/
theorem secondaryConnesB_def (n : ℕ) : secondaryConnesB ε M n =
    (secondaryExtraDegeneracy ε M).connesBMap n := by rfl

/-- `secondaryConnesB` sends a Hochschild cocycle class to the cyclic class of `B f`. -/
@[simp] theorem secondaryConnesB_mk {n : ℕ} (f : secondaryHochschildCocycles ε M (n + 1)) :
    secondaryConnesB ε M n (secondaryHochschildCohomology.mk ε M (n + 1) f) =
      secondaryCyclicCohomology.mk ε M n
        ⟨⟨(secondaryExtraDegeneracy ε M).connesB n f,
          (secondaryExtraDegeneracy ε M).connesB_mem_cyclicCochains _⟩,
          (secondaryExtraDegeneracy ε M).connesB_mem_cyclicCocycles f.property⟩ :=
  (secondaryExtraDegeneracy ε M).connesBMap_mk f

/-- Connes' periodicity operator `S^* : HC^m(A, B, ε; M) ⟶ HC^(m+2)(A, B, ε; M)` when
`1, 2, …, m + 2` are invertible in `R`. -/
def secondaryPeriodicity (m : ℕ) (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    secondaryCyclicCohomology ε M m ⟶ secondaryCyclicCohomology ε M (m + 2) :=
  (secondaryCocyclicComplex ε M).periodicity m hR

/-- Unfolding lemma for `secondaryPeriodicity`. -/
theorem secondaryPeriodicity_def (m : ℕ) (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    secondaryPeriodicity ε M m hR = (secondaryCocyclicComplex ε M).periodicity m hR := by rfl

/-- Connes' periodicity operator `S^* : HC^m(A, B, ε; M) ⟶ HC^(m+2)(A, B, ε; M)` over `ℚ`. -/
def secondaryPeriodicityRat (m : ℕ) [Algebra ℚ R] :
    secondaryCyclicCohomology ε M m ⟶ secondaryCyclicCohomology ε M (m + 2) :=
  (secondaryCocyclicComplex ε M).periodicityRat m

/-- Unfolding lemma for `secondaryPeriodicityRat`. -/
theorem secondaryPeriodicityRat_def (m : ℕ) [Algebra ℚ R] : secondaryPeriodicityRat ε M m =
    (secondaryCocyclicComplex ε M).periodicityRat m := by rfl

/-- Over a `ℚ`-algebra, `secondaryPeriodicityRat` coincides with `secondaryPeriodicity`. -/
theorem secondaryPeriodicityRat_eq_secondaryPeriodicity (m : ℕ) [Algebra ℚ R]
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    secondaryPeriodicityRat ε M m = secondaryPeriodicity ε M m hR :=
  (secondaryCocyclicComplex ε M).periodicityRat_eq_periodicity m hR

/-- In degree zero, `I^* : HC⁰(A, B, ε; M) ⟶ HH⁰(A, B, ε; M)` is an isomorphism. -/
instance isIso_secondaryToHochschild_zero : IsIso (secondaryToHochschild ε M 0) :=
  (secondaryCocyclicComplex ε M).isIso_toHochschild_zero

/-- In degree one, `I^* : HC¹(A, B, ε; M) ⟶ HH¹(A, B, ε; M)` is injective. -/
theorem injective_secondaryToHochschild_one : Function.Injective (secondaryToHochschild ε M 1) :=
  (secondaryCocyclicComplex ε M).injective_toHochschild_one

/-- The composite `B^* ∘ I^* : HCⁿ⁺¹ → HHⁿ⁺¹ → HCⁿ` vanishes. -/
@[reassoc (attr := simp)] theorem secondaryToHochschild_comp_secondaryConnesB (n : ℕ) :
    secondaryToHochschild ε M (n + 1) ≫ secondaryConnesB ε M n = 0 :=
  (secondaryExtraDegeneracy ε M).toHochschild_comp_connesBMap n

/-- The composite `S^* ∘ B^* : HH^(m+1) → HC^m → HC^(m+2)` vanishes. -/
@[reassoc (attr := simp)] theorem secondaryConnesB_comp_secondaryPeriodicity (m : ℕ)
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    secondaryConnesB ε M m ≫ secondaryPeriodicity ε M m hR = 0 :=
  (secondaryExtraDegeneracy ε M).connesBMap_comp_periodicity m hR

/-- The composite `I^* ∘ S^* : HC^m → HC^(m+2) → HH^(m+2)` vanishes. -/
@[reassoc (attr := simp)] theorem secondaryPeriodicity_comp_secondaryToHochschild (m : ℕ)
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    secondaryPeriodicity ε M m hR ≫ secondaryToHochschild ε M (m + 2) = 0 :=
  (secondaryCocyclicComplex ε M).periodicity_comp_toHochschild m hR

/-- Over a `ℚ`-algebra, the composite `S^* ∘ B^* : HH^(m+1) → HC^m → HC^(m+2)` vanishes. -/
@[reassoc (attr := simp)] theorem secondaryConnesB_comp_secondaryPeriodicityRat (m : ℕ)
    [Algebra ℚ R] : secondaryConnesB ε M m ≫ secondaryPeriodicityRat ε M m = 0 :=
  (secondaryExtraDegeneracy ε M).connesBMap_comp_periodicityRat m

/-- Over a `ℚ`-algebra, the composite `I^* ∘ S^* : HC^m → HC^(m+2) → HH^(m+2)` vanishes. -/
@[reassoc (attr := simp)] theorem secondaryPeriodicityRat_comp_secondaryToHochschild (m : ℕ)
    [Algebra ℚ R] : secondaryPeriodicityRat ε M m ≫ secondaryToHochschild ε M (m + 2) = 0 :=
  (secondaryCocyclicComplex ε M).periodicityRat_comp_toHochschild m

/-- Exactness of `HC^(m+1)(A, B, ε; M) →[I^*] HH^(m+1)(A, B, ε; M) →[B^*] HC^m(A, B, ε; M)`. -/
theorem exact_secondaryToHochschild_connesB (m : ℕ) (hR : ∀ q ≤ m, IsUnit ((q : R) + 1)) :
    Function.Exact (secondaryToHochschild ε M (m + 1)) (secondaryConnesB ε M m) :=
  (secondaryExtraDegeneracy ε M).exact_toHochschild_connesBMap m hR

/-- Exactness of `HH^(m+1)(A, B, ε; M) →[B^*] HC^m(A, B, ε; M) →[S^*] HC^(m+2)(A, B, ε; M)`. -/
theorem exact_secondaryConnesB_periodicity (m : ℕ) (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    Function.Exact (secondaryConnesB ε M m) (secondaryPeriodicity ε M m hR) :=
  (secondaryExtraDegeneracy ε M).exact_connesBMap_periodicity m hR

/-- Exactness of `HC^m(A, B, ε; M) →[S^*] HC^(m+2)(A, B, ε; M) →[I^*] HH^(m+2)(A, B, ε; M)`. -/
theorem exact_secondaryPeriodicity_toHochschild (m : ℕ) (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    Function.Exact (secondaryPeriodicity ε M m hR) (secondaryToHochschild ε M (m + 2)) :=
  (secondaryExtraDegeneracy ε M).exact_periodicity_toHochschild m hR

/-- Over a `ℚ`-algebra, `HC^(m+1) →[I^*] HH^(m+1) →[B^*] HC^m` is exact. -/
theorem exact_secondaryToHochschild_connesB_rat (m : ℕ) [Algebra ℚ R] :
    Function.Exact (secondaryToHochschild ε M (m + 1)) (secondaryConnesB ε M m) :=
  (secondaryExtraDegeneracy ε M).exact_toHochschild_connesBMap_rat m

/-- Over a `ℚ`-algebra, `HH^(m+1) →[B^*] HC^m →[S^*] HC^(m+2)` is exact. -/
theorem exact_secondaryConnesB_periodicity_rat (m : ℕ) [Algebra ℚ R] :
    Function.Exact (secondaryConnesB ε M m) (secondaryPeriodicityRat ε M m) :=
  (secondaryExtraDegeneracy ε M).exact_connesBMap_periodicity_rat m

/-- Over a `ℚ`-algebra, `HC^m →[S^*] HC^(m+2) →[I^*] HH^(m+2)` is exact. -/
theorem exact_secondaryPeriodicity_toHochschild_rat (m : ℕ) [Algebra ℚ R] :
    Function.Exact (secondaryPeriodicityRat ε M m) (secondaryToHochschild ε M (m + 2)) :=
  (secondaryExtraDegeneracy ε M).exact_periodicity_toHochschild_rat m

/-- Secondary periodicity `S^* : HC^m → HC^(m+2)` is injective whenever `HH^(m+1)` vanishes. -/
theorem injective_secondaryPeriodicity_of_isZero {m : ℕ} (hR : ∀ q < m + 2, IsUnit ((q : R) + 1))
    (h : Limits.IsZero (secondaryHochschildCohomology ε M (m + 1))) :
    Function.Injective (secondaryPeriodicity ε M m hR) :=
  (secondaryExtraDegeneracy ε M).injective_periodicity_of_isZero hR h

/-- Secondary periodicity `S^* : HC^m → HC^(m+2)` is surjective whenever `HH^(m+2)` vanishes. -/
theorem surjective_secondaryPeriodicity_of_isZero {m : ℕ} (hR : ∀ q < m + 2, IsUnit ((q : R) + 1))
    (h : Limits.IsZero (secondaryHochschildCohomology ε M (m + 2))) :
    Function.Surjective (secondaryPeriodicity ε M m hR) :=
  (secondaryExtraDegeneracy ε M).surjective_periodicity_of_isZero hR h

end SBISequence

/-- Over any characteristic-zero field, `(q : R) + 1` is a unit for every `q : ℕ`. -/
theorem isUnit_natCast_succ_of_charZero (R : Type*) [Field R] [CharZero R] (q : ℕ) :
    IsUnit ((q : R) + 1) := (Nat.cast_add_one_ne_zero q).isUnit

/-! ### 4. Base-Ring Reduction (`B = R`) -/

section BaseCochains

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- `B = R` secondary cyclic cochains correspond to `TauCeti.cyclicCochains`. -/
theorem secondaryCochainBaseEquiv_mem_cyclicCochains_iff {n : ℕ}
    (f : SecondaryCochain R A R M n) :
    secondaryCochainBaseEquiv R A M n f ∈ TauCeti.cyclicCochains R A M n ↔
      f ∈ secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n := by
  rw [TauCeti.mem_cyclicCochains_iff_cyclicOperator_apply_eq_self,
    CocyclicCochainComplex.mem_cyclicCochains_iff, ← secondaryCochainBaseEquiv_cyclicOp]
  exact (secondaryCochainBaseEquiv R A M n).injective.eq_iff

/-- Equivalence identifying `B = R` secondary cyclic `n`-cochains with `TauCeti.cyclicCochains`. -/
def secondaryCyclicCochainBaseEquiv (n : ℕ) :
    secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n ≃ₗ[R]
      TauCeti.cyclicCochains R A M n :=
  subtypeLinearEquiv (secondaryCochainBaseEquiv R A M n) _ _
    fun f ↦ (secondaryCochainBaseEquiv_mem_cyclicCochains_iff R A M f).symm

/-- The underlying multilinear cochain of `secondaryCyclicCochainBaseEquiv R A M n f`. -/
@[simp] theorem coe_secondaryCyclicCochainBaseEquiv_apply {n : ℕ}
    (f : secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n) :
    (secondaryCyclicCochainBaseEquiv R A M n f :
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) =
      secondaryCochainBaseEquiv R A M n f.val := by rfl

/-- The underlying secondary cochain of `(secondaryCyclicCochainBaseEquiv R A M n).symm φ`. -/
@[simp] theorem coe_secondaryCyclicCochainBaseEquiv_symm_apply {n : ℕ}
    (φ : TauCeti.cyclicCochains R A M n) :
    ((secondaryCyclicCochainBaseEquiv R A M n).symm φ : SecondaryCochain R A R M n) =
      (secondaryCochainBaseEquiv R A M n).symm φ.val := by rfl

/-- `B = R` secondary Hochschild cocycles correspond to `TauCeti.hochschildCocycles`. -/
theorem secondaryCochainBaseEquiv_mem_hochschildCocycles_iff {n : ℕ}
    (f : SecondaryCochain R A R M n) :
    secondaryCochainBaseEquiv R A M n f ∈ TauCeti.hochschildCocycles R A M n ↔
      f ∈ secondaryHochschildCocycles (AlgebraTriple.ofBase R A) M n := by
  rw [TauCeti.mem_hochschildCocycles_iff, CocyclicCochainComplex.mem_hochschildCocycles_iff,
    ← secondaryCochainBaseEquiv_coboundary]
  exact map_eq_zero_iff _ (secondaryCochainBaseEquiv R A M (n + 1)).injective

/-- `B = R` secondary cyclic cocycles correspond to `TauCeti.cyclicCocycles`. -/
theorem secondaryCyclicCochainBaseEquiv_mem_cyclicCocycles_iff {n : ℕ}
    (f : secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n) :
    secondaryCyclicCochainBaseEquiv R A M n f ∈ TauCeti.cyclicCocycles R A M n ↔
      f ∈ secondaryCyclicCocycles (AlgebraTriple.ofBase R A) M n := by
  rw [TauCeti.mem_cyclicCocycles_iff, CocyclicCochainComplex.mem_cyclicCocycles_iff,
    coe_secondaryCyclicCochainBaseEquiv_apply, ← secondaryCochainBaseEquiv_coboundary]
  exact map_eq_zero_iff _ (secondaryCochainBaseEquiv R A M (n + 1)).injective

/-- Identification of `B = R` secondary Hochschild `n`-cocycles with `TauCeti` cocycles. -/
def secondaryHochschildCocyclesBaseEquiv (n : ℕ) :
    secondaryHochschildCocycles (AlgebraTriple.ofBase R A) M n ≃ₗ[R]
      TauCeti.hochschildCocycles R A M n :=
  subtypeLinearEquiv (secondaryCochainBaseEquiv R A M n) _ _
    fun f ↦ (secondaryCochainBaseEquiv_mem_hochschildCocycles_iff R A M f).symm

/-- The underlying multilinear cochain of `secondaryHochschildCocyclesBaseEquiv R A M n f`. -/
@[simp] theorem coe_secondaryHochschildCocyclesBaseEquiv_apply {n : ℕ}
    (f : secondaryHochschildCocycles (AlgebraTriple.ofBase R A) M n) :
    ((secondaryHochschildCocyclesBaseEquiv R A M n f : TauCeti.hochschildCocycles R A M n) :
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) =
      secondaryCochainBaseEquiv R A M n f.val := by rfl

/-- The underlying secondary cochain of `(secondaryHochschildCocyclesBaseEquiv R A M n).symm φ`. -/
@[simp] theorem coe_secondaryHochschildCocyclesBaseEquiv_symm_apply {n : ℕ}
    (φ : TauCeti.hochschildCocycles R A M n) :
    ((secondaryHochschildCocyclesBaseEquiv R A M n).symm φ : SecondaryCochain R A R M n) =
      (secondaryCochainBaseEquiv R A M n).symm φ.val := by rfl

/-- Equivalence between `B = R` secondary cyclic `n`-cocycles and `TauCeti.cyclicCocycles`. -/
def secondaryCyclicCocyclesBaseEquiv (n : ℕ) :
    secondaryCyclicCocycles (AlgebraTriple.ofBase R A) M n ≃ₗ[R] TauCeti.cyclicCocycles R A M n :=
  subtypeLinearEquiv (secondaryCyclicCochainBaseEquiv R A M n) _ _
    fun f ↦ (secondaryCyclicCochainBaseEquiv_mem_cyclicCocycles_iff R A M f).symm

/-- The underlying cyclic cochain of `secondaryCyclicCocyclesBaseEquiv R A M n f`. -/
@[simp] theorem coe_secondaryCyclicCocyclesBaseEquiv_apply {n : ℕ}
    (f : secondaryCyclicCocycles (AlgebraTriple.ofBase R A) M n) :
    ((secondaryCyclicCocyclesBaseEquiv R A M n f : TauCeti.cyclicCocycles R A M n) :
      TauCeti.cyclicCochains R A M n) = secondaryCyclicCochainBaseEquiv R A M n f.val := by rfl

/-- Underlying secondary cyclic cochain of `(secondaryCyclicCocyclesBaseEquiv R A M n).symm φ`. -/
@[simp] theorem coe_secondaryCyclicCocyclesBaseEquiv_symm_apply {n : ℕ}
    (φ : TauCeti.cyclicCocycles R A M n) :
    ((secondaryCyclicCocyclesBaseEquiv R A M n).symm φ :
      secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n) =
      (secondaryCyclicCochainBaseEquiv R A M n).symm φ.val := by rfl

end BaseCochains

section BaseHochschildCohomologyEquiv

variable (R A M : Type*) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

private theorem secondaryCochainBaseEquiv_mem_hochschildCoboundaries_iff {n : ℕ}
    (f : SecondaryCochain R A R M n) :
    secondaryCochainBaseEquiv R A M n f ∈ TauCeti.hochschildCoboundaries R A M n ↔
      f ∈ secondaryHochschildCoboundaries (AlgebraTriple.ofBase R A) M n := by
  dsimp only [secondaryHochschildCoboundaries]; cases n with
  | zero =>
    simp [TauCeti.hochschildCoboundaries_zero, CocyclicCochainComplex.hochschildCoboundaries_zero]
  | succ m =>
    rw [TauCeti.mem_hochschildCoboundaries_succ_iff,
      CocyclicCochainComplex.mem_hochschildCoboundaries_succ_iff]
    refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(secondaryCochainBaseEquiv R A M m).symm ψ,
      (secondaryCochainBaseEquiv R A M (m + 1)).injective ?_⟩,
      fun ⟨g, hg⟩ ↦ ⟨secondaryCochainBaseEquiv R A M m g, ?_⟩⟩
    · rw [secondaryCochainBaseEquiv_coboundary, LinearEquiv.apply_symm_apply, hψ]
    · rw [← secondaryCochainBaseEquiv_coboundary, hg]

/-- `R`-linear equivalence between `B = R` secondary Hochschild cohomology and `TauCeti`. -/
def secondaryHochschildCohomologyBaseEquiv (n : ℕ) :
    secondaryHochschildCohomology (AlgebraTriple.ofBase R A) M n ≃ₗ[R]
      TauCeti.hochschildCohomology R A M n :=
  LinearEquiv.ofLinearMap
    (secondaryHochschildCohomology.desc n
      (TauCeti.hochschildCohomology.mk R A M n ∘ₗ
        (secondaryHochschildCocyclesBaseEquiv R A M n).toLinearMap) fun f hf ↦
      (TauCeti.hochschildCohomology.mk_eq_zero_iff R A M n _).2
        ((secondaryCochainBaseEquiv_mem_hochschildCoboundaries_iff R A M
          (f : SecondaryCochain R A R M n)).2 hf))
    (TauCeti.hochschildCohomology.desc n
      (secondaryHochschildCohomology.mk (AlgebraTriple.ofBase R A) M n ∘ₗ
        (secondaryHochschildCocyclesBaseEquiv R A M n).symm.toLinearMap) fun φ hφ ↦
      (secondaryHochschildCohomology.mk_eq_zero_iff (AlgebraTriple.ofBase R A) M n _).2
        ((secondaryCochainBaseEquiv_mem_hochschildCoboundaries_iff R A M _).1
          (by simpa [coe_secondaryHochschildCocyclesBaseEquiv_symm_apply] using hφ)))
    (TauCeti.hochschildCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
      simp [secondaryHochschildCohomology.desc_mk, TauCeti.hochschildCohomology.desc_mk]))
    (secondaryHochschildCohomology.linearMap_ext (LinearMap.ext fun f ↦ by
      simp [secondaryHochschildCohomology.desc_mk, TauCeti.hochschildCohomology.desc_mk]))

/-- `secondaryHochschildCohomologyBaseEquiv` sends the class of `f` to its `TauCeti` class. -/
@[simp] theorem secondaryHochschildCohomologyBaseEquiv_mk (n : ℕ)
    (f : secondaryHochschildCocycles (AlgebraTriple.ofBase R A) M n) :
    secondaryHochschildCohomologyBaseEquiv R A M n
      (secondaryHochschildCohomology.mk (AlgebraTriple.ofBase R A) M n f) =
      TauCeti.hochschildCohomology.mk R A M n (secondaryHochschildCocyclesBaseEquiv R A M n f) :=
  secondaryHochschildCohomology.desc_mk n _ _ f

/-- Inverse of `secondaryHochschildCohomologyBaseEquiv` on a `TauCeti` cocycle class. -/
@[simp] theorem secondaryHochschildCohomologyBaseEquiv_symm_mk (n : ℕ)
    (φ : TauCeti.hochschildCocycles R A M n) :
    (secondaryHochschildCohomologyBaseEquiv R A M n).symm
      (TauCeti.hochschildCohomology.mk R A M n φ) =
      secondaryHochschildCohomology.mk (AlgebraTriple.ofBase R A) M n
        ((secondaryHochschildCocyclesBaseEquiv R A M n).symm φ) :=
  TauCeti.hochschildCohomology.desc_mk n _ _ φ

end BaseHochschildCohomologyEquiv

section BaseCyclicCohomologyEquiv

variable (R A M : Type*) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

private theorem secondaryCyclicCochainBaseEquiv_mem_cyclicCoboundaries_iff {n : ℕ}
    (f : secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n) :
    secondaryCyclicCochainBaseEquiv R A M n f ∈ TauCeti.cyclicCoboundaries R A M n ↔
      f ∈ secondaryCyclicCoboundaries (AlgebraTriple.ofBase R A) M n := by
  dsimp only [secondaryCyclicCoboundaries]; cases n with
  | zero =>
    simp [TauCeti.cyclicCoboundaries_zero, CocyclicCochainComplex.cyclicCoboundaries_zero]
  | succ m =>
    rw [TauCeti.mem_cyclicCoboundaries_succ_iff R A M,
      CocyclicCochainComplex.mem_cyclicCoboundaries_succ_iff]
    refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(secondaryCyclicCochainBaseEquiv R A M m).symm ψ, Subtype.ext ?_⟩,
      fun ⟨g, hg⟩ ↦ ⟨secondaryCyclicCochainBaseEquiv R A M m g, Subtype.ext ?_⟩⟩
    · apply (secondaryCochainBaseEquiv R A M (m + 1)).injective
      rw [CocyclicCochainComplex.coe_cyclicCoboundary_apply, secondaryCochainBaseEquiv_coboundary,
        coe_secondaryCyclicCochainBaseEquiv_symm_apply, LinearEquiv.apply_symm_apply,
        ← TauCeti.coe_cyclicHochschildCoboundary_apply, hψ,
        coe_secondaryCyclicCochainBaseEquiv_apply]
    · rw [← hg, TauCeti.coe_cyclicHochschildCoboundary_apply,
        coe_secondaryCyclicCochainBaseEquiv_apply, coe_secondaryCyclicCochainBaseEquiv_apply,
        CocyclicCochainComplex.coe_cyclicCoboundary_apply, secondaryCochainBaseEquiv_coboundary]

/-- `R`-linear equivalence between `B = R` secondary cyclic cohomology and `TauCeti`. -/
def secondaryCyclicCohomologyBaseEquiv (n : ℕ) :
    secondaryCyclicCohomology (AlgebraTriple.ofBase R A) M n ≃ₗ[R]
      TauCeti.cyclicCohomology R A M n :=
  LinearEquiv.ofLinearMap
    (secondaryCyclicCohomology.desc n
      (TauCeti.cyclicCohomology.mk R A M n ∘ₗ
        (secondaryCyclicCocyclesBaseEquiv R A M n).toLinearMap) fun f hf ↦
      (TauCeti.cyclicCohomology.mk_eq_zero_iff R A M n _).2
        ((secondaryCyclicCochainBaseEquiv_mem_cyclicCoboundaries_iff R A M
          (f : secondaryCyclicCochains (AlgebraTriple.ofBase R A) M n)).2 hf))
    (TauCeti.cyclicCohomology.desc n
      (secondaryCyclicCohomology.mk (AlgebraTriple.ofBase R A) M n ∘ₗ
        (secondaryCyclicCocyclesBaseEquiv R A M n).symm.toLinearMap) fun φ hφ ↦
      (secondaryCyclicCohomology.mk_eq_zero_iff (AlgebraTriple.ofBase R A) M n _).2
        ((secondaryCyclicCochainBaseEquiv_mem_cyclicCoboundaries_iff R A M _).1
          (by simpa [coe_secondaryCyclicCocyclesBaseEquiv_symm_apply] using hφ)))
    (TauCeti.cyclicCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
      simp [secondaryCyclicCohomology.desc_mk, TauCeti.cyclicCohomology.desc_mk]))
    (secondaryCyclicCohomology.linearMap_ext (LinearMap.ext fun f ↦ by
      simp [secondaryCyclicCohomology.desc_mk, TauCeti.cyclicCohomology.desc_mk]))

/-- `secondaryCyclicCohomologyBaseEquiv` sends the class of `f` to its `TauCeti` class. -/
@[simp] theorem secondaryCyclicCohomologyBaseEquiv_mk (n : ℕ)
    (f : secondaryCyclicCocycles (AlgebraTriple.ofBase R A) M n) :
    secondaryCyclicCohomologyBaseEquiv R A M n
      (secondaryCyclicCohomology.mk (AlgebraTriple.ofBase R A) M n f) =
      TauCeti.cyclicCohomology.mk R A M n (secondaryCyclicCocyclesBaseEquiv R A M n f) :=
  secondaryCyclicCohomology.desc_mk n _ _ f

/-- Inverse of `secondaryCyclicCohomologyBaseEquiv` on a `TauCeti` cyclic cocycle class. -/
@[simp] theorem secondaryCyclicCohomologyBaseEquiv_symm_mk (n : ℕ)
    (φ : TauCeti.cyclicCocycles R A M n) :
    (secondaryCyclicCohomologyBaseEquiv R A M n).symm (TauCeti.cyclicCohomology.mk R A M n φ) =
      secondaryCyclicCohomology.mk (AlgebraTriple.ofBase R A) M n
        ((secondaryCyclicCocyclesBaseEquiv R A M n).symm φ) :=
  TauCeti.cyclicCohomology.desc_mk n _ _ φ

end BaseCyclicCohomologyEquiv

universe u

section BaseComplexIso

variable (R A : Type u) (M : Type*) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

private def secondaryHochschildBaseDegreeIso (n : ℕ) :
    (secondaryHochschildComplex (AlgebraTriple.ofBase R A) M).X n ≅
      (TauCeti.hochschildCochainComplex R A M).X n :=
  (secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).hochschildComplexXIso n ≪≫
    (secondaryCochainBaseEquiv R A M n).toModuleIso ≪≫
      (TauCeti.hochschildCochainComplexXIso R A M n).symm

/-- Isomorphism between the `B = R` secondary Hochschild complex and `TauCeti`. -/
def secondaryHochschildComplexBaseIso :
    secondaryHochschildComplex (AlgebraTriple.ofBase R A) M ≅
      TauCeti.hochschildCochainComplex R A M :=
  HomologicalComplex.Hom.isoOfComponents (secondaryHochschildBaseDegreeIso R A M) fun n _ hnm ↦ by
    rcases hnm with rfl; refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective
      (TauCeti.hochschildCochainComplexXIso R A M (n + 1)).hom).1 inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, secondaryHochschildBaseDegreeIso,
      Iso.trans_hom, Iso.symm_hom, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
      LinearEquiv.coe_toLinearMap]
    rw [TauCeti.hochschildCochainComplex_d_apply, Iso.inv_hom_id_apply,
      ← secondaryCochainBaseEquiv_coboundary,
      ← (secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).hochschildComplex_d_apply n x,
      Iso.inv_hom_id_apply]

/-- Component description of `(secondaryHochschildComplexBaseIso R A M).hom` in degree `n`. -/
@[reassoc, elementwise] theorem secondaryHochschildComplexBaseIso_hom_f (n : ℕ) :
    (secondaryHochschildComplexBaseIso R A M).hom.f n ≫
        (TauCeti.hochschildCochainComplexXIso R A M n).hom =
      ((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).hochschildComplexXIso n).hom ≫
        ModuleCat.ofHom (secondaryCochainBaseEquiv R A M n).toLinearMap := by
  simp [secondaryHochschildComplexBaseIso, secondaryHochschildBaseDegreeIso]

private def secondaryCyclicBaseDegreeIso (n : ℕ) :
    (secondaryCyclicComplex (AlgebraTriple.ofBase R A) M).X n ≅
      (TauCeti.cyclicCochainComplex R A M).X n :=
  (secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).cyclicComplexXIso n ≪≫
    (secondaryCyclicCochainBaseEquiv R A M n).toModuleIso ≪≫
      (TauCeti.cyclicCochainComplexXIso R A M n).symm

/-- Isomorphism between the `B = R` secondary cyclic complex and `TauCeti`. -/
def secondaryCyclicComplexBaseIso :
    secondaryCyclicComplex (AlgebraTriple.ofBase R A) M ≅ TauCeti.cyclicCochainComplex R A M :=
  HomologicalComplex.Hom.isoOfComponents (secondaryCyclicBaseDegreeIso R A M) fun n _ hnm ↦ by
    rcases hnm with rfl; refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective
      (TauCeti.cyclicCochainComplexXIso R A M (n + 1)).hom).1 inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, secondaryCyclicBaseDegreeIso,
      Iso.trans_hom, Iso.symm_hom, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
      LinearEquiv.coe_toLinearMap]
    rw [TauCeti.cyclicCochainComplex_d_apply, Iso.inv_hom_id_apply]; apply Subtype.ext
    rw [TauCeti.coe_cyclicHochschildCoboundary_apply, coe_secondaryCyclicCochainBaseEquiv_apply,
      ← secondaryCochainBaseEquiv_coboundary, ← CocyclicCochainComplex.coe_cyclicCoboundary_apply,
      ← (secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).cyclicComplex_d_apply n x]
    simp only [Iso.inv_hom_id_apply, coe_secondaryCyclicCochainBaseEquiv_apply]

/-- Component description of `(secondaryCyclicComplexBaseIso R A M).hom` in degree `n`. -/
@[reassoc, elementwise] theorem secondaryCyclicComplexBaseIso_hom_f (n : ℕ) :
    (secondaryCyclicComplexBaseIso R A M).hom.f n ≫
        (TauCeti.cyclicCochainComplexXIso R A M n).hom =
      ((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).cyclicComplexXIso n).hom ≫
        ModuleCat.ofHom (secondaryCyclicCochainBaseEquiv R A M n).toLinearMap := by
  simp [secondaryCyclicComplexBaseIso, secondaryCyclicBaseDegreeIso]

/-- `ModuleCat R` isomorphism between `B = R` secondary Hochschild cohomology and `TauCeti`. -/
def secondaryHochschildCohomologyBaseIso (n : ℕ) :
    secondaryHochschildCohomology (AlgebraTriple.ofBase R A) M n ≅
      TauCeti.hochschildCohomology R A M n :=
  HomologicalComplex.homologyMapIso (secondaryHochschildComplexBaseIso R A M) n

/-- `secondaryHochschildCohomologyBaseIso` maps the class of `f` to its `TauCeti` class. -/
@[simp] theorem secondaryHochschildCohomologyBaseIso_mk (n : ℕ)
    (f : secondaryHochschildCocycles (AlgebraTriple.ofBase R A) M n) :
    (secondaryHochschildCohomologyBaseIso R A M n).hom
      (secondaryHochschildCohomology.mk (AlgebraTriple.ofBase R A) M n f) =
      TauCeti.hochschildCohomology.mk R A M n (secondaryHochschildCocyclesBaseEquiv R A M n f) := by
  let C := secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M
  have hf : C.hochschildComplex.d n (n + 1) ((C.hochschildComplexXIso n).inv f.val) = 0 := by
    apply (ModuleCat.mono_iff_injective (C.hochschildComplexXIso (n + 1)).hom).1 inferInstance
    rw [C.hochschildComplex_d_apply, Iso.inv_hom_id_apply,
      CocyclicCochainComplex.mem_hochschildCocycles_iff.1 f.property, map_zero]
  rw [CocyclicCochainComplex.hochschildCohomology.mk_eq_homologyπ f
      (C.hochschildComplex.moduleCatCyclesMk ((C.hochschildComplexXIso n).inv f.val) (n + 1)
        (CochainComplex.next ℕ n) hf) (by simp),
    secondaryHochschildCohomologyBaseIso, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  refine (TauCeti.hochschildCohomology.mk_eq_homologyπ R A M _ _ ?_).symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    secondaryHochschildComplexBaseIso_hom_f_apply, Iso.inv_hom_id_apply]; rfl

/-- Inverse compatibility of `secondaryHochschildCohomologyBaseIso` on cocycle classes. -/
@[simp] theorem secondaryHochschildCohomologyBaseIso_inv_mk (n : ℕ)
    (φ : TauCeti.hochschildCocycles R A M n) :
    (secondaryHochschildCohomologyBaseIso R A M n).inv
      (TauCeti.hochschildCohomology.mk R A M n φ) =
      secondaryHochschildCohomology.mk (AlgebraTriple.ofBase R A) M n
        ((secondaryHochschildCocyclesBaseEquiv R A M n).symm φ) := by
  have h := (secondaryHochschildCohomologyBaseIso_mk R A M n
    ((secondaryHochschildCocyclesBaseEquiv R A M n).symm φ)).symm
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]

end BaseComplexIso

section BaseCyclicCohomologyIso

variable (R A : Type u) (M : Type*) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- `ModuleCat R` isomorphism between `B = R` secondary cyclic cohomology and `TauCeti`. -/
def secondaryCyclicCohomologyBaseIso (n : ℕ) :
    secondaryCyclicCohomology (AlgebraTriple.ofBase R A) M n ≅ TauCeti.cyclicCohomology R A M n :=
  HomologicalComplex.homologyMapIso (secondaryCyclicComplexBaseIso R A M) n

/-- `secondaryCyclicCohomologyBaseIso` maps the class of `f` to its `TauCeti` class. -/
@[simp] theorem secondaryCyclicCohomologyBaseIso_mk (n : ℕ)
    (f : secondaryCyclicCocycles (AlgebraTriple.ofBase R A) M n) :
    (secondaryCyclicCohomologyBaseIso R A M n).hom
      (secondaryCyclicCohomology.mk (AlgebraTriple.ofBase R A) M n f) =
      TauCeti.cyclicCohomology.mk R A M n (secondaryCyclicCocyclesBaseEquiv R A M n f) := by
  let C := secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M
  have hf : C.cyclicComplex.d n (n + 1) ((C.cyclicComplexXIso n).inv f.val) = 0 := by
    apply (ModuleCat.mono_iff_injective (C.cyclicComplexXIso (n + 1)).hom).1 inferInstance
    rw [C.cyclicComplex_d_apply, Iso.inv_hom_id_apply, map_zero]
    exact Subtype.ext <| by
      rw [CocyclicCochainComplex.coe_cyclicCoboundary_apply,
        CocyclicCochainComplex.mem_cyclicCocycles_iff.1 f.property, ZeroMemClass.coe_zero]
  rw [CocyclicCochainComplex.cyclicCohomology.mk_eq_homologyπ f
      (C.cyclicComplex.moduleCatCyclesMk ((C.cyclicComplexXIso n).inv f.val) (n + 1)
        (CochainComplex.next ℕ n) hf) (by simp),
    secondaryCyclicCohomologyBaseIso, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  refine (TauCeti.cyclicCohomology.mk_eq_homologyπ R A M _ _ ?_).symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    secondaryCyclicComplexBaseIso_hom_f_apply, Iso.inv_hom_id_apply]; rfl

/-- Inverse compatibility of `secondaryCyclicCohomologyBaseIso` on cyclic cocycle classes. -/
@[simp] theorem secondaryCyclicCohomologyBaseIso_inv_mk (n : ℕ)
    (φ : TauCeti.cyclicCocycles R A M n) :
    (secondaryCyclicCohomologyBaseIso R A M n).inv (TauCeti.cyclicCohomology.mk R A M n φ) =
      secondaryCyclicCohomology.mk (AlgebraTriple.ofBase R A) M n
        ((secondaryCyclicCocyclesBaseEquiv R A M n).symm φ) := by
  have h := (secondaryCyclicCohomologyBaseIso_mk R A M n
    ((secondaryCyclicCocyclesBaseEquiv R A M n).symm φ)).symm
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]

/-- Base-ring isomorphisms intertwine `secondaryToHochschild` with `TauCeti.toHochschild`. -/
@[reassoc] theorem secondaryToHochschild_baseIso (n : ℕ) :
    secondaryToHochschild (AlgebraTriple.ofBase R A) M n ≫
        (secondaryHochschildCohomologyBaseIso R A M n).hom =
      (secondaryCyclicCohomologyBaseIso R A M n).hom ≫
        TauCeti.cyclicCohomology.toHochschild R A M n := by
  refine ModuleCat.hom_ext (secondaryCyclicCohomology.linearMap_ext (LinearMap.ext fun f ↦ ?_))
  simp [secondaryToHochschild_mk]; rfl

/-- Base-ring isomorphisms intertwine `secondaryConnesB` with `TauCeti.connesB`. -/
@[reassoc] theorem secondaryConnesB_baseIso (n : ℕ) :
    secondaryConnesB (AlgebraTriple.ofBase R A) M n ≫
        (secondaryCyclicCohomologyBaseIso R A M n).hom =
      (secondaryHochschildCohomologyBaseIso R A M (n + 1)).hom ≫
        TauCeti.hochschildCohomology.connesB R A M n := by
  refine ModuleCat.hom_ext (secondaryHochschildCohomology.linearMap_ext (LinearMap.ext fun f ↦ ?_))
  simp only [LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_comp,
    secondaryConnesB_mk, secondaryCyclicCohomologyBaseIso_mk,
    secondaryHochschildCohomologyBaseIso_mk, TauCeti.hochschildCohomology.connesB_mk]
  congr 1; exact Subtype.ext (Subtype.ext (secondaryCochainBaseEquiv_connesB R A M n f.val))

end BaseCyclicCohomologyIso

end RingTheory
