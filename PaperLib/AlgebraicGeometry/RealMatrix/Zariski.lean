module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Closure
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Real Matrix Zariski Topology, Closure, Polynomial Maps, and Connectedness

This module develops the Zariski topology on `Matrix (Fin N) (Fin N) ℝ`, polynomial matrix maps,
Zariski closures of subgroups of `GL (Fin N) ℝ`, polynomial group homomorphisms, and Zariski
connectedness, built on `MvPolynomial.zariskiClosure ℝ` via `matrixCoordLinearEquiv`.

## Main declarations

* `RealMatrix.matrixCoordLinearEquiv`, `RealMatrix.matrixEval`: coordinate equivalence and
  ring-homomorphic polynomial evaluation on `Matrix (Fin N) (Fin N) ℝ`.
* `RealMatrix.matrixVanishingIdeal`, `RealMatrix.matrixZariskiClosure`,
  `RealMatrix.IsMatrixZariskiClosed`: vanishing ideals, Zariski closure, closure laws, and
  Noetherian descending-chain stabilization (`antitone_isMatrixZariskiClosed_stabilizes`).
* `RealMatrix.IsPolyMatrixMap`, `RealMatrix.IsPolyGroupHom`: polynomial matrix maps and
  polynomial group homomorphisms with identity, composition, multiplication, preimage closedness,
  and Zariski-closure image inclusion.
* `RealMatrix.glMatrixSet`, `RealMatrix.zariskiClosureGL`: Zariski closure of a subgroup of
  `GL (Fin N) ℝ`, proving inverse closure unconditionally via `IsNoetherianRing`.
* `RealMatrix.IsZariskiConnected`: Zariski connectedness, polynomial-image and dense-superset
  stability, finite-index rigidity (`eq_of_isZariskiConnected_of_relIndex_ne_zero`,
  `zariskiClosureGL_eq_of_isZariskiConnected_of_relIndex_ne_zero`), and infiniteness of nontrivial
  subgroups with Zariski connected closure
  (`infinite_of_nontrivial_of_isZariskiConnected_zariskiClosure`).
-/

@[expose] public section

namespace RealMatrix

open Matrix MvPolynomial

/-! ## Coordinate Equivalence and Matrix Polynomial Evaluation -/

section Eval

variable {N : ℕ}

/-- Coordinate `ℝ`-linear equivalence `Matrix (Fin N) (Fin N) ℝ ≃ₗ[ℝ] (Fin N × Fin N → ℝ)`. -/
def matrixCoordLinearEquiv : Matrix (Fin N) (Fin N) ℝ ≃ₗ[ℝ] (Fin N × Fin N → ℝ) where
  toFun A ij := A ij.1 ij.2
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv A := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl

@[simp] theorem matrixCoordLinearEquiv_apply (A : Matrix (Fin N) (Fin N) ℝ)
    (ij : Fin N × Fin N) : (matrixCoordLinearEquiv A) ij = A ij.1 ij.2 := rfl

@[simp] theorem matrixCoordLinearEquiv_symm_apply (x : Fin N × Fin N → ℝ) (i j : Fin N) :
    (matrixCoordLinearEquiv.symm x) i j = x (i, j) := rfl

/-- Evaluation of a real polynomial in the `N × N` matrix entry variables at a real matrix `A`. -/
noncomputable def matrixEval (A : Matrix (Fin N) (Fin N) ℝ)
    (p : MvPolynomial (Fin N × Fin N) ℝ) : ℝ :=
  MvPolynomial.aeval (matrixCoordLinearEquiv A) p

lemma matrixEval_def (A : Matrix (Fin N) (Fin N) ℝ) (p : MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A p = MvPolynomial.aeval (matrixCoordLinearEquiv A) p := rfl

/-- `matrixEval` agrees with `MvPolynomial.eval`. -/
theorem matrixEval_eq_eval (A : Matrix (Fin N) (Fin N) ℝ) (p : MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A p = MvPolynomial.eval (fun ij : Fin N × Fin N ↦ A ij.1 ij.2) p := rfl

@[simp] theorem matrixEval_zero (A : Matrix (Fin N) (Fin N) ℝ) : matrixEval A 0 = 0 := map_zero _

@[simp] theorem matrixEval_one (A : Matrix (Fin N) (Fin N) ℝ) : matrixEval A 1 = 1 := map_one _

@[simp] theorem matrixEval_add (A : Matrix (Fin N) (Fin N) ℝ)
    (p q : MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A (p + q) = matrixEval A p + matrixEval A q := map_add _ p q

@[simp] theorem matrixEval_sub (A : Matrix (Fin N) (Fin N) ℝ)
    (p q : MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A (p - q) = matrixEval A p - matrixEval A q := map_sub _ p q

@[simp] theorem matrixEval_neg (A : Matrix (Fin N) (Fin N) ℝ)
    (p : MvPolynomial (Fin N × Fin N) ℝ) : matrixEval A (-p) = -matrixEval A p := map_neg _ p

@[simp] theorem matrixEval_mul (A : Matrix (Fin N) (Fin N) ℝ)
    (p q : MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A (p * q) = matrixEval A p * matrixEval A q := map_mul _ p q

@[simp] theorem matrixEval_pow (A : Matrix (Fin N) (Fin N) ℝ)
    (p : MvPolynomial (Fin N × Fin N) ℝ) (n : ℕ) :
    matrixEval A (p ^ n) = matrixEval A p ^ n := map_pow _ p n

@[simp] theorem matrixEval_smul (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (p : MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A (c • p) = c * matrixEval A p := by simp [matrixEval_def, smul_eq_mul]

@[simp] theorem matrixEval_C (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    matrixEval A (C c) = c := aeval_C _ c

@[simp] theorem matrixEval_X (A : Matrix (Fin N) (Fin N) ℝ) (ij : Fin N × Fin N) :
    matrixEval A (X ij) = A ij.1 ij.2 := aeval_X _ ij

@[simp] theorem matrixEval_sum {ι : Type*} (s : Finset ι) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : ι → MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A (∑ i ∈ s, f i) = ∑ i ∈ s, matrixEval A (f i) := map_sum _ f s

@[simp] theorem matrixEval_prod {ι : Type*} (s : Finset ι) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : ι → MvPolynomial (Fin N × Fin N) ℝ) :
    matrixEval A (∏ i ∈ s, f i) = ∏ i ∈ s, matrixEval A (f i) := map_prod _ f s

@[simp] theorem matrixEval_det_mvPolynomialX (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixEval A (Matrix.mvPolynomialX (Fin N) (Fin N) ℝ).det = A.det := by
  rw [matrixEval_eq_eval, Matrix.eval_det_mvPolynomialX]; rfl

end Eval

/-! ## Vanishing Ideals, Zariski Closure, and Zariski Closed Matrix Sets -/

section ZariskiClosure

variable {N : ℕ}

/-- The vanishing ideal of a set of real `N × N` matrices. -/
noncomputable def matrixVanishingIdeal (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    Ideal (MvPolynomial (Fin N × Fin N) ℝ) :=
  MvPolynomial.vanishingIdeal ℝ (matrixCoordLinearEquiv '' S)

lemma matrixVanishingIdeal_def (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    matrixVanishingIdeal S = MvPolynomial.vanishingIdeal ℝ (matrixCoordLinearEquiv '' S) := rfl

@[simp, grind =] theorem mem_matrixVanishingIdeal_iff {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    {p : MvPolynomial (Fin N × Fin N) ℝ} :
    p ∈ matrixVanishingIdeal S ↔ ∀ A ∈ S, matrixEval A p = 0 := by
  simp [matrixVanishingIdeal_def, matrixEval_def]

/-- Inclusion reverses matrix vanishing ideals. -/
theorem matrixVanishingIdeal_anti_mono {S T : Set (Matrix (Fin N) (Fin N) ℝ)} (h : S ⊆ T) :
    matrixVanishingIdeal T ≤ matrixVanishingIdeal S := vanishingIdeal_anti_mono (Set.image_mono h)

/-- The Zariski closure of a set of real `N × N` matrices via `MvPolynomial.zariskiClosure ℝ`. -/
noncomputable def matrixZariskiClosure (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  matrixCoordLinearEquiv ⁻¹' (MvPolynomial.zariskiClosure ℝ (matrixCoordLinearEquiv '' S))

lemma matrixZariskiClosure_def (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    matrixZariskiClosure S =
      matrixCoordLinearEquiv ⁻¹' (MvPolynomial.zariskiClosure ℝ (matrixCoordLinearEquiv '' S)) :=
  rfl

@[simp, grind =] theorem mem_matrixZariskiClosure_iff {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ matrixZariskiClosure S ↔
      ∀ p : MvPolynomial (Fin N × Fin N) ℝ, (∀ B ∈ S, matrixEval B p = 0) → matrixEval A p = 0 := by
  simp [matrixZariskiClosure_def, matrixEval_def]

/-- The matrix Zariski closure equals the common zero locus of its vanishing ideal. -/
theorem matrixZariskiClosure_eq_zeroLocus (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    matrixZariskiClosure S = {A | ∀ p ∈ matrixVanishingIdeal S, matrixEval A p = 0} := by
  ext; simp

@[simp] theorem matrixVanishingIdeal_matrixZariskiClosure (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    matrixVanishingIdeal (matrixZariskiClosure S) = matrixVanishingIdeal S := by
  rw [matrixVanishingIdeal_def, matrixZariskiClosure_def,
    Set.image_preimage_eq _ matrixCoordLinearEquiv.surjective, vanishingIdeal_zariskiClosure]; rfl

/-- A set of real `N × N` matrices is Zariski closed if its coordinate image is closed under
`MvPolynomial.zariskiClosure ℝ`. -/
def IsMatrixZariskiClosed (S : Set (Matrix (Fin N) (Fin N) ℝ)) : Prop :=
  (MvPolynomial.zariskiClosure ℝ).IsClosed (matrixCoordLinearEquiv '' S)

lemma isMatrixZariskiClosed_def (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    IsMatrixZariskiClosed S =
      (MvPolynomial.zariskiClosure ℝ).IsClosed (matrixCoordLinearEquiv '' S) := rfl

@[simp, grind =] theorem isMatrixZariskiClosed_iff {S : Set (Matrix (Fin N) (Fin N) ℝ)} :
    IsMatrixZariskiClosed S ↔ matrixZariskiClosure S = S := by
  rw [isMatrixZariskiClosed_def, ClosureOperator.isClosed_iff, matrixZariskiClosure_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext A
    change matrixCoordLinearEquiv A ∈
      (MvPolynomial.zariskiClosure ℝ).toFun (matrixCoordLinearEquiv '' S) ↔ A ∈ S
    rw [h]; exact matrixCoordLinearEquiv.injective.mem_set_image
  · calc (MvPolynomial.zariskiClosure ℝ) (matrixCoordLinearEquiv '' S)
        = matrixCoordLinearEquiv '' (matrixCoordLinearEquiv ⁻¹'
            (MvPolynomial.zariskiClosure ℝ (matrixCoordLinearEquiv '' S))) :=
          (Set.image_preimage_eq _ matrixCoordLinearEquiv.surjective).symm
      _ = matrixCoordLinearEquiv '' S := by rw [h]

/-- A set of matrices is Zariski closed iff it contains its Zariski closure. -/
theorem isMatrixZariskiClosed_iff_subset {S : Set (Matrix (Fin N) (Fin N) ℝ)} :
    IsMatrixZariskiClosed S ↔ matrixZariskiClosure S ⊆ S := by
  rw [isMatrixZariskiClosed_def, ClosureOperator.isClosed_iff_closure_le, matrixZariskiClosure_def]
  refine ⟨fun h A hA ↦ (matrixCoordLinearEquiv.injective.mem_set_image).1 (h hA), fun h x hx ↦ ?_⟩
  obtain ⟨A, rfl⟩ := matrixCoordLinearEquiv.surjective x; exact ⟨A, h hx, rfl⟩

/-- Every zero locus of a family of matrix polynomials is Zariski closed. -/
theorem isMatrixZariskiClosed_setOf_eval_eq_zero (P : Set (MvPolynomial (Fin N × Fin N) ℝ)) :
    IsMatrixZariskiClosed {A : Matrix (Fin N) (Fin N) ℝ | ∀ p ∈ P, matrixEval A p = 0} :=
  isMatrixZariskiClosed_iff_subset.2 fun _ hA p hp ↦
    mem_matrixZariskiClosure_iff.1 hA p fun _ hB ↦ hB p hp

/-- A set of matrices is Zariski closed iff it is the zero locus of an ideal. -/
theorem isMatrixZariskiClosed_iff_exists_ideal {S : Set (Matrix (Fin N) (Fin N) ℝ)} :
    IsMatrixZariskiClosed S ↔
      ∃ I : Ideal (MvPolynomial (Fin N × Fin N) ℝ), S = {A | ∀ p ∈ I, matrixEval A p = 0} := by
  refine ⟨fun hS ↦ ⟨matrixVanishingIdeal S, ?_⟩, ?_⟩
  · rw [← matrixZariskiClosure_eq_zeroLocus, isMatrixZariskiClosed_iff.1 hS]
  · rintro ⟨I, rfl⟩
    exact isMatrixZariskiClosed_setOf_eval_eq_zero (I.carrier : Set (MvPolynomial _ ℝ))

/-- Extensivity of the matrix Zariski closure. -/
theorem subset_matrixZariskiClosure (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    S ⊆ matrixZariskiClosure S := fun _ hA ↦ mem_matrixZariskiClosure_iff.2 fun _ hp ↦ hp _ hA

/-- Monotonicity of the matrix Zariski closure. -/
theorem matrixZariskiClosure_mono {S T : Set (Matrix (Fin N) (Fin N) ℝ)} (h : S ⊆ T) :
    matrixZariskiClosure S ⊆ matrixZariskiClosure T := fun _ hA ↦
  mem_matrixZariskiClosure_iff.2 fun p hp ↦
    mem_matrixZariskiClosure_iff.1 hA p fun _ hB ↦ hp _ (h hB)

@[simp] theorem matrixZariskiClosure_matrixZariskiClosure (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    matrixZariskiClosure (matrixZariskiClosure S) = matrixZariskiClosure S := by
  rw [matrixZariskiClosure_def, matrixZariskiClosure_def,
    Set.image_preimage_eq _ matrixCoordLinearEquiv.surjective,
    (MvPolynomial.zariskiClosure ℝ).idempotent]

theorem isMatrixZariskiClosed_matrixZariskiClosure (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    IsMatrixZariskiClosed (matrixZariskiClosure S) :=
  isMatrixZariskiClosed_iff.2 (matrixZariskiClosure_matrixZariskiClosure S)

/-- Minimality of the matrix Zariski closure among Zariski closed supersets. -/
theorem matrixZariskiClosure_minimal {S T : Set (Matrix (Fin N) (Fin N) ℝ)} (hST : S ⊆ T)
    (hT : IsMatrixZariskiClosed T) : matrixZariskiClosure S ⊆ T :=
  (matrixZariskiClosure_mono hST).trans (isMatrixZariskiClosed_iff.1 hT).subset

/-- A Zariski closed set equals its Zariski closure. -/
theorem IsMatrixZariskiClosed.closure_eq {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hS : IsMatrixZariskiClosed S) : matrixZariskiClosure S = S := isMatrixZariskiClosed_iff.1 hS

/-- Characterization of `matrixZariskiClosure S ⊆ T` for Zariski closed `T`. -/
theorem IsMatrixZariskiClosed.closure_subset_iff {S T : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hT : IsMatrixZariskiClosed T) : matrixZariskiClosure S ⊆ T ↔ S ⊆ T :=
  ⟨(subset_matrixZariskiClosure S).trans, fun h ↦ matrixZariskiClosure_minimal h hT⟩

@[simp] theorem matrixZariskiClosure_empty :
    matrixZariskiClosure (∅ : Set (Matrix (Fin N) (Fin N) ℝ)) = ∅ := by
  ext A; simp only [mem_matrixZariskiClosure_iff, Set.mem_empty_iff_false, false_imp_iff,
    implies_true, forall_const, iff_false, not_forall]; exact ⟨1, by simp⟩

theorem isMatrixZariskiClosed_empty :
    IsMatrixZariskiClosed (∅ : Set (Matrix (Fin N) (Fin N) ℝ)) :=
  isMatrixZariskiClosed_iff.2 matrixZariskiClosure_empty

@[simp] theorem matrixZariskiClosure_univ :
    matrixZariskiClosure (Set.univ : Set (Matrix (Fin N) (Fin N) ℝ)) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_matrixZariskiClosure Set.univ)

theorem isMatrixZariskiClosed_univ :
    IsMatrixZariskiClosed (Set.univ : Set (Matrix (Fin N) (Fin N) ℝ)) :=
  isMatrixZariskiClosed_iff.2 matrixZariskiClosure_univ

/-- Every singleton set of matrices is Zariski closed. -/
theorem isMatrixZariskiClosed_singleton (A : Matrix (Fin N) (Fin N) ℝ) :
    IsMatrixZariskiClosed ({A} : Set (Matrix (Fin N) (Fin N) ℝ)) := by
  have h : ({A} : Set (Matrix (Fin N) (Fin N) ℝ)) =
      {B | ∀ p ∈ Set.range fun ij : Fin N × Fin N ↦ X ij - C (A ij.1 ij.2),
        matrixEval B p = 0} := by
    ext B; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, matrixEval_sub, matrixEval_X, matrixEval_C,
      sub_eq_zero]
    exact ⟨fun hB ⟨i, j⟩ ↦ hB ▸ rfl, fun hB ↦ Matrix.ext fun i j ↦ hB (i, j)⟩
  rw [h]; exact isMatrixZariskiClosed_setOf_eval_eq_zero _

@[simp] theorem matrixZariskiClosure_singleton (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixZariskiClosure ({A} : Set (Matrix (Fin N) (Fin N) ℝ)) = {A} :=
  (isMatrixZariskiClosed_singleton A).closure_eq

/-- Binary unions of Zariski closed matrix sets are Zariski closed. -/
theorem IsMatrixZariskiClosed.union {S T : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hS : IsMatrixZariskiClosed S) (hT : IsMatrixZariskiClosed T) :
    IsMatrixZariskiClosed (S ∪ T) := by
  rw [isMatrixZariskiClosed_iff_subset]; intro A hA; by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  have hAnS : A ∉ matrixZariskiClosure S := by rw [hS.closure_eq]; exact hnot.1
  have hAnT : A ∉ matrixZariskiClosure T := by rw [hT.closure_eq]; exact hnot.2
  rw [mem_matrixZariskiClosure_iff] at hAnS hAnT; push Not at hAnS hAnT
  obtain ⟨p, hpS, hpA⟩ := hAnS; obtain ⟨q, hqT, hqA⟩ := hAnT
  have hpq : matrixEval A (p * q) = 0 := mem_matrixZariskiClosure_iff.1 hA (p * q) fun _ hB ↦
    hB.elim (fun h ↦ by simp [hpS _ h]) (fun h ↦ by simp [hqT _ h])
  exact (mul_eq_zero.1 (matrixEval_mul A p q ▸ hpq)).elim hpA hqA

/-- Zariski closure distributes over binary unions. -/
theorem matrixZariskiClosure_union (S T : Set (Matrix (Fin N) (Fin N) ℝ)) :
    matrixZariskiClosure (S ∪ T) = matrixZariskiClosure S ∪ matrixZariskiClosure T :=
  subset_antisymm (matrixZariskiClosure_minimal
      (Set.union_subset_union (subset_matrixZariskiClosure S) (subset_matrixZariskiClosure T))
      ((isMatrixZariskiClosed_matrixZariskiClosure S).union
        (isMatrixZariskiClosed_matrixZariskiClosure T)))
    (Set.union_subset (matrixZariskiClosure_mono Set.subset_union_left)
      (matrixZariskiClosure_mono Set.subset_union_right))

/-- Finite sets of matrices are Zariski closed. -/
theorem _root_.Set.Finite.isMatrixZariskiClosed {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Finite) : IsMatrixZariskiClosed S :=
  Set.Finite.induction_on S hS isMatrixZariskiClosed_empty fun {_ _} _ _ ih ↦
    Set.insert_eq _ _ ▸ (isMatrixZariskiClosed_singleton _).union ih

/-- Finite indexed unions of Zariski closed matrix sets are Zariski closed. -/
theorem isMatrixZariskiClosed_biUnion_finset {ι : Type*} (s : Finset ι)
    {f : ι → Set (Matrix (Fin N) (Fin N) ℝ)} (hf : ∀ i ∈ s, IsMatrixZariskiClosed (f i)) :
    IsMatrixZariskiClosed (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Arbitrary intersections of Zariski closed matrix sets are Zariski closed. -/
theorem isMatrixZariskiClosed_sInter {𝒞 : Set (Set (Matrix (Fin N) (Fin N) ℝ))}
    (h𝒞 : ∀ S ∈ 𝒞, IsMatrixZariskiClosed S) : IsMatrixZariskiClosed (⋂₀ 𝒞) :=
  isMatrixZariskiClosed_iff_subset.2 fun _ hA S hS ↦
    (h𝒞 S hS).closure_eq ▸ matrixZariskiClosure_mono (Set.sInter_subset_of_mem hS) hA

/-- Arbitrary indexed intersections of Zariski closed matrix sets are Zariski closed. -/
theorem isMatrixZariskiClosed_iInter {ι : Sort*} {f : ι → Set (Matrix (Fin N) (Fin N) ℝ)}
    (hf : ∀ i, IsMatrixZariskiClosed (f i)) : IsMatrixZariskiClosed (⋂ i, f i) :=
  isMatrixZariskiClosed_sInter <| Set.forall_mem_range.2 hf

/-- Binary intersections of Zariski closed matrix sets are Zariski closed. -/
theorem IsMatrixZariskiClosed.inter {S T : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hS : IsMatrixZariskiClosed S) (hT : IsMatrixZariskiClosed T) :
    IsMatrixZariskiClosed (S ∩ T) := by
  rw [Set.inter_eq_iInter]; exact isMatrixZariskiClosed_iInter fun b ↦ by cases b <;> assumption

/-- The locus where two matrix polynomials agree is Zariski closed. -/
theorem isMatrixZariskiClosed_eq_of_poly (p q : MvPolynomial (Fin N × Fin N) ℝ) :
    IsMatrixZariskiClosed {A : Matrix (Fin N) (Fin N) ℝ | matrixEval A p = matrixEval A q} := by
  have h : {A : Matrix (Fin N) (Fin N) ℝ | matrixEval A p = matrixEval A q} =
      {A | ∀ r ∈ ({p - q} : Set _), matrixEval A r = 0} := by ext; simp [sub_eq_zero]
  rw [h]; exact isMatrixZariskiClosed_setOf_eval_eq_zero _

/-- The locus of matrices with determinant `1` is Zariski closed. -/
theorem isMatrixZariskiClosed_det_eq_one :
    IsMatrixZariskiClosed {A : Matrix (Fin N) (Fin N) ℝ | A.det = 1} := by
  have h : {A : Matrix (Fin N) (Fin N) ℝ | A.det = 1} =
      {A | matrixEval A (Matrix.mvPolynomialX (Fin N) (Fin N) ℝ).det = matrixEval A 1} := by
    ext; simp
  rw [h]; exact isMatrixZariskiClosed_eq_of_poly _ _

/-- Every antitone chain of Zariski closed matrix sets stabilizes, by Noetherianity of
`MvPolynomial (Fin N × Fin N) ℝ`. -/
theorem antitone_isMatrixZariskiClosed_stabilizes (f : ℕ → Set (Matrix (Fin N) (Fin N) ℝ))
    (hf : ∀ k, IsMatrixZariskiClosed (f k)) (hanti : Antitone f) : ∃ n, ∀ m ≥ n, f m = f n := by
  let I : ℕ →o Ideal (MvPolynomial (Fin N × Fin N) ℝ) :=
    ⟨fun k ↦ matrixVanishingIdeal (f k), fun _ _ h ↦ matrixVanishingIdeal_anti_mono (hanti h)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  refine ⟨n, fun m hm ↦ ?_⟩
  rw [← (hf m).closure_eq, ← (hf n).closure_eq, matrixZariskiClosure_eq_zeroLocus,
    matrixZariskiClosure_eq_zeroLocus]
  exact congrArg (fun J : Ideal (MvPolynomial (Fin N × Fin N) ℝ) ↦
    {A : Matrix (Fin N) (Fin N) ℝ | ∀ p ∈ J, matrixEval A p = 0}) (hn m hm).symm

end ZariskiClosure

/-! ## Polynomial Matrix Maps -/

section PolyMatrixMap

/-- A map between matrix spaces is polynomial if every output entry is a polynomial in the input
entries. -/
def IsPolyMatrixMap {M N : ℕ} (f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ P : Fin N → Fin N → MvPolynomial (Fin M × Fin M) ℝ,
    ∀ (A : Matrix (Fin M) (Fin M) ℝ) (i j : Fin N), f A i j = matrixEval A (P i j)

lemma isPolyMatrixMap_def {M N : ℕ} (f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ) :
    IsPolyMatrixMap f =
      (∃ P : Fin N → Fin N → MvPolynomial (Fin M × Fin M) ℝ,
        ∀ (A : Matrix (Fin M) (Fin M) ℝ) (i j : Fin N), f A i j = matrixEval A (P i j)) := rfl

@[simp, grind =] theorem isPolyMatrixMap_iff {M N : ℕ}
    {f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ} :
    IsPolyMatrixMap f ↔
      ∃ P : Fin N → Fin N → MvPolynomial (Fin M × Fin M) ℝ,
        ∀ (A : Matrix (Fin M) (Fin M) ℝ) (i j : Fin N), f A i j = matrixEval A (P i j) :=
  Iff.rfl

/-- The identity matrix map is polynomial. -/
theorem isPolyMatrixMap_id {N : ℕ} :
    IsPolyMatrixMap (id : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) :=
  ⟨fun i j ↦ X (i, j), fun _ _ _ ↦ by simp⟩

/-- Composition of polynomial matrix maps is polynomial. -/
theorem IsPolyMatrixMap.comp {M N K : ℕ}
    {g : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin K) (Fin K) ℝ}
    {f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hg : IsPolyMatrixMap g) (hf : IsPolyMatrixMap f) : IsPolyMatrixMap (g ∘ f) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  refine ⟨fun i j ↦ MvPolynomial.aeval (fun kl ↦ P kl.1 kl.2) (Q i j), fun A i j ↦ ?_⟩
  rw [Function.comp_apply, hQ (f A) i j, matrixEval_def, matrixEval_def,
    MvPolynomial.comp_aeval_apply]
  congr 1; ext ⟨k, l⟩; simp [hP A k l, matrixEval_def]

/-- Every `ℝ`-linear map between matrix spaces is a polynomial matrix map. -/
theorem isPolyMatrixMap_linearMap {M N : ℕ}
    (L : Matrix (Fin M) (Fin M) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) : IsPolyMatrixMap L := by
  refine ⟨fun i j ↦ ∑ p : Fin M × Fin M, C (L (Matrix.single p.1 p.2 1) i j) * X p,
    fun A i j ↦ ?_⟩
  have hA : A = ∑ p : Fin M × Fin M, A p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
    ext k l; rw [Matrix.sum_apply, Finset.sum_eq_single (k, l)]
    · simp
    · intro p _ hp
      simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero]
      right; rw [Matrix.single_apply, ite_eq_right (fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL : L A = ∑ p : Fin M × Fin M, A p.1 p.2 • L (Matrix.single p.1 p.2 1) := by
    conv_lhs => rw [hA]
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul L (A p.1 p.2) _
  rw [hL, Matrix.sum_apply]; simp [mul_comm]

/-- Left multiplication by a fixed matrix is a polynomial matrix map. -/
theorem isPolyMatrixMap_mul_left {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) :
    IsPolyMatrixMap (C * ·) := isPolyMatrixMap_linearMap (LinearMap.mulLeft ℝ C)

/-- Right multiplication by a fixed matrix is a polynomial matrix map. -/
theorem isPolyMatrixMap_mul_right {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) :
    IsPolyMatrixMap (· * C) := isPolyMatrixMap_linearMap (LinearMap.mulRight ℝ C)

/-- Preimages of Zariski closed sets under polynomial matrix maps are Zariski closed. -/
theorem IsPolyMatrixMap.preimage_isClosed {M N : ℕ}
    {f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ} (hf : IsPolyMatrixMap f)
    {T : Set (Matrix (Fin N) (Fin N) ℝ)} (hT : IsMatrixZariskiClosed T) :
    IsMatrixZariskiClosed (f ⁻¹' T) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨I, rfl⟩ := isMatrixZariskiClosed_iff_exists_ideal.1 hT
  let bindP : MvPolynomial (Fin N × Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin M × Fin M) ℝ :=
    MvPolynomial.aeval fun kl : Fin N × Fin N ↦ P kl.1 kl.2
  have hpre : f ⁻¹' {B | ∀ q ∈ I, matrixEval B q = 0} =
      {A | ∀ r ∈ bindP '' (I : Set (MvPolynomial (Fin N × Fin N) ℝ)), matrixEval A r = 0} := by
    ext A; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    have heq : ∀ q, matrixEval (f A) q = matrixEval A (bindP q) := fun q ↦ by
      rw [matrixEval_def, matrixEval_def]
      dsimp only [bindP]
      rw [MvPolynomial.comp_aeval_apply]
      congr 1; ext ⟨k, l⟩; simp [hP A k l, matrixEval_def]
    exact ⟨fun h _ ⟨q, hq, hr⟩ ↦ hr ▸ (heq q).symm.trans (h q hq),
      fun h q hq ↦ (heq q).trans (h _ ⟨q, hq, rfl⟩)⟩
  rw [hpre]; exact isMatrixZariskiClosed_setOf_eval_eq_zero _

/-- Polynomial matrix maps send the Zariski closure of a set into the Zariski closure of its
image. -/
theorem IsPolyMatrixMap.image_matrixZariskiClosure_subset {M N : ℕ}
    {f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ} (hf : IsPolyMatrixMap f)
    (S : Set (Matrix (Fin M) (Fin M) ℝ)) :
    f '' matrixZariskiClosure S ⊆ matrixZariskiClosure (f '' S) := by
  rintro _ ⟨A, hA, rfl⟩
  have hcl := hf.preimage_isClosed (isMatrixZariskiClosed_matrixZariskiClosure (f '' S))
  exact hcl.closure_subset_iff.2
    ((Set.subset_preimage_image f S).trans (Set.preimage_mono (subset_matrixZariskiClosure _))) hA

end PolyMatrixMap

/-! ## Zariski Closure in `GL (Fin N) ℝ` and Polynomial Group Homomorphisms -/

section GLClosure

variable {N : ℕ}

/-- The set of matrices underlying a subgroup `Γ ≤ GL (Fin N) ℝ`. -/
def glMatrixSet (Γ : Subgroup (GL (Fin N) ℝ)) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  ((↑) : GL (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) '' (Γ : Set (GL (Fin N) ℝ))

lemma glMatrixSet_def (Γ : Subgroup (GL (Fin N) ℝ)) :
    glMatrixSet Γ = ((↑) : GL (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) '' (Γ : Set (GL (Fin N) ℝ)) :=
  rfl

@[simp, grind =] theorem mem_glMatrixSet_iff {Γ : Subgroup (GL (Fin N) ℝ)}
    {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ glMatrixSet Γ ↔ ∃ g ∈ Γ, (g : Matrix (Fin N) (Fin N) ℝ) = A := Iff.rfl

theorem coe_mem_glMatrixSet_iff {Γ : Subgroup (GL (Fin N) ℝ)} {g : GL (Fin N) ℝ} :
    (g : Matrix (Fin N) (Fin N) ℝ) ∈ glMatrixSet Γ ↔ g ∈ Γ :=
  ⟨fun ⟨_, hh, hEq⟩ ↦ Units.ext hEq ▸ hh, fun hg ↦ ⟨g, hg, rfl⟩⟩

/-- Subgroup inclusion induces inclusion of underlying matrix sets. -/
theorem glMatrixSet_mono {Γ Δ : Subgroup (GL (Fin N) ℝ)} (h : Γ ≤ Δ) :
    glMatrixSet Γ ⊆ glMatrixSet Δ := Set.image_mono h

/-- The underlying matrix set of any subgroup is nonempty. -/
theorem glMatrixSet_nonempty (Γ : Subgroup (GL (Fin N) ℝ)) : (glMatrixSet Γ).Nonempty :=
  ⟨1, 1, Γ.one_mem, rfl⟩

/-- Left translation by an invertible matrix preserves Zariski closedness. -/
theorem isMatrixZariskiClosed_mul_left_image (g : GL (Fin N) ℝ)
    {S : Set (Matrix (Fin N) (Fin N) ℝ)} (hS : IsMatrixZariskiClosed S) :
    IsMatrixZariskiClosed (((g : Matrix (Fin N) (Fin N) ℝ) * ·) '' S) := by
  have heq : ((g : Matrix (Fin N) (Fin N) ℝ) * ·) '' S =
      (((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * ·) ⁻¹' S := by
    ext A; refine ⟨?_, fun hA ↦ ⟨((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A, hA, ?_⟩⟩
    · rintro ⟨B, hB, rfl⟩; simpa [← Matrix.mul_assoc] using hB
    · simp [← Matrix.mul_assoc]
  rw [heq]; exact (isPolyMatrixMap_mul_left _).preimage_isClosed hS

/-- The Zariski closure of `glMatrixSet Γ` is closed under matrix multiplication. -/
theorem mul_mem_matrixZariskiClosure_glMatrixSet {Γ : Subgroup (GL (Fin N) ℝ)}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ matrixZariskiClosure (glMatrixSet Γ))
    (hB : B ∈ matrixZariskiClosure (glMatrixSet Γ)) :
    A * B ∈ matrixZariskiClosure (glMatrixSet Γ) := by
  have hleft : ∀ γ ∈ Γ, (γ : Matrix (Fin N) (Fin N) ℝ) * B ∈
      matrixZariskiClosure (glMatrixSet Γ) := fun γ hγ ↦ by
    have hmap := isPolyMatrixMap_mul_left (γ : Matrix (Fin N) (Fin N) ℝ)
    refine matrixZariskiClosure_mono ?_ (hmap.image_matrixZariskiClosure_subset _ ⟨B, hB, rfl⟩)
    rintro _ ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩; exact ⟨γ * δ, Γ.mul_mem hγ hδ, rfl⟩
  have hright := (isPolyMatrixMap_mul_right B).image_matrixZariskiClosure_subset (glMatrixSet Γ)
    ⟨A, hA, rfl⟩
  rw [← matrixZariskiClosure_matrixZariskiClosure (glMatrixSet Γ)]
  refine matrixZariskiClosure_mono ?_ hright
  rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; exact hleft γ hγ

/-- For `g ∈ GL (Fin N) ℝ` whose matrix lies in `matrixZariskiClosure (glMatrixSet Γ)`, its
inverse matrix also lies in `matrixZariskiClosure (glMatrixSet Γ)`. -/
theorem inv_mem_matrixZariskiClosure_glMatrixSet {Γ : Subgroup (GL (Fin N) ℝ)} {g : GL (Fin N) ℝ}
    (hg : (g : Matrix (Fin N) (Fin N) ℝ) ∈ matrixZariskiClosure (glMatrixSet Γ)) :
    ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∈ matrixZariskiClosure (glMatrixSet Γ) := by
  let C := matrixZariskiClosure (glMatrixSet Γ)
  let f : ℕ → Set (Matrix (Fin N) (Fin N) ℝ) :=
    fun k ↦ (((g ^ k : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * ·) '' C
  have hf_closed : ∀ k, IsMatrixZariskiClosed (f k) := fun k ↦
    isMatrixZariskiClosed_mul_left_image (g ^ k) (isMatrixZariskiClosed_matrixZariskiClosure _)
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun k _ ⟨A, hA, hEq⟩ ↦
    ⟨(g : Matrix (Fin N) (Fin N) ℝ) * A, mul_mem_matrixZariskiClosure_glMatrixSet hg hA,
      by simpa [pow_succ, Matrix.mul_assoc] using hEq⟩
  obtain ⟨n, hn⟩ := antitone_isMatrixZariskiClosed_stabilizes f hf_closed hf_anti
  obtain ⟨A, hA, hEq⟩ : ((g ^ n : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∈ f (n + 1) := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact ⟨1, subset_matrixZariskiClosure _ ⟨1, Γ.one_mem, rfl⟩, mul_one _⟩
  have hinv : ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = A := by
    have hmul := congrArg ((((g ^ (n + 1))⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * ·) hEq
    have hlhs : (((g ^ (n + 1))⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
        ((g ^ (n + 1) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A = A := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hrhs : (((g ^ (n + 1))⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
        ((g ^ n : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by
      rw [← Units.val_mul, pow_succ, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [← Matrix.mul_assoc, hlhs, hrhs] at hmul
    exact hmul.symm
  exact hinv ▸ hA

/-- The Zariski closure of a subgroup `Γ ≤ GL (Fin N) ℝ` inside `GL (Fin N) ℝ`. -/
noncomputable def zariskiClosureGL (Γ : Subgroup (GL (Fin N) ℝ)) : Subgroup (GL (Fin N) ℝ) where
  carrier :=
    {g : GL (Fin N) ℝ | (g : Matrix (Fin N) (Fin N) ℝ) ∈ matrixZariskiClosure (glMatrixSet Γ)}
  one_mem' := subset_matrixZariskiClosure _ ⟨1, Γ.one_mem, rfl⟩
  mul_mem' ha hb := mul_mem_matrixZariskiClosure_glMatrixSet ha hb
  inv_mem' ha := inv_mem_matrixZariskiClosure_glMatrixSet ha

lemma zariskiClosureGL_def (Γ : Subgroup (GL (Fin N) ℝ)) :
    (zariskiClosureGL Γ : Set (GL (Fin N) ℝ)) =
      {g : GL (Fin N) ℝ | (g : Matrix (Fin N) (Fin N) ℝ) ∈ matrixZariskiClosure (glMatrixSet Γ)} :=
  rfl

@[simp, grind =] theorem mem_zariskiClosureGL_iff {Γ : Subgroup (GL (Fin N) ℝ)}
    {g : GL (Fin N) ℝ} :
    g ∈ zariskiClosureGL Γ ↔
      (g : Matrix (Fin N) (Fin N) ℝ) ∈ matrixZariskiClosure (glMatrixSet Γ) := Iff.rfl

/-- Every subgroup is contained in its Zariski closure in `GL (Fin N) ℝ`. -/
theorem le_zariskiClosureGL (Γ : Subgroup (GL (Fin N) ℝ)) : Γ ≤ zariskiClosureGL Γ :=
  fun _ hγ ↦ subset_matrixZariskiClosure _ ⟨_, hγ, rfl⟩

/-- Zariski closure in `GL (Fin N) ℝ` is monotone. -/
theorem zariskiClosureGL_mono {Γ Δ : Subgroup (GL (Fin N) ℝ)} (h : Γ ≤ Δ) :
    zariskiClosureGL Γ ≤ zariskiClosureGL Δ :=
  fun _ hg ↦ matrixZariskiClosure_mono (glMatrixSet_mono h) hg

@[simp] theorem matrixZariskiClosure_glMatrixSet_zariskiClosureGL (Γ : Subgroup (GL (Fin N) ℝ)) :
    matrixZariskiClosure (glMatrixSet (zariskiClosureGL Γ)) =
      matrixZariskiClosure (glMatrixSet Γ) :=
  subset_antisymm (matrixZariskiClosure_minimal (fun _ ⟨_, hg, hEq⟩ ↦ hEq ▸ hg)
    (isMatrixZariskiClosed_matrixZariskiClosure _))
    (matrixZariskiClosure_mono (glMatrixSet_mono (le_zariskiClosureGL Γ)))

@[simp] theorem zariskiClosureGL_zariskiClosureGL (Γ : Subgroup (GL (Fin N) ℝ)) :
    zariskiClosureGL (zariskiClosureGL Γ) = zariskiClosureGL Γ := by ext; simp

/-- Minimality of `zariskiClosureGL Γ` among Zariski closed subgroups containing `Γ`. -/
theorem zariskiClosureGL_minimal {Γ H : Subgroup (GL (Fin N) ℝ)} (hΓH : Γ ≤ H)
    (hH : zariskiClosureGL H = H) : zariskiClosureGL Γ ≤ H := hH ▸ zariskiClosureGL_mono hΓH

/-- A subgroup whose matrix set is Zariski closed equals its `GL` Zariski closure. -/
theorem zariskiClosureGL_eq_self_of_isClosed {H : Subgroup (GL (Fin N) ℝ)}
    (hH : IsMatrixZariskiClosed (glMatrixSet H)) : zariskiClosureGL H = H := by
  ext g; rw [mem_zariskiClosureGL_iff, hH.closure_eq, coe_mem_glMatrixSet_iff]

/-- A group homomorphism `ρ : G →* GL (Fin r) ℝ` is polynomial if it is given on underlying
matrices by a polynomial matrix map. -/
def IsPolyGroupHom {r : ℕ} {G : Subgroup (GL (Fin N) ℝ)} (ρ : G →* GL (Fin r) ℝ) : Prop :=
  ∃ f : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin r) (Fin r) ℝ, IsPolyMatrixMap f ∧
    ∀ g : G, (ρ g : Matrix (Fin r) (Fin r) ℝ) = f (g.val : Matrix (Fin N) (Fin N) ℝ)

lemma isPolyGroupHom_def {r : ℕ} {G : Subgroup (GL (Fin N) ℝ)} (ρ : G →* GL (Fin r) ℝ) :
    IsPolyGroupHom ρ =
      (∃ f : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin r) (Fin r) ℝ, IsPolyMatrixMap f ∧
        ∀ g : G, (ρ g : Matrix (Fin r) (Fin r) ℝ) = f (g.val : Matrix (Fin N) (Fin N) ℝ)) := rfl

/-- The canonical inclusion `G →* GL (Fin N) ℝ` is polynomial. -/
theorem isPolyGroupHom_subtype (G : Subgroup (GL (Fin N) ℝ)) :
    IsPolyGroupHom G.subtype := ⟨id, isPolyMatrixMap_id, fun _ ↦ rfl⟩

/-- The identity endomorphism of `GL (Fin N) ℝ` restricted from `⊤` is polynomial. -/
theorem isPolyGroupHom_id :
    IsPolyGroupHom ((MonoidHom.id (GL (Fin N) ℝ)).comp (⊤ : Subgroup (GL (Fin N) ℝ)).subtype) :=
  isPolyGroupHom_subtype ⊤

/-- Composition of polynomial group homomorphisms is polynomial. -/
theorem IsPolyGroupHom.comp {r D : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {H : Subgroup (GL (Fin r) ℝ)} {κ : H →* GL (Fin D) ℝ} (hκ : IsPolyGroupHom κ)
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ) (hρH : ∀ g : G, ρ g ∈ H) :
    IsPolyGroupHom (κ.comp (ρ.codRestrict H hρH)) := by
  obtain ⟨f₁, hf₁, h₁⟩ := hρ; obtain ⟨f₂, hf₂, h₂⟩ := hκ
  exact ⟨f₂ ∘ f₁, hf₂.comp hf₁, fun g ↦ by
    change (κ ⟨ρ g, hρH g⟩ : Matrix (Fin D) (Fin D) ℝ) = f₂ (f₁ (g.val : Matrix (Fin N) (Fin N) ℝ))
    rw [h₂ ⟨ρ g, hρH g⟩, h₁ g]⟩

/-- Restricting a polynomial group homomorphism to a subgroup preserves polynomiality. -/
theorem IsPolyGroupHom.restrict {r : ℕ} {H G : Subgroup (GL (Fin N) ℝ)} (hHG : H ≤ G)
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ) :
    IsPolyGroupHom (ρ.comp (Subgroup.inclusion hHG)) := by
  obtain ⟨f, hf, h⟩ := hρ; exact ⟨f, hf, fun g ↦ h ⟨g.val, hHG g.property⟩⟩

/-- Conjugation by a fixed element of `GL (Fin N) ℝ` is polynomial. -/
theorem IsPolyGroupHom.conj (h : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    IsPolyGroupHom
      ((MulEquiv.toMonoidHom (MulAut.conj h : GL (Fin N) ℝ ≃* GL (Fin N) ℝ)).comp G.subtype) :=
  ⟨fun A ↦ (h : Matrix (Fin N) (Fin N) ℝ) * A * ((h⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ),
    (isPolyMatrixMap_mul_right _).comp (isPolyMatrixMap_mul_left _),
    fun _ ↦ by simp [Matrix.mul_assoc]⟩

/-- Preimages of Zariski closed matrix sets under a polynomial homomorphism are Zariski closed. -/
theorem IsPolyGroupHom.preimage_isClosed {r : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ)
    {T : Set (Matrix (Fin r) (Fin r) ℝ)} (hT : IsMatrixZariskiClosed T) :
    ∃ U : Set (Matrix (Fin N) (Fin N) ℝ), IsMatrixZariskiClosed U ∧
      ∀ g : G, ((ρ g : Matrix (Fin r) (Fin r) ℝ) ∈ T ↔ (g.val : Matrix (Fin N) (Fin N) ℝ) ∈ U) := by
  obtain ⟨f, hf, heq⟩ := hρ
  exact ⟨f ⁻¹' T, hf.preimage_isClosed hT, fun g ↦ by rw [heq g, Set.mem_preimage]⟩

/-- A polynomial homomorphism maps `G` into the Zariski closure of `ρ(Γ)` whenever
`Γ ≤ G ≤ zariskiClosureGL Γ`. -/
theorem IsPolyGroupHom.image_matrixZariskiClosure_subset {r : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ) {Γ : Subgroup (GL (Fin N) ℝ)}
    (hΓG : Γ ≤ G) (hGΓ : G ≤ zariskiClosureGL Γ) :
    glMatrixSet ρ.range ⊆ matrixZariskiClosure (glMatrixSet ((Γ.subgroupOf G).map ρ)) := by
  obtain ⟨f, hf, heq⟩ := hρ; rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  have him := hf.image_matrixZariskiClosure_subset (glMatrixSet Γ) ⟨g.val, hGΓ g.property, rfl⟩
  rw [← heq g] at him; refine matrixZariskiClosure_mono ?_ him
  rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  exact ⟨ρ ⟨γ, hΓG hγ⟩, ⟨⟨γ, hΓG hγ⟩, hγ, rfl⟩, heq ⟨γ, hΓG hγ⟩⟩

end GLClosure

/-! ## Zariski Connectedness, Finite-Index Rigidity, and Infiniteness -/

section Connected

variable {N : ℕ}

/-- A set of real `N × N` matrices is Zariski connected if it is nonempty and cannot be covered
by two Zariski closed sets that are disjoint on it. -/
def IsZariskiConnected (S : Set (Matrix (Fin N) (Fin N) ℝ)) : Prop :=
  S.Nonempty ∧ ∀ U V : Set (Matrix (Fin N) (Fin N) ℝ),
    IsMatrixZariskiClosed U → IsMatrixZariskiClosed V →
    S ⊆ U ∪ V → Disjoint (S ∩ U) (S ∩ V) → S ⊆ U ∨ S ⊆ V

lemma isZariskiConnected_def (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    IsZariskiConnected S =
      (S.Nonempty ∧ ∀ U V : Set (Matrix (Fin N) (Fin N) ℝ),
        IsMatrixZariskiClosed U → IsMatrixZariskiClosed V →
        S ⊆ U ∪ V → Disjoint (S ∩ U) (S ∩ V) → S ⊆ U ∨ S ⊆ V) := rfl

/-- Polynomial images of Zariski connected matrix sets are Zariski connected. -/
theorem IsPolyMatrixMap.isZariskiConnected_image {M : ℕ}
    {f : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin N) (Fin N) ℝ} (hf : IsPolyMatrixMap f)
    {S : Set (Matrix (Fin M) (Fin M) ℝ)} (hS : IsZariskiConnected S) :
    IsZariskiConnected (f '' S) := by
  refine ⟨hS.1.image f, fun U V hU hV hsub hdisj ↦ ?_⟩
  have h1 : S ⊆ (f ⁻¹' U) ∪ (f ⁻¹' V) := fun A hA ↦ hsub ⟨A, hA, rfl⟩
  have h2 : Disjoint (S ∩ (f ⁻¹' U)) (S ∩ (f ⁻¹' V)) := Set.disjoint_left.2 fun A ⟨hAS, hAU⟩
    ⟨_, hAV⟩ ↦ Set.disjoint_left.1 hdisj ⟨⟨A, hAS, rfl⟩, hAU⟩ ⟨⟨A, hAS, rfl⟩, hAV⟩
  exact (hS.2 _ _ (hf.preimage_isClosed hU) (hf.preimage_isClosed hV) h1 h2).imp
    Set.image_subset_iff.2 Set.image_subset_iff.2

/-- Zariski connectedness passes to any intermediate superset contained in the Zariski closure. -/
theorem IsZariskiConnected.of_subset_closure {S T : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hS : IsZariskiConnected S) (hST : S ⊆ T) (hTcl : T ⊆ matrixZariskiClosure S) :
    IsZariskiConnected T := by
  refine ⟨hS.1.mono hST, fun U V hU hV hsub hdisj ↦ ?_⟩
  have h2 : Disjoint (S ∩ U) (S ∩ V) :=
    hdisj.mono (Set.inter_subset_inter_left U hST) (Set.inter_subset_inter_left V hST)
  exact (hS.2 U V hU hV (hST.trans hsub) h2).imp
    (fun h ↦ hTcl.trans (matrixZariskiClosure_minimal h hU))
    (fun h ↦ hTcl.trans (matrixZariskiClosure_minimal h hV))

/-- If `G` is Zariski connected and `Γ ≤ G ≤ zariskiClosureGL Γ`, then the Zariski closure of the
image of `Γ` under a polynomial homomorphism `ρ : G →* GL (Fin r) ℝ` is Zariski connected. -/
theorem isZariskiConnected_zariskiClosure_image_of_isPolyGroupHom {r : ℕ}
    {G Γ : Subgroup (GL (Fin N) ℝ)} (hGc : IsZariskiConnected (glMatrixSet G))
    (hΓG : Γ ≤ G) (hGΓ : G ≤ zariskiClosureGL Γ)
    {ρ : G →* GL (Fin r) ℝ} (hρ : IsPolyGroupHom ρ) :
    IsZariskiConnected (glMatrixSet (zariskiClosureGL ((Γ.subgroupOf G).map ρ))) := by
  have him_sub := hρ.image_matrixZariskiClosure_subset hΓG hGΓ
  obtain ⟨f, hf, heq⟩ := hρ
  have him : glMatrixSet ρ.range = f '' glMatrixSet G := by
    ext A; simp only [mem_glMatrixSet_iff, MonoidHom.mem_range, Set.mem_image]
    exact ⟨fun ⟨_, ⟨g, rfl⟩, hA⟩ ↦ ⟨g.val, ⟨g.val, g.property, rfl⟩, hA ▸ (heq g).symm⟩,
      fun ⟨_, ⟨g, hg, rfl⟩, hA⟩ ↦ ⟨ρ ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, hA ▸ heq ⟨g, hg⟩⟩⟩
  refine (him ▸ hf.isZariskiConnected_image hGc).of_subset_closure ?_ ?_
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨ρ g, him_sub ⟨ρ g, ⟨g, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨h, hh, rfl⟩
    refine matrixZariskiClosure_mono (glMatrixSet_mono ?_) hh
    rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩

private lemma glMatrixSet_subset_iUnion_coset {H G : Subgroup (GL (Fin N) ℝ)} :
    glMatrixSet G ⊆ ⋃ c : G ⧸ H.subgroupOf G,
      (((Quotient.out c : G).val : Matrix (Fin N) (Fin N) ℝ) * ·) ''
        matrixZariskiClosure (glMatrixSet H) := by
  classical
  rintro _ ⟨g, hgG, rfl⟩
  let c : G ⧸ H.subgroupOf G := QuotientGroup.mk ⟨g, hgG⟩
  refine Set.mem_iUnion.2 ⟨c, ?_⟩
  have hq : QuotientGroup.mk (s := H.subgroupOf G) (Quotient.out c) =
      QuotientGroup.mk ⟨g, hgG⟩ := QuotientGroup.out_eq' c
  rw [QuotientGroup.eq] at hq
  exact ⟨((((Quotient.out c : G)⁻¹ * ⟨g, hgG⟩ : G).val : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ),
    subset_matrixZariskiClosure _ ⟨_, hq, rfl⟩, by simp [← Matrix.mul_assoc]⟩

/-- Any Zariski closed finite-index subgroup of a Zariski connected subgroup of `GL (Fin N) ℝ`
equals the whole group. -/
theorem eq_of_isZariskiConnected_of_relIndex_ne_zero {H G : Subgroup (GL (Fin N) ℝ)}
    (hHG : H ≤ G) (hfin : H.relIndex G ≠ 0) (hHc : zariskiClosureGL H = H)
    (hGc : IsZariskiConnected (glMatrixSet G)) : H = G := by
  classical
  have : (H.subgroupOf G).FiniteIndex := ⟨hfin⟩
  let _ : Finite (G ⧸ H.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H.subgroupOf G) := Fintype.ofFinite _
  let q1 : G ⧸ H.subgroupOf G := QuotientGroup.mk 1
  let C := matrixZariskiClosure (glMatrixSet H)
  let rep : (G ⧸ H.subgroupOf G) → G := Quotient.out
  let cosetSet (c : G ⧸ H.subgroupOf G) : Set (Matrix (Fin N) (Fin N) ℝ) :=
    (((rep c).val : Matrix (Fin N) (Fin N) ℝ) * ·) '' C
  let V := ⋃ c ∈ Finset.univ.filter (· ≠ q1), cosetSet c
  have hC : IsMatrixZariskiClosed C := isMatrixZariskiClosed_matrixZariskiClosure _
  have hV : IsMatrixZariskiClosed V :=
    isMatrixZariskiClosed_biUnion_finset _ fun c _ ↦ isMatrixZariskiClosed_mul_left_image _ hC
  have hcoset_mem : ∀ (c : G ⧸ H.subgroupOf G) (g : GL (Fin N) ℝ),
      (g : Matrix (Fin N) (Fin N) ℝ) ∈ cosetSet c → ((rep c).val⁻¹ * g) ∈ H := by
    intro c g ⟨B, hB, hEq⟩
    have hmul : (((rep c).val⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
        (g : Matrix (Fin N) (Fin N) ℝ) = B := by
      rw [← hEq, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [← hHc, mem_zariskiClosureGL_iff, Units.val_mul]; exact hmul ▸ hB
  have hrep_eq_q1 : ∀ c : G ⧸ H.subgroupOf G, (rep c).val ∈ H → c = q1 := fun c hrepH ↦ by
    refine (QuotientGroup.out_eq' c).symm.trans (QuotientGroup.eq.2 ?_)
    change ((rep c)⁻¹ * 1).val ∈ H; simpa using H.inv_mem hrepH
  have hcover : glMatrixSet G ⊆ C ∪ V := by
    rintro _ ⟨g, hgG, rfl⟩
    let c : G ⧸ H.subgroupOf G := QuotientGroup.mk ⟨g, hgG⟩
    by_cases hc1 : c = q1
    · left
      dsimp only [c, q1] at hc1
      have hmem : ((⟨g, hgG⟩ : G)⁻¹ * 1) ∈ H.subgroupOf G := QuotientGroup.eq.1 hc1
      have hgH : g ∈ H := by
        simpa [Subgroup.mem_subgroupOf] using
          H.inv_mem (by simpa [Subgroup.mem_subgroupOf] using hmem)
      exact subset_matrixZariskiClosure _ ⟨g, hgH, rfl⟩
    · refine Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc1⟩) ?_)
      have hq : QuotientGroup.mk (s := H.subgroupOf G) (rep c) = QuotientGroup.mk ⟨g, hgG⟩ :=
        QuotientGroup.out_eq' c
      rw [QuotientGroup.eq] at hq
      exact ⟨((((rep c)⁻¹ * ⟨g, hgG⟩ : G).val : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ),
        subset_matrixZariskiClosure _ ⟨_, hq, rfl⟩, by simp [← Matrix.mul_assoc]⟩
  have hdisj : Disjoint (glMatrixSet G ∩ C) (glMatrixSet G ∩ V) := by
    refine Set.disjoint_left.2 fun A ⟨⟨g, _, hAg⟩, hAC⟩ ⟨_, hAV⟩ ↦ ?_
    subst hAg; have hgH : g ∈ H := hHc ▸ mem_zariskiClosureGL_iff.2 hAC
    obtain ⟨c, hc, hcA⟩ := Set.mem_iUnion₂.1 hAV
    have hrepH : (rep c).val ∈ H := by
      simpa [mul_assoc] using H.inv_mem (H.mul_mem (hcoset_mem c g hcA) (H.inv_mem hgH))
    exact (Finset.mem_filter.1 hc).2 (hrep_eq_q1 c hrepH)
  rcases hGc.2 C V hC hV hcover hdisj with hGU | hGV
  · exact le_antisymm hHG fun g hgG ↦ hHc ▸ mem_zariskiClosureGL_iff.2 (hGU ⟨g, hgG, rfl⟩)
  · exfalso; obtain ⟨c, hc, hc1V⟩ := Set.mem_iUnion₂.1 (hGV ⟨1, G.one_mem, rfl⟩)
    have hrepH : (rep c).val ∈ H := by simpa using H.inv_mem (hcoset_mem c 1 hc1V)
    exact (Finset.mem_filter.1 hc).2 (hrep_eq_q1 c hrepH)

/-- Passing to the Zariski closure preserves finiteness of relative index. -/
theorem relIndex_zariskiClosureGL_ne_zero {Γ₀ Γ : Subgroup (GL (Fin N) ℝ)}
    (hfin : Γ₀.relIndex Γ ≠ 0) :
    (zariskiClosureGL Γ₀).relIndex (zariskiClosureGL Γ) ≠ 0 := by
  classical
  have : (Γ₀.subgroupOf Γ).FiniteIndex := ⟨hfin⟩
  let _ : Finite (Γ ⧸ Γ₀.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ Γ₀.subgroupOf Γ) := Fintype.ofFinite _
  let H := zariskiClosureGL Γ₀; let G := zariskiClosureGL Γ
  let rep : (Γ ⧸ Γ₀.subgroupOf Γ) → Γ := Quotient.out
  let cosetSet (c : Γ ⧸ Γ₀.subgroupOf Γ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
    (((rep c).val : Matrix (Fin N) (Fin N) ℝ) * ·) '' matrixZariskiClosure (glMatrixSet Γ₀)
  have hunionClosed : IsMatrixZariskiClosed (⋃ c : Γ ⧸ Γ₀.subgroupOf Γ, cosetSet c) := by
    simpa using isMatrixZariskiClosed_biUnion_finset Finset.univ
      fun c _ ↦ isMatrixZariskiClosed_mul_left_image _
        (isMatrixZariskiClosed_matrixZariskiClosure _)
  have hcoverG : matrixZariskiClosure (glMatrixSet Γ) ⊆ ⋃ c : Γ ⧸ Γ₀.subgroupOf Γ, cosetSet c :=
    matrixZariskiClosure_minimal glMatrixSet_subset_iUnion_coset hunionClosed
  let incl : Γ →* G := Subgroup.inclusion (le_zariskiClosureGL Γ)
  let ψ : (Γ ⧸ Γ₀.subgroupOf Γ) → (G ⧸ H.subgroupOf G) :=
    Quotient.lift (fun γ ↦ QuotientGroup.mk (incl γ)) fun γ₁ γ₂ hrel ↦ by
      refine QuotientGroup.eq.2 ?_
      have hrel' : (γ₁⁻¹ * γ₂).val ∈ Γ₀ :=
        (QuotientGroup.leftRel_apply (s := Γ₀.subgroupOf Γ)).1 hrel
      exact le_zariskiClosureGL Γ₀ hrel'
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    let g : G := Quotient.out q
    obtain ⟨c, B, hB, hEq⟩ := Set.mem_iUnion.1 (hcoverG g.property)
    have hmem : ((rep c).val⁻¹ * g.val) ∈ H := by
      rw [mem_zariskiClosureGL_iff, Units.val_mul]
      have hmul : (((rep c).val⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
          (g.val : Matrix (Fin N) (Fin N) ℝ) = B := by
        rw [← hEq, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact hmul ▸ hB
    refine ⟨c, ?_⟩
    calc ψ c = ψ (QuotientGroup.mk (rep c)) := congrArg ψ (QuotientGroup.out_eq' c).symm
      _ = QuotientGroup.mk (incl (rep c)) := rfl
      _ = QuotientGroup.mk g := QuotientGroup.eq.2 hmem
      _ = q := QuotientGroup.out_eq' q
  have : Finite (G ⧸ H.subgroupOf G) := Finite.of_surjective ψ hψ_surj
  exact Subgroup.index_ne_zero_of_finite (H := H.subgroupOf G)

/-- A finite-index subgroup of `Γ` has the same Zariski closure as `Γ` whenever `zariskiClosureGL Γ`
is Zariski connected. -/
theorem zariskiClosureGL_eq_of_isZariskiConnected_of_relIndex_ne_zero
    {Γ₀ Γ : Subgroup (GL (Fin N) ℝ)} (hle : Γ₀ ≤ Γ) (hfin : Γ₀.relIndex Γ ≠ 0)
    (hc : IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ))) :
    zariskiClosureGL Γ₀ = zariskiClosureGL Γ :=
  eq_of_isZariskiConnected_of_relIndex_ne_zero (zariskiClosureGL_mono hle)
    (relIndex_zariskiClosureGL_ne_zero hfin) (zariskiClosureGL_zariskiClosureGL Γ₀) hc

/-- Every nontrivial subgroup of `GL (Fin N) ℝ` whose Zariski closure is Zariski connected is
infinite. -/
theorem infinite_of_nontrivial_of_isZariskiConnected_zariskiClosure
    {Γ : Subgroup (GL (Fin N) ℝ)} (hnt : Nontrivial Γ)
    (hc : IsZariskiConnected (glMatrixSet (zariskiClosureGL Γ))) : Infinite Γ := by
  by_contra hfin
  have hset_fin : (glMatrixSet Γ).Finite :=
    (Set.finite_coe_iff.1 (not_infinite_iff_finite.1 hfin)).image _
  rw [zariskiClosureGL_eq_self_of_isClosed hset_fin.isMatrixZariskiClosed] at hc
  obtain ⟨⟨γ, hγ⟩, hne⟩ := exists_ne (1 : Γ)
  have hcov : glMatrixSet Γ ⊆ {1} ∪ (glMatrixSet Γ \ {1}) := fun A hA ↦
    (eq_or_ne A 1).imp id fun hne1 ↦ ⟨hA, hne1⟩
  have hdisj : Disjoint (glMatrixSet Γ ∩ {1}) (glMatrixSet Γ ∩ (glMatrixSet Γ \ {1})) :=
    Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, _, h2⟩ ↦ h2 h1
  rcases hc.2 {1} (glMatrixSet Γ \ {1}) (isMatrixZariskiClosed_singleton 1)
      (hset_fin.sdiff.isMatrixZariskiClosed) hcov hdisj with hGU | hGV
  · exact hne (Subtype.ext (Units.ext (hGU ⟨γ, hγ, rfl⟩)))
  · exact (hGV ⟨1, Γ.one_mem, rfl⟩).2 rfl

end Connected

end RealMatrix
