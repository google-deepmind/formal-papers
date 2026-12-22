module

public import PaperLib.RingTheory.HarrisonCenter.Projection

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Direct Sum Decompositions and Harrison's Idempotent Correspondence

Building on `PaperLib.RingTheory.HarrisonCenter.Projection`, this module defines direct sum
decompositions, decomposability, indecomposability, and diagonalizability for homogeneous forms
`f ∈ k[X_σ]_d`, and proves Harrison's idempotent correspondence:

1. **Decomposition predicates**:
   `MvPolynomial.IsDirectSumDecomp` (`A`-indexed direct sum decompositions),
   `MvPolynomial.IsUnorderedDirectSumDecomp` (unordered `Finset` decompositions),
   `MvPolynomial.IsDecomposableForm`, `MvPolynomial.IsIndecomposableForm`, and
   `MvPolynomial.IsDiagonalizableForm`, together with `_def` and `_iff` lemmas.
2. **Idempotent--direct-sum dictionary**:
   - `MvPolynomial.linearSubst_projDiagMatrix_mem_harrisonCenter`: coordinate projections of a
     direct sum belong to `Z(f)`.
   - `MvPolynomial.exists_completeOrthogonalIdempotents_of_isDirectSumDecomp` and
     `MvPolynomial.exists_gl_partition_of_completeOrthogonalIdempotents`: passing between direct
     sum decompositions `(g, P, s)` and `CompleteOrthogonalIdempotents` families in `Z(f)`.
   - `MvPolynomial.directSumDecomp_idempotent_unique`: uniqueness of the central idempotent
     projecting onto a summand of a nondegenerate form.
   - `MvPolynomial.directSumDecompEquivCompleteOrthogonalIdempotents`: bijection between complete
     families of nonzero orthogonal idempotents in `Z(f)` and `A`-indexed direct sum decompositions
     of `f`.
   - `MvPolynomial.unorderedDirectSumDecompEquivIdempotentFinset`: bijection between finite sets of
     nonzero pairwise orthogonal idempotents summing to `1` in `Z(f)` and unordered direct sum
     decompositions of `f`.

## Main declarations

- `MvPolynomial.IsDirectSumDecomp`, `MvPolynomial.isDirectSumDecomp_def`,
  `MvPolynomial.isDirectSumDecomp_iff`
- `MvPolynomial.IsUnorderedDirectSumDecomp`, `MvPolynomial.isUnorderedDirectSumDecomp_def`,
  `MvPolynomial.isUnorderedDirectSumDecomp_iff`
- `MvPolynomial.IsDecomposableForm`, `MvPolynomial.isDecomposableForm_def`,
  `MvPolynomial.isDecomposableForm_iff`
- `MvPolynomial.IsIndecomposableForm`, `MvPolynomial.isIndecomposableForm_def`,
  `MvPolynomial.isIndecomposableForm_iff`,
  `MvPolynomial.isIndecomposableForm_iff_not_isDecomposableForm`
- `MvPolynomial.IsDiagonalizableForm`, `MvPolynomial.isDiagonalizableForm_def`,
  `MvPolynomial.isDiagonalizableForm_iff`
- `MvPolynomial.linearSubst_projDiagMatrix_mem_harrisonCenter`,
  `MvPolynomial.exists_completeOrthogonalIdempotents_of_isDirectSumDecomp`,
  `MvPolynomial.exists_gl_partition_of_completeOrthogonalIdempotents`,
  `MvPolynomial.directSumDecomp_idempotent_unique`,
  `MvPolynomial.directSumDecompEquivCompleteOrthogonalIdempotents`,
  `MvPolynomial.coe_directSumDecompEquivCompleteOrthogonalIdempotents_apply`,
  `MvPolynomial.unorderedDirectSumDecompEquivIdempotentFinset`,
  `MvPolynomial.coe_unorderedDirectSumDecompEquivIdempotentFinset_apply`

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace MvPolynomial

open HarrisonCenter

/-! ### 1. Direct Sum Decompositions, Indecomposability, and Diagonalizability -/

section DecompDefs

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- An `A`-indexed tuple `g : A → MvPolynomial σ k` is a **direct sum decomposition** of `f` of
degree `d` if each `g a` is a nonzero degree-`d` homogeneous polynomial summing to `f`, and after
some invertible linear change of variables `P ∈ GL(σ, k)` the forms `linearSubst P.val (g a)` lie
in pairwise disjoint variable subsets `s a` partitioning `σ`. -/
@[expose] def IsDirectSumDecomp {A : Type*} [Fintype A] (d : ℕ) (f : MvPolynomial σ k)
    (g : A → MvPolynomial σ k) : Prop :=
  (∀ a, g a ≠ 0) ∧ (∀ a, (g a).IsHomogeneous d) ∧ ∑ a, g a = f ∧
    ∃ (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ),
      Pairwise (fun a b ↦ Disjoint (s a) (s b)) ∧
      Finset.univ.biUnion s = Finset.univ ∧
      ∀ a, (linearSubst P.val (g a)).vars ⊆ s a

/-- Definitional expansion of `MvPolynomial.IsDirectSumDecomp`. -/
theorem isDirectSumDecomp_def {A : Type*} [Fintype A] (d : ℕ) (f : MvPolynomial σ k)
    (g : A → MvPolynomial σ k) :
    f.IsDirectSumDecomp d g =
      ((∀ a, g a ≠ 0) ∧ (∀ a, (g a).IsHomogeneous d) ∧ ∑ a, g a = f ∧
        ∃ (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ),
          Pairwise (fun a b ↦ Disjoint (s a) (s b)) ∧
          Finset.univ.biUnion s = Finset.univ ∧
          ∀ a, (linearSubst P.val (g a)).vars ⊆ s a) := rfl

/-- Characterization of `MvPolynomial.IsDirectSumDecomp`. -/
theorem isDirectSumDecomp_iff {A : Type*} [Fintype A] {d : ℕ} {f : MvPolynomial σ k}
    {g : A → MvPolynomial σ k} :
    f.IsDirectSumDecomp d g ↔
      (∀ a, g a ≠ 0) ∧ (∀ a, (g a).IsHomogeneous d) ∧ ∑ a, g a = f ∧
        ∃ (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ),
          Pairwise (fun a b ↦ Disjoint (s a) (s b)) ∧
          Finset.univ.biUnion s = Finset.univ ∧
          ∀ a, (linearSubst P.val (g a)).vars ⊆ s a := Iff.rfl

/-- A finite subset `D : Finset (MvPolynomial σ k)` is an **unordered direct sum decomposition** of
`f` of degree `d` if the tautological `D`-indexed family `Subtype.val` is an `IsDirectSumDecomp`
of `f`. -/
@[expose] def IsUnorderedDirectSumDecomp (d : ℕ) (f : MvPolynomial σ k)
    (D : Finset (MvPolynomial σ k)) : Prop :=
  f.IsDirectSumDecomp d (fun g : D ↦ (g : MvPolynomial σ k))

/-- Definitional expansion of `MvPolynomial.IsUnorderedDirectSumDecomp`. -/
theorem isUnorderedDirectSumDecomp_def (d : ℕ) (f : MvPolynomial σ k)
    (D : Finset (MvPolynomial σ k)) :
    f.IsUnorderedDirectSumDecomp d D =
      f.IsDirectSumDecomp d (fun g : D ↦ (g : MvPolynomial σ k)) := rfl

/-- Characterization of `MvPolynomial.IsUnorderedDirectSumDecomp`. -/
theorem isUnorderedDirectSumDecomp_iff {d : ℕ} {f : MvPolynomial σ k}
    {D : Finset (MvPolynomial σ k)} :
    f.IsUnorderedDirectSumDecomp d D ↔
      f.IsDirectSumDecomp d (fun g : D ↦ (g : MvPolynomial σ k)) := Iff.rfl

/-- A polynomial `f` is **decomposable** in degree `d` if it admits a direct sum decomposition into
two nonzero degree-`d` summands. -/
@[expose] def IsDecomposableForm (d : ℕ) (f : MvPolynomial σ k) : Prop :=
  ∃ g : Fin 2 → MvPolynomial σ k, f.IsDirectSumDecomp d g

/-- Definitional expansion of `MvPolynomial.IsDecomposableForm`. -/
theorem isDecomposableForm_def (d : ℕ) (f : MvPolynomial σ k) :
    f.IsDecomposableForm d = ∃ g : Fin 2 → MvPolynomial σ k, f.IsDirectSumDecomp d g := rfl

/-- Characterization of `MvPolynomial.IsDecomposableForm`. -/
theorem isDecomposableForm_iff {d : ℕ} {f : MvPolynomial σ k} :
    f.IsDecomposableForm d ↔ ∃ g : Fin 2 → MvPolynomial σ k, f.IsDirectSumDecomp d g := Iff.rfl

/-- A polynomial `f` is **indecomposable** of degree `d` if `f ≠ 0`, `f.IsHomogeneous d`, and `f`
is not decomposable (`¬ f.IsDecomposableForm d`). -/
@[expose] def IsIndecomposableForm (d : ℕ) (f : MvPolynomial σ k) : Prop :=
  f ≠ 0 ∧ f.IsHomogeneous d ∧ ¬ f.IsDecomposableForm d

/-- Definitional expansion of `MvPolynomial.IsIndecomposableForm`. -/
theorem isIndecomposableForm_def (d : ℕ) (f : MvPolynomial σ k) :
    f.IsIndecomposableForm d = (f ≠ 0 ∧ f.IsHomogeneous d ∧ ¬ f.IsDecomposableForm d) := rfl

/-- Characterization of `MvPolynomial.IsIndecomposableForm`. -/
theorem isIndecomposableForm_iff {d : ℕ} {f : MvPolynomial σ k} :
    f.IsIndecomposableForm d ↔ f ≠ 0 ∧ f.IsHomogeneous d ∧ ¬ f.IsDecomposableForm d := Iff.rfl

/-- An equivalence emphasizing negation of decomposability on nonzero homogeneous forms. -/
theorem isIndecomposableForm_iff_not_isDecomposableForm {d : ℕ} {f : MvPolynomial σ k}
    (hf0 : f ≠ 0) (hf : f.IsHomogeneous d) :
    f.IsIndecomposableForm d ↔ ¬ f.IsDecomposableForm d :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hf0, hf, h⟩⟩

/-- A polynomial `f` is **diagonalizable** of degree `d` over `k` if some invertible linear
change of variables `P ∈ GL(σ, k)` carries `f` to a diagonal power sum `∑ i, C (c i) * X i ^ d`. -/
@[expose] def IsDiagonalizableForm (d : ℕ) (f : MvPolynomial σ k) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup σ k) (c : σ → k),
    linearSubst P.val f = ∑ i : σ, C (c i) * X i ^ d

/-- Definitional expansion of `MvPolynomial.IsDiagonalizableForm`. -/
theorem isDiagonalizableForm_def (d : ℕ) (f : MvPolynomial σ k) :
    f.IsDiagonalizableForm d =
      ∃ (P : Matrix.GeneralLinearGroup σ k) (c : σ → k),
        linearSubst P.val f = ∑ i : σ, C (c i) * X i ^ d := rfl

/-- Characterization of `MvPolynomial.IsDiagonalizableForm`. -/
theorem isDiagonalizableForm_iff {d : ℕ} {f : MvPolynomial σ k} :
    f.IsDiagonalizableForm d ↔
      ∃ (P : Matrix.GeneralLinearGroup σ k) (c : σ → k),
        linearSubst P.val f = ∑ i : σ, C (c i) * X i ^ d := Iff.rfl

end DecompDefs

/-! ### 2. Idempotent--Direct-Sum Correspondence -/

section IdempotentCorrespondence

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- When `f = ∑ a, g a` has summands supported on pairwise disjoint variable sets `s a`, each
coordinate projection `projDiagMatrix k (s a)` lies in the Harrison center `Z(f)`. -/
theorem linearSubst_projDiagMatrix_mem_harrisonCenter {A : Type*} [Fintype A] {d : ℕ}
    (hd : 3 ≤ d) (hu : IsUnit (d.factorial : k)) {f : MvPolynomial σ k}
    {g : A → MvPolynomial σ k} (s : A → Finset σ)
    (hdisj : Pairwise (fun a b ↦ Disjoint (s a) (s b)))
    (hvars : ∀ a, (g a).vars ⊆ s a) (hf_sum : ∑ a : A, g a = f) (hf : f.IsHomogeneous d)
    (a : A) : projDiagMatrix k (s a) ∈ harrisonCenter hd hu hf := by
  rw [mem_harrisonCenter_iff]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, projDiagMatrix_transpose, ← hf_sum]
  have hlhs :
      (∑ x : σ, TauCeti.hessian pderiv (∑ t : A, g t) i x *
          ((projDiagMatrix k (s a)).map C) x j) =
        if j ∈ s a then TauCeti.hessian pderiv (∑ t : A, g t) i j else 0 := by
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.map_apply, projDiagMatrix_apply, ↓reduceIte]
      split_ifs <;> simp
    · intro x _ hxj
      simp [projDiagMatrix_apply, hxj]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hrhs :
      (∑ x : σ, ((projDiagMatrix k (s a)).map C) i x *
          TauCeti.hessian pderiv (∑ t : A, g t) x j) =
        if i ∈ s a then TauCeti.hessian pderiv (∑ t : A, g t) i j else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.map_apply, projDiagMatrix_apply, ↓reduceIte]
      split_ifs <;> simp
    · intro x _ hxi
      simp [projDiagMatrix_apply, hxi.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rw [hlhs, hrhs]
  by_cases hi : i ∈ s a <;> by_cases hj : j ∈ s a
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]
    symm
    have heq0 : ∀ t : A, pderiv i (pderiv j (g t)) = 0 := fun t ↦ by
      by_cases hta : t = a
      · subst hta
        exact congrArg (pderiv i)
          (pderiv_eq_zero_of_notMem_vars fun hmem ↦ hj (hvars t hmem)) |>.trans (map_zero _)
      · have hni : i ∉ s t := fun hmem ↦ Finset.disjoint_left.mp (hdisj hta) hmem hi
        rw [pderiv_comm]
        exact congrArg (pderiv j)
          (pderiv_eq_zero_of_notMem_vars fun hmem ↦ hni (hvars t hmem)) |>.trans (map_zero _)
    rw [TauCeti.hessian_apply, map_sum, map_sum]
    exact Finset.sum_eq_zero fun t _ ↦ heq0 t
  · simp only [hi, hj, ↓reduceIte]
    have heq0 : ∀ t : A, pderiv i (pderiv j (g t)) = 0 := fun t ↦ by
      by_cases hta : t = a
      · subst hta
        rw [pderiv_comm]
        exact congrArg (pderiv j)
          (pderiv_eq_zero_of_notMem_vars fun hmem ↦ hi (hvars t hmem)) |>.trans (map_zero _)
      · have hnj : j ∉ s t := fun hmem ↦ Finset.disjoint_left.mp (hdisj hta) hmem hj
        exact congrArg (pderiv i)
          (pderiv_eq_zero_of_notMem_vars fun hmem ↦ hnj (hvars t hmem)) |>.trans (map_zero _)
    rw [TauCeti.hessian_apply, map_sum, map_sum]
    exact Finset.sum_eq_zero fun t _ ↦ heq0 t
  · simp [hi, hj]

/-- Every `A`-indexed direct sum decomposition `g` of `f` induces a complete family of nonzero
orthogonal idempotents `e : A → Z(f)` such that `linearSubst (e a).val f = g a`. -/
theorem exists_completeOrthogonalIdempotents_of_isDirectSumDecomp {A : Type*} [Fintype A]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) {g : A → MvPolynomial σ k} (hg : f.IsDirectSumDecomp d g) :
    ∃ e : A → harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf,
      CompleteOrthogonalIdempotents e ∧ (∀ a, e a ≠ 0) ∧
        (∀ a, linearSubst (e a).val f = g a) := by
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  rcases hg with ⟨hg_ne, hg_hom, hg_sum, P, s, hdisj, huniv, hvars⟩
  let f' : MvPolynomial σ k := linearSubst P.val f
  let g' : A → MvPolynomial σ k := fun a ↦ linearSubst P.val (g a)
  have hf'_eq : ∑ a : A, g' a = f' := by
    simp only [g', f', ← map_sum, hg_sum]
  have hf'_hom : f'.IsHomogeneous d := hf.linearSubst P.val
  have hmem_J : ∀ a : A, projDiagMatrix k (s a) ∈ harrisonCenter hd hu hf'_hom := fun a ↦
    linearSubst_projDiagMatrix_mem_harrisonCenter hd hu s hdisj hvars hf'_eq hf'_hom a
  let eqv := harrisonCenterLinearSubstGLEquiv hd hu P hf
  let J : A → harrisonCenter hd hu hf'_hom := fun a ↦ ⟨projDiagMatrix k (s a), hmem_J a⟩
  have hJ_comp : CompleteOrthogonalIdempotents J := by
    refine ⟨⟨fun a ↦ Subtype.ext (projDiagMatrix_isIdempotentElem (s a)),
      fun {_ _} hab ↦ Subtype.ext (projDiagMatrix_mul_of_disjoint (hdisj hab))⟩, ?_⟩
    exact Subtype.ext <| by
      change (harrisonCenter hd hu hf'_hom).val (∑ i, J i) = (harrisonCenter hd hu hf'_hom).val 1
      rw [map_sum, map_one]
      exact sum_projDiagMatrix_eq_one (R := k) hdisj huniv
  let e : A → harrisonCenter hd hu hf := fun a ↦ eqv.symm (J a)
  have he_comp : CompleteOrthogonalIdempotents e := hJ_comp.map eqv.symm.toRingHom
  have he_sub : ∀ a : A, linearSubst (e a).val f = g a := by
    intro a
    have hJ_sub : linearSubst (J a).val f' = g' a := by
      calc linearSubst (J a).val f'
          = linearSubst (J a).val (∑ b : A, g' b) := congrArg (linearSubst (J a).val) hf'_eq.symm
        _ = ∑ b : A, linearSubst (projDiagMatrix k (s a)) (g' b) := map_sum _ _ _
        _ = g' a := by
            rw [Finset.sum_eq_single a]
            · exact (vars_subset_iff_linearSubst_projDiagMatrix_eq (s a) (g' a)).mp (hvars a)
            · intro b _ hba
              exact linearSubst_projDiagMatrix_eq_zero_of_disjoint (by omega)
                ((hg_hom b).linearSubst P.val) (Disjoint.mono_left (hvars b) (hdisj hba))
            · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))
    have he_mat : (e a).val = P.val * (J a).val * (P⁻¹).val := rfl
    apply (linearSubstGLEquiv P).injective
    calc linearSubstGLEquiv P (linearSubst (e a).val f)
        = linearSubst P.val (linearSubst (e a).val f) := rfl
      _ = linearSubst ((e a).val * P.val) f := (linearSubst_mul_apply _ _ _).symm
      _ = linearSubst (P.val * (J a).val) f := by
            rw [he_mat, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Matrix.mul_one]
      _ = linearSubst (J a).val (linearSubst P.val f) := linearSubst_mul_apply _ _ _
      _ = g' a := hJ_sub
      _ = linearSubstGLEquiv P (g a) := rfl
  have he_ne : ∀ a : A, e a ≠ 0 := fun a ha0 ↦ by
    have h0 := he_sub a
    rw [ha0] at h0
    have hz : linearSubst (0 : harrisonCenter hd hu hf).val f = 0 := by
      change linearSubst (0 : Matrix σ σ k) f = 0
      rw [linearSubst_zero]
      change C (constantCoeff f) = 0
      rw [hf.constantCoeff_eq_zero (by omega), map_zero]
    exact hg_ne a (h0.symm.trans hz)
  exact ⟨e, he_comp, he_ne, he_sub⟩

/-- Given a `CompleteOrthogonalIdempotents` family `e : A → Z(f)`, adapting a basis to the
internal orthogonal decomposition `⨁ a, LinearMap.range (e a)` produces `P ∈ GL(σ, k)` and a
partition `(s a)` with `(e a).val * P.val = P.val * projDiagMatrix k (s a)`. -/
theorem exists_gl_partition_of_completeOrthogonalIdempotents {A : Type*} [Fintype A]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d)
    {e : A → harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf}
    (he : CompleteOrthogonalIdempotents e) :
    ∃ (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ),
      Pairwise (fun a b ↦ Disjoint (s a) (s b)) ∧
      Finset.univ.biUnion s = Finset.univ ∧
      (∀ a, (e a).val * P.val = P.val * projDiagMatrix k (s a)) ∧
      (∀ a, (linearSubst P.val (linearSubst (e a).val f)).vars ⊆ s a) := by
  classical
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  let Θ := polarForm d hu f
  let hΘ := isSymmetric_polarForm d hu f
  let eqv := harrisonCenterAlgEquiv hd hu hf
  let e' : A → Θ.harrisonCenter hd hΘ := fun a ↦ eqv (e a)
  have he' : CompleteOrthogonalIdempotents e' := he.map eqv.toRingHom
  let V : A → Submodule k (σ → k) := fun a ↦ LinearMap.range (e' a).val
  have hV : DirectSum.IsInternal V :=
    MultilinearMap.isInternal_range_of_completeOrthogonalIdempotents he'
  let b : ∀ a : A, Module.Basis (Fin (Module.finrank k (V a))) k (V a) :=
    fun a ↦ Module.finBasis k (V a)
  let B : Module.Basis (Σ a : A, Fin (Module.finrank k (V a))) k (σ → k) :=
    hV.collectedBasis b
  have hcard : Fintype.card (Σ a : A, Fin (Module.finrank k (V a))) = Fintype.card σ := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let ψ : (Σ a : A, Fin (Module.finrank k (V a))) ≃ σ := Fintype.equivOfCardEq hcard
  let Pmat : Matrix σ σ k := Matrix.of fun i j ↦ B (ψ.symm j) i
  have hP_li : LinearIndependent k Pmat.col := by
    have hcol : Pmat.col = fun j ↦ B (ψ.symm j) := by ext j i; rfl
    rw [hcol]
    exact B.linearIndependent.comp ψ.symm ψ.symm.injective
  let P : Matrix.GeneralLinearGroup σ k := (Matrix.linearIndependent_col_iff_isUnit.mp hP_li).unit
  let s : A → Finset σ :=
    fun a ↦ Finset.univ.image fun r : Fin (Module.finrank k (V a)) ↦ ψ ⟨a, r⟩
  have hdisj : Pairwise (fun a₁ a₂ ↦ Disjoint (s a₁) (s a₂)) := by
    intro a₁ a₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hj₁
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hj₂
    have heq : (⟨a₁, r₁⟩ : Σ a : A, Fin (Module.finrank k (V a))) = ⟨a₂, r₂⟩ :=
      ψ.injective (hr₁.trans hr₂.symm)
    exact hne (congrArg Sigma.fst heq)
  have huniv : Finset.univ.biUnion s = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨(ψ.symm j).fst, Finset.mem_image.mpr ⟨(ψ.symm j).snd, Finset.mem_univ _, by simp⟩⟩
  have hconj : ∀ a : A, (e a).val * P.val = P.val * projDiagMatrix k (s a) := by
    intro a
    ext i j
    have hmul_lhs : ((e a).val * P.val) i j = (Matrix.mulVecLin (e a).val (B (ψ.symm j))) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Pmat]
    have hmem_col : B (ψ.symm j) ∈ V (ψ.symm j).fst := by
      rw [DirectSum.IsInternal.collectedBasis_coe]
      exact (b (ψ.symm j).fst (ψ.symm j).snd).property
    rw [hmul_lhs]
    by_cases hba : (ψ.symm j).fst = a
    · have hj_mem : j ∈ s a := by
        refine Finset.mem_image.mpr ⟨cast (by rw [hba]) (ψ.symm j).snd, Finset.mem_univ _, ?_⟩
        exact (congrArg ψ (Sigma.ext hba.symm (by simp))).trans (ψ.apply_symm_apply j)
      have hidem : (e' a).val (B (ψ.symm j)) = B (ψ.symm j) := by
        rw [hba] at hmem_col
        exact (LinearMap.IsIdempotentElem.mem_range_iff
          ((he'.idem a).map (Θ.harrisonCenter hd hΘ).val.toRingHom)).mp hmem_col
      change (e' a).val (B (ψ.symm j)) i = (P.val * projDiagMatrix k (s a)) i j
      rw [hidem, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [P, Pmat, hj_mem]
      · intro l _ hlj
        simp [projDiagMatrix_apply, hlj]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    · have hj_not : j ∉ s a := by
        intro hj_mem
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hj_mem
        have heq := ψ.injective (hr.trans (ψ.apply_symm_apply j).symm)
        exact hba (congrArg Sigma.fst heq).symm
      obtain ⟨z, hz⟩ := hmem_col
      have hortho : (e' a).val (B (ψ.symm j)) = 0 := by
        rw [← hz]
        change ((e' a).val * (e' (ψ.symm j).fst).val) z = 0
        have hm := congrArg (fun x : Θ.harrisonCenter hd hΘ ↦ x.val z) (he'.ortho (Ne.symm hba))
        simpa using hm
      change (e' a).val (B (ψ.symm j)) i = (P.val * projDiagMatrix k (s a)) i j
      rw [hortho, Pi.zero_apply, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [hj_not]
      · intro l _ hlj
        simp [projDiagMatrix_apply, hlj]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hvars : ∀ a : A, (linearSubst P.val (linearSubst (e a).val f)).vars ⊆ s a := by
    intro a
    rw [← linearSubst_mul_apply, hconj a, linearSubst_mul_apply]
    exact vars_linearSubst_projDiagMatrix_subset (s a) (linearSubst P.val f)
  exact ⟨P, s, hdisj, huniv, hconj, hvars⟩

/-- Uniqueness of the central idempotent projecting onto a given summand when `f` is
nondegenerate. -/
theorem directSumDecomp_idempotent_unique {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) (g₀ : MvPolynomial σ k) :
    ∀ {e₁ e₂ : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf},
      IsIdempotentElem e₁ → IsIdempotentElem e₂ →
      linearSubst e₁.val f = g₀ → linearSubst e₂.val f = g₀ → e₁ = e₂ := by
  intro e₁ e₂ h₁ h₂ he₁ he₂
  exact (linearSubst_eq_iff_of_isIdempotentElem hd hchar hf hnd h₁ h₂).mp (he₁.trans he₂.symm)

private lemma isDirectSumDecomp_of_completeOrthogonalIdempotents {A : Type*} [Fintype A]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hnd : f.IsNondegenerateForm)
    {e : A → harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf}
    (he_comp : CompleteOrthogonalIdempotents e) (he_ne : ∀ a, e a ≠ 0) :
    f.IsDirectSumDecomp d (fun a ↦ linearSubst (e a).val f) := by
  have hu := isUnit_factorial_iff_ringChar.mpr hchar
  obtain ⟨P, s, hdisj, huniv, _, hvars⟩ :=
    exists_gl_partition_of_completeOrthogonalIdempotents hd hchar hf he_comp
  refine ⟨fun a heq ↦ he_ne a ((linearSubst_eq_zero_iff_of_isIdempotentElem hd hchar hf hnd
    (he_comp.idem a)).mp heq), fun a ↦ hf.linearSubst (e a).val,
    sum_linearSubst_of_completeOrthogonalIdempotents hd hu hf he_comp,
    P, s, hdisj, huniv, hvars⟩

/-- **Harrison's idempotent--direct-sum correspondence** (`A`-indexed): for a nondegenerate form
`f` of degree `d ≥ 3`, complete families of nonzero orthogonal idempotents in `Z(f)` are in
canonical bijection with `A`-indexed direct sum decompositions of `f`. -/
noncomputable def directSumDecompEquivCompleteOrthogonalIdempotents (A : Type*) [Fintype A]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hnd : f.IsNondegenerateForm) :
    {e : A → harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf //
        CompleteOrthogonalIdempotents e ∧ ∀ a, e a ≠ 0} ≃
      {g : A → MvPolynomial σ k // f.IsDirectSumDecomp d g} where
  toFun e :=
    ⟨fun a ↦ linearSubst (e.val a).val f,
      isDirectSumDecomp_of_completeOrthogonalIdempotents hd hchar hf hnd e.property.1 e.property.2⟩
  invFun g :=
    let hex := exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf g.property
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩
  left_inv e := Subtype.ext <| funext fun a ↦ by
    have hex := exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf
      (isDirectSumDecomp_of_completeOrthogonalIdempotents hd hchar hf hnd e.property.1 e.property.2)
    exact directSumDecomp_idempotent_unique hd hchar hf hnd (linearSubst (e.val a).val f)
      (hex.choose_spec.1.idem a) (e.property.1.idem a) (hex.choose_spec.2.2 a) rfl
  right_inv g := Subtype.ext <| funext fun a ↦
    (exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf
      g.property).choose_spec.2.2 a

/-- Forward application of `MvPolynomial.directSumDecompEquivCompleteOrthogonalIdempotents`. -/
@[simp, grind =]
theorem coe_directSumDecompEquivCompleteOrthogonalIdempotents_apply (A : Type*) [Fintype A]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hnd : f.IsNondegenerateForm)
    (e : {e : A → harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf //
      CompleteOrthogonalIdempotents e ∧ ∀ a, e a ≠ 0}) :
    ((directSumDecompEquivCompleteOrthogonalIdempotents A hd hchar hf hnd e :
      A → MvPolynomial σ k)) = fun a ↦ linearSubst (e.val a).val f := by
  unfold directSumDecompEquivCompleteOrthogonalIdempotents
  rfl

private noncomputable def idempotentImage {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf)) :
    Finset (MvPolynomial σ k) := by
  classical
  exact E.image (fun e ↦ linearSubst e.val f)

private lemma mem_idempotentImage_iff {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf))
    {g : MvPolynomial σ k} :
    g ∈ idempotentImage hd hchar hf E ↔ ∃ e ∈ E, linearSubst e.val f = g := by
  classical
  unfold idempotentImage
  exact Finset.mem_image

private lemma isUnorderedDirectSumDecomp_idempotentImage {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm)
    (E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf))
    (hE_idem : ∀ e ∈ E, IsIdempotentElem e ∧ e ≠ 0)
    (hE_ortho : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ * e₂ = 0)
    (hE_sum : ∑ e ∈ E, e = 1) :
    f.IsUnorderedDirectSumDecomp d (idempotentImage hd hchar hf E) := by
  classical
  have hu := isUnit_factorial_iff_ringChar.mpr hchar
  let D : Finset (MvPolynomial σ k) := idempotentImage hd hchar hf E
  have hinj : Set.InjOn (fun e : harrisonCenter hd hu hf ↦ linearSubst e.val f) (E : Set _) :=
    fun e₁ h₁ e₂ h₂ heq ↦ (linearSubst_eq_iff_of_isIdempotentElem hd hchar hf hnd
      (hE_idem e₁ h₁).1 (hE_idem e₂ h₂).1).mp heq
  let equivED : E ≃ D :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨linearSubst e.val f, (mem_idempotentImage_iff hd hchar hf E).mpr
        ⟨e, he, rfl⟩⟩
      invFun := fun ⟨g, hg⟩ ↦
        let h := (mem_idempotentImage_iff hd hchar hf E).mp hg
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
        let hg := (mem_idempotentImage_iff hd hchar hf E).mpr ⟨e, he, rfl⟩
        let h := (mem_idempotentImage_iff hd hchar hf E).mp hg
        exact hinj h.choose_spec.1 he h.choose_spec.2
      right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <|
        ((mem_idempotentImage_iff hd hchar hf E).mp hg).choose_spec.2 }
  have hcomp : CompleteOrthogonalIdempotents (fun e : E ↦ e.val) :=
    ⟨⟨fun e ↦ (hE_idem e.val e.property).1,
      fun {e₁ e₂} hne ↦
        hE_ortho e₁.val e₁.property e₂.val e₂.property (fun h ↦ hne (Subtype.ext h))⟩,
      by rw [Finset.univ_eq_attach, Finset.sum_attach E fun x ↦ x]; exact hE_sum⟩
  obtain ⟨P, s, hdisj, huniv, _, hvars⟩ :=
    exists_gl_partition_of_completeOrthogonalIdempotents hd hchar hf hcomp
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, ?_, P, fun d' ↦ s (equivED.symm d'),
    fun d₁ d₂ hne ↦ hdisj (fun h ↦ hne (equivED.symm.injective h)), ?_, fun d' ↦ ?_⟩
  · obtain ⟨e, he, hge⟩ := (mem_idempotentImage_iff hd hchar hf E).mp g.property
    change (g : MvPolynomial σ k) ≠ 0
    rw [← hge]
    exact fun h0 ↦ (hE_idem e he).2
      ((linearSubst_eq_zero_iff_of_isIdempotentElem hd hchar hf hnd (hE_idem e he).1).mp h0)
  · obtain ⟨e, _, hge⟩ := (mem_idempotentImage_iff hd hchar hf E).mp g.property
    change (g : MvPolynomial σ k).IsHomogeneous d
    rw [← hge]
    exact hf.linearSubst e.val
  · change ∑ a ∈ D.attach, (a : MvPolynomial σ k) = f
    have hD_eq : D = E.image (fun e ↦ linearSubst e.val f) := rfl
    rw [Finset.sum_attach D fun x ↦ x, hD_eq, Finset.sum_image hinj]
    have hsum := sum_linearSubst_of_completeOrthogonalIdempotents hd hu hf hcomp
    rw [Finset.univ_eq_attach, Finset.sum_attach E fun e ↦ linearSubst e.val f] at hsum
    exact hsum
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hi : i ∈ Finset.univ.biUnion s := huniv ▸ Finset.mem_univ i
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
    exact ⟨equivED a, by simpa using ha⟩
  · have hleft := hvars (equivED.symm d')
    have hval : linearSubst (equivED.symm d').val.val f = (d' : MvPolynomial σ k) :=
      congrArg Subtype.val (equivED.apply_symm_apply d')
    simpa only [hval] using hleft

private noncomputable def idempotentFinsetOfDecomp {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (D : {D : Finset (MvPolynomial σ k) // f.IsUnorderedDirectSumDecomp d D}) :
    {E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) //
      (∀ e ∈ E, IsIdempotentElem e ∧ e ≠ 0) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ * e₂ = 0) ∧
      ∑ e ∈ E, e = 1} := by
  classical
  let hex := exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf D.property
  let e := hex.choose
  let he_comp := hex.choose_spec.1
  let he_ne := hex.choose_spec.2.1
  let he_sub := hex.choose_spec.2.2
  have he_inj : Function.Injective e := fun a₁ a₂ heq ↦ Subtype.ext <| by
    rw [← he_sub a₁, ← he_sub a₂, show hex.choose a₁ = hex.choose a₂ from heq]
  refine ⟨Finset.univ.image e, fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨he_comp.idem a, he_ne a⟩
  · obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hx₂
    exact he_comp.ortho (fun h ↦ hne (congrArg e h))
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
    exact he_comp.complete

private lemma unordered_left_inv {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm)
    (E : {E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) //
      (∀ e ∈ E, IsIdempotentElem e ∧ e ≠ 0) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ * e₂ = 0) ∧
      ∑ e ∈ E, e = 1}) :
    idempotentFinsetOfDecomp hd hchar hf
        ⟨idempotentImage hd hchar hf E.val,
          isUnorderedDirectSumDecomp_idempotentImage hd hchar hf hnd E.val
            E.property.1 E.property.2.1 E.property.2.2⟩ =
      E := by
  classical
  apply Subtype.ext
  unfold idempotentFinsetOfDecomp
  dsimp only
  ext x
  have hD := isUnorderedDirectSumDecomp_idempotentImage hd hchar hf hnd E.val
    E.property.1 E.property.2.1 E.property.2.2
  let hex := exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf hD
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨e, he, hge⟩ := (mem_idempotentImage_iff hd hchar hf E.val).mp hg
    have heq : hex.choose ⟨g, hg⟩ = e :=
      directSumDecomp_idempotent_unique hd hchar hf hnd g (hex.choose_spec.1.idem _)
        (E.property.1 e he).1 (hex.choose_spec.2.2 ⟨g, hg⟩) hge
    exact heq ▸ he
  · intro hx
    let g : MvPolynomial σ k := linearSubst x.val f
    have hg : g ∈ idempotentImage hd hchar hf E.val :=
      (mem_idempotentImage_iff hd hchar hf E.val).mpr ⟨x, hx, rfl⟩
    refine ⟨⟨g, hg⟩, directSumDecomp_idempotent_unique hd hchar hf hnd g
      (hex.choose_spec.1.idem _) (E.property.1 x hx).1 (hex.choose_spec.2.2 ⟨g, hg⟩) rfl⟩

private lemma unordered_right_inv {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (D : {D : Finset (MvPolynomial σ k) // f.IsUnorderedDirectSumDecomp d D}) :
    idempotentImage hd hchar hf (idempotentFinsetOfDecomp hd hchar hf D).val = D.val := by
  classical
  unfold idempotentFinsetOfDecomp
  dsimp only
  ext g
  rw [mem_idempotentImage_iff]
  let hex := exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf D.property
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨a, rfl⟩, rfl⟩
    rw [hex.choose_spec.2.2 a]
    exact a.property
  · intro hg
    exact ⟨hex.choose ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, hex.choose_spec.2.2 ⟨g, hg⟩⟩

/-- **Unordered idempotent--direct-sum correspondence**: finite sets of nonzero pairwise orthogonal
idempotents in `Z(f)` summing to `1` are in bijection with unordered direct sum decompositions
`D : Finset (MvPolynomial σ k)` of `f`. -/
noncomputable def unorderedDirectSumDecompEquivIdempotentFinset {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) :
    {E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) //
        (∀ e ∈ E, IsIdempotentElem e ∧ e ≠ 0) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ * e₂ = 0) ∧
        ∑ e ∈ E, e = 1} ≃
      {D : Finset (MvPolynomial σ k) // f.IsUnorderedDirectSumDecomp d D} where
  toFun E := ⟨idempotentImage hd hchar hf E.val,
    isUnorderedDirectSumDecomp_idempotentImage hd hchar hf hnd E.val
      E.property.1 E.property.2.1 E.property.2.2⟩
  invFun D := idempotentFinsetOfDecomp hd hchar hf D
  left_inv E := unordered_left_inv hd hchar hf hnd E
  right_inv D := Subtype.ext (unordered_right_inv hd hchar hf D)

/-- Forward application of `MvPolynomial.unorderedDirectSumDecompEquivIdempotentFinset`. -/
@[simp, grind =]
theorem coe_unorderedDirectSumDecompEquivIdempotentFinset_apply [DecidableEq (MvPolynomial σ k)]
    {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hnd : f.IsNondegenerateForm)
    (E : {E : Finset (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) //
      (∀ e ∈ E, IsIdempotentElem e ∧ e ≠ 0) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ * e₂ = 0) ∧
      ∑ e ∈ E, e = 1}) :
    ((unorderedDirectSumDecompEquivIdempotentFinset hd hchar hf hnd E :
      Finset (MvPolynomial σ k))) = E.val.image (fun e ↦ linearSubst e.val f) := by
  unfold unorderedDirectSumDecompEquivIdempotentFinset
  ext g
  simp only [Equiv.coe_fn_mk, Finset.mem_image, mem_idempotentImage_iff]

end IdempotentCorrespondence

end MvPolynomial
