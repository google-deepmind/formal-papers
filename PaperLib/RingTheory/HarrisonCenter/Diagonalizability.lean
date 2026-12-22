module

public import PaperLib.RingTheory.HarrisonCenter.Indecomposable

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Product Center Algebras, Diagonalizability Criterion, and Binary Cubic Witnesses

Building on `PaperLib.RingTheory.HarrisonCenter.Decomposition` and
`PaperLib.RingTheory.HarrisonCenter.Indecomposable`, this module establishes the remaining two
parts of Harrison's structure theorem for a nondegenerate homogeneous form `f ∈ k[X_σ]_d` (`3 ≤ d`,
`ringChar k = 0 ∨ d < ringChar k`) together with concrete diagonal and binary cubic witnesses over
`ℚ`:

1. **Product center algebra of a direct sum**:
   - `MvPolynomial.isNondegenerateForm_restrictedSubform`: each restricted summand
     `restrictedSubform (s a) (linearSubst P.val (g a))` of a direct sum decomposition of `f` is
     nondegenerate on `↥(s a)`.
   - `MvPolynomial.harrisonCenterDirectSumAlgEquiv`: canonical `k`-algebra isomorphism
     `Z(f) ≃ₐ[k] ∀ a, Z(g̃_a)`.
2. **Diagonalizability criterion**:
   - `MvPolynomial.isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi`: `f` is
     diagonalizable over `k` if and only if `Z(f)` is isomorphic as a `k`-algebra to `σ → k`.
3. **Concrete diagonal and binary cubic witnesses**:
   - `MvPolynomial.isDiagonalizableForm_sum_C_mul_X_pow`: every explicit diagonal form is
     diagonalizable.
   - `MvPolynomial.isNondegenerateForm_X_zero_sq_mul_X_one_rat`,
     `MvPolynomial.isIndecomposableForm_X_zero_sq_mul_X_one_rat`, and
     `MvPolynomial.not_isDiagonalizableForm_X_zero_sq_mul_X_one_rat`: over `ℚ`, `X 0 ^ 2 * X 1`
     is nondegenerate and indecomposable, yet not diagonalizable.

## Main declarations

- `MvPolynomial.isNondegenerateForm_restrictedSubform`
- `MvPolynomial.harrisonCenterDirectSumAlgEquiv`
- `MvPolynomial.isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi`
- `MvPolynomial.isDiagonalizableForm_sum_C_mul_X_pow`
- `MvPolynomial.isNondegenerateForm_X_zero_sq_mul_X_one_rat`,
  `MvPolynomial.isIndecomposableForm_X_zero_sq_mul_X_one_rat`,
  `MvPolynomial.not_isDiagonalizableForm_X_zero_sq_mul_X_one_rat`

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum Matrix

namespace MvPolynomial

open HarrisonCenter

/-! ### 1. Product Center Algebra and Diagonalizability Criterion -/

section ProductAndDiagonalizability

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

variable (k) in
omit [Fintype σ] in
private def coordExtendLinearMap (s : Finset σ) : (↥s → k) →ₗ[k] (σ → k) where
  toFun v i := if hi : i ∈ s then v ⟨i, hi⟩ else 0
  map_add' _ _ := funext fun i ↦ by by_cases hi : i ∈ s <;> simp [hi]
  map_smul' _ _ := funext fun i ↦ by by_cases hi : i ∈ s <;> simp [hi]

private lemma mulVecLin_projDiagMatrix_coordExtendLinearMap (s : Finset σ) (v : ↥s → k) :
    Matrix.mulVecLin (projDiagMatrix k s) (coordExtendLinearMap k s v) =
      coordExtendLinearMap k s v := by
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, coordExtendLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ s <;> simp [hi]
  · intro j _ hji; simp [Ne.symm hji]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

private lemma polarForm_restrictedSubform_congr {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k}
    {A : Type*} [Fintype A] {g : A → MvPolynomial σ k} (hg_hom : ∀ a, (g a).IsHomogeneous d)
    (hg_sum : ∑ a, g a = f) (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ)
    (hdisj : Pairwise (fun a b ↦ Disjoint (s a) (s b)))
    (hvars : ∀ a, (linearSubst P.val (g a)).vars ⊆ s a) (a : A) :
    let hu := isUnit_factorial_iff_ringChar.mpr hchar
    let f' := linearSubst P.val f
    let ga := restrictedSubform (s a) (linearSubst P.val (g a))
    (polarForm d hu f').compLinearMap (fun _ ↦ coordExtendLinearMap k (s a)) =
      polarForm d hu ga := by
  classical
  intro hu f' ga
  ext u
  have hf' : ∑ b : A, linearSubst P.val (g b) = f' := by simp [f', ← map_sum, hg_sum]
  rw [MultilinearMap.compLinearMap_apply, ← hf', polarForm_sum, sum_apply,
    Finset.sum_eq_single a]
  · have hren : rename Subtype.val ga = linearSubst P.val (g a) :=
      rename_restrictedSubform_of_vars_subset (hvars a)
    conv_lhs => rw [← hren]
    exact polarForm_rename_subtype hu ga u
  · intro b _ hba
    have heq_sub :
        polarForm d hu (linearSubst P.val (g b)) (fun t ↦ coordExtendLinearMap k (s a) (u t)) =
          polarForm d hu (linearSubst (projDiagMatrix k (s a)) (linearSubst P.val (g b)))
            (fun t ↦ coordExtendLinearMap k (s a) (u t)) := by
      conv_rhs => rw [polarForm_linearSubst, MultilinearMap.compLinearMap_apply]
      exact congrArg (polarForm d hu (linearSubst P.val (g b)))
        (funext fun t ↦ (mulVecLin_projDiagMatrix_coordExtendLinearMap (s a) (u t)).symm)
    rw [heq_sub, linearSubst_projDiagMatrix_eq_zero_of_disjoint (by omega)
      ((hg_hom b).linearSubst P.val) (Disjoint.mono_left (hvars b) (hdisj hba)),
      polarForm_zero, zero_apply]
  · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))

/-- Each restricted summand `restrictedSubform (s a) (linearSubst P.val (g a))` of a direct sum
decomposition of a nondegenerate form `f` is nondegenerate (`IsNondegenerateForm`) on its
restricted variable set `↥(s a)`. -/
theorem isNondegenerateForm_restrictedSubform {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) {A : Type*} [Fintype A]
    {g : A → MvPolynomial σ k} (hg_hom : ∀ a, (g a).IsHomogeneous d) (hg_sum : ∑ a, g a = f)
    (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ)
    (hdisj : Pairwise (fun a b ↦ Disjoint (s a) (s b)))
    (huniv : Finset.univ.biUnion s = Finset.univ)
    (hvars : ∀ a, (linearSubst P.val (g a)).vars ⊆ s a) (a : A) :
    (restrictedSubform (s a) (linearSubst P.val (g a))).IsNondegenerateForm := by
  classical
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  let f' := linearSubst P.val f
  let ga := restrictedSubform (s a) (linearSubst P.val (g a))
  have hga_hom : ga.IsHomogeneous d :=
    isHomogeneous_restrictedSubform (s a) ((hg_hom a).linearSubst P.val)
  have hf'_hom : f'.IsHomogeneous d := hf.linearSubst P.val
  have hnd' : f'.IsNondegenerateForm := (isNondegenerateForm_linearSubstGLEquiv_iff P).mpr hnd
  have hnd_pol' : (polarForm d hu f').IsNondegenerate :=
    (isNondegenerateForm_iff_polarForm_isNondegenerate (by omega) hchar hf'_hom).mp hnd'
  let hsymm' := isSymmetric_polarForm d hu f'
  have hf'_eq : ∑ b, linearSubst P.val (g b) = f' := by simp [f', ← map_sum, hg_sum]
  let J : A → harrisonCenter hd hu hf'_hom := fun b ↦
    ⟨projDiagMatrix k (s b),
      linearSubst_projDiagMatrix_mem_harrisonCenter hd hu s hdisj hvars hf'_eq hf'_hom b⟩
  let eqv := harrisonCenterAlgEquiv hd hu hf'_hom
  let J' : A → (polarForm d hu f').harrisonCenter hd hsymm' := fun b ↦ eqv (J b)
  have hJ'_comp : CompleteOrthogonalIdempotents J' :=
    (⟨⟨fun b ↦ Subtype.ext (projDiagMatrix_isIdempotentElem (s b)),
      fun {_ _} hne ↦ Subtype.ext (projDiagMatrix_mul_of_disjoint (hdisj hne))⟩,
      Subtype.ext <| by
        change (harrisonCenter hd hu hf'_hom).val (∑ i, J i) = (harrisonCenter hd hu hf'_hom).val 1
        rw [map_sum, map_one]
        exact sum_projDiagMatrix_eq_one (R := k) hdisj huniv⟩ :
        CompleteOrthogonalIdempotents J).map eqv.toRingHom
  let V : A → Submodule k (σ → k) := fun b ↦ LinearMap.range (J' b).val
  have hV_int : DirectSum.IsInternal V :=
    MultilinearMap.isInternal_range_of_completeOrthogonalIdempotents hJ'_comp
  have hV_orth : (polarForm d hu f').IsOrthogonalSubmodules V :=
    MultilinearMap.isOrthogonalSubmodules_range_of_completeOrthogonalIdempotents hJ'_comp
  have hnd_sub :
      ((polarForm d hu f').compLinearMap fun _ ↦ (V a).subtype).IsNondegenerate :=
    hnd_pol'.compLinearMap_subtype_of_isInternal (by omega) hV_int hV_orth a
  let iso : (↥(s a) → k) ≃ₗ[k] V a :=
    { toFun := fun v ↦ ⟨coordExtendLinearMap k (s a) v,
        LinearMap.mem_range.mpr ⟨coordExtendLinearMap k (s a) v, by
          have happly : (J' a).val = Matrix.mulVecLin (projDiagMatrix k (s a)) :=
            coe_harrisonCenterAlgEquiv_apply hd hu hf'_hom (J a)
          rw [happly]
          exact mulVecLin_projDiagMatrix_coordExtendLinearMap (s a) v⟩⟩
      invFun := fun w x ↦ w.val x.val
      left_inv := fun v ↦ funext fun ⟨i, hi⟩ ↦ dite_eq_left hi
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        obtain ⟨u, hu_eq⟩ := LinearMap.mem_range.mp hw
        have hu_pt : ∀ j, w j = if j ∈ s a then u j else 0 := fun j ↦ by
          have happly : (J' a).val = Matrix.mulVecLin (projDiagMatrix k (s a)) :=
            coe_harrisonCenterAlgEquiv_apply hd hu hf'_hom (J a)
          have := congrFun hu_eq j
          simp only [happly, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
          rw [← this, Finset.sum_eq_single j]
          · by_cases hj : j ∈ s a <;> simp [hj]
          · intro l _ hlj; simp [Ne.symm hlj]
          · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
        by_cases hi : i ∈ s a <;> simp [coordExtendLinearMap, hi, hu_pt i]
      map_add' := fun u v ↦ Subtype.ext (map_add (coordExtendLinearMap k (s a)) u v)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (coordExtendLinearMap k (s a)) c v) }
  have hcomp_eq :
      ((polarForm d hu f').compLinearMap fun _ ↦ (V a).subtype).compLinearMap
          (fun _ ↦ iso.toLinearMap) =
        polarForm d hu ga := by
    have h1 :
        ((polarForm d hu f').compLinearMap fun _ ↦ (V a).subtype).compLinearMap
            (fun _ ↦ iso.toLinearMap) =
          (polarForm d hu f').compLinearMap fun _ ↦ coordExtendLinearMap k (s a) := by
      ext v; rfl
    exact h1.trans (polarForm_restrictedSubform_congr hd hchar hg_hom hg_sum P s hdisj hvars a)
  have hnd_ga_pol : (polarForm d hu ga).IsNondegenerate := by
    rw [← hcomp_eq]
    intro s₀
    rw [MultilinearMap.isSlotNondegenerate_iff]
    intro x hx
    have hrad :
        iso x ∈ ((polarForm d hu f').compLinearMap fun _ ↦ (V a).subtype).slotRadical s₀ := by
      rw [MultilinearMap.mem_slotRadical_iff]
      intro m hm
      have him := hx (fun t ↦ iso.symm (m t)) (by simp [hm])
      simpa using him
    exact iso.injective ((hnd_sub s₀).eq_zero_of_mem_slotRadical hrad |>.trans (map_zero iso).symm)
  exact (isNondegenerateForm_iff_polarForm_isNondegenerate (by omega) hchar hga_hom).mpr hnd_ga_pol

/-- **Product center algebra decomposition**: for any direct sum decomposition `g` of a
nondegenerate degree-`d` form `f` witnessed by `(P, s)`, there is a canonical `k`-algebra
isomorphism `Z(f) ≃ₐ[k] ∀ a, Z(g̃ a)` where `g̃ a` is `linearSubst P.val (g a)` restricted to
variables `↥(s a)`. -/
noncomputable def harrisonCenterDirectSumAlgEquiv {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) {A : Type*} [Fintype A]
    {g : A → MvPolynomial σ k} (hg_hom : ∀ a, (g a).IsHomogeneous d) (hg_sum : ∑ a, g a = f)
    (P : Matrix.GeneralLinearGroup σ k) (s : A → Finset σ)
    (hdisj : Pairwise (fun a b ↦ Disjoint (s a) (s b)))
    (huniv : Finset.univ.biUnion s = Finset.univ)
    (hvars : ∀ a, (linearSubst P.val (g a)).vars ⊆ s a) :
    harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[k]
      ∀ a : A, harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar)
        (isHomogeneous_restrictedSubform (s a) ((hg_hom a).linearSubst P.val)) := by
  classical
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  let f' := linearSubst P.val f
  let hf'_hom : f'.IsHomogeneous d := hf.linearSubst P.val
  let hnd' : f'.IsNondegenerateForm := (isNondegenerateForm_linearSubstGLEquiv_iff P).mpr hnd
  let hnd_pol' : (polarForm d hu f').IsNondegenerate :=
    (isNondegenerateForm_iff_polarForm_isNondegenerate (by omega) hchar hf'_hom).mp hnd'
  let hsymm' := isSymmetric_polarForm d hu f'
  have hf'_eq : ∑ b, linearSubst P.val (g b) = f' := by simp [f', ← map_sum, hg_sum]
  let J : A → harrisonCenter hd hu hf'_hom := fun b ↦
    ⟨projDiagMatrix k (s b),
      linearSubst_projDiagMatrix_mem_harrisonCenter hd hu s hdisj hvars hf'_eq hf'_hom b⟩
  let eqvP := harrisonCenterLinearSubstGLEquiv hd hu P hf
  let eqvA := harrisonCenterAlgEquiv hd hu hf'_hom
  let J' : A → (polarForm d hu f').harrisonCenter hd hsymm' := fun b ↦ eqvA (J b)
  have hJ'_comp : CompleteOrthogonalIdempotents J' :=
    (⟨⟨fun b ↦ Subtype.ext (projDiagMatrix_isIdempotentElem (s b)),
      fun {_ _} hne ↦ Subtype.ext (projDiagMatrix_mul_of_disjoint (hdisj hne))⟩,
      Subtype.ext <| by
        change (harrisonCenter hd hu hf'_hom).val (∑ i, J i) = (harrisonCenter hd hu hf'_hom).val 1
        rw [map_sum, map_one]
        exact sum_projDiagMatrix_eq_one (R := k) hdisj huniv⟩ :
        CompleteOrthogonalIdempotents J).map eqvA.toRingHom
  let eqvPi := (polarForm d hu f').harrisonCenterRangePiAlgEquiv hd hsymm' hnd_pol' hJ'_comp
  let iso (a : A) : LinearMap.range (J' a).val ≃ₗ[k] (↥(s a) → k) :=
    { toFun := fun w x ↦ w.val x.val
      invFun := fun v ↦ ⟨coordExtendLinearMap k (s a) v,
        LinearMap.mem_range.mpr ⟨coordExtendLinearMap k (s a) v, by
          have happly : (J' a).val = Matrix.mulVecLin (projDiagMatrix k (s a)) :=
            coe_harrisonCenterAlgEquiv_apply hd hu hf'_hom (J a)
          rw [happly]
          exact mulVecLin_projDiagMatrix_coordExtendLinearMap (s a) v⟩⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        obtain ⟨u, hu_eq⟩ := LinearMap.mem_range.mp hw
        have hu_pt : ∀ j, w j = if j ∈ s a then u j else 0 := fun j ↦ by
          have happly : (J' a).val = Matrix.mulVecLin (projDiagMatrix k (s a)) :=
            coe_harrisonCenterAlgEquiv_apply hd hu hf'_hom (J a)
          have := congrFun hu_eq j
          simp only [happly, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
          rw [← this, Finset.sum_eq_single j]
          · by_cases hj : j ∈ s a <;> simp [hj]
          · intro l _ hlj; simp [Ne.symm hlj]
          · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
        by_cases hi : i ∈ s a <;> simp [coordExtendLinearMap, hi, hu_pt i]
      right_inv := fun v ↦ funext fun ⟨i, hi⟩ ↦ dite_eq_left hi
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let factorEquiv (a : A) :
      ((polarForm d hu f').compLinearMap
          fun _ ↦ (LinearMap.range (J' a).val).subtype).harrisonCenter
          hd (hsymm'.compLinearMap (LinearMap.range (J' a).val).subtype) ≃ₐ[k]
        harrisonCenter hd hu
          (isHomogeneous_restrictedSubform (s a) ((hg_hom a).linearSubst P.val)) :=
    let Θa := (polarForm d hu f').compLinearMap fun _ ↦ (LinearMap.range (J' a).val).subtype
    let hΘa := hsymm'.compLinearMap (LinearMap.range (J' a).val).subtype
    let eqv1 := Θa.harrisonCenterCongrEquiv hd hΘa (iso a)
    let Θb := polarForm d hu (restrictedSubform (s a) (linearSubst P.val (g a)))
    let hΘb := isSymmetric_polarForm d hu (restrictedSubform (s a) (linearSubst P.val (g a)))
    have hΘ_eq : (Θa.compLinearMap fun _ ↦ (iso a).symm.toLinearMap) = Θb := by
      have h1 : (Θa.compLinearMap fun _ ↦ (iso a).symm.toLinearMap) =
          (polarForm d hu f').compLinearMap fun _ ↦ coordExtendLinearMap k (s a) := by
        ext v; rfl
      exact h1.trans (polarForm_restrictedSubform_congr hd hchar hg_hom hg_sum P s hdisj hvars a)
    let eqv2 : (Θa.compLinearMap fun _ ↦ (iso a).symm.toLinearMap).harrisonCenter hd
        (hΘa.compLinearMap (iso a).symm.toLinearMap) ≃ₐ[k] Θb.harrisonCenter hd hΘb :=
      { toFun := fun φ ↦ ⟨φ.val, fun v ↦ by simpa only [hΘ_eq] using φ.property v⟩
        invFun := fun ψ ↦ ⟨ψ.val, fun v ↦ by simpa only [hΘ_eq] using ψ.property v⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    let eqv3 := (harrisonCenterAlgEquiv hd hu
      (isHomogeneous_restrictedSubform (s a) ((hg_hom a).linearSubst P.val))).symm
    (eqv1.trans eqv2).trans eqv3
  exact ((eqvP.trans eqvA).trans eqvPi).trans (AlgEquiv.piCongrRight factorEquiv)

/-- **Diagonalizability criterion**: a nondegenerate degree-`d` form `f`
(`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) is diagonalizable over `k` if and only if its
Harrison center `Z(f)` is isomorphic as a `k`-algebra to the product algebra `σ → k`. -/
theorem isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) :
    f.IsDiagonalizableForm d ↔
      Nonempty (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[k] (σ → k)) := by
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  refine ⟨fun ⟨P, c, hP⟩ ↦ ?_, fun ⟨Ψ⟩ ↦ ?_⟩
  · have hndP : (linearSubst P.val f).IsNondegenerateForm :=
      (isNondegenerateForm_linearSubstGLEquiv_iff P).mpr hnd
    rw [hP] at hndP
    have hc : ∀ i : σ, c i ≠ 0 := by
      intro i hci
      have himem := hndP.mem_vars i
      have hsub : (∑ j : σ, C (c j) * X j ^ d).vars ⊆ Finset.univ.erase i := by
        refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ ↦ ?_)
        by_cases hji : j = i
        · subst hji; simp [hci]
        · refine (vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
          refine (vars_pow _ _).trans ?_
          rw [vars_X]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      exact (Finset.mem_erase.mp (hsub himem)).1 rfl
    have eqv1 : harrisonCenter hd hu hf ≃ₐ[k] harrisonCenter hd hu (hf.linearSubst P.val) :=
      harrisonCenterLinearSubstGLEquiv hd hu P hf
    have eqv2 :
        harrisonCenter hd hu (hf.linearSubst P.val) ≃ₐ[k]
          harrisonCenter hd hu (isHomogeneous_sum_C_mul_X_pow d c) :=
      { toFun := fun A ↦ ⟨A.val, by simpa only [mem_harrisonCenter_iff, hP] using A.property⟩
        invFun := fun B ↦ ⟨B.val, by simpa only [mem_harrisonCenter_iff, hP] using B.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    have eqv3 :
        harrisonCenter hd hu (isHomogeneous_sum_C_mul_X_pow d c) ≃ₐ[k] (σ → k) :=
      harrisonCenterDiagonalAlgEquiv hd hchar hc
    exact ⟨(eqv1.trans eqv2).trans eqv3⟩
  · classical
    let e : σ → harrisonCenter hd hu hf := fun i ↦ Ψ.symm (Pi.single i (1 : k))
    have he : CompleteOrthogonalIdempotents e :=
      (CompleteOrthogonalIdempotents.single (fun _ : σ ↦ k)).map Ψ.symm.toRingHom
    have he_ne : ∀ i : σ, e i ≠ 0 := fun i h0 ↦ by
      have h1 := congrArg (fun f ↦ Ψ f i) h0
      simp only [e, AlgEquiv.apply_symm_apply, Pi.single_eq_same, map_zero, Pi.zero_apply] at h1
      exact one_ne_zero h1
    let Θ := polarForm d hu f
    let hΘ := isSymmetric_polarForm d hu f
    let eqvA := harrisonCenterAlgEquiv hd hu hf
    let e' : σ → Θ.harrisonCenter hd hΘ := fun i ↦ eqvA (e i)
    have he' : CompleteOrthogonalIdempotents e' := he.map eqvA.toRingHom
    let V : σ → Submodule k (σ → k) := fun i ↦ LinearMap.range (e' i).val
    have hV : DirectSum.IsInternal V :=
      MultilinearMap.isInternal_range_of_completeOrthogonalIdempotents he'
    have hfin_ge : ∀ i : σ, 1 ≤ Module.finrank k (V i) := by
      intro i
      have hne' : (e' i).val ≠ 0 := fun h0 ↦
        he_ne i (eqvA.injective (by ext : 1; simpa [e'] using h0))
      obtain ⟨x, hx⟩ : ∃ x : σ → k, (e' i).val x ≠ 0 := by
        by_contra! hall
        exact hne' (LinearMap.ext hall)
      have _ : Nontrivial (V i) := ⟨⟨(e' i).val x, LinearMap.mem_range_self _ x⟩, 0,
        fun h0 ↦ hx (congrArg Subtype.val h0)⟩
      exact Nat.succ_le_of_lt Module.finrank_pos
    have hfin_sum : ∑ i : σ, Module.finrank k (V i) = ∑ _i : σ, 1 := by
      have hlin : (⨁ i : σ, V i) ≃ₗ[k] (σ → k) :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV
      calc ∑ i : σ, Module.finrank k (V i)
          = Module.finrank k (⨁ i : σ, V i) :=
              (Module.finrank_directSum (R := k) (fun i ↦ V i)).symm
        _ = Module.finrank k (σ → k) := hlin.finrank_eq
        _ = Fintype.card σ := Module.finrank_pi (R := k)
        _ = ∑ _i : σ, 1 := by simp
    have hfin_one : ∀ i : σ, Module.finrank k (V i) = 1 := fun i ↦
      ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hfin_ge j)).mp hfin_sum.symm i
        (Finset.mem_univ i)).symm
    let _ (i : σ) : Unique (Fin (Module.finrank k (V i))) :=
      ⟨⟨⟨0, by rw [hfin_one i]; exact Nat.zero_lt_one⟩⟩, fun a ↦ by
        have h1 : (a : ℕ) < 1 := hfin_one i ▸ a.isLt
        exact Fin.ext (by change (a : ℕ) = 0; omega)⟩
    let b : ∀ i : σ, Module.Basis (Fin (Module.finrank k (V i))) k (V i) :=
      fun i ↦ Module.finBasis k (V i)
    let B : Module.Basis (Σ i : σ, Fin (Module.finrank k (V i))) k (σ → k) :=
      hV.collectedBasis b
    let ψ : (Σ i : σ, Fin (Module.finrank k (V i))) ≃ σ :=
      Equiv.sigmaUnique σ fun i ↦ Fin (Module.finrank k (V i))
    let Pmat : Matrix σ σ k := Matrix.of fun r j ↦ B (ψ.symm j) r
    have hP_li : LinearIndependent k Pmat.col := by
      have hcol : Pmat.col = fun j ↦ B (ψ.symm j) := by ext j r; rfl
      rw [hcol]
      exact B.linearIndependent.comp ψ.symm ψ.symm.injective
    let P : Matrix.GeneralLinearGroup σ k := (Matrix.linearIndependent_col_iff_isUnit.mp hP_li).unit
    have hconj : ∀ i : σ, (e i).val * P.val = P.val * projDiagMatrix k {i} := by
      intro i
      ext r j
      have hmul_lhs : ((e i).val * P.val) r j = (Matrix.mulVecLin (e i).val (B (ψ.symm j))) r := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Pmat]
      have hmem_col : B (ψ.symm j) ∈ V (ψ.symm j).fst := by
        rw [DirectSum.IsInternal.collectedBasis_coe]
        exact (b (ψ.symm j).fst (ψ.symm j).snd).property
      rw [hmul_lhs]
      by_cases hji : j = i
      · subst hji
        have hfst : (ψ.symm j).fst = j := rfl
        have hidem : (e' j).val (B (ψ.symm j)) = B (ψ.symm j) := by
          rw [hfst] at hmem_col
          exact (LinearMap.IsIdempotentElem.mem_range_iff
            ((he'.idem j).map (Θ.harrisonCenter hd hΘ).val.toRingHom)).mp hmem_col
        change (e' j).val (B (ψ.symm j)) r = (P.val * projDiagMatrix k {j}) r j
        rw [hidem, Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [P, Pmat]
        · intro l _ hlj; simp [projDiagMatrix_apply, hlj]
        · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
      · have hfst : (ψ.symm j).fst = j := rfl
        have hortho : (e' i).val (B (ψ.symm j)) = 0 := by
          rw [hfst] at hmem_col
          obtain ⟨z, hz⟩ := hmem_col
          rw [← hz]
          change ((e' i).val * (e' j).val) z = 0
          have hm := congrArg (fun x : Θ.harrisonCenter hd hΘ ↦ x.val z) (he'.ortho (Ne.symm hji))
          simpa using hm
        change (e' i).val (B (ψ.symm j)) r = (P.val * projDiagMatrix k {i}) r j
        rw [hortho, Pi.zero_apply, Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [hji]
        · intro l _ hlj; simp [projDiagMatrix_apply, hlj]
        · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    have hvars : ∀ i : σ, (linearSubst P.val (linearSubst (e i).val f)).vars ⊆ {i} := by
      intro i
      rw [← linearSubst_mul_apply, hconj i, linearSubst_mul_apply]
      exact vars_linearSubst_projDiagMatrix_subset {i} (linearSubst P.val f)
    choose c hc using fun i : σ ↦
      exists_eq_C_mul_X_pow_of_vars_subset_singleton ((hf.linearSubst (e i).val).linearSubst P.val)
        (hvars i)
    refine ⟨P, c, ?_⟩
    have hsum := sum_linearSubst_of_completeOrthogonalIdempotents hd hu hf he
    conv_lhs => rw [← hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hc i

end ProductAndDiagonalizability

/-! ### 2. Concrete Binary Cubic Witnesses and Diagonal Forms -/

section Witnesses

/-- Any explicit diagonal form `∑ i, C (c i) * X i ^ d` is diagonalizable
(`IsDiagonalizableForm`). -/
theorem isDiagonalizableForm_sum_C_mul_X_pow {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    (d : ℕ) (c : σ → k) : (∑ i : σ, C (c i) * X i ^ d).IsDiagonalizableForm d :=
  ⟨1, c, by rw [Units.val_one, linearSubst_one, AlgHom.id_apply]⟩

private lemma isHomogeneous_X_zero_sq_mul_X_one_rat :
    ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1).IsHomogeneous 3 := by
  simpa only [show 2 + 1 = 3 from rfl] using
    ((isHomogeneous_X ℚ (0 : Fin 2)).pow 2).mul (isHomogeneous_X ℚ 1)

/-- The cubic `X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℚ` is nondegenerate (`IsNondegenerateForm`). -/
theorem isNondegenerateForm_X_zero_sq_mul_X_one_rat :
    ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1).IsNondegenerateForm := by
  let h : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 * X 1
  have hhom : h.IsHomogeneous 3 := isHomogeneous_X_zero_sq_mul_X_one_rat
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
  change h.IsNondegenerateForm
  rw [isNondegenerateForm_iff_linearIndependent_pderiv hchar hhom, Fintype.linearIndependent_iff]
  have hp0 : pderiv (0 : Fin 2) h = C 2 * X 0 * X 1 := by
    simp [h, ← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2]; ring
  have hp1 : pderiv (1 : Fin 2) h = X 0 ^ 2 := by
    simp [h]
  intro c hc
  have hcomb :
      (C (c 0) : MvPolynomial (Fin 2) ℚ) * (C 2 * X 0 * X 1) + C (c 1) * X 0 ^ 2 = 0 := by
    simp only [Fin.sum_univ_two, smul_eq_C_mul, hp0, hp1] at hc
    exact hc
  have hc1 : c 1 = 0 := by
    have hev := congrArg (eval ![1, 0]) hcomb
    simpa [one_pow] using hev
  have hc0 : c 0 = 0 := by
    have hev := congrArg (eval ![1, 1]) hcomb
    rw [hc1, map_zero, zero_mul, add_zero] at hev
    simp only [map_mul, map_ofNat, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, mul_one] at hev
    linarith
  intro i; fin_cases i <;> assumption

private lemma eq_zero_or_one_of_isIdempotentElem_X_zero_sq_mul_X_one_rat
    {E : harrisonCenter (by decide : 3 ≤ 3) (by norm_num : IsUnit ((3 : ℕ).factorial : ℚ))
      isHomogeneous_X_zero_sq_mul_X_one_rat}
    (hE : IsIdempotentElem E) : E = 0 ∨ E = 1 := by
  let h : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 * X 1
  have hp00 : pderiv (0 : Fin 2) (pderiv (0 : Fin 2) h) = C 2 * X 1 := by
    simp [h, ← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2]; ring
  have hp01 : pderiv (0 : Fin 2) (pderiv (1 : Fin 2) h) = C 2 * X 0 := by
    simp [h, ← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2]
  have hp10 : pderiv (1 : Fin 2) (pderiv (0 : Fin 2) h) = C 2 * X 0 := by
    rw [pderiv_comm, hp01]
  have hp11 : pderiv (1 : Fin 2) (pderiv (1 : Fin 2) h) = 0 := by
    simp [h]
  have hmem := (mem_harrisonCenter_iff _ _ _).mp E.property
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) ↦ M 0 1) hmem
  change (TauCeti.hessian pderiv h * E.val.map (C : ℚ →+* MvPolynomial (Fin 2) ℚ)) 0 1 =
      (E.valᵀ.map (C : ℚ →+* MvPolynomial (Fin 2) ℚ) * TauCeti.hessian pderiv h) 0 1 at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.hessian_apply, Matrix.map_apply,
    Matrix.transpose_apply, hp00, hp01, hp11, mul_zero, add_zero] at h01
  have hE01 : E.val 0 1 = 0 := by
    have hev := congrArg (eval ![0, 1]) h01
    simp only [map_add, map_mul, map_ofNat, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_C, mul_zero, zero_mul, add_zero, mul_one] at hev
    linarith
  have hEdiag : E.val 1 1 = E.val 0 0 := by
    have hev := congrArg (eval ![1, 0]) h01
    simp only [map_add, map_mul, map_ofNat, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_C, mul_zero, zero_mul, zero_add, mul_one] at hev
    linarith
  have hidem := congrArg Subtype.val hE.eq
  have hm00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) hidem
  have hm10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) hidem
  simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hE01, zero_mul, add_zero,
    hEdiag] at hm00 hm10
  have hcase : E.val 0 0 = 0 ∨ E.val 0 0 = 1 := by
    have hfac : E.val 0 0 * (E.val 0 0 - 1) = 0 := by rw [mul_sub, mul_one, hm00, sub_self]
    rcases mul_eq_zero.mp hfac with hz | h1
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hcase with h0 | h1
  · left
    have hE10 : E.val 1 0 = 0 := by
      rw [h0, mul_zero, zero_mul, add_zero] at hm10
      exact hm10.symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0, hE01, hE10, hEdiag]
  · right
    have hE10 : E.val 1 0 = 0 := by
      rw [h1, mul_one, one_mul] at hm10
      linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, hE01, hE10, hEdiag]

/-- The cubic `X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℚ` is indecomposable
(`IsIndecomposableForm 3`). -/
theorem isIndecomposableForm_X_zero_sq_mul_X_one_rat :
    ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1).IsIndecomposableForm 3 := by
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
  have hnd : ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1).IsNondegenerateForm :=
    isNondegenerateForm_X_zero_sq_mul_X_one_rat
  have hprim : TauCeti.IsPrimitiveIdempotent
      (1 : harrisonCenter (by decide) (isUnit_factorial_iff_ringChar.mpr hchar)
        isHomogeneous_X_zero_sq_mul_X_one_rat) := by
    rw [TauCeti.isPrimitiveIdempotent_one_iff]
    intro E hE
    exact eq_zero_or_one_of_isIdempotentElem_X_zero_sq_mul_X_one_rat hE
  have h1 := (isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent (by decide) hchar
    isHomogeneous_X_zero_sq_mul_X_one_rat hnd IsIdempotentElem.one one_ne_zero).mpr hprim
  simpa only [Subalgebra.coe_one, linearSubst_one, AlgHom.id_apply] using h1

/-- The cubic `X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℚ` is nondegenerate and indecomposable, yet is
not diagonalizable over `ℚ` (`¬ IsDiagonalizableForm 3`). -/
theorem not_isDiagonalizableForm_X_zero_sq_mul_X_one_rat :
    ¬ ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1).IsDiagonalizableForm 3 := by
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
  have hnd : ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1).IsNondegenerateForm :=
    isNondegenerateForm_X_zero_sq_mul_X_one_rat
  rw [isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi (by decide) hchar
    isHomogeneous_X_zero_sq_mul_X_one_rat hnd]
  rintro ⟨Ψ⟩
  let E := Ψ.symm (Pi.single 0 (1 : ℚ))
  have hE : IsIdempotentElem E :=
    ((CompleteOrthogonalIdempotents.single (fun _ : Fin 2 ↦ ℚ)).idem 0).map Ψ.symm.toRingHom
  rcases eq_zero_or_one_of_isIdempotentElem_X_zero_sq_mul_X_one_rat hE with h0 | h1
  · have hv := congrArg (fun x ↦ Ψ x 0) h0
    simp [E] at hv
  · have hv := congrArg (fun x ↦ Ψ x 1) h1
    simp [E] at hv

end Witnesses

end MvPolynomial
