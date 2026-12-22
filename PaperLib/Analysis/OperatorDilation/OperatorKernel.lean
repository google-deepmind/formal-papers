/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Operator-Valued Kernels, Non-Commutative Radon–Nikodym Derivatives, and Scalarization

This module develops positive semidefinite operator-valued kernels `K : Matrix S S (H →L[ℂ] H)`,
their reproducing kernel Hilbert spaces (RKHSs), the non-commutative Radon–Nikodym theorem,
canonical Kolmogorov isometries and unitary equivalences, POVM intersection kernels, and
scalarization on `S × H`:

1. **Finite-section and Gram characterizations**: `OperatorDilation.posSemidef_iff_forall_fin`,
   `OperatorDilation.kernel_le_iff_forall_fin`, `OperatorDilation.posSemidef_conj_comp_adjoint`,
   `OperatorDilation.posSemidef_comp_adjoint`.
2. **RKHS factorization and non-commutative Radon–Nikodym theorem**:
   `OperatorDilation.KernelRKHS`, `OperatorDilation.kernelFactor`,
   `OperatorDilation.kernelFactor_adjoint_comp`, `OperatorDilation.kernelFactor_dense`,
   `OperatorDilation.existsUnique_radonNikodym_of_posSemidef`,
   `OperatorDilation.posSemidef_sub_iff_exists_radonNikodym`,
   `OperatorDilation.isSelfAdjoint_of_radonNikodym`, `OperatorDilation.radonNikodymDeriv` (with full
   order/positivity/uniqueness API), `OperatorDilation.kernelRKHSIsometry`,
   `OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor`, and
   `OperatorDilation.kernelRKHSUnitEquiv`.
3. **POVM intersection kernels and scalarization**:
   `OperatorDilation.PosOpValMeasure.interKernel`,
   `OperatorDilation.PosOpValMeasure.posSemidef_interKernel`,
   `OperatorDilation.scalarizeKernel`, `OperatorDilation.posSemidef_scalarizeKernel_iff`,
   `OperatorDilation.posSemidef_sub_scalarizeKernel_iff`,
   `OperatorDilation.existsUnique_of_bounded_sesquilinear`, and
   `OperatorDilation.scalarizeKernelUnitEquiv`.

## Main declarations

* `OperatorDilation.posSemidef_iff_forall_fin`, `OperatorDilation.kernel_le_iff_forall_fin`,
  `OperatorDilation.posSemidef_conj_comp_adjoint`, `OperatorDilation.posSemidef_comp_adjoint`.
* `OperatorDilation.KernelRKHS`, `OperatorDilation.kernelFactor`,
  `OperatorDilation.kernelFactor_adjoint_comp`, `OperatorDilation.kernelFactor_dense`.
* `OperatorDilation.existsUnique_radonNikodym_of_posSemidef`,
  `OperatorDilation.posSemidef_sub_iff_exists_radonNikodym`,
  `OperatorDilation.isSelfAdjoint_of_radonNikodym`, `OperatorDilation.radonNikodymDeriv`,
  `OperatorDilation.radonNikodymDeriv_nonneg`, `OperatorDilation.radonNikodymDeriv_le_one`,
  `OperatorDilation.radonNikodymDeriv_isPositive`,
  `OperatorDilation.isSelfAdjoint_radonNikodymDeriv`,
  `OperatorDilation.kernelFactor_adjoint_comp_radonNikodymDeriv`,
  `OperatorDilation.eq_radonNikodymDeriv`.
* `OperatorDilation.kernelRKHSIsometry`,
  `OperatorDilation.kernelRKHSIsometry_apply_kernelFactor`,
  `OperatorDilation.kernelRKHSIsometry_comp_kernelFactor`,
  `OperatorDilation.radonNikodymDeriv_eq_adjoint_comp_of_factor`,
  `OperatorDilation.kernelRKHSUnitEquiv`,
  `OperatorDilation.kernelRKHSUnitEquiv_apply_kernelFactor`,
  `OperatorDilation.existsUnique_unitary_of_kernelFactor`.
* `OperatorDilation.PosOpValMeasure.interKernel`,
  `OperatorDilation.PosOpValMeasure.interKernel_apply`,
  `OperatorDilation.PosOpValMeasure.posSemidef_interKernel`.
* `OperatorDilation.scalarizeKernel`, `OperatorDilation.scalarizeKernel_apply`,
  `OperatorDilation.posSemidef_scalarizeKernel_iff`,
  `OperatorDilation.posSemidef_sub_scalarizeKernel_iff`,
  `OperatorDilation.existsUnique_of_bounded_sesquilinear`,
  `OperatorDilation.scalarizeOpKernel`, `OperatorDilation.scalarizeOpKernel_apply`,
  `OperatorDilation.posSemidef_scalarizeOpKernel_iff`,
  `OperatorDilation.scalarizeKernelUnitEquiv`,
  `OperatorDilation.scalarizeKernelUnitEquiv_apply_kernelFactor`.

## References

* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Function Topology
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate

namespace OperatorDilation

section OperatorKernels

variable {S H K' : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K'] [InnerProductSpace ℂ K']

private lemma sum_finset_single_finsupp {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (a : ι → α) (b : ι → M) (g : α → M → ℂ)
    (hg0 : ∀ x, g x 0 = 0) (hgadd : ∀ x m₁ m₂, g x (m₁ + m₂) = g x m₁ + g x m₂) :
    (∑ i ∈ s, Finsupp.single (a i) (b i)).sum g = ∑ i ∈ s, g (a i) (b i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finsupp.sum_add_index' hg0 hgadd, Finsupp.sum_single_index (hg0 _),
      ih, Finset.sum_insert hi]

private lemma finsuppSum_kernel_eq_fin_sum (K : Matrix S S (H →L[ℂ] H))
    (n : ℕ) (s : Fin n → S) (h : Fin n → H) :
    ((∑ i : Fin n, Finsupp.single (s i) (h i)).sum fun x w ↦
      (∑ j : Fin n, Finsupp.single (s j) (h j)).sum fun x' w' ↦ ⟪w, K x x' w'⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
  have hright : ∀ (w : H) (x : S),
      (∑ j : Fin n, Finsupp.single (s j) (h j)).sum (fun x' w' ↦ ⟪w, K x x' w'⟫_ℂ) =
        ∑ j : Fin n, ⟪w, K x (s j) (h j)⟫_ℂ := fun w x ↦
    sum_finset_single_finsupp Finset.univ s h (fun x' w' ↦ ⟪w, K x x' w'⟫_ℂ)
      (fun _ ↦ by simp) (fun _ _ _ ↦ by simp only [map_add, inner_add_right])
  simp_rw [hright]
  exact sum_finset_single_finsupp Finset.univ s h
    (fun x w ↦ ∑ j : Fin n, ⟪w, K x (s j) (h j)⟫_ℂ)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp only [inner_add_left, Finset.sum_add_distrib])

private lemma finsuppSum_kernel_eq_card_sum (K : Matrix S S (H →L[ℂ] H)) (vv : S →₀ H) :
    ∃ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
      (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪w, K x x' w'⟫_ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
  let e : Fin vv.support.card ≃ vv.support :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe vv.support)).symm
  refine ⟨vv.support.card, fun i ↦ (e i : S), fun i ↦ vv (e i), ?_⟩
  simp only [Finsupp.sum]
  rw [← Finset.sum_coe_sort vv.support
    fun x : S ↦ ∑ x' ∈ vv.support, ⟪vv x, K x x' (vv x')⟫_ℂ]
  rw [Fintype.sum_equiv e.symm
    (fun x : vv.support ↦ ∑ x' ∈ vv.support, ⟪vv x, K x x' (vv x')⟫_ℂ)
    (fun i : Fin vv.support.card ↦ ∑ x' ∈ vv.support, ⟪vv (e i), K (e i) x' (vv x')⟫_ℂ)
    (fun x ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort vv.support fun x' : S ↦ ⟪vv (e i), K (e i) x' (vv x')⟫_ℂ]
  exact Fintype.sum_equiv e.symm
    (fun x' : vv.support ↦ ⟪vv (e i), K (e i) x' (vv x')⟫_ℂ)
    (fun j : Fin vv.support.card ↦ ⟪vv (e i), K (e i) (e j) (vv (e j))⟫_ℂ)
    (fun x' ↦ by simp)

private lemma isHermitian_of_forall_fin_nonneg [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hpos : ∀ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ) :
    K.IsHermitian := by
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (K y x u) v]
  have hdiag : ∀ (a : S) (ξ : H), (starRingEnd ℂ) ⟪ξ, K a a ξ⟫_ℂ = ⟪ξ, K a a ξ⟫_ℂ := fun a ξ ↦ by
    have h0 := hpos 1 (fun _ ↦ a) (fun _ ↦ ξ)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h0).2.symm
  have h1 : (starRingEnd ℂ) (⟪u, K x x u⟫_ℂ + ⟪u, K x y v⟫_ℂ + ⟪v, K y x u⟫_ℂ + ⟪v, K y y v⟫_ℂ) =
      ⟪u, K x x u⟫_ℂ + ⟪u, K x y v⟫_ℂ + ⟪v, K y x u⟫_ℂ + ⟪v, K y y v⟫_ℂ := by
    have h0 := hpos 2 ![x, y] ![u, v]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        ⟪(![u, v] : Fin 2 → H) i, K (![x, y] i) (![x, y] j) ((![u, v] : Fin 2 → H) j)⟫_ℂ) =
        ⟪u, K x x u⟫_ℂ + ⟪u, K x y v⟫_ℂ + ⟪v, K y x u⟫_ℂ + ⟪v, K y y v⟫_ℂ := by
      simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hsum] at h0
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h0).2.symm
  have h2 : (starRingEnd ℂ) (⟪u, K x x u⟫_ℂ + Complex.I * ⟪u, K x y v⟫_ℂ -
      Complex.I * ⟪v, K y x u⟫_ℂ + ⟪v, K y y v⟫_ℂ) =
      ⟪u, K x x u⟫_ℂ + Complex.I * ⟪u, K x y v⟫_ℂ -
      Complex.I * ⟪v, K y x u⟫_ℂ + ⟪v, K y y v⟫_ℂ := by
    have h0 := hpos 2 ![x, y] ![u, Complex.I • v]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        ⟪(![u, Complex.I • v] : Fin 2 → H) i,
          K (![x, y] i) (![x, y] j) ((![u, Complex.I • v] : Fin 2 → H) j)⟫_ℂ) =
        ⟪u, K x x u⟫_ℂ + Complex.I * ⟪u, K x y v⟫_ℂ -
        Complex.I * ⟪v, K y x u⟫_ℂ + ⟪v, K y y v⟫_ℂ := by
      simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_smul_left, inner_smul_right, map_smul]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsum] at h0
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h0).2.symm
  simp only [map_add, map_sub, map_mul, Complex.conj_I, hdiag x u, hdiag y v] at h1 h2
  have ha : (starRingEnd ℂ) ⟪u, K x y v⟫_ℂ + (starRingEnd ℂ) ⟪v, K y x u⟫_ℂ =
      ⟪u, K x y v⟫_ℂ + ⟪v, K y x u⟫_ℂ := by linear_combination h1
  have hb : Complex.I * ((starRingEnd ℂ) ⟪v, K y x u⟫_ℂ - (starRingEnd ℂ) ⟪u, K x y v⟫_ℂ) =
      Complex.I * (⟪u, K x y v⟫_ℂ - ⟪v, K y x u⟫_ℂ) := by linear_combination h2
  have hc : (starRingEnd ℂ) ⟪v, K y x u⟫_ℂ - (starRingEnd ℂ) ⟪u, K x y v⟫_ℂ =
      ⟪u, K x y v⟫_ℂ - ⟪v, K y x u⟫_ℂ := mul_left_cancel₀ Complex.I_ne_zero hb
  have hd : (2 : ℂ) * (starRingEnd ℂ) ⟪v, K y x u⟫_ℂ = (2 : ℂ) * ⟪u, K x y v⟫_ℂ := by
    linear_combination ha + hc
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hd

private lemma complex_nonneg_of_hermitian_fin_sum [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hHerm : K.IsHermitian) (n : ℕ) (s : Fin n → S) (h : Fin n → H)
    (hre : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ).re) :
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
  let vv : S →₀ H := ∑ i : Fin n, Finsupp.single (s i) (h i)
  have hsum_eq := finsuppSum_kernel_eq_fin_sum K n s h
  change (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪w, K x x' w'⟫_ℂ) =
    ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ at hsum_eq
  have him : (∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← hsum_eq]
    simp only [Finsupp.sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    have hadj : (K x' x).adjoint = K x x' := hHerm.apply x x'
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hadj]
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

private lemma fin_sum_kernel_nonneg_iff_re_finsuppSum [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hHerm : K.IsHermitian) :
    (∀ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ) ↔
      (∀ vv : S →₀ H,
        0 ≤ RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_ℂ)) := by
  have hinner_eq : ∀ x x' : S, ∀ w w' : H, ⟪K x' x w, w'⟫_ℂ = ⟪w, K x x' w'⟫_ℂ := by
    intro x x' w w'
    have hadj : (K x x').adjoint = K x' x := hHerm.apply x' x
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  constructor
  · intro hpos vv
    obtain ⟨n, s, h, hsum_eq⟩ := finsuppSum_kernel_eq_card_sum K vv
    simp_rw [hinner_eq]
    rw [hsum_eq]
    exact (Complex.nonneg_iff.mp (hpos n s h)).1
  · intro hvv n s h
    refine complex_nonneg_of_hermitian_fin_sum hHerm n s h ?_
    let vv : S →₀ H := ∑ i : Fin n, Finsupp.single (s i) (h i)
    have hsum_eq := finsuppSum_kernel_eq_fin_sum K n s h
    change (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪w, K x x' w'⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ at hsum_eq
    rw [← hsum_eq]
    simp_rw [← hinner_eq]
    exact hvv vv

/-- Finite-section characterization of positive semidefinite operator-valued kernels:
`K : Matrix S S (H →L[ℂ] H)` is positive semidefinite if and only if all finite quadratic forms
`∑ i, ∑ j, ⟪h i, K (s i) (s j) (h j)⟫_ℂ` are nonnegative in `ℂ`. -/
theorem posSemidef_iff_forall_fin [CompleteSpace H] (K : Matrix S S (H →L[ℂ] H)) :
    K.PosSemidef ↔
      ∀ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  exact ⟨fun ⟨hH, hvv⟩ ↦ (fin_sum_kernel_nonneg_iff_re_finsuppSum hH).mpr hvv,
    fun hpos ↦ have hH := isHermitian_of_forall_fin_nonneg hpos
      ⟨hH, (fin_sum_kernel_nonneg_iff_re_finsuppSum hH).mp hpos⟩⟩

/-- Finite-section characterization of the Loewner order `K - L` on Hermitian operator-valued
kernels. -/
theorem kernel_le_iff_forall_fin [CompleteSpace H] {K L : Matrix S S (H →L[ℂ] H)}
    (hK : K.IsHermitian) (hL : L.IsHermitian) :
    (K - L).PosSemidef ↔
      ∀ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
        ∑ i : Fin n, ∑ j : Fin n, ⟪h i, L (s i) (s j) (h j)⟫_ℂ ≤
          ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
  have hKL : (K - L).IsHermitian := hK.sub hL
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  simp only [hKL, true_and, ← fin_sum_kernel_nonneg_iff_re_finsuppSum hKL]
  refine forall₃_congr fun n s h ↦ ?_
  simp only [Matrix.sub_apply, _root_.sub_apply, inner_sub_right,
    Finset.sum_sub_distrib, sub_nonneg]

/-- Any operator-valued kernel of the form `s, t ↦ (V s)† ∘L Γ ∘L V t` with `0 ≤ Γ` is
positive semidefinite. -/
theorem posSemidef_conj_comp_adjoint [CompleteSpace H] [CompleteSpace K']
    (V : S → H →L[ℂ] K') {Γ : K' →L[ℂ] K'} (hΓ : 0 ≤ Γ) :
    (Matrix.of fun s t ↦ (V s).adjoint ∘L Γ ∘L V t).PosSemidef := by
  rw [posSemidef_iff_forall_fin]
  intro n s h
  simp only [Matrix.of_apply]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      ⟪h i, ((V (s i)).adjoint ∘L Γ ∘L V (s j)) (h j)⟫_ℂ) =
      ⟪∑ i : Fin n, V (s i) (h i), Γ (∑ j : Fin n, V (s j) (h j))⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ← inner_sum, ← map_sum, ← sum_inner]
  rw [hsum]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hΓ).inner_nonneg_right _

/-- Any operator-valued Gram kernel `s, t ↦ (V s)† ∘L V t` is positive semidefinite. -/
theorem posSemidef_comp_adjoint [CompleteSpace H] [CompleteSpace K'] (V : S → H →L[ℂ] K') :
    (Matrix.of fun s t ↦ (V s).adjoint ∘L V t).PosSemidef := by
  have h1 : (0 : K' →L[ℂ] K') ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hcomp : (Matrix.of fun s t ↦ (V s).adjoint ∘L V t) =
      Matrix.of fun s t ↦ (V s).adjoint ∘L (1 : K' →L[ℂ] K') ∘L V t := by
    ext s t v; simp
  rw [hcomp]
  exact posSemidef_conj_comp_adjoint V h1

/-! ### RKHS factorization and non-commutative Radon–Nikodym theorem -/

/-- The reproducing kernel Hilbert space associated with a positive semidefinite
operator-valued kernel `K : Matrix S S (H →L[ℂ] H)`. -/
@[expose] def KernelRKHS [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) : Type _ :=
  let : Fact K.PosSemidef := ⟨hK⟩
  RKHS.OfKernel K

namespace KernelRKHS

/-- Normed additive commutative group structure on `KernelRKHS hK`. -/
noncomputable instance instNormedAddCommGroup [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) : NormedAddCommGroup (KernelRKHS hK) :=
  let : Fact K.PosSemidef := ⟨hK⟩
  inferInstanceAs (NormedAddCommGroup (RKHS.OfKernel K))

/-- Complex inner product space structure on `KernelRKHS hK`. -/
noncomputable instance instInnerProductSpace [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) : InnerProductSpace ℂ (KernelRKHS hK) :=
  let : Fact K.PosSemidef := ⟨hK⟩
  inferInstanceAs (InnerProductSpace ℂ (RKHS.OfKernel K))

/-- Completeness of `KernelRKHS hK`. -/
noncomputable instance instCompleteSpace [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) : CompleteSpace (KernelRKHS hK) :=
  let : Fact K.PosSemidef := ⟨hK⟩
  inferInstanceAs (CompleteSpace (RKHS.OfKernel K))

/-- Reproducing kernel Hilbert space structure on `KernelRKHS hK` with kernel `K`. -/
@[no_expose] noncomputable instance instRKHS [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) : RKHS ℂ (KernelRKHS hK) S H :=
  let : Fact K.PosSemidef := ⟨hK⟩
  inferInstanceAs (RKHS ℂ (RKHS.OfKernel K) S H)

end KernelRKHS

/-- The canonical factorization map `kernelFactor hK s : H →L[ℂ] KernelRKHS hK` given by
the reproducing kernel operator `RKHS.kerFun (KernelRKHS hK) s`. -/
@[expose] noncomputable def kernelFactor [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) (s : S) : H →L[ℂ] KernelRKHS hK :=
  RKHS.kerFun (KernelRKHS hK) s

/-- Reproducing factorization identity: `(kernelFactor hK s)† ∘L kernelFactor hK t = K s t`. -/
@[simp]
theorem kernelFactor_adjoint_comp [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) (s t : S) :
    (kernelFactor hK s).adjoint ∘L kernelFactor hK t = K s t := by
  let : Fact K.PosSemidef := ⟨hK⟩
  change (RKHS.kerFun (RKHS.OfKernel K) s).adjoint ∘L RKHS.kerFun (RKHS.OfKernel K) t = K s t
  rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]

/-- The span of the vectors `kernelFactor hK s h` is dense in `KernelRKHS hK`. -/
theorem kernelFactor_dense [CompleteSpace H] {K : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) :
    Submodule.topologicalClosure (Submodule.span ℂ {kernelFactor hK s h | (s : S) (h : H)}) =
      ⊤ :=
  RKHS.kerFun_dense (KernelRKHS hK)

private lemma inner_finsuppSum_kerFun [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [RKHS ℂ E S H] (f : S × H →₀ ℂ) :
    let eE : (S × H →₀ ℂ) →ₗ[ℂ] E :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ RKHS.kerFun E p.1 p.2
    ⟪eE f, eE f⟫_ℂ =
      f.sum fun p c ↦ f.sum fun q d ↦ star c * d * ⟪p.2, RKHS.kernel E p.1 q.1 q.2⟫_ℂ := by
  intro eE
  simp only [eE, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply]
  have hin : ⟪RKHS.kerFun E p.1 p.2, RKHS.kerFun E q.1 q.2⟫_ℂ =
      ⟪p.2, RKHS.kernel E p.1 q.1 q.2⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      RKHS.kernel_apply]
  rw [hin, ← mul_assoc, mul_comm (f q) (star (f p))]

private lemma exists_contraction_rkhs [CompleteSpace H]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [RKHS ℂ E S H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [RKHS ℂ F S H] (hEF : (RKHS.kernel E - RKHS.kernel F).PosSemidef) :
    ∃ T : E →L[ℂ] F, ‖T‖ ≤ 1 ∧ ∀ t : S, T ∘L RKHS.kerFun E t = RKHS.kerFun F t := by
  let eE : (S × H →₀ ℂ) →ₗ[ℂ] E :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ RKHS.kerFun E p.1 p.2
  let eF : (S × H →₀ ℂ) →ₗ[ℂ] F :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ RKHS.kerFun F p.1 p.2
  have hdense : DenseRange eE := by
    change Dense (LinearMap.range eE : Set E)
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hrange : LinearMap.range eE =
        Submodule.span ℂ {RKHS.kerFun E s h | (s : S) (h : H)} := by
      rw [Finsupp.range_linearCombination]; congr 1; ext x; simp
    rw [hrange]; exact RKHS.kerFun_dense E
  have hbound : ∀ f : S × H →₀ ℂ, ‖eF f‖ ≤ 1 * ‖eE f‖ := fun f ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_finsuppSum_kerFun (E := E) f, inner_finsuppSum_kerFun (E := F) f,
      ← sub_nonneg, ← map_sub]
    have hdiff : (f.sum fun p c ↦ f.sum fun q d ↦
        star c * d * ⟪p.2, RKHS.kernel E p.1 q.1 q.2⟫_ℂ) -
        (f.sum fun p c ↦ f.sum fun q d ↦
          star c * d * ⟪p.2, RKHS.kernel F p.1 q.1 q.2⟫_ℂ) =
        f.sum fun p c ↦ f.sum fun q d ↦
          star c * d * ⟪p.2, (RKHS.kernel E - RKHS.kernel F) p.1 q.1 q.2⟫_ℂ := by
      simp only [Finsupp.sum, ← Finset.sum_sub_distrib, ← mul_sub, Matrix.sub_apply,
        _root_.sub_apply, inner_sub_right]
    rw [hdiff]
    have hre := hEF.re_sum_kernel f
    have hinner : ∀ p q : S × H,
        ⟪(RKHS.kernel E - RKHS.kernel F) q.1 p.1 p.2, q.2⟫_ℂ =
          ⟪p.2, (RKHS.kernel E - RKHS.kernel F) p.1 q.1 q.2⟫_ℂ := fun p q ↦ by
      have hadj : ((RKHS.kernel E - RKHS.kernel F) p.1 q.1).adjoint =
          (RKHS.kernel E - RKHS.kernel F) q.1 p.1 := hEF.isHermitian.apply q.1 p.1
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    simp_rw [starRingEnd_apply, hinner] at hre
    exact hre
  refine ⟨eF.extendOfNorm eE, LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound,
    fun t ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  simpa [eE, eF] using
    LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ (Finsupp.single (t, v) (1 : ℂ))

private lemma adjoint_comp_self_le_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F) (hT : ‖T‖ ≤ 1) :
    0 ≤ T.adjoint ∘L T ∧ T.adjoint ∘L T ≤ 1 := by
  have h0 : 0 ≤ T.adjoint ∘L T := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  refine ⟨h0, ?_⟩
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(ContinuousLinearMap.isPositive_one (E := E) (𝕜 := ℂ)).isSelfAdjoint.sub
    h0.isSelfAdjoint, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply, _root_.one_apply_eq_self,
    inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [one_mul] using T.le_of_opNorm_le hT x) 2

private lemma eq_zero_of_inner_kerFun_eq_zero [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [RKHS ℂ E S H] (A : E →L[ℂ] E)
    (h0 : ∀ (s t : S) (u v : H), ⟪RKHS.kerFun E s u, A (RKHS.kerFun E t v)⟫_ℂ = 0) :
    A = 0 := by
  have hAadj0 : ∀ (s : S) (u : H), A.adjoint (RKHS.kerFun E s u) = 0 := fun s u ↦ by
    let G : Set E := {RKHS.kerFun E t v | (t : S) (v : H)}
    have horth : A.adjoint (RKHS.kerFun E s u) ∈ (Submodule.span ℂ G)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction (p := fun y _ ↦ ⟪y, A.adjoint (RKHS.kerFun E s u)⟫_ℂ = 0)
        ?_ (inner_zero_left _) (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by rw [inner_add_left, hy₁, hy₂, add_zero])
        (fun c y₁ _ hy₁ ↦ by rw [inner_smul_left, hy₁, mul_zero]) hy
      rintro _ ⟨t, v, rfl⟩
      rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_left, h0 s t u v, map_zero]
    rw [← Submodule.orthogonal_closure, RKHS.kerFun_dense E,
      Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact horth
  have hclosed : IsClosed (A.adjoint.ker : Set E) := A.adjoint.isClosed_ker
  have hker : (⊤ : Submodule ℂ E) ≤ A.adjoint.ker := by
    rw [← RKHS.kerFun_dense E]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨s, u, rfl⟩; exact LinearMap.mem_ker.mpr (hAadj0 s u)
  have hAdj_zero : A.adjoint = 0 :=
    ContinuousLinearMap.ext fun x ↦ LinearMap.mem_ker.mp (hker trivial)
  simpa only [ContinuousLinearMap.adjoint_adjoint, map_zero] using
    congrArg ContinuousLinearMap.adjoint hAdj_zero

private theorem existsUnique_radonNikodym_aux [CompleteSpace H]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [RKHS ℂ E S H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [RKHS ℂ F S H] (hEF : (RKHS.kernel E - RKHS.kernel F).PosSemidef) :
    ∃! Γ : E →L[ℂ] E,
      0 ≤ Γ ∧ Γ ≤ 1 ∧ ∀ s t, (RKHS.kerFun E s).adjoint ∘L Γ ∘L RKHS.kerFun E t =
        RKHS.kernel F s t := by
  obtain ⟨T, hT_norm, hT_fac⟩ := exists_contraction_rkhs (E := E) (F := F) hEF
  obtain ⟨hΓ0, hΓ1⟩ := adjoint_comp_self_le_one T hT_norm
  let Γ : E →L[ℂ] E := T.adjoint ∘L T
  have hΓfac : ∀ s t, (RKHS.kerFun E s).adjoint ∘L Γ ∘L RKHS.kerFun E t =
      RKHS.kernel F s t := fun s t ↦ by
    calc
      (RKHS.kerFun E s).adjoint ∘L (T.adjoint ∘L T) ∘L RKHS.kerFun E t
          = ((RKHS.kerFun E s).adjoint ∘L T.adjoint) ∘L (T ∘L RKHS.kerFun E t) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (T ∘L RKHS.kerFun E s).adjoint ∘L (T ∘L RKHS.kerFun E t) := by
            rw [ContinuousLinearMap.adjoint_comp]
      _ = (RKHS.kerFun F s).adjoint ∘L RKHS.kerFun F t := by rw [hT_fac s, hT_fac t]
      _ = RKHS.kernel F s t := (RKHS.kernel_apply F s t).symm
  refine ⟨Γ, ⟨hΓ0, hΓ1, hΓfac⟩, fun Γ' ⟨_, _, hΓ'fac⟩ ↦ ?_⟩
  refine sub_eq_zero.mp (eq_zero_of_inner_kerFun_eq_zero (E := E) (Γ' - Γ) fun s t u v ↦ ?_)
  simp only [_root_.sub_apply, inner_sub_right]
  have h1 : (RKHS.kerFun E s).adjoint (Γ' (RKHS.kerFun E t v)) = RKHS.kernel F s t v := by
    simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hΓ'fac s t) v
  have h2 : (RKHS.kerFun E s).adjoint (Γ (RKHS.kerFun E t v)) = RKHS.kernel F s t v := by
    simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hΓfac s t) v
  rw [← ContinuousLinearMap.adjoint_inner_right, h1,
    ← ContinuousLinearMap.adjoint_inner_right, h2, sub_self]

/-- **Non-commutative Radon–Nikodym theorem for operator-valued kernels.** If `K` and `L` are
positive semidefinite `H →L[ℂ] H`-valued kernels with `(K - L).PosSemidef`, then there exists a
unique contraction `0 ≤ Γ ≤ 1` on `KernelRKHS hK` satisfying
`(kernelFactor hK s)† ∘L Γ ∘L kernelFactor hK t = L s t` for all `s, t : S`. -/
theorem existsUnique_radonNikodym_of_posSemidef [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) :
    ∃! Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK,
      0 ≤ Γ ∧ Γ ≤ 1 ∧ ∀ s t, (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t = L s t := by
  have hEK : RKHS.kernel (KernelRKHS hK) = K := Matrix.ext fun s t ↦ by
    rw [RKHS.kernel_apply]; exact kernelFactor_adjoint_comp hK s t
  have hFL : RKHS.kernel (KernelRKHS hL) = L := Matrix.ext fun s t ↦ by
    rw [RKHS.kernel_apply]; exact kernelFactor_adjoint_comp hL s t
  rw [← hEK, ← hFL] at hKL
  simpa only [kernelFactor, hFL] using
    existsUnique_radonNikodym_aux (E := KernelRKHS hK) (F := KernelRKHS hL) hKL

/-- Equivalence between Loewner domination `(K - L).PosSemidef` and existence of a contraction
`0 ≤ Γ ≤ 1` on `KernelRKHS hK` factoring `L` through `kernelFactor hK`. -/
theorem posSemidef_sub_iff_exists_radonNikodym [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef) :
    (K - L).PosSemidef ↔
      ∃ Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK,
        0 ≤ Γ ∧ Γ ≤ 1 ∧ ∀ s t, (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t = L s t := by
  constructor
  · intro hKL
    exact (existsUnique_radonNikodym_of_posSemidef hK hL hKL).exists
  · rintro ⟨Γ, _, hΓ1, hfac⟩
    have hdiff : K - L = Matrix.of fun s t ↦
        (kernelFactor hK s).adjoint ∘L (1 - Γ) ∘L kernelFactor hK t := by
      ext s t v
      simp only [Matrix.sub_apply, Matrix.of_apply, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_sub, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, _root_.one_apply_eq_self]
      have hk : ((kernelFactor hK s).adjoint ∘L kernelFactor hK t) v = K s t v :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) (kernelFactor_adjoint_comp hK s t)
      have hl : ((kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t) v = L s t v :=
        congrArg (fun T : H →L[ℂ] H ↦ T v) (hfac s t)
      simp only [ContinuousLinearMap.comp_apply] at hk hl
      rw [hk, hl]
    rw [hdiff]
    exact posSemidef_conj_comp_adjoint (kernelFactor hK) (sub_nonneg.mpr hΓ1)

/-- Any non-commutative Radon–Nikodym derivative `Γ` for `L ≤ K` is positive and self-adjoint. -/
theorem isSelfAdjoint_of_radonNikodym [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef)
    {Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK}
    (hΓ : 0 ≤ Γ ∧ Γ ≤ 1 ∧
      ∀ s t, (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t = L s t) :
    Γ.IsPositive ∧ IsSelfAdjoint Γ := by
  have hpos : Γ.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hΓ.1
  exact ⟨hpos, hpos.isSelfAdjoint⟩

/-- The canonical non-commutative Radon–Nikodym derivative `dL / dK` on `KernelRKHS hK`
for positive semidefinite kernels `L ≤ K`. -/
noncomputable def radonNikodymDeriv [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) : KernelRKHS hK →L[ℂ] KernelRKHS hK :=
  (existsUnique_radonNikodym_of_posSemidef hK hL hKL).choose

private lemma radonNikodymDeriv_spec [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) :
    0 ≤ radonNikodymDeriv hK hL hKL ∧ radonNikodymDeriv hK hL hKL ≤ 1 ∧
      ∀ s t, (kernelFactor hK s).adjoint ∘L radonNikodymDeriv hK hL hKL ∘L kernelFactor hK t =
        L s t :=
  (existsUnique_radonNikodym_of_posSemidef hK hL hKL).choose_spec.1

/-- Nonnegativity of `radonNikodymDeriv hK hL hKL` in the Loewner order. -/
theorem radonNikodymDeriv_nonneg [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) :
    0 ≤ radonNikodymDeriv hK hL hKL :=
  (radonNikodymDeriv_spec hK hL hKL).1

/-- Contraction bound `radonNikodymDeriv hK hL hKL ≤ 1` in the Loewner order. -/
theorem radonNikodymDeriv_le_one [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) :
    radonNikodymDeriv hK hL hKL ≤ 1 :=
  (radonNikodymDeriv_spec hK hL hKL).2.1

/-- Positivity of `radonNikodymDeriv hK hL hKL`. -/
theorem radonNikodymDeriv_isPositive [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) :
    (radonNikodymDeriv hK hL hKL).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (radonNikodymDeriv_nonneg hK hL hKL)

/-- Self-adjointness of `radonNikodymDeriv hK hL hKL`. -/
theorem isSelfAdjoint_radonNikodymDeriv [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) :
    IsSelfAdjoint (radonNikodymDeriv hK hL hKL) :=
  (radonNikodymDeriv_isPositive hK hL hKL).isSelfAdjoint

/-- Reproducing factorization identity for `radonNikodymDeriv hK hL hKL`. -/
@[simp]
theorem kernelFactor_adjoint_comp_radonNikodymDeriv [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) (s t : S) :
    (kernelFactor hK s).adjoint ∘L radonNikodymDeriv hK hL hKL ∘L kernelFactor hK t = L s t :=
  (radonNikodymDeriv_spec hK hL hKL).2.2 s t

/-- Uniqueness characterization of `radonNikodymDeriv hK hL hKL`: any operator `0 ≤ Γ ≤ 1`
factoring `L` through `kernelFactor hK` equals `radonNikodymDeriv hK hL hKL`. -/
theorem eq_radonNikodymDeriv [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (K - L).PosSemidef) {Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK}
    (h0 : 0 ≤ Γ) (h1 : Γ ≤ 1)
    (hfac : ∀ s t, (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t = L s t) :
    Γ = radonNikodymDeriv hK hL hKL :=
  (existsUnique_radonNikodym_of_posSemidef hK hL hKL).choose_spec.2 Γ ⟨h0, h1, hfac⟩

/-! ### Canonical Kolmogorov isometries and unitary equivalences -/

private noncomputable def kernelRKHSIsometryCLM [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (_hW : ∀ s t, (W s).adjoint ∘L W t = K s t) :
    KernelRKHS hK →L[ℂ] K' :=
  let e₁ : (S × H →₀ ℂ) →ₗ[ℂ] KernelRKHS hK :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
  let e₂ : (S × H →₀ ℂ) →ₗ[ℂ] K' :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ W p.1 p.2
  e₂.extendOfNorm e₁

private lemma kernelRKHSIsometryCLM_isometry [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t) :
    (∀ x : KernelRKHS hK, ‖kernelRKHSIsometryCLM hK W hW x‖ = ‖x‖) ∧
      (∀ (s : S) (h : H), kernelRKHSIsometryCLM hK W hW (kernelFactor hK s h) = W s h) := by
  let e₁ : (S × H →₀ ℂ) →ₗ[ℂ] KernelRKHS hK :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
  let e₂ : (S × H →₀ ℂ) →ₗ[ℂ] K' :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ W p.1 p.2
  have hinner : ∀ f : S × H →₀ ℂ, ⟪e₂ f, e₂ f⟫_ℂ = ⟪e₁ f, e₁ f⟫_ℂ := fun f ↦ by
    simp only [e₁, e₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum (E := K'), inner_sum (E := KernelRKHS hK)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply]
    have h1 : ⟪W p.1 p.2, W q.1 q.2⟫_ℂ = ⟪p.2, K p.1 q.1 q.2⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hW]
    have h2 : ⟪kernelFactor hK p.1 p.2, kernelFactor hK q.1 q.2⟫_ℂ = ⟪p.2, K p.1 q.1 q.2⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        kernelFactor_adjoint_comp]
    rw [h1, h2]
  have hnorm_f : ∀ f : S × H →₀ ℂ, ‖e₂ f‖ = ‖e₁ f‖ := fun f ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hre := congrArg RCLike.re (hinner f)
    simpa only [norm_sq_eq_re_inner (𝕜 := ℂ)] using hre
  have hdense : DenseRange e₁ := by
    change Dense (LinearMap.range e₁ : Set (KernelRKHS hK))
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hrange : LinearMap.range e₁ =
        Submodule.span ℂ {kernelFactor hK s h | (s : S) (h : H)} := by
      rw [Finsupp.range_linearCombination]; congr 1; ext x; simp
    rw [hrange]
    exact kernelFactor_dense hK
  have hle : ∀ f : S × H →₀ ℂ, ‖e₂ f‖ ≤ 1 * ‖e₁ f‖ := fun f ↦ by rw [one_mul, hnorm_f f]
  have hext_eq : ∀ f : S × H →₀ ℂ, kernelRKHSIsometryCLM hK W hW (e₁ f) = e₂ f :=
    LinearMap.extendOfNorm_eq hdense ⟨1, hle⟩
  refine ⟨fun x ↦ ?_, fun s h ↦ ?_⟩
  · have hclosed : IsClosed {x : KernelRKHS hK | ‖kernelRKHSIsometryCLM hK W hW x‖ = ‖x‖} :=
      isClosed_eq (kernelRKHSIsometryCLM hK W hW).continuous.norm continuous_norm
    exact hdense.induction_on x hclosed fun f ↦ by rw [hext_eq f, hnorm_f f]
  · simpa [e₁, e₂] using hext_eq (Finsupp.single (s, h) (1 : ℂ))

/-- Canonical linear isometry `KernelRKHS hK →ₗᵢ[ℂ] K'` into any Hilbert space `K'` carrying a
Kolmogorov factorization `W : S → H →L[ℂ] K'` with `(W s)† ∘L W t = K s t`. -/
noncomputable def kernelRKHSIsometry [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t) :
    KernelRKHS hK →ₗᵢ[ℂ] K' where
  toLinearMap := (kernelRKHSIsometryCLM hK W hW).toLinearMap
  norm_map' := (kernelRKHSIsometryCLM_isometry hK W hW).1

/-- Evaluation of `kernelRKHSIsometry hK W hW` on reproducing kernel vectors
`kernelFactor hK s h`. -/
@[simp]
theorem kernelRKHSIsometry_apply_kernelFactor [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t) (s : S) (h : H) :
    kernelRKHSIsometry hK W hW (kernelFactor hK s h) = W s h :=
  (kernelRKHSIsometryCLM_isometry hK W hW).2 s h

/-- Composition of `kernelRKHSIsometry hK W hW` with `kernelFactor hK s` recovers `W s`. -/
theorem kernelRKHSIsometry_comp_kernelFactor [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t) (s : S) :
    (kernelRKHSIsometry hK W hW).toContinuousLinearMap ∘L kernelFactor hK s = W s :=
  ContinuousLinearMap.ext fun h ↦ kernelRKHSIsometry_apply_kernelFactor hK W hW s h

/-- If `K s t = (W s)† ∘L W t` and `L s t = (W s)† ∘L Γ₀ ∘L W t` for a contraction `0 ≤ Γ₀ ≤ 1`
on `K'`, then `radonNikodymDeriv hK hL hKL` is the isometric compression
`ι† ∘L Γ₀ ∘L ι` along `ι = kernelRKHSIsometry hK W hW`. -/
theorem radonNikodymDeriv_eq_adjoint_comp_of_factor [CompleteSpace H]
    {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (hL : L.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t)
    {Γ₀ : K' →L[ℂ] K'} (h0 : 0 ≤ Γ₀) (h1 : Γ₀ ≤ 1)
    (hΓ₀ : ∀ s t, (W s).adjoint ∘L Γ₀ ∘L W t = L s t) :
    ∃ hKL : (K - L).PosSemidef,
      radonNikodymDeriv hK hL hKL =
        (kernelRKHSIsometry hK W hW).toContinuousLinearMap.adjoint ∘L Γ₀ ∘L
          (kernelRKHSIsometry hK W hW).toContinuousLinearMap := by
  let ι := kernelRKHSIsometry hK W hW
  let Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK :=
    ι.toContinuousLinearMap.adjoint ∘L Γ₀ ∘L ι.toContinuousLinearMap
  have hΓ_pos : Γ.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · change IsSelfAdjoint (ι.toContinuousLinearMap.adjoint ∘L Γ₀ ∘L ι.toContinuousLinearMap)
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.comp_assoc]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        LinearIsometry.coe_toContinuousLinearMap, ← inner_conj_symm, RCLike.conj_re]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).re_inner_nonneg_right (ι x)
  have hΓ0 : 0 ≤ Γ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hΓ_pos
  have hΓ1 : Γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(ContinuousLinearMap.isPositive_one (E := KernelRKHS hK) (𝕜 := ℂ)).isSelfAdjoint.sub
      hΓ_pos.isSelfAdjoint, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply, _root_.one_apply_eq_self,
      inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      sub_nonneg]
    have hle_x : RCLike.re ⟪Γ₀ (ι x), ι x⟫_ℂ ≤ RCLike.re ⟪ι x, ι x⟫_ℂ := by
      have hsub := h1.re_inner_nonneg_left (ι x)
      rw [_root_.sub_apply, _root_.one_apply_eq_self, inner_sub_left, map_sub, sub_nonneg] at hsub
      exact hsub
    have hnorm_x : RCLike.re ⟪ι x, ι x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, ι.norm_map x]
    exact hle_x.trans_eq hnorm_x
  have hfac : ∀ s t, (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t = L s t := fun s t ↦ by
    calc (kernelFactor hK s).adjoint ∘L
          (ι.toContinuousLinearMap.adjoint ∘L Γ₀ ∘L ι.toContinuousLinearMap) ∘L kernelFactor hK t
        = (ι.toContinuousLinearMap ∘L kernelFactor hK s).adjoint ∘L Γ₀ ∘L
            (ι.toContinuousLinearMap ∘L kernelFactor hK t) := by
          simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
      _ = (W s).adjoint ∘L Γ₀ ∘L W t := by
          rw [kernelRKHSIsometry_comp_kernelFactor, kernelRKHSIsometry_comp_kernelFactor]
      _ = L s t := hΓ₀ s t
  have hKL : (K - L).PosSemidef :=
    (posSemidef_sub_iff_exists_radonNikodym hK hL).mpr ⟨Γ, hΓ0, hΓ1, hfac⟩
  exact ⟨hKL, (eq_radonNikodymDeriv hK hL hKL hΓ0 hΓ1 hfac).symm⟩

private lemma norm_finsuppSum_kerFun_eq [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t) (f : S × H →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun p : S × H ↦ kernelFactor hK p.1 p.2) f‖ =
      ‖Finsupp.linearCombination ℂ (fun p : S × H ↦ W p.1 p.2) f‖ := by
  let e₁ := Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
  let e₂ := Finsupp.linearCombination ℂ fun p : S × H ↦ W p.1 p.2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hin : ⟪e₁ f, e₁ f⟫_ℂ = ⟪e₂ f, e₂ f⟫_ℂ := by
    simp only [e₁, e₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum (E := KernelRKHS hK), inner_sum (E := K')]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      kernelFactor_adjoint_comp, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, hW]
  simpa only [norm_sq_eq_re_inner (𝕜 := ℂ)] using congrArg RCLike.re hin

private lemma kernelRKHSIsometry_linearCombination [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t) (f : S × H →₀ ℂ) :
    kernelRKHSIsometry hK W hW
      (Finsupp.linearCombination ℂ (fun p : S × H ↦ kernelFactor hK p.1 p.2) f) =
      Finsupp.linearCombination ℂ (fun p : S × H ↦ W p.1 p.2) f := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    kernelRKHSIsometry_apply_kernelFactor]

/-- Canonical unitary equivalence `KernelRKHS hK ≃ₗᵢ[ℂ] K'` onto any minimal Kolmogorov
factorization `(K', W)` with `dense span {W s h}`. -/
noncomputable def kernelRKHSUnitEquiv [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t)
    (hW_dense : Submodule.topologicalClosure (Submodule.span ℂ {W s h | (s : S) (h : H)}) = ⊤) :
    KernelRKHS hK ≃ₗᵢ[ℂ] K' where
  toLinearMap := (kernelRKHSIsometry hK W hW).toLinearMap
  invFun :=
    let eK : (S × H →₀ ℂ) →ₗ[ℂ] KernelRKHS hK :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
    let eW : (S × H →₀ ℂ) →ₗ[ℂ] K' :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ W p.1 p.2
    eK.extendOfNorm eW
  left_inv x := by
    dsimp only
    let eK : (S × H →₀ ℂ) →ₗ[ℂ] KernelRKHS hK :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
    let eW : (S × H →₀ ℂ) →ₗ[ℂ] K' :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ W p.1 p.2
    have hdenseK : DenseRange eK := by
      change Dense (LinearMap.range eK : Set (KernelRKHS hK))
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      have hrange : LinearMap.range eK =
          Submodule.span ℂ {kernelFactor hK s h | (s : S) (h : H)} := by
        rw [Finsupp.range_linearCombination]; congr 1; ext z; simp
      rw [hrange]; exact kernelFactor_dense hK
    have hdenseW : DenseRange eW := by
      change Dense (LinearMap.range eW : Set K')
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      have hrange : LinearMap.range eW = Submodule.span ℂ {W s h | (s : S) (h : H)} := by
        rw [Finsupp.range_linearCombination]; congr 1; ext z; simp
      rw [hrange]; exact hW_dense
    have hle : ∀ f : S × H →₀ ℂ, ‖eK f‖ ≤ 1 * ‖eW f‖ :=
      fun f ↦ by rw [one_mul, norm_finsuppSum_kerFun_eq hK W hW f]
    have hclosed : IsClosed
        {z : KernelRKHS hK | eK.extendOfNorm eW (kernelRKHSIsometry hK W hW z) = z} :=
      isClosed_eq ((eK.extendOfNorm eW).continuous.comp
        (kernelRKHSIsometry hK W hW).continuous) continuous_id
    refine hdenseK.induction_on x hclosed fun f ↦ ?_
    have hcoe : (kernelRKHSIsometry hK W hW).toFun = kernelRKHSIsometry hK W hW := rfl
    rw [hcoe, kernelRKHSIsometry_linearCombination hK W hW f,
      LinearMap.extendOfNorm_eq hdenseW ⟨1, hle⟩ f]
  right_inv y := by
    dsimp only
    let eK : (S × H →₀ ℂ) →ₗ[ℂ] KernelRKHS hK :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
    let eW : (S × H →₀ ℂ) →ₗ[ℂ] K' :=
      Finsupp.linearCombination ℂ fun p : S × H ↦ W p.1 p.2
    have hdenseW : DenseRange eW := by
      change Dense (LinearMap.range eW : Set K')
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      have hrange : LinearMap.range eW = Submodule.span ℂ {W s h | (s : S) (h : H)} := by
        rw [Finsupp.range_linearCombination]; congr 1; ext z; simp
      rw [hrange]; exact hW_dense
    have hle : ∀ f : S × H →₀ ℂ, ‖eK f‖ ≤ 1 * ‖eW f‖ :=
      fun f ↦ by rw [one_mul, norm_finsuppSum_kerFun_eq hK W hW f]
    have hclosed : IsClosed
        {z : K' | kernelRKHSIsometry hK W hW (eK.extendOfNorm eW z) = z} :=
      isClosed_eq ((kernelRKHSIsometry hK W hW).continuous.comp
        (eK.extendOfNorm eW).continuous) continuous_id
    refine hdenseW.induction_on y hclosed fun f ↦ ?_
    have hcoe : (kernelRKHSIsometry hK W hW).toFun = kernelRKHSIsometry hK W hW := rfl
    rw [hcoe, LinearMap.extendOfNorm_eq hdenseW ⟨1, hle⟩ f,
      kernelRKHSIsometry_linearCombination hK W hW f]
  norm_map' := (kernelRKHSIsometry hK W hW).norm_map

/-- Evaluation of `kernelRKHSUnitEquiv` on reproducing kernel vectors `kernelFactor hK s h`. -/
@[simp]
theorem kernelRKHSUnitEquiv_apply_kernelFactor [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t)
    (hW_dense : Submodule.topologicalClosure (Submodule.span ℂ {W s h | (s : S) (h : H)}) = ⊤)
    (s : S) (h : H) :
    kernelRKHSUnitEquiv hK W hW hW_dense (kernelFactor hK s h) = W s h :=
  kernelRKHSIsometry_apply_kernelFactor hK W hW s h

/-- Uniqueness of the unitary operator intertwining two minimal Kolmogorov factorizations. -/
theorem existsUnique_unitary_of_kernelFactor [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) [CompleteSpace K']
    (W : S → H →L[ℂ] K') (hW : ∀ s t, (W s).adjoint ∘L W t = K s t)
    (hW_dense : Submodule.topologicalClosure (Submodule.span ℂ {W s h | (s : S) (h : H)}) = ⊤) :
    ∃! U : KernelRKHS hK ≃ₗᵢ[ℂ] K',
      ∀ (s : S) (h : H), U (kernelFactor hK s h) = W s h := by
  refine ⟨kernelRKHSUnitEquiv hK W hW hW_dense,
    kernelRKHSUnitEquiv_apply_kernelFactor hK W hW hW_dense, fun U' hU' ↦ ?_⟩
  ext x
  let eK : (S × H →₀ ℂ) →ₗ[ℂ] KernelRKHS hK :=
    Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFactor hK p.1 p.2
  have hdenseK : DenseRange eK := by
    change Dense (LinearMap.range eK : Set (KernelRKHS hK))
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hrange : LinearMap.range eK =
        Submodule.span ℂ {kernelFactor hK s h | (s : S) (h : H)} := by
      rw [Finsupp.range_linearCombination]; congr 1; ext z; simp
    rw [hrange]; exact kernelFactor_dense hK
  have hclosed : IsClosed
      {z : KernelRKHS hK | U' z = kernelRKHSUnitEquiv hK W hW hW_dense z} :=
    isClosed_eq U'.continuous (kernelRKHSUnitEquiv hK W hW hW_dense).continuous
  refine hdenseK.induction_on x hclosed fun f ↦ ?_
  simp only [eK, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hU',
    kernelRKHSUnitEquiv_apply_kernelFactor]

end OperatorKernels

section IntersectionAndScalarization

variable {X : Type*} [MeasurableSpace X]
variable {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace PosOpValMeasure

/-- The intersection kernel `(A, B) ↦ Q(A ∩ B)` on measurable subsets of `X` associated with a
POVM `Q`. -/
@[expose] def interKernel [CompleteSpace H] (Q : PosOpValMeasure X H) :
    Matrix {B : Set X // MeasurableSet B} {B : Set X // MeasurableSet B} (H →L[ℂ] H) :=
  Matrix.of fun A B ↦ Q.op (A.val ∩ B.val) (A.property.inter B.property)

/-- Evaluation of `Q.interKernel` on measurable sets. -/
@[simp]
theorem interKernel_apply [CompleteSpace H] (Q : PosOpValMeasure X H)
    (A B : {B : Set X // MeasurableSet B}) :
    Q.interKernel A B = Q.op (A.val ∩ B.val) (A.property.inter B.property) :=
  rfl

/-- The POVM intersection kernel `(A, B) ↦ Q(A ∩ B)` is positive semidefinite. -/
theorem posSemidef_interKernel [CompleteSpace H] (Q : PosOpValMeasure X H) :
    Q.interKernel.PosSemidef := by
  classical
  rw [posSemidef_iff_forall_fin]
  intro n A h
  let atom : (Fin n → Bool) → Set X := fun ε ↦
    ⋂ k : Fin n, if ε k then (A k).val else (A k).valᶜ
  have hatom_meas : ∀ ε, MeasurableSet (atom ε) := fun ε ↦
    MeasurableSet.iInter fun k ↦ by cases ε k <;> simp [(A k).property, (A k).property.compl]
  have hatom_disj : Pairwise (Disjoint on atom) := fun ε₁ ε₂ hne ↦ by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have hsub₁ : atom ε₁ ⊆ if ε₁ k then (A k).val else (A k).valᶜ := Set.iInter_subset _ k
    have hsub₂ : atom ε₂ ⊆ if ε₂ k then (A k).val else (A k).valᶜ := Set.iInter_subset _ k
    cases h1 : ε₁ k <;> cases h2 : ε₂ k
    · exact absurd (h1.trans h2.symm) hk
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsub₁
      simp only [h2, ↓reduceIte] at hsub₂
      exact disjoint_compl_left.mono hsub₁ hsub₂
    · simp only [h1, ↓reduceIte] at hsub₁
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hsub₂
      exact disjoint_compl_right.mono hsub₁ hsub₂
    · exact absurd (h1.trans h2.symm) hk
  let sel : Fin n → Fin n → Finset (Fin n → Bool) := fun i j ↦
    Finset.univ.filter fun ε ↦ ε i = true ∧ ε j = true
  have hinter_eq : ∀ i j : Fin n, (A i).val ∩ (A j).val = ⋃ ε ∈ sel i j, atom ε := fun i j ↦ by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, atom, Set.mem_iInter, sel,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxi, hxj⟩
      refine ⟨fun k ↦ decide (x ∈ (A k).val), ⟨by simp [hxi], by simp [hxj]⟩, fun k ↦ ?_⟩
      by_cases hxk : x ∈ (A k).val <;> simp [hxk]
    · rintro ⟨ε, ⟨hi, hj⟩, hx⟩
      have hxi := hx i; have hxj := hx j
      simp only [hi, ↓reduceIte] at hxi; simp only [hj, ↓reduceIte] at hxj
      exact ⟨hxi, hxj⟩
  have hop_eq : ∀ i j : Fin n, Q.op ((A i).val ∩ (A j).val) ((A i).property.inter (A j).property) =
      ∑ ε ∈ sel i j, Q.op (atom ε) (hatom_meas ε) := fun i j ↦ by
    have hdisj_s : (sel i j : Set (Fin n → Bool)).PairwiseDisjoint atom :=
      fun ε₁ _ ε₂ _ hne ↦ hatom_disj hne
    rw [Q.op_congr (hinter_eq i j) ((A i).property.inter (A j).property)
      (Finset.measurableSet_biUnion (sel i j) fun ε _ ↦ hatom_meas ε)]
    exact (Q.op_finset_biUnion (sel i j) hdisj_s fun ε _ ↦ hatom_meas ε).trans
      (Finset.sum_attach (sel i j) fun ε ↦ Q.op (atom ε) (hatom_meas ε))
  let v : (Fin n → Bool) → H := fun ε ↦ ∑ i : Fin n, if ε i then h i else 0
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      ⟪h i, Q.interKernel (A i) (A j) (h j)⟫_ℂ) =
      ∑ ε : Fin n → Bool, ⟪v ε, Q.op (atom ε) (hatom_meas ε) (v ε)⟫_ℂ := by
    simp only [interKernel_apply, hop_eq, _root_.sum_apply, inner_sum]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ ε ∈ sel i j,
        ⟪h i, Q.op (atom ε) (hatom_meas ε) (h j)⟫_ℂ) =
        ∑ ε : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          if ε i = true ∧ ε j = true then
            ⟪h i, Q.op (atom ε) (hatom_meas ε) (h j)⟫_ℂ else 0 := by
      simp only [sel, Finset.sum_filter]
      have hinner_swap : (∑ i : Fin n, ∑ j : Fin n, ∑ ε : Fin n → Bool,
          if ε i = true ∧ ε j = true then
            ⟪h i, Q.op (atom ε) (hatom_meas ε) (h j)⟫_ℂ else 0) =
          ∑ i : Fin n, ∑ ε : Fin n → Bool, ∑ j : Fin n,
            if ε i = true ∧ ε j = true then
              ⟪h i, Q.op (atom ε) (hatom_meas ε) (h j)⟫_ℂ else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hinner_swap, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases h1 : ε i <;> cases h2 : ε j <;> simp
  rw [hsum_eq]
  exact Finset.sum_nonneg fun ε _ ↦
    (Q.isPositive_op (atom ε) (hatom_meas ε)).inner_nonneg_right (v ε)

end PosOpValMeasure

/-- Scalarization of an operator-valued kernel `K : Matrix S S (H →L[ℂ] H)` into a scalar kernel
on `S × H` defined by `(s, u), (t, v) ↦ ⟪u, K s t v⟫_ℂ`. -/
@[expose] def scalarizeKernel (K : Matrix S S (H →L[ℂ] H)) : Matrix (S × H) (S × H) ℂ :=
  Matrix.of fun p q ↦ ⟪p.2, K p.1 q.1 q.2⟫_ℂ

/-- Evaluation of `scalarizeKernel` on pairs in `S × H`. -/
@[simp]
theorem scalarizeKernel_apply (K : Matrix S S (H →L[ℂ] H)) (p q : S × H) :
    scalarizeKernel K p q = ⟪p.2, K p.1 q.1 q.2⟫_ℂ :=
  rfl

/-- An operator-valued kernel `K` is positive semidefinite if and only if its scalarization
`scalarizeKernel K` on `S × H` is positive semidefinite. -/
theorem posSemidef_scalarizeKernel_iff [CompleteSpace H] (K : Matrix S S (H →L[ℂ] H)) :
    (scalarizeKernel K).PosSemidef ↔ K.PosSemidef := by
  constructor
  · intro hS
    rw [posSemidef_iff_forall_fin]
    intro n s h
    let f : (S × H) →₀ ℂ := ∑ i : Fin n, Finsupp.single (s i, h i) (1 : ℂ)
    have hqf := hS.2 f
    have hsum1 : ∀ (q : S × H) (d : ℂ),
        (∑ i : Fin n, Finsupp.single (s i, h i) (1 : ℂ)).sum
          (fun p c ↦ star c * scalarizeKernel K p q * d) =
          ∑ i : Fin n, ⟪h i, K (s i) q.1 q.2⟫_ℂ * d := fun q d ↦ by
      rw [sum_finset_single_finsupp Finset.univ (fun i ↦ (s i, h i)) (fun _ ↦ (1 : ℂ))
        (fun p c ↦ star c * scalarizeKernel K p q * d) (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp only [star_add, add_mul])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [scalarizeKernel_apply]
    have hsum : (f.sum fun p c ↦ f.sum fun q d ↦ star c * scalarizeKernel K p q * d) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
      rw [Finsupp.sum_comm]
      simp_rw [f, hsum1]
      rw [sum_finset_single_finsupp Finset.univ (fun j ↦ (s j, h j)) (fun _ ↦ (1 : ℂ))
        (fun q d ↦ ∑ i : Fin n, ⟪h i, K (s i) q.1 q.2⟫_ℂ * d)
        (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp only [mul_add, Finset.sum_add_distrib]), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact mul_one _
    rwa [hsum] at hqf
  · intro hK
    refine ⟨?_, fun f ↦ ?_⟩
    · ext p q
      have hadj : (K q.1 p.1).adjoint = K p.1 q.1 := hK.isHermitian.apply p.1 q.1
      rw [Matrix.conjTranspose_apply, scalarizeKernel_apply, scalarizeKernel_apply,
        ← starRingEnd_apply, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hadj]
    · let e : Fin f.support.card ≃ f.support :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe f.support)).symm
      let s : Fin f.support.card → S := fun i ↦ (e i : S × H).1
      let h : Fin f.support.card → H := fun i ↦ (f (e i)) • (e i : S × H).2
      have hnonneg := (posSemidef_iff_forall_fin K).mp hK f.support.card s h
      have hsum : (f.sum fun p c ↦ f.sum fun q d ↦ star c * scalarizeKernel K p q * d) =
          ∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
            ⟪h i, K (s i) (s j) (h j)⟫_ℂ := by
        simp only [Finsupp.sum, scalarizeKernel_apply]
        rw [← Finset.sum_coe_sort f.support
          fun p : S × H ↦ ∑ q ∈ f.support, star (f p) * ⟪p.2, K p.1 q.1 q.2⟫_ℂ * f q]
        rw [Fintype.sum_equiv e.symm
          (fun p : f.support ↦
            ∑ q ∈ f.support, star (f p) * ⟪p.val.2, K p.val.1 q.1 q.2⟫_ℂ * f q)
          (fun i : Fin f.support.card ↦ ∑ q ∈ f.support,
            star (f (e i)) * ⟪(e i : S × H).2, K (e i : S × H).1 q.1 q.2⟫_ℂ * f q)
          (fun p ↦ by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort f.support
          fun q : S × H ↦
            star (f (e i)) * ⟪(e i : S × H).2, K (e i : S × H).1 q.1 q.2⟫_ℂ * f q]
        refine Fintype.sum_equiv e.symm
          (fun q : f.support ↦
            star (f (e i)) * ⟪(e i : S × H).2, K (e i : S × H).1 (q : S × H).1 (q : S × H).2⟫_ℂ *
              f q)
          (fun j : Fin f.support.card ↦ ⟪h i, K (s i) (s j) (h j)⟫_ℂ) (fun q ↦ ?_)
        simp only [s, h, Equiv.apply_symm_apply, inner_smul_left, inner_smul_right, map_smul,
          starRingEnd_apply]
        ring
      rwa [hsum]

/-- Loewner order equivalence under scalarization: `(K - L).PosSemidef` if and only if
`(scalarizeKernel K - scalarizeKernel L).PosSemidef`. -/
theorem posSemidef_sub_scalarizeKernel_iff [CompleteSpace H] (K L : Matrix S S (H →L[ℂ] H)) :
    (scalarizeKernel K - scalarizeKernel L).PosSemidef ↔ (K - L).PosSemidef := by
  have hsub : scalarizeKernel K - scalarizeKernel L = scalarizeKernel (K - L) := by
    ext ⟨s, u⟩ ⟨t, v⟩
    simp [scalarizeKernel_apply, inner_sub_right]
  rw [hsub, posSemidef_scalarizeKernel_iff]

/-- **Scalarization bijection (reconstruction converse).** Any scalar kernel
`k : Matrix (S × H) (S × H) ℂ` that is conjugate-linear in its first `H`-argument, linear in its
second `H`-argument, and bounded on each `(s, t)` block (`‖k (s, u) (t, v)‖ ≤ C * ‖u‖ * ‖v‖`)
is uniquely realized as `scalarizeKernel K` for a bounded operator-valued kernel
`K : Matrix S S (H →L[ℂ] H)`. Moreover, `K.PosSemidef ↔ k.PosSemidef`. -/
theorem existsUnique_of_bounded_sesquilinear [CompleteSpace H] (k : Matrix (S × H) (S × H) ℂ)
    (hadd_left : ∀ s t u₁ u₂ v, k (s, u₁ + u₂) (t, v) = k (s, u₁) (t, v) + k (s, u₂) (t, v))
    (hsmul_left : ∀ s t (c : ℂ) u v, k (s, c • u) (t, v) = star c * k (s, u) (t, v))
    (hadd_right : ∀ s t u v₁ v₂, k (s, u) (t, v₁ + v₂) = k (s, u) (t, v₁) + k (s, u) (t, v₂))
    (hsmul_right : ∀ s t (c : ℂ) u v, k (s, u) (t, c • v) = c * k (s, u) (t, v))
    (hbdd : ∀ s t, ∃ C : ℝ, ∀ u v, ‖k (s, u) (t, v)‖ ≤ C * ‖u‖ * ‖v‖) :
    ∃! K : Matrix S S (H →L[ℂ] H),
      scalarizeKernel K = k ∧ (K.PosSemidef ↔ k.PosSemidef) := by
  classical
  let B₀ : ∀ s t : S, H →ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] ℂ := fun s t ↦
    { toFun := fun u ↦
        { toFun := fun v ↦ k (s, u) (t, v)
          map_add' := fun v₁ v₂ ↦ hadd_right s t u v₁ v₂
          map_smul' := fun c v ↦ by
            simpa only [RingHom.id_apply, smul_eq_mul] using hsmul_right s t c u v }
      map_add' := fun u₁ u₂ ↦ by ext v; exact hadd_left s t u₁ u₂ v
      map_smul' := fun c u ↦ by
        ext v
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          starRingEnd_apply] using hsmul_left s t c u v }
  let C : S → S → ℝ := fun s t ↦ Classical.choose (hbdd s t)
  have hC : ∀ s t u v, ‖B₀ s t u v‖ ≤ C s t * ‖u‖ * ‖v‖ := fun s t u v ↦
    Classical.choose_spec (hbdd s t) u v
  let B : ∀ s t : S, H →L⋆[ℂ] H →L[ℂ] ℂ := fun s t ↦
    (B₀ s t).mkContinuous₂ (C s t) (hC s t)
  let K : Matrix S S (H →L[ℂ] H) :=
    Matrix.of fun s t ↦ (InnerProductSpace.continuousLinearMapOfBilin (B s t)).adjoint
  have hKeq : scalarizeKernel K = k := by
    ext ⟨s, u⟩ ⟨t, v⟩
    simp only [scalarizeKernel_apply, K, Matrix.of_apply,
      ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact LinearMap.mkContinuous₂_apply (B₀ s t) (hC s t) u v
  refine ⟨K, ⟨hKeq, hKeq ▸ (posSemidef_scalarizeKernel_iff K).symm⟩, fun K' ⟨hK'eq, _⟩ ↦ ?_⟩
  ext s t v
  refine ext_inner_left ℂ fun u ↦ ?_
  have hu : scalarizeKernel K' (s, u) (t, v) = scalarizeKernel K (s, u) (t, v) := by
    rw [hK'eq, hKeq]
  simpa only [scalarizeKernel_apply] using hu

/-- Scalar multiplication operator kernel on `S × H` associated with `scalarizeKernel K`. -/
@[expose] noncomputable def scalarizeOpKernel (K : Matrix S S (H →L[ℂ] H)) :
    Matrix (S × H) (S × H) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun p q ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (scalarizeKernel K p q)

/-- Evaluation of `scalarizeOpKernel` on pairs in `S × H`. -/
@[simp]
theorem scalarizeOpKernel_apply (K : Matrix S S (H →L[ℂ] H)) (p q : S × H) :
    scalarizeOpKernel K p q =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (scalarizeKernel K p q) :=
  rfl

/-- An operator-valued kernel `K` is positive semidefinite if and only if `scalarizeOpKernel K`
is positive semidefinite as a `(ℂ →L[ℂ] ℂ)`-valued kernel on `S × H`. -/
theorem posSemidef_scalarizeOpKernel_iff [CompleteSpace H] (K : Matrix S S (H →L[ℂ] H)) :
    (scalarizeOpKernel K).PosSemidef ↔ K.PosSemidef := by
  rw [posSemidef_iff_forall_fin (scalarizeOpKernel K), posSemidef_iff_forall_fin K]
  constructor
  · intro hS n s h
    have h0 := hS n (fun i ↦ (s i, h i)) (fun _ ↦ (1 : ℂ))
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [scalarizeOpKernel_apply, scalarizeKernel_apply]
  · intro hK n p c
    have h0 := hK n (fun i ↦ (p i).1) (fun i ↦ c i • (p i).2)
    refine h0.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [scalarizeOpKernel_apply, scalarizeKernel_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      inner_smul_left, inner_smul_right, map_smul, RCLike.inner_apply, starRingEnd_apply]
    ring

private lemma eq_of_inner_scalarize_kerFun_eq
    {K : Matrix S S (H →L[ℂ] H)} (hk : (scalarizeOpKernel K).PosSemidef)
    {x y : KernelRKHS hk}
    (h : ∀ (t : S) (v : H),
      ⟪kernelFactor hk (t, v) (1 : ℂ), x⟫_ℂ = ⟪kernelFactor hk (t, v) (1 : ℂ), y⟫_ℂ) :
    x = y := by
  rw [← sub_eq_zero]
  have horth : x - y ∈ (Submodule.span ℂ
      {kernelFactor hk p c | (p : S × H) (c : ℂ)})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪z, x - y⟫_ℂ = 0)
      ?_ (inner_zero_left _)
      (fun z₁ z₂ _ _ hz₁ hz₂ ↦ by rw [inner_add_left, hz₁, hz₂, add_zero])
      (fun a z₁ _ hz₁ ↦ by rw [inner_smul_left, hz₁, mul_zero]) hz
    rintro _ ⟨⟨t, v⟩, c, rfl⟩
    have hc : kernelFactor hk (t, v) c = c • kernelFactor hk (t, v) (1 : ℂ) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hc, inner_smul_left, inner_sub_right, h t v, sub_self, mul_zero]
  rw [← Submodule.orthogonal_closure, kernelFactor_dense hk,
    Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact horth

private noncomputable def scalarizeFactorCLM
    {K : Matrix S S (H →L[ℂ] H)} (hk : (scalarizeOpKernel K).PosSemidef) (s : S) :
    H →L[ℂ] KernelRKHS hk :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ kernelFactor hk (s, u) (1 : ℂ)
      map_add' := fun u₁ u₂ ↦ eq_of_inner_scalarize_kerFun_eq hk fun t v ↦ by
        rw [inner_add_right]
        have hinner : ∀ w : H,
            ⟪kernelFactor hk (t, v) (1 : ℂ), kernelFactor hk (s, w) (1 : ℂ)⟫_ℂ =
              ⟪v, K t s w⟫_ℂ := fun w ↦ by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
            kernelFactor_adjoint_comp, scalarizeOpKernel_apply, scalarizeKernel_apply]
          simp
        rw [hinner (u₁ + u₂), hinner u₁, hinner u₂, map_add, inner_add_right]
      map_smul' := fun c u ↦ eq_of_inner_scalarize_kerFun_eq hk fun t v ↦ by
        simp only [RingHom.id_apply]
        rw [inner_smul_right]
        have hinner : ∀ w : H,
            ⟪kernelFactor hk (t, v) (1 : ℂ), kernelFactor hk (s, w) (1 : ℂ)⟫_ℂ =
              ⟪v, K t s w⟫_ℂ := fun w ↦ by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
            kernelFactor_adjoint_comp, scalarizeOpKernel_apply, scalarizeKernel_apply]
          simp
        rw [hinner (c • u), hinner u, map_smul, inner_smul_right] }
    (Real.sqrt ‖K s s‖)
    fun u ↦ by
      have hsq : ‖kernelFactor hk (s, u) (1 : ℂ)‖ ^ 2 ≤ (Real.sqrt ‖K s s‖ * ‖u‖) ^ 2 := by
        have hnorm_sq : ‖kernelFactor hk (s, u) (1 : ℂ)‖ ^ 2 = RCLike.re ⟪u, K s s u⟫_ℂ := by
          have hin : ⟪kernelFactor hk (s, u) (1 : ℂ), kernelFactor hk (s, u) (1 : ℂ)⟫_ℂ =
              ⟪u, K s s u⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
              kernelFactor_adjoint_comp, scalarizeOpKernel_apply, scalarizeKernel_apply]
            simp
          have hre := congrArg RCLike.re hin
          simpa only [norm_sq_eq_re_inner (𝕜 := ℂ)] using hre
        rw [hnorm_sq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
        calc RCLike.re ⟪u, K s s u⟫_ℂ
            ≤ ‖⟪u, K s s u⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖u‖ * ‖K s s u‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖K s s‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left ((K s s).le_opNorm u) (norm_nonneg u)
          _ = ‖K s s‖ * ‖u‖ ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp hsq

private lemma scalarizeFactorCLM_dense
    {K : Matrix S S (H →L[ℂ] H)} (hk : (scalarizeOpKernel K).PosSemidef) :
    Submodule.topologicalClosure
      (Submodule.span ℂ {scalarizeFactorCLM hk s u | (s : S) (u : H)}) = ⊤ := by
  rw [eq_top_iff, ← kernelFactor_dense hk]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨⟨s, u⟩, c, rfl⟩
  have hc : kernelFactor hk (s, u) c = c • scalarizeFactorCLM hk s u := by
    dsimp only [scalarizeFactorCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hc]
  exact Submodule.le_topologicalClosure _
    (Submodule.smul_mem _ c (Submodule.subset_span ⟨s, u, rfl⟩))

/-- **Unitary equivalence between operator-valued and scalarized RKHSs.** For any positive
semidefinite operator-valued kernel `K : Matrix S S (H →L[ℂ] H)`, `KernelRKHS hK` is unitarily
equivalent to the scalar reproducing kernel Hilbert space
`KernelRKHS ((posSemidef_scalarizeOpKernel_iff K).mpr hK)` on `S × H`, sending
`kernelFactor hK s u` to `kernelFactor hk (s, u) 1`. -/
noncomputable def scalarizeKernelUnitEquiv [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) :
    KernelRKHS hK ≃ₗᵢ[ℂ] KernelRKHS ((posSemidef_scalarizeOpKernel_iff K).mpr hK) :=
  let hk : (scalarizeOpKernel K).PosSemidef := (posSemidef_scalarizeOpKernel_iff K).mpr hK
  kernelRKHSUnitEquiv hK (scalarizeFactorCLM hk)
    (fun s t ↦ ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      dsimp only [scalarizeFactorCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        kernelFactor_adjoint_comp, scalarizeOpKernel_apply, scalarizeKernel_apply]
      simp)
    (scalarizeFactorCLM_dense hk)

/-- Evaluation of `scalarizeKernelUnitEquiv hK` on reproducing kernel vectors `kernelFactor hK s u`.
-/
@[simp]
theorem scalarizeKernelUnitEquiv_apply_kernelFactor [CompleteSpace H]
    {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (s : S) (u : H) :
    scalarizeKernelUnitEquiv hK (kernelFactor hK s u) =
      kernelFactor ((posSemidef_scalarizeOpKernel_iff K).mpr hK) (s, u) (1 : ℂ) :=
  kernelRKHSUnitEquiv_apply_kernelFactor hK (scalarizeFactorCLM _) _
    (scalarizeFactorCLM_dense ((posSemidef_scalarizeOpKernel_iff K).mpr hK)) s u

end IntersectionAndScalarization

end OperatorDilation
