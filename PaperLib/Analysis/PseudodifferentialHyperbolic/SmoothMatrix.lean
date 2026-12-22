module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SpatialMultiplier
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Smooth Bounded Matrix Inverses and Time-Dependent Spatial Multipliers

This module establishes the `C^∞_b` regularity infrastructure for time-dependent matrix coefficients
on `[0, T] × ℝ^d`:

1. **`C^∞_b` stability of `A₀(t, x)⁻¹`**: uniform spectral lower bound `c₀^M ≤ ‖det A₀(t, x)‖`
   for coercive Hermitian matrices and bounded derivatives of all orders for `(A₀ t x)⁻¹` on
   `[0, T] × ℝ^d` via Cramer's rule and induction.
2. **Spatial slices and time regularity**: uniform spatial derivative bounds, temperate growth,
   operator-norm time-Lipschitz continuity of `t ↦ spatialMulCLM ... (f t)` on `H^r`, and
   `HasDerivWithinAt` of `t ↦ scalarMulL2 (f t)` in `L² →L[ℂ] L²`.

## Main declarations

* `TauCeti.HasBoundedDerivsOn`, `TauCeti.hasBoundedDerivsOn_matrix_inv_entry`
* `TauCeti.clampT`, `TauCeti.clampT_of_mem`, `TauCeti.clampT_mem`
* `TauCeti.hasTemperateGrowth_slice`, `TauCeti.norm_iteratedFDeriv_slice_sub_le`,
  `TauCeti.continuousOn_spatialMulCLM`
* `TauCeti.dtSlice`, `TauCeti.continuous_dtSlice`, `TauCeti.norm_dtSlice_le`,
  `TauCeti.hasDerivWithinAt_scalarMulL2`
-/

public section

noncomputable section

open MeasureTheory Filter Real Set
open scoped SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  ContDiff Topology

namespace TauCeti

/-! ### Section 1: `C^∞_b` closure and inverse of coercive Hermitian matrices -/

section MatrixInverse

/-- A function `f : E → ℂ` has bounded derivatives of all orders on `S` if it is `C^∞` on `S`
and each `iteratedFDerivWithin ℝ k f S` is uniformly bounded on `S`. -/
@[expose]
def HasBoundedDerivsOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f S ∧
    ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k f S p‖ ≤ M

private lemma hasBoundedDerivsOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (c : ℂ) : HasBoundedDerivsOn S (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun k ↦ ⟨‖c‖, norm_nonneg c, fun p _ ↦ ?_⟩⟩
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ k => rw [iteratedFDerivWithin_const_of_ne k.succ_ne_zero c S]; simp

private lemma hasBoundedDerivsOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f g : E → ℂ}
    (hf : HasBoundedDerivsOn S f) (hg : HasBoundedDerivsOn S g) :
    HasBoundedDerivsOn S (fun p ↦ f p + g p) := by
  refine ⟨hf.1.add hg.1, fun k ↦ ?_⟩
  obtain ⟨Mf, hMf0, hMf⟩ := hf.2 k
  obtain ⟨Mg, hMg0, hMg⟩ := hg.2 k
  refine ⟨Mf + Mg, by positivity, fun p hp ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (f + g) S p‖ ≤ Mf + Mg
  rw [iteratedFDerivWithin_add_apply ((hf.1 p hp).of_le (by simp))
    ((hg.1 p hp).of_le (by simp)) hS hp]
  exact (norm_add_le _ _).trans (add_le_add (hMf p hp) (hMg p hp))

private lemma hasBoundedDerivsOn_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℂ} (c : ℂ) (hf : HasBoundedDerivsOn S f) :
    HasBoundedDerivsOn S (fun p ↦ c * f p) := by
  refine ⟨contDiffOn_const.mul hf.1, fun k ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.2 k
  refine ⟨‖c‖ * M, by positivity, fun p hp ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (c • f) S p‖ ≤ ‖c‖ * M
  rw [iteratedFDerivWithin_const_smul_apply ((hf.1 p hp).of_le (by simp)) hS hp, norm_smul]
  exact mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg c)

private lemma hasBoundedDerivsOn_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, HasBoundedDerivsOn S (f i)) :
    HasBoundedDerivsOn S (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBoundedDerivsOn_const S 0
  | insert a t hat ih =>
    have heq : (fun p ↦ ∑ i ∈ insert a t, f i p) = fun p ↦ f a p + ∑ i ∈ t, f i p := by
      ext p; exact Finset.sum_insert hat
    rw [heq]
    exact hasBoundedDerivsOn_add hS (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasBoundedDerivsOn_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f g : E → ℂ}
    (hf : HasBoundedDerivsOn S f) (hg : HasBoundedDerivsOn S g) :
    HasBoundedDerivsOn S (fun p ↦ f p * g p) := by
  refine ⟨hf.1.mul hg.1, fun k ↦ ?_⟩
  have hbd : ∀ i : Fin (k + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S,
      (k.choose (i : ℕ) : ℝ) * ‖iteratedFDerivWithin ℝ (i : ℕ) f S p‖ *
        ‖iteratedFDerivWithin ℝ (k - (i : ℕ)) g S p‖ ≤ B := fun i ↦ by
    obtain ⟨Mf, hMf0, hMf⟩ := hf.2 i
    obtain ⟨Mg, hMg0, hMg⟩ := hg.2 (k - i)
    refine ⟨(k.choose (i : ℕ) : ℝ) * Mf * Mg, by positivity, fun p hp ↦ ?_⟩
    have h1 := hMf p hp
    have h2 := hMg p hp
    gcongr
  choose B hB0 hB using hbd
  refine ⟨∑ i : Fin (k + 1), B i, Finset.sum_nonneg fun i _ ↦ hB0 i, fun p hp ↦ ?_⟩
  refine (norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hS hp (by simp)).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ hB i p hp

private lemma hasBoundedDerivsOn_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, HasBoundedDerivsOn S (f i)) :
    HasBoundedDerivsOn S (fun p ↦ ∏ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBoundedDerivsOn_const S 1
  | insert a t hat ih =>
    have heq : (fun p ↦ ∏ i ∈ insert a t, f i p) = fun p ↦ f a p * ∏ i ∈ t, f i p := by
      ext p; exact Finset.prod_insert hat
    rw [heq]
    exact hasBoundedDerivsOn_mul hS (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasBoundedDerivsOn_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℂ} (hf : HasBoundedDerivsOn S f)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ p ∈ S, δ ≤ ‖f p‖) :
    HasBoundedDerivsOn S (fun p ↦ (f p)⁻¹) := by
  have hne : ∀ p ∈ S, f p ≠ 0 := fun p hp ↦ norm_pos_iff.mp (hδ.trans_le (hlow p hp))
  have hg_cd : ContDiffOn ℝ ∞ (fun p ↦ (f p)⁻¹) S := hf.1.inv hne
  let g : E → ℂ := fun p ↦ (f p)⁻¹
  have hstrong : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ n, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ k g S p‖ ≤ M := by
    intro n
    induction n with
    | zero =>
      refine ⟨δ⁻¹, by positivity, fun k hk p hp ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      rw [norm_iteratedFDerivWithin_zero, norm_inv]
      exact inv_anti₀ hδ (hlow p hp)
    | succ n ih =>
      obtain ⟨Mn, hMn0, hMn⟩ := ih
      have hfd_g : ∀ p ∈ S,
          fderivWithin ℝ g S p = (-(g p * g p)) • fderivWithin ℝ f S p := fun p hp ↦ by
        have hdf : HasFDerivWithinAt f (fderivWithin ℝ f S p) S p :=
          (hf.1.differentiableOn (by simp) p hp).hasFDerivWithinAt
        have hinv_d : HasFDerivAt (fun z : ℂ ↦ z⁻¹)
            ((-(g p * g p)) • ContinuousLinearMap.id ℝ ℂ) (f p) := by
          have hd := (hasDerivAt_inv (hne p hp)).hasFDerivAt.restrictScalars ℝ
          convert hd using 1
          ext z
          simp only [smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
            smul_eq_mul, g, sq, mul_inv]
          ring
        have hcomp : HasFDerivWithinAt g
            (((-(g p * g p)) • ContinuousLinearMap.id ℝ ℂ).comp
              (fderivWithin ℝ f S p)) S p :=
          hinv_d.comp_hasFDerivWithinAt p hdf
        rw [hcomp.fderivWithin (hS p hp)]
        ext v
        simp
      have hneg_sq : ∀ i ≤ n, ∀ p ∈ S,
          ‖iteratedFDerivWithin ℝ i (fun q ↦ -(g q * g q)) S p‖ ≤
            (2 : ℝ) ^ i * Mn ^ 2 := fun i hi p hp ↦ by
        change ‖iteratedFDerivWithin ℝ i (-(fun q ↦ g q * g q)) S p‖ ≤ (2 : ℝ) ^ i * Mn ^ 2
        rw [iteratedFDerivWithin_neg_apply hS hp, norm_neg]
        refine (norm_iteratedFDerivWithin_mul_le hg_cd hg_cd hS hp (by simp)).trans ?_
        have hle : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            ‖iteratedFDerivWithin ℝ j g S p‖ * ‖iteratedFDerivWithin ℝ (i - j) g S p‖ ≤
            ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Mn * Mn) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 := hMn j (hj_le.trans hi) p hp
          have h2 := hMn (i - j) ((Nat.sub_le i j).trans hi) p hp
          calc (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j g S p‖ *
                ‖iteratedFDerivWithin ℝ (i - j) g S p‖
              ≤ (i.choose j : ℝ) * Mn * Mn := by gcongr
            _ = (i.choose j : ℝ) * (Mn * Mn) := by ring
        refine hle.trans ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          sq]
      have hMf_all : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ i ≤ n, ∀ p ∈ S,
          ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f S) S p‖ ≤ Mf := by
        have hex : ∀ i : Fin (n + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S,
            ‖iteratedFDerivWithin ℝ (i : ℕ).succ f S p‖ ≤ M := fun i ↦ hf.2 (i : ℕ).succ
        choose Mf hMf0 hMf using hex
        refine ⟨∑ i : Fin (n + 1), Mf i, Finset.sum_nonneg fun i _ ↦ hMf0 i, fun i hi p hp ↦ ?_⟩
        have hnorm_eq : ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f S) S p‖ =
            ‖iteratedFDerivWithin ℝ (i + 1) f S p‖ := by
          rw [iteratedFDerivWithin_succ_eq_comp_right hS hp, Function.comp_apply,
            LinearIsometryEquiv.norm_map]
        rw [hnorm_eq]
        refine (hMf ⟨i, Nat.lt_succ_of_le hi⟩ p hp).trans ?_
        exact Finset.single_le_sum (fun j _ ↦ hMf0 j) (Finset.mem_univ _)
      obtain ⟨Mf, hMf0, hMf⟩ := hMf_all
      let Mstep : ℝ := (4 : ℝ) ^ n * Mn ^ 2 * Mf
      refine ⟨max Mn Mstep, le_trans hMn0 (le_max_left _ _), fun k hk p hp ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hMn k (Nat.lt_succ_iff.mp hlt) p hp).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right Mn Mstep)
        rw [iteratedFDerivWithin_succ_eq_comp_right hS hp, Function.comp_apply,
          LinearIsometryEquiv.norm_map,
          iteratedFDerivWithin_congr hfd_g hp]
        have hsm := norm_iteratedFDerivWithin_smul_le (n := n) (hg_cd.mul hg_cd).neg
          (hf.1.fderivWithin (m := ∞) hS (by simp)) hS hp (by simp)
        refine hsm.trans ?_
        have hle : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun q ↦ -(g q * g q)) S p‖ *
            ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f S) S p‖ ≤
            ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((2 : ℝ) ^ n * Mn ^ 2 * Mf) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : ‖iteratedFDerivWithin ℝ i (fun q ↦ -(g q * g q)) S p‖ ≤
              (2 : ℝ) ^ n * Mn ^ 2 :=
            (hneg_sq i hi_le p hp).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi_le) (sq_nonneg _))
          have h2 := hMf (n - i) (Nat.sub_le n i) p hp
          calc (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun q ↦ -(g q * g q)) S p‖ *
                ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f S) S p‖
              ≤ (n.choose i : ℝ) * ((2 : ℝ) ^ n * Mn ^ 2) * Mf := by gcongr
            _ = (n.choose i : ℝ) * ((2 : ℝ) ^ n * Mn ^ 2 * Mf) := by ring
        refine hle.trans_eq ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        dsimp only [Mstep]
        have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ n * ((2 : ℝ) ^ n * Mn ^ 2 * Mf)
            = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Mn ^ 2 * Mf := by ring
          _ = (4 : ℝ) ^ n * Mn ^ 2 * Mf := by rw [h4]
  refine ⟨hg_cd, fun k ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := hstrong k
  exact ⟨M, hM0, fun p hp ↦ hM k le_rfl p hp⟩

/-- Spectral lower bound on the determinant of a uniformly coercive Hermitian matrix. -/
private lemma det_norm_ge_of_coercive {M : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {A : Matrix (Fin M) (Fin M) ℂ} (hHerm : A.IsHermitian)
    (hCoerc : ∀ v : Fin M → ℂ,
      c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) (A.mulVec v)).re) :
    c₀ ^ M ≤ ‖A.det‖ := by
  rw [hHerm.det_eq_prod_eigenvalues, norm_prod]
  have heig : ∀ i : Fin M, c₀ ≤ ‖(hHerm.eigenvalues i : ℂ)‖ := fun i ↦ by
    have hnorm :
        ∑ α : Fin M, ‖(hHerm.eigenvectorBasis i : EuclideanSpace ℂ (Fin M)) α‖ ^ 2 = 1 := by
      have h1 : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
      rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
    have hc := hCoerc (hHerm.eigenvectorBasis i)
    rw [hnorm, mul_one] at hc
    have heq : hHerm.eigenvalues i =
        (dotProduct (star ⇑(hHerm.eigenvectorBasis i))
          (A.mulVec ⇑(hHerm.eigenvectorBasis i))).re := hHerm.eigenvalues_eq i
    rw [← heq] at hc
    rw [Complex.norm_real, Real.norm_of_nonneg (hc₀.le.trans hc)]
    exact hc
  calc c₀ ^ M = ∏ _i : Fin M, c₀ := by simp
    _ ≤ ∏ i : Fin M, ‖(hHerm.eigenvalues i : ℂ)‖ := by gcongr with i; exact heig i

private lemma hasBoundedDerivsOn_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {S : Set E} (hS : UniqueDiffOn ℝ S) {A : E → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ α β, HasBoundedDerivsOn S (fun p ↦ A p α β)) :
    HasBoundedDerivsOn S (fun p ↦ (A p).det) := by
  have heq : (fun p ↦ (A p).det) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin M, A p (σ i) i := by
    ext p
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact hasBoundedDerivsOn_sum hS Finset.univ fun σ _ ↦
    hasBoundedDerivsOn_const_mul hS _ (hasBoundedDerivsOn_prod hS Finset.univ fun i _ ↦ hA (σ i) i)

/-- **Uniform `C^∞_b` stability of `A₀(t, x)⁻¹`**: for a uniformly coercive Hermitian smooth
matrix `A₀` on `[0, T] × ℝ^d` with bounded derivatives of all orders, `A₀(t, x)` is invertible
everywhere on `[0, T] × ℝ^d` and every entry of `(A₀ t x)⁻¹` has bounded derivatives of all orders
on `[0, T] × ℝ^d`. -/
theorem hasBoundedDerivsOn_matrix_inv_entry {d M : ℕ} {T c₀ : ℝ}
    {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    (hT : 0 < T) (hc₀ : 0 < c₀)
    (hHerm : ∀ t ∈ Icc 0 T, ∀ x, (A₀ t x).IsHermitian)
    (hCoerc : ∀ t ∈ Icc 0 T, ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
      c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((A₀ t x).mulVec v)).re)
    (hBdd : ∀ α β, HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
      (fun p ↦ A₀ p.1 p.2 α β)) :
    (∀ t ∈ Icc 0 T, ∀ x, A₀ t x * (A₀ t x)⁻¹ = 1 ∧ (A₀ t x)⁻¹ * A₀ t x = 1) ∧
      ∀ α β, HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)))
        (fun p ↦ (A₀ p.1 p.2)⁻¹ α β) := by
  let S : Set (ℝ × CoordinateSpace d) := Icc 0 T ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hdet_low : ∀ p ∈ S, c₀ ^ M ≤ ‖(A₀ p.1 p.2).det‖ := fun p hp ↦
    det_norm_ge_of_coercive hc₀ (hHerm p.1 hp.1 p.2) (hCoerc p.1 hp.1 p.2)
  have hdet_ne : ∀ p ∈ S, (A₀ p.1 p.2).det ≠ 0 := fun p hp ↦
    norm_pos_iff.mp ((pow_pos hc₀ M).trans_le (hdet_low p hp))
  refine ⟨fun t ht x ↦ ?_, fun α β ↦ ?_⟩
  · have hu : IsUnit (A₀ t x).det := isUnit_iff_ne_zero.mpr (hdet_ne (t, x) ⟨ht, trivial⟩)
    exact ⟨Matrix.mul_nonsing_inv (A₀ t x) hu, Matrix.nonsing_inv_mul (A₀ t x) hu⟩
  · have hdet_bd : HasBoundedDerivsOn S (fun p ↦ (A₀ p.1 p.2).det) :=
      hasBoundedDerivsOn_det hS hBdd
    have hdet_inv : HasBoundedDerivsOn S (fun p ↦ ((A₀ p.1 p.2).det)⁻¹) :=
      hasBoundedDerivsOn_inv hS hdet_bd (pow_pos hc₀ M) hdet_low
    have hadj : HasBoundedDerivsOn S (fun p ↦ (A₀ p.1 p.2).adjugate α β) := by
      have heq : (fun p : ℝ × CoordinateSpace d ↦ (A₀ p.1 p.2).adjugate α β) =
          fun p ↦ ((A₀ p.1 p.2).updateRow β (Pi.single α (1 : ℂ))).det := by
        ext p; exact Matrix.adjugate_apply _ α β
      rw [heq]
      refine hasBoundedDerivsOn_det hS fun i j ↦ ?_
      by_cases hij : i = β
      · subst hij
        simpa [Matrix.updateRow_self] using
          hasBoundedDerivsOn_const S ((Pi.single α (1 : ℂ) : Fin M → ℂ) j)
      · simpa [Matrix.updateRow_ne hij] using hBdd i j
    have hprod := hasBoundedDerivsOn_mul hS hdet_inv hadj
    have heq_on : EqOn (fun p : ℝ × CoordinateSpace d ↦ (A₀ p.1 p.2)⁻¹ α β)
        (fun p ↦ ((A₀ p.1 p.2).det)⁻¹ * (A₀ p.1 p.2).adjugate α β) S := fun p _ ↦ by
      dsimp only
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine ⟨hprod.1.congr heq_on, fun k ↦ ?_⟩
    obtain ⟨Mk, hMk0, hMk⟩ := hprod.2 k
    refine ⟨Mk, hMk0, fun p hp ↦ ?_⟩
    rw [iteratedFDerivWithin_congr heq_on hp]
    exact hMk p hp

end MatrixInverse

/-! ### Section 2: Spatial slices, time-Lipschitz multipliers, and `L²` time-derivatives -/

section TimeSlices

variable {d : ℕ}

/-- Projection of `t : ℝ` onto `[0, T]`, allowing clean total definitions of time-dependent
spatial operators without dependent `t ∈ Icc 0 T` proofs. -/
def clampT {T : ℝ} (hT : 0 < T) (t : ℝ) : ℝ :=
  (Set.projIcc 0 T hT.le t : ℝ)

@[simp]
theorem clampT_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    clampT hT t = t := by
  simp [clampT, Set.projIcc_of_mem hT.le ht]

theorem clampT_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : clampT hT t ∈ Icc 0 T :=
  (Set.projIcc 0 T hT.le t).property

private lemma hasFDerivAt_prodMk_right (t : ℝ) (x : CoordinateSpace d) :
    HasFDerivAt (fun y : CoordinateSpace d ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (CoordinateSpace d)) x := by
  have h := (hasFDerivAt_const (t, (0 : CoordinateSpace d)) x).add
    (ContinuousLinearMap.inr ℝ ℝ (CoordinateSpace d)).hasFDerivAt
  rw [zero_add] at h
  exact h.congr_of_eventuallyEq (.of_forall fun y ↦ by simp)

private lemma hasFDerivWithinAt_prodMk_left (x : CoordinateSpace d) (s : Set ℝ) (t : ℝ) :
    HasFDerivWithinAt (fun τ : ℝ ↦ (τ, x))
      (ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d)) s t := by
  have h := (hasFDerivWithinAt_const ((0 : ℝ), x) t s).add
    (ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d)).hasFDerivWithinAt
  rw [zero_add] at h
  exact h.congr_of_eventuallyEq (.of_forall fun τ ↦ by simp) (by simp)

private lemma iteratedFDeriv_slice_eq {T : ℝ} (hT : 0 < T) {g : ℝ × CoordinateSpace d → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ (k : ℕ) (x : CoordinateSpace d) (v : Fin k → CoordinateSpace d),
      iteratedFDeriv ℝ k (fun y ↦ g (t, y)) x v =
        iteratedFDerivWithin ℝ k g (Icc 0 T ×ˢ univ) (t, x) (fun i ↦ (0, v i)) := by
  let S : Set (ℝ × CoordinateSpace d) := Icc 0 T ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  intro k
  induction k with
  | zero =>
    intro x v
    simp [iteratedFDeriv_zero_apply, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro x v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDerivWithin_succ_apply_left]
    have hfun : (fun y : CoordinateSpace d ↦
        iteratedFDeriv ℝ k (fun z ↦ g (t, z)) y (Fin.tail v)) =
        fun y ↦ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × CoordinateSpace d) ℂ
          (fun i ↦ (0, Fin.tail v i))) (iteratedFDerivWithin ℝ k g S (t, y)) := by
      ext y
      exact ih y (Fin.tail v)
    have hcd_k : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k g S) S := fun p hp ↦
      (hg p hp).iteratedFDerivWithin_right (m := ∞) hS (by simp) hp
    have hdiff_iter : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k g S) S (t, x) :=
      hcd_k.differentiableOn (by simp) (t, x) ⟨ht, trivial⟩
    have hfd_inr : HasFDerivAt (fun y : CoordinateSpace d ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (CoordinateSpace d)) x :=
      hasFDerivAt_prodMk_right t x
    have hmap : MapsTo (fun y : CoordinateSpace d ↦ (t, y)) univ S := fun y _ ↦ ⟨ht, trivial⟩
    have hcomp := hdiff_iter.hasFDerivWithinAt.comp x hfd_inr.hasFDerivWithinAt hmap
    have hcomp_at : HasFDerivAt (fun y : CoordinateSpace d ↦ iteratedFDerivWithin ℝ k g S (t, y))
        ((fderivWithin ℝ (iteratedFDerivWithin ℝ k g S) S (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (CoordinateSpace d))) x :=
      hasFDerivWithinAt_univ.mp hcomp
    have hcomp_app : HasFDerivAt
        (fun y : CoordinateSpace d ↦ (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin k ↦ ℝ × CoordinateSpace d) ℂ (fun i ↦ (0, Fin.tail v i)))
          (iteratedFDerivWithin ℝ k g S (t, y)))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × CoordinateSpace d) ℂ
          (fun i ↦ (0, Fin.tail v i))).comp
          ((fderivWithin ℝ (iteratedFDerivWithin ℝ k g S) S (t, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ (CoordinateSpace d)))) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × CoordinateSpace d) ℂ
        (fun i ↦ (0, Fin.tail v i))).hasFDerivAt.comp x hcomp_at
    have hval : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ g (t, z)) y (Fin.tail v)) x (v 0) =
        fderivWithin ℝ (iteratedFDerivWithin ℝ k g S) S (t, x) (0, v 0)
          (fun i ↦ (0, Fin.tail v i)) := by
      have heq_f : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ g (t, z)) y (Fin.tail v)) x =
          fderiv ℝ (fun y ↦ (ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin k ↦ ℝ × CoordinateSpace d) ℂ (fun i ↦ (0, Fin.tail v i)))
            (iteratedFDerivWithin ℝ k g S (t, y))) x := by rw [hfun]
      rw [heq_f, hcomp_app.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hsucc_eq : fderiv ℝ (iteratedFDeriv ℝ k (fun z ↦ g (t, z))) x (v 0) (Fin.tail v) =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ g (t, z)) y (Fin.tail v)) x (v 0) := by
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z ↦ g (t, z))) x := by
        have hslice_cd : ContDiff ℝ ∞ (fun z ↦ g (t, z)) := by
          rw [← contDiffOn_univ]
          exact hg.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
        exact (hslice_cd.iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp) x
      have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ CoordinateSpace d) ℂ
        (Fin.tail v)).hasFDerivAt.comp x hdiff_k.hasFDerivAt).fderiv
      have h2 := congrArg (fun L ↦ L (v 0)) h1
      simpa [Function.comp_def] using h2.symm
    rw [hsucc_eq, hval]
    rfl

/-- Spatial slices of a `HasBoundedDerivsOn (Icc 0 T ×ˢ univ)` function have temperate growth
and uniform derivative bounds independent of `t ∈ [0, T]`. -/
theorem hasTemperateGrowth_slice {T : ℝ} (hT : 0 < T) {f : ℝ → CoordinateSpace d → ℂ}
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (f t).HasTemperateGrowth ∧
      ∀ k : ℕ, ∀ M : ℝ,
        (∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
          ‖iteratedFDerivWithin ℝ k (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ M) →
        ∀ x : CoordinateSpace d, ‖iteratedFDeriv ℝ k (f t) x‖ ≤ M := by
  have hnorm_le : ∀ k x, ‖iteratedFDeriv ℝ k (f t) x‖ ≤
      ‖iteratedFDerivWithin ℝ k (Function.uncurry f) (Icc 0 T ×ˢ univ) (t, x)‖ := fun k x ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    change ‖iteratedFDeriv ℝ k (fun y ↦ Function.uncurry f (t, y)) x v‖ ≤ _
    rw [iteratedFDeriv_slice_eq hT hf.1 ht k x v]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hprod_norm : ∏ i : Fin k, ‖((0 : ℝ), v i)‖ = ∏ i : Fin k, ‖v i‖ :=
      Finset.prod_congr rfl fun i _ ↦ by simp [Prod.norm_def]
    rw [hprod_norm]
  have hslice_cd : ContDiff ℝ ∞ (f t) := by
    rw [← contDiffOn_univ]
    exact hf.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, trivial⟩
  refine ⟨⟨hslice_cd, fun k ↦ ?_⟩, fun k M hM x ↦ (hnorm_le k x).trans (hM (t, x) ⟨ht, trivial⟩)⟩
  obtain ⟨Mk, hMk0, hMk⟩ := hf.2 k
  refine ⟨0, Mk, fun x ↦ ?_⟩
  simpa using (hnorm_le k x).trans (hMk (t, x) ⟨ht, trivial⟩)

/-- Uniform time-Lipschitz bound on spatial derivatives of slices. -/
theorem norm_iteratedFDeriv_slice_sub_le {T : ℝ} (hT : 0 < T) {f : ℝ → CoordinateSpace d → ℂ}
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (k : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
      ‖iteratedFDerivWithin ℝ (k + 1) (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (x : CoordinateSpace d) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f t₁ y - f t₂ y) x‖ ≤ M * |t₁ - t₂| := by
  let S : Set (ℝ × CoordinateSpace d) := Icc 0 T ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have h1 := (hasTemperateGrowth_slice hT hf ht₁).1.1
  have h2 := (hasTemperateGrowth_slice hT hf ht₂).1.1
  have hsub_eq : iteratedFDeriv ℝ k (fun y ↦ f t₁ y - f t₂ y) x =
      iteratedFDeriv ℝ k (f t₁) x - iteratedFDeriv ℝ k (f t₂) x := by
    have hfun : (fun y ↦ f t₁ y - f t₂ y) = f t₁ - f t₂ := rfl
    rw [hfun]
    exact iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp))
  rw [hsub_eq]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [sub_apply]
  change ‖iteratedFDeriv ℝ k (fun y ↦ Function.uncurry f (t₁, y)) x v -
      iteratedFDeriv ℝ k (fun y ↦ Function.uncurry f (t₂, y)) x v‖ ≤ _
  rw [iteratedFDeriv_slice_eq hT hf.1 ht₁ k x v, iteratedFDeriv_slice_eq hT hf.1 ht₂ k x v]
  let φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × CoordinateSpace d) ℂ :=
    fun τ ↦ iteratedFDerivWithin ℝ k (Function.uncurry f) S (τ, x)
  have hcd : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k (Function.uncurry f) S) S := fun p hp ↦
    (hf.1 p hp).iteratedFDerivWithin_right (m := ∞) hS (by simp) hp
  have hφ_diff : DifferentiableOn ℝ φ (Icc 0 T) :=
    (hcd.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun τ hτ ↦ ⟨hτ, trivial⟩).differentiableOn (by simp)
  have hφ_deriv : ∀ τ ∈ Icc 0 T, ‖fderivWithin ℝ φ (Icc 0 T) τ‖ ≤ M := fun τ hτ ↦ by
    have hd_iter : HasFDerivWithinAt (iteratedFDerivWithin ℝ k (Function.uncurry f) S)
        (fderivWithin ℝ (iteratedFDerivWithin ℝ k (Function.uncurry f) S) S (τ, x)) S (τ, x) :=
      (hcd.differentiableOn (by simp) (τ, x) ⟨hτ, trivial⟩).hasFDerivWithinAt
    have hd_inl := hasFDerivWithinAt_prodMk_left x (Icc 0 T) τ
    have hmap : MapsTo (fun σ : ℝ ↦ (σ, x)) (Icc 0 T) S := fun σ hσ ↦ ⟨hσ, trivial⟩
    have hcomp : HasFDerivWithinAt φ
        ((fderivWithin ℝ (iteratedFDerivWithin ℝ k (Function.uncurry f) S) S (τ, x)).comp
          (ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d))) (Icc 0 T) τ :=
      hd_iter.comp τ hd_inl hmap
    rw [hcomp.fderivWithin (uniqueDiffOn_Icc hT τ hτ)]
    have hnorm_inl : ‖ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
      simp [Prod.norm_def]
    have hnorm_iter : ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k (Function.uncurry f) S) S (τ, x)‖ =
        ‖iteratedFDerivWithin ℝ (k + 1) (Function.uncurry f) S (τ, x)‖ := by
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [hnorm_iter]
    calc ‖iteratedFDerivWithin ℝ (k + 1) (Function.uncurry f) S (τ, x)‖ *
          ‖ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d)‖
        ≤ ‖iteratedFDerivWithin ℝ (k + 1) (Function.uncurry f) S (τ, x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hnorm_inl (norm_nonneg _)
      _ = ‖iteratedFDerivWithin ℝ (k + 1) (Function.uncurry f) S (τ, x)‖ := mul_one _
      _ ≤ M := hM (τ, x) ⟨hτ, trivial⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le
    (fun τ hτ ↦ hφ_diff τ hτ) hφ_deriv (convex_Icc 0 T) ht₂ ht₁
  have hprod_norm : ∏ i : Fin k, ‖((0 : ℝ), v i)‖ = ∏ i : Fin k, ‖v i‖ :=
    Finset.prod_congr rfl fun i _ ↦ by simp [Prod.norm_def]
  calc ‖φ t₁ (fun i ↦ (0, v i)) - φ t₂ (fun i ↦ (0, v i))‖
      = ‖(φ t₁ - φ t₂) (fun i ↦ (0, v i))‖ := rfl
    _ ≤ ‖φ t₁ - φ t₂‖ * ∏ i : Fin k, ‖((0 : ℝ), v i)‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖φ t₁ - φ t₂‖ * ∏ i : Fin k, ‖v i‖ := by rw [hprod_norm]
    _ ≤ (M * ‖t₁ - t₂‖) * ∏ i : Fin k, ‖v i‖ :=
        mul_le_mul_of_nonneg_right hmvt (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = M * |t₁ - t₂| * ∏ i : Fin k, ‖v i‖ := by rw [Real.norm_eq_abs]

/-- Operator-norm continuity of `t ↦ spatialMulCLM hr ... (f (clampT hT t))` on `[0, T]`. -/
theorem continuousOn_spatialMulCLM {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r)
    {f : ℝ → CoordinateSpace d → ℂ}
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (h_tg : ∀ t : ℝ, (f (clampT hT t)).HasTemperateGrowth)
    (h_bd : ∀ t : ℝ, ∃ M, 0 ≤ M ∧
      ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j (f (clampT hT t)) x‖ ≤ M) :
    ContinuousOn (fun t : ℝ ↦ spatialMulCLM hr (h_tg t) (h_bd t)) (Icc 0 T) := by
  have hM_all : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ ⌊r⌋₊ + 1,
      ∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
        ‖iteratedFDerivWithin ℝ (j + 1) (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ M := by
    have hex : ∀ j : Fin (⌊r⌋₊ + 2), ∃ M : ℝ, 0 ≤ M ∧
        ∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
          ‖iteratedFDerivWithin ℝ ((j : ℕ) + 1) (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ M :=
      fun j ↦ hf.2 ((j : ℕ) + 1)
    choose Mf hMf0 hMf using hex
    refine ⟨∑ j : Fin (⌊r⌋₊ + 2), Mf j, Finset.sum_nonneg fun j _ ↦ hMf0 j, fun j hj p hp ↦ ?_⟩
    exact (hMf ⟨j, Nat.lt_succ_of_le hj⟩ p hp).trans
      (Finset.single_le_sum (fun i _ ↦ hMf0 i) (Finset.mem_univ _))
  obtain ⟨M, hM0, hM⟩ := hM_all
  refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_
  let K : ℝ := (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * M + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun τ hτ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hsub_tg : (fun x ↦ f (clampT hT τ) x - f (clampT hT t) x).HasTemperateGrowth :=
    (h_tg τ).sub (h_tg t)
  have hsub_bd : ∀ j ≤ ⌊r⌋₊ + 1, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ f (clampT hT τ) y - f (clampT hT t) y) x‖ ≤ M * |τ - t| := by
    intro j hj x
    rw [clampT_of_mem hT hτ, clampT_of_mem hT ht]
    exact norm_iteratedFDeriv_slice_sub_le hT hf j hM0 (hM j hj) hτ ht x
  have hsub_ex : ∃ M', 0 ≤ M' ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y ↦ f (clampT hT τ) y - f (clampT hT t) y) x‖ ≤ M' :=
    ⟨M * |τ - t|, by positivity, hsub_bd⟩
  have heq : spatialMulCLM hr (h_tg τ) (h_bd τ) - spatialMulCLM hr (h_tg t) (h_bd t) =
      spatialMulCLM hr hsub_tg hsub_ex :=
    (spatialMulCLM_sub hr (h_tg τ) (h_tg t) (h_bd τ) (h_bd t) hsub_ex).symm
  rw [heq]
  have hnorm := norm_spatialMulCLM_le hr hsub_tg hsub_ex (M := M * |τ - t|) (by positivity) hsub_bd
  rw [Real.norm_eq_abs] at hdist
  have hlt : (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * (M * |τ - t|) < ε := by
    have hK_lt : K * |τ - t| < ε := (lt_div_iff₀' hK).mp hdist
    have hle : (2 + (d : ℝ)) ^ (⌊r⌋₊ + 1) * (M * |τ - t|) ≤ K * |τ - t| := by
      dsimp only [K]
      nlinarith [abs_nonneg (τ - t)]
    exact lt_of_le_of_lt hle hK_lt
  exact lt_of_le_of_lt hnorm hlt

/-- Time partial derivative slice `∂_t f(t, x) = D_{(t, x)} f (1, 0)` on `[0, T] × ℝ^d`. -/
def dtSlice (f : ℝ → CoordinateSpace d → ℂ) (T t : ℝ) (x : CoordinateSpace d) : ℂ :=
  fderivWithin ℝ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (t, x) (1, 0)

theorem continuous_dtSlice {T : ℝ} (hT : 0 < T) {f : ℝ → CoordinateSpace d → ℂ}
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (dtSlice f T t) := by
  let S : Set (ℝ × CoordinateSpace d) := Icc 0 T ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hfd_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry f) S) S :=
    (hf.1.fderivWithin (m := ∞) hS (by simp)).continuousOn
  have h1 :
      Continuous (fun x : CoordinateSpace d ↦ fderivWithin ℝ (Function.uncurry f) S (t, x)) := by
    rw [← continuousOn_univ]
    exact hfd_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, trivial⟩
  exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : CoordinateSpace d))).continuous.comp h1

theorem norm_dtSlice_le {T : ℝ} (hT : 0 < T) {f : ℝ → CoordinateSpace d → ℂ}
    {M₁ : ℝ} (hM₁ : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
      ‖iteratedFDerivWithin ℝ 1 (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ M₁)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : CoordinateSpace d) :
    ‖dtSlice f T t x‖ ≤ M₁ := by
  have hS : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have h1 : ‖dtSlice f T t x‖ ≤
      ‖fderivWithin ℝ (Function.uncurry f) (Icc 0 T ×ˢ univ) (t, x)‖ *
        ‖((1 : ℝ), (0 : CoordinateSpace d))‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hnorm1 : ‖((1 : ℝ), (0 : CoordinateSpace d))‖ = 1 := by simp [Prod.norm_def]
  rw [hnorm1, mul_one, ← norm_iteratedFDerivWithin_one (Function.uncurry f)
    (hS (t, x) ⟨ht, trivial⟩)] at h1
  exact h1.trans (hM₁ (t, x) ⟨ht, trivial⟩)

/-- Uniform quadratic Taylor remainder bound in time for `f` on `[0, T] × ℝ^d`. -/
private lemma norm_sub_sub_mul_dtSlice_le {T : ℝ} (hT : 0 < T) {f : ℝ → CoordinateSpace d → ℂ}
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    {M₂ : ℝ} (hM₂0 : 0 ≤ M₂)
    (hM₂ : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (CoordinateSpace d)),
      ‖iteratedFDerivWithin ℝ 2 (Function.uncurry f) (Icc 0 T ×ˢ univ) p‖ ≤ M₂)
    {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : CoordinateSpace d) :
    ‖f τ x - f t x - (τ - t) • dtSlice f T t x‖ ≤ M₂ * |τ - t| ^ 2 := by
  let S : Set (ℝ × CoordinateSpace d) := Icc 0 T ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hmap : MapsTo (fun s : ℝ ↦ (s, x)) (Icc 0 T) S := fun s hs ↦ ⟨hs, trivial⟩
  have hd_f : ∀ σ ∈ Icc 0 T,
      HasDerivWithinAt (fun s : ℝ ↦ f s x) (dtSlice f T σ x) (Icc 0 T) σ := fun σ hσ ↦ by
    have hdf := (hf.1.differentiableOn (by simp) (σ, x) ⟨hσ, trivial⟩).hasFDerivWithinAt
    have hinl := hasFDerivWithinAt_prodMk_left x (Icc 0 T) σ
    have hcomp := hdf.comp σ hinl hmap
    simpa [Function.comp_def, dtSlice, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using hcomp.hasDerivWithinAt
  have hdt_lip : ∀ σ ∈ Icc 0 T, ‖dtSlice f T σ x - dtSlice f T t x‖ ≤ M₂ * |σ - t| := by
    intro σ hσ
    let ψ : ℝ → (ℝ × CoordinateSpace d →L[ℝ] ℂ) :=
      fun s ↦ fderivWithin ℝ (Function.uncurry f) S (s, x)
    have hcd : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry f) S) S :=
      hf.1.fderivWithin (m := ∞) hS (by simp)
    have hψ_cd : ContDiffOn ℝ ∞ ψ (Icc 0 T) :=
      hcd.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, trivial⟩
    have hψ_bd : ∀ s ∈ Icc 0 T, ‖fderivWithin ℝ ψ (Icc 0 T) s‖ ≤ M₂ := fun s hs ↦ by
      have hd1 := (hcd.differentiableOn (by simp) (s, x) ⟨hs, trivial⟩).hasFDerivWithinAt
      have hinl := hasFDerivWithinAt_prodMk_left x (Icc 0 T) s
      have hcomp := hd1.comp s hinl hmap
      rw [show ψ = fderivWithin ℝ (Function.uncurry f) S ∘ fun τ ↦ (τ, x) from rfl,
        hcomp.fderivWithin (uniqueDiffOn_Icc hT s hs)]
      have hnorm_inl : ‖ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
        simp [Prod.norm_def]
      have hnorm2 : ‖fderivWithin ℝ (fderivWithin ℝ (Function.uncurry f) S) S (s, x)‖ =
          ‖iteratedFDerivWithin ℝ 2 (Function.uncurry f) S (s, x)‖ := by
        rw [iteratedFDerivWithin_succ_eq_comp_right hS ⟨hs, trivial⟩, Function.comp_apply,
          LinearIsometryEquiv.norm_map,
          norm_iteratedFDerivWithin_one (fderivWithin ℝ (Function.uncurry f) S)
            (hS (s, x) ⟨hs, trivial⟩)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h2 := hM₂ (s, x) ⟨hs, trivial⟩
      calc ‖fderivWithin ℝ (fderivWithin ℝ (Function.uncurry f) S) S (s, x)‖ *
            ‖ContinuousLinearMap.inl ℝ ℝ (CoordinateSpace d)‖
          ≤ ‖fderivWithin ℝ (fderivWithin ℝ (Function.uncurry f) S) S (s, x)‖ * 1 :=
            mul_le_mul_of_nonneg_left hnorm_inl (norm_nonneg _)
        _ = ‖iteratedFDerivWithin ℝ 2 (Function.uncurry f) S (s, x)‖ := by rw [mul_one, hnorm2]
        _ ≤ M₂ := h2
    have hmvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (fun s hs ↦ (hψ_cd.differentiableOn (by simp)) s hs) hψ_bd (convex_Icc 0 T) ht hσ
    have hnorm1 : ‖((1 : ℝ), (0 : CoordinateSpace d))‖ = 1 := by simp [Prod.norm_def]
    calc ‖dtSlice f T σ x - dtSlice f T t x‖
        = ‖(ψ σ - ψ t) ((1 : ℝ), (0 : CoordinateSpace d))‖ := rfl
      _ ≤ ‖ψ σ - ψ t‖ * ‖((1 : ℝ), (0 : CoordinateSpace d))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖ψ σ - ψ t‖ := by rw [hnorm1, mul_one]
      _ ≤ M₂ * ‖σ - t‖ := hmvt
      _ = M₂ * |σ - t| := by rw [Real.norm_eq_abs]
  let h : ℝ → ℂ := fun s ↦ f s x - f t x - (s - t) • dtSlice f T t x
  have hh_deriv : ∀ σ ∈ uIcc t τ,
      HasDerivWithinAt h (dtSlice f T σ x - dtSlice f T t x) (uIcc t τ) σ := fun σ hσ ↦ by
    have hsub_icc : uIcc t τ ⊆ Icc 0 T := uIcc_subset_Icc ht hτ
    have h1 := (hd_f σ (hsub_icc hσ)).mono hsub_icc
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ (s - t) • dtSlice f T t x)
        (dtSlice f T t x) (uIcc t τ) σ := by
      simpa using ((hasDerivWithinAt_id σ (uIcc t τ)).sub_const t).smul_const (dtSlice f T t x)
    exact (h1.sub_const (f t x)).sub h2
  by_cases hteq : t = τ
  · subst hteq; simp
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun σ hσ ↦ hh_deriv σ hσ)
      (fun σ hσ ↦ by
        have hsub_icc : uIcc t τ ⊆ Icc 0 T := uIcc_subset_Icc ht hτ
        have hdist_le : |σ - t| ≤ |τ - t| := by
          rw [abs_le]
          rcases le_total t τ with hle | hle
          · rw [uIcc_of_le hle] at hσ
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            constructor <;> linarith [hσ.1, hσ.2]
          · rw [uIcc_of_ge hle] at hσ
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            constructor <;> linarith [hσ.1, hσ.2]
        exact (hdt_lip σ (hsub_icc hσ)).trans (mul_le_mul_of_nonneg_left hdist_le hM₂0))
      (convex_uIcc t τ) left_mem_uIcc right_mem_uIcc
    have hht : h t = 0 := by simp [h]
    rw [hht, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] at hmvt
    exact hmvt

/-- Operator-norm time differentiability of `t ↦ scalarMulL2 (f (clampT hT t))` in `L² →L[ℂ] L²`. -/
theorem hasDerivWithinAt_scalarMulL2 {T : ℝ} (hT : 0 < T) {f : ℝ → CoordinateSpace d → ℂ}
    (hf : HasBoundedDerivsOn (Icc 0 T ×ˢ (univ : Set (CoordinateSpace d))) (Function.uncurry f))
    (h_cont : ∀ t : ℝ, Continuous (f (clampT hT t)))
    (h_bd : ∀ t : ℝ, ∃ C, ∀ x, ‖f (clampT hT t) x‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hdt_cont : Continuous (dtSlice f T t))
    (hdt_bd : ∃ C, ∀ x, ‖dtSlice f T t x‖ ≤ C) :
    HasDerivWithinAt (fun τ : ℝ ↦ scalarMulL2 (f (clampT hT τ)) (h_cont τ) (h_bd τ))
      (scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd) (Icc 0 T) t := by
  obtain ⟨M₂, hM₂0, hM₂⟩ := hf.2 2
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hpos : 0 < c / (M₂ + 1) := div_pos hc (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hpos] with τ hτ_ball hτ
  rw [Metric.mem_ball, Real.dist_eq] at hτ_ball
  have hrem_cont : Continuous (fun x ↦ f τ x - f t x - (τ - t) • dtSlice f T t x) :=
    (((h_cont τ).congr (fun x ↦ by rw [clampT_of_mem hT hτ])).sub
      ((h_cont t).congr (fun x ↦ by rw [clampT_of_mem hT ht]))).sub
      (hdt_cont.const_smul (τ - t))
  have hrem_bd : ∃ C, ∀ x, ‖f τ x - f t x - (τ - t) • dtSlice f T t x‖ ≤ C :=
    ⟨M₂ * |τ - t| ^ 2, fun x ↦ norm_sub_sub_mul_dtSlice_le hT hf hM₂0 hM₂ ht hτ x⟩
  have hsub_eq : scalarMulL2 (f (clampT hT τ)) (h_cont τ) (h_bd τ) -
      scalarMulL2 (f (clampT hT t)) (h_cont t) (h_bd t) -
      (τ - t) • scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd =
      scalarMulL2 (fun x ↦ f τ x - f t x - (τ - t) • dtSlice f T t x) hrem_cont hrem_bd := by
    ext1 u
    refine Lp.ext ?_
    have hsm : (((τ - t) • scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd u : Lp ℂ 2 volume) :
        _ → ℂ) =ᵐ[volume] fun x ↦ (τ - t) • (dtSlice f T t x * (u : _ → ℂ) x) := by
      filter_upwards [Lp.coeFn_smul (τ - t) (scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd u),
        coeFn_scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd u] with x h1 h2
      rw [h1, Pi.smul_apply, h2]
    filter_upwards [Lp.coeFn_sub
        (scalarMulL2 (f (clampT hT τ)) (h_cont τ) (h_bd τ) u -
          scalarMulL2 (f (clampT hT t)) (h_cont t) (h_bd t) u)
        ((τ - t) • scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd u),
      Lp.coeFn_sub (scalarMulL2 (f (clampT hT τ)) (h_cont τ) (h_bd τ) u)
        (scalarMulL2 (f (clampT hT t)) (h_cont t) (h_bd t) u),
      coeFn_scalarMulL2 (f (clampT hT τ)) (h_cont τ) (h_bd τ) u,
      coeFn_scalarMulL2 (f (clampT hT t)) (h_cont t) (h_bd t) u,
      hsm,
      coeFn_scalarMulL2 (fun x ↦ f τ x - f t x - (τ - t) • dtSlice f T t x) hrem_cont hrem_bd u]
      with x hsub1 hsub2 h1 h2 h3 h4
    change (((scalarMulL2 (f (clampT hT τ)) (h_cont τ) (h_bd τ) u -
        scalarMulL2 (f (clampT hT t)) (h_cont t) (h_bd t) u) -
        (τ - t) • scalarMulL2 (dtSlice f T t) hdt_cont hdt_bd u : Lp ℂ 2 volume) : _ → ℂ) x = _
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h1, h2, h3, h4,
      clampT_of_mem hT hτ, clampT_of_mem hT ht, Complex.real_smul, Complex.real_smul]
    ring
  rw [hsub_eq]
  have hnorm := norm_scalarMulL2_le hrem_cont hrem_bd
    (M := M₂ * |τ - t| ^ 2) (by positivity)
    (fun x ↦ norm_sub_sub_mul_dtSlice_le hT hf hM₂0 hM₂ ht hτ x)
  refine hnorm.trans ?_
  rw [Real.norm_eq_abs, sq]
  have hMlt : M₂ * |τ - t| ≤ c := by
    have h1 : (M₂ + 1) * |τ - t| < c := (lt_div_iff₀' (by positivity : 0 < M₂ + 1)).mp hτ_ball
    nlinarith [abs_nonneg (τ - t)]
  calc M₂ * (|τ - t| * |τ - t|) = (M₂ * |τ - t|) * |τ - t| := by ring
    _ ≤ c * |τ - t| := mul_le_mul_of_nonneg_right hMlt (abs_nonneg _)

end TimeSlices

end TauCeti
