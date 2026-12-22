module

public import PaperLib.Analysis.Toeplitz.BlockOperator
public import PaperLib.Analysis.Toeplitz.LoopWinding

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.ContinuousFamily

/-!
# Gohberg's Fredholm Criterion and Index Theorem for Block Toeplitz Operators

This module establishes the Fredholm theory, essential spectrum, Gohberg index formula, and
sequence-space (`ℓ²(ℕ)` and `ℓ²(ℤ)`) spectral theorems for finite-multiplicity block Toeplitz and
block Laurent operators with continuous `(k × k)` matrix-valued symbols on `UnitAddCircle`:

- **Fredholmness criterion and essential spectrum**: `Toeplitz.isFredholm_blockToeplitz_iff` proves
  that `blockToeplitz f` is Fredholm on `HardyVecSpace k` if and only if `det(f(t)) ≠ 0` for every
  `t ∈ UnitAddCircle`, combining Atkinson's theorem with block Toeplitz semicommutator compactness
  for sufficiency and pairwise-orthogonal high-frequency Hardy Dirichlet wave-packets for necessity;
  `Toeplitz.essentialSpectrum_blockToeplitz` identifies the Fredholm essential spectrum of
  `blockToeplitz f` with `Toeplitz.detRange f`.
- **Gohberg's block Toeplitz index formula and Weyl/spectral corollaries**:
  `Toeplitz.index_blockToeplitz` proves `ind(T_f) = -wind(det ∘ f)` by deforming `f` inside
  `GL_k(ℂ)` to `diag(1, …, 1, e_w)` (`Toeplitz.exists_gl_homotopy_diagonal_fourier`), invoking local
  constancy of the Fredholm index along continuous paths of Fredholm operators, and evaluating the
  diagonal monomial index sum; `Toeplitz.isWeyl_blockToeplitz_iff` and
  `Toeplitz.mem_spectrum_blockToeplitz_of_unitCircleWinding_ne_zero` deduce the Weyl-operator
  characterization and winding-number spectral inclusion.
- **Interleaved sequence-space operators on `ℓ²(ℕ)` and `ℓ²(ℤ)`**: `Toeplitz.blockToeplitzLp` and
  `Toeplitz.blockLaurentLp` conjugate `blockToeplitz f` and `blockLaurent f` across the canonical
  interleaving unitary equivalences `Toeplitz.hardyVecEquivLp` and `Toeplitz.circleL2VecEquivLp`,
  recording their block-Toeplitz and block-Laurent Fourier matrix entries on standard basis vectors
  and transferring Fredholmness, Fredholm index, essential spectrum, and full spectrum.

## Main declarations

* `Toeplitz.isFredholm_blockToeplitz_iff`, `Toeplitz.essentialSpectrum_blockToeplitz`.
* `Toeplitz.index_blockToeplitz`, `Toeplitz.isWeyl_blockToeplitz_iff`,
  `Toeplitz.mem_spectrum_blockToeplitz_of_unitCircleWinding_ne_zero`.
* `Toeplitz.blockToeplitzLp`, `Toeplitz.blockToeplitzLp_single_apply`,
  `Toeplitz.isFredholm_blockToeplitzLp_iff`, `Toeplitz.essentialSpectrum_blockToeplitzLp`,
  `Toeplitz.index_blockToeplitzLp`, `Toeplitz.spectrum_blockToeplitzLp`,
  `Toeplitz.mem_spectrum_blockToeplitzLp_of_unitCircleWinding_ne_zero`.
* `Toeplitz.blockLaurentLp`, `Toeplitz.blockLaurentLp_single_apply`,
  `Toeplitz.isFredholm_blockLaurentLp_iff`, `Toeplitz.essentialSpectrum_blockLaurentLp`,
  `Toeplitz.spectrum_blockLaurentLp`.

## References

* Habib Ammari, Silvio Barandun, Yannick De Bruijn, Ping Liu, Clemens Thalhammer, *Spectra and
  pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the
  non-Hermitian skin effect*, arXiv:2401.12626 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix unitInterval

namespace Toeplitz

/-! ### 1. Fredholm Criterion and Essential Spectrum of Block Toeplitz Operators -/

private lemma continuous_sum_finset {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x :=
      Continuous.add (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.sum_cons ha] using h

private lemma continuous_prod_finset {X M ι : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h : Continuous fun x ↦ f a x * ∏ i ∈ s, f i x :=
      Continuous.mul (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.prod_cons ha] using h

private def continuousMatrixInv {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (hf : ∀ t : UnitAddCircle, (f t).det ≠ 0) :
    C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) where
  toFun t := (f t)⁻¹
  continuous_toFun := by
    have hadj : Continuous fun t : UnitAddCircle ↦ (f t).adjugate := by
      refine continuous_matrix fun i j ↦ ?_
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuous_sum_finset _ fun τ _ ↦ Continuous.smul continuous_const ?_
      refine continuous_prod_finset _ fun r _ ↦ ?_
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply_apply _ _).comp f.continuous
    have hsmul : Continuous fun t : UnitAddCircle ↦ ((f t).det)⁻¹ • (f t).adjugate :=
      (f.continuous.matrix_det.inv₀ hf).smul hadj
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv'] using hsmul

private lemma three_pow_add_lt_succ (m : ℕ) : 3 ^ m + m < 3 ^ (m + 1) := by
  have hm : m < 2 * 3 ^ m := by
    induction m with
    | zero => norm_num
    | succ r ih =>
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
      rw [pow_succ]
      omega
  rw [pow_succ]
  omega

private def hardyDirichletSum (t₀ : UnitAddCircle) (n : ℕ) : TauCeti.HardySpace :=
  ∑ j ∈ Finset.range (n + 1),
    (AddCircle.fourier (T := 1) (-1) t₀) ^ (3 ^ n + j) • TauCeti.hardyBasis (3 ^ n + j)

private def hardyDirichletPacket (t₀ : UnitAddCircle) (n : ℕ) : TauCeti.HardySpace :=
  (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) • hardyDirichletSum t₀ n

private lemma norm_fourier_unitAddCircle (m : ℤ) (t : UnitAddCircle) :
    ‖AddCircle.fourier (T := 1) m t‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

private lemma inner_hardyDirichletSum_self (t₀ : UnitAddCircle) (n : ℕ) :
    ⟪hardyDirichletSum t₀ n, hardyDirichletSum t₀ n⟫_ℂ = (n + 1 : ℂ) := by
  classical
  rw [hardyDirichletSum, sum_inner]
  have hterm (j : ℕ) :
      ⟪(AddCircle.fourier (T := 1) (-1) t₀) ^ (3 ^ n + j) • TauCeti.hardyBasis (3 ^ n + j),
        ∑ l ∈ Finset.range (n + 1),
          (AddCircle.fourier (T := 1) (-1) t₀) ^ (3 ^ n + l) •
            TauCeti.hardyBasis (3 ^ n + l)⟫_ℂ =
        if j ∈ Finset.range (n + 1) then (1 : ℂ) else 0 := by
    rw [inner_sum]
    by_cases hj : j ∈ Finset.range (n + 1)
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), inner_self_eq_norm_sq_to_K,
          TauCeti.hardyBasis.orthonormal.1]
        simp only [RCLike.ofReal_one, one_pow, mul_one]
        rw [map_pow, ← mul_pow]
        have hmul :
            (starRingEnd ℂ) (AddCircle.fourier (T := 1) (-1) t₀) *
              AddCircle.fourier (T := 1) (-1) t₀ = 1 := by
          have hs :
              (starRingEnd ℂ) (AddCircle.fourier (T := 1) (-1) t₀) =
                AddCircle.fourier (T := 1) 1 t₀ := by
            rw [← AddCircle.fourier_neg, neg_neg]
          rw [hs, mul_comm, TauCeti.fourier_neg_mul_fourier]
        rw [hmul, one_pow]
      · intro l _ hlj
        have hne : 3 ^ n + j ≠ 3 ^ n + l := by omega
        rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
          TauCeti.hardyBasis.orthonormal.2 hne, mul_zero, mul_zero]
      · intro hj'; exact absurd hj hj'
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlj : j ≠ l := fun h ↦ hj (h ▸ hl)
      have hne : 3 ^ n + j ≠ 3 ^ n + l := by omega
      rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
        TauCeti.hardyBasis.orthonormal.2 hne, mul_zero, mul_zero]
  calc ∑ j ∈ Finset.range (n + 1),
        ⟪(AddCircle.fourier (T := 1) (-1) t₀) ^ (3 ^ n + j) • TauCeti.hardyBasis (3 ^ n + j),
          hardyDirichletSum t₀ n⟫_ℂ
      = ∑ j ∈ Finset.range (n + 1), (1 : ℂ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hardyDirichletSum, hterm j]
            simp [hj]
    _ = (n + 1 : ℂ) := by simp

private lemma norm_hardyDirichletPacket (t₀ : UnitAddCircle) (n : ℕ) :
    ‖hardyDirichletPacket t₀ n‖ = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  have hsum_inner := inner_hardyDirichletSum_self t₀ n
  rw [inner_self_eq_norm_sq_to_K] at hsum_inner
  have hsum_sq : ‖hardyDirichletSum t₀ n‖ ^ 2 = (n : ℝ) + 1 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hsum_inner)
  have hsum_norm : ‖hardyDirichletSum t₀ n‖ = Real.sqrt ((n : ℝ) + 1) := by
    rw [← hsum_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hardyDirichletPacket, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hsqrt_pos), hsum_norm, inv_mul_cancel₀ hsqrt_pos.ne']

private lemma inner_hardyDirichletPacket_of_ne (t₀ : UnitAddCircle) {m n : ℕ} (hmn : m ≠ n) :
    ⟪hardyDirichletPacket t₀ m, hardyDirichletPacket t₀ n⟫_ℂ = 0 := by
  have hlt (a b : ℕ) (hab : a < b) :
      ⟪hardyDirichletPacket t₀ a, hardyDirichletPacket t₀ b⟫_ℂ = 0 := by
    rw [hardyDirichletPacket, hardyDirichletPacket, inner_smul_left (𝕜 := ℂ),
      inner_smul_right (𝕜 := ℂ), hardyDirichletSum, hardyDirichletSum, sum_inner]
    have h0 : ∑ j ∈ Finset.range (a + 1),
        ⟪(AddCircle.fourier (T := 1) (-1) t₀) ^ (3 ^ a + j) • TauCeti.hardyBasis (3 ^ a + j),
          ∑ l ∈ Finset.range (b + 1),
            (AddCircle.fourier (T := 1) (-1) t₀) ^ (3 ^ b + l) •
              TauCeti.hardyBasis (3 ^ b + l)⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hja : j < a + 1 := Finset.mem_range.mp hj
      have hpow_le : 3 ^ (a + 1) ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      have hlt_idx : 3 ^ a + j < 3 ^ b + l :=
        lt_of_lt_of_le (lt_of_le_of_lt (by omega) (three_pow_add_lt_succ a)) (by omega)
      rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
        TauCeti.hardyBasis.orthonormal.2 hlt_idx.ne, mul_zero, mul_zero]
    rw [h0, mul_zero, mul_zero]
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt m n h
  · exact absurd rfl hmn
  · rw [← inner_conj_symm, hlt n m h, map_zero]

private lemma norm_shift_hardyDirichletSum_sub_le (t₀ : UnitAddCircle) (n : ℕ) :
    ‖TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) (hardyDirichletSum t₀ n) -
        AddCircle.fourier (T := 1) 1 t₀ • hardyDirichletSum t₀ n‖ ≤ 2 := by
  set z₀ : ℂ := AddCircle.fourier (T := 1) 1 t₀
  set w₀ : ℂ := AddCircle.fourier (T := 1) (-1) t₀
  have hzw : z₀ * w₀ = 1 := by
    dsimp [z₀, w₀]; rw [mul_comm]; exact TauCeti.fourier_neg_mul_fourier 1 t₀
  have hS : TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) (hardyDirichletSum t₀ n) =
      (∑ j ∈ Finset.range n, w₀ ^ (3 ^ n + j) • TauCeti.hardyBasis (3 ^ n + j + 1)) +
        w₀ ^ (3 ^ n + n) • TauCeti.hardyBasis (3 ^ n + n + 1) := by
    rw [hardyDirichletSum, map_sum, Finset.sum_range_succ]
    simp [w₀, map_smul, TauCeti.toeplitz_fourierLp_one_hardyBasis]
  have hz : z₀ • hardyDirichletSum t₀ n =
      (∑ j ∈ Finset.range n, w₀ ^ (3 ^ n + j) • TauCeti.hardyBasis (3 ^ n + j + 1)) +
        (z₀ * w₀ ^ (3 ^ n)) • TauCeti.hardyBasis (3 ^ n) := by
    rw [hardyDirichletSum, Finset.smul_sum, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      have hidx : 3 ^ n + (j + 1) = 3 ^ n + j + 1 := by omega
      have hcoeff : z₀ * w₀ ^ (3 ^ n + (j + 1)) = w₀ ^ (3 ^ n + j) := by
        rw [hidx, pow_succ]
        calc z₀ * (w₀ ^ (3 ^ n + j) * w₀) = (z₀ * w₀) * w₀ ^ (3 ^ n + j) := by ring
          _ = w₀ ^ (3 ^ n + j) := by rw [hzw, one_mul]
      rw [hcoeff, hidx]
    · simp [smul_smul, w₀]
  rw [hS, hz, add_sub_add_left_eq_sub]
  have hw_norm : ‖w₀‖ = 1 := norm_fourier_unitAddCircle (-1) t₀
  have hz_norm : ‖z₀‖ = 1 := norm_fourier_unitAddCircle 1 t₀
  calc ‖w₀ ^ (3 ^ n + n) • TauCeti.hardyBasis (3 ^ n + n + 1) -
          (z₀ * w₀ ^ (3 ^ n)) • TauCeti.hardyBasis (3 ^ n)‖
      ≤ ‖w₀ ^ (3 ^ n + n) • TauCeti.hardyBasis (3 ^ n + n + 1)‖ +
          ‖(z₀ * w₀ ^ (3 ^ n)) • TauCeti.hardyBasis (3 ^ n)‖ := norm_sub_le _ _
    _ = 1 + 1 := by
          rw [norm_smul, norm_smul, norm_pow, hw_norm, one_pow, norm_mul, hz_norm, norm_pow,
            hw_norm, one_pow, TauCeti.hardyBasis.orthonormal.1, TauCeti.hardyBasis.orthonormal.1]
          norm_num
    _ = 2 := by norm_num

private lemma tendsto_shift_hardyDirichletPacket (t₀ : UnitAddCircle) :
    Tendsto (fun n : ℕ ↦
      ‖TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) (hardyDirichletPacket t₀ n) -
        AddCircle.fourier (T := 1) 1 t₀ • hardyDirichletPacket t₀ n‖) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hbound_zero : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ * 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).mul_const (2 : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound_zero
  have hpos : 0 ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ := by positivity
  have hrw : TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) (hardyDirichletPacket t₀ n) -
      AddCircle.fourier (T := 1) 1 t₀ • hardyDirichletPacket t₀ n =
      (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) (hardyDirichletSum t₀ n) -
          AddCircle.fourier (T := 1) 1 t₀ • hardyDirichletSum t₀ n) := by
    rw [hardyDirichletPacket, map_smul, smul_comm (AddCircle.fourier (T := 1) 1 t₀), smul_sub]
  rw [hrw, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (norm_shift_hardyDirichletSum_sub_le t₀ n) hpos

private lemma adjoint_shift_comp_shift (x : TauCeti.HardySpace) :
    (ContinuousLinearMap.adjoint (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))
      (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) x) = x := by
  let S := TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hS_iso : Isometry S := by
    simpa [S] using TauCeti.isometry_toeplitz_fourierLp_natCast 1
  have hS_norm : ∀ v : TauCeti.HardySpace, ‖S.toLinearMap v‖ = ‖v‖ := fun v ↦ by
    simpa [dist_zero_right] using hS_iso.dist_eq v 0
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (LinearMap.norm_map_iff_inner_map_map S.toLinearMap).mp hS_norm y x

private lemma tendsto_adjoint_shift_hardyDirichletPacket (t₀ : UnitAddCircle) :
    Tendsto (fun n : ℕ ↦
      ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1))
          (hardyDirichletPacket t₀ n) -
        AddCircle.fourier (T := 1) (-1) t₀ • hardyDirichletPacket t₀ n‖) atTop (𝓝 0) := by
  let S := TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  let z₀ := AddCircle.fourier (T := 1) 1 t₀
  let w₀ := AddCircle.fourier (T := 1) (-1) t₀
  have hwz : w₀ * z₀ = 1 := TauCeti.fourier_neg_mul_fourier 1 t₀
  have hrw (n : ℕ) :
      S.adjoint (hardyDirichletPacket t₀ n) - w₀ • hardyDirichletPacket t₀ n =
        -(w₀ • S.adjoint (S (hardyDirichletPacket t₀ n) - z₀ • hardyDirichletPacket t₀ n)) := by
    rw [map_sub, map_smul, adjoint_shift_comp_shift, smul_sub, smul_smul, hwz, one_smul, neg_sub]
  have hlim : Tendsto (fun n : ℕ ↦
      ‖S.adjoint‖ * ‖S (hardyDirichletPacket t₀ n) - z₀ • hardyDirichletPacket t₀ n‖)
      atTop (𝓝 0) := by
    rw [← mul_zero ‖S.adjoint‖]
    exact (tendsto_shift_hardyDirichletPacket t₀).const_mul ‖S.adjoint‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  change ‖S.adjoint (hardyDirichletPacket t₀ n) - w₀ • hardyDirichletPacket t₀ n‖ ≤ _
  rw [hrw n, norm_neg, norm_smul, norm_fourier_unitAddCircle (-1) t₀, one_mul]
  exact S.adjoint.le_opNorm _

private lemma tendsto_pow_apply_sub_pow_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H →L[ℂ] H) (z : ℂ) (φ : ℕ → H)
    (h1 : Tendsto (fun n : ℕ ↦ ‖T (φ n) - z • φ n‖) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ‖(T ^ m) (φ n) - (z ^ m) • φ n‖) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlim : Tendsto (fun n : ℕ ↦
        ‖T‖ * ‖(T ^ m) (φ n) - (z ^ m) • φ n‖ + ‖z ^ m‖ * ‖T (φ n) - z • φ n‖)
        atTop (𝓝 0) := by
      simpa using (ih.const_mul ‖T‖).add (h1.const_mul ‖z ^ m‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    have hdecomp : (T ^ (m + 1)) (φ n) - (z ^ (m + 1)) • φ n =
        T ((T ^ m) (φ n) - (z ^ m) • φ n) + (z ^ m) • (T (φ n) - z • φ n) := by
      rw [pow_succ', pow_succ, mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans
      (add_le_add (T.le_opNorm _) (by rw [norm_smul]))

private lemma fourier_natCast_eq_pow (m : ℕ) (t : UnitAddCircle) :
    AddCircle.fourier (T := 1) (m : ℤ) t = (AddCircle.fourier (T := 1) 1 t) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]

private lemma fourier_neg_natCast_eq_pow (m : ℕ) (t : UnitAddCircle) :
    AddCircle.fourier (T := 1) (-(m : ℤ)) t = (AddCircle.fourier (T := 1) (-1) t) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) + (-1) := by omega
    rw [hidx, AddCircle.fourier_add, ih, pow_succ]

private lemma adjoint_pow_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (m : ℕ) :
    ContinuousLinearMap.adjoint (T ^ m) = (ContinuousLinearMap.adjoint T) ^ m := by
  induction m with
  | zero =>
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) = 1
    rw [ContinuousLinearMap.adjoint_id]; rfl
  | succ m ih =>
    have hcomm : T ^ m * T = T * T ^ m := (Commute.refl T).pow_left m
    rw [pow_succ', ← hcomm]
    change ContinuousLinearMap.adjoint ((T ^ m).comp T) = _
    rw [ContinuousLinearMap.adjoint_comp, ih, ← ContinuousLinearMap.mul_def, ← pow_succ']

private lemma tendsto_toeplitz_fourier_hardyDirichletPacket (t₀ : UnitAddCircle) (d : ℤ) :
    Tendsto (fun n : ℕ ↦
      ‖TauCeti.toeplitz
          (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
            (AddCircle.fourier (T := 1) d))
          (hardyDirichletPacket t₀ n) -
        AddCircle.fourier (T := 1) d t₀ • hardyDirichletPacket t₀ n‖) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦
    ‖TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ d) (hardyDirichletPacket t₀ n) -
      AddCircle.fourier (T := 1) d t₀ • hardyDirichletPacket t₀ n‖) atTop (𝓝 0)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rw [TauCeti.toeplitz_fourierLp_natCast, fourier_natCast_eq_pow]
    exact tendsto_pow_apply_sub_pow_smul _ _ _ (tendsto_shift_hardyDirichletPacket t₀) m
  · rw [TauCeti.toeplitz_fourierLp_neg, TauCeti.toeplitz_fourierLp_natCast, adjoint_pow_clm,
      fourier_neg_natCast_eq_pow]
    exact tendsto_pow_apply_sub_pow_smul _ _ _ (tendsto_adjoint_shift_hardyDirichletPacket t₀) m

private def hardyAsymptoticSubmodule (t₀ : UnitAddCircle) : Submodule ℂ C(UnitAddCircle, ℂ) where
  carrier := {g : C(UnitAddCircle, ℂ) |
    Tendsto (fun n : ℕ ↦
      ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g)
          (hardyDirichletPacket t₀ n) -
        g t₀ • hardyDirichletPacket t₀ n‖) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hg₁.add hg₂)
    have hrw : TauCeti.toeplitz
          (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (g₁ + g₂))
          (hardyDirichletPacket t₀ n) -
        (g₁ + g₂) t₀ • hardyDirichletPacket t₀ n =
        (TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g₁)
            (hardyDirichletPacket t₀ n) - g₁ t₀ • hardyDirichletPacket t₀ n) +
          (TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g₂)
            (hardyDirichletPacket t₀ n) - g₂ t₀ • hardyDirichletPacket t₀ n) := by
      rw [map_add, map_add, add_apply, add_apply, add_smul]
      abel
    rw [hrw]
    exact norm_add_le _ _
  smul_mem' c {g} hg := by
    change Tendsto _ atTop (𝓝 0)
    have hrw (n : ℕ) :
        ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (c • g))
            (hardyDirichletPacket t₀ n) - (c • g) t₀ • hardyDirichletPacket t₀ n‖ =
          ‖c‖ * ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g)
            (hardyDirichletPacket t₀ n) - g t₀ • hardyDirichletPacket t₀ n‖ := by
      rw [map_smul, map_smul, smul_apply, smul_apply,
        smul_eq_mul, mul_smul, ← smul_sub, norm_smul]
    simp_rw [hrw]
    rw [← mul_zero ‖c‖]
    exact hg.const_mul ‖c‖

private lemma isClosed_hardyAsymptoticSubmodule (t₀ : UnitAddCircle) :
    IsClosed (hardyAsymptoticSubmodule t₀ : Set C(UnitAddCircle, ℂ)) := by
  let μ := AddCircle.haarAddCircle (T := 1)
  let Φ := TauCeti.toeplitz ∘L ContinuousMap.toLp (E := ℂ) ∞ μ ℂ
  rw [← closure_subset_iff_isClosed]
  intro g hg
  change Tendsto _ atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hΦδ⟩ :=
    Metric.continuousAt_iff.mp (Φ.continuous.continuousAt (x := 0)) (ε / 3) (by positivity)
  obtain ⟨p, hp_mem, hgp⟩ :=
    Metric.mem_closure_iff.mp hg (min δ₁ (ε / 3)) (lt_min hδ₁ (by positivity))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp_mem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hp_n : ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ p) (hardyDirichletPacket t₀ n) -
      p t₀ • hardyDirichletPacket t₀ n‖ < ε / 3 := by
    have h := hN n hn
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
  have hΦ_lt : ‖Φ (g - p)‖ < ε / 3 := by
    have hd : dist (g - p) 0 < δ₁ := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact hgp.trans_le (min_le_left _ _)
    have h := hΦδ hd
    rwa [map_zero, dist_zero_right] at h
  have h1 : ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ (g - p))
      (hardyDirichletPacket t₀ n)‖ < ε / 3 := by
    calc ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ (g - p)) (hardyDirichletPacket t₀ n)‖
        ≤ ‖Φ (g - p)‖ * ‖hardyDirichletPacket t₀ n‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Φ (g - p)‖ := by rw [norm_hardyDirichletPacket, mul_one]
      _ < ε / 3 := hΦ_lt
  have h3 : ‖(p t₀ - g t₀) • hardyDirichletPacket t₀ n‖ < ε / 3 := by
    calc ‖(p t₀ - g t₀) • hardyDirichletPacket t₀ n‖
        = ‖(p - g) t₀‖ := by rw [norm_smul, norm_hardyDirichletPacket, mul_one]; rfl
      _ ≤ ‖p - g‖ := (p - g).norm_coe_le_norm t₀
      _ = dist g p := by rw [← dist_eq_norm, dist_comm]
      _ < ε / 3 := hgp.trans_le (min_le_right _ _)
  have hdecomp :
      TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ g) (hardyDirichletPacket t₀ n) -
        g t₀ • hardyDirichletPacket t₀ n =
        TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ (g - p)) (hardyDirichletPacket t₀ n) +
          (TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ p) (hardyDirichletPacket t₀ n) -
            p t₀ • hardyDirichletPacket t₀ n) +
          (p t₀ - g t₀) • hardyDirichletPacket t₀ n := by
    rw [map_sub, map_sub, sub_apply, sub_smul (p t₀) (g t₀)]
    abel
  rw [hdecomp]
  calc ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ (g - p)) (hardyDirichletPacket t₀ n) +
          (TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ p) (hardyDirichletPacket t₀ n) -
            p t₀ • hardyDirichletPacket t₀ n) +
          (p t₀ - g t₀) • hardyDirichletPacket t₀ n‖
      ≤ (‖TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ (g - p)) (hardyDirichletPacket t₀ n)‖ +
          ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ μ ℂ p) (hardyDirichletPacket t₀ n) -
            p t₀ • hardyDirichletPacket t₀ n‖) +
          ‖(p t₀ - g t₀) • hardyDirichletPacket t₀ n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add h1 hp_n) h3
    _ = ε := by ring

private lemma tendsto_toeplitz_toLp_hardyDirichletPacket (t₀ : UnitAddCircle)
    (g : C(UnitAddCircle, ℂ)) :
    Tendsto (fun n : ℕ ↦
      ‖TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g)
          (hardyDirichletPacket t₀ n) -
        g t₀ • hardyDirichletPacket t₀ n‖) atTop (𝓝 0) := by
  have hspan :
      Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1))) ≤
        hardyAsymptoticSubmodule t₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact tendsto_toeplitz_fourier_hardyDirichletPacket t₀ d
  have hg :
      g ∈ (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  exact Submodule.topologicalClosure_minimal _ hspan (isClosed_hardyAsymptoticSubmodule t₀) hg

private lemma not_isFredholm_of_orthonormal_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {u : ℕ → H}
    (hnorm : ∀ n : ℕ, ‖u n‖ = 1) (horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0)
    (htend : Tendsto (fun n ↦ ‖T (u n)‖) atTop (𝓝 0)) : ¬ T.IsFredholm := by
  intro hF
  obtain ⟨S, hK, _⟩ := hF.exists_isCompactOperator_comp_sub_one
  let K : H →L[ℂ] H := S.comp T - 1
  have hKcpt : IsCompact (closure (K '' closedBall (0 : H) 1)) :=
    hK.isCompact_closure_image_closedBall 1
  have hu_mem : ∀ n : ℕ, K (u n) ∈ closure (K '' closedBall (0 : H) 1) := fun n ↦
    subset_closure ⟨u n, by simp [mem_closedBall, dist_zero_right, hnorm n], rfl⟩
  obtain ⟨y, _, φ, hφ, hKφ⟩ := hKcpt.tendsto_subseq hu_mem
  have hSTφ : Tendsto (fun n ↦ S (T (u (φ n)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ S.le_opNorm (T (u (φ n)))) ?_
    simpa [mul_zero] using (htend.comp hφ.tendsto_atTop).const_mul ‖S‖
  have huφ : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 (-y)) := by
    have hdiff : Tendsto (fun n ↦ S (T (u (φ n))) - K (u (φ n))) atTop (𝓝 (0 - y)) :=
      hSTφ.sub hKφ
    rw [zero_sub] at hdiff
    exact hdiff.congr fun n ↦ by simp [K]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp huφ) (1 / 2) (by norm_num)
  have hdist_lt : ‖u (φ N) - u (φ (N + 1))‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist (u (φ N)) (u (φ (N + 1)))
        ≤ dist (u (φ N)) (-y) + dist (u (φ (N + 1))) (-y) := dist_triangle_right _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hN N le_rfl) (hN (N + 1) (Nat.le_succ N))
      _ = 1 := by norm_num
  have ho : ⟪u (φ N), u (φ (N + 1))⟫_ℂ = 0 := horth (hφ (Nat.lt_succ_self N)).ne
  have hpyth : ‖u (φ N) - u (φ (N + 1))‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm (φ N), hnorm (φ (N + 1)), ho]; norm_num
  nlinarith [norm_nonneg (u (φ N) - u (φ (N + 1)))]

private lemma tendsto_sum_zero {α M ι : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a s ha ih =>
    have h : Tendsto (fun n ↦ f a n + ∑ i ∈ s, f i n) l (𝓝 (0 + 0)) :=
      (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    rw [add_zero] at h
    exact h.congr fun n ↦ (Finset.sum_cons ha).symm

/-- **Fredholmness criterion for block Toeplitz operators** (Gohberg--Goldberg--Kaashoek, Ch. XXIII,
Thm. 4.3): for a continuous `(k × k)` matrix symbol `f` on `UnitAddCircle`, `blockToeplitz f` is
Fredholm on `HardyVecSpace k` if and only if `det(f(t)) ≠ 0` for every `t ∈ UnitAddCircle`. -/
theorem isFredholm_blockToeplitz_iff {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    (blockToeplitz f).IsFredholm ↔ ∀ t : UnitAddCircle, (f t).det ≠ 0 := by
  refine ⟨fun hF t₀ ht₀ ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht₀
    let w : PiLp 2 (fun _ : Fin k ↦ ℂ) := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let ξ : PiLp 2 (fun _ : Fin k ↦ ℂ) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hξ_norm : ‖ξ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    have hξ_ker : ∀ i : Fin k, ∑ j : Fin k, f t₀ i j * ξ j = 0 := fun i ↦ by
      have hi : ∑ j : Fin k, f t₀ i j * v j = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hv_ker i
      calc ∑ j : Fin k, f t₀ i j * (((‖w‖⁻¹ : ℝ) : ℂ) * v j)
          = ((‖w‖⁻¹ : ℝ) : ℂ) * ∑ j : Fin k, f t₀ i j * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hi, mul_zero]
    let u : ℕ → HardyVecSpace k := fun n ↦
      WithLp.toLp 2 fun j : Fin k ↦ ξ j • hardyDirichletPacket t₀ n
    have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
      have hsq : ‖u n‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖ξ j • hardyDirichletPacket t₀ n‖ ^ 2 = ‖ξ j‖ ^ 2
        rw [norm_smul, norm_hardyDirichletPacket, mul_one]
      nlinarith [norm_nonneg (u n), hξ_norm]
    have hu_orth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0 := fun m n hmn ↦ by
      change ⟪u m, u n⟫_ℂ = 0
      rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      change ⟪ξ j • hardyDirichletPacket t₀ m, ξ j • hardyDirichletPacket t₀ n⟫_ℂ = 0
      rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
        inner_hardyDirichletPacket_of_ne t₀ hmn, mul_zero, mul_zero]
    have hu_tend : Tendsto (fun n : ℕ ↦ ‖blockToeplitz f (u n)‖) atTop (𝓝 0) := by
      have hcoord : ∀ i : Fin k,
          Tendsto (fun n : ℕ ↦ blockToeplitz f (u n) i) atTop (𝓝 0) := fun i ↦ by
        let entryMap (j : Fin k) : C(UnitAddCircle, ℂ) :=
          ContinuousMap.comp ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j,
            continuous_apply_apply i j⟩ f
        have heq (n : ℕ) : blockToeplitz f (u n) i =
            ∑ j : Fin k, ξ j •
              (TauCeti.toeplitz (continuousMatrixToLinf f i j) (hardyDirichletPacket t₀ n) -
                f t₀ i j • hardyDirichletPacket t₀ n) := by
          rw [blockToeplitz_apply]
          have hker_sum : ∑ j : Fin k, ξ j • (f t₀ i j • hardyDirichletPacket t₀ n) = 0 := by
            have hrw : ∀ j : Fin k, ξ j • (f t₀ i j • hardyDirichletPacket t₀ n) =
                (f t₀ i j * ξ j) • hardyDirichletPacket t₀ n := fun j ↦ by
              rw [smul_smul, mul_comm]
            simp_rw [hrw, ← Finset.sum_smul, hξ_ker i, zero_smul]
          calc ∑ j : Fin k,
                TauCeti.toeplitz (continuousMatrixToLinf f i j)
                  (ξ j • hardyDirichletPacket t₀ n)
              = ∑ j : Fin k, ξ j • TauCeti.toeplitz (continuousMatrixToLinf f i j)
                  (hardyDirichletPacket t₀ n) -
                  ∑ j : Fin k, ξ j • (f t₀ i j • hardyDirichletPacket t₀ n) := by
                    rw [hker_sum, sub_zero]
                    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
            _ = ∑ j : Fin k, ξ j •
                  (TauCeti.toeplitz (continuousMatrixToLinf f i j) (hardyDirichletPacket t₀ n) -
                    f t₀ i j • hardyDirichletPacket t₀ n) := by
                    rw [← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
        simp_rw [heq]
        refine tendsto_sum_zero Finset.univ fun j _ ↦ ?_
        have h0 : Tendsto (fun n : ℕ ↦
            TauCeti.toeplitz (continuousMatrixToLinf f i j) (hardyDirichletPacket t₀ n) -
              f t₀ i j • hardyDirichletPacket t₀ n) atTop (𝓝 0) := by
          rw [continuousMatrixToLinf_apply, tendsto_zero_iff_norm_tendsto_zero]
          exact tendsto_toeplitz_toLp_hardyDirichletPacket t₀ (entryMap j)
        simpa using h0.const_smul (ξ j)
      have hpi : Tendsto (fun n : ℕ ↦ blockToeplitz f (u n)) atTop (𝓝 0) := by
        have hcont :=
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ TauCeti.HardySpace)).symm.continuous
        have h0 := (hcont.tendsto 0).comp (tendsto_pi_nhds.mpr hcoord)
        rw [map_zero] at h0
        exact h0.congr fun _ ↦ rfl
      exact tendsto_zero_iff_norm_tendsto_zero.mp hpi
    exact not_isFredholm_of_orthonormal_tendsto_zero hu_norm hu_orth hu_tend hF
  · let g := continuousMatrixInv f hf
    have hgf : g * f = 1 := by
      ext t i j
      change ((f t)⁻¹ * f t) i j = (1 : Matrix (Fin k) (Fin k) ℂ) i j
      rw [Matrix.nonsing_inv_mul _ (hf t).isUnit]
    have hfg : f * g = 1 := by
      ext t i j
      change (f t * (f t)⁻¹) i j = (1 : Matrix (Fin k) (Fin k) ℂ) i j
      rw [Matrix.mul_nonsing_inv _ (hf t).isUnit]
    have hleft :
        IsCompactOperator
          (blockToeplitz g ∘L blockToeplitz f - 1 : HardyVecSpace k →L[ℂ] HardyVecSpace k) := by
      have hc := isCompactOperator_blockToeplitz_comp_sub_blockToeplitz_mul g f
      rwa [hgf, blockToeplitz_one] at hc
    have hright :
        IsCompactOperator
          (blockToeplitz f ∘L blockToeplitz g - 1 : HardyVecSpace k →L[ℂ] HardyVecSpace k) := by
      have hc := isCompactOperator_blockToeplitz_comp_sub_blockToeplitz_mul f g
      rwa [hfg, blockToeplitz_one] at hc
    exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hleft hright

/-- **Essential spectrum of a block Toeplitz operator** (Gohberg--Goldberg--Kaashoek, Ch. XXIII,
Thm. 4.3): the Fredholm essential spectrum of `blockToeplitz f` equals `detRange f`. -/
theorem essentialSpectrum_blockToeplitz {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ContinuousLinearMap.essentialSpectrum ℂ (blockToeplitz f) = detRange f := by
  ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ← blockToeplitz_sub_smul,
    isFredholm_blockToeplitz_iff, mem_detRange_iff]
  push Not; rfl

/-! ### 2. Gohberg's Block Toeplitz Index Formula and Spectral Corollaries -/

private lemma toLp_one_eq_fourierLp_zero :
    ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (1 : C(UnitAddCircle, ℂ)) = AddCircle.fourierLp (T := 1) ∞ 0 := by
  have h1 : (1 : C(UnitAddCircle, ℂ)) = AddCircle.fourier (T := 1) 0 := by
    ext t; exact (AddCircle.fourier_zero (x := t)).symm
  rw [h1]

/-- **Gohberg's index theorem for block Toeplitz operators** (Gohberg--Goldberg--Kaashoek, Ch.
XXIII, Thm. 5.1): if `f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)` satisfies `det(f(t)) ≠ 0`
for every `t ∈ UnitAddCircle`, then the Fredholm index of `blockToeplitz f` equals minus the
winding number of `t ↦ det(f(t))`. -/
theorem index_blockToeplitz {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (hf : ∀ t : UnitAddCircle, (f t).det ≠ 0) :
    (blockToeplitz f).index =
      -unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : FiniteDimensional ℂ (HardyVecSpace 0) := inferInstance
    rw [ContinuousLinearMap.index_eq_of_finiteDimensional]
    have hcongr : unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf =
        unitCircleWinding (ContinuousMap.const UnitAddCircle 1) (fun _ ↦ one_ne_zero) :=
      unitCircleWinding_congr _ _ fun t ↦ by simp
    rw [hcongr, unitCircleWinding_const one_ne_zero]
    simp
  · set w : ℤ := unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf
    obtain ⟨H, hH_det, hH0, hH1⟩ := exists_gl_homotopy_diagonal_fourier hk f hf
    let γ : I → (HardyVecSpace k →L[ℂ] HardyVecSpace k) := fun s ↦ blockToeplitz (H.curry s)
    have hγ_cont : Continuous γ := continuous_blockToeplitz.comp H.curry.continuous
    have hγ_fred : ∀ s : I, (γ s).IsFredholm := fun s ↦
      (isFredholm_blockToeplitz_iff (H.curry s)).mpr fun t ↦ hH_det (s, t)
    have hidx_eq : (γ 0).index = (γ 1).index :=
      Continuous.index_eq_of_preconnectedSpace hγ_cont hγ_fred 0 1
    have h0_eq : H.curry 0 = f := by ext t i j; exact congrFun (congrFun (hH0 t) i) j
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let d : Fin k → C(UnitAddCircle, ℂ) :=
      fun i ↦ if i = lastIdx then AddCircle.fourier (T := 1) w else 1
    have h1_eq : H.curry 1 = continuousDiagonal d := by
      ext t a b
      have ht := congrFun (congrFun (hH1 t) a) b
      change H (1, t) a b = (continuousDiagonal d t) a b
      rw [ht, continuousDiagonal_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = lastIdx <;> simp [d, lastIdx, ha, w]
      · simp [Matrix.diagonal_apply_ne _ hab]
    have hd_toLp (i : Fin k) :
        ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i) =
          if i = lastIdx then AddCircle.fourierLp (T := 1) ∞ w
          else AddCircle.fourierLp (T := 1) ∞ 0 := by
      by_cases hi : i = lastIdx
      · simp [d, hi]
      · simp only [d, hi, ↓reduceIte]; exact toLp_one_eq_fourierLp_zero
    have hd_fred : ∀ i : Fin k,
        (TauCeti.toeplitz
          (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i))).IsFredholm :=
      fun i ↦ by
        rw [hd_toLp i]
        split_ifs
        · exact TauCeti.isFredholm_toeplitz_fourierLp w
        · exact TauCeti.isFredholm_toeplitz_fourierLp 0
    have hγ0 : γ 0 = blockToeplitz f := congrArg blockToeplitz h0_eq
    have hγ1 : γ 1 = blockToeplitz (continuousDiagonal d) := congrArg blockToeplitz h1_eq
    rw [← hγ0, hidx_eq, hγ1, index_blockToeplitz_diagonal d hd_fred,
      Finset.sum_eq_single lastIdx]
    · simp [hd_toLp lastIdx]
    · intro i _ hi
      simp [hd_toLp i, hi]
    · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem

/-- Characterization of when `blockToeplitz f` is a bounded Weyl operator (Fredholm of index
zero): `det(f(t)) ≠ 0` everywhere on `UnitAddCircle` and the winding number of `det ∘ f` vanishes.
-/
theorem isWeyl_blockToeplitz_iff {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    (blockToeplitz f).IsWeyl ↔
      ∃ hf : ∀ t : UnitAddCircle, (f t).det ≠ 0,
        unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf = 0 := by
  rw [ContinuousLinearMap.isWeyl_iff]
  refine ⟨fun ⟨hF, hidx⟩ ↦ ?_, fun ⟨hf, hw⟩ ↦ ?_⟩
  · have hf := (isFredholm_blockToeplitz_iff f).mp hF
    rw [index_blockToeplitz f hf, neg_eq_zero] at hidx
    exact ⟨hf, hidx⟩
  · refine ⟨(isFredholm_blockToeplitz_iff f).mpr hf, ?_⟩
    rw [index_blockToeplitz f hf, hw, neg_zero]

/-- Nonzero determinant winding forces spectral membership: if `det(f(t) - μ I_k) ≠ 0` for all
`t ∈ UnitAddCircle` and `t ↦ det(f(t) - μ I_k)` has nonzero winding number, then `μ` belongs to
the spectrum of `blockToeplitz f`. -/
theorem mem_spectrum_blockToeplitz_of_unitCircleWinding_ne_zero {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) {μ : ℂ}
    (hμ : ∀ t : UnitAddCircle, (f t - μ • 1).det ≠ 0)
    (hw : unitCircleWinding
      ⟨fun t ↦ (f t - μ • 1).det,
        (f - ContinuousMap.const UnitAddCircle (μ • 1)).continuous.matrix_det⟩ hμ ≠ 0) :
    μ ∈ spectrum ℂ (blockToeplitz f) := by
  refine ContinuousLinearMap.weylSpectrum_subset_spectrum (blockToeplitz f) ?_
  rw [ContinuousLinearMap.mem_weylSpectrum_iff, ← blockToeplitz_sub_smul, isWeyl_blockToeplitz_iff]
  rintro ⟨hf', hw'⟩
  exact hw ((unitCircleWinding_congr hμ hf' fun _ ↦ rfl).trans hw')

/-! ### 3. Interleaved Sequence-Space Block Toeplitz and Block Laurent Operators -/

/-- The block Toeplitz operator on `ℓ²(ℕ, ℂ)` for `0 < k`, defined by conjugating
`blockToeplitz f` across the interleaving unitary equivalence `hardyVecEquivLp hk`. -/
def blockToeplitzLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (hardyVecEquivLp hk).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    blockToeplitz f ∘L
    (hardyVecEquivLp hk).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `Toeplitz.blockToeplitzLp`. -/
theorem blockToeplitzLp_def {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitzLp hk f =
      (hardyVecEquivLp hk).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        blockToeplitz f ∘L
        (hardyVecEquivLp hk).symm.toContinuousLinearEquiv.toContinuousLinearMap := (rfl)

@[simp] theorem blockToeplitzLp_apply {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    blockToeplitzLp hk f x =
      hardyVecEquivLp hk (blockToeplitz f ((hardyVecEquivLp hk).symm x)) := (rfl)

@[simp] theorem blockToeplitzLp_zero {k : ℕ} (hk : 0 < k) :
    blockToeplitzLp hk (0 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 0 := by
  ext x : 1; simp

@[simp] theorem blockToeplitzLp_one {k : ℕ} (hk : 0 < k) :
    blockToeplitzLp hk (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 1 := by
  ext x : 1; simp

@[simp] theorem blockToeplitzLp_add {k : ℕ} (hk : 0 < k)
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitzLp hk (f₁ + f₂) = blockToeplitzLp hk f₁ + blockToeplitzLp hk f₂ := by
  ext x : 1; simp

@[simp] theorem blockToeplitzLp_sub {k : ℕ} (hk : 0 < k)
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitzLp hk (f₁ - f₂) = blockToeplitzLp hk f₁ - blockToeplitzLp hk f₂ := by
  ext x : 1; simp

@[simp] theorem blockToeplitzLp_smul {k : ℕ} (hk : 0 < k) (c : ℂ)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitzLp hk (c • f) = c • blockToeplitzLp hk f := by
  ext x : 1; simp

/-- Spectral shift identity `T_{f - μ I}^{(ℓ²)} = T_f^{(ℓ²)} - μ I` on `ℓ²(ℕ, ℂ)`. -/
theorem blockToeplitzLp_sub_smul {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (μ : ℂ) :
    blockToeplitzLp hk (f - ContinuousMap.const UnitAddCircle (μ • 1)) =
      blockToeplitzLp hk f - μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hconst : ContinuousMap.const UnitAddCircle (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) =
      μ • (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) := by ext t i j; rfl
  rw [hconst, blockToeplitzLp_sub, blockToeplitzLp_smul, blockToeplitzLp_one]

private lemma hardyVecEquivLp_symm_single {k : ℕ} (hk : 0 < k) (n : ℕ) (j : Fin k) :
    (hardyVecEquivLp hk).symm (lp.single 2 (n * k + j.val) (1 : ℂ)) =
      PiLp.single 2 j (TauCeti.hardyBasis n) := by
  refine (hardyVecEquivLp hk).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine lp.ext (funext fun q ↦ ?_)
  rw [lp.single_apply, hardyVecEquivLp_apply]
  by_cases hqj : (⟨q % k, Nat.mod_lt q hk⟩ : Fin k) = j
  · have hmod : q % k = j.val := congrArg Fin.val hqj
    rw [hqj, PiLp.single_eq_same, HilbertBasis.repr_self, lp.single_apply]
    by_cases hqn : n = q / k
    · subst hqn
      have hdiv : q / k * k + j.val = q := by
        rw [← hmod, mul_comm]; exact Nat.div_add_mod q k
      simp [hdiv]
    · have hneq : n * k + j.val ≠ q := by
        intro heq
        apply hqn
        have hdiv : (n * k + j.val) / k = n := by
          rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
        rw [← heq, hdiv]
      simp [hqn, Ne.symm hneq]
  · have hmod_ne : q % k ≠ j.val := fun hm ↦ hqj (Fin.ext hm)
    have hneq : q ≠ n * k + j.val := by
      intro heq
      apply hmod_ne
      rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hzero :
        (PiLp.single 2 j (TauCeti.hardyBasis n) : HardyVecSpace k) ⟨q % k, Nat.mod_lt q hk⟩ =
          0 := by
      simp [hqj]
    rw [hzero, map_zero, FunLike.coe_zero, Pi.zero_apply, Pi.single_eq_of_ne hneq]

/-- **Block-Toeplitz Fourier matrix entry formula on `ℓ²(ℕ, ℂ)`**: in the `k`-interleaved standard
basis, the `(m * k + i, n * k + j)` matrix entry of `blockToeplitzLp hk f` is the `(m - n)`-th
Fourier coefficient of `t ↦ f t i j`. -/
theorem blockToeplitzLp_single_apply {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (m n : ℕ) (i j : Fin k) :
    blockToeplitzLp hk f (lp.single 2 (n * k + j.val) (1 : ℂ)) (m * k + i.val) =
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ f t i j) ((m : ℤ) - (n : ℤ)) := by
  have hmod_val : (m * k + i.val) % k = i.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hmod : (⟨(m * k + i.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = i := Fin.ext hmod_val
  have hdiv : (m * k + i.val) / k = m := by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
  rw [blockToeplitzLp_apply, hardyVecEquivLp_symm_single hk n j, hardyVecEquivLp_apply,
    hmod, hdiv, blockToeplitz_apply, Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same, HilbertBasis.repr_apply_apply,
      TauCeti.inner_hardyBasis_toeplitz_hardyBasis, continuousMatrixToLinf_apply]
    exact congrFun (AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ)
      (μ := AddCircle.haarAddCircle (T := 1)) (𝕜 := ℂ) (p := ∞)
      (ContinuousMap.comp ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j,
        continuous_apply_apply i j⟩ f))) ((m : ℤ) - (n : ℤ))
  · intro r _ hrj
    have hzero : (PiLp.single 2 j (TauCeti.hardyBasis n) : HardyVecSpace k) r = 0 := by
      simp [hrj]
    rw [hzero, map_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The block Laurent operator on `ℓ²(ℤ, ℂ)` for `0 < k`, defined by conjugating `blockLaurent f`
across the interleaving unitary equivalence `circleL2VecEquivLp hk`. -/
def blockLaurentLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (circleL2VecEquivLp hk).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    blockLaurent f ∘L
    (circleL2VecEquivLp hk).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `Toeplitz.blockLaurentLp`. -/
theorem blockLaurentLp_def {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurentLp hk f =
      (circleL2VecEquivLp hk).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        blockLaurent f ∘L
        (circleL2VecEquivLp hk).symm.toContinuousLinearEquiv.toContinuousLinearMap := (rfl)

@[simp] theorem blockLaurentLp_apply {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    blockLaurentLp hk f x =
      circleL2VecEquivLp hk (blockLaurent f ((circleL2VecEquivLp hk).symm x)) := (rfl)

@[simp] theorem blockLaurentLp_zero {k : ℕ} (hk : 0 < k) :
    blockLaurentLp hk (0 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 0 := by
  ext x : 1; simp

@[simp] theorem blockLaurentLp_one {k : ℕ} (hk : 0 < k) :
    blockLaurentLp hk (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 1 := by
  ext x : 1; simp

@[simp] theorem blockLaurentLp_add {k : ℕ} (hk : 0 < k)
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurentLp hk (f₁ + f₂) = blockLaurentLp hk f₁ + blockLaurentLp hk f₂ := by
  ext x : 1; simp

@[simp] theorem blockLaurentLp_sub {k : ℕ} (hk : 0 < k)
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurentLp hk (f₁ - f₂) = blockLaurentLp hk f₁ - blockLaurentLp hk f₂ := by
  ext x : 1; simp

@[simp] theorem blockLaurentLp_smul {k : ℕ} (hk : 0 < k) (c : ℂ)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurentLp hk (c • f) = c • blockLaurentLp hk f := by
  ext x : 1; simp

/-- Block Laurent operators on `ℓ²(ℤ, ℂ)` multiply homomorphically:
`L_{a b}^{(ℓ²)} = L_a^{(ℓ²)} ∘ L_b^{(ℓ²)}`. -/
theorem blockLaurentLp_mul {k : ℕ} (hk : 0 < k)
    (a b : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurentLp hk (a * b) = blockLaurentLp hk a ∘L blockLaurentLp hk b := by
  ext x : 1
  simp [blockLaurent_mul]

/-- Spectral shift identity `L_{f - μ I}^{(ℓ²)} = L_f^{(ℓ²)} - μ I` on `ℓ²(ℤ, ℂ)`. -/
theorem blockLaurentLp_sub_smul {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (μ : ℂ) :
    blockLaurentLp hk (f - ContinuousMap.const UnitAddCircle (μ • 1)) =
      blockLaurentLp hk f - μ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
  have hconst : ContinuousMap.const UnitAddCircle (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) =
      μ • (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) := by ext t i j; rfl
  rw [hconst, blockLaurentLp_sub, blockLaurentLp_smul, blockLaurentLp_one]

private lemma circleL2VecEquivLp_symm_single {k : ℕ} (hk : 0 < k) (n : ℤ) (j : Fin k) :
    (circleL2VecEquivLp hk).symm (lp.single 2 (n * (k : ℤ) + (j.val : ℤ)) (1 : ℂ)) =
      PiLp.single 2 j ((AddCircle.fourierBasis (T := 1)) n) := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  refine (circleL2VecEquivLp hk).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine lp.ext (funext fun q ↦ ?_)
  rw [lp.single_apply, circleL2VecEquivLp_apply]
  set r_q : Fin k := ⟨(q.emod (k : ℤ)).toNat, by
    have := Int.emod_nonneg q hkZ.ne'
    have := Int.emod_lt_of_pos q hkZ
    change (q % (k : ℤ)).toNat < k
    omega⟩
  by_cases hqj : r_q = j
  · have hmod : q % (k : ℤ) = (j.val : ℤ) := by
      have hval : (q % (k : ℤ)).toNat = j.val := congrArg Fin.val hqj
      have h0 : 0 ≤ q % (k : ℤ) := Int.emod_nonneg q hkZ.ne'
      omega
    rw [hqj, PiLp.single_eq_same, HilbertBasis.repr_self, lp.single_apply]
    by_cases hqn : n = q.ediv (k : ℤ)
    · subst hqn
      have hdiv : q.ediv (k : ℤ) * (k : ℤ) + (j.val : ℤ) = q := by
        change (q / (k : ℤ)) * (k : ℤ) + (j.val : ℤ) = q
        rw [← hmod, Int.ediv_mul_add_emod]
      simp [hdiv]
    · have hneq : n * (k : ℤ) + (j.val : ℤ) ≠ q := by
        intro heq
        apply hqn
        have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Nat.cast_nonneg j.val
        have hjk : (j.val : ℤ) < (k : ℤ) := Nat.cast_lt.mpr j.isLt
        have hdiv : (n * (k : ℤ) + (j.val : ℤ)).ediv (k : ℤ) = n := by
          change (n * (k : ℤ) + (j.val : ℤ)) / (k : ℤ) = n
          rw [Int.add_comm, Int.add_mul_ediv_right _ _ hkZ.ne', Int.ediv_eq_zero_of_lt hj0 hjk,
            zero_add]
        rw [← heq, hdiv]
      simp [hqn, Ne.symm hneq]
  · have hmod_ne : q % (k : ℤ) ≠ (j.val : ℤ) := by
      intro hm
      apply hqj
      ext
      change (q % (k : ℤ)).toNat = j.val
      rw [hm, Int.toNat_natCast]
    have hneq : q ≠ n * (k : ℤ) + (j.val : ℤ) := by
      intro heq
      apply hmod_ne
      have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Nat.cast_nonneg j.val
      have hjk : (j.val : ℤ) < (k : ℤ) := Nat.cast_lt.mpr j.isLt
      rw [heq, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj0 hjk]
    have hzero :
        (PiLp.single 2 j ((AddCircle.fourierBasis (T := 1)) n) : CircleL2VecSpace k) r_q = 0 := by
      simp [hqj]
    rw [hzero, map_zero, FunLike.coe_zero, Pi.zero_apply, Pi.single_eq_of_ne hneq]

/-- **Block-Laurent Fourier matrix entry formula on `ℓ²(ℤ, ℂ)`**: in the `k`-interleaved bilateral
standard basis, the `(m * k + i, n * k + j)` matrix entry of `blockLaurentLp hk f` is the
`(m - n)`-th Fourier coefficient of `t ↦ f t i j`. -/
theorem blockLaurentLp_single_apply {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (m n : ℤ) (i j : Fin k) :
    blockLaurentLp hk f (lp.single 2 (n * (k : ℤ) + (j.val : ℤ)) (1 : ℂ))
      (m * (k : ℤ) + (i.val : ℤ)) =
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ f t i j) (m - n) := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := Nat.cast_nonneg i.val
  have hik : (i.val : ℤ) < (k : ℤ) := Nat.cast_lt.mpr i.isLt
  have hmod_val : ((m * (k : ℤ) + (i.val : ℤ)).emod (k : ℤ)).toNat = i.val := by
    change ((m * (k : ℤ) + (i.val : ℤ)) % (k : ℤ)).toNat = i.val
    rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hi0 hik, Int.toNat_natCast]
  have hmod : (⟨((m * (k : ℤ) + (i.val : ℤ)).emod (k : ℤ)).toNat, by
      have := Int.emod_nonneg (m * (k : ℤ) + (i.val : ℤ)) hkZ.ne'
      have := Int.emod_lt_of_pos (m * (k : ℤ) + (i.val : ℤ)) hkZ
      change ((m * (k : ℤ) + (i.val : ℤ)) % (k : ℤ)).toNat < k
      omega⟩ : Fin k) = i := Fin.ext hmod_val
  have hdiv : (m * (k : ℤ) + (i.val : ℤ)).ediv (k : ℤ) = m := by
    change (m * (k : ℤ) + (i.val : ℤ)) / (k : ℤ) = m
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ hkZ.ne', Int.ediv_eq_zero_of_lt hi0 hik,
      zero_add]
  rw [blockLaurentLp_apply, circleL2VecEquivLp_symm_single hk n j, circleL2VecEquivLp_apply,
    hmod, hdiv, blockLaurent_apply, Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same, AddCircle.fourierBasis_repr, TauCeti.fourierCoeff_smul_fourierBasis,
      continuousMatrixToLinf_apply]
    exact congrFun (AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ)
      (μ := AddCircle.haarAddCircle (T := 1)) (𝕜 := ℂ) (p := ∞)
      (ContinuousMap.comp ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j,
        continuous_apply_apply i j⟩ f))) (m - n)
  · intro r _ hrj
    have hzero :
        (PiLp.single 2 j ((AddCircle.fourierBasis (T := 1)) n) : CircleL2VecSpace k) r = 0 := by
      simp [hrj]
    rw [hzero, ← Lp.multiplicationOperator_apply, map_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Fredholmness criterion for `blockToeplitzLp` on `ℓ²(ℕ, ℂ)`** (`0 < k`). -/
theorem isFredholm_blockToeplitzLp_iff {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    (blockToeplitzLp hk f).IsFredholm ↔ ∀ t : UnitAddCircle, (f t).det ≠ 0 :=
  (isFredholm_conj_linearIsometryEquiv (hardyVecEquivLp hk) (blockToeplitz f)).trans
    (isFredholm_blockToeplitz_iff f)

/-- **Essential spectrum of `blockToeplitzLp` on `ℓ²(ℕ, ℂ)`** (`0 < k`). -/
theorem essentialSpectrum_blockToeplitzLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ContinuousLinearMap.essentialSpectrum ℂ (blockToeplitzLp hk f) = detRange f :=
  (essentialSpectrum_conj_linearIsometryEquiv (hardyVecEquivLp hk) (blockToeplitz f)).trans
    (essentialSpectrum_blockToeplitz f)

/-- **Gohberg index formula for `blockToeplitzLp` on `ℓ²(ℕ, ℂ)`** (`0 < k`). -/
theorem index_blockToeplitzLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (hf : ∀ t : UnitAddCircle, (f t).det ≠ 0) :
    (blockToeplitzLp hk f).index =
      -unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf :=
  (index_conj_linearIsometryEquiv (hardyVecEquivLp hk) (blockToeplitz f)).trans
    (index_blockToeplitz f hf)

/-- **Full spectrum preservation for `blockToeplitzLp` on `ℓ²(ℕ, ℂ)`** (`0 < k`). -/
theorem spectrum_blockToeplitzLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    spectrum ℂ (blockToeplitzLp hk f) = spectrum ℂ (blockToeplitz f) :=
  spectrum_conj_linearIsometryEquiv (hardyVecEquivLp hk) (blockToeplitz f)

/-- Nonzero determinant winding forces spectral membership for `blockToeplitzLp` on `ℓ²(ℕ, ℂ)`. -/
theorem mem_spectrum_blockToeplitzLp_of_unitCircleWinding_ne_zero {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) {μ : ℂ}
    (hμ : ∀ t : UnitAddCircle, (f t - μ • 1).det ≠ 0)
    (hw : unitCircleWinding
      ⟨fun t ↦ (f t - μ • 1).det,
        (f - ContinuousMap.const UnitAddCircle (μ • 1)).continuous.matrix_det⟩ hμ ≠ 0) :
    μ ∈ spectrum ℂ (blockToeplitzLp hk f) := by
  rw [spectrum_blockToeplitzLp hk f]
  exact mem_spectrum_blockToeplitz_of_unitCircleWinding_ne_zero f hμ hw

/-- **Fredholmness criterion for `blockLaurentLp` on `ℓ²(ℤ, ℂ)`** (`0 < k`). -/
theorem isFredholm_blockLaurentLp_iff {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    (blockLaurentLp hk f).IsFredholm ↔ ∀ t : UnitAddCircle, (f t).det ≠ 0 :=
  (isFredholm_conj_linearIsometryEquiv (circleL2VecEquivLp hk) (blockLaurent f)).trans
    (isFredholm_blockLaurent_iff f)

/-- **Essential spectrum of `blockLaurentLp` on `ℓ²(ℤ, ℂ)`** (`0 < k`). -/
theorem essentialSpectrum_blockLaurentLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ContinuousLinearMap.essentialSpectrum ℂ (blockLaurentLp hk f) = detRange f :=
  (essentialSpectrum_conj_linearIsometryEquiv (circleL2VecEquivLp hk) (blockLaurent f)).trans
    (essentialSpectrum_blockLaurent_eq_detRange f)

/-- **Full spectrum of `blockLaurentLp` on `ℓ²(ℤ, ℂ)`** (`0 < k`). -/
theorem spectrum_blockLaurentLp {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    spectrum ℂ (blockLaurentLp hk f) = detRange f :=
  (spectrum_conj_linearIsometryEquiv (circleL2VecEquivLp hk) (blockLaurent f)).trans
    (spectrum_blockLaurent_eq_detRange f)

end Toeplitz
end
