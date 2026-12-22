/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.KyFanTrace
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Decompositions
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Pseudoinverse
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Tensor Positive Definiteness, Spectral Square Roots, and Slice Lifting

Extensions to the canonical third-order tensor carrier `Fin p → Matrix m n ℝ` under the
Kilmer–Martin t-product (`Matrix.tMul`):

1. **Tensor positive definiteness (`Matrix.IsTPD`)**: slicewise Fourier characterization
   `Matrix.isTPD_iff_tFftReal_posDef`, cone closure (`IsTPD.add`, `IsTPD.smul`), inclusions
   (`IsTPD.isTPSD`, `IsTPD.isTInvertible`, `isTPD_tIdentity`), right-inverse equivalence
   `Matrix.isTInvertible_iff_exists_right_inv`, and `Matrix.isSymm_of_map_ofReal_isHermitian`.
2. **Spectral tensor square roots**: `Matrix.tPosDefSqrt`, `Matrix.tPosDefInvSqrt`, their Fourier
   slice identities, T-PD persistence, and multiplicative identities.
3. **Conjugate-symmetric slice lifting**: `Matrix.exists_tTensor_of_tFftReal_prop` lifting any
   conjugate-invariant Fourier-slice predicate to a real third-order tensor.
4. **Non-degenerate witness**: `2 × 2 × 2` off-diagonal `IsTPD` square-root witness
   `Matrix.exists_isTPD_tPosDefSqrt_witness_fin_two`.

## References

* Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel, Hessah Alqahtani, *A Unified
  Trace-Optimization Framework for Multidimensionality Reduction*, arXiv:2601.00729 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Tensor Positive Definiteness, Spectral Square Root, and Slice Lifting -/

section DefinitenessAndLifting

variable {m n : Type*} {p : ℕ}

/-- Real-to-complex Hermitian descent: if `A.map Complex.ofReal` is Hermitian, then `A` is
real symmetric. -/
theorem isSymm_of_map_ofReal_isHermitian {A : Matrix m m ℝ}
    (hA : (A.map Complex.ofReal).IsHermitian) : A.IsSymm := by
  ext i j
  exact Complex.ofReal_injective
    (by simpa [conjTranspose_apply, Matrix.map_apply] using congrFun (congrFun hA.eq i) j)

variable [NeZero p]

/-- A square real third-order tensor `A : Fin p → Matrix m m ℝ` is *tensor positive definite*
(`IsTPD A`) if `A` is t-symmetric and every Fourier slice `tFftReal A ξ` is positive definite. -/
def IsTPD (A : Fin p → Matrix m m ℝ) : Prop :=
  IsTSymmetric A ∧ ∀ ξ : Fin p, (tFftReal A ξ).PosDef

/-- Definitional characterization of `Matrix.IsTPD`. -/
theorem isTPD_def (A : Fin p → Matrix m m ℝ) :
    IsTPD A ↔ IsTSymmetric A ∧ ∀ ξ : Fin p, (tFftReal A ξ).PosDef := by rfl

/-- Characterization of `Matrix.IsTPD A`. -/
@[simp, grind =]
theorem isTPD_iff {A : Fin p → Matrix m m ℝ} :
    IsTPD A ↔ IsTSymmetric A ∧ ∀ ξ : Fin p, (tFftReal A ξ).PosDef := by rfl

/-- Every T-PD tensor is t-symmetric. -/
theorem IsTPD.isTSymmetric {A : Fin p → Matrix m m ℝ} (hA : IsTPD A) :
    IsTSymmetric A := hA.1

/-- Every Fourier frontal slice of a T-PD tensor is positive definite. -/
theorem IsTPD.posDef {A : Fin p → Matrix m m ℝ} (hA : IsTPD A) (ξ : Fin p) :
    (tFftReal A ξ).PosDef := hA.2 ξ

/-- A real square tensor is T-PD iff all its Fourier frontal slices are positive definite. -/
theorem isTPD_iff_tFftReal_posDef {A : Fin p → Matrix m m ℝ} :
    IsTPD A ↔ ∀ ξ : Fin p, (tFftReal A ξ).PosDef :=
  ⟨IsTPD.posDef, fun h ↦
    ⟨isTSymmetric_iff_tFftReal_isHermitian.mpr (fun ξ ↦ (h ξ).isHermitian), h⟩⟩

/-- Every `Fin n`-indexed T-PD tensor is T-PSD (`Matrix.IsTPSD`). -/
theorem IsTPD.isTPSD {n' : ℕ} {A : Fin p → Matrix (Fin n') (Fin n') ℝ} (hA : IsTPD A) :
    IsTPSD A :=
  isTPSD_iff_tFftReal_posSemidef.mpr fun ξ ↦ (hA.posDef ξ).posSemidef

/-- Every T-PD tensor is t-invertible (`Matrix.IsTInvertible`). -/
theorem IsTPD.isTInvertible [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : IsTInvertible A :=
  isTInvertible_iff_tFftReal_isUnit.mpr fun ξ ↦ (hA.posDef ξ).isUnit

/-- The identity tensor `Matrix.tIdentity m p ℝ` is T-PD. -/
theorem isTPD_tIdentity [DecidableEq m] :
    IsTPD (tIdentity m p ℝ) :=
  isTPD_iff_tFftReal_posDef.mpr fun ξ ↦ by rw [tFftReal_tIdentity]; exact PosDef.one

/-- Sums of T-PD tensors are T-PD. -/
theorem IsTPD.add {A B : Fin p → Matrix m m ℝ} (hA : IsTPD A) (hB : IsTPD B) :
    IsTPD (A + B) :=
  isTPD_iff_tFftReal_posDef.mpr fun ξ ↦ by
    rw [tFftReal_add]; exact (hA.posDef ξ).add (hB.posDef ξ)

/-- Positive scalar multiples of T-PD tensors are T-PD. -/
theorem IsTPD.smul {c : ℝ} (hc : 0 < c) {A : Fin p → Matrix m m ℝ} (hA : IsTPD A) :
    IsTPD (c • A) :=
  isTPD_iff_tFftReal_posDef.mpr fun ξ ↦ by
    rw [tFftReal_smul]; exact PosDef.smul (hA.posDef ξ) hc

/-- Right-invertibility of a finite real square tensor suffices for two-sided t-invertibility
(`Matrix.IsTInvertible`). -/
theorem isTInvertible_iff_exists_right_inv [Fintype m] [DecidableEq m]
    (A : Fin p → Matrix m m ℝ) :
    IsTInvertible A ↔ ∃ B : Fin p → Matrix m m ℝ, tMul A B = tIdentity m p ℝ := by
  refine ⟨fun ⟨B, hAB, _⟩ ↦ ⟨B, hAB⟩, fun ⟨B, hAB⟩ ↦ ⟨B, hAB, tFftReal_injective ?_⟩⟩
  ext ξ i j
  have hR : tFftReal A ξ * tFftReal B ξ = 1 := by
    simpa only [tFftReal_tMul, tFftReal_tIdentity] using congrFun (congrArg tFftReal hAB) ξ
  have hL : tFftReal B ξ * tFftReal A ξ = 1 := mul_eq_one_comm.mp hR
  simpa only [tFftReal_tMul, tFftReal_tIdentity] using congrFun (congrFun hL i) j

/-- Every t-orthogonal tensor is t-invertible (`Matrix.IsTInvertible`). -/
theorem IsTOrthogonal.isTInvertible [Fintype m] [DecidableEq m] {Q : Fin p → Matrix m m ℝ}
    (hQ : IsTOrthogonal Q) : IsTInvertible Q :=
  ⟨Matrix.tTranspose Q, hQ.2, hQ.1⟩

/-- The spectral tensor square root `tPosDefSqrt hA` of a T-PD tensor `A`, defined slicewise on
Fourier slices via `Matrix.PosDef.spectralSqrt`. -/
noncomputable def tPosDefSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : Fin p → Matrix m m ℝ :=
  tIfftReal fun ξ ↦ (hA.posDef ξ).spectralSqrt

/-- The spectral inverse tensor square root `tPosDefInvSqrt hA` of a T-PD tensor `A`, defined
slicewise on Fourier slices via `Matrix.PosDef.spectralInvSqrt`. -/
noncomputable def tPosDefInvSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : Fin p → Matrix m m ℝ :=
  tIfftReal fun ξ ↦ (hA.posDef ξ).spectralInvSqrt

private lemma isConjSymmFreq_spectralSqrt [Fintype m] [DecidableEq m]
    {A : Fin p → Matrix m m ℝ} (hA : IsTPD A) :
    IsConjSymmFreq fun ξ ↦ (hA.posDef ξ).spectralSqrt := by
  intro ξ
  have hconj := isConjSymmFreq_tFftReal A ξ
  have hBc : ((tFftReal A ξ).map star).PosDef := by
    rw [← hconj]; exact hA.posDef (-ξ)
  have heq := (hA.posDef ξ).spectralSqrt_map_star hBc
  have hcongr : hBc.spectralSqrt = (hA.posDef (-ξ)).spectralSqrt := by
    congr 1; exact hconj.symm
  exact hcongr.symm.trans heq.symm

private lemma isConjSymmFreq_spectralInvSqrt [Fintype m] [DecidableEq m]
    {A : Fin p → Matrix m m ℝ} (hA : IsTPD A) :
    IsConjSymmFreq fun ξ ↦ (hA.posDef ξ).spectralInvSqrt := by
  intro ξ
  have hconj := isConjSymmFreq_tFftReal A ξ
  have hBc : ((tFftReal A ξ).map star).PosDef := by
    rw [← hconj]; exact hA.posDef (-ξ)
  have heq := (hA.posDef ξ).spectralInvSqrt_map_star hBc
  have hcongr : hBc.spectralInvSqrt = (hA.posDef (-ξ)).spectralInvSqrt := by
    congr 1; exact hconj.symm
  exact hcongr.symm.trans heq.symm

/-- Each Fourier slice of `Matrix.tPosDefSqrt hA` equals `(hA.posDef ξ).spectralSqrt`. -/
@[simp]
theorem tFftReal_tPosDefSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) (ξ : Fin p) :
    tFftReal (tPosDefSqrt hA) ξ = (hA.posDef ξ).spectralSqrt :=
  congrFun (tFftReal_tIfftReal_of_isConjSymmFreq (isConjSymmFreq_spectralSqrt hA)) ξ

/-- Each Fourier slice of `Matrix.tPosDefInvSqrt hA` equals `(hA.posDef ξ).spectralInvSqrt`. -/
@[simp]
theorem tFftReal_tPosDefInvSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) (ξ : Fin p) :
    tFftReal (tPosDefInvSqrt hA) ξ = (hA.posDef ξ).spectralInvSqrt :=
  congrFun (tFftReal_tIfftReal_of_isConjSymmFreq (isConjSymmFreq_spectralInvSqrt hA)) ξ

/-- `Matrix.tPosDefSqrt hA` is T-PD. -/
theorem isTPD_tPosDefSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ} (hA : IsTPD A) :
    IsTPD (tPosDefSqrt hA) :=
  isTPD_iff_tFftReal_posDef.mpr fun ξ ↦ by
    rw [tFftReal_tPosDefSqrt]; exact (hA.posDef ξ).posDef_spectralSqrt

/-- `Matrix.tPosDefInvSqrt hA` is T-PD. -/
theorem isTPD_tPosDefInvSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : IsTPD (tPosDefInvSqrt hA) :=
  isTPD_iff_tFftReal_posDef.mpr fun ξ ↦ by
    rw [tFftReal_tPosDefInvSqrt]; exact (hA.posDef ξ).posDef_spectralInvSqrt

/-- `tMul (tPosDefSqrt hA) (tPosDefSqrt hA) = A`. -/
theorem tMul_tPosDefSqrt_self [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : tMul (tPosDefSqrt hA) (tPosDefSqrt hA) = A := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tPosDefSqrt, (hA.posDef ξ).spectralSqrt_mul_spectralSqrt]

/-- `tMul (tPosDefSqrt hA) (tPosDefInvSqrt hA) = tIdentity m p ℝ`. -/
theorem tMul_tPosDefSqrt_tPosDefInvSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : tMul (tPosDefSqrt hA) (tPosDefInvSqrt hA) = tIdentity m p ℝ := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tPosDefSqrt, tFftReal_tPosDefInvSqrt, tFftReal_tIdentity,
    (hA.posDef ξ).spectralSqrt_mul_spectralInvSqrt]

/-- `tMul (tPosDefInvSqrt hA) (tPosDefSqrt hA) = tIdentity m p ℝ`. -/
theorem tMul_tPosDefInvSqrt_tPosDefSqrt [Fintype m] [DecidableEq m] {A : Fin p → Matrix m m ℝ}
    (hA : IsTPD A) : tMul (tPosDefInvSqrt hA) (tPosDefSqrt hA) = tIdentity m p ℝ := by
  refine tFftReal_injective (funext fun ξ ↦ ?_)
  rw [tFftReal_tMul, tFftReal_tPosDefInvSqrt, tFftReal_tPosDefSqrt, tFftReal_tIdentity,
    (hA.posDef ξ).spectralInvSqrt_mul_spectralSqrt]

/-- **Generic real-tensor slice-lifting principle**: given any property `P : Fin p → Matrix m n ℂ →
Prop` preserved by conjugate pairing `ξ ↦ -ξ`, satisfied on a real matrix at each self-conjugate
frequency `-ξ = ξ` and on some complex matrix at each paired frequency `-ξ ≠ ξ`, there exists a real
tensor `X : Fin p → Matrix m n ℝ` whose Fourier slices `tFftReal X ξ` satisfy `P ξ` everywhere. -/
theorem exists_tTensor_of_tFftReal_prop (P : Fin p → Matrix m n ℂ → Prop)
    (hneg : ∀ ξ M, P ξ M → P (-ξ) (M.map star))
    (hself : ∀ ξ, -ξ = ξ → ∃ M : Matrix m n ℂ, M.map star = M ∧ P ξ M)
    (hgen : ∀ ξ, -ξ ≠ ξ → ∃ M : Matrix m n ℂ, P ξ M) :
    ∃ X : Fin p → Matrix m n ℝ, ∀ ξ : Fin p, P ξ (tFftReal X ξ) := by
  classical
  let pick : Fin p → Matrix m n ℂ := fun ξ ↦
    if h : -ξ = ξ then Classical.choose (hself ξ h) else Classical.choose (hgen ξ h)
  have hpick_self : ∀ ξ : Fin p, -ξ = ξ → (pick ξ).map star = pick ξ := by
    intro ξ hξ
    simp only [pick, hξ, ↓reduceDIte]
    exact (Classical.choose_spec (hself ξ hξ)).1
  have hpick_P : ∀ ξ : Fin p, P ξ (pick ξ) := by
    intro ξ
    by_cases h : -ξ = ξ
    · simp only [pick, h, ↓reduceDIte]
      exact (Classical.choose_spec (hself ξ h)).2
    · simp only [pick, h, ↓reduceDIte]
      exact Classical.choose_spec (hgen ξ h)
  refine ⟨tIfftReal (tConjSymmLift pick), fun ξ ↦ ?_⟩
  have hcs := isConjSymmFreq_tConjSymmLift hpick_self
  rw [congrFun (tFftReal_tIfftReal_of_isConjSymmFreq hcs) ξ]
  by_cases h2 : 2 * ξ.val ≤ p
  · rw [tConjSymmLift_apply_of_two_mul_le pick h2]
    exact hpick_P ξ
  · rw [tConjSymmLift_apply_of_lt_two_mul pick (Nat.lt_of_not_le h2)]
    simpa only [neg_neg] using hneg (-ξ) (pick (-ξ)) (hpick_P (-ξ))

end DefinitenessAndLifting

/-! ### 2. Non-Degenerate `2 × 2 × 2` T-PD Square-Root Witness -/

section Witnesses

private lemma fin_two_symm_posDef (c0 : ℝ) (hc0 : 3 < c0) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then c0 else 3).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then c0 else 3
  have hHerm : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      (c0 - 3) * (x 0 ^ 2 + x 1 ^ 2) + 3 * (x 0 + x 1) ^ 2 := by
    simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    fin_cases i₀
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi₀) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi₀)
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- **Non-diagonal `IsTPD` and spectral square-root witness (`p = 2`, `2 × 2 × 2`)**: the real
t-symmetric tensor with `A 0 = [[5, 3], [3, 5]]` and `A 1 = 1` satisfies `IsTPD A`,
`IsTInvertible A`, `A 0 0 1 ≠ 0`, `tMul (tPosDefSqrt hA) (tPosDefSqrt hA) = A`, and
`tMul (tPosDefSqrt hA) (tPosDefInvSqrt hA) = tIdentity (Fin 2) 2 ℝ`. -/
theorem exists_isTPD_tPosDefSqrt_witness_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (hA : IsTPD A),
      A 0 0 1 ≠ 0 ∧ A 1 ≠ 0 ∧ IsTInvertible A ∧
      tMul (tPosDefSqrt hA) (tPosDefSqrt hA) = A ∧
      tMul (tPosDefSqrt hA) (tPosDefInvSqrt hA) = tIdentity (Fin 2) 2 ℝ := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i = j then 5 else 3 else 1
  have hpos_slice : ∀ ξ : Fin 2, (tFftReal A ξ).PosDef := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h0 : tFftReal A 0 =
          (Matrix.of fun i j : Fin 2 ↦ if i = j then (6 : ℝ) else 3).map Complex.ofReal := by
        rw [tFftReal_apply_zero, Fin.sum_univ_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
      rw [h0]; exact (fin_two_symm_posDef 6 (by norm_num)).map_ofReal
    · have h1 : tFftReal A 1 =
          (Matrix.of fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else 3).map Complex.ofReal := by
        have hm : ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
          have hcoe : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp
          rw [hcoe, ZMod.stdAddChar_coe]
          push_cast
          rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 =
            (Real.pi : ℂ) * Complex.I by ring]
          exact Complex.exp_pi_mul_I
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [A, tFftReal_def, tFft_entry, Fin.sum_univ_two, hm] <;> norm_num
      rw [h1]; exact (fin_two_symm_posDef 4 (by norm_num)).map_ofReal
  have hA : IsTPD A := isTPD_iff_tFftReal_posDef.mpr hpos_slice
  refine ⟨A, hA, by simp [A], fun h1 ↦ by have h := congrFun (congrFun h1 0) 0; simp [A] at h,
    hA.isTInvertible, tMul_tPosDefSqrt_self hA, tMul_tPosDefSqrt_tPosDefInvSqrt hA⟩

end Witnesses

end Matrix
