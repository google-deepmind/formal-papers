module

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Weyl, Ky Fan, von Neumann, Mirsky, and Eckart–Young–Mirsky Inequalities

This module develops the classical perturbation, trace, and best low-rank approximation theory for
ordered singular values of rectangular matrices `A : Matrix (Fin m) (Fin n) 𝕜` over an arbitrary
`RCLike` scalar field `𝕜` (such as `ℝ` or `ℂ`), building on the ordered SVD interface in
`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`.

## Main definitions

* `Matrix.OrderedSVD.truncSVD`: the rank-`r` truncated singular value decomposition of `A`,
  retaining the leading `r` ordered singular values in a unitary SVD factorization of `A`.

## Main results

* `Matrix.OrderedSVD.weyl_singVal_add_le`, `Matrix.OrderedSVD.weyl_singVal_add_le_of_le`,
  `Matrix.OrderedSVD.singVal_add_le_add_spectralOpNorm`, and
  `Matrix.OrderedSVD.abs_singVal_sub_le_spectralOpNorm`: Weyl additive singular-value perturbation
  and spectral-norm Lipschitz inequalities.
* `Matrix.OrderedSVD.kyFan_singVal_mul_le`, `Matrix.OrderedSVD.kyFan_singVal_mul_le_of_le`,
  `Matrix.OrderedSVD.singVal_mul_le_spectralOpNorm_mul`, and
  `Matrix.OrderedSVD.singVal_mul_le_mul_spectralOpNorm`: Ky Fan multiplicative singular-value
  inequalities.
* `Matrix.OrderedSVD.vonNeumann_re_trace_le`, `Matrix.OrderedSVD.vonNeumann_abs_re_trace_le`, and
  `Matrix.OrderedSVD.vonNeumann_norm_trace_le`: von Neumann trace inequalities.
* `Matrix.OrderedSVD.mirsky_frob_perturbation` and
  `Matrix.OrderedSVD.mirsky_schattenTwo_perturbation`: Hoffman–Wielandt / Mirsky Frobenius and
  Schatten `2`-norm singular-value perturbation inequalities.
* `Matrix.OrderedSVD.eckart_young_spectral`, `Matrix.OrderedSVD.eckart_young_spectral_of_lt`,
  `Matrix.OrderedSVD.eckart_young_frobenius`, and
  `Matrix.OrderedSVD.eckart_young_frobenius_norm`: full Eckart–Young–Mirsky best rank-`r`
  approximation theorems in both the spectral and Frobenius norms, attained by `truncSVD A r`.

## References

* Konrad Kułakowski, Ryszard Smarzewski, *Efficient tensor bases for pairwise comparisons*,
  arXiv:2608.25923 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix.OrderedSVD

open scoped ComplexOrder Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-! ### Section 1: Weyl's additive perturbation inequalities -/

private theorem toCLM_singularValue_eq_singVal (A : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) :
    (((Matrix.toEuclideanLin A).toContinuousLinearMap.singularValue (k : ℕ) : NNReal) : ℝ) =
      singVal A k := by
  rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues, singVal_def]
  rfl

private theorem toCLM_add (A B : Matrix (Fin m) (Fin n) 𝕜) :
    (Matrix.toEuclideanLin (A + B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap +
        (Matrix.toEuclideanLin B).toContinuousLinearMap := by
  ext x i
  simp [Matrix.toEuclideanLin]

private theorem toCLM_mul (A : Matrix (Fin m) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp
        (Matrix.toEuclideanLin B).toContinuousLinearMap := by
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Weyl's additive singular-value inequality:
`singVal (A + B) (i + j) ≤ singVal A i + singVal B j`. -/
theorem weyl_singVal_add_le (A B : Matrix (Fin m) (Fin n) 𝕜)
    {i j : Fin (min m n)} (hij : (i : ℕ) + (j : ℕ) < min m n) :
    singVal (A + B) ⟨(i : ℕ) + (j : ℕ), hij⟩ ≤ singVal A i + singVal B j := by
  have h := ContinuousLinearMap.singularValue_add_index_le
    (Matrix.toEuclideanLin A).toContinuousLinearMap
    (Matrix.toEuclideanLin B).toContinuousLinearMap (i : ℕ) (j : ℕ)
  have hR : ((((Matrix.toEuclideanLin A).toContinuousLinearMap +
      (Matrix.toEuclideanLin B).toContinuousLinearMap).singularValue ((i : ℕ) + (j : ℕ)) :
      NNReal) : ℝ) ≤
      (((Matrix.toEuclideanLin A).toContinuousLinearMap.singularValue (i : ℕ) : NNReal) : ℝ) +
      (((Matrix.toEuclideanLin B).toContinuousLinearMap.singularValue (j : ℕ) : NNReal) : ℝ) := by
    exact_mod_cast h
  rw [← toCLM_add,
    toCLM_singularValue_eq_singVal (A + B) ⟨(i : ℕ) + (j : ℕ), hij⟩,
    toCLM_singularValue_eq_singVal A i,
    toCLM_singularValue_eq_singVal B j] at hR
  exact hR

/-- Weyl's additive singular-value inequality for any index `k ≥ i + j`. -/
theorem weyl_singVal_add_le_of_le (A B : Matrix (Fin m) (Fin n) 𝕜)
    {i j k : Fin (min m n)} (hijk : (i : ℕ) + (j : ℕ) ≤ (k : ℕ)) :
    singVal (A + B) k ≤ singVal A i + singVal B j :=
  le_trans (singVal_antitone (A + B) hijk)
    (weyl_singVal_add_le A B (lt_of_le_of_lt hijk k.isLt))

/-- Shifting a matrix by `B` increases each singular value by at most `spectralOpNorm B`. -/
theorem singVal_add_le_add_spectralOpNorm (A B : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) :
    singVal (A + B) k ≤ singVal A k + spectralOpNorm B := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt k.isLt
  rw [spectralOpNorm_eq_singVal_zero B h0]
  exact weyl_singVal_add_le_of_le A B (i := k) (j := ⟨0, h0⟩) (k := k) (by simp)

/-- Weyl's Lipschitz bound for singular values with respect to the spectral operator norm:
`|singVal A k - singVal B k| ≤ spectralOpNorm (A - B)`. -/
theorem abs_singVal_sub_le_spectralOpNorm (A B : Matrix (Fin m) (Fin n) 𝕜)
    (k : Fin (min m n)) :
    |singVal A k - singVal B k| ≤ spectralOpNorm (A - B) := by
  rw [singVal_def, singVal_def, spectralOpNorm_eq_opNorm_toEuclideanLin, map_sub]
  exact LinearMap.abs_singularValues_sub_singularValues_le
    (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) (k : ℕ)

/-! ### Section 2: Ky Fan multiplicative singular-value inequality -/

/-- Ky Fan's multiplicative singular-value inequality:
`singVal (A * B) (i + j) ≤ singVal A i * singVal B j`. -/
theorem kyFan_singVal_mul_le (A : Matrix (Fin m) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    {i : Fin (min m p)} {j : Fin (min p n)} (hij : (i : ℕ) + (j : ℕ) < min m n) :
    singVal (A * B) ⟨(i : ℕ) + (j : ℕ), hij⟩ ≤ singVal A i * singVal B j := by
  have h := ContinuousLinearMap.singularValue_comp_add_le_mul
    (Matrix.toEuclideanLin A).toContinuousLinearMap
    (Matrix.toEuclideanLin B).toContinuousLinearMap (i : ℕ) (j : ℕ)
  have hR : ((((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
      (Matrix.toEuclideanLin B).toContinuousLinearMap).singularValue ((i : ℕ) + (j : ℕ)) :
      NNReal) : ℝ) ≤
      (((Matrix.toEuclideanLin A).toContinuousLinearMap.singularValue (i : ℕ) : NNReal) : ℝ) *
      (((Matrix.toEuclideanLin B).toContinuousLinearMap.singularValue (j : ℕ) : NNReal) : ℝ) := by
    exact_mod_cast h
  rw [← toCLM_mul,
    toCLM_singularValue_eq_singVal (A * B) ⟨(i : ℕ) + (j : ℕ), hij⟩,
    toCLM_singularValue_eq_singVal A i,
    toCLM_singularValue_eq_singVal B j] at hR
  exact hR

/-- Ky Fan's multiplicative singular-value inequality for any index `k ≥ i + j`. -/
theorem kyFan_singVal_mul_le_of_le (A : Matrix (Fin m) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    {i : Fin (min m p)} {j : Fin (min p n)} {k : Fin (min m n)}
    (hijk : (i : ℕ) + (j : ℕ) ≤ (k : ℕ)) :
    singVal (A * B) k ≤ singVal A i * singVal B j :=
  le_trans (singVal_antitone (A * B) hijk)
    (kyFan_singVal_mul_le A B (lt_of_le_of_lt hijk k.isLt))

/-- Left multiplication by `A` scales the `k`-th singular value of `B` by at most
`spectralOpNorm A`. -/
theorem singVal_mul_le_spectralOpNorm_mul (A : Matrix (Fin m) (Fin p) 𝕜)
    (B : Matrix (Fin p) (Fin n) 𝕜) {k : Fin (min m n)} (hk : (k : ℕ) < min p n) :
    singVal (A * B) k ≤ spectralOpNorm A * singVal B ⟨(k : ℕ), hk⟩ := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le k.isLt (Nat.min_le_left m n))
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hk (Nat.min_le_left p n))
  have hmp : 0 < min m p := lt_min hm hp
  rw [spectralOpNorm_eq_singVal_zero A hmp]
  exact kyFan_singVal_mul_le_of_le A B (i := ⟨0, hmp⟩) (j := ⟨(k : ℕ), hk⟩) (k := k) (by simp)

/-- Right multiplication by `B` scales the `k`-th singular value of `A` by at most
`spectralOpNorm B`. -/
theorem singVal_mul_le_mul_spectralOpNorm (A : Matrix (Fin m) (Fin p) 𝕜)
    (B : Matrix (Fin p) (Fin n) 𝕜) {k : Fin (min m n)} (hk : (k : ℕ) < min m p) :
    singVal (A * B) k ≤ singVal A ⟨(k : ℕ), hk⟩ * spectralOpNorm B := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hk (Nat.min_le_right m p))
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le k.isLt (Nat.min_le_right m n))
  have hpn : 0 < min p n := lt_min hp hn
  rw [spectralOpNorm_eq_singVal_zero B hpn]
  exact kyFan_singVal_mul_le_of_le A B (i := ⟨(k : ℕ), hk⟩) (j := ⟨0, hpn⟩) (k := k) (by simp)

/-! ### Section 3: von Neumann trace inequality -/

private theorem trace_conjTranspose_rectDiag_mul (d : Fin (min m n) → ℝ)
    (C : Matrix (Fin m) (Fin n) 𝕜) :
    ((rectDiag m n fun k ↦ (d k : 𝕜))ᴴ * C).trace =
      ∑ k : Fin (min m n),
        (d k : 𝕜) *
          C ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_left m n)⟩
            ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩ := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rectDiag_apply]
  trans ∑ j : Fin n,
      if hj : (j : ℕ) < min m n then
        (d ⟨(j : ℕ), hj⟩ : 𝕜) *
          C ⟨(j : ℕ), lt_of_lt_of_le hj (Nat.min_le_left m n)⟩ j
      else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < min m n
    · simp only [hj, ↓reduceDIte]
      have hjm : (j : ℕ) < m := lt_of_lt_of_le hj (Nat.min_le_left m n)
      rw [Finset.sum_eq_single ⟨(j : ℕ), hjm⟩]
      · simp
      · intro i _ hij
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Nat.lt_min.mpr ⟨h ▸ i.isLt, j.isLt⟩)
      simp [hne]
  · rw [← Finset.sum_subset
      (Finset.filter_subset (fun j : Fin n ↦ (j : ℕ) < min m n) Finset.univ)]
    · symm
      refine Finset.sum_bij
        (fun k _ ↦ (⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩ : Fin n))
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ by simp [k.isLt])
    · intro j _ hj
      have hnot : ¬ (j : ℕ) < min m n := by simpa using hj
      simp [hnot]

private theorem inner_basisFun_toEuclideanLin (C : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin m) (j : Fin n) :
    inner 𝕜 (EuclideanSpace.basisFun (Fin m) 𝕜 i)
      (Matrix.toEuclideanLin C (EuclideanSpace.basisFun (Fin n) 𝕜 j)) = C i j := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · intro r _ hri
    simp [EuclideanSpace.basisFun_apply, hri]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- von Neumann's trace inequality (real part form):
`RCLike.re (Aᴴ * B).trace ≤ ∑ k, singVal A k * singVal B k`. -/
theorem vonNeumann_re_trace_le (A B : Matrix (Fin m) (Fin n) 𝕜) :
    RCLike.re (Aᴴ * B).trace ≤ ∑ k : Fin (min m n), singVal A k * singVal B k := by
  obtain ⟨U, V, hA⟩ := exists_svd_factorization A
  let D : Matrix (Fin m) (Fin n) 𝕜 := rectDiag m n fun k ↦ (singVal A k : 𝕜)
  let C : Matrix (Fin m) (Fin n) 𝕜 :=
    (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V : Matrix (Fin n) (Fin n) 𝕜)
  have htr : (Aᴴ * B).trace = (Dᴴ * C).trace := by
    have hAh : Aᴴ = (V : Matrix (Fin n) (Fin n) 𝕜) * Dᴴ * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hAh]
    calc
      ((V : Matrix (Fin n) (Fin n) 𝕜) * Dᴴ * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B).trace
        = ((V : Matrix (Fin n) (Fin n) 𝕜) *
            (Dᴴ * ((U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Dᴴ * ((U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B) *
            (V : Matrix (Fin n) (Fin n) 𝕜)).trace := Matrix.trace_mul_comm _ _
      _ = (Dᴴ * C).trace := by simp only [C, Matrix.mul_assoc]
  have hre : RCLike.re (Aᴴ * B).trace =
      ∑ k : Fin (min m n),
        singVal A k *
          RCLike.re (C ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_left m n)⟩
            ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩) := by
    rw [htr, trace_conjTranspose_rectDiag_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.re_ofReal_mul]
  let embM : Fin (min m n) → Fin m :=
    fun k ↦ ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_left m n)⟩
  let embN : Fin (min m n) → Fin n :=
    fun k ↦ ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩
  let u : Fin (min m n) → EuclideanSpace 𝕜 (Fin m) := fun k ↦
    EuclideanSpace.basisFun (Fin m) 𝕜 (embM k)
  let v : Fin (min m n) → EuclideanSpace 𝕜 (Fin n) := fun k ↦
    EuclideanSpace.basisFun (Fin n) 𝕜 (embN k)
  have hu : Orthonormal 𝕜 u :=
    (EuclideanSpace.basisFun (Fin m) 𝕜).orthonormal.comp embM
      (fun _ _ h ↦ Fin.ext (by simpa [embM] using congrArg Fin.val h))
  have hv : Orthonormal 𝕜 v :=
    (EuclideanSpace.basisFun (Fin n) 𝕜).orthonormal.comp embN
      (fun _ _ h ↦ Fin.ext (by simpa [embN] using congrArg Fin.val h))
  let w : ℕ → ℝ := fun i ↦ if h : i < min m n then singVal A ⟨i, h⟩ else 0
  have hw : ∀ i, i + 1 < min m n → w (i + 1) ≤ w i := by
    intro i hi
    have hi' : i < min m n := Nat.lt_of_succ_lt hi
    simp only [w, hi, hi', ↓reduceDIte]
    exact singVal_antitone A (Nat.le_succ i)
  have hw0 : 0 ≤ w (min m n - 1) := by
    simp only [w]
    split_ifs
    · exact singVal_nonneg A _
    · exact le_rfl
  have hky := LinearMap.sum_antitone_mul_re_inner_le_sum_mul_singularValues
    (Matrix.toEuclideanLin C) u v hu hv hw hw0
  have hsingC : ∀ k : Fin (min m n), (Matrix.toEuclideanLin C).singularValues (k : ℕ) =
      singVal B k := by
    intro k
    have hUstar : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ =
        ((star U : Matrix.unitaryGroup (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜) := rfl
    rw [← singVal_def]
    simpa only [C, hUstar] using congrFun (singVal_unitary_mul_mul_unitary B (star U) V) k
  rw [hre]
  calc
    ∑ k : Fin (min m n),
        singVal A k *
          RCLike.re (C ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_left m n)⟩
            ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩)
      = ∑ k : Fin (min m n),
          w (k : ℕ) * RCLike.re (inner 𝕜 (u k) (Matrix.toEuclideanLin C (v k))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w, k.isLt, ↓reduceDIte, u, v, embM, embN, inner_basisFun_toEuclideanLin]
    _ ≤ ∑ k : Fin (min m n), w (k : ℕ) * (Matrix.toEuclideanLin C).singularValues (k : ℕ) := hky
    _ = ∑ k : Fin (min m n), singVal A k * singVal B k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w, k.isLt, ↓reduceDIte, hsingC k]

/-- von Neumann's trace inequality (absolute value of real part):
`|RCLike.re (Aᴴ * B).trace| ≤ ∑ k, singVal A k * singVal B k`. -/
theorem vonNeumann_abs_re_trace_le (A B : Matrix (Fin m) (Fin n) 𝕜) :
    |RCLike.re (Aᴴ * B).trace| ≤ ∑ k : Fin (min m n), singVal A k * singVal B k := by
  rw [abs_le]
  refine ⟨?_, vonNeumann_re_trace_le A B⟩
  have hneg := vonNeumann_re_trace_le A (-B)
  simp only [Matrix.mul_neg, Matrix.trace_neg, map_neg, singVal_neg] at hneg
  linarith

/-- von Neumann's trace inequality (modulus form, valid over both `ℝ` and `ℂ`):
`‖(Aᴴ * B).trace‖ ≤ ∑ k, singVal A k * singVal B k`. -/
theorem vonNeumann_norm_trace_le (A B : Matrix (Fin m) (Fin n) 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ ∑ k : Fin (min m n), singVal A k * singVal B k := by
  set z : 𝕜 := (Aᴴ * B).trace
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (singVal_nonneg A k) (singVal_nonneg B k)
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let c : 𝕜 := ((‖z‖⁻¹ : ℝ) : 𝕜) * star z
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        norm_star]
      exact inv_mul_cancel₀ hnz
    have hcz : c * z = (‖z‖ : 𝕜) := by
      simp only [c, mul_assoc]
      have hsq : star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
        simpa [RCLike.star_def, RCLike.normSq_eq_def'] using RCLike.conj_mul z
      rw [hsq, ← RCLike.ofReal_mul]
      congr 1
      field_simp [hnz]
    have hvn := vonNeumann_re_trace_le A (c • B)
    have htr : (Aᴴ * (c • B)).trace = c * z := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [htr, hcz, RCLike.ofReal_re] at hvn
    simpa only [singVal_smul, hc_norm, one_mul] using hvn

/-! ### Section 4: Hoffman–Wielandt / Mirsky Frobenius perturbation inequality -/

open scoped Matrix.Norms.Frobenius in
/-- Hoffman–Wielandt / Mirsky Frobenius singular-value perturbation inequality:
`∑ k, (singVal A k - singVal B k) ^ 2 ≤ ‖A - B‖ ^ 2`. -/
theorem mirsky_frob_perturbation (A B : Matrix (Fin m) (Fin n) 𝕜) :
    ∑ k : Fin (min m n), (singVal A k - singVal B k) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  simpa only [singVal_def] using
    Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B (k := min m n)

/-- Mirsky singular-value perturbation inequality in terms of the Schatten `2`-norm. -/
theorem mirsky_schattenTwo_perturbation (A B : Matrix (Fin m) (Fin n) 𝕜) :
    ∑ k : Fin (min m n), (singVal A k - singVal B k) ^ 2 ≤ schattenNorm 2 (A - B) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [schattenNorm_two_eq_frobenius_norm]
  exact mirsky_frob_perturbation A B

/-! ### Section 5: Truncated SVD and Eckart–Young–Mirsky theorem -/

private noncomputable def svdLeft (A : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix.unitaryGroup (Fin m) 𝕜 :=
  (exists_svd_factorization A).choose

private noncomputable def svdRight (A : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix.unitaryGroup (Fin n) 𝕜 :=
  (exists_svd_factorization A).choose_spec.choose

private theorem svd_factorization_spec (A : Matrix (Fin m) (Fin n) 𝕜) :
    A = (svdLeft A : Matrix (Fin m) (Fin m) 𝕜) *
      rectDiag m n (fun k ↦ (singVal A k : 𝕜)) *
      (svdRight A : Matrix (Fin n) (Fin n) 𝕜)ᴴ :=
  (exists_svd_factorization A).choose_spec.choose_spec

/-- The rank-`r` truncated singular value decomposition of `A`, retaining the leading `r`
ordered singular values in a unitary SVD factorization of `A`. -/
noncomputable def truncSVD (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) : Matrix (Fin m) (Fin n) 𝕜 :=
  (svdLeft A : Matrix (Fin m) (Fin m) 𝕜) *
    rectDiag m n (fun k ↦ if (k : ℕ) < r then (singVal A k : 𝕜) else 0) *
    (svdRight A : Matrix (Fin n) (Fin n) 𝕜)ᴴ

/-- Simultaneous unitary SVD factorization for `A` and its rank-`r` truncation `truncSVD A r`. -/
theorem exists_svd_factorization_truncSVD (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    ∃ (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜),
      A = (U : Matrix (Fin m) (Fin m) 𝕜) *
        rectDiag m n (fun k ↦ (singVal A k : 𝕜)) *
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ ∧
      truncSVD A r = (U : Matrix (Fin m) (Fin m) 𝕜) *
        rectDiag m n (fun k ↦ if (k : ℕ) < r then (singVal A k : 𝕜) else 0) *
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ :=
  ⟨svdLeft A, svdRight A, svd_factorization_spec A, rfl⟩

/-- The rank-`0` truncated SVD is the zero matrix. -/
@[simp]
theorem truncSVD_zero (A : Matrix (Fin m) (Fin n) 𝕜) : truncSVD A 0 = 0 := by
  obtain ⟨U, V, -, hT⟩ := exists_svd_factorization_truncSVD A 0
  have hD : rectDiag m n (fun k : Fin (min m n) ↦ if (k : ℕ) < 0 then (singVal A k : 𝕜) else 0) =
      0 := by
    ext i j
    simp [rectDiag_apply]
  rw [hT, hD, Matrix.mul_zero, Matrix.zero_mul]

/-- If `min m n ≤ r`, the rank-`r` truncated SVD equals `A` itself. -/
theorem truncSVD_eq_self_of_min_le (A : Matrix (Fin m) (Fin n) 𝕜) {r : ℕ} (hr : min m n ≤ r) :
    truncSVD A r = A := by
  obtain ⟨U, V, hA, hT⟩ := exists_svd_factorization_truncSVD A r
  have hD : rectDiag m n (fun k : Fin (min m n) ↦ if (k : ℕ) < r then (singVal A k : 𝕜) else 0) =
      rectDiag m n (fun k ↦ (singVal A k : 𝕜)) := by
    congr 1
    ext k
    simp [lt_of_lt_of_le k.isLt hr]
  rw [hT, hD, ← hA]

/-- The ordered singular values of `truncSVD A r` keep the first `r` singular values of `A` and
zero out the rest. -/
theorem singVal_truncSVD (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) (k : Fin (min m n)) :
    singVal (truncSVD A r) k = if (k : ℕ) < r then singVal A k else 0 := by
  obtain ⟨U, V, -, hT⟩ := exists_svd_factorization_truncSVD A r
  let d : Fin (min m n) → ℝ := fun j ↦ if (j : ℕ) < r then singVal A j else 0
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ by
    simp only [d]
    split_ifs
    · exact singVal_nonneg A j
    · exact le_rfl
  have hd_anti : Antitone d := by
    intro a b hab
    simp only [d]
    by_cases hb : (b : ℕ) < r
    · have ha : (a : ℕ) < r := lt_of_le_of_lt hab hb
      simp only [ha, hb, ↓reduceIte]
      exact singVal_antitone A hab
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact singVal_nonneg A a
      · exact le_rfl
  have hT' : truncSVD A r = (U : Matrix (Fin m) (Fin m) 𝕜) *
      rectDiag m n (fun j ↦ (d j : 𝕜)) * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    rw [hT]
    congr 2
    ext i j
    simp only [rectDiag_apply, d]
    split_ifs <;> simp
  exact congrFun (singVal_eq_of_svd_factorization (truncSVD A r) d hd_nn hd_anti U V hT') k

/-- The rank of `truncSVD A r` is at most `r`. -/
theorem rank_truncSVD_le (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    (truncSVD A r).rank ≤ r := by
  rw [rank_eq_card_pos_singVal]
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_le_card_of_injOn (fun k : Fin (min m n) ↦ (k : ℕ))
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
  have hpos : 0 < singVal (truncSVD A r) k := (Finset.mem_filter.mp hk).2
  rw [singVal_truncSVD] at hpos
  by_contra hlt
  have hge : ¬ (k : ℕ) < r := by simpa [Finset.mem_range] using hlt
  simp [hge] at hpos

private theorem sub_truncSVD_eq_unitary_tail (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    ∃ (U : Matrix.unitaryGroup (Fin m) 𝕜) (V : Matrix.unitaryGroup (Fin n) 𝕜),
      A - truncSVD A r = (U : Matrix (Fin m) (Fin m) 𝕜) *
        rectDiag m n (fun k ↦ if r ≤ (k : ℕ) then (singVal A k : 𝕜) else 0) *
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  obtain ⟨U, V, hA, hT⟩ := exists_svd_factorization_truncSVD A r
  refine ⟨U, V, ?_⟩
  conv_lhs => rw [hT]; arg 1; rw [hA]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  simp only [Matrix.sub_apply, rectDiag_apply]
  split_ifs with h1 h2 h3
  · omega
  · simp
  · simp
  · omega
  · simp

/-- Spectral-norm lower bound: any rank-`≤ r` approximation `B` of `A` incurs spectral error at
least `singVal A r` (whenever `r < min m n`). -/
theorem singVal_le_spectralOpNorm_sub_of_rank_le (A B : Matrix (Fin m) (Fin n) 𝕜) {r : ℕ}
    (hB : B.rank ≤ r) (hr : r < min m n) :
    singVal A ⟨r, hr⟩ ≤ spectralOpNorm (A - B) := by
  have hB0 : singVal B ⟨r, hr⟩ = 0 := (singVal_eq_zero_iff_rank_le B ⟨r, hr⟩).mpr hB
  have habs := abs_singVal_sub_le_spectralOpNorm A B ⟨r, hr⟩
  rw [hB0, sub_zero, abs_of_nonneg (singVal_nonneg A ⟨r, hr⟩)] at habs
  exact habs

/-- The spectral approximation error of `truncSVD A r` equals `singVal A r` if `r < min m n`,
and `0` otherwise. -/
theorem spectralOpNorm_sub_truncSVD (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    spectralOpNorm (A - truncSVD A r) = if hr : r < min m n then singVal A ⟨r, hr⟩ else 0 := by
  obtain ⟨U, V, hsub⟩ := sub_truncSVD_eq_unitary_tail A r
  let D : Matrix (Fin m) (Fin n) 𝕜 :=
    rectDiag m n (fun k ↦ if r ≤ (k : ℕ) then (singVal A k : 𝕜) else 0)
  have hnorm : spectralOpNorm (A - truncSVD A r) = spectralOpNorm D := by
    have hV : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
        ((star V : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := rfl
    rw [hsub, hV, spectralOpNorm_unitary_mul_mul_unitary]
  by_cases hr : r < min m n
  · simp only [hr, ↓reduceDIte]
    apply le_antisymm
    · rw [hnorm, spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ (singVal_nonneg A ⟨r, hr⟩) fun x ↦ ?_
      have hsq : ‖(Matrix.toEuclideanLin D).toContinuousLinearMap x‖ ^ 2 ≤
          (singVal A ⟨r, hr⟩ * ‖x‖) ^ 2 := by
        rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq,
          mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        have hrow : ∀ i : Fin m,
            ‖(Matrix.toEuclideanLin D x) i‖ ^ 2 =
              if hi : (i : ℕ) < min m n then
                (if r ≤ (i : ℕ) then singVal A ⟨(i : ℕ), hi⟩ else 0) ^ 2 *
                  ‖x ⟨(i : ℕ), lt_of_lt_of_le hi (Nat.min_le_right m n)⟩‖ ^ 2
              else 0 := by
          intro i
          have heval : (Matrix.toEuclideanLin D x) i = ∑ j : Fin n, D i j * x j := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          rw [heval]
          simp only [D, rectDiag_apply]
          by_cases hi : (i : ℕ) < min m n
          · simp only [hi, ↓reduceDIte]
            have hin : (i : ℕ) < n := lt_of_lt_of_le hi (Nat.min_le_right m n)
            rw [Finset.sum_eq_single (⟨(i : ℕ), hin⟩ : Fin n)]
            · simp only [↓reduceDIte]
              split_ifs with hri
              · simp [norm_mul, mul_pow, abs_of_nonneg (singVal_nonneg A _)]
              · simp
            · intro j _ hji
              have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hi, ↓reduceDIte]
            have hsum0 : ∑ j : Fin n,
                (if h : (i : ℕ) = (j : ℕ) then
                  if r ≤ (i : ℕ) then (singVal A ⟨(i : ℕ), Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ : 𝕜)
                  else 0
                else 0) * x j = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩)
              simp [hne]
            rw [hsum0]
            simp
        simp_rw [hrow]
        calc
          ∑ i : Fin m,
              (if hi : (i : ℕ) < min m n then
                (if r ≤ (i : ℕ) then singVal A ⟨(i : ℕ), hi⟩ else 0) ^ 2 *
                  ‖x ⟨(i : ℕ), lt_of_lt_of_le hi (Nat.min_le_right m n)⟩‖ ^ 2
              else 0)
            ≤ ∑ i : Fin m,
                if hi : (i : ℕ) < min m n then
                  singVal A ⟨r, hr⟩ ^ 2 *
                    ‖x ⟨(i : ℕ), lt_of_lt_of_le hi (Nat.min_le_right m n)⟩‖ ^ 2
                else 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hi : (i : ℕ) < min m n
              · simp only [hi, ↓reduceDIte]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                split_ifs with hri
                · have hle : singVal A ⟨(i : ℕ), hi⟩ ≤ singVal A ⟨r, hr⟩ :=
                    singVal_antitone A hri
                  have hnn : 0 ≤ singVal A ⟨(i : ℕ), hi⟩ := singVal_nonneg A _
                  nlinarith
                · simp [sq_nonneg]
              · simp [hi]
          _ = ∑ k : Fin (min m n),
                singVal A ⟨r, hr⟩ ^ 2 *
                  ‖x ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩‖ ^ 2 := by
              rw [← Finset.sum_subset
                (Finset.filter_subset (fun i : Fin m ↦ (i : ℕ) < min m n) Finset.univ)]
              · refine Finset.sum_bij
                  (fun i hi ↦ (⟨(i : ℕ), (Finset.mem_filter.mp hi).2⟩ : Fin (min m n)))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                  (fun k _ ↦ ⟨⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_left m n)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
                  (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
              · intro i _ hi
                have hnot : ¬ (i : ℕ) < min m n := by simpa using hi
                simp [hnot]
          _ ≤ ∑ j : Fin n, singVal A ⟨r, hr⟩ ^ 2 * ‖x j‖ ^ 2 := by
              let emb : Fin (min m n) → Fin n :=
                fun k ↦ ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩
              have hinj : Function.Injective emb :=
                fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
              change (∑ k : Fin (min m n), singVal A ⟨r, hr⟩ ^ 2 * ‖x (emb k)‖ ^ 2) ≤ _
              rw [← Finset.sum_image (f := fun j : Fin n ↦ singVal A ⟨r, hr⟩ ^ 2 * ‖x j‖ ^ 2)
                (g := emb) (fun _ _ _ _ h ↦ hinj h)]
              exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith [norm_nonneg ((Matrix.toEuclideanLin D).toContinuousLinearMap x),
        mul_nonneg (singVal_nonneg A ⟨r, hr⟩) (norm_nonneg x)]
    · exact singVal_le_spectralOpNorm_sub_of_rank_le A (truncSVD A r) (rank_truncSVD_le A r) hr
  · simp only [hr, ↓reduceDIte]
    rw [truncSVD_eq_self_of_min_le A (Nat.le_of_not_lt hr), sub_self, spectralOpNorm_zero]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius approximation error of `truncSVD A r` equals the tail sum of squared
singular values `∑ k, if r ≤ k then singVal A k ^ 2 else 0`. -/
theorem frobenius_norm_sub_truncSVD_sq (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    ‖A - truncSVD A r‖ ^ 2 =
      ∑ k : Fin (min m n), if r ≤ (k : ℕ) then singVal A k ^ 2 else 0 := by
  obtain ⟨U, V, hsub⟩ := sub_truncSVD_eq_unitary_tail A r
  let d : Fin (min m n) → ℝ := fun k ↦ if r ≤ (k : ℕ) then singVal A k else 0
  let D : Matrix (Fin m) (Fin n) 𝕜 := rectDiag m n fun k ↦ (d k : 𝕜)
  have hD : A - truncSVD A r = (U : Matrix (Fin m) (Fin m) 𝕜) * D *
      (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    rw [hsub]
    congr 2
    ext i j
    simp only [D, d, rectDiag_apply]
    split_ifs <;> simp
  have hV : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      ((star V : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := rfl
  rw [← sum_sq_singVal_eq_frobenius_norm_sq, hD, hV, singVal_unitary_mul_mul_unitary,
    sum_sq_singVal_eq_re_trace_conjTranspose_mul]
  rw [trace_conjTranspose_rectDiag_mul d D, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hDk : D ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_left m n)⟩
      ⟨(k : ℕ), lt_of_lt_of_le k.isLt (Nat.min_le_right m n)⟩ = (d k : 𝕜) := by
    simp [D, rectDiag_apply]
  rw [hDk, ← RCLike.ofReal_mul, RCLike.ofReal_re, ← sq]
  simp only [d]
  split_ifs <;> simp

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm lower bound: any rank-`≤ r` approximation `B` of `A` incurs squared Frobenius
error at least the tail sum `∑ k, if r ≤ k then singVal A k ^ 2 else 0`. -/
theorem tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le
    (A B : Matrix (Fin m) (Fin n) 𝕜) {r : ℕ} (hB : B.rank ≤ r) :
    (∑ k : Fin (min m n), if r ≤ (k : ℕ) then singVal A k ^ 2 else 0) ≤ ‖A - B‖ ^ 2 := by
  refine le_trans ?_ (mirsky_frob_perturbation A B)
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hk
  · have hBk : singVal B k = 0 := (singVal_eq_zero_iff_rank_le B k).mpr (le_trans hB hk)
    rw [hBk, sub_zero]
  · exact sq_nonneg _

/-- Full Eckart–Young–Mirsky theorem in the spectral norm: the least spectral approximation error
among all matrices of rank at most `r` is `singVal A r` (or `0` when `min m n ≤ r`), attained by
`truncSVD A r`. -/
theorem eckart_young_spectral (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    IsLeast
      { t : ℝ | ∃ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ r ∧ t = spectralOpNorm (A - B) }
      (if hr : r < min m n then singVal A ⟨r, hr⟩ else 0) := by
  refine ⟨⟨truncSVD A r, rank_truncSVD_le A r, (spectralOpNorm_sub_truncSVD A r).symm⟩, ?_⟩
  rintro t ⟨B, hB, rfl⟩
  split_ifs with hr
  · exact singVal_le_spectralOpNorm_sub_of_rank_le A B hB hr
  · exact spectralOpNorm_nonneg (A - B)

/-- Eckart–Young–Mirsky theorem in the spectral norm when `r < min m n`. -/
theorem eckart_young_spectral_of_lt (A : Matrix (Fin m) (Fin n) 𝕜) {r : ℕ} (hr : r < min m n) :
    IsLeast
      { t : ℝ | ∃ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ r ∧ t = spectralOpNorm (A - B) }
      (singVal A ⟨r, hr⟩) := by
  simpa [hr] using eckart_young_spectral A r

open scoped Matrix.Norms.Frobenius in
/-- Full Eckart–Young–Mirsky theorem in the squared Frobenius norm: the least squared Frobenius
approximation error among all matrices of rank at most `r` is the tail sum of squared singular
values, attained by `truncSVD A r`. -/
theorem eckart_young_frobenius (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    IsLeast
      { t : ℝ | ∃ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ r ∧ t = ‖A - B‖ ^ 2 }
      (∑ k : Fin (min m n), if r ≤ (k : ℕ) then singVal A k ^ 2 else 0) := by
  refine ⟨⟨truncSVD A r, rank_truncSVD_le A r, (frobenius_norm_sub_truncSVD_sq A r).symm⟩, ?_⟩
  rintro t ⟨B, hB, rfl⟩
  exact tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le A B hB

open scoped Matrix.Norms.Frobenius in
/-- Full Eckart–Young–Mirsky theorem in the unsquared Frobenius norm: the least Frobenius
approximation error among all matrices of rank at most `r` is the square root of the tail sum of
squared singular values, attained by `truncSVD A r`. -/
theorem eckart_young_frobenius_norm (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    IsLeast
      { t : ℝ | ∃ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ r ∧ t = ‖A - B‖ }
      √(∑ k : Fin (min m n), if r ≤ (k : ℕ) then singVal A k ^ 2 else 0) := by
  refine ⟨⟨truncSVD A r, rank_truncSVD_le A r, ?_⟩, ?_⟩
  · rw [← frobenius_norm_sub_truncSVD_sq A r, Real.sqrt_sq (norm_nonneg _)]
  · rintro t ⟨B, hB, rfl⟩
    rw [← Real.sqrt_sq (norm_nonneg (A - B))]
    exact Real.sqrt_le_sqrt (tail_sum_sq_singVal_le_frobenius_norm_sub_sq_of_rank_le A B hB)

/-! ### Section 6: Concrete sharpness and strictness examples -/

/-- A concrete `3 × 3` real diagonal matrix with ordered singular values `5, 3, 1`. -/
def diag3Witness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(5 : ℝ), 0, 0; 0, 3, 0; 0, 0, 1]

/-- Sharpness example for the Eckart–Young–Mirsky theorems: for `diag3Witness` (singular values
`5, 3, 1`), best rank-`1` approximation has exact spectral error `3`, exact squared Frobenius error
`10`, and exact Frobenius error `√10`. -/
theorem diag3Witness_eckart_young :
    singVal diag3Witness ⟨0, by decide⟩ = 5 ∧
      singVal diag3Witness ⟨1, by decide⟩ = 3 ∧
      singVal diag3Witness ⟨2, by decide⟩ = 1 ∧
      spectralOpNorm (diag3Witness - truncSVD diag3Witness 1) = 3 ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖diag3Witness - truncSVD diag3Witness 1‖ ^ 2 = 10) ∧
      IsLeast
        { t : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.rank ≤ 1 ∧
          t = spectralOpNorm (diag3Witness - B) } 3 ∧
      (open scoped Matrix.Norms.Frobenius in
        IsLeast
          { t : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.rank ≤ 1 ∧
            t = ‖diag3Witness - B‖ ^ 2 } 10) ∧
      (open scoped Matrix.Norms.Frobenius in
        IsLeast
          { t : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.rank ≤ 1 ∧
            t = ‖diag3Witness - B‖ } √10) := by
  have hEq : diag3Witness = rectDiag 3 3 fun k ↦ (![(5 : ℝ), 3, 1] k : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag3Witness, rectDiag_apply]
  have hanti : Antitone (![(5 : ℝ), 3, 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hnn : ∀ k : Fin 3, 0 ≤ (![(5 : ℝ), 3, 1]) k := fun k ↦ by fin_cases k <;> norm_num
  have h0 : singVal diag3Witness ⟨0, by decide⟩ = 5 := by
    rw [hEq]; exact singVal_rectDiag (𝕜 := ℝ) 3 3 (![(5 : ℝ), 3, 1]) hnn hanti ⟨0, by decide⟩
  have h1 : singVal diag3Witness ⟨1, by decide⟩ = 3 := by
    rw [hEq]; exact singVal_rectDiag (𝕜 := ℝ) 3 3 (![(5 : ℝ), 3, 1]) hnn hanti ⟨1, by decide⟩
  have h2 : singVal diag3Witness ⟨2, by decide⟩ = 1 := by
    rw [hEq]; exact singVal_rectDiag (𝕜 := ℝ) 3 3 (![(5 : ℝ), 3, 1]) hnn hanti ⟨2, by decide⟩
  have hspec : spectralOpNorm (diag3Witness - truncSVD diag3Witness 1) = 3 := by
    rw [spectralOpNorm_sub_truncSVD]
    have hlt : 1 < min 3 3 := by decide
    simp only [hlt, ↓reduceDIte]
    exact h1
  have htail :
      (∑ k : Fin (min 3 3), if 1 ≤ (k : ℕ) then singVal diag3Witness k ^ 2 else 0) = 10 := by
    have hsum : ∀ f : Fin (min 3 3) → ℝ,
        ∑ k : Fin (min 3 3), f k =
          f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := fun f ↦
      Fin.sum_univ_three (f := f)
    rw [hsum]
    simp only [h1, h2]
    norm_num
  have hfrob : open scoped Matrix.Norms.Frobenius in
      ‖diag3Witness - truncSVD diag3Witness 1‖ ^ 2 = 10 := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_sub_truncSVD_sq, htail]
  have hleast_spec : IsLeast
      { t : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.rank ≤ 1 ∧
        t = spectralOpNorm (diag3Witness - B) } 3 := by
    have h := eckart_young_spectral_of_lt diag3Witness (r := 1) (by decide)
    rwa [h1] at h
  have hleast_frob : open scoped Matrix.Norms.Frobenius in
      IsLeast
        { t : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.rank ≤ 1 ∧
          t = ‖diag3Witness - B‖ ^ 2 } 10 := by
    open scoped Matrix.Norms.Frobenius in
    simpa [htail] using eckart_young_frobenius diag3Witness 1
  have hleast_frob_norm : open scoped Matrix.Norms.Frobenius in
      IsLeast
        { t : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.rank ≤ 1 ∧
          t = ‖diag3Witness - B‖ } √10 := by
    open scoped Matrix.Norms.Frobenius in
    simpa [htail] using eckart_young_frobenius_norm diag3Witness 1
  exact ⟨h0, h1, h2, hspec, hfrob, hleast_spec, hleast_frob, hleast_frob_norm⟩

/-- Sharpness example for the von Neumann trace and Mirsky perturbation inequalities on a
non-trivial complex pair sharing non-real unitary phases: both inequalities hold with equality. -/
theorem alignedComplexPair_sharp :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I * 4, 0; 0, -Complex.I]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I * 3, 0; 0, -Complex.I * 2]
    |RCLike.re (Aᴴ * B).trace| = ∑ k : Fin (min 2 2), singVal A k * singVal B k ∧
      (open scoped Matrix.Norms.Frobenius in
        ∑ k : Fin (min 2 2), (singVal A k - singVal B k) ^ 2 = ‖A - B‖ ^ 2) := by
  intro A B
  let Umat : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  have hUmem : Umat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Umat, Matrix.mul_apply, Fin.sum_univ_two]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Umat, hUmem⟩
  have hAfac : A = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      rectDiag 2 2 (fun k ↦ ((![(4 : ℝ), 1] k : ℝ) : ℂ)) *
      ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, U, Umat, rectDiag_apply]
  have hAanti : Antitone (![(4 : ℝ), 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hAnn : ∀ k : Fin 2, 0 ≤ (![(4 : ℝ), 1]) k := fun k ↦ by fin_cases k <;> norm_num
  have hAsing := singVal_eq_of_svd_factorization A (![(4 : ℝ), 1]) hAnn hAanti U 1 hAfac
  have hA0 : singVal A ⟨0, by decide⟩ = 4 := by simpa using congrFun hAsing ⟨0, by decide⟩
  have hA1 : singVal A ⟨1, by decide⟩ = 1 := by simpa using congrFun hAsing ⟨1, by decide⟩
  have hBfac : B = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      rectDiag 2 2 (fun k ↦ ((![(3 : ℝ), 2] k : ℝ) : ℂ)) *
      ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, U, Umat, rectDiag_apply]
  have hBanti : Antitone (![(3 : ℝ), 2]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hBnn : ∀ k : Fin 2, 0 ≤ (![(3 : ℝ), 2]) k := fun k ↦ by fin_cases k <;> norm_num
  have hBsing := singVal_eq_of_svd_factorization B (![(3 : ℝ), 2]) hBnn hBanti U 1 hBfac
  have hB0 : singVal B ⟨0, by decide⟩ = 3 := by simpa using congrFun hBsing ⟨0, by decide⟩
  have hB1 : singVal B ⟨1, by decide⟩ = 2 := by simpa using congrFun hBsing ⟨1, by decide⟩
  have hsum_eq : ∀ f : Fin (min 2 2) → ℝ,
      ∑ k : Fin (min 2 2), f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦
    Fin.sum_univ_two (f := f)
  have htr : RCLike.re (Aᴴ * B).trace = 14 := by
    have hAB : (Aᴴ * B).trace = 14 := by
      simp [A, B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq, map_ofNat]
      norm_num
    rw [hAB]
    norm_num
  have hSubEq : (A - B)ᴴ * (A - B) = !![(1 : ℂ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq, map_ofNat] <;> norm_num
  have hSubNormSq : open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2 = 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← sum_sq_singVal_eq_frobenius_norm_sq, sum_sq_singVal_eq_re_trace_conjTranspose_mul,
      hSubEq]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [htr, hsum_eq, hA0, hA1, hB0, hB1]
    norm_num
  · open scoped Matrix.Norms.Frobenius in
    rw [hSubNormSq, hsum_eq, hA0, hA1, hB0, hB1]
    norm_num

/-- Strict-inequality example for the von Neumann trace and Mirsky perturbation inequalities on a
misaligned real matrix pair with reversed singular-value ordering. -/
theorem misalignedRealPair_strict :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(4 : ℝ), 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 3]
    |RCLike.re (Aᴴ * B).trace| < ∑ k : Fin (min 2 2), singVal A k * singVal B k ∧
      (open scoped Matrix.Norms.Frobenius in
        ∑ k : Fin (min 2 2), (singVal A k - singVal B k) ^ 2 < ‖A - B‖ ^ 2) := by
  intro A B
  have hAeq : A = rectDiag 2 2 fun k ↦ (![(4 : ℝ), 1] k : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, rectDiag_apply]
  have hAanti : Antitone (![(4 : ℝ), 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hAnn : ∀ k : Fin 2, 0 ≤ (![(4 : ℝ), 1]) k := fun k ↦ by fin_cases k <;> norm_num
  have hA0 : singVal A ⟨0, by decide⟩ = 4 := by
    rw [hAeq]; exact singVal_rectDiag (𝕜 := ℝ) 2 2 (![(4 : ℝ), 1]) hAnn hAanti ⟨0, by decide⟩
  have hA1 : singVal A ⟨1, by decide⟩ = 1 := by
    rw [hAeq]; exact singVal_rectDiag (𝕜 := ℝ) 2 2 (![(4 : ℝ), 1]) hAnn hAanti ⟨1, by decide⟩
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have hPmem : Pmat ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two]
  let P : Matrix.unitaryGroup (Fin 2) ℝ := ⟨Pmat, hPmem⟩
  have hBfac : B = (P : Matrix (Fin 2) (Fin 2) ℝ) *
      rectDiag 2 2 (fun k ↦ (![(3 : ℝ), 1] k : ℝ)) *
      (P : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, P, Pmat, rectDiag_apply]
  have hBanti : Antitone (![(3 : ℝ), 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hBnn : ∀ k : Fin 2, 0 ≤ (![(3 : ℝ), 1]) k := fun k ↦ by fin_cases k <;> norm_num
  have hBsing := singVal_eq_of_svd_factorization B (![(3 : ℝ), 1]) hBnn hBanti P P hBfac
  have hB0 : singVal B ⟨0, by decide⟩ = 3 := by simpa using congrFun hBsing ⟨0, by decide⟩
  have hB1 : singVal B ⟨1, by decide⟩ = 1 := by simpa using congrFun hBsing ⟨1, by decide⟩
  have hsum_eq : ∀ f : Fin (min 2 2) → ℝ,
      ∑ k : Fin (min 2 2), f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦
    Fin.sum_univ_two (f := f)
  have htr : RCLike.re (Aᴴ * B).trace = 7 := by
    simp only [RCLike.re_to_real, A, B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    norm_num
  have hSubEq : (A - B)ᴴ * (A - B) = !![(9 : ℝ), 0; 0, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSubNormSq : open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2 = 13 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← sum_sq_singVal_eq_frobenius_norm_sq, sum_sq_singVal_eq_re_trace_conjTranspose_mul,
      hSubEq]
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [htr, hsum_eq, hA0, hA1, hB0, hB1]
    norm_num
  · open scoped Matrix.Norms.Frobenius in
    rw [hSubNormSq, hsum_eq, hA0, hA1, hB0, hB1]
    norm_num

end Matrix.OrderedSVD
