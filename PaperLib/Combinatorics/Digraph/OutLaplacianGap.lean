module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.LinearAlgebra.Matrix.MMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Spectral Gap and Algebraic Eigenvalue Characterization of Weighted Out-Laplacians

Spectral theory of the directed out-Laplacian `A.outLaplacian` and its symmetric part
`A.symOutLaplacian` for weighted directed graphs `A : Matrix V V ℝ`, extending
`PaperLib.Combinatorics.Digraph.WeightedLaplacian`:

1. **Simple zero eigenvalue of `A.outLaplacian` and strong connectivity**:
   For any strongly connected nonnegative weight matrix `A : Matrix V V ℝ` on a nonempty finite
   vertex set `V`, `0` is an algebraically simple eigenvalue of `A.outLaplacian`:
   `LinearMap.ker (A.outLaplacian.toLin' ^ 2) = LinearMap.ker A.outLaplacian.toLin'` and
   `A.outLaplacian.charpoly.rootMultiplicity 0 = 1` (without assuming weight balance, via the
   Perron-Frobenius theory of shifted irreducible matrices). Under weight balance, strong
   connectivity is equivalent to `A.outLaplacian.charpoly.rootMultiplicity 0 = 1` and to
   `Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1`, whereas an unbalanced `Fin 2`
   directed arc witnesses that weight balance cannot be omitted from the converse.
2. **Algebraic connectivity (spectral gap) of `A.symOutLaplacian`**:
   `Matrix.outLaplacianSymGap A` extracts the second-smallest ascending eigenvalue of
   `A.symOutLaplacian` (guarded to `0` when `Fintype.card V ≤ 1`). For nonnegative weight-balanced
   matrices, we establish nonnegativity, strict positivity under strong connectivity (for
   `2 ≤ Fintype.card V`), characterization as the least positive eigenvalue of `A.symOutLaplacian`,
   scalar Rayleigh quotient bounds on zero-sum vectors, and Kronecker / vector-valued Rayleigh
   quotient bounds on both `EuclideanSpace ℝ (Fin M)` and arbitrary finite-dimensional real inner
   product spaces `E`.
3. **Concrete `[Nontrivial]` witnesses**:
   Exact spectral gap `directedCycle3.outLaplacianSymGap = 3 / 2` (hence strictly positive) for the
   asymmetric weight-balanced directed 3-cycle, and the unbalanced 2-vertex arc sharpness witness.

## Main declarations

- `Matrix.ker_sq_toLin'_outLaplacian_eq`,
  `Matrix.rootMultiplicity_zero_charpoly_outLaplacian`,
  `Matrix.isStronglyConnected_iff_finrank_ker_outLaplacian_eq_one`,
  `Matrix.isStronglyConnected_iff_rootMultiplicity_zero_outLaplacian`
- `Matrix.outLaplacianSymAscEig`, `Matrix.outLaplacianSymAscEig_def`,
  `Matrix.outLaplacianSymAscEig_apply`, `Matrix.outLaplacianSymAscEig_mono`,
  `Matrix.outLaplacianSymAscEig_nonneg`, `Matrix.outLaplacianSymAscEig_zero`
- `Matrix.outLaplacianSymGap`, `Matrix.outLaplacianSymGap_def`,
  `Matrix.outLaplacianSymGap_of_card_le_one`, `Matrix.outLaplacianSymGap_nonneg`,
  `Matrix.outLaplacianSymGap_pos_of_isStronglyConnected`,
  `Matrix.isLeast_outLaplacianSymGap_pos_eigenvalues`,
  `Matrix.outLaplacianSymGap_mul_sum_sq_le_dotProduct_outLaplacian`,
  `Matrix.outLaplacianSymGap_mul_sum_norm_sq_le_euclidean`,
  `Matrix.outLaplacianSymGap_mul_sum_norm_sq_le_inner`
- `Matrix.directedCycle3_outLaplacianSymGap_eq`, `Matrix.directedCycle3_outLaplacianSymGap_pos`,
  `Matrix.unbalancedArcFin2`, `Matrix.unbalancedArcFin2_apply`,
  `Matrix.unbalancedArcFin2_properties`

## References

* Gehui Xu, Guanpu Chen, Hongsheng Qi, Yiguang Hong, *Efficient algorithm for approximating Nash
  equilibrium of distributed aggregative games*, arXiv:2108.12142 (2021) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace Polynomial

namespace Matrix

/-! ### 1. Simple Zero Eigenvalue of `A.outLaplacian` and Strong Connectivity -/

section SimpleZeroEigenvalue

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isZMatrix_outLaplacian {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.outLaplacian.IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  rw [outLaplacian_apply_of_ne A hij]
  exact neg_nonpos.mpr (hA i j)

private lemma isBlockIrreducible_outLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) :
    A.outLaplacian.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff]
  refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
  have hcut := (isStronglyConnected_iff_no_cut fun i j _ ↦ hA i j).mp hconn
  refine hcut (sᶜ : Finset V) ?_ ?_ fun i hi j hj ↦ ?_
  · obtain ⟨x, hx⟩ : ∃ x : V, x ∉ s := by
      by_contra hall; push Not at hall
      exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    exact ⟨x, Finset.mem_compl.mpr hx⟩
  · obtain ⟨y, hy⟩ := hs
    intro huniv
    have hy' : y ∈ (sᶜ : Finset V) := by
      simpa using (Set.eq_univ_iff_forall.mp huniv y)
    exact Finset.mem_compl.mp hy' hy
  · have hi' : i ∉ s := Finset.mem_compl.mp (by simpa using hi)
    have hj' : j ∈ s := by
      by_contra hns
      exact hj (by simpa using Finset.mem_compl.mpr hns)
    have hij : i ≠ j := fun h ↦ hi' (h ▸ hj')
    have hLij := hzero i hi' j hj'
    rw [outLaplacian_apply_of_ne A hij, neg_eq_zero] at hLij
    exact hLij

/-- For a strongly connected nonnegative weight matrix `A : Matrix V V ℝ` on a nonempty finite
vertex set `V`, `0` is a simple root of the characteristic polynomial of `A.outLaplacian` (without
assuming weight balance). -/
theorem rootMultiplicity_zero_charpoly_outLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) :
    A.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
  have hZ : A.outLaplacian.IsZMatrix := isZMatrix_outLaplacian hA
  have hirr : A.outLaplacian.IsBlockIrreducible := isBlockIrreducible_outLaplacian hA hconn
  let α : ℝ := 1 + ∑ i : V, max (A.outLaplacian i i) 0
  have hα_gt : ∀ i : V, A.outLaplacian i i < α := fun i ↦ by
    have hle : A.outLaplacian i i ≤ ∑ j : V, max (A.outLaplacian j j) 0 :=
      (le_max_left _ 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A.outLaplacian j j) 0) (Finset.mem_univ i)
    linarith
  let N : Matrix V V ℝ := α • (1 : Matrix V V ℝ) - A.outLaplacian
  have hNirr : N.IsIrreducible := hirr.isIrreducible_smul_one_sub hZ hα_gt
  have hN1 : N *ᵥ (fun _ : V ↦ (1 : ℝ)) = α • (fun _ : V ↦ (1 : ℝ)) := by
    simp [N, sub_mulVec, smul_mulVec, one_mulVec, outLaplacian_mulVec_const]
  have hNmult : N.charpoly.rootMultiplicity α = 1 :=
    hNirr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hN1
  have hrel : N.mulVecLin - α • 1 = -(A.outLaplacian.mulVecLin) := by
    ext x i
    simp [N]
  have hgen_eq :
      Module.End.maxGenEigenspace N.mulVecLin α =
        Module.End.maxGenEigenspace A.outLaplacian.mulVecLin 0 := by
    ext x
    simp only [Module.End.mem_maxGenEigenspace, hrel, zero_smul, sub_zero]
    have hpow : ∀ k : ℕ, ((-A.outLaplacian.mulVecLin) ^ k) x =
        (-1 : ℝ) ^ k • (A.outLaplacian.mulVecLin ^ k) x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc ((-A.outLaplacian.mulVecLin) ^ (k + 1)) x
            = (-A.outLaplacian.mulVecLin) (((-A.outLaplacian.mulVecLin) ^ k) x) := by
                rw [pow_succ', mul_apply_eq_comp]
          _ = (-A.outLaplacian.mulVecLin)
                ((-1 : ℝ) ^ k • (A.outLaplacian.mulVecLin ^ k) x) := by
                rw [ih]
          _ = (-1 : ℝ) ^ (k + 1) • (A.outLaplacian.mulVecLin ^ (k + 1)) x := by
                rw [LinearMap.neg_apply, map_smul, pow_succ', neg_one_mul, neg_smul,
                  ← mul_apply_eq_comp A.outLaplacian.mulVecLin (A.outLaplacian.mulVecLin ^ k),
                  ← pow_succ']
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · rw [hpow k, smul_eq_zero] at hk
      exact hk.resolve_left (pow_ne_zero k (by norm_num))
    · rw [hpow k, hk, smul_zero]
  rw [← charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq, ← hgen_eq,
    LinearMap.finrank_maxGenEigenspace_eq, charpoly_mulVecLin]
  exact hNmult

/-- For a strongly connected nonnegative weight matrix `A : Matrix V V ℝ` on a nonempty finite
vertex set `V`, the zero eigenvalue of `A.outLaplacian` has ascent `1`:
`LinearMap.ker (A.outLaplacian.toLin' ^ 2) = LinearMap.ker A.outLaplacian.toLin'`. -/
theorem ker_sq_toLin'_outLaplacian_eq [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) :
    LinearMap.ker (A.outLaplacian.toLin' ^ 2) = LinearMap.ker A.outLaplacian.toLin' := by
  have hle_ker : LinearMap.ker A.outLaplacian.toLin' ≤ LinearMap.ker (A.outLaplacian.toLin' ^ 2) :=
    fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [sq, mul_apply_eq_comp, hx, map_zero]
  have hker2_le_max :
      LinearMap.ker (A.outLaplacian.toLin' ^ 2) ≤
        Module.End.maxGenEigenspace A.outLaplacian.toLin' 0 := fun x hx ↦ by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨2, by simpa [LinearMap.mem_ker] using hx⟩
  have hfin_max :
      Module.finrank ℝ (Module.End.maxGenEigenspace A.outLaplacian.toLin' 0) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, toLin'_apply', charpoly_mulVecLin]
    exact rootMultiplicity_zero_charpoly_outLaplacian hA hconn
  have hfin_ker : Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1 :=
    finrank_ker_toLin'_outLaplacian_eq_one hA hconn
  have hfin_le : Module.finrank ℝ (LinearMap.ker (A.outLaplacian.toLin' ^ 2)) ≤ 1 :=
    hfin_max ▸ Submodule.finrank_mono hker2_le_max
  have hfin_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker (A.outLaplacian.toLin' ^ 2)) :=
    hfin_ker ▸ Submodule.finrank_mono hle_ker
  exact (Submodule.eq_of_le_of_finrank_eq hle_ker (by omega)).symm

private lemma isStronglyConnected_of_finrank_ker_outLaplacian_eq_one [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced)
    (hker : Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1) :
    A.IsStronglyConnected := by
  classical
  rw [isStronglyConnected_iff_no_cut fun i j _ ↦ hA i j]
  intro s hs hs_ne hcut
  let sf : Finset V := Finset.univ.filter fun i ↦ i ∈ s
  have hsf_mem : ∀ i : V, i ∈ sf ↔ i ∈ s := fun i ↦ by simp [sf]
  have hcut_in : ∀ i ∈ sfᶜ, ∀ j ∈ sf, A i j = 0 := by
    have hbal_cut := (isWeightBalanced_iff_forall_cut_sum_eq A).mp hbal sf
    have hout : ∑ i ∈ sf, ∑ j ∈ sfᶜ, A i j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
        hcut i ((hsf_mem i).mp hi) j (fun hjs ↦ (Finset.mem_compl.mp hj) ((hsf_mem j).mpr hjs))
    have hin : ∑ i ∈ sfᶜ, ∑ j ∈ sf, A i j = 0 := by linarith
    intro i hi j hj
    have hi0 : ∑ k ∈ sf, A i k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hA a b).mp hin i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hA i b).mp hi0 j hj
  let χ : V → ℝ := fun i ↦ if i ∈ sf then 1 else 0
  have hχ_ker : χ ∈ LinearMap.ker A.outLaplacian.toLin' := by
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply]
    ext i
    rw [outLaplacian_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi : i ∈ sf <;> by_cases hj : j ∈ sf
    · simp [χ, hi, hj]
    · have h0 : A i j = 0 := hcut i ((hsf_mem i).mp hi) j (fun hjs ↦ hj ((hsf_mem j).mpr hjs))
      simp [h0]
    · have h0 : A i j = 0 := hcut_in i (Finset.mem_compl.mpr hi) j hj
      simp [h0]
    · simp [χ, hi, hj]
  let ones : V → ℝ := fun _ ↦ (1 : ℝ)
  have hones_ker : ones ∈ LinearMap.ker A.outLaplacian.toLin' := by
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply]; exact outLaplacian_mulVec_const A 1
  have hspan_le : ℝ ∙ ones ≤ LinearMap.ker A.outLaplacian.toLin' :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hones_ker
  have hones_ne : ones ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hker_eq : LinearMap.ker A.outLaplacian.toLin' = ℝ ∙ ones :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hones_ne, hker])).symm
  rw [hker_eq, Submodule.mem_span_singleton] at hχ_ker
  obtain ⟨c, hc⟩ := hχ_ker
  obtain ⟨i₁, hi₁⟩ := hs
  obtain ⟨i₂, hi₂⟩ : ∃ x : V, x ∉ s := by
    by_contra hall; push Not at hall
    exact hs_ne (Set.eq_univ_iff_forall.mpr hall)
  have h1 : c = 1 := by
    have := congrFun hc i₁
    simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one, χ, (hsf_mem i₁).mpr hi₁, ↓reduceIte]
      at this
    exact this
  have h2 : c = 0 := by
    have := congrFun hc i₂
    simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one, χ,
      show i₂ ∉ sf from fun h ↦ hi₂ ((hsf_mem i₂).mp h), ↓reduceIte] at this
    exact this
  linarith

/-- **Geometric multiplicity characterization of strong connectivity**: for a nonnegative
weight-balanced matrix `A : Matrix V V ℝ` on a nonempty finite vertex set `V`, `A` is strongly
connected if and only if `Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1`. -/
theorem isStronglyConnected_iff_finrank_ker_outLaplacian_eq_one [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) :
    A.IsStronglyConnected ↔ Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1 :=
  ⟨finrank_ker_toLin'_outLaplacian_eq_one hA,
    isStronglyConnected_of_finrank_ker_outLaplacian_eq_one hA hbal⟩

/-- **Algebraic multiplicity characterization of strong connectivity**: for a nonnegative
weight-balanced matrix `A : Matrix V V ℝ` on a nonempty finite vertex set `V`, `A` is strongly
connected if and only if `0` is a simple root of `A.outLaplacian.charpoly`. -/
theorem isStronglyConnected_iff_rootMultiplicity_zero_outLaplacian [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) :
    A.IsStronglyConnected ↔ A.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
  refine ⟨rootMultiplicity_zero_charpoly_outLaplacian hA, fun hmult ↦ ?_⟩
  rw [isStronglyConnected_iff_finrank_ker_outLaplacian_eq_one hA hbal]
  have hle : Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le A.outLaplacian.toLin' 0
    rw [Module.End.eigenspace_zero, toLin'_apply', charpoly_mulVecLin, hmult] at h
    exact h
  have hones_ker : (fun _ : V ↦ (1 : ℝ)) ∈ LinearMap.ker A.outLaplacian.toLin' := by
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply]; exact outLaplacian_mulVec_const A 1
  have hones_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hge : 1 ≤ Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') := by
    calc 1 = Module.finrank ℝ (ℝ ∙ (fun _ : V ↦ (1 : ℝ))) :=
            (finrank_span_singleton hones_ne).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') :=
            Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hones_ker)
  omega

end SimpleZeroEigenvalue

/-! ### 2. Ascending Eigenvalues and Spectral Gap of `A.symOutLaplacian` -/

section SymOutLaplacianGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending eigenvalues $\lambda_0 \le \lambda_1 \le \dots \le \lambda_{|V|-1}$ of the
symmetric out-Laplacian `A.symOutLaplacian`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def outLaplacianSymAscEig (A : Matrix V V ℝ) :
    Fin (Fintype.card V) → ℝ :=
  fun i ↦ A.isHermitian_symOutLaplacian.eigenvalues₀ i.rev

/-- Definitional unfolding of `Matrix.outLaplacianSymAscEig`. -/
lemma outLaplacianSymAscEig_def (A : Matrix V V ℝ) :
    A.outLaplacianSymAscEig =
      fun i ↦ A.isHermitian_symOutLaplacian.eigenvalues₀ i.rev := rfl

/-- Pointwise evaluation of `Matrix.outLaplacianSymAscEig`. -/
@[simp, grind =]
lemma outLaplacianSymAscEig_apply (A : Matrix V V ℝ) (i : Fin (Fintype.card V)) :
    A.outLaplacianSymAscEig i = A.isHermitian_symOutLaplacian.eigenvalues₀ i.rev := rfl

/-- The ascending eigenvalues of `A.symOutLaplacian` are monotone. -/
theorem outLaplacianSymAscEig_mono (A : Matrix V V ℝ) :
    Monotone A.outLaplacianSymAscEig := fun _ _ hij ↦
  A.isHermitian_symOutLaplacian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue of `A.symOutLaplacian` is nonnegative for a nonnegative
weight-balanced matrix `A`. -/
theorem outLaplacianSymAscEig_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hbal : A.IsWeightBalanced) (i : Fin (Fintype.card V)) :
    0 ≤ A.outLaplacianSymAscEig i := by
  let hH := A.isHermitian_symOutLaplacian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hmem : A.outLaplacianSymAscEig i = hH.eigenvalues (e i.rev) := by
    simp [outLaplacianSymAscEig_apply, IsHermitian.eigenvalues, e]
  rw [hmem, hH.eigenvalues_eq]
  simpa only [RCLike.re_to_real, star_trivial] using
    (posSemidef_symOutLaplacian_of_isWeightBalanced hA hbal).dotProduct_mulVec_nonneg
      ⇑(hH.eigenvectorBasis (e i.rev))

/-- On a nonempty finite vertex set, the smallest ascending eigenvalue of `A.symOutLaplacian` is
`0` for any nonnegative weight-balanced matrix `A`. -/
theorem outLaplacianSymAscEig_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) :
    A.outLaplacianSymAscEig ⟨0, Fintype.card_pos⟩ = 0 := by
  let hH := A.isHermitian_symOutLaplacian
  have hge := outLaplacianSymAscEig_nonneg hA hbal ⟨0, Fintype.card_pos⟩
  have h0_mem : (0 : ℝ) ∈ Set.range hH.eigenvalues := by
    rw [← hH.spectrum_real_eq_range_eigenvalues]
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨fun _ ↦ (1 : ℝ), fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V)), by
      rw [zero_smul]; exact symOutLaplacian_mulVec_const hbal 1⟩
  obtain ⟨v, hv⟩ := h0_mem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hle : A.outLaplacianSymAscEig ⟨0, Fintype.card_pos⟩ ≤ hH.eigenvalues₀ j := by
    rw [outLaplacianSymAscEig_apply]
    exact hH.eigenvalues₀_antitone (by simp only [Fin.le_def, Fin.val_rev]; omega)
  have hj : hH.eigenvalues₀ j = 0 := hv
  linarith

/-- The spectral gap (algebraic connectivity) of `A.symOutLaplacian`: the second-smallest
eigenvalue when `2 ≤ Fintype.card V`, guarded to `0` when `Fintype.card V ≤ 1`. -/
noncomputable def outLaplacianSymGap (A : Matrix V V ℝ) : ℝ :=
  if h : 1 < Fintype.card V then
    A.outLaplacianSymAscEig ⟨1, h⟩
  else
    0

/-- Definitional unfolding of `Matrix.outLaplacianSymGap`. -/
lemma outLaplacianSymGap_def (A : Matrix V V ℝ) :
    A.outLaplacianSymGap =
      if h : 1 < Fintype.card V then A.outLaplacianSymAscEig ⟨1, h⟩ else 0 := rfl

/-- When `Fintype.card V ≤ 1`, `A.outLaplacianSymGap` evaluates to `0`. -/
@[simp, grind =]
theorem outLaplacianSymGap_of_card_le_one (A : Matrix V V ℝ) (h : Fintype.card V ≤ 1) :
    A.outLaplacianSymGap = 0 := by
  rw [outLaplacianSymGap_def, dite_eq_right (by omega)]

/-- For a nonnegative weight-balanced matrix `A`, `A.outLaplacianSymGap` is nonnegative. -/
theorem outLaplacianSymGap_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hbal : A.IsWeightBalanced) : 0 ≤ A.outLaplacianSymGap := by
  rw [outLaplacianSymGap_def]
  split_ifs with h
  · exact outLaplacianSymAscEig_nonneg hA hbal ⟨1, h⟩
  · exact le_rfl

/-- For a nonnegative weight-balanced matrix `A` on a finite vertex set with `2 ≤ Fintype.card V`,
the spectral gap `A.outLaplacianSymGap` is strictly positive whenever `A` is strongly connected. -/
theorem outLaplacianSymGap_pos_of_isStronglyConnected {A : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V) (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced)
    (hconn : A.IsStronglyConnected) : 0 < A.outLaplacianSymGap := by
  have h1 : 1 < Fintype.card V := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [outLaplacianSymGap_def, dite_eq_left h1]
  have hnn := outLaplacianSymAscEig_nonneg hA hbal ⟨1, h1⟩
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  let hH := A.isHermitian_symOutLaplacian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, h1⟩
  let v₀ : V := e i₀.rev
  let v₁ : V := e i₁.rev
  have hv_ne : v₀ ≠ v₁ := fun h ↦ by
    have hrev : i₀.rev = i₁.rev := e.injective h
    have hi : i₀ = i₁ := Fin.rev_injective hrev
    have := congrArg Fin.val hi
    simp [i₀, i₁] at this
  have hlam0 : hH.eigenvalues v₀ = 0 := by
    have h := outLaplacianSymAscEig_zero hA hbal
    simpa [outLaplacianSymAscEig_apply, IsHermitian.eigenvalues, v₀, i₀, e] using h
  have hlam1 : hH.eigenvalues v₁ = 0 := by
    simpa [outLaplacianSymAscEig_apply, IsHermitian.eigenvalues, v₁, i₁, e] using h0.symm
  have hker0 : A.symOutLaplacian *ᵥ ⇑(hH.eigenvectorBasis v₀) = 0 := by
    rw [hH.mulVec_eigenvectorBasis v₀, hlam0, zero_smul]
  have hker1 : A.symOutLaplacian *ᵥ ⇑(hH.eigenvectorBasis v₁) = 0 := by
    rw [hH.mulVec_eigenvectorBasis v₁, hlam1, zero_smul]
  obtain ⟨c₀, hc₀⟩ := eq_const_of_symOutLaplacian_mulVec_eq_zero hA hbal hconn hker0
  obtain ⟨c₁, hc₁⟩ := eq_const_of_symOutLaplacian_mulVec_eq_zero hA hbal hconn hker1
  have horth : ⟪hH.eigenvectorBasis v₀, hH.eigenvectorBasis v₁⟫_ℝ = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hv_ne
  have hnorm0 : ‖hH.eigenvectorBasis v₀‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.orthonormal.1 v₀, one_pow]
  have hnorm1 : ‖hH.eigenvectorBasis v₁‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.orthonormal.1 v₁, one_pow]
  have hc0_ne : c₀ ≠ 0 := fun h ↦ by
    rw [EuclideanSpace.norm_sq_eq] at hnorm0
    have hval : ∀ x : V, (hH.eigenvectorBasis v₀ : V → ℝ) x = 0 := fun x ↦ by
      rw [hc₀, h]
    simp [hval] at hnorm0
  have hc1_ne : c₁ ≠ 0 := fun h ↦ by
    rw [EuclideanSpace.norm_sq_eq] at hnorm1
    have hval : ∀ x : V, (hH.eigenvectorBasis v₁ : V → ℝ) x = 0 := fun x ↦ by
      rw [hc₁, h]
    simp [hval] at hnorm1
  rw [PiLp.inner_apply] at horth
  have hsum : ∑ x : V, c₁ * c₀ = 0 := by
    refine Eq.trans ?_ horth
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h0x : (hH.eigenvectorBasis v₀) x = c₀ := congrFun hc₀ x
    have h1x : (hH.eigenvectorBasis v₁) x = c₁ := congrFun hc₁ x
    simp [h0x, h1x]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : c₁ * c₀ = 0 := (mul_eq_zero.mp hsum).resolve_left hcard_pos.ne'
  rcases mul_eq_zero.mp hprod with h | h
  · exact hc1_ne h
  · exact hc0_ne h

/-- **Minimum positive eigenvalue characterization**: for a nonnegative, weight-balanced, strongly
connected matrix `A` on a finite vertex set with `2 ≤ Fintype.card V`, `A.outLaplacianSymGap` is
the least strictly positive eigenvalue of `A.symOutLaplacian`. -/
theorem isLeast_outLaplacianSymGap_pos_eigenvalues {A : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V) (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced)
    (hconn : A.IsStronglyConnected) :
    IsLeast {μ : ℝ | 0 < μ ∧ μ ∈ Set.range A.isHermitian_symOutLaplacian.eigenvalues}
      A.outLaplacianSymGap := by
  have h1 : 1 < Fintype.card V := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let hH := A.isHermitian_symOutLaplacian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨⟨outLaplacianSymGap_pos_of_isStronglyConnected hcard hA hbal hconn, ?_⟩, ?_⟩
  · refine ⟨e (⟨1, h1⟩ : Fin (Fintype.card V)).rev, ?_⟩
    rw [outLaplacianSymGap_def, dite_eq_left h1, outLaplacianSymAscEig_apply]
    simp [IsHermitian.eigenvalues, e]
  · rintro μ ⟨hμ_pos, ⟨v, rfl⟩⟩
    let j : Fin (Fintype.card V) := (e.symm v).rev
    have hv_eq : hH.eigenvalues v = A.outLaplacianSymAscEig j := by
      simp [outLaplacianSymAscEig_apply, IsHermitian.eigenvalues, j, e]
    rw [hv_eq] at hμ_pos ⊢
    have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by
      rw [h, outLaplacianSymAscEig_zero hA hbal] at hμ_pos
      exact lt_irrefl 0 hμ_pos
    have hj_ge1 : (⟨1, h1⟩ : Fin (Fintype.card V)) ≤ j := by
      change 1 ≤ j.val
      have : j.val ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
      omega
    rw [outLaplacianSymGap_def, dite_eq_left h1]
    exact outLaplacianSymAscEig_mono A hj_ge1

/-- **Scalar Rayleigh quotient bound**: for a nonnegative weight-balanced matrix `A : Matrix V V ℝ`,
every mean-zero vector `x : V → ℝ` (`∑ i, x i = 0`) satisfies
`A.outLaplacianSymGap * (∑ i, x i ^ 2) ≤ x ⬝ᵥ A.outLaplacian *ᵥ x`. -/
theorem outLaplacianSymGap_mul_sum_sq_le_dotProduct_outLaplacian {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {x : V → ℝ} (hx : ∑ i, x i = 0) :
    A.outLaplacianSymGap * (∑ i, x i ^ 2) ≤ x ⬝ᵥ A.outLaplacian *ᵥ x := by
  by_cases hcard : 1 < Fintype.card V
  · rw [← dotProduct_symOutLaplacian_mulVec]
    set n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let hH := A.isHermitian_symOutLaplacian
    let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
    let S : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A.symOutLaplacian
    have hS_symm : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have hS_ones : S ones = 0 := PiLp.ext fun i ↦ by
      simpa [S, Matrix.toLpLin_apply, ones] using congrFun (symOutLaplacian_mulVec_const hbal 1) i
    have hW_inv : ∀ v ∈ W, S v ∈ W := fun v hv ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
      rw [hS_symm v ones, hS_ones, inner_zero_right]
    let SW : W →ₗ[ℝ] W := S.restrict hW_inv
    have hSW_symm : SW.IsSymmetric := hS_symm.restrict_invariant hW_inv
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hones_ne : ones ≠ 0 := fun h0 ↦ by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hv₀ := congrFun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
    have hm : Module.finrank ℝ W = n - 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
      rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
      change 1 + Module.finrank ℝ W = n at hadd; omega
    let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hSW_symm.eigenvectorBasis hm
    let lamW : Fin (n - 1) → ℝ := hSW_symm.eigenvalues hm
    have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
      let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
      have hpsd :=
        (posSemidef_symOutLaplacian_of_isWeightBalanced hA hbal).dotProduct_mulVec_nonneg u
      have heig : A.symOutLaplacian *ᵥ u = lamW j • u :=
        congrArg WithLp.ofLp (congrArg Subtype.val (hSW_symm.apply_eigenvectorBasis hm j))
      have hu1 : u ⬝ᵥ u = 1 := by
        have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
          change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hnorm
        simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
      simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
    let c : ℝ := 1 / Real.sqrt (n : ℝ)
    let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
      if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
    let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
    have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
    have hB_orth : Orthonormal ℝ Bvec := by
      rw [orthonormal_iff_ite]; intro i j
      by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
      · simp only [Bvec, hi, hj, ↓reduceDIte]
        have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
        simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).property, mul_zero]
      · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
        have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).property
        simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
          star_trivial, horth, mul_zero]
      · have heq : i = j := Fin.ext (by omega)
        simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, hones_sq, c]
        have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp; rw [Real.sq_sqrt hn_pos.le]
    let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
      OrthonormalBasis.mk hB_orth
        (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
    have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
    have hBeig : ∀ k : Fin n, A.symOutLaplacian *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
      rw [hBk k]
      by_cases hk : k.val < n - 1
      · simp only [Bvec, lam, hk, ↓reduceDIte]
        exact congrArg WithLp.ofLp (congrArg Subtype.val
          (hSW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
      · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
        exact congrArg WithLp.ofLp (show S (c • ones) = 0 by rw [map_smul, hS_ones, smul_zero])
    have hlam_anti : Antitone lam := fun i j hij ↦ by
      by_cases hj : j.val < n - 1
      · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
        simp only [lam, hi, hj, ↓reduceDIte]
        exact hSW_symm.eigenvalues_antitone hm (by exact hij)
      · by_cases hi : i.val < n - 1
        · simp only [lam, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
        · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
    have heig0 : hH.eigenvalues₀ = lam := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin n)
      let B' := B.reindex e
      have hS_std :
          LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
            (EuclideanSpace.basisFun V ℝ).toBasis S = A.symOutLaplacian := by
        ext i j
        simp [LinearMap.toMatrix_apply, S, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply]
      have hS_B' :
          LinearMap.toMatrix B'.toBasis B'.toBasis S = Matrix.diagonal (lam ∘ e.symm) := by
        ext i j
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
        have hSj : S (B' j) = lam (e.symm j) • B' j := by
          apply PiLp.ext; intro v
          simp only [B', OrthonormalBasis.reindex_apply, S, Matrix.toLpLin_apply, PiLp.smul_apply,
            smul_eq_mul, WithLp.ofLp_toLp]
          exact congrFun (hBeig (e.symm j)) v
        rw [hSj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
        by_cases hij : i = j <;> simp [hij]
      have hchar :
          A.symOutLaplacian.charpoly = ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k)) := by
        have h1 : A.symOutLaplacian.charpoly = S.charpoly := by
          rw [← hS_std, LinearMap.charpoly_toMatrix]
        have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = S.charpoly := by
          rw [← hS_B', LinearMap.charpoly_toMatrix]
        rw [h1, ← h2, Matrix.charpoly_diagonal]
        exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
      have hroots : A.symOutLaplacian.charpoly.roots = Multiset.map lam Finset.univ.val := by
        rw [hchar, Polynomial.roots_prod]
        · simp
        · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
      have hsort :
          (A.symOutLaplacian.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
        rw [hroots]
        simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
          RCLike.re_to_real, Multiset.coe_sort]
        apply List.mergeSort_of_pairwise
        simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
        exact hlam_anti.sortedGE_ofFn
      exact List.ofFn_inj.mp (hH.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
    have hgap_eq : A.outLaplacianSymGap = lamW ⟨n - 2, by omega⟩ := by
      rw [outLaplacianSymGap_def, dite_eq_left hcard, outLaplacianSymAscEig_apply, heig0]
      have hrev_val : (⟨1, hcard⟩ : Fin n).rev.val = n - 2 := by simp [Fin.val_rev]
      have hlt : (⟨1, hcard⟩ : Fin n).rev.val < n - 1 := by omega
      simp only [lam, hlt, ↓reduceDIte]
      congr 1
    let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have hxW : xE ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
      simpa [xE, ones] using hx
    let xW : W := ⟨xE, hxW⟩
    have hnorm : ∑ i : V, x i ^ 2 = ∑ j : Fin (n - 1), (bW.repr xW j) ^ 2 := by
      calc ∑ i : V, x i ^ 2 = ‖xE‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [xE]
        _ = ‖xW‖ ^ 2 := rfl
        _ = ‖bW.repr xW‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ = ∑ j : Fin (n - 1), (bW.repr xW j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    have hrepr_S : ∀ j : Fin (n - 1), bW.repr (SW xW) j = lamW j * bW.repr xW j := fun j ↦ by
      rw [bW.repr_apply_apply, bW.repr_apply_apply]
      calc ⟪bW j, SW xW⟫_ℝ = ⟪SW (bW j), xW⟫_ℝ := (hSW_symm (bW j) xW).symm
        _ = ⟪(lamW j : ℝ) • bW j, xW⟫_ℝ := by
              rw [show SW (bW j) = lamW j • bW j from hSW_symm.apply_eigenvectorBasis hm j]
        _ = lamW j * ⟪bW j, xW⟫_ℝ := by
              rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have hquad :
        x ⬝ᵥ A.symOutLaplacian *ᵥ x = ∑ j : Fin (n - 1), lamW j * (bW.repr xW j) ^ 2 := by
      calc x ⬝ᵥ A.symOutLaplacian *ᵥ x = ⟪xE, S xE⟫_ℝ := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
              rfl
        _ = ⟪xW, SW xW⟫_ℝ := rfl
        _ = ⟪bW.repr xW, bW.repr (SW xW)⟫_ℝ := (bW.repr.inner_map_map _ _).symm
        _ = ∑ j : Fin (n - 1), lamW j * (bW.repr xW j) ^ 2 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
              simp only [dotProduct, hrepr_S]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hgap_eq, hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : lamW ⟨n - 2, by omega⟩ ≤ lamW j :=
      hSW_symm.eigenvalues_antitone hm (show j ≤ ⟨n - 2, by omega⟩ from by
        change j.val ≤ n - 2; omega)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [outLaplacianSymGap_of_card_le_one A (by omega), zero_mul,
      ← dotProduct_symOutLaplacian_mulVec]
    simpa [star_trivial] using
      (posSemidef_symOutLaplacian_of_isWeightBalanced hA hbal).dotProduct_mulVec_nonneg x

/-- **Vector-valued (Kronecker) Rayleigh quotient bound on `EuclideanSpace ℝ (Fin M)`**: for a
nonnegative weight-balanced matrix `A : Matrix V V ℝ`, every zero-sum family
`σ : V → EuclideanSpace ℝ (Fin M)` satisfies
`A.outLaplacianSymGap * (∑ i, ‖σ i‖ ^ 2) ≤ ∑ i, ⟪σ i, ∑ j, A i j • (σ i - σ j)⟫_ℝ`. -/
theorem outLaplacianSymGap_mul_sum_norm_sq_le_euclidean {M : ℕ} {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced)
    {σ : V → EuclideanSpace ℝ (Fin M)} (hσ : ∑ i, σ i = 0) :
    A.outLaplacianSymGap * (∑ i, ‖σ i‖ ^ 2) ≤
      ∑ i, ⟪σ i, ∑ j, A i j • (σ i - σ j)⟫_ℝ := by
  have hnorm : ∑ i : V, ‖σ i‖ ^ 2 = ∑ k : Fin M, ∑ i : V, (σ i k) ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_comm
  have hdir :
      ∑ i : V, ⟪σ i, ∑ j : V, A i j • (σ i - σ j)⟫_ℝ =
        ∑ k : Fin M, (fun i ↦ σ i k) ⬝ᵥ A.outLaplacian *ᵥ (fun i ↦ σ i k) := by
    rw [sum_inner_dirichlet_eq hbal]
    have hsq :
        ∑ i : V, ∑ j : V, A i j * ‖σ i - σ j‖ ^ 2 =
          ∑ k : Fin M, ∑ i : V, ∑ j : V, A i j * (σ i k - σ j k) ^ 2 := by
      have hcoord : ∀ i j : V,
          A i j * ‖σ i - σ j‖ ^ 2 = ∑ k : Fin M, A i j * (σ i k - σ j k) ^ 2 := fun i j ↦ by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      simp_rw [hcoord]
      calc ∑ i : V, ∑ j : V, ∑ k : Fin M, A i j * (σ i k - σ j k) ^ 2
          = ∑ i : V, ∑ k : Fin M, ∑ j : V, A i j * (σ i k - σ j k) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin M, ∑ i : V, ∑ j : V, A i j * (σ i k - σ j k) ^ 2 :=
              Finset.sum_comm
    rw [hsq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (dotProduct_outLaplacian_mulVec_eq_dirichlet hbal _).symm
  rw [hnorm, hdir, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hσk : ∑ i : V, σ i k = 0 := by
    simpa [WithLp.ofLp_sum] using congrFun (congrArg WithLp.ofLp hσ) k
  exact outLaplacianSymGap_mul_sum_sq_le_dotProduct_outLaplacian hA hbal hσk

/-- **Vector-valued (Kronecker) Rayleigh quotient bound on arbitrary finite-dimensional real inner
product spaces `E`**: for a nonnegative weight-balanced matrix `A : Matrix V V ℝ`, every zero-sum
family `σ : V → E` satisfies
`A.outLaplacianSymGap * (∑ i, ‖σ i‖ ^ 2) ≤ ∑ i, ⟪σ i, ∑ j, A i j • (σ i - σ j)⟫_ℝ`. -/
theorem outLaplacianSymGap_mul_sum_norm_sq_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {σ : V → E} (hσ : ∑ i, σ i = 0) :
    A.outLaplacianSymGap * (∑ i, ‖σ i‖ ^ 2) ≤
      ∑ i, ⟪σ i, ∑ j, A i j • (σ i - σ j)⟫_ℝ := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let τ : V → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun i ↦ b.repr (σ i)
  have hτ : ∑ i : V, τ i = 0 := by
    change ∑ i : V, b.repr (σ i) = 0
    rw [← map_sum, hσ, map_zero]
  have hnorm : ∑ i : V, ‖σ i‖ ^ 2 = ∑ i : V, ‖τ i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [τ]
  have hinner :
      ∑ i : V, ⟪σ i, ∑ j : V, A i j • (σ i - σ j)⟫_ℝ =
        ∑ i : V, ⟪τ i, ∑ j : V, A i j • (τ i - τ j)⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← b.repr.inner_map_map]
    congr 1
    simp [τ, map_sum, map_smul, map_sub]
  rw [hnorm, hinner]
  exact outLaplacianSymGap_mul_sum_norm_sq_le_euclidean hA hbal hτ

end SymOutLaplacianGap

/-! ### 3. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The directed `3`-cycle `directedCycle3` has exact symmetric out-Laplacian spectral gap
`3 / 2`. -/
theorem directedCycle3_outLaplacianSymGap_eq :
    directedCycle3.outLaplacianSymGap = (3 / 2 : ℝ) := by
  let C3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), -(2 : ℝ)⁻¹, -(2 : ℝ)⁻¹],
      ![-(2 : ℝ)⁻¹, 1, -(2 : ℝ)⁻¹],
      ![-(2 : ℝ)⁻¹, -(2 : ℝ)⁻¹, 1]]
  have hsym_eq : directedCycle3.symOutLaplacian = C3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C3, symOutLaplacian_apply, outWeight_def]
  have hchar :
      directedCycle3.symOutLaplacian.charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) ^ 2 := by
    rw [hsym_eq, Matrix.charpoly, Matrix.det_fin_three]
    have hc : ∀ i j : Fin 3,
        C3.charmatrix i j =
          if i = j then Polynomial.X - Polynomial.C (1 : ℝ) else Polynomial.C (2 : ℝ)⁻¹ :=
      fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [C3]
    simp only [Fin.isValue, hc, ↓reduceIte, Fin.reduceEq]
    have hp : ∀ a b c : ℝ,
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C a) -
        (Polynomial.X - Polynomial.C a) * Polynomial.C b * Polynomial.C b -
        Polynomial.C b * Polynomial.C b * (Polynomial.X - Polynomial.C a) +
        Polynomial.C b * Polynomial.C b * Polynomial.C b * 2 -
        Polynomial.C b * (Polynomial.X - Polynomial.C a) * Polynomial.C b =
        Polynomial.X ^ 3 - Polynomial.C (3 * a) * Polynomial.X ^ 2 +
          Polynomial.C (3 * a ^ 2 - 3 * b ^ 2) * Polynomial.X +
          Polynomial.C (-a ^ 3 + 3 * a * b ^ 2 + 2 * b ^ 3) := fun a b c ↦ by
      simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_neg, Polynomial.C_mul,
        Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    have hq : ∀ r : ℝ,
        Polynomial.X * (Polynomial.X - Polynomial.C r) ^ 2 =
          Polynomial.X ^ 3 - Polynomial.C (2 * r) * Polynomial.X ^ 2 +
          Polynomial.C (r ^ 2) * Polynomial.X := fun r ↦ by
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    calc (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) *
            (Polynomial.X - Polynomial.C (1 : ℝ)) -
          (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.C (2 : ℝ)⁻¹ * Polynomial.C (2 : ℝ)⁻¹ -
          Polynomial.C (2 : ℝ)⁻¹ * Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X - Polynomial.C (1 : ℝ)) +
          Polynomial.C (2 : ℝ)⁻¹ * Polynomial.C (2 : ℝ)⁻¹ * Polynomial.C (2 : ℝ)⁻¹ +
          Polynomial.C (2 : ℝ)⁻¹ * Polynomial.C (2 : ℝ)⁻¹ * Polynomial.C (2 : ℝ)⁻¹ -
          Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.C (2 : ℝ)⁻¹
        = Polynomial.X ^ 3 - Polynomial.C (3 * (1 : ℝ)) * Polynomial.X ^ 2 +
            Polynomial.C (3 * (1 : ℝ) ^ 2 - 3 * (2 : ℝ)⁻¹ ^ 2) * Polynomial.X +
            Polynomial.C (-(1 : ℝ) ^ 3 + 3 * (1 : ℝ) * (2 : ℝ)⁻¹ ^ 2 +
              2 * (2 : ℝ)⁻¹ ^ 3) := by
            have := hp (1 : ℝ) (2 : ℝ)⁻¹ 0
            linear_combination this
      _ = Polynomial.X ^ 3 - Polynomial.C (2 * (3 / 2 : ℝ)) * Polynomial.X ^ 2 +
            Polynomial.C ((3 / 2 : ℝ) ^ 2) * Polynomial.X := by norm_num
      _ = Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) ^ 2 := (hq (3 / 2 : ℝ)).symm
  have hroots :
      directedCycle3.symOutLaplacian.charpoly.roots = {(3 / 2 : ℝ), (3 / 2 : ℝ), 0} := by
    rw [hchar, sq, Polynomial.roots_mul, Polynomial.roots_mul]
    · simp only [Polynomial.roots_X, Polynomial.roots_X_sub_C]
      change 0 ::ₘ 3 / 2 ::ₘ {3 / 2} = 3 / 2 ::ₘ 3 / 2 ::ₘ {0}
      rw [Multiset.cons_swap 0 (3 / 2) {3 / 2}]
      congr 1
      exact Multiset.cons_swap 0 (3 / 2) ∅
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    · exact mul_ne_zero Polynomial.X_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
  have hsort := directedCycle3.isHermitian_symOutLaplacian.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hlist :
      (({(3 / 2 : ℝ), (3 / 2 : ℝ), 0} : Multiset ℝ).map RCLike.re).sort (· ≥ ·) =
        [(3 / 2 : ℝ), (3 / 2 : ℝ), 0] := by
    have hmap : ({(3 / 2 : ℝ), (3 / 2 : ℝ), 0} : Multiset ℝ).map RCLike.re =
        ([(3 / 2 : ℝ), (3 / 2 : ℝ), 0] : List ℝ) := by
      simp [RCLike.re_to_real]
      rfl
    rw [hmap, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, decide_eq_true_eq]
    norm_num
  rw [hlist] at hsort
  have h1 : directedCycle3.isHermitian_symOutLaplacian.eigenvalues₀ 1 = (3 / 2 : ℝ) := by
    have hget := congrArg (fun l : List ℝ ↦ l[1]?) hsort
    simp at hget
    exact hget.symm
  rw [outLaplacianSymGap_def,
    dite_eq_left (by decide : 1 < Fintype.card (Fin 3)),
    outLaplacianSymAscEig_apply]
  exact h1

/-- Non-vacuity witness: the asymmetric weight-balanced directed `3`-cycle `directedCycle3` has
strictly positive symmetric out-Laplacian spectral gap (`0 < directedCycle3.outLaplacianSymGap`). -/
theorem directedCycle3_outLaplacianSymGap_pos :
    0 < directedCycle3.outLaplacianSymGap := by
  rw [directedCycle3_outLaplacianSymGap_eq]
  norm_num

/-- Unbalanced `2`-vertex directed arc `0 → 1` with unit weight on `Fin 2`. -/
def unbalancedArcFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.unbalancedArcFin2`. -/
lemma unbalancedArcFin2_def :
    unbalancedArcFin2 = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.unbalancedArcFin2`. -/
@[simp, grind =]
theorem unbalancedArcFin2_apply (i j : Fin 2) :
    unbalancedArcFin2 i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Sharpness counterexample on `Fin 2`: `unbalancedArcFin2` is a nonnegative weight matrix whose
out-Laplacian has `0` as a simple root of its characteristic polynomial
(`unbalancedArcFin2.outLaplacian.charpoly.rootMultiplicity 0 = 1`), yet `unbalancedArcFin2` is
neither weight-balanced nor strongly connected. This witnesses that weight balance cannot be
dropped from the converse of `rootMultiplicity_zero_charpoly_outLaplacian`. -/
theorem unbalancedArcFin2_properties :
    unbalancedArcFin2.IsNonnegWeightMatrix ∧
      ¬ unbalancedArcFin2.IsWeightBalanced ∧
      ¬ unbalancedArcFin2.IsStronglyConnected ∧
      unbalancedArcFin2.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
  have hnn : unbalancedArcFin2.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [unbalancedArcFin2_apply]; split_ifs <;> norm_num
  have hnbal : ¬ unbalancedArcFin2.IsWeightBalanced := fun hb ↦ by
    have h0 := hb 0
    rw [outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two] at h0
    simp at h0
  have hnconn : ¬ unbalancedArcFin2.IsStronglyConnected := fun hc ↦ by
    rcases Relation.ReflTransGen.cases_head (hc 1 0) with h | ⟨k, hadj, _⟩
    · exact absurd h (by decide)
    · simp [supportDigraph_adj] at hadj
  let L2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 0]]
  have hL : unbalancedArcFin2.outLaplacian = L2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L2, outLaplacian_apply, outWeight_def]
  have hchar :
      unbalancedArcFin2.outLaplacian.charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [hL, Matrix.charpoly, Matrix.det_fin_two]
    have h00 : L2.charmatrix 0 0 = Polynomial.X - Polynomial.C (1 : ℝ) := by simp [L2]
    have h11 : L2.charmatrix 1 1 = Polynomial.X := by simp [L2]
    have h01 : L2.charmatrix 0 1 = Polynomial.C (1 : ℝ) := by simp [L2]
    have h10 : L2.charmatrix 1 0 = 0 := by simp [L2]
    rw [h00, h11, h01, h10]
    ring
  have hmult : unbalancedArcFin2.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
    have h0 : Polynomial.rootMultiplicity 0 (Polynomial.X - Polynomial.C (1 : ℝ)) = 0 := by
      rw [Polynomial.rootMultiplicity_X_sub_C]
      norm_num
    rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero
      (Polynomial.X_sub_C_ne_zero 1)), h0, add_zero,
      show (Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C (0 : ℝ) from by simp,
      Polynomial.rootMultiplicity_X_sub_C_self]
  exact ⟨hnn, hnbal, hnconn, hmult⟩

end Witnesses

end Matrix
