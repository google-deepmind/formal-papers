/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.Spectral.CompactPerturbation

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Positive Compact Spectral Decomposition, Weyl Perturbation, and Davis–Kahan Gap Stability

Ordered decreasing positive spectral decompositions for compact positive self-adjoint operators
on real Hilbert spaces, finite-rank orthogonal projections and truncated spectral pseudo-inverses,
Weyl's eigenvalue perturbation inequality, uniqueness of the decreasing eigenvalue sequence,
top-`K` spectral projection Davis–Kahan gap stability, spectral gap existence for nonzero
operators, and sharp $2 \times 2$ Euclidean space witnesses.

## Main declarations

* `ContinuousLinearMap.PositiveSpectralDecomposition`,
  `ContinuousLinearMap.exists_positiveSpectralDecomposition`, `ContinuousLinearMap.posEigval`,
  `ContinuousLinearMap.posEigval_def`, `ContinuousLinearMap.posEigval_eq_eigval`,
  `ContinuousLinearMap.posEigval_antitone`, `ContinuousLinearMap.posEigval_nonneg`,
  `ContinuousLinearMap.tendsto_posEigval_zero`.
* `ContinuousLinearMap.finiteRankOrthoProj`, `ContinuousLinearMap.finiteRankOrthoProj_def`,
  `ContinuousLinearMap.finiteRankOrthoProj_apply`,
  `ContinuousLinearMap.finiteRankOrthoProj_empty`,
  `ContinuousLinearMap.isSymmetric_finiteRankOrthoProj`,
  `ContinuousLinearMap.isSelfAdjoint_finiteRankOrthoProj`,
  `ContinuousLinearMap.isPositive_finiteRankOrthoProj`,
  `ContinuousLinearMap.isIdempotentElem_finiteRankOrthoProj`,
  `ContinuousLinearMap.norm_sq_finiteRankOrthoProj_add_norm_sq_sub`,
  `ContinuousLinearMap.norm_finiteRankOrthoProj_le_one`,
  `ContinuousLinearMap.norm_sub_finiteRankOrthoProj_le_one`,
  `ContinuousLinearMap.finiteRankSpectralInv`, `ContinuousLinearMap.finiteRankSpectralInv_def`,
  `ContinuousLinearMap.finiteRankSpectralInv_apply`,
  `ContinuousLinearMap.finiteRankSpectralInv_empty`,
  `ContinuousLinearMap.finiteRankSpectralInv_comp_eq`,
  `ContinuousLinearMap.norm_finiteRankSpectralInv_le`.
* `ContinuousLinearMap.abs_eigval_sub_le_norm`,
  `ContinuousLinearMap.PositiveSpectralDecomposition.eigval_unique`,
  `ContinuousLinearMap.PositiveSpectralDecomposition.rankPos_unique`,
  `ContinuousLinearMap.positive_eigenvalue_weyl_le`.
* `ContinuousLinearMap.norm_one_sub_finiteRankOrthoProj_apply_eigvec_le`,
  `ContinuousLinearMap.positive_eigenproj_davisKahan_le`,
  `ContinuousLinearMap.PositiveSpectralDecomposition.exists_spectralGap`,
  `ContinuousLinearMap.exists_positive_spectralGap`.
* `ContinuousLinearMap.isPositive_diagOpFin2`, `ContinuousLinearMap.posEigval_diagOpFin2`,
  `ContinuousLinearMap.diagOpFin2_weyl_sharpness_witness`,
  `ContinuousLinearMap.diagOpFin2_davisKahan_sharpness_witness`.

## References

* Siegfried Hörmann, Thomas Kuenzer, Gregory Rice, *Estimating the conditional distribution in
  functional regression problems*, arXiv:2105.01412 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Topology
open scoped ENNReal RealInnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Positive Spectral Decomposition and Decreasing Eigenvalue Enumeration -/

section PositiveDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Ordered decreasing positive spectral decomposition of a bounded linear operator `T` on a real
inner product space `H`, listing the strictly positive eigenvalues of `T` in antitone order with
multiplicity together with an orthonormal family of corresponding eigenvectors, padded by zeros
beyond `rankPos`. -/
structure PositiveSpectralDecomposition (T : H →L[ℝ] H) where
  /-- Number of strictly positive eigenvalues counted with multiplicity (possibly `⊤`). -/
  rankPos : ℕ∞
  /-- Decreasing nonnegative sequence of eigenvalues, padded by `0` at indices `≥ rankPos`. -/
  eigval : ℕ → ℝ
  /-- Associated sequence of unit orthonormal eigenvectors, padded by `0` at `≥ rankPos`. -/
  eigvec : ℕ → H
  /-- Eigenvalues are monotonically nonincreasing. -/
  antitone_eigval : Antitone eigval
  /-- Every eigenvalue in the sequence is nonnegative. -/
  eigval_nonneg : ∀ k : ℕ, 0 ≤ eigval k
  /-- Strict positivity of `eigval k` characterizes indices below `rankPos`. -/
  eigval_pos_iff : ∀ k : ℕ, 0 < eigval k ↔ (k : ℕ∞) < rankPos
  /-- Eigenvalues converge to zero. -/
  tendsto_eigval_zero : Tendsto eigval atTop (𝓝 0)
  /-- Eigenvectors at indices below `rankPos` have unit norm. -/
  eigvec_norm : ∀ k : ℕ, (k : ℕ∞) < rankPos → ‖eigvec k‖ = 1
  /-- Eigenvectors at indices at or above `rankPos` vanish. -/
  eigvec_zero_of_ge : ∀ k : ℕ, ¬ ((k : ℕ∞) < rankPos) → eigvec k = 0
  /-- Distinct eigenvectors in the sequence are pairwise orthogonal. -/
  eigvec_ortho : Pairwise fun j k ↦ ⟪eigvec j, eigvec k⟫_ℝ = 0
  /-- Each `eigvec k` is an eigenvector (or zero) for `eigval k`. -/
  apply_eigvec : ∀ k : ℕ, T (eigvec k) = eigval k • eigvec k
  /-- Spectral expansion of `T x`. -/
  hasSum_apply :
    ∀ x : H, HasSum (fun k : ℕ ↦ (eigval k * ⟪eigvec k, x⟫_ℝ) • eigvec k) (T x)
  /-- Spectral quadratic-form expansion of `⟪T x, x⟫_ℝ`. -/
  hasSum_inner_self :
    ∀ x : H, HasSum (fun k : ℕ ↦ eigval k * ⟪eigvec k, x⟫_ℝ ^ 2) ⟪T x, x⟫_ℝ
  /-- Bessel's inequality for the orthonormal eigenvector sequence. -/
  bessel : ∀ x : H, ∑' k : ℕ, ⟪eigvec k, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2

private lemma inner_sum_smul_ortho {ι : Type*} {v : ι → H}
    (hv : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (s : Finset ι) (a b : ι → ℝ) :
    ⟪∑ j ∈ s, a j • v j, ∑ k ∈ s, b k • v k⟫_ℝ = ∑ j ∈ s, a j * b j * ‖v j‖ ^ 2 := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq]; ring
  · intro k _ hkj; rw [hv hkj, mul_zero]
  · exact fun h ↦ absurd hj h

private lemma sum_inner_sq_le_norm_sq {v : ℕ → H}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ k : ℕ, ‖v k‖ ≤ 1)
    (s : Finset ℕ) (x : H) : ∑ k ∈ s, ⟪v k, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  let q : H := ∑ k ∈ s, ⟪v k, x⟫_ℝ • v k
  have hxq : ⟪x, q⟫_ℝ = ∑ k ∈ s, ⟪v k, x⟫_ℝ ^ 2 := by
    simp only [q, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (v k) x, sq]
  have hqq : ‖q‖ ^ 2 = ∑ k ∈ s, ⟪v k, x⟫_ℝ ^ 2 * ‖v k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_smul_ortho hv_ortho]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hqq_le : ‖q‖ ^ 2 ≤ ∑ k ∈ s, ⟪v k, x⟫_ℝ ^ 2 := by
    rw [hqq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hn : ‖v k‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hv_norm k) 2
    exact mul_le_of_le_one_right (sq_nonneg _) hn
  have hnonneg : 0 ≤ ‖x - q‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hnonneg
  linarith

namespace PositiveSpectralDecomposition

/-- Every eigenvector in a `PositiveSpectralDecomposition` has norm at most `1`. -/
theorem norm_eigvec_le_one {T : H →L[ℝ] H} (d : PositiveSpectralDecomposition T) (k : ℕ) :
    ‖d.eigvec k‖ ≤ 1 := by
  by_cases hk : (k : ℕ∞) < d.rankPos
  · exact (d.eigvec_norm k hk).le
  · rw [d.eigvec_zero_of_ge k hk, norm_zero]; exact zero_le_one

/-- Inner product of two eigenvectors in a `PositiveSpectralDecomposition`. -/
theorem inner_eigvec_eq_ite {T : H →L[ℝ] H} (d : PositiveSpectralDecomposition T) (j k : ℕ) :
    ⟪d.eigvec j, d.eigvec k⟫_ℝ = if j = k then ‖d.eigvec j‖ ^ 2 else 0 := by
  split_ifs with hjk
  · subst hjk; exact real_inner_self_eq_norm_sq _
  · exact d.eigvec_ortho hjk

/-- Squared Fourier coefficients along `d.eigvec` are summable for every `x : H`. -/
theorem summable_inner_sq {T : H →L[ℝ] H} (d : PositiveSpectralDecomposition T) (x : H) :
    Summable fun k : ℕ ↦ ⟪d.eigvec k, x⟫_ℝ ^ 2 :=
  summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦
    sum_inner_sq_le_norm_sq d.eigvec_ortho d.norm_eigvec_le_one s x

/-- Eigenvalues at indices `≥ d.rankPos` vanish. -/
theorem eigval_eq_zero_of_ge {T : H →L[ℝ] H} (d : PositiveSpectralDecomposition T) {k : ℕ}
    (hk : ¬ ((k : ℕ∞) < d.rankPos)) : d.eigval k = 0 :=
  le_antisymm (not_lt.mp fun h ↦ hk ((d.eigval_pos_iff k).mp h)) (d.eigval_nonneg k)

end PositiveSpectralDecomposition

private lemma positive_eigen_enumeration_aux {ι : Type*} (nu : ι → ℝ)
    (hfin : ∀ {c : ℝ}, 0 < c → {x : ι | c ≤ nu x}.Finite) :
    ∃ (rankPos : ℕ∞) (e : {k : ℕ // (k : ℕ∞) < rankPos} ≃ {x : ι // 0 < nu x}),
      ∀ j k : {k : ℕ // (k : ℕ∞) < rankPos}, j.val ≤ k.val → nu (e k).val ≤ nu (e j).val := by
  classical
  let sPos : Set ι := {x : ι | 0 < nu x}
  have hcount_set : sPos.Countable := by
    have hfin_nat (n : ℕ) : {x : ι | (1 : ℝ) / (n + 1) ≤ nu x}.Finite := hfin (by positivity)
    refine (Set.countable_iUnion fun n ↦ (hfin_nat n).countable).mono fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_ofPred_eq.mp hx)
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have : Countable sPos := hcount_set.to_subtype
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat sPos
  let key : sPos → ℝ ×ₗ ℕ := fun x ↦ toLex (-nu x.val, idx x)
  have hkey_inj : Function.Injective key := fun x y h ↦
    hidx (Prod.ext_iff.mp (toLex.injective h)).2
  have hkey_le {x y : sPos} (h : key x ≤ key y) : nu y.val ≤ nu x.val := by
    have h1 : -nu x.val ≤ -nu y.val := Prod.Lex.monotone_fst _ _ h
    linarith
  have hfin_lt (x : sPos) : {y : sPos | key y < key x}.Finite :=
    ((hfin x.property).preimage Subtype.coe_injective.injOn).subset fun _ hy ↦ hkey_le hy.le
  let rk : sPos → ℕ := fun x ↦ {y : sPos | key y < key x}.ncard
  have hrk_lt {x y : sPos} (h : key x < key y) : rk x < rk y :=
    Set.ncard_lt_ncard ⟨fun _ hz ↦ hz.trans h, fun hsub ↦ lt_irrefl (key x) (hsub h)⟩ (hfin_lt y)
  have hrk_le {x y : sPos} (h : rk x ≤ rk y) : key x ≤ key y :=
    le_of_not_gt fun hlt ↦ (hrk_lt hlt).not_ge h
  have hrk_inj : Function.Injective rk := fun _ _ h ↦
    hkey_inj (le_antisymm (hrk_le h.le) (hrk_le h.ge))
  have hrk_down (x : sPos) {m : ℕ} (hm : m < rk x) : ∃ y : sPos, rk y = m := by
    let S : Set sPos := {y : sPos | key y < key x}
    have hS : S.Finite := hfin_lt x
    let A : Finset (ℝ ×ₗ ℕ) := hS.toFinset.image key
    have hAcard : A.card = rk x := by
      rw [Finset.card_image_of_injective _ hkey_inj, ← Set.ncard_eq_toFinset_card S hS]
    let hmA : m < A.card := hm.trans_eq hAcard.symm
    let eA := A.orderIsoOfFin rfl
    let z : A := eA ⟨m, hmA⟩
    obtain ⟨y, hyS, hyz⟩ := Finset.mem_image.mp z.property
    refine ⟨y, ?_⟩
    have hyx : key y < key x := (Set.Finite.mem_toFinset hS).mp hyS
    have himg : key '' {u : sPos | key u < key y} = ↑(A.filter (· < z.val)) := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, A]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Finset.mem_image.mpr ⟨u, (Set.Finite.mem_toFinset hS).mpr (hu.trans hyx), rfl⟩,
          hyz ▸ hu⟩
      · rintro ⟨hw, hwz⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨u, hyz.symm ▸ hwz, rfl⟩
    rw [show rk y = (A.filter (· < z.val)).card from by
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ hkey_inj]]
    have hbij : (Finset.univ.filter (fun i : Fin A.card ↦ i.val < m)).card =
        (A.filter (· < z.val)).card := by
      refine Finset.card_bij (fun i _ ↦ (eA i).val)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(eA i).property, eA.strictMono
          (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ eA.injective (Subtype.ext h)) fun w hw ↦ ?_
      obtain ⟨hwA, hwz⟩ := Finset.mem_filter.mp hw
      refine ⟨eA.symm ⟨w, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change eA.symm ⟨w, hwA⟩ < ⟨m, hmA⟩
      rw [← eA.lt_iff_lt, eA.apply_symm_apply]
      exact hwz
    rw [← hbij]
    have hcard_lt : Finset.univ.filter (fun i : Fin A.card ↦ i.val < m) =
        Finset.image (Fin.castLE hmA.le) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hcard_lt, Finset.card_image_of_injective _ (Fin.castLE_injective hmA.le),
      Finset.card_univ, Fintype.card_fin]
  by_cases hfinPos : Finite sPos
  · let : Fintype sPos := Fintype.ofFinite sPos
    let N : ℕ := Fintype.card sPos
    have hrk_lt_N (x : sPos) : rk x < N := by
      have hssub : {y : sPos | key y < key x} ⊂ Set.univ :=
        ⟨Set.subset_univ _, fun h ↦ lt_irrefl (key x) (h (Set.mem_univ x))⟩
      simpa [rk, N, Set.ncard_univ] using Set.ncard_lt_ncard hssub Set.finite_univ
    let f : sPos → Fin N := fun x ↦ ⟨rk x, hrk_lt_N x⟩
    let eFin : sPos ≃ Fin N :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun _ _ h ↦ hrk_inj (congrArg Fin.val h), by simp [N]⟩)
    let eSub : {k : ℕ // (k : ℕ∞) < (N : ℕ∞)} ≃ Fin N :=
      ⟨fun k ↦ ⟨k.val, Nat.cast_lt.mp k.property⟩, fun k ↦ ⟨k.val, Nat.cast_lt.mpr k.isLt⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e := eSub.trans eFin.symm
    refine ⟨(N : ℕ∞), e, fun j k hjk ↦ hkey_le (hrk_le ?_)⟩
    have hjv : rk (e j) = j.val := congrArg Fin.val (eFin.apply_symm_apply _)
    have hkv : rk (e k) = k.val := congrArg Fin.val (eFin.apply_symm_apply _)
    rw [hjv, hkv]; exact hjk
  · have hrk_surj : Function.Surjective rk := by
      intro m
      by_contra hm
      have hlt : ∀ x : sPos, rk x < m := fun x ↦ by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exact hm ⟨x, heq.symm⟩
        · exact hm (hrk_down x hgt)
      exact hfinPos (Finite.of_injective (fun x : sPos ↦ (⟨rk x, hlt x⟩ : Fin m))
        fun _ _ h ↦ hrk_inj (congrArg Fin.val h))
    let eNat : sPos ≃ ℕ := Equiv.ofBijective rk ⟨hrk_inj, hrk_surj⟩
    let eSub : {k : ℕ // (k : ℕ∞) < ⊤} ≃ ℕ :=
      ⟨fun k ↦ k.val, fun k ↦ ⟨k, ENat.natCast_lt_top k⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e := eSub.trans eNat.symm
    have hrk_e (m : {k : ℕ // (k : ℕ∞) < ⊤}) : rk (e m) = m.val := by
      dsimp only [e, eSub]; exact eNat.apply_symm_apply m.val
    refine ⟨⊤, e, fun j k hjk ↦ hkey_le (hrk_le ?_)⟩
    rw [hrk_e j, hrk_e k]; exact hjk

/-- **Spectral decomposition theorem for compact positive operators.** Every compact positive
self-adjoint operator `T` on a real Hilbert space admits an ordered decreasing positive spectral
decomposition. -/
theorem exists_positiveSpectralDecomposition [CompleteSpace H] {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTp : T.IsPositive) :
    Nonempty (PositiveSpectralDecomposition T) := by
  classical
  obtain ⟨s, b, nu, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hTc hTp.isSymmetric
  have hTb (x : s) : T (b x) = nu x • b x := hb ▸ Module.End.mem_eigenspace_iff.mp (hev x).1
  have hnu_nonneg (x : s) : 0 ≤ nu x := by
    have h := hTp.inner_nonneg_left (b x)
    rwa [hTb x, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 x,
      one_pow, mul_one] at h
  have hfin {c : ℝ} (hc : 0 < c) : {x : s | c ≤ nu x}.Finite := by
    refine (b.orthonormal.finite_setOf_le_norm_apply hTc hc).subset fun x hx ↦ ?_
    rwa [Set.mem_ofPred_eq, hTb x, norm_smul, b.orthonormal.1 x, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hnu_nonneg x)]
  obtain ⟨rankPos, e, he_anti⟩ := positive_eigen_enumeration_aux nu hfin
  let eigval : ℕ → ℝ := fun k ↦ if hk : (k : ℕ∞) < rankPos then nu (e ⟨k, hk⟩).val else 0
  let eigvec : ℕ → H := fun k ↦ if hk : (k : ℕ∞) < rankPos then b (e ⟨k, hk⟩).val else 0
  have heigval_nonneg (k : ℕ) : 0 ≤ eigval k := by
    dsimp only [eigval]; split_ifs with hk <;> [exact (e ⟨k, hk⟩).property.le; exact le_rfl]
  have heigval_pos_iff (k : ℕ) : 0 < eigval k ↔ (k : ℕ∞) < rankPos := by
    dsimp only [eigval]
    split_ifs with hk
    · exact ⟨fun _ ↦ hk, fun _ ↦ (e ⟨k, hk⟩).property⟩
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hk⟩
  have hantitone : Antitone eigval := fun j k hjk ↦ by
    by_cases hk : (k : ℕ∞) < rankPos
    · have hj : (j : ℕ∞) < rankPos := lt_of_le_of_lt (Nat.cast_le.mpr hjk) hk
      simp only [eigval, hj, hk, ↓reduceDIte]
      exact he_anti ⟨j, hj⟩ ⟨k, hk⟩ hjk
    · simp only [eigval, hk, ↓reduceDIte]; exact heigval_nonneg j
  have htendsto : Tendsto eigval atTop (𝓝 0) := by
    refine tendsto_order.2
      ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (heigval_nonneg k), fun ε hε ↦ ?_⟩
    have hfin_sub : {j : {k : ℕ // (k : ℕ∞) < rankPos} | ε ≤ nu (e j).val}.Finite :=
      (hfin hε).preimage fun _ _ _ _ h ↦ e.injective (Subtype.ext h)
    have hfin_k : {k : ℕ | ε ≤ eigval k}.Finite := by
      refine (hfin_sub.image Subtype.val).subset fun k hk ↦ ?_
      have hkr : (k : ℕ∞) < rankPos := (heigval_pos_iff k).mp (hε.trans_le hk)
      exact ⟨⟨k, hkr⟩, by simpa [eigval, hkr] using hk, rfl⟩
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    simpa only [not_lt] using hfin_k
  have heigvec_norm (k : ℕ) (hk : (k : ℕ∞) < rankPos) : ‖eigvec k‖ = 1 := by
    simp only [eigvec, hk, ↓reduceDIte]; exact b.orthonormal.1 _
  have heigvec_zero (k : ℕ) (hk : ¬ ((k : ℕ∞) < rankPos)) : eigvec k = 0 := by
    simp only [eigvec, hk, ↓reduceDIte]
  have heigvec_ortho : Pairwise fun j k ↦ ⟪eigvec j, eigvec k⟫_ℝ = 0 := by
    intro j k hjk
    by_cases hj : (j : ℕ∞) < rankPos <;> by_cases hk : (k : ℕ∞) < rankPos
    · simp only [eigvec, hj, hk, ↓reduceDIte]
      exact b.orthonormal.2 fun heq ↦ hjk (congrArg Subtype.val (e.injective (Subtype.ext heq)))
    · simp [eigvec, hk]
    · simp [eigvec, hj]
    · simp [eigvec, hj]
  have happly_eigvec (k : ℕ) : T (eigvec k) = eigval k • eigvec k := by
    by_cases hk : (k : ℕ∞) < rankPos
    · simp only [eigvec, eigval, hk, ↓reduceDIte]; exact hTb _
    · simp only [eigvec, eigval, hk, ↓reduceDIte, map_zero, smul_zero]
  have hhasSum_apply (x : H) :
      HasSum (fun k : ℕ ↦ (eigval k * ⟪eigvec k, x⟫_ℝ) • eigvec k) (T x) := by
    have hsum_s : HasSum (fun z : s ↦ (nu z * ⟪b z, x⟫_ℝ) • b z) (T x) :=
      (hasSum_smul_repr_of_apply_eq_smul T b nu hTb x).congr_fun fun z ↦ by
        rw [b.repr_apply_apply, smul_smul]
    have hsum_sPos :
        HasSum (fun z : {z : s // 0 < nu z} ↦ (nu z.val * ⟪b z.val, x⟫_ℝ) • b z.val) (T x) := by
      refine (hasSum_subtype_iff_of_support_subset (s := {z : s | 0 < nu z}) ?_).mpr hsum_s
      intro z hz
      rw [Function.mem_support, ne_eq] at hz
      by_contra hnpos
      exact hz (by simp [le_antisymm (not_lt.mp hnpos) (hnu_nonneg z)])
    have hsum_sub : HasSum (fun j : {k : ℕ // (k : ℕ∞) < rankPos} ↦
        (eigval j.val * ⟪eigvec j.val, x⟫_ℝ) • eigvec j.val) (T x) :=
      ((e.hasSum_iff).mpr hsum_sPos).congr_fun fun j ↦ by
        simp only [eigval, eigvec, j.property, ↓reduceDIte, Function.comp_apply]
    refine (hasSum_subtype_iff_of_support_subset (s := {k : ℕ | (k : ℕ∞) < rankPos}) ?_).mp
      hsum_sub
    intro k hk
    rw [Function.mem_support, ne_eq] at hk
    by_contra hge
    exact hk (by rw [heigvec_zero k hge, inner_zero_left, mul_zero, zero_smul])
  have hhasSum_inner (x : H) :
      HasSum (fun k : ℕ ↦ eigval k * ⟪eigvec k, x⟫_ℝ ^ 2) ⟪T x, x⟫_ℝ := by
    have h := (innerSL ℝ x).hasSum (hhasSum_apply x)
    rw [innerSL_apply_apply, real_inner_comm] at h
    refine h.congr_fun fun k ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm x (eigvec k)]; ring
  have hbessel (x : H) : ∑' k : ℕ, ⟪eigvec k, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hn (k : ℕ) : ‖eigvec k‖ ≤ 1 := by
      by_cases hk : (k : ℕ∞) < rankPos
      · exact (heigvec_norm k hk).le
      · rw [heigvec_zero k hk, norm_zero]; exact zero_le_one
    exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦
      sum_inner_sq_le_norm_sq heigvec_ortho hn F x
  exact ⟨{
    rankPos := rankPos, eigval := eigval, eigvec := eigvec,
    antitone_eigval := hantitone, eigval_nonneg := heigval_nonneg,
    eigval_pos_iff := heigval_pos_iff, tendsto_eigval_zero := htendsto,
    eigvec_norm := heigvec_norm, eigvec_zero_of_ge := heigvec_zero,
    eigvec_ortho := heigvec_ortho, apply_eigvec := happly_eigvec,
    hasSum_apply := hhasSum_apply, hasSum_inner_self := hhasSum_inner, bessel := hbessel }⟩

/-- Canonical decreasing positive eigenvalue sequence of a compact positive operator `T`
(defaulting to `0` when `T` is not compact and positive). -/
def posEigval [CompleteSpace H] (T : H →L[ℝ] H) (k : ℕ) : ℝ :=
  @dite _ (IsCompactOperator T ∧ T.IsPositive) (Classical.propDecidable _)
    (fun h ↦ (exists_positiveSpectralDecomposition h.1 h.2).some.eigval k) (fun _ ↦ 0)

/-- Definitional unfolding lemma for `ContinuousLinearMap.posEigval`. -/
theorem posEigval_def [CompleteSpace H] (T : H →L[ℝ] H) (k : ℕ) :
    T.posEigval k =
      @dite _ (IsCompactOperator T ∧ T.IsPositive) (Classical.propDecidable _)
        (fun h ↦ (exists_positiveSpectralDecomposition h.1 h.2).some.eigval k) (fun _ ↦ 0) := by
  rfl

/-- Every value of `ContinuousLinearMap.posEigval` is nonnegative. -/
theorem posEigval_nonneg [CompleteSpace H] (T : H →L[ℝ] H) (k : ℕ) : 0 ≤ T.posEigval k := by
  rw [posEigval_def]
  split_ifs with h
  · exact (exists_positiveSpectralDecomposition h.1 h.2).some.eigval_nonneg k
  · exact le_rfl

/-- The canonical decreasing positive eigenvalue sequence `T.posEigval` tends to `0`. -/
theorem tendsto_posEigval_zero [CompleteSpace H] (T : H →L[ℝ] H) :
    Tendsto T.posEigval atTop (𝓝 0) := by
  by_cases h : IsCompactOperator T ∧ T.IsPositive
  · have heq : T.posEigval = (exists_positiveSpectralDecomposition h.1 h.2).some.eigval :=
      funext fun k ↦ by simp [posEigval_def, h]
    rw [heq]
    exact (exists_positiveSpectralDecomposition h.1 h.2).some.tendsto_eigval_zero
  · have heq : T.posEigval = fun _ ↦ (0 : ℝ) := funext fun k ↦ by simp [posEigval_def, h]
    rw [heq]
    exact tendsto_const_nhds

end PositiveDecomposition

/-! ### 2. Finite-Rank Orthogonal Projections and Truncated Spectral Pseudo-Inverses -/

section FiniteRankProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-rank orthogonal projection onto `span {v j | j ∈ J}` for an orthonormal family `v`. -/
def finiteRankOrthoProj (v : ℕ → H) (J : Finset ℕ) : H →L[ℝ] H :=
  ∑ j ∈ J, InnerProductSpace.rankOne ℝ (v j) (v j)

/-- Definitional formula for `ContinuousLinearMap.finiteRankOrthoProj`. -/
theorem finiteRankOrthoProj_def (v : ℕ → H) (J : Finset ℕ) :
    finiteRankOrthoProj v J = ∑ j ∈ J, InnerProductSpace.rankOne ℝ (v j) (v j) := by
  rfl

/-- Pointwise evaluation of `ContinuousLinearMap.finiteRankOrthoProj`. -/
@[simp, grind =]
theorem finiteRankOrthoProj_apply (v : ℕ → H) (J : Finset ℕ) (x : H) :
    finiteRankOrthoProj v J x = ∑ j ∈ J, ⟪v j, x⟫_ℝ • v j := by
  rw [finiteRankOrthoProj_def, sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [InnerProductSpace.rankOne_apply]

/-- The finite-rank projection on the empty index set is `0`. -/
@[simp]
theorem finiteRankOrthoProj_empty (v : ℕ → H) : finiteRankOrthoProj v ∅ = 0 := by
  rw [finiteRankOrthoProj_def, Finset.sum_empty]

/-- `finiteRankOrthoProj v J` is symmetric as a linear map. -/
theorem isSymmetric_finiteRankOrthoProj (v : ℕ → H) (J : Finset ℕ) :
    (finiteRankOrthoProj v J : H →ₗ[ℝ] H).IsSymmetric := by
  rw [finiteRankOrthoProj_def, ContinuousLinearMap.toLinearMap_sum]
  exact LinearMap.isSymmetric_sum J fun j _ ↦ InnerProductSpace.isSymmetric_rankOne_self (v j)

/-- On a complete Hilbert space, `finiteRankOrthoProj v J` is self-adjoint. -/
theorem isSelfAdjoint_finiteRankOrthoProj [CompleteSpace H] (v : ℕ → H) (J : Finset ℕ) :
    IsSelfAdjoint (finiteRankOrthoProj v J) :=
  (isSymmetric_finiteRankOrthoProj v J).isSelfAdjoint

/-- `finiteRankOrthoProj v J` is a positive operator. -/
theorem isPositive_finiteRankOrthoProj (v : ℕ → H) (J : Finset ℕ) :
    (finiteRankOrthoProj v J).IsPositive := by
  rw [finiteRankOrthoProj_def]
  exact ContinuousLinearMap.isPositive_sum J fun j _ ↦ InnerProductSpace.isPositive_rankOne_self _

private lemma inner_finiteRankOrthoProj_eq {v : ℕ → H} {J : Finset ℕ}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ j ∈ J, ‖v j‖ = 1)
    {j : ℕ} (hj : j ∈ J) (x : H) :
    ⟪v j, finiteRankOrthoProj v J x⟫_ℝ = ⟪v j, x⟫_ℝ := by
  rw [finiteRankOrthoProj_apply, inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm j hj, one_pow, mul_one]
  · intro k _ hkj; rw [inner_smul_right, hv_ortho hkj.symm, mul_zero]
  · exact fun h ↦ absurd hj h

/-- `finiteRankOrthoProj v J` is idempotent whenever `(v j)` are orthonormal on `J`. -/
theorem isIdempotentElem_finiteRankOrthoProj {v : ℕ → H} {J : Finset ℕ}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ j ∈ J, ‖v j‖ = 1) :
    IsIdempotentElem (finiteRankOrthoProj v J) := by
  ext x
  change finiteRankOrthoProj v J (finiteRankOrthoProj v J x) = finiteRankOrthoProj v J x
  rw [show finiteRankOrthoProj v J (finiteRankOrthoProj v J x) =
    ∑ j ∈ J, ⟪v j, finiteRankOrthoProj v J x⟫_ℝ • v j from finiteRankOrthoProj_apply _ _ _]
  conv_rhs => rw [finiteRankOrthoProj_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_finiteRankOrthoProj_eq hv_ortho hv_norm hj x]

/-- Pythagorean decomposition for `finiteRankOrthoProj v J` and its orthogonal complement. -/
theorem norm_sq_finiteRankOrthoProj_add_norm_sq_sub {v : ℕ → H} {J : Finset ℕ}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ j ∈ J, ‖v j‖ = 1) (x : H) :
    ‖finiteRankOrthoProj v J x‖ ^ 2 + ‖(1 - finiteRankOrthoProj v J) x‖ ^ 2 = ‖x‖ ^ 2 := by
  let p := finiteRankOrthoProj v J x
  have horth : ⟪p, x - p⟫_ℝ = 0 := by
    have hinner : ∀ j ∈ J, ⟪v j, x - p⟫_ℝ = 0 := fun j hj ↦ by
      rw [inner_sub_right, inner_finiteRankOrthoProj_eq hv_ortho hv_norm hj x, sub_self]
    have hp : p = ∑ j ∈ J, ⟪v j, x⟫_ℝ • v j := finiteRankOrthoProj_apply v J x
    rw [show ⟪p, x - p⟫_ℝ = ⟪∑ j ∈ J, ⟪v j, x⟫_ℝ • v j, x - p⟫_ℝ from by rw [hp], sum_inner]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hinner j hj, mul_zero]
  have hnorm : ‖p + (x - p)‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, x - p⟫_ℝ + ‖x - p‖ ^ 2 :=
    norm_add_sq_real p (x - p)
  rw [add_sub_cancel, horth, mul_zero, add_zero] at hnorm
  exact hnorm.symm

/-- Operator norm bound `‖finiteRankOrthoProj v J‖ ≤ 1`. -/
theorem norm_finiteRankOrthoProj_le_one {v : ℕ → H} {J : Finset ℕ}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ j ∈ J, ‖v j‖ = 1) :
    ‖finiteRankOrthoProj v J‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hpyth := norm_sq_finiteRankOrthoProj_add_norm_sq_sub hv_ortho hv_norm x
  have hsq : ‖finiteRankOrthoProj v J x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖(1 - finiteRankOrthoProj v J) x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Operator norm bound `‖1 - finiteRankOrthoProj v J‖ ≤ 1`. -/
theorem norm_sub_finiteRankOrthoProj_le_one {v : ℕ → H} {J : Finset ℕ}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ j ∈ J, ‖v j‖ = 1) :
    ‖1 - finiteRankOrthoProj v J‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hpyth := norm_sq_finiteRankOrthoProj_add_norm_sq_sub hv_ortho hv_norm x
  have hsq : ‖(1 - finiteRankOrthoProj v J) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖finiteRankOrthoProj v J x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Truncated finite-rank spectral pseudo-inverse `∑ j ∈ J, (lam j)⁻¹ • rankOne ℝ (v j) (v j)`. -/
def finiteRankSpectralInv (v : ℕ → H) (lam : ℕ → ℝ) (J : Finset ℕ) : H →L[ℝ] H :=
  ∑ j ∈ J, (lam j)⁻¹ • InnerProductSpace.rankOne ℝ (v j) (v j)

/-- Definitional formula for `ContinuousLinearMap.finiteRankSpectralInv`. -/
theorem finiteRankSpectralInv_def (v : ℕ → H) (lam : ℕ → ℝ) (J : Finset ℕ) :
    finiteRankSpectralInv v lam J =
      ∑ j ∈ J, (lam j)⁻¹ • InnerProductSpace.rankOne ℝ (v j) (v j) := by
  rfl

/-- Pointwise evaluation of `ContinuousLinearMap.finiteRankSpectralInv`. -/
@[simp, grind =]
theorem finiteRankSpectralInv_apply (v : ℕ → H) (lam : ℕ → ℝ) (J : Finset ℕ) (x : H) :
    finiteRankSpectralInv v lam J x = ∑ j ∈ J, ((lam j)⁻¹ * ⟪v j, x⟫_ℝ) • v j := by
  rw [finiteRankSpectralInv_def, sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

/-- The truncated spectral pseudo-inverse on the empty index set is `0`. -/
@[simp]
theorem finiteRankSpectralInv_empty (v : ℕ → H) (lam : ℕ → ℝ) :
    finiteRankSpectralInv v lam ∅ = 0 := by
  rw [finiteRankSpectralInv_def, Finset.sum_empty]

/-- Right-inversion identity `finiteRankSpectralInv v lam J ∘L T = finiteRankOrthoProj v J`
when `T` is symmetric and `(v j, lam j)` are eigenpairs for `j ∈ J` with `lam j ≠ 0`. -/
theorem finiteRankSpectralInv_comp_eq {v : ℕ → H} {lam : ℕ → ℝ} {J : Finset ℕ} {T : H →L[ℝ] H}
    (hTsymm : (T : H →ₗ[ℝ] H).IsSymmetric) (hTeig : ∀ j ∈ J, T (v j) = lam j • v j)
    (hlam : ∀ j ∈ J, lam j ≠ 0) :
    finiteRankSpectralInv v lam J ∘L T = finiteRankOrthoProj v J := by
  ext x
  rw [ContinuousLinearMap.comp_apply, finiteRankSpectralInv_apply, finiteRankOrthoProj_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinner : ⟪v j, T x⟫_ℝ = lam j * ⟪v j, x⟫_ℝ := by
    rw [← hTsymm.apply_clm (v j) x, hTeig j hj, inner_smul_left, RCLike.conj_to_real]
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (hlam j hj), one_mul]

/-- Operator norm bound for `finiteRankSpectralInv v lam J` when `(lam j)⁻¹ ≤ M` on `J`. -/
theorem norm_finiteRankSpectralInv_le {v : ℕ → H} {lam : ℕ → ℝ} {J : Finset ℕ}
    (hv_ortho : Pairwise fun j k ↦ ⟪v j, v k⟫_ℝ = 0) (hv_norm : ∀ j ∈ J, ‖v j‖ = 1)
    {M : ℝ} (hM : 0 ≤ M) (hlam : ∀ j ∈ J, 0 < lam j ∧ (lam j)⁻¹ ≤ M) :
    ‖finiteRankSpectralInv v lam J‖ ≤ M := by
  refine opNorm_le_bound _ hM fun x ↦ ?_
  have hsq_inv : ‖finiteRankSpectralInv v lam J x‖ ^ 2 =
      ∑ j ∈ J, (lam j)⁻¹ ^ 2 * ⟪v j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, finiteRankSpectralInv_apply,
      inner_sum_smul_ortho hv_ortho]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hv_norm j hj, one_pow, mul_one]; ring
  have hsq_proj : ‖finiteRankOrthoProj v J x‖ ^ 2 = ∑ j ∈ J, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, finiteRankOrthoProj_apply,
      inner_sum_smul_ortho hv_ortho]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hv_norm j hj, one_pow, mul_one]; ring
  have hle_proj : ‖finiteRankSpectralInv v lam J x‖ ^ 2 ≤
      M ^ 2 * ‖finiteRankOrthoProj v J x‖ ^ 2 := by
    rw [hsq_inv, hsq_proj, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_pos.mpr (hlam j hj).1).le (hlam j hj).2 2) (sq_nonneg _)
  have hproj_le : ‖finiteRankOrthoProj v J x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hpyth := norm_sq_finiteRankOrthoProj_add_norm_sq_sub hv_ortho hv_norm x
    linarith [sq_nonneg ‖(1 - finiteRankOrthoProj v J) x‖]
  have hsq_bound : ‖finiteRankSpectralInv v lam J x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 :=
    hle_proj.trans
      ((mul_le_mul_of_nonneg_left hproj_le (sq_nonneg M)).trans_eq (mul_pow _ _ _).symm)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) two_ne_zero).mp
    hsq_bound

end FiniteRankProjection

/-! ### 3. Weyl Eigenvalue Perturbation Inequality and Decomposition Uniqueness -/

section WeylPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eigval_sub_le_norm {S T : H →L[ℝ] H}
    (dS : PositiveSpectralDecomposition S) (dT : PositiveSpectralDecomposition T) (k : ℕ) :
    dS.eigval k - dT.eigval k ≤ ‖S - T‖ := by
  rcases eq_or_lt_of_le (dS.eigval_nonneg k) with h0 | hpos
  · rw [← h0, zero_sub]; linarith [dT.eigval_nonneg k, norm_nonneg (S - T)]
  have hk_rank : (k : ℕ∞) < dS.rankPos := (dS.eigval_pos_iff k).mp hpos
  let v : Fin (k + 1) → H := fun j ↦ dS.eigvec j.val
  have hv_ortho : Orthonormal ℝ v := ⟨fun j ↦ dS.eigvec_norm j.val
    (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) hk_rank),
    fun _ _ hji ↦ dS.eigvec_ortho (Fin.val_ne_of_ne hji)⟩
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have hUdim : Module.finrank ℝ U = k + 1 := by
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
  have : FiniteDimensional ℝ U := Module.finite_of_finrank_pos (by omega)
  let F : U →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun u j ↦ ⟪dT.eigvec j.val, u.val⟫_ℝ
      map_add' := fun _ _ ↦ by ext _; simp [inner_add_right]
      map_smul' := fun _ _ ↦ by ext _; simp [inner_smul_right] }
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ U := by
    rw [Module.finrank_fin_fun, hUdim]; exact Nat.lt_succ_self k
  obtain ⟨w, hwker, hwne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hlt)
  have hw_ne0 : (w : H) ≠ 0 := fun h ↦ hwne (Subtype.ext h)
  have hwnorm_ne : ‖(w : H)‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne0
  let u : H := ‖(w : H)‖⁻¹ • (w : H)
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne0)),
      inv_mul_cancel₀ hwnorm_ne]
  have hu_ortho : ∀ j : ℕ, j < k → ⟪dT.eigvec j, u⟫_ℝ = 0 := fun j hj ↦ by
    have hFj : ⟪dT.eigvec ↑(⟨j, hj⟩ : Fin k), w.val⟫_ℝ = 0 :=
      congrFun (LinearMap.mem_ker.mp hwker) ⟨j, hj⟩
    rw [inner_smul_right, hFj, mul_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp w.property
  let a : Fin (k + 1) → ℝ := fun j ↦ ‖(w : H)‖⁻¹ * c j
  have hu_eq : u = ∑ j : Fin (k + 1), a j • v j := by
    simp only [u, ← hc, Finset.smul_sum, smul_smul, a]
  have hv_pair : Pairwise fun j i : Fin (k + 1) ↦ ⟪v j, v i⟫_ℝ = 0 :=
    fun _ _ hji ↦ hv_ortho.2 hji
  have ha_sq : ∑ j : Fin (k + 1), a j ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hunorm, one_pow]
    rw [← real_inner_self_eq_norm_sq, hu_eq, inner_sum_smul_ortho hv_pair] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_ortho.1 j, one_pow, mul_one]; ring
  have hS_low : dS.eigval k ≤ ⟪S u, u⟫_ℝ := by
    have hSu : S u = ∑ j : Fin (k + 1), (a j * dS.eigval j.val) • v j := by
      rw [hu_eq, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, dS.apply_eigvec, smul_smul]
    have hinner_S : ⟪S u, u⟫_ℝ = ∑ j : Fin (k + 1), dS.eigval j.val * a j ^ 2 := by
      rw [hSu, hu_eq, inner_sum_smul_ortho hv_pair]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_ortho.1 j, one_pow, mul_one]; ring
    rw [hinner_S]
    calc dS.eigval k = ∑ j : Fin (k + 1), dS.eigval k * a j ^ 2 := by
          rw [← Finset.mul_sum, ha_sq, mul_one]
      _ ≤ ∑ j : Fin (k + 1), dS.eigval j.val * a j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (dS.antitone_eigval (Nat.lt_succ_iff.mp j.isLt)) (sq_nonneg _)
  have hT_upp : ⟪T u, u⟫_ℝ ≤ dT.eigval k := by
    have hsum := dT.hasSum_inner_self u
    have hle : ∑' j : ℕ, dT.eigval j * ⟪dT.eigvec j, u⟫_ℝ ^ 2 ≤
        ∑' j : ℕ, dT.eigval k * ⟪dT.eigvec j, u⟫_ℝ ^ 2 := by
      refine hsum.summable.tsum_le_tsum (fun j ↦ ?_)
        ((dT.summable_inner_sq u).mul_left (dT.eigval k))
      rcases lt_or_ge j k with hj | hj
      · rw [hu_ortho j hj, zero_pow two_ne_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (dT.antitone_eigval hj) (sq_nonneg _)
    rw [hsum.tsum_eq, tsum_mul_left] at hle
    have hbes := dT.bessel u
    rw [hunorm, one_pow] at hbes
    exact hle.trans ((mul_le_mul_of_nonneg_left hbes (dT.eigval_nonneg k)).trans_eq (mul_one _))
  have hdiff : ⟪(S - T) u, u⟫_ℝ ≤ ‖S - T‖ := by
    calc ⟪(S - T) u, u⟫_ℝ ≤ ‖⟪(S - T) u, u⟫_ℝ‖ := Real.le_norm_self _
      _ ≤ ‖(S - T) u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖S - T‖ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right ((S - T).le_opNorm u) (norm_nonneg u)
      _ = ‖S - T‖ := by rw [hunorm, mul_one, mul_one]
  rw [sub_apply, inner_sub_left] at hdiff
  linarith

/-- **Weyl eigenvalue perturbation inequality.** For any two positive spectral decompositions
`dS` of `S` and `dT` of `T`, `|dS.eigval k - dT.eigval k| ≤ ‖S - T‖` for every `k : ℕ`. -/
theorem abs_eigval_sub_le_norm {S T : H →L[ℝ] H}
    (dS : PositiveSpectralDecomposition S) (dT : PositiveSpectralDecomposition T) (k : ℕ) :
    |dS.eigval k - dT.eigval k| ≤ ‖S - T‖ := by
  refine abs_sub_le_iff.mpr ⟨eigval_sub_le_norm dS dT k, ?_⟩
  rw [← norm_sub_rev T S]
  exact eigval_sub_le_norm dT dS k

namespace PositiveSpectralDecomposition

/-- Any two positive spectral decompositions of the same operator `T` share the exact same
eigenvalue sequence. -/
theorem eigval_unique {T : H →L[ℝ] H} (d₁ d₂ : PositiveSpectralDecomposition T) :
    d₁.eigval = d₂.eigval := by
  ext k
  have h := abs_eigval_sub_le_norm d₁ d₂ k
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Any two positive spectral decompositions of the same operator `T` have the same `rankPos`. -/
theorem rankPos_unique {T : H →L[ℝ] H} (d₁ d₂ : PositiveSpectralDecomposition T) :
    d₁.rankPos = d₂.rankPos := by
  have heq := d₁.eigval_unique d₂
  have hlt : ∀ k : ℕ, (k : ℕ∞) < d₁.rankPos ↔ (k : ℕ∞) < d₂.rankPos := fun k ↦ by
    rw [← d₁.eigval_pos_iff k, ← d₂.eigval_pos_iff k, heq]
  cases h₁ : d₁.rankPos with
  | top =>
    cases h₂ : d₂.rankPos with
    | top => rfl
    | coe n =>
      have hn := (hlt n).mp (by rw [h₁]; exact ENat.natCast_lt_top n)
      rw [h₂] at hn; exact absurd hn (lt_irrefl _)
  | coe m =>
    cases h₂ : d₂.rankPos with
    | top =>
      have hm := (hlt m).mpr (by rw [h₂]; exact ENat.natCast_lt_top m)
      rw [h₁] at hm; exact absurd hm (lt_irrefl _)
    | coe n =>
      congr 1
      rcases lt_trichotomy m n with hlt' | rfl | hlt'
      · have hm := (hlt m).mpr (by rw [h₂]; exact Nat.cast_lt.mpr hlt')
        rw [h₁] at hm; exact absurd hm (lt_irrefl _)
      · rfl
      · have hn := (hlt n).mp (by rw [h₁]; exact Nat.cast_lt.mpr hlt')
        rw [h₂] at hn; exact absurd hn (lt_irrefl _)

end PositiveSpectralDecomposition

/-- For a compact positive operator `T`, `T.posEigval k` agrees with `d.eigval k` for every
`PositiveSpectralDecomposition` `d` of `T`. -/
theorem posEigval_eq_eigval [CompleteSpace H] {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTp : T.IsPositive) (d : PositiveSpectralDecomposition T) (k : ℕ) :
    T.posEigval k = d.eigval k := by
  rw [posEigval_def]
  have h : IsCompactOperator T ∧ T.IsPositive := ⟨hTc, hTp⟩
  simp only [h, and_self, ↓reduceDIte]
  exact congrFun ((exists_positiveSpectralDecomposition hTc hTp).some.eigval_unique d) k

/-- The canonical positive eigenvalue sequence `T.posEigval` is monotonically nonincreasing. -/
theorem posEigval_antitone [CompleteSpace H] {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hTp : T.IsPositive) : Antitone T.posEigval := by
  obtain ⟨d⟩ := exists_positiveSpectralDecomposition hTc hTp
  intro j k hjk
  rw [posEigval_eq_eigval hTc hTp d j, posEigval_eq_eigval hTc hTp d k]
  exact d.antitone_eigval hjk

/-- **Weyl perturbation inequality for canonical positive eigenvalues.** For any two compact
positive self-adjoint operators `S` and `T` on a real Hilbert space,
`|S.posEigval k - T.posEigval k| ≤ ‖S - T‖` for every `k : ℕ`. -/
theorem positive_eigenvalue_weyl_le [CompleteSpace H] {S T : H →L[ℝ] H}
    (hSc : IsCompactOperator S) (hSp : S.IsPositive) (hTc : IsCompactOperator T)
    (hTp : T.IsPositive) (k : ℕ) :
    |S.posEigval k - T.posEigval k| ≤ ‖S - T‖ := by
  obtain ⟨dS⟩ := exists_positiveSpectralDecomposition hSc hSp
  obtain ⟨dT⟩ := exists_positiveSpectralDecomposition hTc hTp
  rw [posEigval_eq_eigval hSc hSp dS k, posEigval_eq_eigval hTc hTp dT k]
  exact abs_eigval_sub_le_norm dS dT k

end WeylPerturbation

/-! ### 4. Top-K Spectral Projection Gap Stability (Davis–Kahan) and Gap Existence -/

section DavisKahan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Per-eigenvector Davis–Kahan projection residual bound.** Under the spectral gap
`dS.eigval K < dT.eigval (K - 1)` with `Finset.range K ⊆ J`, every top-`K` eigenvector
`dT.eigvec i` (`i < K`) satisfies
`‖(1 - finiteRankOrthoProj dS.eigvec J) (dT.eigvec i)‖ ≤`
`‖T - S‖ / (dT.eigval (K - 1) - dS.eigval K)`. -/
theorem norm_one_sub_finiteRankOrthoProj_apply_eigvec_le {S T : H →L[ℝ] H}
    (dS : PositiveSpectralDecomposition S) (dT : PositiveSpectralDecomposition T)
    {K : ℕ} {J : Finset ℕ} (hKJ : Finset.range K ⊆ J)
    (hgap : dS.eigval K < dT.eigval (K - 1)) {i : ℕ} (hi : i < K) :
    ‖(1 - finiteRankOrthoProj dS.eigvec J) (dT.eigvec i)‖ ≤
      ‖T - S‖ / (dT.eigval (K - 1) - dS.eigval K) := by
  let P_S := finiteRankOrthoProj dS.eigvec J
  let v := dT.eigvec i
  let z := (1 - P_S) v
  have hgap_pos : 0 < dT.eigval (K - 1) - dS.eigval K := sub_pos.mpr hgap
  have hv_norm : ‖v‖ = 1 := dT.eigvec_norm i ((dT.eigval_pos_iff i).mp
    (lt_of_le_of_lt (dS.eigval_nonneg K)
      (hgap.trans_le (dT.antitone_eigval (Nat.le_sub_one_of_lt hi)))))
  have hJz : ∀ j ∈ J, ⟪dS.eigvec j, z⟫_ℝ = 0 := by
    intro j hj
    by_cases hjr : (j : ℕ∞) < dS.rankPos
    · have hinner_PS : ⟪dS.eigvec j, P_S v⟫_ℝ = ⟪dS.eigvec j, v⟫_ℝ := by
        simp only [P_S, finiteRankOrthoProj_apply, inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, dS.eigvec_norm j hjr,
            one_pow, mul_one]
        · intro k _ hkj; rw [inner_smul_right, dS.eigvec_ortho hkj.symm, mul_zero]
        · exact fun h ↦ absurd hj h
      change ⟪dS.eigvec j, v - P_S v⟫_ℝ = 0
      rw [inner_sub_right, hinner_PS, sub_self]
    · rw [dS.eigvec_zero_of_ge j hjr, inner_zero_left]
  have hPSz : P_S z = 0 := by
    simp only [P_S, finiteRankOrthoProj_apply]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hJz j hj, zero_smul]
  have hzv : ⟪z, v⟫_ℝ = ‖z‖ ^ 2 := by
    have hv_split : v = z + P_S v := (sub_add_cancel v (P_S v)).symm
    have hzP : ⟪z, P_S v⟫_ℝ = 0 := by
      rw [← (isSymmetric_finiteRankOrthoProj dS.eigvec J).apply_clm z v, hPSz, inner_zero_left]
    conv_lhs => rw [hv_split]
    rw [inner_add_right, hzP, add_zero, real_inner_self_eq_norm_sq]
  have hS_PS : ⟪S (P_S v), z⟫_ℝ = 0 := by
    have hSP : S (P_S v) = ∑ j ∈ J, (⟪dS.eigvec j, v⟫_ℝ * dS.eigval j) • dS.eigvec j := by
      simp only [P_S, finiteRankOrthoProj_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, dS.apply_eigvec, smul_smul]
    rw [hSP, sum_inner]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, hJz j hj, mul_zero]
  have hSzz_eq : ⟪S z, z⟫_ℝ = ⟪S v, z⟫_ℝ := by
    rw [show S z = S v - S (P_S v) from map_sub S v (P_S v), inner_sub_left, hS_PS, sub_zero]
  have hSzz_le : ⟪S z, z⟫_ℝ ≤ dS.eigval K * ‖z‖ ^ 2 := by
    have hsum := dS.hasSum_inner_self z
    have hle : ∑' j : ℕ, dS.eigval j * ⟪dS.eigvec j, z⟫_ℝ ^ 2 ≤
        ∑' j : ℕ, dS.eigval K * ⟪dS.eigvec j, z⟫_ℝ ^ 2 := by
      refine hsum.summable.tsum_le_tsum (fun j ↦ ?_)
        ((dS.summable_inner_sq z).mul_left (dS.eigval K))
      by_cases hjJ : j ∈ J
      · rw [hJz j hjJ, zero_pow two_ne_zero, mul_zero, mul_zero]
      · have hjK : K ≤ j := by
          by_contra hlt; exact hjJ (hKJ (Finset.mem_range.mpr (not_le.mp hlt)))
        exact mul_le_mul_of_nonneg_right (dS.antitone_eigval hjK) (sq_nonneg _)
    rw [hsum.tsum_eq, tsum_mul_left] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (dS.bessel z) (dS.eigval_nonneg K))
  have hT_eq : ⟪T v, z⟫_ℝ = dT.eigval i * ‖z‖ ^ 2 := by
    rw [show T v = dT.eigval i • v from dT.apply_eigvec i, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm z v, hzv]
  have hgap_sq : (dT.eigval (K - 1) - dS.eigval K) * ‖z‖ ^ 2 ≤ ⟪(T - S) v, z⟫_ℝ := by
    rw [sub_apply, inner_sub_left, hT_eq, ← hSzz_eq]
    have hle_eig : dT.eigval (K - 1) ≤ dT.eigval i := dT.antitone_eigval (Nat.le_sub_one_of_lt hi)
    calc (dT.eigval (K - 1) - dS.eigval K) * ‖z‖ ^ 2
        = dT.eigval (K - 1) * ‖z‖ ^ 2 - dS.eigval K * ‖z‖ ^ 2 := sub_mul _ _ _
      _ ≤ dT.eigval i * ‖z‖ ^ 2 - ⟪S z, z⟫_ℝ :=
          sub_le_sub (mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _)) hSzz_le
  have hcs : ⟪(T - S) v, z⟫_ℝ ≤ ‖T - S‖ * ‖z‖ := by
    calc ⟪(T - S) v, z⟫_ℝ ≤ ‖⟪(T - S) v, z⟫_ℝ‖ := Real.le_norm_self _
      _ ≤ ‖(T - S) v‖ * ‖z‖ := norm_inner_le_norm _ _
      _ ≤ (‖T - S‖ * ‖v‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right ((T - S).le_opNorm v) (norm_nonneg z)
      _ = ‖T - S‖ * ‖z‖ := by rw [hv_norm, mul_one]
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0]; exact div_nonneg (norm_nonneg _) hgap_pos.le
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hmul : (dT.eigval (K - 1) - dS.eigval K) * ‖z‖ * ‖z‖ ≤ ‖T - S‖ * ‖z‖ := by
      calc (dT.eigval (K - 1) - dS.eigval K) * ‖z‖ * ‖z‖
          = (dT.eigval (K - 1) - dS.eigval K) * ‖z‖ ^ 2 := by ring
        _ ≤ ‖T - S‖ * ‖z‖ := hgap_sq.trans hcs
    exact (le_div_iff₀ hgap_pos).mpr (by rw [mul_comm]; exact le_of_mul_le_mul_right hmul hz_pos)

/-- **Top-`K` spectral projection Davis–Kahan gap stability bound.** Under
`Finset.range K ⊆ J` and `dS.eigval K < dT.eigval (K - 1)`,
`‖(1 - finiteRankOrthoProj dS.eigvec J) ∘L finiteRankOrthoProj dT.eigvec (Finset.range K)‖ ≤`
`Real.sqrt K * ‖T - S‖ / (dT.eigval (K - 1) - dS.eigval K)`. -/
theorem positive_eigenproj_davisKahan_le {S T : H →L[ℝ] H}
    (dS : PositiveSpectralDecomposition S) (dT : PositiveSpectralDecomposition T)
    {K : ℕ} {J : Finset ℕ} (hKJ : Finset.range K ⊆ J)
    (hgap : dS.eigval K < dT.eigval (K - 1)) :
    ‖(1 - finiteRankOrthoProj dS.eigvec J) ∘L finiteRankOrthoProj dT.eigvec (Finset.range K)‖ ≤
      Real.sqrt K * ‖T - S‖ / (dT.eigval (K - 1) - dS.eigval K) := by
  have hgap_pos : 0 < dT.eigval (K - 1) - dS.eigval K := sub_pos.mpr hgap
  let C : ℝ := ‖T - S‖ / (dT.eigval (K - 1) - dS.eigval K)
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hgap_pos.le
  have hbound : 0 ≤ Real.sqrt K * ‖T - S‖ / (dT.eigval (K - 1) - dS.eigval K) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hgap_pos.le
  refine opNorm_le_bound _ hbound fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, finiteRankOrthoProj_apply, map_sum]
  have htri :
      ‖∑ i ∈ Finset.range K, (1 - finiteRankOrthoProj dS.eigvec J)
          (⟪dT.eigvec i, x⟫_ℝ • dT.eigvec i)‖ ≤
        C * ∑ i ∈ Finset.range K, (1 : ℝ) * |⟪dT.eigvec i, x⟫_ℝ| := by
    calc ‖∑ i ∈ Finset.range K, (1 - finiteRankOrthoProj dS.eigvec J)
            (⟪dT.eigvec i, x⟫_ℝ • dT.eigvec i)‖
        ≤ ∑ i ∈ Finset.range K, ‖(1 - finiteRankOrthoProj dS.eigvec J)
            (⟪dT.eigvec i, x⟫_ℝ • dT.eigvec i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range K,
            |⟪dT.eigvec i, x⟫_ℝ| * ‖(1 - finiteRankOrthoProj dS.eigvec J) (dT.eigvec i)‖ :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ Finset.range K, |⟪dT.eigvec i, x⟫_ℝ| * C :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (norm_one_sub_finiteRankOrthoProj_apply_eigvec_le dS dT hKJ hgap
              (Finset.mem_range.mp hi)) (abs_nonneg _)
      _ = C * ∑ i ∈ Finset.range K, (1 : ℝ) * |⟪dT.eigvec i, x⟫_ℝ| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs_sq :
      (∑ i ∈ Finset.range K, (1 : ℝ) * |⟪dT.eigvec i, x⟫_ℝ|) ^ 2 ≤ K * ‖x‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) (fun _ ↦ (1 : ℝ))
      (fun i ↦ |⟪dT.eigvec i, x⟫_ℝ|)
    have h1 : ∑ _ ∈ Finset.range K, (1 : ℝ) ^ 2 = (K : ℝ) := by simp
    have h2 : ∑ i ∈ Finset.range K, |⟪dT.eigvec i, x⟫_ℝ| ^ 2 ≤ ‖x‖ ^ 2 := by
      simp only [sq_abs]
      exact ((dT.summable_inner_sq x).sum_le_tsum (Finset.range K) fun _ _ ↦ sq_nonneg _).trans
        (dT.bessel x)
    rw [h1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K))
  have hcs : ∑ i ∈ Finset.range K, (1 : ℝ) * |⟪dT.eigvec i, x⟫_ℝ| ≤ Real.sqrt K * ‖x‖ := by
    have hsqrt := Real.le_sqrt_of_sq_le hcs_sq
    rwa [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq (norm_nonneg x)] at hsqrt
  exact (htri.trans (mul_le_mul_of_nonneg_left hcs hC)).trans_eq (by dsimp only [C]; ring)

/-- **Spectral gap existence for nonzero decompositions.** If `T ≠ 0`, any positive spectral
decomposition `dT` of `T` has an index `K ≥ 1` where `0 < dT.eigval (K - 1)` and
`dT.eigval K < dT.eigval (K - 1)`. -/
theorem PositiveSpectralDecomposition.exists_spectralGap {T : H →L[ℝ] H}
    (dT : PositiveSpectralDecomposition T) (hT0 : T ≠ 0) :
    ∃ K : ℕ, 1 ≤ K ∧ 0 < dT.eigval (K - 1) ∧ dT.eigval K < dT.eigval (K - 1) := by
  have h0_pos : 0 < dT.eigval 0 := by
    by_contra hle
    have h0 : dT.eigval 0 = 0 := le_antisymm (not_lt.mp hle) (dT.eigval_nonneg 0)
    have hall0 : ∀ k : ℕ, dT.eigval k = 0 := fun k ↦
      le_antisymm ((dT.antitone_eigval (Nat.zero_le k)).trans_eq h0) (dT.eigval_nonneg k)
    apply hT0; ext x
    have hsum := dT.hasSum_apply x
    simp only [hall0, zero_mul, zero_smul] at hsum
    exact hsum.unique hasSum_zero
  have hex : ∃ n : ℕ, dT.eigval n < dT.eigval 0 :=
    (dT.tendsto_eigval_zero.eventually (gt_mem_nhds h0_pos)).exists
  classical
  let K : ℕ := Nat.find hex
  have hK_spec : dT.eigval K < dT.eigval 0 := Nat.find_spec hex
  have hK_pos : 0 < K := by
    by_contra hK0
    rw [Nat.eq_zero_of_not_pos hK0] at hK_spec
    exact lt_irrefl _ hK_spec
  have hKm1 : dT.eigval (K - 1) = dT.eigval 0 :=
    le_antisymm (dT.antitone_eigval (Nat.zero_le _))
      (not_lt.mp (Nat.find_min hex (Nat.sub_lt hK_pos zero_lt_one)))
  refine ⟨K, hK_pos, hKm1 ▸ h0_pos, hKm1 ▸ hK_spec⟩

/-- **Spectral gap existence for nonzero compact positive operators.** Every nonzero compact
positive self-adjoint operator `T` has a strict eigenvalue drop
`T.posEigval K < T.posEigval (K - 1)` with `1 ≤ K` and `0 < T.posEigval (K - 1)`. -/
theorem exists_positive_spectralGap [CompleteSpace H] {T : H →L[ℝ] H}
    (hTc : IsCompactOperator T) (hTp : T.IsPositive) (hT0 : T ≠ 0) :
    ∃ K : ℕ, 1 ≤ K ∧ 0 < T.posEigval (K - 1) ∧ T.posEigval K < T.posEigval (K - 1) := by
  obtain ⟨dT⟩ := exists_positiveSpectralDecomposition hTc hTp
  obtain ⟨K, hK1, hpos, hdrop⟩ := dT.exists_spectralGap hT0
  refine ⟨K, hK1, ?_, ?_⟩
  · rwa [posEigval_eq_eigval hTc hTp dT (K - 1)]
  · rwa [posEigval_eq_eigval hTc hTp dT K, posEigval_eq_eigval hTc hTp dT (K - 1)]

end DavisKahan

/-! ### 5. Concrete 2x2 Euclidean Space Non-Vacuity and Sharpness Witnesses -/

section Fin2Witness

/-- `diagOpFin2 a b` is positive whenever `0 ≤ a` and `0 ≤ b`. -/
theorem isPositive_diagOpFin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagOpFin2 a b).IsPositive := by
  have h0 (z : EuclideanSpace ℝ (Fin 2)) : diagOpFin2 a b z 0 = a * z 0 := by simp
  have h1 (z : EuclideanSpace ℝ (Fin 2)) : diagOpFin2 a b z 1 = b * z 1 := by simp
  refine (isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [coe_coe, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Fin.isValue, h0, h1]
    ring
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Fin.isValue, h0, h1]
    calc (0 : ℝ) ≤ a * x 0 ^ 2 + b * x 1 ^ 2 := by positivity
      _ = x 0 * (a * x 0) + x 1 * (b * x 1) := by ring

private def orthonormalSpectralDecompFin2
    {T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    {u₀ u₁ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℝ = 0) (hTu₀ : T u₀ = a • u₀) (hTu₁ : T u₁ = b • u₁)
    (hrep : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪u₀, x⟫_ℝ • u₀ + ⟪u₁, x⟫_ℝ • u₁) :
    PositiveSpectralDecomposition T where
  rankPos := (2 : ℕ)
  eigval k := if k = 0 then a else if k = 1 then b else 0
  eigvec k := if k = 0 then u₀ else if k = 1 then u₁ else 0
  antitone_eigval j k hjk := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact hba | exact ha.le | exact hb.le | omega
  eigval_nonneg k := by
    split_ifs <;> [exact ha.le; exact hb.le; exact le_rfl]
  eigval_pos_iff k := by
    split_ifs with h0 h1
    · subst h0; simpa using ha
    · subst h1; simpa using hb
    · exact iff_of_false (lt_irrefl 0) fun h ↦ by
        have hk2 : k < 2 := Nat.cast_lt.mp h
        omega
  tendsto_eigval_zero := tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ by
    split_ifs <;> first | omega | rfl
  eigvec_norm k hk := by
    have hk2 : k < 2 := Nat.cast_lt.mp hk
    split_ifs <;> first | exact hu₀ | exact hu₁ | omega
  eigvec_zero_of_ge k hk := by
    have hk2 : 2 ≤ k := not_lt.mp fun h ↦ hk (Nat.cast_lt.mpr h)
    split_ifs <;> first | omega | rfl
  eigvec_ortho j k hjk := by
    dsimp only
    split_ifs <;> first
      | exact horth
      | exact (real_inner_comm u₀ u₁).symm ▸ horth
      | exact inner_zero_left _
      | exact inner_zero_right _
      | (exfalso; omega)
  apply_eigvec k := by
    split_ifs <;> first | exact hTu₀ | exact hTu₁ | simp only [map_zero, smul_zero]
  hasSum_apply x := by
    let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      ((if k = 0 then a else if k = 1 then b else 0) *
        ⟪if k = 0 then u₀ else if k = 1 then u₁ else 0, x⟫_ℝ) •
      (if k = 0 then u₀ else if k = 1 then u₁ else 0)
    have h0 : ∀ k ∉ Finset.range 2, f k = 0 := fun k hk ↦ by
      have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      dsimp only [f]
      split_ifs <;> first | omega | simp
    have hval : ∑ k ∈ Finset.range 2, f k = T x := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hf0 : f 0 = (a * ⟪u₀, x⟫_ℝ) • u₀ := by simp [f]
      have hf1 : f 1 = (b * ⟪u₁, x⟫_ℝ) • u₁ := by simp [f]
      rw [hf0, hf1]
      conv_rhs => rw [hrep x, map_add, map_smul, map_smul, hTu₀, hTu₁, smul_smul, smul_smul]
      simp only [mul_comm]
    exact hval ▸ hasSum_sum_of_ne_finset_zero h0
  hasSum_inner_self x := by
    let g : ℕ → ℝ := fun k ↦
      (if k = 0 then a else if k = 1 then b else 0) *
        ⟪if k = 0 then u₀ else if k = 1 then u₁ else 0, x⟫_ℝ ^ 2
    have h0 : ∀ k ∉ Finset.range 2, g k = 0 := fun k hk ↦ by
      have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      dsimp only [g]
      split_ifs <;> first | omega | simp
    have hval : ∑ k ∈ Finset.range 2, g k = ⟪T x, x⟫_ℝ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hg0 : g 0 = a * ⟪u₀, x⟫_ℝ ^ 2 := by simp [g]
      have hg1 : g 1 = b * ⟪u₁, x⟫_ℝ ^ 2 := by simp [g]
      rw [hg0, hg1]
      conv_rhs => rw [hrep x, map_add, map_smul, map_smul, hTu₀, hTu₁]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀, hu₁, horth,
        real_inner_comm u₀ u₁]
      ring
    exact hval ▸ hasSum_sum_of_ne_finset_zero h0
  bessel x := by
    let h : ℕ → ℝ := fun k ↦
      ⟪if k = 0 then u₀ else if k = 1 then u₁ else 0, x⟫_ℝ ^ 2
    have h0 : ∀ k ∉ Finset.range 2, h k = 0 := fun k hk ↦ by
      have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      dsimp only [h]
      split_ifs <;> first | omega | simp
    have hh0 : h 0 = ⟪u₀, x⟫_ℝ ^ 2 := by simp [h]
    have hh1 : h 1 = ⟪u₁, x⟫_ℝ ^ 2 := by simp [h]
    have hnorm : ‖x‖ ^ 2 = ⟪u₀, x⟫_ℝ ^ 2 + ⟪u₁, x⟫_ℝ ^ 2 := by
      conv_lhs => rw [hrep x, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀, hu₁, horth,
        real_inner_comm u₀ u₁]
      ring
    change ∑' k : ℕ, h k ≤ ‖x‖ ^ 2
    rw [tsum_eq_sum h0, Finset.sum_range_succ, Finset.sum_range_one, hh0, hh1, hnorm]

/-- Exact canonical positive eigenvalues of `diagOpFin2 a b` for `0 < b ≤ a`. -/
theorem posEigval_diagOpFin2 {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (diagOpFin2 a b).posEigval 0 = a ∧ (diagOpFin2 a b).posEigval 1 = b ∧
      ∀ k : ℕ, 2 ≤ k → (diagOpFin2 a b).posEigval k = 0 := by
  have ha : 0 < a := hb.trans_le hba
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₁ : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := EuclideanSpace.orthonormal_single.2 (by decide)
  have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have he₀1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he₁0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have he₁1 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hTe₀ : diagOpFin2 a b e₀ = a • e₀ := by
    ext i; fin_cases i <;> simp [diagOpFin2_apply, he₀0, he₀1]
  have hTe₁ : diagOpFin2 a b e₁ = b • e₁ := by
    ext i; fin_cases i <;> simp [diagOpFin2_apply, he₁0, he₁1]
  have hrep (x : EuclideanSpace ℝ (Fin 2)) : x = ⟪e₀, x⟫_ℝ • e₀ + ⟪e₁, x⟫_ℝ • e₁ := by
    ext i
    have hi0 : ⟪e₀, x⟫_ℝ = x 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    have hi1 : ⟪e₁, x⟫_ℝ = x 1 := by simp [e₁, EuclideanSpace.inner_single_left]
    fin_cases i <;> simp [hi0, hi1, he₀0, he₀1, he₁0, he₁1]
  let d := orthonormalSpectralDecompFin2 ha hb hba he₀ he₁ horth hTe₀ hTe₁ hrep
  have hc := isCompactOperator_diagOpFin2 a b
  have hp := isPositive_diagOpFin2 ha.le hb.le
  refine ⟨posEigval_eq_eigval hc hp d 0, posEigval_eq_eigval hc hp d 1, fun k hk ↦ ?_⟩
  rw [posEigval_eq_eigval hc hp d k]
  change (if k = 0 then a else if k = 1 then b else 0) = 0
  split_ifs <;> first | omega | rfl

/-- **Weyl sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** Comparing `diagOpFin2 2 1` and
`diagOpFin2 (5 / 2) 1` achieves exact equality in `positive_eigenvalue_weyl_le` at index `0`. -/
theorem diagOpFin2_weyl_sharpness_witness :
    let T := diagOpFin2 2 1
    let S := diagOpFin2 (5 / 2) 1
    IsCompactOperator T ∧ T.IsPositive ∧ IsCompactOperator S ∧ S.IsPositive ∧
      ‖T - S‖ = 1 / 2 ∧ |T.posEigval 0 - S.posEigval 0| = ‖T - S‖ := by
  intro T S
  have hTc : IsCompactOperator T := isCompactOperator_diagOpFin2 2 1
  have hTp : T.IsPositive := isPositive_diagOpFin2 (by norm_num) (by norm_num)
  have hSc : IsCompactOperator S := isCompactOperator_diagOpFin2 (5 / 2) 1
  have hSp : S.IsPositive := isPositive_diagOpFin2 (by norm_num) (by norm_num)
  have hTe := posEigval_diagOpFin2 (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hSe := posEigval_diagOpFin2 (a := 5 / 2) (b := 1) (by norm_num) (by norm_num)
  have hnorm : ‖T - S‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      have hsq : ‖(T - S) x‖ ^ 2 ≤ (1 / 2 * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have h0 : (T - S) x 0 = (-1 / 2 : ℝ) * x 0 := by
          have hT0 : T x 0 = 2 * x 0 := by simp [T]
          have hS0 : S x 0 = (5 / 2 : ℝ) * x 0 := by simp [S]
          rw [sub_apply, PiLp.sub_apply, hT0, hS0]; ring
        have h1 : (T - S) x 1 = 0 := by
          have hT1 : T x 1 = x 1 := by simp [T]
          have hS1 : S x 1 = x 1 := by simp [S]
          rw [sub_apply, PiLp.sub_apply, hT1, hS1]; ring
        rw [h0, h1]
        calc ((-1 / 2 : ℝ) * x 0) ^ 2 + 0 ^ 2
            = (1 / 2 : ℝ) ^ 2 * x 0 ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
              gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
      have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
      have he₀1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
      have hdiff : ‖(T - S) e₀‖ = 1 / 2 := by
        have hsq : ‖(T - S) e₀‖ ^ 2 = (1 / 2) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          have h0 : (T - S) e₀ 0 = -1 / 2 := by
            have hT0 : T e₀ 0 = 2 * e₀ 0 := by simp [T]
            have hS0 : S e₀ 0 = (5 / 2 : ℝ) * e₀ 0 := by simp [S]
            rw [sub_apply, PiLp.sub_apply, hT0, hS0, he₀0]; norm_num
          have h1 : (T - S) e₀ 1 = 0 := by
            have hT1 : T e₀ 1 = e₀ 1 := by simp [T]
            have hS1 : S e₀ 1 = e₀ 1 := by simp [S]
            rw [sub_apply, PiLp.sub_apply, hT1, hS1, he₀1]; norm_num
          rw [h0, h1]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      calc (1 / 2 : ℝ) = ‖(T - S) e₀‖ := hdiff.symm
        _ ≤ ‖T - S‖ * ‖e₀‖ := (T - S).le_opNorm e₀
        _ = ‖T - S‖ := by rw [he₀, mul_one]
  refine ⟨hTc, hTp, hSc, hSp, hnorm, ?_⟩
  rw [hTe.1, hSe.1, hnorm]; norm_num

/-- **Davis–Kahan sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** Comparing
`T = diagOpFin2 2 1` against the rotated operator `S` with eigenvalues `2, 1` and eigenvectors
`(4/5, 3/5), (-3/5, 4/5)` achieves exact equality in both
`norm_one_sub_finiteRankOrthoProj_apply_eigvec_le` and `positive_eigenproj_davisKahan_le` at
`K = 1`, `J = {0}`. -/
theorem diagOpFin2_davisKahan_sharpness_witness :
    ∃ (T S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (dT : PositiveSpectralDecomposition T) (dS : PositiveSpectralDecomposition S),
      dT.eigval 0 = 2 ∧ dT.eigval 1 = 1 ∧ dS.eigval 0 = 2 ∧ dS.eigval 1 = 1 ∧
      ‖T - S‖ = 3 / 5 ∧
      ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) (dT.eigvec 0)‖ =
        ‖T - S‖ / (dT.eigval 0 - dS.eigval 1) ∧
      ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) ∘L
          finiteRankOrthoProj dT.eigvec (Finset.range 1)‖ =
        Real.sqrt 1 * ‖T - S‖ / (dT.eigval 0 - dS.eigval 1) := by
  let T := diagOpFin2 2 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₀ : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • e₀ + (3 / 5 : ℝ) • e₁
  let u₁ : EuclideanSpace ℝ (Fin 2) := (-3 / 5 : ℝ) • e₀ + (4 / 5 : ℝ) • e₁
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • rankOne ℝ u₀ u₀ + rankOne ℝ u₁ u₁
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₁ : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have he_orth : ⟪e₀, e₁⟫_ℝ = 0 := EuclideanSpace.orthonormal_single.2 (by decide)
  have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have he₀1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he₁0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have he₁1 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hu₀0 : u₀ 0 = 4 / 5 := by simp [u₀, he₀0, he₁0]
  have hu₀1 : u₀ 1 = 3 / 5 := by simp [u₀, he₀1, he₁1]
  have hu₁0 : u₁ 0 = -3 / 5 := by simp [u₁, he₀0, he₁0]
  have hu₁1 : u₁ 1 = 4 / 5 := by simp [u₁, he₀1, he₁1]
  have hu₀_norm : ‖u₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hu₀0, hu₀1]; norm_num)
  have hu₁_norm : ‖u₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hu₁0, hu₁1]; norm_num)
  have hu_orth : ⟪u₀, u₁⟫_ℝ = 0 := by
    simp only [u₀, u₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀, he₁, he_orth,
      real_inner_comm e₀ e₁]
    norm_num
  have hTe₀ : T e₀ = (2 : ℝ) • e₀ := by
    ext i; fin_cases i <;> simp [T, diagOpFin2_apply, he₀0, he₀1]
  have hTe₁ : T e₁ = (1 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [T, diagOpFin2_apply, he₁0, he₁1]
  have hrepE (x : EuclideanSpace ℝ (Fin 2)) : x = ⟪e₀, x⟫_ℝ • e₀ + ⟪e₁, x⟫_ℝ • e₁ := by
    ext i
    have hi0 : ⟪e₀, x⟫_ℝ = x 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    have hi1 : ⟪e₁, x⟫_ℝ = x 1 := by simp [e₁, EuclideanSpace.inner_single_left]
    fin_cases i <;> simp [hi0, hi1, he₀0, he₀1, he₁0, he₁1]
  have hu_orth' : ⟪u₁, u₀⟫_ℝ = 0 := (real_inner_comm u₀ u₁).trans hu_orth
  have hu00 : ⟪u₀, u₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
  have hu11 : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
  have hSu₀ : S u₀ = (2 : ℝ) • u₀ := by
    rw [add_apply, smul_apply, rankOne_apply, rankOne_apply, hu00, hu_orth',
      one_smul, zero_smul, add_zero]
  have hSu₁ : S u₁ = (1 : ℝ) • u₁ := by
    rw [add_apply, smul_apply, rankOne_apply, rankOne_apply, hu_orth, hu11,
      zero_smul, smul_zero, zero_add, one_smul]
  have hu₀_in (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪u₀, x⟫_ℝ = (4 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 1 := by
    simp [u₀, e₀, e₁, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  have hu₁_in (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪u₁, x⟫_ℝ = (-3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1 := by
    simp [u₁, e₀, e₁, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  have hrepU (x : EuclideanSpace ℝ (Fin 2)) : x = ⟪u₀, x⟫_ℝ • u₀ + ⟪u₁, x⟫_ℝ • u₁ := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₀0, hu₁0,
        hu₀_in, hu₁_in]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₀1, hu₁1,
        hu₀_in, hu₁_in]
      ring
  let dT := orthonormalSpectralDecompFin2 (T := T) (a := 2) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) he₀ he₁ he_orth hTe₀ hTe₁ hrepE
  let dS := orthonormalSpectralDecompFin2 (T := S) (a := 2) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) hu₀_norm hu₁_norm hu_orth hSu₀ hSu₁ hrepU
  have hS_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      S x i = 2 * (⟪u₀, x⟫_ℝ * u₀ i) + ⟪u₁, x⟫_ℝ * u₁ i := by
    simp only [S, add_apply, smul_apply, rankOne_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  have hTS_norm_apply (x : EuclideanSpace ℝ (Fin 2)) : ‖(T - S) x‖ = 3 / 5 * ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (T - S) x 0 = (9 / 25 : ℝ) * x 0 - (12 / 25 : ℝ) * x 1 := by
      have hTx0 : T x 0 = 2 * x 0 := by simp [T]
      rw [sub_apply, PiLp.sub_apply, hTx0, hS_coord, hu₀0, hu₁0, hu₀_in, hu₁_in]
      ring
    have h1 : (T - S) x 1 = -(12 / 25 : ℝ) * x 0 - (9 / 25 : ℝ) * x 1 := by
      have hTx1 : T x 1 = x 1 := by simp [T]
      rw [sub_apply, PiLp.sub_apply, hTx1, hS_coord, hu₀1, hu₁1, hu₀_in, hu₁_in]
      ring
    rw [h0, h1]; ring
  have hnorm_TS : ‖T - S‖ = 3 / 5 := le_antisymm
    (opNorm_le_bound _ (by norm_num) fun x ↦ (hTS_norm_apply x).le)
    (calc (3 / 5 : ℝ) = ‖(T - S) e₀‖ := by rw [hTS_norm_apply e₀, he₀, mul_one]
      _ ≤ ‖T - S‖ * ‖e₀‖ := (T - S).le_opNorm e₀
      _ = ‖T - S‖ := by rw [he₀, mul_one])
  have hz_norm :
      ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) (dT.eigvec 0)‖ = 3 / 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    have hu0_e0 : ⟪u₀, e₀⟫_ℝ = 4 / 5 := by rw [hu₀_in, he₀0, he₀1]; norm_num
    change ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) e₀‖ ^ 2 = (3 / 5) ^ 2
    rw [sub_apply, one_apply_eq_self, finiteRankOrthoProj_apply, Finset.range_one,
      Finset.sum_singleton, show dS.eigvec 0 = u₀ from rfl, hu0_e0,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, hu₀0, hu₀1]
    norm_num
  have hop_norm :
      ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) ∘L
          finiteRankOrthoProj dT.eigvec (Finset.range 1)‖ = 3 / 5 := by
    have hupp := positive_eigenproj_davisKahan_le dS dT (K := 1) subset_rfl
      (show (1 : ℝ) < 2 from by norm_num)
    rw [show dT.eigval 0 = 2 from rfl, show dS.eigval 1 = 1 from rfl, hnorm_TS, Nat.cast_one,
      Real.sqrt_one, one_mul] at hupp
    norm_num at hupp
    refine le_antisymm hupp ?_
    have he0_proj : finiteRankOrthoProj dT.eigvec (Finset.range 1) e₀ = e₀ := by
      rw [finiteRankOrthoProj_apply, Finset.range_one, Finset.sum_singleton,
        show dT.eigvec 0 = e₀ from rfl, real_inner_self_eq_norm_sq, he₀, one_pow, one_smul]
    calc (3 / 5 : ℝ) = ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) (dT.eigvec 0)‖ :=
          hz_norm.symm
      _ = ‖((1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) ∘L
            finiteRankOrthoProj dT.eigvec (Finset.range 1)) e₀‖ := by
          rw [ContinuousLinearMap.comp_apply, he0_proj]; rfl
      _ ≤ ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) ∘L
            finiteRankOrthoProj dT.eigvec (Finset.range 1)‖ * ‖e₀‖ :=
          ContinuousLinearMap.le_opNorm _ e₀
      _ = ‖(1 - finiteRankOrthoProj dS.eigvec (Finset.range 1)) ∘L
            finiteRankOrthoProj dT.eigvec (Finset.range 1)‖ := by rw [he₀, mul_one]
  refine ⟨T, S, dT, dS, rfl, rfl, rfl, rfl, hnorm_TS, ?_, ?_⟩
  · rw [hz_norm, hnorm_TS]; change _ = (3 / 5 : ℝ) / (2 - 1); norm_num
  · rw [hop_norm, hnorm_TS]; change _ = Real.sqrt 1 * (3 / 5 : ℝ) / (2 - 1); norm_num

end Fin2Witness

end ContinuousLinearMap
