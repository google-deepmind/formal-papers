module

public import PaperLib.Analysis.Sobolev.ConvexPoincare.HyperplaneBisection

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Finite Convex Needle Partitions

This module iterates `ConvexPoincare.convex_hyperplane_bisect` cyclically over all coordinate
pairs `i < j` to partition any bounded, open, nonempty convex set
`V ⊂ EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) up to Lebesgue measure zero into finitely many open
convex cells `S k ⊆ V`, each preserving `∫ x in S k, g x = 0` for a given zero-mean integrable
function `g` and lying within distance `δ` of a 1D affine line `{p + t • e | t ∈ ℝ}`.

The `δ`-cylinder bound is established via an explicit two-dimensional projected triangle measure
estimate (`proj_triangle_det_le`) combined with Lagrange's identity
`∑ i j, (eᵢ yⱼ - eⱼ yᵢ)² = 2 ‖y‖²` for unit vectors `e ⊥ y`.

## Main declarations

* `ConvexPoincare.exists_convex_needle_partition`: finite partition of a bounded, open, nonempty
  convex domain into zero-mean open convex pieces lying inside `δ`-cylinders around 1D lines.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*,
  Arch. Math. 80 (2003), 394–398.
* Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth, *Modeling the
  process of speciation using a multi-scale framework including error estimates*,
  arXiv:2102.04746 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ConvexPoincare

open Filter Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Cyclic Hyperplane Bisection Passes -/

private def pairList (d : ℕ) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun i ↦ ((List.finRange d).filter fun j ↦ i < j).map (i, ·)

private lemma mem_pairList_iff {d : ℕ} (p : Fin d × Fin d) :
    p ∈ pairList d ↔ p.1 < p.2 := by
  simp only [pairList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨j, hij, rfl⟩⟩
    exact hij
  · intro h
    exact ⟨p.1, p.2, h, rfl⟩

private def IsCellValid {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (B : Fin d × Fin d → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S ⊆ V ∧ IsOpen S ∧ Bornology.IsBounded S ∧ Convex ℝ S ∧ S.Nonempty ∧
    ∫ x in S, g x = 0 ∧
    ∀ q : Fin d × Fin d, q.1 < q.2 → (volume (coordProj2 q.1 q.2 '' S)).toReal ≤ B q

private lemma bisectListRaw {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g V volume)
    (p : Fin d × Fin d) (hp : p.1 ≠ p.2)
    (L : List (Set (EuclideanSpace ℝ (Fin d)))) (B : Fin d × Fin d → ℝ)
    (hL_valid : ∀ S ∈ L, IsCellValid V g B S)
    (hL_pw : L.Pairwise Disjoint) :
    ∃ L' : List (Set (EuclideanSpace ℝ (Fin d))),
      (L ≠ [] → L' ≠ []) ∧
      (∀ S' ∈ L', ∃ S ∈ L, S' ⊆ S) ∧
      (∀ S' ∈ L', IsCellValid V g (Function.update B p ((1 / 2 : ℝ) * B p)) S') ∧
      L'.Pairwise Disjoint ∧
      volume ((⋃ S ∈ L, S) \ ⋃ S' ∈ L', S') = 0 := by
  induction L with
  | nil =>
    refine ⟨[], fun h ↦ absurd rfl h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      List.Pairwise.nil, by simp⟩
  | cons S rest ih =>
    have hS := hL_valid S (by simp)
    rcases hS with ⟨hSV, hS_open, hS_bdd, hS_conv, hS_ne, hS_int, hS_proj⟩
    have hpw := List.pairwise_cons.1 hL_pw
    obtain ⟨L_rest, _, hsub_rest, hvalid_rest, hpw_rest, hnull_rest⟩ :=
      ih (fun T hT ↦ hL_valid T (by simp [hT])) hpw.2
    obtain ⟨v, t, _, hSp_sub, hSm_sub, hSp_open, hSm_open, hSp_bdd, hSm_bdd,
        hSp_conv, hSm_conv, hSp_ne, hSm_ne, hdisj, hdiff_null, hSp_int, hSm_int,
        hSp_proj, hSm_proj⟩ :=
      convex_hyperplane_bisect hp hS_open hS_bdd hS_conv hS_ne (hg.mono_set hSV) hS_int
    let Sp := {x ∈ S | t < ⟪v, x⟫}
    let Sm := {x ∈ S | ⟪v, x⟫ < t}
    let B' := Function.update B p ((1 / 2 : ℝ) * B p)
    have hproj_bound : ∀ (S' : Set (EuclideanSpace ℝ (Fin d))) (hS' : S' ⊆ S)
        (hp_bd : (volume (coordProj2 p.1 p.2 '' S')).toReal ≤
          (1 / 2 : ℝ) * (volume (coordProj2 p.1 p.2 '' S)).toReal),
        ∀ q : Fin d × Fin d, q.1 < q.2 → (volume (coordProj2 q.1 q.2 '' S')).toReal ≤ B' q := by
      intro S' hS' hp_bd q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [B', Function.update_self]
        exact hp_bd.trans (mul_le_mul_of_nonneg_left (hS_proj q hq) (by norm_num))
      · simp only [B', Function.update_of_ne hqp]
        have hU_bdd : Bornology.IsBounded (coordProj2 q.1 q.2 '' S) :=
          (coordProj2 q.1 q.2).lipschitzWith.isBounded_image hS_bdd
        exact (ENNReal.toReal_mono hU_bdd.measure_lt_top.ne
          (measure_mono (Set.image_mono hS'))).trans (hS_proj q hq)
    refine ⟨Sp :: Sm :: L_rest, fun _ ↦ List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
    · intro S' hS'
      simp only [List.mem_cons] at hS'
      rcases hS' with rfl | rfl | hT'
      · exact ⟨S, by simp, hSp_sub⟩
      · exact ⟨S, by simp, hSm_sub⟩
      · obtain ⟨T, hT, hsub⟩ := hsub_rest S' hT'
        exact ⟨T, by simp [hT], hsub⟩
    · intro S' hS'
      simp only [List.mem_cons] at hS'
      rcases hS' with rfl | rfl | hT'
      · exact ⟨hSp_sub.trans hSV, hSp_open, hSp_bdd, hSp_conv, hSp_ne, hSp_int,
          hproj_bound Sp hSp_sub hSp_proj⟩
      · exact ⟨hSm_sub.trans hSV, hSm_open, hSm_bdd, hSm_conv, hSm_ne, hSm_int,
          hproj_bound Sm hSm_sub hSm_proj⟩
      · exact hvalid_rest S' hT'
    · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hpw_rest⟩⟩
      · intro T' hT'
        simp only [List.mem_cons] at hT'
        rcases hT' with rfl | hT'
        · exact hdisj
        · obtain ⟨T, hT, hsub⟩ := hsub_rest T' hT'
          exact (hpw.1 T hT).mono hSp_sub hsub
      · intro T' hT'
        obtain ⟨T, hT, hsub⟩ := hsub_rest T' hT'
        exact (hpw.1 T hT).mono hSm_sub hsub
    · have hsub_null : (⋃ T ∈ S :: rest, T) \ (⋃ T' ∈ Sp :: Sm :: L_rest, T') ⊆
          (S \ (Sp ∪ Sm)) ∪ ((⋃ T ∈ rest, T) \ ⋃ T' ∈ L_rest, T') := by
        rintro x ⟨hxL, hxnot⟩
        rcases Set.mem_iUnion₂.1 hxL with ⟨T, hT, hxT⟩
        have hxnot' : ∀ T' ∈ Sp :: Sm :: L_rest, x ∉ T' := fun T' hT' hxT' ↦
          hxnot (Set.mem_iUnion₂.2 ⟨T', hT', hxT'⟩)
        rcases List.mem_cons.1 hT with rfl | hT_rest
        · exact Or.inl ⟨hxT, fun h ↦ h.elim (hxnot' Sp (by simp)) (hxnot' Sm (by simp))⟩
        · refine Or.inr ⟨Set.mem_iUnion₂.2 ⟨T, hT_rest, hxT⟩, fun h ↦ ?_⟩
          rcases Set.mem_iUnion₂.1 h with ⟨T', hT', hxT'⟩
          exact hxnot' T' (by simp [hT']) hxT'
      exact le_antisymm (((measure_mono hsub_null).trans (measure_union_le _ _)).trans_eq
        (by rw [hdiff_null, hnull_rest, zero_add])) bot_le

private lemma bisectListForPairs {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g V volume)
    (plist : List (Fin d × Fin d)) (hplist : ∀ p ∈ plist, p.1 ≠ p.2)
    (L : List (Set (EuclideanSpace ℝ (Fin d)))) (B : Fin d × Fin d → ℝ)
    (hB_nn : ∀ q, 0 ≤ B q)
    (hL_valid : ∀ S ∈ L, IsCellValid V g B S)
    (hL_pw : L.Pairwise Disjoint) :
    ∃ (L' : List (Set (EuclideanSpace ℝ (Fin d)))) (B' : Fin d × Fin d → ℝ),
      (L ≠ [] → L' ≠ []) ∧
      (∀ q, 0 ≤ B' q) ∧
      (∀ q, B' q ≤ B q) ∧
      (∀ p ∈ plist, B' p ≤ (1 / 2 : ℝ) * B p) ∧
      (∀ S' ∈ L', IsCellValid V g B' S') ∧
      L'.Pairwise Disjoint ∧
      volume ((⋃ S ∈ L, S) \ ⋃ S' ∈ L', S') = 0 := by
  induction plist generalizing L B with
  | nil =>
    exact ⟨L, B, id, hB_nn, fun _ ↦ le_rfl, fun _ h ↦ by simp at h, hL_valid, hL_pw, by simp⟩
  | cons p ps ih =>
    have hp : p.1 ≠ p.2 := hplist p (by simp)
    obtain ⟨L₁, hne₁, _, hvalid₁, hpw₁, hnull₁⟩ := bisectListRaw hg p hp L B hL_valid hL_pw
    let B₁ := Function.update B p ((1 / 2 : ℝ) * B p)
    have hB₁_nn : ∀ q, 0 ≤ B₁ q := fun q ↦ by
      by_cases hqp : q = p <;> simp [B₁, hqp, hB_nn q, hB_nn p]
    have hB₁_le : ∀ q, B₁ q ≤ B q := fun q ↦ by
      by_cases hqp : q = p
      · subst hqp; simp [B₁]; linarith [hB_nn q]
      · simp [B₁, hqp]
    obtain ⟨L₂, B₂, hne₂, hB₂_nn, hB₂_le, hB₂_half, hvalid₂, hpw₂, hnull₂⟩ :=
      ih (fun q hq ↦ hplist q (by simp [hq])) L₁ B₁ hB₁_nn hvalid₁ hpw₁
    refine ⟨L₂, B₂, fun h ↦ hne₂ (hne₁ h), hB₂_nn, fun q ↦ (hB₂_le q).trans (hB₁_le q), ?_,
      hvalid₂, hpw₂, ?_⟩
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · calc B₂ q ≤ B₁ q := hB₂_le q
          _ = (1 / 2 : ℝ) * B q := by simp [B₁]
      · calc B₂ q ≤ (1 / 2 : ℝ) * B₁ q := hB₂_half q hq
          _ ≤ (1 / 2 : ℝ) * B q := mul_le_mul_of_nonneg_left (hB₁_le q) (by norm_num)
    · have hsub : (⋃ S ∈ L, S) \ (⋃ S'' ∈ L₂, S'') ⊆
          ((⋃ S ∈ L, S) \ ⋃ S' ∈ L₁, S') ∪ ((⋃ S' ∈ L₁, S') \ ⋃ S'' ∈ L₂, S'') := by
        intro x ⟨hxL, hxnot⟩
        by_cases hx1 : x ∈ ⋃ S' ∈ L₁, S'
        · exact Or.inr ⟨hx1, hxnot⟩
        · exact Or.inl ⟨hxL, hx1⟩
      exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
        (by rw [hnull₁, hnull₂, zero_add])) bot_le

/-! ### 2. Quantitative Cylinder Bound and Needle Partition -/

private lemma proj_triangle_det_le {d : ℕ} {i j : Fin d}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    {p q x : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) (hq : q ∈ S) (hx : x ∈ S) :
    (Real.pi / 16) * |((q - p) i * (x - p) j - (q - p) j * (x - p) i)| ≤
      (volume (coordProj2 i j '' S)).toReal := by
  let u := q - p
  let w := x - p
  let E2 := EuclideanSpace ℝ (Fin 2)
  let c : E2 := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let B₀ : Set E2 := Metric.ball c (1 / 4 : ℝ)
  let L : E2 →ₗ[ℝ] E2 :=
    { toFun := fun z ↦ z 0 • coordProj2 i j u + z 1 • coordProj2 i j w
      map_add' := fun z₁ z₂ ↦ by
        change (z₁ 0 + z₂ 0) • coordProj2 i j u + (z₁ 1 + z₂ 1) • coordProj2 i j w =
          (z₁ 0 • coordProj2 i j u + z₁ 1 • coordProj2 i j w) +
            (z₂ 0 • coordProj2 i j u + z₂ 1 • coordProj2 i j w)
        simp only [add_smul]
        abel
      map_smul' := fun r z ↦ by
        change (r * z 0) • coordProj2 i j u + (r * z 1) • coordProj2 i j w =
          r • (z 0 • coordProj2 i j u + z 1 • coordProj2 i j w)
        simp only [smul_add, smul_smul] }
  have hB₀_sub : (fun y ↦ coordProj2 i j p + y) '' (L '' B₀) ⊆ coordProj2 i j '' S := by
    rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hz_norm : ‖z - c‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have hd : dist z c < 1 / 4 := hz
      rw [dist_eq_norm] at hd
      exact pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
    have hcoord : ∀ k : Fin 2, |z k - c k| < 1 / 4 := by
      intro k
      have hsq : (z k - c k) ^ 2 ≤ ‖z - c‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hl : (z k - c k) ^ 2 = ‖(z - c) k‖ ^ 2 := by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        exact hl.trans_le
          (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖(z - c) m‖) (Finset.mem_univ k))
      have hlt : (z k - c k) ^ 2 < (1 / 4 : ℝ) ^ 2 := hsq.trans_lt hz_norm
      nlinarith [sq_abs (z k - c k), abs_nonneg (z k - c k)]
    have hz0_pos : 0 < z 0 := by have := abs_lt.1 (hcoord 0); dsimp [c] at this; linarith
    have hz0_lt : z 0 < 1 / 2 := by have := abs_lt.1 (hcoord 0); dsimp [c] at this; linarith
    have hz1_pos : 0 < z 1 := by have := abs_lt.1 (hcoord 1); dsimp [c] at this; linarith
    have hz1_lt : z 1 < 1 / 2 := by have := abs_lt.1 (hcoord 1); dsimp [c] at this; linarith
    let s := z 0 + z 1
    have hs_pos : 0 < s := by linarith
    have hs_lt : s < 1 := by linarith
    let mid := (z 0 / s) • q + (z 1 / s) • x
    have hmid : mid ∈ S := hS_conv hq hx (div_nonneg hz0_pos.le hs_pos.le)
      (div_nonneg hz1_pos.le hs_pos.le) (by rw [← add_div, div_self hs_pos.ne'])
    let pt := (1 - s) • p + s • mid
    have hpt_S : pt ∈ S := hS_conv hp hmid (sub_nonneg.2 hs_lt.le) hs_pos.le (by ring)
    have hpt_eq : pt = p + z 0 • u + z 1 • w := by
      simp only [pt, mid, u, w, smul_add, smul_smul, sub_smul, one_smul]
      rw [mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      simp only [s, add_smul, smul_sub]
      abel
    refine ⟨pt, hpt_S, ?_⟩
    rw [hpt_eq, map_add, map_add, map_smul, map_smul, add_assoc]
    rfl
  have hdet : LinearMap.det L = u i * w j - u j * w i := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b L 0 0 = u i := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, L, coordProj2_def]
    have h01 : LinearMap.toMatrix b b L 0 1 = w i := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, L, coordProj2_def]
    have h10 : LinearMap.toMatrix b b L 1 0 = u j := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, L, coordProj2_def]
    have h11 : LinearMap.toMatrix b b L 1 1 = w j := by
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, L, coordProj2_def]
    rw [h00, h01, h10, h11]
    ring
  have hvol_B₀ : volume B₀ = ENNReal.ofReal ((1 / 4 : ℝ) ^ 2 * Real.pi) := by
    dsimp [B₀]
    rw [EuclideanSpace.volume_ball_fin_two c (1 / 4),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  have hvol_trans : volume ((fun y ↦ coordProj2 i j p + y) '' (L '' B₀)) = volume (L '' B₀) := by
    have heq : (fun y ↦ coordProj2 i j p + y) '' (L '' B₀) =
        (fun y ↦ -coordProj2 i j p + y) ⁻¹' (L '' B₀) := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro hy; exact ⟨-coordProj2 i j p + y, hy, by abel⟩
    rw [heq, measure_preimage_add]
  have hvol_le : volume (L '' B₀) ≤ volume (coordProj2 i j '' S) := by
    rw [← hvol_trans]
    exact measure_mono hB₀_sub
  rw [MeasureTheory.Measure.addHaar_image_linearMap volume L B₀, hdet, hvol_B₀,
    ← ENNReal.ofReal_mul (abs_nonneg _)] at hvol_le
  have hfin : volume (coordProj2 i j '' S) ≠ ⊤ :=
    ((coordProj2 i j).lipschitzWith.isBounded_image hS_bdd).measure_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin hvol_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (by positivity))] at hreal
  linarith

private lemma lagrange_cylinder_of_proj_bound {d : ℕ} (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    {δ η : ℝ} (hδ : 0 < δ) (hη_nn : 0 ≤ η)
    (hη_le : (d : ℝ) * ((16 / Real.pi) * η / δ) ≤ δ)
    (hproj : ∀ i j : Fin d, i < j → (volume (coordProj2 i j '' S)).toReal ≤ η) :
    ∃ (p e : EuclideanSpace ℝ (Fin d)), ‖e‖ = 1 ∧
      ∀ x ∈ S, ‖x - p - ⟪e, x - p⟫ • e‖ ≤ δ := by
  by_cases hdiam : ∀ p ∈ S, ∀ q ∈ S, ‖q - p‖ ≤ δ
  · obtain ⟨p, hp⟩ := hS_ne
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    refine ⟨p, e, he, fun x hx ↦ ?_⟩
    let w := x - p
    let y := w - ⟪e, w⟫ • e
    have horth : ⟪y, ⟪e, w⟫ • e⟫ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
      simp [real_inner_comm]
    have hpyth : ‖y‖ ^ 2 + ‖⟪e, w⟫ • e‖ ^ 2 = ‖w‖ ^ 2 := by
      have hw : w = y + ⟪e, w⟫ • e := by simp [y]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (⟪e, w⟫ • e) horth
      simp only [← sq, ← hw] at h
      exact h.symm
    have hsq : ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖⟪e, w⟫ • e‖]
    have hy_le : ‖y‖ ≤ ‖w‖ := by nlinarith [norm_nonneg y, norm_nonneg w]
    exact hy_le.trans (hdiam p hp x hx)
  · push Not at hdiam
    obtain ⟨p, hp, q, hq, hqp⟩ := hdiam
    have hqp_pos : 0 < ‖q - p‖ := hδ.trans hqp
    let e : EuclideanSpace ℝ (Fin d) := (‖q - p‖)⁻¹ • (q - p)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hqp_pos.le), inv_mul_cancel₀ hqp_pos.ne']
    refine ⟨p, e, he, fun x hx ↦ ?_⟩
    let w := x - p
    let y := w - ⟪e, w⟫ • e
    have hy_orth : ⟪e, y⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        sub_self]
    have hpair_bd : ∀ i j : Fin d, |e i * y j - e j * y i| ≤ (16 / Real.pi) * η / δ := by
      intro i j
      have hmin : |((q - p) i * w j - (q - p) j * w i)| ≤ (16 / Real.pi) * η := by
        rcases lt_trichotomy i j with hij | rfl | hij
        · have hle := (proj_triangle_det_le hS_bdd hS_conv hp hq hx).trans (hproj i j hij)
          have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
          calc |((q - p) i * w j - (q - p) j * w i)| =
                (16 / Real.pi) * ((Real.pi / 16) * |((q - p) i * w j - (q - p) j * w i)|) := by
                  field_simp
            _ ≤ (16 / Real.pi) * η := mul_le_mul_of_nonneg_left hle (by positivity)
        · rw [show (q - p) i * w i - (q - p) i * w i = 0 by ring, abs_zero]
          positivity
        · have hle := (proj_triangle_det_le hS_bdd hS_conv hp hq hx).trans (hproj j i hij)
          have heq : |((q - p) i * w j - (q - p) j * w i)| =
              |((q - p) j * w i - (q - p) i * w j)| := by
            rw [← abs_neg]; congr 1; ring
          rw [heq]
          calc |((q - p) j * w i - (q - p) i * w j)| =
                (16 / Real.pi) * ((Real.pi / 16) * |((q - p) j * w i - (q - p) i * w j)|) := by
                  field_simp
            _ ≤ (16 / Real.pi) * η := mul_le_mul_of_nonneg_left hle (by positivity)
      have hscale : |((q - p) i * w j - (q - p) j * w i)| = ‖q - p‖ * |e i * y j - e j * y i| := by
        have hqp_eq : q - p = ‖q - p‖ • e := by
          simp [e, smul_smul, mul_inv_cancel₀ hqp_pos.ne']
        have hw_eq : w = y + ⟪e, w⟫ • e := by simp [y]
        have halg : (q - p) i * w j - (q - p) j * w i = ‖q - p‖ * (e i * y j - e j * y i) := by
          conv_lhs => rw [hqp_eq, hw_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [halg, abs_mul, abs_of_pos hqp_pos]
      rw [hscale] at hmin
      have hdiv : |e i * y j - e j * y i| ≤ (16 / Real.pi) * η / ‖q - p‖ :=
        (le_div_iff₀' hqp_pos).2 hmin
      exact hdiv.trans (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hη_nn) hδ hqp.le)
    have hlagrange : ∑ i : Fin d, ∑ j : Fin d, (e i * y j - e j * y i) ^ 2 = 2 * ‖y‖ ^ 2 := by
      have he_sq : ∑ i : Fin d, e i ^ 2 = 1 := by
        have h := congrArg (· ^ 2) he
        rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have hy_sq : ∑ j : Fin d, y j ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hey : ∑ i : Fin d, e i * y i = 0 := by
        rw [← hy_orth, PiLp.inner_apply]
        simp [mul_comm]
      have hid : ∀ i j : Fin d, (e i * y j - e j * y i) ^ 2 =
          e i ^ 2 * y j ^ 2 + e j ^ 2 * y i ^ 2 - 2 * (e i * y i) * (e j * y j) := fun i j ↦ by
        ring
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, he_sq, hy_sq, hey]
      simp only [one_mul, mul_zero, sub_zero]
      rw [hy_sq]
      ring
    have hsum_bd : 2 * ‖y‖ ^ 2 ≤ ((d : ℝ) * ((16 / Real.pi) * η / δ)) ^ 2 := by
      rw [← hlagrange]
      let C := (16 / Real.pi) * η / δ
      have hC_nn : 0 ≤ C := by positivity
      have hterm : ∀ i j : Fin d, (e i * y j - e j * y i) ^ 2 ≤ C ^ 2 := fun i j ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpair_bd i j) 2
      have hsum : ∑ i : Fin d, ∑ j : Fin d, (e i * y j - e j * y i) ^ 2 ≤
          ∑ _i : Fin d, ∑ _j : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      calc ∑ i : Fin d, ∑ j : Fin d, (e i * y j - e j * y i) ^ 2 ≤
            (d : ℝ) * ((d : ℝ) * C ^ 2) := hsum
        _ = ((d : ℝ) * C) ^ 2 := by ring
    have hsq_le : ‖y‖ ^ 2 ≤ δ ^ 2 := by
      have h1 : ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      have h2 : ((d : ℝ) * ((16 / Real.pi) * η / δ)) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hη_le 2
      exact (h1.trans hsum_bd).trans h2
    nlinarith [norm_nonneg y, hδ]

private lemma bisectListIter {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g V volume)
    (L : List (Set (EuclideanSpace ℝ (Fin d)))) (B₀ : Fin d × Fin d → ℝ)
    (hB₀_nn : ∀ q, 0 ≤ B₀ q)
    (hL_valid : ∀ S ∈ L, IsCellValid V g B₀ S)
    (hL_pw : L.Pairwise Disjoint) (r : ℕ) :
    ∃ L' : List (Set (EuclideanSpace ℝ (Fin d))),
      (L ≠ [] → L' ≠ []) ∧
      (∀ S' ∈ L', IsCellValid V g (fun q ↦ (1 / 2 : ℝ) ^ r * B₀ q) S') ∧
      L'.Pairwise Disjoint ∧
      volume ((⋃ S ∈ L, S) \ ⋃ S' ∈ L', S') = 0 := by
  induction r with
  | zero =>
    refine ⟨L, id, ?_, hL_pw, by simp⟩
    intro S hS
    simpa using hL_valid S hS
  | succ k ih =>
    obtain ⟨Lk, hne_k, hvalid_k, hpw_k, hnull_k⟩ := ih
    let Bk : Fin d × Fin d → ℝ := fun q ↦ (1 / 2 : ℝ) ^ k * B₀ q
    have hBk_nn : ∀ q, 0 ≤ Bk q := fun q ↦ mul_nonneg (by positivity) (hB₀_nn q)
    obtain ⟨L', B', hne', _, hB'_le, hB'_half, hvalid', hpw', hnull'⟩ :=
      bisectListForPairs hg (pairList d)
        (fun p hp ↦ ((mem_pairList_iff p).1 hp).ne) Lk Bk hBk_nn hvalid_k hpw_k
    refine ⟨L', fun h ↦ hne' (hne_k h), ?_, hpw', ?_⟩
    · intro S' hS'
      obtain ⟨hSV, hSo, hSb, hSc, hSne, hSi, hSp⟩ := hvalid' S' hS'
      refine ⟨hSV, hSo, hSb, hSc, hSne, hSi, fun q hq ↦ ?_⟩
      have hq_mem : q ∈ pairList d := (mem_pairList_iff q).2 hq
      have hbd := (hSp q hq).trans (hB'_half q hq_mem)
      calc (volume (coordProj2 q.1 q.2 '' S')).toReal ≤ (1 / 2 : ℝ) * Bk q := hbd
        _ = (1 / 2 : ℝ) ^ (k + 1) * B₀ q := by dsimp [Bk]; ring
    · have hsub : (⋃ S ∈ L, S) \ (⋃ S' ∈ L', S') ⊆
          ((⋃ S ∈ L, S) \ ⋃ S₀ ∈ Lk, S₀) ∪ ((⋃ S₀ ∈ Lk, S₀) \ ⋃ S' ∈ L', S') := by
        intro x ⟨hxL, hxnot⟩
        by_cases hxk : x ∈ ⋃ S₀ ∈ Lk, S₀
        · exact Or.inr ⟨hxk, hxnot⟩
        · exact Or.inl ⟨hxL, hxk⟩
      exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
        (by rw [hnull_k, hnull', zero_add])) bot_le

/-- **Finite convex needle partition theorem:** for `d ≥ 2`, any nonempty bounded open convex set
`V ⊂ EuclideanSpace ℝ (Fin d)`, any integrable `g` on `V` with `∫ x in V, g x = 0`, and any
`δ > 0`, there exists a nonempty finite partition of `V` (up to Lebesgue measure zero) into
pairwise disjoint nonempty bounded open convex subsets `S k ⊆ V`, each satisfying
`∫ x in S k, g x = 0` and lying within distance `δ` of a 1D affine line `{p + t • e | t ∈ ℝ}`. -/
theorem exists_convex_needle_partition {d : ℕ} (hd : 2 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_conv : Convex ℝ V)
    (hV_ne : V.Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g V volume)
    (hV_int : ∫ x in V, g x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (S : ι → Set (EuclideanSpace ℝ (Fin d))),
      (∀ k, S k ⊆ V) ∧
      (∀ k, IsOpen (S k)) ∧
      (∀ k, Bornology.IsBounded (S k)) ∧
      (∀ k, Convex ℝ (S k)) ∧
      (∀ k, (S k).Nonempty) ∧
      (∀ k, ∫ x in S k, g x = 0) ∧
      Pairwise (Disjoint on S) ∧
      volume (V \ ⋃ k, S k) = 0 ∧
      (∀ k, ∃ (p e : EuclideanSpace ℝ (Fin d)), ‖e‖ = 1 ∧
        ∀ x ∈ S k, ‖x - p - ⟪e, x - p⟫ • e‖ ≤ δ) := by
  let B₀ : Fin d × Fin d → ℝ := fun q ↦ (volume (coordProj2 q.1 q.2 '' V)).toReal
  have hB₀_nn : ∀ q, 0 ≤ B₀ q := fun _ ↦ ENNReal.toReal_nonneg
  let M₀ : ℝ := ∑ q : Fin d × Fin d, B₀ q
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun q _ ↦ hB₀_nn q
  have hB₀_le_M₀ : ∀ q, B₀ q ≤ M₀ :=
    fun q ↦ Finset.single_le_sum (fun q' _ ↦ hB₀_nn q') (Finset.mem_univ q)
  let η : ℝ := δ ^ 2 * Real.pi / (16 * ((d : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hη_le : (d : ℝ) * ((16 / Real.pi) * η / δ) ≤ δ := by
    have hcalc : (d : ℝ) * ((16 / Real.pi) * η / δ) = δ * ((d : ℝ) / ((d : ℝ) + 1)) := by
      dsimp [η]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hcalc]
    have hfrac : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hfrac hδ.le]
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos hη (by linarith : 0 < M₀ + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_le : (1 / 2 : ℝ) ^ r * M₀ ≤ η := by
    have hr' : (1 / 2 : ℝ) ^ r * (M₀ + 1) < η := (lt_div_iff₀ (by linarith)).1 hr
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
    nlinarith
  have hinit_valid : ∀ S ∈ ([V] : List (Set (EuclideanSpace ℝ (Fin d)))), IsCellValid V g B₀ S := by
    intro S hS
    rw [List.mem_singleton] at hS
    subst hS
    exact ⟨Subset.rfl, hV_open, hV_bdd, hV_conv, hV_ne, hV_int, fun _ _ ↦ le_rfl⟩
  obtain ⟨L', hne', hvalid', hpw', hnull'⟩ :=
    bisectListIter hg [V] B₀ hB₀_nn hinit_valid (List.pairwise_singleton _ _) r
  have hL'_ne : L' ≠ [] := hne' (List.cons_ne_nil _ _)
  have hlen_pos : 0 < L'.length := List.length_pos_of_ne_nil hL'_ne
  let ι := Fin L'.length
  have hι_ne : Nonempty ι := ⟨⟨0, hlen_pos⟩⟩
  let S : ι → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ L'[k]
  have hS_mem : ∀ k : ι, S k ∈ L' := fun k ↦ List.getElem_mem k.isLt
  refine ⟨ι, inferInstance, hι_ne, S,
    fun k ↦ (hvalid' (S k) (hS_mem k)).1,
    fun k ↦ (hvalid' (S k) (hS_mem k)).2.1,
    fun k ↦ (hvalid' (S k) (hS_mem k)).2.2.1,
    fun k ↦ (hvalid' (S k) (hS_mem k)).2.2.2.1,
    fun k ↦ (hvalid' (S k) (hS_mem k)).2.2.2.2.1,
    fun k ↦ (hvalid' (S k) (hS_mem k)).2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    have hpw_get := List.pairwise_iff_getElem.1 hpw'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw_get k₁.val k₂.val k₁.isLt k₂.isLt hlt
    · exact (hpw_get k₂.val k₁.val k₂.isLt k₁.isLt hgt).symm
  · have hU_eq : (⋃ T ∈ ([V] : List (Set (EuclideanSpace ℝ (Fin d)))), T) = V := by
      simp
    have hU'_eq : (⋃ T ∈ L', T) = ⋃ k : ι, S k := by
      ext x
      simp only [mem_iUnion, exists_prop, S]
      constructor
      · rintro ⟨T, hT, hxT⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hT
        exact ⟨⟨k, hk⟩, hxT⟩
      · rintro ⟨k, hxk⟩
        exact ⟨L'[k], List.getElem_mem k.isLt, hxk⟩
    rw [← hU_eq, ← hU'_eq]
    exact hnull'
  · intro k
    have hk := hvalid' (S k) (hS_mem k)
    refine lagrange_cylinder_of_proj_bound hd hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hδ hη.le hη_le
      fun i j hij ↦ ?_
    have h1 := hk.2.2.2.2.2.2 (i, j) hij
    have h2 : (1 / 2 : ℝ) ^ r * B₀ (i, j) ≤ (1 / 2 : ℝ) ^ r * M₀ :=
      mul_le_mul_of_nonneg_left (hB₀_le_M₀ (i, j)) (by positivity)
    exact (h1.trans h2).trans hpow_le

end ConvexPoincare
