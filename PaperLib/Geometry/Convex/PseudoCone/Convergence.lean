module

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Geometry.Convex.Blaschke

/-!
# Convergence and Blaschke Selection for $C$-Pseudo-Cones

This module develops convergence of sequences of $C$-pseudo-cones via Hausdorff convergence of
compact cone caps, proves independence of the slicing direction and uniqueness of limits, and
establishes the Blaschke Selection Theorem for $C$-pseudo-cones, building on
`PaperLib.Geometry.Convex.PseudoCone.Basic` and `PaperLib.Geometry.Convex.Blaschke`.

## Main declarations

- **Convergence of $C$-pseudo-cones**:
  - `Convex.TendstoPseudoCone`, `Convex.tendstoPseudoCone_def`, `Convex.tendstoPseudoCone_iff`,
    `Convex.coneCap_mono`, `Convex.tendstoPseudoCone_const`,
    `Convex.tendstoPseudoCone_congr_dir`, `Convex.tendstoPseudoCone_unique`.
- **Blaschke selection for $C$-pseudo-cones**:
  - `Convex.pseudoCone_blaschke_selection`.

## References

* Rolf Schneider, *A weighted Minkowski theorem for pseudo-cones*, arXiv:2310.19562 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Convergence and Blaschke Selection for $C$-Pseudo-Cones -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convergence of a sequence `Kseq` of sets to `K₀` as $C$-pseudo-cones with respect to a
direction `v`: there is `t₀ > 0` such that all caps at height `t₀` are nonempty and for every
`t ≥ t₀`, `hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t) → 0`. -/
def TendstoPseudoCone (C : ProperCone ℝ E) (v : E) (Kseq : ℕ → Set E) (K₀ : Set E) : Prop :=
  ∃ t₀ > 0, (∀ j, (Kseq j ∩ coneCap C v t₀).Nonempty) ∧
    (K₀ ∩ coneCap C v t₀).Nonempty ∧
    ∀ t ≥ t₀, Tendsto
      (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t))
      atTop (nhds 0)

/-- Definitional unfolding of `Convex.TendstoPseudoCone`. -/
theorem tendstoPseudoCone_def (C : ProperCone ℝ E) (v : E) (Kseq : ℕ → Set E) (K₀ : Set E) :
    TendstoPseudoCone C v Kseq K₀ ↔
      ∃ t₀ > 0, (∀ j, (Kseq j ∩ coneCap C v t₀).Nonempty) ∧
        (K₀ ∩ coneCap C v t₀).Nonempty ∧
        ∀ t ≥ t₀, Tendsto
          (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t))
          atTop (nhds 0) :=
  Iff.rfl

@[simp, grind =]
theorem tendstoPseudoCone_iff {C : ProperCone ℝ E} {v : E} {Kseq : ℕ → Set E} {K₀ : Set E} :
    TendstoPseudoCone C v Kseq K₀ ↔
      ∃ t₀ > 0, (∀ j, (Kseq j ∩ coneCap C v t₀).Nonempty) ∧
        (K₀ ∩ coneCap C v t₀).Nonempty ∧
        ∀ t ≥ t₀, Tendsto
          (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t))
          atTop (nhds 0) :=
  Iff.rfl

/-- Cone caps are monotone in the height parameter `t`. -/
theorem coneCap_mono (C : ProperCone ℝ E) (v : E) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    coneCap C v t₁ ⊆ coneCap C v t₂ :=
  fun _ ⟨hyC, hyt⟩ ↦ ⟨hyC, hyt.trans h⟩

/-- Every constant sequence of $C$-pseudo-cones converges to itself along any interior dual
direction. -/
theorem tendstoPseudoCone_const [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {K : Set E} (hK : IsCPseudoCone C K) :
    TendstoPseudoCone C v (fun _ ↦ K) K := by
  obtain ⟨t₀, ht₀, hne⟩ := hK.exists_coneCap_nonempty hv
  refine ⟨t₀, ht₀, fun _ ↦ hne, hne, fun t _ ↦ ?_⟩
  simp only [hausdorffDist_self_zero]
  exact tendsto_const_nhds

private lemma inner_pos_of_neg_mem_interior_polarCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {y : E} (hy : y ∈ C) (hy0 : y ≠ 0) : 0 < ⟪y, v⟫_ℝ := by
  have hlt := (interior_polarCone_iff C (-v)).mp hv y hy hy0
  rw [inner_neg_left, real_inner_comm] at hlt
  linarith

/-- One-sided convex-combination projection into `{y | ⟪y, v⟫_ℝ ≤ t}`: if `B ⊆ closedBall 0 R` is
convex and contains a strict interior point `q` with `⟪q, v⟫_ℝ < t - δ`, then any point `z ∈ B`
within distance `η` of `x` (where `⟪x, v⟫_ℝ ≤ t`) can be adjusted to a point
`w ∈ B ∩ {y | ⟪y, v⟫_ℝ ≤ t}` with `dist x w ≤ η * (1 + 2 * ‖v‖ * R / δ)`. -/
private lemma exists_mem_inter_halfspace_dist_le
    {B : Set E} {v : E} {t R δ η : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hB_conv : Convex ℝ B) (hB_bdd : B ⊆ Metric.closedBall (0 : E) R)
    {q z x : E} (hq : q ∈ B) (hq_lt : ⟪q, v⟫_ℝ < t - δ)
    (hz : z ∈ B) (hxH : ⟪x, v⟫_ℝ ≤ t) (hxz : dist x z < η) :
    ∃ w ∈ B ∩ {y : E | ⟪y, v⟫_ℝ ≤ t}, dist x w ≤ η * (1 + 2 * ‖v‖ * R / δ) := by
  by_cases hzH : ⟪z, v⟫_ℝ ≤ t
  · refine ⟨z, ⟨hz, hzH⟩, hxz.le.trans ?_⟩
    have hnn : 0 ≤ 2 * ‖v‖ * R / δ := by positivity
    nlinarith
  · push Not at hzH
    have hdiff : ⟪z, v⟫_ℝ - t ≤ η * ‖v‖ := by
      have h1 : ⟪z - x, v⟫_ℝ ≤ ‖z - x‖ * ‖v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 : ‖z - x‖ < η := by rwa [← dist_eq_norm, dist_comm]
      rw [inner_sub_left] at h1
      have h3 : ⟪z, v⟫_ℝ - ⟪x, v⟫_ℝ ≤ η * ‖v‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg v))
      linarith
    set denom : ℝ := ⟪z, v⟫_ℝ - ⟪q, v⟫_ℝ
    have hdenom : δ < denom := by dsimp [denom]; linarith
    have hdenom_pos : 0 < denom := hδ.trans hdenom
    set lam : ℝ := (⟪z, v⟫_ℝ - t) / denom
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hdenom_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    have hlam_le : lam ≤ η * ‖v‖ / δ :=
      (div_le_div_of_nonneg_right hdiff hdenom_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hη.le (norm_nonneg v)) hδ hdenom.le)
    set w : E := (1 - lam) • z + lam • q
    have hwB : w ∈ B := hB_conv hz hq (by linarith) hlam0 (by ring)
    have hwH : ⟪w, v⟫_ℝ ≤ t := by
      dsimp [w]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hne : ⟪z, v⟫_ℝ - ⟪q, v⟫_ℝ ≠ 0 := hdenom_pos.ne'
      have hval : (1 - lam) * ⟪z, v⟫_ℝ + lam * ⟪q, v⟫_ℝ = t := by
        dsimp [lam, denom]; field_simp [hne]; ring
      linarith
    have hdiam : ‖z - q‖ ≤ 2 * R := by
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hz
      have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hq
      linarith [norm_sub_le z q]
    have hzw : dist z w ≤ 2 * R * lam := by
      rw [dist_eq_norm, show z - w = lam • (z - q) by dsimp [w]; module,
        norm_smul, Real.norm_of_nonneg hlam0, mul_comm]
      exact mul_le_mul_of_nonneg_right hdiam hlam0
    refine ⟨w, ⟨hwB, hwH⟩, ?_⟩
    calc dist x w ≤ dist x z + dist z w := dist_triangle x z w
      _ ≤ η + 2 * R * lam := add_le_add hxz.le hzw
      _ ≤ η + 2 * R * (η * ‖v‖ / δ) := by gcongr
      _ = η * (1 + 2 * ‖v‖ * R / δ) := by ring

/-- Helper: halfspace truncation preserves Hausdorff convergence of convex sets bounded in a
common ball whenever the limit set meets the strict open halfspace `{y | ⟪y, v⟫_ℝ < t}`. -/
private lemma tendsto_hausdorffDist_inter_halfspace
    {Aseq : ℕ → Set E} {A₀ : Set E} {v : E} {t : ℝ} {R : ℝ}
    (hR : 0 < R)
    (hAseq_ne : ∀ j, (Aseq j).Nonempty) (hAseq_conv : ∀ j, Convex ℝ (Aseq j))
    (hAseq_bdd : ∀ j, Aseq j ⊆ Metric.closedBall (0 : E) R)
    (hA₀_ne : A₀.Nonempty) (hA₀_conv : Convex ℝ A₀)
    (hA₀_bdd : A₀ ⊆ Metric.closedBall (0 : E) R)
    (hlim : Tendsto (fun j ↦ hausdorffDist (Aseq j) A₀) atTop (nhds 0))
    {p : E} (hp : p ∈ A₀) (hp_lt : ⟪p, v⟫_ℝ < t) :
    Tendsto
      (fun j ↦ hausdorffDist (Aseq j ∩ {y : E | ⟪y, v⟫_ℝ ≤ t}) (A₀ ∩ {y : E | ⟪y, v⟫_ℝ ≤ t}))
      atTop (nhds 0) := by
  set H : Set E := {y : E | ⟪y, v⟫_ℝ ≤ t}
  set δ₀ : ℝ := t - ⟪p, v⟫_ℝ
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hp_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cfac : ℝ := 1 + 2 * ‖v‖ * R / (δ₀ / 2)
  have hCfac : 0 < Cfac := by positivity
  set η : ℝ := min (ε / (2 * Cfac)) (δ₀ / (2 * (‖v‖ + 1)))
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) (div_pos hδ₀ (by positivity))
  filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with j hj
  have hj_lt : hausdorffDist (Aseq j) A₀ < η := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  have hfin : hausdorffEDist (Aseq j) A₀ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hAseq_ne j) hA₀_ne
      (isBounded_closedBall.subset (hAseq_bdd j)) (isBounded_closedBall.subset hA₀_bdd)
  have hηv : η * ‖v‖ < δ₀ / 2 := by
    have hv1 : 0 < ‖v‖ + 1 := by positivity
    have hmul : η * (‖v‖ + 1) ≤ δ₀ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hv1.le).trans_eq (by field_simp [hv1.ne'])
    nlinarith
  have hstep : η * Cfac ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hCfac.le).trans_eq (by field_simp [hCfac.ne'])
  have hdist_le : hausdorffDist (Aseq j ∩ H) (A₀ ∩ H) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · intro x ⟨hxA, hxH⟩
      obtain ⟨y', hy'A, hxy'⟩ := exists_dist_lt_of_hausdorffDist_lt hxA hj_lt hfin
      have hp_lt' : ⟪p, v⟫_ℝ < t - δ₀ / 2 := by dsimp [δ₀]; linarith
      obtain ⟨w, hw, hxw⟩ := exists_mem_inter_halfspace_dist_le hR (half_pos hδ₀) hη
        hA₀_conv hA₀_bdd hp hp_lt' hy'A hxH hxy'
      exact ⟨w, hw, hxw.trans hstep⟩
    · intro y ⟨hyA, hyH⟩
      obtain ⟨pj, hpjA, hpj_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hj_lt hfin
      have hpj_lt : ⟪pj, v⟫_ℝ < t - δ₀ / 2 := by
        have h1 : ⟪pj - p, v⟫_ℝ ≤ ‖pj - p‖ * ‖v‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        rw [inner_sub_left, ← dist_eq_norm] at h1
        have h2 : ⟪pj, v⟫_ℝ - ⟪p, v⟫_ℝ ≤ η * ‖v‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hpj_dist.le (norm_nonneg v))
        dsimp [δ₀] at hηv ⊢
        linarith
      obtain ⟨x', hx'A, hyx'⟩ := exists_dist_lt_of_hausdorffDist_lt' hyA hj_lt hfin
      obtain ⟨w, hw, hyw⟩ := exists_mem_inter_halfspace_dist_le hR (half_pos hδ₀) hη
        (hAseq_conv j) (hAseq_bdd j) hpjA hpj_lt hx'A hyH (by rwa [dist_comm])
      exact ⟨w, hw, hyw.trans hstep⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  linarith

private lemma tendstoPseudoCone_of_dir [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v₁ v₂ : E}
    (hv₁ : -v₁ ∈ interior (polarCone C : Set E))
    (hv₂ : -v₂ ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j))
    (hK₀ : IsCPseudoCone C K₀)
    (h1 : TendstoPseudoCone C v₁ Kseq K₀) :
    TendstoPseudoCone C v₂ Kseq K₀ := by
  obtain ⟨t₁, ht₁, hseq₁, h₀₁, hlim₁⟩ := h1
  obtain ⟨M₁, hM₁pos, hM₁⟩ := (isCompact_coneCap hv₁ t₁).isBounded.exists_pos_norm_le
  set t₂ : ℝ := M₁ * ‖v₂‖ + 1
  have ht₂ : 0 < t₂ := by positivity
  have hcap_sub : coneCap C v₁ t₁ ⊆ coneCap C v₂ t₂ := by
    intro y ⟨hyC, hyv₁⟩
    refine ⟨hyC, ?_⟩
    have hnorm : ‖y‖ ≤ M₁ := hM₁ y ⟨hyC, hyv₁⟩
    have hcs : ⟪y, v₂⟫_ℝ ≤ ‖y‖ * ‖v₂‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v₂)
    have hle : ‖y‖ * ‖v₂‖ ≤ M₁ * ‖v₂‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v₂)
    dsimp [t₂]
    linarith
  obtain ⟨p, hpK₀, hpCap₁⟩ := h₀₁
  have hp_lt : ⟪p, v₂⟫_ℝ < t₂ := by
    have hnorm : ‖p‖ ≤ M₁ := hM₁ p hpCap₁
    have hcs : ⟪p, v₂⟫_ℝ ≤ ‖p‖ * ‖v₂‖ := (le_abs_self _).trans (abs_real_inner_le_norm p v₂)
    have hle : ‖p‖ * ‖v₂‖ ≤ M₁ * ‖v₂‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v₂)
    dsimp [t₂]
    linarith
  refine ⟨t₂, ht₂, fun j ↦ (hseq₁ j).mono (Set.inter_subset_inter_right _ hcap_sub),
    ⟨p, hpK₀, hcap_sub hpCap₁⟩, fun t ht ↦ ?_⟩
  obtain ⟨M₂, hM₂pos, hM₂⟩ := (isCompact_coneCap hv₂ t).isBounded.exists_pos_norm_le
  set R : ℝ := max t₁ (M₂ * ‖v₁‖ + 1)
  have hR₁ : t₁ ≤ R := le_max_left _ _
  have hcap_sub₂ : coneCap C v₂ t ⊆ coneCap C v₁ R := by
    intro y ⟨hyC, hyv₂⟩
    refine ⟨hyC, ?_⟩
    have hnorm : ‖y‖ ≤ M₂ := hM₂ y ⟨hyC, hyv₂⟩
    have hcs : ⟪y, v₁⟫_ℝ ≤ ‖y‖ * ‖v₁‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v₁)
    have hle : ‖y‖ * ‖v₁‖ ≤ M₂ * ‖v₁‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v₁)
    exact le_max_of_le_right (by linarith)
  have hrew : ∀ K : Set E, K ⊆ (C : Set E) →
      K ∩ coneCap C v₂ t =
        (K ∩ coneCap C v₁ R) ∩ {y : E | ⟪y, v₂⟫_ℝ ≤ t} := by
    intro K _
    ext y
    simp only [Set.mem_inter_iff, mem_coneCap, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hyK, hyC, hy2⟩ ↦ ⟨⟨hyK, hcap_sub₂ ⟨hyC, hy2⟩⟩, hy2⟩,
      fun ⟨⟨hyK, hyC, _⟩, hy2⟩ ↦ ⟨hyK, hyC, hy2⟩⟩
  obtain ⟨BR, hBRpos, hBR⟩ := (isCompact_coneCap hv₁ R).isBounded.exists_pos_norm_le
  have hball : ∀ A : Set E, A ⊆ coneCap C v₁ R → A ⊆ Metric.closedBall (0 : E) BR :=
    fun A hA y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hBR y (hA hy)
  have hfun_eq : (fun j ↦ hausdorffDist (Kseq j ∩ coneCap C v₂ t) (K₀ ∩ coneCap C v₂ t)) =
    fun j ↦ hausdorffDist ((Kseq j ∩ coneCap C v₁ R) ∩ {y : E | ⟪y, v₂⟫_ℝ ≤ t})
      ((K₀ ∩ coneCap C v₁ R) ∩ {y : E | ⟪y, v₂⟫_ℝ ≤ t}) := by
    ext j
    rw [hrew (Kseq j) (hKseq j).subset, hrew K₀ hK₀.subset]
  rw [hfun_eq]
  exact tendsto_hausdorffDist_inter_halfspace hBRpos
    (fun j ↦ (hseq₁ j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v₁ hR₁)))
    (fun j ↦ (hKseq j).convex.inter (convex_coneCap C v₁ R))
    (fun j ↦ hball _ Set.inter_subset_right)
    ⟨p, hpK₀, coneCap_mono C v₁ hR₁ hpCap₁⟩
    (hK₀.convex.inter (convex_coneCap C v₁ R))
    (hball _ Set.inter_subset_right)
    (hlim₁ R hR₁)
    ⟨hpK₀, coneCap_mono C v₁ hR₁ hpCap₁⟩
    (lt_of_lt_of_le hp_lt ht)

/-- **Direction independence of $C$-pseudo-cone convergence**: for $C$-pseudo-cones, convergence
`TendstoPseudoCone C v Kseq K₀` does not depend on the choice of direction `v` with
`-v ∈ interior (polarCone C)`. -/
theorem tendstoPseudoCone_congr_dir [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v₁ v₂ : E}
    (hv₁ : -v₁ ∈ interior (polarCone C : Set E))
    (hv₂ : -v₂ ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j))
    (hK₀ : IsCPseudoCone C K₀) :
    TendstoPseudoCone C v₁ Kseq K₀ ↔ TendstoPseudoCone C v₂ Kseq K₀ :=
  ⟨tendstoPseudoCone_of_dir hv₁ hv₂ hKseq hK₀, tendstoPseudoCone_of_dir hv₂ hv₁ hKseq hK₀⟩

/-- **Uniqueness of $C$-pseudo-cone limits**: a sequence converges to at most one
$C$-pseudo-cone. -/
theorem tendstoPseudoCone_unique [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ K₁ : Set E}
    (hK₀ : IsCPseudoCone C K₀) (hK₁ : IsCPseudoCone C K₁)
    (h₀ : TendstoPseudoCone C v Kseq K₀)
    (h₁ : TendstoPseudoCone C v Kseq K₁) : K₀ = K₁ := by
  obtain ⟨t₀, _, hseq₀, hne₀, hlim₀⟩ := h₀
  obtain ⟨t₁, _, _, hne₁, hlim₁⟩ := h₁
  have hcap_eq : ∀ t ≥ max t₀ t₁, K₀ ∩ coneCap C v t = K₁ ∩ coneCap C v t := by
    intro t ht
    have ht₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
    have ht₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
    have hbdd : Bornology.IsBounded (coneCap C v t) := (isCompact_coneCap hv t).isBounded
    have hne₀t : (K₀ ∩ coneCap C v t).Nonempty :=
      hne₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀))
    have hne₁t : (K₁ ∩ coneCap C v t).Nonempty :=
      hne₁.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₁))
    have hfin01 : hausdorffEDist (K₀ ∩ coneCap C v t) (K₁ ∩ coneCap C v t) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hne₀t hne₁t
        (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
    have hzero : hausdorffDist (K₀ ∩ coneCap C v t) (K₁ ∩ coneCap C v t) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hausdorffDist_nonneg
      rw [zero_add]
      have hev₀ := (Metric.tendsto_nhds.mp (hlim₀ t ht₀)) (ε / 2) (half_pos hε)
      have hev₁ := (Metric.tendsto_nhds.mp (hlim₁ t ht₁)) (ε / 2) (half_pos hε)
      obtain ⟨j, hj₀, hj₁⟩ := (hev₀.and hev₁).exists
      have hnej : (Kseq j ∩ coneCap C v t).Nonempty :=
        (hseq₀ j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀))
      have hfin0j : hausdorffEDist (K₀ ∩ coneCap C v t) (Kseq j ∩ coneCap C v t) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded hne₀t hnej
          (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
      have hd₀ : hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t) < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj₀
      have hd₁ : hausdorffDist (Kseq j ∩ coneCap C v t) (K₁ ∩ coneCap C v t) < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj₁
      calc hausdorffDist (K₀ ∩ coneCap C v t) (K₁ ∩ coneCap C v t)
          ≤ hausdorffDist (K₀ ∩ coneCap C v t) (Kseq j ∩ coneCap C v t) +
            hausdorffDist (Kseq j ∩ coneCap C v t) (K₁ ∩ coneCap C v t) :=
            hausdorffDist_triangle hfin0j
        _ = hausdorffDist (Kseq j ∩ coneCap C v t) (K₀ ∩ coneCap C v t) +
            hausdorffDist (Kseq j ∩ coneCap C v t) (K₁ ∩ coneCap C v t) := by
            rw [hausdorffDist_comm]
        _ ≤ ε / 2 + ε / 2 := add_le_add hd₀.le hd₁.le
        _ = ε := add_halves ε
    have hcl₀ : IsClosed (K₀ ∩ coneCap C v t) := hK₀.isClosed.inter (isClosed_coneCap C v t)
    have hcl₁ : IsClosed (K₁ ∩ coneCap C v t) := hK₁.isClosed.inter (isClosed_coneCap C v t)
    exact (hcl₀.hausdorffDist_zero_iff_eq hcl₁ hfin01).mp hzero
  ext x
  set t : ℝ := max (max t₀ t₁) ⟪x, v⟫_ℝ
  have hEq := hcap_eq t (le_max_left _ _)
  have hx_iff : x ∈ K₀ ∩ coneCap C v t ↔ x ∈ K₁ ∩ coneCap C v t := by rw [hEq]
  exact ⟨fun hx ↦ (hx_iff.mp ⟨hx, hK₀.subset hx, le_max_right _ _⟩).1,
    fun hx ↦ (hx_iff.mpr ⟨hx, hK₁.subset hx, le_max_right _ _⟩).1⟩

/-- Cantor diagonal subsequence extraction for a countable family of sequences in compact subsets
of a metric space. -/
private lemma exists_diagonal_subseq {X : Type*} [MetricSpace X]
    (seq : ℕ → ℕ → X) (S : ℕ → Set X) (hS : ∀ k, IsCompact (S k))
    (hmem : ∀ k n, seq k n ∈ S k) :
    ∃ (L : ℕ → X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k, L k ∈ S k ∧ Tendsto (fun n ↦ seq k (φ n)) atTop (nhds (L k)) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ),
      ∃ (y : X) (σ : ℕ → ℕ), y ∈ S k ∧ StrictMono σ ∧
        Tendsto (fun n ↦ seq k (ψ (σ n))) atTop (nhds y) := fun k ψ ↦ by
    obtain ⟨y, hyS, σ, hσ, hlim⟩ := (hS k).tendsto_subseq (fun n ↦ hmem k (ψ n))
    exact ⟨y, σ, hyS, hσ, hlim⟩
  choose yChoice σChoice hyChoice hσChoice hlimChoice using hstep
  let ψ : ℕ → ℕ → ℕ := Nat.rec id fun k prev ↦ prev ∘ σChoice k prev
  have hψ_mono : ∀ k, StrictMono (ψ k) := by
    intro k
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hσChoice k (ψ k))
  have hψ_lim : ∀ k, Tendsto (fun n ↦ seq k (ψ (k + 1) n)) atTop (nhds (yChoice k (ψ k))) :=
    fun k ↦ hlimChoice k (ψ k)
  have hψ_sub : ∀ k d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ψ (k + d) = ψ k ∘ τ := by
    intro k d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      refine ⟨τ ∘ σChoice (k + d) (ψ (k + d)), hτ.comp (hσChoice _ _), ?_⟩
      change ψ (k + d) ∘ σChoice (k + d) (ψ (k + d)) = ψ k ∘ (τ ∘ σChoice (k + d) (ψ (k + d)))
      rw [hEq]
      rfl
  let φ : ℕ → ℕ := fun n ↦ ψ n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    change ψ n n < ψ n (σChoice n (ψ n) (n + 1))
    exact hψ_mono n (lt_of_lt_of_le (Nat.lt_succ_self n) ((hσChoice n (ψ n)).id_le (n + 1)))
  refine ⟨fun k ↦ yChoice k (ψ k), φ, hφ_mono, fun k ↦ ⟨hyChoice k (ψ k), ?_⟩⟩
  have htail : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ m, φ (k + 1 + m) = ψ (k + 1) (τ m) := by
    choose τFam hτMono hτEq using hψ_sub (k + 1)
    let τ : ℕ → ℕ := fun m ↦ τFam m (k + 1 + m)
    have hτ_eq : ∀ m, φ (k + 1 + m) = ψ (k + 1) (τ m) := fun m ↦ by
      change ψ (k + 1 + m) (k + 1 + m) = ψ (k + 1) (τFam m (k + 1 + m))
      rw [hτEq m]
      rfl
    have hτ_mono : StrictMono τ := by
      intro m₁ m₂ hm
      have hlt : φ (k + 1 + m₁) < φ (k + 1 + m₂) := hφ_mono (by omega)
      rw [hτ_eq m₁, hτ_eq m₂] at hlt
      exact (hψ_mono (k + 1)).lt_iff_lt.mp hlt
    exact ⟨τ, hτ_mono, hτ_eq⟩
  obtain ⟨τ, hτ_mono, hτ_eq⟩ := htail
  have hshift : Tendsto (fun m ↦ seq k (φ (k + 1 + m))) atTop (nhds (yChoice k (ψ k))) := by
    simpa only [Function.comp_def, hτ_eq] using (hψ_lim k).comp hτ_mono.tendsto_atTop
  exact (tendsto_add_atTop_iff_nat (k + 1)).mp (by simpa only [Nat.add_comm] using hshift)

/-- If `Aseq n → L` in Hausdorff distance and `xseq n ∈ Aseq n` satisfy `⟪xseq n, v⟫_ℝ ≤ B`,
then the compact limit `L` contains a point `p` with `⟪p, v⟫_ℝ ≤ B`. -/
private lemma exists_mem_limit_inner_le {Aseq : ℕ → Set E} {L : ConvexBody E} {v : E} {B : ℝ}
    (hfin : ∀ n, hausdorffEDist (Aseq n) (L : Set E) ≠ ⊤)
    (hlim : Tendsto (fun n ↦ hausdorffDist (Aseq n) (L : Set E)) atTop (nhds 0))
    {xseq : ℕ → E} (hx_mem : ∀ n, xseq n ∈ Aseq n) (hx_le : ∀ n, ⟪xseq n, v⟫_ℝ ≤ B) :
    ∃ p ∈ (L : Set E), ⟪p, v⟫_ℝ ≤ B := by
  have hex : ∀ n, ∃ y ∈ (L : Set E),
      dist (xseq n) y < hausdorffDist (Aseq n) (L : Set E) + ((n : ℝ) + 1)⁻¹ := fun n ↦
    exists_dist_lt_of_hausdorffDist_lt (hx_mem n) (lt_add_of_pos_right _ (by positivity)) (hfin n)
  choose yseq hyseq_mem hyseq_dist using hex
  obtain ⟨p, hpL, σ, hσ_mono, hp_lim⟩ := L.isCompact.tendsto_subseq hyseq_mem
  refine ⟨p, hpL, ?_⟩
  have hzero : Tendsto (fun n ↦ dist (xseq (σ n)) (yseq (σ n))) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hyseq_dist (σ n)).le) ?_
    have h1 := hlim.comp hσ_mono.tendsto_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (((σ n : ℕ) : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using h1.add h2
  have hinner_diff : Tendsto (fun n ↦ ⟪yseq (σ n) - xseq (σ n), v⟫_ℝ) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hzero.mul_const ‖v‖)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm, dist_comm]) (norm_nonneg v))
  have hinner_lim : Tendsto (fun n ↦ ⟪yseq (σ n), v⟫_ℝ) atTop (nhds ⟪p, v⟫_ℝ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp hp_lim
  have hle : ∀ n, ⟪yseq (σ n), v⟫_ℝ ≤ B + ⟪yseq (σ n) - xseq (σ n), v⟫_ℝ := fun n ↦ by
    rw [inner_sub_left]; linarith [hx_le (σ n)]
  exact le_of_tendsto_of_tendsto hinner_lim
    (by simpa using tendsto_const_nhds.add hinner_diff) (Eventually.of_forall hle)

/-- Every point of a Hausdorff limit `L` is approximated by a sequence in `Aseq n`. -/
private lemma exists_tendsto_of_hausdorffDist_tendsto {Aseq : ℕ → Set E} {L : ConvexBody E}
    (hfin : ∀ n, hausdorffEDist (Aseq n) (L : Set E) ≠ ⊤)
    (hlim : Tendsto (fun n ↦ hausdorffDist (Aseq n) (L : Set E)) atTop (nhds 0))
    {x : E} (hx : x ∈ (L : Set E)) :
    ∃ xseq : ℕ → E, (∀ n, xseq n ∈ Aseq n) ∧ Tendsto xseq atTop (nhds x) := by
  have hex : ∀ n, ∃ y ∈ Aseq n,
      dist y x < hausdorffDist (Aseq n) (L : Set E) + ((n : ℝ) + 1)⁻¹ := fun n ↦
    exists_dist_lt_of_hausdorffDist_lt' hx (lt_add_of_pos_right _ (by positivity)) (hfin n)
  choose xseq hxseq_mem hxseq_dist using hex
  refine ⟨xseq, hxseq_mem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hxseq_dist n).le) ?_
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using hlim.add h2

/-- Any limit of points `xseq n ∈ Aseq n` belongs to the Hausdorff limit `L`. -/
private lemma mem_of_tendsto_of_hausdorffDist_tendsto {Aseq : ℕ → Set E} {L : ConvexBody E}
    (hfin : ∀ n, hausdorffEDist (Aseq n) (L : Set E) ≠ ⊤)
    (hlim : Tendsto (fun n ↦ hausdorffDist (Aseq n) (L : Set E)) atTop (nhds 0))
    {xseq : ℕ → E} {x : E} (hxseq : ∀ n, xseq n ∈ Aseq n)
    (hx_lim : Tendsto xseq atTop (nhds x)) : x ∈ (L : Set E) := by
  rw [L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
  rw [zero_add]
  have hev1 := (Metric.tendsto_nhds.mp hx_lim) (ε / 2) (half_pos hε)
  have hev2 := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hd : hausdorffDist (Aseq n) (L : Set E) < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hn2
  obtain ⟨y, hyL, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt (hxseq n) hd (hfin n)
  refine (infDist_le_dist_of_mem hyL).trans ?_
  calc dist x y ≤ dist x (xseq n) + dist (xseq n) y := dist_triangle _ _ _
    _ = dist (xseq n) x + dist (xseq n) y := by rw [dist_comm]
    _ ≤ ε / 2 + ε / 2 := add_le_add hn1.le hxy.le
    _ = ε := add_halves ε

/-- Truncating Hausdorff convergence of cone caps from height `Rm` down to `t ≤ Rm`. -/
private lemma tendsto_hausdorffDist_coneCap_trunc [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {Lm : ConvexBody E} {Rm t : ℝ} (htRm : t ≤ Rm)
    (hcap_ne : ∀ n, (Kseq n ∩ coneCap C v Rm).Nonempty)
    (hcap_conv : ∀ n, Convex ℝ (Kseq n ∩ coneCap C v Rm))
    (hLm_sub : (Lm : Set E) ⊆ coneCap C v Rm)
    (hLm_lim : Tendsto (fun n ↦ hausdorffDist (Kseq n ∩ coneCap C v Rm) (Lm : Set E))
      atTop (nhds 0))
    {p : E} (hpLm : p ∈ (Lm : Set E)) (hp_lt : ⟪p, v⟫_ℝ < t) :
    Tendsto (fun n ↦ hausdorffDist (Kseq n ∩ coneCap C v t) ((Lm : Set E) ∩ coneCap C v t))
      atTop (nhds 0) := by
  obtain ⟨BR, hBRpos, hBR⟩ := (isCompact_coneCap hv Rm).isBounded.exists_pos_norm_le
  have hrew_seq : ∀ n, (Kseq n ∩ coneCap C v Rm) ∩ {y : E | ⟪y, v⟫_ℝ ≤ t} =
      Kseq n ∩ coneCap C v t := fun n ↦ by
    ext y; simp only [Set.mem_inter_iff, mem_coneCap, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hyK, hyC, _⟩, hyt⟩ ↦ ⟨hyK, hyC, hyt⟩,
      fun ⟨hyK, hyC, hyt⟩ ↦ ⟨⟨hyK, hyC, hyt.trans htRm⟩, hyt⟩⟩
  have hrew_L : (Lm : Set E) ∩ {y : E | ⟪y, v⟫_ℝ ≤ t} = (Lm : Set E) ∩ coneCap C v t := by
    ext y; simp only [Set.mem_inter_iff, mem_coneCap, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hyL, hyt⟩ ↦ ⟨hyL, (hLm_sub hyL).1, hyt⟩, fun ⟨hyL, _, hyt⟩ ↦ ⟨hyL, hyt⟩⟩
  have htrunc := tendsto_hausdorffDist_inter_halfspace hBRpos hcap_ne hcap_conv
    (fun n y hy ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hBR y hy.2)
    Lm.nonempty Lm.convex
    (fun y hy ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hBR y (hLm_sub hy))
    hLm_lim hpLm hp_lt
  simpa only [hrew_seq, hrew_L] using htrunc

/-- Compatibility across cap heights: if `Kseq n ∩ coneCap C v Rk → Lk` and
`Kseq n ∩ coneCap C v Rm → Lm` with `Rk ≤ Rm` and `Lm` meeting `{y | ⟪y, v⟫_ℝ < Rk}`, then
`(Lk : Set E) = (Lm : Set E) ∩ coneCap C v Rk`. -/
private lemma limit_cap_compat [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {Lk Lm : ConvexBody E} {Rk Rm : ℝ} (hRkm : Rk ≤ Rm)
    (hcap_ne : ∀ n, (Kseq n ∩ coneCap C v Rm).Nonempty)
    (hcap_conv : ∀ n, Convex ℝ (Kseq n ∩ coneCap C v Rm))
    (hfin_k : ∀ n, hausdorffEDist (Kseq n ∩ coneCap C v Rk) (Lk : Set E) ≠ ⊤)
    (hLk_sub : (Lk : Set E) ⊆ coneCap C v Rk) (hLm_sub : (Lm : Set E) ⊆ coneCap C v Rm)
    (hLk_lim : Tendsto (fun n ↦ hausdorffDist (Kseq n ∩ coneCap C v Rk) (Lk : Set E))
      atTop (nhds 0))
    (hLm_lim : Tendsto (fun n ↦ hausdorffDist (Kseq n ∩ coneCap C v Rm) (Lm : Set E))
      atTop (nhds 0))
    {p : E} (hpLm : p ∈ (Lm : Set E)) (hp_lt : ⟪p, v⟫_ℝ < Rk) :
    (Lk : Set E) = (Lm : Set E) ∩ coneCap C v Rk := by
  have htrunc := tendsto_hausdorffDist_coneCap_trunc hv hRkm hcap_ne hcap_conv
    hLm_sub hLm_lim hpLm hp_lt
  have hbdd : Bornology.IsBounded (coneCap C v Rk) := (isCompact_coneCap hv Rk).isBounded
  have hne_rhs : ((Lm : Set E) ∩ coneCap C v Rk).Nonempty :=
    ⟨p, hpLm, (hLm_sub hpLm).1, hp_lt.le⟩
  have hfin : hausdorffEDist (Lk : Set E) ((Lm : Set E) ∩ coneCap C v Rk) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded Lk.nonempty hne_rhs
      (hbdd.subset hLk_sub) (hbdd.subset Set.inter_subset_right)
  have hzero : hausdorffDist (Lk : Set E) ((Lm : Set E) ∩ coneCap C v Rk) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hausdorffDist_nonneg
    rw [zero_add]
    have hev1 := (Metric.tendsto_nhds.mp hLk_lim) (ε / 2) (half_pos hε)
    have hev2 := (Metric.tendsto_nhds.mp htrunc) (ε / 2) (half_pos hε)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hfin1 : hausdorffEDist (Lk : Set E) (Kseq n ∩ coneCap C v Rk) ≠ ⊤ := by
      rw [hausdorffEDist_comm]; exact hfin_k n
    have hd1 : hausdorffDist (Kseq n ∩ coneCap C v Rk) (Lk : Set E) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hn1
    have hd2 : hausdorffDist (Kseq n ∩ coneCap C v Rk) ((Lm : Set E) ∩ coneCap C v Rk) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hn2
    calc hausdorffDist (Lk : Set E) ((Lm : Set E) ∩ coneCap C v Rk)
        ≤ hausdorffDist (Lk : Set E) (Kseq n ∩ coneCap C v Rk) +
          hausdorffDist (Kseq n ∩ coneCap C v Rk) ((Lm : Set E) ∩ coneCap C v Rk) :=
          hausdorffDist_triangle hfin1
      _ = hausdorffDist (Kseq n ∩ coneCap C v Rk) (Lk : Set E) +
          hausdorffDist (Kseq n ∩ coneCap C v Rk) ((Lm : Set E) ∩ coneCap C v Rk) := by
          rw [hausdorffDist_comm]
      _ ≤ ε / 2 + ε / 2 := add_le_add hd1.le hd2.le
      _ = ε := add_halves ε
  exact (Lk.isCompact.isClosed.hausdorffDist_zero_iff_eq
    (Lm.isCompact.isClosed.inter (isClosed_coneCap C v Rk)) hfin).mp hzero

/-- The union `K₀ = ⋃ k, L k` of compatible limit cone caps is a pseudo-cone. -/
private lemma isPseudoCone_iUnion_limit_caps
    {C : ProperCone ℝ E} {v : E} {Kseq : ℕ → Set E}
    (hKseq : ∀ n, IsCPseudoCone C (Kseq n))
    {b₀ : ℝ} (hb₀ : 0 < b₀) (hlow : ∀ n, b₀ ≤ pseudoConeDist (Kseq n))
    {R : ℕ → ℝ} (hR_ge : ∀ k : ℕ, (k : ℝ) ≤ R k)
    {L : ℕ → ConvexBody E} (hL_sub : ∀ k, (L k : Set E) ⊆ coneCap C v (R k))
    (hL_compat : ∀ k m, k ≤ m → (L k : Set E) = (L m : Set E) ∩ coneCap C v (R k))
    (hL_approx : ∀ k, ∀ x ∈ (L k : Set E),
      ∃ xseq : ℕ → E, (∀ n, xseq n ∈ Kseq n ∩ coneCap C v (R k)) ∧ Tendsto xseq atTop (nhds x))
    (hL_mem_of_lim : ∀ m, ∀ {xseq : ℕ → E} {x : E},
      (∀ n, xseq n ∈ Kseq n ∩ coneCap C v (R m)) →
      Tendsto xseq atTop (nhds x) → x ∈ (L m : Set E)) :
    IsPseudoCone (⋃ k : ℕ, (L k : Set E)) := by
  set K₀ : Set E := ⋃ k : ℕ, (L k : Set E)
  have hL_mono : ∀ k m, k ≤ m → (L k : Set E) ⊆ (L m : Set E) := fun k m hkm ↦ by
    rw [hL_compat k m hkm]; exact Set.inter_subset_left
  have hK₀_cap : ∀ k, K₀ ∩ coneCap C v (R k) = (L k : Set E) := fun k ↦ by
    refine subset_antisymm ?_
      (Set.subset_inter (Set.subset_iUnion (fun i ↦ (L i : Set E)) k) (hL_sub k))
    rintro x ⟨hxK₀, hxCap⟩
    rcases Set.mem_iUnion.mp hxK₀ with ⟨m, hxm⟩
    rw [hL_compat k (max k m) (le_max_left _ _)]
    exact ⟨hL_mono m (max k m) (le_max_right _ _) hxm, hxCap⟩
  have hK₀_sub : K₀ ⊆ (C : Set E) := fun _ hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩; exact (hL_sub k hxk).1
  refine ⟨(L 0).nonempty.mono (Set.subset_iUnion (fun i ↦ (L i : Set E)) 0), ?_, ?_, ?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro yseq y hyseq hlim
    have hinner_lim : Tendsto (fun n ↦ ⟪yseq n, v⟫_ℝ) atTop (nhds ⟪y, v⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim
    obtain ⟨B, _, hB⟩ := (Metric.isBounded_range_of_tendsto _ hinner_lim).exists_pos_norm_le
    set k : ℕ := Nat.ceil B
    have hyseq_mem : ∀ n, yseq n ∈ (L k : Set E) := fun n ↦ by
      rw [← hK₀_cap k]
      refine ⟨hyseq n, hK₀_sub (hyseq n), ?_⟩
      have h1 : ⟪yseq n, v⟫_ℝ ≤ B := (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using hB (⟪yseq n, v⟫_ℝ) ⟨n, rfl⟩)
      exact (h1.trans (Nat.le_ceil B)).trans (hR_ge k)
    exact Set.mem_iUnion.mpr ⟨k, (L k).isCompact.isClosed.mem_of_tendsto hlim
      (Eventually.of_forall hyseq_mem)⟩
  · intro x hx y hy a b ha hb hab
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    rcases Set.mem_iUnion.mp hy with ⟨m, hym⟩
    exact Set.mem_iUnion.mpr ⟨max k m,
      (L (max k m)).convex (hL_mono k _ (le_max_left _ _) hxk)
        (hL_mono m _ (le_max_right _ _) hym) ha hb hab⟩
  · intro h0
    rcases Set.mem_iUnion.mp h0 with ⟨k, hk0⟩
    obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ := hL_approx k 0 hk0
    have hge : ∀ n, b₀ ≤ ‖xseq n‖ := fun n ↦
      (hlow n).trans (pseudoConeDist_le_norm (hxseq_mem n).1)
    have hle0 : b₀ ≤ 0 := ge_of_tendsto (by simpa using hxseq_lim.norm) (Eventually.of_forall hge)
    linarith
  · intro x hx c hc
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ := hL_approx k x hxk
    set m : ℕ := Nat.ceil (c * R k)
    have hcm : c * R k ≤ R m := (Nat.le_ceil _).trans (hR_ge m)
    have hcx_mem : ∀ n, c • xseq n ∈ Kseq n ∩ coneCap C v (R m) := fun n ↦ by
      have h1 : c • xseq n ∈ Kseq n :=
        (hKseq n).isPseudoCone.smul_mem_of_one_le (hxseq_mem n).1 hc
      refine ⟨h1, (hKseq n).subset h1, ?_⟩
      rw [real_inner_smul_left]
      exact (mul_le_mul_of_nonneg_left (hxseq_mem n).2.2 (by linarith)).trans hcm
    exact Set.mem_iUnion.mpr ⟨m, hL_mem_of_lim m hcx_mem (hxseq_lim.const_smul c)⟩

/-- The recession cone of the union `K₀ = ⋃ k, L k` of limit cone caps equals `C`. -/
private lemma recessionCone_iUnion_limit_caps [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} (hKseq : ∀ n, IsCPseudoCone C (Kseq n))
    {R : ℕ → ℝ} (hR_ge : ∀ k : ℕ, (k : ℝ) ≤ R k)
    {L : ℕ → ConvexBody E} (hL_sub : ∀ k, (L k : Set E) ⊆ coneCap C v (R k))
    (hL_approx : ∀ k, ∀ x ∈ (L k : Set E),
      ∃ xseq : ℕ → E, (∀ n, xseq n ∈ Kseq n ∩ coneCap C v (R k)) ∧ Tendsto xseq atTop (nhds x))
    (hL_mem_of_lim : ∀ m, ∀ {xseq : ℕ → E} {x : E},
      (∀ n, xseq n ∈ Kseq n ∩ coneCap C v (R m)) →
      Tendsto xseq atTop (nhds x) → x ∈ (L m : Set E)) :
    Set.recessionCone ℝ (⋃ k : ℕ, (L k : Set E)) = (C : PointedCone ℝ E) := by
  set K₀ : Set E := ⋃ k : ℕ, (L k : Set E)
  have hK₀_sub : K₀ ⊆ (C : Set E) := fun _ hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩; exact (hL_sub k hxk).1
  ext w
  constructor
  · intro hw
    obtain ⟨x₀, hx₀⟩ := (L 0).nonempty.mono (Set.subset_iUnion (fun i ↦ (L i : Set E)) 0)
    have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • x₀ + w ∈ (C : Set E) := fun n ↦ by
      have hposn : 0 < (n : ℝ) + 1 := by positivity
      have hmem : x₀ + ((n : ℝ) + 1) • w ∈ K₀ :=
        Set.mem_recessionCone.mp hw x₀ hx₀ ((n : ℝ) + 1) hposn.le
      have hCmem : ((n : ℝ) + 1)⁻¹ • (x₀ + ((n : ℝ) + 1) • w) ∈ (C : Set E) :=
        C.smul_mem (hK₀_sub hmem) (inv_nonneg.mpr hposn.le)
      rwa [smul_add, smul_smul, inv_mul_cancel₀ hposn.ne', one_smul] at hCmem
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x₀ + w) atTop (nhds w) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (hinv.smul_const x₀).add tendsto_const_nhds
    exact C.isClosed.mem_of_tendsto hlim (Eventually.of_forall hray)
  · intro hw
    rw [Set.mem_recessionCone]
    intro x hx t ht
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ := hL_approx k x hxk
    have hwv : 0 ≤ ⟪w, v⟫_ℝ := by
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact (inner_pos_of_neg_mem_interior_polarCone hv hw hw0).le
    set m : ℕ := Nat.ceil (R k + t * ⟪w, v⟫_ℝ)
    have hrm : R k + t * ⟪w, v⟫_ℝ ≤ R m := (Nat.le_ceil _).trans (hR_ge m)
    have hshift_mem : ∀ n, xseq n + t • w ∈ Kseq n ∩ coneCap C v (R m) := fun n ↦ by
      have hw_rec : w ∈ Set.recessionCone ℝ (Kseq n) := (hKseq n).recessionCone_eq.symm ▸ hw
      have h1 : xseq n + t • w ∈ Kseq n :=
        Set.mem_recessionCone.mp hw_rec (xseq n) (hxseq_mem n).1 t ht
      refine ⟨h1, (hKseq n).subset h1, ?_⟩
      rw [inner_add_left, real_inner_smul_left]
      linarith [(hxseq_mem n).2.2, hrm]
    exact Set.mem_iUnion.mpr ⟨m, hL_mem_of_lim m hshift_mem (hxseq_lim.add tendsto_const_nhds)⟩

/-- **Blaschke Selection Theorem for $C$-pseudo-cones**: if `Kseq` is a sequence of
$C$-pseudo-cones whose distances from the origin are uniformly bounded between `0 < b₀` and `B₀`,
and `-v ∈ interior (polarCone C)`, then `Kseq` admits a subsequence converging in the
$C$-pseudo-cone sense to a $C$-pseudo-cone `K₀`. -/
theorem pseudoCone_blaschke_selection [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} (hKseq : ∀ j, IsCPseudoCone C (Kseq j))
    {b₀ B₀ : ℝ} (hb₀ : 0 < b₀)
    (hlow : ∀ j, b₀ ≤ pseudoConeDist (Kseq j))
    (hhigh : ∀ j, pseudoConeDist (Kseq j) ≤ B₀) :
    ∃ (K₀ : Set E) (φ : ℕ → ℕ), IsCPseudoCone C K₀ ∧ StrictMono φ ∧
      TendstoPseudoCone C v (Kseq ∘ φ) K₀ := by
  have hmin_ex : ∀ j, ∃ x ∈ Kseq j, ‖x‖ = pseudoConeDist (Kseq j) := fun j ↦ by
    obtain ⟨x, hx, hnorm, _⟩ := (hKseq j).isPseudoCone.exists_norm_eq_pseudoConeDist
    exact ⟨x, hx, hnorm⟩
  choose xMin hxMin_mem hxMin_norm using hmin_ex
  have hB₀ : 0 < B₀ := lt_of_lt_of_le hb₀ ((hlow 0).trans (hhigh 0))
  have hxMin_inner : ∀ j, ⟪xMin j, v⟫_ℝ ≤ B₀ * ‖v‖ := fun j ↦
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right (hxMin_norm j ▸ hhigh j) (norm_nonneg v))
  set M : ℕ := Nat.ceil (B₀ * ‖v‖) + 1
  let R : ℕ → ℝ := fun k ↦ (M + k : ℝ)
  have hR_gt : ∀ k, B₀ * ‖v‖ < R k := fun k ↦ by
    dsimp [R, M]; push_cast
    linarith [Nat.le_ceil (B₀ * ‖v‖), show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hR_ge : ∀ k : ℕ, (k : ℝ) ≤ R k := fun k ↦ by
    dsimp [R]; linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hR_pos : ∀ k, 0 < R k := fun k ↦ lt_of_le_of_lt (mul_nonneg hB₀.le (norm_nonneg v)) (hR_gt k)
  let capBody : ℕ → ℕ → ConvexBody E := fun k j ↦
    ⟨Kseq j ∩ coneCap C v (R k),
      (hKseq j).convex.inter (convex_coneCap C v (R k)),
      (isCompact_coneCap hv (R k)).of_isClosed_subset
        ((hKseq j).isClosed.inter (isClosed_coneCap C v (R k))) Set.inter_subset_right,
      ⟨xMin j, hxMin_mem j, (hKseq j).subset (hxMin_mem j), (hxMin_inner j).trans (hR_gt k).le⟩⟩
  obtain ⟨L, φ, hφ_mono, hL⟩ := exists_diagonal_subseq capBody
    (fun k ↦ {A : ConvexBody E | (A : Set E) ⊆ coneCap C v (R k)})
    (fun k ↦ ConvexBody.isCompact_setOf_subset (isCompact_coneCap hv (R k)))
    (fun _ _ ↦ Set.inter_subset_right)
  have hL_sub : ∀ k, (L k : Set E) ⊆ coneCap C v (R k) := fun k ↦ (hL k).1
  have hL_lim : ∀ k, Tendsto
      (fun n ↦ hausdorffDist (Kseq (φ n) ∩ coneCap C v (R k)) (L k : Set E))
      atTop (nhds 0) := fun k ↦ by
    have h := tendsto_iff_dist_tendsto_zero.mp (hL k).2
    simp only [← ConvexBody.hausdorffDist_coe] at h
    exact h
  have hfin : ∀ k n, hausdorffEDist (Kseq (φ n) ∩ coneCap C v (R k)) (L k : Set E) ≠ ⊤ :=
    fun k n ↦ ConvexBody.hausdorffEDist_ne_top (K := capBody k (φ n)) (L := L k)
  have hL_strict : ∀ k, ∃ p ∈ (L k : Set E), ⟪p, v⟫_ℝ ≤ B₀ * ‖v‖ := fun k ↦
    exists_mem_limit_inner_le (hfin k) (hL_lim k)
      (fun n ↦ ⟨hxMin_mem (φ n), (hKseq (φ n)).subset (hxMin_mem (φ n)),
        (hxMin_inner (φ n)).trans (hR_gt k).le⟩) (fun n ↦ hxMin_inner (φ n))
  have hL_approx : ∀ k, ∀ x ∈ (L k : Set E),
      ∃ xseq : ℕ → E, (∀ n, xseq n ∈ Kseq (φ n) ∩ coneCap C v (R k)) ∧
        Tendsto xseq atTop (nhds x) := fun k _ hx ↦
    exists_tendsto_of_hausdorffDist_tendsto (hfin k) (hL_lim k) hx
  have hL_mem_of_lim : ∀ m, ∀ {xseq : ℕ → E} {x : E},
      (∀ n, xseq n ∈ Kseq (φ n) ∩ coneCap C v (R m)) →
      Tendsto xseq atTop (nhds x) → x ∈ (L m : Set E) := fun m _ _ hxseq hlim ↦
    mem_of_tendsto_of_hausdorffDist_tendsto (hfin m) (hL_lim m) hxseq hlim
  have hL_compat : ∀ k m, k ≤ m → (L k : Set E) = (L m : Set E) ∩ coneCap C v (R k) := by
    intro k m hkm
    obtain ⟨p, hpLm, hp_le⟩ := hL_strict m
    exact limit_cap_compat hv (by dsimp [R]; exact_mod_cast Nat.add_le_add_left hkm M)
      (fun n ↦ (capBody m (φ n)).nonempty) (fun n ↦ (capBody m (φ n)).convex) (hfin k)
      (hL_sub k) (hL_sub m) (hL_lim k) (hL_lim m) hpLm (lt_of_le_of_lt hp_le (hR_gt k))
  set K₀ : Set E := ⋃ k : ℕ, (L k : Set E)
  have hK₀_cap : ∀ k, K₀ ∩ coneCap C v (R k) = (L k : Set E) := fun k ↦ by
    refine subset_antisymm ?_
      (Set.subset_inter (Set.subset_iUnion (fun i ↦ (L i : Set E)) k) (hL_sub k))
    rintro x ⟨hxK₀, hxCap⟩
    rcases Set.mem_iUnion.mp hxK₀ with ⟨m, hxm⟩
    rw [hL_compat k (max k m) (le_max_left _ _)]
    exact ⟨((hL_compat m (max k m) (le_max_right _ _)).subset hxm).1, hxCap⟩
  refine ⟨K₀, φ,
    ⟨isPseudoCone_iUnion_limit_caps (fun n ↦ hKseq (φ n)) hb₀ (fun n ↦ hlow (φ n))
        hR_ge hL_sub hL_compat hL_approx hL_mem_of_lim,
      recessionCone_iUnion_limit_caps hv (fun n ↦ hKseq (φ n))
        hR_ge hL_sub hL_approx hL_mem_of_lim⟩,
    hφ_mono, R 0, hR_pos 0, fun n ↦ (capBody 0 (φ n)).nonempty,
    by rw [hK₀_cap 0]; exact (L 0).nonempty, fun t ht ↦ ?_⟩
  set m : ℕ := Nat.ceil t
  have htm : t ≤ R m := (Nat.le_ceil t).trans (hR_ge m)
  obtain ⟨p, hpLm, hp_le⟩ := hL_strict m
  have hrew_K₀ : (L m : Set E) ∩ coneCap C v t = K₀ ∩ coneCap C v t := by
    rw [← hK₀_cap m, Set.inter_assoc, Set.inter_eq_right.mpr (coneCap_mono C v htm)]
  have htrunc := tendsto_hausdorffDist_coneCap_trunc hv htm
    (fun n ↦ (capBody m (φ n)).nonempty) (fun n ↦ (capBody m (φ n)).convex)
    (hL_sub m) (hL_lim m) hpLm (lt_of_le_of_lt hp_le ((hR_gt 0).trans_le ht))
  simpa only [Function.comp_apply, hrew_K₀] using htrunc

end Convergence

end Convex
