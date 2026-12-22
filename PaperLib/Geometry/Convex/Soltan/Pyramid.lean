module

public import PaperLib.Geometry.Convex.Soltan.SmoothNormal
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Geometry.Convex.FullSimplex

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Pyramid Directions, Blow-Up Lemma, and Affine Independence of Apices

This module develops pyramid directions of compact convex sets and their role in Soltan's
homothetic intersection theorem:

- **Pyramid directions** (`Convex.IsPyramidDirection`): unit vectors `u` for which `⟪·, u⟫` attains
  a unique minimum on `S` at an apex `a ∈ S` strictly below the support value `H_S(u)` such that
  `S` lies in the convex hull of `{a}` and the maximizing face `{x ∈ S | ⟪x, u⟫ = H_S(u)}`.
- **Blow-up pyramid lemma** (`Convex.smoothNormals_subset_isPyramidDirection`): under Soltan's
  homothetic intersection hypothesis for compact convex sets `K, M` with `0 ∈ interior (K ∩ M)`,
  every smooth unit outer normal of `K` or `M` is a pyramid direction for `K ∩ M`.
- **Affine independence and finiteness**: distinct pyramid directions have distinct, affinely
  independent apices (`Convex.IsPyramidDirection.affineIndependent_apices_of_injective`), forcing
  the set of pyramid directions to be finite of cardinality at most `Module.finrank ℝ E + 1`
  (`Convex.finite_isPyramidDirection_and_ncard_le`).
- **Witnesses**: `-e₀` is a pyramid direction of `TauCeti.fullSimplex 2`
  (`Convex.isPyramidDirection_neg_single_zero_fullSimplex_two`), whereas `+e₀` is not
  (`Convex.not_isPyramidDirection_single_zero_fullSimplex_two`).
-/

public section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Pyramid directions -/

section PyramidDirectionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector `u : E` is a **pyramid direction** for `S ⊆ E` if `⟪·, u⟫` attains a unique
minimum on `S` at an apex `a ∈ S` strictly below `sSup ((fun x ↦ ⟪x, u⟫) '' S)`, and `S` lies in
the convex hull of `{a}` together with the maximizing face `{x ∈ S | ⟪x, u⟫ = H_S(u)}`. -/
@[expose] def IsPyramidDirection (S : Set E) (u : E) : Prop :=
  ‖u‖ = 1 ∧
    ∃ a ∈ S,
      (∀ x ∈ S, ⟪a, u⟫ ≤ ⟪x, u⟫) ∧
      (∀ x ∈ S, ⟪x, u⟫ = ⟪a, u⟫ → x = a) ∧
      ⟪a, u⟫ < sSup ((fun x : E ↦ ⟪x, u⟫) '' S) ∧
      S ⊆ convexHull ℝ ({a} ∪ {x ∈ S | ⟪x, u⟫ = sSup ((fun x : E ↦ ⟪x, u⟫) '' S)})

/-- Definitional unfolding of `Convex.IsPyramidDirection`. -/
theorem isPyramidDirection_def (S : Set E) (u : E) :
    IsPyramidDirection S u =
      (‖u‖ = 1 ∧
        ∃ a ∈ S,
          (∀ x ∈ S, ⟪a, u⟫ ≤ ⟪x, u⟫) ∧
          (∀ x ∈ S, ⟪x, u⟫ = ⟪a, u⟫ → x = a) ∧
          ⟪a, u⟫ < sSup ((fun x : E ↦ ⟪x, u⟫) '' S) ∧
          S ⊆ convexHull ℝ ({a} ∪ {x ∈ S | ⟪x, u⟫ = sSup ((fun x : E ↦ ⟪x, u⟫) '' S)})) :=
  rfl

/-- Characterization of `Convex.IsPyramidDirection`. -/
@[simp, grind =]
theorem isPyramidDirection_iff {S : Set E} {u : E} :
    IsPyramidDirection S u ↔
      ‖u‖ = 1 ∧
        ∃ a ∈ S,
          (∀ x ∈ S, ⟪a, u⟫ ≤ ⟪x, u⟫) ∧
          (∀ x ∈ S, ⟪x, u⟫ = ⟪a, u⟫ → x = a) ∧
          ⟪a, u⟫ < sSup ((fun x : E ↦ ⟪x, u⟫) '' S) ∧
          S ⊆ convexHull ℝ ({a} ∪ {x ∈ S | ⟪x, u⟫ = sSup ((fun x : E ↦ ⟪x, u⟫) '' S)}) :=
  Iff.rfl

/-- A pyramid direction has unit norm. -/
theorem IsPyramidDirection.norm_eq_one {S : Set E} {u : E} (h : IsPyramidDirection S u) :
    ‖u‖ = 1 :=
  h.1

end PyramidDirectionDefs

/-! ### Blow-up pyramid lemma -/

section BlowUpStep3

private lemma mem_vadd_smul_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (d : E) {α : ℝ} (hα : α ≠ 0) (S : Set E) (y : E) :
    y ∈ d +ᵥ α • S ↔ α⁻¹ • (y - d) ∈ S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hα, vadd_eq_add,
    neg_add_eq_sub]

private lemma bddAbove_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_cpt : IsCompact S) (u : E) : BddAbove ((fun x : E ↦ ⟪x, u⟫) '' S) :=
  (hS_cpt.image (continuous_id.inner continuous_const)).bddAbove

private lemma sSup_inner_vadd_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (d : E) {α : ℝ} (hα : 0 < α)
    (u : E) :
    sSup ((fun y : E ↦ ⟪y, u⟫) '' (d +ᵥ α • S)) =
      ⟪d, u⟫ + α * sSup ((fun x : E ↦ ⟪x, u⟫) '' S) := by
  have hS_bdd := bddAbove_inner hS_cpt u
  have hP_bdd := bddAbove_inner ((hS_cpt.smul α).vadd d) u
  obtain ⟨s₀, hs₀⟩ := hS_ne
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨⟪d + α • s₀, u⟫, d + α • s₀, ⟨α • s₀, ⟨s₀, hs₀, rfl⟩, rfl⟩, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ S, d + α • s = y :=
      ⟨α⁻¹ • (y - d), (mem_vadd_smul_iff d hα.ne' S y).mp hy,
        by rw [smul_inv_smul₀ hα.ne', add_sub_cancel]⟩
    dsimp only
    rw [inner_add_left, real_inner_smul_left]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨s, hs, rfl⟩) hα.le)
  · have hle : sSup ((fun x : E ↦ ⟪x, u⟫) '' S) ≤
        (sSup ((fun y : E ↦ ⟪y, u⟫) '' (d +ᵥ α • S)) - ⟪d, u⟫) / α := by
      refine csSup_le ⟨⟪s₀, u⟫, s₀, hs₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hb := le_csSup hP_bdd
        ⟨d + α • x, (mem_vadd_smul_iff d hα.ne' S _).mpr (by simpa [hα.ne'] using hx), rfl⟩
      dsimp only at hb
      rw [inner_add_left, real_inner_smul_left] at hb
      rw [le_div_iff₀ hα]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at hmul
    linarith

private lemma inter_vadd_homothetic_swap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K M : Set E}
    (h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ M))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ M) = v +ᵥ r • (K ∩ M)) :
    ∀ z : E, (interior (M ∩ (z +ᵥ K))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ M ∩ (z +ᵥ K) = v +ᵥ r • (M ∩ K) := by
  intro z hz
  have hinter : M ∩ (z +ᵥ K) = z +ᵥ (K ∩ ((-z) +ᵥ M)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxM, y, hyK, rfl⟩; exact ⟨y, ⟨hyK, z + y, hxM, by abel⟩, rfl⟩
    · rintro ⟨y, ⟨hyK, w, hwM, hwy⟩, rfl⟩
      exact ⟨(show z + y = w by rw [← hwy]; abel) ▸ hwM, y, hyK, rfl⟩
  rw [hinter, interior_vadd] at hz
  obtain ⟨_, w, hw, rfl⟩ := hz
  obtain ⟨v, r, hr, heq⟩ := h_hom (-z) ⟨w, hw⟩
  exact ⟨z + v, r, hr, by rw [hinter, heq, Set.inter_comm M K, vadd_vadd]⟩

private lemma exists_ball_subset_inter_blowup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K M : Set E}
    (hK_conv : Convex ℝ K) (hM_conv : Convex ℝ M) (h0_K : (0 : E) ∈ interior K)
    {p₀ q₀ w : E} (hq₀ : q₀ ∈ M) (hgp₀ : gauge K p₀ = 1) (hwp₀ : ⟪w, p₀⟫ = 1)
    (hgrad : HasGradientAt (gauge K) w p₀) (hw_ne : w ≠ 0)
    {ρ_S : ℝ} (hρ_S : 0 < ρ_S) (hball_M : Metric.ball (0 : E) ρ_S ⊆ M) :
    let ρ' := min (ρ_S / 2) ((2 * ‖w‖)⁻¹)
    0 < ρ' ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let t := ((k : ℝ) + 2)⁻¹
      Metric.ball ((1 - t) • p₀) (t * ρ') ⊆ K ∩ (((1 - t) • (p₀ - q₀)) +ᵥ M) := by
  intro ρ'
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hρ' : 0 < ρ' := lt_min (half_pos hρ_S) (inv_pos.mpr (mul_pos two_pos hwn))
  have hM₀ : 0 < ρ' + ‖p₀‖ := by positivity
  have hev := (Asymptotics.isLittleO_iff.mp (hasGradientAt_iff_isLittleO.mp hgrad))
    (show 0 < (4 * (ρ' + ‖p₀‖))⁻¹ by positivity)
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.eventually_nhds_iff.mp hev
  have ht_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_ev : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 2)⁻¹ * (ρ' + ‖p₀‖) < δ := by
    have hmul : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ * (ρ' + ‖p₀‖)) atTop (𝓝 0) := by
      simpa using ht_tend.mul (tendsto_const_nhds (x := ρ' + ‖p₀‖))
    exact hmul.eventually (gt_mem_nhds hδ)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp h_ev
  refine ⟨hρ', k₀, fun k hk x hx ↦ ?_⟩
  set t : ℝ := ((k : ℝ) + 2)⁻¹
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
  let y : E := t⁻¹ • (x - (1 - t) • p₀)
  have hy_norm : ‖y‖ < ρ' := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc t⁻¹ * ‖x - (1 - t) • p₀‖ < t⁻¹ * (t * ρ') :=
          mul_lt_mul_of_pos_left hx (inv_pos.mpr ht_pos)
      _ = ρ' := inv_mul_cancel_left₀ ht_pos.ne' ρ'
  have hx_eq : x = (1 - t) • p₀ + t • y := by
    dsimp [y]; rw [smul_inv_smul₀ ht_pos.ne']; abel
  have hx_M : x ∈ ((1 - t) • (p₀ - q₀)) +ᵥ M := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hx_eq,
      show -((1 - t) • (p₀ - q₀)) + ((1 - t) • p₀ + t • y) = (1 - t) • q₀ + t • y by
        rw [smul_sub]; abel]
    have hy_M : y ∈ M := hball_M <| by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy_norm.trans_le ((min_le_left _ _).trans (half_lt_self hρ_S).le)
    exact hM_conv hq₀ hy_M (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
  have hxp₀ : x - p₀ = t • (y - p₀) := by rw [hx_eq, sub_smul, one_smul, smul_sub]; abel
  have hnorm_le_M0 : ‖x - p₀‖ ≤ t * (ρ' + ‖p₀‖) := by
    rw [hxp₀, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le y p₀).trans (add_le_add hy_norm.le le_rfl)) ht_pos.le
  have hrem := hball_δ
    (show dist x p₀ < δ by rw [dist_eq_norm]; exact hnorm_le_M0.trans_lt (hk₀ k hk))
  rw [Real.norm_eq_abs, hgp₀] at hrem
  have hrem_upper := (abs_le.mp hrem).2
  have hwy : ⟪w, y⟫ - 1 < -1 / 2 := by
    have hmul : ‖w‖ * ‖y‖ < 1 / 2 := by
      calc ‖w‖ * ‖y‖ < ‖w‖ * (2 * ‖w‖)⁻¹ :=
            mul_lt_mul_of_pos_left (hy_norm.trans_le (min_le_right _ _)) hwn
        _ = 1 / 2 := by field_simp
    linarith [(abs_le.mp (abs_real_inner_le_norm w y)).2]
  have hwx : ⟪w, x - p₀⟫ = t * (⟪w, y⟫ - 1) := by
    rw [hxp₀, real_inner_smul_right, inner_sub_right, hwp₀]
  have hgx_lt : gauge K x < 1 := by
    have h2 : (4 * (ρ' + ‖p₀‖))⁻¹ * ‖x - p₀‖ ≤ t / 4 := by
      calc (4 * (ρ' + ‖p₀‖))⁻¹ * ‖x - p₀‖
          ≤ (4 * (ρ' + ‖p₀‖))⁻¹ * (t * (ρ' + ‖p₀‖)) :=
            mul_le_mul_of_nonneg_left hnorm_le_M0 (by positivity)
        _ = t / 4 := by field_simp
    have h3 : ⟪w, x - p₀⟫ < -t / 2 := by rw [hwx]; nlinarith
    linarith
  exact ⟨setOfPred_gauge_lt_one_subset_self hK_conv (interior_subset h0_K)
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0_K)) hgx_lt, hx_M⟩

private lemma isPyramidDirection_of_vadd_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS_cpt : IsCompact S) (d : E) {α : ℝ} (hα : 0 < α)
    {u : E} (hP : IsPyramidDirection (d +ᵥ α • S) u) :
    IsPyramidDirection S u := by
  let P : Set E := d +ᵥ α • S
  obtain ⟨hu_norm, a_P, ha_P, ha_min, ha_uniq, ha_lt, hP_hull⟩ := isPyramidDirection_iff.mp hP
  obtain ⟨s_a, hs_a, rfl⟩ : ∃ s ∈ S, d + α • s = a_P :=
    ⟨α⁻¹ • (a_P - d), (mem_vadd_smul_iff d hα.ne' S a_P).mp ha_P,
      by rw [smul_inv_smul₀ hα.ne', add_sub_cancel]⟩
  let φ : E →ᵃ[ℝ] E :=
    { toFun := fun y ↦ α⁻¹ • (y - d)
      linear := α⁻¹ • LinearMap.id
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
        rw [add_sub_assoc, smul_add] }
  have hφ_S (y : E) (hy : y ∈ P) : φ y ∈ S := (mem_vadd_smul_iff d hα.ne' S y).mp hy
  have hS_P (x : E) (hx : x ∈ S) : d + α • x ∈ P :=
    (mem_vadd_smul_iff d hα.ne' S _).mpr (by simpa [φ, hα.ne'] using hx)
  have hH_eq := sSup_inner_vadd_smul hS_cpt ⟨s_a, hs_a⟩ d hα u
  refine isPyramidDirection_iff.mpr ⟨hu_norm, s_a, hs_a, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hle := ha_min (d + α • x) (hS_P x hx)
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle
    nlinarith
  · intro x hx hxeq
    have hdx : d + α • x = d + α • s_a := ha_uniq (d + α • x) (hS_P x hx) <| by
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hxeq]
    exact smul_right_injective E hα.ne' (add_left_cancel hdx)
  · rw [inner_add_left, real_inner_smul_left, hH_eq] at ha_lt
    nlinarith
  · intro x hx
    have hmx := hP_hull (hS_P x hx)
    have himg := φ.image_convexHull
      ({d + α • s_a} ∪ {y ∈ P | ⟪y, u⟫ = sSup ((fun z : E ↦ ⟪z, u⟫) '' P)})
    have hsub : φ '' ({d + α • s_a} ∪ {y ∈ P | ⟪y, u⟫ = sSup ((fun z : E ↦ ⟪z, u⟫) '' P)}) ⊆
        {s_a} ∪ {z ∈ S | ⟪z, u⟫ = sSup ((fun w : E ↦ ⟪w, u⟫) '' S)} := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | ⟨hyP, hyH⟩
      · exact Or.inl (by simp [φ, inv_smul_smul₀ hα.ne'])
      · refine Or.inr ⟨hφ_S y hyP, ?_⟩
        rw [hH_eq] at hyH
        have hmul : α * ⟪φ y, u⟫ = α * sSup ((fun w : E ↦ ⟪w, u⟫) '' S) := by
          dsimp [φ]
          rw [real_inner_smul_left, inner_sub_left, mul_inv_cancel_left₀ hα.ne']
          linarith
        exact mul_left_cancel₀ hα.ne' hmul
    have hx_eq : x = φ (d + α • x) := by simp [φ, inv_smul_smul₀ hα.ne']
    exact hx_eq ▸ convexHull_mono hsub (himg ▸ Set.mem_image_of_mem φ hmx)

private lemma isPyramidDirection_of_ray_cone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP_cpt : IsCompact P)
    {u a_P y₁ : E} (hu_norm : ‖u‖ = 1) (hy₁ : y₁ ∈ P) (hy₁_gt : ⟪a_P, u⟫ < ⟪y₁, u⟫)
    (ha_neg : ⟪a_P, u⟫ < 0) (hP_range : ∀ y ∈ P, ⟪a_P, u⟫ ≤ ⟪y, u⟫ ∧ ⟪y, u⟫ ≤ 0)
    (hray : ∀ y ∈ P, ∀ l : ℝ, 0 ≤ l → ⟪a_P + l • (y - a_P), u⟫ < 0 →
      a_P + l • (y - a_P) ∈ P) :
    IsPyramidDirection P u := by
  have ha_P : a_P ∈ P := by simpa using hray y₁ hy₁ 0 le_rfl (by simpa using ha_neg)
  have ha_uniq (y : E) (hy : y ∈ P) (hyeq : ⟪y, u⟫ = ⟪a_P, u⟫) : y = a_P := by
    by_contra hne
    obtain ⟨R, hR⟩ := hP_cpt.isBounded.subset_closedBall a_P
    let l : ℝ := (max R 1 + 1) / ‖y - a_P‖
    have hyn : 0 < ‖y - a_P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hl : 0 ≤ l := by positivity
    have hle := hR <| hray y hy l hl <| by
      rw [inner_add_left, real_inner_smul_left, inner_sub_left, hyeq, sub_self, mul_zero,
        add_zero]
      exact ha_neg
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hl] at hle
    have heq : l * ‖y - a_P‖ = max R 1 + 1 := div_mul_cancel₀ _ hyn.ne'
    linarith [le_max_left R 1]
  have hreach_zero (y : E) (hy : y ∈ P) (hy_gt : ⟪a_P, u⟫ < ⟪y, u⟫) :
      ∃ b ∈ P, ⟪b, u⟫ = 0 ∧ ∃ θ ∈ Set.Icc (0 : ℝ) 1, y = (1 - θ) • a_P + θ • b := by
    have hy0 : ⟪y, u⟫ ≤ 0 := (hP_range y hy).2
    let θ : ℝ := (⟪y, u⟫ - ⟪a_P, u⟫) / (-⟪a_P, u⟫)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hy_gt) (neg_pos.mpr ha_neg)
    have hθ_le : θ ≤ 1 := (div_le_one (neg_pos.mpr ha_neg)).mpr (by linarith)
    let b : E := a_P + θ⁻¹ • (y - a_P)
    have hinner_diff : ⟪y - a_P, u⟫ = θ * (-⟪a_P, u⟫) := by
      rw [inner_sub_left]; dsimp [θ]; exact (div_mul_cancel₀ _ (neg_pos.mpr ha_neg).ne').symm
    have hb_u : ⟪b, u⟫ = 0 := by
      dsimp [b]
      rw [inner_add_left, real_inner_smul_left, hinner_diff, ← mul_assoc,
        inv_mul_cancel₀ hθ_pos.ne', one_mul]
      ring
    have hb_mem : b ∈ P := by
      let seq : ℕ → E := fun k ↦ a_P + ((1 - ((k : ℝ) + 2)⁻¹) * θ⁻¹) • (y - a_P)
      have hseq_mem (k : ℕ) : seq k ∈ P := by
        have ht0 : 0 ≤ (1 - ((k : ℝ) + 2)⁻¹) * θ⁻¹ :=
          mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) (inv_pos.mpr hθ_pos).le
        refine hray y hy _ ht0 ?_
        rw [inner_add_left, real_inner_smul_left, hinner_diff]
        have hcalc : ⟪a_P, u⟫ + (1 - ((k : ℝ) + 2)⁻¹) * θ⁻¹ * (θ * (-⟪a_P, u⟫)) =
            ((k : ℝ) + 2)⁻¹ * ⟪a_P, u⟫ := by field_simp [hθ_pos.ne']; ring
        rw [hcalc]
        exact mul_neg_of_pos_of_neg (by positivity) ha_neg
      have htend : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * θ⁻¹) atTop (𝓝 θ⁻¹) := by
        have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul (tendsto_const_nhds (x := θ⁻¹))
      exact hP_cpt.isClosed.mem_of_tendsto (tendsto_const_nhds.add (htend.smul tendsto_const_nhds))
        (Eventually.of_forall hseq_mem)
    refine ⟨b, hb_mem, hb_u, θ, ⟨hθ_pos.le, hθ_le⟩, ?_⟩
    dsimp [b]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul, sub_smul, one_smul]
    abel
  obtain ⟨b₁, hb₁, hb₁_u, _⟩ := hreach_zero y₁ hy₁ hy₁_gt
  have hH_eq : sSup ((fun x : E ↦ ⟪x, u⟫) '' P) = 0 :=
    le_antisymm (csSup_le ⟨0, b₁, hb₁, hb₁_u⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ (hP_range x hx).2)
      (hb₁_u ▸ le_csSup (bddAbove_inner hP_cpt u) ⟨b₁, hb₁, rfl⟩)
  refine isPyramidDirection_iff.mpr ⟨hu_norm, a_P, ha_P, fun x hx ↦ (hP_range x hx).1,
    ha_uniq, hH_eq ▸ ha_neg, fun x hx ↦ ?_⟩
  rcases (hP_range x hx).1.eq_or_lt with hmin | hgt
  · rw [ha_uniq x hx hmin.symm]; exact subset_convexHull ℝ _ (Or.inl rfl)
  · obtain ⟨b, hb, hb_u, θ, hθ, rfl⟩ := hreach_zero x hx hgt
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr ⟨hb, hH_eq ▸ hb_u⟩)) (by linarith [hθ.2]) hθ.1 (by ring)

private lemma mem_isPyramidDirection_of_mem_smoothNormals {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {K M : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hM_cpt : IsCompact M) (hM_conv : Convex ℝ M)
    (h0_S : (0 : E) ∈ interior (K ∩ M))
    (h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ M))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ M) = v +ᵥ r • (K ∩ M))
    {u : E} (hu : u ∈ SmoothNormals K) :
    IsPyramidDirection (K ∩ M) u := by
  let S : Set E := K ∩ M
  have hS_cpt : IsCompact S := hK_cpt.inter hM_cpt
  have h0_K : (0 : E) ∈ interior K := interior_mono inter_subset_left h0_S
  have h0_M : (0 : E) ∈ interior M := interior_mono inter_subset_right h0_S
  obtain ⟨z, hz, hz_diff, hw_ne, rfl⟩ := mem_smoothNormals_iff.mp hu
  set w := gradient (gauge K) z
  let u : E := ‖w‖⁻¹ • w
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
  obtain ⟨hgz_pos, hgp₀, hp₀_K, hgrad, hwp₀, hw_K, -, -⟩ :=
    gauge_hasGradientAt_unitLevel hK_cpt hK_conv h0_K hz hz_diff
  set p₀ := (gauge K z)⁻¹ • z
  have hup₀ : ⟪p₀, u⟫ = ‖w‖⁻¹ := by
    dsimp [u]; rw [real_inner_smul_right, real_inner_comm w p₀, hwp₀, mul_one]
  have hu_K (x : E) (hx : x ∈ K) : ⟪x, u⟫ ≤ ⟪p₀, u⟫ := by
    rw [hup₀]; dsimp [u]; rw [real_inner_smul_right, real_inner_comm w x]
    have h1 := mul_le_mul_of_nonneg_left (hw_K x hx) (inv_nonneg.mpr hwn.le)
    rwa [mul_one] at h1
  have hcont_u : Continuous (fun x : E ↦ ⟪x, u⟫) := continuous_id.inner continuous_const
  obtain ⟨q₀, hq₀, hq₀_min⟩ := hM_cpt.exists_isMinOn ⟨0, interior_subset h0_M⟩ hcont_u.continuousOn
  obtain ⟨ρ_S, hρ_S, hball_S⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_S)
  have hball_M : Metric.ball (0 : E) ρ_S ⊆ M := hball_S.trans inter_subset_right
  obtain ⟨R₀, hR₀⟩ := hS_cpt.isBounded.subset_closedBall 0
  let R_S : ℝ := max R₀ 1
  have hR_S : 0 < R_S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hS_ball : S ⊆ Metric.closedBall 0 R_S := fun x hx ↦
    Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR₀ hx)).trans (le_max_left _ _))
  have hq₀_neg : ⟪q₀, u⟫ ≤ -(ρ_S / 2) := by
    have hmem : (-(ρ_S / 2) • u) ∈ M := hball_M <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        abs_neg, abs_of_pos (half_pos hρ_S)]
      linarith
    have hle : ⟪q₀, u⟫ ≤ ⟪-(ρ_S / 2) • u, u⟫ := hq₀_min hmem
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hle
  have hpq_pos : 0 < ⟪p₀ - q₀, u⟫ := by
    rw [inner_sub_left, hup₀]; linarith [inv_pos.mpr hwn]
  set ρ' : ℝ := min (ρ_S / 2) ((2 * ‖w‖)⁻¹)
  obtain ⟨hρ', k₀, hk₀⟩ := exists_ball_subset_inter_blowup hK_conv hM_conv h0_K hq₀ hgp₀ hwp₀
    hgrad hw_ne hρ_S hball_M
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have ht_pos (k : ℕ) : 0 < t k := by positivity
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hex (k : ℕ) : ∃ v : E, ∃ r : ℝ, 0 < r ∧
      (k₀ ≤ k → K ∩ (((1 - t k) • (p₀ - q₀)) +ᵥ M) = v +ᵥ r • S) := by
    by_cases hk : k₀ ≤ k
    · obtain ⟨v, r, hr, heq⟩ := h_hom _
        ⟨(1 - t k) • p₀, interior_maximal (hk₀ k hk) Metric.isOpen_ball <|
          Metric.mem_ball_self (mul_pos (ht_pos k) hρ')⟩
      exact ⟨v, r, hr, fun _ ↦ heq⟩
    · exact ⟨0, 1, zero_lt_one, fun hle ↦ absurd hle hk⟩
  choose v r hr_pos heq using hex
  let c₀ : ℝ := ρ' / (2 * R_S)
  let C₁ : ℝ := ⟪p₀ - q₀, u⟫ / ρ_S
  let M_d : ℝ := ‖p₀‖ + C₁ * R_S
  have hc₀_pos : 0 < c₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hbounds (k : ℕ) (hk : k₀ ≤ k) :
      c₀ ≤ r k / t k ∧ r k / t k ≤ C₁ ∧ ‖(t k)⁻¹ • (v k - p₀)‖ ≤ M_d := by
    have hball_sub := (hk₀ k hk).trans (heq k hk).subset
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
    let e : E := ‖e₀‖⁻¹ • e₀
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
    have hplus : (1 - t k) • p₀ + (t k * ρ' / 2) • e ∈ v k +ᵥ r k • S := hball_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]; nlinarith [ht_pos k]
    have hminus : (1 - t k) • p₀ - (t k * ρ' / 2) • e ∈ v k +ᵥ r k • S := hball_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]; nlinarith [ht_pos k]
    obtain ⟨_, ⟨a₁, ha₁, rfl⟩, hs₁_eq⟩ := Set.mem_vadd_set.mp hplus
    obtain ⟨_, ⟨a₂, ha₂, rfl⟩, hs₂_eq⟩ := Set.mem_vadd_set.mp hminus
    have ha₁_norm : ‖a₁‖ ≤ R_S := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS_ball ha₁
    have ha₂_norm : ‖a₂‖ ≤ R_S := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS_ball ha₂
    have hdiff_pts : (t k * ρ') • e = r k • (a₁ - a₂) := by
      have hsub := congrArg₂ (· - ·) hs₁_eq hs₂_eq
      rw [vadd_eq_add, vadd_eq_add] at hsub
      have hhalf : (t k * ρ' / 2) • e + (t k * ρ' / 2) • e = (t k * ρ') • e := by
        rw [← add_smul, add_halves]
      calc (t k * ρ') • e
          = ((1 - t k) • p₀ + (t k * ρ' / 2) • e) - ((1 - t k) • p₀ - (t k * ρ' / 2) • e) := by
            rw [← hhalf]; abel
        _ = (v k + r k • a₁) - (v k + r k • a₂) := hsub.symm
        _ = r k • (a₁ - a₂) := by rw [smul_sub]; abel
    have hc₀_le : c₀ ≤ r k / t k := by
      have hn := congrArg (‖·‖) hdiff_pts
      rw [norm_smul, norm_smul (r k), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (hr_pos k).le, he_norm, mul_one] at hn
      have h2R : t k * ρ' ≤ r k * (2 * R_S) := by
        rw [hn]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le a₁ a₂).trans (by linarith)) (hr_pos k).le
      rw [show c₀ = ρ' / (2 * R_S) from rfl, div_le_div_iff₀ (mul_pos two_pos hR_S) (ht_pos k)]
      linarith
    have hle_C₁ : r k / t k ≤ C₁ := by
      have hmem_p : v k + (r k * (ρ_S / 2)) • u ∈ K ∩ (((1 - t k) • (p₀ - q₀)) +ᵥ M) := by
        rw [heq k hk]
        refine ⟨r k • ((ρ_S / 2) • u), ⟨(ρ_S / 2) • u, hball_S ?_, rfl⟩,
          by dsimp only; rw [vadd_eq_add, smul_smul]⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hρ_S).le,
          hu_norm, mul_one]; linarith
      have hmem_m : v k - (r k * (ρ_S / 2)) • u ∈ K ∩ (((1 - t k) • (p₀ - q₀)) +ᵥ M) := by
        rw [heq k hk]
        refine ⟨r k • (-(ρ_S / 2) • u), ⟨-(ρ_S / 2) • u, hball_S ?_, rfl⟩,
          by dsimp only; rw [vadd_eq_add, neg_smul, smul_neg, smul_smul]; abel⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (half_pos hρ_S), hu_norm, mul_one]; linarith
      have hbound_inner (x : E) (hx : x ∈ K ∩ (((1 - t k) • (p₀ - q₀)) +ᵥ M)) :
          ⟪p₀, u⟫ - t k * ⟪p₀ - q₀, u⟫ ≤ ⟪x, u⟫ ∧ ⟪x, u⟫ ≤ ⟪p₀, u⟫ := by
        refine ⟨?_, hu_K x hx.1⟩
        have hx2 := Set.mem_vadd_set_iff_neg_vadd_mem.mp hx.2
        rw [vadd_eq_add] at hx2
        have hm : ⟪q₀, u⟫ ≤ ⟪-((1 - t k) • (p₀ - q₀)) + x, u⟫ := hq₀_min hx2
        rw [inner_add_left, inner_neg_left, real_inner_smul_left, inner_sub_left] at hm
        rw [inner_sub_left]
        linarith
      have hp_hi := (hbound_inner _ hmem_p).2
      have hm_lo := (hbound_inner _ hmem_m).1
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm] at hp_hi
      rw [inner_sub_left (v k), real_inner_smul_left u, real_inner_self_eq_norm_sq,
        hu_norm] at hm_lo
      rw [div_le_iff₀ (ht_pos k)]
      have : r k * ρ_S ≤ t k * ⟪p₀ - q₀, u⟫ := by linarith
      dsimp [C₁]
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ_S]
      linarith
    obtain ⟨_, ⟨sk, hsk, rfl⟩, hsk_eq⟩ :=
      Set.mem_vadd_set.mp (hball_sub (Metric.mem_ball_self (mul_pos (ht_pos k) hρ')))
    have hvk : (t k)⁻¹ • (v k - p₀) = -p₀ - (r k / t k) • sk := by
      have hsub : v k - p₀ = -(t k • p₀) - r k • sk := by
        rw [vadd_eq_add] at hsk_eq
        calc v k - p₀ = ((1 - t k) • p₀ - r k • sk) - p₀ := by rw [← hsk_eq]; abel
          _ = -(t k • p₀) - r k • sk := by rw [sub_smul, one_smul]; abel
      rw [hsub, smul_sub, smul_neg, inv_smul_smul₀ (ht_pos k).ne', smul_smul, inv_mul_eq_div]
    have hsk_norm : ‖sk‖ ≤ R_S := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS_ball hsk
    have hmd_le : ‖(t k)⁻¹ • (v k - p₀)‖ ≤ M_d := by
      rw [hvk, sub_eq_add_neg, ← neg_add, norm_neg]
      calc ‖p₀ + (r k / t k) • sk‖ ≤ ‖p₀‖ + ‖(r k / t k) • sk‖ := norm_add_le _ _
        _ = ‖p₀‖ + (r k / t k) * ‖sk‖ := by
          rw [norm_smul (r k / t k), Real.norm_of_nonneg (div_nonneg (hr_pos k).le (ht_pos k).le)]
        _ ≤ ‖p₀‖ + C₁ * R_S :=
          add_le_add le_rfl (mul_le_mul hle_C₁ hsk_norm (norm_nonneg _) hC₁_pos.le)
    exact ⟨hc₀_le, hle_C₁, hmd_le⟩
  let seq : ℕ → ℝ × E :=
    fun m ↦ (r (k₀ + m) / t (k₀ + m), (t (k₀ + m))⁻¹ • (v (k₀ + m) - p₀))
  have hcompact : IsCompact (Set.Icc c₀ C₁ ×ˢ Metric.closedBall (0 : E) M_d) :=
    isCompact_Icc.prod (isCompact_closedBall 0 M_d)
  have hseq_mem (m : ℕ) : seq m ∈ Set.Icc c₀ C₁ ×ˢ Metric.closedBall (0 : E) M_d := by
    obtain ⟨h1, h2, h3⟩ := hbounds (k₀ + m) (Nat.le_add_right k₀ m)
    exact ⟨⟨h1, h2⟩, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using h3)⟩
  obtain ⟨⟨α, d⟩, hαd_mem, φ, hφ_mono, hφ_tend⟩ := hcompact.tendsto_subseq hseq_mem
  have hα_pos : 0 < α := hc₀_pos.trans_le hαd_mem.1.1
  let n : ℕ → ℕ := fun m ↦ k₀ + φ m
  let αm : ℕ → ℝ := fun m ↦ r (n m) / t (n m)
  let dm : ℕ → E := fun m ↦ (t (n m))⁻¹ • (v (n m) - p₀)
  have hαm_pos (m : ℕ) : 0 < αm m := div_pos (hr_pos (n m)) (ht_pos (n m))
  have hαm_tend : Tendsto αm atTop (𝓝 α) := (continuous_fst.tendsto _).comp hφ_tend
  have hdm_tend : Tendsto dm atTop (𝓝 d) := (continuous_snd.tendsto _).comp hφ_tend
  have htm_tend : Tendsto (fun m ↦ t (n m)) atTop (𝓝 0) :=
    ht_tend.comp (tendsto_atTop_mono (fun m ↦ Nat.le_add_left (φ m) k₀) hφ_mono.tendsto_atTop)
  let P : Set E := d +ᵥ α • S
  have hP_cpt : IsCompact P := (hS_cpt.smul α).vadd d
  have hmem_slice (m : ℕ) (x : E) :
      x ∈ dm m +ᵥ αm m • S ↔
        p₀ + t (n m) • x ∈ K ∩ (((1 - t (n m)) • (p₀ - q₀)) +ᵥ M) := by
    rw [heq (n m) (Nat.le_add_right k₀ (φ m)), mem_vadd_smul_iff (dm m) (hαm_pos m).ne',
      mem_vadd_smul_iff (v (n m)) (hr_pos (n m)).ne']
    have heq_s : (αm m)⁻¹ • (x - dm m) = (r (n m))⁻¹ • ((p₀ + t (n m) • x) - v (n m)) := by
      dsimp [αm, dm]
      rw [inv_div, smul_sub, smul_smul, div_eq_mul_inv]
      have hsc : t (n m) * (r (n m))⁻¹ * (t (n m))⁻¹ = (r (n m))⁻¹ := by
        rw [mul_right_comm, mul_inv_cancel₀ (ht_pos (n m)).ne', one_mul]
      rw [hsc]
      calc (t (n m) * (r (n m))⁻¹) • x - (r (n m))⁻¹ • (v (n m) - p₀)
          = (r (n m))⁻¹ • (t (n m) • x) - (r (n m))⁻¹ • (v (n m) - p₀) := by
            rw [smul_smul, mul_comm]
        _ = (r (n m))⁻¹ • ((p₀ + t (n m) • x) - v (n m)) := by rw [← smul_sub]; congr 1; abel
    rw [heq_s]
  let a_P : E := -(p₀ - q₀)
  have ha_neg : ⟪a_P, u⟫ < 0 := by dsimp [a_P]; rw [inner_neg_left]; linarith
  have hP_range (y : E) (hy : y ∈ P) : ⟪a_P, u⟫ ≤ ⟪y, u⟫ ∧ ⟪y, u⟫ ≤ 0 := by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ S, d + α • s = y :=
      ⟨α⁻¹ • (y - d), (mem_vadd_smul_iff d hα_pos.ne' S y).mp hy,
        by rw [smul_inv_smul₀ hα_pos.ne', add_sub_cancel]⟩
    let ym : ℕ → E := fun m ↦ dm m + αm m • s
    have hym_mem (m : ℕ) : ym m ∈ dm m +ᵥ αm m • S :=
      (mem_vadd_smul_iff (dm m) (hαm_pos m).ne' S _).mpr <| by
        simp [ym, inv_smul_smul₀ (hαm_pos m).ne', hs]
    have hinner_tend : Tendsto (fun m ↦ ⟪ym m, u⟫) atTop (𝓝 ⟪d + α • s, u⟫) :=
      (hdm_tend.add (hαm_tend.smul tendsto_const_nhds)).inner tendsto_const_nhds
    have hle_0 (m : ℕ) : ⟪ym m, u⟫ ≤ 0 := by
      have hle := hu_K _ ((hmem_slice m (ym m)).mp (hym_mem m)).1
      rw [inner_add_left, real_inner_smul_left (ym m)] at hle
      exact nonpos_of_mul_nonpos_right (by linarith) (ht_pos (n m))
    have hge_a (m : ℕ) : ⟪a_P, u⟫ ≤ ⟪ym m, u⟫ := by
      have hM_mem := ((hmem_slice m (ym m)).mp (hym_mem m)).2
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hM_mem
      have hm : ⟪q₀, u⟫ ≤ ⟪-((1 - t (n m)) • (p₀ - q₀)) + (p₀ + t (n m) • ym m), u⟫ :=
        hq₀_min hM_mem
      have hdiff : -((1 - t (n m)) • (p₀ - q₀)) + (p₀ + t (n m) • ym m) =
          q₀ + t (n m) • (ym m - a_P) := by
        dsimp [a_P]; module
      rw [hdiff, inner_add_left, real_inner_smul_left] at hm
      have h0 : 0 ≤ ⟪ym m - a_P, u⟫ := nonneg_of_mul_nonneg_right (by linarith) (ht_pos (n m))
      rw [inner_sub_left] at h0; linarith
    exact ⟨ge_of_tendsto hinner_tend (Eventually.of_forall hge_a),
      le_of_tendsto hinner_tend (Eventually.of_forall hle_0)⟩
  have hray (y : E) (hy : y ∈ P) (l : ℝ) (hl : 0 ≤ l) (hvu : ⟪a_P + l • (y - a_P), u⟫ < 0) :
      a_P + l • (y - a_P) ∈ P := by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ S, d + α • s = y :=
      ⟨α⁻¹ • (y - d), (mem_vadd_smul_iff d hα_pos.ne' S y).mp hy,
        by rw [smul_inv_smul₀ hα_pos.ne', add_sub_cancel]⟩
    let ym : ℕ → E := fun m ↦ dm m + αm m • s
    let v : E := a_P + l • (d + α • s - a_P)
    let vm : ℕ → E := fun m ↦ a_P + l • (ym m - a_P)
    have hym_mem (m : ℕ) : ym m ∈ dm m +ᵥ αm m • S :=
      (mem_vadd_smul_iff (dm m) (hαm_pos m).ne' S _).mpr <| by
        simp [ym, inv_smul_smul₀ (hαm_pos m).ne', hs]
    have hvm_tend : Tendsto vm atTop (𝓝 v) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul
        ((hdm_tend.add (hαm_tend.smul tendsto_const_nhds)).sub tendsto_const_nhds))
    have hwv : ⟪w, v⟫ < 0 := by
      have hwu : ⟪w, v⟫ = ‖w‖ * ⟪v, u⟫ := by
        dsimp [u]
        rw [real_inner_comm (‖w‖⁻¹ • w) v, real_inner_smul_left, ← mul_assoc,
          mul_inv_cancel₀ hwn.ne', one_mul]
      rw [hwu]; exact mul_neg_of_pos_of_neg hwn hvu
    let η : ℝ := -⟪w, v⟫ / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨δ₁, hδ₁, hball_δ₁⟩ := Metric.eventually_nhds_iff.mp <|
      (Asymptotics.isLittleO_iff.mp (hasGradientAt_iff_isLittleO.mp hgrad))
        (show 0 < η / (2 * (‖v‖ + 1)) by positivity)
    have hwm_tend : Tendsto (fun m ↦ ⟪w, vm m⟫) atTop (𝓝 ⟪w, v⟫) :=
      (tendsto_const_nhds (x := w)).inner hvm_tend
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp <|
      (hwm_tend.eventually (gt_mem_nhds (show ⟪w, v⟫ < -η by dsimp [η]; linarith))).and
        (hvm_tend.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖)))
    have hchoose (m : ℕ) : ∃ j ≥ m, t (n j) * l ≤ t (n m) ∧ t (n j) * (‖v‖ + 1) < δ₁ := by
      have h1 : ∀ᶠ j in atTop, t (n j) * l ≤ t (n m) :=
        (show Tendsto (fun j ↦ t (n j) * l) atTop (𝓝 0) by
          simpa using htm_tend.mul (tendsto_const_nhds (x := l))).eventually
          (ge_mem_nhds (ht_pos (n m)))
      have h2 : ∀ᶠ j in atTop, t (n j) * (‖v‖ + 1) < δ₁ :=
        (show Tendsto (fun j ↦ t (n j) * (‖v‖ + 1)) atTop (𝓝 0) by
          simpa using htm_tend.mul (tendsto_const_nhds (x := ‖v‖ + 1))).eventually
          (gt_mem_nhds hδ₁)
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (h1.and h2)
      exact ⟨max m J, le_max_left m J, hJ (max m J) (le_max_right m J)⟩
    choose j hj_ge hjl hjδ using hchoose
    have hs_mem (m : ℕ) (hm : m₀ ≤ m) : (αm (j m))⁻¹ • (vm m - dm (j m)) ∈ S := by
      rw [← mem_vadd_smul_iff (dm (j m)) (hαm_pos (j m)).ne' S (vm m), hmem_slice (j m) (vm m)]
      obtain ⟨hm_w, hm_n⟩ := hm₀ m hm
      have hK_x : p₀ + t (n (j m)) • vm m ∈ K := by
        have hdist : dist (p₀ + t (n (j m)) • vm m) p₀ < δ₁ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos _).le]
          exact (mul_le_mul_of_nonneg_left hm_n.le (ht_pos _).le).trans_lt (hjδ m)
        have hrem := hball_δ₁ hdist
        rw [Real.norm_eq_abs, hgp₀, add_sub_cancel_left] at hrem
        have hrem_u := (abs_le.mp hrem).2
        have hg_lt : gauge K (p₀ + t (n (j m)) • vm m) < 1 := by
          have h2 : ⟪w, t (n (j m)) • vm m⟫ < -t (n (j m)) * η := by
            rw [real_inner_smul_right]; nlinarith [ht_pos (n (j m)), hm_w]
          have h3 : (η / (2 * (‖v‖ + 1))) * ‖t (n (j m)) • vm m‖ ≤ t (n (j m)) * (η / 2) := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos _).le]
            have hle_v : ‖vm m‖ / (‖v‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr hm_n.le
            calc (η / (2 * (‖v‖ + 1))) * (t (n (j m)) * ‖vm m‖)
                = t (n (j m)) * (η / 2) * (‖vm m‖ / (‖v‖ + 1)) := by field_simp
              _ ≤ t (n (j m)) * (η / 2) * 1 :=
                mul_le_mul_of_nonneg_left hle_v (mul_nonneg (ht_pos _).le (by positivity))
              _ = t (n (j m)) * (η / 2) := mul_one _
          have h4 : gauge K (p₀ + t (n (j m)) • vm m) - 1 - ⟪w, t (n (j m)) • vm m⟫ ≤
              t (n (j m)) * (η / 2) := hrem_u.trans h3
          linarith [mul_pos (ht_pos (n (j m))) hη]
        exact setOfPred_gauge_lt_one_subset_self hK_conv (interior_subset h0_K)
          (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0_K)) hg_lt
      have hM_x : p₀ + t (n (j m)) • vm m ∈ ((1 - t (n (j m))) • (p₀ - q₀)) +ᵥ M := by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        have hpt_m : q₀ + t (n m) • (ym m - a_P) ∈ M := by
          have h2 := ((hmem_slice m (ym m)).mp (hym_mem m)).2
          rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at h2
          rwa [show -((1 - t (n m)) • (p₀ - q₀)) + (p₀ + t (n m) • ym m) =
            q₀ + t (n m) • (ym m - a_P) by dsimp [a_P]; module] at h2
        let θ : ℝ := t (n (j m)) * l / t (n m)
        have hθ1 : θ ≤ 1 := (div_le_one (ht_pos (n m))).mpr (hjl m)
        have hcomb : -((1 - t (n (j m))) • (p₀ - q₀)) + (p₀ + t (n (j m)) • vm m) =
            (1 - θ) • q₀ + θ • (q₀ + t (n m) • (ym m - a_P)) := by
          have hsm : θ * t (n m) = t (n (j m)) * l := div_mul_cancel₀ _ (ht_pos (n m)).ne'
          dsimp [vm]
          rw [smul_add, smul_smul, sub_smul, one_smul, smul_add, smul_smul, hsm, sub_smul, one_smul]
          dsimp [a_P]
          rw [smul_neg]
          abel
        rw [hcomb]
        exact hM_conv hq₀ hpt_m (sub_nonneg.mpr hθ1) (by positivity) (by ring)
      exact ⟨hK_x, hM_x⟩
    have hj_tend : Tendsto j atTop atTop := tendsto_atTop_mono hj_ge tendsto_id
    have hs_tend :
        Tendsto (fun m ↦ (αm (j m))⁻¹ • (vm m - dm (j m))) atTop (𝓝 (α⁻¹ • (v - d))) :=
      ((hαm_tend.comp hj_tend).inv₀ hα_pos.ne').smul (hvm_tend.sub (hdm_tend.comp hj_tend))
    rw [mem_vadd_smul_iff d hα_pos.ne' S v]
    exact hS_cpt.isClosed.mem_of_tendsto hs_tend (eventually_atTop.mpr ⟨m₀, hs_mem⟩)
  have hP_pyr : IsPyramidDirection P u := by
    let y₁ : E := d + α • ((ρ_S / 2) • u)
    have hy₁ : y₁ ∈ P := (mem_vadd_smul_iff d hα_pos.ne' S y₁).mpr <| by
      simp only [y₁, add_sub_cancel_left, inv_smul_smul₀ hα_pos.ne']
      exact hball_S <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hρ_S).le,
          hu_norm, mul_one]; linarith
    have hd_P : d ∈ P := (mem_vadd_smul_iff d hα_pos.ne' S d).mpr <| by
      rw [sub_self, smul_zero]; exact interior_subset h0_S
    have hy₁_gt : ⟪a_P, u⟫ < ⟪y₁, u⟫ := by
      have hd_ge := (hP_range d hd_P).1
      dsimp [y₁]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu_norm]
      nlinarith
    exact isPyramidDirection_of_ray_cone hP_cpt hu_norm hy₁ hy₁_gt ha_neg hP_range hray
  exact isPyramidDirection_of_vadd_smul hS_cpt d hα_pos hP_pyr

/-- **Blow-up pyramid lemma**: if `K, M ⊆ E` are compact convex sets with `0 ∈ interior (K ∩ M)`
and every nonempty-interior intersection `K ∩ (z +ᵥ M)` is positively homothetic to `K ∩ M`, then
both `Convex.SmoothNormals K` and `Convex.SmoothNormals M` are contained in
`{u | Convex.IsPyramidDirection (K ∩ M) u}`. -/
theorem smoothNormals_subset_isPyramidDirection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {K M : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hM_cpt : IsCompact M) (hM_conv : Convex ℝ M)
    (h0_S : (0 : E) ∈ interior (K ∩ M))
    (h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ M))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ M) = v +ᵥ r • (K ∩ M)) :
    SmoothNormals K ⊆ {u | IsPyramidDirection (K ∩ M) u} ∧
      SmoothNormals M ⊆ {u | IsPyramidDirection (K ∩ M) u} := by
  refine ⟨fun _ hu ↦ mem_isPyramidDirection_of_mem_smoothNormals hK_cpt hK_conv hM_cpt hM_conv
    h0_S h_hom hu, fun _ hu ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [Set.inter_comm]
  exact mem_isPyramidDirection_of_mem_smoothNormals hM_cpt hM_conv hK_cpt hK_conv
    (Set.inter_comm K M ▸ h0_S) (inter_vadd_homothetic_swap h_hom) hu

end BlowUpStep3

/-! ### Affine independence of pyramid apices and finiteness -/

section AffineIndependenceStep4

private lemma mem_convexHull_singleton_union {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : E} {F : Set E} (hF_conv : Convex ℝ F) (hF_ne : F.Nonempty)
    {x : E} (hx : x ∈ convexHull ℝ ({a} ∪ F)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ F, x = (1 - θ) • a + θ • y := by
  let C : Set E := {z : E | ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ F, z = (1 - θ) • a + θ • y}
  have hC_conv : Convex ℝ C := by
    intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ hsum
    obtain ⟨θ₁, hθ₁, y₁, hy₁, rfl⟩ := hx₁
    obtain ⟨θ₂, hθ₂, y₂, hy₂, rfl⟩ := hx₂
    have hθ₁0 : 0 ≤ θ₁ := hθ₁.1
    have hθ₂0 : 0 ≤ θ₂ := hθ₂.1
    let θ := t₁ * θ₁ + t₂ * θ₂
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith [hθ₁.2, hθ₂.2]⟩
    by_cases hθ0 : θ = 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, y₁, hy₁, ?_⟩
      have h1 : t₁ * θ₁ = 0 := by nlinarith
      have h2 : t₂ * θ₂ = 0 := by nlinarith
      simp only [sub_zero, one_smul, zero_smul, add_zero, smul_add, smul_smul, h1, h2]
      rw [← add_smul, mul_sub, mul_one, mul_sub, mul_one, h1, h2, sub_zero, sub_zero, hsum,
        one_smul]
    · have hθ_pos : 0 < θ := hθ_mem.1.lt_of_ne' hθ0
      have hsum_div : t₁ * θ₁ / θ + t₂ * θ₂ / θ = 1 := by
        rw [← add_div, div_self hθ_pos.ne']
      refine ⟨θ, hθ_mem, (t₁ * θ₁ / θ) • y₁ + (t₂ * θ₂ / θ) • y₂,
        hF_conv hy₁ hy₂ (by positivity) (by positivity) hsum_div, ?_⟩
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        smul_smul, mul_div_cancel₀ _ hθ_pos.ne', mul_div_cancel₀ _ hθ_pos.ne']
      have hc : (1 - θ) = t₁ * (1 - θ₁) + t₂ * (1 - θ₂) := by dsimp [θ]; linarith
      rw [hc, add_smul]; abel
  have hsub : {a} ∪ F ⊆ C := by
    rintro z (rfl | hz)
    · obtain ⟨y₀, hy₀⟩ := hF_ne
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, y₀, hy₀, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, z, hz, by simp⟩
  exact convexHull_min hsub hC_conv hx

private lemma pair_apex_eq_sSup_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty)
    {u₁ u₂ a₁ a₂ : E} (hu₁ : ‖u₁‖ = 1) (ha₁ : a₁ ∈ S) (ha₁_min : ∀ x ∈ S, ⟪a₁, u₁⟫ ≤ ⟪x, u₁⟫)
    (ha₁_uniq : ∀ x ∈ S, ⟪x, u₁⟫ = ⟪a₁, u₁⟫ → x = a₁)
    (ha₁_lt : ⟪a₁, u₁⟫ < sSup ((fun x : E ↦ ⟪x, u₁⟫) '' S))
    (hS₁ : S ⊆ convexHull ℝ ({a₁} ∪ {x ∈ S | ⟪x, u₁⟫ = sSup ((fun x : E ↦ ⟪x, u₁⟫) '' S)}))
    (hu₂ : ‖u₂‖ = 1) (ha₂ : a₂ ∈ S) (ha₂_min : ∀ x ∈ S, ⟪a₂, u₂⟫ ≤ ⟪x, u₂⟫)
    (ha₂_uniq : ∀ x ∈ S, ⟪x, u₂⟫ = ⟪a₂, u₂⟫ → x = a₂)
    (ha₂_lt : ⟪a₂, u₂⟫ < sSup ((fun x : E ↦ ⟪x, u₂⟫) '' S))
    (hS₂ : S ⊆ convexHull ℝ ({a₂} ∪ {x ∈ S | ⟪x, u₂⟫ = sSup ((fun x : E ↦ ⟪x, u₂⟫) '' S)}))
    (hne : u₁ ≠ u₂) :
    a₁ ≠ a₂ ∧ ⟪a₁, u₂⟫ = sSup ((fun x : E ↦ ⟪x, u₂⟫) '' S) := by
  let H (u : E) := sSup ((fun x : E ↦ ⟪x, u⟫) '' S)
  let F (u : E) := {x ∈ S | ⟪x, u⟫ = H u}
  have hF_prop (u : E) : Convex ℝ (F u) ∧ (F u).Nonempty := by
    refine ⟨fun x hx y hy a b ha hb hsum ↦ ⟨hS_conv hx.1 hy.1 ha hb hsum, ?_⟩, ?_⟩
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2, hy.2]
      linear_combination H u * hsum
    · have hcont : Continuous (fun x : E ↦ ⟪x, u⟫) := continuous_id.inner continuous_const
      obtain ⟨y, hy, hy_max⟩ := hS_cpt.exists_isMaxOn ⟨a₁, ha₁⟩ hcont.continuousOn
      exact ⟨y, hy, le_antisymm (le_csSup (bddAbove_inner hS_cpt u) ⟨y, hy, rfl⟩)
        (csSup_le (Set.Nonempty.image _ ⟨a₁, ha₁⟩) <| by rintro _ ⟨z, hz, rfl⟩; exact hy_max hz)⟩
  have hsplit : a₁ = a₂ ∨ ⟪a₁, u₂⟫ = H u₂ := by
    obtain ⟨θ, hθ, y, ⟨hyS, hyH⟩, ha_eq⟩ :=
      mem_convexHull_singleton_union (hF_prop u₂).1 (hF_prop u₂).2 (hS₂ ha₁)
    have hpair : ⟪a₁, u₁⟫ = (1 - θ) * ⟪a₂, u₁⟫ + θ * ⟪y, u₁⟫ := by
      rw [ha_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := ha₁_min a₂ ha₂
    have h2 := ha₁_min y hyS
    rcases hθ.1.eq_or_lt with rfl | hθ_pos
    · exact Or.inl (by simpa using ha_eq)
    · rcases hθ.2.eq_or_lt with rfl | hθ_lt
      · exact Or.inr (by simpa [ha_eq] using hyH)
      · exact Or.inl (ha₁_uniq a₂ ha₂ (by nlinarith)).symm
  have ha_ne : a₁ ≠ a₂ := by
    intro heq
    subst heq
    have hF_sub (u v a : E) (hF : Convex ℝ (F v) ∧ (F v).Nonempty)
        (hSv : S ⊆ convexHull ℝ ({a} ∪ F v)) (ha_lt : ⟪a, u⟫ < H u) : F u ⊆ F v := by
      intro y ⟨hyS, hyHu⟩
      obtain ⟨μ, hμ, z, hzFv, rfl⟩ := mem_convexHull_singleton_union hF.1 hF.2 (hSv hyS)
      have hz_le : ⟪z, u⟫ ≤ H u := le_csSup (bddAbove_inner hS_cpt u) ⟨z, hzFv.1, rfl⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hyHu
      have hμ1 : μ = 1 := by nlinarith [hμ.1, hμ.2]
      simpa [hμ1] using hzFv
    have hF_eq : F u₁ = F u₂ := Set.Subset.antisymm
      (hF_sub u₁ u₂ a₁ (hF_prop u₂) hS₂ ha₁_lt) (hF_sub u₂ u₁ a₁ (hF_prop u₁) hS₁ ha₂_lt)
    obtain ⟨c, hc⟩ := hS_int
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    obtain ⟨θ₀, hθ₀, y₀, hy₀, hc_eq⟩ :=
      mem_convexHull_singleton_union (hF_prop u₁).1 (hF_prop u₁).2 (hS₁ (interior_subset hc))
    have hθ₀_pos : 0 < θ₀ := hθ₀.1.lt_of_ne' fun h0 ↦ by
      have hca : c = a₁ := by simpa [h0] using hc_eq
      have hmem : a₁ - (δ / 2) • u₁ ∈ S := hball <| by
        rw [← hca, Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (half_pos hδ).le, hu₁, mul_one]; linarith
      have hle := ha₁_min _ hmem
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁] at hle
      linarith
    have hθ₀_lt : θ₀ < 1 := hθ₀.2.lt_of_ne fun h1 ↦ by
      have hcy : c = y₀ := by simpa [h1] using hc_eq
      have hmem : y₀ + (δ / 2) • u₁ ∈ S := hball <| by
        rw [← hcy, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hδ).le, hu₁, mul_one]; linarith
      have hle := le_csSup (bddAbove_inner hS_cpt u₁) ⟨_, hmem, rfl⟩
      dsimp only at hle
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁, hy₀.2] at hle
      linarith
    have horth (w : E) (hw : ⟪w, u₁⟫ = 0) : ⟪w, u₂⟫ = 0 := by
      let t : ℝ := δ / (2 * (‖w‖ + 1))
      have ht : 0 < t := by positivity
      have hctw : c + t • w ∈ S := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        calc t * ‖w‖ < t * (‖w‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht
          _ = δ / 2 := by dsimp [t]; field_simp
          _ < δ := half_lt_self hδ
      obtain ⟨θ, _, y, hy, hctw_eq⟩ :=
        mem_convexHull_singleton_union (hF_prop u₁).1 (hF_prop u₁).2 (hS₁ hctw)
      have hy₂ : y ∈ F u₂ := hF_eq ▸ hy
      have hu₁_eq : (1 - θ) * ⟪a₁, u₁⟫ + θ * H u₁ = (1 - θ₀) * ⟪a₁, u₁⟫ + θ₀ * H u₁ := by
        have h1 := congrArg (⟪·, u₁⟫) hctw_eq
        have h2 := congrArg (⟪·, u₁⟫) hc_eq
        simp only [inner_add_left, real_inner_smul_left, hw, mul_zero, add_zero,
          hy.2, hy₀.2] at h1 h2
        linarith
      have hθ_eq : θ = θ₀ := mul_right_cancel₀ (sub_ne_zero.mpr ha₁_lt.ne') (by linarith)
      have h1 := congrArg (⟪·, u₂⟫) hctw_eq
      have h2 := congrArg (⟪·, u₂⟫) hc_eq
      simp only [inner_add_left, real_inner_smul_left, hy₂.2, (hF_eq ▸ hy₀).2, hθ_eq] at h1 h2
      exact mul_left_cancel₀ ht.ne' (by linarith)
    have hdot := horth (u₂ - ⟪u₂, u₁⟫ • u₁) (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁]; ring)
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂, one_pow,
      real_inner_comm u₂ u₁] at hdot
    have hsq : ⟪u₂, u₁⟫ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with hpos1 | hneg1
    · have hnorm_zero : ‖u₁ - u₂‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu₁, hu₂, real_inner_comm u₂ u₁, hpos1]; ring
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)))
    · have hadd_zero : ‖u₁ + u₂‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hu₁, hu₂, real_inner_comm u₂ u₁, hneg1]; ring
      have hu₂_neg : u₂ = -u₁ :=
        eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd_zero))
      have h1 : ⟪a₁, u₁⟫ < ⟪y₀, u₁⟫ := hy₀.2 ▸ ha₁_lt
      have h2 : ⟪a₁, u₂⟫ < ⟪y₀, u₂⟫ := (hF_eq ▸ hy₀).2 ▸ ha₂_lt
      rw [hu₂_neg, inner_neg_right, inner_neg_right] at h2
      linarith
  exact ⟨ha_ne, hsplit.resolve_left ha_ne⟩

/-- **Affine independence of pyramid apices**: if `u : Fin m → E` is an injective family of
pyramid directions for a compact convex body `S ⊆ E` with nonempty interior and `a : Fin m → E`
gives the corresponding apices, then `a` is affinely independent over `ℝ` and satisfies the
off-diagonal support identity `⟪a i, u j⟫ = sSup ((⟪·, u j⟫) '' S)` for all `i ≠ j`. -/
theorem IsPyramidDirection.affineIndependent_apices_of_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_int : (interior S).Nonempty) {m : ℕ} {u a : Fin m → E} (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, IsPyramidDirection S (u i))
    (ha_spec : ∀ i, a i ∈ S ∧ (∀ x ∈ S, ⟪a i, u i⟫ ≤ ⟪x, u i⟫) ∧
      (∀ x ∈ S, ⟪x, u i⟫ = ⟪a i, u i⟫ → x = a i) ∧
      ⟪a i, u i⟫ < sSup ((fun x : E ↦ ⟪x, u i⟫) '' S) ∧
      S ⊆ convexHull ℝ ({a i} ∪ {x ∈ S | ⟪x, u i⟫ = sSup ((fun x : E ↦ ⟪x, u i⟫) '' S)})) :
    AffineIndependent ℝ a ∧
      ∀ i j, i ≠ j → ⟪a i, u j⟫ = sSup ((fun x : E ↦ ⟪x, u j⟫) '' S) := by
  have hcross (i j : Fin m) (hij : i ≠ j) :
      ⟪a i, u j⟫ = sSup ((fun x : E ↦ ⟪x, u j⟫) '' S) := by
    obtain ⟨ha₁, ha₁_min, ha₁_uniq, ha₁_lt, hS₁⟩ := ha_spec i
    obtain ⟨ha₂, ha₂_min, ha₂_uniq, ha₂_lt, hS₂⟩ := ha_spec j
    exact (pair_apex_eq_sSup_of_ne hS_cpt hS_conv hS_int (hu_mem i).1 ha₁ ha₁_min ha₁_uniq ha₁_lt
      hS₁ (hu_mem j).1 ha₂ ha₂_min ha₂_uniq ha₂_lt hS₂ (hu_inj.ne hij)).2
  refine ⟨affineIndependent_iff.mpr fun t w hw_sum hw_vsub j hj ↦ ?_, hcross⟩
  have hpair := congrArg (⟪·, u j⟫) hw_vsub
  rw [inner_zero_left, sum_inner] at hpair
  simp_rw [real_inner_smul_left] at hpair
  rw [← Finset.add_sum_erase t _ hj] at hpair
  have herase : ∑ i ∈ t.erase j, w i * ⟪a i, u j⟫ =
      (∑ i ∈ t.erase j, w i) * sSup ((fun x : E ↦ ⟪x, u j⟫) '' S) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hcross i j (Finset.ne_of_mem_erase hi)]
  have hsum_er : ∑ i ∈ t.erase j, w i = -w j := by
    have := Finset.add_sum_erase t w hj; linarith
  rw [herase, hsum_er] at hpair
  have hmul_zero : w j * (⟪a j, u j⟫ - sSup ((fun x : E ↦ ⟪x, u j⟫) '' S)) = 0 := by linarith
  exact (mul_eq_zero.mp hmul_zero).resolve_right (sub_ne_zero.mpr (ha_spec j).2.2.2.1.ne)

/-- **Finiteness and cardinality upper bound for pyramid directions**: for any compact convex body
`S ⊆ E` with nonempty interior, `{u | Convex.IsPyramidDirection S u}` is finite and has cardinality
at most `Module.finrank ℝ E + 1`. -/
theorem finite_isPyramidDirection_and_ncard_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
    (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty) :
    {u | IsPyramidDirection S u}.Finite ∧
      {u | IsPyramidDirection S u}.ncard ≤ Module.finrank ℝ E + 1 := by
  have hcard_le (m : ℕ) (u : Fin m → E) (hu_inj : Function.Injective u)
      (hu_mem : ∀ i, IsPyramidDirection S (u i)) : m ≤ Module.finrank ℝ E + 1 := by
    choose a ha using fun i ↦ (hu_mem i).2
    have h_ind :=
      (IsPyramidDirection.affineIndependent_apices_of_injective
        hS_cpt hS_conv hS_int hu_inj hu_mem ha).1
    have h1 : m ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range a)) + 1 := by
      simpa using h_ind.card_le_finrank_succ
    exact h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hfin : {u | IsPyramidDirection S u}.Finite := by
    by_contra hinf
    obtain ⟨T, hT_sub, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℝ E + 2)
    let e : Fin (Module.finrank ℝ E + 2) ≃ T :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT_card)).symm
    have hle := hcard_le (Module.finrank ℝ E + 2) (fun i ↦ (e i).val)
      (Subtype.coe_injective.comp e.injective) fun i ↦ hT_sub (e i).property
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let e : Fin hfin.toFinset.card ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
  exact hcard_le _ (fun i ↦ (e i).val) (Subtype.coe_injective.comp e.injective) fun i ↦
    hfin.mem_toFinset.mp (e i).property

end AffineIndependenceStep4

/-! ### Positive and negative pyramid witnesses -/

section PyramidWitnesses

/-- Positive witness for `Convex.IsPyramidDirection`: `-e₀` is a pyramid direction of the standard
$2$-simplex `TauCeti.fullSimplex 2`. -/
theorem isPyramidDirection_neg_single_zero_fullSimplex_two :
    IsPyramidDirection (TauCeti.fullSimplex 2) (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let u : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [norm_neg, PiLp.norm_single, norm_one]
  have hinner (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, u⟫ = -x 0 := by
    simp [u, EuclideanSpace.inner_single_right]
  have he₀_mem : e₀ ∈ TauCeti.fullSimplex 2 := by
    rw [TauCeti.mem_fullSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [e₀], by simp [e₀]⟩
  have hH : sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫) '' TauCeti.fullSimplex 2) = 0 := by
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, TauCeti.zero_mem_fullSimplex 2⟩) ?_)
      (le_csSup (bddAbove_inner (TauCeti.isCompact_fullSimplex 2) u)
        ⟨0, TauCeti.zero_mem_fullSimplex 2, by simp [hinner]⟩)
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [hinner]; linarith [(TauCeti.mem_fullSimplex_iff.mp hx).1 0]
  refine isPyramidDirection_iff.mpr ⟨hu_norm, e₀, he₀_mem, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hinner, hinner]
    have hx_sum := (TauCeti.mem_fullSimplex_iff.mp hx).2
    have hx1 := (TauCeti.mem_fullSimplex_iff.mp hx).1 1
    simp only [Fin.sum_univ_two, e₀, PiLp.single_apply, ↓reduceIte] at hx_sum ⊢
    linarith
  · intro x hx heq
    rw [hinner, hinner] at heq
    have hx0 : x 0 = 1 := by simp only [e₀, PiLp.single_apply, ↓reduceIte] at heq; linarith
    have hx_sum := (TauCeti.mem_fullSimplex_iff.mp hx).2
    have hx1 := (TauCeti.mem_fullSimplex_iff.mp hx).1 1
    rw [Fin.sum_univ_two] at hx_sum
    have hx1_zero : x 1 = 0 := by linarith
    ext i; fin_cases i <;> simp [e₀, hx0, hx1_zero]
  · rw [hH, hinner]; simp [e₀]
  · intro x hx
    rw [hH]
    obtain ⟨hx_pos, hx_sum⟩ := TauCeti.mem_fullSimplex_iff.mp hx
    rw [Fin.sum_univ_two] at hx_sum
    by_cases hx0 : x 0 = 1
    · have hx1_zero : x 1 = 0 := by linarith [hx_pos 1]
      have hxe : x = e₀ := by ext i; fin_cases i <;> simp [e₀, hx0, hx1_zero]
      exact hxe ▸ subset_convexHull ℝ _ (Or.inl rfl)
    · have hx0_lt : x 0 < 1 := lt_of_le_of_ne (by linarith [hx_pos 1]) hx0
      have hden : 0 < 1 - x 0 := sub_pos.mpr hx0_lt
      let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (x 1 / (1 - x 0))
      have hy_mem : y ∈ TauCeti.fullSimplex 2 := by
        rw [TauCeti.mem_fullSimplex_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · simp [y]
          · simp only [y, Fin.mk_one, PiLp.single_apply, ↓reduceIte]
            exact div_nonneg (hx_pos 1) hden.le
        · rw [Fin.sum_univ_two]
          simp only [y, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
          exact (div_le_one hden).mpr (by linarith)
      have hx_comb : x = x 0 • e₀ + (1 - x 0) • y := by
        ext i; fin_cases i
        · simp [e₀, y]
        · simp [e₀, y, mul_div_cancel₀ _ hden.ne']
      rw [hx_comb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr ⟨hy_mem, by rw [hinner]; simp [y]⟩))
        (hx_pos 0) hden.le (by ring)

/-- Negative witness for `Convex.IsPyramidDirection`: `e₀` is not a pyramid direction of
`TauCeti.fullSimplex 2` because the minimum `0` is attained at both `0` and `e₁`. -/
theorem not_isPyramidDirection_single_zero_fullSimplex_two :
    ¬ IsPyramidDirection (TauCeti.fullSimplex 2) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rintro ⟨-, a, ha_mem, ha_min, ha_uniq, -⟩
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = x 0 := by
    simp [EuclideanSpace.inner_single_right]
  have he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ TauCeti.fullSimplex 2 := by
    rw [TauCeti.mem_fullSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩
  have h0_eq : a = 0 := (ha_uniq 0 (TauCeti.zero_mem_fullSimplex 2) <| by
    have h1 := ha_min 0 (TauCeti.zero_mem_fullSimplex 2)
    have h2 : 0 ≤ a 0 := (TauCeti.mem_fullSimplex_iff.mp ha_mem).1 0
    rw [hinner, hinner] at h1
    simp only [PiLp.zero_apply] at h1
    rw [hinner, hinner]; simp; linarith).symm
  have he₁_eq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = a := ha_uniq _ he₁ <| by
    rw [h0_eq, hinner, hinner]; simp
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) he₁_eq
  simp [h0_eq] at hcomp

end PyramidWitnesses

end Convex
