module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovObservables
public import PaperLib.Probability.SpinGlassConformalKPZ.VoronoiCrossing

import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Voronoi Connectedness, Strict Exterior Segments, Exterior Jordan Crossings, and Circle Arcs

This module collects the geometric and planar-topological building blocks used to construct
approximating hexagonal Jordan domains and localize their boundary arcs:
1. Voronoi connectedness (`adj_of_inter_triangularVoronoiCell`, `exists_walk_along_path`,
   `exists_walk_to_bdry_of_path`), strict interior-toward-center Voronoi separation
   (`notMem_triangularVoronoiCell_of_convex_toward_center`,
   `hexMidpoint_mem_triangularVoronoiCell_right`), lattice translation of hexagonal Jordan domains,
   and convex-corner walks (`exists_convex_corner_close`).
2. Exterior four-arc Jordan crossings (`jordan_exterior_crossing_inter`), boundary midpoint
   parametrization (`hexMidpoint_eq_hexCycleAddCircleHomeo`), and unit-circle angle/arc
   identification (`angle02pi`, `sphereOpenArc`, `sphereClosedArc`,
   `sphere_arc_of_connected_split`).
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Complex Filter Metric Set Topology

private lemma sqrt3_pos_sg : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_sg : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### Section 1: Voronoi Connectedness, Strict Exterior Segments, and Hex Corners -/

section VoronoiGeometry

/-- Two distinct lattice sites whose `δ`-Voronoi cells intersect (`δ > 0`) are adjacent in
`SimpleGraph.triangularLatticeGraph`. -/
theorem adj_of_inter_triangularVoronoiCell {δ : ℝ} (hδ : 0 < δ) {u v : ℤ × ℤ}
    (huv : u ≠ v)
    {z : ℂ} (hu : z ∈ triangularVoronoiCell δ u) (hv : z ∈ triangularVoronoiCell δ v) :
    SimpleGraph.triangularLatticeGraph.Adj u v := by
  have hdu := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hu
  have hdv := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hv
  have hdist : dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed v) ≤
      2 * (δ / Real.sqrt 3) := by
    calc dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed v)
        ≤ dist ((δ : ℂ) * triangularEmbed u) z + dist z ((δ : ℂ) * triangularEmbed v) :=
          dist_triangle _ _ _
      _ = dist z ((δ : ℂ) * triangularEmbed u) + dist z ((δ : ℂ) * triangularEmbed v) := by
          rw [dist_comm]
      _ ≤ δ / Real.sqrt 3 + δ / Real.sqrt 3 := add_le_add hdu hdv
      _ = 2 * (δ / Real.sqrt 3) := by ring
  have hnorm_scaled :
      dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed v) =
        δ * ‖triangularEmbed u - triangularEmbed v‖ := by
    rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  rw [hnorm_scaled] at hdist
  have hnorm_le : ‖triangularEmbed u - triangularEmbed v‖ ≤ 2 / Real.sqrt 3 := by
    have : δ * ‖triangularEmbed u - triangularEmbed v‖ ≤ δ * (2 / Real.sqrt 3) := by
      linarith [show 2 * (δ / Real.sqrt 3) = δ * (2 / Real.sqrt 3) by ring]
    exact le_of_mul_le_mul_left this hδ
  have hsq_le : ‖triangularEmbed u - triangularEmbed v‖ ^ 2 ≤ 4 / 3 := by
    have h1 := mul_self_le_mul_self (norm_nonneg _) hnorm_le
    have h2 : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 4 / 3 := by
      rw [div_mul_div_comm, sqrt3_sq_sg]; norm_num
    nlinarith
  have hform := norm_sq_triangularEmbed_sub u v
  set a : ℤ := u.1 - v.1
  set b : ℤ := u.2 - v.2
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  have hq_pos : (1 : ℤ) ≤ a ^ 2 - a * b + b ^ 2 := by
    have h2 : 2 * (a ^ 2 - a * b + b ^ 2) = a ^ 2 + b ^ 2 + (a - b) ^ 2 := by ring
    have hpos : (0 : ℤ) < a ^ 2 + b ^ 2 := by
      rcases hab_ne with ha | hb
      · linarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · linarith [sq_nonneg a, sq_pos_of_ne_zero hb]
    nlinarith [sq_nonneg (a - b)]
  have hq_lt2 : a ^ 2 - a * b + b ^ 2 < 2 := by
    have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) < (2 : ℤ) := by
      push_cast
      rw [hform] at hsq_le
      have hcast' : (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≤ 4 / 3 := by
        simpa only [a, b, Int.cast_sub] using hsq_le
      linarith
    exact_mod_cast hcast
  have hq_eq1 : a ^ 2 - a * b + b ^ 2 = 1 := by omega
  have hnorm_sq1 : ‖triangularEmbed u - triangularEmbed v‖ ^ 2 = 1 := by
    rw [hform]
    have h1 : (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 = 1 := by exact_mod_cast hq_eq1
    simpa only [a, b, Int.cast_sub] using h1
  rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq]
  nlinarith [norm_nonneg (triangularEmbed u - triangularEmbed v)]

/-- Scaling equivalence between `δ`-Voronoi cells and unit Voronoi cells for `δ > 0`. -/
theorem mem_triangularVoronoiCell_scale_iff {δ : ℝ} (hδ : 0 < δ) {v : ℤ × ℤ} {z : ℂ} :
    z ∈ triangularVoronoiCell δ v ↔ (δ⁻¹ : ℝ) • z ∈ triangularVoronoiCell 1 v := by
  have hpos : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hdist : ∀ u : ℤ × ℤ,
      dist ((δ⁻¹ : ℝ) • z) (((1 : ℝ) : ℂ) * triangularEmbed u) =
        δ⁻¹ * dist z ((δ : ℂ) * triangularEmbed u) := fun u ↦ by
    rw [Complex.ofReal_one, one_mul, Complex.dist_eq, Complex.dist_eq, Complex.real_smul,
      Complex.ofReal_inv]
    have hfactor : (δ : ℂ)⁻¹ * z - triangularEmbed u =
        (δ : ℂ)⁻¹ * (z - (δ : ℂ) * triangularEmbed u) := by
      have hne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      field_simp [hne]
    rw [hfactor, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  constructor
  · intro hz u
    rw [hdist v, hdist u]
    exact mul_le_mul_of_nonneg_left (hz u) hpos.le
  · intro hz u
    have h := hz u
    rw [hdist v, hdist u] at h
    exact le_of_mul_le_mul_left h hpos

/-- Moving strictly from any point `p ∈ cell δ v` toward the center `δ * e(v)` yields a point
strictly closer to `δ * e(v)` than to every other lattice center `δ * e(w)`. -/
theorem notMem_triangularVoronoiCell_of_convex_toward_center {δ : ℝ} (hδ : 0 < δ)
    {v w : ℤ × ℤ} (hvw : w ≠ v) {p : ℂ} (hp : p ∈ triangularVoronoiCell δ v)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • ((δ : ℂ) * triangularEmbed v) ∉ triangularVoronoiCell δ w := by
  set cv : ℂ := (δ : ℂ) * triangularEmbed v
  set cw : ℂ := (δ : ℂ) * triangularEmbed w
  set q : ℂ := (1 - t) • p + t • cv
  have hle : dist p cv ≤ dist p cw := hp w
  have hns_le : Complex.normSq (p - cv) ≤ Complex.normSq (p - cw) := by
    rw [Complex.dist_eq, Complex.dist_eq] at hle
    have hsq := mul_self_le_mul_self (norm_nonneg _) hle
    simpa only [← sq, Complex.sq_norm] using hsq
  have hcvw_ne : cv - cw ≠ 0 := by
    intro h0
    apply hvw
    have heq : (δ : ℂ) * triangularEmbed v = (δ : ℂ) * triangularEmbed w := sub_eq_zero.mp h0
    have hne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    exact (triangularEmbed_injective (mul_left_cancel₀ hne heq)).symm
  have hcvw_pos : 0 < Complex.normSq (cv - cw) := Complex.normSq_pos.mpr hcvw_ne
  have hq_id : Complex.normSq (q - cw) - Complex.normSq (q - cv) =
      (1 - t) * (Complex.normSq (p - cw) - Complex.normSq (p - cv)) +
        t * Complex.normSq (cv - cw) := by
    simp only [q, Complex.normSq_apply, sub_re, sub_im, add_re, add_im, Complex.real_smul,
      mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hdiff_pos : 0 < Complex.normSq (q - cw) - Complex.normSq (q - cv) := by
    rw [hq_id]
    have h1 : 0 ≤ (1 - t) * (Complex.normSq (p - cw) - Complex.normSq (p - cv)) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < t * Complex.normSq (cv - cw) := mul_pos ht0 hcvw_pos
    linarith
  intro hqw
  have hqw' : dist q cw ≤ dist q cv := hqw v
  rw [Complex.dist_eq, Complex.dist_eq] at hqw'
  have hsq := mul_self_le_mul_self (norm_nonneg _) hqw'
  have hns' : Complex.normSq (q - cw) ≤ Complex.normSq (q - cv) := by
    simpa only [← sq, Complex.sq_norm] using hsq
  linarith

/-- The scaled dual midpoint `δ * hexMidpoint e` belongs to
`triangularVoronoiCell δ (hexRight e)`. -/
theorem hexMidpoint_mem_triangularVoronoiCell_right {δ : ℝ} (hδ : 0 < δ) (e : HexDirEdge) :
    (δ : ℂ) * hexMidpoint e ∈ triangularVoronoiCell δ (hexRight e) := by
  rw [mem_triangularVoronoiCell_scale_iff hδ]
  have hinv : (δ⁻¹ : ℝ) • ((δ : ℂ) * hexMidpoint e) = hexMidpoint e := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne',
      Complex.ofReal_one, one_mul]
  rw [hinv]
  exact dualSeg_subset_voronoi_right e
    ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, by
      simp [hexMidpoint_def, smul_add]⟩

/-- The scaled dual midpoint `δ * hexMidpoint e` lies within `δ` of `δ * e(hexLeft e)` and
within `δ` of `δ * e(hexRight e)`. -/
theorem dist_hexMidpoint_hexRight_le {δ : ℝ} (hδ : 0 < δ) (e : HexDirEdge) :
    dist ((δ : ℂ) * hexMidpoint e) ((δ : ℂ) * triangularEmbed (hexRight e)) ≤ δ :=
  dist_le_of_mem_triangularVoronoiCell hδ (hexMidpoint_mem_triangularVoronoiCell_right hδ e)

/-- Any point in `cell δ (hexRight e)` lies within `< 2 * δ` of `δ * e(hexLeft e)`. -/
theorem dist_hexLeft_lt_two_mul_of_mem_hexRight_cell {δ : ℝ} (hδ : 0 < δ) (e : HexDirEdge)
    {z : ℂ} (hz : z ∈ triangularVoronoiCell δ (hexRight e)) :
    dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z < 2 * δ := by
  have hadj := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one _ _).mp
    (hexLeft_adj_hexRight e)
  have hstep : dist ((δ : ℂ) * triangularEmbed (hexLeft e))
      ((δ : ℂ) * triangularEmbed (hexRight e)) = δ := by
    rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    rw [Complex.dist_eq] at hadj; rw [hadj, mul_one]
  have h2 := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hz
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by nlinarith [sqrt3_sq_sg, sqrt3_pos_sg]
  have hdiv : δ / Real.sqrt 3 < δ := (div_lt_iff₀ sqrt3_pos_sg).mpr (by nlinarith)
  calc dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z
      ≤ dist ((δ : ℂ) * triangularEmbed (hexLeft e))
          ((δ : ℂ) * triangularEmbed (hexRight e)) +
        dist ((δ : ℂ) * triangularEmbed (hexRight e)) z := dist_triangle _ _ _
    _ = δ + dist z ((δ : ℂ) * triangularEmbed (hexRight e)) := by rw [hstep, dist_comm]
    _ < 2 * δ := by linarith

/-- **Voronoi Connectedness along a Continuous Path**: if a continuous curve `γ : [0, 1] → ℂ`
starts in `cell δ u` and ends in `cell δ v` (`δ > 0`), there is a primal walk from `u` to `v`
whose every vertex has Voronoi cell meeting `γ '' [0, 1]`. -/
theorem exists_walk_along_path {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 1))
    {u v : ℤ × ℤ} (hu : γ 0 ∈ triangularVoronoiCell δ u)
    (hv : γ 1 ∈ triangularVoronoiCell δ v) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ p ∈ w.support, (triangularVoronoiCell δ p ∩ γ '' Icc 0 1).Nonempty := by
  classical
  let K : Set ℂ := γ '' Icc 0 1
  have hKcpt : IsCompact K := isCompact_Icc.image_of_continuousOn hγ
  have hKconn : IsPreconnected K :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected.image γ hγ
  have hSfin : {p : ℤ × ℤ | (triangularVoronoiCell δ p ∩ K).Nonempty}.Finite :=
    finite_triangularVoronoiCell_inter_of_isBounded hδ hKcpt.isBounded
  let S : Finset (ℤ × ℤ) := hSfin.toFinset
  have hmemS : ∀ p, p ∈ S ↔ (triangularVoronoiCell δ p ∩ K).Nonempty := fun p ↦
    hSfin.mem_toFinset
  have huS : u ∈ S := (hmemS u).mpr ⟨γ 0, hu, ⟨0, by simp, rfl⟩⟩
  have hvS : v ∈ S := (hmemS v).mpr ⟨γ 1, hv, ⟨1, by simp, rfl⟩⟩
  let C : Finset (ℤ × ℤ) := primalComp S u
  let R : Finset (ℤ × ℤ) := S \ C
  have hvC : v ∈ C := by
    by_contra hv_notC
    have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvS, hv_notC⟩
    have huC : u ∈ C := mem_primalComp_iff.mpr ⟨huS, .nil, fun p hp ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp; rwa [hp]⟩
    let F₁ : Set ℂ := ⋃ p ∈ C, triangularVoronoiCell δ p
    let F₂ : Set ℂ := ⋃ p ∈ R, triangularVoronoiCell δ p
    have hF₁ : IsClosed F₁ :=
      C.finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_triangularVoronoiCell δ p
    have hF₂ : IsClosed F₂ :=
      R.finite_toSet.isClosed_biUnion fun p _ ↦ isClosed_triangularVoronoiCell δ p
    have hcover : K ⊆ F₁ ∪ F₂ := by
      intro z hz
      have hcov := iUnion_triangularVoronoiCell hδ
      have hz' : z ∈ ⋃ p : ℤ × ℤ, triangularVoronoiCell δ p := by rw [hcov]; trivial
      obtain ⟨p, hpz⟩ := Set.mem_iUnion.mp hz'
      have hpS : p ∈ S := (hmemS p).mpr ⟨z, hpz, hz⟩
      by_cases hpC : p ∈ C
      · exact Or.inl (Set.mem_biUnion hpC hpz)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hpS, hpC⟩) hpz)
    have hne1 : (K ∩ F₁).Nonempty := ⟨γ 0, ⟨0, by simp, rfl⟩, Set.mem_biUnion huC hu⟩
    have hne2 : (K ∩ F₂).Nonempty := ⟨γ 1, ⟨1, by simp, rfl⟩, Set.mem_biUnion hvR hv⟩
    have hinter : (K ∩ (F₁ ∩ F₂)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub := (isPreconnected_iff_subset_of_disjoint_closed.mp hKconn)
        F₁ F₂ hF₁ hF₂ hcover hempty
      rcases hsub with hsub1 | hsub2
      · obtain ⟨z, hzK, hz2⟩ := hne2
        exact Set.notMem_empty z (hempty ▸ ⟨hzK, hsub1 hzK, hz2⟩)
      · obtain ⟨z, hzK, hz1⟩ := hne1
        exact Set.notMem_empty z (hempty ▸ ⟨hzK, hz1, hsub2 hzK⟩)
    obtain ⟨z, _, hz1, hz2⟩ := hinter
    obtain ⟨p, hpC, hzp⟩ := Set.mem_iUnion₂.mp hz1
    obtain ⟨q, hqR, hzq⟩ := Set.mem_iUnion₂.mp hz2
    have hqS : q ∈ S := (Finset.mem_sdiff.mp hqR).1
    have hq_notC : q ∉ C := (Finset.mem_sdiff.mp hqR).2
    have hpq : p ≠ q := fun h ↦ hq_notC (h ▸ hpC)
    have hadj := adj_of_inter_triangularVoronoiCell hδ hpq hzp hzq
    obtain ⟨_, wu, hwu⟩ := mem_primalComp_iff.mp hpC
    apply hq_notC
    refine mem_primalComp_iff.mpr ⟨hqS, wu.append (.cons hadj .nil), fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact hwu x hx1
    · exact hqS
  obtain ⟨_, w, hw⟩ := mem_primalComp_iff.mp hvC
  exact ⟨w, fun p hp ↦ (hmemS p).mp (hw p hp)⟩

/-- If a continuous path joins `u ∈ D` to `v ∉ D`, stopping the Voronoi walk at its first exit
produces a boundary edge `e ∈ bdryEdges D` and a primal walk in `D` from `u` to `hexLeft e`, all
of whose Voronoi cells (plus `hexRight e`'s cell) meet the path. -/
theorem exists_walk_to_bdry_of_path {D : Finset (ℤ × ℤ)} {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    {u v : ℤ × ℤ} (huD : u ∈ D) (hvD : v ∉ D)
    (hu : γ 0 ∈ triangularVoronoiCell δ u) (hv : γ 1 ∈ triangularVoronoiCell δ v) :
    ∃ e ∈ bdryEdges D, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u (hexLeft e),
      (∀ p ∈ w.support, p ∈ D ∧ (triangularVoronoiCell δ p ∩ γ '' Icc 0 1).Nonempty) ∧
      (triangularVoronoiCell δ (hexRight e) ∩ γ '' Icc 0 1).Nonempty := by
  obtain ⟨w0, hw0⟩ := exists_walk_along_path hδ hγ hu hv
  have hfirst : ∀ {a b : ℤ × ℤ} (p : SimpleGraph.triangularLatticeGraph.Walk a b),
      a ∈ D → b ∉ D →
      (∀ q ∈ p.support, (triangularVoronoiCell δ q ∩ γ '' Icc 0 1).Nonempty) →
      ∃ e ∈ bdryEdges D, ∃ w : SimpleGraph.triangularLatticeGraph.Walk a (hexLeft e),
        (∀ q ∈ w.support,
          q ∈ D ∧ (triangularVoronoiCell δ q ∩ γ '' Icc 0 1).Nonempty) ∧
        (triangularVoronoiCell δ (hexRight e) ∩ γ '' Icc 0 1).Nonempty := by
    intro a b p
    induction p with
    | @nil a => intro ha hna _; exact absurd ha hna
    | @cons a b c hadj p ih =>
      intro ha hnc hsup
      have haK := hsup a (by simp)
      have hbK := hsup b (List.mem_cons_of_mem _ p.start_mem_support)
      by_cases hbD : b ∈ D
      · obtain ⟨e, he, w, hw, hR⟩ :=
          ih hbD hnc (fun q hq ↦ hsup q (List.mem_cons_of_mem _ hq))
        refine ⟨e, he, .cons hadj w, fun q hq ↦ ?_, hR⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact ⟨ha, haK⟩
        · exact hw q hq'
      · obtain ⟨i, hi⟩ := exists_faceEdge_of_adj hadj
        let e := faceEdge a i
        have hLe : hexLeft e = a := hexLeft_faceEdge a i
        have hRe : hexRight e = b := hi
        have heB : e ∈ bdryEdges D := mem_bdryEdges_iff.mpr ⟨hLe ▸ ha, hRe ▸ hbD⟩
        refine ⟨e, heB, SimpleGraph.Walk.nil.copy rfl hLe.symm, fun q hq ↦ ?_, hRe ▸ hbK⟩
        have hqa : q = a := by simpa [SimpleGraph.Walk.support_copy] using hq
        exact hqa ▸ ⟨ha, haK⟩
  exact hfirst w0 huD hvD hw0

/-- Translating a hexagonal Jordan domain by any lattice vector `t : ℤ × ℤ` preserves
`IsHexJordanDomain`. -/
theorem isHexJordanDomain_translate {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    (t : ℤ × ℤ) : IsHexJordanDomain (D.image (· + t)) := by
  let iso := triangularTransIso t
  have hiso_symm : ∀ p : ℤ × ℤ, iso.symm p = p - t := fun _ ↦ rfl
  have hmem : ∀ p, p ∈ D.image (· + t) ↔ iso.symm p ∈ D := fun p ↦ by
    simp only [Finset.mem_image, hiso_symm]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by rwa [show p - t = a by rw [← h]; abel],
      fun hp ↦ ⟨p - t, hp, sub_add_cancel p t⟩⟩
  refine ⟨hD.nonempty.image _, ?_, ?_⟩
  · intro u hu v hv
    have hu' : iso.symm u ∈ (D : Set (ℤ × ℤ)) := (hmem u).mp hu
    have hv' : iso.symm v ∈ (D : Set (ℤ × ℤ)) := (hmem v).mp hv
    obtain ⟨w, hw⟩ := hD.connected _ hu' _ hv'
    refine ⟨(w.map iso.toHom).copy (by simp) (by simp), fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hmem _).mpr (by simpa using hw p hp)
  · intro u hu v hv
    have hu' : iso.symm u ∉ D := fun h ↦ hu ((hmem u).mpr h)
    have hv' : iso.symm v ∉ D := fun h ↦ hv ((hmem v).mpr h)
    obtain ⟨w, hw⟩ := hD.compl_connected _ hu' _ hv'
    refine ⟨(w.map iso.toHom).copy (by simp) (by simp), fun q hq hqD ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hpD : p ∈ D := by simpa using (hmem (iso p)).mp hqD
    exact hw p hp hpD

/-- Every boundary step `bdryNext D e` keeps `hexLeft` fixed or moves to an adjacent face. -/
theorem hexLeft_bdryNext_eq_or_adj_pub (D : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    hexLeft (bdryNext D e) = hexLeft e ∨
    SimpleGraph.triangularLatticeGraph.Adj (hexLeft e) (hexLeft (bdryNext D e)) := by
  have hL : hexLeft e = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2) := by
    rw [hexLeft_def, hexTarget_def, (hexFace_rev_left_right e.1 e.2).2]
  rw [bdryNext_def]
  split_ifs
  · right
    rw [hL, hexLeft_def]
    have hne : (hexRevIdx e.1 e.2 + 2 : Fin 3) ≠ hexRevIdx e.1 e.2 + 1 := by
      have hfin : ∀ r : Fin 3, r + 2 ≠ r + 1 := by decide
      exact hfin _
    exact hexFace_adj_hexFace (hexTarget e) hne
  · left
    rw [hexLeft_def, hL]

/-- Within at most 6 steps of `bdryNext D` from any boundary edge `e`, there is a convex corner
edge `e'` (meaning `hexLeft (bdryPrev D e') = hexLeft e'`) joined to `hexLeft e` by a primal
walk in `D` whose every face lies within Euclidean distance `6 * δ` of `δ * e(hexLeft e)`. -/
theorem exists_convex_corner_close {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e : HexDirEdge} (he : e ∈ bdryEdges D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r < 6,
      let e' := (bdryNext D)^[r + 1] e
      e' ∈ bdryEdges D ∧
      hexLeft (bdryPrev D e') = hexLeft e' ∧
      ∃ w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft e) (hexLeft e'),
        ∀ p ∈ w.support, p ∈ D ∧
          dist ((δ : ℂ) * triangularEmbed p) ((δ : ℂ) * triangularEmbed (hexLeft e)) ≤
            6 * δ := by
  obtain ⟨r, hr6, hcor⟩ := exists_convex_corner_within_six hD he
  refine ⟨r, hr6, bdryNext_iterate_mem he (r + 1), ?_, ?_⟩
  · have hprev : bdryPrev D ((bdryNext D)^[r + 1] e) = (bdryNext D)^[r] e := by
      rw [Function.iterate_succ_apply', bdryPrev_bdryNext (bdryNext_iterate_mem he r)]
    rw [hprev]; exact hcor
  · have hwalk : ∀ m : ℕ,
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft e) (hexLeft ((bdryNext D)^[m] e)),
          ∀ p ∈ w.support, p ∈ D ∧
            dist ((δ : ℂ) * triangularEmbed p) ((δ : ℂ) * triangularEmbed (hexLeft e)) ≤
              (m : ℝ) * δ := by
      intro m
      induction m with
      | zero =>
        refine ⟨.nil, fun p hp ↦ ?_⟩
        obtain rfl : p = hexLeft e := List.mem_singleton.mp hp
        exact ⟨(mem_bdryEdges_iff.mp he).1, by rw [dist_self]; positivity⟩
      | succ m ih =>
        obtain ⟨w, hw⟩ := ih
        have hstep := hexLeft_bdryNext_eq_or_adj_pub D ((bdryNext D)^[m] e)
        rw [← Function.iterate_succ_apply' (bdryNext D) m e] at hstep
        have hm1_D : hexLeft ((bdryNext D)^[m + 1] e) ∈ D :=
          (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he (m + 1))).1
        rcases hstep with heq | hadj
        · refine ⟨w.copy rfl heq.symm, fun p hp ↦ ?_⟩
          rw [SimpleGraph.Walk.support_copy] at hp
          obtain ⟨hpD, hpd⟩ := hw p hp
          exact ⟨hpD, hpd.trans (by push_cast; linarith)⟩
        · refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp1 | rfl
          · obtain ⟨hpD, hpd⟩ := hw p hp1
            exact ⟨hpD, hpd.trans (by push_cast; linarith)⟩
          · refine ⟨hm1_D, ?_⟩
            have hmd := (hw _ w.end_mem_support).2
            have hstep_d : dist ((δ : ℂ) * triangularEmbed (hexLeft ((bdryNext D)^[m + 1] e)))
                ((δ : ℂ) * triangularEmbed (hexLeft ((bdryNext D)^[m] e))) = δ := by
              rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hδ.le]
              have hd := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one _ _).mp
                hadj.symm
              rw [Complex.dist_eq] at hd
              rw [hd, mul_one]
            calc dist ((δ : ℂ) * triangularEmbed (hexLeft ((bdryNext D)^[m + 1] e)))
                  ((δ : ℂ) * triangularEmbed (hexLeft e))
                ≤ dist ((δ : ℂ) * triangularEmbed (hexLeft ((bdryNext D)^[m + 1] e)))
                    ((δ : ℂ) * triangularEmbed (hexLeft ((bdryNext D)^[m] e))) +
                  dist ((δ : ℂ) * triangularEmbed (hexLeft ((bdryNext D)^[m] e)))
                    ((δ : ℂ) * triangularEmbed (hexLeft e)) := dist_triangle _ _ _
              _ ≤ δ + (m : ℝ) * δ := by rw [hstep_d]; linarith
              _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    obtain ⟨w, hw⟩ := hwalk (r + 1)
    refine ⟨w, fun p hp ↦ ?_⟩
    obtain ⟨hpD, hpd⟩ := hw p hp
    have hr6' : ((r + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show r + 1 ≤ 6 by omega)
    exact ⟨hpD, hpd.trans (by nlinarith)⟩

end VoronoiGeometry

/-! ### Section 2: Exterior Four-Arc Jordan Crossings and Unit-Circle Arc Identification -/

section ExteriorAndCircle

/-- **Exterior Four-Arc Jordan Crossing Theorem**: any two continuous curves in the closed exterior
`(filledHull J \ J)ᶜ` of a Jordan curve `J` connecting opposite boundary arcs must intersect. -/
theorem jordan_exterior_crossing_inter {J : Set ℂ} {p t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h41 : t₄ < t₁ + p)
    (γ : AddCircle p ≃ₜ J)
    {α β : ℝ → ℂ} (hαc : ContinuousOn α (Icc 0 1)) (hβc : ContinuousOn β (Icc 0 1))
    (hαE : ∀ s ∈ Icc 0 1, α s ∉ TauCeti.filledHull J \ J)
    (hβE : ∀ t ∈ Icc 0 1, β t ∉ TauCeti.filledHull J \ J)
    (hα0 : ∃ r ∈ Icc t₁ t₂, α 0 = (γ (r : AddCircle p) : ℂ))
    (hα1 : ∃ r ∈ Icc t₃ t₄, α 1 = (γ (r : AddCircle p) : ℂ))
    (hβ0 : ∃ r ∈ Icc t₂ t₃, β 0 = (γ (r : AddCircle p) : ℂ))
    (hβ1 : ∃ r ∈ Icc t₄ (t₁ + p), β 1 = (γ (r : AddCircle p) : ℂ)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, α s = β t := by
  have hp : 0 < p := by linarith
  have hJ : TauCeti.IsJordanCurve J :=
    TauCeti.isJordanCurve_iff.mpr ⟨γ.symm.trans (AddCircle.homeomorphCircle hp.ne')⟩
  obtain ⟨E, hES, hEB, _⟩ := hJ.exists_homeomorph_image_sphere
  let inv : ℂ → ℂ := fun w ↦ ((‖w‖ ^ 2)⁻¹ : ℝ) • w
  have hinv_norm : ∀ {w : ℂ}, 1 ≤ ‖w‖ → ‖inv w‖ = ‖w‖⁻¹ := fun {w} hw ↦ by
    have hpos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw
    simp only [inv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos))]
    field_simp [hpos.ne']
  have hinv_le : ∀ {w : ℂ}, 1 ≤ ‖w‖ →
      inv w ∈ closedBall (0 : ℂ) 1 := fun {w} hw ↦ by
    rw [mem_closedBall_zero_iff, hinv_norm hw]
    exact inv_le_one_of_one_le₀ hw
  have hinv_sphere : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) 1 → inv w = w := fun {w} hw ↦ by
    rw [mem_sphere_zero_iff_norm] at hw
    simp [inv, hw]
  have hinv_inj : Set.InjOn inv {w : ℂ | 1 ≤ ‖w‖} := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : 0 < ‖w₁‖ := lt_of_lt_of_le zero_lt_one hw₁
    have hn : ‖w₁‖ = ‖w₂‖ := by
      have h := congrArg norm heq
      rw [hinv_norm hw₁, hinv_norm hw₂] at h
      exact inv_injective h
    have hne : ((‖w₁‖ ^ 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (sq_pos_of_pos h1).ne'
    have hsmul :
        ((‖w₁‖ ^ 2)⁻¹ : ℝ) • w₁ = ((‖w₁‖ ^ 2)⁻¹ : ℝ) • w₂ := by
      simpa only [inv, hn] using heq
    exact smul_right_injective ℂ hne hsmul
  have hinv_cont : ContinuousOn inv {w : ℂ | 1 ≤ ‖w‖} :=
    ((continuous_norm.pow 2).continuousOn.inv₀ fun w hw ↦
      (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hw)).ne').smul continuousOn_id
  have hE_ge1 : ∀ z, z ∉ TauCeti.filledHull J \ J → 1 ≤ ‖E.symm z‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    apply hz
    rw [← hEB]
    exact ⟨E.symm z, mem_ball_zero_iff.mpr hlt, E.apply_symm_apply z⟩
  have hfill_sphere : TauCeti.filledHull (sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := by
    have h1 := (TauCeti.isJordanDomain_ball (0 : ℂ)
      one_pos).isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
      isOpen_ball isBounded_ball
    have hfr : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
    rw [hfr] at h1
    ext w
    constructor
    · intro hw
      by_cases hws : w ∈ sphere (0 : ℂ) 1
      · exact sphere_subset_closedBall hws
      · exact ball_subset_closedBall (h1.symm ▸ ⟨hw, hws⟩)
    · intro hw
      by_cases hws : w ∈ sphere (0 : ℂ) 1
      · exact TauCeti.subset_filledHull hws
      · have hwb : w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          rw [mem_closedBall_zero_iff] at hw
          rw [mem_sphere_zero_iff_norm] at hws
          exact lt_of_le_of_ne hw hws
        exact (h1 ▸ hwb).1
  let eS : sphere (0 : ℂ) 1 ≃ₜ J :=
    (E.image (sphere (0 : ℂ) 1)).trans (Homeomorph.setCongr hES)
  let γ' : AddCircle p ≃ₜ sphere (0 : ℂ) 1 := γ.trans eS.symm
  have hγ'_apply : ∀ x : AddCircle p, (γ' x : ℂ) = E.symm (γ x : ℂ) := fun x ↦ by
    have h1 : E (γ' x : ℂ) = (γ x : ℂ) := congrArg Subtype.val (eS.apply_symm_apply (γ x))
    rw [← h1, E.symm_apply_apply]
  let α' : ℝ → ℂ := inv ∘ E.symm ∘ α
  let β' : ℝ → ℂ := inv ∘ E.symm ∘ β
  have hα'c : ContinuousOn α' (Icc 0 1) :=
    hinv_cont.comp (E.symm.continuous.continuousOn.comp hαc (mapsTo_univ _ _))
      (fun s hs ↦ hE_ge1 (α s) (hαE s hs))
  have hβ'c : ContinuousOn β' (Icc 0 1) :=
    hinv_cont.comp (E.symm.continuous.continuousOn.comp hβc (mapsTo_univ _ _))
      (fun t ht ↦ hE_ge1 (β t) (hβE t ht))
  have hα'F : ∀ s ∈ Icc 0 1, α' s ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) := fun s hs ↦
    hfill_sphere.symm ▸ hinv_le (hE_ge1 (α s) (hαE s hs))
  have hβ'F : ∀ t ∈ Icc 0 1, β' t ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) := fun t ht ↦
    hfill_sphere.symm ▸ hinv_le (hE_ge1 (β t) (hβE t ht))
  have hbdry_pt : ∀ {r : ℝ} {z : ℂ}, z = (γ (r : AddCircle p) : ℂ) →
      inv (E.symm z) = (γ' (r : AddCircle p) : ℂ) := fun {r z} hz ↦ by
    rw [hz, ← hγ'_apply]
    exact hinv_sphere (γ' (r : AddCircle p)).property
  obtain ⟨s, hs, t, ht, heq⟩ :=
    jordan_crossing_inter h12 h23 h34 h41 γ' hα'c hβ'c hα'F hβ'F
    (let ⟨r, hr, h⟩ := hα0; ⟨r, hr, hbdry_pt h⟩)
    (let ⟨r, hr, h⟩ := hα1; ⟨r, hr, hbdry_pt h⟩)
    (let ⟨r, hr, h⟩ := hβ0; ⟨r, hr, hbdry_pt h⟩)
    (let ⟨r, hr, h⟩ := hβ1; ⟨r, hr, hbdry_pt h⟩)
  exact ⟨s, hs, t, ht,
    E.symm.injective (hinv_inj (hE_ge1 _ (hαE s hs)) (hE_ge1 _ (hβE t ht)) heq)⟩

/-- Boundary midpoint parametrization on `AddCircle (bdryOrbitLen D e₀)`: the `k`-th edge midpoint
equals `hexCycleAddCircleHomeo he₀ (k + 1 / 2)`. -/
theorem hexMidpoint_eq_hexCycleAddCircleHomeo {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (k : ℕ) :
    hexMidpoint ((bdryNext D)^[k] e₀) =
      (hexCycleAddCircleHomeo he₀ (((k : ℝ) + 1 / 2 : ℝ) :
        AddCircle (bdryOrbitLen D e₀ : ℝ)) : ℂ) := by
  set N := bdryOrbitLen D e₀
  have hNpos : 0 < N := (bdryOrbitLen_spec he₀).1
  have hmul : ∀ (q : ℕ) (x : ℝ), (((q : ℝ) * (N : ℝ) + x : ℝ) : AddCircle (N : ℝ)) =
      (x : AddCircle (N : ℝ)) := by
    intro q x
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm (N : ℝ) x, ← add_assoc,
        QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, ih]
  set r := k % N
  have hr_lt : r < N := Nat.mod_lt k hNpos
  have hdiv : (k : ℝ) = ((k / N : ℕ) : ℝ) * (N : ℝ) + (r : ℝ) := by
    have : k = (k / N) * N + r := by rw [mul_comm]; exact (Nat.div_add_mod k N).symm
    exact_mod_cast this
  have hmod_coe : (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (N : ℝ)) =
      (((r : ℝ) + 1 / 2 : ℝ) : AddCircle (N : ℝ)) := by
    rw [hdiv, add_assoc]
    exact hmul (k / N) ((r : ℝ) + 1 / 2)
  rw [hmod_coe]
  have hr_in : (r : ℝ) + 1 / 2 ∈ Ico 0 (N : ℝ) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) r], by
      have : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr_lt
      linarith⟩
  rw [hexCycleAddCircleHomeo_coe_apply he₀ hr_in,
    hexCycleParam_apply_Ico he₀ hr_lt (by linarith) (by linarith), bdryNext_iterate_mod he₀ k]
  simp only [hexMidpoint_def, Complex.real_smul, add_sub_cancel_left]
  push_cast; ring

/-- Principal angle in `[0, 2π)` of a complex number `w`. -/
def angle02pi (w : ℂ) : ℝ :=
  if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi

theorem angle02pi_def (w : ℂ) :
    angle02pi w = if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi := rfl

theorem angle02pi_mem_Ico (w : ℂ) : angle02pi w ∈ Ico 0 (2 * Real.pi) := by
  unfold angle02pi
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

theorem exp_angle02pi_mul_I {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    Complex.exp ((angle02pi w : ℂ) * I) = w := by
  have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hbase : Complex.exp ((Complex.arg w : ℂ) * I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hn, Complex.ofReal_one, one_mul] at h
    exact h
  unfold angle02pi
  split_ifs
  · exact hbase
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact hbase

theorem angle02pi_pos_of_ne_one {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (hne : w ≠ 1) :
    0 < angle02pi w := by
  have hge := (angle02pi_mem_Ico w).1
  refine lt_of_le_of_ne hge fun h0 ↦ hne ?_
  have hexp := exp_angle02pi_mul_I hw
  rw [← h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hexp
  exact hexp.symm

theorem exp_angle_injOn_Ico : Set.InjOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I))
    (Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have him := congrArg Complex.im hk
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, sub_zero, add_zero,
    add_im, intCast_im, mul_re, intCast_re, re_ofNat, im_ofNat] at him
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have hlt : -2 * Real.pi < (k : ℝ) * (2 * Real.pi) ∧
        (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    have hk_lt : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
      constructor <;> nlinarith
    have hki1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt.1
    have hki2 : k < (1 : ℤ) := by exact_mod_cast hk_lt.2
    omega
  rw [hk0] at him
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact him

/-- Open arc on `sphere 0 1` obtained by rotating `{exp(i t) | t ∈ Ioo a b}` by `ua`. -/
def sphereOpenArc (ua : ℂ) (a b : ℝ) : Set ℂ :=
  (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) '' Ioo a b

/-- Closed arc on `sphere 0 1` obtained by rotating `{exp(i t) | t ∈ Icc a b}` by `ua`. -/
def sphereClosedArc (ua : ℂ) (a b : ℝ) : Set ℂ :=
  (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) '' Icc a b

@[simp] theorem sphereOpenArc_def (ua : ℂ) (a b : ℝ) :
    sphereOpenArc ua a b = (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) '' Ioo a b := rfl

@[simp] theorem sphereClosedArc_def (ua : ℂ) (a b : ℝ) :
    sphereClosedArc ua a b = (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) '' Icc a b := rfl

/-- Given `ua ≠ ub` on `sphere 0 1` and a partition `A ∪ B = sphere 0 1`, `A ∩ B = {ua, ub}`
into two arcs with `A \ {ua, ub}` and `B \ {ua, ub}` connected and `uc ∈ B \ {ua, ub}`, `A` is
precisely the closed circular arc between `ua` and `ub` NOT containing `uc`. -/
theorem sphere_arc_of_connected_split {ua ub uc : ℂ}
    (hua : ua ∈ sphere (0 : ℂ) 1) (hub : ub ∈ sphere (0 : ℂ) 1)
    (huc : uc ∈ sphere (0 : ℂ) 1) (hab : ua ≠ ub) {A B : Set ℂ}
    (hAB_union : A ∪ B = sphere (0 : ℂ) 1) (hAB_inter : A ∩ B = {ua, ub})
    (hA_conn : IsPreconnected (A \ {ua, ub})) (hB_conn : IsPreconnected (B \ {ua, ub}))
    (hucB : uc ∈ B \ {ua, ub}) :
    let β := angle02pi (ub / ua)
    let γ := angle02pi (uc / ua)
    (β < γ → A = sphereClosedArc ua 0 β) ∧
      (γ < β → A = sphereClosedArc ua β (2 * Real.pi)) := by
  have hua_norm : ‖ua‖ = 1 := mem_sphere_zero_iff_norm.mp hua
  have hua_ne : ua ≠ 0 := fun h ↦ by simp [h] at hua_norm
  have hub_div : ub / ua ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hub, hua_norm, div_one]
  have huc_div : uc / ua ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp huc, hua_norm, div_one]
  have hub_ne1 : ub / ua ≠ 1 := fun h ↦ hab ((div_eq_one_iff_eq hua_ne).mp h).symm
  have huc_ne_ua : uc ≠ ua := fun h ↦ hucB.2 (by simp [h])
  have huc_ne1 : uc / ua ≠ 1 := fun h ↦ huc_ne_ua ((div_eq_one_iff_eq hua_ne).mp h)
  set β := angle02pi (ub / ua)
  set γ := angle02pi (uc / ua)
  have hβ_eq : ua * Complex.exp ((β : ℂ) * I) = ub := by
    rw [exp_angle02pi_mul_I hub_div, mul_div_cancel₀ _ hua_ne]
  have hβ_pos : 0 < β := angle02pi_pos_of_ne_one hub_div hub_ne1
  have hβ_lt : β < 2 * Real.pi := (angle02pi_mem_Ico _).2
  have hγ_pos : 0 < γ := angle02pi_pos_of_ne_one huc_div huc_ne1
  have hγ_lt : γ < 2 * Real.pi := (angle02pi_mem_Ico _).2
  let U₁ := sphereOpenArc ua 0 β
  let U₂ := sphereOpenArc ua β (2 * Real.pi)
  let C₁ := sphereClosedArc ua 0 β
  let C₂ := sphereClosedArc ua β (2 * Real.pi)
  have hf_cont : Continuous (fun t : ℝ ↦ ua * Complex.exp ((t : ℂ) * I)) := by fun_prop
  have hC₁_closed : IsClosed C₁ := (isCompact_Icc.image hf_cont).isClosed
  have hC₂_closed : IsClosed C₂ := (isCompact_Icc.image hf_cont).isClosed
  have hU₁_sub : U₁ ⊆ sphere (0 : ℂ) 1 \ {ua, ub} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, hua_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
    · rintro (h | h)
      · have h1 : Complex.exp ((t : ℂ) * I) = Complex.exp (((0 : ℝ) : ℂ) * I) := by
          simpa [Complex.exp_zero] using mul_left_cancel₀ hua_ne (h.trans (mul_one ua).symm)
        have := exp_angle_injOn_Ico ⟨ht.1.le, lt_trans ht.2 hβ_lt⟩
          ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩ h1
        linarith [ht.1]
      · have h1 : Complex.exp ((t : ℂ) * I) = Complex.exp ((β : ℂ) * I) :=
          mul_left_cancel₀ hua_ne (h.trans hβ_eq.symm)
        have := exp_angle_injOn_Ico ⟨ht.1.le, lt_trans ht.2 hβ_lt⟩ ⟨hβ_pos.le, hβ_lt⟩ h1
        linarith [ht.2]
  have hU₂_sub : U₂ ⊆ sphere (0 : ℂ) 1 \ {ua, ub} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, hua_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
    · rintro (h | h)
      · have h1 : Complex.exp ((t : ℂ) * I) = Complex.exp (((0 : ℝ) : ℂ) * I) := by
          simpa [Complex.exp_zero] using mul_left_cancel₀ hua_ne (h.trans (mul_one ua).symm)
        have := exp_angle_injOn_Ico ⟨(lt_trans hβ_pos ht.1).le, ht.2⟩
          ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩ h1
        linarith [ht.1]
      · have h1 : Complex.exp ((t : ℂ) * I) = Complex.exp ((β : ℂ) * I) :=
          mul_left_cancel₀ hua_ne (h.trans hβ_eq.symm)
        have := exp_angle_injOn_Ico ⟨(lt_trans hβ_pos ht.1).le, ht.2⟩
          ⟨hβ_pos.le, hβ_lt⟩ h1
        linarith [ht.1]
  have hU_union : sphere (0 : ℂ) 1 \ {ua, ub} = U₁ ∪ U₂ := by
    ext w
    constructor
    · rintro ⟨hw, hne⟩
      have hw_div : w / ua ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.mp hw, hua_norm, div_one]
      have hw_ne1 : w / ua ≠ 1 := fun h ↦ hne (Or.inl ((div_eq_one_iff_eq hua_ne).mp h))
      set t := angle02pi (w / ua)
      have ht_pos : 0 < t := angle02pi_pos_of_ne_one hw_div hw_ne1
      have ht_lt : t < 2 * Real.pi := (angle02pi_mem_Ico _).2
      have hweq : ua * Complex.exp ((t : ℂ) * I) = w := by
        rw [exp_angle02pi_mul_I hw_div, mul_div_cancel₀ _ hua_ne]
      have ht_neβ : t ≠ β := fun h ↦ by
        apply hne; right
        rw [← hweq, h, hβ_eq]; rfl
      rcases lt_or_gt_of_ne ht_neβ with hlt | hgt
      · exact Or.inl ⟨t, ⟨ht_pos, hlt⟩, hweq⟩
      · exact Or.inr ⟨t, ⟨hgt, ht_lt⟩, hweq⟩
    · rintro (h | h)
      · exact hU₁_sub h
      · exact hU₂_sub h
  have hC_disj : U₁ ∩ C₂ = ∅ ∧ U₂ ∩ C₁ = ∅ := by
    constructor
    · ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h1 := mul_left_cancel₀ hua_ne heq
      rcases lt_or_eq_of_le ht₂.2 with hlt | rfl
      · have := exp_angle_injOn_Ico ⟨ht₁.1.le, lt_trans ht₁.2 hβ_lt⟩
          ⟨le_trans hβ_pos.le ht₂.1, hlt⟩ h1.symm
        linarith [ht₁.2, ht₂.1]
      · have h0 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) =
            Complex.exp (((0 : ℝ) : ℂ) * I) := by
          push_cast; rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
        have := exp_angle_injOn_Ico ⟨ht₁.1.le, lt_trans ht₁.2 hβ_lt⟩
          ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩ (h1.symm.trans h0)
        linarith [ht₁.1]
    · ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h1 := mul_left_cancel₀ hua_ne heq
      have := exp_angle_injOn_Ico ⟨(lt_trans hβ_pos ht₁.1).le, ht₁.2⟩
        ⟨ht₂.1, lt_of_le_of_lt ht₂.2 hβ_lt⟩ h1.symm
      linarith [ht₁.1, ht₂.2]
  have hC₁_eq : C₁ = U₁ ∪ {ua, ub} := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · right; left; simp
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · right; right; exact hβ_eq
        · left; exact ⟨t, ⟨h1, h2⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, hβ_pos.le⟩, by simp⟩
      · exact ⟨β, ⟨hβ_pos.le, le_rfl⟩, hβ_eq⟩
  have hC₂_eq : C₂ = U₂ ∪ {ua, ub} := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · right; right; exact hβ_eq
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · right; left; push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]
        · left; exact ⟨t, ⟨h1, h2⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      · exact ⟨2 * Real.pi, ⟨hβ_lt.le, le_rfl⟩,
          by push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]⟩
      · exact ⟨β, ⟨le_rfl, hβ_lt.le⟩, hβ_eq⟩
  have hAB_sdiff : (A \ {ua, ub}) ∪ (B \ {ua, ub}) = U₁ ∪ U₂ := by
    rw [← union_sdiff_distrib, hAB_union, hU_union]
  have hAB_end : {ua, ub} ⊆ A := fun w hw ↦ (hAB_inter ▸ hw).1
  have hU₁_ne : U₁.Nonempty := ⟨ua * Complex.exp (((β / 2 : ℝ) : ℂ) * I), β / 2,
    ⟨by linarith, by linarith⟩, rfl⟩
  have hU₂_ne : U₂.Nonempty := ⟨ua * Complex.exp ((((β + 2 * Real.pi) / 2 : ℝ) : ℂ) * I),
    (β + 2 * Real.pi) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hpart :
      ∀ S : Set ℂ, IsPreconnected S → S ⊆ U₁ ∪ U₂ → S ⊆ U₁ ∨ S ⊆ U₂ := by
    intro S hS hSub
    have hdisj_S : S ∩ (C₁ ∩ C₂) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      rcases hSub hw.1 with h1 | h2
      · exact Set.notMem_empty w (hC_disj.1 ▸ ⟨h1, hw.2.2⟩)
      · exact Set.notMem_empty w (hC_disj.2 ▸ ⟨h2, hw.2.1⟩)
    have hcov_S : S ⊆ C₁ ∪ C₂ := hSub.trans (union_subset_union
      (fun _ h ↦ hC₁_eq.symm ▸ Or.inl h) (fun _ h ↦ hC₂_eq.symm ▸ Or.inl h))
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hS) C₁ C₂ hC₁_closed hC₂_closed
        hcov_S hdisj_S with h1 | h2
    · left; intro w hw
      rcases hSub hw with h | h
      · exact h
      · exact False.elim (Set.notMem_empty w (hC_disj.2 ▸ ⟨h, h1 hw⟩))
    · right; intro w hw
      rcases hSub hw with h | h
      · exact False.elim (Set.notMem_empty w (hC_disj.1 ▸ ⟨h, h2 hw⟩))
      · exact h
  have hB_sub : B \ {ua, ub} ⊆ U₁ ∨ B \ {ua, ub} ⊆ U₂ :=
    hpart _ hB_conn (hAB_sdiff ▸ subset_union_right)
  have hA_sub : A \ {ua, ub} ⊆ U₁ ∨ A \ {ua, ub} ⊆ U₂ :=
    hpart _ hA_conn (hAB_sdiff ▸ subset_union_left)
  have huc_eq : ua * Complex.exp ((γ : ℂ) * I) = uc := by
    rw [exp_angle02pi_mul_I huc_div, mul_div_cancel₀ _ hua_ne]
  constructor
  · intro hβγ
    have huc2 : uc ∈ U₂ := ⟨γ, ⟨hβγ, hγ_lt⟩, huc_eq⟩
    have hB2 : B \ {ua, ub} ⊆ U₂ := by
      rcases hB_sub with h1 | h2
      · exact False.elim (Set.notMem_empty uc
          (hC_disj.1 ▸ ⟨h1 hucB, hC₂_eq.symm ▸ Or.inl huc2⟩))
      · exact h2
    have hA1 : A \ {ua, ub} ⊆ U₁ := by
      rcases hA_sub with h1 | h2
      · exact h1
      · obtain ⟨w, hw1⟩ := hU₁_ne
        have hwAB : w ∈ (A \ {ua, ub}) ∪ (B \ {ua, ub}) := hAB_sdiff.symm ▸ Or.inl hw1
        rcases hwAB with hwA | hwB
        · exact False.elim (Set.notMem_empty w
            (hC_disj.1 ▸ ⟨hw1, hC₂_eq.symm ▸ Or.inl (h2 hwA)⟩))
        · exact False.elim (Set.notMem_empty w
            (hC_disj.1 ▸ ⟨hw1, hC₂_eq.symm ▸ Or.inl (hB2 hwB)⟩))
    have hA_eq : A \ {ua, ub} = U₁ := by
      refine Subset.antisymm hA1 fun w hw1 ↦ ?_
      rcases (hAB_sdiff.symm ▸ Or.inl hw1 : w ∈ (A \ {ua, ub}) ∪ (B \ {ua, ub})) with hA | hB
      · exact hA
      · exact False.elim (Set.notMem_empty w
          (hC_disj.1 ▸ ⟨hw1, hC₂_eq.symm ▸ Or.inl (hB2 hB)⟩))
    change A = C₁
    rw [hC₁_eq, ← hA_eq, sdiff_union_of_subset hAB_end]
  · intro hγβ
    have huc1 : uc ∈ U₁ := ⟨γ, ⟨hγ_pos, hγβ⟩, huc_eq⟩
    have hB1 : B \ {ua, ub} ⊆ U₁ := by
      rcases hB_sub with h1 | h2
      · exact h1
      · exact False.elim (Set.notMem_empty uc
          (hC_disj.2 ▸ ⟨h2 hucB, hC₁_eq.symm ▸ Or.inl huc1⟩))
    have hA2 : A \ {ua, ub} ⊆ U₂ := by
      rcases hA_sub with h1 | h2
      · obtain ⟨w, hw2⟩ := hU₂_ne
        have hwAB : w ∈ (A \ {ua, ub}) ∪ (B \ {ua, ub}) := hAB_sdiff.symm ▸ Or.inr hw2
        rcases hwAB with hwA | hwB
        · exact False.elim (Set.notMem_empty w
            (hC_disj.2 ▸ ⟨hw2, hC₁_eq.symm ▸ Or.inl (h1 hwA)⟩))
        · exact False.elim (Set.notMem_empty w
            (hC_disj.2 ▸ ⟨hw2, hC₁_eq.symm ▸ Or.inl (hB1 hwB)⟩))
      · exact h2
    have hA_eq : A \ {ua, ub} = U₂ := by
      refine Subset.antisymm hA2 fun w hw2 ↦ ?_
      rcases (hAB_sdiff.symm ▸ Or.inr hw2 : w ∈ (A \ {ua, ub}) ∪ (B \ {ua, ub})) with hA | hB
      · exact hA
      · exact False.elim (Set.notMem_empty w
          (hC_disj.2 ▸ ⟨hw2, hC₁_eq.symm ▸ Or.inl (hB1 hB)⟩))
    change A = C₂
    rw [hC₂_eq, ← hA_eq, sdiff_union_of_subset hAB_end]

end ExteriorAndCircle

end ProbabilityTheory
