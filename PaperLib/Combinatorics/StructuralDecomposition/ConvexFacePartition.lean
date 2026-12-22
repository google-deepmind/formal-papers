module

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexPolygonGeometry

import PaperLib.Topology.Path.Arc
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Convex Face-Partition Covering Theorem

Derives pairwise interior disjointness, vertex and open-edge interior avoidance, and full
covering of the outer strictly convex polygon from directed edge-incidence counts in a
straight-line planar drawing, via local constancy of the covering multiplicity along generic
two-segment polygonal paths.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set Topology

section FacePartition

variable {V : Type*}


/-- A finite union of closed affine lines in `ℂ` has empty interior, so every nonempty open set
contains a point avoiding all lines in a finite family of nonzero-direction lines. -/
private lemma exists_mem_open_notMem_lines {U : Set ℂ} (hUopen : IsOpen U) (hUne : U.Nonempty)
    {ι : Type*} [Finite ι] (p₀ d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    ∃ z ∈ U, ∀ i : ι, cross2D (d i) (z - p₀ i) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀
  -- Look at the horizontal line z₀ + t • 1 for t ∈ (-r/2, r/2) if needed, or better:
  -- pick direction w not parallel to any d i; along t ↦ z₀ + t • w each line meets ≤ 1 t
  obtain ⟨θ, _, hθ⟩ := exists_angle_in_Ioo_cross2D_ne_zero (a := 0) (b := 1) zero_lt_one
    (Finset.univ.image d)
  let w : ℂ := Complex.exp (θ * I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hwd : ∀ i : ι, cross2D (d i) w ≠ 0 := fun i ↦ by
    rw [cross2D_skew]
    exact neg_ne_zero.mpr (hθ (d i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hd i))
  -- For each i, cross2D (d i) (z₀ + t • w - p₀ i) = 0 has a unique real solution t_i
  let bad : Finset ℝ := Finset.univ.image fun i : ι ↦
    -cross2D (d i) (z₀ - p₀ i) / cross2D (d i) w
  obtain ⟨t, htIoo, htnot⟩ := ((Set.Ioo_infinite (show -(r / 2) < r / 2 by linarith)).sdiff
    bad.finite_toSet).nonempty
  refine ⟨z₀ + t • w, hrball ?_, fun i hzero ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
      Real.norm_eq_abs]
    rw [abs_lt]
    exact ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
  · have hlin : cross2D (d i) (z₀ - p₀ i) + t * cross2D (d i) w = 0 := by
      have : z₀ + t • w - p₀ i = (z₀ - p₀ i) + t • w := by abel
      rw [this, cross2D_add_right, cross2D_smul_right] at hzero
      exact hzero
    have ht_eq : t = -cross2D (d i) (z₀ - p₀ i) / cross2D (d i) w := by
      field_simp [hwd i]
      linarith
    exact htnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ht_eq.symm⟩))

/-- Auxiliary local-constancy lemma on `[0, 1]`: if `g : ℝ → ℕ` is locally constant off a finite
set `T ⊆ (0, 1)` and has a common punctured-neighborhood value at each `t ∈ T`, then `g 0 = g 1`. -/
private lemma eq_of_locallyConstant_punctured {g : ℝ → ℕ} {T : Set ℝ} (hTfin : T.Finite)
    (h0 : (0 : ℝ) ∉ T) (h1 : (1 : ℝ) ∉ T)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ T → ∃ δ > 0, ∀ s, |s - t| < δ → g s = g t)
    (hpunct : ∀ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 →
      ∃ c : ℕ, ∃ δ > 0, ∀ s, 0 < |s - t| → |s - t| < δ → g s = c) :
    g 0 = g 1 := by
  classical
  let gtilde : ℝ → ℕ := fun t ↦
    if h : t ∈ T ∧ t ∈ Set.Icc (0 : ℝ) 1 then (hpunct t h.1 h.2).choose else g t
  have hgtilde_loc : IsLocallyConstant (fun x : Set.Icc (0 : ℝ) 1 ↦ gtilde x.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨t, ht⟩
    by_cases htT : t ∈ T
    · have hspec := (hpunct t htT ht).choose_spec
      obtain ⟨δ, hδpos, hδ⟩ := hspec
      have hfin_other : (T \ {t}).Finite := hTfin.subset Set.sdiff_subset
      have hball_eq : {s : ℝ | |s - t| < δ} = Metric.ball t δ := by
        ext s; simp [Metric.mem_ball, Real.dist_eq]
      have hopen_nhds : {s : ℝ | |s - t| < δ} \ (T \ {t}) ∈ 𝓝 t := by
        rw [hball_eq, Set.sdiff_eq]
        exact Filter.inter_mem (Metric.ball_mem_nhds t hδpos)
          ((hfin_other.isClosed.isOpen_compl).mem_nhds (fun h ↦ h.2 rfl))
      filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hopen_nhds] with
        ⟨s, hs⟩ hmem
      rcases eq_or_ne s t with rfl | hne
      · rfl
      · have hsnotT : s ∉ T := fun hsT ↦ hmem.2 ⟨hsT, hne⟩
        have hgt_s : gtilde s = g s := by
          dsimp only [gtilde]; rw [dite_eq_right_iff]; intro h; exact (hsnotT h.1).elim
        have hgt_t : gtilde t = (hpunct t htT ht).choose := by
          simp only [gtilde, htT, ht, and_self, ↓reduceDIte]
        rw [hgt_s, hgt_t]
        exact hδ s (abs_pos.mpr (sub_ne_zero.mpr hne)) hmem.1
    · obtain ⟨δ, hδpos, hδ⟩ := hloc t ht htT
      have hball_eq : {s : ℝ | |s - t| < δ} = Metric.ball t δ := by
        ext s; simp [Metric.mem_ball, Real.dist_eq]
      have hopen_nhds : {s : ℝ | |s - t| < δ} \ T ∈ 𝓝 t := by
        rw [hball_eq, Set.sdiff_eq]
        exact Filter.inter_mem (Metric.ball_mem_nhds t hδpos)
          ((hTfin.isClosed.isOpen_compl).mem_nhds htT)
      filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hopen_nhds] with
        ⟨s, hs⟩ hmem
      have hgt_s : gtilde s = g s := by
        dsimp only [gtilde]; rw [dite_eq_right_iff]; intro h; exact (hmem.2 h.1).elim
      have hgt_t : gtilde t = g t := by
        dsimp only [gtilde]; rw [dite_eq_right_iff]; intro h; exact (htT h.1).elim
      rw [hgt_s, hgt_t]
      exact hδ s hmem.1
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have heq : gtilde 0 = gtilde 1 :=
    hgtilde_loc.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩
  have hg0 : gtilde 0 = g 0 := by simp [gtilde, h0]
  have hg1 : gtilde 1 = g 1 := by simp [gtilde, h1]
  linarith [heq, hg0, hg1]

private lemma seg_image_Ioo (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, by ring, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have ht1 : t ≤ 1 := by linarith
    refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht.le, ht1⟩⟩, ⟨ht, by change t < 1; linarith⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hs' : s = 1 - t := by linarith
    rw [hs']

private lemma seg_range (a b : ℂ) : Set.range (_root_.Path.segment a b) = segment ℝ a b := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.property.2, t.property.1, by ring, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have ht1 : t ≤ 1 := by linarith
    refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht, ht1⟩⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hs' : s = 1 - t := by linarith
    rw [hs']

private lemma polyClosed_subset_convex {ν : V → ℂ} {L : List V} (hL : IsStrictConvexPoly ν L)
    {S : Set ℂ} (hSconv : Convex ℝ S) (hSverts : ∀ v ∈ L, ν v ∈ S) :
    polyClosed ν L ⊆ S := by
  intro p hp
  have hlen := hL.1
  let v0 : ℂ := ν (L[0]'(by omega))
  by_cases hp0 : p = v0
  · rw [hp0]; exact hSverts _ (List.getElem_mem _)
  · let v1 : ℂ := ν (L[1]'(by omega))
    let vlast : ℂ := ν (L[L.length - 1]'(by omega))
    have hs1 : 0 ≤ cross2D (v1 - v0) (p - v0) := by
      have hcr := hp ⟨0, by omega⟩
      have hmod01 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hL1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by
        simp only [hmod01]
      rw [hL1] at hcr; exact hcr
    have hslast : cross2D (vlast - v0) (p - v0) ≤ 0 := by
      have hcr := hp ⟨L.length - 1, by omega⟩
      have hmod : (L.length - 1 + 1) % L.length = 0 := by
        rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      have hL0 : L[(L.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          L[0]'(by omega) := by congr 1
      rw [hL0] at hcr
      have hrew : cross2D (v0 - vlast) (p - vlast) = -cross2D (vlast - v0) (p - v0) := by
        have h1 : p - vlast = (p - v0) + (v0 - vlast) := by abel
        rw [h1, cross2D_add_right, cross2D_self, add_zero,
          show v0 - vlast = -(vlast - v0) by abel, cross2D_neg_left]
      linarith
    have hex_k : ∃ (k : ℕ) (hk : k + 1 < L.length), 1 ≤ k ∧
        0 ≤ cross2D (ν (L[k]'(by omega)) - v0) (p - v0) ∧
        cross2D (ν (L[k + 1]'hk) - v0) (p - v0) ≤ 0 := by
      let A : Finset ℕ := (Finset.Icc 1 (L.length - 2)).filter fun k ↦
        ∃ hk : k < L.length, 0 ≤ cross2D (ν (L[k]'hk) - v0) (p - v0)
      have h1A : 1 ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, by omega⟩, by omega, hs1⟩
      let k := A.max' ⟨1, h1A⟩
      have hkA : k ∈ A := Finset.max'_mem A ⟨1, h1A⟩
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hkA
      refine ⟨k, by omega, hkA.1.1, hkA.2.choose_spec, ?_⟩
      by_cases hlast : k = L.length - 2
      · have heq : L[k + 1]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
        rwa [heq]
      · by_contra hgt
        push Not at hgt
        have hk1A : k + 1 ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by omega, hgt.le⟩
        have := Finset.le_max' A (k + 1) hk1A
        omega
    rcases hex_k with ⟨k, hk2, hk1, hck, hck1⟩
    let vk : ℂ := ν (L[k]'(by omega))
    let vk1 : ℂ := ν (L[k + 1]'hk2)
    have hpos_det : 0 < cross2D (vk - v0) (vk1 - v0) := by
      have hcr := hL.2.2 ⟨k, by omega⟩ ⟨0, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by change (0 : ℕ) ≠ (k + 1) % L.length; rw [Nat.mod_eq_of_lt hk2]; omega)
      have hmod : (k + 1) % L.length = k + 1 := Nat.mod_eq_of_lt hk2
      have hL1 : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k + 1]'hk2 := by
        congr 1
      rw [hL1] at hcr
      have hrew : cross2D (vk1 - vk) (v0 - vk) = cross2D (vk - v0) (vk1 - v0) := by
        simp only [cross2D_def]; simp; ring
      linarith
    have hneg_ck1 : 0 ≤ cross2D (p - v0) (vk1 - v0) := by
      rw [cross2D_skew]; linarith
    obtain ⟨α, β, hα, hβ, hpcomb⟩ :=
      exists_nonneg_comb_of_cross2D_nonneg hpos_det hck hneg_ck1
    have hαβ : α + β ≤ 1 := by
      have hcr := hp ⟨k, by omega⟩
      have hmod : (k + 1) % L.length = k + 1 := Nat.mod_eq_of_lt hk2
      have hL1 : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k + 1]'hk2 := by
        congr 1
      rw [hL1] at hcr
      set a := vk - v0
      set b := vk1 - v0
      have hsub : p - vk = (α - 1) • a + β • b := by
        have : p = v0 + (α • a + β • b) := by rw [← hpcomb]; abel
        rw [this, sub_smul, one_smul]; dsimp only [a]; abel
      have hdiff : vk1 - vk = b - a := by dsimp only [a, b]; abel
      change 0 ≤ cross2D (vk1 - vk) (p - vk) at hcr
      rw [hsub, hdiff] at hcr
      have hcalc : ∀ x y : ℂ, cross2D (y - x) ((α - 1) • x + β • y) =
          (1 - α - β) * cross2D x y := fun x y ↦ by
        rw [cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
          cross2D_sub_left, cross2D_sub_left, cross2D_self, cross2D_self,
          sub_zero, zero_sub, cross2D_skew y x]
        ring
      rw [hcalc a b] at hcr
      have h1ab : 0 ≤ 1 - α - β := nonneg_of_mul_nonneg_left hcr hpos_det
      linarith
    have hv0 : v0 ∈ S := hSverts _ (List.getElem_mem _)
    have hvk : vk ∈ S := hSverts _ (List.getElem_mem _)
    have hvk1 : vk1 ∈ S := hSverts _ (List.getElem_mem _)
    by_cases hab0 : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      subst hα0; subst hβ0
      simp only [zero_smul, add_zero, sub_eq_zero] at hpcomb
      rw [hpcomb]; exact hv0
    · have habpos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hab0)
      let q : ℂ := (α / (α + β)) • vk + (β / (α + β)) • vk1
      have hqS : q ∈ S := hSconv hvk hvk1 (div_nonneg hα habpos.le) (div_nonneg hβ habpos.le)
        (by rw [← add_div, div_self hab0])
      have hp_eq : p = (1 - (α + β)) • v0 + (α + β) • q := by
        have : p = v0 + (α • (vk - v0) + β • (vk1 - v0)) := by rw [← hpcomb]; abel
        rw [this]
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab0, mul_div_cancel₀ _ hab0,
          sub_smul, one_smul, add_smul, smul_sub, smul_sub]
        abel
      rw [hp_eq]
      exact hSconv hv0 hqS (by linarith) habpos.le (by ring)

private lemma exists_base_count_one [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} [∀ p : ℂ, DecidablePred (fun F : List V ↦ p ∈ polyOpen ν F)]
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {outer : List V} (houter_c : G.IsCycleList outer) (houter_p : IsStrictConvexPoly ν outer)
    {faces : Finset (List V)}
    (hfaces_c : ∀ F ∈ faces, G.IsCycleList F)
    (hfaces_p : ∀ F ∈ faces, IsStrictConvexPoly ν F)
    (hsub_outer : ∀ F ∈ faces, polyClosed ν F ⊆ polyClosed ν outer)
    (hinc_outer : ∀ u v : V, hasDirEdge outer u v →
      (∃! F, F ∈ faces ∧ hasDirEdge F u v) ∧ (∀ F ∈ faces, ¬ hasDirEdge F v u)) :
    let E_all : Set ℂ := (⋃ v : V, {ν v}) ∪
      (⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v))
    let N : ℂ → ℕ := fun p ↦ (faces.filter (fun F ↦ p ∈ polyOpen ν F)).card
    ∃ p0' ∈ polyOpen ν outer, p0' ∉ E_all ∧ N p0' = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro E_all N
  have hlen_o := houter_p.1
  let u₀ : V := outer[0]'(by omega)
  let v₀ : V := outer[1]'(by omega)
  have hedge0 : hasDirEdge outer u₀ v₀ :=
    ⟨0, by omega, rfl, by simp [v₀, Nat.mod_eq_of_lt (show 1 < outer.length by omega)]⟩
  have hadj0 : G.Adj u₀ v₀ := by
    rcases hedge0 with ⟨i, hi, hu, hv⟩
    have h := (isCycleList_iff.mp houter_c).2.2 ⟨i, hi⟩
    rwa [hu, hv] at h
  obtain ⟨⟨F₀, ⟨hF₀_mem, hF₀_dir⟩, hF₀_uniq⟩, hno_rev⟩ := hinc_outer u₀ v₀ hedge0
  let m₀ : ℂ := ((1 / 2 : ℝ) • ν u₀) + ((1 / 2 : ℝ) • ν v₀)
  have hm₀_open : m₀ ∈ openSegment ℝ (ν u₀) (ν v₀) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  let dir₀ : ℂ := I * (ν v₀ - ν u₀)
  have hdir₀_cross : 0 < cross2D (ν v₀ - ν u₀) dir₀ := by
    have hne : ν v₀ - ν u₀ ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hadj0.ne.symm)
    dsimp only [dir₀]
    simp only [cross2D_def]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    have : 0 < Complex.normSq (ν v₀ - ν u₀) := Complex.normSq_pos.mpr hne
    rw [Complex.normSq_apply] at this
    linarith
  -- m₀ is not any vertex and not on any other edge s(a, b) ≠ s(u₀, v₀)
  have hm₀_not_vert : ∀ w : V, m₀ ≠ ν w := fun w h ↦
    hD.vertex_notMem_image_Ioo hadj0 w (by rw [seg_image_Ioo, ← h]; exact hm₀_open)
  have hm₀_not_other_edge : ∀ a b : V, G.Adj a b → s(a, b) ≠ s(u₀, v₀) →
      m₀ ∉ segment ℝ (ν a) (ν b) := by
    intro a b hab hne hmem
    have hm_ioo : m₀ ∈ _root_.Path.segment (ν u₀) (ν v₀) '' Set.Ioo (0 : unitInterval) 1 := by
      rw [seg_image_Ioo]; exact hm₀_open
    rw [← seg_range] at hmem
    rcases hmem with ⟨t, ht⟩
    by_cases ht0 : t = 0
    · subst ht0; rw [_root_.Path.source] at ht; exact hm₀_not_vert a ht.symm
    · by_cases ht1 : t = 1
      · subst ht1; rw [_root_.Path.target] at ht; exact hm₀_not_vert b ht.symm
      · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
        exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hab hadj0 hne)
          ⟨t, htioo, ht⟩ hm_ioo
  -- For every F ∈ faces with F ≠ F₀, m₀ ∉ polyClosed ν F!
  have hm₀_not_other_face : ∀ F ∈ faces, F ≠ F₀ → m₀ ∉ polyClosed ν F := by
    intro F hF hne hmem
    have hnotopen : m₀ ∉ polyOpen ν F := by
      intro hopen
      have hcl : m₀ ∈ polyClosed ν outer := hsub_outer F hF (polyOpen_subset_polyClosed ν F hopen)
      have hsub : polyOpen ν F ⊆ polyClosed ν outer :=
        (polyOpen_subset_polyClosed ν F).trans (hsub_outer F hF)
      -- m₀ is on boundary edge 0 of outer, so cross2D with edge 0 is 0; moving slightly along
      -- -dir₀ leaves polyClosed ν outer, contradicting polyOpen ν F is open!
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyOpen ν F) m₀ hopen
      have hne_d : dir₀ ≠ 0 := by
        intro h0; rw [h0, cross2D_zero_right] at hdir₀_cross; exact lt_irrefl 0 hdir₀_cross
      let q : ℂ := m₀ - (δ / (2 * ‖dir₀‖)) • dir₀
      have hqF : q ∈ polyOpen ν F := hball (by
        rw [Metric.mem_ball, dist_eq_norm]
        have : q - m₀ = (-(δ / (2 * ‖dir₀‖))) • dir₀ := by dsimp only [q]; rw [neg_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos hδpos (mul_pos two_pos (norm_pos_iff.mpr hne_d)))]
        have hdn : 0 < ‖dir₀‖ := norm_pos_iff.mpr hne_d
        rw [show δ / (2 * ‖dir₀‖) * ‖dir₀‖ = δ / 2 by field_simp [hdn.ne']]
        linarith)
      have hqout := hsub hqF ⟨0, by omega⟩
      have hmod : (0 + 1) % outer.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hO1 : outer[(0 + 1) % outer.length]'(Nat.mod_lt _ (by omega)) = v₀ := by
        simp [v₀, hmod]
      rw [hO1] at hqout
      have hsub0 : q - ν u₀ = (1 / 2 : ℝ) • (ν v₀ - ν u₀) - (δ / (2 * ‖dir₀‖)) • dir₀ := by
        dsimp only [q, m₀]; rw [smul_sub]
        have : ν u₀ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • ν u₀ := by norm_num
        rw [add_smul] at this
        calc (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ - (δ / (2 * ‖dir₀‖)) • dir₀ - ν u₀
            = (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ - (δ / (2 * ‖dir₀‖)) • dir₀ -
                ((1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν u₀) := by rw [← this]
          _ = (1 / 2 : ℝ) • ν v₀ - (1 / 2 : ℝ) • ν u₀ - (δ / (2 * ‖dir₀‖)) • dir₀ := by abel
      rw [hsub0, cross2D_sub_right, cross2D_smul_right, cross2D_self, mul_zero, zero_sub,
        cross2D_smul_right] at hqout
      have hpos : 0 < (δ / (2 * ‖dir₀‖)) * cross2D (ν v₀ - ν u₀) dir₀ :=
        mul_pos (div_pos hδpos (mul_pos two_pos (norm_pos_iff.mpr hne_d))) hdir₀_cross
      linarith
    -- So m₀ ∈ polyClosed ν F \ polyOpen ν F, hence lies on some edge i → i+1 of F
    simp only [mem_polyOpen_iff, not_forall, not_lt] at hnotopen
    rcases hnotopen with ⟨i, hi⟩
    have hzero : cross2D
        (ν (F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by have := (hfaces_p F hF).1; omega))) -
          ν F[i.val])
        (m₀ - ν F[i.val]) = 0 := le_antisymm hi (hmem i)
    have hseg := (hfaces_p F hF).mem_segment_of_cross2D_eq_zero hmem i hzero
    have hadjF := (isCycleList_iff.mp (hfaces_c F hF)).2.2 i
    have hFlen : 3 ≤ F.length := (hfaces_p F hF).1
    have hsame : s(F[i.val], F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by omega))) =
        s(u₀, v₀) := by
      by_contra hne_s
      exact hm₀_not_other_edge _ _ hadjF hne_s hseg
    have hdirF : hasDirEdge F F[i.val]
        (F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by omega))) := ⟨i.val, i.isLt, rfl, rfl⟩
    rcases Sym2.eq_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hdirF
      exact hne (hF₀_uniq F ⟨hF, hdirF⟩)
    · rw [h1, h2] at hdirF
      exact hno_rev F hF hdirF
  -- Open neighborhood of m₀ avoiding all vertices, all other edges, and all other faces,
  -- and where cross2D > 0 for all edges of outer except 0 and all edges of F₀ except u₀ → v₀!
  obtain ⟨i₀, hi₀, hu₀_eq, hv₀_eq⟩ := hF₀_dir
  have hm₀_in_nhds : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      let p := m₀ + t • dir₀
      p ∈ polyOpen ν outer ∧ p ∈ polyOpen ν F₀ ∧
      (∀ F ∈ faces, F ≠ F₀ → p ∉ polyOpen ν F) ∧ p ∉ E_all := by
    have hcont_p : Continuous (fun t : ℝ ↦ m₀ + t • dir₀) := by fun_prop
    have hlim0 : Filter.Tendsto (fun t : ℝ ↦ m₀ + t • dir₀) (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
      have := (hcont_p.continuousAt (x := (0 : ℝ))).tendsto
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpos_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    -- Helper for outer: all edges j ≠ 0 have > 0 at m₀; edge 0 has t * cross2D > 0
    have hout_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), m₀ + t • dir₀ ∈ polyOpen ν outer := by
      have hother : ∀ j : Fin outer.length, j.val ≠ 0 →
          ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            0 < cross2D (ν (outer[(j.val + 1) % outer.length]'(Nat.mod_lt _ (by omega))) -
              ν outer[j.val]) ((m₀ + t • dir₀) - ν outer[j.val]) := by
        intro j hj0
        have hpos_m : 0 < cross2D
            (ν (outer[(j.val + 1) % outer.length]'(Nat.mod_lt _ (by omega))) -
              ν outer[j.val]) (m₀ - ν outer[j.val]) := by
          have hmod01 : (0 + 1) % outer.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hO1 : outer[(0 + 1) % outer.length]'(Nat.mod_lt _ (by omega)) = v₀ := by
            simp only [v₀, hmod01]
          have := houter_p.cross2D_pos_of_mem_openSegment_edge ⟨0, by omega⟩ j
            (fun h ↦ hj0 (congrArg Fin.val h)) (by rw [hO1]; exact hm₀_open)
          exact this
        have hopen : IsOpen {p : ℂ | 0 < cross2D
            (ν (outer[(j.val + 1) % outer.length]'(Nat.mod_lt _ (by omega))) -
              ν outer[j.val]) (p - ν outer[j.val])} :=
          isOpen_lt continuous_const (continuous_cross2D.comp
            (continuous_const.prodMk (continuous_id.sub continuous_const)))
        exact hlim0 (hopen.mem_nhds hpos_m)
      have hall_other : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin outer.length, j.val ≠ 0 →
          0 < cross2D (ν (outer[(j.val + 1) % outer.length]'(Nat.mod_lt _ (by omega))) -
            ν outer[j.val]) ((m₀ + t • dir₀) - ν outer[j.val]) := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj0 : j.val = 0
        · filter_upwards with _ h; exact (h hj0).elim
        · filter_upwards [hother j hj0] with t ht _; exact ht
      filter_upwards [hpos_t, hall_other] with t ht hall j
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]
        have hO1 : outer[(0 + 1) % outer.length]'(Nat.mod_lt _ (by omega)) = v₀ := by
          simp [v₀, Nat.mod_eq_of_lt (show 1 < outer.length by omega)]
        rw [hO1]
        have hsub0 : (m₀ + t • dir₀) - ν u₀ = (1 / 2 : ℝ) • (ν v₀ - ν u₀) + t • dir₀ := by
          dsimp only [m₀]; rw [smul_sub]
          have : ν u₀ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • ν u₀ := by norm_num
          rw [add_smul] at this
          calc (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ + t • dir₀ - ν u₀
              = (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ + t • dir₀ -
                  ((1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν u₀) := by rw [← this]
            _ = (1 / 2 : ℝ) • ν v₀ - (1 / 2 : ℝ) • ν u₀ + t • dir₀ := by abel
        change 0 < cross2D (ν v₀ - ν u₀) ((m₀ + t • dir₀) - ν u₀)
        rw [hsub0, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
          cross2D_self, mul_zero, zero_add]
        exact mul_pos ht hdir₀_cross
      · exact hall j hj0
    -- Helper for F₀: exact same argument!
    have hF₀_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), m₀ + t • dir₀ ∈ polyOpen ν F₀ := by
      have hother : ∀ j : Fin F₀.length, j.val ≠ i₀ →
          ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            0 < cross2D (ν (F₀[(j.val + 1) % F₀.length]'(Nat.mod_lt _ (by
              have := (hfaces_p F₀ hF₀_mem).1; omega))) -
              ν F₀[j.val]) ((m₀ + t • dir₀) - ν F₀[j.val]) := by
        intro j hj0
        have hpos_m : 0 < cross2D
            (ν (F₀[(j.val + 1) % F₀.length]'(Nat.mod_lt _ (by
              have := (hfaces_p F₀ hF₀_mem).1; omega))) -
              ν F₀[j.val]) (m₀ - ν F₀[j.val]) := by
          have := (hfaces_p F₀ hF₀_mem).cross2D_pos_of_mem_openSegment_edge ⟨i₀, hi₀⟩ j
            (fun h ↦ hj0 (congrArg Fin.val h)) (by rw [hu₀_eq, hv₀_eq]; exact hm₀_open)
          exact this
        have hopen : IsOpen {p : ℂ | 0 < cross2D
            (ν (F₀[(j.val + 1) % F₀.length]'(Nat.mod_lt _ (by
              have := (hfaces_p F₀ hF₀_mem).1; omega))) -
              ν F₀[j.val]) (p - ν F₀[j.val])} :=
          isOpen_lt continuous_const (continuous_cross2D.comp
            (continuous_const.prodMk (continuous_id.sub continuous_const)))
        exact hlim0 (hopen.mem_nhds hpos_m)
      have hall_other : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin F₀.length, j.val ≠ i₀ →
          0 < cross2D (ν (F₀[(j.val + 1) % F₀.length]'(Nat.mod_lt _ (by
            have := (hfaces_p F₀ hF₀_mem).1; omega))) -
            ν F₀[j.val]) ((m₀ + t • dir₀) - ν F₀[j.val]) := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj0 : j.val = i₀
        · filter_upwards with _ h; exact (h hj0).elim
        · filter_upwards [hother j hj0] with t ht _; exact ht
      filter_upwards [hpos_t, hall_other] with t ht hall j
      by_cases hj0 : j.val = i₀
      · have hj_eq : j = ⟨i₀, hi₀⟩ := Fin.ext hj0
        rw [hj_eq]
        rw [hu₀_eq, hv₀_eq]
        have hsub0 : (m₀ + t • dir₀) - ν u₀ = (1 / 2 : ℝ) • (ν v₀ - ν u₀) + t • dir₀ := by
          dsimp only [m₀]; rw [smul_sub]
          have : ν u₀ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • ν u₀ := by norm_num
          rw [add_smul] at this
          calc (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ + t • dir₀ - ν u₀
              = (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ + t • dir₀ -
                  ((1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν u₀) := by rw [← this]
            _ = (1 / 2 : ℝ) • ν v₀ - (1 / 2 : ℝ) • ν u₀ + t • dir₀ := by abel
        rw [hsub0, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
          cross2D_self, mul_zero, zero_add]
        exact mul_pos ht hdir₀_cross
      · exact hall j hj0
    -- Avoid all other faces
    have hother_faces_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∀ F ∈ faces, F ≠ F₀ → m₀ + t • dir₀ ∉ polyOpen ν F := by
      rw [Filter.eventually_all_finset]
      intro F hF
      by_cases hne : F ≠ F₀
      · have hopen := (isClosed_polyClosed ν F).isOpen_compl.mem_nhds
          (hm₀_not_other_face F hF hne)
        filter_upwards [hlim0 hopen] with t ht _ hopenF
        exact ht (polyOpen_subset_polyClosed ν F hopenF)
      · filter_upwards with _ h; exact (hne h).elim
    -- Avoid E_all: avoid all vertices, all other edges, and edge s(u₀, v₀) itself (since t > 0)
    have hnot_E_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), m₀ + t • dir₀ ∉ E_all := by
      have hv_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ w : V, m₀ + t • dir₀ ≠ ν w := by
        rw [Filter.eventually_all]
        intro w
        exact hlim0 ((isClosed_singleton.isOpen_compl).mem_nhds (hm₀_not_vert w))
      have he_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ a b : V, G.Adj a b →
          s(a, b) ≠ s(u₀, v₀) → m₀ + t • dir₀ ∉ segment ℝ (ν a) (ν b) := by
        rw [Filter.eventually_all]; intro a
        rw [Filter.eventually_all]; intro b
        by_cases h : G.Adj a b ∧ s(a, b) ≠ s(u₀, v₀)
        · have hcl : IsClosed (segment ℝ (ν a) (ν b)) := by
            rw [← seg_range]
            exact (isCompact_range (_root_.Path.segment (ν a) (ν b)).continuous).isClosed
          filter_upwards [hlim0 (hcl.isOpen_compl.mem_nhds
            (hm₀_not_other_edge a b h.1 h.2))] with t ht _ _; exact ht
        · filter_upwards with _ h1 h2; exact (h ⟨h1, h2⟩).elim
      filter_upwards [hpos_t, hv_ev, he_ev] with t ht hv he hmem
      rcases hmem with hvm | hem
      · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hvm
        rcases hvm with ⟨w, hw⟩; exact hv w hw
      · simp only [Set.mem_iUnion] at hem
        rcases hem with ⟨a, b, hab, hseg⟩
        by_cases hsame : s(a, b) = s(u₀, v₀)
        · have hseg' : m₀ + t • dir₀ ∈ segment ℝ (ν u₀) (ν v₀) := by
            rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hseg
            · rwa [segment_symm]
          rcases hseg' with ⟨r1, r2, _, _, hr12, hr_eq⟩
          have hcr0 : cross2D (ν v₀ - ν u₀) ((m₀ + t • dir₀) - ν u₀) = 0 := by
            have : (m₀ + t • dir₀) - ν u₀ = r2 • (ν v₀ - ν u₀) := by
              have h1 : ν u₀ = (r1 + r2) • ν u₀ := by rw [hr12, one_smul]
              rw [add_smul] at h1
              rw [← hr_eq, smul_sub]
              calc r1 • ν u₀ + r2 • ν v₀ - ν u₀
                  = r1 • ν u₀ + r2 • ν v₀ - (r1 • ν u₀ + r2 • ν u₀) := by rw [← h1]
                _ = r2 • ν v₀ - r2 • ν u₀ := by abel
            rw [this, cross2D_smul_right, cross2D_self, mul_zero]
          have hsub0 : (m₀ + t • dir₀) - ν u₀ = (1 / 2 : ℝ) • (ν v₀ - ν u₀) + t • dir₀ := by
            dsimp only [m₀]; rw [smul_sub]
            have : ν u₀ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • ν u₀ := by norm_num
            rw [add_smul] at this
            calc (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ + t • dir₀ - ν u₀
                = (1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν v₀ + t • dir₀ -
                    ((1 / 2 : ℝ) • ν u₀ + (1 / 2 : ℝ) • ν u₀) := by rw [← this]
              _ = (1 / 2 : ℝ) • ν v₀ - (1 / 2 : ℝ) • ν u₀ + t • dir₀ := by abel
          rw [hsub0, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
            cross2D_self, mul_zero, zero_add] at hcr0
          linarith [mul_pos ht hdir₀_cross]
        · exact he a b hab hsame hseg
    filter_upwards [hout_ev, hF₀_ev, hother_faces_ev, hnot_E_ev] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := hm₀_in_nhds.exists
  refine ⟨m₀ + t • dir₀, ht1, ht4, ?_⟩
  have hfilt : faces.filter (fun F ↦ m₀ + t • dir₀ ∈ polyOpen ν F) = {F₀} := by
    ext F; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hF, hopen⟩
      by_contra hne
      exact ht3 F hF hne hopen
    · rintro rfl; exact ⟨hF₀_mem, ht2⟩
  simp only [N, hfilt, Finset.card_singleton]

private lemma count_eq_along_generic_segment [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} [∀ p : ℂ, DecidablePred (fun F : List V ↦ p ∈ polyOpen ν F)]
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {outer : List V}
    {faces : Finset (List V)}
    (hfaces_c : ∀ F ∈ faces, G.IsCycleList F)
    (hfaces_p : ∀ F ∈ faces, IsStrictConvexPoly ν F)
    (hinc_inner : ∀ u v : V, G.Adj u v → ¬ hasDirEdge outer u v → ¬ hasDirEdge outer v u →
      (∃! F, F ∈ faces ∧ hasDirEdge F u v) ∧ (∃! F, F ∈ faces ∧ hasDirEdge F v u))
    (hbdry_sub_E : ∀ F ∈ faces, polyClosed ν F \ polyOpen ν F ⊆
      (⋃ v : V, {ν v}) ∪ (⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v)))
    {a b : ℂ} (ha_o : a ∈ polyOpen ν outer) (hb_o : b ∈ polyOpen ν outer)
    (haE : a ∉ (⋃ v : V, {ν v}) ∪ (⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v)))
    (hbE : b ∉ (⋃ v : V, {ν v}) ∪ (⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v)))
    (hno_vert : ∀ v : V, cross2D (b - a) (ν v - a) ≠ 0)
    (hno_par : ∀ u v : V, G.Adj u v → cross2D (b - a) (ν v - ν u) ≠ 0) :
    (faces.filter (fun F ↦ a ∈ polyOpen ν F)).card =
      (faces.filter (fun F ↦ b ∈ polyOpen ν F)).card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E_all : Set ℂ := (⋃ v : V, {ν v}) ∪
    (⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v))
  let N : ℂ → ℕ := fun p ↦ (faces.filter (fun F ↦ p ∈ polyOpen ν F)).card
  change N a = N b
  let s : ℝ → ℂ := fun t ↦ (1 - t) • a + t • b
  have hs_cont : Continuous s := by fun_prop
  have hs_in_outer : ∀ t ∈ Set.Icc (0 : ℝ) 1, s t ∈ polyOpen ν outer := fun t ht ↦
    convex_polyOpen ν outer ha_o hb_o (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  -- Crossing set T = {t ∈ [0, 1] | s t ∈ E_all} is finite
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | s t ∈ E_all}
  have hT0 : (0 : ℝ) ∉ T := fun h ↦ by
    have h2 : s 0 ∈ E_all := h.2
    simp only [s, sub_zero, one_smul, zero_smul, add_zero] at h2
    exact haE h2
  have hT1 : (1 : ℝ) ∉ T := fun h ↦ by
    have h2 : s 1 ∈ E_all := h.2
    simp only [s, sub_self, zero_smul, one_smul, zero_add] at h2
    exact hbE h2
  have hs_not_vert : ∀ t : ℝ, ∀ v : V, s t ≠ ν v := fun t v h ↦ by
    have h1 : s t - a = t • (b - a) := by
      dsimp only [s]; rw [sub_smul, one_smul, smul_sub]; abel
    have := hno_vert v
    rw [← h, h1, cross2D_smul_right, cross2D_self, mul_zero] at this
    exact this rfl
  have hTfin : T.Finite := by
    have hsub : T ⊆ ⋃ p : V × V, if h : G.Adj p.1 p.2 then
        {cross2D (ν p.2 - ν p.1) (a - ν p.1) / cross2D (b - a) (ν p.2 - ν p.1)} else ∅ := by
      intro t ⟨_, htE⟩
      rcases htE with hvm | hem
      · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hvm
        rcases hvm with ⟨v, hv⟩
        exact (hs_not_vert t v hv).elim
      · simp only [Set.mem_iUnion] at hem
        rcases hem with ⟨u, v, huv, r1, r2, _, _, hr12, hr_eq⟩
        refine Set.mem_iUnion.mpr ⟨(u, v), ?_⟩
        simp only [huv, ↓reduceDIte, Set.mem_singleton_iff]
        have hcr0 : cross2D (ν v - ν u) (s t - ν u) = 0 := by
          have : s t - ν u = r2 • (ν v - ν u) := by
            have h1 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
            rw [add_smul] at h1
            rw [← hr_eq, smul_sub]
            calc r1 • ν u + r2 • ν v - ν u
                = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h1]
              _ = r2 • ν v - r2 • ν u := by abel
          rw [this, cross2D_smul_right, cross2D_self, mul_zero]
        have hst_sub : s t - ν u = (a - ν u) + t • (b - a) := by
          dsimp only [s]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hst_sub, cross2D_add_right, cross2D_smul_right,
          cross2D_skew (ν v - ν u) (b - a)] at hcr0
        have hpar := hno_par u v huv
        field_simp [hpar]
        linarith
    refine (Set.finite_iUnion fun p : V × V ↦ ?_).subset hsub
    split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  -- Apply punctured local constancy to g = N ∘ s
  have hg01 : N (s 0) = N (s 1) := by
    refine eq_of_locallyConstant_punctured (g := N ∘ s) hTfin hT0 hT1 ?_ ?_
    · -- Off T: s t ∉ E_all, so every face has s t ∈ polyOpen F OR s t ∉ polyClosed F
      intro t ht htT
      have hnotE : s t ∉ E_all := fun hE ↦ htT ⟨ht, hE⟩
      have hface_ev : ∀ F ∈ faces, ∀ᶠ r in 𝓝 t, (s r ∈ polyOpen ν F) ↔ (s t ∈ polyOpen ν F) := by
        intro F hF
        by_cases hopen : s t ∈ polyOpen ν F
        · filter_upwards [hs_cont.continuousAt.preimage_mem_nhds
            ((isOpen_polyOpen ν F).mem_nhds hopen)] with r hr
          exact iff_of_true hr hopen
        · have hnotcl : s t ∉ polyClosed ν F := fun hcl ↦ hnotE (hbdry_sub_E F hF ⟨hcl, hopen⟩)
          filter_upwards [hs_cont.continuousAt.preimage_mem_nhds
            ((isClosed_polyClosed ν F).isOpen_compl.mem_nhds hnotcl)] with r hr
          have : s r ∉ polyOpen ν F := fun ho ↦ hr (polyOpen_subset_polyClosed ν F ho)
          simp [this, hopen]
      have hall : ∀ᶠ r in 𝓝 t, ∀ F ∈ faces, (s r ∈ polyOpen ν F) ↔ (s t ∈ polyOpen ν F) := by
        rw [Filter.eventually_all_finset]; exact hface_ev
      obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hall
      refine ⟨δ, hδpos, fun r hr ↦ ?_⟩
      have hfilt : faces.filter (fun F ↦ s r ∈ polyOpen ν F) =
          faces.filter (fun F ↦ s t ∈ polyOpen ν F) := by
        ext F; simp only [Finset.mem_filter]
        exact and_congr_right fun hF ↦ hball (by simpa [Metric.mem_ball, Real.dist_eq] using hr)
          F hF
      simp only [Function.comp, N, hfilt]
    · -- At t ∈ T: s t lies in open interior of a UNIQUE internal edge s(u, v) of G!
      intro t htT htIcc
      have htE : s t ∈ E_all := htT.2
      rcases htE with hvm | hem
      · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hvm
        rcases hvm with ⟨v, hv⟩; exact (hs_not_vert t v hv).elim
      · simp only [Set.mem_iUnion] at hem
        rcases hem with ⟨u, v, huv, hseg_uv⟩
        -- s t ∈ openSegment ℝ (ν u) (ν v) since s t ≠ ν u, ν v
        have hopen_uv : s t ∈ openSegment ℝ (ν u) (ν v) := by
          rcases hseg_uv with ⟨r1, r2, hr1, hr2, hr12, hreq⟩
          refine ⟨r1, r2, ?_, ?_, hr12, hreq⟩
          · refine lt_of_le_of_ne hr1 fun h0 ↦ ?_
            have hr21 : r2 = 1 := by linarith
            rw [← h0, hr21, zero_smul, one_smul, zero_add] at hreq
            exact hs_not_vert t v hreq.symm
          · refine lt_of_le_of_ne hr2 fun h0 ↦ ?_
            have hr11 : r1 = 1 := by linarith
            rw [← h0, hr11, zero_smul, one_smul, add_zero] at hreq
            exact hs_not_vert t u hreq.symm
        -- Edge s(u, v) is NOT on outer (since s t ∈ polyOpen ν outer!)
        have hnot_out1 : ¬ hasDirEdge outer u v := by
          rintro ⟨i, hi, hu, hv⟩
          have hcr := hs_in_outer t htIcc ⟨i, hi⟩
          have h1 : outer[(i + 1) % outer.length]'(Nat.mod_lt _ (by omega)) = v := hv
          rw [hu, h1] at hcr
          rcases hopen_uv with ⟨r1, r2, _, _, hr12, hreq⟩
          have hsub : s t - ν u = r2 • (ν v - ν u) := by
            have h2 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
            rw [add_smul] at h2; rw [← hreq, smul_sub]
            calc r1 • ν u + r2 • ν v - ν u
                = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h2]
              _ = r2 • ν v - r2 • ν u := by abel
          rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hcr
          exact lt_irrefl 0 hcr
        have hnot_out2 : ¬ hasDirEdge outer v u := by
          rintro ⟨i, hi, hv, hu⟩
          have hcr := hs_in_outer t htIcc ⟨i, hi⟩
          have h1 : outer[(i + 1) % outer.length]'(Nat.mod_lt _ (by omega)) = u := hu
          rw [hv, h1] at hcr
          rcases hopen_uv with ⟨r1, r2, _, _, hr12, hreq⟩
          have hsub : s t - ν v = r1 • (ν u - ν v) := by
            have h2 : ν v = (r1 + r2) • ν v := by rw [hr12, one_smul]
            rw [add_smul] at h2; rw [← hreq, smul_sub]
            calc r1 • ν u + r2 • ν v - ν v
                = r1 • ν u + r2 • ν v - (r1 • ν v + r2 • ν v) := by rw [← h2]
              _ = r1 • ν u - r1 • ν v := by abel
          rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hcr
          exact lt_irrefl 0 hcr
        -- Therefore s(u, v) belongs to UNIQUE F₁ (with u → v) and UNIQUE F₂ (with v → u)
        obtain ⟨⟨F₁, ⟨hF₁_m, hF₁_d⟩, hF₁_u⟩, ⟨F₂, ⟨hF₂_m, hF₂_d⟩, hF₂_u⟩⟩ :=
          hinc_inner u v huv hnot_out1 hnot_out2
        have hF₁₂ : F₁ ≠ F₂ := by
          rintro rfl
          rcases hF₁_d with ⟨i1, hi1, hu1, hv1⟩
          rcases hF₂_d with ⟨i2, hi2, hv2, hu2⟩
          have hlen := (hfaces_p F₁ hF₁_m).1
          have hnd := (hfaces_p F₁ hF₁_m).2.1
          have heq1 : i1 = (i2 + 1) % F₁.length :=
            (List.Nodup.getElem_inj_iff hnd).mp (hu1.trans hu2.symm)
          have heq2 : (i1 + 1) % F₁.length = i2 :=
            (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm)
          have hm1 : (i1 + 1) % F₁.length = if i1 + 1 < F₁.length then i1 + 1 else 0 := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [show i1 + 1 = F₁.length by omega, Nat.mod_self]
          have hm2 : (i2 + 1) % F₁.length = if i2 + 1 < F₁.length then i2 + 1 else 0 := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [show i2 + 1 = F₁.length by omega, Nat.mod_self]
          rw [hm2] at heq1; rw [hm1] at heq2
          split_ifs at heq1 heq2 <;> omega
        -- Every other face F ∉ {F₁, F₂} does not have s t on its boundary!
        have hother_const : ∀ F ∈ faces, F ≠ F₁ → F ≠ F₂ →
            ∀ᶠ r in 𝓝 t, (s r ∈ polyOpen ν F) ↔ (s t ∈ polyOpen ν F) := by
          intro F hF hne1 hne2
          by_cases hopen : s t ∈ polyOpen ν F
          · filter_upwards [hs_cont.continuousAt.preimage_mem_nhds
              ((isOpen_polyOpen ν F).mem_nhds hopen)] with r hr
            exact iff_of_true hr hopen
          · have hnotcl : s t ∉ polyClosed ν F := by
              intro hcl
              simp only [mem_polyOpen_iff, not_forall, not_lt] at hopen
              rcases hopen with ⟨i, hi⟩
              have hzero : cross2D
                  (ν (F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by
                    have := (hfaces_p F hF).1; omega))) - ν F[i.val])
                  (s t - ν F[i.val]) = 0 := le_antisymm hi (hcl i)
              have hsegF := (hfaces_p F hF).mem_segment_of_cross2D_eq_zero hcl i hzero
              have hadjF := (isCycleList_iff.mp (hfaces_c F hF)).2.2 i
              have hFlen : 3 ≤ F.length := (hfaces_p F hF).1
              have hsame : s(F[i.val], F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by omega))) =
                  s(u, v) := by
                by_contra hne_s
                rw [← seg_range] at hsegF
                rcases hsegF with ⟨q, hq⟩
                have hq0 : q ≠ 0 := fun h0 ↦
                  hs_not_vert t _ (by rw [← hq, h0, _root_.Path.source])
                have hq1 : q ≠ 1 := fun h1 ↦
                  hs_not_vert t _ (by rw [← hq, h1, _root_.Path.target])
                have hqioo : q ∈ Set.Ioo (0 : unitInterval) 1 :=
                  ⟨lt_of_le_of_ne q.property.1 (Ne.symm hq0), lt_of_le_of_ne q.property.2 hq1⟩
                exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hadjF huv hne_s)
                  ⟨q, hqioo, hq⟩ (by rw [seg_image_Ioo]; exact hopen_uv)
              have hdirF : hasDirEdge F F[i.val]
                  (F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by omega))) :=
                ⟨i.val, i.isLt, rfl, rfl⟩
              rcases Sym2.eq_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2] at hdirF; exact hne1 (hF₁_u F ⟨hF, hdirF⟩)
              · rw [h1, h2] at hdirF; exact hne2 (hF₂_u F ⟨hF, hdirF⟩)
            filter_upwards [hs_cont.continuousAt.preimage_mem_nhds
              ((isClosed_polyClosed ν F).isOpen_compl.mem_nhds hnotcl)] with r hr
            have : s r ∉ polyOpen ν F := fun ho ↦ hr (polyOpen_subset_polyClosed ν F ho)
            simp [this, hopen]
        -- Near t, for F₁: s r ∈ polyOpen ν F₁ ↔ 0 < cross2D (ν v - ν u) (s r - ν u)
        -- Near t, for F₂: s r ∈ polyOpen ν F₂ ↔ cross2D (ν v - ν u) (s r - ν u) < 0
        obtain ⟨i₁, hi₁, hu₁, hv₁⟩ := hF₁_d
        obtain ⟨i₂, hi₂, hv₂, hu₂⟩ := hF₂_d
        have hF₁_ev : ∀ᶠ r in 𝓝 t,
            (s r ∈ polyOpen ν F₁) ↔ 0 < cross2D (ν v - ν u) (s r - ν u) := by
          have hother : ∀ j : Fin F₁.length, j.val ≠ i₁ →
              ∀ᶠ r in 𝓝 t, 0 < cross2D
                (ν (F₁[(j.val + 1) % F₁.length]'(Nat.mod_lt _ (by
                  have := (hfaces_p F₁ hF₁_m).1; omega))) - ν F₁[j.val])
                (s r - ν F₁[j.val]) := by
            intro j hj
            have hpos := (hfaces_p F₁ hF₁_m).cross2D_pos_of_mem_openSegment_edge ⟨i₁, hi₁⟩ j
              (fun h ↦ hj (congrArg Fin.val h)) (by rw [hu₁, hv₁]; exact hopen_uv)
            exact hs_cont.continuousAt.preimage_mem_nhds
              ((isOpen_lt continuous_const (continuous_cross2D.comp
                (continuous_const.prodMk (continuous_id.sub continuous_const)))).mem_nhds hpos)
          have hall : ∀ᶠ r in 𝓝 t, ∀ j : Fin F₁.length, j.val ≠ i₁ →
              0 < cross2D
                (ν (F₁[(j.val + 1) % F₁.length]'(Nat.mod_lt _ (by
                  have := (hfaces_p F₁ hF₁_m).1; omega))) - ν F₁[j.val])
                (s r - ν F₁[j.val]) := by
            rw [Filter.eventually_all]; intro j
            by_cases hj : j.val = i₁
            · filter_upwards with _ h; exact (h hj).elim
            · filter_upwards [hother j hj] with r hr _; exact hr
          filter_upwards [hall] with r hr
          constructor
          · intro hopen
            have h := hopen ⟨i₁, hi₁⟩
            rwa [hu₁, hv₁] at h
          · intro hpos j
            by_cases hj : j.val = i₁
            · have : j = ⟨i₁, hi₁⟩ := Fin.ext hj
              rw [this]; rwa [hu₁, hv₁]
            · exact hr j hj
        have hF₂_ev : ∀ᶠ r in 𝓝 t,
            (s r ∈ polyOpen ν F₂) ↔ cross2D (ν v - ν u) (s r - ν u) < 0 := by
          have hother : ∀ j : Fin F₂.length, j.val ≠ i₂ →
              ∀ᶠ r in 𝓝 t, 0 < cross2D
                (ν (F₂[(j.val + 1) % F₂.length]'(Nat.mod_lt _ (by
                  have := (hfaces_p F₂ hF₂_m).1; omega))) - ν F₂[j.val])
                (s r - ν F₂[j.val]) := by
            intro j hj
            have hopen_vu : s t ∈ openSegment ℝ (ν v) (ν u) := by
              rwa [openSegment_symm]
            have hpos := (hfaces_p F₂ hF₂_m).cross2D_pos_of_mem_openSegment_edge ⟨i₂, hi₂⟩ j
              (fun h ↦ hj (congrArg Fin.val h)) (by rw [hv₂, hu₂]; exact hopen_vu)
            exact hs_cont.continuousAt.preimage_mem_nhds
              ((isOpen_lt continuous_const (continuous_cross2D.comp
                (continuous_const.prodMk (continuous_id.sub continuous_const)))).mem_nhds hpos)
          have hall : ∀ᶠ r in 𝓝 t, ∀ j : Fin F₂.length, j.val ≠ i₂ →
              0 < cross2D
                (ν (F₂[(j.val + 1) % F₂.length]'(Nat.mod_lt _ (by
                  have := (hfaces_p F₂ hF₂_m).1; omega))) - ν F₂[j.val])
                (s r - ν F₂[j.val]) := by
            rw [Filter.eventually_all]; intro j
            by_cases hj : j.val = i₂
            · filter_upwards with _ h; exact (h hj).elim
            · filter_upwards [hother j hj] with r hr _; exact hr
          filter_upwards [hall] with r hr
          have hsign : cross2D (ν u - ν v) (s r - ν v) = -cross2D (ν v - ν u) (s r - ν u) := by
            have h1 : s r - ν v = (s r - ν u) - (ν v - ν u) := by abel
            rw [h1, show ν u - ν v = -(ν v - ν u) by abel, cross2D_neg_left,
              cross2D_sub_right, cross2D_self, sub_zero]
          constructor
          · intro hopen
            have h := hopen ⟨i₂, hi₂⟩
            rw [hv₂, hu₂, hsign] at h; linarith
          · intro hneg j
            by_cases hj : j.val = i₂
            · have : j = ⟨i₂, hi₂⟩ := Fin.ext hj
              rw [this]; rw [hv₂, hu₂, hsign]; linarith
            · exact hr j hj
        -- Combine all neighborhoods
        have hall_other : ∀ᶠ r in 𝓝 t, ∀ F ∈ faces, F ≠ F₁ → F ≠ F₂ →
            (s r ∈ polyOpen ν F ↔ s t ∈ polyOpen ν F) := by
          rw [Filter.eventually_all_finset]; intro F hF
          by_cases h1 : F = F₁
          · filter_upwards with _; intro h _; exact (h h1).elim
          · by_cases h2 : F = F₂
            · filter_upwards with _; intro _ h; exact (h h2).elim
            · filter_upwards [hother_const F hF h1 h2] with r hr; intro _ _; exact hr
        obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp
          (hall_other.and (hF₁_ev.and hF₂_ev))
        -- Count of other faces containing s t + 1 (for whichever of F₁, F₂ contains s r)
        let c : ℕ := ((faces.erase F₁).erase F₂ |>.filter (fun F ↦ s t ∈ polyOpen ν F)).card + 1
        refine ⟨c, δ, hδpos, fun r hpos_rt hlt_rt ↦ ?_⟩
        have hspec := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hlt_rt)
        rcases hspec with ⟨hoth, h1iff, h2iff⟩
        -- For r ≠ t, cross2D (ν v - ν u) (s r - ν u) ≠ 0 because cross2D (b - a) (ν v - ν u) ≠ 0
        have hcr_ne : cross2D (ν v - ν u) (s r - ν u) ≠ 0 := by
          have hcr_t : cross2D (ν v - ν u) (s t - ν u) = 0 := by
            rcases hopen_uv with ⟨r1, r2, _, _, hr12, hreq⟩
            have : s t - ν u = r2 • (ν v - ν u) := by
              have h2 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
              rw [add_smul] at h2; rw [← hreq, smul_sub]
              calc r1 • ν u + r2 • ν v - ν u
                  = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h2]
                _ = r2 • ν v - r2 • ν u := by abel
            rw [this, cross2D_smul_right, cross2D_self, mul_zero]
          have hdiff : s r - ν u = (s t - ν u) + (r - t) • (b - a) := by
            dsimp only [s]; rw [sub_smul, sub_smul, one_smul, sub_smul, smul_sub, smul_sub]
            abel
          rw [hdiff, cross2D_add_right, hcr_t, zero_add, cross2D_smul_right, cross2D_skew]
          exact mul_ne_zero (sub_ne_zero.mpr (abs_pos.mp hpos_rt |> sub_ne_zero.mp))
            (neg_ne_zero.mpr (hno_par u v huv))
        -- Exactly one of F₁, F₂ is in faces.filter (fun F ↦ s r ∈ polyOpen ν F)!
        have hcard_split :
            (faces.filter (fun F ↦ s r ∈ polyOpen ν F)).card =
              (((faces.erase F₁).erase F₂).filter (fun F ↦ s t ∈ polyOpen ν F)).card + 1 := by
          have hrest : ((faces.erase F₁).erase F₂).filter (fun F ↦ s r ∈ polyOpen ν F) =
              ((faces.erase F₁).erase F₂).filter (fun F ↦ s t ∈ polyOpen ν F) := by
            ext F; simp only [Finset.mem_filter, Finset.mem_erase]
            exact and_congr_right fun ⟨hne2, hne1, hFm⟩ ↦ hoth F hFm hne1 hne2
          rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
          · have h1not : s r ∉ polyOpen ν F₁ := by rw [h1iff]; linarith
            have h2in : s r ∈ polyOpen ν F₂ := h2iff.mpr hneg
            have heq : faces.filter (fun F ↦ s r ∈ polyOpen ν F) =
                insert F₂ (((faces.erase F₁).erase F₂).filter (fun F ↦ s r ∈ polyOpen ν F)) := by
              ext F; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hFm, hopen⟩
                by_cases h2 : F = F₂
                · exact Or.inl h2
                · refine Or.inr ⟨⟨h2, ?_, hFm⟩, hopen⟩
                  rintro rfl; exact h1not hopen
              · rintro (rfl | ⟨⟨_, _, hFm⟩, hopen⟩)
                · exact ⟨hF₂_m, h2in⟩
                · exact ⟨hFm, hopen⟩
            rw [heq, Finset.card_insert_of_notMem (by simp), hrest]
          · have h1in : s r ∈ polyOpen ν F₁ := h1iff.mpr hpos
            have h2not : s r ∉ polyOpen ν F₂ := by rw [h2iff]; linarith
            have heq : faces.filter (fun F ↦ s r ∈ polyOpen ν F) =
                insert F₁ (((faces.erase F₁).erase F₂).filter (fun F ↦ s r ∈ polyOpen ν F)) := by
              ext F; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hFm, hopen⟩
                by_cases h1 : F = F₁
                · exact Or.inl h1
                · refine Or.inr ⟨⟨?_, h1, hFm⟩, hopen⟩
                  rintro rfl; exact h2not hopen
              · rintro (rfl | ⟨⟨_, _, hFm⟩, hopen⟩)
                · exact ⟨hF₁_m, h1in⟩
                · exact ⟨hFm, hopen⟩
            rw [heq, Finset.card_insert_of_notMem (by simp), hrest]
        exact hcard_split
  simpa [s] using hg01

/-- **Automatic Face-Partition Covering Theorem**: if a straight-line planar drawing of a finite
graph with no isolated vertices has a strictly convex outer cycle `outer` containing all vertices
and a finite family `faces` of strictly convex cycle faces satisfying the directed edge-incidence
conditions (each outer edge in 1 face with matching orientation, each internal edge in 2 faces
with opposite orientations), then the open faces are pairwise disjoint, avoid all vertices and
open edge interiors, and their closures cover `polyClosed ν outer`. -/
theorem convexFacePartition_of_edgeIncidence [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    (hdeg : ∀ v : V, ∃ w : V, G.Adj v w)
    {outer : List V} (houter_c : G.IsCycleList outer) (houter_p : IsStrictConvexPoly ν outer)
    {faces : Finset (List V)}
    (hfaces_c : ∀ F ∈ faces, G.IsCycleList F)
    (hfaces_p : ∀ F ∈ faces, IsStrictConvexPoly ν F)
    (hverts_in : ∀ v : V, ν v ∈ polyClosed ν outer)
    (hinc_outer : ∀ u v : V, hasDirEdge outer u v →
      (∃! F, F ∈ faces ∧ hasDirEdge F u v) ∧ (∀ F ∈ faces, ¬ hasDirEdge F v u))
    (hinc_inner : ∀ u v : V, G.Adj u v → ¬ hasDirEdge outer u v → ¬ hasDirEdge outer v u →
      (∃! F, F ∈ faces ∧ hasDirEdge F u v) ∧ (∃! F, F ∈ faces ∧ hasDirEdge F v u)) :
    (∀ F ∈ faces, polyClosed ν F ⊆ polyClosed ν outer) ∧
    (∀ F₁ ∈ faces, ∀ F₂ ∈ faces, F₁ ≠ F₂ → Disjoint (polyOpen ν F₁) (polyOpen ν F₂)) ∧
    (∀ F ∈ faces, ∀ v : V, ν v ∉ polyOpen ν F) ∧
    (∀ F ∈ faces, ∀ u v : V, G.Adj u v →
      Disjoint (_root_.Path.segment (ν u) (ν v) '' Set.Ioo (0 : unitInterval) 1)
        (polyOpen ν F)) ∧
    (⋃ F ∈ faces, polyClosed ν F) = polyClosed ν outer := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub_outer : ∀ F ∈ faces, polyClosed ν F ⊆ polyClosed ν outer := fun F hF ↦
    polyClosed_subset_convex (hfaces_p F hF) (convex_polyClosed ν outer)
      (fun v _ ↦ hverts_in v)
  let E_all : Set ℂ := (⋃ v : V, {ν v}) ∪
    (⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v))
  have hE_all_closed : IsClosed E_all := by
    refine IsClosed.union (isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton) ?_
    refine isClosed_iUnion_of_finite fun u ↦ isClosed_iUnion_of_finite fun v ↦
      isClosed_iUnion_of_finite fun _ ↦ ?_
    rw [← seg_range]
    exact (isCompact_range (_root_.Path.segment (ν u) (ν v)).continuous).isClosed
  have hbdry_sub_E : ∀ F ∈ faces, polyClosed ν F \ polyOpen ν F ⊆ E_all := by
    intro F hF p ⟨hcl, hnotopen⟩
    simp only [mem_polyOpen_iff, not_forall, not_lt] at hnotopen
    rcases hnotopen with ⟨i, hi⟩
    have hzero : cross2D
        (ν (F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by have := (hfaces_p F hF).1; omega))) -
          ν F[i.val])
        (p - ν F[i.val]) = 0 := le_antisymm hi (hcl i)
    have hseg := (hfaces_p F hF).mem_segment_of_cross2D_eq_zero hcl i hzero
    have hadj := (isCycleList_iff.mp (hfaces_c F hF)).2.2 i
    exact Or.inr (Set.mem_iUnion.mpr ⟨F[i.val], Set.mem_iUnion.mpr
      ⟨F[(i.val + 1) % F.length]'(Nat.mod_lt _ (by have := (hfaces_p F hF).1; omega)),
       Set.mem_iUnion.mpr ⟨hadj, hseg⟩⟩⟩)
  let N : ℂ → ℕ := fun p ↦ (faces.filter (fun F ↦ p ∈ polyOpen ν F)).card
  have hex_base : ∃ p0' ∈ polyOpen ν outer, p0' ∉ E_all ∧ N p0' = 1 :=
    exists_base_count_one hD houter_c houter_p hfaces_c hfaces_p hsub_outer hinc_outer
  have hN_seg_eq : ∀ a b : ℂ, a ∈ polyOpen ν outer → b ∈ polyOpen ν outer →
      a ∉ E_all → b ∉ E_all →
      (∀ v : V, cross2D (b - a) (ν v - a) ≠ 0) →
      (∀ u v : V, G.Adj u v → cross2D (b - a) (ν v - ν u) ≠ 0) →
      N a = N b := fun a b ha hb haE hbE hv hp ↦
    count_eq_along_generic_segment hD hfaces_c hfaces_p hinc_inner hbdry_sub_E
      ha hb haE hbE hv hp
  -- Step C: For EVERY p ∈ polyOpen ν outer \ E_all, N(p) = 1 (via 2-segment path to p0')!
  obtain ⟨p0', hp0'_o, hp0'_E, hNp0'⟩ := hex_base
  have hN_eq_one : ∀ p ∈ polyOpen ν outer, p ∉ E_all → N p = 1 := by
    intro p hp_o hp_E
    by_cases hp_eq : p = p0'
    · rw [hp_eq, hNp0']
    · -- Pick midpoint m ∈ polyOpen ν outer \ E_all avoiding all bad lines from p and p0'
      -- Bad lines:
      -- (1) through p and ν v (direction ν v - p, nonzero since p ∉ E_all)
      -- (2) through p0' and ν v (direction ν v - p0', nonzero since p0' ∉ E_all)
      -- (3) through p parallel to edge ν v - ν u
      -- (4) through p0' parallel to edge ν v - ν u
      -- (5) lines containing edges ν u → ν v (so m ∉ E_all)
      -- (6) line through p and p0' (so m ≠ p and m ≠ p0')
      let idx := (V ⊕ V) ⊕ ({e : V × V // G.Adj e.1 e.2} ⊕
        ({e : V × V // G.Adj e.1 e.2} ⊕ {e : V × V // G.Adj e.1 e.2})) ⊕ Unit
      let lineP : idx → ℂ := fun k ↦ match k with
        | Sum.inl (Sum.inl _) => p
        | Sum.inl (Sum.inr _) => p0'
        | Sum.inr (Sum.inl (Sum.inl _)) => p
        | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => p0'
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr e))) => ν e.val.1
        | Sum.inr (Sum.inr _) => p
      let lineD : idx → ℂ := fun k ↦ match k with
        | Sum.inl (Sum.inl v) => ν v - p
        | Sum.inl (Sum.inr v) => ν v - p0'
        | Sum.inr (Sum.inl (Sum.inl e)) => ν e.val.2 - ν e.val.1
        | Sum.inr (Sum.inl (Sum.inr (Sum.inl e))) => ν e.val.2 - ν e.val.1
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr e))) => ν e.val.2 - ν e.val.1
        | Sum.inr (Sum.inr _) => p0' - p
      have hlineD : ∀ k : idx, lineD k ≠ 0 := fun k ↦ by
        rcases k with (v | v) | (e | (e | e)) | u
        · exact sub_ne_zero.mpr (fun h ↦ hp_E (Or.inl (Set.mem_iUnion.mpr ⟨v, h.symm⟩)))
        · exact sub_ne_zero.mpr (fun h ↦ hp0'_E (Or.inl (Set.mem_iUnion.mpr ⟨v, h.symm⟩)))
        · exact sub_ne_zero.mpr (hD.injective_vertex.ne e.property.ne.symm)
        · exact sub_ne_zero.mpr (hD.injective_vertex.ne e.property.ne.symm)
        · exact sub_ne_zero.mpr (hD.injective_vertex.ne e.property.ne.symm)
        · exact sub_ne_zero.mpr (Ne.symm hp_eq)
      obtain ⟨m, hm_o, hm_avoid⟩ := exists_mem_open_notMem_lines (isOpen_polyOpen ν outer)
        houter_p.polyOpen_nonempty lineP lineD hlineD
      have hm_E : m ∉ E_all := by
        rintro (hvm | hem)
        · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hvm
          rcases hvm with ⟨v, rfl⟩
          have := hm_avoid (Sum.inl (Sum.inl v))
          simp [lineP, lineD] at this
        · simp only [Set.mem_iUnion] at hem
          rcases hem with ⟨u, v, huv, r1, r2, _, _, hr12, hreq⟩
          have h1 := hm_avoid (Sum.inr (Sum.inl (Sum.inr (Sum.inr ⟨(u, v), huv⟩))))
          simp only [lineP, lineD] at h1
          have hsub : m - ν u = r2 • (ν v - ν u) := by
            have h2 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
            rw [add_smul] at h2; rw [← hreq, smul_sub]
            calc r1 • ν u + r2 • ν v - ν u
                = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h2]
              _ = r2 • ν v - r2 • ν u := by abel
          rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at h1
          exact h1 rfl
      have h1 : N p = N m := hN_seg_eq p m hp_o hm_o hp_E hm_E
        (fun v h ↦ by
          have := hm_avoid (Sum.inl (Sum.inl v))
          simp only [lineP, lineD] at this
          rw [cross2D_skew] at h
          exact this (neg_eq_zero.mp h))
        (fun u v huv h ↦ by
          have := hm_avoid (Sum.inr (Sum.inl (Sum.inl ⟨(u, v), huv⟩)))
          simp only [lineP, lineD] at this
          rw [cross2D_skew] at h
          exact this (neg_eq_zero.mp h))
      have h2 : N m = N p0' := hN_seg_eq m p0' hm_o hp0'_o hm_E hp0'_E
        (fun v h ↦ by
          have := hm_avoid (Sum.inl (Sum.inr v))
          simp only [lineP, lineD] at this
          have heq : cross2D (p0' - m) (ν v - m) = cross2D (ν v - p0') (m - p0') := by
            simp only [cross2D_def]; simp; ring
          exact this (heq ▸ h))
        (fun u v huv h ↦ by
          have := hm_avoid (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨(u, v), huv⟩))))
          simp only [lineP, lineD] at this
          have heq : cross2D (p0' - m) (ν v - ν u) = cross2D (ν v - ν u) (m - p0') := by
            simp only [cross2D_def]; simp; ring
          exact this (heq ▸ h))
      rw [h1, h2, hNp0']
  -- Helper: any nonempty open set U contains a point outside E_all
  have hex_not_E : ∀ {U : Set ℂ}, IsOpen U → U.Nonempty → ∃ p ∈ U, p ∉ E_all := by
    intro U hUopen hUne
    let idx := V ⊕ {e : V × V // G.Adj e.1 e.2}
    let lineP : idx → ℂ := fun k ↦ match k with
      | Sum.inl v => ν v
      | Sum.inr e => ν e.val.1
    let lineD : idx → ℂ := fun k ↦ match k with
      | Sum.inl _ => 1
      | Sum.inr e => ν e.val.2 - ν e.val.1
    have hlineD : ∀ k : idx, lineD k ≠ 0 := fun k ↦ by
      rcases k with v | e
      · exact one_ne_zero
      · exact sub_ne_zero.mpr (hD.injective_vertex.ne e.property.ne.symm)
    obtain ⟨p, hpU, hpav⟩ := exists_mem_open_notMem_lines hUopen hUne lineP lineD hlineD
    refine ⟨p, hpU, ?_⟩
    rintro (hvm | hem)
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hvm
      rcases hvm with ⟨v, rfl⟩
      have := hpav (Sum.inl v)
      simp [lineP, lineD] at this
    · simp only [Set.mem_iUnion] at hem
      rcases hem with ⟨u, v, huv, r1, r2, _, _, hr12, hreq⟩
      have h1 := hpav (Sum.inr ⟨(u, v), huv⟩)
      simp only [lineP, lineD] at h1
      have hsub : p - ν u = r2 • (ν v - ν u) := by
        have h2 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
        rw [add_smul] at h2; rw [← hreq, smul_sub]
        calc r1 • ν u + r2 • ν v - ν u
            = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h2]
          _ = r2 • ν v - r2 • ν u := by abel
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at h1
      exact h1 rfl
  -- Helper: polyOpen ν F ⊆ polyOpen ν outer for every F ∈ faces
  have hopen_sub_open : ∀ F ∈ faces, polyOpen ν F ⊆ polyOpen ν outer := by
    intro F hF p hp
    have hsub : polyOpen ν F ⊆ polyClosed ν outer :=
      (polyOpen_subset_polyClosed ν F).trans (hsub_outer F hF)
    -- Every open subset of polyClosed ν outer lies in polyOpen ν outer
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyOpen ν F) p hp
    intro i
    by_contra hle
    push Not at hle
    have hzero : cross2D
        (ν (outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by have := houter_p.1; omega))) -
          ν outer[i.val])
        (p - ν outer[i.val]) = 0 := le_antisymm hle (hsub hp i)
    let e_vec : ℂ :=
      ν (outer[(i.val + 1) % outer.length]'(Nat.mod_lt _ (by have := houter_p.1; omega))) -
        ν outer[i.val]
    have hene : e_vec ≠ 0 := houter_p.edge_ne_zero i
    let n_vec : ℂ := I * e_vec
    have hn_pos : 0 < cross2D e_vec n_vec := by
      dsimp only [n_vec]; simp only [cross2D_def]; simp
      have := Complex.normSq_pos.mpr hene
      rw [Complex.normSq_apply] at this; linarith
    have hn_ne : n_vec ≠ 0 := by
      intro h0; rw [h0, cross2D_zero_right] at hn_pos; exact lt_irrefl 0 hn_pos
    let q : ℂ := p - (δ / (2 * ‖n_vec‖)) • n_vec
    have hqF : q ∈ polyOpen ν F := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : q - p = (-(δ / (2 * ‖n_vec‖))) • n_vec := by dsimp only [q]; rw [neg_smul]; abel
      have hdn : ‖n_vec‖ ≠ 0 := norm_ne_zero_iff.mpr hn_ne
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hδpos (mul_pos two_pos (norm_pos_iff.mpr hn_ne))),
        show δ / (2 * ‖n_vec‖) * ‖n_vec‖ = δ / 2 by field_simp [hdn]]
      linarith)
    have hqout := hsub hqF i
    have hsub_q : q - ν outer[i.val] = (p - ν outer[i.val]) - (δ / (2 * ‖n_vec‖)) • n_vec := by
      dsimp only [q]; abel
    change 0 ≤ cross2D e_vec (q - ν outer[i.val]) at hqout
    rw [hsub_q, cross2D_sub_right, hzero, zero_sub, cross2D_smul_right] at hqout
    linarith [mul_pos (div_pos hδpos (mul_pos two_pos (norm_pos_iff.mpr hn_ne))) hn_pos]
  -- (2) Pairwise disjointness of open faces
  have hdisj : ∀ F₁ ∈ faces, ∀ F₂ ∈ faces, F₁ ≠ F₂ → Disjoint (polyOpen ν F₁) (polyOpen ν F₂) := by
    intro F₁ hF₁ F₂ hF₂ hne
    rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨p, ⟨hp1, hp2⟩, hpE⟩ := hex_not_E
      ((isOpen_polyOpen ν F₁).inter (isOpen_polyOpen ν F₂)) ⟨q, hq1, hq2⟩
    have hN1 := hN_eq_one p (hopen_sub_open F₁ hF₁ hp1) hpE
    have hpair_sub : ({F₁, F₂} : Finset (List V)) ⊆ faces.filter (fun F ↦ p ∈ polyOpen ν F) := by
      intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hF₁, hp1⟩
      · exact Finset.mem_filter.mpr ⟨hF₂, hp2⟩
    have hcard := Finset.card_le_card hpair_sub
    rw [Finset.card_pair hne] at hcard
    dsimp only [N] at hN1
    omega
  -- (4) No edge interior enters any polyOpen ν F
  have hedge_avoid : ∀ F ∈ faces, ∀ u v : V, G.Adj u v →
      Disjoint (_root_.Path.segment (ν u) (ν v) '' Set.Ioo (0 : unitInterval) 1)
        (polyOpen ν F) := by
    intro F hF u v huv
    rw [Set.disjoint_left, seg_image_Ioo]
    intro q hq_open hqF
    -- q ∈ openSegment ℝ (ν u) (ν v) ∩ polyOpen ν F ⊆ polyOpen ν outer, so s(u, v) is internal!
    have hqout : q ∈ polyOpen ν outer := hopen_sub_open F hF hqF
    have hnot_out1 : ¬ hasDirEdge outer u v := by
      rintro ⟨i, hi, hu, hv⟩
      have hcr := hqout ⟨i, hi⟩
      rw [hu, hv] at hcr
      rcases hq_open with ⟨r1, r2, _, _, hr12, hreq⟩
      have hsub : q - ν u = r2 • (ν v - ν u) := by
        have h2 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
        rw [add_smul] at h2; rw [← hreq, smul_sub]
        calc r1 • ν u + r2 • ν v - ν u
            = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h2]
          _ = r2 • ν v - r2 • ν u := by abel
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hcr
      exact lt_irrefl 0 hcr
    have hnot_out2 : ¬ hasDirEdge outer v u := by
      rintro ⟨i, hi, hv, hu⟩
      have hcr := hqout ⟨i, hi⟩
      rw [hv, hu] at hcr
      rcases hq_open with ⟨r1, r2, _, _, hr12, hreq⟩
      have hsub : q - ν v = r1 • (ν u - ν v) := by
        have h2 : ν v = (r1 + r2) • ν v := by rw [hr12, one_smul]
        rw [add_smul] at h2; rw [← hreq, smul_sub]
        calc r1 • ν u + r2 • ν v - ν v
            = r1 • ν u + r2 • ν v - (r1 • ν v + r2 • ν v) := by rw [← h2]
          _ = r1 • ν u - r1 • ν v := by abel
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hcr
      exact lt_irrefl 0 hcr
    obtain ⟨⟨F₁, ⟨hF₁_m, hF₁_d⟩, _⟩, _⟩ := hinc_inner u v huv hnot_out1 hnot_out2
    -- q ∈ ∂(polyClosed ν F₁) = closure (polyOpen ν F₁) \ polyOpen ν F₁!
    have hF₁_ne : F₁ ≠ F := by
      rintro rfl
      rcases hF₁_d with ⟨i, hi, hu, hv⟩
      have hcr := hqF ⟨i, hi⟩
      rw [hu, hv] at hcr
      rcases hq_open with ⟨r1, r2, _, _, hr12, hreq⟩
      have hsub : q - ν u = r2 • (ν v - ν u) := by
        have h2 : ν u = (r1 + r2) • ν u := by rw [hr12, one_smul]
        rw [add_smul] at h2; rw [← hreq, smul_sub]
        calc r1 • ν u + r2 • ν v - ν u
            = r1 • ν u + r2 • ν v - (r1 • ν u + r2 • ν u) := by rw [← h2]
          _ = r2 • ν v - r2 • ν u := by abel
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero] at hcr
      exact lt_irrefl 0 hcr
    have hq_cl : q ∈ closure (polyOpen ν F₁) := by
      rw [(hfaces_p F₁ hF₁_m).closure_polyOpen_eq_polyClosed]
      rcases hF₁_d with ⟨i, hi, hu, hv⟩
      rcases hq_open with ⟨r1, r2, hr1, hr2, hr12, rfl⟩
      exact convex_polyClosed ν F₁
        ((hfaces_p F₁ hF₁_m).mem_polyClosed_of_mem (hu ▸ List.getElem_mem hi))
        ((hfaces_p F₁ hF₁_m).mem_polyClosed_of_mem (hv ▸ List.getElem_mem _))
        hr1.le hr2.le hr12
    obtain ⟨p, hpF, hpF₁⟩ := mem_closure_iff.mp hq_cl (polyOpen ν F) (isOpen_polyOpen ν F) hqF
    exact Set.disjoint_left.mp (hdisj F₁ hF₁_m F hF hF₁_ne) hpF₁ hpF
  -- (3) No vertex enters any polyOpen ν F (since every vertex has degree ≥ 1!)
  have hvert_avoid : ∀ F ∈ faces, ∀ v : V, ν v ∉ polyOpen ν F := by
    intro F hF v hvF
    obtain ⟨w, hvw⟩ := hdeg v
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyOpen ν F) (ν v) hvF
    have hne : ν w - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hvw.ne.symm)
    let t : ℝ := min (1 / 2) (δ / (2 * ‖ν w - ν v‖))
    have ht0 : 0 < t :=
      lt_min (by norm_num) (div_pos hδpos (mul_pos two_pos (norm_pos_iff.mpr hne)))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let q : ℂ := (1 - t) • ν v + t • ν w
    have hq_seg : q ∈ _root_.Path.segment (ν v) (ν w) '' Set.Ioo (0 : unitInterval) 1 := by
      rw [seg_image_Ioo]; exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hqF : q ∈ polyOpen ν F := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : q - ν v = t • (ν w - ν v) := by
        dsimp only [q]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hle : t ≤ δ / (2 * ‖ν w - ν v‖) := min_le_right _ _
      have hdn : ‖ν w - ν v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      calc t * ‖ν w - ν v‖ ≤ (δ / (2 * ‖ν w - ν v‖)) * ‖ν w - ν v‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = δ / 2 := by field_simp [hdn]
        _ < δ := by linarith)
    exact Set.disjoint_left.mp (hedge_avoid F hF v w hvw) hq_seg hqF
  -- (5) Union of closed faces equals polyClosed ν outer
  have hunion : (⋃ F ∈ faces, polyClosed ν F) = polyClosed ν outer := by
    apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset hsub_outer
    · have hcl : IsClosed (⋃ F ∈ faces, polyClosed ν F) :=
        faces.finite_toSet.isClosed_biUnion fun F _ ↦ isClosed_polyClosed ν F
      rw [← houter_p.closure_polyOpen_eq_polyClosed]
      refine closure_minimal (fun q hq ↦ ?_) hcl
      rw [← hcl.closure_eq, mem_closure_iff]
      intro U hUopen hqU
      obtain ⟨p, ⟨hpU, hpout⟩, hpE⟩ := hex_not_E (hUopen.inter (isOpen_polyOpen ν outer))
        ⟨q, hqU, hq⟩
      have hN1 := hN_eq_one p hpout hpE
      have hne : (faces.filter (fun F ↦ p ∈ polyOpen ν F)).Nonempty :=
        Finset.card_pos.mp (by dsimp only [N] at hN1; omega)
      obtain ⟨F, hF⟩ := hne
      rw [Finset.mem_filter] at hF
      exact ⟨p, hpU, Set.mem_biUnion hF.1 (polyOpen_subset_polyClosed ν F hF.2)⟩
  exact ⟨hsub_outer, hdisj, hvert_avoid, hedge_avoid, hunion⟩

end FacePartition

end SimpleGraph
