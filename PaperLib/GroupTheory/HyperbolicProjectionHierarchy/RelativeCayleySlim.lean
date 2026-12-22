module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs
import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConeLinkProjection

/-!
# Relative Cayley Graphs, Unconditional Peripheral Generation, and Word-Metric Slim Triangles

This module establishes two foundational results of Bowditch and Osin for relatively hyperbolic
groups:

1. **Unconditional finite generation of peripheral subgroups**: when the Farb–Bowditch coned-off
   Cayley graph `Group.conedOffCayleyGraph S H` over a finite generating set `S` and a finite
   peripheral family `H : κ → Subgroup G` is Rips hyperbolic and fine, every peripheral subgroup
   `H k` is automatically finitely generated
   (`Group.fg_peripheral_of_conedOff_isRipsHyperbolic_isFine`), yielding the simplified
   characterization `Group.isRelativelyHyperbolic_iff_exists_conedOff_isRipsHyperbolic_isFine`.
2. **Relative Cayley graphs and Osin's word-metric slim-triangle theorem**: we define the relative
   Cayley graph `Group.relCayleyGraph X H = SimpleGraph.mulCayley (X ∪ ⋃ k, (H k : Set G))`, prove
   its $G$-equivariant quasi-isometry comparison with `Group.conedOffCayleyGraph` and generator
   invariance, and prove Osin's Theorem 3.26
   (`Group.IsRelativelyHyperbolic.exists_relCayley_word_slim`) bounding word-metric deviations along
   geodesic triangles in `Group.relCayleyGraph X H`.

## Main declarations

- `Group.fg_peripheral_of_conedOff_isRipsHyperbolic_isFine`,
  `Group.isRelativelyHyperbolic_iff_exists_conedOff_isRipsHyperbolic_isFine`
- `Group.relCayleyGraph`, `Group.connected_relCayleyGraph`, `Group.relCayleyLeftMulIso`,
  `Group.relCayleyGraph_dist_le_signedWordDist`, `Group.relCayleyGraphEmptyIso`,
  `Group.exists_isQuasiIsometry_inl_relCayley_to_conedOff`,
  `Group.exists_isQuasiIsometry_id_relCayleyGraph`
- `Group.IsRelativelyHyperbolic.exists_relCayley_word_slim`,
  `Group.isRipsHyperbolicWith_relCayleyGraph_of_word_slim`,
  `Group.IsRelativelyHyperbolic.isRipsHyperbolic_relCayleyGraph`
- `Group.exists_relCayley_word_slim_zero_multiplicative_int_empty`,
  `Group.exists_relCayley_word_slim_perm_fin_three_swap`,
  `Group.not_relCayley_word_slim_prod_int_axes`

## References

* Chris Karpinski, *Hyperfiniteness of boundary actions of relatively hyperbolic groups*,
  arXiv:2212.00236 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group

/-! ### 1. Unconditional Finite Generation of Peripheral Subgroups -/

private lemma walk_slice_geod {V : Type*} {Γ : SimpleGraph V} {u v : V} (p : Γ.Walk u v)
    {i j : ℕ} (hij : i ≤ j) : ∃ σ : Γ.Walk (p.getVert i) (p.getVert j),
      σ.length ≤ j - i ∧ σ.support ⊆ p.support ∧ ∀ t ≤ σ.length, σ.getVert t = p.getVert (i + t) :=
  ⟨((p.drop i).take (j - i)).copy rfl
      (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hij]),
    by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length]; exact min_le_left _ _,
    fun z hz ↦ (p.isSubwalk_drop i).support_subset (((p.drop i).isSubwalk_take
      (j - i)).support_subset (by rwa [SimpleGraph.Walk.support_copy] at hz)), fun t ht ↦ by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length] at ht
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        min_eq_right (ht.trans (min_le_left _ _)), SimpleGraph.Walk.drop_getVert]⟩

private lemma walk_slice_any {V : Type*} {Γ : SimpleGraph V} {u v : V} (p : Γ.Walk u v)
    (i j : ℕ) : ∃ σ : Γ.Walk (p.getVert i) (p.getVert j),
      σ.length ≤ max i j - min i j ∧ σ.support ⊆ p.support := by
  rcases le_total i j with hle | hle <;> obtain ⟨s, hl, hs, _⟩ := walk_slice_geod p hle
  · exact ⟨s, by rwa [max_eq_right hle, min_eq_left hle], hs⟩
  · exact ⟨s.reverse, by simpa [max_eq_left hle, min_eq_right hle] using hl,
      fun z hz ↦ hs (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz)⟩

private lemma mem_support_of_mem_append {V : Type*} {Γ : SimpleGraph V} {u v w x : V}
    {p : Γ.Walk u v} {q : Γ.Walk v w} (h : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append] at h
  exact (List.mem_append.mp h).imp id (fun hx ↦ List.tail_subset _ hx)

section PeripheralFG

private lemma exists_detour_walk {G : Type*} [Group G] {κ : Type*} {S : Set G}
    (hS_gen : Subgroup.closure S = ⊤) {H : κ → Subgroup G} (k : κ) (h : H k) :
    ∃ m : ℕ, ∃ w : (conedOffCayleyGraph S H).Walk (.inl 1) (.inl (h : G)),
      w.length ≤ m ∧ Sum.inr (⟨k, ((1 : G) : G ⧸ H k)⟩ : Σ k' : κ, G ⧸ H k') ∉ w.support := by
  let p := ((connected_mulCayley hS_gen).geodesicWalk 1 (h : G)).map
    ⟨Sum.inl, fun {a b} hab ↦ (conedOffCayleyGraph_adj_inl_inl S H a b).mpr
      ((SimpleGraph.mulCayley_adj S a b).mp hab)⟩
  refine ⟨p.length, p, le_rfl, fun hm ↦ ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
  obtain ⟨_, _, hx⟩ := hm; exact Sum.inl_ne_inr hx

private lemma walk_getVert_dist_cone_le {G : Type*} [Group G] {κ : Type*} {S : Set G}
    (hS_gen : Subgroup.closure S = ⊤) {H : κ → Subgroup G} {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ) (k : κ) (h : H k)
    {w : (conedOffCayleyGraph S H).Walk (.inl 1) (.inl (h : G))}
    (hav : Sum.inr (⟨k, ((1 : G) : G ⧸ H k)⟩ : Σ k' : κ, G ⧸ H k') ∉ w.support)
    (hmin : ∀ w' : (conedOffCayleyGraph S H).Walk (.inl 1) (.inl (h : G)),
      Sum.inr (⟨k, ((1 : G) : G ⧸ H k)⟩ : Σ k' : κ, G ⧸ H k') ∉ w'.support → w.length ≤ w'.length)
    (t : ℕ) (ht : t ≤ w.length) :
    (conedOffCayleyGraph S H).dist (.inr ⟨k, ((1 : G) : G ⧸ H k)⟩) (w.getVert t) ≤ 4 * δ + 2 := by
  have hconn : (conedOffCayleyGraph S H).Connected := connected_conedOffCayleyGraph hS_gen H
  let c₀ : G ⊕ Σ k' : κ, G ⧸ H k' := .inr ⟨k, ((1 : G) : G ⧸ H k)⟩
  let f : ℕ → ℕ := fun s ↦ (conedOffCayleyGraph S H).dist c₀ (w.getVert s)
  have hf0 : f 0 = 1 := by
    have hadj : (conedOffCayleyGraph S H).Adj c₀ (.inl 1) := rfl
    simpa [f] using (SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr hadj
  have hfm : f w.length = 1 := by
    have hadj : (conedOffCayleyGraph S H).Adj c₀ (.inl (h : G)) :=
      (conedOffCayleyGraph_adj_inr_inl S H _ _).mpr (QuotientGroup.eq.mpr (by simp))
    simpa [f] using (SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr hadj
  have hf_lip : ∀ a b : ℕ, a ≤ b → b ≤ w.length → f b ≤ f a + (b - a) ∧ f a ≤ f b + (b - a) := by
    intro a b hab _; obtain ⟨σ, hσ, _, _⟩ := walk_slice_geod w hab
    have : (conedOffCayleyGraph S H).dist (w.getVert a) (w.getVert b) ≤ b - a :=
      (SimpleGraph.dist_le σ).trans hσ
    have := hconn.dist_triangle (u := c₀) (v := w.getVert a) (w := w.getVert b)
    have ht2 := hconn.dist_triangle (u := c₀) (v := w.getVert b) (w := w.getVert a)
    rw [SimpleGraph.dist_comm (u := w.getVert b) (v := w.getVert a)] at ht2
    exact ⟨by dsimp only [f]; omega, by dsimp only [f]; omega⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image (Finset.range (w.length + 1)) f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have ht₀_le : t₀ ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
  have ht_le_t₀ : f t ≤ f t₀ := ht₀_max t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  change f t ≤ 4 * δ + 2; by_contra hgt
  have := (hf_lip 0 t₀ (Nat.zero_le _) ht₀_le).1; have := (hf_lip t₀ w.length ht₀_le le_rfl).2
  set i := t₀ - (2 * δ + 1); set j := t₀ + (2 * δ + 1)
  have hfi : 2 * δ + 2 ≤ f i := by have := (hf_lip i t₀ (by omega) ht₀_le).1; omega
  have hfj : 2 * δ + 2 ≤ f j := by have := (hf_lip t₀ j (by omega) (by omega)).2; omega
  let w_ij : (conedOffCayleyGraph S H).Walk (w.getVert i) (w.getVert j) :=
    ((w.drop i).take (j - i)).copy rfl
      (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le (by omega)])
  have hw_ij_len : w_ij.length = 4 * δ + 2 := by
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
    omega
  let γ_ij := hconn.geodesicWalk (w.getVert i) (w.getVert j)
  have hγ_av : c₀ ∉ γ_ij.support := fun hc_mem ↦ by
    obtain ⟨idx, hget, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc_mem
    have hd1 := (hconn.isGeodesic_geodesicWalk _ _).dist_getVert (Nat.zero_le idx) hidx_le
    have hd2 := (hconn.isGeodesic_geodesicWalk _ _).dist_getVert hidx_le le_rfl
    rw [SimpleGraph.Walk.getVert_zero, hget, Nat.sub_zero,
      SimpleGraph.dist_comm (u := w.getVert i) (v := c₀)] at hd1
    rw [hget, SimpleGraph.Walk.getVert_length] at hd2
    have : γ_ij.length ≤ w_ij.length :=
      (hconn.geodesicWalk_length _ _).trans_le (SimpleGraph.dist_le w_ij)
    dsimp only [f] at hfi hfj; omega
  have hw_ij_geod : w_ij.IsGeodesic := le_antisymm (by
    let w' := ((w.take i).append γ_ij).append (w.drop j)
    have hmin_w' := hmin w' fun hm ↦ (mem_support_of_mem_append hm).elim
      (fun hm1 ↦ (mem_support_of_mem_append hm1).elim
        (fun h ↦ hav ((w.isSubwalk_take i).support_subset h)) hγ_av)
      (fun h ↦ hav ((w.isSubwalk_drop j).support_subset h))
    have : w'.length = i + γ_ij.length + (w.length - j) := by
      dsimp only [w']; rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, min_eq_left (by omega)]
    have : γ_ij.length = (conedOffCayleyGraph S H).dist (w.getVert i) (w.getVert j) :=
      hconn.geodesicWalk_length _ _
    omega) (SimpleGraph.dist_le w_ij)
  have hu_eq : w_ij.getVert (2 * δ + 1) = w.getVert t₀ := by
    dsimp only [w_ij]; rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega), SimpleGraph.Walk.drop_getVert]; congr 1; omega
  obtain ⟨y, hy_mem, hdy⟩ := (SimpleGraph.isRipsHyperbolicWith_iff.mp hrips).2 hw_ij_geod
    (hconn.isGeodesic_geodesicWalk (w.getVert i) c₀)
    (hconn.isGeodesic_geodesicWalk c₀ (w.getVert j)) (w.getVert t₀)
    (hu_eq ▸ w_ij.getVert_mem_support (2 * δ + 1))
  have hside : ∀ (k' : ℕ) (_ : k' ≤ w.length)
      (γ_k : (conedOffCayleyGraph S H).Walk c₀ (w.getVert k')), γ_k.IsGeodesic →
      y ∈ γ_k.support → (conedOffCayleyGraph S H).dist (w.getVert t₀) (w.getVert k') = 2 * δ + 1 →
      False :=
    fun k' hk' γ_k hγ_k hy_k hd_t₀k ↦ by
      obtain ⟨r, hy_get, hr_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_k
      have hd1 := hγ_k.dist_getVert (Nat.zero_le r) hr_le
      have hd2 := hγ_k.dist_getVert hr_le le_rfl
      rw [SimpleGraph.Walk.getVert_zero, hy_get, Nat.sub_zero] at hd1
      rw [hy_get, SimpleGraph.Walk.getVert_length] at hd2
      have hlen : γ_k.length = f k' := hγ_k
      have hfk_max : f k' ≤ f t₀ := ht₀_max k' (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))
      have := hconn.dist_triangle (u := w.getVert t₀) (v := y) (w := w.getVert k')
      have htri2 := hconn.dist_triangle (u := c₀) (v := y) (w := w.getVert t₀)
      rw [SimpleGraph.dist_comm (u := y) (v := w.getVert t₀)] at htri2
      have hdy' : (conedOffCayleyGraph S H).dist (w.getVert t₀) y ≤ δ := hdy
      dsimp only [f] at hfk_max hlen; omega
  rcases hy_mem with hy_i | hy_j
  · refine hside i (by omega) (hconn.geodesicWalk (w.getVert i) c₀).reverse
      (hconn.isGeodesic_geodesicWalk _ _).reverse
      (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]) ?_
    rw [SimpleGraph.dist_comm, ← hu_eq]
    simpa using hw_ij_geod.dist_getVert (Nat.zero_le (2 * δ + 1)) (by omega)
  · refine hside j (by omega) (hconn.geodesicWalk c₀ (w.getVert j))
      (hconn.isGeodesic_geodesicWalk _ _) hy_j ?_
    have h1 := hw_ij_geod.dist_getVert (i := 2 * δ + 1) (j := w_ij.length) (by omega) le_rfl
    rw [← hu_eq]; rw [SimpleGraph.Walk.getVert_length, hw_ij_len] at h1; omega

/-- **Unconditional finite generation of peripheral subgroups** (Osin, Proposition 2.29;
Bowditch, Definition 2): if `S` generates `G` and the coned-off Cayley graph
`Group.conedOffCayleyGraph S H` is Rips hyperbolic and fine, then every peripheral subgroup `H k`
(`k : κ`) is finitely generated. -/
theorem fg_peripheral_of_conedOff_isRipsHyperbolic_isFine {G : Type*} [Group G]
    {κ : Type*} {S : Set G} (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolic)
    (hfine : (conedOffCayleyGraph S H).IsFine) (k : κ) : Group.FG (H k) := by
  classical
  obtain ⟨δ, hδ⟩ := SimpleGraph.isRipsHyperbolic_iff.mp hrips
  let D_k : Set (H k) := detourSet S H k (8 * δ + 5)
  refine Group.fg_iff.mpr ⟨D_k, eq_top_iff.mpr fun h₀ _ ↦ ?_, finite_detourSet hfine k (8 * δ + 5)⟩
  let c₀ : Σ k' : κ, G ⧸ H k' := ⟨k, ((1 : G) : G ⧸ H k)⟩
  have hconn := connected_conedOffCayleyGraph hS_gen H
  let hasDetour : H k → ℕ → Prop := fun h m ↦
    ∃ w : (conedOffCayleyGraph S H).Walk (.inl 1) (.inl (h : G)),
      w.length ≤ m ∧ Sum.inr c₀ ∉ w.support
  have h_ind : ∀ (m : ℕ) (h : H k), hasDetour h m →
      (∀ m' < m, ¬ hasDetour h m') → h ∈ Subgroup.closure D_k := fun m ↦
    Nat.strong_induction_on m fun m ih h ⟨w, hwm, hav⟩ hmin_lt ↦ by
      have hw_eq : w.length = m := by
        by_contra hne; exact hmin_lt w.length (by omega) ⟨w, le_rfl, hav⟩
      have hmin : ∀ w' : (conedOffCayleyGraph S H).Walk (.inl 1) (.inl (h : G)),
          Sum.inr c₀ ∉ w'.support → w.length ≤ w'.length := fun w' hav' ↦ by
        by_contra hlt; exact hmin_lt w'.length (by omega) ⟨w', le_rfl, hav'⟩
      by_cases hm_small : m ≤ 8 * δ + 5
      · exact Subgroup.subset_closure ⟨w, hw_eq.trans_le hm_small, hav⟩
      · obtain ⟨M, g, hM_lo, hM_hi, hM_le, hwM⟩ : ∃ (M : ℕ) (g : G),
            4 * δ + 3 ≤ M ∧ 4 * δ + 2 ≤ m - M ∧ M ≤ m ∧ w.getVert M = .inl g := by
          have hadj_m₁ := w.adj_getVert_succ (by omega : m / 2 < w.length)
          rcases hm₁_v : w.getVert (m / 2) with g₁ | p₁
          · exact ⟨m / 2, g₁, by omega, by omega, by omega, hm₁_v⟩
          · rcases hm₂_v : w.getVert (m / 2 + 1) with g₂ | p₂
            · exact ⟨m / 2 + 1, g₂, by omega, by omega, by omega, hm₂_v⟩
            · rw [hm₁_v, hm₂_v] at hadj_m₁
              exact False.elim ((conedOffCayleyGraph_adj_inr_inr S H p₁ p₂).mp hadj_m₁)
        have hdist_g : (conedOffCayleyGraph S H).dist (.inr c₀) (.inl g) ≤ 4 * δ + 2 :=
          hwM ▸ walk_getVert_dist_cone_le hS_gen hδ k h hav hmin M (hw_eq ▸ hM_le)
        obtain ⟨x, hx_proj⟩ := exists_mem_coneProj hconn c₀ (z := .inl g) Sum.inl_ne_inr
        have hx_mem : x ∈ H k := by simpa using QuotientGroup.eq.mp (coneProj_adj hx_proj).symm
        let xH : H k := ⟨x, hx_mem⟩; have hcone_eq := coneProj_dist_add_one hx_proj
        let γ_xg := hconn.geodesicWalk (.inl x) (.inl g)
        have hγ_xg_len : γ_xg.length ≤ 4 * δ + 1 := by
          dsimp only [γ_xg]; rw [hconn.geodesicWalk_length]; omega
        have hγ_xg_av : Sum.inr c₀ ∉ γ_xg.support := fun hc_mem ↦ by
          obtain ⟨idx, hget, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc_mem
          have hd2 := (hconn.isGeodesic_geodesicWalk (.inl x) (.inl g)).dist_getVert hidx_le le_rfl
          rw [hget, SimpleGraph.Walk.getVert_length, hconn.geodesicWalk_length] at hd2; omega
        have hih_of : ∀ (y : H k) (wy : (conedOffCayleyGraph S H).Walk (.inl 1) (.inl (y : G))),
            wy.length < m → Sum.inr c₀ ∉ wy.support → y ∈ Subgroup.closure D_k := fun y wy hlt hv ↦
          let hex : ∃ n, hasDetour y n := ⟨wy.length, wy, le_rfl, hv⟩
          ih (Nat.find hex) ((Nat.find_min' hex ⟨wy, le_rfl, hv⟩).trans_lt hlt)
            y (Nat.find_spec hex) (fun _ hm' ↦ Nat.find_min hex hm')
        have hxH_cl : xH ∈ Subgroup.closure D_k := hih_of xH
          (((w.take M).copy rfl hwM).append γ_xg.reverse)
          (by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
                SimpleGraph.Walk.take_length, SimpleGraph.Walk.length_reverse,
                min_eq_left (hw_eq ▸ hM_le)]; omega)
          (fun hm1 ↦ (mem_support_of_mem_append hm1).elim
            (fun hma ↦ hav ((w.isSubwalk_take M).support_subset
              (by rwa [SimpleGraph.Walk.support_copy] at hma)))
            (fun hmb ↦ hγ_xg_av
              (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmb)))
        have hφ_c₀ : conedOffLeftMulIso S H x⁻¹ (.inr c₀) = .inr c₀ := by
          rw [conedOffLeftMulIso_apply_inr]; refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
          change ((x⁻¹ * 1 : G) : G ⧸ H k) = ((1 : G) : G ⧸ H k)
          rw [mul_one]; exact QuotientGroup.eq.mpr (by simpa using hx_mem)
        have hφ₁ : (conedOffLeftMulIso S H x⁻¹).toHom (.inl x) = .inl 1 := by simp
        have hφ₂ : (conedOffLeftMulIso S H x⁻¹).toHom (.inl (h : G)) =
            .inl ((xH⁻¹ * h : H k) : G) := by simp [xH]
        have hxinv_cl : xH⁻¹ * h ∈ Subgroup.closure D_k := hih_of (xH⁻¹ * h)
          (((γ_xg.append ((w.drop M).copy hwM rfl)).map (conedOffLeftMulIso S H x⁻¹).toHom).copy
            hφ₁ hφ₂) (by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
              SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
              SimpleGraph.Walk.drop_length, hw_eq]; omega) (fun hm2 ↦ by
            rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hm2
            obtain ⟨u, hu_mem, hu_eq⟩ := List.mem_map.mp hm2
            rcases (conedOffLeftMulIso S H x⁻¹).injective (hu_eq.trans hφ_c₀.symm) with rfl
            exact (mem_support_of_mem_append hu_mem).elim hγ_xg_av fun hmb ↦
              hav ((w.isSubwalk_drop M).support_subset
                (by rwa [SimpleGraph.Walk.support_copy] at hmb)))
        simpa using mul_mem hxH_cl hxinv_cl
  have hex₀ : ∃ m, hasDetour h₀ m := exists_detour_walk hS_gen k h₀
  exact h_ind (Nat.find hex₀) h₀ (Nat.find_spec hex₀) (fun _ hm' ↦ Nat.find_min hex₀ hm')

/-- Simplified characterization of Bowditch relative hyperbolicity dropping the redundant peripheral
finite-generation hypothesis `∀ k, Group.FG (H k)`: `(G, H)` is relatively hyperbolic if and only
if `κ` is finite and there exists a finite generating subset `S ⊆ G` whose coned-off Cayley graph
is Rips hyperbolic and fine. -/
theorem isRelativelyHyperbolic_iff_exists_conedOff_isRipsHyperbolic_isFine {G : Type*} [Group G]
    {κ : Type*} {H : κ → Subgroup G} : IsRelativelyHyperbolic G H ↔
      Finite κ ∧ ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
        (conedOffCayleyGraph S H).IsRipsHyperbolic ∧ (conedOffCayleyGraph S H).IsFine := by
  rw [isRelativelyHyperbolic_iff]
  refine ⟨fun ⟨hfin, _, S, h1, h2, h3, h4⟩ ↦ ⟨hfin, S, h1, h2, h3, h4⟩, ?_⟩
  rintro ⟨hfin, S, hS_fin, hS_gen, hrips, hfine⟩
  exact ⟨hfin, fg_peripheral_of_conedOff_isRipsHyperbolic_isFine hS_gen hrips hfine,
    S, hS_fin, hS_gen, hrips, hfine⟩

end PeripheralFG

/-! ### 2. Relative Cayley Graph and Quasi-Isometry Comparison -/

section RelativeCayleyGraph

variable {G : Type*} [Group G]

/-- The **relative Cayley graph** $\Gamma_{\mathrm{rel}}(G, X, \{H_k\}_{k \in \kappa})$ on vertex
type `G` is the undirected simple multiplicative Cayley graph with respect to
`X ∪ ⋃ k : κ, (H k : Set G)`. -/
def relCayleyGraph (X : Set G) {κ : Type*} (H : κ → Subgroup G) : SimpleGraph G :=
  SimpleGraph.mulCayley (X ∪ ⋃ k : κ, (H k : Set G))

/-- Definitional unfolding of `Group.relCayleyGraph`. -/
theorem relCayleyGraph_def (X : Set G) {κ : Type*} (H : κ → Subgroup G) :
    relCayleyGraph X H = SimpleGraph.mulCayley (X ∪ ⋃ k : κ, (H k : Set G)) := rfl

/-- Adjacency characterization in `Group.relCayleyGraph X H`: distinct `g₁, g₂ : G` are adjacent
if and only if `g₁⁻¹ * g₂ ∈ X`, `g₂⁻¹ * g₁ ∈ X`, or `g₁⁻¹ * g₂ ∈ H k` for some `k : κ`. -/
@[simp, grind =] theorem relCayleyGraph_adj_iff (X : Set G) {κ : Type*} (H : κ → Subgroup G)
    (g₁ g₂ : G) : (relCayleyGraph X H).Adj g₁ g₂ ↔
      g₁ ≠ g₂ ∧ (g₁⁻¹ * g₂ ∈ X ∨ g₂⁻¹ * g₁ ∈ X ∨ ∃ k : κ, g₁⁻¹ * g₂ ∈ H k) := by
  rw [relCayleyGraph_def, SimpleGraph.mulCayley_adj]
  simp only [Set.mem_union, Set.mem_iUnion, SetLike.mem_coe]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ((hx | ⟨k, hk⟩) | (hy | ⟨k, hk⟩))
    exacts [Or.inl hx, Or.inr (Or.inr ⟨k, hk⟩), Or.inr (Or.inl hy),
      Or.inr (Or.inr ⟨k, by simpa using inv_mem hk⟩)]
  · rintro (hx | hy | ⟨k, hk⟩)
    exacts [Or.inl (Or.inl hx), Or.inr (Or.inl hy), Or.inl (Or.inr ⟨k, hk⟩)]

/-- Whenever `X` generates `G`, the relative Cayley graph `Group.relCayleyGraph X H` is
connected. -/
theorem connected_relCayleyGraph {X : Set G} (hX : Subgroup.closure X = ⊤) {κ : Type*}
    (H : κ → Subgroup G) : (relCayleyGraph X H).Connected :=
  connected_mulCayley (eq_top_iff.mpr (hX ▸ Subgroup.closure_mono Set.subset_union_left))

/-- Left multiplication by `z : G` as a graph automorphism of `Group.relCayleyGraph X H`. -/
def relCayleyLeftMulIso (X : Set G) {κ : Type*} (H : κ → Subgroup G) (z : G) :
    relCayleyGraph X H ≃g relCayleyGraph X H where
  toFun := (z * ·); invFun := (z⁻¹ * ·); left_inv := inv_mul_cancel_left z
  right_inv := mul_inv_cancel_left z; map_rel_iff' := by simp [relCayleyGraph_adj_iff, mul_assoc]

/-- Definitional unfolding of `Group.relCayleyLeftMulIso`. -/
theorem relCayleyLeftMulIso_def (X : Set G) {κ : Type*} (H : κ → Subgroup G) (z : G) :
    (relCayleyLeftMulIso X H z : G → G) = (z * ·) := rfl

@[simp, grind =] theorem relCayleyLeftMulIso_apply (X : Set G) {κ : Type*} (H : κ → Subgroup G)
    (z g : G) : relCayleyLeftMulIso X H z g = z * g := rfl

@[simp, grind =] theorem relCayleyLeftMulIso_symm_apply (X : Set G) {κ : Type*} (H : κ → Subgroup G)
    (z g : G) : (relCayleyLeftMulIso X H z).symm g = z⁻¹ * g := rfl

/-- Left-multiplication invariance of shortest-walk distance in `Group.relCayleyGraph X H`. -/
@[simp, grind =] theorem relCayleyGraph_dist_mul_left (X : Set G) {κ : Type*} (H : κ → Subgroup G)
    (z g₁ g₂ : G) : (relCayleyGraph X H).dist (z * g₁) (z * g₂) = (relCayleyGraph X H).dist g₁ g₂ :=
  (relCayleyLeftMulIso X H z).dist_eq g₁ g₂

/-- The shortest-walk distance in `Group.relCayleyGraph X H` is bounded above by the word metric
`Group.signedWordDist X` whenever `X` generates `G`. -/
theorem relCayleyGraph_dist_le_signedWordDist {X : Set G} (hX : Subgroup.closure X = ⊤)
    {κ : Type*} (H : κ → Subgroup G) (g₁ g₂ : G) :
    (relCayleyGraph X H).dist g₁ g₂ ≤ signedWordDist X g₁ g₂ := by
  let hom : SimpleGraph.mulCayley X →g relCayleyGraph X H :=
    ⟨id, fun {a b} h ↦ (relCayleyGraph_adj_iff X H a b).mpr <|
      let ⟨hne, h'⟩ := (SimpleGraph.mulCayley_adj X a b).mp h
      ⟨hne, h'.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
  exact (SimpleGraph.dist_le (((connected_mulCayley hX).geodesicWalk g₁ g₂).map hom)).trans_eq
    (by simp [mulCayley_dist_eq_signedWordDist hX])

/-- Canonical graph isomorphism between `Group.relCayleyGraph X H` and `SimpleGraph.mulCayley X`
when the peripheral index type `κ` is empty. -/
def relCayleyGraphEmptyIso (X : Set G) {κ : Type*} [IsEmpty κ] (H : κ → Subgroup G) :
    relCayleyGraph X H ≃g SimpleGraph.mulCayley X where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {u v} := by rw [SimpleGraph.mulCayley_adj, relCayleyGraph_adj_iff]; simp

@[simp, grind =] theorem relCayleyGraphEmptyIso_apply (X : Set G) {κ : Type*} [IsEmpty κ]
    (H : κ → Subgroup G) (g : G) : relCayleyGraphEmptyIso X H g = g := rfl

private lemma graph_map_dist_le {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (hconn₂ : Γ₂.Connected) (f : V → W) {M : ℕ}
    (hstep : ∀ ⦃a b : V⦄, Γ₁.Adj a b → Γ₂.dist (f a) (f b) ≤ M) :
    ∀ {a b : V} (p : Γ₁.Walk a b), Γ₂.dist (f a) (f b) ≤ M * p.length
  | _, _, .nil => by simp
  | _, _, .cons (u := u) (v := v) (w := w) hadj q => by
    have := hconn₂.dist_triangle (u := f u) (v := f v) (w := f w)
    have := hstep hadj; have := graph_map_dist_le hconn₂ f hstep q
    simp only [SimpleGraph.Walk.length_cons, Nat.mul_succ]; omega

private lemma conedOff_dist_inl_le_mul_relCayley_dist {X S : Set G}
    (hX_gen : Subgroup.closure X = ⊤) (hS_gen : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {M : ℕ} (hM_pos : 2 ≤ M)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) (g₁ g₂ : G) :
    (conedOffCayleyGraph S H).dist (.inl g₁) (.inl g₂) ≤ M * (relCayleyGraph X H).dist g₁ g₂ := by
  simpa using graph_map_dist_le (connected_conedOffCayleyGraph hS_gen H) Sum.inl (M := M)
    (fun a b hadj ↦ by
      obtain ⟨_, hx | hy | ⟨k, hk⟩⟩ := (relCayleyGraph_adj_iff X H a b).mp hadj
      · exact (conedOffCayleyGraph_dist_inl_le_signedWordDist hS_gen H a b).trans (hX_le _ hx)
      · exact (conedOffCayleyGraph_dist_inl_le_signedWordDist hS_gen H a b).trans
          ((signedWordDist_comm S a b).le.trans (hX_le _ hy))
      · exact ((mul_inv_cancel_left a b) ▸ conedOffCayleyGraph_dist_inl_mul_mem_le_two S H a
          hk).trans hM_pos) ((connected_relCayleyGraph hX_gen H).geodesicWalk g₁ g₂)

private lemma relCayley_dist_le_mul_conedOff_dist {X S : Set G}
    (hX_gen : Subgroup.closure X = ⊤) (hS_gen : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {N : ℕ} (hN_pos : 1 ≤ N)
    (hS_le : ∀ s ∈ S, signedWordLength X s ≤ N) (g₁ g₂ : G) :
    (relCayleyGraph X H).dist g₁ g₂ ≤ N * (conedOffCayleyGraph S H).dist (.inl g₁) (.inl g₂) := by
  let proj : G ⊕ (Σ k : κ, G ⧸ H k) → G | .inl g => g | .inr c => cosetRep H c
  have hcos_step : ∀ (a : G) (c : Σ k : κ, G ⧸ H k), (a : G ⧸ H c.1) = c.2 →
      (relCayleyGraph X H).dist a (cosetRep H c) ≤ N := fun a c hcos ↦ by
    by_cases hab : a = cosetRep H c
    · simp [hab]
    · exact (SimpleGraph.dist_le ((relCayleyGraph_adj_iff X H _ _).mpr
        ⟨hab, Or.inr (Or.inr ⟨c.1, QuotientGroup.eq.mp (hcos.trans
          (cosetRep_mk H c).symm)⟩)⟩).toWalk).trans hN_pos
  simpa [proj] using graph_map_dist_le (connected_relCayleyGraph hX_gen H) proj (M := N)
    (fun u v hadj ↦ by cases u with
      | inl a => cases v with
        | inl b =>
          obtain ⟨_, hs | hs'⟩ := (conedOffCayleyGraph_adj_inl_inl S H a b).mp hadj
          · exact (relCayleyGraph_dist_le_signedWordDist hX_gen H a b).trans (hS_le _ hs)
          · exact (relCayleyGraph_dist_le_signedWordDist hX_gen H a b).trans
              ((signedWordDist_comm X a b).le.trans (hS_le _ (by simpa using hs')))
        | inr c => exact hcos_step a c ((conedOffCayleyGraph_adj_inl_inr S H a c).mp hadj)
      | inr c => cases v with
        | inl b => rw [SimpleGraph.dist_comm]
                   exact hcos_step b c ((conedOffCayleyGraph_adj_inr_inl S H c b).mp hadj)
        | inr d => exact False.elim ((conedOffCayleyGraph_adj_inr_inr S H c d).mp hadj))
    ((connected_conedOffCayleyGraph hS_gen H).geodesicWalk (.inl g₁) (.inl g₂))

private lemma nat_bilip_to_real_qi {L : ℕ} (hL1 : 1 ≤ L) {C : ℝ} (hC : 0 ≤ C) {a b : ℕ}
    (hup : b ≤ L * a) (hlo : a ≤ L * b) :
    ((L : ℝ))⁻¹ * (a : ℝ) - C ≤ (b : ℝ) ∧ (b : ℝ) ≤ (L : ℝ) * (a : ℝ) + C := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hup' : (b : ℝ) ≤ (L : ℝ) * (a : ℝ) := by exact_mod_cast hup
  have hlo' : (a : ℝ) ≤ (L : ℝ) * (b : ℝ) := by exact_mod_cast hlo
  have hdiv := (mul_le_mul_of_nonneg_left hlo' (inv_nonneg.mpr hL_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hL_pos.ne' _)
  exact ⟨by linarith, by linarith⟩

/-- For any finite generating sets `X, S ⊆ G`, the left-equivariant vertex inclusion
`Sum.inl : G → G ⊕ Σ k : κ, G ⧸ H k` is a quasi-isometry from `Group.relCayleyGraph X H` to
`Group.conedOffCayleyGraph S H`. -/
theorem exists_isQuasiIsometry_inl_relCayley_to_conedOff {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤) {κ : Type*} (H : κ → Subgroup G) :
    ∃ (L C : ℝ), @Metric.IsQuasiIsometry G (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_relCayleyGraph hX_gen H).metricSpace.toPseudoMetricSpace
        (connected_conedOffCayleyGraph hS_gen H).metricSpace.toPseudoMetricSpace L C Sum.inl ∧
      ∀ z g : G, (Sum.inl (z * g) : G ⊕ Σ k : κ, G ⧸ H k) =
        conedOffLeftMulIso S H z (Sum.inl g) := by
  classical
  let M : ℕ := max 2 (hX_fin.toFinset.sup (signedWordLength S))
  let N : ℕ := max 1 (hS_fin.toFinset.sup (signedWordLength X)); let L_nat : ℕ := max M N
  have hL1 : 1 ≤ L_nat := (le_max_left 1 _ : 1 ≤ N).trans (le_max_right M N)
  have hX_le : ∀ x ∈ X, signedWordLength S x ≤ M := fun x hx ↦
    (Finset.le_sup (f := signedWordLength S) (hX_fin.mem_toFinset.mpr hx)).trans (le_max_right _ _)
  have hS_le : ∀ s ∈ S, signedWordLength X s ≤ N := fun s hs ↦
    (Finset.le_sup (f := signedWordLength X) (hS_fin.mem_toFinset.mpr hs)).trans (le_max_right _ _)
  let hconn_rel := connected_relCayleyGraph hX_gen H
  let hconn_cone := connected_conedOffCayleyGraph hS_gen H
  refine ⟨(L_nat : ℝ), 1, ?_, fun _ _ ↦ rfl⟩
  rw [@Metric.isQuasiIsometry_iff _ _ hconn_rel.metricSpace.toPseudoMetricSpace
    hconn_cone.metricSpace.toPseudoMetricSpace,
    @Metric.isQuasiIsometricEmbedding_iff _ _ hconn_rel.metricSpace.toPseudoMetricSpace
      hconn_cone.metricSpace.toPseudoMetricSpace]
  refine ⟨⟨by exact_mod_cast hL1, zero_le_one, fun g₁ g₂ ↦ ?_⟩, fun y ↦ ?_⟩
  · rw [hconn_rel.metricSpace_dist_eq, hconn_cone.metricSpace_dist_eq]
    exact nat_bilip_to_real_qi hL1 zero_le_one
      ((conedOff_dist_inl_le_mul_relCayley_dist hX_gen hS_gen H
        (le_max_left 2 _) hX_le g₁ g₂).trans (Nat.mul_le_mul_right _ (le_max_left M N)))
      ((relCayley_dist_le_mul_conedOff_dist hX_gen hS_gen H
        (le_max_left 1 _) hS_le g₁ g₂).trans (Nat.mul_le_mul_right _ (le_max_right M N)))
  · cases y with
    | inl g => exact ⟨g, by rw [hconn_cone.metricSpace_dist_eq]; simp⟩
    | inr c => obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.2
               have hadj : (conedOffCayleyGraph S H).Adj (.inl g) (.inr c) := hg
               exact ⟨g, by rw [hconn_cone.metricSpace_dist_eq]
                            exact_mod_cast SimpleGraph.dist_le hadj.toWalk⟩

/-- Generator-change bi-Lipschitz equivalence (`(L, 0)`-quasi-isometry) for relative Cayley
graphs: for any two finite generating sets `X₁, X₂ ⊆ G`, the identity map on `G` is an
`(L, 0)`-quasi-isometry between `Group.relCayleyGraph X₁ H` and `Group.relCayleyGraph X₂ H`. -/
theorem exists_isQuasiIsometry_id_relCayleyGraph {X₁ X₂ : Set G}
    (hX₁_fin : X₁.Finite) (hX₁_gen : Subgroup.closure X₁ = ⊤)
    (hX₂_fin : X₂.Finite) (hX₂_gen : Subgroup.closure X₂ = ⊤) {κ : Type*} (H : κ → Subgroup G) :
    ∃ L : ℝ, 1 ≤ L ∧ @Metric.IsQuasiIsometry G G
      (connected_relCayleyGraph hX₁_gen H).metricSpace.toPseudoMetricSpace
      (connected_relCayleyGraph hX₂_gen H).metricSpace.toPseudoMetricSpace L 0 id := by
  classical
  let L_nat : ℕ := max 1
    (max (hX₁_fin.toFinset.sup (signedWordLength X₂)) (hX₂_fin.toFinset.sup (signedWordLength X₁)))
  have hL1 : 1 ≤ L_nat := le_max_left _ _
  have htransfer : ∀ {A B : Set G} (hA : Subgroup.closure A = ⊤) (hB : Subgroup.closure B = ⊤),
      (∀ a ∈ A, signedWordLength B a ≤ L_nat) → ∀ g₁ g₂ : G,
        (relCayleyGraph B H).dist g₁ g₂ ≤ L_nat * (relCayleyGraph A H).dist g₁ g₂ :=
    fun hA hB hAB g₁ g₂ ↦ by
      simpa using graph_map_dist_le (connected_relCayleyGraph hB H) id (M := L_nat)
        (fun u v hadj ↦ by
          obtain ⟨hne, ha | ha' | ⟨k, hk⟩⟩ := (relCayleyGraph_adj_iff _ H u v).mp hadj
          · exact (relCayleyGraph_dist_le_signedWordDist hB H u v).trans (hAB _ ha)
          · exact (relCayleyGraph_dist_le_signedWordDist hB H u v).trans
              ((signedWordDist_comm _ u v).le.trans (hAB _ ha'))
          · exact (SimpleGraph.dist_le ((relCayleyGraph_adj_iff _ H u v).mpr
              ⟨hne, Or.inr (Or.inr ⟨k, hk⟩)⟩).toWalk).trans hL1)
        ((connected_relCayleyGraph hA H).geodesicWalk g₁ g₂)
  have h12 : ∀ x ∈ X₁, signedWordLength X₂ x ≤ L_nat := fun x hx ↦
    (Finset.le_sup (f := signedWordLength X₂) (hX₁_fin.mem_toFinset.mpr hx)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have h21 : ∀ x ∈ X₂, signedWordLength X₁ x ≤ L_nat := fun x hx ↦
    (Finset.le_sup (f := signedWordLength X₁) (hX₂_fin.mem_toFinset.mpr hx)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let hconn₁ := connected_relCayleyGraph hX₁_gen H; let hconn₂ := connected_relCayleyGraph hX₂_gen H
  have hL_real : (1 : ℝ) ≤ (L_nat : ℝ) := by exact_mod_cast hL1
  refine ⟨(L_nat : ℝ), hL_real, ?_⟩
  rw [@Metric.isQuasiIsometry_iff _ _ hconn₁.metricSpace.toPseudoMetricSpace
    hconn₂.metricSpace.toPseudoMetricSpace,
    @Metric.isQuasiIsometricEmbedding_iff _ _ hconn₁.metricSpace.toPseudoMetricSpace
      hconn₂.metricSpace.toPseudoMetricSpace]
  refine ⟨⟨hL_real, le_rfl, fun g₁ g₂ ↦ ?_⟩, fun y ↦ ⟨y, by simp⟩⟩
  rw [id_eq, id_eq, hconn₁.metricSpace_dist_eq, hconn₂.metricSpace_dist_eq]
  exact nat_bilip_to_real_qi hL1 le_rfl
    (htransfer hX₁_gen hX₂_gen h12 g₁ g₂) (htransfer hX₂_gen hX₁_gen h21 g₁ g₂)

end RelativeCayleyGraph

/-! ### 3. Osin's Word-Metric Slim-Triangle Theorem and Witnesses -/

section WordMetricSlimTriangles

variable {G : Type*} [Group G]

private lemma walk_getVert_append_left {V : Type*} {Γ : SimpleGraph V} {u v w : V}
    (p : Γ.Walk u v) (q : Γ.Walk v w) {t : ℕ} (ht : t ≤ p.length) :
    (p.append q).getVert t = p.getVert t := by
  rw [SimpleGraph.Walk.getVert_append]; split_ifs with hlt
  · rfl
  · rw [show t = p.length by omega, Nat.sub_self, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length]

private lemma walk_getVert_append_right {V : Type*} {Γ : SimpleGraph V} {u v w : V}
    (p : Γ.Walk u v) (q : Γ.Walk v w) {t : ℕ} (ht : p.length ≤ t) :
    (p.append q).getVert t = q.getVert (t - p.length) := by
  rw [SimpleGraph.Walk.getVert_append]; split_ifs <;> [omega; rfl]

private lemma conedOff_geod_cone_nbrs {S : Set G} {κ : Type*} {H : κ → Subgroup G}
    {a b : G} {γ : (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)}
    {t : ℕ} (ht : t < γ.length) {c : Σ k : κ, G ⧸ H k} (hct : γ.getVert t = .inr c) :
    ∃ (x y : G) (_ : (x : G ⧸ H c.1) = c.2) (_ : (y : G ⧸ H c.1) = c.2),
      0 < t ∧ γ.getVert (t - 1) = .inl x ∧ γ.getVert (t + 1) = .inl y := by
  have ht_pos : 0 < t := by
    by_contra h0; rw [show t = 0 by omega, SimpleGraph.Walk.getVert_zero] at hct
    exact Sum.inl_ne_inr hct
  have ha1 := γ.adj_getVert_succ (by omega : t - 1 < γ.length)
  have ha2 := γ.adj_getVert_succ ht; rw [show t - 1 + 1 = t by omega, hct] at ha1; rw [hct] at ha2
  rcases hx_eq : γ.getVert (t - 1) with x | c₁
  · rcases hy_eq : γ.getVert (t + 1) with y | c₂
    · rw [hx_eq] at ha1; rw [hy_eq] at ha2
      exact ⟨x, y, (conedOffCayleyGraph_adj_inl_inr S H x c).mp ha1,
        (conedOffCayleyGraph_adj_inr_inl S H c y).mp ha2, ht_pos, rfl, rfl⟩
    · rw [hy_eq] at ha2; exact False.elim ((conedOffCayleyGraph_adj_inr_inr S H c c₂).mp ha2)
  · rw [hx_eq] at ha1; exact False.elim ((conedOffCayleyGraph_adj_inr_inr S H c₁ c).mp ha1)

private lemma conedOff_geod_cone_proj {S : Set G} {κ : Type*} {H : κ → Subgroup G}
    {a b : G} {γ : (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)} (hγ : γ.IsGeodesic)
    {t : ℕ} (ht : t < γ.length) {c : Σ k : κ, G ⧸ H k} (hct : γ.getVert t = .inr c)
    {x y : G} (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2)
    (ht_pos : 0 < t) (hpre : γ.getVert (t - 1) = .inl x) (hsuf : γ.getVert (t + 1) = .inl y) :
    x ∈ ConeProj S H c (.inl a) ∧ y ∈ ConeProj S H c (.inl b) := by
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
  · have h1 := hγ.dist_getVert (Nat.zero_le (t - 1)) (by omega)
    have h2 := hγ.dist_getVert (Nat.zero_le t) ht.le
    rw [SimpleGraph.Walk.getVert_zero, hpre, Nat.sub_zero, SimpleGraph.dist_comm] at h1
    rw [SimpleGraph.Walk.getVert_zero, hct, Nat.sub_zero, SimpleGraph.dist_comm] at h2; omega
  · have h1 := hγ.dist_getVert (i := t + 1) (j := γ.length) (by omega) le_rfl
    have h2 := hγ.dist_getVert (i := t) (j := γ.length) ht.le le_rfl
    rw [SimpleGraph.Walk.getVert_length, hsuf] at h1
    rw [SimpleGraph.Walk.getVert_length, hct] at h2; omega

private noncomputable def liftRelStep {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {a b : G} (_hadj : (relCayleyGraph X H).Adj a b) :
    (conedOffCayleyGraph S H).Walk (.inl a) (.inl b) := by
  classical
  by_cases hper : ∃ k : κ, a⁻¹ * b ∈ H k
  · let c : Σ k : κ, G ⧸ H k := ⟨hper.choose, (a : G ⧸ H hper.choose)⟩
    exact .cons (show (conedOffCayleyGraph S H).Adj (.inl a) (.inr c) from rfl)
      (.cons (show (conedOffCayleyGraph S H).Adj (.inr c) (.inl b) from
        (QuotientGroup.eq.mpr hper.choose_spec).symm) .nil)
  · exact ((connected_mulCayley hS).geodesicWalk a b).map ⟨Sum.inl, fun {u v} h ↦
      (conedOffCayleyGraph_adj_inl_inl S H u v).mpr ((SimpleGraph.mulCayley_adj S u v).mp h)⟩

private lemma liftRelStep_length_le {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {M : ℕ} (hM2 : 2 ≤ M)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) {a b : G} (hadj : (relCayleyGraph X H).Adj a b) :
    (liftRelStep hS H hadj).length ≤ M := by
  classical
  dsimp only [liftRelStep]; split_ifs with hper
  · exact hM2
  · rw [SimpleGraph.Walk.length_map, (connected_mulCayley hS).geodesicWalk_length,
      mulCayley_dist_eq_signedWordDist hS]
    obtain ⟨_, hx | hy | hper'⟩ := (relCayleyGraph_adj_iff X H a b).mp hadj
    exacts [hX_le _ hx, (signedWordDist_comm S a b).le.trans (hX_le _ hy), absurd hper' hper]

private lemma liftRelStep_inr_mem {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {a b : G} (hadj : (relCayleyGraph X H).Adj a b)
    {c : Σ k : κ, G ⧸ H k} (hc : Sum.inr c ∈ (liftRelStep hS H hadj).support) :
    (a : G ⧸ H c.1) = c.2 ∧ (b : G ⧸ H c.1) = c.2 := by
  classical
  dsimp only [liftRelStep] at hc; split_ifs at hc with hper
  · change Sum.inr c ∈ [.inl a, .inr ⟨hper.choose, (a : G ⧸ H hper.choose)⟩, .inl b] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h1 | h2 | h3
    · exact False.elim (Sum.inr_ne_inl h1)
    · rcases c with ⟨k, q⟩; rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h2) with ⟨rfl, hq⟩
      have hq' : (a : G ⧸ H hper.choose) = q := (eq_of_heq hq).symm
      exact ⟨hq', (QuotientGroup.eq.mpr hper.choose_spec).symm.trans hq'⟩
    · exact False.elim (Sum.inr_ne_inl h3)
  · rw [SimpleGraph.Walk.support_map, List.mem_map] at hc
    obtain ⟨_, _, hx⟩ := hc; exact False.elim (Sum.inl_ne_inr hx)

private noncomputable def liftRelWalk {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) :
    ∀ {a b : G}, (relCayleyGraph X H).Walk a b → (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)
  | _, _, .nil => .nil
  | _, _, .cons hadj w => (liftRelStep hS H hadj).append (liftRelWalk hS H w)

private lemma liftRelWalk_support_inl_mem {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) : ∀ {a b : G} (w : (relCayleyGraph X H).Walk a b) {g : G},
      g ∈ w.support → Sum.inl g ∈ (liftRelWalk hS H w).support
  | _, _, .nil, _, hg => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hg; subst hg; simp [liftRelWalk]
  | _, _, .cons hadj w, _, hg => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hg
    dsimp only [liftRelWalk]; rw [SimpleGraph.Walk.support_append]
    rcases hg with rfl | hg'
    · exact List.mem_append_left _ (liftRelStep hS H hadj).start_mem_support
    · have hm := liftRelWalk_support_inl_mem hS H w hg'
      cases hsupp : (liftRelWalk hS H w).support with
      | nil => simp [hsupp] at hm
      | cons z zs =>
        rw [hsupp, List.mem_cons] at hm; rcases hm with hgz | htl
        · have h0 := (liftRelWalk hS H w).getVert_eq_support_getElem (n := 0) (Nat.zero_le _)
          simp only [SimpleGraph.Walk.getVert_zero, hsupp, List.getElem_cons_zero] at h0
          rw [hgz, ← h0]; exact List.mem_append_left _ (liftRelStep hS H hadj).end_mem_support
        · exact List.mem_append_right _ (by simp [htl])

private lemma liftRelWalk_dist_to_orig_le {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {M : ℕ} (hM2 : 2 ≤ M)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) :
    ∀ {a b : G} (w : (relCayleyGraph X H).Walk a b) {z : G ⊕ Σ k : κ, G ⧸ H k},
      z ∈ (liftRelWalk hS H w).support →
      ∃ g ∈ w.support, (conedOffCayleyGraph S H).dist z (.inl g) ≤ M
  | a, _, .nil, z, hz => by
    simp only [liftRelWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨a, by simp, by simp⟩
  | a, _, .cons hadj w, z, hz => by
    rcases mem_support_of_mem_append hz with h1 | h2
    · obtain ⟨i, hget, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1
      refine ⟨a, by simp, ?_⟩; rw [SimpleGraph.dist_comm, ← hget]
      have := SimpleGraph.dist_le ((liftRelStep hS H hadj).take i)
      rw [SimpleGraph.Walk.take_length] at this
      have := liftRelStep_length_le hS H hM2 hX_le hadj; omega
    · obtain ⟨g, hg, hd⟩ := liftRelWalk_dist_to_orig_le hS H hM2 hX_le w h2
      exact ⟨g, List.mem_cons_of_mem a hg, hd⟩

private lemma liftRelWalk_inr_find_step {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {c : Σ k : κ, G ⧸ H k} :
    ∀ {a b : G} (w : (relCayleyGraph X H).Walk a b), Sum.inr c ∈ (liftRelWalk hS H w).support →
      ∃ i < w.length, (w.getVert i : G ⧸ H c.1) = c.2 ∧ (w.getVert (i + 1) : G ⧸ H c.1) = c.2
  | _, _, .nil, hc => by simp [liftRelWalk] at hc
  | _, _, .cons hadj rest, hc => (mem_support_of_mem_append hc).elim
    (fun h1 ↦ let ⟨hx, hy⟩ := liftRelStep_inr_mem hS H hadj h1; ⟨0, by simp, hx, by simpa using hy⟩)
    (fun h2 ↦ let ⟨j, hj, h1, h2⟩ := liftRelWalk_inr_find_step hS H rest h2
      ⟨j + 1, by simpa using Nat.succ_lt_succ hj, h1, h2⟩)

private lemma relCayley_geod_coset_diff_le_one {X : Set G} {κ : Type*} {H : κ → Subgroup G}
    {a b : G} {w : (relCayleyGraph X H).Walk a b} (hw : w.IsGeodesic) {c : Σ k : κ, G ⧸ H k}
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length)
    (hi : (w.getVert i : G ⧸ H c.1) = c.2) (hjc : (w.getVert j : G ⧸ H c.1) = c.2) :
    j - i ≤ 1 := by
  have hd := hw.dist_getVert hij hj
  by_cases heq : w.getVert i = w.getVert j
  · rw [heq, SimpleGraph.dist_self] at hd; omega
  · have h1 : (relCayleyGraph X H).dist (w.getVert i) (w.getVert j) = 1 :=
      (SimpleGraph.dist_eq_one_iff_adj (G := relCayleyGraph X H)).mpr
        ((relCayleyGraph_adj_iff X H _ _).mpr
          ⟨heq, Or.inr (Or.inr ⟨c.1, QuotientGroup.eq.mp (hi.trans hjc.symm)⟩)⟩)
    omega

private lemma liftRelWalk_inr_unique_step {X S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {a b : G} {w : (relCayleyGraph X H).Walk a b}
    (hw : w.IsGeodesic) {c : Σ k : κ, G ⧸ H k} (hc : Sum.inr c ∈ (liftRelWalk hS H w).support) :
    ∃ (u₁ : G) (w₁ : (relCayleyGraph X H).Walk a u₁), u₁ ∈ w.support ∧
      (u₁ : G ⧸ H c.1) = c.2 ∧ w₁.IsGeodesic ∧ Sum.inr c ∉ (liftRelWalk hS H w₁).support := by
  obtain ⟨i, hi_lt, hi_c, hi1_c⟩ := liftRelWalk_inr_find_step hS H w hc
  refine ⟨w.getVert i, w.take i, w.getVert_mem_support i, hi_c, hw.subwalk (w.isSubwalk_take i),
    fun hmem ↦ ?_⟩
  obtain ⟨t, ht_lt, ht1, _⟩ := liftRelWalk_inr_find_step hS H (w.take i) hmem
  rw [SimpleGraph.Walk.take_length, min_eq_left hi_lt.le] at ht_lt
  rw [SimpleGraph.Walk.take_getVert, min_eq_right ht_lt.le] at ht1
  have := relCayley_geod_coset_diff_le_one hw (i := t) (j := i + 1) (by omega) (by omega) ht1 hi1_c
  omega

private lemma liftRelWalk_sub_len {X S : Set G} (hS_gen : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {M : ℕ} (hM2 : 2 ≤ M)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) :
    ∀ {u v : G} (p : (relCayleyGraph X H).Walk u v) (i' j' : ℕ),
      i' ≤ j' → j' ≤ (liftRelWalk hS_gen H p).length →
        ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ p.length ∧
          (conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H p).getVert i')
            (.inl (p.getVert k₁)) ≤ M ∧
          (conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H p).getVert j')
            (.inl (p.getVert k₂)) ≤ M ∧ j' - i' ≤ M * (k₂ - k₁) + 2 * M
  | _, _, .nil, i', j', hij', hj' => by
    simp only [liftRelWalk, SimpleGraph.Walk.length_nil, Nat.le_zero] at hj'
    obtain rfl : i' = 0 := by omega
    subst hj'; exact ⟨0, 0, le_rfl, le_rfl, by simp [liftRelWalk], by simp [liftRelWalk], by omega⟩
  | _, _, .cons hadj rest, i', j', hij', hj' => by
    have hs_len := liftRelStep_length_le hS_gen H hM2 hX_le hadj
    have hlen_eq : (liftRelWalk hS_gen H (.cons hadj rest)).length =
        (liftRelStep hS_gen H hadj).length + (liftRelWalk hS_gen H rest).length :=
      SimpleGraph.Walk.length_append _ _
    have hpref : ∀ t ≤ (liftRelStep hS_gen H hadj).length,
        (conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H (.cons hadj rest)).getVert t)
          (.inl ((SimpleGraph.Walk.cons hadj rest).getVert 0)) ≤ M := fun t ht ↦ by
      rw [liftRelWalk, walk_getVert_append_left _ _ ht, SimpleGraph.Walk.getVert_zero,
        SimpleGraph.dist_comm]
      have := SimpleGraph.dist_le ((liftRelStep hS_gen H hadj).take t)
      rw [SimpleGraph.Walk.take_length] at this; omega
    by_cases hj_s : j' ≤ (liftRelStep hS_gen H hadj).length
    · exact ⟨0, 0, le_rfl, Nat.zero_le _, hpref i' (hij'.trans hj_s), hpref j' hj_s, by omega⟩
    · by_cases hi_s : i' ≤ (liftRelStep hS_gen H hadj).length
      · obtain ⟨k₁, k₂, _, hk₂_le, _, hdk₂, hdiff⟩ := liftRelWalk_sub_len hS_gen H hM2 hX_le rest
          0 (j' - (liftRelStep hS_gen H hadj).length) (Nat.zero_le _) (by omega)
        refine ⟨0, k₂ + 1, Nat.zero_le _, by simpa using Nat.succ_le_succ hk₂_le, hpref i' hi_s,
          by rw [liftRelWalk, walk_getVert_append_right _ _ (by omega)]; simpa using hdk₂, ?_⟩
        have := Nat.mul_le_mul_left M (Nat.sub_le k₂ k₁); rw [Nat.sub_zero, Nat.mul_succ]; omega
      · obtain ⟨k₁, k₂, hk₁₂, hk₂_le, hd₁, hd₂, hdiff⟩ := liftRelWalk_sub_len hS_gen H hM2 hX_le
          rest (i' - (liftRelStep hS_gen H hadj).length)
          (j' - (liftRelStep hS_gen H hadj).length) (by omega) (by omega)
        refine ⟨k₁ + 1, k₂ + 1, Nat.succ_le_succ hk₁₂, by simpa using Nat.succ_le_succ hk₂_le,
          by rw [liftRelWalk, walk_getVert_append_right _ _ (by omega)]; simpa using hd₁,
          by rw [liftRelWalk, walk_getVert_append_right _ _ (by omega)]; simpa using hd₂,
          by rw [Nat.succ_sub_succ_eq_sub]; omega⟩

private lemma liftRelWalk_idx_diff_le {X S : Set G}
    (hX_gen : Subgroup.closure X = ⊤) (hS_gen : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {M N : ℕ} (hM2 : 2 ≤ M) (hN1 : 1 ≤ N)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) (hS_le : ∀ s ∈ S, signedWordLength X s ≤ N)
    {a b : G} {w : (relCayleyGraph X H).Walk a b} (hw : w.IsGeodesic)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ (liftRelWalk hS_gen H w).length) :
    j - i ≤ (M * N) * ((conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert i)
      ((liftRelWalk hS_gen H w).getVert j) + 2 * M) + 2 * M := by
  have hconn := connected_conedOffCayleyGraph hS_gen H
  obtain ⟨k₁, k₂, hk₁₂, hk₂_le, hd₁, hd₂, hdiff⟩ :=
    liftRelWalk_sub_len hS_gen H hM2 hX_le w i j hij hj
  have hrel_dist := hw.dist_getVert hk₁₂ hk₂_le
  have hrel_le := relCayley_dist_le_mul_conedOff_dist hX_gen hS_gen H hN1 hS_le
    (w.getVert k₁) (w.getVert k₂)
  have ht1 := hconn.dist_triangle
    (u := .inl (w.getVert k₁)) (v := (liftRelWalk hS_gen H w).getVert i) (w := .inl (w.getVert k₂))
  have := hconn.dist_triangle (u := (liftRelWalk hS_gen H w).getVert i)
    (v := (liftRelWalk hS_gen H w).getVert j) (w := .inl (w.getVert k₂))
  rw [SimpleGraph.dist_comm (u := .inl (w.getVert k₁))
    (v := (liftRelWalk hS_gen H w).getVert i)] at ht1
  have hcone_lo : (conedOffCayleyGraph S H).dist (.inl (w.getVert k₁)) (.inl (w.getVert k₂)) ≤
      (conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert i)
        ((liftRelWalk hS_gen H w).getVert j) + 2 * M := by omega
  have h1 : M * (k₂ - k₁) ≤ (M * N) * (conedOffCayleyGraph S H).dist
      (.inl (w.getVert k₁)) (.inl (w.getVert k₂)) := by
    rw [← hrel_dist, mul_assoc]; exact Nat.mul_le_mul_left M hrel_le
  have := Nat.mul_le_mul_left (M * N) hcone_lo; omega

private lemma liftRelWalk_isQuasiGeodesic {X S : Set G}
    (hX_gen : Subgroup.closure X = ⊤) (hS_gen : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) {M N : ℕ} (hM2 : 2 ≤ M) (hN1 : 1 ≤ N)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) (hS_le : ∀ s ∈ S, signedWordLength X s ≤ N)
    {a b : G} {w : (relCayleyGraph X H).Walk a b} (hw : w.IsGeodesic) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ (liftRelWalk hS_gen H w).length →
      (((M * N : ℕ) : ℝ))⁻¹ * ((j : ℝ) - (i : ℝ)) - ((4 * M : ℕ) : ℝ) ≤
        ((conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert i)
          ((liftRelWalk hS_gen H w).getVert j) : ℝ) ∧
      ((conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert i)
          ((liftRelWalk hS_gen H w).getVert j) : ℝ) ≤
        ((M * N : ℕ) : ℝ) * ((j : ℝ) - (i : ℝ)) + ((4 * M : ℕ) : ℝ) := by
  intro i j hij hj
  have hK1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ M * N)
  have hKpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := zero_lt_one.trans_le hK1
  obtain ⟨σ, hσ_len, _, _⟩ := walk_slice_geod (liftRelWalk hS_gen H w) hij
  have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
  have hreal_lo : (j : ℝ) - (i : ℝ) ≤
      ((M * N : ℕ) : ℝ) * (((conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert i)
        ((liftRelWalk hS_gen H w).getVert j) : ℝ) + ((2 * M : ℕ) : ℝ)) + ((2 * M : ℕ) : ℝ) := by
    rw [← hcast]; simpa only [Nat.cast_add, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr
      (liftRelWalk_idx_diff_le hX_gen hS_gen H hM2 hN1 hX_le hS_le hw hij hj)
  have hmul := mul_le_mul_of_nonneg_left hreal_lo (inv_nonneg.mpr hKpos.le)
  rw [mul_add, inv_mul_cancel_left₀ hKpos.ne'] at hmul
  have : (((M * N : ℕ) : ℝ))⁻¹ * ((2 * M : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
    have := inv_le_one_of_one_le₀ hK1; have := Nat.cast_nonneg (α := ℝ) (2 * M); nlinarith
  have : ((4 * M : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) + ((2 * M : ℕ) : ℝ) := by push_cast; ring
  have : ((conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert i)
      ((liftRelWalk hS_gen H w).getVert j) : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
    rw [← hcast]; exact_mod_cast (SimpleGraph.dist_le σ).trans hσ_len
  have := sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr hij); have := Nat.cast_nonneg (α := ℝ) (4 * M)
  exact ⟨by linarith, by nlinarith⟩

private lemma dist_coneProj_le_of_notMem_liftRelWalk {κ : Type*} [Finite κ] {X S : Set G}
    (hX_gen : Subgroup.closure X = ⊤) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤)
    {δ M N R₀ : ℕ} (hM2 : 2 ≤ M) (hN1 : 1 ≤ N)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) (hS_le : ∀ s ∈ S, signedWordLength X s ≤ N)
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    (hmorse : ∀ {a b : G} (w : (relCayleyGraph X H).Walk a b), w.IsGeodesic →
      let γ := hrips.connected.geodesicWalk (.inl a) (.inl b)
      ∀ t ≤ γ.length, ∃ s ≤ (liftRelWalk hS_gen H w).length,
        (conedOffCayleyGraph S H).dist (γ.getVert t) ((liftRelWalk hS_gen H w).getVert s) ≤ R₀)
    {a b : G} {w : (relCayleyGraph X H).Walk a b} (hw : w.IsGeodesic)
    {c : Σ k : κ, G ⧸ H k} (hnot : Sum.inr c ∉ (liftRelWalk hS_gen H w).support)
    {x y : G} (hx : x ∈ ConeProj S H c (.inl a)) (hy : y ∈ ConeProj S H c (.inl b)) :
    signedWordDist (S_H c.1) (toPeripheral H c hx.1) (toPeripheral H c hy.1) ≤
      5 * detourBound S H S_H (8 * δ + 6 + 4 * R₀ + (M * N) * (4 * R₀ + 2 + 2 * M) + 2 * M) := by
  have hconn := hrips.connected
  set γ := hconn.geodesicWalk (.inl a) (.inl b); set wL := liftRelWalk hS_gen H w
  have hγ : γ.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inl a) (.inl b)
  let L_det : ℕ := 8 * δ + 6 + 4 * R₀ + (M * N) * (4 * R₀ + 2 + 2 * M) + 2 * M
  by_cases hc_γ : Sum.inr c ∈ γ.support
  · obtain ⟨t, hγt, ht_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc_γ
    have ht_lt_len : t < γ.length := by
      by_contra hge; rw [show t = γ.length by omega, SimpleGraph.Walk.getVert_length] at hγt
      exact Sum.inl_ne_inr hγt
    obtain ⟨x_in, x_out, hx_in_cos, hx_out_cos, ht_pos, hp_eq, hs_eq⟩ :=
      conedOff_geod_cone_nbrs ht_lt_len hγt
    obtain ⟨hx_in_proj, hx_out_proj⟩ :=
      conedOff_geod_cone_proj hγ ht_lt_len hγt hx_in_cos hx_out_cos ht_pos hp_eq hs_eq
    have hbridge : ∀ (t' : ℕ) (_ : t' ≤ γ.length), (t' = 0 ∨ t' = γ.length ∨
          R₀ + 1 ≤ (conedOffCayleyGraph S H).dist (.inr c) (γ.getVert t')) →
        ∃ (s' : ℕ) (_ : s' ≤ wL.length)
          (β : (conedOffCayleyGraph S H).Walk (γ.getVert t') (wL.getVert s')),
          β.length ≤ R₀ ∧ Sum.inr c ∉ β.support := fun t' ht'_le hcase ↦ by
      rcases hcase with rfl | rfl | hfar
      · exact ⟨0, Nat.zero_le _, (SimpleGraph.Walk.nil (u := .inl a)).copy (by simp) (by simp),
          by simp, by simp⟩
      · exact ⟨wL.length, le_rfl, (SimpleGraph.Walk.nil (u := .inl b)).copy (by simp) (by simp),
          by simp, by simp⟩
      · obtain ⟨s', hs'_le, hds'⟩ := hmorse w hw t' ht'_le
        let β := hconn.geodesicWalk (γ.getVert t') (wL.getVert s')
        refine ⟨s', hs'_le, β, by rw [hconn.geodesicWalk_length]; exact hds', fun hcβ ↦ ?_⟩
        obtain ⟨idx, hget, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hcβ
        have hd := (hconn.isGeodesic_geodesicWalk _ _).dist_getVert (Nat.zero_le idx) hidx_le
        rw [SimpleGraph.Walk.getVert_zero, hget, Nat.sub_zero, SimpleGraph.dist_comm] at hd
        have : β.length = (conedOffCayleyGraph S H).dist (γ.getVert t') (wL.getVert s') :=
          hconn.geodesicWalk_length _ _
        have : (conedOffCayleyGraph S H).dist (γ.getVert t') (wL.getVert s') ≤ R₀ := hds'; omega
    let t₁ : ℕ := if R₀ + 1 ≤ t then t - (R₀ + 1) else 0
    let t₂ : ℕ := if t + (R₀ + 1) ≤ γ.length then t + (R₀ + 1) else γ.length
    have ht₁_le : t₁ ≤ t - 1 := by dsimp only [t₁]; split_ifs <;> omega
    have ht₂_ge : t + 1 ≤ t₂ := by dsimp only [t₂]; split_ifs <;> omega
    have ht₂_le : t₂ ≤ γ.length := by dsimp only [t₂]; split_ifs <;> omega
    have ht₁_diff : t - 1 - t₁ ≤ R₀ := by dsimp only [t₁]; split_ifs <;> omega
    have ht₂_diff : t₂ - (t + 1) ≤ R₀ := by dsimp only [t₂]; split_ifs <;> omega
    obtain ⟨s₁', hs₁'_le, β₁, hβ₁_len, hβ₁_not⟩ := hbridge t₁ (by omega) (by
      dsimp only [t₁]; split_ifs with h
      · right; right; have hd := hγ.dist_getVert (i := t - (R₀ + 1)) (j := t) (by omega) ht_le
        rw [hγt, SimpleGraph.dist_comm] at hd; omega
      · exact Or.inl rfl)
    obtain ⟨s₂', hs₂'_le, β₂, hβ₂_len, hβ₂_not⟩ := hbridge t₂ ht₂_le (by
      dsimp only [t₂]; split_ifs with h
      · right; right; have hd := hγ.dist_getVert (i := t) (j := t + (R₀ + 1)) (by omega) h
        rw [hγt] at hd; omega
      · exact Or.inr (Or.inl rfl))
    have hγ_avoid : ∀ {i₁ i₂ : ℕ} (hi₁₂ : i₁ ≤ i₂), i₂ ≤ γ.length → (i₂ < t ∨ t < i₁) →
        ∀ {σ : (conedOffCayleyGraph S H).Walk (γ.getVert i₁) (γ.getVert i₂)}, σ.length ≤ i₂ - i₁ →
          (∀ r ≤ σ.length, σ.getVert r = γ.getVert (i₁ + r)) → Sum.inr c ∉ σ.support :=
      fun {i₁ i₂} hi₁₂ hi₂ hside {σ} hlen hget hm ↦ by
        obtain ⟨idx, hidx_eq, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
        have hgv : γ.getVert (i₁ + idx) = .inr c := (hget idx hidx_le).symm.trans hidx_eq
        rcases hside with hlt | hgt
        · have hd := hγ.dist_getVert (i := i₁ + idx) (j := t) (by omega) ht_le
          rw [hgv, hγt, SimpleGraph.dist_self] at hd; omega
        · have hd := hγ.dist_getVert (i := t) (j := i₁ + idx) (by omega) (by omega)
          rw [hgv, hγt, SimpleGraph.dist_self] at hd; omega
    obtain ⟨γ₁_raw, hγ₁_len, _, hγ₁_get⟩ := walk_slice_geod γ ht₁_le
    obtain ⟨γ₂_raw, hγ₂_len, _, hγ₂_get⟩ := walk_slice_geod γ ht₂_ge
    let γ₁ : (conedOffCayleyGraph S H).Walk (γ.getVert t₁) (.inl x_in) := γ₁_raw.copy rfl hp_eq
    let γ₂ : (conedOffCayleyGraph S H).Walk (.inl x_out) (γ.getVert t₂) := γ₂_raw.copy hs_eq rfl
    have hγ₁_not : Sum.inr c ∉ γ₁.support := fun hm ↦ hγ_avoid ht₁_le (by omega)
      (Or.inl (by omega)) hγ₁_len hγ₁_get (by rwa [SimpleGraph.Walk.support_copy] at hm)
    have hγ₂_not : Sum.inr c ∉ γ₂.support := fun hm ↦ hγ_avoid ht₂_ge ht₂_le
      (Or.inr (by omega)) hγ₂_len hγ₂_get (by rwa [SimpleGraph.Walk.support_copy] at hm)
    have hd_s₁s₂ : (conedOffCayleyGraph S H).dist (wL.getVert s₁') (wL.getVert s₂') ≤ 4 * R₀ + 2 :=
      by
      have := hγ.dist_getVert (i := t₁) (j := t₂) (by omega) ht₂_le
      have := hconn.dist_triangle (u := wL.getVert s₁') (v := γ.getVert t₁) (w := wL.getVert s₂')
      have := hconn.dist_triangle (u := γ.getVert t₁) (v := γ.getVert t₂) (w := wL.getVert s₂')
      have : (conedOffCayleyGraph S H).dist (wL.getVert s₁') (γ.getVert t₁) ≤ R₀ := by
        rw [SimpleGraph.dist_comm]; exact (SimpleGraph.dist_le β₁).trans hβ₁_len
      have := (SimpleGraph.dist_le β₂).trans hβ₂_len; omega
    obtain ⟨σ, hσ_len_raw, hσ_sub⟩ := walk_slice_any wL s₁' s₂'
    have hσ_len : σ.length ≤ (M * N) * (4 * R₀ + 2 + 2 * M) + 2 * M := by
      have hdiff := liftRelWalk_idx_diff_le hX_gen hS_gen H hM2 hN1 hX_le hS_le hw
        (min_le_max : min s₁' s₂' ≤ max s₁' s₂') (max_le hs₁'_le hs₂'_le)
      have hd_mm : (conedOffCayleyGraph S H).dist (wL.getVert (min s₁' s₂'))
          (wL.getVert (max s₁' s₂')) ≤ 4 * R₀ + 2 := by
        rcases le_total s₁' s₂' with hle | hle
        · simpa [min_eq_left hle, max_eq_right hle] using hd_s₁s₂
        · simpa [min_eq_right hle, max_eq_left hle, SimpleGraph.dist_comm] using hd_s₁s₂
      change max s₁' s₂' - min s₁' s₂' ≤ (M * N) * ((conedOffCayleyGraph S H).dist
        (wL.getVert (min s₁' s₂')) (wL.getVert (max s₁' s₂')) + 2 * M) + 2 * M at hdiff
      have := Nat.mul_le_mul_left (M * N) (Nat.add_le_add_right hd_mm (2 * M)); omega
    let W_det : (conedOffCayleyGraph S H).Walk (.inl x_in) (.inl x_out) :=
      γ₁.reverse.append (β₁.append (σ.append (β₂.reverse.append γ₂.reverse)))
    have hW_not : Sum.inr c ∉ W_det.support := fun hm ↦ (mem_support_of_mem_append hm).elim
      (fun h1 ↦ hγ₁_not (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1))
      fun hm1 ↦ (mem_support_of_mem_append hm1).elim hβ₁_not fun hm2 ↦
        (mem_support_of_mem_append hm2).elim (fun h3 ↦ hnot (hσ_sub h3)) fun hm3 ↦
          (mem_support_of_mem_append hm3).elim
            (fun h4 ↦ hβ₂_not (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h4))
            (fun h5 ↦ hγ₂_not (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h5))
    have hW_len : W_det.length ≤ L_det := by
      dsimp only [W_det, L_det, γ₁, γ₂]
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.length_copy]; omega
    have := signedWordDist_toPeripheral_le_detourBound hfine S_H
      hx_in_cos hx_out_cos W_det hW_len hW_not
    have := (dist_coneProj_le_of_dist_le_one S_H hrips hfine Sum.inl_ne_inr Sum.inl_ne_inr
      (by simp) hx hx_in_proj).trans (detourBound_mono hfine S_H (n := L_det) (by omega))
    have := (dist_coneProj_le_of_dist_le_one S_H hrips hfine Sum.inl_ne_inr Sum.inl_ne_inr
      (by simp) hx_out_proj hy).trans (detourBound_mono hfine S_H (n := L_det) (by omega))
    have := signedWordDist_triangle (hSH c.1) (toPeripheral H c hx.1)
      (toPeripheral H c hx_in_cos) (toPeripheral H c hy.1)
    have := signedWordDist_triangle (hSH c.1) (toPeripheral H c hx_in_cos)
      (toPeripheral H c hx_out_cos) (toPeripheral H c hy.1)
    change signedWordDist (S_H c.1) (toPeripheral H c hx.1) (toPeripheral H c hy.1) ≤
      5 * detourBound S H S_H L_det; omega
  · exact (dist_coneProj_le_of_notMem_geodesic hSH hrips hfine hγ hc_γ hx hy).trans
      (Nat.mul_le_mul_left 5 (detourBound_mono hfine S_H (by omega)))

private lemma signedWordDist_le_of_conedOff_walk_small_jumps {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type*} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {L_H J : ℕ}
    (hLH : ∀ k : κ, (H k).subtypeLipschitzConst (S_H k) S ≤ L_H) :
    ∀ {a b : G} (α : (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)),
      (∀ t < α.length, ∀ c : Σ k : κ, G ⧸ H k, α.getVert t = .inr c →
        ∃ (x y : G) (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2),
          α.getVert (t - 1) = .inl x ∧ α.getVert (t + 1) = .inl y ∧
          signedWordDist (S_H c.1) (toPeripheral H c hx) (toPeripheral H c hy) ≤ J) →
      signedWordDist S a b ≤ (L_H * J + 1) * α.length := by
  suffices hstrong : ∀ (n : ℕ) {a b : G} (α : (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)),
      α.length ≤ n → (∀ t < α.length, ∀ c : Σ k : κ, G ⧸ H k, α.getVert t = .inr c →
        ∃ (x y : G) (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2),
          α.getVert (t - 1) = .inl x ∧ α.getVert (t + 1) = .inl y ∧
          signedWordDist (S_H c.1) (toPeripheral H c hx) (toPeripheral H c hy) ≤ J) →
      signedWordDist S a b ≤ (L_H * J + 1) * α.length from fun {a b} α ↦ hstrong α.length α le_rfl
  intro n; induction n with
  | zero => intro _ _ α hlen _; cases α with | nil => simp | cons _ _ => simp at hlen
  | succ n ih =>
    intro a b α hlen hjump; cases α with | nil => simp | @cons _ m _ hadj rest => cases m with
    | inl g =>
      have : signedWordDist S a g ≤ 1 := by
        obtain ⟨_, hs | hs'⟩ := (conedOffCayleyGraph_adj_inl_inl S H a g).mp hadj
        exacts [signedWordLength_le_one_of_mem hs,
          (signedWordDist_comm S a g).le.trans (signedWordLength_le_one_of_mem hs')]
      have := ih rest (by simp at hlen; omega) fun t ht c hct ↦ by
        obtain ⟨x, y, hx, hy, h1, h2, hd⟩ :=
          hjump (t + 1) (by simpa using Nat.succ_lt_succ ht) c (by simpa using hct)
        have : t ≠ 0 := by rintro rfl; simp at hct
        rw [show t + 1 - 1 = (t - 1) + 1 by omega] at h1
        exact ⟨x, y, hx, hy, by simpa using h1, by simpa using h2, hd⟩
      have := signedWordDist_triangle hS a g b
      simp only [SimpleGraph.Walk.length_cons, Nat.mul_succ]; omega
    | inr c => cases rest with | @cons _ m₂ _ hadj₂ rest₂ => cases m₂ with
      | inr c₂ => exact False.elim ((conedOffCayleyGraph_adj_inr_inr S H c c₂).mp hadj₂)
      | inl g =>
        obtain ⟨x, y, hx, hy, h1, h2, hd⟩ := hjump 1 (by simp) c (by simp)
        simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero,
          SimpleGraph.Walk.getVert_cons_succ] at h1 h2
        obtain rfl : a = x := Sum.inl.inj h1; obtain rfl : g = y := Sum.inl.inj h2
        have : signedWordDist S a g ≤ L_H * J := by
          rw [← signedWordDist_coe_toPeripheral H S c hx hy]
          exact ((H c.1).lipschitz_signedWordDist_subtype (hSH_fin c.1) (hSH c.1) hS
            (toPeripheral H c hx) (toPeripheral H c hy)).trans (Nat.mul_le_mul (hLH c.1) hd)
        have := ih rest₂ (by simp at hlen; omega) fun t ht c' hct ↦ by
          obtain ⟨x', y', hx', hy', hp1, hp2, hd'⟩ :=
            hjump (t + 2) (by simpa using Nat.add_lt_add_right ht 2) c' (by simpa using hct)
          have : t ≠ 0 := by rintro rfl; simp at hct
          rw [show t + 2 - 1 = (t - 1) + 2 by omega] at hp1
          exact ⟨x', y', hx', hy', by simpa using hp1, by simpa using hp2, hd'⟩
        have := signedWordDist_triangle hS a g b
        simp only [SimpleGraph.Walk.length_cons, Nat.mul_succ]; omega

private lemma liftRelWalk_morse_rev {X S : Set G}
    (hX_gen : Subgroup.closure X = ⊤) (hS_gen : Subgroup.closure S = ⊤)
    {κ : Type*} {H : κ → Subgroup G} {M N R₀ : ℕ} (hM2 : 2 ≤ M) (hN1 : 1 ≤ N)
    (hX_le : ∀ x ∈ X, signedWordLength S x ≤ M) (hS_le : ∀ s ∈ S, signedWordLength X s ≤ N)
    (hconn : (conedOffCayleyGraph S H).Connected)
    (hmorse : ∀ {a b : G} (w : (relCayleyGraph X H).Walk a b), w.IsGeodesic →
      let γ := hconn.geodesicWalk (.inl a) (.inl b)
      ∀ t ≤ γ.length, ∃ s ≤ (liftRelWalk hS_gen H w).length,
        (conedOffCayleyGraph S H).dist (γ.getVert t) ((liftRelWalk hS_gen H w).getVert s) ≤ R₀)
    {a b : G} (w : (relCayleyGraph X H).Walk a b) (hw : w.IsGeodesic)
    {s : ℕ} (hs : s ≤ (liftRelWalk hS_gen H w).length) :
    ∃ t ≤ (hconn.geodesicWalk (.inl a) (.inl b)).length,
      (conedOffCayleyGraph S H).dist ((liftRelWalk hS_gen H w).getVert s)
        ((hconn.geodesicWalk (.inl a) (.inl b)).getVert t) ≤
        R₀ + ((M * N) * (2 * R₀ + 1 + 2 * M) + 2 * M) := by
  classical
  set γ := hconn.geodesicWalk (.inl a) (.inl b); set wL := liftRelWalk hS_gen H w
  by_cases hγ0 : γ.length = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hab : a = b := Sum.inl.inj (by
      have h1 : γ.getVert 0 = γ.getVert γ.length := by rw [hγ0]
      rwa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h1)
    have hw0 : w.length = 0 := by rw [hw, hab, SimpleGraph.dist_self]
    cases w with
    | nil => simp only [wL, liftRelWalk, SimpleGraph.Walk.length_nil, Nat.le_zero] at hs
             subst hs; simp [γ, wL, liftRelWalk]
    | cons _ _ => simp at hw0
  · let φ : ℕ → ℕ := fun u ↦ if u = 0 then 0 else if u = γ.length then wL.length else
      if hu : u ≤ γ.length then (hmorse w hw u hu).choose else 0
    have hφ_le : ∀ u ≤ γ.length, φ u ≤ wL.length := fun u hu ↦ by
      dsimp only [φ]; split_ifs; exacts [Nat.zero_le _, le_rfl, (hmorse w hw u hu).choose_spec.1]
    have hφ_dist : ∀ u ≤ γ.length,
        (conedOffCayleyGraph S H).dist (γ.getVert u) (wL.getVert (φ u)) ≤ R₀ := fun u hu ↦ by
      dsimp only [φ]; split_ifs with h1 h2
      · subst h1; simp
      · subst h2; rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_length]; simp
      · exact (hmorse w hw u hu).choose_spec.2
    by_cases hs_end : s = wL.length
    · refine ⟨γ.length, le_rfl, ?_⟩
      rw [hs_end, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_length]; simp
    · obtain ⟨u, hu_lt, hlo, hhi⟩ : ∃ u < γ.length, φ u ≤ s ∧ s < φ (u + 1) := by
        by_contra! hall
        have hind : ∀ u ≤ γ.length, φ u ≤ s := fun u ↦ by
          induction u with
          | zero => intro _; simp [φ]
          | succ u ih => intro hu; exact hall u (Nat.lt_of_succ_le hu) (ih (Nat.le_of_succ_le hu))
        have hlast := hind γ.length le_rfl; simp only [φ, hγ0, ↓reduceIte] at hlast; omega
      have hdu : (conedOffCayleyGraph S H).dist (wL.getVert (φ u)) (wL.getVert (φ (u + 1))) ≤
          2 * R₀ + 1 := by
        have := hφ_dist u hu_lt.le; have := hφ_dist (u + 1) hu_lt
        have hstep := SimpleGraph.dist_le (γ.adj_getVert_succ hu_lt).toWalk
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil] at hstep
        have ht1 := hconn.dist_triangle
          (u := wL.getVert (φ u)) (v := γ.getVert u) (w := wL.getVert (φ (u + 1)))
        have := hconn.dist_triangle
          (u := γ.getVert u) (v := γ.getVert (u + 1)) (w := wL.getVert (φ (u + 1)))
        rw [SimpleGraph.dist_comm (u := wL.getVert (φ u)) (v := γ.getVert u)] at ht1; omega
      have hjump := liftRelWalk_idx_diff_le hX_gen hS_gen H hM2 hN1 hX_le hS_le hw
        (hlo.trans hhi.le) (hφ_le (u + 1) hu_lt)
      change φ (u + 1) - φ u ≤ (M * N) *
        ((conedOffCayleyGraph S H).dist (wL.getVert (φ u)) (wL.getVert (φ (u + 1))) + 2 * M) +
        2 * M at hjump
      have := Nat.mul_le_mul_left (M * N) (Nat.add_le_add_right hdu (2 * M))
      obtain ⟨σ, hσ_len, _, _⟩ := walk_slice_geod wL hlo
      have : (conedOffCayleyGraph S H).dist (wL.getVert s) (wL.getVert (φ u)) ≤ s - φ u := by
        rw [SimpleGraph.dist_comm]; exact (SimpleGraph.dist_le σ).trans hσ_len
      have htri := hconn.dist_triangle
        (u := wL.getVert s) (v := wL.getVert (φ u)) (w := γ.getVert u)
      rw [SimpleGraph.dist_comm (u := wL.getVert (φ u)) (v := γ.getVert u)] at htri
      have := hφ_dist u hu_lt.le; exact ⟨u, hu_lt.le, by omega⟩

/-- **Osin's word-metric slim-triangle theorem** (Osin, Theorem 3.26): for any relatively
hyperbolic pair `(G, H)` and any finite generating subset `X ⊆ G`, there exists `ν : ℕ` such that
every geodesic triangle `(p, q, r)` in `Group.relCayleyGraph X H` is `ν`-slim with respect to the
ambient word metric `Group.signedWordDist X`. -/
theorem IsRelativelyHyperbolic.exists_relCayley_word_slim {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) :
    ∃ ν : ℕ, ∀ ⦃a b c : G⦄ ⦃p : (relCayleyGraph X H).Walk a b⦄
      ⦃q : (relCayleyGraph X H).Walk b c⦄ ⦃r : (relCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧ signedWordDist X u v ≤ ν := by
  classical
  obtain ⟨hfin_κ, hfg_H, S, hS_fin, hS_gen, hrips_ex, hfine⟩ := isRelativelyHyperbolic_iff.mp hRH
  let _ : Finite κ := hfin_κ; cases nonempty_fintype κ
  obtain ⟨δ, hrips⟩ := SimpleGraph.isRipsHyperbolic_iff.mp hrips_ex; have hconn := hrips.connected
  let S_H : ∀ k : κ, Set (H k) := fun k ↦ (Group.fg_iff.mp (hfg_H k)).choose
  have hSH : ∀ k : κ, Subgroup.closure (S_H k) = ⊤ :=
    fun k ↦ (Group.fg_iff.mp (hfg_H k)).choose_spec.1
  have hSH_fin : ∀ k : κ, (S_H k).Finite := fun k ↦ (Group.fg_iff.mp (hfg_H k)).choose_spec.2
  let M : ℕ := max 2 (hX_fin.toFinset.sup (signedWordLength S))
  let N : ℕ := max 1 (hS_fin.toFinset.sup (signedWordLength X))
  have hM2 : 2 ≤ M := le_max_left _ _; have hN1 : 1 ≤ N := le_max_left _ _
  have hX_le : ∀ x ∈ X, signedWordLength S x ≤ M := fun x hx ↦
    (Finset.le_sup (f := signedWordLength S) (hX_fin.mem_toFinset.mpr hx)).trans (le_max_right _ _)
  have hS_le : ∀ s ∈ S, signedWordLength X s ≤ N := fun s hs ↦
    (Finset.le_sup (f := signedWordLength X) (hS_fin.mem_toFinset.mpr hs)).trans (le_max_right _ _)
  let L_H : ℕ := max 1 (Finset.univ.sup fun k : κ ↦ (H k).subtypeLipschitzConst (S_H k) S)
  have hLH : ∀ k : κ, (H k).subtypeLipschitzConst (S_H k) S ≤ L_H := fun k ↦
    (Finset.le_sup (f := fun k : κ ↦ (H k).subtypeLipschitzConst (S_H k) S)
      (Finset.mem_univ k)).trans (le_max_right _ _)
  have hK1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ M * N)
  obtain ⟨H_morse, _, hmorse_real⟩ :=
    @Metric.IsGromovHyperbolicWith.exists_morse_bound (3 * δ + 1) (G ⊕ Σ k : κ, G ⧸ H k)
      hconn.metricSpace.toPseudoMetricSpace hrips.isGromovHyperbolicWith 0
      ((M * N : ℕ) : ℝ) ((4 * M : ℕ) : ℝ) le_rfl hK1 (Nat.cast_nonneg _)
  let R₀ : ℕ := ⌈H_morse⌉₊
  have hmorse : ∀ {a b : G} (w : (relCayleyGraph X H).Walk a b), w.IsGeodesic →
      let γ := hconn.geodesicWalk (.inl a) (.inl b)
      ∀ t ≤ γ.length, ∃ s ≤ (liftRelWalk hS_gen H w).length,
        (conedOffCayleyGraph S H).dist (γ.getVert t) ((liftRelWalk hS_gen H w).getVert s) ≤ R₀ :=
    fun {a b} w hw t ht ↦ by
      let γ := hconn.geodesicWalk (.inl a) (.inl b)
      obtain ⟨s, hs, hd⟩ := hmorse_real γ.length (liftRelWalk hS_gen H w).length
        (fun i ↦ γ.getVert i) (fun i ↦ (liftRelWalk hS_gen H w).getVert i)
        (by simp [γ]) (by rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_length])
        (fun i j hij hj ↦ by
          rw [hconn.metricSpace_dist_eq, (hconn.isGeodesic_geodesicWalk _ _).dist_getVert hij hj,
            Nat.cast_sub hij, sub_self, abs_zero])
        (fun i j hij hj ↦ by
          rw [hconn.metricSpace_dist_eq]
          exact liftRelWalk_isQuasiGeodesic hX_gen hS_gen H hM2 hN1 hX_le hS_le hw hij hj) t ht
      rw [hconn.metricSpace_dist_eq] at hd
      exact ⟨s, hs, by exact_mod_cast hd.trans (Nat.le_ceil _)⟩
  let B_QG : ℕ :=
    5 * detourBound S H S_H (8 * δ + 6 + 4 * R₀ + (M * N) * (4 * R₀ + 2 + 2 * M) + 2 * M)
  have hB_QG_walk : ∀ {x y : G} {w : (relCayleyGraph X H).Walk x y}, w.IsGeodesic →
      ∀ {c : Σ k : κ, G ⧸ H k}, Sum.inr c ∉ (liftRelWalk hS_gen H w).support →
      ∀ {p₁ p₂ : G} (hp₁ : p₁ ∈ ConeProj S H c (.inl x)) (hp₂ : p₂ ∈ ConeProj S H c (.inl y)),
        signedWordDist (S_H c.1) (toPeripheral H c hp₁.1) (toPeripheral H c hp₂.1) ≤ B_QG :=
    fun {_ _ _} hw {_} hnot {_ _} hp₁ hp₂ ↦ dist_coneProj_le_of_notMem_liftRelWalk hX_gen hS_gen
      hSH hM2 hN1 hX_le hS_le hrips hfine hmorse hw hnot hp₁ hp₂
  let R_rev : ℕ := R₀ + ((M * N) * (2 * R₀ + 1 + 2 * M) + 2 * M); let R₁ : ℕ := R_rev + δ + R₀ + M
  let ν_S : ℕ := (L_H * (10 * B_QG) + 1) * R₁ + L_H * (6 * B_QG)
  refine ⟨N * ν_S, fun a b c p q r hp hq hr u hu ↦ ?_⟩
  suffices hS_bound : ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧ signedWordDist S u v ≤ ν_S from
    let ⟨v, hv, hdS⟩ := hS_bound
    ⟨v, hv, ((MonoidHom.id G).signedWordDist_apply_le hS_gen hX_gen hS_le u v).trans
      (Nat.mul_le_mul_left N hdS)⟩
  obtain ⟨iu, hu_get, hiu_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
  obtain ⟨s_u, hs_u_eq, hs_u_le⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (liftRelWalk_support_inl_mem hS_gen H p hu)
  obtain ⟨t_u, _, hd_u_γ⟩ := liftRelWalk_morse_rev hX_gen hS_gen hM2 hN1 hX_le hS_le
    hconn hmorse p hp hs_u_le
  let γ_ab := hconn.geodesicWalk (.inl a) (.inl b); rw [hs_u_eq] at hd_u_γ
  change (conedOffCayleyGraph S H).dist (.inl u) (γ_ab.getVert t_u) ≤ R_rev at hd_u_γ
  obtain ⟨y_γ, hy_γ_mem, hd_γ_y⟩ := hrips.2 (hconn.isGeodesic_geodesicWalk (.inl a) (.inl b))
    (hconn.isGeodesic_geodesicWalk (.inl a) (.inl c))
    (hconn.isGeodesic_geodesicWalk (.inl c) (.inl b))
    (γ_ab.getVert t_u) (γ_ab.getVert_mem_support t_u)
  have hclose_side : ∀ {x y : G} (w : (relCayleyGraph X H).Walk x y), w.IsGeodesic →
      y_γ ∈ (hconn.geodesicWalk (.inl x) (.inl y)).support →
        ∃ v₀ ∈ w.support, (conedOffCayleyGraph S H).dist (.inl u) (.inl v₀) ≤ R₁ :=
    fun w hw hy_mem ↦ by
      obtain ⟨ty, hty_eq, hty_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_mem
      obtain ⟨sy, _, hd_y_w⟩ := hmorse w hw ty hty_le; rw [hty_eq] at hd_y_w
      obtain ⟨v₀, hv₀_mem, hd_v₀⟩ := liftRelWalk_dist_to_orig_le hS_gen H hM2 hX_le w
        ((liftRelWalk hS_gen H w).getVert_mem_support sy)
      have := hconn.dist_triangle (u := .inl u) (v := γ_ab.getVert t_u) (w := .inl v₀)
      have := hconn.dist_triangle (u := γ_ab.getVert t_u) (v := y_γ) (w := .inl v₀)
      have := hconn.dist_triangle (u := y_γ) (v := (liftRelWalk hS_gen H w).getVert sy)
        (w := .inl v₀)
      exact ⟨v₀, hv₀_mem, by dsimp only [R₁]; omega⟩
  obtain ⟨v₀, hv₀_mem, hd_u_v0⟩ : ∃ v₀ : G, (v₀ ∈ q.support ∨ v₀ ∈ r.support) ∧
      (conedOffCayleyGraph S H).dist (.inl u) (.inl v₀) ≤ R₁ := by
    rcases hy_γ_mem with hy_ac | hy_cb
    · obtain ⟨v₀, hv₀, hd⟩ := hclose_side r hr hy_ac; exact ⟨v₀, Or.inr hv₀, hd⟩
    · obtain ⟨v₀, hv₀, hd⟩ := hclose_side q.reverse hq.reverse hy_cb
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv₀; exact ⟨v₀, Or.inl hv₀, hd⟩
  let α := hconn.geodesicWalk (.inl u) (.inl v₀)
  have hα_geod : α.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inl u) (.inl v₀)
  have hα_len : α.length ≤ R₁ := by rw [hconn.geodesicWalk_length]; exact hd_u_v0
  let isBigJump : ℕ → Prop := fun t ↦ t < α.length ∧ ∃ (c : Σ k : κ, G ⧸ H k) (x y : G)
    (hx : (x : G ⧸ H c.1) = c.2) (hy : (y : G ⧸ H c.1) = c.2), α.getVert t = .inr c ∧
    α.getVert (t - 1) = .inl x ∧ α.getVert (t + 1) = .inl y ∧
    10 * B_QG < signedWordDist (S_H c.1) (toPeripheral H c hx) (toPeripheral H c hy)
  by_cases hbig : ∃ t, isBigJump t
  · let t₀ : ℕ := Nat.find hbig
    obtain ⟨ht₀_lt, c₀, x₀, y₀, hx₀, hy₀, hαt₀, hα_pre, hα_suf, hjump_gt⟩ := Nat.find_spec hbig
    have ht₀_pos : 0 < t₀ := by
      by_contra h0; change α.getVert t₀ = .inr c₀ at hαt₀
      rw [show t₀ = 0 by omega, SimpleGraph.Walk.getVert_zero] at hαt₀; exact Sum.inl_ne_inr hαt₀
    let α_pre : (conedOffCayleyGraph S H).Walk (.inl u) (.inl x₀) :=
      (α.take (t₀ - 1)).copy rfl hα_pre
    have hα_pre_len : α_pre.length = t₀ - 1 := by
      dsimp only [α_pre]; rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length]; omega
    have hux₀ : signedWordDist S u x₀ ≤ (L_H * (10 * B_QG) + 1) * R₁ := by
      refine (signedWordDist_le_of_conedOff_walk_small_jumps hS_gen hSH_fin hSH hLH α_pre
        fun t ht c' hct' ↦ ?_).trans (Nat.mul_le_mul_left _ (by omega : α_pre.length ≤ R₁))
      rw [hα_pre_len] at ht
      have hget_eq : ∀ j ≤ t₀ - 1, α_pre.getVert j = α.getVert j := fun j hj ↦ by
        dsimp only [α_pre]; rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
          min_eq_right hj]
      rw [hget_eq t ht.le] at hct'
      obtain ⟨x', y', hx', hy', _, h1, h2⟩ := conedOff_geod_cone_nbrs (by omega) hct'
      refine ⟨x', y', hx', hy', by rw [hget_eq (t - 1) (by omega), h1],
        by rw [hget_eq (t + 1) (by omega), h2], ?_⟩
      by_contra hgt; exact Nat.find_min hbig (by omega : t < t₀)
        ⟨by omega, c', x', y', hx', hy', hct', h1, h2, by omega⟩
    obtain ⟨hx₀_proj, hy₀_proj⟩ :=
      conedOff_geod_cone_proj hα_geod ht₀_lt hαt₀ hx₀ hy₀ ht₀_pos hα_pre hα_suf
    let p_a : (relCayleyGraph X H).Walk a u := (p.take iu).copy rfl hu_get
    let p_b : (relCayleyGraph X H).Walk u b := (p.drop iu).copy hu_get rfl
    have hp_a : p_a.IsGeodesic := by
      rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, ← hu_get]
      exact hp.subwalk (p.isSubwalk_take iu)
    have hp_b : p_b.IsGeodesic := by
      rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, ← hu_get]
      exact hp.subwalk (p.isSubwalk_drop iu)
    have hnot_or : Sum.inr c₀ ∉ (liftRelWalk hS_gen H p_a).support ∨
        Sum.inr c₀ ∉ (liftRelWalk hS_gen H p_b).support := by
      by_contra! hboth; obtain ⟨hc_a, hc_b⟩ := hboth
      obtain ⟨j₁, hj₁_lt, hj₁_c, _⟩ := liftRelWalk_inr_find_step hS_gen H p_a hc_a
      obtain ⟨j₂, hj₂_lt, _, hj₂_c⟩ := liftRelWalk_inr_find_step hS_gen H p_b hc_b
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, min_eq_left hiu_le] at hj₁_lt
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] at hj₂_lt
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        min_eq_right hj₁_lt.le] at hj₁_c
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert] at hj₂_c
      have := relCayley_geod_coset_diff_le_one hp (i := j₁) (j := iu + (j₂ + 1))
        (by omega) (by omega) hj₁_c hj₂_c; omega
    have hwalk_chain : ∀ {g₁ g₂ : G} {w : (relCayleyGraph X H).Walk g₁ g₂}, w.IsGeodesic →
        ∀ {p₁ p₂ : G} (hp₁ : p₁ ∈ ConeProj S H c₀ (.inl g₁))
          (hp₂ : p₂ ∈ ConeProj S H c₀ (.inl g₂)),
        signedWordDist (S_H c₀.1) (toPeripheral H c₀ hp₁.1) (toPeripheral H c₀ hp₂.1) ≤ B_QG ∨
        ∃ (w_s : G) (hw_c : (w_s : G ⧸ H c₀.1) = c₀.2), w_s ∈ w.support ∧
          signedWordDist (S_H c₀.1) (toPeripheral H c₀ hp₁.1) (toPeripheral H c₀ hw_c) ≤ B_QG :=
      fun {g₁ g₂} w hw p₁ p₂ hp₁ hp₂ ↦ by
        by_cases hmem : Sum.inr c₀ ∈ (liftRelWalk hS_gen H w).support
        · obtain ⟨u₁, w₁, hu₁_s, hu₁_c, hw₁, hnot₁⟩ := liftRelWalk_inr_unique_step hS_gen H hw hmem
          exact Or.inr ⟨u₁, hu₁_c, hu₁_s, hB_QG_walk hw₁ hnot₁ hp₁ (mem_coneProj_self_of_adj hu₁_c)⟩
        · exact Or.inl (hB_QG_walk hw hmem hp₁ hp₂)
    obtain ⟨pa, hpa⟩ := exists_mem_coneProj hconn c₀ (z := .inl a) Sum.inl_ne_inr
    obtain ⟨pb, hpb⟩ := exists_mem_coneProj hconn c₀ (z := .inl b) Sum.inl_ne_inr
    obtain ⟨pc, hpc⟩ := exists_mem_coneProj hconn c₀ (z := .inl c) Sum.inl_ne_inr
    have hprefix_of_mem : ∀ {x y : G} {w : (relCayleyGraph X H).Walk x y}, w.IsGeodesic →
        v₀ ∈ w.support → ∃ w' : (relCayleyGraph X H).Walk x v₀,
          w'.IsGeodesic ∧ w'.support ⊆ w.support := fun {x y} w hw hv ↦ by
      obtain ⟨k, hget, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
      exact ⟨(w.take k).copy rfl hget, by rw [SimpleGraph.Walk.isGeodesic_iff,
        SimpleGraph.Walk.length_copy, ← hget]; exact hw.subwalk (w.isSubwalk_take k),
        fun z hz ↦ (w.isSubwalk_take k).support_subset
          (by rwa [SimpleGraph.Walk.support_copy] at hz)⟩
    have hnil_geod : ∀ z : G, (SimpleGraph.Walk.nil : (relCayleyGraph X H).Walk z z).IsGeodesic :=
      fun _ ↦ by rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.dist_self]; rfl
    have hchain : ∀ {e m pe pm : G} (hpe : pe ∈ ConeProj S H c₀ (.inl e))
        (hpm : pm ∈ ConeProj S H c₀ (.inl m))
        {w₁ : (relCayleyGraph X H).Walk e m} {w₂ : (relCayleyGraph X H).Walk m v₀},
        w₁.IsGeodesic → w₂.IsGeodesic → (∀ z ∈ w₁.support, z ∈ q.support ∨ z ∈ r.support) →
        (∀ z ∈ w₂.support, z ∈ q.support ∨ z ∈ r.support) →
        signedWordDist (S_H c₀.1) (toPeripheral H c₀ hx₀) (toPeripheral H c₀ hpe.1) ≤ B_QG →
        ∃ (w_s : G) (hw_c : (w_s : G ⧸ H c₀.1) = c₀.2), (w_s ∈ q.support ∨ w_s ∈ r.support) ∧
          signedWordDist (S_H c₀.1) (toPeripheral H c₀ hx₀) (toPeripheral H c₀ hw_c) ≤
            6 * B_QG := by
      intro e m pe pm hpe hpm w₁ w₂ hw₁ hw₂ hsub₁ hsub₂ hd_e
      rcases hwalk_chain hw₁ hpe hpm with hd₁ | ⟨w_s, hw_c, hm, hd_w⟩
      · rcases hwalk_chain hw₂ hpm hy₀_proj with hd₂ | ⟨w_s, hw_c, hm, hd_w⟩
        · have := signedWordDist_triangle (hSH c₀.1) (toPeripheral H c₀ hx₀)
            (toPeripheral H c₀ hpe.1) (toPeripheral H c₀ hy₀)
          have := signedWordDist_triangle (hSH c₀.1) (toPeripheral H c₀ hpe.1)
            (toPeripheral H c₀ hpm.1) (toPeripheral H c₀ hy₀); omega
        · have := signedWordDist_triangle (hSH c₀.1) (toPeripheral H c₀ hx₀)
            (toPeripheral H c₀ hpe.1) (toPeripheral H c₀ hw_c)
          have := signedWordDist_triangle (hSH c₀.1) (toPeripheral H c₀ hpe.1)
            (toPeripheral H c₀ hpm.1) (toPeripheral H c₀ hw_c)
          exact ⟨w_s, hw_c, hsub₂ w_s hm, by omega⟩
      · have := signedWordDist_triangle (hSH c₀.1) (toPeripheral H c₀ hx₀)
          (toPeripheral H c₀ hpe.1) (toPeripheral H c₀ hw_c)
        exact ⟨w_s, hw_c, hsub₁ w_s hm, by omega⟩
    obtain ⟨w_s, hw_c, hw_s_mem, hd_x0_w⟩ : ∃ (w_s : G) (hw_c : (w_s : G ⧸ H c₀.1) = c₀.2),
        (w_s ∈ q.support ∨ w_s ∈ r.support) ∧
        signedWordDist (S_H c₀.1) (toPeripheral H c₀ hx₀) (toPeripheral H c₀ hw_c) ≤ 6 * B_QG := by
      rcases hnot_or with hnot_a | hnot_b
      · have hd_ax0 : signedWordDist (S_H c₀.1) (toPeripheral H c₀ hx₀)
            (toPeripheral H c₀ hpa.1) ≤ B_QG := by
          rw [signedWordDist_comm]; exact hB_QG_walk hp_a hnot_a hpa hx₀_proj
        rcases hv₀_mem with hv₀_q | hv₀_r
        · obtain ⟨w_cv, hw_cv, hsub⟩ := hprefix_of_mem hq.reverse
            (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
          exact hchain hpa hpc hr hw_cv (fun _ h ↦ Or.inr h)
            (fun z h ↦ Or.inl (by simpa [SimpleGraph.Walk.support_reverse] using hsub h)) hd_ax0
        · obtain ⟨w_av, hw_av, hsub⟩ := hprefix_of_mem hr hv₀_r
          exact hchain hpa hpa (hnil_geod a) hw_av (fun z hz ↦ Or.inr (by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ r.start_mem_support)) (fun _ h ↦ Or.inr (hsub h)) hd_ax0
      · have hd_bx0 := hB_QG_walk hp_b hnot_b hx₀_proj hpb
        rcases hv₀_mem with hv₀_q | hv₀_r
        · obtain ⟨w_bv, hw_bv, hsub⟩ := hprefix_of_mem hq hv₀_q
          exact hchain hpb hpb (hnil_geod b) hw_bv (fun z hz ↦ Or.inl (by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ q.start_mem_support)) (fun _ h ↦ Or.inl (hsub h)) hd_bx0
        · obtain ⟨w_cv, hw_cv, hsub⟩ := hprefix_of_mem hr.reverse
            (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
          exact hchain hpb hpc hq hw_cv (fun _ h ↦ Or.inl h)
            (fun z h ↦ Or.inr (by simpa [SimpleGraph.Walk.support_reverse] using hsub h)) hd_bx0
    refine ⟨w_s, hw_s_mem, ?_⟩
    have hx₀_ws_S : signedWordDist S x₀ w_s ≤ L_H * (6 * B_QG) := by
      rw [← signedWordDist_coe_toPeripheral H S c₀ hx₀ hw_c]
      exact ((H c₀.1).lipschitz_signedWordDist_subtype (hSH_fin c₀.1) (hSH c₀.1) hS_gen
        (toPeripheral H c₀ hx₀) (toPeripheral H c₀ hw_c)).trans (Nat.mul_le_mul (hLH c₀.1) hd_x0_w)
    have := signedWordDist_triangle hS_gen u x₀ w_s; dsimp only [ν_S]; omega
  · refine ⟨v₀, hv₀_mem, ?_⟩
    have hbound := signedWordDist_le_of_conedOff_walk_small_jumps (J := 10 * B_QG)
      hS_gen hSH_fin hSH hLH α fun t ht c' hct' ↦ by
        obtain ⟨x', y', hx', hy', _, h1, h2⟩ := conedOff_geod_cone_nbrs ht hct'
        refine ⟨x', y', hx', hy', h1, h2, ?_⟩
        by_contra hgt; exact hbig ⟨t, ht, c', x', y', hx', hy', hct', h1, h2, by omega⟩
    have := Nat.mul_le_mul_left (L_H * (10 * B_QG) + 1) hα_len; dsimp only [ν_S]; omega

/-- Word-metric slimness of geodesic triangles in `Group.relCayleyGraph X H` implies combinatorial
Rips `ν`-hyperbolicity with the same constant `ν`. -/
theorem isRipsHyperbolicWith_relCayleyGraph_of_word_slim {X : Set G}
    (hX_gen : Subgroup.closure X = ⊤) {κ : Type*} {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (relCayleyGraph X H).Walk a b⦄
      ⦃q : (relCayleyGraph X H).Walk b c⦄ ⦃r : (relCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧ signedWordDist X u v ≤ ν) :
    (relCayleyGraph X H).IsRipsHyperbolicWith ν := by
  refine ⟨connected_relCayleyGraph hX_gen H, fun a b c p r q hp hr hq u hu ↦ ?_⟩
  obtain ⟨v, hv, hd⟩ := hslim hp hq.reverse hr u hu
  exact ⟨v, hv.elim (fun hq' ↦ Or.inr (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    at hq')) Or.inl, (relCayleyGraph_dist_le_signedWordDist hX_gen H u v).trans hd⟩

/-- For any relatively hyperbolic pair `(G, H)` and any finite generating subset `X ⊆ G`, the
relative Cayley graph `Group.relCayleyGraph X H` is Rips hyperbolic. -/
theorem IsRelativelyHyperbolic.isRipsHyperbolic_relCayleyGraph {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) : (relCayleyGraph X H).IsRipsHyperbolic :=
  let ⟨ν, hν⟩ := hRH.exists_relCayley_word_slim hX_fin hX_gen
  ⟨ν, isRipsHyperbolicWith_relCayleyGraph_of_word_slim hX_gen hν⟩

/-! ### 4. Concrete Positive and Negative Witnesses -/

/-- Infinite `[Nontrivial]` positive witness: on `Multiplicative ℤ` with generator `{ofAdd 1}` and
empty peripheral family `Fin.elim0`, every geodesic triangle in `relCayleyGraph` is `0`-slim in
the word metric `signedWordDist`. -/
theorem exists_relCayley_word_slim_zero_multiplicative_int_empty :
    let X : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
    let H : Fin 0 → Subgroup (Multiplicative ℤ) := Fin.elim0
    ∀ ⦃a b c : Multiplicative ℤ⦄ ⦃p : (relCayleyGraph X H).Walk a b⦄
      ⦃q : (relCayleyGraph X H).Walk b c⦄ ⦃r : (relCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : Multiplicative ℤ,
        (v ∈ q.support ∨ v ∈ r.support) ∧ signedWordDist X u v ≤ 0 := by
  intro X H a b c p q r hp hq hr u hu
  let e : relCayleyGraph X H ≃g SimpleGraph.addCayley {(1 : ℤ)} :=
    (relCayleyGraphEmptyIso X H).trans
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by
          rw [SimpleGraph.addCayley_adj, SimpleGraph.mulCayley_adj]
          simp only [Equiv.coe_fn_mk, ne_eq, EmbeddingLike.apply_eq_iff_eq, X,
            Set.mem_singleton_iff]
          refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
            rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd] }
  have hrips0 : (relCayleyGraph X H).IsRipsHyperbolicWith 0 :=
    e.isRipsHyperbolicWith_iff.mpr SimpleGraph.isRipsHyperbolicWith_zero_addCayley_int_singleton_one
  obtain ⟨v, hv, hd0⟩ := hrips0.2 hp hr hq.reverse u hu
  obtain rfl : u = v := hrips0.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd0)
  exact ⟨u, hv.elim Or.inr (fun hq' ↦ Or.inl
    (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq')), by simp⟩

/-- Finite `[Nontrivial]` positive witness: on $S_3$ (`Equiv.Perm (Fin 3)`) with generating set
`Set.univ` and peripheral subgroup `Subgroup.zpowers (Equiv.swap 0 1)`, geodesic triangles in
`relCayleyGraph` satisfy Osin's word-metric slimness bound. -/
theorem exists_relCayley_word_slim_perm_fin_three_swap :
    let X : Set (Equiv.Perm (Fin 3)) := Set.univ
    let H : Unit → Subgroup (Equiv.Perm (Fin 3)) :=
      fun _ ↦ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    ∃ ν : ℕ, ∀ ⦃a b c : Equiv.Perm (Fin 3)⦄ ⦃p : (relCayleyGraph X H).Walk a b⦄
      ⦃q : (relCayleyGraph X H).Walk b c⦄ ⦃r : (relCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : Equiv.Perm (Fin 3),
        (v ∈ q.support ∨ v ∈ r.support) ∧ signedWordDist X u v ≤ ν :=
  isRelativelyHyperbolic_perm_fin_three_swap.exists_relCayley_word_slim
    Set.finite_univ Subgroup.closure_univ

/-- Negative `[Nontrivial]` witness: on $\mathbb{Z}^2$ (`Multiplicative ℤ × Multiplicative ℤ`) with
the standard generators and the two coordinate-axis peripheral subgroups, `relCayleyGraph` has
diameter `2` yet fails Osin's word-metric slim-triangle property for every `ν : ℕ`. -/
theorem not_relCayley_word_slim_prod_int_axes :
    let X : Set (Multiplicative ℤ × Multiplicative ℤ) :=
      {(Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)),
        ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ))}
    let H : Bool → Subgroup (Multiplicative ℤ × Multiplicative ℤ) := fun b ↦
      if b then (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range
      else (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).range
    ¬ ∃ ν : ℕ, ∀ ⦃a b c : Multiplicative ℤ × Multiplicative ℤ⦄
      ⦃p : (relCayleyGraph X H).Walk a b⦄ ⦃q : (relCayleyGraph X H).Walk b c⦄
      ⦃r : (relCayleyGraph X H).Walk a c⦄, p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : Multiplicative ℤ × Multiplicative ℤ,
        (v ∈ q.support ∨ v ∈ r.support) ∧ signedWordDist X u v ≤ ν := by
  intro X H ⟨ν, hν⟩; let n : ℤ := (ν + 2 : ℕ)
  let a : Multiplicative ℤ × Multiplicative ℤ := (1, 1)
  let u : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd n, 1)
  let b : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd n, Multiplicative.ofAdd n)
  let c : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd n)
  have hofn_ne : Multiplicative.ofAdd n ≠ (1 : Multiplicative ℤ) := fun h ↦ by
    have := congrArg Multiplicative.toAdd h; dsimp only [n] at this; simp at this; omega
  have hau : (relCayleyGraph X H).Adj a u := (relCayleyGraph_adj_iff X H a u).mpr
    ⟨fun h ↦ hofn_ne (congrArg Prod.fst h).symm,
      Or.inr (Or.inr ⟨true, ⟨Multiplicative.ofAdd n, by ext <;> simp [a, u]⟩⟩)⟩
  have hub : (relCayleyGraph X H).Adj u b := (relCayleyGraph_adj_iff X H u b).mpr
    ⟨fun h ↦ hofn_ne (congrArg Prod.snd h).symm,
      Or.inr (Or.inr ⟨false, ⟨Multiplicative.ofAdd n, by ext <;> simp [u, b]⟩⟩)⟩
  have hbc : (relCayleyGraph X H).Adj b c := (relCayleyGraph_adj_iff X H b c).mpr
    ⟨fun h ↦ hofn_ne (congrArg Prod.fst h),
      Or.inr (Or.inr ⟨true, ⟨(Multiplicative.ofAdd n)⁻¹, by ext <;> simp [b, c]⟩⟩)⟩
  have hac : (relCayleyGraph X H).Adj a c := (relCayleyGraph_adj_iff X H a c).mpr
    ⟨fun h ↦ hofn_ne (congrArg Prod.snd h).symm,
      Or.inr (Or.inr ⟨false, ⟨Multiplicative.ofAdd n, by ext <;> simp [a, c]⟩⟩)⟩
  let p : (relCayleyGraph X H).Walk a b := .cons hau (.cons hub .nil)
  let q : (relCayleyGraph X H).Walk b c := .cons hbc .nil
  let r : (relCayleyGraph X H).Walk a c := .cons hac .nil
  have hp : p.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff]
    have hle : (relCayleyGraph X H).dist a b ≤ 2 := SimpleGraph.dist_le p
    have hge : 2 ≤ (relCayleyGraph X H).dist a b := by
      by_contra hlt; rcases (by omega : (relCayleyGraph X H).dist a b = 0 ∨
          (relCayleyGraph X H).dist a b = 1) with h0 | h1
      · exact hofn_ne (congrArg Prod.fst (p.reachable.dist_eq_zero_iff.mp h0)).symm
      · rw [SimpleGraph.dist_eq_one_iff_adj, relCayleyGraph_adj_iff] at h1
        obtain ⟨_, hx | hy | ⟨k, hk⟩⟩ := h1
        · rcases hx with h | h <;> [exact hofn_ne (by simpa [a, b] using congrArg Prod.snd h);
            exact hofn_ne (by simpa [a, b] using congrArg Prod.fst h)]
        · rcases hy with h | h <;>
            [exact hofn_ne (inv_eq_one.mp (by simpa [a, b] using congrArg Prod.snd h));
             exact hofn_ne (inv_eq_one.mp (by simpa [a, b] using congrArg Prod.fst h))]
        · cases k <;> rcases hk with ⟨_, h⟩ <;>
            [exact hofn_ne (by simpa [a, b] using (congrArg Prod.fst h).symm);
             exact hofn_ne (by simpa [a, b] using (congrArg Prod.snd h).symm)]
    change 2 = (relCayleyGraph X H).dist a b; omega
  have hq : q.IsGeodesic :=
    ((SimpleGraph.dist_eq_one_iff_adj (G := relCayleyGraph X H)).mpr hbc).symm
  have hr : r.IsGeodesic :=
    ((SimpleGraph.dist_eq_one_iff_adj (G := relCayleyGraph X H)).mpr hac).symm
  obtain ⟨v, hv, hduv⟩ := hν hp hq hr u (by simp [p])
  have hX_gen : Subgroup.closure X = ⊤ := eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ by
    have h1 := Subgroup.subset_closure (show (Multiplicative.ofAdd (1 : ℤ), 1) ∈ X from Or.inl rfl)
    have h2 := Subgroup.subset_closure (show (1, Multiplicative.ofAdd (1 : ℤ)) ∈ X from Or.inr rfl)
    have heq : ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ Multiplicative.toAdd x₁) *
        (((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x₂) =
        (x₁, x₂) := by ext <;> (apply Multiplicative.toAdd.injective; simp)
    exact heq ▸ mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
  let φ : Multiplicative ℤ × Multiplicative ℤ → ℤ × ℤ :=
    fun z ↦ (Multiplicative.toAdd z.1, Multiplicative.toAdd z.2)
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Prod.ext
    (Multiplicative.toAdd.injective (congrArg Prod.fst h))
    (Multiplicative.toAdd.injective (congrArg Prod.snd h))
  let hom : SimpleGraph.mulCayley X →g SimpleGraph.addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ)) :=
    ⟨φ, fun {x y} h ↦ by
      obtain ⟨hne, hx | hy⟩ := (SimpleGraph.mulCayley_adj X x y).mp h
      · refine (SimpleGraph.addCayley_adj _ _ _).mpr ⟨hne ∘ (hφ_inj ·), Or.inl ?_⟩
        rcases hx with h1 | h1 <;> [exact Or.inl (by simpa [φ, sub_eq_neg_add] using congrArg φ h1);
          exact Or.inr (by simpa [φ, sub_eq_neg_add] using congrArg φ h1)]
      · refine (SimpleGraph.addCayley_adj _ _ _).mpr ⟨hne ∘ (hφ_inj ·), Or.inr ?_⟩
        rcases hy with h1 | h1 <;> [exact Or.inl (by simpa [φ, sub_eq_neg_add] using congrArg φ h1);
          exact Or.inr (by simpa [φ, sub_eq_neg_add] using congrArg φ h1)]⟩
  have hman : (Multiplicative.toAdd u.1 - Multiplicative.toAdd v.1).natAbs +
      (Multiplicative.toAdd u.2 - Multiplicative.toAdd v.2).natAbs ≤ ν := by
    rw [← SimpleGraph.addCayley_int_prod_dist (φ u) (φ v)]
    exact (SimpleGraph.dist_le (((connected_mulCayley hX_gen).geodesicWalk u v).map hom)).trans
      (by simpa [mulCayley_dist_eq_signedWordDist hX_gen] using hduv)
  rcases hv with hqv | hrv
  · simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hqv
    rcases hqv with rfl | rfl <;> (simp only [u, b, c, toAdd_ofAdd, toAdd_one, sub_self, sub_zero,
      zero_sub, Int.natAbs_zero, Int.natAbs_neg, zero_add] at hman; dsimp only [n] at hman; omega)
  · simp only [r, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hrv
    rcases hrv with rfl | rfl <;> (simp only [u, a, c, toAdd_ofAdd, toAdd_one, sub_self, sub_zero,
      zero_sub, Int.natAbs_zero, Int.natAbs_neg, add_zero] at hman; dsimp only [n] at hman; omega)

end WordMetricSlimTriangles

end Group
