module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterPath

/-!
# Maximal-Span Splicing and Part 2 of Thomassen's Tutte-Path Proof

This module completes Part 2 of Thomassen's proof of the circuit-graph Tutte-path theorem:

* `maxSpan_disjoint_or_eq`: any two distinct maximal `L₁`-spans `[lo₁, hi₁]` and `[lo₂, hi₂]`
  are internally disjoint (`hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`).
* `exists_maxSpan_covering`: any component of `G - S₀` attaching to at least two distinct vertices
  of `L₁` lies inside `InCluster` for some maximal span `[lo, hi]`.
* `inCluster_inter_eq_endpoint`: two clusters of maximal spans with `hi₁ ≤ lo₂` meet at most at
  the shared endpoint `L₁[hi₁]` (when `hi₁ = lo₂`).
* `exists_tuttePath_of_no_veSep`: if a circuit graph `(G, ν, γ, C)` admits no `(v, e)`-separating
  set (for `v, u ∈ C`, `v ≠ u`, `e ∈ cycleEdgeSet C`, `u ∉ e`), then the induction hypothesis on
  strictly smaller circuit graphs produces a `C`-Tutte `v`--`u` path containing `e`.
-/

@[expose] public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

universe u

section PartTwoSplicing

variable {V : Type*}

/-- Any two distinct maximal `L₁`-spans are internally disjoint: `hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`. -/
lemma maxSpan_disjoint_or_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hM₁ : IsMaxSpan G L₁ S₀ lo₁ hi₁) (hM₂ : IsMaxSpan G L₁ S₀ lo₂ hi₂)
    (hne : (lo₁, hi₁) ≠ (lo₂, hi₂)) :
    hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁ := by
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL1_nd : L₁.Nodup := (List.nodup_append.mp (hC_eq ▸ hC_nd)).1
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  obtain ⟨w₁, hw₁_notS, hlo₁, hhi₁⟩ := hM₁.hex
  obtain ⟨w₂, hw₂_notS, hlo₂, hhi₂⟩ := hM₂.hex
  have hno_nest : ∀ (a₁ b₁ a₂ b₂ : ℕ), IsMaxSpan G L₁ S₀ a₁ b₁ → IsMaxSpan G L₁ S₀ a₂ b₂ →
      a₁ ≤ a₂ → b₂ ≤ b₁ → (a₁, b₁) = (a₂, b₂) := fun a₁ b₁ a₂ b₂ h1 h2 ha hb ↦ by
    obtain ⟨w, hw, hla, hhb⟩ := h1.hex
    have ⟨e1, e2⟩ := h2.hmax w hw a₁ b₁ (by have := h1.hlo; have := h1.hhi; omega) h1.hhi
      hla hhb ha hb
    exact Prod.ext e1 e2
  -- Helper: forbid strict interlacing `a₁ < a₂ < b₁ < b₂`.
  have hno_interlace : ∀ (a₁ b₁ a₂ b₂ : ℕ), IsMaxSpan G L₁ S₀ a₁ b₁ → IsMaxSpan G L₁ S₀ a₂ b₂ →
      a₁ < a₂ → a₂ < b₁ → b₁ < b₂ → False := fun a₁ b₁ a₂ b₂ h1 h2 ha ab hb ↦ by
    obtain ⟨u₁, hu₁, hua1, hub1⟩ := h1.hex
    obtain ⟨u₂, hu₂, hua2, hub2⟩ := h2.hex
    have hdisj : ∀ z ∈ compOf G S₀ u₁, z ∉ compOf G S₀ u₂ := fun z hz1 hz2 ↦ by
      have hsame : u₂ ∈ compOf G S₀ u₁ := mem_compOf_trans hz1 (mem_compOf_symm hz2)
      have hub2' : L₁[b₂]'h2.hhi ∈ attachOf G S₀ u₁ := by
        rwa [attachOf_eq_of_mem_compOf hsame] at hub2
      have := (h1.hmax u₁ hu₁ a₁ b₂ (by have := h1.hlo; have := h1.hhi; omega) h2.hhi
        hua1 hub2' le_rfl (le_of_lt hb)).2
      omega
    have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
    have hne1 : L₁[a₁]'(by have := h1.hlo; have := h1.hhi; omega) ≠ L₁[b₁]'h1.hhi := fun hEq ↦ by
      have := congrArg Fin.val (hinj (a₁ := ⟨a₁, by have := h1.hlo; have := h1.hhi; omega⟩)
        (a₂ := ⟨b₁, h1.hhi⟩) hEq)
      simp at this; have := h1.hlo; omega
    have hne2 : L₁[a₂]'(by have := h2.hlo; have := h2.hhi; omega) ≠ L₁[b₂]'h2.hhi := fun hEq ↦ by
      have := congrArg Fin.val (hinj (a₁ := ⟨a₂, by have := h2.hlo; have := h2.hhi; omega⟩)
        (a₂ := ⟨b₂, h2.hhi⟩) hEq)
      simp at this; have := h2.hlo; omega
    obtain ⟨R₁, -, -, hR₁_int, -⟩ := exists_path_through_comp hua1 hub1 hne1
    obtain ⟨R₂, -, -, hR₂_int, -⟩ := exists_path_through_comp hua2 hub2 hne2
    have hcross := hCG.outer.exists_mem_support_of_alternating
      (i := a₁) (j := a₂) (k := b₁) (l := b₂) ha ab hb (by have := h2.hhi; omega)
      (R₁.copy (hC_L1 a₁ (by have := h1.hlo; have := h1.hhi; omega)).symm
        (hC_L1 b₁ h1.hhi).symm)
      (R₂.copy (hC_L1 a₂ (by have := h2.hlo; have := h2.hhi; omega)).symm
        (hC_L1 b₂ h2.hhi).symm)
    obtain ⟨z, hz1, hz2⟩ := hcross
    simp only [Walk.support_copy] at hz1 hz2
    have hz_ne1 : z ≠ L₁[a₁]'(by have := h1.hlo; have := h1.hhi; omega) ∧ z ≠ L₁[b₁]'h1.hhi := by
      constructor <;> intro hEq <;> subst hEq
      · have h1' : L₁[a₁]'(by have := h1.hlo; have := h1.hhi; omega) =
            L₁[a₂]'(by have := h2.hlo; have := h2.hhi; omega) ∨
            L₁[a₁]'(by have := h1.hlo; have := h1.hhi; omega) = L₁[b₂]'h2.hhi := by
          by_contra hnot; push Not at hnot
          exact (notMem_of_mem_compOf (hR₂_int _ hz2 hnot.1 hnot.2)).2
            (hL1_sub _ (List.getElem_mem _))
        rcases h1' with hEq | hEq
        · have := congrArg Fin.val (hinj (a₁ := ⟨a₁, by have := h1.hlo; have := h1.hhi; omega⟩)
            (a₂ := ⟨a₂, by have := h2.hlo; have := h2.hhi; omega⟩) hEq)
          simp at this; omega
        · have := congrArg Fin.val (hinj (a₁ := ⟨a₁, by have := h1.hlo; have := h1.hhi; omega⟩)
            (a₂ := ⟨b₂, h2.hhi⟩) hEq)
          simp at this; omega
      · have h1' : L₁[b₁]'h1.hhi = L₁[a₂]'(by have := h2.hlo; have := h2.hhi; omega) ∨
            L₁[b₁]'h1.hhi = L₁[b₂]'h2.hhi := by
          by_contra hnot; push Not at hnot
          exact (notMem_of_mem_compOf (hR₂_int _ hz2 hnot.1 hnot.2)).2
            (hL1_sub _ (List.getElem_mem _))
        rcases h1' with hEq | hEq
        · have := congrArg Fin.val (hinj (a₁ := ⟨b₁, h1.hhi⟩)
            (a₂ := ⟨a₂, by have := h2.hlo; have := h2.hhi; omega⟩) hEq)
          simp at this; omega
        · have := congrArg Fin.val (hinj (a₁ := ⟨b₁, h1.hhi⟩) (a₂ := ⟨b₂, h2.hhi⟩) hEq)
          simp at this; omega
    have hzc1 : z ∈ compOf G S₀ u₁ := hR₁_int z hz1 hz_ne1.1 hz_ne1.2
    have hz_ne2 : z ≠ L₁[a₂]'(by have := h2.hlo; have := h2.hhi; omega) ∧ z ≠ L₁[b₂]'h2.hhi :=
      ⟨fun h ↦ (notMem_of_mem_compOf hzc1).2 (h ▸ hL1_sub _ (List.getElem_mem _)),
       fun h ↦ (notMem_of_mem_compOf hzc1).2 (h ▸ hL1_sub _ (List.getElem_mem _))⟩
    exact hdisj z hzc1 (hR₂_int z hz2 hz_ne2.1 hz_ne2.2)
  by_contra hnot; push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  by_cases hlo_le : lo₁ ≤ lo₂
  · by_cases hhi_le : hi₂ ≤ hi₁
    · exact hne (hno_nest lo₁ hi₁ lo₂ hi₂ hM₁ hM₂ hlo_le hhi_le)
    · by_cases hlo_eq : lo₁ = lo₂
      · exact hne (hno_nest lo₂ hi₂ lo₁ hi₁ hM₂ hM₁ (by omega) (by omega)).symm
      · exact hno_interlace lo₁ hi₁ lo₂ hi₂ hM₁ hM₂ (by omega) h1 (by omega)
  · by_cases hhi_le : hi₁ ≤ hi₂
    · exact hne (hno_nest lo₂ hi₂ lo₁ hi₁ hM₂ hM₁ (by omega) hhi_le).symm
    · exact hno_interlace lo₂ hi₂ lo₁ hi₁ hM₂ hM₁ (by omega) h2 (by omega)

/-- Any component `w ∉ S₀` attaching to two distinct vertices `L₁[i], L₁[j]` (`i < j`) lies inside
`InCluster` for some maximal span `[lo, hi]`. -/
lemma exists_maxSpan_covering {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V}
    {w : V} (hw : w ∉ S₀) {i j : ℕ} (hi' : i < L₁.length) (hj' : j < L₁.length) (hij : i < j)
    (hi_att : L₁[i]'hi' ∈ attachOf G S₀ w) (hj_att : L₁[j]'hj' ∈ attachOf G S₀ w) :
    ∃ (lo hi : ℕ) (hM : IsMaxSpan G L₁ S₀ lo hi), InCluster G L₁ S₀ lo hi hM.hlo hM.hhi w := by
  classical
  let P : Fin L₁.length × Fin L₁.length → Prop := fun p ↦
    p.1.1 ≤ i ∧ j ≤ p.2.1 ∧
    ∃ w' : V, w' ∉ S₀ ∧ L₁[p.1.1]'p.1.2 ∈ attachOf G S₀ w' ∧ L₁[p.2.1]'p.2.2 ∈ attachOf G S₀ w'
  let F : Finset (Fin L₁.length × Fin L₁.length) := Finset.univ.filter P
  have hF_ne : F.Nonempty := ⟨(⟨i, hi'⟩, ⟨j, hj'⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_rfl, w, hw, hi_att, hj_att⟩⟩
  obtain ⟨⟨a, b⟩, habF, hab_max⟩ := Finset.exists_max_image F (fun p ↦ p.2.1 - p.1.1) hF_ne
  have habP : a.1 ≤ i ∧ j ≤ b.1 ∧
      ∃ w' : V, w' ∉ S₀ ∧ L₁[a.1]'a.2 ∈ attachOf G S₀ w' ∧ L₁[b.1]'b.2 ∈ attachOf G S₀ w' :=
    (Finset.mem_filter.mp habF).2
  obtain ⟨ha_le, hb_ge, hex_ab⟩ := habP
  have hM : IsMaxSpan G L₁ S₀ a.1 b.1 :=
    { hlo := by omega
      hhi := b.2
      hex := hex_ab
      hmax := fun w' hw' i' j' hi'' hj'' ha' hb' hia hbj ↦ by
        have hmem : (⟨i', hi''⟩, ⟨j', hj''⟩) ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i' ≤ i by omega, show j ≤ j' by omega,
            w', hw', ha', hb'⟩
        have hle := hab_max _ hmem
        simp only at hle
        omega }
  refine ⟨a.1, b.1, hM, Or.inr ⟨hw, ?_⟩⟩
  by_cases ha_eq : a.1 = i
  · by_cases hb_eq : b.1 = j
    · right
      have h1 : L₁[a.1]'(by have := hM.hlo; have := hM.hhi; omega) = L₁[i]'hi' := by congr 1
      have h2 : L₁[b.1]'hM.hhi = L₁[j]'hj' := by congr 1
      exact ⟨h1.symm ▸ hi_att, h2.symm ▸ hj_att⟩
    · left
      exact ⟨L₁[j]'hj', hj_att, ⟨j, by omega, by omega, hj', rfl⟩⟩
  · left
    exact ⟨L₁[i]'hi', hi_att, ⟨i, by omega, by omega, hi', rfl⟩⟩

/-- Two clusters of maximal spans with `hi₁ ≤ lo₂` meet at most at the shared endpoint `L₁[hi₁]`
(and only when `hi₁ = lo₂`). -/
lemma inCluster_inter_eq_endpoint {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hM₁ : IsMaxSpan G L₁ S₀ lo₁ hi₁) (hM₂ : IsMaxSpan G L₁ S₀ lo₂ hi₂)
    (hle : hi₁ ≤ lo₂) {t : V}
    (ht₁ : InCluster G L₁ S₀ lo₁ hi₁ hM₁.hlo hM₁.hhi t)
    (ht₂ : InCluster G L₁ S₀ lo₂ hi₂ hM₂.hlo hM₂.hhi t) :
    t = L₁[hi₁]'hM₁.hhi ∧ hi₁ = lo₂ := by
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL1_nd : L₁.Nodup := (List.nodup_append.mp (hC_eq ▸ hC_nd)).1
  have hinj := List.nodup_iff_injective_getElem.mp hL1_nd
  rcases ht₁ with ⟨r₁, hr1l, hr1h, hr₁, rfl⟩ | ⟨ht_notS, hcond₁⟩
  · rcases ht₂ with ⟨r₂, hr2l, hr2h, hr₂, hEq⟩ | ⟨ht_notS, -⟩
    · have hr12 : r₂ = r₁ := by
        have := congrArg Fin.val (hinj (a₁ := ⟨r₂, hr₂⟩) (a₂ := ⟨r₁, hr₁⟩) hEq)
        simpa using this
      have h1 : r₁ = hi₁ := by omega
      exact ⟨by congr 1, by omega⟩
    · exact (ht_notS (hL1_sub _ (List.getElem_mem hr₁))).elim
  · exfalso
    have ht_notI2 : t ∉ intervalSet L₁ lo₂ hi₂ := fun ⟨r, _, _, hr, hrt⟩ ↦
      ht_notS (hL1_sub t (hrt ▸ List.getElem_mem hr))
    have ht1_full : InCluster G L₁ S₀ lo₁ hi₁ hM₁.hlo hM₁.hhi t := Or.inr ⟨ht_notS, hcond₁⟩
    rcases hcond₁ with ⟨a, ha, ⟨r, hlr, hrh, hr, rfl⟩⟩ | ⟨hlo_a, _⟩
    · have ⟨h2l, _⟩ :=
        attach_L1_subset_interval_of_inCluster hCG hC_eq hL1_sub hM₂ ht_notS ht₂ hr ha
      omega
    · have ⟨h2l, _⟩ := attach_L1_subset_interval_of_inCluster hCG hC_eq hL1_sub hM₂ ht_notS ht₂
        (by have := hM₁.hlo; have := hM₁.hhi; omega) hlo_a
      have := hM₁.hlo; omega

/-- **Part 2 of Thomassen's Tutte-path proof**: when a circuit graph `(G, ν, γ, C)` admits no
`(v, e)`-separating set (with `v, u ∈ C`, `v ≠ u`, `e ∈ cycleEdgeSet C`, `u ∉ e`), the induction
hypothesis on strictly smaller circuit graphs produces a `C`-Tutte `v`--`u` path containing `e`. -/
theorem exists_tuttePath_of_no_veSep {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C)
    {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (heC : e ∈ cycleEdgeSet C) (hu_not_e : u ∉ e)
    (hno_sep : ∀ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      ¬ IsVESeparatingSet G C v e x y pL pR V₂)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  classical
  -- Step 1: Canonical outer-cycle split `C' = L₁ ++ L₂`.
  obtain ⟨C', L₁, L₂, hL1, hL2, hCG', hC'_mem, hC'_edges, hC'_eq, hL1_head, he_eq, huL2,
      hu_ne_v1, hL2_len, hadj_v2v⟩ :=
    exists_canonical_outer_split hCG hvC huC hvu heC hu_not_e
  -- Transfer `hno_sep` from `C` to `C'` (since `C'` has identical vertices and edges!).
  have hno_sep' : ∀ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      ¬ IsVESeparatingSet G C' v e x y pL pR V₂ := fun x y pL pR V₂ hsep ↦
    hno_sep x y pL pR V₂
      { hxy := hsep.hxy
        hxC := (hC'_mem x).mp hsep.hxC
        hyC := (hC'_mem y).mp hsep.hyC
        hpL := hsep.hpL
        hpR := hsep.hpR
        hinter_path := hsep.hinter_path
        hC_edges := fun e' ↦ by rw [← hC'_edges]; exact hsep.hC_edges e'
        hdisj_edges := hsep.hdisj_edges
        he_pL := hsep.he_pL
        hv_pR := hsep.hv_pR
        hpL_len := hsep.hpL_len
        hpR_len := hsep.hpR_len
        hpL_sub := hsep.hpL_sub
        hpR_inter := hsep.hpR_inter
        hcut2 := hsep.hcut2
        hV1_extra := hsep.hV1_extra }
  -- Step 2: Lemma A gives outer block `B` of `H = G - L₁` containing `L₂` + exterior reachability.
  obtain ⟨B, hB, hL2_sub_B, hreach_B⟩ :=
    exists_outerBlock_of_no_veSep hCG' hL1 hL2 hC'_eq hL1_head he_eq hL2_len hno_sep'
  let V_H : Set V := {w : V | w ∉ L₁}
  let B_V : Set V := Subtype.val '' B
  have hC'_nd : C'.Nodup := hCG'.outer.cycle.1
  have hL12_nd := List.nodup_append.mp (hC'_eq ▸ hC'_nd)
  have hClen : C'.length = L₁.length + L₂.length := by rw [hC'_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hC'_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C'[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp [hC'_eq, List.getElem_append_left hi]
  have hC'_L2 : ∀ (k : ℕ) (hk : k < L₂.length), C'[L₁.length + k]'(by omega) = L₂[k]'hk :=
    fun k hk ↦ by simp [hC'_eq, List.getElem_append_right (Nat.le_add_right _ _)]
  have hL1_adj : ∀ (i : ℕ) (hi1 : i + 1 < L₁.length), G.Adj (L₁[i]'(by omega)) (L₁[i + 1]'hi1) :=
    fun i hi1 ↦ by
      have hadj := hCG'.outer.cycle.2.2 i (by omega)
      have hm : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [hm, hC'_L1 i (by omega), hC'_L1 (i + 1) hi1] using hadj
  have hv0_v1 : G.Adj (L₁[L₁.length - 1]'(by omega)) (L₂.head hL2) := by
    have hadj := hCG'.outer.cycle.2.2 (L₁.length - 1) (by omega)
    have hm : (L₁.length - 1 + 1) % C'.length = L₁.length := by
      rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
    have h2 : C'[L₁.length]'(by omega) = L₂.head hL2 := by
      rw [List.head_eq_getElem_zero hL2]; simpa only [add_zero] using hC'_L2 0 (by omega)
    simpa only [hm, hC'_L1 (L₁.length - 1) (by omega), h2] using hadj
  -- Step 3: Construct the `v₁`--`u` Tutte path `p'` inside `B_V` covering `v₂ = L₂.getLast hL2`
  -- (handles both `Nat.card B_V = 2` and `3 ≤ Nat.card B_V` uniformly!).
  have hcard_BV_ge2 : 2 ≤ Nat.card B_V := by
    rw [Nat.card_coe_set_eq]
    have hsub : ({L₂[0]'(by omega), L₂[1]'(by omega)} : Set V) ⊆ B_V := by
      rintro t (rfl | rfl) <;> exact hL2_sub_B _ (List.getElem_mem _)
    have h01 : L₂[0]'(by omega) ≠ L₂[1]'(by omega) := fun hEq ↦ by
      have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
      have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) hEq)
      simp at this
    have hnc : ({L₂[0]'(by omega), L₂[1]'(by omega)} : Set V).ncard = 2 := by
      rw [Set.ncard_pair h01]
    exact hnc ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hex_p' : ∃ p' : G.Walk (L₂.head hL2) u,
      p'.IsPath ∧
      (∀ z ∈ p'.support, z ∈ B_V) ∧
      L₂.getLast hL2 ∈ p'.support ∧
      (∀ d : B_V, d.1 ∉ p'.support →
        (∃ x : B_V, x ∈ compOf (G.induce B_V) {t | t.1 ∈ p'.support} d ∧
          ∃ y : V, y ∉ B_V ∧ G.Adj x.1 y) →
        (attachOf (G.induce B_V) {t | t.1 ∈ p'.support} d).ncard ≤ 2) ∧
      (∀ w : V, w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) →
        (∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) →
        (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
        ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C') →
          (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2)) := by
    by_cases hcard3 : 3 ≤ Nat.card B_V
    · -- `3 ≤ Nat.card B_V`: apply `hCG'.of_outerDeleted_block` and `ih` on `(B_V, C_B)`!
      have hv_C' : v ∈ C' := hC'_eq ▸ List.mem_append_left L₂ (hL1_head ▸ List.head_mem hL1)
      have hv_notBV : v ∉ B_V := fun ⟨t, _, htv⟩ ↦ t.2 (htv ▸ hL1_head ▸ List.head_mem hL1)
      have hcard_lt : Nat.card B_V < Nat.card V := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hEq ↦
          hv_notBV (hEq ▸ Set.mem_univ v)) (Set.toFinite _)
      have hBV_2conn : (G.induce B_V).IsVertexConnected 2 :=
        isVertexConnected_two_induce_image_of_isBlock hB hcard3
      obtain ⟨C_B, hCG_B, hCB_vert, hCB_edge, -, hCB_bdry⟩ :=
        hCG'.of_outerDeleted_block hv_C' hv_notBV hBV_2conn hreach_B
      let v1B : B_V := ⟨L₂.head hL2, hL2_sub_B _ (List.head_mem hL2)⟩
      let uB : B_V := ⟨u, hL2_sub_B u huL2⟩
      let prevB : B_V := ⟨L₂[L₂.length - 2]'(by omega), hL2_sub_B _ (List.getElem_mem _)⟩
      let v2B : B_V := ⟨L₂.getLast hL2, hL2_sub_B _ (List.getLast_mem hL2)⟩
      have hv1B_CB : v1B ∈ C_B :=
        hCB_vert v1B (hC'_eq ▸ List.mem_append_right L₁ (List.head_mem hL2))
      have huB_CB : uB ∈ C_B := hCB_vert uB (hC'_eq ▸ List.mem_append_right L₁ huL2)
      have heB_CB : s(prevB, v2B) ∈ cycleEdgeSet C_B := by
        refine hCB_edge prevB v2B ⟨L₁.length + (L₂.length - 2), by omega, ?_⟩
        have hm : (L₁.length + (L₂.length - 2) + 1) % C'.length = L₁.length + (L₂.length - 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hm, hC'_L2 (L₂.length - 2) (by omega), hC'_L2 (L₂.length - 1) (by omega),
          ← List.getLast_eq_getElem hL2, prevB, v2B]
      obtain ⟨qB, hqB_tutte, heB_qB⟩ := ih hcard_lt hCG_B hv1B_CB huB_CB
        (fun hEq ↦ hu_ne_v1 (congrArg Subtype.val hEq).symm) heB_CB
      let p' : G.Walk (L₂.head hL2) u := qB.map (Embedding.induce B_V).toHom
      have hp'_supp : p'.support = qB.support.map Subtype.val := Walk.support_map _ _
      have hp'_sub : ∀ z ∈ p'.support, z ∈ B_V := fun z hz ↦ by
        rw [hp'_supp, List.mem_map] at hz; obtain ⟨a, -, rfl⟩ := hz; exact a.2
      have hv2_mem : L₂.getLast hL2 ∈ p'.support := by
        rw [hp'_supp, List.mem_map]
        exact ⟨v2B, qB.snd_mem_support_of_mem_edges heB_qB, rfl⟩
      refine ⟨p', (by
          rw [Walk.isPath_def, hp'_supp]
          exact hqB_tutte.isPath.support_nodup.map Subtype.val_injective),
        hp'_sub, hv2_mem, ?_, ?_⟩
      · intro d hd ⟨x0, hx0_comp, y0, hy0, hx0y0⟩
        have hEqS : {t : B_V | t.1 ∈ p'.support} = {t : B_V | t ∈ qB.support} := by
          ext t; simp only [Set.mem_ofPred_eq, hp'_supp, List.mem_map]
          exact ⟨fun ⟨a, ha, hat⟩ ↦ (show t = a from Subtype.ext hat.symm) ▸ ha,
            fun ht ↦ ⟨t, ht, rfl⟩⟩
        rw [hEqS] at hx0_comp ⊢
        exact hqB_tutte.attach_le_two_of_hit_cycle hx0_comp (hCB_bdry x0 y0 hx0y0 hy0)
      · intro w hw hnoL1
        exact tutte_of_attachL1_empty hCG' hL1 hB hp'_sub hCB_vert hp'_supp.symm hqB_tutte hw hnoL1
    · -- `Nat.card B_V = 2`: `L₂ = [v₁, v₂]`, `B_V = {v₁, v₂}`, `u = v₂`, `p' = edge v₁--v₂`!
      have hcard2 : Nat.card B_V = 2 := by omega
      have hL2_eq2 : L₂.length = 2 := by
        have hsub : (L₂.toFinset : Set V) ⊆ B_V := fun z hz ↦
          hL2_sub_B z (List.mem_toFinset.mp hz)
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL12_nd.2.1,
          ← Nat.card_coe_set_eq, hcard2] at hle
        omega
      have hv1_ne_v2 : L₂.head hL2 ≠ L₂.getLast hL2 := fun hEq ↦ by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at hEq
        have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
        have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨L₂.length - 1, by omega⟩) hEq)
        simp at this; omega
      have hu_eq_v2 : u = L₂.getLast hL2 := by
        obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp huL2
        have hk1 : k = 1 := by
          by_contra hne
          have hk0 : k = 0 := by omega
          subst hk0
          exact hu_ne_v1 (hku.symm.trans (List.head_eq_getElem_zero hL2).symm)
        subst hk1
        rw [← hku, List.getLast_eq_getElem hL2]; congr 1; omega
      have hadj_v1v2 : G.Adj (L₂.head hL2) u := by
        rw [hu_eq_v2, List.head_eq_getElem_zero, List.getLast_eq_getElem]
        have h := hCG'.outer.cycle.2.2 L₁.length (by omega)
        have hm : (L₁.length + 1) % C'.length = L₁.length + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : C'[L₁.length]'(by omega) = L₂[0]'(by omega) := by
          simpa only [add_zero] using hC'_L2 0 (by omega)
        have h2 : C'[L₁.length + 1]'(by omega) = L₂[L₂.length - 1]'(by omega) := by
          rw [hC'_L2 1 (by omega)]; congr 1; omega
        simpa only [hm, h1, h2] using h
      let p' : G.Walk (L₂.head hL2) u := Walk.cons hadj_v1v2 Walk.nil
      have hp'_eq_BV : {z : V | z ∈ p'.support} = B_V := by
        have hsub : {z : V | z ∈ p'.support} ⊆ B_V := by
          intro z hz
          simp only [p', Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact hL2_sub_B _ (List.head_mem hL2)
          · exact hL2_sub_B z huL2
        have hnc : ({z : V | z ∈ p'.support} : Set V).ncard = 2 := by
          have hset : ({z : V | z ∈ p'.support} : Set V) = {L₂.head hL2, u} := by
            ext z; simp [p']
          rw [hset, Set.ncard_pair (hu_ne_v1.symm)]
        exact Set.eq_of_subset_of_ncard_le hsub (by rw [hnc, ← Nat.card_coe_set_eq, hcard2])
          (Set.toFinite _)
      refine ⟨p', (by rw [Walk.isPath_def]; simp [p', hu_ne_v1.symm]),
        fun z hz ↦ hp'_eq_BV ▸ hz,
        by rw [← hu_eq_v2]; exact p'.end_mem_support,
        fun d hd _ ↦ (hd (by
          have : d.1 ∈ ({z : V | z ∈ p'.support} : Set V) := hp'_eq_BV.symm ▸ d.2
          exact this)).elim,
        fun w hw hnoL1 ↦ ?_⟩
      -- Vacuously impossible for `w ∉ L₁ ∪ B_V` to have no attachments in `L₁`!
      exfalso
      let S_u : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
      have hdisjB : ∀ y ∈ compOf G S_u w, ∀ h : y ∉ L₁, (⟨y, h⟩ : V_H) ∉ B := fun y hy h hyB ↦
        (notMem_of_mem_compOf hy).2 (Or.inr (hp'_eq_BV.symm ▸ ⟨⟨y, h⟩, hyB, rfl⟩))
      have hsub_att : attachOf G S_u w ⊆ attachOf G S_u w ∩ B_V := fun a ha ↦
        ⟨ha, hp'_eq_BV ▸ ha.1.resolve_left (hnoL1 a ha)⟩
      have hle1 : (attachOf G S_u w).ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_att (Set.toFinite _)).trans
          (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)
      have hvL1 : v ∈ L₁ := hL1_head ▸ List.head_mem hL1
      have hex_c : ∃ c : V, c ≠ v ∧ c ≠ w ∧ ∀ a ∈ attachOf G S_u w, a = c := by
        by_cases hne : (attachOf G S_u w).Nonempty
        · obtain ⟨c, hc⟩ := hne
          exact ⟨c, fun h ↦ hnoL1 c hc (h ▸ hvL1), fun h ↦ hw (h ▸ hc.1),
            fun a ha ↦ (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 ha hc⟩
        · exact ⟨L₂.head hL2, fun h ↦ hL12_nd.2.2 _ hvL1 _ (List.head_mem hL2) h.symm,
            fun h ↦ hw (Or.inr (h ▸ p'.start_mem_support)), fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
      obtain ⟨c, hcv, hcw, hall_c⟩ := hex_c
      obtain ⟨q, hqc⟩ := hCG'.exists_walk_notMem hcw.symm hcv.symm
      obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hw (Or.inl hvL1) q
      exact hqc (hall_c a haA ▸ haq)
  obtain ⟨p', hp'_path, hp'_sub_BV, hv2_mem, hB_tutte, htutte_noL1⟩ := hex_p'
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁ := fun z hzp' hzL1 ↦ by
    obtain ⟨b, -, hbz⟩ := hp'_sub_BV z hzp'
    exact b.2 (hbz ▸ hzL1)
  have hK_disj_p' : ∀ (lo hi : ℕ) (hM : IsMaxSpan G L₁ S₀ lo hi) (t : V),
      InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t → t ∉ p'.support := fun lo hi hM t htK htp' ↦ by
    rcases htK with ⟨j, _, _, hj, rfl⟩ | ⟨ht_notS, -⟩
    · exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  -- Step 4: Build the spliced `L₁`-walk `P_pos : G.Walk (L₁[pos]) (L₁[L₁.length - 1])` by
  -- strong downward induction on `L₁.length - 1 - pos`!
  let U_ge (pos : ℕ) : Set V :=
    {t : V | (∃ j : ℕ, pos ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo hi : ℕ) (hM : IsMaxSpan G L₁ S₀ lo hi), pos ≤ lo ∧
        InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t}
  have hsplice : ∀ (rem : ℕ) (pos : ℕ) (hpos : pos < L₁.length),
      L₁.length - 1 - pos = rem →
      (∀ lo hi, IsMaxSpan G L₁ S₀ lo hi → ¬ (lo < pos ∧ pos < hi)) →
      ∃ P : G.Walk (L₁[pos]'hpos) (L₁[L₁.length - 1]'(by omega)),
        P.IsPath ∧
        (∀ t ∈ P.support, t ∈ U_ge pos) ∧
        (∀ (lo hi : ℕ) (hM : IsMaxSpan G L₁ S₀ lo hi), pos ≤ lo →
          ∀ (S_all : Set V), (∀ t ∈ P.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
            (∀ t, InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t → t ∈ S_all → t ∈ P.support) →
            ∀ d, InCluster G L₁ S₀ lo hi hM.hlo hM.hhi d → d ∉ P.support →
              compOf G S_all d ⊆ {t | InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t} ∧
              (attachOf G S_all d).ncard ≤ 3 ∧
              ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2)) ∧
        (∀ (j : ℕ) (hj : j < L₁.length), pos ≤ j →
          (∀ lo hi, IsMaxSpan G L₁ S₀ lo hi → ¬ (lo < j ∧ j < hi)) → L₁[j]'hj ∈ P.support) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih_rem =>
      intro pos hpos hrem hno_straddle
      by_cases hlast : pos = L₁.length - 1
      · -- Base case: `pos = L₁.length - 1`, `Walk.nil`!
        have heq_pos : L₁[pos]'hpos = L₁[L₁.length - 1]'(by omega) := by congr 1
        refine ⟨Walk.nil.copy rfl heq_pos, by simp, fun t ht ↦ ?_,
          fun lo hi hM hlo_ge ↦ by have := hM.hlo; have := hM.hhi; omega,
          fun j hj hge _ ↦ ?_⟩
        · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at ht
          exact Or.inl ⟨pos, le_rfl, hpos, ht.symm⟩
        · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton]
          congr 1; omega
      · by_cases hex_span : ∃ hi : ℕ, IsMaxSpan G L₁ S₀ pos hi
        · -- Case 1: maximal span `[pos, hi]` starts at `pos`!
          obtain ⟨hi, hM⟩ := hex_span
          have hhi_pos : pos < hi := hM.hlo
          have hhi_lt : hi < L₁.length := hM.hhi
          have hhi_nostr : ∀ lo' hi', IsMaxSpan G L₁ S₀ lo' hi' → ¬ (lo' < hi ∧ hi < hi') := by
            intro lo' hi' hM' ⟨h1, h2⟩
            have hne : (pos, hi) ≠ (lo', hi') := fun hEq ↦ by
              have := congrArg Prod.snd hEq; omega
            rcases maxSpan_disjoint_or_eq hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM' hne with h | h <;>
              omega
          obtain ⟨P_K, hPK_path, hPK_K, hPK_tutte⟩ :=
            exists_cluster_reroute_path hCG' hL1 hL2 hC'_eq hB huL2 hu_ne_v1 hp'_path hp'_sub_BV
              hv2_mem hB_tutte hM ih
          obtain ⟨P_rest, hPrest_path, hPrest_U, hPrest_tutte, hPrest_cov⟩ :=
            ih_rem (L₁.length - 1 - hi) (by omega) hi hhi_lt rfl hhi_nostr
          -- Show `P_K.support ∩ P_rest.support ⊆ {L₁[hi]}`!
          have hinter_K_U : ∀ t, InCluster G L₁ S₀ pos hi hM.hlo hM.hhi t → t ∈ U_ge hi →
              t = L₁[hi]'hhi_lt := by
            intro t htK htU
            rcases htU with ⟨j, hhj, hj, rfl⟩ | ⟨lo', hi', hM', hlo'_ge, htK'⟩
            · rcases htK with ⟨r, _, hrh, hr, hEq⟩ | ⟨hnotS, -⟩
              · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
                have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨j, hj⟩) hEq)
                simp at this; congr 1; omega
              · exact (hnotS (Or.inl (List.getElem_mem hj))).elim
            · exact (inCluster_inter_eq_endpoint hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM'
                hlo'_ge htK htK').1
          let P : G.Walk (L₁[pos]'hpos) (L₁[L₁.length - 1]'(by omega)) := P_K.append P_rest
          have hP_path : P.IsPath := by
            rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
            refine ⟨hPK_path.support_nodup, hPrest_path.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
            subst hEq
            have hb_rest : a ∈ P_rest.support := List.mem_of_mem_tail hb
            have ha_eq : a = L₁[hi]'hhi_lt := hinter_K_U a (hPK_K a ha) (hPrest_U a hb_rest)
            cases hsup : P_rest.support with
            | nil => exact (Walk.support_ne_nil P_rest hsup).elim
            | cons h0 t0 =>
              have hh0 : h0 = L₁[hi]'hhi_lt := by simpa [hsup] using Walk.head_support P_rest
              have hnd := hPrest_path.support_nodup
              rw [hsup, List.nodup_cons] at hnd
              rw [hsup, List.tail_cons] at hb
              exact hnd.1 ((hh0.trans ha_eq.symm) ▸ hb)
          have hP_U : ∀ t ∈ P.support, t ∈ U_ge pos := fun t ht ↦ by
            rcases (Walk.mem_support_append_iff P_K P_rest).mp ht with h1 | h2
            · exact Or.inr ⟨pos, hi, hM, le_rfl, hPK_K t h1⟩
            · rcases hPrest_U t h2 with ⟨j, hhj, hj, hjt⟩ | ⟨lo', hi', hM', hge, htK'⟩
              · exact Or.inl ⟨j, by omega, hj, hjt⟩
              · exact Or.inr ⟨lo', hi', hM', by omega, htK'⟩
          refine ⟨P, hP_path, hP_U, ?_, ?_⟩
          · intro lo' hi' hM' hlo'_ge S_all hP_S hp'_S hS_interK' d hdK' hd_notP
            by_cases hsame : (pos, hi) = (lo', hi')
            · have hlo_eq : lo' = pos := (congrArg Prod.fst hsame).symm
              have hhi_eq : hi' = hi := (congrArg Prod.snd hsame).symm
              subst lo'; subst hi'
              have hd_notPK : d ∉ P_K.support := fun h ↦
                hd_notP ((Walk.mem_support_append_iff P_K P_rest).mpr (Or.inl h))
              have hS_interPK : ∀ t, InCluster G L₁ S₀ pos hi hM.hlo hM.hhi t →
                  t ∈ S_all → t ∈ P_K.support := fun t htK htS ↦ by
                have htP := hS_interK' t htK htS
                rcases (Walk.mem_support_append_iff P_K P_rest).mp htP with h1 | h2
                · exact h1
                · exact (hinter_K_U t htK (hPrest_U t h2)) ▸ P_K.end_mem_support
              exact hPK_tutte S_all
                (fun t ht ↦ hP_S t ((Walk.mem_support_append_iff P_K P_rest).mpr (Or.inl ht)))
                hp'_S hS_interPK d hdK' hd_notPK
            · have hhi_le_lo' : hi ≤ lo' := by
                rcases maxSpan_disjoint_or_eq hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM' hsame with
                  h1 | h2
                · exact h1
                · have := hM'.hlo; omega
              have hd_notPrest : d ∉ P_rest.support := fun h ↦
                hd_notP ((Walk.mem_support_append_iff P_K P_rest).mpr (Or.inr h))
              have hS_interPrest : ∀ t, InCluster G L₁ S₀ lo' hi' hM'.hlo hM'.hhi t →
                  t ∈ S_all → t ∈ P_rest.support := fun t htK' htS ↦ by
                have htP := hS_interK' t htK' htS
                rcases (Walk.mem_support_append_iff P_K P_rest).mp htP with h1 | h2
                · have hEq := inCluster_inter_eq_endpoint hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM'
                    hhi_le_lo' (hPK_K t h1) htK'
                  exact hEq.1 ▸ P_rest.start_mem_support
                · exact h2
              exact hPrest_tutte lo' hi' hM' hhi_le_lo' S_all
                (fun t ht ↦ hP_S t ((Walk.mem_support_append_iff P_K P_rest).mpr (Or.inr ht)))
                hp'_S hS_interPrest d hdK' hd_notPrest
          · intro j hj hpos_le hnostr_j
            by_cases hj_pos : j = pos
            · subst hj_pos; exact P.start_mem_support
            · have hhi_le_j : hi ≤ j := by
                by_contra hlt; exact hnostr_j pos hi hM ⟨by omega, by omega⟩
              exact (Walk.mem_support_append_iff P_K P_rest).mpr
                (Or.inr (hPrest_cov j hj hhi_le_j hnostr_j))
        · -- Case 2: no maximal span starts at `pos`: step `L₁[pos] - L₁[pos+1]` and recurse!
          have hpos1_lt : pos + 1 < L₁.length := by omega
          have hpos1_nostr : ∀ lo' hi', IsMaxSpan G L₁ S₀ lo' hi' →
              ¬ (lo' < pos + 1 ∧ pos + 1 < hi') := by
            intro lo' hi' hM' ⟨h1, h2⟩
            by_cases hEq : lo' = pos
            · subst hEq; exact hex_span ⟨hi', hM'⟩
            · exact hno_straddle lo' hi' hM' ⟨by omega, by omega⟩
          obtain ⟨P_rest, hPrest_path, hPrest_U, hPrest_tutte, hPrest_cov⟩ :=
            ih_rem (L₁.length - 1 - (pos + 1)) (by omega) (pos + 1) hpos1_lt rfl hpos1_nostr
          have hpos_not_U : L₁[pos]'hpos ∉ U_ge (pos + 1) := by
            rintro (⟨j, hj1, hj, hEq⟩ | ⟨lo', hi', hM', hlo'_ge, htK'⟩)
            · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
              have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨pos, hpos⟩) hEq)
              simp at this; omega
            · rcases htK' with ⟨r, hlr, _, hr, hEq⟩ | ⟨hnotS, -⟩
              · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
                have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨pos, hpos⟩) hEq)
                simp at this; omega
              · exact hnotS (Or.inl (List.getElem_mem hpos))
          let P : G.Walk (L₁[pos]'hpos) (L₁[L₁.length - 1]'(by omega)) :=
            Walk.cons (hL1_adj pos hpos1_lt) P_rest
          have hP_path : P.IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
            exact ⟨fun h ↦ hpos_not_U (hPrest_U _ h), hPrest_path.support_nodup⟩
          have hP_U : ∀ t ∈ P.support, t ∈ U_ge pos := fun t ht ↦ by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inl ⟨pos, le_rfl, hpos, rfl⟩
            · rcases hPrest_U t ht' with ⟨j, hj1, hj, hjt⟩ | ⟨lo', hi', hM', hge, htK'⟩
              · exact Or.inl ⟨j, by omega, hj, hjt⟩
              · exact Or.inr ⟨lo', hi', hM', by omega, htK'⟩
          refine ⟨P, hP_path, hP_U, ?_, ?_⟩
          · intro lo' hi' hM' hlo'_ge S_all hP_S hp'_S hS_interK' d hdK' hd_notP
            have hlo'_ge1 : pos + 1 ≤ lo' := by
              by_contra hlt; have hEq : lo' = pos := by omega
              subst hEq; exact hex_span ⟨hi', hM'⟩
            have hd_notPrest : d ∉ P_rest.support := fun h ↦
              hd_notP (List.mem_cons_of_mem _ h)
            have hS_interPrest : ∀ t, InCluster G L₁ S₀ lo' hi' hM'.hlo hM'.hhi t →
                t ∈ S_all → t ∈ P_rest.support := fun t htK' htS ↦ by
              rcases List.mem_cons.mp (hS_interK' t htK' htS) with rfl | h2
              · exact (hpos_not_U (Or.inr ⟨lo', hi', hM', hlo'_ge1, htK'⟩)).elim
              · exact h2
            exact hPrest_tutte lo' hi' hM' hlo'_ge1 S_all
              (fun t ht ↦ hP_S t (List.mem_cons_of_mem _ ht)) hp'_S hS_interPrest d hdK' hd_notPrest
          · intro j hj hpos_le hnostr_j
            by_cases hj_pos : j = pos
            · subst hj_pos; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hPrest_cov j hj (by omega) hnostr_j)
  -- Step 5: Assemble `P_final = P_L1 ++ (v₀ - v₁) ++ p'` and verify `IsTuttePath G C P_final`!
  obtain ⟨P_L1_0, hPL1_path, hPL1_U, hPL1_tutte, hPL1_cov⟩ :=
    hsplice (L₁.length - 1) 0 hL1_pos (by omega) (fun _ _ _ ⟨h1, _⟩ ↦ by omega)
  have hL1_0_v : L₁[0]'hL1_pos = v := by rw [← List.head_eq_getElem_zero hL1, hL1_head]
  let P_L1 : G.Walk v (L₁[L₁.length - 1]'(by omega)) := P_L1_0.copy hL1_0_v rfl
  let P_final : G.Walk v u := P_L1.append (Walk.cons hv0_v1 p')
  have hPL1_supp : P_L1.support = P_L1_0.support := Walk.support_copy _ _ _
  have hPL1_disj_p' : ∀ t ∈ P_L1.support, t ∉ p'.support := fun t ht htp' ↦ by
    rw [hPL1_supp] at ht
    rcases hPL1_U t ht with ⟨j, _, hj, rfl⟩ | ⟨lo, hi, hM, _, htK⟩
    · exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact hK_disj_p' lo hi hM t htK htp'
  have hPfinal_path : P_final.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hnd1 : P_L1.support.Nodup := by rw [hPL1_supp]; exact hPL1_path.support_nodup
    have hnd2 : (Walk.cons hv0_v1 p').support.Nodup := by
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨fun h ↦ hp'_disj_L1 _ h (List.getElem_mem _), hp'_path.support_nodup⟩
    refine ⟨hnd1, hnd2.tail, fun a ha b hb hEq ↦ ?_⟩
    subst hEq
    rw [Walk.support_cons, List.tail_cons] at hb
    exact hPL1_disj_p' a ha hb
  have he_in_Pfinal : e ∈ P_final.edges := by
    rw [he_eq, List.getLast_eq_getElem hL1]
    rw [Walk.edges_append, List.mem_append]
    exact Or.inr List.mem_cons_self
  -- Verify `IsTuttePath G C P_final` (using `C'` and transferring via `hC'_mem`).
  have hPfinal_supp_iff : ∀ t : V, t ∈ P_final.support ↔ t ∈ P_L1_0.support ∨ t ∈ p'.support :=
    fun t ↦ by
      rw [Walk.mem_support_append_iff, hPL1_supp, Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim
        (fun hEq ↦ Or.inl (hEq ▸ P_L1_0.end_mem_support)) Or.inr),
        fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2))⟩
  let S_all : Set V := {t : V | t ∈ P_final.support}
  have hPL1_S : ∀ t ∈ P_L1_0.support, t ∈ S_all := fun t ht ↦ (hPfinal_supp_iff t).mpr (Or.inl ht)
  have hp'_S : ∀ t ∈ p'.support, t ∈ S_all := fun t ht ↦ (hPfinal_supp_iff t).mpr (Or.inr ht)
  have hbounds : ∀ w : V, w ∉ P_final.support →
      (attachOf G S_all w).ncard ≤ 3 ∧
      ((∃ c ∈ compOf G S_all w, c ∈ C') → (attachOf G S_all w).ncard ≤ 2) := by
    intro w hw_notP
    by_cases hinK : ∃ (lo hi : ℕ) (hM : IsMaxSpan G L₁ S₀ lo hi),
        InCluster G L₁ S₀ lo hi hM.hlo hM.hhi w
    · obtain ⟨lo, hi, hM, hwK⟩ := hinK
      have hw_notPL1 : w ∉ P_L1_0.support := fun h ↦ hw_notP ((hPfinal_supp_iff w).mpr (Or.inl h))
      have hS_interK : ∀ t, InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t →
          t ∈ S_all → t ∈ P_L1_0.support := fun t htK htS ↦
        ((hPfinal_supp_iff t).mp htS).resolve_right (hK_disj_p' lo hi hM t htK)
      have ⟨_, h1, h2⟩ := hPL1_tutte lo hi hM (Nat.zero_le lo) S_all hPL1_S hp'_S hS_interK
        w hwK hw_notPL1
      exact ⟨h1, h2⟩
    · -- `w` lies in NO maximal-span cluster: `compOf G S_all w = compOf G S₀ w`!
      push Not at hinK
      have hw_notL1 : w ∉ L₁ := fun hwL1 ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwL1
        by_cases hstr : ∃ lo hi, IsMaxSpan G L₁ S₀ lo hi ∧ lo < j ∧ j < hi
        · obtain ⟨lo, hi, hM, h1, h2⟩ := hstr
          exact hinK lo hi hM (Or.inl ⟨j, le_of_lt h1, le_of_lt h2, hj, rfl⟩)
        · push Not at hstr
          exact hw_notP ((hPfinal_supp_iff _).mpr (Or.inl
            (hPL1_cov j hj (Nat.zero_le j) fun lo hi hM ⟨h1, h2⟩ ↦
              not_le.mpr h2 (hstr lo hi hM h1))))
      have hw_notp' : w ∉ p'.support := fun h ↦ hw_notP ((hPfinal_supp_iff w).mpr (Or.inr h))
      have hw_notS0 : w ∉ S₀ := fun h ↦ h.elim hw_notL1 hw_notp'
      have hcomp_notSall : ∀ z ∈ compOf G S₀ w, z ∉ S_all := fun z hz hzS ↦ by
        have hz_notS0 : z ∉ S₀ := (notMem_of_mem_compOf hz).2
        rcases (hPfinal_supp_iff z).mp hzS with hzPL1 | hzp'
        · rcases hPL1_U z hzPL1 with ⟨j, _, hj, rfl⟩ | ⟨lo, hi, hM, _, hzK⟩
          · exact hz_notS0 (Or.inl (List.getElem_mem hj))
          · have hz_notI : z ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hzr⟩ ↦
              hz_notS0 (Or.inl (hzr ▸ List.getElem_mem hr))
            obtain ⟨-, hz_cond⟩ := hzK.resolve_left hz_notI
            have hatt_eq : attachOf G S₀ z = attachOf G S₀ w := attachOf_eq_of_mem_compOf hz
            exact hinK lo hi hM (Or.inr ⟨hw_notS0, by rwa [← hatt_eq]⟩)
        · exact hz_notS0 (Or.inr hzp')
      have hatt_in_Sall : ∀ a ∈ attachOf G S₀ w, a ∈ S_all := fun a ha ↦ by
        rcases ha.1 with haL1 | hap'
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp haL1
          have hnostr : ∀ lo hi, IsMaxSpan G L₁ S₀ lo hi → ¬ (lo < j ∧ j < hi) :=
            fun lo hi hM ⟨h1, h2⟩ ↦
              hinK lo hi hM (Or.inr ⟨hw_notS0, Or.inl ⟨L₁[j]'hj, ha, ⟨j, h1, h2, hj, rfl⟩⟩⟩)
          exact (hPfinal_supp_iff _).mpr (Or.inl (hPL1_cov j hj (Nat.zero_le j) hnostr))
        · exact hp'_S a hap'
      have hcomp_eq : compOf G S_all w = compOf G S₀ w := by
        ext z; constructor
        · rintro ⟨q, hq⟩
          refine ⟨q, fun s hs hs0 ↦ ?_⟩
          obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hw_notS0 hs0 (q.takeUntil s hs)
          exact hq a (q.support_takeUntil_subset_support hs haq) (hatt_in_Sall a haA)
        · rintro ⟨q, hq⟩
          exact ⟨q, fun s hs ↦ hcomp_notSall s
            ⟨q.takeUntil s hs, fun u hu ↦ hq u (q.support_takeUntil_subset_support hs hu)⟩⟩
      have hatt_eq : attachOf G S_all w = attachOf G S₀ w := by
        ext a; constructor
        · rintro ⟨haS, y, hy, hay⟩
          rw [hcomp_eq] at hy
          have haS0 : a ∈ S₀ := by
            by_contra ha_notS0
            exact hcomp_notSall a (mem_compOf_of_adj hy hay.symm ha_notS0) haS
          exact ⟨haS0, y, hy, hay⟩
        · rintro ⟨haS0, y, hy, hay⟩
          exact ⟨hatt_in_Sall a ⟨haS0, y, hy, hay⟩, y, hcomp_eq.symm ▸ hy, hay⟩
      rw [hcomp_eq, hatt_eq]
      by_cases hA1 : ∃ a ∈ attachOf G S₀ w, a ∈ L₁
      · -- At most 1 attachment in `L₁`, at most 2 in `p'`, and disjoint from `C'`!
        have hle1_L1 : (attachOf G S₀ w ∩ {t : V | t ∈ L₁}).ncard ≤ 1 := by
          refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {a b} ⟨haA, haL1⟩ ⟨hbA, hbL1⟩ ↦ ?_
          by_contra hab
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL1
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL1
          have hij_ne : i ≠ j := fun hEq ↦ hab (by congr 1)
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · obtain ⟨lo, hi0, hM, hwK⟩ := exists_maxSpan_covering hw_notS0 hi hj hlt haA hbA
            exact hinK lo hi0 hM hwK
          · obtain ⟨lo, hi0, hM, hwK⟩ := exists_maxSpan_covering hw_notS0 hj hi hgt hbA haA
            exact hinK lo hi0 hM hwK
        have hle2_p' : (attachOf G S₀ w ∩ {t : V | t ∈ p'.support}).ncard ≤ 2 :=
          ncard_attachP'_le_two_of_attachL1_nonempty hB hp'_sub_BV hB_tutte hA1
        have hsplit_att : attachOf G S₀ w ⊆
            (attachOf G S₀ w ∩ {t : V | t ∈ L₁}) ∪ (attachOf G S₀ w ∩ {t : V | t ∈ p'.support}) :=
          fun a ha ↦ ha.1.elim (fun h1 ↦ Or.inl ⟨ha, h1⟩) (fun h2 ↦ Or.inr ⟨ha, h2⟩)
        refine ⟨?_, fun ⟨c, hc_comp, hcC'⟩ ↦ (disjoint_cycle_of_attachL1_nonempty hCG' hL2 hC'_eq
            hp'_disj_L1 hv2_mem hA1 c hc_comp hcC').elim⟩
        calc (attachOf G S₀ w).ncard
            ≤ ((attachOf G S₀ w ∩ {t : V | t ∈ L₁}) ∪
                (attachOf G S₀ w ∩ {t : V | t ∈ p'.support})).ncard :=
              Set.ncard_le_ncard hsplit_att (Set.toFinite _)
          _ ≤ (attachOf G S₀ w ∩ {t : V | t ∈ L₁}).ncard +
                (attachOf G S₀ w ∩ {t : V | t ∈ p'.support}).ncard := Set.ncard_union_le _ _
          _ ≤ 1 + 2 := add_le_add hle1_L1 hle2_p'
      · push Not at hA1
        exact htutte_noL1 w hw_notS0 hA1
  refine ⟨P_final, ⟨hPfinal_path, fun w hw ↦ (hbounds w hw).1, fun x hxC hx ↦ ?_⟩, he_in_Pfinal⟩
  exact (hbounds x hx).2 ⟨x, self_mem_compOf hx, (hC'_mem x).mpr hxC⟩

end PartTwoSplicing

end PaperLib.PlanarHamiltonian
