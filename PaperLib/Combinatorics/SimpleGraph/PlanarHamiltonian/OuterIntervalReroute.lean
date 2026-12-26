/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterDef
public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSubdivide

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockDecomp
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockComponents
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterReroute
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterPath

/-!
# Maximal-Span Interval Splicing and Tutte Paths Without Separating Two-Cuts

This module establishes the disjointness of maximal-span intervals along a deleted outer arc and
constructs a `C`-Tutte path whenever a circuit graph admits no `(v, e)`-separating `2`-cut:

* `maxSpan_disjoint_or_eq`: any two distinct maximal `L₁`-spans `[lo₁, hi₁]` and `[lo₂, hi₂]`
  are internally disjoint (`hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`).
* `exists_maxSpan_covering`: any component of `G - S₀` attaching to at least two distinct vertices
  of `L₁` lies inside `InCluster` for some maximal span `[lo, hi]`.
* `inCluster_inter_eq_endpoint`: two clusters of maximal spans with `hi₁ ≤ lo₂` meet at most at
  the shared endpoint `L₁[hi₁]` (when `hi₁ = lo₂`).
* `exists_tuttePath_of_outerBlock`: the spliced path can retain a specified vertex of `L₂`
  when it ends at the last vertex of `L₂`.
* `exists_tuttePath_of_no_veSep`: if a circuit graph `(G, ν, γ, C)` admits no `(v, e)`-separating
  set (for `v, u ∈ C`, `v ≠ u`, `e ∈ cycleEdgeSet C`, `u ∉ e`), then the induction hypothesis on
  strictly smaller circuit graphs produces a `C`-Tutte `v`--`u` path containing `e`.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007.
-/

public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

universe u

section IntervalSplicing

variable {V : Type*}

private lemma maxSpan_not_interlace {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : IsMaxSpan G L₁ S₀ a₁ b₁) (h2 : IsMaxSpan G L₁ S₀ a₂ b₂)
    (ha : a₁ < a₂) (ab : a₂ < b₁) (hb : b₁ < b₂) : False := by
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  obtain ⟨u₁, hu₁, hua1, hub1⟩ := h1.exists_comp
  obtain ⟨u₂, hu₂, hua2, hub2⟩ := h2.exists_comp
  have hdisj : ∀ z ∈ compOf G S₀ u₁, z ∉ compOf G S₀ u₂ := fun z hz1 hz2 ↦ by
    have hsame : u₂ ∈ compOf G S₀ u₁ := mem_compOf_trans hz1 (mem_compOf_symm hz2)
    have hub2' : L₁[b₂]'h2.hi_lt ∈ attachOf G S₀ u₁ := by
      rwa [attachOf_eq_of_mem_compOf hsame] at hub2
    have hEq := (h1.maximal u₁ hu₁ a₁ b₂ h1.lo_lt h2.hi_lt hua1 hub2' le_rfl (le_of_lt hb)).right
    omega
  have hne1 : L₁[a₁]'h1.lo_lt ≠ L₁[b₁]'h1.hi_lt := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := h1.lt; omega
  have hne2 : L₁[a₂]'h2.lo_lt ≠ L₁[b₂]'h2.hi_lt := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := h2.lt; omega
  obtain ⟨R₁, -, -, hR₁_int, -⟩ := exists_path_through_comp hua1 hub1 hne1
  obtain ⟨R₂, -, -, hR₂_int, -⟩ := exists_path_through_comp hua2 hub2 hne2
  obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
    (i := a₁) (j := a₂) (k := b₁) (l := b₂) ha ab hb (by have := h2.hi_lt; omega)
    (R₁.copy (hC_L1 a₁ h1.lo_lt).symm (hC_L1 b₁ h1.hi_lt).symm)
    (R₂.copy (hC_L1 a₂ h2.lo_lt).symm (hC_L1 b₂ h2.hi_lt).symm)
  simp only [Walk.support_copy] at hz1 hz2
  have hnot_eq : ∀ {p : ℕ} (hp : p < L₁.length), p ≠ a₂ → p ≠ b₂ → z ≠ L₁[p]'hp := by
    intro p hp hpa hpb hEq; subst hEq
    have hcd : L₁[p]'hp = L₁[a₂]'h2.lo_lt ∨ L₁[p]'hp = L₁[b₂]'h2.hi_lt := by
      by_contra hnot; push Not at hnot
      exact (notMem_of_mem_compOf (hR₂_int _ hz2 hnot.left hnot.right)).right
        (hL1_sub _ (List.getElem_mem hp))
    rcases hcd with hEq | hEq
    · exact hpa ((List.Nodup.getElem_inj_iff hL1_nd).mp hEq)
    · exact hpb ((List.Nodup.getElem_inj_iff hL1_nd).mp hEq)
  have hzc1 := hR₁_int z hz1 (hnot_eq h1.lo_lt (by omega) (by omega))
    (hnot_eq h1.hi_lt (by omega) (by omega))
  have hz_ne2 : z ≠ L₁[a₂]'h2.lo_lt ∧ z ≠ L₁[b₂]'h2.hi_lt :=
    ⟨fun h ↦ (notMem_of_mem_compOf hzc1).right (h ▸ hL1_sub _ (List.getElem_mem _)),
     fun h ↦ (notMem_of_mem_compOf hzc1).right (h ▸ hL1_sub _ (List.getElem_mem _))⟩
  exact hdisj z hzc1 (hR₂_int z hz2 hz_ne2.left hz_ne2.right)

/-- Any two distinct maximal `L₁`-spans are internally disjoint: `hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`. -/
lemma maxSpan_disjoint_or_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hM₁ : IsMaxSpan G L₁ S₀ lo₁ hi₁) (hM₂ : IsMaxSpan G L₁ S₀ lo₂ hi₂)
    (hne : (lo₁, hi₁) ≠ (lo₂, hi₂)) :
    hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁ := by
  have hno_nest : ∀ (a₁ b₁ a₂ b₂ : ℕ), IsMaxSpan G L₁ S₀ a₁ b₁ → IsMaxSpan G L₁ S₀ a₂ b₂ →
      a₁ ≤ a₂ → b₂ ≤ b₁ → (a₁, b₁) = (a₂, b₂) := fun a₁ b₁ a₂ b₂ h1 h2 ha hb ↦ by
    obtain ⟨w, hw, hla, hhb⟩ := h1.exists_comp
    obtain ⟨e1, e2⟩ := h2.maximal w hw a₁ b₁ h1.lo_lt h1.hi_lt hla hhb ha hb
    exact Prod.ext e1 e2
  by_contra hnot; push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  by_cases hlo_le : lo₁ ≤ lo₂
  · by_cases hhi_le : hi₂ ≤ hi₁
    · exact hne (hno_nest lo₁ hi₁ lo₂ hi₂ hM₁ hM₂ hlo_le hhi_le)
    · by_cases hlo_eq : lo₁ = lo₂
      · exact hne (hno_nest lo₂ hi₂ lo₁ hi₁ hM₂ hM₁ (by omega) (by omega)).symm
      · exact maxSpan_not_interlace hCG hC_eq hL1_sub hM₁ hM₂ (by omega) h1 (by omega)
  · by_cases hhi_le : hi₁ ≤ hi₂
    · exact hne (hno_nest lo₂ hi₂ lo₁ hi₁ hM₂ hM₁ (by omega) hhi_le).symm
    · exact maxSpan_not_interlace hCG hC_eq hL1_sub hM₂ hM₁ (by omega) h2 (by omega)

/-- Any component `w ∉ S₀` attaching to two distinct vertices `L₁[i], L₁[j]` (`i < j`) lies inside
`InCluster` for some maximal span `[lo, hi]`. -/
lemma exists_maxSpan_covering {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V}
    {w : V} (hw : w ∉ S₀) {i j : ℕ} (hi' : i < L₁.length) (hj' : j < L₁.length) (hij : i < j)
    (hi_att : L₁[i]'hi' ∈ attachOf G S₀ w) (hj_att : L₁[j]'hj' ∈ attachOf G S₀ w) :
    ∃ (lo hi : ℕ), IsMaxSpan G L₁ S₀ lo hi ∧ InCluster G L₁ S₀ lo hi w := by
  classical
  let P : Fin L₁.length × Fin L₁.length → Prop := fun p ↦
    p.fst.val ≤ i ∧ j ≤ p.snd.val ∧
    ∃ w' : V, w' ∉ S₀ ∧ L₁[p.fst.val]'p.fst.isLt ∈ attachOf G S₀ w' ∧
      L₁[p.snd.val]'p.snd.isLt ∈ attachOf G S₀ w'
  let F : Finset (Fin L₁.length × Fin L₁.length) := Finset.univ.filter P
  have hF_ne : F.Nonempty := ⟨(⟨i, hi'⟩, ⟨j, hj'⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_rfl, w, hw, hi_att, hj_att⟩⟩
  obtain ⟨⟨a, b⟩, habF, hab_max⟩ := Finset.exists_max_image F (fun p ↦ p.snd.val - p.fst.val) hF_ne
  obtain ⟨ha_le, hb_ge, hex_ab⟩ := (Finset.mem_filter.mp habF).right
  dsimp only at ha_le hb_ge hex_ab
  have hM : IsMaxSpan G L₁ S₀ a.val b.val :=
    { lt := by omega
      hi_lt := b.isLt
      exists_comp := hex_ab
      maximal := fun w' hw' i' j' hi'' hj'' ha' hb' hia hbj ↦ by
        have hmem : (⟨i', hi''⟩, ⟨j', hj''⟩) ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp only; omega, by dsimp only; omega, w', hw', ha', hb'⟩⟩
        have hle := hab_max _ hmem
        dsimp only at hle
        omega }
  refine ⟨a.val, b.val, hM, (inCluster_iff).mpr (Or.inr ⟨hw, ?_⟩)⟩
  by_cases ha_eq : a.val = i
  · by_cases hb_eq : b.val = j
    · right
      have h1 : L₁[a.val]'hM.lo_lt = L₁[i]'hi' := by congr 1
      have h2 : L₁[b.val]'hM.hi_lt = L₁[j]'hj' := by congr 1
      exact ⟨hM.lo_lt, hM.hi_lt, h1.symm ▸ hi_att, h2.symm ▸ hj_att⟩
    · exact Or.inl ⟨L₁[j]'hj', hj_att,
        (mem_intervalIntSet_iff).mpr ⟨j, by omega, by omega, hj', rfl⟩⟩
  · exact Or.inl ⟨L₁[i]'hi', hi_att,
      (mem_intervalIntSet_iff).mpr ⟨i, by omega, by omega, hi', rfl⟩⟩

/-- Two clusters of maximal spans with `hi₁ ≤ lo₂` meet at most at the shared endpoint `L₁[hi₁]`
(and only when `hi₁ = lo₂`). -/
lemma inCluster_inter_eq_endpoint {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hM₁ : IsMaxSpan G L₁ S₀ lo₁ hi₁) (hM₂ : IsMaxSpan G L₁ S₀ lo₂ hi₂)
    (hle : hi₁ ≤ lo₂) {t : V}
    (ht₁ : InCluster G L₁ S₀ lo₁ hi₁ t) (ht₂ : InCluster G L₁ S₀ lo₂ hi₂ t) :
    t = L₁[hi₁]'hM₁.hi_lt ∧ hi₁ = lo₂ := by
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  rcases (inCluster_iff).mp ht₁ with hI₁ | ⟨ht_notS, hcond₁⟩
  · obtain ⟨r₁, hr1l, hr1h, hr₁, rfl⟩ := (mem_intervalSet_iff).mp hI₁
    rcases (inCluster_iff).mp ht₂ with hI₂ | ⟨ht_notS, -⟩
    · obtain ⟨r₂, hr2l, hr2h, hr₂, hEq⟩ := (mem_intervalSet_iff).mp hI₂
      have hr12 : r₂ = r₁ := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq
      exact ⟨by congr 1; omega, by omega⟩
    · exact (ht_notS (hL1_sub _ (List.getElem_mem hr₁))).elim
  · exfalso
    rcases hcond₁ with ⟨a, ha, ha_int⟩ | ⟨hlo₁', _, hlo_a, _⟩
    · obtain ⟨r, hlr, hrh, hr, rfl⟩ := (mem_intervalIntSet_iff).mp ha_int
      have ⟨h2l, _⟩ := attach_outerArc_subset_interval_of_inCluster hCG hC_eq hL1_sub hM₂
        ht_notS ht₂ hr ha
      omega
    · have ⟨h2l, _⟩ := attach_outerArc_subset_interval_of_inCluster hCG hC_eq hL1_sub hM₂
        ht_notS ht₂ hlo₁' hlo_a
      have := hM₁.lt; omega

private lemma outerBlock_tuttePath_ge_three {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC'_eq : C' = L₁ ++ L₂)
    {v u : V} (hL1_head : L₁.head hL1 = v) (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {i : ℕ} (hi : i + 1 < L₂.length) {B : Set ({w : V | w ∉ L₁} : Set V)}
    (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B) (hL2_sub_B : ∀ z ∈ L₂, z ∈ Subtype.val '' B)
    (hreach_B : ∀ x : V, x ∉ Subtype.val '' B →
      ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B)
    (hcard3 : 3 ≤ Nat.card (Subtype.val '' B : Set V))
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C →
      ∀ {v' u' : W}, v' ∈ C → u' ∈ C → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C →
        ∃ p : H.Walk v' u', IsTuttePath H C p ∧ e' ∈ p.edges) :
    let B_V : Set V := Subtype.val '' B
    ∃ p' : G.Walk (L₂.head hL2) u, p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ B_V) ∧
      L₂[i + 1]'hi ∈ p'.support ∧
      (∀ d : B_V, d.val ∉ p'.support →
        (∃ x : B_V, x ∈ compOf (G.induce B_V) {t | t.val ∈ p'.support} d ∧
          ∃ y : V, y ∉ B_V ∧ G.Adj x.val y) →
        (attachOf (G.induce B_V) {t | t.val ∈ p'.support} d).ncard ≤ 2) ∧
      (∀ w : V, w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) →
        (∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) →
        (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
        ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C') →
          (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2)) := by
  classical
  let B_V : Set V := Subtype.val '' B
  have hClen : C'.length = L₁.length + L₂.length := by rw [hC'_eq, List.length_append]
  have hC'_L2 : ∀ (k : ℕ) (hk : k < L₂.length), C'[L₁.length + k]'(by omega) = L₂[k]'hk :=
    fun k hk ↦ by
      simp only [hC'_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hv_C' : v ∈ C' := hC'_eq ▸ List.mem_append_left L₂ (hL1_head ▸ List.head_mem hL1)
  have hv_notBV : v ∉ B_V := fun ⟨t, _, htv⟩ ↦ t.property (htv ▸ hL1_head ▸ List.head_mem hL1)
  have hcard_lt : Nat.card B_V < Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hEq ↦ hv_notBV (hEq ▸ Set.mem_univ v))
      (Set.toFinite _)
  obtain ⟨C_B, hCG_B, hCB_vert, hCB_edge, -, hCB_bdry⟩ :=
    hCG'.of_outerDeleted_block hv_C' hv_notBV
      (isVertexConnected_two_induce_image_of_isBlock hB hcard3) hreach_B
  let v1B : B_V := ⟨L₂.head hL2, hL2_sub_B _ (List.head_mem hL2)⟩
  let uB : B_V := ⟨u, hL2_sub_B u huL2⟩
  let prevB : B_V := ⟨L₂[i]'(by omega), hL2_sub_B _ (List.getElem_mem _)⟩
  let nextB : B_V := ⟨L₂[i + 1]'hi, hL2_sub_B _ (List.getElem_mem _)⟩
  have heB_CB : s(prevB, nextB) ∈ cycleEdgeSet C_B := by
    refine hCB_edge prevB nextB ⟨L₁.length + i, by omega, ?_⟩
    have hm : (L₁.length + i + 1) % C'.length = L₁.length + (i + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, hC'_L2 i (by omega), hC'_L2 (i + 1) hi, prevB, nextB]
  obtain ⟨qB, hqB_tutte, heB_qB⟩ := ih hcard_lt hCG_B
    (hCB_vert v1B (hC'_eq ▸ List.mem_append_right L₁ (List.head_mem hL2)))
    (hCB_vert uB (hC'_eq ▸ List.mem_append_right L₁ huL2))
    (fun hEq ↦ hu_ne_v1 (congrArg Subtype.val hEq).symm) heB_CB
  let p' : G.Walk (L₂.head hL2) u := qB.map (Embedding.induce B_V).toHom
  have hp'_supp : p'.support = qB.support.map Subtype.val := Walk.support_map _ _
  have hp'_sub : ∀ z ∈ p'.support, z ∈ B_V := fun z hz ↦ by
    rw [hp'_supp, List.mem_map] at hz; obtain ⟨a, -, rfl⟩ := hz; exact a.property
  have hnext_mem : L₂[i + 1]'hi ∈ p'.support :=
    hp'_supp ▸ List.mem_map.mpr ⟨nextB, qB.snd_mem_support_of_mem_edges heB_qB, rfl⟩
  have hp'_path : p'.IsPath := by
    rw [Walk.isPath_def, hp'_supp]; exact hqB_tutte.isPath.support_nodup.map Subtype.val_injective
  refine ⟨p', hp'_path, hp'_sub, hnext_mem, ?_, fun w hw hnoL1 ↦
    tutte_bounds_of_disjoint_outerArc hCG' hL1 hB hp'_sub hCB_vert hp'_supp.symm hqB_tutte hw hnoL1⟩
  intro d _ ⟨x0, hx0_comp, y0, hy0, hx0y0⟩
  have hEqS : {t : B_V | t.val ∈ p'.support} = {t : B_V | t ∈ qB.support} := by
    ext t; simp only [Set.mem_ofPred_eq, hp'_supp, List.mem_map]
    exact ⟨fun ⟨a, ha, hat⟩ ↦ by obtain rfl : a = t := Subtype.ext hat; exact ha,
      fun ht ↦ ⟨t, ht, rfl⟩⟩
  rw [hEqS] at hx0_comp ⊢
  exact hqB_tutte.attach_le_two_of_hit_cycle hx0_comp (hCB_bdry x0 y0 hx0y0 hy0)

private lemma outerBlock_tuttePath_eq_two [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC'_eq : C' = L₁ ++ L₂)
    {v u : V} (hL1_head : L₁.head hL1 = v) (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    (hL2_eq2 : L₂.length = 2) {B : Set ({w : V | w ∉ L₁} : Set V)}
    (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B) (hL2_sub_B : ∀ z ∈ L₂, z ∈ Subtype.val '' B)
    (hcard2 : Nat.card (Subtype.val '' B : Set V) = 2) :
    let B_V : Set V := Subtype.val '' B
    ∃ p' : G.Walk (L₂.head hL2) u, p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ B_V) ∧
      L₂.getLast hL2 ∈ p'.support ∧
      (∀ d : B_V, d.val ∉ p'.support →
        (∃ x : B_V, x ∈ compOf (G.induce B_V) {t | t.val ∈ p'.support} d ∧
          ∃ y : V, y ∉ B_V ∧ G.Adj x.val y) →
        (attachOf (G.induce B_V) {t | t.val ∈ p'.support} d).ncard ≤ 2) ∧
      (∀ w : V, w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) →
        (∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) →
        (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
        ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C') →
          (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2)) := by
  classical
  let B_V : Set V := Subtype.val '' B
  obtain ⟨hC'_nd, -, hadjC'⟩ := hCG'.outer.cycle
  obtain ⟨-, -, hdisj12⟩ := List.nodup_append.mp (hC'_eq ▸ hC'_nd)
  have hClen : C'.length = L₁.length + L₂.length := by rw [hC'_eq, List.length_append]
  have hC'_L2 : ∀ (k : ℕ) (hk : k < L₂.length), C'[L₁.length + k]'(by omega) = L₂[k]'hk :=
    fun k hk ↦ by
      simp only [hC'_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hu_eq_v2 : u = L₂.getLast hL2 := by
    obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp huL2
    have hk1 : k = 1 := by
      by_contra hne; have hk0 : k = 0 := by omega
      subst k; exact hu_ne_v1 (hku.symm.trans (List.head_eq_getElem_zero hL2).symm)
    subst k; rw [← hku, List.getLast_eq_getElem hL2]; congr 1; omega
  have hadj_v1v2 : G.Adj (L₂.head hL2) u := by
    rw [hu_eq_v2, List.head_eq_getElem_zero, List.getLast_eq_getElem]
    have hm : (L₁.length + 1) % C'.length = L₁.length + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : C'[L₁.length]'(by omega) = L₂[0]'(by omega) := by
      simpa only [add_zero] using hC'_L2 0 (by omega)
    have h2 : C'[L₁.length + 1]'(by omega) = L₂[L₂.length - 1]'(by omega) := by
      rw [hC'_L2 1 (by omega)]; congr 1; omega
    simpa only [hm, h1, h2] using hadjC' L₁.length (by omega)
  let p' : G.Walk (L₂.head hL2) u := Walk.cons hadj_v1v2 Walk.nil
  have hp'_eq_BV : {z : V | z ∈ p'.support} = B_V := by
    have hsub : {z : V | z ∈ p'.support} ⊆ B_V := fun z hz ↦ by
      simp only [p', Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz.elim (fun h ↦ h ▸ hL2_sub_B _ (List.head_mem hL2)) (fun h ↦ h ▸ hL2_sub_B u huL2)
    have hset : ({z : V | z ∈ p'.support} : Set V) = {L₂.head hL2, u} := by
      ext z; simp only [Set.mem_ofPred_eq, p', Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Set.eq_of_subset_of_ncard_le hsub (by
      rw [hset, Set.ncard_pair hu_ne_v1.symm, ← Nat.card_coe_set_eq, hcard2]) (Set.toFinite _)
  have hp'_path : p'.IsPath := Walk.IsPath.cons Walk.IsPath.nil
    (by simp only [Walk.support_nil, List.mem_singleton]; exact hu_ne_v1.symm)
  refine ⟨p', hp'_path, fun z hz ↦ (Set.ext_iff.mp hp'_eq_BV z).mp hz,
    hu_eq_v2 ▸ p'.end_mem_support,
    fun d hd _ ↦ (hd ((Set.ext_iff.mp hp'_eq_BV d.val).mpr d.property)).elim,
    fun w hw hnoL1 ↦ ?_⟩
  exfalso
  let S_u : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hdisjB : ∀ y ∈ compOf G S_u w, ∀ h : y ∉ L₁, (⟨y, h⟩ : ({t : V | t ∉ L₁} : Set V)) ∉ B :=
    fun y hy h hyB ↦ (notMem_of_mem_compOf hy).right (Or.inr (hp'_eq_BV.symm ▸ ⟨⟨y, h⟩, hyB, rfl⟩))
  have hsub_att : attachOf G S_u w ⊆ attachOf G S_u w ∩ B_V := fun a ha ↦
    ⟨ha, hp'_eq_BV ▸ ((mem_attachOf_iff).mp ha).left.resolve_left (hnoL1 a ha)⟩
  have hle1 : (attachOf G S_u w).ncard ≤ 1 := (Set.ncard_le_ncard hsub_att (Set.toFinite _)).trans
    (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)
  have hvL1 : v ∈ L₁ := hL1_head ▸ List.head_mem hL1
  have hex_c : ∃ c : V, c ≠ v ∧ c ≠ w ∧ ∀ a ∈ attachOf G S_u w, a = c := by
    by_cases hne : (attachOf G S_u w).Nonempty
    · obtain ⟨c, hc⟩ := hne
      exact ⟨c, fun h ↦ hnoL1 c hc (h ▸ hvL1), fun h ↦ hw (h ▸ ((mem_attachOf_iff).mp hc).left),
        fun a ha ↦ (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 ha hc⟩
    · exact ⟨L₂.head hL2, fun h ↦ hdisj12 _ hvL1 _ (List.head_mem hL2) h.symm,
        fun h ↦ hw (Or.inr (h ▸ p'.start_mem_support)), fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
  obtain ⟨c, hcv, hcw, hall_c⟩ := hex_c
  obtain ⟨q, hqc⟩ := hCG'.exists_walk_notMem hcw.symm hcv.symm
  obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hw (Or.inl hvL1) q
  exact hqc (hall_c a haA ▸ haq)

private lemma splice_step_maxSpan {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hC'_eq : C' = L₁ ++ L₂) {v₁ u : V} {p' : G.Walk v₁ u}
    {pos hi : ℕ} (hpos : pos < L₁.length)
    (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) pos hi)
    {P_K : G.Walk (L₁[pos]'hpos) (L₁[hi]'hM.hi_lt)}
    {P_rest : G.Walk (L₁[hi]'hM.hi_lt) (L₁[L₁.length - 1]'(by have := hM.hi_lt; omega))}
    (hPK_path : P_K.IsPath)
    (hPK_K : ∀ t ∈ P_K.support,
      InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) pos hi t)
    (hPK_tutte : ∀ (S_all : Set V), (∀ t ∈ P_K.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
      (∀ t, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) pos hi t →
        t ∈ S_all → t ∈ P_K.support) →
      ∀ d, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) pos hi d →
        d ∉ P_K.support →
        compOf G S_all d ⊆
          {t | InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) pos hi t} ∧
        (attachOf G S_all d).ncard ≤ 3 ∧
        ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2))
    (hPrest_path : P_rest.IsPath)
    (hPrest_U : ∀ t ∈ P_rest.support,
      (∃ j : ℕ, hi ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo' hi' : ℕ), IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' ∧
        hi ≤ lo' ∧ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' t)
    (hPrest_tutte : ∀ (lo' hi' : ℕ),
      IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' → hi ≤ lo' →
      ∀ (S_all : Set V), (∀ t ∈ P_rest.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
        (∀ t, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' t →
          t ∈ S_all → t ∈ P_rest.support) →
        ∀ d, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' d →
          d ∉ P_rest.support →
          compOf G S_all d ⊆
            {t | InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' t} ∧
          (attachOf G S_all d).ncard ≤ 3 ∧
          ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2))
    (hPrest_cov : ∀ (j : ℕ) (hj : j < L₁.length), hi ≤ j →
      (∀ lo' hi', IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' →
        ¬ (lo' < j ∧ j < hi')) → L₁[j]'hj ∈ P_rest.support) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let P := P_K.append P_rest
    P.IsPath ∧
    (∀ t ∈ P.support, (∃ j : ℕ, pos ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo' hi' : ℕ), IsMaxSpan G L₁ S₀ lo' hi' ∧ pos ≤ lo' ∧ InCluster G L₁ S₀ lo' hi' t) ∧
    (∀ (lo' hi' : ℕ), IsMaxSpan G L₁ S₀ lo' hi' → pos ≤ lo' →
      ∀ (S_all : Set V), (∀ t ∈ P.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
        (∀ t, InCluster G L₁ S₀ lo' hi' t → t ∈ S_all → t ∈ P.support) →
        ∀ d, InCluster G L₁ S₀ lo' hi' d → d ∉ P.support →
          compOf G S_all d ⊆ {t | InCluster G L₁ S₀ lo' hi' t} ∧ (attachOf G S_all d).ncard ≤ 3 ∧
          ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2)) ∧
    (∀ (j : ℕ) (hj : j < L₁.length), pos ≤ j →
      (∀ lo' hi', IsMaxSpan G L₁ S₀ lo' hi' → ¬ (lo' < j ∧ j < hi')) → L₁[j]'hj ∈ P.support) := by
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC'_nd, -, -⟩ := hCG'.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC'_eq ▸ hC'_nd)
  have hhi_pos := hM.lt; have hhi_lt := hM.hi_lt
  have hinter_K_U : ∀ t, InCluster G L₁ S₀ pos hi t →
      ((∃ j : ℕ, hi ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
        ∃ (lo' hi' : ℕ), IsMaxSpan G L₁ S₀ lo' hi' ∧ hi ≤ lo' ∧ InCluster G L₁ S₀ lo' hi' t) →
      t = L₁[hi]'hhi_lt := by
    intro t htK htU
    rcases htU with ⟨j, hhj, hj, rfl⟩ | ⟨lo', hi', hM', hlo'_ge, htK'⟩
    · rcases (inCluster_iff).mp htK with hI | ⟨hnotS, -⟩
      · obtain ⟨r, _, hrh, hr, hEq⟩ := (mem_intervalSet_iff).mp hI
        have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; congr 1; omega
      · exact (hnotS (Or.inl (List.getElem_mem hj))).elim
    · exact (inCluster_inter_eq_endpoint hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM' hlo'_ge htK
        htK').left
  have hP_path : (P_K.append P_rest).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hPK_path.support_nodup, hPrest_path.support_nodup.tail, fun a ha b hb hEq ↦ ?_⟩
    subst hEq
    have ha_eq := hinter_K_U a (hPK_K a ha) (hPrest_U a (List.mem_of_mem_tail hb))
    cases hsup : P_rest.support with
    | nil => exact (Walk.support_ne_nil P_rest hsup).elim
    | cons h0 t0 =>
      have hh0 : h0 = L₁[hi]'hhi_lt := by
        simpa only [hsup, List.head_cons] using Walk.head_support P_rest
      have hnd := hPrest_path.support_nodup
      rw [hsup, List.nodup_cons] at hnd; rw [hsup, List.tail_cons] at hb
      exact hnd.left ((hh0.trans ha_eq.symm) ▸ hb)
  refine ⟨hP_path, fun t ht ↦ ?_,
    fun lo' hi' hM' hlo'_ge S_all hP_S hp'_S hS_interK' d hdK' hd_notP ↦ ?_,
    fun j hj hpos_le hnostr_j ↦ ?_⟩
  · rcases (Walk.mem_support_append_iff P_K P_rest).mp ht with h1 | h2
    · exact Or.inr ⟨pos, hi, hM, le_rfl, hPK_K t h1⟩
    · rcases hPrest_U t h2 with ⟨j, hhj, hj, hjt⟩ | ⟨lo', hi', hM', hge, htK'⟩
      · exact Or.inl ⟨j, by omega, hj, hjt⟩
      · exact Or.inr ⟨lo', hi', hM', by omega, htK'⟩
  · by_cases hsame : (pos, hi) = (lo', hi')
    · obtain ⟨hlo_eq, hhi_eq⟩ := Prod.mk.inj hsame; subst lo'; subst hi'
      refine hPK_tutte S_all (fun t ht ↦ hP_S t ((Walk.mem_support_append_iff _ _).mpr (Or.inl ht)))
        hp'_S (fun t htK htS ↦ ?_) d hdK'
        (fun h ↦ hd_notP ((Walk.mem_support_append_iff _ _).mpr (Or.inl h)))
      rcases (Walk.mem_support_append_iff P_K P_rest).mp (hS_interK' t htK htS) with h1 | h2
      · exact h1
      · exact (hinter_K_U t htK (hPrest_U t h2)) ▸ P_K.end_mem_support
    · have hhi_le_lo' : hi ≤ lo' :=
        (maxSpan_disjoint_or_eq hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM' hsame).resolve_right
          (by have := hM'.lt; omega)
      refine hPrest_tutte lo' hi' hM' hhi_le_lo' S_all
        (fun t ht ↦ hP_S t ((Walk.mem_support_append_iff _ _).mpr (Or.inr ht))) hp'_S
        (fun t htK' htS ↦ ?_) d hdK'
        (fun h ↦ hd_notP ((Walk.mem_support_append_iff _ _).mpr (Or.inr h)))
      rcases (Walk.mem_support_append_iff P_K P_rest).mp (hS_interK' t htK' htS) with h1 | h2
      · exact (inCluster_inter_eq_endpoint hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM' hhi_le_lo'
          (hPK_K t h1) htK').left ▸ P_rest.start_mem_support
      · exact h2
  · by_cases hj_pos : j = pos
    · subst j; exact (P_K.append P_rest).start_mem_support
    · have hhi_le_j : hi ≤ j := by
        by_contra hlt; exact hnostr_j pos hi hM ⟨by omega, by omega⟩
      exact (Walk.mem_support_append_iff P_K P_rest).mpr
        (Or.inr (hPrest_cov j hj hhi_le_j hnostr_j))

/-- Cons-step helper for `splice_outerArc_clusters`: when no maximal span begins at `pos`,
prepending the single outer edge `L₁[pos] -- L₁[pos + 1]` to `P_rest` preserves simplicity, support
characterization, cluster Tutte bounds, and coverage of uncovered outer vertices. -/
private lemma splice_step_adj {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hC'_eq : C' = L₁ ++ L₂) {v₁ u : V} {p' : G.Walk v₁ u}
    {pos : ℕ} (hpos : pos < L₁.length) (hpos1_lt : pos + 1 < L₁.length)
    (hpos_adj : G.Adj (L₁[pos]'hpos) (L₁[pos + 1]'hpos1_lt))
    (hex_span : ¬ ∃ hi : ℕ, IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) pos hi)
    {P_rest : G.Walk (L₁[pos + 1]'hpos1_lt) (L₁[L₁.length - 1]'(by omega))}
    (hPrest_path : P_rest.IsPath)
    (hPrest_U : ∀ t ∈ P_rest.support,
      (∃ j : ℕ, pos + 1 ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo' hi' : ℕ), IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' ∧
        pos + 1 ≤ lo' ∧
        InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' t)
    (hPrest_tutte : ∀ (lo' hi' : ℕ),
      IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' → pos + 1 ≤ lo' →
      ∀ (S_all : Set V), (∀ t ∈ P_rest.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
        (∀ t, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' t →
          t ∈ S_all → t ∈ P_rest.support) →
        ∀ d, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' d →
          d ∉ P_rest.support →
          compOf G S_all d ⊆
            {t | InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' t} ∧
          (attachOf G S_all d).ncard ≤ 3 ∧
          ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2))
    (hPrest_cov : ∀ (j : ℕ) (hj : j < L₁.length), pos + 1 ≤ j →
      (∀ lo' hi', IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo' hi' →
        ¬ (lo' < j ∧ j < hi')) → L₁[j]'hj ∈ P_rest.support) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let P := Walk.cons hpos_adj P_rest
    P.IsPath ∧
    (∀ t ∈ P.support, (∃ j : ℕ, pos ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo' hi' : ℕ), IsMaxSpan G L₁ S₀ lo' hi' ∧ pos ≤ lo' ∧ InCluster G L₁ S₀ lo' hi' t) ∧
    (∀ (lo' hi' : ℕ), IsMaxSpan G L₁ S₀ lo' hi' → pos ≤ lo' →
      ∀ (S_all : Set V), (∀ t ∈ P.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
        (∀ t, InCluster G L₁ S₀ lo' hi' t → t ∈ S_all → t ∈ P.support) →
        ∀ d, InCluster G L₁ S₀ lo' hi' d → d ∉ P.support →
          compOf G S_all d ⊆ {t | InCluster G L₁ S₀ lo' hi' t} ∧ (attachOf G S_all d).ncard ≤ 3 ∧
          ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2)) ∧
    (∀ (j : ℕ) (hj : j < L₁.length), pos ≤ j →
      (∀ lo' hi', IsMaxSpan G L₁ S₀ lo' hi' → ¬ (lo' < j ∧ j < hi')) → L₁[j]'hj ∈ P.support) := by
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC'_nd, -, -⟩ := hCG'.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC'_eq ▸ hC'_nd)
  have hpos_not_U : ∀ t ∈ P_rest.support, t ≠ L₁[pos]'hpos := fun t ht hEq ↦ by
    subst hEq
    rcases hPrest_U _ ht with ⟨j, hj1, hj, hEq⟩ | ⟨lo', hi', hM', hlo'_ge, htK'⟩
    · have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
    · rcases (inCluster_iff).mp htK' with hI | ⟨hnotS, -⟩
      · obtain ⟨r, hlr, _, hr, hEq⟩ := (mem_intervalSet_iff).mp hI
        have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
      · exact hnotS (Or.inl (List.getElem_mem hpos))
  refine ⟨by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨fun h ↦ hpos_not_U _ h rfl, hPrest_path.support_nodup⟩,
    fun t ht ↦ ?_, fun lo' hi' hM' hlo'_ge S_all hP_S hp'_S hS_interK' d hdK' hd_notP ↦ ?_,
    fun j hj hpos_le hnostr_j ↦ ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht'
    · exact Or.inl ⟨pos, le_rfl, hpos, rfl⟩
    · rcases hPrest_U t ht' with ⟨j, hj1, hj, hjt⟩ | ⟨lo', hi', hM', hge, htK'⟩
      · exact Or.inl ⟨j, by omega, hj, hjt⟩
      · exact Or.inr ⟨lo', hi', hM', by omega, htK'⟩
  · have hlo'_ge1 : pos + 1 ≤ lo' := by
      by_contra hlt; have hEq : lo' = pos := by omega
      subst lo'; exact hex_span ⟨hi', hM'⟩
    refine hPrest_tutte lo' hi' hM' hlo'_ge1 S_all
      (fun t ht ↦ hP_S t (List.mem_cons_of_mem _ ht)) hp'_S (fun t htK' htS ↦ ?_) d hdK'
      (fun h ↦ hd_notP (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp (hS_interK' t htK' htS) with rfl | h2
    · exfalso
      rcases (inCluster_iff).mp htK' with hI | ⟨hnotS, -⟩
      · obtain ⟨r, hlr, _, hr, hEq⟩ := (mem_intervalSet_iff).mp hI
        have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
      · exact hnotS (Or.inl (List.getElem_mem hpos))
    · exact h2
  · by_cases hj_pos : j = pos
    · subst j; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hPrest_cov j hj (by omega) hnostr_j)

private lemma splice_outerArc_clusters {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC'_eq : C' = L₁ ++ L₂)
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    (hp'_sub_BV : ∀ z ∈ p'.support, z ∈ Subtype.val '' B) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.val ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.val y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d).ncard ≤ 2)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C →
      ∀ {v' u' : W}, v' ∈ C → u' ∈ C → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C →
        ∃ p : H.Walk v' u', IsTuttePath H C p ∧ e' ∈ p.edges)
    (rem pos : ℕ) (hpos : pos < L₁.length) (hrem : L₁.length - 1 - pos = rem)
    (hno_straddle : ∀ lo hi, IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi →
      ¬ (lo < pos ∧ pos < hi)) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    ∃ P : G.Walk (L₁[pos]'hpos) (L₁[L₁.length - 1]'(by omega)),
      P.IsPath ∧
      (∀ t ∈ P.support, (∃ j : ℕ, pos ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
        ∃ (lo hi : ℕ), IsMaxSpan G L₁ S₀ lo hi ∧ pos ≤ lo ∧ InCluster G L₁ S₀ lo hi t) ∧
      (∀ (lo hi : ℕ), IsMaxSpan G L₁ S₀ lo hi → pos ≤ lo →
        ∀ (S_all : Set V), (∀ t ∈ P.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
          (∀ t, InCluster G L₁ S₀ lo hi t → t ∈ S_all → t ∈ P.support) →
          ∀ d, InCluster G L₁ S₀ lo hi d → d ∉ P.support →
            compOf G S_all d ⊆ {t | InCluster G L₁ S₀ lo hi t} ∧ (attachOf G S_all d).ncard ≤ 3 ∧
            ((∃ c ∈ compOf G S_all d, c ∈ C') → (attachOf G S_all d).ncard ≤ 2)) ∧
      (∀ (j : ℕ) (hj : j < L₁.length), pos ≤ j →
        (∀ lo hi, IsMaxSpan G L₁ S₀ lo hi → ¬ (lo < j ∧ j < hi)) → L₁[j]'hj ∈ P.support) := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨-, -, hadjC'⟩ := hCG'.outer.cycle
  have hClen : C'.length = L₁.length + L₂.length := by rw [hC'_eq, List.length_append]
  induction rem using Nat.strongRecOn generalizing pos with
  | ind rem ih_rem =>
    by_cases hlast : pos = L₁.length - 1
    · have heq_pos : L₁[pos]'hpos = L₁[L₁.length - 1]'(by omega) := by congr 1
      refine ⟨Walk.nil.copy rfl heq_pos,
        by rw [Walk.isPath_def, Walk.support_copy]; exact List.nodup_singleton _,
        fun t ht ↦ ?_, fun lo hi hM hlo_ge ↦ by have := hM.lt; have := hM.hi_lt; omega,
        fun j hj hge _ ↦ ?_⟩
      · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at ht
        exact Or.inl ⟨pos, le_rfl, hpos, ht.symm⟩
      · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton]; congr 1; omega
    · by_cases hex_span : ∃ hi : ℕ, IsMaxSpan G L₁ S₀ pos hi
      · obtain ⟨hi, hM⟩ := hex_span
        have hhi_nostr : ∀ lo' hi', IsMaxSpan G L₁ S₀ lo' hi' → ¬ (lo' < hi ∧ hi < hi') := by
          intro lo' hi' hM' ⟨h1, h2⟩
          have hne : (pos, hi) ≠ (lo', hi') := fun hEq ↦ by have := congrArg Prod.snd hEq; omega
          rcases maxSpan_disjoint_or_eq hCG' hC'_eq (fun _ h ↦ Or.inl h) hM hM' hne with h | h
          · omega
          · have := hM.lt; have := hM'.lt; omega
        obtain ⟨P_K, hPK_path, hPK_K, hPK_tutte⟩ :=
          exists_cluster_reroute_path hCG' hL1 hL2 hC'_eq hB huL2 hu_ne_v1 hp'_path hp'_sub_BV
            hv2_mem hB_tutte hM ih
        obtain ⟨P_rest, hPrest_path, hPrest_U, hPrest_tutte, hPrest_cov⟩ :=
          ih_rem (L₁.length - 1 - hi) (by have := hM.lt; omega) hi hM.hi_lt rfl hhi_nostr
        exact ⟨P_K.append P_rest, splice_step_maxSpan hCG' hC'_eq hpos hM hPK_path hPK_K hPK_tutte
          hPrest_path hPrest_U hPrest_tutte hPrest_cov⟩
      · have hpos1_lt : pos + 1 < L₁.length := by omega
        have hpos_adj : G.Adj (L₁[pos]'hpos) (L₁[pos + 1]'hpos1_lt) := by
          have h := hadjC' pos (by omega)
          have hm : (pos + 1) % C'.length = pos + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hm] at h
          simpa only [hC'_eq, List.getElem_append_left hpos,
            List.getElem_append_left hpos1_lt] using h
        have hpos1_nostr : ∀ lo' hi', IsMaxSpan G L₁ S₀ lo' hi' →
            ¬ (lo' < pos + 1 ∧ pos + 1 < hi') := fun lo' hi' hM' ⟨h1, h2⟩ ↦ by
          by_cases hEq : lo' = pos
          · subst lo'; exact hex_span ⟨hi', hM'⟩
          · exact hno_straddle lo' hi' hM' ⟨by omega, by omega⟩
        obtain ⟨P_rest, hPrest_path, hPrest_U, hPrest_tutte, hPrest_cov⟩ :=
          ih_rem (L₁.length - 1 - (pos + 1)) (by omega) (pos + 1) hpos1_lt rfl hpos1_nostr
        exact ⟨Walk.cons hpos_adj P_rest, splice_step_adj hCG' hC'_eq hpos hpos1_lt hpos_adj
          hex_span hPrest_path hPrest_U hPrest_tutte hPrest_cov⟩

/-- Any vertex `w ∉ P_final.support` lying outside every maximal-span cluster lies outside
`S₀ = L₁ ∪ p'`, and its component and attachment set relative to `P_final` coincide with those
relative to `S₀`. -/
private lemma comp_attach_eq_outside_all_clusters {G : SimpleGraph V} {L₁ : List V}
    {v₁ v u : V} {p' : G.Walk v₁ u} (hL1 : L₁ ≠ [])
    {P_L1_0 : G.Walk (L₁[0]'(List.length_pos_iff.mpr hL1))
      (L₁[L₁.length - 1]'(by have := List.length_pos_iff.mpr hL1; omega))}
    {P_final : G.Walk v u}
    (hPfinal_supp_iff : ∀ t : V, t ∈ P_final.support ↔ t ∈ P_L1_0.support ∨ t ∈ p'.support)
    (hPL1_U : ∀ t ∈ P_L1_0.support, (∃ j : ℕ, 0 ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo hi : ℕ), IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi ∧ 0 ≤ lo ∧
        InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t)
    (hPL1_cov : ∀ (j : ℕ) (hj : j < L₁.length), 0 ≤ j →
      (∀ lo hi, IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi →
        ¬ (lo < j ∧ j < hi)) → L₁[j]'hj ∈ P_L1_0.support)
    {w : V} (hw_notP : w ∉ P_final.support)
    (hinK : ∀ (lo hi : ℕ), IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi →
      ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi w) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    w ∉ S₀ ∧ compOf G {t : V | t ∈ P_final.support} w = compOf G S₀ w ∧
      attachOf G {t : V | t ∈ P_final.support} w = attachOf G S₀ w := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let S_all : Set V := {t : V | t ∈ P_final.support}
  have hw_notL1 : w ∉ L₁ := fun hwL1 ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwL1
    by_cases hstr : ∃ lo hi, IsMaxSpan G L₁ S₀ lo hi ∧ lo < j ∧ j < hi
    · obtain ⟨lo, hi, hM, h1, h2⟩ := hstr
      exact hinK lo hi hM (mem_inCluster_of_mem_intervalSet
        (getElem_mem_intervalSet (le_of_lt h1) (le_of_lt h2) hj))
    · push Not at hstr
      exact hw_notP ((hPfinal_supp_iff _).mpr (Or.inl (hPL1_cov j hj (Nat.zero_le j)
        fun lo hi hM ⟨h1, h2⟩ ↦ not_le.mpr h2 (hstr lo hi hM h1))))
  have hw_notS0 : w ∉ S₀ := fun h ↦
    h.elim hw_notL1 fun hp ↦ hw_notP ((hPfinal_supp_iff w).mpr (Or.inr hp))
  have hcomp_notSall : ∀ z ∈ compOf G S₀ w, z ∉ S_all := fun z hz hzS ↦ by
    have hz_notS0 := (notMem_of_mem_compOf hz).right
    rcases (hPfinal_supp_iff z).mp hzS with hzPL1 | hzp'
    · rcases hPL1_U z hzPL1 with ⟨j, _, hj, rfl⟩ | ⟨lo, hi, hM, _, hzK⟩
      · exact hz_notS0 (Or.inl (List.getElem_mem hj))
      · exact hinK lo hi hM (inCluster_of_mem_compOf (fun _ h ↦ Or.inl h) (mem_compOf_symm hz) hzK)
    · exact hz_notS0 (Or.inr hzp')
  have hatt_in_Sall : ∀ a ∈ attachOf G S₀ w, a ∈ S_all := fun a ha ↦ by
    rcases ((mem_attachOf_iff).mp ha).left with haL1 | hap'
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp haL1
      exact (hPfinal_supp_iff _).mpr (Or.inl (hPL1_cov j hj (Nat.zero_le j) fun lo hi hM ⟨h1, h2⟩ ↦
        hinK lo hi hM ((inCluster_iff).mpr (Or.inr ⟨hw_notS0,
          Or.inl ⟨L₁[j]'hj, ha, (mem_intervalIntSet_iff).mpr ⟨j, h1, h2, hj, rfl⟩⟩⟩))))
    · exact (hPfinal_supp_iff a).mpr (Or.inr hap')
  have hcomp_eq : compOf G S_all w = compOf G S₀ w := by
    ext z; constructor
    · intro hz; obtain ⟨q, hq⟩ := (mem_compOf_iff).mp hz
      refine (mem_compOf_iff).mpr ⟨q, fun s hs hs0 ↦ ?_⟩
      obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hw_notS0 hs0 (q.takeUntil s hs)
      exact hq a (q.support_takeUntil_subset_support hs haq) (hatt_in_Sall a haA)
    · intro hz; obtain ⟨q, hq⟩ := (mem_compOf_iff).mp hz
      exact (mem_compOf_iff).mpr ⟨q, fun s hs ↦ hcomp_notSall s ((mem_compOf_iff).mpr
        ⟨q.takeUntil s hs, fun u hu ↦ hq u (q.support_takeUntil_subset_support hs hu)⟩)⟩
  refine ⟨hw_notS0, hcomp_eq, ?_⟩
  ext a; constructor
  · intro ha; obtain ⟨haS, y, hy, hay⟩ := (mem_attachOf_iff).mp ha
    rw [hcomp_eq] at hy
    have haS0 : a ∈ S₀ := by
      by_contra h; exact hcomp_notSall a (mem_compOf_of_adj hy hay.symm h) haS
    exact (mem_attachOf_iff).mpr ⟨haS0, y, hy, hay⟩
  · intro ha; obtain ⟨haS0, y, hy, hay⟩ := (mem_attachOf_iff).mp ha
    exact (mem_attachOf_iff).mpr ⟨hatt_in_Sall a ha, y, hcomp_eq.symm ▸ hy, hay⟩

private lemma bounds_outside_all_clusters [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC'_eq : C' = L₁ ++ L₂)
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_sub_BV : ∀ z ∈ p'.support, z ∈ Subtype.val '' B) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.val ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.val y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d).ncard ≤ 2)
    (htutte_noL1 : ∀ w : V, w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) →
      (∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) →
      (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
      ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C') →
        (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2))
    {P_L1_0 : G.Walk (L₁[0]'(List.length_pos_iff.mpr hL1))
      (L₁[L₁.length - 1]'(by have := List.length_pos_iff.mpr hL1; omega))}
    {P_final : G.Walk v u}
    (hPfinal_supp_iff : ∀ t : V, t ∈ P_final.support ↔ t ∈ P_L1_0.support ∨ t ∈ p'.support)
    (hPL1_U : ∀ t ∈ P_L1_0.support, (∃ j : ℕ, 0 ≤ j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t) ∨
      ∃ (lo hi : ℕ), IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi ∧ 0 ≤ lo ∧
        InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t)
    (hPL1_cov : ∀ (j : ℕ) (hj : j < L₁.length), 0 ≤ j →
      (∀ lo hi, IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi →
        ¬ (lo < j ∧ j < hi)) → L₁[j]'hj ∈ P_L1_0.support)
    {w : V} (hw_notP : w ∉ P_final.support)
    (hinK : ∀ (lo hi : ℕ), IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi →
      ¬ InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi w) :
    (attachOf G {t : V | t ∈ P_final.support} w).ncard ≤ 3 ∧
    ((∃ c ∈ compOf G {t : V | t ∈ P_final.support} w, c ∈ C') →
      (attachOf G {t : V | t ∈ P_final.support} w).ncard ≤ 2) := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁ := fun z hzp' hzL1 ↦ by
    obtain ⟨b, -, hbz⟩ := hp'_sub_BV z hzp'; exact b.property (hbz ▸ hzL1)
  obtain ⟨hw_notS0, hcomp_eq, hatt_eq⟩ := comp_attach_eq_outside_all_clusters hL1 hPfinal_supp_iff
    hPL1_U hPL1_cov hw_notP hinK
  rw [hcomp_eq, hatt_eq]
  by_cases hA1 : ∃ a ∈ attachOf G S₀ w, a ∈ L₁
  · have hle1_L1 : (attachOf G S₀ w ∩ {t : V | t ∈ L₁}).ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {a b} ⟨haA, haL1⟩ ⟨hbA, hbL1⟩ ↦ ?_
      by_contra hab
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL1
      rcases lt_or_gt_of_ne (fun hEq ↦ hab (by congr 1) : i ≠ j) with hlt | hgt
      · obtain ⟨lo, hi0, hM, hwK⟩ := exists_maxSpan_covering hw_notS0 hi hj hlt haA hbA
        exact hinK lo hi0 hM hwK
      · obtain ⟨lo, hi0, hM, hwK⟩ := exists_maxSpan_covering hw_notS0 hj hi hgt hbA haA
        exact hinK lo hi0 hM hwK
    have hle2_p' := ncard_attach_path_le_two_of_attach_outerArc hB hp'_sub_BV hB_tutte hA1
    have hsplit_att : attachOf G S₀ w ⊆
        (attachOf G S₀ w ∩ {t : V | t ∈ L₁}) ∪ (attachOf G S₀ w ∩ {t : V | t ∈ p'.support}) :=
      fun a ha ↦ ((mem_attachOf_iff).mp ha).left.elim (fun h1 ↦ Or.inl ⟨ha, h1⟩)
        (fun h2 ↦ Or.inr ⟨ha, h2⟩)
    refine ⟨?_, fun ⟨c, hc_comp, hcC'⟩ ↦ (disjoint_cycle_of_attach_outerArc hCG' hL2 hC'_eq
      hp'_disj_L1 hv2_mem hA1 c hc_comp hcC').elim⟩
    calc (attachOf G S₀ w).ncard
        ≤ ((attachOf G S₀ w ∩ {t : V | t ∈ L₁}) ∪
            (attachOf G S₀ w ∩ {t : V | t ∈ p'.support})).ncard :=
          Set.ncard_le_ncard hsplit_att (Set.toFinite _)
      _ ≤ (attachOf G S₀ w ∩ {t : V | t ∈ L₁}).ncard +
            (attachOf G S₀ w ∩ {t : V | t ∈ p'.support}).ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 2 := add_le_add hle1_L1 hle2_p'
  · push Not at hA1; exact htutte_noL1 w hw_notS0 hA1

/-- Dispatch helper obtaining the outer-block Tutte path `p'` (handling both `|B| ≥ 3` and
`|B| = 2`) together with the boundary edge `L₁.getLast -- L₂.head`. -/
private lemma exists_outerBlock_tuttePath {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC'_eq : C' = L₁ ++ L₂)
    {v u : V} (hL1_head : L₁.head hL1 = v) (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {i : ℕ} (hi : i + 1 < L₂.length) {B : Set ({w : V | w ∉ L₁} : Set V)}
    (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B) (hL2_sub_B : ∀ z ∈ L₂, z ∈ Subtype.val '' B)
    (hreach_B : ∀ x : V, x ∉ Subtype.val '' B →
      ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C →
      ∀ {v' u' : W}, v' ∈ C → u' ∈ C → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C →
        ∃ p : H.Walk v' u', IsTuttePath H C p ∧ e' ∈ p.edges) :
    let B_V : Set V := Subtype.val '' B
    G.Adj (L₁[L₁.length - 1]'(by have := List.length_pos_iff.mpr hL1; omega)) (L₂.head hL2) ∧
    ∃ p' : G.Walk (L₂.head hL2) u, p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ B_V) ∧
      L₂[i + 1]'hi ∈ p'.support ∧
      (∀ d : B_V, d.val ∉ p'.support →
        (∃ x : B_V, x ∈ compOf (G.induce B_V) {t | t.val ∈ p'.support} d ∧
          ∃ y : V, y ∉ B_V ∧ G.Adj x.val y) →
        (attachOf (G.induce B_V) {t | t.val ∈ p'.support} d).ncard ≤ 2) ∧
      (∀ w : V, w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V) →
        (∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) →
        (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
        ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C') →
          (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2)) := by
  classical
  obtain ⟨hC'_nd, -, hadjC'⟩ := hCG'.outer.cycle
  obtain ⟨-, hL2_nd, -⟩ := List.nodup_append.mp (hC'_eq ▸ hC'_nd)
  have hClen : C'.length = L₁.length + L₂.length := by rw [hC'_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  refine ⟨?_, ?_⟩
  · have hm : (L₁.length - 1 + 1) % C'.length = L₁.length := by
      rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
    have h1 : C'[L₁.length - 1]'(by omega) = L₁[L₁.length - 1]'(by omega) := by
      simp only [hC'_eq, List.getElem_append_left (by omega : L₁.length - 1 < L₁.length)]
    have h2 : C'[L₁.length]'(by omega) = L₂.head hL2 := by
      simp only [hC'_eq, List.getElem_append_right le_rfl, Nat.sub_self,
        List.head_eq_getElem_zero hL2]
    simpa only [hm, h1, h2] using hadjC' (L₁.length - 1) (by omega)
  · by_cases hcard3 : 3 ≤ Nat.card (Subtype.val '' B : Set V)
    · exact outerBlock_tuttePath_ge_three hCG' hL1 hL2 hC'_eq hL1_head huL2 hu_ne_v1 hi hB
        hL2_sub_B hreach_B hcard3 ih
    · have hle := Set.ncard_le_ncard (fun z hz ↦ hL2_sub_B z (List.mem_toFinset.mp hz) :
        (L₂.toFinset : Set V) ⊆ Subtype.val '' B) (Set.toFinite _)
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL2_nd,
        ← Nat.card_coe_set_eq] at hle
      have hlast : L₂[i + 1]'hi = L₂.getLast hL2 := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast]
      exact outerBlock_tuttePath_eq_two hCG' hL1 hL2 hC'_eq hL1_head huL2 hu_ne_v1 (by omega)
        hB hL2_sub_B (by omega)

/-- A Tutte path from `v` to `u` that uses the joining edge from the last vertex of `L₁` to
the first vertex of `L₂` and visits the marked vertex `L₂[i + 1]`. It is built by splicing a
block path through the edge from `L₂[i]` to `L₂[i + 1]` into the rerouted `L₁` arc; the last
vertex of `L₂` must be covered, either by this edge or as the endpoint `u`. -/
theorem exists_tuttePath_of_outerBlock {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C' L₁ L₂ : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC'_eq : C' = L₁ ++ L₂)
    {v u : V} (hL1_head : L₁.head hL1 = v) (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {i : ℕ} (hi : i + 1 < L₂.length) {B : Set ({w : V | w ∉ L₁} : Set V)}
    (hcover : i + 2 = L₂.length ∨ u = L₂.getLast hL2)
    (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B) (hL2_sub_B : ∀ z ∈ L₂, z ∈ Subtype.val '' B)
    (hreach_B : ∀ x : V, x ∉ Subtype.val '' B →
      ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C →
      ∀ {v' u' : W}, v' ∈ C → u' ∈ C → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C →
        ∃ p : H.Walk v' u', IsTuttePath H C p ∧ e' ∈ p.edges) :
    ∃ p : G.Walk v u, IsTuttePath G C' p ∧ s(L₁.getLast hL1, L₂.head hL2) ∈ p.edges ∧
      L₂[i + 1]'hi ∈ p.support := by
  classical
  obtain ⟨hv0_v1, p', hp'_path, hp'_sub_BV, hmark, hB_tutte, htutte_noL1⟩ :=
    exists_outerBlock_tuttePath hCG' hL1 hL2 hC'_eq hL1_head huL2 hu_ne_v1 hi hB hL2_sub_B
      hreach_B ih
  have hv2_mem : L₂.getLast hL2 ∈ p'.support := by
    rcases hcover with hlast | hu
    · have heq : L₂.getLast hL2 = L₂[i + 1]'hi := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact heq.symm ▸ hmark
    · exact hu ▸ p'.end_mem_support
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁ := fun z hzp' hzL1 ↦ by
    obtain ⟨b, -, hbz⟩ := hp'_sub_BV z hzp'; exact b.property (hbz ▸ hzL1)
  have hK_disj_p' : ∀ (lo hi : ℕ) (t : V), InCluster G L₁ S₀ lo hi t → t ∉ p'.support :=
    fun lo hi t htK htp' ↦ by
      rcases (inCluster_iff).mp htK with hI | ⟨ht_notS, -⟩
      · obtain ⟨j, _, _, hj, rfl⟩ := (mem_intervalSet_iff).mp hI
        exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
      · exact ht_notS (Or.inr htp')
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  obtain ⟨P_L1_0, hPL1_path, hPL1_U, hPL1_tutte, hPL1_cov⟩ :=
    splice_outerArc_clusters hCG' hL1 hL2 hC'_eq hB huL2 hu_ne_v1 hp'_path hp'_sub_BV hv2_mem
      hB_tutte ih (L₁.length - 1) 0 hL1_pos (by omega) (fun _ _ _ ⟨h1, _⟩ ↦ by omega)
  have hL1_0_v : L₁[0]'hL1_pos = v := by rw [← List.head_eq_getElem_zero hL1, hL1_head]
  let P_L1 : G.Walk v (L₁[L₁.length - 1]'(by omega)) := P_L1_0.copy hL1_0_v rfl
  let P_final : G.Walk v u := P_L1.append (Walk.cons hv0_v1 p')
  have hPL1_supp : P_L1.support = P_L1_0.support := Walk.support_copy _ _ _
  have hPfinal_path : P_final.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hnd2 : (Walk.cons hv0_v1 p').support.Nodup := by
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨fun h ↦ hp'_disj_L1 _ h (List.getElem_mem _), hp'_path.support_nodup⟩
    refine ⟨hPL1_supp ▸ hPL1_path.support_nodup, hnd2.tail, fun a ha b hb hEq ↦ ?_⟩
    subst hEq; rw [Walk.support_cons, List.tail_cons] at hb
    rcases hPL1_U a (hPL1_supp ▸ ha) with ⟨j, _, hj, rfl⟩ | ⟨lo, hi, _, _, htK⟩
    · exact hp'_disj_L1 _ hb (List.getElem_mem hj)
    · exact hK_disj_p' lo hi a htK hb
  have hPfinal_supp_iff : ∀ t : V, t ∈ P_final.support ↔ t ∈ P_L1_0.support ∨ t ∈ p'.support :=
    fun t ↦ by
      rw [Walk.mem_support_append_iff, hPL1_supp, Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim Or.inl
        (fun h2 ↦ h2.elim (fun hEq ↦ Or.inl (hEq ▸ P_L1_0.end_mem_support)) Or.inr),
        fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2))⟩
  have hbounds : ∀ w : V, w ∉ P_final.support →
      (attachOf G {t : V | t ∈ P_final.support} w).ncard ≤ 3 ∧
      ((∃ c ∈ compOf G {t : V | t ∈ P_final.support} w, c ∈ C') →
        (attachOf G {t : V | t ∈ P_final.support} w).ncard ≤ 2) := fun w hw_notP ↦ by
    by_cases hinK : ∃ lo hi, IsMaxSpan G L₁ S₀ lo hi ∧ InCluster G L₁ S₀ lo hi w
    · obtain ⟨lo, hi, hM, hwK⟩ := hinK
      obtain ⟨_, h1, h2⟩ := hPL1_tutte lo hi hM (Nat.zero_le lo) {t : V | t ∈ P_final.support}
        (fun t ht ↦ (hPfinal_supp_iff t).mpr (Or.inl ht))
        (fun t ht ↦ (hPfinal_supp_iff t).mpr (Or.inr ht))
        (fun t htK htS ↦ ((hPfinal_supp_iff t).mp htS).resolve_right (hK_disj_p' lo hi t htK))
        w hwK (fun h ↦ hw_notP ((hPfinal_supp_iff w).mpr (Or.inl h)))
      exact ⟨h1, h2⟩
    · push Not at hinK
      exact bounds_outside_all_clusters hCG' hL1 hL2 hC'_eq hB hp'_sub_BV hv2_mem hB_tutte
        htutte_noL1 hPfinal_supp_iff hPL1_U hPL1_cov hw_notP hinK
  refine ⟨P_final, ⟨hPfinal_path, fun w hw ↦ (hbounds w hw).left, fun x hxC hx ↦
    (hbounds x hx).right ⟨x, self_mem_compOf hx, hxC⟩⟩, ?_, (hPfinal_supp_iff _).mpr
      (Or.inr hmark)⟩
  rw [List.getLast_eq_getElem hL1, Walk.edges_append, List.mem_append]
  exact Or.inr List.mem_cons_self

/-- When a circuit graph `(G, ν, γ, C)` admits no `(v, e)`-separating set (with `v, u ∈ C`,
`v ≠ u`, `e ∈ cycleEdgeSet C`, `u ∉ e`), the induction hypothesis on strictly smaller circuit
graphs produces a `C`-Tutte `v`--`u` path containing `e`. -/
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
  obtain ⟨C', L₁, L₂, hL1, hL2, hCG', hC'_mem, hC'_edges, hC'_eq, hL1_head, he_eq, huL2,
      hu_ne_v1, hL2_len, -⟩ := exists_canonical_outer_split hCG hvC huC hvu heC hu_not_e
  have hno_sep' : ∀ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      ¬ IsVESeparatingSet G C' v e x y pL pR V₂ := fun x y pL pR V₂ hsep ↦
    hno_sep x y pL pR V₂
      { hsep with
        left_mem_cycle := (hC'_mem x).mp hsep.left_mem_cycle
        right_mem_cycle := (hC'_mem y).mp hsep.right_mem_cycle
        mem_cycleEdgeSet_iff := fun e' ↦ by
          rw [← hC'_edges]; exact hsep.mem_cycleEdgeSet_iff e' }
  obtain ⟨B, hB, hL2_sub_B, hreach_B⟩ :=
    exists_outerBlock_of_no_veSep hCG' hL1 hL2 hC'_eq hL1_head he_eq hL2_len hno_sep'
  obtain ⟨p, hp, he, -⟩ := exists_tuttePath_of_outerBlock hCG' hL1 hL2 hC'_eq hL1_head huL2
    hu_ne_v1 (i := L₂.length - 2) (by omega) (Or.inl (by omega)) hB hL2_sub_B hreach_B ih
  exact ⟨p, hp.of_cycle_subset (fun x ↦ (hC'_mem x).mpr), he_eq ▸ he⟩

end IntervalSplicing

end PaperLib.PlanarHamiltonian
