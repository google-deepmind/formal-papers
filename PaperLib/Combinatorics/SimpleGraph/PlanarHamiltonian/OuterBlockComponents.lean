/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockDecomp

/-!
# Complement Component Analysis Outside an Outer Arc and Block Tutte Path

Given a circuit graph `(G, ν, γ, C)` with canonical outer split `C = L₁ ++ L₂`, a single block `B`
of `G - L₁` containing `L₂`, and a Tutte path `p'` inside `B` covering `L₂.getLast`, this module
classifies components of `G - (V(L₁) ∪ V(p'))` according to whether they attach to `L₁`:

* `tutte_bounds_of_disjoint_outerArc`: components with no attachment on `L₁` lie wholly inside
  `Subtype.val '' B` and inherit the Tutte attachment bounds from `p'`.
* `disjoint_cycle_of_attach_outerArc`: components attaching to `L₁` are disjoint from the outer
  cycle `C`.
* `ncard_attach_path_le_two_of_attach_outerArc`: components attaching to `L₁` have at most two
  attachments on `p'`.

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

section ComponentAnalysis

variable {V : Type*}

private lemma comp_subset_block_of_disjoint_outerArc [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ [])
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v₁ u : V} {p' : G.Walk v₁ u} (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    {w : V}
    (hnoL1 : ∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁)
    {y : V} (hy : y ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w) :
    y ∈ Subtype.val '' B := by
  classical
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  by_contra hyB
  have hy_notL1 : y ∉ L₁ := fun h ↦ (notMem_of_mem_compOf hy).right (Or.inl h)
  let S_u : Set V := {z : V | z ∈ L₁} ∪ B_V
  have hy_notSu : y ∉ S_u := fun hm ↦ hm.elim hy_notL1 hyB
  have hcomp_sub : compOf G S_u y ⊆ compOf G S₀ w := by
    rw [← compOf_eq_of_mem hy]
    intro t ht
    obtain ⟨q, hq⟩ := (mem_compOf_iff).mp ht
    exact (mem_compOf_iff).mpr ⟨q, fun z hz hz0 ↦
      hq z hz (hz0.elim Or.inl (fun h ↦ Or.inr (hp'_sub z h)))⟩
  have hnoL1_u : ∀ a ∈ attachOf G S_u y, a ∉ L₁ := fun a ha haL1 ↦ by
    obtain ⟨_, t, ht, hat⟩ := (mem_attachOf_iff).mp ha
    exact hnoL1 a ((mem_attachOf_iff).mpr ⟨Or.inl haL1, t, hcomp_sub ht, hat⟩) haL1
  have hdisjB : ∀ t ∈ compOf G S_u y, ∀ h : t ∉ L₁, (⟨t, h⟩ : ({r : V | r ∉ L₁} : Set V)) ∉ B :=
    fun t ht h htB ↦ (notMem_of_mem_compOf ht).right (Or.inr ⟨⟨t, h⟩, htB, rfl⟩)
  have hle1 : (attachOf G S_u y).ncard ≤ 1 := by
    have hsub : attachOf G S_u y ⊆ attachOf G S_u y ∩ B_V := fun a ha ↦
      ⟨ha, ((mem_attachOf_iff).mp ha).left.resolve_left (hnoL1_u a ha)⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)
  let v : V := L₁.head hL1
  have hvL1 : v ∈ L₁ := List.head_mem hL1
  have hex_b0 : ∃ b0 : V, b0 ≠ v ∧ b0 ≠ y ∧ ∀ a ∈ attachOf G S_u y, a = b0 := by
    by_cases hne : (attachOf G S_u y).Nonempty
    · obtain ⟨b0, hb0⟩ := hne
      exact ⟨b0, fun h ↦ hnoL1_u b0 hb0 (h ▸ hvL1),
        fun h ↦ hy_notSu (h ▸ ((mem_attachOf_iff).mp hb0).left),
        fun a ha ↦ (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 ha hb0⟩
    · exact ⟨v₁, fun h ↦ by
        obtain ⟨t, -, ht⟩ := hp'_sub v₁ p'.start_mem_support
        exact t.property (ht ▸ h ▸ hvL1),
        fun h ↦ hyB (h ▸ hp'_sub v₁ p'.start_mem_support), fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
  obtain ⟨b0, hb0v, hb0y, hb0_all⟩ := hex_b0
  obtain ⟨q, hqb0⟩ := hCG.exists_walk_notMem hb0y.symm hb0v.symm
  obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hy_notSu (Or.inl hvL1) q
  exact hqb0 (hb0_all a haA ▸ haq)

private lemma comp_attach_image_eq_of_disjoint_outerArc {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} {v₁ u : V} {p' : G.Walk v₁ u}
    (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    {qB : (G.induce (Subtype.val '' B : Set V)).Walk ⟨v₁, hp'_sub v₁ p'.start_mem_support⟩
      ⟨u, hp'_sub u p'.end_mem_support⟩}
    (hqB_supp : qB.support.map Subtype.val = p'.support)
    {w : V} (hwB : w ∈ Subtype.val '' B)
    (hB_sub : ∀ y ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, y ∈ Subtype.val '' B)
    (hnoL1 : ∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) :
    let B_V : Set V := Subtype.val '' B
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ = compOf G S₀ w ∧
    Subtype.val '' attachOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ = attachOf G S₀ w := by
  classical
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hpre : Subtype.val ⁻¹' S₀ = {t : B_V | t ∈ qB.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₀, Set.mem_union]
    constructor
    · rintro (hL | hp)
      · obtain ⟨b, -, hb⟩ := t.property; exact (b.property (hb ▸ hL)).elim
      · rw [← hqB_supp, List.mem_map] at hp
        obtain ⟨a, ha, hat⟩ := hp
        obtain rfl : a = t := Subtype.ext hat
        exact ha
    · intro ht; exact Or.inr (hqB_supp ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hcomp_eq : Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ =
      compOf G S₀ w := by
    ext y
    constructor
    · rw [← hpre]; exact fun hy ↦ compOf_induce_image_subset hy
    · intro hy
      have hyB : y ∈ B_V := hB_sub y hy
      obtain ⟨q, hq⟩ := (mem_compOf_iff).mp hy
      have hqB' : ∀ z ∈ q.support, z ∈ B_V := fun z hz ↦
        hB_sub z ((mem_compOf_iff).mpr ⟨q.takeUntil z hz, fun t ht ↦
          hq t (q.support_takeUntil_subset_support hz ht)⟩)
      have hq_sup : (q.induce B_V hqB').support.map Subtype.val = q.support :=
        (Walk.support_map (Embedding.induce B_V).toHom (q.induce B_V hqB')).symm.trans
          (congrArg Walk.support (Walk.map_induce q hqB'))
      refine ⟨⟨y, hyB⟩, (mem_compOf_iff).mpr ⟨q.induce B_V hqB', fun t ht htp ↦ ?_⟩, rfl⟩
      have ht_S0 : t.val ∈ S₀ := by
        have ht_pre : t ∈ Subtype.val ⁻¹' S₀ := hpre.symm ▸ htp
        exact ht_pre
      exact hq t.val (hq_sup ▸ List.mem_map_of_mem ht) ht_S0
  refine ⟨hcomp_eq, ?_⟩
  ext a
  constructor
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨ha'q, y', hy', ha'y'⟩ := (mem_attachOf_iff).mp ha'
    have ha'S : a'.val ∈ S₀ := by
      have ha'_pre : a' ∈ Subtype.val ⁻¹' S₀ := hpre.symm ▸ ha'q
      exact ha'_pre
    exact (mem_attachOf_iff).mpr ⟨ha'S, y'.val, hcomp_eq ▸ ⟨y', hy', rfl⟩, ha'y'⟩
  · intro ha
    obtain ⟨haS, y, hy, hay⟩ := (mem_attachOf_iff).mp ha
    have haB : a ∈ B_V := hp'_sub a (haS.resolve_left (hnoL1 a ha))
    have ha_q : (⟨a, haB⟩ : B_V) ∈ qB.support := by
      have ha_pre : (⟨a, haB⟩ : B_V) ∈ Subtype.val ⁻¹' S₀ := haS
      rwa [hpre] at ha_pre
    obtain ⟨y', hy', rfl⟩ : y ∈ Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support}
        ⟨w, hwB⟩ := hcomp_eq.symm ▸ hy
    exact ⟨⟨a, haB⟩, (mem_attachOf_iff).mpr ⟨ha_q, y', hy', hay⟩, rfl⟩

/-- Components of `G - (V(L₁) ∪ V(p'))` that do not attach to `L₁` lie completely inside
`Subtype.val '' B`, and inherit both Tutte attachment bounds from `p'`. -/
theorem tutte_bounds_of_disjoint_outerArc [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ [])
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v₁ u : V} {p' : G.Walk v₁ u} (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    {C_B : List (Subtype.val '' B : Set V)}
    (hC_B_outer : ∀ x : (Subtype.val '' B : Set V), x.val ∈ C → x ∈ C_B)
    {qB : (G.induce (Subtype.val '' B : Set V)).Walk ⟨v₁, hp'_sub v₁ p'.start_mem_support⟩
      ⟨u, hp'_sub u p'.end_mem_support⟩}
    (hqB_supp : qB.support.map Subtype.val = p'.support)
    (hqB_tutte : IsTuttePath (G.induce (Subtype.val '' B : Set V)) C_B qB)
    {w : V} (hw : w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (hnoL1 : ∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) :
    (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
    ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C) →
      (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2) := by
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hB_sub : ∀ y ∈ compOf G S₀ w, y ∈ B_V := fun y hy ↦
    comp_subset_block_of_disjoint_outerArc hCG hL1 hB hp'_sub hnoL1 hy
  have hwB : w ∈ B_V := hB_sub w (self_mem_compOf hw)
  obtain ⟨hcomp_eq, hatt_eq⟩ :=
    comp_attach_image_eq_of_disjoint_outerArc hp'_sub hqB_supp hwB hB_sub hnoL1
  have hncard : (attachOf G S₀ w).ncard =
      (attachOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩).ncard := by
    rw [← hatt_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hw'_not : (⟨w, hwB⟩ : B_V) ∉ qB.support := fun hm ↦
    hw (Or.inr (hqB_supp ▸ List.mem_map.mpr ⟨⟨w, hwB⟩, hm, rfl⟩))
  refine ⟨by rw [hncard]; exact hqB_tutte.attach_le_three ⟨w, hwB⟩ hw'_not, fun ⟨c, hcM, hcC⟩ ↦ ?_⟩
  rw [hncard]
  obtain ⟨c', hc', rfl⟩ : c ∈ Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ :=
    hcomp_eq.symm ▸ hcM
  exact hqB_tutte.attach_le_two_of_hit_cycle hc' (hC_B_outer c' hcC)

/-- Any component `compOf G S₀ w` attaching to the deleted outer arc `L₁` is disjoint from the
outer cycle `C` whenever `p'` connects `L₂.head` to `u` inside `G - L₁` and covers `L₂.getLast`. -/
theorem disjoint_cycle_of_attach_outerArc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {w : V} (hA1 : ∃ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∈ L₁) :
    ∀ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∉ C := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  intro c hcM hcC
  have hc_notS0 : c ∉ S₀ := (notMem_of_mem_compOf hcM).right
  have hc_L2 : c ∈ L₂ :=
    (List.mem_append.mp (hC_eq ▸ hcC)).resolve_left (fun h ↦ hc_notS0 (Or.inl h))
  obtain ⟨k, hk, hc_eq⟩ := List.mem_iff_getElem.mp hc_L2
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    subst hk0
    exact hc_notS0 (Or.inr (hc_eq ▸ List.head_eq_getElem_zero hL2 ▸ p'.start_mem_support))
  have hk_lt : k < L₂.length - 1 := by
    by_contra h1; have hkl : k = L₂.length - 1 := by omega
    subst hkl
    exact hc_notS0 (Or.inr (hc_eq ▸ List.getLast_eq_getElem hL2 ▸ hv2_mem))
  obtain ⟨a, ha_att, haL1⟩ := hA1
  obtain ⟨-, y, hyM, hay⟩ := (mem_attachOf_iff).mp ha_att
  obtain ⟨j, hj, ha_eq⟩ := List.mem_iff_getElem.mp haL1
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hyM) hcM)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hCj : C[j]'(by omega) = a := by simp only [hC_eq, List.getElem_append_left hj, ha_eq]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp only [hC_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.head_eq_getElem_zero hL2]
  have hCc : C[L₁.length + k]'(by omega) = c := by
    simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      hc_eq]
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCv2 : C[C.length - 1]'(by omega) = L₂.getLast hL2 := by
    rw [← List.getLast_eq_getElem hC_ne]
    simp only [hC_eq, List.getLast_append_of_ne_nil _ hL2]
  obtain ⟨t, ht1, ht2⟩ := hCG.outer.exists_mem_support_of_alternating
    (i := j) (j := L₁.length) (k := L₁.length + k) (l := C.length - 1)
    hj (by omega) (by omega) (by omega)
    ((Walk.cons hay q).copy hCj.symm hCc.symm)
    ((p'.takeUntil (L₂.getLast hL2) hv2_mem).copy hCv1.symm hCv2.symm)
  simp only [Walk.support_copy] at ht1 ht2
  have ht_p' : t ∈ p'.support := p'.support_takeUntil_subset_support hv2_mem ht2
  rcases List.mem_cons.mp ht1 with rfl | htq
  · exact hp'_disj_L1 t ht_p' haL1
  · exact hq t htq (Or.inr ht_p')

private lemma exists_first_exit_prefix {G : SimpleGraph V} {B_V : Set V} {u0 b0 : V}
    (g : G.Walk u0 b0) (hu0 : u0 ∈ B_V) (hb0 : b0 ∉ B_V) :
    ∃ (x0 y0 : V) (g1 : G.Walk u0 x0),
      x0 ∈ B_V ∧ y0 ∉ B_V ∧ G.Adj x0 y0 ∧
      ∀ t ∈ g1.support, t ∈ B_V ∧ t ∈ g.support ∧ t ≠ b0 := by
  classical
  induction g with
  | nil => exact (hb0 hu0).elim
  | @cons u1 u2 b1 hu12 g' ihg =>
    by_cases hu2B : u2 ∈ B_V
    · obtain ⟨x0, y0, g1, hx0B, hy0B, hxy0, hg1⟩ := ihg hu2B hb0
      refine ⟨x0, y0, Walk.cons hu12 g1, hx0B, hy0B, hxy0, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hu0, List.mem_cons_self, fun hEq ↦ hb0 (hEq ▸ hu0)⟩
      · obtain ⟨htB, htg', htb1⟩ := hg1 t ht'
        exact ⟨htB, List.mem_cons_of_mem u1 htg', htb1⟩
    · refine ⟨u1, u2, Walk.nil, hu0, hu2B, hu12, fun t ht ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at ht
      exact ⟨ht ▸ hu0, ht ▸ List.mem_cons_self, fun hEq ↦ hb0 (hEq ▸ ht ▸ hu0)⟩

private lemma attach_path_subset_block_attach {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v₁ u : V} {p' : G.Walk v₁ u} (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    {w d : V} (hdM : d ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w)
    (hdB : d ∈ Subtype.val '' B) :
    attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w ∩ {z : V | z ∈ p'.support} ⊆
      Subtype.val '' attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support}
        ⟨d, hdB⟩ := by
  let V_H : Set V := {t : V | t ∉ L₁}
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hd_notp' : d ∉ p'.support := fun h ↦ (notMem_of_mem_compOf hdM).right (Or.inr h)
  rintro z ⟨hz_att, hzp'⟩
  obtain ⟨-, y, hyM, hzy⟩ := (mem_attachOf_iff).mp hz_att
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hdM) hyM)
  let q_dz : G.Walk d z := q.concat hzy.symm
  have hq_VH : ∀ t ∈ q_dz.support, t ∈ V_H := fun t ht htL1 ↦ by
    simp only [q_dz, Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with htq | rfl
    · exact hq t htq (Or.inl htL1)
    · obtain ⟨b, -, hb⟩ := hp'_sub t hzp'; exact b.property (hb ▸ htL1)
  have hd_B : (⟨d, hq_VH d q_dz.start_mem_support⟩ : V_H) ∈ B := by
    obtain ⟨b, hbB, hbd⟩ := hdB
    have hEq : (⟨d, hq_VH d q_dz.start_mem_support⟩ : V_H) = b := Subtype.ext hbd.symm
    exact hEq ▸ hbB
  have hz_B : (⟨z, hq_VH z q_dz.end_mem_support⟩ : V_H) ∈ B := by
    obtain ⟨b, hbB, hbz⟩ := hp'_sub z hzp'
    have hEq : (⟨z, hq_VH z q_dz.end_mem_support⟩ : V_H) = b := Subtype.ext hbz.symm
    exact hEq ▸ hbB
  obtain ⟨r, hr⟩ := IsBlock.exists_walk_inside_of_walk hB hd_B hz_B (q_dz.induce V_H hq_VH)
  have hqdz_sup : (q_dz.induce V_H hq_VH).support.map Subtype.val = q_dz.support :=
    (Walk.support_map (Embedding.induce V_H).toHom (q_dz.induce V_H hq_VH)).symm.trans
      (congrArg Walk.support (Walk.map_induce q_dz hq_VH))
  have hr_not_p' : ∀ t ∈ r.support, t.val ≠ z → t.val ∉ p'.support := fun t ht htz htp' ↦ by
    have ht_qdz : t.val ∈ q_dz.support := hqdz_sup ▸ List.mem_map_of_mem (hr t ht).right
    simp only [q_dz, Walk.support_concat, List.mem_append, List.mem_singleton] at ht_qdz
    exact hq t.val (ht_qdz.resolve_right htz) (Or.inr htp')
  let rG : G.Walk d z := r.map (Embedding.induce V_H).toHom
  have hrG_sup : rG.support = r.support.map Subtype.val :=
    Walk.support_map (Embedding.induce V_H).toHom r
  have hrG_in_BV : ∀ x ∈ rG.support, x ∈ B_V := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (hrG_sup ▸ hx)
    exact ⟨t, (hr t ht).left, rfl⟩
  let rB := (rG.induce B_V hrG_in_BV).copy (Subtype.ext rfl) (Subtype.ext rfl)
  obtain ⟨att, hatt, hatt_r⟩ := exists_mem_attachOf_of_walk (S := {t : B_V | t.val ∈ p'.support})
    (w := ⟨d, hdB⟩) (z := ⟨z, hp'_sub z hzp'⟩) hd_notp' hzp' rB
  rw [Walk.support_copy] at hatt_r
  have hrB_sup : (rG.induce B_V hrG_in_BV).support.map Subtype.val = r.support.map Subtype.val :=
    ((Walk.support_map (Embedding.induce B_V).toHom (rG.induce B_V hrG_in_BV)).symm.trans
      (congrArg Walk.support (Walk.map_induce rG hrG_in_BV))).trans
      (Walk.support_map (Embedding.induce V_H).toHom r)
  obtain ⟨t, ht_r, hta⟩ := List.mem_map.mp (hrB_sup ▸ List.mem_map_of_mem hatt_r)
  have hatt_eq : att.val = z := by
    by_contra hne
    exact hr_not_p' t ht_r (hta.symm ▸ hne) (hta.symm ▸ ((mem_attachOf_iff).mp hatt).left)
  exact ⟨att, hatt, hatt_eq⟩

/-- Any component `compOf G S₀ w` attaching to the deleted outer arc `L₁` has at most two
attachments on the block Tutte path `p'`. -/
theorem ncard_attach_path_le_two_of_attach_outerArc [Finite V] {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v₁ u : V} {p' : G.Walk v₁ u} (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.val ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.val y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d).ncard ≤ 2)
    {w : V} (hA1 : ∃ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∈ L₁) :
    (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w ∩
      {z : V | z ∈ p'.support}).ncard ≤ 2 := by
  classical
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  by_cases hhitB : ∃ d ∈ compOf G S₀ w, d ∈ B_V
  · obtain ⟨d, hdM, hdB⟩ := hhitB
    have hd_notp' : d ∉ p'.support := fun h ↦ (notMem_of_mem_compOf hdM).right (Or.inr h)
    have hsub := attach_path_subset_block_attach hB hp'_sub hdM hdB
    have hhit_out : ∃ x : B_V,
        x ∈ compOf (G.induce B_V) {t | t.val ∈ p'.support} ⟨d, hdB⟩ ∧
        ∃ y : V, y ∉ B_V ∧ G.Adj x.val y := by
      obtain ⟨a, ha_att, haL1⟩ := hA1
      obtain ⟨-, y, hyM, hay⟩ := (mem_attachOf_iff).mp ha_att
      obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hdM) hyM)
      have ha_notB : a ∉ B_V := fun ⟨t, _, hta⟩ ↦ t.property (hta ▸ haL1)
      obtain ⟨x0, y0, g1, hx0B, hy0B, hxy0, hg1⟩ :=
        exists_first_exit_prefix (q.concat hay.symm) hdB ha_notB
      have hg1_sup : (g1.induce B_V fun t ht ↦ (hg1 t ht).left).support.map Subtype.val =
          g1.support :=
        (Walk.support_map (Embedding.induce B_V).toHom
          (g1.induce B_V fun t ht ↦ (hg1 t ht).left)).symm.trans
          (congrArg Walk.support (Walk.map_induce g1 _))
      refine ⟨⟨x0, hx0B⟩, (mem_compOf_iff).mpr
        ⟨g1.induce B_V fun t ht ↦ (hg1 t ht).left, fun t ht htp' ↦ ?_⟩, y0, hy0B, hxy0⟩
      obtain ⟨-, ht_qda, ht_nea⟩ := hg1 t.val (hg1_sup ▸ List.mem_map_of_mem ht)
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at ht_qda
      exact hq t.val (ht_qda.resolve_right ht_nea) (Or.inr htp')
    calc (attachOf G S₀ w ∩ {z : V | z ∈ p'.support}).ncard
        ≤ (Subtype.val '' attachOf (G.induce B_V) {t | t.val ∈ p'.support} ⟨d, hdB⟩).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (attachOf (G.induce B_V) {t | t.val ∈ p'.support} ⟨d, hdB⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ ≤ 2 := hB_tutte ⟨d, hdB⟩ hd_notp' hhit_out
  · push Not at hhitB
    have hdisjB : ∀ y ∈ compOf G S₀ w, ∀ h : y ∉ L₁, (⟨y, h⟩ : ({t : V | t ∉ L₁} : Set V)) ∉ B :=
      fun y hy h hyB ↦ hhitB y hy ⟨⟨y, h⟩, hyB, rfl⟩
    have hsub : attachOf G S₀ w ∩ {z : V | z ∈ p'.support} ⊆ attachOf G S₀ w ∩ B_V :=
      fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, hp'_sub z hz2⟩
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)).trans (by omega)

end ComponentAnalysis

end PaperLib.PlanarHamiltonian
