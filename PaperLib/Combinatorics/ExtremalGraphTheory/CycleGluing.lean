module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Ore Hamiltonian-Connectedness, Two-Path Cycle Gluing, and Endpoint Degree Bounds

This module establishes cycle-gluing and path-length theorems for finite simple graphs:

1. **Ore's Hamiltonian-connectedness (`exists_isPath_hamiltonian_of_ore`)**: proved from
   Bondy–Chvátal closure (`isHamiltonian_bondyChvatalClosure_iff`) via an auxiliary apex vertex
   adjacent only to the two prescribed endpoints.
2. **Two-disjoint-paths cycle gluing (`exists_two_disjoint_paths_between_sets`,
   `exists_cycle_of_two_disjoint_paths_from_set_to_cycle`,
   `exists_cycle_of_two_disjoint_paths_between_cycles`)**: Menger's set-to-set theorem in a
   `2`-vertex-connected graph yields long cycles from a set with long internal paths or from
   two vertex-disjoint cycles.
3. **Small `2`-connected block path-length lemma
   (`exists_isPath_length_ge_of_isVertexConnected_two_except_one_small`)**: when `|V| ≤ 2d - 2`
   and every vertex except at most one `c₀` has degree `≥ d`, every pair of distinct vertices is
   connected by a path of length `≥ d`.
4. **Maximal-path endpoint degree bound
   (`degree_le_extCircumference_sub_one_of_neighbors_on_path`)**: an endpoint of a path
   containing all of its neighbors has degree at most `G.extCircumference - 1`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Ore's Hamiltonian-connectedness and two-disjoint-paths cycle gluing -/

section OreAndGluing

variable {V : Type*} {G : SimpleGraph V}

/-- Auxiliary graph on `Option V` where `none` is adjacent only to `some u` and `some v`. -/
private def pairApexGraph (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some x => x = u ∨ x = v
    | some x, none => x = u ∨ x = v
    | some x, some y => G.Adj x y
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | none => exact h
    | some x => exact G.loopless.irrefl x h⟩

private local instance instDecidableRelPairApex [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    DecidableRel (pairApexGraph G u v).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [pairApexGraph] <;> infer_instance

private lemma degree_pairApexGraph_ge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u v x : V) :
    G.degree x ≤ (pairApexGraph G u v).degree (some x) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have himg : (G.neighborFinset x).image Option.some ⊆
      (pairApexGraph G u v).neighborFinset (some x) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  rw [← Finset.card_image_of_injective _ (Option.some_injective V)]
  exact Finset.card_le_card himg

/-- **Ore's Hamiltonian-connectedness theorem**: if `3 ≤ Fintype.card V` and every pair of
distinct non-adjacent vertices has degree sum at least `Fintype.card V + 1`, then between any two
distinct vertices `u, v` there is a Hamiltonian `(u, v)`-path (length `Fintype.card V - 1`). -/
theorem exists_isPath_hamiltonian_of_ore [Fintype V] [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ x y : V, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    {u v : V} (huv : u ≠ v) :
    ∃ P : G.Walk u v, P.IsPath ∧ P.length = Fintype.card V - 1 := by
  classical
  let H := pairApexGraph G u v
  have hcardH : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have h3H : 3 ≤ Fintype.card (Option V) := by omega
  have hstep_some : ∀ x y : V, x ≠ y → (H.bondyChvatalStep).Adj (some x) (some y) := by
    intro x y hxy
    rw [bondyChvatalStep_adj_iff_degree]
    refine ⟨by simpa using hxy, ?_⟩
    by_cases hadj : G.Adj x y
    · exact Or.inl hadj
    · refine Or.inr ?_
      have hx : G.degree x ≤ H.degree (some x) := degree_pairApexGraph_ge (G := G) u v x
      have hy : G.degree y ≤ H.degree (some y) := degree_pairApexGraph_ge (G := G) u v y
      have hsum := hore x y hxy hadj
      omega
  have hstep_none_u : (H.bondyChvatalStep).Adj none (some u) :=
    le_bondyChvatalStep H (Or.inl rfl)
  have hstep_none_v : (H.bondyChvatalStep).Adj none (some v) :=
    le_bondyChvatalStep H (Or.inr rfl)
  have hHstep_ham : H.bondyChvatalStep.IsHamiltonian := by
    let rest : List V := ((Finset.univ.erase u).erase v).toList
    have hrest_nd : rest.Nodup := Finset.nodup_toList _
    have hu_not : u ∉ rest := by simp [rest]
    have hv_not : v ∉ rest := by simp [rest]
    have hrest_len : rest.length = Fintype.card V - 2 := by
      simp only [rest, Finset.length_toList]
      rw [Finset.card_erase_of_mem (by simp [huv.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hex_walk : ∀ (l : List V) (start : V), l.Nodup → start ∉ l → v ∉ l → start ≠ v →
        ∃ w : H.bondyChvatalStep.Walk (some start) (some v),
          w.support = (start :: l ++ [v]).map Option.some := by
      intro l
      induction l with
      | nil =>
        intro start _ _ _ hsv
        exact ⟨Walk.cons (hstep_some start v hsv) .nil, by simp⟩
      | cons a tl ih =>
        intro start hnd hstart hv' hsv
        have ha_ne_start : start ≠ a := fun h ↦ hstart (h ▸ List.mem_cons_self)
        have ha_ne_v : a ≠ v := fun h ↦ hv' (h ▸ List.mem_cons_self)
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
        have ha_not_tl : a ∉ tl := (List.nodup_cons.mp hnd).1
        have hv_not_tl : v ∉ tl := fun h ↦ hv' (List.mem_cons_of_mem _ h)
        obtain ⟨w, hw⟩ := ih a htl_nd ha_not_tl hv_not_tl ha_ne_v
        exact ⟨Walk.cons (hstep_some start a ha_ne_start) w, by
          simp [Walk.support_cons, hw]⟩
    obtain ⟨w, hw⟩ := hex_walk rest u hrest_nd hu_not hv_not huv
    let cyc : H.bondyChvatalStep.Walk none none :=
      Walk.cons hstep_none_u (w.concat hstep_none_v.symm)
    have hcyc_supp : cyc.support = none :: (u :: rest ++ [v]).map Option.some ++ [none] := by
      simp [cyc, Walk.support_cons, Walk.support_concat, hw]
    have hlist_nd : (u :: rest ++ [v]).Nodup := by
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun h ↦ ?_,
        List.nodup_append.mpr ⟨hrest_nd, List.nodup_singleton v, fun a ha b hb hab ↦ ?_⟩⟩
      · rw [List.mem_append, List.mem_singleton] at h
        exact h.elim hu_not huv
      · rw [List.mem_singleton] at hb; subst hb; subst hab; exact hv_not ha
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, hw]
      exact hlist_nd.map (Option.some_injective V)
    have hnone_not_w : none ∉ w.support := by rw [hw]; simp
    have hwc_path : (w.concat hstep_none_v.symm).IsPath := by
      rw [Walk.concat_eq_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hw_path.support_nodup, by simp, fun a ha b hb hab ↦ ?_⟩
      subst hab
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hb
      exact hnone_not_w (hb ▸ ha)
    have hcyc_isCycle : cyc.IsCycle := by
      have htrail : cyc.IsTrail := by
        rw [Walk.isTrail_def]
        dsimp only [cyc]
        rw [Walk.edges_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hwc_path.isTrail.edges_nodup⟩
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem_w | hmem_end
        · exact hnone_not_w (Walk.fst_mem_support_of_mem_edges w hmem_w)
        · rcases Sym2.eq_iff.mp hmem_end with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · exact huv (Option.some.inj h2)
      have htail_nd : cyc.support.tail.Nodup := by
        rw [hcyc_supp]
        have h1 : (none :: (u :: rest ++ [v]).map Option.some ++ [none]).tail =
            (u :: rest ++ [v]).map Option.some ++ [none] := rfl
        rw [h1, List.nodup_append]
        refine ⟨hlist_nd.map (Option.some_injective V), List.nodup_singleton none,
          fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb; subst hab
        simp at ha
      have hcyc_ne : cyc ≠ .nil := by
        intro h
        rw [h] at hcyc_supp
        simp at hcyc_supp
      exact ⟨⟨htrail, hcyc_ne⟩, htail_nd⟩
    have hcyc_ham : cyc.IsHamiltonianCycle := by
      rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
      refine ⟨hcyc_isCycle, ?_⟩
      have h1 := Walk.length_support cyc
      rw [hcyc_supp, List.length_append, List.length_cons, List.length_map,
        List.length_append, List.length_cons, hrest_len, List.length_singleton,
        List.length_singleton] at h1
      omega
    exact fun _ ↦ ⟨none, cyc, hcyc_ham⟩
  have hH_ham : H.IsHamiltonian := by
    rw [← isHamiltonian_bondyChvatalClosure_iff h3H]
    exact hHstep_ham.mono (bondyChvatalStep_le_bondyChvatalClosure H)
  have : Nontrivial (Option V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH_ham.exists_isHamiltonianCycle none
  have hlen_c : c.length = Fintype.card V + 1 := by rw [hc.length_eq, hcardH]
  cases c with
  | nil => simp at hlen_c
  | @cons _ b1 _ h1 c1 =>
    have hb1 : b1 = some u ∨ b1 = some v := by
      cases b1 with
      | none => exact h1.elim
      | some x =>
        rcases h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hc1_path : c1.IsPath := by simpa using hc.isCycle.isPath_tail
    have hc1_len : c1.length = Fintype.card V := by simp at hlen_c; omega
    have hc1_ne : ¬ c1.Nil := by rw [Walk.not_nil_iff_lt_length]; omega
    let q := c1.dropLast
    have hq_path : q.IsPath := hc1_path.dropLast
    have hq_len : q.length = Fintype.card V - 1 := by
      simp [q, Walk.length_dropLast, hc1_len]
    have hnone_not : none ∉ q.support := fun hmem ↦ by
      have hnd := hc1_path.support_nodup
      rw [← c1.support_dropLast_concat hc1_ne, List.nodup_append'] at hnd
      exact hnd.2.2 hmem (List.mem_singleton_self none)
    have hq_end : H.Adj c1.penultimate none := c1.adj_penultimate hc1_ne
    have hpen : c1.penultimate = some u ∨ c1.penultimate = some v := by
      cases hpe : c1.penultimate with
      | none => rw [hpe] at hq_end; exact hq_end.elim
      | some x =>
        rw [hpe] at hq_end
        rcases hq_end with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hne_ends : b1 ≠ c1.penultimate := by
      intro heq
      generalize hq'_eq : q.copy rfl heq.symm = q'
      have hq'_nd : q'.support.Nodup := by
        rw [← hq'_eq, Walk.support_copy]
        exact hq_path.support_nodup
      have hq'_len : q'.length = Fintype.card V - 1 := by
        rw [← hq'_eq, Walk.length_copy, hq_len]
      cases q' with
      | nil => simp at hq'_len; omega
      | cons _ q'' =>
        rw [Walk.support_cons, List.nodup_cons] at hq'_nd
        exact hq'_nd.1 q''.end_mem_support
    have hlift : ∀ {a b : Option V} (w : H.Walk a b), none ∉ w.support →
        ∀ (x y : V), a = some x → b = some y →
        ∃ p : G.Walk x y, p.length = w.length ∧ w.support = p.support.map Option.some := by
      intro a b w
      induction w with
      | nil =>
        intro _ x y hx hy
        have hxy : x = y := Option.some.inj (hx.symm.trans hy)
        subst hxy
        exact ⟨.nil, rfl, by simp [hx]⟩
      | @cons a' b' c' hadj w' ih =>
        intro hno x y hx hy
        subst hx
        cases b' with
        | none =>
          exact (hno (by simp [Walk.support_cons])).elim
        | some z =>
          have hno' : none ∉ w'.support := fun h ↦ hno (List.mem_cons_of_mem _ h)
          obtain ⟨p', hp'len, hp'supp⟩ := ih hno' z y rfl hy
          have hadjG : G.Adj x z := hadj
          refine ⟨Walk.cons hadjG p', ?_, ?_⟩
          · simp [Walk.length_cons, hp'len]
          · simp [Walk.support_cons, hp'supp]
    rcases hb1 with rfl | rfl <;> rcases hpen with hp_eq | hp_eq
    · exact (hne_ends hp_eq.symm).elim
    · obtain ⟨p, hplen, hpsupp⟩ := hlift q hnone_not u v rfl hp_eq
      have hp_path : p.IsPath :=
        Walk.isPath_def p |>.mpr (List.Nodup.of_map Option.some (hpsupp ▸ hq_path.support_nodup))
      exact ⟨p, hp_path, by omega⟩
    · obtain ⟨p, hplen, hpsupp⟩ := hlift q hnone_not v u rfl hp_eq
      have hp_path : p.IsPath :=
        Walk.isPath_def p |>.mpr (List.Nodup.of_map Option.some (hpsupp ▸ hq_path.support_nodup))
      exact ⟨p.reverse, hp_path.reverse, by rw [Walk.length_reverse]; omega⟩
    · exact (hne_ends hp_eq.symm).elim

/-- In a `2`-vertex-connected graph `G`, between any two vertex sets `A, C` of size at least `2`,
there exist two vertex-disjoint paths from `A` to `C` whose internal vertices lie in neither `A`
nor `C`. -/
lemma exists_two_disjoint_paths_between_sets [Finite V]
    (h2 : G.IsVertexConnected 2) {A C : Finset V} (hA : 2 ≤ A.card) (hC : 2 ≤ C.card) :
    ∃ (a b : Fin 2 → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ C) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ C) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  rw [← forall_exists_walk_iff_exists_paths (G := G) A C 2]
  intro X hX
  have hX_enc : (X : Set V).encard < 2 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hX
  have hpre := (isVertexConnected_iff.mp h2).2 hX_enc
  have hexA : ∃ a ∈ A, a ∉ X := by
    by_contra h
    push Not at h
    have : A.card ≤ X.card := Finset.card_le_card h
    omega
  have hexC : ∃ c ∈ C, c ∉ X := by
    by_contra h
    push Not at h
    have : C.card ≤ X.card := Finset.card_le_card h
    omega
  rcases hexA with ⟨a, haA, haX⟩
  rcases hexC with ⟨c, hcC, hcX⟩
  obtain ⟨p⟩ := hpre ⟨a, haX⟩ ⟨c, hcX⟩
  let f := (Embedding.induce (G := G) (↑X : Set V)ᶜ).toHom
  refine ⟨a, haA, c, hcC, p.map f, fun v hv ↦ ?_⟩
  have hv' : v ∈ p.support.map f := by
    rw [← Walk.support_map f p]
    exact hv
  rw [List.mem_map] at hv'
  rcases hv' with ⟨y, _, rfl⟩
  exact y.property

private lemma two_le_card_toFinset_of_isCycle [DecidableEq V] {v₀ : V} {D : G.Walk v₀ v₀}
    (hD : D.IsCycle) : 2 ≤ D.support.toFinset.card := by
  have hlen := hD.three_le_length
  have h0 : cycleVert D ⟨0, by omega⟩ ∈ D.support.toFinset :=
    List.mem_toFinset.mpr (cycleVert_mem_support D _)
  have h1 : cycleVert D ⟨1, by omega⟩ ∈ D.support.toFinset :=
    List.mem_toFinset.mpr (cycleVert_mem_support D _)
  have hne : cycleVert D ⟨0, by omega⟩ ≠ cycleVert D ⟨1, by omega⟩ := fun h ↦ by
    have := cycleVert_injective hD h; simp at this
  have hsub : ({cycleVert D ⟨0, by omega⟩, cycleVert D ⟨1, by omega⟩} : Finset V) ⊆
      D.support.toFinset := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({cycleVert D ⟨0, by omega⟩, cycleVert D ⟨1, by omega⟩} : Finset V).card :=
        (Finset.card_pair hne).symm
    _ ≤ D.support.toFinset.card := Finset.card_le_card hsub

private lemma exists_cycle_long_arc_path {v₀ : V} {D : G.Walk v₀ v₀} (hD : D.IsCycle)
    {u v : V} (hu : u ∈ D.support) (hv : v ∈ D.support) (huv : u ≠ v) :
    ∃ P : G.Walk u v,
      P.IsPath ∧ (D.length + 1) / 2 ≤ P.length ∧ ∀ z ∈ P.support, z ∈ D.support := by
  obtain ⟨i0, hi0⟩ := exists_cycleVert_eq hD hu
  obtain ⟨i1, hi1⟩ := exists_cycleVert_eq hD hv
  have hi01 : i0 ≠ i1 := fun h ↦ huv (hi0.symm.trans (h ▸ hi1))
  have hposD : 0 < D.length := by have := hD.three_le_length; omega
  let d1 := (i1.val + D.length - i0.val) % D.length
  let d2 := D.length - d1
  have hd1_eq : (i0.val ≤ i1.val → d1 = i1.val - i0.val) ∧
      (¬ i0.val ≤ i1.val → d1 = i1.val + D.length - i0.val) := by
    have h0' := i0.isLt; have h1' := i1.isLt
    constructor
    · intro hle
      dsimp [d1]
      have h' : i1.val + D.length - i0.val = (i1.val - i0.val) + D.length := by omega
      rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · intro hnot
      dsimp [d1]
      exact Nat.mod_eq_of_lt (by omega)
  have hd1_pos : 0 < d1 := by
    by_contra h0; apply hi01; apply Fin.ext
    by_cases hle : i0.val ≤ i1.val
    · have := hd1_eq.1 hle; omega
    · have := hd1_eq.2 hle; omega
  have hd1_lt : d1 < D.length := Nat.mod_lt _ hposD
  by_cases hcmp : d1 ≤ d2
  · obtain ⟨arc, harc_p, harc_l, harc_s⟩ := exists_cycle_arc_path hD i1 d2 (by omega)
    have hmod : (i1.val + d2) % D.length = i0.val := by
      have h0' := i0.isLt
      by_cases hle : i0.val ≤ i1.val
      · have := hd1_eq.1 hle
        have h' : i1.val + d2 = i0.val + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt h0']
      · have := hd1_eq.2 hle
        have h' : i1.val + d2 = i0.val := by omega
        rw [h', Nat.mod_eq_of_lt h0']
    let arc' : G.Walk v u := arc.copy hi1 (by rw [← hi0]; congr 1; exact Fin.ext hmod)
    let P : G.Walk u v := arc'.reverse
    refine ⟨P, by simpa [P, arc'] using harc_p.reverse, by
      have : P.length = d2 := by simpa [P, arc'] using harc_l
      omega, fun z hz ↦ ?_⟩
    have hz' : z ∈ arc.support := by simpa [P, arc', Walk.support_reverse] using hz
    obtain ⟨s, _, rfl⟩ := harc_s z hz'
    exact cycleVert_mem_support D _
  · obtain ⟨arc, harc_p, harc_l, harc_s⟩ := exists_cycle_arc_path hD i0 d1 hd1_lt
    have hmod : (i0.val + d1) % D.length = i1.val := by
      have h1' := i1.isLt
      by_cases hle : i0.val ≤ i1.val
      · have := hd1_eq.1 hle
        have h' : i0.val + d1 = i1.val := by omega
        rw [h', Nat.mod_eq_of_lt h1']
      · have := hd1_eq.2 hle
        have h' : i0.val + d1 = i1.val + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt h1']
    let P : G.Walk u v := arc.copy hi0 (by rw [← hi1]; congr 1; exact Fin.ext hmod)
    refine ⟨P, by simpa [P] using harc_p, by
      have : P.length = d1 := by simpa [P] using harc_l
      omega, fun z hz ↦ ?_⟩
    obtain ⟨s, _, rfl⟩ := harc_s z (by simpa [P] using hz)
    exact cycleVert_mem_support D _

/-- **Two-disjoint-paths cycle gluing from a set `S` to a cycle `D`**:
In a `2`-vertex-connected graph `G`, if `S` is a finset disjoint from a simple cycle `D` with
`2 ≤ S.card` such that every pair of distinct vertices in `S` has a path inside `S` of length
at least `d`, then `G` contains a cycle of length at least `d + (D.length + 1) / 2 + 2`. -/
theorem exists_cycle_of_two_disjoint_paths_from_set_to_cycle [Finite V]
    (h2 : G.IsVertexConnected 2)
    {v₀ : V} {D : G.Walk v₀ v₀} (hD : D.IsCycle)
    {S : Finset V} (hS : 2 ≤ S.card) (hdisjSD : ∀ x ∈ S, x ∉ D.support)
    {d : ℕ}
    (hpathS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ P : G.Walk u v, P.IsPath ∧ d ≤ P.length ∧ ∀ z ∈ P.support, z ∈ S) :
    ∃ (w : V) (C : G.Walk w w), C.IsCycle ∧ d + (D.length + 1) / 2 + 2 ≤ C.length := by
  classical
  let Dset : Finset V := D.support.toFinset
  have hDset_mem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun x ↦ List.mem_toFinset
  have hDset_card : 2 ≤ Dset.card := two_le_card_toFinset_of_isCycle hD
  obtain ⟨a, b, P, ha, hb, hP, hint, hdisjP⟩ :=
    exists_two_disjoint_paths_between_sets h2 hS hDset_card
  have ha01 : a 0 ≠ a 1 := by
    intro h
    have h1 : a 0 ∈ (P 1).support := h.symm ▸ (P 1).start_mem_support
    exact List.disjoint_left.mp (hdisjP (by decide : (0 : Fin 2) ≠ 1))
      (P 0).start_mem_support h1
  have hb01 : b 0 ≠ b 1 := by
    intro h
    have h1 : b 0 ∈ (P 1).support := h.symm ▸ (P 1).end_mem_support
    exact List.disjoint_left.mp (hdisjP (by decide : (0 : Fin 2) ≠ 1))
      (P 0).end_mem_support h1
  have hlenP : ∀ i : Fin 2, 1 ≤ (P i).length := fun i ↦ by
    by_contra h0
    have heq : a i = b i := Walk.eq_of_length_eq_zero (p := P i) (by omega)
    exact hdisjSD (a i) (ha i) (heq ▸ (hDset_mem _).mp (hb i))
  obtain ⟨PS, hPS_path, hPS_len, hPS_in⟩ := hpathS (a 0) (ha 0) (a 1) (ha 1) ha01
  obtain ⟨PD, hPD_path, hPD_len, hPD_in⟩ :=
    exists_cycle_long_arc_path hD ((hDset_mem _).mp (hb 1)) ((hDset_mem _).mp (hb 0)) hb01.symm
  have hP1_S : ∀ z ∈ PS.support, z ∈ (P 1).support → z = a 1 := by
    intro z hzS hz1
    by_contra hne
    have hnb : z ≠ b 1 := fun h ↦ hdisjSD z (hPS_in z hzS) (h ▸ (hDset_mem _).mp (hb 1))
    exact (hint 1 z hz1 hne hnb).1 (hPS_in z hzS)
  let Q1 : G.Walk (a 0) (b 1) := PS.append (P 1)
  have hQ1_path : Q1.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hPS_path.support_nodup, (hP 1).support_nodup.tail, fun z hzS w hw1 hzw ↦ ?_⟩
    subst hzw
    have hP1_eq : (P 1).support = a 1 :: (P 1).support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil (P 1))).symm
      rwa [Walk.head_support] at h
    have hnd := (hP 1).support_nodup
    rw [hP1_eq, List.nodup_cons] at hnd
    exact hnd.1 (hP1_S z hzS (List.mem_of_mem_tail hw1) ▸ hw1)
  have hQ1_D : ∀ z ∈ Q1.support, z ∈ PD.support → z = b 1 := by
    intro z hzQ hzD
    have hz_inD : z ∈ D.support := hPD_in z hzD
    rw [Walk.support_append, List.mem_append] at hzQ
    rcases hzQ with hzS | hz1
    · exact (hdisjSD z (hPS_in z hzS) hz_inD).elim
    · have hz1' := List.mem_of_mem_tail hz1
      by_contra hnb
      have hna : z ≠ a 1 := fun h ↦ hdisjSD z (h ▸ ha 1) hz_inD
      exact (hint 1 z hz1' hna hnb).2 ((hDset_mem z).mpr hz_inD)
  let Q2 : G.Walk (a 0) (b 0) := Q1.append PD
  have hQ2_path : Q2.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hQ1_path.support_nodup, hPD_path.support_nodup.tail, fun z hzQ w hwD hzw ↦ ?_⟩
    subst hzw
    have hPD_eq : PD.support = b 1 :: PD.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil PD)).symm
      rwa [Walk.head_support] at h
    have hnd := hPD_path.support_nodup
    rw [hPD_eq, List.nodup_cons] at hnd
    exact hnd.1 (hQ1_D z hzQ (List.mem_of_mem_tail hwD) ▸ hwD)
  have hQ2_P0 : ∀ z ∈ Q2.support, z ∈ (P 0).support → z = a 0 ∨ z = b 0 := by
    intro z hzQ2 hz0
    by_contra hneither
    push Not at hneither
    have hnotSD := hint 0 z hz0 hneither.1 hneither.2
    rw [Walk.support_append, List.mem_append] at hzQ2
    rcases hzQ2 with hzQ1 | hzD
    · rw [Walk.support_append, List.mem_append] at hzQ1
      rcases hzQ1 with hzS | hz1
      · exact hnotSD.1 (hPS_in z hzS)
      · exact List.disjoint_left.mp (hdisjP (by decide : (0 : Fin 2) ≠ 1))
          hz0 (List.mem_of_mem_tail hz1)
    · exact hnotSD.2 ((hDset_mem z).mpr (hPD_in z (List.mem_of_mem_tail hzD)))
  let C : G.Walk (a 0) (a 0) := Q2.append (P 0).reverse
  have hC_len : C.length = PS.length + (P 1).length + PD.length + (P 0).length := by
    simp [C, Q2, Q1, Walk.length_append, Walk.length_reverse]
  have hC_isCycle : C.IsCycle := by
    have hP0rev : (P 0).reverse.IsPath := (hP 0).reverse
    have htrail : C.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
      refine ⟨hQ2_path.isTrail.edges_nodup, hP0rev.isTrail.edges_nodup,
        fun e heQ e' he0 heq ↦ ?_⟩
      subst heq
      rw [Walk.edges_reverse, List.mem_reverse] at he0
      induction e using Sym2.ind with
      | _ x y =>
        have hx := hQ2_P0 x (Walk.fst_mem_support_of_mem_edges Q2 heQ)
          (Walk.fst_mem_support_of_mem_edges (P 0) he0)
        have hy := hQ2_P0 y (Walk.snd_mem_support_of_mem_edges Q2 heQ)
          (Walk.snd_mem_support_of_mem_edges (P 0) he0)
        have hxy : x ≠ y := (Walk.adj_of_mem_edges Q2 heQ).ne
        have hs : s(x, y) = s(a 0, b 0) := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hxy rfl).elim
        rw [hs] at heQ
        have hQ2_len1 : Q2.length = 1 := by
          have := hQ2_path.eq_adj_toWalk_of_mem_edges heQ
          rw [this]; rfl
        have : Q2.length = PS.length + (P 1).length + PD.length := by
          simp [Q2, Q1, Walk.length_append]
        have := hlenP 1; have := hD.three_le_length; omega
    have hne : C ≠ Walk.nil := fun hnil ↦ by
      have : C.length = 0 := by rw [hnil]; rfl
      have := hlenP 0; have := hlenP 1; omega
    have hsupp_nd : C.support.tail.Nodup := by
      have hQ2_eq : Q2.support = a 0 :: Q2.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil Q2)).symm
        rwa [Walk.head_support] at h
      have hP0r_eq : (P 0).reverse.support = b 0 :: (P 0).reverse.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil (P 0).reverse)).symm
        rwa [Walk.head_support] at h
      have htail : C.support.tail = Q2.support.tail ++ (P 0).reverse.support.tail := by
        conv_lhs => rw [Walk.support_append, hQ2_eq, List.cons_append, List.tail_cons]
      rw [htail, List.nodup_append]
      refine ⟨hQ2_path.support_nodup.tail, hP0rev.support_nodup.tail,
        fun z hzQ w hw0 hzw ↦ ?_⟩
      subst hzw
      have hz0' : z ∈ (P 0).support := by
        have h1 : z ∈ (P 0).reverse.support := List.mem_of_mem_tail hw0
        rwa [Walk.support_reverse, List.mem_reverse] at h1
      rcases hQ2_P0 z (List.mem_of_mem_tail hzQ) hz0' with rfl | rfl
      · have hnd := hQ2_path.support_nodup
        rw [hQ2_eq, List.nodup_cons] at hnd
        exact hnd.1 hzQ
      · have hnd := hP0rev.support_nodup
        rw [hP0r_eq, List.nodup_cons] at hnd
        exact hnd.1 hw0
    exact ⟨⟨htrail, hne⟩, hsupp_nd⟩
  refine ⟨a 0, C, hC_isCycle, ?_⟩
  have := hlenP 0; have := hlenP 1; omega

/-- **Two-disjoint-paths cycle gluing between two disjoint cycles**:
In a `2`-vertex-connected graph `G`, two vertex-disjoint simple cycles `C₁, C₂` yield a cycle
of length at least `(C₁.length + 1) / 2 + (C₂.length + 1) / 2 + 2`. -/
theorem exists_cycle_of_two_disjoint_paths_between_cycles [Finite V]
    (h2 : G.IsVertexConnected 2)
    {v₁ v₂ : V} {C₁ : G.Walk v₁ v₁} {C₂ : G.Walk v₂ v₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hdisj : ∀ x ∈ C₁.support, x ∉ C₂.support) :
    ∃ (w : V) (C : G.Walk w w), C.IsCycle ∧
      (C₁.length + 1) / 2 + (C₂.length + 1) / 2 + 2 ≤ C.length := by
  classical
  let S : Finset V := C₁.support.toFinset
  have hS_mem : ∀ x, x ∈ S ↔ x ∈ C₁.support := fun x ↦ List.mem_toFinset
  have hS_card : 2 ≤ S.card := two_le_card_toFinset_of_isCycle hC₁
  refine exists_cycle_of_two_disjoint_paths_from_set_to_cycle h2 hC₂ hS_card
    (fun x hx ↦ hdisj x ((hS_mem x).mp hx)) ?_
  intro u hu v hv huv
  obtain ⟨P, hP, hPlen, hPin⟩ :=
    exists_cycle_long_arc_path hC₁ ((hS_mem u).mp hu) ((hS_mem v).mp hv) huv
  exact ⟨P, hP, hPlen, fun z hz ↦ (hS_mem z).mpr (hPin z hz)⟩

/-- **Small 2-connected block path-length lemma**: if `G` is `2`-vertex-connected with
`Fintype.card V ≤ 2 * d - 2` and every vertex except at most one vertex `c₀` has degree at
least `d`, then between any two distinct vertices `u₁, u₂` there is a path of length `≥ d`. -/
theorem exists_isPath_length_ge_of_isVertexConnected_two_except_one_small
    [Fintype V] [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (c₀ : V) {d : ℕ} (hd : 2 ≤ d)
    (hsmall : Fintype.card V ≤ 2 * d - 2)
    (hdeg : ∀ v : V, v ≠ c₀ → d ≤ G.degree v)
    {u₁ u₂ : V} (hu : u₁ ≠ u₂) :
    ∃ P : G.Walk u₁ u₂, P.IsPath ∧ d ≤ P.length := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    have := (isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at this
    exact_mod_cast this
  have hcard_ge : d + 1 ≤ Fintype.card V := by
    have hex : ∃ v : V, v ≠ c₀ := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
      omega
    rcases hex with ⟨v, hv⟩
    have hdv := hdeg v hv
    have hlt := G.degree_lt_card_verts v
    omega
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    by_contra hlt
    have hle1 : (G.neighborFinset v).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree]; omega
    have hpre := (isVertexConnected_iff.mp h2).2
      (s := (G.neighborFinset v : Set V)) (by
        rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Nat.lt_of_le_of_lt hle1 (by omega))
    have hex : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ insert v (G.neighborFinset v) := by
        intro w _
        by_cases hwv : w = v
        · exact Finset.mem_insert.mpr (Or.inl hwv)
        · exact Finset.mem_insert.mpr (Or.inr (hall w hwv))
      have hle := Finset.card_le_card hsub
      have hins := Finset.card_insert_le v (G.neighborFinset v)
      rw [Finset.card_univ] at hle
      omega
    rcases hex with ⟨w, hwv, hwnot⟩
    have hvnot : v ∉ (G.neighborFinset v : Set V) := by simp
    obtain ⟨p⟩ := hpre ⟨v, hvnot⟩ ⟨w, hwnot⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      exact b.property ((G.mem_neighborFinset v b.val).mpr hadj)
  by_cases hcomplete : Fintype.card V = d + 1
  · have hadj_all : ∀ x y : V, x ≠ y → G.Adj x y := by
      intro x y hxy
      by_cases hx : x ≠ c₀
      · have hdx : G.degree x = Fintype.card V - 1 := by
          have h1 := hdeg x hx; have h2' := G.degree_lt_card_verts x; omega
        have hsub : G.neighborFinset x = Finset.univ.erase x := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rw [Finset.mem_erase]
            exact ⟨((G.mem_neighborFinset x z).mp hz).ne', Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
              card_neighborFinset_eq_degree]
            exact hdx.ge
        exact (G.mem_neighborFinset x y).mp
          (hsub ▸ Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
      · push Not at hx; subst hx
        have hy : y ≠ x := hxy.symm
        have hdy : G.degree y = Fintype.card V - 1 := by
          have h1 := hdeg y hy; have h2' := G.degree_lt_card_verts y; omega
        have hsub : G.neighborFinset y = Finset.univ.erase y := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rw [Finset.mem_erase]
            exact ⟨((G.mem_neighborFinset y z).mp hz).ne', Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
              card_neighborFinset_eq_degree]
            exact hdy.ge
        exact ((G.mem_neighborFinset y x).mp
          (hsub ▸ Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)).symm
    let rest : List V := ((Finset.univ.erase u₁).erase u₂).toList
    have hrest_nd : rest.Nodup := Finset.nodup_toList _
    have hu1_not : u₁ ∉ rest := by simp [rest]
    have hu2_not : u₂ ∉ rest := by simp [rest]
    have hrest_len : rest.length = Fintype.card V - 2 := by
      simp only [rest, Finset.length_toList]
      rw [Finset.card_erase_of_mem (by simp [hu.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ]
      omega
    have hex_walk : ∀ (l : List V) (s : V), l.Nodup → s ∉ l → u₂ ∉ l → s ≠ u₂ →
        ∃ w : G.Walk s u₂, w.support = s :: l ++ [u₂] := by
      intro l
      induction l with
      | nil =>
        intro s _ _ _ hsu
        exact ⟨Walk.cons (hadj_all s u₂ hsu) .nil, by simp⟩
      | cons a tl ih =>
        intro s hnd hs hu2' hsu
        have hsa : s ≠ a := fun h ↦ hs (h ▸ List.mem_cons_self)
        have hau2 : a ≠ u₂ := fun h ↦ hu2' (h ▸ List.mem_cons_self)
        obtain ⟨w, hw⟩ := ih a (List.nodup_cons.mp hnd).2 (List.nodup_cons.mp hnd).1
          (fun h ↦ hu2' (List.mem_cons_of_mem _ h)) hau2
        exact ⟨Walk.cons (hadj_all s a hsa) w, by simp [Walk.support_cons, hw]⟩
    obtain ⟨w, hw⟩ := hex_walk rest u₁ hrest_nd hu1_not hu2_not hu
    have hnd_w : w.support.Nodup := by
      rw [hw, List.cons_append, List.nodup_cons]
      refine ⟨fun h ↦ ?_, List.nodup_append.mpr ⟨hrest_nd, List.nodup_singleton u₂,
        fun a ha b hb hab ↦ ?_⟩⟩
      · rw [List.mem_append, List.mem_singleton] at h; exact h.elim hu1_not hu
      · rw [List.mem_singleton] at hb; subst hb; subst hab; exact hu2_not ha
    have hlen_w : w.length = d := by
      have h1 := Walk.length_support w
      rw [hw, List.length_append, List.length_cons, hrest_len, List.length_singleton] at h1
      omega
    exact ⟨w, Walk.isPath_def w |>.mpr hnd_w, hlen_w.ge⟩
  · let S : Set V := {c₀}ᶜ
    let H := G.induce S
    have hcardH : Fintype.card S = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase c₀) (by simp [S]),
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
    have h3H : 3 ≤ Fintype.card S := by omega
    have hdegH : ∀ x : S, d - 1 ≤ H.degree x := by
      intro x
      have hx_ne : x.val ≠ c₀ := x.property
      have hdx : d ≤ G.degree x.val := hdeg x.val hx_ne
      have hsub : (G.neighborFinset x.val).erase c₀ ⊆
          (H.neighborFinset x).map (Function.Embedding.subtype _) := by
        intro y hy
        rw [Finset.mem_erase] at hy
        rw [Finset.mem_map]
        refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        exact (G.mem_neighborFinset x.val y).mp hy.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree] at hle
      have herase : (G.neighborFinset x.val).card - 1 ≤ ((G.neighborFinset x.val).erase c₀).card :=
        Finset.pred_card_le_card_erase
      rw [card_neighborFinset_eq_degree] at herase
      omega
    have horeH : ∀ x y : S, x ≠ y → ¬ H.Adj x y →
        Fintype.card S + 1 ≤ H.degree x + H.degree y := by
      intro x y _ _
      have hx := hdegH x
      have hy := hdegH y
      omega
    have hliftH : ∀ {x y : S} (P : H.Walk x y), P.IsPath →
        ∃ Q : G.Walk x.val y.val, Q.IsPath ∧ Q.length = P.length ∧ c₀ ∉ Q.support := by
      intro x y P hP
      let f := (Embedding.induce (G := G) S).toHom
      refine ⟨P.map f, hP.map Subtype.val_injective, Walk.length_map _ _, fun hmem ↦ ?_⟩
      have hmem' : c₀ ∈ P.support.map f := by
        rw [← Walk.support_map f P]
        exact hmem
      rw [List.mem_map] at hmem'
      rcases hmem' with ⟨z, _, hz⟩
      exact z.property hz
    by_cases hu1 : u₁ = c₀
    · subst hu1
      have hu2_ne : u₂ ≠ u₁ := hu.symm
      have hdeg_u1 : 2 ≤ G.degree u₁ := hdeg2 u₁
      have hex_nbr : ∃ w : V, G.Adj u₁ w ∧ w ≠ u₂ := by
        by_contra h
        push Not at h
        have hsub : G.neighborFinset u₁ ⊆ {u₂} := fun w hw ↦
          Finset.mem_singleton.mpr (h w ((G.mem_neighborFinset u₁ w).mp hw))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hle
        omega
      rcases hex_nbr with ⟨w, hadj_w, hw_ne_u2⟩
      have hw_ne_u1 : w ≠ u₁ := hadj_w.ne'
      obtain ⟨P, hP, hPlen⟩ := exists_isPath_hamiltonian_of_ore (G := H) h3H horeH
        (u := ⟨w, hw_ne_u1⟩) (v := ⟨u₂, hu2_ne⟩) (fun h ↦ hw_ne_u2 (congrArg Subtype.val h))
      obtain ⟨Q, hQ, hQlen, hQnot⟩ := hliftH P hP
      refine ⟨Walk.cons hadj_w Q, Walk.IsPath.cons hQ hQnot, ?_⟩
      simp [hQlen, hPlen, hcardH]; omega
    · by_cases hu2 : u₂ = c₀
      · subst hu2
        have hu1_ne : u₁ ≠ u₂ := hu
        have hdeg_u2 : 2 ≤ G.degree u₂ := hdeg2 u₂
        have hex_nbr : ∃ w : V, G.Adj u₂ w ∧ w ≠ u₁ := by
          by_contra h
          push Not at h
          have hsub : G.neighborFinset u₂ ⊆ {u₁} := fun w hw ↦
            Finset.mem_singleton.mpr (h w ((G.mem_neighborFinset u₂ w).mp hw))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hle
          omega
        rcases hex_nbr with ⟨w, hadj_w, hw_ne_u1⟩
        have hw_ne_u2 : w ≠ u₂ := hadj_w.ne'
        obtain ⟨P, hP, hPlen⟩ := exists_isPath_hamiltonian_of_ore (G := H) h3H horeH
          (u := ⟨w, hw_ne_u2⟩) (v := ⟨u₁, hu1_ne⟩) (fun h ↦ hw_ne_u1 (congrArg Subtype.val h))
        obtain ⟨Q, hQ, hQlen, hQnot⟩ := hliftH P hP
        refine ⟨(Walk.cons hadj_w Q).reverse, (Walk.IsPath.cons hQ hQnot).reverse, ?_⟩
        simp [Walk.length_reverse, hQlen, hPlen, hcardH]; omega
      · obtain ⟨P, hP, hPlen⟩ := exists_isPath_hamiltonian_of_ore (G := H) h3H horeH
          (u := ⟨u₁, hu1⟩) (v := ⟨u₂, hu2⟩) (fun h ↦ hu (congrArg Subtype.val h))
        obtain ⟨Q, hQ, hQlen, _⟩ := hliftH P hP
        exact ⟨Q, hQ, by omega⟩

end OreAndGluing

/-! ### 2. Maximal-path endpoint degree bound -/

section LongestPathEndpoint

variable {V : Type*} {G : SimpleGraph V}

/-- **Maximal-path endpoint degree bound**: if `P : G.Walk root u` is a path in a finite simple
graph `G` that cannot be extended past `u` (i.e. every neighbor of `u` in `G` already lies on
`P.support`), and `2 ≤ G.extCircumference`, then `G.degree u ≤ G.extCircumference - 1`. -/
theorem degree_le_extCircumference_sub_one_of_neighbors_on_path [Fintype V] [DecidableRel G.Adj]
    {root u : V} {P : G.Walk root u} (hP : P.IsPath)
    (hmax : ∀ w : V, G.Adj u w → w ∈ P.support)
    (hc : 2 ≤ G.extCircumference) :
    G.degree u ≤ G.extCircumference - 1 := by
  classical
  let Q := P.reverse
  have hQ : Q.IsPath := hP.reverse
  have hQ_supp : ∀ w : V, G.Adj u w → w ∈ Q.support := fun w hw ↦ by
    rw [Walk.support_reverse, List.mem_reverse]; exact hmax w hw
  by_cases hdeg0 : G.degree u = 0
  · omega
  let S : Finset ℕ := (Finset.range (Q.length + 1)).filter fun k ↦ G.Adj u (Q.getVert k)
  have hS_ne : S.Nonempty := by
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hQ_supp w hadj)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩⟩
  let kmax := S.max' hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  have hkmax_le : kmax ≤ Q.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkmax_mem).1)
  have hkmax_adj : G.Adj u (Q.getVert kmax) := (Finset.mem_filter.mp hkmax_mem).2
  have hkmax_pos : 1 ≤ kmax := by
    by_contra h0
    have : kmax = 0 := by omega
    rw [this, Walk.getVert_zero] at hkmax_adj
    exact G.loopless.irrefl u hkmax_adj
  have hdeg_le_kmax : G.degree u ≤ kmax := by
    have hcard : (G.neighborFinset u).card ≤ (Finset.Icc 1 kmax).card := by
      refine Finset.card_le_card_of_injOn (fun w ↦ Q.support.idxOf w) ?_ ?_
      · intro w hw
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hmem := hQ_supp w hadj
        have hidx_lt : Q.support.idxOf w < Q.support.length := List.idxOf_lt_length_iff.mpr hmem
        have hidx_le : Q.support.idxOf w ≤ Q.length := by rw [Walk.length_support] at hidx_lt; omega
        have hgv : Q.getVert (Q.support.idxOf w) = w := by
          rw [Walk.getVert_eq_support_getElem Q hidx_le, List.getElem_idxOf]
        have hmemS : Q.support.idxOf w ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rwa [hgv]
        have hle_max : Q.support.idxOf w ≤ kmax := Finset.le_max' S _ hmemS
        have hpos_idx : 1 ≤ Q.support.idxOf w := by
          by_contra h0
          have : Q.support.idxOf w = 0 := by omega
          rw [this, Walk.getVert_zero] at hgv
          exact hadj.ne hgv
        exact Finset.mem_Icc.mpr ⟨hpos_idx, hle_max⟩
      · intro w1 hw1 w2 hw2 heq
        have h1 := hQ_supp w1 ((G.mem_neighborFinset u w1).mp hw1)
        have h2 := hQ_supp w2 ((G.mem_neighborFinset u w2).mp hw2)
        have hg1 : Q.support[Q.support.idxOf w1]'(List.idxOf_lt_length_iff.mpr h1) = w1 :=
          List.getElem_idxOf _
        have hg2 : Q.support[Q.support.idxOf w2]'(List.idxOf_lt_length_iff.mpr h2) = w2 :=
          List.getElem_idxOf _
        rw [← hg1, ← hg2]
        congr 1
    rw [Nat.card_Icc, card_neighborFinset_eq_degree] at hcard
    omega
  by_cases hk1 : kmax = 1
  · omega
  let pref := Q.takeUntil (Q.getVert kmax) (Walk.getVert_mem_support Q kmax)
  have hpref_path : pref.IsPath := hQ.takeUntil _
  have hpref_len : pref.length = kmax := by
    have hle_Q : pref.length ≤ Q.length := Walk.length_takeUntil_le_length Q _
    have hgv_pref : Q.getVert pref.length = Q.getVert kmax := by
      have hspec := Walk.take_spec Q (Walk.getVert_mem_support Q kmax)
      have h1 : Q.getVert pref.length =
          (pref.append (Q.dropUntil (Q.getVert kmax) (Walk.getVert_mem_support Q kmax))).getVert
            pref.length := by rw [hspec]
      rw [h1, Walk.getVert_append]
      simp [pref]
    have hsupp_len : Q.support.length = Q.length + 1 := Walk.length_support Q
    have h1 := Walk.getVert_eq_support_getElem Q hle_Q
    have h2 := Walk.getVert_eq_support_getElem Q hkmax_le
    have heq : Q.support[pref.length]'(by omega) = Q.support[kmax]'(by omega) :=
      h1.symm.trans (hgv_pref.trans h2)
    exact (List.Nodup.getElem_inj_iff hQ.support_nodup).mp heq
  let cyc : G.Walk u u := pref.concat hkmax_adj.symm
  have hcyc_len : cyc.length = kmax + 1 := by simp [cyc, Walk.length_concat, hpref_len]
  have hcyc_isCycle : cyc.IsCycle := by
    have htrail : cyc.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_concat, List.nodup_concat]
      refine ⟨fun hmem ↦ ?_, hpref_path.isTrail.edges_nodup⟩
      have := hpref_path.eq_adj_toWalk_of_mem_edges (by simpa [Sym2.eq_swap] using hmem)
      have : pref.length = 1 := by rw [this]; rfl
      omega
    have hne : cyc ≠ Walk.nil := fun hnil ↦ by
      have : cyc.length = 0 := by rw [hnil]; rfl
      omega
    have hsupp : cyc.support.tail.Nodup := by
      have h1 : cyc.support = pref.support ++ [u] := Walk.support_concat pref hkmax_adj.symm
      have h2 : pref.support = u :: pref.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil pref)).symm
        rwa [Walk.head_support] at h
      have h3 : cyc.support.tail = pref.support.tail ++ [u] := by
        conv_lhs => rw [h1, h2, List.cons_append, List.tail_cons]
      rw [h3, List.nodup_append]
      refine ⟨hpref_path.support_nodup.tail, List.nodup_singleton u, fun z hz w hw hzw ↦ ?_⟩
      rw [List.mem_singleton] at hw; subst hw; subst hzw
      have hnd := hpref_path.support_nodup
      rw [h2, List.nodup_cons] at hnd
      exact hnd.1 hz
    exact ⟨⟨htrail, hne⟩, hsupp⟩
  have hle_ext : kmax + 1 ≤ G.extCircumference := by
    have hhas : G.HasExtCycleOfLength (kmax + 1) :=
      (G.hasExtCycleOfLength_iff _).mpr ⟨.cycle cyc hcyc_isCycle, by simpa using hcyc_len⟩
    exact hhas.le_extCircumference
  omega

end LongestPathEndpoint

end PaperLib.SimpleGraph
