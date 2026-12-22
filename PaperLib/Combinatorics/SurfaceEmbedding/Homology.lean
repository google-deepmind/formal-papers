/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceCutting
public import PaperLib.Combinatorics.SurfaceEmbedding.TorusWitness

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.FinCases

/-!
# $\mathbb{F}_2$ Homological Independence of Cycles and Genus Bounds

This module develops $\mathbb{F}_2$ surface homology for families of pairwise vertex-disjoint
simple cycles in a closed 2-cell surface embedding `Φ : G.SurfaceEmbedding`:

1. **Facial cycles (`SurfaceEmbedding.IsFacialCycle`)**: a simple cycle `p` is facial in `Φ` if
   there exists a face `f : Φ.Face` with `Φ.sides f = p.length` and
   `Φ.faceEdges f = {e | e ∈ p.edges}` (proved equivalent for cycles to
   `∃ f, Function.Injective (Φ.faceVertex f) ∧ Φ.faceEdges f = {e | e ∈ p.edges}`).
2. **Strong-embedding face sum**: when `Φ.IsStrong`, `Φ.faceSumEdges Ψ` coincides with the set of
   edges belonging to an odd number of faces in `Ψ` (`faceSumEdges_eq_odd_faceEdges_of_isStrong`).
3. **Induced nonseparating cycle criterion**:
   if a finite family of pairwise vertex-disjoint simple cycles forms an induced and nonseparating
   subgraph of `G` (`SimpleGraph.IsInducedAndNonseparating`) and none of the cycles is facial in
   `Φ`, then the family is homologically independent in `Φ`.
4. **Genus bound (`card_le_genus_of_isHomologicallyIndependent`)**: any finite family of pairwise
   vertex-disjoint homologically independent simple cycles in `Φ` has cardinality at most `Φ.genus`
   (whether `Φ` is orientable or non-orientable).
5. **Concrete witnesses**: on the tetrahedral sphere embedding of $K_4$ (`genus = 0`), no nonempty
   family of disjoint cycles is homologically independent; on a strong toroidal embedding of
   $K_{3,3}$ (`genus = 1`), a non-facial induced nonseparating 4-cycle witnesses a homologically
   independent singleton attaining `1 ≤ 1`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.IsFacialCycle`,
  `SimpleGraph.SurfaceEmbedding.isFacialCycle_iff_injective_and_faceEdges`.
* `SimpleGraph.SurfaceEmbedding.faceSumEdges_eq_odd_faceEdges_of_isStrong`.
* `SimpleGraph.IsInducedAndNonseparating`.
* `SimpleGraph.SurfaceEmbedding.isHomologicallyIndependent_of_induced_nonseparating`.
* `SimpleGraph.SurfaceEmbedding.card_le_genus_of_isHomologicallyIndependent`.
* `SimpleGraph.not_isHomologicallyIndependent_completeGraphFin4`,
  `SimpleGraph.isHomologicallyIndependent_k33FourCycle`.
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Induced and Nonseparating Cycle Families -/

section InducedNonseparating

variable {V : Type u} (G : SimpleGraph V)

/-- A family of cycles in `G` is *induced and nonseparating* if every edge of `G` with both
endpoints in the union of the cycles belongs to one of the cycles, and deleting all cycle vertices
leaves a preconnected induced subgraph of `G`. -/
def IsInducedAndNonseparating {ι : Type*} (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) :
    Prop :=
  (∀ ⦃u v : V⦄, u ∈ cycleFamilyVertices base cyc Set.univ →
    v ∈ cycleFamilyVertices base cyc Set.univ → G.Adj u v →
    s(u, v) ∈ cycleFamilyEdges base cyc Set.univ) ∧
  (G.induce (cycleFamilyVertices base cyc Set.univ)ᶜ).Preconnected

theorem isInducedAndNonseparating_def {ι : Type*} (base : ι → V)
    (cyc : ∀ i, G.Walk (base i) (base i)) :
    G.IsInducedAndNonseparating base cyc =
      ((∀ ⦃u v : V⦄, u ∈ cycleFamilyVertices base cyc Set.univ →
        v ∈ cycleFamilyVertices base cyc Set.univ → G.Adj u v →
        s(u, v) ∈ cycleFamilyEdges base cyc Set.univ) ∧
      (G.induce (cycleFamilyVertices base cyc Set.univ)ᶜ).Preconnected) := (rfl)

@[simp, grind =]
theorem isInducedAndNonseparating_iff {ι : Type*} (base : ι → V)
    (cyc : ∀ i, G.Walk (base i) (base i)) :
    G.IsInducedAndNonseparating base cyc ↔
      (∀ ⦃u v : V⦄, u ∈ cycleFamilyVertices base cyc Set.univ →
        v ∈ cycleFamilyVertices base cyc Set.univ → G.Adj u v →
        s(u, v) ∈ cycleFamilyEdges base cyc Set.univ) ∧
      (G.induce (cycleFamilyVertices base cyc Set.univ)ᶜ).Preconnected := Iff.rfl

end InducedNonseparating

namespace SurfaceEmbedding

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-! ### Facial Cycles and Strong-Embedding Face Sums -/

/-- A closed walk `p` in `G` is a *facial cycle* of `Φ` if there exists a face `f : Φ.Face` whose
boundary length equals `p.length` and whose edge set equals `{e | e ∈ p.edges}`. -/
def IsFacialCycle {u : V} (p : G.Walk u u) : Prop :=
  ∃ f : Φ.Face, Φ.sides f = p.length ∧ Φ.faceEdges f = {e | e ∈ p.edges}

theorem isFacialCycle_def {u : V} (p : G.Walk u u) :
    Φ.IsFacialCycle p =
      (∃ f : Φ.Face, Φ.sides f = p.length ∧ Φ.faceEdges f = {e | e ∈ p.edges}) := (rfl)

@[simp, grind =]
theorem isFacialCycle_iff {u : V} (p : G.Walk u u) :
    Φ.IsFacialCycle p ↔
      ∃ f : Φ.Face, Φ.sides f = p.length ∧ Φ.faceEdges f = {e | e ∈ p.edges} := Iff.rfl

/-- Every face boundary walk `Φ.faceWalk f` of a surface embedding is a facial cycle. -/
theorem isFacialCycle_faceWalk (f : Φ.Face) : Φ.IsFacialCycle (Φ.faceWalk f) :=
  ⟨f, (Φ.length_faceWalk f).symm, Set.ext fun _ ↦ (Φ.mem_edges_faceWalk_iff).symm⟩

/-- For a simple cycle `p`, `Φ.IsFacialCycle p` is equivalent to the existence of a face `f` with
injective boundary vertices and the same edge set as `p`. -/
theorem isFacialCycle_iff_injective_and_faceEdges {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    Φ.IsFacialCycle p ↔
      ∃ f : Φ.Face, Function.Injective (Φ.faceVertex f) ∧ Φ.faceEdges f = {e | e ∈ p.edges} := by
  classical
  have hnodup_p : p.edges.Nodup := hp.edges_nodup
  have hlen_p : p.edges.length = p.length := Walk.length_edges p
  have hcard_p : ({e | e ∈ p.edges} : Set (Sym2 V)).ncard = p.length := by
    have hset : ({e | e ∈ p.edges} : Set (Sym2 V)) = ↑p.edges.toFinset := by ext e; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_p, hlen_p]
  constructor
  · rintro ⟨f, hlen, hedges⟩
    have hedge_inj : Function.Injective fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge := by
      have hcard_range : (Set.range fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge).ncard =
          Fintype.card (Fin (Φ.sides f)) := by
        rw [← Φ.faceEdges_def f, hedges, hcard_p, Fintype.card_fin, hlen]
      have hfin : (Finset.image (fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge) Finset.univ).card =
          (Finset.univ : Finset (Fin (Φ.sides f))).card := by
        rw [Finset.card_univ, ← hcard_range, ← Set.ncard_coe_finset]
        congr 1; ext e; simp
      intro i j hij
      exact Finset.injOn_of_card_image_eq hfin (Finset.mem_univ i) (Finset.mem_univ j) hij
    refine ⟨f, fun i j hij ↦ ?_, hedges⟩
    by_contra hne
    have hside3 : 3 ≤ Φ.sides f := hlen.symm ▸ hp.three_le_length
    let ip : Fin (Φ.sides f) := (finRotate (Φ.sides f)).symm i
    let jp : Fin (Φ.sides f) := (finRotate (Φ.sides f)).symm j
    have hrot_val : ∀ x : Fin (Φ.sides f),
        (finRotate (Φ.sides f) x : ℕ) = (x.val + 1) % Φ.sides f := fun x ↦ by
      have _ : NeZero (Φ.sides f) := ⟨by omega⟩
      have h1lt : 1 < Φ.sides f := by omega
      rw [finRotate_apply, Fin.val_add, Fin.val_one' (Φ.sides f), Nat.mod_eq_of_lt h1lt]
    have hrot_ne_self : ∀ x : Fin (Φ.sides f), finRotate (Φ.sides f) x ≠ x := fun x h ↦ by
      have hv := (hrot_val x).symm.trans (congrArg Fin.val h)
      by_cases hlt : x.val + 1 < Φ.sides f
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq' : x.val + 1 = Φ.sides f := by omega
        rw [heq', Nat.mod_self] at hv; omega
    have hip_ne_i : ip ≠ i := fun h ↦
      hrot_ne_self i ((congrArg (finRotate (Φ.sides f)) h).symm.trans (Equiv.apply_symm_apply _ i))
    have hjp_ne_j : jp ≠ j := fun h ↦
      hrot_ne_self j ((congrArg (finRotate (Φ.sides f)) h).symm.trans (Equiv.apply_symm_apply _ j))
    have h3 : 3 ≤ ({i, ip, j, jp} : Finset (Fin (Φ.sides f))).card := by
      by_cases hijp : i = jp
      · have hj_ne_ip : j ≠ ip := by
          intro hEq
          have hrot2 : finRotate (Φ.sides f) (finRotate (Φ.sides f) ip) = ip := by
            have h1 : finRotate (Φ.sides f) ip = i := Equiv.apply_symm_apply _ i
            have h2 : finRotate (Φ.sides f) i = j := by rw [hijp]; exact Equiv.apply_symm_apply _ j
            rw [h1, h2, hEq]
          have hv := congrArg Fin.val hrot2
          rw [hrot_val, hrot_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc] at hv
          by_cases hlt : ip.val + 2 < Φ.sides f
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hsub : (ip.val + (1 + 1)) % Φ.sides f = ip.val + 2 - Φ.sides f := by
              have hlt2 : ip.val + 2 - Φ.sides f < Φ.sides f := by omega
              have hadd : ip.val + (1 + 1) = (ip.val + 2 - Φ.sides f) + Φ.sides f := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              omega
            rw [hsub] at hv; omega
        have hsub : ({i, ip, j} : Finset (Fin (Φ.sides f))) ⊆ {i, ip, j, jp} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        have hc3 : ({i, ip, j} : Finset (Fin (Φ.sides f))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hj_ne_ip.symm]
          · simp [hip_ne_i.symm, hne]
        exact hc3 ▸ Finset.card_le_card hsub
      · have hsub : ({i, j, jp} : Finset (Fin (Φ.sides f))) ⊆ {i, ip, j, jp} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        have hc3 : ({i, j, jp} : Finset (Fin (Φ.sides f))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hjp_ne_j.symm]
          · simp [hne, hijp]
        exact hc3 ▸ Finset.card_le_card hsub
    set v := Φ.faceVertex f i
    have hv_mem : v ∈ p.support := by
      have he_mem : (Φ.side f i).edge ∈ p.edges := by
        have : (Φ.side f i).edge ∈ Φ.faceEdges f := Φ.mem_faceEdges_iff.mpr ⟨i, rfl⟩
        rw [hedges] at this; exact this
      exact Walk.fst_mem_support_of_mem_edges p he_mem
    have hinc : ∀ k ∈ ({i, ip, j, jp} : Finset (Fin (Φ.sides f))),
        (Φ.side f k).edge ∈ p.edges ∧ v ∈ (Φ.side f k).edge := by
      intro k hk
      have he_p : (Φ.side f k).edge ∈ p.edges := by
        have : (Φ.side f k).edge ∈ Φ.faceEdges f := Φ.mem_faceEdges_iff.mpr ⟨k, rfl⟩
        rw [hedges] at this; exact this
      refine ⟨he_p, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · have htgt : (Φ.side f ip).snd = v := by
          have := Φ.tgt_side f ip; rwa [Equiv.apply_symm_apply] at this
        rw [← htgt]; exact Sym2.mem_mk_right _ _
      · rw [hij]; exact Sym2.mem_mk_left _ _
      · have htgt : (Φ.side f jp).snd = v := by
          have := Φ.tgt_side f jp; rw [Equiv.apply_symm_apply] at this; exact this.trans hij.symm
        rw [← htgt]; exact Sym2.mem_mk_right _ _
    have hnodup_drop : p.support.dropLast.Nodup := hp.nodup_dropLast_support
    have hlen_darts : p.darts.length = p.length := Walk.length_darts p
    have hsupp_len : p.support.length = p.length + 1 := Walk.length_support p
    have hdrop_len : p.support.dropLast.length = p.length := by
      rw [List.length_dropLast, hsupp_len]; omega
    have hgetVert_eq : ∀ (m : ℕ) (hm : m < p.length),
        p.support[m]'(by omega) = p.getVert m := fun m hm ↦
      (Walk.getVert_eq_support_getElem p (by omega)).symm
    have hgetVert_inj : ∀ {a b : ℕ} (ha : a < p.length) (hb : b < p.length),
        p.getVert a = p.getVert b → a = b := by
      intro a b ha hb heq
      have h1 : p.support.dropLast[a]'(by omega) = p.support.dropLast[b]'(by omega) := by
        rw [List.getElem_dropLast, List.getElem_dropLast, hgetVert_eq a ha, hgetVert_eq b hb]
        exact heq
      exact (List.Nodup.getElem_inj_iff hnodup_drop).mp h1
    have hcard_le2 : (Finset.image (fun k : Fin (Φ.sides f) ↦ (Φ.side f k).edge)
        ({i, ip, j, jp} : Finset (Fin (Φ.sides f)))).card ≤ 2 := by
      have hv_drop : v ∈ p.support.dropLast := by
        have hsupp : p.support = p.support.dropLast ++ [u] := by
          have hne_s : p.support ≠ [] := Walk.support_ne_nil p
          have hlast : p.support.getLast hne_s = u := Walk.getLast_support p
          conv_lhs => rw [← List.dropLast_append_getLast hne_s, hlast]
        rw [hsupp, List.mem_append, List.mem_singleton] at hv_mem
        rcases hv_mem with h | rfl
        · exact h
        · exact List.mem_iff_getElem.mpr ⟨0, by omega, by
            rw [List.getElem_dropLast, hgetVert_eq 0 (by omega), Walk.getVert_zero]⟩
      obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := List.mem_iff_getElem.mp hv_drop
      have hm₀_p : m₀ < p.length := by omega
      have hget_m₀ : p.getVert m₀ = v := by
        rw [List.getElem_dropLast, hgetVert_eq m₀ hm₀_p] at hm₀_eq; exact hm₀_eq
      let mprev : ℕ := if m₀ = 0 then p.length - 1 else m₀ - 1
      have hmprev_p : mprev < p.length := by dsimp [mprev]; split_ifs <;> omega
      let e₁ : Sym2 V := (p.darts[m₀]'(by omega)).edge
      let e₂ : Sym2 V := (p.darts[mprev]'(by omega)).edge
      refine (Finset.card_le_card (t := ({e₁, e₂} : Finset (Sym2 V))) fun e he ↦ ?_).trans
        (Finset.card_le_two)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨he_p, hv_e⟩ := hinc k hk
      rw [Walk.edges, List.mem_map] at he_p
      obtain ⟨d, hd_mem, hd_edge⟩ := he_p
      obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hd_mem
      have hm_p : m < p.length := by omega
      rw [← hd_edge] at hv_e
      have hfst : (p.darts[m]'(by omega)).fst = p.getVert m :=
        congrArg (fun x : G.Dart ↦ x.fst) (Walk.darts_getElem_eq_getVert m (by omega))
      have hsnd : (p.darts[m]'(by omega)).snd = p.getVert (m + 1) :=
        congrArg (fun x : G.Dart ↦ x.snd) (Walk.darts_getElem_eq_getVert m (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.mem_iff.mp hv_e with h1 | h2
      · have hmm₀ : m = m₀ := hgetVert_inj hm_p hm₀_p (hfst.symm.trans (h1.symm.trans hget_m₀.symm))
        left; rw [← hd_edge]; congr 1; simp [hmm₀]
      · have hm_succ : p.getVert (m + 1) = v := hsnd.symm.trans h2.symm
        have hm_eq : m = mprev := by
          dsimp [mprev]
          by_cases hlast : m + 1 = p.length
          · have hm₀0 : m₀ = 0 := by
              have h0m : p.getVert 0 = p.getVert m₀ :=
                (Walk.getVert_zero p).trans ((Walk.getVert_length p).symm.trans
                  ((congrArg p.getVert hlast.symm).trans (hm_succ.trans hget_m₀.symm)))
              exact (hgetVert_inj (by omega) hm₀_p h0m).symm
            simp only [hm₀0, ↓reduceIte]; omega
          · have hm1 : m + 1 = m₀ := hgetVert_inj (by omega) hm₀_p (hm_succ.trans hget_m₀.symm)
            have hm₀0 : m₀ ≠ 0 := by omega
            simp only [hm₀0, ↓reduceIte]; omega
        right; rw [← hd_edge]; congr 1; simp [hm_eq]
    have hcard_img : (Finset.image (fun k : Fin (Φ.sides f) ↦ (Φ.side f k).edge)
        ({i, ip, j, jp} : Finset (Fin (Φ.sides f)))).card =
        ({i, ip, j, jp} : Finset (Fin (Φ.sides f))).card :=
      Finset.card_image_of_injective _ hedge_inj
    omega
  · rintro ⟨f, hinj, hedges⟩
    refine ⟨f, ?_, hedges⟩
    have hside3 : 3 ≤ Φ.sides f := by
      have hcard_le : (Φ.faceEdges f).ncard ≤ Φ.sides f := by
        rw [Φ.faceEdges_def f]
        calc (Set.range fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge).ncard
            ≤ (Finset.image (fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge) Finset.univ).card := by
              rw [← Set.ncard_coe_finset]; apply le_of_eq; congr 1; ext e; simp
          _ ≤ (Finset.univ : Finset (Fin (Φ.sides f))).card := Finset.card_image_le
          _ = Φ.sides f := Fintype.card_fin _
      have := hp.three_le_length
      rw [hedges, hcard_p] at hcard_le; omega
    have hcyc_f : (Φ.faceWalk f).IsCycle := by
      rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
      have hne : ¬ (Φ.faceWalk f).Nil := fun h ↦
        (Φ.sides_pos f).ne' ((Φ.length_faceWalk f).symm.trans (Walk.length_eq_zero_iff.mpr h))
      refine ⟨?_, by rw [Φ.length_faceWalk f]; exact hside3⟩
      rw [Walk.isPath_def, Walk.support_dropLast hne, Φ.support_dropLast_faceWalk f,
        List.nodup_ofFn]
      exact hinj
    have hcard_f : (Φ.faceEdges f).ncard = Φ.sides f := by
      have hset : Φ.faceEdges f = ↑(Φ.faceWalk f).edges.toFinset := by
        ext e; rw [Finset.mem_coe, List.mem_toFinset, Φ.mem_edges_faceWalk_iff]
      rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hcyc_f.edges_nodup,
        Walk.length_edges, Φ.length_faceWalk f]
    rw [← hcard_f, hedges, hcard_p]

/-- In a strong surface embedding, `Φ.faceSumEdges Ψ` coincides with the set of edges belonging to
an odd number of faces in `Ψ` (i.e., the set-theoretic symmetric difference of `Φ.faceEdges f` over
`f ∈ Ψ`). -/
theorem faceSumEdges_eq_odd_faceEdges_of_isStrong (hS : Φ.IsStrong) (Ψ : Set Φ.Face) :
    Φ.faceSumEdges Ψ =
      {e ∈ G.edgeSet | Odd (Nat.card {f : Φ.Face // f ∈ Ψ ∧ e ∈ Φ.faceEdges f})} := by
  classical
  have hface_edge_inj : ∀ f : Φ.Face,
      Function.Injective fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge := by
    intro f
    have hcyc : (Φ.faceWalk f).IsCycle := (Φ.isStrong_iff_forall_isCycle).mp hS f
    have hnodup : (Φ.faceWalk f).edges.Nodup := hcyc.edges_nodup
    rw [Φ.edges_faceWalk f, List.nodup_ofFn] at hnodup
    exact hnodup
  ext e
  rw [mem_faceSumEdges_iff]
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun he ↦ ?_
  let eqv : {c : Φ.toSurfaceModel.Corner // c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} ≃
      {f : Φ.Face // f ∈ Ψ ∧ e ∈ Φ.faceEdges f} :=
    { toFun := fun ⟨⟨f, i⟩, hfΨ, hfe⟩ ↦ ⟨f, hfΨ, Φ.mem_faceEdges_iff.mpr
        ⟨i, (congrArg Dart.edge (Φ.toSurfaceModel.outgoing_def ⟨f, i⟩)).symm.trans hfe⟩⟩
      invFun := fun ⟨f, hfΨ, hfe⟩ ↦
        ⟨⟨f, (Φ.mem_faceEdges_iff.mp hfe).choose⟩, hfΨ,
          (congrArg Dart.edge (Φ.toSurfaceModel.outgoing_def _)).trans
            (Φ.mem_faceEdges_iff.mp hfe).choose_spec⟩
      left_inv := fun ⟨⟨f, i⟩, hfΨ, hfe⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have h1 : (Φ.side f i).edge = e :=
          (congrArg Dart.edge (Φ.toSurfaceModel.outgoing_def ⟨f, i⟩)).symm.trans hfe
        have hi : (Φ.mem_faceEdges_iff.mp (Φ.mem_faceEdges_iff.mpr ⟨i, h1⟩)).choose = i :=
          hface_edge_inj f
            (((Φ.mem_faceEdges_iff.mp (Φ.mem_faceEdges_iff.mpr ⟨i, h1⟩)).choose_spec).trans h1.symm)
        exact Sigma.ext rfl (heq_of_eq hi)
      right_inv := fun ⟨f, hfΨ, hfe⟩ ↦ rfl }
  rw [← Nat.card_congr eqv]
  have hle2 : Nat.card {c : Φ.toSurfaceModel.Corner //
      c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} ≤ 2 := by
    rw [← Φ.natCard_corners_edge_eq_two he]
    let f_inj : {c : Φ.toSurfaceModel.Corner // c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} →
        {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e} :=
      fun x ↦ ⟨x.val, x.property.2⟩
    refine Nat.card_le_card_of_injective f_inj ?_
    intro x y h
    exact Subtype.ext (congrArg (fun z : {c : Φ.toSurfaceModel.Corner //
      (Φ.toSurfaceModel.outgoing c).edge = e} ↦ z.val) h)
  constructor
  · intro h1; rw [h1]; exact odd_one
  · rintro ⟨k, hk⟩; omega

/-! ### Lemma: Induced Nonseparating Cycles Without Facial Cycles Are Homologically Independent -/

/-- **Induced nonseparating homological-independence criterion**: if `cyc` is a family of
pairwise vertex-disjoint simple cycles whose union is induced and nonseparating in `G`, and none of
the cycles is facial in `Φ`, then `cyc` is homologically independent in `Φ`. -/
theorem isHomologicallyIndependent_of_induced_nonseparating
    {ι : Type*} {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support})
    (hind : G.IsInducedAndNonseparating base cyc)
    (hnofac : ∀ i, ¬ Φ.IsFacialCycle (cyc i)) :
    Φ.IsHomologicallyIndependent base cyc := by
  classical
  let S₀ := Φ.toSurfaceModel
  rw [Φ.isHomologicallyIndependent_iff]
  intro S hsep
  obtain ⟨⟨i₀, hi₀S⟩, Ψ, hΨ⟩ := (Φ.isSurfaceSeparating_iff base cyc S).mp hsep
  -- Helper: if an edge `e ∈ G.edgeSet` is not in `Φ.faceSumEdges Ψ`, any two corners on `e`
  -- agree on `Ψ`-membership.
  have hsame_edge : ∀ (Ψ' : Set Φ.Face), Φ.faceSumEdges Ψ' = cycleFamilyEdges base cyc S →
      ∀ (c₁ c₂ : S₀.Corner),
        (S₀.outgoing c₁).edge = (S₀.outgoing c₂).edge →
        (S₀.outgoing c₁).edge ∉ cycleFamilyEdges base cyc S →
        (c₁.1 ∈ Ψ' ↔ c₂.1 ∈ Ψ') := by
    intro Ψ' hΨ' c₁ c₂ heq hnot
    constructor <;> intro hmem
    · by_contra hnot2
      have hmem_sum : (S₀.outgoing c₁).edge ∈ Φ.faceSumEdges Ψ' :=
        (Φ.mem_faceSumEdges_iff_exists_corners).mpr
          ⟨(S₀.outgoing c₁).edge_mem, c₁, c₂, rfl, heq.symm, hmem, hnot2⟩
      exact hnot (hΨ' ▸ hmem_sum)
    · by_contra hnot1
      have hmem_sum : (S₀.outgoing c₁).edge ∈ Φ.faceSumEdges Ψ' :=
        (Φ.mem_faceSumEdges_iff_exists_corners).mpr
          ⟨(S₀.outgoing c₁).edge_mem, c₂, c₁, heq.symm, rfl, hmem, hnot1⟩
      exact hnot (hΨ' ▸ hmem_sum)
  -- Helper: at any vertex `v ∉ cycleFamilyVertices base cyc S`, all corners at `v` agree on
  -- `Ψ'`-membership (because `vertexLink v` is connected and no edge incident to `v` lies in `S`).
  have hsame_vert : ∀ (Ψ' : Set Φ.Face), Φ.faceSumEdges Ψ' = cycleFamilyEdges base cyc S →
      ∀ (v : V), v ∉ cycleFamilyVertices base cyc S →
      ∀ (c₁ c₂ : S₀.Corner),
        S₀.cornerVertex c₁ = v → S₀.cornerVertex c₂ = v →
        (c₁.1 ∈ Ψ' ↔ c₂.1 ∈ Ψ') := by
    intro Ψ' hΨ' v hv c₁ c₂ hc₁ hc₂
    have hnot_inc : ∀ d : G.Dart, d.fst = v → d.edge ∉ cycleFamilyEdges base cyc S := by
      intro d hd hmem
      obtain ⟨i, hiS, hde⟩ := mem_cycleFamilyEdges_iff.mp hmem
      have hv_i : v ∈ (cyc i).support := hd ▸ Walk.fst_mem_support_of_mem_edges (cyc i) hde
      exact hv (mem_cycleFamilyVertices_iff.mpr ⟨i, hiS, hv_i⟩)
    obtain ⟨-, hconn, -⟩ := (S₀.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (S₀.vertexLink v).connected_iff.mp hconn
    let a : (S₀.vertexLink v).V := ⟨S₀.outgoing c₁, (S₀.src_outgoing c₁).trans hc₁⟩
    let b : (S₀.vertexLink v).V := ⟨S₀.outgoing c₂, (S₀.src_outgoing c₂).trans hc₂⟩
    obtain ⟨p⟩ := (S₀.vertexLink v).preconnected_iff.mp hpre a b
    have hlink : ∀ {x y : (S₀.vertexLink v).V}
        (q : (S₀.vertexLink v).Path x y)
        (cx cy : S₀.Corner),
        (S₀.outgoing cx).edge = (x.val : G.Dart).edge →
        (S₀.outgoing cy).edge = (y.val : G.Dart).edge →
        (cx.1 ∈ Ψ' ↔ cy.1 ∈ Ψ') := by
      intro x y q
      induction q with
      | nil =>
        intro cx cy hx hy
        exact hsame_edge Ψ' hΨ' cx cy (hx.trans hy.symm) (hx ▸ hnot_inc x.val x.property)
      | @cons m n q d ih =>
        intro cx cy hx hy
        obtain ⟨⟨⟨k, hk⟩, b0⟩, hsrc, htgt⟩ := d
        cases b0
        · have hsrc' : (S₀.incoming k : G.Dart).symm = m.val :=
            (S₀.vertexLink_src_false ⟨k, hk⟩).symm.trans (congrArg Subtype.val hsrc)
          have htgt' : (S₀.outgoing k : G.Dart) = n.val :=
            (S₀.vertexLink_src_true ⟨k, hk⟩).symm.trans (congrArg Subtype.val htgt)
          have hm : (S₀.outgoing (S₀.prevCorner k)).edge = (m.val : G.Dart).edge := by
            let di : G.Dart := S₀.incoming k
            have hinc : (S₀.outgoing (S₀.prevCorner k) : G.Dart) = di :=
              (S₀.incoming_eq_outgoing_prevCorner k).symm
            rw [hinc, ← di.edge_symm]
            exact congrArg Dart.edge hsrc'
          have hn : (S₀.outgoing k).edge = (n.val : G.Dart).edge := congrArg Dart.edge htgt'
          have h1 := ih cx (S₀.prevCorner k) hx hm
          have h2 := hsame_edge Ψ' hΨ' k cy (hn.trans hy.symm) (hn ▸ hnot_inc n.val n.property)
          rw [S₀.prevCorner_fst] at h1
          exact h1.trans h2
        · have hsrc' : (S₀.outgoing k : G.Dart) = m.val :=
            (S₀.vertexLink_src_true ⟨k, hk⟩).symm.trans (congrArg Subtype.val hsrc)
          have htgt' : (S₀.incoming k : G.Dart).symm = n.val :=
            (S₀.vertexLink_src_false ⟨k, hk⟩).symm.trans (congrArg Subtype.val htgt)
          have hm : (S₀.outgoing k).edge = (m.val : G.Dart).edge := congrArg Dart.edge hsrc'
          have hn : (S₀.outgoing (S₀.prevCorner k)).edge = (n.val : G.Dart).edge := by
            let di : G.Dart := S₀.incoming k
            have hinc : (S₀.outgoing (S₀.prevCorner k) : G.Dart) = di :=
              (S₀.incoming_eq_outgoing_prevCorner k).symm
            rw [hinc, ← di.edge_symm]
            exact congrArg Dart.edge htgt'
          have h1 := ih cx k hx hm
          have h2 := hsame_edge Ψ' hΨ' (S₀.prevCorner k) cy (hn.trans hy.symm)
            (hn ▸ hnot_inc n.val n.property)
          rw [S₀.prevCorner_fst] at h2
          exact h1.trans h2
    exact hlink p c₁ c₂ rfl rfl
  -- Find a face subset `Ψ'` with `Φ.faceSumEdges Ψ' = cycleFamilyEdges base cyc S` such that
  -- NO face in `Ψ'` touches any vertex of `U := (cycleFamilyVertices base cyc Set.univ)ᶜ`.
  let U : Set V := (cycleFamilyVertices base cyc Set.univ)ᶜ
  have hex_Ψ' : ∃ Ψ' : Set Φ.Face, Φ.faceSumEdges Ψ' = cycleFamilyEdges base cyc S ∧
      ∀ f ∈ Ψ', ∀ v ∈ Φ.faceVertices f, v ∉ U := by
    by_cases hU : U.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hU
      obtain ⟨-, hconn, -⟩ := (S₀.hasSurfaceLink_iff u₀).mp (Φ.hasSurfaceLink u₀)
      obtain ⟨⟨⟨d₀, hd₀⟩⟩, -⟩ := (S₀.vertexLink u₀).connected_iff.mp hconn
      have hex_c₀ : ∃ c₀ : S₀.Corner, S₀.cornerVertex c₀ = u₀ := by
        obtain ⟨c₀, hc₀ | hc₀⟩ := S₀.exists_outgoing_eq d₀
        · exact ⟨c₀, (S₀.src_outgoing c₀).symm.trans (hc₀ ▸ hd₀)⟩
        · exact ⟨S₀.nextCorner c₀, (S₀.tgt_outgoing c₀).symm.trans (hc₀ ▸ hd₀)⟩
      obtain ⟨c₀, hc₀_v⟩ := hex_c₀
      let f₀ : Φ.Face := c₀.1
      let Ψ' : Set Φ.Face := if f₀ ∈ Ψ then Ψᶜ else Ψ
      have hΨ' : Φ.faceSumEdges Ψ' = cycleFamilyEdges base cyc S := by
        dsimp only [Ψ']
        split_ifs
        · rw [Φ.faceSumEdges_compl, hΨ]
        · exact hΨ
      have hc₀_not : f₀ ∉ Ψ' := by
        dsimp only [Ψ']
        split_ifs with h
        · exact fun hc ↦ hc h
        · exact h
      have hU_not : ∀ u ∈ U, ∀ c : S₀.Corner, S₀.cornerVertex c = u → (c.1 : Φ.Face) ∉ Ψ' := by
        intro u hu c hcu
        obtain ⟨w⟩ := ((G.isInducedAndNonseparating_iff base cyc).mp hind).2 ⟨u₀, hu₀⟩ ⟨u, hu⟩
        have hwalk : ∀ {a b : U} (q : (G.induce U).Walk a b)
            (ca cb : S₀.Corner),
            S₀.cornerVertex ca = a.val →
            S₀.cornerVertex cb = b.val →
            ((ca.1 : Φ.Face) ∈ Ψ' ↔ (cb.1 : Φ.Face) ∈ Ψ') := by
          intro a b q
          induction q with
          | @nil x =>
            intro ca cb ha hb
            exact hsame_vert Ψ' hΨ' x.val
              (fun h ↦ x.property (cycleFamilyVertices_mono (Set.subset_univ S) h)) ca cb ha hb
          | @cons x y z hadj q ih =>
            intro ca cb ha hb
            let d : G.Dart := ⟨(x.val, y.val), hadj⟩
            obtain ⟨cd, hcd | hcd⟩ := S₀.exists_outgoing_eq d
            · have hcd_x : S₀.cornerVertex cd = x.val :=
                (S₀.src_outgoing cd).symm.trans (congrArg (fun d' : G.Dart ↦ d'.fst) hcd)
              have hcdn_y : S₀.cornerVertex (S₀.nextCorner cd) = y.val :=
                (S₀.tgt_outgoing cd).symm.trans (congrArg (fun d' : G.Dart ↦ d'.snd) hcd)
              have h1 := hsame_vert Ψ' hΨ' x.val
                (fun h ↦ x.property (cycleFamilyVertices_mono (Set.subset_univ S) h)) ca cd ha hcd_x
              have h2 := ih (S₀.nextCorner cd) cb hcdn_y hb
              rw [S₀.nextCorner_fst] at h2
              exact h1.trans h2
            · have hcd_y : S₀.cornerVertex cd = y.val :=
                (S₀.src_outgoing cd).symm.trans (congrArg (fun d' : G.Dart ↦ d'.fst) hcd)
              have hcdn_x : S₀.cornerVertex (S₀.nextCorner cd) = x.val :=
                (S₀.tgt_outgoing cd).symm.trans (congrArg (fun d' : G.Dart ↦ d'.snd) hcd)
              have h1 := hsame_vert Ψ' hΨ' x.val
                (fun h ↦ x.property (cycleFamilyVertices_mono (Set.subset_univ S) h)) ca
                (S₀.nextCorner cd) ha hcdn_x
              rw [S₀.nextCorner_fst] at h1
              exact h1.trans (ih cd cb hcd_y hb)
        exact mt (hwalk w c₀ c hc₀_v hcu).mpr hc₀_not
      refine ⟨Ψ', hΨ', fun f hf v hv hvU ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Φ.mem_faceVertices_iff.mp hv
      have hcv_k : S₀.cornerVertex ⟨f, k⟩ = Φ.faceVertex f k :=
        (S₀.src_outgoing ⟨f, k⟩).symm.trans
          (congrArg (fun d : G.Dart ↦ d.fst) (S₀.outgoing_def ⟨f, k⟩))
      exact hU_not _ hvU ⟨f, k⟩ hcv_k hf
    · rw [Set.not_nonempty_iff_eq_empty] at hU
      exact ⟨Ψ, hΨ, fun _ _ v _ hvU ↦ by rw [hU] at hvU; exact hvU⟩
  obtain ⟨Ψ', hΨ', hnoU⟩ := hex_Ψ'
  -- Pick an edge `e₀` of `cyc i₀`.
  have hlen3 : 3 ≤ (cyc i₀).length := (hcyc i₀).three_le_length
  let e₀ : Sym2 V := (cyc i₀).edges[0]'(by rw [Walk.length_edges]; omega)
  have he₀_mem : e₀ ∈ (cyc i₀).edges := List.getElem_mem _
  have he₀_sum : e₀ ∈ Φ.faceSumEdges Ψ' :=
    hΨ'.symm ▸ (mem_cycleFamilyEdges_iff.mpr ⟨i₀, hi₀S, he₀_mem⟩)
  obtain ⟨_, c₁, _, hc₁_e, _, hc₁_Ψ', _⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he₀_sum
  let f : Φ.Face := c₁.1
  -- Show every vertex and edge of `f` lies in `cyc i₀`.
  have hf_in_C : ∀ k : Fin (Φ.sides f),
      Φ.faceVertex f k ∈ cycleFamilyVertices base cyc Set.univ := fun k ↦
    Classical.not_not.mp (hnoU f hc₁_Ψ' (Φ.faceVertex f k) (Φ.mem_faceVertices_iff.mpr ⟨k, rfl⟩))
  -- No edge of `G` connects `cyc i₀` to `cyc j` for `j ≠ i₀` (by `hind.1` and `hdisj`).
  have hstep_i₀ : ∀ k : Fin (Φ.sides f),
      Φ.faceVertex f k ∈ (cyc i₀).support →
      (Φ.side f k).edge ∈ (cyc i₀).edges ∧
        Φ.faceVertex f (finRotate (Φ.sides f) k) ∈ (cyc i₀).support := by
    intro k hk
    have hadj : G.Adj (Φ.faceVertex f k) (Φ.faceVertex f (finRotate (Φ.sides f) k)) := by
      have ht := Φ.tgt_side f k
      change G.Adj (Φ.side f k).fst (Φ.side f (finRotate (Φ.sides f) k)).fst
      rw [← ht]; exact (Φ.side f k).adj
    have hedge_C : (Φ.side f k).edge ∈ cycleFamilyEdges base cyc Set.univ := by
      have h1 := ((G.isInducedAndNonseparating_iff base cyc).mp hind).1
        (hf_in_C k) (hf_in_C (finRotate (Φ.sides f) k)) hadj
      have ht := Φ.tgt_side f k
      change s((Φ.side f k).fst, (Φ.side f (finRotate (Φ.sides f) k)).fst) ∈ _ at h1
      rwa [← ht] at h1
    obtain ⟨j, _, hj_edge⟩ := mem_cycleFamilyEdges_iff.mp hedge_C
    have hji : j = i₀ := by
      by_contra hne
      have hmem_j : Φ.faceVertex f k ∈ (cyc j).support :=
        Walk.fst_mem_support_of_mem_edges (cyc j) hj_edge
      exact Set.disjoint_left.mp (hdisj hne) hmem_j hk
    subst hji
    refine ⟨hj_edge, ?_⟩
    have ht := Φ.tgt_side f k
    change (Φ.side f (finRotate (Φ.sides f) k)).fst ∈ (cyc j).support
    rw [← ht]
    exact Walk.snd_mem_support_of_mem_edges (cyc j) hj_edge
  let k₀ : Fin (Φ.sides f) := c₁.2
  have hc₁_side_e : (Φ.side f k₀).edge = e₀ :=
    (congrArg Dart.edge (S₀.outgoing_def c₁)).symm.trans hc₁_e
  have hc₁_supp : Φ.faceVertex f k₀ ∈ (cyc i₀).support :=
    Walk.fst_mem_support_of_mem_edges (cyc i₀) (hc₁_side_e.symm ▸ he₀_mem)
  have hall_in_i₀ : ∀ k : Fin (Φ.sides f),
      Φ.faceVertex f k ∈ (cyc i₀).support ∧ (Φ.side f k).edge ∈ (cyc i₀).edges := by
    have hpow_supp : ∀ m : ℕ,
        Φ.faceVertex f (((finRotate (Φ.sides f)) ^ m) k₀) ∈ (cyc i₀).support := by
      intro m
      induction m with
      | zero => simpa using hc₁_supp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hstep_i₀ _ ih).2
    have hrot_surj : ∀ k : Fin (Φ.sides f), ∃ m : ℕ, ((finRotate (Φ.sides f)) ^ m) k₀ = k := by
      intro k
      have hn : 0 < Φ.sides f := Φ.sides_pos f
      have h1 : ∀ (m : ℕ) (x : Fin (Φ.sides f)),
          (((finRotate (Φ.sides f)) ^ m) x : ℕ) = (x.val + m) % Φ.sides f := by
        intro m
        induction m with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
        | succ m ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply]
          have hfin : ∀ y : Fin (Φ.sides f),
              (finRotate (Φ.sides f) y : ℕ) = (y.val + 1) % Φ.sides f := fun y ↦ by
            have _ : NeZero (Φ.sides f) := ⟨hn.ne'⟩
            rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
          rw [hfin, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      refine ⟨(Φ.sides f - k₀.val) + k.val, Fin.ext ?_⟩
      rw [h1, show k₀.val + (Φ.sides f - k₀.val + k.val) = Φ.sides f + k.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    intro k
    obtain ⟨m, rfl⟩ := hrot_surj k
    exact ⟨hpow_supp m, (hstep_i₀ _ (hpow_supp m)).1⟩
  have hedge_inj : Function.Injective fun k : Fin (Φ.sides f) ↦ (Φ.side f k).edge := by
    intro k₁ k₂ heq
    by_contra hne
    have hmem_sum : (Φ.side f k₁).edge ∈ Φ.faceSumEdges Ψ' :=
      hΨ'.symm ▸ (mem_cycleFamilyEdges_iff.mpr ⟨i₀, hi₀S, (hall_in_i₀ k₁).2⟩)
    have hcard1 : Nat.card {c : S₀.Corner //
        c.1 ∈ Ψ' ∧ (S₀.outgoing c).edge = (Φ.side f k₁).edge} = 1 :=
      (Φ.mem_faceSumEdges_iff.mp hmem_sum).2
    let x₁ : {c : S₀.Corner // c.1 ∈ Ψ' ∧ (S₀.outgoing c).edge = (Φ.side f k₁).edge} :=
      ⟨⟨f, k₁⟩, hc₁_Ψ', congrArg Dart.edge (S₀.outgoing_def ⟨f, k₁⟩)⟩
    let x₂ : {c : S₀.Corner // c.1 ∈ Ψ' ∧ (S₀.outgoing c).edge = (Φ.side f k₁).edge} :=
      ⟨⟨f, k₂⟩, hc₁_Ψ', (congrArg Dart.edge (S₀.outgoing_def ⟨f, k₂⟩)).trans heq.symm⟩
    have hsub : Subsingleton {c : S₀.Corner //
        c.1 ∈ Ψ' ∧ (S₀.outgoing c).edge = (Φ.side f k₁).edge} :=
      (Nat.card_eq_one_iff_exists.mp hcard1).elim fun a ha ↦ ⟨fun u v ↦ (ha u).trans (ha v).symm⟩
    have hEq := Subsingleton.elim x₁ x₂
    exact hne (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hEq)).2)
  have hface_eq_edges : Φ.faceEdges f = {e | e ∈ (cyc i₀).edges} := by
    refine Set.Subset.antisymm (fun e he ↦ by
      obtain ⟨k, hk⟩ := Φ.mem_faceEdges_iff.mp he
      exact hk ▸ (hall_in_i₀ k).2) ?_
    have hlen_d : (cyc i₀).darts.length = (cyc i₀).length := Walk.length_darts (cyc i₀)
    have hnodup_drop : (cyc i₀).support.dropLast.Nodup := (hcyc i₀).nodup_dropLast_support
    have hsupp_len : (cyc i₀).support.length = (cyc i₀).length + 1 := Walk.length_support (cyc i₀)
    have hdrop_len : (cyc i₀).support.dropLast.length = (cyc i₀).length := by
      rw [List.length_dropLast, hsupp_len]; omega
    have hspread : ∀ (k : Fin (Φ.sides f)) (e : Sym2 V),
        e ∈ (cyc i₀).edges → Φ.faceVertex f k ∈ e → e ∈ Φ.faceEdges f := by
      intro k e he hv
      have hkp_ne : (finRotate (Φ.sides f)).symm k ≠ k := by
        intro hEq
        have h1 := congrArg (finRotate (Φ.sides f)) hEq
        rw [Equiv.apply_symm_apply] at h1
        have hside2 : 2 ≤ Φ.sides f := by
          by_contra hlt
          have h1s : Φ.sides f = 1 := by have := Φ.sides_pos f; omega
          have hrot0 : finRotate (Φ.sides f) k = k := Fin.ext (by omega)
          have ht := Φ.tgt_side f k; rw [hrot0] at ht
          exact (Φ.side f k).adj.ne ht.symm
        have _ : NeZero (Φ.sides f) := ⟨by omega⟩
        have hv1 := congrArg Fin.val h1
        rw [finRotate_apply, Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < Φ.sides f)] at hv1
        by_cases hlt : k.val + 1 < Φ.sides f
        · rw [Nat.mod_eq_of_lt hlt] at hv1; omega
        · have heq' : k.val + 1 = Φ.sides f := by omega
          rw [heq', Nat.mod_self] at hv1; omega
      let e1 := (Φ.side f k).edge
      let e2 := (Φ.side f ((finRotate (Φ.sides f)).symm k)).edge
      have he1_ne_e2 : e1 ≠ e2 := fun h ↦ hkp_ne (hedge_inj h).symm
      set v := Φ.faceVertex f k
      have hv_supp : v ∈ (cyc i₀).support := (hall_in_i₀ k).1
      have hgetVert_eq : ∀ (m : ℕ) (hm : m < (cyc i₀).length),
          (cyc i₀).support[m]'(by omega) = (cyc i₀).getVert m := fun m hm ↦
        (Walk.getVert_eq_support_getElem (cyc i₀) (by omega)).symm
      have hgetVert_inj : ∀ {a b : ℕ} (ha : a < (cyc i₀).length) (hb : b < (cyc i₀).length),
          (cyc i₀).getVert a = (cyc i₀).getVert b → a = b := by
        intro a b ha hb heq
        have h1 : (cyc i₀).support.dropLast[a]'(by omega) =
            (cyc i₀).support.dropLast[b]'(by omega) := by
          rw [List.getElem_dropLast, List.getElem_dropLast, hgetVert_eq a ha, hgetVert_eq b hb]
          exact heq
        exact (List.Nodup.getElem_inj_iff hnodup_drop).mp h1
      have hv_drop : v ∈ (cyc i₀).support.dropLast := by
        have hsupp : (cyc i₀).support = (cyc i₀).support.dropLast ++ [base i₀] := by
          have hne_s : (cyc i₀).support ≠ [] := Walk.support_ne_nil (cyc i₀)
          have hlast : (cyc i₀).support.getLast hne_s = base i₀ := Walk.getLast_support (cyc i₀)
          conv_lhs => rw [← List.dropLast_append_getLast hne_s, hlast]
        rw [hsupp, List.mem_append, List.mem_singleton] at hv_supp
        rcases hv_supp with h | hbase
        · exact h
        · have h0 : (0 : ℕ) < (cyc i₀).support.dropLast.length := by omega
          have hget : (cyc i₀).support.dropLast[0] = v := by
            rw [List.getElem_dropLast, hgetVert_eq 0 (by omega), Walk.getVert_zero, hbase]
          exact hget ▸ List.getElem_mem h0
      obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := List.mem_iff_getElem.mp hv_drop
      have hm₀_p : m₀ < (cyc i₀).length := by omega
      have hget_m₀ : (cyc i₀).getVert m₀ = v := by
        rw [List.getElem_dropLast, hgetVert_eq m₀ hm₀_p] at hm₀_eq; exact hm₀_eq
      let mprev : ℕ := if m₀ = 0 then (cyc i₀).length - 1 else m₀ - 1
      have hmprev_p : mprev < (cyc i₀).length := by dsimp [mprev]; split_ifs <;> omega
      let c_e1 : Sym2 V := ((cyc i₀).darts[m₀]'(by omega)).edge
      let c_e2 : Sym2 V := ((cyc i₀).darts[mprev]'(by omega)).edge
      have hin2 : ∀ x : Sym2 V, x ∈ (cyc i₀).edges → v ∈ x → x = c_e1 ∨ x = c_e2 := by
        intro x hx hvx
        rw [Walk.edges, List.mem_map] at hx
        obtain ⟨d, hd_mem, rfl⟩ := hx
        obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hd_mem
        have hm_p : m < (cyc i₀).length := by omega
        have hfst : ((cyc i₀).darts[m]'(by omega)).fst = (cyc i₀).getVert m :=
          congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert m (by omega))
        have hsnd : ((cyc i₀).darts[m]'(by omega)).snd = (cyc i₀).getVert (m + 1) :=
          congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert m (by omega))
        rcases Sym2.mem_iff.mp hvx with h1 | h2
        · have hmm₀ : m = m₀ :=
            hgetVert_inj hm_p hm₀_p (hfst.symm.trans (h1.symm.trans hget_m₀.symm))
          left; simp [hmm₀, c_e1]
        · have hm_succ : (cyc i₀).getVert (m + 1) = v := hsnd.symm.trans h2.symm
          have hm_eq : m = mprev := by
            dsimp [mprev]
            by_cases hlast : m + 1 = (cyc i₀).length
            · have hm₀0 : m₀ = 0 := by
                have h0m : (cyc i₀).getVert 0 = (cyc i₀).getVert m₀ :=
                  (Walk.getVert_zero (cyc i₀)).trans ((Walk.getVert_length (cyc i₀)).symm.trans
                    ((congrArg (cyc i₀).getVert hlast.symm).trans (hm_succ.trans hget_m₀.symm)))
                exact (hgetVert_inj (by omega) hm₀_p h0m).symm
              simp only [hm₀0, ↓reduceIte]; omega
            · have hm1 : m + 1 = m₀ := hgetVert_inj (by omega) hm₀_p (hm_succ.trans hget_m₀.symm)
              have hm₀0 : m₀ ≠ 0 := by omega
              simp only [hm₀0, ↓reduceIte]; omega
          right; simp [hm_eq, c_e2]
      have h1_in : e1 = c_e1 ∨ e1 = c_e2 :=
        hin2 e1 (hall_in_i₀ k).2 (Sym2.mem_mk_left _ _)
      have h2_in : e2 = c_e1 ∨ e2 = c_e2 := by
        refine hin2 e2 (hall_in_i₀ ((finRotate _).symm k)).2 ?_
        have ht := Φ.tgt_side f ((finRotate (Φ.sides f)).symm k)
        rw [Equiv.apply_symm_apply] at ht
        change v ∈ s((Φ.side f _).fst, (Φ.side f _).snd)
        rw [ht]; exact Sym2.mem_mk_right _ _
      have he_in : e = c_e1 ∨ e = c_e2 := hin2 e he hv
      rcases h1_in with h1 | h1 <;> rcases h2_in with h2 | h2
      · exact (he1_ne_e2 (h1.trans h2.symm)).elim
      · rcases he_in with rfl | rfl
        · exact h1 ▸ Φ.mem_faceEdges_iff.mpr ⟨k, rfl⟩
        · exact h2 ▸ Φ.mem_faceEdges_iff.mpr ⟨(finRotate _).symm k, rfl⟩
      · rcases he_in with rfl | rfl
        · exact h2 ▸ Φ.mem_faceEdges_iff.mpr ⟨(finRotate _).symm k, rfl⟩
        · exact h1 ▸ Φ.mem_faceEdges_iff.mpr ⟨k, rfl⟩
      · exact (he1_ne_e2 (h1.trans h2.symm)).elim
    have hstep_cyc : ∀ (m : ℕ) (hm : m < (cyc i₀).length),
        ((cyc i₀).darts[m]'(by omega)).edge ∈ Φ.faceEdges f →
        ((cyc i₀).darts[(m + 1) % (cyc i₀).length]'(by
          rw [hlen_d]; exact Nat.mod_lt _ (by omega))).edge ∈ Φ.faceEdges f := by
      intro m hm hmem
      obtain ⟨k, hk⟩ := Φ.mem_faceEdges_iff.mp hmem
      set w := (cyc i₀).getVert (m + 1)
      have hw_edge : w ∈ (Φ.side f k).edge := by
        rw [hk]
        have hsnd : ((cyc i₀).darts[m]'(by omega)).snd = w :=
          congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert m (by omega))
        rw [← hsnd]; exact Sym2.mem_mk_right _ _
      have hw_vert : ∃ k' : Fin (Φ.sides f), Φ.faceVertex f k' = w := by
        rcases Sym2.mem_iff.mp hw_edge with h1 | h2
        · exact ⟨k, h1.symm⟩
        · refine ⟨finRotate (Φ.sides f) k, ?_⟩
          have ht := Φ.tgt_side f k
          exact ht.symm.trans h2.symm
      obtain ⟨k', hk'⟩ := hw_vert
      have hw_next : w ∈ ((cyc i₀).darts[(m + 1) % (cyc i₀).length]'(by
          rw [hlen_d]; exact Nat.mod_lt _ (by omega))).edge := by
        have hfst : ((cyc i₀).darts[(m + 1) % (cyc i₀).length]'(by
            rw [hlen_d]; exact Nat.mod_lt _ (by omega))).fst = w := by
          have h : ((cyc i₀).darts[(m + 1) % (cyc i₀).length]'(by
              rw [hlen_d]; exact Nat.mod_lt _ (by omega))).fst =
              (cyc i₀).getVert ((m + 1) % (cyc i₀).length) :=
            congrArg (fun d : G.Dart ↦ d.fst)
              (Walk.darts_getElem_eq_getVert ((m + 1) % (cyc i₀).length)
                (by rw [hlen_d]; exact Nat.mod_lt _ (by omega)))
          rw [h]
          by_cases hlast : m + 1 = (cyc i₀).length
          · rw [hlast, Nat.mod_self, Walk.getVert_zero]
            exact (Walk.getVert_length (cyc i₀)).symm.trans (congrArg (cyc i₀).getVert hlast.symm)
          · rw [Nat.mod_eq_of_lt (by omega)]
        rw [← hfst]; exact Sym2.mem_mk_left _ _
      refine hspread k' _ ?_ (hk'.symm ▸ hw_next)
      rw [Walk.edges, List.mem_map]
      exact ⟨_, List.getElem_mem _, rfl⟩
    have h0_mem : ((cyc i₀).darts[0]'(by omega)).edge ∈ Φ.faceEdges f := by
      have he0 : ((cyc i₀).darts[0]'(by omega)).edge = e₀ := by
        simp [e₀, Walk.edges]
      rw [he0]; exact Φ.mem_faceEdges_iff.mpr ⟨k₀, hc₁_side_e⟩
    have hall_m : ∀ (m : ℕ) (hm : m < (cyc i₀).length),
        ((cyc i₀).darts[m]'(by omega)).edge ∈ Φ.faceEdges f := by
      intro m
      induction m with
      | zero => intro _; exact h0_mem
      | succ m ih =>
        intro hm
        have h := hstep_cyc m (by omega) (ih (by omega))
        simpa [Nat.mod_eq_of_lt hm] using h
    intro e he
    rw [Set.mem_ofPred_eq, Walk.edges, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hd
    exact hall_m m (by omega)
  have hlen_eq : Φ.sides f = (cyc i₀).length := by
    have hcard_f : (Φ.faceEdges f).ncard = Φ.sides f := by
      rw [Φ.faceEdges_def f]
      have hfin : (Set.range fun k : Fin (Φ.sides f) ↦ (Φ.side f k).edge) =
          ↑(Finset.image (fun k : Fin (Φ.sides f) ↦ (Φ.side f k).edge) Finset.univ) := by
        ext e; simp
      rw [hfin, Set.ncard_coe_finset, Finset.card_image_of_injective _ hedge_inj, Finset.card_univ,
        Fintype.card_fin]
    have hcard_p : ({e | e ∈ (cyc i₀).edges} : Set (Sym2 V)).ncard = (cyc i₀).length := by
      have hset : ({e | e ∈ (cyc i₀).edges} : Set (Sym2 V)) = ↑(cyc i₀).edges.toFinset := by
        ext e; simp
      rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hcyc i₀).edges_nodup,
        Walk.length_edges]
    rw [← hcard_f, hface_eq_edges, hcard_p]
  exact hnofac i₀ (Φ.isFacialCycle_iff (cyc i₀) |>.mpr ⟨f, hlen_eq, hface_eq_edges⟩)

/-! ### Theorem: Genus Bound for Homologically Independent Cycles -/

/-- **Genus bound for homologically independent cycles**: any finite family of pairwise
vertex-disjoint homologically independent simple cycles in a closed 2-cell surface embedding `Φ`
(orientable or non-orientable) has cardinality at most `Φ.genus`. -/
theorem card_le_genus_of_isHomologicallyIndependent
    {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support})
    (hhom : Φ.IsHomologicallyIndependent base cyc) :
    Fintype.card ι ≤ Φ.genus := by
  obtain ⟨b, S_cap, hclosed, heuler, hcard_le, hori_eq⟩ :=
    Φ.exists_capped_model_of_isHomologicallyIndependent hcyc hdisj hhom
  have hle2 : S_cap.eulerChar ≤ 2 := S_cap.eulerChar_le_two hclosed
  by_cases ho : Φ.IsOrientable
  · have hb2 := hori_eq ho
    have hχ := Φ.eulerChar_eq_two_sub_two_mul_genus ho
    omega
  · have hχ := Φ.eulerChar_eq_two_sub_genus ho
    omega

end SurfaceEmbedding

/-! ### Concrete Witnesses on $K_4$ (Sphere) and $K_{3,3}$ (Torus) -/

section ConcreteWitnesses

/-- On the tetrahedral genus-`0` embedding of $K_4$, no nonempty finite family of pairwise
vertex-disjoint simple cycles is homologically independent. -/
theorem not_isHomologicallyIndependent_completeGraphFin4
    {ι : Type*} [Finite ι] [Nonempty ι]
    {base : ι → Fin 4} {cyc : ∀ i, (⊤ : SimpleGraph (Fin 4)).Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support}) :
    ¬ completeGraphFin4SurfaceEmbedding.IsHomologicallyIndependent base cyc := fun hhom ↦ by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hle := completeGraphFin4SurfaceEmbedding.card_le_genus_of_isHomologicallyIndependent
    hcyc hdisj hhom
  rw [genus_completeGraphFin4SurfaceEmbedding] at hle
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- A concrete 4-cycle `0 → 1 → 2 → 3 → 0` in $K_{3,3}$ (`k33Graph`). -/
def k33FourCycle : k33Graph.Walk 0 0 :=
  .cons (by decide : k33Graph.Adj 0 1)
    (.cons (by decide : k33Graph.Adj 1 2)
      (.cons (by decide : k33Graph.Adj 2 3)
        (.cons (by decide : k33Graph.Adj 3 0) .nil)))

/-- The walk `k33FourCycle` is a simple 4-cycle in `k33Graph`. -/
theorem isCycle_k33FourCycle : k33FourCycle.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide, by rintro ⟨⟩, by decide⟩

/-- The 4-cycle `k33FourCycle` is not facial in `k33TorusEmbedding` (whose faces are hexagons). -/
theorem not_isFacialCycle_k33FourCycle :
    ¬ k33TorusEmbedding.IsFacialCycle k33FourCycle := by
  rintro ⟨f, hlen, -⟩
  rw [sides_k33TorusEmbedding] at hlen
  have h4 : k33FourCycle.length = 4 := rfl
  omega

/-- The singleton family `{k33FourCycle}` is induced and nonseparating in `k33Graph`. -/
theorem isInducedAndNonseparating_k33FourCycle :
    k33Graph.IsInducedAndNonseparating (fun _ : Fin 1 ↦ (0 : Fin 6)) (fun _ ↦ k33FourCycle) := by
  rw [isInducedAndNonseparating_iff]
  have hverts : ∀ x : Fin 6,
      x ∈ cycleFamilyVertices (fun _ : Fin 1 ↦ (0 : Fin 6)) (fun _ ↦ k33FourCycle) Set.univ ↔
        x ∈ ([0, 1, 2, 3, 0] : List (Fin 6)) := fun x ↦ by
    simp only [mem_cycleFamilyVertices_iff, Set.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨0, h⟩⟩
  refine ⟨fun u v hu hv hadj ↦ ?_, ?_⟩
  · rw [mem_cycleFamilyEdges_iff]
    refine ⟨0, trivial, ?_⟩
    have hu' := (hverts u).mp hu
    have hv' := (hverts v).mp hv
    change s(u, v) ∈ ([s(0, 1), s(1, 2), s(2, 3), s(3, 0)] : List (Sym2 (Fin 6)))
    fin_cases u <;> fin_cases v <;>
      first | decide | (exfalso; revert hu' hv' hadj; decide)
  · intro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u ∉ ([0, 1, 2, 3, 0] : List (Fin 6)) := mt (hverts u).mpr hu
    have hv' : v ∉ ([0, 1, 2, 3, 0] : List (Fin 6)) := mt (hverts v).mpr hv
    have hu45 : u = 4 ∨ u = 5 := by fin_cases u <;> first | exact .inl rfl | exact .inr rfl |
      exact (hu' (by decide)).elim
    have hv45 : v = 4 ∨ v = 5 := by fin_cases v <;> first | exact .inl rfl | exact .inr rfl |
      exact (hv' (by decide)).elim
    rcases hu45 with rfl | rfl <;> rcases hv45 with rfl | rfl
    · exact ⟨.nil⟩
    · exact ⟨.cons (by change k33Graph.Adj 4 5; decide) .nil⟩
    · exact ⟨.cons (by change k33Graph.Adj 5 4; decide) .nil⟩
    · exact ⟨.nil⟩

/-- Positive `[Nontrivial]` witness: the induced nonseparating non-facial 4-cycle `k33FourCycle`
in `k33TorusEmbedding` (`genus = 1`) forms a homologically independent singleton family attaining
the genus bound `Fintype.card (Fin 1) = k33TorusEmbedding.genus = 1`. -/
theorem isHomologicallyIndependent_k33FourCycle :
    k33TorusEmbedding.IsHomologicallyIndependent
      (fun _ : Fin 1 ↦ (0 : Fin 6)) (fun _ ↦ k33FourCycle) ∧
    Fintype.card (Fin 1) = k33TorusEmbedding.genus := by
  refine ⟨k33TorusEmbedding.isHomologicallyIndependent_of_induced_nonseparating
    (fun _ ↦ isCycle_k33FourCycle)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    isInducedAndNonseparating_k33FourCycle
    (fun _ ↦ not_isFacialCycle_k33FourCycle), ?_⟩
  rw [Fintype.card_fin, genus_k33TorusEmbedding]

end ConcreteWitnesses

end SimpleGraph
