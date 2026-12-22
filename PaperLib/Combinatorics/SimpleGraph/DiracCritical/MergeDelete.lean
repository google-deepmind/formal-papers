module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Merge-and-Delete Contractions for Simple Graphs

This module defines the merge-and-delete contraction obtained by deleting a vertex subset `B₀` and
identifying two vertices `x` and `y`, and proves non-colorability preservation and induced-degree
upper bounds used in Dirac's edge-density theorem for vertex-critical graphs.

## Main declarations

- `SimpleGraph.MergeDelVert` and `SimpleGraph.mergeDelGraph`: vertex subtype and contracted simple
  graph obtained by deleting `B₀` and identifying `x` with `y`.
- `SimpleGraph.mergeDelGraph_def`, `SimpleGraph.mergeDelGraph_adj`,
  `SimpleGraph.card_mergeDelVert`: definitional, simp, and cardinality API for `mergeDelGraph`.
- `SimpleGraph.not_colorable_mergeDelGraph`: preservation of non-`(r - 1)`-colorability when every
  vertex of `B₀` has degree at most `r - 1` and is adjacent to both `x` and `y`.
- `SimpleGraph.degree_induce_mergeDel_le`: degree bounds in induced subgraphs of `mergeDelGraph`
  away from `x`.

## References

* Leyou Xu, Bo Zhou, *Proving a conjecture concerning chromatic number, size and least
  eigenvalue*, arXiv:2608.03271 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

variable {V : Type*}

/-- Vertex subtype obtained by deleting `B₀` and `y`. -/
abbrev MergeDelVert {V : Type*} (B₀ : Finset V) (y : V) : Type _ :=
  {v : V // v ∉ B₀ ∧ v ≠ y}

/-- Graph obtained by deleting `B₀` and identifying `x` with `y`. -/
def mergeDelGraph {V : Type*} (G : SimpleGraph V) (B₀ : Finset V) (x y : V) :
    SimpleGraph (MergeDelVert B₀ y) where
  Adj a b :=
    (a.val ≠ x ∧ b.val ≠ x ∧ G.Adj a.val b.val) ∨
    (a.val = x ∧ b.val ≠ x ∧ (G.Adj x b.val ∨ G.Adj y b.val)) ∨
    (a.val ≠ x ∧ b.val = x ∧ (G.Adj a.val x ∨ G.Adj a.val y))
  symm := ⟨by
    rintro a b (⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩)
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨hb, ha, hab.imp (fun h ↦ h.symm) (fun h ↦ h.symm)⟩)
    · exact Or.inr (Or.inl ⟨hb, ha, hab.imp (fun h ↦ h.symm) (fun h ↦ h.symm)⟩)⟩
  loopless := ⟨by
    rintro a (⟨_, _, haa⟩ | ⟨ha, hna, _⟩ | ⟨hna, ha, _⟩)
    · exact G.loopless.irrefl a.val haa
    · exact hna ha
    · exact hna ha⟩

/-- Definitional expansion of adjacency in `mergeDelGraph`. -/
lemma mergeDelGraph_def {G : SimpleGraph V} {B₀ : Finset V} {x y : V}
    (a b : MergeDelVert B₀ y) :
    (mergeDelGraph G B₀ x y).Adj a b ↔
      (a.val ≠ x ∧ b.val ≠ x ∧ G.Adj a.val b.val) ∨
      (a.val = x ∧ b.val ≠ x ∧ (G.Adj x b.val ∨ G.Adj y b.val)) ∨
      (a.val ≠ x ∧ b.val = x ∧ (G.Adj a.val x ∨ G.Adj a.val y)) := by
  exact Iff.rfl

/-- Simp/grind characterization of adjacency in `mergeDelGraph`. -/
@[simp, grind =]
lemma mergeDelGraph_adj {G : SimpleGraph V} {B₀ : Finset V} {x y : V}
    {a b : MergeDelVert B₀ y} :
    (mergeDelGraph G B₀ x y).Adj a b ↔
      (a.val ≠ x ∧ b.val ≠ x ∧ G.Adj a.val b.val) ∨
      (a.val = x ∧ b.val ≠ x ∧ (G.Adj x b.val ∨ G.Adj y b.val)) ∨
      (a.val ≠ x ∧ b.val = x ∧ (G.Adj a.val x ∨ G.Adj a.val y)) := by
  exact Iff.rfl

/-- Cardinality of `MergeDelVert B₀ y` when `y ∉ B₀`. -/
lemma card_mergeDelVert [Fintype V] [DecidableEq V] {B₀ : Finset V} {y : V}
    (hy : y ∉ B₀) :
    Fintype.card (MergeDelVert B₀ y) = Fintype.card V - B₀.card - 1 := by
  rw [Fintype.card_of_subtype ((Finset.univ \ B₀).erase y) (fun v ↦ by
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto),
    Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩),
    Finset.card_sdiff_of_subset (Finset.subset_univ B₀), Finset.card_univ]

/-- Non-`(r - 1)`-colorability is preserved under `mergeDelGraph` when every vertex of `B₀` has
degree at most `r - 1` and is adjacent to the distinct non-adjacent vertices `x` and `y`. -/
lemma not_colorable_mergeDelGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hnc : ¬ G.Colorable (r - 1)) {B₀ : Finset V} {x y : V}
    (hxB : x ∉ B₀) (hyB : y ∉ B₀) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hdeg : ∀ v ∈ B₀, G.degree v ≤ r - 1)
    (hxadj : ∀ v ∈ B₀, G.Adj v x) (hyadj : ∀ v ∈ B₀, G.Adj v y) :
    ¬ (mergeDelGraph G B₀ x y).Colorable (r - 1) := by
  classical
  rintro ⟨ψ⟩
  let x' : MergeDelVert B₀ y := ⟨x, hxB, hxy⟩
  let f₀ : V → Fin (r - 1) := fun v ↦
    if hv : v ∉ B₀ ∧ v ≠ y then ψ ⟨v, hv⟩ else ψ x'
  have hf₀_apply_of : ∀ (v : V) (hv : v ∉ B₀ ∧ v ≠ y), f₀ v = ψ ⟨v, hv⟩ :=
    fun v hv ↦ by dsimp only [f₀]; rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hf₀_apply_y : f₀ y = ψ x' := by
    dsimp only [f₀]; rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ h.2 rfl))]
  have hf₀_valid : ∀ u v : V, u ∉ B₀ → v ∉ B₀ → G.Adj u v → f₀ u ≠ f₀ v := by
    intro u v huB hvB huv
    by_cases huy : u = y <;> by_cases hvy : v = y
    · exact absurd (huy.trans hvy.symm) huv.ne
    · have hvx : v ≠ x := fun h ↦ hnadj (huy ▸ h ▸ huv).symm
      rw [huy, hf₀_apply_y, hf₀_apply_of v ⟨hvB, hvy⟩]
      exact ψ.valid (Or.inr (Or.inl ⟨rfl, hvx, Or.inr (huy ▸ huv)⟩))
    · have hux : u ≠ x := fun h ↦ hnadj (h ▸ hvy ▸ huv)
      rw [hvy, hf₀_apply_of u ⟨huB, huy⟩, hf₀_apply_y]
      exact ψ.valid (Or.inr (Or.inr ⟨hux, rfl, Or.inr (hvy ▸ huv)⟩))
    · rw [hf₀_apply_of u ⟨huB, huy⟩, hf₀_apply_of v ⟨hvB, hvy⟩]
      by_cases hux : u = x <;> by_cases hvx : v = x
      · exact absurd (hux.trans hvx.symm) huv.ne
      · exact ψ.valid (Or.inr (Or.inl ⟨hux, hvx, Or.inl (hux ▸ huv)⟩))
      · exact ψ.valid (Or.inr (Or.inr ⟨hux, hvx, Or.inl (hvx ▸ huv)⟩))
      · exact ψ.valid (Or.inl ⟨hux, hvx, huv⟩)
  have hstep : ∀ S : Finset V, S ⊆ B₀ →
      ∃ f : V → Fin (r - 1),
        (∀ v ∉ S, f v = f₀ v) ∧
        (∀ u v : V, u ∉ B₀ \ S → v ∉ B₀ \ S → G.Adj u v → f u ≠ f v) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, fun _ _ ↦ rfl, fun u v hu hv huv ↦ ?_⟩
      rw [Finset.sdiff_empty] at hu hv
      exact hf₀_valid u v hu hv huv
    | @insert v S hvS ih =>
      intro hsub
      have hvB : v ∈ B₀ := hsub (Finset.mem_insert_self v S)
      obtain ⟨f, hf_out, hf_valid⟩ := ih (Finset.Subset.trans (Finset.subset_insert v S) hsub)
      let Nout : Finset V := G.neighborFinset v \ B₀
      let Nin : Finset V := G.neighborFinset v ∩ S
      have hxN : x ∈ Nout :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v x).mpr (hxadj v hvB), hxB⟩
      have hyN : y ∈ Nout :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v y).mpr (hyadj v hvB), hyB⟩
      have hfx : f x = ψ x' := by
        rw [hf_out x (fun hx ↦ hxB (hsub (Finset.mem_insert_of_mem hx)))]
        exact hf₀_apply_of x ⟨hxB, hxy⟩
      have hfy : f y = ψ x' := by
        rw [hf_out y (fun hy ↦ hyB (hsub (Finset.mem_insert_of_mem hy)))]
        exact hf₀_apply_y
      have hNout_card : (Nout.image f).card ≤ Nout.card - 1 := by
        have himg : Nout.image f = (Nout.erase y).image f := by
          ext c
          simp only [Finset.mem_image, Finset.mem_erase]
          refine ⟨?_, fun ⟨w, ⟨_, hw⟩, hfc⟩ ↦ ⟨w, hw, hfc⟩⟩
          rintro ⟨w, hw, rfl⟩
          by_cases hwy : w = y
          · exact ⟨x, ⟨hxy, hxN⟩, hwy ▸ hfx.trans hfy.symm⟩
          · exact ⟨w, ⟨hwy, hw⟩, rfl⟩
        rw [himg]
        exact Finset.card_image_le.trans (Finset.card_erase_of_mem hyN).le
      let forbidden : Finset (Fin (r - 1)) := Nout.image f ∪ Nin.image f
      have hforb_lt : forbidden.card < r - 1 := by
        have hdisj : Disjoint Nout Nin := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          (Finset.mem_sdiff.mp hw1).2 (hsub (Finset.mem_insert_of_mem (Finset.mem_inter.mp hw2).2))
        have hunion : Nout ∪ Nin ⊆ G.neighborFinset v :=
          Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left
        have hsum_card : Nout.card + Nin.card ≤ r - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_card hunion).trans
            (by rw [card_neighborFinset_eq_degree]; exact hdeg v hvB)
        have h1 : 1 ≤ Nout.card := Finset.card_pos.mpr ⟨y, hyN⟩
        calc forbidden.card ≤ (Nout.image f).card + (Nin.image f).card := Finset.card_union_le _ _
          _ ≤ (Nout.card - 1) + Nin.card := Nat.add_le_add hNout_card Finset.card_image_le
          _ < r - 1 := by omega
      have hex_col : ∃ c : Fin (r - 1), c ∉ forbidden := by
        by_contra hall
        push Not at hall
        have hsub_u : (Finset.univ : Finset (Fin (r - 1))) ⊆ forbidden := fun c _ ↦ hall c
        have hle := Finset.card_le_card hsub_u
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨c, hc⟩ := hex_col
      refine ⟨Function.update f v c, fun w hw ↦ ?_, fun a b ha hb hab ↦ ?_⟩
      · rw [Function.update_of_ne (fun h : w = v ↦ hw (h ▸ Finset.mem_insert_self v S))]
        exact hf_out w (fun hwS ↦ hw (Finset.mem_insert_of_mem hwS))
      · have ha' : a = v ∨ a ∉ B₀ \ S := by
          rw [Finset.mem_sdiff, Finset.mem_insert, not_and, not_not] at ha
          by_cases hav : a = v
          · exact Or.inl hav
          · exact Or.inr fun h ↦
              hav ((ha (Finset.mem_sdiff.mp h).1).resolve_right (Finset.mem_sdiff.mp h).2)
        have hb' : b = v ∨ b ∉ B₀ \ S := by
          rw [Finset.mem_sdiff, Finset.mem_insert, not_and, not_not] at hb
          by_cases hbv : b = v
          · exact Or.inl hbv
          · exact Or.inr fun h ↦
              hbv ((hb (Finset.mem_sdiff.mp h).1).resolve_right (Finset.mem_sdiff.mp h).2)
        rcases ha' with rfl | haS <;> rcases hb' with rfl | hbS
        · exact False.elim (hab.ne rfl)
        · rw [Function.update_self, Function.update_of_ne hab.ne']
          intro hfb
          apply hc
          by_cases hbB : b ∈ B₀
          · have hbS' : b ∈ S := by
              by_contra hnS
              exact hbS (Finset.mem_sdiff.mpr ⟨hbB, hnS⟩)
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab, hbS'⟩, hfb.symm⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a b).mpr hab, hbB⟩, hfb.symm⟩)
        · rw [Function.update_of_ne hab.ne, Function.update_self]
          intro hfa
          apply hc
          by_cases haB : a ∈ B₀
          · have haS' : a ∈ S := by
              by_contra hnS
              exact haS (Finset.mem_sdiff.mpr ⟨haB, hnS⟩)
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_inter.mpr ⟨(mem_neighborFinset G b a).mpr hab.symm, haS'⟩, hfa⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b a).mpr hab.symm, haB⟩, hfa⟩)
        · have hav : a ≠ v := fun h ↦ haS (Finset.mem_sdiff.mpr ⟨h ▸ hvB, h ▸ hvS⟩)
          have hbv : b ≠ v := fun h ↦ hbS (Finset.mem_sdiff.mpr ⟨h ▸ hvB, h ▸ hvS⟩)
          rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hf_valid a b haS hbS hab
  obtain ⟨f, _, hf_valid⟩ := hstep B₀ Finset.Subset.rfl
  rw [Finset.sdiff_self] at hf_valid
  exact hnc ⟨Coloring.mk f fun {u v} huv ↦ hf_valid u v (by simp) (by simp) huv⟩

/-- Degree comparison between an induced subgraph `F = (mergeDelGraph G B₀ x y).induce S_F` and
`G` at any vertex `v ∈ S_F` with `v.1.1 ≠ x`. -/
lemma degree_induce_mergeDel_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B₀ : Finset V} {x y : V} (hyB : y ∉ B₀)
    {S_F : Set (MergeDelVert B₀ y)} [Fintype S_F]
    [DecidableRel ((mergeDelGraph G B₀ x y).induce S_F).Adj]
    (v : S_F) (hvx : v.val.val ≠ x) :
    ((mergeDelGraph G B₀ x y).induce S_F).degree v ≤ G.degree v.val.val ∧
      ((∀ b ∈ B₀, G.Adj v.val.val b) →
        ((mergeDelGraph G B₀ x y).induce S_F).degree v + B₀.card ≤ G.degree v.val.val) := by
  classical
  let K : Finset V := S_F.toFinset.image Subtype.val
  have hF_congr : ∀ f₁ f₂ : Fintype (((mergeDelGraph G B₀ x y).induce S_F).neighborSet v),
      @SimpleGraph.degree S_F ((mergeDelGraph G B₀ x y).induce S_F) v f₁ =
        @SimpleGraph.degree S_F ((mergeDelGraph G B₀ x y).induce S_F) v f₂ :=
    fun f₁ f₂ ↦ by congr 1; exact Subsingleton.elim _ _
  let F := (mergeDelGraph G B₀ x y).induce S_F
  let N_F : Finset V := (F.neighborFinset v).image fun w ↦ w.val.val
  have hN_F_card : N_F.card = F.degree v := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ Subtype.ext (Subtype.ext hab)),
      card_neighborFinset_eq_degree]
  have hN_F_sub_K : N_F ⊆ K := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩
    exact Finset.mem_image.mpr ⟨w.val, Set.mem_toFinset.mpr w.property, rfl⟩
  let φ : V → V := fun u ↦ if u = x then (if G.Adj v.val.val x then x else y) else u
  have hφ_mem : ∀ u ∈ N_F, φ u ∈ G.neighborFinset v.val.val ∩ (K ∪ {y}) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    have hadj : (mergeDelGraph G B₀ x y).Adj v.val w.val :=
      (mem_neighborFinset F v w).mp hw
    have hwK : w.val.val ∈ K := Finset.mem_image.mpr ⟨w.val, Set.mem_toFinset.mpr w.property, rfl⟩
    rcases mergeDelGraph_adj.mp hadj with ⟨_, hwx, hvw⟩ | ⟨hvx', _, _⟩ | ⟨_, hwx, hvw⟩
    · simp only [φ, hwx, ↓reduceIte]
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v.val.val w.val.val).mpr hvw,
        Finset.mem_union_left _ hwK⟩
    · exact False.elim (hvx hvx')
    · simp only [φ, hwx, ↓reduceIte]
      by_cases hadjx : G.Adj v.val.val x
      · simp only [hadjx, ↓reduceIte]
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v.val.val x).mpr hadjx,
          Finset.mem_union_left _ (hwx ▸ hwK)⟩
      · simp only [hadjx, ↓reduceIte]
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v.val.val y).mpr (hvw.resolve_left hadjx),
          Finset.mem_union_right _ (Finset.mem_singleton_self y)⟩
  have hφ_inj : Set.InjOn φ (N_F : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁K := hN_F_sub_K hu₁
    have hu₂K := hN_F_sub_K hu₂
    rcases Finset.mem_image.mp hu₁K with ⟨w₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂K with ⟨w₂, _, rfl⟩
    by_cases h1 : w₁.val = x <;> by_cases h2 : w₂.val = x
    · exact h1.trans h2.symm
    · simp only [φ, h1, h2, ↓reduceIte] at heq
      split_ifs at heq with hadjx
      · exact False.elim (h2 heq.symm)
      · exact False.elim (w₂.property.2 heq.symm)
    · simp only [φ, h1, h2, ↓reduceIte] at heq
      split_ifs at heq with hadjx
      · exact False.elim (h1 heq)
      · exact False.elim (w₁.property.2 heq)
    · simp only [φ, h1, h2, ↓reduceIte] at heq
      exact heq
  have hle_inter : F.degree v ≤ (G.neighborFinset v.val.val ∩ (K ∪ {y})).card := by
    rw [← hN_F_card]
    exact Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
  have hle_deg : F.degree v ≤ G.degree v.val.val :=
    hle_inter.trans ((Finset.card_le_card Finset.inter_subset_left).trans
      (card_neighborFinset_eq_degree G v.val.val).le)
  have hle_deg' : ((mergeDelGraph G B₀ x y).induce S_F).degree v ≤ G.degree v.val.val := by
    have hFd : ((mergeDelGraph G B₀ x y).induce S_F).degree v = F.degree v := hF_congr _ _
    rw [hFd]
    exact hle_deg
  refine ⟨hle_deg', fun hB₀ ↦ ?_⟩
  have hdisj : Disjoint (G.neighborFinset v.val.val ∩ (K ∪ {y})) B₀ := by
    rw [Finset.disjoint_left]
    intro u hu huB
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hu).2 with huK | huy
    · rcases Finset.mem_image.mp huK with ⟨w, _, rfl⟩
      exact w.property.1 huB
    · exact hyB (Finset.mem_singleton.mp huy ▸ huB)
  have hB₀_sub : B₀ ⊆ G.neighborFinset v.val.val := fun b hb ↦
    (mem_neighborFinset G v.val.val b).mpr (hB₀ b hb)
  have hunion : (G.neighborFinset v.val.val ∩ (K ∪ {y})) ∪ B₀ ⊆ G.neighborFinset v.val.val :=
    Finset.union_subset Finset.inter_subset_left hB₀_sub
  have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le
    ((Finset.card_le_card hunion).trans (card_neighborFinset_eq_degree G v.val.val).le)
  have hFd : ((mergeDelGraph G B₀ x y).induce S_F).degree v = F.degree v := hF_congr _ _
  rw [hFd]
  omega

end SimpleGraph
