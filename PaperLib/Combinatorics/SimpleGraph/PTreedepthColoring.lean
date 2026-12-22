module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth

import PaperLib.Combinatorics.SimpleGraph.TreeOrder

/-!
# $p$-Treedepth Colorings, Bounded Expansion, and Fact 3.2

This module defines $p$-treedepth colorings (`SimpleGraph.IsPTreedepthColoring`,
`SimpleGraph.AdmitsPTreedepthColoring`) on finite simple graphs using canonical
`SimpleGraph.HasTreedepthLe`, defines graph classes of bounded treedepth
(`SimpleGraph.IsTreedepthAtMostClass`, `SimpleGraph.IsBoundedTreedepthClass`), bounded expansion
(`SimpleGraph.IsBoundedExpansionClass`), and bounded degeneracy
(`SimpleGraph.IsBoundedDegeneracyClass`), proves that bounded treedepth implies bounded expansion
and Fact 3.2 of Nešetřil and Ossona de Mendez (*Sparsity*: $2$-treedepth colorings with $m$ colors
yield $2m^2$-degeneracy), and provides concrete witnesses on `pathGraph 4` and treedepth-bounded
classes.

## Main declarations

- `SimpleGraph.IsPTreedepthColoring`, `SimpleGraph.AdmitsPTreedepthColoring`,
  `SimpleGraph.admitsPTreedepthColoring_of_hasTreedepthLe`,
  `SimpleGraph.AdmitsPTreedepthColoring.card_edgeFinset_le_of_two`,
  `SimpleGraph.AdmitsPTreedepthColoring.isSubgraphDegenerate_of_two`
- `SimpleGraph.IsTreedepthAtMostClass`, `SimpleGraph.IsBoundedTreedepthClass`,
  `SimpleGraph.IsBoundedExpansionClass`, `SimpleGraph.IsBoundedDegeneracyClass`,
  `SimpleGraph.IsBoundedTreedepthClass.isBoundedExpansionClass`,
  `SimpleGraph.IsBoundedExpansionClass.isBoundedDegeneracyClass`
- `SimpleGraph.treedepth_pathGraph_four`, `SimpleGraph.isBoundedTreedepthClass_hasTreedepthLe`

## References

* Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, Alexandre Vigny,
  *Testing H-freeness on sparse graphs, the case of bounded expansion*, arXiv:2511.10230 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### $p$-Treedepth Colorings -/

section Colorings

variable {V W : Type*}

/-- A vertex coloring `c : V → α` of a finite graph `G` is a *$p$-treedepth coloring* if for
every finset `S` of at most `p` colors, the induced subgraph on `{v : V | c v ∈ S}` has treedepth
at most `S.card`. -/
def IsPTreedepthColoring [Finite V] (G : SimpleGraph V) (p : ℕ) {α : Type*} (c : V → α) : Prop :=
  ∀ S : Finset α, S.card ≤ p → HasTreedepthLe (G.induce {v : V | c v ∈ S}) S.card

/-- Definitional expansion of `SimpleGraph.IsPTreedepthColoring`. -/
theorem isPTreedepthColoring_def [Finite V] (G : SimpleGraph V) (p : ℕ) {α : Type*} (c : V → α) :
    IsPTreedepthColoring G p c =
      ∀ S : Finset α, S.card ≤ p → HasTreedepthLe (G.induce {v : V | c v ∈ S}) S.card := by rfl

/-- Logical characterization of `SimpleGraph.IsPTreedepthColoring`. -/
@[simp, grind =]
theorem isPTreedepthColoring_iff [Finite V] {G : SimpleGraph V} {p : ℕ} {α : Type*} {c : V → α} :
    IsPTreedepthColoring G p c ↔
      ∀ S : Finset α, S.card ≤ p → HasTreedepthLe (G.induce {v : V | c v ∈ S}) S.card := Iff.rfl

/-- Passing to a spanning subgraph preserves `IsPTreedepthColoring`. -/
theorem IsPTreedepthColoring.mono_graph [Finite V] {G' G : SimpleGraph V} {p : ℕ} {α : Type*}
    {c : V → α} (hle : G' ≤ G) (hc : IsPTreedepthColoring G p c) :
    IsPTreedepthColoring G' p c :=
  fun S hS ↦ HasTreedepthLe.anti (fun _ _ hadj ↦ hle hadj) (hc S hS)

/-- `IsPTreedepthColoring` is antitone in the parameter `p`. -/
theorem IsPTreedepthColoring.mono_p [Finite V] {G : SimpleGraph V} {p₁ p₂ : ℕ} {α : Type*}
    {c : V → α} (hp : p₁ ≤ p₂) (hc : IsPTreedepthColoring G p₂ c) :
    IsPTreedepthColoring G p₁ c :=
  fun S hS ↦ hc S (hS.trans hp)

/-- Post-composing a `$p$-treedepth coloring` with an injective color map preserves
`IsPTreedepthColoring`. -/
theorem IsPTreedepthColoring.comp_embedding [Finite V] {G : SimpleGraph V} {p : ℕ}
    {α β : Type*} {c : V → α} (f : α ↪ β) (hc : IsPTreedepthColoring G p c) :
    IsPTreedepthColoring G p (f ∘ c) := by
  classical
  intro S hS
  let S' : Finset α := S.preimage f f.injective.injOn
  have hcard : S'.card ≤ S.card :=
    Finset.card_le_card_of_injOn f (fun _ ha ↦ Finset.mem_preimage.mp ha)
      (fun _ _ _ _ h ↦ f.injective h)
  let e : {v : V | (f ∘ c) v ∈ S} ↪ {v : V | c v ∈ S'} :=
    ⟨fun v ↦ ⟨v.val, Finset.mem_preimage.mpr v.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {v : V | c v ∈ S'} → V) h)⟩
  have hcomap : G.induce {v : V | (f ∘ c) v ∈ S} = (G.induce {v : V | c v ∈ S'}).comap e := rfl
  rw [hcomap]
  exact ((hc S' (hcard.trans hS)).comap e).mono hcard

/-- Pulling back a `$p$-treedepth coloring` along an injective homomorphism `f : H →g G` yields a
`$p$-treedepth coloring` of `H`. -/
theorem IsPTreedepthColoring.of_hom_injective [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {p : ℕ} {α : Type*} {c : V → α} (f : H →g G)
    (hf : Function.Injective f) (hc : IsPTreedepthColoring G p c) :
    IsPTreedepthColoring H p (c ∘ f) := by
  intro S hS
  let f' : (H.induce {w : W | (c ∘ f) w ∈ S}) →g (G.induce {v : V | c v ∈ S}) :=
    ⟨fun w ↦ ⟨f w.val, w.property⟩, fun hadj ↦ f.map_adj hadj⟩
  have hf' : Function.Injective f' := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  exact (hc S hS).of_hom_injective f' hf'

/-- Pulling back a `$p$-treedepth coloring` along a vertex embedding `f : W ↪ V` yields a
`$p$-treedepth coloring` of `G.comap f`. -/
theorem IsPTreedepthColoring.comap [Finite V] [Finite W] {G : SimpleGraph V} {p : ℕ} {α : Type*}
    {c : V → α} (f : W ↪ V) (hc : IsPTreedepthColoring G p c) :
    IsPTreedepthColoring (G.comap f) p (c ∘ f) :=
  hc.of_hom_injective ⟨f, fun hadj ↦ hadj⟩ f.injective

/-- Passing to an induced subgraph preserves `IsPTreedepthColoring`. -/
theorem IsPTreedepthColoring.induce [Finite V] {G : SimpleGraph V} {p : ℕ} {α : Type*} {c : V → α}
    (s : Set V) (hc : IsPTreedepthColoring G p c) :
    IsPTreedepthColoring (G.induce s) p (fun v : s ↦ c v.val) :=
  hc.comap (Function.Embedding.subtype (· ∈ s))

/-- A finite graph `G` *admits a $p$-treedepth coloring with at most `m` colors* if there exists a
`$p$-treedepth coloring` `c : V → Fin m`. -/
def AdmitsPTreedepthColoring [Finite V] (G : SimpleGraph V) (p m : ℕ) : Prop :=
  ∃ c : V → Fin m, IsPTreedepthColoring G p c

/-- Definitional expansion of `SimpleGraph.AdmitsPTreedepthColoring`. -/
theorem admitsPTreedepthColoring_def [Finite V] (G : SimpleGraph V) (p m : ℕ) :
    AdmitsPTreedepthColoring G p m = ∃ c : V → Fin m, IsPTreedepthColoring G p c := by rfl

/-- Logical characterization of `SimpleGraph.AdmitsPTreedepthColoring`. -/
@[simp, grind =]
theorem admitsPTreedepthColoring_iff [Finite V] {G : SimpleGraph V} {p m : ℕ} :
    AdmitsPTreedepthColoring G p m ↔ ∃ c : V → Fin m, IsPTreedepthColoring G p c := Iff.rfl

/-- Passing to a spanning subgraph preserves `AdmitsPTreedepthColoring`. -/
theorem AdmitsPTreedepthColoring.mono_graph [Finite V] {G' G : SimpleGraph V} {p m : ℕ}
    (hle : G' ≤ G) (h : AdmitsPTreedepthColoring G p m) : AdmitsPTreedepthColoring G' p m :=
  let ⟨c, hc⟩ := h; ⟨c, hc.mono_graph hle⟩

/-- `AdmitsPTreedepthColoring` is monotone in the number of colors `m`. -/
theorem AdmitsPTreedepthColoring.mono_colors [Finite V] {G : SimpleGraph V} {p m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : AdmitsPTreedepthColoring G p m₁) : AdmitsPTreedepthColoring G p m₂ :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hm ∘ c, hc.comp_embedding (Fin.castLEEmb hm)⟩

/-- `AdmitsPTreedepthColoring` is antitone in the parameter `p`. -/
theorem AdmitsPTreedepthColoring.mono_p [Finite V] {G : SimpleGraph V} {p₁ p₂ m : ℕ}
    (hp : p₁ ≤ p₂) (h : AdmitsPTreedepthColoring G p₂ m) : AdmitsPTreedepthColoring G p₁ m :=
  let ⟨c, hc⟩ := h; ⟨c, hc.mono_p hp⟩

/-- Pulling back along any injective graph homomorphism preserves `AdmitsPTreedepthColoring`. -/
theorem AdmitsPTreedepthColoring.of_hom_injective [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {p m : ℕ} (f : H →g G) (hf : Function.Injective f)
    (h : AdmitsPTreedepthColoring G p m) : AdmitsPTreedepthColoring H p m :=
  let ⟨c, hc⟩ := h; ⟨c ∘ f, hc.of_hom_injective f hf⟩

/-- Pulling back along an embedding `f : W ↪ V` preserves `AdmitsPTreedepthColoring`. -/
theorem AdmitsPTreedepthColoring.comap [Finite V] [Finite W] {G : SimpleGraph V} {p m : ℕ}
    (f : W ↪ V) (h : AdmitsPTreedepthColoring G p m) : AdmitsPTreedepthColoring (G.comap f) p m :=
  let ⟨c, hc⟩ := h; ⟨c ∘ f, hc.comap f⟩

/-- Passing to an induced subgraph preserves `AdmitsPTreedepthColoring`. -/
theorem AdmitsPTreedepthColoring.induce [Finite V] {G : SimpleGraph V} {p m : ℕ}
    (s : Set V) (h : AdmitsPTreedepthColoring G p m) :
    AdmitsPTreedepthColoring (G.induce s) p m :=
  let ⟨c, hc⟩ := h; ⟨fun v : s ↦ c v.val, hc.induce s⟩

/-- Graph isomorphisms preserve `AdmitsPTreedepthColoring`. -/
theorem Iso.admitsPTreedepthColoring_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {p m : ℕ} :
    AdmitsPTreedepthColoring G p m ↔ AdmitsPTreedepthColoring H p m :=
  ⟨fun h ↦ h.of_hom_injective e.symm.toHom e.symm.injective,
    fun h ↦ h.of_hom_injective e.toHom e.injective⟩

/-- Every finite graph of treedepth at most `d` admits a `$p$-treedepth coloring` using `d` colors
for every `p : ℕ` (by coloring each vertex `v` by its number of strict ancestors `≤ d - 1`). -/
theorem admitsPTreedepthColoring_of_hasTreedepthLe [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasTreedepthLe G d) (p : ℕ) : AdmitsPTreedepthColoring G p d := by
  classical
  rcases hasTreedepthLe_iff_exists_treeOrder.mp h with ⟨T, hT, hanc⟩
  let c : V → Fin d := fun v ↦ by
    have hlt : (T.strictAncestors v).ncard < d := by
      have hcard_eq : (T.strictAncestors v).ncard + 1 = (T.closedAncestors v).ncard := by
        rw [T.closedAncestors_eq_insert_strictAncestors v,
          Set.ncard_insert_of_notMem (T.not_mem_strictAncestors_self v)
            ((hanc v).1.subset fun _ hx ↦
              TreeOrder.mem_closedAncestors.mpr (TreeOrder.mem_strictAncestors.mp hx).1)]
      have hle := (hanc v).2
      omega
    exact ⟨(T.strictAncestors v).ncard, hlt⟩
  refine ⟨c, fun S _ ↦ ?_⟩
  let emb : {v : V | c v ∈ S} ↪ V := Function.Embedding.subtype _
  let T' : TreeOrder {v : V | c v ∈ S} := T.comap emb
  refine hasTreedepthLe_iff_exists_treeOrder.mpr ⟨T', hT.induce {v : V | c v ∈ S}, fun w ↦ ?_⟩
  have hfinW : (T'.closedAncestors w).Finite :=
    (T.closedAncestors_comap_finite_and_ncard_le emb w (hanc w.val).1).1
  have hmaps : Set.MapsTo (fun u : {v : V | c v ∈ S} ↦ c u.val)
      (T'.closedAncestors w) (S : Set (Fin d)) :=
    fun u _ ↦ u.property
  have hinj : Set.InjOn (fun u : {v : V | c v ∈ S} ↦ c u.val) (T'.closedAncestors w) := by
    intro u₁ hu₁ u₂ hu₂ hceq
    have hle₁ : T.le u₁.val w.val :=
      (T.comap_le emb).mp (TreeOrder.mem_closedAncestors.mp hu₁)
    have hle₂ : T.le u₂.val w.val :=
      (T.comap_le emb).mp (TreeOrder.mem_closedAncestors.mp hu₂)
    have hnc : (T.strictAncestors u₁.val).ncard = (T.strictAncestors u₂.val).ncard :=
      congrArg Fin.val hceq
    rcases T.le_total_of_le hle₁ hle₂ with h12 | h21
    · by_cases heq : u₁.val = u₂.val
      · exact Subtype.ext heq
      · have hlt : (T.strictAncestors u₁.val).ncard < (T.strictAncestors u₂.val).ncard :=
          Set.ncard_lt_ncard (T.strictAncestors_ssubset_of_lt h12 heq)
            ((hanc u₂.val).1.subset fun _ hx ↦
              TreeOrder.mem_closedAncestors.mpr (TreeOrder.mem_strictAncestors.mp hx).1)
        omega
    · by_cases heq : u₂.val = u₁.val
      · exact Subtype.ext heq.symm
      · have hlt : (T.strictAncestors u₂.val).ncard < (T.strictAncestors u₁.val).ncard :=
          Set.ncard_lt_ncard (T.strictAncestors_ssubset_of_lt h21 heq)
            ((hanc u₁.val).1.subset fun _ hx ↦
              TreeOrder.mem_closedAncestors.mpr (TreeOrder.mem_strictAncestors.mp hx).1)
        omega
  refine ⟨hfinW, ?_⟩
  calc (T'.closedAncestors w).ncard
      ≤ (S : Set (Fin d)).ncard :=
        Set.ncard_le_ncard_of_injOn (fun u ↦ c u.val) hmaps hinj (Set.toFinite _)
    _ = S.card := Set.ncard_coe_finset S

/-- Dot-notation alias for `admitsPTreedepthColoring_of_hasTreedepthLe`. -/
theorem HasTreedepthLe.admitsPTreedepthColoring [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasTreedepthLe G d) (p : ℕ) : AdmitsPTreedepthColoring G p d :=
  admitsPTreedepthColoring_of_hasTreedepthLe h p

/-- Edge bound for finite graphs admitting a `2`-treedepth coloring with `m` colors: every edge
lies in the `1`-degenerate subgraph induced by its endpoints' color pair `(i, j)`, so
`#G.edgeFinset ≤ m ^ 2 * Fintype.card V`. -/
theorem AdmitsPTreedepthColoring.card_edgeFinset_le_of_two [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {m : ℕ} (h : AdmitsPTreedepthColoring G 2 m) :
    #G.edgeFinset ≤ m ^ 2 * Fintype.card V := by
  classical
  rcases h with ⟨c, hc⟩
  let P : Fin m × Fin m → Finset (Fin m) := fun p ↦ {p.1, p.2}
  let E : Fin m × Fin m → Finset (Sym2 V) := fun p ↦
    (G.induce {v : V | c v ∈ P p}).edgeFinset.image
      (Sym2.map (Subtype.val : {v : V | c v ∈ P p} → V))
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion E := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | mk u v =>
      rw [mem_edgeSet] at he
      rw [Finset.mem_biUnion]
      refine ⟨(c u, c v), Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
      have hu : u ∈ {x : V | c x ∈ P (c u, c v)} := by simp [P]
      have hv : v ∈ {x : V | c x ∈ P (c u, c v)} := by simp [P]
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr he, rfl⟩
  have hE_le : ∀ p : Fin m × Fin m, #(E p) ≤ Fintype.card V := by
    intro p
    have hp_card : (P p).card ≤ 2 := Finset.card_le_two
    have htd : HasTreedepthLe (G.induce {v : V | c v ∈ P p}) 2 :=
      (hc (P p) hp_card).mono hp_card
    calc #(E p)
        ≤ #(G.induce {v : V | c v ∈ P p}).edgeFinset := Finset.card_image_le
      _ ≤ (2 - 1) * Fintype.card {v : V | c v ∈ P p} := htd.card_edgeFinset_le_sub_one_mul
      _ = Fintype.card {v : V | c v ∈ P p} := one_mul _
      _ ≤ Fintype.card V := Fintype.card_subtype_le (fun v ↦ c v ∈ P p)
  calc #G.edgeFinset
      ≤ #(Finset.univ.biUnion E) := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin m × Fin m, #(E p) := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m × Fin m, Fintype.card V := Finset.sum_le_sum fun p _ ↦ hE_le p
    _ = m ^ 2 * Fintype.card V := by simp [Fintype.card_prod, Fintype.card_fin, sq]

/-- **Fact 3.2 of Nešetřil and Ossona de Mendez**: any finite graph admitting a `2`-treedepth
coloring with `m` colors is `(2 * m ^ 2)`-subgraph-degenerate. -/
theorem AdmitsPTreedepthColoring.isSubgraphDegenerate_of_two [Finite V] {G : SimpleGraph V}
    {m : ℕ} (h : AdmitsPTreedepthColoring G 2 m) : G.IsSubgraphDegenerate (2 * m ^ 2) := by
  classical
  intro S hSfin hSne
  have _ : Fintype S := hSfin.fintype
  have _ : Nonempty S := hSne.to_subtype
  let G' := G.induce S
  have hG' : AdmitsPTreedepthColoring G' 2 m := h.induce S
  have hedges : #G'.edgeFinset ≤ m ^ 2 * Fintype.card S := hG'.card_edgeFinset_le_of_two
  have hex : ∃ v : S, G'.degree v ≤ 2 * m ^ 2 := by
    by_contra! hdeg
    have hsum_gt : ∑ _ : S, (2 * m ^ 2 + 1) ≤ ∑ v : S, G'.degree v :=
      Finset.sum_le_sum fun v _ ↦ hdeg v
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      G'.sum_degrees_eq_twice_card_edges] at hsum_gt
    have hpos : 0 < Fintype.card S := Fintype.card_pos
    have h1 : Fintype.card S * (2 * m ^ 2) + Fintype.card S ≤
        Fintype.card S * (2 * m ^ 2) := by
      calc Fintype.card S * (2 * m ^ 2) + Fintype.card S
          = Fintype.card S * (2 * m ^ 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 * #G'.edgeFinset := hsum_gt
        _ ≤ 2 * (m ^ 2 * Fintype.card S) := Nat.mul_le_mul_left 2 hedges
        _ = Fintype.card S * (2 * m ^ 2) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 * m ^ 2)]
    omega
  obtain ⟨v, hvdeg⟩ := hex
  refine ⟨v.val, v.property, ?_⟩
  have himg : Subtype.val '' G'.neighborSet v = {w ∈ S | G.Adj v.val w} := by
    ext w
    exact ⟨fun ⟨⟨_, hw⟩, hadj, rfl⟩ ↦ ⟨hw, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, ncard_neighborSet]
  exact hvdeg

end Colorings

/-! ### Graph Classes of Bounded Treedepth, Expansion, and Degeneracy -/

section GraphClasses

universe u

/-- A graph class `𝒞` has *treedepth at most `d`* if every finite graph in `𝒞` has treedepth at
most `d`. -/
def IsTreedepthAtMostClass (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) (d : ℕ) : Prop :=
  ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → HasTreedepthLe G d

/-- Definitional expansion of `SimpleGraph.IsTreedepthAtMostClass`. -/
theorem isTreedepthAtMostClass_def (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) (d : ℕ) :
    IsTreedepthAtMostClass 𝒞 d =
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → HasTreedepthLe G d := by rfl

/-- Logical characterization of `SimpleGraph.IsTreedepthAtMostClass`. -/
@[simp, grind =]
theorem isTreedepthAtMostClass_iff {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {d : ℕ} :
    IsTreedepthAtMostClass 𝒞 d ↔
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → HasTreedepthLe G d := Iff.rfl

/-- Characterization of `SimpleGraph.IsTreedepthAtMostClass` in terms of `SimpleGraph.treedepth`. -/
theorem isTreedepthAtMostClass_iff_treedepth_le
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {d : ℕ} :
    IsTreedepthAtMostClass 𝒞 d ↔
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → treedepth G ≤ d :=
  ⟨fun h _ _ G hG ↦ treedepth_le_iff.mpr (h G hG), fun h _ _ G hG ↦ treedepth_le_iff.mp (h G hG)⟩

/-- A graph class `𝒞` has *bounded treedepth* if there exists `d : ℕ` such that every finite
graph in `𝒞` has treedepth at most `d`. -/
def IsBoundedTreedepthClass (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ d : ℕ, IsTreedepthAtMostClass 𝒞 d

/-- Definitional expansion of `SimpleGraph.IsBoundedTreedepthClass`. -/
theorem isBoundedTreedepthClass_def (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    IsBoundedTreedepthClass 𝒞 = ∃ d : ℕ, IsTreedepthAtMostClass 𝒞 d := by rfl

/-- Logical characterization of `SimpleGraph.IsBoundedTreedepthClass`. -/
@[simp, grind =]
theorem isBoundedTreedepthClass_iff {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    IsBoundedTreedepthClass 𝒞 ↔ ∃ d : ℕ, IsTreedepthAtMostClass 𝒞 d := Iff.rfl

/-- A graph class `𝒞` has *bounded expansion* if there exists a function `f : ℕ → ℕ` such that
every finite graph `G ∈ 𝒞` and every `p : ℕ` admit a `$p$-treedepth coloring` using at most
`f p` colors (Nešetřil–Ossona de Mendez). -/
def IsBoundedExpansionClass (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V) (p : ℕ),
    𝒞 G → AdmitsPTreedepthColoring G p (f p)

/-- Definitional expansion of `SimpleGraph.IsBoundedExpansionClass`. -/
theorem isBoundedExpansionClass_def (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    IsBoundedExpansionClass 𝒞 =
      ∃ f : ℕ → ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V) (p : ℕ),
        𝒞 G → AdmitsPTreedepthColoring G p (f p) := by rfl

/-- Logical characterization of `SimpleGraph.IsBoundedExpansionClass`. -/
@[simp, grind =]
theorem isBoundedExpansionClass_iff {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    IsBoundedExpansionClass 𝒞 ↔
      ∃ f : ℕ → ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V) (p : ℕ),
        𝒞 G → AdmitsPTreedepthColoring G p (f p) := Iff.rfl

/-- A graph class `𝒞` has *bounded degeneracy* if there exists `d : ℕ` such that every finite
graph in `𝒞` is `d`-subgraph-degenerate. -/
def IsBoundedDegeneracyClass (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ d : ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → G.IsSubgraphDegenerate d

/-- Definitional expansion of `SimpleGraph.IsBoundedDegeneracyClass`. -/
theorem isBoundedDegeneracyClass_def (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    IsBoundedDegeneracyClass 𝒞 =
      ∃ d : ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → G.IsSubgraphDegenerate d := by
  rfl

/-- Logical characterization of `SimpleGraph.IsBoundedDegeneracyClass`. -/
@[simp, grind =]
theorem isBoundedDegeneracyClass_iff {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    IsBoundedDegeneracyClass 𝒞 ↔
      ∃ d : ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V), 𝒞 G → G.IsSubgraphDegenerate d :=
  Iff.rfl

/-- Every class of graphs of bounded treedepth has bounded expansion. -/
theorem IsBoundedTreedepthClass.isBoundedExpansionClass
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h : IsBoundedTreedepthClass 𝒞) :
    IsBoundedExpansionClass 𝒞 :=
  let ⟨d, hd⟩ := h
  ⟨fun _ ↦ d, fun _ _ G p hG ↦ (hd G hG).admitsPTreedepthColoring p⟩

/-- **Fact 3.2 of Nešetřil and Ossona de Mendez**: every class of graphs of bounded expansion has
bounded degeneracy. -/
theorem IsBoundedExpansionClass.isBoundedDegeneracyClass
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h : IsBoundedExpansionClass 𝒞) :
    IsBoundedDegeneracyClass 𝒞 :=
  let ⟨f, hf⟩ := h
  ⟨2 * (f 2) ^ 2, fun _ _ G hG ↦ (hf G 2 hG).isSubgraphDegenerate_of_two⟩

end GraphClasses

/-! ### Concrete Witnesses -/

section Witnesses

/-- The `4`-vertex path graph `pathGraph 4` has treedepth `3`. -/
theorem treedepth_pathGraph_four : treedepth (pathGraph 4) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [treedepth_le_iff, hasTreedepthLe_iff_exists_treeOrder_depth_le]
    let T : TreeOrder (Fin 4) :=
      { le := fun u v ↦ u = v ∨ u = 1 ∨ (u = 2 ∧ v = 3)
        lt := fun u v ↦ (u = v ∨ u = 1 ∨ (u = 2 ∧ v = 3)) ∧
          ¬(v = u ∨ v = 1 ∨ (v = 2 ∧ u = 3))
        le_refl := fun _ ↦ Or.inl rfl
        le_trans := by decide
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
        le_antisymm := by decide
        le_total_of_le := by decide }
    refine ⟨T, ?_, ?_⟩
    · refine isTreeEmbedding_iff.mpr fun u v hadj ↦ ?_
      rw [pathGraph_adj] at hadj
      change (u = v ∨ u = 1 ∨ (u = 2 ∧ v = 3)) ∨ (v = u ∨ v = 1 ∨ (v = 2 ∧ u = 3))
      fin_cases u <;> fin_cases v <;> revert hadj <;> decide
    · rw [TreeOrder.depth_def]
      refine Finset.sup_le fun v _ ↦ ?_
      have hsub : T.ancestors v ⊆ ({1, 2} : Finset (Fin 4)) := by
        intro u hu
        rw [TreeOrder.mem_ancestors] at hu
        change (u = v ∨ u = 1 ∨ (u = 2 ∧ v = 3)) ∧ u ≠ v at hu
        fin_cases u <;> fin_cases v <;> revert hu <;> decide
      have hcard : T.level v ≤ 2 := by
        rw [TreeOrder.level_def]
        exact (Finset.card_le_card hsub).trans (by decide)
      omega
  · by_contra hlt
    have hlt' : treedepth (pathGraph 4) ≤ 2 := by omega
    obtain ⟨T, hT, hdepth⟩ :=
      hasTreedepthLe_iff_exists_treeOrder_depth_le.mp (treedepth_le_iff.mp hlt')
    have hlev_le : ∀ v : Fin 4, T.level v ≤ 1 := fun v ↦ by
      have h := (T.level_lt_depth v).trans_le hdepth
      omega
    have hadj_levels : ∀ {u v : Fin 4}, (pathGraph 4).Adj u v →
        (T.le u v ∧ T.level u = 0 ∧ T.level v = 1) ∨
        (T.le v u ∧ T.level v = 0 ∧ T.level u = 1) := by
      intro u v hadj
      have hlu := hlev_le u
      have hlv := hlev_le v
      rcases isTreeEmbedding_iff.mp hT hadj with huv | hvu
      · have hlt := T.level_lt_of_lt huv hadj.ne
        exact Or.inl ⟨huv, by omega, by omega⟩
      · have hlt := T.level_lt_of_lt hvu hadj.ne.symm
        exact Or.inr ⟨hvu, by omega, by omega⟩
    have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    rcases hadj_levels h01 with ⟨h01le, hl0, hl1⟩ | ⟨_, hl1, _⟩
    · rcases hadj_levels h12 with ⟨_, hl1', _⟩ | ⟨h21le, hl2, _⟩
      · exact absurd (hl1.symm.trans hl1') (by decide)
      · have h02 : (0 : Fin 4) = 2 :=
          T.eq_of_le_of_le_of_level_eq h01le h21le (hl0.trans hl2.symm)
        exact absurd h02 (by decide)
    · rcases hadj_levels h12 with ⟨h12le, hl1', hl2⟩ | ⟨_, _, hl1'⟩
      · rcases hadj_levels h23 with ⟨_, hl2', _⟩ | ⟨h32le, hl3, _⟩
        · exact absurd (hl2.symm.trans hl2') (by decide)
        · have h13 : (1 : Fin 4) = 3 :=
            T.eq_of_le_of_le_of_level_eq h12le h32le (hl1'.trans hl3.symm)
          exact absurd h13 (by decide)
      · exact absurd (hl1.symm.trans hl1') (by decide)

section BoundedClassesWitness

universe u

/-- For any `d : ℕ`, the class of finite graphs of treedepth at most `d` has bounded treedepth,
bounded expansion, and bounded degeneracy (`d`). -/
theorem isBoundedTreedepthClass_hasTreedepthLe (d : ℕ) :
    IsBoundedTreedepthClass (fun ⦃V : Type u⦄ (G : SimpleGraph V) ↦
      ∃ _ : Finite V, G.HasTreedepthLe d) ∧
    IsBoundedExpansionClass (fun ⦃V : Type u⦄ (G : SimpleGraph V) ↦
      ∃ _ : Finite V, G.HasTreedepthLe d) ∧
    IsBoundedDegeneracyClass (fun ⦃V : Type u⦄ (G : SimpleGraph V) ↦
      ∃ _ : Finite V, G.HasTreedepthLe d) := by
  have hbt : IsBoundedTreedepthClass
      (fun ⦃V : Type u⦄ (G : SimpleGraph V) ↦ ∃ _ : Finite V, G.HasTreedepthLe d) :=
    ⟨d, fun _ _ _ ⟨_, hG⟩ ↦ hG⟩
  exact ⟨hbt, hbt.isBoundedExpansionClass, hbt.isBoundedExpansionClass.isBoundedDegeneracyClass⟩

end BoundedClassesWitness

end Witnesses

end SimpleGraph
