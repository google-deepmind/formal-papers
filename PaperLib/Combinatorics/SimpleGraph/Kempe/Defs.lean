module

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

/-!
# Kempe Components, Kempe Swaps, and List-Valid Kempe Equivalence

Foundational definitions and API for Kempe chains and Kempe-equivalent list colorings on
`SimpleGraph V`:
- **List colorings (`Coloring.RespectsList`)**: proper colorings `c : G.Coloring α` satisfying
  `c v ∈ L v` for all `v : V`, bridging to `HasListColoring`, `Coloring.induce`, graph
  isomorphisms, and color embeddings (`Coloring.RespectsList.exists_eq_recolorOfEmbedding`).
- **Kempe components and swaps (`Coloring.kempeComponent`, `Coloring.kempeSwap`)**: bicolored
  connected components in `G.induce {x | c x = a ∨ c x = b}` and swaps interchanging `a` and `b`
  on `c.kempeComponent a b v`, with involutivity, `Coloring.recolorVertex` specialization, and
  isomorphism/embedding congruence.
- **List-valid Kempe equivalence (`IsListValidKempeSwap`, `IsVersatileAt`, `ListKempeStep`,
  `ListKempeEquiv`, `Coloring.swapColors`)**: `L`-valid steps, versatility, reflexive-transitive
  equivalence, embedding/isomorphism invariance, and `ListKempeEquiv.globalSwap` on constant lists.
- **Concrete `[Nontrivial]` witnesses**: positive and negative `Fin 2` witnesses for `IsVersatileAt`
  and `ListKempeEquiv`.

Note on naming: `SimpleGraph.IsListColoring` (`PlanarColoring`) and `SimpleGraph.kempeSwap`
(`Brooks.KempeChain`) already exist;
`Coloring.RespectsList`, `Coloring.kempeComponent`, and `Coloring.kempeSwap` avoid collisions while
enabling dot notation on `G.Coloring α`.

## Main declarations

- `SimpleGraph.Coloring.RespectsList`, `SimpleGraph.hasListColoring_iff_exists_respectsList`,
  `SimpleGraph.Coloring.RespectsList.exists_eq_recolorOfEmbedding`.
- `SimpleGraph.Coloring.kempeComponent`, `SimpleGraph.Coloring.kempeSwap`,
  `SimpleGraph.Coloring.kempeSwap_involutive`, `SimpleGraph.Coloring.kempeSwap_eq_recolorVertex`,
  `SimpleGraph.Coloring.kempeSwap_congr`, `SimpleGraph.Coloring.kempeSwap_recolorOfEmbedding`.
- `SimpleGraph.IsListValidKempeSwap`, `SimpleGraph.IsVersatileAt`, `SimpleGraph.ListKempeStep`,
  `SimpleGraph.ListKempeEquiv`, `SimpleGraph.ListKempeEquiv.map_emb_iff`,
  `SimpleGraph.ListKempeEquiv.congr`, `SimpleGraph.Coloring.swapColors`,
  `SimpleGraph.ListKempeEquiv.globalSwap`.
- Witnesses: `SimpleGraph.exists_isVersatileAt_top_fin_two`,
  `SimpleGraph.exists_not_isVersatileAt_top_fin_two`,
  `SimpleGraph.exists_ne_and_listKempeEquiv_top_fin_two`,
  `SimpleGraph.exists_ne_and_not_listKempeEquiv_top_fin_two`.

## References

* Daniel W. Cranston, Reem Mahmoud, *Kempe Equivalent List Colorings*, arXiv:2112.07439 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. List Colorings -/

section ListColorings

variable {V W α β : Type*}

/-- A proper coloring `c : G.Coloring α` *respects* `L` if `c v ∈ L v` for all `v : V`. -/
def Coloring.RespectsList {G : SimpleGraph V} (c : G.Coloring α) (L : V → Finset α) : Prop :=
  ∀ v : V, c v ∈ L v

/-- Definitional expansion of `SimpleGraph.Coloring.RespectsList`. -/
lemma Coloring.respectsList_def {G : SimpleGraph V} (c : G.Coloring α) (L : V → Finset α) :
    c.RespectsList L = ∀ v : V, c v ∈ L v := rfl

/-- Logical characterization of `SimpleGraph.Coloring.RespectsList`. -/
@[simp, grind =]
theorem Coloring.respectsList_iff {G : SimpleGraph V} {c : G.Coloring α} {L : V → Finset α} :
    c.RespectsList L ↔ ∀ v : V, c v ∈ L v := Iff.rfl

/-- `G` admits an `L`-list coloring iff some `c : G.Coloring α` satisfies `c.RespectsList L`. -/
theorem hasListColoring_iff_exists_respectsList {G : SimpleGraph V} {L : V → Finset α} :
    G.HasListColoring L ↔ ∃ c : G.Coloring α, c.RespectsList L := Iff.rfl

/-- Enlarging the color lists preserves `Coloring.RespectsList`. -/
theorem Coloring.RespectsList.mono {G : SimpleGraph V} {c : G.Coloring α}
    {L₁ L₂ : V → Finset α} (hc : c.RespectsList L₁) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    c.RespectsList L₂ := fun v ↦ hL v (hc v)

/-- Restricting an `L`-list coloring to `G.induce S` yields an `(L ∘ Subtype.val)`-list coloring. -/
theorem Coloring.RespectsList.induce {G : SimpleGraph V} {c : G.Coloring α}
    {L : V → Finset α} (hc : c.RespectsList L) (S : Set V) :
    (c.induce S).RespectsList (L ∘ Subtype.val) := fun v ↦ hc v.val

/-- Transporting an `L`-list coloring along `f : α ↪ β` yields a list coloring for `(L ·).map f`. -/
theorem Coloring.RespectsList.map_emb {G : SimpleGraph V} {c : G.Coloring α}
    {L : V → Finset α} (hc : c.RespectsList L) (f : α ↪ β) :
    (G.recolorOfEmbedding f c).RespectsList (fun v ↦ (L v).map f) :=
  fun v ↦ Finset.mem_map.mpr ⟨c v, hc v, rfl⟩

/-- Transporting an `L`-list coloring along `e : G ≃g G'` gives a list coloring for `L ∘ e.symm`. -/
theorem Coloring.RespectsList.comap_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {c : G.Coloring α} {L : V → Finset α} (hc : c.RespectsList L) :
    (c.comap e.symm.toHom).RespectsList (fun w ↦ L (e.symm w)) := fun w ↦ hc (e.symm w)

/-- Every proper coloring `d` with lists `fun v ↦ (L v).map f` along `f : α ↪ β` lifts to an
`L`-list coloring `c` satisfying `G.recolorOfEmbedding f c = d`. -/
theorem Coloring.RespectsList.exists_eq_recolorOfEmbedding {G : SimpleGraph V} (f : α ↪ β)
    {L : V → Finset α} {d : G.Coloring β} (hd : d.RespectsList (fun v ↦ (L v).map f)) :
    ∃ c : G.Coloring α, c.RespectsList L ∧ G.recolorOfEmbedding f c = d := by
  have hmem : ∀ v : V, ∃ a ∈ L v, f a = d v := fun v ↦ Finset.mem_map.mp (hd v)
  refine ⟨Coloring.mk (fun v ↦ (hmem v).choose) fun {u v} huv heq ↦ ?_,
    fun v ↦ (hmem v).choose_spec.1, ?_⟩
  · exact d.valid huv ((hmem u).choose_spec.2.symm.trans
      ((congrArg f heq).trans (hmem v).choose_spec.2))
  · ext v; exact (hmem v).choose_spec.2

end ListColorings

/-! ### 2. Kempe Components and Kempe Swaps -/

namespace Coloring

section KempeComponentsAndSwaps

variable {V W α β : Type*}

/-- The `(a, b)`-Kempe component of `c` at `v`: the connected component of `v` in the subgraph of
`G` induced by vertices colored `a` or `b` under `c` (empty when `c v ≠ a ∧ c v ≠ b`). -/
def kempeComponent {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) : Set V :=
  {u : V | ∃ (hv : c v = a ∨ c v = b) (hu : c u = a ∨ c u = b),
    (G.induce {x : V | c x = a ∨ c x = b}).Reachable ⟨v, hv⟩ ⟨u, hu⟩}

/-- Definitional expansion of `SimpleGraph.Coloring.kempeComponent`. -/
lemma kempeComponent_def {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    c.kempeComponent a b v =
      {u : V | ∃ (hv : c v = a ∨ c v = b) (hu : c u = a ∨ c u = b),
        (G.induce {x : V | c x = a ∨ c x = b}).Reachable ⟨v, hv⟩ ⟨u, hu⟩} := rfl

/-- Membership characterization for `SimpleGraph.Coloring.kempeComponent`. -/
theorem mem_kempeComponent_iff {G : SimpleGraph V} {c : G.Coloring α} {a b : α} {v u : V} :
    u ∈ c.kempeComponent a b v ↔
      ∃ (hv : c v = a ∨ c v = b) (hu : c u = a ∨ c u = b),
        (G.induce {x : V | c x = a ∨ c x = b}).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := Iff.rfl

/-- `v` belongs to its own `(a, b)`-Kempe component iff `c v = a ∨ c v = b`. -/
@[simp, grind =]
theorem mem_kempeComponent_self_iff {G : SimpleGraph V} {c : G.Coloring α} {a b : α} {v : V} :
    v ∈ c.kempeComponent a b v ↔ c v = a ∨ c v = b :=
  ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, hv, Reachable.refl _⟩⟩

/-- Every vertex in `c.kempeComponent a b v` is colored `a` or `b`. -/
theorem kempeComponent_subset_bicolor {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    c.kempeComponent a b v ⊆ {x : V | c x = a ∨ c x = b} :=
  fun _ ⟨_, hu, _⟩ ↦ hu

private lemma reachable_induce_congr {G : SimpleGraph V} {S T : Set V} (hST : S = T)
    {v u : V} (hvS : v ∈ S) (huS : u ∈ S) (hvT : v ∈ T) (huT : u ∈ T) :
    (G.induce S).Reachable ⟨v, hvS⟩ ⟨u, huS⟩ ↔ (G.induce T).Reachable ⟨v, hvT⟩ ⟨u, huT⟩ := by
  subst hST; rfl

/-- Kempe components are symmetric in the two colors `a` and `b`. -/
theorem kempeComponent_symm {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    c.kempeComponent a b v = c.kempeComponent b a v := by
  have hset : {x : V | c x = a ∨ c x = b} = {x : V | c x = b ∨ c x = a} := by ext x; exact or_comm
  ext u; simp only [mem_kempeComponent_iff]
  exact ⟨fun ⟨hv, hu, hr⟩ ↦ ⟨hv.symm, hu.symm, (reachable_induce_congr hset hv hu _ _).mp hr⟩,
    fun ⟨hv, hu, hr⟩ ↦ ⟨hv.symm, hu.symm, (reachable_induce_congr hset _ _ hv hu).mpr hr⟩⟩

/-- Any vertex `u` in `c.kempeComponent a b v` has the same Kempe component as `v`. -/
theorem kempeComponent_eq_of_mem {G : SimpleGraph V} {c : G.Coloring α} {a b : α} {v u : V}
    (hu : u ∈ c.kempeComponent a b v) :
    c.kempeComponent a b u = c.kempeComponent a b v := by
  obtain ⟨hv, hu', hreach⟩ := mem_kempeComponent_iff.mp hu
  ext w; simp only [mem_kempeComponent_iff]
  exact ⟨fun ⟨_, hw, h⟩ ↦ ⟨hv, hw, hreach.trans h⟩,
    fun ⟨_, hw, h⟩ ↦ ⟨hu', hw, hreach.symm.trans h⟩⟩

/-- When `v` has neither color `a` nor `b`, its `(a, b)`-Kempe component is empty. -/
theorem kempeComponent_eq_empty_of_notMem {G : SimpleGraph V} {c : G.Coloring α} {a b : α}
    {v : V} (ha : c v ≠ a) (hb : c v ≠ b) : c.kempeComponent a b v = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hv, _⟩; exact hv.elim ha hb

/-- Adjacent vertices colored `a` or `b` lie in the same `(a, b)`-Kempe component. -/
theorem kempeComponent_adj_mem {G : SimpleGraph V} {c : G.Coloring α} {a b : α} {v u w : V}
    (hu : u ∈ c.kempeComponent a b v) (hadj : G.Adj u w) (hw : c w = a ∨ c w = b) :
    w ∈ c.kempeComponent a b v := by
  obtain ⟨hv, _, hreach⟩ := mem_kempeComponent_iff.mp hu
  exact ⟨hv, hw, hreach.trans (Adj.reachable (by exact hadj))⟩

/-- If `c v ∈ {a, b}` and no neighbor of `v` has color `a` or `b`, then `c.kempeComponent a b v`
equals `{v}`. -/
theorem kempeComponent_eq_singleton_of_forall_adj_ne {G : SimpleGraph V} {c : G.Coloring α}
    {a b : α} {v : V} (hv : c v = a ∨ c v = b) (hadj : ∀ u : V, G.Adj v u → c u ≠ a ∧ c u ≠ b) :
    c.kempeComponent a b v = {v} := by
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ by subst hu; exact mem_kempeComponent_self_iff.mpr hv⟩
  obtain ⟨_, _, ⟨w⟩⟩ := mem_kempeComponent_iff.mp hu
  cases w with
  | nil => rfl
  | @cons _ y _ hvy _ => exact (y.property.elim (hadj y.val hvy).1 (hadj y.val hvy).2).elim

/-- Kempe components commute with graph isomorphisms `e : G ≃g G'` and embeddings `f : α ↪ β`. -/
theorem kempeComponent_map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (f : α ↪ β) (c : G.Coloring α) (a b : α) (v : V) :
    (G'.recolorOfEmbedding f (c.comap e.symm.toHom)).kempeComponent (f a) (f b) (e v) =
      e '' c.kempeComponent a b v := by
  ext w; simp only [mem_kempeComponent_iff, Set.mem_image]
  let S := {x : V | c x = a ∨ c x = b}
  let S' := {x : W | (G'.recolorOfEmbedding f (c.comap e.symm.toHom)) x = f a ∨
    (G'.recolorOfEmbedding f (c.comap e.symm.toHom)) x = f b}
  have hS : ∀ x : V, x ∈ S ↔ e x ∈ S' := fun x ↦ by
    simp [S, S', coe_recolorOfEmbedding, f.injective.eq_iff]
  have hS' : ∀ y : W, y ∈ S' ↔ e.symm y ∈ S := fun y ↦ by
    simp [S, S', coe_recolorOfEmbedding, f.injective.eq_iff]
  let φ : G.induce S →g G'.induce S' :=
    { toFun := fun x ↦ ⟨e x.val, (hS x.val).mp x.property⟩,
      map_rel' := fun h ↦ e.map_adj_iff.mpr h }
  let ψ : G'.induce S' →g G.induce S :=
    { toFun := fun y ↦ ⟨e.symm y.val, (hS' y.val).mp y.property⟩,
      map_rel' := fun h ↦ e.symm.map_adj_iff.mpr h }
  constructor
  · rintro ⟨hv', hw', ⟨p⟩⟩
    have hv : v ∈ S := by simpa [S, coe_recolorOfEmbedding, f.injective.eq_iff] using hv'
    have hw : e.symm w ∈ S := by simpa [S, coe_recolorOfEmbedding, f.injective.eq_iff] using hw'
    have h1 : ψ ⟨e v, hv'⟩ = ⟨v, hv⟩ := Subtype.ext (e.left_inv v)
    have h2 : ψ ⟨w, hw'⟩ = ⟨e.symm w, hw⟩ := rfl
    exact ⟨e.symm w, ⟨hv, hw, h1 ▸ h2 ▸ (p.map ψ).reachable⟩, e.apply_symm_apply w⟩
  · rintro ⟨u, ⟨hv, hu, ⟨p⟩⟩, rfl⟩
    exact ⟨(hS v).mp hv, (hS u).mp hu, ⟨p.map φ⟩⟩

/-- Kempe components are invariant under color embeddings `f : α ↪ β`. -/
theorem kempeComponent_recolorOfEmbedding {G : SimpleGraph V} (f : α ↪ β)
    (c : G.Coloring α) (a b : α) (v : V) :
    (G.recolorOfEmbedding f c).kempeComponent (f a) (f b) v = c.kempeComponent a b v := by
  have hc : c.comap (Iso.refl : G ≃g G).symm.toHom = c := by ext x; rfl
  have h := kempeComponent_map_iso (Iso.refl : G ≃g G) f c a b v
  rw [hc] at h; simpa using h

/-- The `(a, b)`-Kempe swap of `c` at `v`: interchanges colors `a` and `b` on
`c.kempeComponent a b v` and preserves `c` elsewhere. -/
noncomputable def kempeSwap {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    G.Coloring α := by
  classical
  refine Coloring.mk (fun u ↦ if u ∈ c.kempeComponent a b v then
    (if c u = a then b else a) else c u) fun {x y} hxy ↦ ?_
  by_cases hx : x ∈ c.kempeComponent a b v <;> by_cases hy : y ∈ c.kempeComponent a b v
  · simp only [hx, hy, ↓reduceIte]
    have hcx := c.kempeComponent_subset_bicolor a b v hx
    have hcy := c.kempeComponent_subset_bicolor a b v hy
    by_cases hxa : c x = a <;> by_cases hya : c y = a
    · exact absurd (hxa.trans hya.symm) (c.valid hxy)
    · have hyb := hcy.resolve_left hya
      simp only [hxa, hya, ↓reduceIte]
      exact fun heq ↦ c.valid hxy (hxa.trans (heq.symm.trans hyb.symm))
    · have hxb := hcx.resolve_left hxa
      simp only [hxa, hya, ↓reduceIte]
      exact fun heq ↦ c.valid hxy (hxb.trans (heq.symm.trans hya.symm))
    · exact absurd ((hcx.resolve_left hxa).trans (hcy.resolve_left hya).symm) (c.valid hxy)
  · simp only [hx, hy, ↓reduceIte]
    have hcy : ¬ (c y = a ∨ c y = b) := fun hcy ↦ hy (c.kempeComponent_adj_mem hx hxy hcy)
    split_ifs <;> intro heq <;> exact hcy (by subst heq; simp)
  · simp only [hx, hy, ↓reduceIte]
    have hcx : ¬ (c x = a ∨ c x = b) := fun hcx ↦ hx (c.kempeComponent_adj_mem hy hxy.symm hcx)
    split_ifs <;> intro heq <;> exact hcx (by subst heq; simp)
  · simp only [hx, hy, ↓reduceIte]; exact c.valid hxy

/-- Definitional expansion of `SimpleGraph.Coloring.kempeSwap`. -/
lemma kempeSwap_def {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v u : V) :
    c.kempeSwap a b v u = (by
      classical
      exact if u ∈ c.kempeComponent a b v then (if c u = a then b else a) else c u) := rfl

/-- On `u ∈ c.kempeComponent a b v`, `c.kempeSwap a b v u` equals `Equiv.swap a b (c u)`. -/
theorem kempeSwap_apply_of_mem_swap {G : SimpleGraph V} [DecidableEq α]
    (c : G.Coloring α) {a b : α} {v u : V} (hu : u ∈ c.kempeComponent a b v) :
    c.kempeSwap a b v u = Equiv.swap a b (c u) := by
  classical
  simp only [kempeSwap_def, hu, ↓reduceIte]
  rcases c.kempeComponent_subset_bicolor a b v hu with hca | hcb
  · simp [hca]
  · by_cases hca : c u = a <;> simp [hca, hcb]

/-- On `u ∈ c.kempeComponent a b v` with `c u = a`, `kempeSwap` assigns color `b`. -/
theorem kempeSwap_apply_of_mem_left {G : SimpleGraph V} {c : G.Coloring α} {a b : α}
    {v u : V} (hu : u ∈ c.kempeComponent a b v) (hca : c u = a) :
    c.kempeSwap a b v u = b := by
  classical rw [c.kempeSwap_apply_of_mem_swap hu, hca, Equiv.swap_apply_left]

/-- On `u ∈ c.kempeComponent a b v` with `c u = b`, `kempeSwap` assigns color `a`. -/
theorem kempeSwap_apply_of_mem_right {G : SimpleGraph V} {c : G.Coloring α} {a b : α}
    {v u : V} (hu : u ∈ c.kempeComponent a b v) (hcb : c u = b) :
    c.kempeSwap a b v u = a := by
  classical rw [c.kempeSwap_apply_of_mem_swap hu, hcb, Equiv.swap_apply_right]

/-- Outside `c.kempeComponent a b v`, `kempeSwap` agrees with `c`. -/
theorem kempeSwap_apply_of_notMem {G : SimpleGraph V} {c : G.Coloring α} {a b : α}
    {v u : V} (hu : u ∉ c.kempeComponent a b v) :
    c.kempeSwap a b v u = c u := by
  classical simp [kempeSwap_def, hu]

/-- Kempe swaps are symmetric in the two colors `a` and `b`. -/
theorem kempeSwap_symm {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    c.kempeSwap a b v = c.kempeSwap b a v := by
  classical
  ext u
  by_cases hu : u ∈ c.kempeComponent a b v
  · have hu' : u ∈ c.kempeComponent b a v := c.kempeComponent_symm a b v ▸ hu
    rw [c.kempeSwap_apply_of_mem_swap hu, c.kempeSwap_apply_of_mem_swap hu', Equiv.swap_comm]
  · have hu' : u ∉ c.kempeComponent b a v := c.kempeComponent_symm a b v ▸ hu
    rw [c.kempeSwap_apply_of_notMem hu, c.kempeSwap_apply_of_notMem hu']

/-- Swapping a color with itself leaves the coloring unchanged. -/
@[simp, grind =]
theorem kempeSwap_self {G : SimpleGraph V} (c : G.Coloring α) (a : α) (v : V) :
    c.kempeSwap a a v = c := by
  classical
  ext u
  by_cases hu : u ∈ c.kempeComponent a a v
  · rw [c.kempeSwap_apply_of_mem_swap hu, Equiv.swap_self, Equiv.refl_apply]
  · rw [c.kempeSwap_apply_of_notMem hu]

/-- When `c v ∉ {a, b}`, the `(a, b)`-Kempe swap at `v` leaves `c` unchanged. -/
theorem kempeSwap_of_notMem {G : SimpleGraph V} {c : G.Coloring α} {a b : α} {v : V}
    (ha : c v ≠ a) (hb : c v ≠ b) : c.kempeSwap a b v = c := by
  ext u
  exact c.kempeSwap_apply_of_notMem
    (c.kempeComponent_eq_empty_of_notMem ha hb ▸ Set.notMem_empty u)

/-- Any vertex `u` in `c.kempeComponent a b v` induces the same Kempe swap as `v`. -/
theorem kempeSwap_eq_of_mem {G : SimpleGraph V} {c : G.Coloring α} {a b : α} {v u : V}
    (hu : u ∈ c.kempeComponent a b v) : c.kempeSwap a b u = c.kempeSwap a b v := by
  classical
  ext w
  by_cases hw : w ∈ c.kempeComponent a b v
  · have hw' : w ∈ c.kempeComponent a b u := c.kempeComponent_eq_of_mem hu ▸ hw
    rw [c.kempeSwap_apply_of_mem_swap hw', c.kempeSwap_apply_of_mem_swap hw]
  · have hw' : w ∉ c.kempeComponent a b u := c.kempeComponent_eq_of_mem hu ▸ hw
    rw [c.kempeSwap_apply_of_notMem hw', c.kempeSwap_apply_of_notMem hw]

private lemma bicolor_set_kempeSwap {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    {x : V | c.kempeSwap a b v x = a ∨ c.kempeSwap a b v x = b} =
      {x : V | c x = a ∨ c x = b} := by
  classical
  ext x; simp only [Set.mem_ofPred_eq]
  by_cases hx : x ∈ c.kempeComponent a b v
  · rw [c.kempeSwap_apply_of_mem_swap hx]
    have hcx := c.kempeComponent_subset_bicolor a b v hx
    refine ⟨fun _ ↦ hcx, fun _ ↦ ?_⟩
    rcases hcx with hxa | hxb
    · exact Or.inr (by rw [hxa, Equiv.swap_apply_left])
    · exact Or.inl (by rw [hxb, Equiv.swap_apply_right])
  · rw [c.kempeSwap_apply_of_notMem hx]

/-- Performing an `(a, b)`-Kempe swap preserves the `(a, b)`-Kempe component at `v`. -/
@[simp, grind =]
theorem kempeComponent_kempeSwap {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    (c.kempeSwap a b v).kempeComponent a b v = c.kempeComponent a b v := by
  ext u; simp only [mem_kempeComponent_iff]
  have hset := bicolor_set_kempeSwap c a b v
  have hmem : ∀ z : V, (c.kempeSwap a b v z = a ∨ c.kempeSwap a b v z = b) ↔
      (c z = a ∨ c z = b) := fun z ↦ Set.ext_iff.mp hset z
  exact ⟨fun ⟨hv, hu, hr⟩ ↦ ⟨(hmem v).mp hv, (hmem u).mp hu,
      (reachable_induce_congr hset hv hu ((hmem v).mp hv) ((hmem u).mp hu)).mp hr⟩,
    fun ⟨hv, hu, hr⟩ ↦ ⟨(hmem v).mpr hv, (hmem u).mpr hu,
      (reachable_induce_congr hset ((hmem v).mpr hv) ((hmem u).mpr hu) hv hu).mpr hr⟩⟩

/-- Performing the same `(a, b)`-Kempe swap at `v` twice recovers the original coloring. -/
@[simp, grind =]
theorem kempeSwap_involutive {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (v : V) :
    (c.kempeSwap a b v).kempeSwap a b v = c := by
  classical
  ext u
  by_cases hu : u ∈ c.kempeComponent a b v
  · have hu' : u ∈ (c.kempeSwap a b v).kempeComponent a b v := by rwa [kempeComponent_kempeSwap]
    rw [kempeSwap_apply_of_mem_swap _ hu', c.kempeSwap_apply_of_mem_swap hu, Equiv.swap_apply_self]
  · have hu' : u ∉ (c.kempeSwap a b v).kempeComponent a b v := by rwa [kempeComponent_kempeSwap]
    rw [kempeSwap_apply_of_notMem hu', c.kempeSwap_apply_of_notMem hu]

/-- When no neighbor of `v` has color `b`, `c.kempeSwap (c v) b v` agrees with single-vertex
recoloring `c.recolorVertex v b`. -/
theorem kempeSwap_eq_recolorVertex {G : SimpleGraph V} (c : G.Coloring α) (v : V) (b : α)
    (hb : ∀ u : V, G.Adj v u → c u ≠ b) :
    c.kempeSwap (c v) b v = c.recolorVertex v b hb := by
  have hcomp : c.kempeComponent (c v) b v = {v} :=
    c.kempeComponent_eq_singleton_of_forall_adj_ne (Or.inl rfl)
      fun u huv ↦ ⟨(c.valid huv).symm, hb u huv⟩
  ext u
  by_cases huv : u = v
  · subst huv
    rw [c.kempeSwap_apply_of_mem_left (hcomp ▸ Set.mem_singleton u) rfl, c.recolorVertex_self]
  · rw [c.kempeSwap_apply_of_notMem (hcomp ▸ huv), c.recolorVertex_of_ne v b hb huv]

/-- Kempe swaps commute with graph isomorphisms `e : G ≃g G'` and color embeddings `f : α ↪ β`. -/
theorem kempeSwap_congr {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (f : α ↪ β) (c : G.Coloring α) (a b : α) (v : V) :
    G'.recolorOfEmbedding f ((c.kempeSwap a b v).comap e.symm.toHom) =
      (G'.recolorOfEmbedding f (c.comap e.symm.toHom)).kempeSwap (f a) (f b) (e v) := by
  classical
  ext w
  have hcomp := kempeComponent_map_iso e f c a b v
  by_cases hw : w ∈ (G'.recolorOfEmbedding f (c.comap e.symm.toHom)).kempeComponent
      (f a) (f b) (e v)
  · have hmem : e.symm w ∈ c.kempeComponent a b v := by
      rw [hcomp] at hw; rcases hw with ⟨u, hu, rfl⟩; simpa using hu
    rw [kempeSwap_apply_of_mem_swap _ hw]
    change f (c.kempeSwap a b v (e.symm w)) = Equiv.swap (f a) (f b) (f (c (e.symm w)))
    rw [c.kempeSwap_apply_of_mem_swap hmem]
    rcases c.kempeComponent_subset_bicolor a b v hmem with hca | hcb
    · simp [hca]
    · by_cases heq : c (e.symm w) = a <;> simp [heq, hcb]
  · have hnmem : e.symm w ∉ c.kempeComponent a b v := fun h ↦ hw <| by
      rw [hcomp]; exact ⟨e.symm w, h, e.apply_symm_apply w⟩
    rw [kempeSwap_apply_of_notMem hw]
    change f (c.kempeSwap a b v (e.symm w)) = f (c (e.symm w))
    rw [c.kempeSwap_apply_of_notMem hnmem]

/-- Kempe swaps commute with color embeddings `f : α ↪ β`. -/
theorem kempeSwap_recolorOfEmbedding {G : SimpleGraph V} (f : α ↪ β)
    (c : G.Coloring α) (a b : α) (v : V) :
    G.recolorOfEmbedding f (c.kempeSwap a b v) =
      (G.recolorOfEmbedding f c).kempeSwap (f a) (f b) v := by
  have h := kempeSwap_congr (Iso.refl : G ≃g G) f c a b v
  have hc : ∀ d : G.Coloring α, d.comap (Iso.refl : G ≃g G).symm.toHom = d := fun d ↦ by ext x; rfl
  rw [hc, hc] at h; exact h

end KempeComponentsAndSwaps

end Coloring

/-! ### 3. List-Valid Kempe Swaps, Versatility, and Kempe Equivalence -/

section ListKempeEquivalence

variable {V W α β : Type*}

/-- An `(a, b)`-Kempe swap at `v` is *`L`-valid* for `c` if `c.kempeSwap a b v` respects `L`. -/
def IsListValidKempeSwap (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (a b : α) (v : V) : Prop := (c.kempeSwap a b v).RespectsList L

/-- Definitional expansion of `SimpleGraph.IsListValidKempeSwap`. -/
lemma isListValidKempeSwap_def (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (a b : α) (v : V) :
    G.IsListValidKempeSwap L c a b v = (c.kempeSwap a b v).RespectsList L := rfl

/-- Logical characterization of `SimpleGraph.IsListValidKempeSwap`. -/
@[simp, grind =]
theorem isListValidKempeSwap_iff {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α}
    {a b : α} {v : V} :
    G.IsListValidKempeSwap L c a b v ↔ (c.kempeSwap a b v).RespectsList L := Iff.rfl

/-- For an `L`-list coloring `c`, an `(a, b)`-Kempe swap at `v` is `L`-valid iff every vertex
in `c.kempeComponent a b v` has its swapped color in its list. -/
theorem isListValidKempeSwap_iff_forall_mem_kempeComponent {G : SimpleGraph V}
    {L : V → Finset α} {c : G.Coloring α} (hc : c.RespectsList L) (a b : α) (v : V) :
    G.IsListValidKempeSwap L c a b v ↔
      ∀ u ∈ c.kempeComponent a b v, (c u = a → b ∈ L u) ∧ (c u = b → a ∈ L u) := by
  refine ⟨fun hval u hu ↦ ⟨fun hca ↦ (c.kempeSwap_apply_of_mem_left hu hca) ▸ hval u,
      fun hcb ↦ (c.kempeSwap_apply_of_mem_right hu hcb) ▸ hval u⟩, fun h u ↦ ?_⟩
  by_cases hu : u ∈ c.kempeComponent a b v
  · rcases c.kempeComponent_subset_bicolor a b v hu with hca | hcb
    · rw [c.kempeSwap_apply_of_mem_left hu hca]; exact (h u hu).1 hca
    · rw [c.kempeSwap_apply_of_mem_right hu hcb]; exact (h u hu).2 hcb
  · rw [c.kempeSwap_apply_of_notMem hu]; exact hc u

/-- `IsListValidKempeSwap` is symmetric in `a` and `b`. -/
theorem isListValidKempeSwap_symm (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (a b : α) (v : V) :
    G.IsListValidKempeSwap L c a b v ↔ G.IsListValidKempeSwap L c b a v := by
  simp only [isListValidKempeSwap_iff, Coloring.kempeSwap_symm]

/-- Swapping back from `c.kempeSwap a b v` is `L`-valid iff `c` respects `L`. -/
theorem isListValidKempeSwap_kempeSwap (G : SimpleGraph V) (L : V → Finset α)
    (c : G.Coloring α) (a b : α) (v : V) :
    G.IsListValidKempeSwap L (c.kempeSwap a b v) a b v ↔ c.RespectsList L := by
  rw [isListValidKempeSwap_iff, Coloring.kempeSwap_involutive]

/-- On `fun _ ↦ S`, every Kempe swap between `a, b ∈ S` from a list coloring is `L`-valid. -/
theorem isListValidKempeSwap_of_const_list {G : SimpleGraph V} {S : Finset α}
    {c : G.Coloring α} (hc : c.RespectsList (fun _ ↦ S)) {a b : α} (ha : a ∈ S)
    (hb : b ∈ S) (v : V) : G.IsListValidKempeSwap (fun _ ↦ S) c a b v := by
  rw [isListValidKempeSwap_iff_forall_mem_kempeComponent hc]
  exact fun _ _ ↦ ⟨fun _ ↦ hb, fun _ ↦ ha⟩

/-- A coloring `c` is *`(a, b)`-versatile* at `v` for `L` if `c v ∈ {a, b}` and the `(a, b)`-Kempe
swap at `v` is `L`-valid. -/
def IsVersatileAt (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (a b : α) (v : V) : Prop := (c v = a ∨ c v = b) ∧ G.IsListValidKempeSwap L c a b v

/-- Definitional expansion of `SimpleGraph.IsVersatileAt`. -/
lemma isVersatileAt_def (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (a b : α) (v : V) :
    G.IsVersatileAt L c a b v = ((c v = a ∨ c v = b) ∧ G.IsListValidKempeSwap L c a b v) := rfl

/-- Logical characterization of `SimpleGraph.IsVersatileAt`. -/
@[simp, grind =]
theorem isVersatileAt_iff {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α}
    {a b : α} {v : V} :
    G.IsVersatileAt L c a b v ↔ (c v = a ∨ c v = b) ∧ G.IsListValidKempeSwap L c a b v := Iff.rfl

/-- Versatility at `v` is symmetric in `a` and `b`. -/
theorem IsVersatileAt.symm {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α}
    {a b : α} {v : V} (h : G.IsVersatileAt L c a b v) : G.IsVersatileAt L c b a v :=
  ⟨h.1.symm, (isListValidKempeSwap_symm G L c a b v).mp h.2⟩

/-- Versatility of an `L`-list coloring `c` at `v` is preserved by performing the swap at `v`. -/
theorem IsVersatileAt.kempeSwap {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α}
    (hc : c.RespectsList L) {a b : α} {v : V} (h : G.IsVersatileAt L c a b v) :
    G.IsVersatileAt L (c.kempeSwap a b v) a b v := by
  have hv : v ∈ c.kempeComponent a b v := Coloring.mem_kempeComponent_self_iff.mpr h.1
  refine ⟨?_, (isListValidKempeSwap_kempeSwap G L c a b v).mpr hc⟩
  exact h.1.elim (fun hca ↦ Or.inr (c.kempeSwap_apply_of_mem_left hv hca))
    fun hcb ↦ Or.inl (c.kempeSwap_apply_of_mem_right hv hcb)

/-- A single `L`-valid Kempe swap step from `c₁` to `c₂`. -/
def ListKempeStep (G : SimpleGraph V) (L : V → Finset α) (c₁ c₂ : G.Coloring α) : Prop :=
  c₁.RespectsList L ∧ ∃ a b v, c₂ = c₁.kempeSwap a b v ∧ G.IsListValidKempeSwap L c₁ a b v

/-- Definitional expansion of `SimpleGraph.ListKempeStep`. -/
lemma listKempeStep_def (G : SimpleGraph V) (L : V → Finset α) (c₁ c₂ : G.Coloring α) :
    G.ListKempeStep L c₁ c₂ =
      (c₁.RespectsList L ∧ ∃ a b v,
        c₂ = c₁.kempeSwap a b v ∧ G.IsListValidKempeSwap L c₁ a b v) := rfl

/-- Logical characterization of `SimpleGraph.ListKempeStep`. -/
@[simp, grind =]
theorem listKempeStep_iff {G : SimpleGraph V} {L : V → Finset α} {c₁ c₂ : G.Coloring α} :
    G.ListKempeStep L c₁ c₂ ↔
      c₁.RespectsList L ∧ ∃ a b v,
        c₂ = c₁.kempeSwap a b v ∧ G.IsListValidKempeSwap L c₁ a b v := Iff.rfl

/-- `ListKempeStep` is symmetric. -/
theorem ListKempeStep.symm {G : SimpleGraph V} {L : V → Finset α} {c₁ c₂ : G.Coloring α}
    (h : G.ListKempeStep L c₁ c₂) : G.ListKempeStep L c₂ c₁ := by
  obtain ⟨hc₁, a, b, v, rfl, hval⟩ := h
  exact ⟨hval, a, b, v, (c₁.kempeSwap_involutive a b v).symm,
    (isListValidKempeSwap_kempeSwap G L c₁ a b v).mpr hc₁⟩

/-- Two colorings `c₁, c₂ : G.Coloring α` are *`L`-Kempe equivalent* (`ListKempeEquiv G L c₁ c₂`)
if `c₂` can be obtained from `c₁` by a finite sequence of `L`-valid Kempe swaps. -/
def ListKempeEquiv (G : SimpleGraph V) (L : V → Finset α) : G.Coloring α → G.Coloring α → Prop :=
  Relation.ReflTransGen (G.ListKempeStep L)

/-- Definitional expansion of `SimpleGraph.ListKempeEquiv`. -/
lemma listKempeEquiv_def (G : SimpleGraph V) (L : V → Finset α) :
    G.ListKempeEquiv L = Relation.ReflTransGen (G.ListKempeStep L) := rfl

/-- Logical characterization of `SimpleGraph.ListKempeEquiv`. -/
theorem listKempeEquiv_iff {G : SimpleGraph V} {L : V → Finset α} {c₁ c₂ : G.Coloring α} :
    G.ListKempeEquiv L c₁ c₂ ↔ Relation.ReflTransGen (G.ListKempeStep L) c₁ c₂ := Iff.rfl

/-- Reflexivity of `SimpleGraph.ListKempeEquiv`. -/
@[refl]
theorem ListKempeEquiv.refl {G : SimpleGraph V} {L : V → Finset α} (c : G.Coloring α) :
    G.ListKempeEquiv L c c := Relation.ReflTransGen.refl

/-- Transitivity of `SimpleGraph.ListKempeEquiv`. -/
@[trans]
theorem ListKempeEquiv.trans {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ c₃ : G.Coloring α} (h₁₂ : G.ListKempeEquiv L c₁ c₂)
    (h₂₃ : G.ListKempeEquiv L c₂ c₃) : G.ListKempeEquiv L c₁ c₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Symmetry of `SimpleGraph.ListKempeEquiv`. -/
@[symm]
theorem ListKempeEquiv.symm {G : SimpleGraph V} {L : V → Finset α} {c₁ c₂ : G.Coloring α}
    (h : G.ListKempeEquiv L c₁ c₂) : G.ListKempeEquiv L c₂ c₁ := by
  induction h with
  | refl => exact ListKempeEquiv.refl _
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- A single `ListKempeStep` yields `ListKempeEquiv`. -/
theorem ListKempeEquiv.of_step {G : SimpleGraph V} {L : V → Finset α} {c₁ c₂ : G.Coloring α}
    (h : G.ListKempeStep L c₁ c₂) : G.ListKempeEquiv L c₁ c₂ := Relation.ReflTransGen.single h

/-- An `L`-valid Kempe swap from an `L`-list coloring `c` yields `ListKempeEquiv`. -/
theorem ListKempeEquiv.of_kempeSwap {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) {a b : α} {v : V}
    (hval : G.IsListValidKempeSwap L c a b v) : G.ListKempeEquiv L c (c.kempeSwap a b v) :=
  ListKempeEquiv.of_step ⟨hc, a, b, v, rfl, hval⟩

/-- Single-vertex recoloring of `c` to an available color `a ∈ L v` yields `ListKempeEquiv`. -/
theorem ListKempeEquiv.of_recolorVertex {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) (v : V) (a : α)
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) (haL : a ∈ L v) :
    G.ListKempeEquiv L c (c.recolorVertex v a ha) := by
  rw [← c.kempeSwap_eq_recolorVertex v a ha]
  refine ListKempeEquiv.of_kempeSwap hc fun u ↦ ?_
  rw [c.kempeSwap_eq_recolorVertex v a ha]
  by_cases huv : u = v
  · subst huv; simpa using haL
  · rw [c.recolorVertex_of_ne v a ha huv]; exact hc u

/-- `L`-Kempe equivalence preserves `Coloring.RespectsList` from left to right. -/
theorem ListKempeEquiv.respectsList_right_of_left {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} (h : G.ListKempeEquiv L c₁ c₂) (hc₁ : c₁.RespectsList L) :
    c₂.RespectsList L := by
  induction h with
  | refl => exact hc₁
  | tail _ hstep _ => obtain ⟨_, _, _, _, rfl, hval⟩ := hstep; exact hval

/-- Enlarging the lists preserves `SimpleGraph.ListKempeEquiv`. -/
theorem ListKempeEquiv.mono_list {G : SimpleGraph V} {L₁ L₂ : V → Finset α}
    (hL : ∀ v : V, L₁ v ⊆ L₂ v) {c₁ c₂ : G.Coloring α}
    (h : G.ListKempeEquiv L₁ c₁ c₂) : G.ListKempeEquiv L₂ c₁ c₂ := by
  induction h with
  | refl => exact ListKempeEquiv.refl _
  | tail _ hstep ih =>
    obtain ⟨hc, a, b, v, rfl, hval⟩ := hstep
    exact ih.trans (ListKempeEquiv.of_kempeSwap (hc.mono hL) (hval.mono hL))

/-- Post-composing by an embedding `f : α ↪ β` preserves `SimpleGraph.ListKempeEquiv`. -/
theorem ListKempeEquiv.map_emb {G : SimpleGraph V} (f : α ↪ β) {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} (h : G.ListKempeEquiv L c₁ c₂) :
    G.ListKempeEquiv (fun v ↦ (L v).map f)
      (G.recolorOfEmbedding f c₁) (G.recolorOfEmbedding f c₂) := by
  induction h with
  | refl => exact ListKempeEquiv.refl _
  | tail _ hstep ih =>
    obtain ⟨hc, a, b, v, rfl, hval⟩ := hstep
    refine ih.trans ?_
    rw [Coloring.kempeSwap_recolorOfEmbedding]
    refine ListKempeEquiv.of_kempeSwap (hc.map_emb f) ?_
    rw [isListValidKempeSwap_iff, ← Coloring.kempeSwap_recolorOfEmbedding]
    exact hval.map_emb f

private lemma listKempeEquiv_of_map_emb_aux {G : SimpleGraph V} (f : α ↪ β)
    {L : V → Finset α} {c₁ : G.Coloring α} {d : G.Coloring β}
    (hd : G.ListKempeEquiv (fun v ↦ (L v).map f) (G.recolorOfEmbedding f c₁) d) :
    ∀ c₂ : G.Coloring α, d = G.recolorOfEmbedding f c₂ → G.ListKempeEquiv L c₁ c₂ := by
  induction hd with
  | refl => intro c₂ heq; rw [(G.recolorOfEmbedding f).injective heq]
  | @tail b d _ hstep ih =>
    intro c₂ heq
    obtain ⟨hb_list, x, y, v, rfl, hval⟩ := hstep
    obtain ⟨c_b, hcb_list, rfl⟩ := hb_list.exists_eq_recolorOfEmbedding f
    refine (ih c_b rfl).trans ?_
    by_cases hv : (G.recolorOfEmbedding f c_b) v = x ∨ (G.recolorOfEmbedding f c_b) v = y
    · by_cases hxy : x = y
      · subst hxy
        have hcb : c_b = c₂ := (G.recolorOfEmbedding f).injective (by simpa using heq)
        subst hcb; exact ListKempeEquiv.refl _
      · have hv_mem : v ∈ (G.recolorOfEmbedding f c_b).kempeComponent x y v :=
          Coloring.mem_kempeComponent_self_iff.mpr hv
        have hdv := DFunLike.congr_fun heq v
        have hx_mem : x ∈ Set.range f := by
          rcases hv with hbx | hby
          · exact ⟨c_b v, hbx⟩
          · exact ⟨c₂ v, by simpa [coe_recolorOfEmbedding] using
              ((Coloring.kempeSwap_apply_of_mem_right hv_mem hby).symm.trans hdv).symm⟩
        have hy_mem : y ∈ Set.range f := by
          rcases hv with hbx | hby
          · exact ⟨c₂ v, by simpa [coe_recolorOfEmbedding] using
              ((Coloring.kempeSwap_apply_of_mem_left hv_mem hbx).symm.trans hdv).symm⟩
          · exact ⟨c_b v, hby⟩
        obtain ⟨a₀, rfl⟩ := hx_mem
        obtain ⟨b₀, rfl⟩ := hy_mem
        have hswap_eq : c_b.kempeSwap a₀ b₀ v = c₂ :=
          (G.recolorOfEmbedding f).injective (by rw [Coloring.kempeSwap_recolorOfEmbedding, heq])
        subst hswap_eq
        refine ListKempeEquiv.of_kempeSwap hcb_list fun u ↦ ?_
        have hu := hval u
        rw [← Coloring.kempeSwap_recolorOfEmbedding] at hu
        simpa [coe_recolorOfEmbedding, f.injective.eq_iff] using hu
    · push Not at hv
      have hcb : c_b = c₂ :=
        (G.recolorOfEmbedding f).injective (by rw [← heq, Coloring.kempeSwap_of_notMem hv.1 hv.2])
      subst hcb; exact ListKempeEquiv.refl _

/-- Post-composing by `f : α ↪ β` preserves and reflects `SimpleGraph.ListKempeEquiv`. -/
theorem ListKempeEquiv.map_emb_iff {G : SimpleGraph V} (f : α ↪ β) {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} :
    G.ListKempeEquiv (fun v ↦ (L v).map f)
        (G.recolorOfEmbedding f c₁) (G.recolorOfEmbedding f c₂) ↔
      G.ListKempeEquiv L c₁ c₂ :=
  ⟨fun h ↦ listKempeEquiv_of_map_emb_aux f h c₂ rfl, ListKempeEquiv.map_emb f⟩

private lemma listKempeEquiv_congr_aux {U U' : Type*} {H : SimpleGraph U} {H' : SimpleGraph U'}
    (φ : H ≃g H') {L₀ : U → Finset α} {d₁ d₂ : H.Coloring α} (h : H.ListKempeEquiv L₀ d₁ d₂) :
    H'.ListKempeEquiv (fun w ↦ L₀ (φ.symm w))
      (d₁.comap φ.symm.toHom) (d₂.comap φ.symm.toHom) := by
  induction h with
  | refl => exact ListKempeEquiv.refl _
  | @tail d₁' _ _ hstep ih =>
    obtain ⟨hc, a, b, v, rfl, hval⟩ := hstep
    refine ih.trans ?_
    have hsw := Coloring.kempeSwap_congr φ (Function.Embedding.refl α) d₁' a b v
    have hsw' : (d₁'.kempeSwap a b v).comap φ.symm.toHom =
        (d₁'.comap φ.symm.toHom).kempeSwap a b (φ v) := by ext w; exact DFunLike.congr_fun hsw w
    rw [hsw']
    refine ListKempeEquiv.of_kempeSwap (hc.comap_iso φ) ?_
    rw [isListValidKempeSwap_iff, ← hsw']
    exact hval.comap_iso φ

/-- Graph isomorphisms `e : G ≃g G'` preserve and reflect `SimpleGraph.ListKempeEquiv`. -/
theorem ListKempeEquiv.congr {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {L : V → Finset α} {c₁ c₂ : G.Coloring α} :
    G'.ListKempeEquiv (fun w ↦ L (e.symm w))
        (c₁.comap e.symm.toHom) (c₂.comap e.symm.toHom) ↔
      G.ListKempeEquiv L c₁ c₂ := by
  refine ⟨fun h ↦ ?_, listKempeEquiv_congr_aux e⟩
  have hback := listKempeEquiv_congr_aux e.symm h
  have hc1 : (c₁.comap e.symm.toHom).comap e.symm.symm.toHom = c₁ := by ext v; simp
  have hc2 : (c₂.comap e.symm.toHom).comap e.symm.symm.toHom = c₂ := by ext v; simp
  have hL : (fun v ↦ L (e.symm (e.symm.symm v))) = L := by ext v; simp
  rw [hc1, hc2, hL] at hback; exact hback

/-- Globally swap colors `a` and `b` across every vertex of `G` in coloring `c`. -/
noncomputable def Coloring.swapColors {G : SimpleGraph V} (c : G.Coloring α) (a b : α) :
    G.Coloring α := by
  classical exact G.recolorOfEquiv (Equiv.swap a b) c

/-- Definitional expansion of `SimpleGraph.Coloring.swapColors`. -/
lemma Coloring.swapColors_def {G : SimpleGraph V} (c : G.Coloring α) (a b : α) :
    c.swapColors a b = (by classical exact G.recolorOfEquiv (Equiv.swap a b) c) := rfl

/-- Under `[DecidableEq α]`, `c.swapColors a b` equals `G.recolorOfEquiv (Equiv.swap a b) c`. -/
theorem Coloring.swapColors_eq_recolorOfEquiv [DecidableEq α] {G : SimpleGraph V}
    (c : G.Coloring α) (a b : α) :
    c.swapColors a b = G.recolorOfEquiv (Equiv.swap a b) c := by
  classical
  ext v
  change (@Equiv.swap α (Classical.decEq α) a b) (c v) = Equiv.swap a b (c v)
  by_cases h1 : c v = a <;> by_cases h2 : c v = b <;> simp [Equiv.swap_apply_def, h1, h2]

/-- Pointwise evaluation of `SimpleGraph.Coloring.swapColors` via `Equiv.swap`. -/
@[simp, grind =]
theorem Coloring.swapColors_apply [DecidableEq α] {G : SimpleGraph V}
    (c : G.Coloring α) (a b : α) (v : V) :
    c.swapColors a b v = Equiv.swap a b (c v) := by
  rw [c.swapColors_eq_recolorOfEquiv a b]; rfl

private lemma globalSwap_aux {G : SimpleGraph V} [Fintype V] [DecidableEq α] {S : Finset α}
    {c : G.Coloring α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∀ (n : ℕ) (d : G.Coloring α),
      d.RespectsList (fun _ ↦ S) →
      (∀ x : V, (c x = a ∨ c x = b) → d x = c x ∨ d x = Equiv.swap a b (c x)) →
      (∀ x : V, c x ≠ a → c x ≠ b → d x = c x) →
      (∀ x y : V, G.Adj x y → (c x = a ∨ c x = b) → (c y = a ∨ c y = b) →
        (d x = c x ↔ d y = c y)) →
      ({x : V | (c x = a ∨ c x = b) ∧ d x = c x}).toFinset.card = n →
      G.ListKempeEquiv (fun _ ↦ S) d (G.recolorOfEquiv (Equiv.swap a b) c) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd_list hd_sw hd_out hd_adj hn
    by_cases hzero : n = 0
    · subst hzero
      rw [Finset.card_eq_zero, Set.toFinset_eq_empty] at hn
      have hdeq : d = G.recolorOfEquiv (Equiv.swap a b) c := by
        ext x
        by_cases hcx : c x = a ∨ c x = b
        · have hne : d x ≠ c x := fun h ↦ by
            have hx : x ∈ ({x : V | (c x = a ∨ c x = b) ∧ d x = c x} : Set V) := ⟨hcx, h⟩
            rw [hn] at hx; exact hx
          simpa [coe_recolorOfEquiv] using (hd_sw x hcx).resolve_left hne
        · push Not at hcx
          rw [hd_out x hcx.1 hcx.2]
          exact (Equiv.swap_apply_of_ne_of_ne hcx.1 hcx.2).symm
      rw [hdeq]
    · obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by omega :
        0 < ({x : V | (c x = a ∨ c x = b) ∧ d x = c x} : Set V).toFinset.card)
      rw [Set.mem_toFinset] at hv_mem
      rcases hv_mem with ⟨hcv_ab, hdv_eq⟩
      set d' := d.kempeSwap a b v
      have hbicolor : {x : V | d x = a ∨ d x = b} = {x : V | c x = a ∨ c x = b} := by
        ext x; simp only [Set.mem_ofPred_eq]
        by_cases hcx : c x = a ∨ c x = b
        · suffices d x = a ∨ d x = b by simp [this, hcx]
          rcases hd_sw x hcx with h1 | h2
          · exact h1 ▸ hcx
          · rw [h2]; rcases hcx with rfl | rfl <;> simp
        · push Not at hcx; simp [hd_out x hcx.1 hcx.2, hcx.1, hcx.2]
      have hbic : ∀ z : V, (d z = a ∨ d z = b) ↔ (c z = a ∨ c z = b) :=
        fun z ↦ Set.ext_iff.mp hbicolor z
      have hcomp_eq : d.kempeComponent a b v = c.kempeComponent a b v := by
        ext u; simp only [Coloring.mem_kempeComponent_iff]
        exact ⟨fun ⟨hv', hu', hr⟩ ↦ ⟨(hbic v).mp hv', (hbic u).mp hu',
            (Coloring.reachable_induce_congr hbicolor hv' hu'
              ((hbic v).mp hv') ((hbic u).mp hu')).mp hr⟩,
          fun ⟨hv', hu', hr⟩ ↦ ⟨(hbic v).mpr hv', (hbic u).mpr hu',
            (Coloring.reachable_induce_congr hbicolor
              ((hbic v).mpr hv') ((hbic u).mpr hu') hv' hu').mpr hr⟩⟩
      have hcomp_agree : ∀ u ∈ c.kempeComponent a b v, d u = c u := by
        intro u hu
        obtain ⟨_, _, ⟨w⟩⟩ := Coloring.mem_kempeComponent_iff.mp hu
        have hwalk : ∀ {x y : {z : V | c z = a ∨ c z = b}}
            (q : (G.induce {z : V | c z = a ∨ c z = b}).Walk x y),
            d x.val = c x.val → d y.val = c y.val := by
          intro x y q hx
          induction q with
          | nil => exact hx
          | @cons x' z' _ hxz _ ihq =>
            exact ihq ((hd_adj x'.val z'.val hxz x'.property z'.property).mp hx)
        exact hwalk w hdv_eq
      have hstep : G.ListKempeEquiv (fun _ ↦ S) d d' :=
        ListKempeEquiv.of_kempeSwap hd_list (isListValidKempeSwap_of_const_list hd_list ha hb v)
      have hd'_list := isListValidKempeSwap_of_const_list hd_list ha hb v
      have hd'_sw : ∀ x : V, (c x = a ∨ c x = b) →
          d' x = c x ∨ d' x = Equiv.swap a b (c x) := fun x hcx ↦ by
        by_cases hx : x ∈ d.kempeComponent a b v
        · rw [d.kempeSwap_apply_of_mem_swap hx, hcomp_agree x (hcomp_eq ▸ hx)]; exact Or.inr rfl
        · rw [d.kempeSwap_apply_of_notMem hx]; exact hd_sw x hcx
      have hd'_out : ∀ x : V, c x ≠ a → c x ≠ b → d' x = c x := fun x hxa hxb ↦ by
        have hx : x ∉ d.kempeComponent a b v := fun h ↦
          ((hbic x).mp (d.kempeComponent_subset_bicolor a b v h)).elim hxa hxb
        rw [d.kempeSwap_apply_of_notMem hx, hd_out x hxa hxb]
      have hd'_adj : ∀ x y : V, G.Adj x y → (c x = a ∨ c x = b) → (c y = a ∨ c y = b) →
          (d' x = c x ↔ d' y = c y) := fun x y hxy hcx hcy ↦ by
        by_cases hx : x ∈ d.kempeComponent a b v
        · have hy : y ∈ d.kempeComponent a b v :=
            d.kempeComponent_adj_mem hx hxy ((hbic y).mpr hcy)
          have hne : ∀ z, z ∈ d.kempeComponent a b v → (c z = a ∨ c z = b) → d' z ≠ c z := by
            intro z hz hcz
            rw [d.kempeSwap_apply_of_mem_swap hz, hcomp_agree z (hcomp_eq ▸ hz)]
            rcases hcz with h1 | h2
            · rw [h1, Equiv.swap_apply_left]; exact hab.symm
            · rw [h2, Equiv.swap_apply_right]; exact hab
          exact ⟨fun h ↦ (hne x hx hcx h).elim, fun h ↦ (hne y hy hcy h).elim⟩
        · have hy : y ∉ d.kempeComponent a b v := fun hy ↦
            hx (d.kempeComponent_adj_mem hy hxy.symm ((hbic x).mpr hcx))
          rw [d.kempeSwap_apply_of_notMem hx, d.kempeSwap_apply_of_notMem hy]
          exact hd_adj x y hxy hcx hcy
      have hssub : ({x : V | (c x = a ∨ c x = b) ∧ d' x = c x} : Set V).toFinset ⊂
          ({x : V | (c x = a ∨ c x = b) ∧ d x = c x} : Set V).toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨v, Set.mem_toFinset.mpr ⟨hcv_ab, hdv_eq⟩, ?_⟩
          rw [Set.mem_toFinset]; rintro ⟨_, heq⟩
          have hv_comp : v ∈ d.kempeComponent a b v :=
            Coloring.mem_kempeComponent_self_iff.mpr ((hbic v).mpr hcv_ab)
          rw [d.kempeSwap_apply_of_mem_swap hv_comp, hdv_eq] at heq
          rcases hcv_ab with h1 | h2
          · rw [h1, Equiv.swap_apply_left] at heq; exact hab.symm heq
          · rw [h2, Equiv.swap_apply_right] at heq; exact hab heq
        · intro x hx; rw [Set.mem_toFinset] at hx ⊢
          refine ⟨hx.1, ?_⟩
          by_cases hxc : x ∈ d.kempeComponent a b v
          · exact hcomp_agree x (hcomp_eq ▸ hxc)
          · change (c x = a ∨ c x = b) ∧ d' x = c x at hx
            rw [d.kempeSwap_apply_of_notMem hxc] at hx; exact hx.2
      exact hstep.trans (ih _ (hn ▸ Finset.card_lt_card hssub) d'
        hd'_list hd'_sw hd'_out hd'_adj rfl)

/-- On a finite graph with a constant list `fun _ ↦ S`, any `L`-list coloring `c` is `L`-Kempe
equivalent to `c.swapColors a b`, provided `a, b ∈ S`. -/
theorem ListKempeEquiv.globalSwap {G : SimpleGraph V} [Finite V] {S : Finset α}
    {c : G.Coloring α} (hc : c.RespectsList (fun _ ↦ S)) {a b : α} (ha : a ∈ S)
    (hb : b ∈ S) :
    G.ListKempeEquiv (fun _ ↦ S) c (c.swapColors a b) := by
  classical
  cases nonempty_fintype V
  rw [c.swapColors_eq_recolorOfEquiv a b]
  by_cases hab : a = b
  · subst hab
    have hEq : G.recolorOfEquiv (Equiv.swap a a) c = c := by ext v; simp
    rw [hEq]
  · exact globalSwap_aux ha hb hab _ c hc (fun _ _ ↦ Or.inl rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ _ ↦ by simp) rfl

end ListKempeEquivalence

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `⊤ : SimpleGraph (Fin 2)` -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `⊤ : SimpleGraph (Fin 2)` for `IsVersatileAt`. -/
theorem exists_isVersatileAt_top_fin_two :
    ∃ (L : Fin 2 → Finset (Fin 2)) (c : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2)),
      c.RespectsList L ∧ (⊤ : SimpleGraph (Fin 2)).IsVersatileAt L c 0 1 0 := by
  let c : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2) := Coloring.mk id fun h ↦ h
  have hc : c.RespectsList (fun _ ↦ Finset.univ) := fun _ ↦ Finset.mem_univ _
  exact ⟨fun _ ↦ Finset.univ, c, hc, Or.inl rfl,
    isListValidKempeSwap_of_const_list hc (Finset.mem_univ 0) (Finset.mem_univ 1) 0⟩

/-- Negative `[Nontrivial]` witness on `⊤ : SimpleGraph (Fin 2)` for `SimpleGraph.IsVersatileAt`:
an `L`-list coloring `c` with `c 0 = 0` that is not `(0, 1)`-versatile at `0`. -/
theorem exists_not_isVersatileAt_top_fin_two :
    ∃ (L : Fin 2 → Finset (Fin 3)) (c : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 3)),
      c.RespectsList L ∧ c 0 = 0 ∧ ¬ (⊤ : SimpleGraph (Fin 2)).IsVersatileAt L c 0 1 0 := by
  let L : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 2} else {1, 2}
  let c : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 3) :=
    Coloring.mk Fin.castSucc fun h heq ↦ h (Fin.castSucc_injective 2 heq)
  refine ⟨L, c, fun i ↦ by fin_cases i <;> decide, rfl, fun h ↦ ?_⟩
  have h0 : (0 : Fin 2) ∈ c.kempeComponent 0 1 0 :=
    Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl)
  have hmem := h.2 0; rw [c.kempeSwap_apply_of_mem_left h0 rfl] at hmem
  exact absurd hmem (by decide)

/-- Positive `[Nontrivial]` witness on `⊤ : SimpleGraph (Fin 2)` for `SimpleGraph.ListKempeEquiv`
between distinct `L`-list colorings `c₁ ≠ c₂`. -/
theorem exists_ne_and_listKempeEquiv_top_fin_two :
    ∃ (L : Fin 2 → Finset (Fin 2)) (c₁ c₂ : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2)),
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L ∧
        (⊤ : SimpleGraph (Fin 2)).ListKempeEquiv L c₁ c₂ := by
  let c₁ : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2) := Coloring.mk id fun h ↦ h
  let c₂ : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2) := c₁.swapColors 0 1
  have hc0 : c₁ 0 = 0 := rfl
  have hc₁ : c₁.RespectsList (fun _ ↦ Finset.univ) := fun _ ↦ Finset.mem_univ _
  refine ⟨fun _ ↦ Finset.univ, c₁, c₂, fun heq ↦ ?_, hc₁, fun _ ↦ Finset.mem_univ _,
    ListKempeEquiv.globalSwap hc₁ (Finset.mem_univ 0) (Finset.mem_univ 1)⟩
  have h0 : c₁ 0 = c₂ 0 := DFunLike.congr_fun heq 0; simp [c₂, hc0] at h0

/-- Negative `[Nontrivial]` witness on `⊤ : SimpleGraph (Fin 2)` for `SimpleGraph.ListKempeEquiv`
between an `L`-list coloring `c₁` and a distinct proper coloring `c₂`. -/
theorem exists_ne_and_not_listKempeEquiv_top_fin_two :
    ∃ (L : Fin 2 → Finset (Fin 2)) (c₁ c₂ : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2)),
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ ¬ (⊤ : SimpleGraph (Fin 2)).ListKempeEquiv L c₁ c₂ := by
  let L : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
  let c₁ : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2) := Coloring.mk id fun h ↦ h
  let c₂ : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 2) := c₁.swapColors 0 1
  have hc0 : c₁ 0 = 0 := rfl
  have hc₁ : c₁.RespectsList L := fun i ↦ Finset.mem_singleton_self i
  refine ⟨L, c₁, c₂, fun heq ↦ ?_, hc₁, fun h ↦ ?_⟩
  · have h0 : c₁ 0 = c₂ 0 := DFunLike.congr_fun heq 0; simp [c₂, hc0] at h0
  · have hmem := h.respectsList_right_of_left hc₁ 0; simp [L, c₂, hc0] at hmem

end Witnesses

end SimpleGraph
