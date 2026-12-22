module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# The $q$-Color $k$-Uniform Vertex Online Ramsey Game

Foundational theory of the $q$-color $k$-uniform vertex online Ramsey game on `Finset.range r`:

1. **Round trees and strategies**: `Finset.VertexOnlineRound`, `Finset.VertexOnlineStrategy`,
   and `Finset.IsLegalVertexOnlineStrategy`.
2. **Adaptive Painters and execution**: `Finset.OnlinePainter`, `Finset.OnlinePainter.ofColoring`,
   `Finset.HasMonoClique`, `Finset.VertexOnlineOutcome`, `Finset.playVertexOnlineRound`, and
   `Finset.playVertexOnlineGame`, with structural invariants and static-coloring correspondence.
3. **Winning budgets and online Ramsey numbers**: `Finset.BuilderWinsWithin`,
   `Finset.vertexOnlineRamsey`, and `Finset.vertexOnlineRamsey₂`, with monotonicity,
   color-equivalence transport, and symmetry.

## Main declarations

- `Finset.VertexOnlineRound`, `Finset.VertexOnlineStrategy`, `Finset.IsLegalVertexOnlineStrategy`:
  round decision trees, Builder strategies, and round-nonpass legality.
- `Finset.OnlinePainter`, `Finset.OnlinePainter.ofColoring`, `Finset.HasMonoClique`,
  `Finset.VertexOnlineOutcome`, `Finset.playVertexOnlineRound`, `Finset.playVertexOnlineGame`:
  Painters, monochromatic clique detection, and game execution.
- `Finset.BuilderWinsWithin`, `Finset.vertexOnlineRamsey`, `Finset.vertexOnlineRamsey₂`,
  `Finset.hypergraphRamsey_le_of_builderWinsWithin`,
  `Finset.hypergraphRamsey₂_le_of_builderWinsWithin`,
  `Finset.vertexOnlineRamsey_le_of_builderWinsWithin`,
  `Finset.vertexOnlineRamsey₂_le_of_builderWinsWithin`: bounded-resource winning predicate,
  vertex online Ramsey numbers, and offline/online upper-bound bridges.

## References

* Dániel Dobák, Eion Mulrenin, *Recursive upper bounds for the vertex online Ramsey game with
  applications to hypergraph Ramsey numbers*, arXiv:2605.16607 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Round Trees and Builder Strategies -/

section Strategies

/-- A round decision tree at vertex round `r` (when `Finset.range r` has been revealed) in the
`k`-uniform `κ`-color vertex online Ramsey game, tracking the `(k - 1)`-element bases `seen`
already paired with vertex `r` during this round. Every `.ask` node enforces `base ⊆ range r`,
`base.card = k - 1`, and `base ∉ seen`. -/
inductive VertexOnlineRound (r k : ℕ) (κ : Type*) : Finset (Finset ℕ) → Type _ where
  /-- Terminates the current round without asking any further edges. -/
  | stop {seen : Finset (Finset ℕ)} : VertexOnlineRound r k κ seen
  /-- Queries Painter on the edge `insert r base` for a fresh `(k - 1)`-subset `base ⊆ range r`,
  branching on the assigned color in `κ`. -/
  | ask {seen : Finset (Finset ℕ)} (base : Finset ℕ) (hsub : base ⊆ range r)
      (hcard : base.card = k - 1) (hfresh : base ∉ seen)
      (next : κ → VertexOnlineRound r k κ (insert base seen)) : VertexOnlineRound r k κ seen

/-- Reindexes a round tree across an equality of round indices `h : r₁ = r₂`. -/
def VertexOnlineRound.castLength {r₁ r₂ k : ℕ} {κ : Type*} (h : r₁ = r₂)
    {seen : Finset (Finset ℕ)} : VertexOnlineRound r₁ k κ seen → VertexOnlineRound r₂ k κ seen
  | rnd => h ▸ rnd

@[simp] lemma VertexOnlineRound.castLength_rfl {r k : ℕ} {κ : Type*} {seen : Finset (Finset ℕ)}
    (rnd : VertexOnlineRound r k κ seen) : rnd.castLength rfl = rnd := rfl

@[simp] lemma VertexOnlineRound.castLength_eq_stop_iff {r₁ r₂ k : ℕ} {κ : Type*} (h : r₁ = r₂)
    {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r₁ k κ seen) :
    rnd.castLength h = .stop ↔ rnd = .stop := by subst h; rfl

/-- When fewer than `k - 1` prior vertices exist (`r < k - 1`), every `VertexOnlineRound` is
forced to be `.stop`. -/
theorem VertexOnlineRound.eq_stop_of_lt {r k : ℕ} {κ : Type*} {seen : Finset (Finset ℕ)}
    (h : r < k - 1) (rnd : VertexOnlineRound r k κ seen) : rnd = .stop := by
  cases rnd with
  | stop => rfl
  | ask _ hsub hcard _ _ =>
    have hle := card_le_card hsub
    rw [card_range, hcard] at hle; omega

/-- Pulls back a `VertexOnlineRound` along a color map `f : κ' → κ`. -/
def VertexOnlineRound.comapColors {r k : ℕ} {κ κ' : Type*} (f : κ' → κ) :
    ∀ {seen : Finset (Finset ℕ)}, VertexOnlineRound r k κ seen → VertexOnlineRound r k κ' seen
  | _, .stop => .stop
  | _, .ask base hsub hcard hfresh next =>
    .ask base hsub hcard hfresh fun c' ↦ (next (f c')).comapColors f

@[simp] lemma VertexOnlineRound.comapColors_stop {r k : ℕ} {κ κ' : Type*} (f : κ' → κ)
    {seen : Finset (Finset ℕ)} :
    (VertexOnlineRound.stop (r := r) (k := k) (κ := κ) (seen := seen)).comapColors f = .stop :=
  rfl

@[simp] lemma VertexOnlineRound.comapColors_ask {r k : ℕ} {κ κ' : Type*} (f : κ' → κ)
    {seen : Finset (Finset ℕ)} (base : Finset ℕ) (hsub : base ⊆ range r)
    (hcard : base.card = k - 1) (hfresh : base ∉ seen)
    (next : κ → VertexOnlineRound r k κ (insert base seen)) :
    (VertexOnlineRound.ask base hsub hcard hfresh next).comapColors f =
      .ask base hsub hcard hfresh fun c' ↦ (next (f c')).comapColors f := rfl

@[simp] lemma VertexOnlineRound.comapColors_eq_stop_iff {r k : ℕ} {κ κ' : Type*} (f : κ' → κ)
    {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r k κ seen) :
    rnd.comapColors f = .stop ↔ rnd = .stop := by
  cases rnd <;> simp [VertexOnlineRound.comapColors]

/-- An adaptive Builder strategy in the `k`-uniform `κ`-color vertex online Ramsey game, mapping
the chronological list `past` of round histories `(base, color)` to a round tree on
`Finset.range past.length`. -/
abbrev VertexOnlineStrategy (k : ℕ) (κ : Type*) : Type _ :=
  (past : List (List (Finset ℕ × κ))) → VertexOnlineRound past.length k κ ∅

/-- Transports a `k`-uniform Builder strategy along a color map `f : κ' → κ`. -/
def VertexOnlineStrategy.comapColors {k : ℕ} {κ κ' : Type*} (f : κ' → κ)
    (B : VertexOnlineStrategy k κ) : VertexOnlineStrategy k κ' := fun past' ↦
  ((B (past'.map (List.map (Prod.map id f)))).comapColors f).castLength (List.length_map ..)

@[simp] lemma VertexOnlineStrategy.comapColors_apply {k : ℕ} {κ κ' : Type*} (f : κ' → κ)
    (B : VertexOnlineStrategy k κ) (past' : List (List (Finset ℕ × κ'))) :
    B.comapColors f past' =
      ((B (past'.map (List.map (Prod.map id f)))).comapColors f).castLength
        (List.length_map ..) := rfl

/-- Legality predicate for a `k`-uniform Builder strategy: in every round `r = past.length` with
`k ≤ r + 1` (i.e., once at least `k` vertices are present), Builder must build at least one new
edge (`B past ≠ .stop`), while every `.ask` node already enforces `base.card = k - 1`,
`base ⊆ Finset.range r`, and `base ∉ seen`. -/
def IsLegalVertexOnlineStrategy (k : ℕ) {κ : Type*} (B : VertexOnlineStrategy k κ) : Prop :=
  ∀ past, k ≤ past.length + 1 → B past ≠ .stop

/-- Definitional unfolding of `Finset.IsLegalVertexOnlineStrategy`. -/
lemma isLegalVertexOnlineStrategy_def (k : ℕ) {κ : Type*} (B : VertexOnlineStrategy k κ) :
    IsLegalVertexOnlineStrategy k B = (∀ past, k ≤ past.length + 1 → B past ≠ .stop) := by rfl

/-- Characterization of `Finset.IsLegalVertexOnlineStrategy`. -/
@[simp, grind =]
lemma isLegalVertexOnlineStrategy_iff {k : ℕ} {κ : Type*} {B : VertexOnlineStrategy k κ} :
    IsLegalVertexOnlineStrategy k B ↔ ∀ past, k ≤ past.length + 1 → B past ≠ .stop := by rfl

/-- Legality is preserved under `VertexOnlineStrategy.comapColors`. -/
lemma IsLegalVertexOnlineStrategy.comapColors {k : ℕ} {κ κ' : Type*} (f : κ' → κ)
    {B : VertexOnlineStrategy k κ} (hB : IsLegalVertexOnlineStrategy k B) :
    IsLegalVertexOnlineStrategy k (B.comapColors f) := fun past' hp hstop ↦ by
  simp only [VertexOnlineStrategy.comapColors_apply, VertexOnlineRound.castLength_eq_stop_iff,
    VertexOnlineRound.comapColors_eq_stop_iff] at hstop
  exact hB _ (by simpa using hp) hstop

end Strategies

/-! ### 2. Adaptive Painters, Monochromatic Cliques, and Game Execution -/

section GameExecution

/-- An adaptive Painter in the `κ`-color vertex online Ramsey game, assigning a color in `κ` to
each newly built edge given the chronological list of previously colored `(edge, color)` pairs. -/
abbrev OnlinePainter (κ : Type*) : Type _ :=
  List (Finset ℕ × κ) → Finset ℕ → κ

/-- Converts a static `k`-uniform coloring `c` on `Fin V` into an adaptive `OnlinePainter` by
evaluating `c` on `k`-element subsets of `Finset.range V` and returning `defaultColor` otherwise. -/
def OnlinePainter.ofColoring {V : ℕ} (k : ℕ) {κ : Type*} (defaultColor : κ)
    (c : {e : Finset (Fin V) // e.card = k} → κ) : OnlinePainter κ :=
  fun _ e ↦
    if h : e ⊆ range V ∧ e.card = k then
      let e' : Finset (Fin V) :=
        e.attach.map ⟨fun x ↦ ⟨x.val, mem_range.mp (h.1 x.property)⟩,
          fun _ _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩
      c ⟨e', (card_map _).trans (card_attach.trans h.2)⟩
    else defaultColor

/-- Definitional unfolding of `Finset.OnlinePainter.ofColoring`. -/
lemma OnlinePainter.ofColoring_def {V : ℕ} (k : ℕ) {κ : Type*} (defaultColor : κ)
    (c : {e : Finset (Fin V) // e.card = k} → κ) :
    OnlinePainter.ofColoring k defaultColor c = fun _ e ↦
      if h : e ⊆ range V ∧ e.card = k then
        c ⟨e.attach.map ⟨fun x ↦ ⟨x.val, mem_range.mp (h.1 x.property)⟩,
          fun _ _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩, (card_map _).trans (card_attach.trans h.2)⟩
      else defaultColor := by rfl

/-- Evaluation of `Finset.OnlinePainter.ofColoring` on a `k`-subset `e ⊆ Finset.range V`. -/
lemma OnlinePainter.ofColoring_apply {V k : ℕ} {κ : Type*} (defaultColor : κ)
    (c : {e : Finset (Fin V) // e.card = k} → κ) (edges : List (Finset ℕ × κ))
    {e : Finset ℕ} (he : e ⊆ range V) (hk : e.card = k) :
    OnlinePainter.ofColoring k defaultColor c edges e =
      c ⟨e.attach.map ⟨fun x ↦ ⟨x.val, mem_range.mp (he x.property)⟩,
        fun _ _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩,
        (card_map _).trans (card_attach.trans hk)⟩ := by simp [OnlinePainter.ofColoring, he, hk]

/-- Evaluation of `Finset.OnlinePainter.ofColoring` on the `Fin.val` image of `e' : Finset (Fin V)`
with `e'.card = k`. -/
@[simp, grind =]
lemma OnlinePainter.ofColoring_map_val {V k : ℕ} {κ : Type*} (defaultColor : κ)
    (c : {e : Finset (Fin V) // e.card = k} → κ) (edges : List (Finset ℕ × κ))
    {e' : Finset (Fin V)} (he' : e'.card = k) :
    OnlinePainter.ofColoring k defaultColor c edges (e'.map ⟨Fin.val, Fin.val_injective⟩) =
      c ⟨e', he'⟩ := by
  have hsub : e'.map ⟨Fin.val, Fin.val_injective⟩ ⊆ range V := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨y, _, rfl⟩; exact mem_range.mpr y.isLt
  rw [OnlinePainter.ofColoring_apply defaultColor c edges hsub ((card_map _).trans he')]
  congr 1; ext x
  simp only [mem_map, mem_attach, true_and, Subtype.exists, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hax⟩ ↦ (Fin.ext (congrArg Fin.val hax)) ▸ hy,
    fun hx ↦ ⟨x.val, ⟨x, hx, rfl⟩, Fin.ext rfl⟩⟩

/-- Outside `Finset.range V` or away from cardinality `k`, `OnlinePainter.ofColoring` returns
`defaultColor`. -/
@[simp] lemma OnlinePainter.ofColoring_apply_of_not {V k : ℕ} {κ : Type*} (defaultColor : κ)
    (c : {e : Finset (Fin V) // e.card = k} → κ) (edges : List (Finset ℕ × κ))
    {e : Finset ℕ} (h : ¬ (e ⊆ range V ∧ e.card = k)) :
    OnlinePainter.ofColoring k defaultColor c edges e = defaultColor := by
  simp [OnlinePainter.ofColoring, h]

/-- Predicate asserting that `edges` contains all `k`-element subsets of some `t c`-element
subset `S ⊆ Finset.range n` in color `c : κ`. -/
def HasMonoClique (k : ℕ) {κ : Type*} (t : κ → ℕ) (n : ℕ)
    (edges : List (Finset ℕ × κ)) : Prop :=
  ∃ (c : κ) (S : Finset ℕ),
    S ⊆ range n ∧ S.card = t c ∧ ∀ e : Finset ℕ, e.card = k → e ⊆ S → (e, c) ∈ edges

/-- Definitional unfolding of `Finset.HasMonoClique`. -/
lemma hasMonoClique_def (k : ℕ) {κ : Type*} (t : κ → ℕ) (n : ℕ) (edges : List (Finset ℕ × κ)) :
    HasMonoClique k t n edges =
      (∃ (c : κ) (S : Finset ℕ),
        S ⊆ range n ∧ S.card = t c ∧ ∀ e : Finset ℕ, e.card = k → e ⊆ S → (e, c) ∈ edges) := by rfl

/-- Characterization of `Finset.HasMonoClique`. -/
@[simp, grind =]
lemma hasMonoClique_iff {k n : ℕ} {κ : Type*} {t : κ → ℕ} {edges : List (Finset ℕ × κ)} :
    HasMonoClique k t n edges ↔
      ∃ (c : κ) (S : Finset ℕ),
        S ⊆ range n ∧ S.card = t c ∧ ∀ e : Finset ℕ, e.card = k → e ⊆ S → (e, c) ∈ edges := by rfl

/-- `HasMonoClique` is monotone in the vertex bound `n`. -/
lemma HasMonoClique.mono_verts {k n m : ℕ} {κ : Type*} {t : κ → ℕ}
    {edges : List (Finset ℕ × κ)} (h : HasMonoClique k t n edges) (hnm : n ≤ m) :
    HasMonoClique k t m edges :=
  let ⟨c, S, hSsub, hScard, hSedges⟩ := h
  ⟨c, S, hSsub.trans (range_mono hnm), hScard, hSedges⟩

/-- If every recorded edge lies inside `Finset.range n` and `1 ≤ k ≤ t c`, any monochromatic
clique in `Finset.range m` already lies inside `Finset.range n`. -/
theorem hasMonoClique_of_subset_range {k m n : ℕ} {κ : Type*} {t : κ → ℕ}
    {edges : List (Finset ℕ × κ)} (hk : 1 ≤ k) (ht : ∀ c, k ≤ t c)
    (hsub : ∀ p ∈ edges, p.1 ⊆ range n) (hm : HasMonoClique k t m edges) :
    HasMonoClique k t n edges := by
  rcases hm with ⟨c, S, _, hScard, hSedges⟩
  refine ⟨c, S, fun x hxS ↦ ?_, hScard, hSedges⟩
  obtain ⟨b, hbsub, hbcard⟩ := exists_subset_card_eq
    (by have := card_erase_of_mem hxS; have := ht c; omega : k - 1 ≤ (S.erase x).card)
  have hcard : (insert x b).card = k := by
    rw [card_insert_of_notMem fun h ↦ (mem_erase.mp (hbsub h)).1 rfl, hbcard]; omega
  have hinc : insert x b ⊆ S := insert_subset_iff.mpr ⟨hxS, hbsub.trans (erase_subset _ _)⟩
  exact hsub _ (hSedges _ hcard hinc) (mem_insert_self x b)

/-- `HasMonoClique` is monotone under extending the colored edge list `edges`. -/
lemma HasMonoClique.mono_edges {k n : ℕ} {κ : Type*} {t : κ → ℕ}
    {edges₁ edges₂ : List (Finset ℕ × κ)} (h : HasMonoClique k t n edges₁)
    (hsub : edges₁ ⊆ edges₂) : HasMonoClique k t n edges₂ :=
  let ⟨c, S, hSsub, hScard, hSedges⟩ := h
  ⟨c, S, hSsub, hScard, fun e hek heS ↦ hsub (hSedges e hek heS)⟩

/-- `HasMonoClique` is antitone in the target-size tuple `t`. -/
lemma HasMonoClique.mono_target {k n : ℕ} {κ : Type*} {t t' : κ → ℕ}
    {edges : List (Finset ℕ × κ)} (h : HasMonoClique k t n edges) (hle : ∀ c, t' c ≤ t c) :
    HasMonoClique k t' n edges := by
  rcases h with ⟨c, S, hSsub, hScard, hSedges⟩
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq ((hle c).trans_eq hScard.symm)
  exact ⟨c, T, hTS.trans hSsub, hTcard, fun e hek heT ↦ hSedges e hek (heT.trans hTS)⟩

/-- Transporting `HasMonoClique` along a color bijection `σ : κ' ≃ κ`. -/
lemma hasMonoClique_map_colors_iff {k n : ℕ} {κ κ' : Type*} (σ : κ' ≃ κ)
    {t : κ → ℕ} {edges' : List (Finset ℕ × κ')} :
    HasMonoClique k t n (edges'.map (Prod.map id σ)) ↔ HasMonoClique k (t ∘ σ) n edges' :=
  ⟨fun ⟨c, S, hSsub, hScard, hSedges⟩ ↦ ⟨σ.symm c, S, hSsub, by simp [hScard], fun e hek heS ↦ by
      obtain ⟨⟨e', c'⟩, hmem, hpeq⟩ := List.mem_map.mp (hSedges e hek heS)
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨rfl, rfl⟩; simpa using hmem⟩,
    fun ⟨c', S, hSsub, hScard, hSedges⟩ ↦ ⟨σ c', S, hSsub, hScard, fun e hek heS ↦
      List.mem_map.mpr ⟨(e, c'), hSedges e hek heS, rfl⟩⟩⟩

/-- Outcome of playing the vertex online Ramsey game: the number of vertices `verts` revealed when
the game terminates, the chronological list `edges` of colored edges built, and `won` indicating
whether Builder forced a monochromatic target clique. -/
@[ext]
structure VertexOnlineOutcome (κ : Type*) where
  /-- Number of revealed vertices `Finset.range verts` used when the game ends. -/
  verts : ℕ
  /-- Chronological list of `(edge, color)` pairs constructed during the game. -/
  edges : List (Finset ℕ × κ)
  /-- Whether Builder forced a monochromatic target clique within the vertex bound. -/
  won : Bool

/-- Executes a single round tree `round : VertexOnlineRound r k κ seen` at vertex `r` against
Painter `P`, returning `(edges', cur', won')` where `edges'` is the updated global colored-edge
list, `cur'` is the round's chronological list of `(base, color)` queries, and `won'` records
whether a monochromatic clique appeared during this round. -/
noncomputable def playVertexOnlineRound (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) (r : ℕ) :
    ∀ {seen : Finset (Finset ℕ)}, VertexOnlineRound r k κ seen →
      List (Finset ℕ × κ) → List (Finset ℕ × κ) → List (Finset ℕ × κ) × List (Finset ℕ × κ) × Bool
  | _, .stop, edges, cur => (edges, cur, false)
  | _, .ask base _ _ _ next, edges, cur =>
    let e := insert r base; let c := P edges e
    let edges' := edges ++ [(e, c)]; let cur' := cur ++ [(base, c)]
    let _inst : Decidable (HasMonoClique k t (r + 1) edges') := Classical.propDecidable _
    if HasMonoClique k t (r + 1) edges' then (edges', cur', true)
    else playVertexOnlineRound k t P r (next c) edges' cur'

@[simp] lemma playVertexOnlineRound_stop {k r : ℕ} {κ : Type*} (t : κ → ℕ) (P : OnlinePainter κ)
    {seen : Finset (Finset ℕ)} (edges cur : List (Finset ℕ × κ)) :
    playVertexOnlineRound k t P r (.stop : VertexOnlineRound r k κ seen) edges cur =
      (edges, cur, false) := rfl

lemma playVertexOnlineRound_ask {k r : ℕ} {κ : Type*} (t : κ → ℕ) (P : OnlinePainter κ)
    {seen : Finset (Finset ℕ)} (base : Finset ℕ) (hsub : base ⊆ range r)
    (hcard : base.card = k - 1) (hfresh : base ∉ seen)
    (next : κ → VertexOnlineRound r k κ (insert base seen)) (edges cur : List (Finset ℕ × κ)) :
    playVertexOnlineRound k t P r (.ask base hsub hcard hfresh next) edges cur =
      (let e := insert r base; let c := P edges e
      let edges' := edges ++ [(e, c)]; let cur' := cur ++ [(base, c)]
      let _inst : Decidable (HasMonoClique k t (r + 1) edges') := Classical.propDecidable _
      if HasMonoClique k t (r + 1) edges' then (edges', cur', true)
      else playVertexOnlineRound k t P r (next c) edges' cur') := rfl

lemma playVertexOnlineRound_castLength {k r₁ r₂ : ℕ} {κ : Type*} (t : κ → ℕ) (P : OnlinePainter κ)
    (h : r₁ = r₂) {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r₁ k κ seen)
    (edges cur : List (Finset ℕ × κ)) :
    playVertexOnlineRound k t P r₂ (rnd.castLength h) edges cur =
      playVertexOnlineRound k t P r₁ rnd edges cur := by subst h; rfl

/-- Multi-round auxiliary loop executing `rem` remaining rounds starting from chronological
round-history `past` and global edge list `edges`. -/
noncomputable def playVertexOnlineAux (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) :
    ℕ → List (List (Finset ℕ × κ)) → List (Finset ℕ × κ) → VertexOnlineOutcome κ
  | 0, past, edges => { verts := past.length, edges := edges, won := false }
  | rem + 1, past, edges =>
    let _inst : Decidable (HasMonoClique k t (past.length + 1) edges) := Classical.propDecidable _
    if HasMonoClique k t (past.length + 1) edges then
      { verts := past.length + 1, edges := edges, won := true }
    else
      let res := playVertexOnlineRound k t P past.length (B past) edges []
      if res.2.2 then { verts := past.length + 1, edges := res.1, won := true }
      else playVertexOnlineAux k t B P rem (past ++ [res.2.1]) res.1

@[simp] lemma playVertexOnlineAux_zero (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ)
    (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)) :
    playVertexOnlineAux k t B P 0 past edges =
      { verts := past.length, edges := edges, won := false } := rfl

lemma playVertexOnlineAux_succ (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) (rem : ℕ)
    (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)) :
    playVertexOnlineAux k t B P (rem + 1) past edges =
      (let _inst : Decidable (HasMonoClique k t (past.length + 1) edges) :=
        Classical.propDecidable _
      if HasMonoClique k t (past.length + 1) edges then
        { verts := past.length + 1, edges := edges, won := true }
      else
        let res := playVertexOnlineRound k t P past.length (B past) edges []
        if res.2.2 then { verts := past.length + 1, edges := res.1, won := true }
        else playVertexOnlineAux k t B P rem (past ++ [res.2.1]) res.1) := rfl

/-- Plays up to `V` rounds (`r = 0, ..., V - 1`) of the `k`-uniform `κ`-color vertex online
Ramsey game with target sizes `t`, Builder strategy `B`, and Painter `P`. -/
noncomputable def playVertexOnlineGame (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) (V : ℕ) : VertexOnlineOutcome κ :=
  let _inst : Decidable (HasMonoClique k t 0 []) := Classical.propDecidable _
  if HasMonoClique k t 0 [] then { verts := 0, edges := [], won := true }
  else playVertexOnlineAux k t B P V [] []

/-- Definitional unfolding of `Finset.playVertexOnlineGame`. -/
lemma playVertexOnlineGame_def (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) (V : ℕ) :
    playVertexOnlineGame k t B P V =
      (let _inst : Decidable (HasMonoClique k t 0 []) := Classical.propDecidable _
      if HasMonoClique k t 0 [] then { verts := 0, edges := [], won := true }
      else playVertexOnlineAux k t B P V [] []) := by rfl

@[simp] lemma playVertexOnlineGame_zero (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) :
    (playVertexOnlineGame k t B P 0).verts = 0 ∧ (playVertexOnlineGame k t B P 0).edges = [] := by
  rw [playVertexOnlineGame_def]; split_ifs <;> simp

lemma playVertexOnlineRound_prefix (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r k κ seen)
    (edges cur : List (Finset ℕ × κ)) :
    edges <+: (playVertexOnlineRound k t P r rnd edges cur).1 ∧
      cur <+: (playVertexOnlineRound k t P r rnd edges cur).2.1 := by
  induction rnd generalizing edges cur with
  | stop => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | ask base _ _ _ next ih =>
    rw [playVertexOnlineRound_ask]; dsimp only
    split_ifs <;> [exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩;
      exact (fun h ↦ ⟨(List.prefix_append _ _).trans h.1, (List.prefix_append _ _).trans h.2⟩)
        (ih _ _ _)]

lemma playVertexOnlineRound_length_gt_of_ne_stop {k r : ℕ} {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) {seen : Finset (Finset ℕ)} {rnd : VertexOnlineRound r k κ seen}
    (hne : rnd ≠ .stop) (edges cur : List (Finset ℕ × κ)) :
    edges.length < (playVertexOnlineRound k t P r rnd edges cur).1.length := by
  cases rnd with
  | stop => exact absurd rfl hne
  | ask base _ _ _ next =>
    rw [playVertexOnlineRound_ask]; dsimp only; split_ifs
    · simp
    · have hlen := (playVertexOnlineRound_prefix k r t P (next (P edges (insert r base)))
        (edges ++ [(insert r base, P edges (insert r base))])
        (cur ++ [(base, P edges (insert r base))])).1.length_le
      simp only [List.length_append, List.length_singleton] at hlen; omega

lemma playVertexOnlineRound_subset {k r : ℕ} {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r k κ seen)
    (edges cur : List (Finset ℕ × κ)) (hsub : ∀ p ∈ edges, p.1 ⊆ range (r + 1)) :
    ∀ p ∈ (playVertexOnlineRound k t P r rnd edges cur).1, p.1 ⊆ range (r + 1) := by
  induction rnd generalizing edges cur with
  | stop => exact hsub
  | ask base hbase_sub _ _ _ ih =>
    rw [playVertexOnlineRound_ask]; dsimp only
    have hsub' : ∀ p ∈ edges ++ [(insert r base, P edges (insert r base))],
        p.1 ⊆ range (r + 1) := fun p hp ↦ (List.mem_append.mp hp).elim (hsub p) fun hm ↦ by
      rw [List.mem_singleton.mp hm]
      exact insert_subset_iff.mpr
        ⟨mem_range.mpr (Nat.lt_succ_self _), hbase_sub.trans (range_mono (Nat.le_succ _))⟩
    split_ifs <;> [exact hsub'; exact ih _ _ _ hsub']

private lemma playVertexOnlineRound_won_hasMonoClique (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r k κ seen)
    (edges cur : List (Finset ℕ × κ))
    (hwon : (playVertexOnlineRound k t P r rnd edges cur).2.2 = true) :
    HasMonoClique k t (r + 1) (playVertexOnlineRound k t P r rnd edges cur).1 := by
  induction rnd generalizing edges cur with
  | stop => simp at hwon
  | ask _ _ _ _ _ ih =>
    rw [playVertexOnlineRound_ask] at hwon ⊢; dsimp only at hwon ⊢
    split_ifs at hwon ⊢ with hmono <;> [exact hmono; exact ih _ _ _ hwon]

private lemma playVertexOnlineRound_not_won_not_hasMonoClique (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r k κ seen)
    (edges cur : List (Finset ℕ × κ)) (hinit : ¬ HasMonoClique k t (r + 1) edges)
    (hnwon : (playVertexOnlineRound k t P r rnd edges cur).2.2 = false) :
    ¬ HasMonoClique k t (r + 1) (playVertexOnlineRound k t P r rnd edges cur).1 := by
  induction rnd generalizing edges cur with
  | stop => simpa using hinit
  | ask _ _ _ _ _ ih =>
    rw [playVertexOnlineRound_ask] at hnwon ⊢; dsimp only at hnwon ⊢
    split_ifs at hnwon ⊢ with hmono; exact ih _ _ _ hmono hnwon

private lemma playVertexOnlineRound_edges_inv (k r : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : OnlinePainter κ) {seen : Finset (Finset ℕ)} (rnd : VertexOnlineRound r k κ seen)
    (edges cur : List (Finset ℕ × κ))
    (hsub : ∀ p ∈ edges, p.1 ⊆ range (r + 1)) (hcard : ∀ p ∈ edges, p.1.card = k - 1 + 1)
    (hnodup : (edges.map Prod.fst).Nodup) (hseen : ∀ p ∈ edges, r ∈ p.1 → p.1.erase r ∈ seen)
    (hcol : ∀ p ∈ edges, ∃ edges₀, edges₀ <+: edges ∧ p.2 = P edges₀ p.1) :
    let res := playVertexOnlineRound k t P r rnd edges cur
    (∀ p ∈ res.1, p.1 ⊆ range (r + 1)) ∧ (∀ p ∈ res.1, p.1.card = k - 1 + 1) ∧
      (res.1.map Prod.fst).Nodup ∧
      (∀ p ∈ res.1, ∃ edges₀, edges₀ <+: res.1 ∧ p.2 = P edges₀ p.1) := by
  revert hseen; induction rnd generalizing edges cur with
  | stop => intro _; exact ⟨hsub, hcard, hnodup, hcol⟩
  | ask base hbase_sub hbase_card hfresh next ih =>
    intro hseen; rw [playVertexOnlineRound_ask]; dsimp only
    set e := insert r base; set c := P edges e; set edges' := edges ++ [(e, c)]
    have hr_notin : r ∉ base := fun h ↦ (mem_range.mp (hbase_sub h)).ne rfl
    have he_notin : e ∉ edges.map Prod.fst := fun hmem ↦ by
      rcases List.mem_map.mp hmem with ⟨p, hp_mem, hpe⟩
      have h_er := hseen p hp_mem (hpe ▸ mem_insert_self r base)
      rw [hpe, erase_insert hr_notin] at h_er; exact hfresh h_er
    have hsub' : ∀ p ∈ edges', p.1 ⊆ range (r + 1) := fun p hp ↦
      (List.mem_append.mp hp).elim (hsub p) fun hm ↦ by
        rw [List.mem_singleton.mp hm]
        exact insert_subset_iff.mpr
          ⟨mem_range.mpr (Nat.lt_succ_self _), hbase_sub.trans (range_mono (Nat.le_succ _))⟩
    have hcard' : ∀ p ∈ edges', p.1.card = k - 1 + 1 := fun p hp ↦
      (List.mem_append.mp hp).elim (hcard p) fun hm ↦ by
        rw [List.mem_singleton.mp hm, card_insert_of_notMem hr_notin, hbase_card]
    have hnodup' : (edges'.map Prod.fst).Nodup := by
      rw [List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton e, fun a ha b hb h ↦
        he_notin (by rw [List.mem_singleton.mp hb] at h; subst h; exact ha)⟩
    have hcol' : ∀ p ∈ edges', ∃ edges₀, edges₀ <+: edges' ∧ p.2 = P edges₀ p.1 := fun p hp ↦
      (List.mem_append.mp hp).elim
        (fun h ↦ let ⟨e₀, hp₀, hc₀⟩ := hcol p h; ⟨e₀, hp₀.trans (List.prefix_append _ _), hc₀⟩)
        (fun h ↦ by rw [List.mem_singleton.mp h]; exact ⟨edges, List.prefix_append _ _, rfl⟩)
    split_ifs
    · exact ⟨hsub', hcard', hnodup', hcol'⟩
    · exact ih c edges' (cur ++ [(base, c)]) hsub' hcard' hnodup' hcol' fun p hp hrp ↦
        (List.mem_append.mp hp).elim (fun h ↦ mem_insert_of_mem (hseen p h hrp)) fun h ↦ by
          rw [List.mem_singleton.mp h]; simp [e, erase_insert hr_notin]

private lemma playVertexOnlineAux_inv (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) :
    ∀ (rem : ℕ) (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)),
      ¬ HasMonoClique k t past.length edges → (∀ p ∈ edges, p.1 ⊆ range past.length) →
      (∀ p ∈ edges, p.1.card = k - 1 + 1) → (edges.map Prod.fst).Nodup →
      (∀ p ∈ edges, ∃ edges₀, edges₀ <+: edges ∧ p.2 = P edges₀ p.1) →
      let out := playVertexOnlineAux k t B P rem past edges
      out.verts ≤ past.length + rem ∧ (out.won = true → HasMonoClique k t out.verts out.edges) ∧
        (out.won = false →
          out.verts = past.length + rem ∧ ¬ HasMonoClique k t out.verts out.edges) ∧
        edges <+: out.edges ∧ (∀ p ∈ out.edges, p.1 ⊆ range out.verts ∧ p.1.card = k - 1 + 1) ∧
        (out.edges.map Prod.fst).Nodup ∧
        (∀ p ∈ out.edges, ∃ edges₀, edges₀ <+: out.edges ∧ p.2 = P edges₀ p.1) := by
  intro rem; induction rem with
  | zero =>
    intro past edges hm hs hc hn hcol; rw [playVertexOnlineAux_zero]; dsimp only
    exact ⟨by omega, fun h ↦ by simp at h, fun _ ↦ ⟨by omega, hm⟩, List.prefix_rfl,
      fun p hp ↦ ⟨hs p hp, hc p hp⟩, hn, hcol⟩
  | succ rem ih =>
    intro past edges hm hs hc hn hcol; rw [playVertexOnlineAux_succ]; dsimp only
    split_ifs with hstart hres
    · exact ⟨by dsimp only; omega, fun _ ↦ hstart, fun h ↦ by simp at h, List.prefix_rfl,
        fun p hp ↦ ⟨(hs p hp).trans (range_mono (Nat.le_succ _)), hc p hp⟩, hn, hcol⟩
    all_goals
      have hinv := playVertexOnlineRound_edges_inv k past.length t P (B past) edges []
        (fun p hp ↦ (hs p hp).trans (range_mono (Nat.le_succ _))) hc hn
        (fun p hp hr ↦ False.elim ((Nat.lt_irrefl _) (mem_range.mp (hs p hp hr)))) hcol
      have hpref := (playVertexOnlineRound_prefix k past.length t P (B past) edges []).1
    · exact ⟨by dsimp only; omega,
        fun _ ↦ playVertexOnlineRound_won_hasMonoClique k past.length t P (B past) edges [] hres,
        fun h ↦ by simp at h, hpref, fun p hp ↦ ⟨hinv.1 p hp, hinv.2.1 p hp⟩,
        hinv.2.2.1, hinv.2.2.2⟩
    · have hno : ¬ HasMonoClique k t
          (past ++ [(playVertexOnlineRound k t P past.length (B past) edges []).2.1]).length
          (playVertexOnlineRound k t P past.length (B past) edges []).1 := by
        rw [List.length_append, List.length_singleton]
        exact playVertexOnlineRound_not_won_not_hasMonoClique k past.length t P (B past) edges []
          hstart (Bool.eq_false_iff.mpr hres)
      have hih := ih _ _ hno (fun p hp ↦ by simpa only [List.length_append, List.length_cons,
          List.length_nil, zero_add] using hinv.1 p hp) hinv.2.1 hinv.2.2.1 hinv.2.2.2
      rw [List.length_append, List.length_singleton] at hih
      exact ⟨by omega, hih.2.1, fun hf ↦ ⟨by have := hih.2.2.1 hf; omega, (hih.2.2.1 hf).2⟩,
        hpref.trans hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2⟩

private lemma playVertexOnlineGame_inv (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) (V : ℕ) :
    let out := playVertexOnlineGame k t B P V
    out.verts ≤ V ∧ (out.won = true → HasMonoClique k t out.verts out.edges) ∧
      (out.won = false → out.verts = V ∧ ¬ HasMonoClique k t V out.edges) ∧
      (∀ p ∈ out.edges, p.1 ⊆ range out.verts ∧ p.1.card = k - 1 + 1) ∧
      (out.edges.map Prod.fst).Nodup ∧
      (∀ p ∈ out.edges, ∃ edges₀, edges₀ <+: out.edges ∧ p.2 = P edges₀ p.1) := by
  rw [playVertexOnlineGame_def]; dsimp only; split_ifs with h0
  · exact ⟨Nat.zero_le V, fun _ ↦ h0, fun h ↦ by simp at h, fun _ hp ↦ by simp at hp,
      List.nodup_nil, fun _ hp ↦ by simp at hp⟩
  · have haux := playVertexOnlineAux_inv k t B P V [] [] h0 (fun _ hp ↦ by simp at hp)
      (fun _ hp ↦ by simp at hp) List.nodup_nil (fun _ hp ↦ by simp at hp)
    simp only [List.length_nil, Nat.zero_add] at haux
    exact ⟨haux.1, haux.2.1, fun hf ↦ let ⟨hv, hm⟩ := haux.2.2.1 hf; ⟨hv, by rwa [hv] at hm⟩,
      haux.2.2.2.2.1, haux.2.2.2.2.2.1, haux.2.2.2.2.2.2⟩

/-- `playVertexOnlineGame` never reveals more than `V` vertices. -/
theorem playVertexOnlineGame_le_verts (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) (V : ℕ) :
    (playVertexOnlineGame k t B P V).verts ≤ V := (playVertexOnlineGame_inv k t B P V).1

/-- When `playVertexOnlineGame` terminates with `won = true`, `edges` contains a monochromatic
target clique in `Finset.range out.verts`. -/
theorem playVertexOnlineGame_won_hasMonoClique {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ}
    (hwon : (playVertexOnlineGame k t B P V).won = true) :
    HasMonoClique k t (playVertexOnlineGame k t B P V).verts
      (playVertexOnlineGame k t B P V).edges := (playVertexOnlineGame_inv k t B P V).2.1 hwon

/-- When `playVertexOnlineGame` terminates with `won = false`, all `V` rounds completed without
producing a monochromatic target clique. -/
theorem playVertexOnlineGame_not_won_not_hasMonoClique {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ}
    (hnwon : (playVertexOnlineGame k t B P V).won = false) :
    (playVertexOnlineGame k t B P V).verts = V ∧
      ¬ HasMonoClique k t V (playVertexOnlineGame k t B P V).edges :=
  (playVertexOnlineGame_inv k t B P V).2.2.1 hnwon

/-- Every edge built during `playVertexOnlineGame` is a subset of `Finset.range out.verts`. -/
theorem playVertexOnlineGame_edges_subset {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ} {e : Finset ℕ} {c : κ}
    (he : (e, c) ∈ (playVertexOnlineGame k t B P V).edges) :
    e ⊆ range (playVertexOnlineGame k t B P V).verts :=
  ((playVertexOnlineGame_inv k t B P V).2.2.2.1 (e, c) he).1

/-- For `1 ≤ k`, every edge built during `playVertexOnlineGame` has cardinality `k`. -/
theorem playVertexOnlineGame_edges_card {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ} (hk : 1 ≤ k)
    {e : Finset ℕ} {c : κ} (he : (e, c) ∈ (playVertexOnlineGame k t B P V).edges) :
    e.card = k := by
  have h := ((playVertexOnlineGame_inv k t B P V).2.2.2.1 (e, c) he).2; rw [h]; omega

/-- No edge is built twice during `playVertexOnlineGame`. -/
theorem playVertexOnlineGame_edges_nodup (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) (V : ℕ) :
    ((playVertexOnlineGame k t B P V).edges.map Prod.fst).Nodup :=
  (playVertexOnlineGame_inv k t B P V).2.2.2.2.1

/-- Every colored edge `(e, c)` recorded in `playVertexOnlineGame` received color `c = P edges₀ e`
for some prefix `edges₀` of `out.edges`. -/
theorem playVertexOnlineGame_edges_mem_color {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ} {e : Finset ℕ} {c : κ}
    (he : (e, c) ∈ (playVertexOnlineGame k t B P V).edges) :
    ∃ edges₀, edges₀ <+: (playVertexOnlineGame k t B P V).edges ∧ c = P edges₀ e :=
  (playVertexOnlineGame_inv k t B P V).2.2.2.2.2 (e, c) he

/-- For `1 ≤ k`, `playVertexOnlineGame` builds at most `V.choose k` edges. -/
theorem playVertexOnlineGame_edges_length_le_choose {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ} (hk : 1 ≤ k) :
    (playVertexOnlineGame k t B P V).edges.length ≤ V.choose k := by
  classical
  have hnodup := playVertexOnlineGame_edges_nodup k t B P V
  have hverts := playVertexOnlineGame_le_verts k t B P V
  calc (playVertexOnlineGame k t B P V).edges.length
      = ((playVertexOnlineGame k t B P V).edges.map Prod.fst).toFinset.card := by
        rw [← List.length_map, List.toFinset_card_of_nodup hnodup]
    _ ≤ ((range V).powersetCard k).card := card_le_card fun e he ↦ by
        rw [List.mem_toFinset, List.mem_map] at he; rcases he with ⟨⟨e', c⟩, hmem, rfl⟩
        exact mem_powersetCard.mpr
          ⟨(playVertexOnlineGame_edges_subset hmem).trans (range_mono hverts),
            playVertexOnlineGame_edges_card hk hmem⟩
    _ = V.choose k := by rw [card_powersetCard, card_range]

lemma playVertexOnlineAux_edges_prefix (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) :
    ∀ (rem : ℕ) (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)),
      edges <+: (playVertexOnlineAux k t B P rem past edges).edges ∧
        past.length ≤ (playVertexOnlineAux k t B P rem past edges).verts := by
  intro rem; induction rem with
  | zero => intro _ _; simp
  | succ rem ih =>
    intro past edges; rw [playVertexOnlineAux_succ]; dsimp only; split_ifs
    · exact ⟨List.prefix_rfl, Nat.le_succ _⟩
    · exact ⟨(playVertexOnlineRound_prefix k past.length t P (B past) edges []).1, Nat.le_succ _⟩
    · have hih := ih (past ++ [(playVertexOnlineRound k t P past.length (B past) edges []).2.1])
        (playVertexOnlineRound k t P past.length (B past) edges []).1
      rw [List.length_append, List.length_singleton] at hih
      exact ⟨(playVertexOnlineRound_prefix k past.length t P (B past) edges []).1.trans hih.1,
        (Nat.le_succ _).trans hih.2⟩

private lemma playVertexOnlineAux_add_one (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) :
    ∀ (rem : ℕ) (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)),
      ((playVertexOnlineAux k t B P rem past edges).won = true →
        playVertexOnlineAux k t B P (rem + 1) past edges =
          playVertexOnlineAux k t B P rem past edges) ∧
      (playVertexOnlineAux k t B P rem past edges).edges <+:
        (playVertexOnlineAux k t B P (rem + 1) past edges).edges := by
  intro rem; induction rem with
  | zero =>
    intro past edges; refine ⟨fun h ↦ by simp at h, ?_⟩
    simp only [playVertexOnlineAux_zero, playVertexOnlineAux_succ]; split_ifs
    · exact List.prefix_rfl
    all_goals exact (playVertexOnlineRound_prefix k past.length t P (B past) edges []).1
  | succ rem ih =>
    intro past edges; refine ⟨fun hwon ↦ ?_, ?_⟩
    · rw [playVertexOnlineAux_succ] at hwon
      rw [playVertexOnlineAux_succ, playVertexOnlineAux_succ]
      dsimp only at hwon ⊢; split_ifs at hwon ⊢ <;> [rfl; rfl; exact (ih _ _).1 hwon]
    · rw [playVertexOnlineAux_succ, playVertexOnlineAux_succ]; dsimp only; split_ifs <;>
        [exact List.prefix_rfl; exact List.prefix_rfl; exact (ih _ _).2]

/-- If `playVertexOnlineGame` already won within `V₁ ≤ V₂` vertices, extending the horizon to `V₂`
leaves the outcome unchanged. -/
theorem playVertexOnlineGame_eq_of_won_of_le {k V₁ V₂ : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ}
    (hwon : (playVertexOnlineGame k t B P V₁).won = true) (hV : V₁ ≤ V₂) :
    playVertexOnlineGame k t B P V₂ = playVertexOnlineGame k t B P V₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hV; induction d with
  | zero => rfl
  | succ d ih =>
    have hd := ih (Nat.le_add_right V₁ d); have hwon_d := hd ▸ hwon
    rw [← hd, playVertexOnlineGame_def, playVertexOnlineGame_def]; split_ifs
    · rfl
    · rw [playVertexOnlineGame_def] at hwon_d; split_ifs at hwon_d
      exact (playVertexOnlineAux_add_one k t B P (V₁ + d) [] []).1 hwon_d

/-- The chronological edge list built by `playVertexOnlineGame` is prefix-monotone in the vertex
horizon `V`. -/
theorem playVertexOnlineGame_monotone_edges {k V₁ V₂ : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} {P : OnlinePainter κ} (hV : V₁ ≤ V₂) :
    (playVertexOnlineGame k t B P V₁).edges <+: (playVertexOnlineGame k t B P V₂).edges := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hV; induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    refine (ih (Nat.le_add_right V₁ d)).trans ?_
    rw [playVertexOnlineGame_def, playVertexOnlineGame_def]; split_ifs <;>
      [exact List.prefix_rfl; exact (playVertexOnlineAux_add_one k t B P (V₁ + d) [] []).2]

/-- Static-coloring correspondence with explicit vertex bound `out.verts ≤ V'`: if Builder
wins against `OnlinePainter.ofColoring k d₀ c` (for `c` on `Fin V'`) with `out.verts ≤ V'`, then
`c` contains a monochromatic target clique in `Fin V'`. -/
theorem playVertexOnlineGame_ofColoring_of_verts_le {k V V' : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} (defaultColor : κ)
    (c : {e : Finset (Fin V') // e.card = k} → κ)
    (hwon : (playVertexOnlineGame k t B (OnlinePainter.ofColoring k defaultColor c) V).won =
      true)
    (hverts : (playVertexOnlineGame k t B (OnlinePainter.ofColoring k defaultColor c) V).verts ≤
      V') :
    ∃ (i : κ) (S : Finset (Fin V')), S.card = t i ∧ IsUniformMono k c i S := by
  obtain ⟨i, S₀, hS₀sub, hS₀card, hS₀edges⟩ :=
    hasMonoClique_iff.mp (playVertexOnlineGame_won_hasMonoClique hwon)
  have hS₀V : S₀ ⊆ range V' := hS₀sub.trans (range_mono hverts)
  let S : Finset (Fin V') := S₀.attach.map
    ⟨fun x ↦ ⟨x.val, mem_range.mp (hS₀V x.property)⟩, fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
  refine ⟨i, S, by rw [card_map, card_attach, hS₀card], isUniformMono_iff.mpr fun e hek heS ↦ ?_⟩
  let e₀ : Finset ℕ := e.map ⟨Fin.val, Fin.val_injective⟩
  have he₀_S₀ : e₀ ⊆ S₀ := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨y, hy, rfl⟩; rcases mem_map.mp (heS hy) with ⟨z, _, hzy⟩
    change y.val ∈ S₀; rw [congrArg Fin.val hzy.symm]; exact z.property
  obtain ⟨edges₀, _, hcol⟩ :=
    playVertexOnlineGame_edges_mem_color (hS₀edges e₀ ((card_map _).trans hek) he₀_S₀)
  rw [OnlinePainter.ofColoring_map_val defaultColor c edges₀ hek] at hcol; exact hcol.symm

/-- Static-coloring correspondence: if Builder wins against `OnlinePainter.ofColoring k d₀ c`
within `V` vertices, then the static coloring `c` contains a monochromatic target clique in the
sense of `Finset.IsUniformMono`. -/
theorem playVertexOnlineGame_ofColoring {k V : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} (defaultColor : κ)
    (c : {e : Finset (Fin V) // e.card = k} → κ)
    (hwon : (playVertexOnlineGame k t B (OnlinePainter.ofColoring k defaultColor c) V).won =
      true) :
    ∃ (i : κ) (S : Finset (Fin V)), S.card = t i ∧ IsUniformMono k c i S :=
  playVertexOnlineGame_ofColoring_of_verts_le defaultColor c hwon
    (playVertexOnlineGame_le_verts k t B _ V)

private lemma playVertexOnlineRound_mono_target {k r : ℕ} {κ : Type*} {t' t : κ → ℕ}
    (hle : ∀ c, t' c ≤ t c) (P : OnlinePainter κ) {seen : Finset (Finset ℕ)}
    (rnd : VertexOnlineRound r k κ seen) (edges cur : List (Finset ℕ × κ)) :
    let res' := playVertexOnlineRound k t' P r rnd edges cur
    let res := playVertexOnlineRound k t P r rnd edges cur
    (res'.2.2 = false → res' = res) ∧ (res'.2.2 = true → res'.1 <+: res.1) := by
  induction rnd generalizing edges cur with
  | stop => simp
  | ask base _ _ _ next ih =>
    simp only [playVertexOnlineRound_ask]
    set edges₁ := edges ++ [(insert r base, P edges (insert r base))]
    set cur₁ := cur ++ [(base, P edges (insert r base))]
    by_cases h1 : HasMonoClique k t' (r + 1) edges₁
    · simp only [h1, ↓reduceIte]; refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
      split_ifs <;> [exact List.prefix_rfl;
        exact (playVertexOnlineRound_prefix k r t P (next (P edges (insert r base))) edges₁ cur₁).1]
    · have h2 : ¬ HasMonoClique k t (r + 1) edges₁ := fun h ↦ h1 (h.mono_target hle)
      simp only [h1, h2, ↓reduceIte]; exact ih (P edges (insert r base)) edges₁ cur₁

private lemma playVertexOnlineAux_mono_target {k : ℕ} {κ : Type*} {t' t : κ → ℕ}
    (hle : ∀ c, t' c ≤ t c) (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ) :
    ∀ (rem : ℕ) (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)),
      let out' := playVertexOnlineAux k t' B P rem past edges
      let out := playVertexOnlineAux k t B P rem past edges
      (out'.won = false → out' = out) ∧
        (out'.won = true → out'.verts ≤ out.verts ∧ out'.edges <+: out.edges) := by
  intro rem; induction rem with
  | zero => intro _ _; simp
  | succ rem ih =>
    intro past edges; dsimp only
    rw [playVertexOnlineAux_succ, playVertexOnlineAux_succ]; dsimp only
    by_cases hstart' : HasMonoClique k t' (past.length + 1) edges
    · simp only [hstart', ↓reduceIte]; refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
      split_ifs
      · exact ⟨le_rfl, List.prefix_rfl⟩
      · exact ⟨le_rfl, (playVertexOnlineRound_prefix k past.length t P (B past) edges []).1⟩
      · have haux := playVertexOnlineAux_edges_prefix k t B P rem
          (past ++ [(playVertexOnlineRound k t P past.length (B past) edges []).2.1])
          (playVertexOnlineRound k t P past.length (B past) edges []).1
        exact ⟨by simpa using haux.2,
          (playVertexOnlineRound_prefix k past.length t P (B past) edges []).1.trans haux.1⟩
    · have hstart : ¬ HasMonoClique k t (past.length + 1) edges :=
        fun h ↦ hstart' (h.mono_target hle)
      simp only [hstart', hstart, ↓reduceIte]
      have hrnd := playVertexOnlineRound_mono_target hle P (B past) edges []; dsimp only at hrnd
      set res' := playVertexOnlineRound k t' P past.length (B past) edges []
      set res := playVertexOnlineRound k t P past.length (B past) edges []
      by_cases hwon' : res'.2.2 = true
      · simp only [hwon', ↓reduceIte]; refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
        split_ifs
        · exact ⟨le_rfl, hrnd.2 hwon'⟩
        · have haux := playVertexOnlineAux_edges_prefix k t B P rem (past ++ [res.2.1]) res.1
          exact ⟨by simpa using haux.2, (hrnd.2 hwon').trans haux.1⟩
      · have hwon'_f : res'.2.2 = false := Bool.eq_false_iff.mpr hwon'
        have hres_eq : res' = res := hrnd.1 hwon'_f
        simp only [hwon'_f, hres_eq ▸ hwon'_f, Bool.false_eq_true, ↓reduceIte]
        rw [hres_eq]; exact ih (past ++ [res.2.1]) res.1

/-- Target monotonicity for `playVertexOnlineGame`: shrinking target sizes `t' ≤ t` makes Builder
win no later and with a prefix of edges whenever Builder wins for `t`. -/
lemma playVertexOnlineGame_mono_target {k V : ℕ} {κ : Type*} {t' t : κ → ℕ}
    (hle : ∀ c, t' c ≤ t c) (B : VertexOnlineStrategy k κ) (P : OnlinePainter κ)
    (hwon : (playVertexOnlineGame k t B P V).won = true) :
    (playVertexOnlineGame k t' B P V).won = true ∧
      (playVertexOnlineGame k t' B P V).verts ≤ (playVertexOnlineGame k t B P V).verts ∧
      (playVertexOnlineGame k t' B P V).edges <+: (playVertexOnlineGame k t B P V).edges := by
  rw [playVertexOnlineGame_def] at hwon; rw [playVertexOnlineGame_def, playVertexOnlineGame_def]
  dsimp only at hwon ⊢
  by_cases h0' : HasMonoClique k t' 0 []
  · simp only [h0', ↓reduceIte]; split_ifs <;>
      [exact ⟨trivial, le_rfl, List.prefix_rfl⟩; exact ⟨trivial, Nat.zero_le _, List.nil_prefix⟩]
  · have h0 : ¬ HasMonoClique k t 0 [] := fun h ↦ h0' (h.mono_target hle)
    simp only [h0', h0, ↓reduceIte] at hwon ⊢
    have haux := playVertexOnlineAux_mono_target hle B P V [] []; dsimp only at haux
    by_cases hwon' : (playVertexOnlineAux k t' B P V [] []).won = true
    · exact ⟨hwon', haux.2 hwon'⟩
    · have hwon'_f : (playVertexOnlineAux k t' B P V [] []).won = false :=
        Bool.eq_false_iff.mpr hwon'
      exact absurd ((haux.1 hwon'_f) ▸ hwon) (by simp [hwon'_f])

private lemma playVertexOnlineRound_comapColors {k r : ℕ} {κ κ' : Type*} (σ : κ' ≃ κ)
    (t : κ → ℕ) (P' : OnlinePainter κ') {seen : Finset (Finset ℕ)}
    (rnd : VertexOnlineRound r k κ seen) (edges' cur' : List (Finset ℕ × κ')) :
    let P : OnlinePainter κ := fun edges e ↦ σ (P' (edges.map (Prod.map id σ.symm)) e)
    let res := playVertexOnlineRound k t P r rnd
      (edges'.map (Prod.map id σ)) (cur'.map (Prod.map id σ))
    let res' := playVertexOnlineRound k (t ∘ σ) P' r (rnd.comapColors σ) edges' cur'
    res.1 = res'.1.map (Prod.map id σ) ∧
      res.2.1 = res'.2.1.map (Prod.map id σ) ∧ res.2.2 = res'.2.2 := by
  induction rnd generalizing edges' cur' with
  | stop => simp
  | ask base _ _ _ _ ih =>
    intro P; simp only [VertexOnlineRound.comapColors_ask, playVertexOnlineRound_ask]
    have hmap_back : (edges'.map (Prod.map id σ)).map (Prod.map id σ.symm) = edges' := by
      induction edges' with | nil => rfl | cons hd tl ih_l => cases hd; simp [ih_l]
    have hP : P (edges'.map (Prod.map id σ)) (insert r base) = σ (P' edges' (insert r base)) := by
      simp [P, hmap_back]
    rw [hP]; set e := insert r base; set c' := P' edges' e
    have hedges_eq : edges'.map (Prod.map id σ) ++ [(e, σ c')] =
        (edges' ++ [(e, c')]).map (Prod.map id σ) := by simp
    have hcur_eq : cur'.map (Prod.map id σ) ++ [(base, σ c')] =
        (cur' ++ [(base, c')]).map (Prod.map id σ) := by simp
    rw [hedges_eq, hcur_eq]
    have hmono_iff := hasMonoClique_map_colors_iff (k := k) (n := r + 1) σ (t := t)
      (edges' := edges' ++ [(e, c')])
    by_cases h2 : HasMonoClique k (t ∘ σ) (r + 1) (edges' ++ [(e, c')])
    · have h1 := hmono_iff.mpr h2; simp only [h1, h2, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    · have h1 : ¬ HasMonoClique k t (r + 1) ((edges' ++ [(e, c')]).map (Prod.map id σ)) :=
        fun h ↦ h2 (hmono_iff.mp h)
      simp only [h1, h2, ↓reduceIte]; exact ih (σ c') (edges' ++ [(e, c')]) (cur' ++ [(base, c')])

private lemma playVertexOnlineAux_comapColors {k : ℕ} {κ κ' : Type*} (σ : κ' ≃ κ)
    (t : κ → ℕ) (B : VertexOnlineStrategy k κ) (P' : OnlinePainter κ') :
    ∀ (rem : ℕ) (past' : List (List (Finset ℕ × κ'))) (edges' : List (Finset ℕ × κ')),
      let P : OnlinePainter κ := fun edges e ↦ σ (P' (edges.map (Prod.map id σ.symm)) e)
      let out := playVertexOnlineAux k t B P rem
        (past'.map (List.map (Prod.map id σ))) (edges'.map (Prod.map id σ))
      let out' := playVertexOnlineAux k (t ∘ σ) (B.comapColors σ) P' rem past' edges'
      out.verts = out'.verts ∧ out.edges = out'.edges.map (Prod.map id σ) ∧ out.won = out'.won := by
  intro rem; induction rem with
  | zero => intro _ _; simp
  | succ rem ih =>
    intro past' edges' P; dsimp only
    rw [playVertexOnlineAux_succ, playVertexOnlineAux_succ]; dsimp only
    have hlen : (past'.map (List.map (Prod.map id σ))).length = past'.length := List.length_map _
    have hmono_iff : HasMonoClique k t ((past'.map (List.map (Prod.map id σ))).length + 1)
          (edges'.map (Prod.map id σ)) ↔ HasMonoClique k (t ∘ σ) (past'.length + 1) edges' := by
      rw [hlen]; exact hasMonoClique_map_colors_iff σ
    by_cases h2 : HasMonoClique k (t ∘ σ) (past'.length + 1) edges'
    · have h1 := hmono_iff.mpr h2; simp only [h1, h2, ↓reduceIte]
      exact ⟨by rw [hlen], trivial, trivial⟩
    · have h1 : ¬ HasMonoClique k t ((past'.map (List.map (Prod.map id σ))).length + 1)
          (edges'.map (Prod.map id σ)) := fun h ↦ h2 (hmono_iff.mp h)
      simp only [h1, h2, ↓reduceIte]
      have hrnd := playVertexOnlineRound_comapColors σ t P'
        (B (past'.map (List.map (Prod.map id σ)))) edges' []
      have hrnd' : playVertexOnlineRound k (t ∘ σ) P' past'.length
          (B.comapColors σ past') edges' [] =
          playVertexOnlineRound k (t ∘ σ) P' (past'.map (List.map (Prod.map id σ))).length
            ((B (past'.map (List.map (Prod.map id σ)))).comapColors σ) edges' [] := by
        rw [VertexOnlineStrategy.comapColors_apply]
        exact playVertexOnlineRound_castLength (t ∘ σ) P' (List.length_map ..) _ _ _
      simp only [List.map_nil] at hrnd; rw [hrnd']; rcases hrnd with ⟨h1e, h2c, h3w⟩; rw [h3w]
      set res' := playVertexOnlineRound k (t ∘ σ) P' (past'.map (List.map (Prod.map id σ))).length
        ((B (past'.map (List.map (Prod.map id σ)))).comapColors σ) edges' []
      split_ifs
      · dsimp only; exact ⟨by rw [hlen], h1e, rfl⟩
      · have hih := ih (past' ++ [res'.2.1]) res'.1
        dsimp only at hih; rw [List.map_append, List.map_singleton, ← h2c, ← h1e] at hih; exact hih

/-- Equivalence transport for `playVertexOnlineGame`. -/
lemma playVertexOnlineGame_comapColors {k V : ℕ} {κ κ' : Type*} (σ : κ' ≃ κ)
    (t : κ → ℕ) (B : VertexOnlineStrategy k κ) (P' : OnlinePainter κ') :
    let P : OnlinePainter κ := fun edges e ↦ σ (P' (edges.map (Prod.map id σ.symm)) e)
    let out := playVertexOnlineGame k t B P V
    let out' := playVertexOnlineGame k (t ∘ σ) (B.comapColors σ) P' V
    out.verts = out'.verts ∧ out.edges = out'.edges.map (Prod.map id σ) ∧ out.won = out'.won := by
  intro P; dsimp only; rw [playVertexOnlineGame_def, playVertexOnlineGame_def]; dsimp only
  have h0 : HasMonoClique k t 0 ([] : List (Finset ℕ × κ)) ↔
      HasMonoClique k (t ∘ σ) 0 ([] : List (Finset ℕ × κ')) := by
    simpa using hasMonoClique_map_colors_iff (k := k) (n := 0) σ (t := t) (edges' := [])
  by_cases h2 : HasMonoClique k (t ∘ σ) 0 ([] : List (Finset ℕ × κ'))
  · have h1 := h0.mpr h2; simp only [h1, h2, ↓reduceIte]; exact ⟨trivial, rfl, trivial⟩
  · have h1 : ¬ HasMonoClique k t 0 ([] : List (Finset ℕ × κ)) := fun h ↦ h2 (h0.mp h)
    simp only [h1, h2, ↓reduceIte]; exact playVertexOnlineAux_comapColors σ t B P' V [] []

end GameExecution

/-! ### 3. Winning Predicate and Vertex Online Ramsey Numbers -/

section RamseyNumbers

/-- Predicate asserting that Builder's legal strategy `B` forces a monochromatic target clique for
`t` against every adaptive Painter `P` using at most `V` vertices and `E` edges. -/
def BuilderWinsWithin (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (V E : ℕ) : Prop :=
  IsLegalVertexOnlineStrategy k B ∧
    ∀ P : OnlinePainter κ,
      let out := playVertexOnlineGame k t B P V
      out.won = true ∧ out.verts ≤ V ∧ out.edges.length ≤ E

/-- Definitional unfolding of `Finset.BuilderWinsWithin`. -/
lemma builderWinsWithin_def (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (B : VertexOnlineStrategy k κ) (V E : ℕ) :
    BuilderWinsWithin k t B V E =
      (IsLegalVertexOnlineStrategy k B ∧
        ∀ P : OnlinePainter κ,
          let out := playVertexOnlineGame k t B P V
          out.won = true ∧ out.verts ≤ V ∧ out.edges.length ≤ E) := by rfl

/-- Characterization of `Finset.BuilderWinsWithin`. -/
@[simp, grind =]
lemma builderWinsWithin_iff {k V E : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} :
    BuilderWinsWithin k t B V E ↔
      IsLegalVertexOnlineStrategy k B ∧
        ∀ P : OnlinePainter κ,
          let out := playVertexOnlineGame k t B P V
          out.won = true ∧ out.verts ≤ V ∧ out.edges.length ≤ E := by rfl

/-- Monotonicity of `BuilderWinsWithin` in the vertex and edge budgets `(V, E)`. -/
theorem BuilderWinsWithin.mono_bounds {k V V' E E' : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} (h : BuilderWinsWithin k t B V E)
    (hV : V ≤ V') (hE : E ≤ E') : BuilderWinsWithin k t B V' E' :=
  ⟨h.1, fun P ↦ by
    have hP := h.2 P; dsimp only at hP ⊢; rw [playVertexOnlineGame_eq_of_won_of_le hP.1 hV]
    exact ⟨hP.1, hP.2.1.trans hV, hP.2.2.trans hE⟩⟩

/-- Target-size antitonicity of `BuilderWinsWithin`: shrinking `t' ≤ t` preserves winning within
the same `(V, E)` budget using the same strategy `B`. -/
theorem BuilderWinsWithin.mono_target {k V E : ℕ} {κ : Type*} {t' t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} (h : BuilderWinsWithin k t B V E)
    (hle : ∀ c, t' c ≤ t c) : BuilderWinsWithin k t' B V E :=
  ⟨h.1, fun P ↦ by
    have hP := h.2 P; dsimp only at hP ⊢; have hm := playVertexOnlineGame_mono_target hle B P hP.1
    exact ⟨hm.1, hm.2.1.trans hP.2.1, hm.2.2.length_le.trans hP.2.2⟩⟩

/-- Transporting `BuilderWinsWithin` along a color equivalence `σ : κ' ≃ κ`. -/
theorem BuilderWinsWithin.of_comp_equiv {k V E : ℕ} {κ κ' : Type*} (σ : κ' ≃ κ)
    {t : κ → ℕ} {B : VertexOnlineStrategy k κ} (h : BuilderWinsWithin k t B V E) :
    BuilderWinsWithin k (t ∘ σ) (B.comapColors σ) V E :=
  ⟨h.1.comapColors σ, fun P' ↦ by
    have hP := h.2 (fun edges e ↦ σ (P' (edges.map (Prod.map id σ.symm)) e))
    have hc := playVertexOnlineGame_comapColors (k := k) (V := V) σ t B P'
    dsimp only at hP hc ⊢; rw [← hc.1, ← hc.2.2, ← List.length_map (Prod.map id σ), ← hc.2.1]
    exact hP⟩

/-- The `k`-uniform multicolor vertex online Ramsey number `r̃_v(t_1, ..., t_q)`: the minimum edge
budget `E` for which some legal strategy `B` and vertex budget `V` witness
`BuilderWinsWithin k t B V E` (or `0` via `Nat.sInf` if no such budget exists). -/
noncomputable def vertexOnlineRamsey (k : ℕ) {κ : Type*} (t : κ → ℕ) : ℕ :=
  sInf {E : ℕ | ∃ B V, BuilderWinsWithin k t B V E}

/-- Two-color `k`-uniform vertex online Ramsey number `r̃_v(K_s^{(k)}, K_t^{(k)})`. -/
noncomputable def vertexOnlineRamsey₂ (k s t : ℕ) : ℕ :=
  vertexOnlineRamsey k (Fin.cases s (fun _ : Fin 1 ↦ t))

/-- Definitional unfolding of `Finset.vertexOnlineRamsey`. -/
lemma vertexOnlineRamsey_def (k : ℕ) {κ : Type*} (t : κ → ℕ) :
    vertexOnlineRamsey k t = sInf {E : ℕ | ∃ B V, BuilderWinsWithin k t B V E} := by rfl

/-- Definitional unfolding of `Finset.vertexOnlineRamsey₂`. -/
lemma vertexOnlineRamsey₂_def (k s t : ℕ) :
    vertexOnlineRamsey₂ k s t =
      vertexOnlineRamsey k (Fin.cases s (fun _ : Fin 1 ↦ t)) := by rfl

/-- Definitional bridge between `vertexOnlineRamsey` on `Fin 2` and `vertexOnlineRamsey₂`. -/
lemma vertexOnlineRamsey_fin_two (k s t : ℕ) :
    vertexOnlineRamsey k (Fin.cases s (fun _ : Fin 1 ↦ t)) = vertexOnlineRamsey₂ k s t := rfl

/-- Color-reindexing invariance of `vertexOnlineRamsey`. -/
theorem vertexOnlineRamsey_comp_equiv (k : ℕ) {κ κ' : Type*} (t : κ → ℕ) (σ : κ' ≃ κ) :
    vertexOnlineRamsey k (t ∘ σ) = vertexOnlineRamsey k t := by
  rw [vertexOnlineRamsey_def, vertexOnlineRamsey_def]; congr 1; ext E
  exact ⟨fun ⟨B', V, h⟩ ↦ ⟨B'.comapColors σ.symm, V,
      by simpa [Function.comp_def] using h.of_comp_equiv σ.symm⟩,
    fun ⟨B, V, h⟩ ↦ ⟨B.comapColors σ, V, h.of_comp_equiv σ⟩⟩

/-- Symmetry of the two-color vertex online Ramsey number: `r̃_v(s, t) = r̃_v(t, s)`. -/
theorem vertexOnlineRamsey₂_comm (k s t : ℕ) :
    vertexOnlineRamsey₂ k s t = vertexOnlineRamsey₂ k t s := by
  rw [vertexOnlineRamsey₂_def, vertexOnlineRamsey₂_def]
  have hcomp : Fin.cases s (fun _ : Fin 1 ↦ t) ∘ Equiv.swap (0 : Fin 2) 1 =
      Fin.cases t (fun _ : Fin 1 ↦ s) := by ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  rw [← hcomp]; exact (vertexOnlineRamsey_comp_equiv k _ (Equiv.swap (0 : Fin 2) 1)).symm

/-- Any winning `(V, E)`-bounded Builder strategy against all adaptive Painters implies the
offline hypergraph Ramsey upper bound `hypergraphRamsey k t ≤ V`. -/
theorem hypergraphRamsey_le_of_builderWinsWithin {k V E : ℕ} {κ : Type*} [Nonempty κ]
    [Finite κ] {t : κ → ℕ} {B : VertexOnlineStrategy k κ} (h : BuilderWinsWithin k t B V E) :
    hypergraphRamsey k t ≤ V := by
  rw [hypergraphRamsey_le_iff, isHypergraphRamsey_iff]
  intro c
  let d₀ : κ := Classical.arbitrary κ
  exact playVertexOnlineGame_ofColoring d₀ c (h.2 (OnlinePainter.ofColoring k d₀ c)).1

/-- Any winning `(V, E)`-bounded two-color Builder strategy implies
`hypergraphRamsey₂ k s t ≤ V`. -/
theorem hypergraphRamsey₂_le_of_builderWinsWithin {k s t V E : ℕ}
    {B : VertexOnlineStrategy k (Fin 2)}
    (h : BuilderWinsWithin k (Fin.cases s (fun _ : Fin 1 ↦ t)) B V E) :
    hypergraphRamsey₂ k s t ≤ V := by
  rw [← hypergraphRamsey_fin_two]
  exact hypergraphRamsey_le_of_builderWinsWithin h

/-- A winning `(V, E)`-bounded strategy witnesses `vertexOnlineRamsey k t ≤ E`. -/
theorem vertexOnlineRamsey_le_of_builderWinsWithin {k V E : ℕ} {κ : Type*} {t : κ → ℕ}
    {B : VertexOnlineStrategy k κ} (h : BuilderWinsWithin k t B V E) :
    vertexOnlineRamsey k t ≤ E :=
  Nat.sInf_le ⟨B, V, h⟩

/-- A two-color winning `(V, E)`-bounded strategy witnesses `vertexOnlineRamsey₂ k s t ≤ E`. -/
theorem vertexOnlineRamsey₂_le_of_builderWinsWithin {k s t V E : ℕ}
    {B : VertexOnlineStrategy k (Fin 2)}
    (h : BuilderWinsWithin k (Fin.cases s (fun _ : Fin 1 ↦ t)) B V E) :
    vertexOnlineRamsey₂ k s t ≤ E :=
  vertexOnlineRamsey_le_of_builderWinsWithin h

end RamseyNumbers

end Finset
