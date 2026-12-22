module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Graph Recoloring, Frozen Colorings, Mixing, and Recoloring Sequences

This module develops vertex recoloring graphs (`SimpleGraph.recoloringGraph`), single-vertex
recoloring (`SimpleGraph.Coloring.recolorVertex`), $k$-mixing (`SimpleGraph.IsKMixing`,
`SimpleGraph.IsKMixingPreconnected`), frozen colorings (`SimpleGraph.Coloring.IsFrozen`),
recoloring sequences (`SimpleGraph.IsRecoloringSeq`, `SimpleGraph.IsRecoloringSeqFrom`), per-vertex
recolor counts (`SimpleGraph.vertexRecolorCount`), walk compression and diameter bridges, and
concrete `[Nontrivial]` separation witnesses on `completeGraph (Fin 2)`.

## Main declarations

- `SimpleGraph.recoloringGraph`, `SimpleGraph.recoloringGraph_adj_iff_existsUnique`,
  `SimpleGraph.recoloringGraphIso`, `SimpleGraph.Coloring.recolorVertex`
- `SimpleGraph.IsKMixing`, `SimpleGraph.IsKMixingPreconnected`,
  `SimpleGraph.isKMixing_iff_colorable_and_isKMixingPreconnected`, `SimpleGraph.Iso.isKMixing_iff`,
  `SimpleGraph.Iso.isKMixingPreconnected_iff`
- `SimpleGraph.Coloring.IsFrozen`, `SimpleGraph.Coloring.isFrozen_iff_forall_not_adj`,
  `SimpleGraph.Coloring.isFrozen_iff_isIsolated`, `SimpleGraph.Coloring.IsFrozen.not_isKMixing`,
  `SimpleGraph.Coloring.IsFrozen.not_isKMixingPreconnected`,
  `SimpleGraph.Coloring.IsFrozen.ediam_eq_top`
- `SimpleGraph.IsRecoloringSeq`, `SimpleGraph.IsRecoloringSeqFrom`,
  `SimpleGraph.vertexRecolorCount`, `SimpleGraph.IsRecoloringSeqFrom.exists_walk`,
  `SimpleGraph.IsRecoloringSeqFrom.exists_walk_length_le_sum_vertexRecolorCount`,
  `SimpleGraph.edist_recoloringGraph_le_of_isRecoloringSeqFrom`,
  `SimpleGraph.dist_recoloringGraph_le_of_isRecoloringSeqFrom`,
  `SimpleGraph.ediam_recoloringGraph_le_of_forall`,
  `SimpleGraph.diam_recoloringGraph_le_of_forall`
- `SimpleGraph.not_isKMixing_completeGraph_two_two`,
  `SimpleGraph.ediam_recoloringGraph_completeGraph_two_two`,
  `SimpleGraph.isKMixing_completeGraph_two_three`,
  `SimpleGraph.ediam_recoloringGraph_completeGraph_two_three`,
  `SimpleGraph.diam_recoloringGraph_completeGraph_two_three`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Recoloring Graph and Single-Vertex Recoloring -/

section RecoloringGraph

variable {V W α β γ : Type*}

/-- The *recoloring graph* of `G` with palette `α`: its vertices are proper `α`-colorings of `G`,
and two colorings are adjacent iff they differ at a single vertex. -/
def recoloringGraph (G : SimpleGraph V) (α : Type*) : SimpleGraph (G.Coloring α) where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w
  symm := ⟨fun _ _ ⟨hne, v, heq⟩ ↦ ⟨hne.symm, v, fun w hw ↦ (heq w hw).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.recoloringGraph`. -/
theorem recoloringGraph_def (G : SimpleGraph V) (α : Type*) :
    G.recoloringGraph α =
      { Adj := fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w
        symm := ⟨fun _ _ ⟨hne, v, heq⟩ ↦ ⟨hne.symm, v, fun w hw ↦ (heq w hw).symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.recoloringGraph`. -/
@[simp, grind =]
theorem recoloringGraph_adj {G : SimpleGraph V} {α : Type*} {c₁ c₂ : G.Coloring α} :
    (G.recoloringGraph α).Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w := Iff.rfl

/-- Two colorings are adjacent in `recoloringGraph` iff they differ at a unique vertex. -/
theorem recoloringGraph_adj_iff_existsUnique {G : SimpleGraph V} {α : Type*}
    {c₁ c₂ : G.Coloring α} : (G.recoloringGraph α).Adj c₁ c₂ ↔ ∃! v : V, c₁ v ≠ c₂ v := by
  refine ⟨fun ⟨hne, v, heq⟩ ↦ ?_, fun ⟨v, hne, huniq⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hne
    obtain rfl : u = v := by_contra fun h ↦ hu (heq u h)
    exact ⟨u, hu, fun w hw ↦ by_contra fun hwu ↦ hw (heq w hwu)⟩
  · exact ⟨fun h ↦ hne (DFunLike.congr_fun h v), v,
      fun w hw ↦ by_contra fun hne' ↦ hw (huniq w hne')⟩

/-- Distinctness at `v` and agreement away from `v` imply adjacency in `recoloringGraph`. -/
theorem recoloringGraph_adj_of_ne {G : SimpleGraph V} {α : Type*} {c₁ c₂ : G.Coloring α}
    (v : V) (hv : c₁ v ≠ c₂ v) (heq : ∀ w : V, w ≠ v → c₁ w = c₂ w) :
    (G.recoloringGraph α).Adj c₁ c₂ :=
  ⟨fun h ↦ hv (DFunLike.congr_fun h v), v, heq⟩

/-- Graph isomorphism between recoloring graphs induced by `e : G ≃g G'` and `eα : α ≃ β`. -/
def recoloringGraphIso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) : G.recoloringGraph α ≃g G'.recoloringGraph β where
  toEquiv := coloringCongr e eα
  map_rel_iff' {c₁ c₂} := by
    simp only [recoloringGraph_adj, ne_eq, Equiv.apply_eq_iff_eq]
    refine and_congr Iff.rfl ⟨fun ⟨v', heq⟩ ↦ ⟨e.symm v', fun w hw ↦ ?_⟩,
      fun ⟨v, heq⟩ ↦ ⟨e v, fun w' hw' ↦ ?_⟩⟩
    · simpa [coloringCongr, RelIso.relHomCongr_apply_apply] using
        eα.injective (heq (e w) fun h ↦ hw (by simp [← h]))
    · simpa [coloringCongr, RelIso.relHomCongr_apply_apply] using
        congrArg eα (heq (e.symm w') fun h ↦ hw' (by simp [← h]))

/-- Evaluation of `SimpleGraph.recoloringGraphIso e eα` on a coloring and vertex. -/
@[simp]
theorem recoloringGraphIso_apply {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) (c : G.Coloring α) (w : W) :
    recoloringGraphIso e eα c w = eα (c (e.symm w)) := rfl

/-- Inverse of `SimpleGraph.recoloringGraphIso e eα`. -/
@[simp]
theorem recoloringGraphIso_symm {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) :
    (recoloringGraphIso e eα).symm = recoloringGraphIso e.symm eα.symm := rfl

/-- Evaluation of `(SimpleGraph.recoloringGraphIso e eα).symm` on a coloring and vertex. -/
theorem recoloringGraphIso_symm_apply {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) (c' : G'.Coloring β) (v : V) :
    (recoloringGraphIso e eα).symm c' v = eα.symm (c' (e v)) := rfl

/-- `SimpleGraph.recoloringGraphIso` on identity equivalences is the identity isomorphism. -/
@[simp]
theorem recoloringGraphIso_refl (G : SimpleGraph V) (α : Type*) :
    recoloringGraphIso (Iso.refl : G ≃g G) (Equiv.refl α) = Iso.refl := by ext c v; rfl

/-- `SimpleGraph.recoloringGraphIso` respects composition. -/
theorem recoloringGraphIso_trans {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph β}
    (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (eα₁ : α ≃ γ) (eα₂ : γ ≃ β) :
    (recoloringGraphIso e₁ eα₁).trans (recoloringGraphIso e₂ eα₂) =
      recoloringGraphIso (e₁.trans e₂) (eα₁.trans eα₂) := by ext c v; rfl

/-- Recolor a single vertex `v` in `c` to `a`, provided no neighbor of `v` already has color `a`.
-/
noncomputable def Coloring.recolorVertex {G : SimpleGraph V} (c : G.Coloring α) (v : V)
    (a : α) (ha : ∀ u : V, G.Adj v u → c u ≠ a) : G.Coloring α := by
  classical
  refine Coloring.mk (Function.update c v a) fun {x y} hxy ↦ ?_
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (G.irrefl (hx ▸ hy ▸ hxy)).elim
  · simp [hx, hy, (ha y (hx ▸ hxy)).symm]
  · simp [hx, hy, ha x (hy ▸ hxy).symm]
  · simp [hx, hy, c.valid hxy]

/-- At `v`, `Coloring.recolorVertex` returns `a`. -/
@[simp]
theorem Coloring.recolorVertex_self {G : SimpleGraph V} (c : G.Coloring α) (v : V) (a : α)
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) : c.recolorVertex v a ha v = a := by
  classical simp [Coloring.recolorVertex, Coloring.mk]

/-- Away from `v`, `Coloring.recolorVertex` agrees with `c`. -/
theorem Coloring.recolorVertex_of_ne {G : SimpleGraph V} (c : G.Coloring α) (v : V) (a : α)
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) {w : V} (hw : w ≠ v) :
    c.recolorVertex v a ha w = c w := by
  classical simp [Coloring.recolorVertex, Coloring.mk, hw]

/-- Coercion to `V → α` of `Coloring.recolorVertex` equals `Function.update c v a`. -/
@[simp, grind =]
theorem Coloring.coe_recolorVertex [DecidableEq V] {G : SimpleGraph V} (c : G.Coloring α)
    (v : V) (a : α) (ha : ∀ u : V, G.Adj v u → c u ≠ a) :
    ⇑(c.recolorVertex v a ha) = Function.update c v a := by
  funext w; by_cases hw : w = v <;> simp [hw, c.recolorVertex_of_ne]

/-- Definitional expansion of `Coloring.recolorVertex` via `Coloring.mk` and `Function.update`. -/
theorem Coloring.recolorVertex_def [DecidableEq V] {G : SimpleGraph V} (c : G.Coloring α)
    (v : V) (a : α) (ha : ∀ u : V, G.Adj v u → c u ≠ a) :
    c.recolorVertex v a ha = Coloring.mk (Function.update c v a) (fun {x y} hxy ↦ by
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact (G.irrefl (hx ▸ hy ▸ hxy)).elim
      · simp [hx, hy, (ha y (hx ▸ hxy)).symm]
      · simp [hx, hy, ha x (hy ▸ hxy).symm]
      · simp [hx, hy, c.valid hxy]) := by
  ext w; simp [coe_recolorVertex]; rfl

/-- Recoloring `v` with its existing color `c v` leaves `c` unchanged. -/
theorem Coloring.recolorVertex_eq_self {G : SimpleGraph V} (c : G.Coloring α) (v : V) {a : α}
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) (h : a = c v) : c.recolorVertex v a ha = c := by
  ext w; classical by_cases hw : w = v <;> simp [hw, h, c.recolorVertex_of_ne]

/-- `c.recolorVertex v a ha = c` iff `a = c v`. -/
theorem Coloring.recolorVertex_eq_self_iff {G : SimpleGraph V} (c : G.Coloring α) (v : V)
    {a : α} (ha : ∀ u : V, G.Adj v u → c u ≠ a) : c.recolorVertex v a ha = c ↔ a = c v :=
  ⟨fun h ↦ by simpa using DFunLike.congr_fun h v, c.recolorVertex_eq_self v ha⟩

/-- Recoloring `v` to `a ≠ c v` produces an adjacent coloring in `recoloringGraph`. -/
theorem Coloring.recolorVertex_adj_of_ne {G : SimpleGraph V} (c : G.Coloring α) (v : V) {a : α}
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) (hne : a ≠ c v) :
    (G.recoloringGraph α).Adj c (c.recolorVertex v a ha) :=
  recoloringGraph_adj_of_ne v (by simpa using hne.symm)
    fun _ hw ↦ (c.recolorVertex_of_ne v a ha hw).symm

/-- `c` and `c.recolorVertex v a ha` are adjacent in `recoloringGraph` iff `a ≠ c v`. -/
theorem Coloring.recolorVertex_adj_iff {G : SimpleGraph V} (c : G.Coloring α) (v : V) {a : α}
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) :
    (G.recoloringGraph α).Adj c (c.recolorVertex v a ha) ↔ a ≠ c v :=
  ⟨fun h eqv ↦ h.ne (c.recolorVertex_eq_self v ha eqv).symm, c.recolorVertex_adj_of_ne v ha⟩

end RecoloringGraph

/-! ### Mixing and Frozen Colorings -/

section MixingAndFrozen

variable {V W α β : Type*}

/-- A simple graph `G` is *`k`-mixing* if `G.recoloringGraph (Fin k)` is connected. -/
def IsKMixing (G : SimpleGraph V) (k : ℕ) : Prop := (G.recoloringGraph (Fin k)).Connected

/-- Definitional expansion of `SimpleGraph.IsKMixing`. -/
theorem isKMixing_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKMixing k = (G.recoloringGraph (Fin k)).Connected := rfl

/-- Logical characterization of `SimpleGraph.IsKMixing`. -/
@[simp, grind =]
theorem isKMixing_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKMixing k ↔ (G.recoloringGraph (Fin k)).Connected := Iff.rfl

/-- A simple graph `G` is *`k`-mixing preconnected* if `G.recoloringGraph (Fin k)` is
preconnected. -/
def IsKMixingPreconnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  (G.recoloringGraph (Fin k)).Preconnected

/-- Definitional expansion of `SimpleGraph.IsKMixingPreconnected`. -/
theorem isKMixingPreconnected_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKMixingPreconnected k = (G.recoloringGraph (Fin k)).Preconnected := rfl

/-- Logical characterization of `SimpleGraph.IsKMixingPreconnected`. -/
@[simp, grind =]
theorem isKMixingPreconnected_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKMixingPreconnected k ↔ (G.recoloringGraph (Fin k)).Preconnected := Iff.rfl

/-- Every `k`-mixing graph is `k`-colorable. -/
theorem IsKMixing.colorable {G : SimpleGraph V} {k : ℕ} (h : G.IsKMixing k) : G.Colorable k :=
  h.nonempty

/-- Every `k`-mixing graph is `k`-mixing preconnected. -/
theorem IsKMixing.preconnected {G : SimpleGraph V} {k : ℕ} (h : G.IsKMixing k) :
    G.IsKMixingPreconnected k := Connected.preconnected h

/-- A graph is `k`-mixing iff it is `k`-colorable and `k`-mixing preconnected. -/
theorem isKMixing_iff_colorable_and_isKMixingPreconnected {G : SimpleGraph V} {k : ℕ} :
    G.IsKMixing k ↔ G.Colorable k ∧ G.IsKMixingPreconnected k :=
  ⟨fun h ↦ ⟨h.colorable, h.preconnected⟩, fun ⟨hc, hp⟩ ↦ { preconnected := hp, nonempty := hc }⟩

/-- Isomorphic graphs have identical `k`-mixing status. -/
theorem Iso.isKMixing_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.IsKMixing k ↔ G'.IsKMixing k :=
  (recoloringGraphIso e (Equiv.refl (Fin k))).connected_iff

/-- Isomorphic graphs have identical `k`-mixing preconnectedness status. -/
theorem Iso.isKMixingPreconnected_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (k : ℕ) : G.IsKMixingPreconnected k ↔ G'.IsKMixingPreconnected k :=
  (recoloringGraphIso e (Equiv.refl (Fin k))).preconnected_iff

/-- For `k ≤ 1`, `Fin k` is a subsingleton so every graph is `k`-mixing preconnected. -/
theorem isKMixingPreconnected_of_le_one (G : SimpleGraph V) {k : ℕ} (hk : k ≤ 1) :
    G.IsKMixingPreconnected k :=
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk
  Preconnected.of_subsingleton

/-- For `k ≤ 1`, `G.IsKMixing k` is equivalent to `G.Colorable k`. -/
theorem isKMixing_iff_colorable_of_le_one (G : SimpleGraph V) {k : ℕ} (hk : k ≤ 1) :
    G.IsKMixing k ↔ G.Colorable k :=
  isKMixing_iff_colorable_and_isKMixingPreconnected.trans
    (and_iff_left (isKMixingPreconnected_of_le_one G hk))

/-- A proper coloring `c : G.Coloring α` is *frozen* if every vertex `v` is adjacent to a vertex
of every color `a ≠ c v`. -/
def Coloring.IsFrozen {G : SimpleGraph V} (c : G.Coloring α) : Prop :=
  ∀ (v : V) (a : α), a ≠ c v → ∃ u : V, G.Adj v u ∧ c u = a

/-- Definitional expansion of `SimpleGraph.Coloring.IsFrozen`. -/
theorem Coloring.isFrozen_def {G : SimpleGraph V} (c : G.Coloring α) :
    c.IsFrozen = ∀ (v : V) (a : α), a ≠ c v → ∃ u : V, G.Adj v u ∧ c u = a := rfl

/-- Logical characterization of `SimpleGraph.Coloring.IsFrozen`. -/
@[simp, grind =]
theorem Coloring.isFrozen_iff {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsFrozen ↔ ∀ (v : V) (a : α), a ≠ c v → ∃ u : V, G.Adj v u ∧ c u = a := Iff.rfl

/-- A coloring is frozen iff it has no neighbor in `SimpleGraph.recoloringGraph`. -/
theorem Coloring.isFrozen_iff_forall_not_adj {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsFrozen ↔ ∀ c' : G.Coloring α, ¬ (G.recoloringGraph α).Adj c c' := by
  refine ⟨fun hc c' hadj ↦ ?_, fun h v a hne ↦ by_contra fun hno ↦ ?_⟩
  · obtain ⟨v, hv, huniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj
    obtain ⟨u, hadj_vu, hcu⟩ := hc v (c' v) hv.symm
    have hcu' : c' u = c u := by_contra fun hne ↦ hadj_vu.ne' (huniq u (Ne.symm hne))
    exact c'.valid hadj_vu (hcu' ▸ hcu).symm
  · push Not at hno
    exact h (c.recolorVertex v a hno) (c.recolorVertex_adj_of_ne v hno hne)

/-- A coloring is frozen iff it is an isolated vertex in `SimpleGraph.recoloringGraph`. -/
theorem Coloring.isFrozen_iff_isIsolated {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsFrozen ↔ (G.recoloringGraph α).IsIsolated c := Coloring.isFrozen_iff_forall_not_adj

/-- `G.recoloringGraph α` is edgeless iff every `α`-coloring of `G` is frozen. -/
theorem recoloringGraph_eq_bot_iff_forall_isFrozen {G : SimpleGraph V} {α : Type*} :
    G.recoloringGraph α = ⊥ ↔ ∀ c : G.Coloring α, c.IsFrozen := by
  simp only [eq_bot_iff_isIsolated, Coloring.isFrozen_iff_isIsolated]

/-- Graph and palette isomorphisms preserve and reflect frozen colorings. -/
theorem Iso.isFrozen_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) (c : G.Coloring α) :
    (recoloringGraphIso e eα c).IsFrozen ↔ c.IsFrozen := by
  rw [Coloring.isFrozen_iff_forall_not_adj, Coloring.isFrozen_iff_forall_not_adj]
  refine ⟨fun h c' hadj ↦ h (recoloringGraphIso e eα c')
      ((recoloringGraphIso e eα).map_adj_iff.mpr hadj),
    fun h c' hadj ↦ h ((recoloringGraphIso e eα).symm c') ?_⟩
  rw [← (recoloringGraphIso e eα).map_adj_iff, RelIso.apply_symm_apply]; exact hadj

/-- On a nonempty graph with a nontrivial palette `α`, a frozen coloring prevents
`G.recoloringGraph α` from being preconnected. -/
theorem Coloring.IsFrozen.not_preconnected {G : SimpleGraph V} [Nonempty V] [Nontrivial α]
    {c : G.Coloring α} (hc : c.IsFrozen) : ¬ (G.recoloringGraph α).Preconnected := by
  have : Nonempty (G.Coloring α) := ⟨c⟩
  intro hpre
  obtain ⟨c', hc'⟩ := exists_ne c
  obtain ⟨u, hadj⟩ := (hpre c c').nonempty_neighborSet_left hc'.symm
  exact Coloring.isFrozen_iff_isIsolated.mp hc u hadj

/-- On a nonempty graph with a nontrivial palette `α`, a frozen coloring prevents
`G.recoloringGraph α` from being connected. -/
theorem Coloring.IsFrozen.not_connected {G : SimpleGraph V} [Nonempty V] [Nontrivial α]
    {c : G.Coloring α} (hc : c.IsFrozen) : ¬ (G.recoloringGraph α).Connected :=
  fun hconn ↦ hc.not_preconnected hconn.preconnected

/-- On a nonempty graph with `2 ≤ k`, a frozen `k`-coloring obstructs `k`-mixing
preconnectedness. -/
theorem Coloring.IsFrozen.not_isKMixingPreconnected {G : SimpleGraph V} [Nonempty V] {k : ℕ}
    {c : G.Coloring (Fin k)} (hc : c.IsFrozen) (hk : 2 ≤ k) : ¬ G.IsKMixingPreconnected k :=
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  hc.not_preconnected

/-- On a nonempty graph with `2 ≤ k`, a frozen `k`-coloring obstructs `k`-mixing. -/
theorem Coloring.IsFrozen.not_isKMixing {G : SimpleGraph V} [Nonempty V] {k : ℕ}
    {c : G.Coloring (Fin k)} (hc : c.IsFrozen) (hk : 2 ≤ k) : ¬ G.IsKMixing k :=
  fun hmix ↦ hc.not_isKMixingPreconnected hk hmix.preconnected

/-- On a nonempty graph with `2 ≤ k`, a frozen `k`-coloring forces
`(G.recoloringGraph (Fin k)).ediam = ⊤`. -/
theorem Coloring.IsFrozen.ediam_eq_top {G : SimpleGraph V} [Nonempty V] {k : ℕ}
    {c : G.Coloring (Fin k)} (hc : c.IsFrozen) (hk : 2 ≤ k) :
    (G.recoloringGraph (Fin k)).ediam = ⊤ :=
  ediam_eq_top_of_not_preconnected (hc.not_isKMixingPreconnected hk)

end MixingAndFrozen

/-! ### Recoloring Sequences and Vertex Recolor Counts -/

section RecoloringSequences

variable {V W α β : Type*}

/-- A *recoloring sequence* on `G` with palette `α` is a list of proper colorings whose
consecutive pairs agree away from at most one vertex. -/
def IsRecoloringSeq (G : SimpleGraph V) (α : Type*) : List (G.Coloring α) → Prop :=
  List.IsChain fun c₁ c₂ ↦ ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w

/-- Definitional expansion of `SimpleGraph.IsRecoloringSeq`. -/
theorem isRecoloringSeq_def (G : SimpleGraph V) (α : Type*) :
    G.IsRecoloringSeq α =
      List.IsChain fun c₁ c₂ ↦ ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w := rfl

/-- Logical characterization of `SimpleGraph.IsRecoloringSeq`. -/
@[simp, grind =]
theorem isRecoloringSeq_iff {G : SimpleGraph V} {α : Type*} {L : List (G.Coloring α)} :
    G.IsRecoloringSeq α L ↔
      L.IsChain fun c₁ c₂ ↦ ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w := Iff.rfl

/-- The empty list is a recoloring sequence. -/
theorem isRecoloringSeq_nil (G : SimpleGraph V) (α : Type*) : G.IsRecoloringSeq α [] := .nil

/-- Every singleton list `[c]` is a recoloring sequence. -/
theorem isRecoloringSeq_singleton (G : SimpleGraph V) (c : G.Coloring α) :
    G.IsRecoloringSeq α [c] := .singleton c

/-- Cons characterization of `SimpleGraph.IsRecoloringSeq`. -/
theorem isRecoloringSeq_cons {G : SimpleGraph V} {c : G.Coloring α} {L : List (G.Coloring α)} :
    G.IsRecoloringSeq α (c :: L) ↔
      (∀ c' ∈ L.head?, ∃ v : V, ∀ w : V, w ≠ v → c w = c' w) ∧ G.IsRecoloringSeq α L :=
  List.isChain_cons

/-- Two-element-head characterization of `SimpleGraph.IsRecoloringSeq`. -/
theorem isRecoloringSeq_cons_cons {G : SimpleGraph V} {c₁ c₂ : G.Coloring α}
    {L : List (G.Coloring α)} :
    G.IsRecoloringSeq α (c₁ :: c₂ :: L) ↔
      (∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w) ∧ G.IsRecoloringSeq α (c₂ :: L) :=
  List.isChain_cons_cons

/-- Reversing a list preserves and reflects `SimpleGraph.IsRecoloringSeq`. -/
theorem isRecoloringSeq_reverse {G : SimpleGraph V} {α : Type*} {L : List (G.Coloring α)} :
    G.IsRecoloringSeq α L.reverse ↔ G.IsRecoloringSeq α L := by
  simp only [isRecoloringSeq_iff, List.isChain_reverse]
  exact List.IsChain.iff fun _ _ ↦
    ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun w hw ↦ (hv w hw).symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, fun w hw ↦ (hv w hw).symm⟩⟩

/-- Append characterization of `SimpleGraph.IsRecoloringSeq`. -/
theorem isRecoloringSeq_append {G : SimpleGraph V} {α : Type*}
    {L₁ L₂ : List (G.Coloring α)} :
    G.IsRecoloringSeq α (L₁ ++ L₂) ↔
      G.IsRecoloringSeq α L₁ ∧ G.IsRecoloringSeq α L₂ ∧
        ∀ c₁ ∈ L₁.getLast?, ∀ c₂ ∈ L₂.head?, ∃ v : V, ∀ w : V, w ≠ v → c₁ w = c₂ w :=
  List.isChain_append

/-- A list `L` is a *recoloring sequence from `c₁` to `c₂`* if it is a recoloring sequence with
`L.head? = some c₁` and `L.getLast? = some c₂`. -/
def IsRecoloringSeqFrom {G : SimpleGraph V} {α : Type*} (c₁ c₂ : G.Coloring α)
    (L : List (G.Coloring α)) : Prop :=
  G.IsRecoloringSeq α L ∧ L.head? = some c₁ ∧ L.getLast? = some c₂

/-- Definitional expansion of `SimpleGraph.IsRecoloringSeqFrom`. -/
theorem isRecoloringSeqFrom_def {G : SimpleGraph V} {α : Type*} (c₁ c₂ : G.Coloring α)
    (L : List (G.Coloring α)) :
    IsRecoloringSeqFrom c₁ c₂ L =
      (G.IsRecoloringSeq α L ∧ L.head? = some c₁ ∧ L.getLast? = some c₂) := rfl

/-- Logical characterization of `SimpleGraph.IsRecoloringSeqFrom`. -/
@[simp, grind =]
theorem isRecoloringSeqFrom_iff {G : SimpleGraph V} {α : Type*} {c₁ c₂ : G.Coloring α}
    {L : List (G.Coloring α)} :
    IsRecoloringSeqFrom c₁ c₂ L ↔
      G.IsRecoloringSeq α L ∧ L.head? = some c₁ ∧ L.getLast? = some c₂ := Iff.rfl

/-- Any list witnessing `IsRecoloringSeqFrom c₁ c₂ L` is nonempty. -/
theorem IsRecoloringSeqFrom.ne_nil {G : SimpleGraph V} {α : Type*} {c₁ c₂ : G.Coloring α}
    {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) : L ≠ [] := by
  intro hempty; have hhead := hL.2.1; simp [hempty] at hhead

/-- Every `c : G.Coloring α` is joined to itself by `[c]`. -/
theorem IsRecoloringSeqFrom.refl {G : SimpleGraph V} (c : G.Coloring α) :
    IsRecoloringSeqFrom c c [c] := ⟨isRecoloringSeq_singleton G c, rfl, rfl⟩

/-- Adjacent colorings in `G.recoloringGraph α` form a length-`2` recoloring sequence `[c₁, c₂]`. -/
theorem IsRecoloringSeqFrom.of_adj {G : SimpleGraph V} {c₁ c₂ : G.Coloring α}
    (h : (G.recoloringGraph α).Adj c₁ c₂) : IsRecoloringSeqFrom c₁ c₂ [c₁, c₂] :=
  ⟨isRecoloringSeq_cons_cons.mpr ⟨h.2, isRecoloringSeq_singleton G c₂⟩, rfl, rfl⟩

/-- Single-vertex recoloring yields `[c, c.recolorVertex v a ha]`. -/
theorem IsRecoloringSeqFrom.of_recolorVertex {G : SimpleGraph V} (c : G.Coloring α) (v : V)
    (a : α) (ha : ∀ u : V, G.Adj v u → c u ≠ a) :
    IsRecoloringSeqFrom c (c.recolorVertex v a ha) [c, c.recolorVertex v a ha] :=
  ⟨isRecoloringSeq_cons_cons.mpr
    ⟨⟨v, fun _ hw ↦ (c.recolorVertex_of_ne v a ha hw).symm⟩, isRecoloringSeq_singleton G _⟩,
    rfl, rfl⟩

/-- Concatenating `L₁` and `L₂.tail` joins the endpoints of composable recoloring sequences. -/
theorem IsRecoloringSeqFrom.append {G : SimpleGraph V} {c₁ c₂ c₃ : G.Coloring α}
    {L₁ L₂ : List (G.Coloring α)}
    (h₁ : IsRecoloringSeqFrom c₁ c₂ L₁) (h₂ : IsRecoloringSeqFrom c₂ c₃ L₂) :
    IsRecoloringSeqFrom c₁ c₃ (L₁ ++ L₂.tail) := by
  rcases h₁ with ⟨hseq₁, hhead₁, hlast₁⟩
  rcases h₂ with ⟨hseq₂, hhead₂, hlast₂⟩
  rcases L₂ with _ | ⟨x, _ | ⟨y, L₂''⟩⟩
  · simp at hhead₂
  · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead₂ hlast₂
    obtain rfl : x = c₃ := hlast₂
    simpa [hhead₂] using ⟨hseq₁, hhead₁, hlast₁⟩
  · obtain ⟨hpair, htail⟩ := isRecoloringSeq_cons_cons.mp hseq₂
    simp only [List.head?_cons, Option.some.injEq] at hhead₂; subst hhead₂
    simp only [List.tail_cons]
    refine ⟨isRecoloringSeq_append.mpr ⟨hseq₁, htail, fun a ha b hb ↦ ?_⟩, ?_, ?_⟩
    · rw [hlast₁, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; exact hpair
    · cases L₁ with | nil => simp at hhead₁ | cons _ _ => exact hhead₁
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y L₂'')]; simpa using hlast₂

/-- Reversing a recoloring sequence from `c₁` to `c₂` yields one from `c₂` to `c₁`. -/
theorem IsRecoloringSeqFrom.reverse {G : SimpleGraph V} {c₁ c₂ : G.Coloring α}
    {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    IsRecoloringSeqFrom c₂ c₁ L.reverse :=
  ⟨isRecoloringSeq_reverse.mpr hL.1, by simp [List.head?_reverse, hL.2.2],
    by simp [List.getLast?_reverse, hL.2.1]⟩

/-- Pulling back a recoloring sequence along an injective graph homomorphism `f : H →g G` on a
nonempty domain yields a recoloring sequence on `H`. -/
theorem IsRecoloringSeq.comap_of_hom {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty W]
    (f : H →g G) (hf : Function.Injective f) {L : List (G.Coloring α)}
    (hL : G.IsRecoloringSeq α L) : H.IsRecoloringSeq α (L.map (·.comap f)) := by
  classical
  rw [isRecoloringSeq_iff, List.isChain_map]
  refine hL.imp fun a b ⟨v, hv⟩ ↦ ?_
  by_cases hmem : v ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hmem; exact ⟨u, fun w hw ↦ hv (f w) (hf.ne hw)⟩
  · obtain ⟨u⟩ := ‹Nonempty W›; exact ⟨u, fun w _ ↦ hv (f w) fun h ↦ hmem ⟨w, h⟩⟩

/-- Pulling back `IsRecoloringSeqFrom` along an injective homomorphism on a nonempty domain. -/
theorem IsRecoloringSeqFrom.comap_of_hom {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty W]
    (f : H →g G) (hf : Function.Injective f) {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)}
    (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    IsRecoloringSeqFrom (c₁.comap f) (c₂.comap f) (L.map (·.comap f)) :=
  ⟨hL.1.comap_of_hom f hf, by simp [List.head?_map, hL.2.1], by simp [List.getLast?_map, hL.2.2]⟩

/-- Transporting a list across `recoloringGraphIso e eα` preserves `IsRecoloringSeq`. -/
theorem Iso.isRecoloringSeq_map_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) (L : List (G.Coloring α)) :
    G'.IsRecoloringSeq β (L.map (recoloringGraphIso e eα)) ↔ G.IsRecoloringSeq α L := by
  simp only [isRecoloringSeq_iff, List.isChain_map]
  refine List.IsChain.iff fun c₁ c₂ ↦
    ⟨fun ⟨v', hv'⟩ ↦ ⟨e.symm v', fun w hw ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e v, fun w' hw' ↦ ?_⟩⟩
  · have hval := hv' (e w) fun h ↦ hw (by simp [← h])
    simp only [recoloringGraphIso_apply, e.symm_apply_apply] at hval; exact eα.injective hval
  · simpa [recoloringGraphIso_apply] using congrArg eα (hv (e.symm w') fun h ↦ hw' (by simp [← h]))

private lemma option_map_eq_some_of_inj {A B : Type*} {f : A → B} (hf : Function.Injective f)
    {o : Option A} {a : A} : o.map f = some (f a) ↔ o = some a :=
  ⟨fun h ↦ by rcases Option.map_eq_some_iff.mp h with ⟨_, hx, heq⟩; exact hf heq ▸ hx,
    fun h ↦ by simp [h]⟩

/-- Transporting a list across `recoloringGraphIso e eα` preserves `IsRecoloringSeqFrom`. -/
theorem IsRecoloringSeqFrom.map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (eα : α ≃ β) {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)} :
    IsRecoloringSeqFrom (recoloringGraphIso e eα c₁) (recoloringGraphIso e eα c₂)
      (L.map (recoloringGraphIso e eα)) ↔ IsRecoloringSeqFrom c₁ c₂ L := by
  simp only [isRecoloringSeqFrom_iff, Iso.isRecoloringSeq_map_iff, List.head?_map,
    List.getLast?_map, option_map_eq_some_of_inj (recoloringGraphIso e eα).injective]

/-- Post-composing a list with `f : α ↪ β` preserves and reflects `IsRecoloringSeqFrom`. -/
theorem IsRecoloringSeqFrom.recolorOfEmbedding {G : SimpleGraph V} (f : α ↪ β)
    {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)} :
    IsRecoloringSeqFrom (G.recolorOfEmbedding f c₁) (G.recolorOfEmbedding f c₂)
      (L.map (G.recolorOfEmbedding f)) ↔ IsRecoloringSeqFrom c₁ c₂ L := by
  simp only [isRecoloringSeqFrom_iff, isRecoloringSeq_iff, List.isChain_map, List.head?_map,
    List.getLast?_map, option_map_eq_some_of_inj (G.recolorOfEmbedding f).injective]
  refine and_congr (List.IsChain.iff fun _ _ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ by simp [coe_recolorOfEmbedding, f.injective.eq_iff]) Iff.rfl

/-- Number of steps along a list `L` of colorings at which vertex `v` changes its color. -/
def vertexRecolorCount {G : SimpleGraph V} {α : Type*} [DecidableEq α] :
    List (G.Coloring α) → V → ℕ
  | [], _ | [_], _ => 0
  | c₁ :: c₂ :: L, v => (if c₁ v = c₂ v then 0 else 1) + vertexRecolorCount (c₂ :: L) v

/-- Definitional expansion of `SimpleGraph.vertexRecolorCount`. -/
theorem vertexRecolorCount_def {G : SimpleGraph V} {α : Type*} [DecidableEq α]
    (L : List (G.Coloring α)) (v : V) :
    vertexRecolorCount L v = match L with
      | [] | [_] => 0
      | c₁ :: c₂ :: L' => (if c₁ v = c₂ v then 0 else 1) + vertexRecolorCount (c₂ :: L') v := by
  cases L with | nil => rfl | cons _ L' => cases L' <;> rfl

/-- The vertex recolor count of `[]` is `0`. -/
@[simp]
theorem vertexRecolorCount_nil {G : SimpleGraph V} {α : Type*} [DecidableEq α] (v : V) :
    vertexRecolorCount ([] : List (G.Coloring α)) v = 0 := rfl

/-- The vertex recolor count of `[c]` is `0`. -/
@[simp]
theorem vertexRecolorCount_singleton {G : SimpleGraph V} {α : Type*} [DecidableEq α]
    (c : G.Coloring α) (v : V) : vertexRecolorCount [c] v = 0 := rfl

/-- Recursive equation for `SimpleGraph.vertexRecolorCount` on lists of length at least `2`. -/
@[simp]
theorem vertexRecolorCount_cons_cons {G : SimpleGraph V} {α : Type*} [DecidableEq α]
    (c₁ c₂ : G.Coloring α) (L : List (G.Coloring α)) (v : V) :
    vertexRecolorCount (c₁ :: c₂ :: L) v =
      (if c₁ v = c₂ v then 0 else 1) + vertexRecolorCount (c₂ :: L) v := rfl

private lemma vertexRecolorCount_append_cons {G : SimpleGraph V} {α : Type*} [DecidableEq α] :
    ∀ (L₁ : List (G.Coloring α)) (c : G.Coloring α) (L₂ : List (G.Coloring α))
      (h₁ : L₁ ≠ []) (v : V),
      vertexRecolorCount (L₁ ++ c :: L₂) v =
        vertexRecolorCount L₁ v + (if (L₁.getLast h₁) v = c v then 0 else 1) +
          vertexRecolorCount (c :: L₂) v
  | [], _, _, h₁, _ => (h₁ rfl).elim
  | [c₁], c₂, L₂, _, v => by
    simp only [List.singleton_append, vertexRecolorCount_cons_cons,
      vertexRecolorCount_singleton, zero_add, List.getLast_singleton]; rfl
  | a :: b :: L₁', c, L₂, _, v => by
    have ih := vertexRecolorCount_append_cons (b :: L₁') c L₂ (List.cons_ne_nil b L₁') v
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, vertexRecolorCount_cons_cons, ih,
      vertexRecolorCount_cons_cons, List.getLast_cons_cons]
    omega

/-- Reversing a coloring list leaves `SimpleGraph.vertexRecolorCount` unchanged. -/
@[simp]
theorem vertexRecolorCount_reverse {G : SimpleGraph V} {α : Type*} [DecidableEq α] :
    ∀ (L : List (G.Coloring α)) (v : V), vertexRecolorCount L.reverse v = vertexRecolorCount L v
  | [], _ | [_], _ => rfl
  | a :: b :: L, v => by
    have ih := vertexRecolorCount_reverse (b :: L) v
    have hrevne : (b :: L).reverse ≠ [] := by simp
    have hlast : (b :: L).reverse.getLast hrevne = b := by simp
    rw [List.reverse_cons (a := a), vertexRecolorCount_append_cons _ a [] hrevne v,
      hlast, ih, vertexRecolorCount_cons_cons, vertexRecolorCount_singleton]
    by_cases hab : a v = b v <;> simp [hab, eq_comm]; omega

/-- Concatenating `L₁` and `L₂` adds `vertexRecolorCount` whenever `L₁.getLast? = L₂.head?`. -/
theorem vertexRecolorCount_append_of_getLast?_eq_head? {G : SimpleGraph V} {α : Type*}
    [DecidableEq α] {L₁ L₂ : List (G.Coloring α)} (h : L₁.getLast? = L₂.head?) (v : V) :
    vertexRecolorCount (L₁ ++ L₂) v = vertexRecolorCount L₁ v + vertexRecolorCount L₂ v := by
  cases L₁ with
  | nil => cases L₂ <;> simp_all
  | cons a L₁' => cases L₂ with
    | nil => simp at h
    | cons b L₂' =>
      have h₁ : a :: L₁' ≠ [] := List.cons_ne_nil a L₁'
      rw [List.getLast?_eq_some_getLast h₁, List.head?_cons, Option.some.injEq] at h
      rw [vertexRecolorCount_append_cons _ b L₂' h₁ v, h]; simp

/-- Every vertex changes color at most `L.length - 1` times along `L`. -/
theorem vertexRecolorCount_le_length_sub_one {G : SimpleGraph V} {α : Type*} [DecidableEq α] :
    ∀ (L : List (G.Coloring α)) (v : V), vertexRecolorCount L v ≤ L.length - 1
  | [], _ | [_], _ => by simp
  | a :: b :: L, v => by
    have ih := vertexRecolorCount_le_length_sub_one (b :: L) v
    simp only [vertexRecolorCount_cons_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    split_ifs <;> omega

end RecoloringSequences

/-! ### Walk Compression and Diameter Bridges -/

section WalkAndDiameter

variable {V α : Type*}

private lemma exists_walk_aux {G : SimpleGraph V} {α : Type*} :
    ∀ (L : List (G.Coloring α)) {c₁ c₂ : G.Coloring α},
      G.IsRecoloringSeq α L → L.head? = some c₁ → L.getLast? = some c₂ →
      ∃ w : (G.recoloringGraph α).Walk c₁ c₂, w.length ≤ L.length - 1
  | [], _, _, _, hhead, _ => by simp at hhead
  | [c], _, _, _, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead hlast; exact ⟨Walk.nil, by simp⟩
  | a :: b :: L, _, c₂, hseq, hhead, hlast => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have hlast' : (b :: L).getLast? = some c₂ := by simpa using hlast
    obtain ⟨w, hw⟩ := exists_walk_aux (b :: L) htail rfl hlast'
    by_cases hab : a = b
    · subst hab; exact ⟨w, hw.trans (by simp)⟩
    · simp only [List.length_cons, Nat.add_sub_cancel] at hw ⊢
      exact ⟨Walk.cons (recoloringGraph_adj.mpr ⟨hab, hstep⟩) w,
        by rw [Walk.length_cons]; omega⟩

/-- Every recoloring sequence `L` from `c₁` to `c₂` compresses to a walk in `G.recoloringGraph α`
of length at most `L.length - 1`. -/
theorem IsRecoloringSeqFrom.exists_walk {G : SimpleGraph V} {α : Type*}
    {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    ∃ w : (G.recoloringGraph α).Walk c₁ c₂, w.length ≤ L.length - 1 :=
  exists_walk_aux L hL.1 hL.2.1 hL.2.2

/-- Any recoloring sequence from `c₁` to `c₂` yields reachability in `G.recoloringGraph α`. -/
theorem IsRecoloringSeqFrom.reachable {G : SimpleGraph V} {α : Type*}
    {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    (G.recoloringGraph α).Reachable c₁ c₂ := let ⟨w, _⟩ := hL.exists_walk; ⟨w⟩

/-- Along `L`, the sum of per-vertex recolor counts is at most `L.length - 1`. -/
theorem IsRecoloringSeq.sum_vertexRecolorCount_le_length_sub_one {G : SimpleGraph V}
    {α : Type*} [Fintype V] [DecidableEq α] :
    ∀ {L : List (G.Coloring α)},
      G.IsRecoloringSeq α L → ∑ v : V, vertexRecolorCount L v ≤ L.length - 1
  | [], _ | [_], _ => by simp
  | a :: b :: L, hL => by
    classical
    obtain ⟨⟨v₀, hv₀⟩, htail⟩ := isRecoloringSeq_cons_cons.mp hL
    have ih := IsRecoloringSeq.sum_vertexRecolorCount_le_length_sub_one htail
    have hstep : ∑ v : V, (if a v = b v then 0 else 1) ≤ 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
        Finset.sum_eq_zero fun v hv ↦ by simp [hv₀ v (Finset.mem_erase.mp hv).1], add_zero]
      split_ifs <;> omega
    have hsum : ∑ v : V, vertexRecolorCount (a :: b :: L) v =
        (∑ v : V, (if a v = b v then 0 else 1)) + ∑ v : V, vertexRecolorCount (b :: L) v := by
      simp_rw [vertexRecolorCount_cons_cons, Finset.sum_add_distrib]
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢; omega

private lemma exists_walk_sum_aux {G : SimpleGraph V} {α : Type*} [Fintype V] [DecidableEq α] :
    ∀ (L : List (G.Coloring α)) {c₁ c₂ : G.Coloring α},
      G.IsRecoloringSeq α L → L.head? = some c₁ → L.getLast? = some c₂ →
      ∃ w : (G.recoloringGraph α).Walk c₁ c₂, w.length ≤ ∑ v : V, vertexRecolorCount L v
  | [], _, _, _, hhead, _ => by simp at hhead
  | [c], _, _, _, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead hlast; exact ⟨Walk.nil, by simp⟩
  | a :: b :: L, _, c₂, hseq, hhead, hlast => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have hlast' : (b :: L).getLast? = some c₂ := by simpa using hlast
    obtain ⟨w, hw⟩ := exists_walk_sum_aux (b :: L) htail rfl hlast'
    by_cases hab : a = b
    · subst hab; exact ⟨w, hw.trans (by simp)⟩
    · obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hab
      have hsplit₁ := Finset.add_sum_erase Finset.univ
        (fun v : V ↦ vertexRecolorCount (b :: L) v) (Finset.mem_univ v₀)
      have hsplit₂ := Finset.add_sum_erase Finset.univ
        (fun v : V ↦ vertexRecolorCount (a :: b :: L) v) (Finset.mem_univ v₀)
      have h0 : vertexRecolorCount (a :: b :: L) v₀ = 1 + vertexRecolorCount (b :: L) v₀ := by
        simp [hv₀]
      have hsub : ∑ v ∈ Finset.univ.erase v₀, vertexRecolorCount (b :: L) v ≤
          ∑ v ∈ Finset.univ.erase v₀, vertexRecolorCount (a :: b :: L) v :=
        Finset.sum_le_sum fun v _ ↦ by simp only [vertexRecolorCount_cons_cons]; omega
      exact ⟨Walk.cons (recoloringGraph_adj.mpr ⟨hab, hstep⟩) w, by rw [Walk.length_cons]; omega⟩

/-- Every recoloring sequence `L` from `c₁` to `c₂` compresses to a walk in `G.recoloringGraph α`
of length at most `∑ v : V, vertexRecolorCount L v`. -/
theorem IsRecoloringSeqFrom.exists_walk_length_le_sum_vertexRecolorCount {G : SimpleGraph V}
    {α : Type*} [Fintype V] [DecidableEq α] {c₁ c₂ : G.Coloring α}
    {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    ∃ w : (G.recoloringGraph α).Walk c₁ c₂, w.length ≤ ∑ v : V, vertexRecolorCount L v :=
  exists_walk_sum_aux L hL.1 hL.2.1 hL.2.2

/-- The support of any walk in `G.recoloringGraph α` is a recoloring sequence between its
endpoints. -/
theorem isRecoloringSeqFrom_support {G : SimpleGraph V} {α : Type*} {c₁ c₂ : G.Coloring α}
    (w : (G.recoloringGraph α).Walk c₁ c₂) : IsRecoloringSeqFrom c₁ c₂ w.support :=
  ⟨w.isChain_adj_support.imp fun _ _ hadj ↦ hadj.2,
    by rw [List.head?_eq_some_head w.support_ne_nil, w.head_support],
    by rw [List.getLast?_eq_some_getLast w.support_ne_nil, w.getLast_support]⟩

/-- Two colorings are reachable in `recoloringGraph` iff a recoloring sequence joins them. -/
theorem reachable_recoloringGraph_iff_exists_isRecoloringSeqFrom {G : SimpleGraph V} {α : Type*}
    {c₁ c₂ : G.Coloring α} :
    (G.recoloringGraph α).Reachable c₁ c₂ ↔ ∃ L, IsRecoloringSeqFrom c₁ c₂ L :=
  ⟨fun ⟨w⟩ ↦ ⟨w.support, isRecoloringSeqFrom_support w⟩, fun ⟨_, hL⟩ ↦ hL.reachable⟩

/-- A recoloring sequence `L` from `c₁` to `c₂` bounds `edist c₁ c₂` by `L.length - 1`. -/
theorem edist_recoloringGraph_le_of_isRecoloringSeqFrom {G : SimpleGraph V} {α : Type*}
    {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    (G.recoloringGraph α).edist c₁ c₂ ≤ (L.length - 1 : ℕ) :=
  let ⟨w, hw⟩ := hL.exists_walk; (edist_le w).trans (Nat.cast_le.mpr hw)

/-- A recoloring sequence `L` from `c₁` to `c₂` bounds `dist c₁ c₂` by `L.length - 1`. -/
theorem dist_recoloringGraph_le_of_isRecoloringSeqFrom {G : SimpleGraph V} {α : Type*}
    {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)} (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    (G.recoloringGraph α).dist c₁ c₂ ≤ L.length - 1 :=
  let ⟨w, hw⟩ := hL.exists_walk; (dist_le w).trans hw

/-- A recoloring sequence `L` bounds `edist c₁ c₂` by `∑ v : V, vertexRecolorCount L v`. -/
theorem edist_recoloringGraph_le_sum_vertexRecolorCount {G : SimpleGraph V} {α : Type*}
    [Fintype V] [DecidableEq α] {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)}
    (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    (G.recoloringGraph α).edist c₁ c₂ ≤ ∑ v : V, vertexRecolorCount L v :=
  let ⟨w, hw⟩ := hL.exists_walk_length_le_sum_vertexRecolorCount
  (edist_le w).trans (Nat.cast_le.mpr hw)

/-- A recoloring sequence `L` bounds `dist c₁ c₂` by `∑ v : V, vertexRecolorCount L v`. -/
theorem dist_recoloringGraph_le_sum_vertexRecolorCount {G : SimpleGraph V} {α : Type*}
    [Fintype V] [DecidableEq α] {c₁ c₂ : G.Coloring α} {L : List (G.Coloring α)}
    (hL : IsRecoloringSeqFrom c₁ c₂ L) :
    (G.recoloringGraph α).dist c₁ c₂ ≤ ∑ v : V, vertexRecolorCount L v :=
  let ⟨w, hw⟩ := hL.exists_walk_length_le_sum_vertexRecolorCount; (dist_le w).trans hw

/-- Uniform `L.length - 1 ≤ D` recoloring sequences bound `(G.recoloringGraph α).ediam` by `D`. -/
theorem ediam_recoloringGraph_le_of_forall {G : SimpleGraph V} {α : Type*} {D : ℕ}
    (h : ∀ c₁ c₂ : G.Coloring α, ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ L.length - 1 ≤ D) :
    (G.recoloringGraph α).ediam ≤ D :=
  ediam_le_of_edist_le fun c₁ c₂ ↦ let ⟨_, hL, hlen⟩ := h c₁ c₂
    (edist_recoloringGraph_le_of_isRecoloringSeqFrom hL).trans (Nat.cast_le.mpr hlen)

/-- Uniform `L.length - 1 ≤ D` recoloring sequences bound `(G.recoloringGraph α).diam` by `D`. -/
theorem diam_recoloringGraph_le_of_forall {G : SimpleGraph V} {α : Type*} {D : ℕ}
    (h : ∀ c₁ c₂ : G.Coloring α, ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ L.length - 1 ≤ D) :
    (G.recoloringGraph α).diam ≤ D :=
  ENat.toNat_le_of_le_natCast (ediam_recoloringGraph_le_of_forall h)

/-- If `G` is `k`-colorable and every pair of `k`-colorings is joined by a recoloring sequence of at
most `D` steps, then `G` is `k`-mixing. -/
theorem isKMixing_of_forall {G : SimpleGraph V} {k D : ℕ} (hcol : G.Colorable k)
    (h : ∀ c₁ c₂ : G.Coloring (Fin k), ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ L.length - 1 ≤ D) :
    G.IsKMixing k :=
  { preconnected := fun c₁ c₂ ↦ let ⟨_, hL, _⟩ := h c₁ c₂; hL.reachable, nonempty := hcol }

/-- Uniform per-vertex recolor count bounds `≤ d` yield
`(G.recoloringGraph α).ediam ≤ Fintype.card V * d`. -/
theorem ediam_recoloringGraph_le_of_forall_vertexRecolorCount_le {G : SimpleGraph V} {α : Type*}
    [Fintype V] [DecidableEq α] {d : ℕ}
    (h : ∀ c₁ c₂ : G.Coloring α,
      ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ ∀ v : V, vertexRecolorCount L v ≤ d) :
    (G.recoloringGraph α).ediam ≤ Fintype.card V * d := by
  refine ediam_le_of_edist_le fun c₁ c₂ ↦ ?_
  obtain ⟨L, hL, hcnt⟩ := h c₁ c₂
  have hsum : ∑ v : V, vertexRecolorCount L v ≤ Fintype.card V * d :=
    (Finset.sum_le_sum fun v _ ↦ hcnt v).trans (by simp [Finset.sum_const])
  exact (edist_recoloringGraph_le_sum_vertexRecolorCount hL).trans (Nat.cast_le.mpr hsum)

/-- Uniform per-vertex recolor count bounds `≤ d` yield
`(G.recoloringGraph α).diam ≤ Fintype.card V * d`. -/
theorem diam_recoloringGraph_le_of_forall_vertexRecolorCount_le {G : SimpleGraph V} {α : Type*}
    [Fintype V] [DecidableEq α] {d : ℕ}
    (h : ∀ c₁ c₂ : G.Coloring α,
      ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ ∀ v : V, vertexRecolorCount L v ≤ d) :
    (G.recoloringGraph α).diam ≤ Fintype.card V * d :=
  ENat.toNat_le_of_le_natCast (ediam_recoloringGraph_le_of_forall_vertexRecolorCount_le h)

end WalkAndDiameter

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The tautological coloring `(completeGraph V).selfColoring` is frozen for every `V`. -/
theorem Coloring.isFrozen_selfColoring_completeGraph (V : Type*) :
    ((completeGraph V).selfColoring).IsFrozen := fun v a hne ↦
  ⟨a, (top_adj v a).mpr hne.symm, rfl⟩

/-- For `k ≥ 2`, `completeGraph (Fin k)` fails `k`-mixing via its frozen tautological coloring. -/
theorem not_isKMixing_completeGraph_fin {k : ℕ} (hk : 2 ≤ k) :
    ¬ (completeGraph (Fin k)).IsKMixing k := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact (Coloring.isFrozen_selfColoring_completeGraph (Fin k)).not_isKMixing hk

/-- On `completeGraph (Fin 2)` (`[Nontrivial (Fin 2)]`), `IsKMixing (completeGraph (Fin 2)) 2`
fails. -/
theorem not_isKMixing_completeGraph_two_two :
    Nontrivial (Fin 2) ∧ ¬ (completeGraph (Fin 2)).IsKMixing 2 :=
  ⟨inferInstance, not_isKMixing_completeGraph_fin (by decide)⟩

/-- On `completeGraph (Fin 2)`, the `2`-recoloring graph has extended diameter `⊤`. -/
theorem ediam_recoloringGraph_completeGraph_two_two :
    ((completeGraph (Fin 2)).recoloringGraph (Fin 2)).ediam = ⊤ :=
  (Coloring.isFrozen_selfColoring_completeGraph (Fin 2)).ediam_eq_top (by decide)

private lemma adj_completeGraph_fin_two_of_ne {c : (completeGraph (Fin 2)).Coloring (Fin 3)}
    {v : Fin 2} {a : Fin 3} (ha : a ≠ c (1 - v)) :
    ∀ u : Fin 2, (completeGraph (Fin 2)).Adj v u → c u ≠ a := by
  intro u huv
  have hu : u = 1 - v := by fin_cases v <;> fin_cases u <;> simp_all
  exact hu ▸ ha.symm

private lemma exists_ne_finThree (a b : Fin 3) : ∃ m : Fin 3, m ≠ a ∧ m ≠ b := by
  fin_cases a <;> fin_cases b <;>
    (first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩)

private lemma recolor_k2_two_step (c₁ c₂ : (completeGraph (Fin 2)).Coloring (Fin 3))
    (v : Fin 2) (hv : c₂ v ≠ c₁ (1 - v)) :
    ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ L.length - 1 ≤ 3 := by
  have ha0 := adj_completeGraph_fin_two_of_ne (c := c₁) (v := v) (by simpa using hv)
  let c' := c₁.recolorVertex v (c₂ v) ha0
  have h01 : c₂ (1 - v) ≠ c₂ v := c₂.valid (by fin_cases v <;> decide)
  have h11 : 1 - (1 - v) = v := by fin_cases v <;> decide
  have ha1 : ∀ u : Fin 2, (completeGraph (Fin 2)).Adj (1 - v) u → c' u ≠ c₂ (1 - v) :=
    adj_completeGraph_fin_two_of_ne (c := c') (v := 1 - v) (by simpa [c', h11] using h01)
  have hfin : c'.recolorVertex (1 - v) (c₂ (1 - v)) ha1 = c₂ := by
    ext u; fin_cases v <;> fin_cases u <;> simp [c', Coloring.recolorVertex_of_ne]
  exact ⟨_, hfin ▸ (IsRecoloringSeqFrom.of_recolorVertex c₁ v (c₂ v) ha0).append
    (IsRecoloringSeqFrom.of_recolorVertex c' (1 - v) (c₂ (1 - v)) ha1), by simp⟩

private lemma recolor_completeGraph_two_three (c₁ c₂ : (completeGraph (Fin 2)).Coloring (Fin 3)) :
    ∃ L, IsRecoloringSeqFrom c₁ c₂ L ∧ L.length - 1 ≤ 3 := by
  by_cases hc0 : c₂ 0 ≠ c₁ 1
  · exact recolor_k2_two_step c₁ c₂ 0 hc0
  · push Not at hc0
    by_cases hc1 : c₂ 1 ≠ c₁ 0
    · exact recolor_k2_two_step c₁ c₂ 1 hc1
    · push Not at hc1
      obtain ⟨m, hm0, hm1⟩ := exists_ne_finThree (c₁ 0) (c₁ 1)
      have ha0 : ∀ u : Fin 2, (completeGraph (Fin 2)).Adj 0 u → c₁ u ≠ m :=
        adj_completeGraph_fin_two_of_ne (c := c₁) (v := 0) (by simpa using hm1)
      let d₁ := c₁.recolorVertex 0 m ha0
      have ha1 : ∀ u : Fin 2, (completeGraph (Fin 2)).Adj 1 u → d₁ u ≠ c₂ 1 :=
        adj_completeGraph_fin_two_of_ne (c := d₁) (v := 1) (by simpa [d₁, hc1] using hm0.symm)
      let d₂ := d₁.recolorVertex 1 (c₂ 1) ha1
      have h01 : c₂ 0 ≠ c₂ 1 := c₂.valid (by decide)
      have ha2 : ∀ u : Fin 2, (completeGraph (Fin 2)).Adj 0 u → d₂ u ≠ c₂ 0 :=
        adj_completeGraph_fin_two_of_ne (c := d₂) (v := 0) (by simpa [d₂] using h01)
      have hfin : d₂.recolorVertex 0 (c₂ 0) ha2 = c₂ := by
        ext v; fin_cases v <;> simp [d₂, Coloring.recolorVertex_of_ne]
      exact ⟨_, hfin ▸ ((IsRecoloringSeqFrom.of_recolorVertex c₁ 0 m ha0).append
        (IsRecoloringSeqFrom.of_recolorVertex d₁ 1 (c₂ 1) ha1)).append
        (IsRecoloringSeqFrom.of_recolorVertex d₂ 0 (c₂ 0) ha2), by simp⟩

/-- Adding a third color makes `completeGraph (Fin 2)` `3`-mixing. -/
theorem isKMixing_completeGraph_two_three : (completeGraph (Fin 2)).IsKMixing 3 :=
  isKMixing_of_forall ⟨Coloring.mk Fin.castSucc fun {u v} h heq ↦
    (top_adj u v).mp h (Fin.castSucc_injective 2 heq)⟩ recolor_completeGraph_two_three

/-- The `3`-recoloring graph of `completeGraph (Fin 2)` has extended diameter at most `3`. -/
theorem ediam_recoloringGraph_completeGraph_two_three_le :
    ((completeGraph (Fin 2)).recoloringGraph (Fin 3)).ediam ≤ 3 :=
  ediam_recoloringGraph_le_of_forall recolor_completeGraph_two_three

/-- The `3`-recoloring graph of `completeGraph (Fin 2)` has exact extended diameter `3`. -/
theorem ediam_recoloringGraph_completeGraph_two_three :
    ((completeGraph (Fin 2)).recoloringGraph (Fin 3)).ediam = 3 := by
  refine le_antisymm ediam_recoloringGraph_completeGraph_two_three_le ?_
  let c₀ : (completeGraph (Fin 2)).Coloring (Fin 3) := Coloring.mk Fin.castSucc
    fun {u v} h heq ↦ (top_adj u v).mp h (Fin.castSucc_injective 2 heq)
  let c₁ : (completeGraph (Fin 2)).Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ Fin.castSucc (1 - v)) fun {u v} h heq ↦ by
      fin_cases u <;> fin_cases v <;> simp_all
  have hne : c₀ ≠ c₁ := fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide)
  have hnadj : ¬ ((completeGraph (Fin 2)).recoloringGraph (Fin 3)).Adj c₀ c₁ := by
    rintro ⟨_, v, heq⟩
    fin_cases v <;> [exact absurd (heq 1 (by decide)) (by decide);
      exact absurd (heq 0 (by decide)) (by decide)]
  have hcommon : ((completeGraph (Fin 2)).recoloringGraph (Fin 3)).commonNeighbors c₀ c₁ = ∅ := by
    ext c
    simp only [Set.mem_empty_iff_false, iff_false, mem_commonNeighbors, not_and]
    rintro ⟨_, v₀, heq₀⟩ ⟨_, v₁, heq₁⟩
    have hbad := c.valid (by decide : (completeGraph (Fin 2)).Adj 0 1)
    fin_cases v₀ <;> fin_cases v₁
    · exact absurd ((heq₀ 1 (by decide)).trans (heq₁ 1 (by decide)).symm) (by decide)
    · exact hbad (((heq₁ 0 (by decide)).symm.trans rfl).trans (heq₀ 1 (by decide)))
    · exact hbad (((heq₀ 0 (by decide)).symm.trans rfl).trans (heq₁ 1 (by decide)))
    · exact absurd ((heq₀ 0 (by decide)).trans (heq₁ 0 (by decide)).symm) (by decide)
  have hlt : (2 : ℕ∞) < ((completeGraph (Fin 2)).recoloringGraph (Fin 3)).edist c₀ c₁ :=
    two_lt_edist_iff.mpr ⟨hne, hnadj, hcommon⟩
  exact ((ENat.add_one_le_iff (by decide)).mpr hlt).trans edist_le_ediam

/-- The `3`-recoloring graph of `completeGraph (Fin 2)` has exact finite diameter `3`. -/
theorem diam_recoloringGraph_completeGraph_two_three :
    ((completeGraph (Fin 2)).recoloringGraph (Fin 3)).diam = 3 := by
  simp [diam, ediam_recoloringGraph_completeGraph_two_three]

end Witnesses

end SimpleGraph
