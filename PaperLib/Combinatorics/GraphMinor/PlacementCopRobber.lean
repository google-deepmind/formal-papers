module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Placement-Bounded Vertex-Robber Cops-and-Robber Games

This module develops the vertex-robber `q`-placement `k`-cops-and-robber game on undirected simple
graphs over arbitrary (possibly infinite) universe-polymorphic vertex types, in Lean with standard
Lean axioms:

1. **Non-monotone and monotone placement games**:
   - `SimpleGraph.VertexCopWinFrom` and `SimpleGraph.IsVertexPlacementCopWin`: inductive winning
     predicate for `k` cops on the board with a remaining budget of `rem` cop placements,
     separating zero-cost cop-removal steps (`drop`) from unit-cost helicopter cop placements
     (`place`) during which the robber may traverse any walk avoiding the prior cop configuration.
   - `SimpleGraph.MonVertexCopWinFrom` and `SimpleGraph.IsMonVertexPlacementCopWin`: the monotone
     variant in which `drop` steps are forbidden from expanding the robber's reachable unblocked
     region, together with the forgetful implications `MonVertexCopWinFrom.vertexCopWinFrom` and
     `IsMonVertexPlacementCopWin.isVertexPlacementCopWin`.
   - Parameter monotonicity (`mono_cops`, `mono_rem`, `mono_placements`), spanning-subgraph
     anti-monotonicity (`anti`), and graph isomorphism invariance (`of_iso`,
     `Iso.isVertexPlacementCopWin_iff`, `Iso.isMonVertexPlacementCopWin_iff`).
2. **Simultaneous removal-and-placement equivalence**:
   - `SimpleGraph.SimVertexCopWinFrom` and `SimpleGraph.IsSimVertexPlacementCopWin`: variant
     allowing cops to drop a subset of current cops and place one new cop in a single combined
     move while the robber avoids the retained cops `X ∩ X'`.
   - `SimpleGraph.simVertexCopWinFrom_iff_vertexCopWinFrom` and
     `SimpleGraph.isSimVertexPlacementCopWin_iff`: exact equivalence with the two-phase `drop` /
     `place` formulation without exceeding the board cap `k`.
3. **Boundary characterizations and concrete witnesses**:
   - Exact characterizations of the degenerate regimes `k = 0` and `q = 0` (`IsEmpty V`) and the
     unit regimes `k = 1` with `1 ≤ q` and `q = 1` with `1 ≤ k` (`G = ⊥`).
   - Non-degenerate winning strategy on `pathGraph 3` for `(k, q) = (2, 2)` and sharpness
     obstructions on complete graphs `completeGraph V` whenever `k < Nat.card V` (in particular on
     `completeGraph (Fin 3)` for `k = 2` and arbitrary `q`).

## Main declarations

* `SimpleGraph.VertexCopWinFrom`, `SimpleGraph.IsVertexPlacementCopWin`,
  `SimpleGraph.VertexCopWinFrom.mono_cops`, `SimpleGraph.VertexCopWinFrom.mono_rem`,
  `SimpleGraph.VertexCopWinFrom.anti`, `SimpleGraph.VertexCopWinFrom.of_iso`,
  `SimpleGraph.Iso.isVertexPlacementCopWin_iff`.
* `SimpleGraph.MonVertexCopWinFrom`, `SimpleGraph.IsMonVertexPlacementCopWin`,
  `SimpleGraph.MonVertexCopWinFrom.vertexCopWinFrom`,
  `SimpleGraph.IsMonVertexPlacementCopWin.isVertexPlacementCopWin`,
  `SimpleGraph.MonVertexCopWinFrom.mono_cops`, `SimpleGraph.MonVertexCopWinFrom.mono_rem`,
  `SimpleGraph.MonVertexCopWinFrom.of_iso`, `SimpleGraph.Iso.isMonVertexPlacementCopWin_iff`.
* `SimpleGraph.SimVertexCopWinFrom`, `SimpleGraph.IsSimVertexPlacementCopWin`,
  `SimpleGraph.simVertexCopWinFrom_iff_vertexCopWinFrom`,
  `SimpleGraph.isSimVertexPlacementCopWin_iff`.
* `SimpleGraph.not_vertexCopWinFrom_zero`, `SimpleGraph.isVertexPlacementCopWin_of_isEmpty`,
  `SimpleGraph.isVertexPlacementCopWin_zero_left_iff`,
  `SimpleGraph.isVertexPlacementCopWin_zero_right_iff`,
  `SimpleGraph.isMonVertexPlacementCopWin_of_eq_bot`,
  `SimpleGraph.isVertexPlacementCopWin_of_eq_bot`,
  `SimpleGraph.eq_bot_of_isVertexPlacementCopWin_one_left`,
  `SimpleGraph.eq_bot_of_isVertexPlacementCopWin_one_right`,
  `SimpleGraph.isVertexPlacementCopWin_one_left_iff`,
  `SimpleGraph.isVertexPlacementCopWin_one_right_iff`.
* `SimpleGraph.isMonVertexPlacementCopWin_pathGraph_three`,
  `SimpleGraph.isVertexPlacementCopWin_pathGraph_three`,
  `SimpleGraph.not_isVertexPlacementCopWin_completeGraph`,
  `SimpleGraph.not_isVertexPlacementCopWin_completeGraph_fin3`.

## References

* Isolde Adler, Eva Fluck, *Monotonicity of the cops and robber game for bounded depth
  treewidth*, arXiv:2402.09139 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Non-Monotone and Monotone Vertex-Robber Placement Games -/

/-- Winning positions `(X, r, rem)` in the non-monotone vertex-robber `k`-cops-and-robber game on
`G` with cop configuration `X : Set V`, robber vertex `r : V`, and remaining placement budget
`rem : ℕ`. A `drop` move restricts `X` to a finite subset `X' ⊆ X` of size at most `k` at zero
placement cost, after which the robber may traverse any `X'`-avoiding walk; a `place` move adds a
cop at `v` (requiring `(insert v X).Finite` and `(insert v X).ncard ≤ k`) at unit placement cost,
while the robber may traverse any `X`-avoiding walk to a vertex outside `insert v X`. -/
inductive VertexCopWinFrom (G : SimpleGraph V) (k : ℕ) : Set V → V → ℕ → Prop
  | drop {X X' : Set V} {r : V} {rem : ℕ}
      (hsub : X' ⊆ X)
      (hX' : X'.Finite ∧ X'.ncard ≤ k)
      (hwin : ∀ r' : V, r' ∉ X' →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X') →
        VertexCopWinFrom G k X' r' rem) :
      VertexCopWinFrom G k X r rem
  | place {X : Set V} (v : V) {r : V} {rem : ℕ}
      (hfin : (insert v X).Finite)
      (hcard : (insert v X).ncard ≤ k)
      (hwin : ∀ r' : V, r' ∉ insert v X →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X) →
        VertexCopWinFrom G k (insert v X) r' rem) :
      VertexCopWinFrom G k X r (rem + 1)

/-- A simple graph `G` is `(k, q)`-cop-win in the non-monotone vertex-robber placement game if `k`
cops making at most `q` placements can capture the robber from every initial vertex `r` starting
with an empty cop set. -/
def IsVertexPlacementCopWin (G : SimpleGraph V) (k q : ℕ) : Prop :=
  ∀ r : V, G.VertexCopWinFrom k ∅ r q

theorem isVertexPlacementCopWin_def (G : SimpleGraph V) (k q : ℕ) :
    G.IsVertexPlacementCopWin k q = ∀ r : V, G.VertexCopWinFrom k ∅ r q := by
  rfl

@[simp, grind =]
theorem isVertexPlacementCopWin_iff {G : SimpleGraph V} {k q : ℕ} :
    G.IsVertexPlacementCopWin k q ↔ ∀ r : V, G.VertexCopWinFrom k ∅ r q := by
  rfl

/-- Increasing the cop cap `k` preserves winning positions in the non-monotone game. -/
theorem VertexCopWinFrom.mono_cops {G : SimpleGraph V} {k₁ k₂ : ℕ} {X : Set V} {r : V} {rem : ℕ}
    (hk : k₁ ≤ k₂) (h : G.VertexCopWinFrom k₁ X r rem) : G.VertexCopWinFrom k₂ X r rem := by
  induction h with
  | drop hsub hX' _ ih =>
    exact .drop hsub ⟨hX'.1, hX'.2.trans hk⟩ ih
  | place v hfin hcard _ ih =>
    exact .place v hfin (hcard.trans hk) ih

/-- Increasing the remaining placement budget `rem` preserves winning positions in the
non-monotone game. -/
theorem VertexCopWinFrom.mono_rem {G : SimpleGraph V} {k : ℕ} {X : Set V} {r : V} {rem₁ rem₂ : ℕ}
    (hrem : rem₁ ≤ rem₂) (h : G.VertexCopWinFrom k X r rem₁) : G.VertexCopWinFrom k X r rem₂ := by
  induction h generalizing rem₂ with
  | drop hsub hX' _ ih =>
    exact .drop hsub hX' fun r' hr' hp ↦ ih r' hr' hp hrem
  | @place X v r rem hfin hcard _ ih =>
    obtain ⟨rem₂', rfl⟩ : ∃ m, rem₂ = m + 1 := ⟨rem₂ - 1, by omega⟩
    have hle : rem ≤ rem₂' := by omega
    exact .place v hfin hcard fun r' hr' hp ↦ ih r' hr' hp hle

/-- Deleting edges from `G` restricts robber walks and preserves cop-winning positions. -/
theorem VertexCopWinFrom.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} {X : Set V} {r : V} {rem : ℕ}
    (hle : G₁ ≤ G₂) (h : G₂.VertexCopWinFrom k X r rem) : G₁.VertexCopWinFrom k X r rem := by
  induction h with
  | drop hsub hX' _ ih =>
    refine .drop hsub hX' fun r' hr' ⟨p, hp⟩ ↦ ih r' hr' ⟨p.mapLe hle, ?_⟩
    intro w hw
    rw [Walk.support_map] at hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact hp u hu
  | place v hfin hcard _ ih =>
    refine .place v hfin hcard fun r' hr' ⟨p, hp⟩ ↦ ih r' hr' ⟨p.mapLe hle, ?_⟩
    intro w hw
    rw [Walk.support_map] at hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact hp u hu

private lemma walk_avoid_symm_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} {r : V} {r' : W}
    (hp : ∃ p : H.Walk (e r) r', ∀ w ∈ p.support, w ∉ e '' S) :
    ∃ q : G.Walk r (e.symm r'), ∀ w ∈ q.support, w ∉ S := by
  rcases hp with ⟨p, hp⟩
  refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply r) rfl, fun w hw hwS ↦ ?_⟩
  rw [Walk.support_copy, Walk.support_map] at hw
  rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
  exact hp u hu ⟨e.symm u, hwS, e.apply_symm_apply u⟩

private lemma walk_avoid_map_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} {r : V} {r' : W}
    (hq : ∃ q : G.Walk r (e.symm r'), ∀ w ∈ q.support, w ∉ S) :
    ∃ p : H.Walk (e r) r', ∀ u ∈ p.support, u ∉ e '' S := by
  rcases hq with ⟨q, hq⟩
  refine ⟨(q.map e.toHom).copy rfl (e.apply_symm_apply r'), fun u hu huS ↦ ?_⟩
  rw [Walk.support_copy, Walk.support_map] at hu
  rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
  rcases huS with ⟨w', hw'S, hw'eq⟩
  exact hq w hw (e.injective hw'eq ▸ hw'S)

/-- Graph isomorphisms transport winning positions in the non-monotone vertex-robber game. -/
theorem VertexCopWinFrom.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    {X : Set V} {r : V} {rem : ℕ} (h : G.VertexCopWinFrom k X r rem) :
    H.VertexCopWinFrom k (e '' X) (e r) rem := by
  induction h with
  | @drop X X' r rem hsub hX' _ ih =>
    refine .drop (Set.image_mono hsub)
      ⟨hX'.1.image e, (Set.ncard_image_le hX'.1).trans hX'.2⟩ fun r' hr' hp ↦ ?_
    have hr₀ : e.symm r' ∉ X' := fun hmem ↦ hr' ⟨e.symm r', hmem, e.apply_symm_apply r'⟩
    have hstep := ih (e.symm r') hr₀ (walk_avoid_symm_of_iso e hp)
    rwa [e.apply_symm_apply] at hstep
  | @place X v r rem hfin hcard _ ih =>
    have hins : insert (e v) (e '' X) = e '' insert v X := (Set.image_insert_eq).symm
    refine .place (e v) (by rw [hins]; exact hfin.image e)
      (by rw [hins]; exact (Set.ncard_image_le hfin).trans hcard) fun r' hr' hp ↦ ?_
    have hr₀ : e.symm r' ∉ insert v X := by
      intro hmem
      apply hr'
      rw [hins]
      exact ⟨e.symm r', hmem, e.apply_symm_apply r'⟩
    have hstep := ih (e.symm r') hr₀ (walk_avoid_symm_of_iso e hp)
    rwa [← hins, e.apply_symm_apply] at hstep

/-- Increasing the cop cap `k` preserves `IsVertexPlacementCopWin`. -/
theorem IsVertexPlacementCopWin.mono_cops {G : SimpleGraph V} {k₁ k₂ q : ℕ}
    (h : G.IsVertexPlacementCopWin k₁ q) (hk : k₁ ≤ k₂) : G.IsVertexPlacementCopWin k₂ q :=
  fun r ↦ (h r).mono_cops hk

/-- Increasing the placement budget `q` preserves `IsVertexPlacementCopWin`. -/
theorem IsVertexPlacementCopWin.mono_placements {G : SimpleGraph V} {k q₁ q₂ : ℕ}
    (h : G.IsVertexPlacementCopWin k q₁) (hq : q₁ ≤ q₂) : G.IsVertexPlacementCopWin k q₂ :=
  fun r ↦ (h r).mono_rem hq

/-- Spanning subgraphs inherit `IsVertexPlacementCopWin`. -/
theorem IsVertexPlacementCopWin.anti {G₁ G₂ : SimpleGraph V} {k q : ℕ}
    (hle : G₁ ≤ G₂) (h : G₂.IsVertexPlacementCopWin k q) : G₁.IsVertexPlacementCopWin k q :=
  fun r ↦ (h r).anti hle

/-- Isomorphic graphs have identical `(k, q)` non-monotone vertex-robber cop-win predicates. -/
theorem Iso.isVertexPlacementCopWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k q : ℕ} : G.IsVertexPlacementCopWin k q ↔ H.IsVertexPlacementCopWin k q := by
  constructor
  · intro h r'
    have hstep := (h (e.symm r')).of_iso e
    rwa [Set.image_empty, e.apply_symm_apply] at hstep
  · intro h r
    have hstep := (h (e r)).of_iso e.symm
    rwa [Set.image_empty, e.symm_apply_apply] at hstep

/-- Winning positions `(X, r, rem)` in the monotone vertex-robber `k`-cops-and-robber game on `G`.
In addition to the rules of `VertexCopWinFrom`, every `drop` step from `X` to `X' ⊆ X` must
satisfy robber-space monotonicity: every vertex `r' ∉ X'` reachable from `r` avoiding `X'` must
already be reachable from `r` avoiding `X` (in particular forcing `r' ∉ X`). -/
inductive MonVertexCopWinFrom (G : SimpleGraph V) (k : ℕ) : Set V → V → ℕ → Prop
  | drop {X X' : Set V} {r : V} {rem : ℕ}
      (hsub : X' ⊆ X)
      (hX' : X'.Finite ∧ X'.ncard ≤ k)
      (hmono : ∀ r' : V, r' ∉ X' →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X') →
        ∃ q : G.Walk r r', ∀ w ∈ q.support, w ∉ X)
      (hwin : ∀ r' : V, r' ∉ X' →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X') →
        MonVertexCopWinFrom G k X' r' rem) :
      MonVertexCopWinFrom G k X r rem
  | place {X : Set V} (v : V) {r : V} {rem : ℕ}
      (hfin : (insert v X).Finite)
      (hcard : (insert v X).ncard ≤ k)
      (hwin : ∀ r' : V, r' ∉ insert v X →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X) →
        MonVertexCopWinFrom G k (insert v X) r' rem) :
      MonVertexCopWinFrom G k X r (rem + 1)

/-- A simple graph `G` is `(k, q)`-cop-win in the monotone vertex-robber placement game if `k`
cops making at most `q` placements have a monotone winning strategy from every initial robber
vertex. -/
def IsMonVertexPlacementCopWin (G : SimpleGraph V) (k q : ℕ) : Prop :=
  ∀ r : V, G.MonVertexCopWinFrom k ∅ r q

theorem isMonVertexPlacementCopWin_def (G : SimpleGraph V) (k q : ℕ) :
    G.IsMonVertexPlacementCopWin k q = ∀ r : V, G.MonVertexCopWinFrom k ∅ r q := by
  rfl

@[simp, grind =]
theorem isMonVertexPlacementCopWin_iff {G : SimpleGraph V} {k q : ℕ} :
    G.IsMonVertexPlacementCopWin k q ↔ ∀ r : V, G.MonVertexCopWinFrom k ∅ r q := by
  rfl

/-- Every monotone winning position is also a winning position in the non-monotone game. -/
theorem MonVertexCopWinFrom.vertexCopWinFrom {G : SimpleGraph V} {k : ℕ} {X : Set V} {r : V}
    {rem : ℕ} (h : G.MonVertexCopWinFrom k X r rem) : G.VertexCopWinFrom k X r rem := by
  induction h with
  | drop hsub hX' _ _ ih => exact .drop hsub hX' ih
  | place v hfin hcard _ ih => exact .place v hfin hcard ih

/-- Monotone `(k, q)`-cop-win implies non-monotone `(k, q)`-cop-win. -/
theorem IsMonVertexPlacementCopWin.isVertexPlacementCopWin {G : SimpleGraph V} {k q : ℕ}
    (h : G.IsMonVertexPlacementCopWin k q) : G.IsVertexPlacementCopWin k q :=
  fun r ↦ (h r).vertexCopWinFrom

/-- Increasing the cop cap `k` preserves winning positions in the monotone game. -/
theorem MonVertexCopWinFrom.mono_cops {G : SimpleGraph V} {k₁ k₂ : ℕ} {X : Set V} {r : V}
    {rem : ℕ} (hk : k₁ ≤ k₂) (h : G.MonVertexCopWinFrom k₁ X r rem) :
    G.MonVertexCopWinFrom k₂ X r rem := by
  induction h with
  | drop hsub hX' hmono _ ih =>
    exact .drop hsub ⟨hX'.1, hX'.2.trans hk⟩ hmono ih
  | place v hfin hcard _ ih =>
    exact .place v hfin (hcard.trans hk) ih

/-- Increasing the remaining placement budget `rem` preserves winning positions in the monotone
game. -/
theorem MonVertexCopWinFrom.mono_rem {G : SimpleGraph V} {k : ℕ} {X : Set V} {r : V}
    {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂) (h : G.MonVertexCopWinFrom k X r rem₁) :
    G.MonVertexCopWinFrom k X r rem₂ := by
  induction h generalizing rem₂ with
  | drop hsub hX' hmono _ ih =>
    exact .drop hsub hX' hmono fun r' hr' hp ↦ ih r' hr' hp hrem
  | @place X v r rem hfin hcard _ ih =>
    obtain ⟨rem₂', rfl⟩ : ∃ m, rem₂ = m + 1 := ⟨rem₂ - 1, by omega⟩
    have hle : rem ≤ rem₂' := by omega
    exact .place v hfin hcard fun r' hr' hp ↦ ih r' hr' hp hle

/-- Graph isomorphisms transport winning positions in the monotone vertex-robber game. -/
theorem MonVertexCopWinFrom.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    {X : Set V} {r : V} {rem : ℕ} (h : G.MonVertexCopWinFrom k X r rem) :
    H.MonVertexCopWinFrom k (e '' X) (e r) rem := by
  induction h with
  | @drop X X' r rem hsub hX' hmono _ ih =>
    refine .drop (Set.image_mono hsub)
      ⟨hX'.1.image e, (Set.ncard_image_le hX'.1).trans hX'.2⟩
      (fun r' hr' hp ↦ ?_) (fun r' hr' hp ↦ ?_)
    · have hr₀ : e.symm r' ∉ X' := fun hmem ↦ hr' ⟨e.symm r', hmem, e.apply_symm_apply r'⟩
      exact walk_avoid_map_of_iso e (hmono (e.symm r') hr₀ (walk_avoid_symm_of_iso e hp))
    · have hr₀ : e.symm r' ∉ X' := fun hmem ↦ hr' ⟨e.symm r', hmem, e.apply_symm_apply r'⟩
      have hstep := ih (e.symm r') hr₀ (walk_avoid_symm_of_iso e hp)
      rwa [e.apply_symm_apply] at hstep
  | @place X v r rem hfin hcard _ ih =>
    have hins : insert (e v) (e '' X) = e '' insert v X := (Set.image_insert_eq).symm
    refine .place (e v) (by rw [hins]; exact hfin.image e)
      (by rw [hins]; exact (Set.ncard_image_le hfin).trans hcard) fun r' hr' hp ↦ ?_
    have hr₀ : e.symm r' ∉ insert v X := by
      intro hmem
      apply hr'
      rw [hins]
      exact ⟨e.symm r', hmem, e.apply_symm_apply r'⟩
    have hstep := ih (e.symm r') hr₀ (walk_avoid_symm_of_iso e hp)
    rwa [← hins, e.apply_symm_apply] at hstep

/-- Increasing the cop cap `k` preserves `IsMonVertexPlacementCopWin`. -/
theorem IsMonVertexPlacementCopWin.mono_cops {G : SimpleGraph V} {k₁ k₂ q : ℕ}
    (h : G.IsMonVertexPlacementCopWin k₁ q) (hk : k₁ ≤ k₂) : G.IsMonVertexPlacementCopWin k₂ q :=
  fun r ↦ (h r).mono_cops hk

/-- Increasing the placement budget `q` preserves `IsMonVertexPlacementCopWin`. -/
theorem IsMonVertexPlacementCopWin.mono_placements {G : SimpleGraph V} {k q₁ q₂ : ℕ}
    (h : G.IsMonVertexPlacementCopWin k q₁) (hq : q₁ ≤ q₂) : G.IsMonVertexPlacementCopWin k q₂ :=
  fun r ↦ (h r).mono_rem hq

/-- Isomorphic graphs have identical `(k, q)` monotone vertex-robber cop-win predicates. -/
theorem Iso.isMonVertexPlacementCopWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k q : ℕ} : G.IsMonVertexPlacementCopWin k q ↔ H.IsMonVertexPlacementCopWin k q := by
  constructor
  · intro h r'
    have hstep := (h (e.symm r')).of_iso e
    rwa [Set.image_empty, e.apply_symm_apply] at hstep
  · intro h r
    have hstep := (h (e r)).of_iso e.symm
    rwa [Set.image_empty, e.symm_apply_apply] at hstep

/-! ### 2. Equivalence with Simultaneous Removal-and-Placement Moves -/

/-- Winning positions in the simultaneous removal-and-placement variant of the non-monotone
vertex-robber game: in a `move` step, the cops simultaneously remove some cops from `X` and place
at most one new cop at `v` to reach `X' ⊆ insert v X` (`X'.Finite ∧ X'.ncard ≤ k`) at unit
placement cost, while the robber traverses any walk avoiding the retained cops `X ∩ X'`. -/
inductive SimVertexCopWinFrom (G : SimpleGraph V) (k : ℕ) : Set V → V → ℕ → Prop
  | drop {X X' : Set V} {r : V} {rem : ℕ}
      (hsub : X' ⊆ X)
      (hX' : X'.Finite ∧ X'.ncard ≤ k)
      (hwin : ∀ r' : V, r' ∉ X' →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X') →
        SimVertexCopWinFrom G k X' r' rem) :
      SimVertexCopWinFrom G k X r rem
  | move {X X' : Set V} (v : V) {r : V} {rem : ℕ}
      (hsub : X' ⊆ insert v X)
      (hX' : X'.Finite ∧ X'.ncard ≤ k)
      (hwin : ∀ r' : V, r' ∉ X' →
        (∃ p : G.Walk r r', ∀ w ∈ p.support, w ∉ X ∩ X') →
        SimVertexCopWinFrom G k X' r' rem) :
      SimVertexCopWinFrom G k X r (rem + 1)

/-- Graph-level `(k, q)`-cop-win predicate for simultaneous removal-and-placement moves. -/
def IsSimVertexPlacementCopWin (G : SimpleGraph V) (k q : ℕ) : Prop :=
  ∀ r : V, G.SimVertexCopWinFrom k ∅ r q

theorem isSimVertexPlacementCopWin_def (G : SimpleGraph V) (k q : ℕ) :
    G.IsSimVertexPlacementCopWin k q = ∀ r : V, G.SimVertexCopWinFrom k ∅ r q := by
  rfl

@[simp, grind =]
theorem isSimVertexPlacementCopWin_iff_forall {G : SimpleGraph V} {k q : ℕ} :
    G.IsSimVertexPlacementCopWin k q ↔ ∀ r : V, G.SimVertexCopWinFrom k ∅ r q := by
  rfl

private theorem SimVertexCopWinFrom.to_vertexCopWinFrom {G : SimpleGraph V} {k : ℕ} {X : Set V}
    {r : V} {rem : ℕ} (h : G.SimVertexCopWinFrom k X r rem) : G.VertexCopWinFrom k X r rem := by
  classical
  induction h with
  | drop hsub hX' _ ih =>
    exact .drop hsub hX' ih
  | @move X X' v r rem hsub hX' _ ih =>
    by_cases hv : v ∈ X'
    · have hins_eq : insert v (X ∩ X') = X' := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_inter_iff]
        constructor
        · rintro (rfl | ⟨-, hx'⟩) <;> assumption
        · intro hx'
          rcases hsub hx' with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx'⟩
      have hYfin : (X ∩ X').Finite := hX'.1.subset Set.inter_subset_right
      have hYcard : (X ∩ X').ncard ≤ k :=
        (Set.ncard_le_ncard Set.inter_subset_right hX'.1).trans hX'.2
      refine .drop Set.inter_subset_left ⟨hYfin, hYcard⟩ fun r₁ _ ⟨p₁, hp₁⟩ ↦ ?_
      refine .place v (by rw [hins_eq]; exact hX'.1)
        (by rw [hins_eq]; exact hX'.2) fun r' hr' ⟨p₂, hp₂⟩ ↦ ?_
      rw [hins_eq] at hr' ⊢
      refine ih r' hr' ⟨p₁.append p₂, fun w hw ↦ ?_⟩
      rw [Walk.support_append, List.mem_append] at hw
      rcases hw with hw₁ | hw₂
      · exact hp₁ w hw₁
      · exact hp₂ w (List.mem_of_mem_tail hw₂)
    · have hsubX : X' ⊆ X := by
        intro x hx'
        rcases hsub hx' with rfl | hx
        · exact absurd hx' hv
        · exact hx
      have hinter : X ∩ X' = X' := Set.inter_eq_self_of_subset_right hsubX
      refine .drop hsubX hX' fun r' hr' hp ↦ ?_
      exact (ih r' hr' (hinter.symm ▸ hp)).mono_rem (Nat.le_succ rem)

private theorem VertexCopWinFrom.to_simVertexCopWinFrom {G : SimpleGraph V} {k : ℕ} {X : Set V}
    {r : V} {rem : ℕ} (h : G.VertexCopWinFrom k X r rem) : G.SimVertexCopWinFrom k X r rem := by
  induction h with
  | drop hsub hX' _ ih =>
    exact .drop hsub hX' ih
  | @place X v r rem hfin hcard _ ih =>
    have hinter : X ∩ insert v X = X := Set.inter_eq_self_of_subset_left (Set.subset_insert v X)
    refine .move v Set.Subset.rfl ⟨hfin, hcard⟩ fun r' hr' hp ↦ ?_
    exact ih r' hr' (hinter ▸ hp)

/-- Simultaneous removal-and-placement moves yield the exact same winning positions as separate
`drop` and `place` moves without exceeding the board cap `k`. -/
theorem simVertexCopWinFrom_iff_vertexCopWinFrom {G : SimpleGraph V} {k : ℕ} {X : Set V} {r : V}
    {rem : ℕ} : G.SimVertexCopWinFrom k X r rem ↔ G.VertexCopWinFrom k X r rem :=
  ⟨SimVertexCopWinFrom.to_vertexCopWinFrom, VertexCopWinFrom.to_simVertexCopWinFrom⟩

/-- Simultaneous removal-and-placement `(k, q)`-cop-win is equivalent to
`IsVertexPlacementCopWin`. -/
theorem isSimVertexPlacementCopWin_iff {G : SimpleGraph V} {k q : ℕ} :
    G.IsSimVertexPlacementCopWin k q ↔ G.IsVertexPlacementCopWin k q :=
  forall_congr' fun _ ↦ simVertexCopWinFrom_iff_vertexCopWinFrom

/-! ### 3. Boundary Characterizations and Concrete Witnesses -/

private theorem not_vertexCopWinFrom_of_rem_eq_zero {G : SimpleGraph V} {k : ℕ} {X : Set V}
    {r : V} {rem : ℕ} (hw : G.VertexCopWinFrom k X r rem) (hr : r ∉ X) (hrem : rem = 0) :
    False := by
  induction hw with
  | drop hsub _ _ ih =>
    have hr' : _ ∉ _ := fun hmem ↦ hr (hsub hmem)
    exact ih _ hr' ⟨.nil, by simp [hr']⟩ hr' hrem
  | place _ _ _ _ _ =>
    exact Nat.succ_ne_zero _ hrem

/-- With `0` placements remaining, the cops cannot win from any position where the robber is not
already occupied by a cop. -/
theorem not_vertexCopWinFrom_zero {G : SimpleGraph V} {k : ℕ} {X : Set V} {r : V} (hr : r ∉ X) :
    ¬ G.VertexCopWinFrom k X r 0 :=
  fun hw ↦ not_vertexCopWinFrom_of_rem_eq_zero hw hr rfl

/-- With `0` placements remaining, the cops cannot win in the monotone game from any position
where the robber is not already occupied by a cop. -/
theorem not_monVertexCopWinFrom_zero {G : SimpleGraph V} {k : ℕ} {X : Set V} {r : V}
    (hr : r ∉ X) : ¬ G.MonVertexCopWinFrom k X r 0 :=
  fun hw ↦ not_vertexCopWinFrom_zero hr hw.vertexCopWinFrom

/-- On an empty vertex type, every graph is trivially `(k, q)`-cop-win in the monotone game. -/
theorem isMonVertexPlacementCopWin_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k q : ℕ) :
    G.IsMonVertexPlacementCopWin k q :=
  fun r ↦ isEmptyElim r

/-- On an empty vertex type, every graph is trivially `(k, q)`-cop-win in the non-monotone
game. -/
theorem isVertexPlacementCopWin_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k q : ℕ) :
    G.IsVertexPlacementCopWin k q :=
  fun r ↦ isEmptyElim r

private theorem not_vertexCopWinFrom_zero_cops {G : SimpleGraph V} {X : Set V} {r : V} {rem : ℕ}
    (hw : G.VertexCopWinFrom 0 X r rem) (hr : r ∉ X) : False := by
  induction hw with
  | drop hsub _ _ ih =>
    have hr' : _ ∉ _ := fun hmem ↦ hr (hsub hmem)
    exact ih _ hr' ⟨.nil, by simp [hr']⟩ hr'
  | @place X v _ _ hfin hcard _ _ =>
    have hpos : 0 < (insert v X).ncard := (Set.ncard_pos hfin).mpr (Set.insert_nonempty v X)
    omega

/-- With `0` cops allowed on the board, `G` is `(0, q)`-cop-win if and only if `V` is empty. -/
theorem isVertexPlacementCopWin_zero_left_iff {q : ℕ} (G : SimpleGraph V) :
    G.IsVertexPlacementCopWin 0 q ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun r ↦ not_vertexCopWinFrom_zero_cops (h r) (Set.notMem_empty r)⟩,
    fun _ ↦ isVertexPlacementCopWin_of_isEmpty G 0 q⟩

/-- Monotone `(0, q)`-cop-win holds if and only if `V` is empty. -/
theorem isMonVertexPlacementCopWin_zero_left_iff {q : ℕ} (G : SimpleGraph V) :
    G.IsMonVertexPlacementCopWin 0 q ↔ IsEmpty V :=
  ⟨fun h ↦ (isVertexPlacementCopWin_zero_left_iff G).mp h.isVertexPlacementCopWin,
    fun _ ↦ isMonVertexPlacementCopWin_of_isEmpty G 0 q⟩

/-- With `0` placements allowed, `G` is `(k, 0)`-cop-win if and only if `V` is empty. -/
theorem isVertexPlacementCopWin_zero_right_iff {k : ℕ} (G : SimpleGraph V) :
    G.IsVertexPlacementCopWin k 0 ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun r ↦ not_vertexCopWinFrom_zero (Set.notMem_empty r) (h r)⟩,
    fun _ ↦ isVertexPlacementCopWin_of_isEmpty G k 0⟩

/-- Monotone `(k, 0)`-cop-win holds if and only if `V` is empty. -/
theorem isMonVertexPlacementCopWin_zero_right_iff {k : ℕ} (G : SimpleGraph V) :
    G.IsMonVertexPlacementCopWin k 0 ↔ IsEmpty V :=
  ⟨fun h ↦ (isVertexPlacementCopWin_zero_right_iff G).mp h.isVertexPlacementCopWin,
    fun _ ↦ isMonVertexPlacementCopWin_of_isEmpty G k 0⟩

/-- Every edgeless graph (`G = ⊥`) is `(k, q)`-cop-win in the monotone game whenever `1 ≤ k` and
`1 ≤ q`: a single cop placed directly on the robber's vertex captures immediately. -/
theorem isMonVertexPlacementCopWin_of_eq_bot {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {G : SimpleGraph V} (hG : G = ⊥) : G.IsMonVertexPlacementCopWin k q := by
  subst hG
  intro r
  refine MonVertexCopWinFrom.mono_rem hq ?_
  refine .place r (by simp) (by simpa using hk) fun r' hr' ⟨p, _⟩ ↦ ?_
  cases p with
  | nil => exact False.elim (hr' (Set.mem_insert r ∅))
  | cons hadj _ => exact False.elim hadj

/-- Every edgeless graph (`G = ⊥`) is `(k, q)`-cop-win whenever `1 ≤ k` and `1 ≤ q`. -/
theorem isVertexPlacementCopWin_of_eq_bot {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {G : SimpleGraph V} (hG : G = ⊥) : G.IsVertexPlacementCopWin k q :=
  (isMonVertexPlacementCopWin_of_eq_bot hk hq hG).isVertexPlacementCopWin

private theorem not_vertexCopWinFrom_one_cop_of_adj {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {X : Set V} {r : V} {rem : ℕ} (hw : G.VertexCopWinFrom 1 X r rem)
    (hruv : r = u ∨ r = v) (hrX : r ∉ X) : False := by
  classical
  induction hw with
  | drop hsub _ _ ih =>
    have hrX' : _ ∉ _ := fun hmem ↦ hrX (hsub hmem)
    exact ih _ hrX' ⟨.nil, by simp [hrX']⟩ hruv hrX'
  | @place X w r rem hfin hcard _ ih =>
    have heq_w : ∀ z ∈ insert w X, z = w := by
      intro z hz
      by_contra hzw
      have hpair : ({z, w} : Set V) ⊆ insert w X := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxw
        · exact hz
        · rw [Set.mem_singleton_iff.mp hxw]
          exact Set.mem_insert w X
      have h2 : 2 ≤ (insert w X).ncard := by
        calc 2 = ({z, w} : Set V).ncard := (Set.ncard_pair hzw).symm
          _ ≤ (insert w X).ncard := Set.ncard_le_ncard hpair hfin
      omega
    by_cases hwr : w = r
    · subst hwr
      have hXempty : X = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        exact hrX (heq_w z (Set.mem_insert_of_mem w hz) ▸ hz)
      rcases hruv with rfl | rfl
      · have hv_not : v ∉ insert w X := fun hv ↦ hadj.ne (heq_w v hv).symm
        exact ih v hv_not ⟨hadj.toWalk, by simp [hXempty]⟩ (Or.inr rfl) hv_not
      · have hu_not : u ∉ insert w X := fun hu ↦ hadj.ne (heq_w u hu)
        exact ih u hu_not ⟨hadj.symm.toWalk, by simp [hXempty]⟩ (Or.inl rfl) hu_not
    · have hr_not : r ∉ insert w X := fun hr_in ↦ hwr (heq_w r hr_in).symm
      exact ih r hr_not ⟨.nil, by simp [hrX]⟩ hruv hr_not

/-- If a single cop (`k = 1`) can win on `G` within any placement budget `q`, then `G` has no
edges (`G = ⊥`). -/
theorem eq_bot_of_isVertexPlacementCopWin_one_left {q : ℕ} {G : SimpleGraph V}
    (h : G.IsVertexPlacementCopWin 1 q) : G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  exact not_vertexCopWinFrom_one_cop_of_adj hadj (h u) (Or.inl rfl) (Set.notMem_empty u)

private theorem not_vertexCopWinFrom_one_rem_of_adj {G : SimpleGraph V} {k : ℕ} {u v : V}
    (hadj : G.Adj u v) {X : Set V} {r : V} {rem : ℕ} (hw : G.VertexCopWinFrom k X r rem)
    (hr : r = u) (hrem : rem = 1) (huX : u ∉ X) (hvX : v ∉ X) : False := by
  classical
  induction hw with
  | @drop X X' r rem hsub _ _ ih =>
    rcases hr with rfl
    have huX' : r ∉ X' := fun hmem ↦ huX (hsub hmem)
    have hvX' : v ∉ X' := fun hmem ↦ hvX (hsub hmem)
    exact ih r huX' ⟨.nil, by simp [huX']⟩ rfl hrem huX' hvX'
  | @place X w r rem _ _ hwin _ =>
    rcases hr with rfl
    have hrem0 : rem = 0 := by omega
    subst hrem0
    by_cases hwr : w = r
    · have hv_not : v ∉ insert w X :=
        fun hv ↦ hv.elim (fun hvw ↦ hadj.ne (hwr ▸ hvw.symm)) hvX
      have hp : ∃ p : G.Walk r v, ∀ z ∈ p.support, z ∉ X :=
        ⟨hadj.toWalk, by simp [huX, hvX]⟩
      exact not_vertexCopWinFrom_zero hv_not (hwin v hv_not hp)
    · have hr_not : r ∉ insert w X :=
        fun hr_in ↦ hr_in.elim (fun hrw ↦ hwr hrw.symm) huX
      exact not_vertexCopWinFrom_zero hr_not (hwin r hr_not ⟨.nil, by simp [huX]⟩)

/-- If `k` cops can win on `G` using at most `1` total placement, then `G` has no edges
(`G = ⊥`). -/
theorem eq_bot_of_isVertexPlacementCopWin_one_right {k : ℕ} {G : SimpleGraph V}
    (h : G.IsVertexPlacementCopWin k 1) : G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  exact not_vertexCopWinFrom_one_rem_of_adj hadj (h u) rfl rfl
    (Set.notMem_empty u) (Set.notMem_empty v)

/-- For `1 ≤ q`, `G` is `(1, q)`-cop-win if and only if `G = ⊥`. -/
theorem isVertexPlacementCopWin_one_left_iff {q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph V) :
    G.IsVertexPlacementCopWin 1 q ↔ G = ⊥ :=
  ⟨eq_bot_of_isVertexPlacementCopWin_one_left, isVertexPlacementCopWin_of_eq_bot le_rfl hq⟩

/-- For `1 ≤ k`, `G` is `(k, 1)`-cop-win if and only if `G = ⊥`. -/
theorem isVertexPlacementCopWin_one_right_iff {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph V) :
    G.IsVertexPlacementCopWin k 1 ↔ G = ⊥ :=
  ⟨eq_bot_of_isVertexPlacementCopWin_one_right, isVertexPlacementCopWin_of_eq_bot hk le_rfl⟩

/-- For `1 ≤ q`, `G` is monotone `(1, q)`-cop-win if and only if `G = ⊥`. -/
theorem isMonVertexPlacementCopWin_one_left_iff {q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph V) :
    G.IsMonVertexPlacementCopWin 1 q ↔ G = ⊥ :=
  ⟨fun h ↦ eq_bot_of_isVertexPlacementCopWin_one_left h.isVertexPlacementCopWin,
    isMonVertexPlacementCopWin_of_eq_bot le_rfl hq⟩

/-- For `1 ≤ k`, `G` is monotone `(k, 1)`-cop-win if and only if `G = ⊥`. -/
theorem isMonVertexPlacementCopWin_one_right_iff {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph V) :
    G.IsMonVertexPlacementCopWin k 1 ↔ G = ⊥ :=
  ⟨fun h ↦ eq_bot_of_isVertexPlacementCopWin_one_right h.isVertexPlacementCopWin,
    isMonVertexPlacementCopWin_of_eq_bot hk le_rfl⟩

/-- On the `3`-vertex path `pathGraph 3`, `2` cops making `2` placements have a monotone winning
strategy: placing first at the center `1` disconnects the endpoints `0` and `2`, and the second
placement captures whichever endpoint holds the robber. -/
theorem isMonVertexPlacementCopWin_pathGraph_three :
    (pathGraph 3).IsMonVertexPlacementCopWin 2 2 := by
  intro r
  refine .place (1 : Fin 3) (Set.toFinite _) (by simp) fun r' hr' _ ↦ ?_
  have hr'1 : r' ≠ (1 : Fin 3) := by simpa using hr'
  have hcard2 : (insert r' ({(1 : Fin 3)} : Set (Fin 3))).ncard ≤ 2 :=
    (Set.ncard_insert_le r' {(1 : Fin 3)}).trans (by simp)
  have hins_eq : insert r' (insert (1 : Fin 3) (∅ : Set (Fin 3))) =
      insert r' ({(1 : Fin 3)} : Set (Fin 3)) := by simp
  refine .place r' (Set.toFinite _) (hins_eq ▸ hcard2) fun r'' hr'' ⟨p, hp⟩ ↦ ?_
  exfalso
  have hr''_ne_r' : r'' ≠ r' := fun h ↦ hr'' (by rw [h]; exact Set.mem_insert r' _)
  cases p with
  | nil => exact hr''_ne_r' rfl
  | @cons _ u _ hadj prest =>
    have hu1 : u = (1 : Fin 3) := by
      rw [pathGraph_adj] at hadj
      ext
      omega
    subst hu1
    have hmem : (1 : Fin 3) ∈ (Walk.cons hadj prest).support :=
      List.mem_cons_of_mem _ prest.start_mem_support
    exact hp (1 : Fin 3) hmem (Set.mem_insert (1 : Fin 3) ∅)

/-- On `pathGraph 3`, `2` cops making `2` placements win the non-monotone placement game. -/
theorem isVertexPlacementCopWin_pathGraph_three :
    (pathGraph 3).IsVertexPlacementCopWin 2 2 :=
  isMonVertexPlacementCopWin_pathGraph_three.isVertexPlacementCopWin

private theorem not_vertexCopWinFrom_completeGraph [Finite V] {k : ℕ} (hk : k < Nat.card V)
    {X : Set V} {r : V} {rem : ℕ} (hw : (completeGraph V).VertexCopWinFrom k X r rem)
    (hcard : X.ncard ≤ k) (hr : r ∉ X) : False := by
  classical
  induction hw with
  | drop hsub hX' _ ih =>
    have hr' : _ ∉ _ := fun hmem ↦ hr (hsub hmem)
    exact ih _ hr' ⟨.nil, by simp [hr']⟩ hX'.2 hr'
  | @place X v r rem _ hcard_ins _ ih =>
    have hlt : (insert v X).ncard < (Set.univ : Set V).ncard := by
      rw [Set.ncard_univ]
      exact hcard_ins.trans_lt hk
    obtain ⟨r', -, hr'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    have hr'X : r' ∉ X := fun hx ↦ hr' (Set.mem_insert_of_mem v hx)
    have hp : ∃ p : (completeGraph V).Walk r r', ∀ w ∈ p.support, w ∉ X := by
      by_cases hrr' : r = r'
      · subst hrr'
        exact ⟨.nil, by simp [hr]⟩
      · have hadj : (completeGraph V).Adj r r' := hrr'
        exact ⟨hadj.toWalk, by simp [hr, hr'X]⟩
    exact ih r' hr' hp hcard_ins hr'

/-- On any finite complete graph `completeGraph V` with `k < Nat.card V`, `k` cops cannot capture
the robber under any placement budget `q`. -/
theorem not_isVertexPlacementCopWin_completeGraph [Finite V] {k q : ℕ} (hk : k < Nat.card V) :
    ¬ (completeGraph V).IsVertexPlacementCopWin k q := by
  have hne : Nonempty V := (Nat.card_pos_iff.mp (Nat.zero_lt_of_lt hk)).1
  obtain ⟨r₀⟩ := hne
  intro h
  exact not_vertexCopWinFrom_completeGraph hk (h r₀) (by simp) (Set.notMem_empty r₀)

/-- On `completeGraph (Fin 3)`, `2` cops cannot capture the robber regardless of the placement
budget `q`. -/
theorem not_isVertexPlacementCopWin_completeGraph_fin3 {q : ℕ} :
    ¬ (completeGraph (Fin 3)).IsVertexPlacementCopWin 2 q := by
  apply not_isVertexPlacementCopWin_completeGraph
  simp

end SimpleGraph
