module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Lights Out Games on Simple Graphs: Definitions, Homomorphisms, and Isomorphism Invariance

This module develops the foundational definitions and basic algebraic and functorial properties of
two vertex-toggling games on arbitrary simple graphs `G : SimpleGraph V`:

1. **Neighborhood Lights Out Game**: each toggle at `v : V` adds `1` to the labels at `v` and all
   neighbors of `v`. We define the closed neighborhood matrix
   `PaperLib.SimpleGraph.neighborhoodMatrix` (`1 + G.adjMatrix R`), single-step
   `PaperLib.SimpleGraph.neighborhoodToggle`, multi-step `PaperLib.SimpleGraph.neighborhoodPlay`,
   winnability `PaperLib.SimpleGraph.IsNeighborhoodWinnable`, and always-winnability
   `PaperLib.SimpleGraph.IsNeighborhoodAlwaysWinnable`, together with commutativity of toggles,
   homomorphism pushforward, and graph-isomorphism invariance.
2. **Group-Labeling Lights Out Game**: for a group `(H, *)` (and additively via `@[to_additive]`),
   toggling `v : V` on a labeling `lam : V → H` replaces `lam w` by `lam v * lam w` for `w = v`
   or `G.Adj v w` and leaves all other vertices unchanged. We define
   `PaperLib.SimpleGraph.groupToggle` (`PaperLib.SimpleGraph.addGroupToggle`),
   `PaperLib.SimpleGraph.groupPlay` (`PaperLib.SimpleGraph.addGroupPlay`),
   `PaperLib.SimpleGraph.IsGroupWinnable` (`PaperLib.SimpleGraph.IsAddGroupWinnable`), and
   `PaperLib.SimpleGraph.IsGroupAlwaysWinnable` (`PaperLib.SimpleGraph.IsAddGroupAlwaysWinnable`),
   along with identity-preservation, group-homomorphism transport, and graph-isomorphism invariance.

## Main definitions

- `PaperLib.SimpleGraph.neighborhoodMatrix`, `PaperLib.SimpleGraph.neighborhoodToggle`,
  `PaperLib.SimpleGraph.neighborhoodPlay`, `PaperLib.SimpleGraph.IsNeighborhoodWinnable`,
  `PaperLib.SimpleGraph.IsNeighborhoodAlwaysWinnable`.
- `PaperLib.SimpleGraph.groupToggle`, `PaperLib.SimpleGraph.addGroupToggle`,
  `PaperLib.SimpleGraph.groupPlay`, `PaperLib.SimpleGraph.addGroupPlay`,
  `PaperLib.SimpleGraph.IsGroupWinnable`, `PaperLib.SimpleGraph.IsAddGroupWinnable`,
  `PaperLib.SimpleGraph.IsGroupAlwaysWinnable`, `PaperLib.SimpleGraph.IsAddGroupAlwaysWinnable`.

## Main results

- `PaperLib.SimpleGraph.neighborhoodMatrix_apply`,
  `PaperLib.SimpleGraph.isSymm_neighborhoodMatrix`,
  `PaperLib.SimpleGraph.Iso.reindex_neighborhoodMatrix`,
  `PaperLib.SimpleGraph.neighborhoodMatrix_mulVec_apply`.
- `PaperLib.SimpleGraph.neighborhoodToggle_comm`, `PaperLib.SimpleGraph.neighborhoodPlay_append`,
  `PaperLib.SimpleGraph.neighborhoodPlay_map`,
  `PaperLib.SimpleGraph.IsNeighborhoodAlwaysWinnable.of_surjective`,
  `PaperLib.SimpleGraph.Iso.isNeighborhoodWinnable_iff`,
  `PaperLib.SimpleGraph.Iso.isNeighborhoodAlwaysWinnable_iff`.
- `PaperLib.SimpleGraph.groupPlay_map`, `PaperLib.SimpleGraph.addGroupPlay_map`,
  `PaperLib.SimpleGraph.IsGroupAlwaysWinnable.of_surjective`,
  `PaperLib.SimpleGraph.IsAddGroupAlwaysWinnable.of_surjective`,
  `PaperLib.SimpleGraph.Iso.isGroupWinnable_iff`,
  `PaperLib.SimpleGraph.Iso.isAddGroupWinnable_iff`,
  `PaperLib.SimpleGraph.Iso.isGroupAlwaysWinnable_iff`,
  `PaperLib.SimpleGraph.Iso.isAddGroupAlwaysWinnable_iff`.

## References

* K. Sutner, *Linear cellular automata and the garden-of-eden*, Math. Intelligencer **11** (1989),
  49–53, doi:10.1007/BF03023823.
* M. Anderson and T. Feil, *Turning Lights Out with linear algebra*, Math. Mag. **71** (1998),
  300–303, doi:10.1080/0025570X.1998.11996658.
* A. T. Amin, L. H. Clark, and P. J. Slater, *Parity dimension for graphs*, Discrete Math. **187**
  (1998), 1–17, doi:10.1016/S0012-365X(97)00242-2.
* Brittany Doherty, Christian J. Miller, Darren B. Parker, *Some Winnability Results for the
  Neighborhood and Group Labeling Lights Out Games*, arXiv:2405.02202 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Matrix

section NeighborhoodMatrix

variable {V W R : Type*}

/-- The closed neighborhood matrix `1 + G.adjMatrix R` of a simple graph `G`, whose `(u, v)` entry
is `1` when `u = v` or `G.Adj u v`, and `0` otherwise. -/
@[expose] def neighborhoodMatrix (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [Zero R] [One R] [Add R] : Matrix V V R :=
  1 + G.adjMatrix R

theorem neighborhoodMatrix_def (G : SimpleGraph V) (R : Type*) [DecidableEq V] [DecidableRel G.Adj]
    [Zero R] [One R] [Add R] :
    neighborhoodMatrix G R = 1 + G.adjMatrix R :=
  rfl

@[simp, grind =]
theorem neighborhoodMatrix_apply_self (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [AddZeroClass R] [One R] (v : V) :
    neighborhoodMatrix G R v v = 1 := by
  simp [neighborhoodMatrix]

@[simp, grind =]
theorem neighborhoodMatrix_apply_of_adj (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [AddZeroClass R] [One R] {u v : V} (h : G.Adj u v) :
    neighborhoodMatrix G R u v = 1 := by
  simp [neighborhoodMatrix, h.ne, h]

@[simp, grind =]
theorem neighborhoodMatrix_apply_of_ne_of_not_adj (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [AddZeroClass R] [One R] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    neighborhoodMatrix G R u v = 0 := by
  simp [neighborhoodMatrix, hne, hnadj]

/-- Entrywise characterization of the closed neighborhood matrix. -/
theorem neighborhoodMatrix_apply (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [AddZeroClass R] [One R] (u v : V) :
    neighborhoodMatrix G R u v = if u = v ∨ G.Adj u v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj]
    · simp [huv, hadj]

@[simp]
theorem transpose_neighborhoodMatrix (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [AddMonoid R] [One R] :
    (neighborhoodMatrix G R)ᵀ = neighborhoodMatrix G R := by
  ext u v
  simp [neighborhoodMatrix_apply, eq_comm, adj_comm]

@[simp]
theorem isSymm_neighborhoodMatrix (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [DecidableRel G.Adj] [AddMonoid R] [One R] :
    (neighborhoodMatrix G R).IsSymm :=
  transpose_neighborhoodMatrix G R

/-- Reindexing the closed neighborhood matrix along a graph isomorphism yields the closed
neighborhood matrix of the target graph. -/
theorem Iso.reindex_neighborhoodMatrix {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableEq V] [DecidableRel G.Adj] [DecidableEq W] [DecidableRel G'.Adj]
    [AddZeroClass R] [One R] (e : G ≃g G') :
    (neighborhoodMatrix G R).reindex e e = neighborhoodMatrix G' R := by
  ext u v
  change neighborhoodMatrix G R (e.symm u) (e.symm v) = neighborhoodMatrix G' R u v
  simp [neighborhoodMatrix_apply, e.symm.injective.eq_iff, e.symm.map_adj_iff]

/-- Action of the closed neighborhood matrix on a vector `x : V → R`. -/
theorem neighborhoodMatrix_mulVec_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NonAssocSemiring R] (x : V → R) (v : V) :
    (neighborhoodMatrix G R *ᵥ x) v = x v + ∑ u ∈ G.neighborFinset v, x u := by
  rw [neighborhoodMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    adjMatrix_mulVec_apply]

end NeighborhoodMatrix

section NeighborhoodGame

variable {V W R S : Type*}

/-- Toggling vertex `v` in the neighborhood lights out game adds `1` to the labels at `v` and all
vertices adjacent to `v`. -/
@[expose] noncomputable def neighborhoodToggle (G : SimpleGraph V) [Add R] [One R]
    (v : V) (lam : V → R) (w : V) : R :=
  @ite R (w = v ∨ G.Adj v w) (Classical.propDecidable _) (lam w + 1) (lam w)

theorem neighborhoodToggle_def (G : SimpleGraph V) [Add R] [One R] (v : V) (lam : V → R) (w : V) :
    neighborhoodToggle G v lam w =
      @ite R (w = v ∨ G.Adj v w) (Classical.propDecidable _) (lam w + 1) (lam w) :=
  rfl

@[simp, grind =]
theorem neighborhoodToggle_apply_self (G : SimpleGraph V) [Add R] [One R]
    (v : V) (lam : V → R) :
    neighborhoodToggle G v lam v = lam v + 1 := by
  classical simp [neighborhoodToggle]

@[simp, grind =]
theorem neighborhoodToggle_apply_of_adj (G : SimpleGraph V) [Add R] [One R]
    {v w : V} (h : G.Adj v w) (lam : V → R) :
    neighborhoodToggle G v lam w = lam w + 1 := by
  classical simp [neighborhoodToggle, h]

@[simp, grind =]
theorem neighborhoodToggle_apply_of_ne_of_not_adj (G : SimpleGraph V) [Add R] [One R]
    {v w : V} (hne : w ≠ v) (hnadj : ¬ G.Adj v w) (lam : V → R) :
    neighborhoodToggle G v lam w = lam w := by
  classical simp [neighborhoodToggle, hne, hnadj]

/-- Neighborhood toggles at any two vertices commute. -/
theorem neighborhoodToggle_comm (G : SimpleGraph V) [AddCommMonoid R] [One R]
    (u v : V) (lam : V → R) :
    neighborhoodToggle G u (neighborhoodToggle G v lam) =
      neighborhoodToggle G v (neighborhoodToggle G u lam) := by
  classical
  ext w
  simp only [neighborhoodToggle]
  split_ifs
  · exact add_right_comm (lam w) 1 1
  · rfl
  · rfl
  · rfl

/-- Applying a sequence of vertex toggles `vs` in the neighborhood lights out game starting from
labeling `lam`. -/
@[expose] noncomputable def neighborhoodPlay (G : SimpleGraph V) [Add R] [One R]
    (vs : List V) (lam : V → R) : V → R :=
  vs.foldl (fun cur v ↦ neighborhoodToggle G v cur) lam

theorem neighborhoodPlay_def (G : SimpleGraph V) [Add R] [One R] (vs : List V) (lam : V → R) :
    neighborhoodPlay G vs lam = vs.foldl (fun cur v ↦ neighborhoodToggle G v cur) lam :=
  rfl

@[simp, grind =]
theorem neighborhoodPlay_nil (G : SimpleGraph V) [Add R] [One R] (lam : V → R) :
    neighborhoodPlay G [] lam = lam :=
  rfl

@[simp, grind =]
theorem neighborhoodPlay_cons (G : SimpleGraph V) [Add R] [One R]
    (v : V) (vs : List V) (lam : V → R) :
    neighborhoodPlay G (v :: vs) lam = neighborhoodPlay G vs (neighborhoodToggle G v lam) :=
  rfl

/-- Concatenating two toggle sequences composes their neighborhood plays. -/
theorem neighborhoodPlay_append (G : SimpleGraph V) [Add R] [One R]
    (vs₁ vs₂ : List V) (lam : V → R) :
    neighborhoodPlay G (vs₁ ++ vs₂) lam =
      neighborhoodPlay G vs₂ (neighborhoodPlay G vs₁ lam) :=
  List.foldl_append

/-- An additive monoid homomorphism preserving `1` intertwines neighborhood toggles. -/
theorem neighborhoodToggle_map (G : SimpleGraph V) [AddMonoid R] [One R] [AddMonoid S] [One S]
    (f : R →+ S) (hf1 : f 1 = 1) (v : V) (lam : V → R) :
    neighborhoodToggle G v (f ∘ lam) = f ∘ neighborhoodToggle G v lam := by
  classical
  ext w
  simp only [neighborhoodToggle, Function.comp_apply]
  split_ifs
  · rw [map_add, hf1]
  · rfl

/-- An additive monoid homomorphism preserving `1` intertwines neighborhood play. -/
theorem neighborhoodPlay_map (G : SimpleGraph V) [AddMonoid R] [One R] [AddMonoid S] [One S]
    (f : R →+ S) (hf1 : f 1 = 1) (vs : List V) (lam : V → R) :
    neighborhoodPlay G vs (f ∘ lam) = f ∘ neighborhoodPlay G vs lam := by
  induction vs generalizing lam with
  | nil => rfl
  | cons v vs ih => simp only [neighborhoodPlay_cons, neighborhoodToggle_map G f hf1, ih]

/-- A labeling `lam : V → R` is winnable in the neighborhood lights out game if a finite sequence
of vertex toggles transforms it into the zero labeling. -/
@[expose] def IsNeighborhoodWinnable (G : SimpleGraph V) [AddZeroClass R] [One R]
    (lam : V → R) : Prop :=
  ∃ vs : List V, neighborhoodPlay G vs lam = 0

theorem isNeighborhoodWinnable_def (G : SimpleGraph V) [AddZeroClass R] [One R] (lam : V → R) :
    IsNeighborhoodWinnable G lam ↔ ∃ vs : List V, neighborhoodPlay G vs lam = 0 :=
  Iff.rfl

@[simp]
theorem isNeighborhoodWinnable_zero (G : SimpleGraph V) [AddZeroClass R] [One R] :
    IsNeighborhoodWinnable G (0 : V → R) :=
  ⟨[], rfl⟩

/-- If `neighborhoodPlay G vs lam` is winnable, then `lam` is winnable. -/
theorem IsNeighborhoodWinnable.of_neighborhoodPlay {G : SimpleGraph V} [AddZeroClass R] [One R]
    {vs : List V} {lam : V → R} (h : IsNeighborhoodWinnable G (neighborhoodPlay G vs lam)) :
    IsNeighborhoodWinnable G lam := by
  obtain ⟨vs', hvs'⟩ := h
  exact ⟨vs ++ vs', by rw [neighborhoodPlay_append, hvs']⟩

/-- A graph `G` is always winnable in the neighborhood lights out game over `R` if every vertex
labeling `lam : V → R` is winnable. -/
@[expose] def IsNeighborhoodAlwaysWinnable (G : SimpleGraph V) (R : Type*) [AddZeroClass R]
    [One R] : Prop :=
  ∀ lam : V → R, IsNeighborhoodWinnable G lam

theorem isNeighborhoodAlwaysWinnable_def (G : SimpleGraph V) (R : Type*)
    [AddZeroClass R] [One R] :
    IsNeighborhoodAlwaysWinnable G R ↔ ∀ lam : V → R, IsNeighborhoodWinnable G lam :=
  Iff.rfl

/-- Every labeling of an always-winnable graph is winnable. -/
theorem IsNeighborhoodAlwaysWinnable.isNeighborhoodWinnable {G : SimpleGraph V}
    [AddZeroClass R] [One R] (h : IsNeighborhoodAlwaysWinnable G R) (lam : V → R) :
    IsNeighborhoodWinnable G lam :=
  h lam

/-- Surjective `1`-preserving additive monoid homomorphisms preserve neighborhood
always-winnability. -/
theorem IsNeighborhoodAlwaysWinnable.of_surjective {G : SimpleGraph V}
    [AddMonoid R] [One R] [AddMonoid S] [One S]
    (f : R →+ S) (hf1 : f 1 = 1) (hsurj : Function.Surjective f)
    (hG : IsNeighborhoodAlwaysWinnable G R) :
    IsNeighborhoodAlwaysWinnable G S := by
  intro lam'
  choose g hg using fun w ↦ hsurj (lam' w)
  obtain ⟨vs, hvs⟩ := hG g
  refine ⟨vs, ?_⟩
  have hcomp : f ∘ g = lam' := funext hg
  rw [← hcomp, neighborhoodPlay_map G f hf1, hvs]
  ext _
  exact map_zero f

/-- Graph isomorphisms intertwine single neighborhood toggles. -/
theorem Iso.neighborhoodToggle_comp {G : SimpleGraph V} {G' : SimpleGraph W}
    [Add R] [One R] (e : G ≃g G') (v : V) (lam : V → R) :
    neighborhoodToggle G' (e v) (lam ∘ e.symm) = neighborhoodToggle G v lam ∘ e.symm := by
  classical
  ext w'
  simp only [neighborhoodToggle, Function.comp_apply]
  have heq : (w' = e v ∨ G'.Adj (e v) w') ↔ (e.symm w' = v ∨ G.Adj v (e.symm w')) := by
    rw [show w' = e v ↔ e.symm w' = v from e.symm_apply_eq.symm]
    rw [show G'.Adj (e v) w' ↔ G.Adj v (e.symm w') from by
      conv_lhs => rw [← e.apply_symm_apply w', e.map_adj_iff]]
  by_cases h : w' = e v ∨ G'.Adj (e v) w'
  · simp [h, heq.mp h]
  · simp [h, mt heq.mpr h]

/-- Graph isomorphisms intertwine neighborhood play. -/
theorem Iso.neighborhoodPlay_map_comp {G : SimpleGraph V} {G' : SimpleGraph W}
    [Add R] [One R] (e : G ≃g G') (vs : List V) (lam : V → R) :
    neighborhoodPlay G' (vs.map e) (lam ∘ e.symm) = neighborhoodPlay G vs lam ∘ e.symm := by
  induction vs generalizing lam with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, neighborhoodPlay_cons, Iso.neighborhoodToggle_comp e, ih]

/-- Graph isomorphisms preserve and reflect neighborhood winnability. -/
theorem Iso.isNeighborhoodWinnable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [AddZeroClass R] [One R] (e : G ≃g G') (lam : V → R) :
    IsNeighborhoodWinnable G lam ↔ IsNeighborhoodWinnable G' (lam ∘ e.symm) := by
  constructor
  · rintro ⟨vs, hvs⟩
    refine ⟨vs.map e, ?_⟩
    rw [Iso.neighborhoodPlay_map_comp e, hvs]
    rfl
  · rintro ⟨vs', hvs'⟩
    refine ⟨vs'.map e.symm, ?_⟩
    have hcomp : (lam ∘ e.symm) ∘ e.symm.symm = lam := by ext v; simp
    have hplay := Iso.neighborhoodPlay_map_comp e.symm vs' (lam ∘ e.symm)
    rw [hcomp] at hplay
    rw [hplay, hvs']
    rfl

/-- Graph isomorphisms preserve and reflect neighborhood always-winnability. -/
theorem Iso.isNeighborhoodAlwaysWinnable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [AddZeroClass R] [One R] (e : G ≃g G') :
    IsNeighborhoodAlwaysWinnable G R ↔ IsNeighborhoodAlwaysWinnable G' R := by
  constructor
  · intro h lam'
    have h1 := (Iso.isNeighborhoodWinnable_iff e (lam' ∘ e)).mp (h (lam' ∘ e))
    simpa [Function.comp_def] using h1
  · intro h lam
    exact (Iso.isNeighborhoodWinnable_iff e lam).mpr (h (lam ∘ e.symm))

end NeighborhoodGame

section GroupLabelingGame

variable {V W H H' : Type*}

/-- Toggling vertex `v` in the multiplicative `H`-labeling lights out game replaces the label at
each `w` in the closed neighborhood of `v` by `lam v * lam w`, and leaves all other labels
unchanged. -/
@[expose, to_additive
/-- Toggling vertex `v` in the additive `H`-labeling lights out game replaces the label at each
`w` in the closed neighborhood of `v` by `lam v + lam w`, and leaves all other labels
unchanged. -/]
noncomputable def groupToggle (G : SimpleGraph V) [Mul H]
    (v : V) (lam : V → H) (w : V) : H :=
  @ite H (w = v ∨ G.Adj v w) (Classical.propDecidable _) (lam v * lam w) (lam w)

@[to_additive]
theorem groupToggle_def (G : SimpleGraph V) [Mul H] (v : V) (lam : V → H) (w : V) :
    groupToggle G v lam w =
      @ite H (w = v ∨ G.Adj v w) (Classical.propDecidable _) (lam v * lam w) (lam w) :=
  rfl

@[to_additive, simp, grind =]
theorem groupToggle_apply_self (G : SimpleGraph V) [Mul H] (v : V) (lam : V → H) :
    groupToggle G v lam v = lam v * lam v := by
  classical simp [groupToggle]

@[to_additive, simp, grind =]
theorem groupToggle_apply_of_adj (G : SimpleGraph V) [Mul H]
    {v w : V} (h : G.Adj v w) (lam : V → H) :
    groupToggle G v lam w = lam v * lam w := by
  classical simp [groupToggle, h]

@[to_additive, simp, grind =]
theorem groupToggle_apply_of_ne_of_not_adj (G : SimpleGraph V) [Mul H]
    {v w : V} (hne : w ≠ v) (hnadj : ¬ G.Adj v w) (lam : V → H) :
    groupToggle G v lam w = lam w := by
  classical simp [groupToggle, hne, hnadj]

/-- Toggling a vertex whose label is `1` leaves the entire labeling unchanged. -/
@[to_additive /-- Toggling a vertex whose label is `0` leaves the entire labeling unchanged. -/]
theorem groupToggle_eq_self_of_eq_one (G : SimpleGraph V) [MulOneClass H]
    {v : V} {lam : V → H} (hv : lam v = 1) :
    groupToggle G v lam = lam := by
  classical
  ext w
  simp only [groupToggle]
  split_ifs
  · rw [hv, one_mul]
  · rfl

/-- Toggling any vertex on the constant `1` labeling fixes it. -/
@[to_additive (attr := simp) /-- Toggling any vertex on the constant `0` labeling fixes it. -/]
theorem groupToggle_one (G : SimpleGraph V) [MulOneClass H] (v : V) :
    groupToggle G v (1 : V → H) = 1 :=
  groupToggle_eq_self_of_eq_one G (v := v) rfl

/-- Applying a sequence of vertex toggles `vs` in the `H`-labeling lights out game starting from
labeling `lam`. -/
@[expose, to_additive
/-- Applying a sequence of vertex toggles `vs` in the additive `H`-labeling lights out game
starting from labeling `lam`. -/]
noncomputable def groupPlay (G : SimpleGraph V) [Mul H] (vs : List V) (lam : V → H) : V → H :=
  vs.foldl (fun cur v ↦ groupToggle G v cur) lam

@[to_additive]
theorem groupPlay_def (G : SimpleGraph V) [Mul H] (vs : List V) (lam : V → H) :
    groupPlay G vs lam = vs.foldl (fun cur v ↦ groupToggle G v cur) lam :=
  rfl

@[to_additive, simp, grind =]
theorem groupPlay_nil (G : SimpleGraph V) [Mul H] (lam : V → H) :
    groupPlay G [] lam = lam :=
  rfl

@[to_additive, simp, grind =]
theorem groupPlay_cons (G : SimpleGraph V) [Mul H] (v : V) (vs : List V) (lam : V → H) :
    groupPlay G (v :: vs) lam = groupPlay G vs (groupToggle G v lam) :=
  rfl

/-- Concatenating two toggle sequences composes their `H`-labeling plays. -/
@[to_additive /-- Concatenating two toggle sequences composes their additive `H`-labeling
plays. -/]
theorem groupPlay_append (G : SimpleGraph V) [Mul H] (vs₁ vs₂ : List V) (lam : V → H) :
    groupPlay G (vs₁ ++ vs₂) lam = groupPlay G vs₂ (groupPlay G vs₁ lam) :=
  List.foldl_append

/-- Any sequence of toggles fixes the identity labeling. -/
@[to_additive (attr := simp) /-- Any sequence of toggles fixes the zero labeling. -/]
theorem groupPlay_one (G : SimpleGraph V) [MulOneClass H] (vs : List V) :
    groupPlay G vs (1 : V → H) = 1 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

/-- A group homomorphism intertwines single `H`-labeling toggles. -/
@[to_additive /-- An additive group homomorphism intertwines single `H`-labeling toggles. -/]
theorem groupToggle_map (G : SimpleGraph V) [Group H] [Group H']
    (f : H →* H') (v : V) (lam : V → H) :
    groupToggle G v (f ∘ lam) = f ∘ groupToggle G v lam := by
  classical
  ext w
  simp only [groupToggle, Function.comp_apply]
  split_ifs
  · exact (map_mul f _ _).symm
  · rfl

/-- A group homomorphism intertwines `H`-labeling play. -/
@[to_additive /-- An additive group homomorphism intertwines `H`-labeling play. -/]
theorem groupPlay_map (G : SimpleGraph V) [Group H] [Group H']
    (f : H →* H') (vs : List V) (lam : V → H) :
    groupPlay G vs (f ∘ lam) = f ∘ groupPlay G vs lam := by
  induction vs generalizing lam with
  | nil => rfl
  | cons v vs ih => simp only [groupPlay_cons, groupToggle_map, ih]

/-- A labeling `lam : V → H` is `H`-winnable if a finite sequence of vertex toggles transforms it
into the constant identity labeling `1`. -/
@[expose, to_additive
/-- A labeling `lam : V → H` is additively `H`-winnable if a finite sequence of vertex toggles
transforms it into the constant zero labeling `0`. -/]
def IsGroupWinnable (G : SimpleGraph V) [Group H] (lam : V → H) : Prop :=
  ∃ vs : List V, groupPlay G vs lam = 1

@[to_additive]
theorem isGroupWinnable_def (G : SimpleGraph V) [Group H] (lam : V → H) :
    IsGroupWinnable G lam ↔ ∃ vs : List V, groupPlay G vs lam = 1 :=
  Iff.rfl

@[to_additive, simp]
theorem isGroupWinnable_one (G : SimpleGraph V) [Group H] :
    IsGroupWinnable G (1 : V → H) :=
  ⟨[], rfl⟩

/-- If `groupPlay G vs lam` is `H`-winnable, then `lam` is `H`-winnable. -/
@[to_additive /-- If `addGroupPlay G vs lam` is `H`-winnable, then `lam` is `H`-winnable. -/]
theorem IsGroupWinnable.of_groupPlay {G : SimpleGraph V} [Group H]
    {vs : List V} {lam : V → H} (h : IsGroupWinnable G (groupPlay G vs lam)) :
    IsGroupWinnable G lam := by
  obtain ⟨vs', hvs'⟩ := h
  exact ⟨vs ++ vs', by rw [groupPlay_append, hvs']⟩

/-- A graph `G` is `H`-Always Winnable (`H`-AW) if every vertex labeling `lam : V → H` is
`H`-winnable. -/
@[expose, to_additive
/-- A graph `G` is additively `H`-Always Winnable (`H`-AW) if every vertex labeling
`lam : V → H` is additively `H`-winnable. -/]
def IsGroupAlwaysWinnable (G : SimpleGraph V) (H : Type*) [Group H] : Prop :=
  ∀ lam : V → H, IsGroupWinnable G lam

@[to_additive]
theorem isGroupAlwaysWinnable_def (G : SimpleGraph V) (H : Type*) [Group H] :
    IsGroupAlwaysWinnable G H ↔ ∀ lam : V → H, IsGroupWinnable G lam :=
  Iff.rfl

/-- Every labeling of an `H`-always-winnable graph is `H`-winnable. -/
@[to_additive /-- Every labeling of an additively `H`-always-winnable graph is additively
`H`-winnable. -/]
theorem IsGroupAlwaysWinnable.isGroupWinnable {G : SimpleGraph V} [Group H]
    (h : IsGroupAlwaysWinnable G H) (lam : V → H) :
    IsGroupWinnable G lam :=
  h lam

/-- Surjective group homomorphisms preserve `H`-always-winnability. -/
@[to_additive /-- Surjective additive group homomorphisms preserve additive
`H`-always-winnability. -/]
theorem IsGroupAlwaysWinnable.of_surjective {G : SimpleGraph V} [Group H] [Group H']
    (f : H →* H') (hsurj : Function.Surjective f) (hG : IsGroupAlwaysWinnable G H) :
    IsGroupAlwaysWinnable G H' := by
  intro lam'
  choose g hg using fun w ↦ hsurj (lam' w)
  obtain ⟨vs, hvs⟩ := hG g
  refine ⟨vs, ?_⟩
  have hcomp : f ∘ g = lam' := funext hg
  rw [← hcomp, groupPlay_map, hvs]
  ext _
  exact map_one f

/-- Graph isomorphisms intertwine single `H`-labeling toggles. -/
@[to_additive /-- Graph isomorphisms intertwine single additive `H`-labeling toggles. -/]
theorem Iso.groupToggle_comp {G : SimpleGraph V} {G' : SimpleGraph W}
    [Mul H] (e : G ≃g G') (v : V) (lam : V → H) :
    groupToggle G' (e v) (lam ∘ e.symm) = groupToggle G v lam ∘ e.symm := by
  classical
  ext w'
  simp only [groupToggle, Function.comp_apply]
  have heq : (w' = e v ∨ G'.Adj (e v) w') ↔ (e.symm w' = v ∨ G.Adj v (e.symm w')) := by
    rw [show w' = e v ↔ e.symm w' = v from e.symm_apply_eq.symm]
    rw [show G'.Adj (e v) w' ↔ G.Adj v (e.symm w') from by
      conv_lhs => rw [← e.apply_symm_apply w', e.map_adj_iff]]
  by_cases h : w' = e v ∨ G'.Adj (e v) w'
  · simp [h, heq.mp h]
  · simp [h, mt heq.mpr h]

/-- Graph isomorphisms intertwine `H`-labeling play. -/
@[to_additive /-- Graph isomorphisms intertwine additive `H`-labeling play. -/]
theorem Iso.groupPlay_map_comp {G : SimpleGraph V} {G' : SimpleGraph W}
    [Mul H] (e : G ≃g G') (vs : List V) (lam : V → H) :
    groupPlay G' (vs.map e) (lam ∘ e.symm) = groupPlay G vs lam ∘ e.symm := by
  induction vs generalizing lam with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, groupPlay_cons, Iso.groupToggle_comp e, ih]

/-- Graph isomorphisms preserve and reflect `H`-winnability. -/
@[to_additive /-- Graph isomorphisms preserve and reflect additive `H`-winnability. -/]
theorem Iso.isGroupWinnable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [Group H] (e : G ≃g G') (lam : V → H) :
    IsGroupWinnable G lam ↔ IsGroupWinnable G' (lam ∘ e.symm) := by
  constructor
  · rintro ⟨vs, hvs⟩
    refine ⟨vs.map e, ?_⟩
    rw [Iso.groupPlay_map_comp e, hvs]
    rfl
  · rintro ⟨vs', hvs'⟩
    refine ⟨vs'.map e.symm, ?_⟩
    have hcomp : (lam ∘ e.symm) ∘ e.symm.symm = lam := by ext v; simp
    have hplay := Iso.groupPlay_map_comp e.symm vs' (lam ∘ e.symm)
    rw [hcomp] at hplay
    rw [hplay, hvs']
    rfl

/-- Graph isomorphisms preserve and reflect `H`-always-winnability. -/
@[to_additive /-- Graph isomorphisms preserve and reflect additive `H`-always-winnability. -/]
theorem Iso.isGroupAlwaysWinnable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    [Group H] (e : G ≃g G') :
    IsGroupAlwaysWinnable G H ↔ IsGroupAlwaysWinnable G' H := by
  constructor
  · intro h lam'
    have h1 := (Iso.isGroupWinnable_iff e (lam' ∘ e)).mp (h (lam' ∘ e))
    simpa [Function.comp_def] using h1
  · intro h lam
    exact (Iso.isGroupWinnable_iff e lam).mpr (h (lam ∘ e.symm))

end GroupLabelingGame

end PaperLib.SimpleGraph
