module

public import PaperLib.Combinatorics.Digraph.InArborescence

/-!
# Eulerian Tours, Rotor-Router Bijections, and the BEST Theorem

This module develops vertex-sequence Eulerian tours up to cyclic shift, proves the
de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte (BEST) theorem via the last-exit / rotor-router
bijection on top of `PaperLib.Combinatorics.Digraph.InArborescence`, and establishes the
arborescence-and-degree characterization of digraphs admitting a unique Eulerian tour up
to cyclic shift:

1. **Vertex-sequence Eulerian tours and cyclic shifts** (`Digraph.tourArcs`,
   `Digraph.IsEulerianTour`, `Digraph.StartsWithArc`, `Digraph.eulerianTourCountFrom`):
   indexing and membership lemmas for cyclic arc lists, cyclic-shift invariance, unique
   arc-anchored cyclic-shift representatives, arc count and balance consequences, vertex coverage
   of active vertices, and weak connectivity.
2. **Rotor-router bijection and the BEST theorem**
   (`Digraph.eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod`):
   exact enumeration `ε(D, v, w) = τ(D, v) * ∏ u, (d⁺_D(u) - 1)!` on finite weakly connected
   balanced digraphs with an arc `(v, w)`, proved via the explicit bijection between `(v, w)`-start
   Eulerian tours and rotor systems whose last-exit digraph forms a spanning in-arborescence
   rooted at `v`.
3. **Unique-Eulerian-tour digraphs** (`Digraph.HasUniqueEulerianTour`,
   `Digraph.hasUniqueEulerianTour_iff`):
   active, balanced, and weak-connectivity consequences, outdegree restriction `{1, 2}`, and the
   exact characterization by `∀ v, τ(D, v) = 1` and `∀ v, d⁺_D(v) ∈ {1, 2}`.
4. **Non-vacuity and separation benchmarks on `Fin 3`**:
   `directedCycle 3` has a unique Eulerian tour
   (`Digraph.hasUniqueEulerianTour_directedCycle_fin3`), whereas the loopless complete digraph
   `(⊤ : Digraph (Fin 3)).loopless` does not
   (`Digraph.not_hasUniqueEulerianTour_loopless_top_fin3`) despite having all outdegrees in
   `{1, 2}`.

## Main declarations

- `Digraph.tourArcs`, `Digraph.tourArcs_def`, `Digraph.length_tourArcs`, `Digraph.tourArcs_nil`,
  `Digraph.map_fst_tourArcs`, `Digraph.map_snd_tourArcs`, `Digraph.tourArcs_rotate`,
  `Digraph.getElem_tourArcs`, `Digraph.mem_tourArcs_iff_exists_idx`,
  `Digraph.mem_of_mem_tourArcs_fst`, `Digraph.mem_of_mem_tourArcs_snd`
- `Digraph.IsEulerianTour`, `Digraph.isEulerianTour_def`, `Digraph.isEulerianTour_iff`,
  `Digraph.IsEulerianTour.rotate`, `Digraph.isEulerianTour_rotate_iff`,
  `Digraph.IsEulerianTour.of_isRotated`, `Digraph.StartsWithArc`, `Digraph.startsWithArc_def`,
  `Digraph.startsWithArc_iff`, `Digraph.IsEulerianTour.existsUnique_isRotated_startsWithArc`
- `Digraph.IsEulerianTour.length_eq_arcCount`, `Digraph.IsEulerianTour.isBalanced`,
  `Digraph.IsEulerianTour.mem_of_isActive`, `Digraph.IsEulerianTour.connected`,
  `Digraph.eulerianTourCountFrom`, `Digraph.eulerianTourCountFrom_def`,
  `Digraph.eulerianTourCountFrom_eq_one_iff`
- `Digraph.eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod`
- `Digraph.HasUniqueEulerianTour`, `Digraph.hasUniqueEulerianTour_def`,
  `Digraph.hasUniqueEulerianTour_iff_def`, `Digraph.HasUniqueEulerianTour.isActive`,
  `Digraph.HasUniqueEulerianTour.isBalanced`, `Digraph.HasUniqueEulerianTour.connected`,
  `Digraph.HasUniqueEulerianTour.outDegree_eq_one_or_two`, `Digraph.hasUniqueEulerianTour_iff`
- `Digraph.hasUniqueEulerianTour_directedCycle_fin3`,
  `Digraph.not_hasUniqueEulerianTour_loopless_top_fin3`
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Vertex-Sequence Eulerian Tours and Cyclic Shifts -/

section EulerianTours
variable {V : Type*}

/-- The cyclic arc list `[(a₀, a₁), (a₁, a₂), ..., (a_{k-1}, a₀)]` of a vertex list `a : List V`.
-/
def tourArcs (a : List V) : List (V × V) :=
  a.zip (a.rotate 1)

/-- Definitional unfolding of `Digraph.tourArcs`. -/
lemma tourArcs_def (a : List V) : tourArcs a = a.zip (a.rotate 1) := (rfl)

/-- The cyclic arc list `tourArcs a` has the same length as `a`. -/
@[simp, grind =] theorem length_tourArcs (a : List V) : (tourArcs a).length = a.length := by
  simp [tourArcs_def]

@[simp] theorem tourArcs_nil : tourArcs ([] : List V) = [] := (rfl)

@[simp] theorem map_fst_tourArcs (a : List V) : (tourArcs a).map Prod.fst = a := by
  rw [tourArcs_def, List.map_fst_zip (by simp)]

@[simp] theorem map_snd_tourArcs (a : List V) : (tourArcs a).map Prod.snd = a.rotate 1 := by
  rw [tourArcs_def, List.map_snd_zip (by simp)]

/-- Rotating a vertex list by `r` positions rotates its cyclic arc list by `r` positions. -/
theorem tourArcs_rotate (a : List V) (r : ℕ) :
    tourArcs (a.rotate r) = (tourArcs a).rotate r := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hrot1 : (a.rotate r).rotate 1 = (a.rotate 1).rotate r := by
    rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
  simp only [tourArcs_def, hrot1, List.getElem_zip, List.getElem_rotate,
    List.length_zip, List.length_rotate, min_self]

/-- Indexing into `tourArcs a` at position `i` returns `(a[i], a[(i + 1) % a.length])`. -/
theorem getElem_tourArcs (a : List V) {i : ℕ} (hi : i < (tourArcs a).length) :
    (tourArcs a)[i] =
      (a[i]'(length_tourArcs a ▸ hi),
        a[(i + 1) % a.length]'(Nat.mod_lt _ (by rw [length_tourArcs] at hi; omega))) := by
  simp [tourArcs_def, List.getElem_rotate]

/-- An ordered pair `(u, w)` belongs to `tourArcs a` if and only if some cyclic index `i` of `a`
satisfies `a[i] = u` and `a[(i + 1) % a.length] = w`. -/
theorem mem_tourArcs_iff_exists_idx {a : List V} {u w : V} :
    (u, w) ∈ tourArcs a ↔
      ∃ i : ℕ, ∃ hi : i < a.length,
        a[i] = u ∧ a[(i + 1) % a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hget⟩
    have hi' : i < a.length := length_tourArcs a ▸ hi
    rw [getElem_tourArcs a hi] at hget
    exact ⟨i, hi', congrArg Prod.fst hget, congrArg Prod.snd hget⟩
  · rintro ⟨i, hi, hu, hw⟩
    have hi' : i < (tourArcs a).length := (length_tourArcs a).symm ▸ hi
    refine ⟨i, hi', ?_⟩
    rw [getElem_tourArcs a hi']
    exact Prod.ext hu hw

/-- If `(u, w)` appears in `tourArcs a`, then `u` appears in `a`. -/
theorem mem_of_mem_tourArcs_fst {a : List V} {u w : V} (h : (u, w) ∈ tourArcs a) : u ∈ a := by
  rw [← map_fst_tourArcs a]
  exact List.mem_map.mpr ⟨(u, w), h, rfl⟩

/-- If `(u, w)` appears in `tourArcs a`, then `w` appears in `a`. -/
theorem mem_of_mem_tourArcs_snd {a : List V} {u w : V} (h : (u, w) ∈ tourArcs a) : w ∈ a := by
  rw [← (List.rotate_perm a 1).mem_iff, ← map_snd_tourArcs a]
  exact List.mem_map.mpr ⟨(u, w), h, rfl⟩

/-- A nonempty vertex list `a : List V` is a closed Eulerian tour of `D` if `tourArcs a` has no
duplicate entries and traverses precisely the directed arcs of `D`. -/
def IsEulerianTour (D : Digraph V) (a : List V) : Prop :=
  a ≠ [] ∧ (tourArcs a).Nodup ∧ ∀ u w : V, (u, w) ∈ tourArcs a ↔ D.Adj u w

/-- Definitional unfolding of `Digraph.IsEulerianTour`. -/
lemma isEulerianTour_def (D : Digraph V) (a : List V) :
    D.IsEulerianTour a =
      (a ≠ [] ∧ (tourArcs a).Nodup ∧ ∀ u w : V, (u, w) ∈ tourArcs a ↔ D.Adj u w) := (rfl)

/-- Characterization of `Digraph.IsEulerianTour`. -/
@[grind =] theorem isEulerianTour_iff {D : Digraph V} {a : List V} :
    D.IsEulerianTour a ↔
      a ≠ [] ∧ (tourArcs a).Nodup ∧ ∀ u w : V, (u, w) ∈ tourArcs a ↔ D.Adj u w := .rfl

/-- Cyclic rotation preserves Eulerian tours. -/
theorem IsEulerianTour.rotate {D : Digraph V} {a : List V} (ha : D.IsEulerianTour a) (r : ℕ) :
    D.IsEulerianTour (a.rotate r) := by
  refine ⟨by simpa using ha.1, ?_, fun u w ↦ ?_⟩
  · rw [tourArcs_rotate, List.nodup_rotate]; exact ha.2.1
  · rw [tourArcs_rotate, List.mem_rotate]; exact ha.2.2 u w

/-- Rotating `a` by `r` positions yields an Eulerian tour if and only if `a` is an Eulerian tour. -/
@[simp] theorem isEulerianTour_rotate_iff {D : Digraph V} {a : List V} {r : ℕ} :
    D.IsEulerianTour (a.rotate r) ↔ D.IsEulerianTour a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rotate r⟩
  refine ⟨by simpa using h.1, ?_, fun u w ↦ ?_⟩
  · have hnd := h.2.1; rwa [tourArcs_rotate, List.nodup_rotate] at hnd
  · have hm := h.2.2 u w; rwa [tourArcs_rotate, List.mem_rotate] at hm

/-- Cyclic-shift equivalence `b ~r a` preserves Eulerian tours. -/
theorem IsEulerianTour.of_isRotated {D : Digraph V} {a b : List V} (ha : D.IsEulerianTour a)
    (hrot : b ~r a) : D.IsEulerianTour b := by
  obtain ⟨r, rfl⟩ := hrot.symm
  exact ha.rotate r

/-- Predicate asserting that the first traversed arc of `a` is `(v, w)`. -/
def StartsWithArc (a : List V) (v w : V) : Prop :=
  (tourArcs a).head? = some (v, w)

/-- Definitional unfolding of `Digraph.StartsWithArc`. -/
lemma startsWithArc_def (a : List V) (v w : V) :
    StartsWithArc a v w = ((tourArcs a).head? = some (v, w)) := (rfl)

/-- Characterization of `Digraph.StartsWithArc` via `(tourArcs a).head?`. -/
@[simp, grind =] theorem startsWithArc_iff {a : List V} {v w : V} :
    StartsWithArc a v w ↔ (tourArcs a).head? = some (v, w) := .rfl

/-- **Cyclic-shift normalization**: for every arc `(v, w)` of `D` and every Eulerian tour `a` of
`D`, the `List.IsRotated` equivalence class of `a` contains a unique representative `b ~r a` whose
first traversed arc is `(v, w)`. -/
theorem IsEulerianTour.existsUnique_isRotated_startsWithArc {D : Digraph V} {a : List V}
    (ha : D.IsEulerianTour a) {v w : V} (he : D.Adj v w) :
    ∃! b : List V, b ~r a ∧ StartsWithArc b v w := by
  have hmem : (v, w) ∈ tourArcs a := (ha.2.2 v w).mpr he
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  have hr_a : r < a.length := length_tourArcs a ▸ hr
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha.1
  have hstart_rot : ∀ k : ℕ, ∀ hk : k < a.length,
      StartsWithArc (a.rotate k) v w ↔
        (tourArcs a)[k]'((length_tourArcs a).symm ▸ hk) = (v, w) := fun k hk ↦ by
    have hne : tourArcs (a.rotate k) ≠ [] :=
      List.ne_nil_of_length_pos (by simp [hpos])
    rw [startsWithArc_iff, List.head?_eq_some_head hne, Option.some.injEq,
      List.head_eq_getElem_zero]
    simp only [tourArcs_rotate, List.getElem_rotate, length_tourArcs, zero_add,
      Nat.mod_eq_of_lt hk]
  refine ⟨a.rotate r, ⟨List.IsRotated.forall a r, (hstart_rot r hr_a).mpr hget⟩, ?_⟩
  rintro b ⟨hb_rot, hb_start⟩
  obtain ⟨n, -, rfl⟩ := List.isRotated_iff_mod.mp hb_rot.symm
  rw [← List.rotate_mod a n] at hb_start ⊢
  have hn_lt : n % a.length < a.length := Nat.mod_lt n hpos
  have hget_n : (tourArcs a)[n % a.length]'(by simpa) = (v, w) :=
    (hstart_rot (n % a.length) hn_lt).mp hb_start
  have hidx : (⟨n % a.length, by simpa⟩ : Fin (tourArcs a).length) = ⟨r, hr⟩ :=
    (List.nodup_iff_injective_getElem.mp ha.2.1) (hget_n.trans hget.symm)
  rw [Fin.mk.inj hidx]

/-- Every active vertex of `D` belongs to any Eulerian tour of `D`. -/
theorem IsEulerianTour.mem_of_isActive {D : Digraph V} {a : List V} (ha : D.IsEulerianTour a)
    {u : V} (hu : D.IsActive u) : u ∈ a := by
  obtain ⟨w, hw | hw⟩ := isActive_iff.mp hu
  · exact mem_of_mem_tourArcs_fst ((ha.2.2 u w).mpr hw)
  · exact mem_of_mem_tourArcs_snd ((ha.2.2 w u).mpr hw)

/-- If every vertex of a nonempty digraph `D` is active and `D` admits an Eulerian tour, then `D`
is weakly connected (`D.toSimpleGraphInclusive.Connected`). -/
theorem IsEulerianTour.connected [Nonempty V] {D : Digraph V} {a : List V}
    (ha : D.IsEulerianTour a) (hact : ∀ v : V, D.IsActive v) :
    D.toSimpleGraphInclusive.Connected := by
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha.1
  have hreach_idx : ∀ k : ℕ, ∀ hk : k < a.length,
      D.toSimpleGraphInclusive.Reachable (a[0]'hpos) (a[k]'hk) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk0 : k < a.length := Nat.lt_of_succ_lt hk
      have hmem : (a[k]'hk0, a[k + 1]'hk) ∈ tourArcs a := by
        rw [mem_tourArcs_iff_exists_idx]
        exact ⟨k, hk0, rfl, by simp [Nat.mod_eq_of_lt hk]⟩
      have hadj : D.Adj (a[k]'hk0) (a[k + 1]'hk) := (ha.2.2 _ _).mp hmem
      have hstep : D.toSimpleGraphInclusive.Reachable (a[k]'hk0) (a[k + 1]'hk) := by
        by_cases hEq : a[k]'hk0 = a[k + 1]'hk
        · exact hEq ▸ SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨hEq, .inl hadj⟩
      exact (ih hk0).trans hstep
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (ha.mem_of_isActive (hact u))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (ha.mem_of_isActive (hact v))
  exact (hreach_idx i hi).symm.trans (hreach_idx j hj)

/-- The number `ε(D, v, w)` of closed Eulerian tours of `D` whose first traversed arc is `(v, w)`.
-/
noncomputable def eulerianTourCountFrom (D : Digraph V) (v w : V) : ℕ :=
  Nat.card { a : List V // D.IsEulerianTour a ∧ StartsWithArc a v w }

/-- Definitional unfolding of `Digraph.eulerianTourCountFrom`. -/
lemma eulerianTourCountFrom_def (D : Digraph V) (v w : V) :
    D.eulerianTourCountFrom v w =
      Nat.card { a : List V // D.IsEulerianTour a ∧ StartsWithArc a v w } := (rfl)

/-- `D.eulerianTourCountFrom v w = 1` if and only if there exists a unique Eulerian tour of `D`
whose first traversed arc is `(v, w)`. -/
theorem eulerianTourCountFrom_eq_one_iff {D : Digraph V} {v w : V} :
    D.eulerianTourCountFrom v w = 1 ↔
      ∃! a : List V, D.IsEulerianTour a ∧ StartsWithArc a v w := by
  rw [eulerianTourCountFrom_def, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨⟨a, ha⟩, hu⟩ ↦ ⟨a, ha, fun b hb ↦ congrArg Subtype.val (hu ⟨b, hb⟩)⟩,
    fun ⟨a, ha, hu⟩ ↦ ⟨⟨a, ha⟩, fun ⟨b, hb⟩ ↦ Subtype.ext (hu b hb)⟩⟩

private lemma card_filter_tourArcs_eq_count [DecidableEq V] {a : List V}
    (hnd : (tourArcs a).Nodup) (f : V × V → V) (u : V) :
    #((tourArcs a).toFinset.filter fun p ↦ f p = u) = ((tourArcs a).map f).count u := by
  have hfeq : ((tourArcs a).toFinset.filter fun p ↦ f p = u) =
      ((tourArcs a).filter fun p ↦ f p == u).toFinset := by
    ext p; simp [beq_iff_eq]
  have hlen : ∀ l : List (V × V), (l.filter fun p ↦ f p == u).length = (l.map f).count u := by
    intro l; induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      split_ifs <;> simp [List.length_cons, ih]
  rw [hfeq, List.toFinset_card_of_nodup (hnd.filter _), hlen]

section FiniteTours
variable [Fintype V]

/-- Every Eulerian tour of a finite digraph `D` has length equal to `D.arcCount`. -/
theorem IsEulerianTour.length_eq_arcCount {D : Digraph V} {a : List V}
    (ha : D.IsEulerianTour a) : a.length = D.arcCount := by
  classical
  rw [← length_tourArcs, ← List.toFinset_card_of_nodup ha.2.1, arcCount_eq_card_filter]
  congr 1
  ext ⟨u, w⟩
  simp [ha.2.2 u w]

/-- Any finite digraph admitting an Eulerian tour is degree-balanced (`D.IsBalanced`). -/
theorem IsEulerianTour.isBalanced {D : Digraph V} {a : List V} (ha : D.IsEulerianTour a) :
    D.IsBalanced := by
  classical
  rw [isBalanced_iff]
  intro u
  have hfin : (tourArcs a).toFinset = Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2) := by
    ext ⟨x, y⟩; simp [ha.2.2 x y]
  have hout : D.outDegree u = a.count u := by
    rw [outDegree_eq_card_filter, ← map_fst_tourArcs a,
      ← card_filter_tourArcs_eq_count ha.2.1 Prod.fst u, hfin]
    refine Finset.card_bij (fun y _ ↦ (u, y))
      (fun y hy ↦ by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hy, trivial⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun ⟨x, y⟩ hp ↦ by
        simp only [mem_filter, mem_univ, true_and] at hp
        obtain ⟨hadj, rfl⟩ := hp
        exact ⟨y, mem_filter.mpr ⟨mem_univ y, hadj⟩, rfl⟩)
  have hin : D.inDegree u = (a.rotate 1).count u := by
    rw [inDegree_eq_card_filter, ← map_snd_tourArcs a,
      ← card_filter_tourArcs_eq_count ha.2.1 Prod.snd u, hfin]
    refine Finset.card_bij (fun x _ ↦ (x, u))
      (fun x hx ↦ by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx, trivial⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun ⟨x, y⟩ hp ↦ by
        simp only [mem_filter, mem_univ, true_and] at hp
        obtain ⟨hadj, rfl⟩ := hp
        exact ⟨x, mem_filter.mpr ⟨mem_univ x, hadj⟩, rfl⟩)
  rw [hin, hout, (List.rotate_perm a 1).count_eq]

end FiniteTours
end EulerianTours

/-! ### 2. Rotor-Router Bijection and the BEST Theorem -/

section BestHelpers
variable {V : Type*}

private def IsRotorList (D : Digraph V) (u : V) (l : List V) : Prop :=
  l.Nodup ∧ ∀ y : V, y ∈ l ↔ D.Adj u y

private def lastExitDigraph (v : V) (L : V → List V) : Digraph V where
  Adj u y := u ≠ v ∧ (L u).getLast? = some y

private def RotorAt (D : Digraph V) (v w : V) (L : V → List V) : Prop :=
  (∀ u : V, IsRotorList D u (L u)) ∧ (L v).head? = some w ∧
    (lastExitDigraph v L).IsInArborescence v

private def tourToRotor [DecidableEq V] (a : List V) (u : V) : List V :=
  ((tourArcs a).filter fun p ↦ p.1 == u).map Prod.snd

private lemma tourToRotor_isRotorList [DecidableEq V] {D : Digraph V} {a : List V}
    (ha : D.IsEulerianTour a) (u : V) : IsRotorList D u (tourToRotor a u) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · refine (List.nodup_map_iff_inj_on (ha.2.1.filter _)).mpr fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_
    have h1 : p₁.1 = u := by simpa using (List.mem_filter.mp hp₁).2
    have h2 : p₂.1 = u := by simpa using (List.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) hEq
  · simp only [tourToRotor, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists]
    constructor
    · rintro ⟨x, y', ⟨hmem, rfl⟩, rfl⟩; exact (ha.2.2 x y').mp hmem
    · intro huy; exact ⟨u, y, ⟨(ha.2.2 u y).mpr huy, rfl⟩, rfl⟩

private lemma tourToRotor_head [DecidableEq V] {a : List V} {v w : V}
    (hstart : StartsWithArc a v w) : (tourToRotor a v).head? = some w := by
  rw [startsWithArc_iff] at hstart
  rcases h : tourArcs a with _ | ⟨p, rest⟩
  · simp [h] at hstart
  · have hp : p = (v, w) := Option.some.inj (by simpa [h] using hstart)
    subst hp
    simp [tourToRotor, h]

private lemma forall_gt_idxOf_fst_ne [DecidableEq V] :
    ∀ {l : List (V × V)} (_ : l.Nodup) {u z : V},
      ((l.filter fun p ↦ p.1 == u).map Prod.snd).getLast? = some z →
      (u, z) ∈ l ∧ ∀ j : ℕ, ∀ hj : j < l.length, l.idxOf (u, z) < j → (l[j]'hj).1 ≠ u
  | [], _, _, _, hlast => by simp at hlast
  | p :: rest, hnd, u, z, hlast => by
    obtain ⟨hp_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    by_cases hpu : p.1 = u
    · by_cases hnil : (rest.filter fun q ↦ q.1 == u) = []
      · have hlast' : [p.2].getLast? = some z := by
          simpa [List.filter_cons, hpu, hnil] using hlast
        have hp2 : p.2 = z := Option.some.inj hlast'
        have hp_eq : p = (u, z) := Prod.ext hpu hp2
        refine ⟨hp_eq ▸ List.mem_cons_self, fun j hj hgt ↦ ?_⟩
        rw [hp_eq, List.idxOf_cons_self] at hgt
        cases j with
        | zero => omega
        | succ j' =>
          intro hEq
          have hmem : (p :: rest)[j' + 1]'hj ∈ rest.filter fun q ↦ q.1 == u :=
            List.mem_filter.mpr ⟨List.getElem_mem (by simpa using hj), by simpa using hEq⟩
          simp [hnil] at hmem
      · have hne_map : ((rest.filter fun q ↦ q.1 == u).map Prod.snd) ≠ [] := by
          simpa [List.map_eq_nil_iff] using hnil
        have hlast_rest : ((rest.filter fun q ↦ q.1 == u).map Prod.snd).getLast? = some z := by
          simpa [List.filter_cons, hpu, List.getLast?_cons_of_ne_nil hne_map] using hlast
        obtain ⟨hmem, hgt⟩ := forall_gt_idxOf_fst_ne hnd_rest hlast_rest
        have hne : p ≠ (u, z) := fun hEq ↦ hp_not (hEq ▸ hmem)
        refine ⟨List.mem_cons_of_mem p hmem, fun j hj hjgt ↦ ?_⟩
        rw [List.idxOf_cons_ne _ hne] at hjgt
        cases j with
        | zero => omega
        | succ j' => exact hgt j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjgt)
    · have hlast_rest : ((rest.filter fun q ↦ q.1 == u).map Prod.snd).getLast? = some z := by
        simpa [List.filter_cons, hpu] using hlast
      obtain ⟨hmem, hgt⟩ := forall_gt_idxOf_fst_ne hnd_rest hlast_rest
      have hne : p ≠ (u, z) := fun hEq ↦ hpu (congrArg Prod.fst hEq)
      refine ⟨List.mem_cons_of_mem p hmem, fun j hj hjgt ↦ ?_⟩
      rw [List.idxOf_cons_ne _ hne] at hjgt
      cases j with
      | zero => omega
      | succ j' => exact hgt j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjgt)

private def rotorWalk [DecidableEq V] :
    ℕ → V → (V → List V) → List V × V × (V → List V)
  | 0, cur, rem => ([], cur, rem)
  | fuel + 1, cur, rem =>
    match rem cur with
    | [] => ([], cur, rem)
    | y :: rest =>
      let res := rotorWalk fuel y (Function.update rem cur rest)
      (cur :: res.1, res.2.1, res.2.2)

private lemma rotorWalk_head? [DecidableEq V] :
    ∀ (fuel : ℕ) (cur : V) (rem : V → List V),
      let res := rotorWalk fuel cur rem
      (res.1 ++ [res.2.1]).head? = some cur
  | 0, cur, rem => rfl
  | fuel + 1, cur, rem => by
    dsimp only [rotorWalk]
    cases rem cur with
    | nil => rfl
    | cons y rest => rfl

private lemma rotorWalk_filter_append [DecidableEq V] :
    ∀ (fuel : ℕ) (cur : V) (rem : V → List V) (u : V),
      let res := rotorWalk fuel cur rem
      let wa := (res.1 ++ [res.2.1]).zip (res.1 ++ [res.2.1]).tail
      ((wa.filter fun p ↦ p.1 == u).map Prod.snd) ++ res.2.2 u = rem u
  | 0, cur, rem, u => by simp [rotorWalk]
  | fuel + 1, cur, rem, u => by
    dsimp only [rotorWalk]
    rcases hcur : rem cur with _ | ⟨y, rest⟩
    · simp
    · let rem' := Function.update rem cur rest
      let res' := rotorWalk fuel y rem'
      have hhead : (res'.1 ++ [res'.2.1]).head? = some y := rotorWalk_head? fuel y rem'
      rcases htail : res'.1 ++ [res'.2.1] with _ | ⟨y', ys⟩
      · simp [htail] at hhead
      · have hy' : y' = y := Option.some.inj (by simpa [htail] using hhead)
        rw [hy'] at htail
        have ih := rotorWalk_filter_append fuel y rem' u
        have hwa_eq : ((cur :: res'.1) ++ [res'.2.1]).zip
            ((cur :: res'.1) ++ [res'.2.1]).tail =
            (cur, y) :: (res'.1 ++ [res'.2.1]).zip (res'.1 ++ [res'.2.1]).tail := by
          simp [htail]
        dsimp only
        rw [hwa_eq]
        by_cases huc : u = cur
        · subst huc; simpa [rem', hcur] using ih
        · simpa [rem', Function.update_of_ne huc, Ne.symm huc] using ih

private lemma nodup_of_filter_fst_nodup [DecidableEq V] :
    ∀ {l : List (V × V)}, (∀ u : V, (l.filter fun p ↦ p.1 == u).Nodup) → l.Nodup
  | [], _ => List.nodup_nil
  | p :: rest, h => by
    have hnd_p : p ∉ rest.filter (fun q ↦ q.1 == p.1) ∧
        (rest.filter fun q ↦ q.1 == p.1).Nodup := by
      simpa [List.filter_cons] using h p.1
    refine List.nodup_cons.mpr ⟨fun hm ↦ hnd_p.1 (List.mem_filter.mpr ⟨hm, by simp⟩),
      nodup_of_filter_fst_nodup fun u ↦ ?_⟩
    by_cases hpu : p.1 = u
    · subst hpu; exact hnd_p.2
    · simpa [List.filter_cons, hpu] using h u

private lemma rotorWalk_drop_tourToRotor [DecidableEq V] {a : List V} (v : V)
    (ha_head : a.head? = some v) :
    ∀ (fuel k : ℕ), k + fuel = a.length →
      (rotorWalk fuel (if hk : k < a.length then a[k] else v)
        (fun u ↦ (((tourArcs a).drop k).filter fun p ↦ p.1 == u).map Prod.snd)).1 =
          a.drop k
  | 0, k, hk => by
    have heq : k = a.length := by omega
    subst heq
    simp [rotorWalk]
  | fuel + 1, k, hk => by
    have hk_lt : k < a.length := by omega
    have hk_arc : k < (tourArcs a).length := (length_tourArcs a).symm ▸ hk_lt
    have hdrop_arc : (tourArcs a).drop k = (tourArcs a)[k]'hk_arc :: (tourArcs a).drop (k + 1) :=
      List.drop_eq_getElem_cons hk_arc
    have hget := getElem_tourArcs a hk_arc
    let rem : V → List V := fun u ↦ (((tourArcs a).drop k).filter fun p ↦ p.1 == u).map Prod.snd
    let rem' : V → List V :=
      fun u ↦ (((tourArcs a).drop (k + 1)).filter fun p ↦ p.1 == u).map Prod.snd
    let y : V := a[(k + 1) % a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt))
    have hrem_cur : rem (a[k]'hk_lt) = y :: rem' (a[k]'hk_lt) := by
      simp only [rem, rem', hdrop_arc, hget, List.filter_cons, beq_self_eq_true]
      rfl
    have hupd : Function.update rem (a[k]'hk_lt) (rem' (a[k]'hk_lt)) = rem' := by
      funext u
      by_cases hu : u = a[k]'hk_lt
      · subst hu; rw [Function.update_self]
      · rw [Function.update_of_ne hu]
        simp only [rem, rem', hdrop_arc, hget, List.filter_cons]
        have hne : (a[k]'hk_lt == u) = false := beq_false_of_ne (Ne.symm hu)
        simp [hne]
    have hy_eq : y = if hk1 : k + 1 < a.length then a[k + 1] else v := by
      split_ifs with hk1
      · simp only [y, Nat.mod_eq_of_lt hk1]
      · have heq : k + 1 = a.length := by omega
        have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hk_lt)
        have h0 : a[0]'(Nat.zero_lt_of_lt hk_lt) = a.head ha_ne :=
          (List.head_eq_getElem_zero ha_ne).symm
        simp only [y, heq, Nat.mod_self]
        rw [h0]
        exact Option.some.inj ((List.head?_eq_some_head ha_ne).symm.trans ha_head)
    have ih := rotorWalk_drop_tourToRotor v ha_head fuel (k + 1) (by omega)
    have hcur_eq : (if hk : k < a.length then a[k] else v) = a[k] := by split_ifs; rfl
    dsimp only [rotorWalk]
    rw [hcur_eq]
    change (match rem (a[k]'hk_lt) with
      | [] => ([], a[k]'hk_lt, rem)
      | y₁ :: rest =>
        let res := rotorWalk fuel y₁ (Function.update rem (a[k]'hk_lt) rest)
        (a[k]'hk_lt :: res.1, res.2.1, res.2.2)).1 = a.drop k
    rw [hrem_cur]
    dsimp only
    rw [hupd, hy_eq, ih, List.cons_getElem_drop_succ]

private lemma natCard_nodup_enum_eq_factorial (S : Finset V) :
    Nat.card { l : List V // l.Nodup ∧ ∀ y : V, y ∈ l ↔ y ∈ S } = (#S).factorial := by
  classical
  let k := #S
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hlen_eq : ∀ l : List V, l.Nodup → (∀ y, y ∈ l ↔ y ∈ S) → l.length = k :=
    fun l hnd hmem ↦ by
      have hfin : l.toFinset = S := by ext y; simp [hmem y]
      rw [← List.toFinset_card_of_nodup hnd, hfin]
  let φ : Equiv.Perm (Fin k) → { l : List V // l.Nodup ∧ ∀ y : V, y ∈ l ↔ y ∈ S } := fun σ ↦
    ⟨(List.finRange k).map fun i ↦ (e (σ i)).val, by
      refine (List.nodup_map_iff_inj_on (List.nodup_finRange k)).mpr fun i _ j _ hEq ↦ ?_
      exact σ.injective (e.injective (Subtype.ext hEq)),
      fun y ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e (σ i)).property, fun hy ↦
          ⟨σ.symm (e.symm ⟨y, hy⟩), by simp⟩⟩⟩
  have hbij : Bijective φ := by
    refine ⟨fun σ₁ σ₂ hEq ↦ ?_, fun ⟨l, hnd, hmem⟩ ↦ ?_⟩
    · ext i
      have h1 : i.val < (φ σ₁).val.length := by simp [φ]
      have h2 : i.val < (φ σ₂).val.length := by simp [φ]
      have hget := congrArg (fun x : List V ↦ x[i.val]?) (congrArg Subtype.val hEq)
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hget
      simp only [φ, List.getElem_map, List.getElem_finRange] at hget
      simpa using congrArg Fin.val (e.injective (Subtype.ext hget))
    · have hl : l.length = k := hlen_eq l hnd hmem
      let g : Fin k → Fin k := fun i ↦
        e.symm ⟨l[i.val]'(by omega), (hmem _).mp (List.getElem_mem (by omega))⟩
      have hginj : Injective g := fun i j hij ↦ by
        have hval : l[i.val]'(by omega) = l[j.val]'(by omega) :=
          congrArg Subtype.val (e.symm.injective hij)
        have hfin : (⟨i.val, by omega⟩ : Fin l.length) = ⟨j.val, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) hval
        exact Fin.ext (Fin.mk.inj hfin)
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨σ, Subtype.ext (List.ext_getElem (by simp [φ, hl]) fun i hi₁ _ ↦ ?_)⟩
      have hik : i < k := by simpa [φ] using hi₁
      simp only [φ, List.getElem_map, List.getElem_finRange]
      change (e (g ⟨i, hik⟩)).val = l[i]
      simp [g]
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end BestHelpers

section BestTheorem
variable {V : Type*} [Fintype V]

private lemma outDegree_pos_of_connected_of_isBalanced {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced) {v w : V}
    (he : D.Adj v w) (u : V) : 0 < D.outDegree u := by
  by_cases huv : u = v
  · subst huv; exact outDegree_pos_iff.mpr ⟨w, he⟩
  · obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ z _ hadj _ =>
      rcases hadj.2 with huz | hzu
      · exact outDegree_pos_iff.mpr ⟨z, huz⟩
      · rw [hbal.outDegree_eq_inDegree u]
        exact inDegree_pos_iff.mpr ⟨z, hzu⟩

private lemma isRotorList_length {D : Digraph V} {u : V} {l : List V}
    (h : IsRotorList D u l) : l.length = D.outDegree u := by
  classical
  have hfin : l.toFinset = Finset.univ.filter fun y ↦ D.Adj u y := by
    ext y; simp [h.2 y]
  rw [← List.toFinset_card_of_nodup h.1, hfin, outDegree_eq_card_filter]

private lemma natCard_anchored_rotorList_head {D : Digraph V} {u z : V} (huz : D.Adj u z) :
    Nat.card { l : List V // IsRotorList D u l ∧ l.head? = some z } =
      (D.outDegree u - 1).factorial := by
  classical
  let S : Finset V := (Finset.univ.filter fun y ↦ D.Adj u y).erase z
  have hS_card : #S = D.outDegree u - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ z, huz⟩),
      outDegree_eq_card_filter]
  rw [← hS_card, ← natCard_nodup_enum_eq_factorial S]
  refine Nat.card_congr
    { toFun := fun l ↦ ⟨l.val.tail, ?_⟩
      invFun := fun r ↦ ⟨z :: r.val, ?_⟩
      left_inv := fun l ↦ Subtype.ext (by
        rcases hl : l.val with _ | ⟨a, rest⟩
        · have h := l.property.2; simp [hl] at h
        · have ha : a = z := Option.some.inj (by simpa [hl] using l.property.2)
          simp [hl, ha])
      right_inv := fun _ ↦ rfl }
  · rcases hl : l.val with _ | ⟨a, rest⟩
    · have h := l.property.2; simp [hl] at h
    · have ha : a = z := Option.some.inj (by simpa [hl] using l.property.2)
      rw [ha] at hl
      have hnd_all := l.property.1.1
      rw [hl] at hnd_all
      obtain ⟨hz_not, hnd_rest⟩ := List.nodup_cons.mp hnd_all
      refine ⟨hnd_rest, fun y ↦ ?_⟩
      simp only [List.tail_cons, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hy ↦ ⟨fun hyz ↦ hz_not (hyz ▸ hy),
        (l.property.1.2 y).mp (hl ▸ List.mem_cons_of_mem z hy)⟩, fun ⟨hyz, huy⟩ ↦ ?_⟩
      exact (List.mem_cons.mp (hl ▸ (l.property.1.2 y).mpr huy)).resolve_left hyz
  · refine ⟨⟨List.nodup_cons.mpr ⟨fun hz ↦ (Finset.mem_erase.mp ((r.property.2 z).mp hz)).1 rfl,
    r.property.1⟩,
      fun y ↦ ?_⟩, rfl⟩
    simp only [List.mem_cons, r.property.2, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hyz : y = z
    · subst hyz; simp [huz]
    · simp [hyz]

private lemma natCard_anchored_rotorList_last {D : Digraph V} {u z : V} (huz : D.Adj u z) :
    Nat.card { l : List V // IsRotorList D u l ∧ l.getLast? = some z } =
      (D.outDegree u - 1).factorial := by
  rw [← natCard_anchored_rotorList_head huz]
  exact Nat.card_congr
    { toFun := fun l ↦ ⟨l.val.reverse, ⟨List.nodup_reverse.mpr l.property.1.1,
        fun y ↦ List.mem_reverse.trans (l.property.1.2 y)⟩,
        by rw [List.head?_reverse]; exact l.property.2⟩
      invFun := fun l ↦ ⟨l.val.reverse, ⟨List.nodup_reverse.mpr l.property.1.1,
        fun y ↦ List.mem_reverse.trans (l.property.1.2 y)⟩,
        by rw [List.getLast?_reverse]; exact l.property.2⟩
      left_inv := fun l ↦ Subtype.ext l.val.reverse_reverse
      right_inv := fun l ↦ Subtype.ext l.val.reverse_reverse }

private lemma natCard_rotorAt_eq {D : Digraph V} {v w : V} (he : D.Adj v w) :
    Nat.card { L : V → List V // RotorAt D v w L } =
      D.spanningInArborescenceCount v * ∏ u : V, (D.outDegree u - 1).factorial := by
  classical
  let Arb := { T : Digraph V // T ≤ D ∧ T.IsInArborescence v }
  let Fiber (T : Arb) (u : V) : Type _ :=
    { l : List V // IsRotorList D u l ∧
      if h : u = v then l.head? = some w
      else l.getLast? = some (T.property.2.existsUnique_adj_of_ne h).choose }
  have hcard_fiber : ∀ (T : Arb) (u : V),
      Nat.card (Fiber T u) = (D.outDegree u - 1).factorial := fun T u ↦ by
    by_cases huv : u = v
    · subst huv
      rw [← natCard_anchored_rotorList_head he]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun l ↦ by simp)
    · rw [← natCard_anchored_rotorList_last
        (T.property.1 (T.property.2.existsUnique_adj_of_ne huv).choose_spec.1)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun l ↦ by simp [huv])
  have hequiv : { L : V → List V // RotorAt D v w L } ≃ Σ T : Arb, ∀ u : V, Fiber T u :=
    { toFun := fun ⟨L, hrot, hhead, harb⟩ ↦
        ⟨⟨lastExitDigraph v L, fun u y ⟨_, hlast⟩ ↦
          (hrot u).2 y |>.mp (List.mem_of_getLast? hlast), harb⟩, fun u ↦
          ⟨L u, hrot u, by
            split_ifs with huv
            · exact huv ▸ hhead
            · exact (harb.existsUnique_adj_of_ne huv).choose_spec.1.2⟩⟩
      invFun := fun ⟨T, f⟩ ↦
        have hhead' : (f v).val.head? = some w := by
          have hv := (f v).property.2
          split_ifs at hv with h
          · exact hv
          · exact absurd rfl h
        have hT_eq : lastExitDigraph v (fun u ↦ (f u).val) = T.val := by
          ext u y
          by_cases huv : u = v
          · subst huv; exact iff_of_false (fun h ↦ h.1 rfl) (T.property.2.isSink_root.not_adj y)
          · have hlast : (f u).val.getLast? =
            some (T.property.2.existsUnique_adj_of_ne huv).choose := by
              have hu := (f u).property.2; split_ifs at hu; exact hu
            have hspec := (T.property.2.existsUnique_adj_of_ne huv).choose_spec
            simp only [lastExitDigraph, huv, ne_eq, not_false_eq_true, true_and, hlast,
              Option.some.injEq]
            exact ⟨fun hy ↦ hy ▸ hspec.1, fun huy ↦ (hspec.2 y huy).symm⟩
        ⟨fun u ↦ (f u).val, fun u ↦ (f u).property.1, hhead', by rw [hT_eq]; exact T.property.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨T, f⟩ ↦ by
        have hT_eq : lastExitDigraph v (fun u ↦ (f u).val) = T.val := by
          ext u y
          by_cases huv : u = v
          · subst huv; exact iff_of_false (fun h ↦ h.1 rfl) (T.property.2.isSink_root.not_adj y)
          · have hlast : (f u).val.getLast? =
            some (T.property.2.existsUnique_adj_of_ne huv).choose := by
              have hu := (f u).property.2; split_ifs at hu; exact hu
            have hspec := (T.property.2.existsUnique_adj_of_ne huv).choose_spec
            simp only [lastExitDigraph, huv, ne_eq, not_false_eq_true, true_and, hlast,
              Option.some.injEq]
            exact ⟨fun hy ↦ hy ▸ hspec.1, fun huy ↦ (hspec.2 y huy).symm⟩
        have hstep : ∀ (T' : Arb) (_ : T' = T) (f' : ∀ u, Fiber T' u)
            (_ : ∀ u, (f' u).val = (f u).val),
            (⟨T', f'⟩ : Σ T : Arb, ∀ u : V, Fiber T u) = ⟨T, f⟩ := by
          rintro T' rfl f' hval
          exact congrArg (Sigma.mk T') (funext fun u ↦ Subtype.ext (hval u))
        exact hstep _ (Subtype.ext hT_eq) _ (fun _ ↦ rfl) }
  have hfin_dig : Finite (Digraph V) :=
    Finite.of_injective arcSet (LeftInverse.injective ofArcSet_arcSet)
  let _ : Finite Arb := @Subtype.finite _ hfin_dig _
  let _ : Fintype Arb := Fintype.ofFinite Arb
  let _ : ∀ T : Arb, Finite (∀ u : V, Fiber T u) := fun T ↦ by
    let _ : ∀ u : V, Finite (Fiber T u) := fun u ↦
      (Nat.card_pos_iff.mp (by rw [hcard_fiber T u]; exact Nat.factorial_pos _)).2
    exact Pi.finite
  rw [Nat.card_congr hequiv, Nat.card_sigma]
  simp_rw [Nat.card_pi, hcard_fiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    spanningInArborescenceCount_def]

private lemma tourToRotor_isInArborescence [DecidableEq V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced)
    {v w : V} (he : D.Adj v w) {a : List V}
    (ha : D.IsEulerianTour a) (hstart : StartsWithArc a v w) :
    (lastExitDigraph v (tourToRotor a)).IsInArborescence v := by
  let T := lastExitDigraph v (tourToRotor a)
  rw [isInArborescence_iff_unique_out_and_reflTransGen]
  have hout : ∀ u : V, u ≠ v → ∃! z : V, T.Adj u z := fun u huv ↦ by
    obtain ⟨y₀, hy₀⟩ :=
      outDegree_pos_iff.mp (outDegree_pos_of_connected_of_isBalanced hconn hbal he u)
    have hne : tourToRotor a u ≠ [] :=
      List.ne_nil_of_mem ((tourToRotor_isRotorList ha u).2 y₀ |>.mpr hy₀)
    let z := (tourToRotor a u).getLast hne
    have hz : (tourToRotor a u).getLast? = some z := List.getLast?_eq_some_getLast hne
    exact ⟨z, ⟨huv, hz⟩, fun z' ⟨_, hz'⟩ ↦ Option.some.inj (hz'.symm.trans hz)⟩
  have ha_len : a.length = D.arcCount := ha.length_eq_arcCount
  have ha_pos : 0 < a.length := List.length_pos_iff.mpr ha.1
  have ha_head : a.head? = some v := by
    rcases hta : tourArcs a with _ | ⟨p, _⟩
    · simp [startsWithArc_iff, hta] at hstart
    · have hp : p = (v, w) := Option.some.inj (by simpa [startsWithArc_iff, hta] using hstart)
      have hmap := congrArg List.head? (map_fst_tourArcs a)
      rw [hta, List.map_cons, hp] at hmap
      exact hmap.symm
  have ha0 : a[0]'ha_pos = v := by
    rw [← List.head_eq_getElem_zero ha.1]
    exact Option.some.inj ((List.head?_eq_some_head ha.1).symm.trans ha_head)
  have hrec : ∀ (n : ℕ) (u z : V), T.Adj u z →
      D.arcCount - (tourArcs a).idxOf (u, z) = n → ReflTransGen T.Adj u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u z hTuz hn
      have ⟨huv, hlast⟩ := hTuz
      obtain ⟨hmem, _⟩ := forall_gt_idxOf_fst_ne ha.2.1 hlast
      let i := (tourArcs a).idxOf (u, z)
      have hi_arc : i < (tourArcs a).length := List.idxOf_lt_length_of_mem hmem
      have hi_a : i < a.length := length_tourArcs a ▸ hi_arc
      by_cases hzv : z = v
      · exact hzv ▸ ReflTransGen.single hTuz
      · have hget_i : (tourArcs a)[i]'hi_arc = (u, z) := List.getElem_idxOf hi_arc
        have hmod : a[(i + 1) % a.length]'(Nat.mod_lt _ ha_pos) = z :=
          congrArg Prod.snd ((getElem_tourArcs a hi_arc).symm.trans hget_i)
        have hi_next : i + 1 < a.length := by
          by_contra hle
          have heq_len : i + 1 = a.length := by omega
          have hmod0 : (i + 1) % a.length = 0 := by rw [heq_len, Nat.mod_self]
          simp only [hmod0] at hmod
          exact hzv (hmod.symm.trans ha0)
        have hi_next_arc : i + 1 < (tourArcs a).length := (length_tourArcs a).symm ▸ hi_next
        have hfst_next : ((tourArcs a)[i + 1]'hi_next_arc).1 = z := by
          rw [getElem_tourArcs a hi_next_arc]
          simpa [Nat.mod_eq_of_lt hi_next] using hmod
        obtain ⟨z', hTzz', -⟩ := hout z hzv
        obtain ⟨hmem_z, hgt_z⟩ := forall_gt_idxOf_fst_ne ha.2.1 hTzz'.2
        let k := (tourArcs a).idxOf (z, z')
        have hk_arc : k < (tourArcs a).length := List.idxOf_lt_length_of_mem hmem_z
        have hk_not_lt : ¬ k < i + 1 := fun hlt ↦ hgt_z (i + 1) hi_next_arc hlt hfst_next
        have hlt_diff : D.arcCount - k < D.arcCount - i := by
          have hk_len : k < D.arcCount := ha_len ▸ (length_tourArcs a ▸ hk_arc)
          change D.arcCount - k < D.arcCount - i
          omega
        exact ReflTransGen.head hTuz (ih (D.arcCount - k) (hn ▸ hlt_diff) z z' hTzz' rfl)
  refine ⟨isSink_iff.mpr fun _ h ↦ h.1 rfl, hout, fun u ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ .refl
  · obtain ⟨z, hTuz, -⟩ := hout u huv
    exact hrec _ u z hTuz rfl

private noncomputable def rotorToTour [DecidableEq V] (D : Digraph V) (v : V) (L : V → List V) :
    List V :=
  (rotorWalk D.arcCount v L).1

private lemma sum_length_update_cons [DecidableEq V] (rem : V → List V) (cur y : V)
    (rest : List V) (hcur : rem cur = y :: rest) :
    (∑ u : V, (Function.update rem cur rest u).length) + 1 = ∑ u : V, (rem u).length := by
  rw [← Finset.add_sum_erase Finset.univ (fun u ↦ (Function.update rem cur rest u).length)
    (Finset.mem_univ cur), ← Finset.add_sum_erase Finset.univ (fun u ↦ (rem u).length)
    (Finset.mem_univ cur)]
  have hsum_eq : ∑ u ∈ Finset.univ.erase cur, (Function.update rem cur rest u).length =
      ∑ u ∈ Finset.univ.erase cur, (rem u).length :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  rw [hsum_eq, Function.update_self, hcur, List.length_cons]
  omega

private lemma rotorWalk_halt_and_length [DecidableEq V] :
    ∀ (fuel : ℕ) (cur : V) (rem : V → List V),
      ∑ u : V, (rem u).length ≤ fuel →
      let res := rotorWalk fuel cur rem
      res.2.2 res.2.1 = [] ∧
        res.1.length + ∑ u : V, (res.2.2 u).length = ∑ u : V, (rem u).length
  | 0, cur, rem, hfuel => by
    have h0 : (rem cur).length = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun u ↦ (rem u).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ cur)).trans hfuel)
    exact ⟨List.eq_nil_of_length_eq_zero h0, by simp [rotorWalk]⟩
  | fuel + 1, cur, rem, hfuel => by
    dsimp only [rotorWalk]
    rcases hcur : rem cur with _ | ⟨y, rest⟩
    · exact ⟨hcur, by simp⟩
    · have hsum := sum_length_update_cons rem cur y rest hcur
      have ih := rotorWalk_halt_and_length fuel y (Function.update rem cur rest) (by omega)
      refine ⟨ih.1, ?_⟩
      simp only [List.length_cons]
      omega

private lemma card_filter_snd_le_inDegree [DecidableEq V] {D : Digraph V}
    {wa : List (V × V)} (hnd : wa.Nodup) (hadj : ∀ p ∈ wa, D.Adj p.1 p.2) (z : V) :
    (wa.filter fun p ↦ p.2 == z).length ≤ D.inDegree z ∧
      (∀ x : V, D.Adj x z → (x, z) ∉ wa →
        (wa.filter fun p ↦ p.2 == z).length < D.inDegree z) := by
  classical
  have hsub : (wa.filter fun p ↦ p.2 == z).toFinset ⊆
      Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.2 = z := by
    intro p hp
    obtain ⟨hp_wa, hp_z⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hadj p hp_wa, by simpa using hp_z⟩
  have hcard_rhs : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.2 = z).card =
      D.inDegree z := by
    rw [inDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ h1⟩)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦
        Prod.ext hEq ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm))
      (fun x hx ↦ ⟨(x, z), Finset.mem_filter.mpr
        ⟨Finset.mem_univ (x, z), (Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩)
  have hcard_lhs : (wa.filter fun p ↦ p.2 == z).toFinset.card =
      (wa.filter fun p ↦ p.2 == z).length := List.toFinset_card_of_nodup (hnd.filter _)
  refine ⟨?_, fun x hxz hx_not ↦ ?_⟩
  · rw [← hcard_lhs, ← hcard_rhs]; exact Finset.card_le_card hsub
  · have hssub : (wa.filter fun p ↦ p.2 == z).toFinset ⊂
        Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.2 = z :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ by
        have hmem : (x, z) ∈ (wa.filter fun p ↦ p.2 == z).toFinset := by
          rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ (x, z), hxz, rfl⟩
        exact hx_not (List.mem_filter.mp (List.mem_toFinset.mp hmem)).1⟩
    rw [← hcard_lhs, ← hcard_rhs]
    exact Finset.card_lt_card hssub

private lemma rotorToTour_spec [DecidableEq V] {D : Digraph V} (hbal : D.IsBalanced)
    {v w : V} (he : D.Adj v w) {L : V → List V} (hL : RotorAt D v w L) :
    let a := rotorToTour D v L
    D.IsEulerianTour a ∧ StartsWithArc a v w ∧ tourToRotor a = L := by
  let res := rotorWalk D.arcCount v L
  let wa := (res.1 ++ [res.2.1]).zip (res.1 ++ [res.2.1]).tail
  have hL_sum : ∑ u : V, (L u).length = D.arcCount := by
    rw [← D.sum_outDegree_eq_arcCount]
    exact Finset.sum_congr rfl fun u _ ↦ isRotorList_length (hL.1 u)
  obtain ⟨hhalt, hlen_sum⟩ := rotorWalk_halt_and_length D.arcCount v L (le_of_eq hL_sum)
  have hwa_fst : wa.map Prod.fst = res.1 := by
    refine List.ext_getElem (by simp [wa]) fun i hi₁ hi₂ ↦ ?_
    simp [wa, List.getElem_append_left hi₂]
  have hwa_snd : wa.map Prod.snd = (res.1 ++ [res.2.1]).tail := by
    rw [List.map_snd_zip (by simp)]
  have hnd_wa : wa.Nodup := by
    refine nodup_of_filter_fst_nodup fun u ↦ List.Nodup.of_map Prod.snd ?_
    have hpref := rotorWalk_filter_append D.arcCount v L u
    change ((wa.filter fun p ↦ p.1 == u).map Prod.snd) ++ res.2.2 u = L u at hpref
    exact (hL.1 u).1.sublist (hpref ▸ List.sublist_append_left _ _)
  have hadj_wa : ∀ p ∈ wa, D.Adj p.1 p.2 := fun ⟨u, y⟩ hp ↦ by
    have hpref := rotorWalk_filter_append D.arcCount v L u
    change ((wa.filter fun p ↦ p.1 == u).map Prod.snd) ++ res.2.2 u = L u at hpref
    have hy : y ∈ (wa.filter fun p ↦ p.1 == u).map Prod.snd :=
      List.mem_map.mpr ⟨(u, y), List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩
    exact ((hL.1 u).2 y).mp (hpref ▸ List.mem_append_left _ hy)
  have hcount_bal : ∀ u : V,
      (wa.filter fun p ↦ p.1 == u).length + (if u = res.2.1 then 1 else 0) =
        (wa.filter fun p ↦ p.2 == u).length + (if u = v then 1 else 0) := fun u ↦ by
    have hlen_filter : ∀ (f : V × V → V),
        (wa.filter fun p ↦ f p == u).length = (wa.map f).count u := fun f ↦ by
      clear * -; induction wa with
      | nil => rfl
      | cons p l ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]
        split_ifs <;> simp [List.length_cons, ih]
    rw [hlen_filter Prod.fst, hlen_filter Prod.snd, hwa_fst, hwa_snd]
    have hhead : (res.1 ++ [res.2.1]).head? = some v := rotorWalk_head? D.arcCount v L
    rcases hsp : res.1 ++ [res.2.1] with _ | ⟨x, xs⟩
    · simp [hsp] at hhead
    · have hx : x = v := Option.some.inj (by simpa [hsp] using hhead)
      rw [hx] at hsp
      have hcnt := congrArg (List.count u) hsp
      simp only [List.count_append, List.count_cons, List.count_nil, zero_add, beq_iff_eq,
        List.tail_cons] at hcnt ⊢
      have hcnt1 : (if res.2.1 = u then (1 : ℕ) else 0) = if u = res.2.1 then 1 else 0 :=
        if_congr eq_comm rfl rfl
      have hcnt2 : (if v = u then (1 : ℕ) else 0) = if u = v then 1 else 0 :=
        if_congr eq_comm rfl rfl
      simpa only [hcnt1, hcnt2] using hcnt
  have hout_add : ∀ u : V,
      (wa.filter fun p ↦ p.1 == u).length + (res.2.2 u).length = D.outDegree u := fun u ↦ by
    have hpref := rotorWalk_filter_append D.arcCount v L u
    change ((wa.filter fun p ↦ p.1 == u).map Prod.snd) ++ res.2.2 u = L u at hpref
    have hlen := congrArg List.length hpref
    rw [List.length_append, List.length_map, isRotorList_length (hL.1 u)] at hlen
    exact hlen
  have hx_eq : res.2.1 = v := by
    by_contra hne
    have hcb := hcount_bal res.2.1
    have hout_eq := hout_add res.2.1
    rw [hhalt, List.length_nil, add_zero] at hout_eq
    simp only [↓reduceIte, hne] at hcb
    have hle := (card_filter_snd_le_inDegree hnd_wa hadj_wa res.2.1).1
    have hbal_x := hbal.inDegree_eq_outDegree res.2.1
    omega
  have hrem_nil : ∀ u : V, res.2.2 u = [] := fun u ↦ by
    refine ReflTransGen.head_induction_on (hL.2.2.reflTransGen u) (hx_eq ▸ hhalt)
      fun {x z} hxz _ ih ↦ ?_
    by_contra hne_x
    have hpref := rotorWalk_filter_append D.arcCount v L x
    change ((wa.filter fun p ↦ p.1 == x).map Prod.snd) ++ res.2.2 x = L x at hpref
    have hz_last_L : (L x).getLast? = some z := hxz.2
    have hz_last_rem : (res.2.2 x).getLast? = some z := by
      rw [← hz_last_L, ← hpref, List.getLast?_append_of_ne_nil _ hne_x]
    have hz_mem_rem : z ∈ res.2.2 x := List.mem_of_getLast? hz_last_rem
    have hdisj := (List.nodup_append.mp (hpref ▸ (hL.1 x).1)).2.2
    have hz_not_fst : z ∉ (wa.filter fun p ↦ p.1 == x).map Prod.snd :=
      fun hm ↦ hdisj z hm z hz_mem_rem rfl
    have hxz_not_wa : (x, z) ∉ wa := fun hm ↦
      hz_not_fst (List.mem_map.mpr ⟨(x, z), List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩)
    have hxz_D : D.Adj x z := ((hL.1 x).2 z).mp (List.mem_of_getLast? hz_last_L)
    have hlt := (card_filter_snd_le_inDegree hnd_wa hadj_wa z).2 x hxz_D hxz_not_wa
    have hcb := hcount_bal z
    rw [hx_eq] at hcb
    have hout_z := hout_add z
    rw [ih, List.length_nil, add_zero] at hout_z
    have hbal_z := hbal.inDegree_eq_outDegree z
    omega
  have hres_len : res.1.length = D.arcCount := by
    have hsum0 : ∑ u : V, (res.2.2 u).length = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [hrem_nil u, List.length_nil]
    have hsum' : (rotorWalk D.arcCount v L).1.length +
        ∑ u : V, ((rotorWalk D.arcCount v L).2.2 u).length = D.arcCount := hlen_sum.trans hL_sum
    change res.1.length + ∑ u : V, (res.2.2 u).length = D.arcCount at hsum'
    rw [hsum0, add_zero] at hsum'
    exact hsum'
  have harc_pos : 0 < D.arcCount := by
    rw [← D.sum_outDegree_eq_arcCount]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨v, Finset.mem_univ v, outDegree_pos_iff.mpr ⟨w, he⟩⟩
  have hres_ne : res.1 ≠ [] := List.ne_nil_of_length_pos (hres_len ▸ harc_pos)
  have hwa_tour : wa = tourArcs res.1 := by
    rcases hres_eq : res.1 with _ | ⟨a₀, as⟩
    · exact (hres_ne hres_eq).elim
    have hhead : (res.1 ++ [res.2.1]).head? = some v := rotorWalk_head? D.arcCount v L
    rw [hres_eq] at hhead
    have ha0 : a₀ = v := Option.some.inj hhead
    rw [ha0] at hres_eq ⊢
    have hrot1 : (v :: as).rotate 1 = as ++ [v] := by simp [List.rotate_cons_succ]
    dsimp only [wa]
    rw [hres_eq, hx_eq]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi_len : i < (v :: as).length := by simpa [length_tourArcs] using hi₂
    simp only [tourArcs_def, hrot1, List.getElem_zip]
    rw [List.getElem_append_left hi_len]
    simp only [List.cons_append, List.tail_cons]
  have htourToRotor : tourToRotor res.1 = L := by
    funext u
    have hpref := rotorWalk_filter_append D.arcCount v L u
    change ((wa.filter fun p ↦ p.1 == u).map Prod.snd) ++ res.2.2 u = L u at hpref
    rwa [hrem_nil u, List.append_nil, hwa_tour] at hpref
  refine ⟨⟨hres_ne, hwa_tour ▸ hnd_wa, fun u y ↦ ?_⟩, ?_, htourToRotor⟩
  · constructor
    · intro hy; exact hadj_wa (u, y) (hwa_tour ▸ hy)
    · intro huy
      have hy_L : y ∈ tourToRotor res.1 u := by rw [htourToRotor]; exact ((hL.1 u).2 y).mpr huy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy_L
      obtain ⟨hp_tour, hp_u⟩ := List.mem_filter.mp hp
      have rfl_u : p.1 = u := by simpa using hp_u
      rwa [← rfl_u]
  · rw [startsWithArc_iff]
    rcases harc_eq : D.arcCount with _ | fuel
    · omega
    have hL_v : L v ≠ [] := List.ne_nil_of_mem (((hL.1 v).2 w).mpr he)
    rcases hLv_eq : L v with _ | ⟨w', rest⟩
    · exact (hL_v hLv_eq).elim
    have hw' : w' = w := Option.some.inj (by simpa [hLv_eq] using hL.2.1)
    rw [hw'] at hLv_eq
    have hres_cons : res.1 =
        v :: (rotorWalk fuel w (Function.update L v rest)).1 := by
      simp [res, harc_eq, rotorWalk, hLv_eq]
    have hhead2 : ((rotorWalk fuel w (Function.update L v rest)).1 ++
        [(rotorWalk fuel w (Function.update L v rest)).2.1]).head? = some w :=
      rotorWalk_head? fuel w (Function.update L v rest)
    have hres_tail : (res.1.rotate 1).head? = some w := by
      rw [hres_cons, List.rotate_cons_succ]
      cases h1 : (rotorWalk fuel w (Function.update L v rest)).1 with
      | nil =>
        have hx1 : (rotorWalk fuel w (Function.update L v rest)).2.1 = w := by
          simpa [h1] using hhead2
        have hx_res : res.2.1 = (rotorWalk fuel w (Function.update L v rest)).2.1 := by
          simp [res, harc_eq, rotorWalk, hLv_eq]
        rw [← hx_res, hx_eq] at hx1
        simp [hx1]
      | cons z zs =>
        have hz : z = w := Option.some.inj (by simpa [h1] using hhead2)
        simp [hz]
    rw [tourArcs_def]
    rcases h1 : res.1 with _ | ⟨x, xs⟩
    · exact (hres_ne h1).elim
    have hx : x = v := by rw [hres_cons] at h1; exact (List.cons.inj h1).1.symm
    rw [hx] at h1
    rcases h2 : (v :: xs).rotate 1 with _ | ⟨y, ys⟩
    · have hlen0 := congrArg List.length h2
      simp at hlen0
    have hy : y = w := Option.some.inj (by simpa [h1, h2] using hres_tail)
    rw [hy] at h2
    dsimp only [rotorToTour]
    change ((res.1).zip (res.1.rotate 1)).head? = some (v, w)
    rw [h1, h2]
    simp

/-- **The BEST Theorem** (de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte): on a finite weakly
connected balanced digraph `D` with a directed arc `(v, w)`, the number of Eulerian tours starting
with `(v, w)` equals `D.spanningInArborescenceCount v * ∏ u : V, (D.outDegree u - 1).factorial`. -/
theorem eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced) {v w : V}
    (he : D.Adj v w) :
    D.eulerianTourCountFrom v w =
      D.spanningInArborescenceCount v * ∏ u : V, (D.outDegree u - 1).factorial := by
  classical
  let e : { a : List V // D.IsEulerianTour a ∧ StartsWithArc a v w } ≃
      { L : V → List V // RotorAt D v w L } :=
    { toFun := fun ⟨a, ha, hstart⟩ ↦ ⟨tourToRotor a,
        tourToRotor_isRotorList ha, tourToRotor_head hstart,
        tourToRotor_isInArborescence hconn hbal he ha hstart⟩
      invFun := fun ⟨L, hL⟩ ↦
        ⟨rotorToTour D v L, (rotorToTour_spec hbal he hL).1, (rotorToTour_spec hbal he hL).2.1⟩
      left_inv := fun ⟨a, ha, hstart⟩ ↦ Subtype.ext <| by
        change (rotorWalk D.arcCount v (tourToRotor a)).1 = a
        have ha_len : a.length = D.arcCount := ha.length_eq_arcCount
        have ha_pos : 0 < a.length := List.length_pos_iff.mpr ha.1
        have ha_head : a.head? = some v := by
          rcases hta : tourArcs a with _ | ⟨p, rest⟩
          · simp [startsWithArc_iff, hta] at hstart
          · have hp : p = (v, w) := Option.some.inj (by simpa [startsWithArc_iff, hta] using hstart)
            have hmap := congrArg List.head? (map_fst_tourArcs a)
            rw [hta, List.map_cons, hp] at hmap
            exact hmap.symm
        have hdrop := rotorWalk_drop_tourToRotor v ha_head a.length 0 (zero_add _)
        have hcur : (if hk : 0 < a.length then a[0] else v) = v := by
          split_ifs
          rw [← List.head_eq_getElem_zero ha.1]
          exact Option.some.inj ((List.head?_eq_some_head ha.1).symm.trans ha_head)
        rw [hcur] at hdrop
        change (rotorWalk D.arcCount v (fun u ↦
          ((tourArcs a).filter fun p ↦ p.1 == u).map Prod.snd)).1 = a
        simpa [ha_len] using hdrop
      right_inv := fun ⟨L, hL⟩ ↦ Subtype.ext (rotorToTour_spec hbal he hL).2.2 }
  rw [eulerianTourCountFrom_def, Nat.card_congr e, natCard_rotorAt_eq he]

end BestTheorem

/-! ### 3. Unique-Eulerian-Tour Digraphs -/

section UniqueEulerianTour
variable {V : Type*}

/-- A digraph `D` has a unique Eulerian tour (up to cyclic shift) if every vertex is active and
`D` admits an Eulerian tour `a` such that every Eulerian tour `b` satisfies `b ~r a`. -/
def HasUniqueEulerianTour (D : Digraph V) : Prop :=
  (∀ v : V, D.IsActive v) ∧
    ∃ a : List V, D.IsEulerianTour a ∧ ∀ b : List V, D.IsEulerianTour b → b ~r a

/-- Definitional unfolding of `Digraph.HasUniqueEulerianTour`. -/
lemma hasUniqueEulerianTour_def (D : Digraph V) :
    D.HasUniqueEulerianTour =
      ((∀ v : V, D.IsActive v) ∧
        ∃ a : List V, D.IsEulerianTour a ∧ ∀ b : List V, D.IsEulerianTour b → b ~r a) := (rfl)

/-- Definitional characterization of `Digraph.HasUniqueEulerianTour`. -/
@[simp, grind =] theorem hasUniqueEulerianTour_iff_def {D : Digraph V} :
    D.HasUniqueEulerianTour ↔
      (∀ v : V, D.IsActive v) ∧
        ∃ a : List V, D.IsEulerianTour a ∧ ∀ b : List V, D.IsEulerianTour b → b ~r a := .rfl

/-- Every vertex of a digraph having a unique Eulerian tour is active. -/
theorem HasUniqueEulerianTour.isActive {D : Digraph V} (h : D.HasUniqueEulerianTour) (v : V) :
    D.IsActive v :=
  h.1 v

/-- Any finite digraph having a unique Eulerian tour is degree-balanced (`D.IsBalanced`). -/
theorem HasUniqueEulerianTour.isBalanced [Fintype V] {D : Digraph V}
    (h : D.HasUniqueEulerianTour) : D.IsBalanced := by
  obtain ⟨a, ha, -⟩ := h.2
  exact ha.isBalanced

/-- Any nonempty digraph having a unique Eulerian tour is weakly connected
(`D.toSimpleGraphInclusive.Connected`). -/
theorem HasUniqueEulerianTour.connected [Nonempty V] {D : Digraph V}
    (h : D.HasUniqueEulerianTour) : D.toSimpleGraphInclusive.Connected := by
  obtain ⟨a, ha, -⟩ := h.2
  exact ha.connected h.1

private lemma HasUniqueEulerianTour.eulerianTourCountFrom_eq_one {D : Digraph V}
    (h : D.HasUniqueEulerianTour) {v w : V} (he : D.Adj v w) :
    D.eulerianTourCountFrom v w = 1 := by
  obtain ⟨a, ha, huniq⟩ := h.2
  obtain ⟨b, ⟨hb_rot, hb_start⟩, hb_uniq⟩ := ha.existsUnique_isRotated_startsWithArc he
  refine eulerianTourCountFrom_eq_one_iff.mpr
    ⟨b, ⟨ha.of_isRotated hb_rot, hb_start⟩, fun b' ⟨hb', hb'_start⟩ ↦ ?_⟩
  exact hb_uniq b' ⟨huniq b' hb', hb'_start⟩

private lemma HasUniqueEulerianTour.outDegree_pos [Fintype V] {D : Digraph V}
    (h : D.HasUniqueEulerianTour) (v : V) : 0 < D.outDegree v := by
  have hact := isActive_iff_outDegree_add_inDegree_pos.mp (h.isActive v)
  rw [h.isBalanced.inDegree_eq_outDegree v] at hact
  omega

/-- Every vertex of a finite digraph having a unique Eulerian tour has outdegree `1` or `2`. -/
theorem HasUniqueEulerianTour.outDegree_eq_one_or_two [Fintype V] {D : Digraph V}
    (h : D.HasUniqueEulerianTour) (v : V) : D.outDegree v = 1 ∨ D.outDegree v = 2 := by
  let _ : Nonempty V := ⟨v⟩
  have hpos := h.outDegree_pos v
  obtain ⟨w, he⟩ := outDegree_pos_iff.mp hpos
  have hbest := eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod
    h.connected h.isBalanced he
  rw [h.eulerianTourCountFrom_eq_one he] at hbest
  have hprod : ∏ u : V, (D.outDegree u - 1).factorial = 1 :=
    Nat.eq_one_of_mul_eq_one_left hbest.symm
  have hfac : (D.outDegree v - 1).factorial = 1 :=
    Finset.prod_eq_one_iff.mp hprod v (Finset.mem_univ v)
  have hle : D.outDegree v - 1 ≤ 1 := Nat.factorial_eq_one.mp hfac
  omega

/-- **Unique-Eulerian-tour characterization**: a finite nonempty digraph `D` has every vertex
active and a unique Eulerian tour up to cyclic shift if and only if
`D.spanningInArborescenceCount v = 1` and `D.outDegree v ∈ {1, 2}` for every vertex `v`. -/
theorem hasUniqueEulerianTour_iff [Fintype V] [Nonempty V] {D : Digraph V} :
    D.HasUniqueEulerianTour ↔
      (∀ v : V, D.spanningInArborescenceCount v = 1) ∧
        ∀ v : V, D.outDegree v = 1 ∨ D.outDegree v = 2 := by
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun v ↦ h.outDegree_eq_one_or_two v⟩
    obtain ⟨w, he⟩ := outDegree_pos_iff.mp (h.outDegree_pos v)
    have hbest := eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod
      h.connected h.isBalanced he
    rw [h.eulerianTourCountFrom_eq_one he] at hbest
    exact Nat.eq_one_of_mul_eq_one_right hbest.symm
  · rintro ⟨harb, hdeg⟩
    have hact : ∀ v : V, D.IsActive v := fun v ↦ by
      have hpos : 0 < D.outDegree v := by rcases hdeg v with h1 | h2 <;> omega
      obtain ⟨w, hw⟩ := outDegree_pos_iff.mp hpos
      exact IsActive.of_adj_left hw
    have hconn : D.toSimpleGraphInclusive.Connected :=
      connected_of_forall_spanningInArborescenceCount_eq_one harb
    have hbal : D.IsBalanced := isBalanced_of_forall_spanningInArborescenceCount_eq_one harb
    obtain ⟨v⟩ := ‹Nonempty V›
    have hpos : 0 < D.outDegree v := by rcases hdeg v with h1 | h2 <;> omega
    obtain ⟨w, he⟩ := outDegree_pos_iff.mp hpos
    have hbest := eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod hconn hbal he
    have hprod : ∏ u : V, (D.outDegree u - 1).factorial = 1 :=
      Finset.prod_eq_one fun u _ ↦
        Nat.factorial_eq_one.mpr (by rcases hdeg u with h1 | h2 <;> omega)
    rw [harb v, hprod, one_mul] at hbest
    obtain ⟨a, ⟨ha, ha_start⟩, ha_uniq⟩ := eulerianTourCountFrom_eq_one_iff.mp hbest
    refine ⟨hact, a, ha, fun b hb ↦ ?_⟩
    obtain ⟨b', ⟨hb'_rot, hb'_start⟩, -⟩ := hb.existsUnique_isRotated_startsWithArc he
    have hb'_eq : b' = a := ha_uniq b' ⟨hb.of_isRotated hb'_rot, hb'_start⟩
    exact hb'_eq ▸ hb'_rot.symm

end UniqueEulerianTour

/-! ### 4. Non-Vacuity and Separation Benchmarks on `Fin 3` -/

section Benchmarks

/-- Positive non-vacuity witness on `Fin 3`: `directedCycle 3` has a unique Eulerian tour. -/
theorem hasUniqueEulerianTour_directedCycle_fin3 :
    (directedCycle 3).HasUniqueEulerianTour := by
  classical
  refine ⟨fun v ↦ ?_, [0, 1, 2], ⟨by decide, by decide, fun u w ↦ ?_⟩, fun b hb ↦ ?_⟩
  · fin_cases v
    · exact IsActive.of_adj_left ((directedCycle_adj 0 1).mpr rfl)
    · exact IsActive.of_adj_left ((directedCycle_adj 1 2).mpr rfl)
    · exact IsActive.of_adj_left ((directedCycle_adj 2 0).mpr rfl)
  · fin_cases u <;> fin_cases w <;> simp [tourArcs_def, directedCycle_adj]
  · obtain ⟨b', ⟨hb'_rot, hb'_start⟩, -⟩ :=
      hb.existsUnique_isRotated_startsWithArc ((directedCycle_adj 0 1).mpr rfl)
    have hb' : (directedCycle 3).IsEulerianTour b' := hb.of_isRotated hb'_rot
    have hlen_c : (directedCycle 3).arcCount = 3 := by
      rw [arcCount_eq_card_filter]
      have : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ (directedCycle 3).Adj p.1 p.2) =
          {(0, 1), (1, 2), (2, 0)} := by
        ext ⟨u, w⟩; fin_cases u <;> fin_cases w <;> simp [directedCycle_adj]
      rw [this]; decide
    have hlen : b'.length = 3 := hb'.length_eq_arcCount.trans hlen_c
    rcases hb'_eq : b' with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [hb'_eq] at hlen
    have ha01 : (x₀, x₁) = (0, 1) :=
      Option.some.inj (by simpa [hb'_eq, startsWithArc_iff, tourArcs_def] using hb'_start)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha01
    have h12 : (directedCycle 3).Adj 1 x₂ :=
      (hb'.2.2 1 x₂).mp (by simp [hb'_eq, tourArcs_def])
    have hx₂ : x₂ = 2 := by
      fin_cases x₂ <;> simp_all [directedCycle_adj]
    subst hx₂
    rw [← hb'_eq]
    exact hb'_rot.symm

/-- Negative separation benchmark on `Fin 3`: `(⊤ : Digraph (Fin 3)).loopless` has every outdegree
equal to `2 ∈ {1, 2}`, yet does not have a unique Eulerian tour because it has multiple spanning
in-arborescences rooted at `0`. -/
theorem not_hasUniqueEulerianTour_loopless_top_fin3 :
    ¬ ((⊤ : Digraph (Fin 3)).loopless).HasUniqueEulerianTour := by
  intro h
  have harb1 : ((⊤ : Digraph (Fin 3)).loopless).spanningInArborescenceCount 0 = 1 :=
    (hasUniqueEulerianTour_iff.mp h).1 0
  let T₁ : Digraph (Fin 3) := ⟨fun u w ↦ u ≠ 0 ∧ w = 0⟩
  let T₂ : Digraph (Fin 3) := ⟨fun u w ↦ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0)⟩
  have hT₁_le : T₁ ≤ (⊤ : Digraph (Fin 3)).loopless := fun u w ⟨hu0, hw0⟩ ↦
    (loopless_adj _ u w).mpr ⟨trivial, fun huw ↦ hu0 (huw.trans hw0)⟩
  have hT₂_le : T₂ ≤ (⊤ : Digraph (Fin 3)).loopless := by
    rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [loopless_adj]
  have hT₁_arb : T₁.IsInArborescence 0 := by
    rw [isInArborescence_iff_unique_out_and_reflTransGen]
    refine ⟨isSink_iff.mpr fun _ h ↦ h.1 rfl, fun u hu ↦ ⟨0, ⟨hu, rfl⟩, fun _ hw ↦ hw.2⟩,
      fun u ↦ ?_⟩
    fin_cases u
    · exact .refl
    · exact ReflTransGen.single ⟨by decide, rfl⟩
    · exact ReflTransGen.single ⟨by decide, rfl⟩
  have hT₂_arb : T₂.IsInArborescence 0 := by
    rw [isInArborescence_iff_unique_out_and_reflTransGen]
    refine ⟨isSink_iff.mpr fun w h ↦ (by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1),
      fun u hu ↦ ?_, fun u ↦ ?_⟩
    · fin_cases u
      · exact (hu rfl).elim
      · exact ⟨2, .inl ⟨rfl, rfl⟩, fun w hw ↦ by
          rcases hw with ⟨-, rfl⟩ | ⟨h, -⟩
          · rfl
          · simp at h⟩
      · exact ⟨0, .inr ⟨rfl, rfl⟩, fun w hw ↦ by
          rcases hw with ⟨h, -⟩ | ⟨-, rfl⟩
          · simp at h
          · rfl⟩
    · fin_cases u
      · exact .refl
      · exact ReflTransGen.head (.inl ⟨rfl, rfl⟩) (ReflTransGen.single (.inr ⟨rfl, rfl⟩))
      · exact ReflTransGen.single (.inr ⟨rfl, rfl⟩)
  obtain ⟨T₀, -, huniq⟩ := spanningInArborescenceCount_eq_one_iff.mp harb1
  have hEq : T₁ = T₂ := (huniq T₁ ⟨hT₁_le, hT₁_arb⟩).trans (huniq T₂ ⟨hT₂_le, hT₂_arb⟩).symm
  have h10 : T₂.Adj 1 0 := hEq ▸ (⟨by decide, rfl⟩ : T₁.Adj 1 0)
  rcases h10 with ⟨-, h⟩ | ⟨h, -⟩ <;> simp at h

end Benchmarks

end Digraph

end
