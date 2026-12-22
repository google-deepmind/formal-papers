module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat

/-!
# Rooted Path Packings and Path-Packing Numbers on Simple Graphs

This module develops rooted walks, internal-vertex set avoidance (`SimpleGraph.Walk.Avoids`),
$(r, X)$-path packings (`SimpleGraph.IsPathPacking`), and the local path-packing number
`SimpleGraph.pathPackingNumber` ($\mathrm{pp}^r_X(v)$) on arbitrary simple graphs
(`SimpleGraph V`), establishing endpoint injectivity, finiteness and realization on finite target
sets, boundary evaluations at $r = 0$, $X = \emptyset$, and $r = 1$, radius and target-set
monotonicity via prefix truncation, and root-exclusion invariance.

## Main declarations

- `SimpleGraph.RootedWalk`, `SimpleGraph.Walk.Avoids`, `SimpleGraph.walk_avoids_def`,
  `SimpleGraph.walk_avoids_iff`, `SimpleGraph.walk_avoids_nil`,
  `SimpleGraph.walk_avoids_cons_nil`, `SimpleGraph.walk_avoids_cons_cons_nil`,
  `SimpleGraph.Walk.Avoids.mono`
- `SimpleGraph.IsPathPacking`, `SimpleGraph.isPathPacking_def`, `SimpleGraph.isPathPacking_iff`,
  `SimpleGraph.isPathPacking_empty`, `SimpleGraph.IsPathPacking.subset`,
  `SimpleGraph.IsPathPacking.target_ne_root`, `SimpleGraph.IsPathPacking.target_injOn`,
  `SimpleGraph.IsPathPacking.card_le_ncard`, `SimpleGraph.IsPathPacking.card_le_finset`,
  `SimpleGraph.IsPathPacking.mono_radius`
- `SimpleGraph.pathPackingNumber`, `SimpleGraph.pathPackingNumber_def`,
  `SimpleGraph.exists_isPathPacking_card_eq`, `SimpleGraph.le_pathPackingNumber`,
  `SimpleGraph.pathPackingNumber_le_of_forall`, `SimpleGraph.pathPackingNumber_le_ncard`,
  `SimpleGraph.pathPackingNumber_zero`, `SimpleGraph.pathPackingNumber_empty`,
  `SimpleGraph.pathPackingNumber_mono_radius`, `SimpleGraph.pathPackingNumber_mono_set`,
  `SimpleGraph.pathPackingNumber_sdiff_singleton_self`,
  `SimpleGraph.pathPackingNumber_one_eq_ncard`, `SimpleGraph.pathPackingNumber_one_finset_eq`,
  `SimpleGraph.ncard_neighborSet_inter_le_pathPackingNumber`,
  `SimpleGraph.card_neighborFinset_inter_le_pathPackingNumber`

## References

* Christine Awofeso, Patrick Greaves, Oded Lachish, Felix Reidl, *A practical algorithm for
  2-admissibility*, arXiv:2505.03419 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Rooted Walks and Internal-Vertex Avoidance -/

section RootedWalks

variable {V : Type*} {G : SimpleGraph V}

/-- A walk in `G` starting at a fixed root vertex `v` and ending at a variable `target : V`. -/
@[ext]
structure RootedWalk (G : SimpleGraph V) (v : V) where
  /-- The terminal vertex of the walk. -/
  target : V
  /-- The walk from the root `v` to `target`. -/
  walk : G.Walk v target
  deriving DecidableEq

/-- A walk `p : G.Walk u w` *avoids* a vertex set `X` if every internal vertex of `p` lies
outside `X`. -/
def Walk.Avoids {u w : V} (p : G.Walk u w) (X : Set V) : Prop :=
  ∀ x ∈ p.support, x ≠ u → x ≠ w → x ∉ X

/-- Definitional expansion of `SimpleGraph.Walk.Avoids`. -/
theorem walk_avoids_def {u w : V} (p : G.Walk u w) (X : Set V) :
    p.Avoids X = ∀ x ∈ p.support, x ≠ u → x ≠ w → x ∉ X := rfl

/-- Logical characterization of `SimpleGraph.Walk.Avoids`. -/
@[simp, grind =]
theorem walk_avoids_iff {u w : V} {p : G.Walk u w} {X : Set V} :
    p.Avoids X ↔ ∀ x ∈ p.support, x ≠ u → x ≠ w → x ∉ X := Iff.rfl

/-- The empty walk `Walk.nil` avoids every vertex set `X`. -/
theorem walk_avoids_nil {u : V} (X : Set V) : (Walk.nil : G.Walk u u).Avoids X := by
  intro x hx hxu
  simp only [Walk.support_nil, List.mem_singleton] at hx
  exact (hxu hx).elim

/-- A single-edge walk `Walk.cons h Walk.nil` avoids every vertex set `X`. -/
theorem walk_avoids_cons_nil {u w : V} (h : G.Adj u w) (X : Set V) :
    (Walk.cons h Walk.nil).Avoids X := by
  intro x hx hxu hxw
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl <;> contradiction

/-- A two-edge walk `Walk.cons h₁ (Walk.cons h₂ Walk.nil)` avoids `X` if and only if its
unique internal vertex `y` does not belong to `X`. -/
theorem walk_avoids_cons_cons_nil {u y w : V} (h₁ : G.Adj u y) (h₂ : G.Adj y w) (X : Set V) :
    (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).Avoids X ↔ y ∉ X := by
  refine ⟨fun h ↦ h y (by simp) h₁.ne' h₂.ne, fun hy x hx hxu hxw hxX ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hxu rfl
  · exact hy hxX
  · exact hxw rfl

/-- Avoiding a larger vertex set implies avoiding any subset. -/
theorem Walk.Avoids.mono {u w : V} {p : G.Walk u w} {X Y : Set V}
    (h : p.Avoids Y) (hXY : X ⊆ Y) : p.Avoids X :=
  fun x hx hxu hxw hxX ↦ h x hx hxu hxw (hXY hxX)

private lemma exists_first_mem_support_of_not_of_mem [DecidableEq V] {u w : V}
    (p : G.Walk u w) (P : V → Prop) (hu : ¬ P u) (hw : P w) :
    ∃ (z₀ : V) (hz₀ : z₀ ∈ p.support), P z₀ ∧
      ∀ z ∈ (p.takeUntil z₀ hz₀).support, z ≠ z₀ → ¬ P z := by
  classical
  induction p with
  | nil => exact (hu hw).elim
  | @cons u' v' w' hadj q ih =>
    by_cases hv' : P v'
    · have hz₀ : v' ∈ (Walk.cons hadj q).support :=
        List.mem_cons_of_mem u' q.start_mem_support
      refine ⟨v', hz₀, hv', fun z hz hzne ↦ ?_⟩
      rw [Walk.takeUntil_cons q.start_mem_support hadj.ne, Walk.takeUntil_first] at hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact hu
      · exact (hzne rfl).elim
    · obtain ⟨z₀, hz₀', hPz₀, hfirst⟩ := ih hv' hw
      have hz₀ : z₀ ∈ (Walk.cons hadj q).support := List.mem_cons_of_mem u' hz₀'
      have huz₀ : u' ≠ z₀ := fun heq ↦ hu (heq ▸ hPz₀)
      refine ⟨z₀, hz₀, hPz₀, fun z hz hzne ↦ ?_⟩
      rw [Walk.takeUntil_cons hz₀' huz₀] at hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact hfirst z hz' hzne

end RootedWalks

/-! ### $(r, X)$-Path Packings and Local Path-Packing Numbers -/

section PathPacking

variable {V : Type*} {G : SimpleGraph V}

/-- A finite set `P` of rooted walks from `v` is an *$(r, X)$-path packing* at `v` if every
walk in `P` is a path of length `1 ≤ length ≤ r` ending in `X` and avoiding `X` internally,
and any two distinct walks in `P` meet only at `v`. -/
def IsPathPacking (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V)
    (P : Finset (G.RootedWalk v)) : Prop :=
  (∀ p ∈ P, p.walk.IsPath ∧ 1 ≤ p.walk.length ∧ p.walk.length ≤ r ∧
    p.target ∈ X ∧ p.walk.Avoids X) ∧
  (P : Set (G.RootedWalk v)).Pairwise fun p q ↦
    ∀ x ∈ p.walk.support, x ∈ q.walk.support → x = v

/-- Definitional expansion of `SimpleGraph.IsPathPacking`. -/
theorem isPathPacking_def (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V)
    (P : Finset (G.RootedWalk v)) :
    G.IsPathPacking r X v P =
      ((∀ p ∈ P, p.walk.IsPath ∧ 1 ≤ p.walk.length ∧ p.walk.length ≤ r ∧
        p.target ∈ X ∧ p.walk.Avoids X) ∧
      (P : Set (G.RootedWalk v)).Pairwise fun p q ↦
        ∀ x ∈ p.walk.support, x ∈ q.walk.support → x = v) := rfl

/-- Logical characterization of `SimpleGraph.IsPathPacking`. -/
@[simp, grind =]
theorem isPathPacking_iff {G : SimpleGraph V} {r : ℕ} {X : Set V} {v : V}
    {P : Finset (G.RootedWalk v)} :
    G.IsPathPacking r X v P ↔
      (∀ p ∈ P, p.walk.IsPath ∧ 1 ≤ p.walk.length ∧ p.walk.length ≤ r ∧
        p.target ∈ X ∧ p.walk.Avoids X) ∧
      (P : Set (G.RootedWalk v)).Pairwise fun p q ↦
        ∀ x ∈ p.walk.support, x ∈ q.walk.support → x = v := Iff.rfl

/-- The empty finset `∅` is an $(r, X)$-path packing at every vertex `v`. -/
theorem isPathPacking_empty (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V) :
    G.IsPathPacking r X v ∅ :=
  ⟨fun _ hp ↦ (Finset.notMem_empty _ hp).elim, by simp⟩

/-- Every subset of an $(r, X)$-path packing is an $(r, X)$-path packing. -/
theorem IsPathPacking.subset {r : ℕ} {X : Set V} {v : V} {P Q : Finset (G.RootedWalk v)}
    (hQ : G.IsPathPacking r X v Q) (hPQ : P ⊆ Q) : G.IsPathPacking r X v P :=
  ⟨fun p hp ↦ hQ.1 p (hPQ hp), hQ.2.mono (Finset.coe_subset.mpr hPQ)⟩

/-- Every walk in an $(r, X)$-path packing has target distinct from the root `v`. -/
theorem IsPathPacking.target_ne_root {r : ℕ} {X : Set V} {v : V}
    {P : Finset (G.RootedWalk v)} (hP : G.IsPathPacking r X v P)
    {p : G.RootedWalk v} (hp : p ∈ P) : p.target ≠ v := by
  intro heq
  obtain ⟨hpath, hlen, -⟩ := hP.1 p hp
  rcases p with ⟨target, walk⟩; dsimp at heq; subst heq
  cases walk.isPath_iff_nil.mp hpath; simp at hlen

/-- Distinct walks in an $(r, X)$-path packing have distinct terminal vertices. -/
theorem IsPathPacking.target_injOn {r : ℕ} {X : Set V} {v : V}
    {P : Finset (G.RootedWalk v)} (hP : G.IsPathPacking r X v P) :
    Set.InjOn RootedWalk.target (P : Set (G.RootedWalk v)) := by
  intro p hp q hq heq
  by_contra hpq
  have hq_mem : p.target ∈ q.walk.support := by
    rcases q with ⟨q_target, q_walk⟩; dsimp at heq; subst heq; exact q_walk.end_mem_support
  exact hP.target_ne_root hp (hP.2 hp hq hpq p.target p.walk.end_mem_support hq_mem)

/-- An $(r, X)$-path packing into a finite set `X` has size at most `X.ncard`. -/
theorem IsPathPacking.card_le_ncard {r : ℕ} {X : Set V} (hX : X.Finite) {v : V}
    {P : Finset (G.RootedWalk v)} (hP : G.IsPathPacking r X v P) : #P ≤ X.ncard := by
  have himg : RootedWalk.target '' (P : Set (G.RootedWalk v)) ⊆ X := by
    rintro _ ⟨p, hp, rfl⟩; exact (hP.1 p hp).2.2.2.1
  calc #P = (P : Set (G.RootedWalk v)).ncard := (Set.ncard_coe_finset P).symm
    _ = (RootedWalk.target '' (P : Set (G.RootedWalk v))).ncard :=
        hP.target_injOn.ncard_image.symm
    _ ≤ X.ncard := Set.ncard_le_ncard himg hX

/-- An $(r, X)$-path packing into a `Finset V` has size at most `#X`. -/
theorem IsPathPacking.card_le_finset {r : ℕ} {X : Finset V} {v : V}
    {P : Finset (G.RootedWalk v)} (hP : G.IsPathPacking r (X : Set V) v P) : #P ≤ #X :=
  Finset.card_le_card_of_injOn RootedWalk.target (fun p hp ↦ (hP.1 p hp).2.2.2.1) hP.target_injOn

/-- Increasing the radius bound preserves $(r, X)$-path packings. -/
theorem IsPathPacking.mono_radius {r₁ r₂ : ℕ} {X : Set V} {v : V}
    {P : Finset (G.RootedWalk v)} (hP : G.IsPathPacking r₁ X v P) (hr : r₁ ≤ r₂) :
    G.IsPathPacking r₂ X v P :=
  ⟨fun p hp ↦ let ⟨hp1, hp2, hp3, hp4, hp5⟩ := hP.1 p hp; ⟨hp1, hp2, hp3.trans hr, hp4, hp5⟩,
    hP.2⟩

private lemma isPathPacking_sdiff_singleton_iff {r : ℕ} {X : Set V} {v : V}
    {P : Finset (G.RootedWalk v)} :
    G.IsPathPacking r (X \ {v}) v P ↔ G.IsPathPacking r X v P := by
  refine ⟨fun hP ↦ ⟨fun p hp ↦ ?_, hP.2⟩, fun hP ↦ ⟨fun p hp ↦ ?_, hP.2⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hP.1 p hp
    exact ⟨h1, h2, h3, h4.1, fun x hx hxv hxt hxX ↦ h5 x hx hxv hxt ⟨hxX, hxv⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hP.1 p hp
    exact ⟨h1, h2, h3, ⟨h4, hP.target_ne_root hp⟩, h5.mono Set.sdiff_subset⟩

/-- The *$(r, X)$-path packing number* $\mathrm{pp}^r_X(v)$ of `G` at `v`: the maximum size of
an $(r, X)$-path packing rooted at `v` (defaulting to `0` if unbounded). -/
noncomputable def pathPackingNumber (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V) : ℕ :=
  sSup {k : ℕ | ∃ P, G.IsPathPacking r X v P ∧ #P = k}

/-- Definitional expansion of `SimpleGraph.pathPackingNumber`. -/
theorem pathPackingNumber_def (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V) :
    G.pathPackingNumber r X v = sSup {k : ℕ | ∃ P, G.IsPathPacking r X v P ∧ #P = k} := rfl

private lemma bddAbove_pathPackingCard {r : ℕ} {X : Set V} (hX : X.Finite) (v : V) :
    BddAbove {k : ℕ | ∃ P, G.IsPathPacking r X v P ∧ #P = k} :=
  ⟨X.ncard, fun _ ⟨_, hP, hcard⟩ ↦ hcard ▸ hP.card_le_ncard hX⟩

/-- There exists an $(r, X)$-path packing at `v` achieving `G.pathPackingNumber r X v`. -/
theorem exists_isPathPacking_card_eq (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V) :
    ∃ P, G.IsPathPacking r X v P ∧ #P = G.pathPackingNumber r X v := by
  by_cases hbdd : BddAbove {k : ℕ | ∃ P, G.IsPathPacking r X v P ∧ #P = k}
  · exact Nat.sSup_mem (s := {k : ℕ | ∃ P, G.IsPathPacking r X v P ∧ #P = k})
      ⟨0, ∅, G.isPathPacking_empty r X v, Finset.card_empty⟩ hbdd
  · rw [pathPackingNumber_def, Nat.sSup_of_not_bddAbove hbdd]
    exact ⟨∅, G.isPathPacking_empty r X v, Finset.card_empty⟩

/-- Any $(r, X)$-path packing into a finite set `X` has size at most `G.pathPackingNumber r X v`. -/
theorem le_pathPackingNumber {r : ℕ} {X : Set V} (hX : X.Finite) {v : V}
    {P : Finset (G.RootedWalk v)} (hP : G.IsPathPacking r X v P) :
    #P ≤ G.pathPackingNumber r X v :=
  le_csSup (bddAbove_pathPackingCard hX v) ⟨P, hP, rfl⟩

/-- Upper bound on `G.pathPackingNumber r X v` from a uniform upper bound on all packings. -/
theorem pathPackingNumber_le_of_forall (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V) (b : ℕ)
    (h : ∀ P, G.IsPathPacking r X v P → #P ≤ b) : G.pathPackingNumber r X v ≤ b :=
  csSup_le ⟨0, ∅, G.isPathPacking_empty r X v, Finset.card_empty⟩ fun _ ⟨P, hP, hcard⟩ ↦
    hcard ▸ h P hP

/-- When `X` is finite, `G.pathPackingNumber r X v ≤ X.ncard`. -/
theorem pathPackingNumber_le_ncard (G : SimpleGraph V) (r : ℕ) {X : Set V} (hX : X.Finite)
    (v : V) : G.pathPackingNumber r X v ≤ X.ncard :=
  G.pathPackingNumber_le_of_forall r X v X.ncard fun _ hP ↦ hP.card_le_ncard hX

/-- At radius `r = 0`, the path-packing number is `0`. -/
@[simp]
theorem pathPackingNumber_zero (G : SimpleGraph V) (X : Set V) (v : V) :
    G.pathPackingNumber 0 X v = 0 := by
  refine Nat.eq_zero_of_le_zero (G.pathPackingNumber_le_of_forall 0 X v 0 fun P hP ↦ ?_)
  have hP0 : P = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ by
    have := (hP.1 p hp).2; omega
  simp [hP0]

/-- Into the empty target set `∅`, the path-packing number is `0`. -/
@[simp]
theorem pathPackingNumber_empty (G : SimpleGraph V) (r : ℕ) (v : V) :
    G.pathPackingNumber r ∅ v = 0 := by
  refine Nat.eq_zero_of_le_zero (G.pathPackingNumber_le_of_forall r ∅ v 0 fun P hP ↦ ?_)
  have hP0 : P = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ (hP.1 p hp).2.2.2.1
  simp [hP0]

/-- Monotonicity of `pathPackingNumber` in the radius parameter `r`. -/
theorem pathPackingNumber_mono_radius (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {X : Set V} (hX : X.Finite) (v : V) :
    G.pathPackingNumber r₁ X v ≤ G.pathPackingNumber r₂ X v := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isPathPacking_card_eq r₁ X v
  rw [← hcard]
  exact le_pathPackingNumber hX (hP.mono_radius hr)

/-- Removing the root `v` from `X` does not change `G.pathPackingNumber r X v`. -/
theorem pathPackingNumber_sdiff_singleton_self (G : SimpleGraph V) (r : ℕ) (X : Set V) (v : V) :
    G.pathPackingNumber r (X \ {v}) v = G.pathPackingNumber r X v := by
  simp only [pathPackingNumber_def, isPathPacking_sdiff_singleton_iff]

/-- Monotonicity of `pathPackingNumber` in the target set `X` (when the larger set is finite). -/
theorem pathPackingNumber_mono_set (G : SimpleGraph V) (r : ℕ) {X Y : Set V}
    (hY : Y.Finite) (hXY : X ⊆ Y) (v : V) :
    G.pathPackingNumber r X v ≤ G.pathPackingNumber r Y v := by
  classical
  rw [← G.pathPackingNumber_sdiff_singleton_self r X v,
    ← G.pathPackingNumber_sdiff_singleton_self r Y v]
  obtain ⟨P, hP, hcard⟩ := G.exists_isPathPacking_card_eq r (X \ {v}) v
  rw [← hcard]
  let Y' : Set V := Y \ {v}
  have hvY' : v ∉ Y' := fun h ↦ h.2 rfl
  have hex : ∀ p ∈ P, ∃ (z₀ : V) (hz₀ : z₀ ∈ p.walk.support), z₀ ∈ Y' ∧
      ∀ z ∈ (p.walk.takeUntil z₀ hz₀).support, z ≠ z₀ → z ∉ Y' :=
    fun p hp ↦ exists_first_mem_support_of_not_of_mem p.walk (· ∈ Y') hvY'
      (Set.sdiff_subset_sdiff_left hXY (hP.1 p hp).2.2.2.1)
  let trunc : P → G.RootedWalk v := fun p ↦
    let h := hex p.val p.property
    ⟨h.choose, p.val.walk.takeUntil h.choose h.choose_spec.1⟩
  have htrunc_supp : ∀ p : P, (trunc p).walk.support ⊆ p.val.walk.support := fun p ↦
    p.val.walk.support_takeUntil_subset_support (hex p.val p.property).choose_spec.1
  have htrunc_ne : ∀ p : P, (trunc p).target ≠ v :=
    fun p heq ↦ hvY' (heq ▸ (hex p.val p.property).choose_spec.2.1)
  have htrunc_inj : Function.Injective trunc := by
    intro p q heq
    by_contra hpq
    have hmem_p : (trunc p).target ∈ p.val.walk.support :=
      htrunc_supp p (trunc p).walk.end_mem_support
    have hmem_q : (trunc p).target ∈ q.val.walk.support := by
      have h := htrunc_supp q (trunc q).walk.end_mem_support; rw [← heq] at h; exact h
    exact htrunc_ne p (hP.2 p.property q.property (fun h ↦ hpq (Subtype.ext h)) _ hmem_p hmem_q)
  let Q : Finset (G.RootedWalk v) := P.attach.image trunc
  have hQ_card : #Q = #P := by
    rw [Finset.card_image_of_injective _ htrunc_inj, Finset.card_attach]
  have hQ_pack : G.IsPathPacking r Y' v Q := by
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpath, _, hlen, _, _⟩ := hP.1 p.val p.property
      have hspec := (hex p.val p.property).choose_spec
      refine ⟨hpath.takeUntil hspec.1, ?_, ?_, hspec.2.1, fun x hx _ hxt hxY' ↦
        hspec.2.2 x hx hxt hxY'⟩
      · by_contra hzero
        exact htrunc_ne p (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos hzero)).symm
      · have hsum : (trunc p).walk.length + (p.val.walk.dropUntil _ hspec.1).length =
            p.val.walk.length := by
          rw [← Walk.length_append, Walk.take_spec p.val.walk hspec.1]
        omega
    · intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
      obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
      obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
      exact hP.2 p₁.property p₂.property (fun h ↦ hne (congrArg trunc (Subtype.ext h)))
        x (htrunc_supp p₁ hx₁) (htrunc_supp p₂ hx₂)
  rw [← hQ_card]
  exact le_pathPackingNumber hY.sdiff hQ_pack

private lemma card_le_ncard_neighborSet_inter {X : Set V} {v : V}
    (hfin : (G.neighborSet v ∩ X).Finite) {P : Finset (G.RootedWalk v)}
    (hP : G.IsPathPacking 1 X v P) : #P ≤ (G.neighborSet v ∩ X).ncard := by
  have himg : RootedWalk.target '' (P : Set (G.RootedWalk v)) ⊆ G.neighborSet v ∩ X := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, h1, h2, ht, _⟩ := hP.1 p hp
    have hlen1 : p.walk.length = 1 := by omega
    have hadj : G.Adj (p.walk.getVert 0) (p.walk.getVert 1) :=
      p.walk.adj_getVert_succ (by omega : 0 < p.walk.length)
    rw [Walk.getVert_zero, ← hlen1, Walk.getVert_length] at hadj
    exact ⟨hadj, ht⟩
  calc #P = (P : Set (G.RootedWalk v)).ncard := (Set.ncard_coe_finset P).symm
    _ = (RootedWalk.target '' (P : Set (G.RootedWalk v))).ncard :=
        hP.target_injOn.ncard_image.symm
    _ ≤ (G.neighborSet v ∩ X).ncard := Set.ncard_le_ncard himg hfin

private lemma mem_support_cons_nil_iff {u w z : V} (h : G.Adj u w) :
    z ∈ (Walk.cons h Walk.nil).support ↔ z = u ∨ z = w := by
  simp [Walk.support_cons, Walk.support_nil]

private lemma isPathPacking_one_of_finset {X : Set V} {v : V} {S : Finset V}
    (hS : (S : Set V) ⊆ G.neighborSet v ∩ X) :
    ∃ P : Finset (G.RootedWalk v), G.IsPathPacking 1 X v P ∧ #P = #S := by
  classical
  let f : S → G.RootedWalk v := fun x ↦
    ⟨x.val, Walk.cons (hS (Finset.mem_coe.mpr x.property)).1 Walk.nil⟩
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (congrArg RootedWalk.target h)
  refine ⟨S.attach.image f, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
    have hx := hS (Finset.mem_coe.mpr x.property)
    refine ⟨Walk.IsPath.cons Walk.IsPath.nil (fun hm ↦ hx.1.ne (List.mem_singleton.mp hm)),
      le_rfl, le_rfl, hx.2, walk_avoids_cons_nil hx.1 X⟩
  · intro p hp q hq hpq z hzp hzq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hxy : x.val ≠ y.val := fun h ↦ hpq (congrArg f (Subtype.ext h))
    rcases (mem_support_cons_nil_iff (hS (Finset.mem_coe.mpr x.property)).1).mp hzp with h1 | h1 <;>
      rcases (mem_support_cons_nil_iff (hS (Finset.mem_coe.mpr y.property)).1).mp hzq with h2 | h2
    · exact h1
    · exact h1
    · exact h2
    · exact (hxy (h1.symm.trans h2)).elim
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]

/-- At radius `r = 1`, `G.pathPackingNumber 1 X v` equals `(G.neighborSet v ∩ X).ncard`. -/
theorem pathPackingNumber_one_eq_ncard (G : SimpleGraph V) (X : Set V) (v : V) :
    G.pathPackingNumber 1 X v = (G.neighborSet v ∩ X).ncard := by
  classical
  by_cases hfin : (G.neighborSet v ∩ X).Finite
  · apply le_antisymm
    · exact G.pathPackingNumber_le_of_forall 1 X v (G.neighborSet v ∩ X).ncard
        fun _ hP ↦ card_le_ncard_neighborSet_inter hfin hP
    · obtain ⟨P, hP, hcard⟩ := isPathPacking_one_of_finset (G := G)
        (S := hfin.toFinset) (by rw [hfin.coe_toFinset])
      have hbdd : BddAbove {k : ℕ | ∃ P, G.IsPathPacking 1 X v P ∧ #P = k} :=
        ⟨(G.neighborSet v ∩ X).ncard,
          fun _ ⟨_, hQ, hQcard⟩ ↦ hQcard ▸ card_le_ncard_neighborSet_inter hfin hQ⟩
      have hle : #P ≤ G.pathPackingNumber 1 X v := le_csSup hbdd ⟨P, hP, rfl⟩
      rwa [hcard, ← Set.ncard_coe_finset, hfin.coe_toFinset] at hle
  · have hinf : (G.neighborSet v ∩ X).Infinite := hfin
    rw [hinf.ncard, pathPackingNumber_def, Nat.sSup_of_not_bddAbove]
    rintro ⟨B, hB⟩
    obtain ⟨S, hSX, hScard⟩ := hinf.exists_subset_card_eq (B + 1)
    obtain ⟨P, hP, hPcard⟩ := isPathPacking_one_of_finset (G := G) hSX
    have := hB ⟨P, hP, hPcard.trans hScard⟩
    omega

/-- At radius `r = 1` and for a finite target set `X : Finset V`, `G.pathPackingNumber 1 X v`
equals `#(G.neighborFinset v ∩ X)`. -/
theorem pathPackingNumber_one_finset_eq [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.pathPackingNumber 1 (X : Set V) v = #(G.neighborFinset v ∩ X) := by
  rw [pathPackingNumber_one_eq_ncard, ← Set.ncard_coe_finset, Finset.coe_inter,
    coe_neighborFinset]

/-- For `1 ≤ r` and finite `X`, `(G.neighborSet v ∩ X).ncard ≤ G.pathPackingNumber r X v`. -/
theorem ncard_neighborSet_inter_le_pathPackingNumber (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r)
    {X : Set V} (hX : X.Finite) (v : V) :
    (G.neighborSet v ∩ X).ncard ≤ G.pathPackingNumber r X v := by
  rw [← G.pathPackingNumber_one_eq_ncard X v]
  exact G.pathPackingNumber_mono_radius hr hX v

/-- For `1 ≤ r` and `X : Finset V`, `#(G.neighborFinset v ∩ X) ≤ G.pathPackingNumber r X v`. -/
theorem card_neighborFinset_inter_le_pathPackingNumber [DecidableEq V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) (X : Finset V) (v : V) [Fintype (G.neighborSet v)] :
    #(G.neighborFinset v ∩ X) ≤ G.pathPackingNumber r (X : Set V) v := by
  rw [← pathPackingNumber_one_finset_eq]
  exact G.pathPackingNumber_mono_radius hr X.finite_toSet v

end PathPacking

end SimpleGraph
