module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Copy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented Paths, Oriented Cycles, Segments, Switches, and Anti-Directed Digraphs

Canonical Layer 3 API for oriented paths, oriented cycles, cyclic segments, switches, and
anti-directed digraphs (`Digraph V`), building on
`PaperLib.Combinatorics.Digraph.{Basic, Connectivity, Copy, RobustExpander}` and
`Mathlib.Combinatorics.SimpleGraph.{Hasse, CycleGraph}`.

## Main declarations

- `Digraph.orientedPath`, `Digraph.IsOrientedPath`, `Digraph.ContainsOrientedPathFromTo`,
  `Digraph.Copy.appendOrientedPath`, `Digraph.ContainsOrientedPathFromTo.append_induce`
- `Digraph.orientedCycle`, `Digraph.IsOrientedCycle`, `Digraph.IsDirectedCycleOrientation`,
  `Digraph.containsCopy_orientedCycle_all_true_iff_hasDirectedHamiltonCycle`,
  `Digraph.exists_nonSwitch_orientedCycle_of_odd`, `Digraph.exists_nonSwitch_of_odd`
- `Digraph.IsAntiDirected`, `Digraph.orientedCycleSegment`, `Digraph.IsDirectedDirs`,
  `Digraph.HasSwitch`, `Digraph.exists_directedSegment_or_forall_segment_hasSwitch`,
  `Digraph.card_highDegree_bipartite_ge`,
  `Digraph.containsCopy_orientedPath_of_isTournament_isTrans`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Oriented Paths and Containment -/

section OrientedPath

/-- The canonical oriented path on `Fin (k + 1)` determined by `dirs : Fin k → Bool`, orienting
`{i, i + 1}` as `i → i + 1` if `dirs i = true` and `i + 1 → i` if `dirs i = false`. -/
def orientedPath (k : ℕ) (dirs : Fin k → Bool) : Digraph (Fin (k + 1)) where
  Adj i j :=
    (∃ h : i.val < k, j.val = i.val + 1 ∧ dirs ⟨i.val, h⟩ = true) ∨
      (∃ h : j.val < k, i.val = j.val + 1 ∧ dirs ⟨j.val, h⟩ = false)

lemma orientedPath_def (k : ℕ) (dirs : Fin k → Bool) :
    orientedPath k dirs =
      ⟨fun i j ↦ (∃ h : i.val < k, j.val = i.val + 1 ∧ dirs ⟨i.val, h⟩ = true) ∨
        (∃ h : j.val < k, i.val = j.val + 1 ∧ dirs ⟨j.val, h⟩ = false)⟩ := rfl

@[simp, grind =] theorem orientedPath_adj (k : ℕ) (dirs : Fin k → Bool) (i j : Fin (k + 1)) :
    (orientedPath k dirs).Adj i j ↔
      (∃ h : i.val < k, j.val = i.val + 1 ∧ dirs ⟨i.val, h⟩ = true) ∨
        (∃ h : j.val < k, i.val = j.val + 1 ∧ dirs ⟨j.val, h⟩ = false) := .rfl

/-- Decidable adjacency instance for `Digraph.orientedPath`. -/
instance instDecidableRelOrientedPathAdj (k : ℕ) (dirs : Fin k → Bool) :
    DecidableRel (orientedPath k dirs).Adj := fun i j ↦ decidable_of_iff
  ((if h : i.val < k then j.val = i.val + 1 ∧ dirs ⟨i.val, h⟩ = true else False) ∨
    (if h : j.val < k then i.val = j.val + 1 ∧ dirs ⟨j.val, h⟩ = false else False))
  (by rw [orientedPath_adj]; by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj])

/-- The direction tuple of `orientedPath k dirs` is uniquely determined by its digraph. -/
theorem orientedPath_injective (k : ℕ) : Injective (orientedPath k) := by
  intro d₁ d₂ hEq; funext i
  suffices h : ∀ a b : Fin k → Bool, orientedPath k a = orientedPath k b →
      a i = true → b i = true by
    cases ha : d₁ i <;> cases hb : d₂ i
    exacts [rfl, absurd (h d₂ d₁ hEq.symm hb) (by simp [ha]),
      absurd (h d₁ d₂ hEq ha) (by simp [hb]), rfl]
  intro a b hab ha
  rcases (by rw [← hab, orientedPath_adj]; exact .inl ⟨i.isLt, by simp, ha⟩ :
      (orientedPath k b).Adj i.castSucc i.succ) with ⟨_, _, hd⟩ | ⟨_, hval, _⟩
  · exact hd
  · simp at hval; omega

@[simp] theorem orientedPath_inj {k : ℕ} {d₁ d₂ : Fin k → Bool} :
    orientedPath k d₁ = orientedPath k d₂ ↔ d₁ = d₂ := (orientedPath_injective k).eq_iff

@[simp] theorem orientedPath_reverse (k : ℕ) (dirs : Fin k → Bool) :
    (orientedPath k dirs).reverse = orientedPath k (fun i ↦ !dirs i) := by
  ext i j; simp only [reverse_adj, orientedPath_adj, Bool.not_eq_true', Bool.not_eq_false']
  exact or_comm

/-- Every canonical oriented path is loopless. -/
theorem orientedPath_isLoopless (k : ℕ) (dirs : Fin k → Bool) : (orientedPath k dirs).IsLoopless :=
  fun _ hi ↦ by rcases hi with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega

/-- Every canonical oriented path is an oriented (asymmetric) digraph. -/
theorem orientedPath_isOriented (k : ℕ) (dirs : Fin k → Bool) :
    (orientedPath k dirs).IsOriented := fun i j hij hji ↦ by
  rcases hij with ⟨hi, h1, hd1⟩ | ⟨hj, h1, hd1⟩ <;>
    rcases hji with ⟨hj', h2, hd2⟩ | ⟨hi', h2, hd2⟩ <;> try omega
  · rw [show (⟨i.val, hi⟩ : Fin k) = ⟨i.val, hi'⟩ from rfl] at hd1; simp [hd1] at hd2
  · rw [show (⟨j.val, hj⟩ : Fin k) = ⟨j.val, hj'⟩ from rfl] at hd1; simp [hd1] at hd2

private lemma orientedPath_reflTransGen_step {k : ℕ} {dirs : Fin k → Bool}
    {u v w : Fin (k + 1)} (huv : (orientedPath k dirs).Adj u v)
    (hvw : ReflTransGen (orientedPath k dirs).Adj v w) :
    w = v ∨ ∃ z, (orientedPath k dirs).Adj z w ∧
      ((v.val = u.val + 1 ∧ w.val = z.val + 1 ∧ v.val < w.val) ∨
       (u.val = v.val + 1 ∧ z.val = w.val + 1 ∧ w.val < v.val)) := by
  have hdir : v.val = u.val + 1 ∨ u.val = v.val + 1 := by
    rcases huv with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> [exact .inl h; exact .inr h]
  induction hvw with
  | refl => exact .inl rfl
  | tail _ hab ih =>
    have hab' := hab
    rcases ih with rfl | ⟨z, hza, ⟨hvu, hval, _⟩ | ⟨huv', hval, _⟩⟩ <;>
      rcases hab' with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · rcases hdir with hvu | huv'
      · exact .inr ⟨_, hab, .inl ⟨hvu, h1, by omega⟩⟩
      · exact (orientedPath_isOriented k dirs huv (by convert hab; exact Fin.ext (by omega))).elim
    · rcases hdir with hvu | huv'
      · exact (orientedPath_isOriented k dirs huv (by convert hab; exact Fin.ext (by omega))).elim
      · exact .inr ⟨_, hab, .inr ⟨huv', h1, by omega⟩⟩
    · exact .inr ⟨_, hab, .inl ⟨hvu, h1, by omega⟩⟩
    · exact (orientedPath_isOriented k dirs hza (by convert hab; exact Fin.ext (by omega))).elim
    · exact (orientedPath_isOriented k dirs hza (by convert hab; exact Fin.ext (by omega))).elim
    · exact .inr ⟨_, hab, .inr ⟨huv', h1, by omega⟩⟩

/-- Every canonical oriented path is acyclic. -/
theorem orientedPath_isAcyclic (k : ℕ) (dirs : Fin k → Bool) : (orientedPath k dirs).IsAcyclic := by
  intro v hv; obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp hv
  rcases orientedPath_reflTransGen_step hvw hwv with rfl | ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩
  · exact orientedPath_isLoopless k dirs v hvw
  all_goals rcases hvw with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- `orientedPath k dirs` is an orientation of `SimpleGraph.pathGraph (k + 1)`. -/
theorem orientedPath_isOrientationOf_pathGraph (k : ℕ) (dirs : Fin k → Bool) :
    (orientedPath k dirs).IsOrientationOf (SimpleGraph.pathGraph (k + 1)) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
  · ext i j; simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
    exact fun hij hji ↦ orientedPath_isOriented k dirs hij hji
  · ext i j; simp only [sup_adj, reverse_adj, orientedPath_adj, SimpleGraph.toDigraph_adj,
      SimpleGraph.pathGraph_adj]
    refine ⟨fun h ↦ by rcases h with (⟨_, h, _⟩ | ⟨_, h, _⟩) | (⟨_, h, _⟩ | ⟨_, h, _⟩) <;>
      tauto, ?_⟩
    rintro (h | h)
    · cases hd : dirs ⟨i.val, by omega⟩
      exacts [.inr (.inr ⟨by omega, h.symm, hd⟩), .inl (.inl ⟨by omega, h.symm, hd⟩)]
    · cases hd : dirs ⟨j.val, by omega⟩
      exacts [.inl (.inr ⟨by omega, h.symm, hd⟩), .inr (.inl ⟨by omega, h.symm, hd⟩)]

/-- Every orientation of `SimpleGraph.pathGraph (k + 1)` equals `orientedPath k dirs` for a unique
direction tuple `dirs : Fin k → Bool`. -/
theorem existsUnique_eq_orientedPath_of_isOrientationOf {k : ℕ} {P : Digraph (Fin (k + 1))}
    (hP : P.IsOrientationOf (SimpleGraph.pathGraph (k + 1))) :
    ∃! dirs : Fin k → Bool, P = orientedPath k dirs := by
  classical
  let dirs : Fin k → Bool := fun i ↦ decide (P.Adj i.castSucc i.succ)
  have hEq : P = orientedPath k dirs := by
    ext u v; simp only [orientedPath_adj]; constructor
    · intro huv; rcases SimpleGraph.pathGraph_adj.mp (hP.adj_of_adj huv) with h1 | h1
      · have hu : u.val < k := by omega
        exact .inl ⟨hu, h1.symm, decide_eq_true (by
          simpa [show (⟨u.val, hu⟩ : Fin k).castSucc = u from Fin.ext rfl,
            show (⟨u.val, hu⟩ : Fin k).succ = v from Fin.ext h1] using huv)⟩
      · have hv : v.val < k := by omega
        refine .inr ⟨hv, h1.symm, decide_eq_false fun hadj ↦ hP.isOriented huv (by
          simpa [show (⟨v.val, hv⟩ : Fin k).castSucc = v from Fin.ext rfl,
            show (⟨v.val, hv⟩ : Fin k).succ = u from Fin.ext h1] using hadj)⟩
    · rintro (⟨hu, h1, hd⟩ | ⟨hv, h1, hd⟩)
      · simpa [show (⟨u.val, hu⟩ : Fin k).castSucc = u from Fin.ext rfl,
          show (⟨u.val, hu⟩ : Fin k).succ = v from Fin.ext h1.symm] using of_decide_eq_true hd
      · have hnot : ¬ P.Adj v u := by
          simpa [show (⟨v.val, hv⟩ : Fin k).castSucc = v from Fin.ext rfl,
            show (⟨v.val, hv⟩ : Fin k).succ = u from Fin.ext h1.symm] using of_decide_eq_false hd
        exact (hP.adj_or_adj_of_adj
          (by rw [SimpleGraph.pathGraph_adj]; exact .inl h1.symm)).resolve_left hnot
  exact ⟨dirs, hEq, fun dirs' hdirs' ↦ (orientedPath_injective k) (hdirs'.symm.trans hEq)⟩

/-- Existence form of `existsUnique_eq_orientedPath_of_isOrientationOf`. -/
theorem exists_eq_orientedPath_of_isOrientationOf {k : ℕ} {P : Digraph (Fin (k + 1))}
    (hP : P.IsOrientationOf (SimpleGraph.pathGraph (k + 1))) :
    ∃ dirs : Fin k → Bool, P = orientedPath k dirs :=
  (existsUnique_eq_orientedPath_of_isOrientationOf hP).exists

/-- A finite digraph `P` on `U` is an **oriented path** if there exists `e : U ≃ Fin |U|` such
that `P.mapEquiv e` is an orientation of `SimpleGraph.pathGraph |U|`. -/
def IsOrientedPath {U : Type*} [Fintype U] (P : Digraph U) : Prop :=
  ∃ e : U ≃ Fin (Fintype.card U),
    (P.mapEquiv e).IsOrientationOf (SimpleGraph.pathGraph (Fintype.card U))

lemma isOrientedPath_def {U : Type*} [Fintype U] (P : Digraph U) :
    P.IsOrientedPath = ∃ e : U ≃ Fin (Fintype.card U),
      (P.mapEquiv e).IsOrientationOf (SimpleGraph.pathGraph (Fintype.card U)) := rfl

@[grind =] theorem isOrientedPath_iff {U : Type*} [Fintype U] {P : Digraph U} :
    P.IsOrientedPath ↔ ∃ e : U ≃ Fin (Fintype.card U),
      (P.mapEquiv e).IsOrientationOf (SimpleGraph.pathGraph (Fintype.card U)) := .rfl

private lemma pathGraph_mapEquiv_finCongr {m n : ℕ} (h : m = n) {D : Digraph (Fin m)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph m)) :
    (D.mapEquiv (finCongr h)).IsOrientationOf (SimpleGraph.pathGraph n) := by
  subst h; refine ⟨fun _ _ huv hvu ↦ hD.1 huv hvu, ?_⟩
  rw [toSimpleGraphInclusive_mapEquiv, ← hD.2]; ext i j; simp

/-- Every canonical oriented path `orientedPath k dirs` satisfies `IsOrientedPath`. -/
theorem isOrientedPath_orientedPath (k : ℕ) (dirs : Fin k → Bool) :
    (orientedPath k dirs).IsOrientedPath :=
  ⟨finCongr (Fintype.card_fin (k + 1)).symm,
    pathGraph_mapEquiv_finCongr (Fintype.card_fin (k + 1)).symm
      (orientedPath_isOrientationOf_pathGraph k dirs)⟩

/-- Every nonempty oriented path `P` on `U` is isomorphic to `orientedPath (|U| - 1) dirs`. -/
theorem IsOrientedPath.exists_iso_orientedPath {U : Type*} [Fintype U] {P : Digraph U}
    (hP : P.IsOrientedPath) (hne : 1 ≤ Fintype.card U) :
    ∃ dirs : Fin (Fintype.card U - 1) → Bool,
      Nonempty (P.Iso (orientedPath (Fintype.card U - 1) dirs)) := by
  obtain ⟨e, he⟩ := hP
  have hcard : Fintype.card U = Fintype.card U - 1 + 1 := (Nat.sub_add_cancel hne).symm
  obtain ⟨dirs, hdirs, _⟩ :=
    existsUnique_eq_orientedPath_of_isOrientationOf (pathGraph_mapEquiv_finCongr hcard he)
  exact ⟨dirs, ⟨hdirs ▸ P.isoMapEquiv (e.trans (finCongr hcard))⟩⟩

/-- Every oriented path is an oriented (asymmetric) digraph. -/
theorem IsOrientedPath.isOriented {U : Type*} [Fintype U] {P : Digraph U}
    (hP : P.IsOrientedPath) : P.IsOriented :=
  let ⟨e, he⟩ := hP
  fun u v huv hvu ↦ he.isOriented (u := e u) (v := e v) (by simpa using huv) (by simpa using hvu)

theorem IsOrientedPath.isLoopless {U : Type*} [Fintype U] {P : Digraph U}
    (hP : P.IsOrientedPath) : P.IsLoopless := hP.isOriented.isLoopless

theorem IsOrientedPath.isAcyclic {U : Type*} [Fintype U] {P : Digraph U}
    (hP : P.IsOrientedPath) : P.IsAcyclic := by
  by_cases h0 : Fintype.card U = 0
  · exact fun v ↦ (Fintype.card_eq_zero_iff.mp h0).elim v
  · obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (Nat.pos_of_ne_zero h0)
    exact φ.isAcyclic_iff.mpr (orientedPath_isAcyclic _ dirs)

private lemma isOrientedPath_of_iso {A B : Type*} [Fintype A] [Fintype B] {D : Digraph A}
    {E : Digraph B} (ψ : D.Iso E) (hD : D.IsOrientedPath) : E.IsOrientedPath := by
  obtain ⟨e, he⟩ := hD; have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr ψ.toEquiv
  refine ⟨ψ.symm.toEquiv.trans (e.trans (finCongr hcard)), ?_⟩
  rw [show E.mapEquiv (ψ.symm.toEquiv.trans (e.trans (finCongr hcard))) =
      (D.mapEquiv e).mapEquiv (finCongr hcard) from by ext i j; simp [RelIso.symm, ψ.map_rel_iff]]
  exact pathGraph_mapEquiv_finCongr hcard he

theorem Iso.isOrientedPath_iff {U W : Type*} [Fintype U] [Fintype W] {P : Digraph U}
    {Q : Digraph W} (φ : P.Iso Q) : P.IsOrientedPath ↔ Q.IsOrientedPath :=
  ⟨isOrientedPath_of_iso φ, isOrientedPath_of_iso φ.symm⟩

@[simp] theorem isOrientedPath_reverse_iff {U : Type*} [Fintype U] {P : Digraph U} :
    P.reverse.IsOrientedPath ↔ P.IsOrientedPath := by
  suffices h : ∀ {Q : Digraph U}, Q.IsOrientedPath → Q.reverse.IsOrientedPath from
    ⟨fun hr ↦ by simpa using h hr, h⟩
  intro Q ⟨e, he⟩; refine ⟨e, ?_⟩
  rw [show Q.reverse.mapEquiv e = (Q.mapEquiv e).reverse from by ext; simp]
  exact ⟨fun u v huv hvu ↦ he.1 hvu huv, by simp [he.2]⟩

/-- `D.ContainsOrientedPathFromTo dirs x y` holds when `D` contains a copy of `orientedPath k dirs`
starting at `x` and ending at `y`. -/
def ContainsOrientedPathFromTo {V : Type*} (D : Digraph V) {k : ℕ} (dirs : Fin k → Bool)
    (x y : V) : Prop :=
  ∃ f : (orientedPath k dirs).Copy D, f 0 = x ∧ f (Fin.last k) = y

lemma containsOrientedPathFromTo_def {V : Type*} (D : Digraph V) {k : ℕ} (dirs : Fin k → Bool)
    (x y : V) : D.ContainsOrientedPathFromTo dirs x y =
      ∃ f : (orientedPath k dirs).Copy D, f 0 = x ∧ f (Fin.last k) = y := rfl

@[grind =] theorem containsOrientedPathFromTo_iff {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool} {x y : V} : D.ContainsOrientedPathFromTo dirs x y ↔
      ∃ f : (orientedPath k dirs).Copy D, f 0 = x ∧ f (Fin.last k) = y := .rfl

theorem ContainsOrientedPathFromTo.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {k : ℕ}
    {dirs : Fin k → Bool} {x y : V} (h : D₁.ContainsOrientedPathFromTo dirs x y) :
    D₂.ContainsOrientedPathFromTo dirs x y :=
  let ⟨f, h0, hlast⟩ := h; ⟨(Copy.ofLE hle).comp f, h0, hlast⟩

theorem ContainsOrientedPathFromTo.containsCopy {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool} {x y : V} (h : D.ContainsOrientedPathFromTo dirs x y) :
    (orientedPath k dirs).ContainsCopy D := let ⟨f, _⟩ := h; ⟨f⟩

@[simp] theorem containsOrientedPathFromTo_reverse_iff {V : Type*} (D : Digraph V) {k : ℕ}
    (dirs : Fin k → Bool) (x y : V) :
    D.reverse.ContainsOrientedPathFromTo dirs x y ↔
      D.ContainsOrientedPathFromTo (fun i ↦ !dirs i) x y :=
  ⟨fun ⟨f, h0, hlast⟩ ↦ ⟨⟨⟨f, fun {i j} hij ↦
      f.map_adj (by rw [← orientedPath_reverse] at hij; exact hij)⟩, f.injective⟩, h0, hlast⟩,
   fun ⟨f, h0, hlast⟩ ↦ ⟨⟨⟨f, fun {i j} hij ↦
      f.map_adj (by rw [← orientedPath_reverse, reverse_adj]; exact hij)⟩, f.injective⟩, h0, hlast⟩⟩

/-- Reversing the vertex order of `orientedPath k dirs` swaps `x, y` and maps `dirs` to
`fun i ↦ !dirs i.rev`. -/
theorem containsOrientedPathFromTo_swap_iff {V : Type*} (D : Digraph V) {k : ℕ}
    (dirs : Fin k → Bool) (x y : V) :
    D.ContainsOrientedPathFromTo dirs x y ↔
      D.ContainsOrientedPathFromTo (fun i ↦ !dirs i.rev) y x := by
  suffices h : ∀ {d : Fin k → Bool} {a b : V}, D.ContainsOrientedPathFromTo d a b →
      D.ContainsOrientedPathFromTo (fun i ↦ !d i.rev) b a from
    ⟨h, fun h' ↦ by simpa [Fin.rev_rev, Bool.not_not] using h h'⟩
  intro d a b ⟨f, h0, hlast⟩
  refine ⟨⟨⟨fun i ↦ f i.rev, fun {i j} hij ↦ ?_⟩, f.injective.comp Fin.rev_injective⟩,
    by simpa [Fin.rev_zero] using hlast, by simpa [Fin.rev_last] using h0⟩
  apply f.map_adj; rw [orientedPath_adj] at hij ⊢
  rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
  · have hjv : j.rev.val < k := by rw [Fin.val_rev]; have := j.isLt; omega
    refine .inr ⟨hjv, by rw [Fin.val_rev, Fin.val_rev]; omega, ?_⟩
    rw [show (⟨j.rev.val, hjv⟩ : Fin k) = (⟨i.val, hi⟩ : Fin k).rev from by
      ext; simp [Fin.val_rev]; omega]; simpa using hd
  · have hiv : i.rev.val < k := by rw [Fin.val_rev]; have := i.isLt; omega
    refine .inl ⟨hiv, by rw [Fin.val_rev, Fin.val_rev]; omega, ?_⟩
    rw [show (⟨i.rev.val, hiv⟩ : Fin k) = (⟨j.val, hj⟩ : Fin k).rev from by
      ext; simp [Fin.val_rev]; omega]; simpa using hd

private lemma appendPathFun_of_le {V : Type*} {k₁ k₂ : ℕ} (f₁ : Fin (k₁ + 1) → V)
    (f₂ : Fin (k₂ + 1) → V) {t : Fin (k₁ + k₂ + 1)} (ht : t.val ≤ k₁) :
    (if h : t.val ≤ k₁ then f₁ ⟨t.val, Nat.lt_succ_of_le h⟩ else f₂ ⟨t.val - k₁, by omega⟩) =
      f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := by split_ifs; rfl

private lemma appendPathFun_of_ge {V : Type*} {k₁ k₂ : ℕ} (f₁ : Fin (k₁ + 1) → V)
    (f₂ : Fin (k₂ + 1) → V) (hjoin : f₁ (Fin.last k₁) = f₂ 0) {t : Fin (k₁ + k₂ + 1)}
    (ht : k₁ ≤ t.val) :
    (if h : t.val ≤ k₁ then f₁ ⟨t.val, Nat.lt_succ_of_le h⟩ else f₂ ⟨t.val - k₁, by omega⟩) =
      f₂ ⟨t.val - k₁, by omega⟩ := by
  split_ifs with hle
  · rw [show (⟨t.val, Nat.lt_succ_of_le hle⟩ : Fin (k₁ + 1)) = Fin.last k₁ from by ext; simp; omega,
      show (⟨t.val - k₁, by omega⟩ : Fin (k₂ + 1)) = 0 from by ext; simp; omega, hjoin]
  · rfl

/-- Concatenation of two oriented path copies sharing only the junction vertex
`f₁ (Fin.last k₁) = f₂ 0`. -/
def Copy.appendOrientedPath {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ} {dirs₁ : Fin k₁ → Bool}
    {dirs₂ : Fin k₂ → Bool} (f₁ : (orientedPath k₁ dirs₁).Copy D)
    (f₂ : (orientedPath k₂ dirs₂).Copy D) (hjoin : f₁ (Fin.last k₁) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last k₁ ∧ j = 0) :
    (orientedPath (k₁ + k₂) (Fin.append dirs₁ dirs₂)).Copy D where
  toHom :=
    ⟨fun t ↦ if ht : t.val ≤ k₁ then f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩
      else f₂ ⟨t.val - k₁, by omega⟩,
    fun {i j} hij ↦ by
      have hge : ∀ {m : ℕ} (hm : m < k₁ + k₂) (hge : k₁ ≤ m),
          Fin.append dirs₁ dirs₂ ⟨m, hm⟩ = dirs₂ ⟨m - k₁, by omega⟩ := fun {m} hm _ ↦ by
        rw [show (⟨m, hm⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ ⟨m - k₁, by omega⟩ from by
          ext; simp only [Fin.val_natAdd]; omega, Fin.append_right]
      rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
      · by_cases hik : i.val < k₁
        · rw [appendPathFun_of_le f₁ f₂ (by omega), appendPathFun_of_le f₁ f₂ (by omega)]
          exact f₁.map_adj (.inl ⟨hik, h1, Fin.append_left dirs₁ dirs₂ ⟨_, hik⟩ ▸ hd⟩)
        · rw [appendPathFun_of_ge f₁ f₂ hjoin (by omega),
            appendPathFun_of_ge f₁ f₂ hjoin (by omega)]
          exact f₂.map_adj (.inl ⟨by dsimp; omega, by dsimp; omega, hge hi (by omega) ▸ hd⟩)
      · by_cases hjk : j.val < k₁
        · rw [appendPathFun_of_le f₁ f₂ (by omega), appendPathFun_of_le f₁ f₂ (by omega)]
          exact f₁.map_adj (.inr ⟨hjk, h1, Fin.append_left dirs₁ dirs₂ ⟨_, hjk⟩ ▸ hd⟩)
        · rw [appendPathFun_of_ge f₁ f₂ hjoin (by omega),
            appendPathFun_of_ge f₁ f₂ hjoin (by omega)]
          exact f₂.map_adj (.inr ⟨by dsimp; omega, by dsimp; omega, hge hj (by omega) ▸ hd⟩)⟩
  injective' := fun {a b} hab ↦ by
    change (if ht : a.val ≤ k₁ then _ else _) = (if ht : b.val ≤ k₁ then _ else _) at hab
    by_cases ha : a.val ≤ k₁ <;> by_cases hb : b.val ≤ k₁
    · rw [appendPathFun_of_le f₁ f₂ ha, appendPathFun_of_le f₁ f₂ hb] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (f₁.injective hab))
    · rw [appendPathFun_of_le f₁ f₂ ha, appendPathFun_of_ge f₁ f₂ hjoin (by omega)] at hab
      have := congrArg Fin.val (hdisj _ _ hab).2; simp only [Fin.val_zero] at this; omega
    · rw [appendPathFun_of_ge f₁ f₂ hjoin (by omega), appendPathFun_of_le f₁ f₂ hb] at hab
      have := congrArg Fin.val (hdisj _ _ hab.symm).2; simp only [Fin.val_zero] at this; omega
    · rw [appendPathFun_of_ge f₁ f₂ hjoin (by omega),
        appendPathFun_of_ge f₁ f₂ hjoin (by omega)] at hab
      have := congrArg Fin.val (f₂.injective hab); simp only at this; exact Fin.ext (by omega)

@[simp] theorem Copy.appendOrientedPath_zero {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    {dirs₁ : Fin k₁ → Bool} {dirs₂ : Fin k₂ → Bool} (f₁ : (orientedPath k₁ dirs₁).Copy D)
    (f₂ : (orientedPath k₂ dirs₂).Copy D) (hjoin : f₁ (Fin.last k₁) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last k₁ ∧ j = 0) :
    Copy.appendOrientedPath f₁ f₂ hjoin hdisj 0 = f₁ 0 :=
  appendPathFun_of_le f₁ f₂ (t := 0) (Nat.zero_le k₁)

@[simp] theorem Copy.appendOrientedPath_last {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    {dirs₁ : Fin k₁ → Bool} {dirs₂ : Fin k₂ → Bool} (f₁ : (orientedPath k₁ dirs₁).Copy D)
    (f₂ : (orientedPath k₂ dirs₂).Copy D) (hjoin : f₁ (Fin.last k₁) = f₂ 0)
    (hdisj : ∀ i j, f₁ i = f₂ j → i = Fin.last k₁ ∧ j = 0) :
    Copy.appendOrientedPath f₁ f₂ hjoin hdisj (Fin.last (k₁ + k₂)) = f₂ (Fin.last k₂) :=
  (appendPathFun_of_ge f₁ f₂ hjoin (by simp)).trans (by congr 1; ext; simp)

/-- Concatenation of two endpoint-pinned oriented paths lying in induced subdigraphs `S₁, S₂`
whose only common vertex is the junction `y`. -/
theorem ContainsOrientedPathFromTo.append_induce {V : Type*} {D : Digraph V} {S₁ S₂ : Set V}
    {k₁ k₂ : ℕ} {dirs₁ : Fin k₁ → Bool} {dirs₂ : Fin k₂ → Bool} {x y z : V}
    (hx : x ∈ S₁) (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂) (hz : z ∈ S₂)
    (hinter : ∀ v ∈ S₁, v ∈ S₂ → v = y)
    (h₁ : (D.induce S₁).ContainsOrientedPathFromTo dirs₁ ⟨x, hx⟩ ⟨y, hy₁⟩)
    (h₂ : (D.induce S₂).ContainsOrientedPathFromTo dirs₂ ⟨y, hy₂⟩ ⟨z, hz⟩) :
    D.ContainsOrientedPathFromTo (Fin.append dirs₁ dirs₂) x z := by
  obtain ⟨f₁, hf₁0, hf₁last⟩ := h₁; obtain ⟨f₂, hf₂0, hf₂last⟩ := h₂
  let g₁ : (orientedPath k₁ dirs₁).Copy D := (Copy.induce D S₁).comp f₁
  let g₂ : (orientedPath k₂ dirs₂).Copy D := (Copy.induce D S₂).comp f₂
  have hdisj : ∀ i j, g₁ i = g₂ j → i = Fin.last k₁ ∧ j = 0 := fun i j hij ↦
    have hv : g₁ i = y := hinter (g₁ i) (f₁ i).property (hij ▸ (f₂ j).property)
    ⟨f₁.injective (Subtype.ext (hv.trans (congrArg Subtype.val hf₁last).symm)),
      f₂.injective (Subtype.ext ((hij.symm.trans hv).trans (congrArg Subtype.val hf₂0).symm))⟩
  exact ⟨Copy.appendOrientedPath g₁ g₂ (by simp [g₁, g₂, hf₁last, hf₂0]) hdisj,
    by simp [g₁, hf₁0], by simp [g₂, hf₂last]⟩

end OrientedPath

/-! ### Section 2: Oriented Cycles, Directed Cycles, and Odd-Cycle Non-Switches -/

section OrientedCycle

/-- The canonical oriented cycle on `ZMod n` determined by `dirs : ZMod n → Bool`, orienting
`{i, i + 1}` as `i → i + 1` if `dirs i = true` and `i + 1 → i` if `dirs i = false`. -/
def orientedCycle (n : ℕ) (dirs : ZMod n → Bool) : Digraph (ZMod n) where
  Adj i j := (j = i + 1 ∧ dirs i = true) ∨ (i = j + 1 ∧ dirs j = false)

lemma orientedCycle_def (n : ℕ) (dirs : ZMod n → Bool) :
    orientedCycle n dirs =
      ⟨fun i j ↦ (j = i + 1 ∧ dirs i = true) ∨ (i = j + 1 ∧ dirs j = false)⟩ := rfl

@[simp, grind =] theorem orientedCycle_adj (n : ℕ) (dirs : ZMod n → Bool) (i j : ZMod n) :
    (orientedCycle n dirs).Adj i j ↔
      (j = i + 1 ∧ dirs i = true) ∨ (i = j + 1 ∧ dirs j = false) := .rfl

/-- Decidable adjacency instance for `Digraph.orientedCycle`. -/
instance instDecidableRelOrientedCycleAdj (n : ℕ) (dirs : ZMod n → Bool) :
    DecidableRel (orientedCycle n dirs).Adj := fun i j ↦ by rw [orientedCycle_adj]; infer_instance

private lemma zmod_add_ne_self {n m : ℕ} (hm0 : 0 < m) (hmn : m < n) (i : ZMod n) :
    i + (m : ZMod n) ≠ i := fun h ↦ by
  have hm : (m : ZMod n) = 0 := add_left_cancel (a := i) (b := m) (c := 0) (by simpa using h)
  have := Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m n).mp hm); omega

@[simp] theorem orientedCycle_reverse (n : ℕ) (dirs : ZMod n → Bool) :
    (orientedCycle n dirs).reverse = orientedCycle n (fun i ↦ !dirs i) := by
  ext i j; simp only [reverse_adj, orientedCycle_adj, Bool.not_eq_true', Bool.not_eq_false']
  exact or_comm

/-- For `2 ≤ n`, every canonical oriented cycle is loopless. -/
theorem orientedCycle_isLoopless {n : ℕ} (hn : 2 ≤ n) (dirs : ZMod n → Bool) :
    (orientedCycle n dirs).IsLoopless := fun i hi ↦ by
  rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact zmod_add_ne_self Nat.one_pos hn i (by simpa using h.symm)

/-- For `3 ≤ n`, every canonical oriented cycle is an oriented (asymmetric) digraph. -/
theorem orientedCycle_isOriented {n : ℕ} (hn : 3 ≤ n) (dirs : ZMod n → Bool) :
    (orientedCycle n dirs).IsOriented := fun i j hij hji ↦ by
  rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hji with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact zmod_add_ne_self (by decide) hn i (by
      rw [Nat.cast_ofNat, show (2 : ZMod n) = 1 + 1 by ring, ← add_assoc, ← h2])
  · simp_all
  · simp_all
  · exact zmod_add_ne_self (by decide) hn j (by
      rw [Nat.cast_ofNat, show (2 : ZMod n) = 1 + 1 by ring, ← add_assoc, ← h2])

/-- For `3 ≤ n`, the direction tuple of `orientedCycle n dirs` is uniquely determined. -/
theorem orientedCycle_injective {n : ℕ} (hn : 3 ≤ n) : Injective (orientedCycle n) := by
  intro d₁ d₂ hEq; funext i
  suffices h : ∀ a b : ZMod n → Bool, orientedCycle n a = orientedCycle n b →
      a i = true → b i = true by
    cases ha : d₁ i <;> cases hb : d₂ i
    exacts [rfl, absurd (h d₂ d₁ hEq.symm hb) (by simp [ha]),
      absurd (h d₁ d₂ hEq ha) (by simp [hb]), rfl]
  intro a b hab ha
  rcases (by rw [← hab, orientedCycle_adj]; exact .inl ⟨rfl, ha⟩ :
      (orientedCycle n b).Adj i (i + 1)) with ⟨_, hd⟩ | ⟨h, _⟩
  · exact hd
  · exact (zmod_add_ne_self (by decide) hn i (by
      rw [Nat.cast_ofNat, show (2 : ZMod n) = 1 + 1 by ring, ← add_assoc, ← h])).elim

@[simp] theorem orientedCycle_inj {n : ℕ} (hn : 3 ≤ n) {d₁ d₂ : ZMod n → Bool} :
    orientedCycle n d₁ = orientedCycle n d₂ ↔ d₁ = d₂ := (orientedCycle_injective hn).eq_iff

private lemma cycleGraph_adj_iff_add_one {k : ℕ} (i j : Fin (k + 3)) :
    (SimpleGraph.cycleGraph (k + 3)).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  have h1 : ∀ a b : Fin (k + 3), a - b = 1 ↔ a = b + 1 := fun a b ↦ by
    rw [sub_eq_iff_eq_add, add_comm 1 b]
  rw [SimpleGraph.cycleGraph_adj, h1, h1, or_comm]

/-- For `3 ≤ n`, transporting `orientedCycle n dirs` along `(ZMod.finEquiv n).symm` is an
orientation of `SimpleGraph.cycleGraph n`. -/
theorem orientedCycle_isOrientationOf_cycleGraph {n : ℕ} (hn : 3 ≤ n) (dirs : ZMod n → Bool) :
    ((orientedCycle n dirs).mapEquiv (@ZMod.finEquiv n ⟨by omega⟩).symm.toEquiv).IsOrientationOf
      (SimpleGraph.cycleGraph n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
  · ext i j; simp only [inf_adj, reverse_adj, mapEquiv_adj, bot_adj, iff_false, not_and]
    exact fun hij hji ↦ orientedCycle_isOriented hn dirs hij hji
  · ext i j; simp only [sup_adj, reverse_adj, mapEquiv_adj, orientedCycle_adj,
      SimpleGraph.toDigraph_adj]; rw [cycleGraph_adj_iff_add_one]
    have h1 : ∀ a b : Fin (k + 3), (@ZMod.finEquiv (k + 3) ⟨by omega⟩).symm.symm a =
        (@ZMod.finEquiv (k + 3) ⟨by omega⟩).symm.symm b + 1 ↔ a = b + 1 := fun _ _ ↦ .rfl
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      exacts [.inl ((h1 j i).mp h), .inr ((h1 i j).mp h),
        .inr ((h1 i j).mp h), .inl ((h1 j i).mp h)]
    · rintro (rfl | rfl)
      · cases hd : dirs ((@ZMod.finEquiv (k + 3) ⟨by omega⟩).symm.symm i)
        exacts [.inr (.inr ⟨(h1 (i + 1) i).mpr rfl, hd⟩), .inl (.inl ⟨(h1 (i + 1) i).mpr rfl, hd⟩)]
      · cases hd : dirs ((@ZMod.finEquiv (k + 3) ⟨by omega⟩).symm.symm j)
        exacts [.inl (.inr ⟨(h1 (j + 1) j).mpr rfl, hd⟩), .inr (.inl ⟨(h1 (j + 1) j).mpr rfl, hd⟩)]

/-- For `3 ≤ n`, every `C : Digraph (ZMod n)` whose transport along `(ZMod.finEquiv n).symm` is an
orientation of `SimpleGraph.cycleGraph n` equals `orientedCycle n dirs` for a unique `dirs`. -/
theorem existsUnique_eq_orientedCycle_of_isOrientationOf {n : ℕ} (hn : 3 ≤ n)
    {C : Digraph (ZMod n)}
    (hC : (C.mapEquiv (@ZMod.finEquiv n ⟨by omega⟩).symm.toEquiv).IsOrientationOf
      (SimpleGraph.cycleGraph n)) :
    ∃! dirs : ZMod n → Bool, C = orientedCycle n dirs := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let e := (@ZMod.finEquiv (k + 3) ⟨by omega⟩).symm.toEquiv
  let dirs : ZMod (k + 3) → Bool := fun i ↦ decide (C.Adj i (i + 1))
  have hEq : C = orientedCycle (k + 3) dirs := by
    ext i j; simp only [orientedCycle_adj]
    have hadjC : ∀ a b, (C.mapEquiv e).Adj (e a) (e b) ↔ C.Adj a b := fun a b ↦ by simp
    have hG : ∀ a b : ZMod (k + 3),
        (SimpleGraph.cycleGraph (k + 3)).Adj (e a) (e b) ↔ b = a + 1 ∨ a = b + 1 := fun a b ↦ by
      rw [cycleGraph_adj_iff_add_one]; rfl
    constructor
    · intro hij; rcases (hG i j).mp (hC.adj_of_adj ((hadjC i j).mpr hij)) with rfl | heq
      · exact .inl ⟨rfl, decide_eq_true hij⟩
      · exact .inr ⟨heq, decide_eq_false fun hji ↦
          hC.isOriented ((hadjC _ j).mpr (heq ▸ hij)) ((hadjC j _).mpr (heq ▸ hji))⟩
    · rintro (⟨rfl, hd⟩ | ⟨rfl, hd⟩)
      · exact of_decide_eq_true hd
      · rcases hC.adj_or_adj_of_adj ((hG j (j + 1)).mpr (.inl rfl)) with h1 | h2
        · exact (of_decide_eq_false hd ((hadjC j (j + 1)).mp h1)).elim
        · exact (hadjC (j + 1) j).mp h2
  exact ⟨dirs, hEq, fun dirs' hdirs' ↦ (orientedCycle_injective hn) (hdirs'.symm.trans hEq)⟩

/-- A finite digraph `C` on `U` is an **oriented cycle** if `3 ≤ |U|` and there exists
`e : U ≃ Fin |U|` such that `C.mapEquiv e` is an orientation of `SimpleGraph.cycleGraph |U|`. -/
def IsOrientedCycle {U : Type*} [Fintype U] (C : Digraph U) : Prop :=
  3 ≤ Fintype.card U ∧
    ∃ e : U ≃ Fin (Fintype.card U),
      (C.mapEquiv e).IsOrientationOf (SimpleGraph.cycleGraph (Fintype.card U))

lemma isOrientedCycle_def {U : Type*} [Fintype U] (C : Digraph U) :
    C.IsOrientedCycle = (3 ≤ Fintype.card U ∧ ∃ e : U ≃ Fin (Fintype.card U),
      (C.mapEquiv e).IsOrientationOf (SimpleGraph.cycleGraph (Fintype.card U))) := rfl

@[grind =] theorem isOrientedCycle_iff {U : Type*} [Fintype U] {C : Digraph U} :
    C.IsOrientedCycle ↔ 3 ≤ Fintype.card U ∧ ∃ e : U ≃ Fin (Fintype.card U),
      (C.mapEquiv e).IsOrientationOf (SimpleGraph.cycleGraph (Fintype.card U)) := .rfl

private lemma cycleGraph_mapEquiv_finCongr {m n : ℕ} (h : m = n) {D : Digraph (Fin m)}
    (hD : D.IsOrientationOf (SimpleGraph.cycleGraph m)) :
    (D.mapEquiv (finCongr h)).IsOrientationOf (SimpleGraph.cycleGraph n) := by
  subst h; refine ⟨fun _ _ huv hvu ↦ hD.1 huv hvu, ?_⟩
  rw [toSimpleGraphInclusive_mapEquiv, ← hD.2]; ext i j; simp

theorem isOrientedCycle_iff_exists_zmod_equiv {U : Type*} [Fintype U] {C : Digraph U} :
    C.IsOrientedCycle ↔
      ∃ h3 : 3 ≤ Fintype.card U, ∃ e : U ≃ ZMod (Fintype.card U),
        (C.mapEquiv (e.trans (@ZMod.finEquiv (Fintype.card U) ⟨by omega⟩).symm.toEquiv)
          ).IsOrientationOf (SimpleGraph.cycleGraph (Fintype.card U)) :=
  ⟨fun ⟨h3, e, he⟩ ↦ ⟨h3, e.trans (@ZMod.finEquiv (Fintype.card U) ⟨by omega⟩).toEquiv, by
      rwa [show (e.trans (@ZMod.finEquiv (Fintype.card U) ⟨by omega⟩).toEquiv).trans
        (@ZMod.finEquiv (Fintype.card U) ⟨by omega⟩).symm.toEquiv = e from by ext u; simp]⟩,
   fun ⟨h3, e, he⟩ ↦ ⟨h3, e.trans (@ZMod.finEquiv (Fintype.card U) ⟨by omega⟩).symm.toEquiv, he⟩⟩

/-- Every canonical oriented cycle `orientedCycle n dirs` with `3 ≤ n` satisfies
`IsOrientedCycle`. -/
theorem isOrientedCycle_orientedCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) (dirs : ZMod n → Bool) :
    (orientedCycle n dirs).IsOrientedCycle :=
  ⟨by simpa using hn, (ZMod.finEquiv n).symm.toEquiv.trans (finCongr (ZMod.card n).symm),
    cycleGraph_mapEquiv_finCongr (ZMod.card n).symm
      (orientedCycle_isOrientationOf_cycleGraph hn dirs)⟩

/-- Every oriented cycle `C` on `U` is isomorphic to `orientedCycle (Fintype.card U) dirs`. -/
theorem IsOrientedCycle.exists_iso_orientedCycle {U : Type*} [Fintype U] {C : Digraph U}
    (hC : C.IsOrientedCycle) :
    ∃ dirs : ZMod (Fintype.card U) → Bool,
      Nonempty (C.Iso (orientedCycle (Fintype.card U) dirs)) := by
  obtain ⟨h3, e, he⟩ := isOrientedCycle_iff_exists_zmod_equiv.mp hC
  rw [mapEquiv_trans] at he
  obtain ⟨dirs, hdirs, _⟩ := existsUnique_eq_orientedCycle_of_isOrientationOf h3 he
  exact ⟨dirs, ⟨hdirs ▸ C.isoMapEquiv e⟩⟩

theorem IsOrientedCycle.three_le_card {U : Type*} [Fintype U] {C : Digraph U}
    (hC : C.IsOrientedCycle) : 3 ≤ Fintype.card U := hC.1

theorem IsOrientedCycle.isOriented {U : Type*} [Fintype U] {C : Digraph U}
    (hC : C.IsOrientedCycle) : C.IsOriented :=
  let ⟨dirs, ⟨φ⟩⟩ := hC.exists_iso_orientedCycle
  φ.isOriented_iff.mpr (orientedCycle_isOriented hC.three_le_card dirs)

theorem IsOrientedCycle.isLoopless {U : Type*} [Fintype U] {C : Digraph U}
    (hC : C.IsOrientedCycle) : C.IsLoopless := hC.isOriented.isLoopless

private lemma isOrientedCycle_of_iso {A B : Type*} [Fintype A] [Fintype B] {D : Digraph A}
    {E : Digraph B} (ψ : D.Iso E) (hD : D.IsOrientedCycle) : E.IsOrientedCycle := by
  obtain ⟨h3, e, he⟩ := hD
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr ψ.toEquiv
  refine ⟨hcard ▸ h3, ψ.symm.toEquiv.trans (e.trans (finCongr hcard)), ?_⟩
  rw [show E.mapEquiv (ψ.symm.toEquiv.trans (e.trans (finCongr hcard))) =
      (D.mapEquiv e).mapEquiv (finCongr hcard) from by ext i j; simp [RelIso.symm, ψ.map_rel_iff]]
  exact cycleGraph_mapEquiv_finCongr hcard he

theorem Iso.isOrientedCycle_iff {U W : Type*} [Fintype U] [Fintype W] {C₁ : Digraph U}
    {C₂ : Digraph W} (φ : C₁.Iso C₂) : C₁.IsOrientedCycle ↔ C₂.IsOrientedCycle :=
  ⟨isOrientedCycle_of_iso φ, isOrientedCycle_of_iso φ.symm⟩

@[simp] theorem isOrientedCycle_reverse_iff {U : Type*} [Fintype U] {C : Digraph U} :
    C.reverse.IsOrientedCycle ↔ C.IsOrientedCycle := by
  suffices h : ∀ {D : Digraph U}, D.IsOrientedCycle → D.reverse.IsOrientedCycle from
    ⟨fun hr ↦ by simpa using h hr, h⟩
  intro D ⟨h3, e, he⟩; refine ⟨h3, e, ?_⟩
  rw [show D.reverse.mapEquiv e = (D.mapEquiv e).reverse from by ext; simp]
  exact ⟨fun u v huv hvu ↦ he.1 hvu huv, by simp [he.2]⟩

/-- An orientation `dirs : ZMod n → Bool` of the `n`-cycle is a **directed cycle orientation**
if all edges point forward or all edges point backward. -/
def IsDirectedCycleOrientation (n : ℕ) (dirs : ZMod n → Bool) : Prop :=
  (∀ i, dirs i = true) ∨ (∀ i, dirs i = false)

lemma isDirectedCycleOrientation_def (n : ℕ) (dirs : ZMod n → Bool) :
    IsDirectedCycleOrientation n dirs = ((∀ i, dirs i = true) ∨ (∀ i, dirs i = false)) := rfl

@[grind =] theorem isDirectedCycleOrientation_iff {n : ℕ} {dirs : ZMod n → Bool} :
    IsDirectedCycleOrientation n dirs ↔ (∀ i, dirs i = true) ∨ (∀ i, dirs i = false) := .rfl

/-- Containing a copy of `orientedCycle n (fun _ ↦ true)` inside `D` on `V` with `|V| = n` is
equivalent to `D.HasDirectedHamiltonCycle`. -/
theorem containsCopy_orientedCycle_all_true_iff_hasDirectedHamiltonCycle {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (D : Digraph V) :
    (orientedCycle n (fun _ ↦ true)).ContainsCopy D ↔ D.HasDirectedHamiltonCycle := by
  subst hcard; rw [hasDirectedHamiltonCycle_iff]
  cases hc : Fintype.card V with
  | zero =>
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
    exact ⟨fun ⟨f⟩ ↦ hempty.elim (f 0), fun ⟨ψ, _⟩ ↦ hempty.elim (ψ 0)⟩
  | succ m =>
    constructor
    · rintro ⟨f⟩
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, (ZMod.card (m + 1)).trans hc.symm⟩),
        fun t ↦ by simpa using f.map_adj (by simp : (orientedCycle (m + 1) _).Adj t (t + 1))⟩
    · rintro ⟨ψ, hψ⟩; refine ⟨⟨⟨ψ, fun {i j} hij ↦ ?_⟩, ψ.injective⟩⟩
      simp only [orientedCycle_adj, Bool.true_eq_false, and_false, or_false] at hij
      rcases hij with ⟨rfl, _⟩; exact hψ i

/-- Containing a copy of `orientedCycle n (fun _ ↦ false)` inside `D` on `V` with `|V| = n` is
equivalent to `D.HasDirectedHamiltonCycle`. -/
theorem containsCopy_orientedCycle_all_false_iff_hasDirectedHamiltonCycle {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (D : Digraph V) :
    (orientedCycle n (fun _ ↦ false)).ContainsCopy D ↔ D.HasDirectedHamiltonCycle := by
  rw [← containsCopy_orientedCycle_all_true_iff_hasDirectedHamiltonCycle hcard D]
  have hIso : (orientedCycle n (fun _ ↦ true)).Iso (orientedCycle n (fun _ ↦ false)) :=
    { toEquiv := Equiv.neg (ZMod n)
      map_rel_iff' := fun {i j} ↦ by
        simp only [orientedCycle_adj, Equiv.neg_apply, Bool.true_eq_false, and_false, or_false,
          Bool.false_eq_true, false_or, and_true]
        exact ⟨fun h ↦ by calc j = -(-j) := (neg_neg j).symm
          _ = -(-i - 1) := by rw [show -j = -i - 1 by rw [h]; ring]
          _ = i + 1 := by ring, fun h ↦ by rw [h]; ring⟩ }
  exact hIso.containsCopy_iff_left.symm

/-- In `orientedCycle n dirs`, any vertex `i` with `dirs (i - 1) = dirs i` has outdegree `1` and
indegree `1`. -/
theorem orientedCycle_outDegree_eq_one_and_inDegree_eq_one_of_eq {n : ℕ} [NeZero n]
    (dirs : ZMod n → Bool) {i : ZMod n} (h : dirs (i - 1) = dirs i) :
    (orientedCycle n dirs).outDegree i = 1 ∧ (orientedCycle n dirs).inDegree i = 1 := by
  classical
  have hsub : ∀ {a b : ZMod n}, a = b + 1 ↔ b = a - 1 := fun {a b} ↦
    ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [h]; ring⟩
  cases hd : dirs i <;> rw [hd] at h
  · have hout : (orientedCycle n dirs).outNeighborSet i = {i - 1} := by
      ext j; simp only [mem_outNeighborSet_iff, orientedCycle_adj, Set.mem_singleton_iff]
      exact ⟨fun h0 ↦ h0.elim (fun ⟨_, hj⟩ ↦ by simp [hd] at hj) (fun ⟨hi, _⟩ ↦ hsub.mp hi),
        (· ▸ .inr ⟨by ring, h⟩)⟩
    have hin : (orientedCycle n dirs).inNeighborSet i = {i + 1} := by
      ext j; simp only [mem_inNeighborSet_iff, orientedCycle_adj, Set.mem_singleton_iff]
      exact ⟨fun h0 ↦ h0.elim (fun ⟨hi, hj⟩ ↦ by exfalso; rw [hsub.mp hi, h] at hj; simp at hj)
        (·.1), (· ▸ .inr ⟨rfl, hd⟩)⟩
    simp [outDegree_def, inDegree_def, hout, hin]
  · have hout : (orientedCycle n dirs).outNeighborSet i = {i + 1} := by
      ext j; simp only [mem_outNeighborSet_iff, orientedCycle_adj, Set.mem_singleton_iff]
      exact ⟨fun h0 ↦ h0.elim (·.1)
        (fun ⟨hi, hj⟩ ↦ by exfalso; rw [hsub.mp hi, h] at hj; simp at hj), (· ▸ .inl ⟨rfl, hd⟩)⟩
    have hin : (orientedCycle n dirs).inNeighborSet i = {i - 1} := by
      ext j; simp only [mem_inNeighborSet_iff, orientedCycle_adj, Set.mem_singleton_iff]
      exact ⟨fun h0 ↦ h0.elim (fun ⟨hi, _⟩ ↦ hsub.mp hi) (fun ⟨_, hj⟩ ↦ by simp [hd] at hj),
        (· ▸ .inl ⟨by ring, h⟩)⟩
    simp [outDegree_def, inDegree_def, hout, hin]

/-- Every canonical oriented cycle of odd order contains a vertex of outdegree `1` and
indegree `1`. -/
theorem exists_nonSwitch_orientedCycle_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    (dirs : ZMod n → Bool) :
    ∃ i : ZMod n, (orientedCycle n dirs).outDegree i = 1 ∧
      (orientedCycle n dirs).inDegree i = 1 := by
  by_contra hnone
  have halt : ∀ i : ZMod n, dirs (i + 1) = !dirs i := fun i ↦ by
    have hne : dirs i ≠ dirs (i + 1) := fun heq ↦ hnone ⟨i + 1,
      orientedCycle_outDegree_eq_one_and_inDegree_eq_one_of_eq dirs (by simpa using heq)⟩
    cases hd : dirs i <;> cases hd' : dirs (i + 1) <;> simp_all
  have hiter : ∀ m : ℕ, dirs (m : ZMod n) = (Nat.iterate Bool.not m) (dirs 0) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, halt, ih, Function.iterate_succ_apply']
  have hflip : ∀ m : ℕ, (Nat.iterate Bool.not m) (dirs 0) = if Even m then dirs 0 else !dirs 0 :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [Function.iterate_succ_apply', ih, Nat.even_add_one]; split_ifs <;> simp
  have hmod := hiter n; rw [ZMod.natCast_self, hflip n] at hmod
  simp [Nat.not_even_iff_odd.mpr hodd] at hmod

/-- Every oriented cycle `C` of odd order contains a vertex of outdegree `1` and indegree `1`. -/
theorem exists_nonSwitch_of_odd {U : Type*} [Fintype U] {C : Digraph U} (hC : C.IsOrientedCycle)
    (hodd : Odd (Fintype.card U)) :
    ∃ u : U, C.outDegree u = 1 ∧ C.inDegree u = 1 := by
  have : NeZero (Fintype.card U) := ⟨by have := hC.three_le_card; omega⟩
  obtain ⟨dirs, ⟨φ⟩⟩ := hC.exists_iso_orientedCycle
  obtain ⟨i, hiout, hiin⟩ := exists_nonSwitch_orientedCycle_of_odd hodd dirs
  exact ⟨φ.symm i, (Iso.outDegree_eq φ.symm i).trans hiout, (Iso.inDegree_eq φ.symm i).trans hiin⟩

end OrientedCycle

/-! ### Section 3: Anti-Directed Digraphs, Segments, Switches, and Elementary Lemmas -/

section AntiDirectedAndSegments

/-- A digraph `D` is **anti-directed** if it contains no directed path of two consecutive arcs. -/
def IsAntiDirected {V : Type*} (D : Digraph V) : Prop := ∀ u v w : V, ¬ (D.Adj u v ∧ D.Adj v w)

lemma isAntiDirected_def {V : Type*} (D : Digraph V) :
    D.IsAntiDirected = ∀ u v w : V, ¬ (D.Adj u v ∧ D.Adj v w) := rfl

@[grind =] theorem isAntiDirected_iff {V : Type*} {D : Digraph V} :
    D.IsAntiDirected ↔ ∀ u v w : V, ¬ (D.Adj u v ∧ D.Adj v w) := .rfl

theorem IsAntiDirected.isLoopless {V : Type*} {D : Digraph V} (h : D.IsAntiDirected) :
    D.IsLoopless := fun v hv ↦ h v v v ⟨hv, hv⟩

theorem IsAntiDirected.isOriented {V : Type*} {D : Digraph V} (h : D.IsAntiDirected) :
    D.IsOriented := fun u v huv hvu ↦ h u v u ⟨huv, hvu⟩

theorem IsAntiDirected.reverse {V : Type*} {D : Digraph V} (h : D.IsAntiDirected) :
    D.reverse.IsAntiDirected := fun u v w ⟨huv, hvw⟩ ↦ h w v u ⟨hvw, huv⟩

@[simp] theorem isAntiDirected_reverse_iff {V : Type*} {D : Digraph V} :
    D.reverse.IsAntiDirected ↔ D.IsAntiDirected := ⟨fun h ↦ h.reverse, IsAntiDirected.reverse⟩

theorem IsAntiDirected.induce {V : Type*} {D : Digraph V} (h : D.IsAntiDirected) (S : Set V) :
    (D.induce S).IsAntiDirected :=
  fun u v w ⟨huv, hvw⟩ ↦ h u.val v.val w.val ⟨induce_adj.mp huv, induce_adj.mp hvw⟩

theorem IsAntiDirected.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₂.IsAntiDirected) : D₁.IsAntiDirected :=
  fun u v w ⟨huv, hvw⟩ ↦ h u v w ⟨hle huv, hle hvw⟩

/-- `orientedPath k dirs` is anti-directed iff consecutive edges alternate directions. -/
theorem isAntiDirected_orientedPath_iff {k : ℕ} {dirs : Fin k → Bool} :
    (orientedPath k dirs).IsAntiDirected ↔
      ∀ (i : ℕ) (hi : i + 1 < k), dirs ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ dirs ⟨i + 1, hi⟩ := by
  constructor
  · intro h i hi heq; have hik : i < k := Nat.lt_of_succ_lt hi
    cases hd : dirs ⟨i, hik⟩
    · exact h ⟨i + 2, by omega⟩ ⟨i + 1, by omega⟩ ⟨i, by omega⟩
        ⟨.inr ⟨hi, rfl, hd ▸ heq.symm⟩, .inr ⟨hik, rfl, hd⟩⟩
    · exact h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
        ⟨.inl ⟨hik, rfl, hd⟩, .inl ⟨hi, rfl, hd ▸ heq.symm⟩⟩
  · intro h u v w ⟨huv, hvw⟩
    rcases huv with ⟨hu, hv1, hdu⟩ | ⟨hv, hu1, hdv⟩ <;>
      rcases hvw with ⟨hv', hw1, hdv'⟩ | ⟨hw, hv1', hdw⟩
    · exact h u.val (by omega)
        (by rw [← show (⟨v.val, hv'⟩ : Fin k) = ⟨u.val + 1, by omega⟩ from Fin.ext hv1, hdu, hdv'])
    · rw [show (⟨u.val, hu⟩ : Fin k) = ⟨w.val, hw⟩ from Fin.ext (by dsimp; omega)] at hdu
      simp [hdu] at hdw
    · rw [show (⟨v.val, hv⟩ : Fin k) = ⟨v.val, hv'⟩ from rfl] at hdv; simp [hdv] at hdv'
    · exact h w.val (by omega)
        (by rw [← show (⟨v.val, hv⟩ : Fin k) = ⟨w.val + 1, by omega⟩ from Fin.ext hv1', hdw, hdv])

/-- The `len`-vertex cyclic segment of `orientedCycle n dirs` starting at `start : ZMod n`,
represented by its `(len - 1)` consecutive edge orientations `Fin (len - 1) → Bool`. -/
def orientedCycleSegment (n : ℕ) (dirs : ZMod n → Bool) (start : ZMod n) (len : ℕ) :
    Fin (len - 1) → Bool := fun i ↦ dirs (start + (i.val : ZMod n))

lemma orientedCycleSegment_def (n : ℕ) (dirs : ZMod n → Bool) (start : ZMod n) (len : ℕ) :
    orientedCycleSegment n dirs start len = fun i ↦ dirs (start + (i.val : ZMod n)) := rfl

@[simp] theorem orientedCycleSegment_apply (n : ℕ) (dirs : ZMod n → Bool) (start : ZMod n)
    (len : ℕ) (i : Fin (len - 1)) :
    orientedCycleSegment n dirs start len i = dirs (start + (i.val : ZMod n)) := rfl

/-- When `1 ≤ len ≤ n`, `orientedCycleSegment n dirs start len` embeds as a copy of
`orientedPath (len - 1)` inside `orientedCycle n dirs`. -/
def Copy.orientedCycleSegment {n : ℕ} (dirs : ZMod n → Bool) (start : ZMod n) {len : ℕ}
    (hlen1 : 1 ≤ len) (hlenn : len ≤ n) :
    (orientedPath (len - 1) (orientedCycleSegment n dirs start len)).Copy
      (orientedCycle n dirs) where
  toHom := ⟨fun i ↦ start + (i.val : ZMod n), fun {i j} hij ↦ by
    rw [orientedPath_adj] at hij
    rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
    · exact .inl ⟨by rw [h1, Nat.cast_succ, add_assoc], by simpa using hd⟩
    · exact .inr ⟨by rw [h1, Nat.cast_succ, add_assoc], by simpa using hd⟩⟩
  injective' := fun {i j} hij ↦ by
    have : NeZero n := ⟨by omega⟩
    have hlti : i.val < n := by have := i.isLt; omega
    have hltj : j.val < n := by have := j.isLt; omega
    have hval := congrArg ZMod.val (add_left_cancel hij)
    rw [ZMod.val_natCast_of_lt hlti, ZMod.val_natCast_of_lt hltj] at hval; exact Fin.ext hval

theorem containsCopy_orientedPath_orientedCycleSegment {n : ℕ} (dirs : ZMod n → Bool)
    (start : ZMod n) {len : ℕ} (hlen1 : 1 ≤ len) (hlenn : len ≤ n) :
    (orientedPath (len - 1) (orientedCycleSegment n dirs start len)).ContainsCopy
      (orientedCycle n dirs) := ⟨Copy.orientedCycleSegment dirs start hlen1 hlenn⟩

/-- A direction sequence `dirs : Fin k → Bool` is **directed** if all edges point forward or all
edges point backward. -/
def IsDirectedDirs (k : ℕ) (dirs : Fin k → Bool) : Prop :=
  (∀ i, dirs i = true) ∨ (∀ i, dirs i = false)

lemma isDirectedDirs_def (k : ℕ) (dirs : Fin k → Bool) :
    IsDirectedDirs k dirs = ((∀ i, dirs i = true) ∨ (∀ i, dirs i = false)) := rfl

@[grind =] theorem isDirectedDirs_iff {k : ℕ} {dirs : Fin k → Bool} :
    IsDirectedDirs k dirs ↔ (∀ i, dirs i = true) ∨ (∀ i, dirs i = false) := .rfl

/-- A direction sequence `dirs : Fin k → Bool` **has a switch** if two consecutive edges have
opposite orientations. -/
def HasSwitch (k : ℕ) (dirs : Fin k → Bool) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < k), dirs ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ dirs ⟨i + 1, hi⟩

lemma hasSwitch_def (k : ℕ) (dirs : Fin k → Bool) : HasSwitch k dirs =
    ∃ (i : ℕ) (hi : i + 1 < k), dirs ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ dirs ⟨i + 1, hi⟩ := rfl

@[grind =] theorem hasSwitch_iff {k : ℕ} {dirs : Fin k → Bool} : HasSwitch k dirs ↔
    ∃ (i : ℕ) (hi : i + 1 < k), dirs ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ dirs ⟨i + 1, hi⟩ := .rfl

/-- A direction sequence is directed if and only if it has no switch. -/
theorem isDirectedDirs_iff_not_hasSwitch (k : ℕ) (dirs : Fin k → Bool) :
    IsDirectedDirs k dirs ↔ ¬ HasSwitch k dirs := by
  constructor
  · rintro (ht | hf) ⟨i, hi, hne⟩
    exacts [hne ((ht _).trans (ht _).symm), hne ((hf _).trans (hf _).symm)]
  · intro hno; cases k with
    | zero => exact .inl fun i ↦ i.elim0
    | succ m =>
      have hconst : ∀ (i : ℕ) (hi : i < m + 1), dirs ⟨i, hi⟩ = dirs 0 := fun i hi ↦ by
        induction i with
        | zero => rfl
        | succ j ih =>
          have hj : dirs ⟨j, Nat.lt_of_succ_lt hi⟩ = dirs ⟨j + 1, hi⟩ := by
            by_contra hne; exact hno ⟨j, hi, hne⟩
          exact hj.symm.trans (ih (Nat.lt_of_succ_lt hi))
      cases h0 : dirs 0
      · exact .inr fun i ↦ (hconst i.val i.isLt).trans h0
      · exact .inl fun i ↦ (hconst i.val i.isLt).trans h0

theorem hasSwitch_iff_not_isDirectedDirs (k : ℕ) (dirs : Fin k → Bool) :
    HasSwitch k dirs ↔ ¬ IsDirectedDirs k dirs := by rw [isDirectedDirs_iff_not_hasSwitch, not_not]

/-- **Directed-segment vs all-switch dichotomy**: for every oriented cycle `orientedCycle n dirs`
and segment length `len` (in particular `len = ⌊β * (n : ℝ)⌋₊`), either some `len`-vertex segment
is directed or every `len`-vertex segment has a switch. -/
theorem exists_directedSegment_or_forall_segment_hasSwitch (n : ℕ) (dirs : ZMod n → Bool)
    (len : ℕ) :
    (∃ start : ZMod n, IsDirectedDirs (len - 1) (orientedCycleSegment n dirs start len)) ∨
      (∀ start : ZMod n, HasSwitch (len - 1) (orientedCycleSegment n dirs start len)) := by
  by_cases h : ∃ start : ZMod n, IsDirectedDirs (len - 1) (orientedCycleSegment n dirs start len)
  · exact .inl h
  · exact .inr fun start ↦ (hasSwitch_iff_not_isDirectedDirs _ _).mpr fun hd ↦ h ⟨start, hd⟩

/-- Copy-embedded version of `exists_directedSegment_or_forall_segment_hasSwitch` for segments of
order `⌊β * n⌋₊` with `β ≤ 1` and `1 ≤ ⌊β * n⌋₊`. -/
theorem exists_directedSegment_copy_or_forall_segment_hasSwitch {n : ℕ} (dirs : ZMod n → Bool)
    {β : ℝ} (hβ1 : β ≤ 1) (hlen : 1 ≤ ⌊β * (n : ℝ)⌋₊) :
    (∃ start : ZMod n,
        (orientedPath (⌊β * (n : ℝ)⌋₊ - 1)
          (orientedCycleSegment n dirs start ⌊β * (n : ℝ)⌋₊)).ContainsCopy
          (orientedCycle n dirs) ∧
        IsDirectedDirs (⌊β * (n : ℝ)⌋₊ - 1)
          (orientedCycleSegment n dirs start ⌊β * (n : ℝ)⌋₊)) ∨
      (∀ start : ZMod n,
        HasSwitch (⌊β * (n : ℝ)⌋₊ - 1) (orientedCycleSegment n dirs start ⌊β * (n : ℝ)⌋₊)) := by
  have hle : ⌊β * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg n)).trans_eq (one_mul _))
  rcases exists_directedSegment_or_forall_segment_hasSwitch n dirs ⌊β * (n : ℝ)⌋₊ with
    ⟨start, hs⟩ | hall
  · exact .inl ⟨start, containsCopy_orientedPath_orientedCycleSegment dirs start hlen hle, hs⟩
  · exact .inr hall

private lemma card_highOutDegree_bipartite_ge {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    {X Y : Finset V} (hdisj : Disjoint X Y) {ρ : ℝ} (hρ : 0 < ρ)
    (he : (Fintype.card V : ℝ) / ρ ≤ (D.arcCountBetween X Y : ℝ)) :
    1 / ρ ≤
      ({x ∈ (X : Set V) | 1 / ρ ≤ ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ)}.ncard : ℝ) := by
  classical
  by_contra hlt; push Not at hlt
  let p : V → Prop := fun x ↦ 1 / ρ ≤ ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ)
  let X' : Finset V := X.filter p
  have hlt' : (#X' : ℝ) < 1 / ρ := by
    rwa [← show ({x ∈ (X : Set V) | p x}.ncard : ℝ) = (#X' : ℝ) from by
      rw [← Set.ncard_coe_finset]; congr 2; ext x; simp [X']]
  have hpos_e : 0 < D.arcCountBetween X Y :=
    Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hρ) he)
  have hpos_Y : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hY ↦ by
      rw [hY, arcCountBetween_empty_right] at hpos_e; exact Nat.lt_irrefl 0 hpos_e))
  have hsum_eq : (D.arcCountBetween X Y : ℝ) =
      (∑ x ∈ X \ X', ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ)) +
        ∑ x ∈ X', ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ) := by
    rw [arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum,
      ← Finset.sum_sdiff (Finset.filter_subset p X)]
  have hsum1 : ∑ x ∈ X', ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ) < (1 / ρ) * (#Y : ℝ) :=
    lt_of_le_of_lt ((Finset.sum_le_sum fun x _ ↦ Nat.cast_le.mpr
      ((Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
        (Set.ncard_coe_finset Y))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      (mul_lt_mul_of_pos_right hlt' hpos_Y)
  have hsum2 : ∑ x ∈ X \ X', ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ) ≤
      (#X : ℝ) * (1 / ρ) :=
    ((Finset.sum_le_sum fun x hx ↦ by
      have hnot := (Finset.mem_sdiff.mp hx).2
      simp only [X', Finset.mem_filter, (Finset.mem_sdiff.mp hx).1, true_and, not_le, p] at hnot
      exact hnot.le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
        (by positivity))
  have hcard_union : (#X : ℝ) + (#Y : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hle : #(X ∪ Y) ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hle; exact_mod_cast hle
  have hlt_total : (D.arcCountBetween X Y : ℝ) < (Fintype.card V : ℝ) / ρ := by
    calc (D.arcCountBetween X Y : ℝ) < (#X : ℝ) * (1 / ρ) + (1 / ρ) * (#Y : ℝ) := by linarith
      _ = (1 / ρ) * ((#X : ℝ) + (#Y : ℝ)) := by ring
      _ ≤ (1 / ρ) * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left hcard_union (by positivity)
      _ = (Fintype.card V : ℝ) / ρ := by ring
  linarith

/-- **Bipartite high-degree vertex count**: in a nonempty finite digraph `D`, if disjoint vertex
subsets `X, Y` satisfy `|V| / ρ ≤ e_D(X, Y)` for `ρ > 0`, then at least `1 / ρ` vertices in `X`
have at least `1 / ρ` out-neighbors in `Y`, and at least `1 / ρ` vertices in `Y` have at least
`1 / ρ` in-neighbors in `X`. -/
theorem card_highDegree_bipartite_ge {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    {X Y : Finset V} (hdisj : Disjoint X Y) {ρ : ℝ} (hρ : 0 < ρ)
    (he : (Fintype.card V : ℝ) / ρ ≤ (D.arcCountBetween X Y : ℝ)) :
    (1 / ρ ≤
      ({x ∈ (X : Set V) | 1 / ρ ≤ ((D.outNeighborSet x ∩ (Y : Set V)).ncard : ℝ)}.ncard : ℝ)) ∧
    (1 / ρ ≤
      ({y ∈ (Y : Set V) | 1 / ρ ≤ ((D.inNeighborSet y ∩ (X : Set V)).ncard : ℝ)}.ncard : ℝ)) :=
  ⟨card_highOutDegree_bipartite_ge D hdisj hρ he, by
    simpa [outNeighborSet_reverse] using
      card_highOutDegree_bipartite_ge D.reverse hdisj.symm hρ (by simpa using he)⟩

/-- Every finite transitive tournament `T` on `V` contains a copy of every oriented path `P` on
`U` with `Fintype.card U ≤ Fintype.card V`. -/
theorem containsCopy_orientedPath_of_isTournament_isTrans {U V : Type*} [Fintype U] [Fintype V]
    {P : Digraph U} {T : Digraph V} (hP : P.IsOrientedPath) (hT : T.IsTournament)
    (htrans : IsTrans V T.Adj) (hcard : Fintype.card U ≤ Fintype.card V) : P.ContainsCopy T :=
  containsCopy_of_isAcyclic_of_isTournament_of_isTrans hP.isAcyclic hT htrans hcard

/-- Every finite transitive tournament `T` on `V` contains a copy of `orientedPath k dirs`
whenever `k + 1 ≤ Fintype.card V`. -/
theorem orientedPath_containsCopy_of_isTournament_isTrans {V : Type*} [Fintype V] (k : ℕ)
    (dirs : Fin k → Bool) {T : Digraph V} (hT : T.IsTournament) (htrans : IsTrans V T.Adj)
    (hcard : k + 1 ≤ Fintype.card V) : (orientedPath k dirs).ContainsCopy T :=
  containsCopy_of_isAcyclic_of_isTournament_of_isTrans (orientedPath_isAcyclic k dirs) hT htrans
    (by simpa using hcard)

end AntiDirectedAndSegments

/-! ### Section 4: Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Positive and negative witnesses on `Fin 3` for `Digraph.IsOrientedPath`. -/
theorem exists_fin_three_isOrientedPath_and_not :
    (∃ P : Digraph (Fin 3), P.IsOrientedPath) ∧ ∃ Q : Digraph (Fin 3), ¬ Q.IsOrientedPath := by
  refine ⟨⟨orientedPath 2 ![true, false], isOrientedPath_orientedPath 2 ![true, false]⟩,
    ⟨⊥, fun ⟨e, he⟩ ↦ ?_⟩⟩
  have h01 : (SimpleGraph.pathGraph (Fintype.card (Fin 3))).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [SimpleGraph.pathGraph_adj]; decide
  rw [← he.2] at h01; rcases h01.2 with hadj | hadj <;> exact hadj

/-- Positive and negative witnesses on `Fin 3` for `Digraph.IsOrientedCycle`. -/
theorem exists_fin_three_isOrientedCycle_and_not :
    (∃ C : Digraph (ZMod 3), C.IsOrientedCycle) ∧ ∃ D : Digraph (Fin 3), ¬ D.IsOrientedCycle := by
  refine ⟨⟨orientedCycle 3 (fun _ ↦ true), isOrientedCycle_orientedCycle (by omega) _⟩,
    ⟨⊥, fun ⟨_, e, he⟩ ↦ ?_⟩⟩
  have h01 : (SimpleGraph.cycleGraph (Fintype.card (Fin 3))).Adj
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  rw [← he.2] at h01; rcases h01.2 with hadj | hadj <;> exact hadj

/-- Positive and negative witnesses on `Fin 4` and `Fin 3` for `Digraph.IsAntiDirected` and
`Digraph.IsOrientedCycle`. -/
theorem exists_fin_four_isAntiDirected_isOrientedCycle_and_not :
    (∃ C : Digraph (ZMod 4), C.IsOrientedCycle ∧ C.IsAntiDirected) ∧
      ∃ D : Digraph (Fin 3), ¬ D.IsAntiDirected := by
  let alt : ZMod 4 → Bool := fun i ↦ i.val % 2 == 0
  have halt : ∀ x : ZMod 4, alt (x + 1) = !alt x := fun x ↦ by
    match x with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  refine ⟨⟨orientedCycle 4 alt, isOrientedCycle_orientedCycle (n := 4) (by omega) alt, ?_⟩,
    ⟨orientedPath 2 ![true, true], fun h ↦ absurd ((isAntiDirected_orientedPath_iff.mp h) 0
      (by decide)) (by decide)⟩⟩
  intro u v w ⟨huv, hvw⟩; rw [orientedCycle_adj] at huv hvw
  rcases huv with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hvw with ⟨_, h2⟩ | ⟨h2, h2'⟩
  · rw [halt] at h2; simp [h1] at h2
  · have hu : u = w := add_right_cancel h2; subst hu; simp [h1] at h2'
  · simp [h1] at h2
  · rw [h2, halt] at h1; simp [h2'] at h1

end Witnesses

end Digraph
