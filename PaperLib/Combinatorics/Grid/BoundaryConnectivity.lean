module

public import PaperLib.Combinatorics.Grid.IntLattice

import PaperLib.Combinatorics.Grid.SphereConnectivity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# $\ell_\infty$-Adjacency, Timár Boundary Connectivity, Lattice Animal Counts, and Annulus Blocking

This module develops the $*$-connectivity ($\ell_\infty$-adjacency) graph on $\mathbb{Z}^d$,
$\mathbb{F}_2$-generation of the integer-lattice cycle space by unit squares, Timár's (2013) /
Deuschel–Pisztora (1996) outer-boundary $*$-connectivity theorem, greedy $R$-separated subset
extraction, the $(3^{2d})^k$ star-connected lattice animal counting bound, and the discrete annulus
open blocking surface lemma.

## Main declarations

- `Combinatorics.Grid.card_intLInfBall`: cardinality $(2r + 1)^d$ of the closed $\ell_\infty$ ball.
- `Combinatorics.Grid.intStarGraph`, `Combinatorics.Grid.intStarNeighbors`,
  `Combinatorics.Grid.card_intStarNeighbors`, `Combinatorics.Grid.intLatticeGraph_le_intStarGraph`:
  the $\ell_\infty$-adjacency ($*$-connectivity) simple graph on $\mathbb{Z}^d$, its
  $(3^d - 1)$-element neighbor finset, and the spanning inclusion from `intLatticeGraph`.
- `Combinatorics.Grid.outerVertexBoundary`, `Combinatorics.Grid.edgeCut`: outer vertex boundary and
  cut-edge set between subsets $U, V \subseteq \mathbb{Z}^d$ in `SimpleGraph.intLatticeGraph`.
- `Combinatorics.Grid.unitSquareEdges`,
  `Combinatorics.Grid.exists_unitSquare_symmDiff_of_even_edges`: unit-square edge finsets and
  $\mathbb{F}_2$-generation of finite even-degree edge sets in `intLatticeGraph` by unit squares.
- `Combinatorics.Grid.isPreconnected_intStarGraph_outerVertexBoundary_compl`,
  `Combinatorics.Grid.isPreconnected_intStarGraph_outerVertexBoundary`: Timár's boundary
  connectivity theorem for complementary and component-closed disjoint pairs $(U, V)$, together
  with the $\mathbb{Z}^2$ sharpness witness
  `Combinatorics.Grid.witness_outerVertexBoundary_starConnected_not_latticeConnected`.
- `Combinatorics.Grid.exists_separated_subset_of_finset`: greedy extraction of an $R$-separated
  subset $T \subseteq S$ with $|S| \le (2R + 1)^d |T|$.
- `Combinatorics.Grid.card_starConnected_finset_le`: rooted star-connected lattice animal bound
  $\le (3^{2d})^k$.
- `Combinatorics.Grid.exists_starConnected_blocking_surface`: annulus open blocking surface theorem
  for $d \ge 2$ and $m > 0$.

## References

* Trishen S. Gunaratnam, Christoforos Panagiotis, Romain Panis, Franco Severo, *Supercritical
  sharpness for Ising double random currents*, arXiv:2610.20583 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open SimpleGraph

namespace Combinatorics.Grid

private def induceMono {V : Type*} {G : SimpleGraph V} {A B : Set V} (h : A ⊆ B) :
    G.induce A →g G.induce B :=
  ⟨fun z ↦ ⟨z.val, h z.property⟩, fun hadj ↦ hadj⟩

section IntStarGraph

/-- The cardinality of the closed $\ell_\infty$ ball $B^\infty_r(c) \subseteq \mathbb{Z}^d$ is
$(2r + 1)^d$. -/
@[simp, grind =]
theorem card_intLInfBall {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    (intLInfBall c r).card = (2 * r + 1) ^ d := by
  rw [intLInfBall_def, Fintype.card_piFinset]
  calc
    ∏ i : Fin d, (Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))).card
      = ∏ _i : Fin d, (2 * r + 1) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega
    _ = (2 * r + 1) ^ d := by simp

/-- The $\ell_\infty$-adjacency ($*$-connectivity) simple graph on $\mathbb{Z}^d$ (`Fin d → ℤ`),
in which $x$ and $y$ are adjacent if and only if $\|x - y\|_\infty = 1$. -/
@[expose]
def intStarGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := intLInfDist x y = 1
  symm.symm _ _ h := by rw [intLInfDist_comm]; exact h
  loopless.irrefl _ h := by simp at h

/-- Decidable adjacency relation on `Combinatorics.Grid.intStarGraph`. -/
instance instDecidableRelIntStarGraphAdj (d : ℕ) : DecidableRel (intStarGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (intLInfDist x y = 1))

/-- Definitional unfolding of `Combinatorics.Grid.intStarGraph`. -/
lemma intStarGraph_def (d : ℕ) :
    intStarGraph d =
      { Adj := fun x y ↦ intLInfDist x y = 1
        symm.symm := fun _ _ h ↦ by rw [intLInfDist_comm]; exact h
        loopless.irrefl := fun _ h ↦ by simp at h } := rfl

/-- Adjacency in `Combinatorics.Grid.intStarGraph` is unit $\ell_\infty$ distance. -/
@[simp, grind =]
lemma intStarGraph_adj_iff {d : ℕ} {x y : Fin d → ℤ} :
    (intStarGraph d).Adj x y ↔ intLInfDist x y = 1 := Iff.rfl

/-- Every edge of `SimpleGraph.intLatticeGraph` is also an edge of
`Combinatorics.Grid.intStarGraph`. -/
theorem intLatticeGraph_le_intStarGraph (d : ℕ) : intLatticeGraph d ≤ intStarGraph d := by
  intro x y h; rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at h; rw [intStarGraph_adj_iff]
  have hle : intLInfDist x y ≤ 1 := h ▸ intLInfDist_le_intL1Dist x y
  have hne : intLInfDist x y ≠ 0 := fun h0 ↦ by
    have hxy := intLInfDist_eq_zero_iff.mp h0; subst hxy; simp at h
  omega

/-- The explicit $(3^d - 1)$-element `Finset` of $*$-neighbors of $x \in \mathbb{Z}^d$. -/
@[expose]
def intStarNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (intLInfBall x 1).erase x

/-- Definitional unfolding of `Combinatorics.Grid.intStarNeighbors`. -/
lemma intStarNeighbors_def {d : ℕ} (x : Fin d → ℤ) :
    intStarNeighbors x = (intLInfBall x 1).erase x := rfl

/-- Membership in `Combinatorics.Grid.intStarNeighbors` is adjacency in
`Combinatorics.Grid.intStarGraph`. -/
@[simp, grind =]
lemma mem_intStarNeighbors_iff {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ intStarNeighbors x ↔ (intStarGraph d).Adj x y := by
  rw [intStarNeighbors_def, Finset.mem_erase, mem_intLInfBall, intStarGraph_adj_iff]
  refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun h1 ↦ ⟨fun hEq ↦ by subst hEq; simp at h1, h1.le⟩⟩
  have h0 : intLInfDist x y ≠ 0 := fun h ↦ hne (intLInfDist_eq_zero_iff.mp h).symm
  omega

/-- Every lattice point $x \in \mathbb{Z}^d$ has $3^d - 1$ $*$-neighbors. -/
@[simp, grind =]
theorem card_intStarNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (intStarNeighbors x).card = 3 ^ d - 1 := by
  rw [intStarNeighbors_def, Finset.card_erase_of_mem (self_mem_intLInfBall x 1), card_intLInfBall]

/-- Finite neighbor-set instance for `Combinatorics.Grid.intStarGraph`. -/
instance instFintypeIntStarGraphNeighborSet (d : ℕ) (x : Fin d → ℤ) :
    Fintype ((intStarGraph d).neighborSet x) :=
  Fintype.ofFinset (intStarNeighbors x) fun _ ↦ mem_intStarNeighbors_iff

/-- The `neighborFinset` of $x$ in `Combinatorics.Grid.intStarGraph` equals
`Combinatorics.Grid.intStarNeighbors` $x$. -/
@[simp]
lemma intStarGraph_neighborFinset {d : ℕ} (x : Fin d → ℤ) :
    (intStarGraph d).neighborFinset x = intStarNeighbors x := by
  ext y; simp only [mem_neighborFinset, mem_intStarNeighbors_iff]

end IntStarGraph

section TimarBoundaryConnectivity

/-- The outer vertex boundary of $U$ in $V$ with respect to `SimpleGraph.intLatticeGraph`:
$\partial_V U = \{v \in V \mid \exists u \in U,\ u \sim_{\mathbb{Z}^d} v\}$. -/
@[expose]
def outerVertexBoundary {d : ℕ} (U V : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {v ∈ V | ∃ u ∈ U, (intLatticeGraph d).Adj u v}

/-- Definitional unfolding of `Combinatorics.Grid.outerVertexBoundary`. -/
lemma outerVertexBoundary_def {d : ℕ} (U V : Set (Fin d → ℤ)) :
    outerVertexBoundary U V = {v ∈ V | ∃ u ∈ U, (intLatticeGraph d).Adj u v} := rfl

/-- Membership characterization for `Combinatorics.Grid.outerVertexBoundary`. -/
@[simp, grind =]
lemma mem_outerVertexBoundary_iff {d : ℕ} {U V : Set (Fin d → ℤ)} {v : Fin d → ℤ} :
    v ∈ outerVertexBoundary U V ↔ v ∈ V ∧ ∃ u ∈ U, (intLatticeGraph d).Adj u v := Iff.rfl

/-- The set of nearest-neighbor lattice edges crossing between $U$ and $V$. -/
@[expose]
def edgeCut {d : ℕ} (U V : Set (Fin d → ℤ)) : Set (Sym2 (Fin d → ℤ)) :=
  {e | ∃ u ∈ U, ∃ v ∈ V, (intLatticeGraph d).Adj u v ∧ e = s(u, v)}

/-- Definitional unfolding of `Combinatorics.Grid.edgeCut`. -/
lemma edgeCut_def {d : ℕ} (U V : Set (Fin d → ℤ)) :
    edgeCut U V = {e | ∃ u ∈ U, ∃ v ∈ V, (intLatticeGraph d).Adj u v ∧ e = s(u, v)} := rfl

/-- Membership characterization for `Combinatorics.Grid.edgeCut`. -/
@[simp, grind =]
lemma mem_edgeCut_iff {d : ℕ} {U V : Set (Fin d → ℤ)} {e : Sym2 (Fin d → ℤ)} :
    e ∈ edgeCut U V ↔ ∃ u ∈ U, ∃ v ∈ V, (intLatticeGraph d).Adj u v ∧ e = s(u, v) := Iff.rfl

/-- The $4$-element finset of edges of the unit square in $\mathbb{Z}^d$ anchored at $x$ in
distinct coordinate directions $i \ne j$, with vertices
$\{x,\ x + e_i,\ x + e_j,\ x + e_i + e_j\}$. -/
@[expose]
def unitSquareEdges {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j) :
    Finset (Sym2 (Fin d → ℤ)) :=
  have := hij
  let xi := x + intAxisPoint d i 1
  let xj := x + intAxisPoint d j 1
  let xij := x + intAxisPoint d i 1 + intAxisPoint d j 1
  {s(x, xi), s(xi, xij), s(xij, xj), s(xj, x)}

/-- Definitional unfolding of `Combinatorics.Grid.unitSquareEdges`. -/
lemma unitSquareEdges_def {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j) :
    unitSquareEdges x i j hij =
      {s(x, x + intAxisPoint d i 1),
       s(x + intAxisPoint d i 1, x + intAxisPoint d i 1 + intAxisPoint d j 1),
       s(x + intAxisPoint d i 1 + intAxisPoint d j 1, x + intAxisPoint d j 1),
       s(x + intAxisPoint d j 1, x)} := rfl

private def IsEvenLatticeEdgeSet {d : ℕ} (C : Finset (Sym2 (Fin d → ℤ))) : Prop :=
  (∀ e ∈ C, e ∈ (intLatticeGraph d).edgeSet) ∧ ∀ v : Fin d → ℤ, Even (C.filter (v ∈ ·)).card

private lemma intLatticeGraph_adj_add_unit {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (intLatticeGraph d).Adj x (x + intAxisPoint d i 1) := by
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]; simp

private lemma even_card_filter_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] :
    Even ((symmDiff A B).filter P).card ↔
      (Even (A.filter P).card ↔ Even (B.filter P).card) := by
  have hfilt : (symmDiff A B).filter P = symmDiff (A.filter P) (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hfilt]; set X := A.filter P; set Y := B.filter P
  have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    rw [show symmDiff X Y = (X \ Y) ∪ (Y \ X) from rfl, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2; omega
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private lemma even_card_filter_foldr_symmDiff {α : Type*} [DecidableEq α]
    (L : List (Finset α)) (P : α → Prop) [DecidablePred P]
    (hL : ∀ S ∈ L, Even (S.filter P).card) :
    Even ((L.foldr symmDiff ∅).filter P).card := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.foldr_cons, even_card_filter_symmDiff]
    exact ⟨fun _ ↦ ih fun T hT ↦ hL T (List.mem_cons_of_mem S hT), fun _ ↦ hL S List.mem_cons_self⟩

private lemma isEvenLatticeEdgeSet_symmDiff {d : ℕ} {A B : Finset (Sym2 (Fin d → ℤ))}
    (hA : IsEvenLatticeEdgeSet A) (hB : IsEvenLatticeEdgeSet B) :
    IsEvenLatticeEdgeSet (symmDiff A B) :=
  ⟨fun e he ↦ (Finset.mem_symmDiff.mp he).elim (fun h ↦ hA.1 e h.1) (fun h ↦ hB.1 e h.1),
    fun v ↦ (even_card_filter_symmDiff A B (v ∈ ·)).mpr ⟨fun _ ↦ hB.2 v, fun _ ↦ hA.2 v⟩⟩

private def walkEdgeXor {d : ℕ} :
    ∀ {u v : Fin d → ℤ}, (intLatticeGraph d).Walk u v → Finset (Sym2 (Fin d → ℤ))
  | _, _, .nil => ∅
  | u, _, @Walk.cons _ _ _ w _ _ p => symmDiff {s(u, w)} (walkEdgeXor p)

private lemma walkEdgeXor_subset_edges {d : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) {e : Sym2 (Fin d → ℤ)} (he : e ∈ walkEdgeXor p) :
    e ∈ p.edges := by
  induction p with
  | nil => simp [walkEdgeXor] at he
  | cons _ p ih =>
    simp only [walkEdgeXor, Finset.mem_symmDiff, Finset.mem_singleton] at he
    exact he.elim (fun h ↦ by simp [h.1]) (fun h ↦ List.mem_cons_of_mem _ (ih h.1))

private lemma even_card_filter_walkEdgeXor_iff {d : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (w : Fin d → ℤ) :
    Even ((walkEdgeXor p).filter (w ∈ ·)).card ↔ (w = u ↔ w = v) := by
  induction p with
  | nil => simp [walkEdgeXor]
  | @cons a b _ hadj _ ih =>
    rw [walkEdgeXor, even_card_filter_symmDiff, ih]
    have hsing : Even (({s(a, b)} : Finset (Sym2 (Fin d → ℤ))).filter (w ∈ ·)).card ↔
        (w ≠ a ∧ w ≠ b) := by
      by_cases hw : w ∈ s(a, b)
      · simp only [Finset.filter_singleton, hw, ↓reduceIte, Finset.card_singleton]
        rw [Sym2.mem_iff] at hw
        exact ⟨fun h ↦ absurd h (by decide),
          fun ⟨_, _⟩ ↦ by rcases hw with rfl | rfl <;> contradiction⟩
      · simp only [Finset.filter_singleton, hw, ↓reduceIte, Finset.card_empty]
        rw [Sym2.mem_iff, not_or] at hw; exact ⟨fun _ ↦ hw, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hsing]; by_cases hwa : w = a
    · subst hwa; simp [hadj.ne]
    · by_cases hwb : w = b
      · subst hwb; simp [hadj.ne.symm]
      · simp [hwa, hwb]

private lemma even_card_filter_walkEdgeXor_edgeCut {d : ℕ} {U : Set (Fin d → ℤ)}
    [DecidablePred (· ∈ edgeCut U Uᶜ)] {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    Even ((walkEdgeXor p).filter (· ∈ edgeCut U Uᶜ)).card ↔ (u ∈ U ↔ v ∈ U) := by
  induction p with
  | nil => simp [walkEdgeXor]
  | @cons a b _ hadj _ ih =>
    rw [walkEdgeXor, even_card_filter_symmDiff, ih]
    have hcut : s(a, b) ∈ edgeCut U Uᶜ ↔ (a ∈ U ↔ b ∉ U) := by
      rw [mem_edgeCut_iff]
      refine ⟨fun ⟨_, haU, _, hbUc, _, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ ↦ hbUc, fun _ ↦ haU⟩
        · exact ⟨fun ha ↦ absurd ha hbUc, fun hb ↦ absurd haU hb⟩
      · by_cases ha : a ∈ U
        · exact ⟨a, ha, b, h.mp ha, hadj, rfl⟩
        · exact ⟨b, by_contra fun hnb ↦ ha (h.mpr hnb), a, ha, hadj.symm, Sym2.eq_swap⟩
    have hsing : Even (({s(a, b)} : Finset (Sym2 (Fin d → ℤ))).filter (· ∈ edgeCut U Uᶜ)).card ↔
        (a ∈ U ↔ b ∈ U) := by
      by_cases hc : s(a, b) ∈ edgeCut U Uᶜ
      · simp only [Finset.filter_singleton, hc, ↓reduceIte, Finset.card_singleton]
        rw [hcut] at hc; tauto
      · simp only [Finset.filter_singleton, hc, ↓reduceIte, Finset.card_empty]
        rw [hcut] at hc; exact ⟨fun _ ↦ by tauto, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hsing]; tauto

private def unitSquareWalk {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) :
    (intLatticeGraph d).Walk x x :=
  let h3 : (intLatticeGraph d).Adj (x + intAxisPoint d i 1 + intAxisPoint d j 1)
      (x + intAxisPoint d j 1) := by
    rw [show x + intAxisPoint d i 1 + intAxisPoint d j 1 =
      x + intAxisPoint d j 1 + intAxisPoint d i 1 by abel]
    exact (intLatticeGraph_adj_add_unit (x + intAxisPoint d j 1) i).symm
  Walk.cons (intLatticeGraph_adj_add_unit x i)
    (Walk.cons (intLatticeGraph_adj_add_unit _ j)
      (Walk.cons h3 (Walk.cons (intLatticeGraph_adj_add_unit x j).symm Walk.nil)))

private lemma unitSquareEdges_eq_walkEdgeXor {d : ℕ} (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j) :
    unitSquareEdges x i j hij = walkEdgeXor (unitSquareWalk x i j) := by
  let b := x + intAxisPoint d i 1; let c := b + intAxisPoint d j 1; let e := x + intAxisPoint d j 1
  have hab : x ≠ b := fun h ↦ by have := congr_fun h i; simp [b] at this
  have hbc : b ≠ c := fun h ↦ by have := congr_fun h j; simp [b, c] at this
  have hce : c ≠ e := fun h ↦ by have := congr_fun h i; simp [b, c, e] at this
  have hea : e ≠ x := fun h ↦ by have := congr_fun h j; simp [e] at this
  have hac : x ≠ c := fun h ↦ by have := congr_fun h i; simp [b, c, hij] at this
  have hbe : b ≠ e := fun h ↦ by have := congr_fun h i; simp [b, e, hij] at this
  have hne (p q r s : Fin d → ℤ) (h : (p ≠ r ∧ p ≠ s) ∨ (q ≠ r ∧ q ≠ s)) :
      s(p, q) ≠ s(r, s) := fun hEq ↦ by
    rw [Sym2.eq_iff] at hEq
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
  have hsd (a : Sym2 (Fin d → ℤ)) (S : Finset (Sym2 (Fin d → ℤ))) (ha : a ∉ S) :
      symmDiff {a} S = insert a S := by
    ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
      fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, h1 ▸ ha⟩) (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ ha (h1 ▸ h2)⟩)⟩
  have hce_ex : s(c, e) ≠ s(e, x) := hne c e e x (Or.inl ⟨hce, hac.symm⟩)
  have hbc_ce : s(b, c) ≠ s(c, e) := hne b c c e (Or.inl ⟨hbc, hbe⟩)
  have hbc_ex : s(b, c) ≠ s(e, x) := hne b c e x (Or.inl ⟨hbe, hab.symm⟩)
  have hxb_bc : s(x, b) ≠ s(b, c) := hne x b b c (Or.inl ⟨hab, hac⟩)
  have hxb_ce : s(x, b) ≠ s(c, e) := hne x b c e (Or.inl ⟨hac, hea.symm⟩)
  have hxb_ex : s(x, b) ≠ s(e, x) := hne x b e x (Or.inr ⟨hbe, hab.symm⟩)
  rw [unitSquareEdges_def]; dsimp only [unitSquareWalk, walkEdgeXor]
  change ({s(x, b), s(b, c), s(c, e), s(e, x)} : Finset (Sym2 (Fin d → ℤ))) =
    symmDiff {s(x, b)} (symmDiff {s(b, c)} (symmDiff {s(c, e)} (symmDiff {s(e, x)} ∅)))
  rw [hsd s(e, x) ∅ (Finset.notMem_empty _)]
  rw [hsd s(c, e) (insert s(e, x) ∅) (by simp [hce_ex])]
  rw [hsd s(b, c) (insert s(c, e) (insert s(e, x) ∅)) (by simp [hbc_ce, hbc_ex])]
  rw [hsd s(x, b) (insert s(b, c) (insert s(c, e) (insert s(e, x) ∅)))
    (by simp [hxb_bc, hxb_ce, hxb_ex])]
  rfl

private lemma isEvenLatticeEdgeSet_unitSquareEdges {d : ℕ} (x : Fin d → ℤ) (i j : Fin d)
    (hij : i ≠ j) : IsEvenLatticeEdgeSet (unitSquareEdges x i j hij) := by
  rw [unitSquareEdges_eq_walkEdgeXor]
  exact ⟨fun _ he ↦ (unitSquareWalk x i j).edges_subset_edgeSet (walkEdgeXor_subset_edges _ he),
    fun v ↦ (even_card_filter_walkEdgeXor_iff (unitSquareWalk x i j) v).mpr Iff.rfl⟩

private lemma coord_of_mem_unitSquareEdges {d : ℕ} {x : Fin d → ℤ} {i j : Fin d} {hij : i ≠ j}
    {e : Sym2 (Fin d → ℤ)} (he : e ∈ unitSquareEdges x i j hij) {v : Fin d → ℤ} (hv : v ∈ e)
    (t : Fin d) : v t = x t ∨ ((t = i ∨ t = j) ∧ v t = x t + 1) := by
  rw [unitSquareEdges_def] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl <;>
    (by_cases hti : t = i
     · subst hti; simp [hij]
     · by_cases htj : t = j
       · subst htj; simp [hij.symm]
       · simp [hti, htj])

private lemma exists_base_dir_of_mem_edgeSet {d : ℕ} {e : Sym2 (Fin d → ℤ)}
    (he : e ∈ (intLatticeGraph d).edgeSet) :
    ∃ (x : Fin d → ℤ) (i : Fin d), e = s(x, x + intAxisPoint d i 1) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, intLatticeGraph_adj_iff_exists_unique_coord] at he
    obtain ⟨i, heq, habs⟩ := he
    have hcases : u i - v i = 1 ∨ u i - v i = -1 := by
      simp only [← Int.natCast_natAbs] at habs; omega
    have hstep (a b : Fin d → ℤ) (h1 : ∀ j, j ≠ i → a j = b j) (h2 : a i - b i = 1) :
        a = b + intAxisPoint d i 1 := funext fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp; omega
      · simp [hk, h1 k hk]
    rcases hcases with h1 | h2
    · exact ⟨v, i, by rw [hstep u v heq h1, Sym2.eq_swap]⟩
    · exact ⟨u, i, by rw [hstep v u (fun j hj ↦ (heq j hj).symm) (by omega)]⟩

private lemma push_top_hyperplane_down {d m M : ℕ} (hm : m < d) (c : Fin d → ℤ) (a : ℤ)
    (C : Finset (Sym2 (Fin d → ℤ))) (hC : IsEvenLatticeEdgeSet C)
    (hconst : ∀ e ∈ C, ∀ v ∈ e, ∀ j : Fin d, m + 1 ≤ j.val → v j = c j)
    (hbound : ∀ e ∈ C, ∀ v ∈ e, a ≤ v ⟨m, hm⟩ ∧ v ⟨m, hm⟩ ≤ a + (M + 1 : ℕ)) :
    ∃ L : List (Finset (Sym2 (Fin d → ℤ))),
      (∀ S ∈ L, ∃ (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j), S = unitSquareEdges x i j hij) ∧
      IsEvenLatticeEdgeSet (symmDiff C (L.foldr symmDiff ∅)) ∧
      (∀ e ∈ symmDiff C (L.foldr symmDiff ∅), ∀ v ∈ e, ∀ j : Fin d, m + 1 ≤ j.val → v j = c j) ∧
      (∀ e ∈ symmDiff C (L.foldr symmDiff ∅), ∀ v ∈ e,
        a ≤ v ⟨m, hm⟩ ∧ v ⟨m, hm⟩ ≤ a + (M : ℕ)) := by
  classical
  let k : Fin d := ⟨m, hm⟩; let t : ℤ := a + (M + 1 : ℕ)
  obtain ⟨n, hn⟩ : ∃ n, (C.filter fun e ↦ ∀ v ∈ e, v k = t).card = n := ⟨_, rfl⟩
  induction n generalizing C with
  | zero =>
    have hsd0 : symmDiff C ∅ = C := by ext e; simp [Finset.mem_symmDiff]
    refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simpa [hsd0] using hC,
      by simpa [hsd0] using hconst, fun e he v hv ↦ ?_⟩
    rw [List.foldr_nil, hsd0] at he; have hb : a ≤ v k ∧ v k ≤ t := hbound e he v hv
    have hvt : v k ≠ t := fun hvt ↦ by
      have hno : ∀ e' ∈ C, ¬ (∀ u ∈ e', u k = t) := fun e' he' h' ↦ by
        have hmem : e' ∈ C.filter fun z ↦ ∀ u ∈ z, u k = t := Finset.mem_filter.mpr ⟨he', h'⟩
        have := Finset.card_pos.mpr ⟨e', hmem⟩; omega
      have hsub : C.filter (v ∈ ·) ⊆ {s(v, v + intAxisPoint d k (-1))} := fun e₁ he₁ ↦ by
        obtain ⟨he₁C, hve₁⟩ := Finset.mem_filter.mp he₁; rw [Finset.mem_singleton]
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve₁
        have hwt : w k ≠ t := fun hw ↦ hno _ he₁C fun u hu ↦ by
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
        have hadj : (intLatticeGraph d).Adj v w := hC.1 _ he₁C
        obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
        have hik : i = k := by_contra fun hne ↦ hwt (by rw [← heq k (Ne.symm hne), hvt])
        subst hik; have hwb : a ≤ w k ∧ w k ≤ t := hbound _ he₁C w (Sym2.mem_mk_right _ _)
        congr 1; ext j; by_cases hj : j = k
        · subst hj; simp only [Pi.add_apply, intAxisPoint_apply_self]
          simp only [← Int.natCast_natAbs] at habs; dsimp only [t] at hvt hwt; omega
        · simp [hj, (heq j hj).symm]
      have hle : (C.filter (v ∈ ·)).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      have hpos : 0 < (C.filter (v ∈ ·)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
      obtain ⟨r, hr⟩ := hC.2 v; omega
    dsimp only [t] at hvt hb; exact ⟨hb.1, by change v k ≤ a + (M : ℕ); omega⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (C.filter fun e ↦ ∀ v ∈ e, v k = t).card)
    obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
    obtain ⟨x, i, rfl⟩ := exists_base_dir_of_mem_edgeSet (hC.1 _ heC)
    have hxk : x k = t := het x (Sym2.mem_mk_left _ _)
    have hxik : (x + intAxisPoint d i 1) k = t := het _ (Sym2.mem_mk_right _ _)
    have hik : i ≠ k := fun hEq ↦ by subst hEq; simp [hxk] at hxik
    let x₀ := x - intAxisPoint d k 1; let S := unitSquareEdges x₀ i k hik
    have hab1 : x₀ + intAxisPoint d i 1 + intAxisPoint d k 1 = x + intAxisPoint d i 1 := by
      dsimp only [x₀]; abel
    have hab2 : x₀ + intAxisPoint d k 1 = x := by dsimp only [x₀]; abel
    have heS : s(x, x + intAxisPoint d i 1) ∈ S := by
      dsimp only [S]
      rw [unitSquareEdges_def, hab1, hab2, Sym2.eq_swap (a := x + intAxisPoint d i 1) (b := x)]
      simp
    have hS_other : ∀ e' ∈ S, e' ≠ s(x, x + intAxisPoint d i 1) → ∃ v ∈ e', v k = t - 1 := by
      intro e' he' hne; dsimp only [S] at he'; rw [unitSquareEdges_def, hab1, hab2] at he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl | rfl
      · exact ⟨x₀, Sym2.mem_mk_left _ _, by simp [x₀, hxk]⟩
      · exact ⟨x₀ + intAxisPoint d i 1, Sym2.mem_mk_left _ _, by simp [x₀, hik.symm, hxk]⟩
      · exact False.elim (hne Sym2.eq_swap)
      · exact ⟨x₀, Sym2.mem_mk_right _ _, by simp [x₀, hxk]⟩
    let C' := symmDiff C S
    have hC'_const : ∀ e' ∈ C', ∀ v ∈ e', ∀ j : Fin d, m + 1 ≤ j.val → v j = c j :=
      fun e' he' v hv j hj ↦ (Finset.mem_symmDiff.mp he').elim (fun h1 ↦ hconst e' h1.1 v hv j hj)
        fun h2 ↦ by
          have hjk : j ≠ k := fun h ↦ by subst h; simp [k] at hj
          have hji : j ≠ i := fun hEq ↦ by
            subst hEq; have h1 := hconst _ heC x (Sym2.mem_mk_left _ _) j hj
            have h2' := hconst _ heC (x + intAxisPoint d j 1) (Sym2.mem_mk_right _ _) j hj
            simp [h1] at h2'
          rcases coord_of_mem_unitSquareEdges h2.1 hv j with h | ⟨h | h, _⟩
          · simp [h, x₀, hjk, hconst _ heC x (Sym2.mem_mk_left _ _) j hj]
          · exact absurd h hji
          · exact absurd h hjk
    have hC'_bound : ∀ e' ∈ C', ∀ v ∈ e', a ≤ v k ∧ v k ≤ t := fun e' he' v hv ↦
      (Finset.mem_symmDiff.mp he').elim (fun h1 ↦ hbound e' h1.1 v hv) fun h2 ↦ by
        rcases coord_of_mem_unitSquareEdges h2.1 hv k with h | ⟨_, h⟩ <;>
          (simp [x₀, hxk] at h; dsimp only [t] at h ⊢; omega)
    have hfilt_eq : (C'.filter fun e' ↦ ∀ v ∈ e', v k = t) =
        (C.filter fun e' ↦ ∀ v ∈ e', v k = t).erase s(x, x + intAxisPoint d i 1) := by
      ext e'; simp only [C', Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_erase]
      refine ⟨fun ⟨h, h'⟩ ↦ ?_, fun ⟨hne, hC', h'⟩ ↦ ?_⟩
      · rcases h with ⟨hC', hnS⟩ | ⟨hS', _⟩
        · exact ⟨fun hEq ↦ hnS (hEq ▸ heS), hC', h'⟩
        · have hne : e' ≠ s(x, x + intAxisPoint d i 1) := fun hEq ↦ by subst hEq; contradiction
          obtain ⟨v, _, _⟩ := hS_other e' hS' hne; have := h' v ‹_›; omega
      · refine ⟨Or.inl ⟨hC', fun hS' ↦ ?_⟩, h'⟩
        obtain ⟨v, _, _⟩ := hS_other e' hS' hne; have := h' v ‹_›; omega
    obtain ⟨L', hL'sq, h1, h2, h3⟩ := ih C'
      (isEvenLatticeEdgeSet_symmDiff hC (isEvenLatticeEdgeSet_unitSquareEdges x₀ i k hik))
      hC'_const hC'_bound (by rw [hfilt_eq, Finset.card_erase_of_mem he, hn]; omega)
    refine ⟨S :: L', fun T hT ↦ (List.mem_cons.mp hT).elim
        (fun h ↦ h ▸ ⟨x₀, i, k, hik, rfl⟩) (hL'sq T),
      by rwa [List.foldr_cons, ← symmDiff_assoc],
      by rwa [List.foldr_cons, ← symmDiff_assoc],
      by rwa [List.foldr_cons, ← symmDiff_assoc]⟩

private lemma exists_unitSquare_list_of_const_above {d : ℕ} :
    ∀ (m : ℕ), m ≤ d → ∀ (c : Fin d → ℤ) (C : Finset (Sym2 (Fin d → ℤ))),
      IsEvenLatticeEdgeSet C →
      (∀ e ∈ C, ∀ v ∈ e, ∀ j : Fin d, m ≤ j.val → v j = c j) →
      ∃ L : List (Finset (Sym2 (Fin d → ℤ))),
        (∀ S ∈ L, ∃ (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j), S = unitSquareEdges x i j hij) ∧
        symmDiff C (L.foldr symmDiff ∅) = ∅ := by
  intro m; induction m with
  | zero =>
    intro _ c C hC hconst
    refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
    ext e; simp only [List.foldr_nil, Finset.mem_symmDiff, Finset.notMem_empty, not_false_eq_true,
      and_true, false_and, or_false, iff_false]
    intro he; obtain ⟨x, i, rfl⟩ := exists_base_dir_of_mem_edgeSet (hC.1 e he)
    have hx0 := hconst _ he x (Sym2.mem_mk_left _ _) i (Nat.zero_le _)
    have hx1 := hconst _ he (x + intAxisPoint d i 1) (Sym2.mem_mk_right _ _) i (Nat.zero_le _)
    simp [hx0] at hx1
  | succ m ih =>
    intro hm c C hC hconst
    let k : Fin d := ⟨m, hm⟩
    let B : ℕ := C.sup fun e ↦
      Sym2.lift ⟨fun u v ↦ max (u k).natAbs (v k).natAbs, fun _ _ ↦ max_comm _ _⟩ e
    let a : ℤ := -(B : ℤ)
    suffices hstep : ∀ (M : ℕ) (C : Finset (Sym2 (Fin d → ℤ))),
        IsEvenLatticeEdgeSet C →
        (∀ e ∈ C, ∀ v ∈ e, ∀ j : Fin d, m + 1 ≤ j.val → v j = c j) →
        (∀ e ∈ C, ∀ v ∈ e, a ≤ v k ∧ v k ≤ a + (M : ℕ)) →
        ∃ L : List (Finset (Sym2 (Fin d → ℤ))),
          (∀ S ∈ L, ∃ (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j),
            S = unitSquareEdges x i j hij) ∧ symmDiff C (L.foldr symmDiff ∅) = ∅ by
      refine hstep (2 * B) C hC hconst fun e he v hv ↦ ?_
      have hle : Sym2.lift ⟨fun u v ↦ max (u k).natAbs (v k).natAbs,
          fun _ _ ↦ max_comm _ _⟩ e ≤ B := Finset.le_sup he
      induction e using Sym2.ind with
      | _ u w =>
        simp only [Sym2.lift_mk] at hle; rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> (dsimp only [a]; omega)
    intro M; induction M with
    | zero =>
      intro C hC hconst hbound
      refine ih (Nat.le_of_succ_le hm) (Function.update c k a) C hC fun e he v hv j hj ↦ ?_
      by_cases hjm : j.val = m
      · have hjk : j = k := Fin.ext hjm; subst hjk; have := hbound e he v hv; simp; omega
      · have hjk : j ≠ k := fun h ↦ hjm (congrArg Fin.val h)
        simp [hjk, hconst e he v hv j (by omega)]
    | succ M ihM =>
      intro C hC hconst hbound
      obtain ⟨L₁, hL₁sq, hC₁even, hC₁const, hC₁bound⟩ :=
        push_top_hyperplane_down hm c a C hC hconst hbound
      obtain ⟨L₂, hL₂sq, hC₂eq⟩ :=
        ihM (symmDiff C (L₁.foldr symmDiff ∅)) hC₁even hC₁const hC₁bound
      have hfold_app : ∀ l₁ l₂ : List (Finset (Sym2 (Fin d → ℤ))),
          (l₁ ++ l₂).foldr symmDiff ∅ = symmDiff (l₁.foldr symmDiff ∅) (l₂.foldr symmDiff ∅) := by
        intro l₁ l₂; induction l₁ with
        | nil => simp [symmDiff_def]
        | cons s l₁ ihl => simp [ihl, symmDiff_assoc]
      refine ⟨L₁ ++ L₂, fun S hS ↦ (List.mem_append.mp hS).elim (hL₁sq S) (hL₂sq S), ?_⟩
      rw [hfold_app, ← symmDiff_assoc, hC₂eq]

/-- **Unit-Square Cycle-Space Generation over $\mathbb{F}_2$**: every finite set $C$ of edges of
`SimpleGraph.intLatticeGraph` $d$ whose vertex degrees are all even equals the symmetric difference
of a finite list of unit-square edge sets `unitSquareEdges x i j hij`. -/
theorem exists_unitSquare_symmDiff_of_even_edges {d : ℕ} (C : Finset (Sym2 (Fin d → ℤ)))
    (hE : ∀ e ∈ C, e ∈ (intLatticeGraph d).edgeSet)
    (heven : ∀ v : Fin d → ℤ, Even (C.filter (v ∈ ·)).card) :
    ∃ L : List (Finset (Sym2 (Fin d → ℤ))),
      (∀ S ∈ L, ∃ (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j), S = unitSquareEdges x i j hij) ∧
      C = L.foldr symmDiff ∅ := by
  obtain ⟨L, hLsq, hempty⟩ := exists_unitSquare_list_of_const_above d le_rfl 0 C ⟨hE, heven⟩
    (fun _ _ _ _ j hj ↦ absurd hj (not_le_of_gt j.isLt))
  exact ⟨L, hLsq, symmDiff_eq_bot.mp hempty⟩

/-- **Timár's (2013) / Deuschel–Pisztora (1996) Boundary Connectivity Theorem (Complementary
Form)**: if both $U$ and $U^c$ induce preconnected subgraphs of `SimpleGraph.intLatticeGraph` $d$,
then $\partial_{U^c} U$ induces a preconnected subgraph of `Combinatorics.Grid.intStarGraph` $d$. -/
theorem isPreconnected_intStarGraph_outerVertexBoundary_compl {d : ℕ} {U : Set (Fin d → ℤ)}
    (hU : ((intLatticeGraph d).induce U).Preconnected)
    (hUc : ((intLatticeGraph d).induce Uᶜ).Preconnected) :
    ((intStarGraph d).induce (outerVertexBoundary U Uᶜ)).Preconnected := by
  classical
  let G_B := (intStarGraph d).induce (outerVertexBoundary U Uᶜ)
  intro ⟨v₁, hv₁B⟩ ⟨v₂, hv₂B⟩
  let A : Set (Sym2 (Fin d → ℤ)) :=
    {e | ∃ (u : Fin d → ℤ) (hu : u ∈ U) (v : Fin d → ℤ) (hv : v ∈ Uᶜ)
      (h : (intLatticeGraph d).Adj u v), e = s(u, v) ∧
      G_B.Reachable ⟨v₁, hv₁B⟩ ⟨v, hv, u, hu, h⟩}
  have hsq_even : ∀ (x : Fin d → ℤ) (i j : Fin d) (hij : i ≠ j),
      Even ((unitSquareEdges x i j hij).filter (· ∈ A)).card := fun x i j hij ↦ by
    by_cases hhit : ∃ e ∈ unitSquareEdges x i j hij, e ∈ A
    · obtain ⟨e₀, he₀S, u₀, hu₀U, v₀, hv₀Uc, hadj₀, rfl, hreach₀⟩ := hhit
      have hfilt_eq : (unitSquareEdges x i j hij).filter (· ∈ A) =
          (unitSquareEdges x i j hij).filter (· ∈ edgeCut U Uᶜ) := by
        ext e; simp only [Finset.mem_filter]
        refine and_congr_right fun heS ↦ ⟨fun ⟨u, hu, v, hv, h, hEq, _⟩ ↦ ⟨u, hu, v, hv, h, hEq⟩,
          fun ⟨u, huU, v, hvUc, hadj, hEq⟩ ↦ ?_⟩
        subst hEq; refine ⟨u, huU, v, hvUc, hadj, rfl, hreach₀.trans ?_⟩
        by_cases hvv : v₀ = v
        · subst hvv; exact Reachable.rfl
        · have hle : intLInfDist v₀ v ≤ 1 := intLInfDist_le_iff.mpr fun t ↦ by
            rcases coord_of_mem_unitSquareEdges he₀S (Sym2.mem_mk_right _ _) t with h1 | ⟨_, h1⟩
            · rcases coord_of_mem_unitSquareEdges heS (Sym2.mem_mk_right _ _) t with
                h2 | ⟨_, h2⟩ <;> (rw [h1, h2]; omega)
            · rcases coord_of_mem_unitSquareEdges heS (Sym2.mem_mk_right _ _) t with
                h2 | ⟨_, h2⟩ <;> (rw [h1, h2]; omega)
          have hne0 : intLInfDist v₀ v ≠ 0 := fun h ↦ hvv (intLInfDist_eq_zero_iff.mp h)
          exact Adj.reachable (show G_B.Adj ⟨v₀, hv₀Uc, u₀, hu₀U, hadj₀⟩ ⟨v, hvUc, u, huU, hadj⟩
            from by change intLInfDist v₀ v = 1; omega)
      rw [hfilt_eq, unitSquareEdges_eq_walkEdgeXor]
      exact (even_card_filter_walkEdgeXor_edgeCut (unitSquareWalk x i j)).mpr Iff.rfl
    · push Not at hhit; rw [Finset.filter_eq_empty_iff.mpr hhit]; simp
  obtain ⟨hv₁Uc, u₁, hu₁U, hadj₁⟩ := hv₁B; obtain ⟨hv₂Uc, u₂, hu₂U, hadj₂⟩ := hv₂B
  by_contra hnotReach
  obtain ⟨pU⟩ := hU ⟨u₂, hu₂U⟩ ⟨u₁, hu₁U⟩; obtain ⟨pV⟩ := hUc ⟨v₁, hv₁Uc⟩ ⟨v₂, hv₂Uc⟩
  let wU : (intLatticeGraph d).Walk u₂ u₁ := pU.map (Embedding.induce U).toHom
  let wV : (intLatticeGraph d).Walk v₁ v₂ := pV.map (Embedding.induce Uᶜ).toHom
  let w : (intLatticeGraph d).Walk u₁ u₁ := Walk.cons hadj₁ (wV.append (Walk.cons hadj₂.symm wU))
  let C := walkEdgeXor w
  obtain ⟨L, hLsq, hCeq⟩ := exists_unitSquare_symmDiff_of_even_edges C
    (fun _ he ↦ w.edges_subset_edgeSet (walkEdgeXor_subset_edges w he))
    (fun v ↦ (even_card_filter_walkEdgeXor_iff w v).mpr Iff.rfl)
  have hCA_even : Even (C.filter (· ∈ A)).card := by
    rw [hCeq]
    refine even_card_filter_foldr_symmDiff L (· ∈ A) fun S hS ↦ ?_
    obtain ⟨x, i, j, hij, rfl⟩ := hLsq S hS; exact hsq_even x i j hij
  have hA_e1 : s(u₁, v₁) ∈ A := ⟨u₁, hu₁U, v₁, hv₁Uc, hadj₁, rfl, Reachable.rfl⟩
  have hrest_notA : ∀ e ∈ walkEdgeXor (wV.append (Walk.cons hadj₂.symm wU)), e ∉ A := by
    intro e he ⟨u, huU, v, hvUc, _, hEq, hreach⟩
    have he_edges := walkEdgeXor_subset_edges _ he
    rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he_edges
    rcases he_edges with h1 | hEq2 | h2
    · have hu_supp : u ∈ (pV.map (Embedding.induce Uᶜ).toHom).support :=
        Walk.fst_mem_support_of_mem_edges wV (hEq ▸ h1)
      rw [Walk.support_map, List.mem_map] at hu_supp
      obtain ⟨⟨_, hxUc⟩, _, rfl⟩ := hu_supp; exact hxUc huU
    · rw [hEq2, Sym2.eq_swap, Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnotReach hreach
      · exact hvUc hu₂U
    · have hv_supp : v ∈ (pU.map (Embedding.induce U).toHom).support :=
        Walk.fst_mem_support_of_mem_edges wU (by rw [← Sym2.eq_swap, ← hEq]; exact h2)
      rw [Walk.support_map, List.mem_map] at hv_supp
      obtain ⟨⟨_, hxU⟩, _, rfl⟩ := hv_supp; exact hvUc hxU
  have hCA_eq : C.filter (· ∈ A) = {s(u₁, v₁)} := by
    ext e
    simp only [C, w, walkEdgeXor, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    refine ⟨fun ⟨h, heA⟩ ↦ h.elim (·.1) fun ⟨heR, _⟩ ↦ False.elim (hrest_notA e heR heA), ?_⟩
    rintro rfl; exact ⟨Or.inl ⟨rfl, fun heR ↦ hrest_notA _ heR hA_e1⟩, hA_e1⟩
  rw [hCA_eq, Finset.card_singleton] at hCA_even; exact absurd hCA_even (by decide)

/-- **Timár's (2013) / Deuschel–Pisztora (1996) Boundary Connectivity Theorem**: if
$U, V \subseteq \mathbb{Z}^d$ are disjoint sets whose induced subgraphs in
`SimpleGraph.intLatticeGraph` $d$ are preconnected, and $V$ is a union of connected components of
$U^c$ (every lattice neighbor of $V$ lies in $U \cup V$; without this closure hypothesis a U-shaped
path in $\mathbb{Z}^2$ touching $\{0\}$ at $(\pm 1, 0)$ gives a counterexample), then
$\partial_V U$ induces a preconnected subgraph of `Combinatorics.Grid.intStarGraph` $d$. -/
theorem isPreconnected_intStarGraph_outerVertexBoundary {d : ℕ} {U V : Set (Fin d → ℤ)}
    (hdisj : Disjoint U V)
    (hU : ((intLatticeGraph d).induce U).Preconnected)
    (hV : ((intLatticeGraph d).induce V).Preconnected)
    (hclosed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V) :
    ((intStarGraph d).induce (outerVertexBoundary U V)).Preconnected := by
  by_cases hUempty : U = ∅
  · subst hUempty; rintro ⟨_, _, _, hu, _⟩; exact False.elim hu
  · obtain ⟨u₀, hu₀U⟩ := Set.ne_empty_iff_nonempty.mp hUempty
    have hUsub : U ⊆ Vᶜ := fun _ hz ↦ Set.disjoint_left.mp hdisj hz
    have hVc_pre : ((intLatticeGraph d).induce Vᶜ).Preconnected := by
      have hreach_u0 : ∀ x (hx : x ∈ Vᶜ),
          ((intLatticeGraph d).induce Vᶜ).Reachable ⟨x, hx⟩ ⟨u₀, hUsub hu₀U⟩ := by
        intro x hx; obtain ⟨w⟩ := (connected_intLatticeGraph d) x u₀
        suffices ∀ {a b : Fin d → ℤ} (p : (intLatticeGraph d).Walk a b) (ha : a ∈ Vᶜ),
            b ∈ U → ((intLatticeGraph d).induce Vᶜ).Reachable ⟨a, ha⟩ ⟨u₀, hUsub hu₀U⟩ from
          this w hx hu₀U
        intro a b p ha hb; induction p with
        | nil => exact (hU ⟨_, hb⟩ ⟨u₀, hu₀U⟩).map (induceMono hUsub)
        | @cons a c _ hadj _ ih =>
          by_cases hcV : c ∈ V
          · exact (hclosed hcV hadj.symm).elim
              (fun haU ↦ (hU ⟨a, haU⟩ ⟨u₀, hu₀U⟩).map (induceMono hUsub))
              (fun haV ↦ False.elim (ha haV))
          · exact (Adj.reachable (show ((intLatticeGraph d).induce Vᶜ).Adj
                ⟨a, ha⟩ ⟨c, hcV⟩ from hadj)).trans (ih hcV hb)
      intro x y; exact (hreach_u0 x.val x.property).trans (hreach_u0 y.val y.property).symm
    have hbdry_eq : outerVertexBoundary U V = outerVertexBoundary Vᶜ (Vᶜ)ᶜ := by
      ext v; simp only [mem_outerVertexBoundary_iff, compl_compl]
      refine and_congr_right fun hvV ↦ ⟨fun ⟨u, huU, hadj⟩ ↦ ⟨u, hUsub huU, hadj⟩, ?_⟩
      rintro ⟨w, hwVc, hadj⟩
      exact (hclosed hvV hadj.symm).elim (fun hwU ↦ ⟨w, hwU, hadj⟩)
        (fun hwV ↦ False.elim (hwVc hwV))
    rw [hbdry_eq]
    have hV_cc : ((intLatticeGraph d).induce (Vᶜ)ᶜ).Preconnected := by rwa [compl_compl]
    exact isPreconnected_intStarGraph_outerVertexBoundary_compl hVc_pre hV_cc

end TimarBoundaryConnectivity

section GreedySeparatedSubset

/-- **Greedy $R$-Separated Subset Extraction**: for every $d, R \in \mathbb{N}$ and finite
$S \subseteq \mathbb{Z}^d$, there exists $T \subseteq S$ whose distinct elements have $\ell_\infty$
distance strictly greater than $R$ and satisfy $|S| \le (2R + 1)^d |T|$. -/
theorem exists_separated_subset_of_finset {d : ℕ} (R : ℕ) (S : Finset (Fin d → ℤ)) :
    ∃ T ⊆ S,
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → R < intLInfDist x y) ∧
      S.card ≤ (2 * R + 1) ^ d * T.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, S.card = n := ⟨S.card, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨x, hxS⟩ := hS; let S' := S \ intLInfBall x R
      have hS'_lt : S'.card < n := hn ▸ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨x, hxS, fun hx' ↦ (Finset.mem_sdiff.mp hx').2 (self_mem_intLInfBall x R)⟩)
      obtain ⟨T', hT'S', hT'sep, hT'card⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨insert x T', Finset.insert_subset hxS (hT'S'.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro a ha b hb hab; rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact False.elim (hab rfl)
        · have hbnot := (Finset.mem_sdiff.mp (hT'S' hb')).2; rw [mem_intLInfBall] at hbnot; omega
        · have hanot := (Finset.mem_sdiff.mp (hT'S' ha')).2
          rw [mem_intLInfBall, intLInfDist_comm] at hanot; omega
        · exact hT'sep a ha' b hb' hab
      · have hxnotT' : x ∉ T' := fun hx ↦
          (Finset.mem_sdiff.mp (hT'S' hx)).2 (self_mem_intLInfBall x R)
        rw [Finset.card_insert_of_notMem hxnotT', Nat.mul_add, Nat.mul_one]
        have hcov : S ⊆ S' ∪ intLInfBall x R := fun y hy ↦
          if hyB : y ∈ intLInfBall x R then Finset.mem_union_right _ hyB
          else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyB⟩)
        calc
          S.card ≤ (S' ∪ intLInfBall x R).card := Finset.card_le_card hcov
          _ ≤ S'.card + (intLInfBall x R).card := Finset.card_union_le _ _
          _ ≤ (2 * R + 1) ^ d * T'.card + (2 * R + 1) ^ d := by
              rw [card_intLInfBall]; exact Nat.add_le_add_right hT'card _
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      exact ⟨∅, Finset.Subset.refl _, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩

end GreedySeparatedSubset

section StarLatticeAnimalCount

private lemma exists_surj_closedWalk_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ w : T.Walk r r, w.length = 2 * (Fintype.card V - 1) ∧ ∀ v : V, v ∈ w.support := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card V = k := ⟨Fintype.card V, rfl⟩
  induction k generalizing V with
  | zero => exfalso; have := Fintype.card_pos_iff.mpr ⟨r⟩; omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨Walk.nil, by simp [hk], fun v ↦ ?_⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [Subsingleton.elim v r]; exact Walk.start_mem_support _
    | succ k =>
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u₁, u₂, hne, hd₁, hd₂⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨v, hvr, hdv⟩ : ∃ v : V, v ≠ r ∧ T.degree v = 1 :=
        if h1 : u₁ = r then ⟨u₂, fun h2 ↦ hne (h1.trans h2.symm), hd₂⟩ else ⟨u₁, h1, hd₁⟩
      obtain ⟨u, hadj_vu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdv
      let T' := T.induce ({v}ᶜ : Set V)
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdv,
          fun _ c hc ↦ hT.isAcyclic (c.map (Embedding.induce (G := T) ({v}ᶜ : Set V)).toHom)
            (hc.map (Embedding.induce (G := T) ({v}ᶜ : Set V)).injective)⟩
      have hcard' : Fintype.card ({v}ᶜ : Set V) = k + 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase v)
          (fun _ ↦ by simp [Set.mem_compl_iff, Set.mem_singleton_iff]),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hk]; omega
      let r' : ({v}ᶜ : Set V) := ⟨r, Set.mem_compl_singleton_iff.mpr hvr.symm⟩
      let u' : ({v}ᶜ : Set V) := ⟨u, Set.mem_compl_singleton_iff.mpr hadj_vu.ne.symm⟩
      obtain ⟨w', hw'_len, hw'_supp⟩ := ih hT'_tree r' hcard'
      let p₁ := w'.takeUntil u' (hw'_supp u'); let p₂ := w'.dropUntil u' (hw'_supp u')
      have hspec : p₁.append p₂ = w' := Walk.take_spec w' (hw'_supp u')
      have hlen_add : p₁.length + p₂.length = w'.length := by rw [← Walk.length_append, hspec]
      let emb : T' →g T := (Embedding.induce (G := T) ({v}ᶜ : Set V)).toHom
      let detour : T.Walk u u := Walk.cons hadj_vu.symm (Walk.cons hadj_vu Walk.nil)
      let q₁ : T.Walk r u := p₁.map emb; let q₂ : T.Walk u r := p₂.map emb
      refine ⟨q₁.append (detour.append q₂), ?_, fun x ↦ ?_⟩
      · rw [Walk.length_append, Walk.length_append,
          show q₁.length = p₁.length from Walk.length_map emb p₁,
          show q₂.length = p₂.length from Walk.length_map emb p₂,
          show detour.length = 2 from rfl, hk]; omega
      · by_cases hxv : x = v
        · subst hxv; rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
          exact Or.inr (Or.inl (List.mem_cons_of_mem u List.mem_cons_self))
        · let x' : ({v}ᶜ : Set V) := ⟨x, Set.mem_compl_singleton_iff.mpr hxv⟩
          have hx'_supp : x' ∈ (p₁.append p₂).support := hspec ▸ hw'_supp x'
          rw [Walk.mem_support_append_iff] at hx'_supp
          rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
          rcases hx'_supp with h1 | h2
          · exact Or.inl (by rw [show q₁.support = (p₁.map emb).support from rfl,
              Walk.support_map, List.mem_map]; exact ⟨x', h1, rfl⟩)
          · exact Or.inr (Or.inr (by rw [show q₂.support = (p₂.map emb).support from rfl,
              Walk.support_map, List.mem_map]; exact ⟨x', h2, rfl⟩))

/-- **Star-Connected Lattice Animal Counting Bound**: for every dimension $d \in \mathbb{N}$, root
vertex $x_0 \in \mathbb{Z}^d$, and size $k \in \mathbb{N}$, the number of $k$-element
`intStarGraph`-preconnected finite subsets of $\mathbb{Z}^d$ containing $x_0$ is at most
$(3^{2d})^k$. -/
theorem card_starConnected_finset_le {d : ℕ} (x₀ : Fin d → ℤ) (k : ℕ) :
    Nat.card {S : Finset (Fin d → ℤ) //
      x₀ ∈ S ∧ S.card = k ∧ ((intStarGraph d).induce (S : Set (Fin d → ℤ))).Preconnected} ≤
      (3 ^ (2 * d)) ^ k := by
  classical
  let Animals := {S : Finset (Fin d → ℤ) //
    x₀ ∈ S ∧ S.card = k ∧ ((intStarGraph d).induce (S : Set (Fin d → ℤ))).Preconnected}
  let W := (intStarGraph d).finsetRootedWalkLength (2 * (k - 1)) x₀
  have hex : ∀ S : Animals, ∃ p ∈ W, p.2.support.toFinset = S.val := by
    rintro ⟨S, hx₀, hcard, hpre⟩
    have hconn : ((intStarGraph d).induce (S : Set (Fin d → ℤ))).Connected :=
      { preconnected := hpre, nonempty := ⟨⟨x₀, hx₀⟩⟩ }
    obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
    obtain ⟨wT, hwT_len, hwT_supp⟩ := exists_surj_closedWalk_of_isTree hTtree ⟨x₀, hx₀⟩
    rw [show Fintype.card (S : Set (Fin d → ℤ)) = k by simpa using hcard] at hwT_len
    let f : T →g intStarGraph d :=
      (Embedding.induce (S : Set (Fin d → ℤ))).toHom.comp (Hom.ofLE hTle)
    refine ⟨⟨x₀, wT.map f⟩, mem_finsetRootedWalkLength.mpr ?_, ?_⟩
    · change (wT.map f).length = 2 * (k - 1); rw [Walk.length_map, hwT_len]
    · ext y; change y ∈ (wT.map f).support.toFinset ↔ y ∈ S
      rw [List.mem_toFinset, Walk.support_map, List.mem_map]
      exact ⟨fun ⟨⟨_, hzS⟩, _, hEq⟩ ↦ hEq ▸ hzS, fun hyS ↦ ⟨⟨y, hyS⟩, hwT_supp ⟨y, hyS⟩, rfl⟩⟩
  let φ : Animals → W := fun S ↦ ⟨(hex S).choose, (hex S).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ hEq ↦ Subtype.ext <| by
    have hch : (hex S₁).choose = (hex S₂).choose := congrArg Subtype.val hEq
    rw [← (hex S₁).choose_spec.2, hch, (hex S₂).choose_spec.2]
  have : Finite Animals := Finite.of_injective φ hφ_inj
  calc
    Nat.card Animals ≤ W.card := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective φ hφ_inj
    _ ≤ (3 ^ d) ^ (2 * (k - 1)) := card_finsetRootedWalkLength_le (intStarGraph d)
      (fun v ↦ by rw [intStarGraph_neighborFinset, card_intStarNeighbors]; exact Nat.sub_le _ _)
      (2 * (k - 1)) x₀
    _ = (3 ^ (2 * d)) ^ (k - 1) := by
        rw [← pow_mul, ← pow_mul, show d * (2 * (k - 1)) = 2 * d * (k - 1) by
          rw [mul_comm d, mul_assoc, mul_comm (k - 1) d, mul_assoc]]
    _ ≤ (3 ^ (2 * d)) ^ k :=
        Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 3)) (Nat.sub_le k 1)

end StarLatticeAnimalCount

section AnnulusBlockingSurface

private lemma reachable_induce_of_walk_mem {V : Type*} {G : SimpleGraph V} {A : Set V}
    (S : Set V) {a b : A} (p : (G.induce A).Walk a b) (hS : ∀ z ∈ p.support, z.val ∈ S) :
    (G.induce S).Reachable ⟨a.val, hS a (Walk.start_mem_support p)⟩
      ⟨b.val, hS b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y _ hadj _ ih =>
    exact (Adj.reachable (show (G.induce S).Adj ⟨x.val, hS x (Walk.start_mem_support _)⟩
      ⟨y.val, hS y (by simp)⟩ from hadj)).trans (ih fun w hw ↦ hS w (List.mem_cons_of_mem x hw))

private lemma preconnected_induce_intLInfBall_zero {d : ℕ} (m : ℕ) :
    ((intLatticeGraph d).induce
      (intLInfBall (0 : Fin d → ℤ) m : Set (Fin d → ℤ))).Preconnected := by
  let B₁ : Set (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) m : Set (Fin d → ℤ))
  have hreach0 : ∀ x (hx : x ∈ B₁),
      ((intLatticeGraph d).induce B₁).Reachable ⟨x, hx⟩ ⟨0, self_mem_intLInfBall 0 m⟩ := by
    intro x hx; obtain ⟨n, hn⟩ : ∃ n, intL1Norm x = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hx0 : x = 0
      · subst hx0; exact Reachable.rfl
      · obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ 0 := by
          by_contra h; push Not at h; exact hx0 (funext h)
        let step : ℤ := if 0 < x i then -1 else 1
        let x' := Function.update x i (x i + step)
        have hx'B₁ : x' ∈ B₁ := by
          simp only [B₁, Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left,
            intLInfNorm_le_iff] at hx ⊢
          intro j; by_cases hj : j = i
          · subst hj; have := hx j; simp only [x', Function.update_self, step]; split_ifs <;> omega
          · simpa [x', hj] using hx j
        have hadj : ((intLatticeGraph d).induce B₁).Adj ⟨x, hx⟩ ⟨x', hx'B₁⟩ := by
          rw [comap_adj, Function.Embedding.coe_subtype,
            intLatticeGraph_adj_iff_exists_unique_coord]
          refine ⟨i, fun j hj ↦ by simp [x', hj], ?_⟩
          simp only [x', Function.update_self, step, ← Int.natCast_natAbs]; split_ifs <;> omega
        have hlt : intL1Norm x' < n := hn ▸ Finset.sum_lt_sum (fun j _ ↦ by
            by_cases hj : j = i
            · subst hj; simp only [x', Function.update_self, step]; split_ifs <;> omega
            · simp [x', hj])
          ⟨i, Finset.mem_univ i, by simp only [x', Function.update_self, step]; split_ifs <;> omega⟩
        exact hadj.reachable.trans (ih (intL1Norm x') hlt x' hx'B₁ rfl)
  intro x y; exact (hreach0 x.val x.property).trans (hreach0 y.val y.property).symm

/-- **Annulus Open Blocking Surface Lemma**: for $d \ge 2$, $m > 0$, and any site configuration
$\xi : \mathbb{Z}^d \to \mathrm{Bool}$, if there is no `SimpleGraph.intLatticeGraph`-walk from
$B^\infty_m(0)$ to $S^\infty_{2m}(0)$ whose vertices outside $B^\infty_m(0)$ all lie in
$B^\infty_{2m}(0)$ and satisfy $\xi(w) = \mathrm{false}$, then there exists a finite
`intStarGraph`-preconnected blocking surface
$W \subseteq B^\infty_{2m}(0) \setminus B^\infty_m(0)$ on which $\xi \equiv \mathrm{true}$ and
which intersects every `intLatticeGraph`-walk from $B^\infty_m(0)$ to $S^\infty_{2m}(0)$. -/
theorem exists_starConnected_blocking_surface {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (ξ : (Fin d → ℤ) → Bool)
    (hno : ¬ ∃ (u v : Fin d → ℤ) (w : (intLatticeGraph d).Walk u v),
      u ∈ intLInfBall (0 : Fin d → ℤ) m ∧ v ∈ intLInfSphere (0 : Fin d → ℤ) (2 * m) ∧
      ∀ x ∈ w.support, x ∉ intLInfBall (0 : Fin d → ℤ) m →
        x ∈ intLInfBall (0 : Fin d → ℤ) (2 * m) ∧ ξ x = false) :
    ∃ W : Finset (Fin d → ℤ),
      W ⊆ intLInfBall (0 : Fin d → ℤ) (2 * m) \ intLInfBall (0 : Fin d → ℤ) m ∧
      (∀ w ∈ W, ξ w = true) ∧
      ((intStarGraph d).induce (W : Set (Fin d → ℤ))).Preconnected ∧
      ∀ (u v : Fin d → ℤ) (w : (intLatticeGraph d).Walk u v),
        u ∈ intLInfBall (0 : Fin d → ℤ) m → v ∈ intLInfSphere (0 : Fin d → ℤ) (2 * m) →
        ∃ x ∈ w.support, x ∈ W := by
  classical
  let B₁ : Set (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) m : Set (Fin d → ℤ))
  let B₂ : Set (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) (2 * m) : Set (Fin d → ℤ))
  let S₂ : Set (Fin d → ℤ) := (intLInfSphere (0 : Fin d → ℤ) (2 * m) : Set (Fin d → ℤ))
  let A := B₁ ∪ {x ∈ B₂ | ξ x = false}
  let U : Set (Fin d → ℤ) :=
    {x | ∃ hx : x ∈ A, ∃ u₀ : Fin d → ℤ, ∃ hu₀ : u₀ ∈ B₁,
      ((intLatticeGraph d).induce A).Reachable ⟨u₀, Or.inl hu₀⟩ ⟨x, hx⟩}
  have hB₁_sub_U : B₁ ⊆ U := fun u hu ↦ ⟨Or.inl hu, u, hu, Reachable.rfl⟩
  have hU_sub_B₂ : U ⊆ B₂ := fun _ ⟨hxA, _⟩ ↦
    hxA.elim (fun hx₁ ↦ intLInfBall_mono (0 : Fin d → ℤ) (by omega) hx₁) (·.1)
  have hU_disj_S₂ : Disjoint U S₂ := Set.disjoint_left.mpr fun v ⟨_, u₀, hu₀B₁, ⟨p⟩⟩ hvS₂ ↦ hno <|
    ⟨u₀, v, p.map (Embedding.induce A).toHom, hu₀B₁, hvS₂, fun x hxsupp hxnotB₁ ↦ by
      have hxsupp' : x ∈ (Walk.map (Embedding.induce A).toHom p).support := hxsupp
      rw [Walk.support_map, List.mem_map] at hxsupp'
      obtain ⟨⟨_, hzA⟩, _, rfl⟩ := hxsupp'
      exact hzA.elim (fun hz₁ ↦ False.elim (hxnotB₁ hz₁)) id⟩
  have hU_pre : ((intLatticeGraph d).induce U).Preconnected := by
    have hreach0 : ∀ x (hx : x ∈ U),
        ((intLatticeGraph d).induce U).Reachable ⟨0, hB₁_sub_U (self_mem_intLInfBall 0 m)⟩
          ⟨x, hx⟩ := fun _ ⟨_, u₀, hu₀B₁, ⟨p⟩⟩ ↦
      ((preconnected_induce_intLInfBall_zero m ⟨0, self_mem_intLInfBall 0 m⟩ ⟨u₀, hu₀B₁⟩).map
        (induceMono hB₁_sub_U)).trans (reachable_induce_of_walk_mem U p fun z hz ↦
          ⟨z.property, u₀, hu₀B₁, ⟨p.takeUntil z hz⟩⟩)
    intro x y; exact (hreach0 x.val x.property).symm.trans (hreach0 y.val y.property)
  let v₀ := intAxisPoint d ⟨0, by omega⟩ ((2 * m : ℕ) : ℤ)
  have hv₀S₂ : v₀ ∈ S₂ := intAxisPoint_mem_intLInfSphere d ⟨0, by omega⟩ (2 * m)
  have hv₀Uc : v₀ ∈ Uᶜ := Set.disjoint_right.mp hU_disj_S₂ hv₀S₂
  let V : Set (Fin d → ℤ) :=
    {y | ∃ hy : y ∈ Uᶜ, ((intLatticeGraph d).induce Uᶜ).Reachable ⟨v₀, hv₀Uc⟩ ⟨y, hy⟩}
  have hdisj_UV : Disjoint U V := Set.disjoint_left.mpr fun _ hxU ⟨hxUc, _⟩ ↦ hxUc hxU
  have hV_closed : ∀ ⦃v w : Fin d → ℤ⦄, v ∈ V → (intLatticeGraph d).Adj v w → w ∈ U ∨ w ∈ V :=
    fun v w ⟨hvUc, hreach⟩ hadj ↦ if hwU : w ∈ U then Or.inl hwU else
      Or.inr ⟨hwU, hreach.trans (Adj.reachable (show ((intLatticeGraph d).induce Uᶜ).Adj
        ⟨v, hvUc⟩ ⟨w, hwU⟩ from hadj))⟩
  have hV_pre : ((intLatticeGraph d).induce V).Preconnected := by
    have hreach_v0 : ∀ y (hy : y ∈ V),
        ((intLatticeGraph d).induce V).Reachable ⟨v₀, hv₀Uc, Reachable.rfl⟩ ⟨y, hy⟩ :=
      fun _ ⟨_, ⟨p⟩⟩ ↦ reachable_induce_of_walk_mem V p fun z hz ↦ ⟨z.property, ⟨p.takeUntil z hz⟩⟩
    intro x y; exact (hreach_v0 x.val x.property).symm.trans (hreach_v0 y.val y.property)
  have hS₂_sub_V : S₂ ⊆ V := by
    have hS₂_conn := (isVertexConnected_two_induce_intLInfSphere hd (by omega : 1 ≤ 2 * m)
      (0 : Fin d → ℤ)).connected (by decide)
    have hsub : S₂ ⊆ Uᶜ := fun _ hz ↦ Set.disjoint_right.mp hU_disj_S₂ hz
    exact fun y hyS₂ ↦ ⟨hsub hyS₂,
      (hS₂_conn.preconnected ⟨v₀, hv₀S₂⟩ ⟨y, hyS₂⟩).map (induceMono hsub)⟩
  have hbdry_sub : outerVertexBoundary U V ⊆ (intLInfBall (0 : Fin d → ℤ) (2 * m) \
      intLInfBall (0 : Fin d → ℤ) m : Finset (Fin d → ℤ)) := by
    intro w ⟨hwV, u, huU, hadj⟩
    have hw_notB₁ : w ∉ intLInfBall (0 : Fin d → ℤ) m :=
      fun h ↦ Set.disjoint_right.mp hdisj_UV hwV (hB₁_sub_U h)
    have hu_lt : intLInfDist (0 : Fin d → ℤ) u < 2 * m := by
      have hle := mem_intLInfBall.mp (hU_sub_B₂ huU)
      have hne : intLInfDist (0 : Fin d → ℤ) u ≠ 2 * m := fun hEq ↦
        Set.disjoint_left.mp hU_disj_S₂ huU (mem_intLInfSphere.mpr hEq)
      omega
    have := intLInfDist_le_add_one_of_adj (0 : Fin d → ℤ) hadj.symm
    exact Finset.mem_sdiff.mpr ⟨mem_intLInfBall.mpr (by omega), hw_notB₁⟩
  let W := (intLInfBall (0 : Fin d → ℤ) (2 * m) \ intLInfBall (0 : Fin d → ℤ) m).filter
    (· ∈ outerVertexBoundary U V)
  have hW_coe : (W : Set (Fin d → ℤ)) = outerVertexBoundary U V := by
    ext w; simp only [W, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbdry_sub h, h⟩⟩
  refine ⟨W, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro w hwW
    obtain ⟨hwV, u, huU, hadj⟩ := show w ∈ outerVertexBoundary U V from hW_coe ▸ hwW
    have hw_B₂ : w ∈ B₂ := (Finset.mem_sdiff.mp (hbdry_sub ⟨hwV, u, huU, hadj⟩)).1
    cases hξ : ξ w
    · exfalso; obtain ⟨huA, u₀, hu₀B₁, hreach⟩ := huU
      exact Set.disjoint_right.mp hdisj_UV hwV ⟨Or.inr ⟨hw_B₂, hξ⟩, u₀, hu₀B₁, hreach.trans
        (Adj.reachable (show ((intLatticeGraph d).induce A).Adj
          ⟨u, huA⟩ ⟨w, Or.inr ⟨hw_B₂, hξ⟩⟩ from hadj))⟩
    · rfl
  · rw [hW_coe]
    exact isPreconnected_intStarGraph_outerVertexBoundary hdisj_UV hU_pre hV_pre hV_closed
  · intro u v w huB₁ hvS₂
    suffices ∀ {a b : Fin d → ℤ} (p : (intLatticeGraph d).Walk a b),
        a ∈ V → b ∈ U → ∃ x ∈ p.support, x ∈ outerVertexBoundary U V by
      obtain ⟨x, hxsupp, hxB⟩ := this w.reverse (hS₂_sub_V hvS₂) (hB₁_sub_U huB₁)
      exact ⟨x, by rwa [Walk.support_reverse, List.mem_reverse] at hxsupp,
        by rw [← Finset.mem_coe, hW_coe]; exact hxB⟩
    intro a b p haV hbU; induction p with
    | nil => exact False.elim (Set.disjoint_left.mp hdisj_UV hbU haV)
    | @cons a c _ hadj _ ih =>
      rcases hV_closed haV hadj with hcU | hcV
      · exact ⟨a, Walk.start_mem_support _, haV, c, hcU, hadj.symm⟩
      · obtain ⟨x, hx, hxB⟩ := ih hcV hbU; exact ⟨x, List.mem_cons_of_mem a hx, hxB⟩

end AnnulusBlockingSurface

section SharpnessWitness

/-- **Non-Vacuity & Sharpness Witness on $\mathbb{Z}^2$**: for $U = \{0\} \subseteq \mathbb{Z}^2$
and $V = \{0\}^c$, both $U$ and $V$ induce preconnected subgraphs of
`SimpleGraph.intLatticeGraph 2`, so $\partial_{U^c} U = \{\pm e_0, \pm e_1\}$ is
`intStarGraph 2`-preconnected, yet NOT `intLatticeGraph 2`-preconnected. -/
theorem witness_outerVertexBoundary_starConnected_not_latticeConnected :
    let U : Set (Fin 2 → ℤ) := {0}
    ((intLatticeGraph 2).induce U).Preconnected ∧
    ((intLatticeGraph 2).induce Uᶜ).Preconnected ∧
    ((intStarGraph 2).induce (outerVertexBoundary U Uᶜ)).Preconnected ∧
    ¬ ((intLatticeGraph 2).induce (outerVertexBoundary U Uᶜ)).Preconnected := by
  intro U; let Uc := Uᶜ; let e₀ := intAxisPoint 2 0 1
  have hU : ((intLatticeGraph 2).induce U).Preconnected := by
    rintro ⟨_, hx⟩ ⟨_, hy⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy
    exact Reachable.rfl
  have hax_mem : ∀ r : ℕ, 1 ≤ r → intAxisPoint 2 0 (r : ℤ) ∈ Uc := fun r hr h ↦ by
    have := congr_fun (Set.mem_singleton_iff.mp h) 0; simp at this; omega
  have hUc : ((intLatticeGraph 2).induce Uc).Preconnected := by
    have haxis : ∀ r : ℕ, (hr : 1 ≤ r) → ((intLatticeGraph 2).induce Uc).Reachable
        ⟨intAxisPoint 2 0 (r : ℤ), hax_mem r hr⟩ ⟨e₀, hax_mem 1 le_rfl⟩ := by
      intro r hr; induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => exact Reachable.rfl
        | succ r =>
          have hadj_uc : ((intLatticeGraph 2).induce Uc).Adj
              ⟨_, hax_mem (r + 2) (by omega)⟩ ⟨_, hax_mem (r + 1) (by omega)⟩ := by
            rw [comap_adj, Function.Embedding.coe_subtype,
              intLatticeGraph_adj_iff_exists_unique_coord]
            exact ⟨0, fun j hj ↦ by simp [hj], by
              simp only [intAxisPoint_apply_self, ← Int.natCast_natAbs]; omega⟩
          exact hadj_uc.reachable.trans (ih (Nat.succ_pos r))
    have hreach : ∀ x (hx : x ∈ Uc),
        ((intLatticeGraph 2).induce Uc).Reachable ⟨x, hx⟩ ⟨e₀, hax_mem 1 le_rfl⟩ := by
      intro x hx; let r := intLInfNorm x
      have hr : 1 ≤ r := by
        have h0 : intLInfNorm x ≠ 0 := fun h ↦ hx (intLInfNorm_eq_zero_iff.mp h); omega
      let Sr : Set (Fin 2 → ℤ) := (intLInfSphere (0 : Fin 2 → ℤ) r : Set (Fin 2 → ℤ))
      have hSr_sub : Sr ⊆ Uc := fun z hz h0 ↦ by
        rw [Set.mem_singleton_iff] at h0; subst h0
        have := mem_intLInfSphere.mp hz; simp at this; omega
      have hSr_conn := (isVertexConnected_two_induce_intLInfSphere le_rfl hr
        (0 : Fin 2 → ℤ)).connected (by decide)
      exact ((hSr_conn.preconnected ⟨x, mem_intLInfSphere.mpr (by rw [intLInfDist_zero_left])⟩
        ⟨intAxisPoint 2 0 (r : ℤ), intAxisPoint_mem_intLInfSphere 2 0 r⟩).map
        (induceMono hSr_sub)).trans (haxis r hr)
    intro x y; exact (hreach x.val x.property).trans (hreach y.val y.property).symm
  refine ⟨hU, hUc, isPreconnected_intStarGraph_outerVertexBoundary_compl hU hUc, fun hlat ↦ ?_⟩
  let e₁ := intAxisPoint 2 1 1
  have he₀B : e₀ ∈ outerVertexBoundary U Uᶜ :=
    ⟨hax_mem 1 le_rfl, 0, Set.mem_singleton 0,
      by simpa [e₀] using intLatticeGraph_adj_add_unit (0 : Fin 2 → ℤ) 0⟩
  have he₁B : e₁ ∈ outerVertexBoundary U Uᶜ :=
    ⟨fun h ↦ by have := congr_fun (Set.mem_singleton_iff.mp h) 1; simp [e₁] at this,
      0, Set.mem_singleton 0, by simpa [e₁] using intLatticeGraph_adj_add_unit (0 : Fin 2 → ℤ) 1⟩
  have hne01 : (⟨e₀, he₀B⟩ : outerVertexBoundary U Uᶜ) ≠ ⟨e₁, he₁B⟩ := fun h ↦ by
    have := congr_fun (congrArg Subtype.val h) 0; simp [e₀, e₁] at this
  obtain ⟨p⟩ := hlat ⟨e₀, he₀B⟩ ⟨e₁, he₁B⟩
  have hadj : (intLatticeGraph 2).Adj e₀ p.snd.val := p.adj_snd (fun h ↦ hne01 (Walk.Nil.eq h))
  have hw_norm : intL1Dist (0 : Fin 2 → ℤ) p.snd.val = 1 := by
    obtain ⟨_, u, hu, hadj_u⟩ := p.snd.property; rw [Set.mem_singleton_iff] at hu; subst hu
    exact intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj_u
  have hdiff := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin 2 → ℤ) hadj
  rw [show intL1Dist (0 : Fin 2 → ℤ) e₀ = 1 by simp [e₀], hw_norm] at hdiff; simp at hdiff

end SharpnessWitness

end Combinatorics.Grid
