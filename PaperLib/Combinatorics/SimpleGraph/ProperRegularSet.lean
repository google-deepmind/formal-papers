module

public import PaperLib.Combinatorics.Domination.RegularSet
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Proper Regular Sets in Simple Graphs

This module develops the general theory of proper (nonempty, non-full) `(a, b)`-regular sets in
simple graphs (`SimpleGraph.IsProperRegularSet` and `SimpleGraph.HasProperRegularSet`), building on
`SimpleGraph.IsRegularSet` from `PaperLib.Combinatorics.Domination.RegularSet`:

1. **Definitions and core API**: `SimpleGraph.IsProperRegularSet`,
   `SimpleGraph.HasProperRegularSet`, `isProperRegularSet_def`, `isProperRegularSet_iff`,
   `hasProperRegularSet_def`, `hasProperRegularSet_iff`, `IsProperRegularSet.isRegularSet`,
   `isProperRegularSet_iff_ncard_of_locallyFinite`, `isProperRegularSet_iff_ncard`,
   `isProperRegularSet_iff_finset`, nonemptiness/properness projections, and graph-isomorphism
   invariance (`Iso.isProperRegularSet_iff`, `Iso.hasProperRegularSet_iff`).
2. **Regular graphs, complement duality, and double counting**: parameter bounds
   `IsProperRegularSet.le_degree_left` / `IsProperRegularSet.le_degree_right`, complement duality
   for natural parameters (`IsRegularOfDegree.isProperRegularSet_compl`,
   `IsRegularOfDegree.hasProperRegularSet_iff_compl`) and arbitrary integer parameters
   (`IsRegularOfDegree.exists_isProperRegularSet_int_iff_compl`), the finite double-counting
   identity `(C.ncard : ℤ) * ((d : ℤ) + b - a) = (b : ℤ) * (Nat.card V : ℤ)`
   (`IsProperRegularSet.ncard_mul_eq` and `Finset`-card counterpart
   `IsProperRegularSet.card_mul_eq`), and nonexistence for `(d, b)` (`0 < b`), `(a, 0)` (`a < d`),
   and connected `(a, 0)`-regular sets.
3. **Bipartition bridge**: correspondence between proper `(0, d)`-regular sets and bipartitions
   `(C, Cᶜ)` on `d`-regular graphs (`IsProperRegularSet.isBipartiteWith`,
   `IsRegularOfDegree.isProperRegularSet_zero_self_iff_isBipartiteWith`,
   `IsRegularOfDegree.hasProperRegularSet_zero_self_iff_isBipartite`, and
   `IsRegularOfDegree.not_hasProperRegularSet_zero_self_of_not_isBipartite`).
4. **Concrete witnesses**: positive `(0, 2)`-regular set `{0, 2}` on `cycleGraph 4` and
   nonexistence of a proper `(0, 2)`-regular set on `cycleGraph 5`.

## Main declarations

* `SimpleGraph.IsProperRegularSet`, `SimpleGraph.HasProperRegularSet`
* `SimpleGraph.isProperRegularSet_def`, `SimpleGraph.isProperRegularSet_iff`,
  `SimpleGraph.hasProperRegularSet_def`, `SimpleGraph.hasProperRegularSet_iff`,
  `SimpleGraph.isProperRegularSet_iff_ncard_of_locallyFinite`,
  `SimpleGraph.isProperRegularSet_iff_ncard`, `SimpleGraph.isProperRegularSet_iff_finset`
* `SimpleGraph.IsProperRegularSet.isRegularSet`,
  `SimpleGraph.IsProperRegularSet.nonempty`, `SimpleGraph.IsProperRegularSet.ne_univ`,
  `SimpleGraph.IsProperRegularSet.compl_nonempty`, `SimpleGraph.IsProperRegularSet.compl_ne_univ`,
  `SimpleGraph.IsProperRegularSet.ncard_inter_mem`,
  `SimpleGraph.IsProperRegularSet.ncard_inter_notMem`
* `SimpleGraph.Iso.isProperRegularSet_iff`, `SimpleGraph.Iso.hasProperRegularSet_iff`
* `SimpleGraph.IsProperRegularSet.le_degree_left`,
  `SimpleGraph.IsProperRegularSet.le_degree_right`
* `SimpleGraph.IsRegularOfDegree.isProperRegularSet_compl`,
  `SimpleGraph.IsRegularOfDegree.hasProperRegularSet_iff_compl`,
  `SimpleGraph.IsRegularOfDegree.exists_isProperRegularSet_int_iff_compl`
* `SimpleGraph.IsProperRegularSet.card_mul_eq`, `SimpleGraph.IsProperRegularSet.ncard_mul_eq`
* `SimpleGraph.IsRegularOfDegree.not_hasProperRegularSet_degree_of_pos`,
  `SimpleGraph.IsRegularOfDegree.not_hasProperRegularSet_zero_of_lt`,
  `SimpleGraph.Connected.not_hasProperRegularSet_zero`
* `SimpleGraph.IsProperRegularSet.isBipartiteWith`,
  `SimpleGraph.IsRegularOfDegree.isProperRegularSet_zero_self_iff_isBipartiteWith`,
  `SimpleGraph.IsRegularOfDegree.hasProperRegularSet_zero_self_iff_isBipartite`,
  `SimpleGraph.IsRegularOfDegree.not_hasProperRegularSet_zero_self_of_not_isBipartite`
* `SimpleGraph.isProperRegularSet_cycleGraph_four_zero_two`,
  `SimpleGraph.hasProperRegularSet_cycleGraph_four_zero_two`,
  `SimpleGraph.not_hasProperRegularSet_cycleGraph_five_zero_two`

## References

* A. Abdollahi, J. Bagherian, F. Jafari, M. Khatami, Z. Shokoohi, et al., *Existence of regular
  sets in circulant quartic graphs: a complete characterization*, arXiv:2609.09414 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Proper Regular Sets, Projections, Finset Characterization, and Isomorphism Invariance -/

section ProperRegularSetAPI

variable {V W : Type*}

/-- A subset `C : Set V` is a proper `(a, b)`-regular set in `G` if `G.IsRegularSet a b C` and `C`
is nonempty and proper (`C ≠ Set.univ`). -/
def IsProperRegularSet (G : SimpleGraph V) (a b : ℕ) (C : Set V) : Prop :=
  G.IsRegularSet a b C ∧ C.Nonempty ∧ C ≠ Set.univ

/-- A simple graph `G` admits a proper `(a, b)`-regular set if there exists `C : Set V` such that
`G.IsProperRegularSet a b C`. -/
def HasProperRegularSet (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ C : Set V, G.IsProperRegularSet a b C

/-- Definitional unfolding of `SimpleGraph.IsProperRegularSet`. -/
theorem isProperRegularSet_def (G : SimpleGraph V) (a b : ℕ) (C : Set V) :
    G.IsProperRegularSet a b C = (G.IsRegularSet a b C ∧ C.Nonempty ∧ C ≠ Set.univ) := rfl

/-- Characterization of `SimpleGraph.IsProperRegularSet` unfolding its conjuncts. -/
@[simp, grind =]
theorem isProperRegularSet_iff {G : SimpleGraph V} {a b : ℕ} {C : Set V} :
    G.IsProperRegularSet a b C ↔ G.IsRegularSet a b C ∧ C.Nonempty ∧ C ≠ Set.univ := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.HasProperRegularSet`. -/
theorem hasProperRegularSet_def (G : SimpleGraph V) (a b : ℕ) :
    G.HasProperRegularSet a b = ∃ C : Set V, G.IsProperRegularSet a b C := rfl

/-- Characterization of `SimpleGraph.HasProperRegularSet` as existence of a proper
`(a, b)`-regular set. -/
@[simp, grind =]
theorem hasProperRegularSet_iff {G : SimpleGraph V} {a b : ℕ} :
    G.HasProperRegularSet a b ↔ ∃ C : Set V, G.IsProperRegularSet a b C := Iff.rfl

/-- Every proper `(a, b)`-regular set is an `(a, b)`-regular set. -/
theorem IsProperRegularSet.isRegularSet {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) : G.IsRegularSet a b C := h.1

/-- A proper `(a, b)`-regular set is nonempty. -/
theorem IsProperRegularSet.nonempty {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) : C.Nonempty := h.2.1

/-- A proper `(a, b)`-regular set is not all of `Set.univ`. -/
theorem IsProperRegularSet.ne_univ {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) : C ≠ Set.univ := h.2.2

/-- The complement of a proper `(a, b)`-regular set is nonempty. -/
theorem IsProperRegularSet.compl_nonempty {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) : Cᶜ.Nonempty :=
  Set.nonempty_compl.mpr h.ne_univ

/-- The complement of a proper `(a, b)`-regular set is not all of `Set.univ`. -/
theorem IsProperRegularSet.compl_ne_univ {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) : Cᶜ ≠ Set.univ :=
  Set.ne_univ_iff_exists_notMem _ |>.mpr (let ⟨v, hv⟩ := h.nonempty; ⟨v, by simp [hv]⟩)

/-- Every vertex in a proper `(a, b)`-regular set `C` has `(G.neighborSet v ∩ C).ncard = a`. -/
theorem IsProperRegularSet.ncard_inter_mem {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) {v : V} (hv : v ∈ C) :
    (G.neighborSet v ∩ C).ncard = a := h.isRegularSet.ncard_inter_mem hv

/-- Every vertex outside a proper `(a, b)`-regular set `C` has
`(G.neighborSet v ∩ C).ncard = b`. -/
theorem IsProperRegularSet.ncard_inter_notMem {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsProperRegularSet a b C) {v : V} (hv : v ∉ C) :
    (G.neighborSet v ∩ C).ncard = b := h.isRegularSet.ncard_inter_notMem hv

/-- Characterization of `SimpleGraph.IsProperRegularSet` via `Set.ncard` on a locally finite
graph. -/
theorem isProperRegularSet_iff_ncard_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    {a b : ℕ} {C : Set V} :
    G.IsProperRegularSet a b C ↔
      C.Nonempty ∧ C ≠ Set.univ ∧
        (∀ v ∈ C, (G.neighborSet v ∩ C).ncard = a) ∧
        (∀ v ∉ C, (G.neighborSet v ∩ C).ncard = b) := by
  rw [isProperRegularSet_iff, isRegularSet_iff_ncard_of_locallyFinite]
  tauto

/-- Characterization of `SimpleGraph.IsProperRegularSet` via `Set.ncard` on a finite vertex
type. -/
theorem isProperRegularSet_iff_ncard [Finite V] {G : SimpleGraph V}
    {a b : ℕ} {C : Set V} :
    G.IsProperRegularSet a b C ↔
      C.Nonempty ∧ C ≠ Set.univ ∧
        (∀ v ∈ C, (G.neighborSet v ∩ C).ncard = a) ∧
        (∀ v ∉ C, (G.neighborSet v ∩ C).ncard = b) := by
  rw [isProperRegularSet_iff, isRegularSet_iff_ncard]
  tauto

/-- Characterization of `SimpleGraph.IsProperRegularSet` on a finite `Fintype` vertex type via
`Finset.card` of `G.neighborFinset v ∩ C`. -/
theorem isProperRegularSet_iff_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} {C : Finset V} :
    G.IsProperRegularSet a b (C : Set V) ↔
      C.Nonempty ∧ C ≠ Finset.univ ∧
        (∀ v ∈ C, #(G.neighborFinset v ∩ C) = a) ∧
        (∀ v ∉ C, #(G.neighborFinset v ∩ C) = b) := by
  have hcard : ∀ v : V, (G.neighborSet v ∩ (C : Set V)).ncard = #(G.neighborFinset v ∩ C) :=
    fun v ↦ by
      rw [← Set.ncard_coe_finset (G.neighborFinset v ∩ C), Finset.coe_inter, G.coe_neighborFinset v]
  simp only [isProperRegularSet_iff_ncard, Finset.coe_nonempty, ne_eq, ← Finset.coe_univ,
    Finset.coe_inj, Finset.mem_coe, hcard]

/-- Graph isomorphism preserves proper `(a, b)`-regularity under vertex image. -/
theorem Iso.isProperRegularSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b : ℕ} {C : Set V} :
    H.IsProperRegularSet a b (e '' C) ↔ G.IsProperRegularSet a b C := by
  have huniv : e '' C = Set.univ ↔ C = Set.univ := by
    constructor
    · intro h
      ext v
      simp only [Set.mem_univ, iff_true]
      exact (e.injective.mem_set_image).mp (h ▸ Set.mem_univ (e v))
    · rintro rfl
      rw [Set.image_univ]
      exact Set.range_eq_univ.mpr fun w ↦ ⟨e.symm w, e.apply_symm_apply w⟩
  exact and_congr e.isRegularSet_image_iff (and_congr Set.image_nonempty (not_congr huniv))

/-- Graph isomorphism preserves existence of a proper `(a, b)`-regular set. -/
theorem Iso.hasProperRegularSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b : ℕ} :
    G.HasProperRegularSet a b ↔ H.HasProperRegularSet a b := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨e '' C, e.isProperRegularSet_iff.mpr hC⟩
  · rintro ⟨D, hD⟩
    exact ⟨e.symm '' D, e.symm.isProperRegularSet_iff.mpr hD⟩

end ProperRegularSetAPI

/-! ### 2. Regular Graphs, Complement Duality, Bounds, and Double Counting -/

section RegularDegree

variable {V : Type*}

private lemma ncard_neighborSet_inter_add_compl (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (C : Set V) :
    (G.neighborSet v ∩ C).ncard + (G.neighborSet v ∩ Cᶜ).ncard = G.degree v := by
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  rw [← G.ncard_neighborSet v, ← Set.sdiff_eq,
    Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ hfin]

/-- In a locally finite `d`-regular graph, any proper `(a, b)`-regular set satisfies `a ≤ d`. -/
theorem IsProperRegularSet.le_degree_left {G : SimpleGraph V} [G.LocallyFinite] {d a b : ℕ}
    {C : Set V} (h : G.IsProperRegularSet a b C) (hreg : G.IsRegularOfDegree d) : a ≤ d :=
  h.isRegularSet.le_of_isRegularOfDegree hreg h.nonempty

/-- In a locally finite `d`-regular graph, any proper `(a, b)`-regular set satisfies `b ≤ d`. -/
theorem IsProperRegularSet.le_degree_right {G : SimpleGraph V} [G.LocallyFinite] {d a b : ℕ}
    {C : Set V} (h : G.IsProperRegularSet a b C) (hreg : G.IsRegularOfDegree d) : b ≤ d := by
  obtain ⟨v, hv⟩ := h.compl_nonempty
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  calc b = (G.neighborSet v ∩ C).ncard := (h.ncard_inter_notMem hv).symm
    _ ≤ (G.neighborSet v).ncard := Set.ncard_inter_le_ncard_left _ _ hfin
    _ = G.degree v := G.ncard_neighborSet v
    _ = d := hreg v

/-- Complement duality for proper `(a, b)`-regular sets in a locally finite `d`-regular graph: if
`C` is proper `(a, b)`-regular, then `Cᶜ` is proper `(d - b, d - a)`-regular. -/
theorem IsRegularOfDegree.isProperRegularSet_compl {G : SimpleGraph V} [G.LocallyFinite]
    {d a b : ℕ} {C : Set V} (hreg : G.IsRegularOfDegree d) (h : G.IsProperRegularSet a b C) :
    G.IsProperRegularSet (d - b) (d - a) Cᶜ := by
  rw [isProperRegularSet_iff_ncard_of_locallyFinite]
  refine ⟨h.compl_nonempty, h.compl_ne_univ, ?_, ?_⟩
  · intro v hv
    have hsum := ncard_neighborSet_inter_add_compl G v C
    rw [hreg v, h.ncard_inter_notMem hv] at hsum
    omega
  · intro v hv
    have hvC : v ∈ C := by simpa using hv
    have hsum := ncard_neighborSet_inter_add_compl G v C
    rw [hreg v, h.ncard_inter_mem hvC] at hsum
    omega

/-- Complement duality for `SimpleGraph.HasProperRegularSet` in a locally finite `d`-regular graph
when `a ≤ d` and `b ≤ d`. -/
theorem IsRegularOfDegree.hasProperRegularSet_iff_compl {G : SimpleGraph V} [G.LocallyFinite]
    {d a b : ℕ} (hreg : G.IsRegularOfDegree d) (ha : a ≤ d) (hb : b ≤ d) :
    G.HasProperRegularSet a b ↔ G.HasProperRegularSet (d - b) (d - a) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨Cᶜ, hreg.isProperRegularSet_compl hC⟩
  · rintro ⟨C, hC⟩
    have hC' := hreg.isProperRegularSet_compl hC
    rw [Nat.sub_sub_self ha, Nat.sub_sub_self hb] at hC'
    exact ⟨Cᶜ, hC'⟩

/-- Integer-parameter complement duality in a locally finite `d`-regular graph, holding for
arbitrary `a b : ℤ` without inequality side conditions. -/
theorem IsRegularOfDegree.exists_isProperRegularSet_int_iff_compl {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℤ) :
    (∃ C : Set V, C.Nonempty ∧ C ≠ Set.univ ∧
      (∀ v ∈ C, ((G.neighborSet v ∩ C).ncard : ℤ) = a) ∧
      (∀ v ∉ C, ((G.neighborSet v ∩ C).ncard : ℤ) = b)) ↔
    (∃ C : Set V, C.Nonempty ∧ C ≠ Set.univ ∧
      (∀ v ∈ C, ((G.neighborSet v ∩ C).ncard : ℤ) = (d : ℤ) - b) ∧
      (∀ v ∉ C, ((G.neighborSet v ∩ C).ncard : ℤ) = (d : ℤ) - a)) := by
  have hstep : ∀ {p q : ℤ},
      (∃ C : Set V, C.Nonempty ∧ C ≠ Set.univ ∧
        (∀ v ∈ C, ((G.neighborSet v ∩ C).ncard : ℤ) = p) ∧
        (∀ v ∉ C, ((G.neighborSet v ∩ C).ncard : ℤ) = q)) →
      (∃ C : Set V, C.Nonempty ∧ C ≠ Set.univ ∧
        (∀ v ∈ C, ((G.neighborSet v ∩ C).ncard : ℤ) = (d : ℤ) - q) ∧
        (∀ v ∉ C, ((G.neighborSet v ∩ C).ncard : ℤ) = (d : ℤ) - p)) := by
    rintro p q ⟨C, hne, hnu, hmem, hnmem⟩
    refine ⟨Cᶜ, Set.nonempty_compl.mpr hnu,
      Set.ne_univ_iff_exists_notMem _ |>.mpr (let ⟨v, hv⟩ := hne; ⟨v, by simp [hv]⟩), ?_, ?_⟩
    · intro v hv
      have hsum : ((G.neighborSet v ∩ C).ncard : ℤ) + ((G.neighborSet v ∩ Cᶜ).ncard : ℤ) = d := by
        exact_mod_cast (ncard_neighborSet_inter_add_compl G v C).trans (hreg v)
      rw [hnmem v hv] at hsum
      omega
    · intro v hv
      have hvC : v ∈ C := by simpa using hv
      have hsum : ((G.neighborSet v ∩ C).ncard : ℤ) + ((G.neighborSet v ∩ Cᶜ).ncard : ℤ) = d := by
        exact_mod_cast (ncard_neighborSet_inter_add_compl G v C).trans (hreg v)
      rw [hmem v hvC] at hsum
      omega
  refine ⟨hstep, fun h ↦ ?_⟩
  have hback := hstep h
  simpa only [sub_sub_cancel] using hback

/-- Finite double-counting identity (`Finset.card` version): if `C : Finset V` is proper
`(a, b)`-regular in a finite `d`-regular graph `G`, then
`(C.card : ℤ) * ((d : ℤ) + b - a) = (b : ℤ) * (Fintype.card V : ℤ)`. -/
theorem IsProperRegularSet.card_mul_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d a b : ℕ} {C : Finset V}
    (h : G.IsProperRegularSet a b (C : Set V)) (hreg : G.IsRegularOfDegree d) :
    (C.card : ℤ) * ((d : ℤ) + b - a) = (b : ℤ) * (Fintype.card V : ℤ) := by
  classical
  have hfin := isProperRegularSet_iff_finset.mp h
  have hmem := hfin.2.2.1
  have hnmem := hfin.2.2.2
  have h_lhs : ∑ u : V, #(G.neighborFinset u ∩ C) = C.card * d := by
    have hfilter : ∀ u : V, G.neighborFinset u ∩ C = C.filter (G.Adj u ·) := fun u ↦ by
      ext v
      simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    have hboole : ∀ u : V, #(G.neighborFinset u ∩ C) = ∑ v ∈ C, if G.Adj u v then 1 else 0 :=
      fun u ↦ by rw [hfilter u, Finset.card_filter]
    simp_rw [hboole]
    rw [Finset.sum_comm]
    calc ∑ v ∈ C, ∑ u : V, (if G.Adj u v then 1 else 0)
        = ∑ v ∈ C, ∑ u : V, (if G.Adj v u then 1 else 0) :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm]
      _ = ∑ v ∈ C, #(G.neighborFinset v) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [← Finset.card_filter]
            congr 1
            ext u
            simp [mem_neighborFinset]
      _ = ∑ _v ∈ C, d := Finset.sum_congr rfl fun v _ ↦ by
            rw [G.card_neighborFinset_eq_degree v, hreg v]
      _ = C.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have h_rhs : ∑ u : V, #(G.neighborFinset u ∩ C) =
      C.card * a + (Fintype.card V - C.card) * b := by
    rw [← Finset.sum_add_sum_compl C (fun u ↦ #(G.neighborFinset u ∩ C))]
    have hs1 : ∑ u ∈ C, #(G.neighborFinset u ∩ C) = C.card * a := by
      calc ∑ u ∈ C, #(G.neighborFinset u ∩ C)
          = ∑ _u ∈ C, a := Finset.sum_congr rfl fun u hu ↦ hmem u hu
        _ = C.card * a := by rw [Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ u ∈ Cᶜ, #(G.neighborFinset u ∩ C) = (Fintype.card V - C.card) * b := by
      calc ∑ u ∈ Cᶜ, #(G.neighborFinset u ∩ C)
          = ∑ _u ∈ Cᶜ, b := Finset.sum_congr rfl fun u hu ↦
              hnmem u (Finset.mem_compl.mp hu)
        _ = Cᶜ.card * b := by rw [Finset.sum_const, smul_eq_mul]
        _ = (Fintype.card V - C.card) * b := by rw [Finset.card_compl]
    rw [hs1, hs2]
  have heq : C.card * d = C.card * a + (Fintype.card V - C.card) * b := h_lhs.symm.trans h_rhs
  have hle : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have heq_z : (C.card : ℤ) * d = (C.card : ℤ) * a + ((Fintype.card V : ℤ) - C.card) * b := by
    have hcast := congrArg (Nat.cast (R := ℤ)) heq
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle] using hcast
  calc (C.card : ℤ) * ((d : ℤ) + b - a)
      = (C.card : ℤ) * d + (C.card : ℤ) * b - (C.card : ℤ) * a := by
        rw [mul_sub, mul_add]
    _ = ((C.card : ℤ) * a + ((Fintype.card V : ℤ) - C.card) * b) +
          (C.card : ℤ) * b - (C.card : ℤ) * a := by rw [heq_z]
    _ = ((Fintype.card V : ℤ) - C.card) * b + (C.card : ℤ) * b := by omega
    _ = (b : ℤ) * (Fintype.card V : ℤ) := by
        rw [sub_mul, sub_add_cancel, mul_comm]

/-- Finite double-counting identity (`Set.ncard` version): if `C : Set V` is proper
`(a, b)`-regular in a finite `d`-regular graph `G`, then
`(C.ncard : ℤ) * ((d : ℤ) + b - a) = (b : ℤ) * (Nat.card V : ℤ)`. -/
theorem IsProperRegularSet.ncard_mul_eq [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d a b : ℕ} {C : Set V} (h : G.IsProperRegularSet a b C) (hreg : G.IsRegularOfDegree d) :
    (C.ncard : ℤ) * ((d : ℤ) + b - a) = (b : ℤ) * (Nat.card V : ℤ) := by
  classical
  cases nonempty_fintype V
  let Cfin : Finset V := (Set.toFinite C).toFinset
  have hCcoe : (Cfin : Set V) = C := Set.Finite.coe_toFinset _
  have hC : G.IsProperRegularSet a b (Cfin : Set V) := by rwa [hCcoe]
  have hid := IsProperRegularSet.card_mul_eq (d := d) hC fun v ↦ by
    convert hreg v
  have hcard : Cfin.card = C.ncard := by
    rw [← Set.ncard_coe_finset, hCcoe]
  rwa [hcard, ← Nat.card_eq_fintype_card] at hid

/-- A locally finite `d`-regular graph admits no proper `(d, b)`-regular set for `0 < b`. -/
theorem IsRegularOfDegree.not_hasProperRegularSet_degree_of_pos {G : SimpleGraph V}
    [G.LocallyFinite] {d b : ℕ} (hreg : G.IsRegularOfDegree d) (hb : 0 < b) :
    ¬ G.HasProperRegularSet d b := by
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ := hC.compl_nonempty
  have hne : (G.neighborSet v ∩ C).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hC.ncard_inter_notMem hv]
    exact hb.ne'
  obtain ⟨u, huv, huC⟩ := hne
  have hvu : v ∈ G.neighborSet u ∩ Cᶜ :=
    ⟨(G.mem_neighborSet u v).mpr ((G.mem_neighborSet v u).mp huv).symm, hv⟩
  have hpos : 0 < (G.neighborSet u ∩ Cᶜ).ncard :=
    (Set.ncard_pos ((Set.toFinite (G.neighborSet u)).subset Set.inter_subset_left)).mpr ⟨v, hvu⟩
  have hsum := ncard_neighborSet_inter_add_compl G u C
  rw [hreg u, hC.ncard_inter_mem huC] at hsum
  omega

/-- A locally finite `d`-regular graph admits no proper `(a, 0)`-regular set for `a < d`. -/
theorem IsRegularOfDegree.not_hasProperRegularSet_zero_of_lt {G : SimpleGraph V}
    [G.LocallyFinite] {d a : ℕ} (hreg : G.IsRegularOfDegree d) (ha : a < d) :
    ¬ G.HasProperRegularSet a 0 := by
  rintro ⟨C, hC⟩
  have hcompl := hreg.isProperRegularSet_compl hC
  rw [Nat.sub_zero] at hcompl
  exact hreg.not_hasProperRegularSet_degree_of_pos (Nat.sub_pos_of_lt ha) ⟨Cᶜ, hcompl⟩

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {C : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ C) (hv : v ∉ C) : ∃ x ∈ C, ∃ y ∉ C, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ C
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hadj⟩

/-- A connected locally finite graph admits no proper `(a, 0)`-regular set for any `a : ℕ`. -/
theorem Connected.not_hasProperRegularSet_zero {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (a : ℕ) : ¬ G.HasProperRegularSet a 0 := by
  rintro ⟨C, hC⟩
  obtain ⟨u, hu⟩ := hC.nonempty
  obtain ⟨v, hv⟩ := hC.compl_nonempty
  obtain ⟨p⟩ := hconn u v
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_notMem_of_walk p hu hv
  have hpos : 0 < (G.neighborSet y ∩ C).ncard :=
    (Set.ncard_pos ((Set.toFinite (G.neighborSet y)).subset Set.inter_subset_left)).mpr
      ⟨x, (G.mem_neighborSet y x).mpr hxy.symm, hx⟩
  rw [hC.ncard_inter_notMem hy] at hpos
  exact Nat.not_lt_zero 0 hpos

end RegularDegree

/-! ### 3. Bipartition Bridge for `(0, d)`-Regular Sets -/

section BipartitionBridge

variable {V : Type*}

/-- Every proper `(0, d)`-regular set `C` in a locally finite `d`-regular graph gives a bipartition
`G.IsBipartiteWith C Cᶜ`. -/
theorem IsProperRegularSet.isBipartiteWith {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    {C : Set V} (h : G.IsProperRegularSet 0 d C) (hreg : G.IsRegularOfDegree d) :
    G.IsBipartiteWith C Cᶜ where
  disjoint := disjoint_compl_right
  mem_of_adj u v hadj := by
    by_cases hu : u ∈ C
    · refine Or.inl ⟨hu, fun hv ↦ ?_⟩
      have hpos : 0 < (G.neighborSet u ∩ C).ncard :=
        (Set.ncard_pos ((Set.toFinite (G.neighborSet u)).subset Set.inter_subset_left)).mpr
          ⟨v, (G.mem_neighborSet u v).mpr hadj, hv⟩
      rw [h.ncard_inter_mem hu] at hpos
      exact Nat.not_lt_zero 0 hpos
    · refine Or.inr ⟨hu, ?_⟩
      by_contra hv
      have hpos : 0 < (G.neighborSet u ∩ Cᶜ).ncard :=
        (Set.ncard_pos ((Set.toFinite (G.neighborSet u)).subset Set.inter_subset_left)).mpr
          ⟨v, (G.mem_neighborSet u v).mpr hadj, hv⟩
      have hsum := ncard_neighborSet_inter_add_compl G u C
      rw [hreg u, h.ncard_inter_notMem hu] at hsum
      omega

/-- In a nonempty locally finite `d`-regular graph with `0 < d`, a subset `C : Set V` is
proper `(0, d)`-regular if and only if `G.IsBipartiteWith C Cᶜ`. -/
theorem IsRegularOfDegree.isProperRegularSet_zero_self_iff_isBipartiteWith [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) (C : Set V) :
    G.IsProperRegularSet 0 d C ↔ G.IsBipartiteWith C Cᶜ := by
  refine ⟨fun h ↦ h.isBipartiteWith hreg, fun hbip ↦ ?_⟩
  rw [isProperRegularSet_iff_ncard_of_locallyFinite]
  have hmem : ∀ v ∈ C, (G.neighborSet v ∩ C).ncard = 0 := fun v hv ↦ by
    rw [(G.isBipartiteWith_neighborSet_disjoint hbip hv).inter_eq, Set.ncard_empty]
  have hnmem : ∀ v ∉ C, (G.neighborSet v ∩ C).ncard = d := fun v hv ↦ by
    rw [Set.inter_eq_left.mpr (G.isBipartiteWith_neighborSet_subset' hbip hv),
      G.ncard_neighborSet v, hreg v]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg₀ : (G.neighborSet v₀).Nonempty :=
    G.degree_pos_iff_nonempty.mp (by rw [hreg v₀]; exact hd)
  obtain ⟨w₀, hw₀⟩ := hdeg₀
  have hadj₀ : G.Adj v₀ w₀ := (G.mem_neighborSet v₀ w₀).mp hw₀
  have hne : C.Nonempty := by
    by_cases hv₀ : v₀ ∈ C
    · exact ⟨v₀, hv₀⟩
    · exact ⟨w₀, hbip.mem_of_mem_adj' hv₀ hadj₀.symm⟩
  have hnu : C ≠ Set.univ := by
    refine Set.ne_univ_iff_exists_notMem _ |>.mpr ?_
    by_cases hv₀ : v₀ ∈ C
    · exact ⟨w₀, hbip.mem_of_mem_adj hv₀ hadj₀⟩
    · exact ⟨v₀, hv₀⟩
  exact ⟨hne, hnu, hmem, hnmem⟩

/-- A nonempty locally finite `d`-regular graph with `0 < d` admits a proper `(0, d)`-regular set
if and only if it is bipartite. -/
theorem IsRegularOfDegree.hasProperRegularSet_zero_self_iff_isBipartite [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) :
    G.HasProperRegularSet 0 d ↔ G.IsBipartite := by
  constructor
  · rintro ⟨C, hC⟩
    exact (hC.isBipartiteWith hreg).isBipartite
  · intro hbip
    obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
    have ht : t = sᶜ := by
      ext v
      constructor
      · exact fun hv ↦ Set.disjoint_right.mp hst.disjoint hv
      · intro hvs
        have hsupp : v ∈ G.support :=
          (G.degree_pos_iff_mem_support v).mp (by rw [hreg v]; exact hd)
        rcases G.isBipartiteWith_support_subset hst hsupp with hv' | hv'
        · exact (hvs hv').elim
        · exact hv'
    subst ht
    exact ⟨s, (hreg.isProperRegularSet_zero_self_iff_isBipartiteWith hd s).mpr hst⟩

/-- A locally finite `d`-regular non-bipartite graph admits no proper `(0, d)`-regular set. -/
theorem IsRegularOfDegree.not_hasProperRegularSet_zero_self_of_not_isBipartite {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hbip : ¬ G.IsBipartite) :
    ¬ G.HasProperRegularSet 0 d := by
  rintro ⟨C, hC⟩
  exact hbip (hC.isBipartiteWith hreg).isBipartite

end BipartitionBridge

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `{0, 2}` is a proper `(0, 2)`-regular set in `cycleGraph 4`. -/
theorem isProperRegularSet_cycleGraph_four_zero_two :
    (cycleGraph 4).IsProperRegularSet 0 2 (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isProperRegularSet_iff_finset]
  decide

/-- Positive witness: `cycleGraph 4` admits a proper `(0, 2)`-regular set. -/
theorem hasProperRegularSet_cycleGraph_four_zero_two :
    (cycleGraph 4).HasProperRegularSet 0 2 :=
  ⟨_, isProperRegularSet_cycleGraph_four_zero_two⟩

/-- Negative witness: `cycleGraph 5` admits no proper `(0, 2)`-regular set. -/
theorem not_hasProperRegularSet_cycleGraph_five_zero_two :
    ¬ (cycleGraph 5).HasProperRegularSet 0 2 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le
  have hnbip : ¬ (cycleGraph 5).IsBipartite := by
    intro hbip
    have hle : (cycleGraph 5).chromaticNumber ≤ 2 := chromaticNumber_le_two_iff_isBipartite.mpr hbip
    have heq : (cycleGraph 5).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
    rw [heq] at hle
    exact absurd hle (by decide)
  exact hreg.not_hasProperRegularSet_zero_self_of_not_isBipartite hnbip

end Witnesses

end SimpleGraph
