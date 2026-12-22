module

public import PaperLib.Combinatorics.Domination.PerfectDomination
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# 1-Perfect Codes and Near-Perfect 2-Packings in Classical Sierpiński Graphs

Constructive theory of `1`-perfect codes and closed-neighborhood `2`-packings (`1`-codes) in
classical Sierpiński graphs `((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m)` over `Fin p`:

1. **Finite closed-neighborhood bridges and Sierpiński ball sizes**: `Finset`-level bridges for
   `SimpleGraph.IsTwoPacking` and `SimpleGraph.IsPerfectCode`, and exact closed-neighborhood
   cardinalities `p` (extreme vertices) and `p + 1` (non-extreme vertices) for `1 ≤ m`.
2. **Recursive code families (`P_i^m`, `R^m`, `B_i^m`, `A^m`)**: four mutually recursive finset
   families `sierpinskiOddPerfectCode`, `sierpinskiOddInnerCode`, `sierpinskiEvenAlmostCode`, and
   `sierpinskiEvenFullCode` with `@[simp]` base and recursion equations.
3. **Code invariants, existence, and exact cardinalities**: full invariants for all four families,
   existence of `P_i^m` for odd `m` and `B_i^m` for positive even `m`, and exact cardinality
   identities `(p + 1) * |B| = p ^ m - 1` and `(p + 1) * |P| = p ^ m + 1`.

## Main declarations

- **Closed-neighborhood bridges and ball sizes**:
  `SimpleGraph.isTwoPacking_coe_iff_pairwiseDisjoint`,
  `SimpleGraph.disjoint_closedNeighborFinset_of_isTwoPacking`, `SimpleGraph.isPerfectCode_coe_iff`,
  `SimpleGraph.existsUnique_closedNeighborFinset_of_isTwoPacking_biUnion`,
  `SimpleGraph.card_closedNeighborFinset_sierpinskiGraph_top`,
  `SimpleGraph.card_closedNeighborFinset_sierpinskiExtreme`,
  `SimpleGraph.card_closedNeighborFinset_of_notMem_sierpinskiExtremeSet`,
  `SimpleGraph.cons_mem_sierpinskiExtremeSet_iff`,
  `SimpleGraph.mem_closedNeighborFinset_sierpinskiCons_iff`.
- **Recursive code families**: `SimpleGraph.sierpinskiOddPerfectCode`,
  `SimpleGraph.sierpinskiOddInnerCode`, `SimpleGraph.sierpinskiEvenAlmostCode`,
  `SimpleGraph.sierpinskiEvenFullCode` and their `_zero`, `_one`, `_succ_of_odd`, and
  `_succ_of_even` equations.
- **Invariants, existence, and cardinalities**:
  `SimpleGraph.sierpinskiOddPerfectCode_isPerfectCode`,
  `SimpleGraph.sierpinskiExtreme_mem_sierpinskiOddPerfectCode`,
  `SimpleGraph.eq_sierpinskiExtreme_of_mem_sierpinskiOddPerfectCode`,
  `SimpleGraph.sierpinskiOddInnerCode_isTwoPacking`,
  `SimpleGraph.notMem_sierpinskiExtremeSet_of_mem_sierpinskiOddInnerCode`,
  `SimpleGraph.biUnion_closedNeighborFinset_sierpinskiOddInnerCode`,
  `SimpleGraph.mem_biUnion_closedNeighborFinset_sierpinskiOddInnerCode`,
  `SimpleGraph.sierpinskiEvenAlmostCode_isTwoPacking`,
  `SimpleGraph.notMem_sierpinskiExtremeSet_of_mem_sierpinskiEvenAlmostCode`,
  `SimpleGraph.biUnion_closedNeighborFinset_sierpinskiEvenAlmostCode`,
  `SimpleGraph.sierpinskiEvenFullCode_isPerfectCode`,
  `SimpleGraph.sierpinskiExtreme_mem_sierpinskiEvenFullCode`,
  `SimpleGraph.exists_isPerfectCode_sierpinskiGraph_top_of_odd`,
  `SimpleGraph.exists_isTwoPacking_sierpinskiGraph_top_of_even`,
  `SimpleGraph.card_eq_of_isTwoPacking_sierpinskiGraph_top_even`,
  `SimpleGraph.card_sierpinskiEvenAlmostCode`,
  `SimpleGraph.card_eq_of_isPerfectCode_sierpinskiGraph_top_odd`,
  `SimpleGraph.card_sierpinskiOddPerfectCode`.

## References

* Qingcheng Zeng, Yumei Xue, Cheng Zeng, Dehui Wang, *Secure Domination in Odd-order Sierpinski
  Graphs*, arXiv:2610.28222 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Closed-Neighborhood Finset Bridges and Sierpiński Ball Sizes -/

section FinsetBridges

/-- A finset `P` is a closed-neighborhood `2`-packing in `G` iff its closed neighbor finsets
`G.closedNeighborFinset v` are pairwise disjoint across `v ∈ P`. -/
theorem isTwoPacking_coe_iff_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : Finset V) :
    G.IsTwoPacking (P : Set V) ↔ (P : Set V).PairwiseDisjoint G.closedNeighborFinset := by
  have hdisj (u v : V) :
      Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) ↔
        Disjoint (G.closedNeighborFinset u) (G.closedNeighborFinset v) := by
    rw [← Finset.disjoint_coe, coe_closedNeighborFinset, coe_closedNeighborFinset]
  rw [isTwoPacking_iff]
  exact ⟨fun h u hu v hv hne ↦ (hdisj u v).mp (h hu hv hne),
    fun h u hu v hv hne ↦ (hdisj u v).mpr (h hu hv hne)⟩

/-- Distinct vertices in a closed-neighborhood `2`-packing `P` have disjoint closed neighbor
finsets. -/
theorem disjoint_closedNeighborFinset_of_isTwoPacking {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Set V} (hP : G.IsTwoPacking P)
    {u v : V} (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) :
    Disjoint (G.closedNeighborFinset u) (G.closedNeighborFinset v) := by
  rw [← Finset.disjoint_coe, coe_closedNeighborFinset, coe_closedNeighborFinset]
  exact (isTwoPacking_iff G P).mp hP hu hv hne

/-- A finset `C` is a perfect code of `G` iff its closed neighbor finsets are pairwise disjoint and
cover `Finset.univ`. -/
theorem isPerfectCode_coe_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Finset V) :
    G.IsPerfectCode (C : Set V) ↔
      (C : Set V).PairwiseDisjoint G.closedNeighborFinset ∧
        C.biUnion G.closedNeighborFinset = Finset.univ := by
  rw [isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet]
  refine and_congr ?_ ?_
  · exact isTwoPacking_coe_iff_pairwiseDisjoint C
  · rw [← Finset.coe_univ, ← Finset.coe_inj]
    simp only [Finset.coe_biUnion, Finset.mem_coe, coe_closedNeighborFinset]

/-- If `B` is a closed-neighborhood `2`-packing whose closed neighbor finsets cover `T`, then
every vertex `v ∈ T` belongs to the closed neighbor finset of a unique `c ∈ B`. -/
theorem existsUnique_closedNeighborFinset_of_isTwoPacking_biUnion {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {B T : Finset V}
    (hpack : G.IsTwoPacking (B : Set V)) (hcov : B.biUnion G.closedNeighborFinset = T)
    {v : V} (hv : v ∈ T) :
    ∃! c, c ∈ B ∧ v ∈ G.closedNeighborFinset c := by
  rw [← hcov, Finset.mem_biUnion] at hv
  obtain ⟨c, hc, hvc⟩ := hv
  refine ⟨c, ⟨hc, hvc⟩, fun c' ⟨hc', hvc'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (disjoint_closedNeighborFinset_of_isTwoPacking hpack hc' hc hne) hvc' hvc

/-- The cardinality of a closed neighbor finset in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` is
`degree v + 1`. -/
theorem card_closedNeighborFinset_sierpinskiGraph_top (p m : ℕ) (v : Fin m → Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset v).card =
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).degree v + 1 := by
  rw [closedNeighborFinset_def,
    Finset.card_insert_of_notMem
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree]

/-- For `1 ≤ m` and `[NeZero p]`, every extreme vertex `sierpinskiExtreme p m i` has closed
neighbor finset of cardinality `p`. -/
theorem card_closedNeighborFinset_sierpinskiExtreme {p m : ℕ} [NeZero p]
    (hm : 1 ≤ m) (i : Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset
      (sierpinskiExtreme p m i)).card = p := by
  rw [card_closedNeighborFinset_sierpinskiGraph_top, degree_sierpinskiExtreme hm i]
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  omega

/-- For `1 ≤ m`, every non-extreme vertex `u ∉ sierpinskiExtremeSet p m` has closed neighbor finset
of cardinality `p + 1`. -/
theorem card_closedNeighborFinset_of_notMem_sierpinskiExtremeSet {p m : ℕ}
    (hm : 1 ≤ m) {u : Fin m → Fin p} (hu : u ∉ sierpinskiExtremeSet p m) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset u).card = p + 1 := by
  rw [card_closedNeighborFinset_sierpinskiGraph_top,
    degree_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hm hu]

private lemma cons_eq_sierpinskiExtreme_iff (p m : ℕ) (a i : Fin p) (x : Fin m → Fin p) :
    Fin.cons a x = sierpinskiExtreme p (m + 1) i ↔ a = i ∧ x = sierpinskiExtreme p m i := by
  rw [← cons_sierpinskiExtreme]
  constructor
  · intro h
    refine ⟨by simpa using congr_fun h 0, ?_⟩
    funext t
    simpa using congr_fun h t.succ
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A prepended word `Fin.cons a x` is an extreme vertex of
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)` iff `x = sierpinskiExtreme p m a`. -/
theorem cons_mem_sierpinskiExtremeSet_iff (p m : ℕ) (a : Fin p) (x : Fin m → Fin p) :
    Fin.cons a x ∈ sierpinskiExtremeSet p (m + 1) ↔ x = sierpinskiExtreme p m a := by
  rw [mem_sierpinskiExtremeSet]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨rfl, rfl⟩ := (cons_eq_sierpinskiExtreme_iff p m a i x).mp hi.symm
    rfl
  · rintro rfl
    exact ⟨a, (cons_sierpinskiExtreme p m a).symm⟩

/-- Closed-neighborhood membership in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)` under
`Fin.cons`. -/
theorem mem_closedNeighborFinset_sierpinskiCons_iff (p m : ℕ) (a b : Fin p)
    (x y : Fin m → Fin p) :
    Fin.cons b y ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).closedNeighborFinset
        (Fin.cons a x) ↔
      (b = a ∧ y ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x) ∨
        (b ≠ a ∧ x = sierpinskiExtreme p m b ∧ y = sierpinskiExtreme p m a) := by
  rw [mem_closedNeighborFinset, mem_closedNeighborFinset, sierpinskiConsAdj_iff]
  constructor
  · rintro (heq | ⟨rfl, hadj⟩ | ⟨hab, rfl, rfl⟩)
    · have hb : b = a := by simpa using congr_fun heq 0
      subst hb
      have hy : y = x := by
        funext t
        simpa using congr_fun heq t.succ
      exact Or.inl ⟨rfl, Or.inl hy⟩
    · exact Or.inl ⟨rfl, Or.inr hadj⟩
    · exact Or.inr ⟨hab.symm, rfl, rfl⟩
  · rintro (⟨rfl, rfl | hadj⟩ | ⟨hba, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
    · exact Or.inr (Or.inr ⟨hba.symm, rfl, rfl⟩)

end FinsetBridges

/-! ### 2. Four-Family Mutual Recursion (`P_i^m`, `R^m`, `B_i^m`, `A^m`) -/

section RecursiveCodes

private def sierpinskiCodeLevel (p : ℕ) : (m : ℕ) →
    (Fin p → Finset (Fin m → Fin p)) × Finset (Fin m → Fin p) ×
      (Fin p → Finset (Fin m → Fin p)) × Finset (Fin m → Fin p)
  | 0 => (fun _ ↦ ∅, ∅, fun _ ↦ ∅, ∅)
  | 1 => (fun i ↦ {sierpinskiExtreme p 1 i}, ∅, fun _ ↦ ∅, ∅)
  | m + 2 =>
    let prev := sierpinskiCodeLevel p (m + 1)
    if Even (m + 1) then
      let B := prev.2.2.1
      let A := prev.2.2.2
      ( fun i ↦ A.image (Fin.cons i) ∪
          (Finset.univ.erase i).biUnion fun a ↦ (B i).image (Fin.cons a),
        Finset.univ.biUnion fun a ↦ (B a).image (Fin.cons a),
        fun _ ↦ ∅,
        ∅ )
    else
      let P := prev.1
      let R := prev.2.1
      ( fun _ ↦ ∅,
        ∅,
        fun i ↦ R.image (Fin.cons i) ∪
          (Finset.univ.erase i).biUnion fun a ↦ (P i).image (Fin.cons a),
        Finset.univ.biUnion fun a ↦ (P a).image (Fin.cons a) )

/-- For odd `m ≥ 1`, the `1`-perfect code `P_i^m` in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` whose unique extreme vertex is
`sierpinskiExtreme p m i`. -/
def sierpinskiOddPerfectCode (p m : ℕ) (i : Fin p) : Finset (Fin m → Fin p) :=
  (sierpinskiCodeLevel p m).1 i

/-- For odd `m ≥ 1`, the closed-neighborhood `2`-packing `R^m` in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` containing no extreme vertices and covering all
non-extreme vertices. -/
def sierpinskiOddInnerCode (p m : ℕ) : Finset (Fin m → Fin p) :=
  (sierpinskiCodeLevel p m).2.1

/-- For even `m ≥ 2`, the closed-neighborhood `2`-packing `B_i^m` in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` containing no extreme vertices whose closed
neighborhoods partition `Finset.univ.erase (sierpinskiExtreme p m i)`. -/
def sierpinskiEvenAlmostCode (p m : ℕ) (i : Fin p) : Finset (Fin m → Fin p) :=
  (sierpinskiCodeLevel p m).2.2.1 i

/-- For even `m ≥ 2`, the `1`-perfect code `A^m` in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` containing all extreme vertices. -/
def sierpinskiEvenFullCode (p m : ℕ) : Finset (Fin m → Fin p) :=
  (sierpinskiCodeLevel p m).2.2.2

@[simp]
theorem sierpinskiOddPerfectCode_zero (p : ℕ) (i : Fin p) :
    sierpinskiOddPerfectCode p 0 i = ∅ := by
  unfold sierpinskiOddPerfectCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiOddInnerCode_zero (p : ℕ) :
    sierpinskiOddInnerCode p 0 = ∅ := by
  unfold sierpinskiOddInnerCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiEvenAlmostCode_zero (p : ℕ) (i : Fin p) :
    sierpinskiEvenAlmostCode p 0 i = ∅ := by
  unfold sierpinskiEvenAlmostCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiEvenFullCode_zero (p : ℕ) :
    sierpinskiEvenFullCode p 0 = ∅ := by
  unfold sierpinskiEvenFullCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiOddPerfectCode_one (p : ℕ) (i : Fin p) :
    sierpinskiOddPerfectCode p 1 i = {sierpinskiExtreme p 1 i} := by
  unfold sierpinskiOddPerfectCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiOddInnerCode_one (p : ℕ) :
    sierpinskiOddInnerCode p 1 = ∅ := by
  unfold sierpinskiOddInnerCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiEvenAlmostCode_one (p : ℕ) (i : Fin p) :
    sierpinskiEvenAlmostCode p 1 i = ∅ := by
  unfold sierpinskiEvenAlmostCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiEvenFullCode_one (p : ℕ) :
    sierpinskiEvenFullCode p 1 = ∅ := by
  unfold sierpinskiEvenFullCode sierpinskiCodeLevel; rfl

@[simp]
theorem sierpinskiEvenAlmostCode_succ_of_odd {p m : ℕ} (hm : Odd m) (i : Fin p) :
    sierpinskiEvenAlmostCode p (m + 1) i =
      (sierpinskiOddInnerCode p m).image (Fin.cons i) ∪
        (Finset.univ.erase i).biUnion
          fun a ↦ (sierpinskiOddPerfectCode p m i).image (Fin.cons a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by rcases hm with ⟨t, rfl⟩; omega⟩
  have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hm
  simp [sierpinskiEvenAlmostCode, sierpinskiOddInnerCode, sierpinskiOddPerfectCode,
    sierpinskiCodeLevel, hnot]

@[simp]
theorem sierpinskiEvenFullCode_succ_of_odd {p m : ℕ} (hm : Odd m) :
    sierpinskiEvenFullCode p (m + 1) =
      Finset.univ.biUnion fun a ↦ (sierpinskiOddPerfectCode p m a).image (Fin.cons a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by rcases hm with ⟨t, rfl⟩; omega⟩
  have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hm
  simp [sierpinskiEvenFullCode, sierpinskiOddPerfectCode, sierpinskiCodeLevel, hnot]

@[simp]
theorem sierpinskiOddPerfectCode_succ_of_even {p m : ℕ}
    (hm : 1 ≤ m) (he : Even m) (i : Fin p) :
    sierpinskiOddPerfectCode p (m + 1) i =
      (sierpinskiEvenFullCode p m).image (Fin.cons i) ∪
        (Finset.univ.erase i).biUnion
          fun a ↦ (sierpinskiEvenAlmostCode p m i).image (Fin.cons a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp [sierpinskiOddPerfectCode, sierpinskiEvenFullCode, sierpinskiEvenAlmostCode,
    sierpinskiCodeLevel, he]

@[simp]
theorem sierpinskiOddInnerCode_succ_of_even {p m : ℕ} (hm : 1 ≤ m) (he : Even m) :
    sierpinskiOddInnerCode p (m + 1) =
      Finset.univ.biUnion fun a ↦ (sierpinskiEvenAlmostCode p m a).image (Fin.cons a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp [sierpinskiOddInnerCode, sierpinskiEvenAlmostCode, sierpinskiCodeLevel, he]

end RecursiveCodes

/-! ### 3. Inductive Invariants, Existence, and Cardinality Theorems -/

section CodeInvariantsAndCard

private def OddCodeInv (p m : ℕ) : Prop :=
  (∀ i, ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsPerfectCode
    (sierpinskiOddPerfectCode p m i : Set (Fin m → Fin p))) ∧
  (∀ i, sierpinskiExtreme p m i ∈ sierpinskiOddPerfectCode p m i) ∧
  (∀ i x, x ∈ sierpinskiOddPerfectCode p m i → x ∈ sierpinskiExtremeSet p m →
    x = sierpinskiExtreme p m i) ∧
  ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsTwoPacking
    (sierpinskiOddInnerCode p m : Set (Fin m → Fin p)) ∧
  (∀ x ∈ sierpinskiOddInnerCode p m, x ∉ sierpinskiExtremeSet p m) ∧
  (sierpinskiOddInnerCode p m).biUnion
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset =
    Finset.univ \ Finset.univ.image (sierpinskiExtreme p m)

private def EvenCodeInv (p m : ℕ) : Prop :=
  (∀ i, ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsTwoPacking
    (sierpinskiEvenAlmostCode p m i : Set (Fin m → Fin p))) ∧
  (∀ i, ∀ x ∈ sierpinskiEvenAlmostCode p m i, x ∉ sierpinskiExtremeSet p m) ∧
  (∀ i, (sierpinskiEvenAlmostCode p m i).biUnion
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset =
    Finset.univ.erase (sierpinskiExtreme p m i)) ∧
  ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsPerfectCode
    (sierpinskiEvenFullCode p m : Set (Fin m → Fin p)) ∧
  (∀ i, sierpinskiExtreme p m i ∈ sierpinskiEvenFullCode p m)

private lemma oddCodeInv_one (p : ℕ) : OddCodeInv p 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i x hx _ ↦ ?_, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [sierpinskiGraph_top_one_eq_top]
    simpa using isPerfectCode_top_singleton (sierpinskiExtreme p 1 i)
  · simp
  · simpa using hx
  · simp
  · simp at hx
  · ext x
    simp only [sierpinskiOddInnerCode_one, Finset.biUnion_empty, Finset.mem_sdiff,
      Finset.mem_univ, Finset.mem_image, true_and, Finset.notMem_empty, false_iff, not_not]
    refine ⟨x 0, funext fun t ↦ ?_⟩
    rw [Subsingleton.elim t 0, sierpinskiExtreme_apply]

private lemma mem_sierpinskiEvenAlmostCode_succ_iff {p m : ℕ} (hodd : Odd m) (i : Fin p)
    (u : Fin (m + 1) → Fin p) :
    u ∈ sierpinskiEvenAlmostCode p (m + 1) i ↔
      ∃ c x, u = Fin.cons c x ∧
        ((c = i ∧ x ∈ sierpinskiOddInnerCode p m) ∨
          (c ≠ i ∧ x ∈ sierpinskiOddPerfectCode p m i)) := by
  rw [sierpinskiEvenAlmostCode_succ_of_odd hodd, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, hmem⟩)
    · exact ⟨i, x, rfl, Or.inl ⟨rfl, hx⟩⟩
    · rw [Finset.mem_image] at hmem
      rcases hmem with ⟨x, hx, rfl⟩
      exact ⟨c, x, rfl, Or.inr ⟨(Finset.mem_erase.mp hc).1, hx⟩⟩
  · rintro ⟨c, x, rfl, ⟨rfl, hx⟩ | ⟨hc, hx⟩⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private lemma mem_sierpinskiEvenFullCode_succ_iff {p m : ℕ} (hodd : Odd m)
    (u : Fin (m + 1) → Fin p) :
    u ∈ sierpinskiEvenFullCode p (m + 1) ↔
      ∃ c x, u = Fin.cons c x ∧ x ∈ sierpinskiOddPerfectCode p m c := by
  rw [sierpinskiEvenFullCode_succ_of_odd hodd, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, -, hmem⟩
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨x, hx, rfl⟩
    exact ⟨c, x, rfl, hx⟩
  · rintro ⟨c, x, rfl, hx⟩
    exact ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private lemma mem_sierpinskiOddPerfectCode_succ_iff {p m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (i : Fin p) (u : Fin (m + 1) → Fin p) :
    u ∈ sierpinskiOddPerfectCode p (m + 1) i ↔
      ∃ c x, u = Fin.cons c x ∧
        ((c = i ∧ x ∈ sierpinskiEvenFullCode p m) ∨
          (c ≠ i ∧ x ∈ sierpinskiEvenAlmostCode p m i)) := by
  rw [sierpinskiOddPerfectCode_succ_of_even hm heven, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, hmem⟩)
    · exact ⟨i, x, rfl, Or.inl ⟨rfl, hx⟩⟩
    · rw [Finset.mem_image] at hmem
      rcases hmem with ⟨x, hx, rfl⟩
      exact ⟨c, x, rfl, Or.inr ⟨(Finset.mem_erase.mp hc).1, hx⟩⟩
  · rintro ⟨c, x, rfl, ⟨rfl, hx⟩ | ⟨hc, hx⟩⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private lemma mem_sierpinskiOddInnerCode_succ_iff {p m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (u : Fin (m + 1) → Fin p) :
    u ∈ sierpinskiOddInnerCode p (m + 1) ↔
      ∃ c x, u = Fin.cons c x ∧ x ∈ sierpinskiEvenAlmostCode p m c := by
  rw [sierpinskiOddInnerCode_succ_of_even hm heven, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, -, hmem⟩
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨x, hx, rfl⟩
    exact ⟨c, x, rfl, hx⟩
  · rintro ⟨c, x, rfl, hx⟩
    exact ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private lemma oddCodeInv_step_evenAlmost {p m : ℕ} (hm : 1 ≤ m) (hodd : Odd m)
    (hinv : OddCodeInv p m) (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsTwoPacking
        (sierpinskiEvenAlmostCode p (m + 1) i : Set (Fin (m + 1) → Fin p)) ∧
      (∀ x ∈ sierpinskiEvenAlmostCode p (m + 1) i, x ∉ sierpinskiExtremeSet p (m + 1)) ∧
      (sierpinskiEvenAlmostCode p (m + 1) i).biUnion
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).closedNeighborFinset =
        Finset.univ.erase (sierpinskiExtreme p (m + 1) i) := by
  rcases hinv with ⟨hP_code, hP_mem, hP_ext, hR_code, hR_noext, hR_cover⟩
  have hR_no_ext_nb : ∀ x ∈ sierpinskiOddInnerCode p m, ∀ j : Fin p,
      sierpinskiExtreme p m j ∉
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x := by
    intro x hx j hmem
    have hcov : sierpinskiExtreme p m j ∈ (sierpinskiOddInnerCode p m).biUnion
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset :=
      Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩
    rw [hR_cover, Finset.mem_sdiff, Finset.mem_image] at hcov
    exact hcov.2 ⟨j, Finset.mem_univ _, rfl⟩
  refine ⟨?_, fun u hu ↦ ?_, ?_⟩
  · rw [isTwoPacking_coe_iff_pairwiseDisjoint]
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    obtain ⟨c₁, x₁, rfl, hc₁⟩ := (mem_sierpinskiEvenAlmostCode_succ_iff hodd i u).mp hu
    obtain ⟨c₂, x₂, rfl, hc₂⟩ := (mem_sierpinskiEvenAlmostCode_succ_iff hodd i v).mp hv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [← Fin.cons_self_tail w, mem_closedNeighborFinset_sierpinskiCons_iff] at hwu hwv
    rcases hwu with ⟨hb1, hw1⟩ | ⟨_, rfl, hw1⟩ <;>
      rcases hwv with ⟨hb2, hw2⟩ | ⟨_, hx2, hw2⟩
    · have hc12 : c₁ = c₂ := hb1.symm.trans hb2
      have hne : x₁ ≠ x₂ := fun h ↦ huv (by rw [hc12, h])
      rcases hc₁ with ⟨hc1eq, hx1⟩ | ⟨h1, hx1⟩ <;> rcases hc₂ with ⟨hc2eq, hx2⟩ | ⟨h2, hx2⟩
      · exact Finset.disjoint_left.mp
          (disjoint_closedNeighborFinset_of_isTwoPacking hR_code hx1 hx2 hne) hw1 hw2
      · exact absurd (hc12.symm.trans hc1eq) h2
      · exact absurd (hc12.trans hc2eq) h1
      · exact Finset.disjoint_left.mp
          (disjoint_closedNeighborFinset_of_isTwoPacking (hP_code i).isTwoPacking hx1 hx2 hne)
          hw1 hw2
    · rcases hc₂ with ⟨_, hx2R⟩ | ⟨hc2ne, hx2P⟩
      · exact hR_noext _ (hx2 ▸ hx2R) (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
      · have hc1_eq : c₁ = i := sierpinskiExtreme_injective hm
          (hP_ext i (sierpinskiExtreme p m c₁) (hb1 ▸ hx2 ▸ hx2P)
            (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _))
        rcases hc₁ with ⟨_, hx1R⟩ | ⟨hne, _⟩
        · exact hR_no_ext_nb x₁ hx1R c₂ (hw2 ▸ hw1)
        · exact absurd hc1_eq hne
    · rcases hc₁ with ⟨_, hx1R⟩ | ⟨hc1ne, hx1P⟩
      · exact hR_noext _ hx1R (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
      · have hc2_eq : c₂ = i := sierpinskiExtreme_injective hm
          (hP_ext i (sierpinskiExtreme p m c₂) (hb2 ▸ hx1P)
            (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _))
        rcases hc₂ with ⟨_, hx2R⟩ | ⟨hne, _⟩
        · exact hR_no_ext_nb x₂ hx2R c₁ (hw1 ▸ hw2)
        · exact absurd hc2_eq hne
    · have hc12 : c₁ = c₂ := sierpinskiExtreme_injective hm (hw1.symm.trans hw2)
      exact huv (by rw [hc12, hx2])
  · obtain ⟨c, x, rfl, ⟨hci, hx⟩ | ⟨hc, hx⟩⟩ :=
    (mem_sierpinskiEvenAlmostCode_succ_iff hodd i u).mp hu
    · rw [hci, cons_mem_sierpinskiExtremeSet_iff]
      intro h
      exact hR_noext x hx (h ▸ sierpinskiExtreme_mem_sierpinskiExtremeSet p m i)
    · rw [cons_mem_sierpinskiExtremeSet_iff]
      intro h
      have hci := hP_ext i x hx (h ▸ sierpinskiExtreme_mem_sierpinskiExtremeSet p m c)
      exact hc (sierpinskiExtreme_injective hm (h.symm.trans hci))
  · ext w
    rw [← Fin.cons_self_tail w, Finset.mem_biUnion, Finset.mem_erase]
    set b := w 0
    set z := Fin.tail w
    constructor
    · rintro ⟨u, hu, hwu⟩
      obtain ⟨c, x, rfl, hc⟩ := (mem_sierpinskiEvenAlmostCode_succ_iff hodd i u).mp hu
      refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      rw [cons_eq_sierpinskiExtreme_iff] at heq
      rcases heq with ⟨hb, hz⟩
      rw [hb, hz, mem_closedNeighborFinset_sierpinskiCons_iff] at hwu
      rcases hwu with ⟨hic, hmem⟩ | ⟨hne, -, heq'⟩
      · rcases hc with ⟨-, hxR⟩ | ⟨hneq, -⟩
        · exact hR_no_ext_nb x hxR i hmem
        · exact absurd hic.symm hneq
      · exact hne (sierpinskiExtreme_injective hm heq')
    · rintro ⟨hne, -⟩
      by_cases hb : b = i
      · have hz : z ≠ sierpinskiExtreme p m i := fun h ↦
          hne (by rw [hb, ← cons_sierpinskiExtreme, h])
        by_cases hzext : z ∈ sierpinskiExtremeSet p m
        · rw [mem_sierpinskiExtremeSet] at hzext
          obtain ⟨a, ha⟩ := hzext
          have hai : a ≠ i := fun h ↦ hz (ha.symm.trans (by rw [h]))
          refine ⟨Fin.cons a (sierpinskiExtreme p m i),
            (mem_sierpinskiEvenAlmostCode_succ_iff hodd i _).mpr
              ⟨a, sierpinskiExtreme p m i, rfl, Or.inr ⟨hai, hP_mem i⟩⟩, ?_⟩
          rw [hb, ← ha, mem_closedNeighborFinset_sierpinskiCons_iff]
          exact Or.inr ⟨hai.symm, rfl, rfl⟩
        · have hzcov : z ∈ (sierpinskiOddInnerCode p m).biUnion
              ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset := by
            rw [hR_cover, Finset.mem_sdiff, Finset.mem_image]
            refine ⟨Finset.mem_univ _, ?_⟩
            rintro ⟨j, -, hj⟩
            exact hzext (mem_sierpinskiExtremeSet.mpr ⟨j, hj⟩)
          obtain ⟨x, hxR, hzx⟩ := Finset.mem_biUnion.mp hzcov
          refine ⟨Fin.cons i x, (mem_sierpinskiEvenAlmostCode_succ_iff hodd i _).mpr
            ⟨i, x, rfl, Or.inl ⟨rfl, hxR⟩⟩, ?_⟩
          rw [hb, mem_closedNeighborFinset_sierpinskiCons_iff]
          exact Or.inl ⟨rfl, hzx⟩
      · obtain ⟨x, ⟨hxP, hzx⟩, -⟩ :=
          (isPerfectCode_iff_existsUnique_closedNeighborSet.mp (hP_code i)) z
        refine ⟨Fin.cons b x, (mem_sierpinskiEvenAlmostCode_succ_iff hodd i _).mpr
          ⟨b, x, rfl, Or.inr ⟨hb, hxP⟩⟩, ?_⟩
        rw [mem_closedNeighborFinset_sierpinskiCons_iff]
        exact Or.inl ⟨rfl, (mem_closedNeighborFinset _ _ _).mpr
          ((mem_closedNeighborSet _ _ _).mp hzx)⟩

private lemma oddCodeInv_step_evenFull {p m : ℕ} (hm : 1 ≤ m) (hodd : Odd m)
    (hinv : OddCodeInv p m) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsPerfectCode
        (sierpinskiEvenFullCode p (m + 1) : Set (Fin (m + 1) → Fin p)) ∧
      (∀ i, sierpinskiExtreme p (m + 1) i ∈ sierpinskiEvenFullCode p (m + 1)) := by
  rcases hinv with ⟨hP_code, hP_mem, hP_ext, -⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [isPerfectCode_coe_iff]
    constructor
    · intro u hu v hv huv
      rw [Finset.mem_coe] at hu hv
      obtain ⟨c₁, x₁, rfl, hx1⟩ := (mem_sierpinskiEvenFullCode_succ_iff hodd u).mp hu
      obtain ⟨c₂, x₂, rfl, hx2⟩ := (mem_sierpinskiEvenFullCode_succ_iff hodd v).mp hv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [← Fin.cons_self_tail w, mem_closedNeighborFinset_sierpinskiCons_iff] at hwu hwv
      rcases hwu with ⟨hb1, hw1⟩ | ⟨hbc1, rfl, hw1⟩ <;>
        rcases hwv with ⟨hb2, hw2⟩ | ⟨hbc2, hx2', hw2⟩
      · have hc12 : c₁ = c₂ := hb1.symm.trans hb2
        have hne : x₁ ≠ x₂ := fun h ↦ huv (by rw [hc12, h])
        rw [← hc12] at hx2
        exact Finset.disjoint_left.mp
          (disjoint_closedNeighborFinset_of_isTwoPacking (hP_code c₁).isTwoPacking hx1 hx2 hne)
          hw1 hw2
      · have hc12 : c₁ = c₂ := sierpinskiExtreme_injective hm
          (hP_ext c₂ (sierpinskiExtreme p m c₁) (hb1 ▸ hx2' ▸ hx2)
            (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _))
        exact hbc2 (hb1.trans hc12)
      · have hc21 : c₂ = c₁ := sierpinskiExtreme_injective hm
          (hP_ext c₁ (sierpinskiExtreme p m c₂) (hb2 ▸ hx1)
            (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _))
        exact hbc1 (hb2.trans hc21)
      · have hc12 : c₁ = c₂ := sierpinskiExtreme_injective hm (hw1.symm.trans hw2)
        exact huv (by rw [hc12, hx2'])
    · rw [Finset.eq_univ_iff_forall]
      intro w
      rw [← Fin.cons_self_tail w, Finset.mem_biUnion]
      obtain ⟨x, ⟨hxP, hzx⟩, -⟩ :=
        (isPerfectCode_iff_existsUnique_closedNeighborSet.mp (hP_code (w 0))) (Fin.tail w)
      refine ⟨Fin.cons (w 0) x,
        (mem_sierpinskiEvenFullCode_succ_iff hodd _).mpr ⟨w 0, x, rfl, hxP⟩, ?_⟩
      rw [mem_closedNeighborFinset_sierpinskiCons_iff]
      exact Or.inl ⟨rfl, (mem_closedNeighborFinset _ _ _).mpr
        ((mem_closedNeighborSet _ _ _).mp hzx)⟩
  · rw [← cons_sierpinskiExtreme]
    exact (mem_sierpinskiEvenFullCode_succ_iff hodd _).mpr
      ⟨i, sierpinskiExtreme p m i, rfl, hP_mem i⟩

private lemma evenCodeInv_step_oddPerfect {p m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (hinv : EvenCodeInv p m)
    (hB_no_ext : ∀ i, ∀ x ∈ sierpinskiEvenAlmostCode p m i,
      sierpinskiExtreme p m i ∉
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x)
    (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsPerfectCode
        (sierpinskiOddPerfectCode p (m + 1) i : Set (Fin (m + 1) → Fin p)) ∧
      sierpinskiExtreme p (m + 1) i ∈ sierpinskiOddPerfectCode p (m + 1) i ∧
      (∀ x ∈ sierpinskiOddPerfectCode p (m + 1) i, x ∈ sierpinskiExtremeSet p (m + 1) →
        x = sierpinskiExtreme p (m + 1) i) := by
  rcases hinv with ⟨hB_code, hB_noext, hB_cover, hA_code, hA_ext⟩
  refine ⟨?_, ?_, fun u hu huext ↦ ?_⟩
  · rw [isPerfectCode_coe_iff]
    constructor
    · intro u hu v hv huv
      rw [Finset.mem_coe] at hu hv
      obtain ⟨c₁, x₁, rfl, hc₁⟩ := (mem_sierpinskiOddPerfectCode_succ_iff hm heven i u).mp hu
      obtain ⟨c₂, x₂, rfl, hc₂⟩ := (mem_sierpinskiOddPerfectCode_succ_iff hm heven i v).mp hv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [← Fin.cons_self_tail w, mem_closedNeighborFinset_sierpinskiCons_iff] at hwu hwv
      rcases hwu with ⟨hb1, hw1⟩ | ⟨hbc1, rfl, hw1⟩ <;>
        rcases hwv with ⟨hb2, hw2⟩ | ⟨hbc2, hx2, hw2⟩
      · have hc12 : c₁ = c₂ := hb1.symm.trans hb2
        have hne : x₁ ≠ x₂ := fun h ↦ huv (by rw [hc12, h])
        rcases hc₁ with ⟨hc1eq, hx1⟩ | ⟨h1, hx1⟩ <;> rcases hc₂ with ⟨hc2eq, hx2⟩ | ⟨h2, hx2⟩
        · exact Finset.disjoint_left.mp
            (disjoint_closedNeighborFinset_of_isTwoPacking hA_code.isTwoPacking hx1 hx2 hne)
            hw1 hw2
        · exact absurd (hc12.symm.trans hc1eq) h2
        · exact absurd (hc12.trans hc2eq) h1
        · exact Finset.disjoint_left.mp
            (disjoint_closedNeighborFinset_of_isTwoPacking (hB_code i) hx1 hx2 hne) hw1 hw2
      · rcases hc₂ with ⟨hc2eq, _⟩ | ⟨_, hx2B⟩
        · rcases hc₁ with ⟨hc1eq, _⟩ | ⟨_, hx1B⟩
          · exact hbc2 (hb1.trans (hc1eq.trans hc2eq.symm))
          · exact hB_no_ext i x₁ hx1B (hc2eq ▸ hw2 ▸ hw1)
        · exact hB_noext i _ (hx2 ▸ hx2B) (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
      · rcases hc₁ with ⟨hc1eq, _⟩ | ⟨_, hx1B⟩
        · rcases hc₂ with ⟨hc2eq, _⟩ | ⟨_, hx2B⟩
          · exact hbc1 (hb2.trans (hc2eq.trans hc1eq.symm))
          · exact hB_no_ext i x₂ hx2B (hc1eq ▸ hw1 ▸ hw2)
        · exact hB_noext i _ hx1B (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
      · have hc12 : c₁ = c₂ := sierpinskiExtreme_injective hm (hw1.symm.trans hw2)
        exact huv (by rw [hc12, hx2])
    · rw [Finset.eq_univ_iff_forall]
      intro w
      rw [← Fin.cons_self_tail w, Finset.mem_biUnion]
      set b := w 0
      set z := Fin.tail w
      by_cases hb : b = i
      · obtain ⟨x, ⟨hxA, hzx⟩, -⟩ :=
          (isPerfectCode_iff_existsUnique_closedNeighborSet.mp hA_code) z
        refine ⟨Fin.cons i x, (mem_sierpinskiOddPerfectCode_succ_iff hm heven i _).mpr
          ⟨i, x, rfl, Or.inl ⟨rfl, hxA⟩⟩, ?_⟩
        rw [hb, mem_closedNeighborFinset_sierpinskiCons_iff]
        exact Or.inl ⟨rfl, (mem_closedNeighborFinset _ _ _).mpr
          ((mem_closedNeighborSet _ _ _).mp hzx)⟩
      · by_cases hz : z = sierpinskiExtreme p m i
        · refine ⟨Fin.cons i (sierpinskiExtreme p m b),
            (mem_sierpinskiOddPerfectCode_succ_iff hm heven i _).mpr
              ⟨i, sierpinskiExtreme p m b, rfl, Or.inl ⟨rfl, hA_ext b⟩⟩, ?_⟩
          rw [hz, mem_closedNeighborFinset_sierpinskiCons_iff]
          exact Or.inr ⟨hb, rfl, rfl⟩
        · have hzcov : z ∈ (sierpinskiEvenAlmostCode p m i).biUnion
              ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset := by
            rw [hB_cover i, Finset.mem_erase]
            exact ⟨hz, Finset.mem_univ _⟩
          obtain ⟨x, hxB, hzx⟩ := Finset.mem_biUnion.mp hzcov
          refine ⟨Fin.cons b x, (mem_sierpinskiOddPerfectCode_succ_iff hm heven i _).mpr
            ⟨b, x, rfl, Or.inr ⟨hb, hxB⟩⟩, ?_⟩
          rw [mem_closedNeighborFinset_sierpinskiCons_iff]
          exact Or.inl ⟨rfl, hzx⟩
  · rw [← cons_sierpinskiExtreme]
    exact (mem_sierpinskiOddPerfectCode_succ_iff hm heven i _).mpr
      ⟨i, sierpinskiExtreme p m i, rfl, Or.inl ⟨rfl, hA_ext i⟩⟩
  · obtain ⟨c, x, rfl, ⟨rfl, _⟩ | ⟨_, hxB⟩⟩ :=
      (mem_sierpinskiOddPerfectCode_succ_iff hm heven i u).mp hu
    · rw [cons_mem_sierpinskiExtremeSet_iff] at huext
      rw [← cons_sierpinskiExtreme, huext]
    · rw [cons_mem_sierpinskiExtremeSet_iff] at huext
      exact absurd (huext ▸ sierpinskiExtreme_mem_sierpinskiExtremeSet p m c) (hB_noext i x hxB)

private lemma evenCodeInv_step_oddInner {p m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (hinv : EvenCodeInv p m)
    (hB_no_ext : ∀ i, ∀ x ∈ sierpinskiEvenAlmostCode p m i,
      sierpinskiExtreme p m i ∉
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsTwoPacking
        (sierpinskiOddInnerCode p (m + 1) : Set (Fin (m + 1) → Fin p)) ∧
      (∀ x ∈ sierpinskiOddInnerCode p (m + 1), x ∉ sierpinskiExtremeSet p (m + 1)) ∧
      (sierpinskiOddInnerCode p (m + 1)).biUnion
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).closedNeighborFinset =
        Finset.univ \ Finset.univ.image (sierpinskiExtreme p (m + 1)) := by
  rcases hinv with ⟨hB_code, hB_noext, hB_cover, -⟩
  refine ⟨?_, fun u hu ↦ ?_, ?_⟩
  · rw [isTwoPacking_coe_iff_pairwiseDisjoint]
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    obtain ⟨c₁, x₁, rfl, hx1⟩ := (mem_sierpinskiOddInnerCode_succ_iff hm heven u).mp hu
    obtain ⟨c₂, x₂, rfl, hx2⟩ := (mem_sierpinskiOddInnerCode_succ_iff hm heven v).mp hv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [← Fin.cons_self_tail w, mem_closedNeighborFinset_sierpinskiCons_iff] at hwu hwv
    rcases hwu with ⟨hb1, hw1⟩ | ⟨_, rfl, hw1⟩ <;>
      rcases hwv with ⟨hb2, hw2⟩ | ⟨_, hx2', hw2⟩
    · have hc12 : c₁ = c₂ := hb1.symm.trans hb2
      have hne : x₁ ≠ x₂ := fun h ↦ huv (by rw [hc12, h])
      rw [← hc12] at hx2
      exact Finset.disjoint_left.mp
        (disjoint_closedNeighborFinset_of_isTwoPacking (hB_code c₁) hx1 hx2 hne) hw1 hw2
    · exact hB_noext c₂ _ (hx2' ▸ hx2) (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
    · exact hB_noext c₁ _ hx1 (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
    · have hc12 : c₁ = c₂ := sierpinskiExtreme_injective hm (hw1.symm.trans hw2)
      exact huv (by rw [hc12, hx2'])
  · obtain ⟨c, x, rfl, hxB⟩ := (mem_sierpinskiOddInnerCode_succ_iff hm heven u).mp hu
    rw [cons_mem_sierpinskiExtremeSet_iff]
    intro h
    exact hB_noext c x hxB (h ▸ sierpinskiExtreme_mem_sierpinskiExtremeSet p m c)
  · ext w
    rw [← Fin.cons_self_tail w, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image]
    set b := w 0
    set z := Fin.tail w
    constructor
    · rintro ⟨u, hu, hwu⟩
      obtain ⟨c, x, rfl, hxB⟩ := (mem_sierpinskiOddInnerCode_succ_iff hm heven u).mp hu
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨j, -, hj⟩
      have hcons : Fin.cons b z = sierpinskiExtreme p (m + 1) j := hj.symm
      rw [cons_eq_sierpinskiExtreme_iff] at hcons
      rcases hcons with ⟨rfl, hz⟩
      rw [hz, mem_closedNeighborFinset_sierpinskiCons_iff] at hwu
      rcases hwu with ⟨rfl, hzx⟩ | ⟨_, rfl, _⟩
      · exact hB_no_ext b x hxB hzx
      · exact hB_noext c _ hxB (sierpinskiExtreme_mem_sierpinskiExtremeSet p m _)
    · rintro ⟨-, hnot⟩
      have hz : z ≠ sierpinskiExtreme p m b := fun h ↦
        hnot ⟨b, Finset.mem_univ _, by rw [h, cons_sierpinskiExtreme]⟩
      have hzcov : z ∈ (sierpinskiEvenAlmostCode p m b).biUnion
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset := by
        rw [hB_cover b, Finset.mem_erase]
        exact ⟨hz, Finset.mem_univ _⟩
      obtain ⟨x, hxB, hzx⟩ := Finset.mem_biUnion.mp hzcov
      refine ⟨Fin.cons b x, (mem_sierpinskiOddInnerCode_succ_iff hm heven _).mpr
        ⟨b, x, rfl, hxB⟩, ?_⟩
      rw [mem_closedNeighborFinset_sierpinskiCons_iff]
      exact Or.inl ⟨rfl, hzx⟩

private lemma evenCodeInv_step {p m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (hinv : EvenCodeInv p m) : OddCodeInv p (m + 1) := by
  have hB_no_ext : ∀ i, ∀ x ∈ sierpinskiEvenAlmostCode p m i,
      sierpinskiExtreme p m i ∉
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x := by
    intro i x hx hmem
    have hcov : sierpinskiExtreme p m i ∈ (sierpinskiEvenAlmostCode p m i).biUnion
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset :=
      Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩
    rw [hinv.2.2.1 i, Finset.mem_erase] at hcov
    exact hcov.1 rfl
  refine ⟨fun i ↦ (evenCodeInv_step_oddPerfect hm heven hinv hB_no_ext i).1,
    fun i ↦ (evenCodeInv_step_oddPerfect hm heven hinv hB_no_ext i).2.1,
    fun i ↦ (evenCodeInv_step_oddPerfect hm heven hinv hB_no_ext i).2.2,
    (evenCodeInv_step_oddInner hm heven hinv hB_no_ext).1,
    (evenCodeInv_step_oddInner hm heven hinv hB_no_ext).2.1,
    (evenCodeInv_step_oddInner hm heven hinv hB_no_ext).2.2⟩

private lemma codeInv_all (p : ℕ) :
    ∀ m, 1 ≤ m → (Odd m → OddCodeInv p m) ∧ (Even m → EvenCodeInv p m) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases n with _ | n'
    · refine ⟨fun _ ↦ oddCodeInv_one p, fun he ↦ absurd he (by decide)⟩
    · have hn : 1 ≤ n' + 1 := by omega
      obtain ⟨ih_odd, ih_even⟩ := ih hn
      rcases Nat.even_or_odd (n' + 1) with he | ho
      · refine ⟨fun _ ↦ evenCodeInv_step hn he (ih_even he), fun he2 ↦ ?_⟩
        exfalso
        rw [Nat.even_add_one] at he2
        exact he2 he
      · have hoddStep := oddCodeInv_step_evenAlmost hn ho (ih_odd ho)
        have hfullStep := oddCodeInv_step_evenFull hn ho (ih_odd ho)
        refine ⟨fun ho2 ↦ ?_, fun _ ↦
          ⟨fun i ↦ (hoddStep i).1, fun i ↦ (hoddStep i).2.1, fun i ↦ (hoddStep i).2.2,
            hfullStep.1, hfullStep.2⟩⟩
        exfalso
        rw [Nat.odd_add_one] at ho2
        exact ho2 ho

/-- For odd `m ≥ 1` and `i : Fin p`, `sierpinskiOddPerfectCode p m i` is a `1`-perfect code in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m`. -/
theorem sierpinskiOddPerfectCode_isPerfectCode {p m : ℕ} (hm : Odd m) (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsPerfectCode
      (sierpinskiOddPerfectCode p m i : Set (Fin m → Fin p)) :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  ((codeInv_all p m h1).1 hm).1 i

/-- For odd `m ≥ 1` and `i : Fin p`, the extreme vertex `sierpinskiExtreme p m i` belongs to
`sierpinskiOddPerfectCode p m i`. -/
theorem sierpinskiExtreme_mem_sierpinskiOddPerfectCode {p m : ℕ} (hm : Odd m) (i : Fin p) :
    sierpinskiExtreme p m i ∈ sierpinskiOddPerfectCode p m i :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  ((codeInv_all p m h1).1 hm).2.1 i

/-- For odd `m ≥ 1`, `sierpinskiExtreme p m i` is the unique extreme vertex in
`sierpinskiOddPerfectCode p m i`. -/
theorem eq_sierpinskiExtreme_of_mem_sierpinskiOddPerfectCode {p m : ℕ} (hm : Odd m) (i : Fin p)
    {x : Fin m → Fin p} (hx : x ∈ sierpinskiOddPerfectCode p m i)
    (hext : x ∈ sierpinskiExtremeSet p m) :
    x = sierpinskiExtreme p m i :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  ((codeInv_all p m h1).1 hm).2.2.1 i x hx hext

/-- For odd `m ≥ 1`, `sierpinskiOddInnerCode p m` is a closed-neighborhood `2`-packing in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m`. -/
theorem sierpinskiOddInnerCode_isTwoPacking {p m : ℕ} (hm : Odd m) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsTwoPacking
      (sierpinskiOddInnerCode p m : Set (Fin m → Fin p)) :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  ((codeInv_all p m h1).1 hm).2.2.2.1

/-- For odd `m ≥ 1`, `sierpinskiOddInnerCode p m` contains no extreme vertices. -/
theorem notMem_sierpinskiExtremeSet_of_mem_sierpinskiOddInnerCode {p m : ℕ} (hm : Odd m)
    {x : Fin m → Fin p} (hx : x ∈ sierpinskiOddInnerCode p m) :
    x ∉ sierpinskiExtremeSet p m :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  ((codeInv_all p m h1).1 hm).2.2.2.2.1 x hx

/-- For odd `m ≥ 1`, the closed neighborhoods of `sierpinskiOddInnerCode p m` partition the
non-extreme vertices of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m`. -/
theorem biUnion_closedNeighborFinset_sierpinskiOddInnerCode {p m : ℕ} (hm : Odd m) :
    (sierpinskiOddInnerCode p m).biUnion
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset =
      Finset.univ \ Finset.univ.image (sierpinskiExtreme p m) :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  ((codeInv_all p m h1).1 hm).2.2.2.2.2

/-- Membership characterization of the closed-neighborhood union of `sierpinskiOddInnerCode p m`
for odd `m ≥ 1`. -/
theorem mem_biUnion_closedNeighborFinset_sierpinskiOddInnerCode {p m : ℕ} (hm : Odd m)
    (x : Fin m → Fin p) :
    x ∈ (sierpinskiOddInnerCode p m).biUnion
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset ↔
      x ∉ sierpinskiExtremeSet p m := by
  rw [biUnion_closedNeighborFinset_sierpinskiOddInnerCode hm, Finset.mem_sdiff,
    Finset.mem_image, mem_sierpinskiExtremeSet]
  simp

/-- For even `m ≥ 2` and `i : Fin p`, `sierpinskiEvenAlmostCode p m i` is a closed-neighborhood
`2`-packing in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m`. -/
theorem sierpinskiEvenAlmostCode_isTwoPacking {p m : ℕ} (hm : 1 ≤ m) (he : Even m) (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsTwoPacking
      (sierpinskiEvenAlmostCode p m i : Set (Fin m → Fin p)) :=
  ((codeInv_all p m hm).2 he).1 i

/-- For even `m ≥ 2` and `i : Fin p`, `sierpinskiEvenAlmostCode p m i` contains no extreme
vertices. -/
theorem notMem_sierpinskiExtremeSet_of_mem_sierpinskiEvenAlmostCode {p m : ℕ}
    (hm : 1 ≤ m) (he : Even m) (i : Fin p) {x : Fin m → Fin p}
    (hx : x ∈ sierpinskiEvenAlmostCode p m i) :
    x ∉ sierpinskiExtremeSet p m :=
  ((codeInv_all p m hm).2 he).2.1 i x hx

/-- For even `m ≥ 2` and `i : Fin p`, the closed neighborhoods of `sierpinskiEvenAlmostCode p m i`
partition `Finset.univ.erase (sierpinskiExtreme p m i)`. -/
theorem biUnion_closedNeighborFinset_sierpinskiEvenAlmostCode {p m : ℕ}
    (hm : 1 ≤ m) (he : Even m) (i : Fin p) :
    (sierpinskiEvenAlmostCode p m i).biUnion
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset =
      Finset.univ.erase (sierpinskiExtreme p m i) :=
  ((codeInv_all p m hm).2 he).2.2.1 i

/-- For even `m ≥ 2`, `sierpinskiEvenFullCode p m` is a `1`-perfect code in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m`. -/
theorem sierpinskiEvenFullCode_isPerfectCode {p m : ℕ} (hm : 1 ≤ m) (he : Even m) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsPerfectCode
      (sierpinskiEvenFullCode p m : Set (Fin m → Fin p)) :=
  ((codeInv_all p m hm).2 he).2.2.2.1

/-- For even `m ≥ 2` and `i : Fin p`, every extreme vertex `sierpinskiExtreme p m i` belongs to
`sierpinskiEvenFullCode p m`. -/
theorem sierpinskiExtreme_mem_sierpinskiEvenFullCode {p m : ℕ}
    (hm : 1 ≤ m) (he : Even m) (i : Fin p) :
    sierpinskiExtreme p m i ∈ sierpinskiEvenFullCode p m :=
  ((codeInv_all p m hm).2 he).2.2.2.2 i

/-- For odd `m ≥ 1` and `i : Fin p`, `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` admits a
`1`-perfect code whose unique extreme vertex is `sierpinskiExtreme p m i`. -/
theorem exists_isPerfectCode_sierpinskiGraph_top_of_odd {p m : ℕ}
    (hm : Odd m) (i : Fin p) :
    ∃ P : Finset (Fin m → Fin p),
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsPerfectCode (P : Set (Fin m → Fin p)) ∧
        sierpinskiExtreme p m i ∈ P ∧
        ∀ x ∈ P, x ∈ sierpinskiExtremeSet p m → x = sierpinskiExtreme p m i :=
  ⟨sierpinskiOddPerfectCode p m i, sierpinskiOddPerfectCode_isPerfectCode hm i,
    sierpinskiExtreme_mem_sierpinskiOddPerfectCode hm i,
    fun _ hx hext ↦ eq_sierpinskiExtreme_of_mem_sierpinskiOddPerfectCode hm i hx hext⟩

/-- For even `m ≥ 2` and `i : Fin p`, `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` admits a
non-extreme closed-neighborhood `2`-packing whose closed neighborhoods partition
`Finset.univ.erase (sierpinskiExtreme p m i)`. -/
theorem exists_isTwoPacking_sierpinskiGraph_top_of_even {p m : ℕ}
    (hm : 1 ≤ m) (he : Even m) (i : Fin p) :
    ∃ B : Finset (Fin m → Fin p),
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsTwoPacking (B : Set (Fin m → Fin p)) ∧
        (∀ x ∈ B, x ∉ sierpinskiExtremeSet p m) ∧
        B.biUnion ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset =
          Finset.univ.erase (sierpinskiExtreme p m i) :=
  ⟨sierpinskiEvenAlmostCode p m i, sierpinskiEvenAlmostCode_isTwoPacking hm he i,
    fun _ hx ↦ notMem_sierpinskiExtremeSet_of_mem_sierpinskiEvenAlmostCode hm he i hx,
    biUnion_closedNeighborFinset_sierpinskiEvenAlmostCode hm he i⟩

/-- Exact cardinality formula for any non-extreme closed-neighborhood `2`-packing in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` whose closed neighborhoods cover
`Finset.univ.erase (sierpinskiExtreme p m i)`. -/
theorem card_eq_of_isTwoPacking_sierpinskiGraph_top_even {p m : ℕ}
    (hm : 1 ≤ m) (i : Fin p) {B : Finset (Fin m → Fin p)}
    (hpack : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsTwoPacking
      (B : Set (Fin m → Fin p)))
    (hnoext : ∀ x ∈ B, x ∉ sierpinskiExtremeSet p m)
    (hcov : B.biUnion ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset =
      Finset.univ.erase (sierpinskiExtreme p m i)) :
    (p + 1) * B.card = p ^ m - 1 ∧ B.card = (p ^ m - 1) / (p + 1) := by
  have hdisj : (B : Set (Fin m → Fin p)).PairwiseDisjoint
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset :=
    (isTwoPacking_coe_iff_pairwiseDisjoint B).mp hpack
  have hcard : (B.biUnion
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset).card =
      (Finset.univ.erase (sierpinskiExtreme p m i)).card := congrArg Finset.card hcov
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hsum : ∑ x ∈ B,
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x).card =
      (p + 1) * B.card := by
    calc ∑ x ∈ B, (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x).card
        = ∑ _x ∈ B, (p + 1) :=
            Finset.sum_congr rfl fun x hx ↦
              card_closedNeighborFinset_of_notMem_sierpinskiExtremeSet hm (hnoext x hx)
      _ = B.card * (p + 1) := by simp
      _ = (p + 1) * B.card := Nat.mul_comm _ _
  have hmul : (p + 1) * B.card = p ^ m - 1 := hsum.symm.trans hcard
  refine ⟨hmul, ?_⟩
  rw [← hmul, Nat.mul_div_right _ (Nat.succ_pos p)]

/-- Exact cardinality of `sierpinskiEvenAlmostCode p m i` for even `m ≥ 2`. -/
theorem card_sierpinskiEvenAlmostCode {p m : ℕ}
    (hm : 1 ≤ m) (he : Even m) (i : Fin p) :
    (p + 1) * (sierpinskiEvenAlmostCode p m i).card = p ^ m - 1 ∧
      (sierpinskiEvenAlmostCode p m i).card = (p ^ m - 1) / (p + 1) :=
  card_eq_of_isTwoPacking_sierpinskiGraph_top_even hm i
    (sierpinskiEvenAlmostCode_isTwoPacking hm he i)
    (fun _ hx ↦ notMem_sierpinskiExtremeSet_of_mem_sierpinskiEvenAlmostCode hm he i hx)
    (biUnion_closedNeighborFinset_sierpinskiEvenAlmostCode hm he i)

/-- Exact cardinality formula for any `1`-perfect code in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph m` whose unique extreme vertex is
`sierpinskiExtreme p m i`. -/
theorem card_eq_of_isPerfectCode_sierpinskiGraph_top_odd {p m : ℕ}
    (hm : 1 ≤ m) (i : Fin p) {P : Finset (Fin m → Fin p)}
    (hcode : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).IsPerfectCode
      (P : Set (Fin m → Fin p)))
    (hmem : sierpinskiExtreme p m i ∈ P)
    (hext : ∀ x ∈ P, x ∈ sierpinskiExtremeSet p m → x = sierpinskiExtreme p m i) :
    (p + 1) * P.card = p ^ m + 1 ∧ P.card = (p ^ m + 1) / (p + 1) := by
  have : NeZero p := ⟨Fin.pos i |>.ne'⟩
  obtain ⟨hdisj, hcov⟩ := (isPerfectCode_coe_iff P).mp hcode
  have hcard : (P.biUnion
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset).card =
      (Finset.univ : Finset (Fin m → Fin p)).card := congrArg Finset.card hcov
  rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hcard
  have hsplit := Finset.add_sum_erase P
    (fun x ↦ (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x).card) hmem
  have hext_card :
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset
        (sierpinskiExtreme p m i)).card = p :=
    card_closedNeighborFinset_sierpinskiExtreme hm i
  have hrest : ∑ x ∈ P.erase (sierpinskiExtreme p m i),
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x).card =
      (P.card - 1) * (p + 1) := by
    calc ∑ x ∈ P.erase (sierpinskiExtreme p m i),
          (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).closedNeighborFinset x).card
        = ∑ _x ∈ P.erase (sierpinskiExtreme p m i), (p + 1) := by
            refine Finset.sum_congr rfl fun x hx ↦
              card_closedNeighborFinset_of_notMem_sierpinskiExtremeSet hm fun hnx ↦ ?_
            rw [Finset.mem_erase] at hx
            exact hx.1 (hext x hx.2 hnx)
      _ = (P.erase (sierpinskiExtreme p m i)).card * (p + 1) := by simp
      _ = (P.card - 1) * (p + 1) := by rw [Finset.card_erase_of_mem hmem]
  have h1 : 1 ≤ P.card := Finset.card_pos.mpr ⟨_, hmem⟩
  have heq : p + (P.card - 1) * (p + 1) = p ^ m := by
    rw [← hsplit, hext_card, hrest] at hcard
    exact hcard
  have hmul : (p + 1) * P.card = p ^ m + 1 := by
    have hp : P.card = P.card - 1 + 1 := by omega
    calc (p + 1) * P.card
        = (p + 1) * (P.card - 1 + 1) := by rw [← hp]
      _ = (P.card - 1) * (p + 1) + p + 1 := by ring
      _ = p ^ m + 1 := by omega
  refine ⟨hmul, ?_⟩
  rw [← hmul, Nat.mul_div_right _ (Nat.succ_pos p)]

/-- Exact cardinality of `sierpinskiOddPerfectCode p m i` for odd `m ≥ 1`. -/
theorem card_sierpinskiOddPerfectCode {p m : ℕ}
    (hm : Odd m) (i : Fin p) :
    (p + 1) * (sierpinskiOddPerfectCode p m i).card = p ^ m + 1 ∧
      (sierpinskiOddPerfectCode p m i).card = (p ^ m + 1) / (p + 1) :=
  have h1 : 1 ≤ m := by rcases hm with ⟨t, rfl⟩; omega
  card_eq_of_isPerfectCode_sierpinskiGraph_top_odd h1 i
    (sierpinskiOddPerfectCode_isPerfectCode hm i)
    (sierpinskiExtreme_mem_sierpinskiOddPerfectCode hm i)
    (fun _ hx hext ↦ eq_sierpinskiExtreme_of_mem_sierpinskiOddPerfectCode hm i hx hext)

end CodeInvariantsAndCard

end SimpleGraph
