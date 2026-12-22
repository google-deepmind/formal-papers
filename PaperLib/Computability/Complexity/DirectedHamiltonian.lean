module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedClique
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Directed Hamiltonian Cycle: Combinatorics and $\mathrm{NP}$-Completeness

This module develops combinatorial equivalences and invariance properties for directed Hamiltonicity
(`Digraph.IsHamiltonian` from `PaperLib.Combinatorics.Digraph.TournamentSemidegree`) on
universe-polymorphic vertex types, establishes its exact correspondence with undirected graph
Hamiltonicity (`SimpleGraph.IsHamiltonian`) via `SimpleGraph.toDigraph`, and proves membership in
$\mathrm{NP}$ for `Computability.directedHamiltonianLanguage` and
`Computability.directedHamiltonianMinThreeLanguage` over `Digraph.FinDigraph` and
`Digraph.encodeFinDigraph` (from `PaperLib.Combinatorics.Digraph.DirectedClique`) under standard
Lean axioms.

## Mathematical overview

1. **Directed Hamiltonicity and simple-graph bridge (`namespace Digraph`, `SimpleGraph`)**:
   On finite vertex types of cardinality at least `2`, `Digraph.IsHamiltonian` holds if and only
   if there exists a cyclic bijection `e : Fin (Fintype.card V) ≃ V` tracing a spanning directed
   cycle (`Digraph.isHamiltonian_iff_exists_equiv`). Deleting self-loops preserves directed
   Hamiltonicity whenever `2 ≤ Fintype.card V` (`Digraph.isHamiltonian_loopless_iff_of_two_le`),
   the empty digraph on any vertex type is not Hamiltonian
   (`Digraph.not_isHamiltonian_bot`), and on `3 ≤ Fintype.card V`, `G.toDigraph.IsHamiltonian`
   coincides with `G.IsHamiltonian` (`SimpleGraph.isHamiltonian_toDigraph_iff`), with sharpness
   witnessed on `Fin 2` (`SimpleGraph.isHamiltonian_toDigraph_top_fin_two_and_not_isHamiltonian`).
2. **Decision languages and $\mathrm{NP}$ membership (`Digraph.FinDigraph`, `Computability`)**:
   Using `Digraph.FinDigraph` and its `n * n` row-major adjacency bit-string encoding
   `Digraph.encodeFinDigraph`, both `Computability.directedHamiltonianLanguage` (requiring
   `2 ≤ I.1 ∧ I.2.IsHamiltonian`) and `Computability.directedHamiltonianMinThreeLanguage`
   (`3 ≤ I.1 ∧ I.2.IsHamiltonian`) belong to `Computability.InNP` via an `n × n`
   permutation-matrix certificate verified in polynomial time.

## Main declarations

- **Combinatorics & simple-graph bridge**: `Digraph.isHamiltonian_iff_exists_equiv`,
  `Digraph.not_isHamiltonian_bot`, `Digraph.isHamiltonian_loopless_iff_of_two_le`,
  `SimpleGraph.isHamiltonian_toDigraph_iff`,
  `SimpleGraph.isHamiltonian_toDigraph_top_fin_two_and_not_isHamiltonian`.
- **Languages, witnesses, & $\mathrm{NP}$ membership**: `Computability.directedHamiltonianLanguage`,
  `Computability.directedHamiltonianMinThreeLanguage`, `Computability.directedTriangleFinDigraph`,
  `Computability.emptyThreeFinDigraph`,
  `Computability.exists_mem_and_not_mem_directedHamiltonianLanguage`,
  `Computability.directedHamiltonianLanguage_inNP`,
  `Computability.directedHamiltonianMinThreeLanguage_inNP`.

## References

* Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, Edward Lam, *A Numerically-safe
  Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition Problem*,
  arXiv:2607.15837 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

/-! ### Section 1: Directed Hamiltonicity Cyclic Equivalence, Invariance, and Simple-Graph Bridge -/

section Hamiltonian
variable {V : Type*}

private lemma mod_succ_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (i.val + 1) % n ≠ i.val := by
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]; omega

/-- On a finite vertex type `V` with `2 ≤ Fintype.card V`, `D` is Hamiltonian if and only if
there exists an equivalence `e : Fin (Fintype.card V) ≃ V` traversing a spanning directed cycle. -/
theorem isHamiltonian_iff_exists_equiv [Fintype V] {D : Digraph V} (h2 : 2 ≤ Fintype.card V) :
    D.IsHamiltonian ↔
      ∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          D.Adj (e i)
            (e ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  classical
  rw [isHamiltonian_iff]
  constructor
  · rintro ⟨C, hC, hmem⟩
    have hcard : C.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hC.nodup, ← Finset.card_univ]
      exact congrArg Finset.card (Finset.ext fun v ↦ by simp [hmem v])
    let f : Fin (Fintype.card V) → V := fun i ↦ C[i.val]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      have hmk := (List.nodup_iff_injective_getElem.mp hC.nodup)
        (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
      exact Fin.ext (Fin.mk.inj hmk)
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hbij, fun i ↦ ?_⟩
    change D.Adj (C[i.val]'(by omega)) (C[(i.val + 1) % Fintype.card V]'(by
      have := Nat.mod_lt (i.val + 1) (by omega : 0 < Fintype.card V); omega))
    by_cases hlt : i.val + 1 < Fintype.card V
    · have hmod : (i.val + 1) % Fintype.card V = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa only [hmod] using List.isChain_iff_getElem.mp hC.isChain i.val (by omega)
    · have hi_last : i.val = C.length - 1 := by omega
      have hmod0 : (i.val + 1) % Fintype.card V = 0 := by
        rw [show i.val + 1 = Fintype.card V by omega, Nat.mod_self]
      have hL : C[i.val]'(by omega) = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1
      have hH : C[(i.val + 1) % Fintype.card V]'(by
          have := Nat.mod_lt (i.val + 1) (by omega : 0 < Fintype.card V); omega) =
          C.head hC.ne_nil := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hL, hH]
      exact hC.adj_getLast_head
  · rintro ⟨e, hadj⟩
    let C : List V := (List.finRange (Fintype.card V)).map e
    have hne : C ≠ [] := by
      rw [← List.length_pos_iff, List.length_map, List.length_finRange]; omega
    have hnd : C.Nodup := (List.nodup_finRange _).map e.injective
    have hchain : C.IsChain D.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_map, List.length_finRange] at hi
      simp only [C, List.getElem_map, List.getElem_finRange]
      have hlt : i + 1 < Fintype.card V := by omega
      simpa [Nat.mod_eq_of_lt hlt] using hadj ⟨i, by omega⟩
    have hlast : D.Adj (C.getLast hne) (C.head hne) := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have hlen : C.length = Fintype.card V := by simp [C]
      simp only [C, hlen, List.getElem_map, List.getElem_finRange]
      have hlast' := hadj ⟨Fintype.card V - 1, by omega⟩
      have hmod0 : (Fintype.card V - 1 + 1) % Fintype.card V = 0 := by
        rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
      simpa [hmod0] using hlast'
    refine ⟨C, isDirectedCycle_iff.mpr ⟨hne, hnd, hchain, hlast⟩, fun v ↦ ?_⟩
    simp only [C, List.mem_map, List.mem_finRange, true_and]
    exact ⟨e.symm v, e.apply_symm_apply v⟩

/-- The empty digraph `⊥` on any vertex type is never Hamiltonian. -/
theorem not_isHamiltonian_bot : ¬ (⊥ : Digraph V).IsHamiltonian := by
  rintro ⟨C, hC, _⟩
  have h1 : 1 ≤ C.length := List.length_pos_iff.mpr hC.ne_nil
  by_cases h2 : 2 ≤ C.length
  · exact (List.isChain_iff_getElem.mp hC.isChain 0 (by omega) : (⊥ : Digraph V).Adj _ _)
  · exact (hC.adj_getLast_head : (⊥ : Digraph V).Adj _ _)

/-- Deleting self-loops preserves and reflects directed Hamiltonicity whenever `2 ≤ Fintype.card V`,
since every spanning cycle then visits at least two distinct vertices and uses no self-loop. -/
theorem isHamiltonian_loopless_iff_of_two_le [Fintype V] {D : Digraph V}
    (h2 : 2 ≤ Fintype.card V) :
    D.loopless.IsHamiltonian ↔ D.IsHamiltonian := by
  refine ⟨IsHamiltonian.mono D.loopless_le, fun h ↦ ?_⟩
  rw [isHamiltonian_iff_exists_equiv h2] at h ⊢
  obtain ⟨e, hadj⟩ := h
  refine ⟨e, fun i ↦ ?_⟩
  rw [loopless_adj]
  refine ⟨hadj i, fun heq ↦ ?_⟩
  have hfin : i = ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ := e.injective heq
  exact mod_succ_ne_self h2 i (congrArg Fin.val hfin).symm

end Hamiltonian
end Digraph

namespace SimpleGraph

/-- On a finite vertex type of cardinality at least `3`, the bidirected digraph `G.toDigraph` of a
simple graph `G` is Hamiltonian if and only if `G` is Hamiltonian as an undirected simple graph. -/
theorem isHamiltonian_toDigraph_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) :
    G.toDigraph.IsHamiltonian ↔ G.IsHamiltonian := by
  rw [Digraph.isHamiltonian_iff_exists_equiv (by omega),
    @isHamiltonian_iff_cycleGraph_isContained V _ G _ h3]
  set n := Fintype.card V
  have : NeZero n := ⟨by omega⟩
  have hn1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  constructor
  · rintro ⟨e, hadj⟩
    refine ⟨⟨⟨e, fun {u v} hc ↦ ?_⟩, e.injective⟩⟩
    rcases cycleGraph_adj'.mp hc with hsub | hsub
    · have huv : u - v = 1 := Fin.ext (hsub.trans hn1.symm)
      have hu : u = ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        rw [sub_eq_iff_eq_add.mp huv]
        ext
        simp [Fin.val_add, Nat.add_comm]
      rw [hu]
      exact (hadj v).symm
    · have hvu : v - u = 1 := Fin.ext (hsub.trans hn1.symm)
      have hv : v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        rw [sub_eq_iff_eq_add.mp hvu]
        ext
        simp [Fin.val_add, Nat.add_comm]
      rw [hv]
      exact hadj u
  · rintro ⟨c⟩
    have hbij : Function.Bijective c :=
      (Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, Fintype.card_fin n⟩
    refine ⟨Equiv.ofBijective c hbij, fun i ↦ ?_⟩
    rw [toDigraph_adj]
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hj : j = i + 1 := by
      ext
      simp [j, Fin.val_add]
    have hcadj : (cycleGraph n).Adj i j := by
      rw [cycleGraph_adj']
      right
      rw [hj, add_sub_cancel_left, hn1]
    exact c.toHom.map_rel hcadj

/-- Sharpness of `3 ≤ Fintype.card V` in `SimpleGraph.isHamiltonian_toDigraph_iff`: on `Fin 2`,
`(⊤ : SimpleGraph (Fin 2)).toDigraph` admits a directed 2-cycle whereas `(⊤ : SimpleGraph (Fin 2))`
is not Hamiltonian as a simple graph. -/
theorem isHamiltonian_toDigraph_top_fin_two_and_not_isHamiltonian :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.IsHamiltonian ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsHamiltonian := by
  refine ⟨(Digraph.isHamiltonian_iff_exists_equiv (by decide)).mpr ⟨Equiv.refl (Fin 2), fun i ↦ ?_⟩,
    not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2)⟩
  fin_cases i
  · rw [toDigraph_adj]; decide
  · rw [toDigraph_adj]; decide

end SimpleGraph

/-! ### Section 2: Directed Hamiltonian Decision Languages and Non-Vacuity Witnesses -/

namespace Computability

/-- Canonical Directed Hamiltonian Cycle decision language over `Digraph.FinDigraph`, requiring
at least `2` vertices (`2 ≤ I.1 ∧ I.2.IsHamiltonian`). -/
def directedHamiltonianLanguage : Set Digraph.FinDigraph :=
  {I | 2 ≤ I.1 ∧ I.2.IsHamiltonian}

lemma directedHamiltonianLanguage_def :
    directedHamiltonianLanguage = {I : Digraph.FinDigraph | 2 ≤ I.1 ∧ I.2.IsHamiltonian} := by rfl

@[simp, grind =]
lemma mem_directedHamiltonianLanguage_iff {I : Digraph.FinDigraph} :
    I ∈ directedHamiltonianLanguage ↔ 2 ≤ I.1 ∧ I.2.IsHamiltonian := by rfl

/-- Directed Hamiltonian Cycle decision language restricted to finite digraphs on at least `3`
vertices (`3 ≤ I.1 ∧ I.2.IsHamiltonian`), matching simple-graph cycle conventions. -/
def directedHamiltonianMinThreeLanguage : Set Digraph.FinDigraph :=
  {I | 3 ≤ I.1 ∧ I.2.IsHamiltonian}

lemma directedHamiltonianMinThreeLanguage_def :
    directedHamiltonianMinThreeLanguage =
      {I : Digraph.FinDigraph | 3 ≤ I.1 ∧ I.2.IsHamiltonian} := by rfl

@[simp, grind =]
lemma mem_directedHamiltonianMinThreeLanguage_iff {I : Digraph.FinDigraph} :
    I ∈ directedHamiltonianMinThreeLanguage ↔ 3 ≤ I.1 ∧ I.2.IsHamiltonian := by rfl

/-- Concrete positive witness: the directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def directedTriangleFinDigraph : Digraph.FinDigraph :=
  ⟨3, ⟨fun i j ↦ j.val = (i.val + 1) % 3⟩⟩

/-- Concrete negative witness: the empty digraph `⊥` on `Fin 3`. -/
def emptyThreeFinDigraph : Digraph.FinDigraph :=
  ⟨3, ⊥⟩

/-- `directedTriangleFinDigraph` belongs to `directedHamiltonianMinThreeLanguage`. -/
theorem directedTriangleFinDigraph_mem_minThree :
    directedTriangleFinDigraph ∈ directedHamiltonianMinThreeLanguage :=
  ⟨le_rfl, (Digraph.isHamiltonian_iff_exists_equiv (by decide)).mpr
    ⟨Equiv.refl (Fin 3), fun _ ↦ rfl⟩⟩

/-- `directedTriangleFinDigraph` belongs to `directedHamiltonianLanguage`. -/
theorem directedTriangleFinDigraph_mem :
    directedTriangleFinDigraph ∈ directedHamiltonianLanguage :=
  ⟨by decide, directedTriangleFinDigraph_mem_minThree.2⟩

/-- `emptyThreeFinDigraph` does not belong to `directedHamiltonianLanguage`. -/
theorem emptyThreeFinDigraph_not_mem :
    emptyThreeFinDigraph ∉ directedHamiltonianLanguage :=
  fun h ↦ Digraph.not_isHamiltonian_bot (V := Fin 3) h.2

/-- `emptyThreeFinDigraph` does not belong to `directedHamiltonianMinThreeLanguage`. -/
theorem emptyThreeFinDigraph_not_mem_minThree :
    emptyThreeFinDigraph ∉ directedHamiltonianMinThreeLanguage :=
  fun h ↦ emptyThreeFinDigraph_not_mem ⟨by decide, h.2⟩

/-- Non-vacuity: both `directedHamiltonianLanguage` and `directedHamiltonianMinThreeLanguage`
contain explicit yes- and no-instances. -/
theorem exists_mem_and_not_mem_directedHamiltonianLanguage :
    ∃ I₁ I₂ : Digraph.FinDigraph,
      I₁ ∈ directedHamiltonianMinThreeLanguage ∧
        I₁ ∈ directedHamiltonianLanguage ∧
        I₂ ∉ directedHamiltonianLanguage ∧
        I₂ ∉ directedHamiltonianMinThreeLanguage :=
  ⟨directedTriangleFinDigraph, emptyThreeFinDigraph,
    directedTriangleFinDigraph_mem_minThree, directedTriangleFinDigraph_mem,
    emptyThreeFinDigraph_not_mem, emptyThreeFinDigraph_not_mem_minThree⟩

/-! ### Section 4: Polynomial-Time Combinators and $\mathrm{NP}$ Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getD_encodeFinDigraph_of_lt (I : Digraph.FinDigraph) (i j : Fin I.1) :
    (Digraph.encodeFinDigraph I).getD (i.val * I.1 + j.val) false = true ↔ I.2.Adj i j :=
  Digraph.encodeFinDigraph_getD_eq_true_iff I i j

private lemma cube_decode {n : ℕ} (a b c : Fin n) :
    let k := a.val * (n * n) + b.val * n + c.val
    k < n * n * n ∧ k / (n * n) = a.val ∧ (k / n) % n = b.val ∧ k % n = c.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hn2 : 0 < n * n := Nat.mul_pos hn hn
  have hbc : b.val * n + c.val < n * n := by nlinarith [b.isLt, c.isLt]
  dsimp only
  refine ⟨by nlinarith [a.isLt, hbc], ?_, ?_, ?_⟩
  · rw [Nat.add_assoc, Nat.mul_comm a.val (n * n), Nat.mul_add_div hn2,
      Nat.div_eq_of_lt hbc, add_zero]
  · have hdiv1 : (a.val * (n * n) + (b.val * n + c.val)) / n = a.val * n + b.val := by
      have hrew : a.val * (n * n) + (b.val * n + c.val) = n * (a.val * n + b.val) + c.val := by ring
      rw [hrew, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, add_zero]
    rw [Nat.add_assoc, hdiv1, Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  · have hrew : a.val * (n * n) + b.val * n + c.val = n * (a.val * n + b.val) + c.val := by ring
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

private lemma computableInPolyTime_finDigraph_card :
    ComputableInPolyTime Digraph.encodeFinDigraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length Digraph.encodeFinDigraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [Digraph.length_encodeFinDigraph, Nat.sqrt_eq]

/-- Directed Hamiltonian Cycle (`directedHamiltonianLanguage`) belongs to
`InNP Digraph.encodeFinDigraph`. -/
theorem directedHamiltonianLanguage_inNP :
    InNP Digraph.encodeFinDigraph directedHamiltonianLanguage := by
  let enc := encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hD : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : Digraph.FinDigraph × List Bool ↦ Digraph.encodeFinDigraph p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : Digraph.FinDigraph × List Bool ↦ p.2) := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p : Digraph.FinDigraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finDigraph_card
  have h2 := ple (pconst 2) hN
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp hw)
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    pfst.comp (pfst.comp hN)
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((Digraph.FinDigraph × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hrow := hN.forall_lt
    ((pfst.comp hN).exists_lt (pgetD hw2 (padd (pmul hi2 hn2) psnd)))
  have hN3 := pmul (pmul hN hN) hN
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (Digraph.FinDigraph × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hN
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (Digraph.FinDigraph × List Bool) × ℕ ↦ q.1.2) := pfst.comp hw
  have hD1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (Digraph.FinDigraph × List Bool) × ℕ ↦ Digraph.encodeFinDigraph q.1.1) :=
    pfst.comp hD
  have ha := pdiv psnd (pmul hn1 hn1)
  have hb := pmod (pdiv psnd hn1) hn1
  have hc := pmod psnd hn1
  have hcolInj := hN3.forall_lt
    (((pgetD hw1 (padd (pmul ha hn1) hc)).and (pgetD hw1 (padd (pmul hb hn1) hc))).not.or
      (peq ha hb))
  have hanext := pmod (padd ha (pconst 1)) hn1
  have hcycle := hN3.forall_lt
    (((pgetD hw1 (padd (pmul ha hn1) hb)).and (pgetD hw1 (padd (pmul hanext hn1) hc))).not.or
      (pgetD hD1 (padd (pmul hb hn1) hc)))
  refine inNP_iff.mpr ⟨Polynomial.X, _,
    (((h2.and hrow).and hcolInj).and hcycle), fun I ↦ ?_⟩
  have hfin : (2 ≤ I.1 ∧ I.2.IsHamiltonian) ↔
      2 ≤ I.1 ∧ ∃ e : Fin I.1 ≃ Fin I.1,
        ∀ i : Fin I.1,
          I.2.Adj (e i) (e ⟨(i.val + 1) % I.1, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
    refine and_congr_right fun h2I ↦ ?_
    have heq :=
      Digraph.isHamiltonian_iff_exists_equiv (V := Fin I.1) (D := I.2) (by simpa using h2I)
    have hcard : Fintype.card (Fin I.1) = I.1 := Fintype.card_fin I.1
    rw [heq]
    have htr : ∀ {m : ℕ} (hm : m = I.1),
        (∃ e : Fin m ≃ Fin I.1,
          ∀ i : Fin m,
            I.2.Adj (e i) (e ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ↔
        (∃ e : Fin I.1 ≃ Fin I.1,
          ∀ i : Fin I.1,
            I.2.Adj (e i) (e ⟨(i.val + 1) % I.1, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by
      rintro m rfl; rfl
    exact htr hcard
  simp only [mem_directedHamiltonianLanguage_iff, hfin,
    Polynomial.eval_X, Digraph.length_encodeFinDigraph, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨hn, e, hadj⟩
    let P : Digraph.FinDigraph := ⟨I.1, ⟨fun i u ↦ u = e i⟩⟩
    refine ⟨Digraph.encodeFinDigraph P, by simp [P], ⟨⟨hn, fun i hi ↦ ?_⟩, fun k hk ↦ ?_⟩,
      fun k hk ↦ ?_⟩
    · refine ⟨(e ⟨i, hi⟩).val, (e ⟨i, hi⟩).isLt, ?_⟩
      exact (getD_encodeFinDigraph_of_lt P ⟨i, hi⟩ (e ⟨i, hi⟩)).mpr rfl
    · have hn0 : 0 < I.1 := by omega
      have hn02 : 0 < I.1 * I.1 := Nat.mul_pos hn0 hn0
      have ha_lt : k / (I.1 * I.1) < I.1 :=
        Nat.div_lt_of_lt_mul (by nlinarith)
      have hb_lt : (k / I.1) % I.1 < I.1 := Nat.mod_lt _ hn0
      have hc_lt : k % I.1 < I.1 := Nat.mod_lt _ hn0
      by_cases hpa : (Digraph.encodeFinDigraph P).getD (k / (I.1 * I.1) * I.1 + k % I.1) false =
          true
      · by_cases hpb :
            (Digraph.encodeFinDigraph P).getD ((k / I.1) % I.1 * I.1 + k % I.1) false = true
        · right
          have hea := (getD_encodeFinDigraph_of_lt P ⟨_, ha_lt⟩ ⟨_, hc_lt⟩).mp hpa
          have heb := (getD_encodeFinDigraph_of_lt P ⟨_, hb_lt⟩ ⟨_, hc_lt⟩).mp hpb
          exact congrArg Fin.val (e.injective (hea.symm.trans heb))
        · left; right; exact Bool.eq_false_iff.mpr hpb
      · left; left; exact Bool.eq_false_iff.mpr hpa
    · have hn0 : 0 < I.1 := by omega
      have ha_lt : k / (I.1 * I.1) < I.1 := Nat.div_lt_of_lt_mul (by nlinarith)
      have hb_lt : (k / I.1) % I.1 < I.1 := Nat.mod_lt _ hn0
      have hc_lt : k % I.1 < I.1 := Nat.mod_lt _ hn0
      have han_lt : (k / (I.1 * I.1) + 1) % I.1 < I.1 := Nat.mod_lt _ hn0
      by_cases hpa : (Digraph.encodeFinDigraph P).getD (k / (I.1 * I.1) * I.1 + (k / I.1) % I.1)
          false = true
      · by_cases hpb : (Digraph.encodeFinDigraph P).getD
            ((k / (I.1 * I.1) + 1) % I.1 * I.1 + k % I.1) false = true
        · right
          have hea : (⟨(k / I.1) % I.1, hb_lt⟩ : Fin I.1) = e ⟨k / (I.1 * I.1), ha_lt⟩ :=
            (getD_encodeFinDigraph_of_lt P ⟨_, ha_lt⟩ ⟨_, hb_lt⟩).mp hpa
          have heb : (⟨k % I.1, hc_lt⟩ : Fin I.1) = e ⟨(k / (I.1 * I.1) + 1) % I.1, han_lt⟩ :=
            (getD_encodeFinDigraph_of_lt P ⟨_, han_lt⟩ ⟨_, hc_lt⟩).mp hpb
          refine (getD_encodeFinDigraph_of_lt I ⟨_, hb_lt⟩ ⟨_, hc_lt⟩).mpr ?_
          rw [hea, heb]
          exact hadj ⟨k / (I.1 * I.1), ha_lt⟩
        · left; right; exact Bool.eq_false_iff.mpr hpb
      · left; left; exact Bool.eq_false_iff.mpr hpa
  · rintro ⟨w, _, ⟨⟨hn, hrow⟩, hcolInj⟩, hcycle⟩
    have hex : ∀ i : Fin I.1, ∃ u : Fin I.1, w.getD (i.val * I.1 + u.val) false = true := fun i ↦ by
      rcases hrow i.val i.isLt with ⟨u, hu, hwu⟩
      exact ⟨⟨u, hu⟩, hwu⟩
    let f : Fin I.1 → Fin I.1 := fun i ↦ Classical.choose (hex i)
    have hf : ∀ i : Fin I.1, w.getD (i.val * I.1 + (f i).val) false = true :=
      fun i ↦ Classical.choose_spec (hex i)
    have hfinj : Function.Injective f := by
      intro i j hij
      rcases cube_decode i j (f i) with ⟨hk, hka, hkb, hkc⟩
      rcases hcolInj _ hk with (hfalse | hfalse) | heq
      · rw [hka, hkc, hf i] at hfalse; exact Bool.noConfusion hfalse
      · rw [hkb, hkc, hij, hf j] at hfalse; exact Bool.noConfusion hfalse
      · rw [hka, hkb] at heq; exact Fin.ext heq
    let e : Fin I.1 ≃ Fin I.1 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨hn, e, fun i ↦ ?_⟩
    let inext : Fin I.1 := ⟨(i.val + 1) % I.1, Nat.mod_lt _ (by omega)⟩
    rcases cube_decode i (e i) (e inext) with ⟨hk, hka, hkb, hkc⟩
    rcases hcycle _ hk with (hfalse | hfalse) | hbit
    · rw [hka, hkb] at hfalse
      have he : e i = f i := Equiv.ofBijective_apply _ _ i
      rw [he, hf i] at hfalse; exact Bool.noConfusion hfalse
    · rw [hka, hkc] at hfalse
      have he : e inext = f inext := Equiv.ofBijective_apply _ _ inext
      change w.getD (inext.val * I.1 + (e inext).val) false = false at hfalse
      rw [he, hf inext] at hfalse; exact Bool.noConfusion hfalse
    · rw [hkb, hkc] at hbit
      exact (getD_encodeFinDigraph_of_lt I (e i) (e inext)).mp hbit

/-- The `3 ≤ I.1`-restricted Directed Hamiltonian Cycle language belongs to
`InNP Digraph.encodeFinDigraph`. -/
theorem directedHamiltonianMinThreeLanguage_inNP :
    InNP Digraph.encodeFinDigraph directedHamiltonianMinThreeLanguage := by
  have h3P : InP Digraph.encodeFinDigraph {I : Digraph.FinDigraph | decide (3 ≤ I.1) = true} :=
    InP.of_bool_computableInPolyTime _ (ple (pconst 3) computableInPolyTime_finDigraph_card)
  have heq : directedHamiltonianMinThreeLanguage =
      directedHamiltonianLanguage ∩ {I : Digraph.FinDigraph | decide (3 ≤ I.1) = true} := by
    ext I
    simp only [mem_directedHamiltonianMinThreeLanguage_iff, Set.mem_inter_iff,
      mem_directedHamiltonianLanguage_iff, Set.mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun ⟨h3, h⟩ ↦ ⟨⟨by omega, h⟩, h3⟩, fun ⟨⟨_, h⟩, h3⟩ ↦ ⟨h3, h⟩⟩
  rw [heq]
  exact directedHamiltonianLanguage_inNP.inter_inP h3P

end Computability
