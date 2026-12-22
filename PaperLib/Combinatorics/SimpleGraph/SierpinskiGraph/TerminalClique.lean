/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Terminal Cliques, Bridging Endpoints, and Outside Neighbors in Sierpiński Graphs

Structural theory of terminal cliques $Q_u = \{u a : a \in [p]\}$, inter-clique bridging edges,
and unique external neighbors in classical Sierpiński graphs
$S_p^{m+1} = ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1))$.

## Main declarations

- **`Fin.snoc` adjacency and extreme-vertex recursion**:
  `SimpleGraph.sierpinskiGraph_top_succ_adj_snoc_iff`,
  `SimpleGraph.sierpinskiExtreme_succ_eq_snoc`,
  `SimpleGraph.init_sierpinskiExtreme`,
  `SimpleGraph.sierpinskiExtreme_init_of_mem_sierpinskiExtremeSet`,
  `SimpleGraph.snoc_sierpinskiExtreme_mem_sierpinskiExtremeSet_iff`,
  `SimpleGraph.decidableMemSierpinskiExtremeSet`.
- **Terminal cliques**:
  `SimpleGraph.sierpinskiTerminalClique`,
  `SimpleGraph.sierpinskiTerminalClique_def`,
  `SimpleGraph.mem_sierpinskiTerminalClique`,
  `SimpleGraph.snoc_mem_sierpinskiTerminalClique`,
  `SimpleGraph.card_sierpinskiTerminalClique`,
  `SimpleGraph.disjoint_sierpinskiTerminalClique`,
  `SimpleGraph.isClique_sierpinskiTerminalClique`.
- **Bridging endpoints**:
  `SimpleGraph.adj_of_snoc_adj_ne`,
  `SimpleGraph.init_adj_of_adj_ne_init`,
  `SimpleGraph.existsUnique_snoc_adj_of_adj`,
  `SimpleGraph.sierpinskiBridgeEndpoint`,
  `SimpleGraph.init_sierpinskiBridgeEndpoint`,
  `SimpleGraph.sierpinskiBridgeEndpoint_mem`,
  `SimpleGraph.sierpinskiBridgeEndpoint_adj_swap`,
  `SimpleGraph.eq_sierpinskiBridgeEndpoint_of_adj`,
  `SimpleGraph.eq_sierpinskiBridgeEndpoint_right_of_adj`,
  `SimpleGraph.sierpinskiBridgeEndpoint_inj_right`,
  `SimpleGraph.ne_init_of_adj_outside_same_sierpinskiTerminalClique`.
- **Unique outside neighbors, neighbor finsets, and degrees**:
  `SimpleGraph.sierpinskiOutNeighbor`,
  `SimpleGraph.sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique`,
  `SimpleGraph.adj_sierpinskiOutNeighbor`,
  `SimpleGraph.eq_sierpinskiExtreme_init_of_adj_sierpinskiExtreme`,
  `SimpleGraph.eq_sierpinskiOutNeighbor_of_adj`,
  `SimpleGraph.adj_notMem_sierpinskiTerminalClique_unique`,
  `SimpleGraph.notMem_sierpinskiExtremeSet_iff_exists_adj_notMem_sierpinskiTerminalClique`,
  `SimpleGraph.sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet`,
  `SimpleGraph.sierpinskiOutNeighbor_sierpinskiOutNeighbor`,
  `SimpleGraph.init_adj_init_sierpinskiOutNeighbor`,
  `SimpleGraph.sierpinskiOutNeighbor_eq_sierpinskiBridgeEndpoint`,
  `SimpleGraph.ne_sierpinskiOutNeighbor_of_ne`,
  `SimpleGraph.exists_adj_outside_snoc_sierpinskiExtreme_iff`,
  `SimpleGraph.neighborFinset_sierpinskiExtreme`,
  `SimpleGraph.neighborFinset_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet`,
  `SimpleGraph.degree_sierpinskiGraph_top_of_mem_sierpinskiExtremeSet`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Qingcheng Zeng, Yumei Xue, Cheng Zeng, Dehui Wang, *Secure Domination in Odd-order Sierpinski
  Graphs*, arXiv:2610.28222 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. `Fin.snoc` Adjacency and Extreme-Vertex Recursion -/

section SnocAndExtreme

private theorem sierpinskiGraph_top_adj_unique_index {p n : ℕ} {u v : Fin n → Fin p}
    {h₁ h₂ : Fin n}
    (h1 : (∀ t < h₁, u t = v t) ∧ u h₁ ≠ v h₁ ∧ (∀ t > h₁, u t = v h₁ ∧ v t = u h₁))
    (h2 : (∀ t < h₂, u t = v t) ∧ u h₂ ≠ v h₂ ∧ (∀ t > h₂, u t = v h₂ ∧ v t = u h₂)) :
    h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · exact absurd (h2.1 h₁ hlt) h1.2.1
  · rfl
  · exact absurd (h1.1 h₂ hgt) h2.2.1

/-- Characterization of adjacency in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)`
in `Fin.snoc` form. -/
theorem sierpinskiGraph_top_succ_adj_snoc_iff {p m : ℕ} {u v : Fin m → Fin p}
    {a b : Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj (Fin.snoc u a) (Fin.snoc v b) ↔
      (u = v ∧ a ≠ b) ∨
        (∃ h : Fin m, (∀ t < h, u t = v t) ∧ u h ≠ v h ∧
          (∀ t > h, u t = v h ∧ v t = u h) ∧ a = v h ∧ b = u h) := by
  rw [sierpinskiGraph_top_adj]
  constructor
  · rintro ⟨h, hlt, hne, hgt⟩
    induction h using Fin.lastCases with
    | last =>
      refine Or.inl ⟨funext fun t ↦ ?_, ?_⟩
      · simpa using hlt t.castSucc (Fin.castSucc_lt_last t)
      · simpa using hne
    | cast h₀ =>
      refine Or.inr ⟨h₀, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_, ?_⟩
      · simpa using hlt t.castSucc (Fin.castSucc_lt_castSucc_iff.mpr ht)
      · simpa using hne
      · simpa using hgt t.castSucc (Fin.castSucc_lt_castSucc_iff.mpr ht)
      · simpa using (hgt (Fin.last m) (Fin.castSucc_lt_last h₀)).1
      · simpa using (hgt (Fin.last m) (Fin.castSucc_lt_last h₀)).2
  · rintro (⟨rfl, hab⟩ | ⟨h₀, hlt, hne, hgt, ha, hb⟩)
    · refine ⟨Fin.last m, fun t ht ↦ ?_, by simpa using hab, fun t ht ↦ ?_⟩
      · obtain ⟨t₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt ht)
        simp
      · exact absurd ht (not_lt_of_ge (Fin.le_last t))
    · refine ⟨h₀.castSucc, fun t ht ↦ ?_, by simpa using hne, fun t ht ↦ ?_⟩
      · have hlt_last : t < Fin.last m := lt_trans ht (Fin.castSucc_lt_last h₀)
        obtain ⟨t₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hlt_last)
        simpa using hlt t₀ (Fin.castSucc_lt_castSucc_iff.mp ht)
      · induction t using Fin.lastCases with
        | last => simpa using ⟨ha, hb⟩
        | cast t₀ => simpa using hgt t₀ (Fin.castSucc_lt_castSucc_iff.mp ht)

/-- Appending symbol `i` to `sierpinskiExtreme p m i` yields `sierpinskiExtreme p (m + 1) i`. -/
theorem sierpinskiExtreme_succ_eq_snoc (p m : ℕ) (i : Fin p) :
    sierpinskiExtreme p (m + 1) i = Fin.snoc (sierpinskiExtreme p m i) i := by
  ext t
  induction t using Fin.lastCases <;> simp

/-- Dropping the last coordinate of `sierpinskiExtreme p (m + 1) i` gives
`sierpinskiExtreme p m i`. -/
@[simp]
theorem init_sierpinskiExtreme (p m : ℕ) (i : Fin p) :
    Fin.init (sierpinskiExtreme p (m + 1) i) = sierpinskiExtreme p m i := by
  ext t
  simp [Fin.init_def]

/-- The `Fin.init` prefix of any extreme vertex in `sierpinskiExtremeSet p (m + 1)` belongs to
`sierpinskiExtremeSet p m`. -/
theorem sierpinskiExtreme_init_of_mem_sierpinskiExtremeSet {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∈ sierpinskiExtremeSet p (m + 1)) : Fin.init x ∈ sierpinskiExtremeSet p m := by
  obtain ⟨i, rfl⟩ := mem_sierpinskiExtremeSet.mp hx
  rw [init_sierpinskiExtreme]
  exact sierpinskiExtreme_mem_sierpinskiExtremeSet p m i

/-- For `1 ≤ m`, `Fin.snoc (sierpinskiExtreme p m i) a` is extreme iff `a = i`. -/
theorem snoc_sierpinskiExtreme_mem_sierpinskiExtremeSet_iff {p m : ℕ} (hm : 1 ≤ m)
    (i a : Fin p) :
    Fin.snoc (sierpinskiExtreme p m i) a ∈ sierpinskiExtremeSet p (m + 1) ↔ a = i := by
  rw [mem_sierpinskiExtremeSet]
  constructor
  · rintro ⟨j, hj⟩
    have h0m : (0 : ℕ) < m := by omega
    have h0 : j = i := by
      have hcon := congr_fun hj (⟨0, by omega⟩ : Fin (m + 1))
      simpa [Fin.snoc, h0m] using hcon
    have hlast : j = a := by
      simpa using congr_fun hj (Fin.last m)
    exact hlast.symm.trans h0
  · intro hai
    subst hai
    exact ⟨_, sierpinskiExtreme_succ_eq_snoc p m _⟩

/-- Computable decidability of membership in `SimpleGraph.sierpinskiExtremeSet p n`. -/
instance decidableMemSierpinskiExtremeSet (p n : ℕ) :
    DecidablePred (· ∈ sierpinskiExtremeSet p n) := fun u ↦
  decidable_of_iff' (∃ i : Fin p, sierpinskiExtreme p n i = u) mem_sierpinskiExtremeSet

end SnocAndExtreme

/-! ### 2. Terminal Cliques -/

section TerminalCliques

/-- The terminal clique $Q_u = \{u a : a \in [p]\}$ in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)` indexed by `u : Fin m → Fin p`. -/
def sierpinskiTerminalClique (p m : ℕ) (u : Fin m → Fin p) :
    Finset (Fin (m + 1) → Fin p) :=
  Finset.univ.image (Fin.snoc u)

/-- Definitional expansion of `SimpleGraph.sierpinskiTerminalClique`. -/
theorem sierpinskiTerminalClique_def (p m : ℕ) (u : Fin m → Fin p) :
    sierpinskiTerminalClique p m u = Finset.univ.image (Fin.snoc u) := by
  unfold sierpinskiTerminalClique; rfl

/-- Membership characterization for `SimpleGraph.sierpinskiTerminalClique`. -/
@[simp]
theorem mem_sierpinskiTerminalClique {p m : ℕ} {u : Fin m → Fin p}
    {x : Fin (m + 1) → Fin p} :
    x ∈ sierpinskiTerminalClique p m u ↔ Fin.init x = u := by
  rw [sierpinskiTerminalClique, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨x (Fin.last m), Finset.mem_univ _, Fin.snoc_init_self x⟩

/-- Appending any symbol `a : Fin p` to `u` yields a member of
`SimpleGraph.sierpinskiTerminalClique p m u`. -/
theorem snoc_mem_sierpinskiTerminalClique (p m : ℕ) (u : Fin m → Fin p) (a : Fin p) :
    Fin.snoc u a ∈ sierpinskiTerminalClique p m u := by
  simp

/-- Every terminal clique `SimpleGraph.sierpinskiTerminalClique p m u` has cardinality `p`. -/
@[simp]
theorem card_sierpinskiTerminalClique (p m : ℕ) (u : Fin m → Fin p) :
    (sierpinskiTerminalClique p m u).card = p := by
  rw [sierpinskiTerminalClique,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Fin.snoc_inj.mp h).2)]
  simp

/-- Distinct base words `u ≠ v` index disjoint terminal cliques. -/
theorem disjoint_sierpinskiTerminalClique {p m : ℕ} {u v : Fin m → Fin p} (huv : u ≠ v) :
    Disjoint (sierpinskiTerminalClique p m u) (sierpinskiTerminalClique p m v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  rw [mem_sierpinskiTerminalClique] at hxu hxv
  exact huv (hxu.symm.trans hxv)

/-- Each terminal clique `SimpleGraph.sierpinskiTerminalClique p m u` is a clique in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)`. -/
theorem isClique_sierpinskiTerminalClique (p m : ℕ) (u : Fin m → Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).IsClique
      (sierpinskiTerminalClique p m u : Set (Fin (m + 1) → Fin p)) := by
  intro x hx y hy hne
  rw [Finset.mem_coe, mem_sierpinskiTerminalClique] at hx hy
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx, hy] at hne ⊢
  refine (sierpinskiGraph_top_succ_adj_snoc_iff).mpr (Or.inl ⟨rfl, ?_⟩)
  intro heq
  apply hne
  rw [heq]

end TerminalCliques

/-! ### 3. Bridging Endpoints -/

section BridgeEndpoints

/-- Any edge between `Fin.snoc u a` and `Fin.snoc v b` with `u ≠ v` projects to an edge
between `u` and `v` at level `m`. -/
theorem adj_of_snoc_adj_ne {p m : ℕ} {u v : Fin m → Fin p} (huv : u ≠ v) {a b : Fin p}
    (hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
      (Fin.snoc u a) (Fin.snoc v b)) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v := by
  rcases (sierpinskiGraph_top_succ_adj_snoc_iff).mp hadj with
    ⟨h, -⟩ | ⟨h, hlt, hne, hgt, -, -⟩
  · exact absurd h huv
  · exact sierpinskiGraph_top_adj.mpr ⟨h, hlt, hne, hgt⟩

/-- Any edge between `x` and `y` with `Fin.init x ≠ Fin.init y` projects to an edge between
`Fin.init x` and `Fin.init y` at level `m`. -/
theorem init_adj_of_adj_ne_init {p m : ℕ} {x y : Fin (m + 1) → Fin p}
    (hxy : Fin.init x ≠ Fin.init y)
    (hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj (Fin.init x) (Fin.init y) := by
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y] at hadj
  exact adj_of_snoc_adj_ne hxy hadj

/-- Every edge `u ~ v` at level `m` lifts to a unique bridging edge between `Q_u` and `Q_v`. -/
theorem existsUnique_snoc_adj_of_adj {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    ∃! q : Fin p × Fin p,
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
        (Fin.snoc u q.1) (Fin.snoc v q.2) := by
  obtain ⟨h, hlt, hne, hgt⟩ := sierpinskiGraph_top_adj.mp huv
  refine ⟨(v h, u h), ?_, ?_⟩
  · exact (sierpinskiGraph_top_succ_adj_snoc_iff).mpr
      (Or.inr ⟨h, hlt, hne, hgt, rfl, rfl⟩)
  · rintro ⟨a, b⟩ hab
    rcases (sierpinskiGraph_top_succ_adj_snoc_iff).mp hab with
      ⟨heq, -⟩ | ⟨h', hlt', hne', hgt', ha, hb⟩
    · exact absurd heq huv.ne
    · have hh : h' = h :=
        sierpinskiGraph_top_adj_unique_index ⟨hlt', hne', hgt'⟩ ⟨hlt, hne, hgt⟩
      subst hh
      exact Prod.ext ha hb

private noncomputable def adjWitnessIdx {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) : Fin m :=
  Classical.choose (sierpinskiGraph_top_adj.mp huv)

private theorem adjWitnessIdx_spec {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    (∀ t < adjWitnessIdx huv, u t = v t) ∧
      u (adjWitnessIdx huv) ≠ v (adjWitnessIdx huv) ∧
      (∀ t > adjWitnessIdx huv, u t = v (adjWitnessIdx huv) ∧ v t = u (adjWitnessIdx huv)) :=
  Classical.choose_spec (sierpinskiGraph_top_adj.mp huv)

/-- For adjacent vertices `u` and `v` at level `m`, the unique endpoint in
`SimpleGraph.sierpinskiTerminalClique p m u` of the bridging edge to `v`'s terminal clique. -/
noncomputable def sierpinskiBridgeEndpoint {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    Fin (m + 1) → Fin p :=
  Fin.snoc u (v (adjWitnessIdx huv))

/-- The `Fin.init` prefix of `SimpleGraph.sierpinskiBridgeEndpoint huv` is `u`. -/
@[simp]
theorem init_sierpinskiBridgeEndpoint {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    Fin.init (sierpinskiBridgeEndpoint huv) = u := by
  simp [sierpinskiBridgeEndpoint]

/-- `SimpleGraph.sierpinskiBridgeEndpoint huv` lies in
`SimpleGraph.sierpinskiTerminalClique p m u`. -/
theorem sierpinskiBridgeEndpoint_mem {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    sierpinskiBridgeEndpoint huv ∈ sierpinskiTerminalClique p m u := by
  simp

private theorem adjWitnessIdx_symm {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    adjWitnessIdx huv = adjWitnessIdx huv.symm := by
  have h1 := adjWitnessIdx_spec huv
  have h2 := adjWitnessIdx_spec huv.symm
  exact sierpinskiGraph_top_adj_unique_index h1
    ⟨fun t ht ↦ (h2.1 t ht).symm, h2.2.1.symm, fun t ht ↦ ⟨(h2.2.2 t ht).2, (h2.2.2 t ht).1⟩⟩

/-- For any edge `huv : Adj u v`, `sierpinskiBridgeEndpoint huv` and
`sierpinskiBridgeEndpoint huv.symm` are adjacent at level `m + 1`. -/
theorem sierpinskiBridgeEndpoint_adj_swap {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
      (sierpinskiBridgeEndpoint huv) (sierpinskiBridgeEndpoint huv.symm) := by
  have hspec := adjWitnessIdx_spec huv
  have hcho := adjWitnessIdx_symm huv
  rw [sierpinskiBridgeEndpoint, sierpinskiBridgeEndpoint, ← hcho]
  exact (sierpinskiGraph_top_succ_adj_snoc_iff).mpr
    (Or.inr ⟨adjWitnessIdx huv, hspec.1, hspec.2.1, hspec.2.2, rfl, rfl⟩)

/-- Any edge between `Q_u` and `Q_v` has left endpoint equal to
`SimpleGraph.sierpinskiBridgeEndpoint huv`. -/
theorem eq_sierpinskiBridgeEndpoint_of_adj {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v)
    {x y : Fin (m + 1) → Fin p}
    (hx : x ∈ sierpinskiTerminalClique p m u)
    (hy : y ∈ sierpinskiTerminalClique p m v)
    (hxy : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y) :
    x = sierpinskiBridgeEndpoint huv := by
  rw [mem_sierpinskiTerminalClique] at hx hy
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx, hy] at hxy
  rcases (sierpinskiGraph_top_succ_adj_snoc_iff).mp hxy with
    ⟨heq, -⟩ | ⟨h', hlt', hne', hgt', ha, -⟩
  · exact absurd heq huv.ne
  · have hspec := adjWitnessIdx_spec huv
    have hh : h' = adjWitnessIdx huv :=
      sierpinskiGraph_top_adj_unique_index ⟨hlt', hne', hgt'⟩ hspec
    rw [← Fin.snoc_init_self x, hx, sierpinskiBridgeEndpoint, ha, hh]

/-- Any edge between `Q_u` and `Q_v` has right endpoint equal to
`SimpleGraph.sierpinskiBridgeEndpoint huv.symm`. -/
theorem eq_sierpinskiBridgeEndpoint_right_of_adj {p m : ℕ} {u v : Fin m → Fin p}
    (huv : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v)
    {x y : Fin (m + 1) → Fin p}
    (hx : x ∈ sierpinskiTerminalClique p m u)
    (hy : y ∈ sierpinskiTerminalClique p m v)
    (hxy : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y) :
    y = sierpinskiBridgeEndpoint huv.symm :=
  eq_sierpinskiBridgeEndpoint_of_adj huv.symm hy hx hxy.symm

end BridgeEndpoints

/-! ### 4. Unique Outside Neighbors, Neighbor Finsets, and Degrees -/

section OutNeighborsAndDegrees

private def diffLastFinset {p m : ℕ} (x : Fin (m + 1) → Fin p) : Finset (Fin m) :=
  Finset.univ.filter fun t ↦ x t.castSucc ≠ x (Fin.last m)

private theorem mem_diffLastFinset {p m : ℕ} {x : Fin (m + 1) → Fin p} {t : Fin m} :
    t ∈ diffLastFinset x ↔ x t.castSucc ≠ x (Fin.last m) := by
  simp [diffLastFinset]

private theorem diffLastFinset_nonempty {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) : (diffLastFinset x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply hx
  refine mem_sierpinskiExtremeSet.mpr ⟨x (Fin.last m), funext fun t ↦ ?_⟩
  induction t using Fin.lastCases with
  | last => simp
  | cast t₀ =>
    by_contra hdiff
    simp only [sierpinskiExtreme_apply] at hdiff
    have ht₀ : t₀ ∈ diffLastFinset x := mem_diffLastFinset.mpr (Ne.symm hdiff)
    rw [hne] at ht₀
    exact Finset.notMem_empty t₀ ht₀

private def diffLastMax {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) : Fin m :=
  (diffLastFinset x).max' (diffLastFinset_nonempty hx)

private theorem diffLastMax_ne {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    x (diffLastMax hx).castSucc ≠ x (Fin.last m) :=
  mem_diffLastFinset.mp (Finset.max'_mem (diffLastFinset x) (diffLastFinset_nonempty hx))

private theorem eq_last_of_diffLastMax_lt {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) {t₀ : Fin m} (ht₀ : diffLastMax hx < t₀) :
    x t₀.castSucc = x (Fin.last m) := by
  by_contra hdiff
  have hmem : t₀ ∈ diffLastFinset x := mem_diffLastFinset.mpr hdiff
  exact absurd (Finset.le_max' (diffLastFinset x) t₀ hmem) (not_le_of_gt ht₀)

/-- For a non-extreme vertex `x ∉ sierpinskiExtremeSet p (m + 1)`, its unique neighbor outside
`SimpleGraph.sierpinskiTerminalClique p m (Fin.init x)`. -/
def sierpinskiOutNeighbor {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) : Fin (m + 1) → Fin p :=
  fun t ↦
    if t < (diffLastMax hx).castSucc then x t
    else if t = (diffLastMax hx).castSucc then x (Fin.last m)
    else x (diffLastMax hx).castSucc

private theorem sierpinskiOutNeighbor_apply_lt {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) {t : Fin (m + 1)}
    (ht : t < (diffLastMax hx).castSucc) :
    sierpinskiOutNeighbor hx t = x t := by
  simp [sierpinskiOutNeighbor, ht]

private theorem sierpinskiOutNeighbor_apply_eq {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    sierpinskiOutNeighbor hx (diffLastMax hx).castSucc = x (Fin.last m) := by
  simp [sierpinskiOutNeighbor]

private theorem sierpinskiOutNeighbor_apply_gt {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) {t : Fin (m + 1)}
    (ht : (diffLastMax hx).castSucc < t) :
    sierpinskiOutNeighbor hx t = x (diffLastMax hx).castSucc := by
  have h1 : ¬ t < (diffLastMax hx).castSucc := not_lt_of_gt ht
  have h2 : t ≠ (diffLastMax hx).castSucc := ne_of_gt ht
  simp [sierpinskiOutNeighbor, h1, h2]

/-- `SimpleGraph.sierpinskiOutNeighbor hx` does not belong to `x`'s own terminal clique. -/
theorem sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique {p m : ℕ}
    {x : Fin (m + 1) → Fin p} (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    sierpinskiOutNeighbor hx ∉ sierpinskiTerminalClique p m (Fin.init x) := by
  rw [mem_sierpinskiTerminalClique]
  intro heq
  have hval : sierpinskiOutNeighbor hx (diffLastMax hx).castSucc =
      x (diffLastMax hx).castSucc := by
    simpa [Fin.init_def] using congr_fun heq (diffLastMax hx)
  rw [sierpinskiOutNeighbor_apply_eq hx] at hval
  exact diffLastMax_ne hx hval.symm

/-- Every non-extreme vertex `x` is adjacent to `SimpleGraph.sierpinskiOutNeighbor hx`. -/
theorem adj_sierpinskiOutNeighbor {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x (sierpinskiOutNeighbor hx) := by
  rw [sierpinskiGraph_top_adj]
  refine ⟨(diffLastMax hx).castSucc, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · exact (sierpinskiOutNeighbor_apply_lt hx ht).symm
  · rw [sierpinskiOutNeighbor_apply_eq hx]
    exact diffLastMax_ne hx
  · rw [sierpinskiOutNeighbor_apply_eq hx, sierpinskiOutNeighbor_apply_gt hx ht]
    refine ⟨?_, rfl⟩
    induction t using Fin.lastCases with
    | last => rfl
    | cast t₀ => exact eq_last_of_diffLastMax_lt hx (Fin.castSucc_lt_castSucc_iff.mp ht)

/-- Every neighbor of the global extreme vertex `sierpinskiExtreme p (m + 1) i` lies in
`SimpleGraph.sierpinskiTerminalClique p m (sierpinskiExtreme p m i)`. -/
theorem eq_sierpinskiExtreme_init_of_adj_sierpinskiExtreme {p m : ℕ} {i : Fin p}
    {y : Fin (m + 1) → Fin p}
    (h : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
      (sierpinskiExtreme p (m + 1) i) y) :
    y ∈ sierpinskiTerminalClique p m (sierpinskiExtreme p m i) := by
  obtain ⟨idx, hlt, hne, hgt⟩ := sierpinskiGraph_top_adj.mp h
  have hidx : idx = Fin.last m := by
    by_contra hne_last
    have hlt_last : idx < Fin.last m := Fin.lt_last_iff_ne_last.mpr hne_last
    have heq := (hgt (Fin.last m) hlt_last).1
    simp only [sierpinskiExtreme_apply] at heq hne
    exact hne heq
  subst hidx
  rw [mem_sierpinskiTerminalClique]
  funext t
  simpa [Fin.init_def] using (hlt t.castSucc (Fin.castSucc_lt_last t)).symm

/-- Any neighbor `y` of a non-extreme vertex `x` outside `x`'s terminal clique equals
`SimpleGraph.sierpinskiOutNeighbor hx`. -/
theorem eq_sierpinskiOutNeighbor_of_adj {p m : ℕ} {x y : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1))
    (hy : y ∉ sierpinskiTerminalClique p m (Fin.init x))
    (hxy : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y) :
    y = sierpinskiOutNeighbor hx := by
  rw [mem_sierpinskiTerminalClique] at hy
  obtain ⟨idx, hlt, hne, hgt⟩ := sierpinskiGraph_top_adj.mp hxy
  have hne_last : idx ≠ Fin.last m := by
    rintro rfl
    apply hy
    funext t
    simpa [Fin.init_def] using (hlt t.castSucc (Fin.castSucc_lt_last t)).symm
  obtain ⟨h₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hne_last
  have h1_mem : h₁ ∈ diffLastFinset x := by
    have hlast := (hgt (Fin.last m) (Fin.castSucc_lt_last h₁)).1
    rw [mem_diffLastFinset]
    intro heq
    exact hne (heq.trans hlast)
  have hh : h₁ = diffLastMax hx := by
    refine le_antisymm (Finset.le_max' (diffLastFinset x) h₁ h1_mem) ?_
    by_contra hlt_max
    have h1_lt_0 : h₁ < diffLastMax hx := not_le.mp hlt_max
    have hlt_cast : h₁.castSucc < (diffLastMax hx).castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr h1_lt_0
    have hcontra := (hgt (diffLastMax hx).castSucc hlt_cast).1
    have hlast := (hgt (Fin.last m) (Fin.castSucc_lt_last h₁)).1
    exact diffLastMax_ne hx (hcontra.trans hlast.symm)
  funext t
  rcases lt_trichotomy t (diffLastMax hx).castSucc with hlt_t | rfl | hgt_t
  · rw [sierpinskiOutNeighbor_apply_lt hx hlt_t]
    exact (hlt t (hh ▸ hlt_t)).symm
  · rw [sierpinskiOutNeighbor_apply_eq hx]
    have hlast := (hgt (Fin.last m) (Fin.castSucc_lt_last h₁)).1
    rw [hh] at hlast
    exact hlast.symm
  · rw [sierpinskiOutNeighbor_apply_gt hx hgt_t]
    have hgt' : h₁.castSucc < t := hh ▸ hgt_t
    exact (hgt t hgt').2.trans (congr_arg (fun z ↦ x z.castSucc) hh)

/-- Any vertex `x` has at most one neighbor outside `x`'s terminal clique. -/
theorem adj_notMem_sierpinskiTerminalClique_unique {p m : ℕ}
    {x y₁ y₂ : Fin (m + 1) → Fin p}
    (hy₁ : y₁ ∉ sierpinskiTerminalClique p m (Fin.init x))
    (h₁ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y₁)
    (hy₂ : y₂ ∉ sierpinskiTerminalClique p m (Fin.init x))
    (h₂ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y₂) :
    y₁ = y₂ := by
  have hx : x ∉ sierpinskiExtremeSet p (m + 1) := by
    intro hmem
    obtain ⟨i, rfl⟩ := mem_sierpinskiExtremeSet.mp hmem
    rw [init_sierpinskiExtreme] at hy₁
    exact hy₁ (eq_sierpinskiExtreme_init_of_adj_sierpinskiExtreme h₁)
  exact (eq_sierpinskiOutNeighbor_of_adj hx hy₁ h₁).trans
    (eq_sierpinskiOutNeighbor_of_adj hx hy₂ h₂).symm

/-- A vertex `x` is non-extreme iff it has a neighbor outside its own terminal clique. -/
theorem notMem_sierpinskiExtremeSet_iff_exists_adj_notMem_sierpinskiTerminalClique {p m : ℕ}
    (x : Fin (m + 1) → Fin p) :
    x ∉ sierpinskiExtremeSet p (m + 1) ↔
      ∃ y ∉ sierpinskiTerminalClique p m (Fin.init x),
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x y := by
  constructor
  · intro hx
    exact ⟨sierpinskiOutNeighbor hx, sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique hx,
      adj_sierpinskiOutNeighbor hx⟩
  · rintro ⟨y, hy, hxy⟩ hmem
    obtain ⟨i, rfl⟩ := mem_sierpinskiExtremeSet.mp hmem
    rw [init_sierpinskiExtreme] at hy
    exact hy (eq_sierpinskiExtreme_init_of_adj_sierpinskiExtreme hxy)

/-- The unique outside neighbor of a non-extreme vertex is again non-extreme. -/
theorem sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet {p m : ℕ}
    {x : Fin (m + 1) → Fin p} (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    sierpinskiOutNeighbor hx ∉ sierpinskiExtremeSet p (m + 1) := by
  rw [notMem_sierpinskiExtremeSet_iff_exists_adj_notMem_sierpinskiTerminalClique]
  refine ⟨x, ?_, (adj_sierpinskiOutNeighbor hx).symm⟩
  intro hmem
  rw [mem_sierpinskiTerminalClique] at hmem
  exact sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique hx
    (mem_sierpinskiTerminalClique.mpr hmem.symm)

/-- Applying `SimpleGraph.sierpinskiOutNeighbor` twice returns `x`. -/
theorem sierpinskiOutNeighbor_sierpinskiOutNeighbor {p m : ℕ}
    {x : Fin (m + 1) → Fin p} (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    sierpinskiOutNeighbor (sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet hx) = x := by
  symm
  refine eq_sierpinskiOutNeighbor_of_adj
    (sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet hx) ?_ (adj_sierpinskiOutNeighbor hx).symm
  intro hmem
  rw [mem_sierpinskiTerminalClique] at hmem
  exact sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique hx
    (mem_sierpinskiTerminalClique.mpr hmem.symm)

/-- The `Fin.init` prefixes of `x` and `SimpleGraph.sierpinskiOutNeighbor hx` are adjacent at
level `m`. -/
theorem init_adj_init_sierpinskiOutNeighbor {p m : ℕ} {x : Fin (m + 1) → Fin p}
    (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj
      (Fin.init x) (Fin.init (sierpinskiOutNeighbor hx)) := by
  apply init_adj_of_adj_ne_init _ (adj_sierpinskiOutNeighbor hx)
  intro heq
  exact sierpinskiOutNeighbor_notMem_sierpinskiTerminalClique hx
    (mem_sierpinskiTerminalClique.mpr heq.symm)

/-- `SimpleGraph.sierpinskiOutNeighbor hx` coincides with the bridging endpoint in the target
terminal clique. -/
theorem sierpinskiOutNeighbor_eq_sierpinskiBridgeEndpoint {p m : ℕ}
    {x : Fin (m + 1) → Fin p} (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    sierpinskiOutNeighbor hx =
      sierpinskiBridgeEndpoint (init_adj_init_sierpinskiOutNeighbor hx).symm :=
  eq_sierpinskiBridgeEndpoint_right_of_adj (init_adj_init_sierpinskiOutNeighbor hx)
    (by simp) (by simp) (adj_sierpinskiOutNeighbor hx)

/-- `SimpleGraph.sierpinskiBridgeEndpoint` is injective in its right endpoint for fixed left
prefix `u`. -/
theorem sierpinskiBridgeEndpoint_inj_right {p m : ℕ} {u v₁ v₂ : Fin m → Fin p}
    (h₁ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v₁)
    (h₂ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v₂)
    (heq : sierpinskiBridgeEndpoint h₁ = sierpinskiBridgeEndpoint h₂) :
    v₁ = v₂ := by
  have hy₁ : sierpinskiBridgeEndpoint h₁.symm ∉ sierpinskiTerminalClique p m u := by
    rw [mem_sierpinskiTerminalClique, init_sierpinskiBridgeEndpoint]
    exact h₁.ne'
  have hy₂ : sierpinskiBridgeEndpoint h₂.symm ∉ sierpinskiTerminalClique p m u := by
    rw [mem_sierpinskiTerminalClique, init_sierpinskiBridgeEndpoint]
    exact h₂.ne'
  have hadj₁ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
      (sierpinskiBridgeEndpoint h₁) (sierpinskiBridgeEndpoint h₁.symm) :=
    sierpinskiBridgeEndpoint_adj_swap h₁
  have hadj₂ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
      (sierpinskiBridgeEndpoint h₁) (sierpinskiBridgeEndpoint h₂.symm) := by
    rw [heq]
    exact sierpinskiBridgeEndpoint_adj_swap h₂
  have hinit : Fin.init (sierpinskiBridgeEndpoint h₁) = u := init_sierpinskiBridgeEndpoint h₁
  have huniq := adj_notMem_sierpinskiTerminalClique_unique
    (by simpa [hinit] using hy₁) hadj₁ (by simpa [hinit] using hy₂) hadj₂
  simpa using congr_arg Fin.init huniq

/-- Between any two distinct terminal cliques `Q_u` and `Q_v` (`u ≠ v`), there is at most one
bridging edge. -/
theorem ne_init_of_adj_outside_same_sierpinskiTerminalClique {p m : ℕ}
    {u v : Fin m → Fin p} {x₁ x₂ y₁ y₂ : Fin (m + 1) → Fin p} (huv : u ≠ v)
    (hx₁ : x₁ ∈ sierpinskiTerminalClique p m u)
    (hy₁ : y₁ ∈ sierpinskiTerminalClique p m v)
    (hadj₁ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x₁ y₁)
    (hx₂ : x₂ ∈ sierpinskiTerminalClique p m u)
    (hy₂ : y₂ ∈ sierpinskiTerminalClique p m v)
    (hadj₂ : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rw [mem_sierpinskiTerminalClique] at hx₁ hy₁ hx₂ hy₂
  have hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Adj u v := by
    rw [← hx₁, ← hy₁]
    exact init_adj_of_adj_ne_init (by rw [hx₁, hy₁]; exact huv) hadj₁
  refine ⟨?_, ?_⟩
  · exact (eq_sierpinskiBridgeEndpoint_of_adj hadj
      (by simp [hx₁]) (by simp [hy₁]) hadj₁).trans
      (eq_sierpinskiBridgeEndpoint_of_adj hadj (by simp [hx₂]) (by simp [hy₂]) hadj₂).symm
  · exact (eq_sierpinskiBridgeEndpoint_right_of_adj hadj
      (by simp [hx₁]) (by simp [hy₁]) hadj₁).trans
      (eq_sierpinskiBridgeEndpoint_right_of_adj hadj
        (by simp [hx₂]) (by simp [hy₂]) hadj₂).symm

/-- `SimpleGraph.sierpinskiOutNeighbor` maps distinct non-extreme vertices to distinct vertices. -/
theorem ne_sierpinskiOutNeighbor_of_ne {p m : ℕ} {x₁ x₂ : Fin (m + 1) → Fin p}
    (hx₁ : x₁ ∉ sierpinskiExtremeSet p (m + 1))
    (hx₂ : x₂ ∉ sierpinskiExtremeSet p (m + 1)) (hne : x₁ ≠ x₂) :
    sierpinskiOutNeighbor hx₁ ≠ sierpinskiOutNeighbor hx₂ := by
  intro heq
  apply hne
  have h1 := sierpinskiOutNeighbor_sierpinskiOutNeighbor hx₁
  have h2 := sierpinskiOutNeighbor_sierpinskiOutNeighbor hx₂
  rw [← h1, ← h2]
  have hcongr : ∀ {y₁ y₂ : Fin (m + 1) → Fin p}
      (hy₁ : y₁ ∉ sierpinskiExtremeSet p (m + 1))
      (hy₂ : y₂ ∉ sierpinskiExtremeSet p (m + 1)),
      y₁ = y₂ → sierpinskiOutNeighbor hy₁ = sierpinskiOutNeighbor hy₂ := by
    rintro y₁ _ hy₁ hy₂ rfl
    rfl
  exact hcongr (sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet hx₁)
    (sierpinskiOutNeighbor_notMem_sierpinskiExtremeSet hx₂) heq

/-- For `1 ≤ m`, `Fin.snoc (sierpinskiExtreme p m i) a` has a neighbor outside its terminal clique
iff `a ≠ i`. -/
theorem exists_adj_outside_snoc_sierpinskiExtreme_iff {p m : ℕ} (hm : 1 ≤ m) (i a : Fin p) :
    (∃ y ∉ sierpinskiTerminalClique p m (sierpinskiExtreme p m i),
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
        (Fin.snoc (sierpinskiExtreme p m i) a) y) ↔ a ≠ i := by
  have hinit : Fin.init (Fin.snoc (sierpinskiExtreme p m i) a : Fin (m + 1) → Fin p) =
      sierpinskiExtreme p m i := by
    funext t
    simp
  simpa [hinit, snoc_sierpinskiExtreme_mem_sierpinskiExtremeSet_iff hm] using
    (notMem_sierpinskiExtremeSet_iff_exists_adj_notMem_sierpinskiTerminalClique
      (Fin.snoc (sierpinskiExtreme p m i) a)).symm

/-- Exact neighbor finset of an extreme vertex `sierpinskiExtreme p (m + 1) i` at level `m + 1`. -/
theorem neighborFinset_sierpinskiExtreme (p m : ℕ) (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).neighborFinset
        (sierpinskiExtreme p (m + 1) i) =
      (sierpinskiTerminalClique p m (sierpinskiExtreme p m i)).erase
        (sierpinskiExtreme p (m + 1) i) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, mem_sierpinskiTerminalClique]
  constructor
  · intro hadj
    refine ⟨hadj.ne', ?_⟩
    exact mem_sierpinskiTerminalClique.mp
      (eq_sierpinskiExtreme_init_of_adj_sierpinskiExtreme hadj)
  · rintro ⟨hne, hy⟩
    have hx : sierpinskiExtreme p (m + 1) i ∈
        sierpinskiTerminalClique p m (sierpinskiExtreme p m i) := by
      simp
    have hy' : y ∈ sierpinskiTerminalClique p m (sierpinskiExtreme p m i) := by
      simpa using hy
    exact isClique_sierpinskiTerminalClique p m (sierpinskiExtreme p m i) hx hy' hne.symm

/-- Exact neighbor finset of a non-extreme vertex `x ∉ sierpinskiExtremeSet p (m + 1)`. -/
theorem neighborFinset_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet {p m : ℕ}
    {x : Fin (m + 1) → Fin p} (hx : x ∉ sierpinskiExtremeSet p (m + 1)) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).neighborFinset x =
      insert (sierpinskiOutNeighbor hx)
        ((sierpinskiTerminalClique p m (Fin.init x)).erase x) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
    mem_sierpinskiTerminalClique]
  constructor
  · intro hadj
    by_cases hinit : Fin.init y = Fin.init x
    · exact Or.inr ⟨hadj.ne', hinit⟩
    · refine Or.inl (eq_sierpinskiOutNeighbor_of_adj hx ?_ hadj)
      simpa [mem_sierpinskiTerminalClique] using hinit
  · rintro (rfl | ⟨hne, hinit⟩)
    · exact adj_sierpinskiOutNeighbor hx
    · have hmem : y ∈ sierpinskiTerminalClique p m (Fin.init x) := by simpa using hinit
      exact isClique_sierpinskiTerminalClique p m (Fin.init x) (by simp) hmem hne.symm

/-- For `1 ≤ n`, every extreme vertex `u ∈ sierpinskiExtremeSet p n` has degree `p - 1` in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem degree_sierpinskiGraph_top_of_mem_sierpinskiExtremeSet {p n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → Fin p} (hu : u ∈ sierpinskiExtremeSet p n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).degree u = p - 1 := by
  obtain ⟨i, rfl⟩ := mem_sierpinskiExtremeSet.mp hu
  exact degree_sierpinskiExtreme hn i

end OutNeighborsAndDegrees

end SimpleGraph
