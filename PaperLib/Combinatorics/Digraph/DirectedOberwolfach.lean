module

public import PaperLib.Combinatorics.SimpleGraph.OberwolfachPillars
public import PaperLib.Combinatorics.Digraph.CycleFactorization
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.Digraph.SmallCycleFactorization
import PaperLib.Combinatorics.Digraph.TillsonHamiltonian
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Directed Oberwolfach Factorizations and Undirected-to-Directed Cycle Doubling

This module connects undirected simple-graph factorizations (`SimpleGraph.IsHFactor`,
`SimpleGraph.HasHFactorization`, `SimpleGraph.HasCycleFactorization`, and
`SimpleGraph.HasTwoCycleFactorization`) to directed factorizations of the associated bidirected
digraphs (`G.toDigraph`), proves the full Burgess–Šajna even-cycle directed Oberwolfach theorem
unconditionally under standard Lean axioms, and derives the odd-order and combined uniform directed
Oberwolfach characterizations:

1. **Undirected-to-directed factor lifting and cycle-factor doubling (standard Lean axioms)**:
   lifting `H`-factors and `H`-factorizations from `SimpleGraph` to `Digraph` via
   `SimpleGraph.toDigraph`, splitting the bidirected image of every undirected `m`-cycle factor
   (`3 ≤ m`) into two arc-disjoint oppositely oriented directed `m`-cycle factors, doubling
   multiplicities in two-cycle factorizations (`(m^r, n^s)` to `(m^{2r}, n^{2s})`), and lifting
   uniform undirected `m`-cycle factorizations to directed `m`-cycle factorizations.
2. **Unconditional base cases, sharpness obstructions, and the Burgess–Šajna even-cycle theorem
   (standard Lean axioms)**:
   uniform directed `2`-cycle factorizations of even-order bidirected complete digraphs via
   Kotzig's round-robin `1`-factorization, the three-vertex directed `3`-cycle base case,
   Tillson's `(m, k) = (4, 1)` impossibility counterexample, and the complete even-cycle directed
   Oberwolfach characterization (`Digraph.burgess_sajna_even_directedCycleFactorization_iff`)
   combining the small-cycle factorizations (`m ∈ {4, 6}`), Tillson's even Hamiltonian
   decompositions (`m = 2t ≥ 8`), the Burgess–Šajna bipartite decomposition, and Kotzig's
   `1`-factorization blow-up reduction.
3. **Odd-order and combined directed Oberwolfach corollaries**:
   the odd-order uniform directed Oberwolfach corollary via Alspach–Schellenberg–Stinson–Wagner
   (1989) and Bermond–Germa–Sotteau (1979), and the combined even/odd characterization.

## Main declarations

- **Unmarked bridges, base cases, sharpness counterexamples, and even-cycle characterization
  (standard Lean axioms)**:
  - `SimpleGraph.IsHFactor.toDigraph`, `SimpleGraph.HasHFactorization.toDigraph`
  - `SimpleGraph.IsCycleFactor.exists_two_isDirectedCycleFactor`,
    `SimpleGraph.HasTwoCycleFactorization.toDigraph_double`,
    `SimpleGraph.HasCycleFactorization.toDigraph_hasDirectedCycleFactorization`
  - `Digraph.hasDirectedCycleFactorization_two_complete_of_even`,
    `Digraph.hasDirectedCycleFactorization_three_fin3`,
    `Digraph.not_hasDirectedCycleFactorization_four_fin4`
  - `Digraph.burgess_sajna_even_directedCycleFactorization_iff`: Theorem 1.2 of Burgess and
    Šajna (2014), proved unconditionally under standard Lean axioms.
- **Corollaries of odd-order undirected Oberwolfach**:
  - `Digraph.bermond_sajna_odd_directedCycleFactorization`: odd-order uniform directed Oberwolfach
    theorem.
  - `Digraph.directedOberwolfach_even_or_odd_iff`: combined even-cycle and odd-order uniform
    directed Oberwolfach characterization.

## References

* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

/-! ### 1. Undirected-to-Directed Factor Lifting, Base Cases, and Sharpness Witnesses -/

namespace SimpleGraph

section ToDigraphFactors

/-- Passing to bidirected digraphs sends an `H`-factor `F` of `G` to an `H.toDigraph`-factor
`F.toDigraph` of `G.toDigraph`. -/
theorem IsHFactor.toDigraph {V W : Type*} {G F : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsHFactor H F) : G.toDigraph.IsHFactor H.toDigraph F.toDigraph := by
  rcases isHFactor_iff.mp h with ⟨hle, P, hne, hdisj, hcov, hedges, hiso⟩
  refine Digraph.isHFactor_iff.mpr
    ⟨SimpleGraph.toDigraph_mono hle, P, hne, hdisj, hcov, hedges, fun S hS ↦ ?_⟩
  rcases hiso S hS with ⟨φ⟩
  exact ⟨{
    toEquiv := φ.toEquiv
    map_rel_iff' := fun {x y} ↦ by
      rw [Digraph.induce_adj, SimpleGraph.toDigraph_adj, SimpleGraph.toDigraph_adj]
      exact φ.map_adj_iff
  }⟩

/-- Passing to bidirected digraphs sends an `H`-factorization of `G` to an `H.toDigraph`-
factorization of `G.toDigraph`. -/
theorem HasHFactorization.toDigraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HasHFactorization H) : G.toDigraph.HasHFactorization H.toDigraph := by
  rcases hasHFactorization_iff.mp h with ⟨S, hne, hdisj, hsup, hfac⟩
  refine Digraph.hasHFactorization_iff.mpr ⟨SimpleGraph.toDigraph '' S, hne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ hne'
    have hF12 : F₁ ≠ F₂ := fun hEq ↦ hne' (congrArg SimpleGraph.toDigraph hEq)
    have hbot : F₁ ⊓ F₂ = ⊥ := (hdisj hF₁ hF₂ hF12).eq_bot
    change Disjoint F₁.toDigraph F₂.toDigraph
    rw [disjoint_iff, ← SimpleGraph.toDigraph_inf, hbot, SimpleGraph.toDigraph_bot]
  · ext u v
    simp only [Digraph.sSup_adj, Set.mem_image, exists_exists_and_eq_and,
      SimpleGraph.toDigraph_adj]
    rw [← SimpleGraph.sSup_adj, hsup]
  · rintro _ ⟨F, hF, rfl⟩
    exact (hfac F hF).toDigraph

private theorem isEdgeDecomposition_toDigraph {V ι : Type*} {G : SimpleGraph V}
    {H : ι → SimpleGraph V} (h : G.IsEdgeDecomposition H) :
    G.toDigraph.IsArcDecomposition (fun i ↦ (H i).toDigraph) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff, ← SimpleGraph.toDigraph_inf, (h.pairwise_disjoint hij).eq_bot,
      SimpleGraph.toDigraph_bot]
  · ext u v
    simp only [Digraph.iSup_adj, SimpleGraph.toDigraph_adj, h.adj_iff]

private def directedCycleReverseIso {m : ℕ} (hm : 2 ≤ m) :
    (Digraph.directedCycle m).reverse.Iso (Digraph.directedCycle m) where
  toEquiv := {
    toFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
    invFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
    left_inv := fun i ↦ by ext; dsimp; omega
    right_inv := fun i ↦ by ext; dsimp; omega
  }
  map_rel_iff' {i j} := by
    simp only [Equiv.coe_fn_mk, Digraph.directedCycle_adj, Digraph.reverse_adj]
    have hi := i.isLt
    have hj := j.isLt
    have h1 : (m - 1 - i.val + 1) % m = if i.val = 0 then 0 else m - i.val := by
      split_ifs with hi0
      · have : m - 1 - i.val + 1 = m := by omega
        rw [this, Nat.mod_self]
      · rw [show m - 1 - i.val + 1 = m - i.val by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : (j.val + 1) % m = if j.val + 1 = m then 0 else j.val + 1 := by
      split_ifs with hjm
      · rw [hjm, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    split_ifs <;> omega

private theorem cycleGraph_toDigraph_isArcDecomposition {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).toDigraph.IsArcDecomposition
      (Bool.rec (Digraph.directedCycle m) (Digraph.directedCycle m).reverse) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun b₁ b₂ hb ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext i j
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
    intro h₁ h₂
    have hf : ∀ {x y : Fin m}, (Digraph.directedCycle m).Adj x y →
        (Digraph.directedCycle m).reverse.Adj x y → False := by
      intro x y hxy hyx
      rw [Digraph.directedCycle_adj] at hxy
      rw [Digraph.reverse_adj, Digraph.directedCycle_adj] at hyx
      have hx := x.isLt
      have hy := y.isLt
      by_cases hxm : x.val + 1 = m <;> by_cases hym : y.val + 1 = m
      · rw [hxm, Nat.mod_self] at hxy
        omega
      · rw [hxm, Nat.mod_self] at hxy
        rw [Nat.mod_eq_of_lt (by omega)] at hyx
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hxy
        rw [hym, Nat.mod_self] at hyx
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hxy
        rw [Nat.mod_eq_of_lt (by omega)] at hyx
        omega
    cases b₁ <;> cases b₂
    · exact hb rfl
    · exact hf h₁ h₂
    · exact hf h₂ h₁
    · exact hb rfl
  · ext i j
    simp only [Digraph.iSup_adj, Bool.exists_bool, SimpleGraph.toDigraph_adj,
      SimpleGraph.cycleGraph_adj', Digraph.directedCycle_adj, Digraph.reverse_adj]
    have hi := i.isLt
    have hj := j.isLt
    have hval_sub : ∀ a b : Fin m,
        (a - b).val = if a.val < b.val then m - b.val + a.val else a.val - b.val := by
      intro a b
      have ha := a.isLt
      have hb := b.isLt
      rw [Fin.sub_def]
      dsimp only
      split_ifs with hab
      · exact Nat.mod_eq_of_lt (by omega)
      · have h_eq : m - b.val + a.val = m + (a.val - b.val) := by omega
        rw [h_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod : ∀ a : Fin m,
        (a.val + 1) % m = if a.val + 1 = m then 0 else a.val + 1 := by
      intro a
      have ha := a.isLt
      split_ifs with ham
      · rw [ham, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hval_sub i j, hval_sub j i, hmod i, hmod j]
    split_ifs <;> omega

/-- The bidirected digraph `F.toDigraph` of any undirected `m`-cycle factor `F` of `G` decomposes
into two arc-disjoint spanning directed `m`-cycle factors of `G.toDigraph` (obtained by orienting
each undirected `m`-cycle in both directions). -/
theorem IsCycleFactor.exists_two_isDirectedCycleFactor {V : Type*} {G F : SimpleGraph V} {m : ℕ}
    (h : G.IsCycleFactor m F) :
    ∃ F₁ F₂ : Digraph V, F.toDigraph.IsArcDecomposition (Bool.rec F₁ F₂) ∧
      G.toDigraph.IsDirectedCycleFactor m F₁ ∧ G.toDigraph.IsDirectedCycleFactor m F₂ := by
  have hm3 : 3 ≤ m := h.three_le
  have hm2 : 2 ≤ m := by omega
  have hCdecomp := cycleGraph_toDigraph_isArcDecomposition hm3
  have hCfac : ∀ b : Bool,
      (SimpleGraph.cycleGraph m).toDigraph.IsHFactor (Digraph.directedCycle m)
        (Bool.rec (Digraph.directedCycle m) (Digraph.directedCycle m).reverse b) := by
    intro b
    cases b
    · exact (Digraph.isHFactor_self (Digraph.directedCycle m)).mono (hCdecomp.le false)
    · exact ((Digraph.isHFactor_self (Digraph.directedCycle m)).reverse.congr_pattern
        (directedCycleReverseIso hm2)).mono (hCdecomp.le true)
  obtain ⟨G', hG'decomp, hG'fac⟩ :=
    h.isHFactor.toDigraph.lift_isArcDecomposition hCdecomp hCfac
  have hrec : Bool.rec (G' false) (G' true) = G' := by
    ext b u v; cases b <;> rfl
  exact ⟨G' false, G' true, hrec.symm ▸ hG'decomp,
    Digraph.isDirectedCycleFactor_iff.mpr ⟨hm2, hG'fac false⟩,
    Digraph.isDirectedCycleFactor_iff.mpr ⟨hm2, hG'fac true⟩⟩

private def finTwoMulEquivProdBool (r : ℕ) : Fin (2 * r) ≃ Fin r × Bool where
  toFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  invFun p := ⟨2 * p.1.val + p.2.toNat, by cases p.2 <;> dsimp <;> omega⟩
  left_inv i := by
    ext
    dsimp
    by_cases hmod : i.val % 2 = 1
    · rw [decide_eq_true hmod]; dsimp; omega
    · rw [decide_eq_false hmod]; dsimp; omega
  right_inv := fun ⟨a, b⟩ ↦ by
    cases b
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (decide_eq_false (by dsimp; omega))
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (decide_eq_true (by dsimp; omega))

/-- Orienting each undirected cycle factor in both directions sends an undirected `(C_m^r, C_n^s)`
two-cycle factorization of `G` to a directed `(C_m^{2r}, C_n^{2s})` two-cycle factorization of
`G.toDigraph`. -/
theorem HasTwoCycleFactorization.toDigraph_double {V : Type*} {G : SimpleGraph V} {m r n s : ℕ}
    (h : G.HasTwoCycleFactorization m r n s) :
    G.toDigraph.HasTwoDirectedCycleFactorization m (2 * r) n (2 * s) := by
  classical
  rcases hasTwoCycleFactorization_iff.mp h with ⟨hm, hn, Fm, Fn, hdecomp, hFm, hFn⟩
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  have hex_m : ∀ i : Fin r, ∃ F₁ F₂ : Digraph V,
      (Fm i).toDigraph.IsArcDecomposition (Bool.rec F₁ F₂) ∧
        G.toDigraph.IsDirectedCycleFactor m F₁ ∧ G.toDigraph.IsDirectedCycleFactor m F₂ :=
    fun i ↦ (hFm i).exists_two_isDirectedCycleFactor
  have hex_n : ∀ j : Fin s, ∃ F₁ F₂ : Digraph V,
      (Fn j).toDigraph.IsArcDecomposition (Bool.rec F₁ F₂) ∧
        G.toDigraph.IsDirectedCycleFactor n F₁ ∧ G.toDigraph.IsDirectedCycleFactor n F₂ :=
    fun j ↦ (hFn j).exists_two_isDirectedCycleFactor
  let Fm₁ : Fin r → Digraph V := fun i ↦ (hex_m i).choose
  let Fm₂ : Fin r → Digraph V := fun i ↦ (hex_m i).choose_spec.choose
  have hFm_spec : ∀ i : Fin r,
      (Fm i).toDigraph.IsArcDecomposition (Bool.rec (Fm₁ i) (Fm₂ i)) ∧
        G.toDigraph.IsDirectedCycleFactor m (Fm₁ i) ∧
        G.toDigraph.IsDirectedCycleFactor m (Fm₂ i) :=
    fun i ↦ (hex_m i).choose_spec.choose_spec
  let Fn₁ : Fin s → Digraph V := fun j ↦ (hex_n j).choose
  let Fn₂ : Fin s → Digraph V := fun j ↦ (hex_n j).choose_spec.choose
  have hFn_spec : ∀ j : Fin s,
      (Fn j).toDigraph.IsArcDecomposition (Bool.rec (Fn₁ j) (Fn₂ j)) ∧
        G.toDigraph.IsDirectedCycleFactor n (Fn₁ j) ∧
        G.toDigraph.IsDirectedCycleFactor n (Fn₂ j) :=
    fun j ↦ (hex_n j).choose_spec.choose_spec
  let subFam : (Fin r ⊕ Fin s) → Bool → Digraph V :=
    Sum.elim (fun i ↦ Bool.rec (Fm₁ i) (Fm₂ i)) (fun j ↦ Bool.rec (Fn₁ j) (Fn₂ j))
  have hbase : G.toDigraph.IsArcDecomposition
      (fun x : Fin r ⊕ Fin s ↦ (Sum.elim Fm Fn x).toDigraph) :=
    isEdgeDecomposition_toDigraph hdecomp
  have hsub : ∀ x : Fin r ⊕ Fin s,
      ((Sum.elim Fm Fn x).toDigraph).IsArcDecomposition (subFam x) := by
    rintro (i | j)
    · exact (hFm_spec i).1
    · exact (hFn_spec j).1
  have hsigma := hbase.sigma hsub
  let er := finTwoMulEquivProdBool r
  let es := finTwoMulEquivProdBool s
  let eIdx : Fin (2 * r) ⊕ Fin (2 * s) ≃ Σ _ : Fin r ⊕ Fin s, Bool := {
    toFun := Sum.elim (fun p ↦ ⟨Sum.inl (er p).1, (er p).2⟩)
      (fun q ↦ ⟨Sum.inr (es q).1, (es q).2⟩)
    invFun := fun ⟨x, b⟩ ↦ match x with
      | Sum.inl i => Sum.inl (er.symm (i, b))
      | Sum.inr j => Sum.inr (es.symm (j, b))
    left_inv := fun z ↦ by
      rcases z with p | q <;> simp [er, es]
    right_inv := fun ⟨x, b⟩ ↦ by
      rcases x with i | j <;> simp [er, es]
  }
  let Dm : Fin (2 * r) → Digraph V := fun p ↦ Bool.rec (Fm₁ (er p).1) (Fm₂ (er p).1) (er p).2
  let Dn : Fin (2 * s) → Digraph V := fun q ↦ Bool.rec (Fn₁ (es q).1) (Fn₂ (es q).1) (es q).2
  have hEq : Sum.elim Dm Dn = (fun z : Σ _ : Fin r ⊕ Fin s, Bool ↦ subFam z.1 z.2) ∘ eIdx := by
    funext z; rcases z with p | q <;> rfl
  refine Digraph.hasTwoDirectedCycleFactorization_iff.mpr
    ⟨hm2, hn2, Dm, Dn, hEq ▸ hsigma.comp_equiv eIdx, fun p ↦ ?_, fun q ↦ ?_⟩
  · dsimp only [Dm]
    cases (er p).2
    · exact (hFm_spec (er p).1).2.1
    · exact (hFm_spec (er p).1).2.2
  · dsimp only [Dn]
    cases (es q).2
    · exact (hFn_spec (es q).1).2.1
    · exact (hFn_spec (es q).1).2.2

/-- Every undirected uniform `m`-cycle factorization of `G` induces a directed `m`-cycle
factorization of `G.toDigraph`. -/
theorem HasCycleFactorization.toDigraph_hasDirectedCycleFactorization {V : Type*}
    {G : SimpleGraph V} {m : ℕ} (h : G.HasCycleFactorization m) :
    G.toDigraph.HasDirectedCycleFactorization m := by
  classical
  rcases hasCycleFactorization_iff.mp h with ⟨hm, hH⟩
  rcases hasHFactorization_iff.mp hH with ⟨S, hSne, hSdisj, hSsup, hSfac⟩
  have hbase : G.toDigraph.IsArcDecomposition (fun x : S ↦ x.val.toDigraph) := by
    refine Digraph.isArcDecomposition_iff.mpr ⟨fun x y hxy ↦ ?_, ?_⟩
    · have hne : x.val ≠ y.val := Subtype.coe_ne_coe.mpr hxy
      have hbot : x.val ⊓ y.val = ⊥ := (hSdisj x.property y.property hne).eq_bot
      dsimp only
      rw [disjoint_iff, ← SimpleGraph.toDigraph_inf, hbot, SimpleGraph.toDigraph_bot]
    · ext u v
      simp [Digraph.iSup_adj, ← hSsup, SimpleGraph.sSup_adj]
  have hex : ∀ x : S, ∃ F₁ F₂ : Digraph V,
      x.val.toDigraph.IsArcDecomposition (Bool.rec F₁ F₂) ∧
        G.toDigraph.IsDirectedCycleFactor m F₁ ∧ G.toDigraph.IsDirectedCycleFactor m F₂ :=
    fun x ↦ (isCycleFactor_iff.mpr ⟨hm, hSfac x.val x.property⟩).exists_two_isDirectedCycleFactor
  let F₁ : S → Digraph V := fun x ↦ (hex x).choose
  let F₂ : S → Digraph V := fun x ↦ (hex x).choose_spec.choose
  have hspec : ∀ x : S,
      x.val.toDigraph.IsArcDecomposition (Bool.rec (F₁ x) (F₂ x)) ∧
        G.toDigraph.IsDirectedCycleFactor m (F₁ x) ∧
        G.toDigraph.IsDirectedCycleFactor m (F₂ x) :=
    fun x ↦ (hex x).choose_spec.choose_spec
  have hsigma := hbase.sigma (fun x : S ↦ (hspec x).1)
  have : Nonempty S := hSne.to_subtype
  have : Nonempty (Σ _ : S, Bool) := ⟨⟨Classical.arbitrary S, false⟩⟩
  refine Digraph.HasDirectedCycleFactorization.of_isArcDecomposition hsigma fun z ↦ ?_
  cases z.2
  · exact (hspec z.1).2.1
  · exact (hspec z.1).2.2

end ToDigraphFactors

end SimpleGraph

namespace Digraph

section BaseAndSharpness

private theorem top_fin_two_toDigraph_eq_directedCycle :
    (⊤ : SimpleGraph (Fin 2)).toDigraph = directedCycle 2 := by
  ext i j
  simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, directedCycle_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- **Directed `2`-cycle base case on even-order complete symmetric digraphs**: for every `k ≥ 1`,
every bidirected complete digraph `(⊤ : SimpleGraph V).toDigraph` of order `2 * k` admits a
directed `2`-cycle factorization (via Kotzig's round-robin `1`-factorization). -/
theorem hasDirectedCycleFactorization_two_complete_of_even {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card V = 2 * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization 2 := by
  have hcard' : Fintype.card V = 2 * (k - 1) + 2 := by omega
  obtain ⟨F, hF⟩ := SimpleGraph.isKFactorable_top_of_card_eq_two_mul_add_two hcard'
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hH : (⊤ : SimpleGraph V).HasHFactorization (⊤ : SimpleGraph (Fin 2)) :=
    SimpleGraph.HasHFactorization.of_isEdgeDecomposition (by omega : 0 < 2 * (k - 1) + 1)
      hF.isEdgeDecomposition fun i ↦ (hF.isKFactor i).isHFactor_top_fin_two
  refine hasDirectedCycleFactorization_iff.mpr ⟨le_rfl, ?_⟩
  rw [← top_fin_two_toDigraph_eq_directedCycle]
  exact hH.toDigraph

/-- **Directed `3`-cycle base case on `Fin 3`**: the bidirected complete digraph
`((⊤ : SimpleGraph (Fin 3)).toDigraph)` admits a directed `3`-cycle factorization. -/
theorem hasDirectedCycleFactorization_three_fin3 :
    ((⊤ : SimpleGraph (Fin 3)).toDigraph).HasDirectedCycleFactorization 3 :=
  PaperLib.SimpleGraph.hasCycleFactorization_top_fin3.toDigraph_hasDirectedCycleFactorization

/-- **Tillson's `(m, k) = (4, 1)` sharpness counterexample**: the four-vertex bidirected complete
digraph `((⊤ : SimpleGraph (Fin 4)).toDigraph)` ($K_4^*$) admits no directed `4`-cycle
factorization, witnessing necessity of `(m, k) ≠ (4, 1)` in the even-cycle directed Oberwolfach
theorem. -/
theorem not_hasDirectedCycleFactorization_four_fin4 :
    ¬ ((⊤ : SimpleGraph (Fin 4)).toDigraph).HasDirectedCycleFactorization 4 := by
  intro hcf
  let D : Digraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).toDigraph
  let : DecidableRel D.Adj := fun a b ↦ inferInstanceAs (Decidable (a ≠ b))
  have hdeg : ∀ v : Fin 4, D.outDegree v = 3 := fun v ↦ by
    rw [outDegree_eq_card_filter]
    fin_cases v <;> decide
  obtain ⟨-, F, hdecomp, hfac⟩ := hcf.exists_fin_of_outDegree hdeg
  obtain ⟨σ₀, -, hper₀, hF₀⟩ := (isDirectedCycleFactor_iff_exists_perm (by decide)).mp (hfac 0)
  obtain ⟨σ₁, -, hper₁, hF₁⟩ := (isDirectedCycleFactor_iff_exists_perm (by decide)).mp (hfac 1)
  obtain ⟨σ₂, -, hper₂, hF₂⟩ := (isDirectedCycleFactor_iff_exists_perm (by decide)).mp (hfac 2)
  let S4 : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ ∀ v : Fin 4, σ v ≠ v ∧ σ (σ v) ≠ v
  have hmem : ∀ (σ : Equiv.Perm (Fin 4)),
      (∀ v : Fin 4, Function.minimalPeriod σ v = 4) → σ ∈ S4 := by
    intro σ hper
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ σ, fun v ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
    · have hp : Function.IsPeriodicPt σ 1 v := h1
      have hdvd := hp.minimalPeriod_dvd
      rw [hper v] at hdvd
      omega
    · have hp : Function.IsPeriodicPt σ 2 v := h2
      have hdvd := hp.minimalPeriod_dvd
      rw [hper v] at hdvd
      omega
  have h01 : ∀ v : Fin 4, σ₀ v ≠ σ₁ v := fun v heq ↦ by
    have ha0 : (F 0).Adj v (σ₀ v) := by rw [hF₀]
    have ha1 : (F 1).Adj v (σ₀ v) := by rw [hF₁]; exact heq
    exact absurd (hdecomp.adj_unique ha0 ha1) (by decide)
  have h02 : ∀ v : Fin 4, σ₀ v ≠ σ₂ v := fun v heq ↦ by
    have ha0 : (F 0).Adj v (σ₀ v) := by rw [hF₀]
    have ha2 : (F 2).Adj v (σ₀ v) := by rw [hF₂]; exact heq
    exact absurd (hdecomp.adj_unique ha0 ha2) (by decide)
  have h12 : ∀ v : Fin 4, σ₁ v ≠ σ₂ v := fun v heq ↦ by
    have ha1 : (F 1).Adj v (σ₁ v) := by rw [hF₁]
    have ha2 : (F 2).Adj v (σ₁ v) := by rw [hF₂]; exact heq
    exact absurd (hdecomp.adj_unique ha1 ha2) (by decide)
  have hno : ¬ ∃ τ₀ ∈ S4, ∃ τ₁ ∈ S4, ∃ τ₂ ∈ S4,
      ∀ v : Fin 4, τ₀ v ≠ τ₁ v ∧ τ₀ v ≠ τ₂ v ∧ τ₁ v ≠ τ₂ v := by
    decide
  exact hno ⟨σ₀, hmem σ₀ hper₀, σ₁, hmem σ₁ hper₁, σ₂, hmem σ₂ hper₂,
    fun v ↦ ⟨h01 v, h02 v, h12 v⟩⟩

end BaseAndSharpness

/-! ### 2. Burgess–Šajna Even-Cycle Theorem and Odd-Order Corollaries -/

section DirectedOberwolfachTheorems

private def topDigraphIsoOfEquiv {V W : Type*} (e : V ≃ W) :
    ((⊤ : SimpleGraph V).toDigraph).Iso ((⊤ : SimpleGraph W).toDigraph) where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp [SimpleGraph.toDigraph_adj]

private theorem hasDirectedCycleFactorization_even_ge_eight
    {V : Type*} [Fintype V] {t k : ℕ} (ht : 4 ≤ t) (hk : 1 ≤ k)
    (hcard : Fintype.card V = 2 * t * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization (2 * t) := by
  classical
  let eV : V ≃ Fin (2 * k) × Fin t :=
    Fintype.equivOfCardEq (by simp [hcard]; ring)
  rw [(topDigraphIsoOfEquiv eV).hasDirectedCycleFactorization_iff]
  let W := Fin (2 * k) × Fin t
  let Gtop : Digraph W := (⊤ : SimpleGraph W).toDigraph
  let r : ℕ := 2 * (k - 1) + 1
  have hr_pos : 0 < r := by omega
  let i₀ : Fin r := ⟨0, hr_pos⟩
  have hcard2k : Fintype.card (Fin (2 * k)) = 2 * (k - 1) + 2 := by simp; omega
  obtain ⟨M, hM⟩ := SimpleGraph.isKFactorable_top_of_card_eq_two_mul_add_two hcard2k
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have hMi : ∀ i : Fin r,
      (⊤ : SimpleGraph (Fin (2 * k))).IsHFactor (⊤ : SimpleGraph (Fin 2)) (M i) :=
    fun i ↦ (hM.isKFactor i).isHFactor_top_fin_two
  let diag : Digraph W := disjointCopies (Fin (2 * k)) ((⊤ : SimpleGraph (Fin t)).toDigraph)
  let D : Fin r → Digraph W := fun i ↦
    if i = i₀ then diag ⊔ (M i₀).toDigraph.lexProd (⊥ : Digraph (Fin t))
    else (M i).toDigraph.lexProd (⊥ : Digraph (Fin t))
  have hD_decomp : Gtop.IsArcDecomposition D := by
    refine isArcDecomposition_iff.mpr ⟨fun i j hij ↦ ?_, ?_⟩
    · dsimp only
      rw [disjoint_iff]
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [inf_adj, bot_adj, iff_false, not_and]
      intro h1 h2
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact hij (hi.trans hj.symm)
      · subst hi
        simp only [D, ↓reduceIte, hj, sup_adj, diag, disjointCopies_adj, SimpleGraph.toDigraph_adj,
          SimpleGraph.top_adj, lexProd_adj, bot_adj, and_false, or_false] at h1 h2
        rcases h1 with ⟨rfl, -⟩ | hM0
        · exact (M j).ne_of_adj h2 rfl
        · exact hj (hM.isEdgeDecomposition.adj_unique hM0 h2).symm
      · subst hj
        simp only [D, ↓reduceIte, hi, sup_adj, diag, disjointCopies_adj, SimpleGraph.toDigraph_adj,
          SimpleGraph.top_adj, lexProd_adj, bot_adj, and_false, or_false] at h1 h2
        rcases h2 with ⟨rfl, -⟩ | hM0
        · exact (M i).ne_of_adj h1 rfl
        · exact hi (hM.isEdgeDecomposition.adj_unique h1 hM0)
      · simp only [D, hi, hj, ↓reduceIte, lexProd_adj, SimpleGraph.toDigraph_adj, bot_adj,
          and_false, or_false] at h1 h2
        exact hij (hM.isEdgeDecomposition.adj_unique h1 h2)
    · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [iSup_adj, Gtop, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, ne_eq]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h0 : i = i₀
        · subst h0
          simp only [D, ↓reduceIte, sup_adj, diag, disjointCopies_adj, SimpleGraph.toDigraph_adj,
            SimpleGraph.top_adj, lexProd_adj, bot_adj, and_false, or_false] at hi
          rcases hi with ⟨-, hy⟩ | hM0
          · intro hEq; exact hy (congrArg Prod.snd hEq)
          · intro hEq; exact (M i₀).ne_of_adj hM0 (congrArg Prod.fst hEq)
        · simp only [D, h0, ↓reduceIte, lexProd_adj, SimpleGraph.toDigraph_adj, bot_adj,
            and_false, or_false] at hi
          intro hEq; exact (M i).ne_of_adj hi (congrArg Prod.fst hEq)
      · intro hne
        by_cases hx : x₁ = x₂
        · refine ⟨i₀, ?_⟩
          have hy : y₁ ≠ y₂ := fun hy ↦ hne (Prod.ext hx hy)
          simp [D, diag, hx, hy]
        · obtain ⟨i, hi⟩ := hM.isEdgeDecomposition.adj_iff.mp hx
          refine ⟨i, ?_⟩
          by_cases h0 : i = i₀
          · subst h0; simp [D, hi]
          · simp [D, h0, hi]
  have hD_piece : ∀ i : Fin r, ∃ (c : ℕ) (F : Fin c → Digraph W),
      0 < c ∧ (D i).IsArcDecomposition F ∧ ∀ j, Gtop.IsDirectedCycleFactor (2 * t) (F j) := by
    intro i
    by_cases h0 : i = i₀
    · subst h0
      have hHfac : Gtop.IsHFactor ((⊤ : SimpleGraph (Fin 2 × Fin t)).toDigraph) (D i₀) := by
        rcases SimpleGraph.isHFactor_iff.mp (hMi i₀) with
          ⟨-, P, hPne, hPdisj, hPcov, hPedges, hPiso⟩
        let lift : Set (Fin (2 * k)) → Set W := fun S ↦ S ×ˢ (Set.univ : Set (Fin t))
        refine isHFactor_iff.mpr ⟨hD_decomp.le i₀, lift '' P, hPne.image lift, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
          have hS12 : S₁ ≠ S₂ := fun hEq ↦ hne (congrArg lift hEq)
          have hdisj : Disjoint S₁ S₂ := hPdisj hS₁ hS₂ hS12
          rw [Function.onFun, Set.disjoint_iff]
          rintro ⟨x, y⟩ ⟨⟨hx₁, _⟩, ⟨hx₂, _⟩⟩
          exact (Set.disjoint_iff.mp hdisj) ⟨hx₁, hx₂⟩
        · ext ⟨x, y⟩
          simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
          have hx : x ∈ ⋃₀ P := by rw [hPcov]; trivial
          rcases Set.mem_sUnion.mp hx with ⟨S, hSP, hxS⟩
          exact ⟨lift S, ⟨S, hSP, rfl⟩, ⟨hxS, trivial⟩⟩
        · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hadj
          simp only [D, ↓reduceIte, sup_adj, diag, disjointCopies_adj, SimpleGraph.toDigraph_adj,
            SimpleGraph.top_adj, lexProd_adj, bot_adj, and_false, or_false] at hadj
          rcases hadj with ⟨rfl, -⟩ | hM0
          · have hx : x₁ ∈ ⋃₀ P := by rw [hPcov]; trivial
            rcases Set.mem_sUnion.mp hx with ⟨S, hSP, hxS⟩
            exact ⟨lift S, ⟨S, hSP, rfl⟩, ⟨hxS, trivial⟩, ⟨hxS, trivial⟩⟩
          · rcases hPedges hM0 with ⟨S, hSP, hx₁, hx₂⟩
            exact ⟨lift S, ⟨S, hSP, rfl⟩, ⟨hx₁, trivial⟩, ⟨hx₂, trivial⟩⟩
        · rintro _ ⟨S, hSP, rfl⟩
          rcases hPiso S hSP with ⟨φ⟩
          refine ⟨{
            toEquiv := {
              toFun := fun u ↦ (φ ⟨u.val.1, u.property.1⟩, u.val.2)
              invFun := fun p ↦ ⟨((φ.symm p.1).val, p.2), ⟨(φ.symm p.1).property, trivial⟩⟩
              left_inv := fun ⟨⟨x, y⟩, ⟨hx, _⟩⟩ ↦ by
                apply Subtype.ext
                exact Prod.ext (congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)) rfl
              right_inv := fun ⟨a, y⟩ ↦ Prod.ext (φ.apply_symm_apply a) rfl
            }
            map_rel_iff' := fun {u v} ↦ by
              rcases u with ⟨⟨x₁, y₁⟩, ⟨hx₁, _⟩⟩
              rcases v with ⟨⟨x₂, y₂⟩, ⟨hx₂, _⟩⟩
              simp only [induce_adj, D, ↓reduceIte, sup_adj, diag, disjointCopies_adj,
                SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, lexProd_adj, bot_adj, and_false,
                or_false, Equiv.coe_fn_mk, ne_eq, Prod.mk.injEq, not_and]
              have hφ : (M i₀).Adj x₁ x₂ ↔ φ ⟨x₁, hx₁⟩ ≠ φ ⟨x₂, hx₂⟩ := by
                simpa [SimpleGraph.induce_adj, SimpleGraph.top_adj] using
                  (φ.map_adj_iff (v := ⟨x₁, hx₁⟩) (w := ⟨x₂, hx₂⟩)).symm
              have hx_eq : x₁ = x₂ ↔ φ ⟨x₁, hx₁⟩ = φ ⟨x₂, hx₂⟩ := by
                constructor
                · intro h; subst h; rfl
                · intro h; exact congrArg Subtype.val (φ.injective h)
              rw [hφ, hx_eq]
              tauto
          }⟩
      have hT : ((⊤ : SimpleGraph (Fin 2 × Fin t)).toDigraph).HasDirectedCycleFactorization
          (2 * t) :=
        tillson_even_hamiltonian_directedCycleFactorization ht (by simp)
      obtain ⟨c, G, hc_pos, hGdecomp, hGfac⟩ :=
        (hasDirectedCycleFactorization_iff.mp hT).2.exists_isArcDecomposition
      obtain ⟨F, hFdecomp, hFfac⟩ := hHfac.lift_isArcDecomposition hGdecomp hGfac
      exact ⟨c, F, hc_pos, hFdecomp,
        fun j ↦ isDirectedCycleFactor_iff.mpr ⟨by omega, hFfac j⟩⟩
    · have hHfac₀ :
          (((⊤ : SimpleGraph (Fin (2 * k))).toDigraph).lexProd (⊥ : Digraph (Fin t))).IsHFactor
            (((⊤ : SimpleGraph (Fin 2)).toDigraph).lexProd (⊥ : Digraph (Fin t))) (D i) := by
        simpa [D, h0] using (hMi i).toDigraph.lexProd_bot (Fin t)
      rw [top_toDigraph_lexProd_bot_eq_completeEquipartite 2 t] at hHfac₀
      have hle :
          ((⊤ : SimpleGraph (Fin (2 * k))).toDigraph).lexProd (⊥ : Digraph (Fin t)) ≤ Gtop := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hadj
        simp only [lexProd_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, bot_adj,
          and_false, or_false] at hadj
        intro hEq
        exact hadj (congrArg Prod.fst hEq)
      have hHfac : Gtop.IsHFactor ((SimpleGraph.completeEquipartiteGraph 2 t).toDigraph) (D i) :=
        hHfac₀.mono hle
      have hBS := burgess_sajna_completeEquipartite_two_decomposition (m := 2 * t) (x := 1)
        (by omega) ⟨t, by ring⟩ (by omega)
      rw [show 2 * t * 1 / 2 = t by omega] at hBS
      obtain ⟨G, hGdecomp, hGfac⟩ := hBS
      obtain ⟨F, hFdecomp, hFfac⟩ :=
        hHfac.lift_isArcDecomposition hGdecomp (fun j ↦ (hGfac j).isHFactor)
      exact ⟨t, F, by omega, hFdecomp,
        fun j ↦ isDirectedCycleFactor_iff.mpr ⟨by omega, hFfac j⟩⟩
  let c : Fin r → ℕ := fun i ↦ (hD_piece i).choose
  let F : ∀ i : Fin r, Fin (c i) → Digraph W := fun i ↦ (hD_piece i).choose_spec.choose
  have hspec : ∀ i : Fin r, 0 < c i ∧ (D i).IsArcDecomposition (F i) ∧
      ∀ j, Gtop.IsDirectedCycleFactor (2 * t) (F i j) :=
    fun i ↦ (hD_piece i).choose_spec.choose_spec
  have hsigma := hD_decomp.sigma (fun i ↦ (hspec i).2.1)
  have : Nonempty (Σ i : Fin r, Fin (c i)) := ⟨⟨i₀, ⟨0, (hspec i₀).1⟩⟩⟩
  exact HasDirectedCycleFactorization.of_isArcDecomposition hsigma (fun z ↦ (hspec z.1).2.2 z.2)

/-- **Burgess–Šajna even-cycle directed Oberwolfach theorem**
(A. Burgess and M. Šajna, *On the directed Oberwolfach Problem with equal cycle lengths*,
Electronic Journal of Combinatorics **21**(1) (2014), #P1.15, Theorem 1.2): for every even cycle
length `m ≥ 2` and every component count `k ≥ 1`, the bidirected complete digraph
`((⊤ : SimpleGraph V).toDigraph)` on `m * k` vertices admits a uniform directed `m`-cycle
factorization if and only if `(m, k) ≠ (4, 1)` and `(m, k) ≠ (6, 1)`. -/
theorem burgess_sajna_even_directedCycleFactorization_iff
    {V : Type*} [Fintype V] {m k : ℕ} (hm : 2 ≤ m) (hm_even : Even m) (hk : 1 ≤ k)
    (hcard : Fintype.card V = m * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization m ↔
      (m, k) ≠ (4, 1) ∧ (m, k) ≠ (6, 1) := by
  constructor
  · intro hcf
    refine ⟨fun h4 ↦ ?_, fun h6 ↦ ?_⟩
    · have hm4 : m = 4 := congrArg Prod.fst h4
      have hk1 : k = 1 := congrArg Prod.snd h4
      subst hm4; subst hk1
      let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq (by omega)
      exact not_hasDirectedCycleFactorization_four_fin4
        ((topDigraphIsoOfEquiv e).hasDirectedCycleFactorization_iff.mp hcf)
    · have hm6 : m = 6 := congrArg Prod.fst h6
      have hk1 : k = 1 := congrArg Prod.snd h6
      subst hm6; subst hk1
      let e : V ≃ Fin 6 := Fintype.equivFinOfCardEq (by omega)
      exact not_hasDirectedCycleFactorization_six_fin6
        ((topDigraphIsoOfEquiv e).hasDirectedCycleFactorization_iff.mp hcf)
  · rintro ⟨hne4, hne6⟩
    obtain ⟨t, ht_eq⟩ := hm_even
    have hm_eq : m = 2 * t := by omega
    subst hm_eq
    have ht1 : 1 ≤ t := by omega
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      exact hasDirectedCycleFactorization_two_complete_of_even hk (by simpa using hcard)
    · by_cases ht_eq2 : t = 2
      · subst ht_eq2
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          exact hne4 (Prod.ext rfl hk1)
        exact hasDirectedCycleFactorization_four_complete hk2 (by simpa using hcard)
      · by_cases ht_eq3 : t = 3
        · subst ht_eq3
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by omega
            exact hne6 (Prod.ext rfl hk1)
          exact hasDirectedCycleFactorization_six_complete hk2 (by simpa using hcard)
        · exact hasDirectedCycleFactorization_even_ge_eight (by omega) hk hcard

/-- **Odd-order uniform directed Oberwolfach theorem**: for every odd cycle length `m ≥ 3` and odd
component count `k`, the bidirected complete digraph `((⊤ : SimpleGraph V).toDigraph)` on `m * k`
vertices admits a uniform directed `m`-cycle factorization, obtained by orienting each undirected
cycle factor of the Alspach–Schellenberg–Stinson–Wagner factorization in both directions (see also
J.-C. Bermond, A. Germa, and D. Sotteau, *Resolvable decomposition of $K_n^*$*, Journal of
Combinatorial Theory, Series A **26** (1979), 179–185, and A. Burgess and M. Šajna, Electronic
Journal of Combinatorics **21**(1) (2014), #P1.15). -/
@[megatheorem_corollary]
theorem bermond_sajna_odd_directedCycleFactorization
    {V : Type*} [Fintype V] {m k : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) (hk_odd : Odd k)
    (hcard : Fintype.card V = m * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization m :=
  (PaperLib.SimpleGraph.alspach_schellenberg_stinson_wagner_odd_cycleFactorization
    hm hm_odd hk_odd hcard).toDigraph_hasDirectedCycleFactorization

/-- **Combined even-cycle and odd-order uniform directed Oberwolfach characterization**: for `k ≥ 1`
and either even `m ≥ 2` or odd `m ≥ 3` with odd `k`, the bidirected complete digraph
`((⊤ : SimpleGraph V).toDigraph)` on `m * k` vertices admits a uniform directed `m`-cycle
factorization if and only if `(m, k) ≠ (4, 1)` and `(m, k) ≠ (6, 1)`. -/
@[megatheorem_corollary]
theorem directedOberwolfach_even_or_odd_iff
    {V : Type*} [Fintype V] {m k : ℕ} (hk : 1 ≤ k)
    (hm : (2 ≤ m ∧ Even m) ∨ (3 ≤ m ∧ Odd m ∧ Odd k))
    (hcard : Fintype.card V = m * k) :
    ((⊤ : SimpleGraph V).toDigraph).HasDirectedCycleFactorization m ↔
      (m, k) ≠ (4, 1) ∧ (m, k) ≠ (6, 1) := by
  rcases hm with ⟨hm2, hm_even⟩ | ⟨hm3, hm_odd, hk_odd⟩
  · exact burgess_sajna_even_directedCycleFactorization_iff hm2 hm_even hk hcard
  · refine iff_of_true (bermond_sajna_odd_directedCycleFactorization hm3 hm_odd hk_odd hcard) ?_
    rcases hm_odd with ⟨q, hq⟩
    refine ⟨fun h4 ↦ ?_, fun h6 ↦ ?_⟩
    · have := congrArg Prod.fst h4; omega
    · have := congrArg Prod.fst h6; omega

end DirectedOberwolfachTheorems

end Digraph

end
