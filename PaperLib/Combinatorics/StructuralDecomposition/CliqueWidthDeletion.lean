module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Clique-Width of Forests and Vertex-Deletion Bounds

Courcelle and Olariu's sharp vertex-deletion bounds and forest upper bound under standard Lean
axioms for `SimpleGraph.HasCliqueWidth` and `SimpleGraph.cliqueWidth`:

* Every finite tree and every finite acyclic graph (forest) has clique-width at most `3`.
* Deleting a single vertex at most doubles clique-width: for every `1 ≤ k`, if `G - {v}` has
  clique-width at most `k`, then `G` has clique-width at most `2 * k`.
* Deleting any vertex set `D` on a finite graph yields `G.HasCliqueWidth (k * 2 ^ D.ncard)` whenever
  `1 ≤ k` and `G - D` has clique-width at most `k`.
* Every feedback vertex set `D` of a finite graph `G` yields `G.cliqueWidth ≤ 3 * 2 ^ D.ncard`, so
  `G.cliqueWidth ≤ 3 * 2 ^ G.feedbackVertexNum.toNat`.

## Main results

* `PaperLib.SimpleGraph.IsTree.hasCliqueWidth_three`,
  `PaperLib.SimpleGraph.IsTree.cliqueWidth_le_three`,
  `PaperLib.SimpleGraph.IsAcyclic.hasCliqueWidth_three`,
  `PaperLib.SimpleGraph.IsAcyclic.cliqueWidth_le_three`: trees and forests have clique-width at
  most `3`.
* `PaperLib.SimpleGraph.HasCliqueWidth.of_induce_compl_singleton`,
  `PaperLib.SimpleGraph.cliqueWidth_le_of_induce_compl_singleton`,
  `PaperLib.SimpleGraph.HasCliqueWidth.of_induce_compl`,
  `PaperLib.SimpleGraph.cliqueWidth_le_of_induce_compl`: sharp single- and multi-vertex deletion
  upper bounds for clique-width.
* `PaperLib.SimpleGraph.IsFeedbackVertexSet.hasCliqueWidth`,
  `PaperLib.SimpleGraph.IsFeedbackVertexSet.cliqueWidth_le`,
  `PaperLib.SimpleGraph.cliqueWidth_le_of_feedbackVertexNum`: exponential feedback-vertex-set
  clique-width upper bounds.

## References

* B. Courcelle and S. Olariu, *Upper bounds to the clique width of graphs*, Discrete Appl. Math.
  101 (2000), no. 1–3, 77–114, doi:10.1016/S0166-218X(99)00184-5.
* Ajinkya Gaikwad, Soumen Maity, *Defensive Alliances in Graphs*, arXiv:2111.05545 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section VertexDeletion

variable {V : Type*}

private structure SplitPkg {k : ℕ} (e : CwExpr k) (p : e.Vertex → Bool) where
  expr : CwExpr (2 * k)
  eqv : expr.Vertex ≃ e.Vertex
  lbl : ∀ x : expr.Vertex, (expr.label x).val =
    2 * (e.label (eqv x)).val + if p (eqv x) then 1 else 0
  adj : ∀ x y : expr.Vertex, expr.graph.Adj x y ↔ e.graph.Adj (eqv x) (eqv y)

private lemma exists_splitPkg : {k : ℕ} → (e : CwExpr k) → (p : e.Vertex → Bool) →
    Nonempty (SplitPkg e p)
  | _, .empty, _ =>
      ⟨⟨.empty, Equiv.refl Empty, fun x ↦ Empty.elim x, fun x ↦ Empty.elim x⟩⟩
  | _, .vertex l, p =>
      ⟨⟨.vertex ⟨2 * l.val + if p () then 1 else 0, by have := l.isLt; split_ifs <;> omega⟩,
        Equiv.refl Unit, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩⟩
  | _, .union e₁ e₂, p =>
      let ⟨⟨e₁', φ₁, hl₁, ha₁⟩⟩ := exists_splitPkg e₁ (fun x ↦ p (.inl x))
      let ⟨⟨e₂', φ₂, hl₂, ha₂⟩⟩ := exists_splitPkg e₂ (fun y ↦ p (.inr y))
      ⟨⟨.union e₁' e₂', φ₁.sumCongr φ₂,
        fun z ↦ by rcases z with x | y; exacts [hl₁ x, hl₂ y],
        fun z w ↦ by
          rcases z with x | x <;> rcases w with y | y
          exacts [ha₁ x y, Iff.rfl, Iff.rfl, ha₂ x y]⟩⟩
  | _, .relabel s d hne e, p =>
      let ⟨⟨e', φ, hl, ha⟩⟩ := exists_splitPkg e p
      let s0 : Fin (2 * _) := ⟨2 * s.val, by have := s.isLt; omega⟩
      let d0 : Fin (2 * _) := ⟨2 * d.val, by have := d.isLt; omega⟩
      let s1 : Fin (2 * _) := ⟨2 * s.val + 1, by have := s.isLt; omega⟩
      let d1 : Fin (2 * _) := ⟨2 * d.val + 1, by have := d.isLt; omega⟩
      let h0ne : s0 ≠ d0 :=
        fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp [s0, d0] at hv; omega))
      let h1ne : s1 ≠ d1 :=
        fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp [s1, d1] at hv; omega))
      let r1 := CwExpr.relabel s0 d0 h0ne e'
      let r2 := CwExpr.relabel s1 d1 h1ne r1
      ⟨⟨r2, φ, fun x ↦ by
        have ih : (e'.label x).val = 2 * (e.label (φ x)).val + if p (φ x) then 1 else 0 := hl x
        change (r2.label x).val =
          2 * ((if e.label (φ x) = s then d else e.label (φ x))).val + if p (φ x) then 1 else 0
        have hr2 : r2.label x = if r1.label x = s1 then d1 else r1.label x := rfl
        have hr1 : r1.label x = if e'.label x = s0 then d0 else e'.label x := rfl
        rw [hr2, hr1]
        by_cases hpu : p (φ x) = true <;> by_cases hlu : e.label (φ x) = s
        · have h0 : s1 ≠ s0 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [s0, s1] at hv; omega
          have h1 : e'.label x = s1 :=
            Fin.ext (by dsimp [s1]; simpa [hpu, hlu] using ih)
          simp only [h1, h0, hpu, hlu, ↓reduceIte]; rfl
        · have hneV : (e.label (φ x)).val ≠ s.val := fun h ↦ hlu (Fin.ext h)
          have h0 : e'.label x ≠ s0 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [s0] at hv; simp [hpu] at ih; omega
          have h1 : e'.label x ≠ s1 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [s1] at hv; simp [hpu] at ih; omega
          simp only [h0, h1, hpu, hlu, ↓reduceIte, ih]
        · have h0 : e'.label x = s0 :=
            Fin.ext (by dsimp [s0]; simpa [hpu, hlu] using ih)
          have h1 : d0 ≠ s1 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [d0, s1] at hv; omega
          simp only [h0, h1, hpu, hlu, ↓reduceIte]; rfl
        · have hneV : (e.label (φ x)).val ≠ s.val := fun h ↦ hlu (Fin.ext h)
          have h0 : e'.label x ≠ s0 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [s0] at hv; simp [hpu] at ih; omega
          have h1 : e'.label x ≠ s1 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [s1] at hv; simp [hpu] at ih; omega
          simp only [h0, h1, hpu, hlu, ↓reduceIte, ih],
       ha⟩⟩
  | _, .join s d hne e, p =>
      let ⟨⟨e', φ, hl, ha⟩⟩ := exists_splitPkg e p
      let s0 : Fin (2 * _) := ⟨2 * s.val, by have := s.isLt; omega⟩
      let s1 : Fin (2 * _) := ⟨2 * s.val + 1, by have := s.isLt; omega⟩
      let d0 : Fin (2 * _) := ⟨2 * d.val, by have := d.isLt; omega⟩
      let d1 : Fin (2 * _) := ⟨2 * d.val + 1, by have := d.isLt; omega⟩
      let j1 := CwExpr.join s0 d0
        (fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp [s0, d0] at hv; omega))) e'
      let j2 := CwExpr.join s0 d1
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp [s0, d1] at hv; omega) j1
      let j3 := CwExpr.join s1 d0
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp [s1, d0] at hv; omega) j2
      let j4 := CwExpr.join s1 d1
        (fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp [s1, d1] at hv; omega))) j3
      ⟨⟨j4, φ, hl, fun x y ↦ by
        have hpair (a : Fin _) (z : e'.Vertex) :
            (e'.label z = ⟨2 * a.val, by have := a.isLt; omega⟩ ∨
             e'.label z = ⟨2 * a.val + 1, by have := a.isLt; omega⟩) ↔
            e.label (φ z) = a := by
          have hlbl := hl z
          constructor
          · rintro (h | h) <;> apply Fin.ext <;>
              (have hv := congrArg Fin.val h; dsimp at hv
               cases hbz : p (φ z) <;> simp [hbz] at hlbl <;> omega)
          · intro h; rw [h] at hlbl
            cases hbz : p (φ z)
            · exact .inl (Fin.ext (by simpa [hbz] using hlbl))
            · exact .inr (Fin.ext (by simpa [hbz] using hlbl))
        have hj4 : j4.graph.Adj x y ↔
            e'.graph.Adj x y ∨
            (e'.label x = s0 ∨ e'.label x = s1) ∧ (e'.label y = d0 ∨ e'.label y = d1) ∨
            (e'.label x = d0 ∨ e'.label x = d1) ∧ (e'.label y = s0 ∨ e'.label y = s1) := by
          simp only [j4, j3, j2, j1, CwExpr.graph_join_adj, CwExpr.label_join]
          tauto
        rw [hj4, ha x y, hpair s x, hpair d y, hpair d x, hpair s y]
        exact Iff.rfl⟩⟩

private structure RelabelListPkg {m : ℕ} (dst : Fin m) (ls : List (Fin m)) (e : CwExpr m) where
  expr : CwExpr m
  eqv : e.Vertex ≃ expr.Vertex
  adj : ∀ x y : e.Vertex, expr.graph.Adj (eqv x) (eqv y) ↔ e.graph.Adj x y
  lbl : ∀ x : e.Vertex, expr.label (eqv x) = if e.label x ∈ ls then dst else e.label x

private lemma exists_relabelListPkg {m : ℕ} (dst : Fin m) :
    (ls : List (Fin m)) → (∀ l ∈ ls, l ≠ dst) → (e : CwExpr m) →
    Nonempty (RelabelListPkg dst ls e)
  | [], _, e => ⟨⟨e, Equiv.refl _, fun _ _ ↦ Iff.rfl, fun x ↦ by simp⟩⟩
  | l :: ls, h, e =>
      let ⟨⟨e', φ, ha, hl⟩⟩ :=
        exists_relabelListPkg dst ls (fun l' hl' ↦ h l' (List.mem_cons_of_mem l hl')) e
      ⟨⟨.relabel l dst (h l List.mem_cons_self) e', φ, ha, fun x ↦ by
        change (if e'.label (φ x) = l then dst else e'.label (φ x)) =
          if e.label x ∈ l :: ls then dst else e.label x
        rw [hl x]
        by_cases hm : e.label x ∈ ls
        · have hne : dst ≠ l := (h l List.mem_cons_self).symm
          simp [List.mem_cons, hm, hne]
        · by_cases heq : e.label x = l
          · simp only [heq] at hm ⊢; simp [hm]
          · simp [List.mem_cons, hm, heq]⟩⟩

private structure EdgelessPkg {k : ℕ} (l : Fin k) (n : ℕ) where
  expr : CwExpr k
  eqv : expr.Vertex ≃ Fin n
  lbl : ∀ x : expr.Vertex, expr.label x = l
  nadj : ∀ x y : expr.Vertex, ¬ expr.graph.Adj x y

private lemma exists_edgelessPkg {k : ℕ} (l : Fin k) : (n : ℕ) → Nonempty (EdgelessPkg l n)
  | 0 =>
      ⟨⟨.empty, ⟨Empty.elim, Fin.elim0, fun x ↦ Empty.elim x, fun x ↦ x.elim0⟩,
        fun x ↦ Empty.elim x, fun x ↦ Empty.elim x⟩⟩
  | n + 1 =>
      let ⟨⟨e, φ, hl, ha⟩⟩ := exists_edgelessPkg l n
      let eqv : Unit ⊕ e.Vertex ≃ Fin (n + 1) :=
        ((Equiv.refl Unit).sumCongr φ).trans
          ⟨Sum.elim (fun _ ↦ 0) Fin.succ, Fin.cases (.inl ()) (fun i ↦ .inr i),
            fun z ↦ by rcases z with _ | _; exacts [rfl, rfl],
            Fin.cases rfl (fun _ ↦ rfl)⟩
      ⟨⟨.union (.vertex l) e, eqv,
        fun z ↦ by rcases z with _ | x; exacts [rfl, hl x],
        fun z w ↦ by
          rcases z with _ | x <;> rcases w with _ | y
          · exact id
          · simp
          · simp
          · simpa using ha x y⟩⟩

private lemma cwExpr_one_not_adj : ∀ (e : CwExpr 1) (x y : e.Vertex), ¬ e.graph.Adj x y
  | .empty, x, _ => x.elim
  | .vertex _, (), () => id
  | .union e₁ _, .inl x, .inl y => cwExpr_one_not_adj e₁ x y
  | .union _ _, .inl _, .inr _ => by simp
  | .union _ _, .inr _, .inl _ => by simp
  | .union _ e₂, .inr x, .inr y => cwExpr_one_not_adj e₂ x y
  | .join s d hne _, _, _ => (hne (Subsingleton.elim s d)).elim
  | .relabel s d hne _, _, _ => (hne (Subsingleton.elim s d)).elim

private lemma hasCliqueWidth_two_of_induce_compl_singleton_one {G : SimpleGraph V} (v : V)
    (h : (G.induce ({v}ᶜ : Set V)).HasCliqueWidth 1) : G.HasCliqueWidth 2 := by
  classical
  obtain ⟨e, ⟨iso⟩⟩ := h
  have : Finite ↥({v}ᶜ : Set V) := Finite.of_equiv e.Vertex iso.toEquiv
  let _ : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
  have hbot : ∀ a b : ↥({v}ᶜ : Set V), ¬ G.Adj a.val b.val := fun a b hab ↦
    cwExpr_one_not_adj e (iso.symm a) (iso.symm b) (iso.symm.map_adj_iff.mpr hab)
  let Nset : Set V := {u : V | u ≠ v ∧ G.Adj v u}
  let Mset : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  have : Finite Nset :=
      Finite.of_injective (fun x : Nset ↦ (⟨x.val, x.property.1⟩ : ↥({v}ᶜ : Set V)))
    fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
  have : Finite Mset :=
      Finite.of_injective (fun x : Mset ↦ (⟨x.val, x.property.1⟩ : ↥({v}ᶜ : Set V)))
    fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
  obtain ⟨⟨eN, φN, hlN, haN⟩⟩ := exists_edgelessPkg (1 : Fin 2) (Nat.card Nset)
  obtain ⟨⟨eM, φM, hlM, haM⟩⟩ := exists_edgelessPkg (0 : Fin 2) (Nat.card Mset)
  let eqN : eN.Vertex ≃ Nset := φN.trans (Finite.equivFin Nset).symm
  let eqM : eM.Vertex ≃ Mset := φM.trans (Finite.equivFin Mset).symm
  let star : CwExpr 2 := .join 0 1 (by decide) (.union (.vertex 0) eN)
  let full : CwExpr 2 := .union star eM
  let toV : (Unit ⊕ eN.Vertex) ⊕ eM.Vertex → V
    | .inl (.inl _) => v
    | .inl (.inr x) => (eqN x).val
    | .inr y => (eqM y).val
  let fromV (u : V) : (Unit ⊕ eN.Vertex) ⊕ eM.Vertex :=
    if huv : u = v then .inl (.inl ())
    else if hadj : G.Adj v u then .inl (.inr (eqN.symm ⟨u, huv, hadj⟩))
    else .inr (eqM.symm ⟨u, huv, hadj⟩)
  have hleft : Function.LeftInverse fromV toV := fun z ↦ by
    rcases z with ((_ | x) | y)
    · simp [toV, fromV]
    · have h1 := (eqN x).property.1; have h2 := (eqN x).property.2
      simp only [toV, fromV, h1, h2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · have h1 := (eqM y).property.1; have h2 := (eqM y).property.2
      simp only [toV, fromV, h1, h2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hright : Function.RightInverse fromV toV := fun u ↦ by
    by_cases huv : u = v
    · simp [toV, fromV, huv]
    · by_cases hadj : G.Adj v u <;> simp [toV, fromV, huv, hadj]
  refine ⟨full, ⟨⟨⟨toV, fromV, hleft, hright⟩, fun {a b} ↦ Iff.symm ?_⟩⟩⟩
  dsimp
  rcases a with ((_ | x) | x) <;> rcases b with ((_ | y) | y)
  · simp [full, star, toV]
  · change star.graph.Adj (.inl ()) (.inr y) ↔ G.Adj v (eqN y).val
    have h1 : ((CwExpr.vertex 0).union eN).label (.inl ()) = 0 := rfl
    have h2 : ((CwExpr.vertex 0).union eN).label (.inr y) = 1 := hlN y
    have hs : star.graph.Adj (.inl ()) (.inr y) :=
      (CwExpr.graph_join_adj ..).mpr (.inr (.inl ⟨h1, h2⟩))
    simp [hs, (eqN y).property.2]
  · simp [full, toV, (eqM y).property.2]
  · change star.graph.Adj (.inr x) (.inl ()) ↔ G.Adj (eqN x).val v
    have h1 : ((CwExpr.vertex 0).union eN).label (.inr x) = 1 := hlN x
    have h2 : ((CwExpr.vertex 0).union eN).label (.inl ()) = 0 := rfl
    have hs : star.graph.Adj (.inr x) (.inl ()) :=
      (CwExpr.graph_join_adj ..).mpr (.inr (.inr ⟨h1, h2⟩))
    simp [hs, (eqN x).property.2.symm]
  · have hno : ¬ G.Adj (eqN x).val (eqN y).val :=
      hbot ⟨_, (eqN x).property.1⟩ ⟨_, (eqN y).property.1⟩
    change star.graph.Adj (.inr x) (.inr y) ↔ G.Adj (eqN x).val (eqN y).val
    have h1 : ((CwExpr.vertex 0).union eN).label (.inr x) = 1 := hlN x
    have h2 : ((CwExpr.vertex 0).union eN).label (.inr y) = 1 := hlN y
    simp [star, CwExpr.graph_join_adj, h1, h2, haN x y, hno]
  · have hno : ¬ G.Adj (eqN x).val (eqM y).val :=
      hbot ⟨_, (eqN x).property.1⟩ ⟨_, (eqM y).property.1⟩
    simp [full, toV, hno]
  · have hno : ¬ G.Adj (eqM x).val v := fun h' ↦ (eqM x).property.2 h'.symm
    simp [full, toV, hno]
  · have hno : ¬ G.Adj (eqM x).val (eqN y).val :=
      hbot ⟨_, (eqM x).property.1⟩ ⟨_, (eqN y).property.1⟩
    simp [full, toV, hno]
  · have hno : ¬ G.Adj (eqM x).val (eqM y).val :=
      hbot ⟨_, (eqM x).property.1⟩ ⟨_, (eqM y).property.1⟩
    simp [full, toV, haM x y, hno]

/-- Courcelle–Olariu single-vertex deletion bound: for `1 ≤ k`, if `G - {v}` has clique-width at
most `k`, then `G` has clique-width at most `2 * k`. -/
theorem HasCliqueWidth.of_induce_compl_singleton {G : SimpleGraph V} (v : V) {k : ℕ} (hk : 1 ≤ k)
    (h : (G.induce ({v}ᶜ : Set V)).HasCliqueWidth k) : G.HasCliqueWidth (2 * k) := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact hasCliqueWidth_two_of_induce_compl_singleton_one v h
  obtain ⟨e, ⟨iso⟩⟩ := h
  let p : e.Vertex → Bool := fun x ↦ decide (G.Adj v (iso x).val)
  obtain ⟨⟨eSplit, sEq, hSplitLbl, hSplitAdj⟩⟩ := exists_splitPkg e p
  let f0 : Fin (2 * k) := ⟨0, by omega⟩
  let f1 : Fin (2 * k) := ⟨1, by omega⟩
  let f2 : Fin (2 * k) := ⟨2, by omega⟩
  let evens : List (Fin (2 * k)) := (List.finRange (2 * k)).filter fun l ↦ l.val % 2 == 0 && l ≠ f0
  let odds : List (Fin (2 * k)) := (List.finRange (2 * k)).filter fun l ↦ l.val % 2 == 1 && l ≠ f1
  have hevens : ∀ l ∈ evens, l ≠ f0 := fun l hl ↦ by
    simp only [evens, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.2.2
  have hodds : ∀ l ∈ odds, l ≠ f1 := fun l hl ↦ by
    simp only [odds, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.2.2
  obtain ⟨⟨eMid, mEq, hmAdj, hmLbl⟩⟩ := exists_relabelListPkg f0 evens hevens eSplit
  obtain ⟨⟨eCollapsed, cEq, hcAdj, hcLbl⟩⟩ := exists_relabelListPkg f1 odds hodds eMid
  let colEq : eSplit.Vertex ≃ eCollapsed.Vertex := mEq.trans cEq
  have hcol_adj (x y : eSplit.Vertex) :
      eCollapsed.graph.Adj (colEq x) (colEq y) ↔ eSplit.graph.Adj x y :=
    (hcAdj _ _).trans (hmAdj x y)
  have hcol_label (x : eSplit.Vertex) :
      eCollapsed.label (colEq x) = if p (sEq x) then f1 else f0 := by
    change eCollapsed.label (cEq (mEq x)) = _
    rw [hcLbl, hmLbl]
    have hlbl := hSplitLbl x
    cases hpx : p (sEq x)
    · have hmod : (eSplit.label x).val % 2 = 0 := by
        have h' : (eSplit.label x).val = 2 * (e.label (sEq x)).val := by simpa [hpx] using hlbl
        omega
      have hnot_odd : f0 ∉ odds := by simp [odds, f0]
      by_cases hx0 : eSplit.label x = f0
      · simp [hx0, hnot_odd]
      · have hmem_ev : eSplit.label x ∈ evens := by simp [evens, List.mem_finRange, hmod, hx0]
        simp [hmem_ev, hnot_odd]
    · have hmod : (eSplit.label x).val % 2 = 1 := by
        have h' : (eSplit.label x).val = 2 * (e.label (sEq x)).val + 1 := by simpa [hpx] using hlbl
        omega
      have hnot_ev : eSplit.label x ∉ evens := fun hm ↦ by
        simp only [evens, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm; omega
      by_cases hx1 : eSplit.label x = f1
      · have hf1e : f1 ∉ evens := hx1 ▸ hnot_ev
        have hf1o : f1 ∉ odds := by simp [odds, f1]
        simp [hx1, hf1e, hf1o]
      · have hmem_od : eSplit.label x ∈ odds := by simp [odds, List.mem_finRange, hmod, hx1]
        simp [hnot_ev, hmem_od]
  have h21 : f2 ≠ f1 := fun h ↦ by have := congrArg Fin.val h; dsimp [f2, f1] at this; omega
  let full : CwExpr (2 * k) := .join f2 f1 h21 (.union (.vertex f2) eCollapsed)
  let toV : Unit ⊕ eCollapsed.Vertex → V
    | .inl _ => v
    | .inr x => (iso (sEq (colEq.symm x))).val
  let fromV (u : V) : Unit ⊕ eCollapsed.Vertex :=
    if huv : u = v then .inl ()
    else .inr (colEq (sEq.symm (iso.symm ⟨u, huv⟩)))
  have hleft : Function.LeftInverse fromV toV := fun z ↦ by
    rcases z with _ | x
    · simp [toV, fromV]
    · set y := iso (sEq (colEq.symm x))
      have hne : y.val ≠ v := y.property
      have heta : (⟨y.val, hne⟩ : ↥({v}ᶜ : Set V)) = y := Subtype.ext rfl
      change (if huv : y.val = v then Sum.inl ()
        else Sum.inr (colEq (sEq.symm (iso.symm ⟨y.val, huv⟩)))) = Sum.inr x
      simp only [hne, ↓reduceDIte, heta, y]
      simp
  have hright : Function.RightInverse fromV toV := fun u ↦ by
    by_cases huv : u = v <;> simp [toV, fromV, huv]
  refine ⟨full, ⟨⟨⟨toV, fromV, hleft, hright⟩, fun {a b} ↦ ?_⟩⟩⟩
  have hne2_f1 : f1 ≠ f2 := h21.symm
  have hne2_f0 : f0 ≠ f2 := fun h ↦ by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
  have hne1_f0 : f0 ≠ f1 := fun h ↦ by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
  rcases a with _ | x <;> rcases b with _ | y
  · change G.Adj v v ↔ full.graph.Adj (.inl ()) (.inl ())
    simp [full]
  · obtain ⟨y', rfl⟩ := colEq.surjective y
    change G.Adj v (iso (sEq (colEq.symm (colEq y')))).val ↔
      full.graph.Adj (.inl ()) (.inr (colEq y'))
    rw [Equiv.symm_apply_apply]
    have hfull : full.graph.Adj (.inl ()) (.inr (colEq y')) ↔
        eCollapsed.label (colEq y') = f1 := by
      have hl1 : ((CwExpr.vertex f2).union eCollapsed).label (.inl ()) = f2 := rfl
      have hl2 : ((CwExpr.vertex f2).union eCollapsed).label (.inr (colEq y')) =
          eCollapsed.label (colEq y') := rfl
      simp [full, CwExpr.graph_join_adj, hl1, hl2, h21]
    rw [hfull, hcol_label y']
    cases hpy : p (sEq y')
    · simp only [Bool.false_eq_true, ↓reduceIte, hne1_f0, iff_false]; simpa [p] using hpy
    · simp only [↓reduceIte, iff_true]; simpa [p] using hpy
  · obtain ⟨x', rfl⟩ := colEq.surjective x
    change G.Adj (iso (sEq (colEq.symm (colEq x')))).val v ↔
      full.graph.Adj (.inr (colEq x')) (.inl ())
    rw [Equiv.symm_apply_apply, G.adj_comm]
    have hfull : full.graph.Adj (.inr (colEq x')) (.inl ()) ↔
        eCollapsed.label (colEq x') = f1 := by
      have hl1 : ((CwExpr.vertex f2).union eCollapsed).label (.inr (colEq x')) =
          eCollapsed.label (colEq x') := rfl
      have hl2 : ((CwExpr.vertex f2).union eCollapsed).label (.inl ()) = f2 := rfl
      simp [full, CwExpr.graph_join_adj, hl1, hl2, h21]
    rw [hfull, hcol_label x']
    cases hpx : p (sEq x')
    · simp only [Bool.false_eq_true, ↓reduceIte, hne1_f0, iff_false]; simpa [p] using hpx
    · simp only [↓reduceIte, iff_true]; simpa [p] using hpx
  · obtain ⟨x', rfl⟩ := colEq.surjective x
    obtain ⟨y', rfl⟩ := colEq.surjective y
    have hnot2 (z : eSplit.Vertex) : eCollapsed.label (colEq z) ≠ f2 := by
      rw [hcol_label z]; split_ifs <;> assumption
    change G.Adj (iso (sEq (colEq.symm (colEq x')))).val (iso (sEq (colEq.symm (colEq y')))).val ↔
      full.graph.Adj (.inr (colEq x')) (.inr (colEq y'))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hfull : full.graph.Adj (.inr (colEq x')) (.inr (colEq y')) ↔
        eCollapsed.graph.Adj (colEq x') (colEq y') := by
      have hlx : ((CwExpr.vertex f2).union eCollapsed).label (.inr (colEq x')) ≠ f2 := hnot2 x'
      have hly : ((CwExpr.vertex f2).union eCollapsed).label (.inr (colEq y')) ≠ f2 := hnot2 y'
      simp [full, CwExpr.graph_join_adj, hlx, hly]
    rw [hfull, hcol_adj, hSplitAdj x' y', ← iso.map_adj_iff]
    rfl

/-- Single-vertex deletion inequality for `SimpleGraph.cliqueWidth` on finite graphs:
`G.cliqueWidth ≤ 2 * max 1 (G.induce {v}ᶜ).cliqueWidth`. -/
theorem cliqueWidth_le_of_induce_compl_singleton [Finite V] (G : SimpleGraph V) (v : V) :
    G.cliqueWidth ≤ 2 * max 1 (G.induce ({v}ᶜ : Set V)).cliqueWidth :=
  cliqueWidth_le_iff.mpr <| HasCliqueWidth.of_induce_compl_singleton v (le_max_left _ _) <|
    (hasCliqueWidth_cliqueWidth (G.induce ({v}ᶜ : Set V))).mono (le_max_right _ _)

/-- Multi-vertex deletion bound for clique-width: for any finite vertex subset `D ⊆ V` and any
`1 ≤ k`, if `G - D` has clique-width at most `k`, then `G` has clique-width at most
`k * 2 ^ D.ncard`. -/
theorem HasCliqueWidth.of_induce_compl {G : SimpleGraph V} {D : Set V} (hD : D.Finite) {k : ℕ}
    (hk : 1 ≤ k) (h : (G.induce Dᶜ).HasCliqueWidth k) : G.HasCliqueWidth (k * 2 ^ D.ncard) := by
  classical
  have hgen : ∀ (n : ℕ) {U : Type _} (H : SimpleGraph U) (S : Set U),
      S.Finite → S.ncard = n → (H.induce Sᶜ).HasCliqueWidth k →
      H.HasCliqueWidth (k * 2 ^ n) := by
    intro n; induction n with
    | zero =>
        intro U H S hSf hS0 hd
        have hemp : S = ∅ := (Set.ncard_eq_zero hSf).mp hS0
        rw [hemp] at hd
        let iso : H.induce (∅ᶜ : Set U) ≃g H :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, Set.notMem_empty v⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        simpa using (iso.hasCliqueWidth_iff k).mp hd
    | succ m ih =>
        intro U H S hSf hSm hd
        obtain ⟨a, has⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
        rw [pow_succ, ← mul_assoc, show k * 2 ^ m * 2 = 2 * (k * 2 ^ m) by ring]
        refine HasCliqueWidth.of_induce_compl_singleton a
          (Nat.mul_pos hk (Nat.two_pow_pos _)) ?_
        let s' : Set ↥({a}ᶜ : Set U) := {x | x.val ∈ S}
        have hs'f : s'.Finite := hSf.preimage Subtype.val_injective.injOn
        have hs'c : s'.ncard = m := by
          have himg : Subtype.val '' s' = S \ {a} := by
            ext u; simp only [s', Set.mem_image, Subtype.exists, Set.mem_compl_iff,
              Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
            exact ⟨fun ⟨_, hua, huS, rfl⟩ ↦ ⟨huS, hua⟩, fun ⟨huS, hua⟩ ↦ ⟨u, hua, huS, rfl⟩⟩
          have h1 : s'.ncard = (S \ {a}).ncard := by
            rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
          have h2 : S = insert a (S \ {a}) :=
            (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem has)).symm
          have hnot : a ∉ S \ {a} := fun hm ↦ hm.2 rfl
          have h3 : S.ncard = (S \ {a}).ncard + 1 := by
            conv_lhs => rw [h2]
            exact Set.ncard_insert_of_notMem hnot (hSf.sdiff)
          omega
        let iso : H.induce Sᶜ ≃g (H.induce ({a}ᶜ : Set U)).induce s'ᶜ :=
          { toFun := fun x ↦ ⟨⟨x.val, fun h' ↦ x.property (h' ▸ has)⟩, x.property⟩
            invFun := fun y ↦ ⟨y.val.val, y.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact ih (H.induce ({a}ᶜ : Set U)) s' hs'f hs'c ((iso.hasCliqueWidth_iff k).mp hd)
  exact hgen D.ncard G D hD rfl h

/-- Multi-vertex deletion inequality for `SimpleGraph.cliqueWidth` on finite graphs:
`G.cliqueWidth ≤ max 1 (G.induce Dᶜ).cliqueWidth * 2 ^ D.ncard`. -/
theorem cliqueWidth_le_of_induce_compl [Finite V] (G : SimpleGraph V) (D : Set V) :
    G.cliqueWidth ≤ max 1 (G.induce Dᶜ).cliqueWidth * 2 ^ D.ncard :=
  cliqueWidth_le_iff.mpr <| HasCliqueWidth.of_induce_compl (Set.toFinite D) (le_max_left _ _) <|
    (hasCliqueWidth_cliqueWidth (G.induce Dᶜ)).mono (le_max_right _ _)

end VertexDeletion

section TreesAndForests

variable {V : Type*}

private lemma isAcyclic_induce {U : Type*} {G : SimpleGraph U} (hG : G.IsAcyclic) (S : Set U) :
    (G.induce S).IsAcyclic :=
  fun _ c hc ↦
    let emb : G.induce S ↪g G := Embedding.induce S
    hG (c.map emb.toHom) (Walk.IsCycle.map (f := emb.toHom) emb.injective hc)

private lemma reach_induce_of_closed {U : Type*} {T T' : SimpleGraph U} (hle : T' ≤ T)
    {S : Set U} (hclosed : ∀ ⦃x y⦄, x ∈ S → T'.Adj x y → y ∈ S) :
    ∀ {u v : U} (_ : T'.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (T.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => Reachable.rfl
  | _, _, .cons (u := a) (v := b) huz rest, hu, hv =>
      let hz := hclosed hu huz
      (Adj.reachable (G := T.induce S) (u := ⟨a, hu⟩) (v := ⟨b, hz⟩)
        (hle huz)).trans (reach_induce_of_closed hle hclosed rest hz hv)

private lemma walk_deleteEdge_reach {U : Type*} {T : SimpleGraph U} {r c : U} :
    ∀ {a b : U} (q : T.Walk a b), s(r, c) ∉ q.edges →
      (T.deleteEdges {s(r, c)}).Reachable a b
  | _, _, .nil, _ => Reachable.rfl
  | _, _, .cons (u := a) (v := b) hab tl, hnm => by
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hnm
      have hne : s(a, b) ≠ s(r, c) := Ne.symm hnm.1
      have hadj : (T.deleteEdges {s(r, c)}).Adj a b := by
        simp [deleteEdges_adj, hab, hne]
      exact hadj.reachable.trans (walk_deleteEdge_reach tl hnm.2)

private lemma walk_drop_edge_reach {U : Type*} {T : SimpleGraph U} {r c y : U}
    (hnr : ¬ (T.deleteEdges {s(r, c)}).Reachable r c) :
    ∀ {u : U} (q : T.Walk u y), q.IsPath → s(r, c) ∈ q.edges →
      (T.deleteEdges {s(r, c)}).Reachable u r → (T.deleteEdges {s(r, c)}).Reachable c y
  | _, .nil, _, hm, _ => by simp at hm
  | u, .cons (v := z) huz rest, hqp, hmemq, hur => by
      simp only [Walk.edges_cons, List.mem_cons] at hmemq
      by_cases heq : s(u, z) = s(r, c)
      · have hnd := List.nodup_cons.mp (show (s(u, z) :: rest.edges).Nodup from hqp.edges_nodup)
        have hnr' : s(r, c) ∉ rest.edges := fun hmr ↦ hnd.1 (heq.symm ▸ hmr)
        have hrest' := walk_deleteEdge_reach rest hnr'
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hrest'
        · exact (hnr hur.symm).elim
      · have hadj : (T.deleteEdges {s(r, c)}).Adj u z := by
          simp [deleteEdges_adj, huz, heq]
        have hne' : s(r, c) ≠ s(u, z) := Ne.symm heq
        exact walk_drop_edge_reach hnr rest hqp.of_cons (hmemq.resolve_left hne')
          (hadj.reachable.symm.trans hur)

private lemma exists_pointed_cwExpr_three :
    ∀ (n : ℕ) {W : Type*} [Finite W] {T : SimpleGraph W},
      Nat.card W ≤ n → T.IsTree → ∀ r : W,
        ∃ (e : CwExpr 3) (φ : e.graph ≃g T),
          ∀ x : e.Vertex, (φ x = r → e.label x = 0) ∧ (φ x ≠ r → e.label x = 1)
  | 0, W, _, _, hcard, _, r => by
      have : IsEmpty W := (Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)).resolve_right
        (not_infinite_iff_finite.mpr ‹Finite W›)
      exact isEmptyElim r
  | n + 1, W, _, T, hcard, hT, r => by
      classical
      let _ : Fintype W := Fintype.ofFinite W
      by_cases hsub : Subsingleton W
      · let eqv : Unit ≃ W :=
          ⟨fun _ ↦ r, fun _ ↦ (), fun _ ↦ rfl, fun w ↦ Subsingleton.elim r w⟩
        refine ⟨.vertex 0, ⟨eqv, fun {a b} ↦ ?_⟩, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩⟩
        exact ⟨fun h ↦ T.loopless.irrefl r h, False.elim⟩
      · have hex : ∃ u : W, T.Adj r u := by
          obtain ⟨w, hwr⟩ : ∃ w : W, w ≠ r := by
            by_contra hall; push Not at hall
            exact hsub ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
          obtain ⟨p⟩ := hT.connected.preconnected r w
          cases p with
          | nil => exact (hwr rfl).elim
          | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
        obtain ⟨c, hrc⟩ := hex
        let T' : SimpleGraph W := T.deleteEdges {s(r, c)}
        have hT'_adj {x y : W} : T'.Adj x y ↔ T.Adj x y ∧ s(x, y) ≠ s(r, c) := by
          simp [T', deleteEdges_adj]
        have hT'_le : T' ≤ T := deleteEdges_le {s(r, c)}
        have hnr : ¬ T'.Reachable r c := by
          intro hreach
          obtain ⟨p, hp⟩ := hreach.exists_isPath
          have hnot : s(r, c) ∉ p.edges := fun hm ↦ by
            have he := Walk.edges_subset_edgeSet p hm
            simp [T', edgeSet_deleteEdges] at he
          let pT : T.Walk c r := (p.map (Hom.ofLE hT'_le)).reverse
          have hpT : pT.IsPath :=
            (Walk.IsPath.map (f := Hom.ofLE hT'_le) Function.injective_id hp).reverse
          have hnm : s(r, c) ∉ pT.edges := by
            intro hm
            dsimp [pT] at hm
            rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_map] at hm
            obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
            have : e = s(r, c) := by
              induction e using Sym2.ind with | _ a b => simpa using heq
            exact hnot (this ▸ he)
          exact hT.isAcyclic (Walk.cons hrc pT) ((pT.cons_isCycle_iff hrc).mpr ⟨hpT, hnm⟩)
        let A : Set W := {w | T'.Reachable r w}
        let B : Set W := Aᶜ
        have hrA : r ∈ A := Reachable.rfl
        have hcB : c ∈ B := hnr
        have hcross {x y : W} (hx : x ∈ A) (hy : y ∈ B) :
            T.Adj x y ↔ x = r ∧ y = c := by
          refine ⟨fun hxy ↦ ?_, fun ⟨rfl, rfl⟩ ↦ hrc⟩
          by_cases he : s(x, y) = s(r, c)
          · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
            · exact (hcB hx).elim
          · exact (hy (hx.trans (hT'_adj.mpr ⟨hxy, he⟩).reachable)).elim
        have hA_le : Nat.card A ≤ n := by
          have : Nat.card A < Nat.card W := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
              (b := c) fun ⟨x, hx⟩ ↦ hcB (hx ▸ x.property)
          omega
        have hB_le : Nat.card B ≤ n := by
          have : Nat.card B < Nat.card W := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
              (b := r) fun ⟨x, hx⟩ ↦ x.property (hx ▸ hrA)
          omega
        have hA_closed : ∀ ⦃x y⦄, x ∈ A → T'.Adj x y → y ∈ A :=
          fun _ _ hx hxy ↦ hx.trans hxy.reachable
        have hB_closed : ∀ ⦃x y⦄, x ∈ B → T'.Adj x y → y ∈ B :=
          fun _ _ hx hxy hy ↦ hx (hy.trans hxy.symm.reachable)
        have hB_reach_c : ∀ y ∈ B, T'.Reachable c y := by
          intro y hy
          obtain ⟨p, hp⟩ := (hT.connected.preconnected r y).exists_isPath
          by_cases hmem : s(r, c) ∈ p.edges
          · exact walk_drop_edge_reach hnr p hp hmem Reachable.rfl
          · exact (hy (walk_deleteEdge_reach p hmem)).elim
        have hTA : (T.induce A).IsTree :=
          ⟨{ preconnected := fun x y ↦
               let ⟨px⟩ := x.property; let ⟨py⟩ := y.property
               (reach_induce_of_closed hT'_le hA_closed px hrA x.property).symm.trans
                 (reach_induce_of_closed hT'_le hA_closed py hrA y.property)
             nonempty := ⟨⟨r, hrA⟩⟩ },
           isAcyclic_induce hT.isAcyclic A⟩
        have hTB : (T.induce B).IsTree :=
          ⟨{ preconnected := fun x y ↦
               let ⟨px⟩ := hB_reach_c x.val x.property; let ⟨py⟩ := hB_reach_c y.val y.property
               (reach_induce_of_closed hT'_le hB_closed px hcB x.property).symm.trans
                 (reach_induce_of_closed hT'_le hB_closed py hcB y.property)
             nonempty := ⟨⟨c, hcB⟩⟩ },
           isAcyclic_induce hT.isAcyclic B⟩
        obtain ⟨eA, φA, hlA⟩ := exists_pointed_cwExpr_three n hA_le hTA ⟨r, hrA⟩
        obtain ⟨eB, φB, hlB⟩ := exists_pointed_cwExpr_three n hB_le hTB ⟨c, hcB⟩
        let eB' : CwExpr 3 := .relabel 0 2 (by decide) eB
        let full : CwExpr 3 :=
          .relabel 2 1 (by decide) (.join 0 2 (by decide) (.union eA eB'))
        let toW : eA.Vertex ⊕ eB.Vertex → W
          | .inl x => (φA x).val
          | .inr y => (φB y).val
        let fromW (w : W) : eA.Vertex ⊕ eB.Vertex :=
          if hw : w ∈ A then .inl (φA.symm ⟨w, hw⟩) else .inr (φB.symm ⟨w, hw⟩)
        have hleft : Function.LeftInverse fromW toW := by
          intro z; rcases z with (x | y)
          · simp [toW, fromW, (φA x).property]
          · have hnot : (φB y).val ∉ A := (φB y).property
            simp [toW, fromW, hnot]
        have hright : Function.RightInverse fromW toW := by
          intro w; by_cases hw : w ∈ A <;> simp [toW, fromW, hw]
        have hlB' (y : eB.Vertex) : eB'.label y = if (φB y).val = c then 2 else 1 := by
          simp only [eB', CwExpr.label_relabel]
          by_cases hy : (φB y).val = c
          · rw [(hlB y).1 (Subtype.ext hy)]; simp [hy]
          · rw [(hlB y).2 fun h ↦ hy (congrArg Subtype.val h)]; simp [hy]
        have hlA' (x : eA.Vertex) : eA.label x = if (φA x).val = r then 0 else 1 := by
          by_cases hx : (φA x).val = r
          · rw [(hlA x).1 (Subtype.ext hx)]; simp [hx]
          · rw [(hlA x).2 fun h ↦ hx (congrArg Subtype.val h)]; simp [hx]
        refine ⟨full, ⟨⟨toW, fromW, hleft, hright⟩, fun {a b} ↦ Iff.symm ?_⟩, fun z ↦ ?_⟩
        · rcases a with x | x <;> rcases b with y | y
          · change (eA.graph.Adj x y ∨
                (eA.label x = 0 ∧ eA.label y = 2) ∨ (eA.label x = 2 ∧ eA.label y = 0)) ↔
              T.Adj (φA x).val (φA y).val
            have hx2 : eA.label x ≠ 2 := by rw [hlA']; split_ifs <;> decide
            have hy2 : eA.label y ≠ 2 := by rw [hlA']; split_ifs <;> decide
            simp only [hx2, hy2, and_false, false_and, or_self, or_false]
            exact φA.map_adj_iff.symm
          · change (False ∨
                (eA.label x = 0 ∧ eB'.label y = 2) ∨ (eA.label x = 2 ∧ eB'.label y = 0)) ↔
              T.Adj (φA x).val (φB y).val
            rw [hcross (φA x).property (φB y).property, hlA' x, hlB' y]
            by_cases h1 : (φA x).val = r <;> by_cases h2 : (φB y).val = c <;> simp [h1, h2]
          · change (False ∨
                (eB'.label x = 0 ∧ eA.label y = 2) ∨ (eB'.label x = 2 ∧ eA.label y = 0)) ↔
              T.Adj (φB x).val (φA y).val
            rw [T.adj_comm, hcross (φA y).property (φB x).property, hlA' y, hlB' x]
            by_cases h1 : (φA y).val = r <;> by_cases h2 : (φB x).val = c <;> simp [h1, h2]
          · change (eB.graph.Adj x y ∨
                (eB'.label x = 0 ∧ eB'.label y = 2) ∨ (eB'.label x = 2 ∧ eB'.label y = 0)) ↔
              T.Adj (φB x).val (φB y).val
            have hx0 : eB'.label x ≠ 0 := by rw [hlB']; split_ifs <;> decide
            have hy0 : eB'.label y ≠ 0 := by rw [hlB']; split_ifs <;> decide
            simp only [hx0, hy0, and_false, false_and, or_self, or_false]
            exact φB.map_adj_iff.symm
        · rcases z with x | y
          · change ((φA x).val = r → (if eA.label x = 2 then 1 else eA.label x) = 0) ∧
              ((φA x).val ≠ r → (if eA.label x = 2 then 1 else eA.label x) = 1)
            rw [hlA' x]; by_cases hx : (φA x).val = r <;> simp [hx]
          · change ((φB y).val = r → (if eB'.label y = 2 then 1 else eB'.label y) = 0) ∧
              ((φB y).val ≠ r → (if eB'.label y = 2 then 1 else eB'.label y) = 1)
            have hne_r : (φB y).val ≠ r := fun h ↦ (φB y).property (h ▸ hrA)
            refine ⟨fun h ↦ (hne_r h).elim, fun _ ↦ ?_⟩
            rw [hlB' y]; by_cases hy : (φB y).val = c <;> simp [hy]

/-- Courcelle–Olariu theorem: every finite tree has clique-width at most `3`. -/
theorem IsTree.hasCliqueWidth_three [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.HasCliqueWidth 3 := by
  have hconn := hG.connected
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨e, φ, _⟩ := exists_pointed_cwExpr_three (Nat.card V) le_rfl hG r
  exact ⟨e, ⟨φ⟩⟩

/-- Every finite tree satisfies `G.cliqueWidth ≤ 3`. -/
theorem IsTree.cliqueWidth_le_three [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.cliqueWidth ≤ 3 :=
  cliqueWidth_le_iff.mpr (IsTree.hasCliqueWidth_three hG)

private lemma isAcyclic_hasCliqueWidth_three_aux :
    ∀ (n : ℕ) {W : Type*} [Finite W] {G : SimpleGraph W},
      Nat.card W ≤ n → G.IsAcyclic → G.HasCliqueWidth 3
  | 0, W, _, _, hcard, _ => by
      have : IsEmpty W := (Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)).resolve_right
        (not_infinite_iff_finite.mpr ‹Finite W›)
      exact ⟨.empty, ⟨⟨⟨Empty.elim, isEmptyElim, fun x ↦ Empty.elim x, isEmptyElim⟩,
        fun {a} ↦ Empty.elim a⟩⟩⟩
  | n + 1, W, _, G, hcard, hG => by
      classical
      rcases isEmpty_or_nonempty W with hE | hNE
      · exact ⟨.empty, ⟨⟨⟨Empty.elim, isEmptyElim, fun x ↦ Empty.elim x, isEmptyElim⟩,
          fun {a} ↦ Empty.elim a⟩⟩⟩
      · let _ : Fintype W := Fintype.ofFinite W
        by_cases hconn : G.Preconnected
        · exact IsTree.hasCliqueWidth_three ⟨{ preconnected := hconn, nonempty := hNE }, hG⟩
        · simp only [Preconnected, not_forall] at hconn
          obtain ⟨u, v, hnr⟩ := hconn
          let A : Set W := {w | G.Reachable u w}
          have huA : u ∈ A := Reachable.rfl
          have hA_conn : (G.induce A).Connected := by
            refine { nonempty := ⟨⟨u, huA⟩⟩, preconnected := fun x y ↦ ?_ }
            have hreach (z : A) : (G.induce A).Reachable ⟨u, huA⟩ z := by
              obtain ⟨p⟩ := z.property
              exact reach_induce_of_closed (le_refl G)
                (fun _ _ (ha : _ ∈ A) hac ↦ Reachable.trans ha hac.reachable) p huA z.property
            exact (hreach x).symm.trans (hreach y)
          have hTA : (G.induce A).IsTree := ⟨hA_conn, isAcyclic_induce hG A⟩
          have hB_le : Nat.card ↥Aᶜ ≤ n := by
            have : Nat.card ↥Aᶜ < Nat.card W := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
                (b := u) fun ⟨x, hx⟩ ↦ x.property (hx ▸ huA)
            omega
          have hB : (G.induce Aᶜ).HasCliqueWidth 3 :=
            isAcyclic_hasCliqueWidth_three_aux n hB_le (isAcyclic_induce hG Aᶜ)
          have hsum : (G.induce A ⊕g G.induce Aᶜ).HasCliqueWidth 3 :=
            (IsTree.hasCliqueWidth_three hTA).sum hB
          let iso : G.induce A ⊕g G.induce Aᶜ ≃g G :=
            ⟨{ toFun := Sum.elim Subtype.val Subtype.val
               invFun := fun w ↦ if hw : w ∈ A then .inl ⟨w, hw⟩ else .inr ⟨w, hw⟩
               left_inv := fun s ↦ by
                 rcases s with x | y
                 · simp [x.property]
                 · have h' : y.val ∉ A := y.property; simp [h']
               right_inv := fun w ↦ by by_cases hw : w ∈ A <;> simp [hw] },
             fun {a b} ↦ by
               rcases a with x | x <;> rcases b with y | y
               · exact Iff.rfl
               · exact ⟨fun h ↦ (y.property (Reachable.trans x.property (Adj.reachable h))).elim,
                   fun h ↦ by simp at h⟩
               · exact ⟨fun h ↦ (x.property (Reachable.trans y.property
                   (Adj.reachable h.symm))).elim,
                   fun h ↦ by simp at h⟩
               · exact Iff.rfl⟩
          exact (iso.hasCliqueWidth_iff 3).mp hsum

/-- Every finite acyclic graph (forest) has clique-width at most `3`. -/
theorem IsAcyclic.hasCliqueWidth_three [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.HasCliqueWidth 3 :=
  isAcyclic_hasCliqueWidth_three_aux (Nat.card V) le_rfl hG

/-- Every finite acyclic graph (forest) satisfies `G.cliqueWidth ≤ 3`. -/
theorem IsAcyclic.cliqueWidth_le_three [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.cliqueWidth ≤ 3 :=
  cliqueWidth_le_iff.mpr (IsAcyclic.hasCliqueWidth_three hG)

/-- Every feedback vertex set `D` of a finite graph `G` yields
`G.HasCliqueWidth (3 * 2 ^ D.ncard)`. -/
theorem IsFeedbackVertexSet.hasCliqueWidth [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsFeedbackVertexSet D) : G.HasCliqueWidth (3 * 2 ^ D.ncard) :=
  HasCliqueWidth.of_induce_compl (Set.toFinite D) (by decide)
    (IsAcyclic.hasCliqueWidth_three hD)

/-- Every feedback vertex set `D` of a finite graph `G` yields
`G.cliqueWidth ≤ 3 * 2 ^ D.ncard`. -/
theorem IsFeedbackVertexSet.cliqueWidth_le [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsFeedbackVertexSet D) : G.cliqueWidth ≤ 3 * 2 ^ D.ncard :=
  cliqueWidth_le_iff.mpr (IsFeedbackVertexSet.hasCliqueWidth hD)

/-- Every finite simple graph `G` satisfies
`G.cliqueWidth ≤ 3 * 2 ^ G.feedbackVertexNum.toNat`. -/
theorem cliqueWidth_le_of_feedbackVertexNum [Finite V] (G : SimpleGraph V) :
    G.cliqueWidth ≤ 3 * 2 ^ G.feedbackVertexNum.toNat := by
  obtain ⟨D, hcard, hD⟩ := G.feedbackVertexNum_exists
  have hncard : D.ncard = G.feedbackVertexNum.toNat := by
    rw [← hcard, ← (Set.toFinite D).cast_ncard_eq, ENat.toNat_natCast]
  rw [← hncard]
  exact IsFeedbackVertexSet.cliqueWidth_le hD

end TreesAndForests

end PaperLib.SimpleGraph
