module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tail-Triangle Graphs and Odd-Cycle Stirling Expansions

This module defines the tail-triangle graph $Q_n$ (`SimpleGraph.tailTriangleGraph n`), obtained
from the path graph $P_n$ on `Fin n` by adding the chord $\{0, 2\}$ (so $Q_3 \simeq_g C_3$, and
deleting `Fin.last m` from $Q_{m+1}$ for $m \ge 3$ leaves $Q_m$), establishes the Pascal
expansion, path-decomposition, odd-cycle expansion, and cycle-difference expansion for graphical
Stirling, Bell, and $2$-Bell numbers, and proves strict monotonicity of the average color count
$\mathcal{A}(Q_n \oplus_g p K_1)$ in $n \ge 3$.

## Main declarations

* `SimpleGraph.tailTriangleGraph`: the tail-triangle graph $Q_n$ on `Fin n`.
* `SimpleGraph.tailTriangleGraph_eq_pathGraph_sup_edge`: for $n \ge 3$,
  $Q_n = P_n \sqcup \mathrm{edge}\,0\,2$.
* `SimpleGraph.Iso.tailTriangleGraphThree`: isomorphism $Q_3 \simeq_g C_3$.
* `SimpleGraph.Iso.tailTriangleGraphInduceComplLast`: isomorphism
  $Q_{m+1}[\{\mathrm{last}\,m\}^c] \simeq_g Q_m$ for $m \ge 3$.
* `SimpleGraph.colorPartitionCount_tailTriangleGraph_sum_bot`: Pascal expansion
  $S(Q_n \oplus_g p K_1, k) = \sum_{i=0}^{x} \binom{x}{i}\,S(Q_{n+i} \oplus_g (p - x) K_1, k)$
  for $n \ge 3$ and $x \le p$.
* `SimpleGraph.colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add`:
  $S(P_n \oplus_g H, k) = S(Q_n \oplus_g H, k) + S(P_{n - 1} \oplus_g H, k)$ for $n \ge 3$.
* `SimpleGraph.colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph`:
  $S(C_n \oplus_g H, k) = \sum_{i=0}^{(n - 3) / 2} S(Q_{2i + 3} \oplus_g H, k)$ for odd $n \ge 3$.
* `SimpleGraph.tailTriangleDiffCoeff`, `SimpleGraph.one_le_tailTriangleDiffCoeff`,
  `SimpleGraph.colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph`,
  `SimpleGraph.graphicalBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph`,
  `SimpleGraph.graphicalTwoBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph`:
  difference expansion comparing $C_3 \oplus_g (n - 3) K_1$ with $C_x \oplus_g (n - x) K_1$
  for odd $5 \le x \le n$.
* `SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_le`,
  `SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt`: monotonicity of
  $n \mapsto \mathcal{A}(Q_n \oplus_g p K_1)$ for $n \ge 3$.

## Source correspondence

* `prop:sg_gb_tail_triangle_and_cycles`:
  `SimpleGraph.colorPartitionCount_tailTriangleGraph_sum_bot`,
  `SimpleGraph.colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add`,
  `SimpleGraph.colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph`,
  `SimpleGraph.tailTriangleDiffCoeff`, `SimpleGraph.one_le_tailTriangleDiffCoeff`,
  `SimpleGraph.colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph`,
  `SimpleGraph.graphicalBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph`,
  `SimpleGraph.graphicalTwoBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section TailTriangleDef

/-- The tail-triangle graph $Q_n$ on `Fin n`, obtained from `pathGraph n` by adding the chord
between vertices `0` and `2`. -/
def tailTriangleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (pathGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)
  symm.symm _ _ h := by
    rcases h with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
  loopless.irrefl _ h := by
    rcases h with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (pathGraph n).loopless.irrefl _ h
    · omega
    · omega

/-- Decidable adjacency instance for `SimpleGraph.tailTriangleGraph`. -/
instance instDecidableRelTailTriangleGraph (n : ℕ) :
    DecidableRel (tailTriangleGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((pathGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)))

/-- Definitional expansion of `SimpleGraph.tailTriangleGraph`. -/
theorem tailTriangleGraph_def (n : ℕ) :
    tailTriangleGraph n =
      { Adj := fun u v ↦
          (pathGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)
        symm.symm := fun _ _ h ↦ h.elim (fun hadj ↦ Or.inl hadj.symm)
          (fun h' ↦ h'.elim (fun ⟨hu, hv⟩ ↦ Or.inr (Or.inr ⟨hv, hu⟩))
            (fun ⟨hu, hv⟩ ↦ Or.inr (Or.inl ⟨hv, hu⟩)))
        loopless.irrefl := fun _ h ↦ h.elim (fun hadj ↦ (pathGraph n).loopless.irrefl _ hadj)
          (fun h' ↦ h'.elim (fun ⟨h0, h2⟩ ↦ absurd (h0.symm.trans h2) (by decide))
            (fun ⟨h2, h0⟩ ↦ absurd (h2.symm.trans h0) (by decide))) } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.tailTriangleGraph`. -/
@[simp, grind =]
theorem tailTriangleGraph_adj {n : ℕ} {u v : Fin n} :
    (tailTriangleGraph n).Adj u v ↔
      (pathGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) :=
  Iff.rfl

/-- For `3 ≤ n`, `tailTriangleGraph n` equals `pathGraph n` with the edge `0-2` adjoined. -/
theorem tailTriangleGraph_eq_pathGraph_sup_edge {n : ℕ} (hn : 3 ≤ n) :
    tailTriangleGraph n = pathGraph n ⊔ edge ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  ext u v
  simp only [tailTriangleGraph_adj, sup_adj, edge_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro (hadj | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl hadj
    · exact Or.inr ⟨Or.inl ⟨hu, hv⟩, fun h ↦ by omega⟩
    · exact Or.inr ⟨Or.inr ⟨hu, hv⟩, fun h ↦ by omega⟩
  · rintro (hadj | ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, _⟩)
    · exact Or.inl hadj
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inr (Or.inr ⟨hu, hv⟩)

/-- Canonical isomorphism `tailTriangleGraph 3 ≃g cycleGraph 3`. -/
def Iso.tailTriangleGraphThree : tailTriangleGraph 3 ≃g cycleGraph 3 where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

@[simp]
theorem Iso.tailTriangleGraphThree_apply (u : Fin 3) :
    Iso.tailTriangleGraphThree u = u := rfl

@[simp]
theorem Iso.tailTriangleGraphThree_symm_apply (u : Fin 3) :
    Iso.tailTriangleGraphThree.symm u = u := rfl

/-- Deleting `Fin.last m` from `tailTriangleGraph (m + 1)` leaves `tailTriangleGraph m`
when `3 ≤ m`. -/
def Iso.tailTriangleGraphInduceComplLast {m : ℕ} (hm : 3 ≤ m) :
    (tailTriangleGraph (m + 1)).induce ({Fin.last m}ᶜ : Set (Fin (m + 1))) ≃g
      tailTriangleGraph m where
  toFun x := ⟨x.val.val, by
    have hxlt : x.val.val < m + 1 := x.val.isLt
    have hxne : x.val.val ≠ m := fun h ↦ x.property (Fin.ext (h.trans (Fin.val_last m).symm))
    omega⟩
  invFun y := ⟨y.castSucc, (Fin.castSucc_lt_last y).ne⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' {x y} := by
    have h1 := tailTriangleGraph_eq_pathGraph_sup_edge (by omega : 3 ≤ m + 1)
    have h2 := tailTriangleGraph_eq_pathGraph_sup_edge hm
    simp only [h1, h2, induce_adj, sup_adj, pathGraph_adj, edge_adj, ne_eq, Fin.ext_iff]
    rfl

@[simp]
theorem Iso.tailTriangleGraphInduceComplLast_apply_val {m : ℕ} (hm : 3 ≤ m)
    (x : ({Fin.last m}ᶜ : Set (Fin (m + 1)))) :
    (Iso.tailTriangleGraphInduceComplLast hm x).val = x.val.val := rfl

@[simp]
theorem Iso.tailTriangleGraphInduceComplLast_symm_apply_coe {m : ℕ} (hm : 3 ≤ m) (y : Fin m) :
    ((Iso.tailTriangleGraphInduceComplLast hm).symm y).val = y.castSucc := rfl

end TailTriangleDef

section SumRecurrence

variable {V W : Type*}

private def isoSumCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (G₁ ⊕g H₁) ≃g (G₂ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

private def isoSumSupEdgeLeft (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    ((G ⊕g H) ⊔ edge (.inl u) (.inl v)) ≃g (G ⊔ edge u v) ⊕g H where
  toEquiv := Equiv.refl (V ⊕ W)
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · simp [edge_adj]
    · simp [edge_adj]
    · simp [edge_adj]
    · simp [edge_adj]

private def isoMergeBotLast (G : SimpleGraph V) (v₀ : V) (q : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).mergeVertices (Sum.inl v₀) (Sum.inr (Fin.last q)) ≃g
      G ⊕g (⊥ : SimpleGraph (Fin q)) where
  toFun := fun
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j.val, by
        have hlt : j.val < q + 1 := j.isLt
        have hne : j ≠ Fin.last q := fun h ↦ hj (congrArg Sum.inr h)
        have hv : j.val ≠ q := fun h ↦ hne (Fin.ext (h.trans (Fin.val_last q).symm))
        omega⟩
  invFun := fun
    | Sum.inl a => ⟨Sum.inl a, Sum.inl_ne_inr⟩
    | Sum.inr j => ⟨Sum.inr j.castSucc, fun h ↦ (Fin.castSucc_lt_last j).ne (Sum.inr.inj h)⟩
  left_inv := by
    rintro ⟨a | j, hj⟩
    · rfl
    · apply Subtype.ext; apply congrArg Sum.inr; ext; rfl
  right_inv := by
    rintro (a | j)
    · rfl
    · apply congrArg Sum.inr; ext; rfl
  map_rel_iff' {x y} := by
    have hne : (Sum.inl v₀ : V ⊕ Fin (q + 1)) ≠ Sum.inr (Fin.last q) := Sum.inl_ne_inr
    rcases x with ⟨a | i, ha⟩ <;> rcases y with ⟨b | j, hb⟩
    · by_cases hav : a = v₀ <;> by_cases hbv : b = v₀
      · subst hav hbv
        simp
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hav),
          mergeVertices_adj_left hne (fun h ↦ hbv (Sum.inl.inj h))]
        simp
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbv),
          mergeVertices_adj_right hne (fun h ↦ hav (Sum.inl.inj h))]
        simp
      · rw [mergeVertices_adj_of_ne (fun h ↦ hav (Sum.inl.inj h))
            (fun h ↦ hbv (Sum.inl.inj h))]
        simp
    · by_cases hav : a = v₀
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hav),
          mergeVertices_adj_left hne Sum.inr_ne_inl]
        simp
      · rw [mergeVertices_adj_of_ne (fun h ↦ hav (Sum.inl.inj h)) Sum.inr_ne_inl]
        simp
    · by_cases hbv : b = v₀
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbv),
          mergeVertices_adj_right hne Sum.inr_ne_inl]
        simp
      · rw [mergeVertices_adj_of_ne Sum.inr_ne_inl (fun h ↦ hbv (Sum.inl.inj h))]
        simp
    · rw [mergeVertices_adj_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp

private def isoTailTriangleAttachLast {m : ℕ} (hm : 3 ≤ m) (q : ℕ) :
    ((tailTriangleGraph m ⊕g (⊥ : SimpleGraph (Fin (q + 1)))) ⊔
        edge (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr (Fin.last q))) ≃g
      tailTriangleGraph (m + 1) ⊕g (⊥ : SimpleGraph (Fin q)) where
  toFun := fun
    | Sum.inl a => Sum.inl a.castSucc
    | Sum.inr j => if h : j = Fin.last q then Sum.inl (Fin.last m) else
        Sum.inr ⟨j.val, by
          have hj : j.val < q + 1 := j.isLt
          have hne : j.val ≠ q := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last q).symm))
          omega⟩
  invFun := fun
    | Sum.inl b => if h : b = Fin.last m then Sum.inr (Fin.last q) else
        Sum.inl ⟨b.val, by
          have hb : b.val < m + 1 := b.isLt
          have hne : b.val ≠ m := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last m).symm))
          omega⟩
    | Sum.inr k => Sum.inr k.castSucc
  left_inv := by
    rintro (a | j)
    · have hne : a.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last a).ne
      simp only [hne, ↓reduceDIte]
      apply congrArg Sum.inl
      ext
      rfl
    · by_cases hj : j = Fin.last q
      · subst hj; simp
      · simp only [hj, ↓reduceDIte]
        apply congrArg Sum.inr
        ext
        rfl
  right_inv := by
    rintro (b | k)
    · by_cases hb : b = Fin.last m
      · subst hb; simp
      · simp only [hb, ↓reduceDIte]
        apply congrArg Sum.inl
        ext
        rfl
    · have hne : k.castSucc ≠ Fin.last q := (Fin.castSucc_lt_last k).ne
      simp only [hne, ↓reduceDIte]
      apply congrArg Sum.inr
      ext
      rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    rcases x with a | i <;> rcases y with b | j
    · simp only [sum_adj_inl, tailTriangleGraph_adj, pathGraph_adj, Fin.val_castSucc, sup_adj,
        edge_adj, ne_eq, Sum.inl.injEq, Sum.inl_ne_inr, and_false, false_and, or_false]
    · by_cases hj : j = Fin.last q
      · subst hj
        have ha : a.val < m := a.isLt
        simp [tailTriangleGraph_adj, pathGraph_adj, edge_adj, Fin.ext_iff]
        omega
      · simp [hj, edge_adj]
    · by_cases hi : i = Fin.last q
      · subst hi
        have hb : b.val < m := b.isLt
        simp [tailTriangleGraph_adj, pathGraph_adj, edge_adj, Fin.ext_iff]
        omega
      · simp [hi, edge_adj]
    · by_cases hi : i = Fin.last q <;> by_cases hj : j = Fin.last q
      · subst hi hj
        simp
      · simp [hi, hj, edge_adj]
      · simp [hi, hj, edge_adj]
      · simp [hi, hj, edge_adj]

private lemma colorPartitionCount_tailTriangleGraph_sum_bot_step {m : ℕ} (hm : 3 ≤ m)
    (q k : ℕ) :
    (tailTriangleGraph m ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).colorPartitionCount k =
      (tailTriangleGraph (m + 1) ⊕g (⊥ : SimpleGraph (Fin q))).colorPartitionCount k +
        (tailTriangleGraph m ⊕g (⊥ : SimpleGraph (Fin q))).colorPartitionCount k := by
  let v₀ : Fin m := ⟨m - 1, by omega⟩
  have hne : (Sum.inl v₀ : Fin m ⊕ Fin (q + 1)) ≠ Sum.inr (Fin.last q) := Sum.inl_ne_inr
  have hnadj : ¬ (tailTriangleGraph m ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).Adj
      (Sum.inl v₀) (Sum.inr (Fin.last q)) := by simp
  have hrec := colorPartitionCount_eq_sup_edge_add_mergeVertices
    (tailTriangleGraph m ⊕g (⊥ : SimpleGraph (Fin (q + 1)))) hne hnadj k
  rwa [(isoTailTriangleAttachLast hm q).colorPartitionCount_eq,
    (isoMergeBotLast (tailTriangleGraph m) v₀ q).colorPartitionCount_eq] at hrec

private lemma colorPartitionCount_tailTriangleGraph_sum_bot_fin :
    ∀ x n p k : ℕ, 3 ≤ n → x ≤ p →
      (tailTriangleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).colorPartitionCount k =
        ∑ i ∈ Finset.range (x + 1), x.choose i *
          (tailTriangleGraph (n + i) ⊕g (⊥ : SimpleGraph (Fin (p - x)))).colorPartitionCount k := by
  intro x
  induction x with
  | zero =>
    intro n p k _ _
    simp
  | succ x ih =>
    intro n p k hn hx
    have hxp : x ≤ p := by omega
    have hih := ih n p k hn hxp
    have hpx : p - x = (p - (x + 1)) + 1 := by omega
    have hstep : ∀ i ∈ Finset.range (x + 1),
        (tailTriangleGraph (n + i) ⊕g (⊥ : SimpleGraph (Fin (p - x)))).colorPartitionCount k =
          (tailTriangleGraph (n + i + 1) ⊕g
              (⊥ : SimpleGraph (Fin (p - (x + 1))))).colorPartitionCount k +
            (tailTriangleGraph (n + i) ⊕g
              (⊥ : SimpleGraph (Fin (p - (x + 1))))).colorPartitionCount k :=
      fun i _ ↦ by
        rw [hpx]
        exact colorPartitionCount_tailTriangleGraph_sum_bot_step (by omega : 3 ≤ n + i)
          (p - (x + 1)) k
    rw [hih]
    let f : ℕ → ℕ := fun i ↦
      (tailTriangleGraph (n + i) ⊕g (⊥ : SimpleGraph (Fin (p - (x + 1))))).colorPartitionCount k
    have hrewrite :
        ∑ i ∈ Finset.range (x + 1),
            x.choose i *
              (tailTriangleGraph (n + i) ⊕g (⊥ : SimpleGraph (Fin (p - x)))).colorPartitionCount k =
          ∑ i ∈ Finset.range (x + 1), x.choose i * f (i + 1) +
            ∑ i ∈ Finset.range (x + 1), x.choose i * f i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hstep i hi, mul_add]
      rfl
    rw [hrewrite, Finset.sum_range_succ' (fun i ↦ x.choose i * f i),
      Finset.sum_range_succ (fun i ↦ x.choose i * f (i + 1)),
      Finset.sum_range_succ' (fun i ↦ (x + 1).choose i * f i),
      Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.choose_succ_succ]
    have hmid :
        ∑ i ∈ Finset.range x, x.choose i * f (i + 1) +
          ∑ i ∈ Finset.range x, x.choose (i + 1) * f (i + 1) =
        ∑ i ∈ Finset.range x, (x.choose i + x.choose (i + 1)) * f (i + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hmid]

/-- Pascal expansion for the graphical Stirling numbers of $Q_n \oplus_g p K_1$: for `3 ≤ n` and
`x ≤ Nat.card W`,
$S(Q_n \oplus_g p K_1, k) = \sum_{i=0}^{x} \binom{x}{i}\,S(Q_{n + i} \oplus_g (p - x) K_1, k)$. -/
theorem colorPartitionCount_tailTriangleGraph_sum_bot [Finite W] {n x : ℕ}
    (hn : 3 ≤ n) (hx : x ≤ Nat.card W) (k : ℕ) :
    (tailTriangleGraph n ⊕g (⊥ : SimpleGraph W)).colorPartitionCount k =
      ∑ i ∈ Finset.range (x + 1),
        x.choose i *
          (tailTriangleGraph (n + i) ⊕g
            (⊥ : SimpleGraph (Fin (Nat.card W - x)))).colorPartitionCount k := by
  classical
  have : Fintype W := Fintype.ofFinite W
  refine Trunc.induction_on (Fintype.truncEquivFin W) fun eW ↦ ?_
  have he : tailTriangleGraph n ⊕g (⊥ : SimpleGraph W) ≃g
      tailTriangleGraph n ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W))) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin n)) eW
      map_rel_iff' := by
        rintro (a | i) <;> rintro (b | j) <;> simp }
  rw [he.colorPartitionCount_eq, Nat.card_eq_fintype_card (α := W)]
  exact colorPartitionCount_tailTriangleGraph_sum_bot_fin x n (Fintype.card W) k hn
    (by rwa [← Nat.card_eq_fintype_card (α := W)])

private lemma graphicalBell_eq_sum_range_of_card_le {U : Type*} [Finite U] (G : SimpleGraph U)
    {N : ℕ} (hN : Nat.card U ≤ N) :
    G.graphicalBell = ∑ k ∈ Finset.range (N + 1), G.colorPartitionCount k := by
  rw [graphicalBell_eq_sum_colorPartitionCount]
  have hsplit : N + 1 = (Nat.card U + 1) + (N - Nat.card U) := by omega
  have hzero : ∑ k ∈ Finset.range (N - Nat.card U),
      G.colorPartitionCount (Nat.card U + 1 + k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ colorPartitionCount_eq_zero_of_lt (by omega)
  conv_rhs => rw [hsplit, Finset.sum_range_add, hzero, add_zero]

private lemma graphicalTwoBell_eq_sum_range_of_card_le {U : Type*} [Finite U] (G : SimpleGraph U)
    {N : ℕ} (hN : Nat.card U ≤ N) :
    G.graphicalTwoBell = ∑ k ∈ Finset.range (N + 1), k * G.colorPartitionCount k := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount]
  have hsplit : N + 1 = (Nat.card U + 1) + (N - Nat.card U) := by omega
  have hzero : ∑ k ∈ Finset.range (N - Nat.card U),
      (Nat.card U + 1 + k) * G.colorPartitionCount (Nat.card U + 1 + k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [colorPartitionCount_eq_zero_of_lt (by omega), mul_zero]
  conv_rhs => rw [hsplit, Finset.sum_range_add, hzero, add_zero]

/-- Pascal expansion for the graphical Bell number of $Q_n \oplus_g p K_1$. -/
theorem graphicalBell_tailTriangleGraph_sum_bot [Finite W] {n x : ℕ}
    (hn : 3 ≤ n) (hx : x ≤ Nat.card W) :
    (tailTriangleGraph n ⊕g (⊥ : SimpleGraph W)).graphicalBell =
      ∑ i ∈ Finset.range (x + 1),
        x.choose i *
          (tailTriangleGraph (n + i) ⊕g
            (⊥ : SimpleGraph (Fin (Nat.card W - x)))).graphicalBell := by
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_fin])]
  simp_rw [colorPartitionCount_tailTriangleGraph_sum_bot hn hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W) (by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
      omega),
    Finset.mul_sum]

/-- Pascal expansion for the graphical $2$-Bell number of $Q_n \oplus_g p K_1$. -/
theorem graphicalTwoBell_tailTriangleGraph_sum_bot [Finite W] {n x : ℕ}
    (hn : 3 ≤ n) (hx : x ≤ Nat.card W) :
    (tailTriangleGraph n ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
      ∑ i ∈ Finset.range (x + 1),
        x.choose i *
          (tailTriangleGraph (n + i) ⊕g
            (⊥ : SimpleGraph (Fin (Nat.card W - x)))).graphicalTwoBell := by
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_fin])]
  simp_rw [colorPartitionCount_tailTriangleGraph_sum_bot hn hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W) (by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
      omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Identifying `0` and `2` in `pathGraph n` (`3 ≤ n`) yields a graph isomorphic to
`pathGraph (n - 1)`. -/
def Iso.mergeVerticesPathGraphZeroTwo {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).mergeVertices ⟨0, by omega⟩ ⟨2, by omega⟩ ≃g pathGraph (n - 1) where
  toFun x :=
    if x.val.val = 0 then ⟨1, by omega⟩
    else if x.val.val = 1 then ⟨0, by omega⟩
    else ⟨x.val.val - 1, by
      have hxlt : x.val.val < n := x.val.isLt
      have hx2 : x.val.val ≠ 2 := fun h ↦ x.property (Fin.ext h)
      omega⟩
  invFun i :=
    if h0 : i.val = 0 then ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    else if h1 : i.val = 1 then ⟨⟨0, by omega⟩, by simp [Fin.ext_iff]⟩
    else ⟨⟨i.val + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, hne⟩
    have hk2 : k ≠ 2 := fun h ↦ hne (Fin.ext h)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · have hge3 : 3 ≤ k := by omega
        apply Subtype.ext
        apply Fin.ext
        simp [hk0, hk1, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega]
        omega
  right_inv i := by
    rcases i with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · have hge2 : 2 ≤ k := by omega
        apply Fin.ext
        simp [hk0, hk1]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hmk : ∀ {k l : ℕ} (hk : k < n) (hl : l < n),
        (pathGraph n).Adj ⟨k, hk⟩ ⟨l, hl⟩ ↔ k + 1 = l ∨ l + 1 = k := fun _ _ ↦ pathGraph_adj
    rcases x with ⟨⟨a, ha⟩, hna⟩
    rcases y with ⟨⟨b, hb⟩, hnb⟩
    have ha2 : a ≠ 2 := fun h ↦ hna (Fin.ext h)
    have hb2 : b ≠ 2 := fun h ↦ hnb (Fin.ext h)
    have hval : ∀ {k : ℕ} (hk : k < n) (hk2 : k ≠ 2),
        (if k = 0 then (⟨1, by omega⟩ : Fin (n - 1))
         else if k = 1 then ⟨0, by omega⟩
         else ⟨k - 1, by omega⟩).val =
          if k = 0 then 1 else if k = 1 then 0 else k - 1 := fun {k} hk hk2 ↦ by
      split_ifs <;> rfl
    rw [pathGraph_adj, hval ha ha2, hval hb hb2]
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · subst ha0 hb0
      have heq : (⟨⟨0, ha⟩, hna⟩ : {z : Fin n // z ≠ ⟨2, by omega⟩}) = ⟨⟨0, hb⟩, hnb⟩ :=
        Subtype.ext (Fin.ext rfl)
      rw [heq]
      simp
    · rw [show (⟨⟨a, ha⟩, hna⟩ : {z : Fin n // z ≠ ⟨2, by omega⟩}) = ⟨⟨0, by omega⟩, h02⟩ from
          Subtype.ext (Fin.ext ha0),
        mergeVertices_adj_left h02 (fun h ↦ hb0 (congrArg Fin.val h))]
      change _ ↔ (pathGraph n).Adj ⟨0, by omega⟩ ⟨b, hb⟩ ∨ (pathGraph n).Adj ⟨2, by omega⟩ ⟨b, hb⟩
      rw [hmk, hmk]
      by_cases hb1 : b = 1 <;> simp [ha0, hb0, hb1]
      omega
    · rw [show (⟨⟨b, hb⟩, hnb⟩ : {z : Fin n // z ≠ ⟨2, by omega⟩}) = ⟨⟨0, by omega⟩, h02⟩ from
          Subtype.ext (Fin.ext hb0),
        mergeVertices_adj_right h02 (fun h ↦ ha0 (congrArg Fin.val h))]
      change _ ↔ (pathGraph n).Adj ⟨a, ha⟩ ⟨0, by omega⟩ ∨ (pathGraph n).Adj ⟨a, ha⟩ ⟨2, by omega⟩
      rw [hmk, hmk]
      by_cases ha1 : a = 1 <;> simp [ha0, hb0, ha1]
      omega
    · rw [mergeVertices_adj_of_ne (fun h ↦ ha0 (congrArg Fin.val h))
          (fun h ↦ hb0 (congrArg Fin.val h))]
      change _ ↔ (pathGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩
      rw [hmk]
      by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1 <;> simp [ha0, hb0, ha1, hb1] <;> omega

/-- Path deletion-contraction identity: for `3 ≤ n` and any finite graph `H`,
$S(P_n \oplus_g H, k) = S(Q_n \oplus_g H, k) + S(P_{n - 1} \oplus_g H, k)$. -/
theorem colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add [Finite W] {n : ℕ}
    (hn : 3 ≤ n) (H : SimpleGraph W) (k : ℕ) :
    (pathGraph n ⊕g H).colorPartitionCount k =
      (tailTriangleGraph n ⊕g H).colorPartitionCount k +
        (pathGraph (n - 1) ⊕g H).colorPartitionCount k := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have hne : (Sum.inl u₀ : Fin n ⊕ W) ≠ Sum.inl v₂ := by simp [u₀, v₂, Fin.ext_iff]
  have hnadj : ¬ (pathGraph n ⊕g H).Adj (Sum.inl u₀) (Sum.inl v₂) := by
    simp [pathGraph_adj, u₀, v₂]
  have hrec := colorPartitionCount_eq_sup_edge_add_mergeVertices (pathGraph n ⊕g H) hne hnadj k
  have hsup : ((pathGraph n ⊕g H) ⊔ edge (.inl u₀) (.inl v₂)) ≃g tailTriangleGraph n ⊕g H := by
    have h1 := isoSumSupEdgeLeft (pathGraph n) H u₀ v₂
    rwa [← tailTriangleGraph_eq_pathGraph_sup_edge hn] at h1
  have hmerge : (pathGraph n ⊕g H).mergeVertices (.inl u₀) (.inl v₂) ≃g pathGraph (n - 1) ⊕g H :=
    (Iso.sumMergeVerticesLeft (pathGraph n) H u₀ v₂).trans
      (isoSumCongr (Iso.mergeVerticesPathGraphZeroTwo hn) Iso.refl)
  rwa [hsup.colorPartitionCount_eq, hmerge.colorPartitionCount_eq] at hrec

/-- Graphical Bell version of the path-tail-triangle decomposition ($3 \le n$). -/
theorem graphicalBell_pathGraph_sum_eq_tailTriangleGraph_add [Finite W] {n : ℕ}
    (hn : 3 ≤ n) (H : SimpleGraph W) :
    (pathGraph n ⊕g H).graphicalBell =
      (tailTriangleGraph n ⊕g H).graphicalBell + (pathGraph (n - 1) ⊕g H).graphicalBell := by
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]),
    graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]),
    graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]; omega),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add hn H k

/-- Graphical $2$-Bell version of the path-tail-triangle decomposition ($3 \le n$). -/
theorem graphicalTwoBell_pathGraph_sum_eq_tailTriangleGraph_add [Finite W] {n : ℕ}
    (hn : 3 ≤ n) (H : SimpleGraph W) :
    (pathGraph n ⊕g H).graphicalTwoBell =
      (tailTriangleGraph n ⊕g H).graphicalTwoBell + (pathGraph (n - 1) ⊕g H).graphicalTwoBell := by
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]),
    graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]),
    graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]; omega),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add hn H k, mul_add]

private lemma colorPartitionCount_cycleGraph_odd_step [Finite W] (m : ℕ) (H : SimpleGraph W)
    (k : ℕ) :
    (cycleGraph (2 * m + 5) ⊕g H).colorPartitionCount k =
      (tailTriangleGraph (2 * m + 5) ⊕g H).colorPartitionCount k +
        (cycleGraph (2 * m + 3) ⊕g H).colorPartitionCount k := by
  have h1 := colorPartitionCount_cycleGraph_add_four_sum (2 * m + 1) H k
  have h2 := colorPartitionCount_cycleGraph_add_four_sum (2 * m) H k
  have h3 := colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add
    (n := 2 * m + 5) (by omega) H k
  rw [show 2 * m + 1 + 4 = 2 * m + 5 by omega, show 2 * m + 1 + 3 = 2 * m + 4 by omega] at h1
  rw [show 2 * m + 5 - 1 = 2 * m + 4 by omega] at h3
  omega

/-- Odd-cycle tail-triangle expansion: for `3 ≤ n` with `Odd n` and any finite graph `H`,
$S(C_n \oplus_g H, k) = \sum_{i=0}^{(n - 3) / 2} S(Q_{2i + 3} \oplus_g H, k)$. -/
theorem colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph [Finite W] {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (H : SimpleGraph W) (k : ℕ) :
    (cycleGraph n ⊕g H).colorPartitionCount k =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tailTriangleGraph (2 * i + 3) ⊕g H).colorPartitionCount k := by
  obtain ⟨r, rfl⟩ := hodd
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  subst hm
  have hnorm : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hnorm, show (2 * m + 3 - 3) / 2 = m by omega]
  clear hn hnorm
  induction m with
  | zero =>
    have he : cycleGraph 3 ⊕g H ≃g tailTriangleGraph 3 ⊕g H :=
      isoSumCongr Iso.tailTriangleGraphThree.symm Iso.refl
    simp [he.colorPartitionCount_eq]
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega,
      colorPartitionCount_cycleGraph_odd_step m H k, ih,
      Finset.sum_range_succ (fun i ↦ (tailTriangleGraph (2 * i + 3) ⊕g H).colorPartitionCount k)
        (m + 1)]
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega]
    ring

/-- Graphical Bell version of the odd-cycle tail-triangle expansion (`3 ≤ n`, `Odd n`). -/
theorem graphicalBell_cycleGraph_sum_eq_sum_tailTriangleGraph [Finite W] {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (H : SimpleGraph W) :
    (cycleGraph n ⊕g H).graphicalBell =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tailTriangleGraph (2 * i + 3) ⊕g H).graphicalBell := by
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_fin])]
  simp_rw [colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph hn hodd H]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : 2 * i + 3 ≤ n := by
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    omega
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_fin]; omega)]

/-- Graphical $2$-Bell version of the odd-cycle tail-triangle expansion (`3 ≤ n`, `Odd n`). -/
theorem graphicalTwoBell_cycleGraph_sum_eq_sum_tailTriangleGraph [Finite W] {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (H : SimpleGraph W) :
    (cycleGraph n ⊕g H).graphicalTwoBell =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tailTriangleGraph (2 * i + 3) ⊕g H).graphicalTwoBell := by
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_fin])]
  simp_rw [colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph hn hodd H, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : 2 * i + 3 ≤ n := by
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    omega
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_fin]; omega)]

/-- Coefficient $\alpha_i$ in the comparison expansion between $C_3 \oplus_g (n - 3) K_1$ and
$C_x \oplus_g (n - x) K_1$: $\binom{x - 3}{i + 1}$ when `Even i` and
$\binom{x - 3}{i + 1} - 1$ when `Odd i`. -/
def tailTriangleDiffCoeff (x i : ℕ) : ℕ :=
  if Even i then (x - 3).choose (i + 1) else (x - 3).choose (i + 1) - 1

/-- Definitional expansion of `SimpleGraph.tailTriangleDiffCoeff`. -/
theorem tailTriangleDiffCoeff_def (x i : ℕ) :
    tailTriangleDiffCoeff x i =
      if Even i then (x - 3).choose (i + 1) else (x - 3).choose (i + 1) - 1 := rfl

/-- Positivity of the tail-triangle difference coefficients: `1 ≤ tailTriangleDiffCoeff x i`
whenever `5 ≤ x`, `Odd x`, and `i < x - 4`. -/
theorem one_le_tailTriangleDiffCoeff {x i : ℕ} (hx : 5 ≤ x) (hxodd : Odd x) (hi : i < x - 4) :
    1 ≤ tailTriangleDiffCoeff x i := by
  rcases hxodd with ⟨r, rfl⟩
  have hr : 2 ≤ r := by omega
  have hi_le : i + 1 ≤ 2 * r + 1 - 3 := by omega
  rw [tailTriangleDiffCoeff_def]
  split_ifs with heven
  · exact Nat.choose_pos hi_le
  · have hchoose : 2 ≤ (2 * r + 1 - 3).choose (i + 1) := by
      rw [show 2 * r + 1 - 3 = (2 * r - 3) + 1 by omega, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      have h1 : 1 ≤ (2 * r - 3).choose i := Nat.choose_pos (by omega)
      have h2 : 1 ≤ (2 * r - 3).choose (i + 1) := Nat.choose_pos (by omega)
      omega
    omega

private lemma sum_odd_indicator_eq (f : ℕ → ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      ∑ i ∈ Finset.range (2 * m - 1), (if Even i then 0 else f (i + 1)) =
        ∑ r ∈ Finset.range (m - 1), f (2 * (r + 1)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hlen1 : 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 := by omega
      have hlen2 : (k + 2) - 1 = (k + 1 - 1) + 1 := by omega
      have hodd : ¬ Even (2 * (k + 1) - 1) := by
        rw [Nat.not_even_iff_odd]
        refine ⟨k, by omega⟩
      have heven : Even (2 * (k + 1) - 1 + 1) := by
        refine ⟨k + 1, by omega⟩
      rw [hlen1, Finset.sum_range_succ, Finset.sum_range_succ, hih]
      simp only [heven, hodd, ↓reduceIte, add_zero]
      rw [hlen2, Finset.sum_range_succ,
        show 2 * (k + 1) - 1 + 1 = 2 * ((k + 1 - 1) + 1) by omega]

private lemma sum_choose_two_mul_split (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j * f j =
      (∑ s ∈ Finset.range (m + 1), f (2 * s)) +
        ∑ i ∈ Finset.range (2 * m - 1),
          (if Even i then (2 * m).choose (i + 1) else (2 * m).choose (i + 1) - 1) * f (i + 1) := by
  have hm2 : 2 * m = (2 * m - 1) + 1 := by omega
  have hstep1 := Finset.sum_range_succ (fun j ↦ (2 * m).choose j * f j) (2 * m)
  have hstep2 := Finset.sum_range_succ' (fun j ↦ (2 * m).choose j * f j) (2 * m - 1)
  rw [← hm2] at hstep2
  rw [Nat.choose_self, one_mul] at hstep1
  rw [Nat.choose_zero_right, one_mul] at hstep2
  have hLHS :
      ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j * f j =
        f 0 + f (2 * m) +
          ∑ i ∈ Finset.range (2 * m - 1), (2 * m).choose (i + 1) * f (i + 1) := by
    rw [hstep1, hstep2]
    ring
  have hmid :
      ∑ i ∈ Finset.range (2 * m - 1), (2 * m).choose (i + 1) * f (i + 1) =
        (∑ i ∈ Finset.range (2 * m - 1),
          (if Even i then (2 * m).choose (i + 1) else (2 * m).choose (i + 1) - 1) * f (i + 1)) +
          ∑ i ∈ Finset.range (2 * m - 1), (if Even i then 0 else f (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i + 1 ≤ 2 * m := by
      have := Finset.mem_range.1 hi
      omega
    have hpos : 1 ≤ (2 * m).choose (i + 1) := Nat.choose_pos hi_le
    split_ifs
    · simp
    · conv_lhs => rw [← Nat.sub_add_cancel hpos, add_mul, one_mul]
  have hRHS :
      ∑ s ∈ Finset.range (m + 1), f (2 * s) =
        f 0 + f (2 * m) + ∑ r ∈ Finset.range (m - 1), f (2 * (r + 1)) := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hs1 := Finset.sum_range_succ (fun s ↦ f (2 * s)) m
    have hs2 := Finset.sum_range_succ' (fun s ↦ f (2 * s)) (m - 1)
    rw [← hm1, mul_zero] at hs2
    rw [hs1, hs2]
    ring
  rw [hLHS, hmid, sum_odd_indicator_eq f m hm, hRHS]
  ring

/-- Difference expansion comparing `C_3 ⊕g (n - 3) K_1` with `C_x ⊕g (n - x) K_1` for odd `x`
with `5 ≤ x ≤ n`:
$S(C_3 \oplus_g (n - 3) K_1, k) = S(C_x \oplus_g (n - x) K_1, k) +
\sum_{i=0}^{x - 5} \alpha_i\,S(Q_{i + 4} \oplus_g (n - x) K_1, k)$. -/
theorem colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph
    {n x : ℕ} (hx5 : 5 ≤ x) (hxodd : Odd x) (hxn : x ≤ n) (k : ℕ) :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).colorPartitionCount k =
      (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))).colorPartitionCount k +
        ∑ i ∈ Finset.range (x - 4),
          tailTriangleDiffCoeff x i *
            (tailTriangleGraph (i + 4) ⊕g
              (⊥ : SimpleGraph (Fin (n - x)))).colorPartitionCount k := by
  obtain ⟨r, rfl⟩ := hxodd
  obtain ⟨m, hm⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  subst hm
  have hx_eq : 2 * (m + 2) + 1 = 2 * (m + 1) + 3 := by omega
  rw [hx_eq]
  clear hx5 hx_eq
  let p := m + 1
  have hp : 1 ≤ p := by omega
  have hsub : n - 3 - 2 * p = n - (2 * p + 3) := by omega
  have he3 : cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3))) ≃g
      tailTriangleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3))) :=
    isoSumCongr Iso.tailTriangleGraphThree.symm Iso.refl
  have hebot : ∀ a : ℕ,
      tailTriangleGraph a ⊕g (⊥ : SimpleGraph (Fin (Nat.card (Fin (n - 3)) - 2 * p))) ≃g
        tailTriangleGraph a ⊕g (⊥ : SimpleGraph (Fin (n - (2 * p + 3)))) := fun a ↦
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin a))
        (Fin.castOrderIso (by rw [Nat.card_fin, hsub])).toEquiv
      map_rel_iff' := by rintro (u | u) <;> rintro (v | v) <;> simp }
  have hP1 := colorPartitionCount_tailTriangleGraph_sum_bot (W := Fin (n - 3)) (n := 3)
    (x := 2 * p) (by omega) (by rw [Nat.card_fin]; omega) k
  rw [he3.colorPartitionCount_eq, hP1]
  let f : ℕ → ℕ := fun j ↦
    (tailTriangleGraph (3 + j) ⊕g (⊥ : SimpleGraph (Fin (n - (2 * p + 3))))).colorPartitionCount k
  have hP1' :
      ∑ i ∈ Finset.range (2 * p + 1),
          (2 * p).choose i *
            (tailTriangleGraph (3 + i) ⊕g
              (⊥ : SimpleGraph (Fin (Nat.card (Fin (n - 3)) - 2 * p)))).colorPartitionCount k =
        ∑ i ∈ Finset.range (2 * p + 1), (2 * p).choose i * f i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [(hebot (3 + i)).colorPartitionCount_eq]
  rw [hP1']
  have hP3 := colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph (n := 2 * p + 3)
    (by omega) ⟨p + 1, by omega⟩ (⊥ : SimpleGraph (Fin (n - (2 * p + 3)))) k
  rw [show (2 * p + 3 - 3) / 2 = p by omega] at hP3
  have hf_cyc :
      (cycleGraph (2 * p + 3) ⊕g (⊥ : SimpleGraph (Fin (n - (2 * p + 3))))).colorPartitionCount k =
        ∑ s ∈ Finset.range (p + 1), f (2 * s) := by
    rw [hP3]
    exact Finset.sum_congr rfl fun s _ ↦ by
      dsimp only [f]
      rw [show 2 * s + 3 = 3 + 2 * s by omega]
  rw [hf_cyc]
  have hmatch :
      ∑ i ∈ Finset.range (2 * p + 3 - 4),
          tailTriangleDiffCoeff (2 * p + 3) i *
            (tailTriangleGraph (i + 4) ⊕g
              (⊥ : SimpleGraph (Fin (n - (2 * p + 3))))).colorPartitionCount k =
        ∑ i ∈ Finset.range (2 * p - 1),
          (if Even i then (2 * p).choose (i + 1) else (2 * p).choose (i + 1) - 1) * f (i + 1) := by
    rw [show 2 * p + 3 - 4 = 2 * p - 1 by omega]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f, tailTriangleDiffCoeff]
    rw [show 2 * p + 3 - 3 = 2 * p by omega, show 3 + (i + 1) = i + 4 by omega]
  rw [hmatch]
  exact sum_choose_two_mul_split f hp

/-- Graphical Bell version of the cycle-difference expansion comparing $C_3 \oplus_g (n - 3) K_1$
with $C_x \oplus_g (n - x) K_1$ for odd $5 \le x \le n$. -/
theorem graphicalBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph
    {n x : ℕ} (hx5 : 5 ≤ x) (hxodd : Odd x) (hxn : x ≤ n) :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).graphicalBell =
      (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))).graphicalBell +
        ∑ i ∈ Finset.range (x - 4),
          tailTriangleDiffCoeff x i *
            (tailTriangleGraph (i + 4) ⊕g
              (⊥ : SimpleGraph (Fin (n - x)))).graphicalBell := by
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n)
      (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega),
    graphicalBell_eq_sum_range_of_card_le _ (N := n)
      (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega)]
  simp_rw [colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph hx5 hxodd hxn]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < x - 4 := Finset.mem_range.1 hi
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n)
      (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega),
    Finset.mul_sum]

/-- Graphical $2$-Bell version of the cycle-difference expansion comparing
$C_3 \oplus_g (n - 3) K_1$ with $C_x \oplus_g (n - x) K_1$ for odd $5 \le x \le n$. -/
theorem graphicalTwoBell_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph
    {n x : ℕ} (hx5 : 5 ≤ x) (hxodd : Odd x) (hxn : x ≤ n) :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).graphicalTwoBell =
      (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))).graphicalTwoBell +
        ∑ i ∈ Finset.range (x - 4),
          tailTriangleDiffCoeff x i *
            (tailTriangleGraph (i + 4) ⊕g
              (⊥ : SimpleGraph (Fin (n - x)))).graphicalTwoBell := by
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n)
      (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega),
    graphicalTwoBell_eq_sum_range_of_card_le _ (N := n)
      (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega)]
  simp_rw [colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph hx5 hxodd hxn,
    mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < x - 4 := Finset.mem_range.1 hi
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n)
      (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end SumRecurrence

section AvgColorMonotonicity

variable {V W : Type*}

private def isoSumInduceComplLeft (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) :
    ((G ⊕g H).induce ({Sum.inl v₀}ᶜ : Set (V ⊕ W))) ≃g
      (G.induce ({v₀}ᶜ : Set V)) ⊕g H where
  toFun := fun
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, fun h ↦ hx (congrArg Sum.inl h)⟩
    | ⟨Sum.inr y, _⟩ => Sum.inr y
  invFun := fun
    | Sum.inl x => ⟨Sum.inl x.val, fun h ↦ x.property (Sum.inl.inj h)⟩
    | Sum.inr y => ⟨Sum.inr y, Sum.inr_ne_inl⟩
  left_inv := by
    rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by
    rintro (⟨x, hx⟩ | y) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨x₁ | y₁, hx⟩ <;> rcases y with ⟨x₂ | y₂, hy⟩ <;> simp

/-- Deleting the degree-1 vertex `Fin.last m` strictly decreases the average color count:
$\mathcal{A}(Q_m \oplus_g H) < \mathcal{A}(Q_{m + 1} \oplus_g H)$ for `3 ≤ m` and any finite `H`. -/
theorem avgColorCount_tailTriangleGraph_sum_succ_lt [Finite W] {m : ℕ} (hm : 3 ≤ m)
    (H : SimpleGraph W) :
    (tailTriangleGraph m ⊕g H).avgColorCount < (tailTriangleGraph (m + 1) ⊕g H).avgColorCount := by
  let G := tailTriangleGraph (m + 1) ⊕g H
  let v : Fin (m + 1) ⊕ W := Sum.inl (Fin.last m)
  let prev : Fin (m + 1) ⊕ W := Sum.inl ⟨m - 1, by omega⟩
  have hnb : G.neighborSet v = {prev} := by
    ext x
    rcases x with u | w
    · simp only [G, v, prev, mem_neighborSet, sum_adj_inl, tailTriangleGraph_adj, pathGraph_adj,
        Fin.val_last, Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
      have hu : u.val < m + 1 := u.isLt
      omega
    · simp only [G, v, prev, mem_neighborSet, Set.mem_singleton_iff, Sum.inr_ne_inl, iff_false]
      exact fun h ↦
        not_adj_sum_inl_inr (G := tailTriangleGraph (m + 1)) (H := H) (Fin.last m) w h.symm
  have hcard : Nat.card (G.neighborSet v) ≤ 4 := by
    rw [hnb, Nat.card_unique]
    omega
  have hlt := avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four G v hcard
  have hiso : G.induce ({v}ᶜ : Set (Fin (m + 1) ⊕ W)) ≃g tailTriangleGraph m ⊕g H :=
    (isoSumInduceComplLeft (tailTriangleGraph (m + 1)) H (Fin.last m)).trans
      (isoSumCongr (Iso.tailTriangleGraphInduceComplLast hm) Iso.refl)
  rwa [hiso.avgColorCount_eq] at hlt

/-- Strict monotonicity of $n \mapsto \mathcal{A}(Q_n \oplus_g H)$ for `3 ≤ i < n` and any
finite graph `H`. -/
theorem avgColorCount_tailTriangleGraph_sum_lt [Finite W] {i n : ℕ} (hi : 3 ≤ i) (hin : i < n)
    (H : SimpleGraph W) :
    (tailTriangleGraph i ⊕g H).avgColorCount < (tailTriangleGraph n ⊕g H).avgColorCount := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  induction d with
  | zero =>
    rw [zero_add]
    exact avgColorCount_tailTriangleGraph_sum_succ_lt hi H
  | succ d ih =>
    have hlt1 := ih (by omega)
    have hlt2 := avgColorCount_tailTriangleGraph_sum_succ_lt (m := i + (d + 1)) (by omega) H
    rw [show i + (d + 1 + 1) = i + (d + 1) + 1 by omega]
    exact hlt1.trans hlt2

/-- Weak monotonicity of $n \mapsto \mathcal{A}(Q_n \oplus_g H)$ for `3 ≤ i ≤ n` and any
finite graph `H`. -/
theorem avgColorCount_tailTriangleGraph_sum_le [Finite W] {i n : ℕ} (hi : 3 ≤ i) (hin : i ≤ n)
    (H : SimpleGraph W) :
    (tailTriangleGraph i ⊕g H).avgColorCount ≤ (tailTriangleGraph n ⊕g H).avgColorCount := by
  rcases eq_or_lt_of_le hin with rfl | hlt
  · exact le_rfl
  · exact (avgColorCount_tailTriangleGraph_sum_lt hi hlt H).le

/-- Strict monotonicity of $n \mapsto \mathcal{A}(Q_n \oplus_g p K_1)$ for `3 ≤ i < n`. -/
theorem avgColorCount_tailTriangleGraph_sum_bot_lt [Finite W] {i n : ℕ} (hi : 3 ≤ i)
    (hin : i < n) :
    (tailTriangleGraph i ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (tailTriangleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
  avgColorCount_tailTriangleGraph_sum_lt hi hin (⊥ : SimpleGraph W)

/-- Weak monotonicity of $n \mapsto \mathcal{A}(Q_n \oplus_g p K_1)$ for `3 ≤ i ≤ n`. -/
theorem avgColorCount_tailTriangleGraph_sum_bot_le [Finite W] {i n : ℕ} (hi : 3 ≤ i)
    (hin : i ≤ n) :
    (tailTriangleGraph i ⊕g (⊥ : SimpleGraph W)).avgColorCount ≤
      (tailTriangleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
  avgColorCount_tailTriangleGraph_sum_le hi hin (⊥ : SimpleGraph W)

end AvgColorMonotonicity

end SimpleGraph
