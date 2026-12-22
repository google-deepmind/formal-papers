module

public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.ZigZagOrbit
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Multipartite and Blow-Up Odd-Cycle Decompositions

This module establishes explicit odd-cycle decompositions of multipartite and blow-up graphs used
in the inductive reduction of the odd Alspach–Gavlas cycle decomposition theorem:

* For every odd `p ≥ 3` and odd `m ≥ p`, the cycle blow-up `C_p[K̄_m]` on `Fin p × ZMod m` admits
  a `C_m`-decomposition via `p` cyclic starter cycles, specializing to `K_{m, m, m}` (`p = 3`,
  odd `m ≥ 3`) and `C_5[K̄_m]` (`p = 5`, odd `m ≥ 5`).
* Combining a general blow-up composition lemma with finite decompositions of `K_{2, 2, 2}`,
  `K_{2, 2, 4}`, `K_{2, 2, 2, 2, 2}`, and `K_5`, together with a cyclic Latin-square partition,
  yields `C_m`-decompositions of `K_{2m, 2m, 2m}`, `K_{2m, 2m, 4m}`, `K_{2m, 2m, 2m, 2m, 2m}`,
  `K_{5m} \ K_m`, and `K_{2tm, 2tm, 2(t+r)m}` (`t ≥ 2`, `r ≤ 2`).
* Strong induction reduces the odd hole decomposition problem `K_{x + 2km} \ K_x` for all `k ≥ 1`
  to the two base steps `k = 1` and `k = 2`.

## Main definitions

* `PaperLib.SimpleGraph.completeTripartiteGraph`: the complete tripartite simple graph on
  `A ⊕ B ⊕ C`.
* `PaperLib.SimpleGraph.completeGraphHole`: the complete graph with a clique hole `K_{H ⊔ B} \ K_H`
  on `H ⊕ B`.
* `PaperLib.SimpleGraph.completeGraphHoleIsoFin`: canonical isomorphism between
  `completeGraphHole (Fin x) (Fin r)` and
  `completeGraph (Fin (x + r)) \ (completeGraph (Fin x)).map (Fin.castAddEmb r)`.

## Main results

* `PaperLib.SimpleGraph.hasHDecomposition_comap_fst`: blow-up composition of `H`-decompositions.
* `PaperLib.SimpleGraph.cycleBlowup_odd_cycle_decomp`: `C_m`-decomposition of `C_p[K̄_m]` for
  odd `p ≥ 3` and odd `m ≥ p`.
* `PaperLib.SimpleGraph.completeTripartite_odd_cycle_decomp`: `C_m`-decomposition of `K_{m, m, m}`
  for odd `m ≥ 3`.
* `PaperLib.SimpleGraph.cycleFiveBlowup_odd_cycle_decomp`: `C_m`-decomposition of `C_5[K̄_m]`
  for odd `m ≥ 5`.
* `PaperLib.SimpleGraph.completeTripartite_2m_2m_2m_decomp`,
  `PaperLib.SimpleGraph.completeTripartite_2m_2m_4m_decomp`,
  `PaperLib.SimpleGraph.completeFivePartite_2m_decomp`,
  `PaperLib.SimpleGraph.completeGraph_5m_sdiff_m_decomp`,
  `PaperLib.SimpleGraph.completeTripartite_latin_decomp`: derived multipartite and `K_{5m} \ K_m`
  decompositions.
* `PaperLib.SimpleGraph.odd_hole_decomp_of_one_two`: inductive reduction of `K_{x + 2km} \ K_x`
  to `k = 1` and `k = 2`.

## References

* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Complete Tripartite Graphs, Hole Graphs, and Blow-Up Composition -/

/-- The complete tripartite simple graph on `A ⊕ B ⊕ C`: two vertices are adjacent if and only if
they lie in distinct parts. -/
def completeTripartiteGraph (A B C : Type*) : SimpleGraph (A ⊕ B ⊕ C) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inr _), .inr (.inr _) => False
    | _, _ => True
  symm := ⟨fun u v h ↦ by
    rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | _ | _ <;> exact h⟩

/-- Adjacency characterization of `completeTripartiteGraph A B C`. -/
theorem completeTripartiteGraph_adj {A B C : Type*} {u v : A ⊕ B ⊕ C} :
    (completeTripartiteGraph A B C).Adj u v ↔
      match u, v with
      | .inl _, .inl _ => False
      | .inr (.inl _), .inr (.inl _) => False
      | .inr (.inr _), .inr (.inr _) => False
      | _, _ => True := Iff.rfl

@[simp]
theorem not_completeTripartiteGraph_adj_inl {A B C : Type*} (a₁ a₂ : A) :
    ¬ (completeTripartiteGraph A B C).Adj (.inl a₁) (.inl a₂) :=
  id

/-- Equivalences on the three vertex parts induce an isomorphism of complete tripartite graphs. -/
def completeTripartiteGraphCongr {A A' B B' C C' : Type*}
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    completeTripartiteGraph A B C ≃g completeTripartiteGraph A' B' C' where
  toEquiv := eA.sumCongr (eB.sumCongr eC)
  map_rel_iff' := by
    intro u v
    rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp [completeTripartiteGraph_adj]

/-- Canonical graph isomorphism between `completeTripartiteGraph α α α` and the blow-up
`(completeGraph (Fin 3)).comap Prod.fst` on `Fin 3 × α`. -/
def completeTripartiteGraphIsoComapFin3 (α : Type*) :
    completeTripartiteGraph α α α ≃g
      ((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × α → Fin 3)) where
  toEquiv :=
    { toFun := fun
        | .inl a => (0, a)
        | .inr (.inl b) => (1, b)
        | .inr (.inr c) => (2, c)
      invFun := fun p ↦
        match p.1 with
        | ⟨0, _⟩ => .inl p.2
        | ⟨1, _⟩ => .inr (.inl p.2)
        | ⟨2, _⟩ => .inr (.inr p.2)
      left_inv := fun x ↦ by rcases x with _ | _ | _ <;> rfl
      right_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> rfl }
  map_rel_iff' := by
    intro u v
    rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp [completeTripartiteGraph_adj]

/-- The complete graph with a clique hole `K_{H ⊔ B} \ K_H` on `H ⊕ B`: two vertices are adjacent
if and only if they are distinct and not both in `H`. -/
def completeGraphHole (H B : Type*) : SimpleGraph (H ⊕ B) :=
  completeGraph (H ⊕ B) \ (completeGraph H).map Function.Embedding.inl

/-- Adjacency characterization of `completeGraphHole H B`. -/
theorem completeGraphHole_adj {H B : Type*} {u v : H ⊕ B} :
    (completeGraphHole H B).Adj u v ↔
      match u, v with
      | .inl _, .inl _ => False
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr x, .inr y => x ≠ y := by
  rcases u with x | x <;> rcases v with y | y <;>
    simp [completeGraphHole, map_adj]

@[simp]
theorem not_completeGraphHole_adj_inl {H B : Type*} (h₁ h₂ : H) :
    ¬ (completeGraphHole H B).Adj (.inl h₁) (.inl h₂) :=
  completeGraphHole_adj.1

@[simp]
theorem completeGraphHole_adj_inl_inr {H B : Type*} (h : H) (b : B) :
    (completeGraphHole H B).Adj (.inl h) (.inr b) :=
  completeGraphHole_adj.2 trivial

@[simp]
theorem completeGraphHole_adj_inr_inl {H B : Type*} (b : B) (h : H) :
    (completeGraphHole H B).Adj (.inr b) (.inl h) :=
  completeGraphHole_adj.2 trivial

/-- Equivalences on the hole `H` and exterior `B` induce an isomorphism of hole graphs. -/
def completeGraphHoleCongr {H H' B B' : Type*} (eH : H ≃ H') (eB : B ≃ B') :
    completeGraphHole H B ≃g completeGraphHole H' B' where
  toEquiv := eH.sumCongr eB
  map_rel_iff' := by
    intro u v
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp [completeGraphHole_adj]

/-- Canonical graph isomorphism between `completeGraphHole (Fin x) (Fin r)` and
`completeGraph (Fin (x + r)) \ (completeGraph (Fin x)).map (Fin.castAddEmb r)`. -/
def completeGraphHoleIsoFin (x r : ℕ) :
    completeGraphHole (Fin x) (Fin r) ≃g
      (completeGraph (Fin (x + r)) \ (completeGraph (Fin x)).map (Fin.castAddEmb r)) where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    rcases u with a | a <;> rcases v with b | b
    · simp only [finSumFinEquiv_apply_left, completeGraphHole_adj, sdiff_adj, top_adj, map_adj,
        Fin.castAddEmb_apply, Fin.castAdd_inj, ne_eq]
      exact ⟨fun ⟨hab, hnot⟩ ↦ hnot ⟨a, b, hab, rfl, rfl⟩, False.elim⟩
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, completeGraphHole_adj,
        sdiff_adj, top_adj, map_adj, Fin.castAddEmb_apply, iff_true]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega, ?_⟩
      rintro ⟨_, _, _, _, h2⟩; have hv := congrArg Fin.val h2; simp at hv; omega
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, completeGraphHole_adj,
        sdiff_adj, top_adj, map_adj, Fin.castAddEmb_apply, iff_true]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega, ?_⟩
      rintro ⟨_, _, _, h1, _⟩; have hv := congrArg Fin.val h1; simp at hv; omega
    · simp only [finSumFinEquiv_apply_right, completeGraphHole_adj, sdiff_adj, top_adj, map_adj,
        Fin.castAddEmb_apply]
      refine ⟨fun h hab ↦ h.1 (congrArg (Fin.natAdd x) hab), fun hne ↦ ⟨fun h ↦ hne ?_, ?_⟩⟩
      · exact Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)
      · rintro ⟨_, _, _, h1, _⟩; have hv := congrArg Fin.val h1; simp at hv; omega

/-- `(completeGraph H).map .inl` and `completeGraphHole H B` are edge-disjoint. -/
theorem completeGraphHole_disjoint_inl (H B : Type*) :
    Disjoint ((completeGraph H).map Function.Embedding.inl) (completeGraphHole H B) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h1, h2⟩
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp [map_adj, completeGraphHole_adj] at h1 h2

/-- `completeGraph (H ⊕ B)` splits as the union of `(completeGraph H).map .inl` and
`completeGraphHole H B`. -/
theorem completeGraphHole_sup_inl (H B : Type*) :
    ((completeGraph H).map Function.Embedding.inl) ⊔ completeGraphHole H B =
      completeGraph (H ⊕ B) := by
  ext u v
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp [sup_adj, map_adj, completeGraphHole_adj]

/-- **Blow-up composition of subgraph decompositions**: if `G` admits an `H`-decomposition and the
blow-up `H.comap Prod.fst` on `W × I` admits a `K`-decomposition, then `G.comap Prod.fst` on
`V × I` admits a `K`-decomposition. -/
theorem hasHDecomposition_comap_fst {V W U I : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (hGH : G.HasHDecomposition H)
    (hHK : (H.comap (Prod.fst : W × I → W)).HasHDecomposition K) :
    (G.comap (Prod.fst : V × I → V)).HasHDecomposition K := by
  rw [hasHDecomposition_iff] at hGH
  simp only [hasExactHDecomposition_iff] at hGH
  rcases hGH with ⟨k, B, hB⟩
  have hsup : G.comap (Prod.fst : V × I → V) =
      ⨆ i ∈ (Finset.univ : Finset (Fin k)), (B i).spanningCoe.comap Prod.fst := by
    ext ⟨u, x⟩ ⟨v, y⟩
    have hG : (⨆ i, (B i).spanningCoe).Adj u v ↔ G.Adj u v := by rw [hB.iSup_eq]
    change G.Adj u v ↔ _
    rw [← hG]
    simp [iSup_adj]
  rw [hsup]
  apply hasHDecomposition_biSup_of_pairwiseDisjoint
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [disjoint_iff_inf_le]
    intro ⟨u, x⟩ ⟨v, y⟩ ⟨h1, h2⟩
    exact (disjoint_iff_inf_le.1 (hB.pairwise_disjoint hij)) ⟨h1, h2⟩
  · intro i _
    obtain ⟨ei⟩ := hB.iso i
    let f : W × I ↪ V × I :=
      { toFun := fun p ↦ ((ei.symm p.1).val, p.2)
        inj' := fun ⟨w₁, x₁⟩ ⟨w₂, x₂⟩ h ↦ by
          have ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (ei.symm.injective (Subtype.ext h1)) h2 }
    have hmap : (H.comap (Prod.fst : W × I → W)).map f = (B i).spanningCoe.comap Prod.fst := by
      ext ⟨u, x⟩ ⟨v, y⟩
      rw [map_adj]
      constructor
      · rintro ⟨⟨w₁, x₁⟩, ⟨w₂, y₁⟩, hadj, h1, h2⟩
        have ⟨hu, _⟩ := Prod.mk.inj h1
        have ⟨hv, _⟩ := Prod.mk.inj h2
        change (B i).Adj u v
        rw [← hu, ← hv]
        exact ei.symm.map_adj_iff.2 hadj
      · intro hadj
        have hadj' : (B i).Adj u v := hadj
        have hu : u ∈ (B i).verts := (B i).edge_vert hadj'
        have hv : v ∈ (B i).verts := (B i).edge_vert hadj'.symm
        refine ⟨(ei ⟨u, hu⟩, x), (ei ⟨v, hv⟩, y), ei.map_adj_iff.2 hadj', ?_, ?_⟩
        · change ((ei.symm (ei ⟨u, hu⟩)).val, x) = (u, x); simp
        · change ((ei.symm (ei ⟨v, hv⟩)).val, y) = (v, y); simp
    rw [← hmap]
    exact hasHDecomposition_map_embedding f hHK

/-! ### Cyclic Starter Decompositions of `C_p[K̄_m]` (`K_{m, m, m}` and `C_5[K̄_m]`) -/

private def zmodCycle (p : ℕ) : SimpleGraph (ZMod p) where
  Adj x y := x ≠ y ∧ (y - x = 1 ∨ x - y = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma zmod_val_add_one {N : ℕ} (hN : 2 ≤ N) (r : ZMod N) :
    (r + 1).val = if r.val + 1 < N then r.val + 1 else 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have hlt : r.val < N := r.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with hlt2
  · exact Nat.mod_eq_of_lt hlt2
  · rw [show r.val + 1 = N by omega, Nat.mod_self]

private lemma zmod_neg_natCast {m a : ℕ} (ha : a ≤ m) :
    -(a : ZMod m) = ((m - a : ℕ) : ZMod m) := by
  have h : ((m - a + a : ℕ) : ZMod m) = 0 := by
    rw [Nat.sub_add_cancel ha, ZMod.natCast_self]
  push_cast at h
  linear_combination -h

private lemma sym2_band_eq {N : ℕ} (hN : 3 ≤ N) {α : Type*}
    {i₁ i₂ : ZMod N} {a₁ b₁ a₂ b₂ : α}
    (h : s((i₁, a₁), (i₁ + 1, b₁)) = s((i₂, a₂), (i₂ + 1, b₂))) :
    i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).2⟩
  · exfalso
    have hi1 : i₁ = i₂ + 1 := (Prod.mk.inj h1).1
    have hi2 : i₁ + 1 = i₂ := (Prod.mk.inj h2).1
    have h20 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination hi2 - hi1
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 N).1 h20)
    omega

private def blowupOffset (p m : ℕ) (j : ZMod p) : ZMod m :=
  if j.val = p - 1 then
    ((p * (p - 1) / 2 : ℕ) : ZMod m) - (((m - p) / 2 : ℕ) : ZMod m)
  else 0

private lemma sum_blowupOffset {p m : ℕ} (hp : 3 ≤ p) (k : ZMod p) :
    (Finset.range p).sum (fun i ↦ blowupOffset p m (k + (i : ZMod p))) =
      ((p * (p - 1) / 2 : ℕ) : ZMod m) - (((m - p) / 2 : ℕ) : ZMod m) := by
  have : NeZero p := ⟨by omega⟩
  have h1 : (Finset.range p).sum (fun i ↦ blowupOffset p m (k + (i : ZMod p))) =
      ∑ j : ZMod p, blowupOffset p m (k + j) := by
    refine Finset.sum_nbij (fun i ↦ (i : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    · intro j _
      exact ⟨j.val, Finset.mem_coe.2 (Finset.mem_range.2 j.val_lt), ZMod.natCast_zmod_val j⟩
  have h2 : ∑ j : ZMod p, blowupOffset p m (k + j) = ∑ j : ZMod p, blowupOffset p m j :=
    Fintype.sum_equiv (Equiv.addLeft k) _ _ (fun _ ↦ rfl)
  rw [h1, h2, Finset.sum_eq_single ((p - 1 : ℕ) : ZMod p)
      (fun j _ hj ↦ by
        have hne : j.val ≠ p - 1 := fun hval ↦ hj (ZMod.val_injective p
          (by rw [hval, ZMod.val_natCast_of_lt (by omega)]))
        simp [blowupOffset, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [blowupOffset, ZMod.val_natCast_of_lt (by omega : p - 1 < p)]

private def blowupTail (p m : ℕ) (k : ZMod p) : ℕ → ZMod m
  | 0 => blowupOffset p m k + (((m - p) / 2 : ℕ) : ZMod m)
  | j + 1 => blowupTail p m k j + blowupOffset p m (k + ((j + 1 : ℕ) : ZMod p)) -
      ((j + 1 : ℕ) : ZMod m)

private lemma blowupTail_eq_sum {p m : ℕ} (k : ZMod p) (n : ℕ) :
    blowupTail p m k n =
      (((m - p) / 2 : ℕ) : ZMod m) +
        (Finset.range (n + 1)).sum (fun i ↦ blowupOffset p m (k + (i : ZMod p))) -
        ((n * (n + 1) / 2 : ℕ) : ZMod m) := by
  induction n with
  | zero => simp [blowupTail, add_comm]
  | succ n ih =>
    rw [blowupTail, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have htri : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
      rcases Nat.even_mul_succ_self n with ⟨t, ht⟩
      have h1 : n * (n + 1) / 2 = t := by omega
      have h2 : (n + 1) * (n + 2) = 2 * (t + (n + 1)) := by
        have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      rw [h1, h2, Nat.mul_div_right _ (by omega)]
    rw [← htri]; push_cast; ring

private def blowupStarter (p m : ℕ) (k : ZMod p) (r : ZMod m) : ZMod p × ZMod m :=
  if r.val < m - (p - 2) then
    if Even r.val then (k, ((r.val / 2 : ℕ) : ZMod m))
    else (k + 1, blowupOffset p m k - (p : ZMod m) - ((r.val / 2 : ℕ) : ZMod m))
  else
    let q := r.val - (m - p)
    (k + (q : ZMod p), blowupTail p m k (q - 1))

private lemma zmod_natCast_eq_iff {p : ℕ} {a b : ℕ} (ha : a < p) (hb : b < p) :
    (a : ZMod p) = (b : ZMod p) ↔ a = b := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · intro h; have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · rintro rfl; rfl

private lemma blowupStarter_inj {p m : ℕ} (hp : 3 ≤ p) (hm : p ≤ m) (k : ZMod p) :
    Function.Injective (blowupStarter p m k) := by
  have : NeZero m := ⟨by omega⟩
  intro r₁ r₂ heq
  have hr₁ := r₁.val_lt; have hr₂ := r₂.val_lt
  apply ZMod.val_injective m
  dsimp only [blowupStarter] at heq
  by_cases a1 : r₁.val < m - (p - 2) <;> by_cases b1 : r₂.val < m - (p - 2)
  · simp only [a1, b1, ↓reduceIte] at heq
    by_cases a2 : Even r₁.val <;> by_cases b2 : Even r₂.val
    · simp only [a2, b2, ↓reduceIte, Prod.mk.injEq, true_and] at heq
      have hdiv := (zmod_natCast_eq_iff (by omega) (by omega)).1 heq
      rw [Nat.even_iff] at a2 b2; omega
    · simp only [a2, b2, ↓reduceIte] at heq
      have h01 : ((0 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast; linear_combination (Prod.mk.inj heq).1
      have := (zmod_natCast_eq_iff (by omega) (by omega)).1 h01; omega
    · simp only [a2, b2, ↓reduceIte] at heq
      have h10 : ((1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
        push_cast; linear_combination (Prod.mk.inj heq).1
      have := (zmod_natCast_eq_iff (by omega) (by omega)).1 h10; omega
    · simp only [a2, b2, ↓reduceIte, Prod.mk.injEq, true_and] at heq
      have hcast : ((r₁.val / 2 : ℕ) : ZMod m) = ((r₂.val / 2 : ℕ) : ZMod m) := by
        linear_combination -heq
      have hdiv := (zmod_natCast_eq_iff (by omega) (by omega)).1 hcast
      rw [Nat.even_iff] at a2 b2; omega
  · simp only [a1, b1, ↓reduceIte] at heq
    split_ifs at heq
    · have h0q : ((0 : ℕ) : ZMod p) = ((r₂.val - (m - p) : ℕ) : ZMod p) := by
        push_cast; linear_combination (Prod.mk.inj heq).1
      have := (zmod_natCast_eq_iff (by omega) (by omega)).1 h0q; omega
    · have h1q : ((1 : ℕ) : ZMod p) = ((r₂.val - (m - p) : ℕ) : ZMod p) := by
        push_cast; linear_combination (Prod.mk.inj heq).1
      have := (zmod_natCast_eq_iff (by omega) (by omega)).1 h1q; omega
  · simp only [a1, b1, ↓reduceIte] at heq
    split_ifs at heq
    · have hq0 : ((r₁.val - (m - p) : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
        push_cast; linear_combination (Prod.mk.inj heq).1
      have := (zmod_natCast_eq_iff (by omega) (by omega)).1 hq0; omega
    · have hq1 : ((r₁.val - (m - p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast; linear_combination (Prod.mk.inj heq).1
      have := (zmod_natCast_eq_iff (by omega) (by omega)).1 hq1; omega
  · simp only [a1, b1, ↓reduceIte] at heq
    have hqq : ((r₁.val - (m - p) : ℕ) : ZMod p) = ((r₂.val - (m - p) : ℕ) : ZMod p) :=
      add_left_cancel (Prod.mk.inj heq).1
    have := (zmod_natCast_eq_iff (by omega) (by omega)).1 hqq; omega

private lemma blowupStarter_edge {p m : ℕ} (hp_odd : Odd p) (hp : 3 ≤ p)
    (hm_odd : Odd m) (hm : p ≤ m) (k : ZMod p) (s r : ZMod m) :
    let φ : ZMod m → ZMod p × ZMod m := fun t ↦
      ((blowupStarter p m k t).1, (blowupStarter p m k t).2 + s)
    ∃ (i : ZMod p) (a b : ZMod m),
      s(φ r, φ (r + 1)) = s((i, a), (i + 1, b)) ∧
      (if r.val < m - (p - 1) then
        i = k ∧ b - a = blowupOffset p m k - ((r.val + p : ℕ) : ZMod m) ∧
        a = (((r.val + 1) / 2 : ℕ) : ZMod m) + s
      else
        let q := r.val - (m - p)
        i = k + (q : ZMod p) ∧ b - a = blowupOffset p m i - (q : ZMod m) ∧
        a = blowupTail p m k (q - 1) + s) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨h, hm_eq⟩ : ∃ h, m = 2 * h + p := by
    obtain ⟨tp, htp⟩ := hp_odd; obtain ⟨tm, htm⟩ := hm_odd; exact ⟨tm - tp, by omega⟩
  have hdiv : (m - p) / 2 = h := by omega
  have hr := r.val_lt
  have hval_s := zmod_val_add_one (by omega : 2 ≤ m) r
  have hm0 : ((2 * h + p : ℕ) : ZMod m) = 0 := by rw [← hm_eq, ZMod.natCast_self]
  intro φ
  by_cases hlt : r.val < m - (p - 1)
  · have hsucc : (r + 1).val = r.val + 1 := by
      rw [hval_s]; simp only [show r.val + 1 < m by omega, ↓reduceIte]
    by_cases hev : Even r.val
    · have hodd1 : ¬ Even (r.val + 1) := by rw [Nat.even_iff] at hev ⊢; omega
      have h1 : φ r = (k, ((r.val / 2 : ℕ) : ZMod m) + s) := by
        simp only [φ, blowupStarter, show r.val < m - (p - 2) by omega, hev, ↓reduceIte]
      have h2 : φ (r + 1) = (k + 1, blowupOffset p m k - (p : ZMod m) -
          ((r.val / 2 : ℕ) : ZMod m) + s) := by
        simp only [φ, blowupStarter, hsucc, show r.val + 1 < m - (p - 2) by omega, hodd1,
          ↓reduceIte, show (r.val + 1) / 2 = r.val / 2 by rw [Nat.even_iff] at hev; omega]
      refine ⟨k, ((r.val / 2 : ℕ) : ZMod m) + s,
        blowupOffset p m k - (p : ZMod m) - ((r.val / 2 : ℕ) : ZMod m) + s, by rw [h1, h2], ?_⟩
      simp only [hlt, ↓reduceIte, true_and]
      have hcast : (r.val : ZMod m) = 2 * ((r.val / 2 : ℕ) : ZMod m) := by
        have h2d : r.val = 2 * (r.val / 2) := by rw [Nat.even_iff] at hev; omega
        conv_lhs => rw [h2d]
        push_cast; rfl
      have hr1 : (r.val + 1) / 2 = r.val / 2 := by rw [Nat.even_iff] at hev; omega
      refine ⟨?_, by rw [hr1]⟩
      push_cast; rw [hcast]; ring
    · have hev1 : Even (r.val + 1) := by rw [Nat.even_iff] at hev ⊢; omega
      have h1 : φ r = (k + 1, blowupOffset p m k - (p : ZMod m) -
          ((r.val / 2 : ℕ) : ZMod m) + s) := by
        simp only [φ, blowupStarter, show r.val < m - (p - 2) by omega, hev, ↓reduceIte]
      have h2 : φ (r + 1) = (k, (((r.val + 1) / 2 : ℕ) : ZMod m) + s) := by
        simp only [φ, blowupStarter, hsucc, show r.val + 1 < m - (p - 2) by omega, hev1, ↓reduceIte]
      refine ⟨k, (((r.val + 1) / 2 : ℕ) : ZMod m) + s,
        blowupOffset p m k - (p : ZMod m) - ((r.val / 2 : ℕ) : ZMod m) + s,
        by rw [h1, h2, Sym2.eq_swap], ?_⟩
      simp only [hlt, ↓reduceIte, true_and, and_true]
      have hcast : (r.val : ZMod m) = 2 * ((r.val / 2 : ℕ) : ZMod m) + 1 := by
        have h2d : r.val = 2 * (r.val / 2) + 1 := by rw [Nat.even_iff] at hev; omega
        conv_lhs => rw [h2d]
        push_cast; rfl
      have hr2 : (r.val + 1) / 2 = r.val / 2 + 1 := by rw [Nat.even_iff] at hev; omega
      rw [hr2]; push_cast; rw [hcast]; ring
  · by_cases hmid : r.val = m - (p - 1)
    · have hq1 : r.val - (m - p) = 1 := by omega
      have hsucc : (r + 1).val = m - (p - 2) := by
        rw [hval_s]; simp only [show r.val + 1 < m by omega, ↓reduceIte]; omega
      have hodd : ¬ Even r.val := by rw [Nat.even_iff]; omega
      have htail0 : blowupOffset p m k - (p : ZMod m) - (h : ZMod m) = blowupTail p m k 0 := by
        rw [blowupTail, hdiv]; push_cast at hm0; linear_combination -hm0
      have h1 : φ r = (k + 1, blowupTail p m k 0 + s) := by
        simp only [φ, blowupStarter, show r.val < m - (p - 2) by omega, hodd, ↓reduceIte,
          show r.val / 2 = h by omega, htail0]
      have h2 : φ (r + 1) = (k + ((2 : ℕ) : ZMod p), blowupTail p m k 1 + s) := by
        simp only [φ, blowupStarter, hsucc, show ¬ m - (p - 2) < m - (p - 2) by omega, ↓reduceIte,
          show m - (p - 2) - (m - p) = 2 by omega]
      refine ⟨k + 1, blowupTail p m k 0 + s, blowupTail p m k 1 + s, ?_, ?_⟩
      · rw [h1, h2, show k + 1 + 1 = k + ((2 : ℕ) : ZMod p) by push_cast; ring]
      · simp only [hlt, ↓reduceIte, hq1, Nat.cast_one, Nat.sub_self, true_and, and_true]
        simp only [blowupTail]; ring
    · by_cases hlast : r.val = m - 1
      · have hqp : r.val - (m - p) = p - 1 := by omega
        have hsucc : (r + 1).val = 0 := by
          rw [hval_s]; simp only [show ¬ r.val + 1 < m by omega, ↓reduceIte]
        have h1 : φ r = (k + ((p - 1 : ℕ) : ZMod p), blowupTail p m k (p - 2) + s) := by
          simp only [φ, blowupStarter, show ¬ r.val < m - (p - 2) by omega, ↓reduceIte, hqp,
            show p - 1 - 1 = p - 2 by omega]
        have h2 : φ (r + 1) = (k, s) := by
          simp only [φ, blowupStarter, hsucc, show (0 : ℕ) < m - (p - 2) by omega, Even.zero,
            ↓reduceIte, Nat.zero_div, Nat.cast_zero, zero_add]
        have hkwrap : k + ((p - 1 : ℕ) : ZMod p) + 1 = k := by
          have hp0 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, show p - 1 + 1 = p by omega, ZMod.natCast_self]
          push_cast at hp0; linear_combination hp0
        refine ⟨k + ((p - 1 : ℕ) : ZMod p), blowupTail p m k (p - 2) + s, s, ?_, ?_⟩
        · rw [h1, h2, hkwrap]
        · simp only [hlt, ↓reduceIte, hqp, show p - 1 - 1 = p - 2 by omega, true_and, and_true]
          rw [blowupTail_eq_sum]
          have hsum := sum_blowupOffset (m := m) hp k
          have hrange := Finset.sum_range_succ
            (fun i ↦ blowupOffset p m (k + (i : ZMod p))) (p - 1)
          rw [show p - 1 + 1 = p by omega] at hrange
          have htri : (p - 2) * (p - 1) / 2 + (p - 1) = p * (p - 1) / 2 := by
            have hev : Even ((p - 2) * (p - 1)) := by
              rw [show p - 1 = (p - 2) + 1 by omega]; exact Nat.even_mul_succ_self (p - 2)
            rcases hev with ⟨t, ht⟩
            have h1' : (p - 2) * (p - 1) / 2 = t := by omega
            have h2' : p * (p - 1) = 2 * (t + (p - 1)) := by
              have : p * (p - 1) = (p - 2) * (p - 1) + 2 * (p - 1) := by
                zify [show 2 ≤ p by omega, show 1 ≤ p by omega]; ring
              omega
            rw [h1', h2', Nat.mul_div_right _ (by omega)]
          have htri_cast : (((p - 2) * (p - 1) / 2 : ℕ) : ZMod m) + ((p - 1 : ℕ) : ZMod m) =
              ((p * (p - 1) / 2 : ℕ) : ZMod m) := by rw [← Nat.cast_add, htri]
          rw [show p - 2 + 1 = p - 1 by omega]
          linear_combination -hsum + hrange + htri_cast
      · have hsucc : (r + 1).val = r.val + 1 := by
          rw [hval_s]; simp only [show r.val + 1 < m by omega, ↓reduceIte]
        let q := r.val - (m - p)
        have h1 : φ r = (k + (q : ZMod p), blowupTail p m k (q - 1) + s) := by
          simp only [φ, blowupStarter, show ¬ r.val < m - (p - 2) by omega, ↓reduceIte, q]
        have h2 : φ (r + 1) = (k + ((q + 1 : ℕ) : ZMod p), blowupTail p m k q + s) := by
          simp only [φ, blowupStarter, hsucc, show ¬ r.val + 1 < m - (p - 2) by omega, ↓reduceIte,
            show r.val + 1 - (m - p) = q + 1 by dsimp [q]; omega, Nat.add_sub_cancel]
        have hkstep : k + (q : ZMod p) + 1 = k + ((q + 1 : ℕ) : ZMod p) := by push_cast; ring
        have hstep : blowupTail p m k q - blowupTail p m k (q - 1) =
            blowupOffset p m (k + (q : ZMod p)) - (q : ZMod m) := by
          obtain ⟨j, hj⟩ : ∃ j, q = j + 1 := ⟨q - 1, by dsimp [q]; omega⟩
          rw [hj, Nat.add_sub_cancel, blowupTail]; ring
        refine ⟨k + (q : ZMod p), blowupTail p m k (q - 1) + s, blowupTail p m k q + s, ?_, ?_⟩
        · rw [h1, h2, hkstep]
        · simp only [hlt, ↓reduceIte]
          exact ⟨rfl, by rw [add_sub_add_right_eq_sub]; exact hstep, rfl⟩

private lemma cycleBlowup_zmod_decomp {p m : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (hm_odd : Odd m) (hpm : p ≤ m) :
    ((zmodCycle p).comap (Prod.fst : ZMod p × ZMod m → ZMod p)).HasHDecomposition
      (cycleGraph m) := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let φ : ZMod p × ZMod m → ZMod m ↪ ZMod p × ZMod m := fun ks ↦
    { toFun := fun r ↦ ((blowupStarter p m ks.1 r).1, (blowupStarter p m ks.1 r).2 + ks.2)
      inj' := fun r₁ r₂ h ↦ blowupStarter_inj hp3 hpm ks.1 (Prod.ext (Prod.mk.inj h).1
        (add_right_cancel (Prod.mk.inj h).2)) }
  have hφ : ∀ ks r, φ ks r = ((blowupStarter p m ks.1 r).1, (blowupStarter p m ks.1 r).2 + ks.2) :=
    fun _ _ ↦ rfl
  apply hasHDecomposition_cycleGraph_of_embeddings (by omega : 3 ≤ m) φ
  · intro ⟨k, s⟩ r
    obtain ⟨i, a, b, hsym, _⟩ := blowupStarter_edge hp_odd hp3 hm_odd hpm k s r
    have hadj : (zmodCycle p).Adj i (i + 1) := by
      refine ⟨fun heq ↦ ?_, Or.inl (by ring)⟩
      have h10 : ((1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -heq
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 1 p).1 h10); omega
    change (zmodCycle p).Adj (φ (k, s) r).1 (φ (k, s) (r + 1)).1
    rw [hφ, hφ]; dsimp only
    rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]; exact hadj
    · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]; exact hadj.symm
  · intro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ hne r₁ r₂ heq
    obtain ⟨i₁, a₁, b₁, hs₁, hc₁⟩ := blowupStarter_edge hp_odd hp3 hm_odd hpm k₁ s₁ r₁
    obtain ⟨i₂, a₂, b₂, hs₂, hc₂⟩ := blowupStarter_edge hp_odd hp3 hm_odd hpm k₂ s₂ r₂
    rw [hφ, hφ, hφ, hφ] at heq
    rcases sym2_band_eq hp3 (hs₁.symm.trans (heq.trans hs₂)) with ⟨hi, ha, hb⟩
    have hval : ∀ (k : ZMod p) (s r : ZMod m) (i : ZMod p) (a b : ZMod m),
        (if r.val < m - (p - 1) then
          i = k ∧ b - a = blowupOffset p m k - ((r.val + p : ℕ) : ZMod m) ∧
          a = (((r.val + 1) / 2 : ℕ) : ZMod m) + s
        else
          let q := r.val - (m - p)
          i = k + (q : ZMod p) ∧ b - a = blowupOffset p m i - (q : ZMod m) ∧
          a = blowupTail p m k (q - 1) + s) →
        (b - a - blowupOffset p m i).val =
          if r.val < m - (p - 1) then m - (r.val + p) else m - (r.val - (m - p)) := by
      intro k s r i a b hc
      have hr := r.val_lt
      by_cases hlt : r.val < m - (p - 1)
      · simp only [hlt, ↓reduceIte] at hc ⊢
        rcases hc with ⟨rfl, hd, _⟩
        rw [hd, sub_sub_cancel_left, zmod_neg_natCast (by omega), ZMod.val_natCast_of_lt (by omega)]
      · simp only [hlt, ↓reduceIte] at hc ⊢
        rcases hc with ⟨_, hd, _⟩
        rw [hd, sub_sub_cancel_left, zmod_neg_natCast (by omega), ZMod.val_natCast_of_lt (by omega)]
    have hdeq : (b₁ - a₁ - blowupOffset p m i₁).val =
        (b₂ - a₂ - blowupOffset p m i₂).val := by rw [hi, ha, hb]
    rw [hval k₁ s₁ r₁ i₁ a₁ b₁ hc₁, hval k₂ s₂ r₂ i₂ a₂ b₂ hc₂] at hdeq
    have hr₁ := r₁.val_lt; have hr₂ := r₂.val_lt
    have hrval : r₁.val = r₂.val := by split_ifs at hdeq <;> omega
    have hk : k₁ = k₂ ∧ s₁ = s₂ := by
      by_cases c1 : r₁.val < m - (p - 1)
      · have c2 : r₂.val < m - (p - 1) := hrval ▸ c1
        simp only [c1, ↓reduceIte] at hc₁; simp only [c2, ↓reduceIte] at hc₂
        refine ⟨hc₁.1.symm.trans (hi.trans hc₂.1), ?_⟩
        rw [hc₁.2.2, hc₂.2.2, hrval] at ha; exact add_left_cancel ha
      · have c2 : ¬ r₂.val < m - (p - 1) := hrval ▸ c1
        simp only [c1, ↓reduceIte] at hc₁; simp only [c2, ↓reduceIte] at hc₂
        have hk' : k₁ = k₂ := by
          have h1 : k₁ + ((r₁.val - (m - p) : ℕ) : ZMod p) =
              k₂ + ((r₁.val - (m - p) : ℕ) : ZMod p) := by
            rw [← hc₁.1, hi, hc₂.1, hrval]
          exact add_right_cancel h1
        refine ⟨hk', ?_⟩
        rw [hc₁.2.2, hc₂.2.2, hk', hrval] at ha; exact add_left_cancel ha
    exact hne (Prod.ext hk.1 hk.2)
  · rintro ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ hadj
    have hcanon : ∃ (i : ZMod p) (a b : ZMod m),
        s((u₁, x₁), (u₂, x₂)) = s((i, a), (i + 1, b)) := by
      rcases hadj.2 with h1 | h1
      · exact ⟨u₁, x₁, x₂, by rw [show u₁ + 1 = u₂ by linear_combination -h1]⟩
      · exact ⟨u₂, x₂, x₁, by rw [show u₂ + 1 = u₁ by linear_combination -h1, Sym2.eq_swap]⟩
    obtain ⟨i, a, b, hsym⟩ := hcanon
    let d : ℕ := (b - a - blowupOffset p m i).val
    have hd_lt : d < m := (b - a - blowupOffset p m i).val_lt
    have hd_cast : (d : ZMod m) = b - a - blowupOffset p m i := ZMod.natCast_zmod_val _
    by_cases hlt : d < m - (p - 1)
    · let r : ZMod m := ((m - p - d : ℕ) : ZMod m)
      have hr_val : r.val = m - p - d := ZMod.val_natCast_of_lt (by omega)
      let s : ZMod m := a - (((r.val + 1) / 2 : ℕ) : ZMod m)
      refine ⟨(i, s), r, ?_⟩
      obtain ⟨i', a', b', hs', hc'⟩ := blowupStarter_edge hp_odd hp3 hm_odd hpm i s r
      simp only [show r.val < m - (p - 1) by omega, ↓reduceIte] at hc'
      rcases hc' with ⟨rfl, hb', ha'⟩
      have ha_eq : a' = a := by rw [ha']; dsimp only [s]; ring
      have hb_eq : b' = b := by
        have hneg : -((r.val + p : ℕ) : ZMod m) = (d : ZMod m) := by
          rw [zmod_neg_natCast (by omega), show m - (r.val + p) = d by omega]
        have hba : b' - a' = b - a := by rw [hb', sub_eq_add_neg, hneg, hd_cast]; ring
        linear_combination hba + ha_eq
      rw [hφ, hφ, hsym, hs', ha_eq, hb_eq]
    · let q : ℕ := m - d
      have hq1 : 1 ≤ q ∧ q ≤ p - 1 := by dsimp [q]; omega
      let k : ZMod p := i - (q : ZMod p)
      have hki : k + (q : ZMod p) = i := sub_add_cancel i (q : ZMod p)
      let r : ZMod m := ((m - p + q : ℕ) : ZMod m)
      have hr_val : r.val = m - p + q := ZMod.val_natCast_of_lt (by omega)
      let s : ZMod m := a - blowupTail p m k (q - 1)
      refine ⟨(k, s), r, ?_⟩
      obtain ⟨i', a', b', hs', hc'⟩ := blowupStarter_edge hp_odd hp3 hm_odd hpm k s r
      simp only [show ¬ r.val < m - (p - 1) by omega, ↓reduceIte,
        show r.val - (m - p) = q by omega] at hc'
      rcases hc' with ⟨hi', hb', ha'⟩
      have hi_eq : i' = i := hi'.trans hki
      subst hi_eq
      have ha_eq : a' = a := by rw [ha']; dsimp only [s]; ring
      have hb_eq : b' = b := by
        have hneg : -(q : ZMod m) = (d : ZMod m) := by
          rw [zmod_neg_natCast (by omega), show m - q = d by dsimp [q]; omega]
        have hba : b' - a' = b - a := by rw [hb', sub_eq_add_neg, hneg, hd_cast]; ring
        linear_combination hba + ha_eq
      rw [hφ, hφ, hsym, hs', ha_eq, hb_eq]

/-- **Odd-cycle decomposition of `C_p[K̄_m]`**: for every odd `p ≥ 3` and odd `m ≥ p`, the
blow-up graph `(cycleGraph p).comap Prod.fst` on `Fin p × ZMod m` admits a
`cycleGraph m`-decomposition. -/
theorem cycleBlowup_odd_cycle_decomp {p m : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (hm_odd : Odd m) (hpm : p ≤ m) :
    ((cycleGraph p).comap (Prod.fst : Fin p × ZMod m → Fin p)).HasHDecomposition
      (cycleGraph m) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  let e : ((zmodCycle (n + 3)).comap (Prod.fst : ZMod (n + 3) × ZMod m → ZMod (n + 3))) ≃g
      ((cycleGraph (n + 3)).comap (Prod.fst : Fin (n + 3) × ZMod m → Fin (n + 3))) :=
    { toEquiv := Equiv.refl (Fin (n + 3) × ZMod m)
      map_rel_iff' := by
        intro ⟨(x : Fin (n + 3)), _⟩ ⟨(y : Fin (n + 3)), _⟩
        change (cycleGraph (n + 3)).Adj x y ↔
          x ≠ y ∧ (y - x = (1 : Fin (n + 3)) ∨ x - y = (1 : Fin (n + 3)))
        rw [cycleGraph_adj]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨by rintro rfl; simp at h1, Or.inr h1⟩)
            (fun h1 ↦ ⟨by rintro rfl; simp at h1, Or.inl h1⟩),
          fun ⟨_, h⟩ ↦ h.symm⟩ }
  exact (cycleBlowup_zmod_decomp hp_odd hp3 hm_odd hpm).congr e Iso.refl

/-- **Tripartite odd-cycle decomposition of `K_{m, m, m}`**: for every odd integer `m ≥ 3`, the
complete tripartite graph `(completeGraph (Fin 3)).comap Prod.fst` on `Fin 3 × ZMod m` admits a
`cycleGraph m`-decomposition. -/
theorem completeTripartite_odd_cycle_decomp {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × ZMod m → Fin 3)).HasHDecomposition
      (cycleGraph m) := by
  have h3 : cycleGraph 3 = completeGraph (Fin 3) := by
    ext a b; fin_cases a <;> fin_cases b <;> decide
  rw [← h3]
  exact cycleBlowup_odd_cycle_decomp ⟨1, rfl⟩ (le_refl 3) hm_odd hm3

/-- **Blow-up odd-cycle decomposition of `C_5[K̄_m]`**: for every odd integer `m ≥ 5`, the
blow-up graph `(cycleGraph 5).comap Prod.fst` on `Fin 5 × ZMod m` admits a
`cycleGraph m`-decomposition. -/
theorem cycleFiveBlowup_odd_cycle_decomp {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    ((cycleGraph 5).comap (Prod.fst : Fin 5 × ZMod m → Fin 5)).HasHDecomposition
      (cycleGraph m) :=
  cycleBlowup_odd_cycle_decomp ⟨2, rfl⟩ (by omega) hm_odd hm5

/-! ### Finite Base Decompositions for Blow-Up Blocks -/

private def k222Emb (ab : Fin 2 × Fin 2) : ZMod 3 ↪ Fin 3 × Fin 2 where
  toFun := fun
    | ⟨0, _⟩ => (0, ab.1)
    | ⟨1, _⟩ => (1, ab.2)
    | ⟨2, _⟩ => (2, ab.1 + ab.2)
  inj' := by
    intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (simp at h)

private lemma k222_hasHDecomposition_completeGraph3 :
    ((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × Fin 2 → Fin 3)).HasHDecomposition
      (completeGraph (Fin 3)) := by
  have hcyc : ((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × Fin 2 → Fin 3)).HasHDecomposition
      (cycleGraph 3) := by
    apply hasHDecomposition_cycleGraph_of_embeddings (le_refl 3) k222Emb
    · intro ab r
      rcases ab with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> fin_cases r <;> decide
    · intro ab₁ ab₂ hne r₁ r₂
      rcases ab₁ with ⟨a₁, b₁⟩; rcases ab₂ with ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
      all_goals first
        | exact absurd rfl hne
        | (fin_cases r₁ <;> fin_cases r₂ <;> decide)
    · rintro ⟨p, x⟩ ⟨q, y⟩ hpq
      have hpq' : p ≠ q := hpq
      fin_cases p <;> fin_cases q <;> fin_cases x <;> fin_cases y
      all_goals first
        | exact absurd rfl hpq'
        | (revert hpq'; decide)
  let e3 : cycleGraph 3 ≃g completeGraph (Fin 3) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  exact hcyc.congr Iso.refl e3

private def k224Fun (i : Fin 4) (r : ZMod 5) : Fin 2 ⊕ Fin 2 ⊕ Fin 4 :=
  match i.val, r.val with
  | 0, 0 => .inl 0 | 0, 1 => .inr (.inl 0) | 0, 2 => .inr (.inr 0)
  | 0, 3 => .inl 1 | 0, _ => .inr (.inr 3)
  | 1, 0 => .inl 1 | 1, 1 => .inr (.inl 1) | 1, 2 => .inr (.inr 0)
  | 1, 3 => .inl 0 | 1, _ => .inr (.inr 2)
  | 2, 0 => .inl 0 | 2, 1 => .inr (.inl 1) | 2, 2 => .inr (.inr 2)
  | 2, 3 => .inr (.inl 0) | 2, _ => .inr (.inr 1)
  | _, 0 => .inl 1 | _, 1 => .inr (.inl 0) | _, 2 => .inr (.inr 3)
  | _, 3 => .inr (.inl 1) | _, _ => .inr (.inr 1)

private def k224Emb (i : Fin 4) : ZMod 5 ↪ Fin 2 ⊕ Fin 2 ⊕ Fin 4 where
  toFun := k224Fun i
  inj' := by revert i; decide

private lemma k224_hasHDecomposition_cycle5 :
    (completeTripartiteGraph (Fin 2) (Fin 2) (Fin 4)).HasHDecomposition (cycleGraph 5) := by
  apply hasHDecomposition_cycleGraph_of_embeddings (by omega : 3 ≤ 5) k224Emb
  · intro i r
    fin_cases i <;> fin_cases r <;> trivial
  · intro i j hij r₁ r₂
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (fin_cases r₁ <;> fin_cases r₂ <;> decide)
  · intro u v huv
    rcases u with a | a | a <;> rcases v with b | b | b <;>
      first | exact huv.elim | (fin_cases a <;> fin_cases b <;> decide)

private def k5x2Starter : ZMod 5 → Fin 5 × Fin 2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (3, 0)
  | ⟨4, _⟩ => (1, 1)

private def k5x2Fun : Fin 3 ⊕ Fin 5 → ZMod 5 → Fin 5 × Fin 2
  | .inl ⟨0, _⟩, r => (r, 1)
  | .inl ⟨1, _⟩, r => (r + r, 0)
  | .inl ⟨2, _⟩, r => (r + r, 1)
  | .inr s, r => (s + (k5x2Starter r).1, (k5x2Starter r).2)

private def k5x2Emb (idx : Fin 3 ⊕ Fin 5) : ZMod 5 ↪ Fin 5 × Fin 2 where
  toFun := k5x2Fun idx
  inj' := by
    rcases idx with t | s
    · fin_cases t <;> intro r₁ r₂ h <;> fin_cases r₁ <;> fin_cases r₂ <;>
        first | rfl | exact absurd (congrArg (fun p ↦ p.1.val) h) (by decide)
    · intro r₁ r₂ h
      have h' : k5x2Starter r₁ = k5x2Starter r₂ :=
        Prod.ext (add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
      fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (simp [k5x2Starter] at h')

private lemma k5x2_hasHDecomposition_cycle5 :
    ((completeGraph (Fin 5)).comap (Prod.fst : Fin 5 × Fin 2 → Fin 5)).HasHDecomposition
      (cycleGraph 5) := by
  apply hasHDecomposition_cycleGraph_of_embeddings (by omega : 3 ≤ 5) k5x2Emb
  · rintro (t | s) r
    · fin_cases t <;> fin_cases r <;> decide
    · change s + (k5x2Starter r).1 ≠ s + (k5x2Starter (r + 1)).1
      intro h
      have h' := add_left_cancel h
      fin_cases r <;> revert h' <;> decide
  · intro idx₁ idx₂ hne r₁ r₂ heq
    rcases idx₁ with t₁ | s₁ <;> rcases idx₂ with t₂ | s₂
    · fin_cases t₁ <;> fin_cases t₂
      all_goals first
        | exact absurd rfl hne
        | (revert heq; fin_cases r₁ <;> fin_cases r₂ <;> decide)
    · have hs : ∀ (a : Fin 5),
          s(k5x2Fun (.inl t₁) r₁, k5x2Fun (.inl t₁) (r₁ + 1)) ≠
            s(k5x2Fun (.inr a) r₂, k5x2Fun (.inr a) (r₂ + 1)) := by
        fin_cases t₁ <;> fin_cases r₁ <;> fin_cases r₂ <;> intro a <;> fin_cases a <;> decide
      exact hs s₂ heq
    · have hs : ∀ (a : Fin 5),
          s(k5x2Fun (.inr a) r₁, k5x2Fun (.inr a) (r₁ + 1)) ≠
            s(k5x2Fun (.inl t₂) r₂, k5x2Fun (.inl t₂) (r₂ + 1)) := by
        fin_cases t₂ <;> fin_cases r₁ <;> fin_cases r₂ <;> intro a <;> fin_cases a <;> decide
      exact hs s₁ heq
    · have hsh : s(k5x2Starter r₁, k5x2Starter (r₁ + 1)) =
          s((s₂ - s₁ + (k5x2Starter r₂).1, (k5x2Starter r₂).2),
            (s₂ - s₁ + (k5x2Starter (r₂ + 1)).1, (k5x2Starter (r₂ + 1)).2)) := by
        have h' := congrArg (Sym2.map fun p : Fin 5 × Fin 2 ↦ (p.1 - s₁, p.2)) heq
        simpa [k5x2Emb, k5x2Fun, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'
      have hne' : s₂ - s₁ ≠ 0 := sub_ne_zero.2 fun h ↦ hne (congrArg Sum.inr h.symm)
      revert hsh hne'
      generalize s₂ - s₁ = d
      fin_cases d <;> fin_cases r₁ <;> fin_cases r₂ <;> decide
  · rintro ⟨p, b₁⟩ ⟨q, b₂⟩ hpq
    have hpq' : p ≠ q := hpq
    have hex : ∃ (idx : Fin 3 ⊕ Fin 5) (r : ZMod 5),
        s((0, b₁), (q - p, b₂)) = s(k5x2Fun idx r, k5x2Fun idx (r + 1)) := by
      have hne0 : q - p ≠ 0 := sub_ne_zero.2 hpq'.symm
      revert hne0
      generalize q - p = d
      fin_cases d <;> fin_cases b₁ <;> fin_cases b₂
      all_goals first
        | (intro h; exact absurd rfl h)
        | (intro _; decide)
    rcases hex with ⟨idx, r, hsym⟩
    have hshift := congrArg (Sym2.map fun x : Fin 5 × Fin 2 ↦ (p + x.1, x.2)) hsym
    simp only [Sym2.map_mk, add_zero, add_sub_cancel] at hshift
    let pz : ZMod 5 := p
    rcases idx with t | s
    · fin_cases t
      · refine ⟨.inl 0, pz + r, ?_⟩
        rw [hshift]; simp only [k5x2Emb, Function.Embedding.coeFn_mk, k5x2Fun, pz]
        fin_cases p <;> fin_cases r <;> decide
      · refine ⟨.inl 1, 3 * pz + r, ?_⟩
        rw [hshift]; simp only [k5x2Emb, Function.Embedding.coeFn_mk, k5x2Fun, pz]
        fin_cases p <;> fin_cases r <;> decide
      · refine ⟨.inl 2, 3 * pz + r, ?_⟩
        rw [hshift]; simp only [k5x2Emb, Function.Embedding.coeFn_mk, k5x2Fun, pz]
        fin_cases p <;> fin_cases r <;> decide
    · refine ⟨.inr (p + s), r, ?_⟩
      rw [hshift]; simp [k5x2Emb, k5x2Fun, add_assoc]

/-! ### Derived Multipartite Blocks and `K_{5m} \ K_m` -/

/-- For every odd integer `m ≥ 3`, the complete tripartite graph `K_{2m, 2m, 2m}` admits a
`cycleGraph m`-decomposition. -/
theorem completeTripartite_2m_2m_2m_decomp {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    (completeTripartiteGraph (Fin (2 * m)) (Fin (2 * m)) (Fin (2 * m))).HasHDecomposition
      (cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩
  have hblow : (((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × Fin 2 → Fin 3)).comap
      (Prod.fst : (Fin 3 × Fin 2) × ZMod m → Fin 3 × Fin 2)).HasHDecomposition (cycleGraph m) :=
    hasHDecomposition_comap_fst k222_hasHDecomposition_completeGraph3
      (completeTripartite_odd_cycle_decomp hm_odd hm3)
  have hcard : Fintype.card (Fin 2 × ZMod m) = Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
  let ePart : Fin 2 × ZMod m ≃ Fin (2 * m) := Fintype.equivOfCardEq hcard
  let eG : (((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × Fin 2 → Fin 3)).comap
      (Prod.fst : (Fin 3 × Fin 2) × ZMod m → Fin 3 × Fin 2)) ≃g
      ((completeGraph (Fin 3)).comap (Prod.fst : Fin 3 × Fin (2 * m) → Fin 3)) :=
    { toEquiv := (Equiv.prodAssoc (Fin 3) (Fin 2) (ZMod m)).trans
        ((Equiv.refl (Fin 3)).prodCongr ePart)
      map_rel_iff' := by intro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; rfl }
  exact (hblow.congr eG Iso.refl).congr (completeTripartiteGraphIsoComapFin3 (Fin (2 * m))).symm
    Iso.refl

/-- For every odd integer `m ≥ 5`, the complete tripartite graph `K_{2m, 2m, 4m}` admits a
`cycleGraph m`-decomposition. -/
theorem completeTripartite_2m_2m_4m_decomp {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    (completeTripartiteGraph (Fin (2 * m)) (Fin (2 * m)) (Fin (4 * m))).HasHDecomposition
      (cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩
  have hblow : ((completeTripartiteGraph (Fin 2) (Fin 2) (Fin 4)).comap
      (Prod.fst : (Fin 2 ⊕ Fin 2 ⊕ Fin 4) × ZMod m → Fin 2 ⊕ Fin 2 ⊕ Fin 4)).HasHDecomposition
      (cycleGraph m) :=
    hasHDecomposition_comap_fst k224_hasHDecomposition_cycle5
      (cycleFiveBlowup_odd_cycle_decomp hm_odd hm5)
  have h2 : Fintype.card (Fin 2 × ZMod m) = Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
  have h4 : Fintype.card (Fin 4 × ZMod m) = Fintype.card (Fin (4 * m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
  let e2 : Fin 2 × ZMod m ≃ Fin (2 * m) := Fintype.equivOfCardEq h2
  let e4 : Fin 4 × ZMod m ≃ Fin (4 * m) := Fintype.equivOfCardEq h4
  let eG : ((completeTripartiteGraph (Fin 2) (Fin 2) (Fin 4)).comap
      (Prod.fst : (Fin 2 ⊕ Fin 2 ⊕ Fin 4) × ZMod m → Fin 2 ⊕ Fin 2 ⊕ Fin 4)) ≃g
      completeTripartiteGraph (Fin (2 * m)) (Fin (2 * m)) (Fin (4 * m)) :=
    { toEquiv := ((Equiv.sumProdDistrib (Fin 2) (Fin 2 ⊕ Fin 4) (ZMod m)).trans
        ((Equiv.refl (Fin 2 × ZMod m)).sumCongr
          (Equiv.sumProdDistrib (Fin 2) (Fin 4) (ZMod m)))).trans
        (e2.sumCongr (e2.sumCongr e4))
      map_rel_iff' := by
        intro ⟨u, _⟩ ⟨v, _⟩
        rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;>
          simp [completeTripartiteGraph_adj] }
  exact hblow.congr eG Iso.refl

/-- For every odd integer `m ≥ 5`, the complete `5`-partite graph `K_{2m, 2m, 2m, 2m, 2m}` on
`Fin 5 × Fin (2 * m)` admits a `cycleGraph m`-decomposition. -/
theorem completeFivePartite_2m_decomp {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) :
    ((completeGraph (Fin 5)).comap (Prod.fst : Fin 5 × Fin (2 * m) → Fin 5)).HasHDecomposition
      (cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩
  have hblow : (((completeGraph (Fin 5)).comap (Prod.fst : Fin 5 × Fin 2 → Fin 5)).comap
      (Prod.fst : (Fin 5 × Fin 2) × ZMod m → Fin 5 × Fin 2)).HasHDecomposition (cycleGraph m) :=
    hasHDecomposition_comap_fst k5x2_hasHDecomposition_cycle5
      (cycleFiveBlowup_odd_cycle_decomp hm_odd hm5)
  have h2 : Fintype.card (Fin 2 × ZMod m) = Fintype.card (Fin (2 * m)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
  let e2 : Fin 2 × ZMod m ≃ Fin (2 * m) := Fintype.equivOfCardEq h2
  let eG : (((completeGraph (Fin 5)).comap (Prod.fst : Fin 5 × Fin 2 → Fin 5)).comap
      (Prod.fst : (Fin 5 × Fin 2) × ZMod m → Fin 5 × Fin 2)) ≃g
      ((completeGraph (Fin 5)).comap (Prod.fst : Fin 5 × Fin (2 * m) → Fin 5)) :=
    { toEquiv := (Equiv.prodAssoc (Fin 5) (Fin 2) (ZMod m)).trans
        ((Equiv.refl (Fin 5)).prodCongr e2)
      map_rel_iff' := by intro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; rfl }
  exact hblow.congr eG Iso.refl

/-- For every odd integer `m ≥ 5` and finite sets `H` of size `m` and `B` of size `4 * m`, the
hole graph `K_{H ⊔ B} \ K_H` (isomorphic to `K_{5m} \ K_m`) admits a
`cycleGraph m`-decomposition. -/
theorem completeGraph_5m_sdiff_m_decomp {H B : Type*} [Fintype H] [Fintype B] {m : ℕ}
    (hm_odd : Odd m) (hm5 : 5 ≤ m) (hH : Fintype.card H = m) (hB : Fintype.card B = 4 * m) :
    (completeGraphHole H B).HasHDecomposition (cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩
  have hK5 : (completeGraph (Fin 5)).HasHDecomposition (cycleGraph 5) := by
    have hw := walecki_odd_hasHDecomposition (V := Fin 5)
      (by rw [Fintype.card_fin]; exact ⟨2, rfl⟩) (by rw [Fintype.card_fin]; omega)
    rwa [Fintype.card_fin] at hw
  have hcross : ((completeGraph (Fin 5)).comap
      (Prod.fst : Fin 5 × ZMod m → Fin 5)).HasHDecomposition (cycleGraph m) :=
    hasHDecomposition_comap_fst hK5 (cycleFiveBlowup_odd_cycle_decomp hm_odd hm5)
  have hKm : (completeGraph (ZMod m)).HasHDecomposition (cycleGraph m) := by
    have hw := walecki_odd_hasHDecomposition (V := ZMod m)
      (by rw [ZMod.card]; exact hm_odd) (by rw [ZMod.card]; omega)
    rwa [ZMod.card] at hw
  let embPart : Fin 4 → ZMod m ↪ Fin 5 × ZMod m := fun j ↦
    { toFun := fun x ↦ (j.succ, x)
      inj' := fun _ _ h ↦ (Prod.mk.inj h).2 }
  let piece : Option (Fin 4) → SimpleGraph (Fin 5 × ZMod m)
    | none => (completeGraph (Fin 5)).comap Prod.fst
    | some j => (completeGraph (ZMod m)).map (embPart j)
  have hsup_decomp : (⨆ o ∈ (Finset.univ : Finset (Option (Fin 4))), piece o).HasHDecomposition
      (cycleGraph m) := by
    apply hasHDecomposition_biSup_of_pairwiseDisjoint
    · intro o₁ _ o₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_iff_inf_le]
      intro ⟨p, x⟩ ⟨q, y⟩ ⟨h1, h2⟩
      rcases o₁ with _ | j₁ <;> rcases o₂ with _ | j₂
      · exact absurd rfl hne
      · simp only [piece, map_adj, embPart] at h1 h2
        rcases h2 with ⟨_, _, _, h2a, h2b⟩
        exact h1 ((Prod.mk.inj h2a).1.symm.trans (Prod.mk.inj h2b).1)
      · simp only [piece, map_adj, embPart] at h1 h2
        rcases h1 with ⟨_, _, _, h1a, h1b⟩
        exact h2 ((Prod.mk.inj h1a).1.symm.trans (Prod.mk.inj h1b).1)
      · simp only [piece, map_adj, embPart] at h1 h2
        rcases h1 with ⟨_, _, _, h1a, _⟩
        rcases h2 with ⟨_, _, _, h2a, _⟩
        exact hne (congrArg some (Fin.succ_injective _
          ((Prod.mk.inj h1a).1.trans (Prod.mk.inj h2a).1.symm)))
    · rintro (_ | j) _
      · exact hcross
      · exact hasHDecomposition_map_embedding (embPart j) hKm
  have hcardH : Fintype.card (ZMod m) = Fintype.card H := by rw [ZMod.card, hH]
  have hcardB : Fintype.card (Fin 4 × ZMod m) = Fintype.card B := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, hB]
  let eH : ZMod m ≃ H := Fintype.equivOfCardEq hcardH
  let eB : Fin 4 × ZMod m ≃ B := Fintype.equivOfCardEq hcardB
  let eV : Fin 5 × ZMod m ≃ H ⊕ B :=
    { toFun := fun ⟨p, x⟩ ↦ if hp : p = 0 then .inl (eH x) else .inr (eB (p.pred hp, x))
      invFun := fun
        | .inl h => (0, eH.symm h)
        | .inr b => ((eB.symm b).1.succ, (eB.symm b).2)
      left_inv := fun ⟨p, x⟩ ↦ by
        by_cases hp : p = 0
        · subst hp; simp
        · simp [hp, Fin.succ_pred]
      right_inv := by
        rintro (h | b)
        · simp
        · simp [Fin.succ_ne_zero] }
  let eG : (⨆ o ∈ (Finset.univ : Finset (Option (Fin 4))), piece o) ≃g completeGraphHole H B :=
    { toEquiv := eV
      map_rel_iff' := by
        intro ⟨p, x⟩ ⟨q, y⟩
        simp only [iSup_adj, Finset.mem_univ, exists_const]
        have hpred : ∀ (i : Fin 5) (hi : i ≠ 0), (i.pred hi).succ = i := fun i hi ↦
          Fin.succ_pred i hi
        by_cases hp : p = 0 <;> by_cases hq : q = 0
        · subst hp; subst hq
          simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte, completeGraphHole_adj, false_iff, not_exists]
          rintro (_ | j) h
          · exact h rfl
          · simp only [piece, map_adj, embPart] at h
            rcases h with ⟨_, _, _, h1, _⟩
            exact Fin.succ_ne_zero j (Prod.mk.inj h1).1
        · subst hp
          simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte, hq, completeGraphHole_adj, true_iff]
          exact ⟨none, Ne.symm hq⟩
        · subst hq
          simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte, hp, completeGraphHole_adj, true_iff]
          exact ⟨none, hp⟩
        · simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte, hp, hq, completeGraphHole_adj, ne_eq,
            EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
          constructor
          · intro h
            by_cases hpq : p = q
            · subst hpq
              refine ⟨some (p.pred hp), ?_⟩
              simp only [piece, map_adj, embPart]
              refine ⟨x, y, fun hxy ↦ h ⟨rfl, hxy⟩, Prod.ext (hpred p hp) rfl,
                Prod.ext (hpred p hp) rfl⟩
            · exact ⟨none, hpq⟩
          · rintro ⟨_ | j, hj⟩ ⟨hpr, rfl⟩
            · exact hj (by rw [← hpred p hp, ← hpred q hq, hpr])
            · simp only [piece, map_adj, embPart] at hj
              rcases hj with ⟨a, b, hab, h1, h2⟩
              exact hab ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm) }
  exact hsup_decomp.congr eG Iso.refl

private def latinBlockSize (m r t : ℕ) (k : ZMod t) : ℕ :=
  if k.val < r then 4 * m else 2 * m

private lemma sum_latinBlockSize {m r t : ℕ} [NeZero t] (ht : 2 ≤ t) (hr : r ≤ 2) :
    ∑ k : ZMod t, latinBlockSize m r t k = 2 * (t + r) * m := by
  have hsplit : ∀ k : ZMod t,
      latinBlockSize m r t k = 2 * m + if k.val < r then 2 * m else 0 := fun k ↦ by
    unfold latinBlockSize; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun k : ZMod t ↦ k.val < r).card = r := by
    let e : Fin r ≃ {k : ZMod t // k.val < r} :=
      { toFun := fun i ↦ ⟨(i.val : ZMod t), by
          rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega)]; exact i.isLt⟩
        invFun := fun k ↦ ⟨k.val.val, k.property⟩
        left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt (by have := i.isLt; omega))
        right_inv := fun k ↦ Subtype.ext (ZMod.natCast_zmod_val k.val) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
  rw [hfilt]; ring

/-- **Latin-square tripartite decomposition**: for every odd integer `m ≥ 5`, `t ≥ 2`, and `r ≤ 2`,
the complete tripartite graph `K_{2tm, 2tm, 2(t+r)m}` admits a `cycleGraph m`-decomposition. -/
theorem completeTripartite_latin_decomp {m t r : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m)
    (ht : 2 ≤ t) (hr : r ≤ 2) :
    (completeTripartiteGraph (Fin (2 * t * m)) (Fin (2 * t * m))
      (Fin (2 * (t + r) * m))).HasHDecomposition (cycleGraph m) := by
  have : NeZero t := ⟨by omega⟩
  let A := ZMod t × Fin (2 * m)
  let B := ZMod t × Fin (2 * m)
  let C := Σ k : ZMod t, Fin (latinBlockSize m r t k)
  let emb : (ij : ZMod t × ZMod t) →
      (Fin (2 * m) ⊕ Fin (2 * m) ⊕ Fin (latinBlockSize m r t (ij.1 + ij.2))) ↪ A ⊕ B ⊕ C :=
    fun ⟨i, j⟩ ↦
      { toFun := fun
          | .inl x => .inl (i, x)
          | .inr (.inl y) => .inr (.inl (j, y))
          | .inr (.inr z) => .inr (.inr ⟨i + j, z⟩)
        inj' := fun u v h ↦ by
          rcases u with x₁ | y₁ | z₁ <;> rcases v with x₂ | y₂ | z₂
          · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj h)).2
          · cases h
          · cases h
          · cases h
          · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
          · cases h
          · cases h
          · cases h
          · exact congrArg (Sum.inr ∘ Sum.inr)
              (eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj (Sum.inr.inj h))).2) }
  have hemb_inl : ∀ (i j : ZMod t) (x : Fin (2 * m)), emb (i, j) (.inl x) = .inl (i, x) :=
    fun _ _ _ ↦ rfl
  have hemb_inrl : ∀ (i j : ZMod t) (y : Fin (2 * m)),
      emb (i, j) (.inr (.inl y)) = .inr (.inl (j, y)) := fun _ _ _ ↦ rfl
  have hemb_inrr : ∀ (i j : ZMod t) (z : Fin (latinBlockSize m r t (i + j))),
      emb (i, j) (.inr (.inr z)) = .inr (.inr ⟨i + j, z⟩) := fun _ _ _ ↦ rfl
  let piece : ZMod t × ZMod t → SimpleGraph (A ⊕ B ⊕ C) := fun ij ↦
    (completeTripartiteGraph (Fin (2 * m)) (Fin (2 * m))
      (Fin (latinBlockSize m r t (ij.1 + ij.2)))).map (emb ij)
  have hsigma : ∀ {k₁ k₂ : ZMod t} (hk : k₁ = k₂) (z : Fin (latinBlockSize m r t k₂)),
      (⟨k₁, finCongr (by rw [hk]) z⟩ : C) = ⟨k₂, z⟩ := by
    intro k₁ k₂ hk z; subst hk; rfl
  have hsup : completeTripartiteGraph A B C =
      ⨆ ij ∈ (Finset.univ : Finset (ZMod t × ZMod t)), piece ij := by
    ext u v
    simp only [iSup_adj, Finset.mem_univ, exists_const, piece, map_adj]
    constructor
    · intro huv
      rcases u with ⟨i, x⟩ | ⟨j, y⟩ | ⟨k, z⟩ <;> rcases v with ⟨i', x'⟩ | ⟨j', y'⟩ | ⟨k', z'⟩
      · exact huv.elim
      · exact ⟨(i, j'), .inl x, .inr (.inl y'), trivial, rfl, rfl⟩
      · refine ⟨(i, k' - i), .inl x, .inr (.inr (finCongr (by congr 1; ring) z')), trivial,
          rfl, ?_⟩
        rw [hemb_inrr]; exact congrArg (Sum.inr ∘ Sum.inr) (hsigma (by ring) z')
      · exact ⟨(i', j), .inr (.inl y), .inl x', trivial, rfl, rfl⟩
      · exact huv.elim
      · refine ⟨(k' - j, j), .inr (.inl y), .inr (.inr (finCongr (by congr 1; ring) z')), trivial,
          rfl, ?_⟩
        rw [hemb_inrr]; exact congrArg (Sum.inr ∘ Sum.inr) (hsigma (by ring) z')
      · refine ⟨(i', k - i'), .inr (.inr (finCongr (by congr 1; ring) z)), .inl x', trivial,
          ?_, rfl⟩
        rw [hemb_inrr]; exact congrArg (Sum.inr ∘ Sum.inr) (hsigma (by ring) z)
      · refine ⟨(k - j', j'), .inr (.inr (finCongr (by congr 1; ring) z)), .inr (.inl y'), trivial,
          ?_, rfl⟩
        rw [hemb_inrr]; exact congrArg (Sum.inr ∘ Sum.inr) (hsigma (by ring) z)
      · exact huv.elim
    · rintro ⟨⟨i, j⟩, a, b, hab, rfl, rfl⟩
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> exact hab
  have hdecomp : (completeTripartiteGraph A B C).HasHDecomposition (cycleGraph m) := by
    rw [hsup]
    apply hasHDecomposition_biSup_of_pairwiseDisjoint
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_iff_inf_le]
      intro u v ⟨h1, h2⟩
      simp only [piece, map_adj] at h1 h2
      rcases h1 with ⟨a₁, b₁, hab₁, rfl, rfl⟩
      rcases h2 with ⟨a₂, b₂, hab₂, hu, hv⟩
      rcases a₁ with _ | _ | _ <;> rcases b₁ with _ | _ | _
      all_goals try exact hab₁.elim
      all_goals
        rcases a₂ with _ | _ | _ <;> rcases b₂ with _ | _ | _
        all_goals
          simp only [hemb_inl, hemb_inrl, hemb_inrr] at hu hv
          try (cases hu; done)
          try (cases hv; done)
      · exact hne (Prod.ext (Prod.mk.inj (Sum.inl.inj hu)).1.symm
          (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hv))).1.symm)
      · have hi : i₁ = i₂ := (Prod.mk.inj (Sum.inl.inj hu)).1.symm
        have hk : i₁ + j₁ = i₂ + j₂ := (Sigma.ext_iff.1 (Sum.inr.inj (Sum.inr.inj hv))).1.symm
        exact hne (Prod.ext hi (by linear_combination hk - hi))
      · exact hne (Prod.ext (Prod.mk.inj (Sum.inl.inj hv)).1.symm
          (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hu))).1.symm)
      · have hj : j₁ = j₂ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hu))).1.symm
        have hk : i₁ + j₁ = i₂ + j₂ := (Sigma.ext_iff.1 (Sum.inr.inj (Sum.inr.inj hv))).1.symm
        exact hne (Prod.ext (by linear_combination hk - hj) hj)
      · have hi : i₁ = i₂ := (Prod.mk.inj (Sum.inl.inj hv)).1.symm
        have hk : i₁ + j₁ = i₂ + j₂ := (Sigma.ext_iff.1 (Sum.inr.inj (Sum.inr.inj hu))).1.symm
        exact hne (Prod.ext hi (by linear_combination hk - hi))
      · have hj : j₁ = j₂ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hv))).1.symm
        have hk : i₁ + j₁ = i₂ + j₂ := (Sigma.ext_iff.1 (Sum.inr.inj (Sum.inr.inj hu))).1.symm
        exact hne (Prod.ext (by linear_combination hk - hj) hj)
    · intro ⟨i, j⟩ _
      apply hasHDecomposition_map_embedding (emb (i, j))
      by_cases hlt : (i + j).val < r
      · have hsize : latinBlockSize m r t (i + j) = 4 * m := by
          unfold latinBlockSize; simp [hlt]
        exact (completeTripartite_2m_2m_4m_decomp hm_odd hm5).congr
          (completeTripartiteGraphCongr (Equiv.refl _) (Equiv.refl _) (finCongr hsize.symm))
          Iso.refl
      · have hsize : latinBlockSize m r t (i + j) = 2 * m := by
          unfold latinBlockSize; simp [hlt]
        exact (completeTripartite_2m_2m_2m_decomp hm_odd (by omega)).congr
          (completeTripartiteGraphCongr (Equiv.refl _) (Equiv.refl _) (finCongr hsize.symm))
          Iso.refl
  have hcardA : Fintype.card A = Fintype.card (Fin (2 * t * m)) := by
    simp only [A, Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring
  have hcardC : Fintype.card C = Fintype.card (Fin (2 * (t + r) * m)) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_latinBlockSize ht hr
  exact hdecomp.congr (completeTripartiteGraphCongr (Fintype.equivOfCardEq hcardA)
    (Fintype.equivOfCardEq hcardA) (Fintype.equivOfCardEq hcardC)) Iso.refl

/-! ### Strong Inductive Reduction of `K_{x + 2km} \ K_x` -/

private lemma completeGraphHole_tripartite_decomp {H U₁ U₂ U₃ W : Type*} {C : SimpleGraph W}
    (h1 : (completeGraphHole H U₁).HasHDecomposition C)
    (h2 : (completeGraphHole H U₂).HasHDecomposition C)
    (h3 : (completeGraphHole H U₃).HasHDecomposition C)
    (htri : (completeTripartiteGraph U₁ U₂ U₃).HasHDecomposition C) :
    (completeGraphHole H (U₁ ⊕ U₂ ⊕ U₃)).HasHDecomposition C := by
  let e1 : H ⊕ U₁ ↪ H ⊕ (U₁ ⊕ U₂ ⊕ U₃) :=
    ⟨Sum.map id Sum.inl, Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩⟩
  let e2 : H ⊕ U₂ ↪ H ⊕ (U₁ ⊕ U₂ ⊕ U₃) :=
    ⟨Sum.map id (Sum.inr ∘ Sum.inl),
      Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective.comp Sum.inl_injective⟩⟩
  let e3 : H ⊕ U₃ ↪ H ⊕ (U₁ ⊕ U₂ ⊕ U₃) :=
    ⟨Sum.map id (Sum.inr ∘ Sum.inr),
      Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective.comp Sum.inr_injective⟩⟩
  let G1 := (completeGraphHole H U₁).map e1
  let G2 := (completeGraphHole H U₂).map e2
  let G3 := (completeGraphHole H U₃).map e3
  let G4 : SimpleGraph (H ⊕ (U₁ ⊕ U₂ ⊕ U₃)) :=
    (completeTripartiteGraph U₁ U₂ U₃).map Function.Embedding.inr
  have hdisj12 : Disjoint G1 G2 := by
    rw [disjoint_iff_inf_le]; intro u v ⟨ha, hb⟩
    simp only [G1, G2, map_adj] at ha hb
    rcases ha with ⟨a₁, b₁, hab₁, rfl, rfl⟩; rcases hb with ⟨a₂, b₂, hab₂, hu, hv⟩
    rcases a₁ with _ | _ <;> rcases b₁ with _ | _ <;>
      rcases a₂ with _ | _ <;> rcases b₂ with _ | _ <;>
      simp [e1, e2, completeGraphHole_adj] at hab₁ hab₂ hu hv
  have hdisj123 : Disjoint (G1 ⊔ G2) G3 := by
    rw [disjoint_iff_inf_le]; intro u v ⟨ha, hb⟩
    simp only [sup_adj, G1, G2, G3, map_adj] at ha hb
    rcases hb with ⟨a₂, b₂, hab₂, hu, hv⟩
    rcases ha with ⟨a₁, b₁, hab₁, rfl, rfl⟩ | ⟨a₁, b₁, hab₁, rfl, rfl⟩
    all_goals rcases a₁ with _ | _ <;> rcases b₁ with _ | _ <;>
      rcases a₂ with _ | _ <;> rcases b₂ with _ | _ <;>
      simp [e1, e2, e3, completeGraphHole_adj] at hab₁ hab₂ hu hv
  have hdisj1234 : Disjoint ((G1 ⊔ G2) ⊔ G3) G4 := by
    rw [disjoint_iff_inf_le]; intro u v ⟨ha, hb⟩
    simp only [G4, map_adj] at hb; rcases hb with ⟨a₄, b₄, hab₄, rfl, rfl⟩
    simp only [sup_adj, G1, G2, G3, map_adj] at ha
    rcases ha with (⟨a₁, b₁, hab₁, hu, hv⟩ | ⟨a₁, b₁, hab₁, hu, hv⟩) | ⟨a₁, b₁, hab₁, hu, hv⟩
    all_goals rcases a₁ with _ | _ <;> rcases b₁ with _ | _ <;>
      rcases a₄ with _ | _ | _ <;> rcases b₄ with _ | _ | _ <;>
      simp [e1, e2, e3, completeGraphHole_adj, completeTripartiteGraph_adj] at hab₁ hab₄ hu hv
  have heq : completeGraphHole H (U₁ ⊕ U₂ ⊕ U₃) = ((G1 ⊔ G2) ⊔ G3) ⊔ G4 := by
    ext u v
    simp only [sup_adj, G1, G2, G3, G4, map_adj]
    rcases u with h₁ | u₁ | u₂ | u₃ <;> rcases v with h₂ | v₁ | v₂ | v₃
    · simp only [completeGraphHole_adj, false_iff, not_or, not_exists, not_and]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro a b hab ha hb; rcases a with _ | _ <;> rcases b with _ | _ <;> simp [e1] at hab ha hb
      · intro a b hab ha hb; rcases a with _ | _ <;> rcases b with _ | _ <;> simp [e2] at hab ha hb
      · intro a b hab ha hb; rcases a with _ | _ <;> rcases b with _ | _ <;> simp [e3] at hab ha hb
      · intro a b _ ha; simp at ha
    · exact iff_of_true (by simp) (Or.inl (Or.inl (Or.inl ⟨.inl h₁, .inr v₁, by simp, rfl, rfl⟩)))
    · exact iff_of_true (by simp) (Or.inl (Or.inl (Or.inr ⟨.inl h₁, .inr v₂, by simp, rfl, rfl⟩)))
    · exact iff_of_true (by simp) (Or.inl (Or.inr ⟨.inl h₁, .inr v₃, by simp, rfl, rfl⟩))
    · exact iff_of_true (by simp) (Or.inl (Or.inl (Or.inl ⟨.inr u₁, .inl h₂, by simp, rfl, rfl⟩)))
    · simp only [completeGraphHole_adj, ne_eq, Sum.inl.injEq]
      refine ⟨fun hne ↦ Or.inl (Or.inl (Or.inl ⟨.inr u₁, .inr v₁, hne, rfl, rfl⟩)), ?_⟩
      rintro (((⟨a, b, hab, ha, hb⟩ | ⟨a, b, _, ha, _⟩) | ⟨a, b, _, ha, _⟩) |
        ⟨a, b, hab, ha, hb⟩)
      · rcases a with _ | a <;> rcases b with _ | b
        all_goals simp only [e1, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr] at ha hb
        all_goals try (cases ha; done)
        all_goals try (cases hb; done)
        exact (Sum.inl.inj (Sum.inr.inj ha) ▸ Sum.inl.inj (Sum.inr.inj hb) ▸ hab)
      · rcases a with _ | a <;> simp [e2] at ha
      · rcases a with _ | a <;> simp [e3] at ha
      · rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
          simp [completeTripartiteGraph_adj] at hab ha hb
    · exact ⟨fun _ ↦ Or.inr ⟨.inl u₁, .inr (.inl v₂), trivial, rfl, rfl⟩,
        fun _ ↦ by simp [completeGraphHole_adj]⟩
    · exact ⟨fun _ ↦ Or.inr ⟨.inl u₁, .inr (.inr v₃), trivial, rfl, rfl⟩,
        fun _ ↦ by simp [completeGraphHole_adj]⟩
    · exact iff_of_true (by simp) (Or.inl (Or.inl (Or.inr ⟨.inr u₂, .inl h₂, by simp, rfl, rfl⟩)))
    · exact ⟨fun _ ↦ Or.inr ⟨.inr (.inl u₂), .inl v₁, trivial, rfl, rfl⟩,
        fun _ ↦ by simp [completeGraphHole_adj]⟩
    · simp only [completeGraphHole_adj, ne_eq, Sum.inr.injEq, Sum.inl.injEq]
      refine ⟨fun hne ↦ Or.inl (Or.inl (Or.inr ⟨.inr u₂, .inr v₂, hne, rfl, rfl⟩)), ?_⟩
      rintro (((⟨a, b, _, ha, _⟩ | ⟨a, b, hab, ha, hb⟩) | ⟨a, b, _, ha, _⟩) |
        ⟨a, b, hab, ha, hb⟩)
      · rcases a with _ | a <;> simp [e1] at ha
      · rcases a with _ | a <;> rcases b with _ | b
        all_goals simp only [e2, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr] at ha hb
        all_goals try (cases ha; done)
        all_goals try (cases hb; done)
        exact (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ha)) ▸
          Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hb)) ▸ hab)
      · rcases a with _ | a <;> simp [e3] at ha
      · rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
          simp [completeTripartiteGraph_adj] at hab ha hb
    · exact ⟨fun _ ↦ Or.inr ⟨.inr (.inl u₂), .inr (.inr v₃), trivial, rfl, rfl⟩,
        fun _ ↦ by simp [completeGraphHole_adj]⟩
    · exact iff_of_true (by simp) (Or.inl (Or.inr ⟨.inr u₃, .inl h₂, by simp, rfl, rfl⟩))
    · exact ⟨fun _ ↦ Or.inr ⟨.inr (.inr u₃), .inl v₁, trivial, rfl, rfl⟩,
        fun _ ↦ by simp [completeGraphHole_adj]⟩
    · exact ⟨fun _ ↦ Or.inr ⟨.inr (.inr u₃), .inr (.inl v₂), trivial, rfl, rfl⟩,
        fun _ ↦ by simp [completeGraphHole_adj]⟩
    · simp only [completeGraphHole_adj, ne_eq, Sum.inr.injEq]
      refine ⟨fun hne ↦ Or.inl (Or.inr ⟨.inr u₃, .inr v₃, hne, rfl, rfl⟩), ?_⟩
      rintro (((⟨a, b, _, ha, _⟩ | ⟨a, b, _, ha, _⟩) | ⟨a, b, hab, ha, hb⟩) |
        ⟨a, b, hab, ha, hb⟩)
      · rcases a with _ | a <;> simp [e1] at ha
      · rcases a with _ | a <;> simp [e2] at ha
      · rcases a with _ | a <;> rcases b with _ | b
        all_goals simp only [e3, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr] at ha hb
        all_goals try (cases ha; done)
        all_goals try (cases hb; done)
        exact (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj ha)) ▸
          Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hb)) ▸ hab)
      · rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
          simp [completeTripartiteGraph_adj] at hab ha hb
  rw [heq]
  exact hasHDecomposition_sup_of_disjoint hdisj1234
    (hasHDecomposition_sup_of_disjoint hdisj123
      (hasHDecomposition_sup_of_disjoint hdisj12
        (hasHDecomposition_map_embedding e1 h1)
        (hasHDecomposition_map_embedding e2 h2))
      (hasHDecomposition_map_embedding e3 h3))
    (hasHDecomposition_map_embedding Function.Embedding.inr htri)

private lemma completeGraphHole_equipartite_decomp {ι H U W : Type*} [Finite ι]
    {C : SimpleGraph W}
    (hpart : (completeGraphHole H U).HasHDecomposition C)
    (hcross : ((completeGraph ι).comap (Prod.fst : ι × U → ι)).HasHDecomposition C) :
    (completeGraphHole H (ι × U)).HasHDecomposition C := by
  let : Fintype ι := Fintype.ofFinite ι
  let emb : ι → (H ⊕ U) ↪ (H ⊕ ι × U) := fun i ↦
    { toFun := Sum.map id (fun u ↦ (i, u))
      inj' := Sum.map_injective.2 ⟨Function.injective_id, fun _ _ h ↦ (Prod.mk.inj h).2⟩ }
  let piece : Option ι → SimpleGraph (H ⊕ ι × U)
    | none => ((completeGraph ι).comap (Prod.fst : ι × U → ι)).map Function.Embedding.inr
    | some i => (completeGraphHole H U).map (emb i)
  have heq : completeGraphHole H (ι × U) =
      ⨆ o ∈ (Finset.univ : Finset (Option ι)), piece o := by
    ext u v
    simp only [iSup_adj, Finset.mem_univ, exists_const]
    rcases u with h₁ | ⟨i, x⟩ <;> rcases v with h₂ | ⟨j, y⟩
    · simp only [completeGraphHole_adj, false_iff, not_exists]
      rintro (_ | k) hk
      · simp only [piece, map_adj] at hk; rcases hk with ⟨_, _, _, ha, _⟩; simp at ha
      · simp only [piece, map_adj] at hk; rcases hk with ⟨a, b, hab, ha, hb⟩
        rcases a with _ | _ <;> rcases b with _ | _ <;>
          simp [emb, completeGraphHole_adj] at hab ha hb
    · simp only [completeGraphHole_adj, true_iff]
      exact ⟨some j, by
        simp only [piece, map_adj, completeGraphHole_adj]
        exact ⟨.inl h₁, .inr y, trivial, rfl, rfl⟩⟩
    · simp only [completeGraphHole_adj, true_iff]
      exact ⟨some i, by
        simp only [piece, map_adj, completeGraphHole_adj]
        exact ⟨.inr x, .inl h₂, trivial, rfl, rfl⟩⟩
    · simp only [completeGraphHole_adj, ne_eq, Prod.mk.injEq]
      constructor
      · intro hne
        by_cases hij : i = j
        · subst hij
          refine ⟨some i, ?_⟩
          simp only [piece, map_adj, completeGraphHole_adj]
          exact ⟨.inr x, .inr y, fun hxy ↦ hne ⟨rfl, hxy⟩, rfl, rfl⟩
        · refine ⟨none, ?_⟩
          simp only [piece, map_adj]
          exact ⟨(i, x), (j, y), hij, rfl, rfl⟩
      · rintro ⟨_ | k, hk⟩ ⟨rfl, rfl⟩
        · simp only [piece, map_adj] at hk; rcases hk with ⟨a, b, hab, ha, hb⟩
          rw [Sum.inr.inj ha, Sum.inr.inj hb] at hab; exact hab rfl
        · simp only [piece, map_adj] at hk; rcases hk with ⟨a, b, hab, ha, hb⟩
          rcases a with _ | a <;> rcases b with _ | b
          all_goals simp only [emb, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr] at ha hb
          all_goals try (cases ha; done)
          all_goals try (cases hb; done)
          exact (completeGraphHole_adj.1 hab)
            ((Prod.mk.inj (Sum.inr.inj ha)).2.trans (Prod.mk.inj (Sum.inr.inj hb)).2.symm)
  rw [heq]
  apply hasHDecomposition_biSup_of_pairwiseDisjoint
  · intro o₁ _ o₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_iff_inf_le]
    intro u v ⟨h1, h2⟩
    rcases o₁ with _ | i₁ <;> rcases o₂ with _ | i₂
    · exact absurd rfl hne
    · simp only [piece, map_adj] at h1 h2
      rcases h1 with ⟨a₁, b₁, hab₁, rfl, rfl⟩; rcases h2 with ⟨a₂, b₂, hab₂, hu, hv⟩
      rcases a₂ with _ | a₂ <;> rcases b₂ with _ | b₂
      all_goals simp only [emb, Function.Embedding.coeFn_mk, Function.Embedding.inr_apply,
        Sum.map_inl, Sum.map_inr] at hu hv
      all_goals try (cases hu; done)
      all_goals try (cases hv; done)
      have ha1 : a₁.1 = i₂ := (congrArg Prod.fst (Sum.inr.inj hu)).symm
      have hb1 : i₂ = b₁.1 := congrArg Prod.fst (Sum.inr.inj hv)
      exact hab₁ (ha1.trans hb1)
    · simp only [piece, map_adj] at h1 h2
      rcases h2 with ⟨a₂, b₂, hab₂, rfl, rfl⟩; rcases h1 with ⟨a₁, b₁, hab₁, hu, hv⟩
      rcases a₁ with _ | a₁ <;> rcases b₁ with _ | b₁
      all_goals simp only [emb, Function.Embedding.coeFn_mk, Function.Embedding.inr_apply,
        Sum.map_inl, Sum.map_inr] at hu hv
      all_goals try (cases hu; done)
      all_goals try (cases hv; done)
      have ha2 : a₂.1 = i₁ := (congrArg Prod.fst (Sum.inr.inj hu)).symm
      have hb2 : i₁ = b₂.1 := congrArg Prod.fst (Sum.inr.inj hv)
      exact hab₂ (ha2.trans hb2)
    · simp only [piece, map_adj] at h1 h2
      rcases h1 with ⟨a₁, b₁, hab₁, rfl, rfl⟩; rcases h2 with ⟨a₂, b₂, hab₂, hu, hv⟩
      rcases a₁ with _ | a₁ <;> rcases b₁ with _ | b₁
      · exact False.elim (completeGraphHole_adj.1 hab₁)
      all_goals
        rcases a₂ with _ | a₂ <;> rcases b₂ with _ | b₂
        all_goals simp only [emb, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr] at hu hv
        all_goals try (cases hu; done)
        all_goals try (cases hv; done)
      · exact hne (congrArg some (Prod.mk.inj (Sum.inr.inj hv)).1.symm)
      · exact hne (congrArg some (Prod.mk.inj (Sum.inr.inj hu)).1.symm)
      · exact hne (congrArg some (Prod.mk.inj (Sum.inr.inj hu)).1.symm)
  · rintro (_ | i) _
    · exact hasHDecomposition_map_embedding Function.Embedding.inr hcross
    · exact hasHDecomposition_map_embedding (emb i) hpart

/-- **Strong inductive reduction of `K_{x + 2km} \ K_x`**: for every odd integer `m ≥ 5` and
integer `x`, if both `K_{x + 2m} \ K_x` and `K_{x + 4m} \ K_x` admit `cycleGraph m`-decompositions,
then `K_{x + 2km} \ K_x` admits a `cycleGraph m`-decomposition for every `k ≥ 1`. -/
theorem odd_hole_decomp_of_one_two {m x k : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) (hk : 1 ≤ k)
    (h1 : (completeGraphHole (Fin x) (Fin (2 * m))).HasHDecomposition (cycleGraph m))
    (h2 : (completeGraphHole (Fin x) (Fin (4 * m))).HasHDecomposition (cycleGraph m)) :
    (completeGraphHole (Fin x) (Fin (2 * k * m))).HasHDecomposition (cycleGraph m) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simpa using h1
    · by_cases hk2 : k = 2
      · subst hk2; simpa [show 2 * 2 * m = 4 * m by ring] using h2
      · by_cases hk3 : k = 3
        · subst hk3
          have hcard : Fintype.card (Fin (2 * m) ⊕ Fin (2 * m) ⊕ Fin (2 * m)) =
              Fintype.card (Fin (2 * 3 * m)) := by simp; ring
          exact (completeGraphHole_tripartite_decomp h1 h1 h1
            (completeTripartite_2m_2m_2m_decomp hm_odd (by omega))).congr
            (completeGraphHoleCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard)) Iso.refl
        · by_cases hk4 : k = 4
          · subst hk4
            have hcard : Fintype.card (Fin (2 * m) ⊕ Fin (2 * m) ⊕ Fin (4 * m)) =
                Fintype.card (Fin (2 * 4 * m)) := by simp; ring
            exact (completeGraphHole_tripartite_decomp h1 h1 h2
              (completeTripartite_2m_2m_4m_decomp hm_odd hm5)).congr
              (completeGraphHoleCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard)) Iso.refl
          · by_cases hk5 : k = 5
            · subst hk5
              have hcard : Fintype.card (Fin 5 × Fin (2 * m)) =
                  Fintype.card (Fin (2 * 5 * m)) := by simp; ring
              exact (completeGraphHole_equipartite_decomp h1
                (completeFivePartite_2m_decomp hm_odd hm5)).congr
                (completeGraphHoleCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard)) Iso.refl
            · let t := k / 3
              let r := k % 3
              have ht2 : 2 ≤ t := by dsimp [t]; omega
              have hr2 : r ≤ 2 := by dsimp [r]; omega
              have htr : 3 * t + r = k := by dsimp [t, r]; omega
              have hpt := ih t (by dsimp [t]; omega) (by omega)
              have hptr := ih (t + r) (by dsimp [t, r]; omega) (by omega)
              have hcard : Fintype.card
                  (Fin (2 * t * m) ⊕ Fin (2 * t * m) ⊕ Fin (2 * (t + r) * m)) =
                  Fintype.card (Fin (2 * k * m)) := by
                simp only [Fintype.card_sum, Fintype.card_fin]
                calc 2 * t * m + (2 * t * m + 2 * (t + r) * m)
                    = 2 * (3 * t + r) * m := by ring
                  _ = 2 * k * m := by rw [htr]
              exact (completeGraphHole_tripartite_decomp hpt hpt hptr
                (completeTripartite_latin_decomp hm_odd hm5 ht2 hr2)).congr
                (completeGraphHoleCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard)) Iso.refl

end PaperLib.SimpleGraph
