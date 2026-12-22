module

public import PaperLib.Combinatorics.SimpleGraph.RainbowVertexConnection
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq

/-!
# Rainbow Vertex Connection Number of Cycles

This module determines the rainbow vertex connection number $\mathrm{rvc}(C_n)$ of the cycle
graph `SimpleGraph.cycleGraph n` for every $n \ge 3$ (X. Li and S. Liu, *Discrete Applied
Mathematics* 173 (2014), 62–69), proved under standard Lean axioms:

1. **Cyclic walk primitives and simple-path dichotomy**: constructs the forward and backward
   cyclic walks `SimpleGraph.walkCycleForward` and `SimpleGraph.walkCycleBackward`, characterizes
   their lengths, vertices, internal vertices, and simplicity (`k < n`), classifies every simple
   path between distinct vertices on $C_n$ into one of the two complementary cyclic arcs
   (`SimpleGraph.cycleGraph_path_dichotomy`), and records the cycle diameter
   `SimpleGraph.cycleGraph_diam`.
2. **Upper bounds**: proves $\mathrm{rvc}(C_n) \le 1$ for $3 \le n \le 5$, exhibits explicit
   colorings for $n \in \{6, 7, 8, 9, 10, 11, 12, 13, 15\}$, and proves the general ceiling-half
   upper bound $\mathrm{rvc}(C_n) \le \lceil n / 2 \rceil$ via modular coloring
   (`SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_le_half_ceil`).
3. **Lower bounds**: combines the diameter lower bound
   $\lfloor n / 2 \rfloor - 1 \le \mathrm{rvc}(C_n)$
   (`SimpleGraph.div_two_sub_one_le_rainbowVertexConnectionNumber_cycleGraph`), a periodicity
   obstruction for odd $n = 2m + 1 \ge 7$ with $(m - 1) \nmid n$
   (`SimpleGraph.not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd`), and a cyclic-gap
   pigeonhole argument for $n = 14$ and $n \ge 16$
   (`SimpleGraph.not_isKRainbowVertexColored_cycleGraph_asymptotic`).
4. **Full classification and witnesses**: states both the piecewise exact formula
   `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph` and the three-branch ceiling-half form
   `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_eq_half_ceil`, together with concrete
   witness evaluations on $C_3$, $C_6$, $C_{11}$, and $C_{14}$.

## Main declarations

- `SimpleGraph.Walk.mem_internalVertices_iff_exists_getVert`
- `SimpleGraph.walkCycleForward`, `SimpleGraph.walkCycleForward_zero`,
  `SimpleGraph.walkCycleForward_succ`, `SimpleGraph.length_walkCycleForward`,
  `SimpleGraph.getVert_walkCycleForward`, `SimpleGraph.internalVertices_walkCycleForward`,
  `SimpleGraph.mem_internalVertices_walkCycleForward`, `SimpleGraph.isPath_walkCycleForward`
- `SimpleGraph.walkCycleBackward`, `SimpleGraph.walkCycleBackward_def`,
  `SimpleGraph.length_walkCycleBackward`, `SimpleGraph.internalVertices_walkCycleBackward`,
  `SimpleGraph.mem_internalVertices_walkCycleBackward`, `SimpleGraph.isPath_walkCycleBackward`
- `SimpleGraph.cycleGraph_path_dichotomy`, `SimpleGraph.cycleGraph_ediam`,
  `SimpleGraph.cycleGraph_diam`
- `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_le_one`,
  `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_le_half_ceil`
- `SimpleGraph.div_two_sub_one_le_rainbowVertexConnectionNumber_cycleGraph`,
  `SimpleGraph.not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd`,
  `SimpleGraph.not_isKRainbowVertexColored_cycleGraph_asymptotic`
- `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph`,
  `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_eq_half_ceil`,
  `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_three`,
  `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_six`,
  `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_eleven`,
  `SimpleGraph.rainbowVertexConnectionNumber_cycleGraph_fourteen`

## References

* Ariestha Widyastuty Bustan, ANM Salman, Pritta Etriana Putri, *Determining the Locating
  Rainbow Connection Number of Vertex-Transitive Graphs*, arXiv:2403.06004 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cyclic Walks, Simple-Path Dichotomy, and Cycle Diameter -/

section CycleWalks

/-- A vertex belongs to `p.internalVertices` if and only if it appears at a strictly interior
step index `0 < t < p.length` along `p`. -/
theorem Walk.mem_internalVertices_iff_exists_getVert {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} :
    x ∈ p.internalVertices ↔ ∃ t : ℕ, 0 < t ∧ t < p.length ∧ p.getVert t = x := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    cases q with
    | nil =>
      simp only [Walk.internalVertices_cons_nil, List.not_mem_nil, Walk.length_cons,
        Walk.length_nil, false_iff, not_exists, not_and]
      intro t ht0 ht1 _
      omega
    | @cons _ w _ h₂ r =>
      have hinter :
          (Walk.cons h (Walk.cons h₂ r)).internalVertices =
            b :: (Walk.cons h₂ r).internalVertices := by
        rw [Walk.internalVertices_def, Walk.internalVertices_def, Walk.support_cons,
          List.tail_cons, Walk.support_cons,
          List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _), List.tail_cons]
      rw [hinter, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨t, ht0, htl, htx⟩)
        · exact ⟨1, by omega, by simp, rfl⟩
        · exact ⟨t + 1, by omega, by rw [Walk.length_cons]; exact Nat.succ_lt_succ htl, htx⟩
      · rintro ⟨t, ht0, htl, htx⟩
        rcases t with _ | t
        · omega
        · rcases t with _ | t
          · rw [Walk.getVert_cons_succ, Walk.getVert_zero] at htx
            exact Or.inl htx.symm
          · refine Or.inr ⟨t + 1, by omega, ?_, ?_⟩
            · simp only [Walk.length_cons] at htl ⊢
              omega
            · exact htx

private lemma isPath_getVert_injOn {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hij : p.getVert i = p.getVert j) : i = j := by
  have hi' : i < p.support.length := by rw [Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [Walk.length_support]; omega
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at hij
  have hinj := (Walk.isPath_iff_injective_get_support p).mp hp
  have hfin : (⟨i, hi'⟩ : Fin p.support.length) = ⟨j, hj'⟩ := hinj hij
  exact congrArg Fin.val hfin

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  ext
  simp [Fin.val_add, Nat.add_mod]

private lemma fin_ofNat_one {n : ℕ} [NeZero n] : Fin.ofNat n 1 = 1 := by
  ext
  simp

private lemma fin_ofNat_eq_self {n : ℕ} [NeZero n] (x : Fin n) : Fin.ofNat n x.val = x := by
  ext
  simp

private lemma fin_val_ofNat_of_lt {n k : ℕ} [NeZero n] (hk : k < n) :
    (Fin.ofNat n k).val = k := by
  simp [Nat.mod_eq_of_lt hk]

private lemma sub_val_pos_of_ne {n : ℕ} {u v : Fin n} (hne : u ≠ v) : 0 < (v - u).val := by
  have : NeZero n := u.neZero
  exact Nat.pos_of_ne_zero fun h ↦ hne (sub_eq_zero.mp (Fin.ext h)).symm

private lemma sub_val_add_sub_val {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    (v - u).val + (u - v).val = n := by
  have : NeZero n := u.neZero
  have h0 : ((v - u) + (u - v)).val = 0 := by
    rw [show (v - u) + (u - v) = 0 by rw [sub_add_sub_cancel, sub_self], Fin.val_zero]
  rw [Fin.val_add] at h0
  have hpos := sub_val_pos_of_ne hne
  have h1 := (v - u).isLt
  have h2 := (u - v).isLt
  rcases Nat.lt_or_ge ((v - u).val + (u - v).val) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h0
    omega
  · have hsub : (v - u).val + (u - v).val - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h0
    omega

/-- The forward cyclic walk of length `k` on `cycleGraph n` (`3 ≤ n`), starting at `i` and
advancing by `+1` modulo `n` at each step to end at `i + Fin.ofNat n k`. -/
def walkCycleForward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (k : ℕ) → (cycleGraph n).Walk i (i + Fin.ofNat n k)
  | 0 => Walk.nil.copy rfl (by ext; simp)
  | k + 1 =>
    (Walk.cons (TauCeti.cycleGraph_adj_add_one hn i)
      (walkCycleForward n hn (i + 1) k)).copy rfl
      (by rw [add_assoc, ← fin_ofNat_one, ← fin_ofNat_add, Nat.add_comm 1 k])

/-- Base case (`k = 0`) of `SimpleGraph.walkCycleForward`. -/
theorem walkCycleForward_zero (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    walkCycleForward n hn i 0 = Walk.nil.copy rfl (by ext; simp) := by
  unfold walkCycleForward
  rfl

/-- Inductive step (`k + 1`) of `SimpleGraph.walkCycleForward`. -/
theorem walkCycleForward_succ (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) (k : ℕ) :
    walkCycleForward n hn i (k + 1) =
      (Walk.cons (TauCeti.cycleGraph_adj_add_one hn i)
        (walkCycleForward n hn (i + 1) k)).copy rfl
        (by rw [add_assoc, ← fin_ofNat_one, ← fin_ofNat_add, Nat.add_comm 1 k]) := by
  conv_lhs => unfold walkCycleForward

/-- The forward cyclic walk `walkCycleForward n hn i k` has length `k`. -/
@[simp]
theorem length_walkCycleForward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) (k : ℕ) :
    (walkCycleForward n hn i k).length = k := by
  induction k generalizing i with
  | zero => rw [walkCycleForward_zero, Walk.length_copy, Walk.length_nil]
  | succ k ih => rw [walkCycleForward_succ, Walk.length_copy, Walk.length_cons, ih]

/-- For `t ≤ k`, the `t`-th vertex along `walkCycleForward n hn i k` is `i + Fin.ofNat n t`. -/
theorem getVert_walkCycleForward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) {k t : ℕ}
    (ht : t ≤ k) : (walkCycleForward n hn i k).getVert t = i + Fin.ofNat n t := by
  induction k generalizing i t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    simp
  | succ k ih =>
    rcases t with _ | t
    · simp
    · rw [walkCycleForward_succ, Walk.getVert_copy, Walk.getVert_cons_succ,
        ih (i + 1) (by omega), add_assoc, ← fin_ofNat_one, ← fin_ofNat_add, Nat.add_comm 1 t]

private lemma getElem_internalVertices {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {j : ℕ} (hj : j < p.internalVertices.length) :
    p.internalVertices[j]'hj = p.getVert (j + 1) := by
  simp only [Walk.internalVertices_def, List.getElem_dropLast, List.getElem_tail,
    Walk.support_getElem_eq_getVert]

/-- Explicit list representation of the internal vertices of `walkCycleForward n hn i k`. -/
theorem internalVertices_walkCycleForward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (k : ℕ) :
    (walkCycleForward n hn i k).internalVertices =
      (List.range (k - 1)).map fun t ↦ i + Fin.ofNat n (t + 1) := by
  have hlen :
      (walkCycleForward n hn i k).internalVertices.length =
        ((List.range (k - 1)).map fun t ↦ i + Fin.ofNat n (t + 1)).length := by
    rw [Walk.internalVertices_def, List.length_dropLast, List.length_tail,
      Walk.length_support, length_walkCycleForward, List.length_map, List.length_range]
    omega
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  rw [getElem_internalVertices, List.getElem_map, List.getElem_range]
  have hle : j + 1 ≤ k := by
    simp only [List.length_map, List.length_range] at hj₂
    omega
  exact getVert_walkCycleForward n hn i hle

/-- Membership characterization for the internal vertices of `walkCycleForward n hn i k`. -/
theorem mem_internalVertices_walkCycleForward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (k : ℕ) (x : Fin n) :
    x ∈ (walkCycleForward n hn i k).internalVertices ↔
      ∃ t : ℕ, 0 < t ∧ t < k ∧ i + Fin.ofNat n t = x := by
  rw [Walk.mem_internalVertices_iff_exists_getVert, length_walkCycleForward]
  refine ⟨fun ⟨t, ht0, htk, htx⟩ ↦ ⟨t, ht0, htk, ?_⟩,
    fun ⟨t, ht0, htk, htx⟩ ↦ ⟨t, ht0, htk, ?_⟩⟩
  · rwa [← getVert_walkCycleForward n hn i htk.le]
  · rwa [getVert_walkCycleForward n hn i htk.le]

/-- For `k < n`, `walkCycleForward n hn i k` is a simple path. -/
theorem isPath_walkCycleForward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) {k : ℕ}
    (hk : k < n) : (walkCycleForward n hn i k).IsPath := by
  refine (Walk.isPath_iff_injective_get_support _).mpr fun a b hab ↦ ?_
  have hlen : (walkCycleForward n hn i k).support.length = k + 1 := by
    rw [Walk.length_support, length_walkCycleForward]
  have ha : a.val ≤ k := by omega
  have hb : b.val ≤ k := by omega
  have hget := congrFun (Walk.getVert_comp_val_eq_get_support (walkCycleForward n hn i k))
  have ha' := hget a
  have hb' := hget b
  dsimp at ha' hb'
  dsimp only at hab
  rw [List.get_eq_getElem, List.get_eq_getElem] at hab
  rw [← ha', ← hb', getVert_walkCycleForward n hn i ha,
    getVert_walkCycleForward n hn i hb] at hab
  have hmod : Fin.ofNat n a.val = Fin.ofNat n b.val := add_left_cancel hab
  have hval := congrArg Fin.val hmod
  rw [fin_val_ofNat_of_lt (by omega), fin_val_ofNat_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- The backward cyclic walk of length `k` on `cycleGraph n` (`3 ≤ n`), starting at `i` and
ending at `i - Fin.ofNat n k`, defined by reversing `walkCycleForward`. -/
def walkCycleBackward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) (k : ℕ) :
    (cycleGraph n).Walk i (i - Fin.ofNat n k) :=
  ((walkCycleForward n hn (i - Fin.ofNat n k) k).reverse).copy
    (sub_add_cancel i (Fin.ofNat n k)) rfl

/-- Definitional expansion of `SimpleGraph.walkCycleBackward`. -/
lemma walkCycleBackward_def (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) (k : ℕ) :
    walkCycleBackward n hn i k =
      ((walkCycleForward n hn (i - Fin.ofNat n k) k).reverse).copy
        (sub_add_cancel i (Fin.ofNat n k)) rfl := by
  unfold walkCycleBackward
  rfl

/-- The backward cyclic walk `walkCycleBackward n hn i k` has length `k`. -/
@[simp]
theorem length_walkCycleBackward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) (k : ℕ) :
    (walkCycleBackward n hn i k).length = k := by
  rw [walkCycleBackward_def, Walk.length_copy, Walk.length_reverse, length_walkCycleForward]

/-- Explicit list representation of the internal vertices of `walkCycleBackward n hn i k`. -/
theorem internalVertices_walkCycleBackward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (k : ℕ) :
    (walkCycleBackward n hn i k).internalVertices =
      ((List.range (k - 1)).map fun t ↦ (i - Fin.ofNat n k) + Fin.ofNat n (t + 1)).reverse := by
  rw [walkCycleBackward_def, Walk.internalVertices_def, Walk.support_copy,
    ← Walk.internalVertices_def, Walk.internalVertices_reverse, internalVertices_walkCycleForward]

/-- Membership characterization for the internal vertices of `walkCycleBackward n hn i k`. -/
theorem mem_internalVertices_walkCycleBackward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (k : ℕ) (x : Fin n) :
    x ∈ (walkCycleBackward n hn i k).internalVertices ↔
      ∃ t : ℕ, 0 < t ∧ t < k ∧ (i - Fin.ofNat n k) + Fin.ofNat n t = x := by
  rw [walkCycleBackward_def, Walk.internalVertices_def, Walk.support_copy,
    ← Walk.internalVertices_def, Walk.internalVertices_reverse, List.mem_reverse,
    mem_internalVertices_walkCycleForward]

/-- For `k < n`, `walkCycleBackward n hn i k` is a simple path. -/
theorem isPath_walkCycleBackward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) {k : ℕ}
    (hk : k < n) : (walkCycleBackward n hn i k).IsPath := by
  rw [walkCycleBackward_def, Walk.isPath_copy, Walk.isPath_reverse_iff]
  exact isPath_walkCycleForward n hn (i - Fin.ofNat n k) hk

private lemma one_ne_neg_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (1 : Fin n) ≠ -1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = 1 + (-1) := by rw [← h]
      _ = 0 := add_neg_cancel 1
  have hv := congrArg Fin.val h2
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

private lemma cycleGraph_adj_step {n : ℕ} [NeZero n] {a b step : Fin n}
    (hstep : step = 1 ∨ step = -1) (hadj : (cycleGraph n).Adj a b) :
    b = a + step ∨ b = a - step := by
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
  · rcases hstep with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (by rw [h, sub_neg_eq_add])
  · have hb : b = a - 1 := by rw [h, add_sub_cancel_right]
    rcases hstep with rfl | rfl
    · exact Or.inr hb
    · exact Or.inl (by rw [hb, sub_eq_add_neg])

/-- Simple-path dichotomy on `cycleGraph n` (`3 ≤ n`): every simple path between distinct vertices
`u ≠ v` is either the forward arc of length `(v - u).val` containing all `u + Fin.ofNat n t`
(`0 < t < (v - u).val`), or the backward arc of length `(u - v).val` containing all
`v + Fin.ofNat n t` (`0 < t < (u - v).val`). -/
theorem cycleGraph_path_dichotomy {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n}
    (huv : u ≠ v) {p : (cycleGraph n).Walk u v} (hp : p.IsPath) :
    (p.length = (v - u).val ∧
      ∀ t : ℕ, 0 < t → t < (v - u).val → u + Fin.ofNat n t ∈ p.internalVertices) ∨
    (p.length = (u - v).val ∧
      ∀ t : ℕ, 0 < t → t < (u - v).val → v + Fin.ofNat n t ∈ p.internalVertices) := by
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hlen : p.length = 0 := by omega
    exact huv (p.eq_of_length_eq_zero hlen)
  have hadj0 : (cycleGraph n).Adj u (p.getVert 1) := by
    simpa only [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) hp_pos
  let step : Fin n := p.getVert 1 - u
  have hstep : step = 1 ∨ step = -1 := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj0 with h | h
    · exact Or.inl (by simp [step, h])
    · have h' : p.getVert 1 = u - 1 := eq_sub_of_add_eq h.symm
      exact Or.inr (by simp [step, h'])
  have hstep1 : p.getVert 1 = u + step := by simp [step]
  have hstep_sq : step * step = 1 := by
    rcases hstep with h1 | hneg1
    · rw [h1]; simp
    · rw [hneg1]; simp
  let d : ℕ := if step = 1 then (v - u).val else (u - v).val
  have hd_pos : 0 < d := by
    dsimp [d]
    split_ifs
    · exact sub_val_pos_of_ne huv
    · exact sub_val_pos_of_ne huv.symm
  have hd_lt : d < n := by
    dsimp [d]
    split_ifs <;> exact Fin.isLt _
  have hend : u + Fin.ofNat n d * step = v := by
    rcases hstep with h1 | hneg1
    · have hd : d = (v - u).val := by dsimp [d]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
      rw [hd, h1, mul_one, fin_ofNat_eq_self, add_sub_cancel]
    · have hne1 : step ≠ 1 := by rw [hneg1]; exact (one_ne_neg_one_fin hn).symm
      have hd : d = (u - v).val := by dsimp [d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne1
      rw [hd, hneg1, fin_ofNat_eq_self, mul_neg_one, ← sub_eq_add_neg, sub_sub_cancel]
  have htrace : ∀ t : ℕ, t ≤ d →
      t ≤ p.length ∧ p.getVert t = u + Fin.ofNat n t * step := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htd
      rcases t with _ | t
      · simp
      · rcases t with _ | t
        · exact ⟨hp_pos, by rw [hstep1, fin_ofNat_one, one_mul]⟩
        · have ih1 := ih (t + 1) (by omega) (by omega)
          have hprev := (ih t (by omega) (by omega)).2
          have ht_lt_len : t + 1 < p.length := by
            rcases lt_or_eq_of_le ih1.1 with hlt | heq
            · exact hlt
            · exfalso
              have hv1 : u + Fin.ofNat n (t + 1) * step = v := by
                rw [← ih1.2, heq, Walk.getVert_length]
              have hv2 : Fin.ofNat n (t + 1) * step = Fin.ofNat n d * step :=
                add_left_cancel (hv1.trans hend.symm)
              have hv3 : Fin.ofNat n (t + 1) = Fin.ofNat n d := by
                calc Fin.ofNat n (t + 1) = Fin.ofNat n (t + 1) * (step * step) := by
                      rw [hstep_sq, mul_one]
                  _ = (Fin.ofNat n (t + 1) * step) * step := by rw [mul_assoc]
                  _ = (Fin.ofNat n d * step) * step := by rw [hv2]
                  _ = Fin.ofNat n d * (step * step) := by rw [mul_assoc]
                  _ = Fin.ofNat n d := by rw [hstep_sq, mul_one]
              have hval := congrArg Fin.val hv3
              rw [fin_val_ofNat_of_lt (by omega), fin_val_ofNat_of_lt hd_lt] at hval
              omega
          have hadj_next : (cycleGraph n).Adj (p.getVert (t + 1)) (p.getVert (t + 2)) :=
            p.adj_getVert_succ ht_lt_len
          have hstep_next := cycleGraph_adj_step hstep hadj_next
          refine ⟨by omega, ?_⟩
          have hadd1 : Fin.ofNat n (t + 1) = Fin.ofNat n t + 1 := by
            rw [fin_ofNat_add, fin_ofNat_one]
          have hadd2 : Fin.ofNat n (t + 2) = Fin.ofNat n (t + 1) + 1 := by
            rw [show t + 2 = (t + 1) + 1 by rfl, fin_ofNat_add, fin_ofNat_one]
          rcases hstep_next with hf | hb
          · rw [hf, ih1.2, hadd2, add_mul, one_mul, add_assoc]
          · exfalso
            have hback : p.getVert (t + 2) = p.getVert t := by
              rw [hb, ih1.2, hprev, hadd1, add_mul, one_mul, ← add_assoc, add_sub_cancel_right]
            have hinj := isPath_getVert_injOn hp (by omega) (by omega) hback
            omega
  have hlen_d : p.length = d := by
    have hd := htrace d le_rfl
    have heq : p.getVert d = p.getVert p.length := by rw [hd.2, hend, Walk.getVert_length]
    exact (isPath_getVert_injOn hp hd.1 le_rfl heq).symm
  rcases hstep with h1 | hneg1
  · have hd_eq : d = (v - u).val := by simp [d, h1]
    refine Or.inl ⟨hlen_d.trans hd_eq, fun t ht0 htvu ↦ ?_⟩
    have htd : t ≤ d := by omega
    have hv := (htrace t htd).2
    rw [h1, mul_one] at hv
    exact Walk.mem_internalVertices_iff_exists_getVert.mpr
      ⟨t, ht0, by rw [hlen_d, hd_eq]; exact htvu, hv⟩
  · have hne1 : step ≠ 1 := by
      rw [hneg1]
      exact (one_ne_neg_one_fin hn).symm
    have hd_eq : d = (u - v).val := by simp [d, hne1]
    refine Or.inr ⟨hlen_d.trans hd_eq, fun t ht0 htuv ↦ ?_⟩
    let s : ℕ := (u - v).val - t
    have hsd : s ≤ d := by omega
    have hs0 : 0 < s := by omega
    have hslen : s < p.length := by rw [hlen_d, hd_eq]; omega
    have hget := (htrace s hsd).2
    rw [hneg1, mul_neg_one, ← sub_eq_add_neg] at hget
    have hfin_s : Fin.ofNat n s + Fin.ofNat n t = u - v := by
      rw [← fin_ofNat_add, show s + t = (u - v).val by omega, fin_ofNat_eq_self]
    have hget' : p.getVert s = v + Fin.ofNat n t := by
      rw [hget]
      have hsub : Fin.ofNat n s = (u - v) - Fin.ofNat n t := eq_sub_of_add_eq hfin_s
      rw [hsub, ← sub_add, sub_sub_cancel]
    exact Walk.mem_internalVertices_iff_exists_getVert.mpr ⟨s, hs0, hslen, hget'⟩

/-- The extended diameter of `cycleGraph n` (`3 ≤ n`) is `⌊n / 2⌋`. -/
theorem cycleGraph_ediam {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).ediam = ↑(n / 2) := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rcases eq_or_ne u v with rfl | huv
    · simp
    · have hsum := sub_val_add_sub_val huv
      rcases le_or_gt (v - u).val (n / 2) with hle | hgt
      · have hEnd : u + Fin.ofNat n (v - u).val = v := by
          rw [fin_ofNat_eq_self, add_sub_cancel]
        have hlen := edist_le ((walkCycleForward n hn u (v - u).val).copy rfl hEnd)
        rw [Walk.length_copy, length_walkCycleForward] at hlen
        exact hlen.trans (Nat.cast_le.mpr hle)
      · have hEnd : u - Fin.ofNat n (u - v).val = v := by
          rw [fin_ofNat_eq_self, sub_sub_cancel]
        have hlen := edist_le ((walkCycleBackward n hn u (u - v).val).copy rfl hEnd)
        rw [Walk.length_copy, length_walkCycleBackward] at hlen
        exact hlen.trans (Nat.cast_le.mpr (by omega))
  · let u : Fin n := 0
    let v : Fin n := Fin.ofNat n (n / 2)
    have hv_val : v.val = n / 2 := fin_val_ofNat_of_lt (by omega)
    have huv : u ≠ v := fun heq ↦ by
      have h0 : v.val = 0 := congrArg Fin.val heq.symm
      rw [hv_val] at h0
      omega
    have hvu : (v - u).val = n / 2 := by simpa [u] using hv_val
    have huv_val : (u - v).val = n - n / 2 := by
      have hsum := sub_val_add_sub_val huv
      omega
    have hle : (↑(n / 2) : ℕ∞) ≤ (cycleGraph n).edist u v := by
      refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
      have hpath : w.bypass.IsPath := w.bypass_isPath
      have hlen_le : w.bypass.length ≤ w.length := w.length_bypass_le_length
      rcases cycleGraph_path_dichotomy hn huv hpath with ⟨hfwd, _⟩ | ⟨hbwd, _⟩
      · omega
      · omega
    exact hle.trans edist_le_ediam

/-- The finite diameter of `cycleGraph n` (`3 ≤ n`) is `n / 2`. -/
theorem cycleGraph_diam {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).diam = n / 2 := by
  rw [diam, cycleGraph_ediam hn, ENat.toNat_natCast]

end CycleWalks

/-! ### 2. Upper Bounds on `rainbowVertexConnectionNumber` of Cycles -/

section UpperBounds

/-- For `3 ≤ n ≤ 5`, the cycle `cycleGraph n` has diameter at most `2` and therefore
`(cycleGraph n).rainbowVertexConnectionNumber ≤ 1`. -/
theorem rainbowVertexConnectionNumber_cycleGraph_le_one {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    (cycleGraph n).rainbowVertexConnectionNumber ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hd : (cycleGraph n).ediam ≤ 2 := by
    rw [cycleGraph_ediam hn3, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, Nat.cast_le]
    omega
  exact (rainbowVertexConnectionNumber_eq_one_iff_ediam_le_two.mpr hd).le

private lemma isRainbowVertex_of_list_nodup {V α : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} {c : V → α} (h : (p.internalVertices.map c).Nodup) :
    p.IsRainbowVertex c :=
  (Walk.isRainbowVertex_iff).mpr h

private lemma isKRainbowVertexColored_cycleGraph_of_arc_check {n k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (c : Fin n → Fin k)
    (hcheck : ∀ u v : Fin n, u < v →
      ((List.range ((v - u).val - 1)).map fun t ↦ c (u + Fin.ofNat n (t + 1))).Nodup ∨
      ((List.range ((u - v).val - 1)).map fun t ↦ c (v + Fin.ofNat n (t + 1))).Nodup) :
    (cycleGraph n).IsKRainbowVertexColored k := by
  rw [isKRainbowVertexColored_iff]
  refine ⟨c, isRainbowVertexColoring_iff.mpr fun u v huv ↦ ?_⟩
  have hpair : ∀ {a b : Fin n}, a < b →
      ∃ p : (cycleGraph n).Walk a b, p.IsPath ∧ p.IsRainbowVertex c := by
    intro a b hab
    have hne : a ≠ b := hab.ne
    rcases hcheck a b hab with hfwd | hbwd
    · have hEnd : a + Fin.ofNat n (b - a).val = b := by
        rw [fin_ofNat_eq_self, add_sub_cancel]
      refine ⟨(walkCycleForward n hn a (b - a).val).copy rfl hEnd, ?_, ?_⟩
      · rw [Walk.isPath_copy]
        exact isPath_walkCycleForward n hn a (b - a).isLt
      · rw [Walk.isRainbowVertex_copy]
        refine isRainbowVertex_of_list_nodup ?_
        rw [internalVertices_walkCycleForward, List.map_map]
        exact hfwd
    · have hEnd : b + Fin.ofNat n (a - b).val = a := by
        rw [fin_ofNat_eq_self, add_sub_cancel]
      let q : (cycleGraph n).Walk b a :=
        (walkCycleForward n hn b (a - b).val).copy rfl hEnd
      refine ⟨q.reverse, ?_, ?_⟩
      · rw [Walk.isPath_reverse_iff]
        dsimp [q]
        rw [Walk.isPath_copy]
        exact isPath_walkCycleForward n hn b (a - b).isLt
      · rw [Walk.isRainbowVertex_reverse_iff]
        dsimp [q]
        rw [Walk.isRainbowVertex_copy]
        refine isRainbowVertex_of_list_nodup ?_
        rw [internalVertices_walkCycleForward, List.map_map]
        exact hbwd
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hpair hlt
  · obtain ⟨p, hp, hrb⟩ := hpair hgt
    exact ⟨p.reverse, hp.reverse, hrb.reverse⟩

private lemma isKRainbowVertexColored_cycleGraph_six :
    (cycleGraph 6).IsKRainbowVertexColored 2 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 0, 0, 1, 0, 1] : Fin 6 → Fin 2) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_seven :
    (cycleGraph 7).IsKRainbowVertexColored 3 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 0, 0, 1, 0, 2, 1] : Fin 7 → Fin 3) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_eight :
    (cycleGraph 8).IsKRainbowVertexColored 3 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 1, 0, 1, 2, 0, 1, 2] : Fin 8 → Fin 3) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_nine :
    (cycleGraph 9).IsKRainbowVertexColored 3 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (fun i : Fin 9 ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_ten :
    (cycleGraph 10).IsKRainbowVertexColored 4 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 1, 2, 0, 1, 3, 0, 1, 2, 3] : Fin 10 → Fin 4) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_eleven :
    (cycleGraph 11).IsKRainbowVertexColored 5 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 1, 2, 0, 1, 3, 0, 1, 2, 4, 3] : Fin 11 → Fin 5) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_twelve :
    (cycleGraph 12).IsKRainbowVertexColored 5 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 1, 2, 3, 0, 1, 4, 2, 0, 1, 3, 4] : Fin 12 → Fin 5) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_thirteen :
    (cycleGraph 13).IsKRainbowVertexColored 6 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 1, 2, 3, 0, 1, 4, 2, 0, 1, 3, 5, 4] : Fin 13 → Fin 6) ?_
  decide

private lemma isKRainbowVertexColored_cycleGraph_fifteen :
    (cycleGraph 15).IsKRainbowVertexColored 7 := by
  refine isKRainbowVertexColored_cycleGraph_of_arc_check (by omega)
    (![0, 1, 2, 3, 4, 0, 5, 1, 6, 2, 0, 3, 4, 5, 6] : Fin 15 → Fin 7) ?_
  decide

private lemma mod_half_ceil_ne_of_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha : a₁ < a₂) (ha₂ : a₂ ≤ n / 2 - 1) :
    (u + Fin.ofNat n a₁).val % ((n + 1) / 2) ≠
      (u + Fin.ofNat n a₂).val % ((n + 1) / 2) := by
  set k := (n + 1) / 2
  have hk_pos : 0 < k := by omega
  have h1 : (u + Fin.ofNat n a₁).val = (u.val + a₁) % n := by
    rw [Fin.val_add, fin_val_ofNat_of_lt (by omega)]
  have h2 : (u + Fin.ofNat n a₂).val = (u.val + a₂) % n := by
    rw [Fin.val_add, fin_val_ofNat_of_lt (by omega)]
  rw [h1, h2]
  have hu : u.val < n := u.isLt
  have hdiff_ne : ∀ x y : ℕ, x < y → y - x < k → x % k ≠ y % k := by
    intro x y hxy hlt heq
    have hmul : y - x = k * (y / k - x / k) := by
      have hx := Nat.div_add_mod x k
      have hy := Nat.div_add_mod y k
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases Nat.eq_zero_or_pos (y / k - x / k) with h0 | hpos
    · rw [h0, mul_zero] at hmul
      omega
    · have hk_le : k ≤ k * (y / k - x / k) := Nat.le_mul_of_pos_right k hpos
      omega
  rcases lt_or_ge (u.val + a₂) n with hlt2 | hge2
  · have hlt1 : u.val + a₁ < n := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    exact hdiff_ne (u.val + a₁) (u.val + a₂) (by omega) (by omega)
  · rcases lt_or_ge (u.val + a₁) n with hlt1 | hge1
    · have hmod2 : (u.val + a₂) % n = u.val + a₂ - n := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hlt1, hmod2]
      intro heq
      set x₁ := u.val + a₁
      set x₂ := u.val + a₂ - n
      have hlt_x : x₂ < x₁ := by omega
      have hbounds : k < x₁ - x₂ ∧ x₁ - x₂ < 2 * k := by omega
      have hmul : x₁ - x₂ = k * (x₁ / k - x₂ / k) := by
        have hx1 := Nat.div_add_mod x₁ k
        have hx2 := Nat.div_add_mod x₂ k
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases Nat.lt_trichotomy (x₁ / k - x₂ / k) 1 with h0 | h1' | h2'
      · have : x₁ / k - x₂ / k = 0 := by omega
        rw [this, mul_zero] at hmul
        omega
      · rw [h1', mul_one] at hmul
        omega
      · have h2k : 2 * k ≤ k * (x₁ / k - x₂ / k) := by
          rw [Nat.mul_comm 2 k]
          exact Nat.mul_le_mul_left k h2'
        omega
    · have hmod1 : (u.val + a₁) % n = u.val + a₁ - n := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (u.val + a₂) % n = u.val + a₂ - n := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2]
      exact hdiff_ne (u.val + a₁ - n) (u.val + a₂ - n) (by omega) (by omega)

/-- General ceiling-half upper bound: for every `n ≥ 3`,
`(cycleGraph n).rainbowVertexConnectionNumber ≤ (n + 1) / 2`, witnessed by the cyclic modular
coloring `i ↦ i.val % ((n + 1) / 2)`. -/
theorem rainbowVertexConnectionNumber_cycleGraph_le_half_ceil {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).rainbowVertexConnectionNumber ≤ ↑((n + 1) / 2) := by
  have : NeZero n := ⟨by omega⟩
  let k := (n + 1) / 2
  have hk : 0 < k := by omega
  let c : Fin n → Fin k := fun i ↦ ⟨i.val % k, Nat.mod_lt _ hk⟩
  rw [rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored, isKRainbowVertexColored_iff]
  refine ⟨c, isRainbowVertexColoring_iff.mpr fun u v huv ↦ ?_⟩
  have hshort : ∀ (a b : Fin n), a ≠ b → (b - a).val ≤ n / 2 →
      ∃ p : (cycleGraph n).Walk a b, p.IsPath ∧ p.IsRainbowVertex c := by
    intro a b hab hd
    have hEnd : a + Fin.ofNat n (b - a).val = b := by
      rw [fin_ofNat_eq_self, add_sub_cancel]
    refine ⟨(walkCycleForward n hn a (b - a).val).copy rfl hEnd, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact isPath_walkCycleForward n hn a (b - a).isLt
    · rw [Walk.isRainbowVertex_copy]
      refine isRainbowVertex_of_list_nodup ?_
      rw [internalVertices_walkCycleForward, List.map_map]
      refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
      rw [List.mem_range] at ht₁ ht₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hval := congrArg Fin.val heq
        exact mod_half_ceil_ne_of_lt hn a (by omega) (by omega) (by omega) hval
      · have hval := congrArg Fin.val heq.symm
        exact mod_half_ceil_ne_of_lt hn a (by omega) (by omega) (by omega) hval
  have hsum := sub_val_add_sub_val huv
  rcases le_or_gt (v - u).val (n / 2) with hle | hgt
  · exact hshort u v huv hle
  · obtain ⟨p, hp, hrb⟩ := hshort v u huv.symm (by omega)
    exact ⟨p.reverse, hp.reverse, hrb.reverse⟩

end UpperBounds

/-! ### 3. Lower Bounds on `rainbowVertexConnectionNumber` of Cycles -/

section LowerBounds

/-- Diameter lower bound on cycles: for every `n ≥ 3`,
`((n / 2 - 1 : ℕ) : ℕ∞) ≤ (cycleGraph n).rainbowVertexConnectionNumber`. -/
theorem div_two_sub_one_le_rainbowVertexConnectionNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((n / 2 - 1 : ℕ) : ℕ∞) ≤ (cycleGraph n).rainbowVertexConnectionNumber := by
  have hle := ediam_le_rainbowVertexConnectionNumber_add_one (cycleGraph n)
  rw [cycleGraph_ediam hn] at hle
  by_cases htop : (cycleGraph n).rainbowVertexConnectionNumber = ⊤
  · rw [htop]
    exact le_top
  · rw [← ENat.natCast_toNat htop] at hle ⊢
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hle
    rw [Nat.cast_le]
    omega

private lemma nodup_map_ne_of_mem {α β : Type*} {l : List α} {c : α → β} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ l) (hx₂ : x₂ ∈ l) (hne : x₁ ≠ x₂) (hnd : (l.map c).Nodup) : c x₁ ≠ c x₂ := by
  intro heq
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx₁
  rw [List.map_append, List.map_cons, List.nodup_append] at hnd
  rw [List.mem_append, List.mem_cons] at hx₂
  rcases hx₂ with h1 | rfl | h2
  · have hm1 : c x₂ ∈ l₁.map c := List.mem_map_of_mem h1
    rw [← heq] at hm1
    exact hnd.2.2 (c x₁) hm1 (c x₁) List.mem_cons_self rfl
  · exact hne rfl
  · have hm2 : c x₂ ∈ l₂.map c := List.mem_map_of_mem h2
    rw [← heq] at hm2
    exact (List.nodup_cons.mp hnd.2.1).1 hm2

private lemma cycleGraph_arc_colors_pairwise_ne {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    {c : Fin n → Fin k} (hc : (cycleGraph n).IsRainbowVertexColoring c) {u v : Fin n}
    (huv : u ≠ v) (hbwd : k + 1 < (u - v).val) (t₁ t₂ : ℕ)
    (ht₁0 : 0 < t₁) (ht₁ : t₁ < (v - u).val) (ht₂0 : 0 < t₂) (ht₂ : t₂ < (v - u).val)
    (hne : t₁ ≠ t₂) :
    c (u + Fin.ofNat n t₁) ≠ c (u + Fin.ofNat n t₂) := by
  obtain ⟨p, hp, hrb⟩ := (isRainbowVertexColoring_iff.mp hc) huv
  have hlen_le : p.length ≤ k + 1 := by simpa using hrb.length_le_card_add_one
  rcases cycleGraph_path_dichotomy hn huv hp with ⟨_, hmem⟩ | ⟨hlen_bwd, _⟩
  · have hmem₁ := hmem t₁ ht₁0 ht₁
    have hmem₂ := hmem t₂ ht₂0 ht₂
    have hv_ne : u + Fin.ofNat n t₁ ≠ u + Fin.ofNat n t₂ := by
      intro heq
      have hval := congrArg Fin.val (add_left_cancel heq)
      have h1 : t₁ < n := ht₁.trans (Fin.isLt _)
      have h2 : t₂ < n := ht₂.trans (Fin.isLt _)
      rw [fin_val_ofNat_of_lt h1, fin_val_ofNat_of_lt h2] at hval
      exact hne hval
    exact nodup_map_ne_of_mem hmem₁ hmem₂ hv_ne ((Walk.isRainbowVertex_iff).mp hrb)
  · omega

/-- Odd non-divisible lower bound: for odd `n = 2 * m + 1` with `3 ≤ m` and `(m - 1) ∤ n`,
`cycleGraph n` admits no `(m - 1)`-rainbow-vertex coloring. In particular this handles
`n ∈ {7, 11, 13, 15}`. -/
theorem not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd {m : ℕ} (hm : 3 ≤ m)
    (hdvd : ¬ (m - 1) ∣ (2 * m + 1)) :
    ¬ (cycleGraph (2 * m + 1)).IsKRainbowVertexColored (m - 1) := by
  intro hcol
  let n : ℕ := 2 * m + 1
  let k : ℕ := m - 1
  have hcol' : (cycleGraph n).IsKRainbowVertexColored k := hcol
  obtain ⟨c, hc⟩ := isKRainbowVertexColored_iff.mp hcol'
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin k → Fin k := fun u t ↦ c (u + Fin.ofNat n (t.val + 1))
  have hinj : ∀ u : Fin n, Function.Injective (f u) := by
    intro u t₁ t₂ heq
    by_contra hne
    let v : Fin n := u + Fin.ofNat n m
    have hvu : (v - u).val = m := by
      rw [show v - u = Fin.ofNat n m by simp [v]]
      exact fin_val_ofNat_of_lt (by omega)
    have huv : u ≠ v := by
      intro heq'
      have h0 : (v - u).val = 0 := by simp [← heq']
      omega
    have huv_val : (u - v).val = m + 1 := by
      have hsum := sub_val_add_sub_val huv
      omega
    have hne_val : t₁.val + 1 ≠ t₂.val + 1 := fun h ↦ hne (Fin.ext (by omega))
    exact cycleGraph_arc_colors_pairwise_ne hn3 hc huv (by omega) (t₁.val + 1) (t₂.val + 1)
      (by omega) (by rw [hvu]; exact Nat.succ_lt_succ t₁.isLt |>.trans_le (by omega))
      (by omega) (by rw [hvu]; exact Nat.succ_lt_succ t₂.isLt |>.trans_le (by omega))
      hne_val heq
  have hsurj : ∀ u : Fin n, Function.Surjective (f u) := fun u ↦
    Finite.injective_iff_surjective.mp (hinj u)
  have hper : ∀ u : Fin n, c (u + Fin.ofNat n k) = c u := by
    intro u
    obtain ⟨t, ht⟩ := hsurj (u - 1) (c (u + Fin.ofNat n k))
    have ht0 : t.val = 0 := by
      by_contra hne0
      let t₁ : Fin k := ⟨t.val - 1, by omega⟩
      let t₂ : Fin k := ⟨k - 1, by omega⟩
      have heq1 : (u - 1) + Fin.ofNat n (t.val + 1) = u + Fin.ofNat n (t₁.val + 1) := by
        have h1 : t₁.val + 1 = t.val := by dsimp [t₁]; omega
        rw [h1, show t.val + 1 = 1 + t.val by omega, fin_ofNat_add, fin_ofNat_one,
          ← add_assoc, sub_add_cancel]
      have heq2 : u + Fin.ofNat n k = u + Fin.ofNat n (t₂.val + 1) := by
        have h2 : t₂.val + 1 = k := by dsimp [t₂]; omega
        rw [h2]
      have hf_eq : f u t₁ = f u t₂ := by
        change c (u + Fin.ofNat n (t₁.val + 1)) = c (u + Fin.ofNat n (t₂.val + 1))
        rw [← heq1, ← heq2]
        exact ht
      have ht_eq := hinj u hf_eq
      have hv := congrArg Fin.val ht_eq
      dsimp [t₁, t₂] at hv
      omega
    have hu_eq : (u - 1) + Fin.ofNat n (t.val + 1) = u := by
      rw [ht0, zero_add, fin_ofNat_one, sub_add_cancel]
    change c ((u - 1) + Fin.ofNat n (t.val + 1)) = c (u + Fin.ofNat n k) at ht
    rw [hu_eq] at ht
    exact ht.symm
  have hmult : ∀ (q : ℕ) (u : Fin n), c (u + Fin.ofNat n (q * k)) = c u := by
    intro q
    induction q with
    | zero => intro u; simp
    | succ q ih =>
      intro u
      rw [Nat.succ_mul, fin_ofNat_add, ← add_assoc, hper, ih]
  let q := n / k
  let r := n % k
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : r < k := Nat.mod_lt n (by omega)
  have hdiv : r + q * k = n := by
    dsimp [q, r]
    rw [add_comm, Nat.mul_comm]
    exact Nat.div_add_mod n k
  have hc_zero : c 0 = c (Fin.ofNat n r) := by
    have h0 : Fin.ofNat n r + Fin.ofNat n (q * k) = 0 := by
      rw [← fin_ofNat_add, hdiv]
      ext
      simp
    rw [← h0, hmult q (Fin.ofNat n r)]
  let t₁ : Fin k := ⟨0, by omega⟩
  let t₂ : Fin k := ⟨r, hr_lt⟩
  have ht_ne : t₁ ≠ t₂ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [t₁, t₂] at hv
    omega
  have hf1 : f (-1) t₁ = c 0 := by
    change c ((-1 : Fin n) + Fin.ofNat n (0 + 1)) = c 0
    rw [zero_add, fin_ofNat_one, neg_add_cancel]
  have hf2 : f (-1) t₂ = c (Fin.ofNat n r) := by
    change c ((-1 : Fin n) + Fin.ofNat n (r + 1)) = c (Fin.ofNat n r)
    rw [Nat.add_comm r 1, fin_ofNat_add, fin_ofNat_one, ← add_assoc, neg_add_cancel, zero_add]
  exact absurd (hf1.trans (hc_zero.trans hf2.symm)) (fun h ↦ ht_ne (hinj (-1) h))

private def cycleDist' (n : ℕ) (i j : Fin n) : ℕ := min (j - i).val (i - j).val

private lemma cycleDist'_comm (n : ℕ) (i j : Fin n) :
    cycleDist' n i j = cycleDist' n j i :=
  Nat.min_comm _ _

private lemma cycleDist_add_cycleDist_add_cycleDist_le {n : ℕ} {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    cycleDist' n x y + cycleDist' n y z + cycleDist' n z x ≤ n := by
  have hsum : ∀ {a b c : Fin n}, a ≠ b → b ≠ c → c ≠ a →
      (b - a).val ≤ (c - a).val →
      cycleDist' n a b + cycleDist' n b c + cycleDist' n c a ≤ n := by
    intro a b c hab hbc hca hle
    have : NeZero n := a.neZero
    have hba_pos : 0 < (b - a).val := sub_val_pos_of_ne hab
    have hcb : (c - b).val = (c - a).val - (b - a).val := by
      have hsub : c - b = (c - a) - (b - a) := (sub_sub_sub_cancel_right c b a).symm
      rw [hsub, Fin.sub_val_of_le (Fin.le_def.mpr hle)]
    have hac : (a - c).val = n - (c - a).val := by
      have h := sub_val_add_sub_val hca.symm
      omega
    have h1 : cycleDist' n a b ≤ (b - a).val := min_le_left _ _
    have h2 : cycleDist' n b c ≤ (c - b).val := min_le_left _ _
    have h3 : cycleDist' n c a ≤ (a - c).val := min_le_left _ _
    have hca_lt : (c - a).val < n := (c - a).isLt
    omega
  rcases le_total (y - x).val (z - x).val with hle | hge
  · exact hsum hxy hyz hzx hle
  · have h := hsum hzx.symm hyz.symm hxy.symm hge
    rw [cycleDist'_comm n x z, cycleDist'_comm n z y, cycleDist'_comm n y x] at h
    omega

private lemma cycleDist_ge_of_isRainbowVertexColoring {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    {c : Fin n → Fin k} (hc : (cycleGraph n).IsRainbowVertexColoring c) {x y : Fin n}
    (hxy : x ≠ y) (hcxy : c x = c y) :
    n - (k + 3) ≤ cycleDist' n x y := by
  by_contra hlt
  push Not at hlt
  have hgap : ∀ {a b : Fin n}, a ≠ b → c a = c b → (b - a).val ≤ (a - b).val →
      n - (k + 3) ≤ (b - a).val := by
    intro a b hab hcab hle
    by_contra hlt'
    push Not at hlt'
    set d := (b - a).val
    have hd_pos : 0 < d := sub_val_pos_of_ne hab
    have hn_big : k + 5 ≤ n := by omega
    set L := n - (k + 2)
    have hL_pos : 2 ≤ L := by omega
    have hL_lt : L < n := by omega
    let u : Fin n := a - 1
    let v : Fin n := u + Fin.ofNat n L
    have hvu : (v - u).val = L := by
      rw [show v - u = Fin.ofNat n L by simp [v]]
      exact fin_val_ofNat_of_lt hL_lt
    have huv : u ≠ v := by
      intro heq
      have h0 : (v - u).val = 0 := by simp [← heq]
      omega
    have huv_val : (u - v).val = k + 2 := by
      have hsum := sub_val_add_sub_val huv
      omega
    have ha_eq : u + Fin.ofNat n 1 = a := by
      rw [fin_ofNat_one, sub_add_cancel]
    have hb_eq : u + Fin.ofNat n (d + 1) = b := by
      rw [Nat.add_comm d 1, fin_ofNat_add, ← add_assoc, ha_eq, fin_ofNat_eq_self,
        add_sub_cancel]
    have hbwd : k + 1 < (u - v).val := by omega
    have h1_lt : 1 < (v - u).val := by rw [hvu]; omega
    have hd1_lt : d + 1 < (v - u).val := by rw [hvu]; omega
    have hne_c := cycleGraph_arc_colors_pairwise_ne hn hc huv hbwd 1 (d + 1)
      (by omega) h1_lt (by omega) hd1_lt (by omega)
    rw [ha_eq, hb_eq] at hne_c
    exact hne_c hcab
  rcases le_total (y - x).val (x - y).val with hle | hge
  · have := hgap hxy hcxy hle
    rw [cycleDist', min_eq_left hle] at hlt
    omega
  · have := hgap hxy.symm hcxy.symm hge
    rw [cycleDist', min_eq_right hge] at hlt
    omega

/-- Asymptotic lower bound: for `n = 14` and all `n ≥ 16`, `cycleGraph n` admits no
`((n + 1) / 2 - 1)`-rainbow-vertex coloring. -/
theorem not_isKRainbowVertexColored_cycleGraph_asymptotic {n : ℕ} (hn : n = 14 ∨ 16 ≤ n) :
    ¬ (cycleGraph n).IsKRainbowVertexColored ((n + 1) / 2 - 1) := by
  intro hcol
  let k : ℕ := (n + 1) / 2 - 1
  have hcol' : (cycleGraph n).IsKRainbowVertexColored k := hcol
  obtain ⟨c, hc⟩ := isKRainbowVertexColored_iff.mp hcol'
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have htriple : n < 3 * (n - (k + 3)) := by omega
  have h2k : 2 * k < n := by omega
  have hfiber : ∀ a : Fin k, (Finset.univ.filter fun x : Fin n ↦ c x = a).card ≤ 2 := by
    intro a
    by_contra hgt
    have h3 : 3 ≤ (Finset.univ.filter fun x : Fin n ↦ c x = a).card := by omega
    set S := Finset.univ.filter fun x : Fin n ↦ c x = a
    have hS1 : 0 < S.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hS1
    have hS2 : 0 < (S.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hS2
    have hS3 : 0 < ((S.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hS3
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hcx : c x = a := (Finset.mem_filter.mp hx).2
    have hcy : c y = a := (Finset.mem_filter.mp hyS).2
    have hcz : c z = a := (Finset.mem_filter.mp hzS).2
    have dxy := cycleDist_ge_of_isRainbowVertexColoring hn3 hc hyx.symm (hcx.trans hcy.symm)
    have dyz := cycleDist_ge_of_isRainbowVertexColoring hn3 hc hzy.symm (hcy.trans hcz.symm)
    have dzx := cycleDist_ge_of_isRainbowVertexColoring hn3 hc hzx (hcz.trans hcx.symm)
    have dsum := cycleDist_add_cycleDist_add_cycleDist_le hyx.symm hzy.symm hzx
    omega
  have hsum_card : n ≤ 2 * k := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = ∑ a : Fin k, (Finset.univ.filter fun x : Fin n ↦ c x = a).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦
          Finset.mem_univ _]
      _ ≤ ∑ _a : Fin k, 2 := Finset.sum_le_sum fun a _ ↦ hfiber a
      _ = 2 * k := by simp [mul_comm]
  omega

end LowerBounds

/-! ### 4. Complete Classification and Concrete Witnesses -/

section Classification

private lemma rainbowVertexConnectionNumber_eq_of_isK_and_diam {n k : ℕ} (hn : 3 ≤ n)
    (hk_up : (cycleGraph n).IsKRainbowVertexColored k) (hk_lo : k = n / 2 - 1) :
    (cycleGraph n).rainbowVertexConnectionNumber = k := by
  refine le_antisymm hk_up.rainbowVertexConnectionNumber_le ?_
  rw [hk_lo]
  exact div_two_sub_one_le_rainbowVertexConnectionNumber_cycleGraph hn

/-- Exact classification of `(cycleGraph n).rainbowVertexConnectionNumber` for every `n ≥ 3`
(Li and Liu 2014). -/
theorem rainbowVertexConnectionNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).rainbowVertexConnectionNumber =
      if n ≤ 5 then 1
      else if n = 6 then 2
      else if n ≤ 9 then 3
      else if n = 10 then 4
      else if n ≤ 12 then 5
      else if n = 13 then 6
      else if n = 15 then 7
      else ↑((n + 1) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases h5 : n ≤ 5
  · simp only [h5, ↓reduceIte]
    exact le_antisymm (rainbowVertexConnectionNumber_cycleGraph_le_one hn h5)
      (one_le_rainbowVertexConnectionNumber_of_nonempty _)
  · simp only [h5, ↓reduceIte]
    by_cases h6 : n = 6
    · subst h6
      simp only [↓reduceIte]
      exact rainbowVertexConnectionNumber_eq_of_isK_and_diam (by omega)
        isKRainbowVertexColored_cycleGraph_six rfl
    · simp only [h6, ↓reduceIte]
      by_cases h9 : n ≤ 9
      · simp only [h9, ↓reduceIte]
        have hn789 : n = 7 ∨ n = 8 ∨ n = 9 := by omega
        rcases hn789 with rfl | rfl | rfl
        · rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl,
            rainbowVertexConnectionNumber_eq_add_one_iff]
          exact ⟨isKRainbowVertexColored_cycleGraph_seven,
            not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd (m := 3) (by omega)
              (by decide)⟩
        · exact rainbowVertexConnectionNumber_eq_of_isK_and_diam (by omega)
            isKRainbowVertexColored_cycleGraph_eight rfl
        · exact rainbowVertexConnectionNumber_eq_of_isK_and_diam (by omega)
            isKRainbowVertexColored_cycleGraph_nine rfl
      · simp only [h9, ↓reduceIte]
        by_cases h10 : n = 10
        · subst h10
          simp only [↓reduceIte]
          exact rainbowVertexConnectionNumber_eq_of_isK_and_diam (by omega)
            isKRainbowVertexColored_cycleGraph_ten rfl
        · simp only [h10, ↓reduceIte]
          by_cases h12 : n ≤ 12
          · simp only [h12, ↓reduceIte]
            rcases (by omega : n = 11 ∨ n = 12) with rfl | rfl
            · rw [show (5 : ℕ∞) = ((4 : ℕ) : ℕ∞) + 1 by rfl,
                rainbowVertexConnectionNumber_eq_add_one_iff]
              exact ⟨isKRainbowVertexColored_cycleGraph_eleven,
                not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd (m := 5) (by omega)
                  (by decide)⟩
            · exact rainbowVertexConnectionNumber_eq_of_isK_and_diam (by omega)
                isKRainbowVertexColored_cycleGraph_twelve rfl
          · simp only [h12, ↓reduceIte]
            by_cases h13 : n = 13
            · subst h13
              simp only [↓reduceIte]
              rw [show (6 : ℕ∞) = ((5 : ℕ) : ℕ∞) + 1 by rfl,
                rainbowVertexConnectionNumber_eq_add_one_iff]
              exact ⟨isKRainbowVertexColored_cycleGraph_thirteen,
                not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd (m := 6) (by omega)
                  (by decide)⟩
            · simp only [h13, ↓reduceIte]
              by_cases h15 : n = 15
              · subst h15
                simp only [↓reduceIte]
                rw [show (7 : ℕ∞) = ((6 : ℕ) : ℕ∞) + 1 by rfl,
                  rainbowVertexConnectionNumber_eq_add_one_iff]
                exact ⟨isKRainbowVertexColored_cycleGraph_fifteen,
                  not_isKRainbowVertexColored_cycleGraph_of_odd_not_dvd (m := 7) (by omega)
                    (by decide)⟩
              · simp only [h15, ↓reduceIte]
                have hasym : n = 14 ∨ 16 ≤ n := by omega
                have hcast : (((n + 1) / 2 : ℕ) : ℕ∞) =
                    (((n + 1) / 2 - 1 : ℕ) : ℕ∞) + 1 := by
                  norm_cast
                  omega
                rw [hcast, rainbowVertexConnectionNumber_eq_add_one_iff]
                refine ⟨?_, not_isKRainbowVertexColored_cycleGraph_asymptotic hasym⟩
                have hle := rainbowVertexConnectionNumber_cycleGraph_le_half_ceil hn
                rw [rainbowVertexConnectionNumber_le_iff_isKRainbowVertexColored] at hle
                have hsub : (n + 1) / 2 - 1 + 1 = (n + 1) / 2 := by omega
                rwa [hsub]

/-- Three-branch ceiling-half form of the cycle rainbow vertex connection number for `n ≥ 3`:
`⌈n / 2⌉ - 2` for `n ∈ {5, 9}`, `⌈n / 2⌉` for `n = 14` or `n ≥ 16`, and `⌈n / 2⌉ - 1`
otherwise. -/
theorem rainbowVertexConnectionNumber_cycleGraph_eq_half_ceil {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).rainbowVertexConnectionNumber =
      if n = 5 ∨ n = 9 then ↑((n + 1) / 2 - 2)
      else if n = 14 ∨ 16 ≤ n then ↑((n + 1) / 2)
      else ↑((n + 1) / 2 - 1) := by
  rw [rainbowVertexConnectionNumber_cycleGraph hn]
  by_cases h59 : n = 5 ∨ n = 9
  · rcases h59 with rfl | rfl <;> simp
  · simp only [h59, ↓reduceIte]
    by_cases hasym : n = 14 ∨ 16 ≤ n
    · rcases hasym with rfl | h16
      · simp
      · have h5 : ¬ n ≤ 5 := by omega
        have h6 : n ≠ 6 := by omega
        have h9 : ¬ n ≤ 9 := by omega
        have h10 : n ≠ 10 := by omega
        have h12 : ¬ n ≤ 12 := by omega
        have h13 : n ≠ 13 := by omega
        have h15 : n ≠ 15 := by omega
        simp [h5, h6, h9, h10, h12, h13, h15, h16]
    · have hcases : n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
          n = 13 ∨ n = 15 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Concrete witness on the triangle: `(cycleGraph 3).rainbowVertexConnectionNumber = 1`. -/
theorem rainbowVertexConnectionNumber_cycleGraph_three :
    (cycleGraph 3).rainbowVertexConnectionNumber = 1 := by
  rw [rainbowVertexConnectionNumber_cycleGraph (by omega)]
  simp

/-- Concrete witness on `C₆`: `(cycleGraph 6).rainbowVertexConnectionNumber = 2`. -/
theorem rainbowVertexConnectionNumber_cycleGraph_six :
    (cycleGraph 6).rainbowVertexConnectionNumber = 2 := by
  rw [rainbowVertexConnectionNumber_cycleGraph (by omega)]
  simp

/-- Concrete witness on `C₁₁`: `(cycleGraph 11).rainbowVertexConnectionNumber = 5`. -/
theorem rainbowVertexConnectionNumber_cycleGraph_eleven :
    (cycleGraph 11).rainbowVertexConnectionNumber = 5 := by
  rw [rainbowVertexConnectionNumber_cycleGraph (by omega)]
  simp

/-- Concrete witness on `C₁₄` (smallest asymptotic tight cycle):
`(cycleGraph 14).rainbowVertexConnectionNumber = 7`. -/
theorem rainbowVertexConnectionNumber_cycleGraph_fourteen :
    (cycleGraph 14).rainbowVertexConnectionNumber = 7 := by
  rw [rainbowVertexConnectionNumber_cycleGraph (by omega)]
  simp

end Classification

end SimpleGraph
