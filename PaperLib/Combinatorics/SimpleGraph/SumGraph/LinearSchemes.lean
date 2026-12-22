/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegreeTwoDecomp
public import PaperLib.Combinatorics.SimpleGraph.SumGraph.Basic

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Linear-Range Sum-Labelling Schemes for Matchings and Cycles (`n ≥ 6`)

This module establishes the Singla–Tiwari–Tripathi linear-range sum-labelling constructions for
`1`-regular matchings and cycles of length at least `6`, proved under standard Lean axioms:

- **`1`-regular matchings (`PaperLib.SimpleGraph.matchingGraph`,
  `PaperLib.SimpleGraph.apMatchingLabel`)**: interleaved arithmetic progressions
  `(x + i * d, y - i * d)` with single isolate `x + y`, yielding `sumNumber (matchingGraph m) = 1`
  and `sumRangeNumber (matchingGraph m) ≤ 4 * m - 1` (`m ≥ 1`).
- **Linear-range cycle schemes (`PaperLib.SimpleGraph.sttEvenCycleLabel`,
  `PaperLib.SimpleGraph.sttOddCycleLabel`)**: explicit `2`-isolate sum labellings for even cycles
  `n ≥ 6` and odd cycles `n ≥ 7`, proving `sumNumber (cycleGraph n) = 2` and
  `2 * n - 2 ≤ sumRangeNumber (cycleGraph n) ≤ 2 * n - 1` for every `n ≥ 6`.

## Main definitions

- `PaperLib.SimpleGraph.matchingGraph`, `PaperLib.SimpleGraph.apMatchingLabel`.
- `PaperLib.SimpleGraph.sttEvenCycleLabel`, `PaperLib.SimpleGraph.sttOddCycleLabel`.

## Main results

- `PaperLib.SimpleGraph.cycleGraph_adj_iff_val`.
- `PaperLib.SimpleGraph.hasNoIsolatedVertices_matchingGraph`,
  `PaperLib.SimpleGraph.isSumLabeling_apMatchingLabel`,
  `PaperLib.SimpleGraph.sumNumber_matchingGraph`,
  `PaperLib.SimpleGraph.sumRangeNumber_matchingGraph_le`.
- `PaperLib.SimpleGraph.isSumLabeling_sttEvenCycleLabel`,
  `PaperLib.SimpleGraph.sttEvenCycleLabel_invariants`,
  `PaperLib.SimpleGraph.isSumLabeling_sttOddCycleLabel`,
  `PaperLib.SimpleGraph.sttOddCycleLabel_invariants`.
- `PaperLib.SimpleGraph.sumNumber_cycleGraph_of_six_le`,
  `PaperLib.SimpleGraph.sumRangeNumber_cycleGraph_of_six_le`.

## References

- S. Singla, A. Tiwari, and A. Tripathi, *Some results on the spum of graphs*, Discrete Applied
  Mathematics 298 (2021), 166–176, doi:10.1016/j.dam.2021.03.025.
* Henning Fernau, Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two*, arXiv:2301.02178
  (2023) (source licensed under CC BY 4.0).

## Tags

sum graph, sum range number, matching graph, cycle graph, linear scheme
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, hn⟩ => absurd hn (by omega)

/-! ### 1. Explicit Value Adjacency on `cycleGraph n` -/

section CycleAdj

/-- Explicit `ℕ`-value adjacency characterization on `cycleGraph n` (`n ≥ 3`). -/
theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hval_add : ∀ x : Fin n, (x + 1).val = if x.val + 1 = n then 0 else x.val + 1 := fun x ↦ by
    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have hlt := u.isLt
      have h1 := hval_add u
      split_ifs at h1 with h
      · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))
      · exact Or.inl h1.symm
    · have hlt := v.isLt
      have h1 := hval_add v
      split_ifs at h1 with h
      · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))
      · exact Or.inr (Or.inl h1.symm)
  · rintro (h | h | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · have hv : v = u + 1 := Fin.ext (by rw [hval_add u]; split_ifs <;> omega)
      rw [hv]
      exact TauCeti.cycleGraph_adj_add_one hn u
    · have hu : u = v + 1 := Fin.ext (by rw [hval_add v]; split_ifs <;> omega)
      rw [hu]
      exact (TauCeti.cycleGraph_adj_add_one hn v).symm
    · have huv : u = v + 1 := Fin.ext (by rw [hval_add v]; split_ifs <;> omega)
      rw [huv]
      exact (TauCeti.cycleGraph_adj_add_one hn v).symm
    · have hvu : v = u + 1 := Fin.ext (by rw [hval_add u]; split_ifs <;> omega)
      rw [hvu]
      exact TauCeti.cycleGraph_adj_add_one hn u

end CycleAdj

/-! ### 2. Arithmetic-Progression Scheme for `1`-Regular Matchings -/

section Matchings

/-- A `1`-regular graph consisting of `m` disjoint edges `{(i, 0), (i, 1)}` for `i : Fin m`. -/
@[expose]
def matchingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

@[simp]
theorem matchingGraph_adj {m : ℕ} {p q : Fin m × Fin 2} :
    (matchingGraph m).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- Decidable adjacency instance on `matchingGraph m`. -/
instance instDecidableRelMatchingGraphAdj (m : ℕ) : DecidableRel (matchingGraph m).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `matchingGraph m` has no isolated vertices. -/
theorem hasNoIsolatedVertices_matchingGraph (m : ℕ) :
    (matchingGraph m).HasNoIsolatedVertices := by
  rintro ⟨i, a⟩
  fin_cases a
  · exact ⟨⟨i, 1⟩, rfl, Fin.zero_ne_one⟩
  · exact ⟨⟨i, 0⟩, rfl, Fin.zero_ne_one.symm⟩

/-- Generalized arithmetic-progression sum labelling `(x + i*d, y - i*d)` with isolate `x + y`
for `matchingGraph m ⊕g ⊥₁`. -/
@[expose]
def apMatchingLabel (x y d m : ℕ) : (Fin m × Fin 2) ⊕ Fin 1 → ℕ
  | .inl (i, a) => if a = 0 then x + i.val * d else y - i.val * d
  | .inr _ => x + y

/-- The generalized arithmetic-progression labelling `apMatchingLabel x y d m` is a valid sum
labelling of `matchingGraph m ⊕g ⊥₁` whenever `0 < x`, `0 < d`,
`x + (m - 1) * d < y - (m - 1) * d`, and `y < 2 * x + d < x + y`. -/
theorem isSumLabeling_apMatchingLabel {x y d m : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hdisj : x + (m - 1) * d < y - (m - 1) * d) (hlb : y < 2 * x + d)
    (hub : 2 * x + d < x + y) :
    IsSumLabeling (matchingGraph m ⊕g (⊥ : SimpleGraph (Fin 1))) (apMatchingLabel x y d m) := by
  have him_le : ∀ i : Fin m, i.val * d ≤ (m - 1) * d := fun i ↦
    Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt i.isLt)
  have hle_max : ∀ i : Fin m, x + i.val * d ≤ x + (m - 1) * d := fun i ↦ by
    have := him_le i; omega
  have hge_min : ∀ i : Fin m, y - (m - 1) * d ≤ y - i.val * d := fun i ↦ by
    have := him_le i; omega
  have hrange_lt : ∀ p : Fin m × Fin 2,
      x ≤ apMatchingLabel x y d m (.inl p) ∧ apMatchingLabel x y d m (.inl p) ≤ y := by
    rintro ⟨i, a⟩
    have h1 := hle_max i; have h2 := hge_min i
    fin_cases a <;> dsimp [apMatchingLabel] <;> omega
  have hxd_gt : (m - 1) * d < x := by
    rcases Nat.eq_zero_or_pos (m - 1) with hm1 | hm1
    · rw [hm1, Nat.zero_mul]; exact hx
    · have hd_le : d ≤ (m - 1) * d := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right d hm1
      omega
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | _)
    · exact lt_of_lt_of_le hx (hrange_lt p).1
    · simp [apMatchingLabel]; omega
  · rintro (⟨i, a⟩ | _) (⟨j, b⟩ | _) heq
    · have hi1 := hle_max i; have hi2 := hge_min i
      have hj1 := hle_max j; have hj2 := hge_min j
      fin_cases a <;> fin_cases b <;> dsimp [apMatchingLabel] at heq
      · have : i.val * d = j.val * d := by omega
        exact congrArg Sum.inl (Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hd this)) rfl)
      · omega
      · omega
      · have hle_i : i.val * d ≤ y := by
          have := him_le i; omega
        have hle_j : j.val * d ≤ y := by
          have := him_le j; omega
        have : i.val * d = j.val * d := by omega
        exact congrArg Sum.inl (Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hd this)) rfl)
    · have := (hrange_lt (i, a)).2
      change apMatchingLabel x y d m (.inl (i, a)) = x + y at heq
      omega
    · have := (hrange_lt (j, b)).2
      change x + y = apMatchingLabel x y d m (.inl (j, b)) at heq
      omega
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro ⟨i, a⟩ ⟨j, b⟩ huv
    have hi_le := him_le i; have hj_le := him_le j
    have hsum_same : ∀ r : Fin m, (x + r.val * d) + (y - r.val * d) = x + y := fun r ↦ by
      have := him_le r; omega
    constructor
    · intro hadj
      obtain ⟨rfl, hab⟩ := hadj
      refine ⟨.inr 0, ?_⟩
      fin_cases a <;> fin_cases b <;> dsimp [apMatchingLabel]
      · exact absurd rfl hab
      · exact hsum_same i
      · rw [add_comm]; exact hsum_same i
      · exact absurd rfl hab
    · rintro ⟨z, hz⟩
      have hz_gt : apMatchingLabel x y d m z ≤ x + y := by
        rcases z with p | _
        · exact (hrange_lt p).2.trans (Nat.le_add_left y x)
        · simp [apMatchingLabel]
      fin_cases a <;> fin_cases b <;> dsimp [apMatchingLabel] at hz
      · have hne : i.val ≠ j.val := fun h ↦ huv (Prod.ext (Fin.ext h) rfl)
        have h2sum : 2 * x + d ≤ (x + i.val * d) + (x + j.val * d) := by
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have : (i.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d h
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (j.val + 1) * d ≤ i.val * d := Nat.mul_le_mul_right d h
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hsum_lt : (x + i.val * d) + (x + j.val * d) < x + y := by
          have := hle_max i; have := hle_max j; omega
        rcases z with ⟨k, c⟩ | _
        · have := (hrange_lt (k, c)).2
          change (x + i.val * d) + (x + j.val * d) = apMatchingLabel x y d m (.inl (k, c)) at hz
          omega
        · change (x + i.val * d) + (x + j.val * d) = x + y at hz
          omega
      · by_cases hij : i = j
        · exact ⟨hij, Fin.zero_ne_one⟩
        · exfalso
          have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          have hgt_y : y < (x + i.val * d) + (y - j.val * d) := by
            have := hle_max i; have := hge_min j; omega
          have hne_xy : (x + i.val * d) + (y - j.val * d) ≠ x + y := by
            intro heq
            have hmul : i.val * d = j.val * d := by omega
            exact hne (Nat.eq_of_mul_eq_mul_right hd hmul)
          rcases z with ⟨k, c⟩ | _
          · have hle_kc := (hrange_lt (k, c)).2
            change (x + i.val * d) + (y - j.val * d) = apMatchingLabel x y d m (.inl (k, c)) at hz
            rw [hz] at hgt_y
            exact absurd hle_kc (not_le_of_gt hgt_y)
          · change (x + i.val * d) + (y - j.val * d) = x + y at hz
            exact hne_xy hz
      · by_cases hij : i = j
        · exact ⟨hij, Fin.zero_ne_one.symm⟩
        · exfalso
          have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          have hgt_y : y < (y - i.val * d) + (x + j.val * d) := by
            have := hge_min i; have := hle_max j; omega
          have hne_xy : (y - i.val * d) + (x + j.val * d) ≠ x + y := by
            intro heq
            have hmul : i.val * d = j.val * d := by omega
            exact hne (Nat.eq_of_mul_eq_mul_right hd hmul)
          rcases z with ⟨k, c⟩ | _
          · have hle_kc := (hrange_lt (k, c)).2
            change (y - i.val * d) + (x + j.val * d) = apMatchingLabel x y d m (.inl (k, c)) at hz
            rw [hz] at hgt_y
            exact absurd hle_kc (not_le_of_gt hgt_y)
          · change (y - i.val * d) + (x + j.val * d) = x + y at hz
            exact hne_xy hz
      · have hgt_xy : x + y < (y - i.val * d) + (y - j.val * d) := by
          have := hge_min i; have := hge_min j
          have h1 := hle_max i; have h2 := hle_max j
          omega
        change (y - i.val * d) + (y - j.val * d) = apMatchingLabel x y d m z at hz
        omega
  · intro p _ z hz
    have hp := (hrange_lt p).1
    have hz_le : apMatchingLabel x y d m z ≤ x + y := by
      rcases z with q | _
      · exact (hrange_lt q).2.trans (Nat.le_add_left y x)
      · simp [apMatchingLabel]
    change apMatchingLabel x y d m (.inl p) + (x + y) = apMatchingLabel x y d m z at hz
    omega
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

private def matchingGraph_one_iso_pathGraph_two : matchingGraph 1 ≃g pathGraph 2 where
  toEquiv :=
    { toFun := fun ⟨_, a⟩ ↦ a
      invFun := fun a ↦ (0, a)
      left_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    fin_cases a <;> fin_cases b <;> decide

/-- Linear range bound `(matchingGraph m).sumRangeNumber ≤ 4 * m - 1` (`1 ≤ m`,
Singla–Tiwari–Tripathi 2021). -/
theorem sumRangeNumber_matchingGraph_le {m : ℕ} (hm : 1 ≤ m) :
    sumRangeNumber (matchingGraph m) ≤ 4 * m - 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [Iso.sumRangeNumber_eq matchingGraph_one_iso_pathGraph_two, sumRangeNumber_pathGraph_two]
    decide
  · have hm2 : 2 ≤ m := by omega
    have h1 : 2 * m + (m - 1) * 1 < 4 * m - 1 - (m - 1) * 1 := by
      rw [Nat.mul_one]
      omega
    have hf := isSumLabeling_apMatchingLabel (x := 2 * m) (y := 4 * m - 1) (d := 1) (m := m)
      (by omega) Nat.one_pos h1 (by omega) (by omega)
    refine (sumRangeNumber_le hf).trans ?_
    rw [labelingRange_le_iff]
    rintro (⟨i, a⟩ | _) (⟨j, b⟩ | _)
    · fin_cases a <;> fin_cases b <;> dsimp [apMatchingLabel] <;>
        have hi := i.isLt <;> have hj := j.isLt <;> rw [Nat.mul_one] <;> omega
    · fin_cases a <;> dsimp [apMatchingLabel] <;> have hi := i.isLt <;> omega
    · fin_cases b <;> dsimp [apMatchingLabel] <;> have hj := j.isLt <;> omega
    · dsimp [apMatchingLabel]; omega

/-- Every nonempty `1`-regular matching graph `matchingGraph m` (`1 ≤ m`) has sum number `1`. -/
theorem sumNumber_matchingGraph {m : ℕ} (hm : 1 ≤ m) : sumNumber (matchingGraph m) = 1 := by
  apply le_antisymm
  · by_cases hm1 : m = 1
    · subst hm1
      exact ((Iso.sumNumber_eq matchingGraph_one_iso_pathGraph_two).trans
        sumNumber_pathGraph_two).le
    · have hm2 : 2 ≤ m := by omega
      have h1 : 2 * m + (m - 1) * 1 < 4 * m - 1 - (m - 1) * 1 := by
        rw [Nat.mul_one]; omega
      exact sumNumber_le_of_isSumGraph (isSumGraph_iff.mpr ⟨_, isSumLabeling_apMatchingLabel
        (x := 2 * m) (y := 4 * m - 1) (d := 1) (m := m)
        (by omega) Nat.one_pos h1 (by omega) (by omega)⟩)
  · have : Nonempty (Fin m × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
    exact sumNumber_pos_of_hasNoIsolatedVertices (hasNoIsolatedVertices_matchingGraph m)

end Matchings

/-! ### 3. Singla–Tiwari–Tripathi Linear-Range Schemes for Cycles (`n ≥ 6`) -/

section STTCycles

/-- Singla–Tiwari–Tripathi linear-range `2`-isolate sum labelling for even cycles `cycleGraph n`
(`Even n`, `6 ≤ n`) with vertex labels `[n - 2, 2n - 3]` and isolates `3n - 5, 3n - 3`. -/
@[expose]
def sttEvenCycleLabel (n : ℕ) : Fin n ⊕ Fin 2 → ℕ :=
  Sum.elim (fun i : Fin n ↦ if i.val % 2 = 0 then n - 2 + i.val else 2 * n - 2 - i.val)
    ![3 * n - 5, 3 * n - 3]

@[simp]
theorem sttEvenCycleLabel_inl (n : ℕ) (i : Fin n) :
    sttEvenCycleLabel n (.inl i) =
      if i.val % 2 = 0 then n - 2 + i.val else 2 * n - 2 - i.val := rfl

@[simp]
theorem sttEvenCycleLabel_inr (n : ℕ) (k : Fin 2) :
    sttEvenCycleLabel n (.inr k) = ![3 * n - 5, 3 * n - 3] k := rfl

/-- Sum-labelling validity and label/isolate separation invariants of `sttEvenCycleLabel n` for
even `n ≥ 6`. -/
theorem sttEvenCycleLabel_invariants {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (sttEvenCycleLabel n) ∧
    (∀ v : Fin n, n - 2 ≤ sttEvenCycleLabel n (.inl v)) ∧
    (∀ v : Fin n, sttEvenCycleLabel n (.inl v) < sttEvenCycleLabel n (.inr 0)) ∧
    sttEvenCycleLabel n (.inr 0) < sttEvenCycleLabel n (.inr 1) ∧
    sttEvenCycleLabel n (.inr 1) - sttEvenCycleLabel n (.inr 0) ∉
      Set.range (sttEvenCycleLabel n ∘ Sum.inl) ∧
    sttEvenCycleLabel n (.inr 1) ≠ 2 * sttEvenCycleLabel n (.inr 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := even_iff_exists_two_mul.mp heven
  have hm : 3 ≤ m := by omega
  have hf_even : ∀ i : Fin (2 * m), i.val % 2 = 0 →
      sttEvenCycleLabel (2 * m) (.inl i) = 2 * m - 2 + i.val := fun i hp ↦ by
    simp [hp]
  have hf_odd : ∀ i : Fin (2 * m), i.val % 2 ≠ 0 →
      sttEvenCycleLabel (2 * m) (.inl i) = 4 * m - 2 - i.val := fun i hp ↦ by
    simp only [sttEvenCycleLabel_inl, hp, ↓reduceIte]
    omega
  have hf_inr0 : sttEvenCycleLabel (2 * m) (.inr 0) = 6 * m - 5 := by
    simp [sttEvenCycleLabel_inr]; omega
  have hf_inr1 : sttEvenCycleLabel (2 * m) (.inr 1) = 6 * m - 3 := by
    simp [sttEvenCycleLabel_inr]; omega
  have hf_bounds : ∀ i : Fin (2 * m),
      2 * m - 2 ≤ sttEvenCycleLabel (2 * m) (.inl i) ∧
      sttEvenCycleLabel (2 * m) (.inl i) ≤ 4 * m - 3 := fun i ↦ by
    have hi := i.isLt
    by_cases hp : i.val % 2 = 0
    · rw [hf_even i hp]; omega
    · rw [hf_odd i hp]; omega
  have hf_mod : ∀ i : Fin (2 * m), sttEvenCycleLabel (2 * m) (.inl i) % 2 = i.val % 2 :=
    fun i ↦ by
      have hi := i.isLt
      by_cases hp : i.val % 2 = 0
      · rw [hf_even i hp]; omega
      · rw [hf_odd i hp]; omega
  have his :
      IsSumLabeling (cycleGraph (2 * m) ⊕g (⊥ : SimpleGraph (Fin 2)))
        (sttEvenCycleLabel (2 * m)) := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | k)
      · have := (hf_bounds i).1; omega
      · induction k using fin2_cases
        · rw [hf_inr0]; omega
        · rw [hf_inr1]; omega
    · rintro (i | k) (j | l) heq
      · have hm1 := hf_mod i; have hm2 := hf_mod j
        have hi := i.isLt; have hj := j.isLt
        by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : j.val % 2 = 0
        · rw [hf_even i hpi, hf_even j hpj] at heq
          exact congrArg Sum.inl (Fin.ext (by omega))
        · omega
        · omega
        · rw [hf_odd i hpi, hf_odd j hpj] at heq
          exact congrArg Sum.inl (Fin.ext (by omega))
      · have := (hf_bounds i).2
        induction l using fin2_cases
        · rw [hf_inr0] at heq; omega
        · rw [hf_inr1] at heq; omega
      · have := (hf_bounds j).2
        induction k using fin2_cases
        · rw [hf_inr0] at heq; omega
        · rw [hf_inr1] at heq; omega
      · induction k using fin2_cases <;> induction l using fin2_cases <;>
          first | rfl | (rw [hf_inr0, hf_inr1] at heq; omega)
    · intro i j hij
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hi := i.isLt; have hj := j.isLt
      rw [cycleGraph_adj_iff_val (by omega)]
      constructor
      · rintro (h | h | ⟨hi0, hj1⟩ | ⟨hj0, hi1⟩)
        · by_cases hpi : i.val % 2 = 0
          · have hpj : j.val % 2 ≠ 0 := by omega
            refine ⟨.inr 0, ?_⟩
            rw [hf_even i hpi, hf_odd j hpj, hf_inr0]; omega
          · have hpj : j.val % 2 = 0 := by omega
            refine ⟨.inr 1, ?_⟩
            rw [hf_odd i hpi, hf_even j hpj, hf_inr1]; omega
        · by_cases hpj : j.val % 2 = 0
          · have hpi : i.val % 2 ≠ 0 := by omega
            refine ⟨.inr 0, ?_⟩
            rw [hf_odd i hpi, hf_even j hpj, hf_inr0]; omega
          · have hpi : i.val % 2 = 0 := by omega
            refine ⟨.inr 1, ?_⟩
            rw [hf_even i hpi, hf_odd j hpj, hf_inr1]; omega
        · refine ⟨.inl ⟨1, by omega⟩, ?_⟩
          have hpi : i.val % 2 = 0 := by omega
          have hpj : j.val % 2 ≠ 0 := by omega
          rw [hf_even i hpi, hf_odd j hpj, hf_odd ⟨1, by omega⟩ (by dsimp only; omega)]
          dsimp only; omega
        · refine ⟨.inl ⟨1, by omega⟩, ?_⟩
          have hpj : j.val % 2 = 0 := by omega
          have hpi : i.val % 2 ≠ 0 := by omega
          rw [hf_odd i hpi, hf_even j hpj, hf_odd ⟨1, by omega⟩ (by dsimp only; omega)]
          dsimp only; omega
      · rintro ⟨w | k, hw⟩
        · have hw_le := (hf_bounds w).2
          by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : j.val % 2 = 0
          · rw [hf_even i hpi, hf_even j hpj] at hw; omega
          · rw [hf_even i hpi, hf_odd j hpj] at hw
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · rw [hf_odd i hpi, hf_even j hpj] at hw
            exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
          · rw [hf_odd i hpi, hf_odd j hpj] at hw; omega
        · have hm1 := hf_mod i; have hm2 := hf_mod j
          induction k using fin2_cases
          · rw [hf_inr0] at hw
            by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : j.val % 2 = 0
            · omega
            · rw [hf_even i hpi, hf_odd j hpj] at hw; omega
            · rw [hf_odd i hpi, hf_even j hpj] at hw; omega
            · omega
          · rw [hf_inr1] at hw
            by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : j.val % 2 = 0
            · omega
            · rw [hf_even i hpi, hf_odd j hpj] at hw; omega
            · rw [hf_odd i hpi, hf_even j hpj] at hw; omega
            · omega
    · intro i k z hz
      have h1 := (hf_bounds i).1
      have hk_ge : 6 * m - 5 ≤ sttEvenCycleLabel (2 * m) (.inr k) := by
        induction k using fin2_cases
        · rw [hf_inr0]
        · rw [hf_inr1]; omega
      have hz_le : sttEvenCycleLabel (2 * m) z ≤ 6 * m - 3 := by
        rcases z with w | l
        · exact (hf_bounds w).2.trans (by omega)
        · induction l using fin2_cases
          · rw [hf_inr0]; omega
          · rw [hf_inr1]
      omega
    · intro k l _ z hz
      have hk_ge : 6 * m - 5 ≤ sttEvenCycleLabel (2 * m) (.inr k) := by
        induction k using fin2_cases
        · rw [hf_inr0]
        · rw [hf_inr1]; omega
      have hl_ge : 6 * m - 5 ≤ sttEvenCycleLabel (2 * m) (.inr l) := by
        induction l using fin2_cases
        · rw [hf_inr0]
        · rw [hf_inr1]; omega
      have hz_le : sttEvenCycleLabel (2 * m) z ≤ 6 * m - 3 := by
        rcases z with w | p
        · exact (hf_bounds w).2.trans (by omega)
        · induction p using fin2_cases
          · rw [hf_inr0]; omega
          · rw [hf_inr1]
      omega
  refine ⟨his, fun v ↦ (hf_bounds v).1, fun v ↦ ?_, by rw [hf_inr0, hf_inr1]; omega, ?_,
    by rw [hf_inr0, hf_inr1]; omega⟩
  · have := (hf_bounds v).2; rw [hf_inr0]; omega
  · rintro ⟨i, hi⟩
    have := (hf_bounds i).1
    dsimp only [Function.comp_apply] at hi
    rw [hf_inr0, hf_inr1] at hi; omega

/-- `sttEvenCycleLabel n` is a sum labelling of `cycleGraph n ⊕g ⊥₂` for even `n ≥ 6`. -/
theorem isSumLabeling_sttEvenCycleLabel {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (sttEvenCycleLabel n) :=
  (sttEvenCycleLabel_invariants heven hn).1

/-- Singla–Tiwari–Tripathi linear-range `2`-isolate sum labelling for odd cycles `cycleGraph n`
(`Odd n`, `7 ≤ n`) with vertex labels `[n - 3, 2n - 4]` and isolates `3n - 6, 3n - 4`. -/
@[expose]
def sttOddCycleLabel (n : ℕ) : Fin n ⊕ Fin 2 → ℕ :=
  Sum.elim
    (fun i : Fin n ↦
      if i.val = 0 then n - 3
      else if i.val % 2 = 1 then n - 2 + i.val
      else 2 * n - 3 - i.val)
    ![3 * n - 6, 3 * n - 4]

@[simp]
theorem sttOddCycleLabel_inl (n : ℕ) (i : Fin n) :
    sttOddCycleLabel n (.inl i) =
      if i.val = 0 then n - 3
      else if i.val % 2 = 1 then n - 2 + i.val
      else 2 * n - 3 - i.val := rfl

@[simp]
theorem sttOddCycleLabel_inr (n : ℕ) (k : Fin 2) :
    sttOddCycleLabel n (.inr k) = ![3 * n - 6, 3 * n - 4] k := rfl

/-- Sum-labelling validity and label/isolate separation invariants of `sttOddCycleLabel n` for
odd `n ≥ 7`. -/
theorem sttOddCycleLabel_invariants {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (sttOddCycleLabel n) ∧
    (∀ v : Fin n, n - 3 ≤ sttOddCycleLabel n (.inl v)) ∧
    (∀ v : Fin n, sttOddCycleLabel n (.inl v) < sttOddCycleLabel n (.inr 0)) ∧
    sttOddCycleLabel n (.inr 0) < sttOddCycleLabel n (.inr 1) ∧
    sttOddCycleLabel n (.inr 1) - sttOddCycleLabel n (.inr 0) ∉
      Set.range (sttOddCycleLabel n ∘ Sum.inl) ∧
    sttOddCycleLabel n (.inr 1) ≠ 2 * sttOddCycleLabel n (.inr 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := hodd
  have hm : 3 ≤ m := by omega
  have hf_zero : ∀ i : Fin (2 * m + 1), i.val = 0 →
      sttOddCycleLabel (2 * m + 1) (.inl i) = 2 * m - 2 := fun i h0 ↦ by
    simp [h0]
  have hf_odd : ∀ i : Fin (2 * m + 1), i.val ≠ 0 → i.val % 2 = 1 →
      sttOddCycleLabel (2 * m + 1) (.inl i) = 2 * m - 1 + i.val := fun i h0 hp ↦ by
    simp only [sttOddCycleLabel_inl, h0, ↓reduceIte, hp]; omega
  have hf_even : ∀ i : Fin (2 * m + 1), i.val ≠ 0 → i.val % 2 ≠ 1 →
      sttOddCycleLabel (2 * m + 1) (.inl i) = 4 * m - 1 - i.val := fun i h0 hp ↦ by
    simp only [sttOddCycleLabel_inl, h0, ↓reduceIte, hp]; omega
  have hf_inr0 : sttOddCycleLabel (2 * m + 1) (.inr 0) = 6 * m - 3 := by
    simp [sttOddCycleLabel_inr]; omega
  have hf_inr1 : sttOddCycleLabel (2 * m + 1) (.inr 1) = 6 * m - 1 := by
    simp [sttOddCycleLabel_inr]; omega
  have hf_bounds : ∀ i : Fin (2 * m + 1),
      2 * m - 2 ≤ sttOddCycleLabel (2 * m + 1) (.inl i) ∧
      sttOddCycleLabel (2 * m + 1) (.inl i) ≤ 4 * m - 2 := fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [hf_zero i h0]; omega
    · by_cases hp : i.val % 2 = 1
      · rw [hf_odd i h0 hp]; omega
      · rw [hf_even i h0 hp]; omega
  have hf_mod : ∀ i : Fin (2 * m + 1),
      sttOddCycleLabel (2 * m + 1) (.inl i) % 2 =
        if i.val = 0 ∨ i.val % 2 = 1 then 0 else 1 := fun i ↦ by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [hf_zero i h0]; simp only [h0, true_or, ↓reduceIte]; omega
    · by_cases hp : i.val % 2 = 1
      · rw [hf_odd i h0 hp]; simp only [hp, or_true, ↓reduceIte]; omega
      · rw [hf_even i h0 hp]; simp only [h0, hp, or_self, ↓reduceIte]; omega
  have his :
      IsSumLabeling (cycleGraph (2 * m + 1) ⊕g (⊥ : SimpleGraph (Fin 2)))
        (sttOddCycleLabel (2 * m + 1)) := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | k)
      · have := (hf_bounds i).1; omega
      · induction k using fin2_cases
        · rw [hf_inr0]; omega
        · rw [hf_inr1]; omega
    · rintro (i | k) (j | l) heq
      · have hi := i.isLt; have hj := j.isLt
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · by_cases hpj : j.val % 2 = 1
          · rw [hf_zero i hi0, hf_odd j hj0 hpj] at heq
            exact congrArg Sum.inl (Fin.ext (by omega))
          · rw [hf_zero i hi0, hf_even j hj0 hpj] at heq
            exact congrArg Sum.inl (Fin.ext (by omega))
        · by_cases hpi : i.val % 2 = 1
          · rw [hf_odd i hi0 hpi, hf_zero j hj0] at heq
            exact congrArg Sum.inl (Fin.ext (by omega))
          · rw [hf_even i hi0 hpi, hf_zero j hj0] at heq
            exact congrArg Sum.inl (Fin.ext (by omega))
        · have hm1 := hf_mod i; have hm2 := hf_mod j
          have hmod := congrArg (· % 2) heq
          by_cases hpi : i.val % 2 = 1 <;> by_cases hpj : j.val % 2 = 1
          · rw [hf_odd i hi0 hpi, hf_odd j hj0 hpj] at heq
            exact congrArg Sum.inl (Fin.ext (by omega))
          · simp only [hi0, hj0, hpi, hpj, or_self, or_true, ↓reduceIte] at hm1 hm2; omega
          · simp only [hi0, hj0, hpi, hpj, or_self, or_true, ↓reduceIte] at hm1 hm2; omega
          · rw [hf_even i hi0 hpi, hf_even j hj0 hpj] at heq
            exact congrArg Sum.inl (Fin.ext (by omega))
      · have := (hf_bounds i).2
        induction l using fin2_cases
        · rw [hf_inr0] at heq; omega
        · rw [hf_inr1] at heq; omega
      · have := (hf_bounds j).2
        induction k using fin2_cases
        · rw [hf_inr0] at heq; omega
        · rw [hf_inr1] at heq; omega
      · induction k using fin2_cases <;> induction l using fin2_cases <;>
          first | rfl | (rw [hf_inr0, hf_inr1] at heq; omega)
    · intro i j hij
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hi := i.isLt; have hj := j.isLt
      rw [cycleGraph_adj_iff_val (by omega)]
      constructor
      · rintro (h | h | ⟨hi0, hj1⟩ | ⟨hj0, hi1⟩)
        · by_cases hi0 : i.val = 0
          · have hj1 : j.val = 1 := by omega
            refine ⟨.inl ⟨2 * m - 1, by omega⟩, ?_⟩
            rw [hf_zero i hi0, hf_odd j (by omega) (by omega),
              hf_odd ⟨2 * m - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
            dsimp only; omega
          · by_cases hpi : i.val % 2 = 1
            · refine ⟨.inr 0, ?_⟩
              rw [hf_odd i hi0 hpi, hf_even j (by omega) (by omega), hf_inr0]; omega
            · refine ⟨.inr 1, ?_⟩
              rw [hf_even i hi0 hpi, hf_odd j (by omega) (by omega), hf_inr1]; omega
        · by_cases hj0 : j.val = 0
          · have hi1 : i.val = 1 := by omega
            refine ⟨.inl ⟨2 * m - 1, by omega⟩, ?_⟩
            rw [hf_odd i (by omega) (by omega), hf_zero j hj0,
              hf_odd ⟨2 * m - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
            dsimp only; omega
          · by_cases hpj : j.val % 2 = 1
            · refine ⟨.inr 0, ?_⟩
              rw [hf_even i (by omega) (by omega), hf_odd j hj0 hpj, hf_inr0]; omega
            · refine ⟨.inr 1, ?_⟩
              rw [hf_odd i (by omega) (by omega), hf_even j hj0 hpj, hf_inr1]; omega
        · refine ⟨.inl ⟨2, by omega⟩, ?_⟩
          rw [hf_zero i hi0, hf_even j (by omega) (by omega),
            hf_even ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          dsimp only; omega
        · refine ⟨.inl ⟨2, by omega⟩, ?_⟩
          rw [hf_even i (by omega) (by omega), hf_zero j hj0,
            hf_even ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          dsimp only; omega
      · rintro ⟨w | k, hw⟩
        · have hw_le := (hf_bounds w).2
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · omega
          · by_cases hpj : j.val % 2 = 1
            · rw [hf_zero i hi0, hf_odd j hj0 hpj] at hw; exact Or.inl (by omega)
            · rw [hf_zero i hi0, hf_even j hj0 hpj] at hw
              exact Or.inr (Or.inr (Or.inl ⟨hi0, by omega⟩))
          · by_cases hpi : i.val % 2 = 1
            · rw [hf_odd i hi0 hpi, hf_zero j hj0] at hw; exact Or.inr (Or.inl (by omega))
            · rw [hf_even i hi0 hpi, hf_zero j hj0] at hw
              exact Or.inr (Or.inr (Or.inr ⟨hj0, by omega⟩))
          · by_cases hpi : i.val % 2 = 1 <;> by_cases hpj : j.val % 2 = 1
            · rw [hf_odd i hi0 hpi, hf_odd j hj0 hpj] at hw; omega
            · rw [hf_odd i hi0 hpi, hf_even j hj0 hpj] at hw; omega
            · rw [hf_even i hi0 hpi, hf_odd j hj0 hpj] at hw; omega
            · rw [hf_even i hi0 hpi, hf_even j hj0 hpj] at hw; omega
        · induction k using fin2_cases
          · rw [hf_inr0] at hw
            by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
            · omega
            · by_cases hpj : j.val % 2 = 1
              · rw [hf_zero i hi0, hf_odd j hj0 hpj] at hw; omega
              · rw [hf_zero i hi0, hf_even j hj0 hpj] at hw; omega
            · by_cases hpi : i.val % 2 = 1
              · rw [hf_odd i hi0 hpi, hf_zero j hj0] at hw; omega
              · rw [hf_even i hi0 hpi, hf_zero j hj0] at hw; omega
            · by_cases hpi : i.val % 2 = 1 <;> by_cases hpj : j.val % 2 = 1
              · rw [hf_odd i hi0 hpi, hf_odd j hj0 hpj] at hw; omega
              · rw [hf_odd i hi0 hpi, hf_even j hj0 hpj] at hw; exact Or.inl (by omega)
              · rw [hf_even i hi0 hpi, hf_odd j hj0 hpj] at hw; exact Or.inr (Or.inl (by omega))
              · rw [hf_even i hi0 hpi, hf_even j hj0 hpj] at hw; omega
          · rw [hf_inr1] at hw
            by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
            · omega
            · by_cases hpj : j.val % 2 = 1
              · rw [hf_zero i hi0, hf_odd j hj0 hpj] at hw; omega
              · rw [hf_zero i hi0, hf_even j hj0 hpj] at hw; omega
            · by_cases hpi : i.val % 2 = 1
              · rw [hf_odd i hi0 hpi, hf_zero j hj0] at hw; omega
              · rw [hf_even i hi0 hpi, hf_zero j hj0] at hw; omega
            · by_cases hpi : i.val % 2 = 1 <;> by_cases hpj : j.val % 2 = 1
              · rw [hf_odd i hi0 hpi, hf_odd j hj0 hpj] at hw; omega
              · rw [hf_odd i hi0 hpi, hf_even j hj0 hpj] at hw; exact Or.inr (Or.inl (by omega))
              · rw [hf_even i hi0 hpi, hf_odd j hj0 hpj] at hw; exact Or.inl (by omega)
              · rw [hf_even i hi0 hpi, hf_even j hj0 hpj] at hw; omega
    · intro i k z hz
      have h1 := (hf_bounds i).1
      have hk_ge : 6 * m - 3 ≤ sttOddCycleLabel (2 * m + 1) (.inr k) := by
        induction k using fin2_cases
        · rw [hf_inr0]
        · rw [hf_inr1]; omega
      have hz_le : sttOddCycleLabel (2 * m + 1) z ≤ 6 * m - 1 := by
        rcases z with w | l
        · exact (hf_bounds w).2.trans (by omega)
        · induction l using fin2_cases
          · rw [hf_inr0]; omega
          · rw [hf_inr1]
      omega
    · intro k l _ z hz
      have hk_ge : 6 * m - 3 ≤ sttOddCycleLabel (2 * m + 1) (.inr k) := by
        induction k using fin2_cases
        · rw [hf_inr0]
        · rw [hf_inr1]; omega
      have hl_ge : 6 * m - 3 ≤ sttOddCycleLabel (2 * m + 1) (.inr l) := by
        induction l using fin2_cases
        · rw [hf_inr0]
        · rw [hf_inr1]; omega
      have hz_le : sttOddCycleLabel (2 * m + 1) z ≤ 6 * m - 1 := by
        rcases z with w | p
        · exact (hf_bounds w).2.trans (by omega)
        · induction p using fin2_cases
          · rw [hf_inr0]; omega
          · rw [hf_inr1]
      omega
  refine ⟨his, fun v ↦ (hf_bounds v).1, fun v ↦ ?_, by rw [hf_inr0, hf_inr1]; omega, ?_,
    by rw [hf_inr0, hf_inr1]; omega⟩
  · have := (hf_bounds v).2; rw [hf_inr0]; omega
  · rintro ⟨i, hi⟩
    have := (hf_bounds i).1
    dsimp only [Function.comp_apply] at hi
    rw [hf_inr0, hf_inr1] at hi; omega

/-- `sttOddCycleLabel n` is a sum labelling of `cycleGraph n ⊕g ⊥₂` for odd `n ≥ 7`. -/
theorem isSumLabeling_sttOddCycleLabel {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (sttOddCycleLabel n) :=
  (sttOddCycleLabel_invariants hodd hn).1

/-- Every cycle `cycleGraph n` of length `n ≥ 6` has sum number `2`. -/
theorem sumNumber_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    sumNumber (cycleGraph n) = 2 := by
  apply le_antisymm
  · rcases Nat.even_or_odd n with heven | hodd
    · exact sumNumber_le_of_isSumGraph
        (isSumGraph_iff.mpr ⟨_, isSumLabeling_sttEvenCycleLabel heven hn⟩)
    · have hn7 : 7 ≤ n := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact absurd hodd (by decide)
        · exact hgt
      exact sumNumber_le_of_isSumGraph
        (isSumGraph_iff.mpr ⟨_, isSumLabeling_sttOddCycleLabel hodd hn7⟩)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
      fun _ ↦ cycleGraph_degree_three_le (n := m)
    exact hreg.minDegree_eq ▸ minDegree_le_sumNumber (cycleGraph (m + 3))

/-- Singla–Tiwari–Tripathi range bounds for cycles of length `n ≥ 6`:
`2 * n - 2 ≤ r_σ(C_n) ≤ 2 * n - 1`. -/
theorem sumRangeNumber_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    2 * n - 2 ≤ sumRangeNumber (cycleGraph n) ∧ sumRangeNumber (cycleGraph n) ≤ 2 * n - 1 := by
  refine ⟨?_, ?_⟩
  · classical
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
      fun _ ↦ cycleGraph_degree_three_le (n := m)
    have hnoiso : (cycleGraph (m + 3)).HasNoIsolatedVertices :=
      hasNoIsolatedVertices_cycleGraph (by omega)
    have hlb := two_mul_card_sub_le_sumRangeNumber hnoiso
    rw [Fintype.card_fin, hreg.maxDegree_eq, hreg.minDegree_eq] at hlb
    simpa using hlb
  · rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨his, hlb, hlt0, _, _, _⟩ := sttEvenCycleLabel_invariants heven hn
      refine (sumRangeNumber_le his).trans ?_
      rw [labelingRange_le_iff]
      have hr0 : sttEvenCycleLabel n (.inr 0) = 3 * n - 5 := by simp
      have hr1 : sttEvenCycleLabel n (.inr 1) = 3 * n - 3 := by simp
      rintro (u | i) (v | j)
      · have hu := hlt0 u; have hv := hlb v; rw [hr0] at hu; omega
      · have hu := hlt0 u; rw [hr0] at hu
        induction j using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
      · have hv := hlb v
        induction i using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
      · induction i using fin2_cases <;> induction j using fin2_cases <;> omega
    · have hn7 : 7 ≤ n := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact absurd hodd (by decide)
        · exact hgt
      obtain ⟨his, hlb, hlt0, _, _, _⟩ := sttOddCycleLabel_invariants hodd hn7
      refine (sumRangeNumber_le his).trans ?_
      rw [labelingRange_le_iff]
      have hr0 : sttOddCycleLabel n (.inr 0) = 3 * n - 6 := by simp
      have hr1 : sttOddCycleLabel n (.inr 1) = 3 * n - 4 := by simp
      rintro (u | i) (v | j)
      · have hu := hlt0 u; have hv := hlb v; rw [hr0] at hu; omega
      · have hu := hlt0 u; rw [hr0] at hu
        induction j using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
      · have hv := hlb v
        induction i using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
      · induction i using fin2_cases <;> induction j using fin2_cases <;> omega

end STTCycles

end PaperLib.SimpleGraph
