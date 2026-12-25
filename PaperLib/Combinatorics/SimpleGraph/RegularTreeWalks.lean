module

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SimpleGraph.MooreBound
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Infinite Regular Trees, Tree-Walk Dynamic Programming, and Girth Trace Formulas

Constructs the canonical infinite $k$-regular tree `SimpleGraph.regTreeGraph`, the computable
tree-walk dynamic program `SimpleGraph.regTreeWalkCount` and `SimpleGraph.cycleFreeClosedWalkCount`,
closed-form polynomials and growth inequalities, the bijective covering bridge to closed walks and
adjacency matrix traces up to `egirth`, and `[Nontrivial]` witnesses on $C_4$, $K_4$, $K_{3,3}$,
and $(C_4)^c$.

## Main declarations

- **Canonical $k$-regular tree**: `SimpleGraph.RegTreeVert`, `SimpleGraph.regTreeParent`,
  `SimpleGraph.regTreeDepth`, `SimpleGraph.regTreeGraph`, `SimpleGraph.regTreeNeighbors`,
  `SimpleGraph.instLocallyFiniteRegTreeGraph`, `SimpleGraph.regTreeGraph_isTree`,
  `SimpleGraph.regTreeGraph_isAcyclic`, `SimpleGraph.regTreeGraph_isRegularOfDegree`,
  `SimpleGraph.nontrivial_regTreeVert`, `SimpleGraph.infinite_regTreeVert`.
- **Tree-walk DP and formulas**: `SimpleGraph.regTreeWalkCount`,
  `SimpleGraph.cycleFreeClosedWalkCount`, `SimpleGraph.cycleFreeClosedWalkCount_odd`,
  `SimpleGraph.cycleFreeClosedWalkCount_two`, `SimpleGraph.cycleFreeClosedWalkCount_four`,
  `SimpleGraph.cycleFreeClosedWalkCount_four_int`, `SimpleGraph.cycleFreeClosedWalkCount_four_real`,
  `SimpleGraph.cycleFreeClosedWalkCount_six`, `SimpleGraph.cycleFreeClosedWalkCount_six_real`,
  `SimpleGraph.cycleFreeClosedWalkCount_six_nat`, `SimpleGraph.cycleFreeClosedWalkCount_eight`,
  `SimpleGraph.cycleFreeClosedWalkCount_eight_real`,
  `SimpleGraph.cycleFreeClosedWalkCount_eight_nat`,
  `SimpleGraph.le_cycleFreeClosedWalkCount_two_mul`, `SimpleGraph.sq_cycleFreeClosedWalkCount_lt`.
- **Walk bijection and girth bridge**: `SimpleGraph.regTreeWalkEquivFin`,
  `SimpleGraph.card_regTreeWalk_eq`, `SimpleGraph.card_regTreeClosedWalk_eq`,
  `SimpleGraph.card_closedWalks_eq_cycleFreeClosedWalkCount_of_lt_egirth`,
  `SimpleGraph.card_closedWalks_eq_cycleFreeClosedWalkCount_of_lt`,
  `SimpleGraph.trace_adjMatrix_pow_eq_of_lt_egirth`,
  `SimpleGraph.card_closedWalks_not_isCycle_eq_of_le_egirth`,
  `SimpleGraph.card_closedWalks_not_isCycle_eq`,
  `SimpleGraph.card_closedWalks_isCycle_eq_two_mul`, `SimpleGraph.trace_adjMatrix_pow_egirth_eq`.

## References

* Robert Jajcay, Jorik Jooken, István Porupsánszki, *On vertex-girth-regular graphs:
  (Non-)existence, bounds and enumeration*, arXiv:2408.14557 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. The Canonical Infinite $k$-Regular Tree -/

section RegularTree

/-- Canonical vertex type of the $k$-regular tree (`none` = root; `some (i, l)` stores branch `i`
and child indices `l` head-first toward the root). -/
abbrev RegTreeVert (k : ℕ) : Type := Option (Fin k × List (Fin (k - 1)))

/-- Parent map toward the root `none` in `RegTreeVert k`. -/
@[expose] def regTreeParent {k : ℕ} : RegTreeVert k → Option (RegTreeVert k)
  | none => none
  | some (_, []) => some none
  | some (i, _ :: l) => some (some (i, l))

theorem regTreeParent_def {k : ℕ} (v : RegTreeVert k) :
    regTreeParent v = match v with
      | none => none | some (_, []) => some none | some (i, _ :: l) => some (some (i, l)) := by
  rcases v with _ | ⟨_, _ | _⟩ <;> rfl

@[simp, grind =] theorem regTreeParent_none (k : ℕ) :
    regTreeParent (none : RegTreeVert k) = none := rfl

@[simp, grind =] theorem regTreeParent_some_nil {k : ℕ} (i : Fin k) :
    regTreeParent (some (i, ([] : List (Fin (k - 1))))) = some none := rfl

@[simp, grind =] theorem regTreeParent_some_cons {k : ℕ} (i : Fin k) (c : Fin (k - 1))
    (l : List (Fin (k - 1))) : regTreeParent (some (i, c :: l)) = some (some (i, l)) := rfl

/-- Depth (graph distance from the root `none`) of a vertex in `RegTreeVert k`. -/
@[expose] def regTreeDepth {k : ℕ} : RegTreeVert k → ℕ
  | none => 0
  | some (_, l) => l.length + 1

theorem regTreeDepth_def {k : ℕ} (v : RegTreeVert k) :
    regTreeDepth v = match v with | none => 0 | some (_, l) => l.length + 1 := by
  cases v <;> rfl

@[simp, grind =] theorem regTreeDepth_none (k : ℕ) : regTreeDepth (none : RegTreeVert k) = 0 := rfl

@[simp, grind =] theorem regTreeDepth_some {k : ℕ} (i : Fin k) (l : List (Fin (k - 1))) :
    regTreeDepth (some (i, l)) = l.length + 1 := rfl

/-- Taking `regTreeParent` decreases `regTreeDepth` by `1`. -/
theorem regTreeDepth_of_regTreeParent_eq_some {k : ℕ} {u v : RegTreeVert k}
    (h : regTreeParent v = some u) : regTreeDepth v = regTreeDepth u + 1 := by
  rcases v with _ | ⟨i, _ | ⟨c, l⟩⟩ <;> simp_all <;> subst u <;> simp

/-- The canonical $k$-regular tree on `RegTreeVert k`. -/
@[expose] def regTreeGraph (k : ℕ) : SimpleGraph (RegTreeVert k) where
  Adj u v := regTreeParent v = some u ∨ regTreeParent u = some v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> have := regTreeDepth_of_regTreeParent_eq_some h <;> omega⟩

theorem regTreeGraph_def (k : ℕ) :
    (regTreeGraph k).Adj = fun u v ↦ regTreeParent v = some u ∨ regTreeParent u = some v := rfl

@[simp, grind =] theorem regTreeGraph_adj {k : ℕ} {u v : RegTreeVert k} :
    (regTreeGraph k).Adj u v ↔ regTreeParent v = some u ∨ regTreeParent u = some v := Iff.rfl

/-- Decidable adjacency on `regTreeGraph k`. -/
instance instDecidableRelRegTreeGraphAdj (k : ℕ) : DecidableRel (regTreeGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (regTreeParent v = some u ∨ regTreeParent u = some v))

/-- Explicit finite neighbor set of a vertex in `regTreeGraph k`. -/
@[expose] def regTreeNeighbors (k : ℕ) : RegTreeVert k → Finset (RegTreeVert k)
  | none => Finset.univ.image fun i : Fin k ↦ some (i, [])
  | some (i, []) => insert none (Finset.univ.image fun c : Fin (k - 1) ↦ some (i, [c]))
  | some (i, c₀ :: l) =>
      insert (some (i, l)) (Finset.univ.image fun c : Fin (k - 1) ↦ some (i, c :: c₀ :: l))

theorem regTreeNeighbors_def (k : ℕ) (u : RegTreeVert k) :
    regTreeNeighbors k u = match u with
      | none => Finset.univ.image fun i : Fin k ↦ some (i, [])
      | some (i, []) => insert none (Finset.univ.image fun c : Fin (k - 1) ↦ some (i, [c]))
      | some (i, c₀ :: l) =>
          insert (some (i, l))
            (Finset.univ.image fun c : Fin (k - 1) ↦ some (i, c :: c₀ :: l)) := by
  rcases u with _ | ⟨_, _ | _⟩ <;> rfl

@[simp, grind =]
theorem mem_regTreeNeighbors {k : ℕ} {u v : RegTreeVert k} :
    v ∈ regTreeNeighbors k u ↔ (regTreeGraph k).Adj u v := by
  rcases u with _ | ⟨i, _ | ⟨c₀, l⟩⟩ <;> rcases v with _ | ⟨j, _ | ⟨c, l'⟩⟩ <;>
    simp [regTreeNeighbors] <;> grind

@[simp, grind =]
theorem card_regTreeNeighbors (k : ℕ) (u : RegTreeVert k) :
    (regTreeNeighbors k u).card = k := by
  rcases u with _ | ⟨i, _ | ⟨c₀, l⟩⟩
  · rw [regTreeNeighbors, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  · have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    rw [regTreeNeighbors, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]; omega
  · have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hnot : some (i, l) ∉
        Finset.univ.image (fun c : Fin (k - 1) ↦ some (i, c :: c₀ :: l)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Option.some.injEq,
        Prod.mk.injEq, true_and, not_exists]
      intro c h; have hl := congrArg List.length h; simp only [List.length_cons] at hl; omega
    rw [regTreeNeighbors, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]; omega

/-- Local finiteness of `regTreeGraph k` for all `k : ℕ`. -/
instance instLocallyFiniteRegTreeGraph (k : ℕ) : (regTreeGraph k).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (regTreeNeighbors k u) fun _ ↦ mem_regTreeNeighbors

/-- Every vertex in `regTreeGraph k` has degree `k`. -/
theorem regTreeGraph_isRegularOfDegree (k : ℕ) : (regTreeGraph k).IsRegularOfDegree k := fun u ↦ by
  rw [← (regTreeGraph k).card_neighborFinset_eq_degree]
  have h : (regTreeGraph k).neighborFinset u = regTreeNeighbors k u := by
    ext v; rw [mem_neighborFinset, mem_regTreeNeighbors]
  rw [h, card_regTreeNeighbors]

private lemma reachable_none_regTreeGraph {k : ℕ} (v : RegTreeVert k) :
    (regTreeGraph k).Reachable none v := by
  rcases v with _ | ⟨i, l⟩
  · exact Reachable.refl _
  · induction l with
    | nil => exact Adj.reachable (regTreeGraph_adj.mpr (Or.inl rfl))
    | cons _ _ ih => exact ih.trans (Adj.reachable (regTreeGraph_adj.mpr (Or.inl rfl)))

private lemma regTreeParent_of_adj_depth_le {k : ℕ} {w x : RegTreeVert k}
    (hadj : (regTreeGraph k).Adj w x) (hle : regTreeDepth x ≤ regTreeDepth w) :
    regTreeParent w = some x := by
  rcases regTreeGraph_adj.mp hadj with hchild | hpar
  · have := regTreeDepth_of_regTreeParent_eq_some hchild; omega
  · exact hpar

/-- `regTreeGraph k` is a tree for every `k : ℕ`. -/
theorem regTreeGraph_isTree (k : ℕ) : (regTreeGraph k).IsTree := by
  have hne : Nonempty (RegTreeVert k) := ⟨none⟩
  refine ⟨⟨fun u v ↦ (reachable_none_regTreeGraph u).symm.trans
    (reachable_none_regTreeGraph v)⟩, ?_⟩
  intro v c hc
  obtain ⟨w, hw_fin, hw_max⟩ := Finset.exists_max_image c.support.toFinset regTreeDepth
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_fin
  let c' := c.rotate w hw; have hc' : c'.IsCycle := hc.rotate hw
  have hsnd := regTreeParent_of_adj_depth_le (c'.adj_snd hc'.not_nil)
    (hw_max c'.snd (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c w hw).mp
      (List.mem_of_mem_tail (c'.snd_mem_tail_support hc'.not_nil)))))
  have hpen := regTreeParent_of_adj_depth_le (c'.adj_penultimate hc'.not_nil).symm
    (hw_max c'.penultimate (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c w hw).mp
      (List.mem_of_mem_dropLast (c'.penultimate_mem_dropLast_support hc'.not_nil)))))
  exact hc'.snd_ne_penultimate (Option.some.inj (hsnd.symm.trans hpen))

/-- `regTreeGraph k` is acyclic for every `k : ℕ`. -/
theorem regTreeGraph_isAcyclic (k : ℕ) : (regTreeGraph k).IsAcyclic :=
  (regTreeGraph_isTree k).isAcyclic

/-- For `1 ≤ k`, `RegTreeVert k` is nontrivial. -/
theorem nontrivial_regTreeVert {k : ℕ} (hk : 1 ≤ k) : Nontrivial (RegTreeVert k) :=
  ⟨⟨none, some (⟨0, hk⟩, []), by simp⟩⟩

/-- For `2 ≤ k`, `RegTreeVert k` is infinite. -/
theorem infinite_regTreeVert {k : ℕ} (hk : 2 ≤ k) : Infinite (RegTreeVert k) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (some (⟨0, by omega⟩, List.replicate n ⟨0, by omega⟩) : RegTreeVert k)) ?_
  intro n₁ n₂ h; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
  simpa using congrArg List.length h

end RegularTree

/-! ### 2. Dynamic Program for Tree-Walk Counting, Exact Formulas, and Growth Bounds -/

section TreeWalkDP

/-- Dynamic program counting walks of length `ℓ` in `regTreeGraph k` from depth `d` to root. -/
@[expose] def regTreeWalkCount : ℕ → ℕ → ℕ → ℕ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | ℓ + 1, 0, k => k * regTreeWalkCount ℓ 1 k
  | ℓ + 1, d + 1, k => regTreeWalkCount ℓ d k + (k - 1) * regTreeWalkCount ℓ (d + 2) k

theorem regTreeWalkCount_def (ℓ d k : ℕ) :
    regTreeWalkCount ℓ d k = match ℓ, d with
      | 0, 0 => 1 | 0, _ + 1 => 0 | ℓ' + 1, 0 => k * regTreeWalkCount ℓ' 1 k
      | ℓ' + 1, d' + 1 => regTreeWalkCount ℓ' d' k + (k - 1) * regTreeWalkCount ℓ' (d' + 2) k := by
  cases ℓ <;> cases d <;> rfl

@[simp, grind =] theorem regTreeWalkCount_zero_zero (k : ℕ) : regTreeWalkCount 0 0 k = 1 := rfl

@[simp, grind =] theorem regTreeWalkCount_zero_succ (d k : ℕ) :
    regTreeWalkCount 0 (d + 1) k = 0 := rfl

@[simp, grind =] theorem regTreeWalkCount_succ_zero (ℓ k : ℕ) :
    regTreeWalkCount (ℓ + 1) 0 k = k * regTreeWalkCount ℓ 1 k := rfl

@[simp, grind =] theorem regTreeWalkCount_succ_succ (ℓ d k : ℕ) :
    regTreeWalkCount (ℓ + 1) (d + 1) k =
      regTreeWalkCount ℓ d k + (k - 1) * regTreeWalkCount ℓ (d + 2) k := rfl

/-- Number of closed walks of length `ℓ` at the root of the infinite `k`-regular tree. -/
@[expose] def cycleFreeClosedWalkCount (ℓ k : ℕ) : ℕ := regTreeWalkCount ℓ 0 k

theorem cycleFreeClosedWalkCount_def (ℓ k : ℕ) :
    cycleFreeClosedWalkCount ℓ k = regTreeWalkCount ℓ 0 k := rfl

@[simp, grind =] theorem cycleFreeClosedWalkCount_zero (k : ℕ) :
    cycleFreeClosedWalkCount 0 k = 1 := rfl

@[simp, grind =] theorem cycleFreeClosedWalkCount_succ (ℓ k : ℕ) :
    cycleFreeClosedWalkCount (ℓ + 1) k = k * regTreeWalkCount ℓ 1 k := rfl

private lemma regTreeWalkCount_eq_zero_of_odd_add {ℓ d k : ℕ} (h : (ℓ + d) % 2 = 1) :
    regTreeWalkCount ℓ d k = 0 := by
  induction ℓ generalizing d with
  | zero => cases d with | zero => simp at h | succ _ => simp
  | succ _ ih =>
    cases d with
    | zero => rw [regTreeWalkCount_succ_zero, ih (by omega), mul_zero]
    | succ _ => rw [regTreeWalkCount_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- On the infinite `k`-regular tree, no closed walk has odd length. -/
theorem cycleFreeClosedWalkCount_odd {ℓ k : ℕ} (hℓ : Odd ℓ) : cycleFreeClosedWalkCount ℓ k = 0 := by
  rw [cycleFreeClosedWalkCount_def]
  exact regTreeWalkCount_eq_zero_of_odd_add (by obtain ⟨m, rfl⟩ := hℓ; omega)

/-- Number of closed walks of length `2` at a vertex of the `k`-regular tree: `k`. -/
theorem cycleFreeClosedWalkCount_two (k : ℕ) : cycleFreeClosedWalkCount 2 k = k := by
  rw [cycleFreeClosedWalkCount_def]; simp

/-- Exact integer identity for `cycleFreeClosedWalkCount 4 k` without truncation. -/
theorem cycleFreeClosedWalkCount_four_int (k : ℕ) :
    (cycleFreeClosedWalkCount 4 k : ℤ) = 2 * (k : ℤ) ^ 2 - (k : ℤ) := by
  cases k with
  | zero => rw [cycleFreeClosedWalkCount_def]; simp
  | succ k' =>
    have h4 : cycleFreeClosedWalkCount 4 (k' + 1) = (k' + 1) * (k' + 1 + k') := by
      rw [cycleFreeClosedWalkCount_def]; simp
    rw [h4]; push_cast; ring

/-- Exact real identity for `cycleFreeClosedWalkCount 4 k` without truncation. -/
theorem cycleFreeClosedWalkCount_four_real (k : ℕ) :
    (cycleFreeClosedWalkCount 4 k : ℝ) = 2 * (k : ℝ) ^ 2 - (k : ℝ) := by
  exact_mod_cast cycleFreeClosedWalkCount_four_int k

/-- Number of closed walks of length `4` at a vertex of the `k`-regular tree (`1 ≤ k`). -/
theorem cycleFreeClosedWalkCount_four {k : ℕ} (hk : 1 ≤ k) :
    cycleFreeClosedWalkCount 4 k = 2 * k ^ 2 - k := by
  have hle : k ≤ 2 * k ^ 2 := by nlinarith
  zify [hle]; exact cycleFreeClosedWalkCount_four_int k

private lemma regTreeWalkCount_five_one_succ (k' : ℕ) :
    (regTreeWalkCount 5 1 (k' + 1) : ℤ) =
      5 * ((k' + 1 : ℕ) : ℤ) ^ 2 - 6 * ((k' + 1 : ℕ) : ℤ) + 2 := by
  have h51 : regTreeWalkCount 5 1 (k' + 1) =
      (k' + 1) * (k' + 1 + k') + k' * ((k' + 1 + k') + k') := by simp
  rw [h51]; push_cast; ring

/-- Exact integer identity for `cycleFreeClosedWalkCount 6 k` without truncation. -/
theorem cycleFreeClosedWalkCount_six (k : ℕ) :
    (cycleFreeClosedWalkCount 6 k : ℤ) = 5 * (k : ℤ) ^ 3 - 6 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
  cases k with
  | zero => decide
  | succ k' =>
    rw [cycleFreeClosedWalkCount_succ, Nat.cast_mul, regTreeWalkCount_five_one_succ]; ring

/-- Exact real identity for `cycleFreeClosedWalkCount 6 k` without truncation. -/
theorem cycleFreeClosedWalkCount_six_real (k : ℕ) :
    (cycleFreeClosedWalkCount 6 k : ℝ) = 5 * (k : ℝ) ^ 3 - 6 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
  exact_mod_cast cycleFreeClosedWalkCount_six k

/-- Natural-number identity for `cycleFreeClosedWalkCount 6 k` when `2 ≤ k`. -/
theorem cycleFreeClosedWalkCount_six_nat {k : ℕ} (hk : 2 ≤ k) :
    cycleFreeClosedWalkCount 6 k = 5 * k ^ 3 - 6 * k ^ 2 + 2 * k := by
  have hle : 6 * k ^ 2 ≤ 5 * k ^ 3 := by
    have : 2 * (5 * k ^ 2) ≤ k * (5 * k ^ 2) := Nat.mul_le_mul_right _ hk
    nlinarith
  zify [hle]; exact cycleFreeClosedWalkCount_six k

private lemma regTreeWalkCount_seven_one_succ (k' : ℕ) :
    (regTreeWalkCount 7 1 (k' + 1) : ℤ) =
      14 * ((k' + 1 : ℕ) : ℤ) ^ 3 - 28 * ((k' + 1 : ℕ) : ℤ) ^ 2 +
        20 * ((k' + 1 : ℕ) : ℤ) - 5 := by
  have h62 : regTreeWalkCount 6 2 (k' + 1) =
      regTreeWalkCount 5 1 (k' + 1) + k' * (((k' + 1 + k') + k') + k') := by simp
  have h71 : regTreeWalkCount 7 1 (k' + 1) =
      cycleFreeClosedWalkCount 6 (k' + 1) + k' * regTreeWalkCount 6 2 (k' + 1) := rfl
  rw [h71]; push_cast; rw [cycleFreeClosedWalkCount_six, h62]
  push_cast; rw [regTreeWalkCount_five_one_succ]; push_cast; ring

/-- Exact integer identity for `cycleFreeClosedWalkCount 8 k` without truncation. -/
theorem cycleFreeClosedWalkCount_eight (k : ℕ) :
    (cycleFreeClosedWalkCount 8 k : ℤ) =
      14 * (k : ℤ) ^ 4 - 28 * (k : ℤ) ^ 3 + 20 * (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  cases k with
  | zero => decide
  | succ k' =>
    rw [cycleFreeClosedWalkCount_succ, Nat.cast_mul, regTreeWalkCount_seven_one_succ]; ring

/-- Exact real identity for `cycleFreeClosedWalkCount 8 k` without truncation. -/
theorem cycleFreeClosedWalkCount_eight_real (k : ℕ) :
    (cycleFreeClosedWalkCount 8 k : ℝ) =
      14 * (k : ℝ) ^ 4 - 28 * (k : ℝ) ^ 3 + 20 * (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
  exact_mod_cast cycleFreeClosedWalkCount_eight k

/-- Natural-number identity for `cycleFreeClosedWalkCount 8 k` when `2 ≤ k`. -/
theorem cycleFreeClosedWalkCount_eight_nat {k : ℕ} (hk : 2 ≤ k) :
    cycleFreeClosedWalkCount 8 k = 14 * k ^ 4 - 28 * k ^ 3 + 20 * k ^ 2 - 5 * k := by
  have hle1 : 28 * k ^ 3 ≤ 14 * k ^ 4 := by
    have : 2 * (14 * k ^ 3) ≤ k * (14 * k ^ 3) := Nat.mul_le_mul_right _ hk; linarith
  have hle2 : 5 * k ≤ 14 * k ^ 4 - 28 * k ^ 3 + 20 * k ^ 2 := by
    have h2 : 5 * k ≤ 20 * k ^ 2 := by nlinarith
    omega
  zify [hle1, hle2]; exact cycleFreeClosedWalkCount_eight k

private lemma one_le_regTreeWalkCount_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    1 ≤ regTreeWalkCount (2 * n + 1) 1 k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : 1 ≤ k * regTreeWalkCount (2 * n + 1) 1 k := Nat.mul_pos hk ih
    change 1 ≤ k * regTreeWalkCount (2 * n + 1) 1 k + (k - 1) * regTreeWalkCount (2 * n + 2) 2 k
    omega

/-- For `2 ≤ k` and `1 ≤ m`, there are at least `k` cycle-free closed walks of length `2 * m`. -/
theorem le_cycleFreeClosedWalkCount_two_mul {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    k ≤ cycleFreeClosedWalkCount (2 * m) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, cycleFreeClosedWalkCount_succ]
  exact Nat.le_mul_of_pos_right k (one_le_regTreeWalkCount_two_mul_add_one (by omega) n)

end TreeWalkDP

/-! ### 3. Walk-Counting Bijection on `regTreeGraph` and Growth Strict Inequality -/

section TreeWalkBijection

private def consWalkEquiv {V : Type*} (G : SimpleGraph V) (u z : V) (ℓ : ℕ) :
    {w : G.Walk u z // w.length = ℓ + 1} ≃
      Σ v' : G.neighborSet u, {w' : G.Walk v'.val z // w'.length = ℓ} where
  toFun := fun ⟨w, hw⟩ ↦ match w, hw with
    | .cons hadj w', h => ⟨⟨_, hadj⟩, ⟨w', by rw [Walk.length_cons] at h; omega⟩⟩
  invFun := fun ⟨⟨_, hadj⟩, ⟨w', hw'⟩⟩ ↦
    ⟨.cons (G.mem_neighborSet _ _ |>.mp hadj) w', by rw [Walk.length_cons, hw']⟩
  left_inv := fun ⟨w, hw⟩ ↦ by cases w with | nil => simp at hw | cons _ _ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def regTreeRootNeighborsEquivFin (k : ℕ) :
    (regTreeGraph k).neighborSet none ≃ Fin k where
  toFun := fun ⟨v, hv⟩ ↦ match v, hv with
    | some (i, []), _ => i | none, h => by simp at h | some (_, _ :: _), h => by simp at h
  invFun i := ⟨some (i, []), by simp⟩
  left_inv := fun ⟨v, hv⟩ ↦ by
    rcases v with _ | ⟨i, _ | ⟨c, l⟩⟩ <;> [simp at hv; rfl; simp at hv]
  right_inv _ := rfl

private def regTreeParentVert {k : ℕ} (i : Fin k) : List (Fin (k - 1)) → RegTreeVert k
  | [] => none | _ :: l' => some (i, l')

private def regTreeBranchNeighborsEquiv (k : ℕ) (i : Fin k) (l : List (Fin (k - 1))) :
    (regTreeGraph k).neighborSet (some (i, l)) ≃ Unit ⊕ Fin (k - 1) where
  toFun := fun ⟨v, _⟩ ↦ match v with
    | none | some (_, []) => Sum.inl ()
    | some (_, c :: l') => if l'.length = l.length then Sum.inr c else Sum.inl ()
  invFun
    | Sum.inl () => ⟨regTreeParentVert i l, by cases l <;> simp [regTreeParentVert]⟩
    | Sum.inr c => ⟨some (i, c :: l), by simp⟩
  left_inv := fun ⟨v, hv⟩ ↦ by
    apply Subtype.ext
    rcases l with _ | ⟨c₀, l'⟩ <;> rcases v with _ | ⟨j, _ | ⟨c, l''⟩⟩ <;>
      simp only [mem_neighborSet, regTreeGraph_adj, regTreeParent_none, regTreeParent_some_nil,
        regTreeParent_some_cons, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv
    · rfl
    · rcases hv with h | h <;> cases h
    · rcases hv with ⟨rfl, rfl⟩ | h <;> [rfl; cases h]
    · rcases hv with h | h <;> cases h
    · rcases hv with h | ⟨rfl, rfl⟩ <;> [cases h; rfl]
    · rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · subst h; simp
      · subst h; simp only [List.length_cons]; split_ifs <;> [omega; rfl]
  right_inv x := by
    rcases x with ⟨⟩ | c
    · rcases l with _ | ⟨c₀, _ | ⟨c₁, l'⟩⟩ <;> [rfl; rfl; (simp [regTreeParentVert]; omega)]
    · simp

/-- Constructive bijection between length-`ℓ` walks from `v` to `none` in `regTreeGraph k` and
`Fin (regTreeWalkCount ℓ (regTreeDepth v) k)`. -/
def regTreeWalkEquivFin (k : ℕ) :
    ∀ (ℓ : ℕ) (v : RegTreeVert k),
      {w : (regTreeGraph k).Walk v none // w.length = ℓ} ≃
        Fin (regTreeWalkCount ℓ (regTreeDepth v) k)
  | 0, none =>
    { toFun := fun _ ↦ ⟨0, by simp⟩, invFun := fun _ ↦ ⟨.nil, rfl⟩
      left_inv := fun ⟨w, hw⟩ ↦ by cases w with | nil => rfl | cons _ _ => simp at hw
      right_inv := fun ⟨a, ha⟩ ↦ Fin.ext (by
        have ha' : a < 1 := by simpa only [regTreeDepth_none, regTreeWalkCount_zero_zero] using ha
        change 0 = a; omega) }
  | 0, some (_, _) =>
    { toFun := fun ⟨_, hw⟩ ↦ False.elim (by cases (Walk.eq_of_length_eq_zero hw))
      invFun := fun x ↦ Fin.elim0 (Fin.cast (by simp) x)
      left_inv := fun ⟨_, hw⟩ ↦ False.elim (by cases (Walk.eq_of_length_eq_zero hw))
      right_inv := fun x ↦ Fin.elim0 (Fin.cast (by simp) x) }
  | ℓ + 1, none =>
    let step23 : (Σ v' : (regTreeGraph k).neighborSet none,
        {w' : (regTreeGraph k).Walk v'.val none // w'.length = ℓ}) ≃
        Fin k × Fin (regTreeWalkCount ℓ 1 k) :=
      { toFun := fun ⟨⟨v, hv⟩, w'⟩ ↦ match v, hv, w' with
          | some (i, []), _, w' => (i, regTreeWalkEquivFin k ℓ (some (i, [])) w')
          | none, h, _ | some (_, _ :: _), h, _ => False.elim (by simp at h)
        invFun := fun (i, r) ↦
          ⟨⟨some (i, []), by simp⟩, (regTreeWalkEquivFin k ℓ (some (i, []))).symm r⟩
        left_inv := fun ⟨⟨v, hv⟩, w'⟩ ↦ by
          rcases v with _ | ⟨i, _ | ⟨c, l'⟩⟩ <;>
            [simp at hv; exact Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ _)); simp at hv]
        right_inv := fun (i, r) ↦
          Prod.ext rfl (Equiv.apply_symm_apply (regTreeWalkEquivFin k ℓ (some (i, []))) r) }
    (consWalkEquiv (regTreeGraph k) none none ℓ).trans
      (step23.trans (finProdFinEquiv.trans (finCongr (by simp))))
  | ℓ + 1, some (i, l) =>
    let step23 : (Σ v' : (regTreeGraph k).neighborSet (some (i, l)),
        {w' : (regTreeGraph k).Walk v'.val none // w'.length = ℓ}) ≃
        Fin (regTreeWalkCount ℓ l.length k) ⊕
          Fin (k - 1) × Fin (regTreeWalkCount ℓ (l.length + 2) k) :=
      { toFun := fun ⟨⟨v, hv⟩, w'⟩ ↦ match v, hv, w' with
          | none, hv, w' =>
            have hl : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hv
            Sum.inl (Fin.cast (by simp [hl]) (regTreeWalkEquivFin k ℓ none w'))
          | some (j, []), hv, w' =>
            have hlen : l.length = 1 := by
              cases l with
              | nil => simp at hv
              | cons _ l' => cases l' with | nil => rfl | cons _ _ => simp at hv
            Sum.inl (Fin.cast (by simp [hlen]) (regTreeWalkEquivFin k ℓ (some (j, [])) w'))
          | some (j, c :: l'), hv, w' =>
            if hl : l'.length = l.length then
              Sum.inr (c, Fin.cast (by simp [hl]) (regTreeWalkEquivFin k ℓ (some (j, c :: l')) w'))
            else
              have hl2 : l'.length + 2 = l.length := by
                cases l with
                | nil =>
                  simp only [mem_neighborSet, regTreeGraph_adj, regTreeParent_some_nil,
                    Option.some.injEq, Prod.mk.injEq, reduceCtorEq, regTreeParent_some_cons] at hv
                  rcases hv with ⟨_, h⟩ | h
                  · cases h; exact absurd rfl hl
                  · cases h
                | cons _ l₀ =>
                  simp only [mem_neighborSet, regTreeGraph_adj, regTreeParent_some_cons,
                    Option.some.injEq, Prod.mk.injEq] at hv
                  rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact absurd (congrArg List.length h) hl;
                    (cases h; simp)]
              Sum.inl (Fin.cast (by simp [hl2]) (regTreeWalkEquivFin k ℓ (some (j, c :: l')) w'))
        invFun := fun
          | Sum.inl r => match l with
            | [] => ⟨⟨none, by simp⟩, (regTreeWalkEquivFin k ℓ none).symm r⟩
            | _ :: l' => ⟨⟨some (i, l'), by simp⟩,
                (regTreeWalkEquivFin k ℓ (some (i, l'))).symm (Fin.cast (by simp) r)⟩
          | Sum.inr (c, r) => ⟨⟨some (i, c :: l), by simp⟩,
              (regTreeWalkEquivFin k ℓ (some (i, c :: l))).symm (Fin.cast (by simp) r)⟩
        left_inv := fun ⟨⟨v, hv⟩, w'⟩ ↦ by
          rcases l with _ | ⟨c₀, l₀⟩ <;> rcases v with _ | ⟨j, _ | ⟨c, l'⟩⟩ <;>
            simp only [mem_neighborSet, regTreeGraph_adj, regTreeParent_none,
              regTreeParent_some_nil, regTreeParent_some_cons, Option.some.injEq,
              Prod.mk.injEq, reduceCtorEq] at hv
          · exact Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ _))
          · rcases hv with h | h <;> cases h
          · rcases hv with ⟨rfl, rfl⟩ | h
            · dsimp only; split_ifs with h_eq
              · exact Sigma.ext rfl (heq_of_eq (by
                  simpa using Equiv.symm_apply_apply (regTreeWalkEquivFin k ℓ (some (j, [c]))) w'))
              · exact (h_eq rfl).elim
            · cases h
          · rcases hv with h | h <;> cases h
          · rcases hv with h | ⟨rfl, rfl⟩ <;>
              [cases h; exact Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ _))]
          · rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (subst h; dsimp only; split_ifs with h_eq)
            · exact Sigma.ext rfl (heq_of_eq (by
                simpa using Equiv.symm_apply_apply
                  (regTreeWalkEquivFin k ℓ (some (j, c :: c₀ :: l₀))) w'))
            · exact (h_eq rfl).elim
            · simp at h_eq; omega
            · exact Sigma.ext rfl (heq_of_eq (by
                simpa using Equiv.symm_apply_apply
                  (regTreeWalkEquivFin k ℓ (some (i, c :: l'))) w'))
        right_inv := fun x ↦ by
          rcases x with r | ⟨c, r⟩
          · rcases l with _ | ⟨c₀, _ | ⟨c₁, l'⟩⟩
            · exact congrArg Sum.inl (Equiv.apply_symm_apply (regTreeWalkEquivFin k ℓ none) r)
            · exact congrArg Sum.inl
                (Equiv.apply_symm_apply (regTreeWalkEquivFin k ℓ (some (i, []))) r)
            · dsimp only; split_ifs with h_eq
              · simp at h_eq; omega
              · exact congrArg Sum.inl (by
                  simpa using Equiv.apply_symm_apply
                    (regTreeWalkEquivFin k ℓ (some (i, c₁ :: l'))) (Fin.cast rfl r))
          · dsimp only; split_ifs with h_eq
            · exact congrArg Sum.inr (Prod.ext rfl (by
                simpa using Equiv.apply_symm_apply
                  (regTreeWalkEquivFin k ℓ (some (i, c :: l))) (Fin.cast rfl r)))
            · exact (h_eq rfl).elim }
    let step4 := (Equiv.refl _).sumCongr finProdFinEquiv
    (consWalkEquiv (regTreeGraph k) (some (i, l)) none ℓ).trans
      (step23.trans (step4.trans (finSumFinEquiv.trans (finCongr (by simp)))))

/-- Cardinality of length-`ℓ` walks in `regTreeGraph k` from `v` to `none` equals
`regTreeWalkCount ℓ (regTreeDepth v) k`. -/
theorem card_regTreeWalk_eq (k ℓ : ℕ) (v : RegTreeVert k) :
    Fintype.card {w : (regTreeGraph k).Walk v none // w.length = ℓ} =
      regTreeWalkCount ℓ (regTreeDepth v) k :=
  (Fintype.card_congr (regTreeWalkEquivFin k ℓ v)).trans (Fintype.card_fin _)

/-- Cardinality of closed walks of length `ℓ` at the root of `regTreeGraph k` equals
`cycleFreeClosedWalkCount ℓ k`. -/
theorem card_regTreeClosedWalk_eq (k ℓ : ℕ) :
    Fintype.card {w : (regTreeGraph k).Walk none none // w.length = ℓ} =
      cycleFreeClosedWalkCount ℓ k := by
  simpa [cycleFreeClosedWalkCount_def] using card_regTreeWalk_eq k ℓ none

private def regTreeDownWalk {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, (regTreeGraph k).Walk none
      (match n with | 0 => none | m + 1 => some (⟨0, by omega⟩, List.replicate m ⟨0, by omega⟩))
  | 0 => .nil
  | 1 => .cons (by simp) .nil
  | m + 2 =>
    (regTreeDownWalk hk (m + 1)).concat
      (regTreeGraph_adj.mpr (Or.inl (by simp [List.replicate_succ])))

private lemma length_regTreeDownWalk {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (regTreeDownWalk hk n).length = n := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl | more _ _ ih1 => rw [regTreeDownWalk, Walk.length_concat, ih1]

/-- Strict supermultiplicativity of `cycleFreeClosedWalkCount` for `2 ≤ k` and `1 ≤ m`:
`(cycleFreeClosedWalkCount (2 * m) k) ^ 2 < cycleFreeClosedWalkCount (4 * m) k`. -/
theorem sq_cycleFreeClosedWalkCount_lt {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (cycleFreeClosedWalkCount (2 * m) k) ^ 2 < cycleFreeClosedWalkCount (4 * m) k := by
  rw [← card_regTreeClosedWalk_eq k (2 * m), ← card_regTreeClosedWalk_eq k (4 * m), sq,
    ← Fintype.card_prod]
  let S := {w : (regTreeGraph k).Walk none none // w.length = 2 * m}
  let T := {w : (regTreeGraph k).Walk none none // w.length = 4 * m}
  let f : S × S → T := fun ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ ↦
    ⟨w₁.append w₂, by rw [Walk.length_append, h₁, h₂]; omega⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ ⟨⟨w₃, h₃⟩, ⟨w₄, h₄⟩⟩ heq
    have hwalk : w₁.append w₂ = w₃.append w₄ := congrArg Subtype.val heq
    have hsupp := congrArg Walk.support hwalk; simp only [Walk.support_append] at hsupp
    have hlen : w₁.support.length = w₃.support.length := by
      rw [Walk.length_support, Walk.length_support, h₁, h₃]
    have hsp := List.append_inj hsupp hlen
    have hw13 : w₁ = w₃ := Walk.ext_support hsp.1
    have hw24 : w₂ = w₄ := Walk.ext_support (by
      have h2 : w₂.support = none :: w₂.support.tail := by cases w₂ <;> rfl
      have h4 : w₄.support = none :: w₄.support.tail := by cases w₄ <;> rfl
      rw [h2, h4, hsp.2])
    subst hw13; subst hw24; rfl
  let p := regTreeDownWalk hk (2 * m)
  have hp_len : p.length = 2 * m := length_regTreeDownWalk hk (2 * m)
  let w0 : T := ⟨p.append p.reverse, by rw [Walk.length_append, Walk.length_reverse, hp_len]; omega⟩
  have hw0_notMem : w0 ∉ Set.range f := by
    rintro ⟨⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩, heq⟩
    have hget := congrArg (fun z : T ↦ z.val.getVert (2 * m)) heq
    have hlhs : (f (⟨w₁, h₁⟩, ⟨w₂, h₂⟩)).val.getVert (2 * m) = none := by
      simp [f, Walk.getVert_append, h₁]
    have hrhs : w0.val.getVert (2 * m) =
        some (⟨0, by omega⟩, List.replicate (2 * m - 1) ⟨0, by omega⟩) := by
      simp only [w0, Walk.getVert_append, hp_len, lt_irrefl, ↓reduceIte, Nat.sub_self,
        Walk.getVert_zero]
      cases hm_eq : 2 * m with | zero => omega | succ _ => simp
    rw [hlhs, hrhs] at hget; cases hget
  have hsub : Finset.univ.image f ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_univ w0)
      exact hw0_notMem ⟨x, hx⟩⟩
  simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_lt_card hsub

end TreeWalkBijection

/-! ### 4. Covering Bridge to Finite $k$-Regular Graphs and Girth Trace Formulas -/

section GirthBridge

/-- Local decidability of `SimpleGraph.Walk.IsTrail` via edge-list nodupness. -/
local instance instDecidableWalkIsTrailRegularTreeWalks {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Decidable p.IsTrail :=
  decidable_of_iff p.edges.Nodup p.isTrail_def.symm

/-- Local decidability of `SimpleGraph.Walk.IsCycle` via trail, non-nil, and support-tail
nodupness. -/
local instance instDecidableWalkIsCycleRegularTreeWalks {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} (p : G.Walk u u) : Decidable p.IsCycle :=
  decidable_of_iff (p.IsTrail ∧ ¬ p.Nil ∧ p.support.tail.Nodup)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun hn ↦ h2 (hn ▸ .nil)⟩, h3⟩,
     fun h ↦ ⟨h.isTrail, h.not_nil, h.support_nodup⟩⟩

/-- Local `Fintype` instance on bounded-length walks filtered by a decidable predicate. -/
local instance instFintypeSubtypeWalkLengthAndRegularTreeWalks {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (u v : V) (n : ℕ) (P : G.Walk u v → Prop)
    [DecidablePred P] : Fintype {w : G.Walk u v // w.length = n ∧ P w} :=
  Fintype.subtype ((G.finsetWalkLength n u v).filter P) fun _ ↦ by
    rw [Finset.mem_filter, mem_finsetWalkLength_iff]

private def LocallyNonBacktracking {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : Prop := ∀ i : ℕ, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)

private lemma locallyNonBacktracking_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : LocallyNonBacktracking p := fun i hi heq ↦ by
  have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega

private lemma isCycle_of_minimal_locallyNonBacktracking {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hnil : ¬ p.Nil) (hnb : LocallyNonBacktracking p)
    (hmin : ∀ (x : V) (q : G.Walk x x), ¬ q.Nil → LocallyNonBacktracking q → p.length ≤ q.length) :
    p.IsCycle := by
  have hlen3 : 3 ≤ p.length := by
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnil
    have hne1 : p.length ≠ 1 := fun h1 ↦ G.ne_of_adj (p.adj_snd hnil)
      (calc u = p.getVert p.length := p.getVert_length.symm
        _ = p.getVert 1 := by rw [h1]
        _ = p.snd := by cases p <;> rfl)
    have hne2 : p.length ≠ 2 := fun h2 ↦ hnb 0 (by omega)
      (by rw [p.getVert_zero, show 0 + 2 = p.length from h2.symm, p.getVert_length])
    omega
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen3⟩
  rw [← Walk.IsPath.getVert_injOn_iff]
  have hno : ∀ i j : ℕ, i ≤ p.tail.length → j ≤ p.tail.length → i < j →
      p.tail.getVert i ≠ p.tail.getVert j := fun i j hi hj hlt hij ↦ by
    rw [Walk.length_tail] at hi hj
    have hget : p.getVert (i + 1) = p.getVert (j + 1) := by simpa [Walk.getVert_tail] using hij
    let q : G.Walk (p.getVert (i + 1)) (p.getVert (i + 1)) :=
      ((p.drop (i + 1)).take (j - i)).copy rfl
        (by rw [Walk.drop_getVert, show i + 1 + (j - i) = j + 1 by omega, hget])
    have hqlen : q.length = j - i := by
      simp only [q, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
    have hqnb : LocallyNonBacktracking q := fun a ha heq ↦ by
      rw [hqlen] at ha
      simp only [q, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert] at heq
      rw [min_eq_right (by omega), min_eq_right (by omega)] at heq
      exact hnb (i + 1 + a) (by omega) (by simpa [add_assoc] using heq)
    have hle := hmin _ q (Walk.not_nil_iff_lt_length.mpr (by rw [hqlen]; omega)) hqnb
    rw [hqlen] at hle; omega
  intro i hi j hj hij
  simp only [Set.mem_Iic] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hno i j hi hj hlt hij
  · exact hno j i hj hi hlt hij.symm

private lemma egirth_le_of_locallyNonBacktracking {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hnil : ¬ p.Nil) (hnb : LocallyNonBacktracking p) : G.egirth ≤ p.length := by
  let S : Set ℕ :=
    {n | ∃ (x : V) (q : G.Walk x x), ¬ q.Nil ∧ LocallyNonBacktracking q ∧ q.length = n}
  have hS : S.Nonempty := ⟨p.length, u, p, hnil, hnb, rfl⟩
  classical
  obtain ⟨x, q, hqnil, hqnb, hqlen⟩ := Nat.find_spec hS
  have hcyc := isCycle_of_minimal_locallyNonBacktracking hqnil hqnb
    fun y r hrnil hrnb ↦ hqlen.symm ▸ Nat.find_min' hS ⟨y, r, hrnil, hrnb, rfl⟩
  exact hcyc.egirth_le_length.trans
    (ENat.natCast_le_natCast.mpr (hqlen ▸ Nat.find_min' hS ⟨u, p, hnil, hnb, rfl⟩))

private lemma exists_backtrack_of_regTreeClosedWalk {k : ℕ} {w : (regTreeGraph k).Walk none none}
    (hnil : ¬ w.Nil) : ∃ i : ℕ, i + 2 ≤ w.length ∧ w.getVert i = w.getVert (i + 2) := by
  let S := Finset.range (w.length + 1)
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S (fun j ↦ regTreeDepth (w.getVert j))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hwlen : 1 ≤ w.length := Walk.not_nil_iff_lt_length.mp hnil
  have hdepth1 : regTreeDepth (w.getVert 1) = 1 := by
    rcases regTreeGraph_adj.mp (w.adj_getVert_succ hwlen) with hpar | hpar
    · rw [regTreeDepth_of_regTreeParent_eq_some hpar, w.getVert_zero, regTreeDepth_none]
    · rw [w.getVert_zero] at hpar; simp at hpar
  have hne_end : ∀ j ∈ S, regTreeDepth (w.getVert j) = 0 → j ≠ i := fun j _ h0 heq ↦ by
    have h1 := hi_max 1 (Finset.mem_range.mpr (by omega)); rw [← heq, h0, hdepth1] at h1; omega
  have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
    hne_end 0 (Finset.mem_range.mpr (Nat.succ_pos _)) (by simp) h0.symm
  have hi_lt : i < w.length := lt_of_le_of_ne
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem))
    (Ne.symm fun heq ↦ hne_end w.length (Finset.mem_range.mpr (Nat.lt_succ_self _)) (by simp) heq)
  have hpar1 : regTreeParent (w.getVert i) = some (w.getVert (i - 1)) := by
    refine regTreeParent_of_adj_depth_le ?_ (hi_max (i - 1) (Finset.mem_range.mpr (by omega)))
    have h := w.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h; exact h.symm
  have hpar2 := regTreeParent_of_adj_depth_le (w.adj_getVert_succ hi_lt)
    (hi_max (i + 1) (Finset.mem_range.mpr (by omega)))
  refine ⟨i - 1, by omega, ?_⟩
  rw [show i - 1 + 2 = i + 1 by omega]; exact Option.some.inj (hpar1.symm.trans hpar2)

section RegularCovering

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} (u : V)
  (φ : ∀ x : V, Fin k ≃ G.neighborSet x)
  (ψ : ∀ x y : V, G.Adj x y → Fin (k - 1) ≃ {z : V // G.Adj x z ∧ z ≠ y})

private noncomputable def regTreeCoverBranch (i : Fin k) :
    List (Fin (k - 1)) → {p : V × V // G.Adj p.1 p.2}
  | [] => ⟨((φ u i).val, u), (φ u i).property.symm⟩
  | c :: l =>
    let prev := regTreeCoverBranch i l
    let z := ψ prev.val.1 prev.val.2 prev.property c
    ⟨(z.val, prev.val.1), z.property.1.symm⟩

private noncomputable def regTreeCover : RegTreeVert k → V
  | none => u
  | some (i, l) => (regTreeCoverBranch u φ ψ i l).val.1

private noncomputable def regTreeCoverHom : regTreeGraph k →g G where
  toFun := regTreeCover u φ ψ
  map_rel' {a b} hab := by
    have hadj_par : ∀ {v p : RegTreeVert k}, regTreeParent v = some p →
        G.Adj (regTreeCover u φ ψ v) (regTreeCover u φ ψ p) := by
      intro v p hp
      rcases v with _ | ⟨i, _ | ⟨c, l⟩⟩
      · simp at hp
      · simp only [regTreeParent_some_nil, Option.some.injEq] at hp; subst hp; exact
          (φ u i).property.symm
      · simp only [regTreeParent_some_cons, Option.some.injEq] at hp; subst hp
        exact (ψ _ _ _ c).property.1.symm
    rcases regTreeGraph_adj.mp hab with h | h
    · exact (hadj_par h).symm
    · exact hadj_par h

private lemma regTreeCover_neighbor_bijective (v : RegTreeVert k) :
    Function.Bijective (fun w : (regTreeGraph k).neighborSet v ↦
      (⟨regTreeCover u φ ψ w.val, (regTreeCoverHom u φ ψ).map_rel w.property⟩ :
        G.neighborSet (regTreeCover u φ ψ v))) := by
  let f := fun w : (regTreeGraph k).neighborSet v ↦
    (⟨regTreeCover u φ ψ w.val, (regTreeCoverHom u φ ψ).map_rel w.property⟩ :
      G.neighborSet (regTreeCover u φ ψ v))
  rcases v with _ | ⟨i, l⟩
  · have hcomp : f ∘ (regTreeRootNeighborsEquivFin k).symm = φ u := rfl
    exact ((regTreeRootNeighborsEquivFin k).symm.bijective_comp f).mp (hcomp ▸ (φ u).bijective)
  · let b := regTreeCoverBranch u φ ψ i l
    let g : Unit ⊕ Fin (k - 1) → G.neighborSet b.val.1
      | Sum.inl () => ⟨b.val.2, b.property⟩
      | Sum.inr c => ⟨(ψ b.val.1 b.val.2 b.property c).val,
          (ψ b.val.1 b.val.2 b.property c).property.1⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · rintro (⟨⟩ | c) (⟨⟩ | c') heq
        · rfl
        · exact absurd (congrArg Subtype.val heq).symm (ψ b.val.1 b.val.2 b.property c').property.2
        · exact absurd (congrArg Subtype.val heq) (ψ b.val.1 b.val.2 b.property c).property.2
        · dsimp only [g] at heq
          exact congrArg Sum.inr ((ψ b.val.1 b.val.2 b.property).injective
            (Subtype.ext (congrArg (fun t : G.neighborSet b.val.1 ↦ t.val) heq)))
      · by_cases hzy : z = b.val.2
        · subst hzy; exact ⟨Sum.inl (), rfl⟩
        · obtain ⟨c, hc⟩ := (ψ b.val.1 b.val.2 b.property).surjective ⟨z, hz, hzy⟩
          have hc' : (ψ b.val.1 b.val.2 b.property c).val = z := congrArg Subtype.val hc
          exact ⟨Sum.inr c, Subtype.ext hc'⟩
    have hcomp : f ∘ (regTreeBranchNeighborsEquiv k i l).symm = g := by
      funext s; rcases s with ⟨⟩ | c <;> cases l <;> rfl
    exact ((regTreeBranchNeighborsEquiv k i l).symm.bijective_comp f).mp (hcomp ▸ hg_bij)

private def sigmaConsWalkEquiv {V : Type*} (G : SimpleGraph V) (u₀ : V) (ℓ : ℕ) :
    (Σ x : V, {w : G.Walk u₀ x // w.length = ℓ + 1}) ≃
      Σ v' : G.neighborSet u₀, Σ x : V, {w' : G.Walk v'.val x // w'.length = ℓ} where
  toFun := fun ⟨_, ⟨w, hw⟩⟩ ↦ match w, hw with
    | .cons hadj w', h => ⟨⟨_, hadj⟩, ⟨_, ⟨w', by rw [Walk.length_cons] at h; omega⟩⟩⟩
  invFun := fun ⟨⟨_, hadj⟩, ⟨_, ⟨w', hw'⟩⟩⟩ ↦
    ⟨_, ⟨.cons ((G.mem_neighborSet _ _).mp hadj) w', by rw [Walk.length_cons, hw']⟩⟩
  left_inv := fun ⟨_, ⟨w, hw⟩⟩ ↦ by cases w with | nil => simp at hw | cons _ _ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl

private lemma regTreeCover_walkLift_bijective (ℓ : ℕ) (v₀ : RegTreeVert k) :
    Function.Bijective (fun p : Σ v : RegTreeVert k,
        {w : (regTreeGraph k).Walk v₀ v // w.length = ℓ} ↦
      (⟨regTreeCoverHom u φ ψ p.1,
        ⟨p.2.val.map (regTreeCoverHom u φ ψ), by rw [Walk.length_map]; exact p.2.property⟩⟩ :
        Σ x : V, {w : G.Walk (regTreeCoverHom u φ ψ v₀) x // w.length = ℓ})) := by
  let πHom := regTreeCoverHom u φ ψ
  induction ℓ generalizing v₀ with
  | zero =>
    refine ⟨?_, fun ⟨x, ⟨w, hw⟩⟩ ↦ ?_⟩
    · rintro ⟨v₁, ⟨w₁, hw₁⟩⟩ ⟨v₂, ⟨w₂, hw₂⟩⟩ _
      cases Walk.eq_of_length_eq_zero hw₁; cases Walk.eq_of_length_eq_zero hw₂
      cases w₁ <;> cases w₂ <;> simp at hw₁ hw₂ ⊢
    · cases Walk.eq_of_length_eq_zero hw
      cases w with | nil => exact ⟨⟨v₀, ⟨.nil, rfl⟩⟩, rfl⟩ | cons _ _ => simp at hw
  | succ ℓ ih =>
    let e₁ := sigmaConsWalkEquiv (regTreeGraph k) v₀ ℓ
    let e₂ := sigmaConsWalkEquiv G (πHom v₀) ℓ
    let nb : (regTreeGraph k).neighborSet v₀ → G.neighborSet (πHom v₀) :=
      fun w ↦ ⟨πHom w.val, πHom.map_rel w.property⟩
    have hnb := regTreeCover_neighbor_bijective u φ ψ v₀
    let step : (Σ v' : (regTreeGraph k).neighborSet v₀,
          Σ v : RegTreeVert k, {w' : (regTreeGraph k).Walk v'.val v // w'.length = ℓ}) →
        Σ y' : G.neighborSet (πHom v₀), Σ x : V, {w' : G.Walk y'.val x // w'.length = ℓ} :=
      fun ⟨v', p⟩ ↦ ⟨nb v', ⟨πHom p.1, ⟨p.2.val.map πHom, by rw [Walk.length_map]; exact
          p.2.property⟩⟩⟩
    have hstep : Function.Bijective step := by
      refine ⟨?_, fun ⟨⟨y, hy⟩, q⟩ ↦ ?_⟩
      · rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ heq
        have hv : v₁ = v₂ := hnb.1 (Sigma.ext_iff.mp heq).1; subst hv
        have hp : p₁ = p₂ := (ih v₁.val).1 (eq_of_heq (Sigma.ext_iff.mp heq).2); subst hp; rfl
      · obtain ⟨⟨v', hv'⟩, hvy⟩ := hnb.2 ⟨y, hy⟩
        have hvy' : πHom v' = y := congrArg Subtype.val hvy; subst hvy'
        obtain ⟨p, hp⟩ := (ih v').2 q
        refine ⟨⟨⟨v', hv'⟩, p⟩, ?_⟩; dsimp only [step]; exact Sigma.ext rfl (heq_of_eq hp)
    have hcomm : e₂ ∘ (fun p : Σ v : RegTreeVert k,
          {w : (regTreeGraph k).Walk v₀ v // w.length = ℓ + 1} ↦
        (⟨πHom p.1, ⟨p.2.val.map πHom, by rw [Walk.length_map]; exact p.2.property⟩⟩ :
          Σ x : V, {w : G.Walk (πHom v₀) x // w.length = ℓ + 1})) = step ∘ e₁ := by
      funext ⟨v, ⟨w, hw⟩⟩; cases w with | nil => simp at hw | cons _ _ => rfl
    exact (e₂.bijective.of_comp_iff' _).mp (hcomm ▸ hstep.comp e₁.bijective)

private lemma locallyNonBacktracking_map_of_neighbor_inj {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H)
    (hinj : ∀ v : V, Function.Injective (fun w : G.neighborSet v ↦
      (⟨f w.val, f.map_rel w.property⟩ : H.neighborSet (f v))))
    {a b : V} {p : G.Walk a b} (hnb : LocallyNonBacktracking p) :
    LocallyNonBacktracking (p.map f) := fun i hi heq ↦ by
  rw [Walk.length_map] at hi; rw [Walk.getVert_map, Walk.getVert_map] at heq
  have hadj1 : G.Adj (p.getVert (i + 1)) (p.getVert i) := (p.adj_getVert_succ (by omega)).symm
  have hadj2 : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := p.adj_getVert_succ (by omega)
  have heq' := @hinj (p.getVert (i + 1)) ⟨p.getVert i, hadj1⟩ ⟨p.getVert (i + 2), hadj2⟩
    (Subtype.ext heq)
  exact hnb i hi (congrArg Subtype.val heq')

private lemma walk_copy_eq_of_sigma_eq {V : Type*} {G : SimpleGraph V} {u x y : V} {ℓ : ℕ}
    {w₁ : G.Walk u x} {h₁ : w₁.length = ℓ} {w₂ : G.Walk u y} {h₂ : w₂.length = ℓ}
    (hxy : x = y)
    (h : (⟨x, ⟨w₁, h₁⟩⟩ : Σ z, {w : G.Walk u z // w.length = ℓ}) = ⟨y, ⟨w₂, h₂⟩⟩) :
    w₁.copy rfl hxy = w₂ := by
  subst hxy; exact congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp h).2)

private lemma card_closedWalks_not_isCycle_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k ℓ : ℕ} (hreg : G.IsRegularOfDegree k)
    (hℓ : (ℓ : ℕ∞) ≤ G.egirth) (u : V) :
    Fintype.card {w : G.Walk u u // w.length = ℓ ∧ ¬ w.IsCycle} =
      cycleFreeClosedWalkCount ℓ k := by
  classical
  let φ : ∀ x : V, Fin k ≃ G.neighborSet x := fun x ↦
    (Fintype.equivFinOfCardEq (by rw [card_neighborSet_eq_degree, hreg x])).symm
  let ψ : ∀ x y : V, G.Adj x y → Fin (k - 1) ≃ {z : V // G.Adj x z ∧ z ≠ y} :=
    fun x y hxy ↦ (Fintype.equivFinOfCardEq (by
      have heq : {z : V // G.Adj x z ∧ z ≠ y} ≃ ((G.neighborFinset x).erase y : Finset V) :=
        { toFun := fun ⟨z, hz, hne⟩ ↦
            ⟨z, Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset x z).mpr hz⟩⟩
          invFun := fun ⟨z, hz⟩ ↦
            ⟨z, (G.mem_neighborFinset x z).mp (Finset.mem_erase.mp hz).2,
              (Finset.mem_erase.mp hz).1⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_coe,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
        G.card_neighborFinset_eq_degree, hreg x])).symm
  let πHom := regTreeCoverHom u φ ψ
  have hnc : ∀ w : (regTreeGraph k).Walk none none, ¬ (w.map πHom).IsCycle := fun w hc ↦ by
    have hnil : ¬ w.Nil := fun hn ↦ by cases hn; exact hc.not_nil .nil
    obtain ⟨i, hi, hget⟩ := exists_backtrack_of_regTreeClosedWalk hnil
    have hne := hc.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by rw [Walk.length_map]; omega)
    simp only [Nat.add_sub_cancel, Walk.getVert_map, hget] at hne; exact hne rfl
  let f : {w : (regTreeGraph k).Walk none none // w.length = ℓ} →
      {w : G.Walk (πHom none) (πHom none) // w.length = ℓ ∧ ¬ w.IsCycle} :=
    fun ⟨w, hw⟩ ↦ ⟨w.map πHom, by rw [Walk.length_map]; exact hw, hnc w⟩
  have hbij : Function.Bijective f := by
    have hwb := regTreeCover_walkLift_bijective u φ ψ ℓ none
    refine ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq ↦ ?_, fun ⟨w, hw, hw_nc⟩ ↦ ?_⟩
    · have hweq : w₁.map πHom = w₂.map πHom := congrArg Subtype.val heq
      have h1 : (⟨πHom none, ⟨w₁.map πHom, by rw [Walk.length_map]; exact hw₁⟩⟩ :
          Σ x : V, {w : G.Walk (πHom none) x // w.length = ℓ}) =
          ⟨πHom none, ⟨w₂.map πHom, by rw [Walk.length_map]; exact hw₂⟩⟩ :=
        congrArg (fun z : {w : G.Walk (πHom none) (πHom none) // w.length = ℓ} ↦
          (⟨πHom none, z⟩ : Σ x : V, {w : G.Walk (πHom none) x // w.length = ℓ}))
          (Subtype.ext hweq)
      have hsig : (⟨none, ⟨w₁, hw₁⟩⟩ : Σ v : RegTreeVert k,
          {w : (regTreeGraph k).Walk none v // w.length = ℓ}) = ⟨none, ⟨w₂, hw₂⟩⟩ := hwb.1 h1
      exact Subtype.ext (congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hsig).2))
    · obtain ⟨⟨v, ⟨wt, hwt⟩⟩, hlift⟩ := hwb.2 ⟨πHom none, ⟨w, hw⟩⟩
      have hv : πHom v = πHom none := (Sigma.ext_iff.mp hlift).1
      have hmap := walk_copy_eq_of_sigma_eq hv hlift
      by_cases hvnone : v = none
      · subst hvnone; exact ⟨⟨wt, hwt⟩, Subtype.ext (by simpa using hmap)⟩
      · exfalso
        let pt := wt.bypass
        have hpt_nil : ¬ pt.Nil := fun hn ↦ hvnone (Walk.Nil.eq hn).symm
        let p : G.Walk (πHom none) (πHom none) := (pt.map πHom).copy rfl hv
        have hp_nil : ¬ p.Nil := fun hn ↦ hpt_nil (by
          rw [← Walk.length_eq_zero_iff] at hn ⊢; simpa [p] using hn)
        have hp_nb : LocallyNonBacktracking p := fun i hi heq ↦ by
          have hnb_map := locallyNonBacktracking_map_of_neighbor_inj πHom
            (fun x ↦ (regTreeCover_neighbor_bijective u φ ψ x).1)
            (locallyNonBacktracking_of_isPath wt.bypass_isPath)
          rw [Walk.length_copy] at hi; rw [Walk.getVert_copy, Walk.getVert_copy] at heq
          exact hnb_map i hi heq
        have hp_len_le : p.length ≤ ℓ := by simpa [p, pt, hwt] using wt.length_bypass_le_length
        have hge := egirth_le_of_locallyNonBacktracking hp_nil hp_nb
        have hp_len_eq : p.length = ℓ :=
          le_antisymm hp_len_le (ENat.natCast_le_natCast.mp (hℓ.trans hge))
        have hby_eq : wt.bypass = wt := (Walk.length_le_bypass_length_iff wt).mp (by
          have : p.length = wt.bypass.length := by simp [p, pt]
          omega)
        have hp_eq_w : p = w :=
          (show p = (wt.map πHom).copy rfl hv by simp [p, pt, hby_eq]).trans hmap
        have hp_cyc : p.IsCycle := isCycle_of_minimal_locallyNonBacktracking hp_nil hp_nb
          fun x q hqnil hqnb ↦ ENat.natCast_le_natCast.mp
            (((ENat.natCast_le_natCast.mpr hp_len_le).trans hℓ).trans
              (egirth_le_of_locallyNonBacktracking hqnil hqnb))
        exact hw_nc (hp_eq_w ▸ hp_cyc)
  change Fintype.card {w : G.Walk (πHom none) (πHom none) // w.length = ℓ ∧ ¬ w.IsCycle} = _
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), card_regTreeClosedWalk_eq]

end RegularCovering

/-- In any finite `k`-regular graph `G`, for `(ℓ : ℕ∞) ≤ G.egirth`, the number of non-cycle
closed walks of length `ℓ` at `u` equals `cycleFreeClosedWalkCount ℓ k`. -/
theorem card_closedWalks_not_isCycle_eq_of_le_egirth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k ℓ : ℕ} (hreg : G.IsRegularOfDegree k)
    (hℓ : (ℓ : ℕ∞) ≤ G.egirth) (u : V) :
    Fintype.card {w : G.Walk u u // w.length = ℓ ∧ ¬ w.IsCycle} = cycleFreeClosedWalkCount ℓ k :=
  card_closedWalks_not_isCycle_aux hreg hℓ u

/-- In any finite `k`-regular graph `G` with `G.egirth = (g : ℕ∞)`, the number of non-cycle
closed walks of length `g` at `u` equals `cycleFreeClosedWalkCount g k`. -/
theorem card_closedWalks_not_isCycle_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k g : ℕ} (hreg : G.IsRegularOfDegree k)
    (hg : G.egirth = (g : ℕ∞)) (u : V) :
    Fintype.card {w : G.Walk u u // w.length = g ∧ ¬ w.IsCycle} = cycleFreeClosedWalkCount g k :=
  card_closedWalks_not_isCycle_eq_of_le_egirth hreg hg.ge u

/-- In any finite `k`-regular graph `G`, for `(ℓ : ℕ∞) < G.egirth`, the number of closed walks
of length `ℓ` at `u` equals `cycleFreeClosedWalkCount ℓ k`. -/
theorem card_closedWalks_eq_cycleFreeClosedWalkCount_of_lt_egirth {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k ℓ : ℕ}
    (hreg : G.IsRegularOfDegree k) (hℓ : (ℓ : ℕ∞) < G.egirth) (u : V) :
    Fintype.card {w : G.Walk u u // w.length = ℓ} = cycleFreeClosedWalkCount ℓ k := by
  let eqv : {w : G.Walk u u // w.length = ℓ} ≃
      {w : G.Walk u u // w.length = ℓ ∧ ¬ w.IsCycle} :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hw, fun hc ↦
        not_lt_of_ge (hc.egirth_le_length.trans_eq (congrArg Nat.cast hw)) hℓ⟩
      invFun := fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩, left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.card_congr eqv, card_closedWalks_not_isCycle_eq_of_le_egirth hreg hℓ.le u]

/-- In any finite `k`-regular graph `G` with `G.egirth = (g : ℕ∞)`, for `ℓ < g`, the number of
closed walks of length `ℓ` at `u` equals `cycleFreeClosedWalkCount ℓ k`. -/
theorem card_closedWalks_eq_cycleFreeClosedWalkCount_of_lt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k g ℓ : ℕ}
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞)) (hℓ : ℓ < g) (u : V) :
    Fintype.card {w : G.Walk u u // w.length = ℓ} = cycleFreeClosedWalkCount ℓ k :=
  card_closedWalks_eq_cycleFreeClosedWalkCount_of_lt_egirth hreg
    (hg ▸ ENat.natCast_lt_natCast.mpr hℓ) u

/-- In any finite `k`-regular graph `G`, for `(ℓ : ℕ∞) < G.egirth`,
`tr(A(G)^ℓ) = |V| * cycleFreeClosedWalkCount ℓ k`. -/
theorem trace_adjMatrix_pow_eq_of_lt_egirth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k ℓ : ℕ} (hreg : G.IsRegularOfDegree k)
    (hℓ : (ℓ : ℕ∞) < G.egirth) :
    ((G.adjMatrix ℝ) ^ ℓ).trace = (Fintype.card V : ℝ) * (cycleFreeClosedWalkCount ℓ k : ℝ) := by
  rw [trace_adjMatrix_pow_eq_card_closedWalks]
  have hsum : ∑ u : V, Fintype.card {w : G.Walk u u // w.length = ℓ} =
      Fintype.card V * cycleFreeClosedWalkCount ℓ k := by
    simp [card_closedWalks_eq_cycleFreeClosedWalkCount_of_lt_egirth hreg hℓ]
  rw [hsum]; push_cast; rfl

private lemma walk_rotate_self_start {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u : V}
    (c : G.Walk u u) (hu : u ∈ c.support) : c.rotate u hu = c := by
  rw [Walk.rotate, Walk.dropUntil_first, Walk.takeUntil_first, Walk.append_nil]

private lemma isCycle_ne_reverse_local {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c ≠ c.reverse := fun heq ↦ by
  have hsnd := congrArg Walk.snd heq; rw [Walk.snd_reverse] at hsnd
  exact hc.snd_ne_penultimate hsnd

/-- In any finite simple graph `G`, the number of oriented simple-cycle closed walks of length `g`
based at `u` equals twice the number of unoriented `g`-cycles of `G` incident to `u`. -/
theorem card_closedWalks_isCycle_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : ℕ) (u : V) :
    Fintype.card {w : G.Walk u u // w.length = g ∧ w.IsCycle} =
      2 * (G.cyclesOfLength g |>.filter fun γ ↦ ∃ e ∈ γ.edges, u ∈ e).card := by
  classical
  let Cu := (G.cyclesOfLength g).filter fun γ ↦ ∃ e ∈ γ.edges, u ∈ e
  have hex : ∀ γ : Cu, ∃ (c : G.Walk u u) (hc : c.IsCycle),
      c.length = g ∧ SimpleCycle.ofWalk c hc = γ.val := by
    intro ⟨γ, hγ⟩
    obtain ⟨hmem, e, he_mem, hue⟩ := Finset.mem_filter.mp hγ
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    have hu_supp : u ∈ c₀.support := by
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
          [exact c₀.fst_mem_support_of_mem_edges he_mem;
           exact c₀.snd_mem_support_of_mem_edges he_mem]
    refine ⟨c₀.rotate u hu_supp, hc₀.rotate hu_supp, ?_, SimpleCycle.ofWalk_rotate c₀ hc₀ hu_supp⟩
    rw [Walk.length_rotate, ← SimpleCycle.length_ofWalk c₀ hc₀,
      (mem_cyclesOfLength G g _).mp hmem]
  let pick : Cu → {w : G.Walk u u // w.length = g ∧ w.IsCycle} := fun γ ↦
    ⟨Classical.choose (hex γ), (Classical.choose_spec (hex γ)).2.1,
      (Classical.choose_spec (hex γ)).1⟩
  have hpick_of : ∀ γ : Cu, SimpleCycle.ofWalk (pick γ).val (pick γ).property.2 = γ.val := fun γ ↦
    (Classical.choose_spec (hex γ)).2.2
  let invF : Cu × Bool → {w : G.Walk u u // w.length = g ∧ w.IsCycle}
    | (γ, false) => pick γ
    | (γ, true) => ⟨(pick γ).val.reverse, by simpa using (pick γ).property.1,
        (pick γ).property.2.reverse⟩
  let cuOf : ∀ (w : G.Walk u u), w.length = g → w.IsCycle → Cu := fun w hlen hw ↦
    ⟨SimpleCycle.ofWalk w hw, Finset.mem_filter.mpr
      ⟨(mem_cyclesOfLength G g _).mpr (by rw [SimpleCycle.length_ofWalk, hlen]),
        ⟨s(u, w.snd), (SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr
          (Walk.mk_start_snd_mem_edges hw.not_nil), Sym2.mem_mk_left u w.snd⟩⟩⟩
  let toF : {w : G.Walk u u // w.length = g ∧ w.IsCycle} → Cu × Bool := fun ⟨w, hlen, hw⟩ ↦
    let γ := cuOf w hlen hw; if w = (pick γ).val then (γ, false) else (γ, true)
  have hleft : ∀ w, invF (toF w) = w := fun ⟨w, hlen, hw⟩ ↦ by
    dsimp only [toF]; split_ifs with heq
    · exact Subtype.ext heq.symm
    · set γ := cuOf w hlen hw
      obtain ⟨hu', hrot | hrot⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff _ (pick γ).property.2 w hw).mp
        (hpick_of γ)
      · rw [walk_rotate_self_start] at hrot; exact (heq hrot).elim
      · rw [walk_rotate_self_start] at hrot; exact Subtype.ext hrot.symm
  have hright : ∀ x, toF (invF x) = x := by
    have hcu_pick : ∀ γ : Cu, cuOf (pick γ).val (pick γ).property.1 (pick γ).property.2 = γ :=
        fun γ ↦
      Subtype.ext (hpick_of γ)
    have hcu_rev : ∀ γ : Cu,
        cuOf (pick γ).val.reverse (by simpa using (pick γ).property.1)
            (pick γ).property.2.reverse = γ :=
      fun γ ↦ Subtype.ext (by
        dsimp only [cuOf]; rw [SimpleCycle.ofWalk_reverse (pick γ).val
            (pick γ).property.2, hpick_of γ])
    rintro ⟨γ, b⟩; cases b with
    | false => dsimp only [invF, toF]; rw [hcu_pick γ]; simp
    | true =>
      dsimp only [invF, toF]; rw [hcu_rev γ]
      simp [(isCycle_ne_reverse_local (pick γ).property.2).symm]
  rw [Fintype.card_congr ⟨toF, invF, hleft, hright⟩, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, mul_comm]

/-- For every finite `k`-regular simple graph `G` with `G.egirth = (g : ℕ∞)`,
`tr(A(G)^g) = |V| * cycleFreeClosedWalkCount g k + 2 * g * G.cycleCount g`. -/
theorem trace_adjMatrix_pow_egirth_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k g : ℕ} (hreg : G.IsRegularOfDegree k)
    (hg : G.egirth = (g : ℕ∞)) :
    ((G.adjMatrix ℝ) ^ g).trace =
      (Fintype.card V : ℝ) * (cycleFreeClosedWalkCount g k : ℝ) +
        2 * (g : ℝ) * (G.cycleCount g : ℝ) := by
  classical
  rw [trace_adjMatrix_pow_eq_card_closedWalks]
  have hsplit : ∀ u : V, Fintype.card {w : G.Walk u u // w.length = g} =
      Fintype.card {w : G.Walk u u // w.length = g ∧ ¬ w.IsCycle} +
        Fintype.card {w : G.Walk u u // w.length = g ∧ w.IsCycle} := fun u ↦ by
    let eqv : {w : G.Walk u u // w.length = g} ≃
        {w : G.Walk u u // w.length = g ∧ ¬ w.IsCycle} ⊕
          {w : G.Walk u u // w.length = g ∧ w.IsCycle} :=
      { toFun := fun ⟨w, hw⟩ ↦ if hc : w.IsCycle then Sum.inr ⟨w, hw, hc⟩ else Sum.inl ⟨w, hw, hc⟩
        invFun := fun | Sum.inl ⟨w, hw, _⟩ => ⟨w, hw⟩ | Sum.inr ⟨w, hw, _⟩ => ⟨w, hw⟩
        left_inv := fun ⟨w, _⟩ ↦ by by_cases hc : w.IsCycle <;> simp [hc]
        right_inv := fun | Sum.inl ⟨_, _, hc⟩ => by simp [hc] | Sum.inr ⟨_, _, hc⟩ => by simp [hc] }
    rw [Fintype.card_congr eqv, Fintype.card_sum]
  have hcyc_sum :
      ∑ u : V, Fintype.card {w : G.Walk u u // w.length = g ∧ w.IsCycle} =
        2 * g * G.cycleCount g := by
    let eqv : (Σ u : V, {w : G.Walk u u // w.length = g ∧ w.IsCycle}) ≃
        {x : Σ u : V, {w : G.Walk u u // w.length = g} // x.2.val.IsCycle} :=
      { toFun := fun ⟨u, ⟨w, hw, hc⟩⟩ ↦ ⟨⟨u, ⟨w, hw⟩⟩, hc⟩
        invFun := fun ⟨⟨u, ⟨w, hw⟩⟩, hc⟩ ↦ ⟨u, ⟨w, hw, hc⟩⟩
        left_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr eqv, ← Nat.card_eq_fintype_card,
      card_isCycle_closedWalks_eq_two_mul]
  simp_rw [hsplit, Finset.sum_add_distrib, card_closedWalks_not_isCycle_eq hreg hg,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, hcyc_sum]
  push_cast; ring

end GirthBridge

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma isRegularOfDegree_adjSpectralRadius_eq {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : G.IsRegularOfDegree k) :
    G.adjSpectralRadius = (k : ℝ) := by
  classical
  rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, ← G.largestEigenvalue_def,
    hk.largestEigenvalue_eq]

/-- The `4`-cycle `cycleGraph 4` on `Fin 4` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_four : (cycleGraph 4).IsRegularOfDegree 2 :=
  fun _ ↦ cycleGraph_degree_three_le (n := 1)

/-- The `4`-cycle `cycleGraph 4` on `Fin 4` has extended girth `4`. -/
theorem egirth_cycleGraph_four : (cycleGraph 4).egirth = 4 := by
  refine le_antisymm ?_ ?_
  · simpa [cycleGraph.length_cycle] using (cycleGraph.isCycle_cycle (n := 1)).egirth_le_length
  · rw [le_egirth]
    intro a c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even (by decide)
    obtain ⟨r, hr⟩ := isBipartite_iff_forall_walk_even_length.mp hbip a c
    exact_mod_cast (by omega : 4 ≤ c.length)

/-- On `Fin 4`, `cycleGraph 4` satisfies `tr(A(C_4)^2) = 8`. -/
theorem trace_adjMatrix_sq_cycleGraph_four : ((cycleGraph 4).adjMatrix ℝ ^ 2).trace = 8 := by
  rw [trace_adjMatrix_pow_eq_of_lt_egirth isRegularOfDegree_cycleGraph_four
    (by rw [egirth_cycleGraph_four]; decide), cycleFreeClosedWalkCount_two, Fintype.card_fin]
  norm_num

/-- On `Fin 4`, `cycleGraph 4` has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_cycleGraph_four : (cycleGraph 4).adjSpectralRadius = 2 := by
  simpa using isRegularOfDegree_adjSpectralRadius_eq isRegularOfDegree_cycleGraph_four

/-- On `Fin 4`, `cycleGraph 4` has leading adjacency eigenvalue `2`. -/
theorem adjEigenvalues_zero_cycleGraph_four :
    (cycleGraph 4).adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
  simpa [largestEigenvalue_def] using isRegularOfDegree_cycleGraph_four.largestEigenvalue_eq

/-- On `Fin 4`, `K_4` satisfies `tr(A(K_4)^2) = 12`. -/
theorem trace_adjMatrix_sq_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ ^ 2).trace = 12 := by
  rw [trace_adjMatrix_pow_eq_of_lt_egirth (IsRegularOfDegree.top (V := Fin 4))
    (by rw [egirth_top_fin_four]; decide), cycleFreeClosedWalkCount_two, Fintype.card_fin]
  norm_num

/-- On `Fin 4`, `K_4` has `4` triangles (`cycleCount 3 = 4`). -/
theorem cycleCount_three_top_fin_four : (⊤ : SimpleGraph (Fin 4)).cycleCount 3 = 4 := by
  rw [cycleCount_three_eq_card_cliqueFinset_three]
  have hcl : (⊤ : SimpleGraph (Fin 4)).cliqueFinset 3 =
      Finset.univ.filter (fun s : Finset (Fin 4) ↦ s.card = 3) := by
    ext s; simp [mem_cliqueFinset_iff, isNClique_iff, isClique_iff]
  rw [hcl]; decide

/-- On `Fin 4`, `K_4` satisfies `tr(A(K_4)^3) = 24`. -/
theorem trace_adjMatrix_cube_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ ^ 3).trace = 24 := by
  rw [trace_adjMatrix_pow_egirth_eq (IsRegularOfDegree.top (V := Fin 4)) egirth_top_fin_four,
    cycleFreeClosedWalkCount_odd (by decide : Odd 3), cycleCount_three_top_fin_four,
    Fintype.card_fin]
  norm_num

/-- On `Fin 4`, `K_4` has leading adjacency eigenvalue `3`. -/
theorem adjEigenvalues_zero_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).adjEigenvalues ⟨0, Fintype.card_pos⟩ = 3 := by
  simpa [largestEigenvalue_def] using (IsRegularOfDegree.top (V := Fin 4)).largestEigenvalue_eq

/-- The complete bipartite graph `K_{3,3}` on `Fin 3 ⊕ Fin 3` is `3`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_fin_three_three
    (lf : (completeBipartiteGraph (Fin 3) (Fin 3)).LocallyFinite) :
    @IsRegularOfDegree _ (completeBipartiteGraph (Fin 3) (Fin 3)) lf 3 := by
  classical
  intro v; convert degree_completeBipartiteGraph_fin_three_three v

/-- On `Fin 3 ⊕ Fin 3`, `K_{3,3}` satisfies `tr(A(K_{3,3})^2) = 18`. -/
theorem trace_adjMatrix_sq_completeBipartiteGraph_fin_three_three
    (d : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    (@adjMatrix ℝ _ (completeBipartiteGraph (Fin 3) (Fin 3)) d _ _ ^ 2).trace = 18 := by
  classical
  have htr := @trace_adjMatrix_pow_eq_of_lt_egirth _ _ _ _ d 3 2
    (isRegularOfDegree_completeBipartiteGraph_fin_three_three _)
    (by rw [egirth_completeBipartiteGraph_fin_three_three]; decide)
  rw [htr, cycleFreeClosedWalkCount_two, Fintype.card_sum, Fintype.card_fin]
  norm_num

/-- On `Fin 3 ⊕ Fin 3`, `K_{3,3}` satisfies `tr(A(K_{3,3})^3) = 0`. -/
theorem trace_adjMatrix_cube_completeBipartiteGraph_fin_three_three
    (d : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    (@adjMatrix ℝ _ (completeBipartiteGraph (Fin 3) (Fin 3)) d _ _ ^ 3).trace = 0 := by
  classical
  have htr := @trace_adjMatrix_pow_eq_of_lt_egirth _ _ _ _ d 3 3
    (isRegularOfDegree_completeBipartiteGraph_fin_three_three _)
    (by rw [egirth_completeBipartiteGraph_fin_three_three]; decide)
  rw [htr, cycleFreeClosedWalkCount_odd (by decide : Odd 3)]
  norm_num

/-- On `Fin 3 ⊕ Fin 3`, `K_{3,3}` satisfies `tr(A(K_{3,3})^4) = 162`. -/
theorem trace_adjMatrix_pow_four_completeBipartiteGraph_fin_three_three
    (d : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    (@adjMatrix ℝ _ (completeBipartiteGraph (Fin 3) (Fin 3)) d _ _ ^ 4).trace = 162 := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let A := @adjMatrix ℝ _ G d _ _
  have hA2 : ∀ u v : Fin 3 ⊕ Fin 3, (A ^ 2) u v =
      match u, v with | .inl _, .inl _ => 3 | .inr _, .inr _ => 3 | _, _ => 0 := by
    intro u v; rw [sq, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases u with a | a <;> rcases v with b | b <;>
      simp [A, G, adjMatrix_apply, Finset.sum_const, Finset.card_univ]
  have hA4_diag : ∀ u : Fin 3 ⊕ Fin 3, (A ^ 4) u u = 27 := fun u ↦ by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases u with a | a <;> simp [hA2, Finset.sum_const, Finset.card_univ] <;> norm_num
  change (A ^ 4).trace = 162; simp [Matrix.trace, hA4_diag]; norm_num

/-- On `Fin 3 ⊕ Fin 3`, `K_{3,3}` has `9` unoriented `4`-cycles (`cycleCount 4 = 9`). -/
theorem cycleCount_four_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).cycleCount 4 = 9 := by
  classical
  have htr := trace_adjMatrix_pow_egirth_eq
    (isRegularOfDegree_completeBipartiteGraph_fin_three_three _)
    egirth_completeBipartiteGraph_fin_three_three
  rw [trace_adjMatrix_pow_four_completeBipartiteGraph_fin_three_three _,
    cycleFreeClosedWalkCount_four_real, Fintype.card_sum, Fintype.card_fin] at htr
  norm_num at htr
  have hreal : ((completeBipartiteGraph (Fin 3) (Fin 3)).cycleCount 4 : ℝ) = 9 := by linarith
  exact_mod_cast hreal

/-- On `Fin 3 ⊕ Fin 3`, `K_{3,3}` has adjacency spectral radius `3`. -/
theorem adjSpectralRadius_completeBipartiteGraph_fin_three_three
    (d : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    @adjSpectralRadius _ _ (completeBipartiteGraph (Fin 3) (Fin 3)) d = 3 := by
  classical
  have hd : d = Classical.decRel _ := Subsingleton.elim _ _
  simpa [hd] using isRegularOfDegree_adjSpectralRadius_eq
    (isRegularOfDegree_completeBipartiteGraph_fin_three_three _)

/-- On `Fin 3 ⊕ Fin 3`, `K_{3,3}` has leading adjacency eigenvalue `3`. -/
theorem adjEigenvalues_zero_completeBipartiteGraph_fin_three_three
    (d : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    @adjEigenvalues _ _ _ (completeBipartiteGraph (Fin 3) (Fin 3)) d
      ⟨0, Fintype.card_pos⟩ = 3 := by
  classical
  have hd : d = Classical.decRel _ := Subsingleton.elim _ _
  simpa [hd, largestEigenvalue_def] using
    (isRegularOfDegree_completeBipartiteGraph_fin_three_three _).largestEigenvalue_eq

private lemma isRegularOfDegree_compl_cycleGraph_four : (cycleGraph 4)ᶜ.IsRegularOfDegree 1 := by
  simpa using isRegularOfDegree_cycleGraph_four.compl

/-- The `1`-regular complement `(cycleGraph 4)ᶜ` on `Fin 4` is not connected. -/
theorem not_connected_compl_cycleGraph_four : ¬ (cycleGraph 4)ᶜ.Connected := by
  intro hconn; obtain ⟨w⟩ := hconn 0 1
  have hwalk : ∀ {a b : Fin 4} (p : (cycleGraph 4)ᶜ.Walk a b),
      (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      have hy : y = 0 ∨ y = 2 := by
        have hxy' : (cycleGraph 4)ᶜ.Adj x y := hxy
        rcases ha with rfl | rfl <;> fin_cases y <;> revert hxy' <;> decide
      exact ih hy
  rcases hwalk w (Or.inl rfl) with h | h <;> cases h

/-- Even without connectedness, the `1`-regular graph `(cycleGraph 4)ᶜ` has spectral radius `1`.
-/
theorem adjSpectralRadius_compl_cycleGraph_four : (cycleGraph 4)ᶜ.adjSpectralRadius = 1 := by
  simpa using isRegularOfDegree_adjSpectralRadius_eq isRegularOfDegree_compl_cycleGraph_four

/-- Even without connectedness, `(cycleGraph 4)ᶜ` has leading adjacency eigenvalue `1`. -/
theorem adjEigenvalues_zero_compl_cycleGraph_four :
    (cycleGraph 4)ᶜ.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 1 := by
  simpa [largestEigenvalue_def] using isRegularOfDegree_compl_cycleGraph_four.largestEigenvalue_eq

end Witnesses

end SimpleGraph
