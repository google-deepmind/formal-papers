module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.FinCases

/-!
# Pancake Graphs: Prefix Reversals, Regularity, Connectivity, and Retraction

This module develops the foundational group-theoretic and graph-theoretic theory of prefix-reversal
permutations and pancake graphs `SimpleGraph.pancakeGraph n` for `n : ℕ`:

1. **Prefix reversals (`Equiv.Perm.prefixRev`)**: involutive bijections reversing the first `k`
   entries of `Fin n` while fixing the remaining coordinates (`prefixRev_sq`, `prefixRev_inv`,
   `prefixRev_one`, `prefixRev_injective`, `swap_castSucc_succ_eq_prefixRev`), together with the
   canonical generating set `Equiv.Perm.prefixRevSet n` of cardinality `n - 1` (`1 ≤ n`).
2. **Pancake graph (`SimpleGraph.pancakeGraph`)**: defined as
   `SimpleGraph.mulCayley (Equiv.Perm.prefixRevSet n)`, with exact adjacency characterizations
   (`pancakeGraph_adj`), left-multiplication vertex-transitivity (`pancakeGraph_vertexTransitive`),
   exact `(n - 1)`-regularity (`isRegularOfDegree_pancakeGraph`), connectedness
   (`connected_pancakeGraph`), and finite-diameter properties (`ediam_pancakeGraph_ne_top`).
3. **Hierarchical structure and value deletion**: injective graph embeddings of
   `pancakeGraph n` into `pancakeGraph (n + 1)` indexed by the last coordinate `c : Fin (n + 1)`
   (`pancakeEmbed`, `pancakeCopy`), plus the 1-Lipschitz value-deletion retraction
   `Equiv.Perm.deleteLast` (`deleteLast_pancake_adj_or_eq`, `diam_pancakeGraph_le_succ`).
4. **Small pancake graphs**: isomorphism `pancakeGraph 3 ≃g cycleGraph 6`
   (`pancakeGraphThreeIsoCycleGraphSix`) and exact diameters for `n = 2` and `n = 3`.

## Main declarations

* `Equiv.Perm.prefixRev`, `Equiv.Perm.prefixRev_def`, `Equiv.Perm.prefixRev_apply_lt`,
  `Equiv.Perm.prefixRev_apply_ge`, `Equiv.Perm.prefixRev_sq`, `Equiv.Perm.prefixRev_inv`,
  `Equiv.Perm.involutive_prefixRev`, `Equiv.Perm.prefixRev_zero`, `Equiv.Perm.prefixRev_one`,
  `Equiv.Perm.prefixRev_injective`, `Equiv.Perm.prefixRev_ne_one`,
  `Equiv.Perm.swap_castSucc_succ_eq_prefixRev`, `Equiv.Perm.prefixReversal`,
  `Equiv.Perm.prefixReversal_def`, `Equiv.Perm.prefixReversal_eq_prefixRev`,
  `Equiv.Perm.prefixReversal_of_gt`, `Equiv.Perm.involutive_prefixReversal`,
  `Equiv.Perm.prefixReversal_inv`, `Equiv.Perm.prefixRevSet`, `Equiv.Perm.prefixRevSet_def`,
  `Equiv.Perm.mem_prefixRevSet_iff`, `Equiv.Perm.one_notMem_prefixRevSet`,
  `Equiv.Perm.inv_prefixRevSet`, `Equiv.Perm.ncard_prefixRevSet`.
* `SimpleGraph.pancakeGraph`, `SimpleGraph.pancakeGraph_def`, `SimpleGraph.pancakeGraph_adj`,
  `SimpleGraph.pancakeGraphMulLeftIso`, `SimpleGraph.pancakeGraph_vertexTransitive`,
  `SimpleGraph.isRegularOfDegree_pancakeGraph`, `SimpleGraph.connected_pancakeGraph`,
  `SimpleGraph.ediam_pancakeGraph_ne_top`.
* `Equiv.Perm.embedLast`, `Equiv.Perm.embedLast_def`, `Equiv.Perm.embedLast_apply_castSucc`,
  `Equiv.Perm.embedLast_apply_last`, `Equiv.Perm.embedLast_prefixRev`,
  `SimpleGraph.pancakeEmbed`, `SimpleGraph.pancakeEmbed_def`, `SimpleGraph.pancakeCopy`,
  `SimpleGraph.pancakeCopy_def`, `SimpleGraph.mem_verts_pancakeCopy_iff`,
  `SimpleGraph.pancakeCopy_adj_iff`, `SimpleGraph.disjoint_pancakeCopy_verts`,
  `SimpleGraph.exists_mem_verts_pancakeCopy`, `SimpleGraph.pancakeCopyCoeIso`,
  `SimpleGraph.pancakeCopyCoeIso_symm_apply`, `SimpleGraph.pancakeCopyCoeIso_apply_embed`,
  `SimpleGraph.pancakeGraph_three_iso_cycleGraph_six`,
  `SimpleGraph.diam_pancakeGraph_two`, `SimpleGraph.diam_pancakeGraph_three`.
* `Equiv.Perm.deleteLast`, `Equiv.Perm.deleteLast_def`, `Equiv.Perm.deleteLast_embedLast`,
  `SimpleGraph.deleteLast_pancake_adj_or_eq`, `SimpleGraph.dist_deleteLast_le`,
  `SimpleGraph.diam_pancakeGraph_le_succ`.

## References

* Harigovind V R, Pramod P Nair, *On The Diameter of Pancake Graphs*, arXiv:2204.08184 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Equiv.Perm

section PrefixRev

/-- The prefix reversal permutation on `Fin n` reversing the initial segment `[0, min k n)` and
fixing all indices `≥ min k n`. -/
@[expose]
def prefixRev (n k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := if _ : i.val < min k n then ⟨min k n - 1 - i.val, by omega⟩ else i
  invFun i := if _ : i.val < min k n then ⟨min k n - 1 - i.val, by omega⟩ else i
  left_inv i := by
    by_cases h : i.val < min k n
    · have h2 : min k n - 1 - i.val < min k n := by omega
      simp [h, h2, Fin.ext_iff]
      omega
    · simp [h]
  right_inv i := by
    by_cases h : i.val < min k n
    · have h2 : min k n - 1 - i.val < min k n := by omega
      simp [h, h2, Fin.ext_iff]
      omega
    · simp [h]

/-- Definitional expansion of `Equiv.Perm.prefixRev`. -/
theorem prefixRev_def (n k : ℕ) :
    prefixRev n k =
      { toFun := fun i ↦ if _ : i.val < min k n then ⟨min k n - 1 - i.val, by omega⟩ else i
        invFun := fun i ↦ if _ : i.val < min k n then ⟨min k n - 1 - i.val, by omega⟩ else i
        left_inv := (prefixRev n k).left_inv
        right_inv := (prefixRev n k).right_inv } := rfl

/-- Evaluation of `prefixRev n k` on an index `i.val < min k n`. -/
@[simp, grind =]
theorem prefixRev_apply_lt {n k : ℕ} {i : Fin n} (hi : i.val < min k n) :
    prefixRev n k i = ⟨min k n - 1 - i.val, by omega⟩ := by
  change (if _ : i.val < min k n then ⟨min k n - 1 - i.val, by omega⟩ else i) = _
  simp [hi]

/-- Evaluation of `prefixRev n k` on an index `min k n ≤ i.val`. -/
@[simp, grind =]
theorem prefixRev_apply_ge {n k : ℕ} {i : Fin n} (hi : min k n ≤ i.val) :
    prefixRev n k i = i := by
  change (if _ : i.val < min k n then ⟨min k n - 1 - i.val, by omega⟩ else i) = i
  simp [Nat.not_lt_of_ge hi]

/-- Applying `prefixRev n k` twice gives the identity. -/
@[simp]
theorem prefixRev_sq (n k : ℕ) : prefixRev n k * prefixRev n k = 1 := by
  ext i
  by_cases h : i.val < min k n
  · have h2 : min k n - 1 - i.val < min k n := by omega
    simp [Perm.mul_apply, h, h2]
    omega
  · simp [Perm.mul_apply, Nat.le_of_not_lt h]

/-- Every prefix reversal is its own inverse. -/
@[simp]
theorem prefixRev_inv (n k : ℕ) : (prefixRev n k)⁻¹ = prefixRev n k :=
  inv_eq_iff_mul_eq_one.mpr (prefixRev_sq n k)

/-- Every prefix reversal `prefixRev n k` is an involution on `Fin n`. -/
theorem involutive_prefixRev (n k : ℕ) : Function.Involutive (prefixRev n k) :=
  (prefixRev n k).left_inv

/-- Reversing the empty prefix is the identity permutation. -/
@[simp]
theorem prefixRev_zero (n : ℕ) : prefixRev n 0 = 1 := by
  ext i
  simp

/-- Reversing the prefix of length `1` is the identity permutation. -/
@[simp]
theorem prefixRev_one (n : ℕ) : prefixRev n 1 = 1 := by
  ext i
  by_cases h : i.val < min 1 n
  · have h0 : i.val = 0 := by omega
    rw [prefixRev_apply_lt h]
    simp only [Perm.one_apply]
    have hmin : min 1 n = 1 := by omega
    rw [hmin, h0]
  · simp [Nat.le_of_not_lt h]

/-- Value-level evaluation of `prefixRev n k` on an index `i.val < min k n`. -/
theorem prefixRev_val_lt {n k : ℕ} {i : Fin n} (hi : i.val < min k n) :
    (prefixRev n k i).val = min k n - 1 - i.val := by
  rw [prefixRev_apply_lt hi, Fin.val_mk]

/-- Value-level evaluation of `prefixRev n k` on an index `min k n ≤ i.val`. -/
theorem prefixRev_val_ge {n k : ℕ} {i : Fin n} (hi : min k n ≤ i.val) :
    (prefixRev n k i).val = i.val := by
  rw [prefixRev_apply_ge hi]

/-- If `k ≥ n`, `prefixRev n k` equals `prefixRev n n`. -/
theorem prefixRev_of_le {n k : ℕ} (hk : n ≤ k) : prefixRev n k = prefixRev n n := by
  ext i
  have hi : i.val < n := i.isLt
  have h1 : i.val < min k n := by omega
  have h2 : i.val < min n n := by omega
  rw [prefixRev_apply_lt h1, prefixRev_apply_lt h2]
  simp only [min_eq_right hk, min_self]

/-- Prefix reversals of lengths `1 ≤ k₁, k₂ ≤ n` are equal iff their lengths are equal. -/
theorem prefixRev_injective {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle₁ : k₁ ≤ n)
    (hk₂ : 1 ≤ k₂) (hle₂ : k₂ ≤ n) (heq : prefixRev n k₁ = prefixRev n k₂) : k₁ = k₂ := by
  have h1 : min k₁ n = k₁ := min_eq_left hle₁
  have h2 : min k₂ n = k₂ := min_eq_left hle₂
  have h01 : (⟨0, by omega⟩ : Fin n).val < min k₁ n := by simp [h1]; omega
  have h02 : (⟨0, by omega⟩ : Fin n).val < min k₂ n := by simp [h2]; omega
  have hv := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) heq
  rw [prefixRev_apply_lt h01, prefixRev_apply_lt h02] at hv
  simp [h1, h2] at hv
  omega

/-- Every prefix reversal of length `2 ≤ k ≤ n` is nontrivial. -/
theorem prefixRev_ne_one {n k : ℕ} (hk : 2 ≤ k) (hle : k ≤ n) : prefixRev n k ≠ 1 := by
  intro h
  rw [← prefixRev_one n] at h
  have := prefixRev_injective (by omega) hle (by omega) (by omega) h
  omega

/-- Adjacent transposition `swap j.castSucc j.succ` expressed as a product of prefix reversals. -/
theorem swap_castSucc_succ_eq_prefixRev {n : ℕ} (j : Fin n) :
    Equiv.swap j.castSucc j.succ =
      if j.val = 0 then prefixRev (n + 1) 2
      else prefixRev (n + 1) (j.val + 2) * prefixRev (n + 1) 2 *
        prefixRev (n + 1) (j.val + 2) := by
  have hjlt : j.val < n := j.isLt
  have h2m : min 2 (n + 1) = 2 := min_eq_left (by omega)
  have hjm : min (j.val + 2) (n + 1) = j.val + 2 := min_eq_left (by omega)
  split_ifs with hj
  · ext i
    by_cases hi0 : i = j.castSucc
    · subst hi0
      rw [Equiv.swap_apply_left]
      rw [prefixRev_val_lt (by rw [h2m, Fin.val_castSucc, hj]; omega), h2m, Fin.val_castSucc,
        Fin.val_succ, hj]
    · by_cases hi1 : i = j.succ
      · subst hi1
        rw [Equiv.swap_apply_right]
        rw [prefixRev_val_lt (by rw [h2m, Fin.val_succ, hj]; omega), h2m, Fin.val_castSucc,
          Fin.val_succ, hj]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        have hne0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext (by rw [Fin.val_castSucc, hj, h]))
        have hne1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext (by rw [Fin.val_succ, hj, h]))
        rw [prefixRev_apply_ge (by rw [h2m]; omega)]
  · ext i
    simp only [Perm.mul_apply]
    by_cases hi1 : i = j.castSucc
    · subst hi1
      rw [Equiv.swap_apply_left]
      have ha : (j.castSucc : Fin (n + 1)).val < min (j.val + 2) (n + 1) := by
        rw [hjm, Fin.val_castSucc]; omega
      have h1 : (prefixRev (n + 1) (j.val + 2) j.castSucc).val = 1 := by
        rw [prefixRev_val_lt ha, hjm, Fin.val_castSucc]; omega
      have hb : (prefixRev (n + 1) (j.val + 2) j.castSucc).val < min 2 (n + 1) := by
        rw [h1, h2m]; omega
      have h2 : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) j.castSucc)).val = 0 := by
        rw [prefixRev_val_lt hb, h2m, h1]
      have hc : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) j.castSucc)).val <
          min (j.val + 2) (n + 1) := by
        rw [h2, hjm]; omega
      change (Fin.succ j).val =
        (prefixRev (n + 1) (j.val + 2)
          (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) j.castSucc))).val
      rw [prefixRev_val_lt hc, hjm, h2, Fin.val_succ]
      omega
    · by_cases hi2 : i = j.succ
      · subst hi2
        rw [Equiv.swap_apply_right]
        have ha : (j.succ : Fin (n + 1)).val < min (j.val + 2) (n + 1) := by
          rw [hjm, Fin.val_succ]; omega
        have h1 : (prefixRev (n + 1) (j.val + 2) j.succ).val = 0 := by
          rw [prefixRev_val_lt ha, hjm, Fin.val_succ]; omega
        have hb : (prefixRev (n + 1) (j.val + 2) j.succ).val < min 2 (n + 1) := by
          rw [h1, h2m]; omega
        have h2 : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) j.succ)).val = 1 := by
          rw [prefixRev_val_lt hb, h2m, h1]
        have hc : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) j.succ)).val <
            min (j.val + 2) (n + 1) := by
          rw [h2, hjm]; omega
        change (Fin.castSucc j).val =
          (prefixRev (n + 1) (j.val + 2)
            (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) j.succ))).val
        rw [prefixRev_val_lt hc, hjm, h2, Fin.val_castSucc]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        by_cases hilt : i.val < j.val + 2
        · have hne1 : i.val ≠ j.val := fun h ↦ hi1 (Fin.ext (by rw [Fin.val_castSucc]; exact h))
          have hne2 : i.val ≠ j.val + 1 := fun h ↦ hi2 (Fin.ext (by rw [Fin.val_succ]; exact h))
          have ha : i.val < min (j.val + 2) (n + 1) := by rw [hjm]; omega
          have h1 : (prefixRev (n + 1) (j.val + 2) i).val = j.val + 1 - i.val := by
            rw [prefixRev_val_lt ha, hjm]; omega
          have hge : min 2 (n + 1) ≤ (prefixRev (n + 1) (j.val + 2) i).val := by
            rw [h1, h2m]; omega
          have h2 : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) i)).val =
              j.val + 1 - i.val := by
            rw [prefixRev_val_ge hge, h1]
          have hc : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) i)).val <
              min (j.val + 2) (n + 1) := by
            rw [h2, hjm]; omega
          rw [prefixRev_val_lt hc, hjm, h2]
          omega
        · have hge : min (j.val + 2) (n + 1) ≤ i.val := by rw [hjm]; omega
          have h1 : (prefixRev (n + 1) (j.val + 2) i).val = i.val := prefixRev_val_ge hge
          have hge2 : min 2 (n + 1) ≤ (prefixRev (n + 1) (j.val + 2) i).val := by
            rw [h1, h2m]; omega
          have h2 : (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) i)).val = i.val := by
            rw [prefixRev_val_ge hge2, h1]
          have hge3 : min (j.val + 2) (n + 1) ≤
              (prefixRev (n + 1) 2 (prefixRev (n + 1) (j.val + 2) i)).val := by
            rw [h2, hjm]; omega
          rw [prefixRev_val_ge hge3, h2]

/-- The canonical generating set `{prefixRev n k | 2 ≤ k ≤ n}` of the `n`-pancake graph. -/
@[expose]
def prefixRevSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {g | ∃ k, 2 ≤ k ∧ k ≤ n ∧ g = prefixRev n k}

/-- Definitional expansion of `Equiv.Perm.prefixRevSet`. -/
theorem prefixRevSet_def (n : ℕ) :
    prefixRevSet n = {g | ∃ k, 2 ≤ k ∧ k ≤ n ∧ g = prefixRev n k} := rfl

/-- Membership characterization of `Equiv.Perm.prefixRevSet`. -/
@[grind =]
theorem mem_prefixRevSet_iff {n : ℕ} {g : Equiv.Perm (Fin n)} :
    g ∈ prefixRevSet n ↔ ∃ k, 2 ≤ k ∧ k ≤ n ∧ g = prefixRev n k := Iff.rfl

/-- A prefix reversal `prefixRev n k` belongs to `prefixRevSet n` when `2 ≤ k ≤ n`. -/
theorem prefixRev_mem_prefixRevSet {n k : ℕ} (hk : 2 ≤ k) (hle : k ≤ n) :
    prefixRev n k ∈ prefixRevSet n :=
  ⟨k, hk, hle, rfl⟩

/-- The identity permutation does not belong to `prefixRevSet n`. -/
theorem one_notMem_prefixRevSet (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∉ prefixRevSet n := by
  rintro ⟨k, hk, hle, h⟩
  exact prefixRev_ne_one hk hle h.symm

/-- `prefixRevSet n` is closed under inversion. -/
@[simp]
theorem inv_prefixRevSet (n : ℕ) : (prefixRevSet n)⁻¹ = prefixRevSet n := by
  ext g
  simp only [Set.mem_inv, mem_prefixRevSet_iff]
  constructor
  · rintro ⟨k, hk, hle, h⟩
    refine ⟨k, hk, hle, ?_⟩
    have := congrArg Inv.inv h
    simpa [prefixRev_inv] using this
  · rintro ⟨k, hk, hle, rfl⟩
    exact ⟨k, hk, hle, by simp⟩

/-- `prefixRevSet n` is finite for every `n`. -/
theorem finite_prefixRevSet (n : ℕ) : (prefixRevSet n).Finite := Set.toFinite _

/-- The cardinality of `prefixRevSet n` is `n - 1` (for all `n`, since `0 - 1 = 0`). -/
@[simp]
theorem ncard_prefixRevSet (n : ℕ) : (prefixRevSet n).ncard = n - 1 := by
  classical
  cases n with
  | zero =>
    have hem : prefixRevSet 0 = ∅ := by
      ext g
      simp only [mem_prefixRevSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, hle, _⟩
      omega
    simp [hem]
  | succ m =>
    have himg : prefixRevSet (m + 1) =
        (fun i : Fin m ↦ prefixRev (m + 1) (i.val + 2)) '' (_root_.Set.univ : Set (Fin m)) := by
      ext g
      simp only [mem_prefixRevSet_iff, Set.mem_image]
      constructor
      · rintro ⟨k, hk, hle, rfl⟩
        refine ⟨⟨k - 2, by omega⟩, _root_.Set.mem_univ _, ?_⟩
        have hadd : k - 2 + 2 = k := by omega
        rw [Fin.val_mk, hadd]
      · rintro ⟨i, -, rfl⟩
        exact ⟨i.val + 2, by omega, by omega, rfl⟩
    rw [himg, Set.InjOn.ncard_image (by
      intro a _ b _ hab
      have hinj := prefixRev_injective (by omega) (by omega) (by omega) (by omega) hab
      ext; omega)]
    simp

private lemma adj_swap_mem_closure_prefixRevSet {m : ℕ} (j : Fin m) :
    Equiv.swap j.castSucc j.succ ∈ Subgroup.closure (prefixRevSet (m + 1)) := by
  rw [swap_castSucc_succ_eq_prefixRev]
  split_ifs with hz
  · exact Subgroup.subset_closure (prefixRev_mem_prefixRevSet (by omega) (by omega))
  · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_ <;>
      exact Subgroup.subset_closure (prefixRev_mem_prefixRevSet (by omega) (by omega))

/-- Every permutation of `Fin n` lies in the subgroup generated by `prefixRevSet n`. -/
theorem closure_prefixRevSet_eq_top (n : ℕ) :
    Subgroup.closure (prefixRevSet n) = ⊤ := by
  classical
  cases n with
  | zero =>
    rw [Subgroup.eq_top_iff']
    intro g
    rw [Subsingleton.elim g 1]
    exact Subgroup.one_mem _
  | succ m =>
    rw [Subgroup.eq_top_iff']
    intro g
    refine Perm.swap_induction_on g (Subgroup.one_mem _) fun {σ} x y hxy hσ ↦ ?_
    have hswap : Equiv.swap x y ∈ Subgroup.closure (prefixRevSet (m + 1)) := by
      suffices h_adj : ∀ d a_val : ℕ, ∀ ha : a_val < m + 1, ∀ hb : a_val + 1 + d < m + 1,
          Equiv.swap (⟨a_val, ha⟩ : Fin (m + 1)) ⟨a_val + 1 + d, hb⟩ ∈
            Subgroup.closure (prefixRevSet (m + 1)) by
        have h_lt : ∀ a b : Fin (m + 1), a < b →
            Equiv.swap a b ∈ Subgroup.closure (prefixRevSet (m + 1)) := by
          rintro ⟨a_val, ha⟩ ⟨b_val, hb⟩ hab
          have hlt : a_val < b_val := hab
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : a_val + 1 ≤ b_val)
          have hbd : a_val + 1 + d = b_val := by omega
          have heq : (⟨a_val + 1 + d, hbd ▸ hb⟩ : Fin (m + 1)) = ⟨b_val, hb⟩ := Fin.ext hbd
          rw [← heq]
          exact h_adj d a_val ha (hbd ▸ hb)
        rcases lt_trichotomy x y with hlt | heq | hgt
        · exact h_lt x y hlt
        · exact (hxy heq).elim
        · rw [Equiv.swap_comm]; exact h_lt y x hgt
      intro d
      induction d with
      | zero =>
        intro a_val ha hb
        let j : Fin m := ⟨a_val, by omega⟩
        have hj1 : j.castSucc = ⟨a_val, ha⟩ := rfl
        have hj2 : j.succ = ⟨a_val + 1 + 0, hb⟩ := Fin.ext rfl
        rw [← hj1, ← hj2]
        exact adj_swap_mem_closure_prefixRevSet j
      | succ d ih =>
        intro a_val ha hb
        let mid : Fin (m + 1) := ⟨a_val + 1, by omega⟩
        have h1 : Equiv.swap ⟨a_val, ha⟩ mid ∈ Subgroup.closure (prefixRevSet (m + 1)) := by
          let j : Fin m := ⟨a_val, by omega⟩
          have hj1 : j.castSucc = ⟨a_val, ha⟩ := rfl
          have hj2 : j.succ = mid := rfl
          rw [← hj1, ← hj2]
          exact adj_swap_mem_closure_prefixRevSet j
        have h2 : Equiv.swap mid ⟨a_val + 1 + (d + 1), hb⟩ ∈
            Subgroup.closure (prefixRevSet (m + 1)) := by
          have hadd : (a_val + 1) + 1 + d = a_val + 1 + (d + 1) := by omega
          have h_target : (⟨(a_val + 1) + 1 + d, hadd ▸ hb⟩ : Fin (m + 1)) =
              ⟨a_val + 1 + (d + 1), hb⟩ := Fin.ext hadd
          rw [← h_target]
          exact ih (a_val + 1) (by omega) (hadd ▸ hb)
        have hconj : Equiv.swap (⟨a_val, ha⟩ : Fin (m + 1)) ⟨a_val + 1 + (d + 1), hb⟩ =
            Equiv.swap ⟨a_val, ha⟩ mid * Equiv.swap mid ⟨a_val + 1 + (d + 1), hb⟩ *
              Equiv.swap ⟨a_val, ha⟩ mid := by
          let x0 : Fin (m + 1) := ⟨a_val, ha⟩
          let z0 : Fin (m + 1) := ⟨a_val + 1 + (d + 1), hb⟩
          have hxm : x0 ≠ mid := fun h ↦ by
            have := congrArg Fin.val h; dsimp [x0, mid] at this; omega
          have hxz : x0 ≠ z0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [x0, z0] at this; omega
          have hmz : mid ≠ z0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [mid, z0] at this; omega
          change Equiv.swap x0 z0 = Equiv.swap x0 mid * Equiv.swap mid z0 * Equiv.swap x0 mid
          ext z
          simp only [Perm.mul_apply]
          by_cases h1 : z = x0
          · subst h1
            have s1 : Equiv.swap x0 mid x0 = mid := Equiv.swap_apply_left x0 mid
            have s2 : Equiv.swap mid z0 mid = z0 := Equiv.swap_apply_left mid z0
            have s3 : Equiv.swap x0 mid z0 = z0 := Equiv.swap_apply_of_ne_of_ne hxz.symm hmz.symm
            rw [Equiv.swap_apply_left, s1, s2, s3]
          · by_cases h2 : z = mid
            · subst h2
              have s1 : Equiv.swap x0 mid mid = x0 := Equiv.swap_apply_right x0 mid
              have s2 : Equiv.swap mid z0 x0 = x0 := Equiv.swap_apply_of_ne_of_ne hxm hxz
              have s3 : Equiv.swap x0 mid x0 = mid := Equiv.swap_apply_left x0 mid
              rw [Equiv.swap_apply_of_ne_of_ne hxm.symm hmz, s1, s2, s3]
            · by_cases h3 : z = z0
              · subst h3
                have s1 : Equiv.swap x0 mid z0 = z0 :=
                  Equiv.swap_apply_of_ne_of_ne hxz.symm hmz.symm
                have s2 : Equiv.swap mid z0 z0 = mid := Equiv.swap_apply_right mid z0
                have s3 : Equiv.swap x0 mid mid = x0 := Equiv.swap_apply_right x0 mid
                rw [Equiv.swap_apply_right, s1, s2, s3]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hconj]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1
    exact Subgroup.mul_mem _ hswap hσ

/-- The `k`-prefix reversal permutation on `Fin n` using the `n < k ↦ 1` convention:
reverses `[0, k)` via `prefixRev n k` when `k ≤ n`, and equals `1` when `n < k`. -/
@[expose]
def prefixReversal (n k : ℕ) : Equiv.Perm (Fin n) :=
  if k ≤ n then prefixRev n k else 1

/-- Pointwise definitional unfolding of `Equiv.Perm.prefixReversal`. -/
theorem prefixReversal_def (n k : ℕ) (x : Fin n) :
    prefixReversal n k x =
      if h : k ≤ n ∧ x.val < k then ⟨k - 1 - x.val, by omega⟩ else x := by
  by_cases hk : k ≤ n
  · by_cases hx : x.val < k
    · have hx' : x.val < min k n := by omega
      simp [prefixReversal, hk, hx, prefixRev_apply_lt hx']
    · have hx' : min k n ≤ x.val := by omega
      simp [prefixReversal, hk, hx, prefixRev_apply_ge hx']
  · simp [prefixReversal, hk]

/-- When `k ≤ n`, `prefixReversal n k` coincides with `prefixRev n k`. -/
theorem prefixReversal_eq_prefixRev {n k : ℕ} (hk : k ≤ n) :
    prefixReversal n k = prefixRev n k := by
  simp [prefixReversal, hk]

/-- When `n < k`, `prefixReversal n k` acts as the identity permutation. -/
theorem prefixReversal_of_gt {n k : ℕ} (h : n < k) : prefixReversal n k = 1 := by
  simp [prefixReversal, Nat.not_le_of_gt h]

/-- Every prefix reversal `prefixReversal n k` is an involution on `Fin n`. -/
theorem involutive_prefixReversal (n k : ℕ) : Function.Involutive (prefixReversal n k) := by
  by_cases hk : k ≤ n
  · rw [prefixReversal_eq_prefixRev hk]
    exact involutive_prefixRev n k
  · rw [prefixReversal_of_gt (Nat.lt_of_not_ge hk)]
    exact fun _ ↦ rfl

/-- Every `prefixReversal n k` is its own inverse. -/
@[simp]
theorem prefixReversal_inv (n k : ℕ) : (prefixReversal n k)⁻¹ = prefixReversal n k := by
  by_cases hk : k ≤ n
  · rw [prefixReversal_eq_prefixRev hk, prefixRev_inv]
  · rw [prefixReversal_of_gt (Nat.lt_of_not_ge hk), inv_one]

end PrefixRev

section HierarchyPerm

/-- Embed a permutation `σ : Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` by fixing
the last coordinate `Fin.last n`. -/
@[expose]
def embedLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j ↦ (σ j).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun j ↦ (σ⁻¹ j).castSucc)
  left_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Definitional expansion of `Equiv.Perm.embedLast`. -/
theorem embedLast_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ i : Fin (n + 1),
      embedLast σ i = Fin.lastCases (Fin.last n) (fun j ↦ (σ j).castSucc) i :=
  fun _ ↦ rfl

@[simp, grind =]
theorem embedLast_apply_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    embedLast σ j.castSucc = (σ j).castSucc := by
  simp [embedLast_def]

@[simp, grind =]
theorem embedLast_apply_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedLast σ (Fin.last n) = Fin.last n := by
  simp [embedLast_def]

/-- `embedLast` is a group homomorphism `Perm (Fin n) →* Perm (Fin (n + 1))`. -/
@[expose]
def embedLastHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun := embedLast
  map_one' := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  map_mul' σ τ := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

@[simp, grind =]
theorem embedLastHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedLastHom n σ = embedLast σ := rfl

/-- `embedLast` is injective. -/
theorem embedLast_injective {n : ℕ} : Function.Injective (embedLast (n := n)) := by
  intro σ τ h
  ext j
  have := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ (f j.castSucc).val) h
  simpa using this

/-- Embedding commutes with prefix reversals for `k ≤ n`. -/
@[simp]
theorem embedLast_prefixRev {n k : ℕ} (hk : k ≤ n) :
    embedLast (prefixRev n k) = prefixRev (n + 1) k := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    have hge : min k (n + 1) ≤ (Fin.last n : Fin (n + 1)).val := by
      simp only [Fin.val_last]
      omega
    rw [embedLast_apply_last, prefixRev_apply_ge hge]
  | cast j =>
    rw [embedLast_apply_castSucc]
    by_cases hj : j.val < k
    · have h1 : j.val < min k n := by omega
      have h2 : (j.castSucc : Fin (n + 1)).val < min k (n + 1) := by
        rw [Fin.val_castSucc]; omega
      rw [prefixRev_apply_lt h1, prefixRev_apply_lt h2]
      simp only [Fin.val_castSucc]
      omega
    · have h1 : min k n ≤ j.val := by omega
      have h2 : min k (n + 1) ≤ (j.castSucc : Fin (n + 1)).val := by
        rw [Fin.val_castSucc]; omega
      rw [prefixRev_apply_ge h1, prefixRev_apply_ge h2]

/-- Value-deletion retraction `Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin n)`: removes the value
`Fin.last n` from the one-line notation `[π(0), ..., π(n)]` and preserves the relative order of the
remaining `n` positions. -/
noncomputable def deleteLast {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦
      ⟨(π ((π.symm (Fin.last n)).succAbove i)).val,
        Fin.val_lt_last fun heq ↦
          (π.symm (Fin.last n)).succAbove_ne i (π.injective (by simpa using heq))⟩)
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      apply (π.symm (Fin.last n)).succAbove_right_injective
      apply π.injective
      ext
      simpa using congrArg Fin.val hij)

/-- Definitional expansion of `Equiv.Perm.deleteLast`. -/
theorem deleteLast_def {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ∀ i : Fin n,
      (deleteLast π i).val = (π ((π.symm (Fin.last n)).succAbove i)).val := by
  intro i
  rw [deleteLast, Equiv.ofBijective_apply]

@[simp, grind =]
theorem deleteLast_apply {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (deleteLast π i).val = (π ((π.symm (Fin.last n)).succAbove i)).val :=
  deleteLast_def π i

/-- Deleting `Fin.last n` from an embedded permutation recovers the original permutation. -/
@[simp]
theorem deleteLast_embedLast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    deleteLast (embedLast σ) = σ := by
  ext i
  have hsymm : (embedLast σ).symm (Fin.last n) = Fin.last n := by
    apply (embedLast σ).injective
    simp
  rw [deleteLast_apply, hsymm, Fin.succAbove_last, embedLast_apply_castSucc]
  simp

private lemma deleteLast_mul_prefixRev_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    deleteLast (π * prefixRev (n + 1) (n + 1)) =
      deleteLast π * prefixRev n n := by
  ext i
  let q := π.symm (Fin.last n)
  let r := prefixRev (n + 1) (n + 1)
  have hr_symm : (π * r).symm (Fin.last n) = r q := by
    apply (π * r).injective
    rw [Equiv.apply_symm_apply, Perm.mul_apply]
    have hsq : r (r q) = q :=
      congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f q) (prefixRev_sq (n + 1) (n + 1))
    rw [hsq]
    simp [q]
  have hr_val (x : Fin (n + 1)) : (r x).val = n - x.val := by
    have hlt : x.val < min (n + 1) (n + 1) := by simp [x.isLt]
    change (prefixRev (n + 1) (n + 1) x).val = _
    rw [prefixRev_apply_lt hlt]
    simp
  have hq_succ_rel : r ((r q).succAbove i) = q.succAbove (prefixRev n n i) := by
    have hrev_i : (prefixRev n n i).val = n - 1 - i.val := by
      have hlt : i.val < min n n := by simp [i.isLt]
      rw [prefixRev_apply_lt hlt]
      simp
    ext
    by_cases hlt : i.val < (r q).val
    · have h1 : (r q).succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hlt))
      have h2 : q ≤ (prefixRev n n i).castSucc := by
        rw [Fin.le_def]
        simp only [Fin.val_castSucc, hrev_i]
        have hrq := hr_val q
        omega
      have h3 : q.succAbove (prefixRev n n i) = (prefixRev n n i).succ :=
        Fin.succAbove_of_le_castSucc _ _ h2
      rw [h1, h3, hr_val, Fin.val_castSucc, Fin.val_succ, hrev_i]
      omega
    · have hle : r q ≤ i.castSucc := by
        rw [Fin.le_def]; simp; omega
      have h1 : (r q).succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ hle
      have h2 : (prefixRev n n i).castSucc < q := by
        rw [Fin.lt_def]
        simp only [Fin.val_castSucc, hrev_i]
        have hrq := hr_val q
        omega
      have h3 : q.succAbove (prefixRev n n i) = (prefixRev n n i).castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ h2
      rw [h1, h3, hr_val, Fin.val_succ, Fin.val_castSucc, hrev_i]
      omega
  rw [deleteLast_apply, Perm.mul_apply, hr_symm, hq_succ_rel, Perm.mul_apply, deleteLast_apply]

private lemma deleteLast_mul_prefixRev_lt {n k : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hk : 2 ≤ k) (hle : k ≤ n) :
    deleteLast (π * prefixRev (n + 1) k) = deleteLast π ∨
      ∃ k', 2 ≤ k' ∧ k' ≤ n ∧ deleteLast (π * prefixRev (n + 1) k) =
        deleteLast π * prefixRev n k' := by
  let q := π.symm (Fin.last n)
  let r := prefixRev (n + 1) k
  have hr_symm : (π * r).symm (Fin.last n) = r q := by
    apply (π * r).injective
    rw [Equiv.apply_symm_apply, Perm.mul_apply]
    have hsq : r (r q) = q :=
      congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f q) (prefixRev_sq (n + 1) k)
    rw [hsq]
    simp [q]
  by_cases hq : q.val < k
  · have hrq : (r q).val = k - 1 - q.val := by
      have h1 : q.val < min k (n + 1) := by omega
      change (prefixRev (n + 1) k q).val = _
      rw [prefixRev_apply_lt h1]
      simp [min_eq_left (by omega : k ≤ n + 1)]
    by_cases hk2 : k = 2
    · left
      subst hk2
      ext i
      rw [deleteLast_apply, Perm.mul_apply, hr_symm, deleteLast_apply]
      have hq_cases : q.val = 0 ∨ q.val = 1 := by omega
      rcases hq_cases with hq0 | hq1
      · have hrq1 : (r q).val = 1 := by omega
        by_cases hi0 : i.val = 0
        · have hs1 : (r q).succAbove i = ⟨0, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [hrq1, hi0]))]
            ext; exact hi0
          have hs2 : q.succAbove i = ⟨1, by omega⟩ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [hq0, hi0]))]
            ext; simp [hi0]
          have hr_zero : r ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
            change prefixRev (n + 1) 2 ⟨0, by omega⟩ = _
            rw [prefixRev_apply_lt (by simp [min_eq_left (by omega : 2 ≤ n + 1)])]
            ext; simp [min_eq_left (by omega : 2 ≤ n + 1)]
          rw [hs1, hs2, hr_zero]
        · have hs1 : (r q).succAbove i = i.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [hrq1]; omega))]
          have hs2 : q.succAbove i = i.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [hq0]))]
          have hr_ge : r i.succ = i.succ := by
            change prefixRev (n + 1) 2 i.succ = i.succ
            rw [prefixRev_apply_ge (by simp; omega)]
          rw [hs1, hs2, hr_ge]
      · have hrq0 : (r q).val = 0 := by omega
        by_cases hi0 : i.val = 0
        · have hs1 : (r q).succAbove i = ⟨1, by omega⟩ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [hrq0, hi0]))]
            ext; simp [hi0]
          have hs2 : q.succAbove i = ⟨0, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [hq1, hi0]))]
            ext; exact hi0
          have hr_one : r ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
            change prefixRev (n + 1) 2 ⟨1, by omega⟩ = _
            rw [prefixRev_apply_lt (by simp; omega)]
            ext; simp [min_eq_left (by omega : 2 ≤ n + 1)]
          rw [hs1, hs2, hr_one]
        · have hs1 : (r q).succAbove i = i.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [hrq0]))]
          have hs2 : q.succAbove i = i.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [hq1]; omega))]
          have hr_ge : r i.succ = i.succ := by
            change prefixRev (n + 1) 2 i.succ = i.succ
            rw [prefixRev_apply_ge (by simp; omega)]
          rw [hs1, hs2, hr_ge]
    · right
      refine ⟨k - 1, by omega, by omega, ?_⟩
      ext i
      rw [deleteLast_apply, Perm.mul_apply, hr_symm, Perm.mul_apply, deleteLast_apply]
      congr 1
      have hq_succ : r ((r q).succAbove i) = q.succAbove (prefixRev n (k - 1) i) := by
        have hk_min : min k (n + 1) = k := min_eq_left (by omega)
        have hk1_min : min (k - 1) n = k - 1 := min_eq_left (by omega)
        ext
        by_cases hi : i.val < k - 1
        · have hpi : (prefixRev n (k - 1) i).val = k - 2 - i.val := by
            rw [prefixRev_apply_lt (by omega)]; simp [hk1_min]; omega
          by_cases hlt : i.val < (r q).val
          · have h1 : (r q).succAbove i = i.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hlt))
            have hr_lt : r i.castSucc = ⟨k - 1 - i.val, by omega⟩ := by
              change prefixRev (n + 1) k i.castSucc = _
              rw [prefixRev_apply_lt (by simp [hk_min]; omega)]
              simp [hk_min]
            have h2 : q ≤ (prefixRev n (k - 1) i).castSucc := by
              rw [Fin.le_def]; simp only [Fin.val_castSucc, hpi]; omega
            have h3 : q.succAbove (prefixRev n (k - 1) i) = (prefixRev n (k - 1) i).succ :=
              Fin.succAbove_of_le_castSucc _ _ h2
            rw [h1, hr_lt, h3, Fin.val_succ, hpi]; simp; omega
          · have hle_r : r q ≤ i.castSucc := by rw [Fin.le_def]; simp; omega
            have h1 : (r q).succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ hle_r
            have hr_lt : r i.succ = ⟨k - 1 - (i.val + 1), by omega⟩ := by
              change prefixRev (n + 1) k i.succ = _
              rw [prefixRev_apply_lt (by simp [hk_min]; omega)]
              simp [hk_min]
            have h2 : (prefixRev n (k - 1) i).castSucc < q := by
              rw [Fin.lt_def]; simp only [Fin.val_castSucc, hpi]; omega
            have h3 : q.succAbove (prefixRev n (k - 1) i) = (prefixRev n (k - 1) i).castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ h2
            rw [h1, hr_lt, h3, Fin.val_castSucc, hpi]; simp; omega
        · have hpi : prefixRev n (k - 1) i = i := prefixRev_apply_ge (by omega)
          have hge1 : r q ≤ i.castSucc := by rw [Fin.le_def]; simp; omega
          have hge2 : q ≤ i.castSucc := by rw [Fin.le_def]; simp; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge1, hpi, Fin.succAbove_of_le_castSucc _ _ hge2]
          have hr_ge : r i.succ = i.succ := by
            change prefixRev (n + 1) k i.succ = i.succ
            rw [prefixRev_apply_ge (by simp [hk_min]; omega)]
          rw [hr_ge]
      rw [hq_succ]
  · right
    refine ⟨k, hk, hle, ?_⟩
    ext i
    rw [deleteLast_apply, Perm.mul_apply, hr_symm, Perm.mul_apply, deleteLast_apply]
    have hrq : r q = q := by
      change prefixRev (n + 1) k q = q
      rw [prefixRev_apply_ge (by rw [min_eq_left (by omega)]; omega)]
    rw [hrq]
    congr 1
    have hq_succ : r (q.succAbove i) = q.succAbove (prefixRev n k i) := by
      have hk_min : min k (n + 1) = k := min_eq_left (by omega)
      have hkn_min : min k n = k := min_eq_left hle
      ext
      by_cases hi : i.val < k
      · have hi_lt : i.castSucc < q := by
          rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
        have hpi_lt : (prefixRev n k i).val < k := by
          rw [prefixRev_apply_lt (by omega)]; simp [hkn_min]; omega
        have hpi_q : (prefixRev n k i).castSucc < q := by
          rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hi_lt, Fin.succAbove_of_castSucc_lt _ _ hpi_q]
        have hr_lt : r i.castSucc = ⟨k - 1 - i.val, by omega⟩ := by
          change prefixRev (n + 1) k i.castSucc = _
          rw [prefixRev_apply_lt (by simp [hk_min]; omega)]
          simp [hk_min]
        rw [hr_lt, Fin.val_castSucc, prefixRev_apply_lt (by omega)]
        simp [hkn_min]
      · have hpi : prefixRev n k i = i := prefixRev_apply_ge (by omega)
        rw [hpi]
        by_cases hi_q : i.castSucc < q
        · rw [Fin.succAbove_of_castSucc_lt _ _ hi_q]
          have hr_ge : r i.castSucc = i.castSucc := by
            change prefixRev (n + 1) k i.castSucc = i.castSucc
            rw [prefixRev_apply_ge (by simp [hk_min]; omega)]
          rw [hr_ge]
        · have hle_q : q ≤ i.castSucc := Nat.le_of_not_lt hi_q
          rw [Fin.succAbove_of_le_castSucc _ _ hle_q]
          have hr_ge : r i.succ = i.succ := by
            change prefixRev (n + 1) k i.succ = i.succ
            rw [prefixRev_apply_ge (by simp [hk_min]; omega)]
          rw [hr_ge]
    rw [hq_succ]

end HierarchyPerm

end Equiv.Perm

namespace SimpleGraph

open Equiv.Perm

section PancakeGraph

/-- The `n`-pancake graph `P_n`: the undirected Cayley graph on `Equiv.Perm (Fin n)` with respect
to the generating set `Equiv.Perm.prefixRevSet n` of all nontrivial prefix reversals. -/
@[expose]
def pancakeGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  mulCayley (prefixRevSet n)

/-- Definitional expansion of `SimpleGraph.pancakeGraph`. -/
theorem pancakeGraph_def (n : ℕ) :
    pancakeGraph n = mulCayley (prefixRevSet n) := rfl

/-- Classical decidability of adjacency in `pancakeGraph n`. -/
noncomputable instance instDecidablePancakeGraphAdj (n : ℕ) :
    DecidableRel (pancakeGraph n).Adj := by
  classical
  exact fun u v ↦ inferInstanceAs (Decidable ((mulCayley (prefixRevSet n)).Adj u v))

/-- Adjacency characterization of `SimpleGraph.pancakeGraph`: `u` and `v` are adjacent iff
`v = u * prefixRev n k` for some `2 ≤ k ≤ n`. -/
@[simp, grind =]
theorem pancakeGraph_adj {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    (pancakeGraph n).Adj u v ↔ ∃ k, 2 ≤ k ∧ k ≤ n ∧ v = u * prefixRev n k := by
  rw [pancakeGraph, mulCayley_adj, mem_prefixRevSet_iff, mem_prefixRevSet_iff]
  constructor
  · rintro ⟨huv, ⟨k, hk, hle, h⟩ | ⟨k, hk, hle, h⟩⟩
    · refine ⟨k, hk, hle, ?_⟩
      calc
        v = u * (u⁻¹ * v) := (mul_inv_cancel_left u v).symm
        _ = u * prefixRev n k := by rw [h]
    · refine ⟨k, hk, hle, ?_⟩
      calc
        v = u * (u⁻¹ * v) := (mul_inv_cancel_left u v).symm
        _ = u * (v⁻¹ * u)⁻¹ := by simp [mul_inv_rev]
        _ = u * prefixRev n k := by rw [h, prefixRev_inv]
  · rintro ⟨k, hk, hle, rfl⟩
    refine ⟨?_, Or.inl ⟨k, hk, hle, by simp⟩⟩
    intro heq
    have : prefixRev n k = 1 := by
      calc
        prefixRev n k = u⁻¹ * (u * prefixRev n k) := (inv_mul_cancel_left u _).symm
        _ = u⁻¹ * u := by rw [← heq]
        _ = 1 := inv_mul_cancel u
    exact prefixRev_ne_one hk hle this

/-- Left multiplication by `a` defines an automorphism of `pancakeGraph n`. -/
@[expose]
def pancakeGraphMulLeftIso (n : ℕ) (a : Equiv.Perm (Fin n)) :
    pancakeGraph n ≃g pancakeGraph n :=
  mulCayleyMulLeftIso (prefixRevSet n) a

/-- Definitional expansion of `SimpleGraph.pancakeGraphMulLeftIso`. -/
theorem pancakeGraphMulLeftIso_def (n : ℕ) (a : Equiv.Perm (Fin n)) :
    pancakeGraphMulLeftIso n a = mulCayleyMulLeftIso (prefixRevSet n) a := rfl

@[simp, grind =]
theorem pancakeGraphMulLeftIso_apply {n : ℕ} (a x : Equiv.Perm (Fin n)) :
    pancakeGraphMulLeftIso n a x = a * x := rfl

@[simp, grind =]
theorem pancakeGraphMulLeftIso_symm_apply {n : ℕ} (a x : Equiv.Perm (Fin n)) :
    (pancakeGraphMulLeftIso n a).symm x = a⁻¹ * x := rfl

/-- `pancakeGraph n` is vertex-transitive: for any two vertices `u, v` there is a graph
automorphism mapping `u` to `v`. -/
theorem pancakeGraph_vertexTransitive (n : ℕ) (u v : Equiv.Perm (Fin n)) :
    ∃ φ : pancakeGraph n ≃g pancakeGraph n, φ u = v :=
  ⟨pancakeGraphMulLeftIso n (v * u⁻¹), by simp⟩

/-- `pancakeGraph n` is `(n - 1)`-regular for every `n : ℕ`. -/
theorem isRegularOfDegree_pancakeGraph (n : ℕ) :
    (pancakeGraph n).IsRegularOfDegree (n - 1) := by
  classical
  have h := isRegularOfDegree_mulCayley_ncard (s := prefixRevSet n)
    (one_notMem_prefixRevSet n) (inv_prefixRevSet n)
  rw [ncard_prefixRevSet] at h
  intro x
  have hdeg := h x
  change (mulCayley (prefixRevSet n)).degree x = n - 1
  exact hdeg

/-- `pancakeGraph n` is connected for every `n : ℕ`. -/
theorem connected_pancakeGraph (n : ℕ) : (pancakeGraph n).Connected :=
  (connected_mulCayley_iff_closure_eq_top (prefixRevSet n)).mpr
    (closure_prefixRevSet_eq_top n)

/-- The extended diameter of `pancakeGraph n` is finite for every `n : ℕ`. -/
theorem ediam_pancakeGraph_ne_top (n : ℕ) : (pancakeGraph n).ediam ≠ ⊤ :=
  connected_iff_ediam_ne_top.mp (connected_pancakeGraph n)

/-- Canonical graph embedding of `pancakeGraph n` into `pancakeGraph (n + 1)` as the copy of
permutations sending `Fin.last n` to `c : Fin (n + 1)`
(left-translated by `Equiv.swap c (last)`). -/
@[expose]
def pancakeEmbed {n : ℕ} (c : Fin (n + 1)) : pancakeGraph n ↪g pancakeGraph (n + 1) where
  toFun σ := Equiv.swap c (Fin.last n) * embedLast σ
  inj' σ τ h := embedLast_injective (mul_left_cancel h)
  map_rel_iff' {σ τ} := by
    simp only [pancakeGraph_adj]
    constructor
    · rintro ⟨k, hk, hle, h⟩
      have hmul : embedLast τ = embedLast σ * prefixRev (n + 1) k := mul_left_cancel h
      by_cases hkn : k = n + 1
      · exfalso
        have hlast := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ (f (Fin.last n)).val) hmul
        rw [embedLast_apply_last, Fin.val_last, Equiv.Perm.mul_apply] at hlast
        have hpos : 0 < n := by omega
        have hzero : prefixRev (n + 1) k (Fin.last n) = (⟨0, hpos⟩ : Fin n).castSucc := by
          subst hkn
          ext
          rw [prefixRev_val_lt (by simp), min_self, Fin.val_last, Fin.val_castSucc, Fin.val_mk]
          omega
        rw [hzero, embedLast_apply_castSucc, Fin.val_castSucc] at hlast
        have hlt : (σ ⟨0, hpos⟩).val < n := (σ ⟨0, hpos⟩).isLt
        omega
      · refine ⟨k, hk, by omega, ?_⟩
        rw [← embedLast_prefixRev (by omega : k ≤ n), ← embedLastHom_apply, ← embedLastHom_apply,
          ← embedLastHom_apply, ← map_mul] at hmul
        exact embedLast_injective hmul
    · rintro ⟨k, hk, hle, rfl⟩
      refine ⟨k, hk, by omega, ?_⟩
      change Equiv.swap c (Fin.last n) * embedLast (σ * prefixRev n k) =
        Equiv.swap c (Fin.last n) * embedLast σ * prefixRev (n + 1) k
      rw [← embedLastHom_apply, map_mul, embedLastHom_apply, embedLastHom_apply,
        embedLast_prefixRev hle, mul_assoc]

/-- Definitional expansion of `SimpleGraph.pancakeEmbed`. -/
theorem pancakeEmbed_def {n : ℕ} (c : Fin (n + 1)) :
    pancakeEmbed c =
      { toFun := fun σ ↦ Equiv.swap c (Fin.last n) * embedLast σ
        inj' := (pancakeEmbed c).inj'
        map_rel_iff' := (pancakeEmbed c).map_rel_iff' } := rfl

@[simp, grind =]
theorem pancakeEmbed_apply {n : ℕ} (c : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    pancakeEmbed c σ = Equiv.swap c (Fin.last n) * embedLast σ := rfl

/-- Evaluating `pancakeEmbed c σ` at `Fin.last n` always gives `c`. -/
theorem pancakeEmbed_apply_last {n : ℕ} (c : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    pancakeEmbed c σ (Fin.last n) = c := by
  simp [Equiv.Perm.mul_apply]

/-- Every permutation `π : Equiv.Perm (Fin (n + 1))` lies in the range of
`pancakeEmbed (π (Fin.last n))`. -/
theorem exists_pancakeEmbed_eq {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ∃ σ : Equiv.Perm (Fin n), pancakeEmbed (π (Fin.last n)) σ = π := by
  let c := π (Fin.last n)
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap c (Fin.last n) * π
  have hlast : τ (Fin.last n) = Fin.last n := by
    simp [τ, Equiv.Perm.mul_apply, c]
  let σfun : Fin n → Fin n := fun i ↦
    ⟨(τ i.castSucc).val, Fin.val_lt_last fun heq ↦ by
      have h1 : τ i.castSucc = Fin.last n := Fin.ext (by rw [heq, Fin.val_last])
      have h2 := τ.injective (h1.trans hlast.symm)
      exact Fin.castSucc_ne_last i h2⟩
  have hbij : Function.Bijective σfun := by
    refine (Finite.injective_iff_bijective (f := σfun)).mp fun i j hij ↦ ?_
    have heq : τ i.castSucc = τ j.castSucc := by ext; simpa [σfun] using hij
    exact Fin.castSucc_injective _ (τ.injective heq)
  refine ⟨Equiv.ofBijective σfun hbij, ?_⟩
  have hτ : embedLast (Equiv.ofBijective σfun hbij) = τ := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [hlast]
    | cast j =>
      rw [embedLast_apply_castSucc]
      simp [σfun]
  rw [pancakeEmbed_apply, hτ]
  change Equiv.swap c (Fin.last n) * (Equiv.swap c (Fin.last n) * π) = π
  rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- The `n + 1` pairwise vertex-disjoint copies of `pancakeGraph n` inside
`pancakeGraph (n + 1)`. -/
@[expose]
def pancakeCopy {n : ℕ} (c : Fin (n + 1)) : Subgraph (pancakeGraph (n + 1)) :=
  Subgraph.map (pancakeEmbed c).toHom ⊤

/-- Definitional expansion of `SimpleGraph.pancakeCopy`. -/
theorem pancakeCopy_def {n : ℕ} (c : Fin (n + 1)) :
    pancakeCopy c = Subgraph.map (pancakeEmbed c).toHom ⊤ := rfl

/-- Vertex membership characterization for `SimpleGraph.pancakeCopy`. -/
@[simp, grind =]
theorem mem_verts_pancakeCopy_iff {n : ℕ} {c : Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} :
    π ∈ (pancakeCopy c).verts ↔ π (Fin.last n) = c := by
  rw [pancakeCopy_def, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    exact pancakeEmbed_apply_last c σ
  · intro h
    exact h ▸ exists_pancakeEmbed_eq π

/-- Adjacency characterization for `SimpleGraph.pancakeCopy` (showing each copy is induced). -/
@[grind =]
theorem pancakeCopy_adj_iff {n : ℕ} {c : Fin (n + 1)} {u v : Equiv.Perm (Fin (n + 1))} :
    (pancakeCopy c).Adj u v ↔
      u (Fin.last n) = c ∧ v (Fin.last n) = c ∧ (pancakeGraph (n + 1)).Adj u v := by
  rw [pancakeCopy_def, Subgraph.map_adj]
  dsimp only [Relation.Map]
  simp only [Subgraph.top_adj, RelEmbedding.coe_toRelHom]
  constructor
  · rintro ⟨σ, τ, hadj, rfl, rfl⟩
    exact ⟨pancakeEmbed_apply_last c σ, pancakeEmbed_apply_last c τ,
      (pancakeEmbed c).map_rel_iff.mpr hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    obtain ⟨σ, hσ⟩ := hu ▸ exists_pancakeEmbed_eq u
    obtain ⟨τ, hτ⟩ := hv ▸ exists_pancakeEmbed_eq v
    subst hσ hτ
    exact ⟨σ, τ, (pancakeEmbed c).map_rel_iff.mp hadj, rfl, rfl⟩

/-- Distinct copies `pancakeCopy c₁` and `pancakeCopy c₂` are vertex-disjoint. -/
theorem disjoint_pancakeCopy_verts {n : ℕ} {c₁ c₂ : Fin (n + 1)} (h : c₁ ≠ c₂) :
    Disjoint (pancakeCopy c₁).verts (pancakeCopy c₂).verts := by
  rw [Set.disjoint_left]
  intro π h1 h2
  rw [mem_verts_pancakeCopy_iff] at h1 h2
  exact h (h1.symm.trans h2)

/-- Every vertex of `pancakeGraph (n + 1)` belongs to `pancakeCopy (π (Fin.last n))`. -/
theorem exists_mem_verts_pancakeCopy {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ∃ c : Fin (n + 1), π ∈ (pancakeCopy c).verts :=
  ⟨π (Fin.last n), mem_verts_pancakeCopy_iff.mpr rfl⟩

/-- Each `pancakeCopy c` (as a simple graph on its vertex subtype) is isomorphic to
`pancakeGraph n`. -/
@[expose]
noncomputable def pancakeCopyCoeIso {n : ℕ} (c : Fin (n + 1)) :
    (pancakeCopy c).coe ≃g pancakeGraph n :=
  { toEquiv :=
      { toFun := fun ⟨π, hπ⟩ ↦
          Classical.choose (mem_verts_pancakeCopy_iff.mp hπ ▸ exists_pancakeEmbed_eq π)
        invFun := fun σ ↦
          ⟨pancakeEmbed c σ, mem_verts_pancakeCopy_iff.mpr (pancakeEmbed_apply_last c σ)⟩
        left_inv := fun ⟨π, hπ⟩ ↦ by
          ext1
          exact Classical.choose_spec
            (mem_verts_pancakeCopy_iff.mp hπ ▸ exists_pancakeEmbed_eq π)
        right_inv := fun σ ↦
          (pancakeEmbed c).injective
            (Classical.choose_spec (pancakeEmbed_apply_last c σ ▸
              exists_pancakeEmbed_eq (pancakeEmbed c σ))) }
    map_rel_iff' := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : u (Fin.last n) = c := mem_verts_pancakeCopy_iff.mp hu
      have hv' : v (Fin.last n) = c := mem_verts_pancakeCopy_iff.mp hv
      have hus : pancakeEmbed c
          (Classical.choose (hu' ▸ exists_pancakeEmbed_eq u)) = u :=
        Classical.choose_spec (hu' ▸ exists_pancakeEmbed_eq u)
      have hvs : pancakeEmbed c
          (Classical.choose (hv' ▸ exists_pancakeEmbed_eq v)) = v :=
        Classical.choose_spec (hv' ▸ exists_pancakeEmbed_eq v)
      change (pancakeGraph n).Adj
          (Classical.choose (hu' ▸ exists_pancakeEmbed_eq u))
          (Classical.choose (hv' ▸ exists_pancakeEmbed_eq v)) ↔ (pancakeCopy c).Adj u v
      rw [← (pancakeEmbed c).map_rel_iff, hus, hvs, pancakeCopy_adj_iff]
      simp [hu', hv'] }

/-- The inverse of `pancakeCopyCoeIso c` sends `σ` to `pancakeEmbed c σ`. -/
@[simp, grind =]
theorem pancakeCopyCoeIso_symm_apply {n : ℕ} (c : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    ((pancakeCopyCoeIso c).symm σ : Equiv.Perm (Fin (n + 1))) = pancakeEmbed c σ := rfl

/-- Applying `pancakeCopyCoeIso c` to the embedded vertex `pancakeEmbed c σ` yields `σ`. -/
theorem pancakeCopyCoeIso_apply_embed {n : ℕ} (c : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    pancakeCopyCoeIso c
        ⟨pancakeEmbed c σ, mem_verts_pancakeCopy_iff.mpr (pancakeEmbed_apply_last c σ)⟩ =
      σ :=
  (pancakeCopyCoeIso c).apply_symm_apply σ

/-- The value-deletion map `deleteLast` is 1-Lipschitz on edges between `pancakeGraph (n + 1)` and
`pancakeGraph n`. -/
theorem deleteLast_pancake_adj_or_eq {n : ℕ} {u v : Equiv.Perm (Fin (n + 1))}
    (h : (pancakeGraph (n + 1)).Adj u v) :
    deleteLast u = deleteLast v ∨ (pancakeGraph n).Adj (deleteLast u) (deleteLast v) := by
  rcases pancakeGraph_adj.mp h with ⟨k, hk, hle, rfl⟩
  by_cases hkn : k = n + 1
  · subst hkn
    by_cases hn2 : n < 2
    · left
      have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact Subsingleton.elim _ _
    · right
      rw [deleteLast_mul_prefixRev_last]
      exact pancakeGraph_adj.mpr ⟨n, by omega, le_rfl, rfl⟩
  · rcases deleteLast_mul_prefixRev_lt u hk (by omega) with heq | ⟨k', hk', hle', hmul⟩
    · exact Or.inl heq.symm
    · right
      rw [hmul]
      exact pancakeGraph_adj.mpr ⟨k', hk', hle', rfl⟩

/-- Deleting `Fin.last n` does not increase graph distance from `pancakeGraph (n + 1)` to
`pancakeGraph n`. -/
theorem dist_deleteLast_le {n : ℕ} (u v : Equiv.Perm (Fin (n + 1))) :
    (pancakeGraph n).dist (deleteLast u) (deleteLast v) ≤ (pancakeGraph (n + 1)).dist u v := by
  obtain ⟨p, hp⟩ := (connected_pancakeGraph (n + 1) u v).exists_walk_length_eq_dist
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    rcases deleteLast_pancake_adj_or_eq hadj with heq | hadj'
    · rw [heq]
      exact ih.trans (Nat.le_succ _)
    · calc
        (pancakeGraph n).dist (deleteLast u) (deleteLast v) ≤
            (pancakeGraph n).dist (deleteLast u) (deleteLast w) +
              (pancakeGraph n).dist (deleteLast w) (deleteLast v) :=
          (connected_pancakeGraph n).dist_triangle
        _ ≤ 1 + q.length := by
          have hd1 : (pancakeGraph n).dist (deleteLast u) (deleteLast w) = 1 :=
            dist_eq_one_iff_adj.mpr hadj'
          rw [hd1]
          exact Nat.add_le_add_left ih 1
        _ = (Walk.cons hadj q).length := by simp [Nat.add_comm]

/-- `diam (pancakeGraph n) ≤ diam (pancakeGraph (n + 1))` for all `n : ℕ`. -/
theorem diam_pancakeGraph_le_succ (n : ℕ) :
    (pancakeGraph n).diam ≤ (pancakeGraph (n + 1)).diam := by
  obtain ⟨x, y, hxy⟩ := (pancakeGraph n).exists_dist_eq_diam
  calc
    (pancakeGraph n).diam = (pancakeGraph n).dist x y := hxy.symm
    _ = (pancakeGraph n).dist (deleteLast (embedLast x)) (deleteLast (embedLast y)) := by simp
    _ ≤ (pancakeGraph (n + 1)).dist (embedLast x) (embedLast y) := dist_deleteLast_le _ _
    _ ≤ (pancakeGraph (n + 1)).diam :=
      dist_le_diam (ediam_pancakeGraph_ne_top (n + 1))

end PancakeGraph

end SimpleGraph

namespace SimpleGraph

open Equiv.Perm

section SmallPancake

private def c6OrderFinThree : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => prefixRev 3 2
  | 2 => prefixRev 3 2 * prefixRev 3 3
  | 3 => prefixRev 3 2 * prefixRev 3 3 * prefixRev 3 2
  | 4 => prefixRev 3 3 * prefixRev 3 2
  | 5 => prefixRev 3 3

private lemma c6OrderFinThree_adj (i : Fin 6) :
    (pancakeGraph 3).Adj (c6OrderFinThree i) (c6OrderFinThree (i + 1)) := by
  fin_cases i
  · exact pancakeGraph_adj.mpr ⟨2, le_rfl, by omega, by simp [c6OrderFinThree]⟩
  · exact pancakeGraph_adj.mpr ⟨3, by omega, le_rfl, by simp [c6OrderFinThree]⟩
  · exact pancakeGraph_adj.mpr ⟨2, le_rfl, by omega, by simp [c6OrderFinThree]⟩
  · refine pancakeGraph_adj.mpr ⟨3, by omega, le_rfl, ?_⟩
    ext x; fin_cases x <;> decide
  · exact pancakeGraph_adj.mpr ⟨2, le_rfl, by omega, by simp [c6OrderFinThree, mul_assoc]⟩
  · refine pancakeGraph_adj.mpr ⟨3, by omega, le_rfl, ?_⟩
    simp [c6OrderFinThree, prefixRev_sq]

private lemma c6OrderFinThree_injective : Function.Injective c6OrderFinThree := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0, σ 1, σ 2)) hij) (by decide)

private lemma c6OrderFinThree_bijective : Function.Bijective c6OrderFinThree :=
  (Fintype.bijective_iff_injective_and_card c6OrderFinThree).mpr
    ⟨c6OrderFinThree_injective, by decide⟩

private lemma pancakeGraph_three_iso_cycleGraph_six_aux (i j : Fin 6) :
    (cycleGraph 6).Adj i j ↔
      (pancakeGraph 3).Adj (c6OrderFinThree i) (c6OrderFinThree j) := by
  constructor
  · intro hij
    rw [cycleGraph_adj] at hij
    rcases hij with h | h
    · have hi : i = j + 1 := sub_eq_iff_eq_add'.mp h
      subst hi
      exact (c6OrderFinThree_adj j).symm
    · have hj : j = i + 1 := sub_eq_iff_eq_add'.mp h
      subst hj
      exact c6OrderFinThree_adj i
  · intro hij
    rcases pancakeGraph_adj.mp hij with ⟨k, hk, hle, h⟩
    have hcases : k = 2 ∨ k = 3 := by omega
    fin_cases i <;> fin_cases j <;> rcases hcases with rfl | rfl <;>
      first
      | decide
      | exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0, σ 1, σ 2)) h) (by decide)

/-- Nonempty isomorphism `pancakeGraph 3 ≃g cycleGraph 6`. -/
theorem pancakeGraph_three_iso_cycleGraph_six :
    Nonempty (pancakeGraph 3 ≃g cycleGraph 6) := by
  let e := Equiv.ofBijective c6OrderFinThree c6OrderFinThree_bijective
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  have hu : u = c6OrderFinThree (e.symm u) := (e.apply_symm_apply u).symm
  have hv : v = c6OrderFinThree (e.symm v) := (e.apply_symm_apply v).symm
  calc
    (cycleGraph 6).Adj (e.symm u) (e.symm v) ↔
        (pancakeGraph 3).Adj (c6OrderFinThree (e.symm u)) (c6OrderFinThree (e.symm v)) :=
      pancakeGraph_three_iso_cycleGraph_six_aux _ _
    _ ↔ (pancakeGraph 3).Adj u v := by rw [← hu, ← hv]

/-- Explicit isomorphism `pancakeGraph 3 ≃g cycleGraph 6`. -/
@[expose]
noncomputable def pancakeGraphThreeIsoCycleGraphSix : pancakeGraph 3 ≃g cycleGraph 6 :=
  Classical.choice pancakeGraph_three_iso_cycleGraph_six

private lemma exists_dist_eq_one_pancakeGraph_two :
    ∃ u : Equiv.Perm (Fin 2), (pancakeGraph 2).dist 1 u = 1 :=
  ⟨prefixRev 2 2, by
    rw [dist_eq_one_iff_adj]
    exact pancakeGraph_adj.mpr ⟨2, le_rfl, le_rfl, by simp⟩⟩

private lemma perm_fin_two_eq_prefixRev_two {x : Equiv.Perm (Fin 2)} (hx : x ≠ 1) :
    x = prefixRev 2 2 := by
  by_cases h0 : (x 0).val = 0
  · exfalso
    apply hx
    ext j
    have hj := (x 1).isLt
    have hne : (x 1).val ≠ (x 0).val := fun h ↦ by
      have := x.injective (Fin.ext h)
      exact absurd this (by decide)
    fin_cases j <;> simp <;> omega
  · have hx0 : (x 0).val = 1 := by have := (x 0).isLt; omega
    have hx1 : (x 1).val = 0 := by
      have := (x 1).isLt
      have hne : (x 1).val ≠ (x 0).val := fun h ↦ by
        have := x.injective (Fin.ext h)
        exact absurd this (by decide)
      omega
    ext i
    fin_cases i
    · change (x 0).val = (prefixRev 2 2 0).val; rw [hx0]; decide
    · change (x 1).val = (prefixRev 2 2 1).val; rw [hx1]; decide

/-- The diameter of `pancakeGraph 2` equals `1`. -/
theorem diam_pancakeGraph_two : (pancakeGraph 2).diam = 1 := by
  have hge : 1 ≤ (pancakeGraph 2).diam := by
    obtain ⟨u, hu⟩ := exists_dist_eq_one_pancakeGraph_two
    rw [← hu]
    exact dist_le_diam (ediam_pancakeGraph_ne_top 2)
  have hle : (pancakeGraph 2).diam ≤ 1 := by
    rw [← diam_top (α := Equiv.Perm (Fin 2))]
    have htop : pancakeGraph 2 = ⊤ := by
      ext u v
      simp only [top_adj]
      constructor
      · exact Adj.ne
      · intro huv
        rw [pancakeGraph_adj]
        refine ⟨2, le_rfl, le_rfl, ?_⟩
        have h : u⁻¹ * v ≠ 1 := fun h1 ↦ huv (by
          calc
            u = u * 1 := (mul_one u).symm
            _ = u * (u⁻¹ * v) := by rw [h1]
            _ = v := mul_inv_cancel_left u v)
        calc
          v = u * (u⁻¹ * v) := (mul_inv_cancel_left u v).symm
          _ = u * prefixRev 2 2 := by rw [perm_fin_two_eq_prefixRev_two h]
    rw [htop]
  omega

private lemma cycleGraph_six_walk_le_three (u v : Fin 6) :
    ∃ p : (cycleGraph 6).Walk u v, p.length ≤ 3 := by
  suffices h0 : ∀ w : Fin 6, ∃ p : (cycleGraph 6).Walk 0 w, p.length ≤ 3 by
    let φ : cycleGraph 6 ≃g cycleGraph 6 :=
      { toFun := (fun x ↦ x - u)
        invFun := (fun x ↦ x + u)
        left_inv := (sub_add_cancel · u)
        right_inv := (add_sub_cancel_right · u)
        map_rel_iff' := by
          intro a b
          simp [cycleGraph_adj, sub_sub_sub_cancel_right] }
    obtain ⟨p, hp⟩ := h0 (v - u)
    refine ⟨(p.map φ.symm.toHom).copy (by simp [φ]) (by simp [φ]), ?_⟩
    simpa using hp
  intro w
  have ha (x : Fin 6) : (cycleGraph 6).Adj x (x + 1) := by
    rw [cycleGraph_adj]; right; simp
  fin_cases w
  · exact ⟨Walk.nil, by simp⟩
  · exact ⟨Walk.cons (ha 0) Walk.nil, by simp⟩
  · exact ⟨Walk.cons (ha 0) (Walk.cons (ha 1) Walk.nil), by simp⟩
  · exact ⟨Walk.cons (ha 0) (Walk.cons (ha 1) (Walk.cons (ha 2) Walk.nil)), by simp⟩
  · exact ⟨Walk.cons (ha 5).symm (Walk.cons (ha 4).symm Walk.nil), by simp⟩
  · exact ⟨Walk.cons (ha 5).symm Walk.nil, by simp⟩

/-- The diameter of `pancakeGraph 3` equals `3`. -/
theorem diam_pancakeGraph_three : (pancakeGraph 3).diam = 3 := by
  let e := pancakeGraphThreeIsoCycleGraphSix
  have heq : (pancakeGraph 3).diam = (cycleGraph 6).diam := by
    rw [diam, diam]
    congr 1
    apply le_antisymm
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← e.edist_eq u v]
      exact edist_le_ediam
    · refine ediam_le_of_edist_le fun x y ↦ ?_
      rw [← e.symm.edist_eq x y]
      exact edist_le_ediam
  rw [heq]
  have hle : (cycleGraph 6).diam ≤ 3 := by
    have hne : (cycleGraph 6).ediam ≠ ⊤ :=
      connected_iff_ediam_ne_top.mp (connected_cycleGraph_add_one (n := 5))
    rw [← Nat.cast_le (α := ℕ∞), natCast_diam_eq_ediam_iff.mpr hne]
    refine ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨p, hp⟩ := cycleGraph_six_walk_le_three u v
    exact p.edist_le.trans (Nat.cast_le.mpr hp)
  have hge : 3 ≤ (cycleGraph 6).diam := by
    have hnadj03 : ¬(cycleGraph 6).Adj 0 3 := by decide
    have hnadj_mid : ∀ p : (cycleGraph 6).Walk 0 3, 3 ≤ p.length := by
      intro p
      by_contra hlt
      have hle2 : p.length ≤ 2 := by omega
      cases p with
      | @cons _ w _ h0w q =>
        cases q with
        | nil => exact hnadj03 h0w
        | @cons _ w2 _ hwq r =>
          cases r with
          | nil =>
            fin_cases w <;> revert h0w hwq <;> decide
          | cons _ _ => simp at hle2
    have hdist3 : 3 ≤ (cycleGraph 6).dist 0 3 := by
      obtain ⟨p, hp⟩ :=
        (connected_cycleGraph_add_one (n := 5) (0 : Fin 6) 3).exists_walk_length_eq_dist
      rw [← hp]
      exact hnadj_mid p
    exact hdist3.trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp (connected_cycleGraph_add_one (n := 5))))
  omega

end SmallPancake

end SimpleGraph
