module

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration, Pair-Degree Bounds, and Approximate Hilton–Milner for Schrijver Graphs

This module develops the enumerative combinatorics and intersecting-family bounds for linearly and
cyclically stable `k`-subsets on `Fin n` and relative to an arbitrary finite subset `X` of a
linear order:

1. **Linearly stable enumeration**: exact cardinality `(n + 1 - k).choose k` unconditionally for
   all `n, k : ℕ`, together with the standard `(n - k + 1).choose k` form whenever
   `k = 0 ∨ 2 * k ≤ n + 1` or `k ≤ n`.
2. **Cyclically stable enumeration and vertex count of `S(n, k)`**: exact cardinality
   `(n - k + 1).choose k - (n - k - 1).choose (k - 2)` for `2 ≤ k`, `2 * k ≤ n`, the identity
   `(n - k) * (cyclicallyStableFinsets n k).card = n * (n - k).choose k`, nonemptiness for all
   `2 * k ≤ n`, and the asymptotic comparison
   `(1 - 1 / (α - 1) ^ 2) * (n - k + 1).choose k ≤ (cyclicallyStableFinsets n k).card` for all
   real `α ≥ 2` and `α * k ≤ n`.
3. **Pair-degree bound**: every pair of distinct vertices `a ≠ b` lies in at most
   `(n - k - 2).choose (k - 2)` cyclically stable `k`-subsets (both on `Fin n` and relative to an
   arbitrary finite set `X` in a linear order).
4. **Approximate Hilton–Milner bound**: `Finset.IsNontrivialIntersecting` and the upper bound
   `ℱ.card ≤ k ^ 2 * (n - k - 2).choose (k - 2)` for every nontrivial intersecting family of
   cyclically stable `k`-subsets (on `Fin n` and on `X`).
5. **Binomial ratio estimates**: `80 / 81` density lower bound for `10 * k ≤ m` and the
   `(81 * m / 40)` binomial ratio bound for `2 ≤ k` and `10 * k ≤ m`, together with concrete
   non-vacuity and sharpness witnesses on `Fin 4`, `Fin 5`, `Fin 6`, and `Fin 8`.

## Main declarations

- **Linearly stable count**: `Finset.card_linearlyStableFinsets_eq_add_one_sub`,
  `Finset.card_linearlyStableFinsets_of_le`, `Finset.card_linearlyStableFinsets_of_two_mul_le`,
  `Finset.card_linearlyStableFinsets`.
- **Cyclically stable count**: `Finset.card_cyclicallyStableFinsets_zero`,
  `Finset.card_cyclicallyStableFinsets_one`, `Finset.card_cyclicallyStableFinsets`,
  `Fintype.card_cyclicallyStableFinsets`, `Finset.mul_choose_sub_two_eq`,
  `Finset.choose_sub_two_lt_choose`, `Finset.choose_sub_two_le_choose`,
  `Finset.cyclicallyStableFinsets_nonempty`, `Finset.nonempty_cyclicallyStableFinsets`,
  `Finset.mul_card_cyclicallyStableFinsets`, `Finset.card_cyclicallyStableFinsets_ge_of_mul_le`,
  `Finset.card_cyclicallyStableSubsets_ge_of_mul_le`.
- **Pair-degree bound**: `Finset.card_cyclicallyStableFinsets_containing_pair_le`,
  `Finset.card_cyclicallyStableFinsets_pair_subset_le`,
  `Finset.card_cyclicallyStableSubsets_containing_pair_le`,
  `Finset.card_cyclicallyStableSubsets_pair_subset_le`.
- **Approximate Hilton–Milner**: `Finset.IsNontrivialIntersecting`,
  `Finset.isNontrivialIntersecting_def`, `Finset.isNontrivialIntersecting_iff`,
  `Finset.IsNontrivialIntersecting.nonempty`,
  `Finset.card_le_mul_choose_of_nontrivial_intersecting_cyclicallyStable`,
  `Finset.IsNontrivialIntersecting.card_le_mul_choose_cyclicallyStable`,
  `Finset.card_le_mul_choose_of_nontrivial_intersecting_cyclicallyStableSubsets`,
  `Finset.IsNontrivialIntersecting.card_le_mul_choose_cyclicallyStableSubsets`.
- **Binomial ratio helpers**: `Finset.card_cyclicallyStableFinsets_ge_eighty_div_eighty_one`,
  `Finset.card_cyclicallyStableSubsets_ge_eighty_div_eighty_one`,
  `Finset.eighty_one_mul_div_forty_mul_choose_div_le`.

## References

* Ishay Haviv, *Fixed-Parameter Algorithms for the Kneser and Schrijver Problems*,
  arXiv:2204.09009 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Enumeration of Linearly Stable `k`-Subsets -/

section LinearlyStableCount

private lemma card_linearlyStableFinsets_zero (n : ℕ) :
    (linearlyStableFinsets n 0).card = 1 := by
  have h : linearlyStableFinsets n 0 = {∅} := by
    ext A
    simp only [mem_linearlyStableFinsets, card_eq_zero, mem_singleton]
    exact ⟨fun ⟨h0, _⟩ ↦ h0, fun h0 ↦ ⟨h0, h0 ▸ isLinearlyStable_empty n⟩⟩
  rw [h, card_singleton]

private lemma card_linearlyStableFinsets_zero_succ (k : ℕ) :
    (linearlyStableFinsets 0 (k + 1)).card = 0 := by
  have h : linearlyStableFinsets 0 (k + 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro A hA
    rw [mem_linearlyStableFinsets] at hA
    have hle : A.card ≤ 0 := by simpa using A.card_le_univ
    omega
  rw [h, card_empty]

private lemma card_linearlyStableFinsets_one_succ (k : ℕ) :
    (linearlyStableFinsets 1 (k + 1)).card = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    have h : linearlyStableFinsets 1 1 = {{0}} := by
      ext A
      simp only [mem_linearlyStableFinsets, card_eq_one, mem_singleton]
      constructor
      · rintro ⟨⟨a, rfl⟩, _⟩
        rw [Fin.eq_zero a]
      · rintro rfl
        exact ⟨⟨0, rfl⟩, isLinearlyStable_singleton 0⟩
    rw [h, card_singleton]
  · have h : linearlyStableFinsets 1 (k + 1) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_linearlyStableFinsets] at hA
      have hle : A.card ≤ 1 := by simpa using A.card_le_univ
      omega
    rw [h, card_empty]

private lemma card_linearlyStableFinsets_succ_succ_step (n k : ℕ) :
    (linearlyStableFinsets (n + 2) (k + 1)).card =
      (linearlyStableFinsets (n + 1) (k + 1)).card + (linearlyStableFinsets n k).card := by
  let last : Fin (n + 2) := Fin.last (n + 1)
  let S0 := (linearlyStableFinsets (n + 2) (k + 1)).filter (fun A ↦ last ∉ A)
  let S1 := (linearlyStableFinsets (n + 2) (k + 1)).filter (fun A ↦ last ∈ A)
  have hpart : S1.card + S0.card = (linearlyStableFinsets (n + 2) (k + 1)).card :=
    card_filter_add_card_filter_not _
  let emb0 : Finset (Fin (n + 1)) ↪ Finset (Fin (n + 2)) :=
    ⟨fun B ↦ B.map Fin.castSuccEmb, fun _ _ h ↦ map_injective _ h⟩
  have hemb0 (B : Finset (Fin (n + 1))) : emb0 B = B.map Fin.castSuccEmb := rfl
  have hS0 : S0 = (linearlyStableFinsets (n + 1) (k + 1)).map emb0 := by
    ext A
    simp only [S0, mem_filter, mem_linearlyStableFinsets, mem_map, hemb0]
    constructor
    · rintro ⟨⟨hcard, hlin⟩, hnot⟩
      have hlt : ∀ x ∈ A, x.val < n + 1 := by
        intro x hx
        have hne : x ≠ last := fun heq ↦ hnot (heq ▸ hx)
        have hval : x.val ≠ n + 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      let B : Finset (Fin (n + 1)) := A.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn
      have hBmap : B.map Fin.castSuccEmb = A := by
        ext y
        simp only [B, mem_map, mem_preimage, Fin.coe_castSuccEmb]
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
        exact ⟨⟨y.val, hlt y hy⟩, by simpa using hy, rfl⟩
      refine ⟨B, ⟨?_, ?_⟩, hBmap⟩
      · rw [← hcard, ← hBmap, card_map]
      · rw [isLinearlyStable_iff]
        intro i hi ⟨hi0, hi1⟩
        refine isLinearlyStable_iff.mp hlin i (by omega) ⟨?_, ?_⟩
        · rw [← hBmap]
          exact mem_map.mpr ⟨⟨i, by omega⟩, hi0, rfl⟩
        · rw [← hBmap]
          exact mem_map.mpr ⟨⟨i + 1, hi⟩, hi1, rfl⟩
    · rintro ⟨B, ⟨hcard, hlin⟩, rfl⟩
      refine ⟨⟨by rw [card_map, hcard], ?_⟩, ?_⟩
      · rw [isLinearlyStable_iff]
        intro i hi ⟨hi0, hi1⟩
        simp only [mem_map, Fin.coe_castSuccEmb, Fin.ext_iff, Fin.val_castSucc] at hi0 hi1
        obtain ⟨u, hu, huval⟩ := hi0
        obtain ⟨v, hv, hvval⟩ := hi1
        have hiu : i + 1 < n + 1 := by omega
        exact isLinearlyStable_iff.mp hlin i hiu
          ⟨(Fin.ext huval : u = ⟨i, by omega⟩) ▸ hu,
           (Fin.ext hvval : v = ⟨i + 1, hiu⟩) ▸ hv⟩
      · intro hlast
        obtain ⟨x, _, hx⟩ := mem_map.mp hlast
        have hx' : x.val = n + 1 := by simpa [last] using congrArg Fin.val hx
        omega
  let ι : Fin n ↪ Fin (n + 2) :=
    ⟨fun x ↦ ⟨x.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hι (x : Fin n) : ι x = ⟨x.val, by omega⟩ := rfl
  have hlast_not_mem (B : Finset (Fin n)) : last ∉ B.map ι := by
    intro hmem
    obtain ⟨x, _, hx⟩ := mem_map.mp hmem
    have hx' : x.val = n + 1 := by simpa [hι, last] using congrArg Fin.val hx
    omega
  let emb1 : Finset (Fin n) ↪ Finset (Fin (n + 2)) :=
    ⟨fun B ↦ insert last (B.map ι), fun B₁ B₂ h ↦ by
      have h' : (insert last (B₁.map ι)).erase last = (insert last (B₂.map ι)).erase last :=
        congrArg (fun s ↦ s.erase last) h
      rw [erase_insert (hlast_not_mem B₁), erase_insert (hlast_not_mem B₂)] at h'
      exact map_injective ι h'⟩
  have hemb1 (B : Finset (Fin n)) : emb1 B = insert last (B.map ι) := rfl
  have hS1 : S1 = (linearlyStableFinsets n k).map emb1 := by
    ext A
    simp only [S1, mem_filter, mem_linearlyStableFinsets, mem_map, hemb1]
    constructor
    · rintro ⟨⟨hcard, hlin⟩, hmem⟩
      have hn_not : (⟨n, by omega⟩ : Fin (n + 2)) ∉ A := fun hnA ↦
        isLinearlyStable_iff.mp hlin n (by omega) ⟨hnA, hmem⟩
      have hlt : ∀ x ∈ A.erase last, x.val < n := by
        intro x hx
        rw [mem_erase] at hx
        have hval1 : x.val ≠ n + 1 := fun hv ↦ hx.1 (Fin.ext hv)
        have hval2 : x.val ≠ n := fun hv ↦ hn_not ((Fin.ext hv : x = ⟨n, by omega⟩) ▸ hx.2)
        omega
      let B : Finset (Fin n) := (A.erase last).preimage ι ι.injective.injOn
      have hBmap : B.map ι = A.erase last := by
        ext y
        simp only [B, mem_map, mem_preimage]
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
        refine ⟨⟨y.val, hlt y hy⟩, ?_, Fin.ext (by simp [hι])⟩
        have hiy : ι ⟨y.val, hlt y hy⟩ = y := Fin.ext (by simp [hι])
        rwa [hiy]
      refine ⟨B, ⟨?_, ?_⟩, ?_⟩
      · have hcarde : (A.erase last).card = k := by
          rw [card_erase_of_mem hmem, hcard, Nat.add_sub_cancel]
        rw [← hcarde, ← hBmap, card_map]
      · rw [isLinearlyStable_iff]
        intro i hi ⟨hi0, hi1⟩
        refine isLinearlyStable_iff.mp hlin i (by omega) ⟨?_, ?_⟩
        · have hmem' : (⟨i, by omega⟩ : Fin (n + 2)) ∈ A.erase last := by
            rw [← hBmap]
            exact mem_map.mpr ⟨⟨i, by omega⟩, hi0, rfl⟩
          exact erase_subset _ _ hmem'
        · have hmem' : (⟨i + 1, by omega⟩ : Fin (n + 2)) ∈ A.erase last := by
            rw [← hBmap]
            exact mem_map.mpr ⟨⟨i + 1, hi⟩, hi1, rfl⟩
          exact erase_subset _ _ hmem'
      · rw [hBmap, insert_erase hmem]
    · rintro ⟨B, ⟨hcard, hlin⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, mem_insert_self _ _⟩
      · rw [card_insert_of_notMem (hlast_not_mem B), card_map, hcard]
      · rw [isLinearlyStable_iff]
        intro i hi ⟨hi0, hi1⟩
        simp only [mem_insert, mem_map] at hi0 hi1
        rcases hi0 with h0l | ⟨u, hu, huval⟩
        · have : i = n + 1 := by simpa [last] using congrArg Fin.val h0l
          omega
        rcases hi1 with h1l | ⟨v, hv, hvval⟩
        · have : i + 1 = n + 1 := by simpa [last] using congrArg Fin.val h1l
          have huval' : u.val = i := by simpa [hι] using congrArg Fin.val huval
          have := u.isLt
          omega
        · have hiu' : u.val = i := by simpa [hι] using congrArg Fin.val huval
          have hiv' : v.val = i + 1 := by simpa [hι] using congrArg Fin.val hvval
          have hiu : i + 1 < n := by have := v.isLt; omega
          exact isLinearlyStable_iff.mp hlin i hiu
            ⟨(Fin.ext hiu' : u = ⟨i, by omega⟩) ▸ hu,
             (Fin.ext hiv' : v = ⟨i + 1, hiu⟩) ▸ hv⟩
  rw [← hpart, hS0, hS1, card_map, card_map, add_comm]

/-- Unconditional formula for the number of linearly stable `k`-subsets of `Fin n`:
`(linearlyStableFinsets n k).card = (n + 1 - k).choose k` for all `n, k : ℕ`. -/
theorem card_linearlyStableFinsets_eq_add_one_sub (n k : ℕ) :
    (linearlyStableFinsets n k).card = (n + 1 - k).choose k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases k with
    | zero => simp [card_linearlyStableFinsets_zero]
    | succ k =>
      rcases n with _ | _ | n
      · simp [card_linearlyStableFinsets_zero_succ]
      · rw [card_linearlyStableFinsets_one_succ]
        cases k with
        | zero => simp
        | succ k => simp
      · rw [card_linearlyStableFinsets_succ_succ_step,
          ih (n + 1) (by omega) (k + 1), ih n (by omega) k]
        by_cases hk : k ≤ n + 1
        · have h1 : n + 2 + 1 - (k + 1) = (n + 1 - k) + 1 := by omega
          have h2 : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
          rw [h1, h2, Nat.choose_succ_succ' (n + 1 - k) k, add_comm]
        · have h1 : n + 2 + 1 - (k + 1) < k + 1 := by omega
          have h2 : n + 1 + 1 - (k + 1) < k + 1 := by omega
          have h3 : n + 1 - k < k := by omega
          rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
            Nat.choose_eq_zero_of_lt h3]

/-- When `k ≤ n`, the number of linearly stable `k`-subsets of `Fin n` is `(n - k + 1).choose k`. -/
theorem card_linearlyStableFinsets_of_le {n k : ℕ} (h : k ≤ n) :
    (linearlyStableFinsets n k).card = (n - k + 1).choose k := by
  rw [card_linearlyStableFinsets_eq_add_one_sub, show n + 1 - k = n - k + 1 by omega]

/-- Whenever `k = 0` or `2 * k ≤ n + 1`, the number of linearly stable `k`-subsets of `Fin n` is
`(n - k + 1).choose k`. -/
theorem card_linearlyStableFinsets {n k : ℕ} (h : k = 0 ∨ 2 * k ≤ n + 1) :
    (linearlyStableFinsets n k).card = (n - k + 1).choose k := by
  rcases h with rfl | hn
  · simp [card_linearlyStableFinsets_zero]
  · by_cases hk0 : k = 0
    · subst hk0; simp [card_linearlyStableFinsets_zero]
    · exact card_linearlyStableFinsets_of_le (by omega)

/-- For `1 ≤ k` and `2 * k ≤ n`, the number of linearly stable `k`-subsets of `Fin n` is
`(n - k + 1).choose k`. -/
theorem card_linearlyStableFinsets_of_two_mul_le {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (linearlyStableFinsets n k).card = (n - k + 1).choose k :=
  card_linearlyStableFinsets_of_le (by omega)

end LinearlyStableCount

/-! ### 2. Enumeration of Cyclically Stable `k`-Subsets and Asymptotic Comparison -/

section CyclicallyStableCount

/-- There is a unique cyclically stable `0`-subset of `Fin n`, namely `∅`. -/
theorem card_cyclicallyStableFinsets_zero (n : ℕ) :
    (cyclicallyStableFinsets n 0).card = 1 := by
  rw [cyclicallyStableFinsets_zero, card_singleton]

/-- Every singleton `{i}` in `Fin n` is cyclically stable, so there are `n` cyclically stable
`1`-subsets of `Fin n`. -/
theorem card_cyclicallyStableFinsets_one (n : ℕ) :
    (cyclicallyStableFinsets n 1).card = n := by
  let emb : Fin n ↪ Finset (Fin n) := ⟨fun i ↦ {i}, singleton_injective⟩
  have h : cyclicallyStableFinsets n 1 = Finset.univ.map emb := by
    ext A
    simp only [mem_cyclicallyStableFinsets, card_eq_one, mem_map, mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨a, rfl⟩, _⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a, rfl⟩, isCyclicallyStable_singleton a⟩
  rw [h, card_map, card_fin]

/-- For `2 ≤ k` and `2 * k ≤ n`, the number of cyclically stable `k`-subsets of `Fin n` equals
`(n - k + 1).choose k - (n - k - 1).choose (k - 2)`. -/
theorem card_cyclicallyStableFinsets {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (cyclicallyStableFinsets n k).card = (n - k + 1).choose k - (n - k - 1).choose (k - 2) := by
  have hn4 : 4 ≤ n := by omega
  let z0 : Fin n := ⟨0, by omega⟩
  let zlast : Fin n := ⟨n - 1, by omega⟩
  have hcyc : cyclicallyStableFinsets n k =
      (linearlyStableFinsets n k).filter (fun A ↦ ¬ (z0 ∈ A ∧ zlast ∈ A)) := by
    ext A
    simp only [mem_cyclicallyStableFinsets, mem_filter, mem_linearlyStableFinsets]
    rw [isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega) A]
    tauto
  let ℬ := (linearlyStableFinsets n k).filter (fun A ↦ z0 ∈ A ∧ zlast ∈ A)
  have hpart : ℬ.card + (cyclicallyStableFinsets n k).card =
      (linearlyStableFinsets n k).card := by
    rw [hcyc]
    exact card_filter_add_card_filter_not _
  let ι : Fin (n - 4) ↪ Fin n :=
    ⟨fun x ↦ ⟨x.val + 2, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hι (x : Fin (n - 4)) : ι x = ⟨x.val + 2, by omega⟩ := rfl
  have h0_not (B : Finset (Fin (n - 4))) : z0 ∉ B.map ι := by
    intro hmem
    obtain ⟨x, _, hx⟩ := mem_map.mp hmem
    have : x.val + 2 = 0 := by simpa [hι, z0] using congrArg Fin.val hx
    omega
  have hlast_not (B : Finset (Fin (n - 4))) : zlast ∉ B.map ι := by
    intro hmem
    obtain ⟨x, _, hx⟩ := mem_map.mp hmem
    have : x.val + 2 = n - 1 := by simpa [hι, zlast] using congrArg Fin.val hx
    have := x.isLt
    omega
  have h0_ne_last : z0 ≠ zlast := by
    simp only [ne_eq, Fin.ext_iff, z0, zlast]
    omega
  let emb : Finset (Fin (n - 4)) ↪ Finset (Fin n) :=
    ⟨fun B ↦ insert z0 (insert zlast (B.map ι)), fun B₁ B₂ h ↦ by
      have h1 : (insert z0 (insert zlast (B₁.map ι))).erase z0 =
          (insert z0 (insert zlast (B₂.map ι))).erase z0 :=
        congrArg (fun s ↦ s.erase z0) h
      rw [erase_insert (by simp [h0_ne_last, h0_not B₁]),
        erase_insert (by simp [h0_ne_last, h0_not B₂])] at h1
      have h2 := congrArg (fun s ↦ s.erase zlast) h1
      rw [erase_insert (hlast_not B₁), erase_insert (hlast_not B₂)] at h2
      exact map_injective ι h2⟩
  have hemb (B : Finset (Fin (n - 4))) : emb B = insert z0 (insert zlast (B.map ι)) := rfl
  have hℬ : ℬ = (linearlyStableFinsets (n - 4) (k - 2)).map emb := by
    ext A
    simp only [ℬ, mem_filter, mem_linearlyStableFinsets, mem_map, hemb]
    constructor
    · rintro ⟨⟨hcard, hlin⟩, h0, hlast⟩
      have h1_not : (⟨1, by omega⟩ : Fin n) ∉ A := fun h1A ↦
        isLinearlyStable_iff.mp hlin 0 (by omega) ⟨h0, h1A⟩
      have hlast_eq : (⟨n - 2 + 1, by omega⟩ : Fin n) = zlast :=
        Fin.ext (by simp [zlast]; omega)
      have hn2_not : (⟨n - 2, by omega⟩ : Fin n) ∉ A := fun hn2A ↦
        isLinearlyStable_iff.mp hlin (n - 2) (by omega) ⟨hn2A, hlast_eq ▸ hlast⟩
      let A' := (A.erase z0).erase zlast
      have hA'mem : ∀ x ∈ A', 2 ≤ x.val ∧ x.val + 2 < n := by
        intro x hx
        rw [mem_erase, mem_erase] at hx
        have hx0 : x.val ≠ 0 := fun hv ↦ hx.2.1 (Fin.ext hv)
        have hxlast : x.val ≠ n - 1 := fun hv ↦ hx.1 (Fin.ext hv)
        have hx1 : x.val ≠ 1 := fun hv ↦ h1_not ((Fin.ext hv : x = ⟨1, by omega⟩) ▸ hx.2.2)
        have hxn2 : x.val ≠ n - 2 := fun hv ↦
          hn2_not ((Fin.ext hv : x = ⟨n - 2, by omega⟩) ▸ hx.2.2)
        omega
      let B : Finset (Fin (n - 4)) := A'.preimage ι ι.injective.injOn
      have hBmap : B.map ι = A' := by
        ext y
        simp only [B, mem_map, mem_preimage]
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
        obtain ⟨hy2, hyn⟩ := hA'mem y hy
        refine ⟨⟨y.val - 2, by omega⟩, ?_, Fin.ext (by simp [hι]; omega)⟩
        have hiy : ι ⟨y.val - 2, by omega⟩ = y := Fin.ext (by simp [hι]; omega)
        rwa [hiy]
      refine ⟨B, ⟨?_, ?_⟩, ?_⟩
      · have hcard1 : (A.erase z0).card = k - 1 := by
          rw [card_erase_of_mem h0, hcard]
        have hlast' : zlast ∈ A.erase z0 := mem_erase.mpr ⟨h0_ne_last.symm, hlast⟩
        have hcard2 : A'.card = k - 2 := by
          rw [card_erase_of_mem hlast', hcard1]
          omega
        rw [← hcard2, ← hBmap, card_map]
      · rw [isLinearlyStable_iff]
        intro i hi ⟨hi0, hi1⟩
        refine isLinearlyStable_iff.mp hlin (i + 2) (by omega) ⟨?_, ?_⟩
        · have hmem : (⟨i + 2, by omega⟩ : Fin n) ∈ A' := by
            rw [← hBmap]
            exact mem_map.mpr ⟨⟨i, by omega⟩, hi0, rfl⟩
          exact erase_subset _ _ (erase_subset _ _ hmem)
        · have hi21 : (⟨i + 2 + 1, by omega⟩ : Fin n) = ι ⟨i + 1, hi⟩ :=
            Fin.ext (by simp [hι, add_assoc])
          have hmem : (⟨i + 2 + 1, by omega⟩ : Fin n) ∈ A' := by
            rw [← hBmap, hi21]
            exact mem_map.mpr ⟨⟨i + 1, hi⟩, hi1, rfl⟩
          exact erase_subset _ _ (erase_subset _ _ hmem)
      · rw [hBmap, insert_erase (mem_erase.mpr ⟨h0_ne_last.symm, hlast⟩), insert_erase h0]
    · rintro ⟨B, ⟨hcard, hlin⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      · rw [card_insert_of_notMem (by simp [h0_ne_last, h0_not B]),
          card_insert_of_notMem (hlast_not B), card_map, hcard]
        omega
      · rw [isLinearlyStable_iff]
        intro i hi ⟨hi0, hi1⟩
        simp only [mem_insert, mem_map] at hi0 hi1
        rcases hi0 with hi0 | hi0 | ⟨u, hu, huval⟩
        · have : i = 0 := by simpa [z0] using congrArg Fin.val hi0
          rcases hi1 with hi1 | hi1 | ⟨v, hv, hvval⟩
          · have : i + 1 = 0 := by simpa [z0] using congrArg Fin.val hi1
            omega
          · have : i + 1 = n - 1 := by simpa [zlast] using congrArg Fin.val hi1
            omega
          · have : v.val + 2 = i + 1 := by simpa [hι] using congrArg Fin.val hvval
            omega
        · have : i = n - 1 := by simpa [zlast] using congrArg Fin.val hi0
          omega
        · have hiu' : u.val + 2 = i := by simpa [hι] using congrArg Fin.val huval
          rcases hi1 with hi1 | hi1 | ⟨v, hv, hvval⟩
          · have : i + 1 = 0 := by simpa [z0] using congrArg Fin.val hi1
            omega
          · have : i + 1 = n - 1 := by simpa [zlast] using congrArg Fin.val hi1
            have := u.isLt
            omega
          · have hiv' : v.val + 2 = i + 1 := by simpa [hι] using congrArg Fin.val hvval
            have := v.isLt
            have hiu : u.val + 1 < n - 4 := by omega
            have huv : u.val + 1 = v.val := by omega
            refine isLinearlyStable_iff.mp hlin u.val hiu ⟨?_, ?_⟩
            · simpa [Fin.eta] using hu
            · exact (Fin.ext huv : (⟨u.val + 1, hiu⟩ : Fin (n - 4)) = v) ▸ hv
  have hℬcard : ℬ.card = (n - k - 1).choose (k - 2) := by
    rw [hℬ, card_map, card_linearlyStableFinsets_eq_add_one_sub]
    have hsub : n - 4 + 1 - (k - 2) = n - k - 1 := by omega
    rw [hsub]
  have hlincard : (linearlyStableFinsets n k).card = (n - k + 1).choose k :=
    card_linearlyStableFinsets_of_le (by omega)
  omega

/-- Vertex count of the Schrijver graph `S(n, k)` as
`Fintype.card (cyclicallyStableFinsets n k)`. -/
theorem _root_.Fintype.card_cyclicallyStableFinsets {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    Fintype.card (cyclicallyStableFinsets n k) =
      (n - k + 1).choose k - (n - k - 1).choose (k - 2) := by
  simp only [Fintype.card_coe]
  exact Finset.card_cyclicallyStableFinsets hk hn

/-- Key binomial identity linking `(n - k - 1).choose (k - 2)` and `(n - k + 1).choose k`:
`(n - k + 1) * (n - k) * (n - k - 1).choose (k - 2) = k * (k - 1) * (n - k + 1).choose k`. -/
theorem mul_choose_sub_two_eq {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (n - k + 1) * (n - k) * (n - k - 1).choose (k - 2) =
      k * (k - 1) * (n - k + 1).choose k := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [Nat.sub_self, Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega : 1 < k)]
    simp
  · have h1 : (n - k) * (n - k - 1).choose (k - 2) = (k - 1) * (n - k).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n - k - 1) (k - 2)
      have ha : n - k - 1 + 1 = n - k := by omega
      have hb : k - 2 + 1 = k - 1 := by omega
      rw [ha, hb] at this
      linarith
    have h2 : (n - k + 1) * (n - k).choose (k - 1) = k * (n - k + 1).choose k := by
      have := Nat.add_one_mul_choose_eq (n - k) (k - 1)
      have hb : k - 1 + 1 = k := by omega
      rw [hb] at this
      linarith
    calc
      (n - k + 1) * (n - k) * (n - k - 1).choose (k - 2)
          = (n - k + 1) * ((n - k) * (n - k - 1).choose (k - 2)) := by ring
      _ = (n - k + 1) * ((k - 1) * (n - k).choose (k - 1)) := by rw [h1]
      _ = (k - 1) * ((n - k + 1) * (n - k).choose (k - 1)) := by ring
      _ = (k - 1) * (k * (n - k + 1).choose k) := by rw [h2]
      _ = k * (k - 1) * (n - k + 1).choose k := by ring

/-- When `2 ≤ k` and `2 * k ≤ n`, `(n - k - 1).choose (k - 2) < (n - k + 1).choose k`. -/
theorem choose_sub_two_lt_choose {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (n - k - 1).choose (k - 2) < (n - k + 1).choose k := by
  have hid := mul_choose_sub_two_eq hk (by omega : k ≤ n)
  have hpos : 0 < (n - k + 1).choose k := Nat.choose_pos (by omega)
  have hlt1 : k * (k - 1) < (n - k + 1) * (n - k) := by
    calc
      k * (k - 1) ≤ (n - k) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      _ < (n - k) * (n - k + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = (n - k + 1) * (n - k) := mul_comm _ _
  have hlt2 : (n - k + 1) * (n - k) * (n - k - 1).choose (k - 2) <
      (n - k + 1) * (n - k) * (n - k + 1).choose k := by
    rw [hid]
    exact Nat.mul_lt_mul_of_pos_right hlt1 hpos
  exact Nat.lt_of_mul_lt_mul_left hlt2

/-- Whenever `k ≤ 1` or `k + 3 ≤ n` (in particular whenever `k ≤ 1` or `2 * k ≤ n`),
`(n - k - 1).choose (k - 2) ≤ (n - k + 1).choose k`. -/
theorem choose_sub_two_le_choose {n k : ℕ} (h : k ≤ 1 ∨ k + 3 ≤ n) :
    (n - k - 1).choose (k - 2) ≤ (n - k + 1).choose k := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have hn3 : k + 3 ≤ n := by omega
    change (n - (k + 2) - 1).choose k ≤ (n - (k + 2) + 1).choose (k + 2)
    have hsub1 : n - (k + 2) + 1 = ((n - k - 3) + 1) + 1 := by omega
    have hsub2 : n - (k + 2) - 1 = n - k - 3 := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ', Nat.choose_succ_succ']
    omega

/-- For all `n, k : ℕ` with `2 * k ≤ n`, there exists at least one cyclically stable `k`-subset of
`Fin n`. -/
theorem cyclicallyStableFinsets_nonempty {n k : ℕ} (hn : 2 * k ≤ n) :
    (cyclicallyStableFinsets n k).Nonempty := by
  rw [← Finset.card_pos]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have : k = 0 := by omega
    subst this
    rw [card_cyclicallyStableFinsets_zero]
    omega
  · rw [card_cyclicallyStableFinsets_one]
    omega
  · rw [card_cyclicallyStableFinsets hk2 hn]
    have hlt := choose_sub_two_lt_choose hk2 hn
    omega

/-- The vertex type `↥(cyclicallyStableFinsets n k)` of `SimpleGraph.schrijverGraph n k` is
nonempty whenever `2 * k ≤ n`. -/
theorem nonempty_cyclicallyStableFinsets {n k : ℕ} (hn : 2 * k ≤ n) :
    Nonempty (cyclicallyStableFinsets n k) :=
  (cyclicallyStableFinsets_nonempty hn).coe_sort

/-- Equivalent cardinality identity `(n - k) * (cyclicallyStableFinsets n k).card =
n * (n - k).choose k` valid for all `2 * k ≤ n`. -/
theorem mul_card_cyclicallyStableFinsets {n k : ℕ} (hn : 2 * k ≤ n) :
    (n - k) * (cyclicallyStableFinsets n k).card = n * (n - k).choose k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have : k = 0 := by omega
    subst this
    simp
  · rw [card_cyclicallyStableFinsets_one, Nat.choose_one_right, mul_comm]
  · rw [card_cyclicallyStableFinsets hk2 hn]
    have hle : (n - k - 1).choose (k - 2) ≤ (n - k + 1).choose k :=
      (choose_sub_two_lt_choose hk2 hn).le
    rw [Nat.mul_sub_left_distrib]
    have h1 : (n - k) * (n - k - 1).choose (k - 2) = (k - 1) * (n - k).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n - k - 1) (k - 2)
      have ha : n - k - 1 + 1 = n - k := by omega
      have hb : k - 2 + 1 = k - 1 := by omega
      rw [ha, hb] at this
      linarith
    have h2 : (n - k + 1).choose k = (n - k).choose (k - 1) + (n - k).choose k := by
      have := Nat.choose_succ_succ' (n - k) (k - 1)
      have hb : k - 1 + 1 = k := by omega
      rwa [hb] at this
    have h3 : (n - 2 * k + 1) * (n - k).choose (k - 1) = k * (n - k).choose k := by
      have := Nat.choose_succ_right_eq (n - k) (k - 1)
      have hb : k - 1 + 1 = k := by omega
      have hc : n - k - (k - 1) = n - 2 * k + 1 := by omega
      rw [hb, hc] at this
      linarith
    have h4 : (n - k) * (n - k + 1).choose k - (n - k) * (n - k - 1).choose (k - 2) =
        (n - k) * (n - k).choose k + (n - 2 * k + 1) * (n - k).choose (k - 1) := by
      rw [h1, h2, Nat.mul_add]
      have hsub : (n - k) * (n - k).choose (k - 1) - (k - 1) * (n - k).choose (k - 1) =
          (n - 2 * k + 1) * (n - k).choose (k - 1) := by
        rw [← Nat.sub_mul]
        congr 1
        omega
      have hle' : (k - 1) * (n - k).choose (k - 1) ≤ (n - k) * (n - k).choose (k - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rw [h4, h3, ← Nat.add_mul]
    congr 1
    omega

/-- Asymptotic comparison: for every real `α ≥ 2` and all `n, k : ℕ` with `α * k ≤ n`,
`(1 - 1 / (α - 1) ^ 2) * (n - k + 1).choose k ≤ (cyclicallyStableFinsets n k).card`. -/
theorem card_cyclicallyStableFinsets_ge_of_mul_le {n k : ℕ} {α : ℝ} (hα : 2 ≤ α)
    (hn : α * (k : ℝ) ≤ (n : ℝ)) :
    ((1 : ℝ) - 1 / (α - 1) ^ 2) * ((n - k + 1).choose k : ℝ) ≤
      ((cyclicallyStableFinsets n k).card : ℝ) := by
  have hα1 : (0 : ℝ) < α - 1 := by linarith
  have hsq_pos : (0 : ℝ) < (α - 1) ^ 2 := sq_pos_of_pos hα1
  have hfactor : (1 : ℝ) - 1 / (α - 1) ^ 2 ≤ 1 := by
    have hnonneg : (0 : ℝ) ≤ 1 / (α - 1) ^ 2 := by positivity
    linarith
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have : k = 0 := by omega
    subst this
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      card_cyclicallyStableFinsets_zero]
    exact hfactor
  · have hn2 : 2 ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by
        calc
          (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
          _ ≤ α * ((1 : ℕ) : ℝ) := by norm_num; exact hα
          _ ≤ (n : ℝ) := hn
      exact_mod_cast this
    simp only [Nat.cast_one, mul_one] at hn
    rw [card_cyclicallyStableFinsets_one, show n - 1 + 1 = n by omega, Nat.choose_one_right]
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) hfactor
  · have hn_two_mul : 2 * k ≤ n := by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hreal : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast hreal
    rw [card_cyclicallyStableFinsets hk2 hn_two_mul]
    have hlt := choose_sub_two_lt_choose hk2 hn_two_mul
    rw [Nat.cast_sub hlt.le]
    have hid_nat := mul_choose_sub_two_eq hk2 (by omega : k ≤ n)
    have hid : ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
        ((n - k - 1).choose (k - 2) : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * ((n - k + 1).choose k : ℝ) := by
      have hid_r := congrArg (Nat.cast (R := ℝ)) hid_nat
      push_cast at hid_r ⊢
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hid_r
      linarith
    have hnk_ge : (α - 1) * (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
      linarith
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hnk1_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
    have hprod_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) :=
      mul_pos hnk1_pos hnk_pos
    have hprod_ge : (α - 1) ^ 2 * (k : ℝ) ^ 2 ≤ ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
      have h1 : (α - 1) ^ 2 * (k : ℝ) ^ 2 = ((α - 1) * (k : ℝ)) ^ 2 := by ring
      have h2 : ((α - 1) * (k : ℝ)) ^ 2 ≤ ((n - k : ℕ) : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hα1.le (Nat.cast_nonneg k)]
      have h3 : ((n - k : ℕ) : ℝ) ^ 2 ≤ ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        have : ((n - k : ℕ) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      linarith
    have hk_le : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hchoose_nonneg : (0 : ℝ) ≤ ((n - k + 1).choose k : ℝ) := Nat.cast_nonneg _
    have hmul_le : ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
        (((n - k - 1).choose (k - 2) : ℝ) * (α - 1) ^ 2) ≤
        ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k + 1).choose k : ℝ) := by
      calc
        ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
            (((n - k - 1).choose (k - 2) : ℝ) * (α - 1) ^ 2)
            = (((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
                ((n - k - 1).choose (k - 2) : ℝ)) * (α - 1) ^ 2 := by ring
        _ = (k : ℝ) * ((k : ℝ) - 1) * (α - 1) ^ 2 * ((n - k + 1).choose k : ℝ) := by
              rw [hid]; ring
        _ ≤ (k : ℝ) ^ 2 * (α - 1) ^ 2 * ((n - k + 1).choose k : ℝ) := by
              gcongr
        _ = ((α - 1) ^ 2 * (k : ℝ) ^ 2) * ((n - k + 1).choose k : ℝ) := by ring
        _ ≤ ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k + 1).choose k : ℝ) := by
              gcongr
    have hsub_le : ((n - k - 1).choose (k - 2) : ℝ) * (α - 1) ^ 2 ≤
        ((n - k + 1).choose k : ℝ) := le_of_mul_le_mul_left hmul_le hprod_pos
    have hdiv_le : ((n - k - 1).choose (k - 2) : ℝ) ≤
        (1 / (α - 1) ^ 2) * ((n - k + 1).choose k : ℝ) := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hsq_pos).mpr hsub_le
    linarith

/-- Subset-relative asymptotic comparison: for `X : Finset β` (`[LinearOrder β]`), real `α ≥ 2`,
and `α * k ≤ X.card`,
`(1 - 1 / (α - 1) ^ 2) * (X.card - k + 1).choose k ≤ (cyclicallyStableSubsets X k).card`. -/
theorem card_cyclicallyStableSubsets_ge_of_mul_le {β : Type*} [LinearOrder β]
    {X : Finset β} {k : ℕ} {α : ℝ} (hα : 2 ≤ α) (hX : α * (k : ℝ) ≤ (X.card : ℝ)) :
    ((1 : ℝ) - 1 / (α - 1) ^ 2) * ((X.card - k + 1).choose k : ℝ) ≤
      ((cyclicallyStableSubsets X k).card : ℝ) := by
  rw [card_cyclicallyStableSubsets]
  exact card_cyclicallyStableFinsets_ge_of_mul_le hα hX

end CyclicallyStableCount

/-! ### 3. Pair-Degree Bound for Cyclically Stable `k`-Subsets -/

section PairDegreeBound

private lemma isCyclicallyStable_map_sub {n : ℕ} [NeZero n] (a : Fin n) (F : Finset (Fin n)) :
    (F.map ⟨fun x ↦ x - a, fun _ _ h ↦ sub_left_inj.mp h⟩).IsCyclicallyStable ↔
      F.IsCyclicallyStable := by
  let σ : Fin n ↪ Fin n := ⟨fun x ↦ x - a, fun _ _ h ↦ sub_left_inj.mp h⟩
  constructor
  · intro hF u hu v hv huv hadj
    refine hF (mem_map.mpr ⟨u, hu, rfl⟩) (mem_map.mpr ⟨v, hv, rfl⟩)
      (fun heq ↦ huv (σ.injective heq)) ?_
    rw [SimpleGraph.cycleGraph_adj'] at hadj ⊢
    change ((u - a) - (v - a)).val = 1 ∨ ((v - a) - (u - a)).val = 1
    simpa [sub_sub_sub_cancel_right] using hadj
  · intro hF u' hu' v' hv' huv' hadj'
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hu'
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hv'
    refine hF hu hv (fun heq ↦ huv' (congrArg σ heq)) ?_
    rw [SimpleGraph.cycleGraph_adj'] at hadj' ⊢
    change ((u - a) - (v - a)).val = 1 ∨ ((v - a) - (u - a)).val = 1 at hadj'
    simpa [sub_sub_sub_cancel_right] using hadj'

private lemma card_cyclicallyStableFinsets_containing_zero_pair_le_of_three_le
    {n k : ℕ} [NeZero n] (hk3 : 3 ≤ k) (hn : 2 * k ≤ n) {b : Fin n}
    (hb : b ≠ 0) (hb2 : 2 ≤ b.val ∧ b.val ≤ n - 2) :
    ((cyclicallyStableFinsets n k).filter (fun F ↦ (0 : Fin n) ∈ F ∧ b ∈ F)).card ≤
      (n - k - 2).choose (k - 2) := by
  have hn6 : 6 ≤ n := by omega
  let ψ : Fin n → Fin (n - 5) := fun x ↦
    ⟨min (if x.val < b.val then x.val - 2 else x.val - 4) (n - 6), by omega⟩
  let valid (x : Fin n) : Prop :=
    (2 ≤ x.val ∧ x.val + 2 ≤ b.val) ∨ (b.val + 2 ≤ x.val ∧ x.val + 2 ≤ n)
  have hψVal {x : Fin n} (hx : valid x) :
      (ψ x).val = if x.val < b.val then x.val - 2 else x.val - 4 := by
    simp only [ψ]
    rcases hx with ⟨h2, hxb⟩ | ⟨hbx, hxn⟩
    · have hlt : x.val < b.val := by omega
      simp only [hlt, ↓reduceIte]
      exact min_eq_left (by omega)
    · have hnot : ¬ x.val < b.val := by omega
      simp only [hnot, ↓reduceIte]
      exact min_eq_left (by omega)
  have hψStep {x y : Fin n} (hx : valid x) (hy : valid y) (hxy : x.val < y.val)
      (hgap : x.val + 2 ≤ y.val) : (ψ x).val + 2 ≤ (ψ y).val := by
    rw [hψVal hx, hψVal hy]
    rcases hx with ⟨hx2, hxb⟩ | ⟨hbx, hxn⟩ <;> rcases hy with ⟨hy2, hyb⟩ | ⟨hby, hyn⟩
    · simp only [show x.val < b.val by omega, show y.val < b.val by omega, ↓reduceIte]; omega
    · simp only [show x.val < b.val by omega, show ¬ y.val < b.val by omega, ↓reduceIte]; omega
    · omega
    · simp only [show ¬ x.val < b.val by omega, show ¬ y.val < b.val by omega, ↓reduceIte]; omega
  have hψInj : ∀ {x y : Fin n}, valid x → valid y → ψ x = ψ y → x = y := by
    intro x y hx hy heq
    by_contra hne
    have hvalNe : x.val ≠ y.val := fun hv ↦ hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hvalNe with hxy | hyx
    · have hlt : (ψ x).val < (ψ y).val := by
        rw [hψVal hx, hψVal hy]
        rcases hx with ⟨_, hxb⟩ | ⟨hbx, _⟩ <;> rcases hy with ⟨_, hyb⟩ | ⟨hby, _⟩
        · simp only [show x.val < b.val by omega, show y.val < b.val by omega, ↓reduceIte]; omega
        · simp only [show x.val < b.val by omega, show ¬ y.val < b.val by omega, ↓reduceIte]; omega
        · omega
        · simp only [show ¬ x.val < b.val by omega, show ¬ y.val < b.val by omega, ↓reduceIte]
          omega
      have : (ψ x).val = (ψ y).val := congrArg Fin.val heq
      omega
    · have hlt : (ψ y).val < (ψ x).val := by
        rw [hψVal hy, hψVal hx]
        rcases hy with ⟨_, hyb⟩ | ⟨hby, _⟩ <;> rcases hx with ⟨_, hxb⟩ | ⟨hbx, _⟩
        · simp only [show y.val < b.val by omega, show x.val < b.val by omega, ↓reduceIte]; omega
        · simp only [show y.val < b.val by omega, show ¬ x.val < b.val by omega, ↓reduceIte]; omega
        · omega
        · simp only [show ¬ y.val < b.val by omega, show ¬ x.val < b.val by omega, ↓reduceIte]
          omega
      have : (ψ x).val = (ψ y).val := congrArg Fin.val heq
      omega
  let z0 : Fin n := 0
  have hbz0 : b ≠ z0 := hb
  let S := (cyclicallyStableFinsets n k).filter (fun F ↦ z0 ∈ F ∧ b ∈ F)
  have hFValid : ∀ F ∈ S, ∀ x ∈ (F.erase z0).erase b, valid x := by
    intro F hF x hx
    simp only [S, mem_filter, mem_cyclicallyStableFinsets] at hF
    obtain ⟨⟨_, hcyc⟩, h0F, hbF⟩ := hF
    obtain ⟨hlin, hend⟩ :=
      (isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega) F).mp hcyc
    have h0F' : (⟨0, by omega⟩ : Fin n) ∈ F := h0F
    rw [mem_erase, mem_erase] at hx
    have hxF : x ∈ F := hx.2.2
    have hx0 : x.val ≠ 0 := fun hv ↦ hx.2.1 (Fin.ext hv)
    have hxb : x.val ≠ b.val := fun hv ↦ hx.1 (Fin.ext hv)
    have hx1 : x.val ≠ 1 := fun hv ↦
      isLinearlyStable_iff.mp hlin 0 (by omega)
        ⟨h0F', (Fin.ext hv.symm : (⟨0 + 1, by omega⟩ : Fin n) = x) ▸ hxF⟩
    have hxlast : x.val ≠ n - 1 := fun hv ↦
      hend ⟨h0F', (Fin.ext hv.symm : (⟨n - 1, by omega⟩ : Fin n) = x) ▸ hxF⟩
    have hxbm1 : x.val ≠ b.val - 1 := by
      intro hv
      have hxEq : (⟨b.val - 1, by omega⟩ : Fin n) = x := Fin.ext hv.symm
      have hbEq : (⟨b.val - 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
      exact isLinearlyStable_iff.mp hlin (b.val - 1) (by omega) ⟨hxEq ▸ hxF, hbEq ▸ hbF⟩
    have hxbp1 : x.val ≠ b.val + 1 := by
      intro hv
      have hbEq : (⟨b.val, by omega⟩ : Fin n) = b := Fin.ext rfl
      have hxEq : (⟨b.val + 1, by omega⟩ : Fin n) = x := Fin.ext hv.symm
      exact isLinearlyStable_iff.mp hlin b.val (by omega) ⟨hbEq ▸ hbF, hxEq ▸ hxF⟩
    dsimp [valid]
    omega
  let f : Finset (Fin n) → Finset (Fin (n - 5)) := fun F ↦ ((F.erase z0).erase b).image ψ
  have hfMem : ∀ F ∈ S, f F ∈ linearlyStableFinsets (n - 5) (k - 2) := by
    intro F hF
    have hF' := hF
    simp only [S, mem_filter, mem_cyclicallyStableFinsets] at hF'
    obtain ⟨⟨hcard, hcyc⟩, h0F, hbF⟩ := hF'
    have hlin := hcyc.isLinearlyStable
    rw [mem_linearlyStableFinsets]
    refine ⟨?_, ?_⟩
    · have hb' : b ∈ F.erase z0 := mem_erase.mpr ⟨hbz0, hbF⟩
      have hcardEr : ((F.erase z0).erase b).card = k - 2 := by
        rw [card_erase_of_mem hb', card_erase_of_mem h0F, hcard]; omega
      rw [← hcardEr]
      exact card_image_of_injOn
        (fun x hx y hy heq ↦ hψInj (hFValid F hF x hx) (hFValid F hF y hy) heq)
    · rw [isLinearlyStable_iff]
      intro i hi ⟨hi0, hi1⟩
      simp only [f, mem_image] at hi0 hi1
      obtain ⟨x, hx, hxi⟩ := hi0
      obtain ⟨y, hy, hyi⟩ := hi1
      have hxval : (ψ x).val = i := congrArg Fin.val hxi
      have hyval : (ψ y).val = i + 1 := congrArg Fin.val hyi
      have hxF : x ∈ F := erase_subset _ _ (erase_subset _ _ hx)
      have hyF : y ∈ F := erase_subset _ _ (erase_subset _ _ hy)
      have hxyLt : x.val < y.val := by
        by_contra hge
        rcases eq_or_lt_of_le (by omega : y.val ≤ x.val) with heq | hlt
        · have : x = y := Fin.ext heq.symm
          subst this; omega
        · have hgap : y.val + 2 ≤ x.val := by
            by_contra hlt2
            have hyeq : x.val = y.val + 1 := by omega
            exact isLinearlyStable_iff.mp hlin y.val (by omega)
              ⟨(Fin.ext rfl : (⟨y.val, by omega⟩ : Fin n) = y) ▸ hyF,
               (Fin.ext hyeq.symm : (⟨y.val + 1, by omega⟩ : Fin n) = x) ▸ hxF⟩
          have := hψStep (hFValid F hF y hy) (hFValid F hF x hx) hlt hgap
          omega
      have hgap : x.val + 2 ≤ y.val := by
        by_contra hlt2
        have hyeq : y.val = x.val + 1 := by omega
        exact isLinearlyStable_iff.mp hlin x.val (by omega)
          ⟨(Fin.ext rfl : (⟨x.val, by omega⟩ : Fin n) = x) ▸ hxF,
           (Fin.ext hyeq.symm : (⟨x.val + 1, by omega⟩ : Fin n) = y) ▸ hyF⟩
      have := hψStep (hFValid F hF x hx) (hFValid F hF y hy) hxyLt hgap
      omega
  have hfInj : Set.InjOn f S := by
    intro F₁ hF₁ F₂ hF₂ heq
    have hF₁m : F₁ ∈ S := hF₁
    have hF₂m : F₂ ∈ S := hF₂
    have her : (F₁.erase z0).erase b = (F₂.erase z0).erase b := by
      ext x
      constructor
      · intro hx
        have hmem : ψ x ∈ f F₂ := by
          rw [← heq]
          exact mem_image_of_mem ψ hx
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
        exact (hψInj (hFValid F₁ hF₁m x hx) (hFValid F₂ hF₂m y hy) hyx.symm) ▸ hy
      · intro hx
        have hmem : ψ x ∈ f F₁ := by
          rw [heq]
          exact mem_image_of_mem ψ hx
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
        exact (hψInj (hFValid F₂ hF₂m x hx) (hFValid F₁ hF₁m y hy) hyx.symm) ▸ hy
    simp only [S, mem_filter] at hF₁m hF₂m
    have hb₁ : b ∈ F₁.erase z0 := mem_erase.mpr ⟨hbz0, hF₁m.2.2⟩
    have hb₂ : b ∈ F₂.erase z0 := mem_erase.mpr ⟨hbz0, hF₂m.2.2⟩
    have h1 : F₁.erase z0 = F₂.erase z0 := by
      rw [← insert_erase hb₁, ← insert_erase hb₂, her]
    rw [← insert_erase hF₁m.2.1, ← insert_erase hF₂m.2.1, h1]
  have hcardLe : S.card ≤ (linearlyStableFinsets (n - 5) (k - 2)).card :=
    card_le_card_of_injOn f hfMem hfInj
  rw [card_linearlyStableFinsets_eq_add_one_sub] at hcardLe
  rwa [show n - 5 + 1 - (k - 2) = n - k - 2 by omega] at hcardLe

private lemma card_cyclicallyStableFinsets_containing_zero_pair_le {n k : ℕ} [NeZero n]
    (hk : 2 ≤ k) (hn : 2 * k ≤ n) {b : Fin n} (hb : b ≠ 0) :
    ((cyclicallyStableFinsets n k).filter (fun F ↦ (0 : Fin n) ∈ F ∧ b ∈ F)).card ≤
      (n - k - 2).choose (k - 2) := by
  have hn4 : 4 ≤ n := by omega
  have hbPos : 1 ≤ b.val := by
    by_contra hlt
    have hb0 : b.val = 0 := by omega
    exact hb (Fin.ext hb0)
  by_cases hbadj : b.val = 1 ∨ b.val = n - 1
  · have hempty : (cyclicallyStableFinsets n k).filter
        (fun F ↦ (0 : Fin n) ∈ F ∧ b ∈ F) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro F hF
      simp only [mem_filter, mem_cyclicallyStableFinsets] at hF
      have hadj : (SimpleGraph.cycleGraph n).Adj 0 b := by
        rw [SimpleGraph.cycleGraph_adj']
        rcases hbadj with hb1 | hbn
        · right
          rwa [sub_zero]
        · left
          have h1val : (1 : Fin n).val = 1 := by
            rw [Fin.coe_ofNat_eq_mod]
            exact Nat.mod_eq_of_lt (by omega)
          have hsub : (0 - b : Fin n) = 1 := by
            apply add_right_cancel (b := b)
            rw [sub_add_cancel]
            ext
            rw [Fin.val_add, h1val, hbn]
            have hsum : 1 + (n - 1) = n := by omega
            simp [hsum]
          rw [hsub, h1val]
      exact hF.1.2 hF.2.1 hF.2.2 hb.symm hadj
    rw [hempty, card_empty]
    exact Nat.zero_le _
  · have hb2 : 2 ≤ b.val ∧ b.val ≤ n - 2 := by omega
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hsub : (cyclicallyStableFinsets n 2).filter
          (fun F ↦ (0 : Fin n) ∈ F ∧ b ∈ F) ⊆ {{0, b}} := by
        intro F hF
        simp only [mem_filter, mem_cyclicallyStableFinsets, mem_singleton] at hF ⊢
        have hpairSub : {0, b} ⊆ F := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        have hpairCard : ({0, b} : Finset (Fin n)).card = 2 := card_pair hb.symm
        exact (eq_of_subset_of_card_le hpairSub (by rw [hF.1.1, hpairCard])).symm
      calc
        ((cyclicallyStableFinsets n 2).filter (fun F ↦ (0 : Fin n) ∈ F ∧ b ∈ F)).card
            ≤ ({({0, b} : Finset (Fin n))} : Finset (Finset (Fin n))).card :=
              card_le_card hsub
        _ = 1 := card_singleton _
        _ = (n - 2 - 2).choose (2 - 2) := by simp
    · exact card_cyclicallyStableFinsets_containing_zero_pair_le_of_three_le hk3 hn hb hb2

/-- Pair-degree bound: for `2 ≤ k`, `2 * k ≤ n`, and distinct `a ≠ b : Fin n`, the number of
cyclically stable `k`-subsets containing both `a` and `b` is at most
`(n - k - 2).choose (k - 2)`. -/
theorem card_cyclicallyStableFinsets_containing_pair_le {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {a b : Fin n} (hab : a ≠ b) :
    ((cyclicallyStableFinsets n k).filter (fun F ↦ a ∈ F ∧ b ∈ F)).card ≤
      (n - k - 2).choose (k - 2) := by
  have : NeZero n := ⟨by omega⟩
  let σ : Fin n ↪ Fin n := ⟨fun x ↦ x - a, fun _ _ h ↦ sub_left_inj.mp h⟩
  have hσ (x : Fin n) : σ x = x - a := rfl
  let emb : Finset (Fin n) ↪ Finset (Fin n) := ⟨fun F ↦ F.map σ, fun _ _ h ↦ map_injective σ h⟩
  have hemb (F : Finset (Fin n)) : emb F = F.map σ := rfl
  have hmap : ((cyclicallyStableFinsets n k).filter (fun F ↦ a ∈ F ∧ b ∈ F)).map emb =
      (cyclicallyStableFinsets n k).filter (fun F ↦ (0 : Fin n) ∈ F ∧ (b - a) ∈ F) := by
    ext G
    simp only [mem_map, mem_filter, mem_cyclicallyStableFinsets, hemb]
    constructor
    · rintro ⟨F, ⟨⟨hcard, hcyc⟩, haF, hbF⟩, rfl⟩
      refine ⟨⟨by rw [card_map, hcard], (isCyclicallyStable_map_sub a F).mpr hcyc⟩, ?_, ?_⟩
      · exact mem_map.mpr ⟨a, haF, by simp [hσ]⟩
      · exact mem_map.mpr ⟨b, hbF, rfl⟩
    · rintro ⟨⟨hcard, hcyc⟩, h0G, hbaG⟩
      let σinv : Fin n ↪ Fin n := ⟨fun x ↦ x + a, fun _ _ h ↦ add_right_cancel h⟩
      have hσinv (x : Fin n) : σinv x = x + a := rfl
      let F := G.map σinv
      have hFG : F.map σ = G := by
        ext x
        simp only [F, mem_map]
        refine ⟨?_, fun hx ↦ ⟨x + a, ⟨x, hx, rfl⟩, by simp [hσ]⟩⟩
        rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa [hσ, hσinv] using hy
      refine ⟨F, ⟨⟨?_, ?_⟩, ?_, ?_⟩, hFG⟩
      · rw [card_map, hcard]
      · exact (isCyclicallyStable_map_sub a F).mp (hFG ▸ hcyc)
      · rw [← hFG] at h0G
        obtain ⟨x, hxF, hx0⟩ := mem_map.mp h0G
        have hx0' : x - a = 0 := by simpa [hσ] using hx0
        rwa [sub_eq_zero.mp hx0'] at hxF
      · rw [← hFG] at hbaG
        obtain ⟨x, hxF, hxba⟩ := mem_map.mp hbaG
        have hxba' : x - a = b - a := by simpa [hσ] using hxba
        rwa [sub_left_inj.mp hxba'] at hxF
  rw [← card_map emb, hmap]
  exact card_cyclicallyStableFinsets_containing_zero_pair_le hk hn (sub_ne_zero.mpr hab.symm)

/-- Subset spelling of the pair-degree bound: for `2 ≤ k`, `2 * k ≤ n`, and `a ≠ b : Fin n`,
at most `(n - k - 2).choose (k - 2)` cyclically stable `k`-subsets contain `{a, b}`. -/
theorem card_cyclicallyStableFinsets_pair_subset_le {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {a b : Fin n} (hab : a ≠ b) :
    ((cyclicallyStableFinsets n k).filter
      (fun F ↦ ({a, b} : Finset (Fin n)) ⊆ F)).card ≤ (n - k - 2).choose (k - 2) := by
  have heq : (cyclicallyStableFinsets n k).filter (fun F ↦ ({a, b} : Finset (Fin n)) ⊆ F) =
      (cyclicallyStableFinsets n k).filter (fun F ↦ a ∈ F ∧ b ∈ F) := by
    ext F
    simp [insert_subset_iff]
  rw [heq]
  exact card_cyclicallyStableFinsets_containing_pair_le hk hn hab

/-- Subset-relative pair-degree bound: for `X : Finset α` (`[LinearOrder α]`), `2 ≤ k`,
`2 * k ≤ X.card`, and any `i ≠ j : α` (without requiring `i, j ∈ X`), at most
`(X.card - k - 2).choose (k - 2)` members of `cyclicallyStableSubsets X k` contain both `i` and
`j`. -/
theorem card_cyclicallyStableSubsets_containing_pair_le {α : Type*} [LinearOrder α]
    {X : Finset α} {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ X.card) {i j : α} (hij : i ≠ j) :
    ((cyclicallyStableSubsets X k).filter (fun F ↦ i ∈ F ∧ j ∈ F)).card ≤
      (X.card - k - 2).choose (k - 2) := by
  by_cases hiX : i ∈ X
  · by_cases hjX : j ∈ X
    · let e : Fin X.card ↪o α := X.orderEmbOfFin rfl
      have hir : i ∈ Set.range e := by simpa [e, range_orderEmbOfFin] using hiX
      have hjr : j ∈ Set.range e := by simpa [e, range_orderEmbOfFin] using hjX
      obtain ⟨a, ha⟩ := hir
      obtain ⟨b, hb⟩ := hjr
      have hab : a ≠ b := fun heq ↦ hij (ha ▸ hb ▸ congrArg e heq)
      let emb : Finset (Fin X.card) ↪ Finset α :=
        ⟨fun B ↦ B.map e.toEmbedding, fun _ _ h ↦ map_injective _ h⟩
      have hmap : (cyclicallyStableSubsets X k).filter (fun F ↦ i ∈ F ∧ j ∈ F) =
          ((cyclicallyStableFinsets X.card k).filter (fun B ↦ a ∈ B ∧ b ∈ B)).map emb := by
        ext F
        simp only [mem_filter, mem_map]
        constructor
        · rintro ⟨hF, hiF, hjF⟩
          let B := (cyclicallyStableSubsetsEquiv X k ⟨F, hF⟩).val
          have hBmem : B ∈ cyclicallyStableFinsets X.card k :=
            (cyclicallyStableSubsetsEquiv X k ⟨F, hF⟩).property
          have hBF : B.map e.toEmbedding = F := by
            rw [← cyclicallyStableSubsetsEquiv_symm_apply_val X k
              (cyclicallyStableSubsetsEquiv X k ⟨F, hF⟩), Equiv.symm_apply_apply]
          refine ⟨B, ⟨hBmem, ?_, ?_⟩, hBF⟩
          · rw [← hBF, mem_map] at hiF
            obtain ⟨a', ha', ha'e⟩ := hiF
            exact (e.injective (ha'e.trans ha.symm)) ▸ ha'
          · rw [← hBF, mem_map] at hjF
            obtain ⟨b', hb', hb'e⟩ := hjF
            exact (e.injective (hb'e.trans hb.symm)) ▸ hb'
        · rintro ⟨B, ⟨hB, haB, hbB⟩, rfl⟩
          dsimp only [emb]
          refine ⟨?_, mem_map.mpr ⟨a, haB, ha⟩, mem_map.mpr ⟨b, hbB, hb⟩⟩
          exact ((cyclicallyStableSubsetsEquiv X k).symm ⟨B, hB⟩).property
      rw [hmap, card_map]
      exact card_cyclicallyStableFinsets_containing_pair_le hk hn hab
    · have hempty : (cyclicallyStableSubsets X k).filter (fun F ↦ i ∈ F ∧ j ∈ F) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro F hF
        rw [mem_filter] at hF
        exact hjX (subset_of_mem_cyclicallyStableSubsets hF.1 hF.2.2)
      rw [hempty, card_empty]
      exact Nat.zero_le _
  · have hempty : (cyclicallyStableSubsets X k).filter (fun F ↦ i ∈ F ∧ j ∈ F) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro F hF
      rw [mem_filter] at hF
      exact hiX (subset_of_mem_cyclicallyStableSubsets hF.1 hF.2.1)
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- Subset spelling of the subset-relative pair-degree bound: for `X : Finset α`
(`[LinearOrder α]`), `2 ≤ k`, `2 * k ≤ X.card`, and any `i ≠ j : α`, at most
`(X.card - k - 2).choose (k - 2)` members of `cyclicallyStableSubsets X k` contain `{i, j}`. -/
theorem card_cyclicallyStableSubsets_pair_subset_le {α : Type*} [LinearOrder α]
    {X : Finset α} {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ X.card) {i j : α} (hij : i ≠ j) :
    ((cyclicallyStableSubsets X k).filter
      (fun F ↦ ({i, j} : Finset α) ⊆ F)).card ≤ (X.card - k - 2).choose (k - 2) := by
  have heq : (cyclicallyStableSubsets X k).filter (fun F ↦ ({i, j} : Finset α) ⊆ F) =
      (cyclicallyStableSubsets X k).filter (fun F ↦ i ∈ F ∧ j ∈ F) := by
    ext F
    simp [insert_subset_iff]
  rw [heq]
  exact card_cyclicallyStableSubsets_containing_pair_le hk hn hij

end PairDegreeBound

/-! ### 4. Approximate Hilton–Milner Theorem for Cyclically Stable Families -/

section HiltonMilner

/-- A finite family `ℱ : Finset (Finset α)` is **nontrivial intersecting** if any two members of
`ℱ` are non-disjoint and the members of `ℱ` do not share a common element. -/
def IsNontrivialIntersecting {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  (ℱ : Set (Finset α)).Intersecting ∧ ¬ ∃ x : α, ∀ F ∈ ℱ, x ∈ F

/-- Definitional unfolding of `Finset.IsNontrivialIntersecting`. -/
theorem isNontrivialIntersecting_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ℱ.IsNontrivialIntersecting =
      ((ℱ : Set (Finset α)).Intersecting ∧ ¬ ∃ x : α, ∀ F ∈ ℱ, x ∈ F) := rfl

/-- Characterization of `Finset.IsNontrivialIntersecting`: pairwise non-disjointness together with
every element missing from some member of `ℱ`. -/
@[grind =]
theorem isNontrivialIntersecting_iff {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ℱ.IsNontrivialIntersecting ↔
      (ℱ : Set (Finset α)).Intersecting ∧ ∀ x : α, ∃ F ∈ ℱ, x ∉ F := by
  simp [IsNontrivialIntersecting]

/-- Over a nonempty ground type, every nontrivial intersecting family is nonempty. -/
theorem IsNontrivialIntersecting.nonempty {α : Type*} [DecidableEq α] [Nonempty α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsNontrivialIntersecting) : ℱ.Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  subst hempty
  obtain ⟨x⟩ := ‹Nonempty α›
  exact hℱ.2 ⟨x, fun _ h ↦ False.elim (notMem_empty _ h)⟩

private lemma card_le_sq_mul_of_nontrivial_intersecting {α : Type*} [DecidableEq α] [Nonempty α]
    {𝒮 ℱ : Finset (Finset α)} {k B : ℕ}
    (hℱ : ℱ ⊆ 𝒮)
    (hcard : ∀ F ∈ 𝒮, F.card = k)
    (hpair : ∀ ⦃x y : α⦄, x ≠ y → (𝒮.filter (fun F ↦ x ∈ F ∧ y ∈ F)).card ≤ B)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (hnt : ¬ ∃ x : α, ∀ F ∈ ℱ, x ∈ F) :
    ℱ.card ≤ k ^ 2 * B := by
  classical
  obtain ⟨F₀, hF₀⟩ := (IsNontrivialIntersecting.nonempty ⟨hint, hnt⟩)
  have hF₀card : F₀.card = k := hcard F₀ (hℱ hF₀)
  have hG : ∀ x : α, ∃ G ∈ ℱ, x ∉ G := by
    intro x
    by_contra h
    push Not at h
    exact hnt ⟨x, h⟩
  let G : α → Finset α := fun x ↦ (hG x).choose
  have hGMem (x : α) : G x ∈ ℱ := (hG x).choose_spec.1
  have hGNotMem (x : α) : x ∉ G x := (hG x).choose_spec.2
  have hcover : ℱ ⊆ F₀.biUnion (fun x ↦ (G x).biUnion
      (fun y ↦ 𝒮.filter (fun F ↦ x ∈ F ∧ y ∈ F))) := by
    intro F hF
    obtain ⟨x, hxF, hxF₀⟩ := not_disjoint_iff.mp (hint hF hF₀)
    obtain ⟨y, hyF, hyGx⟩ := not_disjoint_iff.mp (hint hF (hGMem x))
    exact mem_biUnion.mpr ⟨x, hxF₀, mem_biUnion.mpr ⟨y, hyGx,
      mem_filter.mpr ⟨hℱ hF, hxF, hyF⟩⟩⟩
  calc
    ℱ.card ≤ (F₀.biUnion (fun x ↦ (G x).biUnion
        (fun y ↦ 𝒮.filter (fun F ↦ x ∈ F ∧ y ∈ F)))).card := card_le_card hcover
    _ ≤ ∑ x ∈ F₀, ((G x).biUnion
        (fun y ↦ 𝒮.filter (fun F ↦ x ∈ F ∧ y ∈ F))).card := card_biUnion_le
    _ ≤ ∑ x ∈ F₀, ∑ y ∈ G x, (𝒮.filter (fun F ↦ x ∈ F ∧ y ∈ F)).card :=
        sum_le_sum fun _ _ ↦ card_biUnion_le
    _ ≤ ∑ x ∈ F₀, ∑ y ∈ G x, (fun _ ↦ B) y := by
        refine sum_le_sum fun x _ ↦ sum_le_sum fun y hy ↦ ?_
        exact hpair (fun heq ↦ hGNotMem x (heq ▸ hy))
    _ = ∑ x ∈ F₀, (fun _ ↦ k * B) x := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_const, smul_eq_mul, hcard (G x) (hℱ (hGMem x))]
    _ = k ^ 2 * B := by
        rw [sum_const, smul_eq_mul, hF₀card]
        ring

/-- Approximate Hilton–Milner bound: for `2 ≤ k` and `2 * k ≤ n`, every nontrivial intersecting
family `ℱ ⊆ cyclicallyStableFinsets n k` satisfies `ℱ.card ≤ k ^ 2 * (n - k - 2).choose (k - 2)`. -/
theorem card_le_mul_choose_of_nontrivial_intersecting_cyclicallyStable {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ cyclicallyStableFinsets n k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hnt : ¬ ∃ x : Fin n, ∀ F ∈ ℱ, x ∈ F) :
    ℱ.card ≤ k ^ 2 * (n - k - 2).choose (k - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact card_le_sq_mul_of_nontrivial_intersecting hℱ
    (fun _ hF ↦ (mem_cyclicallyStableFinsets.mp hF).1)
    (fun _ _ hxy ↦ card_cyclicallyStableFinsets_containing_pair_le hk hn hxy)
    hint hnt

/-- Bundled `Finset.IsNontrivialIntersecting` version of the approximate Hilton–Milner bound on
`cyclicallyStableFinsets n k`. -/
theorem IsNontrivialIntersecting.card_le_mul_choose_cyclicallyStable
    {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ cyclicallyStableFinsets n k) (hnt : ℱ.IsNontrivialIntersecting) :
    ℱ.card ≤ k ^ 2 * (n - k - 2).choose (k - 2) :=
  card_le_mul_choose_of_nontrivial_intersecting_cyclicallyStable hk hn hℱ hnt.1 hnt.2

/-- Subset-relative approximate Hilton–Milner bound: for `X : Finset α` (`[LinearOrder α]`),
`2 ≤ k`, `2 * k ≤ X.card`, every nontrivial intersecting family `ℱ ⊆ cyclicallyStableSubsets X k`
satisfies `ℱ.card ≤ k ^ 2 * (X.card - k - 2).choose (k - 2)`. -/
theorem card_le_mul_choose_of_nontrivial_intersecting_cyclicallyStableSubsets
    {α : Type*} [LinearOrder α] {X : Finset α} {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ X.card)
    {ℱ : Finset (Finset α)} (hℱ : ℱ ⊆ cyclicallyStableSubsets X k)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (hnt : ¬ ∃ x : α, ∀ F ∈ ℱ, x ∈ F) :
    ℱ.card ≤ k ^ 2 * (X.card - k - 2).choose (k - 2) := by
  obtain ⟨x₀, _⟩ := card_pos.mp (by omega : 0 < X.card)
  have : Nonempty α := ⟨x₀⟩
  exact card_le_sq_mul_of_nontrivial_intersecting hℱ
    (fun _ hF ↦ card_eq_of_mem_cyclicallyStableSubsets hF)
    (fun _ _ hxy ↦ card_cyclicallyStableSubsets_containing_pair_le hk hn hxy)
    hint hnt

/-- Bundled `Finset.IsNontrivialIntersecting` version of the subset-relative approximate
Hilton–Milner bound on `cyclicallyStableSubsets X k`. -/
theorem IsNontrivialIntersecting.card_le_mul_choose_cyclicallyStableSubsets
    {α : Type*} [LinearOrder α] {X : Finset α} {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ X.card)
    {ℱ : Finset (Finset α)} (hℱ : ℱ ⊆ cyclicallyStableSubsets X k)
    (hnt : ℱ.IsNontrivialIntersecting) :
    ℱ.card ≤ k ^ 2 * (X.card - k - 2).choose (k - 2) :=
  card_le_mul_choose_of_nontrivial_intersecting_cyclicallyStableSubsets hk hn hℱ hnt.1 hnt.2

end HiltonMilner

/-! ### 5. Binomial Ratio Helper Estimates -/

section BinomialRatioHelpers

/-- For `10 * k ≤ m`, the cyclically stable `k`-subsets occupy at least an `80 / 81` fraction of
all linearly stable `k`-subsets of `Fin m`. -/
theorem card_cyclicallyStableFinsets_ge_eighty_div_eighty_one {m k : ℕ} (hm : 10 * k ≤ m) :
    ((80 : ℝ) / 81) * ((m - k + 1).choose k : ℝ) ≤
      ((cyclicallyStableFinsets m k).card : ℝ) := by
  have hreal : (10 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h := card_cyclicallyStableFinsets_ge_of_mul_le (n := m) (k := k) (α := 10)
    (by norm_num) hreal
  have heq : (1 : ℝ) - 1 / ((10 : ℝ) - 1) ^ 2 = (80 : ℝ) / 81 := by norm_num
  rwa [heq] at h

/-- Subset-relative `80 / 81` density lower bound: for `X : Finset α` (`[LinearOrder α]`) with
`10 * k ≤ X.card`, `(80 / 81) * (X.card - k + 1).choose k ≤ (cyclicallyStableSubsets X k).card`. -/
theorem card_cyclicallyStableSubsets_ge_eighty_div_eighty_one {α : Type*} [LinearOrder α]
    {X : Finset α} {k : ℕ} (hX : 10 * k ≤ X.card) :
    ((80 : ℝ) / 81) * ((X.card - k + 1).choose k : ℝ) ≤
      ((cyclicallyStableSubsets X k).card : ℝ) := by
  rw [card_cyclicallyStableSubsets]
  exact card_cyclicallyStableFinsets_ge_eighty_div_eighty_one hX

/-- Binomial ratio estimate for `2 ≤ k` and `10 * k ≤ m`:
`(81 * m / 40) * ((m - k - 2).choose (k - 2) / (m - k + 1).choose k) ≤ 5 * k ^ 2 / (2 * m)`. -/
theorem eighty_one_mul_div_forty_mul_choose_div_le {m k : ℕ}
    (hk : 2 ≤ k) (hm : 10 * k ≤ m) :
    ((81 : ℝ) * (m : ℝ) / 40) *
        (((m - k - 2).choose (k - 2) : ℝ) / ((m - k + 1).choose k : ℝ)) ≤
      (5 * (k : ℝ) ^ 2) / (2 * (m : ℝ)) := by
  have hm20 : 20 ≤ m := by omega
  have h1 : (m - k - 1) * (m - k - 2).choose (k - 2) =
      (m - 2 * k + 1) * (m - k - 1).choose (k - 2) := by
    have := Nat.choose_mul_succ_eq (m - k - 2) (k - 2)
    have ha : m - k - 2 + 1 = m - k - 1 := by omega
    have hb : m - k - 1 - (k - 2) = m - 2 * k + 1 := by omega
    rw [ha, hb] at this
    linarith
  have h2 := mul_choose_sub_two_eq hk (by omega : k ≤ m)
  have hid_nat : (m - k + 1) * (m - k) * (m - k - 1) * (m - k - 2).choose (k - 2) =
      k * (k - 1) * (m - 2 * k + 1) * (m - k + 1).choose k := by
    calc
      (m - k + 1) * (m - k) * (m - k - 1) * (m - k - 2).choose (k - 2)
          = (m - k + 1) * (m - k) * ((m - k - 1) * (m - k - 2).choose (k - 2)) := by ring
      _ = (m - k + 1) * (m - k) * ((m - 2 * k + 1) * (m - k - 1).choose (k - 2)) := by rw [h1]
      _ = (m - 2 * k + 1) * ((m - k + 1) * (m - k) * (m - k - 1).choose (k - 2)) := by ring
      _ = (m - 2 * k + 1) * (k * (k - 1) * (m - k + 1).choose k) := by rw [h2]
      _ = k * (k - 1) * (m - 2 * k + 1) * (m - k + 1).choose k := by ring
  have hid : ((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) * ((m - k - 1 : ℕ) : ℝ) *
      ((m - k - 2).choose (k - 2) : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((m - 2 * k + 1 : ℕ) : ℝ) * ((m - k + 1).choose k : ℝ) := by
    have hid_r := congrArg (Nat.cast (R := ℝ)) hid_nat
    push_cast at hid_r ⊢
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hid_r
    linarith
  have hmk1_pos : (0 : ℝ) < ((m - k - 1 : ℕ) : ℝ) := by
    have : 0 < m - k - 1 := by omega
    exact_mod_cast this
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by
    have : 0 < m - k := by omega
    exact_mod_cast this
  have hmkp1_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hchoose_pos : (0 : ℝ) < ((m - k + 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ m - k + 1)
  have hm2k1_le : ((m - 2 * k + 1 : ℕ) : ℝ) ≤ ((m - k - 1 : ℕ) : ℝ) := by
    have : m - 2 * k + 1 ≤ m - k - 1 := by omega
    exact_mod_cast this
  have hstep1 : ((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) *
      ((m - k - 2).choose (k - 2) : ℝ) ≤
      (k : ℝ) ^ 2 * ((m - k + 1).choose k : ℝ) := by
    have hmul : ((m - k - 1 : ℕ) : ℝ) *
        (((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) * ((m - k - 2).choose (k - 2) : ℝ)) ≤
        ((m - k - 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2 * ((m - k + 1).choose k : ℝ)) := by
      calc
        ((m - k - 1 : ℕ) : ℝ) *
            (((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) * ((m - k - 2).choose (k - 2) : ℝ))
            = ((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) * ((m - k - 1 : ℕ) : ℝ) *
                ((m - k - 2).choose (k - 2) : ℝ) := by ring
        _ = (k : ℝ) * ((k : ℝ) - 1) * ((m - 2 * k + 1 : ℕ) : ℝ) *
              ((m - k + 1).choose k : ℝ) := hid
        _ ≤ (k : ℝ) ^ 2 * ((m - 2 * k + 1 : ℕ) : ℝ) * ((m - k + 1).choose k : ℝ) := by
              have hkle : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
                have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                nlinarith
              gcongr
        _ ≤ (k : ℝ) ^ 2 * ((m - k - 1 : ℕ) : ℝ) * ((m - k + 1).choose k : ℝ) := by gcongr
        _ = ((m - k - 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2 * ((m - k + 1).choose k : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hmk1_pos
  have hmk_ge : (9 : ℝ) * (m : ℝ) / 10 ≤ ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ m)]
    have : (10 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod_ge : ((81 : ℝ) / 100) * (m : ℝ) ^ 2 ≤
      ((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
    have hsq : ((81 : ℝ) / 100) * (m : ℝ) ^ 2 ≤ ((m - k : ℕ) : ℝ) ^ 2 := by
      have h1' : ((81 : ℝ) / 100) * (m : ℝ) ^ 2 = (9 * (m : ℝ) / 10) ^ 2 := by ring
      rw [h1']
      nlinarith
    have h2' : ((m - k : ℕ) : ℝ) ^ 2 ≤ ((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      have : ((m - k : ℕ) : ℝ) ≤ ((m - k + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    linarith
  have hstep2 : ((81 : ℝ) / 100) * (m : ℝ) ^ 2 * ((m - k - 2).choose (k - 2) : ℝ) ≤
      (k : ℝ) ^ 2 * ((m - k + 1).choose k : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((m - k - 2).choose (k - 2) : ℝ) := Nat.cast_nonneg _
    calc
      ((81 : ℝ) / 100) * (m : ℝ) ^ 2 * ((m - k - 2).choose (k - 2) : ℝ)
          ≤ ((m - k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) * ((m - k - 2).choose (k - 2) : ℝ) := by
              gcongr
      _ ≤ (k : ℝ) ^ 2 * ((m - k + 1).choose k : ℝ) := hstep1
  have hdiv : ((m - k - 2).choose (k - 2) : ℝ) / ((m - k + 1).choose k : ℝ) ≤
      (100 * (k : ℝ) ^ 2) / (81 * (m : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hchoose_pos (by positivity)]
    linarith
  calc
    ((81 : ℝ) * (m : ℝ) / 40) *
        (((m - k - 2).choose (k - 2) : ℝ) / ((m - k + 1).choose k : ℝ))
        ≤ ((81 : ℝ) * (m : ℝ) / 40) * ((100 * (k : ℝ) ^ 2) / (81 * (m : ℝ) ^ 2)) := by
            gcongr
    _ = (5 * (k : ℝ) ^ 2) / (2 * (m : ℝ)) := by
            field_simp [hm_pos.ne']
            ring

end BinomialRatioHelpers

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete enumeration, pair-degree equality, and nontrivial intersecting vs. trivial/disjoint
witnesses on `Fin 4`, `Fin 5`, `Fin 6`, and `Fin 8`. -/
theorem counting_and_hilton_milner_witnesses :
    (linearlyStableFinsets 4 2).card = 3 ∧
      (cyclicallyStableFinsets 5 2).card = 5 ∧
      Fintype.card (cyclicallyStableFinsets 5 2) = 5 ∧
      ((cyclicallyStableFinsets 6 3).filter
        (fun F ↦ (0 : Fin 6) ∈ F ∧ (2 : Fin 6) ∈ F)).card = 1 ∧
      (∃ ℱ : Finset (Finset (Fin 8)),
        ℱ ⊆ cyclicallyStableFinsets 8 3 ∧
          ℱ.IsNontrivialIntersecting ∧ ℱ.card = 3) ∧
      (∃ 𝒢 : Finset (Finset (Fin 8)),
        (𝒢 : Set (Finset (Fin 8))).Intersecting ∧ ¬ 𝒢.IsNontrivialIntersecting) ∧
      (∃ ℋ : Finset (Finset (Fin 8)),
        ¬ ℋ.IsNontrivialIntersecting ∧ ¬ (ℋ : Set (Finset (Fin 8))).Intersecting) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨{({0, 2, 5} : Finset (Fin 8)), {0, 3, 6}, {2, 4, 6}}, ?_, ?_, by decide⟩
    · intro F hF
      simp only [mem_insert, mem_singleton] at hF
      rcases hF with rfl | rfl | rfl <;> decide
    · rw [isNontrivialIntersecting_iff]
      refine ⟨?_, ?_⟩
      · intro A hA B hB
        simp only [mem_coe, mem_insert, mem_singleton] at hA hB
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide
      · intro x
        fin_cases x <;> decide
  · refine ⟨{({0, 2, 4} : Finset (Fin 8)), {0, 3, 5}}, ?_, ?_⟩
    · intro A hA B hB
      simp only [mem_coe, mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
    · rw [isNontrivialIntersecting_iff]
      rintro ⟨_, h⟩
      obtain ⟨F, hF, h0⟩ := h 0
      simp only [mem_insert, mem_singleton] at hF
      rcases hF with rfl | rfl <;> exact h0 (by decide)
  · refine ⟨{({0, 2, 4} : Finset (Fin 8)), {1, 3, 5}}, ?_, ?_⟩
    · rw [isNontrivialIntersecting_iff]
      rintro ⟨hint, _⟩
      exact @hint {0, 2, 4} (by simp) {1, 3, 5} (by simp) (by decide)
    · intro hint
      exact @hint {0, 2, 4} (by simp) {1, 3, 5} (by simp) (by decide)

end Witnesses

end Finset
