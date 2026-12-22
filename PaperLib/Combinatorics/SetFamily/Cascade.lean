module

public import PaperLib.RingTheory.StanleyReisner.FVector
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Kruskal–Katona Cascade Representations, Colex Initial Segments, and Order Ideals

This module develops $k$-cascade binomial decompositions of natural numbers, the Kruskal–Katona
upper and lower shadow operators, the colexicographic initial-segment bridge on `Fin n`,
downward local LYM inequalities for `LowerSet (Finset (Fin n))`, and the full Kruskal–Katona
characterization of $f$-vectors of nonempty order ideals on `Fin n`.

## Main declarations

- `Nat.cascadeExp`, `Nat.cascadeExp_def`, `Nat.cascadeExp_head?`, `Nat.cascadeExp_isChain`,
  `Nat.cascadeExp_bounds`, `Nat.cascadeExp_pairwise`, `Nat.sum_cascadeExp`,
  `Nat.sum_toFinset_cascadeExp`, `Nat.cascadeExp_unique`, `Nat.kruskalKatonaUpperShadow`,
  `Nat.kruskalKatonaUpperShadow_def`, `Nat.kruskalKatonaUpperShadow_zero_left`,
  `Nat.kruskalKatonaUpperShadow_zero_right`, `Nat.kruskalKatonaUpperShadow_one`,
  `Nat.kruskalKatonaUpperShadow_choose`, `Nat.kruskalKatonaUpperShadow_choose_add`,
  `Nat.kruskalKatonaUpperShadow_mono`, `Nat.kruskalKatonaUpperShadow_le_choose`,
  `Nat.kruskalKatonaLowerShadow`, `Nat.kruskalKatonaLowerShadow_def`,
  `Nat.kruskalKatonaLowerShadow_mono`,
  `Nat.kruskalKatonaLowerShadow_le_iff_le_kruskalKatonaUpperShadow`.
- `Finset.colexInitSegCard`, `Finset.colexInitSegCard_def`, `Finset.mem_colexInitSegCard`,
  `Finset.sized_colexInitSegCard`, `Finset.card_colexInitSegCard`,
  `Finset.isInitSeg_colexInitSegCard`, `Finset.colexInitSegCard_mono`,
  `Finset.card_shadow_colexInitSegCard`, `Finset.shadow_colexInitSegCard_subset`,
  `Finset.card_le_kruskalKatonaUpperShadow_of_card_shadow_le`.
- `LowerSet.local_lym_faceCount_mul`, `LowerSet.local_lym_faceCount_div`,
  `LowerSet.isKruskalKatonaSeq`, `LowerSet.isKruskalKatonaSeq_def`,
  `LowerSet.isKruskalKatonaSeq_iff`, `LowerSet.exists_faceCount_eq_iff`,
  `LowerSet.exists_faceCount_eq_pos_fin_three`, `LowerSet.not_exists_faceCount_eq_neg_fin_three`.

## References

* Jan Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank I:
  Amata-Crupi monomial modules, Kozlov polytopes, and r-vectors of simplicial complexes*,
  arXiv:2609.23605 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

/-! ### 1. k-Cascade Representations and Kruskal–Katona Shadows -/

namespace Nat

private lemma add_one_le_add_choose_succ (a : ℕ) : ∀ k : ℕ, a + 1 ≤ (a + k + 1).choose (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega, Nat.choose_succ_succ']
    exact (add_one_le_add_choose_succ a k).trans (Nat.le_add_right _ _)

private lemma findGreatest_choose_spec {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) :
    let m := Nat.findGreatest (fun m ↦ m.choose k ≤ a) (a + k)
    k ≤ m ∧ m.choose k ≤ a ∧ a < (m + 1).choose k ∧ a - m.choose k < m.choose (k - 1) := by
  rcases k with _ | k'; · omega
  set m := Nat.findGreatest (fun m ↦ m.choose (k' + 1) ≤ a) (a + (k' + 1))
  change k' + 1 ≤ m ∧ m.choose (k' + 1) ≤ a ∧ a < (m + 1).choose (k' + 1) ∧
    a - m.choose (k' + 1) < m.choose k'
  have hk_le : (k' + 1).choose (k' + 1) ≤ a := by simpa using ha
  have hm_ge : k' + 1 ≤ m :=
    Nat.le_findGreatest (P := fun m ↦ m.choose (k' + 1) ≤ a) (by omega) hk_le
  have hm_le : m.choose (k' + 1) ≤ a :=
    Nat.findGreatest_spec (P := fun m ↦ m.choose (k' + 1) ≤ a) (by omega) hk_le
  have htop := add_one_le_add_choose_succ a k'
  have hm_lt : m < a + (k' + 1) := by
    by_contra! hge; have heq : m = a + (k' + 1) := le_antisymm (Nat.findGreatest_le _) hge
    rw [heq, show a + (k' + 1) = a + k' + 1 by omega] at hm_le; omega
  have hm_succ : a < (m + 1).choose (k' + 1) := not_le.mp (Nat.findGreatest_is_greatest
    (P := fun m ↦ m.choose (k' + 1) ≤ a) (Nat.lt_succ_self m) (by omega))
  have hpas := Nat.choose_succ_succ' m k'; exact ⟨hm_ge, hm_le, hm_succ, by omega⟩

private lemma exists_choose_add_eq_of_pos {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) :
    ∃ m r, k + 1 ≤ m ∧ r < m.choose k ∧ a = m.choose (k + 1) + r := by
  obtain ⟨hm_ge, hm_le, _, hr⟩ := findGreatest_choose_spec (k := k + 1) (by omega) ha
  exact ⟨_, _, hm_ge, by simpa using hr, (Nat.add_sub_of_le hm_le).symm⟩

/-- The canonical $k$-cascade binomial representation of `a : ℕ`: for `k ≥ 1` and `a ≥ 1`, returns
descending pairs `(a_r, r)` from `r = k` down to some `ℓ ≥ 1` with `a_k > ⋯ > a_ℓ ≥ ℓ ≥ 1` and
`∑ p ∈ cascadeExp k a, p.1.choose p.2 = a`; returns `[]` when `k = 0` or `a = 0`. -/
def cascadeExp : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => [] | _, 0 => []
  | k' + 1, a' + 1 =>
    let m := Nat.findGreatest (fun m ↦ m.choose (k' + 1) ≤ a' + 1) (a' + 1 + (k' + 1))
    (m, k' + 1) :: cascadeExp k' (a' + 1 - m.choose (k' + 1))

/-- Definitional case-split formula for `Nat.cascadeExp`. -/
theorem cascadeExp_def (k a : ℕ) :
    cascadeExp k a = match k, a with
      | 0, _ => [] | _, 0 => []
      | k' + 1, a' + 1 =>
        let m := Nat.findGreatest (fun m ↦ m.choose (k' + 1) ≤ a' + 1) (a' + 1 + (k' + 1))
        (m, k' + 1) :: cascadeExp k' (a' + 1 - m.choose (k' + 1)) := by
  cases k <;> cases a <;> rfl

@[simp, grind =] theorem cascadeExp_zero_left (a : ℕ) : cascadeExp 0 a = [] := rfl

@[simp, grind =] theorem cascadeExp_zero_right (k : ℕ) : cascadeExp k 0 = [] := by cases k <;> rfl

@[simp, grind =] theorem cascadeExp_one {a : ℕ} (ha : 1 ≤ a) : cascadeExp 1 a = [(a, 1)] := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨a', rfl⟩
  have hm : Nat.findGreatest (fun m ↦ m.choose 1 ≤ a' + 1) (a' + 1 + 1) = a' + 1 :=
    Nat.findGreatest_eq_iff.mpr ⟨by omega, fun _ ↦ by simp, fun n hn _ ↦ by simp; omega⟩
  rw [cascadeExp_def]; dsimp only
  rw [hm, Nat.choose_one_right, Nat.sub_self, cascadeExp_zero_right]

/-- Every head element `(a_k, k)` of `Nat.cascadeExp k a` has second coordinate `k`. -/
theorem cascadeExp_head? : ∀ (k a : ℕ), ∀ p ∈ (cascadeExp k a).head?, p.2 = k
  | 0, _, _, hp => by simp at hp
  | _ + 1, 0, _, hp => by simp at hp
  | _ + 1, _ + 1, _, hp => by
    rw [cascadeExp_def] at hp; simp only [List.head?_cons, Option.mem_some_iff] at hp; subst hp; rfl

/-- Every entry `(a_r, r)` in `Nat.cascadeExp k a` satisfies `1 ≤ r ≤ a_r`. -/
theorem cascadeExp_bounds :
    ∀ (k a : ℕ) {p : ℕ × ℕ}, p ∈ cascadeExp k a → p.2 ≤ p.1 ∧ 1 ≤ p.2
  | 0, _, _, hp => by simp at hp
  | _ + 1, 0, _, hp => by simp at hp
  | k' + 1, a' + 1, p, hp => by
    rw [cascadeExp_def] at hp
    obtain ⟨hm_ge, -, -, -⟩ :=
      findGreatest_choose_spec (k := k' + 1) (by omega) (by omega : 1 ≤ a' + 1)
    exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨hm_ge, by omega⟩) (cascadeExp_bounds k' _)

/-- Every `k`-cascade expansion `Nat.cascadeExp k a` sums to `a` whenever `1 ≤ k`. -/
theorem sum_cascadeExp :
    ∀ {k : ℕ}, 1 ≤ k → ∀ a : ℕ, ((cascadeExp k a).map fun p ↦ p.1.choose p.2).sum = a
  | 0, hk, _ => by omega
  | _, _, 0 => by simp
  | 1, _, a' + 1 => by simp [cascadeExp_one (by omega : 1 ≤ a' + 1)]
  | k'' + 2, _, a' + 1 => by
    obtain ⟨_, hm_le, -, -⟩ :=
      findGreatest_choose_spec (k := k'' + 2) (by omega) (by omega : 1 ≤ a' + 1)
    rw [cascadeExp_def]; dsimp only
    rw [List.map_cons, List.sum_cons, sum_cascadeExp (k := k'' + 1) (by omega) _,
      Nat.add_sub_of_le hm_le]

/-- Consecutive pairs `(a_r, r), (a_{r-1}, r - 1)` in `Nat.cascadeExp k a` satisfy
`a_{r-1} < a_r` and `r = (r - 1) + 1`. -/
theorem cascadeExp_isChain :
    ∀ (k a : ℕ), (cascadeExp k a).IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1)
  | 0, _ => List.IsChain.nil
  | _ + 1, 0 => List.IsChain.nil
  | k' + 1, a' + 1 => by
    rw [cascadeExp_def]; dsimp only
    set m := Nat.findGreatest (fun m ↦ m.choose (k' + 1) ≤ a' + 1) (a' + 1 + (k' + 1))
    set r := a' + 1 - m.choose (k' + 1)
    have ih := cascadeExp_isChain k' r
    cases hL : cascadeExp k' r with
    | nil => exact List.IsChain.singleton _
    | cons q _ =>
      refine List.IsChain.cons_cons ⟨?_, ?_⟩ (hL ▸ ih)
      · dsimp only
        obtain ⟨_, -, -, hr_lt⟩ :=
          findGreatest_choose_spec (k := k' + 1) (by omega) (by omega : 1 ≤ a' + 1)
        rw [Nat.add_sub_cancel] at hr_lt; change r < m.choose k' at hr_lt
        obtain ⟨-, hq_pos⟩ := cascadeExp_bounds k' r (hL ▸ List.mem_cons_self)
        have hq2 : q.2 = k' := cascadeExp_head? k' r q (hL ▸ List.head?_cons)
        have hsum := sum_cascadeExp (hq2 ▸ hq_pos) r
        rw [hL, List.map_cons, List.sum_cons, hq2] at hsum
        by_contra! hge; have := Nat.choose_le_choose k' hge; omega
      · dsimp only; rw [cascadeExp_head? k' r q (hL ▸ List.head?_cons)]

private lemma cascadeChain_pairwise_lt :
    ∀ {L : List (ℕ × ℕ)}, L.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) →
      L.Pairwise (fun p q ↦ q.1 < p.1 ∧ q.2 < p.2)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | _ :: _ :: _, h => by
    have h1 := (List.isChain_cons_cons.mp h).1
    have hp := cascadeChain_pairwise_lt (List.isChain_cons_cons.mp h).2
    exact List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun heq ↦ heq ▸ ⟨h1.1, by omega⟩)
      (fun hz' ↦ let h2 := (List.pairwise_cons.mp hp).1 z hz'; ⟨h2.1.trans h1.1, by omega⟩), hp⟩

/-- All entries of `Nat.cascadeExp k a` are pairwise strictly decreasing in both coordinates. -/
theorem cascadeExp_pairwise (k a : ℕ) :
    (cascadeExp k a).Pairwise (fun p q ↦ q.1 < p.1 ∧ q.2 < p.2) :=
  cascadeChain_pairwise_lt (cascadeExp_isChain k a)

/-- `Finset.sum` form of `Nat.sum_cascadeExp` over `(cascadeExp k a).toFinset`. -/
theorem sum_toFinset_cascadeExp {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    ∑ p ∈ (cascadeExp k a).toFinset, p.1.choose p.2 = a := by
  have hnodup : (cascadeExp k a).Nodup := List.Pairwise.imp
    (fun {x y} h (heq : x = y) ↦ lt_irrefl x.1 (heq ▸ h.1)) (cascadeExp_pairwise k a)
  rw [List.sum_toFinset _ hnodup]; exact sum_cascadeExp hk a

private lemma cascadeChain_head?_of_cons {p : ℕ × ℕ} :
    ∀ {L : List (ℕ × ℕ)}, (p :: L).IsChain (fun a b ↦ b.1 < a.1 ∧ a.2 = b.2 + 1) →
      (∀ q ∈ L.head?, q.1 < p.1 ∧ p.2 = q.2 + 1) ∧
      L.IsChain (fun a b ↦ b.1 < a.1 ∧ a.2 = b.2 + 1)
  | [], _ => ⟨fun _ h ↦ by simp at h, List.IsChain.nil⟩
  | _ :: _, hc => let ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc; ⟨fun _ h ↦ by
    simp only [List.head?_cons, Option.mem_some_iff] at h; subst h; exact h1, h2⟩

private lemma cascadeExp_tail_sum_lt :
    ∀ (L : List (ℕ × ℕ)) {m k : ℕ}, k ≤ m → (∀ p ∈ L.head?, p.1 < m ∧ p.2 = k) →
      L.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) → (∀ p ∈ L, p.2 ≤ p.1 ∧ 1 ≤ p.2) →
      (L.map fun p ↦ p.1.choose p.2).sum < m.choose k
  | [], _, _, hkm, _, _, _ => Nat.choose_pos hkm
  | p :: L', m, k, hkm, hhead, hchain, hbounds => by
    obtain ⟨hp_lt, hp_eq⟩ := hhead p (by simp); obtain ⟨_, hp_pos⟩ := hbounds p (by simp)
    subst hp_eq
    have hpas : m.choose p.2 = (m - 1).choose p.2 + (m - 1).choose (p.2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), ← Nat.sub_add_cancel hp_pos]
      rw [Nat.choose_succ_succ', Nat.sub_add_cancel hp_pos, Nat.add_comm]
    obtain ⟨htail_h, htail_c⟩ := cascadeChain_head?_of_cons hchain
    have hih : (L'.map fun q ↦ q.1.choose q.2).sum < (m - 1).choose (p.2 - 1) :=
      cascadeExp_tail_sum_lt L' (by omega)
        (fun q hq ↦ by obtain ⟨h1, h2⟩ := htail_h q hq; exact ⟨by omega, by omega⟩) htail_c
        (fun q hq ↦ hbounds q (List.mem_cons_of_mem _ hq))
    have hp_le : p.1.choose p.2 ≤ (m - 1).choose p.2 := Nat.choose_le_choose _ (by omega)
    rw [List.map_cons, List.sum_cons, hpas]; omega

/-- **Uniqueness of the $k$-cascade representation**: any list `L : List (ℕ × ℕ)` satisfying the
cascade head, chain, bound, and sum conditions (with `1 ≤ k`) equals `Nat.cascadeExp k a`. -/
theorem cascadeExp_unique :
    ∀ {k a : ℕ} {L : List (ℕ × ℕ)}, 1 ≤ k → (∀ p ∈ L.head?, p.2 = k) →
      L.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) → (∀ p ∈ L, p.2 ≤ p.1 ∧ 1 ≤ p.2) →
      (L.map fun p ↦ p.1.choose p.2).sum = a → L = cascadeExp k a
  | 0, _, _, hk, _, _, _, _ => by omega
  | _ + 1, _, [], _, _, _, _, hsum => by
    simp only [List.map_nil, List.sum_nil] at hsum; subst hsum; simp
  | k' + 1, a, (m, r) :: L', _, hhead, hchain, hbounds, hsum => by
    obtain rfl : r = k' + 1 := hhead (m, r) (by simp)
    obtain ⟨hm_ge, -⟩ := hbounds (m, k' + 1) (by simp); dsimp only at hm_ge
    rw [List.map_cons, List.sum_cons] at hsum; dsimp only at hsum
    have ha_pos : 1 ≤ a := by have := Nat.choose_pos hm_ge; omega
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨htail_h, htail_c⟩ := cascadeChain_head?_of_cons hchain
    have hlt_tail : (L'.map fun p ↦ p.1.choose p.2).sum < m.choose k' :=
      cascadeExp_tail_sum_lt L' (by omega)
        (fun q hq ↦ let ⟨h1, h2⟩ := htail_h q hq; ⟨h1, by dsimp only at h2; omega⟩)
        htail_c (fun p hp ↦ hbounds p (List.mem_cons_of_mem _ hp))
    have ha_lt_succ : a' + 1 < (m + 1).choose (k' + 1) := by rw [Nat.choose_succ_succ']; omega
    obtain ⟨_, hm_spec_le, hm_spec_lt, -⟩ :=
      findGreatest_choose_spec (k := k' + 1) (by omega) ha_pos
    set m₀ := Nat.findGreatest (fun x ↦ x.choose (k' + 1) ≤ a' + 1) (a' + 1 + (k' + 1))
    have hm_eq : m = m₀ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.choose_le_choose (k' + 1) (show m + 1 ≤ m₀ by omega); omega
      · have := Nat.choose_le_choose (k' + 1) (show m₀ + 1 ≤ m by omega); omega
    dsimp only [m₀] at hm_eq; rw [cascadeExp_def]; dsimp only; rw [← hm_eq]; congr 1
    rcases k' with _ | k''
    · cases L' with
      | nil => exact (cascadeExp_zero_right 0).symm
      | cons q _ =>
        have := hbounds q (List.mem_cons_of_mem _ List.mem_cons_self)
        have := (htail_h q (by simp)).2; omega
    · exact cascadeExp_unique (by omega)
        (fun q hq ↦ by have := (htail_h q hq).2; dsimp only at this; omega) htail_c
        (fun p hp ↦ hbounds p (List.mem_cons_of_mem _ hp)) (by omega)

/-- Top-term cascade decomposition for `k ≥ 1`, `m ≥ k + 1`, and `r < m.choose k`. -/
theorem cascadeExp_choose_add {k m r : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m) (hr : r < m.choose k) :
    cascadeExp (k + 1) (m.choose (k + 1) + r) = (m, k + 1) :: cascadeExp k r := by
  symm; refine cascadeExp_unique (by omega)
    (fun p hp ↦ by simp only [List.head?_cons, Option.mem_some_iff] at hp; subst hp; rfl)
    ?_ (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨hm, by omega⟩) (cascadeExp_bounds k r))
    (by rw [List.map_cons, List.sum_cons, sum_cascadeExp hk r])
  cases hL : cascadeExp k r with
  | nil => exact List.IsChain.singleton _
  | cons q _ =>
    refine List.IsChain.cons_cons ⟨?_, ?_⟩ (hL ▸ cascadeExp_isChain k r)
    · have hq2 : q.2 = k := cascadeExp_head? k r q (hL ▸ List.head?_cons)
      have hs := sum_cascadeExp hk r; rw [hL, List.map_cons, List.sum_cons, hq2] at hs
      dsimp only; by_contra! hge; have := Nat.choose_le_choose k hge; omega
    · dsimp only; rw [cascadeExp_head? k r q (hL ▸ List.head?_cons)]

/-- Single-binomial cascade representation: for `1 ≤ k ≤ m`,
`cascadeExp k (m.choose k) = [(m, k)]`. -/
theorem cascadeExp_choose {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    cascadeExp k (m.choose k) = [(m, k)] := by
  symm; exact cascadeExp_unique hk
    (fun p hp ↦ by simp only [List.head?_cons, Option.mem_some_iff] at hp; subst hp; rfl)
    (List.IsChain.singleton _)
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst hp; exact ⟨hkm, hk⟩) (by simp)

/-- The **Kruskal–Katona upper shadow operator** $a^{(k)}$: sends `0` (or `k = 0`) to `0`, and for
$a = \sum_{r=\ell}^k \binom{a_r}{r}$, returns $\sum_{r=\ell}^k \binom{a_r}{r + 1}$. -/
def kruskalKatonaUpperShadow (k a : ℕ) : ℕ :=
  ((cascadeExp k a).map fun p ↦ p.1.choose (p.2 + 1)).sum

/-- Definitional unfolding of `Nat.kruskalKatonaUpperShadow`. -/
theorem kruskalKatonaUpperShadow_def (k a : ℕ) :
    kruskalKatonaUpperShadow k a = ((cascadeExp k a).map fun p ↦ p.1.choose (p.2 + 1)).sum := rfl

@[simp, grind =] theorem kruskalKatonaUpperShadow_zero_left (a : ℕ) :
    kruskalKatonaUpperShadow 0 a = 0 := by simp [kruskalKatonaUpperShadow_def]

@[simp, grind =] theorem kruskalKatonaUpperShadow_zero_right (k : ℕ) :
    kruskalKatonaUpperShadow k 0 = 0 := by simp [kruskalKatonaUpperShadow_def]

@[simp, grind =] theorem kruskalKatonaUpperShadow_one (a : ℕ) :
    kruskalKatonaUpperShadow 1 a = a.choose 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · simp [kruskalKatonaUpperShadow_def, cascadeExp_one ha]

@[simp, grind =] theorem kruskalKatonaUpperShadow_choose {k n : ℕ} (hk : 1 ≤ k) :
    kruskalKatonaUpperShadow k (n.choose k) = n.choose (k + 1) := by
  rcases lt_or_ge n k with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega),
      kruskalKatonaUpperShadow_zero_right]
  · rw [kruskalKatonaUpperShadow_def, cascadeExp_choose hk hle, List.map_singleton,
      List.sum_singleton]

/-- Top-term decomposition for `kruskalKatonaUpperShadow`. -/
theorem kruskalKatonaUpperShadow_choose_add {k m r : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m)
    (hr : r < m.choose k) :
    kruskalKatonaUpperShadow (k + 1) (m.choose (k + 1) + r) =
      m.choose (k + 2) + kruskalKatonaUpperShadow k r := by
  rw [kruskalKatonaUpperShadow_def, cascadeExp_choose_add hk hm hr, List.map_cons,
    List.sum_cons, kruskalKatonaUpperShadow_def]

/-- The **Kruskal–Katona lower shadow operator** $\partial_k(a)$: sends `0` (or `k = 0`) to `0`, and
for $a = \sum_{r=\ell}^k \binom{a_r}{r}$, returns $\sum_{r=\ell}^k \binom{a_r}{r - 1}$. -/
def kruskalKatonaLowerShadow (k a : ℕ) : ℕ :=
  ((cascadeExp k a).map fun p ↦ p.1.choose (p.2 - 1)).sum

/-- Definitional unfolding of `Nat.kruskalKatonaLowerShadow`. -/
theorem kruskalKatonaLowerShadow_def (k a : ℕ) :
    kruskalKatonaLowerShadow k a = ((cascadeExp k a).map fun p ↦ p.1.choose (p.2 - 1)).sum := rfl

@[simp, grind =] theorem kruskalKatonaLowerShadow_zero_left (a : ℕ) :
    kruskalKatonaLowerShadow 0 a = 0 := by simp [kruskalKatonaLowerShadow_def]

@[simp, grind =] theorem kruskalKatonaLowerShadow_zero_right (k : ℕ) :
    kruskalKatonaLowerShadow k 0 = 0 := by simp [kruskalKatonaLowerShadow_def]

@[simp, grind =] theorem kruskalKatonaLowerShadow_one {a : ℕ} (ha : 1 ≤ a) :
    kruskalKatonaLowerShadow 1 a = 1 := by simp [kruskalKatonaLowerShadow_def, cascadeExp_one ha]

/-- Exact value of `kruskalKatonaLowerShadow` at a binomial coefficient (`1 ≤ k ≤ n`). -/
theorem kruskalKatonaLowerShadow_choose {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    kruskalKatonaLowerShadow k (n.choose k) = n.choose (k - 1) := by
  rw [kruskalKatonaLowerShadow_def, cascadeExp_choose hk hkn, List.map_singleton,
    List.sum_singleton]

/-- Top-term decomposition for `kruskalKatonaLowerShadow`. -/
theorem kruskalKatonaLowerShadow_choose_add {k m r : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m)
    (hr : r < m.choose k) :
    kruskalKatonaLowerShadow (k + 1) (m.choose (k + 1) + r) =
      m.choose k + kruskalKatonaLowerShadow k r := by
  rw [kruskalKatonaLowerShadow_def, cascadeExp_choose_add hk hm hr, List.map_cons,
    List.sum_cons, kruskalKatonaLowerShadow_def]; simp

private lemma cascadeEval_mono (g : ℕ → ℕ → ℕ)
    (hg_mono1 : ∀ a b, a ≤ b → g a 1 ≤ g b 1)
    (hg_step : ∀ k m₁ m₂, 1 ≤ k → k + 1 ≤ m₁ → m₁ < m₂ → g m₁ (k + 1) + g m₁ k ≤ g m₂ (k + 1))
    (hg_choose : ∀ k m, 1 ≤ k → k ≤ m →
      ((cascadeExp k (m.choose k)).map fun p ↦ g p.1 p.2).sum = g m k) :
    ∀ k : ℕ, Monotone (fun a ↦ ((cascadeExp k a).map fun p ↦ g p.1 p.2).sum)
  | 0 => fun _ _ _ ↦ by simp
  | 1 => fun a b hab ↦ by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · simpa [cascadeExp_one ha, cascadeExp_one (ha.trans_le hab)] using hg_mono1 a b hab
  | k' + 2 => fun a b hab ↦ by
    rcases Nat.eq_zero_or_pos a with rfl | ha; · simp
    obtain ⟨m₁, r₁, hm₁_ge, hr₁, rfl⟩ := exists_choose_add_eq_of_pos (k := k' + 1) (by omega) ha
    obtain ⟨m₂, r₂, hm₂_ge, hr₂, hb_eq⟩ :=
      exists_choose_add_eq_of_pos (k := k' + 1) (by omega) (ha.trans_le hab)
    rw [show k' + 1 + 1 = k' + 2 by omega] at hm₁_ge hm₂_ge
    rw [hb_eq, show k' + 1 + 1 = k' + 2 by omega] at hab ⊢; dsimp only
    rw [cascadeExp_choose_add (k := k' + 1) (by omega) hm₁_ge hr₁,
      cascadeExp_choose_add (k := k' + 1) (by omega) hm₂_ge hr₂,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hm_le : m₁ ≤ m₂ := by
      by_contra! hgt; have hch := Nat.choose_le_choose (k' + 2) (show m₂ + 1 ≤ m₁ by omega)
      rw [Nat.choose_succ_succ' m₂ (k' + 1), show k' + 1 + 1 = k' + 2 by omega] at hch; omega
    rcases eq_or_lt_of_le hm_le with rfl | hmlt
    · exact Nat.add_le_add_left
        (cascadeEval_mono g hg_mono1 hg_step hg_choose (k' + 1) (by omega)) _
    · have hih := cascadeEval_mono g hg_mono1 hg_step hg_choose (k' + 1) hr₁.le
      dsimp only at hih; rw [hg_choose (k' + 1) m₁ (by omega) (by omega)] at hih
      have hpas := hg_step (k' + 1) m₁ m₂ (by omega) hm₁_ge hmlt
      rw [show k' + 1 + 1 = k' + 2 by omega] at hpas
      dsimp only at hpas ⊢; rw [show k' + 1 + 1 = k' + 2 by omega]; omega

/-- Monotonicity of `Nat.kruskalKatonaUpperShadow k` on `ℕ`. -/
theorem kruskalKatonaUpperShadow_mono (k : ℕ) : Monotone (kruskalKatonaUpperShadow k) :=
  cascadeEval_mono (fun m r ↦ m.choose (r + 1)) (fun _ _ h ↦ Nat.choose_le_choose 2 h)
    (fun k m₁ m₂ _ _ hlt ↦ by
      rw [add_comm, ← Nat.choose_succ_succ' m₁ (k + 1)]; exact Nat.choose_le_choose _ hlt)
    (fun k m hk hm ↦ by rw [cascadeExp_choose hk hm, List.map_singleton, List.sum_singleton]) k

/-- Binomial upper bound for `Nat.kruskalKatonaUpperShadow`: if `1 ≤ k` and `a ≤ n.choose k`, then
`kruskalKatonaUpperShadow k a ≤ n.choose (k + 1)`. -/
theorem kruskalKatonaUpperShadow_le_choose {k n a : ℕ} (hk : 1 ≤ k) (ha : a ≤ n.choose k) :
    kruskalKatonaUpperShadow k a ≤ n.choose (k + 1) :=
  (kruskalKatonaUpperShadow_mono k ha).trans (kruskalKatonaUpperShadow_choose hk).le

/-- Monotonicity of `Nat.kruskalKatonaLowerShadow k` on `ℕ`. -/
theorem kruskalKatonaLowerShadow_mono (k : ℕ) : Monotone (kruskalKatonaLowerShadow k) :=
  cascadeEval_mono (fun m r ↦ m.choose (r - 1)) (fun _ _ _ ↦ by simp)
    (fun k m₁ m₂ hk _ hlt ↦ by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [show k' + 1 + 1 - 1 = k' + 1 by omega, Nat.add_sub_cancel, add_comm,
        ← Nat.choose_succ_succ' m₁ k']; exact Nat.choose_le_choose _ hlt)
    (fun k m hk hm ↦ by rw [cascadeExp_choose hk hm, List.map_singleton, List.sum_singleton]) k

private lemma kruskalKatonaUpperShadow_eq_zero_of_le :
    ∀ {k a : ℕ}, 1 ≤ k → a ≤ k → kruskalKatonaUpperShadow k a = 0
  | 0, _, hk, _ => by omega
  | 1, a, _, ha => by rw [kruskalKatonaUpperShadow_one]; exact Nat.choose_eq_zero_of_lt (by omega)
  | k' + 2, 0, _, _ => by simp
  | k' + 2, a + 1, _, ha => by
    have hr : a < (k' + 2).choose (k' + 1) := by rw [Nat.choose_succ_self_right]; omega
    have h := kruskalKatonaUpperShadow_choose_add (k := k' + 1) (m := k' + 2) (r := a)
      (by omega) le_rfl hr
    rw [Nat.choose_self, Nat.add_comm 1 a] at h
    rw [h, Nat.choose_succ_self, zero_add,
      kruskalKatonaUpperShadow_eq_zero_of_le (by omega) (by omega)]

private lemma lowerShadow_upperShadow_le_and_lt :
    ∀ {k : ℕ}, 1 ≤ k → ∀ a : ℕ,
      kruskalKatonaLowerShadow (k + 1) (kruskalKatonaUpperShadow k a) ≤ a ∧
        a < kruskalKatonaLowerShadow (k + 1) (kruskalKatonaUpperShadow k a + 1)
  | 0, hk, _ => by omega
  | 1, _, a => by
    rcases lt_or_ge a 2 with ha2 | ha2
    · have h1 := kruskalKatonaLowerShadow_choose (k := 2) (n := 2) (by omega) le_rfl
      rw [Nat.choose_self] at h1
      rw [kruskalKatonaUpperShadow_one, Nat.choose_eq_zero_of_lt ha2]; simp [h1, ha2]
    · have h2 : kruskalKatonaLowerShadow 2 (a.choose 2) = a := by
        simpa using kruskalKatonaLowerShadow_choose (k := 2) (n := a) (by omega) ha2
      have h3 : kruskalKatonaLowerShadow 2 (a.choose 2 + 1) = a + 1 := by
        simpa [kruskalKatonaLowerShadow_one le_rfl] using
          kruskalKatonaLowerShadow_choose_add (k := 1) (m := a) (r := 1)
            (by omega) ha2 (by simp; omega)
      rw [kruskalKatonaUpperShadow_one, h2, h3]; exact ⟨le_rfl, Nat.lt_succ_self a⟩
  | k' + 2, _, a => by
    by_cases ha : a ≤ k' + 2
    · rw [kruskalKatonaUpperShadow_eq_zero_of_le (by omega) ha, kruskalKatonaLowerShadow_zero_right]
      have h1 := kruskalKatonaLowerShadow_choose (k := k' + 3) (n := k' + 3) (by omega) le_rfl
      rw [Nat.choose_self, show k' + 3 - 1 = k' + 2 by omega, Nat.choose_succ_self_right] at h1
      rw [zero_add, show k' + 2 + 1 = k' + 3 by omega, h1]; exact ⟨Nat.zero_le _, by omega⟩
    · obtain ⟨m, r, hm_ge, hr_lt, ha_eq⟩ :=
        exists_choose_add_eq_of_pos (k := k' + 1) (a := a) (by omega) (by omega)
      rw [show k' + 1 + 1 = k' + 2 by omega] at hm_ge ha_eq
      have hm_ge3 : k' + 3 ≤ m := by
        by_contra! hlt; have hm_eq : m = k' + 2 := by omega
        subst hm_eq; rw [Nat.choose_self] at ha_eq; rw [Nat.choose_succ_self_right] at hr_lt; omega
      obtain ⟨ih_le, ih_lt⟩ := lowerShadow_upperShadow_le_and_lt (k := k' + 1) (by omega) r
      rw [show k' + 1 + 1 = k' + 2 by omega] at ih_le ih_lt
      have hr_up_lt : kruskalKatonaUpperShadow (k' + 1) r < m.choose (k' + 2) := by
        by_contra! hge; have h1 := kruskalKatonaLowerShadow_mono (k' + 2) hge
        rw [kruskalKatonaLowerShadow_choose (by omega) (by omega),
          show k' + 2 - 1 = k' + 1 by omega] at h1; omega
      have hup_eq : kruskalKatonaUpperShadow (k' + 2) a =
          m.choose (k' + 3) + kruskalKatonaUpperShadow (k' + 1) r := by
        rw [ha_eq, kruskalKatonaUpperShadow_choose_add (by omega) hm_ge hr_lt]
      rw [hup_eq, show k' + 2 + 1 = k' + 3 by omega,
        kruskalKatonaLowerShadow_choose_add (k := k' + 2) (by omega) hm_ge3 hr_up_lt]
      refine ⟨by omega, ?_⟩
      obtain hlt1 | heq1 : kruskalKatonaUpperShadow (k' + 1) r + 1 < m.choose (k' + 2) ∨
          kruskalKatonaUpperShadow (k' + 1) r + 1 = m.choose (k' + 2) := by omega
      · rw [Nat.add_assoc, kruskalKatonaLowerShadow_choose_add (k := k' + 2) (by omega) hm_ge3 hlt1]
        omega
      · rw [Nat.add_assoc, heq1, add_comm (m.choose (k' + 3)), ← Nat.choose_succ_succ' m (k' + 2),
          kruskalKatonaLowerShadow_choose (k := k' + 3) (by omega) (by omega),
          show k' + 3 - 1 = k' + 2 by omega, Nat.choose_succ_succ' m (k' + 1),
          show k' + 1 + 1 = k' + 2 by omega]; omega

/-- **Galois adjunction between Kruskal–Katona lower and upper shadows**: for `1 ≤ k`,
`kruskalKatonaLowerShadow (k + 1) b ≤ a ↔ b ≤ kruskalKatonaUpperShadow k a`. -/
theorem kruskalKatonaLowerShadow_le_iff_le_kruskalKatonaUpperShadow {k a b : ℕ} (hk : 1 ≤ k) :
    kruskalKatonaLowerShadow (k + 1) b ≤ a ↔ b ≤ kruskalKatonaUpperShadow k a := by
  obtain ⟨hle, hlt⟩ := lowerShadow_upperShadow_le_and_lt hk a
  refine ⟨fun h ↦ ?_, fun h ↦ (kruskalKatonaLowerShadow_mono (k + 1) h).trans hle⟩
  by_contra! hgt
  have := kruskalKatonaLowerShadow_mono (k + 1) (show kruskalKatonaUpperShadow k a + 1 ≤ b by omega)
  omega

end Nat

/-! ### 2. Colex Initial Segment Bridge on `Fin n` -/

namespace Finset

section ColexInitSegCard

/-- The initial segment of the first `a` `k`-element subsets of `Fin n` in colexicographic order. -/
def colexInitSegCard (n k a : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    #{B ∈ (univ : Finset (Fin n)).powersetCard k | toColex B < toColex A} < a

/-- Definitional unfolding of `Finset.colexInitSegCard`. -/
theorem colexInitSegCard_def (n k a : ℕ) :
    colexInitSegCard n k a = ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
      #{B ∈ (univ : Finset (Fin n)).powersetCard k | toColex B < toColex A} < a := rfl

@[simp, grind =] theorem mem_colexInitSegCard {n k a : ℕ} {A : Finset (Fin n)} :
    A ∈ colexInitSegCard n k a ↔
      #A = k ∧ #{B ∈ (univ : Finset (Fin n)).powersetCard k | toColex B < toColex A} < a := by
  simp [colexInitSegCard_def]

@[simp, grind =] theorem colexInitSegCard_zero (n k : ℕ) : colexInitSegCard n k 0 = ∅ := by
  ext A; simp

/-- When `n.choose k ≤ a`, `colexInitSegCard n k a` equals `powersetCard k univ`. -/
theorem colexInitSegCard_eq_powersetCard_of_le {n k a : ℕ} (ha : n.choose k ≤ a) :
    colexInitSegCard n k a = (univ : Finset (Fin n)).powersetCard k := by
  ext A; simp only [mem_colexInitSegCard, mem_powersetCard_univ]
  refine ⟨And.left, fun hA ↦ ⟨hA, ?_⟩⟩
  have hssub : {B ∈ (univ : Finset (Fin n)).powersetCard k | toColex B < toColex A} ⊂
      (univ : Finset (Fin n)).powersetCard k := (ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨A, mem_powersetCard_univ.mpr hA, fun hm ↦ lt_irrefl _ (mem_filter.mp hm).2⟩
  exact (card_lt_card hssub).trans_le (by simpa using ha)

/-- Every `colexInitSegCard n k a` is `k`-uniform (`Set.Sized k`). -/
theorem sized_colexInitSegCard (n k a : ℕ) :
    (colexInitSegCard n k a : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_colexInitSegCard.mp hA).1

/-- Monotonicity of `Finset.colexInitSegCard` in the length parameter `a`. -/
theorem colexInitSegCard_mono {n k a₁ a₂ : ℕ} (h : a₁ ≤ a₂) :
    colexInitSegCard n k a₁ ⊆ colexInitSegCard n k a₂ := fun _ hA ↦ mem_colexInitSegCard.mpr
  ⟨(mem_colexInitSegCard.mp hA).1, (mem_colexInitSegCard.mp hA).2.trans_le h⟩

/-- Every `colexInitSegCard n k a` is a colexicographic initial segment (`Colex.IsInitSeg`). -/
theorem isInitSeg_colexInitSegCard (n k a : ℕ) : Colex.IsInitSeg (colexInitSegCard n k a) k := by
  refine ⟨sized_colexInitSegCard n k a, fun A B hA ⟨hBA, hB⟩ ↦ ?_⟩
  rw [mem_colexInitSegCard] at hA ⊢
  exact ⟨hB, (card_le_card fun C hC ↦ mem_filter.mpr
    ⟨(mem_filter.mp hC).1, (mem_filter.mp hC).2.trans hBA⟩).trans_lt hA.2⟩

private def finLT (N m : ℕ) : Finset (Fin N) := univ.filter fun i : Fin N ↦ i.val < m

private lemma mem_finLT {N m : ℕ} {x : Fin N} : x ∈ finLT N m ↔ x.val < m := by simp [finLT]

private lemma card_finLT (N m : ℕ) : #(finLT N m) = min m N := by
  have hbij : finLT N m = (Finset.univ : Finset (Fin (min m N))).image
      fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m N)⟩ := by
    ext x; simp only [mem_finLT, mem_image, mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun hx ↦ ⟨⟨x.val, lt_min hx x.isLt⟩, rfl⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ lt_of_lt_of_le i.isLt (min_le_left m N)⟩
  rw [hbij, card_image_of_injective _ fun _ _ h ↦ by ext; simpa using congrArg Fin.val h,
    card_univ, Fintype.card_fin]

@[simp] theorem card_colexInitSegCard_eq_min (n k a : ℕ) :
    #(colexInitSegCard n k a) = min a (n.choose k) := by
  set U : Finset (Colex (Finset (Fin n))) := ((univ : Finset (Fin n)).powersetCard k).image toColex
  have hU_card : #U = n.choose k := by
    rw [card_image_of_injective _ (fun _ _ h ↦ toColex.injective h), card_powersetCard,
      card_univ, Fintype.card_fin]
  let f : Fin (n.choose k) ↪o Colex (Finset (Fin n)) := U.orderEmbOfFin hU_card
  have hf_mem : ∀ i, f i ∈ U := U.orderEmbOfFin_mem hU_card
  have hf_surj : ∀ u ∈ U, ∃ i, f i = u := fun u hu ↦ by
    have hu' : u ∈ (U : Set (Colex (Finset (Fin n)))) := hu
    rwa [← U.range_orderEmbOfFin hU_card] at hu'
  have hrank : ∀ i : Fin (n.choose k),
      #{B ∈ (univ : Finset (Fin n)).powersetCard k |
          toColex B < toColex (ofColex (f i))} = i.val := fun i ↦ by
    have heq : {B ∈ (univ : Finset (Fin n)).powersetCard k |
          toColex B < toColex (ofColex (f i))} =
        (finLT (n.choose k) i.val).image fun j ↦ ofColex (f j) := by
      ext B; simp only [mem_filter, mem_powersetCard_univ, mem_image, mem_finLT]
      constructor
      · rintro ⟨hBk, hlt⟩
        obtain ⟨j, hj⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hBk))
        exact ⟨j, f.lt_iff_lt.mp (by rw [toColex_ofColex, ← hj] at hlt; exact hlt), by rw [hj]; rfl⟩
      · rintro ⟨j, hji, rfl⟩; rcases mem_image.mp (hf_mem j) with ⟨C, hCk, hCeq⟩
        have hC : ofColex (f j) = C := by rw [← hCeq]; rfl
        rw [hC]; exact ⟨mem_powersetCard_univ.mp hCk,
          by rw [toColex_ofColex, hCeq]; exact f.lt_iff_lt.mpr hji⟩
    rw [heq, card_image_of_injective _ fun j₁ j₂ h ↦
      f.injective (by simpa using congrArg toColex h), card_finLT, min_eq_left i.isLt.le]
  have himg : colexInitSegCard n k a =
      (finLT (n.choose k) a).image fun i ↦ ofColex (f i) := by
    ext A; simp only [mem_colexInitSegCard, mem_image, mem_finLT]
    constructor
    · rintro ⟨hAk, hlt⟩
      obtain ⟨i, hi⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hAk))
      have hA : ofColex (f i) = A := by rw [hi]; rfl
      exact ⟨i, by rw [← hrank i, hA]; exact hlt, hA⟩
    · rintro ⟨i, hia, rfl⟩; rcases mem_image.mp (hf_mem i) with ⟨C, hCk, hCeq⟩
      exact ⟨by rw [← hCeq]; exact mem_powersetCard_univ.mp hCk, (hrank i).trans_lt hia⟩
  rw [himg, card_image_of_injective _ fun i j h ↦ f.injective (by simpa using congrArg toColex h),
    card_finLT]

/-- When `a ≤ n.choose k`, `#(colexInitSegCard n k a) = a`. -/
theorem card_colexInitSegCard {n k a : ℕ} (ha : a ≤ n.choose k) :
    #(colexInitSegCard n k a) = a := by rw [card_colexInitSegCard_eq_min, min_eq_left ha]

/-- Any `Colex.IsInitSeg 𝒞 k` on `Fin n` coincides with `colexInitSegCard n k #𝒞`. -/
theorem colexInitSegCard_eq_of_isInitSeg {n k : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : Colex.IsInitSeg 𝒞 k) : 𝒞 = colexInitSegCard n k #𝒞 := by
  have hle : #𝒞 ≤ n.choose k := by simpa [Fintype.card_fin] using h𝒞.1.card_le
  have hcard : #𝒞 = #(colexInitSegCard n k #𝒞) := (card_colexInitSegCard hle).symm
  exact (h𝒞.total (isInitSeg_colexInitSegCard n k #𝒞)).elim
    (fun h ↦ eq_of_subset_of_card_le h hcard.ge)
    (fun h ↦ (eq_of_subset_of_card_le h hcard.le).symm)

private lemma card_initSeg_eq {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    #(Colex.initSeg S) = (S.max' hS).val.choose #S + #(Colex.initSeg (S.erase (S.max' hS))) := by
  set m := S.max' hS
  let A₀ := (Colex.initSeg S).filter fun T ↦ m ∉ T
  let A₁ := (Colex.initSeg S).filter fun T ↦ m ∈ T
  have hpart : A₀ ∪ A₁ = Colex.initSeg S := by
    ext T; simp only [A₀, A₁, mem_union, mem_filter]; tauto
  have hdisj : Disjoint A₀ A₁ :=
    disjoint_left.mpr fun T h0 h1 ↦ (mem_filter.mp h0).2 (mem_filter.mp h1).2
  have hA₀ : A₀ = (finLT n m.val).powersetCard #S := by
    ext T; simp only [A₀, mem_filter, Colex.mem_initSeg, mem_powersetCard, subset_iff, mem_finLT]
    refine ⟨fun ⟨⟨hST, hTS⟩, hmT⟩ ↦ ⟨fun x hx ↦ lt_of_le_of_ne
      (Colex.forall_le_mono hTS (fun b hb ↦ le_max' S b hb) x hx)
      fun hxm ↦ hmT (Fin.ext hxm ▸ hx), hST.symm⟩, fun ⟨hTm, hTS⟩ ↦ ?_⟩
    have hmT : m ∉ T := fun hm ↦ lt_irrefl m.val (hTm hm)
    exact ⟨⟨hTS.symm, (Colex.lt_iff_exists_forall_lt.mpr
      ⟨m, max'_mem S hS, hmT, fun b hb _ ↦ Fin.lt_def.mpr (hTm hb)⟩).le⟩, hmT⟩
  have hA₀_card : #A₀ = m.val.choose #S := by
    rw [hA₀, card_powersetCard, card_finLT, min_eq_left m.isLt.le]
  have hA₁_card : #A₁ = #(Colex.initSeg (S.erase m)) := by
    refine card_bij (fun T _ ↦ T.erase m) (fun T hT ↦ ?_)
      (fun T₁ hT₁ T₂ hT₂ h ↦ by rw [← insert_erase (mem_filter.mp hT₁).2,
        ← insert_erase (mem_filter.mp hT₂).2, h]) (fun U hU ↦ ?_)
    · obtain ⟨hTinit, hmT⟩ := mem_filter.mp hT; obtain ⟨hST, hTS⟩ := Colex.mem_initSeg.mp hTinit
      rw [Colex.mem_initSeg, card_erase_of_mem (max'_mem S hS), card_erase_of_mem hmT, hST]
      exact ⟨rfl, by rwa [← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase,
        Colex.toColex_sdiff_le_toColex_sdiff (singleton_subset_iff.mpr hmT)
          (singleton_subset_iff.mpr (max'_mem S hS))]⟩
    · obtain ⟨hSU, hUS⟩ := Colex.mem_initSeg.mp hU
      have hmU : m ∉ U := fun hm ↦ lt_irrefl m (Colex.forall_lt_mono hUS (fun b hb ↦ by
        obtain ⟨hne, hbS⟩ := mem_erase.mp hb; exact lt_of_le_of_ne (le_max' S b hbS) hne) m hm)
      refine ⟨insert m U, mem_filter.mpr ⟨Colex.mem_initSeg.mpr ⟨?_, ?_⟩, mem_insert_self m U⟩,
        erase_insert hmU⟩
      · rw [card_insert_of_notMem hmU, ← hSU, card_erase_add_one (max'_mem S hS)]
      · rw [← Colex.toColex_sdiff_le_toColex_sdiff (u := {m}) (singleton_subset_iff.mpr
          (mem_insert_self m U)) (singleton_subset_iff.mpr (max'_mem S hS)),
          sdiff_singleton_eq_erase, erase_insert hmU, sdiff_singleton_eq_erase]; exact hUS
  rw [← hpart, card_union_of_disjoint hdisj, hA₀_card, hA₁_card]

private def finEmbed {m n : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, fun _ _ h ↦ by ext; simpa using congrArg Fin.val h⟩

private lemma card_initSeg_map {m n : ℕ} (hmn : m ≤ n) (T : Finset (Fin m)) :
    #(Colex.initSeg (T.map (finEmbed hmn))) = #(Colex.initSeg T) := by
  have hemb_mono : StrictMono (finEmbed hmn) := fun _ _ h ↦ h
  have himg : Colex.initSeg (T.map (finEmbed hmn)) =
      (Colex.initSeg T).image (Finset.map (finEmbed hmn)) := by
    ext U; simp only [Colex.mem_initSeg, mem_image]
    constructor; swap
    · rintro ⟨U', ⟨hcard, hUT⟩, rfl⟩; exact ⟨by rw [card_map, card_map, hcard],
        by rwa [map_eq_image, map_eq_image, Colex.toColex_image_le_toColex_image hemb_mono]⟩
    rintro ⟨hcard, hUT⟩
    have hUlt : ∀ x ∈ U, x.val < m := fun x hx ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hm_lt
      · exact x.isLt
      · refine Colex.forall_lt_mono (a := (⟨m, hm_lt⟩ : Fin n)) hUT (fun b hb ↦ ?_) x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hb; exact i.isLt
    let U' : Finset (Fin m) := univ.filter fun i : Fin m ↦ finEmbed hmn i ∈ U
    have hUU' : U'.map (finEmbed hmn) = U := by
      ext x; simp only [mem_map, U', mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hx ↦
        ⟨⟨x.val, hUlt x hx⟩, (show finEmbed hmn ⟨x.val, hUlt x hx⟩ = x by ext; rfl).symm ▸ hx,
          by ext; rfl⟩⟩
    refine ⟨U', ⟨by rw [card_map, ← hUU', card_map] at hcard; exact hcard, ?_⟩, hUU'⟩
    rw [← hUU', map_eq_image, map_eq_image, Colex.toColex_image_le_toColex_image hemb_mono] at hUT
    exact hUT
  rw [himg, card_image_of_injective _ (map_injective (finEmbed hmn))]

private lemma shadow_powersetCard_finLT {n m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hmn : m ≤ n) :
    ∂ ((finLT n m).powersetCard k) = (finLT n m).powersetCard (k - 1) := by
  have hcard : #(finLT n m) = m := (card_finLT n m).trans (min_eq_left hmn)
  ext B; rw [mem_shadow_iff_insert_mem, mem_powersetCard]
  refine ⟨fun ⟨a, haB, haM⟩ ↦ ?_, fun ⟨hBM, hBcard⟩ ↦ ?_⟩
  · rw [mem_powersetCard] at haM
    exact ⟨(subset_insert a B).trans haM.1, by have := card_insert_of_notMem haB; omega⟩
  · obtain ⟨a, ha⟩ :=
      card_pos.mp (by rw [card_sdiff_of_subset hBM, hcard]; omega : 0 < #(finLT n m \ B))
    rw [mem_sdiff] at ha; exact ⟨a, ha.2, mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨ha.1, hBM⟩, by rw [card_insert_of_notMem ha.2]; omega⟩⟩

private lemma isInitSeg_powersetCard_finLT {n m k : ℕ} :
    Colex.IsInitSeg ((finLT n m).powersetCard k) k := by
  refine ⟨Set.sized_powersetCard _ _, fun A B hA ⟨hBA, hBcard⟩ ↦ ?_⟩
  rw [mem_powersetCard] at hA ⊢; refine ⟨fun x hx ↦ mem_finLT.mpr ?_, hBcard⟩
  have hcolex := (Colex.toColex_image_le_toColex_image Fin.val_strictMono).mpr hBA.le
  refine Colex.forall_lt_mono hcolex ?_ x.val (mem_image_of_mem _ hx)
  intro y hy; obtain ⟨z, hz, rfl⟩ := mem_image.mp hy; exact mem_finLT.mp (hA.1 hz)

/-- Exact shadow cardinality of a colexicographic initial segment on `Fin n`: for `1 ≤ k` and
`a ≤ n.choose k`, `#(∂ (colexInitSegCard n k a)) = Nat.kruskalKatonaLowerShadow k a`. -/
theorem card_shadow_colexInitSegCard :
    ∀ {k n a : ℕ}, 1 ≤ k → a ≤ n.choose k →
      #(∂ (colexInitSegCard n k a)) = Nat.kruskalKatonaLowerShadow k a
  | 0, _, _, hk, _ => by omega
  | 1, n, a, _, ha => by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos; · simp
    have han : a ≤ n := by simpa using ha
    have hcardS : #(finLT n a) = a := (card_finLT n a).trans (min_eq_left han)
    have h𝒞 : (finLT n a).powersetCard 1 = colexInitSegCard n 1 a := by
      rw [colexInitSegCard_eq_of_isInitSeg isInitSeg_powersetCard_finLT, card_powersetCard,
        hcardS, Nat.choose_one_right]
    rw [← h𝒞, shadow_powersetCard_finLT le_rfl ha_pos han, card_powersetCard, Nat.sub_self,
      Nat.choose_zero_right, Nat.kruskalKatonaLowerShadow_one ha_pos]
  | k' + 2, n, a, _, ha => by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos; · simp
    obtain ⟨m, r, hm_ge, hr_lt, ha_eq⟩ :=
      Nat.exists_choose_add_eq_of_pos (k := k' + 1) (by omega) ha_pos
    rw [show k' + 1 + 1 = k' + 2 by omega] at hm_ge ha_eq
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [add_zero] at ha_eq
      have hmn : m ≤ n := by
        by_contra! hgt; rcases lt_or_ge n (k' + 2) with hlt | hle
        · have := Nat.choose_eq_zero_of_lt hlt; have := Nat.choose_pos hm_ge; omega
        · have hinc : n.choose (k' + 2) < (n + 1).choose (k' + 2) := by
            rw [Nat.choose_succ_succ']; exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
          have := Nat.choose_le_choose (k' + 2) (show n + 1 ≤ m by omega); omega
      have hcardS : #(finLT n m) = m := (card_finLT n m).trans (min_eq_left hmn)
      have h𝒞 : (finLT n m).powersetCard (k' + 2) = colexInitSegCard n (k' + 2) a := by
        rw [colexInitSegCard_eq_of_isInitSeg isInitSeg_powersetCard_finLT, card_powersetCard,
          hcardS, ha_eq]
      rw [← h𝒞, shadow_powersetCard_finLT (by omega) hm_ge hmn, card_powersetCard, hcardS,
        ha_eq, Nat.kruskalKatonaLowerShadow_choose (by omega) hm_ge]
    · have hm_lt_n : m < n := by by_contra! hge; have := Nat.choose_le_choose (k' + 2) hge; omega
      have ih := card_shadow_colexInitSegCard (k := k' + 1) (n := m) (a := r) (by omega) hr_lt.le
      have h𝒞'_ne : (colexInitSegCard m (k' + 1) r).Nonempty := by
        rw [← card_pos, card_colexInitSegCard hr_lt.le]; exact hr_pos
      obtain ⟨S', hS'_card, hS'_eq⟩ :=
        (isInitSeg_colexInitSegCard m (k' + 1) r).exists_initSeg h𝒞'_ne
      have hS'_init_card : #(Colex.initSeg S') = r := by
        rw [← hS'_eq, card_colexInitSegCard hr_lt.le]
      let emb := finEmbed hm_lt_n.le; let xm : Fin n := ⟨m, hm_lt_n⟩
      have hxm_not : xm ∉ S'.map emb := fun h ↦ by
        obtain ⟨i, _, hi⟩ := mem_map.mp h; exact i.isLt.ne (congrArg Fin.val hi)
      let S : Finset (Fin n) := insert xm (S'.map emb)
      have hS_ne : S.Nonempty := ⟨xm, mem_insert_self _ _⟩
      have hS_card : #S = k' + 2 := by rw [card_insert_of_notMem hxm_not, card_map, hS'_card]
      have hS_max : S.max' hS_ne = xm := le_antisymm (max'_le _ _ _ fun y hy ↦
        (mem_insert.mp hy).elim (fun h ↦ h.le) fun hy' ↦ by
          obtain ⟨i, _, rfl⟩ := mem_map.mp hy'; exact Fin.le_def.mpr i.isLt.le)
        (le_max' _ _ (mem_insert_self _ _))
      have h𝒞_eq : Colex.initSeg S = colexInitSegCard n (k' + 2) a := by
        have hi := Colex.isInitSeg_initSeg (s := S); rw [hS_card] at hi
        rw [colexInitSegCard_eq_of_isInitSeg hi, card_initSeg_eq hS_ne, hS_max, hS_card,
          erase_insert hxm_not, card_initSeg_map hm_lt_n.le S', hS'_init_card, ha_eq]
      have hS'_ne : S'.Nonempty := by rw [← card_pos, hS'_card]; omega
      let minS' := S'.min' hS'_ne; have hmin_lt : emb minS' < xm := Fin.lt_def.mpr minS'.isLt
      have hS_min : S.min' hS_ne = emb minS' := le_antisymm
        (min'_le _ _ (mem_insert_of_mem (mem_map_of_mem _ (min'_mem _ _))))
        (le_min' _ _ _ fun y hy ↦ (mem_insert.mp hy).elim (fun h ↦ h ▸ hmin_lt.le) fun hy' ↦ by
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hy'
          exact Fin.le_def.mpr (Fin.le_def.mp (min'_le S' i hi)))
      let S₁ := S.erase (S.min' hS_ne)
      have hxm_S₁ : xm ∈ S₁ := mem_erase.mpr ⟨hS_min ▸ hmin_lt.ne', mem_insert_self _ _⟩
      have hS₁_ne : S₁.Nonempty := ⟨xm, hxm_S₁⟩
      have hS₁_max : S₁.max' hS₁_ne = xm := le_antisymm
        (max'_le _ _ _ fun y hy ↦ hS_max ▸ le_max' S y (mem_of_mem_erase hy)) (le_max' _ _ hxm_S₁)
      have hS₁_card : #S₁ = k' + 1 := by rw [card_erase_of_mem (min'_mem _ _), hS_card]; rfl
      have hS₁_erase : S₁.erase xm = (S'.erase minS').map emb := by
        dsimp only [S₁]; rw [hS_min, erase_right_comm, erase_insert hxm_not, map_erase]
      rw [← h𝒞_eq, Colex.shadow_initSeg hS_ne]
      change #(Colex.initSeg S₁) = Nat.kruskalKatonaLowerShadow (k' + 2) a
      rw [card_initSeg_eq hS₁_ne, hS₁_max, hS₁_card, hS₁_erase, card_initSeg_map hm_lt_n.le,
        ← Colex.shadow_initSeg hS'_ne, ← hS'_eq, ih, ha_eq,
        Nat.kruskalKatonaLowerShadow_choose_add (by omega) hm_ge hr_lt]

/-- **Shadow-cascade subset equivalence on `Fin n`**: for `1 ≤ k`, if `b ≤ a^(k)`, then
`∂ (colexInitSegCard n (k + 1) b) ⊆ colexInitSegCard n k a`. -/
theorem shadow_colexInitSegCard_subset {n k a b : ℕ} (hk : 1 ≤ k)
    (hb : b ≤ Nat.kruskalKatonaUpperShadow k a) :
    ∂ (colexInitSegCard n (k + 1) b) ⊆ colexInitSegCard n k a := by
  by_cases ha : a ≤ n.choose k
  · have hb_le : b ≤ n.choose (k + 1) := hb.trans (Nat.kruskalKatonaUpperShadow_le_choose hk ha)
    have hsh_card : #(∂ (colexInitSegCard n (k + 1) b)) ≤ #(colexInitSegCard n k a) := by
      rw [card_shadow_colexInitSegCard (by omega) hb_le, card_colexInitSegCard ha]
      exact (Nat.kruskalKatonaLowerShadow_le_iff_le_kruskalKatonaUpperShadow hk).mpr hb
    have hsh_init : Colex.IsInitSeg (∂ (colexInitSegCard n (k + 1) b)) k := by
      simpa using (isInitSeg_colexInitSegCard n (k + 1) b).shadow
    exact (hsh_init.total (isInitSeg_colexInitSegCard n k a)).elim id
      fun hsup ↦ (eq_of_subset_of_card_le hsup hsh_card).superset
  · rw [colexInitSegCard_eq_powersetCard_of_le (Nat.le_of_not_ge ha)]
    exact fun t ht ↦ mem_powersetCard_univ.mpr ((sized_colexInitSegCard n (k + 1) b).shadow ht)

/-- **Kruskal–Katona upper shadow theorem on `Fin n`**: for `1 ≤ k`, if `𝒜` is `(k + 1)`-uniform
and `#(∂ 𝒜) ≤ a`, then `#𝒜 ≤ Nat.kruskalKatonaUpperShadow k a`. -/
theorem card_le_kruskalKatonaUpperShadow_of_card_shadow_le {n k a : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (hk : 1 ≤ k)
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized (k + 1)) (hsh : #(∂ 𝒜) ≤ a) :
    #𝒜 ≤ Nat.kruskalKatonaUpperShadow k a := by
  have hle : #𝒜 ≤ n.choose (k + 1) := by simpa [Fintype.card_fin] using h𝒜.card_le
  have hkk := Finset.kruskal_katona h𝒜 (card_colexInitSegCard hle).le
    (isInitSeg_colexInitSegCard n (k + 1) #𝒜)
  rw [card_shadow_colexInitSegCard (by omega) hle] at hkk
  exact (Nat.kruskalKatonaLowerShadow_le_iff_le_kruskalKatonaUpperShadow hk).mp (hkk.trans hsh)

end ColexInitSegCard

end Finset

/-! ### 3. Local LYM and Kruskal–Katona Theorem for `LowerSet (Finset (Fin n))` -/

namespace LowerSet

section LocalLYM

private lemma shadow_facesOfCard_subset {V : Type*} [Fintype V] [DecidableEq V]
    (Δ : LowerSet (Finset V)) (j : ℕ) : ∂ (Δ.facesOfCard (j + 1)) ⊆ Δ.facesOfCard j := by
  intro σ hσ; obtain ⟨a, haσ, haΔ⟩ := Finset.mem_shadow_iff_insert_mem.mp hσ
  rw [mem_facesOfCard] at haΔ ⊢
  refine ⟨Δ.lower (Finset.subset_insert a σ) haΔ.1, ?_⟩
  rw [Finset.card_insert_of_notMem haσ] at haΔ; omega

/-- Downward multiplicative local LYM inequality on `LowerSet.faceCount`: for
`Δ : LowerSet (Finset (Fin n))` and `j < n`,
`(j + 1) * Δ.faceCount (j + 1) ≤ (n - j) * Δ.faceCount j`. -/
theorem local_lym_faceCount_mul {n j : ℕ} (Δ : LowerSet (Finset (Fin n))) (hj : j < n) :
    (j + 1) * Δ.faceCount (j + 1) ≤ (n - j) * Δ.faceCount j := by
  have hlym := Finset.local_lubell_yamamoto_meshalkin_inequality_mul
    (α := Fin n) (r := j + 1) (𝒜 := Δ.facesOfCard (j + 1))
    fun σ hσ ↦ (mem_facesOfCard.mp (Finset.mem_coe.mp hσ)).2
  rw [Fintype.card_fin, show n - (j + 1) + 1 = n - j by omega, ← faceCount_def] at hlym
  have hsh : (∂ (Δ.facesOfCard (j + 1))).card ≤ Δ.faceCount j := by
    rw [faceCount_def]; exact Finset.card_le_card (shadow_facesOfCard_subset Δ j)
  calc (j + 1) * Δ.faceCount (j + 1) = Δ.faceCount (j + 1) * (j + 1) := Nat.mul_comm _ _
    _ ≤ (∂ (Δ.facesOfCard (j + 1))).card * (n - j) := hlym
    _ ≤ Δ.faceCount j * (n - j) := Nat.mul_le_mul_right _ hsh
    _ = (n - j) * Δ.faceCount j := Nat.mul_comm _ _

/-- Normalized downward local LYM inequality on `LowerSet.faceCount`: in any strictly ordered
semifield `𝕜`, for `j < n`,
`(Δ.faceCount (j + 1) : 𝕜) / n.choose (j + 1) ≤ (Δ.faceCount j : 𝕜) / n.choose j`. -/
theorem local_lym_faceCount_div {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n j : ℕ} (Δ : LowerSet (Finset (Fin n))) (hj : j < n) :
    (Δ.faceCount (j + 1) : 𝕜) / n.choose (j + 1) ≤ (Δ.faceCount j : 𝕜) / n.choose j := by
  have hlym := Finset.local_lubell_yamamoto_meshalkin_inequality_div
    (𝕜 := 𝕜) (α := Fin n) (r := j + 1) (𝒜 := Δ.facesOfCard (j + 1)) (Nat.succ_ne_zero j)
    fun σ hσ ↦ (mem_facesOfCard.mp (Finset.mem_coe.mp hσ)).2
  rw [Fintype.card_fin, Nat.add_sub_cancel, ← faceCount_def] at hlym
  have hpos : (0 : 𝕜) < n.choose j := by exact_mod_cast Nat.choose_pos hj.le
  refine hlym.trans (div_le_div_of_nonneg_right ?_ hpos.le)
  exact_mod_cast (by rw [faceCount_def]; exact Finset.card_le_card (shadow_facesOfCard_subset Δ j))

end LocalLYM

section KruskalKatonaTheorem

/-- The Kruskal–Katona cascade compatibility conditions for a face-count sequence `h : ℕ → ℕ`
on `Fin n`: `h 0 = 1`, `h 1 ≤ n`, and `h (j + 1) ≤ (h j)^(j)` for all `1 ≤ j < n`. -/
def isKruskalKatonaSeq (n : ℕ) (h : ℕ → ℕ) : Prop :=
  h 0 = 1 ∧ h 1 ≤ n ∧ ∀ j, 1 ≤ j → j < n → h (j + 1) ≤ Nat.kruskalKatonaUpperShadow j (h j)

/-- Definitional unfolding of `LowerSet.isKruskalKatonaSeq`. -/
theorem isKruskalKatonaSeq_def (n : ℕ) (h : ℕ → ℕ) :
    isKruskalKatonaSeq n h = (h 0 = 1 ∧ h 1 ≤ n ∧
      ∀ j, 1 ≤ j → j < n → h (j + 1) ≤ Nat.kruskalKatonaUpperShadow j (h j)) := rfl

@[simp, grind =] theorem isKruskalKatonaSeq_iff {n : ℕ} {h : ℕ → ℕ} :
    isKruskalKatonaSeq n h ↔ (h 0 = 1 ∧ h 1 ≤ n ∧
      ∀ j, 1 ≤ j → j < n → h (j + 1) ≤ Nat.kruskalKatonaUpperShadow j (h j)) := Iff.rfl

private lemma le_choose_of_isKruskalKatonaSeq {n : ℕ} {h : ℕ → ℕ}
    (hh : isKruskalKatonaSeq n h) : ∀ j ≤ n, h j ≤ n.choose j
  | 0, _ => by simp [hh.1]
  | 1, _ => by simpa using hh.2.1
  | j' + 2, hj => (hh.2.2 (j' + 1) (by omega) (by omega)).trans
    (Nat.kruskalKatonaUpperShadow_le_choose (by omega)
      (le_choose_of_isKruskalKatonaSeq hh (j' + 1) (by omega)))

private lemma shadow_colexInitSegCard_of_isKruskalKatonaSeq {n : ℕ} {h : ℕ → ℕ}
    (hh : isKruskalKatonaSeq n h) {j : ℕ} (hj : j < n) :
    ∂ (Finset.colexInitSegCard n (j + 1) (h (j + 1))) ⊆ Finset.colexInitSegCard n j (h j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · intro σ hσ
    have hσ_empty : σ = ∅ :=
      Finset.card_eq_zero.mp ((Finset.sized_colexInitSegCard n 1 (h 1)).shadow hσ)
    subst hσ_empty; rw [Finset.mem_colexInitSegCard, hh.1]; exact ⟨rfl, by simp⟩
  · exact Finset.shadow_colexInitSegCard_subset hj_pos (hh.2.2 j hj_pos hj)

private lemma mem_colex_tower_of_subset {n : ℕ} {h : ℕ → ℕ} (hh : isKruskalKatonaSeq n h) :
    ∀ (d : ℕ) {σ τ : Finset (Fin n)},
      σ.card ≤ n → σ ∈ Finset.colexInitSegCard n σ.card (h σ.card) →
      τ ⊆ σ → σ.card - τ.card = d → τ ∈ Finset.colexInitSegCard n τ.card (h τ.card)
  | 0, σ, τ, _, hσ, hτσ, hd => (Finset.eq_of_subset_of_card_le hτσ (by omega)) ▸ hσ
  | d + 1, σ, τ, hσn, hσ, hτσ, hd => by
    obtain ⟨x, hxσ, hxτ⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, fun heq ↦ by subst heq; omega⟩)
    have hcard_σ : 1 ≤ σ.card := Finset.card_pos.mpr ⟨x, hxσ⟩
    set j := σ.card - 1
    have herase_sh : σ.erase x ∈ ∂ (Finset.colexInitSegCard n (j + 1) (h (j + 1))) := by
      rw [Finset.mem_shadow_iff_insert_mem]
      exact ⟨x, Finset.notMem_erase x σ,
        by rw [Finset.insert_erase hxσ, Nat.sub_add_cancel hcard_σ]; exact hσ⟩
    have herase_mem := shadow_colexInitSegCard_of_isKruskalKatonaSeq hh (by omega) herase_sh
    rw [show j = (σ.erase x).card by rw [Finset.card_erase_of_mem hxσ]] at herase_mem
    exact mem_colex_tower_of_subset hh d (by rw [Finset.card_erase_of_mem hxσ]; omega)
      herase_mem (Finset.subset_erase.mpr ⟨hτσ, hxτ⟩)
      (by rw [Finset.card_erase_of_mem hxσ]; omega)

/-- **Kruskal–Katona theorem for `LowerSet (Finset (Fin n))`**: for `1 ≤ n`, a sequence `h : ℕ → ℕ`
is realized as `(Δ.faceCount 0, …, Δ.faceCount n)` by a nonempty downward-closed family
`Δ : LowerSet (Finset (Fin n))` if and only if `LowerSet.isKruskalKatonaSeq n h`. -/
theorem exists_faceCount_eq_iff {n : ℕ} (hn : 1 ≤ n) {h : ℕ → ℕ} :
    (∃ Δ : LowerSet (Finset (Fin n)), Δ ≠ ⊥ ∧ ∀ j ≤ n, Δ.faceCount j = h j) ↔
      isKruskalKatonaSeq n h := by
  constructor
  · rintro ⟨Δ, hΔ, hh⟩
    refine ⟨(hh 0 (Nat.zero_le n)).symm.trans (faceCount_zero_of_ne_bot hΔ), ?_, fun j hj₁ hjn ↦ ?_⟩
    · rw [← hh 1 hn, faceCount_def]
      calc (Δ.facesOfCard 1).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard 1).card :=
            Finset.card_le_card fun σ hσ ↦
              Finset.mem_powersetCard_univ.mpr (mem_facesOfCard.mp hσ).2
        _ = n := by simp
    · have h𝒜 : (Δ.facesOfCard (j + 1) : Set (Finset (Fin n))).Sized (j + 1) :=
        fun σ hσ ↦ (mem_facesOfCard.mp (Finset.mem_coe.mp hσ)).2
      have hsh : (∂ (Δ.facesOfCard (j + 1))).card ≤ h j := by
        rw [← hh j (by omega), faceCount_def]
        exact Finset.card_le_card (shadow_facesOfCard_subset Δ j)
      have hkk := Finset.card_le_kruskalKatonaUpperShadow_of_card_shadow_le hj₁ h𝒜 hsh
      rwa [← faceCount_def, hh (j + 1) (by omega)] at hkk
  · intro hh
    let carrier : Set (Finset (Fin n)) :=
      {σ : Finset (Fin n) | σ ∈ Finset.colexInitSegCard n σ.card (h σ.card)}
    have hlower : IsLowerSet carrier := fun σ τ hτσ hσ ↦
      mem_colex_tower_of_subset hh (σ.card - τ.card)
        (by simpa [Fintype.card_fin] using σ.card_le_univ) hσ hτσ rfl
    let Δ : LowerSet (Finset (Fin n)) := ⟨carrier, hlower⟩
    have hΔ_ne : Δ ≠ ⊥ := by
      rw [← empty_mem_finset_iff_ne_bot]; change (∅ : Finset (Fin n)) ∈ carrier
      simp [carrier, hh.1]
    refine ⟨Δ, hΔ_ne, fun j hj ↦ ?_⟩
    have hfaces : Δ.facesOfCard j = Finset.colexInitSegCard n j (h j) := by
      ext σ; rw [mem_facesOfCard]
      exact ⟨fun ⟨hσΔ, hσj⟩ ↦ by change σ ∈ carrier at hσΔ; simpa [carrier, hσj] using hσΔ,
        fun hσ ↦ let hσj : σ.card = j := (Finset.sized_colexInitSegCard n j (h j)) hσ
          ⟨show σ ∈ carrier by simpa [carrier, hσj] using hσ, hσj⟩⟩
    have hle := le_choose_of_isKruskalKatonaSeq hh j hj
    rw [faceCount_def, hfaces, Finset.card_colexInitSegCard hle]

end KruskalKatonaTheorem

section FinThreeWitnesses

/-- Positive Kruskal–Katona witness on `Fin 3`: `LowerSet.Iio Finset.univ` is nonempty and
realizes `(1, 3, 3, 0)`. -/
theorem exists_faceCount_eq_pos_fin_three :
    ∃ Δ : LowerSet (Finset (Fin 3)), Δ ≠ ⊥ ∧
      Δ.faceCount 0 = 1 ∧ Δ.faceCount 1 = 3 ∧ Δ.faceCount 2 = 3 ∧ Δ.faceCount 3 = 0 := by
  refine ⟨LowerSet.Iio Finset.univ, empty_mem_finset_iff_ne_bot.mp
    (LowerSet.mem_Iio_iff.mpr (Finset.empty_ssubset.mpr Finset.univ_nonempty)),
    ?_, ?_, ?_, ?_⟩
  · rw [faceCount_Iio_of_lt (by simp)]; decide
  · rw [faceCount_Iio_of_lt (by simp)]; decide
  · rw [faceCount_Iio_of_lt (by simp)]; decide
  · simpa using faceCount_Iio_self (Finset.univ : Finset (Fin 3))

/-- Negative Kruskal–Katona witness on `Fin 3`: `(1, 3, 2, 2)` is not realized by any
`Δ : LowerSet (Finset (Fin 3))`, since `2 > 2^(2) = 0`. -/
theorem not_exists_faceCount_eq_neg_fin_three :
    ¬ ∃ Δ : LowerSet (Finset (Fin 3)),
      Δ.faceCount 0 = 1 ∧ Δ.faceCount 1 = 3 ∧ Δ.faceCount 2 = 2 ∧ Δ.faceCount 3 = 2 := by
  rintro ⟨Δ, h0, h1, h2, h3⟩
  let seq : ℕ → ℕ := fun j ↦ match j with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 2 | _ => 0
  have hseq : isKruskalKatonaSeq 3 seq := (exists_faceCount_eq_iff (by omega)).mp
    ⟨Δ, faceCount_zero_eq_one_iff.mp h0, fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> assumption⟩
  have hstep := hseq.2.2 2 (by omega) (by omega)
  have hcas : Nat.cascadeExp 2 2 = [(2, 2), (1, 1)] := by
    simpa using Nat.cascadeExp_choose_add (k := 1) (m := 2) (r := 1)
      (by omega) (by omega) (by decide)
  have hup : Nat.kruskalKatonaUpperShadow 2 2 = 0 := by
    simp [Nat.kruskalKatonaUpperShadow_def, hcas]
  simp [seq, hup] at hstep

end FinThreeWitnesses

end LowerSet
