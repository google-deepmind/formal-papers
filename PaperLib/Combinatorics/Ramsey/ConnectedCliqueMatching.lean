module

public import PaperLib.Combinatorics.Ramsey.CliqueMatching
public import PaperLib.Combinatorics.Ramsey.CliquePacking
public import PaperLib.Combinatorics.Ramsey.ConnectedExtremal

import PaperLib.Combinatorics.Ramsey.ExactValues
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Connected-Extension Clique-Matching Ramsey Numbers (Roberts' Theorem)

This module establishes the diagonal Ramsey lower bound `SimpleGraph.le_cliqueRamsey_diag`,
vertex-shift matching-extraction bounds for `SimpleGraph.matchingCliqueBound`, and Barnaby
Roberts' (2017) theorem determining the exact two-color connected Ramsey number of uniform disjoint
clique unions $n K_r$ for $r \ge 4$ and $n \ge R(r, r)$:
$$R_2\bigl(c(n K_r)\bigr) = (r^2 - r + 1) n - r + 1.$$

1. **Diagonal lower bound and vertex-shift matching-extraction bounds**:
   `SimpleGraph.le_cliqueRamsey_diag`, closed-form `SimpleGraph.matchingCliqueBound_mul_add` for
   $f^{(r)}_k(r k + u)$, left-monotonicity `SimpleGraph.matchingCliqueBound_mono_left_mul_add`,
   `SimpleGraph.matchingCliqueBound_mul_add_le_right`, $(r - 1)$-sub-shift superadditivity
   `SimpleGraph.matchingCliqueBound_sub_shift_mul_add`, and iterated sum extraction
   `SimpleGraph.sum_matchingCliqueBound_ge_of_mul_add`.
2. **Roberts' theorem**:
   `SimpleGraph.connectedEdgeRamseyNumber₂_cliqueUnion_const` and
   `SimpleGraph.connectedMulticolorRamsey_two_cliqueUnion_const`, together with the
   `[Nontrivial]` threshold separation witness
   `SimpleGraph.exists_nontrivial_connectedCliqueMatching_witness`.

## Main declarations

- `SimpleGraph.le_cliqueRamsey_diag`
- `SimpleGraph.matchingCliqueBound_mul_add`,
  `SimpleGraph.matchingCliqueBound_mono_left_mul_add`,
  `SimpleGraph.matchingCliqueBound_mul_add_le_right`,
  `SimpleGraph.matchingCliqueBound_sub_shift_mul_add`,
  `SimpleGraph.sum_matchingCliqueBound_ge_of_mul_add`
- `SimpleGraph.connectedEdgeRamseyNumber₂_cliqueUnion_const`,
  `SimpleGraph.connectedMulticolorRamsey_two_cliqueUnion_const`,
  `SimpleGraph.exists_nontrivial_connectedCliqueMatching_witness`

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Diagonal Bound `r ≤ R(r, r)` -/

section DiagonalLowerBound

/-- Diagonal clique Ramsey lower bound `r ≤ cliqueRamsey r r` for every `r : ℕ`. -/
theorem le_cliqueRamsey_diag : ∀ r : ℕ, r ≤ cliqueRamsey r r
  | 0 => Nat.zero_le _
  | 1 => by simp [cliqueRamsey_one_left]
  | r + 2 => by
    by_contra! hlt
    have hram : (⊤ : SimpleGraph (Fin (r + 1))).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin (r + 2))) (⊤ : SimpleGraph (Fin (r + 2))) :=
      cliqueRamsey_le_iff.mp (Nat.le_of_lt_succ (by omega))
    have hle : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin (r + 2)))
        (⊤ : SimpleGraph (Fin (r + 2))) ≤ Nat.card (Fin (r + 1)) := by
      rw [← cliqueRamsey_def, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact cliqueRamsey_le_iff.mpr
        (by rw [← cliqueRamsey_le_iff]; exact cliqueRamsey_le_iff.mpr hram)
    rcases isContained_or_compl_of_edgeRamseyNumber₂_le
        (G := (⊤ : SimpleGraph (Fin (r + 1)))) hle with h1 | h2
    · obtain ⟨c⟩ := h1
      have hc := Fintype.card_le_of_injective c c.injective
      simp only [Fintype.card_fin] at hc
      omega
    · obtain ⟨c⟩ := h2
      have hadj : (⊤ : SimpleGraph (Fin (r + 1)))ᶜ.Adj (c 0) (c 1) :=
        c.toHom.map_adj (by simp)
      simp at hadj

end DiagonalLowerBound

/-! ### 2. Shifted Matching-Extraction Estimates -/

section MatchingShiftBounds

/-- Closed-form expression for `matchingCliqueBound r k (r * k + u)` when `1 ≤ r`. -/
theorem matchingCliqueBound_mul_add {r k u : ℕ} (hr : 1 ≤ r) :
    matchingCliqueBound r k (r * k + u) =
      if u ≤ r - 1 then 0 else if u ≤ r + k then u - (r - 1) else (u + k - r + 2) / 2 := by
  have hr1 : r * (k + 1) = r * k + r := by ring
  have hmul : (r - 1) * (k + 1) + (k + 1) = r * k + r := by
    rw [← Nat.add_one_mul (r - 1) (k + 1), Nat.sub_add_cancel hr, mul_add, mul_one]
  rw [matchingCliqueBound_def, hr1]
  by_cases h1 : u ≤ r - 1
  · simp [h1]
    omega
  · by_cases h2 : u ≤ r + k
    · have hnot : ¬ r * k + u < r * k + r := by omega
      have hle : r * k + u ≤ r * k + r + k := by omega
      simp only [h1, h2, hnot, hle, ↓reduceIte]
      omega
    · have hnot1 : ¬ r * k + u < r * k + r := by omega
      have hnot2 : ¬ r * k + u ≤ r * k + r + k := by omega
      have hnum : r * k + u - (r - 1) * (k + 1) + 1 = u + k - r + 2 := by omega
      simp only [h1, h2, hnot1, hnot2, hnum, ↓reduceIte]

/-- Monotonicity of `matchingCliqueBound r k (r * k + u)` in `k` (`1 ≤ r`). -/
theorem matchingCliqueBound_mono_left_mul_add {r k₁ k₂ u : ℕ} (hr : 1 ≤ r) (hk : k₁ ≤ k₂) :
    matchingCliqueBound r k₁ (r * k₁ + u) ≤ matchingCliqueBound r k₂ (r * k₂ + u) := by
  rw [matchingCliqueBound_mul_add hr, matchingCliqueBound_mul_add hr]
  split_ifs <;> omega

/-- Upper bound `matchingCliqueBound r k (r * k + u) ≤ u` for `2 ≤ r`. -/
theorem matchingCliqueBound_mul_add_le_right {r k u : ℕ} (hr : 2 ≤ r) :
    matchingCliqueBound r k (r * k + u) ≤ u := by
  rw [matchingCliqueBound_mul_add (by omega)]
  split_ifs <;> omega

/-- `(r - 1)`-sub-shift superadditivity of `matchingCliqueBound r k (r * k + ·)` for `2 ≤ r` and
`1 ≤ k`. -/
theorem matchingCliqueBound_sub_shift_mul_add {r k u₁ u₂ : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    matchingCliqueBound r k (r * k + (u₁ + u₂ - (r - 1))) ≤
      matchingCliqueBound r k (r * k + u₁) + matchingCliqueBound r k (r * k + u₂) := by
  rw [matchingCliqueBound_mul_add (by omega), matchingCliqueBound_mul_add (by omega),
    matchingCliqueBound_mul_add (by omega)]
  split_ifs <;> omega

/-- Iterated `(r - 1)`-sub-shift lower bound on a sum of `matchingCliqueBound` values across
`Fin m` (`1 ≤ m`, `2 ≤ r`). -/
theorem sum_matchingCliqueBound_ge_of_mul_add {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    {k u : Fin m → ℕ} {kMin : ℕ} (hkMin : 1 ≤ kMin) (hle : ∀ i, kMin ≤ k i) :
    matchingCliqueBound r kMin (r * kMin + (∑ i, u i - (m - 1) * (r - 1))) ≤
      ∑ i : Fin m, matchingCliqueBound r (k i) (r * k i + u i) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, zero_mul, Nat.sub_zero, Fin.sum_univ_one]
    exact matchingCliqueBound_mono_left_mul_add (by omega) (hle 0)
  | succ m hm ih =>
    have hhead := ih (k := fun i : Fin m ↦ k i.castSucc) (u := fun i : Fin m ↦ u i.castSucc)
      (fun i ↦ hle i.castSucc)
    have hlast := matchingCliqueBound_mono_left_mul_add (r := r) (u := u (Fin.last m))
      (by omega) (hle (Fin.last m))
    have hshift := matchingCliqueBound_sub_shift_mul_add (r := r) (k := kMin)
      (u₁ := (∑ i : Fin m, u i.castSucc) - (m - 1) * (r - 1)) (u₂ := u (Fin.last m)) hr hkMin
    have hmono :
        matchingCliqueBound r kMin
            (r * kMin + (∑ i : Fin (m + 1), u i - m * (r - 1))) ≤
          matchingCliqueBound r kMin
            (r * kMin + ((∑ i : Fin m, u i.castSucc - (m - 1) * (r - 1)) +
              u (Fin.last m) - (r - 1))) := by
      refine matchingCliqueBound_mono (by omega) ?_
      rw [Fin.sum_univ_castSucc]
      have hmul : m * (r - 1) = (m - 1) * (r - 1) + (r - 1) := by
        cases m with | zero => omega | succ m' => simp [Nat.add_mul]
      omega
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    calc matchingCliqueBound r kMin (r * kMin + (∑ i : Fin (m + 1), u i - m * (r - 1)))
        ≤ matchingCliqueBound r kMin
            (r * kMin + ((∑ i : Fin m, u i.castSucc - (m - 1) * (r - 1)) +
              u (Fin.last m) - (r - 1))) := hmono
      _ ≤ matchingCliqueBound r kMin
            (r * kMin + (∑ i : Fin m, u i.castSucc - (m - 1) * (r - 1))) +
            matchingCliqueBound r kMin (r * kMin + u (Fin.last m)) := hshift
      _ ≤ (∑ i : Fin m, matchingCliqueBound r (k i.castSucc) (r * k i.castSucc + u i.castSucc)) +
            matchingCliqueBound r (k (Fin.last m)) (r * k (Fin.last m) + u (Fin.last m)) :=
          Nat.add_le_add hhead hlast
      _ = ∑ i : Fin (m + 1), matchingCliqueBound r (k i) (r * k i + u i) :=
          (Fin.sum_univ_castSucc
            fun i : Fin (m + 1) ↦ matchingCliqueBound r (k i) (r * k i + u i)).symm

end MatchingShiftBounds

/-! ### 3. Partition Merging and Roberts' Theorem -/

section RobertsTheorem

private lemma exists_balanced_part_partition_aux {α : Type*} [DecidableEq α]
    {S₀ : Finset α} {w : α → ℕ} {n r' : ℕ} (hr' : 1 ≤ r')
    (hw_pos : ∀ c ∈ S₀, 1 ≤ w c) :
    ∀ s : ℕ, ∀ P : Fin s → Finset α,
      r' ≤ s →
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      Finset.univ.biUnion P = S₀ →
      (∀ i, (P i).Nonempty) →
      (∀ i, ∑ c ∈ P i, w c ≤ n - 1) →
      ∃ (s' : ℕ) (P' : Fin s' → Finset α),
        r' ≤ s' ∧
        Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) ∧
        Finset.univ.biUnion P' = S₀ ∧
        (∀ i, (P' i).Nonempty) ∧
        (∀ i, 1 ≤ ∑ c ∈ P' i, w c) ∧
        (∀ i, ∑ c ∈ P' i, w c ≤ n - 1) ∧
        Antitone (fun i ↦ ∑ c ∈ P' i, w c) ∧
        (s' = r' ∨ ∀ i j : Fin s', i ≠ j → n ≤ (∑ c ∈ P' i, w c) + (∑ c ∈ P' j, w c)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro P hrs hdisj hunion hne hle
    have hpos : ∀ i : Fin s, 1 ≤ ∑ c ∈ P i, w c := fun i ↦ by
      obtain ⟨c, hc⟩ := hne i
      have hcS : c ∈ S₀ := hunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
      exact (hw_pos c hcS).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc)
    by_cases hdone :
        s = r' ∨ ∀ i j : Fin s, i ≠ j → n ≤ (∑ c ∈ P i, w c) + (∑ c ∈ P j, w c)
    · let sum₀ : Fin s → ℕ := fun i ↦ ∑ c ∈ P i, w c
      let σ : Fin s ≃ Fin s := Tuple.sortDesc sum₀
      let P' : Fin s → Finset α := P ∘ σ
      refine ⟨s, P', hrs, fun i j hij ↦ hdisj (σ.injective.ne hij), ?_,
        fun i ↦ hne (σ i), fun i ↦ hpos (σ i), fun i ↦ hle (σ i),
        Tuple.antitone_sortDesc sum₀, ?_⟩
      · rw [← hunion]
        ext c
        simp only [P', Function.comp_apply, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
      · rcases hdone with rfl | hpair
        · exact Or.inl rfl
        · exact Or.inr fun i j hij ↦ hpair (σ i) (σ j) (σ.injective.ne hij)
    · push Not at hdone
      rcases hdone with ⟨hne_r', ⟨i₀, j₀, hij, hsum_small⟩⟩
      have hrs_lt : r' < s := lt_of_le_of_ne hrs (Ne.symm hne_r')
      let s₁ : ℕ := s - 1
      have hs1_lt : s₁ < s := by omega
      let embFn : Fin s₁ → Fin s := fun k ↦
        if hk : k.val < j₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
      have hemb_inj : Function.Injective embFn := fun a b hEq ↦ by
        have hv := congrArg Fin.val hEq
        dsimp only [embFn] at hv
        by_cases ha : a.val < j₀.val <;> by_cases hb : b.val < j₀.val
        · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext hv
        · simp only [ha, hb, ↓reduceDIte] at hv; omega
        · simp only [ha, hb, ↓reduceDIte] at hv; omega
        · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      let emb : Fin s₁ ↪ Fin s := ⟨embFn, hemb_inj⟩
      have hemb_ne : ∀ k : Fin s₁, emb k ≠ j₀ := fun k h ↦ by
        have hv := congrArg Fin.val h
        change (embFn k).val = j₀.val at hv
        dsimp only [embFn] at hv
        by_cases hk : k.val < j₀.val
        · simp only [hk, ↓reduceDIte] at hv; omega
        · simp only [hk, ↓reduceDIte] at hv; omega
      have hemb_surj : ∀ t : Fin s, t ≠ j₀ → ∃ k : Fin s₁, emb k = t := fun t ht ↦ by
        by_cases hlt : t.val < j₀.val
        · refine ⟨⟨t.val, by omega⟩, Fin.ext ?_⟩
          change (embFn ⟨t.val, by omega⟩).val = t.val
          simp only [embFn, hlt, ↓reduceDIte]
        · refine ⟨⟨t.val - 1, by omega⟩, Fin.ext ?_⟩
          change (embFn ⟨t.val - 1, by omega⟩).val = t.val
          have hgt : j₀.val < t.val := lt_of_le_of_ne (not_lt.mp hlt)
            (fun h ↦ ht (Fin.ext h.symm))
          have hnot : ¬ t.val - 1 < j₀.val := by omega
          simp only [embFn, hnot, ↓reduceDIte]
          omega
      let P₁ : Fin s₁ → Finset α := fun k ↦
        if emb k = i₀ then P i₀ ∪ P j₀ else P (emb k)
      have hdisj₁ : Pairwise (fun k₁ k₂ ↦ Disjoint (P₁ k₁) (P₁ k₂)) := fun k₁ k₂ hk₁₂ ↦ by
        have he_ne : emb k₁ ≠ emb k₂ := emb.injective.ne hk₁₂
        dsimp only [P₁]
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) he_ne
        · exact Finset.disjoint_union_left.mpr
            ⟨hdisj (h1 ▸ he_ne), hdisj (fun h ↦ hemb_ne k₂ h.symm)⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨hdisj (h2 ▸ he_ne), hdisj (fun h ↦ hemb_ne k₁ h)⟩
        · exact hdisj he_ne
      have hunion₁ : Finset.univ.biUnion P₁ = S₀ := by
        rw [← hunion]
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P₁]
        constructor
        · rintro ⟨k, hk⟩
          split_ifs at hk with hki
          · rcases Finset.mem_union.mp hk with hci | hcj
            exacts [⟨i₀, hci⟩, ⟨j₀, hcj⟩]
          · exact ⟨emb k, hk⟩
        · rintro ⟨t, ht⟩
          by_cases hti : t = i₀
          · obtain ⟨k, hk⟩ := hemb_surj i₀ hij
            exact ⟨k, by simp only [hk, ↓reduceIte]; exact Finset.mem_union_left _ (hti ▸ ht)⟩
          · by_cases htj : t = j₀
            · obtain ⟨k, hk⟩ := hemb_surj i₀ hij
              exact ⟨k, by simp only [hk, ↓reduceIte]; exact Finset.mem_union_right _ (htj ▸ ht)⟩
            · obtain ⟨k, hk⟩ := hemb_surj t htj
              exact ⟨k, by rw [hk, ite_eq_right_iff.mpr (fun h ↦ absurd h hti)]; exact ht⟩
      have hne₁ : ∀ k : Fin s₁, (P₁ k).Nonempty := fun k ↦ by
        dsimp only [P₁]
        split_ifs
        · exact (hne i₀).inl
        · exact hne (emb k)
      have hle₁ : ∀ k : Fin s₁, ∑ c ∈ P₁ k, w c ≤ n - 1 := fun k ↦ by
        dsimp only [P₁]
        split_ifs
        · rw [Finset.sum_union (hdisj hij)]
          omega
        · exact hle (emb k)
      exact ih s₁ hs1_lt P₁ (by omega) hdisj₁ hunion₁ hne₁ hle₁

private lemma exists_balanced_part_partition {α : Type*} [DecidableEq α]
    {S₀ : Finset α} {w : α → ℕ} {n r' : ℕ} (hr' : 1 ≤ r') (hcard : r' ≤ S₀.card)
    (hw_pos : ∀ c ∈ S₀, 1 ≤ w c) (hw_le : ∀ c ∈ S₀, w c ≤ n - 1) :
    ∃ (s : ℕ) (P : Fin s → Finset α),
      r' ≤ s ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = S₀ ∧
      (∀ i, (P i).Nonempty) ∧
      (∀ i, 1 ≤ ∑ c ∈ P i, w c) ∧
      (∀ i, ∑ c ∈ P i, w c ≤ n - 1) ∧
      Antitone (fun i ↦ ∑ c ∈ P i, w c) ∧
      (s = r' ∨ ∀ i j : Fin s, i ≠ j → n ≤ (∑ c ∈ P i, w c) + (∑ c ∈ P j, w c)) := by
  let s := S₀.card
  let e : Fin s ≃ S₀ := (Finset.equivFin S₀).symm
  let P : Fin s → Finset α := fun i ↦ {(e i).val}
  have hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := fun i j hij ↦ by
    simp only [P, Finset.disjoint_singleton]
    exact fun h ↦ hij (e.injective (Subtype.ext h))
  have hunion : Finset.univ.biUnion P = S₀ := by
    ext c
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hc ↦ ⟨e.symm ⟨c, hc⟩, by simp⟩⟩
  have hne : ∀ i, (P i).Nonempty := fun i ↦ Finset.singleton_nonempty _
  have hle : ∀ i, ∑ c ∈ P i, w c ≤ n - 1 := fun i ↦ by
    simp only [P, Finset.sum_singleton]
    exact hw_le _ (e i).property
  exact exists_balanced_part_partition_aux hr' hw_pos s P hcard hdisj hunion hne hle

private lemma roberts_case_gt_r {V : Type*} [Finite V] {G : SimpleGraph V}
    {r n s : ℕ} (hr : 4 ≤ r) (hs_gt : r + 1 ≤ s)
    (hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ r) ⊑ G)
    {P : Fin s → Finset Gᶜ.ConnectedComponent}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    {b : Fin s → ℕ} (hb : ∀ i, b i = ∑ C ∈ P i, maxCliquePacking (Gᶜ.induce C.supp) r)
    (hb_anti : Antitone b)
    (hpair : ∀ i j : Fin s, i ≠ j → n ≤ b i + b j) : False := by
  classical
  cases nonempty_fintype V
  let P' : Fin r → Finset Gᶜ.ConnectedComponent := fun i ↦
    if hi : i.val < r - 1 then P ⟨i.val, by omega⟩
    else (Finset.univ.filter fun j : Fin s ↦ r - 1 ≤ j.val).biUnion P
  have hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) := by
    have hlt_disj : ∀ {i j : Fin r}, i.val < j.val → Disjoint (P' i) (P' j) := fun {i j} hlt ↦ by
      dsimp only [P']
      by_cases hj : j.val < r - 1
      · have hi : i.val < r - 1 := lt_trans hlt hj
        simp only [hi, hj, ↓reduceDIte]
        exact hdisj (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
      · have hi : i.val < r - 1 := by omega
        simp only [hi, hj, ↓reduceDIte, Finset.disjoint_biUnion_right]
        intro j' hj'
        have hj'_ge : r - 1 ≤ j'.val := (Finset.mem_filter.mp hj').2
        exact hdisj (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  have hadjP' : ∀ i j : Fin r, i ≠ j →
      ∀ u ∈ componentUnionFinset Gᶜ (P' i), ∀ v ∈ componentUnionFinset Gᶜ (P' j), G.Adj u v :=
    fun i j hij u hu v hv ↦ by
      have hGc := adj_compl_of_mem_componentUnionFinset (hdisjP' hij) hu hv
      rwa [compl_compl] at hGc
  have hcardP' : ∀ i : Fin r, n ≤ (componentUnionFinset Gᶜ (P' i)).card := fun i ↦ by
    dsimp only [P']
    by_cases hi : i.val < r - 1
    · simp only [hi, ↓reduceDIte]
      have h2 : n ≤ 2 * b ⟨i.val, by omega⟩ := by
        have hb_ge : b ⟨r - 1, by omega⟩ ≤ b ⟨i.val, by omega⟩ :=
          hb_anti (Fin.mk_le_mk.mpr (by omega))
        have hp := hpair ⟨i.val, by omega⟩ ⟨r - 1, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
        omega
      have h4 := card_componentUnionFinset_ge Gᶜ (P ⟨i.val, by omega⟩) r
      rw [← hb ⟨i.val, by omega⟩] at h4
      nlinarith
    · simp only [hi, ↓reduceDIte]
      let j₁ : Fin s := ⟨r - 1, by omega⟩
      let j₂ : Fin s := ⟨r, by omega⟩
      have hj12 : j₁ ≠ j₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; omega
      have h2 : n ≤ b j₁ + b j₂ := hpair j₁ j₂ hj12
      have hsub : P j₁ ∪ P j₂ ⊆
          (Finset.univ.filter fun j : Fin s ↦ r - 1 ≤ j.val).biUnion P := by
        intro c hc
        rcases Finset.mem_union.mp hc with h1 | h2'
        · exact Finset.mem_biUnion.mpr
            ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j₁]⟩, h1⟩
        · exact Finset.mem_biUnion.mpr
            ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j₂]⟩, h2'⟩
      have hsum_ge : b j₁ + b j₂ ≤
          ∑ C ∈ (Finset.univ.filter fun j : Fin s ↦ r - 1 ≤ j.val).biUnion P,
            maxCliquePacking (Gᶜ.induce C.supp) r := by
        rw [hb j₁, hb j₂, ← Finset.sum_union (hdisj hj12)]
        exact Finset.sum_le_sum_of_subset hsub
      have h4 := card_componentUnionFinset_ge Gᶜ
        ((Finset.univ.filter fun j : Fin s ↦ r - 1 ≤ j.val).biUnion P) r
      nlinarith
  exact hnoG (cliqueUnion_const_isContained_of_all_card_ge
    (fun i j hij ↦ componentUnionFinset_disjoint (hdisjP' hij)) hadjP' hcardP')

private lemma roberts_eq_r_arith {r n kMin mLast sumK sumU : ℕ} (hr : 4 ≤ r)
    (hmLast : mLast < n) (hkMin_pos : 1 ≤ kMin) (hkMin_le : kMin ≤ n - 1)
    (hsum_k_le : sumK ≤ (r - 2) * (n - 1) + kMin)
    (hsum_u : r * sumK + sumU + mLast = (r ^ 2 - r + 1) * n - r + 1) :
    n - mLast ≤ matchingCliqueBound r kMin (r * kMin + (sumU - (r - 2) * (r - 1))) := by
  have hn1 : 1 ≤ n := by omega
  have hrsq : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
  have hr2sq : 2 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r (by omega)
  have hNr : r ≤ (r ^ 2 - r + 1) * n := by
    have : r ≤ r ^ 2 - r + 1 := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ hn1)
  let S := sumU - (r - 2) * (r - 1)
  have hsum_tot : sumK ≤ (r - 1) * (n - 1) := by
    have h1 : (r - 2) * (n - 1) + (n - 1) = (r - 1) * (n - 1) := by
      have : (r - 2) + 1 = r - 1 := by omega
      rw [← this, Nat.add_mul, Nat.one_mul]
    omega
  have hS_lin : (n - mLast) + (r - 1) ≤ S := by
    dsimp only [S]
    have hmul : r * sumK ≤ r * ((r - 1) * (n - 1)) := Nat.mul_le_mul_left r hsum_tot
    have h1 : (sumU : ℤ) ≥
        ((r : ℤ) ^ 2 - r + 1) * n - r + 1 - r * (r - 1) * (n - 1) - mLast := by
      zify [hrsq, hNr, show 1 ≤ r by omega, hn1] at hsum_u hmul ⊢
      nlinarith
    have h2 : ((r : ℤ) ^ 2 - r + 1) * n - r + 1 - r * (r - 1) * (n - 1) -
        (r - 2) * (r - 1) = (n : ℤ) + (r - 1) := by ring
    have h3 : (((r - 2) * (r - 1) : ℕ) : ℤ) = ((r : ℤ) - 2) * (r - 1) := by
      zify [show 2 ≤ r by omega, show 1 ≤ r by omega]
    have hz : ((sumU : ℤ) - (((r - 2) * (r - 1) : ℕ) : ℤ)) ≥ (n : ℤ) - mLast + (r - 1) := by
      linarith
    zify [show mLast ≤ n by omega, show 1 ≤ r by omega]
    omega
  have hS_half : 2 * (n - mLast) ≤ S + kMin - r + 2 := by
    dsimp only [S]
    have hmul : r * sumK ≤ r * ((r - 2) * (n - 1) + kMin) := Nat.mul_le_mul_left r hsum_k_le
    have hsum_z : (sumU : ℤ) ≥
        ((r : ℤ) ^ 2 - r + 1) * n - r + 1 - r * ((r - 2) * (n - 1) + kMin) - mLast := by
      zify [hrsq, hNr, show 2 ≤ r by omega, hn1] at hsum_u hmul ⊢
      nlinarith
    have hid : ((r : ℤ) ^ 2 - r + 1) * n - r + 1 - r * (r - 2) * (n - 1) -
        (r - 1) * (n - 1) - (r - 2) * (r - 1) - r + 2 = 2 * n := by ring
    have hprod : (r : ℤ) * ((r - 2) * (n - 1) + kMin) =
        r * (r - 2) * (n - 1) + r * kMin := by ring
    have hk_bound : ((r : ℤ) - 1) * kMin ≤ (r - 1) * (n - 1) := by
      have : (kMin : ℤ) ≤ (n : ℤ) - 1 := by zify [hn1] at hkMin_le; exact hkMin_le
      nlinarith [show (0 : ℤ) ≤ r - 1 by omega]
    have hQ : (((r - 2) * (r - 1) : ℕ) : ℤ) = ((r : ℤ) - 2) * (r - 1) := by
      zify [show 2 ≤ r by omega, show 1 ≤ r by omega]
    have hstep : (sumU : ℤ) - (((r - 2) * (r - 1) : ℕ) : ℤ) + kMin - r + 2 ≥
        2 * (n : ℤ) - mLast := by linarith
    have hS_ge : (r - 2) * (r - 1) ≤ sumU := by
      have hpos_rhs : (0 : ℤ) ≤ (n : ℤ) - mLast + (r - 1) := by omega
      omega
    zify [hS_ge, show mLast ≤ n by omega]
    omega
  rw [matchingCliqueBound_mul_add (by omega)]
  split_ifs <;> omega

private lemma roberts_case_eq_r {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r n : ℕ} (hr : 4 ≤ r)
    (hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ r) ⊑ G)
    {P : Fin r → Finset Gᶜ.ConnectedComponent}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    {V' : Finset Gᶜ.ConnectedComponent}
    (hV'_disj : ∀ i : Fin r, Disjoint (P i) V')
    (hV'_zero : ∀ C ∈ V', maxCliquePacking (Gᶜ.induce C.supp) r = 0)
    (hcover_all : ∀ C : Gᶜ.ConnectedComponent, (∃ i : Fin r, C ∈ P i) ∨ C ∈ V')
    {b : Fin r → ℕ} (hb : ∀ i, b i = ∑ C ∈ P i, maxCliquePacking (Gᶜ.induce C.supp) r)
    (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ n - 1) (hb_anti : Antitone b)
    (hpair : ∀ i j : Fin r, i ≠ j → n ≤ b i + b j)
    (N : ℕ) (hcardV : Fintype.card V = N)
    (hN : N = (r ^ 2 - r + 1) * n - r + 1) : False := by
  classical
  let P' : Fin r → Finset Gᶜ.ConnectedComponent := fun i ↦
    if i.val = 0 then P i ∪ V' else P i
  have hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) := fun i j hij ↦ by
    dsimp only [P']
    split_ifs with hi hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · exact Finset.disjoint_union_left.mpr ⟨hdisj hij, (hV'_disj j).symm⟩
    · exact Finset.disjoint_union_right.mpr ⟨hdisj hij, hV'_disj i⟩
    · exact hdisj hij
  have hcoverP' : ∀ C : Gᶜ.ConnectedComponent, ∃ i : Fin r, C ∈ P' i := fun C ↦ by
    rcases hcover_all C with ⟨i, hi⟩ | hC
    · exact ⟨i, by dsimp only [P']; split_ifs <;> [exact Finset.mem_union_left _ hi; exact hi]⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [P']
      split_ifs with h0
      · exact Finset.mem_union_right _ hC
      · exact absurd rfl h0
  have hsum_card : ∑ i : Fin r, (componentUnionFinset Gᶜ (P' i)).card = N := by
    rw [← hcardV]; exact sum_card_componentUnionFinset_eq Gᶜ hdisjP' hcoverP'
  let U : Fin r → Finset V := fun i ↦ componentUnionFinset Gᶜ (P' i)
  have hdisjU : Pairwise (fun i j ↦ Disjoint (U i) (U j)) :=
    fun i j hij ↦ componentUnionFinset_disjoint (hdisjP' hij)
  have hadjU : ∀ i j : Fin r, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v :=
    fun i j hij u hu v hv ↦ by
      have hGc := adj_compl_of_mem_componentUnionFinset (hdisjP' hij) hu hv
      rwa [compl_compl] at hGc
  by_cases hlast : n ≤ (U ⟨r - 1, by omega⟩).card
  · have hcardU : ∀ i : Fin r, n ≤ (U i).card := fun i ↦ by
      by_cases hi : i.val = r - 1
      · exact (Fin.ext hi : i = ⟨r - 1, by omega⟩) ▸ hlast
      · have h2 : n ≤ 2 * b i := by
          have hb_ge : b ⟨r - 1, by omega⟩ ≤ b i :=
            hb_anti (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
          have hp := hpair i ⟨r - 1, by omega⟩ (fun h ↦ hi (congrArg Fin.val h))
          omega
        have hpack_i : b i ≤ ∑ C ∈ P' i, maxCliquePacking (Gᶜ.induce C.supp) r := by
          rw [hb i]
          dsimp only [P']
          split_ifs
          · exact Finset.sum_le_sum_of_subset Finset.subset_union_left
          · exact le_rfl
        have h4 := (Nat.mul_le_mul_left r hpack_i).trans (card_componentUnionFinset_ge Gᶜ (P' i) r)
        dsimp only [U]
        nlinarith
    exact hnoG (cliqueUnion_const_isContained_of_all_card_ge hdisjU hadjU hcardU)
  · push Not at hlast
    let mLast : ℕ := (U ⟨r - 1, by omega⟩).card
    let k_fn : Fin (r - 1) → ℕ := fun i ↦ b (Fin.castLE (by omega) i)
    let u_fn : Fin (r - 1) → ℕ := fun i ↦ (U (Fin.castLE (by omega) i)).card - r * k_fn i
    have hpack_eq : ∀ i : Fin (r - 1),
        ∑ C ∈ P' (Fin.castLE (by omega) i), maxCliquePacking (Gᶜ.induce C.supp) r = k_fn i :=
      fun i ↦ by
        dsimp only [P', k_fn]
        split_ifs with h0
        · rw [Finset.sum_union (hV'_disj _), Finset.sum_eq_zero hV'_zero, add_zero, ← hb _]
        · exact (hb _).symm
    have hrk_le : ∀ i : Fin (r - 1), r * k_fn i ≤ (U (Fin.castLE (by omega) i)).card :=
      fun i ↦ by
        have h4 := card_componentUnionFinset_ge Gᶜ (P' (Fin.castLE (by omega) i)) r
        rwa [hpack_eq i] at h4
    have hU_eq : ∀ i : Fin (r - 1),
        (U (Fin.castLE (by omega) i)).card = r * k_fn i + u_fn i := fun i ↦ by
      dsimp only [u_fn]; have := hrk_le i; omega
    have hmatch_f : ∀ i : Fin (r - 1),
        cliqueUnion (fun _ : Fin (matchingCliqueBound r (k_fn i)
          (r * k_fn i + u_fn i)) ↦ 2) ⊑
          G.induce (U (Fin.castLE (by omega) i) : Set V) := fun i ↦ by
      have hcard_coe : Fintype.card (U (Fin.castLE (by omega) i) : Set V) =
          r * k_fn i + u_fn i := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hU_eq i]
      rw [← hcard_coe]
      have hnoC : ¬ cliqueUnion (fun _ : Fin (k_fn i + 1) ↦ r) ⊑
          (G.induce (U (Fin.castLE (by omega) i) : Set V))ᶜ := by
        have hcompl : (G.induce (U (Fin.castLE (by omega) i) : Set V))ᶜ =
            Gᶜ.induce (componentUnionFinset Gᶜ (P' (Fin.castLE (by omega) i)) : Set V) := by
          ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
        rw [hcompl, ← hpack_eq i]
        exact not_cliqueUnion_succ_sum_maxCliquePacking Gᶜ _ (by omega)
      exact cliqueUnion_two_isContained_of_not_cliqueUnion_compl (by omega) hnoC
    have hsum_u : r * (∑ i : Fin (r - 1), k_fn i) + ∑ i : Fin (r - 1), u_fn i + mLast = N := by
      have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
      have hsplit' : ∑ i : Fin r, (U i).card =
          (∑ i : Fin (r - 1), (U (Fin.castLE (by omega) i)).card) + mLast := by
        rw [← Equiv.sum_comp (finCongr hr_sub) (fun i ↦ (U i).card), Fin.sum_univ_castSucc]
        rfl
      have hcast_sum' : ∑ i : Fin (r - 1), (U (Fin.castLE (by omega) i)).card =
          r * (∑ i : Fin (r - 1), k_fn i) + ∑ i : Fin (r - 1), u_fn i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hU_eq i
      change ∑ i : Fin r, (U i).card = N at hsum_card
      omega
    let kMin := k_fn ⟨r - 2, by omega⟩
    have hkMin_pos : 1 ≤ kMin := hb_pos _
    have hkMin_le : ∀ i : Fin (r - 1), kMin ≤ k_fn i := fun i ↦
      hb_anti (Fin.mk_le_mk.mpr (by have := i.isLt; simp; omega))
    have hsum_f_ge := sum_matchingCliqueBound_ge_of_mul_add (m := r - 1) (r := r)
      (by omega) (by omega) hkMin_pos hkMin_le (u := u_fn)
    let S : ℕ := ∑ i : Fin (r - 1), u_fn i - (r - 1 - 1) * (r - 1)
    have hk_le_n : ∀ i : Fin (r - 1), k_fn i ≤ n - 1 := fun i ↦ hb_le _
    have hsum_k_le : ∑ i : Fin (r - 1), k_fn i ≤ (r - 2) * (n - 1) + kMin := by
      have hr1_eq : r - 2 + 1 = r - 1 := by omega
      rw [← Equiv.sum_comp (finCongr hr1_eq) k_fn, Fin.sum_univ_castSucc]
      have hpref : ∑ i : Fin (r - 2), k_fn (finCongr hr1_eq i.castSucc) ≤ (r - 2) * (n - 1) := by
        calc ∑ i : Fin (r - 2), k_fn (finCongr hr1_eq i.castSucc)
            ≤ ∑ _i : Fin (r - 2), (n - 1) := Finset.sum_le_sum fun i _ ↦ hk_le_n _
          _ = (r - 2) * (n - 1) := by simp
      have hlast_k : k_fn (finCongr hr1_eq (Fin.last (r - 2))) = kMin := by
        dsimp only [kMin]; congr 1
      omega
    have harith : n - mLast ≤ matchingCliqueBound r kMin (r * kMin + S) := by
      have hS_eq : S = ∑ i : Fin (r - 1), u_fn i - (r - 2) * (r - 1) := rfl
      rw [hS_eq]
      exact roberts_eq_r_arith hr hlast hkMin_pos (hk_le_n ⟨r - 2, by omega⟩)
        hsum_k_le (hN ▸ hsum_u)
    have hbound_ge : n - mLast ≤
        ∑ i : Fin (r - 1), matchingCliqueBound r (k_fn i) (r * k_fn i + u_fn i) :=
      harith.trans hsum_f_ge
    obtain ⟨m, hm_le, hm_sum⟩ := exists_le_sum_eq_fin hbound_ge
    have hsum_m : ∑ i : Fin (r - 1), m i + (U ⟨r - 1, by omega⟩).card = n := by
      change ∑ i : Fin (r - 1), m i + mLast = n; omega
    have hmatch_m : ∀ i : Fin (r - 1),
        cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑ G.induce (U (Fin.castLE (by omega) i) : Set V) :=
      fun i ↦ cliqueUnion_const_isContained_of_le (hm_le i) (hmatch_f i)
    have hcard_m : ∀ i : Fin (r - 1),
        n + m i ≤ (U (Fin.castLE (by omega) i)).card := fun i ↦ by
      have h2 : n ≤ 2 * k_fn i := by
        have hb_ge : b ⟨r - 1, by omega⟩ ≤ k_fn i :=
          hb_anti (by rw [Fin.le_def]; simp only [Fin.val_castLE]; have := i.isLt; omega)
        have hp := hpair (Fin.castLE (by omega) i) ⟨r - 1, by omega⟩
          (fun h ↦ by
            have hv := congrArg Fin.val h
            have hi := i.isLt
            simp only [Fin.val_castLE] at hv
            omega)
        dsimp only [k_fn] at hb_ge ⊢
        omega
      have h_f_le : m i ≤ u_fn i :=
        (hm_le i).trans (matchingCliqueBound_mul_add_le_right (by omega))
      have hrk : n ≤ r * k_fn i := by nlinarith
      rw [hU_eq i]; omega
    exact hnoG (cliqueUnion_const_isContained_of_matching_parts (by omega) hdisjU hadjU
      m hsum_m hmatch_m hcard_m)

private lemma roberts_pred_r_arith_small {r n kMinPref sumBPref U_pref W_card : ℕ}
    (hr : 4 ≤ r) (hn : r ≤ n) (hkMin_pos : 1 ≤ kMinPref) (hkMin_le : kMinPref ≤ n - 1)
    (hsum_b_le : sumBPref ≤ (r - 3) * (n - 1) + kMinPref)
    (hS_bound : matchingCliqueBound r kMinPref
      (r * kMinPref + (U_pref - (r - 3) * (r - 1))) ≤ n - 1)
    (hsum_W : r * sumBPref + U_pref + W_card = (r ^ 2 - r + 1) * n - r + 1) :
    r * n ≤ W_card := by
  have hn1 : 1 ≤ n := by omega
  have hS_le : U_pref - (r - 3) * (r - 1) ≤ 2 * n + r - 3 - kMinPref := by
    rw [matchingCliqueBound_mul_add (by omega)] at hS_bound
    split_ifs at hS_bound <;> omega
  have hU_nat : U_pref ≤ 2 * n + r - 3 - kMinPref + (r - 3) * (r - 1) := by omega
  have hU_z : (U_pref : ℤ) ≤ 2 * n + r - 3 - kMinPref + (r - 3) * (r - 1) := by
    have hk1 : kMinPref ≤ 2 * n + r - 3 := by omega
    have hcast : ((2 * n + r - 3 - kMinPref + (r - 3) * (r - 1) : ℕ) : ℤ) =
        2 * n + r - 3 - kMinPref + (r - 3) * (r - 1) := by
      zify [hk1, show 3 ≤ 2 * n + r by omega, show 3 ≤ r by omega, show 1 ≤ r by omega]
    exact le_trans (by exact_mod_cast hU_nat) hcast.le
  have hrsq : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
  have hr2sq : 2 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r (by omega)
  have hNr : r ≤ (r ^ 2 - r + 1) * n := by
    have hr' : r ≤ r ^ 2 - r + 1 := by omega
    exact hr'.trans (Nat.le_mul_of_pos_right _ hn1)
  have hmul : r * sumBPref ≤ r * ((r - 3) * (n - 1) + kMinPref) :=
    Nat.mul_le_mul_left r hsum_b_le
  have hW_z : (W_card : ℤ) ≥
      ((r : ℤ) ^ 2 - r + 1) * n - r + 1 - r * ((r - 3) * (n - 1) + kMinPref) - U_pref := by
    zify [hrsq, hNr, show 3 ≤ r by omega, hn1] at hsum_W hmul ⊢
    nlinarith
  have hk_z : (kMinPref : ℤ) ≤ (n : ℤ) - 1 := by zify [hn1] at hkMin_le; exact hkMin_le
  have hid : ((r : ℤ) ^ 2 - r + 1) * n - r + 1 - r * (r - 3) * (n - 1) -
      (r - 1) * (n - 1) - (2 * n + r - 3 + (r - 3) * (r - 1)) = r * n := by ring
  have hW_final : (W_card : ℤ) ≥ (r : ℤ) * n := by
    nlinarith [show (0 : ℤ) ≤ r - 1 by omega]
  exact_mod_cast hW_final

private lemma roberts_pred_r_arith_last {r n bLast uLast : ℕ} (hr : 4 ≤ r) (hb_pos : 1 ≤ bLast)
    (hrb_lt : r * bLast < n) (hW_ge : r * n ≤ r * bLast + uLast) :
    n ≤ matchingCliqueBound r bLast (r * bLast + uLast) := by
  have hrn : r < n := by
    have : r * 1 ≤ r * bLast := Nat.mul_le_mul_left r hb_pos
    omega
  have hu : (r - 1) * n + 1 ≤ uLast := by
    have hmul : r * n = (r - 1) * n + n := by
      have h1 : (r - 1) + 1 = r := by omega
      conv_lhs => rw [← h1]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h4n : 3 * n + 1 ≤ uLast := by
    have : 3 * n ≤ (r - 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [matchingCliqueBound_mul_add (by omega)]
  split_ifs <;> omega

private lemma roberts_pred_r_arith_rem {r n c Rrr : ℕ} (hr : 4 ≤ r) (hn : 1 ≤ n)
    (hc_lt : c < n) (hR : Rrr ≤ n) :
    ((r - 2) * (n - 1) + (n - c) - 1) * r + Rrr ≤ (r ^ 2 - r + 1) * n - r + 1 - r * c := by
  have hrsq : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
  have hr2sq : 2 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r (by omega)
  have hNr : r ≤ (r ^ 2 - r + 1) * n :=
    (show r ≤ r ^ 2 - r + 1 by omega).trans (Nat.le_mul_of_pos_right _ hn)
  have hrc : r * c ≤ (r ^ 2 - r + 1) * n - r + 1 := by
    have h1 : r * c ≤ r * n := Nat.mul_le_mul_left r (le_of_lt hc_lt)
    have h2 : r * n ≤ (r ^ 2 - r + 1) * n - r := by
      zify [hrsq, hNr, show 1 ≤ r by omega, hn]
      nlinarith [show (0 : ℤ) ≤ r - 2 by omega]
    omega
  have hM1 : 1 ≤ (r - 2) * (n - 1) + (n - c) := by omega
  zify [hrsq, hNr, hrc, hM1, show 2 ≤ r by omega, hn, le_of_lt hc_lt]
  have hid : (((r : ℤ) - 2) * (n - 1) + (n - c) - 1) * r + n =
      ((r : ℤ) ^ 2 - r + 1) * n - r ^ 2 + r - r * c := by ring
  nlinarith [show (0 : ℤ) ≤ r - 4 by omega]

private lemma roberts_case_pred_r {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r n : ℕ} (hr : 4 ≤ r)
    (hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ r) ⊑ G)
    {P : Fin (r - 1) → Finset Gᶜ.ConnectedComponent}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    {V' : Finset Gᶜ.ConnectedComponent}
    (hV'_disj : ∀ i : Fin (r - 1), Disjoint (P i) V')
    (hV'_zero : ∀ C ∈ V', maxCliquePacking (Gᶜ.induce C.supp) r = 0)
    (hcover_all : ∀ C : Gᶜ.ConnectedComponent, (∃ i : Fin (r - 1), C ∈ P i) ∨ C ∈ V')
    {b : Fin (r - 1) → ℕ}
    (hb : ∀ i, b i = ∑ C ∈ P i, maxCliquePacking (Gᶜ.induce C.supp) r)
    (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ n - 1) (hb_anti : Antitone b)
    (hk_ge : (r - 2) * n + 1 ≤ ∑ i : Fin (r - 1), b i)
    (hR : cliqueRamsey r r ≤ n) (N : ℕ) (hcardV : Fintype.card V = N)
    (hN : N = (r ^ 2 - r + 1) * n - r + 1) : False := by
  classical
  have hsum_le_tot : ∑ i : Fin (r - 1), b i ≤ (r - 1) * (n - 1) := by
    calc ∑ i : Fin (r - 1), b i ≤ ∑ _i : Fin (r - 1), (n - 1) := Finset.sum_le_sum fun i _ ↦ hb_le i
      _ = (r - 1) * (n - 1) := by simp
  have hn_pos : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hsum_le_tot
    omega
  have hnr : r ≤ n := by
    have hmul : (r - 1) * (n - 1) = (r - 2) * (n - 1) + (n - 1) := by
      have : (r - 2) + 1 = r - 1 := by omega
      rw [← this, Nat.add_mul, Nat.one_mul]
    have : (r - 2) * n + 1 ≤ (r - 1) * (n - 1) := hk_ge.trans hsum_le_tot
    zify [hn_pos, show 2 ≤ r by omega, show 1 ≤ r by omega] at this
    nlinarith
  let P' : Fin (r - 1) → Finset Gᶜ.ConnectedComponent := fun i ↦
    if i.val = 0 then P i ∪ V' else P i
  have hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) := fun i j hij ↦ by
    dsimp only [P']
    split_ifs with hi hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · exact Finset.disjoint_union_left.mpr ⟨hdisj hij, (hV'_disj j).symm⟩
    · exact Finset.disjoint_union_right.mpr ⟨hdisj hij, hV'_disj i⟩
    · exact hdisj hij
  have hcoverP' : ∀ C : Gᶜ.ConnectedComponent, ∃ i : Fin (r - 1), C ∈ P' i := fun C ↦ by
    rcases hcover_all C with ⟨i, hi⟩ | hC
    · exact ⟨i, by dsimp only [P']; split_ifs <;> [exact Finset.mem_union_left _ hi; exact hi]⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [P']
      split_ifs with h0
      · exact Finset.mem_union_right _ hC
      · exact absurd rfl h0
  have hsum_card : ∑ i : Fin (r - 1), (componentUnionFinset Gᶜ (P' i)).card = N := by
    rw [← hcardV]; exact sum_card_componentUnionFinset_eq Gᶜ hdisjP' hcoverP'
  let U : Fin r → Finset V := fun i ↦
    if hi : i.val < r - 1 then componentUnionFinset Gᶜ (P' ⟨i.val, hi⟩) else ∅
  have hdisjU : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := fun i j hij ↦ by
    dsimp only [U]
    split_ifs with hi hj hj
    · exact componentUnionFinset_disjoint
        (hdisjP' (fun (h : (⟨i.val, hi⟩ : Fin (r - 1)) = ⟨j.val, hj⟩) ↦
          hij (Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h))))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hadjU : ∀ i j : Fin r, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v :=
    fun i j hij u hu v hv ↦ by
      dsimp only [U] at hu hv
      split_ifs at hu with hi <;> split_ifs at hv with hj
      · have hGc := adj_compl_of_mem_componentUnionFinset
          (hdisjP' (fun (h : (⟨i.val, hi⟩ : Fin (r - 1)) = ⟨j.val, hj⟩) ↦
            hij (Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h)))) hu hv
        rwa [compl_compl] at hGc
      · exact False.elim (Finset.notMem_empty _ hv)
      · exact False.elim (Finset.notMem_empty _ hu)
      · exact False.elim (Finset.notMem_empty _ hu)
  have hpack_eq : ∀ i : Fin (r - 1),
      ∑ C ∈ P' i, maxCliquePacking (Gᶜ.induce C.supp) r = b i := fun i ↦ by
    dsimp only [P']
    split_ifs with h0
    · rw [Finset.sum_union (hV'_disj i), Finset.sum_eq_zero hV'_zero, add_zero, hb i]
    · exact (hb i).symm
  have hU_cast : ∀ i : Fin (r - 1),
      U (Fin.castLE (by omega) i) = componentUnionFinset Gᶜ (P' i) := fun i ↦ by
    dsimp only [U]
    simp only [Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta]
  have hrk_le : ∀ i : Fin (r - 1), r * b i ≤ (U (Fin.castLE (by omega) i)).card := fun i ↦ by
    have h4 := card_componentUnionFinset_ge Gᶜ (P' i) r
    rw [hpack_eq i, ← hU_cast i] at h4
    exact h4
  let u_fn : Fin (r - 1) → ℕ := fun i ↦ (U (Fin.castLE (by omega) i)).card - r * b i
  have hU_eq : ∀ i : Fin (r - 1),
      (U (Fin.castLE (by omega) i)).card = r * b i + u_fn i := fun i ↦ by
    dsimp only [u_fn]; have := hrk_le i; omega
  have hmatch_f : ∀ i : Fin (r - 1),
      cliqueUnion (fun _ : Fin (matchingCliqueBound r (b i) (r * b i + u_fn i)) ↦ 2) ⊑
        G.induce (U (Fin.castLE (by omega) i) : Set V) := fun i ↦ by
    have hcard_coe : Fintype.card (U (Fin.castLE (by omega) i) : Set V) = r * b i + u_fn i := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hU_eq i]
    rw [← hcard_coe]
    have hnoC : ¬ cliqueUnion (fun _ : Fin (b i + 1) ↦ r) ⊑
        (G.induce (U (Fin.castLE (by omega) i) : Set V))ᶜ := by
      rw [hU_cast i]
      have hcompl : (G.induce (componentUnionFinset Gᶜ (P' i) : Set V))ᶜ =
          Gᶜ.induce (componentUnionFinset Gᶜ (P' i) : Set V) := by
        ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
      rw [hcompl, ← hpack_eq i]
      exact not_cliqueUnion_succ_sum_maxCliquePacking Gᶜ _ (by omega)
    exact cliqueUnion_two_isContained_of_not_cliqueUnion_compl (by omega) hnoC
  have hsum_u : r * (∑ i : Fin (r - 1), b i) + ∑ i : Fin (r - 1), u_fn i = N := by
    have h1 : ∑ i : Fin (r - 1), (U (Fin.castLE (by omega) i)).card = N := by
      rw [← hsum_card]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hU_cast i]
    have h2 : ∑ i : Fin (r - 1), (U (Fin.castLE (by omega) i)).card =
        r * (∑ i : Fin (r - 1), b i) + ∑ i : Fin (r - 1), u_fn i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hU_eq i
    omega
  by_cases hlast_big : n ≤ r * b ⟨r - 2, by omega⟩
  · let kMin := b ⟨r - 2, by omega⟩
    have hkMin_pos : 1 ≤ kMin := hb_pos _
    have hkMin_le : ∀ i : Fin (r - 1), kMin ≤ b i := fun i ↦
      hb_anti (Fin.mk_le_mk.mpr (by have := i.isLt; simp; omega))
    have hsum_f_ge := sum_matchingCliqueBound_ge_of_mul_add (m := r - 1) (r := r)
      (by omega) (by omega) hkMin_pos hkMin_le (u := u_fn)
    let S : ℕ := ∑ i : Fin (r - 1), u_fn i - (r - 1 - 1) * (r - 1)
    have hsum_k_le : ∑ i : Fin (r - 1), b i ≤ (r - 2) * (n - 1) + kMin := by
      have hr1_eq : r - 2 + 1 = r - 1 := by omega
      rw [← Equiv.sum_comp (finCongr hr1_eq) b, Fin.sum_univ_castSucc]
      have hpref : ∑ i : Fin (r - 2), b (finCongr hr1_eq i.castSucc) ≤ (r - 2) * (n - 1) := by
        calc ∑ i : Fin (r - 2), b (finCongr hr1_eq i.castSucc)
            ≤ ∑ _i : Fin (r - 2), (n - 1) := Finset.sum_le_sum fun i _ ↦ hb_le _
          _ = (r - 2) * (n - 1) := by simp
      have hlast_k : b (finCongr hr1_eq (Fin.last (r - 2))) = kMin := by
        dsimp only [kMin]; congr 1
      omega
    have harith : n ≤ matchingCliqueBound r kMin (r * kMin + S) := by
      have hS_eq : S = ∑ i : Fin (r - 1), u_fn i - (r - 2) * (r - 1) := rfl
      rw [hS_eq]
      have hres := roberts_eq_r_arith hr (mLast := 0) hn_pos hkMin_pos (hb_le _) hsum_k_le
        (by simpa [hN] using hsum_u)
      simpa only [Nat.sub_zero] using hres
    have hbound_ge : n ≤
        ∑ i : Fin (r - 1), matchingCliqueBound r (b i) (r * b i + u_fn i) :=
      harith.trans hsum_f_ge
    obtain ⟨m, hm_le, hm_sum⟩ := exists_le_sum_eq_fin hbound_ge
    have hsum_m : ∑ i : Fin (r - 1), m i + (U ⟨r - 1, by omega⟩).card = n := by
      have hUe : U ⟨r - 1, by omega⟩ = ∅ := by dsimp only [U]; simp
      rw [hUe, Finset.card_empty, add_zero, hm_sum]
    have hmatch_m : ∀ i : Fin (r - 1),
        cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑ G.induce (U (Fin.castLE (by omega) i) : Set V) :=
      fun i ↦ cliqueUnion_const_isContained_of_le (hm_le i) (hmatch_f i)
    have hcard_m : ∀ i : Fin (r - 1),
        n + m i ≤ (U (Fin.castLE (by omega) i)).card := fun i ↦ by
      have h_f_le : m i ≤ u_fn i :=
        (hm_le i).trans (matchingCliqueBound_mul_add_le_right (by omega))
      have hrk : n ≤ r * b i := by
        have hb_ge : b ⟨r - 2, by omega⟩ ≤ b i :=
          hb_anti (Fin.mk_le_mk.mpr (by have := i.isLt; simp; omega))
        exact hlast_big.trans (Nat.mul_le_mul_left r hb_ge)
      rw [hU_eq i]; omega
    exact hnoG (cliqueUnion_const_isContained_of_matching_parts (by omega) hdisjU hadjU
      m hsum_m hmatch_m hcard_m)
  · push Not at hlast_big
    have hpref_big : ∀ i : Fin (r - 2), n ≤ r * b ⟨i.val, by omega⟩ := fun i ↦ by
      by_contra! hlt_i
      have hsum_lt : ∑ j : Fin (r - 1), b j ≤ (r - 3) * (n - 1) + (b ⟨i.val, by omega⟩ +
          b ⟨r - 2, by omega⟩) := by
        let j₁ : Fin (r - 1) := ⟨i.val, by omega⟩
        let j₂ : Fin (r - 1) := ⟨r - 2, by omega⟩
        have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := i.isLt; omega
        have h1 := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ j₁)).symm
        have h2 := (Finset.add_sum_erase (Finset.univ.erase j₁) b
          (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩)).symm
        have hrem_card : ((Finset.univ.erase j₁).erase j₂).card = r - 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
          omega
        have hrem_le : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, b j ≤ (r - 3) * (n - 1) := by
          calc ∑ j ∈ (Finset.univ.erase j₁).erase j₂, b j
              ≤ ∑ _j ∈ (Finset.univ.erase j₁).erase j₂, (n - 1) :=
                Finset.sum_le_sum fun j _ ↦ hb_le j
            _ = (r - 3) * (n - 1) := by rw [Finset.sum_const, hrem_card, smul_eq_mul]
        dsimp only [j₁, j₂] at h1 h2 hrem_le
        omega
      have h2b : r * (b ⟨i.val, by omega⟩ + b ⟨r - 2, by omega⟩) ≤ 2 * (n - 1) := by
        rw [Nat.mul_add]; omega
      have hle_sum_b : b ⟨i.val, by omega⟩ + b ⟨r - 2, by omega⟩ ≤ (2 * (n - 1)) / r :=
        Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [Nat.mul_comm]; exact h2b)
      have hdiv4 : (2 * (n - 1)) / r ≤ n - 1 :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
      have htot_lt : ∑ j : Fin (r - 1), b j ≤ (r - 2) * (n - 1) := by
        have : (r - 3) * (n - 1) + (n - 1) = (r - 2) * (n - 1) := by
          have : (r - 3) + 1 = r - 2 := by omega
          rw [← this, Nat.add_mul, Nat.one_mul]
        omega
      have h2le : (r - 2) * (n - 1) ≤ (r - 2) * n := Nat.mul_le_mul_left _ (by omega)
      omega
    let f_fn : Fin (r - 1) → ℕ := fun i ↦
      matchingCliqueBound r (b i) (r * b i + u_fn i)
    let idx : Fin (r - 2) → Fin (r - 1) := fun i ↦ ⟨i.val, by have hi := i.isLt; omega⟩
    let idxLast : Fin (r - 1) := ⟨r - 2, by omega⟩
    have hr1_eq : r - 2 + 1 = r - 1 := by omega
    have hUe : U ⟨r - 1, by omega⟩ = ∅ := by dsimp only [U]; simp
    have hmk_m : ∀ q : ℕ, q ≤ n → q ≤ (U (Fin.castLE (by omega) idxLast)).card →
        q ≤ ∑ i : Fin (r - 2), f_fn (idx i) →
        ∃ m : Fin (r - 1) → ℕ,
          (∑ i : Fin (r - 1), m i + (U ⟨r - 1, by omega⟩).card = q) ∧
          (∀ i : Fin (r - 1), cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑
            G.induce (U (Fin.castLE (by omega) i) : Set V)) ∧
          (∀ i : Fin (r - 1), q + m i ≤ (U (Fin.castLE (by omega) i)).card) ∧
          m idxLast = 0 := by
      intro q hqn hqlast hqle
      obtain ⟨m', hm'_le, hm'_sum⟩ := exists_le_sum_eq_fin hqle
      let m : Fin (r - 1) → ℕ := fun i ↦ if hi : i.val < r - 2 then m' ⟨i.val, hi⟩ else 0
      refine ⟨m, ?_, fun i ↦ ?_, fun i ↦ ?_, by dsimp only [m, idxLast]; simp⟩
      · rw [← Equiv.sum_comp (finCongr hr1_eq) m, Fin.sum_univ_castSucc, hUe,
          Finset.card_empty, add_zero]
        have h1 : ∑ j : Fin (r - 2), m (finCongr hr1_eq j.castSucc) = ∑ j : Fin (r - 2), m' j :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [m]; simp [j.isLt]
        have h2 : m (finCongr hr1_eq (Fin.last (r - 2))) = 0 := by dsimp only [m]; simp
        rw [h1, h2, add_zero, hm'_sum]
      · by_cases hi : i.val < r - 2
        · have hmi : m i = m' ⟨i.val, hi⟩ := by dsimp only [m]; simp [hi]
          have hle := hm'_le ⟨i.val, hi⟩
          rw [show idx ⟨i.val, hi⟩ = i from Fin.ext rfl] at hle
          rw [hmi]; exact cliqueUnion_const_isContained_of_le hle (hmatch_f i)
        · have hmi : m i = 0 := by dsimp only [m]; simp [hi]
          rw [hmi]; exact cliqueUnion_const_isContained_zero _ 2
      · by_cases hi : i.val < r - 2
        · have hmi : m i = m' ⟨i.val, hi⟩ := by dsimp only [m]; simp [hi]
          have hbi := hpref_big ⟨i.val, hi⟩
          have hle := hm'_le ⟨i.val, hi⟩
          rw [show (⟨(⟨i.val, hi⟩ : Fin (r - 2)).val, by omega⟩ : Fin (r - 1)) = i from
            Fin.ext rfl] at hbi
          rw [show idx ⟨i.val, hi⟩ = i from Fin.ext rfl] at hle
          have hfle : f_fn i ≤ u_fn i :=
            matchingCliqueBound_mul_add_le_right (r := r) (k := b i) (u := u_fn i) (by omega)
          rw [hmi, hU_eq i]; omega
        · have hmi : m i = 0 := by dsimp only [m]; simp [hi]
          have hi_last : i = idxLast := Fin.ext (by have := i.isLt; change i.val = r - 2; omega)
          rw [hmi, hi_last, add_zero]; exact hqlast
    by_cases hfirst : n ≤ ∑ i : Fin (r - 2), f_fn (idx i)
    · by_cases hlast_card : n ≤ (U (Fin.castLE (by omega) idxLast)).card
      · obtain ⟨m, hsum_m, hmatch_m, hcard_m, _⟩ := hmk_m n le_rfl hlast_card hfirst
        exact hnoG (cliqueUnion_const_isContained_of_matching_parts (by omega) hdisjU hadjU
          m hsum_m hmatch_m hcard_m)
      · push Not at hlast_card
        let c := (U (Fin.castLE (by omega) idxLast)).card
        obtain ⟨m, hsum_m, hmatch_m, hcard_m, hmk0⟩ :=
          hmk_m c (le_of_lt hlast_card) le_rfl ((le_of_lt hlast_card).trans hfirst)
        have hlast0 : (U ⟨r - 1, by omega⟩).card = 0 := by rw [hUe, Finset.card_empty]
        obtain ⟨T, hT_card, hU_sub_T, hc_cont⟩ :=
          exists_cliqueUnion_const_induce_covering_of_matching_parts (by omega) hdisjU hadjU
            m hsum_m hmatch_m hcard_m hlast0 idxLast hmk0 rfl
        let S_pref : Finset Gᶜ.ConnectedComponent :=
          Finset.univ.biUnion (fun j : Fin (r - 2) ↦ P' (idx j))
        have hsum_S_pref : ∑ C ∈ S_pref, maxCliquePacking (Gᶜ.induce C.supp) r ≤
            (r - 2) * (n - 1) := by
          dsimp only [S_pref]
          rw [Finset.sum_biUnion (t := fun j : Fin (r - 2) ↦ P' (idx j)) fun j₁ _ j₂ _ hj ↦
            hdisjP' (fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h)))]
          calc ∑ j : Fin (r - 2), ∑ C ∈ P' (idx j), maxCliquePacking (Gᶜ.induce C.supp) r
              = ∑ j : Fin (r - 2), b (idx j) := Finset.sum_congr rfl fun j _ ↦ hpack_eq (idx j)
            _ ≤ ∑ _j : Fin (r - 2), (n - 1) := Finset.sum_le_sum fun j _ ↦ hb_le (idx j)
            _ = (r - 2) * (n - 1) := by simp
        have hT_compl_sub :
            ((T : Set V)ᶜ) ⊆ (componentUnionFinset Gᶜ S_pref : Set V) := fun v hv ↦ by
          rw [Set.mem_compl_iff, Finset.mem_coe] at hv
          have hv_not : v ∉ U (Fin.castLE (by omega) idxLast) := fun hm ↦ hv (hU_sub_T hm)
          rw [hU_cast idxLast, mem_componentUnionFinset] at hv_not
          obtain ⟨i, hi⟩ := hcoverP' (Gᶜ.connectedComponentMk v)
          have hi_lt : i.val < r - 2 := by
            have := i.isLt
            have hne : i.val ≠ r - 2 := fun h ↦ hv_not ((Fin.ext h : i = idxLast) ▸ hi)
            omega
          have hidx : idx ⟨i.val, hi_lt⟩ = i := Fin.ext rfl
          rw [Finset.mem_coe, mem_componentUnionFinset]
          exact Finset.mem_biUnion.mpr ⟨⟨i.val, hi_lt⟩, Finset.mem_univ _, by rw [hidx]; exact hi⟩
        have hrem_card : ((r - 2) * (n - 1) + (n - c) - 1) * r + cliqueRamsey r r ≤
            Nat.card ↑((T : Set V)ᶜ) := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
            Finset.card_compl, Finset.toFinset_coe, hT_card, hcardV, hN]
          exact roberts_pred_r_arith_rem hr hn_pos hlast_card hR
        obtain ⟨a, b_rem, hab_rem, ha_cont, hb_cont⟩ :=
          exists_monochromatic_cliqueUnion_of_card_ge (G.induce ((T : Set V)ᶜ))
            (M := (r - 2) * (n - 1) + (n - c)) (by omega) hrem_card
        have hb_rem_le : b_rem ≤ (r - 2) * (n - 1) := by
          by_contra! hlt_b
          have hcompl : (G.induce ((T : Set V)ᶜ))ᶜ = Gᶜ.induce ((T : Set V)ᶜ) := by
            ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
          rw [hcompl] at hb_cont
          exact not_cliqueUnion_succ_sum_maxCliquePacking Gᶜ S_pref (by omega)
            (cliqueUnion_const_isContained_induce_mono hT_compl_sub
              (cliqueUnion_const_isContained_of_le (by omega) hb_cont))
        have hunion := cliqueUnion_const_isContained_induce_union disjoint_compl_right hc_cont
          (cliqueUnion_const_isContained_of_le (by omega : n - c ≤ a) ha_cont)
        have hcn : c + (n - c) = n := by omega
        rw [hcn] at hunion
        exact hnoG (hunion.trans (Copy.induce G _).isContained)
    · push Not at hfirst
      let kMinPref := b ⟨r - 3, by omega⟩
      have hkMin_pos : 1 ≤ kMinPref := hb_pos _
      have hkMin_le : ∀ i : Fin (r - 2), kMinPref ≤ b (idx i) := fun i ↦
        hb_anti (Fin.mk_le_mk.mpr (by have hi := i.isLt; omega))
      have hsum_f_pref := sum_matchingCliqueBound_ge_of_mul_add (m := r - 2) (r := r)
        (by omega) (by omega) hkMin_pos hkMin_le
        (k := fun i : Fin (r - 2) ↦ b (idx i)) (u := fun i : Fin (r - 2) ↦ u_fn (idx i))
      let U_pref : ℕ := ∑ i : Fin (r - 2), u_fn (idx i)
      let S_pref : ℕ := U_pref - (r - 3) * (r - 1)
      have hS_bound : matchingCliqueBound r kMinPref (r * kMinPref + S_pref) ≤ n - 1 := by
        have hr23 : r - 2 - 1 = r - 3 := by omega
        have h1 : matchingCliqueBound r kMinPref (r * kMinPref + S_pref) ≤
            ∑ i : Fin (r - 2), f_fn (idx i) := by
          dsimp only [S_pref, U_pref, f_fn]; rw [← hr23]; exact hsum_f_pref
        omega
      have hsum_b_pref : ∑ i : Fin (r - 2), b (idx i) ≤ (r - 3) * (n - 1) + kMinPref := by
        have hr2_eq : r - 3 + 1 = r - 2 := by omega
        rw [← Equiv.sum_comp (finCongr hr2_eq) (fun i : Fin (r - 2) ↦ b (idx i)),
          Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin (r - 3), b (idx (finCongr hr2_eq i.castSucc)) ≤ (r - 3) * (n - 1) :=
          (Finset.sum_le_sum fun i _ ↦ hb_le _).trans (by simp)
        have h2 : b (idx (finCongr hr2_eq (Fin.last (r - 3)))) = kMinPref := by congr 1
        omega
      have hW_split : r * (∑ i : Fin (r - 2), b (idx i)) + U_pref +
          (U (Fin.castLE (by omega) idxLast)).card = N := by
        have hU1 : ∑ i : Fin (r - 1), (U (Fin.castLE (by omega) i)).card =
            (∑ i : Fin (r - 2), (U (Fin.castLE (by omega) (idx i))).card) +
              (U (Fin.castLE (by omega) idxLast)).card := by
          rw [← Equiv.sum_comp (finCongr hr1_eq)
              (fun i : Fin (r - 1) ↦ (U (Fin.castLE (by omega) i)).card), Fin.sum_univ_castSucc]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by congr 2) (by congr 2)
        have hU2 : ∑ i : Fin (r - 2), (U (Fin.castLE (by omega) (idx i))).card =
            r * (∑ i : Fin (r - 2), b (idx i)) + U_pref := by
          dsimp only [U_pref]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ hU_eq (idx i)
        have hN1 : ∑ i : Fin (r - 1), (U (Fin.castLE (by omega) i)).card = N := by
          rw [← hsum_card]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hU_cast i]
        omega
      have hW_ge_rn : r * n ≤ (U (Fin.castLE (by omega) idxLast)).card :=
        roberts_pred_r_arith_small hr hnr hkMin_pos (hb_le _) hsum_b_pref hS_bound
          (hN ▸ hW_split)
      have hf_last_ge : n ≤ f_fn idxLast := roberts_pred_r_arith_last hr (hb_pos _) hlast_big
        (by rw [← hU_eq idxLast]; exact hW_ge_rn)
      let m : Fin (r - 1) → ℕ := fun i ↦ if i = idxLast then n else 0
      have hsum_m : ∑ i : Fin (r - 1), m i + (U ⟨r - 1, by omega⟩).card = n := by
        rw [hUe, Finset.card_empty, add_zero, Finset.sum_eq_single idxLast
          (fun i _ hi ↦ by simp [m, hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [m]
      have hmatch_m : ∀ i : Fin (r - 1), cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑
          G.induce (U (Fin.castLE (by omega) i) : Set V) := fun i ↦ by
        by_cases hi : i = idxLast
        · rw [show m i = n by dsimp only [m]; simp [hi]]
          exact cliqueUnion_const_isContained_of_le (hi ▸ hf_last_ge) (hmatch_f i)
        · rw [show m i = 0 by dsimp only [m]; simp [hi]]
          exact cliqueUnion_const_isContained_zero _ 2
      have hcard_m : ∀ i : Fin (r - 1), n + m i ≤ (U (Fin.castLE (by omega) i)).card := fun i ↦ by
        by_cases hi : i = idxLast
        · have : 2 * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
          rw [show m i = n by dsimp only [m]; simp [hi], hi]; omega
        · have hi_lt : i.val < r - 2 := by
            have := i.isLt; have hne : i.val ≠ r - 2 := fun h ↦ hi (Fin.ext h); omega
          have hbi := hpref_big ⟨i.val, hi_lt⟩
          rw [show (⟨(⟨i.val, hi_lt⟩ : Fin (r - 2)).val, by omega⟩ : Fin (r - 1)) = i from
            Fin.ext rfl] at hbi
          have hrki := hrk_le i
          rw [show m i = 0 by dsimp only [m]; simp [hi]]; omega
      exact hnoG (cliqueUnion_const_isContained_of_matching_parts (by omega) hdisjU hadjU
        m hsum_m hmatch_m hcard_m)

private lemma roberts_M_card_le {r n Rrr : ℕ} (hr : 4 ≤ r) (hn : 1 ≤ n) (hR : Rrr ≤ n) :
    ((r - 1) * n - 1) * r + Rrr ≤ (r ^ 2 - r + 1) * n - r + 1 := by
  have h1 : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
  have h2 : 2 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r (by omega)
  have h3 : r ≤ (r ^ 2 - r + 1) * n := by
    have h3' : r ≤ r ^ 2 - r + 1 := by omega
    exact h3'.trans (Nat.le_mul_of_pos_right _ hn)
  have h4 : 1 ≤ (r - 1) * n := Nat.mul_pos (by omega) hn
  zify [h1, h3, h4, show 1 ≤ r by omega]
  have hid : (((r : ℤ) - 1) * n - 1) * r + n = ((r : ℤ) ^ 2 - r + 1) * n - r := by ring
  nlinarith

/-- **Roberts' Theorem (2017)** (`connectedEdgeRamseyNumber₂` form): for all `4 ≤ r` and
`cliqueRamsey r r ≤ n`,
$$R_2\bigl(c(n K_r)\bigr) = (r^2 - r + 1) n - r + 1.$$ -/
theorem connectedEdgeRamseyNumber₂_cliqueUnion_const {r n : ℕ} (hr : 4 ≤ r)
    (hn : cliqueRamsey r r ≤ n) :
    connectedEdgeRamseyNumber₂
        (cliqueUnion (fun _ : Fin n ↦ r)) (cliqueUnion (fun _ : Fin n ↦ r)) =
      (r ^ 2 - r + 1) * n - r + 1 := by
  have hnr : r ≤ n := (le_cliqueRamsey_diag r).trans hn
  refine le_antisymm ?_ (le_connectedEdgeRamseyNumber₂_cliqueUnion (by omega) (by omega))
  rw [connectedEdgeRamseyNumber₂_le_iff_forall_or_compl]
  set N := (r ^ 2 - r + 1) * n - r + 1
  intro G
  by_contra! hno
  rcases hno with ⟨hnoG_ext, hnoGc_ext⟩
  wlog hGconn : G.Connected generalizing G
  · rcases connected_or_compl_connected G with hG | hGc
    · exact this G hnoG_ext hnoGc_ext hG
    · exact this Gᶜ hnoGc_ext (by rwa [compl_compl]) hGc
  have hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ r) ⊑ G :=
    fun h ↦ hnoG_ext ((hasConnectedExtension_iff_isContained_of_connected hGconn _).mpr h)
  have hM_card : ((r - 1) * n - 1) * r + cliqueRamsey r r ≤ Nat.card (Fin N) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact roberts_M_card_le hr (by omega) hn
  obtain ⟨a, b_init, hab, ha_cont, hb_cont⟩ := exists_monochromatic_cliqueUnion_of_card_ge G
    (M := (r - 1) * n) (Nat.mul_pos (by omega) (by omega)) hM_card
  have ha_lt : a < n := by
    by_contra! hle
    exact hnoG (cliqueUnion_const_isContained_of_le hle ha_cont)
  have hb_ge : (r - 2) * n + 1 ≤ b_init := by
    have hmul : (r - 1) * n = (r - 2) * n + n := by
      have h1 : (r - 2) + 1 = r - 1 := by omega
      rw [← h1, Nat.add_mul, Nat.one_mul]
    omega
  have hk_ge : (r - 2) * n + 1 ≤ maxCliquePacking Gᶜ r :=
    hb_ge.trans (le_maxCliquePacking (by omega) hb_cont)
  classical
  let w : Gᶜ.ConnectedComponent → ℕ := fun C ↦ maxCliquePacking (Gᶜ.induce C.supp) r
  let S₀ : Finset Gᶜ.ConnectedComponent := Finset.univ.filter fun C ↦ 1 ≤ w C
  have hw_pos : ∀ C ∈ S₀, 1 ≤ w C := fun C hC ↦ (Finset.mem_filter.mp hC).2
  have hw_le : ∀ C ∈ S₀, w C ≤ n - 1 := fun C _ ↦ by
    by_contra! hle
    have hC : cliqueUnion (fun _ : Fin n ↦ r) ⊑ Gᶜ.induce C.supp :=
      cliqueUnion_const_isContained_of_le (by omega : n ≤ w C)
        (cliqueUnion_maxCliquePacking_isContained _ r)
    exact hnoGc_ext ((hasConnectedExtension_iff_exists_connectedComponent Gᶜ _).mpr ⟨C, hC⟩)
  have hk_sum_S₀ : ∑ C ∈ S₀, w C = maxCliquePacking Gᶜ r := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun C : Gᶜ.ConnectedComponent ↦ 1 ≤ w C) (f := w)
    have hzero : ∑ C ∈ Finset.univ.filter (fun C : Gᶜ.ConnectedComponent ↦ ¬ 1 ≤ w C), w C = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        have := (Finset.mem_filter.mp hC).2
        omega
    rw [maxCliquePacking_eq_sum_connectedComponent Gᶜ (by omega)]
    have hsum_eq : (∑ C ∈ S₀, w C) = ∑ C : Gᶜ.ConnectedComponent, w C := by
      rw [← hsplit, hzero, add_zero]
    exact hsum_eq.trans (by congr!)
  have hS₀_card : r - 1 ≤ S₀.card := by
    by_contra! hlt
    have hle : ∑ C ∈ S₀, w C ≤ (r - 2) * (n - 1) := by
      calc ∑ C ∈ S₀, w C ≤ ∑ _C ∈ S₀, (n - 1) := Finset.sum_le_sum fun C hC ↦ hw_le C hC
        _ = S₀.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (r - 2) * (n - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (r - 2) * (n - 1) ≤ (r - 2) * n := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨s, P, hs, hdisj, hunion, _, hb_pos, hb_le, hb_anti, hm_pair⟩ :=
    exists_balanced_part_partition (by omega : 1 ≤ r - 1) hS₀_card hw_pos hw_le
  let b : Fin s → ℕ := fun i ↦ ∑ C ∈ P i, w C
  have hsum_all : ∑ i : Fin s, b i = maxCliquePacking Gᶜ r := by
    rw [← hk_sum_S₀, ← hunion, Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  let V' : Finset Gᶜ.ConnectedComponent := Finset.univ \ S₀
  have hV'_disj : ∀ i : Fin s, Disjoint (P i) V' := fun i ↦
    Finset.disjoint_left.mpr fun C hCP hCV' ↦
      (Finset.mem_sdiff.mp hCV').2 (hunion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hCP⟩)
  have hV'_zero : ∀ C ∈ V', w C = 0 := fun C hC ↦ by
    have hnot := (Finset.mem_filter.not.mp (Finset.mem_sdiff.mp hC).2)
    have : ¬ 1 ≤ w C := fun h1 ↦ hnot ⟨Finset.mem_univ C, h1⟩
    omega
  have hcover_all : ∀ C : Gᶜ.ConnectedComponent, (∃ i : Fin s, C ∈ P i) ∨ C ∈ V' := fun C ↦ by
    by_cases hC : C ∈ S₀
    · rw [← hunion, Finset.mem_biUnion] at hC
      obtain ⟨i, -, hi⟩ := hC
      exact Or.inl ⟨i, hi⟩
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ C, hC⟩)
  by_cases hs_gt : r + 1 ≤ s
  · exact roberts_case_gt_r hr hs_gt hnoG hdisj (fun _ ↦ rfl) hb_anti
      (hm_pair.resolve_left (by omega))
  · by_cases hs_eq : s = r
    · let e : Fin r ≃ Fin s := finCongr hs_eq.symm
      let P₀ : Fin r → Finset Gᶜ.ConnectedComponent := P ∘ e
      let b₀ : Fin r → ℕ := b ∘ e
      exact roberts_case_eq_r hr hnoG (P := P₀)
        (fun i j hij ↦ hdisj (e.injective.ne hij))
        (fun i ↦ hV'_disj (e i)) hV'_zero
        (fun C ↦ (hcover_all C).imp (fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa [P₀] using hi⟩) id)
        (b := b₀) (fun _ ↦ rfl) (fun i ↦ hb_pos (e i)) (fun i ↦ hb_le (e i))
        (fun i j hij ↦ hb_anti (show e i ≤ e j from
          Fin.le_def.mpr (by simpa [e] using Fin.le_def.mp hij)))
        (fun i j hij ↦ hm_pair.resolve_left (by omega) (e i) (e j) (e.injective.ne hij))
        N (Fintype.card_fin N) rfl
    · have hs_pred : s = r - 1 := by omega
      let e : Fin (r - 1) ≃ Fin s := finCongr hs_pred.symm
      let P₀ : Fin (r - 1) → Finset Gᶜ.ConnectedComponent := P ∘ e
      let b₀ : Fin (r - 1) → ℕ := b ∘ e
      exact roberts_case_pred_r hr hnoG (P := P₀)
        (fun i j hij ↦ hdisj (e.injective.ne hij))
        (fun i ↦ hV'_disj (e i)) hV'_zero
        (fun C ↦ (hcover_all C).imp (fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa [P₀] using hi⟩) id)
        (b := b₀) (fun _ ↦ rfl) (fun i ↦ hb_pos (e i)) (fun i ↦ hb_le (e i))
        (fun i j hij ↦ hb_anti (show e i ≤ e j from
          Fin.le_def.mpr (by simpa [e] using Fin.le_def.mp hij)))
        (by
          have hsum_e : ∑ i : Fin (r - 1), b₀ i = ∑ j : Fin s, b j :=
            Equiv.sum_comp e b
          omega)
        hn N (Fintype.card_fin N) rfl

/-- **Roberts' Theorem (2017)** (`connectedMulticolorRamsey 2` form): for all `4 ≤ r` and
`cliqueRamsey r r ≤ n`,
$$R_2\bigl(c(n K_r)\bigr) = (r^2 - r + 1) n - r + 1.$$ -/
theorem connectedMulticolorRamsey_two_cliqueUnion_const {r n : ℕ} (hr : 4 ≤ r)
    (hn : cliqueRamsey r r ≤ n) :
    connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin n ↦ r)) =
      (r ^ 2 - r + 1) * n - r + 1 := by
  rw [connectedMulticolorRamsey_two]
  exact connectedEdgeRamseyNumber₂_cliqueUnion_const hr hn

/-! ### 4. Concrete `[Nontrivial]` Threshold Separation Witness -/

/-- Concrete `[Nontrivial]` witness for Roberts' theorem at `r = 4, n = 18 = R(4, 4)`:
evaluates `connectedMulticolorRamsey 2 (18 K_4) = 231` and exhibits strict `IsConnectedEdgeRamsey`
threshold separation between `⊤ : SimpleGraph (Fin 231)` and `⊤ : SimpleGraph (Fin 230)`. -/
theorem exists_nontrivial_connectedCliqueMatching_witness :
    Nontrivial (Fin 231) ∧
      connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 18 ↦ 4)) = 231 ∧
      (⊤ : SimpleGraph (Fin 231)).IsConnectedEdgeRamsey
        (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 18 ↦ 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 230)).IsConnectedEdgeRamsey
        (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 18 ↦ 4)) := by
  have h231 : connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 18 ↦ 4)) = 231 := by
    have h := connectedMulticolorRamsey_two_cliqueUnion_const (r := 4) (n := 18)
      (by decide) (by rw [cliqueRamsey_four_four])
    simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using h
  refine ⟨inferInstance, h231, ?_, ?_⟩
  · exact connectedEdgeRamseyNumber_le_iff.mp
      (le_of_eq (by simpa [connectedMulticolorRamsey_def] using h231))
  · intro h230
    rw [← connectedEdgeRamseyNumber_le_iff, ← connectedMulticolorRamsey_def, h231] at h230
    omega

end RobertsTheorem

end SimpleGraph
