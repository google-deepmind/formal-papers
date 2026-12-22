/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Permutations Without Adjacent Equal Colors

Combinatorial characterization of finite lists and finite sets of colored items admitting an
ordering in which no two consecutive items share the same color:

1. **List chain characterization (`List.HasNonAdjColorPerm`)**: a list `L : List ι` admits a
   permutation `L'` whose color projection `L'.map c` satisfies `List.IsChain (· ≠ ·)` if and
   only if every color `g : κ` occurs at most `(L.length + 1) / 2` times, i.e.,
   `2 * count_g(L) ≤ L.length + 1` (`List.hasNonAdjColorPerm_iff`).
2. **Finite-set characterization and `Equiv` bridge (`Finset.HasNonAdjColorPerm`)**: equivalence
   between `B.HasNonAdjColorPerm c`, the counting bound `|B^g| ≤ |B^o| + 1` for every color `g`
   (and for any most-frequent color of `B`), and the existence of a bijection
   `π : ↥B ≃ Fin B.card` satisfying `c i = c j → (π i).1 ≠ (π j).1 + 1`.
3. **Tight color (`Finset.tightColor`)**: the unique color `g` (if any) saturating
   `2 * |B^g| = |B| + 1` (`Finset.tightColor_eq_some_iff`, `Finset.tightColor_unique`), governing
   single-element insertion (`Finset.hasNonAdjColorPerm_insert_iff`) and removable items
   (`Finset.color_eq_tightColor_of_erase_hasNonAdjColorPerm`).
4. **Non-vacuity and sharpness witnesses**: concrete valid/invalid colorings on `Fin 3`
   illustrating tightness and deletion sensitivity.

## Main declarations

- `List.HasNonAdjColorPerm`, `List.hasNonAdjColorPerm_def`, `List.hasNonAdjColorPerm_iff`.
- `Finset.HasNonAdjColorPerm`, `Finset.hasNonAdjColorPerm_def`, `Finset.hasNonAdjColorPerm_iff`,
  `Finset.hasNonAdjColorPerm_iff_card_le`, `Finset.hasNonAdjColorPerm_iff_of_maxFreq`,
  `Finset.hasNonAdjColorPerm_iff_exists_equiv`.
- `Finset.tightColor`, `Finset.tightColor_eq_some_iff`, `Finset.tightColor_eq_none_iff`,
  `Finset.tightColor_unique`, `Finset.hasNonAdjColorPerm_insert_iff`,
  `Finset.color_eq_tightColor_of_erase_hasNonAdjColorPerm`,
  `Finset.hasNonAdjColorPerm_erase_of_eq_tightColor`.

## References

* Renan F. F. da Silva, Yulle G. F. Borges, Rafael C. S. Schouery, *Fast Neighborhood Search
  Heuristics for the Colored Bin Packing Problem*, arXiv:2310.04471 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace List

section ListNonAdj

variable {ι κ : Type*}

/-- A list `L : List ι` admits a non-adjacent coloring permutation under `c : ι → κ` if some
permutation `L'` of `L` has pairwise distinct adjacent colors along `L'.map c`. -/
@[expose] def HasNonAdjColorPerm (L : List ι) (c : ι → κ) : Prop :=
  ∃ L' : List ι, L'.Perm L ∧ (L'.map c).IsChain (· ≠ ·)

/-- Definitional unfolding of `List.HasNonAdjColorPerm`. -/
theorem hasNonAdjColorPerm_def (L : List ι) (c : ι → κ) :
    L.HasNonAdjColorPerm c = ∃ L' : List ι, L'.Perm L ∧ (L'.map c).IsChain (· ≠ ·) :=
  rfl

@[simp]
theorem hasNonAdjColorPerm_nil (c : ι → κ) : ([] : List ι).HasNonAdjColorPerm c :=
  ⟨[], Perm.refl _, IsChain.nil⟩

@[simp]
theorem hasNonAdjColorPerm_singleton (x : ι) (c : ι → κ) : [x].HasNonAdjColorPerm c :=
  ⟨[x], Perm.refl _, IsChain.singleton _⟩

/-- `List.HasNonAdjColorPerm` is invariant under list permutations. -/
theorem HasNonAdjColorPerm.perm {L₁ L₂ : List ι} {c : ι → κ} (h : L₁.HasNonAdjColorPerm c)
    (hp : L₁.Perm L₂) : L₂.HasNonAdjColorPerm c :=
  let ⟨L', hL', hc⟩ := h
  ⟨L', hL'.trans hp, hc⟩

private lemma countP_eq_head_add_chain [DecidableEq κ] (c : ι → κ) (g : κ) :
    ∀ L : List ι, (L.map c).IsChain (· ≠ ·) →
      2 * L.countP (fun x ↦ decide (c x = g)) +
        (if ∃ a, L.head? = some a ∧ c a = g then 0 else 1) ≤ L.length + 1
  | [], _ => by simp
  | [a], _ => by
    simp only [countP_cons, countP_nil, head?_cons, Option.some.injEq, exists_eq_left',
      length_singleton]
    by_cases hca : c a = g <;> simp [hca]
  | a :: b :: t, hc => by
    have hc_ab : c a ≠ c b := (isChain_cons_cons.mp (by simpa using hc)).1
    have hc_bt : ((b :: t).map c).IsChain (· ≠ ·) :=
      (isChain_cons_cons.mp (by simpa using hc)).2
    have ih := countP_eq_head_add_chain c g (b :: t) hc_bt
    simp only [head?_cons, Option.some.injEq, exists_eq_left'] at ih ⊢
    by_cases hca : c a = g
    · have hcb : c b ≠ g := fun h ↦ hc_ab (hca.trans h.symm)
      have hcnt_ab : (a :: b :: t).countP (fun x ↦ decide (c x = g)) =
          (b :: t).countP (fun x ↦ decide (c x = g)) + 1 := by
        simp [hca]
      rw [hcnt_ab, length_cons]
      simp only [hca, hcb, ↓reduceIte] at ih ⊢
      omega
    · have hcnt_ab : (a :: b :: t).countP (fun x ↦ decide (c x = g)) =
          (b :: t).countP (fun x ↦ decide (c x = g)) := by
        simp [hca]
      rw [hcnt_ab, length_cons]
      simp only [hca, ↓reduceIte] at ih ⊢
      by_cases hcb : c b = g
      · simp only [hcb, ↓reduceIte] at ih; omega
      · simp only [hcb, ↓reduceIte] at ih; omega

private lemma countP_le_of_isChain [DecidableEq κ] {L : List ι} {c : ι → κ}
    (hc : (L.map c).IsChain (· ≠ ·)) (g : κ) :
    2 * L.countP (fun x ↦ decide (c x = g)) ≤ L.length + 1 := by
  have h := countP_eq_head_add_chain c g L hc
  split_ifs at h <;> omega

private lemma countP_sum_le_length [DecidableEq κ] {L : List ι} {c : ι → κ} {g₁ g₂ : κ}
    (hne : g₁ ≠ g₂) :
    L.countP (fun x ↦ decide (c x = g₁)) + L.countP (fun x ↦ decide (c x = g₂)) ≤ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [countP_cons, length_cons]
    split_ifs with h1 h2
    · exact False.elim (hne ((decide_eq_true_eq.mp h1).symm.trans (decide_eq_true_eq.mp h2)))
    · omega
    · omega
    · omega

private lemma exists_perm_isChain_aux [DecidableEq κ] (c : ι → κ) :
    ∀ (n : ℕ) (L : List ι) (prev : Option κ),
      L.length = n →
      (∀ g : κ, 2 * L.countP (fun x ↦ decide (c x = g)) ≤ L.length + 1) →
      (∀ p : κ, prev = some p → 2 * L.countP (fun x ↦ decide (c x = p)) ≤ L.length) →
      ∃ L' : List ι, L'.Perm L ∧ (L'.map c).IsChain (· ≠ ·) ∧
        ∀ x ∈ L'.head?, some (c x) ≠ prev := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L prev hlen hbound hprev
    cases L with
    | nil => exact ⟨[], Perm.refl _, IsChain.nil, by simp⟩
    | cons hd tl =>
      let cnt (k : κ) : ℕ := (hd :: tl).countP (fun x ↦ decide (c x = k))
      let cand := (hd :: tl).filter (fun x ↦ decide (some (c x) ≠ prev))
      have hcand_ne : cand ≠ [] := by
        intro hnil
        have hall : ∀ x ∈ hd :: tl, some (c x) = prev := by
          intro x hx
          have hnot : x ∉ cand := by simp [hnil]
          simp only [cand, mem_filter, decide_eq_true_eq, not_and, not_not] at hnot
          exact hnot hx
        have hhd := hall hd mem_cons_self
        have hcnt : (hd :: tl).countP (fun x ↦ decide (c x = c hd)) = (hd :: tl).length := by
          rw [countP_eq_length]
          intro x hx
          exact decide_eq_true (Option.some.inj ((hall x hx).trans hhd.symm))
        have hle := hprev (c hd) hhd.symm
        rw [hcnt, length_cons] at hle
        omega
      have hex : ∃ a ∈ cand, ∀ b ∈ cand, cnt (c b) ≤ cnt (c a) := by
        have hmax_fn : ∀ l : List ι, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, cnt (c b) ≤ cnt (c a) := by
          intro l
          induction l with
          | nil => intro h; exact False.elim (h rfl)
          | cons u v ihv =>
            intro _
            cases v with
            | nil => exact ⟨u, mem_cons_self, fun b hb ↦ by
                simp only [mem_cons, not_mem_nil, or_false] at hb; subst hb; rfl⟩
            | cons v₀ vt =>
              obtain ⟨m, hm, hmax⟩ := ihv (cons_ne_nil _ _)
              by_cases hum : cnt (c u) ≤ cnt (c m)
              · exact ⟨m, mem_cons_of_mem u hm, fun b hb ↦ by
                  rcases mem_cons.mp hb with rfl | hb'
                  · exact hum
                  · exact hmax b hb'⟩
              · exact ⟨u, mem_cons_self, fun b hb ↦ by
                  rcases mem_cons.mp hb with rfl | hb'
                  · exact le_rfl
                  · exact le_trans (hmax b hb') (Nat.le_of_not_ge hum)⟩
        exact hmax_fn cand hcand_ne
      obtain ⟨a, ha_cand, ha_max⟩ := hex
      have ha_mem : a ∈ hd :: tl := (mem_filter.mp ha_cand).1
      have ha_ne_prev : some (c a) ≠ prev := by
        simpa [cand] using (mem_filter.mp ha_cand).2
      let L₁ := (hd :: tl).erase a
      have hperm_a : (a :: L₁).Perm (hd :: tl) := (perm_cons_erase ha_mem).symm
      have hlen1 : L₁.length + 1 = (hd :: tl).length := length_erase_add_one ha_mem
      have hlen1_lt : L₁.length < n := by omega
      have hca_bound : 2 * L₁.countP (fun x ↦ decide (c x = c a)) ≤ L₁.length := by
        have hcp := hperm_a.countP_eq (fun x ↦ decide (c x = c a))
        rw [countP_cons] at hcp
        simp only [decide_true, ↓reduceIte] at hcp
        have hba := hbound (c a)
        omega
      have hbound1 : ∀ g : κ, 2 * L₁.countP (fun x ↦ decide (c x = g)) ≤ L₁.length + 1 := by
        intro g
        by_cases hga : g = c a
        · subst hga; omega
        · have hcp : L₁.countP (fun x ↦ decide (c x = g)) =
              (hd :: tl).countP (fun x ↦ decide (c x = g)) := by
            have := hperm_a.countP_eq (fun x ↦ decide (c x = g))
            rw [countP_cons] at this
            simp only [decide_eq_true_eq, Ne.symm hga, ↓reduceIte, add_zero] at this
            exact this
          rw [hcp]
          by_cases hgp : prev = some g
          · have := hprev g hgp; omega
          · by_cases hpos : ∃ y ∈ hd :: tl, c y = g
            · obtain ⟨y, hy_mem, hy_col⟩ := hpos
              have hy_cand : y ∈ cand := by
                simp only [cand, mem_filter, decide_eq_true_eq]
                exact ⟨hy_mem, fun heq ↦ hgp (heq.symm.trans (by simp [hy_col]))⟩
              have hle_a := ha_max y hy_cand
              rw [hy_col] at hle_a
              have hsum := countP_sum_le_length (L := hd :: tl) (c := c) hga
              change cnt g + cnt (c a) ≤ (hd :: tl).length at hsum
              change cnt g ≤ cnt (c a) at hle_a
              change 2 * cnt g ≤ L₁.length + 1
              omega
            · have hzero : (hd :: tl).countP (fun x ↦ decide (c x = g)) = 0 := by
                rw [countP_eq_zero]
                intro y hy
                simp only [decide_eq_true_eq]
                exact fun heq ↦ hpos ⟨y, hy, heq⟩
              omega
      have hprev1 : ∀ p : κ, some (c a) = some p →
          2 * L₁.countP (fun x ↦ decide (c x = p)) ≤ L₁.length := by
        intro p hp
        cases Option.some.inj hp
        exact hca_bound
      obtain ⟨L₁', hL₁'_perm, hL₁'_chain, hL₁'_head⟩ :=
        ih L₁.length hlen1_lt L₁ (some (c a)) rfl hbound1 hprev1
      refine ⟨a :: L₁', (hL₁'_perm.cons a).trans hperm_a, ?_, ?_⟩
      · cases hL₁' : L₁' with
        | nil => exact IsChain.singleton _
        | cons b bt =>
          have hchain' : (map c (b :: bt)).IsChain (· ≠ ·) := hL₁' ▸ hL₁'_chain
          have hb_ne := hL₁'_head b (by simp [hL₁'])
          have hca_cb : c a ≠ c b := fun heq ↦ hb_ne (congrArg some heq.symm)
          simpa using IsChain.cons_cons hca_cb hchain'
      · intro x hx
        simp only [head?_cons, Option.mem_some] at hx
        subst hx
        exact ha_ne_prev

/-- **Color-alternation chain theorem**: a list `L : List ι` can be permuted so that no two
adjacent elements share the same color under `c : ι → κ` if and only if every color `g : κ`
appears at most `(L.length + 1) / 2` times in `L` (`2 * count g ≤ L.length + 1`). -/
theorem hasNonAdjColorPerm_iff (L : List ι) (c : ι → κ) [DecidableEq κ] :
    L.HasNonAdjColorPerm c ↔
      ∀ g : κ, 2 * L.countP (fun x ↦ decide (c x = g)) ≤ L.length + 1 := by
  constructor
  · rintro ⟨L', hperm, hchain⟩ g
    rw [← hperm.countP_eq, ← hperm.length_eq]
    exact countP_le_of_isChain hchain g
  · intro hbound
    obtain ⟨L', hperm, hchain, _⟩ :=
      exists_perm_isChain_aux c L.length L none rfl hbound (fun _ h ↦ by cases h)
    exact ⟨L', hperm, hchain⟩

end ListNonAdj

end List

namespace Finset

section FinsetNonAdj

variable {ι κ : Type*}

/-- A finite set `B : Finset ι` admits a non-adjacent coloring permutation under `c : ι → κ` if
its element list admits a permutation whose color sequence has pairwise distinct adjacent entries.
-/
@[expose] def HasNonAdjColorPerm (B : Finset ι) (c : ι → κ) : Prop :=
  B.toList.HasNonAdjColorPerm c

/-- Definitional unfolding of `Finset.HasNonAdjColorPerm`. -/
theorem hasNonAdjColorPerm_def (B : Finset ι) (c : ι → κ) :
    B.HasNonAdjColorPerm c = B.toList.HasNonAdjColorPerm c :=
  rfl

@[simp]
theorem hasNonAdjColorPerm_empty (c : ι → κ) : (∅ : Finset ι).HasNonAdjColorPerm c := by
  simp [hasNonAdjColorPerm_def]

@[simp]
theorem hasNonAdjColorPerm_singleton (x : ι) (c : ι → κ) :
    ({x} : Finset ι).HasNonAdjColorPerm c := by
  simp [hasNonAdjColorPerm_def]

private lemma toList_countP_eq_card_filter (B : Finset ι) (p : ι → Bool) :
    B.toList.countP p = (B.filter (fun x ↦ p x = true)).card := by
  classical
  have hfp : (B.toList.filter p).Perm (B.filter (fun x ↦ p x = true)).toList := by
    refine List.perm_of_nodup_nodup_toFinset_eq (B.nodup_toList.filter p) (nodup_toList _) ?_
    ext x
    simp
  rw [List.countP_eq_length_filter, hfp.length_eq, length_toList]

/-- Counting characterization on finite sets: `B.HasNonAdjColorPerm c` holds iff every color `g`
satisfies `2 * #{i ∈ B | c i = g} ≤ B.card + 1`. -/
theorem hasNonAdjColorPerm_iff (B : Finset ι) (c : ι → κ) [DecidableEq κ] :
    B.HasNonAdjColorPerm c ↔
      ∀ g : κ, 2 * (B.filter fun i ↦ c i = g).card ≤ B.card + 1 := by
  rw [hasNonAdjColorPerm_def, List.hasNonAdjColorPerm_iff]
  refine forall_congr' fun g ↦ ?_
  have hc := toList_countP_eq_card_filter B (fun i ↦ decide (c i = g))
  simp only [decide_eq_true_eq] at hc
  rw [hc, length_toList]

/-- Equivalent form comparing items of color `g` against items of colors distinct from `g`:
`|B^g| ≤ |B^o| + 1` for all `g : κ`. -/
theorem hasNonAdjColorPerm_iff_card_le (B : Finset ι) (c : ι → κ) [DecidableEq κ] :
    B.HasNonAdjColorPerm c ↔
      ∀ g : κ, (B.filter fun i ↦ c i = g).card ≤ (B.filter fun i ↦ c i ≠ g).card + 1 := by
  rw [hasNonAdjColorPerm_iff]
  refine forall_congr' fun g ↦ ?_
  have hpart : (B.filter fun i ↦ c i = g).card + (B.filter fun i ↦ c i ≠ g).card = B.card := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := B) (p := fun i ↦ c i = g)
  omega

/-- For any most-frequent color `g` of `B`, `B.HasNonAdjColorPerm c` holds iff
`|B^g| ≤ |B^o| + 1`. -/
theorem hasNonAdjColorPerm_iff_of_maxFreq {B : Finset ι} {c : ι → κ} [DecidableEq κ] {g : κ}
    (hmax : ∀ h : κ, (B.filter fun i ↦ c i = h).card ≤ (B.filter fun i ↦ c i = g).card) :
    B.HasNonAdjColorPerm c ↔
      (B.filter fun i ↦ c i = g).card ≤ (B.filter fun i ↦ c i ≠ g).card + 1 := by
  rw [hasNonAdjColorPerm_iff_card_le]
  refine ⟨fun H ↦ H g, fun Hg h ↦ ?_⟩
  have h1 := hmax h
  have hp1 : (B.filter fun i ↦ c i = g).card + (B.filter fun i ↦ c i ≠ g).card = B.card := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := B) (p := fun i ↦ c i = g)
  have hp2 : (B.filter fun i ↦ c i = h).card + (B.filter fun i ↦ c i ≠ h).card = B.card := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := B) (p := fun i ↦ c i = h)
  omega

/-- Bijection formulation matching position permutations `π : ↥B ≃ Fin B.card`: no two items of
the same color occupy consecutive positions `(π i).1 = (π j).1 + 1`. -/
theorem hasNonAdjColorPerm_iff_exists_equiv (B : Finset ι) (c : ι → κ) :
    B.HasNonAdjColorPerm c ↔
      ∃ π : ↥B ≃ Fin B.card, ∀ i j : ↥B, c i.val = c j.val → (π i).val ≠ (π j).val + 1 := by
  classical
  constructor
  · rintro ⟨L, hperm, hchain⟩
    have hnodup : L.Nodup := hperm.nodup_iff.mpr B.nodup_toList
    have hlen : L.length = B.card := hperm.length_eq.trans B.length_toList
    have hmem : ∀ x, x ∈ L ↔ x ∈ B := fun x ↦ by rw [hperm.mem_iff, mem_toList]
    let f : Fin L.length → ↥B := fun k ↦ ⟨L[k], (hmem _).mp (List.getElem_mem k.isLt)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hval : L[a.val] = L[b.val] := congrArg Subtype.val hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((hmem x).mpr hx)
      exact ⟨⟨k, hk⟩, Subtype.ext hkx⟩
    let eqvL : Fin L.length ≃ ↥B := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    let π : ↥B ≃ Fin B.card := eqvL.symm.trans (finCongr hlen)
    refine ⟨π, fun i j hcij hsucc ↦ ?_⟩
    have hi_lt : (eqvL.symm i).val < L.length := (eqvL.symm i).isLt
    have hL_j : L[(eqvL.symm j).val] = j.val :=
      congrArg Subtype.val (eqvL.apply_symm_apply j)
    have hL_i : L[(eqvL.symm i).val] = i.val :=
      congrArg Subtype.val (eqvL.apply_symm_apply i)
    have hπ_j : (π j).val = (eqvL.symm j).val := rfl
    have hπ_i : (π i).val = (eqvL.symm i).val := rfl
    have hidx : (eqvL.symm j).val + 1 = (eqvL.symm i).val := by
      rw [← hπ_j, ← hπ_i, hsucc]
    have hrel := (List.isChain_iff_getElem.mp hchain) (eqvL.symm j).val (by
      rw [List.length_map, hidx]; exact hi_lt)
    simp only [List.getElem_map] at hrel
    have heq_elem : L[(eqvL.symm j).val + 1] = L[(eqvL.symm i).val] := by congr 1
    rw [hL_j, heq_elem, hL_i] at hrel
    exact hrel hcij.symm
  · rintro ⟨π, hπ⟩
    let L : List ι := List.ofFn fun k : Fin B.card ↦ (π.symm k).val
    have hnodup : L.Nodup := by
      rw [List.nodup_ofFn]
      intro a b hab
      exact π.symm.injective (Subtype.ext hab)
    have hperm : L.Perm B.toList := by
      refine List.perm_of_nodup_nodup_toFinset_eq hnodup B.nodup_toList ?_
      ext x
      simp only [List.mem_toFinset, List.mem_ofFn, mem_toList, L]
      constructor
      · rintro ⟨k, rfl⟩; exact (π.symm k).property
      · intro hx; exact ⟨π ⟨x, hx⟩, by simp⟩
    refine ⟨L, hperm, ?_⟩
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_map, List.length_ofFn, L] at hk
    simp only [List.getElem_map, List.getElem_ofFn, ne_eq, L]
    intro heq
    have hp := hπ (π.symm ⟨k + 1, hk⟩) (π.symm ⟨k, Nat.lt_of_succ_lt hk⟩) heq.symm
    simp only [Equiv.apply_symm_apply] at hp
    exact hp rfl

/-- The unique tight color of `B` under `c`: `some g` if `2 * #{i ∈ B | c i = g} = B.card + 1`,
and `none` if no color saturates that threshold. -/
@[expose] noncomputable def tightColor (B : Finset ι) (c : ι → κ) : Option κ := by
  classical
  exact if h : ∃ g : κ, 2 * (B.filter fun i ↦ c i = g).card = B.card + 1
    then some (Classical.choose h) else none

/-- At most one color `g` can satisfy `2 * #{i ∈ B | c i = g} = B.card + 1`. -/
theorem tightColor_unique {B : Finset ι} {c : ι → κ} [DecidableEq κ] {g₁ g₂ : κ}
    (h₁ : 2 * (B.filter fun i ↦ c i = g₁).card = B.card + 1)
    (h₂ : 2 * (B.filter fun i ↦ c i = g₂).card = B.card + 1) :
    g₁ = g₂ := by
  classical
  by_contra hne
  have hdisj : Disjoint (B.filter fun i ↦ c i = g₁) (B.filter fun i ↦ c i = g₂) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)
  have hsum : (B.filter fun i ↦ c i = g₁).card + (B.filter fun i ↦ c i = g₂).card ≤ B.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  omega

/-- Characterization of `B.tightColor c = some g`. -/
@[simp, grind =]
theorem tightColor_eq_some_iff {B : Finset ι} {c : ι → κ} [DecidableEq κ] {g : κ} :
    B.tightColor c = some g ↔ 2 * (B.filter fun i ↦ c i = g).card = B.card + 1 := by
  classical
  unfold tightColor
  split_ifs with h
  · have hspec : 2 * (B.filter fun i ↦ c i = Classical.choose h).card = B.card + 1 := by
      convert Classical.choose_spec h
    constructor
    · intro heq
      cases Option.some.inj heq
      exact hspec
    · intro hg
      congr 1
      exact tightColor_unique hspec hg
  · refine ⟨fun h' ↦ ?_, fun hg ↦ False.elim (h ⟨g, ?_⟩)⟩
    · cases h'
    · convert hg

/-- Characterization of `B.tightColor c = none`. -/
@[simp, grind =]
theorem tightColor_eq_none_iff {B : Finset ι} {c : ι → κ} [DecidableEq κ] :
    B.tightColor c = none ↔ ∀ g : κ, 2 * (B.filter fun i ↦ c i = g).card ≠ B.card + 1 := by
  classical
  unfold tightColor
  split_ifs with h
  · constructor
    · intro h'; cases h'
    · intro hall
      rcases h with ⟨g, hg⟩
      exact False.elim (hall g (by convert hg))
  · refine ⟨fun _ g hg ↦ h ⟨g, by convert hg⟩, fun _ ↦ rfl⟩

@[simp]
theorem tightColor_empty (c : ι → κ) : (∅ : Finset ι).tightColor c = none := by
  classical
  rw [tightColor_eq_none_iff]
  simp

@[simp]
theorem tightColor_singleton (x : ι) (c : ι → κ) :
    ({x} : Finset ι).tightColor c = some (c x) := by
  classical
  rw [tightColor_eq_some_iff]
  have hfilt : ({x} : Finset ι).filter (fun i ↦ c i = c x) = {x} := by
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
  rw [hfilt]
  simp

/-- If `|B^g| = |B^o| + 1`, then `tightColor` equals `some g`. -/
theorem tightColor_eq_some_of_card_eq {B : Finset ι} {c : ι → κ} [DecidableEq κ] {g : κ}
    (heq : (B.filter fun i ↦ c i = g).card = (B.filter fun i ↦ c i ≠ g).card + 1) :
    B.tightColor c = some g := by
  rw [tightColor_eq_some_iff]
  have hpart : (B.filter fun i ↦ c i = g).card + (B.filter fun i ↦ c i ≠ g).card = B.card := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := B) (p := fun i ↦ c i = g)
  omega

/-- Insertion characterization: if `B` already has a non-adjacent color permutation and `x ∉ B`,
then `insert x B` preserves the property if and only if `B.tightColor c ≠ some (c x)`. -/
theorem hasNonAdjColorPerm_insert_iff {B : Finset ι} {c : ι → κ} [DecidableEq ι] {x : ι}
    (hB : B.HasNonAdjColorPerm c) (hx : x ∉ B) :
    (insert x B).HasNonAdjColorPerm c ↔ B.tightColor c ≠ some (c x) := by
  classical
  rw [hasNonAdjColorPerm_iff] at hB ⊢
  rw [ne_eq, tightColor_eq_some_iff, card_insert_of_notMem hx]
  constructor
  · intro hins htight
    have hcx := hins (c x)
    have hfilt : (insert x B).filter (fun i ↦ c i = c x) =
        insert x (B.filter fun i ↦ c i = c x) := by
      ext y; simp only [mem_filter, mem_insert]; tauto
    rw [hfilt, card_insert_of_notMem (fun hm ↦ hx (mem_filter.mp hm).1)] at hcx
    omega
  · intro hnot g
    by_cases hgx : g = c x
    · subst hgx
      have hfilt : (insert x B).filter (fun i ↦ c i = c x) =
          insert x (B.filter fun i ↦ c i = c x) := by
        ext y; simp only [mem_filter, mem_insert]; tauto
      rw [hfilt, card_insert_of_notMem (fun hm ↦ hx (mem_filter.mp hm).1)]
      have hbg := hB (c x)
      omega
    · have hfilt : (insert x B).filter (fun i ↦ c i = g) = B.filter (fun i ↦ c i = g) := by
        ext y
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hy, hcy⟩
          · exact False.elim (hgx hcy.symm)
          · exact ⟨hy, hcy⟩
        · rintro ⟨hy, hcy⟩; exact ⟨Or.inr hy, hcy⟩
      rw [hfilt]
      have hbg := hB g
      omega

/-- Every removable item in a tight set has the tight color: if `x ∈ B`, `B.erase x` satisfies
the non-adjacent color condition, and `B.tightColor c = some g`, then `c x = g`. -/
theorem color_eq_tightColor_of_erase_hasNonAdjColorPerm {B : Finset ι} {c : ι → κ} [DecidableEq ι]
    {x : ι} {g : κ} (hx : x ∈ B) (herase : (B.erase x).HasNonAdjColorPerm c)
    (htight : B.tightColor c = some g) : c x = g := by
  classical
  rw [tightColor_eq_some_iff] at htight
  rw [hasNonAdjColorPerm_iff] at herase
  have hg_erase := herase g
  rw [card_erase_of_mem hx] at hg_erase
  by_contra hne
  have hfilt : (B.erase x).filter (fun i ↦ c i = g) = B.filter (fun i ↦ c i = g) := by
    ext y
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hy⟩, hcy⟩; exact ⟨hy, hcy⟩
    · rintro ⟨hy, hcy⟩
      exact ⟨⟨fun heq ↦ hne (heq ▸ hcy), hy⟩, hcy⟩
  rw [hfilt] at hg_erase
  have hpos : 1 ≤ B.card := card_pos.mpr ⟨x, hx⟩
  omega

/-- Removing an item of the tight color preserves `HasNonAdjColorPerm`. -/
theorem hasNonAdjColorPerm_erase_of_eq_tightColor {B : Finset ι} {c : ι → κ} [DecidableEq ι]
    {x : ι} (hx : x ∈ B) (htight : B.tightColor c = some (c x)) :
    (B.erase x).HasNonAdjColorPerm c := by
  classical
  rw [tightColor_eq_some_iff] at htight
  rw [hasNonAdjColorPerm_iff]
  intro g
  rw [card_erase_of_mem hx]
  have hpos : 1 ≤ B.card := card_pos.mpr ⟨x, hx⟩
  by_cases hgx : g = c x
  · subst hgx
    have hfilt : B.filter (fun i ↦ c i = c x) =
        insert x ((B.erase x).filter fun i ↦ c i = c x) := by
      ext y
      simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨hy, hcy⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨⟨hyx, hy⟩, hcy⟩
      · rintro (rfl | ⟨⟨_, hy⟩, hcy⟩)
        · exact ⟨hx, rfl⟩
        · exact ⟨hy, hcy⟩
    have hnot : x ∉ (B.erase x).filter (fun i ↦ c i = c x) := by simp
    have hcard := congrArg card hfilt
    rw [card_insert_of_notMem hnot] at hcard
    omega
  · have hfilt : (B.erase x).filter (fun i ↦ c i = g) = B.filter (fun i ↦ c i = g) := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hy⟩, hcy⟩; exact ⟨hy, hcy⟩
      · rintro ⟨hy, hcy⟩; exact ⟨⟨fun heq ↦ hgx (heq ▸ hcy.symm), hy⟩, hcy⟩
    rw [hfilt]
    have hdisj : Disjoint (B.filter fun i ↦ c i = g) (B.filter fun i ↦ c i = c x) := by
      rw [disjoint_left]
      intro y hy₁ hy₂
      exact hgx ((mem_filter.mp hy₁).2.symm.trans (mem_filter.mp hy₂).2)
    have hsum : (B.filter fun i ↦ c i = g).card + (B.filter fun i ↦ c i = c x).card ≤
        B.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    omega

/-! ### Non-vacuity and sharpness witnesses -/

/-- Valid `Fin 3` non-adjacent color witness: colors `(0, 1, 0)` admit `[0, 1, 2]` with tight
color `0`. -/
private theorem hasNonAdjColorPerm_fin3_witness :
    let c : Fin 3 → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 0
    (univ : Finset (Fin 3)).HasNonAdjColorPerm c ∧
      (univ : Finset (Fin 3)).tightColor c = some 0 := by
  dsimp only
  constructor
  · rw [hasNonAdjColorPerm_iff]
    intro g
    by_cases hg0 : g = 0
    · subst hg0; decide
    · by_cases hg1 : g = 1
      · subst hg1; decide
      · have hfilt : (univ : Finset (Fin 3)).filter
            (fun i ↦ (match i with | 0 => 0 | 1 => 1 | 2 => 0) = g) = ∅ := by
          ext i; fin_cases i <;> simp [Ne.symm hg0, Ne.symm hg1]
        rw [hfilt]
        simp
  · rw [tightColor_eq_some_iff]
    decide

/-- Sharpness witness on `Fin 3`: colors `(0, 0, 0)` fail the non-adjacent color condition. -/
private theorem not_hasNonAdjColorPerm_fin3_witness :
    ¬ (univ : Finset (Fin 3)).HasNonAdjColorPerm (fun _ : Fin 3 ↦ (0 : ℕ)) := by
  rw [hasNonAdjColorPerm_iff]
  push Not
  refine ⟨0, by decide⟩

/-- Deletion sensitivity witness on `Fin 3`: colors `(0, 1, 0)` satisfy `HasNonAdjColorPerm`,
yet erasing element `1` (color `1`) breaks the condition because the remaining two items both
have color `0`. -/
private theorem not_hasNonAdjColorPerm_erase_fin3_witness :
    let c : Fin 3 → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 0
    (univ : Finset (Fin 3)).HasNonAdjColorPerm c ∧
      ¬ ((univ : Finset (Fin 3)).erase 1).HasNonAdjColorPerm c := by
  dsimp only
  constructor
  · exact hasNonAdjColorPerm_fin3_witness.1
  · rw [hasNonAdjColorPerm_iff]
    push Not
    refine ⟨0, by decide⟩

end FinsetNonAdj

end Finset
