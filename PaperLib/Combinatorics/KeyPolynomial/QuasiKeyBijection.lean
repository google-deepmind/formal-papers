module

public import PaperLib.Combinatorics.KeyPolynomial.Kohnert
public import PaperLib.Combinatorics.KeyPolynomial.QuasiKeyTableau

/-!
# Tableau Criterion for Left-Swaps and Flattening Fibers

This module develops the left-swap and flattening-fiber infrastructure underlying the
Assaf--Searles bijection between Kohnert diagrams and quasi-key tableaux over quasi-left-swaps:
the tableau (Bruhat) criterion characterizing `IsLeftSwap α β` via prefix threshold counts
`compGeCount α v m = |{i ≤ m | v ≤ α i}|`, injectivity of `flat` on `qlswap α`, and existence of
a unique dominance-minimum in every nonempty flattening fiber of `lswap α`.

## Main declarations

- `KeyPolynomial.compGeCount`, `KeyPolynomial.isLeftSwap_iff_compGeCount`: prefix threshold counts
  and the tableau criterion for left-swaps.
- `KeyPolynomial.nonzeroRows`, `KeyPolynomial.flat_eq_ofFn_orderEmb`,
  `KeyPolynomial.compDominates_iff_orderEmb_le_of_flat_eq`, `KeyPolynomial.flat_injOn_qlswap`,
  `KeyPolynomial.exists_mem_qlswap_of_mem_lswap`: flattening via nonzero row positions and existence
  of dominance-minimal quasi-left-swaps in every flattening fiber.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Tableau Criterion for Left-Swaps and Flattening Fibers -/

section TableauCriterion

variable {n : ℕ}

/-- The number of indices `i ≤ m` with `v ≤ α i`. -/
def compGeCount (α : Fin n → ℕ) (v : ℕ) (m : Fin n) : ℕ :=
  ((Finset.Iic m).filter fun i ↦ v ≤ α i).card

/-- Defining equation for `compGeCount`. -/
theorem compGeCount_def (α : Fin n → ℕ) (v : ℕ) (m : Fin n) :
    compGeCount α v m = ((Finset.Iic m).filter fun i ↦ v ≤ α i).card := rfl

private lemma compGeCount_comp_swap {α : Fin n → ℕ} {i j : Fin n} (hij : i < j)
    (hα : α i < α j) (v : ℕ) (m : Fin n) :
    compGeCount (α ∘ Equiv.swap i j) v m =
      compGeCount α v m + if α i < v ∧ v ≤ α j ∧ i ≤ m ∧ m < j then 1 else 0 := by
  rw [compGeCount_def, compGeCount_def]
  by_cases hmi : m < i
  · have hcond : ¬ (α i < v ∧ v ≤ α j ∧ i ≤ m ∧ m < j) := fun h ↦ not_le_of_gt hmi h.2.2.1
    simp only [hcond, ite_false, Nat.add_zero]
    congr 1
    refine Finset.filter_congr fun k hk ↦ ?_
    have hki : k < i := lt_of_le_of_lt (Finset.mem_Iic.mp hk) hmi
    have hkj : k < j := hki.trans hij
    simp [Equiv.swap_apply_of_ne_of_ne hki.ne hkj.ne]
  · push Not at hmi
    by_cases hmj : m < j
    · have hi_mem : i ∈ Finset.Iic m := Finset.mem_Iic.mpr hmi
      have hsplit : ∀ f : Fin n → ℕ,
          ((Finset.Iic m).filter fun k ↦ v ≤ f k).card =
            (((Finset.Iic m).erase i).filter fun k ↦ v ≤ f k).card +
              if v ≤ f i then 1 else 0 := by
        intro f
        have h1 : Finset.Iic m = insert i ((Finset.Iic m).erase i) :=
          (Finset.insert_erase hi_mem).symm
        conv_lhs => rw [h1, Finset.filter_insert]
        by_cases hvi : v ≤ f i
        · simp only [hvi, ite_true]
          rw [Finset.card_insert_of_notMem]
          simp
        · simp only [hvi, ite_false, Nat.add_zero]
      rw [hsplit (α ∘ Equiv.swap i j), hsplit α]
      have hrest :
          (((Finset.Iic m).erase i).filter fun k ↦ v ≤ (α ∘ Equiv.swap i j) k) =
            ((Finset.Iic m).erase i).filter fun k ↦ v ≤ α k := by
        refine Finset.filter_congr fun k hk ↦ ?_
        rcases Finset.mem_erase.mp hk with ⟨hki, hkm⟩
        have hkj : k ≠ j := (lt_of_le_of_lt (Finset.mem_Iic.mp hkm) hmj).ne
        simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hrest]
      simp only [Function.comp_apply, Equiv.swap_apply_left, hmi, hmj, and_true]
      by_cases hv1 : α i < v <;> by_cases hv2 : v ≤ α j <;> simp [hv1, hv2]
      omega
    · push Not at hmj
      have hcond : ¬ (α i < v ∧ v ≤ α j ∧ i ≤ m ∧ m < j) := fun h ↦ not_lt_of_ge hmj h.2.2.2
      simp only [hcond, ite_false, Nat.add_zero]
      refine Finset.card_bij (fun k _ ↦ Equiv.swap i j k) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkm, hvk⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, hvk⟩
        by_cases hki : k = i
        · subst hki; simpa using hmj
        · by_cases hkj : k = j
          · subst hkj; simpa using hmi
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact Finset.mem_Iic.mp hkm
      · intro k₁ _ k₂ _ h; exact (Equiv.swap i j).injective h
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkm, hvk⟩
        refine ⟨Equiv.swap i j k, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, ?_⟩,
          Equiv.swap_apply_self i j k⟩
        · by_cases hki : k = i
          · subst hki; simpa using hmj
          · by_cases hkj : k = j
            · subst hkj; simpa using hmi
            · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact Finset.mem_Iic.mp hkm
        · simpa [Function.comp_apply] using hvk

/-- Left-swaps weakly increase every prefix threshold count `compGeCount`. -/
theorem IsLeftSwap.compGeCount_le {α β : Fin n → ℕ} (h : IsLeftSwap α β) (v : ℕ) (m : Fin n) :
    compGeCount α v m ≤ compGeCount β v m := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, hij, hlt, rfl⟩
    rw [compGeCount_comp_swap hij hlt]
    exact ih.trans (Nat.le_add_right _ _)

private lemma card_filter_Iic_split {α : Fin n → ℕ} {i m : Fin n} (him : i ≤ m) (v : ℕ) :
    compGeCount α v m =
      ((Finset.univ.filter fun k : Fin n ↦ k < i ∧ v ≤ α k).card +
        if v ≤ α i then 1 else 0) +
      (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ v ≤ α k).card := by
  rw [compGeCount_def]
  have hdisj1 : Disjoint
      (Finset.univ.filter fun k : Fin n ↦ k < i ∧ v ≤ α k)
      (Finset.univ.filter fun k : Fin n ↦ k = i ∧ v ≤ α k) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1.ne h2.1
  have hdisj2 : Disjoint
      ((Finset.univ.filter fun k : Fin n ↦ k < i ∧ v ≤ α k) ∪
        (Finset.univ.filter fun k : Fin n ↦ k = i ∧ v ≤ α k))
      (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ v ≤ α k) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1.1 h2.1,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1.ne' h1.1⟩
  have hunion :
      ((Finset.Iic m).filter fun k ↦ v ≤ α k) =
        ((Finset.univ.filter fun k : Fin n ↦ k < i ∧ v ≤ α k) ∪
          (Finset.univ.filter fun k : Fin n ↦ k = i ∧ v ≤ α k)) ∪
        (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ v ≤ α k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hkm, hvk⟩
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hlt, hvk⟩)
      · exact Or.inl (Or.inr ⟨rfl, hvk⟩)
      · exact Or.inr ⟨hgt, hkm, hvk⟩
    · rintro ((⟨hlt, hvk⟩ | ⟨rfl, hvk⟩) | ⟨_, hkm, hvk⟩)
      · exact ⟨hlt.le.trans him, hvk⟩
      · exact ⟨him, hvk⟩
      · exact ⟨hkm, hvk⟩
  have hmid :
      (Finset.univ.filter fun k : Fin n ↦ k = i ∧ v ≤ α k).card = if v ≤ α i then 1 else 0 := by
    by_cases hv : v ≤ α i
    · have hsing : (Finset.univ.filter fun k : Fin n ↦ k = i ∧ v ≤ α k) = {i} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ by subst h; exact ⟨rfl, hv⟩⟩
      simp only [hsing, Finset.card_singleton, hv, ite_true]
    · have hemp : (Finset.univ.filter fun k : Fin n ↦ k = i ∧ v ≤ α k) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨rfl, h⟩; exact hv h
      simp only [hemp, Finset.card_empty, hv, ite_false]
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hmid]

private lemma exists_gt_eq_of_perm_prefix {α β : Fin n → ℕ} (w : Equiv.Perm (Fin n))
    (hβ : β = α ∘ w) {i : Fin n} (hpre : ∀ k < i, α k = β k) (hne : α i ≠ β i) :
    ∃ k : Fin n, i < k ∧ α k = β i := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.univ.filter fun k : Fin n ↦ α k = β i) ⊂
      (Finset.univ.filter fun k : Fin n ↦ β k = β i) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      simp [hne]
    · intro k hk
      have hak : α k = β i := (Finset.mem_filter.mp hk).2
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpre k hlt).symm.trans hak⟩
      · exact absurd hak hne
      · exact absurd hak (hno k hgt)
  have hlt := Finset.card_lt_card hsub
  have heq : (Finset.univ.filter fun k : Fin n ↦ β k = β i).card =
      (Finset.univ.filter fun k : Fin n ↦ α k = β i).card := by
    rw [hβ]
    refine Finset.card_bij (fun k _ ↦ w k) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ h; exact w.injective h
    · intro k hk
      exact ⟨w.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp_apply] using (Finset.mem_filter.mp hk).2⟩, w.apply_symm_apply k⟩
  omega

/-- Tableau (Bruhat) criterion for left-swaps: `β` is a left-swap of `α` if and only if `β` is a
permutation of `α` whose prefix threshold counts dominate those of `α` at every threshold `v` and
prefix `m`. -/
theorem isLeftSwap_iff_compGeCount {α β : Fin n → ℕ} :
    IsLeftSwap α β ↔
      (∃ w : Equiv.Perm (Fin n), β = α ∘ w) ∧
      ∀ (v : ℕ) (m : Fin n), compGeCount α v m ≤ compGeCount β v m := by
  constructor
  · intro h
    exact ⟨h.exists_perm, fun v m ↦ h.compGeCount_le v m⟩
  · rintro ⟨⟨w, hβ⟩, hge⟩
    let V : ℕ := Finset.univ.sup β + 1
    have hβ_lt : ∀ k : Fin n, β k < V := fun k ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := β) (Finset.mem_univ k))
    suffices hmain : ∀ d : ℕ, ∀ α' : Fin n → ℕ,
        (∃ u : Equiv.Perm (Fin n), β = α' ∘ u) →
        (∀ v m, compGeCount α' v m ≤ compGeCount β v m) →
        (∑ v ∈ Finset.range V, ∑ m : Fin n, (compGeCount β v m - compGeCount α' v m)) = d →
        IsLeftSwap α' β from
      hmain _ α ⟨w, hβ⟩ hge rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro α' ⟨u, hβ'⟩ hge' hd
      by_cases heq : α' = β
      · subst heq; exact isLeftSwap_refl _
      · have hdiff_ne : (Finset.univ.filter fun k : Fin n ↦ α' k ≠ β k).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply heq; ext k
          by_contra hk
          have : k ∈ Finset.univ.filter fun k : Fin n ↦ α' k ≠ β k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        let i : Fin n := (Finset.univ.filter fun k : Fin n ↦ α' k ≠ β k).min' hdiff_ne
        have hi_ne : α' i ≠ β i := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
        have hpre : ∀ k < i, α' k = β k := by
          intro k hk; by_contra hkne
          exact not_le_of_gt hk
            (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩))
        have hlt_i : α' i < β i := by
          by_contra hnot
          have hgt : β i < α' i := lt_of_le_of_ne (not_lt.mp hnot) hi_ne.symm
          have hci := hge' (α' i) i
          rw [card_filter_Iic_split le_rfl, card_filter_Iic_split le_rfl] at hci
          have h1 : (Finset.univ.filter fun k : Fin n ↦ k < i ∧ α' i ≤ α' k) =
              Finset.univ.filter fun k : Fin n ↦ k < i ∧ α' i ≤ β k :=
            Finset.filter_congr fun k _ ↦ and_congr_right fun hk ↦ by rw [hpre k hk]
          have h2 : (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ i ∧ α' i ≤ α' k) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2, _⟩ ↦ not_lt_of_ge h2 h1
          have h3 : (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ i ∧ α' i ≤ β k) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2, _⟩ ↦ not_lt_of_ge h2 h1
          simp only [h1, h2, h3, le_rfl, ite_true, not_le_of_gt hgt, ite_false] at hci
          omega
        rcases exists_gt_eq_of_perm_prefix u hβ' hpre hi_ne with ⟨k₀, hk₀_gt, hk₀_eq⟩
        let J : Finset (Fin n) :=
          Finset.univ.filter fun k : Fin n ↦ i < k ∧ α' i < α' k ∧ α' k ≤ β i
        have hJ_ne : J.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_gt,
          hk₀_eq.symm ▸ hlt_i, hk₀_eq.le⟩⟩
        let j : Fin n := J.min' hJ_ne
        rcases (Finset.mem_filter.mp (Finset.min'_mem J hJ_ne)).2 with ⟨hij, hα'j_gt, hα'j_le⟩
        have hj_min : ∀ k : Fin n, i < k → k < j → α' k ≤ α' i ∨ β i < α' k := by
          intro k hik hkj
          by_contra hnot
          push Not at hnot
          have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hnot.1, hnot.2⟩
          exact not_le_of_gt hkj (Finset.min'_le J k hkJ)
        let α'' : Fin n → ℕ := α' ∘ Equiv.swap i j
        have hstep : IsLeftSwapStep α' α'' := ⟨i, j, hij, hα'j_gt, rfl⟩
        have hge'' : ∀ v m, compGeCount α'' v m ≤ compGeCount β v m := by
          intro v m
          rw [compGeCount_comp_swap hij hα'j_gt]
          split_ifs with hcond
          · rcases hcond with ⟨hv_gt, hv_le, him, hmj⟩
            have hv_le_βi : v ≤ β i := hv_le.trans hα'j_le
            have hhi := hge' (β i + 1) m
            rw [card_filter_Iic_split him, card_filter_Iic_split him] at hhi
            have hpre_hi : (Finset.univ.filter fun k : Fin n ↦ k < i ∧ β i + 1 ≤ α' k) =
                Finset.univ.filter fun k : Fin n ↦ k < i ∧ β i + 1 ≤ β k :=
              Finset.filter_congr fun k _ ↦ and_congr_right fun hk ↦ by rw [hpre k hk]
            have hna : ¬ β i + 1 ≤ α' i := by omega
            have hnb : ¬ β i + 1 ≤ β i := by omega
            simp only [hpre_hi, hna, hnb, ite_false] at hhi
            have htail_le :
                (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ β i + 1 ≤ α' k).card ≤
                  (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ β i + 1 ≤ β k).card := by
              omega
            have htail_eq :
                (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ v ≤ α' k) =
                  Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ β i + 1 ≤ α' k := by
              refine Finset.filter_congr fun k _ ↦ and_congr_right fun hik ↦
                and_congr_right fun hkm ↦ ?_
              rcases hj_min k hik (lt_of_le_of_lt hkm hmj) with hle | hgt <;> omega
            have htail_sub :
                (Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ β i + 1 ≤ β k) ⊆
                  Finset.univ.filter fun k : Fin n ↦ i < k ∧ k ≤ m ∧ v ≤ β k := by
              intro k hk
              rcases Finset.mem_filter.mp hk with ⟨_, hik, hkm, hbk⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hkm, by omega⟩
            have hpre_v : (Finset.univ.filter fun k : Fin n ↦ k < i ∧ v ≤ α' k) =
                Finset.univ.filter fun k : Fin n ↦ k < i ∧ v ≤ β k :=
              Finset.filter_congr fun k _ ↦ and_congr_right fun hk ↦ by rw [hpre k hk]
            rw [card_filter_Iic_split him v, card_filter_Iic_split him v]
            simp only [hpre_v, htail_eq, not_le_of_gt hv_gt, ite_false, hv_le_βi, ite_true]
            have hcard_sub := Finset.card_le_card htail_sub
            omega
          · exact hge' v m
        have hperm'' : ∃ u' : Equiv.Perm (Fin n), β = α'' ∘ u' := by
          refine ⟨Equiv.swap i j * u, ?_⟩
          ext k
          simp [α'', hβ', Function.comp_apply]
        have hd_lt :
            (∑ v ∈ Finset.range V, ∑ m : Fin n, (compGeCount β v m - compGeCount α'' v m)) < d := by
          rw [← hd]
          refine Finset.sum_lt_sum (fun v _ ↦ Finset.sum_le_sum fun m _ ↦ ?_) ?_
          · have hinc : compGeCount α' v m ≤ compGeCount α'' v m :=
              hstep.isLeftSwap.compGeCount_le v m
            omega
          · refine ⟨α' j, Finset.mem_range.mpr (lt_of_le_of_lt hα'j_le (hβ_lt i)), ?_⟩
            refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
            · have hinc : compGeCount α' (α' j) m ≤ compGeCount α'' (α' j) m :=
                hstep.isLeftSwap.compGeCount_le (α' j) m
              omega
            · have hstrict : compGeCount α'' (α' j) i = compGeCount α' (α' j) i + 1 := by
                have h1 := compGeCount_comp_swap (α := α') hij hα'j_gt (α' j) i
                have hcond : α' i < α' j ∧ α' j ≤ α' (J.min' hJ_ne) ∧ i ≤ i ∧ i < J.min' hJ_ne :=
                  ⟨hα'j_gt, le_rfl, le_rfl, hij⟩
                simpa only [hcond, and_self, ite_true] using h1
              have hle_β := hge'' (α' j) i
              omega
        exact hstep.isLeftSwap.trans (ih _ hd_lt α'' hperm'' hge'' rfl)

/-- The finite set of row indices where a weak composition `α` is strictly positive. -/
def nonzeroRows (α : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ 0 < α i

/-- Defining equation for `nonzeroRows`. -/
theorem nonzeroRows_def (α : Fin n → ℕ) :
    nonzeroRows α = Finset.univ.filter fun i : Fin n ↦ 0 < α i := rfl

@[simp, grind =]
lemma mem_nonzeroRows_iff {α : Fin n → ℕ} {i : Fin n} :
    i ∈ nonzeroRows α ↔ 0 < α i := by
  simp [nonzeroRows_def]

/-- The flattening of `α` equals the list of entries of `α` along the strictly increasing
enumeration of `nonzeroRows α`. -/
theorem flat_eq_ofFn_orderEmb (α : Fin n → ℕ) :
    flat α = List.ofFn fun j : Fin (nonzeroRows α).card ↦
      α ((nonzeroRows α).orderEmbOfFin rfl j) := by
  have haux : ∀ (l : List (Fin n)),
      (l.map α).filter (fun x ↦ decide (x ≠ 0)) =
        (l.filter fun i ↦ decide (0 < α i)).map α := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : α a = 0
      · have hnot : ¬ 0 < α a := by omega
        have h1 : decide (α a ≠ 0) = false := by simp [h]
        have h2 : decide (0 < α a) = false := by simp [hnot]
        simp only [h1, h2, Bool.false_eq_true, ite_false, ih]
      · have hpos : 0 < α a := Nat.pos_of_ne_zero h
        have h1 : decide (α a ≠ 0) = true := by simp [h]
        have h2 : decide (0 < α a) = true := by simp [hpos]
        simp only [h1, h2, ite_true, List.map_cons, ih]
  rw [flat_def, List.ofFn_eq_map]
  change (List.map α (List.finRange n)).filter (fun x ↦ decide (x ≠ 0)) = _
  rw [haux (List.finRange n)]
  have hsort :
      (List.finRange n).filter (fun i ↦ decide (0 < α i)) = (nonzeroRows α).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) ?_
      (Finset.pairwise_sort (nonzeroRows α) (· ≤ ·)) ?_
    · exact ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
    · refine (List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).mpr fun i ↦ ?_
      · exact (List.nodup_finRange n).filter _
      · simp [Finset.mem_sort, mem_nonzeroRows_iff]
  rw [hsort]
  refine List.ext_getElem ?_ ?_
  · simp [Finset.length_sort]
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_ofFn, Finset.orderEmbOfFin_apply]
    rfl

/-- The length of `flat α` equals `(nonzeroRows α).card`. -/
theorem length_flat (α : Fin n → ℕ) : (flat α).length = (nonzeroRows α).card := by
  rw [flat_eq_ofFn_orderEmb, List.length_ofFn]

/-- Two weak compositions with equal flattening have the same number of nonzero rows and matching
positive entries at corresponding order positions. -/
theorem flat_eq_iff_orderEmb {α β : Fin n → ℕ} :
    flat α = flat β ↔
      ∃ hcard : (nonzeroRows α).card = (nonzeroRows β).card,
        ∀ j : Fin (nonzeroRows α).card,
          α ((nonzeroRows α).orderEmbOfFin rfl j) =
            β ((nonzeroRows β).orderEmbOfFin rfl (Fin.cast hcard j)) := by
  rw [flat_eq_ofFn_orderEmb, flat_eq_ofFn_orderEmb]
  constructor
  · intro h
    have hlen : (nonzeroRows α).card = (nonzeroRows β).card := by
      simpa [List.length_ofFn] using congrArg List.length h
    refine ⟨hlen, fun j ↦ ?_⟩
    have hget := congrArg (fun l : List ℕ ↦ l[j.val]?) h
    simp only [List.getElem?_ofFn, j.isLt, dite_true,
      show j.val < (nonzeroRows β).card from hlen ▸ j.isLt, Option.some.injEq] at hget
    exact hget
  · rintro ⟨hcard, hval⟩
    refine List.ext_getElem (by simp [hcard]) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn]
    exact hval ⟨j, by simpa using hj1⟩

/-- Between two weak compositions with the same flattening, dominance order holds if and only if
every nonzero row position of the dominating composition is at most the corresponding nonzero row
position of the dominated composition. -/
theorem compDominates_iff_orderEmb_le_of_flat_eq {α β : Fin n → ℕ} (hf : flat α = flat β) :
    CompDominates α β ↔
      ∀ (j : Fin (nonzeroRows α).card),
        (nonzeroRows α).orderEmbOfFin rfl j ≤
          (nonzeroRows β).orderEmbOfFin rfl (Fin.cast (by
            rw [← length_flat α, ← length_flat β, hf]) j) := by
  rcases flat_eq_iff_orderEmb.mp hf with ⟨hcard, hval⟩
  let eα := (nonzeroRows α).orderEmbOfFin rfl
  let eβ := (nonzeroRows β).orderEmbOfFin rfl
  have hsum_eq : ∀ (γ : Fin n → ℕ) (k : Fin n),
      ∑ i ∈ Finset.Iic k, γ i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (nonzeroRows γ).card ↦
            (nonzeroRows γ).orderEmbOfFin rfl j ≤ k),
          γ ((nonzeroRows γ).orderEmbOfFin rfl j) := by
    intro γ k
    have h1 : ∑ i ∈ Finset.Iic k, γ i = ∑ i ∈ (Finset.Iic k).filter (fun i ↦ 0 < γ i), γ i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi_iic hi ↦ ?_
      simp only [Finset.mem_filter, not_and] at hi
      have h0 : ¬ 0 < γ i := fun hpos ↦ hi hi_iic hpos
      omega
    rw [h1]
    symm
    refine Finset.sum_bij (fun j _ ↦ (nonzeroRows γ).orderEmbOfFin rfl j) ?_ ?_ ?_ ?_
    · intro j hj
      have hle : (nonzeroRows γ).orderEmbOfFin rfl j ≤ k := (Finset.mem_filter.mp hj).2
      have hmem : (nonzeroRows γ).orderEmbOfFin rfl j ∈ nonzeroRows γ :=
        Finset.orderEmbOfFin_mem _ rfl j
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hle, mem_nonzeroRows_iff.mp hmem⟩
    · intro j₁ _ j₂ _ h; exact ((nonzeroRows γ).orderEmbOfFin rfl).injective h
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hik, hpos⟩
      have hi_mem : i ∈ nonzeroRows γ := mem_nonzeroRows_iff.mpr hpos
      have : i ∈ Set.range ((nonzeroRows γ).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hi_mem
      rcases this with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mp hik⟩, rfl⟩
    · intro _ _; rfl
  have hrew : ∀ (k : Fin n),
      ∑ r ∈ Finset.univ.filter (fun r : Fin (nonzeroRows β).card ↦ eβ r ≤ k), β (eβ r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (nonzeroRows α).card ↦
          eβ (Fin.cast hcard r) ≤ k), α (eα r) := by
    intro k
    symm
    refine Finset.sum_bij (fun r _ ↦ Fin.cast hcard r) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r hr
      exact ⟨Fin.cast hcard.symm r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hr).2⟩,
        by simp⟩
    · intro r _; exact hval r
  constructor
  · intro hdom j
    by_contra hnot
    have hlt : eβ (Fin.cast hcard j) < eα j := lt_of_not_ge hnot
    have hk := hdom (eβ (Fin.cast hcard j))
    rw [hsum_eq α, hsum_eq β] at hk
    change ∑ r ∈ Finset.univ.filter (fun r ↦ eβ r ≤ eβ (Fin.cast hcard j)), β (eβ r) ≤
      ∑ r ∈ Finset.univ.filter (fun r ↦ eα r ≤ eβ (Fin.cast hcard j)), α (eα r) at hk
    rw [hrew] at hk
    have hsub :
        (Finset.univ.filter fun r : Fin (nonzeroRows α).card ↦ eα r ≤ eβ (Fin.cast hcard j)) ⊆
        Finset.univ.filter fun r : Fin (nonzeroRows α).card ↦
          eβ (Fin.cast hcard r) ≤ eβ (Fin.cast hcard j) := by
      intro r hr
      have h1 : eα r ≤ eβ (Fin.cast hcard j) := (Finset.mem_filter.mp hr).2
      have hrj : r < j := (eα.lt_iff_lt).mp (lt_of_le_of_lt h1 hlt)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eβ.monotone (Fin.le_def.mpr (le_of_lt hrj))⟩
    have hstrict :
        ∑ r ∈ Finset.univ.filter (fun r : Fin (nonzeroRows α).card ↦
            eα r ≤ eβ (Fin.cast hcard j)), α (eα r) <
          ∑ r ∈ Finset.univ.filter (fun r : Fin (nonzeroRows α).card ↦
            eβ (Fin.cast hcard r) ≤ eβ (Fin.cast hcard j)), α (eα r) :=
      Finset.sum_lt_sum_of_subset hsub (i := j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
        (by simp [not_le_of_gt hlt])
        (mem_nonzeroRows_iff.mp (Finset.orderEmbOfFin_mem (nonzeroRows α) rfl j))
        (fun _ _ _ ↦ Nat.zero_le _)
    omega
  · intro hle k
    rw [hsum_eq α k, hsum_eq β k]
    change ∑ r ∈ Finset.univ.filter (fun r ↦ eβ r ≤ k), β (eβ r) ≤
      ∑ r ∈ Finset.univ.filter (fun r ↦ eα r ≤ k), α (eα r)
    rw [hrew k]
    refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hle r).trans (Finset.mem_filter.mp hr).2⟩

/-- Flattening is injective on `qlswap α`. -/
theorem flat_injOn_qlswap (α : Fin n → ℕ) :
    Set.InjOn flat (qlswap α : Set (Fin n → ℕ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hf
  have h1 : IsQuasiLeftSwap α β₁ := mem_qlswap_iff.mp hβ₁
  have h2 : IsQuasiLeftSwap α β₂ := mem_qlswap_iff.mp hβ₂
  exact compDominates_antisymm
    (h2.compDominates_of_flat_eq h1.isLeftSwap hf.symm)
    (h1.compDominates_of_flat_eq h2.isLeftSwap hf)

/-- Every left-swap `γ ∈ lswap α` dominates a quasi-left-swap `β ∈ qlswap α` with the same
flattening. -/
theorem exists_mem_qlswap_of_mem_lswap {α γ : Fin n → ℕ} (hγ : γ ∈ lswap α) :
    ∃ β ∈ qlswap α, flat β = flat γ ∧ CompDominates γ β := by
  let F : Finset (Fin n → ℕ) := (lswap α).filter fun τ ↦ flat τ = flat γ
  have hγF : γ ∈ F := Finset.mem_filter.mpr ⟨hγ, rfl⟩
  have hFne : F.Nonempty := ⟨γ, hγF⟩
  let k : ℕ := (nonzeroRows γ).card
  have hcard_eq : ∀ τ ∈ F, (nonzeroRows τ).card = k := fun τ hτ ↦ by
    rw [← length_flat τ, (Finset.mem_filter.mp hτ).2, length_flat γ]
  let posOf : (Fin n → ℕ) → Fin k → Fin n := fun τ j ↦
    if hτ : τ ∈ F then (nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτ) j
    else (nonzeroRows γ).orderEmbOfFin rfl j
  let pos : Fin k → Fin n := fun j ↦ F.sup' hFne fun τ ↦ posOf τ j
  have hpos_ge : ∀ (τ : Fin n → ℕ) (hτ : τ ∈ F) (j : Fin k),
      (nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτ) j ≤ pos j := by
    intro τ hτ j
    have hle := Finset.le_sup' (s := F) (f := fun τ' ↦ posOf τ' j) hτ
    have hEq : posOf τ j = (nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτ) j := by
      simp only [posOf, hτ, dite_true]
    exact hEq ▸ hle
  have hpos_strict : StrictMono pos := by
    intro j₁ j₂ hj
    refine (Finset.sup'_lt_iff hFne).mpr fun τ hτ ↦ ?_
    simp only [posOf, hτ, dite_true]
    exact lt_of_lt_of_le
      (((nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτ)).strictMono hj)
      (hpos_ge τ hτ j₂)
  let posEmb : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono pos hpos_strict
  let vals : Fin k → ℕ := fun j ↦ γ ((nonzeroRows γ).orderEmbOfFin rfl j)
  have hvals_pos : ∀ j : Fin k, 0 < vals j := fun j ↦
    (mem_nonzeroRows_iff (α := γ)).mp (Finset.orderEmbOfFin_mem (nonzeroRows γ) rfl j)
  let β : Fin n → ℕ := fun i ↦
    if h : ∃ j : Fin k, posEmb j = i then vals (Classical.choose h) else 0
  have hβ_posEmb : ∀ j : Fin k, β (posEmb j) = vals j := by
    intro j
    have hex : ∃ j' : Fin k, posEmb j' = posEmb j := ⟨j, rfl⟩
    simp only [β, hex, dite_true]
    rw [posEmb.injective (Classical.choose_spec hex)]
  have hβ_nz : nonzeroRows β = Finset.univ.image posEmb := by
    ext i
    simp only [mem_nonzeroRows_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hpos_i
      by_contra hno
      have h0 : β i = 0 := by simp [β, hno]
      omega
    · rintro ⟨j, rfl⟩
      rw [hβ_posEmb j]
      exact hvals_pos j
  have hβ_card : (nonzeroRows β).card = k := by
    rw [hβ_nz, Finset.card_image_of_injective _ posEmb.injective, Finset.card_univ,
      Fintype.card_fin]
  have hβ_emb : ∀ j : Fin k, (nonzeroRows β).orderEmbOfFin hβ_card j = posEmb j := by
    have hfun : (posEmb : Fin k → Fin n) = (nonzeroRows β).orderEmbOfFin hβ_card :=
      Finset.orderEmbOfFin_unique hβ_card
        (fun j ↦ by rw [hβ_nz]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        posEmb.strictMono
    intro j
    exact (congrFun hfun j).symm
  have hβ_flat : flat β = flat γ := by
    rw [flat_eq_iff_orderEmb]
    refine ⟨hβ_card, fun j ↦ ?_⟩
    have hj : (nonzeroRows β).orderEmbOfFin rfl j = posEmb (Fin.cast hβ_card j) := by
      simpa [Finset.orderEmbOfFin_apply] using hβ_emb (Fin.cast hβ_card j)
    rw [hj, hβ_posEmb]
  have hβ_perm : ∃ w : Equiv.Perm (Fin n), β = α ∘ w := by
    have hγ_perm : ∃ w : Equiv.Perm (Fin n), γ = α ∘ w := (mem_lswap_iff.mp hγ).exists_perm
    rcases hγ_perm with ⟨w₁, hw₁⟩
    let e_nz : {i : Fin n // i ∈ nonzeroRows γ} ≃ {i : Fin n // i ∈ nonzeroRows β} :=
      ((nonzeroRows γ).orderIsoOfFin rfl).symm.toEquiv.trans
        ((nonzeroRows β).orderIsoOfFin hβ_card).toEquiv
    let e_z : {i : Fin n // i ∉ nonzeroRows γ} ≃ {i : Fin n // i ∉ nonzeroRows β} :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype_compl, Fintype.card_coe, hβ_card, k])
    let u : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ nonzeroRows γ)).symm.trans
        ((Equiv.sumCongr e_nz e_z).trans (Equiv.sumCompl (· ∈ nonzeroRows β)))
    refine ⟨w₁ * u.symm, ?_⟩
    ext i
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    change β i = (α ∘ w₁) (u.symm i)
    rw [← hw₁]
    by_cases hi : i ∈ nonzeroRows β
    · set j : Fin k := ((nonzeroRows β).orderIsoOfFin hβ_card).symm ⟨i, hi⟩
      have hu_j : u ((nonzeroRows γ).orderEmbOfFin rfl j) = i := by
        have hmem : (nonzeroRows γ).orderEmbOfFin rfl j ∈ nonzeroRows γ :=
          Finset.orderEmbOfFin_mem _ rfl j
        simp only [u, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        have h1 : e_nz ⟨(nonzeroRows γ).orderEmbOfFin rfl j, hmem⟩ = ⟨i, hi⟩ := by
          have hsub : (⟨(nonzeroRows γ).orderEmbOfFin rfl j, hmem⟩ :
              {x // x ∈ nonzeroRows γ}) = (nonzeroRows γ).orderIsoOfFin rfl j := rfl
          simp [e_nz, hsub, j]
        rw [h1]
      have hu_symm : u.symm i = (nonzeroRows γ).orderEmbOfFin rfl j :=
        (Equiv.symm_apply_eq u).mpr hu_j.symm
      have hi_eq : i = posEmb j := by
        have h1 : (⟨i, hi⟩ : {x // x ∈ nonzeroRows β}) = (nonzeroRows β).orderIsoOfFin hβ_card j :=
          ((nonzeroRows β).orderIsoOfFin hβ_card).apply_symm_apply ⟨i, hi⟩ |>.symm
        have h2 : i = (nonzeroRows β).orderEmbOfFin hβ_card j := congrArg Subtype.val h1
        rw [h2, hβ_emb]
      rw [hu_symm, hi_eq, hβ_posEmb]
    · have hu_not : u.symm i ∉ nonzeroRows γ := by
        intro hmem
        have hstep : u (u.symm i) = (e_nz ⟨u.symm i, hmem⟩).val := by
          simp only [u, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        rw [u.apply_symm_apply] at hstep
        exact hi (hstep ▸ (e_nz ⟨u.symm i, hmem⟩).property)
      have h0β : β i = 0 := by have := mt (mem_nonzeroRows_iff (α := β)).mpr hi; omega
      have h0γ : γ (u.symm i) = 0 := by have := mt (mem_nonzeroRows_iff (α := γ)).mpr hu_not; omega
      rw [h0β, h0γ]
  have hβ_ge : ∀ (v : ℕ) (m : Fin n), compGeCount α v m ≤ compGeCount β v m := by
    intro v m
    by_cases hv0 : v = 0
    · subst hv0; simp [compGeCount_def]
    · have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
      by_cases hall : ∀ j : Fin k, posEmb j ≤ m
      · have htot_β : compGeCount β v m = (Finset.univ.filter fun i : Fin n ↦ v ≤ β i).card := by
          rw [compGeCount_def]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and,
            and_iff_right_iff_imp]
          intro hvi
          have hi : i ∈ nonzeroRows β := mem_nonzeroRows_iff.mpr (lt_of_lt_of_le hvpos hvi)
          rw [hβ_nz] at hi
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          exact hall j
        rcases hβ_perm with ⟨w, hw⟩
        have htot_eq : (Finset.univ.filter fun i : Fin n ↦ v ≤ β i).card =
            (Finset.univ.filter fun i : Fin n ↦ v ≤ α i).card := by
          rw [hw]
          refine Finset.card_bij (fun i _ ↦ w i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact w.injective h
          · intro i hi
            exact ⟨w.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Function.comp_apply] using (Finset.mem_filter.mp hi).2⟩, w.apply_symm_apply i⟩
        rw [htot_β, htot_eq, compGeCount_def]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      · push Not at hall
        have hgt_ne : (Finset.univ.filter fun j : Fin k ↦ m < posEmb j).Nonempty := by
          rcases hall with ⟨j, hj⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        let j₀ : Fin k := (Finset.univ.filter fun j : Fin k ↦ m < posEmb j).min' hgt_ne
        have hj₀_gt : m < posEmb j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hgt_ne)).2
        have hj₀_min : ∀ j < j₀, posEmb j ≤ m := by
          intro j hj
          by_contra hnot
          have hmem : j ∈ Finset.univ.filter fun j : Fin k ↦ m < posEmb j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
          exact not_le_of_gt hj (Finset.min'_le _ j hmem)
        have hex_τ : ∃ τ : Fin n → ℕ, ∃ hτ : τ ∈ F,
            m < (nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτ) j₀ := by
          have hlt : m < F.sup' hFne (fun τ ↦ posOf τ j₀) := hj₀_gt
          rcases (Finset.lt_sup'_iff hFne).mp hlt with ⟨τ, hτ, hτ_lt⟩
          simp only [posOf, hτ, dite_true] at hτ_lt
          exact ⟨τ, hτ, hτ_lt⟩
        rcases hex_τ with ⟨τ, hτF, hτ_gt⟩
        have hτ_flat : flat τ = flat γ := (Finset.mem_filter.mp hτF).2
        have hτ_lswap : IsLeftSwap α τ := mem_lswap_iff.mp (Finset.mem_filter.mp hτF).1
        have hτ_vals : ∀ j : Fin k,
            τ ((nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτF) j) = vals j := by
          rcases flat_eq_iff_orderEmb.mp hτ_flat with ⟨hc, hv⟩
          intro j
          have := hv (Fin.cast (hcard_eq τ hτF).symm j)
          simpa [vals, Finset.orderEmbOfFin_apply] using this
        have hcnt_eq : compGeCount β v m = compGeCount τ v m := by
          rw [compGeCount_def, compGeCount_def]
          have hrew_pos : ∀ (δ : Fin n → ℕ) (hc : (nonzeroRows δ).card = k),
              ((Finset.Iic m).filter fun i ↦ v ≤ δ i).card =
                (Finset.univ.filter fun j : Fin k ↦
                  (nonzeroRows δ).orderEmbOfFin hc j ≤ m ∧
                  v ≤ δ ((nonzeroRows δ).orderEmbOfFin hc j)).card := by
            intro δ hc
            symm
            refine Finset.card_bij (fun j _ ↦ (nonzeroRows δ).orderEmbOfFin hc j) ?_ ?_ ?_
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨_, hle, hvδ⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hle, hvδ⟩
            · intro j₁ _ j₂ _ h; exact ((nonzeroRows δ).orderEmbOfFin hc).injective h
            · intro i hi
              rcases Finset.mem_filter.mp hi with ⟨him, hvδ⟩
              have hi_mem : i ∈ nonzeroRows δ := mem_nonzeroRows_iff.mpr (lt_of_lt_of_le hvpos hvδ)
              have : i ∈ Set.range ((nonzeroRows δ).orderEmbOfFin hc) := by
                rw [Finset.range_orderEmbOfFin]; exact hi_mem
              rcases this with ⟨j, rfl⟩
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mp him, hvδ⟩, rfl⟩
          rw [hrew_pos β hβ_card, hrew_pos τ (hcard_eq τ hτF)]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hβ_emb, hβ_posEmb, hτ_vals]
          refine and_congr_left fun _ ↦ ⟨fun hle ↦ (hpos_ge τ hτF j).trans hle, fun hle ↦ ?_⟩
          have hj_lt : j < j₀ := by
            by_contra hnot
            have h1 := ((nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτF)).monotone (not_lt.mp hnot)
            exact not_lt_of_ge (h1.trans hle) hτ_gt
          exact hj₀_min j hj_lt
        rw [hcnt_eq]
        exact hτ_lswap.compGeCount_le v m
  have hβ_lswap : IsLeftSwap α β := isLeftSwap_iff_compGeCount.mpr ⟨hβ_perm, hβ_ge⟩
  have hβ_qlswap : β ∈ qlswap α := by
    rw [mem_qlswap_iff, isQuasiLeftSwap_def]
    refine ⟨hβ_lswap, fun τ hτ hflat_eq ↦ ?_⟩
    have hτF : τ ∈ F := Finset.mem_filter.mpr ⟨mem_lswap_iff.mpr hτ, hflat_eq.symm.trans hβ_flat⟩
    rw [compDominates_iff_orderEmb_le_of_flat_eq hflat_eq.symm]
    intro j
    have h1 := hpos_ge τ hτF (Fin.cast (hcard_eq τ hτF) j)
    have h2 : (nonzeroRows β).orderEmbOfFin rfl
        (Fin.cast (by rw [← length_flat τ, ← length_flat β, hflat_eq.symm]) j) =
        posEmb (Fin.cast (hcard_eq τ hτF) j) := by
      simpa [Finset.orderEmbOfFin_apply] using hβ_emb (Fin.cast (hcard_eq τ hτF) j)
    have h3 : (nonzeroRows τ).orderEmbOfFin rfl j =
        (nonzeroRows τ).orderEmbOfFin (hcard_eq τ hτF) (Fin.cast (hcard_eq τ hτF) j) := by
      simp [Finset.orderEmbOfFin_apply]
    rw [h2, h3]
    exact h1
  exact ⟨β, hβ_qlswap, hβ_flat,
    (mem_qlswap_iff.mp hβ_qlswap).compDominates_of_flat_eq (mem_lswap_iff.mp hγ) hβ_flat⟩

end TableauCriterion

end KeyPolynomial
