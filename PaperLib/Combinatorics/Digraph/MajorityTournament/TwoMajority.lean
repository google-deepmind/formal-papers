module

public import PaperLib.Combinatorics.Digraph.MajorityTournament.Basic

/-!
# Domination Number Upper Bound for `2`-Majority Tournaments

This module establishes Theorem 1 of Alon, Brightwell, Kierstead, Kostochka, and Winkler (2005):
every finite `2`-majority tournament `D` admits a dominating set of cardinality at most `3`, hence
`dominationNumber D ≤ 3` and `PaperLib.Digraph.majorityDominationMax 2 ≤ 3`.

The proof works directly from three linear orders `L₁, L₂, L₃` realizing `D`: it extracts
nonempty upper sets `U₁, U₂, U₃` in `L₁, L₂, L₃` whose pairwise intersections each have
cardinality `1`, via a discrete intermediate-value sweep over `L₁`-upper sets and minimal
intersecting `L₂`- and `L₃`-upper sets. The unique elements of `U₁ ∩ U₂`, `U₂ ∩ U₃`, and
`U₁ ∩ U₃` form a dominating set of size at most `3`.

## Main declarations

- `PaperLib.Digraph.exists_upset_pairwise_inter_card_one`: existence of three nonempty upper sets
  in three linear orders on a finite nonempty type whose pairwise intersections are all singletons.
- `PaperLib.Digraph.IsKMajorityTournament.exists_isDominatingSet_card_le_three`: existence of a
  dominating finset of cardinality at most `3` in any finite `2`-majority tournament.
- `PaperLib.Digraph.IsKMajorityTournament.dominationNumber_le_three`: `dominationNumber D ≤ 3`
  for every finite `2`-majority tournament `D`.
- `PaperLib.Digraph.majorityDominationMax_two_le_three`:
  `PaperLib.Digraph.majorityDominationMax 2 ≤ 3`.

## References

- N. Alon, G. Brightwell, H. A. Kierstead, A. V. Kostochka, and P. Winkler, *Dominating sets in
  $k$-majority tournaments*, Journal of Combinatorial Theory, Series B (2005),
  https://doi.org/10.1016/j.jctb.2005.09.003.
- P. Erdős, *On a Problem in Graph Theory*, The Mathematical Gazette (1963),
  https://doi.org/10.2307/3613396.
- J. W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston (1968).
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2008),
  https://doi.org/10.1002/9780470277331.
* Eion Mulrenin, Cosmin Pohoata, Dmitrii Zakharov, *Color avoidance for monotone paths*,
  arXiv:2411.19823 (2024) (source licensed under CC BY 4.0).
-/

open Digraph Finset

public section

namespace PaperLib.Digraph

section TwoMajorityDomination

private noncomputable def ordIsoFin {V : Type*} [Fintype V] (L : LinearOrder V) :
    @RelIso (Fin (Fintype.card V)) V (· ≤ ·) (fun x y : V ↦ @LE.le V L.toLE x y) :=
  let emb := @Finset.orderEmbOfFin V L Finset.univ (Fintype.card V) Finset.card_univ
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, by simp⟩
  { toEquiv := Equiv.ofBijective emb hbij
    map_rel_iff' := by
      intro a b
      exact @RelEmbedding.map_rel_iff _ _ _ _ emb a b }

private lemma ordIsoFin_lt_iff {V : Type*} [Fintype V] (L : LinearOrder V)
    (a b : Fin (Fintype.card V)) :
    @LT.lt V L.toLT (ordIsoFin L a) (ordIsoFin L b) ↔ a < b := by
  rw [@L.lt_iff_le_not_ge (ordIsoFin L a) (ordIsoFin L b), lt_iff_le_not_ge]
  have h1 := (ordIsoFin L).map_rel_iff (a := a) (b := b)
  have h2 := (ordIsoFin L).map_rel_iff (a := b) (b := a)
  exact and_congr h1 (not_congr h2)

private noncomputable def topFinset {V : Type*} [Fintype V] (L : LinearOrder V) (t : ℕ) :
    Finset V :=
  Finset.univ.filter fun v ↦ Fintype.card V - t ≤ ((ordIsoFin L).symm v).val

private lemma topFinset_zero {V : Type*} [Fintype V] (L : LinearOrder V) :
    topFinset L 0 = ∅ := by
  ext v
  simp only [topFinset, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
    Finset.notMem_empty, iff_false, not_le]
  exact ((ordIsoFin L).symm v).isLt

private lemma topFinset_card_univ {V : Type*} [Fintype V] (L : LinearOrder V) :
    topFinset L (Fintype.card V) = Finset.univ := by
  ext v
  simp [topFinset]

private lemma mem_topFinset_mono {V : Type*} [Fintype V] (L : LinearOrder V)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : topFinset L t₁ ⊆ topFinset L t₂ := by
  intro v hv
  simp only [topFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

private lemma card_topFinset {V : Type*} [Fintype V] (L : LinearOrder V)
    {t : ℕ} (ht : t ≤ Fintype.card V) : (topFinset L t).card = t := by
  let e := ordIsoFin L
  have hbij : (topFinset L t).card = (Finset.Ico (Fintype.card V - t) (Fintype.card V)).card := by
    refine Finset.card_bij (fun v _ ↦ (e.symm v).val) ?_ ?_ ?_
    · intro v hv
      simp only [topFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_Ico.mpr ⟨hv, (e.symm v).isLt⟩
    · intro v₁ _ v₂ _ hEq
      exact e.symm.injective (Fin.ext hEq)
    · intro i hi
      rw [Finset.mem_Ico] at hi
      refine ⟨e ⟨i, hi.2⟩, ?_, ?_⟩
      · simp only [topFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : ((ordIsoFin L).symm (e ⟨i, hi.2⟩)).val = i := by
          simp [e]
        omega
      · simp [e]
  rw [hbij, Nat.card_Ico]
  omega

private lemma topFinset_succ_eq_insert {V : Type*} [Fintype V] [DecidableEq V]
    (L : LinearOrder V) {t : ℕ} (ht : t < Fintype.card V) :
    ∃ w : V, w ∉ topFinset L t ∧ topFinset L (t + 1) = insert w (topFinset L t) := by
  let e := ordIsoFin L
  let w : V := e ⟨Fintype.card V - (t + 1), by omega⟩
  have hw_symm : (e.symm w).val = Fintype.card V - (t + 1) := by
    simp [w, e]
  refine ⟨w, ?_, ?_⟩
  · simp only [topFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    change ¬ (Fintype.card V - t ≤ (e.symm w).val)
    omega
  · ext v
    simp only [topFinset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    change Fintype.card V - (t + 1) ≤ (e.symm v).val ↔ v = w ∨ Fintype.card V - t ≤ (e.symm v).val
    constructor
    · intro hv
      by_cases hEq : (e.symm v).val = Fintype.card V - (t + 1)
      · exact Or.inl (e.symm.injective (Fin.ext (hEq.trans hw_symm.symm)))
      · exact Or.inr (by omega)
    · rintro (rfl | hv)
      · omega
      · omega

private lemma topFinset_lt_of_notMem_of_mem {V : Type*} [Fintype V] (L : LinearOrder V)
    {t : ℕ} {x y : V} (hx : x ∉ topFinset L t) (hy : y ∈ topFinset L t) :
    @LT.lt V L.toLT x y := by
  let e := ordIsoFin L
  simp only [topFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx hy
  have hlt : e.symm x < e.symm y := Fin.lt_def.mpr (lt_of_lt_of_le hx hy)
  have hxy : @LT.lt V L.toLT (e (e.symm x)) (e (e.symm y)) := (ordIsoFin_lt_iff L _ _).mpr hlt
  simpa [e] using hxy

private lemma minInter_props {V : Type*} [Fintype V] [DecidableEq V]
    (L₂ : LinearOrder V) {U₁ : Finset V} (hU₁ : U₁.Nonempty) :
    ∃ t₂ : ℕ, 1 ≤ t₂ ∧ t₂ ≤ Fintype.card V ∧ (U₁ ∩ topFinset L₂ t₂).card = 1 ∧
      (U₁ ∩ topFinset L₂ (t₂ - 1)).card = 0 ∧
      ∀ s : ℕ, (U₁ ∩ topFinset L₂ s).Nonempty → t₂ ≤ s := by
  classical
  let P : ℕ → Prop := fun t ↦ (U₁ ∩ topFinset L₂ t).Nonempty
  have hEx : ∃ t, P t :=
    ⟨Fintype.card V, by simpa only [P, topFinset_card_univ, Finset.inter_univ] using hU₁⟩
  set t₂ : ℕ := Nat.find hEx
  have ht₂_spec : P t₂ := Nat.find_spec hEx
  have ht₂_le : t₂ ≤ Fintype.card V :=
    Nat.find_min' hEx (by simpa only [P, topFinset_card_univ, Finset.inter_univ] using hU₁)
  have ht₂_pos : 1 ≤ t₂ := by
    by_contra h0
    have hz : t₂ = 0 := by omega
    rw [hz] at ht₂_spec
    simp [P, topFinset_zero] at ht₂_spec
  have hpred_empty : U₁ ∩ topFinset L₂ (t₂ - 1) = ∅ := by
    by_contra hne
    have hmem : P (t₂ - 1) := Finset.ne_empty_iff_nonempty.mp hne
    exact Nat.find_min hEx (by omega : t₂ - 1 < t₂) hmem
  obtain ⟨w, _, hsucc⟩ := topFinset_succ_eq_insert L₂ (t := t₂ - 1) (by omega)
  have hstep_eq : t₂ - 1 + 1 = t₂ := by omega
  rw [hstep_eq] at hsucc
  have hcard1 : (U₁ ∩ topFinset L₂ t₂).card = 1 := by
    apply le_antisymm
    · have hsub : U₁ ∩ topFinset L₂ t₂ ⊆ {w} := by
        intro x hx
        rw [Finset.mem_inter, hsucc, Finset.mem_insert] at hx
        rcases hx.2 with rfl | hx_prev
        · exact Finset.mem_singleton_self _
        · exfalso
          have hx_prev' : x ∈ U₁ ∩ topFinset L₂ (t₂ - 1) := Finset.mem_inter.mpr ⟨hx.1, hx_prev⟩
          rw [hpred_empty] at hx_prev'
          exact Finset.notMem_empty _ hx_prev'
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton w)
    · exact Finset.card_pos.mpr ht₂_spec
  refine ⟨t₂, ht₂_pos, ht₂_le, hcard1, ?_, fun s hs ↦ Nat.find_min' hEx hs⟩
  rw [hpred_empty, Finset.card_empty]

private lemma minInter_step_case {V : Type*} [Fintype V] [DecidableEq V]
    (L₁ L₂ L₃ : LinearOrder V) {t₁ : ℕ} (ht₁ : t₁ < Fintype.card V)
    (f₂ f₃ : ℕ → ℕ)
    (hf₂ : ∀ t, 1 ≤ t → t ≤ Fintype.card V →
      1 ≤ f₂ t ∧ f₂ t ≤ Fintype.card V ∧
        (topFinset L₁ t ∩ topFinset L₂ (f₂ t)).card = 1 ∧
        (topFinset L₁ t ∩ topFinset L₂ (f₂ t - 1)).card = 0)
    (hf₃ : ∀ t, 1 ≤ t → t ≤ Fintype.card V →
      1 ≤ f₃ t ∧ f₃ t ≤ Fintype.card V ∧
        (topFinset L₁ t ∩ topFinset L₃ (f₃ t)).card = 1 ∧
        (topFinset L₁ t ∩ topFinset L₃ (f₃ t - 1)).card = 0)
    (ht₁_pos : 1 ≤ t₁)
    (hf₂_lt : f₂ (t₁ + 1) < f₂ t₁) (hf₃_eq : f₃ (t₁ + 1) = f₃ t₁)
    (hg_ge : 2 ≤ (topFinset L₂ (f₂ t₁) ∩ topFinset L₃ (f₃ t₁)).card)
    (hg_zero : (topFinset L₂ (f₂ (t₁ + 1)) ∩ topFinset L₃ (f₃ (t₁ + 1))).card = 0) :
    ∃ t₂ t₃ : ℕ, 1 ≤ t₂ ∧ t₂ ≤ Fintype.card V ∧ 1 ≤ t₃ ∧ t₃ ≤ Fintype.card V ∧
      (topFinset L₁ (t₁ + 1) ∩ topFinset L₂ t₂).card = 1 ∧
      (topFinset L₂ t₂ ∩ topFinset L₃ t₃).card = 1 ∧
      (topFinset L₁ (t₁ + 1) ∩ topFinset L₃ t₃).card = 1 := by
  classical
  have h2_0 := hf₂ t₁ ht₁_pos ht₁.le
  have h2_1 := hf₂ (t₁ + 1) (by omega) ht₁
  have h3_1 := hf₃ (t₁ + 1) (by omega) ht₁
  let h : ℕ → ℕ := fun k ↦ (topFinset L₂ k ∩ topFinset L₃ (f₃ t₁)).card
  have hh_step : ∀ k < Fintype.card V, h (k + 1) ≤ h k + 1 := fun k hk ↦ by
    obtain ⟨w, _, hsucc⟩ := topFinset_succ_eq_insert L₂ hk
    dsimp only [h]
    have hsub : topFinset L₂ (k + 1) ∩ topFinset L₃ (f₃ t₁) ⊆
        insert w (topFinset L₂ k ∩ topFinset L₃ (f₃ t₁)) := by
      intro x hx
      rw [Finset.mem_inter, hsucc, Finset.mem_insert] at hx
      rw [Finset.mem_insert]
      rcases hx.1 with rfl | hx2
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_inter.mpr ⟨hx2, hx.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hh_pred : 1 ≤ h (f₂ t₁ - 1) := by
    have hstep := hh_step (f₂ t₁ - 1) (by omega)
    have h_eq : f₂ t₁ - 1 + 1 = f₂ t₁ := by omega
    rw [h_eq] at hstep
    change (topFinset L₂ (f₂ t₁) ∩ topFinset L₃ (f₃ t₁)).card ≤ h (f₂ t₁ - 1) + 1 at hstep
    omega
  have hEx_k : ∃ k, f₂ (t₁ + 1) ≤ k ∧ 1 ≤ h k := ⟨f₂ t₁ - 1, by omega, hh_pred⟩
  set k : ℕ := Nat.find hEx_k
  obtain ⟨hk_ge, hk_pos⟩ := Nat.find_spec hEx_k
  have hk_le : k ≤ f₂ t₁ - 1 := Nat.find_min' hEx_k ⟨by omega, hh_pred⟩
  have hk_gt : f₂ (t₁ + 1) < k := by
    rcases eq_or_lt_of_le hk_ge with hEq | hlt
    · exfalso
      rw [← hEq] at hk_pos
      dsimp only [h] at hk_pos
      rw [← hf₃_eq] at hk_pos
      omega
    · exact hlt
  have hk_prev : h (k - 1) = 0 := by
    by_contra hne
    exact Nat.find_min hEx_k (by omega : k - 1 < k) ⟨by omega, by omega⟩
  have hk_le_one : h k ≤ 1 := by
    have hstep := hh_step (k - 1) (by omega)
    have h_eq : k - 1 + 1 = k := by omega
    rw [h_eq] at hstep
    omega
  have hk_eq_one : h k = 1 := le_antisymm hk_le_one hk_pos
  obtain ⟨w, _, hw_succ⟩ := topFinset_succ_eq_insert L₁ ht₁
  have h12_eq_one : (topFinset L₁ (t₁ + 1) ∩ topFinset L₂ k).card = 1 := by
    apply le_antisymm
    · have hsub : topFinset L₁ (t₁ + 1) ∩ topFinset L₂ k ⊆ {w} := by
        intro x hx
        rw [Finset.mem_inter, hw_succ, Finset.mem_insert] at hx
        rcases hx.1 with rfl | hx_prev
        · exact Finset.mem_singleton_self _
        · exfalso
          have hx2 : x ∈ topFinset L₂ (f₂ t₁ - 1) :=
            mem_topFinset_mono L₂ (by omega) hx.2
          have hmem : x ∈ topFinset L₁ t₁ ∩ topFinset L₂ (f₂ t₁ - 1) :=
            Finset.mem_inter.mpr ⟨hx_prev, hx2⟩
          have h0 : (topFinset L₁ t₁ ∩ topFinset L₂ (f₂ t₁ - 1)).card = 0 := h2_0.2.2.2
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty _ hmem
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton w)
    · have hsub : topFinset L₁ (t₁ + 1) ∩ topFinset L₂ (f₂ (t₁ + 1)) ⊆
          topFinset L₁ (t₁ + 1) ∩ topFinset L₂ k :=
        Finset.inter_subset_inter_left (mem_topFinset_mono L₂ hk_ge)
      have hcard1 : (topFinset L₁ (t₁ + 1) ∩ topFinset L₂ (f₂ (t₁ + 1))).card = 1 := h2_1.2.2.1
      exact hcard1.symm.trans_le (Finset.card_le_card hsub)
  refine ⟨k, f₃ t₁, by omega, by omega, ?_, ?_, h12_eq_one, hk_eq_one, ?_⟩
  · rw [← hf₃_eq]; exact h3_1.1
  · rw [← hf₃_eq]; exact h3_1.2.1
  · rw [← hf₃_eq]; exact h3_1.2.2.1

private lemma exists_upset_pairwise_inter_card_one_aux {V : Type*} [Finite V] [DecidableEq V]
    [Nonempty V] (L₁ L₂ L₃ : LinearOrder V) :
    ∃ (U₁ U₂ U₃ : Finset V),
      (∀ x y, x ∉ U₁ → y ∈ U₁ → @LT.lt V L₁.toLT x y) ∧
      (∀ x y, x ∉ U₂ → y ∈ U₂ → @LT.lt V L₂.toLT x y) ∧
      (∀ x y, x ∉ U₃ → y ∈ U₃ → @LT.lt V L₃.toLT x y) ∧
      (U₁ ∩ U₂).card = 1 ∧ (U₂ ∩ U₃).card = 1 ∧ (U₁ ∩ U₃).card = 1 := by
  classical
  cases nonempty_fintype V
  set n : ℕ := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have hU_ne : ∀ t, 1 ≤ t → t ≤ n → (topFinset L₁ t).Nonempty := fun t ht1 htn ↦
    Finset.card_pos.mp (by rw [card_topFinset L₁ htn]; omega)
  have hf₂_ex : ∀ t, 1 ≤ t → t ≤ n →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧ (topFinset L₁ t ∩ topFinset L₂ s).card = 1 ∧
        (topFinset L₁ t ∩ topFinset L₂ (s - 1)).card = 0 ∧
        ∀ s', (topFinset L₁ t ∩ topFinset L₂ s').Nonempty → s ≤ s' := fun t ht1 htn ↦
    minInter_props L₂ (hU_ne t ht1 htn)
  have hf₃_ex : ∀ t, 1 ≤ t → t ≤ n →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧ (topFinset L₁ t ∩ topFinset L₃ s).card = 1 ∧
        (topFinset L₁ t ∩ topFinset L₃ (s - 1)).card = 0 ∧
        ∀ s', (topFinset L₁ t ∩ topFinset L₃ s').Nonempty → s ≤ s' := fun t ht1 htn ↦
    minInter_props L₃ (hU_ne t ht1 htn)
  let f₂ : ℕ → ℕ := fun t ↦ if ht : 1 ≤ t ∧ t ≤ n then (hf₂_ex t ht.1 ht.2).choose else 1
  let f₃ : ℕ → ℕ := fun t ↦ if ht : 1 ≤ t ∧ t ≤ n then (hf₃_ex t ht.1 ht.2).choose else 1
  have hf₂_props : ∀ t, 1 ≤ t → t ≤ n →
      1 ≤ f₂ t ∧ f₂ t ≤ n ∧
        (topFinset L₁ t ∩ topFinset L₂ (f₂ t)).card = 1 ∧
        (topFinset L₁ t ∩ topFinset L₂ (f₂ t - 1)).card = 0 := fun t ht1 htn ↦ by
    have hsp := (hf₂_ex t ht1 htn).choose_spec
    have hval : f₂ t = (hf₂_ex t ht1 htn).choose := by simp [f₂, ht1, htn]
    rw [hval]
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
  have hf₃_props : ∀ t, 1 ≤ t → t ≤ n →
      1 ≤ f₃ t ∧ f₃ t ≤ n ∧
        (topFinset L₁ t ∩ topFinset L₃ (f₃ t)).card = 1 ∧
        (topFinset L₁ t ∩ topFinset L₃ (f₃ t - 1)).card = 0 := fun t ht1 htn ↦ by
    have hsp := (hf₃_ex t ht1 htn).choose_spec
    have hval : f₃ t = (hf₃_ex t ht1 htn).choose := by simp [f₃, ht1, htn]
    rw [hval]
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
  have hf₂_anti : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → f₂ t₂ ≤ f₂ t₁ := by
    intro t₁ t₂ ht1 hle htn
    have h1 := (hf₂_ex t₁ ht1 (hle.trans htn)).choose_spec
    have h2 := (hf₂_ex t₂ (ht1.trans hle) htn).choose_spec
    have hv1 : f₂ t₁ = (hf₂_ex t₁ ht1 (hle.trans htn)).choose := by
      simp [f₂, ht1, hle.trans htn]
    have hv2 : f₂ t₂ = (hf₂_ex t₂ (ht1.trans hle) htn).choose := by
      simp [f₂, ht1.trans hle, htn]
    rw [hv1, hv2]
    apply h2.2.2.2.2
    exact (Finset.card_pos.mp (by rw [h1.2.2.1]; omega)).mono
      (Finset.inter_subset_inter_right (mem_topFinset_mono L₁ hle))
  have hf₃_anti : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → f₃ t₂ ≤ f₃ t₁ := by
    intro t₁ t₂ ht1 hle htn
    have h1 := (hf₃_ex t₁ ht1 (hle.trans htn)).choose_spec
    have h2 := (hf₃_ex t₂ (ht1.trans hle) htn).choose_spec
    have hv1 : f₃ t₁ = (hf₃_ex t₁ ht1 (hle.trans htn)).choose := by
      simp [f₃, ht1, hle.trans htn]
    have hv2 : f₃ t₂ = (hf₃_ex t₂ (ht1.trans hle) htn).choose := by
      simp [f₃, ht1.trans hle, htn]
    rw [hv1, hv2]
    apply h2.2.2.2.2
    exact (Finset.card_pos.mp (by rw [h1.2.2.1]; omega)).mono
      (Finset.inter_subset_inter_right (mem_topFinset_mono L₁ hle))
  let g : ℕ → ℕ := fun t ↦ (topFinset L₂ (f₂ t) ∩ topFinset L₃ (f₃ t)).card
  have htriple : ∃ t₁ t₂ t₃ : ℕ, 1 ≤ t₁ ∧ t₁ ≤ n ∧ 1 ≤ t₂ ∧ t₂ ≤ n ∧ 1 ≤ t₃ ∧ t₃ ≤ n ∧
      (topFinset L₁ t₁ ∩ topFinset L₂ t₂).card = 1 ∧
      (topFinset L₂ t₂ ∩ topFinset L₃ t₃).card = 1 ∧
      (topFinset L₁ t₁ ∩ topFinset L₃ t₃).card = 1 := by
    by_cases h1 : ∃ t, 1 ≤ t ∧ t ≤ n ∧ g t = 1
    · obtain ⟨t, ht1, htn, hgt⟩ := h1
      exact ⟨t, f₂ t, f₃ t, ht1, htn, (hf₂_props t ht1 htn).1, (hf₂_props t ht1 htn).2.1,
        (hf₃_props t ht1 htn).1, (hf₃_props t ht1 htn).2.1,
        (hf₂_props t ht1 htn).2.2.1, hgt, (hf₃_props t ht1 htn).2.2.1⟩
    · push Not at h1
      have hg1_pos : 1 ≤ g 1 := by
        have h12 : (topFinset L₁ 1 ∩ topFinset L₂ (f₂ 1)).card = 1 :=
          (hf₂_props 1 le_rfl hn).2.2.1
        have h13 : (topFinset L₁ 1 ∩ topFinset L₃ (f₃ 1)).card = 1 :=
          (hf₃_props 1 le_rfl hn).2.2.1
        obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp
          (by omega : 0 < (topFinset L₁ 1 ∩ topFinset L₂ (f₂ 1)).card)
        obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp
          (by omega : 0 < (topFinset L₁ 1 ∩ topFinset L₃ (f₃ 1)).card)
        rw [Finset.mem_inter] at hx₂ hx₃
        have hcard1 : (topFinset L₁ 1).card = 1 := card_topFinset L₁ hn
        have hxEq : x₂ = x₃ := Finset.card_le_one.mp hcard1.le x₂ hx₂.1 x₃ hx₃.1
        rw [hxEq] at hx₂
        exact Finset.card_pos.mpr ⟨x₃, Finset.mem_inter.mpr ⟨hx₂.2, hx₃.2⟩⟩
      have hgn_le : g n ≤ 1 := by
        have hle2 : f₂ n ≤ 1 := by
          have hv : f₂ n = (hf₂_ex n hn le_rfl).choose := by simp [f₂, hn]
          rw [hv]
          apply (hf₂_ex n hn le_rfl).choose_spec.2.2.2.2
          rw [topFinset_card_univ, Finset.univ_inter]
          exact Finset.card_pos.mp (by rw [card_topFinset L₂ hn]; omega)
        have h1_2 : (topFinset L₂ (f₂ n)).card ≤ 1 := by
          rw [card_topFinset L₂ (hf₂_props n hn le_rfl).2.1]
          exact hle2
        exact (Finset.card_le_card Finset.inter_subset_left).trans h1_2
      have hg1_ge2 : 2 ≤ g 1 := by
        have := h1 1 le_rfl hn
        omega
      have hgn_zero : g n = 0 := by
        have := h1 n hn le_rfl
        omega
      have hEx_t : ∃ t, 1 ≤ t ∧ t ≤ n ∧ g t = 0 := ⟨n, hn, le_rfl, hgn_zero⟩
      set t₀ : ℕ := Nat.find hEx_t
      have ht₀_spec : 1 ≤ t₀ ∧ t₀ ≤ n ∧ g t₀ = 0 := Nat.find_spec hEx_t
      have ht₀_gt : 1 < t₀ := by
        by_contra hle
        have ht1 : t₀ = 1 := by omega
        rw [ht1] at ht₀_spec
        omega
      set t₁ : ℕ := t₀ - 1
      have ht₁_pos : 1 ≤ t₁ := by omega
      have ht₁_lt : t₁ < n := by omega
      have hg_prev_ne : g t₁ ≠ 0 := fun hz ↦
        Nat.find_min hEx_t (by omega : t₁ < t₀) ⟨ht₁_pos, ht₁_lt.le, hz⟩
      have hg_prev_ge2 : 2 ≤ g t₁ := by
        have := h1 t₁ ht₁_pos ht₁_lt.le
        omega
      have hg_succ_zero : g (t₁ + 1) = 0 := by
        have h_eq : t₁ + 1 = t₀ := by omega
        rw [h_eq]
        exact ht₀_spec.2.2
      have hf₂_le := hf₂_anti t₁ (t₁ + 1) ht₁_pos (by omega) ht₁_lt
      have hf₃_le := hf₃_anti t₁ (t₁ + 1) ht₁_pos (by omega) ht₁_lt
      have hnot_both_lt : ¬ (f₂ (t₁ + 1) < f₂ t₁ ∧ f₃ (t₁ + 1) < f₃ t₁) := by
        rintro ⟨hlt₂, hlt₃⟩
        obtain ⟨w, _, hw_succ⟩ := topFinset_succ_eq_insert L₁ ht₁_lt
        have hw₂ : w ∈ topFinset L₂ (f₂ (t₁ + 1)) := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp
            (by rw [(hf₂_props (t₁ + 1) (by omega) ht₁_lt).2.2.1]; omega)
          rw [Finset.mem_inter, hw_succ, Finset.mem_insert] at hx
          rcases hx.1 with rfl | hx_prev
          · exact hx.2
          · exfalso
            have hx2 : x ∈ topFinset L₂ (f₂ t₁ - 1) :=
              mem_topFinset_mono L₂ (by omega) hx.2
            have hmem : x ∈ topFinset L₁ t₁ ∩ topFinset L₂ (f₂ t₁ - 1) :=
              Finset.mem_inter.mpr ⟨hx_prev, hx2⟩
            have h0 : (topFinset L₁ t₁ ∩ topFinset L₂ (f₂ t₁ - 1)).card = 0 :=
              (hf₂_props t₁ ht₁_pos ht₁_lt.le).2.2.2
            rw [Finset.card_eq_zero.mp h0] at hmem
            exact Finset.notMem_empty _ hmem
        have hw₃ : w ∈ topFinset L₃ (f₃ (t₁ + 1)) := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp
            (by rw [(hf₃_props (t₁ + 1) (by omega) ht₁_lt).2.2.1]; omega)
          rw [Finset.mem_inter, hw_succ, Finset.mem_insert] at hx
          rcases hx.1 with rfl | hx_prev
          · exact hx.2
          · exfalso
            have hx3 : x ∈ topFinset L₃ (f₃ t₁ - 1) :=
              mem_topFinset_mono L₃ (by omega) hx.2
            have hmem : x ∈ topFinset L₁ t₁ ∩ topFinset L₃ (f₃ t₁ - 1) :=
              Finset.mem_inter.mpr ⟨hx_prev, hx3⟩
            have h0 : (topFinset L₁ t₁ ∩ topFinset L₃ (f₃ t₁ - 1)).card = 0 :=
              (hf₃_props t₁ ht₁_pos ht₁_lt.le).2.2.2
            rw [Finset.card_eq_zero.mp h0] at hmem
            exact Finset.notMem_empty _ hmem
        have hw_pos : 0 < g (t₁ + 1) :=
          Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw₂, hw₃⟩⟩
        omega
      rcases eq_or_lt_of_le hf₂_le with hf₂_eq | hf₂_lt
      · rcases eq_or_lt_of_le hf₃_le with hf₃_eq | hf₃_lt
        · dsimp only [g] at hg_prev_ge2 hg_succ_zero
          rw [hf₂_eq, hf₃_eq] at hg_succ_zero
          omega
        · have hg_prev_swap : 2 ≤ (topFinset L₃ (f₃ t₁) ∩ topFinset L₂ (f₂ t₁)).card := by
            dsimp only [g] at hg_prev_ge2
            rwa [Finset.inter_comm]
          have hg_zero_swap :
              (topFinset L₃ (f₃ (t₁ + 1)) ∩ topFinset L₂ (f₂ (t₁ + 1))).card = 0 := by
            dsimp only [g] at hg_succ_zero
            rwa [Finset.inter_comm]
          obtain ⟨t₃, t₂, ht₃1, ht₃n, ht₂1, ht₂n, h13, h32, h12⟩ :=
            minInter_step_case L₁ L₃ L₂ ht₁_lt f₃ f₂ hf₃_props hf₂_props ht₁_pos hf₃_lt hf₂_eq
              hg_prev_swap hg_zero_swap
          have h23 : (topFinset L₂ t₂ ∩ topFinset L₃ t₃).card = 1 := by
            rwa [Finset.inter_comm]
          exact ⟨t₁ + 1, t₂, t₃, by omega, ht₁_lt, ht₂1, ht₂n, ht₃1, ht₃n, h12, h23, h13⟩
      · have hf₃_eq : f₃ (t₁ + 1) = f₃ t₁ := by
          rcases eq_or_lt_of_le hf₃_le with hEq | hlt
          · exact hEq
          · exact absurd ⟨hf₂_lt, hlt⟩ hnot_both_lt
        obtain ⟨t₂, t₃, ht₂1, ht₂n, ht₃1, ht₃n, h12, h23, h13⟩ :=
          minInter_step_case L₁ L₂ L₃ ht₁_lt f₂ f₃ hf₂_props hf₃_props ht₁_pos hf₂_lt hf₃_eq
            hg_prev_ge2 hg_succ_zero
        exact ⟨t₁ + 1, t₂, t₃, by omega, ht₁_lt, ht₂1, ht₂n, ht₃1, ht₃n, h12, h23, h13⟩
  obtain ⟨t₁, t₂, t₃, _, _, _, _, _, _, h12, h23, h13⟩ := htriple
  exact ⟨topFinset L₁ t₁, topFinset L₂ t₂, topFinset L₃ t₃,
    fun _ _ ↦ topFinset_lt_of_notMem_of_mem L₁,
    fun _ _ ↦ topFinset_lt_of_notMem_of_mem L₂,
    fun _ _ ↦ topFinset_lt_of_notMem_of_mem L₃,
    h12, h23, h13⟩

/-- **Three-upset singleton-intersection lemma**: given any finite nonempty type `V` and three
linear orders `L₁ L₂ L₃` on `V`, there exist nonempty upper sets `U₁, U₂, U₃` (with respect to
`L₁, L₂, L₃`) such that each pairwise intersection `U₁ ∩ U₂`, `U₂ ∩ U₃`, and `U₁ ∩ U₃` has
cardinality `1`. -/
theorem exists_upset_pairwise_inter_card_one {V : Type*} [Finite V] [DecidableEq V]
    [Nonempty V] (L₁ L₂ L₃ : LinearOrder V) :
    ∃ (U₁ U₂ U₃ : Finset V),
      (∀ x y, x ∉ U₁ → y ∈ U₁ → @LT.lt V L₁.toLT x y) ∧
      (∀ x y, x ∉ U₂ → y ∈ U₂ → @LT.lt V L₂.toLT x y) ∧
      (∀ x y, x ∉ U₃ → y ∈ U₃ → @LT.lt V L₃.toLT x y) ∧
      (U₁ ∩ U₂).card = 1 ∧ (U₂ ∩ U₃).card = 1 ∧ (U₁ ∩ U₃).card = 1 :=
  exists_upset_pairwise_inter_card_one_aux L₁ L₂ L₃

/-- **ABKKW Theorem 1 (2-majority dominating set bound)**: every finite `2`-majority tournament `D`
admits a dominating finset `S` of cardinality at most `3`. -/
theorem IsKMajorityTournament.exists_isDominatingSet_card_le_three {V : Type*} [Finite V]
    {D : Digraph V} (hD : IsKMajorityTournament D 2) :
    ∃ S : Finset V, IsDominatingSet D (S : Set V) ∧ S.card ≤ 3 := by
  classical
  cases nonempty_fintype V
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ?_, by simp⟩
    rw [Finset.coe_empty]
    exact (isDominatingSet_empty_iff D).mpr hV
  · obtain ⟨-, P, rfl⟩ := hD
    obtain ⟨U₁, U₂, U₃, hU₁, hU₂, hU₃, h12, h23, h13⟩ :=
      exists_upset_pairwise_inter_card_one (P 0) (P 1) (P 2)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h12
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h23
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h13
    have ha1 : a ∈ U₁ := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).1
    have ha2 : a ∈ U₂ := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
    have hb2 : b ∈ U₂ := (Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b)).1
    have hb3 : b ∈ U₃ := (Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b)).2
    have hc1 : c ∈ U₁ := (Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)).1
    have hc3 : c ∈ U₃ := (Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)).2
    refine ⟨{a, b, c}, fun y hy ↦ ?_, ?_⟩
    · have hya : y ≠ a := fun h ↦ hy (by simp [h])
      have hyb : y ≠ b := fun h ↦ hy (by simp [h])
      have hyc : y ≠ c := fun h ↦ hy (by simp [h])
      have hnot12 : ¬ (y ∈ U₁ ∧ y ∈ U₂) := fun h ↦ by
        have hy_mem : y ∈ ({a} : Finset V) := ha ▸ Finset.mem_inter.mpr h
        exact hya (Finset.mem_singleton.mp hy_mem)
      have hnot23 : ¬ (y ∈ U₂ ∧ y ∈ U₃) := fun h ↦ by
        have hy_mem : y ∈ ({b} : Finset V) := hb ▸ Finset.mem_inter.mpr h
        exact hyb (Finset.mem_singleton.mp hy_mem)
      have hnot13 : ¬ (y ∈ U₁ ∧ y ∈ U₃) := fun h ↦ by
        have hy_mem : y ∈ ({c} : Finset V) := hc ▸ Finset.mem_inter.mpr h
        exact hyc (Finset.mem_singleton.mp hy_mem)
      by_cases hy1 : y ∈ U₁
      · have hy2 : y ∉ U₂ := fun h ↦ hnot12 ⟨hy1, h⟩
        have hy3 : y ∉ U₃ := fun h ↦ hnot13 ⟨hy1, h⟩
        refine ⟨b, by simp, (majorityAdj_adj_iff_card_filter P 2 b y).mpr ?_⟩
        have hsub : ({1, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 ↦ @LT.lt V (P j).toLT y b := by
          intro j hj
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, ?_⟩
          fin_cases j
          · simp at hj
          · exact hU₂ y b hy2 hb2
          · exact hU₃ y b hy3 hb3
        exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
      · by_cases hy2 : y ∈ U₂
        · have hy3 : y ∉ U₃ := fun h ↦ hnot23 ⟨hy2, h⟩
          refine ⟨c, by simp, (majorityAdj_adj_iff_card_filter P 2 c y).mpr ?_⟩
          have hsub : ({0, 2} : Finset (Fin 3)) ⊆
              Finset.univ.filter fun j : Fin 3 ↦ @LT.lt V (P j).toLT y c := by
            intro j hj
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ j, ?_⟩
            fin_cases j
            · exact hU₁ y c hy1 hc1
            · simp at hj
            · exact hU₃ y c hy3 hc3
          exact (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
        · refine ⟨a, by simp, (majorityAdj_adj_iff_card_filter P 2 a y).mpr ?_⟩
          have hsub : ({0, 1} : Finset (Fin 3)) ⊆
              Finset.univ.filter fun j : Fin 3 ↦ @LT.lt V (P j).toLT y a := by
            intro j hj
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ j, ?_⟩
            fin_cases j
            · exact hU₁ y a hy1 ha1
            · exact hU₂ y a hy2 ha2
            · simp at hj
          exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
    · exact (Finset.card_insert_le a {b, c}).trans
        (Nat.succ_le_succ ((Finset.card_insert_le b {c}).trans (by simp)))

/-- **ABKKW Theorem 1**: every finite `2`-majority tournament `D` satisfies
`dominationNumber D ≤ 3`. -/
theorem IsKMajorityTournament.dominationNumber_le_three {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsKMajorityTournament D 2) : dominationNumber D ≤ 3 := by
  obtain ⟨S, hSdom, hScard⟩ := hD.exists_isDominatingSet_card_le_three
  exact (dominationNumber_le_of_isDominatingSet hSdom).trans hScard

/-- Extremal `2`-majority domination upper bound `PaperLib.Digraph.majorityDominationMax 2 ≤ 3`. -/
theorem majorityDominationMax_two_le_three : majorityDominationMax 2 ≤ 3 := by
  obtain ⟨n, T, hT, hdom⟩ :=
    exists_isKMajorityTournament_dominationNumber_eq_majorityDominationMax (by decide : 1 ≤ 2)
  exact hdom ▸ hT.dominationNumber_le_three

end TwoMajorityDomination

section Witnesses

/-- Combined bounds on `cycTournamentFinThree`: it is a `2`-majority tournament satisfying
`2 ≤ dominationNumber cycTournamentFinThree ≤ 3`. -/
theorem cycTournamentFinThree_dominationNumber_bounds :
    2 ≤ dominationNumber cycTournamentFinThree ∧ dominationNumber cycTournamentFinThree ≤ 3 :=
  ⟨dominationNumber_cycTournamentFinThree.ge,
    isKMajorityTournament_two_cycTournamentFinThree.dominationNumber_le_three⟩

/-- Sharpness witness for `1` vs `2` in `dominationNumber_le_three`: `cycTournamentFinThree` is a
`2`-majority tournament whose domination number is not at most `1`. -/
theorem exists_finThree_twoMajority_not_le_one :
    ∃ D : Digraph (Fin 3), IsKMajorityTournament D 2 ∧ ¬ dominationNumber D ≤ 1 :=
  ⟨cycTournamentFinThree, isKMajorityTournament_two_cycTournamentFinThree,
    by rw [dominationNumber_cycTournamentFinThree]; decide⟩

end Witnesses

end PaperLib.Digraph
