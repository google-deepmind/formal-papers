module

public import PaperLib.Combinatorics.Hypergraph.TuranSystem.LowerBound

import PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# Strict Lower Bound `1 / r < t(r + 1, r)` for All `r ≥ 3`

This file proves that `1 / r < turanSystemDensity (r + 1) r` (`1 / r < t(r + 1, r)`) holds
strictly for every `r ≥ 3`, covering both odd and even uniformities, via:

1. **Steiner-system and Johnson-connectivity classification**: structural cardinality bounds
   (`steiner_size_bound`, `partial_steiner_size_bound`, `maximal_clique_size_bound`) for
   `(r + 1)`-sets with `subedgeCount H K ∈ {1, r + 1}` inside a large finite vertex subset.
2. **Hypergraph Ramsey dichotomy & de Caen defect inequality**: combining finite `2`-color
   `(r + 1)`-uniform Ramsey numbers (`Finset.exists_isHypergraphRamsey₂`) with the double-counting
   excess identity (`subedgeCount_sub_one_sum`) and Cauchy–Schwarz (`cs_subedgeCount_ineq`) yields
   a uniform quantitative gap barring `t(r + 1, r) = 1 / r` when `r ≥ 3`.
3. **Strict lower bound and small-`r` sharpness**: `inv_lt_turanSystemDensity_succ`,
   `one_third_lt_turanSystemDensity_four_three`, and the sharpness counterexample
   `not_inv_lt_turanSystemDensity_one_two` (`t(2, 1) = 1` and `t(3, 2) = 1 / 2`).

## Main declarations

- `TauCeti.UniformHypergraph.inv_lt_turanSystemDensity_succ`
- `TauCeti.UniformHypergraph.one_third_lt_turanSystemDensity_four_three`
- `TauCeti.UniformHypergraph.not_inv_lt_turanSystemDensity_one_two`

## References

* Oleg Pikhurko, Oleg Verbitsky, Maksim Zhukovskii, *New Bounds for the Optimal Density of
  Covering Single-Insertion Codes via the Turán Density*, arXiv:2409.06425 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Filter
open PaperLib.UniformHypergraph

namespace TauCeti.UniformHypergraph

section StrictLower

private lemma mul_choose_succ_eq' {n r : ℕ} (hrn : r ≤ n) :
    (r + 1) * n.choose (r + 1) = (n - r) * n.choose r := by
  by_cases hlt : r + 1 ≤ n
  · refine Nat.eq_of_mul_eq_mul_right
      (show 0 < r.factorial * (n - r - 1).factorial by positivity) ?_
    have hfac_n : (n - r).factorial = (n - r) * (n - r - 1).factorial := by
      calc (n - r).factorial
          = (n - r - 1 + 1).factorial := by congr 1; omega
        _ = (n - r - 1 + 1) * (n - r - 1).factorial := Nat.factorial_succ _
        _ = (n - r) * (n - r - 1).factorial := by rw [show n - r - 1 + 1 = n - r by omega]
    calc (r + 1) * n.choose (r + 1) * (r.factorial * (n - r - 1).factorial)
        = n.choose (r + 1) * ((r + 1) * r.factorial) * (n - r - 1).factorial := by ring
      _ = n.choose (r + 1) * (r + 1).factorial * (n - (r + 1)).factorial := by
            rw [← Nat.factorial_succ, Nat.sub_sub]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hlt
      _ = n.choose r * r.factorial * (n - r).factorial :=
            (Nat.choose_mul_factorial_mul_factorial hrn).symm
      _ = n.choose r * r.factorial * ((n - r) * (n - r - 1).factorial) := by rw [hfac_n]
      _ = (n - r) * n.choose r * (r.factorial * (n - r - 1).factorial) := by ring
  · have hEq : n = r := by omega
    subst hEq
    simp

private lemma sub_add_one_mul_choose_pred_eq' {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (n - r + 1) * n.choose (r - 1) = r * n.choose r := by
  have h := mul_choose_succ_eq' (n := n) (r := r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega, show n - (r - 1) = n - r + 1 by omega] at h
  exact h.symm

private lemma steiner_size_bound {V : Type*} [DecidableEq V] {s : ℕ} (hs : 1 ≤ s)
    {C : Finset V} (hC : s + 1 ≤ #C) {F : Finset (Finset V)}
    (hFunif : ∀ e ∈ F, e ⊆ C ∧ #e = s)
    (hFexact : ∀ A ∈ C.powersetCard (s + 1), #{e ∈ F | e ⊆ A} = 1) :
    #C ≤ 2 * s := by
  have hsum1 : #F * (#C - s) = (#C).choose (s + 1) := by
    calc #F * (#C - s)
        = ∑ _e ∈ F, (#C - s) := by rw [sum_const, smul_eq_mul]
      _ = ∑ e ∈ F, #((C.powersetCard (s + 1)).filter (e ⊆ ·)) := by
          refine sum_congr rfl fun e he ↦ ?_
          rcases hFunif e he with ⟨heC, hes⟩
          have hbij : #(C \ e) = #((C.powersetCard (s + 1)).filter (e ⊆ ·)) := by
            refine card_bij (fun x _ ↦ insert x e) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ _ hEq ↦ ?_)
              (fun K hK ↦ ?_)
            · exact mem_filter.mpr ⟨mem_powersetCard.mpr
                ⟨insert_subset (Finset.mem_sdiff.mp hx).1 heC,
                  by rw [card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hes]⟩,
                subset_insert x e⟩
            · exact (mem_insert.mp (hEq ▸ mem_insert_self x₁ e)).resolve_right
                (Finset.mem_sdiff.mp hx₁).2
            · rcases mem_filter.mp hK with ⟨hKcard, heK⟩
              rcases mem_powersetCard.mp hKcard with ⟨hKC, hKsize⟩
              have hd : #(K \ e) = 1 := by rw [card_sdiff_of_subset heK, hKsize, hes]; omega
              rcases card_eq_one.mp hd with ⟨x, hx⟩
              have hxK : x ∈ K := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
              have hxe : x ∉ e := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
              exact ⟨x, Finset.mem_sdiff.mpr ⟨hKC hxK, hxe⟩, eq_of_subset_of_card_le
                (insert_subset hxK heK) (by rw [card_insert_of_notMem hxe, hes, hKsize])⟩
          rw [← hbij, card_sdiff_of_subset heC, hes]
      _ = ∑ e ∈ F, ∑ A ∈ C.powersetCard (s + 1), if e ⊆ A then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ A ∈ C.powersetCard (s + 1), ∑ e ∈ F, if e ⊆ A then 1 else 0 := sum_comm
      _ = ∑ _A ∈ C.powersetCard (s + 1), 1 := sum_congr rfl fun A hA ↦ by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hFexact A hA
      _ = (#C).choose (s + 1) := by rw [sum_const, smul_eq_mul, mul_one, card_powersetCard]
  have hcodeg : ∀ B ∈ C.powersetCard (s - 1), #{e ∈ F | B ⊆ e} ≤ 1 := by
    intro B hB
    by_contra! hgt
    rcases one_lt_card.mp hgt with ⟨e₁, he₁, e₂, he₂, hne⟩
    rcases mem_filter.mp he₁ with ⟨he₁F, hBe₁⟩
    rcases mem_filter.mp he₂ with ⟨he₂F, hBe₂⟩
    have h₁ : e₁ ⊆ C ∧ #e₁ = s := hFunif e₁ he₁F
    have h₂ : e₂ ⊆ C ∧ #e₂ = s := hFunif e₂ he₂F
    have hBsub : B ⊆ e₁ ∩ e₂ := subset_inter hBe₁ hBe₂
    have hBcard : s - 1 ≤ #(e₁ ∩ e₂) := (mem_powersetCard.mp hB).2 ▸ card_le_card hBsub
    have hadd := card_inter_add_card_union e₁ e₂
    rw [h₁.2, h₂.2] at hadd
    have hunion_ge : s + 1 ≤ #(e₁ ∪ e₂) := by
      by_contra! hlt
      have heq1 : e₁ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_left (by omega)
      have heq2 : e₂ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (heq1.trans heq2.symm)
    have hunion_eq : #(e₁ ∪ e₂) = s + 1 := by omega
    have hmem : e₁ ∪ e₂ ∈ C.powersetCard (s + 1) :=
      mem_powersetCard.mpr ⟨union_subset h₁.1 h₂.1, hunion_eq⟩
    have hcard_ge : 2 ≤ #{e ∈ F | e ⊆ e₁ ∪ e₂} := one_lt_card.mpr
      ⟨e₁, mem_filter.mpr ⟨he₁F, subset_union_left⟩,
       e₂, mem_filter.mpr ⟨he₂F, subset_union_right⟩, hne⟩
    have heq1 := hFexact (e₁ ∪ e₂) hmem
    omega
  have hsum2 : s * #F ≤ (#C).choose (s - 1) := by
    calc s * #F
        = ∑ _e ∈ F, s := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ e ∈ F, #((C.powersetCard (s - 1)).filter (· ⊆ e)) := by
          refine sum_congr rfl fun e he ↦ ?_
          rcases hFunif e he with ⟨heC, hes⟩
          have hfilt : (C.powersetCard (s - 1)).filter (· ⊆ e) = e.powersetCard (s - 1) := by
            ext B; simp only [mem_filter, mem_powersetCard]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans heC, h.2⟩, h.1⟩⟩
          rw [hfilt, card_powersetCard, hes, Nat.choose_symm hs,
            Nat.choose_one_right]
      _ = ∑ e ∈ F, ∑ B ∈ C.powersetCard (s - 1), if B ⊆ e then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ B ∈ C.powersetCard (s - 1), ∑ e ∈ F, if B ⊆ e then 1 else 0 := sum_comm
      _ = ∑ B ∈ C.powersetCard (s - 1), #{e ∈ F | B ⊆ e} :=
          sum_congr rfl fun _ _ ↦ by rw [← sum_filter, card_eq_sum_ones, sum_filter]
      _ ≤ ∑ _B ∈ C.powersetCard (s - 1), 1 := sum_le_sum hcodeg
      _ = (#C).choose (s - 1) := by rw [sum_const, smul_eq_mul, mul_one, card_powersetCard]
  have hprod : s * (#C).choose (s + 1) ≤ (#C - s) * (#C).choose (s - 1) := by
    calc s * (#C).choose (s + 1)
        = s * (#F * (#C - s)) := by rw [hsum1]
      _ = (#C - s) * (s * #F) := by ring
      _ ≤ (#C - s) * (#C).choose (s - 1) := Nat.mul_le_mul_left _ hsum2
  have hch1 : (s + 1) * (#C).choose (s + 1) = (#C - s) * (#C).choose s :=
    mul_choose_succ_eq' (by omega)
  have hch2 : (#C - s + 1) * (#C).choose (s - 1) = s * (#C).choose s :=
    sub_add_one_mul_choose_pred_eq' hs (by omega)
  have hmul : (#C - s + 1) * ((s + 1) * (s * (#C).choose (s + 1))) ≤
      (#C - s + 1) * ((s + 1) * ((#C - s) * (#C).choose (s - 1))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)
  have hLHS : (#C - s + 1) * ((s + 1) * (s * (#C).choose (s + 1))) =
      s * (#C - s) * ((#C - s + 1) * (#C).choose s) := by
    calc (#C - s + 1) * ((s + 1) * (s * (#C).choose (s + 1)))
        = s * (#C - s + 1) * ((s + 1) * (#C).choose (s + 1)) := by ring
      _ = s * (#C - s + 1) * ((#C - s) * (#C).choose s) := by rw [hch1]
      _ = s * (#C - s) * ((#C - s + 1) * (#C).choose s) := by ring
  have hRHS : (#C - s + 1) * ((s + 1) * ((#C - s) * (#C).choose (s - 1))) =
      s * (#C - s) * ((s + 1) * (#C).choose s) := by
    calc (#C - s + 1) * ((s + 1) * ((#C - s) * (#C).choose (s - 1)))
        = (s + 1) * (#C - s) * ((#C - s + 1) * (#C).choose (s - 1)) := by ring
      _ = (s + 1) * (#C - s) * (s * (#C).choose s) := by rw [hch2]
      _ = s * (#C - s) * ((s + 1) * (#C).choose s) := by ring
  rw [hLHS, hRHS] at hmul
  have hpos : 0 < s * (#C - s) := Nat.mul_pos hs (by omega)
  have hle_ch : (#C - s + 1) * (#C).choose s ≤ (s + 1) * (#C).choose s :=
    Nat.le_of_mul_le_mul_left hmul hpos
  have hch_pos : 0 < (#C).choose s := Nat.choose_pos (by omega)
  have hle_step : #C - s + 1 ≤ s + 1 := Nat.le_of_mul_le_mul_right hle_ch hch_pos
  omega

private lemma partial_steiner_size_bound {V : Type*} [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    {C : Finset V} (hC : r + 1 ≤ #C) {H : UniformHypergraph r V}
    (hexact : ∀ K ∈ C.powersetCard (r + 1), subedgeCount H K = 1) :
    #C ≤ 2 * r := by
  let F := H.edges.filter (· ⊆ C)
  exact steiner_size_bound hr hC
    (fun e he ↦ ⟨(mem_filter.mp he).2, H.edge_card e (mem_filter.mp he).1⟩)
    fun A hA ↦ by
      have hAC : A ⊆ C := (mem_powersetCard.mp hA).1
      have hfilt : F.filter (· ⊆ A) = H.edges.filter (· ⊆ A) := by
        ext e; simp only [F, mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hAC⟩, h.2⟩⟩
      have h1 := hexact A hA
      rw [subedgeCount_def] at h1
      simpa using hfilt.symm ▸ h1

private lemma clique_swap_constant {V : Type*} [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    {H : UniformHypergraph r V} {L C : Finset V} (hCL : C ⊆ L) (hC : r + 1 ≤ #C)
    (hCclique : ∀ e ∈ C.powersetCard r, e ∈ H.edges)
    (htype : ∀ K ⊆ L, #K = r + 1 → subedgeCount H K = 1 ∨ subedgeCount H K = r + 1)
    {v : V} (hvL : v ∈ L) (hv : v ∉ C) :
    (∀ B ∈ C.powersetCard r, subedgeCount H (insert v B) = 1) ∨
      (∀ B ∈ C.powersetCard r, subedgeCount H (insert v B) = r + 1) := by
  have hstep : ∀ B₁ ∈ C.powersetCard r, ∀ B₂ ∈ C.powersetCard r,
      #(B₁ \ B₂) = 1 → subedgeCount H (insert v B₁) = subedgeCount H (insert v B₂) := by
    intro B₁ hB₁ B₂ hB₂ hdiff
    rcases mem_powersetCard.mp hB₁ with ⟨hB₁C, hB₁card⟩
    rcases mem_powersetCard.mp hB₂ with ⟨hB₂C, hB₂card⟩
    have hv₁ : v ∉ B₁ := fun h ↦ hv (hB₁C h)
    have hv₂ : v ∉ B₂ := fun h ↦ hv (hB₂C h)
    have hK₁ : #(insert v B₁) = r + 1 := by rw [card_insert_of_notMem hv₁, hB₁card]
    have hK₂ : #(insert v B₂) = r + 1 := by rw [card_insert_of_notMem hv₂, hB₂card]
    have hK₁L : insert v B₁ ⊆ L := insert_subset hvL (hB₁C.trans hCL)
    have hK₂L : insert v B₂ ⊆ L := insert_subset hvL (hB₂C.trans hCL)
    have hinter_card : #(B₁ ∩ B₂) = r - 1 := by
      have h := card_sdiff_add_card_inter B₁ B₂; omega
    let e := insert v (B₁ ∩ B₂)
    have hv_inter : v ∉ B₁ ∩ B₂ := fun h ↦ hv₁ (inter_subset_left h)
    have he_card : #e = r := by rw [card_insert_of_notMem hv_inter, hinter_card]; omega
    have he_sub₁ : e ⊆ insert v B₁ := insert_subset_insert v inter_subset_left
    have he_sub₂ : e ⊆ insert v B₂ := insert_subset_insert v inter_subset_right
    have he_mem₁ : e ∈ H.edges ↔ subedgeCount H (insert v B₁) = r + 1 := by
      refine ⟨fun heH ↦ ?_, fun hfull ↦ ?_⟩
      · have hne : B₁ ≠ e := fun hEq ↦ hv₁ (hEq ▸ mem_insert_self v _)
        have h2 : 2 ≤ subedgeCount H (insert v B₁) := one_lt_subedgeCount_of_mem
          (hCclique B₁ hB₁) (subset_insert v B₁) heH he_sub₁ hne
        rcases htype _ hK₁L hK₁ with h1 | hr1
        · omega
        · exact hr1
      · exact subset_edges_of_subedgeCount_eq_succ hK₁ hfull e
          (mem_powersetCard.mpr ⟨he_sub₁, he_card⟩)
    have he_mem₂ : e ∈ H.edges ↔ subedgeCount H (insert v B₂) = r + 1 := by
      refine ⟨fun heH ↦ ?_, fun hfull ↦ ?_⟩
      · have hne : B₂ ≠ e := fun hEq ↦ hv₂ (hEq ▸ mem_insert_self v _)
        have h2 : 2 ≤ subedgeCount H (insert v B₂) := one_lt_subedgeCount_of_mem
          (hCclique B₂ hB₂) (subset_insert v B₂) heH he_sub₂ hne
        rcases htype _ hK₂L hK₂ with h1 | hr1
        · omega
        · exact hr1
      · exact subset_edges_of_subedgeCount_eq_succ hK₂ hfull e
          (mem_powersetCard.mpr ⟨he_sub₂, he_card⟩)
    rcases htype _ hK₁L hK₁ with h1 | hr1 <;> rcases htype _ hK₂L hK₂ with h2 | hr2
    · exact h1.trans h2.symm
    · exact absurd (he_mem₁.mp (he_mem₂.mpr hr2)) (by omega)
    · exact absurd (he_mem₂.mp (he_mem₁.mpr hr1)) (by omega)
    · exact hr1.trans hr2.symm
  have hconst : ∀ d : ℕ, ∀ B₁ ∈ C.powersetCard r, ∀ B₂ ∈ C.powersetCard r,
      #(B₁ \ B₂) = d → subedgeCount H (insert v B₁) = subedgeCount H (insert v B₂) := by
    intro d
    induction d with
    | zero =>
        intro B₁ hB₁ B₂ hB₂ h0
        have hsub : B₁ ⊆ B₂ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
        have hEq : B₁ = B₂ := eq_of_subset_of_card_le hsub
          (by rw [(mem_powersetCard.mp hB₁).2, (mem_powersetCard.mp hB₂).2])
        rw [hEq]
    | succ d ih =>
        intro B₁ hB₁ B₂ hB₂ hd
        have hne1 : (B₁ \ B₂).Nonempty := card_pos.mp (by omega)
        have hne2 : (B₂ \ B₁).Nonempty := by
          refine card_pos.mp ?_
          have h1 := card_sdiff_add_card_inter B₁ B₂
          have h2 := card_sdiff_add_card_inter B₂ B₁
          rw [inter_comm] at h2
          rw [(mem_powersetCard.mp hB₁).2] at h1
          rw [(mem_powersetCard.mp hB₂).2] at h2
          omega
        rcases hne1 with ⟨x, hx⟩
        rcases hne2 with ⟨y, hy⟩
        have hxB₁ : x ∈ B₁ := (Finset.mem_sdiff.mp hx).1
        have hxB₂ : x ∉ B₂ := (Finset.mem_sdiff.mp hx).2
        have hyB₂ : y ∈ B₂ := (Finset.mem_sdiff.mp hy).1
        have hyB₁ : y ∉ B₁ := (Finset.mem_sdiff.mp hy).2
        let B' := insert y (B₁.erase x)
        have hB' : B' ∈ C.powersetCard r := by
          refine mem_powersetCard.mpr ⟨insert_subset ((mem_powersetCard.mp hB₂).1 hyB₂)
            ((erase_subset x B₁).trans (mem_powersetCard.mp hB₁).1), ?_⟩
          have hy_not : y ∉ B₁.erase x := fun h ↦ hyB₁ (erase_subset x B₁ h)
          rw [card_insert_of_notMem hy_not, card_erase_of_mem hxB₁, (mem_powersetCard.mp hB₁).2]
          omega
        have hdiff1 : #(B₁ \ B') = 1 := by
          have heq : B₁ \ B' = {x} := by
            ext z
            simp only [B', Finset.mem_sdiff, mem_insert, mem_erase, mem_singleton]
            refine ⟨fun ⟨hz1, hnot⟩ ↦ ?_, fun hzx ↦ ?_⟩
            · by_contra hne
              exact hnot (Or.inr ⟨hne, hz1⟩)
            · subst hzx
              refine ⟨hxB₁, ?_⟩
              rintro (hxy | ⟨habs, _⟩)
              · exact hyB₁ (hxy ▸ hxB₁)
              · exact habs rfl
          rw [heq, card_singleton]
        have hdiff2 : #(B' \ B₂) = d := by
          have heq : B' \ B₂ = (B₁ \ B₂).erase x := by
            ext z
            simp only [B', Finset.mem_sdiff, mem_insert, mem_erase]
            refine ⟨fun ⟨hz, hz2⟩ ↦ ?_, fun ⟨hzx, hz1, hz2⟩ ↦ ⟨Or.inr ⟨hzx, hz1⟩, hz2⟩⟩
            rcases hz with rfl | ⟨hzx, hz1⟩
            · exact absurd hyB₂ hz2
            · exact ⟨hzx, hz1, hz2⟩
          rw [heq, card_erase_of_mem hx, hd]
          simp
        exact (hstep B₁ hB₁ B' hB' hdiff1).trans (ih B' hB' B₂ hB₂ hdiff2)
  rcases Finset.exists_subset_card_eq (show r ≤ #C by omega) with ⟨B₀, hB₀C, hB₀card⟩
  have hB₀ : B₀ ∈ C.powersetCard r := mem_powersetCard.mpr ⟨hB₀C, hB₀card⟩
  have hv₀ : v ∉ B₀ := fun h ↦ hv (hB₀C h)
  rcases htype (insert v B₀) (insert_subset hvL (hB₀C.trans hCL))
      (by rw [card_insert_of_notMem hv₀, hB₀card]) with h1 | hr1
  · left; intro B hB; exact (hconst #(B \ B₀) B hB B₀ hB₀ rfl).trans h1
  · right; intro B hB; exact (hconst #(B \ B₀) B hB B₀ hB₀ rfl).trans hr1

private lemma maximal_clique_size_bound {V : Type*} [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r V} {L C : Finset V} (hCL : C ⊆ L) (hCcard : r + 1 ≤ #C)
    (hCmax : ∀ S ⊆ L, (∀ e ∈ S.powersetCard r, e ∈ H.edges) → #S ≤ #C)
    (hCclique : ∀ e ∈ C.powersetCard r, e ∈ H.edges)
    (htype : ∀ K ⊆ L, #K = r + 1 → subedgeCount H K = 1 ∨ subedgeCount H K = r + 1)
    (hLrest : 2 ≤ #(L \ C)) :
    #C ≤ 2 * r - 4 := by
  have hno_single : ∀ v ∈ L \ C, ∀ A ∈ C.powersetCard (r - 1), insert v A ∉ H.edges := by
    intro v hv A hA hmem
    have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
    have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
    have hAC : A ⊆ C := (mem_powersetCard.mp hA).1
    have hAcard : #A = r - 1 := (mem_powersetCard.mp hA).2
    rcases clique_swap_constant (by omega : 1 ≤ r) hCL hCcard hCclique htype hvL hvC
        with h1 | hr1
    · rcases Finset.exists_subset_card_eq (show 1 ≤ #(C \ A) by
          rw [card_sdiff_of_subset hAC, hAcard]; omega) with ⟨S₁, hS₁sub, hS₁card⟩
      rcases card_eq_one.mp hS₁card with ⟨x, hx⟩
      have hx_sdiff := Finset.mem_sdiff.mp (hS₁sub (hx ▸ mem_singleton_self x))
      have hxC : x ∈ C := hx_sdiff.1
      have hxA : x ∉ A := hx_sdiff.2
      let B := insert x A
      have hB : B ∈ C.powersetCard r := mem_powersetCard.mpr
        ⟨insert_subset hxC hAC, by rw [card_insert_of_notMem hxA, hAcard]; omega⟩
      have hBv : subedgeCount H (insert v B) = 1 := h1 B hB
      have hvB : v ∈ insert v A := mem_insert_self v A
      have hne : B ≠ insert v A := fun hEq ↦ hvC ((mem_powersetCard.mp hB).1 (hEq ▸ hvB))
      have hsub2 : insert v A ⊆ insert v B := insert_subset_insert v (subset_insert x A)
      have hge2 : 2 ≤ subedgeCount H (insert v B) := one_lt_subedgeCount_of_mem
        (hCclique B hB) (subset_insert v B) hmem hsub2 hne
      omega
    · have hclique_v : ∀ e ∈ (insert v C).powersetCard r, e ∈ H.edges := by
        intro e he
        rcases mem_powersetCard.mp he with ⟨he_sub, he_card⟩
        by_cases hve : v ∈ e
        · have hsubC : e.erase v ⊆ C := fun z hz ↦
            (mem_insert.mp (he_sub (erase_subset v e hz))).resolve_left (mem_erase.mp hz).1
          have her_card : #(e.erase v) = r - 1 := by rw [card_erase_of_mem hve, he_card]
          rcases Finset.exists_subset_card_eq (show 1 ≤ #(C \ e.erase v) by
              rw [card_sdiff_of_subset hsubC, her_card]; omega) with ⟨S₁, hS₁sub, hS₁card⟩
          rcases card_eq_one.mp hS₁card with ⟨x, hx⟩
          have hx_sdiff := Finset.mem_sdiff.mp (hS₁sub (hx ▸ mem_singleton_self x))
          have hxC : x ∈ C := hx_sdiff.1
          have hx_not : x ∉ e.erase v := hx_sdiff.2
          let B := insert x (e.erase v)
          have hB : B ∈ C.powersetCard r := mem_powersetCard.mpr
            ⟨insert_subset hxC hsubC, by rw [card_insert_of_notMem hx_not, her_card]; omega⟩
          have hfull := hr1 B hB
          have hvB : v ∉ B := fun h ↦ hvC ((mem_powersetCard.mp hB).1 h)
          have hKB : #(insert v B) = r + 1 := by
            rw [card_insert_of_notMem hvB, (mem_powersetCard.mp hB).2]
          have he_in : e ∈ (insert v B).powersetCard r := mem_powersetCard.mpr
            ⟨fun z hz ↦ by
              by_cases hzv : z = v
              · subst hzv; exact mem_insert_self z B
              · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzv, hz⟩)),
             he_card⟩
          exact subset_edges_of_subedgeCount_eq_succ hKB hfull e he_in
        · exact hCclique e (mem_powersetCard.mpr ⟨fun z hz ↦
            (mem_insert.mp (he_sub hz)).resolve_left fun hzv ↦ hve (hzv ▸ hz), he_card⟩)
      have hle := hCmax (insert v C) (insert_subset hvL hCL) hclique_v
      rw [card_insert_of_notMem hvC] at hle
      omega
  rcases one_lt_card.mp hLrest with ⟨u, hu, v, hv, huv⟩
  have huL : u ∈ L := (Finset.mem_sdiff.mp hu).1
  have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
  have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
  have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
  let F : Finset (Finset V) :=
    (C.powersetCard (r - 2)).filter fun D ↦ insert u (insert v D) ∈ H.edges
  have hFunif : ∀ e ∈ F, e ⊆ C ∧ #e = r - 2 := fun e he ↦
    ⟨(mem_powersetCard.mp (mem_filter.mp he).1).1, (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
  have hFexact : ∀ A ∈ C.powersetCard (r - 1), #{e ∈ F | e ⊆ A} = 1 := by
    intro A hA
    rcases mem_powersetCard.mp hA with ⟨hAC, hAcard⟩
    have huA : u ∉ A := fun h ↦ huC (hAC h)
    have hvA : v ∉ A := fun h ↦ hvC (hAC h)
    let K := insert u (insert v A)
    have hKL : K ⊆ L := insert_subset huL (insert_subset hvL (hAC.trans hCL))
    have hKcard : #K = r + 1 := by
      rw [card_insert_of_notMem (by simp [huA, huv]), card_insert_of_notMem hvA, hAcard]
      omega
    have hwK_lt : subedgeCount H K < r + 1 := by
      refine subedgeCount_lt_succ_of_not_mem hKcard (mem_powersetCard.mpr ⟨fun z hz ↦ ?_, ?_⟩)
        (hno_single u hu A hA)
      · rcases mem_insert.mp hz with rfl | hzA
        · exact mem_insert_self z _
        · exact mem_insert_of_mem (mem_insert_of_mem hzA)
      · rw [card_insert_of_notMem huA, hAcard]; omega
    have hwK_eq1 : subedgeCount H K = 1 := by
      rcases htype K hKL hKcard with h1 | hr1
      · exact h1
      · omega
    have hbij : #{e ∈ F | e ⊆ A} = subedgeCount H K := by
      rw [subedgeCount_def]
      refine card_bij (fun D _ ↦ insert u (insert v D)) (fun D hD ↦ ?_)
        (fun D₁ hD₁ D₂ hD₂ hEq ↦ ?_) (fun e he ↦ ?_)
      · rcases mem_filter.mp hD with ⟨hDF, hDA⟩
        exact mem_filter.mpr
          ⟨(mem_filter.mp hDF).2, insert_subset_insert u (insert_subset_insert v hDA)⟩
      · rcases mem_filter.mp hD₁ with ⟨hDF₁, _⟩
        rcases mem_filter.mp hD₂ with ⟨hDF₂, _⟩
        have hD₁C : D₁ ⊆ C := (mem_powersetCard.mp (mem_filter.mp hDF₁).1).1
        have hD₂C : D₂ ⊆ C := (mem_powersetCard.mp (mem_filter.mp hDF₂).1).1
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · rcases mem_insert.mp (hEq ▸ mem_insert_of_mem (mem_insert_of_mem hz)) with rfl | hzm
          · exact absurd (hD₁C hz) huC
          · rcases mem_insert.mp hzm with rfl | hzD₂
            · exact absurd (hD₁C hz) hvC
            · exact hzD₂
        · rcases mem_insert.mp (hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem hz)) with rfl | hzm
          · exact absurd (hD₂C hz) huC
          · rcases mem_insert.mp hzm with rfl | hzD₁
            · exact absurd (hD₂C hz) hvC
            · exact hzD₁
      · rcases mem_filter.mp he with ⟨heH, heK⟩
        have hue : u ∈ e := by
          by_contra hu_not
          have he_sub : e ⊆ insert v A := fun z hz ↦
            (mem_insert.mp (heK hz)).resolve_left fun hzu ↦ hu_not (hzu ▸ hz)
          have hvc : #(insert v A) = r := by rw [card_insert_of_notMem hvA, hAcard]; omega
          have heEq : e = insert v A := eq_of_subset_of_card_le he_sub
            (by rw [H.edge_card e heH, hvc])
          exact hno_single v hv A hA (heEq ▸ heH)
        have hve : v ∈ e := by
          by_contra hv_not
          have he_sub : e ⊆ insert u A := fun z hz ↦ by
            rcases mem_insert.mp (heK hz) with rfl | hzm
            · exact mem_insert_self z A
            · rcases mem_insert.mp hzm with rfl | hzA
              · exact absurd hz hv_not
              · exact mem_insert_of_mem hzA
          have huc : #(insert u A) = r := by rw [card_insert_of_notMem huA, hAcard]; omega
          have heEq : e = insert u A := eq_of_subset_of_card_le he_sub
            (by rw [H.edge_card e heH, huc])
          exact hno_single u hu A hA (heEq ▸ heH)
        let D := (e.erase u).erase v
        have hDA : D ⊆ A := fun z hz ↦ by
          have hzv : z ≠ v := (mem_erase.mp hz).1
          have hzm := mem_erase.mp (mem_erase.mp hz).2
          rcases mem_insert.mp (heK hzm.2) with rfl | h1
          · exact absurd rfl hzm.1
          · rcases mem_insert.mp h1 with rfl | hzA
            · exact absurd rfl hzv
            · exact hzA
        have hDcard : #D = r - 2 := by
          have hv_eu : v ∈ e.erase u := mem_erase.mpr ⟨huv.symm, hve⟩
          rw [card_erase_of_mem hv_eu, card_erase_of_mem hue, H.edge_card e heH]
          omega
        have hDeq : insert u (insert v D) = e := by
          ext z; simp only [D, mem_insert, mem_erase]
          refine ⟨?_, fun hze ↦ ?_⟩
          · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
          · by_cases hzu : z = u
            · exact Or.inl hzu
            · by_cases hzv : z = v
              · exact Or.inr (Or.inl hzv)
              · exact Or.inr (Or.inr ⟨hzv, hzu, hze⟩)
        exact ⟨D, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨hDA.trans hAC, hDcard⟩, hDeq ▸ heH⟩, hDA⟩, hDeq⟩
    rw [hbij, hwK_eq1]
  have hle := steiner_size_bound (s := r - 2) (by omega) (by omega) hFunif
    (fun A hA ↦ hFexact A (by simpa [show r - 2 + 1 = r - 1 by omega] using hA))
  omega

private lemma dichotomy_of_no_intermediate {V : Type*} [DecidableEq V] {r m : ℕ} (hr : 3 ≤ r)
    (hm_min : 2 * r + 2 ≤ m)
    (hm_ramsey : IsHypergraphRamsey₂ (r + 1) (Fin m) (max (r + 1) (2 * r - 3)) (2 * r + 1))
    {H : UniformHypergraph r V} {L : Finset V} (hL : #L = m)
    (hno : ∀ K ∈ L.powersetCard (r + 1), subedgeCount H K = 1 ∨ subedgeCount H K = r + 1) :
    (m - 1).choose (r + 1) ≤ #((L.powersetCard (r + 1)).filter (subedgeCount H · = r + 1)) := by
  let eFin : Fin m ≃ ↥L := (L.equivFinOfCardEq hL).symm
  let c : {e : Finset (Fin m) // e.card = r + 1} → Fin 2 := fun e ↦
    if subedgeCount H (e.val.image fun i ↦ (eFin i).val) = r + 1 then 0 else 1
  have hcol := (isHypergraphRamsey₂_iff.mp hm_ramsey) c
  have hcl : ∃ S ⊆ L, (max (r + 1) (2 * r - 3) ≤ #S) ∧ ∀ e ∈ S.powersetCard r, e ∈ H.edges := by
    rcases hcol with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
    · let S' : Finset V := S.image fun i ↦ (eFin i).val
      have hinj : Function.Injective (fun i : Fin m ↦ (eFin i).val) :=
        Subtype.val_injective.comp eFin.injective
      have hS'L : S' ⊆ L := fun x hx ↦ by
        rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (eFin i).property
      have hS'card : #S' = max (r + 1) (2 * r - 3) := by
        rw [card_image_of_injective _ hinj, hScard]
      refine ⟨S', hS'L, hS'card.ge, fun e he ↦ ?_⟩
      rcases mem_powersetCard.mp he with ⟨heS', hecard⟩
      have h1_avail : 1 ≤ #(S' \ e) := by rw [card_sdiff_of_subset heS', hS'card, hecard]; omega
      rcases Finset.exists_subset_card_eq h1_avail with ⟨X, hXsub, hXcard⟩
      rcases card_eq_one.mp hXcard with ⟨x, hx⟩
      have hx_sdiff := Finset.mem_sdiff.mp (hXsub (hx ▸ mem_singleton_self x))
      have hxS' : x ∈ S' := hx_sdiff.1
      have hxe : x ∉ e := hx_sdiff.2
      let K := insert x e
      have hKS' : K ⊆ S' := insert_subset hxS' heS'
      have hKcard : #K = r + 1 := by rw [card_insert_of_notMem hxe, hecard]
      let K₀ : Finset (Fin m) := S.filter fun i ↦ (eFin i).val ∈ K
      have hK₀img : K₀.image (fun i ↦ (eFin i).val) = K := by
        ext y; simp only [K₀, mem_image, mem_filter]
        refine ⟨fun ⟨i, ⟨_, hiK⟩, hy⟩ ↦ hy ▸ hiK, fun hyK ↦ ?_⟩
        rcases mem_image.mp (hKS' hyK) with ⟨i, hiS, hiy⟩
        exact ⟨i, ⟨hiS, hiy ▸ hyK⟩, hiy⟩
      have hK₀card : #K₀ = r + 1 := by rw [← card_image_of_injective K₀ hinj, hK₀img, hKcard]
      have hcolor0 := (isUniformMono_iff.mp hSmono) K₀ hK₀card (filter_subset _ S)
      have hfull : subedgeCount H K = r + 1 := by
        dsimp only [c] at hcolor0; rw [hK₀img] at hcolor0
        split_ifs at hcolor0 with h
        · exact h
        · exact absurd hcolor0 (by decide)
      exact subset_edges_of_subedgeCount_eq_succ hKcard hfull e
        (mem_powersetCard.mpr ⟨subset_insert x e, hecard⟩)
    · exfalso
      let T' : Finset V := T.image fun i ↦ (eFin i).val
      have hinj : Function.Injective (fun i : Fin m ↦ (eFin i).val) :=
        Subtype.val_injective.comp eFin.injective
      have hT'L : T' ⊆ L := fun x hx ↦ by
        rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (eFin i).property
      have hT'card : #T' = 2 * r + 1 := by rw [card_image_of_injective _ hinj, hTcard]
      have hexact : ∀ K ∈ T'.powersetCard (r + 1), subedgeCount H K = 1 := fun K hK ↦ by
        rcases mem_powersetCard.mp hK with ⟨hKT', hKcard⟩
        let K₀ : Finset (Fin m) := T.filter fun i ↦ (eFin i).val ∈ K
        have hK₀img : K₀.image (fun i ↦ (eFin i).val) = K := by
          ext y; simp only [K₀, mem_image, mem_filter]
          refine ⟨fun ⟨i, ⟨_, hiK⟩, hy⟩ ↦ hy ▸ hiK, fun hyK ↦ ?_⟩
          rcases mem_image.mp (hKT' hyK) with ⟨i, hiT, hiy⟩
          exact ⟨i, ⟨hiT, hiy ▸ hyK⟩, hiy⟩
        have hK₀card : #K₀ = r + 1 := by rw [← card_image_of_injective K₀ hinj, hK₀img, hKcard]
        have hcolor1 := (isUniformMono_iff.mp hTmono) K₀ hK₀card (filter_subset _ T)
        dsimp only [c] at hcolor1; rw [hK₀img] at hcolor1
        split_ifs at hcolor1 with h
        · exact absurd hcolor1 (by decide)
        · rcases hno K (mem_powersetCard.mpr ⟨hKT'.trans hT'L, hKcard⟩) with h1 | hr1
          · exact h1
          · exact absurd hr1 h
      have hbound := partial_steiner_size_bound (by omega : 1 ≤ r) (by omega) hexact
      omega
  let cliques := L.powerset.filter fun S ↦ ∀ e ∈ S.powersetCard r, e ∈ H.edges
  have hcl_ne : cliques.Nonempty := by
    rcases hcl with ⟨S, hSL, _, hScl⟩
    exact ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hSL, hScl⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := cliques.exists_max_image Finset.card hcl_ne
  rcases mem_filter.mp hCmem with ⟨hCpow, hCcl⟩
  have hCL : C ⊆ L := mem_powerset.mp hCpow
  rcases hcl with ⟨S₀, hS₀L, hS₀card, hS₀cl⟩
  have hCge : max (r + 1) (2 * r - 3) ≤ #C :=
    hS₀card.trans (hCmax S₀ (mem_filter.mpr ⟨mem_powerset.mpr hS₀L, hS₀cl⟩))
  have hLrest_lt : #(L \ C) < 2 := by
    by_contra! hge2
    have hle := maximal_clique_size_bound hr hCL (by omega)
      (fun S hSL hScl ↦ hCmax S (mem_filter.mpr ⟨mem_powerset.mpr hSL, hScl⟩))
      hCcl (fun K hKL hKcard ↦ hno K (mem_powersetCard.mpr ⟨hKL, hKcard⟩)) hge2
    omega
  have hCcard_ge : m - 1 ≤ #C := by
    have hdiff : #(L \ C) = #L - #C := card_sdiff_of_subset hCL
    omega
  rcases Finset.exists_subset_card_eq hCcard_ge with ⟨C', hC'C, hC'card⟩
  have hsub_full : C'.powersetCard (r + 1) ⊆
      (L.powersetCard (r + 1)).filter (subedgeCount H · = r + 1) := by
    intro K hK
    rcases mem_powersetCard.mp hK with ⟨hKC', hKcard⟩
    have hKL : K ⊆ L := hKC'.trans (hC'C.trans hCL)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hKL, hKcard⟩, ?_⟩
    have hsub_edge : K.powersetCard r ⊆ H.edges.filter (· ⊆ K) := fun e he ↦
      mem_filter.mpr ⟨hCcl e (mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp he).1.trans (hKC'.trans hC'C), (mem_powersetCard.mp he).2⟩),
        (mem_powersetCard.mp he).1⟩
    have hle := card_le_card hsub_edge
    rw [card_powersetCard, hKcard, Nat.choose_succ_self_right, ← subedgeCount_def] at hle
    exact le_antisymm (subedgeCount_le H hKcard) hle
  have hcard_le := card_le_card hsub_full
  rwa [card_powersetCard, hC'card] at hcard_le

private lemma global_ramsey_dichotomy_ineq {n r m : ℕ} (hr : 3 ≤ r) (hm_min : 2 * r + 2 ≤ m)
    (hm_ramsey : IsHypergraphRamsey₂ (r + 1) (Fin m) (max (r + 1) (2 * r - 3)) (2 * r + 1))
    (hm_n : m ≤ n) {H : UniformHypergraph r (Fin n)} (hH : IsTuranSystem H (r + 1)) :
    n.choose (r + 1) ≤
      2 * #(((univ : Finset (Fin n)).powersetCard (r + 1)).filter (subedgeCount H · = r + 1)) +
        m.choose (r + 1) *
          #(((univ : Finset (Fin n)).powersetCard (r + 1)).filter
            (fun K ↦ 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r)) := by
  let Kset := (univ : Finset (Fin n)).powersetCard (r + 1)
  let Sfull := Kset.filter (subedgeCount H · = r + 1)
  let Sint := Kset.filter fun K ↦ 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r
  have hm_half : m.choose (r + 1) ≤ 2 * (m - 1).choose (r + 1) := by
    have hbin : m * (m - 1).choose (r + 1) = (m - r - 1) * m.choose (r + 1) := by
      have hfac_m : m.factorial = m * (m - 1).factorial := by
        calc m.factorial = (m - 1 + 1).factorial := by congr 1; omega
          _ = (m - 1 + 1) * (m - 1).factorial := Nat.factorial_succ _
          _ = m * (m - 1).factorial := by rw [show m - 1 + 1 = m by omega]
      have hfac_mr : (m - (r + 1)).factorial = (m - r - 1) * (m - r - 2).factorial := by
        calc (m - (r + 1)).factorial
            = (m - r - 2 + 1).factorial := by congr 1; omega
          _ = (m - r - 2 + 1) * (m - r - 2).factorial := Nat.factorial_succ _
          _ = (m - r - 1) * (m - r - 2).factorial := by
                rw [show m - r - 2 + 1 = m - r - 1 by omega]
      refine Nat.eq_of_mul_eq_mul_right (show 0 < (r + 1).factorial * (m - r - 2).factorial by
        positivity) ?_
      calc m * (m - 1).choose (r + 1) * ((r + 1).factorial * (m - r - 2).factorial)
          = m * ((m - 1).choose (r + 1) * (r + 1).factorial * (m - 1 - (r + 1)).factorial) := by
              rw [show m - 1 - (r + 1) = m - r - 2 by omega]; ring
        _ = m * (m - 1).factorial := by
              rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
        _ = m.factorial := hfac_m.symm
        _ = m.choose (r + 1) * (r + 1).factorial * (m - (r + 1)).factorial :=
              (Nat.choose_mul_factorial_mul_factorial (by omega)).symm
        _ = m.choose (r + 1) * (r + 1).factorial * ((m - r - 1) * (m - r - 2).factorial) := by
              rw [hfac_mr]
        _ = (m - r - 1) * m.choose (r + 1) * ((r + 1).factorial * (m - r - 2).factorial) := by
              ring
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < m)
    calc m * m.choose (r + 1)
        ≤ 2 * (m - r - 1) * m.choose (r + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((m - r - 1) * m.choose (r + 1)) := by ring
      _ = 2 * (m * (m - 1).choose (r + 1)) := by rw [hbin]
      _ = m * (2 * (m - 1).choose (r + 1)) := by ring
  have hper_L : ∀ L ∈ (univ : Finset (Fin n)).powersetCard m,
      m.choose (r + 1) ≤
        2 * #(Sfull.filter (· ⊆ L)) + m.choose (r + 1) * #(Sint.filter (· ⊆ L)) := by
    intro L hL
    have hLcard : #L = m := (mem_powersetCard.mp hL).2
    by_cases hex : ∃ K ∈ L.powersetCard (r + 1), 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r
    · rcases hex with ⟨K, hKL, hKint⟩
      have hKmem : K ∈ Sint.filter (· ⊆ L) := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hKL).2⟩,
          hKint⟩, (mem_powersetCard.mp hKL).1⟩
      have h1 : 1 ≤ #(Sint.filter (· ⊆ L)) := card_pos.mpr ⟨K, hKmem⟩
      calc m.choose (r + 1)
          ≤ m.choose (r + 1) * #(Sint.filter (· ⊆ L)) := Nat.le_mul_of_pos_right _ h1
        _ ≤ 2 * #(Sfull.filter (· ⊆ L)) + m.choose (r + 1) * #(Sint.filter (· ⊆ L)) :=
            Nat.le_add_left _ _
    · push Not at hex
      have hno : ∀ K ∈ L.powersetCard (r + 1),
          subedgeCount H K = 1 ∨ subedgeCount H K = r + 1 := by
        intro K hK
        have hpos := subedgeCount_pos hH (mem_powersetCard.mp hK).2
        have hle := subedgeCount_le H (mem_powersetCard.mp hK).2
        by_contra! hnot
        have hgt := hex K hK (by omega)
        omega
      have hdich := dichotomy_of_no_intermediate hr hm_min hm_ramsey hLcard hno
      have hfilt_eq : Sfull.filter (· ⊆ L) =
          (L.powersetCard (r + 1)).filter (subedgeCount H · = r + 1) := by
        ext K; simp only [Sfull, Kset, mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨⟨_, hKc⟩, hKs⟩, hKL⟩ ↦ ⟨⟨hKL, hKc⟩, hKs⟩,
          fun ⟨⟨hKL, hKc⟩, hKs⟩ ↦ ⟨⟨⟨subset_univ _, hKc⟩, hKs⟩, hKL⟩⟩
      rw [hfilt_eq]
      exact (hm_half.trans (Nat.mul_le_mul_left 2 hdich)).trans (Nat.le_add_right _ _)
  have hsum_L :
      n.choose m * m.choose (r + 1) ≤
        2 * ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, #(Sfull.filter (· ⊆ L)) +
          m.choose (r + 1) *
            ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, #(Sint.filter (· ⊆ L)) := by
    calc n.choose m * m.choose (r + 1)
        = ∑ _L ∈ (univ : Finset (Fin n)).powersetCard m, m.choose (r + 1) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ L ∈ (univ : Finset (Fin n)).powersetCard m,
            (2 * #(Sfull.filter (· ⊆ L)) + m.choose (r + 1) * #(Sint.filter (· ⊆ L))) :=
          sum_le_sum hper_L
      _ = 2 * ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, #(Sfull.filter (· ⊆ L)) +
            m.choose (r + 1) *
              ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, #(Sint.filter (· ⊆ L)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hswap_gen : ∀ S : Finset (Finset (Fin n)), (∀ K ∈ S, #K = r + 1) →
      ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, #(S.filter (· ⊆ L)) =
        (n - (r + 1)).choose (m - (r + 1)) * #S := by
    intro S hSunif
    calc ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, #(S.filter (· ⊆ L))
        = ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, ∑ K ∈ S, if K ⊆ L then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ K ∈ S, ∑ L ∈ (univ : Finset (Fin n)).powersetCard m, if K ⊆ L then 1 else 0 :=
          sum_comm
      _ = ∑ _K ∈ S, (n - (r + 1)).choose (m - (r + 1)) := by
          refine sum_congr rfl fun K hK ↦ ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hKcard : #K = r + 1 := hSunif K hK
          have hbij : #(((univ : Finset (Fin n)) \ K).powersetCard (m - (r + 1))) =
              #(((univ : Finset (Fin n)).powersetCard m).filter (K ⊆ ·)) := by
            refine card_bij (fun B _ ↦ B ∪ K) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
              (fun L hL ↦ ?_)
            · rcases mem_powersetCard.mp hB with ⟨hBsdiff, hBcard⟩
              have hdisj : Disjoint B K := disjoint_left.mpr fun x hxB hxK ↦
                (Finset.mem_sdiff.mp (hBsdiff hxB)).2 hxK
              refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
              rw [card_union_of_disjoint hdisj, hBcard, hKcard]; omega
            · rcases mem_powersetCard.mp hB₁ with ⟨hB₁sdiff, _⟩
              rcases mem_powersetCard.mp hB₂ with ⟨hB₂sdiff, _⟩
              have hd₁ : Disjoint B₁ K := disjoint_left.mpr fun x hxB hxK ↦
                (Finset.mem_sdiff.mp (hB₁sdiff hxB)).2 hxK
              have hd₂ : Disjoint B₂ K := disjoint_left.mpr fun x hxB hxK ↦
                (Finset.mem_sdiff.mp (hB₂sdiff hxB)).2 hxK
              have heq' : (B₁ ∪ K) \ K = (B₂ ∪ K) \ K := by rw [hEq]
              rwa [union_sdiff_cancel_right hd₁, union_sdiff_cancel_right hd₂] at heq'
            · rcases mem_filter.mp hL with ⟨hLcard, hKL⟩
              rcases mem_powersetCard.mp hLcard with ⟨_, hLsize⟩
              refine ⟨L \ K, mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ L) subset_rfl,
                by rw [card_sdiff_of_subset hKL, hLsize, hKcard]⟩, sdiff_union_of_subset hKL⟩
          rw [← hbij, card_powersetCard, card_sdiff_of_subset (subset_univ K), card_univ,
            Fintype.card_fin, hKcard]
      _ = (n - (r + 1)).choose (m - (r + 1)) * #S := by rw [sum_const, smul_eq_mul, mul_comm]
  have hbin_double : n.choose m * m.choose (r + 1) =
      n.choose (r + 1) * (n - (r + 1)).choose (m - (r + 1)) := by
    refine Nat.eq_of_mul_eq_mul_right
      (show 0 < (r + 1).factorial * (m - (r + 1)).factorial * (n - m).factorial by positivity) ?_
    have hm_sub : m - (r + 1) ≤ n - (r + 1) := by omega
    have hsub_eq : n - (r + 1) - (m - (r + 1)) = n - m := by omega
    calc n.choose m * m.choose (r + 1) *
          ((r + 1).factorial * (m - (r + 1)).factorial * (n - m).factorial)
        = n.choose m * (m.choose (r + 1) * (r + 1).factorial * (m - (r + 1)).factorial) *
            (n - m).factorial := by ring
      _ = n.choose m * m.factorial * (n - m).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hm_n
      _ = n.choose (r + 1) * (r + 1).factorial * (n - (r + 1)).factorial :=
            (Nat.choose_mul_factorial_mul_factorial (by omega)).symm
      _ = n.choose (r + 1) * (r + 1).factorial *
            ((n - (r + 1)).choose (m - (r + 1)) * (m - (r + 1)).factorial *
              (n - (r + 1) - (m - (r + 1))).factorial) := by
            rw [Nat.choose_mul_factorial_mul_factorial hm_sub]
      _ = n.choose (r + 1) * (n - (r + 1)).choose (m - (r + 1)) *
            ((r + 1).factorial * (m - (r + 1)).factorial * (n - m).factorial) := by
            rw [hsub_eq]; ring
  rw [hswap_gen Sfull (fun K hK ↦ (mem_powersetCard.mp (mem_filter.mp hK).1).2),
    hswap_gen Sint (fun K hK ↦ (mem_powersetCard.mp (mem_filter.mp hK).1).2), hbin_double]
    at hsum_L
  have hpos : 0 < (n - (r + 1)).choose (m - (r + 1)) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (n - (r + 1)).choose (m - (r + 1)) * n.choose (r + 1)
      = n.choose (r + 1) * (n - (r + 1)).choose (m - (r + 1)) := by ring
    _ ≤ 2 * ((n - (r + 1)).choose (m - (r + 1)) * #Sfull) +
          m.choose (r + 1) * ((n - (r + 1)).choose (m - (r + 1)) * #Sint) := hsum_L
    _ = (n - (r + 1)).choose (m - (r + 1)) * (2 * #Sfull + m.choose (r + 1) * #Sint) := by ring

private lemma defect_finite_ineq {n r m : ℕ} (hr : 3 ≤ r) (hm_min : 2 * r + 2 ≤ m)
    (hm_ramsey : IsHypergraphRamsey₂ (r + 1) (Fin m) (max (r + 1) (2 * r - 3)) (2 * r + 1))
    (hm_n : m ≤ n) {H : UniformHypergraph r (Fin n)} (hH : IsTuranSystem H (r + 1)) :
    (1 : ℝ) ≤
      (2 / (r : ℝ)) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) +
        ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
          (((r : ℝ) + 1) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) -
            (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
            (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ))) := by
  let Kset := (univ : Finset (Fin n)).powersetCard (r + 1)
  let Sfull := Kset.filter (subedgeCount H · = r + 1)
  let Sint := Kset.filter fun K ↦ 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r
  have hw_sum := subedgeCount_sub_one_sum hH
  have hfull_bound : r * #Sfull ≤ ∑ K ∈ Kset, (subedgeCount H K - 1) := by
    calc r * #Sfull
        = ∑ _K ∈ Sfull, r := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ K ∈ Sfull, (subedgeCount H K - 1) :=
          sum_congr rfl fun K hK ↦ by rw [(mem_filter.mp hK).2]; simp
      _ ≤ ∑ K ∈ Kset, (subedgeCount H K - 1) := sum_le_sum_of_subset (filter_subset _ Kset)
  have hint_bound : (r - 1) * #Sint + ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) ≤
      (r + 1) * ∑ K ∈ Kset, (subedgeCount H K - 1) := by
    have hpt : ∀ K ∈ Kset,
        (if 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r then r - 1 else 0) +
          subedgeCount H K * (subedgeCount H K - 1) ≤ (r + 1) * (subedgeCount H K - 1) := by
      intro K hK
      have hw1 := subedgeCount_pos hH (mem_powersetCard.mp hK).2
      have hwr := subedgeCount_le H (mem_powersetCard.mp hK).2
      split_ifs with hint
      · have h1 : (r : ℤ) - 1 ≤
            ((subedgeCount H K : ℤ) - 1) * ((r : ℤ) + 1 - (subedgeCount H K : ℤ)) := by
          have ha : (1 : ℤ) ≤ (subedgeCount H K : ℤ) - 1 := by omega
          have hb : (1 : ℤ) ≤ (r : ℤ) + 1 - (subedgeCount H K : ℤ) := by omega
          nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
        have hle : ((r - 1 + subedgeCount H K * (subedgeCount H K - 1) : ℕ) : ℤ) ≤
            (((r + 1) * (subedgeCount H K - 1) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw1]
          push_cast; linarith
        exact_mod_cast hle
      · rw [zero_add]
        exact Nat.mul_le_mul_right _ hwr
    have hSint_eq : (r - 1) * #Sint =
        ∑ K ∈ Kset, if 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r then r - 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    calc (r - 1) * #Sint + ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1)
        = ∑ K ∈ Kset, ((if 2 ≤ subedgeCount H K ∧ subedgeCount H K ≤ r then r - 1 else 0) +
            subedgeCount H K * (subedgeCount H K - 1)) := by rw [hSint_eq, sum_add_distrib]
      _ ≤ ∑ K ∈ Kset, (r + 1) * (subedgeCount H K - 1) := sum_le_sum hpt
      _ = (r + 1) * ∑ K ∈ Kset, (subedgeCount H K - 1) := (mul_sum _ _ _).symm
  have hcs := cs_subedgeCount_ineq (by omega : 1 ≤ r) H
  simp only [Fintype.card_fin] at hcs
  have hch_r_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch_r1_pos : (0 : ℝ) < (n.choose (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch_pred_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show r + 2 ≤ n by omega)
    linarith
  have hnr1_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hch_succ : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
      ((n : ℝ) - (r : ℝ)) * (n.choose r : ℝ) := by
    have h : ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) =
        ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) := by exact_mod_cast mul_choose_succ_eq' (by omega)
    rw [Nat.cast_sub (by omega)] at h; push_cast at h; linarith
  have hch_pred : (n.choose (r - 1) : ℝ) * ((n : ℝ) - (r : ℝ) + 1) =
      (r : ℝ) * (n.choose r : ℝ) := by
    have h : ((n - r + 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) =
        (r : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast sub_add_one_mul_choose_pred_eq' (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at h; linarith
  let Sw1 : ℝ := ((∑ K ∈ Kset, (subedgeCount H K - 1) : ℕ) : ℝ)
  let S2fall : ℝ := ((∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) : ℕ) : ℝ)
  have hw_div : Sw1 / (n.choose (r + 1) : ℝ) =
      ((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1 := by
    have hw_r : Sw1 + (n.choose (r + 1) : ℝ) = ((n - r : ℕ) : ℝ) * (#H.edges : ℝ) := by
      dsimp only [Sw1, Kset]
      exact_mod_cast hw_sum
    rw [Nat.cast_sub (by omega)] at hw_r
    have hr1_eq : (n.choose (r + 1) : ℝ) =
        ((n : ℝ) - (r : ℝ)) * (n.choose r : ℝ) / ((r : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) hch_succ
    have hsub : Sw1 = ((n : ℝ) - (r : ℝ)) * (#H.edges : ℝ) - (n.choose (r + 1) : ℝ) := by linarith
    rw [hsub, hr1_eq]; field_simp [hch_r_pos.ne', hnr_pos.ne']
  have hS_lower :
      (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 -
        (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) * ((#H.edges : ℝ) / (n.choose r : ℝ)) ≤
      S2fall / (n.choose (r + 1) : ℝ) := by
    have hcs_r : ((r : ℝ) * (#H.edges : ℝ)) ^ 2 ≤
        (n.choose (r - 1) : ℝ) * (S2fall + (r : ℝ) * (#H.edges : ℝ)) := by
      have hz : (((r * #H.edges) ^ 2 : ℕ) : ℝ) ≤
          ((n.choose (r - 1) * (∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) +
            r * #H.edges) : ℕ) : ℝ) := by exact_mod_cast hcs
      push_cast at hz; simpa [S2fall] using hz
    have hdiv_cs :
        ((r : ℝ) * (#H.edges : ℝ)) ^ 2 / (n.choose (r - 1) : ℝ) - (r : ℝ) * (#H.edges : ℝ) ≤
          S2fall := by
      have h0 : ((r : ℝ) * (#H.edges : ℝ)) ^ 2 ≤
          (S2fall + (r : ℝ) * (#H.edges : ℝ)) * (n.choose (r - 1) : ℝ) := by linarith [hcs_r]
      have h1 := (div_le_iff₀ hch_pred_pos).mpr h0
      linarith
    have hdiv_cs' := div_le_div_of_nonneg_right hdiv_cs hch_r1_pos.le
    have hpred_eq : (n.choose (r - 1) : ℝ) =
        (r : ℝ) * (n.choose r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) :=
      eq_div_of_mul_eq hnr1_pos.ne' hch_pred
    have hr1_eq : (n.choose (r + 1) : ℝ) =
        ((n : ℝ) - (r : ℝ)) * (n.choose r : ℝ) / ((r : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) hch_succ
    have hid :
        (((r : ℝ) * (#H.edges : ℝ)) ^ 2 / (n.choose (r - 1) : ℝ) - (r : ℝ) * (#H.edges : ℝ)) /
            (n.choose (r + 1) : ℝ) =
          (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 -
            (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ)) := by
      rw [hpred_eq, hr1_eq]
      field_simp [hch_r_pos.ne', hnr_pos.ne', hnr1_pos.ne', hr_pos.ne']
    linarith [hid, hdiv_cs']
  have hpfull_le : (#Sfull : ℝ) / (n.choose (r + 1) : ℝ) ≤
      (1 / (r : ℝ)) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) := by
    have h1 : (r : ℝ) * (#Sfull : ℝ) ≤ Sw1 := by
      dsimp only [Sw1, Kset]
      exact_mod_cast hfull_bound
    have h2 := div_le_div_of_nonneg_right h1 hch_r1_pos.le
    rw [← hw_div]
    calc (#Sfull : ℝ) / (n.choose (r + 1) : ℝ)
        = ((r : ℝ) * (#Sfull : ℝ) / (n.choose (r + 1) : ℝ)) / (r : ℝ) := by
          field_simp [hr_pos.ne']
      _ ≤ (Sw1 / (n.choose (r + 1) : ℝ)) / (r : ℝ) := div_le_div_of_nonneg_right h2 hr_pos.le
      _ = (1 / (r : ℝ)) * (Sw1 / (n.choose (r + 1) : ℝ)) := by ring
  have hpint_le : (#Sint : ℝ) / (n.choose (r + 1) : ℝ) ≤
      (1 / ((r : ℝ) - 1)) *
        (((r : ℝ) + 1) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) -
          (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
          (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ))) := by
    have h1 : ((r : ℝ) - 1) * (#Sint : ℝ) + S2fall ≤ ((r : ℝ) + 1) * Sw1 := by
      have hz :
          (((r - 1) * #Sint + ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) : ℕ) : ℝ) ≤
          (((r + 1) * ∑ K ∈ Kset, (subedgeCount H K - 1) : ℕ) : ℝ) := by
        exact_mod_cast hint_bound
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hz
      push_cast at hz; simpa [S2fall, Sw1] using hz
    have h2 := div_le_div_of_nonneg_right h1 hch_r1_pos.le
    have h3 : ((r : ℝ) - 1) * ((#Sint : ℝ) / (n.choose (r + 1) : ℝ)) +
          S2fall / (n.choose (r + 1) : ℝ) ≤
        ((r : ℝ) + 1) * (Sw1 / (n.choose (r + 1) : ℝ)) := by
      have hid1 : (((r : ℝ) - 1) * (#Sint : ℝ) + S2fall) / (n.choose (r + 1) : ℝ) =
          ((r : ℝ) - 1) * ((#Sint : ℝ) / (n.choose (r + 1) : ℝ)) +
            S2fall / (n.choose (r + 1) : ℝ) := by ring
      have hid2 : (((r : ℝ) + 1) * Sw1) / (n.choose (r + 1) : ℝ) =
          ((r : ℝ) + 1) * (Sw1 / (n.choose (r + 1) : ℝ)) := by ring
      linarith [h2, hid1, hid2]
    rw [hw_div] at h3
    have h4 : ((r : ℝ) - 1) * ((#Sint : ℝ) / (n.choose (r + 1) : ℝ)) ≤
        ((r : ℝ) + 1) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) -
          (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
          (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ)) := by linarith
    have h5 := div_le_div_of_nonneg_right h4 hr_sub_pos.le
    rw [mul_div_cancel_left₀ _ hr_sub_pos.ne'] at h5
    exact h5.trans_eq (by ring)
  have hglob : (1 : ℝ) ≤ 2 * ((#Sfull : ℝ) / (n.choose (r + 1) : ℝ)) +
      (m.choose (r + 1) : ℝ) * ((#Sint : ℝ) / (n.choose (r + 1) : ℝ)) := by
    have hg :
        (n.choose (r + 1) : ℝ) ≤ 2 * (#Sfull : ℝ) + (m.choose (r + 1) : ℝ) * (#Sint : ℝ) := by
      exact_mod_cast global_ramsey_dichotomy_ineq hr hm_min hm_ramsey hm_n hH
    have hg' := div_le_div_of_nonneg_right hg hch_r1_pos.le
    rw [div_self hch_r1_pos.ne'] at hg'
    linarith [show (2 * (#Sfull : ℝ) + (m.choose (r + 1) : ℝ) * (#Sint : ℝ)) /
        (n.choose (r + 1) : ℝ) =
      2 * ((#Sfull : ℝ) / (n.choose (r + 1) : ℝ)) +
        (m.choose (r + 1) : ℝ) * ((#Sint : ℝ) / (n.choose (r + 1) : ℝ)) by ring]
  have hm_ch_nonneg : (0 : ℝ) ≤ (m.choose (r + 1) : ℝ) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hpint_le hm_ch_nonneg
  have hm1_rhs :
      (m.choose (r + 1) : ℝ) * ((1 / ((r : ℝ) - 1)) *
        (((r : ℝ) + 1) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) -
          (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
          (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ)))) =
      ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
        (((r : ℝ) + 1) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) -
          (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
          (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
            ((#H.edges : ℝ) / (n.choose r : ℝ))) := by ring
  have hcomb :
      (m.choose (r + 1) : ℝ) * ((#Sint : ℝ) / (n.choose (r + 1) : ℝ)) ≤
        ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
          (((r : ℝ) + 1) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) -
            (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
            (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ))) :=
    hm1.trans_eq hm1_rhs
  have hpfull_2 :
      2 * ((#Sfull : ℝ) / (n.choose (r + 1) : ℝ)) ≤
        (2 / (r : ℝ)) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) := by
    have h2 := mul_le_mul_of_nonneg_left hpfull_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2eq : 2 * ((1 / (r : ℝ)) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1)) =
        (2 / (r : ℝ)) * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) := by ring
    exact h2.trans_eq h2eq
  exact hglob.trans (add_le_add hpfull_2 hcomb)

/-- **Strict lower bound for all `r ≥ 3`**: `1 / r < turanSystemDensity (r + 1) r`. -/
theorem inv_lt_turanSystemDensity_succ {r : ℕ} (hr : 3 ≤ r) :
    (1 : ℝ) / (r : ℝ) < turanSystemDensity (r + 1) r := by
  obtain ⟨m₀, hm₀⟩ :=
    Finset.exists_isHypergraphRamsey₂ (r + 1) (max (r + 1) (2 * r - 3)) (2 * r + 1)
  let m := max (2 * r + 2) m₀
  have hm_min : 2 * r + 2 ≤ m := le_max_left _ _
  have hm_ramsey : IsHypergraphRamsey₂ (r + 1) (Fin m) (max (r + 1) (2 * r - 3)) (2 * r + 1) := by
    have hemb : Fin m₀ ↪ Fin m := Fin.castLEEmb (le_max_right _ _)
    exact hm₀.of_embedding hemb
  let t : ℕ → ℝ := fun n ↦ (turanSystemNumber (r + 1) r n : ℝ) / (n.choose r : ℝ)
  have ht : Tendsto t atTop (nhds (turanSystemDensity (r + 1) r)) :=
    tendsto_turanSystemNumber_div_choose (r + 1) r
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ)))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((r : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (r : ℝ) - 1).div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (r : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (r : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    have hquot :
        Tendsto (fun n : ℕ ↦ ((1 : ℝ) - ((r : ℝ) - 1) / (n : ℝ)) /
            ((1 : ℝ) - (r : ℝ) / (n : ℝ)))
          atTop (nhds 1) := by
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    have hnr0 : (n : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ n)
      linarith
    have hnum' : (1 : ℝ) - ((r : ℝ) - 1) / (n : ℝ) = ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn0]
      ring
    have hden' : (1 : ℝ) - (r : ℝ) / (n : ℝ) = ((n : ℝ) - (r : ℝ)) / (n : ℝ) := by
      field_simp [hn0]
    rw [hnum', hden']
    field_simp [hn0, hnr0]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - (r : ℝ))) atTop (nhds 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) - (r : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  let T := turanSystemDensity (r + 1) r
  have hRHS_lim :
      Tendsto (fun n : ℕ ↦
          (2 / (r : ℝ)) * (((r : ℝ) + 1) * (t n) - 1) +
            ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
              (((r : ℝ) + 1) * (((r : ℝ) + 1) * (t n) - 1) -
                (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
                  (t n) ^ 2 +
                (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) * (t n)))
        atTop
        (nhds ((2 / (r : ℝ)) * (((r : ℝ) + 1) * T - 1) +
          ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
            (((r : ℝ) + 1) * (((r : ℝ) + 1) * T - 1) -
              (r : ℝ) * ((r : ℝ) + 1) * T ^ 2))) := by
    have hA : Tendsto (fun n : ℕ ↦ (2 / (r : ℝ)) * (((r : ℝ) + 1) * (t n) - 1))
        atTop (nhds ((2 / (r : ℝ)) * (((r : ℝ) + 1) * T - 1))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht).sub tendsto_const_nhds)
    have hB1 : Tendsto (fun n : ℕ ↦
          ((r : ℝ) + 1) * (((r : ℝ) + 1) * (t n) - 1) -
            (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
              (t n) ^ 2)
        atTop
        (nhds (((r : ℝ) + 1) * (((r : ℝ) + 1) * T - 1) - (r : ℝ) * ((r : ℝ) + 1) * T ^ 2)) := by
      simpa using (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul ht).sub tendsto_const_nhds)).sub
        ((tendsto_const_nhds.mul hratio).mul (ht.pow 2))
    have hB2 : Tendsto (fun n : ℕ ↦
          (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) * (t n)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hinv).mul ht
    have hB :
        Tendsto (fun n : ℕ ↦
            ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
              (((r : ℝ) + 1) * (((r : ℝ) + 1) * (t n) - 1) -
                (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
                  (t n) ^ 2 +
                (r : ℝ) * ((r : ℝ) + 1) * (1 / ((n : ℝ) - (r : ℝ))) * (t n)))
          atTop
          (nhds (((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
            (((r : ℝ) + 1) * (((r : ℝ) + 1) * T - 1) - (r : ℝ) * ((r : ℝ) + 1) * T ^ 2))) :=
      tendsto_const_nhds.mul (by simpa using hB1.add hB2)
    exact hA.add hB
  have hlim_ineq :
      (1 : ℝ) ≤ (2 / (r : ℝ)) * (((r : ℝ) + 1) * T - 1) +
        ((m.choose (r + 1) : ℝ) / ((r : ℝ) - 1)) *
          (((r : ℝ) + 1) * (((r : ℝ) + 1) * T - 1) - (r : ℝ) * ((r : ℝ) + 1) * T ^ 2) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_lim ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber
      (k := r + 1) (r := r) (n := n) (Or.inl (by omega)) with ⟨H, hHT, hHcard⟩
    have hineq := defect_finite_ineq hr hm_min hm_ramsey hn hHT
    simpa [t, hHcard] using hineq
  have hge := inv_le_turanSystemDensity_succ (by omega : 1 ≤ r)
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso
    have hT_eq : T = 1 / (r : ℝ) := heq.symm
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hzero : ((r : ℝ) + 1) * (((r : ℝ) + 1) * T - 1) - (r : ℝ) * ((r : ℝ) + 1) * T ^ 2 = 0 := by
      rw [hT_eq]; field_simp [hr0]; ring
    have hfirst : (2 / (r : ℝ)) * (((r : ℝ) + 1) * T - 1) = 2 / (r : ℝ) ^ 2 := by
      rw [hT_eq]; field_simp [hr0]; ring
    rw [hzero, mul_zero, add_zero, hfirst] at hlim_ineq
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsq : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hlt1 : 2 / (r : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith

/-- **Concrete `r = 3` strict bound**: `1 / 3 < turanSystemDensity 4 3`. -/
theorem one_third_lt_turanSystemDensity_four_three : (1 : ℝ) / 3 < turanSystemDensity 4 3 :=
  inv_lt_turanSystemDensity_succ (r := 3) (by omega)

private lemma turanSystemDensity_two_one : turanSystemDensity 2 1 = 1 := by
  refine le_antisymm (turanSystemDensity_le_one 2 1) ?_
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp [hn0]
    ring
  refine le_of_tendsto_of_tendsto hlim (tendsto_turanSystemNumber_div_choose 2 1) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [turanSystemNumber_one_right (by omega) hn, Nat.choose_one_right]

/-- **Sharpness of `3 ≤ r` in `inv_lt_turanSystemDensity_succ`**: for `r = 1` and `r = 2`,
`1 / r < turanSystemDensity (r + 1) r` fails since `t(2, 1) = 1` and `t(3, 2) = 1 / 2`. -/
theorem not_inv_lt_turanSystemDensity_one_two :
    ¬ ((1 : ℝ) / (1 : ℕ) < turanSystemDensity (1 + 1) 1) ∧
      ¬ ((1 : ℝ) / (2 : ℕ) < turanSystemDensity (2 + 1) 2) := by
  refine ⟨?_, ?_⟩
  · rw [show (1 + 1 : ℕ) = 2 by rfl, turanSystemDensity_two_one]; norm_num
  · rw [show (2 + 1 : ℕ) = 3 by rfl, turanSystemDensity_two_three]; norm_num

end StrictLower

end TauCeti.UniformHypergraph
