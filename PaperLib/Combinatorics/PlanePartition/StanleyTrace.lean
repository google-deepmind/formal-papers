module

public import PaperLib.Combinatorics.PlanePartition.Trace
public import TauCeti.Combinatorics.Young.KnuthCorrespondence

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.PNat.Defs
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Bender--Knuth Correspondence and Stanley's Plane Partition Trace Generating Identity

This module constructs the Bender--Knuth bijection between plane partitions and finitely supported
bipartite multiplicity arrays via horizontal level slicing, Frobenius coordinates, and the
dual-order Robinson--Schensted--Knuth correspondence, and proves Stanley's bivariate plane-partition
trace generating function identity:

1. **Slice--Frobenius tableau bijection (`PlanePartition.sliceFrobeniusEquiv`)**: bijects plane
   partitions with pairs `(P, Q)` of reverse column-strict tableaux of common shape (`IsTableauRows`
   over `(ℕ+)ᵒᵈ` and `ℕᵒᵈ`), recording $q_r(\mu^{(k)}(\pi)) = a_r(\mu^{(k)}(\pi)) + 1$ in $P$ and
   $p_r(\mu^{(k)}(\pi)) = b_r(\mu^{(k)}(\pi))$ in $Q$.
2. **Dual-order RSK and Bender--Knuth bijections (`PlanePartition.dualRSKEquiv`,
   `PlanePartition.benderKnuthEquiv`)**: bijects finitely supported arrays
   $M : (\mathbb{N}_+ \times \mathbb{N}) \to_0 \mathbb{N}$ with reverse column-strict tableau pairs
   preserving marginal multiplicities, transporting `π.trace` to $\sum_{u, v} M_\pi(u, v)$ and
   `π.volume` to $\sum_{u, v} M_\pi(u, v)(u + v)$.
3. **Stanley's bivariate trace series (`PlanePartition.traceGeneratingSeries`,
   `PlanePartition.stanleyFactor`)**: proves the finite-cutoff coefficient identity
   $[x^i][a^j] \prod_{m < N} (1 - a x^{m + 1})^{-(m + 1)} = c_{i, j}$ for $i \le N$, formal
   infinite-product convergence in `PowerSeries.WithPiTopology`, and $a = 1$ specialization
   recovering `PlanePartition.generatingSeries`.

## Main declarations

- `PlanePartition.sliceFrobeniusEquiv`, `PlanePartition.lt_length_getD_fst_sliceFrobeniusEquiv`,
  `PlanePartition.lt_length_getD_snd_sliceFrobeniusEquiv`,
  `PlanePartition.getElem_getD_fst_sliceFrobeniusEquiv`,
  `PlanePartition.getElem_getD_snd_sliceFrobeniusEquiv`, `PlanePartition.dualRSKEquiv`,
  `PlanePartition.count_fst_dualRSKEquiv`, `PlanePartition.count_snd_dualRSKEquiv`.
- `PlanePartition.benderKnuthEquiv`, `PlanePartition.benderKnuthEquiv_bot`,
  `PlanePartition.trace_eq_sum_benderKnuthEquiv`, `PlanePartition.volume_eq_sum_benderKnuthEquiv`.
- `PlanePartition.traceGeneratingSeries`, `PlanePartition.coeff_coeff_traceGeneratingSeries`,
  `PlanePartition.constantCoeff_traceGeneratingSeries`, `PlanePartition.stanleyFactor`,
  `PlanePartition.coeff_coeff_traceGeneratingSeries_eq_prod`,
  `PlanePartition.hasProd_stanleyFactor`, `PlanePartition.tprod_stanleyFactor`,
  `PlanePartition.sum_range_coeff_coeff_traceGeneratingSeries`,
  `PlanePartition.hasSum_coeff_traceGeneratingSeries`,
  `PlanePartition.tsum_coeff_traceGeneratingSeries`.

## References

* Peter Lindqvist, *Two formulas for plane paritions*, arXiv:2105.08385 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

namespace PlanePartition

/-! ### Slice--Frobenius bijection onto reverse column-strict tableau pairs -/

private lemma nat_eq_of_forall_lt_iff {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b :=
  le_antisymm (not_lt.mp fun hab ↦ lt_irrefl _ ((h b).mp hab))
    (not_lt.mp fun hba ↦ lt_irrefl _ ((h a).mpr hba))

private lemma strictAnti_fin_of_succ {d : ℕ} {α : Type*} [Preorder α] {f : Fin d → α}
    (h : ∀ (i : ℕ) (hi : i + 1 < d), f ⟨i + 1, hi⟩ < f ⟨i, Nat.lt_of_succ_lt hi⟩) :
    StrictAnti f := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij; change i < j at hij
  induction j, Nat.succ_le_of_lt hij using Nat.le_induction with
  | base => exact h i hj
  | succ k hik ih => exact (h k hj).trans (ih (Nat.lt_of_succ_lt hj) hik)

private lemma getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ}
    (hk : k < l₁.length) : l₁[k]'hk = l₂[k]'(h ▸ hk) := by subst h; rfl

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma lt_card_filter_of_antitone {S : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hanti : ∀ ⦃a b : ℕ⦄, a ≤ b → P b → P a) (hsupp : ∀ m, P m → m ∈ S) {k : ℕ} :
    k < #{m ∈ S | P m} ↔ P k :=
  ⟨fun hlt ↦ by
    by_contra hnot
    have hsub : {m ∈ S | P m} ⊆ Finset.range k := fun m hm ↦ by
      rw [Finset.mem_range]; by_contra! hkm; exact hnot (hanti hkm (Finset.mem_filter.mp hm).2)
    exact not_le_of_gt hlt ((Finset.card_le_card hsub).trans_eq (Finset.card_range k)),
   fun hk ↦ by
    have hsub : Finset.range (k + 1) ⊆ {m ∈ S | P m} := fun m hm ↦ by
      have hmk := hanti (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hk
      exact Finset.mem_filter.mpr ⟨hsupp m hmk, hmk⟩
    exact Nat.lt_of_succ_le ((Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card hsub))⟩

private noncomputable def chainRowLen (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) (r : ℕ) : ℕ := #{k ∈ hfin.toFinset | r < (μ k).durfee}

private lemma lt_chainRowLen_iff {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ)
    {r k : ℕ} : k < chainRowLen μ (isAntitoneDiagramChain_iff.mp hμ).2 r ↔ r < (μ k).durfee := by
  obtain ⟨hanti, hfin⟩ := isAntitoneDiagramChain_iff.mp hμ
  exact lt_card_filter_of_antitone
    (fun _ _ hab hb ↦ hb.trans_le (YoungDiagram.durfee_mono (hanti hab)))
    (fun _ hm ↦ hfin.mem_toFinset.mpr (mt YoungDiagram.durfee_eq_zero_iff.mpr (by omega)))

private lemma antitone_chainRowLen {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ) :
    Antitone (chainRowLen μ (isAntitoneDiagramChain_iff.mp hμ).2) :=
  fun _ _ hr ↦ Finset.card_le_card fun _ hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hr.trans_lt (Finset.mem_filter.mp hk).2⟩

private lemma chainRowLen_eq_zero_of_durfee_le {μ : ℕ → YoungDiagram}
    (hμ : IsAntitoneDiagramChain μ) {r : ℕ} (hr : (μ 0).durfee ≤ r) :
    chainRowLen μ (isAntitoneDiagramChain_iff.mp hμ).2 r = 0 := by
  by_contra hne; exact not_lt_of_ge hr ((lt_chainRowLen_iff hμ).mp (Nat.pos_of_ne_zero hne))

private noncomputable def chainRows {α : Type*} (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) (f : ℕ → ℕ → α) : List (List α) :=
  (List.range (μ 0).durfee).map fun r ↦ (List.range (chainRowLen μ hfin r)).map (f r)

private lemma length_chainRows {α : Type*} (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) (f : ℕ → ℕ → α) :
    (chainRows μ hfin f).length = (μ 0).durfee := by simp [chainRows]

private lemma getD_chainRows {α : Type*} {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ)
    (f : ℕ → ℕ → α) (r : ℕ) :
    (chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r [] =
      (List.range (chainRowLen μ (isAntitoneDiagramChain_iff.mp hμ).2 r)).map (f r) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hr : r < (μ 0).durfee
  · have hlen : r < (chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).length := by
      rw [length_chainRows]; exact hr
    rw [List.getElem?_eq_getElem hlen, Option.getD_some]; simp [chainRows]
  · have hlen : (chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).length ≤ r := by
      rw [length_chainRows]; omega
    rw [List.getElem?_eq_none hlen, Option.getD_none,
      chainRowLen_eq_zero_of_durfee_le hμ (not_lt.mp hr)]; rfl

private lemma length_getD_chainRows {α : Type*} {μ : ℕ → YoungDiagram}
    (hμ : IsAntitoneDiagramChain μ) (f : ℕ → ℕ → α) (r : ℕ) :
    ((chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r []).length =
      chainRowLen μ (isAntitoneDiagramChain_iff.mp hμ).2 r := by
  rw [getD_chainRows hμ, List.length_map, List.length_range]

private lemma getElem_getD_chainRows {α : Type*} {μ : ℕ → YoungDiagram}
    (hμ : IsAntitoneDiagramChain μ) (f : ℕ → ℕ → α) {r k : ℕ}
    (hk : k < ((chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r []).length) :
    ((chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r [])[k]'hk = f r k := by
  rw [getElem_of_eq (getD_chainRows hμ f r) hk, List.getElem_map, List.getElem_range]

private lemma length_flatten_chainRows {α : Type*} (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) (f : ℕ → ℕ → α) :
    (chainRows μ hfin f).flatten.length =
      ∑ r ∈ Finset.range (μ 0).durfee, chainRowLen μ hfin r := by
  rw [chainRows, List.length_flatten, List.map_map]
  have hfn : (List.length ∘ fun r ↦ (List.range (chainRowLen μ hfin r)).map (f r)) =
      chainRowLen μ hfin := by ext r; simp
  rw [hfn, list_sum_map_range]

private lemma sum_map_flatten_chainRows {α : Type*} (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) (f : ℕ → ℕ → α) (w : α → ℕ) :
    ((chainRows μ hfin f).flatten.map w).sum =
      ∑ r ∈ Finset.range (μ 0).durfee, ∑ k ∈ Finset.range (chainRowLen μ hfin r), w (f r k) := by
  rw [chainRows, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
    list_sum_map_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [List.map_map, list_sum_map_range]; rfl

private lemma isTableauRows_chainRows {α : Type*} [Preorder α] {μ : ℕ → YoungDiagram}
    (hμ : IsAntitoneDiagramChain μ) (f : ℕ → ℕ → α)
    (hrow : ∀ r k₁ k₂, k₁ ≤ k₂ → r < (μ k₂).durfee → f r k₁ ≤ f r k₂)
    (hcol : ∀ r k, r + 1 < (μ k).durfee → f r k < f (r + 1) k) :
    (chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).IsTableauRows := by
  refine ⟨?_, ?_, List.isChain_iff_getElem.mpr fun r hr ↦ ?_⟩
  · simp only [chainRows, List.mem_map, List.mem_range, not_exists, not_and]
    intro r hr heq; have hlen := congrArg List.length heq
    rw [List.length_map, List.length_range, List.length_nil] at hlen
    exact ((lt_chainRowLen_iff hμ).mpr hr).ne' hlen
  · intro row hmem
    simp only [chainRows, List.mem_map, List.mem_range] at hmem; rcases hmem with ⟨r, _, rfl⟩
    rw [List.sortedLE_iff_getElem_le_getElem_of_le]; intro k₁ k₂ _ hk₂ hle
    simp only [List.length_map, List.length_range] at hk₂
    simp only [List.getElem_map, List.getElem_range]
    exact hrow r k₁ k₂ hle ((lt_chainRowLen_iff hμ).mp hk₂)
  · have h1 : ((chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r []).IsRowAbove
        ((chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD (r + 1) []) :=
      ⟨by rw [length_getD_chainRows hμ, length_getD_chainRows hμ]
          exact antitone_chainRowLen hμ (Nat.le_succ r),
       fun k hu hl ↦ by
         rw [getElem_getD_chainRows hμ f hu, getElem_getD_chainRows hμ f hl]
         rw [length_getD_chainRows hμ] at hl; exact hcol r k ((lt_chainRowLen_iff hμ).mp hl)⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at h1

private noncomputable def chainP (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) : List (List (ℕ+)ᵒᵈ) :=
  chainRows μ hfin fun r k ↦ OrderDual.toDual (Nat.succPNat ((μ k).frobeniusArm r))

private noncomputable def chainQ (μ : ℕ → YoungDiagram)
    (hfin : {k : ℕ | μ k ≠ ⊥}.Finite) : List (List ℕᵒᵈ) :=
  chainRows μ hfin fun r k ↦ OrderDual.toDual ((μ k).frobeniusLeg r)

private lemma getElem_getD_chainP {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ)
    {r k : ℕ} (hk : k < ((chainP μ (isAntitoneDiagramChain_iff.mp hμ).2).getD r []).length) :
    ((chainP μ (isAntitoneDiagramChain_iff.mp hμ).2).getD r [])[k]'hk =
      OrderDual.toDual (Nat.succPNat ((μ k).frobeniusArm r)) := getElem_getD_chainRows hμ _ hk

private lemma getElem_getD_chainQ {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ)
    {r k : ℕ} (hk : k < ((chainQ μ (isAntitoneDiagramChain_iff.mp hμ).2).getD r []).length) :
    ((chainQ μ (isAntitoneDiagramChain_iff.mp hμ).2).getD r [])[k]'hk =
      OrderDual.toDual ((μ k).frobeniusLeg r) := getElem_getD_chainRows hμ _ hk

private lemma isTableauRows_chainP {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ) :
    (chainP μ (isAntitoneDiagramChain_iff.mp hμ).2).IsTableauRows := by
  obtain ⟨hanti, _⟩ := isAntitoneDiagramChain_iff.mp hμ
  refine isTableauRows_chainRows hμ _ (fun r k₁ k₂ hle hk₂ ↦ ?_) (fun r k hk1 ↦ ?_)
  · rw [OrderDual.toDual_le_toDual, ← PNat.coe_le_coe, Nat.succPNat_coe, Nat.succPNat_coe]
    exact Nat.succ_le_succ ((YoungDiagram.le_iff_durfee_and_frobenius.mp (hanti hle)).2 r hk₂).1
  · rw [OrderDual.toDual_lt_toDual, ← PNat.coe_lt_coe, Nat.succPNat_coe, Nat.succPNat_coe]
    exact Nat.succ_lt_succ ((μ k).strictAntiOn_frobeniusArm
      (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hk1) (Nat.lt_succ_self r))

private lemma isTableauRows_chainQ {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ) :
    (chainQ μ (isAntitoneDiagramChain_iff.mp hμ).2).IsTableauRows := by
  obtain ⟨hanti, _⟩ := isAntitoneDiagramChain_iff.mp hμ
  refine isTableauRows_chainRows hμ _ (fun r k₁ k₂ hle hk₂ ↦ ?_) (fun r k hk1 ↦ ?_)
  · rw [OrderDual.toDual_le_toDual]
    exact ((YoungDiagram.le_iff_durfee_and_frobenius.mp (hanti hle)).2 r hk₂).2
  · rw [OrderDual.toDual_lt_toDual]
    exact (μ k).strictAntiOn_frobeniusLeg (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hk1)
      (Nat.lt_succ_self r)

private def tableauColLen {α : Type*} (rows : List (List α)) (k : ℕ) : ℕ :=
  #{r ∈ Finset.range rows.length | k < (rows.getD r []).length}

private lemma length_getD_pos_iff_lt_length {α : Type*} [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) {r : ℕ} : 0 < (rows.getD r []).length ↔ r < rows.length :=
  ⟨fun hpos ↦ by
    by_contra! hge
    rw [List.getD_eq_default _ _ hge, List.length_nil] at hpos; exact lt_irrefl 0 hpos,
   fun hr ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some,
      List.length_pos_iff]
    exact fun h0 ↦ hrows.nil_notMem (h0 ▸ List.getElem_mem hr)⟩

private lemma lt_tableauColLen_iff {α : Type*} [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) {k r : ℕ} :
    r < tableauColLen rows k ↔ k < (rows.getD r []).length :=
  lt_card_filter_of_antitone
    (fun _ _ hab hb ↦ hb.trans_le
      (antitone_nat_of_succ_le (f := fun i ↦ (rows.getD i []).length)
        hrows.length_getD_succ_le hab))
    (fun _ hm ↦ Finset.mem_range.mpr ((length_getD_pos_iff_lt_length hrows).mp (by omega)))

private lemma antitone_tableauColLen {α : Type*} (rows : List (List α)) :
    Antitone (tableauColLen rows) := fun _ _ hk ↦ Finset.card_le_card fun _ hr ↦
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hk.trans_lt (Finset.mem_filter.mp hr).2⟩

private lemma tableauColLen_eq_zero_of_le {α : Type*} [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) {k : ℕ} (hk : (rows.getD 0 []).length ≤ k) :
    tableauColLen rows k = 0 := by
  by_contra hne; exact not_lt_of_ge hk ((lt_tableauColLen_iff hrows).mp (Nat.pos_of_ne_zero hne))

private noncomputable def tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)} {Q : List (List ℕᵒᵈ)}
    (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) (k : ℕ) : YoungDiagram :=
  YoungDiagram.frobeniusEquiv.symm
    { d := tableauColLen P k
      arm := fun r ↦
        PNat.natPred (OrderDual.ofDual ((P.getD r.val [])[k]'((lt_tableauColLen_iff hP).mp r.isLt)))
      leg := fun r ↦ OrderDual.ofDual ((Q.getD r.val [])[k]'(by
        rw [← hshape]; exact (lt_tableauColLen_iff hP).mp r.isLt))
      strictAnti_arm := strictAnti_fin_of_succ fun i hi ↦ by
        dsimp only [PNat.natPred]
        have hk₁ := (lt_tableauColLen_iff hP).mp (Nat.lt_of_succ_lt hi)
        have hk₂ := (lt_tableauColLen_iff hP).mp hi
        have hab := (hP.isRowAbove_getD i).getElem_lt k hk₁ hk₂
        have hpos : 0 < ((OrderDual.ofDual ((P.getD (i + 1) [])[k]'hk₂) : ℕ+) : ℕ) := PNat.pos _
        have hlt' : ((OrderDual.ofDual ((P.getD (i + 1) [])[k]'hk₂) : ℕ+) : ℕ) <
            ((OrderDual.ofDual ((P.getD i [])[k]'hk₁) : ℕ+) : ℕ) := (PNat.coe_lt_coe _ _).mpr hab
        omega
      strictAnti_leg := strictAnti_fin_of_succ fun i hi ↦ by
        dsimp only
        have hk₁ : k < (Q.getD i []).length := by
          rw [← hshape]; exact (lt_tableauColLen_iff hP).mp (Nat.lt_of_succ_lt hi)
        have hk₂ : k < (Q.getD (i + 1) []).length := by
          rw [← hshape]; exact (lt_tableauColLen_iff hP).mp hi
        exact (hQ.isRowAbove_getD i).getElem_lt k hk₁ hk₂ }

private lemma durfee_tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)} {Q : List (List ℕᵒᵈ)}
    (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) (k : ℕ) :
    (tableauPairToDiagram hP hQ hshape k).durfee = tableauColLen P k :=
  YoungDiagram.durfee_frobeniusEquiv_symm _

private lemma frobeniusArm_tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)} {Q : List (List ℕᵒᵈ)}
    (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) {k r : ℕ}
    (hr : r < tableauColLen P k) :
    (tableauPairToDiagram hP hQ hshape k).frobeniusArm r =
      PNat.natPred (OrderDual.ofDual ((P.getD r [])[k]'((lt_tableauColLen_iff hP).mp hr))) :=
  YoungDiagram.frobeniusArm_frobeniusEquiv_symm _ ⟨r, hr⟩

private lemma frobeniusLeg_tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)} {Q : List (List ℕᵒᵈ)}
    (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) {k r : ℕ}
    (hr : r < tableauColLen P k) :
    (tableauPairToDiagram hP hQ hshape k).frobeniusLeg r =
      OrderDual.ofDual ((Q.getD r [])[k]'(by
        rw [← hshape]; exact (lt_tableauColLen_iff hP).mp hr)) :=
  YoungDiagram.frobeniusLeg_frobeniusEquiv_symm _ ⟨r, hr⟩

private lemma sortedLE_getD {α : Type*} [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) (r : ℕ) : (rows.getD r []).SortedLE := by
  by_cases hr : r < rows.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact hrows.sortedLE _ (List.getElem_mem hr)
  · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; exact List.sortedLE_nil

private lemma isAntitoneDiagramChain_tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)}
    {Q : List (List ℕᵒᵈ)} (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) :
    IsAntitoneDiagramChain (tableauPairToDiagram hP hQ hshape) := by
  refine isAntitoneDiagramChain_iff.mpr
    ⟨fun k₁ k₂ hk ↦ YoungDiagram.le_iff_durfee_and_frobenius.mpr ⟨?_, fun r hr ↦ ?_⟩, ?_⟩
  · rw [durfee_tableauPairToDiagram, durfee_tableauPairToDiagram]
    exact antitone_tableauColLen P hk
  · rw [durfee_tableauPairToDiagram] at hr
    have hr₁ : r < tableauColLen P k₁ := hr.trans_le (antitone_tableauColLen P hk)
    rw [frobeniusArm_tableauPairToDiagram hP hQ hshape hr₁,
      frobeniusArm_tableauPairToDiagram hP hQ hshape hr,
      frobeniusLeg_tableauPairToDiagram hP hQ hshape hr₁,
      frobeniusLeg_tableauPairToDiagram hP hQ hshape hr]
    have hleP := (sortedLE_getD hP r).getElem_le_getElem_of_le
      (hi := (lt_tableauColLen_iff hP).mp hr₁) (hj := (lt_tableauColLen_iff hP).mp hr) hk
    have hleQ := (sortedLE_getD hQ r).getElem_le_getElem_of_le
      (hi := by rw [← hshape]; exact (lt_tableauColLen_iff hP).mp hr₁)
      (hj := by rw [← hshape]; exact (lt_tableauColLen_iff hP).mp hr) hk
    exact ⟨Nat.sub_le_sub_right ((PNat.coe_le_coe _ _).mpr hleP) 1, hleQ⟩
  · refine (Finset.range (P.getD 0 []).length).finite_toSet.subset fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hk
    rw [← YoungDiagram.durfee_eq_zero_iff, durfee_tableauPairToDiagram,
      tableauColLen_eq_zero_of_le hP hge]

private lemma chainRows_eq_of_getElem {α : Type*} [Preorder α] {μ : ℕ → YoungDiagram}
    (hμ : IsAntitoneDiagramChain μ) {rows : List (List α)} (hrows : rows.IsTableauRows)
    (f : ℕ → ℕ → α) (hdurf : ∀ k, (μ k).durfee = tableauColLen rows k)
    (hentry : ∀ r k (hk : k < (rows.getD r []).length), f r k = (rows.getD r [])[k]'hk) :
    chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f = rows := by
  have hlen : rows.length = (μ 0).durfee := by
    rw [hdurf 0]
    exact nat_eq_of_forall_lt_iff fun r ↦
      (length_getD_pos_iff_lt_length hrows).symm.trans (lt_tableauColLen_iff hrows).symm
  refine List.ext_getElem (by rw [length_chainRows, ← hlen]) fun r hr₁ hr₂ ↦ ?_
  have hrow_eq : (chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r [] =
      rows.getD r [] := by
    have hrowlen : ((chainRows μ (isAntitoneDiagramChain_iff.mp hμ).2 f).getD r []).length =
        (rows.getD r []).length := by
      rw [length_getD_chainRows hμ]
      exact nat_eq_of_forall_lt_iff fun k ↦ (lt_chainRowLen_iff hμ).trans <| by
        rw [hdurf k]; exact lt_tableauColLen_iff hrows
    refine List.ext_getElem hrowlen fun k hk₁ hk₂ ↦ ?_
    rw [getElem_getD_chainRows hμ f hk₁, hentry r k hk₂]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂] at hrow_eq
  simpa using hrow_eq

private lemma chainP_tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)} {Q : List (List ℕᵒᵈ)}
    (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) :
    chainP (tableauPairToDiagram hP hQ hshape)
      (isAntitoneDiagramChain_iff.mp (isAntitoneDiagramChain_tableauPairToDiagram hP hQ hshape)).2 =
      P :=
  chainRows_eq_of_getElem (isAntitoneDiagramChain_tableauPairToDiagram hP hQ hshape) hP _
    (durfee_tableauPairToDiagram hP hQ hshape) fun r k hk ↦ by
      rw [frobeniusArm_tableauPairToDiagram hP hQ hshape ((lt_tableauColLen_iff hP).mpr hk),
        PNat.succPNat_natPred, OrderDual.toDual_ofDual]

private lemma chainQ_tableauPairToDiagram {P : List (List (ℕ+)ᵒᵈ)} {Q : List (List ℕᵒᵈ)}
    (hP : P.IsTableauRows) (hQ : Q.IsTableauRows)
    (hshape : ∀ r, (P.getD r []).length = (Q.getD r []).length) :
    chainQ (tableauPairToDiagram hP hQ hshape)
      (isAntitoneDiagramChain_iff.mp (isAntitoneDiagramChain_tableauPairToDiagram hP hQ hshape)).2 =
      Q := by
  have hcol_eq (k : ℕ) : tableauColLen P k = tableauColLen Q k :=
    nat_eq_of_forall_lt_iff fun r ↦ (lt_tableauColLen_iff hP).trans <| by
      rw [hshape]; exact (lt_tableauColLen_iff hQ).symm
  exact chainRows_eq_of_getElem (isAntitoneDiagramChain_tableauPairToDiagram hP hQ hshape) hQ _
    (fun k ↦ (durfee_tableauPairToDiagram hP hQ hshape k).trans (hcol_eq k)) fun r k hk ↦ by
      have hkP : k < (P.getD r []).length := by rwa [hshape]
      rw [frobeniusLeg_tableauPairToDiagram hP hQ hshape ((lt_tableauColLen_iff hP).mpr hkP),
        OrderDual.toDual_ofDual]

private lemma tableauPairToDiagram_chainPQ {μ : ℕ → YoungDiagram} (hμ : IsAntitoneDiagramChain μ)
    (k : ℕ) :
    tableauPairToDiagram (isTableauRows_chainP hμ) (isTableauRows_chainQ hμ)
      (fun r ↦ by rw [chainP, chainQ, length_getD_chainRows hμ, length_getD_chainRows hμ]) k =
      μ k := by
  set hP := isTableauRows_chainP hμ; set hQ := isTableauRows_chainQ hμ
  have hshape : ∀ r, ((chainP μ (isAntitoneDiagramChain_iff.mp hμ).2).getD r []).length =
      ((chainQ μ (isAntitoneDiagramChain_iff.mp hμ).2).getD r []).length := fun r ↦ by
    rw [chainP, chainQ, length_getD_chainRows hμ, length_getD_chainRows hμ]
  have hdurf : tableauColLen (chainP μ (isAntitoneDiagramChain_iff.mp hμ).2) k = (μ k).durfee :=
    nat_eq_of_forall_lt_iff fun r ↦ (lt_tableauColLen_iff hP).trans <| by
      rw [chainP, length_getD_chainRows hμ]; exact lt_chainRowLen_iff hμ
  have hcoords : ∀ r < (μ k).durfee,
      (tableauPairToDiagram hP hQ hshape k).frobeniusArm r = (μ k).frobeniusArm r ∧
        (tableauPairToDiagram hP hQ hshape k).frobeniusLeg r = (μ k).frobeniusLeg r := fun r hr ↦ by
    have hr' : r < tableauColLen (chainP μ (isAntitoneDiagramChain_iff.mp hμ).2) k :=
      hdurf.symm ▸ hr
    rw [frobeniusArm_tableauPairToDiagram hP hQ hshape hr',
      frobeniusLeg_tableauPairToDiagram hP hQ hshape hr',
      getElem_getD_chainP hμ, getElem_getD_chainQ hμ]; simp
  refine le_antisymm (YoungDiagram.le_iff_durfee_and_frobenius.mpr ⟨?_, fun r hr ↦ ?_⟩)
    (YoungDiagram.le_iff_durfee_and_frobenius.mpr ⟨?_, fun r hr ↦ ?_⟩)
  · rw [durfee_tableauPairToDiagram, hdurf]
  · rw [durfee_tableauPairToDiagram, hdurf] at hr
    exact ⟨(hcoords r hr).1.le, (hcoords r hr).2.le⟩
  · rw [durfee_tableauPairToDiagram, hdurf]
  · exact ⟨(hcoords r hr).1.symm.le, (hcoords r hr).2.symm.le⟩

private noncomputable def chainSliceFrobeniusEquiv :
    {μ : ℕ → YoungDiagram // IsAntitoneDiagramChain μ} ≃
      {p : List (List (ℕ+)ᵒᵈ) × List (List ℕᵒᵈ) //
        p.1.IsTableauRows ∧ p.2.IsTableauRows ∧
          ∀ r, (p.1.getD r []).length = (p.2.getD r []).length} where
  toFun μ := ⟨(chainP μ.val (isAntitoneDiagramChain_iff.mp μ.property).2,
    chainQ μ.val (isAntitoneDiagramChain_iff.mp μ.property).2), isTableauRows_chainP μ.property,
    isTableauRows_chainQ μ.property, fun r ↦ by
      rw [chainP, chainQ, length_getD_chainRows μ.property, length_getD_chainRows μ.property]⟩
  invFun p := ⟨tableauPairToDiagram p.property.1 p.property.2.1 p.property.2.2,
    isAntitoneDiagramChain_tableauPairToDiagram p.property.1 p.property.2.1 p.property.2.2⟩
  left_inv μ := Subtype.ext (funext (tableauPairToDiagram_chainPQ μ.property))
  right_inv := by
    rintro ⟨⟨P, Q⟩, hP, hQ, hshape⟩
    exact Subtype.ext (Prod.ext (chainP_tableauPairToDiagram hP hQ hshape)
      (chainQ_tableauPairToDiagram hP hQ hshape))

/-- **Slice--Frobenius tableau bijection**: sends each plane partition $\pi$ to the pair
$\bigl(P(\pi), Q(\pi)\bigr)$ of reverse column-strict tableaux of common shape (`IsTableauRows`
over `(ℕ+)ᵒᵈ` and `ℕᵒᵈ`) whose $k$-th column records $q_r(\mu^{(k)}(\pi)) \in \mathbb{N}_+$ and
$p_r(\mu^{(k)}(\pi)) \in \mathbb{N}$ of the horizontal level slice $\mu^{(k)}(\pi)$. -/
noncomputable def sliceFrobeniusEquiv :
    PlanePartition ≃
      {p : List (List (ℕ+)ᵒᵈ) × List (List ℕᵒᵈ) //
        p.1.IsTableauRows ∧ p.2.IsTableauRows ∧
          ∀ r, (p.1.getD r []).length = (p.2.getD r []).length} :=
  heightSliceEquiv.toEquiv.trans chainSliceFrobeniusEquiv

private lemma sliceFrobeniusEquiv_val_eq (π : PlanePartition) :
    (sliceFrobeniusEquiv π).val =
      (chainP π.heightSlice
        (isAntitoneDiagramChain_iff.mp π.isAntitoneDiagramChain_heightSlice).2,
       chainQ π.heightSlice
        (isAntitoneDiagramChain_iff.mp π.isAntitoneDiagramChain_heightSlice).2) := by
  have hμ : heightSliceEquiv π = ⟨π.heightSlice, π.isAntitoneDiagramChain_heightSlice⟩ :=
    Subtype.ext (funext (heightSliceEquiv_apply π))
  change (chainSliceFrobeniusEquiv (heightSliceEquiv π)).val = _; rw [hμ]; rfl

/-- The empty plane partition `⊥` maps to the pair of empty tableaux under `sliceFrobeniusEquiv`. -/
@[simp] theorem sliceFrobeniusEquiv_bot : (sliceFrobeniusEquiv ⊥).val = ([], []) := by
  rw [sliceFrobeniusEquiv_val_eq]; simp [chainP, chainQ, chainRows]

/-- Column index `k` appears in row `r` of the insertion tableau `(sliceFrobeniusEquiv π).1.1` if
and only if `r` is strictly less than the Durfee-square size `(π.heightSlice k).durfee`. -/
theorem lt_length_getD_fst_sliceFrobeniusEquiv (π : PlanePartition) (r k : ℕ) :
    k < ((sliceFrobeniusEquiv π).val.1.getD r []).length ↔ r < (π.heightSlice k).durfee := by
  rw [sliceFrobeniusEquiv_val_eq, chainP,
    length_getD_chainRows π.isAntitoneDiagramChain_heightSlice]
  exact lt_chainRowLen_iff π.isAntitoneDiagramChain_heightSlice

/-- Column index `k` appears in row `r` of the recording tableau `(sliceFrobeniusEquiv π).1.2` if
and only if `r` is strictly less than the Durfee-square size `(π.heightSlice k).durfee`. -/
theorem lt_length_getD_snd_sliceFrobeniusEquiv (π : PlanePartition) (r k : ℕ) :
    k < ((sliceFrobeniusEquiv π).val.2.getD r []).length ↔ r < (π.heightSlice k).durfee := by
  rw [← (sliceFrobeniusEquiv π).property.2.2 r]; exact lt_length_getD_fst_sliceFrobeniusEquiv π r k

/-- The `(r, k)`-entry of the insertion tableau `(sliceFrobeniusEquiv π).1.1` equals the shifted
Frobenius arm `Nat.succPNat ((π.heightSlice k).frobeniusArm r)` viewed in `(ℕ+)ᵒᵈ`. -/
theorem getElem_getD_fst_sliceFrobeniusEquiv (π : PlanePartition) {r k : ℕ}
    (hk : k < ((sliceFrobeniusEquiv π).val.1.getD r []).length) :
    ((sliceFrobeniusEquiv π).val.1.getD r [])[k]'hk =
      OrderDual.toDual (Nat.succPNat ((π.heightSlice k).frobeniusArm r)) := by
  have heq := congrArg (fun p ↦ p.1.getD r []) (sliceFrobeniusEquiv_val_eq π)
  rw [getElem_of_eq heq hk]
  exact getElem_getD_chainP π.isAntitoneDiagramChain_heightSlice (heq ▸ hk)

/-- The `(r, k)`-entry of the recording tableau `(sliceFrobeniusEquiv π).1.2` equals the Frobenius
leg `(π.heightSlice k).frobeniusLeg r` viewed in `ℕᵒᵈ`. -/
theorem getElem_getD_snd_sliceFrobeniusEquiv (π : PlanePartition) {r k : ℕ}
    (hk : k < ((sliceFrobeniusEquiv π).val.2.getD r []).length) :
    ((sliceFrobeniusEquiv π).val.2.getD r [])[k]'hk =
      OrderDual.toDual ((π.heightSlice k).frobeniusLeg r) := by
  have heq := congrArg (fun p ↦ p.2.getD r []) (sliceFrobeniusEquiv_val_eq π)
  rw [getElem_of_eq heq hk]
  exact getElem_getD_chainQ π.isAntitoneDiagramChain_heightSlice (heq ▸ hk)

private lemma chainRowLen_heightSlice_le_volume (π : PlanePartition) (r : ℕ) :
    chainRowLen π.heightSlice
      (isAntitoneDiagramChain_iff.mp π.isAntitoneDiagramChain_heightSlice).2 r ≤ π.volume := by
  by_contra! hlt
  have hmem := (lt_chainRowLen_iff π.isAntitoneDiagramChain_heightSlice).mp hlt
  rw [π.heightSlice_eq_bot_of_volume_le le_rfl, YoungDiagram.durfee_bot] at hmem
  exact Nat.not_lt_zero r hmem

private lemma sum_heightSlice_chainRowLen (π : PlanePartition) (g : ℕ → ℕ → ℕ) :
    ∑ r ∈ Finset.range (π.heightSlice 0).durfee,
      ∑ k ∈ Finset.range
          (chainRowLen π.heightSlice
            (isAntitoneDiagramChain_iff.mp π.isAntitoneDiagramChain_heightSlice).2 r),
        g r k =
      ∑ k ∈ Finset.range π.volume, ∑ r ∈ Finset.range (π.heightSlice k).durfee, g r k := by
  set hμ := π.isAntitoneDiagramChain_heightSlice; set hfin := (isAntitoneDiagramChain_iff.mp hμ).2
  have hinner (r : ℕ) :
      (∑ k ∈ Finset.range (chainRowLen π.heightSlice hfin r), g r k) =
        ∑ k ∈ Finset.range π.volume, if r < (π.heightSlice k).durfee then g r k else 0 := by
    rw [← Finset.sum_filter]
    have hflt : (Finset.range π.volume).filter (fun k ↦ r < (π.heightSlice k).durfee) =
        Finset.range (chainRowLen π.heightSlice hfin r) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, ← lt_chainRowLen_iff hμ]
      have := chainRowLen_heightSlice_le_volume π r; omega
    rw [hflt]
  rw [Finset.sum_congr rfl fun r _ ↦ hinner r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter]
  have hdk := YoungDiagram.durfee_mono (π.antitone_heightSlice (Nat.zero_le k))
  have hflt : (Finset.range (π.heightSlice 0).durfee).filter
      (fun r ↦ r < (π.heightSlice k).durfee) = Finset.range (π.heightSlice k).durfee := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt]

/-- The flattened insertion tableau $P(\pi)$ of `sliceFrobeniusEquiv π` has length
$\mathrm{tr}(\pi)$. -/
theorem length_flatten_fst_sliceFrobeniusEquiv (π : PlanePartition) :
    (sliceFrobeniusEquiv π).val.1.flatten.length = π.trace := by
  set hfin := (isAntitoneDiagramChain_iff.mp π.isAntitoneDiagramChain_heightSlice).2
  rw [sliceFrobeniusEquiv_val_eq]; dsimp only [chainP]
  have h1 : (∑ r ∈ Finset.range (π.heightSlice 0).durfee, chainRowLen π.heightSlice hfin r) =
      ∑ r ∈ Finset.range (π.heightSlice 0).durfee,
        ∑ _ ∈ Finset.range (chainRowLen π.heightSlice hfin r), 1 := by simp
  rw [length_flatten_chainRows, h1, sum_heightSlice_chainRowLen,
    trace_eq_sum_range_durfee_heightSlice le_rfl]; simp

/-- The flattened recording tableau $Q(\pi)$ of `sliceFrobeniusEquiv π` has length
$\mathrm{tr}(\pi)$. -/
theorem length_flatten_snd_sliceFrobeniusEquiv (π : PlanePartition) :
    (sliceFrobeniusEquiv π).val.2.flatten.length = π.trace := by
  rw [← length_flatten_fst_sliceFrobeniusEquiv, sliceFrobeniusEquiv_val_eq]
  simp [List.length_flatten, chainP, chainQ, chainRows, Function.comp_def]

/-- The total entry sum of $\bigl(P(\pi), Q(\pi)\bigr)$ equals the volume $|\pi|$. -/
theorem sum_sliceFrobeniusEquiv_eq_volume (π : PlanePartition) :
    ((sliceFrobeniusEquiv π).val.1.flatten.map (fun u ↦ ((OrderDual.ofDual u : ℕ+) : ℕ))).sum +
      ((sliceFrobeniusEquiv π).val.2.flatten.map OrderDual.ofDual).sum = π.volume := by
  set hfin := (isAntitoneDiagramChain_iff.mp π.isAntitoneDiagramChain_heightSlice).2
  rw [sliceFrobeniusEquiv_val_eq]; dsimp only [chainP, chainQ]
  rw [sum_map_flatten_chainRows, sum_map_flatten_chainRows, ← Finset.sum_add_distrib]
  have hmerge : (∑ r ∈ Finset.range (π.heightSlice 0).durfee,
      ((∑ k ∈ Finset.range (chainRowLen π.heightSlice hfin r),
          ((OrderDual.ofDual (OrderDual.toDual
            (Nat.succPNat ((π.heightSlice k).frobeniusArm r))) : ℕ+) : ℕ)) +
       (∑ k ∈ Finset.range (chainRowLen π.heightSlice hfin r),
          OrderDual.ofDual (OrderDual.toDual ((π.heightSlice k).frobeniusLeg r))))) =
      ∑ r ∈ Finset.range (π.heightSlice 0).durfee,
        ∑ k ∈ Finset.range (chainRowLen π.heightSlice hfin r),
          ((π.heightSlice k).frobeniusArm r + (π.heightSlice k).frobeniusLeg r + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Nat.add_right_comm]
  rw [hmerge, sum_heightSlice_chainRowLen]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (volume_eq_sum_range_card_heightSlice le_rfl).symm
  rw [(π.heightSlice k).card_eq_durfee_add_sum_frobenius, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, add_comm]

/-! ### Dual-order RSK correspondence and Bender--Knuth bijection -/
private def pairSwapDualLexEquiv : (ℕ+ × ℕ) ≃ (ℕᵒᵈ ×ₗ (ℕ+)ᵒᵈ) :=
  ⟨fun p ↦ toLex (OrderDual.toDual p.2, OrderDual.toDual p.1),
   fun w ↦ (OrderDual.ofDual (ofLex w).2, OrderDual.ofDual (ofLex w).1),
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def multisetSortEquiv (γ : Type*) [LinearOrder γ] :
    Multiset γ ≃ {l : List γ // l.SortedLE} :=
  ⟨fun s ↦ ⟨s.sort (· ≤ ·), List.sortedLE_iff_pairwise.mpr (s.pairwise_sort (· ≤ ·))⟩,
   fun l ↦ (l.val : Multiset γ), fun s ↦ s.sort_eq (· ≤ ·),
   fun l ↦ Subtype.ext <| by
     dsimp only; rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ l.property.pairwise⟩

private def sortedLexListEquiv (α β : Type*) [LinearOrder α] [LinearOrder β] :
    {l : List (α ×ₗ β) // l.SortedLE} ≃ {ws : List (α × β) // (ws.map toLex).SortedLE} :=
  ⟨fun l ↦ ⟨l.val.map ofLex, by simpa [Function.comp_def] using l.property⟩,
   fun ws ↦ ⟨ws.val.map toLex, ws.property⟩, fun _ ↦ Subtype.ext (by simp [Function.comp_def]),
   fun _ ↦ Subtype.ext (by simp [Function.comp_def])⟩

private def multisetMapPairSwapEquiv : Multiset (ℕ+ × ℕ) ≃ Multiset (ℕᵒᵈ ×ₗ (ℕ+)ᵒᵈ) :=
  ⟨Multiset.map pairSwapDualLexEquiv, Multiset.map pairSwapDualLexEquiv.symm,
   fun s ↦ by simp [Multiset.map_map], fun s ↦ by simp [Multiset.map_map]⟩

private noncomputable def finsuppToSortedTwoLineEquiv :
    ((ℕ+ × ℕ) →₀ ℕ) ≃ {ws : List (ℕᵒᵈ × (ℕ+)ᵒᵈ) // (ws.map toLex).SortedLE} :=
  Multiset.toFinsupp.symm.toEquiv.trans <| multisetMapPairSwapEquiv.trans <|
    (multisetSortEquiv (ℕᵒᵈ ×ₗ (ℕ+)ᵒᵈ)).trans (sortedLexListEquiv ℕᵒᵈ (ℕ+)ᵒᵈ)

private lemma coe_finsuppToSortedTwoLineEquiv (M : (ℕ+ × ℕ) →₀ ℕ) :
    ((finsuppToSortedTwoLineEquiv M).val : Multiset (ℕᵒᵈ × (ℕ+)ᵒᵈ)) =
      M.toMultiset.map fun p ↦ (OrderDual.toDual p.2, OrderDual.toDual p.1) := by
  have heq : (finsuppToSortedTwoLineEquiv M).val =
      ((M.toMultiset.map pairSwapDualLexEquiv).sort (· ≤ ·)).map ofLex := rfl
  rw [heq, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]; rfl

/-- **Dual-order Robinson--Schensted--Knuth correspondence**: bijects finitely supported bipartite
multiplicity arrays $M : (\mathbb{N}_+ \times \mathbb{N}) \to_0 \mathbb{N}$ onto pairs `(P, Q)` of
reverse column-strict tableaux of common shape, with insertion tableau $P$ valued in `(ℕ+)ᵒᵈ` and
recording tableau $Q$ valued in `ℕᵒᵈ`. -/
noncomputable def dualRSKEquiv :
    ((ℕ+ × ℕ) →₀ ℕ) ≃
      {p : List (List (ℕ+)ᵒᵈ) × List (List ℕᵒᵈ) //
        p.1.IsTableauRows ∧ p.2.IsTableauRows ∧
          ∀ r, (p.1.getD r []).length = (p.2.getD r []).length} :=
  finsuppToSortedTwoLineEquiv.trans (TauCeti.robinsonSchenstedKnuthEquiv (α := ℕᵒᵈ) (β := (ℕ+)ᵒᵈ))

/-- The zero multiplicity array maps to the pair of empty tableaux under `dualRSKEquiv`. -/
@[simp] theorem dualRSKEquiv_zero : (dualRSKEquiv 0).val = ([], []) := by
  have hws : (finsuppToSortedTwoLineEquiv 0).val = [] := by
    change (((Finsupp.toMultiset (0 : (ℕ+ × ℕ) →₀ ℕ)).map pairSwapDualLexEquiv).sort (· ≤ ·)).map
      ofLex = []; simp
  change ((TauCeti.robinsonSchenstedKnuthEquiv (finsuppToSortedTwoLineEquiv 0) :
    List (List (ℕ+)ᵒᵈ) × List (List ℕᵒᵈ))) = ([], [])
  rw [TauCeti.robinsonSchenstedKnuthEquiv_apply_coe, hws, TauCeti.robinsonSchenstedKnuth_nil]

private lemma coe_flatten_fst_dualRSKEquiv (M : (ℕ+ × ℕ) →₀ ℕ) :
    ((dualRSKEquiv M).val.1.flatten : Multiset (ℕ+)ᵒᵈ) =
      M.toMultiset.map fun p ↦ OrderDual.toDual p.1 := by
  have hrsk : (dualRSKEquiv M).val =
      TauCeti.robinsonSchenstedKnuth (finsuppToSortedTwoLineEquiv M).val :=
    TauCeti.robinsonSchenstedKnuthEquiv_apply_coe _
  have hp := TauCeti.flatten_robinsonSchenstedKnuth_fst_perm (finsuppToSortedTwoLineEquiv M).val
  have hcoe : ((dualRSKEquiv M).val.1.flatten : Multiset (ℕ+)ᵒᵈ) =
      (((finsuppToSortedTwoLineEquiv M).val.map Prod.snd : List _) : Multiset (ℕ+)ᵒᵈ) := by
    rw [hrsk]; exact Quot.sound hp
  rw [hcoe, ← Multiset.map_coe, coe_finsuppToSortedTwoLineEquiv, Multiset.map_map]; rfl

private lemma coe_flatten_snd_dualRSKEquiv (M : (ℕ+ × ℕ) →₀ ℕ) :
    ((dualRSKEquiv M).val.2.flatten : Multiset ℕᵒᵈ) =
      M.toMultiset.map fun p ↦ OrderDual.toDual p.2 := by
  have hrsk : (dualRSKEquiv M).val =
      TauCeti.robinsonSchenstedKnuth (finsuppToSortedTwoLineEquiv M).val :=
    TauCeti.robinsonSchenstedKnuthEquiv_apply_coe _
  have hp := TauCeti.flatten_robinsonSchenstedKnuth_snd_perm (finsuppToSortedTwoLineEquiv M).val
  have hcoe : ((dualRSKEquiv M).val.2.flatten : Multiset ℕᵒᵈ) =
      (((finsuppToSortedTwoLineEquiv M).val.map Prod.fst : List _) : Multiset ℕᵒᵈ) := by
    rw [hrsk]; exact Quot.sound hp
  rw [hcoe, ← Multiset.map_coe, coe_finsuppToSortedTwoLineEquiv, Multiset.map_map]; rfl

private lemma multiset_count_map_toMultiset {α β : Type*} [DecidableEq β] (M : α →₀ ℕ)
    (f : α → β) (b : β) :
    (M.toMultiset.map f).count b = M.sum fun p c ↦ if f p = b then c else 0 := by
  rw [Finsupp.toMultiset_apply, Finsupp.sum]
  change Multiset.count b (Multiset.mapAddMonoidHom f (∑ p ∈ M.support, M p • {p})) = _
  rw [map_sum, Multiset.count_sum']; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : f p = b
  · subst h; simp
  · have hne : b ≠ f p := Ne.symm h; simp [h, hne]

private lemma multiset_sum_map_toMultiset {α : Type*} (M : α →₀ ℕ) (w : α → ℕ) :
    (M.toMultiset.map w).sum = M.sum fun p c ↦ c * w p := by
  rw [Finsupp.toMultiset_apply]
  change Multiset.sum (Multiset.mapAddMonoidHom w (M.sum fun p c ↦ c • {p})) = _
  rw [Finsupp.sum, map_sum, Multiset.sum_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul]

/-- Under `dualRSKEquiv`, every $u \in \mathbb{N}_+$ occurs in the insertion tableau $P$ with
multiplicity $\sum_{v \ge 0} M(u, v)$. -/
theorem count_fst_dualRSKEquiv (M : (ℕ+ × ℕ) →₀ ℕ) (u : ℕ+) :
    (dualRSKEquiv M).val.1.flatten.count (OrderDual.toDual u) =
      M.sum fun p c ↦ if p.1 = u then c else 0 := by
  rw [← Multiset.coe_count, coe_flatten_fst_dualRSKEquiv, multiset_count_map_toMultiset]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Under `dualRSKEquiv`, every $v \in \mathbb{N}$ occurs in the recording tableau $Q$ with
multiplicity $\sum_{u \ge 1} M(u, v)$. -/
theorem count_snd_dualRSKEquiv (M : (ℕ+ × ℕ) →₀ ℕ) (v : ℕ) :
    (dualRSKEquiv M).val.2.flatten.count (OrderDual.toDual v) =
      M.sum fun p c ↦ if p.2 = v then c else 0 := by
  rw [← Multiset.coe_count, coe_flatten_snd_dualRSKEquiv, multiset_count_map_toMultiset]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Bender--Knuth correspondence**: bijection between plane partitions and finitely supported
bipartite multiplicity arrays $M : (\mathbb{N}_+ \times \mathbb{N}) \to_0 \mathbb{N}$, obtained by
composing `sliceFrobeniusEquiv` with `dualRSKEquiv.symm`. -/
noncomputable def benderKnuthEquiv : PlanePartition ≃ ((ℕ+ × ℕ) →₀ ℕ) :=
  sliceFrobeniusEquiv.trans dualRSKEquiv.symm

/-- Definitional factorization of `benderKnuthEquiv` through `sliceFrobeniusEquiv` and
`dualRSKEquiv.symm`. -/
theorem benderKnuthEquiv_def :
    benderKnuthEquiv = sliceFrobeniusEquiv.trans dualRSKEquiv.symm := by rfl

/-- The empty plane partition `⊥` corresponds to the zero array `0` under `benderKnuthEquiv`. -/
@[simp] theorem benderKnuthEquiv_bot : benderKnuthEquiv ⊥ = 0 := by
  apply dualRSKEquiv.injective
  rw [benderKnuthEquiv_def, Equiv.trans_apply, dualRSKEquiv.apply_symm_apply]
  exact Subtype.ext (sliceFrobeniusEquiv_bot.trans dualRSKEquiv_zero.symm)

/-- **Bender--Knuth trace weight formula**: the main-diagonal trace $\mathrm{tr}(\pi)$ equals the
total multiplicity $\sum_{u, v} M_\pi(u, v)$ of `benderKnuthEquiv π`. -/
theorem trace_eq_sum_benderKnuthEquiv (π : PlanePartition) :
    π.trace = (benderKnuthEquiv π).sum fun _ c ↦ c := by
  set M := benderKnuthEquiv π
  have hPQ : dualRSKEquiv M = sliceFrobeniusEquiv π :=
    dualRSKEquiv.apply_symm_apply (sliceFrobeniusEquiv π)
  rw [← length_flatten_fst_sliceFrobeniusEquiv π, ← hPQ, ← Multiset.coe_card,
    coe_flatten_fst_dualRSKEquiv, Multiset.card_map, Finsupp.card_toMultiset]; rfl

/-- **Bender--Knuth volume weight formula**: the volume $|\pi|$ equals the weighted multiplicity
sum $\sum_{u, v} M_\pi(u, v) (u + v)$ of `benderKnuthEquiv π`. -/
theorem volume_eq_sum_benderKnuthEquiv (π : PlanePartition) :
    π.volume = (benderKnuthEquiv π).sum fun p c ↦ c * (p.1.val + p.2) := by
  set M := benderKnuthEquiv π
  have hPQ : dualRSKEquiv M = sliceFrobeniusEquiv π :=
    dualRSKEquiv.apply_symm_apply (sliceFrobeniusEquiv π)
  rw [← sum_sliceFrobeniusEquiv_eq_volume π, ← hPQ,
    ← Multiset.sum_coe, ← Multiset.map_coe, coe_flatten_fst_dualRSKEquiv, Multiset.map_map,
    ← Multiset.sum_coe, ← Multiset.map_coe, coe_flatten_snd_dualRSKEquiv, Multiset.map_map,
    multiset_sum_map_toMultiset, multiset_sum_map_toMultiset, ← Finsupp.sum_add]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm

/-! ### Stanley's bivariate trace generating series and infinite product -/
/-- `⊥` is the unique plane partition of volume `0` and trace `0`. -/
theorem natCard_volume_zero_trace_zero :
    Nat.card {π : PlanePartition // π.volume = 0 ∧ π.trace = 0} = 1 := by
  have : Unique {π : PlanePartition // π.volume = 0 ∧ π.trace = 0} :=
    ⟨⟨⊥, volume_bot, trace_bot⟩, fun ⟨π, _, htr⟩ ↦ Subtype.ext (trace_eq_zero_iff.mp htr)⟩
  exact Nat.card_unique

/-- No plane partition has volume strictly smaller than its main-diagonal trace. -/
theorem natCard_volume_and_trace_eq_zero_of_lt {i j : ℕ} (hij : i < j) :
    Nat.card {π : PlanePartition // π.volume = i ∧ π.trace = j} = 0 := by
  have : IsEmpty {π : PlanePartition // π.volume = i ∧ π.trace = j} :=
    ⟨fun ⟨π, hv, ht⟩ ↦ not_le_of_gt hij (ht ▸ hv ▸ π.trace_le_volume)⟩
  exact Nat.card_of_isEmpty

/-- Partitioning plane partitions of volume $i$ by their main-diagonal trace $j \in
\{0, \dots, i\}$ yields $\sum_{j \le i} c_{i, j} = |\mathrm{PP}_i|$. -/
theorem sum_range_natCard_volume_and_trace (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), Nat.card {π : PlanePartition // π.volume = i ∧ π.trace = j} =
      Nat.card {π : PlanePartition // π.volume = i} := by
  classical
  let _ : Fintype {π : PlanePartition // π.volume = i} := Fintype.ofFinite _
  let _ (j : ℕ) : Fintype {π : PlanePartition // π.volume = i ∧ π.trace = j} := Fintype.ofFinite _
  let eqv : {π : PlanePartition // π.volume = i} ≃
      Σ j : ↥(Finset.range (i + 1)), {π : PlanePartition // π.volume = i ∧ π.trace = j.val} :=
    ⟨fun π ↦ ⟨⟨π.val.trace, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (π.val.trace_le_volume.trans_eq π.property))⟩, ⟨π.val, π.property, rfl⟩⟩,
     fun p ↦ ⟨p.2.val, p.2.property.1⟩, fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _, rfl⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  exact (Finset.sum_attach (Finset.range (i + 1)) fun j ↦
    Nat.card {π : PlanePartition // π.volume = i ∧ π.trace = j}).symm
section PowerSeriesAPI
open PowerSeries

/-- The **bivariate plane-partition trace generating series**
$\sum_{j \ge 0} \bigl(\sum_{i \ge 0} c_{i, j} x^i\bigr) a^j \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$, with inner indeterminate $x$ (volume) and
outer indeterminate $a$ (main-diagonal trace). -/
noncomputable def traceGeneratingSeries (R : Type*) [CommRing R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun j ↦
    PowerSeries.mk fun i ↦ (Nat.card {π : PlanePartition // π.volume = i ∧ π.trace = j} : R)

/-- Explicit bivariate power-series formula for `PlanePartition.traceGeneratingSeries`. -/
theorem traceGeneratingSeries_def (R : Type*) [CommRing R] :
    traceGeneratingSeries R = PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
      (Nat.card {π : PlanePartition // π.volume = i ∧ π.trace = j} : R) := by rfl

/-- Iterated coefficient extraction $[x^i][a^j]$ on `PlanePartition.traceGeneratingSeries R`. -/
@[simp, grind =] theorem coeff_coeff_traceGeneratingSeries (R : Type*) [CommRing R] (j i : ℕ) :
    coeff i (coeff j (traceGeneratingSeries R)) =
      (Nat.card {π : PlanePartition // π.volume = i ∧ π.trace = j} : R) := by
  rw [traceGeneratingSeries_def, coeff_mk, coeff_mk]

/-- The $a^0$-constant coefficient of `PlanePartition.traceGeneratingSeries R` equals `1`. -/
@[simp] theorem constantCoeff_traceGeneratingSeries (R : Type*) [CommRing R] :
    constantCoeff (traceGeneratingSeries R) = 1 := by
  ext i; rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_traceGeneratingSeries, coeff_one]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [natCard_volume_zero_trace_zero]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have : IsEmpty {π : PlanePartition // π.volume = i ∧ π.trace = 0} :=
      ⟨fun ⟨π, hv, ht⟩ ↦ hi (hv.symm.trans ((trace_eq_zero_iff.mp ht) ▸ volume_bot))⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- The $x^0$-constant coefficient of $[a^{j + 1}]\,\mathrm{traceGeneratingSeries}(R)$ vanishes. -/
@[simp] theorem constantCoeff_coeff_succ_traceGeneratingSeries (R : Type*) [CommRing R] (j : ℕ) :
    constantCoeff (coeff (j + 1) (traceGeneratingSeries R)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_traceGeneratingSeries,
    natCard_volume_and_trace_eq_zero_of_lt (Nat.succ_pos j), Nat.cast_zero]

/-- The $(x^0, a^{j + 1})$-coefficient of `PlanePartition.traceGeneratingSeries R` vanishes. -/
theorem coeff_zero_coeff_succ_traceGeneratingSeries (R : Type*) [CommRing R] (j : ℕ) :
    coeff 0 (coeff (j + 1) (traceGeneratingSeries R)) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_coeff_succ_traceGeneratingSeries]

/-- Whenever $i < j$, $[x^i][a^j]\,\mathrm{traceGeneratingSeries}(R) = 0$. -/
theorem coeff_coeff_traceGeneratingSeries_eq_zero_of_lt (R : Type*) [CommRing R] {i j : ℕ}
    (hij : i < j) : coeff i (coeff j (traceGeneratingSeries R)) = 0 := by
  rw [coeff_coeff_traceGeneratingSeries, natCard_volume_and_trace_eq_zero_of_lt hij, Nat.cast_zero]

/-- The $m$-th **Stanley factor** $(1 - a x^{m + 1})^{-(m + 1)} \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$ ($m \in \mathbb{N}$). -/
noncomputable def stanleyFactor (R : Type*) [CommRing R] (m : ℕ) : (R⟦X⟧)⟦X⟧ :=
  (invOfUnit (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) 1) ^ (m + 1)

/-- Explicit `invOfUnit` formula for `PlanePartition.stanleyFactor`. -/
theorem stanleyFactor_def (R : Type*) [CommRing R] (m : ℕ) :
    stanleyFactor R m = (invOfUnit (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) 1) ^ (m + 1) := by rfl

/-- Every Stanley factor has $a^0$-constant coefficient `1` in $R\llbracket X \rrbracket$. -/
@[simp] theorem constantCoeff_stanleyFactor (R : Type*) [CommRing R] (m : ℕ) :
    constantCoeff (stanleyFactor R m) = 1 := by
  rw [stanleyFactor_def, map_pow, constantCoeff_invOfUnit]; simp

/-- Geometric-series expansion `invOfUnit (1 - C (X ^ k) * X) 1 = ∑_{r ≥ 0} X^{k r} a^r`. -/
theorem invOfUnit_one_sub_C_X_pow_mul_X (R : Type*) [CommRing R] (k : ℕ) :
    invOfUnit (1 - C ((X : R⟦X⟧) ^ k) * X) 1 = PowerSeries.mk fun r ↦ (X : R⟦X⟧) ^ (k * r) := by
  let u : (R⟦X⟧)⟦X⟧ := 1 - C ((X : R⟦X⟧) ^ k) * X
  let g : (R⟦X⟧)⟦X⟧ := PowerSeries.mk fun r ↦ ((X : R⟦X⟧) ^ k) ^ r
  have hu : invOfUnit u 1 * u = 1 := invOfUnit_mul u 1 (by simp [u])
  have hg : u * g = 1 :=
    (mul_comm u g).trans (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one ((X : R⟦X⟧) ^ k))
  have heq : invOfUnit u 1 = g := by
    calc invOfUnit u 1 = invOfUnit u 1 * (u * g) := by rw [hg, mul_one]
      _ = (invOfUnit u 1 * u) * g := (mul_assoc _ _ _).symm
      _ = g := by rw [hu, one_mul]
  rw [heq]; ext r; simp [g, pow_mul]

/-- Left inverse identity $(1 - a x^{m + 1})^{m + 1} \cdot \mathrm{stanleyFactor}(R, m) = 1$. -/
theorem one_sub_pow_mul_stanleyFactor (R : Type*) [CommRing R] (m : ℕ) :
    (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) ^ (m + 1) * stanleyFactor R m = 1 := by
  rw [stanleyFactor_def, ← mul_pow, mul_invOfUnit _ 1 (by simp), one_pow]

/-- Right inverse identity $\mathrm{stanleyFactor}(R, m) \cdot (1 - a x^{m + 1})^{m + 1} = 1$. -/
theorem stanleyFactor_mul_one_sub_pow (R : Type*) [CommRing R] (m : ℕ) :
    stanleyFactor R m * (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) ^ (m + 1) = 1 := by
  rw [mul_comm, one_sub_pow_mul_stanleyFactor]

private def stanleySlice (m : ℕ) : Finset (ℕ+ × ℕ) :=
  (Finset.range (m + 1)).image fun v ↦ (Nat.succPNat (m - v), v)

private lemma mem_stanleySlice {m : ℕ} {p : ℕ+ × ℕ} :
    p ∈ stanleySlice m ↔ (p.1 : ℕ) + p.2 = m + 1 := by
  simp only [stanleySlice, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨v, _, hp⟩ ↦ ?_, fun _ ↦ ?_⟩
  · subst hp; simp only [Nat.succPNat_coe]; omega
  · have := PNat.pos p.1
    exact ⟨p.2, by omega, Prod.ext (PNat.eq (by rw [Nat.succPNat_coe]; omega)) rfl⟩

private lemma card_stanleySlice (m : ℕ) : (stanleySlice m).card = m + 1 := by
  rw [stanleySlice, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    Finset.card_range]

/-- **Finite-cutoff coefficient theorem for Stanley's bivariate trace series**: over any
commutative ring $R$, for all $i, j, N \in \mathbb{N}$ with $i \le N$, the $(x^i, a^j)$-coefficient
of `traceGeneratingSeries R` equals that of $\prod_{m < N} (1 - a x^{m + 1})^{-(m + 1)}$. -/
theorem coeff_coeff_traceGeneratingSeries_eq_prod (R : Type*) [CommRing R] {i j N : ℕ}
    (hiN : i ≤ N) :
    coeff i (coeff j (traceGeneratingSeries R)) =
      coeff i (coeff j (∏ m ∈ Finset.range N, stanleyFactor R m)) := by
  classical
  let s : Finset (ℕ+ × ℕ) := (Finset.range N).biUnion stanleySlice
  have hs_mem (p : ℕ+ × ℕ) : p ∈ s ↔ (p.1 : ℕ) + p.2 ≤ N := by
    simp only [s, Finset.mem_biUnion, Finset.mem_range, mem_stanleySlice]
    have := PNat.pos p.1
    exact ⟨fun ⟨m, hm, hp⟩ ↦ by omega, fun hp ↦ ⟨(p.1 : ℕ) + p.2 - 1, by omega, by omega⟩⟩
  let g : ℕ+ × ℕ → (R⟦X⟧)⟦X⟧ :=
    fun p ↦ invOfUnit (1 - C ((X : R⟦X⟧) ^ ((p.1 : ℕ) + p.2)) * X) 1
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint stanleySlice := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <| by
      have h1 := mem_stanleySlice.mp hp₁; have h2 := mem_stanleySlice.mp hp₂; omega
  have hprod_eq : ∏ p ∈ s, g p = ∏ m ∈ Finset.range N, stanleyFactor R m := by
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hconst : ∀ p ∈ stanleySlice m,
        g p = invOfUnit (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) 1 := fun p hp ↦ by
      simp only [g, mem_stanleySlice.mp hp]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_stanleySlice, stanleyFactor_def]
  rw [← hprod_eq, coeff_prod, map_sum]
  have hterm : ∀ l ∈ Finset.finsuppAntidiag s j, coeff i (∏ p ∈ s, coeff (l p) (g p)) =
      if i = l.sum (fun p c ↦ c * ((p.1 : ℕ) + p.2)) then (1 : R) else 0 := fun l hl ↦ by
    have hlsupp : l.support ⊆ s := (Finset.mem_finsuppAntidiag'.mp hl).2
    have hgp : ∀ p ∈ s, coeff (l p) (g p) = (X : R⟦X⟧) ^ (l p * ((p.1 : ℕ) + p.2)) := fun p _ ↦ by
      change coeff (l p) (invOfUnit (1 - C ((X : R⟦X⟧) ^ ((p.1 : ℕ) + p.2)) * X) 1) = _
      rw [invOfUnit_one_sub_C_X_pow_mul_X, coeff_mk, mul_comm]
    have hsum : (∑ p ∈ s, l p * ((p.1 : ℕ) + p.2)) = l.sum fun p c ↦ c * ((p.1 : ℕ) + p.2) :=
      (Finsupp.sum_of_support_subset l hlsupp (fun p c ↦ c * ((p.1 : ℕ) + p.2))
        (fun _ _ ↦ Nat.zero_mul _)).symm
    rw [Finset.prod_congr rfl hgp,
      Finset.prod_pow_eq_pow_sum s (fun p ↦ l p * ((p.1 : ℕ) + p.2)) (X : R⟦X⟧), coeff_X_pow,
      hsum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, coeff_coeff_traceGeneratingSeries]; congr 1
  let target := (Finset.finsuppAntidiag s j).filter
    (fun l ↦ i = l.sum (fun p c ↦ c * ((p.1 : ℕ) + p.2)))
  have heqv : {π : PlanePartition // π.volume = i ∧ π.trace = j} ≃ ↥target :=
    { toFun := fun π ↦
        ⟨benderKnuthEquiv π.val, Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag'.mpr
          ⟨(trace_eq_sum_benderKnuthEquiv π.val).symm.trans π.property.2, fun p hp ↦ by
            rw [hs_mem]
            have hle1 : (p.1 : ℕ) + p.2 ≤ benderKnuthEquiv π.val p * ((p.1 : ℕ) + p.2) :=
              Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
            have hle2 : benderKnuthEquiv π.val p * ((p.1 : ℕ) + p.2) ≤
                (benderKnuthEquiv π.val).sum (fun q c ↦ c * ((q.1 : ℕ) + q.2)) :=
              Finset.single_le_sum (f := fun q ↦ benderKnuthEquiv π.val q * ((q.1 : ℕ) + q.2))
                (fun _ _ ↦ Nat.zero_le _) hp
            have hvol : (benderKnuthEquiv π.val).sum (fun q c ↦ c * ((q.1 : ℕ) + q.2)) = i :=
              (volume_eq_sum_benderKnuthEquiv π.val).symm.trans π.property.1
            omega⟩,
          π.property.1.symm.trans (volume_eq_sum_benderKnuthEquiv π.val)⟩⟩
      invFun := fun l ↦
        have hmem := Finset.mem_filter.mp l.property
        have hanti := Finset.mem_finsuppAntidiag'.mp hmem.1
        ⟨benderKnuthEquiv.symm l.val, by
          have hv := volume_eq_sum_benderKnuthEquiv (benderKnuthEquiv.symm l.val)
          rw [benderKnuthEquiv.apply_symm_apply] at hv; exact hv.trans hmem.2.symm, by
          have ht := trace_eq_sum_benderKnuthEquiv (benderKnuthEquiv.symm l.val)
          rw [benderKnuthEquiv.apply_symm_apply] at ht; exact ht.trans hanti.1⟩
      left_inv := fun π ↦ Subtype.ext (benderKnuthEquiv.symm_apply_apply π.val)
      right_inv := fun l ↦ Subtype.ext (benderKnuthEquiv.apply_symm_apply l.val) }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma coeff_coeff_mul_invOfUnit_stanley {R : Type*} [CommRing R] (F : (R⟦X⟧)⟦X⟧)
    {i m : ℕ} (him : i ≤ m) (j : ℕ) :
    coeff i (coeff j (F * invOfUnit (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) 1)) =
      coeff i (coeff j F) := by
  let u := invOfUnit (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) 1
  have hmem0 : (j, 0) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (Nat.add_zero j)
  rw [coeff_mul, map_sum, ← Finset.add_sum_erase _ _ hmem0]
  have h0 : coeff 0 u = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]; simp
  have hrest : ∑ x ∈ (Finset.antidiagonal j).erase (j, 0),
      coeff i (coeff x.1 F * coeff x.2 u) = 0 := Finset.sum_eq_zero fun ⟨a, b⟩ hx ↦ by
    obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hx; rw [Finset.mem_antidiagonal] at hsum
    have hb1 : 1 ≤ b := by by_contra! hb0; exact hne (Prod.ext (by omega) (by omega))
    have hcu : coeff b u = (X : R⟦X⟧) ^ ((m + 1) * b) := by
      dsimp only [u]; rw [invOfUnit_one_sub_C_X_pow_mul_X, coeff_mk]
    rw [hcu]
    exact (X_pow_dvd_iff.mp (dvd_mul_left ((X : R⟦X⟧) ^ ((m + 1) * b)) (coeff a F))) i
      ((Nat.lt_succ_of_le him).trans_le (Nat.le_mul_of_pos_right (m + 1) hb1))
  rw [hrest, add_zero]; dsimp only; rw [h0, mul_one]

private lemma coeff_coeff_mul_stanleyFactor {R : Type*} [CommRing R] (F : (R⟦X⟧)⟦X⟧)
    {i m : ℕ} (him : i ≤ m) (j : ℕ) :
    coeff i (coeff j (F * stanleyFactor R m)) = coeff i (coeff j F) := by
  rw [stanleyFactor_def]
  suffices ∀ k : ℕ, coeff i (coeff j (F * (invOfUnit (1 - C ((X : R⟦X⟧) ^ (m + 1)) * X) 1) ^ k))
      = coeff i (coeff j F) from this (m + 1)
  intro k; induction k generalizing F with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, ih (_ * _), coeff_coeff_mul_invOfUnit_stanley F him j]

private lemma coeff_coeff_prod_stanleyFactor_of_subset {R : Type*} [CommRing R] {i : ℕ}
    {s : Finset ℕ} (hs : Finset.range i ⊆ s) (j : ℕ) :
    coeff i (coeff j (∏ m ∈ s, stanleyFactor R m)) =
      coeff i (coeff j (traceGeneratingSeries R)) := by
  classical
  have hsplit : ∏ m ∈ s, stanleyFactor R m =
      (∏ m ∈ Finset.range i, stanleyFactor R m) * ∏ m ∈ s \ Finset.range i, stanleyFactor R m := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hs]
  have hkill : ∀ (t : Finset ℕ) (F : (R⟦X⟧)⟦X⟧), (∀ m ∈ t, i ≤ m) →
      coeff i (coeff j (F * ∏ m ∈ t, stanleyFactor R m)) = coeff i (coeff j F) := fun t ↦ by
    induction t using Finset.induction with
    | empty => intro F _; rw [Finset.prod_empty, mul_one]
    | insert a t hat ih =>
      intro F ht
      rw [Finset.prod_insert hat, ← mul_assoc, ih _ (fun m hm ↦ ht m (Finset.mem_insert_of_mem hm)),
        coeff_coeff_mul_stanleyFactor F (ht a (Finset.mem_insert_self a t)) j]
  rw [hsplit, hkill (s \ Finset.range i) _ fun m hm ↦ by
    have hnot := (Finset.mem_sdiff.mp hm).2; rw [Finset.mem_range] at hnot; omega,
    ← coeff_coeff_traceGeneratingSeries_eq_prod R le_rfl]

open scoped PowerSeries.WithPiTopology in
/-- **Stanley's infinite-product trace identity (`HasProd` form)**: over any topological
commutative ring $R$, in `PowerSeries.WithPiTopology` on
$(R\llbracket X \rrbracket)\llbracket X \rrbracket$, the infinite product
$\prod_{m \ge 0} (1 - a x^{m + 1})^{-(m + 1)}$ converges to
`PlanePartition.traceGeneratingSeries R`. -/
theorem hasProd_stanleyFactor (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (stanleyFactor R) (traceGeneratingSeries R) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro j
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro i
  exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
    ⟨Finset.range i, fun s hs ↦ (coeff_coeff_prod_stanleyFactor_of_subset hs j).symm⟩)

open scoped PowerSeries.WithPiTopology in
/-- **Stanley's infinite-product trace identity (`tprod` form)**: over any Hausdorff topological
commutative ring $R$ (in particular $R$ with the discrete topology),
$\prod'_{m : \mathbb{N}} (1 - a x^{m + 1})^{-(m + 1)} = \mathrm{traceGeneratingSeries}(R)$. -/
theorem tprod_stanleyFactor (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' m : ℕ, stanleyFactor R m) = traceGeneratingSeries R :=
  (hasProd_stanleyFactor R).tprod_eq

/-! ### Specialization at $a = 1$ recovering MacMahon's plane partition series -/

/-- **Specialization of Stanley's trace series at $a = 1$ (coefficient form)**: over any commutative
ring $R$, summing the $(x^i, a^j)$-coefficients of `traceGeneratingSeries R` over $0 \le j \le i$
recovers the $x^i$-coefficient of MacMahon's `PlanePartition.generatingSeries R`. -/
theorem sum_range_coeff_coeff_traceGeneratingSeries (R : Type*) [CommRing R] (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), coeff i (coeff j (traceGeneratingSeries R)) =
      coeff i (generatingSeries R) := by
  simp_rw [coeff_coeff_traceGeneratingSeries, coeff_generatingSeries, ← Nat.cast_sum,
    sum_range_natCard_volume_and_trace]

open scoped PowerSeries.WithPiTopology in
/-- **Specialization of Stanley's trace series at $a = 1$ (`HasSum` form)**: over any topological
commutative ring $R$, in `PowerSeries.WithPiTopology` on $R\llbracket X \rrbracket$, summing all
$a^j$-coefficients of `traceGeneratingSeries R` converges to `PlanePartition.generatingSeries R`. -/
theorem hasSum_coeff_traceGeneratingSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun j : ℕ ↦ coeff j (traceGeneratingSeries R)) (generatingSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro i; rw [HasSum]
  refine tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨Finset.range (i + 1), fun s hs ↦ ?_⟩)
  rw [← sum_range_coeff_coeff_traceGeneratingSeries R i]
  refine Finset.sum_subset hs fun j _ hjnot ↦ ?_
  rw [Finset.mem_range] at hjnot; exact coeff_coeff_traceGeneratingSeries_eq_zero_of_lt R (by omega)

open scoped PowerSeries.WithPiTopology in
/-- **Specialization of Stanley's trace series at $a = 1$ (`tsum` form)**: over any Hausdorff
topological commutative ring $R$,
$\sum'_{j : \mathbb{N}} [a^j]\,\mathrm{traceGeneratingSeries}(R) = \mathrm{generatingSeries}(R)$. -/
theorem tsum_coeff_traceGeneratingSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' j : ℕ, coeff j (traceGeneratingSeries R)) = generatingSeries R :=
  (hasSum_coeff_traceGeneratingSeries R).tsum_eq
end PowerSeriesAPI
end PlanePartition
