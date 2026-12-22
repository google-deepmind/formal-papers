module

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.FinsetUnion
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ENat.Lattice

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Matroid Coloring Extensions, Edmonds' Formula, Seymour's Theorem, and Cooperative Coloring

This module extends the canonical matroid coloring and graph arboricity APIs in
`PaperLib.Combinatorics.MatroidColoring.ListColoring` and
`PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic` with:

1. Additional basic `Matroid.Colorable` and `Matroid.chromaticNumber` lemmas
   (`Matroid.colorable_iff_exists_pairwiseDisjoint_indep`, `Matroid.Colorable.restrict`,
   `Matroid.le_chromaticNumber_iff_colorable`, `Matroid.chromaticNumber_ne_top_iff`,
   `Matroid.chromaticNumber_eq_top_iff_not_loopless`, `Matroid.chromaticNumber_restrict_le`,
   `Matroid.chromaticNumber_zero_iff`).
2. Edmonds' chromatic-number bounds and min--max ceiling formula
   (`Matroid.chromaticNumber_le_iff_forall_ncard_le_mul_rk`,
   `Matroid.chromaticNumber_le_iff_forall_inv_mul_le_rk`,
   `Matroid.chromaticNumber_eq_sSup_ceil_div_rk`,
   `Matroid.exists_isGreatest_ceil_div_rk_eq_chromaticNumber`).
3. Seymour's matroid list-coloring theorem (Seymour, 1998) on `Matroid.IsChoosable` and
   `Matroid.listChromaticNumber` (`Matroid.Colorable.isChoosable`,
   `Matroid.Colorable.isListColorable_of_le`, `Matroid.le_listChromaticNumber_iff_isChoosable`,
   `Matroid.listChromaticNumber_eq_chromaticNumber`).
4. Cooperative coloring of matroid systems and equivalence with `Matroid.finUnion` independence
   (Aharoni--Holzman--Howard--Sprüssel, 2015: `Matroid.IsCooperativeColoring`,
   `Matroid.HasCooperativeColoring`, `Matroid.HasCooperativeColoring.compEquiv`,
   `Matroid.hasCooperativeColoring_comp_equiv_iff`,
   `Matroid.hasCooperativeColoring_iff_finUnion_indep`).
5. Graphic cycle-matroid bridges to edge-forest decompositions and
   `PaperLib.SimpleGraph.arboricity`
   (`SimpleGraph.loopless_cycleMatroid_ofSimpleGraph`, `SimpleGraph.EdgeForestColorable`,
   `SimpleGraph.cycleMatroid_colorable_iff_exists_acyclic_edgePartition`,
   `SimpleGraph.cycleMatroid_colorable_iff_edgeForestColorable`,
   `SimpleGraph.arboricity_le_iff_edgeForestColorable`,
   `SimpleGraph.arboricity_le_iff_cycleMatroid_colorable`,
   `SimpleGraph.chromaticNumber_cycleMatroid_eq_arboricity`), plus concrete witnesses.

## References

* Tomasz Bartnicki, Sebastian Czerwiński, Jarosław Grytczuk, Zofia Miechowicz, *Cooperative
  coloring of matroids*, arXiv:2303.08776 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped BigOperators SimpleGraph

namespace Matroid

/-! ### 1. Basic `Colorable` and `chromaticNumber` Extensions -/

section ColoringBasic

variable {α : Type*} {M : Matroid α}

/-- A matroid `M` is `k`-colorable iff `M.E` is the union of `k` pairwise disjoint independent
sets of `M`. -/
theorem colorable_iff_exists_pairwiseDisjoint_indep (M : Matroid α) (k : ℕ) :
    M.Colorable k ↔
      ∃ Is : Fin k → Set α,
        (∀ i : Fin k, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E := by
  refine ⟨fun h ↦ ?_, fun ⟨Is, hIs, _, hcov⟩ ↦ (colorable_iff).mpr ⟨Is, hIs, hcov⟩⟩
  obtain ⟨c, hc⟩ := (colorable_iff_exists_isColoring_coe M k).mp h
  refine ⟨fun i ↦ {e : α | ∃ he : e ∈ M.E, c ⟨e, he⟩ = i}, hc, fun i j hij ↦ ?_, ?_⟩
  · refine disjoint_left.mpr fun e ⟨_, hei⟩ ⟨_, hej⟩ ↦ hij ?_
    rw [← hei, ← hej]
  · ext e
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c ⟨e, he⟩, he, rfl⟩⟩

/-- Restriction to a subset `R ⊆ M.E` preserves `Colorable`. -/
theorem Colorable.restrict {R : Set α} (hR : R ⊆ M.E) {k : ℕ} (h : M.Colorable k) :
    (M ↾ R).Colorable k := by
  obtain ⟨Is, hIs, hcov⟩ := h
  refine ⟨fun i ↦ Is i ∩ R, fun i ↦ restrict_indep_iff.mpr ⟨(hIs i).subset inter_subset_left,
    inter_subset_right⟩, ?_⟩
  rw [← iUnion_inter, hcov, restrict_ground_eq, inter_eq_right.mpr hR]

/-- `k ≤ M.chromaticNumber` iff every `m` with `M.Colorable m` satisfies `k ≤ m`. -/
theorem le_chromaticNumber_iff_colorable {M : Matroid α} {k : ℕ} :
    (k : ℕ∞) ≤ M.chromaticNumber ↔ ∀ m, M.Colorable m → k ≤ m := by
  simp only [chromaticNumber_def, le_iInf_iff, Set.mem_ofPred, Nat.cast_le]

/-- `M.chromaticNumber ≠ ⊤` iff `M` is `k`-colorable for some `k : ℕ`. -/
theorem chromaticNumber_ne_top_iff {M : Matroid α} :
    M.chromaticNumber ≠ ⊤ ↔ ∃ k : ℕ, M.Colorable k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    exact ⟨k, (chromaticNumber_le_iff_colorable M).mp (le_of_eq hk.symm)⟩
  · exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) hk.chromaticNumber_le

/-- A finite matroid has chromatic number `⊤` iff it is not loopless. -/
theorem chromaticNumber_eq_top_iff_not_loopless (M : Matroid α) [M.Finite] :
    M.chromaticNumber = ⊤ ↔ ¬ M.Loopless := by
  rw [← not_iff_not, not_not]
  exact chromaticNumber_ne_top_iff_loopless M

/-- Restricting to a subset `R ⊆ M.E` does not increase `chromaticNumber`. -/
theorem chromaticNumber_restrict_le {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).chromaticNumber ≤ M.chromaticNumber := by
  refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
  exact ((hn : M.Colorable n).restrict hR).chromaticNumber_le

/-- A matroid has chromatic number `0` iff its ground set is empty. -/
@[simp] theorem chromaticNumber_zero_iff (M : Matroid α) :
    M.chromaticNumber = 0 ↔ M.E = ∅ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, chromaticNumber_le_iff_colorable, colorable_zero_iff]

end ColoringBasic

/-! ### 2. Edmonds' Colorability Criterion and Min–Max Formula -/

section EdmondsChromatic

variable {α : Type*}

/-- **Edmonds' Chromatic Number Bound (`ℕ`-multiplicative form)**: for a finite matroid `M` and
`k : ℕ`, `M.chromaticNumber ≤ k` if and only if `X.ncard ≤ k * M.rk X` for all `X ⊆ M.E`. -/
theorem chromaticNumber_le_iff_forall_ncard_le_mul_rk (M : Matroid α) [M.Finite] (k : ℕ) :
    M.chromaticNumber ≤ (k : ℕ∞) ↔ ∀ X ⊆ M.E, X.ncard ≤ k * M.rk X := by
  rw [chromaticNumber_le_iff_colorable, colorable_iff_forall_ncard_le_mul_rk]

/-- **Edmonds' Fractional Criterion**: for a finite matroid `M` and `0 < k`, `M.chromaticNumber ≤ k`
if and only if every `X ⊆ M.E` satisfies `(1 / k) * |X| ≤ r(X)`. -/
theorem chromaticNumber_le_iff_forall_inv_mul_le_rk (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 0 < k) :
    M.chromaticNumber ≤ (k : ℕ∞) ↔
      ∀ X ⊆ M.E, (1 / (k : ℝ)) * (X.ncard : ℝ) ≤ (M.rk X : ℝ) := by
  rw [chromaticNumber_le_iff_forall_ncard_le_mul_rk]
  refine forall₂_congr fun X _ ↦ ?_
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [one_div, inv_mul_le_iff₀ hkpos]
  exact_mod_cast Iff.rfl

private lemma rk_pos_of_loopless_nonempty {M : Matroid α} [M.Loopless] [M.Finite]
    {A : Set α} (hAE : A ⊆ M.E) (hAne : A.Nonempty) : 0 < M.rk A := by
  obtain ⟨a, ha⟩ := hAne
  have haind : M.Indep ({a} : Set α) := (M.isNonloop_of_loopless (hAE ha)).indep
  have hrk1 : M.rk {a} = 1 := by rw [haind.rk_eq_ncard, ncard_singleton]
  have hle : M.rk {a} ≤ M.rk A := M.rk_mono (singleton_subset_iff.mpr ha)
  omega

/-- **Edmonds' Min–Max Formula**: for any finite loopless matroid `M`,
`M.chromaticNumber = sSup {Nat.ceil (|A| / r(A)) | ∅ ≠ A ⊆ M.E}` (taking `0` when `M.E = ∅`). -/
theorem chromaticNumber_eq_sSup_ceil_div_rk (M : Matroid α) [M.Finite] [M.Loopless] :
    M.chromaticNumber =
      ((sSup ((fun A : Set α ↦ Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ))) ''
        {A : Set α | A ⊆ M.E ∧ A.Nonempty}) : ℕ) : ℕ∞) := by
  let S : Set ℕ := (fun A : Set α ↦ Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ))) ''
    {A : Set α | A ⊆ M.E ∧ A.Nonempty}
  by_cases hE : M.E = ∅
  · have hS : S = ∅ := by
      ext m
      simp only [S, mem_image, mem_ofPred_eq, hE, subset_empty_iff, mem_empty_iff_false, iff_false]
      rintro ⟨A, ⟨rfl, hne⟩, -⟩
      exact hne.ne_empty rfl
    have hS_eq : sSup S = 0 := by rw [hS, sSup_empty, Nat.bot_eq_zero]
    change M.chromaticNumber = ((sSup S : ℕ) : ℕ∞)
    rw [(chromaticNumber_zero_iff M).mpr hE, hS_eq, Nat.cast_zero]
  · have hEne : M.E.Nonempty := ne_empty_iff_nonempty.mp hE
    have hSne : S.Nonempty := ⟨_, M.E, ⟨Subset.rfl, hEne⟩, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨M.E.ncard, ?_⟩
      rintro m ⟨A, ⟨hAE, hAne⟩, rfl⟩
      rw [Nat.ceil_le]
      have hrk : 0 < M.rk A := rk_pos_of_loopless_nonempty hAE hAne
      have hrkr : (1 : ℝ) ≤ (M.rk A : ℝ) := by exact_mod_cast hrk
      have hcard : (A.ncard : ℝ) ≤ (M.E.ncard : ℝ) := by
        exact_mod_cast ncard_le_ncard hAE M.ground_finite
      calc
        (A.ncard : ℝ) / (M.rk A : ℝ) ≤ (A.ncard : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hrkr
        _ = (A.ncard : ℝ) := div_one _
        _ ≤ (M.E.ncard : ℝ) := hcard
    have hle : ∀ m : ℕ, M.Colorable m ↔ sSup S ≤ m := fun m ↦ by
      rw [csSup_le_iff hS_bdd hSne]
      rw [colorable_iff_forall_ncard_le_mul_rk]
      constructor
      · intro h b hb
        obtain ⟨X, ⟨hXE, hXne⟩, rfl⟩ := hb
        have hrkpos : (0 : ℝ) < (M.rk X : ℝ) :=
          Nat.cast_pos.mpr (rk_pos_of_loopless_nonempty hXE hXne)
        rw [Nat.ceil_le, div_le_iff₀ hrkpos]
        exact_mod_cast h X hXE
      · intro h X hXE
        by_cases hXne : X.Nonempty
        · have hrkpos : (0 : ℝ) < (M.rk X : ℝ) :=
            Nat.cast_pos.mpr (rk_pos_of_loopless_nonempty hXE hXne)
          have hmem := Nat.ceil_le.mp (h _ ⟨X, ⟨hXE, hXne⟩, rfl⟩)
          rw [div_le_iff₀ hrkpos] at hmem
          exact_mod_cast hmem
        · rw [not_nonempty_iff_eq_empty.mp hXne, ncard_empty]
          exact Nat.zero_le _
    have hcol : M.Colorable (sSup S) := (hle (sSup S)).mpr le_rfl
    refine le_antisymm hcol.chromaticNumber_le ?_
    rw [le_chromaticNumber_iff_colorable]
    exact fun m hm ↦ (hle m).mp hm

/-- Attainment (`IsGreatest`) form of Edmonds' min--max formula on any nonempty finite loopless
matroid `M`. -/
theorem exists_isGreatest_ceil_div_rk_eq_chromaticNumber (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) :
    ∃ (k : ℕ) (A : Set α),
      A ⊆ M.E ∧ A.Nonempty ∧
      M.chromaticNumber = (k : ℕ∞) ∧
      k = Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ)) ∧
      ∀ B ⊆ M.E, B.Nonempty → Nat.ceil ((B.ncard : ℝ) / (M.rk B : ℝ)) ≤ k := by
  let S : Set ℕ := (fun A : Set α ↦ Nat.ceil ((A.ncard : ℝ) / (M.rk A : ℝ))) ''
    {A : Set α | A ⊆ M.E ∧ A.Nonempty}
  have hSfin : S.Finite :=
    ((M.ground_finite.powerset).subset fun A (hA : A ∈ {A | A ⊆ M.E ∧ A.Nonempty}) ↦ hA.1).image _
  have hSne : S.Nonempty := ⟨_, M.E, ⟨Subset.rfl, hE⟩, rfl⟩
  have hmax : sSup S ∈ S := Nat.sSup_mem hSne hSfin.bddAbove
  obtain ⟨A, ⟨hAE, hAne⟩, hAeq⟩ := hmax
  refine ⟨sSup S, A, hAE, hAne, chromaticNumber_eq_sSup_ceil_div_rk M, hAeq.symm, ?_⟩
  intro B hBE hBne
  exact le_csSup hSfin.bddAbove ⟨B, ⟨hBE, hBne⟩, rfl⟩

end EdmondsChromatic

/-! ### 3. Seymour's List-Coloring Theorem and Cooperative Coloring of Matroid Systems -/

section ListAndCooperativeColoring

variable {α : Type*}

private lemma sum_filter_mem_fin_eq_card {t k : ℕ} {X : Finset α} {S : Finset ℕ}
    (eqv : S ≃ Fin t) {L : α → Finset ℕ}
    (hsub : ∀ e ∈ X, L e ⊆ S) (hL : ∀ e ∈ X, (L e).card = k) :
    ∑ i : Fin t, ((X.filter (fun e ↦ (eqv.symm i).val ∈ L e) : Finset α) : Set α).ncard =
      k * (X : Set α).ncard := by
  classical
  have h1 : ∀ i : Fin t,
      ((X.filter (fun e ↦ (eqv.symm i).val ∈ L e) : Finset α) : Set α).ncard =
        ∑ e ∈ X, if (eqv.symm i).val ∈ L e then 1 else 0 := fun i ↦ by
    rw [Set.ncard_coe_finset, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc
    ∑ e ∈ X, ∑ i : Fin t, (if (eqv.symm i).val ∈ L e then 1 else 0)
        = ∑ e ∈ X, (L e).card := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.card_filter]
          refine Finset.card_bij
            (fun i _ ↦ (eqv.symm i).val)
            (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
            (fun i j _ _ hij ↦ eqv.symm.injective (Subtype.ext hij))
            (fun x hx ↦ ?_)
          exact ⟨eqv ⟨x, hsub e he hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩,
            by simp⟩
    _ = ∑ _e ∈ X, k := Finset.sum_congr rfl hL
    _ = k * (X : Set α).ncard := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_coe_finset]

/-- **Seymour's Matroid List-Coloring Theorem** (Seymour, 1998): every finite `k`-colorable matroid
is `k`-choosable (`M.IsChoosable k`). -/
theorem Colorable.isChoosable {M : Matroid α} [M.Finite] {k : ℕ} (h : M.Colorable k) :
    M.IsChoosable k := by
  classical
  rw [isChoosable_iff]
  intro L hL
  rcases eq_or_ne M.E ∅ with hE | hEne
  · refine ⟨fun _ ↦ 0, fun _ he ↦ False.elim (notMem_empty _ (hE ▸ he)), fun g ↦ ?_⟩
    have hemp : {e ∈ M.E | (0 : ℕ) = g} = ∅ := by ext e; simp [hE]
    rw [hemp]
    exact M.empty_indep
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (hEne (M.colorable_zero_iff.mp h)).elim
    · let S : Finset ℕ := M.ground_finite.toFinset.biUnion L
      let eqv : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
      let Ei : Fin S.card → Set α := fun i ↦ {e ∈ M.E | (eqv.symm i).val ∈ L e}
      let Mi : Fin S.card → Matroid α := fun i ↦ M ↾ Ei i
      have _ : ∀ i, (Mi i).Finite := fun i ↦
        restrict_finite (M.ground_finite.subset fun _ hx ↦ hx.1)
      have hUi_ground : (⋃ i : Fin S.card, (Mi i).E) = M.E := by
        ext e
        simp only [Mi, Ei, restrict_ground_eq, mem_iUnion, mem_ofPred_eq]
        refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hL e he]; exact hk)
        have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨e, M.ground_finite.mem_toFinset.mpr he, hx⟩
        exact ⟨eqv ⟨x, hxS⟩, he, by simpa using hx⟩
      let U : Matroid α := Matroid.finUnion Mi
      obtain ⟨X, hXE, hUrk⟩ := Matroid.exists_finUnion_rk_eq Mi M.E
      rw [hUi_ground, inter_self] at hXE hUrk
      have hXfin : X.Finite := M.ground_finite.subset hXE
      let Xf : Finset α := hXfin.toFinset
      have hsum_card : ∑ i : Fin S.card, (X ∩ Ei i).ncard = k * X.ncard := by
        have heq1 : ∀ i : Fin S.card,
            X ∩ Ei i = ((Xf.filter (fun e ↦ (eqv.symm i).val ∈ L e) : Finset α) : Set α) := by
          intro i; ext e
          simp only [Xf, Ei, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨hx, _, hi⟩ ↦ ⟨hx, hi⟩, fun ⟨hx, hi⟩ ↦ ⟨hx, hXE hx, hi⟩⟩
        simp_rw [heq1]
        have hsub_L : ∀ e ∈ Xf, L e ⊆ S := fun e he ↦
          Finset.subset_biUnion_of_mem L (M.ground_finite.mem_toFinset.mpr
            (hXE (hXfin.mem_toFinset.mp he)))
        have hLx : ∀ e ∈ Xf, (L e).card = k := fun e he ↦
          hL e (hXE (hXfin.mem_toFinset.mp he))
        simpa only [Xf, hXfin.coe_toFinset] using sum_filter_mem_fin_eq_card eqv hsub_L hLx
      have hrk_i : ∀ i : Fin S.card, (X ∩ Ei i).ncard ≤ k * (Mi i).rk X := fun i ↦ by
        have hsub : X ∩ Ei i ⊆ M.E := inter_subset_right.trans fun _ hx ↦ hx.1
        have hcrit := (colorable_iff_forall_ncard_le_mul_rk M k).mp h (X ∩ Ei i) hsub
        have hrk_eq : (Mi i).rk X = M.rk (X ∩ Ei i) := restrict_rk_eq' M (Ei i) X
        rwa [hrk_eq]
      have hsum_rk : ∑ i : Fin S.card, (X ∩ Ei i).ncard ≤ k * ∑ i : Fin S.card, (Mi i).rk X := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hrk_i i
      have hX_le : X.ncard ≤ ∑ i : Fin S.card, (Mi i).rk X :=
        Nat.le_of_mul_le_mul_left (hsum_card ▸ hsum_rk) hk
      have hE_le : M.E.ncard ≤ U.rk M.E := by
        have hsplit := ncard_sdiff_add_ncard_of_subset hXE M.ground_finite
        change U.rk M.E = (∑ i : Fin S.card, (Mi i).rk X) + (M.E \ X).ncard at hUrk
        omega
      obtain ⟨B, hB⟩ := U.exists_isBasis' M.E
      have hB_eq : B = M.E :=
        eq_of_subset_of_ncard_le hB.subset (hB.rk_eq_ncard ▸ hE_le) M.ground_finite
      have hU_indep : U.Indep M.E := hB_eq ▸ hB.indep
      obtain ⟨As, hAs, -, hUnion⟩ := (Matroid.finUnion_indep_iff_pairwiseDisjoint Mi).mp hU_indep
      let c : α → ℕ := fun e ↦
        if he : e ∈ M.E then (eqv.symm (Classical.choose (mem_iUnion.mp (hUnion ▸ he)))).val else 0
      refine ⟨c, fun e he ↦ ?_, fun g ↦ ?_⟩
      · simp only [c, dite_eq_left he]
        let i := Classical.choose (mem_iUnion.mp (hUnion ▸ he))
        have hi : e ∈ As i := Classical.choose_spec (mem_iUnion.mp (hUnion ▸ he))
        exact ((restrict_indep_iff.mp (hAs i)).2 hi).2
      · by_cases hg : g ∈ S
        · let i : Fin S.card := eqv ⟨g, hg⟩
          refine (restrict_indep_iff.mp (hAs i)).1.subset fun e ⟨he, hce⟩ ↦ ?_
          simp only [c, dite_eq_left he] at hce
          let j := Classical.choose (mem_iUnion.mp (hUnion ▸ he))
          have hj : e ∈ As j := Classical.choose_spec (mem_iUnion.mp (hUnion ▸ he))
          have hji : j = i := eqv.symm.injective (Subtype.ext (by
            simpa [i, eqv.symm_apply_apply] using hce))
          rwa [hji] at hj
        · have hemp : {e ∈ M.E | c e = g} = ∅ := by
            ext e
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨he, hce⟩
            simp only [c, dite_eq_left he] at hce
            exact hg (hce ▸ (eqv.symm _).property)
          rw [hemp]
          exact M.empty_indep

/-- **Seymour's Matroid List-Coloring Theorem (Arbitrary-Palette Form)**: every finite `k`-colorable
matroid `M` admits an `L`-list coloring for every assignment `L : α → Finset γ` into a nonempty
type `γ` with `k ≤ (L e).card` on `M.E`. -/
theorem Colorable.isListColorable_of_le {M : Matroid α} [M.Finite] {γ : Type*} [Nonempty γ]
    {k : ℕ} (h : M.Colorable k) {L : α → Finset γ} (hL : ∀ e ∈ M.E, k ≤ (L e).card) :
    M.IsListColorable L :=
  h.isChoosable.isListColorable_of_le hL

/-- `k ≤ M.listChromaticNumber` iff every `m` with `M.IsChoosable m` satisfies `k ≤ m`. -/
theorem le_listChromaticNumber_iff_isChoosable {M : Matroid α} {k : ℕ} :
    (k : ℕ∞) ≤ M.listChromaticNumber ↔ ∀ m, M.IsChoosable m → k ≤ m := by
  simp only [listChromaticNumber_def, le_iInf_iff, Set.mem_ofPred, Nat.cast_le]

/-- **Seymour's Theorem (Equality of List Chromatic and Chromatic Numbers)** (Seymour, 1998):
every finite matroid `M` satisfies `M.listChromaticNumber = M.chromaticNumber`. -/
theorem listChromaticNumber_eq_chromaticNumber (M : Matroid α) [M.Finite] :
    M.listChromaticNumber = M.chromaticNumber := by
  refine le_antisymm ?_ (chromaticNumber_le_listChromaticNumber M)
  rw [chromaticNumber_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
  exact (hn : M.Colorable n).isChoosable.listChromaticNumber_le


/-- A map `f : E → C` is a **cooperative coloring** of a `C`-indexed matroid system `M` on `E` if
for every color `c : C`, the color class `{e ∈ E | f e = c}` is independent in `M c`
(Aharoni--Holzman--Howard--Sprüssel, 2015). -/
def IsCooperativeColoring {C : Type*} (M : C → Matroid α) (E : Set α) (f : E → C) : Prop :=
  ∀ c : C, (M c).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = c}

lemma isCooperativeColoring_def {C : Type*} (M : C → Matroid α) (E : Set α) (f : E → C) :
    IsCooperativeColoring M E f ↔
      ∀ c : C, (M c).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = c} :=
  Iff.rfl

@[simp, grind =]
lemma isCooperativeColoring_iff {C : Type*} (M : C → Matroid α) (E : Set α) (f : E → C) :
    IsCooperativeColoring M E f ↔
      ∀ c : C, (M c).Indep {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = c} :=
  Iff.rfl

/-- A `C`-indexed system `M : C → Matroid α` has a **cooperative coloring** on `E` if there exists
`f : E → C` satisfying `IsCooperativeColoring M E f`. -/
def HasCooperativeColoring {C : Type*} (M : C → Matroid α) (E : Set α) : Prop :=
  ∃ f : E → C, IsCooperativeColoring M E f

lemma hasCooperativeColoring_def {C : Type*} (M : C → Matroid α) (E : Set α) :
    HasCooperativeColoring M E ↔ ∃ f : E → C, IsCooperativeColoring M E f :=
  Iff.rfl

@[simp, grind =]
lemma hasCooperativeColoring_iff {C : Type*} (M : C → Matroid α) (E : Set α) :
    HasCooperativeColoring M E ↔ ∃ f : E → C, IsCooperativeColoring M E f :=
  Iff.rfl

/-- Reindexing colors along an equivalence `e : D ≃ C` preserves `HasCooperativeColoring`. -/
theorem HasCooperativeColoring.compEquiv {C D : Type*} {M : C → Matroid α} {E : Set α}
    (h : HasCooperativeColoring M E) (e : D ≃ C) :
    HasCooperativeColoring (fun d ↦ M (e d)) E := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x ↦ e.symm (f x), fun d ↦ (hf (e d)).subset fun x ⟨hx, hxd⟩ ↦ ⟨hx, ?_⟩⟩
  exact (e.symm_apply_eq.mp hxd)

/-- Equivalence invariance of `HasCooperativeColoring` along `e : D ≃ C`. -/
theorem hasCooperativeColoring_comp_equiv_iff {C D : Type*} (M : C → Matroid α) (E : Set α)
    (e : D ≃ C) :
    HasCooperativeColoring (fun d ↦ M (e d)) E ↔ HasCooperativeColoring M E := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compEquiv e⟩
  have h' := h.compEquiv e.symm
  simpa only [Equiv.apply_symm_apply] using h'

/-- Cooperative colorability of a finite matroid system `M : Fin t → Matroid α` on `E` holds if
and only if `E` is independent in the heterogeneous matroid union `Matroid.finUnion M`. -/
theorem hasCooperativeColoring_iff_finUnion_indep {t : ℕ} (M : Fin t → Matroid α)
    [∀ i, (M i).Finite] {E : Set α} :
    HasCooperativeColoring M E ↔ (finUnion M).Indep E := by
  classical
  rw [finUnion_indep_iff, hasCooperativeColoring_def]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i ↦ {e : α | ∃ h : e ∈ E, f ⟨e, h⟩ = i}, hf, ?_⟩
    ext e
    simp only [mem_iUnion]
    exact ⟨fun h ↦ ⟨f ⟨e, h⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  · rintro ⟨Is, hIs, hcov⟩
    have hmem : ∀ e : E, ∃ i : Fin t, e.val ∈ Is i := fun e ↦
      mem_iUnion.mp (hcov ▸ e.property)
    refine ⟨fun e ↦ Classical.choose (hmem e), fun i ↦ (hIs i).subset fun e ⟨he, hfe⟩ ↦ ?_⟩
    have heI : e ∈ Is (Classical.choose (hmem ⟨e, he⟩)) :=
      Classical.choose_spec (hmem ⟨e, he⟩)
    change Classical.choose (hmem ⟨e, he⟩) = i at hfe
    rwa [hfe] at heI

end ListAndCooperativeColoring

end Matroid

/-! ### 4. Graphic Cycle Matroid and Graph Arboricity -/

namespace SimpleGraph

open Matroid PaperLib.SimpleGraph

section GraphicSpecialization

variable {V : Type*}

/-- The cycle matroid of `Graph.ofSimpleGraph G` is always loopless for any `SimpleGraph V`. -/
theorem loopless_cycleMatroid_ofSimpleGraph (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).cycleMatroid.Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e _ hl
  rw [Graph.cycleMatroid_isLoop_iff_exists_isLoopAt] at hl
  obtain ⟨x, hx⟩ := hl
  have hlink : (Graph.ofSimpleGraph G).IsLink e x x := Graph.isLink_self_iff.mpr hx
  rw [Graph.ofSimpleGraph_isLink] at hlink
  have hadj : G.Adj x x := G.mem_edgeSet.mp (hlink.1 ▸ hlink.2)
  exact G.loopless.irrefl x hadj

private lemma restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet {G : SimpleGraph V}
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict A = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, edgeSet_fromEdgeSet_of_subset hA]
  exact ⟨fun ⟨heA, he_eq, _⟩ ↦ ⟨he_eq, heA⟩, fun ⟨he_eq, heA⟩ ↦ ⟨heA, he_eq, hA heA⟩⟩

/-- A simple graph `G` is `k`-edge-forest colorable if `G` decomposes into `k` pairwise
edge-disjoint acyclic spanning subgraphs (forests). -/
def EdgeForestColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)

lemma edgeForestColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.EdgeForestColorable k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := Iff.rfl

@[simp, grind =]
lemma edgeForestColorable_iff (G : SimpleGraph V) (k : ℕ) :
    G.EdgeForestColorable k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := Iff.rfl

/-- Proper `k`-colorability of the cycle matroid of `G` coincides with partitioning `G` into `k`
pairwise edge-disjoint acyclic spanning subgraphs (forests). -/
theorem cycleMatroid_colorable_iff_exists_acyclic_edgePartition (G : SimpleGraph V) (k : ℕ) :
    (Graph.ofSimpleGraph G).cycleMatroid.Colorable k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  rw [Matroid.colorable_iff_exists_pairwiseDisjoint_indep, Graph.cycleMatroid_ground,
    Graph.edgeSet_ofSimpleGraph]
  constructor
  · rintro ⟨Is, hIs, hdisj, hUnion⟩
    refine ⟨fun i ↦ SimpleGraph.fromEdgeSet (Is i), ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hsub, hFor⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      rw [Graph.edgeSet_ofSimpleGraph] at hsub
      rw [restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet hsub,
        Graph.isForest_ofSimpleGraph_iff] at hFor
      exact hFor
    · intro i u v huv
      obtain ⟨hsub, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      rw [Graph.edgeSet_ofSimpleGraph] at hsub
      exact G.mem_edgeSet.mp (hsub ((fromEdgeSet_adj (Is i)).mp huv).1)
    · apply edgeSet_injective
      rw [edgeSet_iSup]
      refine (Set.iUnion_congr fun i ↦ ?_).trans hUnion
      obtain ⟨hsub, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      rw [Graph.edgeSet_ofSimpleGraph] at hsub
      exact edgeSet_fromEdgeSet_of_subset hsub
    · intro i j hij
      obtain ⟨hi, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs i)
      obtain ⟨hj, _⟩ := Graph.cycleMatroid_indep_iff.mp (hIs j)
      rw [Graph.edgeSet_ofSimpleGraph] at hi hj
      rw [edgeSet_fromEdgeSet_of_subset hi, edgeSet_fromEdgeSet_of_subset hj]
      exact hdisj hij
  · rintro ⟨F, hAcyc, hLe, hSup, hDisj⟩
    refine ⟨fun i ↦ (F i).edgeSet, fun i ↦ ?_, hDisj, ?_⟩
    · have hsub : (F i).edgeSet ⊆ G.edgeSet := edgeSet_mono (hLe i)
      rw [Graph.cycleMatroid_indep_iff, Graph.edgeSet_ofSimpleGraph,
        restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet hsub,
        Graph.isForest_ofSimpleGraph_iff, fromEdgeSet_edgeSet]
      exact ⟨hsub, hAcyc i⟩
    · rw [← edgeSet_iSup, hSup]

/-- The cycle matroid of `G` is `k`-colorable if and only if `G` is `k`-edge-forest colorable. -/
theorem cycleMatroid_colorable_iff_edgeForestColorable (G : SimpleGraph V) (k : ℕ) :
    (Graph.ofSimpleGraph G).cycleMatroid.Colorable k ↔ G.EdgeForestColorable k :=
  cycleMatroid_colorable_iff_exists_acyclic_edgePartition G k

/-- Monotonicity of `EdgeForestColorable` in the number of forests. -/
theorem EdgeForestColorable.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : G.EdgeForestColorable k) : G.EdgeForestColorable m := by
  rw [← cycleMatroid_colorable_iff_edgeForestColorable] at h ⊢
  exact h.mono hkm

/-- `arboricity G ≤ k` if and only if `G` decomposes into `k` pairwise edge-disjoint forests. -/
theorem arboricity_le_iff_edgeForestColorable [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔ G.EdgeForestColorable k :=
  PaperLib.SimpleGraph.arboricity_le_iff

/-- `arboricity G ≤ k` if and only if the cycle matroid of `G` is `k`-colorable. -/
theorem arboricity_le_iff_cycleMatroid_colorable [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔ (Graph.ofSimpleGraph G).cycleMatroid.Colorable k :=
  arboricity_le_iff_edgeForestColorable.trans
    (cycleMatroid_colorable_iff_edgeForestColorable G k).symm

/-- The chromatic number of the graphic cycle matroid of a finite simple graph `G` equals the
arboricity `(arboricity G : ℕ∞)` of `G`. -/
theorem chromaticNumber_cycleMatroid_eq_arboricity [Finite V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).cycleMatroid.chromaticNumber = (arboricity G : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [Matroid.chromaticNumber_le_iff_colorable, ← arboricity_le_iff_cycleMatroid_colorable]
  · rw [Matroid.le_chromaticNumber_iff]
    intro n hn
    exact Nat.cast_le.mpr (arboricity_le_iff_cycleMatroid_colorable.mpr hn)

end GraphicSpecialization

end SimpleGraph

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Matroid

section Witnesses

/-- Concrete positive witness on `K₄`: the cycle matroid `M(K₄)` has chromatic number `2` and list
chromatic number `2`, `K₄` has arboricity `2`, and `M(K₄)` is not `1`-colorable. -/
theorem exists_chromaticNumber_completeGraph_fin_four :
    let M : Matroid (Sym2 (Fin 4)) := (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).cycleMatroid
    M.chromaticNumber = 2 ∧ M.listChromaticNumber = 2 ∧
      PaperLib.SimpleGraph.arboricity (⊤ : SimpleGraph (Fin 4)) = 2 ∧ ¬ M.Colorable 1 := by
  intro M
  let F0 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun u v h ↦ by revert u v h; decide⟩
      loopless := ⟨fun u h ↦ by revert u h; decide⟩ }
  let F1 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun u v h ↦ by revert u v h; decide⟩
      loopless := ⟨fun u h ↦ by revert u h; decide⟩ }
  let _ : DecidableRel F0.Adj := fun u v ↦ inferInstanceAs (Decidable (_ ∨ _))
  let _ : DecidableRel F1.Adj := fun u v ↦ inferInstanceAs (Decidable (_ ∨ _))
  have hF0_conn : F0.Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin 4, F0.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (show F0.Adj 0 1 by decide).reachable
      · exact (show F0.Adj 0 1 by decide).reachable.trans (show F0.Adj 1 2 by decide).reachable
      · exact ((show F0.Adj 0 1 by decide).reachable.trans
          (show F0.Adj 1 2 by decide).reachable).trans (show F0.Adj 2 3 by decide).reachable
    exact (h0 u).symm.trans (h0 v)⟩
  have hF1_conn : F1.Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin 4, F1.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (show F1.Adj 0 3 by decide).reachable.trans (show F1.Adj 3 1 by decide).reachable
      · exact (show F1.Adj 0 2 by decide).reachable
      · exact (show F1.Adj 0 3 by decide).reachable
    exact (h0 u).symm.trans (h0 v)⟩
  have hF0_tree : F0.IsTree := (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hF0_conn, by
    rw [Nat.card_coe_set_eq, ← F0.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]
    have hcard : F0.edgeFinset.card = 3 := by decide
    omega⟩
  have hF1_tree : F1.IsTree := (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hF1_conn, by
    rw [Nat.card_coe_set_eq, ← F1.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]
    have hcard : F1.edgeFinset.card = 3 := by decide
    omega⟩
  have hcol2 : M.Colorable 2 := by
    rw [SimpleGraph.cycleMatroid_colorable_iff_exists_acyclic_edgePartition]
    refine ⟨![F0, F1], fun i ↦ ?_, fun i u v huv ↦ ?_, ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> [exact hF0_tree.isAcyclic; exact hF1_tree.isAcyclic]
    · fin_cases i <;> exact huv.ne
    · ext u v
      simp only [SimpleGraph.iSup_adj, SimpleGraph.top_adj, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases u <;> fin_cases v <;> decide
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← SimpleGraph.coe_edgeFinset]
        exact Finset.disjoint_coe.mpr (by decide)
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← SimpleGraph.coe_edgeFinset]
        exact Finset.disjoint_coe.mpr (by decide)
      · exact (hij rfl).elim
  have hnot1 : ¬ M.Colorable 1 := by
    rw [colorable_iff_forall_ncard_le_mul_rk]
    intro h
    have hE := h M.E Subset.rfl
    change M.E.ncard ≤ 1 * M.rk M.E at hE
    have he6 : M.E.ncard = 6 := by
      rw [show M.E = (⊤ : SimpleGraph (Fin 4)).edgeSet from
        (Graph.cycleMatroid_ground _).trans (Graph.edgeSet_ofSimpleGraph _),
        ← (⊤ : SimpleGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset]
      decide
    have hrk : M.rk M.E ≤ 4 := by
      rw [rk_ground, Graph.cycleMatroid_rank_eq, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
        Nat.card_fin]
      omega
    omega
  have hchi2 : M.chromaticNumber = 2 := by
    refine le_antisymm hcol2.chromaticNumber_le ?_
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, le_chromaticNumber_iff_colorable]
    intro m hm
    by_contra! hm2
    exact hnot1 (hm.mono (by omega : m ≤ 1))
  have harb2 : PaperLib.SimpleGraph.arboricity (⊤ : SimpleGraph (Fin 4)) = 2 := by
    have hEq :=
      (SimpleGraph.chromaticNumber_cycleMatroid_eq_arboricity (⊤ : SimpleGraph (Fin 4))).symm.trans
        hchi2
    exact_mod_cast hEq
  exact ⟨hchi2, (listChromaticNumber_eq_chromaticNumber M).trans hchi2, harb2, hnot1⟩

/-- Concrete negative witness on `K₅`: the cycle matroid `M(K₅)` is not `2`-colorable and `K₅` is
not `2`-edge-forest colorable. -/
theorem not_colorable_two_completeGraph_fin_five :
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).cycleMatroid.Colorable 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 5)).EdgeForestColorable 2 := by
  let K5 : SimpleGraph (Fin 5) := ⊤
  let G5 := Graph.ofSimpleGraph K5
  let M := G5.cycleMatroid
  have hnot : ¬ M.Colorable 2 := by
    rw [colorable_iff_forall_ncard_le_mul_rk]
    intro h
    have hE := h M.E Subset.rfl
    change M.E.ncard ≤ 2 * M.rk M.E at hE
    have he10 : M.E.ncard = 10 := by
      rw [show M.E = K5.edgeSet from
        (Graph.cycleMatroid_ground _).trans (Graph.edgeSet_ofSimpleGraph _),
        ← K5.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    have hconn1 : 1 ≤ G5.componentCount := by
      rw [Graph.componentCount_ofSimpleGraph]
      let C0 : K5.ConnectedComponent := K5.connectedComponentMk 0
      have : Nonempty K5.ConnectedComponent := ⟨C0⟩
      exact Nat.card_pos
    have hrk4 : M.rk M.E ≤ 4 := by
      rw [rk_ground, Graph.cycleMatroid_rank_eq, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
        Nat.card_fin]
      omega
    omega
  exact ⟨hnot, (SimpleGraph.cycleMatroid_colorable_iff_edgeForestColorable K5 2).not.mp hnot⟩

/-- Concrete heterogeneous positive and negative witnesses for `HasCooperativeColoring` on `Fin 2`.
-/
theorem exists_hasCooperativeColoring_fin_two :
    let M : Fin 2 → Matroid (Fin 2) := ![freeOn {0}, freeOn {1}]
    M 0 ≠ M 1 ∧ HasCooperativeColoring M Set.univ ∧
      ¬ HasCooperativeColoring (fun _ : Fin 2 ↦ loopyOn (Set.univ : Set (Fin 2))) Set.univ := by
  intro M
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hE := congrArg Matroid.E h
    simp [M] at hE
  · refine ⟨Subtype.val, fun i ↦ ?_⟩
    fin_cases i
    · simp only [M, Fin.zero_eta, Matrix.cons_val_zero, freeOn_indep_iff]
      rintro x ⟨-, rfl⟩
      rfl
    · simp only [M, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, freeOn_indep_iff]
      rintro x ⟨-, rfl⟩
      rfl
  · rintro ⟨f, hf⟩
    have h0 := hf (f ⟨0, mem_univ 0⟩)
    rw [loopyOn_indep_iff] at h0
    have hmem : (0 : Fin 2) ∈ {e : Fin 2 | ∃ h : e ∈ (Set.univ : Set (Fin 2)), f ⟨e, h⟩ =
        f ⟨0, mem_univ 0⟩} := ⟨mem_univ 0, rfl⟩
    rw [h0] at hmem
    exact notMem_empty _ hmem

end Witnesses

end Matroid
