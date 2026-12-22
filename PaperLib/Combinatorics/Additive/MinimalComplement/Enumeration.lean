/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Int.Interval

/-!
# Minimal Additive Complements: Enumeration, Nathanson's Theorem, and Chen–Yang Theorems

This module develops canonical strictly increasing enumerations
(`PaperLib.MinimalAddComplement.enumInt`) of bounded-below infinite subsets of $\mathbb{Z}$,
Zorn-minimal covers and Nathanson's existence theorem for finite subsets of an additive group, and
the unbounded-gap constructions yielding the Chen–Yang two-sided unboundedness and unbounded-gap
theorems on $\mathbb{Z}$, together with positive and sharpness concrete witnesses. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MinimalAddComplement.enumInt`: canonical strictly increasing enumeration of a
  bounded-below infinite `Set ℤ`, indexed from `0` via offsets above `sInf W`.

## Main results

* `PaperLib.MinimalAddComplement.enumInt_def`,
  `PaperLib.MinimalAddComplement.enumInt_strictMono`,
  `PaperLib.MinimalAddComplement.enumInt_mem`,
  `PaperLib.MinimalAddComplement.range_enumInt`,
  `PaperLib.MinimalAddComplement.enumInt_zero_eq_sInf`,
  `PaperLib.MinimalAddComplement.disjoint_Ioo_enumInt_succ`,
  `PaperLib.MinimalAddComplement.enumInt_eq_of_strictMono_range`,
  `PaperLib.MinimalAddComplement.ncard_inter_Ioo_enumInt_succ`,
  `PaperLib.MinimalAddComplement.ncard_inter_Ico_enumInt_succ`: properties and uniqueness of the
  canonical strictly increasing enumeration of a bounded-below infinite `Set ℤ`.
* `PaperLib.MinimalAddComplement.exists_minimal_cover_of_finite`,
  `PaperLib.MinimalAddComplement.IsAddComplement.exists_subset_isMinimalAddComplement_of_finite`,
  `PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_finite_nonempty`: Zorn's Lemma minimal
  covers and Nathanson's theorem for nonempty finite subsets of an additive group.
* `PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_unbounded_gaps`,
  `PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_not_bddBelow_not_bddAbove`,
  `PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_enumInt_gaps`,
  `PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_strictMono_limsup_gaps`: unbounded-gap
  minimal additive complement construction, Chen–Yang two-sided unboundedness theorem, and
  Chen–Yang unbounded-gap theorem.
* `PaperLib.MinimalAddComplement.hasMinimalAddComplement_powers_of_two`,
  `PaperLib.MinimalAddComplement.not_hasMinimalAddComplement_int_le_neg_one`,
  `PaperLib.MinimalAddComplement.enumInt_even_nat`: positive and sharpness concrete witnesses on
  `Set ℤ`.

## References

* M. B. Nathanson, *Problems in Additive Number Theory, IV: Nets in Groups and Shortest Length
  $g$-Adic Representations*, Int. J. Number Theory **7** (2011), no. 8, 1999–2017,
  doi:10.1142/s1793042111004940.
* Y.-G. Chen and Q.-H. Yang, *On a Problem of Nathanson Related to Minimal Additive Complements*,
  SIAM J. Discrete Math. **26** (2012), no. 4, 1532–1536, doi:10.1137/12087339x.
* S. Z. Kiss, C. Sándor, and Q.-H. Yang, *On minimal additive complements of integers*,
  J. Combin. Theory Ser. A **162** (2019), 344–353, doi:10.1016/j.jcta.2018.11.011.
* M. B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Springer, 1996, doi:10.1007/978-1-4757-3845-2.
* H. Halberstam and K. F. Roth, *Sequences*, 2nd ed., Springer, 1983,
  doi:10.1007/978-1-4613-8227-0.
* Shi--Qiang Chen, Yuchen Ding, *On a problem of Nathanson on non-minimal additive complements*,
  arXiv:2407.04388 (2024) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, additive complement, minimal additive complement, Zorn's lemma,
unbounded gaps
-/

public section

open scoped Pointwise

namespace PaperLib.MinimalAddComplement

/-! ### 1. Canonical enumeration of bounded-below infinite subsets of `ℤ` -/

section EnumInt

/-- Canonical strictly increasing enumeration of a bounded-below infinite `W : Set ℤ`, indexed
from `0` via offsets above `sInf W`. -/
@[expose] noncomputable def enumInt (W : Set ℤ) (n : ℕ) : ℤ :=
  sInf W + (Nat.nth (fun k : ℕ ↦ sInf W + (k : ℤ) ∈ W) n : ℤ)

/-- Definitional unfolding of `enumInt`. -/
theorem enumInt_def (W : Set ℤ) (n : ℕ) :
    enumInt W n = sInf W + (Nat.nth (fun k : ℕ ↦ sInf W + (k : ℤ) ∈ W) n : ℤ) :=
  rfl

private lemma infinite_offset_of_bddBelow_infinite {W : Set ℤ}
    (hB : BddBelow W) (hI : W.Infinite) :
    (Set.ofPred (fun k : ℕ ↦ sInf W + (k : ℤ) ∈ W)).Infinite := by
  let p : ℕ → Prop := fun k ↦ sInf W + (k : ℤ) ∈ W
  let f : ℕ → ℤ := fun k ↦ sInf W + (k : ℤ)
  have hsub : W ⊆ f '' Set.ofPred p := by
    intro w hw
    have hle : sInf W ≤ w := csInf_le hB hw
    refine ⟨Int.toNat (w - sInf W), ?_, ?_⟩
    · change sInf W + (Int.toNat (w - sInf W) : ℤ) ∈ W
      rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
    · dsimp [f]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
  exact fun hfin ↦ hI ((hfin.image f).subset hsub)

/-- For a bounded-below infinite `W : Set ℤ`, `enumInt W` is strictly increasing. -/
theorem enumInt_strictMono {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) :
    StrictMono (enumInt W) := by
  intro m n hmn
  rw [enumInt_def, enumInt_def]
  have hnth := Nat.nth_strictMono (infinite_offset_of_bddBelow_infinite hB hI) hmn
  omega

/-- Every value `enumInt W n` belongs to `W` when `W` is bounded below and infinite. -/
theorem enumInt_mem {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) (n : ℕ) :
    enumInt W n ∈ W := by
  rw [enumInt_def]
  exact Nat.nth_mem_of_infinite (infinite_offset_of_bddBelow_infinite hB hI) n

/-- The range of `enumInt W` equals `W` when `W` is bounded below and infinite. -/
theorem range_enumInt {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) :
    Set.range (enumInt W) = W := by
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    exact enumInt_mem hB hI n
  · intro hw
    have hle : sInf W ≤ w := csInf_le hB hw
    let k : ℕ := Int.toNat (w - sInf W)
    have hk : sInf W + (k : ℤ) = w := by
      dsimp [k]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
    have hpk : k ∈ Set.ofPred (fun j : ℕ ↦ sInf W + (j : ℤ) ∈ W) := by
      change sInf W + (k : ℤ) ∈ W
      rwa [hk]
    obtain ⟨n, hn⟩ := Nat.subset_range_nth hpk
    refine ⟨n, ?_⟩
    rw [enumInt_def, hn, hk]

/-- For a bounded-below infinite `W : Set ℤ`, `enumInt W 0 = sInf W`. -/
theorem enumInt_zero_eq_sInf {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) :
    enumInt W 0 = sInf W := by
  have h0 : sInf W + ((0 : ℕ) : ℤ) ∈ W := by simpa using Int.csInf_mem hI.nonempty hB
  rw [enumInt_def, Nat.nth_zero_of_zero h0]
  simp

/-- No element of a bounded-below infinite `W : Set ℤ` lies strictly between consecutive terms
`enumInt W n` and `enumInt W (n + 1)`. -/
theorem disjoint_Ioo_enumInt_succ {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) (n : ℕ) :
    Disjoint W (Set.Ioo (enumInt W n) (enumInt W (n + 1))) := by
  rw [Set.disjoint_left]
  intro w hw hmem
  rw [← range_enumInt hB hI, Set.mem_range] at hw
  obtain ⟨m, rfl⟩ := hw
  have hlt1 : n < m := (enumInt_strictMono hB hI).lt_iff_lt.mp hmem.1
  have hlt2 : m < n + 1 := (enumInt_strictMono hB hI).lt_iff_lt.mp hmem.2
  omega

/-- Any strictly increasing sequence `w : ℕ → ℤ` with range `W` coincides with `enumInt W`. -/
theorem enumInt_eq_of_strictMono_range {W : Set ℤ} {w : ℕ → ℤ}
    (hw : StrictMono w) (hr : Set.range w = W) : w = enumInt W := by
  have hB : BddBelow W := by
    refine ⟨w 0, ?_⟩
    rw [← hr]
    rintro _ ⟨m, rfl⟩
    exact hw.monotone (Nat.zero_le m)
  have hI : W.Infinite := hr ▸ Set.infinite_range_of_injective hw.injective
  funext n
  induction n with
  | zero =>
    rw [enumInt_zero_eq_sInf hB hI]
    apply le_antisymm
    · refine le_csInf (hr ▸ Set.range_nonempty w) ?_
      rw [← hr]
      rintro _ ⟨m, rfl⟩
      exact hw.monotone (Nat.zero_le m)
    · exact csInf_le hB (hr ▸ Set.mem_range_self 0)
  | succ n ih =>
    apply le_antisymm
    · have hmem : enumInt W (n + 1) ∈ Set.range w := hr.symm ▸ enumInt_mem hB hI (n + 1)
      obtain ⟨j, hj⟩ := hmem
      have hlt : w n < w j := by
        rw [ih, hj]
        exact enumInt_strictMono hB hI (Nat.lt_succ_self n)
      exact hj ▸ hw.monotone (hw.lt_iff_lt.mp hlt)
    · have hmem : w (n + 1) ∈ Set.range (enumInt W) :=
        (range_enumInt hB hI).symm ▸ hr ▸ Set.mem_range_self (n + 1)
      obtain ⟨j, hj⟩ := hmem
      have hlt : enumInt W n < enumInt W j := by
        rw [← ih, hj]
        exact hw (Nat.lt_succ_self n)
      exact hj ▸ (enumInt_strictMono hB hI).monotone ((enumInt_strictMono hB hI).lt_iff_lt.mp hlt)

/-- The open interval `(enumInt W n, enumInt W (n + 1))` contains `0` elements of `W`. -/
theorem ncard_inter_Ioo_enumInt_succ {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) (n : ℕ) :
    (W ∩ Set.Ioo (enumInt W n) (enumInt W (n + 1))).ncard = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_Ioo_enumInt_succ hB hI n), Set.ncard_empty]

/-- The half-open interval `[enumInt W n, enumInt W (n + 1))` contains exactly `1` element
of `W`. -/
theorem ncard_inter_Ico_enumInt_succ {W : Set ℤ} (hB : BddBelow W) (hI : W.Infinite) (n : ℕ) :
    (W ∩ Set.Ico (enumInt W n) (enumInt W (n + 1))).ncard = 1 := by
  have hinter : W ∩ Set.Ico (enumInt W n) (enumInt W (n + 1)) = {enumInt W n} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxW, hle, hlt⟩
      rcases hle.eq_or_lt with rfl | hgt
      · rfl
      · exact ((Set.disjoint_left.mp (disjoint_Ioo_enumInt_succ hB hI n) hxW) ⟨hgt, hlt⟩).elim
    · rintro rfl
      exact ⟨enumInt_mem hB hI n, le_rfl, enumInt_strictMono hB hI (Nat.lt_succ_self n)⟩
  rw [hinter, Set.ncard_singleton]

end EnumInt

/-! ### 2. Zorn's Lemma minimal covers and Nathanson's theorem -/

section ZornAndNathanson

/-- If a finite set `W₀` and `C₀` cover `T ⊆ C₀ + W₀` in an additive group `G`, then `C₀`
contains an inclusion-minimal subset `C ⊆ C₀` still satisfying `T ⊆ C + W₀`. -/
theorem exists_minimal_cover_of_finite {G : Type*} [AddGroup G] {W₀ C₀ T : Set G}
    (hW : W₀.Finite) (hcov : T ⊆ C₀ + W₀) :
    ∃ C ⊆ C₀, (T ⊆ C + W₀) ∧ ∀ C' ⊂ C, ¬ (T ⊆ C' + W₀) := by
  classical
  let F : Set (Set G) := {S : Set G | S ⊆ C₀ ∧ T ⊆ S + W₀}
  have hC₀ : C₀ ∈ F := ⟨Set.Subset.rfl, hcov⟩
  obtain ⟨C, -, hC_min⟩ := zorn_superset_nonempty F (fun c hcF hc_chain hc_ne ↦ by
    refine ⟨⋂₀ c, ⟨?_, ?_⟩, fun S hS ↦ Set.sInter_subset_of_mem hS⟩
    · obtain ⟨S₀, hS₀⟩ := hc_ne
      exact (Set.sInter_subset_of_mem hS₀).trans (hcF hS₀).1
    · intro t ht
      let A : Set G → Set G := fun S ↦ {w ∈ W₀ | t - w ∈ S}
      have hA_fin : ∀ S, (A S).Finite := fun S ↦ hW.subset (fun _ hw ↦ hw.1)
      have hA_ne : ∀ S ∈ c, (A S).Nonempty := by
        intro S hS
        obtain ⟨s, hs, w, hw, hsw⟩ := Set.mem_add.mp ((hcF hS).2 ht)
        refine ⟨w, hw, ?_⟩
        rwa [← hsw, add_sub_cancel_right]
      let P : ℕ → Prop := fun n ↦ ∃ S ∈ c, (A S).ncard = n
      have hP_ex : ∃ n, P n := by
        obtain ⟨S₀, hS₀⟩ := hc_ne
        exact ⟨(A S₀).ncard, S₀, hS₀, rfl⟩
      obtain ⟨S_min, hS_min_mem, hS_min_card⟩ := Nat.find_spec hP_ex
      obtain ⟨w, hw_mem⟩ := hA_ne S_min hS_min_mem
      refine ⟨t - w, ?_, w, hw_mem.1, sub_add_cancel t w⟩
      rw [Set.mem_sInter]
      intro S hS
      have hsub_or : S_min ⊆ S ∨ S ⊆ S_min := by
        rcases eq_or_ne S_min S with rfl | hne
        · exact Or.inl Set.Subset.rfl
        · exact hc_chain hS_min_mem hS hne
      have hwS : w ∈ A S := by
        rcases hsub_or with hle | hge
        · exact ⟨hw_mem.1, hle hw_mem.2⟩
        · have hA_sub : A S ⊆ A S_min := fun u hu ↦ ⟨hu.1, hge hu.2⟩
          have hcard_le : (A S_min).ncard ≤ (A S).ncard :=
            hS_min_card ▸ Nat.find_min' hP_ex ⟨S, hS, rfl⟩
          have heq : A S = A S_min :=
            Set.eq_of_subset_of_ncard_le hA_sub hcard_le (hA_fin S_min)
          exact heq ▸ hw_mem
      exact hwS.2) C₀ hC₀
  refine ⟨C, hC_min.prop.1, hC_min.prop.2, fun C' hC' hcov' ↦ ?_⟩
  have hmem : C' ∈ F := ⟨hC'.1.trans hC_min.prop.1, hcov'⟩
  exact hC'.2 (hC_min.le_of_le hmem hC'.1)

/-- Every additive complement `C` of a finite subset `W` of an additive group contains a minimal
additive complement `C' ⊆ C` of `W`. -/
theorem IsAddComplement.exists_subset_isMinimalAddComplement_of_finite {G : Type*} [AddGroup G]
    {C W : Set G} (hW : W.Finite) (hCW : IsAddComplement C W) :
    ∃ C' ⊆ C, IsMinimalAddComplement C' W := by
  rw [isAddComplement_def] at hCW
  obtain ⟨C', hC'C, hC'cov, hC'min⟩ := exists_minimal_cover_of_finite hW hCW.ge
  refine ⟨C', hC'C, isMinimalAddComplement_iff.mpr ⟨Set.univ_subset_iff.mp hC'cov, ?_⟩⟩
  intro C'' hC'' hC''W
  rw [isAddComplement_def] at hC''W
  exact hC'min C'' hC'' hC''W.ge

/-- **Nathanson's theorem**: every nonempty finite subset `W` of an additive group admits a
minimal additive complement. -/
theorem HasMinimalAddComplement.of_finite_nonempty {G : Type*} [AddGroup G] {W : Set G}
    (hW : W.Finite) (hne : W.Nonempty) : HasMinimalAddComplement W := by
  obtain ⟨C, -, hC⟩ :=
    (isAddComplement_univ_left (G := G) hne).exists_subset_isMinimalAddComplement_of_finite hW
  exact ⟨C, hC⟩

end ZornAndNathanson

/-! ### 3. Unbounded-gap construction and Chen–Yang theorems -/

section ChenYang

private def outwardLeft (k : ℕ) : ℤ := -((k / 2 : ℕ) : ℤ)

private def outwardRight (k : ℕ) : ℤ := (((k + 1) / 2 : ℕ) : ℤ) - 1

private def outwardPoint (k : ℕ) : ℤ :=
  if Even k then outwardRight k + 1 else outwardLeft k - 1

private lemma outwardLeft_le_outwardRight_add_one (k : ℕ) :
    outwardLeft k ≤ outwardRight k + 1 := by
  dsimp [outwardLeft, outwardRight]
  omega

private lemma outwardLeft_anti {k r : ℕ} (hkr : k ≤ r) : outwardLeft r ≤ outwardLeft k := by
  dsimp [outwardLeft]
  have hdiv : k / 2 ≤ r / 2 := Nat.div_le_div_right hkr
  omega

private lemma outwardRight_mono {k r : ℕ} (hkr : k ≤ r) : outwardRight k ≤ outwardRight r := by
  dsimp [outwardRight]
  exact Int.sub_le_sub_right
    (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right hkr 1))) 1

private lemma Icc_outward_succ (k : ℕ) :
    Set.Icc (outwardLeft (k + 1)) (outwardRight (k + 1)) =
      insert (outwardPoint k) (Set.Icc (outwardLeft k) (outwardRight k)) := by
  ext x
  simp only [Set.mem_Icc, Set.mem_insert_iff, outwardPoint, outwardLeft, outwardRight]
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    have hm1 : m + m = 2 * m := by omega
    simp only [hm1, even_two, Even.mul_right, ↓reduceIte]
    omega
  · simp only [hk, ↓reduceIte]
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hk
    subst hm
    omega

private lemma mem_Icc_outward (n : ℤ) :
    n ∈ Set.Icc (outwardLeft (2 * n.natAbs + 1)) (outwardRight (2 * n.natAbs + 1)) := by
  simp only [Set.mem_Icc, outwardLeft, outwardRight]
  omega

private lemma exists_step_mem_of_mem_iUnion {seq : ℕ → Set ℤ} (h0 : seq 0 = ∅)
    {c : ℤ} {m : ℕ} (hm : c ∈ seq m) :
    ∃ k < m, c ∈ seq (k + 1) ∧ c ∉ seq k := by
  classical
  induction m with
  | zero =>
    rw [h0] at hm
    exact False.elim hm
  | succ m ih =>
    by_cases hcm : c ∈ seq m
    · obtain ⟨k, hk_lt, hmem, hnot⟩ := ih hcm
      exact ⟨k, Nat.lt_succ_of_lt hk_lt, hmem, hnot⟩
    · exact ⟨m, Nat.lt_succ_self m, hm, hcm⟩

private lemma outward_seq_step_aux {W : Set ℤ}
    (hgaps : ∀ L : ℕ, ∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ + (L : ℤ) < w₂ ∧ Disjoint W (Set.Ioo w₁ w₂))
    (k : ℕ) :
    ∃ c : ℤ, (∃ w ∈ W, c + w = outwardPoint k) ∧
      ∀ u ∈ Set.Icc (outwardLeft k) (outwardRight k), ∀ w ∈ W, c + w ≠ u := by
  classical
  let L : ℕ := Int.toNat (outwardRight k - outwardLeft k + 2)
  have hL_pos : 0 ≤ outwardRight k - outwardLeft k + 2 := by
    have h := outwardLeft_le_outwardRight_add_one k
    omega
  have hL_eq : (L : ℤ) = outwardRight k - outwardLeft k + 2 :=
    Int.toNat_of_nonneg hL_pos
  obtain ⟨w₁, hw₁, w₂, hw₂, hgap, hdisj⟩ := hgaps L
  rw [hL_eq] at hgap
  by_cases heven : Even k
  · refine ⟨outwardPoint k - w₂, ⟨w₂, hw₂, sub_add_cancel _ _⟩, fun u hu w hw hcw ↦ ?_⟩
    have hpt : outwardPoint k = outwardRight k + 1 := by simp [outwardPoint, heven]
    have hmem : w ∈ Set.Ioo w₁ w₂ := by
      refine ⟨?_, ?_⟩
      · have hle : outwardLeft k ≤ u := hu.1
        omega
      · have hle : u ≤ outwardRight k := hu.2
        omega
    exact Set.disjoint_left.mp hdisj hw hmem
  · refine ⟨outwardPoint k - w₁, ⟨w₁, hw₁, sub_add_cancel _ _⟩, fun u hu w hw hcw ↦ ?_⟩
    have hpt : outwardPoint k = outwardLeft k - 1 := by simp [outwardPoint, heven]
    have hmem : w ∈ Set.Ioo w₁ w₂ := by
      refine ⟨?_, ?_⟩
      · have hle : outwardLeft k ≤ u := hu.1
        omega
      · have hle : u ≤ outwardRight k := hu.2
        omega
    exact Set.disjoint_left.mp hdisj hw hmem

/-- If `W : Set ℤ` has arbitrarily long intervals disjoint from `W` between elements of `W`,
then `W` admits a minimal additive complement. -/
theorem HasMinimalAddComplement.of_unbounded_gaps {W : Set ℤ}
    (hgaps : ∀ L : ℕ, ∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ + (L : ℤ) < w₂ ∧ Disjoint W (Set.Ioo w₁ w₂)) :
    HasMinimalAddComplement W := by
  classical
  let cStep : ℕ → ℤ := fun k ↦ Classical.choose (outward_seq_step_aux hgaps k)
  let step : ℕ → Set ℤ → Set ℤ := fun k C ↦
    if outwardPoint k ∈ C + W then C else insert (cStep k) C
  let seq : ℕ → Set ℤ := Nat.rec ∅ step
  have hseq_zero : seq 0 = ∅ := rfl
  have hseq_succ : ∀ k, seq (k + 1) = step k (seq k) := fun _ ↦ rfl
  have hseq_mono : ∀ {k m : ℕ}, k ≤ m → seq k ⊆ seq m := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih =>
      refine ih.trans ?_
      rw [← Nat.add_assoc, hseq_succ]
      dsimp [step]
      split_ifs
      · exact Set.Subset.rfl
      · exact Set.subset_insert _ _
  have hseq_cover : ∀ k : ℕ, Set.Icc (outwardLeft k) (outwardRight k) ⊆ seq k + W := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Set.mem_Icc, outwardLeft, outwardRight] at hx
      omega
    | succ k ih =>
      rw [Icc_outward_succ, Set.insert_subset_iff]
      refine ⟨?_, ih.trans (Set.add_subset_add_right (hseq_mono (Nat.le_succ k)))⟩
      rw [hseq_succ]
      dsimp [step]
      split_ifs with hk
      · exact hk
      · obtain ⟨⟨w, hw, hcw⟩, -⟩ := Classical.choose_spec (outward_seq_step_aux hgaps k)
        exact Set.mem_add.mpr ⟨cStep k, Set.mem_insert _ _, w, hw, hcw⟩
  let C : Set ℤ := ⋃ k : ℕ, seq k
  refine ⟨C, isMinimalAddComplement_iff_forall_diff_singleton.mpr ⟨?_, ?_⟩⟩
  · rw [isAddComplement_iff]
    intro n
    have hn : n ∈ seq (2 * n.natAbs + 1) + W := hseq_cover _ (mem_Icc_outward n)
    obtain ⟨c, hc, w, hw, hcw⟩ := Set.mem_add.mp hn
    exact ⟨c, Set.mem_iUnion.mpr ⟨2 * n.natAbs + 1, hc⟩, w, hw, hcw⟩
  · intro c hc hdel
    obtain ⟨m, hm_mem⟩ := Set.mem_iUnion.mp hc
    obtain ⟨k, -, hc_succ, hc_not_k⟩ := exists_step_mem_of_mem_iUnion hseq_zero hm_mem
    have hnot_cov : outwardPoint k ∉ seq k + W := by
      intro hcov
      have heq : seq (k + 1) = seq k := by
        rw [hseq_succ]
        dsimp [step]
        simp [hcov]
      exact hc_not_k (heq ▸ hc_succ)
    have hstep_eq : seq (k + 1) = insert (cStep k) (seq k) := by
      rw [hseq_succ]
      dsimp [step]
      simp [hnot_cov]
    have hc_eq : c = cStep k := by
      rw [hstep_eq, Set.mem_insert_iff] at hc_succ
      exact hc_succ.resolve_right hc_not_k
    obtain ⟨c', hc'_del, w', hw', hc'w'⟩ := isAddComplement_iff.mp hdel (outwardPoint k)
    obtain ⟨j, hj_mem⟩ := Set.mem_iUnion.mp hc'_del.1
    obtain ⟨r, -, hc'_succ, hc'_not_r⟩ := exists_step_mem_of_mem_iUnion hseq_zero hj_mem
    have hnot_cov_r : outwardPoint r ∉ seq r + W := by
      intro hcov
      have heq : seq (r + 1) = seq r := by
        rw [hseq_succ]
        dsimp [step]
        simp [hcov]
      exact hc'_not_r (heq ▸ hc'_succ)
    have hstep_r : seq (r + 1) = insert (cStep r) (seq r) := by
      rw [hseq_succ]
      dsimp [step]
      simp [hnot_cov_r]
    have hc'_eq : c' = cStep r := by
      rw [hstep_r, Set.mem_insert_iff] at hc'_succ
      exact hc'_succ.resolve_right hc'_not_r
    have hr_gt : k < r := by
      by_contra hr_le
      have hle : r + 1 ≤ k + 1 := by omega
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hle) with rfl | hlt
      · exact hc'_del.2 (hc'_eq.trans hc_eq.symm)
      · have hc'k : c' ∈ seq k := hseq_mono (Nat.succ_le_of_lt hlt) hc'_succ
        exact hnot_cov (Set.mem_add.mpr ⟨c', hc'k, w', hw', hc'w'⟩)
    have hkr : k + 1 ≤ r := hr_gt
    obtain ⟨-, havoid⟩ := Classical.choose_spec (outward_seq_step_aux hgaps r)
    have hzk_in : outwardPoint k ∈ Set.Icc (outwardLeft r) (outwardRight r) := by
      have hzk_succ : outwardPoint k ∈ Set.Icc (outwardLeft (k + 1)) (outwardRight (k + 1)) := by
        rw [Icc_outward_succ]
        exact Set.mem_insert _ _
      exact ⟨(outwardLeft_anti hkr).trans hzk_succ.1, hzk_succ.2.trans (outwardRight_mono hkr)⟩
    dsimp [cStep] at hc'_eq
    exact havoid (outwardPoint k) hzk_in w' hw' (hc'_eq ▸ hc'w')

/-- **Chen–Yang two-sided unboundedness theorem**: any subset `W : Set ℤ` that is neither bounded
below nor bounded above admits a minimal additive complement. -/
theorem HasMinimalAddComplement.of_not_bddBelow_not_bddAbove {W : Set ℤ}
    (hbel : ¬ BddBelow W) (habv : ¬ BddAbove W) : HasMinimalAddComplement W := by
  by_cases hbounded_gaps : ∃ K : ℕ, ∀ x : ℤ, ∃ w ∈ W, x - (K : ℤ) ≤ w ∧ w ≤ x
  · obtain ⟨K, hK⟩ := hbounded_gaps
    let C₀ : Set ℤ := Set.Icc (0 : ℤ) (K : ℤ)
    have hCW : IsAddComplement C₀ W := by
      rw [isAddComplement_iff]
      intro n
      obtain ⟨w, hw, hlo, hhi⟩ := hK n
      refine ⟨n - w, ⟨?_, ?_⟩, w, hw, sub_add_cancel n w⟩
      · omega
      · omega
    obtain ⟨C, -, hC⟩ :=
      hCW.exists_minimalAddComplement_subset_of_finite_left (Set.finite_Icc 0 (K : ℤ))
    exact ⟨C, hC⟩
  · apply HasMinimalAddComplement.of_unbounded_gaps
    intro L
    push Not at hbounded_gaps
    obtain ⟨x, hx⟩ := hbounded_gaps L
    have hnot_in : ∀ w ∈ W, w < x - (L : ℤ) ∨ x < w := by
      intro w hw
      by_cases hw1 : w < x - (L : ℤ)
      · exact Or.inl hw1
      · exact Or.inr (hx w hw (not_lt.mp hw1))
    let S₁ : Set ℤ := {w ∈ W | w < x - (L : ℤ)}
    let S₂ : Set ℤ := {w ∈ W | x < w}
    have hS₁_ne : S₁.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      apply hbel
      refine ⟨x - (L : ℤ), fun w hw ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : w ∈ S₁ := ⟨hw, hlt⟩
      rw [hne] at hmem
      exact hmem
    have hS₁_bdd : BddAbove S₁ := ⟨x - (L : ℤ), fun _ hw ↦ hw.2.le⟩
    have hS₂_ne : S₂.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      apply habv
      refine ⟨x, fun w hw ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : w ∈ S₂ := ⟨hw, hlt⟩
      rw [hne] at hmem
      exact hmem
    have hS₂_bdd : BddBelow S₂ := ⟨x, fun _ hw ↦ hw.2.le⟩
    have hw₁_mem : sSup S₁ ∈ S₁ := Int.csSup_mem hS₁_ne hS₁_bdd
    have hw₂_mem : sInf S₂ ∈ S₂ := Int.csInf_mem hS₂_ne hS₂_bdd
    refine ⟨sSup S₁, hw₁_mem.1, sInf S₂, hw₂_mem.1, ?_, ?_⟩
    · have h1 : sSup S₁ < x - (L : ℤ) := hw₁_mem.2
      have h2 : x < sInf S₂ := hw₂_mem.2
      omega
    · rw [Set.disjoint_left]
      intro w hw hIoo
      rcases hnot_in w hw with hlt | hgt
      · have hle : w ≤ sSup S₁ := le_csSup hS₁_bdd ⟨hw, hlt⟩
        exact (not_le_of_gt hIoo.1) hle
      · have hle : sInf S₂ ≤ w := csInf_le hS₂_bdd ⟨hw, hgt⟩
        exact (not_le_of_gt hIoo.2) hle

/-- If `W : Set ℤ` is bounded below and infinite and its consecutive gaps `enumInt W (i + 1) -
enumInt W i` have `Filter.limsup` equal to `⊤` in `ENat`, then `W` admits a minimal additive
complement. -/
theorem HasMinimalAddComplement.of_enumInt_gaps {W : Set ℤ}
    (hB : BddBelow W) (hI : W.Infinite)
    (hgap :
      Filter.limsup (fun i : ℕ ↦ ((enumInt W (i + 1) - enumInt W i).natAbs : ENat))
        Filter.atTop = ⊤) :
    HasMinimalAddComplement W := by
  apply HasMinimalAddComplement.of_unbounded_gaps
  intro L
  have hlt_top : (L : ENat) <
      Filter.limsup (fun i : ℕ ↦ ((enumInt W (i + 1) - enumInt W i).natAbs : ENat))
        Filter.atTop := by
    rw [hgap]
    exact ENat.natCast_lt_top L
  have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt_top
  obtain ⟨i, -, hi⟩ := Filter.frequently_atTop.mp hfreq 0
  have hi_nat : L < (enumInt W (i + 1) - enumInt W i).natAbs := ENat.natCast_lt_natCast.mp hi
  have hdiff_pos : 0 ≤ enumInt W (i + 1) - enumInt W i :=
    sub_nonneg.mpr ((enumInt_strictMono hB hI).monotone (Nat.le_succ i))
  have hi_int : (L : ℤ) < enumInt W (i + 1) - enumInt W i := by
    rw [← Int.natAbs_of_nonneg hdiff_pos]
    exact Int.ofNat_lt.mpr hi_nat
  refine ⟨enumInt W i, enumInt_mem hB hI i, enumInt W (i + 1), enumInt_mem hB hI (i + 1),
    by omega, disjoint_Ioo_enumInt_succ hB hI i⟩

/-- **Chen–Yang unbounded-gap theorem**: if `W : Set ℤ` is enumerated by a strictly increasing
sequence `w : ℕ → ℤ` whose consecutive gaps `w (i + 1) - w i` have `Filter.limsup` equal to `⊤` in
`ENat`, then `W` admits a minimal additive complement. -/
theorem HasMinimalAddComplement.of_strictMono_limsup_gaps {W : Set ℤ} {w : ℕ → ℤ}
    (hw : StrictMono w) (hWr : Set.range w = W)
    (hgap :
      Filter.limsup (fun i : ℕ ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop = ⊤) :
    HasMinimalAddComplement W := by
  have hB : BddBelow W := by
    refine ⟨w 0, ?_⟩
    rw [← hWr]
    rintro _ ⟨n, rfl⟩
    exact hw.monotone (Nat.zero_le n)
  have hI : W.Infinite := hWr ▸ Set.infinite_range_of_injective hw.injective
  have heq : w = enumInt W := enumInt_eq_of_strictMono_range hw hWr
  rw [heq] at hgap
  exact HasMinimalAddComplement.of_enumInt_gaps hB hI hgap

end ChenYang

/-! ### 4. Positive and sharpness concrete witnesses -/

section Witnesses

/-- Positive witness: the set of powers of two `Set.range (fun k : ℕ ↦ (2 : ℤ) ^ k)` admits a
minimal additive complement by the Chen–Yang unbounded-gap theorem. -/
theorem hasMinimalAddComplement_powers_of_two :
    HasMinimalAddComplement (Set.range (fun k : ℕ ↦ (2 : ℤ) ^ k)) := by
  let w : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ k
  have hw : StrictMono w := by
    intro m n hmn
    have hlt : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hmn
    have hcast : ∀ k : ℕ, w k = ((2 ^ k : ℕ) : ℤ) := fun k ↦ by simp [w]
    rw [hcast m, hcast n]
    exact Int.ofNat_lt.mpr hlt
  refine HasMinimalAddComplement.of_strictMono_limsup_gaps hw rfl ?_
  refine ENat.eq_top_iff_forall_ge.mpr fun m ↦ ?_
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨max N m, le_max_left N m, ?_⟩
  have hdiff : w (max N m + 1) - w (max N m) = (2 : ℤ) ^ max N m := by
    dsimp [w]
    rw [pow_succ]
    omega
  have hpow_nat : m ≤ 2 ^ max N m :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (le_max_right N m))
  have hcast : ((2 ^ max N m : ℕ) : ℤ) = (2 : ℤ) ^ max N m := by simp
  rw [hdiff, ← hcast, Int.natAbs_natCast]
  exact Nat.cast_le.mpr hpow_nat

/-- Sharpness witness: the set `{n : ℤ | n ≤ -1}` (bounded above, unbounded below) admits no
minimal additive complement, showing that `¬ BddAbove W` cannot be dropped from
`PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_not_bddBelow_not_bddAbove`. -/
theorem not_hasMinimalAddComplement_int_le_neg_one :
    ¬ HasMinimalAddComplement (Set.Iic (-1 : ℤ)) := by
  intro h
  have hneg : HasMinimalAddComplement (-Set.Iic (-1 : ℤ)) :=
    hasMinimalAddComplement_neg_iff.mpr h
  have heq : -Set.Iic (-1 : ℤ) = (1 : ℤ) +ᵥ ((Nat.cast : ℕ → ℤ) '' Set.univ) := by
    ext n
    simp only [Set.mem_neg, Set.mem_Iic, Set.mem_vadd_set, Set.mem_image, Set.mem_univ,
      true_and, vadd_eq_add]
    constructor
    · intro hn
      refine ⟨(Int.toNat (n - 1) : ℤ), ⟨Int.toNat (n - 1), rfl⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    · rintro ⟨k, ⟨x, rfl⟩, rfl⟩
      omega
  rw [heq, hasMinimalAddComplement_vadd_iff] at hneg
  exact not_hasMinimalAddComplement_nat hneg

/-- Concrete enumeration check: `enumInt` on the nonnegative even integers
`Set.range (fun n : ℕ ↦ (2 * n : ℤ))` equals `fun n ↦ (2 * n : ℤ)`. -/
theorem enumInt_even_nat (n : ℕ) :
    enumInt (Set.range (fun k : ℕ ↦ (2 * k : ℤ))) n = 2 * (n : ℤ) := by
  let w : ℕ → ℤ := fun k ↦ (2 * k : ℤ)
  have hw : StrictMono w := fun a b hab ↦ by dsimp [w]; omega
  have heq : w = enumInt (Set.range w) := enumInt_eq_of_strictMono_range hw rfl
  exact (congrFun heq n).symm

end Witnesses

end PaperLib.MinimalAddComplement
