/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.LexInterval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Gotzmann Monomials and Gotzmann Thresholds

This module develops the theory of Gotzmann monomials and Gotzmann thresholds for principal
Borel ideals in `MvPolynomial (Fin (n + 1)) K`:

1. **Gotzmann monomials (`PaperLib.MvPolynomial.IsGotzmannMonomial`)**: a monomial exponent
   `u : Fin (n + 1) →₀ ℕ` whose principal Borel closure `borelClosure K {u}` is a Gotzmann ideal.
   Proves the Bonanzinga–Eliahou criterion (`isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial`),
   field independence (`isGotzmannMonomial_iff_of_field`), and the flexible path-cost
   characterization (`isGotzmannMonomial_iff_exists_lexCost`).
2. **Last-variable multiplication and persistence**: proves
   `lexCost (u + single (Fin.last n) 1) (v + single (Fin.last n) 1) = prefixSum (lexCost u v)`
   and deduces persistence of the Gotzmann property under multiplying by the last variable
   (`isGotzmannMonomial_add_single_last_of`).
3. **Gotzmann's threshold theorem (`PaperLib.MvPolynomial.gotzmannThreshold`)**: proves existence of
   a stabilizing exponent `t₀` via Macaulay stabilization (`GotzmannIdeal`), defines the
   field-independent threshold `gotzmannThreshold u`, and establishes
   `IsGotzmannMonomial K (u + single (Fin.last n) s) ↔ gotzmannThreshold u ≤ s`, together with
   a non-degenerate threshold witness `gotzmannThreshold (single (1 : Fin 3) 2) = 1`.
4. **Open conjecture (`PaperLib.MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`)**:
   formalizes the Bonanzinga–Eliahou conjecture that `gotzmannThreshold (single 1 d)` is a
   polynomial in `d` of degree `2 ^ (m - 1)` with leading coefficient `1 / 2 ^ (2 ^ (m - 1) - 1)`,
   together with the asymptotic ratio corollary.

## References

* Vittoria Bonanzinga, Shalom Eliahou, *On the Gotzmann threshold of monomials*,
  arXiv:2403.09497 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finset

private lemma degree_eq_sum_univ_gm {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]; exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma borelClosure_singleton_zero (K : Type*) [CommSemiring K] {n : ℕ} :
    borelClosure K ({(0 : Fin (n + 1) →₀ ℕ)} : Set (Fin (n + 1) →₀ ℕ)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa using monomial_mem_borelClosure_of_mem (R := K) (Set.mem_singleton (0 : Fin (n + 1) →₀ ℕ))

private lemma mgMonomial_zero_gm (n : ℕ) : mgMonomial (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  rw [mgMonomial_def]
  have h : gapsFinset (0 : Fin (n + 1) →₀ ℕ) = ∅ := by
    ext v; simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset, map_zero,
      notMem_empty, iff_false]
    rintro ⟨⟨hd, _⟩, hnot⟩; rw [(Finsupp.degree_eq_zero_iff v).mp hd] at hnot
    exact hnot ⟨rfl, le_rfl⟩
  rw [h, maxgenExp_empty]

private lemma mcMonomial_zero_gm (n : ℕ) : mcMonomial (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  have ht : tildeMonomial (0 : Fin (n + 1) →₀ ℕ) = 0 := by
    have h : gapsFinset (0 : Fin (n + 1) →₀ ℕ) = ∅ := by
      ext v; simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset, map_zero,
        notMem_empty, iff_false]
      rintro ⟨⟨hd, _⟩, hnot⟩; rw [(Finsupp.degree_eq_zero_iff v).mp hd] at hnot
      exact hnot ⟨rfl, le_rfl⟩
    rw [tildeMonomial_def, h, card_empty]; rfl
  rw [mcMonomial_def, ht, lexCost_self]

/-! ### 1. Gotzmann monomials and Bonanzinga–Eliahou criteria -/

/-- A monomial exponent `u : Fin (n + 1) →₀ ℕ` is a **Gotzmann monomial** over a field `K` if
the principal Borel ideal `borelClosure K {u}` is a Gotzmann ideal. -/
@[expose]
def IsGotzmannMonomial (K : Type*) [Field K] {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Prop :=
  IsGotzmannIdeal K (borelClosure K ({u} : Set (Fin (n + 1) →₀ ℕ)))

/-- Definitional expansion of `PaperLib.MvPolynomial.IsGotzmannMonomial`. -/
theorem isGotzmannMonomial_def (K : Type*) [Field K] {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u =
      IsGotzmannIdeal K (borelClosure K ({u} : Set (Fin (n + 1) →₀ ℕ))) := rfl

/-- Characterization of `PaperLib.MvPolynomial.IsGotzmannMonomial`. -/
theorem isGotzmannMonomial_iff {K : Type*} [Field K] {n : ℕ} {u : Fin (n + 1) →₀ ℕ} :
    IsGotzmannMonomial K u ↔
      IsGotzmannIdeal K (borelClosure K ({u} : Set (Fin (n + 1) →₀ ℕ))) := Iff.rfl

/-- The zero exponent (monomial `1`) is a Gotzmann monomial over every field. -/
@[simp]
theorem isGotzmannMonomial_zero (K : Type*) [Field K] (n : ℕ) :
    IsGotzmannMonomial K (0 : Fin (n + 1) →₀ ℕ) := by
  rw [isGotzmannMonomial_def, borelClosure_singleton_zero]; exact isGotzmannIdeal_top K n

/-- **Bonanzinga–Eliahou criterion**: `u` is a Gotzmann monomial iff `mgMonomial u = mcMonomial u`.
-/
theorem isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔ mgMonomial u = mcMonomial u := by
  rcases Nat.eq_zero_or_pos u.degree with h0 | hd
  · have hu : u = 0 := (Finsupp.degree_eq_zero_iff u).mp h0
    subst hu; simp [mgMonomial_zero_gm, mcMonomial_zero_gm]
  · rw [isGotzmannMonomial_def, borelClosure_singleton_eq_span,
      isGotzmannIdeal_borel_finset_iff K hd (borelExpFinset_subset u)
        fun _ hα _ _ hij hαj ↦ borelExpFinset_step hα hij hαj]
    rw [← lexUpperSeg_tildeMonomial_eq u, mcMonomial_eq_maxgenExp_cogapsFinset,
      mgMonomial_def, maxgenExp_eq_iff]
    have hsplit : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)), S ⊆ lexUpperSeg u →
        ∀ j : Fin (n + 1),
          #{v ∈ S | lastVarIdx v = j} + #{v ∈ lexUpperSeg u \ S | lastVarIdx v = j} =
            #{v ∈ lexUpperSeg u | lastVarIdx v = j} := fun S hS j ↦ by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun v h1 h2 ↦
        (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1)]
      congr 1; ext v; simp only [mem_union, mem_filter, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨hvS, hj⟩ ↦ ⟨hS hvS, hj⟩) (fun ⟨⟨hvU, _⟩, hj⟩ ↦ ⟨hvU, hj⟩),
        fun ⟨hvU, hj⟩ ↦ by
          by_cases hvS : v ∈ S <;> [exact Or.inl ⟨hvS, hj⟩; exact Or.inr ⟨⟨hvU, hvS⟩, hj⟩]⟩
    have hsub_t : lexUpperSeg (tildeMonomial u) ⊆ lexUpperSeg u := fun z hz ↦ by
      obtain ⟨hdeg, hle⟩ := mem_lexUpperSeg.mp hz
      exact mem_lexUpperSeg.mpr ⟨hdeg.trans (degree_tildeMonomial u),
        le_trans (toLex_le_tildeMonomial u) hle⟩
    refine forall_congr' fun j ↦ ?_
    have h1 := hsplit (borelExpFinset u) (borelExpFinset_subset_lexUpperSeg u) j
    have h2 := hsplit (lexUpperSeg (tildeMonomial u)) hsub_t j
    rw [← gapsFinset_def] at h1
    rw [← cogapsFinset_eq_sdiff] at h2
    omega

/-- The Gotzmann monomial property is independent of the base field `K`. -/
theorem isGotzmannMonomial_iff_of_field (K K' : Type*) [Field K] [Field K'] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔ IsGotzmannMonomial K' u := by
  rw [isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial K u,
    isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial K' u]

/-- **Flexible cost criterion**: `u` is a Gotzmann monomial iff there exists an equal-degree
`v ≥_lex u` with `mgMonomial u = lexCost u v`. -/
theorem isGotzmannMonomial_iff_exists_lexCost (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔
      ∃ v : Fin (n + 1) →₀ ℕ,
        v.degree = u.degree ∧ toLex u ≤ toLex v ∧ mgMonomial u = lexCost u v := by
  rw [isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial]
  refine ⟨fun h ↦ ⟨tildeMonomial u, degree_tildeMonomial u, toLex_le_tildeMonomial u,
      h.trans (mcMonomial_def u)⟩, fun ⟨v, hdeg, huv, hcost⟩ ↦ ?_⟩
  have hcard : #(lexInterval u v) = #(gapsFinset u) := by
    rw [← degree_lexCost, ← hcost, degree_mgMonomial]
  have hv : v = tildeMonomial u := eq_tildeMonomial_of_card_lexInterval hdeg huv hcard
  rw [hcost, hv, mcMonomial_def]

/-- Pure first-variable powers `Finsupp.single 0 d` are always Gotzmann monomials. -/
@[simp]
theorem isGotzmannMonomial_single_zero (K : Type*) [Field K] (n d : ℕ) :
    IsGotzmannMonomial K (Finsupp.single (0 : Fin (n + 1)) d) := by
  rw [isGotzmannMonomial_iff_exists_lexCost]
  refine ⟨Finsupp.single 0 d, rfl, le_rfl, ?_⟩
  have hgap : gapsFinset (Finsupp.single (0 : Fin (n + 1)) d) = ∅ := by
    ext v; simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset,
      notMem_empty, iff_false]
    rintro ⟨⟨hv_deg, hv_lex⟩, hnot⟩
    have hv0 : v 0 = d := by
      have h0le : v 0 ≤ d := by
        rw [← Finsupp.degree_single (0 : Fin (n + 1)) d, ← hv_deg, degree_eq_sum_univ_gm]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
      by_contra hne
      exact hv_lex.not_gt (Finsupp.Lex.lt_iff.mpr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
        by simp; omega⟩)
    have hveq : v = Finsupp.single 0 d := by
      have hrest : ∑ i ∈ univ.erase 0, v i = 0 := by
        have hs := degree_eq_sum_univ_gm v
        rw [hv_deg, Finsupp.degree_single,
          ← add_sum_erase univ (fun i ↦ v i) (mem_univ (0 : Fin (n + 1)))] at hs; omega
      ext i; rcases eq_or_ne i 0 with rfl | hi
      · simp [hv0]
      · rw [Finsupp.single_eq_of_ne hi]
        exact (sum_eq_zero_iff.mp hrest) i (mem_erase.mpr ⟨hi, mem_univ i⟩)
    exact hnot ⟨hv_deg, hveq ▸ le_rfl⟩
  rw [mgMonomial_def, hgap, maxgenExp_empty, lexCost_self]

/-- Pure last-variable powers `Finsupp.single (Fin.last n) d` are always Gotzmann monomials. -/
@[simp]
theorem isGotzmannMonomial_single_last (K : Type*) [Field K] (n d : ℕ) :
    IsGotzmannMonomial K (Finsupp.single (Fin.last n) d) := by
  rw [isGotzmannMonomial_iff_exists_lexCost]
  refine ⟨Finsupp.single (Fin.last n) d, rfl, le_rfl, ?_⟩
  have hgap : gapsFinset (Finsupp.single (Fin.last n) d) = ∅ := by
    ext v; simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset,
      notMem_empty, iff_false]
    rintro ⟨⟨hv_deg, _⟩, hnot⟩
    refine hnot ⟨hv_deg, fun i ↦ ?_⟩
    rw [prefixSum_single]
    split_ifs with hli
    · have hi_last : i = Fin.last n := le_antisymm (Fin.le_last i) hli
      have hfl : Fin.last n = ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ := rfl
      rw [hi_last, hfl, prefixSum_last (Nat.succ_pos n), hv_deg, Finsupp.degree_single]
    · exact Nat.zero_le _
  rw [mgMonomial_def, hgap, maxgenExp_empty, lexCost_self]

/-! ### 2. Last-variable multiplication and persistence -/

/-- Adding an arbitrary exponent tuple preserves strict lexicographic order. -/
theorem toLex_add_right_lt_iff {N : ℕ} (u v w : Fin N →₀ ℕ) :
    toLex (u + w) < toLex (v + w) ↔ toLex u < toLex v := by
  simp only [Finsupp.Lex.lt_iff, ofLex_toLex, add_apply]; constructor
  · rintro ⟨i, hi_eq, hi_lt⟩
    exact ⟨i, fun j hj ↦ Nat.add_right_cancel (hi_eq j hj), Nat.lt_of_add_lt_add_right hi_lt⟩
  · rintro ⟨i, hi_eq, hi_lt⟩
    exact ⟨i, fun j hj ↦ congrArg (· + w j) (hi_eq j hj), Nat.add_lt_add_right hi_lt _⟩

/-- Adding an arbitrary exponent tuple preserves non-strict lexicographic order. -/
theorem toLex_add_right_le_iff {N : ℕ} (u v w : Fin N →₀ ℕ) :
    toLex (u + w) ≤ toLex (v + w) ↔ toLex u ≤ toLex v := by
  simp only [le_iff_eq_or_lt, toLex_add_right_lt_iff]
  constructor
  · rintro (h | h)
    · left; exact congrArg toLex (add_right_cancel (ofLex.injective h))
    · exact Or.inr h
  · rintro (h | h)
    · left; rw [ofLex.injective h]
    · exact Or.inr h

private lemma lexCost_add_single_last_pred {n : ℕ} {w : Fin (n + 1) →₀ ℕ}
    (hw : w ≠ Finsupp.single 0 w.degree) :
    lexCost (w + Finsupp.single (Fin.last n) 1)
        (lexPred w + Finsupp.single (Fin.last n) 1) =
      prefixSum (Finsupp.single (lastVarIdx w) 1) := by
  set e_n : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) 1
  set m := lastVarIdx w
  have hm_pos : 0 < m.val := by
    by_contra hle; rw [not_lt, Nat.le_zero] at hle
    have hm0 : lastVarIdx w = 0 := Fin.ext hle
    have h0 : w = Finsupp.single 0 w.degree := by
      have hw0 : w = Finsupp.single 0 (w 0) := by
        ext i; rcases eq_or_ne i 0 with rfl | hi
        · simp
        · rw [Finsupp.single_eq_of_ne hi]
          exact apply_eq_zero_of_lastVarIdx_lt (hm0 ▸ Fin.pos_iff_ne_zero.mpr hi)
      have hd : w.degree = w 0 := by conv_lhs => rw [hw0, Finsupp.degree_single]
      rwa [← hd] at hw0
    exact hw h0
  have hne : w ≠ 0 := fun h0 ↦ by
    have hpos : 0 < (lastVarIdx w).val := hm_pos
    rw [h0, lastVarIdx_zero] at hpos; simp at hpos
  have hwm : 1 ≤ w m := apply_lastVarIdx_pos hne
  let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
  have hpred_w : lexPred w =
      w - Finsupp.single m (w m) + Finsupp.single m' 1 +
        Finsupp.single (Fin.last n) (w m - 1) := lexPred_eq hm_pos
  have hwe_ne : w + e_n ≠ Finsupp.single 0 (w + e_n).degree := fun h0 ↦ by
    have hlast := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f (Fin.last n)) h0
    have hne_last : Fin.last n ≠ 0 :=
      Fin.ne_of_gt (lt_of_lt_of_le (Fin.lt_def.mpr hm_pos) (Fin.le_last m))
    simp [e_n, Finsupp.single_eq_of_ne hne_last] at hlast
  rcases eq_or_lt_of_le (Fin.le_last m) with hlast | hm_lt
  · have hlv_we : lastVarIdx (w + e_n) = Fin.last n := by
      refine le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos ?_)
      simp [e_n]
    have hlv_pos : 0 < (lastVarIdx (w + e_n)).val := by rw [hlv_we, ← hlast]; exact hm_pos
    have hpred_we : lexPred (w + e_n) = lexPred w + e_n := by
      have hm'_eq : (⟨(lastVarIdx (w + e_n)).val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx (w + e_n)).isLt⟩ : Fin (n + 1)) =
          m' := Fin.ext (by simp [m', hlv_we, hlast])
      rw [lexPred_eq hlv_pos, hpred_w]
      dsimp only
      rw [hm'_eq]
      simp only [hlv_we]
      ext i
      have hwm' : 1 ≤ w (Fin.last n) := hlast ▸ hwm
      rcases eq_or_ne i (Fin.last n) with rfl | hi
      · have hm'_ne : Fin.last n ≠ m' :=
          (Fin.lt_def.mpr (by dsimp only [m']; omega) : m' < Fin.last n).ne'
        simp only [add_apply, Finsupp.tsub_apply, e_n, hlast, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hm'_ne]
        omega
      · simp only [add_apply, Finsupp.tsub_apply, e_n, hlast, Finsupp.single_eq_of_ne hi]
        omega
    rw [← hpred_we, lexCost_lexPred hwe_ne, hlv_we, show m = Fin.last n from hlast]
    ext j; rw [prefixSum_single]; split_ifs with hj
    · rw [le_antisymm (Fin.le_last j) hj, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (fun h ↦ hj h.ge)]
  · set s := n - m.val
    have : 0 < s := by have : m.val < n := hm_lt; omega
    let q : ℕ → Fin (n + 1) := fun r ↦ ⟨n - r, by omega⟩
    let y : ℕ → Fin (n + 1) →₀ ℕ := fun r ↦ w + Finsupp.single (q r) 1
    have hy_deg : ∀ r, (y r).degree = (w + e_n).degree := fun r ↦ by
      simp [y, e_n]
    have hy_lv : ∀ r < s, lastVarIdx (y r) = q r := fun r hr ↦ by
      have hm_lt_qr : m < q r := Fin.lt_def.mpr (by dsimp only [q]; omega)
      refine le_antisymm ?_ (le_lastVarIdx_of_apply_pos (by simp [y]))
      by_contra hlt; rw [not_le] at hlt
      have hy_ne : y r ≠ 0 := fun h0 ↦ by
        have := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f (q r)) h0; simp [y] at this
      have hpos := apply_lastVarIdx_pos hy_ne
      have hw0 := apply_eq_zero_of_lastVarIdx_lt (lt_trans hm_lt_qr hlt)
      dsimp only [y] at hpos
      rw [add_apply, hw0, Finsupp.single_eq_of_ne hlt.ne'] at hpos
      omega
    have hy_step : ∀ r < s, lexPred (y r) = y (r + 1) ∧
        y r ≠ Finsupp.single 0 (y r).degree := fun r hr ↦ by
      have hm_lt_qr : m < q r := Fin.lt_def.mpr (by dsimp only [q]; omega)
      have hlv_yr : lastVarIdx (y r) = q r := hy_lv r hr
      have hqr_pos : 0 < (q r).val := lt_trans hm_pos hm_lt_qr
      have hne_0 : y r ≠ Finsupp.single 0 (y r).degree := fun h0 ↦ by
        have h := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f (q r)) h0
        have hqr0 : q r ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr hqr_pos)
        simp [y, Finsupp.single_eq_of_ne hqr0] at h
      have hyr_val : y r (q r) = 1 := by
        dsimp only [y]
        rw [add_apply, apply_eq_zero_of_lastVarIdx_lt hm_lt_qr, Finsupp.single_eq_same]
      have hpred_yr : lexPred (y r) = y (r + 1) := by
        have hqr1 : (⟨(q r).val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (q r).isLt⟩ : Fin (n + 1)) = q (r + 1) :=
          Fin.ext (by dsimp only [q]; omega)
        rw [lexPred_eq (by rw [hlv_yr]; exact hqr_pos), hlv_yr]
        dsimp only
        rw [hyr_val, hqr1]
        ext i; rcases eq_or_ne i (q r) with rfl | _
        · simp [y]
        · simp [y]
      exact ⟨hpred_yr, hne_0⟩
    have hy_lex : ∀ a b, a ≤ b → b ≤ s → toLex (y a) ≤ toLex (y b) := fun a b hab hb ↦ by
      induction b with
      | zero => obtain rfl := Nat.le_zero.mp hab; exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hb' : b < s := by omega
          exact le_trans (ih (by omega) (by omega))
            ((hy_step b hb').1 ▸ le_of_lt (lt_lexPred (hy_step b hb').2))
    have hy_cost : ∀ r ≤ s, lexCost (y 0) (y r) = ∑ j ∈ range r, Finsupp.single (q j) 1 := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr' : r < s := hr
        have hstep := hy_step r hr'
        rw [lexCost_add_of_le ((hy_deg 0).trans (hy_deg r).symm)
            ((hy_deg r).trans (hy_deg (r + 1)).symm)
            (hy_lex 0 r (Nat.zero_le _) (by omega)) (hy_lex r (r + 1) (Nat.le_succ _) hr),
          ih (by omega), ← hstep.1, lexCost_lexPred hstep.2, hy_lv r hr', sum_range_succ]
    have hys_eq : y s = w + Finsupp.single m 1 := by
      have hqs : q s = m := Fin.ext (by dsimp only [q, s]; omega)
      dsimp only [y]; rw [hqs]
    have hlv_ys : lastVarIdx (y s) = m := by
      rw [hys_eq]
      refine le_antisymm ?_ (le_lastVarIdx_of_apply_pos (by simp))
      by_contra hlt; rw [not_le] at hlt
      have hne' : w + Finsupp.single m 1 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f m) h0; simp at this
      have hpos := apply_lastVarIdx_pos hne'
      have hw0 := apply_eq_zero_of_lastVarIdx_lt hlt
      rw [add_apply, hw0, Finsupp.single_eq_of_ne hlt.ne'] at hpos
      omega
    have hys_ne : y s ≠ Finsupp.single 0 (y s).degree := fun h0 ↦ by
      have h := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f m) h0
      have hm0 : m ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr hm_pos)
      simp [hys_eq, Finsupp.single_eq_of_ne hm0] at h
    have hpred_ys : lexPred (y s) = lexPred w + e_n := by
      have hm'_eq : (⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ : Fin (n + 1)) =
          m' := rfl
      rw [lexPred_eq (by rw [hlv_ys]; exact hm_pos), hpred_w, hlv_ys, hys_eq]
      dsimp only
      rw [hm'_eq]
      ext i
      rcases eq_or_ne i m with rfl | him
      · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, e_n,
          Finsupp.single_eq_of_ne hm_lt.ne]
        omega
      · rcases eq_or_ne i (Fin.last n) with rfl | hil
        · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hm_lt.ne', e_n]
          omega
        · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne him,
            Finsupp.single_eq_of_ne hil, e_n]
          omega
    have hy0_eq : y 0 = w + e_n := by
      have hq0 : q 0 = Fin.last n := Fin.ext (by simp [q])
      dsimp only [y]; rw [hq0]
    have hdeg_pred : (lexPred w + e_n).degree = (w + e_n).degree := by
      simp [degree_lexPred]
    rw [← hy0_eq, lexCost_add_of_le ((hy_deg 0).trans (hy_deg s).symm)
        ((hy_deg s).trans hdeg_pred.symm) (hy_lex 0 s (Nat.zero_le _) le_rfl)
        (hpred_ys ▸ le_of_lt (lt_lexPred hys_ne)),
      hy_cost s le_rfl, ← hpred_ys, lexCost_lexPred hys_ne, hlv_ys]
    ext j
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, prefixSum_single]
    split_ifs with hmj
    · rcases eq_or_lt_of_le hmj with rfl | hmj_lt
      · rw [Finsupp.single_eq_same, sum_eq_zero fun r hr ↦ Finsupp.single_eq_of_ne ?_, zero_add]
        have hr_lt := mem_range.mp hr
        dsimp only [s] at hr_lt
        exact ne_of_apply_ne Fin.val (by dsimp only [q]; omega)
      · rw [Finsupp.single_eq_of_ne hmj_lt.ne', add_zero]
        have hj_idx : n - j.val ∈ range s := mem_range.mpr (by
          have : m.val < j.val := hmj_lt; have := j.isLt; omega)
        rw [sum_eq_single (n - j.val)]
        · have hqj : q (n - j.val) = j := Fin.ext (by dsimp only [q]; have := j.isLt; omega)
          rw [hqj, Finsupp.single_eq_same]
        · intro r hr hr_ne
          refine Finsupp.single_eq_of_ne (ne_of_apply_ne Fin.val ?_)
          dsimp only [q]; have := j.isLt; have := mem_range.mp hr; omega
        · intro h; exact (h hj_idx).elim
    · rw [Finsupp.single_eq_of_ne (ne_of_lt (not_le.mp hmj)), add_zero]
      exact sum_eq_zero fun r hr ↦ Finsupp.single_eq_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr (by
        have : j.val < m.val := not_le.mp hmj
        have := mem_range.mp hr
        dsimp only [q]; omega)))

private lemma lexCost_add_single_last_iterate {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    ∀ k < #(lexUpperSeg u),
      lexCost (u + Finsupp.single (Fin.last n) 1)
          (lexPred^[k] u + Finsupp.single (Fin.last n) 1) =
        prefixSum (lexCost u (lexPred^[k] u)) := by
  intro k hk_lt
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.lt_of_succ_lt hk_lt)
    set w := lexPred^[k] u
    set e_n : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) 1
    have hw_deg : w.degree = u.degree := degree_lexPred_iterate u k
    have hw_ne : w ≠ Finsupp.single 0 w.degree := fun heq ↦ by
      have hsub : lexUpperSeg u ⊆ insert w (lexInterval u w) := fun z hz ↦ by
        obtain ⟨hz_deg, hz_le⟩ := mem_lexUpperSeg.mp hz
        have hzw : toLex z ≤ toLex w := by
          rw [heq, hw_deg, ← hz_deg]
          by_cases h0 : z = Finsupp.single 0 z.degree
          · rw [h0, Finsupp.degree_single]
          · refine le_of_lt (Finsupp.Lex.lt_iff.mpr
              ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩)
            have hle : z 0 ≤ z.degree := by
              rw [degree_eq_sum_univ_gm]; exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
            have hne : z 0 ≠ z.degree := fun h0' ↦ h0 (by
              have hrest : ∑ i ∈ univ.erase 0, z i = 0 := by
                have hs := degree_eq_sum_univ_gm z
                rw [← add_sum_erase univ (fun i ↦ z i) (mem_univ (0 : Fin (n + 1)))] at hs; omega
              ext i; rcases eq_or_ne i 0 with rfl | hi
              · simp [h0']
              · rw [Finsupp.single_eq_of_ne hi]
                exact (sum_eq_zero_iff.mp hrest) i (mem_erase.mpr ⟨hi, mem_univ i⟩))
            simp only [ofLex_toLex, Finsupp.single_eq_same]; exact lt_of_le_of_ne hle hne
        exact (eq_or_lt_of_le hzw).elim (fun h ↦ mem_insert.mpr (Or.inl (ofLex.injective h)))
          fun h ↦ mem_insert_of_mem (mem_lexInterval.mpr ⟨hz_deg, hz_le, h⟩)
      have := card_le_card hsub; have := card_insert_le w (lexInterval u w)
      rw [card_lexInterval_lexPred_iterate (Nat.lt_of_succ_lt hk_lt)] at this; omega
    have huw : toLex u ≤ toLex w := toLex_le_lexPred_iterate u k
    have hwp : toLex w ≤ toLex (lexPred w) := le_of_lt (lt_lexPred hw_ne)
    rw [Function.iterate_succ_apply']
    rw [lexCost_add_of_le (by simp [hw_deg]) (by simp [degree_lexPred])
        ((toLex_add_right_le_iff _ _ _).mpr huw) ((toLex_add_right_le_iff _ _ _).mpr hwp),
      lexCost_add_of_le hw_deg.symm (degree_lexPred w).symm huw hwp,
      prefixSum_add, ihk, lexCost_lexPred hw_ne, lexCost_add_single_last_pred hw_ne]

/-- Multiplying both endpoints by the last variable applies `prefixSum` to `lexCost u v`. -/
theorem lexCost_add_single_last {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v) :
    lexCost (u + Finsupp.single (Fin.last n) 1) (v + Finsupp.single (Fin.last n) 1) =
      prefixSum (lexCost u v) := by
  have hk_lt : #(lexInterval u v) < #(lexUpperSeg u) := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨lexInterval_subset_lexUpperSeg u v, fun heq ↦ by
      have hvU : v ∈ lexUpperSeg u := mem_lexUpperSeg.mpr ⟨hdeg, huv⟩
      rw [← heq, mem_lexInterval] at hvU; exact hvU.2.2.false⟩)
  rw [exists_iterate_lexPred_eq hdeg huv]
  exact lexCost_add_single_last_iterate u #(lexInterval u v) hk_lt

/-- Iterated last-variable multiplication iterates `prefixSum` on `lexCost u v`. -/
theorem lexCost_add_single_last_nsmul {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v) (t : ℕ) :
    lexCost (u + Finsupp.single (Fin.last n) t) (v + Finsupp.single (Fin.last n) t) =
      prefixSum^[t] (lexCost u v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : Finsupp.single (Fin.last n) (t + 1) =
        Finsupp.single (Fin.last n) t + Finsupp.single (Fin.last n) 1 := by
      rw [← Finsupp.single_add]
    rw [h1, ← add_assoc, ← add_assoc, lexCost_add_single_last (by simp [hdeg])
        ((toLex_add_right_le_iff _ _ _).mpr huv),
      ih, Function.iterate_succ_apply']

/-- Iterated last-variable multiplication iterates `prefixSum` on `mgMonomial u`. -/
theorem mgMonomial_add_single_last_iterate {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    mgMonomial (u + Finsupp.single (Fin.last n) t) = prefixSum^[t] (mgMonomial u) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : Finsupp.single (Fin.last n) (t + 1) =
        Finsupp.single (Fin.last n) t + Finsupp.single (Fin.last n) 1 := by
      rw [← Finsupp.single_add]
    rw [h1, ← add_assoc, mgMonomial_add_single_last, ih, Function.iterate_succ_apply']

/-- Multiplying a Gotzmann monomial by the last variable preserves the Gotzmann property. -/
theorem isGotzmannMonomial_add_single_last_of (K : Type*) [Field K] {n : ℕ}
    {u : Fin (n + 1) →₀ ℕ} (hu : IsGotzmannMonomial K u) :
    IsGotzmannMonomial K (u + Finsupp.single (Fin.last n) 1) := by
  obtain ⟨v, hdeg, huv, hcost⟩ := (isGotzmannMonomial_iff_exists_lexCost K u).mp hu
  rw [isGotzmannMonomial_iff_exists_lexCost]
  refine ⟨v + Finsupp.single (Fin.last n) 1, by simp [hdeg],
    (toLex_add_right_le_iff _ _ _).mpr huv, ?_⟩
  rw [mgMonomial_add_single_last, lexCost_add_single_last hdeg huv, hcost]

/-- Multiplying a Gotzmann monomial by any power of the last variable preserves Gotzmannness. -/
theorem isGotzmannMonomial_add_single_last_add_of (K : Type*) [Field K] {n : ℕ}
    {u : Fin (n + 1) →₀ ℕ} (hu : IsGotzmannMonomial K u) (t : ℕ) :
    IsGotzmannMonomial K (u + Finsupp.single (Fin.last n) t) := by
  induction t with
  | zero => simpa using hu
  | succ t ih =>
    have h1 : Finsupp.single (Fin.last n) (t + 1) =
        Finsupp.single (Fin.last n) t + Finsupp.single (Fin.last n) 1 := by
      rw [← Finsupp.single_add]
    rw [h1, ← add_assoc]
    exact isGotzmannMonomial_add_single_last_of K ih

/-! ### 3. Existence and characterization of `gotzmannThreshold` -/

private lemma exists_le_degree_of_le {N : ℕ} (t : ℕ) {b : Fin N →₀ ℕ} (ht : t ≤ b.degree) :
    ∃ w ≤ b, w.degree = t := by
  induction hb : b.degree - t generalizing b with
  | zero => exact ⟨b, le_rfl, by omega⟩
  | succ k ih =>
    have hpos : 0 < b.degree := by omega
    have hne : b ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hjb : 1 ≤ b j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hadd : b - Finsupp.single j 1 + Finsupp.single j 1 = b := by
      ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h <;> subst_vars <;> omega
    have hb'_deg : (b - Finsupp.single j 1).degree + 1 = b.degree := by
      have h := congrArg Finsupp.degree hadd; rwa [map_add, Finsupp.degree_single] at h
    have hsub_t : t ≤ (b - Finsupp.single j 1).degree := by omega
    have hsub_k : (b - Finsupp.single j 1).degree - t = k := by omega
    obtain ⟨w, hw_le, hw_deg⟩ := ih hsub_t hsub_k
    exact ⟨w, hw_le.trans (fun i ↦ Nat.sub_le _ _), hw_deg⟩

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
/-- **Gotzmann's threshold theorem**: for every monomial `u`, there exists `t : ℕ` such that
`u + Finsupp.single (Fin.last n) t` is a Gotzmann monomial over `K`. -/
theorem exists_isGotzmannMonomial_add_single_last (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    ∃ t : ℕ, IsGotzmannMonomial K (u + Finsupp.single (Fin.last n) t) := by
  simp_rw [isGotzmannMonomial_iff_of_field K ℚ]
  rcases Nat.eq_zero_or_pos u.degree with h0 | hd
  · have hu : u = 0 := (Finsupp.degree_eq_zero_iff u).mp h0
    refine ⟨0, ?_⟩; subst hu; simp
  · let I : Ideal (MvPolynomial (Fin (n + 1)) ℚ) :=
      borelClosure ℚ ({u} : Set (Fin (n + 1) →₀ ℕ))
    have hI_span : I = Ideal.span ((fun g ↦ monomial g (1 : ℚ)) ''
        (borelExpFinset u : Set (Fin (n + 1) →₀ ℕ))) := borelClosure_singleton_eq_span ℚ u
    have hI_hom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℚ) := by
      rw [hI_span]
      refine Ideal.homogeneous_span _ _ ?_
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨u.degree, (mem_homogeneousSubmodule u.degree _).mpr
        (isHomogeneous_monomial _ (mem_borelExpFinset.mp hg).1)⟩
    have hle : ∀ m ≥ u.degree, hilbertFun ℚ n I m ≤ (n + m).choose m := fun m _ ↦ by
      rw [hI_span, hilbertFun_span_monomial_finset, ← card_monomialExpFinset n m]
      exact card_le_card (filter_subset _ _)
    have hstep : ∀ m ≥ u.degree,
        hilbertFun ℚ n I (m + 1) ≤ Nat.macaulayUpper m (hilbertFun ℚ n I m) := fun m hm ↦
      hilbertFun_add_one_le_macaulayUpper ℚ n I hI_hom (lt_of_lt_of_le hd hm)
    obtain ⟨m₀, hm₀_ge, hm₀⟩ :=
      exists_macaulayUpper_eq_of_le_macaulayUpper n u.degree hd (hilbertFun ℚ n I) hle hstep
    refine ⟨m₀ - u.degree, ?_⟩
    set v := u + Finsupp.single (Fin.last n) (m₀ - u.degree)
    have hv_deg : v.degree = m₀ := by
      simp only [v, map_add, Finsupp.degree_single]; omega
    let J : Ideal (MvPolynomial (Fin (n + 1)) ℚ) :=
      borelClosure ℚ ({v} : Set (Fin (n + 1) →₀ ℕ))
    have hJ_span : J = Ideal.span ((fun g ↦ monomial g (1 : ℚ)) ''
        (borelExpFinset v : Set (Fin (n + 1) →₀ ℕ))) := borelClosure_singleton_eq_span ℚ v
    have hJ_le_I : J ≤ I := by
      have hI_def : I = borelClosure ℚ ({u} : Set (Fin (n + 1) →₀ ℕ)) := rfl
      rw [borelClosure_le_iff (hI_def ▸ isDescStronglyStable_borelClosure _ _)]
      intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      have hmul : monomial v (1 : ℚ) =
          monomial (Finsupp.single (Fin.last n) (m₀ - u.degree)) 1 * monomial u 1 := by
        dsimp only [v]; rw [monomial_mul_monomial, mul_one, add_comm u]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (monomial_mem_borelClosure_of_mem (R := ℚ) (Set.mem_singleton u))
    have hhf_eq : ∀ m ≥ v.degree, hilbertFun ℚ n J m = hilbertFun ℚ n I m := fun m hm ↦ by
      rw [hJ_span, hI_span, hilbertFun_span_monomial_finset, hilbertFun_span_monomial_finset]
      congr 1; ext e; simp only [mem_filter, and_congr_right_iff]; intro heM
      have he_deg : e.degree = m := mem_monomialExpFinset.mp heM
      constructor
      · intro hnot ⟨g₀, hg₀, hgle⟩
        have hrem : m₀ - u.degree ≤ (e - g₀).degree := by
          have hg₀_deg : g₀.degree = u.degree := (mem_borelExpFinset.mp hg₀).1
          have hadd := congrArg Finsupp.degree (tsub_add_cancel_of_le (show g₀ ≤ e from hgle))
          rw [map_add, hg₀_deg, he_deg] at hadd; omega
        obtain ⟨w', hw'_le, hw'_deg⟩ := exists_le_degree_of_le (m₀ - u.degree) hrem
        refine hnot ⟨g₀ + w', mem_borelExpFinset.mpr ⟨?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
        · rw [map_add, (mem_borelExpFinset.mp hg₀).1, hw'_deg, hv_deg]; omega
        · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
          · have hfl : Fin.last n = ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ := rfl
            rw [hfl, prefixSum_last (Nat.succ_pos n), prefixSum_last (Nat.succ_pos n), hv_deg,
              map_add, (mem_borelExpFinset.mp hg₀).1, hw'_deg]; omega
          · have hps_v : prefixSum v i = prefixSum u i := by
              dsimp only [v]
              rw [prefixSum_add, add_apply, prefixSum_single,
                ite_eq_right hi.not_ge, add_zero]
            rw [hps_v]
            exact ((mem_borelExpFinset.mp hg₀).2 i).trans
              (prefixSum_mono (fun j ↦ Nat.le_add_right _ _) i)
        · have h1 := hw'_le i; rw [Finsupp.tsub_apply] at h1
          have h2 := hgle i; simp only [add_apply]; omega
      · intro hnot ⟨g, hg, hgle⟩
        have hg_mem : monomial g (1 : ℚ) ∈ I :=
          hJ_le_I (hJ_span ▸ Ideal.subset_span ⟨g, hg, rfl⟩)
        rw [hI_span] at hg_mem
        obtain ⟨g₀, hg₀, hg₀_le⟩ :=
          (mem_ideal_span_monomial_image.mp hg_mem) g (by simp)
        exact hnot ⟨g₀, hg₀, fun i ↦ le_trans (hg₀_le i) (hgle i)⟩
    have hJ_def : J = borelClosure ℚ ({v} : Set (Fin (n + 1) →₀ ℕ)) := rfl
    rw [isGotzmannMonomial_def, ← hJ_def, hJ_span,
      isGotzmannIdeal_span_deg_iff (by omega : 1 ≤ v.degree) (borelExpFinset_subset v)]
    intro m hm
    rw [← hJ_span, hhf_eq (m + 1) (by omega), hhf_eq m hm]
    exact hm₀ m (by omega)

/-- The **Gotzmann threshold** `gotzmannThreshold u` is the least `t : ℕ` such that
`u + Finsupp.single (Fin.last n) t` is a Gotzmann monomial (independent of the base field). -/
@[expose]
noncomputable def gotzmannThreshold {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : ℕ :=
  by classical exact Nat.find (exists_isGotzmannMonomial_add_single_last ℚ u)

/-- Definitional expansion of `PaperLib.MvPolynomial.gotzmannThreshold`. -/
theorem gotzmannThreshold_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    gotzmannThreshold u =
      @Nat.find (fun t ↦ IsGotzmannMonomial ℚ (u + Finsupp.single (Fin.last n) t))
        (Classical.decPred _) (exists_isGotzmannMonomial_add_single_last ℚ u) := rfl

/-- `u + Finsupp.single (Fin.last n) s` is a Gotzmann monomial over `K` iff
`gotzmannThreshold u ≤ s`. -/
theorem isGotzmannMonomial_add_single_last_iff_le (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) (s : ℕ) :
    IsGotzmannMonomial K (u + Finsupp.single (Fin.last n) s) ↔ gotzmannThreshold u ≤ s := by
  classical
  rw [isGotzmannMonomial_iff_of_field K ℚ]
  constructor
  · intro hs
    exact Nat.find_min' (exists_isGotzmannMonomial_add_single_last ℚ u) hs
  · intro hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h0 : IsGotzmannMonomial ℚ (u + Finsupp.single (Fin.last n) (gotzmannThreshold u)) :=
      Nat.find_spec (exists_isGotzmannMonomial_add_single_last ℚ u)
    have h1 : u + Finsupp.single (Fin.last n) (gotzmannThreshold u + k) =
        (u + Finsupp.single (Fin.last n) (gotzmannThreshold u)) +
          Finsupp.single (Fin.last n) k := by
      rw [add_assoc, ← Finsupp.single_add]
    rw [h1]
    exact isGotzmannMonomial_add_single_last_add_of ℚ h0 k

/-- A monomial `u` is Gotzmann iff its Gotzmann threshold is `0`. -/
theorem isGotzmannMonomial_iff_gotzmannThreshold_eq_zero (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔ gotzmannThreshold u = 0 := by
  have h := isGotzmannMonomial_add_single_last_iff_le K u 0
  simpa using h

/-- Uniqueness of `gotzmannThreshold`: any `τ` characterizing Gotzmann shifts equals
`gotzmannThreshold u`. -/
theorem gotzmannThreshold_eq_of_iff (K : Type*) [Field K] {n : ℕ} {u : Fin (n + 1) →₀ ℕ} {τ : ℕ}
    (h : ∀ s : ℕ, IsGotzmannMonomial K (u + Finsupp.single (Fin.last n) s) ↔ τ ≤ s) :
    τ = gotzmannThreshold u := by
  have h1 : τ ≤ gotzmannThreshold u :=
    (h (gotzmannThreshold u)).mp ((isGotzmannMonomial_add_single_last_iff_le K u _).mpr le_rfl)
  have h2 : gotzmannThreshold u ≤ τ :=
    (isGotzmannMonomial_add_single_last_iff_le K u τ).mp ((h τ).mpr le_rfl)
  exact le_antisymm h1 h2

/-- Multiplying by `x_{n+1}^t` subtracts `t` from the Gotzmann threshold. -/
@[simp]
theorem gotzmannThreshold_add_single_last {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    gotzmannThreshold (u + Finsupp.single (Fin.last n) t) = gotzmannThreshold u - t := by
  symm; refine gotzmannThreshold_eq_of_iff ℚ fun s ↦ ?_
  rw [add_assoc, ← Finsupp.single_add, isGotzmannMonomial_add_single_last_iff_le]
  omega

/-- The zero exponent has Gotzmann threshold `0`. -/
@[simp]
theorem gotzmannThreshold_zero (n : ℕ) :
    gotzmannThreshold (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  rw [← isGotzmannMonomial_iff_gotzmannThreshold_eq_zero ℚ]; exact isGotzmannMonomial_zero ℚ n

/-- Pure first-variable powers have Gotzmann threshold `0`. -/
@[simp]
theorem gotzmannThreshold_single_zero (n d : ℕ) :
    gotzmannThreshold (Finsupp.single (0 : Fin (n + 1)) d) = 0 := by
  rw [← isGotzmannMonomial_iff_gotzmannThreshold_eq_zero ℚ]
  exact isGotzmannMonomial_single_zero ℚ n d

/-- Pure last-variable powers have Gotzmann threshold `0`. -/
@[simp]
theorem gotzmannThreshold_single_last (n d : ℕ) :
    gotzmannThreshold (Finsupp.single (Fin.last n) d) = 0 := by
  rw [← isGotzmannMonomial_iff_gotzmannThreshold_eq_zero ℚ]
  exact isGotzmannMonomial_single_last ℚ n d

/-- Non-degenerate threshold witness: `gotzmannThreshold (Finsupp.single (1 : Fin 3) 2) = 1`. -/
theorem gotzmannThreshold_single_one_two :
    gotzmannThreshold (Finsupp.single (1 : Fin 3) 2) = 1 := by
  let u₀ : Fin 3 →₀ ℕ := Finsupp.single 1 2
  have hnot0 : ¬ IsGotzmannMonomial ℚ u₀ := by
    rw [isGotzmannMonomial_def, ← witnessNotGotzmannBorelIdeal_def]
    exact not_isGotzmannIdeal_witnessNotGotzmannBorelIdeal
  have h1 : IsGotzmannMonomial ℚ (u₀ + Finsupp.single (Fin.last 2) 1) := by
    rw [isGotzmannMonomial_iff_exists_lexCost]
    let u₁ : Fin 3 →₀ ℕ := u₀ + Finsupp.single (Fin.last 2) 1
    let v : Fin 3 →₀ ℕ := Finsupp.single 1 3
    have hv_deg : v.degree = u₁.degree := by
      simp [v, u₁, u₀, map_add, Finsupp.degree_single]
    have hlv : lastVarIdx u₁ = 2 := by
      refine le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos ?_)
      simp [u₁]
    have hpred : lexPred u₁ = v := by
      rw [lexPred_eq (by rw [hlv]; decide), hlv]
      ext i; fin_cases i <;> simp [u₁, u₀, v]
    have hu₁_ne : u₁ ≠ Finsupp.single 0 u₁.degree := fun h0 ↦ by
      have h := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h0; simp [u₁, u₀] at h
    have hgap : gapsFinset u₀ = {Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1} := by
      ext z
      simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset, mem_singleton]
      constructor
      · rintro ⟨⟨hz_deg, hz_lex⟩, hz_not⟩
        have hz_deg2 : z 0 + z 1 + z 2 = 2 := by
          have hs := degree_eq_sum_univ_gm z
          rw [hz_deg, show u₀.degree = 2 by simp [u₀, Finsupp.degree_single],
            Fin.sum_univ_three] at hs
          exact hs.symm
        have hz0 : z 0 ≤ 1 := by
          by_contra! hgt
          refine hz_not ⟨hz_deg, fun i ↦ ?_⟩
          rw [show u₀ = Finsupp.single 1 2 from rfl, prefixSum_single, prefixSum_apply]
          fin_cases i <;> dsimp only
          · simp
          · have hIic : Iic (1 : Fin 3) = {0, 1} := by decide
            change _ ≤ ∑ k ∈ Iic (1 : Fin 3), z k
            rw [hIic, sum_pair (by decide)]; simp; omega
          · have hIic : Iic (2 : Fin 3) = univ := by decide
            change _ ≤ ∑ k ∈ Iic (2 : Fin 3), z k
            rw [hIic, ← degree_eq_sum_univ_gm, hz_deg]; simp [u₀]
        have hz0_ge : 1 ≤ z 0 := by
          by_contra! hlt
          have hz00 : z 0 = 0 := by omega
          have hz1_le : z 1 ≤ 2 := by omega
          rcases eq_or_lt_of_le hz1_le with hz1_eq | hz1_lt
          · refine hz_not ⟨hz_deg, ?_⟩
            have hz_eq : z = u₀ := by ext j; fin_cases j <;> simp [u₀] <;> omega
            rw [hz_eq]
          · exact hz_lex.not_gt (Finsupp.Lex.lt_iff.mpr ⟨1, fun j hj ↦ by
              have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hj))
              subst hj0; simp [u₀, hz00], by simp [u₀]; omega⟩)
        have hz01 : z 0 + z 1 < 2 := by
          by_contra! hge
          refine hz_not ⟨hz_deg, fun i ↦ ?_⟩
          rw [show u₀ = Finsupp.single 1 2 from rfl, prefixSum_single, prefixSum_apply]
          fin_cases i <;> dsimp only
          · simp
          · have hIic : Iic (1 : Fin 3) = {0, 1} := by decide
            change _ ≤ ∑ k ∈ Iic (1 : Fin 3), z k
            rw [hIic, sum_pair (by decide)]; simp; omega
          · have hIic : Iic (2 : Fin 3) = univ := by decide
            change _ ≤ ∑ k ∈ Iic (2 : Fin 3), z k
            rw [hIic, ← degree_eq_sum_univ_gm, hz_deg]; simp [u₀]
        ext j; fin_cases j <;> simp <;> omega
      · rintro rfl
        refine ⟨⟨by simp [u₀, map_add, Finsupp.degree_single],
          le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
            by simp [u₀]⟩)⟩, fun hle ↦ ?_⟩
        have h1 := hle.2 1
        rw [show u₀ = Finsupp.single 1 2 from rfl, prefixSum_single,
          prefixSum_add, add_apply, prefixSum_single, prefixSum_single] at h1
        simp at h1
    have hmg_u0 : mgMonomial u₀ = Finsupp.single 2 1 := by
      rw [mgMonomial_def, hgap, maxgenExp_singleton]
      have hlv_g :
          lastVarIdx (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1) = 2 := by
        refine le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos (by simp))
      rw [hlv_g]
    refine ⟨v, hv_deg, hpred ▸ le_of_lt (lt_lexPred hu₁_ne), ?_⟩
    rw [mgMonomial_add_single_last, hmg_u0, ← hpred, lexCost_lexPred hu₁_ne, hlv]
    ext i; rw [prefixSum_single]; fin_cases i <;> simp
  have hgt : 0 < gotzmannThreshold u₀ := by
    by_contra hle; rw [not_lt, Nat.le_zero] at hle
    exact hnot0 ((isGotzmannMonomial_iff_gotzmannThreshold_eq_zero ℚ u₀).mpr hle)
  have hle : gotzmannThreshold u₀ ≤ 1 :=
    (isGotzmannMonomial_add_single_last_iff_le ℚ u₀ 1).mp h1
  exact le_antisymm hle hgt

/-! ### 4. Open conjecture on `gotzmannThreshold (single 1 d)` -/

/-- **Bonanzinga–Eliahou polynomial conjecture**: for every `m ≥ 2` (`n = m + 1 ≥ 3` variables),
`gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d)` agrees for all `d : ℕ` with a rational
polynomial of degree `2 ^ (m - 1)` and leading coefficient `1 / 2 ^ (2 ^ (m - 1) - 1)`. -/
@[expose]
def gotzmannThresholdSingleSecondPolyConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ P : Polynomial ℚ,
      P.natDegree = 2 ^ (m - 1) ∧
      P.leadingCoeff = ((2 ^ (2 ^ (m - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
      ∀ d : ℕ, (gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d) : ℚ) = P.eval (d : ℚ)

/-- Definitional expansion of
`PaperLib.MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`. -/
theorem gotzmannThresholdSingleSecondPolyConjecture_def :
    gotzmannThresholdSingleSecondPolyConjecture =
      (∀ m : ℕ, 2 ≤ m →
        ∃ P : Polynomial ℚ,
          P.natDegree = 2 ^ (m - 1) ∧
          P.leadingCoeff = ((2 ^ (2 ^ (m - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
          ∀ d : ℕ,
            (gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d) : ℚ) = P.eval (d : ℚ)) := rfl

/-- Characterization of `PaperLib.MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`. -/
theorem gotzmannThresholdSingleSecondPolyConjecture_iff :
    gotzmannThresholdSingleSecondPolyConjecture ↔
      ∀ m : ℕ, 2 ≤ m →
        ∃ P : Polynomial ℚ,
          P.natDegree = 2 ^ (m - 1) ∧
          P.leadingCoeff = ((2 ^ (2 ^ (m - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
          ∀ d : ℕ,
            (gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d) : ℚ) = P.eval (d : ℚ) :=
  Iff.rfl

private lemma tendsto_finset_sum_gm {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have h1 := hf x (mem_insert_self x s)
    have h2 := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    simp only [Finset.sum_insert hx]
    exact h1.add h2

private lemma tendsto_poly_eval_div_pow_natDegree (P : Polynomial ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ P.eval (d : ℝ) / (d : ℝ) ^ P.natDegree)
      Filter.atTop (nhds P.leadingCoeff) := by
  have hsum : ∀ d : ℕ, 1 ≤ d →
      P.eval (d : ℝ) / (d : ℝ) ^ P.natDegree =
        ∑ k ∈ range (P.natDegree + 1), P.coeff k * ((d : ℝ) ^ (P.natDegree - k))⁻¹ := by
    intro d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Polynomial.eval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_assoc]
    congr 1
    rw [pow_sub₀ (d : ℝ) hd_pos.ne' hk_le, mul_inv, inv_inv, mul_comm]
  have hterm : ∀ k ∈ range (P.natDegree + 1),
      Filter.Tendsto (fun d : ℕ ↦ P.coeff k * ((d : ℝ) ^ (P.natDegree - k))⁻¹)
        Filter.atTop (nhds (if k = P.natDegree then P.leadingCoeff else 0)) := by
    intro k hk
    have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases eq_or_lt_of_le hk_le with rfl | hlt
    · simp only [↓reduceIte, tsub_self, pow_zero, inv_one, mul_one, Polynomial.coeff_natDegree]
      exact tendsto_const_nhds
    · rw [ite_eq_right hlt.ne]
      have hinv : Filter.Tendsto (fun d : ℕ ↦ ((d : ℝ) ^ (P.natDegree - k))⁻¹)
          Filter.atTop (nhds 0) :=
        Filter.Tendsto.inv_tendsto_atTop
          ((Filter.tendsto_pow_atTop (by omega : P.natDegree - k ≠ 0)).comp
            tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := P.coeff k)).mul hinv
  have hlim := tendsto_finset_sum_gm (range (P.natDegree + 1)) hterm
  rw [sum_ite_eq'] at hlim
  simp only [mem_range, lt_add_one, ↓reduceIte] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨1, fun d hd ↦ (hsum d hd).symm⟩

private lemma choose_two_cast_real (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) = ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by
  rw [Nat.choose_two_right]
  rcases k with _ | k
  · simp
  · have heven : Even ((k + 1) * k) := by
      rcases Nat.even_or_odd k with hk | hk
      · exact hk.mul_left _
      · exact (hk.add_one).mul_right _
    obtain ⟨m, hm⟩ := heven
    have hdiv : (k + 1) * k / 2 = m := by omega
    have hk_sub : k + 1 - 1 = k := by omega
    have hk_real : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have hcast : (((k + 1 : ℕ) : ℝ) * (k : ℝ)) = 2 * (m : ℝ) := by
      have hm_nat : (k + 1) * k = 2 * m := by omega
      have h := congrArg (Nat.cast (R := ℝ)) hm_nat
      push_cast at h
      push_cast
      exact h
    rw [hk_sub, hdiv, hk_real, hcast]; ring

/-- Under `gotzmannThresholdSingleSecondPolyConjecture`, for every `m ≥ 3`,
`τ_{m+1}(x_2^d) / choose(τ_m(x_2^d), 2) → 1` as `d → ∞`. -/
theorem tendsto_gotzmannThreshold_single_one_div_of_conjecture
    (hconj : gotzmannThresholdSingleSecondPolyConjecture) {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto (fun d : ℕ ↦
        (gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d) : ℝ) /
          ((gotzmannThreshold (Finsupp.single (1 : Fin ((m - 1) + 1)) d)).choose 2 : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨P, hP_deg, hP_lead, hP_eval⟩ := hconj m (by omega)
  obtain ⟨Q, hQ_deg, hQ_lead, hQ_eval⟩ := hconj (m - 1) (by omega)
  let P_R : Polynomial ℝ := P.map (Rat.castHom ℝ)
  let Q_R : Polynomial ℝ := Q.map (Rat.castHom ℝ)
  let R : Polynomial ℝ := (Q_R * (Q_R - 1)) * Polynomial.C (2⁻¹ : ℝ)
  have hP_degR : P_R.natDegree = 2 ^ (m - 1) := by
    rw [Polynomial.natDegree_map_eq_of_injective Rat.cast_injective, hP_deg]
  have hP_leadR : P_R.leadingCoeff = ((2 ^ (2 ^ (m - 1) - 1) : ℕ) : ℝ)⁻¹ := by
    rw [Polynomial.leadingCoeff_map_of_injective Rat.cast_injective]
    simpa using congrArg (Rat.cast (K := ℝ)) hP_lead
  have hQ_degR : Q_R.natDegree = 2 ^ (m - 2) := by
    rw [Polynomial.natDegree_map_eq_of_injective Rat.cast_injective, hQ_deg]; congr 1
  have hQ_leadR : Q_R.leadingCoeff = ((2 ^ (2 ^ (m - 2) - 1) : ℕ) : ℝ)⁻¹ := by
    rw [Polynomial.leadingCoeff_map_of_injective Rat.cast_injective]
    simpa [show m - 1 - 1 = m - 2 by omega] using congrArg (Rat.cast (K := ℝ)) hQ_lead
  have hQ_ne0 : Q_R ≠ 0 := fun h0 ↦ by
    have := hQ_leadR; rw [h0, Polynomial.leadingCoeff_zero] at this
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr (by positivity))) this.symm
  have hdeg_lt : (-1 : Polynomial ℝ).degree < Q_R.degree := by
    rw [Polynomial.degree_neg, Polynomial.degree_one, Polynomial.degree_eq_natDegree hQ_ne0,
      hQ_degR]
    exact Nat.cast_pos.mpr (by positivity)
  have hQ1_deg : (Q_R - 1).natDegree = 2 ^ (m - 2) := by
    have h1_lt : (-1 : Polynomial ℝ).natDegree < Q_R.natDegree := by
      simp [hQ_degR]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt, hQ_degR]
  have hQ1_lead : (Q_R - 1).leadingCoeff = Q_R.leadingCoeff := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt]
  have hQ1_ne0 : Q_R - 1 ≠ 0 := fun h0 ↦ by
    have := hQ1_lead; rw [h0, Polynomial.leadingCoeff_zero, hQ_leadR] at this
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr (by positivity))) this.symm
  have hR_deg : R.natDegree = 2 ^ (m - 1) := by
    have hmul_ne : Q_R * (Q_R - 1) ≠ 0 := mul_ne_zero hQ_ne0 hQ1_ne0
    rw [show R = (Q_R * (Q_R - 1)) * Polynomial.C (2⁻¹ : ℝ) from rfl,
      Polynomial.natDegree_mul hmul_ne (Polynomial.C_ne_zero.mpr (by norm_num)),
      Polynomial.natDegree_C, add_zero, Polynomial.natDegree_mul hQ_ne0 hQ1_ne0,
      hQ_degR, hQ1_deg]
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
  have hR_lead : R.leadingCoeff = P_R.leadingCoeff := by
    rw [show R = (Q_R * (Q_R - 1)) * Polynomial.C (2⁻¹ : ℝ) from rfl,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hQ1_lead, hQ_leadR, hP_leadR]
    have hexp : 2 * (2 ^ (m - 2) - 1) + 1 = 2 ^ (m - 1) - 1 := by
      have hpos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; omega
    have h2 : (2⁻¹ : ℝ) = ((2 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h2, ← mul_inv, ← mul_inv]
    congr 1
    norm_cast
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hP_lim := tendsto_poly_eval_div_pow_natDegree P_R
  have hR_lim := tendsto_poly_eval_div_pow_natDegree R
  rw [hP_degR] at hP_lim
  rw [hR_deg, hR_lead] at hR_lim
  have hlead_ne : P_R.leadingCoeff ≠ 0 := by
    rw [hP_leadR]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (by positivity))
  have hdiv_lim : Filter.Tendsto
      (fun d : ℕ ↦ (P_R.eval (d : ℝ) / (d : ℝ) ^ (2 ^ (m - 1))) /
        (R.eval (d : ℝ) / (d : ℝ) ^ (2 ^ (m - 1))))
      Filter.atTop (nhds 1) := by
    simpa only [Pi.div_def, div_self hlead_ne] using hP_lim.div hR_lim hlead_ne
  refine Filter.Tendsto.congr' ?_ hdiv_lim
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow_ne : (d : ℝ) ^ (2 ^ (m - 1)) ≠ 0 := pow_ne_zero _ hd_pos.ne'
  have hP_ev : (gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d) : ℝ) = P_R.eval (d : ℝ) := by
    have h := congrArg (Rat.cast (K := ℝ)) (hP_eval d)
    simpa [P_R, Polynomial.eval_map] using h
  have hQ_ev : (gotzmannThreshold (Finsupp.single (1 : Fin ((m - 1) + 1)) d) : ℝ) =
      Q_R.eval (d : ℝ) := by
    have h := congrArg (Rat.cast (K := ℝ)) (hQ_eval d)
    simpa [Q_R, Polynomial.eval_map] using h
  have hR_ev : ((gotzmannThreshold (Finsupp.single (1 : Fin ((m - 1) + 1)) d)).choose 2 : ℝ) =
      R.eval (d : ℝ) := by
    rw [choose_two_cast_real, hQ_ev]
    simp [R, div_eq_mul_inv]
  rw [hP_ev, hR_ev, div_div_div_cancel_right₀ hpow_ne]

end PaperLib.MvPolynomial
