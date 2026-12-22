module

public import PaperLib.Analysis.QCalculus.BaileyChain
public import PaperLib.Combinatorics.Enumerative.RankCrank
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Algebra.Polynomial.Roots

/-!
# Dyson's Durfee Rank Generating Series and Watson's Rank Bailey Pair

Establishes Dyson's Durfee-square expansion of the partition rank generating series and
Watson's rank Bailey pair relative to `(1, q)`:

1. **Dyson's rank generating function (`PowerSeries`)**:
   Defines `PowerSeries.rankSeries` and proves `PowerSeries.hasSum_rankSeries_durfee` and
   `PowerSeries.rankSeries_eq_tsum_durfee` over any Hausdorff topological commutative ring `R` and
   unit `z : Rˣ`, expressing $\sum_{n=0}^\infty (\sum_{p \vdash n} z^{\mathrm{rank}(p)}) X^n$ as
   $\sum_{d=0}^\infty X^{d^2} ((z X; X)_d (z^{-1} X; X)_d)^{-1}$ via
   `YoungDiagram.durfeeDecompEquiv` and `PowerSeries.genFun_restricted_pow_eq_tprod`.
2. **Watson's rank Bailey pair (`QCalculus`)**:
   Defines `QCalculus.rankBaileyAlpha` and `QCalculus.rankBaileyBeta`, proves
   `QCalculus.isBaileyPair_rank` over arbitrary fields via polynomial root-counting on the $2n + 1$
   points $1, q^{\pm 1}, \dots, q^{\pm n}$, and specializes it unconditionally to the Laurent series
   field `(RatFunc ℚ)⸨X⸩` (`QCalculus.isBaileyPair_rank_laurentSeries`) and a concrete rational
   witness (`QCalculus.isBaileyPair_rank_rat_witness`).

## Main declarations

* `PowerSeries.rankSeries`, `PowerSeries.rankSeries_def`, `PowerSeries.coeff_rankSeries`,
  `PowerSeries.constantCoeff_rankSeries`, `PowerSeries.hasSum_rankSeries_durfee`,
  `PowerSeries.rankSeries_eq_tsum_durfee`: Dyson's rank generating series and Durfee-square
  expansion.
* `QCalculus.rankBaileyAlpha`, `QCalculus.rankBaileyAlpha_def`,
  `QCalculus.rankBaileyAlpha_zero`, `QCalculus.rankBaileyAlpha_succ`,
  `QCalculus.rankBaileyBeta`, `QCalculus.rankBaileyBeta_def`,
  `QCalculus.rankBaileyBeta_zero`: Watson's rank Bailey pair sequences.
* `QCalculus.isBaileyPair_rank`, `QCalculus.isBaileyPair_rank_laurentSeries`,
  `QCalculus.isBaileyPair_rank_rat_witness`: Bailey pair verification over arbitrary fields,
  `(RatFunc ℚ)⸨X⸩`, and `ℚ`.

## References

* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Dyson's Durfee Rank Generating Function -/

namespace PowerSeries

open TauCeti (qPochhammer qPochhammer_def qPochhammer_zero qPochhammer_succ)

section DysonRank

variable {R : Type*} [CommRing R]

/-- Dyson's rank generating formal power series over a commutative ring `R` for a unit `z : Rˣ`,
given by $\sum_{n=0}^\infty (\sum_{p \vdash n} z^{\mathrm{rank}(p)}) X^n$. -/
noncomputable def rankSeries' (z : Rˣ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, ((z ^ p.rank : Rˣ) : R)

/-- Definitional unfolding of `PowerSeries.rankSeries`. -/
private theorem rankSeries_def (z : Rˣ) :
    rankSeries' z = PowerSeries.mk fun n ↦ ∑ p : n.Partition, ((z ^ p.rank : Rˣ) : R) :=
  rfl

/-- The `n`-th coefficient of `rankSeries z`. -/
@[simp, grind =]
theorem coeff_rankSeries' (z : Rˣ) (n : ℕ) :
    coeff n (rankSeries' z) = ∑ p : n.Partition, ((z ^ p.rank : Rˣ) : R) :=
  coeff_mk n _

/-- The constant coefficient of `rankSeries z` is `1`. -/
@[simp, grind =]
theorem constantCoeff_rankSeries' (z : Rˣ) :
    constantCoeff (rankSeries' z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rankSeries']
  simp

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma invOfUnit_prod_eq_prod_invOfUnit {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    invOfUnit (∏ i ∈ s, f i) 1 = ∏ i ∈ s, invOfUnit (f i) 1 := by
  have hcc : constantCoeff (∏ i ∈ s, f i) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one hf
  refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hcc, ← Finset.prod_mul_distrib]
  exact (Finset.prod_eq_one fun i hi ↦ mul_invOfUnit _ 1 (hf i hi)).symm

private lemma genFun_le_eq_invOfUnit_qPochhammer [TopologicalSpace R] [T2Space R]
    (d : ℕ) (c : R) :
    Nat.Partition.genFun (fun i k ↦ if i ≤ d then c ^ k else 0) =
      invOfUnit (qPochhammer (C c * X) X d) 1 := by
  rw [genFun_restricted_pow_eq_tprod]
  have hfin : (∏' i : ℕ, (if i + 1 ≤ d then invOfUnit (1 - C c * (X : R⟦X⟧) ^ (i + 1)) 1 else 1)) =
      ∏ i ∈ Finset.range d, invOfUnit (1 - C c * (X : R⟦X⟧) ^ (i + 1)) 1 := by
    refine (tprod_eq_prod (s := Finset.range d) fun i hi ↦ ?_).trans ?_
    · rw [Finset.mem_range, not_lt] at hi
      simp [show ¬ i + 1 ≤ d by omega]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [show i + 1 ≤ d by omega]
  rw [hfin, ← invOfUnit_prod_eq_prod_invOfUnit (Finset.range d) _ (fun i _ ↦ by simp)]
  congr 1
  rw [qPochhammer_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← pow_succ']

private lemma rowLen_zero_eq_durfee_add (μ : YoungDiagram) :
    μ.rowLen 0 = μ.durfee + μ.durfeeRightArm.colLen 0 := by
  have hiff : ∀ c : ℕ, c < μ.rowLen 0 ↔ c < μ.durfee + μ.durfeeRightArm.colLen 0 := fun c ↦ by
    rw [← μ.mem_iff_lt_rowLen]
    rcases lt_or_ge c μ.durfee with hc | hc
    · have hmem : (0, c) ∈ μ := YoungDiagram.le_durfee_iff_subset.mp le_rfl 0 (by omega) c hc
      simp only [hmem, true_iff]
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hc
      rw [Nat.add_comm j μ.durfee, Nat.add_lt_add_iff_left, ← YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.mem_durfeeRightArm]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lt_self_iff_false _).mp ((hiff (μ.rowLen 0)).mpr hlt)
  · exact (lt_self_iff_false _).mp ((hiff (μ.durfee + μ.durfeeRightArm.colLen 0)).mp hgt)

private lemma colLen_zero_eq_durfee_add (μ : YoungDiagram) :
    μ.colLen 0 = μ.durfee + μ.durfeeBottomLeg.colLen 0 := by
  have h := rowLen_zero_eq_durfee_add μ.transpose
  simpa using h

private lemma mem_restricted_le_iff_rowLen_zero {m d : ℕ} (p : m.Partition) :
    p ∈ Nat.Partition.restricted m (· ≤ d) ↔ (YoungDiagram.ofPartition p).rowLen 0 ≤ d := by
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_contra! hgt
    have hmem : (0, 0) ∈ YoungDiagram.ofPartition p :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hlen : 0 < (YoungDiagram.ofPartition p).rowLens.length := by
      rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]; exact hmem
    have hget : (YoungDiagram.ofPartition p).rowLen 0 ∈ (YoungDiagram.ofPartition p).rowLens := by
      rw [← YoungDiagram.get_rowLens (h := hlen)]; exact List.getElem_mem hlen
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hget
    exact hgt.not_ge (hp _ hget)
  · intro hle x hx
    have hx' : x ∈ (YoungDiagram.ofPartition p).rowLens := by
      rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
    rw [YoungDiagram.rowLens, List.mem_map] at hx'
    obtain ⟨i, _, rfl⟩ := hx'
    exact ((YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le i)).trans hle

private lemma rank_eq_durfee_colLen_sub {n : ℕ} (p : n.Partition) :
    p.rank = ((YoungDiagram.ofPartition p).durfeeRightArm.colLen 0 : ℤ) -
      ((YoungDiagram.ofPartition p).durfeeBottomLeg.colLen 0 : ℤ) := by
  rw [Nat.Partition.rank_def, Nat.Partition.largestPart_eq_rowLen_zero p,
    ← YoungDiagram.colLen_zero_ofPartition p,
    rowLen_zero_eq_durfee_add (YoungDiagram.ofPartition p),
    colLen_zero_eq_durfee_add (YoungDiagram.ofPartition p)]
  omega

private lemma sum_durfee_fiber (n d : ℕ) (hd : d ^ 2 ≤ n) (z : Rˣ) :
    ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.durfee = d),
        ((z ^ p.rank : Rˣ) : R) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (n - d ^ 2),
        (∑ q ∈ Nat.Partition.restricted ab.1 (· ≤ d), (z : R) ^ q.parts.card) *
          (∑ r ∈ Nat.Partition.restricted ab.2 (· ≤ d), ((z⁻¹ : Rˣ) : R) ^ r.parts.card) := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.durfee = d),
      ((YoungDiagram.ofPartition p).durfeeRightArm.card,
        (YoungDiagram.ofPartition p).durfeeBottomLeg.card) ∈
        Finset.HasAntidiagonal.antidiagonal (n - d ^ 2) := by
    intro p hp
    have hd_eq : (YoungDiagram.ofPartition p).durfee = d := (Finset.mem_filter.mp hp).2
    have hcard := (YoungDiagram.ofPartition p).card_eq_durfee_sq_add
    rw [YoungDiagram.card_ofPartition, hd_eq] at hcard
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun p : n.Partition ↦ ((z ^ p.rank : Rˣ) : R))]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have hprod : (∑ q ∈ Nat.Partition.restricted ab.1 (· ≤ d), (z : R) ^ q.parts.card) *
        (∑ r ∈ Nat.Partition.restricted ab.2 (· ≤ d), ((z⁻¹ : Rˣ) : R) ^ r.parts.card) =
      ∑ qr ∈ Nat.Partition.restricted ab.1 (· ≤ d) ×ˢ Nat.Partition.restricted ab.2 (· ≤ d),
        (z : R) ^ qr.1.parts.card * ((z⁻¹ : Rˣ) : R) ^ qr.2.parts.card := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hprod]
  refine Finset.sum_bij
    (fun p hp ↦
      have hcards := Prod.mk.inj (Finset.mem_filter.mp hp).2
      ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition hcards.1,
       (YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hcards.2))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hdur : p.durfee = d := (Finset.mem_filter.mp hp'.1).2
    have hcards := Prod.mk.inj hp'.2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [mem_restricted_le_iff_rowLen_zero, YoungDiagram.ofPartition_toPartition]
      exact (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le.trans_eq hdur
    · rw [mem_restricted_le_iff_rowLen_zero, YoungDiagram.ofPartition_toPartition]
      exact (YoungDiagram.ofPartition p).durfeeBottomLeg_rowLen_zero_le.trans_eq hdur
  · intro p₁ hp₁ p₂ hp₂ h
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have hdur₁ : (YoungDiagram.ofPartition p₁).durfee = d := (Finset.mem_filter.mp hp₁'.1).2
    have hdur₂ : (YoungDiagram.ofPartition p₂).durfee = d := (Finset.mem_filter.mp hp₂'.1).2
    have h1 := congrArg (fun qr : _ × _ ↦ YoungDiagram.ofPartition qr.1) h
    have h2 := congrArg (fun qr : _ × _ ↦ YoungDiagram.ofPartition qr.2) h
    dsimp only at h1 h2
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at h1 h2
    apply YoungDiagram.ofPartition_injective
    have heq := congrArg
      (fun x : {α : YoungDiagram // α.rowLen 0 ≤ d} × {β : YoungDiagram // β.rowLen 0 ≤ d} ↦
        ((YoungDiagram.durfeeDecompEquiv d).symm x).val)
      (show (⟨(YoungDiagram.ofPartition p₁).durfeeRightArm,
          (YoungDiagram.ofPartition p₁).durfeeRightArm_rowLen_zero_le.trans_eq hdur₁⟩,
         ⟨(YoungDiagram.ofPartition p₁).durfeeBottomLeg,
          (YoungDiagram.ofPartition p₁).durfeeBottomLeg_rowLen_zero_le.trans_eq hdur₁⟩) =
        (⟨(YoungDiagram.ofPartition p₂).durfeeRightArm,
          (YoungDiagram.ofPartition p₂).durfeeRightArm_rowLen_zero_le.trans_eq hdur₂⟩,
         ⟨(YoungDiagram.ofPartition p₂).durfeeBottomLeg,
          (YoungDiagram.ofPartition p₂).durfeeBottomLeg_rowLen_zero_le.trans_eq hdur₂⟩) by
        ext1 <;> ext1 <;> [exact h1; exact h2])
    have hl1 : ((YoungDiagram.durfeeDecompEquiv d).symm
        (YoungDiagram.durfeeDecompEquiv d ⟨YoungDiagram.ofPartition p₁, hdur₁⟩)).val =
        YoungDiagram.ofPartition p₁ :=
      congrArg Subtype.val ((YoungDiagram.durfeeDecompEquiv d).left_inv
        ⟨YoungDiagram.ofPartition p₁, hdur₁⟩)
    have hl2 : ((YoungDiagram.durfeeDecompEquiv d).symm
        (YoungDiagram.durfeeDecompEquiv d ⟨YoungDiagram.ofPartition p₂, hdur₂⟩)).val =
        YoungDiagram.ofPartition p₂ :=
      congrArg Subtype.val ((YoungDiagram.durfeeDecompEquiv d).left_inv
        ⟨YoungDiagram.ofPartition p₂, hdur₂⟩)
    rw [← hl1, ← hl2]
    exact heq
  · rintro ⟨q, r⟩ hqr
    simp only [Finset.mem_product] at hqr
    let α := YoungDiagram.ofPartition q
    let β := YoungDiagram.ofPartition r
    have hα : α.rowLen 0 ≤ d := (mem_restricted_le_iff_rowLen_zero q).mp hqr.1
    have hβ : β.rowLen 0 ≤ d := (mem_restricted_le_iff_rowLen_zero r).mp hqr.2
    let μ := YoungDiagram.ofDurfeeDecomp d α β hα hβ
    have hμcard : μ.card = n := by
      rw [YoungDiagram.card_ofDurfeeDecomp, YoungDiagram.card_ofPartition,
        YoungDiagram.card_ofPartition]; omega
    let p := μ.toPartition hμcard
    have hdur : p.durfee = d := by
      rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.durfee_ofDurfeeDecomp]
    have harm : (YoungDiagram.ofPartition p).durfeeRightArm.card = ab.1 := by
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
        YoungDiagram.card_ofPartition]
    have hleg : (YoungDiagram.ofPartition p).durfeeBottomLeg.card = ab.2 := by
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
        YoungDiagram.card_ofPartition]
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hdur, Prod.ext harm hleg⟩
    · ext1 <;> apply YoungDiagram.ofPartition_injective <;> dsimp only
      · rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
      · rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
  · intro p hp
    have hcards := Prod.mk.inj (Finset.mem_filter.mp hp).2
    have hc1 : ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition hcards.1).parts.card =
        (YoungDiagram.ofPartition p).durfeeRightArm.colLen 0 := by
      have hc := YoungDiagram.colLen_zero_ofPartition
        ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition hcards.1)
      rw [YoungDiagram.ofPartition_toPartition] at hc
      exact hc.symm
    have hc2 : ((YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hcards.2).parts.card =
        (YoungDiagram.ofPartition p).durfeeBottomLeg.colLen 0 := by
      have hc := YoungDiagram.colLen_zero_ofPartition
        ((YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hcards.2)
      rw [YoungDiagram.ofPartition_toPartition] at hc
      exact hc.symm
    have hrank_z : ((z ^ p.rank : Rˣ) : R) =
        (z : R) ^ ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition hcards.1).parts.card *
          ((z⁻¹ : Rˣ) : R) ^
            ((YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hcards.2).parts.card := by
      have heq : z ^ p.rank =
          z ^ ((YoungDiagram.ofPartition p).durfeeRightArm.toPartition hcards.1).parts.card *
            z⁻¹ ^
              ((YoungDiagram.ofPartition p).durfeeBottomLeg.toPartition hcards.2).parts.card := by
        rw [rank_eq_durfee_colLen_sub, ← hc1, ← hc2, sub_eq_add_neg, zpow_add, zpow_natCast,
          zpow_neg, zpow_natCast, inv_pow]
      rw [heq, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hrank_z

/-- **Dyson's Durfee-square rank generating identity** (`HasSum` form) over any Hausdorff
topological commutative ring `R` and any unit `z : Rˣ`. -/
theorem hasSum_rankSeries_durfee [TopologicalSpace R] [T2Space R] (z : Rˣ) :
    HasSum (fun d : ℕ ↦ (X : R⟦X⟧) ^ (d ^ 2) *
        invOfUnit (qPochhammer (C (z : R) * X) X d) 1 *
        invOfUnit (qPochhammer (C ((z⁻¹ : Rˣ) : R) * X) X d) 1)
      (rankSeries' z) := by
  let term : ℕ → R⟦X⟧ := fun d ↦ (X : R⟦X⟧) ^ (d ^ 2) *
    invOfUnit (qPochhammer (C (z : R) * X) X d) 1 *
    invOfUnit (qPochhammer (C ((z⁻¹ : Rˣ) : R) * X) X d) 1
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hsupp : ∀ d, n + 1 ≤ d → coeff n (term d) = 0 := fun d hd ↦ by
    have hsq : n + 1 ≤ d ^ 2 := by
      calc n + 1 ≤ d := hd
        _ ≤ d * d := Nat.le_mul_self d
        _ = d ^ 2 := (sq d).symm
    exact X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hsq) _) _)
      n (Nat.lt_succ_self n)
  have heq : ∑ d ∈ Finset.range (n + 1), coeff n (term d) = coeff n (rankSeries' z) := by
    rw [coeff_rankSeries']
    have hsplit : ∑ p : n.Partition, ((z ^ p.rank : Rˣ) : R) =
        ∑ d ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.durfee = d),
            ((z ^ p.rank : Rˣ) : R) :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
        (g := fun p : n.Partition ↦ p.durfee)
        (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_mul_self p.durfee).trans (by rw [← sq]; exact p.durfee_sq_le))))
        (fun p : n.Partition ↦ ((z ^ p.rank : Rˣ) : R))).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases le_or_gt (d ^ 2) n with hd | hd
    · dsimp [term]
      rw [mul_assoc, ← genFun_le_eq_invOfUnit_qPochhammer d (z : R),
        ← genFun_le_eq_invOfUnit_qPochhammer d ((z⁻¹ : Rˣ) : R), coeff_X_pow_mul']
      simp only [hd, ↓reduceIte, coeff_mul]
      simp_rw [coeff_genFun_restricted_pow]
      exact (sum_durfee_fiber n d hd z).symm
    · have h0 : coeff n (term d) = 0 := X_pow_dvd_iff.mp
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hd) _) _)
        n (Nat.lt_succ_self n)
      have hemp : (Finset.univ : Finset n.Partition).filter (fun p ↦ p.durfee = d) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hp
        have hsq := p.durfee_sq_le
        rw [hp] at hsq
        omega
      rw [h0, hemp, Finset.sum_empty]
  rw [← heq]
  exact hasSum_sum_of_ne_finset_zero fun d hd ↦
    hsupp d (Nat.le_of_not_lt (Finset.mem_range.not.mp hd))

/-- **Dyson's Durfee-square rank generating identity** (`tsum` form) over any Hausdorff
topological commutative ring `R` and any unit `z : Rˣ`. -/
theorem rankSeries_eq_tsum_durfee [TopologicalSpace R] [T2Space R] (z : Rˣ) :
    rankSeries' z =
      ∑' d : ℕ, (X : R⟦X⟧) ^ (d ^ 2) *
        invOfUnit (qPochhammer (C (z : R) * X) X d) 1 *
        invOfUnit (qPochhammer (C ((z⁻¹ : Rˣ) : R) * X) X d) 1 :=
  (hasSum_rankSeries_durfee z).tsum_eq.symm

end DysonRank

end PowerSeries

/-! ### Section 2: Watson's Rank Bailey Pair -/

namespace QCalculus

open TauCeti (qPochhammer qPochhammer_def qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_add)

section WatsonRankPair

variable {K : Type*} [Field K]

/-- Watson's rank Bailey $\alpha$-sequence relative to `(1, q)`:
`1` at `r = 0`, and
`(-1)^r * q^{r(r+1)/2} * ((1 - z) / (1 - z * q^r) + (1 - z⁻¹) / (1 - z⁻¹ * q^r))` for `r ≥ 1`. -/
def rankBaileyAlpha (z q : K) (r : ℕ) : K :=
  if r = 0 then 1
  else (-1 : K) ^ r * q ^ (r * (r + 1) / 2) *
    ((1 - z) / (1 - z * q ^ r) + (1 - z⁻¹) / (1 - z⁻¹ * q ^ r))

/-- Definitional unfolding of `QCalculus.rankBaileyAlpha`. -/
theorem rankBaileyAlpha_def (z q : K) (r : ℕ) :
    rankBaileyAlpha z q r =
      if r = 0 then 1
      else (-1 : K) ^ r * q ^ (r * (r + 1) / 2) *
        ((1 - z) / (1 - z * q ^ r) + (1 - z⁻¹) / (1 - z⁻¹ * q ^ r)) :=
  rfl

/-- At `r = 0`, `rankBaileyAlpha z q 0 = 1`. -/
@[simp, grind =]
theorem rankBaileyAlpha_zero (z q : K) : rankBaileyAlpha z q 0 = 1 :=
  rfl

/-- Succ formula for `rankBaileyAlpha`. -/
@[simp, grind =]
theorem rankBaileyAlpha_succ (z q : K) (r : ℕ) :
    rankBaileyAlpha z q (r + 1) =
      (-1 : K) ^ (r + 1) * q ^ ((r + 1) * (r + 2) / 2) *
        ((1 - z) / (1 - z * q ^ (r + 1)) + (1 - z⁻¹) / (1 - z⁻¹ * q ^ (r + 1))) :=
  rfl

/-- Watson's rank Bailey $\beta$-sequence relative to `(1, q)`:
`1 / ((z * q; q)_n * (z⁻¹ * q; q)_n)`. -/
def rankBaileyBeta (z q : K) (n : ℕ) : K :=
  1 / (qPochhammer (z * q) q n * qPochhammer (z⁻¹ * q) q n)

/-- Definitional unfolding of `QCalculus.rankBaileyBeta`. -/
theorem rankBaileyBeta_def (z q : K) (n : ℕ) :
    rankBaileyBeta z q n = 1 / (qPochhammer (z * q) q n * qPochhammer (z⁻¹ * q) q n) :=
  rfl

/-- At `n = 0`, `rankBaileyBeta z q 0 = 1`. -/
@[simp, grind =]
theorem rankBaileyBeta_zero (z q : K) : rankBaileyBeta z q 0 = 1 := by
  simp [rankBaileyBeta_def]

private lemma prod_Ico_one_sub_div_pow {q : K} (hq0 : q ≠ 0) :
    ∀ m : ℕ, 1 ≤ m →
      (1 - (q ^ m)⁻¹) * ∏ k ∈ Finset.Ico 1 m, (1 - q ^ k * (q ^ m)⁻¹) =
        (-1 : K) ^ m * (q ^ (m * (m + 1) / 2))⁻¹ * qPochhammer q q m := by
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction t with
  | zero =>
    simp [qPochhammer_one]
    field_simp
    ring
  | succ t ih =>
    have hsplit : ∏ k ∈ Finset.Ico 1 (t + 2), (1 - q ^ k * (q ^ (t + 2))⁻¹) =
        (1 - (q ^ (t + 1))⁻¹) * ∏ k ∈ Finset.Ico 1 (t + 1), (1 - q ^ k * (q ^ (t + 1))⁻¹) := by
      have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 (t + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.mul_prod_erase _ _ h1_mem, ← Finset.sdiff_singleton_eq_erase]
      congr 1
      · rw [pow_one, pow_succ' q (t + 1), mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
      · refine Finset.prod_nbij (· - 1)
          (fun k hk ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hk
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico,
              Finset.mem_singleton] at hk₁ hk₂
            dsimp at h; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_coe, Finset.mem_Ico] at hj
            refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩), by dsimp⟩
            simp only [Finset.mem_singleton]; omega)
          (fun k hk ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hk
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [Nat.add_sub_cancel, pow_succ' q j, pow_succ' q (t + 1), mul_inv]
            field_simp [hq0])
    have hexp : (t + 2) * (t + 3) / 2 = (t + 1) * (t + 2) / 2 + (t + 2) := by
      have : (t + 2) * (t + 3) = (t + 1) * (t + 2) + 2 * (t + 2) := by ring
      omega
    have ht2 : t + 1 + 1 = t + 2 := rfl
    rw [ht2, hsplit, ih (by omega), qPochhammer_succ (x := q) (q := q) (n := t + 1),
      ← pow_succ', hexp, pow_add, mul_inv, pow_succ (-1 : K)]
    have hq_ne : q ^ (t + 2) ≠ 0 := pow_ne_zero _ hq0
    field_simp
    ring

private lemma prod_Ico_pow_sub {q : K} :
    ∀ m : ℕ, 1 ≤ m →
      (q ^ m - 1) * ∏ k ∈ Finset.Ico 1 m, (q ^ m - q ^ k) =
        (-1 : K) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer q q m := by
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction t with
  | zero => simp [qPochhammer_one]
  | succ t ih =>
    have hsplit : ∏ k ∈ Finset.Ico 1 (t + 2), (q ^ (t + 2) - q ^ k) =
        q ^ (t + 1) * ((q ^ (t + 1) - 1) * ∏ k ∈ Finset.Ico 1 (t + 1), (q ^ (t + 1) - q ^ k)) := by
      have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 (t + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.mul_prod_erase _ _ h1_mem, ← Finset.sdiff_singleton_eq_erase]
      have h1 : q ^ (t + 2) - q ^ 1 = q * (q ^ (t + 1) - 1) := by
        rw [pow_one, pow_succ']; ring
      have hprod : ∏ k ∈ Finset.Ico 1 (t + 2) \ {1}, (q ^ (t + 2) - q ^ k) =
          q ^ t * ∏ j ∈ Finset.Ico 1 (t + 1), (q ^ (t + 1) - q ^ j) := by
        have hcongr : ∏ j ∈ Finset.Ico 1 (t + 1), (q * (q ^ (t + 1) - q ^ j)) =
            q ^ t * ∏ j ∈ Finset.Ico 1 (t + 1), (q ^ (t + 1) - q ^ j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, show t + 1 - 1 = t by omega]
        rw [← hcongr]
        refine Finset.prod_nbij (· - 1)
          (fun k hk ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hk
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico,
              Finset.mem_singleton] at hk₁ hk₂
            dsimp at h; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_coe, Finset.mem_Ico] at hj
            refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩), by dsimp⟩
            simp only [Finset.mem_singleton]; omega)
          (fun k hk ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hk
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [Nat.add_sub_cancel, pow_succ' q j, pow_succ' q (t + 1)]
            ring)
      rw [h1, hprod, pow_succ' q t]
      ring
    have hexp : (t + 2) * (t + 1) / 2 = (t + 1) * t / 2 + (t + 1) := by
      have : (t + 2) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
      omega
    have ht2 : t + 1 + 1 = t + 2 := rfl
    rw [ht2, hsplit, ih (by omega), qPochhammer_succ (x := q) (q := q) (n := t + 1), ← pow_succ',
      show (t + 2) - 1 = t + 1 by omega, show (t + 1) - 1 = t by omega, hexp, pow_add,
      pow_succ (-1 : K)]
    ring

private lemma prod_Icc_qPochhammer_shift (a q : K) (m n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (1 - a * q ^ (m + k)) =
      ∏ j ∈ Finset.range n, (1 - (a * q ^ (m + 1)) * q ^ j) := by
  refine Finset.prod_nbij (· - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp at h; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      (by rw [Finset.mem_coe, Finset.mem_range] at hj; omega)), by dsimp⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, show m + (j + 1) = m + 1 + j by omega, pow_add, mul_assoc])

private lemma prod_Ioc_one_sub_div_pow {q : K} (hq0 : q ≠ 0) (m n : ℕ) (hmn : m ≤ n) :
    ∏ k ∈ Finset.Ioc m n, (1 - q ^ k * (q ^ m)⁻¹) = qPochhammer q q (n - m) := by
  rw [qPochhammer_def]
  refine Finset.prod_nbij (fun k ↦ k - m - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂; dsimp at h; omega)
    (fun j hj ↦ ⟨m + j + 1, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
      (by rw [Finset.mem_coe, Finset.mem_range] at hj; omega)), by dsimp; omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Ioc] at hk
      have hkm : k = m + (k - m - 1 + 1) := by omega
      nth_rw 1 [hkm]
      rw [pow_add, mul_assoc, mul_comm (q ^ (k - m - 1 + 1)), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero m hq0), one_mul, pow_succ'])

private lemma prod_Ioc_pow_sub (q : K) (m n : ℕ) (hmn : m ≤ n) :
    ∏ k ∈ Finset.Ioc m n, (q ^ m - q ^ k) =
      q ^ (m * (n - m)) * qPochhammer q q (n - m) := by
  have hcongr : ∏ j ∈ Finset.range (n - m), (q ^ m * (1 - q * q ^ j)) =
      q ^ (m * (n - m)) * qPochhammer q q (n - m) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, qPochhammer_def]
  rw [← hcongr]
  refine Finset.prod_nbij (fun k ↦ k - m - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂; dsimp at h; omega)
    (fun j hj ↦ ⟨m + j + 1, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
      (by rw [Finset.mem_coe, Finset.mem_range] at hj; omega)), by dsimp; omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Ioc] at hk
      have hkm : k = m + (k - m - 1 + 1) := by omega
      nth_rw 1 [hkm]
      rw [pow_add, pow_succ', mul_sub, mul_one])

private lemma erase_Icc_eq_Ico_union_Ioc (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (Finset.Icc 1 n).erase m = Finset.Ico 1 m ∪ Finset.Ioc m n := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
  omega

/-- **Watson's rank Bailey pair identity** over an arbitrary field `K`:
for any `z, q : K` with `z ≠ 0` and `(q; q)_m ≠ 0`, `(z * q; q)_m ≠ 0`, `(z⁻¹ * q; q)_m ≠ 0` for
all `m`, `(rankBaileyAlpha z q, rankBaileyBeta z q)` is a Bailey pair relative to `(1, q)`. -/
theorem isBaileyPair_rank {z q : K}
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (hz : z ≠ 0)
    (hzq : ∀ m : ℕ, qPochhammer (z * q) q m ≠ 0)
    (hzqInv : ∀ m : ℕ, qPochhammer (z⁻¹ * q) q m ≠ 0) :
    IsBaileyPair 1 q (rankBaileyAlpha z q) (rankBaileyBeta z q) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rankBaileyBeta_zero]
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Finset.sum_range_succ']
    have hsum0 : ∑ r ∈ Finset.range n, rankBaileyAlpha z 0 (r + 1) /
        (qPochhammer (1 * 0) 0 (n + (r + 1)) * qPochhammer 0 0 (n - (r + 1))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hpos : 0 < (r + 1) * (r + 2) / 2 := by
          have : 2 ≤ (r + 1) * (r + 2) := by nlinarith
          omega
        simp [rankBaileyAlpha_succ, zero_pow hpos.ne']
    rw [hsum0, zero_add]
    simp [rankBaileyBeta_def]
  have hqk_ne_one : ∀ k : ℕ, 1 ≤ k → q ^ k ≠ 1 := fun k hk h1 ↦ by
    have hnz := hq k
    rw [qPochhammer_def, Finset.prod_ne_zero_iff] at hnz
    have hmem := hnz (k - 1) (Finset.mem_range.mpr (by omega))
    rw [← pow_succ', show k - 1 + 1 = k by omega, h1, sub_self] at hmem
    exact hmem rfl
  let facL (r : ℕ) : Polynomial K :=
    ∏ k ∈ (Finset.Icc 1 n).erase r, (1 - Polynomial.C (q ^ k) * Polynomial.X)
  let facR (r : ℕ) : Polynomial K :=
    ∏ k ∈ (Finset.Icc 1 n).erase r, (Polynomial.X - Polynomial.C (q ^ k))
  let P : Polynomial K :=
    Polynomial.X ^ n -
      Polynomial.C (qPochhammer q q n * qPochhammer q q n)⁻¹ * (facL 0 * facR 0) -
      ∑ r ∈ Finset.Icc 1 n,
        Polynomial.C ((-1 : K) ^ r * q ^ (r * (r + 1) / 2) /
            (qPochhammer q q (n + r) * qPochhammer q q (n - r))) *
          ((1 - Polynomial.X) * facL r * facR 0 + (Polynomial.X - 1) * facL 0 * facR r)
  have hdeg_facL : ∀ r, (facL r).natDegree ≤ ((Finset.Icc 1 n).erase r).card := fun r ↦ by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∑ k ∈ (Finset.Icc 1 n).erase r,
        (1 - Polynomial.C (q ^ k) * Polynomial.X).natDegree ≤
        ∑ _k ∈ (Finset.Icc 1 n).erase r, 1 :=
      Finset.sum_le_sum fun k _ ↦ (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    simpa using hle
  have hdeg_facR : ∀ r, (facR r).natDegree ≤ ((Finset.Icc 1 n).erase r).card := fun r ↦ by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∑ k ∈ (Finset.Icc 1 n).erase r,
        (Polynomial.X - Polynomial.C (q ^ k)).natDegree ≤
        ∑ _k ∈ (Finset.Icc 1 n).erase r, 1 :=
      Finset.sum_le_sum fun k _ ↦
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    simpa using hle
  have hcard0 : ((Finset.Icc 1 n).erase 0).card = n := by
    rw [Finset.erase_eq_of_notMem (by simp), Nat.card_Icc]; omega
  have hcard_r : ∀ r ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).erase r).card = n - 1 := fun r hr ↦ by
    rw [Finset.card_erase_of_mem hr, Nat.card_Icc]; omega
  have hdegP : P.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp; omega) ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_mul_le).trans ?_)
      have h1 := hdeg_facL 0
      have h2 := hdeg_facR 0
      omega
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr ↦ ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ ?_))
      · have hd1 : (1 - Polynomial.X : Polynomial K).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        have h1 := hdeg_facL r
        have h2 := hdeg_facR 0
        have hc := hcard_r r hr
        exact Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add Polynomial.natDegree_mul_le h2 |>.trans (by omega))
      · have hd2 : (Polynomial.X - 1 : Polynomial K).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        have h1 := hdeg_facL 0
        have h2 := hdeg_facR r
        have hc := hcard_r r hr
        exact Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add Polynomial.natDegree_mul_le h2 |>.trans (by omega))
  have heval_facL : ∀ r (x : K),
      (facL r).eval x = ∏ k ∈ (Finset.Icc 1 n).erase r, (1 - q ^ k * x) := fun r x ↦ by
    simp [facL, Polynomial.eval_prod]
  have heval_facR : ∀ r (x : K),
      (facR r).eval x = ∏ k ∈ (Finset.Icc 1 n).erase r, (x - q ^ k) := fun r x ↦ by
    simp [facR, Polynomial.eval_prod]
  have hIcc_qPoch : ∀ m : ℕ, ∏ k ∈ Finset.Icc 1 m, (1 - q ^ k) = qPochhammer q q m := fun m ↦ by
    simpa [qPochhammer_def] using prod_Icc_qPochhammer_shift 1 q 0 m
  have hroot_one : P.IsRoot 1 := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      heval_facL, heval_facR, Finset.erase_eq_of_notMem (by simp)]
    simp only [mul_one, hIcc_qPoch]
    have hsum0 : (∑ r ∈ Finset.Icc 1 n,
        Polynomial.C ((-1 : K) ^ r * q ^ (r * (r + 1) / 2) /
            (qPochhammer q q (n + r) * qPochhammer q q (n - r))) *
          ((1 - Polynomial.X) * facL r * facR 0 +
            (Polynomial.X - 1) * facL 0 * facR r)).eval 1 = 0 := by
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_eq_zero fun r _ ↦ by simp
    rw [hsum0, sub_zero, inv_mul_cancel₀ (mul_ne_zero (hq n) (hq n)), sub_self]
  have hroot_inv : ∀ m ∈ Finset.Icc 1 n, P.IsRoot ((q ^ m)⁻¹) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hL0 : (facL 0).eval ((q ^ m)⁻¹) = 0 := by
      rw [heval_facL, Finset.erase_eq_of_notMem (by simp)]
      exact Finset.prod_eq_zero hm (by rw [mul_inv_cancel₀ (pow_ne_zero m hq0), sub_self])
    have hL_ne : ∀ r ∈ Finset.Icc 1 n, r ≠ m → (facL r).eval ((q ^ m)⁻¹) = 0 := fun r _ hne ↦ by
      rw [heval_facL]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hm⟩)
        (by rw [mul_inv_cancel₀ (pow_ne_zero m hq0), sub_self])
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, hL0,
      zero_mul, mul_zero, sub_zero, Polynomial.eval_finsetSum,
      Finset.sum_eq_single m (fun r hr hne ↦ by
        simp [Polynomial.eval_mul, Polynomial.eval_add, hL0, hL_ne r hr hne])
        (fun hnot ↦ absurd hm hnot)]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, hL0, mul_zero, zero_mul, add_zero]
    have h0_notMem : 0 ∉ Finset.Icc 1 n := by simp
    rw [heval_facL, heval_facR, Finset.erase_eq_of_notMem h0_notMem,
      erase_Icc_eq_Ico_union_Ioc m n hm1 hmn,
      Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega)]
    have hR : ∏ k ∈ Finset.Icc 1 n, ((q ^ m)⁻¹ - q ^ k) =
        ((q ^ m)⁻¹) ^ n * (qPochhammer (q ^ (m + 1)) q n) := by
      have hcongr : ∏ k ∈ Finset.Icc 1 n, ((q ^ m)⁻¹ - q ^ k) =
          ∏ k ∈ Finset.Icc 1 n, ((q ^ m)⁻¹ * (1 - 1 * q ^ (m + k))) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [one_mul, mul_sub, mul_one, pow_add, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero m hq0), one_mul]
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega, prod_Icc_qPochhammer_shift, one_mul, qPochhammer_def]
    have hL_Ico := prod_Ico_one_sub_div_pow hq0 m hm1
    have hL_Ioc := prod_Ioc_one_sub_div_pow hq0 m n hmn
    have hqP_add : qPochhammer q q m * qPochhammer (q ^ (m + 1)) q n = qPochhammer q q (n + m) := by
      rw [add_comm n m, qPochhammer_add, ← pow_succ']
    have hm_ne : qPochhammer q q m ≠ 0 := hq m
    have hnm_ne : qPochhammer q q (n + m) ≠ 0 := hq (n + m)
    have hsub_ne : qPochhammer q q (n - m) ≠ 0 := hq (n - m)
    have hqpow_ne : q ^ (m * (m + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
    calc ((q ^ m)⁻¹) ^ n -
          (-1 : K) ^ m * q ^ (m * (m + 1) / 2) /
              (qPochhammer q q (n + m) * qPochhammer q q (n - m)) *
            ((1 - (q ^ m)⁻¹) *
              ((∏ k ∈ Finset.Ico 1 m, (1 - q ^ k * (q ^ m)⁻¹)) *
                ∏ k ∈ Finset.Ioc m n, (1 - q ^ k * (q ^ m)⁻¹)) *
              ∏ k ∈ Finset.Icc 1 n, ((q ^ m)⁻¹ - q ^ k))
        = ((q ^ m)⁻¹) ^ n -
            (-1 : K) ^ m * q ^ (m * (m + 1) / 2) /
                (qPochhammer q q (n + m) * qPochhammer q q (n - m)) *
              (((-1 : K) ^ m * (q ^ (m * (m + 1) / 2))⁻¹ * qPochhammer q q m) *
                qPochhammer q q (n - m) * (((q ^ m)⁻¹) ^ n * qPochhammer (q ^ (m + 1)) q n)) := by
            rw [← mul_assoc (1 - (q ^ m)⁻¹), hL_Ico, hL_Ioc, hR]
      _ = ((q ^ m)⁻¹) ^ n -
            ((-1 : K) ^ m * (-1 : K) ^ m) *
              (q ^ (m * (m + 1) / 2) * (q ^ (m * (m + 1) / 2))⁻¹) *
              ((qPochhammer q q m * qPochhammer (q ^ (m + 1)) q n) * qPochhammer q q (n - m)) /
                (qPochhammer q q (n + m) * qPochhammer q q (n - m)) * ((q ^ m)⁻¹) ^ n := by
            ring
      _ = 0 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_inv_cancel₀ hqpow_ne,
              hqP_add, one_mul, mul_div_cancel_right₀ _ (mul_ne_zero hnm_ne hsub_ne), one_mul,
              sub_self]
  have hroot_pos : ∀ m ∈ Finset.Icc 1 n, P.IsRoot (q ^ m) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hR0 : (facR 0).eval (q ^ m) = 0 := by
      rw [heval_facR, Finset.erase_eq_of_notMem (by simp)]
      exact Finset.prod_eq_zero hm (sub_self _)
    have hR_ne : ∀ r ∈ Finset.Icc 1 n, r ≠ m → (facR r).eval (q ^ m) = 0 := fun r _ hne ↦ by
      rw [heval_facR]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hm⟩) (sub_self _)
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, hR0,
      mul_zero, mul_zero, sub_zero, Polynomial.eval_finsetSum,
      Finset.sum_eq_single m (fun r hr hne ↦ by
        simp [Polynomial.eval_mul, Polynomial.eval_add, hR0, hR_ne r hr hne])
        (fun hnot ↦ absurd hm hnot)]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, hR0, mul_zero, zero_add]
    rw [heval_facL, heval_facR, Finset.erase_eq_of_notMem (by simp),
      erase_Icc_eq_Ico_union_Ioc m n hm1 hmn,
      Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega)]
    have hL : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k * q ^ m) = qPochhammer (q ^ (m + 1)) q n := by
      have hcongr : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k * q ^ m) =
          ∏ k ∈ Finset.Icc 1 n, (1 - 1 * q ^ (m + k)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [one_mul, pow_add, mul_comm (q ^ m)]
      rw [hcongr, prod_Icc_qPochhammer_shift, one_mul, qPochhammer_def]
    have hR_Ico := prod_Ico_pow_sub (q := q) m hm1
    have hR_Ioc := prod_Ioc_pow_sub q m n hmn
    have hqP_add : qPochhammer q q m * qPochhammer (q ^ (m + 1)) q n = qPochhammer q q (n + m) := by
      rw [add_comm n m, qPochhammer_add, ← pow_succ']
    have hexp_sq : m * (m + 1) / 2 + m * (m - 1) / 2 + m * (n - m) = m * n := by
      have hm_eq : m * (m + 1) / 2 + m * (m - 1) / 2 = m * m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
        obtain ⟨a, ha⟩ : ∃ a, (k + 1) * (k + 2) = 2 * a := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * (t + 1), by ring⟩
          · exact ⟨(t + 1) * (2 * t + 3), by ring⟩
        obtain ⟨b, hb⟩ : ∃ b, (k + 1) * k = 2 * b := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(2 * t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        have hsum : (k + 1) * (k + 2) + (k + 1) * k = 2 * ((k + 1) * (k + 1)) := by ring
        rw [Nat.add_sub_cancel, ha, hb]
        omega
      have h3 : m * m + m * (n - m) = m * n := by
        rw [← mul_add, Nat.add_sub_of_le hmn]
      omega
    have hq_exp : q ^ (m * (m + 1) / 2) * q ^ (m * (m - 1) / 2) * q ^ (m * (n - m)) =
        (q ^ m) ^ n := by
      rw [← pow_add, ← pow_add, hexp_sq, pow_mul]
    have hnm_ne : qPochhammer q q (n + m) ≠ 0 := hq (n + m)
    have hsub_ne : qPochhammer q q (n - m) ≠ 0 := hq (n - m)
    calc (q ^ m) ^ n -
          (-1 : K) ^ m * q ^ (m * (m + 1) / 2) /
              (qPochhammer q q (n + m) * qPochhammer q q (n - m)) *
            ((q ^ m - 1) * (∏ k ∈ Finset.Icc 1 n, (1 - q ^ k * q ^ m)) *
              ((∏ k ∈ Finset.Ico 1 m, (q ^ m - q ^ k)) * ∏ k ∈ Finset.Ioc m n, (q ^ m - q ^ k)))
        = (q ^ m) ^ n -
            (-1 : K) ^ m * q ^ (m * (m + 1) / 2) /
                (qPochhammer q q (n + m) * qPochhammer q q (n - m)) *
              (qPochhammer (q ^ (m + 1)) q n *
                ((-1 : K) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer q q m) *
                (q ^ (m * (n - m)) * qPochhammer q q (n - m))) := by
            rw [hL]
            have hassoc : (q ^ m - 1) * qPochhammer (q ^ (m + 1)) q n *
                  ((∏ k ∈ Finset.Ico 1 m, (q ^ m - q ^ k)) *
                    ∏ k ∈ Finset.Ioc m n, (q ^ m - q ^ k)) =
                qPochhammer (q ^ (m + 1)) q n *
                  ((q ^ m - 1) * ∏ k ∈ Finset.Ico 1 m, (q ^ m - q ^ k)) *
                  ∏ k ∈ Finset.Ioc m n, (q ^ m - q ^ k) := by ring
            rw [hassoc, hR_Ico, hR_Ioc]
      _ = (q ^ m) ^ n -
            ((-1 : K) ^ m * (-1 : K) ^ m) *
              (q ^ (m * (m + 1) / 2) * q ^ (m * (m - 1) / 2) * q ^ (m * (n - m))) *
              ((qPochhammer q q m * qPochhammer (q ^ (m + 1)) q n) * qPochhammer q q (n - m)) /
                (qPochhammer q q (n + m) * qPochhammer q q (n - m)) := by
            ring
      _ = 0 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, hq_exp, hqP_add, one_mul,
              mul_div_cancel_right₀ _ (mul_ne_zero hnm_ne hsub_ne), sub_self]
  have hP_zero : P = 0 := by
    classical
    by_contra hPne
    have hinj : Set.InjOn (fun j : ℤ ↦ q ^ j) (Finset.Icc (-(n : ℤ)) (n : ℤ) : Set ℤ) := by
      intro i _ j _ hij
      dsimp only at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : q ^ (j - i) = 1 := by
          rw [zpow_sub₀ hq0, hij, div_self (zpow_ne_zero j hq0)]
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j - i)
        have hk1 : 1 ≤ k := by omega
        rw [hk, zpow_natCast] at h1
        exact hqk_ne_one k hk1 h1
      · have h1 : q ^ (i - j) = 1 := by
          rw [zpow_sub₀ hq0, hij, div_self (zpow_ne_zero j hq0)]
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i - j)
        have hk1 : 1 ≤ k := by omega
        rw [hk, zpow_natCast] at h1
        exact hqk_ne_one k hk1 h1
    let pts : Finset K := (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun j : ℤ ↦ q ^ j)
    have hcard_pts : pts.card = 2 * n + 1 := by
      rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
      omega
    have hsub : pts.val ⊆ P.roots := by
      intro x hx
      have hx' : x ∈ pts := hx
      rw [Finset.mem_image] at hx'
      obtain ⟨j, hj, rfl⟩ := hx'
      rw [Polynomial.mem_roots hPne]
      rw [Finset.mem_Icc] at hj
      rcases lt_trichotomy j 0 with hj_neg | rfl | hj_pos
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -j)
        have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hq_eq : q ^ j = (q ^ m)⁻¹ := by
          rw [show j = -((m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        rw [hq_eq]
        exact hroot_inv m hmem
      · simpa using hroot_one
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
        have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hm, zpow_natCast]
        exact hroot_pos m hmem
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    omega
  have hPz := congrArg (Polynomial.eval z) hP_zero
  rw [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    heval_facL, heval_facR, Finset.erase_eq_of_notMem (by simp)] at hPz
  have hL_z : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k * z) = qPochhammer (z * q) q n := by
    have hcongr : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k * z) =
        ∏ k ∈ Finset.Icc 1 n, (1 - z * q ^ (0 + k)) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [zero_add, mul_comm]
    rw [hcongr, prod_Icc_qPochhammer_shift, zero_add, pow_one, qPochhammer_def]
  have hR_z : ∏ k ∈ Finset.Icc 1 n, (z - q ^ k) = z ^ n * qPochhammer (z⁻¹ * q) q n := by
    have hcongr : ∏ k ∈ Finset.Icc 1 n, (z - q ^ k) =
        ∏ k ∈ Finset.Icc 1 n, (z * (1 - z⁻¹ * q ^ (0 + k))) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zero_add, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega, prod_Icc_qPochhammer_shift, zero_add, pow_one, qPochhammer_def]
  have hDz_ne : (qPochhammer (z * q) q n * (z ^ n * qPochhammer (z⁻¹ * q) q n)) ≠ 0 :=
    mul_ne_zero (hzq n) (mul_ne_zero (pow_ne_zero n hz) (hzqInv n))
  rw [hL_z, hR_z, Polynomial.eval_finsetSum] at hPz
  have hdiv := congrArg (· / (qPochhammer (z * q) q n * (z ^ n * qPochhammer (z⁻¹ * q) q n))) hPz
  rw [zero_div, sub_div, sub_div, Finset.sum_div, sub_eq_zero] at hdiv
  rw [rankBaileyBeta_def, Finset.sum_range_succ']
  have hterm0 : rankBaileyAlpha z q 0 / (qPochhammer (1 * q) q (n + 0) * qPochhammer q q (n - 0)) =
      (qPochhammer q q n * qPochhammer q q n)⁻¹ *
        (qPochhammer (z * q) q n * (z ^ n * qPochhammer (z⁻¹ * q) q n)) /
        (qPochhammer (z * q) q n * (z ^ n * qPochhammer (z⁻¹ * q) q n)) := by
    rw [rankBaileyAlpha_zero, one_mul, add_zero, Nat.sub_zero, one_div,
      mul_div_cancel_right₀ _ hDz_ne]
  have hterm_pos : ∑ r ∈ Finset.range n,
        rankBaileyAlpha z q (r + 1) /
          (qPochhammer (1 * q) q (n + (r + 1)) * qPochhammer q q (n - (r + 1))) =
      ∑ r ∈ Finset.Icc 1 n,
        (Polynomial.C ((-1 : K) ^ r * q ^ (r * (r + 1) / 2) /
            (qPochhammer q q (n + r) * qPochhammer q q (n - r))) *
          ((1 - Polynomial.X) * facL r * facR 0 +
            (Polynomial.X - 1) * facL 0 * facR r)).eval z /
        (qPochhammer (z * q) q n * (z ^ n * qPochhammer (z⁻¹ * q) q n)) := by
    refine Finset.sum_nbij (· + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hr; omega))
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun r hr ↦ ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by rw [Finset.mem_coe, Finset.mem_Icc] at hr; omega)),
        by rw [Finset.mem_coe, Finset.mem_Icc] at hr; dsimp; omega⟩)
      (fun r hr ↦ ?_)
    have hr1 : 1 ≤ r + 1 := by omega
    have hrn : r + 1 ≤ n := by rw [Finset.mem_range] at hr; omega
    have hr_mem : r + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
    have hL_r : (1 - z * q ^ (r + 1)) * (facL (r + 1)).eval z = qPochhammer (z * q) q n := by
      rw [heval_facL, ← hL_z, mul_comm z (q ^ (r + 1)),
        ← Finset.mul_prod_erase (Finset.Icc 1 n) _ hr_mem]
    have hR_r : (z - q ^ (r + 1)) * (facR (r + 1)).eval z =
        z ^ n * qPochhammer (z⁻¹ * q) q n := by
      rw [heval_facR, ← hR_z, ← Finset.mul_prod_erase (Finset.Icc 1 n) _ hr_mem]
    have h1zq : 1 - z * q ^ (r + 1) ≠ 0 := fun h0 ↦ by
      have hp : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k * z) = 0 :=
        Finset.prod_eq_zero hr_mem (show 1 - q ^ (r + 1) * z = 0 by rw [mul_comm _ z, h0])
      rw [hL_z] at hp
      exact hzq n hp
    have hz_q : z - q ^ (r + 1) ≠ 0 := fun h0 ↦ by
      have hp : ∏ k ∈ Finset.Icc 1 n, (z - q ^ k) = 0 := Finset.prod_eq_zero hr_mem h0
      rw [hR_z] at hp
      exact mul_ne_zero (pow_ne_zero n hz) (hzqInv n) hp
    have hinv_z : (1 - z⁻¹) / (1 - z⁻¹ * q ^ (r + 1)) = (z - 1) / (z - q ^ (r + 1)) := by
      field_simp [hz, hz_q]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    have hL_sub : (facL (r + 1)).eval z = qPochhammer (z * q) q n / (1 - z * q ^ (r + 1)) := by
      rw [eq_div_iff h1zq, mul_comm, hL_r]
    have hR_sub : (facR (r + 1)).eval z =
        (z ^ n * qPochhammer (z⁻¹ * q) q n) / (z - q ^ (r + 1)) := by
      rw [eq_div_iff hz_q, mul_comm, hR_r]
    have hL0_eval : (facL 0).eval z = qPochhammer (z * q) q n := by
      rw [heval_facL, Finset.erase_eq_of_notMem (by simp), hL_z]
    have hR0_eval : (facR 0).eval z = z ^ n * qPochhammer (z⁻¹ * q) q n := by
      rw [heval_facR, Finset.erase_eq_of_notMem (by simp), hR_z]
    rw [hL_sub, hR_sub, hL0_eval, hR0_eval, rankBaileyAlpha_succ, hinv_z, one_mul]
    rw [show r + 1 + 1 = r + 2 by omega]
    set Q1 := qPochhammer (z * q) q n
    set Q2 := qPochhammer (z⁻¹ * q) q n
    have hQ1 : Q1 ≠ 0 := hzq n
    have hQ2 : Q2 ≠ 0 := hzqInv n
    field_simp [hz, hQ1, hQ2, h1zq, hz_q]
  have hLHS : 1 / (qPochhammer (z * q) q n * qPochhammer (z⁻¹ * q) q n) =
      z ^ n / (qPochhammer (z * q) q n * (z ^ n * qPochhammer (z⁻¹ * q) q n)) := by
    set Q1 := qPochhammer (z * q) q n
    set Q2 := qPochhammer (z⁻¹ * q) q n
    have hQ1 : Q1 ≠ 0 := hzq n
    have hQ2 : Q2 ≠ 0 := hzqInv n
    field_simp [hQ1, hQ2, pow_ne_zero n hz]
  rw [hLHS, eq_add_of_sub_eq hdiv, hterm0, hterm_pos, add_comm]

/-- **Unconditional Laurent series specialization of Watson's rank Bailey pair** over
`F := LaurentSeries (RatFunc ℚ)`, with `q := (PowerSeries.X : (RatFunc ℚ)⟦X⟧)` and
`z := HahnSeries.C (RatFunc.X : RatFunc ℚ)`. -/
theorem isBaileyPair_rank_laurentSeries :
    IsBaileyPair (1 : LaurentSeries (RatFunc ℚ))
      ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : LaurentSeries (RatFunc ℚ))
      (rankBaileyAlpha (HahnSeries.C (RatFunc.X : RatFunc ℚ))
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : LaurentSeries (RatFunc ℚ)))
      (rankBaileyBeta (HahnSeries.C (RatFunc.X : RatFunc ℚ))
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : LaurentSeries (RatFunc ℚ))) := by
  let F := LaurentSeries (RatFunc ℚ)
  let q : F := (PowerSeries.X : (RatFunc ℚ)⟦X⟧)
  let z : F := HahnSeries.C (RatFunc.X : RatFunc ℚ)
  have hq_eq : q = HahnSeries.single (1 : ℤ) (1 : RatFunc ℚ) := PowerSeries.coe_X
  have hq_pow : ∀ k : ℕ, 1 ≤ k → (q ^ k).coeff 0 = 0 := fun k hk ↦ by
    rw [hq_eq, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
      HahnSeries.coeff_single_of_ne (by omega)]
  have hq_ne : ∀ m : ℕ, qPochhammer q q m ≠ 0 := fun m ↦ by
    rw [ne_eq, TauCeti.qPochhammer_eq_zero_iff]
    rintro ⟨k, _, h0⟩
    have hcoeff := congrArg (fun x : F ↦ x.coeff 0) h0
    rw [← pow_succ', hq_pow (k + 1) (by omega), HahnSeries.coeff_one] at hcoeff
    simp at hcoeff
  have hz_ne : z ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : F ↦ x.coeff 0) h0
    simp [z, RatFunc.X_ne_zero] at hc
  have hC_mul_q : ∀ (a : RatFunc ℚ) (m : ℕ), qPochhammer (HahnSeries.C a * q) q m ≠ 0 :=
    fun a m ↦ by
      rw [ne_eq, TauCeti.qPochhammer_eq_zero_iff]
      rintro ⟨k, _, h0⟩
      have hcoeff := congrArg (fun x : F ↦ x.coeff 0) h0
      have hq1 : (HahnSeries.C a * q * q ^ k).coeff 0 = 0 := by
        rw [mul_assoc, ← pow_succ', hq_eq, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
          HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
          HahnSeries.coeff_single_of_ne (by omega)]
      rw [hq1, HahnSeries.coeff_one] at hcoeff
      simp at hcoeff
  have hzinv : z⁻¹ = HahnSeries.C (RatFunc.X : RatFunc ℚ)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  refine isBaileyPair_rank hq_ne hz_ne (hC_mul_q RatFunc.X) ?_
  rw [hzinv]
  exact hC_mul_q (RatFunc.X)⁻¹

/-- Concrete rational active-hypothesis witness for Watson's rank Bailey pair over `ℚ` at
`z = 3` and `q = 1 / 2`, together with `rankBaileyAlpha (3 : ℚ) (1 / 2) 1 ≠ 0`. -/
theorem isBaileyPair_rank_rat_witness :
    IsBaileyPair (1 : ℚ) (1 / 2) (rankBaileyAlpha 3 (1 / 2)) (rankBaileyBeta 3 (1 / 2)) ∧
      rankBaileyAlpha (3 : ℚ) (1 / 2) 1 ≠ 0 := by
  have hpow_ne : ∀ (a : ℚ) (ha : ∀ k : ℕ, a * (1 / 2 : ℚ) ^ k ≠ 1) (m : ℕ),
      qPochhammer a (1 / 2) m ≠ 0 := fun a ha m ↦ by
    rw [ne_eq, TauCeti.qPochhammer_eq_zero_iff]
    rintro ⟨k, _, h0⟩
    exact ha k h0
  have h1 : ∀ k : ℕ, (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ k ≠ 1 := fun k hk ↦ by
    have hle : (1 / 2 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h3 : ∀ k : ℕ, (3 * (1 / 2 : ℚ)) * (1 / 2 : ℚ) ^ k ≠ 1 := fun k hk ↦ by
    have hpow : (1 / 2 : ℚ) ^ k ≠ 2 / 3 := by
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · have hle : (1 / 2 : ℚ) ^ (k + 2) ≤ (1 / 2 : ℚ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
    apply hpow
    linarith
  have h3inv : ∀ k : ℕ, ((3 : ℚ)⁻¹ * (1 / 2 : ℚ)) * (1 / 2 : ℚ) ^ k ≠ 1 := fun k hk ↦ by
    have hle : (1 / 2 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨isBaileyPair_rank (hpow_ne (1 / 2) h1) (by norm_num) (hpow_ne _ h3) (hpow_ne _ h3inv),
    ?_⟩
  norm_num [rankBaileyAlpha_succ]

end WatsonRankPair

end QCalculus
