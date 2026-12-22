/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Perfectoid.TiltField
public import PaperLib.RingTheory.Valuation.Defectless
public import TauCeti.RingTheory.HahnSeries.Map

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.WellQuasiOrder

/-!
# Rank-One Hahn Series Fields as Perfectoid Fields

This module equips Hahn series fields `k⟦Γ⟧` over a rank-one ordered abelian group
`(Γ, ι : Γ ↪+ ℝ)` with their canonical complete ultrametric normed field structure
`PaperLib.PerfectoidField.RankOneHahn Γ k`, proves that `k⟦Γ⟧` is perfect in characteristic
`p > 0` whenever `k` is perfect and `Γ` is `p`-divisible, and deduces
`TauCeti.Perfectoid.IsPerfectoidField p (RankOneHahn Γ k)` under standard Lean axioms.

It also constructs the localized value group `ℤ[1/p] ⊆ ℚ` (`PaperLib.PerfectoidField.ZInvP p`),
proves its `p`-divisibility and prime-to-`p` non-divisibility of every nonzero element, and
provides a sharpness counterexample showing that discrete value groups such as `ℤ` do not yield
perfectoid Hahn series fields.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.PerfectoidField.RankOneAdditiveGroup`: class equipping a nontrivial ordered abelian
  group `Γ` with a strictly monotone additive embedding into `ℝ`.
* `PaperLib.PerfectoidField.RankOneHahn`: wrapper around `k⟦Γ⟧` carrying `Field`,
  `NontriviallyNormedField`, `IsUltrametricDist`, `CompleteSpace`, and (when
  `[CharP k p] [PerfectField k]` and `Γ` is `p`-divisible)
  `TauCeti.Perfectoid.IsPerfectoidField p`.
* `PaperLib.PerfectoidField.ZInvP`: the subring `ℤ[1/p] ⊆ ℚ`.

## Main results

* `PaperLib.HahnSeries.pow_char_eq_embDomain_map`: Frobenius formula on `k⟦Γ⟧` in
  characteristic `p`.
* `PaperLib.HahnSeries.perfectRing_of_divisible`, `PaperLib.HahnSeries.perfectField_of_divisible`:
  `k⟦Γ⟧` is a `PerfectRing` / `PerfectField` at `p` when `k` is a characteristic-`p`
  `PerfectRing` / `PerfectField` and `Γ` is `p`-divisible.
* `PaperLib.PerfectoidField.RankOneHahn.isPerfectoidField`: `RankOneHahn Γ k` is a perfectoid
  field at `p` when `[CharP k p] [PerfectField k]` and `Γ` is `p`-divisible.
* `PaperLib.PerfectoidField.RankOneHahn.valuationSubringEquiv`,
  `PaperLib.PerfectoidField.RankOneHahn.residueFieldEquiv`: canonical identifications of the
  valuation subring and residue field `ResidueField (valuationSubring (RankOneHahn Γ k)) ≃+* k`.
* `PaperLib.PerfectoidField.RankOneHahn.exists_pow_eq_valueGroup_iff`: `m`-divisibility of the
  multiplicative value group is equivalent to `m`-divisibility of `Γ`.
* `PaperLib.PerfectoidField.exists_prime_ne_not_nsmul_zInvP`: every nonzero element of `ℤ[1/p]`
  fails to be divisible by some prime `q ≠ p`.
* `PaperLib.PerfectoidField.not_isPerfectoidField_rankOneHahn_int`: `RankOneHahn ℤ (ZMod p)` is
  not perfectoid.

## References

* B. Poonen, *Maximally complete fields*, L'Enseignement Mathématique **39** (1993), no. 1–2,
  87–106, DOI `10.5169/seals-60414`.
* P. Scholze, *Perfectoid spaces*, Publ. Math. Inst. Hautes Études Sci. **116** (2012), 245–313,
  DOI `10.1007/s10240-012-0042-x`.
* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).

## Tags

Hahn series, perfectoid field, rank-one valuation, Frobenius, value group
-/

public section

noncomputable section

open Filter Topology TauCeti.Perfectoid
open scoped HahnSeries

namespace PaperLib.HahnSeries

section Frobenius

universe u v

variable {Γ : Type v} {k : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field k]

private lemma charP_hahnSeries (p : ℕ) [CharP k p] : CharP (k⟦Γ⟧) p :=
  ⟨fun n ↦ by
    rw [← map_natCast (HahnSeries.C : k →+* k⟦Γ⟧),
      map_eq_zero_iff (HahnSeries.C : k →+* k⟦Γ⟧) HahnSeries.C_injective,
      CharP.cast_eq_zero_iff k p]⟩

private lemma exists_support_tuple_of_pow_coeff_ne_zero (y : k⟦Γ⟧) :
    ∀ (m : ℕ) (b : Γ), (y ^ m).coeff b ≠ 0 →
      ∃ v : Fin m → Γ, (∀ j, v j ∈ y.support) ∧ ∑ j, v j = b
  | 0, b, hne => by
    rw [pow_zero] at hne
    by_cases hb : b = 0
    · exact ⟨Fin.elim0, fun j ↦ j.elim0, hb.symm⟩
    · simp [HahnSeries.coeff_one, hb] at hne
  | m + 1, b, hne => by
    rw [pow_succ, HahnSeries.coeff_mul] at hne
    obtain ⟨ij, hij_mem, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_antidiagonal] at hij_mem
    have h1 : (y ^ m).coeff ij.1 ≠ 0 := left_ne_zero_of_mul hij_ne
    obtain ⟨v₀, hv₀_supp, hv₀_sum⟩ := exists_support_tuple_of_pow_coeff_ne_zero y m ij.1 h1
    refine ⟨Fin.snoc v₀ ij.2, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [Fin.snoc_last] using hij_mem.2.1
      · simpa [Fin.snoc_castSucc] using hv₀_supp i
    · rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hv₀_sum, hij_mem.2.2]

/-- In characteristic `p`, the `p`-th power map on `k⟦Γ⟧` coincides with coefficientwise Frobenius
composed with multiplication of exponents by `p`. -/
private theorem pow_char_eq_embDomain_map {p : ℕ} [Fact p.Prime] [CharP k p] (x : k⟦Γ⟧) :
    let hp := (Fact.out : p.Prime).ne_zero
    x ^ p = HahnSeries.embDomainRingHom (_root_.nsmulAddMonoidHom p)
      (nsmul_right_strictMono hp).injective (fun _ _ ↦ nsmul_le_nsmul_iff_right hp)
      (HahnSeries.mapRingHom (frobenius k p) x) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have hcharH : CharP (k⟦Γ⟧) p := charP_hahnSeries p
  let Φ : k⟦Γ⟧ →+* k⟦Γ⟧ :=
    (HahnSeries.embDomainRingHom (_root_.nsmulAddMonoidHom p)
      (nsmul_right_strictMono hp_ne).injective
      (fun _ _ ↦ nsmul_le_nsmul_iff_right hp_ne)).comp
      (HahnSeries.mapRingHom (frobenius k p))
  change x ^ p = Φ x
  ext g
  -- Step 1: Isolate the finite subset `A ⊆ x.support` of exponents appearing in `p`-tuples
  -- summing to `g` via well-quasi-ordering on `x.support`.
  let S := ↥x.support
  have hWF : WellFoundedLT S := by
    rw [← Set.isWF_univ_iff, Set.isWF_iff_no_descending_seq]
    intro seq hanti _
    have hanti' : StrictAnti (fun n ↦ (seq n : Γ)) := fun m n hmn ↦ hanti hmn
    exact (Set.isWF_iff_no_descending_seq.mp x.isPWO_support.isWF)
      (fun n ↦ (seq n : Γ)) hanti' (fun n ↦ (seq n).property)
  let tupSet : Set (Fin p → S) := {t | ∑ i : Fin p, (t i : Γ) = g}
  have hanti_tup : IsAntichain (· ≤ ·) tupSet := by
    intro t₁ ht₁ t₂ ht₂ hne hle
    have hex_lt : ∃ i : Fin p, (t₁ i : Γ) < (t₂ i : Γ) := by
      by_contra hno
      push Not at hno
      apply hne
      ext i
      exact le_antisymm (hle i) (hno i)
    obtain ⟨i₀, hi₀⟩ := hex_lt
    have hsum_lt : ∑ i : Fin p, (t₁ i : Γ) < ∑ i : Fin p, (t₂ i : Γ) :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    rw [ht₁, ht₂] at hsum_lt
    exact lt_irrefl g hsum_lt
  have htup_fin : tupSet.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti_tup
  let A : Finset Γ := htup_fin.toFinset.biUnion fun t ↦ Finset.univ.image fun i ↦ (t i : Γ)
  have hA_supp : ∀ a ∈ A, a ∈ x.support := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨t, _, ht⟩ := ha
    rw [Finset.mem_image] at ht
    obtain ⟨i, _, rfl⟩ := ht
    exact (t i).property
  have hA_complete : ∀ (u : Fin p → Γ), (∀ i, u i ∈ x.support) → ∑ i, u i = g →
      ∀ i, u i ∈ A := by
    intro u hu hsum i
    let t : Fin p → S := fun j ↦ ⟨u j, hu j⟩
    have ht : t ∈ htup_fin.toFinset := htup_fin.mem_toFinset.mpr hsum
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let xA : k⟦Γ⟧ := ∑ a ∈ A, HahnSeries.single a (x.coeff a)
  have hxA_coeff : ∀ b : Γ, xA.coeff b = if b ∈ A then x.coeff b else 0 := by
    intro b
    simp only [xA, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    by_cases hb : b ∈ A
    · simp only [hb, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        simp [hab.symm]
      · intro hnot
        exact False.elim (hnot hb)
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : b ≠ a := fun hba ↦ hb (hba ▸ ha)
      simp [hne]
  have hxA_supp : xA.support ⊆ x.support := by
    intro b hb
    rw [HahnSeries.mem_support, hxA_coeff] at hb
    by_cases hbA : b ∈ A
    · exact hA_supp b hbA
    · simp [hbA] at hb
  -- Step 2: Prove `(x ^ m).coeff b = (xA ^ m).coeff b` whenever `b` completes to `g`.
  have htrunc : ∀ (m : ℕ), m ≤ p → ∀ (b : Γ) (r : Fin (p - m) → Γ),
      (∀ j, r j ∈ x.support) → b + ∑ j, r j = g → (x ^ m).coeff b = (xA ^ m).coeff b := by
    intro m
    induction m with
    | zero =>
      intro _ b _ _ _
      simp
    | succ m ih =>
      intro hm b r hr hsum_b
      rw [pow_succ, pow_succ, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
      let s₁ := Finset.antidiagonal (x ^ m).isPWO_support x.isPWO_support b
      let s₂ := Finset.antidiagonal (xA ^ m).isPWO_support xA.isPWO_support b
      let stot := s₁ ∪ s₂
      have hsub₁ : ∑ ij ∈ s₁, (x ^ m).coeff ij.1 * x.coeff ij.2 =
          ∑ ij ∈ stot, (x ^ m).coeff ij.1 * x.coeff ij.2 := by
        refine Finset.sum_subset Finset.subset_union_left fun ij hij hnot ↦ ?_
        have hij₂ : ij ∈ s₂ := by
          rcases Finset.mem_union.mp hij with h1 | h2
          · exact False.elim (hnot h1)
          · exact h2
        rw [Finset.mem_antidiagonal] at hij₂ hnot
        by_cases hc1 : (x ^ m).coeff ij.1 = 0
        · simp [hc1]
        · have hc2 : x.coeff ij.2 = 0 := by
            by_contra hc2
            exact hnot ⟨hc1, hc2, hij₂.2.2⟩
          simp [hc2]
      have hsub₂ : ∑ ij ∈ s₂, (xA ^ m).coeff ij.1 * xA.coeff ij.2 =
          ∑ ij ∈ stot, (xA ^ m).coeff ij.1 * xA.coeff ij.2 := by
        refine Finset.sum_subset Finset.subset_union_right fun ij hij hnot ↦ ?_
        have hij₁ : ij ∈ s₁ := by
          rcases Finset.mem_union.mp hij with h1 | h2
          · exact h1
          · exact False.elim (hnot h2)
        rw [Finset.mem_antidiagonal] at hij₁ hnot
        by_cases hc1 : (xA ^ m).coeff ij.1 = 0
        · simp [hc1]
        · have hc2 : xA.coeff ij.2 = 0 := by
            by_contra hc2
            exact hnot ⟨hc1, hc2, hij₁.2.2⟩
          simp [hc2]
      rw [hsub₁, hsub₂]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij_info : ij.2 ∈ x.support ∧ ij.1 + ij.2 = b := by
        rcases Finset.mem_union.mp hij with h1 | h2
        · rw [Finset.mem_antidiagonal] at h1
          exact ⟨h1.2.1, h1.2.2⟩
        · rw [Finset.mem_antidiagonal] at h2
          exact ⟨hxA_supp h2.2.1, h2.2.2⟩
      have hpm : p - m = (p - (m + 1)) + 1 := by omega
      let r' : Fin (p - m) → Γ :=
        fun j ↦ Fin.cons (α := fun _ ↦ Γ) ij.2 r (Fin.castOrderIso hpm j)
      have hr'_supp : ∀ j, r' j ∈ x.support := by
        intro j
        dsimp only [r']
        exact Fin.cases hij_info.1 (fun l ↦ hr l) (Fin.castOrderIso hpm j)
      have hr'_sum : ij.1 + ∑ j, r' j = g := by
        have hsum_r' : ∑ j, r' j = ij.2 + ∑ l, r l := by
          have heq :=
            Equiv.sum_comp (Fin.castOrderIso hpm).toEquiv (Fin.cons (α := fun _ ↦ Γ) ij.2 r)
          change ∑ i, Fin.cons (α := fun _ ↦ Γ) ij.2 r ((Fin.castOrderIso hpm).toEquiv i) = _
          rw [heq, Fin.sum_univ_succ]
          rfl
        rw [hsum_r', ← add_assoc, hij_info.2, hsum_b]
      have h_ih : (x ^ m).coeff ij.1 = (xA ^ m).coeff ij.1 :=
        ih (Nat.le_of_succ_le hm) ij.1 r' hr'_supp hr'_sum
      rw [← h_ih]
      by_cases hc1 : (x ^ m).coeff ij.1 = 0
      · simp [hc1]
      · obtain ⟨v, hv_supp, hv_sum⟩ := exists_support_tuple_of_pow_coeff_ne_zero x m ij.1 hc1
        have hm_add : m + (p - m) = p := Nat.add_sub_of_le (Nat.le_of_succ_le hm)
        let u_full : Fin p → Γ := fun l ↦ Fin.addCases v r' (Fin.castOrderIso hm_add.symm l)
        have hu_supp : ∀ l, u_full l ∈ x.support := by
          intro l
          dsimp only [u_full]
          exact Fin.addCases (motive := fun k ↦ Fin.addCases v r' k ∈ x.support)
            (fun i ↦ by rw [Fin.addCases_left]; exact hv_supp i)
            (fun j ↦ by rw [Fin.addCases_right]; exact hr'_supp j)
            (Fin.castOrderIso hm_add.symm l)
        have hu_sum : ∑ l, u_full l = g := by
          have heq := Equiv.sum_comp (Fin.castOrderIso hm_add.symm).toEquiv (Fin.addCases v r')
          change ∑ i, Fin.addCases v r' ((Fin.castOrderIso hm_add.symm).toEquiv i) = g
          rw [heq, Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hv_sum, hr'_sum]
        have hij2_mem_A : ij.2 ∈ A := by
          have idx_lt : m < p := hm
          have hval : u_full ⟨m, idx_lt⟩ = ij.2 := by
            dsimp only [u_full, r']
            have hcast : Fin.castOrderIso hm_add.symm ⟨m, idx_lt⟩ =
                Fin.natAdd m ⟨0, Nat.sub_pos_of_lt idx_lt⟩ := by
              ext; simp
            rw [hcast, Fin.addCases_right]
            have hcast2 : Fin.castOrderIso hpm ⟨0, Nat.sub_pos_of_lt idx_lt⟩ = 0 := by
              ext; simp
            rw [hcast2, Fin.cons_zero]
          rw [← hval]
          exact hA_complete u_full hu_supp hu_sum ⟨m, idx_lt⟩
        simp only [hxA_coeff ij.2, hij2_mem_A, ↓reduceIte]
  have hpow_eq : (x ^ p).coeff g = (xA ^ p).coeff g := by
    have h0 : p - p = 0 := Nat.sub_self p
    refine htrunc p le_rfl g (fun j ↦ (Fin.castOrderIso h0 j).elim0)
      (fun j ↦ (Fin.castOrderIso h0 j).elim0) ?_
    have hsum0 : ∑ j : Fin (p - p), (Fin.castOrderIso h0 j).elim0 = (0 : Γ) := by
      refine Finset.sum_eq_zero fun j _ ↦ (Fin.castOrderIso h0 j).elim0
    rw [hsum0, add_zero]
  -- Step 3: Evaluate Frobenius on the finite sum `xA`.
  have hxA_phi : xA ^ p = Φ xA := by
    change frobenius (k⟦Γ⟧) p xA = Φ xA
    dsimp only [xA]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (HahnSeries.single a (x.coeff a)) ^ p = Φ (HahnSeries.single a (x.coeff a))
    have hsingle_pow : ∀ n : ℕ,
        (HahnSeries.single a (x.coeff a)) ^ n = HahnSeries.single (n • a) ((x.coeff a) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, ihn, HahnSeries.single_mul_single, succ_nsmul, pow_succ]
    rw [hsingle_pow p]
    dsimp only [Φ, RingHom.coe_comp, Function.comp_apply, HahnSeries.embDomainRingHom]
    have hmap_single : HahnSeries.mapRingHom (frobenius k p) (HahnSeries.single a (x.coeff a)) =
        HahnSeries.single a ((x.coeff a) ^ p) := by
      ext c
      simp [HahnSeries.coeff_single, frobenius_def]
    rw [hmap_single]
    change HahnSeries.single (p • a) ((x.coeff a) ^ p) =
      HahnSeries.embDomain
        { toEmbedding := ⟨_root_.nsmulAddMonoidHom p, (nsmul_right_strictMono hp_ne).injective⟩
          map_rel_iff' := nsmul_le_nsmul_iff_right hp_ne }
        (HahnSeries.single a ((x.coeff a) ^ p))
    rw [HahnSeries.embDomain_single]
    rfl
  -- Step 4: Match the `g`-th coefficient of `Φ xA` and `Φ x`.
  have hphi_eq : (Φ xA).coeff g = (Φ x).coeff g := by
    dsimp only [Φ, RingHom.coe_comp, Function.comp_apply, HahnSeries.embDomainRingHom]
    let fEmb : Γ ↪o Γ :=
      { toEmbedding := ⟨_root_.nsmulAddMonoidHom p, (nsmul_right_strictMono hp_ne).injective⟩
        map_rel_iff' := nsmul_le_nsmul_iff_right hp_ne }
    change (HahnSeries.embDomain fEmb (HahnSeries.mapRingHom (frobenius k p) xA)).coeff g =
      (HahnSeries.embDomain fEmb (HahnSeries.mapRingHom (frobenius k p) x)).coeff g
    by_cases hg_range : g ∈ Set.range fEmb
    · obtain ⟨h, rfl⟩ := hg_range
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
      simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
      rw [hxA_coeff h]
      by_cases hhA : h ∈ A
      · simp only [hhA, ↓reduceIte]
      · simp only [hhA, ↓reduceIte]
        have hx0 : x.coeff h = 0 := by
          by_contra hxh
          have hh_mem : h ∈ A := by
            have hsum_h : ∑ _ : Fin p, h = fEmb h := by
              rw [Finset.sum_const, Finset.card_fin]
              rfl
            exact hA_complete (fun _ ↦ h) (fun _ ↦ hxh) hsum_h ⟨0, hp_pos⟩
          exact hhA hh_mem
        rw [hx0]
    · rw [HahnSeries.embDomain_of_notMem_range hg_range,
        HahnSeries.embDomain_of_notMem_range hg_range]
  rw [hpow_eq, hxA_phi, hphi_eq]

/-- A Hahn series field `k⟦Γ⟧` in characteristic `p` is a `PerfectRing` whenever `k` is a
`PerfectRing` and `Γ` is `p`-divisible. -/
theorem perfectRing_of_divisible {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    PerfectRing (k⟦Γ⟧) p := by
  have hp_prime : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have hcharH : CharP (k⟦Γ⟧) p := charP_hahnSeries p
  refine ⟨⟨frobenius_inj (k⟦Γ⟧) p, fun y ↦ ?_⟩⟩
  let invDivFun : Γ → Γ := fun g ↦ (hdiv g).choose
  have hinvDiv : ∀ g : Γ, p • invDivFun g = g := fun g ↦ (hdiv g).choose_spec
  have hnsmul_inj : Function.Injective (fun a : Γ ↦ p • a) :=
    (nsmul_right_strictMono hp_ne).injective
  let invAddHom : Γ →+ Γ :=
    { toFun := invDivFun
      map_zero' := hnsmul_inj (by dsimp only; rw [hinvDiv, smul_zero])
      map_add' := fun a b ↦ hnsmul_inj
        (by dsimp only; rw [hinvDiv, smul_add, hinvDiv, hinvDiv]) }
  have hinv_inj : Function.Injective invAddHom := fun a b h ↦ by
    have := congrArg (fun c : Γ ↦ p • c) h
    dsimp only [invAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rwa [hinvDiv, hinvDiv] at this
  have hinv_mono : ∀ a b : Γ, invAddHom a ≤ invAddHom b ↔ a ≤ b := fun a b ↦ by
    rw [← nsmul_le_nsmul_iff_right hp_ne (a := invAddHom a) (b := invAddHom b)]
    dsimp only [invAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hinvDiv, hinvDiv]
  let frobKEquiv : k ≃+* k := RingEquiv.ofBijective (frobenius k p) PerfectRing.bijective_frobenius
  let x : k⟦Γ⟧ :=
    HahnSeries.embDomainRingHom invAddHom hinv_inj hinv_mono
      (HahnSeries.mapRingHom frobKEquiv.symm.toRingHom y)
  refine ⟨x, ?_⟩
  dsimp only
  rw [pow_char_eq_embDomain_map x]
  ext g
  let fP : Γ ↪o Γ :=
    { toEmbedding := ⟨_root_.nsmulAddMonoidHom p, hnsmul_inj⟩
      map_rel_iff' := nsmul_le_nsmul_iff_right hp_ne }
  let fInv : Γ ↪o Γ :=
    { toEmbedding := ⟨invAddHom, hinv_inj⟩
      map_rel_iff' := hinv_mono _ _ }
  have hg_eq : g = fP (invDivFun g) := (hinvDiv g).symm
  conv_lhs => rw [hg_eq]
  change (HahnSeries.embDomain fP
    (HahnSeries.mapRingHom (frobenius k p) x)).coeff (fP (invDivFun g)) = y.coeff g
  rw [HahnSeries.embDomain_coeff]
  simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
  have hx_coeff : x.coeff (invDivFun g) = frobKEquiv.symm (y.coeff g) := by
    change (HahnSeries.embDomain fInv
      (HahnSeries.mapRingHom frobKEquiv.symm.toRingHom y)).coeff (fInv g) = _
    rw [HahnSeries.embDomain_coeff]
    simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
    rfl
  rw [hx_coeff]
  exact frobKEquiv.apply_symm_apply (y.coeff g)

/-- A Hahn series field `k⟦Γ⟧` in characteristic `p` is a `PerfectField` whenever `k` is a
`PerfectField` and `Γ` is `p`-divisible. -/
theorem perfectField_of_divisible {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    PerfectField (k⟦Γ⟧) := by
  have _ : PerfectRing k p := PerfectField.toPerfectRing p
  have _ : CharP (k⟦Γ⟧) p := charP_hahnSeries p
  have _ : PerfectRing (k⟦Γ⟧) p := perfectRing_of_divisible hdiv
  exact PerfectRing.toPerfectField (k⟦Γ⟧) p

end Frobenius

end PaperLib.HahnSeries

namespace PaperLib.PerfectoidField

open _root_.PerfectoidField

section RankOneHahn

universe u v

/-- A nontrivial ordered abelian group equipped with a strictly monotone additive embedding into
`ℝ`, inducing a canonical rank-one nonarchimedean norm on Hahn series `k⟦Γ⟧`. -/
class RankOneAdditiveGroup (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] where
  /-- Strictly monotone additive homomorphism `Γ →+ ℝ`. -/
  toReal : Γ →+ ℝ
  /-- Strict monotonicity of `toReal`. -/
  strictMono_toReal : StrictMono toReal
  /-- Nontriviality of `Γ`. -/
  exists_ne_zero : ∃ g : Γ, g ≠ 0

instance instRankOneAdditiveGroupRat : RankOneAdditiveGroup ℚ where
  toReal := (Rat.castHom ℝ).toAddMonoidHom
  strictMono_toReal := fun _ _ h ↦ Rat.cast_strictMono h
  exists_ne_zero := ⟨1, one_ne_zero⟩

instance instRankOneAdditiveGroupInt : RankOneAdditiveGroup ℤ where
  toReal := (Int.castRingHom ℝ).toAddMonoidHom
  strictMono_toReal := fun _ _ h ↦ Int.cast_strictMono h
  exists_ne_zero := ⟨1, one_ne_zero⟩

instance instRankOneAdditiveGroupSubringRat (S : Subring ℚ) : RankOneAdditiveGroup S where
  toReal := (Rat.castHom ℝ).toAddMonoidHom.comp S.subtype.toAddMonoidHom
  strictMono_toReal := fun _ _ h ↦ Rat.cast_strictMono h
  exists_ne_zero := ⟨1, one_ne_zero⟩

/-- Wrapper around `HahnSeries Γ k` carrying the rank-one complete ultrametric normed field
structure induced by `RankOneAdditiveGroup Γ`. -/
@[ext]
structure RankOneHahn (Γ : Type v) (k : Type u) [PartialOrder Γ] [Zero k] : Type (max u v) where
  /-- Construct an element of `RankOneHahn Γ k` from `k⟦Γ⟧`. -/
  ofHahn ::
  /-- Underlying Hahn series in `k⟦Γ⟧`. -/
  toHahn : k⟦Γ⟧

namespace RankOneHahn

section Algebraic

variable {Γ : Type v} {k : Type u}

/-- Applying `ofHahn` to `x.toHahn` recovers `x`. -/
@[simp] theorem ofHahn_toHahn [PartialOrder Γ] [Zero k] (x : RankOneHahn Γ k) :
    ofHahn x.toHahn = x := rfl

/-- Underlying Hahn series of `ofHahn x` is `x`. -/
@[simp] theorem toHahn_ofHahn [PartialOrder Γ] [Zero k] (x : k⟦Γ⟧) :
    (ofHahn x : RankOneHahn Γ k).toHahn = x := rfl

/-- Underlying `Equiv` between `RankOneHahn Γ k` and `k⟦Γ⟧`. -/
@[expose]
def toHahnEquiv [PartialOrder Γ] [Zero k] : RankOneHahn Γ k ≃ k⟦Γ⟧ where
  toFun := toHahn
  invFun := ofHahn
  left_inv _ := rfl
  right_inv _ := rfl

section Ops

variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field k]

instance instZero : Zero (RankOneHahn Γ k) := ⟨ofHahn 0⟩

instance instOne : One (RankOneHahn Γ k) := ⟨ofHahn 1⟩

instance instAdd : Add (RankOneHahn Γ k) := ⟨fun x y ↦ ofHahn (x.toHahn + y.toHahn)⟩

instance instNeg : Neg (RankOneHahn Γ k) := ⟨fun x ↦ ofHahn (-x.toHahn)⟩

instance instSub : Sub (RankOneHahn Γ k) := ⟨fun x y ↦ ofHahn (x.toHahn - y.toHahn)⟩

instance instMul : Mul (RankOneHahn Γ k) := ⟨fun x y ↦ ofHahn (x.toHahn * y.toHahn)⟩

noncomputable instance instInv : Inv (RankOneHahn Γ k) := ⟨fun x ↦ ofHahn x.toHahn⁻¹⟩

noncomputable instance instDiv : Div (RankOneHahn Γ k) :=
  ⟨fun x y ↦ ofHahn (x.toHahn / y.toHahn)⟩

instance instSMulNat : SMul ℕ (RankOneHahn Γ k) := ⟨fun n x ↦ ofHahn (n • x.toHahn)⟩

instance instSMulInt : SMul ℤ (RankOneHahn Γ k) := ⟨fun n x ↦ ofHahn (n • x.toHahn)⟩

noncomputable instance instSMulNNRat : SMul ℚ≥0 (RankOneHahn Γ k) :=
  ⟨fun q x ↦ ofHahn (q • x.toHahn)⟩

noncomputable instance instSMulRat : SMul ℚ (RankOneHahn Γ k) :=
  ⟨fun q x ↦ ofHahn (q • x.toHahn)⟩

instance instPowNat : Pow (RankOneHahn Γ k) ℕ := ⟨fun x n ↦ ofHahn (x.toHahn ^ n)⟩

noncomputable instance instPowInt : Pow (RankOneHahn Γ k) ℤ := ⟨fun x n ↦ ofHahn (x.toHahn ^ n)⟩

instance instNatCast : NatCast (RankOneHahn Γ k) := ⟨fun n ↦ ofHahn n⟩

instance instIntCast : IntCast (RankOneHahn Γ k) := ⟨fun n ↦ ofHahn n⟩

noncomputable instance instNNRatCast : NNRatCast (RankOneHahn Γ k) := ⟨fun q ↦ ofHahn q⟩

noncomputable instance instRatCast : RatCast (RankOneHahn Γ k) := ⟨fun q ↦ ofHahn q⟩

noncomputable instance instField : Field (RankOneHahn Γ k) :=
  toHahnEquiv.injective.field toHahn
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
/-- `toHahn` sends `0` to `0`. -/
@[simp] theorem toHahn_zero : (0 : RankOneHahn Γ k).toHahn = 0 := by rfl

omit [IsOrderedAddMonoid Γ] in
/-- `toHahn` sends `1` to `1`. -/
@[simp] theorem toHahn_one : (1 : RankOneHahn Γ k).toHahn = 1 := by rfl

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
/-- `toHahn` commutes with addition. -/
@[simp] theorem toHahn_add (x y : RankOneHahn Γ k) :
    (x + y).toHahn = x.toHahn + y.toHahn := by rfl

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
/-- `toHahn` commutes with negation. -/
@[simp] theorem toHahn_neg (x : RankOneHahn Γ k) : (-x).toHahn = -x.toHahn := by rfl

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
/-- `toHahn` commutes with subtraction. -/
@[simp] theorem toHahn_sub (x y : RankOneHahn Γ k) :
    (x - y).toHahn = x.toHahn - y.toHahn := by rfl

/-- `toHahn` commutes with multiplication. -/
@[simp] theorem toHahn_mul (x y : RankOneHahn Γ k) :
    (x * y).toHahn = x.toHahn * y.toHahn := by rfl

/-- `toHahn` commutes with inversion. -/
@[simp] theorem toHahn_inv (x : RankOneHahn Γ k) : x⁻¹.toHahn = x.toHahn⁻¹ := by rfl

/-- `toHahn` commutes with division. -/
@[simp] theorem toHahn_div (x y : RankOneHahn Γ k) :
    (x / y).toHahn = x.toHahn / y.toHahn := by rfl

/-- `toHahn` commutes with natural-number powers. -/
@[simp] theorem toHahn_pow (x : RankOneHahn Γ k) (n : ℕ) :
    (x ^ n).toHahn = x.toHahn ^ n := by rfl

/-- `toHahn` commutes with integer powers. -/
@[simp] theorem toHahn_zpow (x : RankOneHahn Γ k) (n : ℤ) :
    (x ^ n).toHahn = x.toHahn ^ n := by rfl

omit [IsOrderedAddMonoid Γ] in
/-- `toHahn` commutes with natural-number casts. -/
@[simp] theorem toHahn_natCast (n : ℕ) : ((n : RankOneHahn Γ k)).toHahn = n := by rfl

omit [IsOrderedAddMonoid Γ] in
/-- `toHahn` commutes with integer casts. -/
@[simp] theorem toHahn_intCast (n : ℤ) : ((n : RankOneHahn Γ k)).toHahn = n := by rfl

omit [IsOrderedAddMonoid Γ] in
/-- `toHahn` commutes with rational casts. -/
@[simp] theorem toHahn_ratCast (q : ℚ) : ((q : RankOneHahn Γ k)).toHahn = q := by rfl

/-- Canonical ring isomorphism between `RankOneHahn Γ k` and `k⟦Γ⟧`. -/
@[expose]
def equivHahn : RankOneHahn Γ k ≃+* k⟦Γ⟧ where
  toEquiv := toHahnEquiv
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Forward application of `equivHahn`. -/
@[simp] theorem equivHahn_apply (x : RankOneHahn Γ k) : equivHahn x = x.toHahn := by rfl

/-- Underlying Hahn series of `equivHahn.symm x`. -/
@[simp] theorem toHahn_equivHahn_symm (x : k⟦Γ⟧) : (equivHahn.symm x).toHahn = x := by rfl

/-- Inverse application of `equivHahn`. -/
theorem equivHahn_symm_apply (x : k⟦Γ⟧) : equivHahn.symm x = ofHahn x := by rfl

instance instCharP (p : ℕ) [CharP k p] : CharP (RankOneHahn Γ k) p where
  cast_eq_zero_iff n := by
    rw [← equivHahn.injective.eq_iff, map_natCast, map_zero,
      ← map_natCast (_root_.HahnSeries.C : k →+* k⟦Γ⟧),
      map_eq_zero_iff (_root_.HahnSeries.C : k →+* k⟦Γ⟧) _root_.HahnSeries.C_injective,
      CharP.cast_eq_zero_iff k p]

/-- `RankOneHahn Γ k` is a `PerfectRing` at `p` when `[CharP k p] [PerfectRing k p]` and `Γ` is
`p`-divisible. -/
theorem perfectRing_of_divisible {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    PerfectRing (RankOneHahn Γ k) p := by
  have hH : PerfectRing (k⟦Γ⟧) p := PaperLib.HahnSeries.perfectRing_of_divisible hdiv
  refine ⟨⟨?_, ?_⟩⟩
  · intro x y h
    have h' : x.toHahn ^ p = y.toHahn ^ p := congrArg toHahn h
    exact RankOneHahn.ext (hH.bijective_frobenius.1 h')
  · intro y
    obtain ⟨z, hz⟩ := hH.bijective_frobenius.2 y.toHahn
    exact ⟨ofHahn z, RankOneHahn.ext hz⟩

/-- `RankOneHahn Γ k` is a `PerfectField` when `k` is a characteristic-`p` `PerfectField` and `Γ`
is `p`-divisible. -/
theorem perfectField_of_divisible {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    PerfectField (RankOneHahn Γ k) := by
  have _ : PerfectRing k p := PerfectField.toPerfectRing p
  have _ : PerfectRing (RankOneHahn Γ k) p := perfectRing_of_divisible hdiv
  exact PerfectRing.toPerfectField (RankOneHahn Γ k) p

end Ops

end Algebraic

section Normed

variable {Γ : Type v} {k : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field k] [RankOneAdditiveGroup Γ]

noncomputable instance instNorm : Norm (RankOneHahn Γ k) where
  norm x := by
    classical
    exact if x.toHahn = 0 then 0 else Real.exp (-RankOneAdditiveGroup.toReal x.toHahn.order)

/-- Norm of a nonzero element `x : RankOneHahn Γ k` in terms of its Hahn order. -/
theorem norm_of_ne_zero {x : RankOneHahn Γ k} (hx : x ≠ 0) :
    ‖x‖ = Real.exp (-RankOneAdditiveGroup.toReal x.toHahn.order) := by
  classical
  have hx' : x.toHahn ≠ 0 := fun h ↦ hx (RankOneHahn.ext h)
  change (if x.toHahn = 0 then 0 else Real.exp (-RankOneAdditiveGroup.toReal x.toHahn.order)) = _
  simp [hx']

private lemma norm_zero' : ‖(0 : RankOneHahn Γ k)‖ = 0 := by
  classical
  change (if (0 : RankOneHahn Γ k).toHahn = 0 then 0
    else Real.exp (-RankOneAdditiveGroup.toReal (0 : RankOneHahn Γ k).toHahn.order)) = 0
  simp

private lemma norm_nonneg' (x : RankOneHahn Γ k) : 0 ≤ ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero']
  · rw [norm_of_ne_zero hx]
    exact (Real.exp_pos _).le

private lemma norm_neg' (x : RankOneHahn Γ k) : ‖-x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [norm_of_ne_zero hnx, norm_of_ne_zero hx, toHahn_neg, _root_.HahnSeries.order_neg]

private lemma norm_add_le_max' (x y : RankOneHahn Γ k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hxy : x + y = 0
  · rw [hxy, norm_zero']
    exact le_max_of_le_left (norm_nonneg' x)
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [norm_of_ne_zero hxy, norm_of_ne_zero hx, norm_of_ne_zero hy, toHahn_add]
  have hxy' : x.toHahn + y.toHahn ≠ 0 := fun h ↦ hxy (RankOneHahn.ext h)
  have hmin : min x.toHahn.order y.toHahn.order ≤ (x.toHahn + y.toHahn).order :=
    _root_.HahnSeries.min_order_le_order_add hxy'
  rcases min_le_iff.mp hmin with hle | hle
  · refine le_max_of_le_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact RankOneAdditiveGroup.strictMono_toReal.monotone hle
  · refine le_max_of_le_right (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact RankOneAdditiveGroup.strictMono_toReal.monotone hle

private lemma norm_mul' (x y : RankOneHahn Γ k) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, norm_zero', zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, norm_zero', mul_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hx' : x.toHahn ≠ 0 := fun h ↦ hx (RankOneHahn.ext h)
  have hy' : y.toHahn ≠ 0 := fun h ↦ hy (RankOneHahn.ext h)
  rw [norm_of_ne_zero hxy, norm_of_ne_zero hx, norm_of_ne_zero hy, toHahn_mul,
    _root_.HahnSeries.order_mul hx' hy', map_add, neg_add, Real.exp_add]

noncomputable instance instDist : Dist (RankOneHahn Γ k) where
  dist x y := ‖x - y‖

noncomputable instance instMetricSpace : MetricSpace (RankOneHahn Γ k) where
  dist_self x := by change ‖x - x‖ = 0; rw [sub_self, norm_zero']
  dist_comm x y := by change ‖x - y‖ = ‖y - x‖; rw [← neg_sub, norm_neg']
  dist_triangle x y z := by
    change ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖
    have hsub : x - z = (x - y) + (y - z) := by abel
    rw [hsub]
    exact (norm_add_le_max' _ _).trans
      (max_le_add_of_nonneg (norm_nonneg' _) (norm_nonneg' _))
  eq_of_dist_eq_zero {x y} h := by
    change ‖x - y‖ = 0 at h
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    rw [norm_of_ne_zero hsub] at h
    exact (Real.exp_pos _).ne' h

instance instIsUltrametricDist : IsUltrametricDist (RankOneHahn Γ k) where
  dist_triangle_max x y z := by
    change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
    have hsub : x - z = (x - y) + (y - z) := by abel
    rw [hsub]
    exact norm_add_le_max' _ _

noncomputable instance instNormedField : NormedField (RankOneHahn Γ k) where
  dist_eq x y := by
    change ‖x - y‖ = ‖-x + y‖
    have hneg : -x + y = -(x - y) := by
      apply RankOneHahn.ext
      simp [sub_eq_add_neg, add_comm]
    rw [hneg, norm_neg']
  norm_mul x y := by exact norm_mul' x y

noncomputable instance instNontriviallyNormedField :
    NontriviallyNormedField (RankOneHahn Γ k) where
  non_trivial := by
    obtain ⟨g, hg⟩ := RankOneAdditiveGroup.exists_ne_zero (Γ := Γ)
    have hex_neg : ∃ γ : Γ, γ < 0 := by
      rcases lt_or_gt_of_ne hg with hlt | hgt
      · exact ⟨g, hlt⟩
      · exact ⟨-g, neg_lt_zero.mpr hgt⟩
    obtain ⟨γ, hγ⟩ := hex_neg
    let x : RankOneHahn Γ k := ofHahn (_root_.HahnSeries.single γ 1)
    have hx_ne : x ≠ 0 := fun h ↦
      _root_.HahnSeries.single_ne_zero (one_ne_zero : (1 : k) ≠ 0) (congrArg toHahn h)
    refine ⟨x, ?_⟩
    rw [norm_of_ne_zero hx_ne, toHahn_ofHahn, _root_.HahnSeries.order_single one_ne_zero]
    have hι : RankOneAdditiveGroup.toReal γ < 0 := by
      simpa using RankOneAdditiveGroup.strictMono_toReal hγ
    exact Real.one_lt_exp_iff.mpr (neg_pos.mpr hι)

/-- Relationship between norm bounds and `orderTop` on `RankOneHahn Γ k`. -/
theorem norm_le_exp_neg_iff (x : RankOneHahn Γ k) (r : ℝ) :
    ‖x‖ ≤ Real.exp (-r) ↔
      (r : WithTop ℝ) ≤ WithTop.map RankOneAdditiveGroup.toReal x.toHahn.orderTop := by
  by_cases hx : x = 0
  · subst hx
    simp [(Real.exp_pos (-r)).le]
  · have hx' : x.toHahn ≠ 0 := fun h ↦ hx (RankOneHahn.ext h)
    rw [norm_of_ne_zero hx, Real.exp_le_exp, neg_le_neg_iff,
      ← _root_.HahnSeries.order_eq_orderTop_of_ne_zero hx']
    simp

/-- `RankOneHahn Γ k` is complete with respect to its rank-one ultrametric norm. -/
instance instCompleteSpace : CompleteSpace (RankOneHahn Γ k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_iff := Metric.cauchySeq_iff.mp hu
  have hex_N : ∀ m : ℕ, ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N,
      dist (u a) (u b) < Real.exp (-(m : ℝ)) :=
    fun m ↦ hu_iff (Real.exp (-(m : ℝ))) (Real.exp_pos _)
  choose N hN using hex_N
  let subIdx : ℕ → ℕ := fun m ↦ Nat.rec (N 0) (fun k prev ↦ max (prev + 1) (N (k + 1))) m
  have hsub_strict : StrictMono subIdx := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change subIdx m < max (subIdx m + 1) (N (m + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hsub_ge : ∀ m : ℕ, N m ≤ subIdx m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hcompat : ∀ i j : ℕ,
      min ((i : ℝ) : WithTop ℝ) ((j : ℝ) : WithTop ℝ) ≤
        WithTop.map RankOneAdditiveGroup.toReal
          ((u (subIdx i)).toHahn - (u (subIdx j)).toHahn).orderTop := by
    intro i j
    rcases le_total i j with hij | hji
    · have hmin : min ((i : ℝ) : WithTop ℝ) ((j : ℝ) : WithTop ℝ) = ((i : ℝ) : WithTop ℝ) :=
        min_eq_left (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hij))
      rw [hmin]
      have hdist : dist (u (subIdx i)) (u (subIdx j)) ≤ Real.exp (-(i : ℝ)) :=
        (hN i (subIdx i) (hsub_ge i) (subIdx j)
          ((hsub_ge i).trans (hsub_strict.monotone hij))).le
      exact (norm_le_exp_neg_iff (u (subIdx i) - u (subIdx j)) (i : ℝ)).mp hdist
    · have hmin : min ((i : ℝ) : WithTop ℝ) ((j : ℝ) : WithTop ℝ) = ((j : ℝ) : WithTop ℝ) :=
        min_eq_right (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hji))
      rw [hmin]
      have hdist : dist (u (subIdx i)) (u (subIdx j)) ≤ Real.exp (-(j : ℝ)) :=
        (hN j (subIdx i) ((hsub_ge j).trans (hsub_strict.monotone hji))
          (subIdx j) (hsub_ge j)).le
      exact (norm_le_exp_neg_iff (u (subIdx i) - u (subIdx j)) (j : ℝ)).mp hdist
  obtain ⟨y, hy⟩ := _root_.HahnSeries.exists_mem_nested_balls
    RankOneAdditiveGroup.strictMono_toReal (fun i ↦ (u (subIdx i)).toHahn) (fun i : ℕ ↦ (i : ℝ))
    hcompat
  have hsub_tendsto : Tendsto (u ∘ subIdx) atTop (𝓝 (ofHahn y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Real.exp (-(m : ℝ)) < ε := by
      obtain ⟨m, hm⟩ := exists_nat_gt (-Real.log ε)
      refine ⟨m, ?_⟩
      have hlt : -(m : ℝ) < Real.log ε := neg_lt.mp hm
      simpa [Real.exp_log hε] using Real.exp_lt_exp.mpr hlt
    refine ⟨m, fun k hk ↦ ?_⟩
    have hle1 : dist ((u ∘ subIdx) k) (ofHahn y) ≤ Real.exp (-(k : ℝ)) := by
      change dist (u (subIdx k)) (ofHahn y) ≤ Real.exp (-(k : ℝ))
      rw [dist_comm]
      exact (norm_le_exp_neg_iff (ofHahn y - u (subIdx k)) (k : ℝ)).mpr (hy k)
    have hle2 : Real.exp (-(k : ℝ)) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hk))
    exact (hle1.trans hle2).trans_lt hm
  exact ⟨ofHahn y, tendsto_nhds_of_cauchySeq_of_subseq hu hsub_strict.tendsto_atTop hsub_tendsto⟩

/-- Membership in `_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)` is equivalent to
nonnegative `orderTop` in `k⟦Γ⟧`. -/
theorem mem_valuationSubring_iff_orderTop (x : RankOneHahn Γ k) :
    x ∈ _root_.PerfectoidField.valuationSubring (RankOneHahn Γ k) ↔ 0 ≤ x.toHahn.orderTop := by
  rw [_root_.PerfectoidField.mem_valuationSubring_iff]
  have h0 : (1 : ℝ) = Real.exp (-(0 : ℝ)) := by simp
  rw [h0, norm_le_exp_neg_iff]
  by_cases hx : x.toHahn = 0
  · simp [hx]
  · rw [← _root_.HahnSeries.order_eq_orderTop_of_ne_zero hx]
    simp only [WithTop.map_coe, WithTop.coe_zero]
    have hmap0 : RankOneAdditiveGroup.toReal (0 : Γ) = 0 := map_zero _
    rw [← WithTop.coe_zero, WithTop.coe_le_coe, ← WithTop.coe_zero, WithTop.coe_le_coe,
      ← hmap0, RankOneAdditiveGroup.strictMono_toReal.le_iff_le]

/-- Canonical ring isomorphism between `_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)`
and `(HahnSeries.valuation Γ k).valuationSubring`. -/
noncomputable def valuationSubringEquiv :
    _root_.PerfectoidField.valuationSubring (RankOneHahn Γ k) ≃+*
      (_root_.HahnSeries.valuation Γ k).valuationSubring :=
  { toFun := fun x ↦ ⟨x.val.toHahn, by
      have h := (mem_valuationSubring_iff_orderTop x.val).mp x.property
      exact (_root_.HahnSeries.nonnegSubringRingEquivValuationSubring Γ k ⟨x.val.toHahn,
          h⟩).property⟩
    invFun := fun y ↦ ⟨ofHahn y.val, by
      have h : y.val ∈ _root_.HahnSeries.nonnegSubring Γ k :=
        ((_root_.HahnSeries.nonnegSubringRingEquivValuationSubring Γ k).symm y).property
      exact (mem_valuationSubring_iff_orderTop (ofHahn y.val)).mpr h⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- Underlying Hahn series of `valuationSubringEquiv x`. -/
@[simp] theorem valuationSubringEquiv_apply
    (x : _root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)) :
    ((valuationSubringEquiv x : (_root_.HahnSeries.valuation Γ k).valuationSubring) : k⟦Γ⟧) =
      x.val.toHahn := by rfl

/-- Underlying Hahn series of `valuationSubringEquiv.symm y`. -/
@[simp] theorem valuationSubringEquiv_symm_apply
    (y : (_root_.HahnSeries.valuation Γ k).valuationSubring) :
    ((valuationSubringEquiv.symm y : RankOneHahn Γ k)).toHahn = y.val := by rfl

/-- Canonical residue field isomorphism
`ResidueField (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)) ≃+* k`. -/
noncomputable def residueFieldEquiv :
    IsLocalRing.ResidueField (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)) ≃+* k :=
  (IsLocalRing.ResidueField.mapEquiv
    (valuationSubringEquiv.trans
      (_root_.HahnSeries.nonnegSubringRingEquivValuationSubring Γ k).symm)).trans
    (_root_.HahnSeries.residueFieldNonnegSubringEquivField Γ k)

/-- Evaluation of `residueFieldEquiv` on a residue class. -/
@[simp] theorem residueFieldEquiv_residue
    (x : _root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)) :
    residueFieldEquiv (IsLocalRing.residue _ x) = x.val.toHahn.coeff 0 := by rfl

/-- Evaluation of the inverse of `residueFieldEquiv` at `c : k`. -/
theorem residueFieldEquiv_symm_apply (c : k) :
    residueFieldEquiv.symm c =
      IsLocalRing.residue (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k))
        ⟨ofHahn (_root_.HahnSeries.C c),
          (mem_valuationSubring_iff_orderTop (ofHahn (_root_.HahnSeries.C c))).mpr
            (_root_.HahnSeries.C_mem_nonnegSubring (Γ := Γ) (R := k) c)⟩ := by rfl

/-- Two nonzero elements of `RankOneHahn Γ k` have the same valuation in
`_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)` if and only if their underlying Hahn
series have the same `order`. -/
theorem valuation_eq_iff_order_eq {x y : RankOneHahn Γ k} (hx : x ≠ 0) (hy : y ≠ 0) :
    (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)).valuation x =
      (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)).valuation y ↔
      x.toHahn.order = y.toHahn.order := by
  rw [_root_.PerfectoidField.valuation_eq_valuation_iff, norm_of_ne_zero hx, norm_of_ne_zero hy,
    Real.exp_eq_exp, neg_inj, RankOneAdditiveGroup.strictMono_toReal.injective.eq_iff]

/-- Equivalence between `m`-divisibility of the multiplicative value group of
`RankOneHahn Γ k` and `m`-divisibility of the additive group `Γ`. -/
theorem exists_pow_eq_valueGroup_iff {m : ℕ} :
    (∀ γ : (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)).ValueGroupˣ,
      ∃ δ : (_root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)).ValueGroupˣ, δ ^ m = γ) ↔
    (∀ g : Γ, ∃ h : Γ, m • h = g) := by
  let A := _root_.PerfectoidField.valuationSubring (RankOneHahn Γ k)
  constructor
  · intro hval g
    let x : RankOneHahn Γ k := ofHahn (_root_.HahnSeries.single g 1)
    have hx_ne : x ≠ 0 := fun h ↦
      _root_.HahnSeries.single_ne_zero (one_ne_zero : (1 : k) ≠ 0) (congrArg toHahn h)
    let γ : A.ValueGroupˣ := Units.mk0 (A.valuation x) ((A.valuation.ne_zero_iff).mpr hx_ne)
    obtain ⟨δ, hδ⟩ := hval γ
    obtain ⟨y, hy_ne, hy_val⟩ :
        ∃ y : RankOneHahn Γ k, y ≠ 0 ∧ A.valuation y = (δ : A.ValueGroup) := by
      obtain ⟨y, hy⟩ := ValuationSubring.valuation_surjective A (δ : A.ValueGroup)
      refine ⟨y, ?_, hy⟩
      intro hy0
      rw [hy0, map_zero] at hy
      exact Units.ne_zero δ hy.symm
    have hpow_ne : y ^ m ≠ 0 := pow_ne_zero m hy_ne
    have hval_eq : A.valuation (y ^ m) = A.valuation x := by
      rw [map_pow, hy_val]
      exact (Units.val_pow_eq_pow_val δ m).symm.trans (congrArg Units.val hδ)
    have hord := (valuation_eq_iff_order_eq hpow_ne hx_ne).mp hval_eq
    have hy_ord : (y ^ m).toHahn.order = m • y.toHahn.order := by
      have hy' : y.toHahn ≠ 0 := fun h ↦ hy_ne (RankOneHahn.ext h)
      clear hord hval_eq hpow_ne hy_val hδ δ γ hx_ne x hval A
      induction m with
      | zero => simp
      | succ n ihn =>
        have hyn : y.toHahn ^ n ≠ 0 := pow_ne_zero n hy'
        rw [toHahn_pow] at ihn ⊢
        rw [pow_succ, _root_.HahnSeries.order_mul hyn hy', ihn, succ_nsmul]
    rw [hy_ord, toHahn_ofHahn, _root_.HahnSeries.order_single one_ne_zero] at hord
    exact ⟨y.toHahn.order, hord⟩
  · intro hdiv γ
    obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective A (γ : A.ValueGroup)
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, map_zero] at hx
      exact Units.ne_zero γ hx.symm
    obtain ⟨h, hh⟩ := hdiv x.toHahn.order
    let y : RankOneHahn Γ k := ofHahn (_root_.HahnSeries.single h 1)
    have hy_ne : y ≠ 0 := fun h0 ↦
      _root_.HahnSeries.single_ne_zero (one_ne_zero : (1 : k) ≠ 0) (congrArg toHahn h0)
    let δ : A.ValueGroupˣ := Units.mk0 (A.valuation y) ((A.valuation.ne_zero_iff).mpr hy_ne)
    refine ⟨δ, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    dsimp only [δ]
    rw [Units.val_mk0, ← map_pow, ← hx]
    refine (valuation_eq_iff_order_eq (pow_ne_zero m hy_ne) hx_ne).mpr ?_
    have hy_pow : ∀ n : ℕ, (y ^ n).toHahn = _root_.HahnSeries.single (n • h) 1 := by
      intro n
      rw [toHahn_pow, toHahn_ofHahn]
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, ihn, _root_.HahnSeries.single_mul_single, succ_nsmul, one_mul]
    rw [hy_pow m, _root_.HahnSeries.order_single one_ne_zero, hh]

/-- **Perfectoidness of Rank-One Hahn Series Fields.**
In characteristic `p`, `RankOneHahn Γ k` is a perfectoid field whenever `k` is a `PerfectField`
and `Γ` is `p`-divisible. -/
theorem isPerfectoidField {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    IsPerfectoidField p (RankOneHahn Γ k) := by
  have _ : PerfectRing k p := PerfectField.toPerfectRing p
  have _ : PerfectRing (RankOneHahn Γ k) p := perfectRing_of_divisible hdiv
  exact isPerfectoidField_iff_perfectRing.mpr inferInstance

end Normed

section Rat

variable {k : Type u} [Field k]

instance instIsPerfectoidFieldRat {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k] :
    IsPerfectoidField p (RankOneHahn ℚ k) :=
  isPerfectoidField fun q : ℚ ↦
    ⟨q / p, by
      rw [nsmul_eq_mul]
      exact mul_div_cancel₀ q (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)⟩

/-- `RankOneHahn ℚ k` has divisible value group. -/
theorem isDivisibleValueGroup_rat :
    (_root_.PerfectoidField.valuationSubring (RankOneHahn ℚ k)).IsDivisibleValueGroup := by
  rw [ValuationSubring.isDivisibleValueGroup_iff]
  intro m hm
  rw [exists_pow_eq_valueGroup_iff]
  intro q
  refine ⟨q / m, ?_⟩
  rw [nsmul_eq_mul]
  exact mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hm)

end Rat

end RankOneHahn

end RankOneHahn

/-! ### The $p$-adic Localized Value Group $\mathbb{Z}[1/p] \subseteq \mathbb{Q}$ -/

section ZInvP

/-- The subring `ℤ[1/p] ⊆ ℚ` generated by `p⁻¹`, serving as a canonical `p`-divisible,
prime-to-`p` non-divisible rank-one value group. -/
@[expose]
def ZInvP (p : ℕ) : Subring ℚ :=
  Subring.closure {(p : ℚ)⁻¹}

/-- The generator `(p : ℚ)⁻¹` belongs to `ZInvP p`. -/
theorem inv_natCast_mem_zInvP (p : ℕ) : (p : ℚ)⁻¹ ∈ ZInvP p :=
  Subring.subset_closure (Set.mem_singleton _)

/-- Every element of `ZInvP p` is of the form `a / p ^ k` for some `a : ℤ` and `k : ℕ`. -/
theorem exists_int_div_pow_zInvP {p : ℕ} [Fact p.Prime] (x : ZInvP p) :
    ∃ (a : ℤ) (k : ℕ), (x : ℚ) = (a : ℚ) / (p : ℚ) ^ k := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcl : ∀ q ∈ Subring.closure {(p : ℚ)⁻¹},
      ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (p : ℚ) ^ k := by
    intro q hq_cl
    refine Subring.closure_induction
      (fun q hq ↦ ?_) ⟨0, 0, by simp⟩ ⟨1, 0, by simp⟩
      (fun q₁ q₂ _ _ ⟨a₁, k₁, h₁⟩ ⟨a₂, k₂, h₂⟩ ↦ ?_)
      (fun q _ ⟨a, k, h⟩ ↦ ⟨-a, k, by rw [h, Int.cast_neg, neg_div]⟩)
      (fun q₁ q₂ _ _ ⟨a₁, k₁, h₁⟩ ⟨a₂, k₂, h₂⟩ ↦ ?_) hq_cl
    · rw [Set.mem_singleton_iff.mp hq]
      exact ⟨1, 1, by simp [div_eq_mul_inv]⟩
    · refine ⟨a₁ * (p : ℤ) ^ k₂ + a₂ * (p : ℤ) ^ k₁, k₁ + k₂, ?_⟩
      have hp1 : (p : ℚ) ^ k₁ ≠ 0 := pow_ne_zero k₁ hp0
      have hp2 : (p : ℚ) ^ k₂ ≠ 0 := pow_ne_zero k₂ hp0
      rw [h₁, h₂, pow_add, div_add_div _ _ hp1 hp2]
      push_cast
      ring
    · refine ⟨a₁ * a₂, k₁ + k₂, ?_⟩
      rw [h₁, h₂, pow_add, div_mul_div_comm]
      push_cast
      rfl
  exact hcl x.val x.property

/-- `ZInvP p` is `p`-divisible as an additive group. -/
theorem exists_nsmul_eq_zInvP {p : ℕ} [Fact p.Prime] (g : ZInvP p) :
    ∃ h : ZInvP p, p • h = g := by
  refine ⟨⟨(p : ℚ)⁻¹ * g.val, mul_mem (inv_natCast_mem_zInvP p) g.property⟩, Subtype.ext ?_⟩
  change (p : ℚ) * ((p : ℚ)⁻¹ * g.val) = g.val
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), one_mul]

instance instIsPerfectoidFieldZInvP {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectField k] :
    IsPerfectoidField p (RankOneHahn (ZInvP p) k) :=
  RankOneHahn.isPerfectoidField exists_nsmul_eq_zInvP

/-- Every nonzero element of `ZInvP p` fails to be divisible by some prime `q ≠ p`. -/
theorem exists_prime_ne_not_nsmul_zInvP {p : ℕ} [Fact p.Prime] {x : ZInvP p} (hx : x ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ¬ ∃ y : ZInvP p, q • y = x := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  obtain ⟨a, k, ha⟩ := exists_int_div_pow_zInvP x
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hx
    apply Subtype.ext
    change (x : ℚ) = 0
    rw [ha, h0, Int.cast_zero, zero_div]
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max p a.natAbs + 1)
  have hq_gt_p : p < q := lt_of_le_of_lt (le_max_left p a.natAbs) hq_ge
  have hq_gt_a : a.natAbs < q := lt_of_le_of_lt (le_max_right p a.natAbs) hq_ge
  refine ⟨q, hq_prime, hq_gt_p.ne', ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨b, m, hb⟩ := exists_int_div_pow_zInvP y
  have hrat : ((q : ℚ) * b) / (p : ℚ) ^ m = (a : ℚ) / (p : ℚ) ^ k := by
    have h1 : (q • y : ZInvP p).val = x.val := congrArg Subtype.val hy
    simpa [nsmul_eq_mul, hb, ha, mul_div_assoc'] using h1
  have hclear : (q : ℚ) * (b : ℚ) * (p : ℚ) ^ k = (a : ℚ) * (p : ℚ) ^ m :=
    (div_eq_div_iff (pow_ne_zero m hp0) (pow_ne_zero k hp0)).mp hrat
  have hint : (q : ℤ) * b * (p : ℤ) ^ k = a * (p : ℤ) ^ m := by
    exact_mod_cast hclear
  have hdvd_nat : q ∣ a.natAbs * p ^ m := by
    have hdvd_int : (q : ℤ) ∣ a * (p : ℤ) ^ m := ⟨b * (p : ℤ) ^ k, by rw [← hint]; ring⟩
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hcop : q.Coprime (p ^ m) := by
    refine Nat.Coprime.pow_right m (hq_prime.coprime_iff_not_dvd.mpr fun hqp ↦ ?_)
    exact hq_gt_p.not_ge (Nat.le_of_dvd hp_prime.pos hqp)
  have hdvd_a : q ∣ a.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  exact hq_gt_a.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) hdvd_a)

/-- The multiplicative value group of any perfectoid field at `p` is `p`-divisible. -/
theorem exists_pow_eq_valueGroup (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] (γ : (_root_.PerfectoidField.valuationSubring K).ValueGroupˣ) :
    ∃ δ : (_root_.PerfectoidField.valuationSubring K).ValueGroupˣ, δ ^ p = γ := by
  let A := _root_.PerfectoidField.valuationSubring K
  obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective A (γ : A.ValueGroup)
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact Units.ne_zero γ hx.symm
  obtain ⟨y, hy⟩ := IsPerfectoidField.exists_norm_pow_eq (p := p) x
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (Fact.out : p.Prime).ne_zero] at hy
    exact (norm_pos_iff.mpr hx_ne).ne hy
  refine ⟨Units.mk0 (A.valuation y) ((A.valuation.ne_zero_iff).mpr hy_ne), Units.ext ?_⟩
  change (A.valuation y) ^ p = (γ : A.ValueGroup)
  rw [← hx, ← map_pow, _root_.PerfectoidField.valuation_eq_valuation_iff, norm_pow]
  exact hy

/-- Sharpness witness: over the discrete group `ℤ`, `RankOneHahn ℤ (ZMod p)` is a complete
ultrametric field of characteristic `p` with perfect residue field, yet is NOT perfectoid. -/
theorem not_isPerfectoidField_rankOneHahn_int (p : ℕ) [Fact p.Prime] :
    ¬ IsPerfectoidField p (RankOneHahn ℤ (ZMod p)) := by
  intro hperf
  have hdiv := (RankOneHahn.exists_pow_eq_valueGroup_iff
    (Γ := ℤ) (k := ZMod p) (m := p)).mp
    (exists_pow_eq_valueGroup p (RankOneHahn ℤ (ZMod p)))
  obtain ⟨h, hh⟩ := hdiv 1
  have hp1 : 1 < (p : ℤ) := mod_cast (Fact.out : p.Prime).one_lt
  rw [nsmul_eq_mul] at hh
  rcases le_or_gt h 0 with hle | hgt
  · have : (p : ℤ) * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  · have : (p : ℤ) ≤ (p : ℤ) * h := le_mul_of_one_le_right (by positivity) hgt
    linarith

end ZInvP

end PaperLib.PerfectoidField

end
