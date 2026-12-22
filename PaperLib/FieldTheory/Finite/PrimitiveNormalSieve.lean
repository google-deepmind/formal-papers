module

public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Structure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Squarefree

import PaperLib.FieldTheory.Finite.FiniteFieldIndicators
import PaperLib.FieldTheory.Finite.FrobeniusOrder.Counting
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Lenstra--Schoof Character-Sum Bounds and the Cohen--Huczynska Sieve

This module proves the Gauss-sum character bound (Lenstra--Schoof 1987) and the multiplicative-and-
additive sieving existence criteria (Cohen--Huczynska 2003) for simultaneously `IsMFree` and
`IsGFree` elements over finite field extensions, completely under standard Lean axioms.

## Main declarations

* `PaperLib.FiniteField.natCard_isMFree_and_isGFree_ge`:
  Gauss-sum lower bound on the number of elements simultaneously `IsMFree e` and `IsGFree F g`.
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_bound`:
  Lenstra--Schoof unsieved existence criterion from `((W_e - 1) * (W_g - 1) < √|E|)`.
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_sieve`:
  Cohen--Huczynska prime/polynomial sieve criterion when complementary irreducibles `I₀` are
  nonempty.
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_sieve_empty`:
  Cohen--Huczynska sieve criterion when `I₀ = ∅`.

## References

* Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet, *Primitive normal pairs with
  prescribed traces over finite fields*, arXiv:2405.19068 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField
open PaperLib.Polynomial

/-! ### 1. Combinatorial Helpers for Squarefree Divisors -/

section Helpers

private lemma isMFree_of_dvd {E : Type*} [Field E] {e₁ e₂ : ℕ} (h12 : e₁ ∣ e₂) {α : E}
    (h2 : IsMFree e₂ α) : IsMFree e₁ α := by
  rw [isMFree_iff] at h2 ⊢
  exact ⟨h2.1, h12.trans h2.2.1, fun d hd β hβ ↦ h2.2.2 d (hd.trans h12) β hβ⟩

private lemma isGFree_of_dvd {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {g₁ g₂ : F[X]} (h12 : g₁ ∣ g₂) {α : E} (h2 : IsGFree F g₂ α) : IsGFree F g₁ α := by
  rw [isGFree_iff] at h2 ⊢
  exact ⟨h12.trans h2.1, fun h hm hd β hβ ↦ h2.2 h hm (hd.trans h12) β hβ⟩

private lemma moebius_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    ArithmeticFunction.moebius (∏ p ∈ T, p) = (-1 : ℤ) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hp_pr := hT p (Finset.mem_insert_self p T)
    have hT_pr : ∀ q ∈ T, Nat.Prime q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_pr (hT_pr q hq)).mpr fun heq ↦ hp (heq ▸ hq)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp_pr, ih hT_pr, pow_succ']

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ {T : Finset ℕ}, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := fun {T} ↦ by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]; intro hd
    rcases hp.dvd_mul.mp hd with hpa | hpT
    · exact ⟨a, Finset.mem_insert_self a T, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hpT; exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

private lemma prod_primes_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq; simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂; ext p
  have hp_mem : ∀ T : Finset ℕ, T ⊆ P → (p ∈ T ↔ Nat.Prime p ∧ p ∣ ∏ q ∈ T, q) := fun T hTP ↦
    ⟨fun hp ↦ ⟨hP p (hTP hp), Finset.dvd_prod_of_mem _ hp⟩, fun ⟨hp_pr, hdvd⟩ ↦ by
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hP q (hTP hq))).mp hpq]⟩
  dsimp only at heq; rw [hp_mem T₁ hT₁, hp_mem T₂ hT₂, heq]

private lemma image_prod_primeFactors_powerset {e : ℕ} (he : 0 < e) :
    e.primeFactors.powerset.image (fun T : Finset ℕ ↦ ∏ p ∈ T, p) =
      e.divisors.filter Squarefree := by
  ext d; simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨T, hTP, rfl⟩
    have hT_dvd : ∏ p ∈ T, p ∣ ∏ p ∈ e.primeFactors, p := by
      rw [← Finset.prod_sdiff hTP]; exact dvd_mul_left _ _
    exact ⟨⟨hT_dvd.trans e.prod_primeFactors_dvd, he.ne'⟩,
      e.squarefree_prod_primeFactors.squarefree_of_dvd hT_dvd⟩
  · rintro ⟨⟨hd_dvd, _⟩, hd_sq⟩
    exact ⟨d.primeFactors, Nat.primeFactors_mono hd_dvd he.ne',
      Nat.prod_primeFactors_of_squarefree hd_sq⟩

private lemma monic_irreducible_coprime_prod {F : Type*} [Field F] {T : Finset F[X]}
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p) {q : F[X]} (hq : q.Monic ∧ Irreducible q)
    (hqn : q ∉ T) : IsCoprime q (∏ p ∈ T, p) :=
  IsCoprime.prod_right fun p hp ↦ (hq.2.isCoprime_or_dvd p).resolve_right fun hdvd ↦ hqn <| by
    rwa [eq_of_monic_of_associated hq.1 (hT p hp).1 (hq.2.associated_of_dvd (hT p hp).2 hdvd)]

private lemma prod_monic_irreducibles_spec {F : Type*} [Field F] {T : Finset F[X]}
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p) :
    (∏ p ∈ T, p).Monic ∧ Squarefree (∏ p ∈ T, p) ∧
      (@Finset.filter F[X] Irreducible (Classical.decPred _)
        (∏ p ∈ T, p).monicDivisors = T) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨monic_one, squarefree_one, Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_⟩
    rw [Finset.prod_empty, Finset.mem_filter, mem_monicDivisors one_ne_zero] at hr
    exact hr.2.not_isUnit (isUnit_of_dvd_one hr.1.2)
  | @insert p T hp ih =>
    have hp_s := hT p (Finset.mem_insert_self p T)
    have hT_s : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨hTm, hTsq, hTfilt⟩ := ih hT_s
    have hmon : (∏ q ∈ insert p T, q).Monic := by rw [Finset.prod_insert hp]; exact hp_s.1.mul hTm
    refine ⟨hmon, ?_, ?_⟩
    · rw [Finset.prod_insert hp]
      exact squarefree_mul_iff.mpr
        ⟨(monic_irreducible_coprime_prod hT_s hp_s hp).isRelPrime, hp_s.2.squarefree, hTsq⟩
    · ext r; simp only [Finset.mem_filter, mem_monicDivisors hmon.ne_zero, Finset.mem_insert]
      rw [Finset.prod_insert hp]; constructor
      · rintro ⟨⟨hr_m, hr_d⟩, hr_i⟩
        rcases hr_i.prime.dvd_or_dvd hr_d with hrp | hrT
        · exact Or.inl (eq_of_monic_of_associated hr_m hp_s.1
            (hr_i.associated_of_dvd hp_s.2 hrp))
        · right; rw [← hTfilt, Finset.mem_filter, mem_monicDivisors hTm.ne_zero]
          exact ⟨⟨hr_m, hrT⟩, hr_i⟩
      · rintro (rfl | hrT)
        · exact ⟨⟨hp_s.1, dvd_mul_right _ _⟩, hp_s.2⟩
        · have hr_mem : r ∈ T := hrT
          rw [← hTfilt, Finset.mem_filter, mem_monicDivisors hTm.ne_zero] at hr_mem
          exact ⟨⟨hr_mem.1.1, dvd_mul_of_dvd_right hr_mem.1.2 _⟩, hr_mem.2⟩

private lemma prod_monic_irreducibles_injOn {F : Type*} [Field F] {I : Finset F[X]}
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p) :
    Set.InjOn (fun T : Finset F[X] ↦ ∏ p ∈ T, p) (I.powerset : Set (Finset F[X])) := by
  classical
  intro T₁ hT₁ T₂ hT₂ heq; simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  have h1 := (prod_monic_irreducibles_spec fun p hp ↦ hI p (hT₁ hp)).2.2
  have h2 := (prod_monic_irreducibles_spec fun p hp ↦ hI p (hT₂ hp)).2.2
  dsimp only at heq; rw [← h1, heq, h2]

private lemma image_prod_monic_irreducibles_powerset {F : Type*} [Field F] [DecidableEq F]
    {f : F[X]} (hf : f ≠ 0) :
    (@Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors).powerset.image
        (fun T : Finset F[X] ↦ ∏ p ∈ T, p) =
      @Finset.filter F[X] Squarefree (Classical.decPred _) f.monicDivisors := by
  classical
  let I := @Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors
  have hI : ∀ p ∈ I, p.Monic ∧ Irreducible p := fun p hp ↦ by
    rw [Finset.mem_filter, mem_monicDivisors hf] at hp; exact ⟨hp.1.1, hp.2⟩
  ext h; simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, mem_monicDivisors hf]
  constructor
  · rintro ⟨T, hTI, rfl⟩
    have hT : ∀ p ∈ T, p.Monic ∧ Irreducible p := fun p hp ↦ hI p (hTI hp)
    have hTdvd : ∏ p ∈ T, p ∣ f := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hp ih =>
        rw [Finset.prod_insert hp]
        have hT_s : ∀ q ∈ T, q.Monic ∧ Irreducible q :=
          fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
        exact (monic_irreducible_coprime_prod hT_s (hT p (Finset.mem_insert_self p T)) hp).mul_dvd
          ((mem_monicDivisors hf).mp (Finset.mem_filter.mp (hTI (Finset.mem_insert_self p T))).1).2
          (ih (fun q hq ↦ hTI (Finset.mem_insert_of_mem hq)) hT_s)
    obtain ⟨hTm, hTsq, _⟩ := prod_monic_irreducibles_spec hT; exact ⟨⟨hTm, hTdvd⟩, hTsq⟩
  · rintro ⟨⟨hm, hdvd⟩, hsq⟩
    have hind : ∀ n : ℕ, ∀ g : F[X], g.natDegree = n → g.Monic → Squarefree g → g ∣ f →
        ∃ T ⊆ I, ∏ p ∈ T, p = g := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rintro g rfl hg_m hg_sq hg_dvd
        by_cases hg1 : g = 1
        · exact ⟨∅, Finset.empty_subset _, by simp [hg1]⟩
        · obtain ⟨p, hp_i, hp_d⟩ := WfDvdMonoid.exists_irreducible_factor
            (fun hu ↦ hg1 (hg_m.eq_one_of_isUnit hu)) hg_m.ne_zero
          let q := normalize p; have hq_m : q.Monic := monic_normalize hp_i.ne_zero
          have hq_i : Irreducible q := (normalize_associated p).symm.irreducible hp_i
          have hq_d : q ∣ g := (normalize_associated p).dvd.trans hp_d
          have ⟨g', hg'⟩ := hq_d; have hg'_m : g'.Monic := hq_m.of_mul_monic_left (hg' ▸ hg_m)
          have hq_deg : 0 < q.natDegree :=
            natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq_i)
          have hg_deg : g.natDegree = q.natDegree + g'.natDegree := by
            rw [hg', natDegree_mul hq_m.ne_zero hg'_m.ne_zero]
          obtain ⟨T', hT'_sub, hT'_prod⟩ := ih g'.natDegree (by omega) g' rfl hg'_m
            (hg_sq.squarefree_of_dvd (hg' ▸ dvd_mul_left g' q))
            ((hg' ▸ dvd_mul_left g' q).trans hg_dvd)
          have hq_nm : q ∉ T' := fun hqT ↦ hq_i.not_isUnit (hg_sq q <| by
            rw [hg']; exact mul_dvd_mul_left q (hT'_prod ▸ Finset.dvd_prod_of_mem _ hqT))
          refine ⟨insert q T', Finset.insert_subset (Finset.mem_filter.mpr
            ⟨(mem_monicDivisors hf).mpr ⟨hq_m, hq_d.trans hg_dvd⟩, hq_i⟩) hT'_sub, ?_⟩
          rw [Finset.prod_insert hq_nm, hT'_prod, ← hg']
    exact hind h.natDegree h rfl hm hsq hdvd

end Helpers

/-! ### 2. Exact Count, Lenstra--Schoof Bound, and Cohen--Huczynska Sieve -/

section Sieve

private noncomputable def charBlock (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (d : ℕ) (h : F[X]) : ℂ :=
  ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
    ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
    ∑ χ ∈ @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = d) (Classical.decPred _)
        (@Finset.univ _ (Fintype.ofFinite _)),
      ∑ ψ ∈ @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h) (Classical.decPred _)
        (@Finset.univ _ (Fintype.ofFinite _)), gaussSum χ ψ

private noncomputable def doubleErrorSum (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] (e : ℕ) (g : F[X]) : ℂ :=
  ∑ d ∈ (e.divisors.filter Squarefree).erase 1,
    ∑ h ∈ (@Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors).erase 1,
      charBlock F (E := E) d h

private lemma charBlock_one_one {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] : charBlock F (E := E) 1 1 = (Nat.card E : ℂ) - 1 := by
  classical
  unfold charBlock
  have hS1 : @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = 1) (Classical.decPred _)
      (@Finset.univ _ (Fintype.ofFinite _)) = {1} := by ext χ; simp [orderOf_eq_one_iff]
  have hS2 : @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = 1) (Classical.decPred _)
      (@Finset.univ _ (Fintype.ofFinite _)) = {1} := by ext ψ; simp [charFqOrder_eq_one_iff]
  rw [hS1, hS2, Finset.sum_singleton, Finset.sum_singleton, gaussSum_one_one,
    Nat.card_eq_fintype_card,
    Fintype.card_units]
  simp [gFreeMoebius_one, eulerTotient_one, Nat.cast_sub Fintype.card_pos]

private lemma charBlock_one_right {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d : ℕ} (hd1 : d ≠ 1) : charBlock F (E := E) d 1 = 0 := by
  classical
  unfold charBlock
  have hS2 : @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = 1) (Classical.decPred _)
      (@Finset.univ _ (Fintype.ofFinite _)) = {1} := by ext ψ; simp [charFqOrder_eq_one_iff]
  rw [hS2]
  have hsum0 : ∑ χ ∈ @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = d)
      (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _)),
      ∑ ψ ∈ ({1} : Finset (AddChar E ℂ)), gaussSum χ ψ = 0 :=
    Finset.sum_eq_zero fun χ hχ ↦ by
      rw [Finset.sum_singleton]
      exact gaussSum_one_right fun hχ1 ↦ hd1 (by
        have hord : orderOf χ = d := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ; exact hχ
        rw [hχ1, orderOf_one] at hord; exact hord.symm)
  rw [hsum0, mul_zero]

private lemma charBlock_one_left {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {h : F[X]} (hh_m : h.Monic) (hh_dvd : h ∣ X ^ Module.finrank F E - 1)
    (hh1 : h ≠ 1) : charBlock F (E := E) 1 h = -(gFreeMoebius h : ℂ) := by
  classical
  unfold charBlock
  have hS1 : @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = 1) (Classical.decPred _)
      (@Finset.univ _ (Fintype.ofFinite _)) = {1} := by ext χ; simp [orderOf_eq_one_iff]
  rw [hS1, Finset.sum_singleton]
  let Sψ := @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))
  have hsum_ψ : ∑ ψ ∈ Sψ, gaussSum (1 : MulChar E ℂ) ψ = -(eulerTotient h : ℂ) := by
    have hc : ∀ ψ ∈ Sψ, gaussSum (1 : MulChar E ℂ) ψ = -1 := fun ψ hψ ↦
      gaussSum_one_left fun hψ1 ↦ hh1 (by
        have hfq : charFqOrder F ψ = h := by simp only [Sψ, Finset.mem_filter] at hψ; exact hψ.2
        rw [hψ1, charFqOrder_eq_one_iff.mpr rfl] at hfq; exact hfq.symm)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have heqv : {ψ : AddChar E ℂ // charFqOrder F ψ = h} ≃ Sψ :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Sψ]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heqv,
      natCard_charFqOrder_eq hh_m hh_dvd]
  have heul0 : (eulerTotient h : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eulerTotient_pos hh_m.ne_zero).ne'
  change _ * _ * ∑ ψ ∈ Sψ, gaussSum (1 : MulChar E ℂ) ψ = _
  rw [hsum_ψ]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one, Nat.cast_one,
    div_one, one_mul]
  calc ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) * -(eulerTotient h : ℂ)
      = -((gFreeMoebius h : ℂ) * ((eulerTotient h : ℂ) / (eulerTotient h : ℂ))) := by ring
    _ = -(gFreeMoebius h : ℂ) := by rw [div_self heul0, mul_one]

private lemma natCard_isMFree_and_isGFree_eq_main_add_error {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {e : ℕ} (he : e ∣ Nat.card E - 1)
    {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1) (hg1 : 0 < g.natDegree) :
    (Nat.card {α : E // IsMFree e α ∧ IsGFree F g α} : ℝ) =
      ((e.totient : ℝ) / (e : ℝ)) * ((eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree) *
        ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e g).re) := by
  classical
  let _ := Classical.decEq E
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hg0 : g ≠ 0 := fun h0 ↦
    X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (zero_dvd_iff.mp (h0 ▸ hg))
  have he_pos : 0 < e :=
    Nat.pos_of_dvd_of_pos he (by rw [← Nat.card_units]; exact Nat.card_pos)
  let D_e := e.divisors.filter Squarefree
  let D_g := @Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors
  have hsum_ind : (Nat.card {α : E // IsMFree e α ∧ IsGFree F g α} : ℂ) =
      ∑ α : E, eFreeIndicator E e α * gFreeIndicator F g α := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α = 0
    · subst hα; have hm0 : ¬ IsMFree e (0 : E) := fun hm ↦ (isMFree_iff.mp hm).1 rfl; simp [hm0]
    · rw [eFreeIndicator_eq_indicator he hα, gFreeIndicator_eq_indicator hg α]
      by_cases hm : IsMFree e α <;> by_cases hg' : IsGFree F g α
      · rw [ite_eq_left ⟨hm, hg'⟩, ite_eq_left hm, ite_eq_left hg', mul_one, Nat.cast_one]
      · rw [ite_eq_right fun h ↦ hg' h.2, ite_eq_left hm, ite_eq_right hg', mul_zero, Nat.cast_zero]
      · rw [ite_eq_right fun h ↦ hm h.1, ite_eq_right hm, ite_eq_left hg', zero_mul, Nat.cast_zero]
      · rw [ite_eq_right fun h ↦ hm h.1, ite_eq_right hm, ite_eq_right hg', zero_mul, Nat.cast_zero]
  have hsum_exp : (∑ α : E, eFreeIndicator E e α * gFreeIndicator F g α) =
      ((e.totient : ℂ) / (e : ℂ)) * ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) *
        ∑ d ∈ D_e, ∑ h ∈ D_g, charBlock F (E := E) d h := by
    let Sχ : ℕ → Finset (MulChar E ℂ) := fun d ↦
      @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = d) (Classical.decPred _)
        (@Finset.univ _ (Fintype.ofFinite _))
    let Sψ : F[X] → Finset (AddChar E ℂ) := fun h ↦
      @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h) (Classical.decPred _)
        (@Finset.univ _ (Fintype.ofFinite _))
    have he_ind : ∀ α : E, eFreeIndicator E e α = ((e.totient : ℂ) / (e : ℂ)) *
        ∑ d ∈ D_e, ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
          ∑ χ ∈ Sχ d, χ α := fun α ↦ by
      rw [eFreeIndicator_def]; dsimp only; congr 1
      refine (Finset.sum_filter_of_ne (p := Squarefree) fun d _ hf0 ↦ ?_).symm.trans ?_
      · by_contra hnsq
        exact hf0 (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
      · exact Finset.sum_congr (by ext; simp [D_e]) fun d _ ↦ by congr 1
    have hg_ind : ∀ α : E, gFreeIndicator F g α =
        ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) *
        ∑ h ∈ D_g, ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
          ∑ ψ ∈ Sψ h, ψ α := fun α ↦ by
      rw [gFreeIndicator_def]; dsimp only; congr 1
      refine (Finset.sum_filter_of_ne (p := Squarefree) fun h hh hf0 ↦ ?_).symm.trans ?_
      · by_contra hnsq
        exact hf0 (by simp [gFreeMoebius_def, ((mem_monicDivisors hg0).mp hh).1, hnsq])
      · exact Finset.sum_congr (by ext; simp [D_g]) fun h _ ↦ by congr 1
    simp_rw [he_ind, hg_ind, mul_mul_mul_comm, ← Finset.mul_sum]; congr 1
    have hexp : (∑ α : E,
        (∑ d ∈ D_e, ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) * ∑ χ ∈ Sχ d, χ α) *
        (∑ h ∈ D_g, ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) * ∑ ψ ∈ Sψ h, ψ α)) =
        ∑ α : E, ∑ d ∈ D_e, ∑ h ∈ D_g,
          ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
            ((gFreeMoebius h : ℂ) / (eulerTotient h : ℂ)) *
            ∑ χ ∈ Sχ d, ∑ ψ ∈ Sψ h, χ α * ψ α := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [mul_mul_mul_comm, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hexp, Finset.sum_comm (s := Finset.univ) (t := D_e)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := D_g)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp_rw [← Finset.mul_sum]; unfold charBlock; congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := Sχ d)]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Sψ h)]; rfl
  have h1_De : 1 ∈ D_e :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr he_pos.ne', squarefree_one⟩
  have h1_Dg : (1 : F[X]) ∈ D_g := Finset.mem_filter.mpr
    ⟨(mem_monicDivisors hg0).mpr ⟨monic_one, one_dvd g⟩, squarefree_one⟩
  have h1h : ∑ h ∈ D_g.erase 1, charBlock F (E := E) 1 h = 1 := by
    have hterm : ∀ h ∈ D_g.erase 1, charBlock F (E := E) 1 h = -(gFreeMoebius h : ℂ) :=
      fun h hh ↦ by
      obtain ⟨hh_m, hh_d⟩ := (mem_monicDivisors hg0).mp (Finset.mem_filter.mp
        (Finset.mem_of_mem_erase hh)).1
      exact charBlock_one_left hh_m (hh_d.trans hg) (Finset.ne_of_mem_erase hh)
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hsum_Dg : ∑ h ∈ D_g, (gFreeMoebius h : ℂ) = 0 := by
      have hflt : ∑ h ∈ g.monicDivisors, (gFreeMoebius h : ℂ) = ∑ h ∈ D_g, (gFreeMoebius h : ℂ) :=
        (Finset.sum_filter_of_ne (p := Squarefree) fun h hh hf0 ↦ by
          by_contra hnsq; exact hf0 (by simp [gFreeMoebius_def, ((mem_monicDivisors hg0).mp hh).1,
            hnsq])).symm.trans (Finset.sum_congr (by ext; simp [D_g]) fun _ _ ↦ rfl)
      rw [← hflt, monicDivisors_of_associated (normalize_associated g).symm,
        sum_monicDivisors_gFreeMoebius (monic_normalize hg0), ite_eq_right]
      intro hn1; have hd := congrArg natDegree hn1; rw [natDegree_normalize, natDegree_one] at hd
      omega
    rw [← Finset.add_sum_erase D_g _ h1_Dg, gFreeMoebius_one] at hsum_Dg
    have : (1 : ℂ) + ∑ h ∈ D_g.erase 1, (gFreeMoebius h : ℂ) = 0 := by simpa using hsum_Dg
    rw [eq_neg_of_add_eq_zero_right this]; ring
  have hsplit : ∑ d ∈ D_e, ∑ h ∈ D_g, charBlock F (E := E) d h =
      (Nat.card E : ℂ) + doubleErrorSum F (E := E) e g := by
    rw [← Finset.add_sum_erase D_e _ h1_De, ← Finset.add_sum_erase D_g _ h1_Dg,
      charBlock_one_one, h1h]
    have hrem : ∑ d ∈ D_e.erase 1, ∑ h ∈ D_g, charBlock F (E := E) d h =
        doubleErrorSum F (E := E) e g := by
      refine (Finset.sum_congr (by ext; simp [D_e]) fun d hd ↦ ?_)
      rw [← Finset.add_sum_erase D_g _ h1_Dg, charBlock_one_right (Finset.ne_of_mem_erase hd),
        zero_add]
    rw [hrem]; ring
  have hcast : ((e.totient : ℂ) / (e : ℂ)) *
      ((eulerTotient g : ℂ) / (Nat.card F : ℂ) ^ g.natDegree) =
      ((((e.totient : ℝ) / (e : ℝ)) *
        ((eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast] at hsum_exp
  have hcast2 : (Nat.card E : ℂ) + doubleErrorSum F (E := E) e g =
      (((Nat.card E : ℝ) : ℂ) + doubleErrorSum F (E := E) e g) := by push_cast; rfl
  rw [hcast2] at hsplit
  have hre := congrArg Complex.re ((hsum_ind.trans hsum_exp).trans (by rw [hsplit]))
  simp only [Complex.natCast_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact hre

private lemma norm_charBlock_le {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d : ℕ} (hd_sq : Squarefree d) (hd_dvd : d ∣ Nat.card E - 1) (hd1 : d ≠ 1)
    {h : F[X]} (hh_m : h.Monic) (hh_sq : Squarefree h) (hh_dvd : h ∣ X ^ Module.finrank F E - 1)
    (hh1 : h ≠ 1) : ‖charBlock F (E := E) d h‖ ≤ Real.sqrt (Nat.card E) := by
  classical
  let Sχ := @Finset.filter (MulChar E ℂ) (fun χ ↦ orderOf χ = d) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))
  let Sψ := @Finset.filter (AddChar E ℂ) (fun ψ ↦ charFqOrder F ψ = h) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by rw [← Nat.card_units]; exact Nat.card_pos)
  have hmoeb : ‖(ArithmeticFunction.moebius d : ℂ)‖ = 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hd_sq,
      moebius_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors hp]; simp
  have hgmoeb : ‖(gFreeMoebius h : ℂ)‖ = 1 := by
    rw [gFreeMoebius_def, ite_eq_left ⟨hh_m, hh_sq⟩]; simp
  have hsum_le : ‖∑ χ ∈ Sχ, ∑ ψ ∈ Sψ, gaussSum χ ψ‖ ≤
      (d.totient : ℝ) * (eulerTotient h : ℝ) * Real.sqrt (Nat.card E) := by
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ χ ∈ Sχ, ‖∑ ψ ∈ Sψ, gaussSum χ ψ‖ ≤
        (eulerTotient h : ℝ) * Real.sqrt (Nat.card E) := fun χ hχ ↦ by
      have hχ1 : χ ≠ 1 := fun h1 ↦ hd1 (by
        have hord : orderOf χ = d := by simp only [Sχ, Finset.mem_filter] at hχ; exact hχ.2
        rw [h1, orderOf_one] at hord; exact hord.symm)
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ψ ∈ Sψ, ‖gaussSum χ ψ‖ = Real.sqrt (Nat.card E) := fun ψ hψ ↦ by
        have hψ1 : ψ ≠ 1 := fun h1 ↦ hh1 (by
          have hfq : charFqOrder F ψ = h := by simp only [Sψ, Finset.mem_filter] at hψ; exact hψ.2
          rw [h1, charFqOrder_eq_one_iff.mpr rfl] at hfq; exact hfq.symm)
        rw [TauCeti.norm_gaussSum hχ1 (AddChar.IsPrimitive.of_ne_one hψ1), Nat.card_eq_fintype_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have heqv : {ψ : AddChar E ℂ // charFqOrder F ψ = h} ≃ Sψ :=
        Equiv.subtypeEquivRight fun _ ↦ by simp [Sψ]
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heqv,
        natCard_charFqOrder_eq hh_m hh_dvd]
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have heqv : {χ : MulChar E ℂ // orderOf χ = d} ≃ Sχ :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Sχ]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heqv,
      natCard_mulChar_orderOf_eq hd_dvd]
  unfold charBlock; change ‖_ * _ * ∑ χ ∈ Sχ, ∑ ψ ∈ Sψ, gaussSum χ ψ‖ ≤ _
  rw [norm_mul, norm_mul, norm_div, norm_div, hmoeb, hgmoeb, Complex.norm_natCast,
    Complex.norm_natCast]
  have hdt : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hht : (eulerTotient h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (eulerTotient_pos hh_m.ne_zero).ne'
  calc (1 / (d.totient : ℝ)) * (1 / (eulerTotient h : ℝ)) *
        ‖∑ χ ∈ Sχ, ∑ ψ ∈ Sψ, gaussSum χ ψ‖
      ≤ (1 / (d.totient : ℝ)) * (1 / (eulerTotient h : ℝ)) *
          ((d.totient : ℝ) * (eulerTotient h : ℝ) * Real.sqrt (Nat.card E)) := by gcongr
    _ = Real.sqrt (Nat.card E) := by field_simp [hdt, hht]

private lemma norm_sum_charBlock_le {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {e : ℕ} (he : e ∣ Nat.card E - 1)
    {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1)
    (Sd : Finset ℕ) (hSd : ∀ d ∈ Sd, d ∈ e.divisors.filter Squarefree ∧ d ≠ 1)
    (Sh : Finset F[X])
    (hSh : ∀ h ∈ Sh, h ∈ (@Finset.filter F[X] Squarefree (Classical.decPred _)
      g.monicDivisors) ∧ h ≠ 1) :
    ‖∑ d ∈ Sd, ∑ h ∈ Sh, charBlock F (E := E) d h‖ ≤
      (Sd.card : ℝ) * (Sh.card : ℝ) * Real.sqrt (Nat.card E) := by
  classical
  have hg0 : g ≠ 0 := fun h0 ↦
    X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (zero_dvd_iff.mp (h0 ▸ hg))
  calc ‖∑ d ∈ Sd, ∑ h ∈ Sh, charBlock F (E := E) d h‖
      ≤ ∑ d ∈ Sd, ‖∑ h ∈ Sh, charBlock F (E := E) d h‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Sd, ∑ h ∈ Sh, ‖charBlock F (E := E) d h‖ :=
        Finset.sum_le_sum fun d _ ↦ norm_sum_le _ _
    _ ≤ ∑ _ ∈ Sd, ∑ _ ∈ Sh, Real.sqrt (Nat.card E) := Finset.sum_le_sum fun d hd ↦
        Finset.sum_le_sum fun h hh ↦ by
          obtain ⟨hd_mem, hd1⟩ := hSd d hd; obtain ⟨hh_mem, hh1⟩ := hSh h hh
          obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp hd_mem).1
          obtain ⟨hh_m, hh_dvd⟩ := (mem_monicDivisors hg0).mp (Finset.mem_filter.mp hh_mem).1
          exact norm_charBlock_le (Finset.mem_filter.mp hd_mem).2 (hd_dvd.trans he) hd1 hh_m
            (Finset.mem_filter.mp hh_mem).2 (hh_dvd.trans hg) hh1
    _ = (Sd.card : ℝ) * (Sh.card : ℝ) * Real.sqrt (Nat.card E) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Lenstra--Schoof Gauss-Sum Lower Bound**: for a finite extension `E / F` of finite fields,
`e ∣ Nat.card E - 1`, and a positive-degree divisor `g ∣ X ^ Module.finrank F E - 1`, the number
of elements `α : E` that are simultaneously `e`-free and `g`-free satisfies the Gauss-sum
lower bound in terms of `W_e = (e.divisors.filter Squarefree).card` and
`W_g = (g.monicDivisors.filter Squarefree).card`. -/
theorem natCard_isMFree_and_isGFree_ge {F : Type*} {E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {e : ℕ} (he : e ∣ Nat.card E - 1)
    {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1) (hg1 : 0 < g.natDegree) :
    (Nat.card {α : E // IsMFree e α ∧ IsGFree F g α} : ℝ) ≥
      ((e.totient : ℝ) / (e : ℝ)) *
        ((eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree) *
        ((Nat.card E : ℝ) -
          (((e.divisors.filter Squarefree).card : ℝ) - 1) *
            (((@Finset.filter F[X] Squarefree (Classical.decPred _)
              g.monicDivisors).card : ℝ) - 1) *
            Real.sqrt (Nat.card E)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F; let _ : Fintype E := Fintype.ofFinite E
  let _ := Classical.decEq F
  have hg0 : g ≠ 0 := fun h0 ↦
    X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (zero_dvd_iff.mp (h0 ▸ hg))
  have he_pos : 0 < e :=
    Nat.pos_of_dvd_of_pos he (by rw [← Nat.card_units]; exact Nat.card_pos)
  let D_e := e.divisors.filter Squarefree
  let D_g := @Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors
  have h1_De : 1 ∈ D_e :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr he_pos.ne', squarefree_one⟩
  have h1_Dg : (1 : F[X]) ∈ D_g := Finset.mem_filter.mpr
    ⟨(mem_monicDivisors hg0).mpr ⟨monic_one, one_dvd g⟩, squarefree_one⟩
  have hnorm : ‖doubleErrorSum F (E := E) e g‖ ≤
      ((D_e.card : ℝ) - 1) * ((D_g.card : ℝ) - 1) * Real.sqrt (Nat.card E) := by
    have hle := norm_sum_charBlock_le (E := E) he hg (D_e.erase 1)
      (fun d hd ↦ ⟨Finset.mem_of_mem_erase hd, Finset.ne_of_mem_erase hd⟩) (D_g.erase 1)
      (fun h hh ↦ ⟨Finset.mem_of_mem_erase hh, Finset.ne_of_mem_erase hh⟩)
    rw [Finset.card_erase_of_mem h1_De, Finset.card_erase_of_mem h1_Dg,
      Nat.cast_sub (Finset.card_pos.mpr ⟨_, h1_De⟩),
      Nat.cast_sub (Finset.card_pos.mpr ⟨_, h1_Dg⟩), Nat.cast_one] at hle
    exact hle
  have hre_ge : -(((D_e.card : ℝ) - 1) * ((D_g.card : ℝ) - 1) * Real.sqrt (Nat.card E)) ≤
      (doubleErrorSum F (E := E) e g).re := by
    have ha := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1; linarith only [ha]
  have hcoeff_nn : 0 ≤ ((e.totient : ℝ) / (e : ℝ)) *
      ((eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree) := by positivity
  rw [ge_iff_le, natCard_isMFree_and_isGFree_eq_main_add_error he hg hg1]
  exact mul_le_mul_of_nonneg_left (by linarith only [hre_ge]) hcoeff_nn

/-- **Lenstra--Schoof Existence Criterion**: if `((W_e : ℝ) - 1) * ((W_g : ℝ) - 1) < √(Nat.card E)`,
then there exists an element `α : E` that is simultaneously `e`-free and `g`-free. -/
theorem exists_isMFree_and_isGFree_of_bound {F : Type*} {E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {e : ℕ} (he : e ∣ Nat.card E - 1)
    {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1) (hg1 : 0 < g.natDegree)
    (hbound : (((e.divisors.filter Squarefree).card : ℝ) - 1) *
        (((@Finset.filter F[X] Squarefree (Classical.decPred _)
          g.monicDivisors).card : ℝ) - 1) <
      Real.sqrt (Nat.card E)) :
    ∃ α : E, IsMFree e α ∧ IsGFree F g α := by
  have hg0 : g ≠ 0 := fun h0 ↦
    X_pow_sub_C_ne_zero Module.finrank_pos (1 : F) (zero_dvd_iff.mp (h0 ▸ hg))
  have he_pos : 0 < e :=
    Nat.pos_of_dvd_of_pos he (by rw [← Nat.card_units]; exact Nat.card_pos)
  have hc_pos : 0 < ((e.totient : ℝ) / (e : ℝ)) *
      ((eulerTotient g : ℝ) / (Nat.card F : ℝ) ^ g.natDegree) :=
    mul_pos (div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr he_pos)) (Nat.cast_pos.mpr he_pos))
      (div_pos (Nat.cast_pos.mpr (eulerTotient_pos hg0))
        (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _))
  have hE_pos : (0 : ℝ) < Nat.card E := Nat.cast_pos.mpr Nat.card_pos
  have hmul : _ < Real.sqrt (Nat.card E) * Real.sqrt (Nat.card E) :=
    mul_lt_mul_of_pos_right hbound (Real.sqrt_pos.mpr hE_pos)
  rw [Real.mul_self_sqrt hE_pos.le] at hmul
  have hcard_pos : 0 < (Nat.card {α : E // IsMFree e α ∧ IsGFree F g α} : ℝ) :=
    lt_of_lt_of_le (mul_pos hc_pos (sub_pos.mpr hmul))
      (natCard_isMFree_and_isGFree_ge he hg hg1)
  obtain ⟨⟨α, hα⟩⟩ := Nat.card_pos_iff.mp (Nat.cast_pos.mp hcard_pos)
  exact ⟨α, hα⟩

private lemma card_sieve_union_bound {E ι₁ ι₂ : Type*} [DecidableEq E]
    (U U_full : Finset E) (P : Finset ι₁) (U_p : ι₁ → Finset E)
    (G : Finset ι₂) (V_h : ι₂ → Finset E)
    (hsieve : ∀ α ∈ U, (∀ p ∈ P, α ∈ U_p p) → (∀ h ∈ G, α ∈ V_h h) → α ∈ U_full) :
    (U.card : ℝ) - ∑ p ∈ P, ((U \ U_p p).card : ℝ) - ∑ h ∈ G, ((U \ V_h h).card : ℝ) ≤
      (U_full.card : ℝ) := by
  have hsub : U \ U_full ⊆ (P.biUnion fun p ↦ U \ U_p p) ∪ (G.biUnion fun h ↦ U \ V_h h) := by
    intro α hα; rw [Finset.mem_sdiff] at hα; rw [Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_biUnion]
    by_contra hno; push Not at hno
    exact hα.2 (hsieve α hα.1
      (fun p hp ↦ by by_contra hm; exact hno.1 p hp (Finset.mem_sdiff.mpr ⟨hα.1, hm⟩))
      (fun h hh ↦ by by_contra hm; exact hno.2 h hh (Finset.mem_sdiff.mpr ⟨hα.1, hm⟩)))
  have hcard1 : (U.card : ℝ) ≤ (U_full.card : ℝ) + ((U \ U_full).card : ℝ) := by
    have h1 : U.card ≤ U_full.card + (U \ U_full).card :=
      (Finset.card_le_card fun α hα ↦ by
        by_cases hm : α ∈ U_full <;> simp [Finset.mem_union, hα, hm]).trans
        (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hcard2 : ((U \ U_full).card : ℝ) ≤
      ∑ p ∈ P, ((U \ U_p p).card : ℝ) + ∑ h ∈ G, ((U \ V_h h).card : ℝ) := by
    have h2 : (U \ U_full).card ≤ (∑ p ∈ P, (U \ U_p p).card) + ∑ h ∈ G, (U \ V_h h).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    exact_mod_cast h2
  linarith

private lemma sieve_inclusion {F E : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field E] [Finite E] [Algebra F E] {P : Finset ℕ} {G : Finset F[X]} {α : E}
    (he0 : IsMFree (∏ p ∈ (Nat.card E - 1).primeFactors \ P, p) α)
    (hp0 : ∀ p ∈ P, IsMFree (p * ∏ q ∈ (Nat.card E - 1).primeFactors \ P, q) α)
    (hg0 : IsGFree F (∏ h ∈ (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) \ G, h) α)
    (hh0 : ∀ h ∈ G, IsGFree F (h * ∏ q ∈ (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) \ G, q) α) :
    IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  set N := Nat.card E - 1
  set P_E : F[X] := X ^ Module.finrank F E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  have hP0 : P_E ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hm_full : IsMFree N α := by
    rw [isMFree_iff]; refine ⟨(isMFree_iff.mp he0).1, dvd_rfl, fun d hd β hβ ↦ ?_⟩
    by_contra hd1; obtain ⟨p, hp_pr, hp_d⟩ := Nat.exists_prime_and_dvd hd1
    have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_d.trans hd, hN_pos.ne'⟩
    have hm_p : IsMFree p α := by
      by_cases hpP : p ∈ P
      · exact isMFree_of_dvd (dvd_mul_right p _) (hp0 p hpP)
      · exact isMFree_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hp_mem, hpP⟩)) he0
    obtain ⟨k, rfl⟩ := hp_d
    exact hp_pr.ne_one ((isMFree_iff.mp hm_p).2.2 p dvd_rfl (β ^ k)
      (by rw [← pow_mul, mul_comm]; exact hβ))
  have hg_full : IsGFree F P_E α := by
    rw [isGFree_iff F]; refine ⟨dvd_rfl, fun h hm hd β hβ ↦ ?_⟩; by_contra hh1
    obtain ⟨q, hq_i, hq_d⟩ := WfDvdMonoid.exists_irreducible_factor
      (fun hu ↦ hh1 (hm.eq_one_of_isUnit hu)) hm.ne_zero
    let r := normalize q; have hr_m : r.Monic := monic_normalize hq_i.ne_zero
    have hr_i : Irreducible r := (normalize_associated q).symm.irreducible hq_i
    have hr_d : r ∣ h := (normalize_associated q).dvd.trans hq_d
    have hr_mem : r ∈ @Finset.filter F[X] Irreducible (Classical.decPred _) P_E.monicDivisors :=
      Finset.mem_filter.mpr ⟨(mem_monicDivisors hP0).mpr ⟨hr_m, hr_d.trans hd⟩, hr_i⟩
    have hg_r : IsGFree F r α := by
      by_cases hrG : r ∈ G
      · exact isGFree_of_dvd (dvd_mul_right r _) (hh0 r hrG)
      · exact isGFree_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hr_mem, hrG⟩)) hg0
    obtain ⟨s, hs⟩ := hr_d
    have hft : Fintype.ofFinite F = ‹Fintype F› := Subsingleton.elim _ _
    have hβ' : Polynomial.aeval (frobeniusLinearMap F E) r
        (Polynomial.aeval (frobeniusLinearMap F E) s β) = α := by
      rw [← mul_apply_eq_comp, ← map_mul, ← hs]; dsimp only at hβ; rwa [← hft]
    exact hr_i.ne_one (((isGFree_iff F).mp hg_r).2 r hr_m dvd_rfl _ hβ')
  exact ⟨hm_full, hg_full⟩

private lemma squarefree_divisors_split_prime {e₀ p : ℕ} (he₀ : 0 < e₀) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p e₀) :
    let D₀ := e₀.divisors.filter Squarefree
    let D₁ := (p * e₀).divisors.filter Squarefree
    D₁.erase 1 = (D₀.erase 1) ∪ (D₀.image (p * ·)) ∧
      Disjoint (D₀.erase 1) (D₀.image (p * ·)) ∧ Set.InjOn (p * ·) (D₀ : Set ℕ) := by
  classical
  intro D₀ D₁
  refine ⟨?_, ?_, fun d₁ _ d₂ _ h ↦ mul_left_cancel₀ hp.ne_zero h⟩
  · ext d; simp only [D₀, D₁, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd1, ⟨hd_dvd, _⟩, hd_sq⟩
      by_cases hpd : p ∣ d
      · obtain ⟨d', rfl⟩ := hpd
        right; refine ⟨d', ⟨⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hd_dvd, he₀.ne'⟩,
          hd_sq.squarefree_of_dvd (dvd_mul_left _ _)⟩, rfl⟩
      · left; exact ⟨hd1, ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd_dvd,
          he₀.ne'⟩, hd_sq⟩
    · rintro (⟨hd1, ⟨hd_dvd, _⟩, hd_sq⟩ | ⟨d', ⟨⟨hd'_dvd, _⟩, hd'_sq⟩, rfl⟩)
      · exact ⟨hd1, ⟨hd_dvd.trans (dvd_mul_left _ _), (mul_pos hp.pos he₀).ne'⟩, hd_sq⟩
      · refine ⟨fun h1 ↦ hp.ne_one (Nat.eq_one_of_mul_eq_one_right h1),
          ⟨mul_dvd_mul_left p hd'_dvd, (mul_pos hp.pos he₀).ne'⟩,
          (Nat.squarefree_mul (hcop.coprime_dvd_right hd'_dvd)).mpr ⟨hp.squarefree, hd'_sq⟩⟩
  · rw [Finset.disjoint_left]; intro d hd hd_img
    obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd_img
    have hd_dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).1).1
    have hp1 : p ∣ Nat.gcd p e₀ := Nat.dvd_gcd dvd_rfl ((dvd_mul_right p d').trans hd_dvd)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ hp1)

private lemma squarefree_monicDivisors_split_irred {F : Type*} [Field F] [DecidableEq F]
    {g₀ h₀ : F[X]} (hg₀ : g₀ ≠ 0) (hh₀_m : h₀.Monic) (hh₀_i : Irreducible h₀)
    (hcop : IsCoprime h₀ g₀) :
    let D₀ := @Finset.filter F[X] Squarefree (Classical.decPred _) g₀.monicDivisors
    let D₁ := @Finset.filter F[X] Squarefree (Classical.decPred _) (h₀ * g₀).monicDivisors
    D₁.erase 1 = (D₀.erase 1) ∪ (D₀.image (h₀ * ·)) ∧
      Disjoint (D₀.erase 1) (D₀.image (h₀ * ·)) ∧ Set.InjOn (h₀ * ·) (D₀ : Set F[X]) := by
  classical
  intro D₀ D₁
  refine ⟨?_, ?_, fun f₁ _ f₂ _ h ↦ mul_left_cancel₀ hh₀_m.ne_zero h⟩
  · ext h; simp only [D₀, D₁, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, mem_monicDivisors (mul_ne_zero hh₀_m.ne_zero hg₀), mem_monicDivisors hg₀]
    constructor
    · rintro ⟨hh1, ⟨hh_m, hh_dvd⟩, hh_sq⟩
      by_cases h0h : h₀ ∣ h
      · obtain ⟨h', rfl⟩ := h0h
        right; refine ⟨h', ⟨⟨hh₀_m.of_mul_monic_left hh_m,
          (mul_dvd_mul_iff_left hh₀_m.ne_zero).mp hh_dvd⟩,
          hh_sq.squarefree_of_dvd (dvd_mul_left _ _)⟩, rfl⟩
      · left; exact ⟨hh1, ⟨hh_m,
        ((hh₀_i.isCoprime_or_dvd h).resolve_right h0h).symm.dvd_of_dvd_mul_left hh_dvd⟩, hh_sq⟩
    · rintro (⟨hh1, ⟨hh_m, hh_dvd⟩, hh_sq⟩ | ⟨h', ⟨⟨hh'_m, hh'_dvd⟩, hh'_sq⟩, rfl⟩)
      · exact ⟨hh1, ⟨hh_m, hh_dvd.trans (dvd_mul_left _ _)⟩, hh_sq⟩
      · exact ⟨fun h1 ↦ hh₀_i.not_isUnit (isUnit_of_dvd_one (h1 ▸ dvd_mul_right h₀ h')),
          ⟨hh₀_m.mul hh'_m, mul_dvd_mul_left h₀ hh'_dvd⟩,
          squarefree_mul_iff.mpr ⟨(hcop.of_isCoprime_of_dvd_right hh'_dvd).isRelPrime,
            hh₀_i.squarefree, hh'_sq⟩⟩
  · rw [Finset.disjoint_left]; intro h hh hh_img
    obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hh_img
    have hh_dvd := ((mem_monicDivisors hg₀).mp (Finset.mem_filter.mp
      (Finset.mem_of_mem_erase hh)).1).2
    exact hh₀_i.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl ((dvd_mul_right h₀ h').trans hh_dvd))

private lemma prod_irred_dvd {F : Type*} [Field F] {P_E : F[X]} {T : Finset F[X]}
    (hT : ∀ q ∈ T, q.Monic ∧ Irreducible q ∧ q ∣ P_E) : ∏ q ∈ T, q ∣ P_E := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp]
    have hp_s := hT p (Finset.mem_insert_self p T)
    have hT_s : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦
      ⟨(hT q (Finset.mem_insert_of_mem hq)).1, (hT q (Finset.mem_insert_of_mem hq)).2.1⟩
    exact (monic_irreducible_coprime_prod hT_s ⟨hp_s.1, hp_s.2.1⟩ hp).mul_dvd hp_s.2.2
      (ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))

private lemma sieve_prime_part {E : Type*} [Field E] [Finite E] {P : Finset ℕ}
    (hP : P ⊆ (Nat.card E - 1).primeFactors) (e₀ : ℕ)
    (he₀_def : e₀ = ∏ p ∈ (Nat.card E - 1).primeFactors \ P, p) :
    let N := Nat.card E - 1
    let S₀ := N.primeFactors \ P
    e₀ ∣ N ∧ 0 < e₀ ∧ ((e₀.divisors.filter Squarefree).card : ℝ) = (2 : ℝ) ^ S₀.card ∧
      ∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p e₀ ∧ p * e₀ ∣ N ∧
        ((p * e₀).totient : ℝ) / ((p * e₀ : ℕ) : ℝ) =
          (1 - (p : ℝ)⁻¹) * ((e₀.totient : ℝ) / (e₀ : ℝ)) ∧
        0 ≤ 1 - (p : ℝ)⁻¹ := by
  classical
  subst he₀_def; intro N S₀
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  have hS₀_pr : ∀ p ∈ S₀, Nat.Prime p := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
  have he₀_dvd : (∏ p ∈ S₀, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans N.prod_primeFactors_dvd
  have he₀_pos : 0 < ∏ p ∈ S₀, p := Nat.pos_of_dvd_of_pos he₀_dvd hN_pos
  have he₀_pf : (∏ p ∈ S₀, p).primeFactors = S₀ := by
    ext p; rw [Nat.mem_primeFactors]
    refine ⟨fun ⟨hp_pr, hp_d, _⟩ ↦ ?_,
      fun hp ↦ ⟨hS₀_pr p hp, Finset.dvd_prod_of_mem _ hp, he₀_pos.ne'⟩⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_pr hp_d
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hS₀_pr q hq)).mp hpq]
  have hDe₀_card : (((∏ p ∈ S₀, p).divisors.filter Squarefree).card : ℝ) = (2 : ℝ) ^ S₀.card := by
    have himg := image_prod_primeFactors_powerset he₀_pos; rw [he₀_pf] at himg
    have hcard : ((∏ p ∈ S₀, p).divisors.filter Squarefree).card = S₀.powerset.card := by
      rw [← himg]; exact Finset.card_image_of_injOn (prod_primes_injOn hS₀_pr)
    rw [hcard, Finset.card_powerset]; push_cast; rfl
  refine ⟨he₀_dvd, he₀_pos, hDe₀_card, fun p hpP ↦ ?_⟩
  have hp_mem := Nat.mem_primeFactors.mp (hP hpP)
  have hp_pr := hp_mem.1
  have hp_ns : p ∉ S₀ := fun hs ↦ (Finset.mem_sdiff.mp hs).2 hpP
  have hcop : Nat.Coprime p (∏ p ∈ S₀, p) := Nat.Coprime.prod_right fun q hq ↦
    (Nat.coprime_primes hp_pr (hS₀_pr q hq)).mpr fun heq ↦ hp_ns (heq ▸ hq)
  have hratio : ((p * ∏ p ∈ S₀, p).totient : ℝ) / ((p * ∏ p ∈ S₀, p : ℕ) : ℝ) =
      (1 - (p : ℝ)⁻¹) * (((∏ p ∈ S₀, p).totient : ℝ) / ((∏ p ∈ S₀, p : ℕ) : ℝ)) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_pr]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    have he0 : ((∏ p ∈ S₀, p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he₀_pos.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one]
    field_simp [hp0, he0]
  exact ⟨hp_pr, hcop, Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hp_mem.2.1 he₀_dvd, hratio,
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp_pr.one_lt.le))⟩

private lemma sieve_irred_part {F E : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field E] [Finite E] [Algebra F E] {G : Finset F[X]}
    (hG : G ⊆ @Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors)
    (g₀ : F[X])
    (hg₀_def : g₀ = ∏ q ∈ (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) \ G, q) :
    let P_E : F[X] := X ^ Module.finrank F E - 1
    let I₀ := (@Finset.filter F[X] Irreducible (Classical.decPred _) P_E.monicDivisors) \ G
    g₀.Monic ∧ Squarefree g₀ ∧ g₀ ∣ P_E ∧
      ((@Finset.filter F[X] Squarefree (Classical.decPred _) g₀.monicDivisors).card : ℝ) =
        (2 : ℝ) ^ I₀.card ∧ (I₀.Nonempty → 0 < g₀.natDegree) ∧
      ∀ h₀ ∈ G, h₀.Monic ∧ Irreducible h₀ ∧ h₀ ∣ P_E ∧ IsCoprime h₀ g₀ ∧ h₀ * g₀ ∣ P_E ∧
        (eulerTotient (h₀ * g₀) : ℝ) / (Nat.card F : ℝ) ^ (h₀ * g₀).natDegree =
          (1 - ((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹) *
            ((eulerTotient g₀ : ℝ) / (Nat.card F : ℝ) ^ g₀.natDegree) ∧
        0 ≤ 1 - ((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  subst hg₀_def; intro P_E I₀
  have hP0 : P_E ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hI₀_spec : ∀ q ∈ I₀, q.Monic ∧ Irreducible q := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp (Finset.sdiff_subset hq)
    exact ⟨((mem_monicDivisors hP0).mp hq'.1).1, hq'.2⟩
  obtain ⟨hg₀_m, hg₀_sq, hg₀_filt⟩ := prod_monic_irreducibles_spec hI₀_spec
  have hg₀_dvd : (∏ q ∈ I₀, q) ∣ P_E := prod_irred_dvd fun q hq ↦ by
    have hq' := Finset.mem_filter.mp (Finset.sdiff_subset hq)
    exact ⟨((mem_monicDivisors hP0).mp hq'.1).1, hq'.2, ((mem_monicDivisors hP0).mp hq'.1).2⟩
  have hDg₀_card : ((@Finset.filter F[X] Squarefree (Classical.decPred _)
      (∏ q ∈ I₀, q).monicDivisors).card : ℝ) = (2 : ℝ) ^ I₀.card := by
    have himg := image_prod_monic_irreducibles_powerset hg₀_m.ne_zero
    have hcard : (@Finset.filter F[X] Squarefree (Classical.decPred _)
        (∏ q ∈ I₀, q).monicDivisors).card = I₀.powerset.card := by
      rw [← himg, hg₀_filt]
      exact Finset.card_image_of_injOn (prod_monic_irreducibles_injOn hI₀_spec)
    rw [hcard, Finset.card_powerset]; push_cast; rfl
  refine ⟨hg₀_m, hg₀_sq, hg₀_dvd, hDg₀_card, ?_, fun h₀ hh₀G ↦ ?_⟩
  · rintro ⟨q₀, hq₀⟩
    exact lt_of_lt_of_le (natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_irreducible (hI₀_spec q₀ hq₀).2))
      (natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ hq₀) hg₀_m.ne_zero)
  · have hh₀_f := Finset.mem_filter.mp (hG hh₀G)
    have hh₀_m : h₀.Monic := ((mem_monicDivisors hP0).mp hh₀_f.1).1
    have hh₀_dvd : h₀ ∣ P_E := ((mem_monicDivisors hP0).mp hh₀_f.1).2
    have hh₀_i : Irreducible h₀ := hh₀_f.2
    have hcop : IsCoprime h₀ (∏ q ∈ I₀, q) := monic_irreducible_coprime_prod hI₀_spec
      ⟨hh₀_m, hh₀_i⟩ fun hi ↦ (Finset.mem_sdiff.mp hi).2 hh₀G
    have hratio : (eulerTotient (h₀ * ∏ q ∈ I₀, q) : ℝ) /
          (Nat.card F : ℝ) ^ (h₀ * ∏ q ∈ I₀, q).natDegree =
        (1 - ((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹) *
          ((eulerTotient (∏ q ∈ I₀, q) : ℝ) / (Nat.card F : ℝ) ^ (∏ q ∈ I₀, q).natDegree) := by
      rw [eulerTotient_mul_of_isCoprime hcop, natDegree_mul hh₀_m.ne_zero hg₀_m.ne_zero, pow_add]
      have hh₀_eul : eulerTotient h₀ = Nat.card F ^ h₀.natDegree - 1 := by
        simpa using eulerTotient_irreducible_pow hh₀_i le_rfl
      rw [Nat.cast_mul, hh₀_eul, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_one]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := F)).ne']
    exact ⟨hh₀_m, hh₀_i, hh₀_dvd, hcop, hcop.mul_dvd hh₀_dvd hg₀_dvd, hratio,
      sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := F)))))⟩

/-- **Cohen--Huczynska Prime-Sieve Existence Criterion (Nonempty Complementary Irreducibles)**:
for a finite extension `E / F` of finite fields, subsets `P` of prime factors of `|E| - 1` and
`G` of monic irreducible divisors of `X^[E:F] - 1`, if `I₀ = I \ G` is nonempty, `0 < δ`, and
`δ (A - 1)(B - 1) + S_P A (B - 1) + S_G (A - 1) B < δ √|E|`, then `E` has a primitive normal
element over `F` (`IsMFree (|E| - 1) α` and `IsGFree F (X^[E:F] - 1) α`). -/
theorem exists_isMFree_and_isGFree_of_sieve {F : Type*} {E : Type*} [Field F] [Finite F]
    [DecidableEq F] [Field E] [Finite E] [Algebra F E]
    {P : Finset ℕ} (hP : P ⊆ (Nat.card E - 1).primeFactors)
    {G : Finset F[X]}
    (hG : G ⊆ @Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) :
    let S₀ := (Nat.card E - 1).primeFactors \ P
    let I₀ := (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) \ G
    let A : ℝ := (2 : ℝ) ^ S₀.card
    let B : ℝ := (2 : ℝ) ^ I₀.card
    let δ : ℝ := 1 - (∑ p ∈ P, (p : ℝ)⁻¹) -
      (∑ h ∈ G, ((Nat.card F : ℝ) ^ h.natDegree)⁻¹)
    let S_P : ℝ := ∑ p ∈ P, (1 - (p : ℝ)⁻¹)
    let S_G : ℝ := ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹)
    I₀.Nonempty → 0 < δ →
      δ * (A - 1) * (B - 1) + S_P * A * (B - 1) + S_G * (A - 1) * B <
        δ * Real.sqrt (Nat.card E) →
      ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  classical
  intro S₀ I₀ A B δ S_P S_G hI₀ hδ hsieve
  let _ : Fintype F := Fintype.ofFinite F; let _ : Fintype E := Fintype.ofFinite E
  let _ := Classical.decEq E
  set N := Nat.card E - 1
  set P_E : F[X] := X ^ Module.finrank F E - 1
  let e₀ := ∏ p ∈ S₀, p
  let g₀ := ∏ q ∈ I₀, q
  obtain ⟨he₀_dvd, he₀_pos, hDe₀_card, hP_spec⟩ := sieve_prime_part hP e₀ rfl
  obtain ⟨hg₀_m, _, hg₀_dvd, hDg₀_card, hg₀_deg_fn, hG_spec⟩ := sieve_irred_part hG g₀ rfl
  have hg₀_deg : 0 < g₀.natDegree := hg₀_deg_fn hI₀
  let D_e₀ := e₀.divisors.filter Squarefree
  let D_g₀ := @Finset.filter F[X] Squarefree (Classical.decPred _) g₀.monicDivisors
  have h1_De₀ : 1 ∈ D_e₀ :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr he₀_pos.ne', squarefree_one⟩
  have h1_Dg₀ : (1 : F[X]) ∈ D_g₀ := Finset.mem_filter.mpr
    ⟨(mem_monicDivisors hg₀_m.ne_zero).mpr ⟨monic_one, one_dvd g₀⟩, squarefree_one⟩
  let θ_e : ℝ := (e₀.totient : ℝ) / (e₀ : ℝ)
  let θ_g : ℝ := (eulerTotient g₀ : ℝ) / (Nat.card F : ℝ) ^ g₀.natDegree
  have hθ_pos : 0 < θ_e * θ_g := mul_pos
    (div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr he₀_pos)) (Nat.cast_pos.mpr he₀_pos))
    (div_pos (Nat.cast_pos.mpr (eulerTotient_pos hg₀_m.ne_zero))
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _))
  let U := Finset.univ.filter fun α : E ↦ IsMFree e₀ α ∧ IsGFree F g₀ α
  let U_full := Finset.univ.filter fun α : E ↦ IsMFree N α ∧ IsGFree F P_E α
  let U_p : ℕ → Finset E :=
    fun p ↦ Finset.univ.filter fun α : E ↦ IsMFree (p * e₀) α ∧ IsGFree F g₀ α
  let V_h : F[X] → Finset E :=
    fun h ↦ Finset.univ.filter fun α : E ↦ IsMFree e₀ α ∧ IsGFree F (h * g₀) α
  have hU_eq : (U.card : ℝ) =
      θ_e * θ_g * ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e₀ g₀).re) := by
    rw [show U.card = Nat.card {α : E // IsMFree e₀ α ∧ IsGFree F g₀ α} by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]]
    exact natCard_isMFree_and_isGFree_eq_main_add_error he₀_dvd hg₀_dvd hg₀_deg
  let Ep : ℕ → ℝ := fun p ↦
    (∑ d ∈ D_e₀.image (p * ·), ∑ h ∈ D_g₀.erase 1, charBlock F (E := E) d h).re
  have hUp_diff : ∀ p ∈ P, ((U \ U_p p).card : ℝ) = θ_e * θ_g *
      ((p : ℝ)⁻¹ * ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e₀ g₀).re) -
        (1 - (p : ℝ)⁻¹) * Ep p) ∧
      |Ep p| ≤ A * (B - 1) * Real.sqrt (Nat.card E) ∧ 0 ≤ 1 - (p : ℝ)⁻¹ := fun p hpP ↦ by
    obtain ⟨hp_pr, hcop, hpe_dvd, hratio, hp1⟩ := hP_spec p hpP
    have hsub : U_p p ⊆ U := fun α hα ↦ by
      rw [Finset.mem_filter] at hα ⊢
      exact ⟨Finset.mem_univ _, isMFree_of_dvd (dvd_mul_left e₀ p) hα.2.1, hα.2.2⟩
    have hUp_card : ((U_p p).card : ℝ) = ((1 - (p : ℝ)⁻¹) * θ_e) * θ_g *
        ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) (p * e₀) g₀).re) := by
      rw [show (U_p p).card = Nat.card {α : E // IsMFree (p * e₀) α ∧ IsGFree F g₀ α} by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        natCard_isMFree_and_isGFree_eq_main_add_error hpe_dvd hg₀_dvd hg₀_deg]
      exact congrArg (· * θ_g * _) hratio
    obtain ⟨hsp_eq, hsp_disj, hsp_inj⟩ := squarefree_divisors_split_prime he₀_pos hp_pr hcop
    have herr_split : doubleErrorSum F (E := E) (p * e₀) g₀ =
        doubleErrorSum F (E := E) e₀ g₀ +
          ∑ d ∈ D_e₀.image (p * ·), ∑ h ∈ D_g₀.erase 1, charBlock F (E := E) d h := by
      unfold doubleErrorSum; dsimp only [D_e₀, D_g₀]
      rw [hsp_eq, Finset.sum_union hsp_disj]
    have hEp_le : |Ep p| ≤ A * (B - 1) * Real.sqrt (Nat.card E) := by
      have hle := norm_sum_charBlock_le (E := E) hpe_dvd hg₀_dvd (D_e₀.image (p * ·))
        (fun d hd ↦ by
          have hd' : d ∈ (D_e₀.erase 1) ∪ (D_e₀.image (p * ·)) := Finset.mem_union_right _ hd
          rw [← hsp_eq] at hd'; exact ⟨Finset.mem_of_mem_erase hd', Finset.ne_of_mem_erase hd'⟩)
        (D_g₀.erase 1) (fun h hh ↦ ⟨Finset.mem_of_mem_erase hh, Finset.ne_of_mem_erase hh⟩)
      rw [Finset.card_image_of_injOn hsp_inj, hDe₀_card, Finset.card_erase_of_mem h1_Dg₀,
        Nat.cast_sub (Finset.card_pos.mpr ⟨_, h1_Dg₀⟩), Nat.cast_one, hDg₀_card] at hle
      exact (Complex.abs_re_le_norm _).trans hle
    refine ⟨?_, hEp_le, hp1⟩
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      hU_eq, hUp_card, herr_split, Complex.add_re]; dsimp only [Ep]; ring
  let Eh : F[X] → ℝ := fun h₀ ↦
    (∑ d ∈ D_e₀.erase 1, ∑ h ∈ D_g₀.image (h₀ * ·), charBlock F (E := E) d h).re
  have hVh_diff : ∀ h₀ ∈ G, ((U \ V_h h₀).card : ℝ) = θ_e * θ_g *
      (((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹ *
          ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e₀ g₀).re) -
        (1 - ((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹) * Eh h₀) ∧
      |Eh h₀| ≤ (A - 1) * B * Real.sqrt (Nat.card E) ∧
        0 ≤ 1 - ((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹ := fun h₀ hh₀G ↦ by
    obtain ⟨hh₀_m, hh₀_i, _, hcop, hhg_dvd, hratio, hq1⟩ := hG_spec h₀ hh₀G
    have hhg_deg : 0 < (h₀ * g₀).natDegree := by
      rw [natDegree_mul hh₀_m.ne_zero hg₀_m.ne_zero]; exact Nat.add_pos_right _ hg₀_deg
    have hsub : V_h h₀ ⊆ U := fun α hα ↦ by
      rw [Finset.mem_filter] at hα ⊢
      exact ⟨Finset.mem_univ _, hα.2.1, isGFree_of_dvd (dvd_mul_left g₀ h₀) hα.2.2⟩
    have hVh_card : ((V_h h₀).card : ℝ) = θ_e * ((1 - ((Nat.card F : ℝ) ^ h₀.natDegree)⁻¹) * θ_g) *
        ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e₀ (h₀ * g₀)).re) := by
      rw [show (V_h h₀).card = Nat.card {α : E // IsMFree e₀ α ∧ IsGFree F (h₀ * g₀) α} by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        natCard_isMFree_and_isGFree_eq_main_add_error he₀_dvd hhg_dvd hhg_deg]
      exact congrArg (fun x ↦ θ_e * x * _) hratio
    obtain ⟨hsp_eq, hsp_disj, hsp_inj⟩ :=
      squarefree_monicDivisors_split_irred hg₀_m.ne_zero hh₀_m hh₀_i hcop
    have herr_split : doubleErrorSum F (E := E) e₀ (h₀ * g₀) =
        doubleErrorSum F (E := E) e₀ g₀ +
          ∑ d ∈ D_e₀.erase 1, ∑ h ∈ D_g₀.image (h₀ * ·), charBlock F (E := E) d h := by
      unfold doubleErrorSum; dsimp only [D_e₀, D_g₀]
      have hswap : ∀ d ∈ D_e₀.erase 1,
          ∑ h ∈ (@Finset.filter F[X] Squarefree (Classical.decPred _)
            (h₀ * g₀).monicDivisors).erase 1, charBlock F (E := E) d h =
          (∑ h ∈ D_g₀.erase 1, charBlock F (E := E) d h) +
            ∑ h ∈ D_g₀.image (h₀ * ·), charBlock F (E := E) d h := fun d _ ↦ by
        rw [hsp_eq, Finset.sum_union hsp_disj]
      rw [Finset.sum_congr rfl hswap, Finset.sum_add_distrib]
    have hEh_le : |Eh h₀| ≤ (A - 1) * B * Real.sqrt (Nat.card E) := by
      have hle := norm_sum_charBlock_le (E := E) he₀_dvd hhg_dvd (D_e₀.erase 1)
        (fun d hd ↦ ⟨Finset.mem_of_mem_erase hd, Finset.ne_of_mem_erase hd⟩)
        (D_g₀.image (h₀ * ·)) (fun h hh ↦ by
          have hh' : h ∈ (D_g₀.erase 1) ∪ (D_g₀.image (h₀ * ·)) := Finset.mem_union_right _ hh
          rw [← hsp_eq] at hh'; exact ⟨Finset.mem_of_mem_erase hh', Finset.ne_of_mem_erase hh'⟩)
      rw [Finset.card_erase_of_mem h1_De₀, Nat.cast_sub (Finset.card_pos.mpr ⟨_, h1_De₀⟩),
        Nat.cast_one, hDe₀_card, Finset.card_image_of_injOn hsp_inj, hDg₀_card] at hle
      exact (Complex.abs_re_le_norm _).trans hle
    refine ⟨?_, hEh_le, hq1⟩
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      hU_eq, hVh_card, herr_split, Complex.add_re]; dsimp only [Eh]; ring
  have hbound_Ufull : (U.card : ℝ) - ∑ p ∈ P, ((U \ U_p p).card : ℝ) -
      ∑ h ∈ G, ((U \ V_h h).card : ℝ) ≤ (U_full.card : ℝ) := by
    refine card_sieve_union_bound U U_full P U_p G V_h fun α hα hpP hhG ↦ ?_
    rw [Finset.mem_filter] at hα ⊢
    exact ⟨Finset.mem_univ _, sieve_inclusion hα.2.1
      (fun p hp ↦ (Finset.mem_filter.mp (hpP p hp)).2.1) hα.2.2
      (fun h hh ↦ (Finset.mem_filter.mp (hhG h hh)).2.2)⟩
  have hsumP_eq : ∑ p ∈ P, ((U \ U_p p).card : ℝ) = θ_e * θ_g *
      ((∑ p ∈ P, (p : ℝ)⁻¹) * ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e₀ g₀).re) -
        ∑ p ∈ P, (1 - (p : ℝ)⁻¹) * Ep p) := by
    rw [Finset.sum_congr rfl fun p hp ↦ (hUp_diff p hp).1, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  have hsumG_eq : ∑ h ∈ G, ((U \ V_h h).card : ℝ) = θ_e * θ_g *
      ((∑ h ∈ G, ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) *
          ((Nat.card E : ℝ) + (doubleErrorSum F (E := E) e₀ g₀).re) -
        ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * Eh h) := by
    rw [Finset.sum_congr rfl fun h hh ↦ (hVh_diff h hh).1, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  have hE0_le : |(doubleErrorSum F (E := E) e₀ g₀).re| ≤
      (A - 1) * (B - 1) * Real.sqrt (Nat.card E) := by
    have hle := norm_sum_charBlock_le (E := E) he₀_dvd hg₀_dvd (D_e₀.erase 1)
      (fun d hd ↦ ⟨Finset.mem_of_mem_erase hd, Finset.ne_of_mem_erase hd⟩) (D_g₀.erase 1)
      (fun h hh ↦ ⟨Finset.mem_of_mem_erase hh, Finset.ne_of_mem_erase hh⟩)
    rw [Finset.card_erase_of_mem h1_De₀, Finset.card_erase_of_mem h1_Dg₀,
      Nat.cast_sub (Finset.card_pos.mpr ⟨_, h1_De₀⟩),
      Nat.cast_sub (Finset.card_pos.mpr ⟨_, h1_Dg₀⟩), Nat.cast_one, hDe₀_card, hDg₀_card] at hle
    exact (Complex.abs_re_le_norm _).trans hle
  have herr_tot :
      -(δ * (A - 1) * (B - 1) + S_P * A * (B - 1) + S_G * (A - 1) * B) * Real.sqrt (Nat.card E) ≤
      δ * (doubleErrorSum F (E := E) e₀ g₀).re +
        ∑ p ∈ P, (1 - (p : ℝ)⁻¹) * Ep p +
        ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * Eh h := by
    have h1 : -(δ * ((A - 1) * (B - 1) * Real.sqrt (Nat.card E))) ≤
        δ * (doubleErrorSum F (E := E) e₀ g₀).re := by nlinarith [(abs_le.mp hE0_le).1]
    have h2 : -(S_P * (A * (B - 1) * Real.sqrt (Nat.card E))) ≤
        ∑ p ∈ P, (1 - (p : ℝ)⁻¹) * Ep p := by
      have hs : ∑ p ∈ P, -(1 - (p : ℝ)⁻¹) * (A * (B - 1) * Real.sqrt (Nat.card E)) ≤
          ∑ p ∈ P, (1 - (p : ℝ)⁻¹) * Ep p := Finset.sum_le_sum fun p hp ↦ by
        obtain ⟨_, hEp, hp1⟩ := hUp_diff p hp; nlinarith [(abs_le.mp hEp).1]
      rwa [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul] at hs
    have h3 : -(S_G * ((A - 1) * B * Real.sqrt (Nat.card E))) ≤
        ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * Eh h := by
      have hs : ∑ h ∈ G, -(1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) *
            ((A - 1) * B * Real.sqrt (Nat.card E)) ≤
          ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * Eh h :=
            Finset.sum_le_sum fun h hh ↦ by
        obtain ⟨_, hEh, hq1⟩ := hVh_diff h hh; nlinarith [(abs_le.mp hEh).1]
      rwa [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul] at hs
    linarith only [h1, h2, h3]
  have hE_pos : (0 : ℝ) < Nat.card E := Nat.cast_pos.mpr Nat.card_pos
  have hlt_E : (δ * (A - 1) * (B - 1) + S_P * A * (B - 1) + S_G * (A - 1) * B) *
      Real.sqrt (Nat.card E) < δ * (Nat.card E : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hsieve (Real.sqrt_pos.mpr hE_pos)
    rwa [mul_assoc δ (Real.sqrt (Nat.card E)) (Real.sqrt (Nat.card E)),
      Real.mul_self_sqrt hE_pos.le] at hm
  have hmain_eq : (U.card : ℝ) - ∑ p ∈ P, ((U \ U_p p).card : ℝ) -
      ∑ h ∈ G, ((U \ V_h h).card : ℝ) = θ_e * θ_g * (δ * (Nat.card E : ℝ) +
        (δ * (doubleErrorSum F (E := E) e₀ g₀).re +
          ∑ p ∈ P, (1 - (p : ℝ)⁻¹) * Ep p +
          ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * Eh h)) := by
    rw [hU_eq, hsumP_eq, hsumG_eq]; dsimp only [δ]; ring
  have hpos : (0 : ℝ) < (U_full.card : ℝ) := by
    have hinner : 0 < δ * (Nat.card E : ℝ) +
        (δ * (doubleErrorSum F (E := E) e₀ g₀).re +
          ∑ p ∈ P, (1 - (p : ℝ)⁻¹) * Ep p +
          ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * Eh h) :=
      by linarith only [herr_tot, hlt_E]
    have hprod_pos := mul_pos hθ_pos hinner
    linarith only [hbound_Ufull, hmain_eq, hprod_pos]
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨α, (Finset.mem_filter.mp hα).2⟩

/-- **Cohen--Huczynska Prime-Sieve Existence Criterion (Empty Complementary Irreducibles)**:
when `I₀ = I \ G = ∅`, `0 < δ`, and `S_G (A - 1) √|E| < δ (|E| - 1)`, then `E` has a primitive
normal element over `F`. -/
theorem exists_isMFree_and_isGFree_of_sieve_empty {F : Type*} {E : Type*} [Field F] [Finite F]
    [DecidableEq F] [Field E] [Finite E] [Algebra F E]
    {P : Finset ℕ} (hP : P ⊆ (Nat.card E - 1).primeFactors)
    {G : Finset F[X]}
    (hG : G ⊆ @Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) :
    let S₀ := (Nat.card E - 1).primeFactors \ P
    let I₀ := (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors) \ G
    let A : ℝ := (2 : ℝ) ^ S₀.card
    let δ : ℝ := 1 - (∑ p ∈ P, (p : ℝ)⁻¹) -
      (∑ h ∈ G, ((Nat.card F : ℝ) ^ h.natDegree)⁻¹)
    let S_G : ℝ := ∑ h ∈ G, (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹)
    I₀ = ∅ → 0 < δ →
      S_G * (A - 1) * Real.sqrt (Nat.card E) < δ * ((Nat.card E : ℝ) - 1) →
      ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  classical
  intro S₀ I₀ A δ S_G hI₀ _hδ hsieve
  let _ : Fintype F := Fintype.ofFinite F; let _ : Fintype E := Fintype.ofFinite E
  let _ := Classical.decEq E
  set N := Nat.card E - 1
  set P_E : F[X] := X ^ Module.finrank F E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  let e₀ := ∏ p ∈ S₀, p
  let g₀ := ∏ q ∈ I₀, q
  obtain ⟨he₀_dvd, he₀_pos, hDe₀_card, hP_spec⟩ := sieve_prime_part hP e₀ rfl
  obtain ⟨_, _, _, _, _, hG_spec⟩ := sieve_irred_part hG g₀ rfl
  let θ_e : ℝ := (e₀.totient : ℝ) / (e₀ : ℝ)
  have hθ_pos : 0 < θ_e :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr he₀_pos)) (Nat.cast_pos.mpr he₀_pos)
  let U := Finset.univ.filter fun α : E ↦ IsMFree e₀ α
  let U_full := Finset.univ.filter fun α : E ↦ IsMFree N α ∧ IsGFree F P_E α
  let U_p : ℕ → Finset E := fun p ↦ Finset.univ.filter fun α : E ↦ IsMFree (p * e₀) α
  let V_h : F[X] → Finset E := fun h ↦ Finset.univ.filter fun α : E ↦ IsMFree e₀ α ∧ IsGFree F h α
  have hmfree_card : ∀ {m : ℕ}, m ∣ N →
      ((Finset.univ.filter fun α : E ↦ IsMFree m α).card : ℝ) =
        ((m.totient : ℝ) / (m : ℝ)) * ((Nat.card E : ℝ) - 1) := fun {m} hm ↦ by
    rw [show (Finset.univ.filter fun α : E ↦ IsMFree m α).card =
        Nat.card {α : E // IsMFree m α} by rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
      natCard_isMFree hm]
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN_pos
    rw [Nat.cast_div (dvd_mul_of_dvd_right hm _) (Nat.cast_ne_zero.mpr hm_pos.ne'), Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_one]; ring
  have hU_eq : (U.card : ℝ) = θ_e * ((Nat.card E : ℝ) - 1) := hmfree_card he₀_dvd
  have hUp_diff : ∀ p ∈ P, ((U \ U_p p).card : ℝ) = (p : ℝ)⁻¹ * θ_e * ((Nat.card E : ℝ) - 1) := by
    intro p hpP; obtain ⟨_, _, hpe_dvd, hratio, _⟩ := hP_spec p hpP
    have hsub : U_p p ⊆ U := fun α hα ↦ by
      rw [Finset.mem_filter] at hα ⊢; exact ⟨Finset.mem_univ _,
        isMFree_of_dvd (dvd_mul_left e₀ p) hα.2⟩
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hU_eq,
      hmfree_card hpe_dvd, hratio]; ring
  have hVh_diff : ∀ h ∈ G, ((U \ V_h h).card : ℝ) ≤ θ_e *
      (((Nat.card F : ℝ) ^ h.natDegree)⁻¹ * ((Nat.card E : ℝ) - 1) +
        (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * (A - 1) * Real.sqrt (Nat.card E)) := by
    intro h hhG; obtain ⟨hh_m, hh_i, hh_dvd, _, _, _, hq1⟩ := hG_spec h hhG
    have hh_deg : 0 < h.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hh_i)
    have hflt_eq : @Finset.filter F[X] Irreducible (Classical.decPred _) h.monicDivisors = {h} := by
      ext q; simp only [Finset.mem_filter, mem_monicDivisors hh_m.ne_zero, Finset.mem_singleton]
      exact ⟨fun ⟨⟨qm, qd⟩, qi⟩ ↦ eq_of_monic_of_associated qm hh_m (qi.associated_of_dvd hh_i qd),
        by rintro rfl; exact ⟨⟨hh_m, dvd_rfl⟩, hh_i⟩⟩
    have hWg : ((@Finset.filter F[X] Squarefree (Classical.decPred _)
        h.monicDivisors).card : ℝ) = 2 := by
      have himg := image_prod_monic_irreducibles_powerset hh_m.ne_zero; rw [hflt_eq] at himg
      have hcard : (@Finset.filter F[X] Squarefree (Classical.decPred _) h.monicDivisors).card =
          ({h} : Finset F[X]).powerset.card := by
        rw [← himg]; exact Finset.card_image_of_injOn (prod_monic_irreducibles_injOn fun q hq ↦ by
          rw [Finset.mem_singleton] at hq; exact hq ▸ ⟨hh_m, hh_i⟩)
      rw [hcard, Finset.card_powerset, Finset.card_singleton]; norm_num
    have hsub : V_h h ⊆ U := fun α hα ↦ by
      rw [Finset.mem_filter] at hα ⊢; exact ⟨Finset.mem_univ _, hα.2.1⟩
    have hge := natCard_isMFree_and_isGFree_ge he₀_dvd hh_dvd hh_deg
    have hc : (V_h h).card = Nat.card {α : E // IsMFree e₀ α ∧ IsGFree F h α} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hratio : (eulerTotient h : ℝ) / (Nat.card F : ℝ) ^ h.natDegree =
        1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹ := by
      have hh_eul : eulerTotient h = Nat.card F ^ h.natDegree - 1 := by
        simpa using eulerTotient_irreducible_pow hh_i le_rfl
      rw [hh_eul, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_one]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := F)).ne']
    rw [← hc, hDe₀_card, hWg, hratio] at hge
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hU_eq]
    have h1m : (1 - ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * θ_e ≥ 0 := mul_nonneg hq1 hθ_pos.le
    nlinarith only [hge, h1m]
  have hbound_Ufull : (U.card : ℝ) - ∑ p ∈ P, ((U \ U_p p).card : ℝ) -
      ∑ h ∈ G, ((U \ V_h h).card : ℝ) ≤ (U_full.card : ℝ) := by
    refine card_sieve_union_bound U U_full P U_p G V_h fun α hα hpP hhG ↦ ?_
    rw [Finset.mem_filter] at hα ⊢
    have h1g : IsGFree F (∏ q ∈ I₀, q) α := by
      rw [hI₀, Finset.prod_empty, isGFree_iff F]
      exact ⟨one_dvd _, fun h hm hd _ _ ↦ hm.eq_one_of_isUnit (isUnit_of_dvd_one hd)⟩
    have hhG' : ∀ h ∈ G, IsGFree F (h * ∏ q ∈ I₀, q) α := fun h hh ↦ by
      rw [hI₀, Finset.prod_empty, mul_one]; exact (Finset.mem_filter.mp (hhG h hh)).2.2
    exact ⟨Finset.mem_univ _, sieve_inclusion hα.2 (fun p hp ↦ (Finset.mem_filter.mp (hpP p hp)).2)
      h1g hhG'⟩
  have hsumP_eq : ∑ p ∈ P, ((U \ U_p p).card : ℝ) =
      (∑ p ∈ P, (p : ℝ)⁻¹) * (θ_e * ((Nat.card E : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl fun p hp ↦ hUp_diff p hp]
    simp_rw [mul_assoc, ← Finset.sum_mul]
  have hsumG_le : ∑ h ∈ G, ((U \ V_h h).card : ℝ) ≤ θ_e *
      ((∑ h ∈ G, ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) * ((Nat.card E : ℝ) - 1) +
        S_G * (A - 1) * Real.sqrt (Nat.card E)) := by
    have hs := Finset.sum_le_sum hVh_diff
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_mul] at hs
    exact hs
  have hpos : (0 : ℝ) < (U_full.card : ℝ) := by
    have h1 : θ_e * (δ * ((Nat.card E : ℝ) - 1) - S_G * (A - 1) * Real.sqrt (Nat.card E)) ≤
        (U.card : ℝ) - ∑ p ∈ P, ((U \ U_p p).card : ℝ) - ∑ h ∈ G, ((U \ V_h h).card : ℝ) := by
      have hδ_eq : δ = 1 - (∑ p ∈ P, (p : ℝ)⁻¹) -
          (∑ h ∈ G, ((Nat.card F : ℝ) ^ h.natDegree)⁻¹) := rfl
      rw [hU_eq, hsumP_eq, hδ_eq]; linarith only [hsumG_le]
    have h2 : 0 < θ_e * (δ * ((Nat.card E : ℝ) - 1) - S_G * (A - 1) * Real.sqrt (Nat.card E)) :=
      mul_pos hθ_pos (sub_pos.mpr hsieve)
    linarith only [hbound_Ufull, h1, h2]
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨α, (Finset.mem_filter.mp hα).2⟩

end Sieve

end PaperLib.FiniteField
