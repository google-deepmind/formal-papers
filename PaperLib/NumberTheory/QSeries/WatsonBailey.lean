module

public import PaperLib.Analysis.QCalculus.BaileyChain
public import PaperLib.NumberTheory.QSeries.ThetaRelations

/-!
# Formal Watson Quintuple Product Identity and Formal Weak Bailey Lemma in `K⸨X⸩`

This module establishes Watson's quintuple product identity over arbitrary commutative rings and
fields in `R⸨X⸩` and `K⸨X⸩`, together with the formal weak Bailey lemma
`QCalculus.IsBaileyPair.weakBailey_hsum` in `K⸨X⸩` and an active rational witness.

## Main declarations

* `LaurentSeries.watsonFamily`, `LaurentSeries.watson_quintuple_product_unit`,
  `LaurentSeries.watson_quintuple_product`: formal Watson quintuple product identity in `R⸨X⸩`
  and `K⸨X⸩`.
* `QCalculus.IsBaileyPair.weakBailey_hsum`: formal weak Bailey lemma in `K⸨X⸩`.
* `QCalculus.weakBailey_hsum_rat_witness`: concrete active-hypothesis witness on `ℚ⸨X⸩`.

## References

* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace LaurentSeries

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

section WatsonQuintupleProduct

private lemma two_mul_pentagonal_int (n : ℤ) :
    2 * (((n * (3 * n - 1)).natAbs / 2 : ℕ) : ℤ) = n * (3 * n - 1) := by
  have hnn : 0 ≤ n * (3 * n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
  have hdvd : 2 ∣ n * (3 * n - 1) := by
    rw [show n * (3 * n - 1) = n * (n - 1) + 2 * n ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self n).two_dvd (dvd_mul_right 2 _)
  obtain ⟨m, hm⟩ := hdvd
  have hna : ((n * (3 * n - 1)).natAbs : ℤ) = 2 * m := by rw [Int.natAbs_of_nonneg hnn, hm]
  omega

/-- Cofinite order bound for the bilateral Watson quintuple product summand in `R⸨X⸩`. -/
theorem finite_watson_term {R : Type*} [CommRing R] (z : (R⸨X⸩)ˣ) (q : R⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (((((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (3 * n - 1)).natAbs / 2) *
        ((((z ^ (3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩)) +
          (((z ^ (1 - 3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩))))).orderTop}.Finite := by
  have hbranch : ∀ (c e : ℤ),
      {n : ℤ | ¬ (D : WithTop ℤ) ≤
        (((((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (3 * n - 1)).natAbs / 2) *
          (((z ^ (c * n + e) : (R⸨X⸩)ˣ) : R⸨X⸩)))).orderTop}.Finite := fun c e ↦ by
    refine (finite_quad_unit_term z q hq (fun n ↦ (-1 : (R⸨X⸩)ˣ) ^ n) neg_one_unit_zpow_or
      (fun n ↦ (n * (3 * n - 1)).natAbs / 2) ?_ ?_ c e D).subset fun n hn ↦ by simpa using hn
    · intro n hn; rw [Finset.mem_Icc] at hn
      have hge : (2 : ℤ) ≤ ((n * (3 * n - 1)).natAbs : ℤ) := by
        rcases le_or_gt n (-2) with h1 | h1
        · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
        · have h2 : 2 ≤ n := by omega
          rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
      omega
    · intro n
      have h2P := two_mul_pentagonal_int n
      have hn_ub : n ≤ (n.natAbs : ℤ) := by omega
      nlinarith
  refine ((hbranch 3 0).union (hbranch (-3) 1)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hn ⊢
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  rw [show 3 * n + 0 = 3 * n by omega] at h1
  rw [show -3 * n + 1 = 1 - 3 * n by omega] at h2
  rw [mul_add] at hn
  exact hn (le_trans (le_min h1 h2) min_orderTop_le_orderTop_add)

/-- Summable family for Watson's quintuple product in `R⸨X⸩`: for `0 < q.orderTop`,
`watsonFamily z q n = (-1)^n q^{n(3n-1)/2} (z^{3n} + z^{1 - 3n})`, guarded to `0` when
`¬ 0 < q.orderTop`. -/
noncomputable def watsonFamily {R : Type*} [CommRing R] (z : (R⸨X⸩)ˣ) (q : R⸨X⸩) :
    HahnSeries.SummableFamily ℤ R ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun n : ℤ ↦ (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) *
        q ^ ((n * (3 * n - 1)).natAbs / 2) *
        ((((z ^ (3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩)) + (((z ^ (1 - 3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩))))
      (finite_watson_term z q hq)
  else 0

/-- Defining evaluation of `LaurentSeries.watsonFamily` when `0 < q.orderTop`. -/
theorem watsonFamily_def {R : Type*} [CommRing R] (z : (R⸨X⸩)ˣ) {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (n : ℤ) :
    watsonFamily z q n =
      (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (3 * n - 1)).natAbs / 2) *
        ((((z ^ (3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩)) + (((z ^ (1 - 3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩))) := by
  classical rw [watsonFamily, dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

@[simp, grind =]
theorem watsonFamily_apply {R : Type*} [CommRing R] (z : (R⸨X⸩)ˣ) {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (n : ℤ) :
    watsonFamily z q n =
      (((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((n * (3 * n - 1)).natAbs / 2) *
        ((((z ^ (3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩)) + (((z ^ (1 - 3 * n) : (R⸨X⸩)ˣ) : R⸨X⸩))) :=
  watsonFamily_def z hq n

private def watsonIndexEquiv : (ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℕ × Bool)) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (k, j) => (k + 2 * j, k - j)
    | Sum.inr (Sum.inl (k, j)) => (k + 1 - 2 * j, k + j)
    | Sum.inr (Sum.inr (k, r, false)) => (k + 2 + 2 * (r : ℤ), k - (r : ℤ))
    | Sum.inr (Sum.inr (k, r, true)) => (k - 2 * (r : ℤ), k + 1 + (r : ℤ))
  invFun p :=
    let N := p.1 + 2 * p.2
    let m := p.2
    if N % 3 = 0 then Sum.inl (N / 3, N / 3 - m)
    else if N % 3 = 1 then Sum.inr (Sum.inl ((N - 1) / 3, m - (N - 1) / 3))
    else
      let k := (N - 2) / 3
      if m ≤ k then Sum.inr (Sum.inr (k, (k - m).toNat, false))
      else Sum.inr (Sum.inr (k, (m - k - 1).toNat, true))
  left_inv := by
    rintro (⟨k, j⟩ | ⟨k, j⟩ | ⟨k, r, (_ | _)⟩)
    · dsimp only
      have hmod : (k + 2 * j + 2 * (k - j)) % 3 = 0 := by omega
      rw [ite_eq_left hmod]; congr 1; exact Prod.ext (by omega) (by omega)
    · dsimp only
      have hmod0 : ¬ (k + 1 - 2 * j + 2 * (k + j)) % 3 = 0 := by omega
      have hmod1 : (k + 1 - 2 * j + 2 * (k + j)) % 3 = 1 := by omega
      rw [ite_eq_right hmod0, ite_eq_left hmod1]
      congr 2; exact Prod.ext (by omega) (by omega)
    · dsimp only
      have hmod0 : ¬ (k + 2 + 2 * (r : ℤ) + 2 * (k - (r : ℤ))) % 3 = 0 := by omega
      have hmod1 : ¬ (k + 2 + 2 * (r : ℤ) + 2 * (k - (r : ℤ))) % 3 = 1 := by omega
      have hk_eq : (k + 2 + 2 * (r : ℤ) + 2 * (k - (r : ℤ)) - 2) / 3 = k := by omega
      rw [ite_eq_right hmod0, ite_eq_right hmod1, hk_eq, ite_eq_left (by omega)]
      congr 2; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    · dsimp only
      have hmod0 : ¬ (k - 2 * (r : ℤ) + 2 * (k + 1 + (r : ℤ))) % 3 = 0 := by omega
      have hmod1 : ¬ (k - 2 * (r : ℤ) + 2 * (k + 1 + (r : ℤ))) % 3 = 1 := by omega
      have hk_eq : (k - 2 * (r : ℤ) + 2 * (k + 1 + (r : ℤ)) - 2) / 3 = k := by omega
      rw [ite_eq_right hmod0, ite_eq_right hmod1, hk_eq, ite_eq_right (by omega)]
      congr 2; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  right_inv := fun ⟨a, m⟩ ↦ by
    dsimp only
    by_cases h0 : (a + 2 * m) % 3 = 0
    · rw [ite_eq_left h0]; dsimp only; exact Prod.ext (by omega) (by omega)
    · rw [ite_eq_right h0]
      by_cases h1 : (a + 2 * m) % 3 = 1
      · rw [ite_eq_left h1]; dsimp only; exact Prod.ext (by omega) (by omega)
      · rw [ite_eq_right h1]
        split_ifs with hle <;> (dsimp only; exact Prod.ext (by omega) (by omega))


private noncomputable def sqThetaFamily {R : Type*} [CommRing R] (z : (R⸨X⸩)ˣ) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) : HahnSeries.SummableFamily ℤ R ℤ :=
  summableFamilyOfOrderTopFinite
    (fun m : ℤ ↦ (((-1 : (R⸨X⸩)ˣ) ^ m : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ (m.natAbs ^ 2) *
      (((z ^ (2 * m) : (R⸨X⸩)ˣ) : R⸨X⸩)))
    (fun D ↦ (finite_quad_unit_term z q hq (fun m ↦ (-1 : (R⸨X⸩)ˣ) ^ m) neg_one_unit_zpow_or
      (fun m ↦ m.natAbs ^ 2) (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; exact Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega)))
      (fun m ↦ by
        have h1 : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
        have h2 : 0 ≤ (m.natAbs : ℤ) := Nat.cast_nonneg _; nlinarith) 2 0 D).subset fun m hm ↦ by
      simpa using hm)

private lemma sq_factor_hsum {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (z : (R⸨X⸩)ˣ) :
    qPochInf (q ^ 2) (q ^ 2) *
        (qPochInf (q * ((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) (q ^ 2) *
          qPochInf (q * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) (q ^ 2)) =
      (sqThetaFamily z hq).hsum := by
  have hq2 : 0 < (q ^ 2).orderTop :=
    (nsmul_pos hq two_ne_zero).trans_le orderTop_nsmul_le_orderTop_pow
  have hAB : (q * ((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) * (q * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) = q ^ 2 := by
    have hz : ((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩) * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩) = 1 := by
      rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    linear_combination q ^ 2 * hz
  refine jtp_laurent_pair hq2 hAB (sqThetaFamily z hq) (fun m ↦ ?_) (fun d ↦ ?_)
  · dsimp only [sqThetaFamily]
    rw [summableFamilyOfOrderTopFinite_apply, QAnalogue.jacobiTerm_neg_neg]
    have hsign : ∀ k : ℕ, (-1 : R⸨X⸩) ^ k = ((((-1 : (R⸨X⸩)ˣ) ^ (k : ℤ) : (R⸨X⸩)ˣ)) : R⸨X⸩) :=
      fun k ↦ by rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hsign_neg : ∀ k : ℕ, (-1 : R⸨X⸩) ^ (k + 1) =
        ((((-1 : (R⸨X⸩)ˣ) ^ (Int.negSucc k) : (R⸨X⸩)ˣ)) : R⸨X⸩) := fun k ↦ by
      rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one]
    have hz_inv : ((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩) * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩) = 1 := by
      rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    cases m with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, hsign k]
      have hexp1 : k * (k + 1) / 2 + k * (k - 1) / 2 = k ^ 2 := by
        rcases k with _ | r; · rfl
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1)))
        have hsub : r + 1 - 1 = r := rfl
        rw [hsub, Nat.mul_comm (r + 1) r]; nlinarith
      have hexp2 : k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
        rcases k with _ | r; · rfl
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1)))
        have hsub : r + 1 - 1 = r := rfl
        rw [hsub, Nat.mul_comm (r + 1) r]; linarith
      have hz_pow : (((z ^ (2 * (k : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
          (((z ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩) ^ k := by
        rw [zpow_mul, zpow_two, zpow_natCast, Units.val_pow_eq_pow_val, sq]
      rw [mul_pow, mul_pow, hz_pow, hexp2, pow_add (((z ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩)]
      calc ((((-1 : (R⸨X⸩)ˣ) ^ (k : ℤ) : (R⸨X⸩)ˣ) : R⸨X⸩)) * q ^ (k ^ 2) *
            (((z ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩) ^ k
          = ((((-1 : (R⸨X⸩)ˣ) ^ (k : ℤ) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
              (q ^ (k * (k - 1) / 2 + k) * q ^ (k * (k - 1) / 2)) *
              ((((z ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩) ^ k *
                ((((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩) *
                  ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) ^ (k * (k - 1) / 2))) := by
            rw [hz_inv, one_pow, mul_one, ← pow_add, ← hexp2, hexp1]
        _ = _ := by rw [mul_pow]; ring
    | negSucc k =>
      rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, hsign_neg k]
      have hexp1 : k * (k + 1) / 2 + (k + 1) * (k + 2) / 2 = (k + 1) ^ 2 := by
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
        have hadd : k + 1 + 1 = k + 2 := rfl
        rw [hadd] at h2; nlinarith
      have hexp2 : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
        have hadd : k + 1 + 1 = k + 2 := rfl
        rw [hadd] at h2; linarith
      have hz_pow : (((z ^ (2 * Int.negSucc k) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
          (((z⁻¹ ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩) ^ (k + 1) := by
        rw [zpow_mul, zpow_negSucc, ← inv_pow, zpow_two, ← sq, ← inv_pow,
          Units.val_pow_eq_pow_val]
      rw [mul_pow, mul_pow, hz_pow, hexp2]
      calc ((((-1 : (R⸨X⸩)ˣ) ^ Int.negSucc k : (R⸨X⸩)ˣ) : R⸨X⸩)) * q ^ ((k + 1) ^ 2) *
            (((z⁻¹ ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩) ^ (k + 1)
          = ((((-1 : (R⸨X⸩)ˣ) ^ Int.negSucc k : (R⸨X⸩)ˣ) : R⸨X⸩)) *
              (q ^ (k * (k + 1) / 2) * q ^ (k * (k + 1) / 2 + (k + 1))) *
              ((((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩) * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) ^ (k * (k + 1) / 2) *
                (((z⁻¹ ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩) ^ (k + 1)) := by
            rw [hz_inv, one_pow, one_mul, ← pow_add, ← hexp2, hexp1]
        _ = _ := by rw [pow_add (((z⁻¹ ^ 2 : (R⸨X⸩)ˣ)) : R⸨X⸩), mul_pow]; ring
  · have hfin := (sqThetaFamily z hq).finite_co_support
    have hfin_ord :
        {k : ℤ | ¬ ((d + 1 : ℤ) : WithTop ℤ) ≤ (sqThetaFamily z hq k).orderTop}.Finite := by
      dsimp only [sqThetaFamily]
      exact (finite_quad_unit_term z q hq (fun m ↦ (-1 : (R⸨X⸩)ˣ) ^ m) neg_one_unit_zpow_or
        (fun m ↦ m.natAbs ^ 2) (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; exact Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega)))
        (fun m ↦ by
          have h1 : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
          have h2 : 0 ≤ (m.natAbs : ℤ) := Nat.cast_nonneg _; nlinarith) 2 0 (d + 1)).subset
        fun m hm ↦ by simpa using hm
    refine ⟨hfin_ord.toFinset.sup Int.natAbs, fun k hk ↦ ?_⟩
    by_contra hlt
    have hmem : k ∈ hfin_ord.toFinset := hfin_ord.mem_toFinset.mpr hlt
    have hle : k.natAbs ≤ hfin_ord.toFinset.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private noncomputable def eulerPentFamily {R : Type*} [CommRing R] (q : R⸨X⸩) :
    HahnSeries.SummableFamily ℤ R ℤ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite
      (fun j : ℤ ↦ (((-1 : (R⸨X⸩)ˣ) ^ j : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((j * (3 * j - 1)).natAbs / 2))
      (fun D ↦ (finite_quad_unit_term (1 : (R⸨X⸩)ˣ) q hq (fun j ↦ (-1 : (R⸨X⸩)ˣ) ^ j)
        neg_one_unit_zpow_or (fun j ↦ (j * (3 * j - 1)).natAbs / 2)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          have hge : (2 : ℤ) ≤ ((j * (3 * j - 1)).natAbs : ℤ) := by
            rcases le_or_gt j (-2) with h1 | h1
            · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
            · have h2 : 2 ≤ j := by omega
              rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
          omega)
        (fun j ↦ by
          have h2P := two_mul_pentagonal_int j; have hj_ub : j ≤ (j.natAbs : ℤ) := by omega
          nlinarith) 0 0 D).subset fun j hj ↦ by simpa using hj)
  else 0

private lemma eulerPentFamily_hsum {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop) :
    (eulerPentFamily q).hsum = qPochInf q q := by
  have hq3 : 0 < (q ^ 3).orderTop :=
    (nsmul_pos hq (by norm_num)).trans_le orderTop_nsmul_le_orderTop_pow
  have hAB : q * q ^ 2 = q ^ 3 := by ring
  have hsplit := qPochInf_mod_split q hq (by norm_num : 0 < 3)
  rw [show Finset.range 3 = Finset.range (2 + 1) from rfl, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one, pow_zero, mul_one, pow_one, ← sq,
    show q * q ^ 2 = q ^ 3 by ring] at hsplit
  rw [hsplit, show qPochInf q (q ^ 3) * qPochInf (q ^ 2) (q ^ 3) * qPochInf (q ^ 3) (q ^ 3) =
    qPochInf (q ^ 3) (q ^ 3) * (qPochInf q (q ^ 3) * qPochInf (q ^ 2) (q ^ 3)) by ring]
  symm
  refine jtp_laurent_pair hq3 hAB (eulerPentFamily q) (fun j ↦ ?_) (fun d ↦ ?_)
  · classical
    rw [eulerPentFamily, dite_eq_left hq, summableFamilyOfOrderTopFinite_apply,
      QAnalogue.jacobiTerm_neg_neg]
    have hsign : ∀ k : ℕ, (-1 : R⸨X⸩) ^ k = ((((-1 : (R⸨X⸩)ˣ) ^ (k : ℤ) : (R⸨X⸩)ˣ)) : R⸨X⸩) :=
      fun k ↦ by rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hsign_neg : ∀ k : ℕ, (-1 : R⸨X⸩) ^ (k + 1) =
        ((((-1 : (R⸨X⸩)ˣ) ^ (Int.negSucc k) : (R⸨X⸩)ˣ)) : R⸨X⸩) := fun k ↦ by
      rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one]
    cases j with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, hsign k,
        ← pow_mul, ← pow_add]
      congr 2
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        rcases k with _ | r; · rfl
        have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
        have hsub : r + 1 - 1 = r := rfl
        rw [hsub, Nat.mul_comm (r + 1) r]; exact this
      have h3 := two_mul_pentagonal_int (k : ℤ)
      have hk : ((k : ℤ) * (3 * (k : ℤ) - 1)) =
          ((k * (k + 1) / 2 + 2 * (k * (k - 1) / 2) : ℕ) : ℤ) * 2 := by
        rcases k with _ | r
        · simp
        · have hsub : r + 1 - 1 = r := rfl
          rw [hsub] at h2 ⊢
          have h1z : (2 : ℤ) * (((r + 1) * (r + 1 + 1) / 2 : ℕ) : ℤ) =
              ((r + 1 : ℕ) : ℤ) * ((r + 1 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
          have h2z : (2 : ℤ) * (((r + 1) * r / 2 : ℕ) : ℤ) =
              ((r + 1 : ℕ) : ℤ) * (r : ℤ) := by exact_mod_cast h2
          have hrhs : ((((r + 1) * (r + 1 + 1) / 2 + 2 * ((r + 1) * r / 2) : ℕ) : ℤ)) * 2 =
              2 * (((r + 1) * (r + 1 + 1) / 2 : ℕ) : ℤ) +
                2 * (2 * (((r + 1) * r / 2 : ℕ) : ℤ)) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
          rw [hrhs, h1z, h2z]; push_cast; ring
      omega
    | negSucc k =>
      rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, hsign_neg k,
        ← pow_mul, ← pow_add]
      congr 2
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
      have h3 := two_mul_pentagonal_int (Int.negSucc k)
      have hadd : k + 1 + 1 = k + 2 := rfl
      rw [hadd] at h2
      have hk : Int.negSucc k * (3 * Int.negSucc k - 1) =
          ((k * (k + 1) / 2 + 2 * ((k + 1) * (k + 2) / 2) : ℕ) : ℤ) * 2 := by
        rw [Int.negSucc_eq]; push_cast
        linarith [show ((2 * (k * (k + 1) / 2) : ℕ) : ℤ) = (k * (k + 1) : ℕ) by exact_mod_cast h1,
          show ((2 * ((k + 1) * (k + 2) / 2) : ℕ) : ℤ) = ((k + 1) * (k + 2) : ℕ) by
            exact_mod_cast h2]
      omega
  · classical
    have hfin_ord :
        {j : ℤ | ¬ ((d + 1 : ℤ) : WithTop ℤ) ≤ (eulerPentFamily q j).orderTop}.Finite := by
      rw [eulerPentFamily, dite_eq_left hq]
      exact (finite_quad_unit_term (1 : (R⸨X⸩)ˣ) q hq (fun j ↦ (-1 : (R⸨X⸩)ˣ) ^ j)
        neg_one_unit_zpow_or (fun j ↦ (j * (3 * j - 1)).natAbs / 2)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          have hge : (2 : ℤ) ≤ ((j * (3 * j - 1)).natAbs : ℤ) := by
            rcases le_or_gt j (-2) with h1 | h1
            · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
            · have h2 : 2 ≤ j := by omega
              rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
          omega)
        (fun j ↦ by
          have h2P := two_mul_pentagonal_int j; have hj_ub : j ≤ (j.natAbs : ℤ) := by omega
          nlinarith) 0 0 (d + 1)).subset fun j hj ↦ by simpa using hj
    refine ⟨hfin_ord.toFinset.sup Int.natAbs, fun k hk ↦ ?_⟩
    by_contra hlt
    have hle : k.natAbs ≤ hfin_ord.toFinset.sup Int.natAbs :=
      Finset.le_sup (f := Int.natAbs) (hfin_ord.mem_toFinset.mpr hlt)
    exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- **Watson's quintuple product identity** (unit form) in `R⸨X⸩` over any commutative ring `R`:
for `0 < q.orderTop` and any unit `z : (R⸨X⸩)ˣ`,
`(q; q)_\infty [-z; q]_\infty (q z^2; q^2)_\infty (q z^{-2}; q^2)_\infty =
\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n - 1)/2} (z^{3n} + z^{1 - 3n})`. -/
theorem watson_quintuple_product_unit {R : Type*} [CommRing R] {q : R⸨X⸩} (hq : 0 < q.orderTop)
    (z : (R⸨X⸩)ˣ) :
    qPochInf q q * qBracketUnit (-z) q *
        (qPochInf (q * ((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) (q ^ 2) *
          qPochInf (q * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) (q ^ 2)) =
      (watsonFamily z q).hsum := by
  have hq2 : 0 < (q ^ 2).orderTop :=
    (nsmul_pos hq two_ne_zero).trans_le orderTop_nsmul_le_orderTop_pow
  refine (isUnit_qPochInf_of_orderTop_pos hq2 hq2).mul_left_cancel ?_
  have hLHS : qPochInf (q ^ 2) (q ^ 2) *
      (qPochInf q q * qBracketUnit (-z) q *
        (qPochInf (q * ((z ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) (q ^ 2) *
          qPochInf (q * ((z⁻¹ ^ 2 : (R⸨X⸩)ˣ) : R⸨X⸩)) (q ^ 2))) =
      ((jtpFamily (-z) q).mul (sqThetaFamily z hq)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_mul, ← jtp_laurent hq (-z), ← sq_factor_hsum hq z]; ring
  rw [hLHS, ← eulerPentFamily_hsum hq2, ← HahnSeries.SummableFamily.hsum_mul,
    ← HahnSeries.SummableFamily.hsum_equiv watsonIndexEquiv.symm]
  -- Split `(watsonFamily z q)` into its two branches `z^{3k}` and `z^{1 - 3k}` (reindexed by `-k`),
  -- plus the cancelling `mod 3 = 2` pairs!
  let B0 : HahnSeries.SummableFamily ℤ R ℤ := summableFamilyOfOrderTopFinite
    (fun k : ℤ ↦ (((-1 : (R⸨X⸩)ˣ) ^ k : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((k * (3 * k - 1)).natAbs / 2) *
      (((z ^ (3 * k) : (R⸨X⸩)ˣ) : R⸨X⸩)))
    (fun D ↦ (finite_quad_unit_term z q hq (fun k ↦ (-1 : (R⸨X⸩)ˣ) ^ k) neg_one_unit_zpow_or
      (fun k ↦ (k * (3 * k - 1)).natAbs / 2)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hge : (2 : ℤ) ≤ ((k * (3 * k - 1)).natAbs : ℤ) := by
          rcases le_or_gt k (-2) with h1 | h1
          · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
          · have h2 : 2 ≤ k := by omega
            rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
        omega)
      (fun k ↦ by
        have h2P := two_mul_pentagonal_int k; have hk_ub : k ≤ (k.natAbs : ℤ) := by omega
        nlinarith) 3 0 D).subset fun k hk ↦ by simpa using hk)
  let B1 : HahnSeries.SummableFamily ℤ R ℤ := summableFamilyOfOrderTopFinite
    (fun k : ℤ ↦ (((-1 : (R⸨X⸩)ˣ) ^ k : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((k * (3 * k + 1)).natAbs / 2) *
      (((z ^ (3 * k + 1) : (R⸨X⸩)ˣ) : R⸨X⸩)))
    (fun D ↦ (finite_quad_unit_term z q hq (fun k ↦ (-1 : (R⸨X⸩)ˣ) ^ k) neg_one_unit_zpow_or
      (fun k ↦ (k * (3 * k + 1)).natAbs / 2)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hge : (2 : ℤ) ≤ ((k * (3 * k + 1)).natAbs : ℤ) := by
          rcases le_or_gt k (-2) with h1 | h1
          · rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
          · have h2 : 2 ≤ k := by omega
            rw [Int.natAbs_of_nonneg (by nlinarith)]; nlinarith
        omega)
      (fun k ↦ by
        have h2P := two_mul_pentagonal_int (-k)
        have heq : ((-k) * (3 * (-k) - 1)).natAbs = (k * (3 * k + 1)).natAbs :=
          congrArg Int.natAbs (by ring)
        rw [heq] at h2P
        have hk_lb : -(k.natAbs : ℤ) ≤ k := by omega
        nlinarith) 3 1 D).subset fun k hk ↦ by simpa using hk)
  have hwatson_split : (watsonFamily z q).hsum = B0.hsum + B1.hsum := by
    have hB1_neg : B1.hsum = (HahnSeries.SummableFamily.Equiv (Equiv.neg ℤ) B1).hsum :=
      (HahnSeries.SummableFamily.hsum_equiv (Equiv.neg ℤ) B1).symm
    rw [hB1_neg, ← HahnSeries.SummableFamily.hsum_add]; congr 1; ext k
    rw [watsonFamily_apply _ hq, HahnSeries.SummableFamily.add_apply,
      HahnSeries.SummableFamily.Equiv_toFun, Equiv.neg_symm, Equiv.neg_apply]
    dsimp only [B0, B1]
    rw [summableFamilyOfOrderTopFinite_apply, summableFamilyOfOrderTopFinite_apply]
    have hsign_neg : (((-1 : (R⸨X⸩)ˣ) ^ (-k) : (R⸨X⸩)ˣ) : R⸨X⸩) =
        ((((-1 : (R⸨X⸩)ˣ) ^ k : (R⸨X⸩)ˣ) : R⸨X⸩)) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hexp_neg : ((-k) * (3 * (-k) + 1)).natAbs / 2 = (k * (3 * k - 1)).natAbs / 2 := by
      congr 2; ring
    rw [hsign_neg, hexp_neg, show 3 * (-k) + 1 = 1 - 3 * k by omega, mul_add]
  have hRHS_split : ((eulerPentFamily (q ^ 2)).mul (watsonFamily z q)).hsum =
      (B0.mul (eulerPentFamily (q ^ 2))).hsum + (B1.mul (eulerPentFamily (q ^ 2))).hsum := by
    rw [HahnSeries.SummableFamily.hsum_mul, hwatson_split, mul_add,
      HahnSeries.SummableFamily.hsum_mul, HahnSeries.SummableFamily.hsum_mul]; ring
  rw [hRHS_split]
  set F := HahnSeries.SummableFamily.Equiv watsonIndexEquiv.symm
    ((jtpFamily (-z) q).mul (sqThetaFamily z hq))
  have hzero_pair : ∀ (k : ℤ) (r : ℕ),
      F (Sum.inr (Sum.inr (k, r, false))) + F (Sum.inr (Sum.inr (k, r, true))) = 0 := fun k r ↦ by
    dsimp only [F, sqThetaFamily]
    simp_rw [HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm,
      HahnSeries.SummableFamily.mul_toFun]
    dsimp only [watsonIndexEquiv, Equiv.coe_fn_mk]
    rw [jtpFamily_apply _ hq, jtpFamily_apply _ hq,
      summableFamilyOfOrderTopFinite_apply, summableFamilyOfOrderTopFinite_apply]
    have hneg_pow : ∀ (a : ℤ), ((((-1 : (R⸨X⸩)ˣ) ^ a : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        ((((-z) ^ a : (R⸨X⸩)ˣ)) : R⸨X⸩) = (((z ^ a : (R⸨X⸩)ˣ)) : R⸨X⸩) := fun a ↦ by
      have hu : (-1 : (R⸨X⸩)ˣ) ^ a * (-z) ^ a = z ^ a := by
        rw [← mul_zpow, neg_one_mul, neg_neg]
      simpa only [Units.val_mul] using congrArg (Units.val : (R⸨X⸩)ˣ → R⸨X⸩) hu
    have hz1 : (((z ^ (k + 2 + 2 * (r : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
        (((z ^ (2 * (k - (r : ℤ))) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
        (((z ^ (3 * k + 2) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    have hz2 : (((z ^ (k - 2 * (r : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
        (((z ^ (2 * (k + 1 + (r : ℤ))) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
        (((z ^ (3 * k + 2) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    have hq_eq : ((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1)).natAbs / 2 +
        (k - (r : ℤ)).natAbs ^ 2 =
        ((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1)).natAbs / 2 +
        (k + 1 + (r : ℤ)).natAbs ^ 2 := by
      have h1 := two_mul_tri_int (k + 2 + 2 * (r : ℤ))
      have h2 := two_mul_tri_int (k - 2 * (r : ℤ))
      have h3 : (((k - (r : ℤ)).natAbs ^ 2 : ℕ) : ℤ) = (k - (r : ℤ)) ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      have h4 : (((k + 1 + (r : ℤ)).natAbs ^ 2 : ℕ) : ℤ) = (k + 1 + (r : ℤ)) ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      have hsum : (2 : ℤ) * ((((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1)).natAbs / 2 +
          (k - (r : ℤ)).natAbs ^ 2 : ℕ) : ℤ) =
        (2 : ℤ) * ((((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1)).natAbs / 2 +
          (k + 1 + (r : ℤ)).natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add, h1, h2, h3, h4]; ring
      omega
    have hsign_cancel : (((-1 : (R⸨X⸩)ˣ) ^ (k - (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) +
        (((-1 : (R⸨X⸩)ˣ) ^ (k + 1 + (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) = 0 := by
      have hs : ((-1 : (R⸨X⸩)ˣ) ^ (k + 1 + (r : ℤ))) = -((-1 : (R⸨X⸩)ˣ) ^ (k - (r : ℤ))) := by
        rw [show k + 1 + (r : ℤ) = (k - (r : ℤ)) + (2 * (r : ℤ) + 1) by omega, zpow_add, zpow_add,
          zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul, zpow_one, mul_neg_one]
      rw [hs, Units.val_neg, add_neg_cancel]
    have hterm1 : ((((-1 : (R⸨X⸩)ˣ) ^ (k + 2 + 2 * (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) *
          q ^ (((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1)).natAbs / 2) *
          ((((-z) ^ (k + 2 + 2 * (r : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
        (((((-1 : (R⸨X⸩)ˣ) ^ (k - (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) * q ^ ((k - (r : ℤ)).natAbs ^ 2) *
          (((z ^ (2 * (k - (r : ℤ))) : (R⸨X⸩)ˣ)) : R⸨X⸩))) =
        ((((-1 : (R⸨X⸩)ˣ) ^ (k - (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          q ^ (((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1)).natAbs / 2 +
            (k - (r : ℤ)).natAbs ^ 2) * (((z ^ (3 * k + 2) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      calc _ = (((((-1 : (R⸨X⸩)ˣ) ^ (k + 2 + 2 * (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) *
              ((((-z) ^ (k + 2 + 2 * (r : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
              (((z ^ (2 * (k - (r : ℤ))) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
            ((((-1 : (R⸨X⸩)ˣ) ^ (k - (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
            (q ^ (((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1)).natAbs / 2) *
              q ^ ((k - (r : ℤ)).natAbs ^ 2)) := by ring
        _ = _ := by rw [hneg_pow, hz1, ← pow_add]; ring
    have hterm2 : ((((-1 : (R⸨X⸩)ˣ) ^ (k - 2 * (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) *
          q ^ (((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1)).natAbs / 2) *
          ((((-z) ^ (k - 2 * (r : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
        (((((-1 : (R⸨X⸩)ˣ) ^ (k + 1 + (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) *
          q ^ ((k + 1 + (r : ℤ)).natAbs ^ 2) *
          (((z ^ (2 * (k + 1 + (r : ℤ))) : (R⸨X⸩)ˣ)) : R⸨X⸩))) =
        ((((-1 : (R⸨X⸩)ˣ) ^ (k + 1 + (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          q ^ (((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1)).natAbs / 2 +
            (k + 1 + (r : ℤ)).natAbs ^ 2) * (((z ^ (3 * k + 2) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      calc _ = (((((-1 : (R⸨X⸩)ˣ) ^ (k - 2 * (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩) *
              ((((-z) ^ (k - 2 * (r : ℤ)) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
              (((z ^ (2 * (k + 1 + (r : ℤ))) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
            ((((-1 : (R⸨X⸩)ˣ) ^ (k + 1 + (r : ℤ)) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
            (q ^ (((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1)).natAbs / 2) *
              q ^ ((k + 1 + (r : ℤ)).natAbs ^ 2)) := by ring
        _ = _ := by rw [hneg_pow, hz2, ← pow_add]; ring
    rw [hterm1, hterm2, ← hq_eq]
    linear_combination q ^ (((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1)).natAbs / 2 +
      (k - (r : ℤ)).natAbs ^ 2) * (((z ^ (3 * k + 2) : (R⸨X⸩)ˣ)) : R⸨X⸩) * hsign_cancel
  have hbranch0 : ∀ (k j : ℤ), F (Sum.inl (k, j)) = (B0.mul (eulerPentFamily (q ^ 2))) (k, j) := by
    intro k j
    dsimp only [F, sqThetaFamily, B0]
    classical
    rw [HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm, watsonIndexEquiv,
      Equiv.coe_fn_mk, HahnSeries.SummableFamily.mul_toFun, HahnSeries.SummableFamily.mul_toFun,
      jtpFamily_apply _ hq, summableFamilyOfOrderTopFinite_apply,
      summableFamilyOfOrderTopFinite_apply, eulerPentFamily, dite_eq_left hq2,
      summableFamilyOfOrderTopFinite_apply]
    have hneg_pow : ((((-1 : (R⸨X⸩)ˣ) ^ (k + 2 * j) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        ((((-z) ^ (k + 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩) = (((z ^ (k + 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      have hu : (-1 : (R⸨X⸩)ˣ) ^ (k + 2 * j) * (-z) ^ (k + 2 * j) = z ^ (k + 2 * j) := by
        rw [← mul_zpow, neg_one_mul, neg_neg]
      simpa only [Units.val_mul] using congrArg (Units.val : (R⸨X⸩)ˣ → R⸨X⸩) hu
    have hz_eq : (((z ^ (k + 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
        (((z ^ (2 * (k - j)) : (R⸨X⸩)ˣ)) : R⸨X⸩) = (((z ^ (3 * k) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    have hsign_eq : (((-1 : (R⸨X⸩)ˣ) ^ (k - j) : (R⸨X⸩)ˣ) : R⸨X⸩) =
        (((-1 : (R⸨X⸩)ˣ) ^ k : (R⸨X⸩)ˣ) : R⸨X⸩) * (((-1 : (R⸨X⸩)ˣ) ^ j : (R⸨X⸩)ˣ) : R⸨X⸩) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg, ← inv_zpow, inv_neg, inv_one, Units.val_mul]
    have hq_eq : ((k + 2 * j) * (k + 2 * j - 1)).natAbs / 2 + (k - j).natAbs ^ 2 =
        (k * (3 * k - 1)).natAbs / 2 + 2 * ((j * (3 * j - 1)).natAbs / 2) := by
      have h1 := two_mul_tri_int (k + 2 * j)
      have h2 := two_mul_pentagonal_int k
      have h3 := two_mul_pentagonal_int j
      have h4 : (((k - j).natAbs ^ 2 : ℕ) : ℤ) = (k - j) ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      have hsum : (2 : ℤ) * ((((k + 2 * j) * (k + 2 * j - 1)).natAbs / 2 +
          (k - j).natAbs ^ 2 : ℕ) : ℤ) =
        (2 : ℤ) * (((k * (3 * k - 1)).natAbs / 2 +
          2 * ((j * (3 * j - 1)).natAbs / 2) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_add,
          h1, h2, h4, ← mul_assoc, mul_comm (2 : ℤ) 2, mul_assoc, h3]; ring
      omega
    calc _ = (((((-1 : (R⸨X⸩)ˣ) ^ (k + 2 * j) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            ((((-z) ^ (k + 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
            (((z ^ (2 * (k - j)) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
          ((((-1 : (R⸨X⸩)ˣ) ^ (k - j) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          (q ^ (((k + 2 * j) * (k + 2 * j - 1)).natAbs / 2) * q ^ ((k - j).natAbs ^ 2)) := by ring
      _ = _ := by rw [hneg_pow, hz_eq, hsign_eq, ← pow_add, hq_eq, pow_add, pow_mul]; ring
  have hbranch1 : ∀ (k j : ℤ),
      F (Sum.inr (Sum.inl (k, j))) = (B1.mul (eulerPentFamily (q ^ 2))) (k, j) := by
    intro k j
    dsimp only [F, sqThetaFamily, B1]
    classical
    rw [HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm, watsonIndexEquiv,
      Equiv.coe_fn_mk, HahnSeries.SummableFamily.mul_toFun, HahnSeries.SummableFamily.mul_toFun,
      jtpFamily_apply _ hq, summableFamilyOfOrderTopFinite_apply,
      summableFamilyOfOrderTopFinite_apply, eulerPentFamily, dite_eq_left hq2,
      summableFamilyOfOrderTopFinite_apply]
    have hneg_pow : ((((-1 : (R⸨X⸩)ˣ) ^ (k + 1 - 2 * j) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        ((((-z) ^ (k + 1 - 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩) =
        (((z ^ (k + 1 - 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      have hu : (-1 : (R⸨X⸩)ˣ) ^ (k + 1 - 2 * j) * (-z) ^ (k + 1 - 2 * j) =
          z ^ (k + 1 - 2 * j) := by
        rw [← mul_zpow, neg_one_mul, neg_neg]
      simpa only [Units.val_mul] using congrArg (Units.val : (R⸨X⸩)ˣ → R⸨X⸩) hu
    have hz_eq : (((z ^ (k + 1 - 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩) *
        (((z ^ (2 * (k + j)) : (R⸨X⸩)ˣ)) : R⸨X⸩) = (((z ^ (3 * k + 1) : (R⸨X⸩)ˣ)) : R⸨X⸩) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    have hsign_eq : (((-1 : (R⸨X⸩)ˣ) ^ (k + j) : (R⸨X⸩)ˣ) : R⸨X⸩) =
        (((-1 : (R⸨X⸩)ˣ) ^ k : (R⸨X⸩)ˣ) : R⸨X⸩) * (((-1 : (R⸨X⸩)ˣ) ^ j : (R⸨X⸩)ˣ) : R⸨X⸩) := by
      rw [zpow_add, Units.val_mul]
    have hq_eq : ((k + 1 - 2 * j) * (k + 1 - 2 * j - 1)).natAbs / 2 + (k + j).natAbs ^ 2 =
        (k * (3 * k + 1)).natAbs / 2 + 2 * ((j * (3 * j - 1)).natAbs / 2) := by
      have h1 := two_mul_tri_int (k + 1 - 2 * j)
      have h2 := two_mul_pentagonal_int (-k)
      have h2' : ((-k) * (3 * (-k) - 1)).natAbs = (k * (3 * k + 1)).natAbs :=
        congrArg Int.natAbs (by ring)
      rw [h2'] at h2
      have h3 := two_mul_pentagonal_int j
      have h4 : (((k + j).natAbs ^ 2 : ℕ) : ℤ) = (k + j) ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      have hsum : (2 : ℤ) * ((((k + 1 - 2 * j) * (k + 1 - 2 * j - 1)).natAbs / 2 +
          (k + j).natAbs ^ 2 : ℕ) : ℤ) =
        (2 : ℤ) * (((k * (3 * k + 1)).natAbs / 2 +
          2 * ((j * (3 * j - 1)).natAbs / 2) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_add,
          h1, h2, h4, ← mul_assoc, mul_comm (2 : ℤ) 2, mul_assoc, h3]; ring
      omega
    calc _ = (((((-1 : (R⸨X⸩)ˣ) ^ (k + 1 - 2 * j) : (R⸨X⸩)ˣ) : R⸨X⸩) *
            ((((-z) ^ (k + 1 - 2 * j) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
            (((z ^ (2 * (k + j)) : (R⸨X⸩)ˣ)) : R⸨X⸩)) *
          ((((-1 : (R⸨X⸩)ˣ) ^ (k + j) : (R⸨X⸩)ˣ) : R⸨X⸩)) *
          (q ^ (((k + 1 - 2 * j) * (k + 1 - 2 * j - 1)).natAbs / 2) *
            q ^ ((k + j).natAbs ^ 2)) := by
            ring
      _ = _ := by rw [hneg_pow, hz_eq, hsign_eq, ← pow_add, hq_eq, pow_add, pow_mul]; ring
  ext g
  rw [HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_add,
    HahnSeries.SummableFamily.coeff_hsum, HahnSeries.SummableFamily.coeff_hsum]
  set S_F : Finset ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℕ × Bool))) := (F.finite_co_support g).toFinset
  set S0 : Finset (ℤ × ℤ) := ((B0.mul (eulerPentFamily (q ^ 2))).finite_co_support g).toFinset
  set S1 : Finset (ℤ × ℤ) := ((B1.mul (eulerPentFamily (q ^ 2))).finite_co_support g).toFinset
  set P2 : Finset (ℤ × ℕ) :=
    S_F.biUnion fun x ↦ match x with | Sum.inr (Sum.inr (k, r, _)) => {(k, r)} | _ => ∅
  let emb1 : (ℤ × ℤ) ↪ ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℕ × Bool))) :=
    ⟨fun p ↦ Sum.inr (Sum.inl p), fun _ _ h ↦ by cases h; rfl⟩
  let embF : (ℤ × ℕ) ↪ ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℕ × Bool))) :=
    ⟨fun p ↦ Sum.inr (Sum.inr (p.1, p.2, false)), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  let embT : (ℤ × ℕ) ↪ ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℕ × Bool))) :=
    ⟨fun p ↦ Sum.inr (Sum.inr (p.1, p.2, true)), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  set T : Finset ((ℤ × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℕ × Bool))) :=
    S0.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (S1.map emb1 ∪ (P2.map embF ∪ P2.map embT))
  have hsub : {x | (F x).coeff g ≠ 0} ⊆ (T : Set _) := by
    intro x hx
    have hxS : x ∈ S_F := (F.finite_co_support g).mem_toFinset.mpr hx
    simp only [Finset.mem_coe, T, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    rcases x with ⟨k, j⟩ | ⟨k, j⟩ | ⟨k, r, b⟩
    · left; refine ⟨(k, j), ?_, rfl⟩
      refine ((B0.mul (eulerPentFamily (q ^ 2))).finite_co_support g).mem_toFinset.mpr ?_
      rw [Function.mem_support, ← hbranch0 k j]; exact hx
    · right; left; refine ⟨(k, j), ?_, rfl⟩
      refine ((B1.mul (eulerPentFamily (q ^ 2))).finite_co_support g).mem_toFinset.mpr ?_
      rw [Function.mem_support, ← hbranch1 k j]; exact hx
    · right; right
      have hP2 : (k, r) ∈ P2 := Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr (k, r, b)), hxS, by simp⟩
      cases b
      · left; exact ⟨(k, r), hP2, rfl⟩
      · right; exact ⟨(k, r), hP2, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsub,
    finsum_eq_sum _ ((B0.mul (eulerPentFamily (q ^ 2))).finite_co_support g),
    finsum_eq_sum _ ((B1.mul (eulerPentFamily (q ^ 2))).finite_co_support g)]
  dsimp only [T]
  rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_map, Finset.mem_union] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h),
    Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_map, Finset.mem_union] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h),
    Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨⟨k₁, r₁⟩, _, rfl⟩
      rcases hx2 with ⟨⟨k₂, r₂⟩, _, h⟩
      cases h),
    Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_add_distrib]
  have hzero_sum : ∑ p ∈ P2, ((F (embF p)).coeff g + (F (embT p)).coeff g) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      have hF : embF p = Sum.inr (Sum.inr (p.1, p.2, false)) := rfl
      have hT : embT p = Sum.inr (Sum.inr (p.1, p.2, true)) := rfl
      rw [hF, hT, ← coeff_add, hzero_pair p.1 p.2, coeff_zero]
  rw [hzero_sum, add_zero]
  congr 1
  · exact Finset.sum_congr rfl fun p _ ↦ by
      change (F (Sum.inl (p.1, p.2))).coeff g = _; rw [hbranch0 p.1 p.2]
  · exact Finset.sum_congr rfl fun p _ ↦ by
      change (F (Sum.inr (Sum.inl (p.1, p.2)))).coeff g = _; rw [hbranch1 p.1 p.2]

/-- **Watson's quintuple product identity** over a field `K`: for `0 < q.orderTop` and nonzero
`z : K⸨X⸩`,
`(q; q)_\infty [-z; q]_\infty (q z^2; q^2)_\infty (q / z^2; q^2)_\infty =
\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n - 1)/2} (z^{3n} + z^{1 - 3n})`. -/
theorem watson_quintuple_product {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {z : K⸨X⸩} (hz : z ≠ 0) :
    qPochInf q q * qBracket (-z) q * (qPochInf (q * z ^ 2) (q ^ 2) * qPochInf (q / z ^ 2) (q ^ 2)) =
      (watsonFamily (Units.mk0 z hz) q).hsum := by
  have h := watson_quintuple_product_unit hq (Units.mk0 z hz)
  have h1 : ((-(Units.mk0 z hz) : (K⸨X⸩)ˣ) : K⸨X⸩) = -z := rfl
  have h2 : (((Units.mk0 z hz ^ 2 : (K⸨X⸩)ˣ)) : K⸨X⸩) = z ^ 2 := by simp
  have h3 : (((Units.mk0 z hz)⁻¹ ^ 2 : (K⸨X⸩)ˣ) : K⸨X⸩) = (z ^ 2)⁻¹ := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
  rw [← qBracket_eq_qBracketUnit, h1, h2, h3, ← div_eq_mul_inv] at h
  exact h

end WatsonQuintupleProduct

end LaurentSeries


/-! ### Part 3: Formal Weak Bailey Lemma in `K⸨X⸩` and Concrete Witnesses -/

namespace QCalculus

open HahnSeries LaurentSeries
open scoped LaurentSeries

section FormalWeakBailey

/-- **Formal Weak Bailey Lemma** in `K⸨X⸩`: for any field `K`, any `a q : K⸨X⸩` with
`0 < q.orderTop`, `0 ≤ a.orderTop`, and `(q; q)_m ≠ 0`, `(a q; q)_m ≠ 0` for all `m`, and any
Bailey pair `(α, β)` relative to `(a, q)` whose sequences `α, β` have order bounded below,
`(a q; q)_\infty \sum_{n=0}^{\infty} a^n q^{n^2} β_n = \sum_{r=0}^{\infty} a^r q^{r^2} α_r`
(equivalently `\sum_{n=0}^{\infty} a^n q^{n^2} β_n = (a q; q)_\infty^{-1}
\sum_{r=0}^{\infty} a^r q^{r^2} α_r`). -/
theorem IsBaileyPair.weakBailey_hsum {K : Type*} [Field K] {a q : K⸨X⸩}
    (hq : 0 < q.orderTop) (ha : 0 ≤ a.orderTop)
    {α β : ℕ → K⸨X⸩} (h : IsBaileyPair a q α β)
    (hq_ne : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0)
    (ha_ne : ∀ m : ℕ, TauCeti.qPochhammer (a * q) q m ≠ 0)
    (hβ_ord : ∃ L : ℤ, ∀ n : ℕ, (L : WithTop ℤ) ≤ (β n).orderTop)
    (hα_ord : ∃ L : ℤ, ∀ r : ℕ, (L : WithTop ℤ) ≤ (α r).orderTop) :
    ∃ (Fβ Fα : HahnSeries.SummableFamily ℤ K ℕ),
      (∀ n : ℕ, Fβ n = a ^ n * q ^ (n ^ 2) * β n) ∧
      (∀ r : ℕ, Fα r = a ^ r * q ^ (r ^ 2) * α r) ∧
      qPochInf (a * q) q * Fβ.hsum = Fα.hsum := by
  have hfin : ∀ (f : ℕ → K⸨X⸩) (hf : ∃ L : ℤ, ∀ n : ℕ, (L : WithTop ℤ) ≤ (f n).orderTop),
      ∀ D : ℤ, {n : ℕ | ¬ (D : WithTop ℤ) ≤ (a ^ n * q ^ (n ^ 2) * f n).orderTop}.Finite := by
    intro f ⟨L, hL⟩ D
    by_cases hq0 : q = 0
    · refine (Finset.range 1).finite_toSet.subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
      by_contra hge
      have hpos : 0 < n ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega))
      exact hn (by simp [hq0, zero_pow hpos.ne'])
    have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
    set B : ℕ := (D - L).toNat + 1
    refine (Finset.range B).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
    by_contra hge
    have ha_n : (0 : WithTop ℤ) ≤ (a ^ n).orderTop :=
      (nsmul_nonneg ha n).trans orderTop_nsmul_le_orderTop_pow
    have hq_n2 : (((n ^ 2 : ℕ) : ℤ) : WithTop ℤ) ≤ (q ^ (n ^ 2)).orderTop :=
      calc (((n ^ 2 : ℕ) : ℤ) : WithTop ℤ) = (n ^ 2) • ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
        _ ≤ (n ^ 2) • q.orderTop := by
            gcongr; rw [← order_eq_orderTop_of_ne_zero hq0, WithTop.coe_le_coe]; exact hqo
        _ ≤ (q ^ (n ^ 2)).orderTop := orderTop_nsmul_le_orderTop_pow
    have hD_le : D ≤ ((n ^ 2 : ℕ) : ℤ) + L := by
      have hn_le : (B : ℕ) ≤ n ^ 2 := by have h1 : B ≤ n := Nat.le_of_not_lt hge; nlinarith
      have h2 : D - L ≤ ((D - L).toNat : ℤ) := by omega
      have h3 : ((B : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hn_le
      have h4 : ((B : ℕ) : ℤ) = ((D - L).toNat : ℤ) + 1 := by simp [B]
      linarith
    refine hn ?_
    calc (D : WithTop ℤ) ≤ ((((n ^ 2 : ℕ) : ℤ) + L : ℤ) : WithTop ℤ) :=
          WithTop.coe_le_coe.mpr hD_le
      _ = (0 : WithTop ℤ) + (((n ^ 2 : ℕ) : ℤ) : WithTop ℤ) + (L : WithTop ℤ) := by
          rw [zero_add, WithTop.coe_add]
      _ ≤ (a ^ n).orderTop + (q ^ (n ^ 2)).orderTop + (f n).orderTop :=
          add_le_add (add_le_add ha_n hq_n2) (hL n)
      _ ≤ (a ^ n * q ^ (n ^ 2) * f n).orderTop :=
          (add_le_add orderTop_add_le_mul le_rfl).trans orderTop_add_le_mul
  let Fβ := summableFamilyOfOrderTopFinite (fun n ↦ a ^ n * q ^ (n ^ 2) * β n) (hfin β hβ_ord)
  let Fα := summableFamilyOfOrderTopFinite (fun r ↦ a ^ r * q ^ (r ^ 2) * α r) (hfin α hα_ord)
  refine ⟨Fβ, Fα, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  ext d
  by_cases hq0 : q = 0
  · subst hq0
    have hFβ : Fβ.hsum = β 0 := by
      ext g; rw [HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ 0]
      · simp [Fβ]
      · intro n hn; simp [Fβ, zero_pow (pow_ne_zero 2 hn)]
    have hFα : Fα.hsum = α 0 := by
      ext g; rw [HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ 0]
      · simp [Fα]
      · intro r hr; simp [Fα, zero_pow (pow_ne_zero 2 hr)]
    rw [hFβ, hFα, mul_zero, qPochInf_zero_left, one_mul, h.beta_zero]
  have hadd_pos_nn : ∀ {x y : WithTop ℤ}, 0 < x → 0 ≤ y → 0 < x + y := fun {x y} hx hy ↦ by
    cases x with
    | top => simp
    | coe a =>
      cases y with
      | top => simp
      | coe b =>
        rw [← WithTop.coe_add, WithTop.coe_pos]
        rw [WithTop.coe_pos] at hx; rw [WithTop.coe_nonneg] at hy; omega
  have hadd_nn_pos : ∀ {x y : WithTop ℤ}, 0 ≤ x → 0 < y → 0 < x + y := fun {x y} hx hy ↦ by
    rw [add_comm]; exact hadd_pos_nn hy hx
  have haq : 0 < (a * q).orderTop := (hadd_nn_pos ha hq).trans_le orderTop_add_le_mul
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  obtain ⟨Lβ, hLβ⟩ := hβ_ord
  obtain ⟨Lα, hLα⟩ := hα_ord
  have hterm_ge : ∀ (f : ℕ → K⸨X⸩) (L : ℤ) (_ : ∀ n, (L : WithTop ℤ) ≤ (f n).orderTop) (n : ℕ),
      ((((n ^ 2 : ℕ) : ℤ) + L : ℤ) : WithTop ℤ) ≤ (a ^ n * q ^ (n ^ 2) * f n).orderTop :=
    fun f L hL n ↦ by
      have ha_n : (0 : WithTop ℤ) ≤ (a ^ n).orderTop :=
        (nsmul_nonneg ha n).trans orderTop_nsmul_le_orderTop_pow
      have hq_n2 : (((n ^ 2 : ℕ) : ℤ) : WithTop ℤ) ≤ (q ^ (n ^ 2)).orderTop :=
        calc (((n ^ 2 : ℕ) : ℤ) : WithTop ℤ) = (n ^ 2) • ((1 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
          _ ≤ (n ^ 2) • q.orderTop := by
              gcongr; rw [← order_eq_orderTop_of_ne_zero hq0, WithTop.coe_le_coe]; exact hqo
          _ ≤ (q ^ (n ^ 2)).orderTop := orderTop_nsmul_le_orderTop_pow
      calc ((((n ^ 2 : ℕ) : ℤ) + L : ℤ) : WithTop ℤ)
          = (0 : WithTop ℤ) + (((n ^ 2 : ℕ) : ℤ) : WithTop ℤ) + (L : WithTop ℤ) := by
            rw [zero_add, WithTop.coe_add]
        _ ≤ (a ^ n).orderTop + (q ^ (n ^ 2)).orderTop + (f n).orderTop :=
            add_le_add (add_le_add ha_n hq_n2) (hL n)
        _ ≤ _ := (add_le_add orderTop_add_le_mul le_rfl).trans orderTop_add_le_mul
  have hpoch_unit_ord : ∀ (c : K⸨X⸩) (hc : 0 < c.orderTop) (m : ℕ),
      (TauCeti.qPochhammer c q m).orderTop = 0 ∧
        ((TauCeti.qPochhammer c q m)⁻¹).orderTop = 0 := by
    intro c hc m
    have hsub : 0 < (TauCeti.qPochhammer c q m - 1).orderTop := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [TauCeti.qPochhammer_succ, show TauCeti.qPochhammer c q k * (1 - c * q ^ k) - 1 =
          (TauCeti.qPochhammer c q k - 1) - (TauCeti.qPochhammer c q k) * (c * q ^ k) by ring]
        have hqk : 0 ≤ (q ^ k).orderTop :=
          (nsmul_nonneg hq.le k).trans orderTop_nsmul_le_orderTop_pow
        have hck : 0 < (c * q ^ k).orderTop := (hadd_pos_nn hc hqk).trans_le orderTop_add_le_mul
        have hP_nn : 0 ≤ (TauCeti.qPochhammer c q k).orderTop := by
          rw [((HahnSeries.orderTop_self_sub_one_pos_iff (TauCeti.qPochhammer c q k)).mp ih).1]
        have hm2 : 0 < (-(TauCeti.qPochhammer c q k * (c * q ^ k))).orderTop := by
          rw [orderTop_neg]; exact (hadd_nn_pos hP_nn hck).trans_le orderTop_add_le_mul
        rw [sub_eq_add_neg]
        exact lt_of_lt_of_le (lt_min ih hm2) min_orderTop_le_orderTop_add
    have h0 := ((HahnSeries.orderTop_self_sub_one_pos_iff _).mp hsub).1
    have hne : TauCeti.qPochhammer c q m ≠ 0 := by
      intro hz; rw [hz, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
    refine ⟨h0, ?_⟩
    have hmul : (TauCeti.qPochhammer c q m).orderTop + ((TauCeti.qPochhammer c q m)⁻¹).orderTop =
        ((1 : K⸨X⸩)).orderTop := by rw [← orderTop_mul, mul_inv_cancel₀ hne]
    rw [h0, zero_add, orderTop_one] at hmul; exact hmul
  have hpoch_diff_ord : ∀ (c : K⸨X⸩) (hc : 0 < c.orderTop) (k m : ℕ) (_ : k ≤ m),
      (((k : ℕ) : ℤ) : WithTop ℤ) ≤
        (TauCeti.qPochhammer c q m - TauCeti.qPochhammer c q k).orderTop := by
    intro c hc k m hkm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [TauCeti.qPochhammer_add, ← mul_sub_one]
    have hP0 := (hpoch_unit_ord c hc k).1
    have hck : (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (c * q ^ k).orderTop := by
      have hqk : (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (q ^ k).orderTop :=
        calc (((k : ℕ) : ℤ) : WithTop ℤ) = k • ((1 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
          _ ≤ k • q.orderTop := by
              gcongr; rw [← order_eq_orderTop_of_ne_zero hq0, WithTop.coe_le_coe]; exact hqo
          _ ≤ (q ^ k).orderTop := orderTop_nsmul_le_orderTop_pow
      rw [← zero_add (((k : ℕ) : ℤ) : WithTop ℤ)]
      exact (add_le_add hc.le hqk).trans orderTop_add_le_mul
    have htail : ∀ t : ℕ, (((k : ℕ) : ℤ) : WithTop ℤ) ≤
        (TauCeti.qPochhammer (c * q ^ k) q t - 1).orderTop := fun t ↦ by
      induction t with
      | zero => simp
      | succ s ih =>
        rw [TauCeti.qPochhammer_succ,
          show TauCeti.qPochhammer (c * q ^ k) q s * (1 - c * q ^ k * q ^ s) - 1 =
            (TauCeti.qPochhammer (c * q ^ k) q s - 1) -
              TauCeti.qPochhammer (c * q ^ k) q s * (c * q ^ k) * q ^ s by ring]
        have hP_nn : 0 ≤ (TauCeti.qPochhammer (c * q ^ k) q s).orderTop := by
          have hc_pos : 0 < (c * q ^ k).orderTop :=
            (hadd_pos_nn hc ((nsmul_nonneg hq.le k).trans
              orderTop_nsmul_le_orderTop_pow)).trans_le orderTop_add_le_mul
          rw [(hpoch_unit_ord (c * q ^ k) hc_pos s).1]
        have hqs : 0 ≤ (q ^ s).orderTop :=
          (nsmul_nonneg hq.le s).trans orderTop_nsmul_le_orderTop_pow
        have hm2 : (((k : ℕ) : ℤ) : WithTop ℤ) ≤
            (-(TauCeti.qPochhammer (c * q ^ k) q s * (c * q ^ k) * q ^ s)).orderTop := by
          rw [orderTop_neg]
          calc (((k : ℕ) : ℤ) : WithTop ℤ)
              = 0 + (((k : ℕ) : ℤ) : WithTop ℤ) + 0 := by simp
            _ ≤ (TauCeti.qPochhammer (c * q ^ k) q s).orderTop + (c * q ^ k).orderTop +
                  (q ^ s).orderTop := add_le_add (add_le_add hP_nn hck) hqs
            _ ≤ _ := (add_le_add orderTop_add_le_mul le_rfl).trans orderTop_add_le_mul
        rw [sub_eq_add_neg]
        exact le_trans (le_min ih hm2) min_orderTop_le_orderTop_add
    rw [← zero_add (((k : ℕ) : ℤ) : WithTop ℤ), ← hP0]
    exact (add_le_add le_rfl (htail r)).trans orderTop_add_le_mul
  have hsum_ord : ∀ (s : Finset ℕ) (g : ℕ → K⸨X⸩) (B : ℤ),
      (∀ k ∈ s, (B : WithTop ℤ) ≤ (g k).orderTop) →
      (B : WithTop ℤ) ≤ (∑ k ∈ s, g k).orderTop := by
    intro s g B hs; induction s using Finset.cons_induction with
    | empty => simp
    | cons x t hx ih =>
      rw [Finset.sum_cons]
      exact le_trans (le_min (hs x (Finset.mem_cons_self x t))
        (ih fun y hy ↦ hs y (Finset.mem_cons_of_mem hy))) min_orderTop_le_orderTop_add
  set L₀ : ℤ := min 0 (min Lβ Lα)
  set M : ℕ := (d + 1 - L₀).toNat + 1
  obtain ⟨B_aq, hB_aq⟩ := orderTop_sub_prod_range_qPochInf (a * q) hq (d + 1 - L₀)
  set N : ℕ := max B_aq (2 * M)
  have hN_aq : B_aq ≤ N := le_max_left _ _
  have hN_M : 2 * M ≤ N := le_max_right _ _
  have hstepN := h.weakBaileyStep_apply N (hq_ne N) (ha_ne (2 * N))
  rw [weakBaileyStepBeta_def] at hstepN
  have hmulN := congrArg (fun x ↦ TauCeti.qPochhammer (a * q) q N *
    TauCeti.qPochhammer q q N * x) hstepN
  have hLHS_fin : TauCeti.qPochhammer (a * q) q N * TauCeti.qPochhammer q q N *
      (∑ j ∈ Finset.range (N + 1), a ^ j * q ^ (j ^ 2) * β j / TauCeti.qPochhammer q q (N - j)) =
      TauCeti.qPochhammer (a * q) q N *
        ∑ j ∈ Finset.range (N + 1),
          (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j := by
    rw [mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      change TauCeti.qPochhammer q q N * (Fβ j / TauCeti.qPochhammer q q (N - j)) = _; ring
  have hRHS_fin : TauCeti.qPochhammer (a * q) q N * TauCeti.qPochhammer q q N *
      (∑ r ∈ Finset.range (N + 1), weakBaileyStepAlpha a q α r /
        (TauCeti.qPochhammer (a * q) q (N + r) * TauCeti.qPochhammer q q (N - r))) =
      ∑ r ∈ Finset.range (N + 1),
        ((TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)) *
          (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r))) * Fα r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [weakBaileyStepAlpha_def]
    change TauCeti.qPochhammer (a * q) q N * TauCeti.qPochhammer q q N *
      (Fα r / (TauCeti.qPochhammer (a * q) q (N + r) * TauCeti.qPochhammer q q (N - r))) = _; ring
  rw [hLHS_fin, hRHS_fin] at hmulN
  have hratio_ord : ∀ (c : K⸨X⸩) (hc : 0 < c.orderTop) (m₁ m₂ : ℕ),
      M ≤ m₁ → M ≤ m₂ → TauCeti.qPochhammer c q m₂ ≠ 0 →
      (((M : ℕ) : ℤ) : WithTop ℤ) ≤
        (TauCeti.qPochhammer c q m₁ / TauCeti.qPochhammer c q m₂ - 1).orderTop := by
    intro c hc m₁ m₂ hm₁ hm₂ hne₂
    rw [div_sub_one hne₂, div_eq_mul_inv]
    have hdiff : (((M : ℕ) : ℤ) : WithTop ℤ) ≤
        (TauCeti.qPochhammer c q m₁ - TauCeti.qPochhammer c q m₂).orderTop := by
      rw [show TauCeti.qPochhammer c q m₁ - TauCeti.qPochhammer c q m₂ =
        (TauCeti.qPochhammer c q m₁ - TauCeti.qPochhammer c q M) -
          (TauCeti.qPochhammer c q m₂ - TauCeti.qPochhammer c q M) by ring, sub_eq_add_neg]
      have h1 := hpoch_diff_ord c hc M m₁ hm₁
      have h2 : (((M : ℕ) : ℤ) : WithTop ℤ) ≤
          (-(TauCeti.qPochhammer c q m₂ - TauCeti.qPochhammer c q M)).orderTop := by
        rw [orderTop_neg]; exact hpoch_diff_ord c hc M m₂ hm₂
      exact le_trans (le_min h1 h2) min_orderTop_le_orderTop_add
    rw [← add_zero (((M : ℕ) : ℤ) : WithTop ℤ), ← (hpoch_unit_ord c hc m₂).2]
    exact (add_le_add hdiff le_rfl).trans orderTop_add_le_mul
  have hratio_nn : ∀ (c : K⸨X⸩) (hc : 0 < c.orderTop) (m₁ m₂ : ℕ),
      (0 : WithTop ℤ) ≤ (TauCeti.qPochhammer c q m₁ / TauCeti.qPochhammer c q m₂).orderTop := by
    intro c hc m₁ m₂
    rw [div_eq_mul_inv, orderTop_mul, (hpoch_unit_ord c hc m₁).1, (hpoch_unit_ord c hc m₂).2,
      add_zero]
  have hM_ge : d + 1 ≤ ((M : ℕ) : ℤ) + L₀ := by
    have h1 : d + 1 - L₀ ≤ ((d + 1 - L₀).toNat : ℤ) := by omega
    have h2 : ((M : ℕ) : ℤ) = ((d + 1 - L₀).toNat : ℤ) + 1 := by simp [M]
    linarith
  have hL0_β : L₀ ≤ Lβ := (min_le_right _ _).trans (min_le_left _ _)
  have hL0_α : L₀ ≤ Lα := (min_le_right _ _).trans (min_le_right _ _)
  have hFβ_ord : ∀ n : ℕ, (L₀ : WithTop ℤ) ≤ (Fβ n).orderTop := fun n ↦
    (WithTop.coe_le_coe.mpr (by
      have : (0 : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _; linarith)).trans
      (hterm_ge β Lβ hLβ n)
  have hFα_ord : ∀ r : ℕ, (L₀ : WithTop ℤ) ≤ (Fα r).orderTop := fun r ↦
    (WithTop.coe_le_coe.mpr (by
      have : (0 : ℤ) ≤ ((r ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _; linarith)).trans
      (hterm_ge α Lα hLα r)
  have hFβ_tail : ∀ n : ℕ, M ≤ n → ((d + 1 : ℤ) : WithTop ℤ) ≤ (Fβ n).orderTop := fun n hn ↦
    (WithTop.coe_le_coe.mpr (by
      have hsq : M ≤ n ^ 2 := by nlinarith
      have hsqZ : ((M : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hsq; linarith)).trans
      (hterm_ge β Lβ hLβ n)
  have hFα_tail : ∀ r : ℕ, M ≤ r → ((d + 1 : ℤ) : WithTop ℤ) ≤ (Fα r).orderTop := fun r hr ↦
    (WithTop.coe_le_coe.mpr (by
      have hsq : M ≤ r ^ 2 := by nlinarith
      have hsqZ : ((M : ℕ) : ℤ) ≤ ((r ^ 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hsq; linarith)).trans
      (hterm_ge α Lα hLα r)
  have hFβ_hsum_ord : (L₀ : WithTop ℤ) ≤ Fβ.hsum.orderTop := by
    rw [le_orderTop_iff_forall]; intro g hg
    rw [HahnSeries.SummableFamily.coeff_hsum]
    exact finsum_eq_zero_of_forall_eq_zero fun n ↦
      coeff_eq_zero_of_lt_orderTop (hg.trans_le (hFβ_ord n))
  have hFβ_trunc : ((d + 1 : ℤ) : WithTop ℤ) ≤
      (Fβ.hsum - ∑ j ∈ Finset.range (N + 1), Fβ j).orderTop := by
    rw [le_orderTop_iff_forall]; intro g hg
    have hg_lt : g < d + 1 := WithTop.coe_lt_coe.mp hg
    rw [coeff_sub, HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_sum, sub_eq_zero]
    exact finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      simp only [Function.mem_support, ne_eq] at hn
      simp only [Finset.mem_coe, Finset.mem_range]; by_contra hge
      exact hn (coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hg_lt).trans_le (hFβ_tail n (by omega))))
  have hFα_trunc : ((d + 1 : ℤ) : WithTop ℤ) ≤
      (Fα.hsum - ∑ r ∈ Finset.range (N + 1), Fα r).orderTop := by
    rw [le_orderTop_iff_forall]; intro g hg
    have hg_lt : g < d + 1 := WithTop.coe_lt_coe.mp hg
    rw [coeff_sub, HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_sum, sub_eq_zero]
    exact finsum_eq_sum_of_support_subset _ fun r hr ↦ by
      simp only [Function.mem_support, ne_eq] at hr
      simp only [Finset.mem_coe, Finset.mem_range]; by_contra hge
      exact hr (coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hg_lt).trans_le (hFα_tail r (by omega))))
  have hP_aq_N0 : (0 : WithTop ℤ) ≤ (TauCeti.qPochhammer (a * q) q N).orderTop := by
    rw [(hpoch_unit_ord (a * q) haq N).1]
  have hLHS_err : ((d + 1 : ℤ) : WithTop ℤ) ≤
      (qPochInf (a * q) q * Fβ.hsum -
        TauCeti.qPochhammer (a * q) q N *
          ∑ j ∈ Finset.range (N + 1),
            (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j).orderTop := by
    rw [show qPochInf (a * q) q * Fβ.hsum -
        TauCeti.qPochhammer (a * q) q N *
          ∑ j ∈ Finset.range (N + 1),
            (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j =
      ((qPochInf (a * q) q - TauCeti.qPochhammer (a * q) q N) * Fβ.hsum +
        TauCeti.qPochhammer (a * q) q N * (Fβ.hsum - ∑ j ∈ Finset.range (N + 1), Fβ j)) +
      TauCeti.qPochhammer (a * q) q N *
        ∑ j ∈ Finset.range (N + 1),
          (1 - TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j by
      have hsub_sum : ∑ j ∈ Finset.range (N + 1),
          (1 - TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j =
        ∑ j ∈ Finset.range (N + 1), Fβ j -
          ∑ j ∈ Finset.range (N + 1),
            (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_sum]; ring]
    have e1 : ((d + 1 : ℤ) : WithTop ℤ) ≤
        ((qPochInf (a * q) q - TauCeti.qPochhammer (a * q) q N) * Fβ.hsum).orderTop :=
      calc ((d + 1 : ℤ) : WithTop ℤ) = ((d + 1 - L₀ : ℤ) : WithTop ℤ) + (L₀ : WithTop ℤ) := by
            rw [← WithTop.coe_add]; congr 1; ring
        _ ≤ _ := (add_le_add (hB_aq N hN_aq) hFβ_hsum_ord).trans orderTop_add_le_mul
    have e2 : ((d + 1 : ℤ) : WithTop ℤ) ≤
        (TauCeti.qPochhammer (a * q) q N * (Fβ.hsum - ∑ j ∈ Finset.range (N + 1), Fβ j)).orderTop :=
      by rw [← zero_add ((d + 1 : ℤ) : WithTop ℤ)]
         exact (add_le_add hP_aq_N0 hFβ_trunc).trans orderTop_add_le_mul
    have e3 : ((d + 1 : ℤ) : WithTop ℤ) ≤
        (TauCeti.qPochhammer (a * q) q N * ∑ j ∈ Finset.range (N + 1),
          (1 - TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)) * Fβ j).orderTop := by
      rw [← zero_add ((d + 1 : ℤ) : WithTop ℤ)]
      refine (add_le_add hP_aq_N0 (hsum_ord _ _ (d + 1) fun j hj ↦ ?_)).trans orderTop_add_le_mul
      by_cases hjM : j < M
      · have hrat' : (((M : ℕ) : ℤ) : WithTop ℤ) ≤
            (1 - TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)).orderTop := by
          rw [← neg_sub, orderTop_neg]
          exact hratio_ord q hq N (N - j) (by omega) (by omega) (hq_ne (N - j))
        calc ((d + 1 : ℤ) : WithTop ℤ) ≤ ((((M : ℕ) : ℤ) + L₀ : ℤ) : WithTop ℤ) :=
              WithTop.coe_le_coe.mpr hM_ge
          _ = (((M : ℕ) : ℤ) : WithTop ℤ) + (L₀ : WithTop ℤ) := WithTop.coe_add _ _
          _ ≤ _ := (add_le_add hrat' (hFβ_ord j)).trans orderTop_add_le_mul
      · have hnn : (0 : WithTop ℤ) ≤
            (1 - TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - j)).orderTop := by
          have hrn := hratio_nn q hq N (N - j)
          rw [sub_eq_add_neg]
          exact le_trans (le_min (by simp) (by rwa [orderTop_neg])) min_orderTop_le_orderTop_add
        rw [← zero_add ((d + 1 : ℤ) : WithTop ℤ)]
        exact (add_le_add hnn (hFβ_tail j (Nat.le_of_not_lt hjM))).trans orderTop_add_le_mul
    exact le_trans (le_min (le_trans (le_min e1 e2) min_orderTop_le_orderTop_add) e3)
      min_orderTop_le_orderTop_add
  have hRHS_err : ((d + 1 : ℤ) : WithTop ℤ) ≤
      (Fα.hsum - ∑ r ∈ Finset.range (N + 1),
        ((TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)) *
          (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r))) * Fα r).orderTop := by
    rw [show Fα.hsum - ∑ r ∈ Finset.range (N + 1),
        ((TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)) *
          (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r))) * Fα r =
      (Fα.hsum - ∑ r ∈ Finset.range (N + 1), Fα r) +
      ∑ r ∈ Finset.range (N + 1),
        (1 - (TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)) *
          (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r))) * Fα r by
      have hsub_sum : ∑ r ∈ Finset.range (N + 1),
          (1 - (TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)) *
            (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r))) * Fα r =
        ∑ r ∈ Finset.range (N + 1), Fα r -
          ∑ r ∈ Finset.range (N + 1),
            ((TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)) *
              (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r))) * Fα r := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsub_sum]; ring]
    refine le_trans (le_min hFα_trunc (hsum_ord _ _ (d + 1) fun r hr ↦ ?_))
      min_orderTop_le_orderTop_add
    set u := TauCeti.qPochhammer (a * q) q N / TauCeti.qPochhammer (a * q) q (N + r)
    set v := TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - r)
    have hu_nn : (0 : WithTop ℤ) ≤ u.orderTop := hratio_nn (a * q) haq N (N + r)
    have hv_nn : (0 : WithTop ℤ) ≤ v.orderTop := hratio_nn q hq N (N - r)
    by_cases hrM : r < M
    · have h1u : (((M : ℕ) : ℤ) : WithTop ℤ) ≤ (1 - u).orderTop := by
        rw [← neg_sub, orderTop_neg]
        exact hratio_ord (a * q) haq N (N + r) (by omega) (by omega) (ha_ne (N + r))
      have h1v : (((M : ℕ) : ℤ) : WithTop ℤ) ≤ (1 - v).orderTop := by
        rw [← neg_sub, orderTop_neg]
        exact hratio_ord q hq N (N - r) (by omega) (by omega) (hq_ne (N - r))
      have h1uv : (((M : ℕ) : ℤ) : WithTop ℤ) ≤ (1 - u * v).orderTop := by
        rw [show 1 - u * v = (1 - u) + u * (1 - v) by ring]
        refine le_trans (le_min h1u ?_) min_orderTop_le_orderTop_add
        rw [← zero_add (((M : ℕ) : ℤ) : WithTop ℤ)]
        exact (add_le_add hu_nn h1v).trans orderTop_add_le_mul
      calc ((d + 1 : ℤ) : WithTop ℤ) ≤ ((((M : ℕ) : ℤ) + L₀ : ℤ) : WithTop ℤ) :=
            WithTop.coe_le_coe.mpr hM_ge
        _ = (((M : ℕ) : ℤ) : WithTop ℤ) + (L₀ : WithTop ℤ) := WithTop.coe_add _ _
        _ ≤ _ := (add_le_add h1uv (hFα_ord r)).trans orderTop_add_le_mul
    · have hnn : (0 : WithTop ℤ) ≤ (1 - u * v).orderTop := by
        have huv : (0 : WithTop ℤ) ≤ (u * v).orderTop :=
          (add_nonneg hu_nn hv_nn).trans orderTop_add_le_mul
        rw [sub_eq_add_neg]
        exact le_trans (le_min (by simp) (by rwa [orderTop_neg])) min_orderTop_le_orderTop_add
      rw [← zero_add ((d + 1 : ℤ) : WithTop ℤ)]
      exact (add_le_add hnn (hFα_tail r (Nat.le_of_not_lt hrM))).trans orderTop_add_le_mul
  have h1 := coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hLHS_err)
  have h2 := coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hRHS_err)
  rw [coeff_sub, sub_eq_zero] at h1 h2
  rw [h1, hmulN, ← h2]

end FormalWeakBailey

/-! ### Part 4: Concrete Rational Laurent Series Witnesses -/

section Witnesses

/-- Active-hypothesis witness for `QCalculus.IsBaileyPair.weakBailey_hsum` on `ℚ⸨X⸩` using the
unit Bailey pair at `(a, q) = (1, X)`, certifying Euler's Durfee-square identity
`(X; X)_\infty \sum_{n=0}^{\infty} X^{n^2} / (X; X)_n^2 = 1`. -/
theorem weakBailey_hsum_rat_witness :
    ∃ (Fβ Fα : HahnSeries.SummableFamily ℤ ℚ ℕ),
      (∀ n : ℕ, Fβ n = (HahnSeries.single 1 (1 : ℚ)) ^ (n ^ 2) *
        unitBaileyBeta (1 : ℚ⸨X⸩) (HahnSeries.single 1 (1 : ℚ)) n) ∧
      (∀ r : ℕ, Fα r = (HahnSeries.single 1 (1 : ℚ)) ^ (r ^ 2) *
        (unitBaileyAlpha (F := ℚ⸨X⸩) r)) ∧
      LaurentSeries.qPochInf (HahnSeries.single 1 (1 : ℚ)) (HahnSeries.single 1 (1 : ℚ)) *
        Fβ.hsum = Fα.hsum := by
  set q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
  have hq : 0 < q.orderTop := by simp [q]
  have hne : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 := fun m ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ hk
    have hpow : q * q ^ k = HahnSeries.single ((k + 1 : ℕ) : ℤ) (1 : ℚ) := by
      simp [q, add_comm]
    rw [hpow] at hk
    have h0 := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0) hk
    simp only [HahnSeries.coeff_single, HahnSeries.coeff_one, ite_true] at h0
    rw [ite_eq_right (by omega)] at h0
    norm_num at h0
  have hadd_pos_nn : ∀ {x y : WithTop ℤ}, 0 < x → 0 ≤ y → 0 < x + y := fun {x y} hx hy ↦ by
    cases x with
    | top => simp
    | coe a =>
      cases y with
      | top => simp
      | coe b =>
        rw [← WithTop.coe_add, WithTop.coe_pos]
        rw [WithTop.coe_pos] at hx; rw [WithTop.coe_nonneg] at hy; omega
  have hβ_ord : ∃ L : ℤ, ∀ n : ℕ, (L : WithTop ℤ) ≤ (unitBaileyBeta (1 : ℚ⸨X⸩) q n).orderTop := by
    refine ⟨0, fun n ↦ ?_⟩
    rw [unitBaileyBeta_def, one_mul]
    have hsub : 0 < (TauCeti.qPochhammer q q n - 1).orderTop := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [TauCeti.qPochhammer_succ, show TauCeti.qPochhammer q q k * (1 - q * q ^ k) - 1 =
          (TauCeti.qPochhammer q q k - 1) - TauCeti.qPochhammer q q k * (q * q ^ k) by ring]
        have hP_nn : 0 ≤ (TauCeti.qPochhammer q q k).orderTop := by
          rw [((HahnSeries.orderTop_self_sub_one_pos_iff _).mp ih).1]
        have hqk : 0 < (q * q ^ k).orderTop :=
          (hadd_pos_nn hq ((nsmul_nonneg hq.le k).trans
            orderTop_nsmul_le_orderTop_pow)).trans_le orderTop_add_le_mul
        have hm2 : 0 < (-(TauCeti.qPochhammer q q k * (q * q ^ k))).orderTop := by
          rw [orderTop_neg]
          have hpos : 0 < (TauCeti.qPochhammer q q k).orderTop + (q * q ^ k).orderTop := by
            rw [add_comm]; exact hadd_pos_nn hqk hP_nn
          exact hpos.trans_le orderTop_add_le_mul
        rw [sub_eq_add_neg]
        exact lt_of_lt_of_le (lt_min ih hm2) min_orderTop_le_orderTop_add
    have h0 := ((HahnSeries.orderTop_self_sub_one_pos_iff _).mp hsub).1
    have hinv : ((TauCeti.qPochhammer q q n)⁻¹).orderTop = 0 := by
      have hm : (TauCeti.qPochhammer q q n).orderTop + ((TauCeti.qPochhammer q q n)⁻¹).orderTop =
          ((1 : ℚ⸨X⸩)).orderTop := by rw [← orderTop_mul, mul_inv_cancel₀ (hne n)]
      rw [h0, zero_add, orderTop_one] at hm; exact hm
    rw [mul_inv, orderTop_mul, hinv, add_zero]; rfl
  have hα_ord : ∃ L : ℤ, ∀ r : ℕ, (L : WithTop ℤ) ≤ (unitBaileyAlpha (F := ℚ⸨X⸩) r).orderTop := by
    refine ⟨0, fun r ↦ ?_⟩
    cases r <;> simp [unitBaileyAlpha_def]
  have hwb := (isBaileyPair_unit (1 : ℚ⸨X⸩) q).weakBailey_hsum hq (by simp) hne
    (by simpa using hne) hβ_ord hα_ord
  simpa only [one_pow, one_mul] using hwb

end Witnesses

end QCalculus

