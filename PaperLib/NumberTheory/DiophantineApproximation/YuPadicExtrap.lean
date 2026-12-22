/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLattice
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicSiegel

/-!
# Auxiliary $v$-Adic Series and Baker–Schwarz Extrapolation

This module provides the analytic side of the extrapolation loop for Kunrui Yu's $p$-adic linear
forms in logarithms bound:

1. Multinomial factorial expansion `sum_mul_pow_div_factorial` over `multiTupleEq m j`.
2. Auxiliary $v$-adic power series `auxSeries` with decay `HasDecay v _ (yuRho p e) (2 * L₀ * ρ)`.
3. Exponential approximation error `orderGe_padicExp_sum_w_sub_zpow` and exact Taylor shift
   decomposition `coeff_shiftSeries_auxSeries_eq`.
4. Forward and backward bridges (`orderGe_coeff_shiftSeries_auxSeries_of_vanish`,
   `auxPsi_eq_zero_of_orderGe_shiftSeries`) and `K`-round Schwarz extrapolation
   (`extrapolation_auxPsi_eq_zero`).
-/

public section

open IsDedekindDomain BigOperators
open scoped NumberField

namespace NumberField.YuPadic

section Multinomial

/-- Finite set of tuples `σ : Fin m → ℕ` summing to `j`. -/
def multiTupleEq (m j : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (j + 1)).filter fun σ ↦ (∑ a, σ a) = j

theorem mem_multiTupleEq {m j : ℕ} {σ : Fin m → ℕ} :
    σ ∈ multiTupleEq m j ↔ (∑ a, σ a) = j := by
  simp only [multiTupleEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h a
  have hle : σ a ≤ ∑ b : Fin m, σ b :=
    Finset.single_le_sum (f := σ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  omega

/-- Multinomial factorial expansion of `(∑ a, w a * η a)^j / j!` over any characteristic-zero
field. -/
theorem sum_mul_pow_div_factorial {F : Type*} [Field F] [CharZero F]
    (m j : ℕ) (w η : Fin m → F) :
    (∑ a : Fin m, w a * η a) ^ j / (j.factorial : F) =
      ∑ σ ∈ multiTupleEq m j,
        (∏ a : Fin m, w a ^ σ a) * (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : F)) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      have huniv : multiTupleEq 0 0 = {Fin.elim0} := by
        ext σ
        simp only [mem_multiTupleEq, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
          true_iff]
        exact Subsingleton.elim σ Fin.elim0
      simp [huniv]
    | succ j =>
      have hempty : multiTupleEq 0 (j + 1) = ∅ := by
        ext σ; simp [mem_multiTupleEq]
      simp [hempty, zero_pow (Nat.succ_ne_zero j)]
  | succ m ih =>
    rw [Fin.sum_univ_succ, add_pow, Finset.sum_div]
    have hbinom : ∀ k ∈ Finset.range (j + 1),
        (w 0 * η 0) ^ k * (∑ a : Fin m, w a.succ * η a.succ) ^ (j - k) * (j.choose k : F) /
            (j.factorial : F) =
          (w 0 ^ k * (η 0 ^ k / (k.factorial : F))) *
            ((∑ a : Fin m, w a.succ * η a.succ) ^ (j - k) / ((j - k).factorial : F)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : (j.choose k : F) * (k.factorial : F) * ((j - k).factorial : F) =
          (j.factorial : F) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
      have hjf : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hkf : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hjkf : ((j - k).factorial : F) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - k))
      rw [mul_pow]
      field_simp [hjf, hkf, hjkf]
      linear_combination (w 0 ^ k * η 0 ^ k *
        (∑ a : Fin m, w a.succ * η a.succ) ^ (j - k)) * hch
    rw [Finset.sum_congr rfl hbinom]
    simp_rw [ih _ (fun a ↦ w a.succ) (fun a ↦ η a.succ), Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2)
      (fun σ ↦ ⟨σ 0, fun a ↦ σ a.succ⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, σ'⟩ hp
      rw [Finset.mem_sigma, Finset.mem_range, mem_multiTupleEq] at hp
      dsimp only at hp
      rw [mem_multiTupleEq, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro σ hσ
      rw [mem_multiTupleEq, Fin.sum_univ_succ] at hσ
      rw [Finset.mem_sigma, Finset.mem_range, mem_multiTupleEq]
      dsimp only
      omega
    · rintro ⟨k, σ'⟩ _
      ext
      · simp
      · simp
    · intro σ _
      exact Fin.cons_self_tail σ
    · rintro ⟨k, σ'⟩ _
      dsimp only
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

end Multinomial

section AuxSeriesAndExtrapolation

variable {K : Type*} [Field K] [NumberField K]

/-- Auxiliary $v$-adic power series
`F_τ(z) = ∑_{ℓ,x} p_{ℓ,x} (∏_a C(w_a(x), τ_a)) P_ℓ(z) exp((∑_a w_a(x) η_a) z)`. -/
noncomputable def auxSeries {n m L₀ : ℕ} (v : HeightOneSpectrum (𝓞 K))
    (kF : ℕ) (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (ΩFin : Finset (Fin n → ℤ)) (pCoeff : Fin L₀ × ΩFin → ℤ) (τ : Fin m → ℕ) :
    PowerSeries (v.adicCompletion K) :=
  ∑ idx : Fin L₀ × ΩFin,
    PowerSeries.C
      ((pCoeff idx : v.adicCompletion K) *
        ∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) *
      ((((feldmanPoly kF idx.1.val).map (algebraMap ℚ (v.adicCompletion K)) :
          Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) *
        padicExpSeries (∑ a : Fin m, (w a idx.2.val : v.adicCompletion K) * η a))

private theorem orderGe_sum_w_eta {n m : ℕ} (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (hη : ∀ a : Fin m, OrderGe v (η a) (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ))
    (x : Fin n → ℤ) :
    OrderGe v (∑ a : Fin m, (w a x : v.adicCompletion K) * η a)
      (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ) :=
  OrderGe.sum Finset.univ _ _ fun a _ ↦ by
    simpa only [zero_add] using (orderGe_intCast v (w a x)).mul (hη a)

/-- Decay bound `HasDecay v (auxSeries ...) (yuRho p e) (2 * L₀ * yuRho p e)`. -/
theorem hasDecay_auxSeries {n m L₀ : ℕ} (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (kF : ℕ) (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (hη : ∀ a : Fin m, OrderGe v (η a) (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ))
    (ΩFin : Finset (Fin n → ℤ)) (pCoeff : Fin L₀ × ΩFin → ℤ) (τ : Fin m → ℕ) :
    let e := v.asIdeal.ramificationIdx ℤ
    HasDecay v (auxSeries v kF w η ΩFin pCoeff τ)
      (yuRho p e) (2 * (L₀ : ℝ) * yuRho p e) := by
  dsimp only
  set e := v.asIdeal.ramificationIdx ℤ
  refine HasDecay.finset_sum Finset.univ _ fun idx _ ↦ ?_
  have hP := hasDecay_feldmanPoly v hp hv (kF := kF) idx.1.isLt
  have hW : OrderGe v (∑ a : Fin m, (w a idx.2.val : v.adicCompletion K) * η a) (yuR p e : ℝ) :=
    orderGe_sum_w_eta v w η hη idx.2.val
  have hE : HasDecay v
      (padicExpSeries (∑ a : Fin m, (w a idx.2.val : v.adicCompletion K) * η a))
      (yuRho p e) 0 := by
    simpa only [yuRho_eq_sub] using hasDecay_padicExpSeries v hp hv hW
  have hmul : HasDecay v
      ((((feldmanPoly kF idx.1.val).map (algebraMap ℚ (v.adicCompletion K)) :
          Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) *
        padicExpSeries (∑ a : Fin m, (w a idx.2.val : v.adicCompletion K) * η a))
      (yuRho p e) (2 * (L₀ : ℝ) * yuRho p e) := by
    simpa only [add_zero] using hP.mul hE
  have hsc : OrderGe v
      ((pCoeff idx : v.adicCompletion K) *
        ∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) 0 := by
    have hprod : OrderGe v
        (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) 0 := by
      have : (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) =
          ((∏ a : Fin m, intChoose (w a idx.2.val) (τ a) : ℤ) : v.adicCompletion K) := by simp
      rw [this]; exact orderGe_intCast v _
    simpa only [add_zero] using (orderGe_intCast v (pCoeff idx)).mul hprod
  simpa only [sub_zero] using hmul.smul hsc

/-- Exponential approximation error at integer shift `s`:
`ord_v(exp(s * ∑ w_a(x) η_a) - ∏ α_j^{q s x_j}) ≥ ord_v(ε)`. -/
theorem orderGe_padicExp_sum_w_sub_zpow {n m : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (i₀ : Fin n) (ε : v.adicCompletion K) (hε_in : InExpDisk v p ε)
    (hdecomp : ∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
      (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε)
    (x : Λ₀) (s : ℤ) :
    let q := yuQ p (v.asIdeal.ramificationIdx ℤ)
    OrderGe v
      (padicExp v ((s : v.adicCompletion K) *
          (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a)) -
        algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j)))
      (compOrder v ε : ℝ) := by
  dsimp only
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  set u : v.adicCompletion K := algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ x.val j)
  set Lp := padicLogLatticeHom v hp hv hα hΛ₀
  set Wx : v.adicCompletion K := ∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a
  have huxq_in : InExpDisk v p (u ^ q - 1) := (yuQ_pow_props v hp hv hα (hΛ₀ x.property)).2
  have hLp_in : InExpDisk v p (Lp x) := by
    rw [padicLogLatticeHom_apply]
    exact padicLogOneAdd_inExpDisk v hp hv huxq_in
  have hsLp_in : InExpDisk v p ((s : v.adicCompletion K) * Lp x) := hLp_in.mul_intCast hp s
  have hneg_in : InExpDisk v p (((-(s * x.val i₀) : ℤ) : v.adicCompletion K) * ε) :=
    hε_in.mul_intCast hp (-(s * x.val i₀))
  have hsWx_eq : (s : v.adicCompletion K) * Wx =
      (s : v.adicCompletion K) * Lp x + (((-(s * x.val i₀) : ℤ) : v.adicCompletion K) * ε) := by
    have hd := hdecomp x
    change Lp x = Wx + (x.val i₀ : v.adicCompletion K) * ε at hd
    rw [Int.cast_neg, Int.cast_mul, hd]; ring
  have hpow : (∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j)) =
      (∏ j : Fin n, α j ^ x.val j) ^ ((q : ℤ) * s) := by
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_comm ((q : ℤ) * s), zpow_mul]
  have hexp_Lp : padicExp v ((s : v.adicCompletion K) * Lp x) =
      algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j)) := by
    rw [padicExp_zsmul v hp hv hLp_in s, padicLogLatticeHom_apply,
      padicExp_padicLogOneAdd v hp hv huxq_in, add_sub_cancel, hpow, map_zpow₀, zpow_mul,
      zpow_natCast]
  have hdiff : padicExp v ((s : v.adicCompletion K) * Wx) -
      algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j)) =
      algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j)) *
        (padicExp v (((-(s * x.val i₀) : ℤ) : v.adicCompletion K) * ε) - 1) := by
    rw [hsWx_eq, padicExp_add v hp hv hsLp_in hneg_in, hexp_Lp]; ring
  rw [hdiff]
  have hu_ord : OrderGe v
      (algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j))) 0 := by
    have hval1 : v.valuation K (∏ j : Fin n, α j ^ x.val j) = 1 :=
      valuation_prod_zpow_eq_one_of_ker v hα (yuArithLattice_le_ker_localValHom v hα
          (hΛ₀ x.property))
    have hv_eq : Valued.v (algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ x.val j)) =
        v.valuation K (∏ j : Fin n, α j ^ x.val j) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [hpow, map_zpow₀]
    simpa only [Int.cast_zero] using OrderGe.of_int (m := 0) (by
      rw [neg_zero, WithZero.exp_zero, map_zpow₀, hv_eq, hval1, one_zpow])
  have hexp_err : OrderGe v
      (padicExp v (((-(s * x.val i₀) : ℤ) : v.adicCompletion K) * ε) - 1)
      (compOrder v ε : ℝ) := by
    set m : ℤ := -(s * x.val i₀)
    by_cases h0 : (m : v.adicCompletion K) * ε = 0
    · rw [h0, padicExp_zero, sub_self]; exact orderGe_zero v _
    · have hm0 : (m : v.adicCompletion K) ≠ 0 := left_ne_zero_of_mul h0
      have hε0 : ε ≠ 0 := right_ne_zero_of_mul h0
      have hord := (padicExp_sub_one_compOrder v hp hv hneg_in h0).2
      rw [orderGe_iff]
      intro _
      rw [hord, compOrder_mul v hm0 hε0]
      have hm_nn : (0 : ℝ) ≤ (compOrder v (m : v.adicCompletion K) : ℝ) :=
        (orderGe_intCast v m).le_compOrder hm0
      push_cast; linarith
  simpa only [zero_add] using hu_ord.mul hexp_err

/-- Exact decomposition of the `m₀`-th Taylor coefficient of `shiftSeries (auxSeries ... τ) s`:
it equals `d_{kF}^{-m₀} * auxPsi(..., s, m₀, τ)` plus a lower-order linear combination of
`auxPsi(..., s, m₀ - j, κ)` (with `1 ≤ j ≤ m₀` and `(m₀ - j) + ∑ κ ≤ m₀ + ∑ τ`) plus an
error term of $v$-adic order at least `compOrder v ε - m₀ * e * Nat.log p kF`. -/
theorem coeff_shiftSeries_auxSeries_eq {n m L₀ kF : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (hkF : 1 ≤ kF) {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (hη : ∀ a : Fin m, OrderGe v (η a) (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ))
    (i₀ : Fin n) (ε : v.adicCompletion K) (hε_in : InExpDisk v p ε)
    (hdecomp : ∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
      (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε)
    (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    (pCoeff : Fin L₀ × ΩFin → ℤ) (s m₀ : ℕ) (τ : Fin m → ℕ) :
    let e := v.asIdeal.ramificationIdx ℤ
    let q := yuQ p e
    ∃ errShift : v.adicCompletion K,
      OrderGe v errShift ((compOrder v ε : ℝ) - (m₀ : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ)) ∧
      PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ)) =
        (((Nat.lcmUpto kF : v.adicCompletion K) ^ m₀)⁻¹) *
          algebraMap K (v.adicCompletion K) (auxPsi kF q α w ΩFin pCoeff s m₀ τ) +
        (∑ j ∈ Finset.Icc 1 m₀, ∑ σ ∈ multiTupleEq m j,
          ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc (τ a) (τ a + σ a)),
            ((((Nat.lcmUpto kF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
              (∏ a : Fin m, (binomMulPowCoeff (τ a) (σ a) (κ a) : v.adicCompletion K)) *
              (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K))) *
            algebraMap K (v.adicCompletion K) (auxPsi kF q α w ΩFin pCoeff s (m₀ - j) κ)) +
        errShift := by
  dsimp only
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  set dF : ℕ := Nat.lcmUpto kF
  have he : 1 ≤ e := v.asIdeal.ramificationIdx_pos ℤ
  have hrho_pos : 0 < yuRho p e := yuRho_pos hp he
  have hdF_ne : (dF : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos kF).ne'
  let Wx : (Fin n → ℤ) → v.adicCompletion K :=
    fun x ↦ ∑ a : Fin m, (w a x : v.adicCompletion K) * η a
  let P_kv : ℕ → Polynomial (v.adicCompletion K) :=
    fun ℓ ↦ (feldmanPoly kF ℓ).map (algebraMap ℚ (v.adicCompletion K))
  let sc : Fin L₀ × ΩFin → v.adicCompletion K := fun idx ↦
    (pCoeff idx : v.adicCompletion K) *
      ∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)
  let ux : (Fin n → ℤ) → v.adicCompletion K := fun x ↦
    algebraMap K (v.adicCompletion K) (∏ j : Fin n, α j ^ ((q * s : ℤ) * x j))
  let δx : (Fin n → ℤ) → v.adicCompletion K := fun x ↦
    padicExp v ((s : v.adicCompletion K) * Wx x) - ux x
  have hterm_dec : ∀ idx : Fin L₀ × ΩFin,
      HasDecay v (PowerSeries.C (sc idx) *
        ((P_kv idx.1.val : PowerSeries (v.adicCompletion K)) * padicExpSeries (Wx idx.2.val)))
        (yuRho p e) (2 * (L₀ : ℝ) * yuRho p e) := fun idx ↦ by
    have hP := hasDecay_feldmanPoly v hp hv (kF := kF) idx.1.isLt
    have hE : HasDecay v (padicExpSeries (Wx idx.2.val)) (yuRho p e) 0 := by
      simpa only [yuRho_eq_sub] using
        hasDecay_padicExpSeries v hp hv (orderGe_sum_w_eta v w η hη idx.2.val)
    have hsc : OrderGe v (sc idx) 0 := by
      have hprod : OrderGe v
          (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) 0 := by
        have : (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) =
            ((∏ a : Fin m, intChoose (w a idx.2.val) (τ a) : ℤ) : v.adicCompletion K) := by simp
        rw [this]; exact orderGe_intCast v _
      simpa only [add_zero] using (orderGe_intCast v (pCoeff idx)).mul hprod
    simpa only [add_zero, sub_zero] using (hP.mul hE).smul hsc
  have hshift_eq : shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ) =
      ∑ idx : Fin L₀ × ΩFin,
        PowerSeries.C (sc idx * padicExp v ((s : v.adicCompletion K) * Wx idx.2.val)) *
          (((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val) :
              Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) *
            padicExpSeries (Wx idx.2.val)) := by
    rw [auxSeries,
      shiftSeries_finset_sum Finset.univ _ hrho_pos (fun idx _ ↦ hterm_dec idx) (s : ℤ)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hP := hasDecay_feldmanPoly v hp hv (kF := kF) idx.1.isLt
    have hE : HasDecay v (padicExpSeries (Wx idx.2.val)) (yuRho p e) 0 := by
      simpa only [yuRho_eq_sub] using
        hasDecay_padicExpSeries v hp hv (orderGe_sum_w_eta v w η hη idx.2.val)
    rw [shiftSeries_C_mul, shiftSeries_mul hrho_pos hP hE (s : ℤ), shiftSeries_polynomial,
      shiftSeries_padicExpSeries]
    simp only [Int.cast_natCast, sc, P_kv, map_mul]
    ring
  have hcoeff_sum :
      PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ)) =
        ∑ idx : Fin L₀ × ΩFin, sc idx * padicExp v ((s : v.adicCompletion K) * Wx idx.2.val) *
          ∑ j ∈ Finset.range (m₀ + 1),
            (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
              (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K)) := by
    rw [hshift_eq, map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a
          ((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val) :
            Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) *
          PowerSeries.coeff b (padicExpSeries (Wx idx.2.val))),
      ← Finset.sum_range_reflect]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m₀ + 1 - 1 - j = m₀ - j by omega, Nat.sub_sub_self hj_le, Polynomial.coeff_coe,
      coeff_padicExpSeries]
  let errShift : v.adicCompletion K :=
    ∑ idx : Fin L₀ × ΩFin, sc idx * δx idx.2.val *
      ∑ j ∈ Finset.range (m₀ + 1),
        (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
          (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K))
  have herr_ord : OrderGe v errShift
      ((compOrder v ε : ℝ) - (m₀ : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ)) := by
    refine OrderGe.sum Finset.univ _ _ fun idx _ ↦ ?_
    have hsc : OrderGe v (sc idx) 0 := by
      have hprod : OrderGe v
          (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) 0 := by
        have : (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) =
            ((∏ a : Fin m, intChoose (w a idx.2.val) (τ a) : ℤ) : v.adicCompletion K) := by simp
        rw [this]; exact orderGe_intCast v _
      simpa only [add_zero] using (orderGe_intCast v (pCoeff idx)).mul hprod
    have hδ : OrderGe v (δx idx.2.val) (compOrder v ε : ℝ) := by
      have h := orderGe_padicExp_sum_w_sub_zpow v hp hv hα hΛ₀ w η i₀ ε hε_in hdecomp
        ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ (s : ℤ)
      simpa only [δx, Wx, ux, Int.cast_natCast, q] using h
    have hinner : OrderGe v
        (∑ j ∈ Finset.range (m₀ + 1),
          (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
            (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K)))
        (-((m₀ : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ))) := by
      refine OrderGe.sum (Finset.range (m₀ + 1)) _ _ fun j hj ↦ ?_
      have hj_le : j ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := orderGe_taylor_feldmanPoly_coeff v hp hv hkF idx.1.val (s : ℤ) (m₀ - j)
      have h2 : OrderGe v (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K)) 0 := by
        have h' := orderGe_exp_term v hp hv (orderGe_sum_w_eta v w η hη idx.2.val) j
        rw [← yuRho_eq_sub] at h'
        exact h'.mono (mul_nonneg (Nat.cast_nonneg j) hrho_pos.le)
      have h1' : OrderGe v
          ((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j))
          (-((m₀ : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ))) := by
        refine h1.mono ?_
        have hsub : ((m₀ - j : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast Nat.sub_le m₀ j
        have hnn : (0 : ℝ) ≤ (e : ℝ) * (Nat.log p kF : ℝ) := by positivity
        nlinarith
      simpa only [add_zero] using h1'.mul h2
    refine ((hsc.mul hδ).mul hinner).mono (le_of_eq ?_)
    ring
  have htay_cast : ∀ (ℓ r : ℕ),
      (Polynomial.taylor (s : v.adicCompletion K) (P_kv ℓ)).coeff r =
        (((dF : v.adicCompletion K) ^ r)⁻¹) *
          (feldmanShiftInt kF ℓ (s : ℤ) r : v.adicCompletion K) := fun ℓ r ↦ by
    have hq := cast_feldmanShiftInt hkF ℓ (s : ℤ) r
    rw [Int.cast_natCast] at hq
    have hK := congrArg (algebraMap ℚ (v.adicCompletion K)) hq
    simp only [map_intCast, map_mul, map_pow, map_natCast] at hK
    have hmap_tay :
        algebraMap ℚ (v.adicCompletion K)
          ((Polynomial.taylor (s : ℚ) (feldmanPoly kF ℓ)).coeff r) =
        (Polynomial.taylor (s : v.adicCompletion K) (P_kv ℓ)).coeff r := by
      rw [← Polynomial.coeff_map, Polynomial.map_taylor, map_natCast]
    rw [hmap_tay] at hK
    have hpow_ne : (dF : v.adicCompletion K) ^ r ≠ 0 := pow_ne_zero r hdF_ne
    rw [hK, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
  have hsplit_exp : ∀ idx : Fin L₀ × ΩFin,
      padicExp v ((s : v.adicCompletion K) * Wx idx.2.val) = ux idx.2.val + δx idx.2.val :=
          fun idx ↦ by
    simp [δx]
  have hmain_add_err :
      PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ)) =
        (∑ idx : Fin L₀ × ΩFin, sc idx * ux idx.2.val *
          ∑ j ∈ Finset.range (m₀ + 1),
            (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
              (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K))) + errShift := by
    rw [hcoeff_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [hsplit_exp idx]; ring
  have hrange_split : Finset.range (m₀ + 1) = insert 0 (Finset.Icc 1 m₀) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hzero_term :
      (∑ idx : Fin L₀ × ΩFin, sc idx * ux idx.2.val *
        ((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff m₀ *
          (Wx idx.2.val ^ 0 / ((0).factorial : v.adicCompletion K)))) =
      (((dF : v.adicCompletion K) ^ m₀)⁻¹) *
        algebraMap K (v.adicCompletion K) (auxPsi kF q α w ΩFin pCoeff s m₀ τ) := by
    rw [auxPsi_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [htay_cast idx.1.val m₀]
    simp only [sc, ux, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      map_mul, map_intCast, map_prod]
    ring
  have hhigher_term :
      (∑ idx : Fin L₀ × ΩFin, sc idx * ux idx.2.val *
        ∑ j ∈ Finset.Icc 1 m₀,
          (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
            (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K))) =
      ∑ j ∈ Finset.Icc 1 m₀, ∑ σ ∈ multiTupleEq m j,
        ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc (τ a) (τ a + σ a)),
          ((((dF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
            (∏ a : Fin m, (binomMulPowCoeff (τ a) (σ a) (κ a) : v.adicCompletion K)) *
            (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K))) *
          algebraMap K (v.adicCompletion K) (auxPsi kF q α w ΩFin pCoeff s (m₀ - j) κ) := by
    have hswap1 :
        (∑ idx : Fin L₀ × ΩFin, sc idx * ux idx.2.val *
          ∑ j ∈ Finset.Icc 1 m₀,
            (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
              (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K))) =
        ∑ j ∈ Finset.Icc 1 m₀, ∑ idx : Fin L₀ × ΩFin,
          sc idx * ux idx.2.val *
            ((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
              (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K))) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner_idx : ∀ idx : Fin L₀ × ΩFin,
        sc idx * ux idx.2.val *
          ((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
            (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K))) =
        ∑ σ ∈ multiTupleEq m j,
          ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc (τ a) (τ a + σ a)),
            ((((dF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
              (∏ a : Fin m, (binomMulPowCoeff (τ a) (σ a) (κ a) : v.adicCompletion K)) *
              (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K))) *
            ((pCoeff idx : v.adicCompletion K) *
              (feldmanShiftInt kF idx.1.val (s : ℤ) (m₀ - j) : v.adicCompletion K) *
              (∏ a : Fin m, (intChoose (w a idx.2.val) (κ a) : v.adicCompletion K)) *
              ux idx.2.val) := fun idx ↦ by
      rw [htay_cast idx.1.val (m₀ - j),
        sum_mul_pow_div_factorial m j (fun a ↦ (w a idx.2.val : v.adicCompletion K)) η]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hprod_expand :
          (∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) *
              (∏ a : Fin m, (w a idx.2.val : v.adicCompletion K) ^ σ a) =
            ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc (τ a) (τ a + σ a)),
              (∏ a : Fin m, (binomMulPowCoeff (τ a) (σ a) (κ a) : v.adicCompletion K)) *
                (∏ a : Fin m, (intChoose (w a idx.2.val) (κ a) : v.adicCompletion K)) := by
        rw [← Finset.prod_mul_distrib]
        have hfac : ∀ a : Fin m,
            (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K) *
                (w a idx.2.val : v.adicCompletion K) ^ σ a =
              ∑ k ∈ Finset.Icc (τ a) (τ a + σ a),
                (binomMulPowCoeff (τ a) (σ a) k : v.adicCompletion K) *
                  (intChoose (w a idx.2.val) k : v.adicCompletion K) := fun a ↦ by
          have hz := congrArg (Int.cast (R := v.adicCompletion K))
            (pow_mul_intChoose (w a idx.2.val) (τ a) (σ a))
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_natCast] at hz
          rw [mul_comm, hz]
        simp_rw [hfac]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [Finset.prod_mul_distrib]
      have hrearr :
          sc idx * ux idx.2.val *
            ((((dF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
              (feldmanShiftInt kF idx.1.val (s : ℤ) (m₀ - j) : v.adicCompletion K) *
              ((∏ a : Fin m, (w a idx.2.val : v.adicCompletion K) ^ σ a) *
                (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K)))) =
          (((dF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
            (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K)) *
            (pCoeff idx : v.adicCompletion K) *
            (feldmanShiftInt kF idx.1.val (s : ℤ) (m₀ - j) : v.adicCompletion K) *
            ux idx.2.val *
            ((∏ a : Fin m, (intChoose (w a idx.2.val) (τ a) : v.adicCompletion K)) *
              (∏ a : Fin m, (w a idx.2.val : v.adicCompletion K) ^ σ a)) := by
        dsimp only [sc]; ring
      rw [hrearr, hprod_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ by ring
    simp_rw [hinner_idx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [auxPsi_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [ux, map_mul, map_intCast, map_prod]
  refine ⟨errShift, herr_ord, ?_⟩
  rw [hmain_add_err]
  congr 1
  have hsplit : ∀ idx : Fin L₀ × ΩFin,
      sc idx * ux idx.2.val *
        ∑ j ∈ Finset.range (m₀ + 1),
          (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
            (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K)) =
      sc idx * ux idx.2.val *
        ((Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff m₀ *
          (Wx idx.2.val ^ 0 / ((0).factorial : v.adicCompletion K))) +
      sc idx * ux idx.2.val *
        ∑ j ∈ Finset.Icc 1 m₀,
          (Polynomial.taylor (s : v.adicCompletion K) (P_kv idx.1.val)).coeff (m₀ - j) *
            (Wx idx.2.val ^ j / (j.factorial : v.adicCompletion K)) := fun idx ↦ by
    rw [hrange_split, Finset.sum_insert (by simp), Nat.sub_zero, mul_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hzero_term, hhigher_term]

/-- Forward bridge: vanishing of `auxPsi(..., s, m', κ)` for all `m' ≤ m₀` and
`m' + ∑ κ ≤ m₀ + ∑ τ` implies `ord_v(coeff m₀ (shiftSeries (auxSeries ... τ) s)) ≥
compOrder v ε - m₀ * e * log_p kF`. -/
theorem orderGe_coeff_shiftSeries_auxSeries_of_vanish {n m L₀ kF : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (hkF : 1 ≤ kF) {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (hη : ∀ a : Fin m, OrderGe v (η a) (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ))
    (i₀ : Fin n) (ε : v.adicCompletion K) (hε_in : InExpDisk v p ε)
    (hdecomp : ∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
      (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε)
    (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    (pCoeff : Fin L₀ × ΩFin → ℤ) (s m₀ : ℕ) (τ : Fin m → ℕ)
    (hvan : ∀ (m' : ℕ) (κ : Fin m → ℕ), m' ≤ m₀ → m' + ∑ a, κ a ≤ m₀ + ∑ a, τ a →
      auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m' κ = 0) :
    OrderGe v (PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ)))
      ((compOrder v ε : ℝ) -
        (m₀ : ℝ) * (v.asIdeal.ramificationIdx ℤ : ℝ) * (Nat.log p kF : ℝ)) := by
  obtain ⟨errShift, herr_ord, heq⟩ :=
    coeff_shiftSeries_auxSeries_eq v hp hv hkF hα hΛ₀ w η hη i₀ ε hε_in hdecomp
      ΩFin hΩ pCoeff s m₀ τ
  have hmain0 : auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ = 0 :=
    hvan m₀ τ le_rfl le_rfl
  have hhi0 :
      (∑ j ∈ Finset.Icc 1 m₀, ∑ σ ∈ multiTupleEq m j,
        ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc (τ a) (τ a + σ a)),
          ((((Nat.lcmUpto kF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
            (∏ a : Fin m, (binomMulPowCoeff (τ a) (σ a) (κ a) : v.adicCompletion K)) *
            (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K))) *
          algebraMap K (v.adicCompletion K)
            (auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s (m₀ - j) κ)) =
        0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun σ hσ ↦
      Finset.sum_eq_zero fun κ hκ ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [mem_multiTupleEq] at hσ
    rw [Fintype.mem_piFinset] at hκ
    have hκ_sum : ∑ a : Fin m, κ a ≤ (∑ a : Fin m, τ a) + j := by
      calc ∑ a : Fin m, κ a
          ≤ ∑ a : Fin m, (τ a + σ a) := Finset.sum_le_sum fun a _ ↦ (Finset.mem_Icc.mp (hκ a)).2
        _ = (∑ a : Fin m, τ a) + ∑ a : Fin m, σ a := Finset.sum_add_distrib
        _ = (∑ a : Fin m, τ a) + j := by rw [hσ]
    rw [hvan (m₀ - j) κ (Nat.sub_le m₀ j) (by omega), map_zero, mul_zero]
  rw [heq, hmain0, map_zero, mul_zero, hhi0, zero_add, zero_add]
  exact herr_ord

/-- Backward bridge: if every shifted coefficient of `auxSeries ... τ` at `s` has order `≥ B`
for `m₀ + ∑ τ ≤ T` and every nonzero `auxPsi(..., s, m₀, τ)` has local order strictly below
`min B (compOrder v ε - T * e * log_p kF)`, then all such `auxPsi` vanish identically. -/
theorem auxPsi_eq_zero_of_orderGe_shiftSeries {n m L₀ kF : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (hkF : 1 ≤ kF) {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (hη : ∀ a : Fin m, OrderGe v (η a) (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ))
    (i₀ : Fin n) (ε : v.adicCompletion K) (hε_in : InExpDisk v p ε)
    (hdecomp : ∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
      (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε)
    (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    (pCoeff : Fin L₀ × ΩFin → ℤ) (s T : ℕ) (B : ℝ)
    (hshift : ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T →
      OrderGe v (PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ))) B)
    (hlt : ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T →
      auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ ≠ 0 →
      (localOrder v (auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ) : ℝ) <
        min B ((compOrder v ε : ℝ) -
          (T : ℝ) * (v.asIdeal.ramificationIdx ℤ : ℝ) * (Nat.log p kF : ℝ))) :
    ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T →
      auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ = 0 := by
  set e := v.asIdeal.ramificationIdx ℤ
  set q := yuQ p e
  set dF : ℕ := Nat.lcmUpto kF
  have hdF_ne : (dF : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos kF).ne'
  intro m₀
  induction m₀ using Nat.strong_induction_on with
  | _ m₀ ih =>
    intro τ hsum
    obtain ⟨errShift, herr_ord, heq⟩ :=
      coeff_shiftSeries_auxSeries_eq v hp hv hkF hα hΛ₀ w η hη i₀ ε hε_in hdecomp
        ΩFin hΩ pCoeff s m₀ τ
    have hhi0 :
        (∑ j ∈ Finset.Icc 1 m₀, ∑ σ ∈ multiTupleEq m j,
          ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc (τ a) (τ a + σ a)),
            ((((dF : v.adicCompletion K) ^ (m₀ - j))⁻¹) *
              (∏ a : Fin m, (binomMulPowCoeff (τ a) (σ a) (κ a) : v.adicCompletion K)) *
              (∏ a : Fin m, η a ^ σ a / ((σ a).factorial : v.adicCompletion K))) *
            algebraMap K (v.adicCompletion K) (auxPsi kF q α w ΩFin pCoeff s (m₀ - j) κ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun σ hσ ↦
        Finset.sum_eq_zero fun κ hκ ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [mem_multiTupleEq] at hσ
      rw [Fintype.mem_piFinset] at hκ
      have hκ_sum : ∑ a : Fin m, κ a ≤ (∑ a : Fin m, τ a) + j := by
        calc ∑ a : Fin m, κ a
            ≤ ∑ a : Fin m, (τ a + σ a) :=
              Finset.sum_le_sum fun a _ ↦ (Finset.mem_Icc.mp (hκ a)).2
          _ = (∑ a : Fin m, τ a) + ∑ a : Fin m, σ a := Finset.sum_add_distrib
          _ = (∑ a : Fin m, τ a) + j := by rw [hσ]
      rw [ih (m₀ - j) (by omega) κ (by omega), map_zero, mul_zero]
    rw [hhi0, add_zero] at heq
    set ψ := auxPsi kF q α w ΩFin pCoeff s m₀ τ
    set R := min B ((compOrder v ε : ℝ) - (T : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ))
    have hψ_eq : algebraMap K (v.adicCompletion K) ψ =
        ((dF : v.adicCompletion K) ^ m₀) *
          (PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ)) -
            errShift) := by
      have hsub : (((dF : v.adicCompletion K) ^ m₀)⁻¹) * algebraMap K (v.adicCompletion K) ψ =
          PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ)) -
            errShift := by
        rw [heq]; ring
      rw [← hsub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m₀ hdF_ne), one_mul]
    have hψ_ord : OrderGe v (algebraMap K (v.adicCompletion K) ψ) R := by
      rw [hψ_eq]
      have hd_ord : OrderGe v ((dF : v.adicCompletion K) ^ m₀) 0 := by
        simpa only [mul_zero] using (orderGe_natCast v dF).pow m₀
      have h1 : OrderGe v
          (PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ))) R :=
        (hshift m₀ τ hsum).mono (min_le_left _ _)
      have h2 : OrderGe v errShift R := by
        refine herr_ord.mono (le_trans (min_le_right _ _) ?_)
        have hmT : (m₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show m₀ ≤ T by omega)
        have hnn : (0 : ℝ) ≤ (e : ℝ) * (Nat.log p kF : ℝ) := by positivity
        nlinarith
      simpa only [zero_add] using hd_ord.mul (h1.sub h2)
    by_contra hne
    have hmap_ne : algebraMap K (v.adicCompletion K) ψ ≠ 0 := by
      intro h0
      exact hne ((algebraMap K (v.adicCompletion K)).injective (by simpa using h0))
    have hge : R ≤ (localOrder v ψ : ℝ) := by
      have h := hψ_ord.le_compOrder hmap_ne
      rwa [compOrder_algebraMap] at h
    linarith [hlt m₀ τ hsum hne]

/-- `K_steps`-round Baker extrapolation via the approximate $p$-adic Schwarz lemma. -/
theorem extrapolation_auxPsi_eq_zero {n m L₀ kF K_steps : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (hkF : 1 ≤ kF) {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (w : Fin m → (Fin n → ℤ) → ℤ) (η : Fin m → v.adicCompletion K)
    (hη : ∀ a : Fin m, OrderGe v (η a) (yuR p (v.asIdeal.ramificationIdx ℤ) : ℝ))
    (i₀ : Fin n) (ε : v.adicCompletion K) (hε_in : InExpDisk v p ε)
    (hdecomp : ∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
      (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε)
    (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    (pCoeff : Fin L₀ × ΩFin → ℤ)
    (S T M : ℕ → ℕ)
    (hstep : ∀ k < K_steps, T (k + 1) + M k ≤ T k)
    (hinit : ∀ s < S 0, ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T 0 →
      auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ = 0)
    (hbound : ∀ k < K_steps, ∀ s < S (k + 1), ∀ (m₀ : ℕ) (τ : Fin m → ℕ),
      m₀ + ∑ a, τ a ≤ T (k + 1) →
      auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ ≠ 0 →
      let e := v.asIdeal.ramificationIdx ℤ
      (localOrder v
          (auxPsi kF (yuQ p e) α w ΩFin pCoeff s m₀ τ) : ℝ) <
        min ((S k : ℝ) * (M k : ℝ) * yuRho p e - 2 * (L₀ : ℝ) * yuRho p e)
          ((compOrder v ε : ℝ) - (T 0 : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ) -
            (S k : ℝ) * (M k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) -
            (M k : ℝ) * (e : ℝ) * (Nat.log p (S k) : ℝ))) :
    ∀ s < S K_steps, ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T K_steps →
      auxPsi kF (yuQ p (v.asIdeal.ramificationIdx ℤ)) α w ΩFin pCoeff s m₀ τ = 0 := by
  set e := v.asIdeal.ramificationIdx ℤ
  have he : 1 ≤ e := v.asIdeal.ramificationIdx_pos ℤ
  have hrho_pos : 0 < yuRho p e := yuRho_pos hp he
  have hT_le0 : ∀ k ≤ K_steps, T k ≤ T 0 := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have hst := hstep k (by omega)
      have hprev := ih (by omega)
      omega
  suffices hrec : ∀ k ≤ K_steps, ∀ s < S k, ∀ (m₀ : ℕ) (τ : Fin m → ℕ),
      m₀ + ∑ a, τ a ≤ T k →
      auxPsi kF (yuQ p e) α w ΩFin pCoeff s m₀ τ = 0 from hrec K_steps le_rfl
  intro k
  induction k with
  | zero => intro _; exact hinit
  | succ k ih =>
    intro hk s hs
    have hk_lt : k < K_steps := by omega
    have hvan_k := ih (by omega)
    have hstep_k := hstep k hk_lt
    have hTk1_le0 : T (k + 1) ≤ T 0 := hT_le0 (k + 1) hk
    set E₀ : ℝ := (compOrder v ε : ℝ) - (T 0 : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ)
    set B_k : ℝ :=
      min ((S k : ℝ) * (M k : ℝ) * yuRho p e - 2 * (L₀ : ℝ) * yuRho p e)
        (E₀ - (S k : ℝ) * (M k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) -
          (M k : ℝ) * (e : ℝ) * (Nat.log p (S k) : ℝ))
    have hshift_s : ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T (k + 1) →
        OrderGe v
          (PowerSeries.coeff m₀ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s : ℤ))) B_k := by
      intro m₀ τ hsum
      have hF_dec := hasDecay_auxSeries v hp hv kF w η hη ΩFin pCoeff τ
      have happrox : ∀ s₀ < S k, ∀ m₁ < M k,
          OrderGe v
            (PowerSeries.coeff m₁ (shiftSeries (auxSeries v kF w η ΩFin pCoeff τ) (s₀ : ℤ)))
            E₀ := by
        intro s₀ hs₀ m₁ hm₁
        have hord := orderGe_coeff_shiftSeries_auxSeries_of_vanish v hp hv hkF hα hΛ₀ w η hη
          i₀ ε hε_in hdecomp ΩFin hΩ pCoeff s₀ m₁ τ (fun m' κ _ hsum' ↦
            hvan_k s₀ hs₀ m' κ (by omega))
        refine hord.mono ?_
        have hm1_le : (m₁ : ℝ) ≤ (T 0 : ℝ) := by
          have : T k ≤ T 0 := hT_le0 k (by omega)
          exact_mod_cast (show m₁ ≤ T 0 by omega)
        have hnn : (0 : ℝ) ≤ (e : ℝ) * (Nat.log p kF : ℝ) := by positivity
        dsimp only [E₀]; nlinarith
      exact padic_schwarz_approx v hp hv hrho_pos hF_dec (S k) (M k) happrox (s : ℤ) m₀
    refine auxPsi_eq_zero_of_orderGe_shiftSeries v hp hv hkF hα hΛ₀ w η hη i₀ ε hε_in hdecomp
      ΩFin hΩ pCoeff s (T (k + 1)) B_k hshift_s fun m₀ τ hsum hne ↦ ?_
    have hlt_k := hbound k hk_lt s hs m₀ τ hsum hne
    have hmin_eq : min B_k ((compOrder v ε : ℝ) - (T (k + 1) : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ)) =
        B_k := by
      refine min_eq_left (le_trans (min_le_right _ _) ?_)
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hterm1 : (0 : ℝ) ≤ (S k : ℝ) * (M k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) := by positivity
      have hterm2 : (0 : ℝ) ≤ (M k : ℝ) * (e : ℝ) * (Nat.log p (S k) : ℝ) := by positivity
      have hTle : (T (k + 1) : ℝ) ≤ (T 0 : ℝ) := by exact_mod_cast hTk1_le0
      have hnn : (0 : ℝ) ≤ (e : ℝ) * (Nat.log p kF : ℝ) := by positivity
      dsimp only [E₀]; nlinarith
    rw [hmin_eq]
    exact hlt_k

end AuxSeriesAndExtrapolation

end NumberField.YuPadic
