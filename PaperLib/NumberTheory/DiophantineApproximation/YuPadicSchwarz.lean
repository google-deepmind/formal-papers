module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicSeries
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Shifted `p`-Adic Power Series and CRT Hermite Schwarz Lemma

This module builds on `YuPadicSeries` to provide:

1. `HasDecay`, `shiftSeries`, and `padicExpSeries` with multiplicativity (`shiftSeries_mul`),
   exponential shift (`shiftSeries_padicExpSeries`), and polynomial Taylor shift.
2. Direct linear-factor division (`exists_div_X_sub_C`) and exact-zero Schwarz lemma
   (`padic_schwarz_exact`).
3. Approximate-zero `p`-adic Schwarz lemma (`padic_schwarz_approx`) via a CRT Hermite
   interpolating polynomial.
-/

public section

open IsDedekindDomain Filter Topology BigOperators
open scoped NumberField WithZero

namespace NumberField.YuPadic

section ShiftAndSchwarz

variable {K : Type*} [Field K] [NumberField K]

/-- Coefficient decay condition `ord_v(F.coeff k) ≥ k * ρ - C` for a formal power series `F`. -/
def HasDecay (v : HeightOneSpectrum (𝓞 K)) (F : PowerSeries (v.adicCompletion K))
    (ρ C : ℝ) : Prop :=
  ∀ k : ℕ, OrderGe v (PowerSeries.coeff k F) ((k : ℝ) * ρ - C)

/-- Formal Taylor shift `z ↦ F(s + z)` at an integer `s : ℤ`. -/
noncomputable def shiftSeries {v : HeightOneSpectrum (𝓞 K)}
    (F : PowerSeries (v.adicCompletion K)) (s : ℤ) :
    PowerSeries (v.adicCompletion K) :=
  PowerSeries.mk fun m ↦
    ∑' j : ℕ, PowerSeries.coeff (m + j) F *
      (((m + j).choose m : ℕ) : v.adicCompletion K) * (s : v.adicCompletion K) ^ j

/-- Formal exponential power series `∑_k (w^k / k!) X^k`. -/
noncomputable def padicExpSeries {v : HeightOneSpectrum (𝓞 K)} (w : v.adicCompletion K) :
    PowerSeries (v.adicCompletion K) :=
  PowerSeries.mk fun k ↦ w ^ k / (k.factorial : v.adicCompletion K)

@[simp]
theorem coeff_shiftSeries {v : HeightOneSpectrum (𝓞 K)}
    (F : PowerSeries (v.adicCompletion K)) (s : ℤ) (m : ℕ) :
    PowerSeries.coeff m (shiftSeries F s) =
      ∑' j : ℕ, PowerSeries.coeff (m + j) F *
        (((m + j).choose m : ℕ) : v.adicCompletion K) * (s : v.adicCompletion K) ^ j :=
  PowerSeries.coeff_mk m _

@[simp]
theorem coeff_padicExpSeries {v : HeightOneSpectrum (𝓞 K)} (w : v.adicCompletion K) (k : ℕ) :
    PowerSeries.coeff k (padicExpSeries w) = w ^ k / (k.factorial : v.adicCompletion K) :=
  PowerSeries.coeff_mk k _

theorem HasDecay.mono_const {v : HeightOneSpectrum (𝓞 K)}
    {F : PowerSeries (v.adicCompletion K)} {ρ C₁ C₂ : ℝ}
    (h : HasDecay v F ρ C₁) (hle : C₁ ≤ C₂) : HasDecay v F ρ C₂ :=
  fun k ↦ (h k).mono (by linarith)

theorem HasDecay.add {v : HeightOneSpectrum (𝓞 K)}
    {F G : PowerSeries (v.adicCompletion K)} {ρ C : ℝ}
    (hF : HasDecay v F ρ C) (hG : HasDecay v G ρ C) : HasDecay v (F + G) ρ C := by
  intro k
  rw [map_add]
  exact (hF k).add (hG k)

theorem HasDecay.sub {v : HeightOneSpectrum (𝓞 K)}
    {F G : PowerSeries (v.adicCompletion K)} {ρ C : ℝ}
    (hF : HasDecay v F ρ C) (hG : HasDecay v G ρ C) : HasDecay v (F - G) ρ C := by
  intro k
  rw [map_sub]
  exact (hF k).sub (hG k)

theorem HasDecay.smul {v : HeightOneSpectrum (𝓞 K)}
    {F : PowerSeries (v.adicCompletion K)} {a : v.adicCompletion K} {ρ C r : ℝ}
    (ha : OrderGe v a r) (hF : HasDecay v F ρ C) :
    HasDecay v (PowerSeries.C a * F) ρ (C - r) := by
  intro k
  rw [PowerSeries.coeff_C_mul]
  refine (ha.mul (hF k)).mono (le_of_eq ?_)
  ring

theorem HasDecay.mul {v : HeightOneSpectrum (𝓞 K)}
    {F G : PowerSeries (v.adicCompletion K)} {ρ C₁ C₂ : ℝ}
    (hF : HasDecay v F ρ C₁) (hG : HasDecay v G ρ C₂) :
    HasDecay v (F * G) ρ (C₁ + C₂) := by
  intro k
  rw [PowerSeries.coeff_mul]
  refine OrderGe.sum _ _ _ fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  refine ((hF x.1).mul (hG x.2)).mono (le_of_eq ?_)
  have hk : (k : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by exact_mod_cast hx.symm
  rw [hk]; ring

theorem HasDecay.summable_shiftTerm {v : HeightOneSpectrum (𝓞 K)}
    {F : PowerSeries (v.adicCompletion K)} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (s : ℤ) (m : ℕ) :
    Summable fun j : ℕ ↦ PowerSeries.coeff (m + j) F *
      (((m + j).choose m : ℕ) : v.adicCompletion K) * (s : v.adicCompletion K) ^ j := by
  refine summable_of_orderGe_linear v (ρ := ρ) (C := C - (m : ℝ) * ρ) hρ fun j ↦ ?_
  have h1 := hF (m + j)
  have h2 := orderGe_natCast v ((m + j).choose m)
  have h3 := (orderGe_intCast v s).pow j
  refine ((h1.mul h2).mul h3).mono (le_of_eq ?_)
  push_cast; ring

theorem HasDecay.shiftSeries {v : HeightOneSpectrum (𝓞 K)}
    {F : PowerSeries (v.adicCompletion K)} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (s : ℤ) :
    HasDecay v (shiftSeries F s) ρ C := by
  intro m
  rw [coeff_shiftSeries]
  refine OrderGe.tsum (hF.summable_shiftTerm hρ s m) fun j ↦ ?_
  have h1 := hF (m + j)
  have h2 := orderGe_natCast v ((m + j).choose m)
  have h3 := (orderGe_intCast v s).pow j
  refine ((h1.mul h2).mul h3).mono ?_
  have hj : (0 : ℝ) ≤ (j : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg j) hρ.le
  push_cast; linarith

theorem shiftSeries_add {v : HeightOneSpectrum (𝓞 K)}
    {F G : PowerSeries (v.adicCompletion K)} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (hG : HasDecay v G ρ C) (s : ℤ) :
    shiftSeries (F + G) s = shiftSeries F s + shiftSeries G s := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [map_add, coeff_shiftSeries, coeff_shiftSeries, coeff_shiftSeries]
  have h1 := hF.summable_shiftTerm hρ s m
  have h2 := hG.summable_shiftTerm hρ s m
  rw [← h1.tsum_add h2]
  refine tsum_congr fun j ↦ ?_
  rw [map_add]; ring

theorem shiftSeries_sub {v : HeightOneSpectrum (𝓞 K)}
    {F G : PowerSeries (v.adicCompletion K)} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (hG : HasDecay v G ρ C) (s : ℤ) :
    shiftSeries (F - G) s = shiftSeries F s - shiftSeries G s := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [map_sub, coeff_shiftSeries, coeff_shiftSeries, coeff_shiftSeries]
  have h1 := hF.summable_shiftTerm hρ s m
  have h2 := hG.summable_shiftTerm hρ s m
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun j ↦ ?_
  rw [map_sub]; ring

theorem HasDecay.zero (v : HeightOneSpectrum (𝓞 K)) (ρ C : ℝ) : HasDecay v 0 ρ C := by
  intro k
  rw [map_zero]
  exact orderGe_zero v _

theorem HasDecay.finset_sum {ι : Type*} {v : HeightOneSpectrum (𝓞 K)}
    (s : Finset ι) (f : ι → PowerSeries (v.adicCompletion K)) {ρ C : ℝ}
    (hf : ∀ i ∈ s, HasDecay v (f i) ρ C) :
    HasDecay v (∑ i ∈ s, f i) ρ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasDecay.zero v ρ C
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem shiftSeries_zero (v : HeightOneSpectrum (𝓞 K)) (s : ℤ) :
    shiftSeries (0 : PowerSeries (v.adicCompletion K)) s = 0 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_shiftSeries, map_zero]
  simp

theorem shiftSeries_finset_sum {ι : Type*} {v : HeightOneSpectrum (𝓞 K)}
    (t : Finset ι) (f : ι → PowerSeries (v.adicCompletion K)) {ρ C : ℝ} (hρ : 0 < ρ)
    (hf : ∀ i ∈ t, HasDecay v (f i) ρ C) (s : ℤ) :
    shiftSeries (∑ i ∈ t, f i) s = ∑ i ∈ t, shiftSeries (f i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [shiftSeries_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_dec : HasDecay v (f a) ρ C := hf a (Finset.mem_insert_self a t)
    have ht_dec : HasDecay v (∑ i ∈ t, f i) ρ C :=
      HasDecay.finset_sum t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [shiftSeries_add hρ ha_dec ht_dec s, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem shiftSeries_C_mul {v : HeightOneSpectrum (𝓞 K)}
    {F : PowerSeries (v.adicCompletion K)} (a : v.adicCompletion K) (s : ℤ) :
    shiftSeries (PowerSeries.C a * F) s = PowerSeries.C a * shiftSeries F s := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_shiftSeries, coeff_shiftSeries, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [PowerSeries.coeff_C_mul]; ring

theorem shiftSeries_polynomial {v : HeightOneSpectrum (𝓞 K)}
    (P : Polynomial (v.adicCompletion K)) (s : ℤ) :
    shiftSeries (P : PowerSeries (v.adicCompletion K)) s =
      ((Polynomial.taylor (s : v.adicCompletion K) P : Polynomial (v.adicCompletion K)) :
        PowerSeries (v.adicCompletion K)) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_shiftSeries, Polynomial.coeff_coe, Polynomial.taylor_coeff]
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff, add_comm j m]
      ring
    · calc (Polynomial.hasseDeriv m P).natDegree ≤ P.natDegree - m :=
            Polynomial.natDegree_hasseDeriv_le P m
        _ < P.natDegree + 1 := by omega
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hgt : P.natDegree < m + j := by omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

theorem hasDecay_polynomial (v : HeightOneSpectrum (𝓞 K)) (P : Polynomial (v.adicCompletion K))
    (ρ C : ℝ)
    (hP : ∀ k ≤ P.natDegree, OrderGe v (P.coeff k) ((k : ℝ) * ρ - C)) :
    HasDecay v (P : PowerSeries (v.adicCompletion K)) ρ C := by
  intro k
  rw [Polynomial.coeff_coe]
  by_cases hk : k ≤ P.natDegree
  · exact hP k hk
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact orderGe_zero v _

theorem hasDecay_intPolynomial (v : HeightOneSpectrum (𝓞 K))
    (P : Polynomial (v.adicCompletion K)) (ρ : ℝ) (hρ : 0 < ρ)
    (hP : ∀ k, OrderGe v (P.coeff k) 0) :
    HasDecay v (P : PowerSeries (v.adicCompletion K)) ρ ((P.natDegree : ℝ) * ρ) := by
  intro k
  rw [Polynomial.coeff_coe]
  by_cases hk : k ≤ P.natDegree
  · refine (hP k).mono ?_
    have hkR : (k : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hk
    nlinarith
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact orderGe_zero v _

theorem hasDecay_padicExpSeries (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {w : v.adicCompletion K} {r : ℝ}
    (hw : OrderGe v w r) :
    HasDecay v (padicExpSeries w)
      (r - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)) 0 := by
  intro k
  rw [coeff_padicExpSeries, sub_zero]
  exact orderGe_exp_term v hp hv hw k

theorem shiftSeries_padicExpSeries (v : HeightOneSpectrum (𝓞 K)) (w : v.adicCompletion K) (s : ℤ) :
    shiftSeries (padicExpSeries w) s =
      PowerSeries.C (padicExp v ((s : v.adicCompletion K) * w)) * padicExpSeries w := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_shiftSeries, PowerSeries.coeff_C_mul, coeff_padicExpSeries, padicExp_eq_tsum,
    ← tsum_mul_right]
  refine tsum_congr fun j ↦ ?_
  rw [coeff_padicExpSeries]
  have hch : ((m + j).choose m : v.adicCompletion K) * (m.factorial : v.adicCompletion K) *
      (j.factorial : v.adicCompletion K) = ((m + j).factorial : v.adicCompletion K) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m j)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hmf : (m.factorial : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjf : (j.factorial : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmjf : ((m + j).factorial : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
  rw [mul_pow, pow_add]
  field_simp [hmf, hjf, hmjf]
  linear_combination (w ^ m * w ^ j * (s : v.adicCompletion K) ^ j) * hch

/-- Cauchy product for two linearly decaying `v`-adic series, proving product summability directly
via `summable_of_orderGe_cofinite` so typeclass search avoids any `UniformSpace` diamond. -/
private theorem tsum_mul_tsum_eq_tsum_antidiagonal_of_orderGe {v : HeightOneSpectrum (𝓞 K)}
    {f g : ℕ → v.adicCompletion K} {ρ C₁ C₂ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ j, OrderGe v (f j) ((j : ℝ) * ρ - C₁))
    (hg : ∀ j, OrderGe v (g j) ((j : ℝ) * ρ - C₂)) :
    (∑' a : ℕ, f a) * (∑' b : ℕ, g b) =
      ∑' j : ℕ, ∑ t ∈ Finset.antidiagonal j, f t.1 * g t.2 := by
  have h1 : Summable f := summable_of_orderGe_linear v hρ hf
  have h2 : Summable g := summable_of_orderGe_linear v hρ hg
  have hprod : Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 := by
    refine summable_of_orderGe_cofinite v
      (g := fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) * ρ - (C₁ + C₂)) ?_ ?_
    · intro p
      refine ((hf p.1).mul (hg p.2)).mono (le_of_eq ?_)
      push_cast; ring
    · rw [Filter.tendsto_atTop]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt ((M + C₁ + C₂) / ρ)
      rw [Filter.eventually_cofinite]
      refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp ↦ ?_
      simp only [Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.mem_range] at hp ⊢
      by_contra hlt
      apply hp
      have hge : N ≤ p.1 + p.2 := by
        rw [not_and_or, not_lt, not_lt] at hlt
        omega
      have hgeR : (N : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hge
      have hN' : M + C₁ + C₂ < (N : ℝ) * ρ := (div_lt_iff₀ hρ).mp hN
      nlinarith
  rw [h1.tsum_mul_tsum_eq_tsum_sum_range h2 hprod]
  refine tsum_congr fun j ↦ ?_
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f a * g b) j).symm

/-- Multiplicativity of `shiftSeries` for series with positive decay rate `ρ > 0`. -/
theorem shiftSeries_mul {v : HeightOneSpectrum (𝓞 K)}
    {F G : PowerSeries (v.adicCompletion K)} {ρ C₁ C₂ : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C₁) (hG : HasDecay v G ρ C₂) (s : ℤ) :
    shiftSeries (F * G) s = shiftSeries F s * shiftSeries G s := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_shiftSeries, PowerSeries.coeff_mul]
  have hrhs :
      ∑ x ∈ Finset.antidiagonal m,
        PowerSeries.coeff x.1 (shiftSeries F s) * PowerSeries.coeff x.2 (shiftSeries G s) =
      ∑' j : ℕ, ∑ y ∈ Finset.antidiagonal (m + j),
        PowerSeries.coeff y.1 F * PowerSeries.coeff y.2 G *
          (((m + j).choose m : ℕ) : v.adicCompletion K) * (s : v.adicCompletion K) ^ j := by
    have hterm : ∀ x ∈ Finset.antidiagonal m,
        PowerSeries.coeff x.1 (shiftSeries F s) * PowerSeries.coeff x.2 (shiftSeries G s) =
        ∑' j : ℕ, ∑ t ∈ Finset.antidiagonal j,
          (PowerSeries.coeff (x.1 + t.1) F *
              (((x.1 + t.1).choose x.1 : ℕ) : v.adicCompletion K) *
              (s : v.adicCompletion K) ^ t.1) *
            (PowerSeries.coeff (x.2 + t.2) G *
              (((x.2 + t.2).choose x.2 : ℕ) : v.adicCompletion K) *
              (s : v.adicCompletion K) ^ t.2) := by
      intro x _
      rw [coeff_shiftSeries, coeff_shiftSeries]
      refine tsum_mul_tsum_eq_tsum_antidiagonal_of_orderGe hρ
        (C₁ := C₁ - (x.1 : ℝ) * ρ) (C₂ := C₂ - (x.2 : ℝ) * ρ) ?_ ?_
      · intro j
        refine (((hF (x.1 + j)).mul (orderGe_natCast v ((x.1 + j).choose x.1))).mul
          ((orderGe_intCast v s).pow j)).mono (le_of_eq ?_)
        push_cast; ring
      · intro j
        refine (((hG (x.2 + j)).mul (orderGe_natCast v ((x.2 + j).choose x.2))).mul
          ((orderGe_intCast v s).pow j)).mono (le_of_eq ?_)
        push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    have hsum_x : ∀ x ∈ Finset.antidiagonal m,
        Summable fun j : ℕ ↦ ∑ t ∈ Finset.antidiagonal j,
          (PowerSeries.coeff (x.1 + t.1) F *
              (((x.1 + t.1).choose x.1 : ℕ) : v.adicCompletion K) *
              (s : v.adicCompletion K) ^ t.1) *
            (PowerSeries.coeff (x.2 + t.2) G *
              (((x.2 + t.2).choose x.2 : ℕ) : v.adicCompletion K) *
              (s : v.adicCompletion K) ^ t.2) := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      refine summable_of_orderGe_linear v (ρ := ρ)
        (C := C₁ + C₂ - (m : ℝ) * ρ) hρ fun j ↦ ?_
      refine OrderGe.sum _ _ _ fun t ht ↦ ?_
      rw [Finset.mem_antidiagonal] at ht
      have hA := ((hF (x.1 + t.1)).mul (orderGe_natCast v ((x.1 + t.1).choose x.1))).mul
        ((orderGe_intCast v s).pow t.1)
      have hB := ((hG (x.2 + t.2)).mul (orderGe_natCast v ((x.2 + t.2).choose x.2))).mul
        ((orderGe_intCast v s).pow t.2)
      refine (hA.mul hB).mono (le_of_eq ?_)
      have hm : (m : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by exact_mod_cast hx.symm
      have hj : (j : ℝ) = (t.1 : ℝ) + (t.2 : ℝ) := by exact_mod_cast ht.symm
      rw [hm, hj]; push_cast; ring
    rw [← Summable.tsum_finsetSum hsum_x]
    refine tsum_congr fun j ↦ ?_
    -- Double finite sum over `x ∈ antidiagonal m` and `t ∈ antidiagonal j` reindexes to
    -- `y = (x.1 + t.1, x.2 + t.2) ∈ antidiagonal (m + j)` via Chu–Vandermonde.
    have hreidx :
        ∑ x ∈ Finset.antidiagonal m, ∑ t ∈ Finset.antidiagonal j,
          (PowerSeries.coeff (x.1 + t.1) F *
              (((x.1 + t.1).choose x.1 : ℕ) : v.adicCompletion K) *
              (s : v.adicCompletion K) ^ t.1) *
            (PowerSeries.coeff (x.2 + t.2) G *
              (((x.2 + t.2).choose x.2 : ℕ) : v.adicCompletion K) *
              (s : v.adicCompletion K) ^ t.2) =
        ∑ y ∈ Finset.antidiagonal (m + j),
          PowerSeries.coeff y.1 F * PowerSeries.coeff y.2 G *
            (∑ x ∈ Finset.antidiagonal m,
              (((y.1.choose x.1 : ℕ) * (y.2.choose x.2 : ℕ) : ℕ) : v.adicCompletion K)) *
            (s : v.adicCompletion K) ^ j := by
      rw [Finset.sum_sigma']
      have hinner : ∀ y ∈ Finset.antidiagonal (m + j),
          PowerSeries.coeff y.1 F * PowerSeries.coeff y.2 G *
              (∑ x ∈ Finset.antidiagonal m,
                (((y.1.choose x.1 : ℕ) * (y.2.choose x.2 : ℕ) : ℕ) : v.adicCompletion K)) *
              (s : v.adicCompletion K) ^ j =
            ∑ x ∈ (Finset.antidiagonal m).filter (fun x ↦ x.1 ≤ y.1 ∧ x.2 ≤ y.2),
              PowerSeries.coeff y.1 F * PowerSeries.coeff y.2 G *
                (((y.1.choose x.1 : ℕ) * (y.2.choose x.2 : ℕ) : ℕ) : v.adicCompletion K) *
                (s : v.adicCompletion K) ^ j := by
        intro y _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hle
        · rfl
        · rw [not_and_or, not_le, not_le] at hle
          rcases hle with h1 | h2
          · simp [Nat.choose_eq_zero_of_lt h1]
          · simp [Nat.choose_eq_zero_of_lt h2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨(p.1.1 + p.2.1, p.1.2 + p.2.2), p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨x, t⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hp ⊢
        exact ⟨by omega, hp.1, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · rintro ⟨x₁, t₁⟩ hp₁ ⟨x₂, t₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨⟨h1, h2⟩, rfl⟩
        have ht : t₁ = t₂ := Prod.ext (by omega) (by omega)
        subst ht
        rfl
      · rintro ⟨y, x⟩ hyx
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hyx
        refine ⟨⟨x, (y.1 - x.1, y.2 - x.2)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
          exact ⟨hyx.2.1, by omega⟩
        · simp [Nat.add_sub_of_le hyx.2.2.1, Nat.add_sub_of_le hyx.2.2.2]
      · rintro ⟨x, t⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
        have hpow : (s : v.adicCompletion K) ^ t.1 * (s : v.adicCompletion K) ^ t.2 =
            (s : v.adicCompletion K) ^ j := by rw [← pow_add, hp.2]
        push_cast
        calc (PowerSeries.coeff (x.1 + t.1) F * ↑((x.1 + t.1).choose x.1) *
                (s : v.adicCompletion K) ^ t.1) *
              (PowerSeries.coeff (x.2 + t.2) G * ↑((x.2 + t.2).choose x.2) *
                (s : v.adicCompletion K) ^ t.2)
            = PowerSeries.coeff (x.1 + t.1) F * PowerSeries.coeff (x.2 + t.2) G *
                (↑((x.1 + t.1).choose x.1) * ↑((x.2 + t.2).choose x.2)) *
                ((s : v.adicCompletion K) ^ t.1 * (s : v.adicCompletion K) ^ t.2) := by ring
          _ = _ := by rw [hpow]
    rw [hreidx]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_antidiagonal] at hy
    have hvand :
        (∑ x ∈ Finset.antidiagonal m,
          (((y.1.choose x.1 : ℕ) * (y.2.choose x.2 : ℕ) : ℕ) : v.adicCompletion K)) =
        (((m + j).choose m : ℕ) : v.adicCompletion K) := by
      rw [← Nat.cast_sum, ← Nat.add_choose_eq, hy]
    rw [hvand]
  rw [hrhs]
  refine tsum_congr fun j ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul, Finset.sum_mul]

/-- Exact linear-factor division: if `F` has decay rate `ρ > 0` and `(shiftSeries F s).coeff 0 = 0`
then `G.coeff m := ∑' j, F.coeff (m + 1 + j) * s^j` satisfies `(X - C s) * G = F` and
`HasDecay v G ρ (C - ρ)`. -/
theorem exists_div_X_sub_C {v : HeightOneSpectrum (𝓞 K)}
    {F : PowerSeries (v.adicCompletion K)} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (s : ℤ) (h0 : PowerSeries.coeff 0 (shiftSeries F s) = 0) :
    ∃ G : PowerSeries (v.adicCompletion K),
      HasDecay v G ρ (C - ρ) ∧
        (PowerSeries.X - PowerSeries.C (s : v.adicCompletion K)) * G = F := by
  let G : PowerSeries (v.adicCompletion K) :=
    PowerSeries.mk fun m ↦
      ∑' j : ℕ, PowerSeries.coeff (m + 1 + j) F * (s : v.adicCompletion K) ^ j
  have hsumG : ∀ m : ℕ,
      Summable fun j : ℕ ↦ PowerSeries.coeff (m + 1 + j) F * (s : v.adicCompletion K) ^ j := by
    intro m
    refine summable_of_orderGe_linear v (ρ := ρ)
      (C := C - ((m + 1 : ℕ) : ℝ) * ρ) hρ fun j ↦ ?_
    refine ((hF (m + 1 + j)).mul ((orderGe_intCast v s).pow j)).mono (le_of_eq ?_)
    push_cast; ring
  have hdecayG : HasDecay v G ρ (C - ρ) := by
    intro m
    rw [PowerSeries.coeff_mk]
    refine OrderGe.tsum (hsumG m) fun j ↦ ?_
    refine ((hF (m + 1 + j)).mul ((orderGe_intCast v s).pow j)).mono ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg j) hρ.le
    push_cast; linarith
  refine ⟨G, hdecayG, ?_⟩
  refine PowerSeries.ext fun m ↦ ?_
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, zero_sub, PowerSeries.coeff_mk]
    have hsum0 : Summable fun j : ℕ ↦ PowerSeries.coeff j F * (s : v.adicCompletion K) ^ j := by
      simpa [Nat.choose_zero_right] using hF.summable_shiftTerm hρ s 0
    have hts : PowerSeries.coeff 0 F +
        ∑' j : ℕ, PowerSeries.coeff (j + 1) F * (s : v.adicCompletion K) ^ (j + 1) = 0 := by
      have h0' := h0
      rw [coeff_shiftSeries] at h0'
      simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0'
      rw [hsum0.tsum_eq_zero_add] at h0'
      simpa using h0'
    have hmul : (s : v.adicCompletion K) *
        (∑' j : ℕ, PowerSeries.coeff (1 + j) F * (s : v.adicCompletion K) ^ j) =
        ∑' j : ℕ, PowerSeries.coeff (j + 1) F * (s : v.adicCompletion K) ^ (j + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [add_comm 1 j, pow_succ]; ring
    rw [zero_add, hmul]
    calc -(∑' j : ℕ, PowerSeries.coeff (j + 1) F * (s : v.adicCompletion K) ^ (j + 1))
        = (PowerSeries.coeff 0 F +
            ∑' j : ℕ, PowerSeries.coeff (j + 1) F * (s : v.adicCompletion K) ^ (j + 1)) -
            ∑' j : ℕ, PowerSeries.coeff (j + 1) F * (s : v.adicCompletion K) ^ (j + 1) := by
          rw [hts, zero_sub]
      _ = PowerSeries.coeff 0 F := add_sub_cancel_right _ _
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rw [(hsumG m).tsum_eq_zero_add, ← tsum_mul_left]
    have hshift :
        (∑' j : ℕ, PowerSeries.coeff (m + 1 + (j + 1)) F * (s : v.adicCompletion K) ^ (j + 1)) =
        (∑' j : ℕ, (s : v.adicCompletion K) *
          (PowerSeries.coeff (m + 1 + 1 + j) F * (s : v.adicCompletion K) ^ j)) := by
      refine tsum_congr fun j ↦ ?_
      have hidx : m + 1 + (j + 1) = m + 1 + 1 + j := by omega
      rw [hidx, pow_succ]; ring
    rw [hshift]
    simp

private theorem polynomial_taylor_X_sub_C {R : Type*} [CommRing R] (a b : R) :
    Polynomial.taylor a (Polynomial.X - Polynomial.C b) = Polynomial.X + Polynomial.C (a - b) := by
  rw [Polynomial.taylor_apply]
  simp [sub_eq_add_neg, add_assoc]

private theorem shiftSeries_X_sub_C {v : HeightOneSpectrum (𝓞 K)} (s t : ℤ) :
    shiftSeries (PowerSeries.X - PowerSeries.C (t : v.adicCompletion K)) s =
      PowerSeries.X + PowerSeries.C (((s - t : ℤ) : v.adicCompletion K)) := by
  have hpoly : (PowerSeries.X - PowerSeries.C (t : v.adicCompletion K)) =
      ((Polynomial.X - Polynomial.C (t : v.adicCompletion K) : Polynomial (v.adicCompletion K)) :
        PowerSeries (v.adicCompletion K)) := by
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  rw [hpoly, shiftSeries_polynomial, polynomial_taylor_X_sub_C, Int.cast_sub,
    Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]

/-- Exact-zero `p`-adic Schwarz lemma: if `F` has decay rate `ρ > 0` and vanishes to order `M`
at `0, 1, ..., S - 1`, then for every integer `s'` and every `m`,
`ord_v((shiftSeries F s').coeff m) ≥ S * M * ρ - C`. -/
theorem padic_schwarz_exact (v : HeightOneSpectrum (𝓞 K))
    {F : PowerSeries (v.adicCompletion K)} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (S M : ℕ)
    (hvan : ∀ s < S, ∀ m < M, PowerSeries.coeff m (shiftSeries F (s : ℤ)) = 0) :
    ∃ H : PowerSeries (v.adicCompletion K),
      HasDecay v H ρ (C - (S : ℝ) * (M : ℝ) * ρ) ∧
        (∏ s ∈ Finset.range S,
          (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ M) * H = F := by
  -- Prove the more general statement for an arbitrary multiplicity function `μ : ℕ → ℕ`.
  -- supported on `Finset.range S` by induction on `∑ s ∈ Finset.range S, μ s`.
  suffices hgen : ∀ (N : ℕ) (μ : ℕ → ℕ) (F : PowerSeries (v.adicCompletion K)) (C : ℝ),
      (∑ s ∈ Finset.range S, μ s) = N →
      HasDecay v F ρ C →
      (∀ s < S, ∀ m < μ s, PowerSeries.coeff m (shiftSeries F (s : ℤ)) = 0) →
      ∃ H : PowerSeries (v.adicCompletion K),
        HasDecay v H ρ (C - (N : ℝ) * ρ) ∧
          (∏ s ∈ Finset.range S,
            (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ μ s) * H = F by
    obtain ⟨H, hH, hfac⟩ := hgen (S * M) (fun _ ↦ M) F C (by simp) hF hvan
    refine ⟨H, ?_, hfac⟩
    simpa [Nat.cast_mul, mul_assoc] using hH
  intro N
  induction N with
  | zero =>
    intro μ F C hsum hF _
    have hμ0 : ∀ s ∈ Finset.range S, μ s = 0 := by
      intro s hs
      exact (Finset.sum_eq_zero_iff.mp hsum) s hs
    refine ⟨F, by simpa using hF, ?_⟩
    have hprod : ∏ s ∈ Finset.range S,
        (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ μ s = 1 := by
      refine Finset.prod_eq_one fun s hs ↦ ?_
      rw [hμ0 s hs, pow_zero]
    rw [hprod, one_mul]
  | succ N ih =>
    intro μ F C hsum hF hvan
    have hex : ∃ s₀ ∈ Finset.range S, 0 < μ s₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ s ∈ Finset.range S, μ s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ Nat.eq_zero_of_le_zero (hall s hs)
      omega
    obtain ⟨s₀, hs₀, hμs₀⟩ := hex
    have h0 : PowerSeries.coeff 0 (shiftSeries F (s₀ : ℤ)) = 0 :=
      hvan s₀ (Finset.mem_range.mp hs₀) 0 hμs₀
    obtain ⟨G, hG, hfacG⟩ := exists_div_X_sub_C hρ hF (s₀ : ℤ) h0
    let μ' : ℕ → ℕ := fun s ↦ if s = s₀ then μ s - 1 else μ s
    have hsum' : ∑ s ∈ Finset.range S, μ' s = N := by
      have h1 : ∑ s ∈ Finset.range S, μ' s + 1 = ∑ s ∈ Finset.range S, μ s := by
        rw [← Finset.add_sum_erase _ _ hs₀, ← Finset.add_sum_erase _ _ hs₀]
        have heq : ∑ s ∈ (Finset.range S).erase s₀, μ' s =
            ∑ s ∈ (Finset.range S).erase s₀, μ s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp [μ', (Finset.mem_erase.mp hs).1]
        rw [heq]
        simp only [μ', ↓reduceIte]
        omega
      omega
    have hvanG : ∀ s < S, ∀ m < μ' s, PowerSeries.coeff m (shiftSeries G (s : ℤ)) = 0 := by
      intro s hs m hm
      have hlin_decay :
          HasDecay v (PowerSeries.X - PowerSeries.C ((s₀ : ℤ) : v.adicCompletion K)) ρ ρ := by
        intro k
        rcases k with _ | _ | k
        · simp only [map_sub, PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_C, zero_sub,
            Nat.cast_zero, zero_mul]
          rw [orderGe_neg_iff]
          exact (orderGe_intCast v s₀).mono (by linarith)
        · rw [map_sub, show (0 + 1 : ℕ) = 1 from rfl, PowerSeries.coeff_one_X,
            PowerSeries.coeff_C, ite_eq_right (one_ne_zero), sub_zero, Nat.cast_one, one_mul,
            sub_self]
          exact orderGe_one v
        · rw [map_sub, PowerSeries.coeff_X, ite_eq_right (by omega), PowerSeries.coeff_C,
            ite_eq_right (by omega), sub_self]
          exact orderGe_zero v _
      have hshift_eq : shiftSeries F (s : ℤ) =
          (PowerSeries.X + PowerSeries.C (((s : ℤ) - (s₀ : ℤ) : v.adicCompletion K))) *
            shiftSeries G (s : ℤ) := by
        rw [← hfacG, shiftSeries_mul hρ hlin_decay hG (s : ℤ), shiftSeries_X_sub_C]
        simp [Int.cast_sub]
      by_cases hss₀ : s = s₀
      · subst hss₀
        have hm' : m + 1 < μ s := by simp only [μ', ↓reduceIte] at hm; omega
        have hFvan := hvan s hs (m + 1) hm'
        rw [hshift_eq, sub_self, map_zero, add_zero, PowerSeries.coeff_succ_X_mul] at hFvan
        exact hFvan
      · simp only [μ', hss₀, ↓reduceIte] at hm
        -- Strong induction on `m < μ s` using that `(s - s₀ : K_v) ≠ 0`.
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          have hFvan := hvan s hs m hm
          rw [hshift_eq, add_mul, map_add, PowerSeries.coeff_C_mul] at hFvan
          have hXterm : PowerSeries.coeff m (PowerSeries.X * shiftSeries G (s : ℤ)) = 0 := by
            cases m with
            | zero => exact PowerSeries.coeff_zero_X_mul _
            | succ m' =>
              rw [PowerSeries.coeff_succ_X_mul]
              exact ihm m' (Nat.lt_succ_self m') (Nat.lt_trans (Nat.lt_succ_self m') hm)
          rw [hXterm, zero_add] at hFvan
          have hne : ((s : ℤ) - (s₀ : ℤ) : v.adicCompletion K) ≠ 0 := by
            have hZ : (s : ℤ) - (s₀ : ℤ) ≠ 0 := by omega
            exact_mod_cast hZ
          exact (mul_eq_zero.mp hFvan).resolve_left hne
    obtain ⟨H, hH, hfacH⟩ := ih μ' G (C - ρ) hsum' hG hvanG
    refine ⟨H, ?_, ?_⟩
    · refine hH.mono_const (le_of_eq ?_)
      push_cast; ring
    · have hprod :
          (∏ s ∈ Finset.range S,
            (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ μ s) =
          (PowerSeries.X - PowerSeries.C ((s₀ : ℤ) : v.adicCompletion K)) *
            (∏ s ∈ Finset.range S,
              (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ μ' s) := by
        rw [← Finset.mul_prod_erase _ _ hs₀, ← Finset.mul_prod_erase _ _ hs₀, ← mul_assoc]
        have hrest :
            ∏ s ∈ (Finset.range S).erase s₀,
              (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ μ s =
            ∏ s ∈ (Finset.range S).erase s₀,
              (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ μ' s := by
          refine Finset.prod_congr rfl fun s hs ↦ ?_
          simp [μ', (Finset.mem_erase.mp hs).1]
        rw [hrest]
        congr 1
        simp only [μ', ↓reduceIte]
        rw [← pow_succ', Nat.sub_add_cancel hμs₀]
      rw [hprod, mul_assoc, hfacH, hfacG]

/-- Truncation of a polynomial modulo `X ^ M`. -/
private noncomputable def truncPoly {R : Type*} [Semiring R] (M : ℕ) (P : Polynomial R) :
    Polynomial R :=
  ∑ k ∈ Finset.range M, Polynomial.monomial k (P.coeff k)

private theorem coeff_truncPoly {R : Type*} [Semiring R] (M : ℕ) (P : Polynomial R) (k : ℕ) :
    (truncPoly M P).coeff k = if k < M then P.coeff k else 0 := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k < M
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : b ≠ k := by
      intro h; exact hk (h ▸ Finset.mem_range.mp hb)
    simp [hbk]

private theorem natDegree_truncPoly_lt {R : Type*} [Semiring R] {M : ℕ} (hM : 1 ≤ M)
    (P : Polynomial R) : (truncPoly M P).natDegree < M := by
  by_cases h0 : truncPoly M P = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_truncPoly, ite_eq_right (not_lt.mpr hk)]

/-- Polynomial inverse of `X + C c` modulo `X ^ M` with exact term-by-term valuation control. -/
private noncomputable def invLinearPoly {v : HeightOneSpectrum (𝓞 K)} (M : ℕ)
    (c : v.adicCompletion K) : Polynomial (v.adicCompletion K) :=
  ∑ j ∈ Finset.range M, Polynomial.monomial j ((-1 : v.adicCompletion K) ^ j * c⁻¹ ^ (j + 1))

private theorem coeff_invLinearPoly {v : HeightOneSpectrum (𝓞 K)} (M : ℕ)
    (c : v.adicCompletion K) (j : ℕ) :
    (invLinearPoly M c).coeff j =
      if j < M then (-1 : v.adicCompletion K) ^ j * c⁻¹ ^ (j + 1) else 0 := by
  simp only [invLinearPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < M
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : b ≠ j := by intro h; exact hj (h ▸ Finset.mem_range.mp hb)
    simp [hbj]

private theorem coeff_mul_invLinearPoly {v : HeightOneSpectrum (𝓞 K)} (M : ℕ)
    {c : v.adicCompletion K} (hc : c ≠ 0) {k : ℕ} (hk : k < M) :
    ((Polynomial.X + Polynomial.C c) * invLinearPoly M c).coeff k = if k = 0 then 1 else 0 := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    simp [coeff_invLinearPoly, hk, mul_inv_cancel₀ hc]
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_invLinearPoly, coeff_invLinearPoly,
      ite_eq_left (Nat.lt_of_succ_lt hk), ite_eq_left hk, ite_eq_right (Nat.succ_ne_zero k)]
    rw [pow_succ (-1 : v.adicCompletion K) k, pow_succ c⁻¹ (k + 1)]
    have hcancel : c * (c⁻¹ ^ (k + 1) * c⁻¹) = c⁻¹ ^ (k + 1) := by
      rw [mul_comm (c⁻¹ ^ (k + 1)) c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    calc (-1 : v.adicCompletion K) ^ k * c⁻¹ ^ (k + 1) +
          c * ((-1 : v.adicCompletion K) ^ k * -1 * (c⁻¹ ^ (k + 1) * c⁻¹))
        = (-1 : v.adicCompletion K) ^ k * c⁻¹ ^ (k + 1) -
            (-1 : v.adicCompletion K) ^ k * (c * (c⁻¹ ^ (k + 1) * c⁻¹)) := by ring
      _ = 0 := by rw [hcancel, sub_self]

/-- Product-of-linear-factors inverse modulo `X ^ M` over a list of nonzero constants `cs`,
tracking the additive valuation loss `-(∑ ord_v c_i) - k * d_0`. -/
private theorem exists_inv_prod_linear_mod (v : HeightOneSpectrum (𝓞 K)) (M : ℕ) (d₀ : ℝ)
    (cs : List (v.adicCompletion K))
    (hcs : ∀ c ∈ cs, c ≠ 0 ∧ (compOrder v c : ℝ) ≤ d₀) :
    ∃ U : Polynomial (v.adicCompletion K),
      (∀ k < M,
        ((cs.map fun c ↦ Polynomial.X + Polynomial.C c).prod * U).coeff k =
          if k = 0 then 1 else 0) ∧
      (∀ k < M, OrderGe v (U.coeff k)
        (-(cs.map fun c ↦ (compOrder v c : ℝ)).sum - (k : ℝ) * d₀)) := by
  induction cs with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · intro k _; simp [Polynomial.coeff_one]
    · intro k _
      rcases eq_or_ne k 0 with rfl | hk
      · simp [orderGe_one]
      · simp [Polynomial.coeff_one, hk]
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    obtain ⟨U₀, hU₀_mod, hU₀_ord⟩ := ih fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)
    let U := truncPoly M (invLinearPoly M c * U₀)
    refine ⟨U, ?_, ?_⟩
    · intro k hk
      simp only [List.map_cons, List.prod_cons]
      have hcong :
          ((Polynomial.X + Polynomial.C c) * (cs.map fun x ↦ Polynomial.X + Polynomial.C x).prod *
            U).coeff k =
          (((Polynomial.X + Polynomial.C c) * invLinearPoly M c) *
            ((cs.map fun x ↦ Polynomial.X + Polynomial.C x).prod * U₀)).coeff k := by
        have h1 :
            ((Polynomial.X + Polynomial.C c) *
              (cs.map fun x ↦ Polynomial.X + Polynomial.C x).prod * U).coeff k =
            ((Polynomial.X + Polynomial.C c) *
              (cs.map fun x ↦ Polynomial.X + Polynomial.C x).prod *
              (invLinearPoly M c * U₀)).coeff k := by
          rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_antidiagonal] at hx
          rw [coeff_truncPoly, ite_eq_left (by omega)]
        rw [h1]
        exact congrArg (fun P : Polynomial (v.adicCompletion K) ↦ P.coeff k) (by ring)
      rw [hcong, Polynomial.coeff_mul]
      have hterm : ∀ x ∈ Finset.antidiagonal k,
          ((Polynomial.X + Polynomial.C c) * invLinearPoly M c).coeff x.1 *
            ((cs.map fun y ↦ Polynomial.X + Polynomial.C y).prod * U₀).coeff x.2 =
          if x.1 = 0 ∧ x.2 = 0 then 1 else 0 := by
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        rw [coeff_mul_invLinearPoly M hc.1 (by omega), hU₀_mod x.2 (by omega)]
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl hterm]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; simp
      · rw [ite_eq_right hk0]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [ite_eq_right]; omega
    · intro k hk
      rw [coeff_truncPoly, ite_eq_left hk, Polynomial.coeff_mul]
      refine OrderGe.sum _ _ _ fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have hinv : OrderGe v ((invLinearPoly M c).coeff x.1)
          (-(compOrder v c : ℝ) - (x.1 : ℝ) * d₀) := by
        rw [coeff_invLinearPoly, ite_eq_left (by omega), orderGe_iff_valued_le,
          valued_le_exp_neg_iff]
        right
        have h1 : (-1 : v.adicCompletion K) ^ x.1 ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : c⁻¹ ^ (x.1 + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hc.1)
        rw [compOrder_mul v h1 h2, compOrder_pow, compOrder_neg, compOrder_one, mul_zero,
          zero_add, compOrder_pow, compOrder_inv, Int.ceil_le]
        push_cast
        have hx1 : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg x.1
        nlinarith [hc.2]
      have hrest := hU₀_ord x.2 (by omega)
      refine (hinv.mul hrest).mono (le_of_eq ?_)
      have hkR : (k : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by exact_mod_cast hx.symm
      rw [List.map_cons, List.sum_cons, hkR]; ring

private theorem orderGe_polynomial_comp_X_sub_int (v : HeightOneSpectrum (𝓞 K))
    (P : Polynomial (v.adicCompletion K)) (s : ℤ) (r : ℝ)
    (hP : ∀ k, OrderGe v (P.coeff k) r) (k : ℕ) :
    OrderGe v ((P.comp (Polynomial.X - Polynomial.C (s : v.adicCompletion K))).coeff k) r := by
  have hts : (P.comp (Polynomial.X - Polynomial.C (s : v.adicCompletion K))) =
      Polynomial.taylor (-(s : v.adicCompletion K)) P := by
    rw [Polynomial.taylor_apply]
    simp [sub_eq_add_neg]
  rw [hts, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  refine OrderGe.sum _ _ _ fun j _ ↦ ?_
  rw [Polynomial.hasseDeriv_coeff]
  have h1 := (orderGe_natCast v ((j + k).choose k)).mul (hP (j + k))
  have h2 := (orderGe_intCast v (-s)).pow j
  simpa using h1.mul h2

private theorem orderGe_polynomial_mul_intPoly (v : HeightOneSpectrum (𝓞 K))
    (Q P : Polynomial (v.adicCompletion K)) (r : ℝ)
    (hQ : ∀ k, OrderGe v (Q.coeff k) 0) (hP : ∀ k, OrderGe v (P.coeff k) r) (k : ℕ) :
    OrderGe v ((Q * P).coeff k) r := by
  rw [Polynomial.coeff_mul]
  refine OrderGe.sum _ _ _ fun x _ ↦ ?_
  simpa only [zero_add] using (hQ x.1).mul (hP x.2)

private theorem orderGe_X_sub_int_pow (v : HeightOneSpectrum (𝓞 K)) (s : ℤ) (M k : ℕ) :
    OrderGe v (((Polynomial.X - Polynomial.C (s : v.adicCompletion K)) ^ M).coeff k) 0 := by
  induction M generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact orderGe_one v
    · exact orderGe_zero v 0
  | succ M ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    refine OrderGe.sum _ _ _ fun x _ ↦ ?_
    have hlin : OrderGe v ((Polynomial.X - Polynomial.C (s : v.adicCompletion K)).coeff x.2) 0 := by
      rcases x.2 with _ | _ | n
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub]
        rw [orderGe_neg_iff]
        exact orderGe_intCast v s
      · rw [Polynomial.coeff_sub, show (0 + 1 : ℕ) = 1 from rfl, Polynomial.coeff_X_one,
          Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero]
        exact orderGe_one v
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_of_ne_one (by omega),
          Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
        exact orderGe_zero v 0
    simpa only [zero_add] using (ih x.1).mul hlin

private theorem orderGe_prod_X_sub_int_pow {ι : Type*} (v : HeightOneSpectrum (𝓞 K))
    (S : Finset ι) (f : ι → ℤ) (M k : ℕ) :
    OrderGe v
      ((∏ t ∈ S, (Polynomial.X - Polynomial.C (f t : v.adicCompletion K)) ^ M).coeff k) 0 := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact orderGe_one v
    · exact orderGe_zero v 0
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact orderGe_polynomial_mul_intPoly v _ _ 0 (orderGe_X_sub_int_pow v (f a) M) ih k

private theorem compOrder_finset_prod {ι : Type*} (v : HeightOneSpectrum (𝓞 K)) (S : Finset ι)
    (f : ι → v.adicCompletion K) (hf : ∀ i ∈ S, f i ≠ 0) :
    compOrder v (∏ i ∈ S, f i) = ∑ i ∈ S, compOrder v (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hS0 : ∏ i ∈ S, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [compOrder_mul v ha0 hS0, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem compOrder_natCast_le_of_dvd (v : HeightOneSpectrum (𝓞 K)) {a b : ℕ}
    (hb : b ≠ 0) (hdvd : a ∣ b) :
    compOrder v (a : v.adicCompletion K) ≤ compOrder v (b : v.adicCompletion K) := by
  obtain ⟨c, hc⟩ := hdvd
  have ha0 : a ≠ 0 := fun h ↦ hb (by simp [hc, h])
  have hc0 : c ≠ 0 := fun h ↦ hb (by simp [hc, h])
  have hcast : (b : v.adicCompletion K) = (a : v.adicCompletion K) * (c : v.adicCompletion K) := by
    exact_mod_cast hc
  rw [hcast, compOrder_mul v (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hc0)]
  have hc_nonneg : 0 ≤ compOrder v (c : v.adicCompletion K) := by
    have h0 : OrderGe v (c : v.adicCompletion K) ((0 : ℤ) : ℝ) := by
      simpa using orderGe_natCast v c
    have hval := h0.valued_le_of_int
    rw [valued_le_exp_neg_iff] at hval
    exact hval.resolve_left (Nat.cast_ne_zero.mpr hc0)
  omega

private theorem sum_compOrder_sub_erase_le (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {S s : ℕ} (hs : s < S) :
    (∑ t ∈ (Finset.range S).erase s,
      (compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) : ℝ)) ≤
      (v.asIdeal.ramificationIdx ℤ : ℝ) * (S : ℝ) / ((p : ℝ) - 1) := by
  have hsplit : (Finset.range S).erase s = Finset.range s ∪ Finset.Ico (s + 1) S := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range s) (Finset.Ico (s + 1) S) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_range] at ht1
    rw [Finset.mem_Ico] at ht2
    omega
  have hleft :
      ∑ t ∈ Finset.range s, compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) =
        compOrder v (s.factorial : v.adicCompletion K) := by
    have hbij :
        ∑ t ∈ Finset.range s, compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) =
          ∑ k ∈ Finset.Ico 1 (s + 1), compOrder v (k : v.adicCompletion K) := by
      refine Finset.sum_bij (fun t _ ↦ s - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_range] at ht₁ ht₂; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨s - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        rw [Finset.mem_range] at ht
        have heq : ((s : ℤ) - (t : ℤ) : ℤ) = ((s - t : ℕ) : ℤ) := by omega
        rw [heq, Int.cast_natCast]
    rw [hbij, ← compOrder_finset_prod v (Finset.Ico 1 (s + 1)) (fun k ↦ (k : v.adicCompletion K))
      (fun k hk ↦ Nat.cast_ne_zero.mpr (by rw [Finset.mem_Ico] at hk; omega))]
    have hprod : (∏ k ∈ Finset.Ico 1 (s + 1), (k : v.adicCompletion K)) =
        (s.factorial : v.adicCompletion K) := by
      rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
    rw [hprod]
  have hright :
      ∑ t ∈ Finset.Ico (s + 1) S,
          compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) =
        compOrder v ((S - 1 - s).factorial : v.adicCompletion K) := by
    have hbij :
        ∑ t ∈ Finset.Ico (s + 1) S,
            compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) =
          ∑ k ∈ Finset.Ico 1 (S - 1 - s + 1), compOrder v (k : v.adicCompletion K) := by
      refine Finset.sum_bij (fun t _ ↦ t - s) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_Ico]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨s + k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        have heq : ((s : ℤ) - (t : ℤ) : ℤ) = -((t - s : ℕ) : ℤ) := by omega
        rw [heq, Int.cast_neg, compOrder_neg, Int.cast_natCast]
    rw [hbij, ← compOrder_finset_prod v (Finset.Ico 1 (S - 1 - s + 1))
      (fun k ↦ (k : v.adicCompletion K))
      (fun k hk ↦ Nat.cast_ne_zero.mpr (by rw [Finset.mem_Ico] at hk; omega))]
    have hprod : (∏ k ∈ Finset.Ico 1 (S - 1 - s + 1), (k : v.adicCompletion K)) =
        ((S - 1 - s).factorial : v.adicCompletion K) := by
      rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
    rw [hprod]
  have hsumZ :
      ∑ t ∈ (Finset.range S).erase s,
        compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) ≤
      compOrder v ((S - 1).factorial : v.adicCompletion K) := by
    rw [hsplit, Finset.sum_union hdisj, hleft, hright,
      ← compOrder_mul v (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← Nat.cast_mul]
    refine compOrder_natCast_le_of_dvd v (Nat.factorial_ne_zero _) ?_
    refine ⟨(S - 1).choose s, ?_⟩
    have h := Nat.choose_mul_factorial_mul_factorial (show s ≤ S - 1 by omega)
    linarith
  have hsumR :
      (∑ t ∈ (Finset.range S).erase s,
        (compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) : ℝ)) ≤
      (compOrder v ((S - 1).factorial : v.adicCompletion K) : ℝ) := by
    exact_mod_cast hsumZ
  refine hsumR.trans ((compOrder_factorial_le v hp hv (S - 1)).trans ?_)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hS1 : ((S - 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.sub_le S 1
  have he0 : (0 : ℝ) ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS1 he0) hp1.le

private theorem list_map_toList_prod {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    (s.toList.map f).prod = ∏ t ∈ s, f t := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList s, Multiset.map_coe, Multiset.prod_coe]

private theorem list_map_toList_sum {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M) :
    (s.toList.map f).sum = ∑ t ∈ s, f t := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

private theorem polynomial_taylor_comp_X_sub_C {R : Type*} [CommRing R] (P : Polynomial R) (a : R) :
    Polynomial.taylor a (P.comp (Polynomial.X - Polynomial.C a)) = P := by
  rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
  simp

private theorem polynomial_taylor_prod {ι R : Type*} [CommRing R] (S : Finset ι)
    (f : ι → Polynomial R) (a : R) :
    Polynomial.taylor a (∏ i ∈ S, f i) = ∏ i ∈ S, Polynomial.taylor a (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Polynomial.taylor_apply]
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Polynomial.taylor_mul, ih]

private theorem polynomial_taylor_pow {R : Type*} [CommRing R]
    (P : Polynomial R) (a : R) (n : ℕ) :
    Polynomial.taylor a (P ^ n) = (Polynomial.taylor a P) ^ n := by
  induction n with
  | zero => simp [Polynomial.taylor_apply]
  | succ n ih => rw [pow_succ, pow_succ, Polynomial.taylor_mul, ih]

private theorem natDegree_prod_X_sub_C_pow {ι : Type*} {v : HeightOneSpectrum (𝓞 K)}
    (S : Finset ι) (f : ι → v.adicCompletion K) (M : ℕ) :
    (∏ t ∈ S, (Polynomial.X - Polynomial.C (f t)) ^ M).natDegree ≤ S.card * M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : ((Polynomial.X - Polynomial.C (f a)) ^ M).natDegree ≤ M := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      rw [Polynomial.natDegree_X_sub_C, mul_one]
    omega

/-- Approximate-zero `p`-adic Schwarz lemma via the CRT Hermite interpolant:
if `F` has decay rate `ρ > 0` and `(shiftSeries F s).coeff m` has `v`-adic order `≥ E` for all
`s < S` and `m < M`, then for EVERY integer `s' : ℤ` and EVERY `m : ℕ`,
`ord_v((shiftSeries F s').coeff m) ≥
min (S * M * ρ - C, E - S * M * e / (p - 1) - M * e * log_p S)`. -/
theorem padic_schwarz_approx (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {F : PowerSeries (v.adicCompletion K)} {ρ C E : ℝ} (hρ : 0 < ρ)
    (hF : HasDecay v F ρ C) (S M : ℕ)
    (happrox : ∀ s < S, ∀ m < M, OrderGe v (PowerSeries.coeff m (shiftSeries F (s : ℤ))) E) :
    ∀ (s' : ℤ) (m : ℕ),
      OrderGe v (PowerSeries.coeff m (shiftSeries F s'))
        (min ((S : ℝ) * (M : ℝ) * ρ - C)
          (E - (S : ℝ) * (M : ℝ) * (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) -
            (M : ℝ) * (v.asIdeal.ramificationIdx ℤ : ℝ) * (Nat.log p S : ℝ))) := by
  by_cases hSM : S = 0 ∨ M = 0
  · intro s' m
    have hprod0 : (S : ℝ) * (M : ℝ) = 0 := by rcases hSM with rfl | rfl <;> simp
    have h1 := (hF.shiftSeries hρ s') m
    refine h1.mono ?_
    have hm : (0 : ℝ) ≤ (m : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg m) hρ.le
    rw [hprod0, zero_mul, zero_sub]
    exact (min_le_left _ _).trans (by linarith)
  push Not at hSM
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero hSM.1
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hSM.2
  set e : ℕ := v.asIdeal.ramificationIdx ℤ
  set d₀ : ℝ := (e : ℝ) * (Nat.log p S : ℝ)
  set E' : ℝ := E - (S : ℝ) * (M : ℝ) * (e : ℝ) / ((p : ℝ) - 1) - (M : ℝ) * d₀
  have hd₀_nonneg : 0 ≤ d₀ := by positivity
  -- Build the CRT Hermite piece `B_s` for each `s ∈ Finset.range S`.
  let Q : ℕ → Polynomial (v.adicCompletion K) := fun s ↦
    ∏ t ∈ (Finset.range S).erase s,
      (Polynomial.X - Polynomial.C ((t : ℤ) : v.adicCompletion K)) ^ M
  have hpiece : ∀ s ∈ Finset.range S,
      ∃ B : Polynomial (v.adicCompletion K),
        B.natDegree < M ∧
        (∀ k, OrderGe v (B.coeff k) E') ∧
        (∀ m < M, (Polynomial.taylor ((s : ℤ) : v.adicCompletion K) (Q s) * B).coeff m =
          PowerSeries.coeff m (shiftSeries F (s : ℤ))) := by
    intro s hs
    have hs_lt : s < S := Finset.mem_range.mp hs
    let cs : List (v.adicCompletion K) :=
      (((Finset.range S).erase s).toList.map fun t : ℕ ↦
        List.replicate M (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K)).flatten
    have hcs_bound : ∀ c ∈ cs, c ≠ 0 ∧ (compOrder v c : ℝ) ≤ d₀ := by
      intro c hc
      simp only [cs, List.mem_flatten, List.mem_map, Finset.mem_toList] at hc
      rcases hc with ⟨l, ⟨t, ht, rfl⟩, hcl⟩
      rw [List.mem_replicate] at hcl
      rcases hcl with ⟨_, rfl⟩
      have ht_ne : t ≠ s := (Finset.mem_erase.mp ht).1
      have ht_lt : t < S := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
      have hZ : (s : ℤ) - (t : ℤ) ≠ 0 := by omega
      have hc0 : (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) ≠ 0 := by exact_mod_cast hZ
      refine ⟨hc0, ?_⟩
      set diff : ℕ := ((s : ℤ) - (t : ℤ)).natAbs
      have hdiff_pos : 1 ≤ diff := Int.natAbs_pos.mpr hZ
      have hdiff_le : diff ≤ S := by omega
      have hord_eq : compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) =
          compOrder v (diff : v.adicCompletion K) := by
        rcases Int.natAbs_eq ((s : ℤ) - (t : ℤ)) with hpos | hneg
        · rw [hpos, Int.cast_natCast]
        · rw [hneg, Int.cast_neg, compOrder_neg, Int.cast_natCast]
      rw [hord_eq]
      refine (compOrder_natCast_le_log v hp hv hdiff_pos).trans ?_
      have hlog_le : (Nat.log p diff : ℝ) ≤ (Nat.log p S : ℝ) := by
        exact_mod_cast Nat.log_mono_right hdiff_le
      exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    have hcs_prod :
        (cs.map fun c ↦ Polynomial.X + Polynomial.C c).prod =
          Polynomial.taylor ((s : ℤ) : v.adicCompletion K) (Q s) := by
      rw [polynomial_taylor_prod]
      have hlist_prod :
          (cs.map fun c ↦ Polynomial.X + Polynomial.C c).prod =
            ∏ t ∈ (Finset.range S).erase s,
              (Polynomial.X +
                Polynomial.C (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K)) ^ M := by
        simp only [cs, List.map_flatten, List.prod_flatten, List.map_map]
        rw [← list_map_toList_prod]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]
      rw [hlist_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [polynomial_taylor_pow, polynomial_taylor_X_sub_C]
      simp [Int.cast_sub]
    have hcs_sum :
        (cs.map fun c ↦ (compOrder v c : ℝ)).sum ≤
          (S : ℝ) * (M : ℝ) * (e : ℝ) / ((p : ℝ) - 1) := by
      have hsum_eq :
          (cs.map fun c ↦ (compOrder v c : ℝ)).sum =
            (M : ℝ) * ∑ t ∈ (Finset.range S).erase s,
              (compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) : ℝ) := by
        simp only [cs, List.map_flatten, List.sum_flatten, List.map_map]
        rw [Finset.mul_sum, ← list_map_toList_sum]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      rw [hsum_eq]
      have hle := sum_compOrder_sub_erase_le v hp hv hs_lt
      calc (M : ℝ) * ∑ t ∈ (Finset.range S).erase s,
              (compOrder v (((s : ℤ) - (t : ℤ) : ℤ) : v.adicCompletion K) : ℝ)
          ≤ (M : ℝ) * ((e : ℝ) * (S : ℝ) / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg M)
        _ = (S : ℝ) * (M : ℝ) * (e : ℝ) / ((p : ℝ) - 1) := by ring
    obtain ⟨U, hU_mod, hU_ord⟩ := exists_inv_prod_linear_mod v M d₀ cs hcs_bound
    let T : Polynomial (v.adicCompletion K) :=
      ∑ j ∈ Finset.range M,
        Polynomial.monomial j (PowerSeries.coeff j (shiftSeries F (s : ℤ)))
    have hT_coeff : ∀ j,
        T.coeff j = if j < M then PowerSeries.coeff j (shiftSeries F (s : ℤ)) else 0 := by
      intro j
      simp only [T, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j < M
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbj : b ≠ j := fun h ↦ hj (h ▸ Finset.mem_range.mp hb)
        simp [hbj]
    let B := truncPoly M (U * T)
    refine ⟨B, natDegree_truncPoly_lt hM1 _, ?_, ?_⟩
    · intro k
      rw [coeff_truncPoly]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Polynomial.coeff_mul]
        refine OrderGe.sum _ _ _ fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        have h1 := hU_ord x.1 (by omega)
        have h2 : OrderGe v (T.coeff x.2) E := by
          rw [hT_coeff, ite_eq_left (by omega)]
          exact happrox s hs_lt x.2 (by omega)
        refine (h1.mul h2).mono ?_
        have hx1M : (x.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show x.1 ≤ M by omega)
        have hmul_le : (x.1 : ℝ) * d₀ ≤ (M : ℝ) * d₀ :=
          mul_le_mul_of_nonneg_right hx1M hd₀_nonneg
        linarith
      · rw [ite_eq_right hk]
        exact orderGe_zero v E'
    · intro m hm
      have hstep :
          (Polynomial.taylor ((s : ℤ) : v.adicCompletion K) (Q s) * B).coeff m =
            ((Polynomial.taylor ((s : ℤ) : v.adicCompletion K) (Q s) * U) * T).coeff m := by
        rw [mul_assoc, Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [coeff_truncPoly, ite_eq_left (by omega)]
      rw [hstep, ← hcs_prod, Polynomial.coeff_mul]
      have hterm : ∀ x ∈ Finset.antidiagonal m,
          ((cs.map fun c ↦ Polynomial.X + Polynomial.C c).prod * U).coeff x.1 * T.coeff x.2 =
            if x.1 = 0 then T.coeff m else 0 := by
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        rw [hU_mod x.1 (by omega)]
        split_ifs with hx1
        · have hx2 : x.2 = m := by omega
          rw [one_mul, hx2]
        · rw [zero_mul]
      rw [Finset.sum_congr rfl hterm]
      have h0mem : (0, m) ∈ Finset.antidiagonal m := by simp
      rw [Finset.sum_eq_single (0, m)]
      · simp [hT_coeff, hm]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        have hx1 : x.1 ≠ 0 := by
          intro h0
          apply hne
          ext
          · exact h0
          · omega
        simp [hx1]
      · intro h; exact absurd h0mem h
  choose B hB_deg hB_ord hB_interp using hpiece
  let H : Polynomial (v.adicCompletion K) :=
    ∑ s ∈ (Finset.range S).attach,
      Q s.val * ((B s.val s.property).comp (Polynomial.X -
          Polynomial.C ((s.val : ℤ) : v.adicCompletion K)))
  have hH_coeff_zero : ∀ k, S * M ≤ k → H.coeff k = 0 := by
    intro k hk
    simp only [H, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have hQdeg : (Q s.val).natDegree ≤ (S - 1) * M := by
      have hcard : ((Finset.range S).erase s.val).card = S - 1 := by
        rw [Finset.card_erase_of_mem s.property, Finset.card_range]
      simpa [Q, hcard] using
        natDegree_prod_X_sub_C_pow ((Finset.range S).erase s.val)
          (fun t ↦ ((t : ℤ) : v.adicCompletion K)) M
    have hBdeg : ((B s.val s.property).comp
        (Polynomial.X - Polynomial.C ((s.val : ℤ) : v.adicCompletion K))).natDegree < M := by
      refine lt_of_le_of_lt Polynomial.natDegree_comp_le ?_
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact hB_deg s.val s.property
    have hSM_eq : (S - 1) * M + M = S * M := by
      cases S with
      | zero => omega
      | succ S' => simp [Nat.succ_mul]
    omega
  have hH_ord : ∀ k, OrderGe v (H.coeff k) E' := by
    intro k
    simp only [H, Polynomial.finsetSum_coeff]
    refine OrderGe.sum _ _ _ fun s _ ↦ ?_
    refine orderGe_polynomial_mul_intPoly v (Q s.val) _ E'
      (orderGe_prod_X_sub_int_pow v ((Finset.range S).erase s.val) (fun t ↦ (t : ℤ)) M) ?_ k
    exact orderGe_polynomial_comp_X_sub_int v (B s.val s.property) (s.val : ℤ) E'
        (hB_ord s.val s.property)
  have hH_decay : HasDecay v (H : PowerSeries (v.adicCompletion K)) ρ
      ((S : ℝ) * (M : ℝ) * ρ - E') := by
    intro k
    rw [Polynomial.coeff_coe]
    by_cases hk : k < S * M
    · refine (hH_ord k).mono ?_
      have hkR : (k : ℝ) ≤ (S : ℝ) * (M : ℝ) := by
        exact_mod_cast (show k ≤ S * M by omega)
      nlinarith
    · rw [hH_coeff_zero k (not_lt.mp hk)]
      exact orderGe_zero v _
  have hH_interp : ∀ s < S, ∀ m < M,
      PowerSeries.coeff m (shiftSeries (H : PowerSeries (v.adicCompletion K)) (s : ℤ)) =
        PowerSeries.coeff m (shiftSeries F (s : ℤ)) := by
    intro s hs m hm
    rw [shiftSeries_polynomial, Polynomial.coeff_coe]
    simp only [H, map_sum, Polynomial.finsetSum_coeff]
    have hs_mem : s ∈ Finset.range S := Finset.mem_range.mpr hs
    rw [Finset.sum_eq_single ⟨s, hs_mem⟩]
    · rw [Polynomial.taylor_mul, polynomial_taylor_comp_X_sub_C]
      exact hB_interp s hs_mem m hm
    · rintro ⟨t, ht⟩ _ hne
      have hts : s ≠ t := fun h ↦ hne (Subtype.ext h.symm)
      rw [Polynomial.taylor_mul, polynomial_taylor_prod]
      have hs_erase : s ∈ (Finset.range S).erase t := Finset.mem_erase.mpr ⟨hts, hs_mem⟩
      rw [← Finset.mul_prod_erase _ _ hs_erase, mul_assoc, polynomial_taylor_pow,
        polynomial_taylor_X_sub_C, sub_self, map_zero, add_zero]
      rw [Polynomial.coeff_X_pow_mul']
      exact ite_eq_right (not_le.mpr hm)
    · intro h; exact absurd (Finset.mem_attach _ ⟨s, hs_mem⟩) h
  set F' : PowerSeries (v.adicCompletion K) := F - (H : PowerSeries (v.adicCompletion K))
  set C' : ℝ := max C ((S : ℝ) * (M : ℝ) * ρ - E')
  have hF'_decay : HasDecay v F' ρ C' :=
    (hF.mono_const (le_max_left _ _)).sub (hH_decay.mono_const (le_max_right _ _))
  have hF'_van : ∀ s < S, ∀ m < M, PowerSeries.coeff m (shiftSeries F' (s : ℤ)) = 0 := by
    intro s hs m hm
    rw [shiftSeries_sub hρ (hF.mono_const (le_max_left _ _))
      (hH_decay.mono_const (le_max_right _ _)), map_sub, hH_interp s hs m hm, sub_self]
  obtain ⟨G, hG_decay, hfac⟩ := padic_schwarz_exact v hρ hF'_decay S M hF'_van
  intro s' m
  have hP_poly :
      (∏ s ∈ Finset.range S,
        (PowerSeries.X - PowerSeries.C ((s : ℤ) : v.adicCompletion K)) ^ M) =
      ((∏ s ∈ Finset.range S,
        (Polynomial.X - Polynomial.C ((s : ℤ) : v.adicCompletion K)) ^ M :
          Polynomial (v.adicCompletion K)) : PowerSeries (v.adicCompletion K)) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [map_pow, map_sub, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
  set Ppoly : Polynomial (v.adicCompletion K) :=
    ∏ s ∈ Finset.range S, (Polynomial.X - Polynomial.C ((s : ℤ) : v.adicCompletion K)) ^ M
  have hP_decay : HasDecay v (Ppoly : PowerSeries (v.adicCompletion K)) ρ
      ((Ppoly.natDegree : ℝ) * ρ) :=
    hasDecay_intPolynomial v Ppoly ρ hρ
      (orderGe_prod_X_sub_int_pow v (Finset.range S) (fun t ↦ (t : ℤ)) M)
  have hF'_shift : OrderGe v (PowerSeries.coeff m (shiftSeries F' s'))
      ((S : ℝ) * (M : ℝ) * ρ - C') := by
    rw [← hfac, hP_poly, shiftSeries_mul hρ hP_decay hG_decay s', shiftSeries_polynomial,
      PowerSeries.coeff_mul]
    refine OrderGe.sum _ _ _ fun x _ ↦ ?_
    have h1 : OrderGe v (PowerSeries.coeff x.1
        ((Polynomial.taylor (s' : v.adicCompletion K) Ppoly : Polynomial (v.adicCompletion K)) :
          PowerSeries (v.adicCompletion K))) 0 := by
      rw [Polynomial.coeff_coe]
      have htay : Polynomial.taylor (s' : v.adicCompletion K) Ppoly =
          Ppoly.comp (Polynomial.X - Polynomial.C ((-s' : ℤ) : v.adicCompletion K)) := by
        rw [Polynomial.taylor_apply]
        simp [sub_eq_add_neg]
      rw [htay]
      exact orderGe_polynomial_comp_X_sub_int v Ppoly (-s') 0
        (orderGe_prod_X_sub_int_pow v (Finset.range S) (fun t ↦ (t : ℤ)) M) x.1
    have h2 : OrderGe v (PowerSeries.coeff x.2 (shiftSeries G s'))
        ((S : ℝ) * (M : ℝ) * ρ - C') := by
      refine ((hG_decay.shiftSeries hρ s') x.2).mono ?_
      have hx2 : (0 : ℝ) ≤ (x.2 : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg x.2) hρ.le
      linarith
    simpa only [zero_add] using h1.mul h2
  have hH_shift : OrderGe v
      (PowerSeries.coeff m (shiftSeries (H : PowerSeries (v.adicCompletion K)) s')) E' := by
    rw [shiftSeries_polynomial, Polynomial.coeff_coe]
    have htay : Polynomial.taylor (s' : v.adicCompletion K) H =
        H.comp (Polynomial.X - Polynomial.C ((-s' : ℤ) : v.adicCompletion K)) := by
      rw [Polynomial.taylor_apply]
      simp [sub_eq_add_neg]
    rw [htay]
    exact orderGe_polynomial_comp_X_sub_int v H (-s') E' hH_ord m
  have hF_eq : shiftSeries F s' =
      shiftSeries F' s' + shiftSeries (H : PowerSeries (v.adicCompletion K)) s' := by
    have hadd : F = F' + (H : PowerSeries (v.adicCompletion K)) := by simp [F']
    conv_lhs => rw [hadd]
    exact shiftSeries_add hρ hF'_decay (hH_decay.mono_const (le_max_right _ _)) s'
  have hmin_eq : (S : ℝ) * (M : ℝ) * ρ - C' = min ((S : ℝ) * (M : ℝ) * ρ - C) E' := by
    simp only [C', max_def, min_def]
    split_ifs <;> linarith
  rw [hF_eq, map_add]
  refine ((hmin_eq ▸ hF'_shift).add (hH_shift.mono (min_le_right _ _))).mono (le_of_eq ?_)
  simp only [E', d₀]
  congr 1; ring

end ShiftAndSchwarz

end NumberField.YuPadic
