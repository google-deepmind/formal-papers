module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLocal
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# Nonarchimedean Order API and `p`-Adic Exp/Log

This module provides the (under standard Lean axioms) nonarchimedean analytic machinery on
`v.adicCompletion K`
required for the `p`-adic extrapolation in Kunrui Yu's bound
`NumberField.yu_padicLogarithms_bound`:

1. `OrderGe v x r` (`x ≠ 0 → r ≤ compOrder v x`) with the `NonarchimedeanRing` instance
   on `v.adicCompletion K`, ultrametric summability, and factorial valuation bounds.
2. `padicExp` and `padicLogOneAdd` on `InExpDisk v p` with exact valuations, `padicExp_add`,
   `padicExp_padicLogOneAdd`, `padicLogOneAdd_mul`, and `padicLogOneAdd_zpow`.
-/

public section

open IsDedekindDomain Filter Topology BigOperators
open scoped NumberField WithZero

namespace NumberField.YuPadic

section OrderGeAPI

variable {K : Type*} [Field K] [NumberField K]

/-- Lower bound `r : ℝ` on the additive `v`-adic order of `x : v.adicCompletion K`
(vacuously satisfied when `x = 0`). -/
def OrderGe (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (r : ℝ) : Prop :=
  x ≠ 0 → r ≤ (compOrder v x : ℝ)

@[simp]
theorem orderGe_zero (v : HeightOneSpectrum (𝓞 K)) (r : ℝ) : OrderGe v 0 r :=
  fun h ↦ absurd rfl h

theorem orderGe_iff (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (r : ℝ) :
    OrderGe v x r ↔ (x ≠ 0 → r ≤ (compOrder v x : ℝ)) := Iff.rfl

theorem OrderGe.le_compOrder {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K} {r : ℝ}
    (h : OrderGe v x r) (hx : x ≠ 0) : r ≤ (compOrder v x : ℝ) := h hx

@[simp]
theorem orderGe_neg_iff (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (r : ℝ) :
    OrderGe v (-x) r ↔ OrderGe v x r := by
  simp [OrderGe]

theorem orderGe_iff_valued_le (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (r : ℝ) :
    OrderGe v x r ↔ Valued.v x ≤ WithZero.exp (-⌈r⌉) := by
  rw [OrderGe, valued_le_exp_neg_iff]
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (Int.ceil_le.mpr (h hx))
  · intro h hx
    exact (Int.le_ceil r).trans (by exact_mod_cast h.resolve_left hx)

theorem OrderGe.mono {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K} {r₁ r₂ : ℝ}
    (h : OrderGe v x r₁) (hle : r₂ ≤ r₁) : OrderGe v x r₂ :=
  fun hx ↦ hle.trans (h hx)

theorem OrderGe.of_int {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K} {m : ℤ}
    (h : Valued.v x ≤ WithZero.exp (-m)) : OrderGe v x (m : ℝ) := by
  rw [orderGe_iff_valued_le, Int.ceil_intCast]
  exact h

theorem OrderGe.valued_le_of_int {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K} {m : ℤ}
    (h : OrderGe v x (m : ℝ)) : Valued.v x ≤ WithZero.exp (-m) := by
  rw [orderGe_iff_valued_le, Int.ceil_intCast] at h
  exact h

theorem OrderGe.add {v : HeightOneSpectrum (𝓞 K)} {x y : v.adicCompletion K} {r : ℝ}
    (hx : OrderGe v x r) (hy : OrderGe v y r) : OrderGe v (x + y) r := by
  rw [orderGe_iff_valued_le] at hx hy ⊢
  exact valued_add_le_exp_neg v hx hy

theorem OrderGe.sub {v : HeightOneSpectrum (𝓞 K)} {x y : v.adicCompletion K} {r : ℝ}
    (hx : OrderGe v x r) (hy : OrderGe v y r) : OrderGe v (x - y) r := by
  rw [orderGe_iff_valued_le] at hx hy ⊢
  exact valued_sub_le_exp_neg v hx hy

theorem OrderGe.mul {v : HeightOneSpectrum (𝓞 K)} {x y : v.adicCompletion K} {r₁ r₂ : ℝ}
    (hx : OrderGe v x r₁) (hy : OrderGe v y r₂) : OrderGe v (x * y) (r₁ + r₂) := by
  intro hxy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  rw [compOrder_mul v hx0 hy0, Int.cast_add]
  exact add_le_add (hx hx0) (hy hy0)

theorem OrderGe.pow {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K} {r : ℝ}
    (hx : OrderGe v x r) (n : ℕ) : OrderGe v (x ^ n) ((n : ℝ) * r) := by
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ih.mul hx

theorem OrderGe.sum {ι : Type*} {v : HeightOneSpectrum (𝓞 K)} (s : Finset ι)
    (f : ι → v.adicCompletion K) (r : ℝ) (hf : ∀ i ∈ s, OrderGe v (f i) r) :
    OrderGe v (∑ i ∈ s, f i) r := by
  rw [orderGe_iff_valued_le]
  exact valued_sum_le_exp_neg v s f ⌈r⌉ fun i hi ↦ (orderGe_iff_valued_le v _ r).mp (hf i hi)

theorem OrderGe.prod {ι : Type*} {v : HeightOneSpectrum (𝓞 K)} (s : Finset ι)
    (f : ι → v.adicCompletion K) (r : ι → ℝ) (hf : ∀ i ∈ s, OrderGe v (f i) (r i)) :
    OrderGe v (∏ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem orderGe_intCast (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    OrderGe v (n : v.adicCompletion K) 0 := by
  rw [orderGe_iff_valued_le]
  simpa using valued_intCast_le_one v n

theorem orderGe_natCast (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    OrderGe v (n : v.adicCompletion K) 0 := by
  simpa using orderGe_intCast v (n : ℤ)

theorem orderGe_one (v : HeightOneSpectrum (𝓞 K)) : OrderGe v 1 0 := by
  simpa using orderGe_natCast v 1

theorem orderGe_div {v : HeightOneSpectrum (𝓞 K)} {x y : v.adicCompletion K} {r₁ r₂ : ℝ}
    (hx : OrderGe v x r₁) (hy0 : y ≠ 0) (hy : (compOrder v y : ℝ) ≤ r₂) :
    OrderGe v (x / y) (r₁ - r₂) := by
  intro hxy
  have hx0 : x ≠ 0 := by
    intro h0
    exact hxy (by simp [h0])
  rw [compOrder_div v hx0 hy0, Int.cast_sub]
  linarith [hx hx0]

/-- `v.adicCompletion K` is a nonarchimedean topological ring, giving unconditional summability
of null sequences and Cauchy products via Mathlib's `NonarchimedeanRing` API. -/
instance adicCompletion_nonarchimedeanRing (v : HeightOneSpectrum (𝓞 K)) :
    NonarchimedeanRing (v.adicCompletion K) where
  is_nonarchimedean U hU := by
    rw [Valued.mem_nhds_zero] at hU
    obtain ⟨γ, hγ⟩ := hU
    refine ⟨{
      toAddSubgroup := {
        carrier := {x : v.adicCompletion K | Valued.v.restrict x < γ.val}
        add_mem' := fun ha hb ↦ lt_of_le_of_lt (Valued.v.restrict.map_add _ _) (max_lt ha hb)
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, map_zero]
          exact Units.zero_lt γ
        neg_mem' := fun ha ↦ by simpa using ha
      }
      isOpen' := Valued.isOpen_ball (v.adicCompletion K) γ.val
    }, hγ⟩

private theorem isClosed_valued_le (v : HeightOneSpectrum (𝓞 K)) (m : ℤ) :
    IsClosed {x : v.adicCompletion K | Valued.v x ≤ WithZero.exp (-m)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  rw [Valued.mem_nhds]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact not_lt_of_ge zero_le hx
  have hxr : Valued.v.restrict x ≠ 0 := by simp [hx0]
  refine ⟨Units.mk0 _ hxr, fun y hy ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hsub : Valued.v (y - x) < Valued.v x := by
    simpa [Valuation.restrict_lt_iff] using hy
  have heq : y = x + (y - x) := by ring
  rw [heq, Valuation.map_add_eq_of_lt_left _ hsub]
  exact hx

theorem OrderGe.tsum {α : Type*} {v : HeightOneSpectrum (𝓞 K)} {f : α → v.adicCompletion K}
    {r : ℝ} (hf_sum : Summable f) (hf : ∀ a, OrderGe v (f a) r) :
    OrderGe v (∑' a, f a) r := by
  rw [orderGe_iff_valued_le]
  have hcl : IsClosed {x : v.adicCompletion K | Valued.v x ≤ WithZero.exp (-⌈r⌉)} :=
    isClosed_valued_le v ⌈r⌉
  have hmem : ∀ s : Finset α,
      (∑ a ∈ s, f a) ∈ {x : v.adicCompletion K | Valued.v x ≤ WithZero.exp (-⌈r⌉)} := by
    intro s
    exact (orderGe_iff_valued_le v _ r).mp (OrderGe.sum s f r fun a _ ↦ hf a)
  exact hcl.mem_of_tendsto hf_sum.hasSum (Eventually.of_forall hmem)

theorem tendsto_zero_of_orderGe {α : Type*} {l : Filter α} (v : HeightOneSpectrum (𝓞 K))
    {f : α → v.adicCompletion K} {g : α → ℝ}
    (hf : ∀ a, OrderGe v (f a) (g a)) (hg : Tendsto g l atTop) :
    Tendsto f l (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero (v.adicCompletion K) ℤᵐ⁰).tendsto_right_iff]
  intro γ _
  set g₀ : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    exact γ.ne_zero ((map_eq_zero MonoidWithZeroHom.ValueGroup₀.embedding).mp h0)
  set m : ℤ := -WithZero.log g₀ + 1
  have hm_lt : WithZero.exp (-m) < g₀ := by
    have hγ : g₀ = WithZero.exp (WithZero.log g₀) := (WithZero.exp_log hg₀_ne).symm
    rw [hγ, WithZero.exp_lt_exp]
    omega
  filter_upwards [hg.eventually_ge_atTop (m : ℝ)] with a ha
  change Valued.v.restrict (f a) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt ((hf a).mono ha).valued_le_of_int hm_lt

theorem summable_of_orderGe_cofinite {α : Type*} (v : HeightOneSpectrum (𝓞 K))
    {f : α → v.adicCompletion K} {g : α → ℝ}
    (hf : ∀ a, OrderGe v (f a) (g a)) (hg : Tendsto g cofinite atTop) :
    Summable f :=
  (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f).mpr
    (tendsto_zero_of_orderGe v hf hg)

theorem summable_of_orderGe_nat (v : HeightOneSpectrum (𝓞 K)) {f : ℕ → v.adicCompletion K}
    {g : ℕ → ℝ} (hf : ∀ n, OrderGe v (f n) (g n)) (hg : Tendsto g atTop atTop) :
    Summable f := by
  refine summable_of_orderGe_cofinite v hf ?_
  rwa [Nat.cofinite_eq_atTop]

theorem summable_of_orderGe_linear (v : HeightOneSpectrum (𝓞 K)) {f : ℕ → v.adicCompletion K}
    {ρ C : ℝ} (hρ : 0 < ρ) (hf : ∀ n, OrderGe v (f n) ((n : ℝ) * ρ - C)) :
    Summable f := by
  refine summable_of_orderGe_nat v hf ?_
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const hρ).atTop_add tendsto_const_nhds

theorem compOrder_tsum_eq_head (v : HeightOneSpectrum (𝓞 K)) {f : ℕ → v.adicCompletion K}
    (hf_sum : Summable f) (h0 : f 0 ≠ 0)
    (htail : ∀ n ≥ 1, OrderGe v (f n) ((compOrder v (f 0) : ℝ) + 1)) :
    (∑' n, f n) ≠ 0 ∧ compOrder v (∑' n, f n) = compOrder v (f 0) := by
  rw [hf_sum.tsum_eq_zero_add]
  have hshift_sum : Summable (fun n ↦ f (n + 1)) := (summable_nat_add_iff 1).mpr hf_sum
  have htail_ge : OrderGe v (∑' n, f (n + 1)) ((compOrder v (f 0) : ℝ) + 1) :=
    OrderGe.tsum hshift_sum fun n ↦ htail (n + 1) (Nat.succ_pos n)
  have hlt : Valued.v (∑' n, f (n + 1)) < Valued.v (f 0) := by
    rw [valued_eq_exp_neg_compOrder v h0]
    have hm : Valued.v (∑' n, f (n + 1)) ≤ WithZero.exp (-(compOrder v (f 0) + 1)) := by
      have hcast : ((compOrder v (f 0) + 1 : ℤ) : ℝ) = (compOrder v (f 0) : ℝ) + 1 := by
        push_cast; ring
      exact (hcast ▸ htail_ge).valued_le_of_int
    exact lt_of_le_of_lt hm (WithZero.exp_lt_exp.mpr (by omega))
  exact compOrder_add_eq_left_of_lt v h0 hlt

/-- Elementary prime-power inequality `(p - 1) * a ≤ p ^ a - 1` for `p ≥ 2`. -/
private theorem pred_mul_le_pow_sub_one {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    (p - 1) * a ≤ p ^ a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hpow : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
    have hpow1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow (a + 1) p (by omega)
    rw [pow_succ']
    have h1 : p * p ^ a - 1 = p * (p ^ a - 1) + (p - 1) := by
      have hdist := Nat.mul_sub_left_distrib p (p ^ a) 1
      have hle : p ≤ p * p ^ a := Nat.le_mul_of_pos_right p (by omega)
      rw [mul_one] at hdist
      omega
    rw [h1, mul_add, mul_one]
    have hp1 : 1 ≤ p := by omega
    nlinarith

/-- For every `k ≥ 1`, `(p - 1) * v_p(k) ≤ k - 1`. -/
theorem pred_mul_multiplicity_le_sub_one {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    (p - 1) * multiplicity p k ≤ k - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ multiplicity p k ∣ k :=
    (multiplicity_dvd_iff_le (p := p) (by omega)).mpr le_rfl
  have hle : p ^ multiplicity p k ≤ k := Nat.le_of_dvd (by omega) hdvd
  have h1 := pred_mul_le_pow_sub_one hp.two_le (multiplicity p k)
  omega

/-- For every `k ≥ 1`, `v_p(k) ≤ Nat.log p k`. -/
theorem multiplicity_le_natLog {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    multiplicity p k ≤ Nat.log p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ multiplicity p k ∣ k :=
    (multiplicity_dvd_iff_le (p := p) (by omega)).mpr le_rfl
  exact Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_dvd (by omega) hdvd)

/-- Real upper bound on `ord_v(k!)` from Legendre's formula:
`ord_v(k!) ≤ e * k / (p - 1)`. -/
theorem compOrder_factorial_le (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) (k : ℕ) :
    (compOrder v (k.factorial : v.adicCompletion K) : ℝ) ≤
      (v.asIdeal.ramificationIdx ℤ : ℝ) * (k : ℝ) / ((p : ℝ) - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [compOrder_natCast_eq v hp hv (Nat.factorial_ne_zero k)]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hleg : (p - 1) * multiplicity p k.factorial ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk.ne').le
  have hlegR : ((p : ℝ) - 1) * (multiplicity p k.factorial : ℝ) ≤ (k : ℝ) := by
    have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have h' : (((p - 1) * multiplicity p k.factorial : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hleg
    rw [Nat.cast_mul, hp1N] at h'
    exact h'
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, le_div_iff₀ hp1]
  have he0 : (0 : ℝ) ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Real upper bound on `ord_v(k)` for `k ≥ 1`: `ord_v(k) ≤ e * (k - 1) / (p - 1)`. -/
theorem compOrder_natCast_le_div_pred (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {k : ℕ} (hk : 1 ≤ k) :
    (compOrder v (k : v.adicCompletion K) : ℝ) ≤
      (v.asIdeal.ramificationIdx ℤ : ℝ) * ((k : ℝ) - 1) / ((p : ℝ) - 1) := by
  rw [compOrder_natCast_eq v hp hv (by omega)]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hle := pred_mul_multiplicity_le_sub_one hp hk
  have hleR : ((p : ℝ) - 1) * (multiplicity p k : ℝ) ≤ (k : ℝ) - 1 := by
    have hp1N : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have hk1N : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    have h' : (((p - 1) * multiplicity p k : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [Nat.cast_mul, hp1N, hk1N] at h'
    exact h'
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, le_div_iff₀ hp1]
  have he0 : (0 : ℝ) ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Real upper bound on `ord_v(k)` for `k ≥ 1` via `Nat.log p k`. -/
theorem compOrder_natCast_le_log (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {k : ℕ} (hk : 1 ≤ k) :
    (compOrder v (k : v.adicCompletion K) : ℝ) ≤
      (v.asIdeal.ramificationIdx ℤ : ℝ) * (Nat.log p k : ℝ) := by
  rw [compOrder_natCast_eq v hp hv (by omega), Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have hle : (multiplicity p k : ℝ) ≤ (Nat.log p k : ℝ) := by
    exact_mod_cast multiplicity_le_natLog hp hk
  have he0 : (0 : ℝ) ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left hle he0

end OrderGeAPI

section PadicExpLog

variable {K : Type*} [Field K] [NumberField K]

/-- Open convergence disk `{z | ord_v(z) > e / (p - 1)}` for `padicExp` on `v.adicCompletion K`. -/
def InExpDisk (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (z : v.adicCompletion K) : Prop :=
  z = 0 ∨ (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v z

@[simp]
theorem inExpDisk_zero (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) : InExpDisk v p 0 :=
  Or.inl rfl

@[simp]
theorem inExpDisk_neg_iff (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (z : v.adicCompletion K) :
    InExpDisk v p (-z) ↔ InExpDisk v p z := by
  simp [InExpDisk]

theorem inExpDisk_iff (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (z : v.adicCompletion K) :
    InExpDisk v p z ↔
      z = 0 ∨ (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v z := by rfl

theorem InExpDisk.add {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    {x y : v.adicCompletion K} (hx : InExpDisk v p x) (hy : InExpDisk v p y) :
    InExpDisk v p (x + y) := by
  rcases eq_or_ne (x + y) 0 with h0 | hne
  · exact Or.inl h0
  · right
    rcases hx with rfl | hx
    · simpa using hy.resolve_left (by simpa using hne)
    rcases hy with rfl | hy
    · simpa using hx
    have hmin : Valued.v (x + y) ≤ WithZero.exp (-min (compOrder v x) (compOrder v y)) := by
      refine valued_add_le_exp_neg v ?_ ?_
      · rw [valued_le_exp_neg_iff]; right; exact min_le_left _ _
      · rw [valued_le_exp_neg_iff]; right; exact min_le_right _ _
    have hle : min (compOrder v x) (compOrder v y) ≤ compOrder v (x + y) :=
      ((valued_le_exp_neg_iff v (x + y) _).mp hmin).resolve_left hne
    have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
    rcases le_total (compOrder v x) (compOrder v y) with hxy | hyx
    · rw [min_eq_left hxy] at hle; nlinarith
    · rw [min_eq_right hyx] at hle; nlinarith

theorem InExpDisk.sub {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    {x y : v.adicCompletion K} (hx : InExpDisk v p x) (hy : InExpDisk v p y) :
    InExpDisk v p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hp ((inExpDisk_neg_iff v p y).mpr hy)

theorem InExpDisk.mul_intCast {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    {z : v.adicCompletion K} (hz : InExpDisk v p z) (m : ℤ) :
    InExpDisk v p ((m : v.adicCompletion K) * z) := by
  rcases eq_or_ne ((m : v.adicCompletion K) * z) 0 with h0 | hne
  · exact Or.inl h0
  · right
    have hm0 : (m : v.adicCompletion K) ≠ 0 := left_ne_zero_of_mul hne
    have hz0 : z ≠ 0 := right_ne_zero_of_mul hne
    have hzm : 0 ≤ compOrder v (m : v.adicCompletion K) := by
      have := (orderGe_intCast v m) hm0
      exact_mod_cast this
    rw [compOrder_mul v hm0 hz0]
    have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
    have hz' := hz.resolve_left hz0
    nlinarith

theorem InExpDisk.mul {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    {x y : v.adicCompletion K} (hx : InExpDisk v p x) (hy : InExpDisk v p y) :
    InExpDisk v p (x * y) := by
  rcases eq_or_ne (x * y) 0 with h0 | hne
  · exact Or.inl h0
  · right
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
    have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
    have he0 : (0 : ℤ) ≤ (v.asIdeal.ramificationIdx ℤ : ℤ) := Nat.cast_nonneg _
    have hy' : 0 ≤ compOrder v y := by
      have := hy.resolve_left hy0
      nlinarith
    rw [compOrder_mul v hx0 hy0]
    have hx' := hx.resolve_left hx0
    nlinarith

/-- Lower bound `δ > 0` for `ord_v(z) - e / (p - 1)` when `z ∈ InExpDisk v p` and `z ≠ 0`. -/
theorem InExpDisk.margin_pos {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    {z : v.adicCompletion K} (hz : InExpDisk v p z) (hz0 : z ≠ 0) :
    0 < (compOrder v z : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hlt : (v.asIdeal.ramificationIdx ℤ : ℝ) < ((p : ℝ) - 1) * (compOrder v z : ℝ) := by
    exact_mod_cast hz.resolve_left hz0
  rw [sub_pos, div_lt_iff₀ hp1]
  linarith

/-- The `v`-adic exponential series `∑' k, z^k / k!` on `v.adicCompletion K`. -/
noncomputable def padicExp (v : HeightOneSpectrum (𝓞 K)) (z : v.adicCompletion K) :
    v.adicCompletion K :=
  ∑' k : ℕ, z ^ k / (k.factorial : v.adicCompletion K)

theorem padicExp_eq_tsum (v : HeightOneSpectrum (𝓞 K)) (z : v.adicCompletion K) :
    padicExp v z = ∑' k : ℕ, z ^ k / (k.factorial : v.adicCompletion K) := by
  rw [padicExp]

/-- The `v`-adic logarithm `log(1 + y) = ∑' k, coeff k (PowerSeries.log K_v) * y^k`. -/
noncomputable def padicLogOneAdd (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K) :
    v.adicCompletion K :=
  ∑' k : ℕ, PowerSeries.coeff k (PowerSeries.log (v.adicCompletion K)) * y ^ k

@[simp]
theorem padicExp_zero (v : HeightOneSpectrum (𝓞 K)) : padicExp v 0 = 1 := by
  rw [padicExp, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

@[simp]
theorem padicLogOneAdd_zero (v : HeightOneSpectrum (𝓞 K)) : padicLogOneAdd v 0 = 0 := by
  rw [padicLogOneAdd]
  have hzero :
      (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.log (v.adicCompletion K)) *
        (0 : v.adicCompletion K) ^ k) = fun _ ↦ 0 := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_pow hk]
  rw [hzero, tsum_zero]

theorem orderGe_exp_term (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K} {r : ℝ}
    (hz : OrderGe v z r) (k : ℕ) :
    OrderGe v (z ^ k / (k.factorial : v.adicCompletion K))
      ((k : ℝ) * (r - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1))) := by
  have h1 := orderGe_div (hz.pow k) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (compOrder_factorial_le v hp hv k)
  refine h1.mono (le_of_eq ?_)
  ring

theorem summable_padicExp (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) :
    Summable fun k : ℕ ↦ z ^ k / (k.factorial : v.adicCompletion K) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · refine summable_of_orderGe_linear v (C := 0) (hz.margin_pos hp hz0) fun k ↦ ?_
    simpa only [sub_zero] using orderGe_exp_term v hp hv (fun _ ↦ le_rfl) k

/-- Functional equation `padicExp v (x + y) = padicExp v x * padicExp v y` on `InExpDisk v p`. -/
theorem padicExp_add (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {x y : v.adicCompletion K}
    (hx : InExpDisk v p x) (hy : InExpDisk v p y) :
    padicExp v (x + y) = padicExp v x * padicExp v y := by
  have hxs := summable_padicExp v hp hv hx
  have hys := summable_padicExp v hp hv hy
  have hprod := hxs.mul_of_nonarchimedean hys
  rw [padicExp, padicExp, padicExp, hxs.tsum_mul_tsum_eq_tsum_sum_range hys hprod]
  refine tsum_congr fun n ↦ ?_
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : v.adicCompletion K) * (k.factorial : v.adicCompletion K) *
      ((n - k).factorial : v.adicCompletion K) = (n.factorial : v.adicCompletion K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnf : (n.factorial : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hnf, hkf, hnkf]
  linear_combination (x ^ k * y ^ (n - k)) * hch

/-- Exact valuation of `padicExp v z - 1` on `InExpDisk v p`:
for `z ≠ 0`, `padicExp v z ≠ 1` and `compOrder v (padicExp v z - 1) = compOrder v z`. -/
theorem padicExp_sub_one_compOrder (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) (hz0 : z ≠ 0) :
    padicExp v z ≠ 1 ∧ compOrder v (padicExp v z - 1) = compOrder v z := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsum := summable_padicExp v hp hv hz
  have hsplit : padicExp v z - 1 =
      ∑' k : ℕ, z ^ (k + 1) / ((k + 1).factorial : v.adicCompletion K) := by
    rw [padicExp, hsum.tsum_eq_zero_add]
    simp
  have hshift : Summable fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : v.adicCompletion K) :=
    (summable_nat_add_iff 1).mpr hsum
  have hhead : z ^ (0 + 1) / ((0 + 1).factorial : v.adicCompletion K) = z := by simp
  have hres := compOrder_tsum_eq_head v hshift (by rwa [hhead]) ?_
  · rw [hhead, ← hsplit] at hres
    exact ⟨sub_ne_zero.mp hres.1, hres.2⟩
  · intro k hk
    rw [hhead]
    have hlt_int : (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v z :=
      hz.resolve_left hz0
    have hleg : (p - 1) * multiplicity p (k + 1).factorial ≤ k := by
      have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero k)
      rw [Nat.succ_eq_add_one] at h
      omega
    have hterm : OrderGe v (z ^ (k + 1) / ((k + 1).factorial : v.adicCompletion K))
        ((compOrder v z : ℝ) + 1) := by
      intro hne
      have hkf : ((k + 1).factorial : v.adicCompletion K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [compOrder_div v (pow_ne_zero _ hz0) hkf, compOrder_pow,
        compOrder_natCast_eq v hp hv (Nat.factorial_ne_zero _)]
      have hgoal : compOrder v z + 1 ≤
          ((k + 1 : ℕ) : ℤ) * compOrder v z -
            (v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p (k + 1).factorial : ℤ) := by
        have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
        have hlegZ : ((p : ℤ) - 1) * (multiplicity p (k + 1).factorial : ℤ) ≤ (k : ℤ) := by
          have hp1N : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
            rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
          have h' : (((p - 1) * multiplicity p (k + 1).factorial : ℕ) : ℤ) ≤ (k : ℤ) := by
            exact_mod_cast hleg
          rw [Nat.cast_mul, hp1N] at h'
          exact h'
        have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        have he0 : (0 : ℤ) ≤ (v.asIdeal.ramificationIdx ℤ : ℤ) := Nat.cast_nonneg _
        have h1 : ((p : ℤ) - 1) *
            ((v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p (k + 1).factorial : ℤ)) ≤
            (v.asIdeal.ramificationIdx ℤ : ℤ) * (k : ℤ) := by nlinarith
        have h2 : (v.asIdeal.ramificationIdx ℤ : ℤ) * (k : ℤ) <
            ((p : ℤ) - 1) * ((k : ℤ) * compOrder v z) := by nlinarith
        have hlt :
            (v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p (k + 1).factorial : ℤ) <
              (k : ℤ) * compOrder v z := by nlinarith
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast hgoal
    exact hterm

theorem padicExp_sub_one_inExpDisk (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) : InExpDisk v p (padicExp v z - 1) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have h := padicExp_sub_one_compOrder v hp hv hz hz0
    right
    rw [h.2]
    exact hz.resolve_left hz0

theorem padicExp_ne_zero (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) : padicExp v z ≠ 0 := by
  intro h0
  have h1 : padicExp v z * padicExp v (-z) = 1 := by
    rw [← padicExp_add v hp hv hz ((inExpDisk_neg_iff v p z).mpr hz),
      add_neg_cancel, padicExp_zero]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem padicExp_neg (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) : padicExp v (-z) = (padicExp v z)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← padicExp_add v hp hv ((inExpDisk_neg_iff v p z).mpr hz) hz, neg_add_cancel, padicExp_zero]

theorem padicExp_zsmul (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) (m : ℤ) :
    padicExp v ((m : v.adicCompletion K) * z) = (padicExp v z) ^ m := by
  have hnat : ∀ n : ℕ, padicExp v ((n : v.adicCompletion K) * z) = (padicExp v z) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnz : InExpDisk v p ((n : v.adicCompletion K) * z) := by
        simpa using hz.mul_intCast hp (n : ℤ)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        padicExp_add v hp hv hnz hz, ih, pow_succ]
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, Int.cast_natCast, zpow_natCast]
    exact hnat m.natAbs
  · have hnz : InExpDisk v p ((m.natAbs : v.adicCompletion K) * z) := by
      simpa using hz.mul_intCast hp (m.natAbs : ℤ)
    rw [hm, Int.cast_neg, Int.cast_natCast, neg_mul,
      padicExp_neg v hp hv hnz, hnat m.natAbs, zpow_neg, zpow_natCast]

theorem padicExp_injective (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {x y : v.adicCompletion K}
    (hx : InExpDisk v p x) (hy : InExpDisk v p y) (heq : padicExp v x = padicExp v y) :
    x = y := by
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h1 : padicExp v (x - y) = 1 := by
    rw [sub_eq_add_neg, padicExp_add v hp hv hx ((inExpDisk_neg_iff v p y).mpr hy),
      padicExp_neg v hp hv hy, heq, mul_inv_cancel₀ (padicExp_ne_zero v hp hv hy)]
  exact (padicExp_sub_one_compOrder v hp hv (hx.sub hp hy) hsub).1 h1

theorem orderGe_log_term (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) (y : v.adicCompletion K)
    {k : ℕ} (hk : 1 ≤ k) :
    OrderGe v (PowerSeries.coeff k (PowerSeries.log (v.adicCompletion K)) * y ^ k)
      ((compOrder v y : ℝ) +
        ((k : ℝ) - 1) *
          ((compOrder v y : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1))) := by
  rw [PowerSeries.coeff_log, ite_eq_right (by omega), map_div₀, map_pow, map_neg, map_one,
    map_natCast, div_mul_eq_mul_div]
  have hnum : OrderGe v ((-1 : v.adicCompletion K) ^ (k + 1) * y ^ k)
      ((k : ℝ) * (compOrder v y : ℝ)) := by
    have h1 : OrderGe v ((-1 : v.adicCompletion K) ^ (k + 1)) 0 := by
      simpa using (orderGe_intCast v (-1)).pow (k + 1)
    have h2 : OrderGe v (y ^ k) ((k : ℝ) * (compOrder v y : ℝ)) :=
      (show OrderGe v y (compOrder v y : ℝ) from fun _ ↦ le_rfl).pow k
    simpa only [zero_add] using h1.mul h2
  have hdiv := orderGe_div hnum (Nat.cast_ne_zero.mpr (by omega))
    (compOrder_natCast_le_div_pred v hp hv hk)
  refine hdiv.mono (le_of_eq ?_)
  ring

theorem summable_padicLogOneAdd (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y : v.adicCompletion K}
    (hy : InExpDisk v p y) :
    Summable fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.log (v.adicCompletion K)) * y ^ k := by
  rcases eq_or_ne y 0 with rfl | hy0
  · refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_pow hk]
  · set δ : ℝ := (compOrder v y : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)
    have hδ : 0 < δ := hy.margin_pos hp hy0
    refine summable_of_orderGe_linear v (ρ := δ)
      (C := δ - (compOrder v y : ℝ)) hδ fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine (orderGe_log_term v hp hv y hk).mono (le_of_eq ?_)
      simp only [δ]; ring

theorem padicLogOneAdd_compOrder (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y : v.adicCompletion K}
    (hy : InExpDisk v p y) (hy0 : y ≠ 0) :
    padicLogOneAdd v y ≠ 0 ∧ compOrder v (padicLogOneAdd v y) = compOrder v y := by
  have hsum := summable_padicLogOneAdd v hp hv hy
  have hsplit : padicLogOneAdd v y =
      ∑' k : ℕ,
        PowerSeries.coeff (k + 1) (PowerSeries.log (v.adicCompletion K)) * y ^ (k + 1) := by
    rw [padicLogOneAdd, hsum.tsum_eq_zero_add]
    simp
  have hshift : Summable fun k : ℕ ↦
      PowerSeries.coeff (k + 1) (PowerSeries.log (v.adicCompletion K)) * y ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hhead : PowerSeries.coeff 1 (PowerSeries.log (v.adicCompletion K)) * y ^ 1 = y := by
    simp
  have hres := compOrder_tsum_eq_head v hshift (by simpa [hhead] using hy0) ?_
  · rw [hhead, ← hsplit] at hres
    exact hres
  · intro k hk
    rw [hhead]
    rw [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero k), map_div₀, map_pow, map_neg,
      map_one, map_natCast, div_mul_eq_mul_div]
    intro hne
    have hkf : ((k + 1 : ℕ) : v.adicCompletion K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpow0 : ((-1 : v.adicCompletion K) ^ (k + 1 + 1)) * y ^ (k + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hy0)
    rw [compOrder_div v hpow0 hkf,
      compOrder_mul v (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hy0),
      compOrder_pow, compOrder_pow, compOrder_neg, compOrder_one, mul_zero, zero_add,
      compOrder_natCast_eq v hp hv (Nat.succ_ne_zero k)]
    have hlt_int : (v.asIdeal.ramificationIdx ℤ : ℤ) < ((p : ℤ) - 1) * compOrder v y :=
      hy.resolve_left hy0
    have hle := pred_mul_multiplicity_le_sub_one hp (Nat.succ_pos k)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hle
    have hleZ : ((p : ℤ) - 1) * (multiplicity p (k + 1) : ℤ) ≤ (k : ℤ) := by
      have hp1N : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have h' : (((p - 1) * multiplicity p (k + 1) : ℕ) : ℤ) ≤ (k : ℤ) := by
        exact_mod_cast hle
      rw [Nat.cast_mul, hp1N] at h'
      exact h'
    have hgoal : compOrder v y + 1 ≤
        ((k + 1 : ℕ) : ℤ) * compOrder v y -
          (v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p (k + 1) : ℤ) := by
      have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
      have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have he0 : (0 : ℤ) ≤ (v.asIdeal.ramificationIdx ℤ : ℤ) := Nat.cast_nonneg _
      have h1 : ((p : ℤ) - 1) *
          ((v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p (k + 1) : ℤ)) ≤
          (v.asIdeal.ramificationIdx ℤ : ℤ) * (k : ℤ) := by nlinarith
      have h2 : (v.asIdeal.ramificationIdx ℤ : ℤ) * (k : ℤ) <
          ((p : ℤ) - 1) * ((k : ℤ) * compOrder v y) := by nlinarith
      have hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p (k + 1) : ℤ) <
          (k : ℤ) * compOrder v y := by nlinarith
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact_mod_cast hgoal

theorem padicLogOneAdd_inExpDisk (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y : v.adicCompletion K}
    (hy : InExpDisk v p y) : InExpDisk v p (padicLogOneAdd v y) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have h := padicLogOneAdd_compOrder v hp hv hy hy0
    right
    rw [h.2]
    exact hy.resolve_left hy0

private theorem coeff_log_pow_eq_zero_of_lt (R : Type*) [CommRing R] [Algebra ℚ R]
    {m N : ℕ} (h : N < m) :
    PowerSeries.coeff N ((PowerSeries.log R) ^ m) = 0 := by
  induction m generalizing N with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with hx2 | hx2
    · simp [hx2]
    · rw [ih (by omega), zero_mul]

private theorem orderGe_log_pow_coeff_mul_pow (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (hp : p.Prime) (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    (y : v.adicCompletion K) (m N : ℕ) :
    OrderGe v (PowerSeries.coeff N ((PowerSeries.log (v.adicCompletion K)) ^ m) * y ^ N)
      ((m : ℝ) * (compOrder v y : ℝ) +
        ((N : ℝ) - (m : ℝ)) *
          ((compOrder v y : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1))) := by
  set δ : ℝ := (compOrder v y : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)
  induction m generalizing N with
  | zero =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp [orderGe_one]
    · simp [PowerSeries.coeff_one, hN]
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
    refine OrderGe.sum _ _ _ fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with hx2 | hx2
    · simp [hx2]
    · have hpow : y ^ N = y ^ x.1 * y ^ x.2 := by rw [← pow_add, hx]
      have hmul_eq :
          PowerSeries.coeff x.1 (PowerSeries.log (v.adicCompletion K) ^ m) *
              PowerSeries.coeff x.2 (PowerSeries.log (v.adicCompletion K)) * y ^ N =
            (PowerSeries.coeff x.1 (PowerSeries.log (v.adicCompletion K) ^ m) * y ^ x.1) *
              (PowerSeries.coeff x.2 (PowerSeries.log (v.adicCompletion K)) * y ^ x.2) := by
        rw [hpow]; ring
      rw [hmul_eq]
      have h1 := ih x.1
      have h2 := orderGe_log_term v hp hv y hx2
      refine (h1.mul h2).mono (le_of_eq ?_)
      have hNcast : (N : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by exact_mod_cast hx.symm
      rw [hNcast, Nat.cast_add, Nat.cast_one]
      simp only [δ]; ring

private theorem padicLogOneAdd_pow_eq_tsum (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y : v.adicCompletion K}
    (hy : InExpDisk v p y) (hy0 : y ≠ 0) (m : ℕ) :
    (padicLogOneAdd v y) ^ m =
      ∑' N : ℕ, PowerSeries.coeff N ((PowerSeries.log (v.adicCompletion K)) ^ m) * y ^ N := by
  set δ : ℝ := (compOrder v y : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)
  have hδ : 0 < δ := hy.margin_pos hp hy0
  have hsum_m : ∀ k : ℕ,
      Summable fun N : ℕ ↦
        PowerSeries.coeff N ((PowerSeries.log (v.adicCompletion K)) ^ k) * y ^ N := by
    intro k
    refine summable_of_orderGe_linear v (ρ := δ)
      (C := (k : ℝ) * δ - (k : ℝ) * (compOrder v y : ℝ)) hδ fun N ↦ ?_
    refine (orderGe_log_pow_coeff_mul_pow v hp hv y k N).mono (le_of_eq ?_)
    simp only [δ]; ring
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0]
    · simp
    · intro N hN; simp [PowerSeries.coeff_one, hN]
  | succ m ih =>
    rw [pow_succ, ih, padicLogOneAdd]
    have h1 := hsum_m m
    have h2 := summable_padicLogOneAdd v hp hv hy
    have hprod := h1.mul_of_nonarchimedean h2
    rw [h1.tsum_mul_tsum_eq_tsum_sum_range h2 hprod]
    refine tsum_congr fun N ↦ ?_
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (PowerSeries.log (v.adicCompletion K) ^ m) *
          PowerSeries.coeff j (PowerSeries.log (v.adicCompletion K)) * y ^ N)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : y ^ N = y ^ k * y ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow]
    ring

private theorem sum_coeff_exp_mul_coeff_log_pow (R : Type*) [Field R] [Algebra ℚ R] (N : ℕ) :
    ∑ d ∈ Finset.range (N + 1),
        PowerSeries.coeff N ((PowerSeries.log R) ^ d) / (d.factorial : R) =
      PowerSeries.coeff N (1 + PowerSeries.X : PowerSeries R) := by
  have hsubst := congrArg (PowerSeries.coeff N) (PowerSeries.subst_exp_log R)
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.log] at hsubst
  have hfs :
      finsum (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.exp R) •
        PowerSeries.coeff N (PowerSeries.log R ^ d)) =
      ∑ d ∈ Finset.range (N + 1),
        PowerSeries.coeff d (PowerSeries.exp R) *
          PowerSeries.coeff N (PowerSeries.log R ^ d) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
    · simp [smul_eq_mul]
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hd (by simp [coeff_log_pow_eq_zero_of_lt _ (by omega : N < d)])
  rw [hfs] at hsubst
  rw [← hsubst]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, one_div, div_eq_mul_inv, mul_comm]

/-- Fundamental inverse identity `padicExp v (padicLogOneAdd v y) = 1 + y` on `InExpDisk v p`. -/
theorem padicExp_padicLogOneAdd (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y : v.adicCompletion K}
    (hy : InExpDisk v p y) :
    padicExp v (padicLogOneAdd v y) = 1 + y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  set δ : ℝ := (compOrder v y : ℝ) - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)
  have hδ : 0 < δ := hy.margin_pos hp hy0
  let a : ℕ × ℕ → v.adicCompletion K := fun p' ↦
    PowerSeries.coeff p'.2 ((PowerSeries.log (v.adicCompletion K)) ^ p'.1) * y ^ p'.2 /
      (p'.1.factorial : v.adicCompletion K)
  have ha_zero : ∀ m N : ℕ, N < m → a (m, N) = 0 := by
    intro m N hlt
    simp [a, coeff_log_pow_eq_zero_of_lt _ hlt]
  have ha_ord : ∀ p' : ℕ × ℕ, OrderGe v (a p') ((max p'.1 p'.2 : ℕ) * δ) := by
    rintro ⟨m, N⟩
    by_cases hlt : N < m
    · rw [ha_zero m N hlt]
      exact orderGe_zero v _
    · have hmax : max m N = N := max_eq_right (not_lt.mp hlt)
      rw [hmax]
      have h1 := orderGe_div (orderGe_log_pow_coeff_mul_pow v hp hv y m N)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (compOrder_factorial_le v hp hv m)
      refine h1.mono (le_of_eq ?_)
      simp only [δ]; ring
  have ha_summable : Summable a := by
    refine summable_of_orderGe_cofinite v ha_ord ?_
    rw [tendsto_atTop]
    intro M
    obtain ⟨B, hB⟩ := exists_nat_gt (M / δ)
    rw [Filter.eventually_cofinite]
    refine ((Set.finite_lt_nat B).prod (Set.finite_lt_nat B)).subset ?_
    rintro ⟨m, N⟩ hnot
    simp only [Set.mem_ofPred_eq, not_le] at hnot
    have hltB : max m N < B := by
      by_contra hge
      have hB_le : (B : ℝ) ≤ (max m N : ℕ) := by exact_mod_cast not_lt.mp hge
      have hM_lt : M < (B : ℝ) * δ := (div_lt_iff₀ hδ).mp hB
      nlinarith
    exact ⟨lt_of_le_of_lt (le_max_left m N) hltB, lt_of_le_of_lt (le_max_right m N) hltB⟩
  have hinner_m : ∀ m : ℕ,
      (padicLogOneAdd v y) ^ m / (m.factorial : v.adicCompletion K) = ∑' N : ℕ, a (m, N) := by
    intro m
    rw [padicLogOneAdd_pow_eq_tsum v hp hv hy hy0 m, ← tsum_div_const]
  have hinner_N : ∀ N : ℕ,
      (∑' m : ℕ, a (m, N)) =
        PowerSeries.coeff N (1 + PowerSeries.X : PowerSeries (v.adicCompletion K)) * y ^ N := by
    intro N
    have hfin_supp : ∀ m ∉ Finset.range (N + 1), a (m, N) = 0 := by
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      exact ha_zero m N (by omega)
    rw [tsum_eq_sum hfin_supp, ← sum_coeff_exp_mul_coeff_log_pow (v.adicCompletion K) N,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [a, div_mul_eq_mul_div]
  have hrow : ∀ m : ℕ, Summable fun N : ℕ ↦ a (m, N) := fun m ↦
    summable_of_orderGe_linear v (ρ := δ) (C := 0) hδ fun N ↦
      (ha_ord (m, N)).mono (by
        have hle : (N : ℝ) ≤ (max m N : ℕ) := by exact_mod_cast le_max_right m N
        nlinarith)
  have hcol : ∀ N : ℕ, Summable fun m : ℕ ↦ a (m, N) := fun N ↦
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      exact ha_zero m N (by omega)
  calc padicExp v (padicLogOneAdd v y)
      = ∑' m : ℕ, ∑' N : ℕ, a (m, N) := by
          rw [padicExp]
          exact tsum_congr hinner_m
    _ = ∑' N : ℕ, ∑' m : ℕ, a (m, N) :=
          (Summable.tsum_comm' (f := fun m N ↦ a (m, N)) ha_summable hrow hcol).symm
    _ = ∑' N : ℕ,
          PowerSeries.coeff N (1 + PowerSeries.X : PowerSeries (v.adicCompletion K)) * y ^ N :=
        tsum_congr hinner_N
    _ = 1 + y := by
        rw [tsum_eq_sum (s := Finset.range 2)]
        · simp [Finset.sum_range_succ]
        · intro N hN
          rw [Finset.mem_range, not_lt] at hN
          have h1 : N ≠ 0 := by omega
          have h2 : N ≠ 1 := by omega
          simp [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, h1, h2]

theorem padicLogOneAdd_padicExp (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {z : v.adicCompletion K}
    (hz : InExpDisk v p z) :
    padicLogOneAdd v (padicExp v z - 1) = z := by
  have hy := padicExp_sub_one_inExpDisk v hp hv hz
  refine padicExp_injective v hp hv (padicLogOneAdd_inExpDisk v hp hv hy) hz ?_
  rw [padicExp_padicLogOneAdd v hp hv hy]
  ring

theorem padicLogOneAdd_mul (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y₁ y₂ : v.adicCompletion K}
    (hy₁ : InExpDisk v p y₁) (hy₂ : InExpDisk v p y₂) :
    padicLogOneAdd v (y₁ + y₂ + y₁ * y₂) =
      padicLogOneAdd v y₁ + padicLogOneAdd v y₂ := by
  have hy12 : InExpDisk v p (y₁ + y₂ + y₁ * y₂) :=
    (hy₁.add hp hy₂).add hp (hy₁.mul hp hy₂)
  refine padicExp_injective v hp hv (padicLogOneAdd_inExpDisk v hp hv hy12)
    ((padicLogOneAdd_inExpDisk v hp hv hy₁).add hp (padicLogOneAdd_inExpDisk v hp hv hy₂)) ?_
  rw [padicExp_padicLogOneAdd v hp hv hy12,
    padicExp_add v hp hv (padicLogOneAdd_inExpDisk v hp hv hy₁)
      (padicLogOneAdd_inExpDisk v hp hv hy₂),
    padicExp_padicLogOneAdd v hp hv hy₁, padicExp_padicLogOneAdd v hp hv hy₂]
  ring

theorem padicLogOneAdd_zpow (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {y : v.adicCompletion K}
    (hy : InExpDisk v p y) (m : ℤ) :
    padicLogOneAdd v ((1 + y) ^ m - 1) = (m : v.adicCompletion K) * padicLogOneAdd v y := by
  have hl := padicLogOneAdd_inExpDisk v hp hv hy
  have h1y : (1 + y) ^ m = padicExp v ((m : v.adicCompletion K) * padicLogOneAdd v y) := by
    rw [padicExp_zsmul v hp hv hl m, padicExp_padicLogOneAdd v hp hv hy]
  rw [h1y]
  exact padicLogOneAdd_padicExp v hp hv (hl.mul_intCast hp m)

end PadicExpLog


end NumberField.YuPadic
