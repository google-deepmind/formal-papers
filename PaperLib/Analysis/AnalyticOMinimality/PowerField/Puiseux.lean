/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

/-!
# Real Puiseux Germs and Root-Splitting at `0⁺`

Develops the field of convergent real Puiseux germs at `0⁺`:
`Real.IsPuiseuxWith p g` holds when `p > 0` and `g (t ^ p) = t ^ m * h t` near `0⁺` for some
`m : ℤ` and `h` real-analytic at `0`; `Real.IsPuiseuxAtZero g` asserts `∃ p, IsPuiseuxWith p g`.

Using real analytic Weierstrass preparation (`AnalyticAt.exists_weierstrassPreparation_real`),
Tschirnhaus translation, minimal Newton slopes, and Cauchy root bounds, we prove the uniform-bound
real Puiseux root-splitting theorem (`Real.exists_finset_puiseux_roots_with` and
`Real.exists_finset_puiseux_roots`) by strong induction on polynomial degree.

## Main declarations

* `Real.IsPuiseuxWith`, `Real.IsPuiseuxAtZero`: convergent real Puiseux expansion at `0⁺` with
  explicit or existential ramification denominator.
* `Real.puiseuxRootFactor`: explicit multiplicative ramification bound for degree-`d` root
  splitting.
* `Real.IsPuiseuxAtZero.tendsto_div_rpow`: rational asymptotic exponent of a nonzero Puiseux germ.
* `Real.exists_finset_puiseux_roots_with`, `Real.exists_finset_puiseux_roots`: real roots of a
  polynomial with Puiseux coefficients are given near `0⁺` by finitely many Puiseux functions with
  a uniform denominator bound depending only on the degree `d`.
-/

@[expose] public section

open Filter Topology

namespace Real

/-! ### 1. Definition and Basic Algebraic Closure -/

/-- A function `g : ℝ → ℝ` has a convergent real Puiseux expansion at `0⁺` with ramification
denominator `p : ℕ` if `0 < p` and there exist `m : ℤ` and a function `h : ℝ → ℝ` real-analytic at
`0` such that `g (t ^ p) = t ^ m * h t` for all sufficiently small `t > 0`. -/
def IsPuiseuxWith (p : ℕ) (g : ℝ → ℝ) : Prop :=
  0 < p ∧ ∃ (m : ℤ) (h : ℝ → ℝ), AnalyticAt ℝ h 0 ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t

/-- A function `g : ℝ → ℝ` has a convergent real Puiseux expansion at `0⁺` if there exist
`p > 0`, `m : ℤ`, and a function `h : ℝ → ℝ` real-analytic at `0` such that
`g (t ^ p) = t ^ m * h t` for all sufficiently small `t > 0`. -/
def IsPuiseuxAtZero (g : ℝ → ℝ) : Prop :=
  ∃ (p : ℕ), 0 < p ∧ ∃ (m : ℤ) (h : ℝ → ℝ), AnalyticAt ℝ h 0 ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t

@[simp, grind =] lemma isPuiseuxAtZero_iff_exists_isPuiseuxWith {g : ℝ → ℝ} :
    IsPuiseuxAtZero g ↔ ∃ p : ℕ, IsPuiseuxWith p g := Iff.rfl

/-- Explicit multiplicative ramification factor for real Puiseux root-splitting of degree `d`. -/
def puiseuxRootFactor : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1).factorial * puiseuxRootFactor n

@[simp, grind =] lemma puiseuxRootFactor_zero : puiseuxRootFactor 0 = 1 := rfl

@[simp, grind =] lemma puiseuxRootFactor_succ (n : ℕ) :
    puiseuxRootFactor (n + 1) = (n + 1).factorial * puiseuxRootFactor n := rfl

lemma puiseuxRootFactor_pos (n : ℕ) : 0 < puiseuxRootFactor n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

lemma puiseuxRootFactor_dvd_of_le {a b : ℕ} (hab : a ≤ b) :
    puiseuxRootFactor a ∣ puiseuxRootFactor b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact dvd_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact dvd_rfl
    · exact dvd_mul_of_dvd_right (ih (Nat.lt_succ_iff.mp hlt)) _

private lemma tendsto_pow_nhdsGT_zero {p : ℕ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ t ^ p) := continuous_pow p
    simpa [zero_pow hp.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht p

private lemma tendsto_rpow_inv_nhdsGT_zero {p : ℕ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) 0 :=
      continuousAt_id.rpow_const (Or.inr hp_pos.le)
    simpa [Real.zero_rpow hp_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun t ht ↦ Real.rpow_pos_of_pos ht _

private lemma rpow_inv_pow {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    (t ^ ((p : ℝ)⁻¹)) ^ p = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]

private lemma pow_rpow_inv {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    (t ^ p) ^ ((p : ℝ)⁻¹) = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]

private lemma eventually_nhdsGT_zero_iff_pow {p : ℕ} (hp : 0 < p) {P : ℝ → Prop} :
    (∀ᶠ t : ℝ in 𝓝[>] 0, P t) ↔ (∀ᶠ t : ℝ in 𝓝[>] 0, P (t ^ p)) := by
  constructor
  · exact fun h ↦ (tendsto_pow_nhdsGT_zero hp).eventually h
  · intro h
    filter_upwards [(tendsto_rpow_inv_nhdsGT_zero hp).eventually h, self_mem_nhdsWithin]
      with t ht ht0
    rwa [rpow_inv_pow hp ht0] at ht

lemma isPuiseuxAtZero_congr {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝[>] 0] g)
    (hf : IsPuiseuxAtZero f) : IsPuiseuxAtZero g := by
  rcases hf with ⟨p, hp, m, h, hh, hev⟩
  refine ⟨p, hp, m, h, hh, ?_⟩
  filter_upwards [hev, (tendsto_pow_nhdsGT_zero hp).eventually hfg] with t ht hfg'
  exact hfg'.symm.trans ht

lemma isPuiseuxAtZero_of_analyticAt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    IsPuiseuxAtZero f :=
  ⟨1, one_pos, 0, f, hf, Eventually.of_forall fun t ↦ by simp⟩

lemma isPuiseuxAtZero_const (c : ℝ) : IsPuiseuxAtZero (fun _ : ℝ ↦ c) :=
  isPuiseuxAtZero_of_analyticAt analyticAt_const

lemma isPuiseuxAtZero_zero : IsPuiseuxAtZero (0 : ℝ → ℝ) :=
  isPuiseuxAtZero_const 0

lemma isPuiseuxAtZero_id : IsPuiseuxAtZero (fun t : ℝ ↦ t) :=
  isPuiseuxAtZero_of_analyticAt analyticAt_id

lemma IsPuiseuxAtZero.ramify {g : ℝ → ℝ} {p q : ℕ} (hq : 0 < q)
    {m : ℤ} {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t) :
    AnalyticAt ℝ (fun t : ℝ ↦ h (t ^ q)) 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ (p * q)) = t ^ (m * (q : ℤ)) * h (t ^ q) := by
  refine ⟨hh.comp_of_eq (analyticAt_id.pow q) (zero_pow hq.ne'), ?_⟩
  filter_upwards [(tendsto_pow_nhdsGT_zero hq).eventually hev] with t ht
  rw [mul_comm p q, pow_mul, ht, ← zpow_natCast, ← zpow_mul, mul_comm (q : ℤ) m]

lemma IsPuiseuxAtZero.comp_rpow_inv {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g)
    {q : ℕ} (hq : 0 < q) : IsPuiseuxAtZero (fun t : ℝ ↦ g (t ^ ((q : ℝ)⁻¹))) := by
  rcases hg with ⟨p, hp, m, h, hh, hev⟩
  refine ⟨q * p, Nat.mul_pos hq hp, m, h, hh, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  have hpow : (t ^ (q * p)) ^ ((q : ℝ)⁻¹) = t ^ p := by
    rw [mul_comm q p, pow_mul, pow_rpow_inv hq (pow_pos ht0 p)]
  rw [hpow, ht]

lemma exists_common_ramification {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ)
    (hg : ∀ i, IsPuiseuxAtZero (g i)) :
    ∃ (p : ℕ), 0 < p ∧ ∃ (m : ι → ℤ) (h : ι → ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (h i) 0) ∧
      ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, g i (t ^ p) = t ^ (m i) * h i t := by
  classical
  cases nonempty_fintype ι
  choose p hp m h hh hev using hg
  let P : ℕ := ∏ i : ι, p i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hp i
  have hdvd : ∀ i : ι, p i ∣ P := fun i ↦ Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  let q : ι → ℕ := fun i ↦ P / p i
  have hmul : ∀ i : ι, p i * q i = P := fun i ↦ Nat.mul_div_cancel' (hdvd i)
  have hq : ∀ i : ι, 0 < q i := fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have := hmul i; rw [h0, mul_zero] at this; exact hP.ne' this.symm
  refine ⟨P, hP, fun i ↦ m i * (q i : ℤ), fun i t ↦ h i (t ^ q i),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (IsPuiseuxAtZero.ramify (hq i) (hh i) (hev i)).1
  · simpa only [hmul i] using (IsPuiseuxAtZero.ramify (hq i) (hh i) (hev i)).2

lemma exists_normalized_of_isPuiseuxAtZero {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) :
    g =ᶠ[𝓝[>] 0] 0 ∨
      ∃ (p : ℕ), 0 < p ∧ ∃ (m : ℤ) (h : ℝ → ℝ), AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t := by
  rcases hg with ⟨p, hp, m, h, hh, hev⟩
  by_cases htop : analyticOrderAt h 0 = ⊤
  · left
    have hh0 : h =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp htop
    change ∀ᶠ t : ℝ in 𝓝[>] 0, g t = 0
    rw [eventually_nhdsGT_zero_iff_pow hp]
    filter_upwards [hev, hh0.filter_mono nhdsWithin_le_nhds] with t ht h0
    simp [ht, h0]
  · right
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨h₁, hh₁, hh₁0, hfac⟩ := hh.analyticOrderAt_eq_natCast.mp hk.symm
    refine ⟨p, hp, m + k, h₁, hh₁, hh₁0, ?_⟩
    filter_upwards [hev, hfac.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hft ht0
    simp only [sub_zero, smul_eq_mul] at hft
    rw [ht, hft, zpow_add₀ ht0.ne', zpow_natCast, mul_assoc]

lemma IsPuiseuxAtZero.add {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g) :
    IsPuiseuxAtZero (fun t ↦ f t + g t) := by
  obtain ⟨p, hp, m, h, hh, hev⟩ :=
    exists_common_ramification (fun b : Bool ↦ if b then f else g)
      (fun b ↦ by cases b <;> assumption)
  let m₀ : ℤ := min (m true) (m false)
  let d₁ : ℕ := (m true - m₀).toNat
  let d₂ : ℕ := (m false - m₀).toNat
  have hd₁ : (d₁ : ℤ) = m true - m₀ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left _ _))
  have hd₂ : (d₂ : ℤ) = m false - m₀ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right _ _))
  refine ⟨p, hp, m₀, fun t ↦ t ^ d₁ * h true t + t ^ d₂ * h false t,
    ((analyticAt_id.pow d₁).mul (hh true)).add ((analyticAt_id.pow d₂).mul (hh false)), ?_⟩
  filter_upwards [hev true, hev false, self_mem_nhdsWithin] with t ht₁ ht₂ ht0
  simp only [↓reduceIte, Bool.false_eq_true] at ht₁ ht₂
  rw [ht₁, ht₂, mul_add]
  congr 1
  · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₁, add_sub_cancel]
  · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₂, add_sub_cancel]

lemma IsPuiseuxAtZero.neg {f : ℝ → ℝ} (hf : IsPuiseuxAtZero f) :
    IsPuiseuxAtZero (fun t ↦ -f t) := by
  rcases hf with ⟨p, hp, m, h, hh, hev⟩
  refine ⟨p, hp, m, fun t ↦ -h t, hh.neg, ?_⟩
  filter_upwards [hev] with t ht
  rw [ht, mul_neg]

lemma IsPuiseuxAtZero.sub {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g) :
    IsPuiseuxAtZero (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma IsPuiseuxAtZero.mul {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g) :
    IsPuiseuxAtZero (fun t ↦ f t * g t) := by
  obtain ⟨p, hp, m, h, hh, hev⟩ :=
    exists_common_ramification (fun b : Bool ↦ if b then f else g)
      (fun b ↦ by cases b <;> assumption)
  refine ⟨p, hp, m true + m false, fun t ↦ h true t * h false t, (hh true).mul (hh false), ?_⟩
  filter_upwards [hev true, hev false, self_mem_nhdsWithin] with t ht₁ ht₂ ht0
  simp only [↓reduceIte, Bool.false_eq_true] at ht₁ ht₂
  rw [ht₁, ht₂, zpow_add₀ ht0.ne']
  ring

lemma IsPuiseuxAtZero.inv {f : ℝ → ℝ} (hf : IsPuiseuxAtZero f) :
    IsPuiseuxAtZero (fun t ↦ (f t)⁻¹) := by
  rcases exists_normalized_of_isPuiseuxAtZero hf with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
  · refine isPuiseuxAtZero_congr (f := 0) ?_ isPuiseuxAtZero_zero
    filter_upwards [h0] with t ht
    simp [ht]
  · refine ⟨p, hp, -m, fun t ↦ (h t)⁻¹, hh.inv hh0, ?_⟩
    filter_upwards [hev] with t ht
    rw [ht, mul_inv, zpow_neg]

lemma IsPuiseuxAtZero.div {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g) :
    IsPuiseuxAtZero (fun t ↦ f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

lemma IsPuiseuxAtZero.pow {f : ℝ → ℝ} (hf : IsPuiseuxAtZero f) :
    ∀ k : ℕ, IsPuiseuxAtZero (fun t ↦ f t ^ k)
  | 0 => by simpa using isPuiseuxAtZero_const 1
  | k + 1 => by
      simpa only [pow_succ] using (hf.pow k).mul hf

lemma IsPuiseuxAtZero.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPuiseuxAtZero (f i)) :
    IsPuiseuxAtZero (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isPuiseuxAtZero_const 0
  | @insert a s ha ih =>
      have h1 : IsPuiseuxAtZero (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : IsPuiseuxAtZero (fun t ↦ ∑ i ∈ s, f i t) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha] using h1.add h2

lemma IsPuiseuxAtZero.prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPuiseuxAtZero (f i)) :
    IsPuiseuxAtZero (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPuiseuxAtZero_const 1
  | @insert a s ha ih =>
      have h1 : IsPuiseuxAtZero (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : IsPuiseuxAtZero (fun t ↦ ∏ i ∈ s, f i t) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.prod_insert ha] using h1.mul h2

lemma IsPuiseuxAtZero.eventually_sign_const {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) :
    g =ᶠ[𝓝[>] 0] 0 ∨
      (∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t) ∨ (∀ᶠ t : ℝ in 𝓝[>] 0, g t < 0) := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
  · exact Or.inl h0
  · rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · right; right
      rw [eventually_nhdsGT_zero_iff_pow hp]
      have hh_neg : ∀ᶠ t : ℝ in 𝓝 0, h t < 0 :=
        hh.continuousAt.eventually (Iio_mem_nhds hneg)
      filter_upwards [hev, hh_neg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ht hht ht0
      rw [ht]
      exact mul_neg_of_pos_of_neg (zpow_pos ht0 m) hht
    · right; left
      rw [eventually_nhdsGT_zero_iff_pow hp]
      have hh_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < h t :=
        hh.continuousAt.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev, hh_pos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ht hht ht0
      rw [ht]
      exact mul_pos (zpow_pos ht0 m) hht

lemma IsPuiseuxAtZero.tendsto_div_rpow {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g)
    (h0 : ¬ g =ᶠ[𝓝[>] 0] 0) :
    ∃ (q : ℚ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ g t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with hz | ⟨p, hp, m, h, hh, hh0, hev⟩
  · exact absurd hz h0
  · refine ⟨(m : ℚ) / (p : ℚ), h 0, hh0, ?_⟩
    have hcomp : Tendsto (fun t : ℝ ↦ h (t ^ ((p : ℝ)⁻¹))) (𝓝[>] 0) (𝓝 (h 0)) :=
      (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp (tendsto_rpow_inv_nhdsGT_zero hp)
    refine hcomp.congr' ?_
    filter_upwards [(tendsto_rpow_inv_nhdsGT_zero hp).eventually hev, self_mem_nhdsWithin]
      with t ht ht0
    have hpow : (t ^ ((p : ℝ)⁻¹)) ^ p = t := rpow_inv_pow hp ht0
    rw [hpow] at ht
    have hzpow : (t ^ ((p : ℝ)⁻¹)) ^ m = t ^ (((m : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    rw [ht, hzpow, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht0 _).ne']

lemma IsPuiseuxAtZero.comp_analyticAt {k : ℕ} {F : (Fin k → ℝ) → ℝ} {c : Fin k → ℝ}
    (hF : AnalyticAt ℝ F c) {g : Fin k → ℝ → ℝ} (hg : ∀ i, IsPuiseuxAtZero (g i))
    (htend : ∀ i, Tendsto (g i) (𝓝[>] 0) (𝓝 (c i))) :
    IsPuiseuxAtZero (fun t ↦ F (fun i ↦ g i t)) := by
  classical
  have hnorm : ∀ i : Fin k, ∃ (p : ℕ), 0 < p ∧ ∃ (u : ℝ → ℝ),
      AnalyticAt ℝ u 0 ∧ u 0 = c i ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, g i (t ^ p) = u t := by
    intro i
    rcases exists_normalized_of_isPuiseuxAtZero (hg i) with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
    · have hci : c i = 0 := tendsto_nhds_unique (htend i) (tendsto_const_nhds.congr' h0.symm)
      exact ⟨1, one_pos, fun _ ↦ 0, analyticAt_const, hci.symm,
        h0.mono fun t ht ↦ by simpa using ht⟩
    · have hm0 : 0 ≤ m := by
        by_contra hm_neg
        push Not at hm_neg
        let r : ℕ := (-m).toNat
        have hr_pos : 0 < r := by omega
        have hr_eq : (r : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have htr : Tendsto (fun t : ℝ ↦ t ^ r * g i (t ^ p)) (𝓝[>] 0) (𝓝 (0 * c i)) := by
          have h1 : Tendsto (fun t : ℝ ↦ t ^ r) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
            simpa [zero_pow hr_pos.ne'] using
              ((continuous_pow r : Continuous fun t : ℝ ↦ t ^ r).tendsto 0).mono_left
                nhdsWithin_le_nhds
          exact h1.mul ((htend i).comp (tendsto_pow_nhdsGT_zero hp))
        have htr' : Tendsto (fun t : ℝ ↦ t ^ r * g i (t ^ p)) (𝓝[>] 0) (𝓝 (h 0)) := by
          refine (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
          rw [ht, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hr_eq, neg_add_cancel,
            zpow_zero, one_mul]
        rw [zero_mul] at htr
        exact hh0 (tendsto_nhds_unique htr' htr)
      let d : ℕ := m.toNat
      have hd : (d : ℤ) = m := Int.toNat_of_nonneg hm0
      let u : ℝ → ℝ := fun t ↦ t ^ d * h t
      have hu_an : AnalyticAt ℝ u 0 := (analyticAt_id.pow d).mul hh
      have hu_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, g i (t ^ p) = u t := by
        filter_upwards [hev] with t ht
        simpa only [u, ← zpow_natCast, hd] using ht
      have hu0 : u 0 = c i := by
        have h1 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
          hu_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto u (𝓝[>] 0) (𝓝 (c i)) :=
          ((htend i).comp (tendsto_pow_nhdsGT_zero hp)).congr' hu_ev
        exact tendsto_nhds_unique h1 h2
      exact ⟨p, hp, u, hu_an, hu0, hu_ev⟩
  choose p hp u hu_an hu0 hu_ev using hnorm
  let P : ℕ := ∏ i : Fin k, p i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hp i
  let q : Fin k → ℕ := fun i ↦ P / p i
  have hmul : ∀ i, p i * q i = P := fun i ↦
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have hq : ∀ i, 0 < q i := fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have := hmul i; rw [h0, mul_zero] at this; exact hP.ne' this.symm
  let U : ℝ → Fin k → ℝ := fun t i ↦ u i (t ^ q i)
  have hU_an : AnalyticAt ℝ U 0 := analyticAt_pi_iff.2 fun i ↦
    (hu_an i).comp_of_eq (analyticAt_id.pow (q i)) (zero_pow (hq i).ne')
  have hU0 : U 0 = c := by
    ext i; simp only [U, zero_pow (hq i).ne', hu0 i]
  refine ⟨P, hP, 0, F ∘ U, hF.comp_of_eq hU_an hU0, ?_⟩
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin k, g i (t ^ P) = U t i := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(tendsto_pow_nhdsGT_zero (hq i)).eventually (hu_ev i)] with t ht
    simpa only [U, ← hmul i, mul_comm (p i) (q i), pow_mul] using ht
  filter_upwards [hev_all] with t ht
  simp only [zpow_zero, one_mul, Function.comp_apply]
  exact congrArg F (funext ht)

lemma IsPuiseuxWith.toIsPuiseuxAtZero {p : ℕ} {g : ℝ → ℝ} (hg : IsPuiseuxWith p g) :
    IsPuiseuxAtZero g := ⟨p, hg⟩

lemma IsPuiseuxWith.pos {p : ℕ} {g : ℝ → ℝ} (hg : IsPuiseuxWith p g) : 0 < p := hg.1

lemma IsPuiseuxWith.of_dvd {p p' : ℕ} {g : ℝ → ℝ} (hg : IsPuiseuxWith p g) (hdvd : p ∣ p')
    (hp' : 0 < p') : IsPuiseuxWith p' g := by
  rcases hg with ⟨hp, m, h, hh, hev⟩
  let q : ℕ := p' / p
  have hmul : p * q = p' := Nat.mul_div_cancel' hdvd
  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul; exact hp'.ne' hmul.symm
  obtain ⟨hh', hev'⟩ := IsPuiseuxAtZero.ramify hq hh hev
  exact ⟨hp', m * (q : ℤ), fun t ↦ h (t ^ q), hh', by simpa only [hmul] using hev'⟩

lemma IsPuiseuxWith.congr {p : ℕ} {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝[>] 0] g) (hf : IsPuiseuxWith p f) :
    IsPuiseuxWith p g := by
  rcases hf with ⟨hp, m, h, hh, hev⟩
  refine ⟨hp, m, h, hh, ?_⟩
  filter_upwards [hev, (tendsto_pow_nhdsGT_zero hp).eventually hfg] with t ht hfg'
  exact hfg'.symm.trans ht

lemma isPuiseuxWith_of_analyticAt {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    IsPuiseuxWith p f :=
  IsPuiseuxWith.of_dvd (p := 1) ⟨one_pos, 0, f, hf, Eventually.of_forall fun _ ↦ by simp⟩
    (one_dvd p) hp

lemma isPuiseuxWith_const {p : ℕ} (hp : 0 < p) (c : ℝ) : IsPuiseuxWith p (fun _ : ℝ ↦ c) :=
  isPuiseuxWith_of_analyticAt hp analyticAt_const

lemma isPuiseuxWith_zero {p : ℕ} (hp : 0 < p) : IsPuiseuxWith p (0 : ℝ → ℝ) :=
  isPuiseuxWith_const hp 0

lemma isPuiseuxWith_id {p : ℕ} (hp : 0 < p) : IsPuiseuxWith p (fun t : ℝ ↦ t) :=
  isPuiseuxWith_of_analyticAt hp analyticAt_id

lemma IsPuiseuxWith.comp_rpow_inv {p q : ℕ} {g : ℝ → ℝ} (hg : IsPuiseuxWith p g) (hq : 0 < q) :
    IsPuiseuxWith (q * p) (fun t : ℝ ↦ g (t ^ ((q : ℝ)⁻¹))) := by
  rcases hg with ⟨hp, m, h, hh, hev⟩
  refine ⟨Nat.mul_pos hq hp, m, h, hh, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  have hpow : (t ^ (q * p)) ^ ((q : ℝ)⁻¹) = t ^ p := by
    rw [mul_comm q p, pow_mul, pow_rpow_inv hq (pow_pos ht0 p)]
  rw [hpow, ht]

lemma exists_normalized_of_isPuiseuxWith {p : ℕ} {g : ℝ → ℝ} (hg : IsPuiseuxWith p g) :
    g =ᶠ[𝓝[>] 0] 0 ∨
      ∃ (m : ℤ) (h : ℝ → ℝ), AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t := by
  rcases hg with ⟨hp, m, h, hh, hev⟩
  by_cases htop : analyticOrderAt h 0 = ⊤
  · left
    have hh0 : h =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp htop
    change ∀ᶠ t : ℝ in 𝓝[>] 0, g t = 0
    rw [eventually_nhdsGT_zero_iff_pow hp]
    filter_upwards [hev, hh0.filter_mono nhdsWithin_le_nhds] with t ht h0
    simp [ht, h0]
  · right
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨h₁, hh₁, hh₁0, hfac⟩ := hh.analyticOrderAt_eq_natCast.mp hk.symm
    refine ⟨m + k, h₁, hh₁, hh₁0, ?_⟩
    filter_upwards [hev, hfac.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hft ht0
    simp only [sub_zero, smul_eq_mul] at hft
    rw [ht, hft, zpow_add₀ ht0.ne', zpow_natCast, mul_assoc]

lemma IsPuiseuxWith.add {p : ℕ} {f g : ℝ → ℝ} (hf : IsPuiseuxWith p f) (hg : IsPuiseuxWith p g) :
    IsPuiseuxWith p (fun t ↦ f t + g t) := by
  rcases hf with ⟨hp, m₁, h₁, hh₁, hev₁⟩
  rcases hg with ⟨_, m₂, h₂, hh₂, hev₂⟩
  let m₀ : ℤ := min m₁ m₂
  let d₁ : ℕ := (m₁ - m₀).toNat
  let d₂ : ℕ := (m₂ - m₀).toNat
  have hd₁ : (d₁ : ℤ) = m₁ - m₀ := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left _ _))
  have hd₂ : (d₂ : ℤ) = m₂ - m₀ := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right _ _))
  refine ⟨hp, m₀, fun t ↦ t ^ d₁ * h₁ t + t ^ d₂ * h₂ t,
    ((analyticAt_id.pow d₁).mul hh₁).add ((analyticAt_id.pow d₂).mul hh₂), ?_⟩
  filter_upwards [hev₁, hev₂, self_mem_nhdsWithin] with t ht₁ ht₂ ht0
  rw [ht₁, ht₂, mul_add]
  congr 1
  · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₁, add_sub_cancel]
  · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₂, add_sub_cancel]

lemma IsPuiseuxWith.neg {p : ℕ} {f : ℝ → ℝ} (hf : IsPuiseuxWith p f) :
    IsPuiseuxWith p (fun t ↦ -f t) := by
  rcases hf with ⟨hp, m, h, hh, hev⟩
  exact ⟨hp, m, fun t ↦ -h t, hh.neg, hev.mono fun t ht ↦ by dsimp only; rw [ht, mul_neg]⟩

lemma IsPuiseuxWith.sub {p : ℕ} {f g : ℝ → ℝ} (hf : IsPuiseuxWith p f) (hg : IsPuiseuxWith p g) :
    IsPuiseuxWith p (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma IsPuiseuxWith.mul {p : ℕ} {f g : ℝ → ℝ} (hf : IsPuiseuxWith p f) (hg : IsPuiseuxWith p g) :
    IsPuiseuxWith p (fun t ↦ f t * g t) := by
  rcases hf with ⟨hp, m₁, h₁, hh₁, hev₁⟩
  rcases hg with ⟨_, m₂, h₂, hh₂, hev₂⟩
  refine ⟨hp, m₁ + m₂, fun t ↦ h₁ t * h₂ t, hh₁.mul hh₂, ?_⟩
  filter_upwards [hev₁, hev₂, self_mem_nhdsWithin] with t ht₁ ht₂ ht0
  rw [ht₁, ht₂, zpow_add₀ ht0.ne']
  ring

lemma IsPuiseuxWith.inv {p : ℕ} {f : ℝ → ℝ} (hf : IsPuiseuxWith p f) :
    IsPuiseuxWith p (fun t ↦ (f t)⁻¹) := by
  rcases exists_normalized_of_isPuiseuxWith hf with h0 | ⟨m, h, hh, hh0, hev⟩
  · refine (isPuiseuxWith_zero hf.1).congr ?_
    filter_upwards [h0] with t ht
    simp [ht]
  · refine ⟨hf.1, -m, fun t ↦ (h t)⁻¹, hh.inv hh0, hev.mono fun t ht ↦ ?_⟩
    dsimp only
    rw [ht, mul_inv, zpow_neg]

lemma IsPuiseuxWith.div {p : ℕ} {f g : ℝ → ℝ} (hf : IsPuiseuxWith p f) (hg : IsPuiseuxWith p g) :
    IsPuiseuxWith p (fun t ↦ f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

lemma IsPuiseuxWith.pow {p : ℕ} {f : ℝ → ℝ} (hf : IsPuiseuxWith p f) :
    ∀ k : ℕ, IsPuiseuxWith p (fun t ↦ f t ^ k)
  | 0 => by simpa using isPuiseuxWith_const hf.1 1
  | k + 1 => by simpa only [pow_succ] using (hf.pow k).mul hf

lemma IsPuiseuxWith.sum {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPuiseuxWith p (f i)) :
    IsPuiseuxWith p (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isPuiseuxWith_const hp 0
  | @insert a s ha ih =>
      have h1 : IsPuiseuxWith p (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : IsPuiseuxWith p (fun t ↦ ∑ i ∈ s, f i t) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha] using h1.add h2

lemma IsPuiseuxWith.prod {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPuiseuxWith p (f i)) :
    IsPuiseuxWith p (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPuiseuxWith_const hp 1
  | @insert a s ha ih =>
      have h1 : IsPuiseuxWith p (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : IsPuiseuxWith p (fun t ↦ ∏ i ∈ s, f i t) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.prod_insert ha] using h1.mul h2

lemma IsPuiseuxWith.exists_analyticAt_pow_of_tendsto {p : ℕ} {g : ℝ → ℝ} {c : ℝ}
    (hg : IsPuiseuxWith p g) (htend : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 = c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = u t := by
  rcases exists_normalized_of_isPuiseuxWith hg with h0 | ⟨m, h, hh, hh0, hev⟩
  · have hc0 : c = 0 := tendsto_nhds_unique htend (tendsto_const_nhds.congr' h0.symm)
    refine ⟨fun _ ↦ 0, analyticAt_const, hc0.symm, ?_⟩
    exact ((tendsto_pow_nhdsGT_zero hg.1).eventually h0).mono fun t ht ↦ ht
  · have hm0 : 0 ≤ m := by
      by_contra hm_neg
      push Not at hm_neg
      let r : ℕ := (-m).toNat
      have hr_pos : 0 < r := by omega
      have hr_eq : (r : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have htr : Tendsto (fun t : ℝ ↦ t ^ r * g (t ^ p)) (𝓝[>] 0) (𝓝 (0 * c)) := by
        have h1 : Tendsto (fun t : ℝ ↦ t ^ r) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
          simpa [zero_pow hr_pos.ne'] using
            ((continuous_pow r : Continuous fun t : ℝ ↦ t ^ r).tendsto 0).mono_left
              nhdsWithin_le_nhds
        exact h1.mul (htend.comp (tendsto_pow_nhdsGT_zero hg.1))
      have htr' : Tendsto (fun t : ℝ ↦ t ^ r * g (t ^ p)) (𝓝[>] 0) (𝓝 (h 0)) := by
        refine (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
        rw [ht, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hr_eq, neg_add_cancel,
          zpow_zero, one_mul]
      rw [zero_mul] at htr
      exact hh0 (tendsto_nhds_unique htr' htr)
    let d : ℕ := m.toNat
    have hd : (d : ℤ) = m := Int.toNat_of_nonneg hm0
    let u : ℝ → ℝ := fun t ↦ t ^ d * h t
    have hu_an : AnalyticAt ℝ u 0 := (analyticAt_id.pow d).mul hh
    have hu_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = u t :=
      hev.mono fun t ht ↦ by simpa only [u, ← zpow_natCast, hd] using ht
    have hu0 : u 0 = c := tendsto_nhds_unique
      (hu_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((htend.comp (tendsto_pow_nhdsGT_zero hg.1)).congr' hu_ev)
    exact ⟨u, hu_an, hu0, hu_ev⟩

lemma IsPuiseuxWith.comp_analyticAt {k p : ℕ} (hp : 0 < p) {F : (Fin k → ℝ) → ℝ} {c : Fin k → ℝ}
    (hF : AnalyticAt ℝ F c) {g : Fin k → ℝ → ℝ} (hg : ∀ i, IsPuiseuxWith p (g i))
    (htend : ∀ i, Tendsto (g i) (𝓝[>] 0) (𝓝 (c i))) :
    IsPuiseuxWith p (fun t ↦ F (fun i ↦ g i t)) := by
  choose u hu_an hu0 hu_ev using fun i ↦ (hg i).exists_analyticAt_pow_of_tendsto (htend i)
  let U : ℝ → Fin k → ℝ := fun t i ↦ u i t
  have hU_an : AnalyticAt ℝ U 0 := analyticAt_pi_iff.2 hu_an
  have hU0 : U 0 = c := funext hu0
  refine ⟨hp, 0, F ∘ U, hF.comp_of_eq hU_an hU0, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hu_ev] with t ht
  simp only [zpow_zero, one_mul, Function.comp_apply]
  exact congrArg F (funext ht)

/-! ### 2. Cauchy Root Bounds and Real Puiseux Root-Splitting -/

private lemma abs_le_one_add_sum_of_monic_root {d : ℕ} {a : Fin d → ℝ} {z : ℝ}
    (hroot : z ^ d + ∑ i : Fin d, a i * z ^ (i : ℕ) = 0) :
    |z| ≤ 1 + ∑ i : Fin d, |a i| := by
  by_cases hz1 : |z| ≤ 1
  · have hnn : 0 ≤ ∑ i : Fin d, |a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · push Not at hz1
    have hd : 0 < d := by
      rcases d with _ | d
      · simp at hroot
      · exact Nat.succ_pos d
    have hzd : |z| ^ d ≤ (∑ i : Fin d, |a i|) * |z| ^ (d - 1) := by
      have h1 : |z| ^ d = |-(∑ i : Fin d, a i * z ^ (i : ℕ))| := by
        rw [← abs_pow]; exact congrArg abs (by linarith)
      rw [h1, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le (Nat.le_sub_one_of_lt i.isLt))
        (abs_nonneg _)
    have hpow_pos : 0 < |z| ^ (d - 1) := pow_pos (by linarith) _
    have hmul : |z| * |z| ^ (d - 1) ≤ (∑ i : Fin d, |a i|) * |z| ^ (d - 1) := by
      rwa [← pow_succ', Nat.sub_add_cancel hd]
    have hle := le_of_mul_le_mul_right hmul hpow_pos
    linarith

private lemma abs_lt_of_monic_small_coeffs {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {a : Fin d → ℝ} {z : ℝ}
    (hroot : z ^ d + ∑ i : Fin d, a i * z ^ (i : ℕ) = 0)
    (hsmall : ∑ i : Fin d, |a i| < min 1 (ε ^ d)) : |z| < ε := by
  have hsum_lt1 : ∑ i : Fin d, |a i| < 1 := hsmall.trans_le (min_le_left _ _)
  have hsum_lte : ∑ i : Fin d, |a i| < ε ^ d := hsmall.trans_le (min_le_right _ _)
  by_cases hlt1 : |z| < 1
  · have hzd : |z| ^ d ≤ ∑ i : Fin d, |a i| := by
      have h1 : |z| ^ d = |-(∑ i : Fin d, a i * z ^ (i : ℕ))| := by
        rw [← abs_pow]; exact congrArg abs (by linarith)
      rw [h1, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hlt1.le)
    have hpow_lt : |z| ^ d < ε ^ d := hzd.trans_lt hsum_lte
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge d) hpow_lt
  · push Not at hlt1
    have hzd : |z| ^ d ≤ (∑ i : Fin d, |a i|) * |z| ^ (d - 1) := by
      have h1 : |z| ^ d = |-(∑ i : Fin d, a i * z ^ (i : ℕ))| := by
        rw [← abs_pow]; exact congrArg abs (by linarith)
      rw [h1, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlt1 (Nat.le_sub_one_of_lt i.isLt))
        (abs_nonneg _)
    have hpow_pos : 0 < |z| ^ (d - 1) := pow_pos (by linarith) _
    have hle : |z| ≤ ∑ i : Fin d, |a i| :=
      le_of_mul_le_mul_right (by rwa [← pow_succ', Nat.sub_add_cancel hd]) hpow_pos
    linarith

private lemma analyticAt_poly_eval (P : Polynomial ℝ) (z₀ : ℝ) :
    AnalyticAt ℝ (fun z : ℝ ↦ P.eval z) z₀ := by
  have heq : (fun z : ℝ ↦ P.eval z) =
      fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i :=
    funext fun z ↦ P.eval_eq_sum_range z
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)

private lemma analyticOrderAt_poly_eq_rootMultiplicity {P : Polynomial ℝ}
    (hP : P ≠ 0) (z₀ : ℝ) :
    analyticOrderAt (fun z : ℝ ↦ P.eval z) z₀ = P.rootMultiplicity z₀ := by
  obtain ⟨Q, hPQ, hQz₀⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP z₀
  have hQne : Q.eval z₀ ≠ 0 := fun h0 ↦ hQz₀ (Polynomial.dvd_iff_isRoot.mpr h0)
  rw [(analyticAt_poly_eval P z₀).analyticOrderAt_eq_natCast]
  refine ⟨Q.eval, analyticAt_poly_eval Q z₀, hQne, Eventually.of_forall fun z ↦ ?_⟩
  conv_lhs => rw [hPQ]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, smul_eq_mul]

/-- **Uniform-Denominator Real Puiseux Root-Splitting Theorem**: for every polynomial
`P(t, u) = ∑_{i ≤ d} c_i(t) u^i` of degree `d ≥ 1` with `IsPuiseuxWith p` coefficients `c_i` and
leading coefficient `c_d` not eventually zero at `0⁺`, there exist finitely many `IsPuiseuxWith
(p * puiseuxRootFactor d)` functions `r_1, ..., r_M` capturing all real roots of `P(t, ·)` for all
sufficiently small `t > 0`. -/
theorem exists_finset_puiseux_roots_with (d : ℕ) (hd : 0 < d) (p : ℕ)
    (c : Fin (d + 1) → ℝ → ℝ) (hc : ∀ i, IsPuiseuxWith p (c i))
    (hlead : ¬ c (Fin.last d) =ᶠ[𝓝[>] 0] 0) :
    ∃ (M : ℕ) (r : Fin M → ℝ → ℝ),
      (∀ j, IsPuiseuxWith (p * puiseuxRootFactor d) (r j)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : ℝ,
        (∑ i : Fin (d + 1), c i t * u ^ (i : ℕ) = 0) ↔ ∃ j : Fin M, u = r j t := by
  classical
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    have hp : 0 < p := (hc (Fin.last d)).1
    have hP_pos : 0 < p * puiseuxRootFactor d := Nat.mul_pos hp (puiseuxRootFactor_pos d)
    have hlead_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, c (Fin.last d) t ≠ 0 := by
      rcases (hc (Fin.last d)).toIsPuiseuxAtZero.eventually_sign_const with h0 | hpos | hneg
      · exact absurd h0 hlead
      · exact hpos.mono fun _ h ↦ h.ne'
      · exact hneg.mono fun _ h ↦ h.ne
    let a : Fin d → ℝ → ℝ := fun i t ↦ c i.castSucc t / c (Fin.last d) t
    have ha : ∀ i, IsPuiseuxWith p (a i) := fun i ↦ (hc i.castSucc).div (hc (Fin.last d))
    have hmonic : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : ℝ,
        (∑ i : Fin (d + 1), c i t * u ^ (i : ℕ) = 0) ↔
          u ^ d + ∑ i : Fin d, a i t * u ^ (i : ℕ) = 0 := by
      filter_upwards [hlead_ne] with t ht u
      rw [Fin.sum_univ_castSucc]
      have hfactor :
          (∑ i : Fin d, c i.castSucc t * u ^ (i : ℕ)) + c (Fin.last d) t * u ^ d =
            c (Fin.last d) t * (u ^ d + ∑ i : Fin d, a i t * u ^ (i : ℕ)) := by
        rw [mul_add, Finset.mul_sum]
        have hsum : ∑ i : Fin d, c (Fin.last d) t * (a i t * u ^ (i : ℕ)) =
            ∑ i : Fin d, c i.castSucc t * u ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a]
          rw [← mul_assoc, mul_div_cancel₀ _ ht]
        rw [hsum, add_comm]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hfactor, mul_eq_zero]
      exact or_iff_right_of_imp fun h ↦ absurd h ht
    -- Degree 1 base case
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
    · refine ⟨1, fun _ t ↦ -a 0 t, fun _ ↦ (ha 0).neg.of_dvd (dvd_mul_right p _) hP_pos, ?_⟩
      filter_upwards [hmonic] with t ht u
      rw [ht u, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_one, pow_zero, mul_one, exists_const]
      constructor <;> intro h <;> linarith
    -- Tschirnhaus shift u = v - s(t) killing the v^{d-1} term
    let s : ℝ → ℝ := fun t ↦ a ⟨d - 1, Nat.sub_lt hd one_pos⟩ t / (d : ℝ)
    have hs : IsPuiseuxWith p s := (ha _).div (isPuiseuxWith_const hp (d : ℝ))
    -- Compute shifted polynomial coefficients explicitly via binomial expansion
    let b : Fin d → ℝ → ℝ := fun j t ↦
      ((d.choose (j : ℕ) : ℝ) * (-s t) ^ (d - (j : ℕ))) +
      ∑ i : Fin d, if (j : ℕ) ≤ (i : ℕ) then
        a i t * ((i : ℕ).choose (j : ℕ) : ℝ) * (-s t) ^ ((i : ℕ) - (j : ℕ)) else 0
    have hb : ∀ j : Fin d, IsPuiseuxWith p (b j) := fun j ↦ by
      refine ((isPuiseuxWith_const hp _).mul (hs.neg.pow _)).add
        (IsPuiseuxWith.sum hp Finset.univ fun i _ ↦ ?_)
      split_ifs
      · exact ((ha i).mul (isPuiseuxWith_const hp _)).mul (hs.neg.pow _)
      · exact isPuiseuxWith_zero hp
    have hshift : ∀ t v : ℝ,
        (v - s t) ^ d + ∑ i : Fin d, a i t * (v - s t) ^ (i : ℕ) =
          v ^ d + ∑ j : Fin d, b j t * v ^ (j : ℕ) := by
      intro t v
      have hbin : ∀ (k : ℕ), (v - s t) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * (-s t) ^ (k - j)) * v ^ j := fun k ↦ by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hbin d, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        mul_one, one_mul, add_comm _ (v ^ d), add_assoc]
      congr 1
      have h1 : ∑ j ∈ Finset.range d, ((d.choose j : ℝ) * (-s t) ^ (d - j)) * v ^ j =
          ∑ j : Fin d, ((d.choose (j : ℕ) : ℝ) * (-s t) ^ (d - (j : ℕ))) * v ^ (j : ℕ) :=
        (Fin.sum_univ_eq_sum_range
          (fun j ↦ ((d.choose j : ℝ) * (-s t) ^ (d - j)) * v ^ j) d).symm
      have h2 : ∑ i : Fin d, a i t * (v - s t) ^ (i : ℕ) =
          ∑ j : Fin d, (∑ i : Fin d, if (j : ℕ) ≤ (i : ℕ) then
            a i t * ((i : ℕ).choose (j : ℕ) : ℝ) * (-s t) ^ ((i : ℕ) - (j : ℕ)) else 0) *
            v ^ (j : ℕ) := by
        have hstep : ∀ i : Fin d, a i t * (v - s t) ^ (i : ℕ) =
            ∑ j : Fin d, (if (j : ℕ) ≤ (i : ℕ) then
              a i t * ((i : ℕ).choose (j : ℕ) : ℝ) *
                (-s t) ^ ((i : ℕ) - (j : ℕ)) else 0) *
              v ^ (j : ℕ) := by
          intro i
          rw [hbin (i : ℕ), Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j ↦ (if j ≤ (i : ℕ) then
              a i t * ((i : ℕ).choose j : ℝ) * (-s t) ^ ((i : ℕ) - j) else 0) * v ^ j) d]
          have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range d :=
            Finset.range_mono (Nat.succ_le_of_lt i.isLt)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [hji, ↓reduceIte]; ring
          · intro j _ hjnot
            have hgt : ¬ j ≤ (i : ℕ) := by
              intro hle; exact hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
            simp only [hgt, ↓reduceIte, zero_mul]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [b]; ring
    have hb_top : ∀ t : ℝ, b ⟨d - 1, Nat.sub_lt hd one_pos⟩ t = 0 := by
      intro t
      dsimp only [b]
      have hsum_single : (∑ i : Fin d, if d - 1 ≤ (i : ℕ) then
          a i t * ((i : ℕ).choose (d - 1) : ℝ) * (-s t) ^ ((i : ℕ) - (d - 1)) else 0) =
          a ⟨d - 1, Nat.sub_lt hd one_pos⟩ t := by
        rw [Finset.sum_eq_single ⟨d - 1, Nat.sub_lt hd one_pos⟩]
        · simp
        · intro i _ hi
          have hne : (i : ℕ) ≠ d - 1 := fun h ↦ hi (Fin.ext h)
          have hlt : ¬ d - 1 ≤ (i : ℕ) := by omega
          simp only [hlt, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h1le : 1 ≤ d := hd
      rw [hsum_single, Nat.sub_sub_self h1le, pow_one,
        Nat.choose_symm h1le, Nat.choose_one_right]
      dsimp only [s]
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hdne]
      ring
    -- Check if all b_j are eventually 0
    by_cases hall0 : ∀ j : Fin d, b j =ᶠ[𝓝[>] 0] 0
    · refine ⟨1, fun _ t ↦ -s t, fun _ ↦ hs.neg.of_dvd (dvd_mul_right p _) hP_pos, ?_⟩
      have hall_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin d, b j t = 0 :=
        Filter.eventually_all.mpr hall0
      filter_upwards [hmonic, hall_ev] with t ht hbt u
      rw [ht u]
      have hsh := hshift t (u + s t)
      rw [add_sub_cancel_right] at hsh
      rw [hsh]
      have hsum0 : ∑ j : Fin d, b j t * (u + s t) ^ (j : ℕ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hbt j, zero_mul]
      rw [hsum0, add_zero, pow_eq_zero_iff hd.ne']
      simp only [exists_const]
      constructor <;> intro h <;> linarith
    · -- Nondegenerate case: pick active indices and minimal Newton slope
      push Not at hall0
      let act : Finset (Fin d) := Finset.univ.filter fun j ↦ ¬ b j =ᶠ[𝓝[>] 0] 0
      have hact_ne : act.Nonempty := by
        rcases hall0 with ⟨j₀, hj₀⟩
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      have hact_top : ⟨d - 1, Nat.sub_lt hd one_pos⟩ ∉ act := by
        intro hmem
        exact (Finset.mem_filter.mp hmem).2 (Eventually.of_forall hb_top)
      have hact_norm : ∀ j ∈ act, ∃ (m : ℤ) (h : ℝ → ℝ),
          AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
            ∀ᶠ t : ℝ in 𝓝[>] 0, b j (t ^ p) = t ^ m * h t := by
        intro j hj
        rcases exists_normalized_of_isPuiseuxWith (hb j) with h0 | hres
        · exact absurd h0 (Finset.mem_filter.mp hj).2
        · exact hres
      have hact_common :
          ∃ (m : Fin d → ℤ) (h : Fin d → ℝ → ℝ),
            (∀ j ∈ act, AnalyticAt ℝ (h j) 0 ∧ h j 0 ≠ 0) ∧
            (∀ j ∈ act, ∀ᶠ t : ℝ in 𝓝[>] 0, b j (t ^ p) = t ^ (m j) * h j t) ∧
            (∀ j ∉ act, b j =ᶠ[𝓝[>] 0] 0) := by
        have hall_ex : ∀ j : Fin d, ∃ (m : ℤ) (h : ℝ → ℝ),
            AnalyticAt ℝ h 0 ∧ (j ∈ act → h 0 ≠ 0) ∧
            ∀ᶠ t : ℝ in 𝓝[>] 0, b j (t ^ p) = t ^ m * h t := by
          intro j
          by_cases hj : j ∈ act
          · obtain ⟨m, h, hh, hh0, hev⟩ := hact_norm j hj
            exact ⟨m, h, hh, fun _ ↦ hh0, hev⟩
          · have h0 : b j =ᶠ[𝓝[>] 0] 0 := by
              by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            exact ⟨0, fun _ ↦ 0, analyticAt_const, fun h ↦ absurd h hj,
              ((tendsto_pow_nhdsGT_zero hp).eventually h0).mono fun t ht ↦ by simpa using ht⟩
        choose m h hh hh0 hev using hall_ex
        refine ⟨m, h, fun j hj ↦ ⟨hh j, hh0 j hj⟩, fun j _ ↦ hev j, fun j hj ↦ ?_⟩
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      obtain ⟨m, h, hh, hact_ev, hinact_ev⟩ := hact_common
      -- Choose j₀ ∈ act minimizing slope (m j : ℚ) / (d - j)
      let slope : Fin d → ℚ := fun j ↦ (m j : ℚ) / ((d - (j : ℕ) : ℕ) : ℚ)
      obtain ⟨j₀, hj₀_act, hj₀_min⟩ := act.exists_min_image slope hact_ne
      let q : ℕ := d - (j₀ : ℕ)
      have hq_pos : 0 < q := Nat.sub_pos_of_lt j₀.isLt
      have hexp_nn :
          ∀ j ∈ act, 0 ≤ (q : ℤ) * m j - ((d - (j : ℕ) : ℕ) : ℤ) * m j₀ := by
        intro j hj
        have hle : slope j₀ ≤ slope j := hj₀_min j hj
        have hdj_pos : (0 : ℚ) < ((d - (j : ℕ) : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)
        have hq_pos' : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
        dsimp only [slope] at hle
        rw [div_le_div_iff₀ hq_pos' hdj_pos] at hle
        have hcast :
            (((d - (j : ℕ) : ℕ) : ℤ) * m j₀ : ℚ) ≤ ((q : ℤ) * m j : ℚ) := by
          push_cast at hle ⊢; linarith
        have hint : ((d - (j : ℕ) : ℕ) : ℤ) * m j₀ ≤ (q : ℤ) * m j := by
          exact_mod_cast hcast
        omega
      let e : Fin d → ℕ :=
        fun j ↦ ((q : ℤ) * m j - ((d - (j : ℕ) : ℕ) : ℤ) * m j₀).toNat
      have he_eq :
          ∀ j ∈ act, (e j : ℤ) = (q : ℤ) * m j - ((d - (j : ℕ) : ℕ) : ℤ) * m j₀ :=
        fun j hj ↦ Int.toNat_of_nonneg (hexp_nn j hj)
      have he_j₀ : e j₀ = 0 := by
        have h1 := he_eq j₀ hj₀_act
        dsimp only [q] at h1
        have : (e j₀ : ℤ) = 0 := by linarith
        exact_mod_cast this
      -- Define rescaled analytic function Q(w, z)
      let Q : ℝ × ℝ → ℝ := fun wz ↦
        wz.2 ^ d + ∑ j ∈ act, wz.1 ^ (e j) * h j (wz.1 ^ q) * wz.2 ^ (j : ℕ)
      have hQ_an : ∀ z₀ : ℝ, AnalyticAt ℝ Q (0, z₀) := fun z₀ ↦ by
        have hlead_an : AnalyticAt ℝ (fun wz : ℝ × ℝ ↦ wz.2 ^ d) (0, z₀) :=
          analyticAt_snd.pow d
        have hsum_an : AnalyticAt ℝ (fun wz : ℝ × ℝ ↦
            ∑ j ∈ act, wz.1 ^ (e j) * h j (wz.1 ^ q) * wz.2 ^ (j : ℕ)) (0, z₀) := by
          refine Finset.analyticAt_fun_sum act fun j hj ↦ ?_
          have h1 : AnalyticAt ℝ (fun wz : ℝ × ℝ ↦ wz.1 ^ (e j)) (0, z₀) :=
            analyticAt_fst.pow (e j)
          have h2 : AnalyticAt ℝ (fun wz : ℝ × ℝ ↦ h j (wz.1 ^ q)) (0, z₀) :=
            (hh j hj).1.comp_of_eq (analyticAt_fst.pow q) (zero_pow hq_pos.ne')
          have h3 : AnalyticAt ℝ (fun wz : ℝ × ℝ ↦ wz.2 ^ (j : ℕ)) (0, z₀) :=
            analyticAt_snd.pow (j : ℕ)
          exact (h1.mul h2).mul h3
        exact hlead_an.add hsum_an
      -- Q(0, z) as a polynomial Q₀ ∈ ℝ[X]
      let Q₀ : Polynomial ℝ :=
        Polynomial.X ^ d + ∑ j ∈ act,
          if e j = 0 then Polynomial.C (h j 0) * Polynomial.X ^ (j : ℕ) else 0
      have hQ₀_eval : ∀ z : ℝ, Q (0, z) = Q₀.eval z := fun z ↦ by
        simp only [Q, Q₀, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zero_pow hq_pos.ne']
        by_cases he0 : e j = 0
        · simp [he0]
        · simp [he0, zero_pow he0]
      have hQ₀_coeff : ∀ (k : ℕ) (hk : k < d), Q₀.coeff k =
          if (⟨k, hk⟩ : Fin d) ∈ act ∧ e ⟨k, hk⟩ = 0 then h ⟨k, hk⟩ 0 else 0 := by
        intro k hk
        simp only [Q₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, hk.ne, ↓reduceIte,
          zero_add, Polynomial.finsetSum_coeff]
        split_ifs with hcond
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp only [hcond.2, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
          · intro j _ hjk
            split_ifs with hej
            · have hne : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
              simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hne, ↓reduceIte]
            · exact Polynomial.coeff_zero k
          · intro hnot; exact absurd hcond.1 hnot
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          split_ifs with hej
          · rw [Polynomial.coeff_C_mul_X_pow]
            split_ifs with heq
            · exfalso
              apply hcond
              have hjeq : j = ⟨k, hk⟩ := Fin.ext heq.symm
              rw [← hjeq]; exact ⟨hj, hej⟩
            · rfl
          · exact Polynomial.coeff_zero k
      have hdeg_lt :
          (∑ j ∈ act, if e j = 0 then Polynomial.C (h j 0) * Polynomial.X ^ (j : ℕ)
            else 0).degree < (Polynomial.X ^ d : Polynomial ℝ).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe d)).mpr fun j _ ↦ ?_
        split_ifs
        · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
          exact_mod_cast j.isLt
        · rw [Polynomial.degree_zero]; exact_mod_cast WithBot.bot_lt_coe d
      have hQ₀_monic : Q₀.Monic := (Polynomial.monic_X_pow d).add_of_left hdeg_lt
      have hQ₀_natDeg : Q₀.natDegree = d := by
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
      have hQ₀_ne : Q₀ ≠ 0 := hQ₀_monic.ne_zero
      -- Every real root z₀ of Q₀ has multiplicity 1 ≤ k < d
      have hmult_lt : ∀ z₀ ∈ Q₀.roots.toFinset,
          0 < Q₀.rootMultiplicity z₀ ∧ Q₀.rootMultiplicity z₀ < d := by
        intro z₀ hz₀
        have hroot : Q₀.IsRoot z₀ :=
          (Polynomial.mem_roots hQ₀_ne).mp (Multiset.mem_toFinset.mp hz₀)
        have hpos : 0 < Q₀.rootMultiplicity z₀ :=
          (Polynomial.rootMultiplicity_pos hQ₀_ne).mpr hroot
        obtain ⟨R, hQR, _⟩ :=
          Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q₀ hQ₀_ne z₀
        have hRne : R ≠ 0 := fun h0 ↦ hQ₀_ne (by rw [hQR, h0, mul_zero])
        have hdeg_eq : d = Q₀.rootMultiplicity z₀ + R.natDegree := by
          have h1 := congrArg Polynomial.natDegree hQR
          rw [hQ₀_natDeg,
            Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z₀)) hRne,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
          exact h1
        have hle : Q₀.rootMultiplicity z₀ ≤ d := by omega
        refine ⟨hpos, lt_of_le_of_ne hle fun heq ↦ ?_⟩
        -- If rootMultiplicity = d, then Q₀ = (X - C z₀)^d
        have hRdeg : R.natDegree = 0 := by omega
        rw [heq] at hQR
        have hRlc : R.leadingCoeff = 1 := by
          have h1 := congrArg Polynomial.leadingCoeff hQR
          rw [hQ₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
            ((Polynomial.monic_X_sub_C z₀).pow d).leadingCoeff, one_mul] at h1
          exact h1.symm
        have hR1 : R = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hRdeg]
          have hlc : R.coeff 0 = 1 := by
            simpa [Polynomial.leadingCoeff, hRdeg] using hRlc
          rw [hlc, map_one]
        rw [hR1, mul_one] at hQR
        -- Compare coefficient of X^{d-1}: gives z₀ = 0
        have hc_top : Q₀.coeff (d - 1) = 0 := by
          rw [hQ₀_coeff (d - 1) (Nat.sub_lt hd one_pos)]
          split_ifs with h
          · exact absurd h.1 hact_top
          · rfl
        have hpow_top :
            ((Polynomial.X - Polynomial.C z₀) ^ d).coeff (d - 1) = -(d : ℝ) * z₀ := by
          rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single (d - 1)]
          · have h1le : 1 ≤ d := hd
            rw [Nat.sub_sub_self h1le, pow_one, Nat.choose_symm h1le, Nat.choose_one_right,
              ← Polynomial.C_neg, ← map_natCast Polynomial.C]
            have hrew : Polynomial.X ^ (d - 1) * Polynomial.C (-z₀) * Polynomial.C (d : ℝ) =
                Polynomial.C (-(d : ℝ) * z₀) * Polynomial.X ^ (d - 1) := by
              rw [map_mul, map_neg, map_neg]; ring
            rw [hrew, Polynomial.coeff_C_mul_X_pow]
            simp only [↓reduceIte]
          · intro k hk hkne
            rw [← Polynomial.C_neg, ← map_pow, ← map_natCast Polynomial.C]
            have hrew :
                Polynomial.X ^ k * Polynomial.C ((-z₀) ^ (d - k)) *
                  Polynomial.C (d.choose k : ℝ) =
                Polynomial.C ((-z₀) ^ (d - k) * (d.choose k : ℝ)) * Polynomial.X ^ k := by
              rw [map_mul]; ring
            rw [hrew, Polynomial.coeff_C_mul_X_pow]
            simp only [Ne.symm hkne, ↓reduceIte]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hz₀_zero : z₀ = 0 := by
          have h1 : -(d : ℝ) * z₀ = 0 := by rw [← hpow_top, ← hQR, hc_top]
          have hdne : -(d : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')
          exact (mul_eq_zero.mp h1).resolve_left hdne
        -- Then Q₀ = X^d, contradicting coeff at j₀ being h j₀ 0 ≠ 0
        rw [hz₀_zero, map_zero, sub_zero] at hQR
        have hc_j₀ := hQ₀_coeff (j₀ : ℕ) j₀.isLt
        simp only [hj₀_act, he_j₀, and_self, ↓reduceIte] at hc_j₀
        rw [hQR, Polynomial.coeff_X_pow] at hc_j₀
        simp only [j₀.isLt.ne, ↓reduceIte] at hc_j₀
        exact (hh j₀ hj₀_act).2 hc_j₀.symm
      -- Apply Weierstrass preparation + IH at each real root z₀ of Q₀
      let roots : Finset ℝ := Q₀.roots.toFinset
      have hprep : ∀ z₀ ∈ roots,
          ∃ (δ : ℝ), 0 < δ ∧ ∃ (M' : ℕ) (y : Fin M' → ℝ → ℝ),
            (∀ l, IsPuiseuxWith (puiseuxRootFactor (d - 1)) (y l)) ∧
            (∀ᶠ w : ℝ in 𝓝[>] 0, ∀ z : ℝ, |z - z₀| < δ →
              (Q (w, z) = 0 ↔ ∃ l : Fin M', z = z₀ + y l w)) ∧
            (∀ l, ∀ᶠ w : ℝ in 𝓝[>] 0, |y l w| < δ) := by
        intro z₀ hz₀
        obtain ⟨hk_pos, hk_lt⟩ := hmult_lt z₀ hz₀
        let k := Q₀.rootMultiplicity z₀
        have hord : analyticOrderAt (fun z : ℝ ↦ Q (0, z)) z₀ = k := by
          simpa only [hQ₀_eval] using analyticOrderAt_poly_eq_rootMultiplicity hQ₀_ne z₀
        let Q1 : (Fin 1 → ℝ) × ℝ → ℝ := fun p ↦ Q (p.1 0, p.2)
        have hQ1_an : AnalyticAt ℝ Q1 (0, z₀) :=
          (hQ_an z₀).comp_of_eq
            ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
              (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).analyticAt (0, z₀)).prod
              analyticAt_snd) rfl
        have hQ1_ord : analyticOrderAt (fun z : ℝ ↦ Q1 (0, z)) z₀ = k := hord
        obtain ⟨C, U, hC_an, hC0, hU_an, hU0, hfac⟩ :=
          hQ1_an.exists_weierstrassPreparation_real hQ1_ord
        have hfac' : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z₀),
            Q p = ((p.2 - z₀) ^ k +
                ∑ i : Fin k, C i (fun _ ↦ p.1) * (p.2 - z₀) ^ (i : ℕ)) *
              U ((fun _ ↦ p.1), p.2) ∧ U ((fun _ ↦ p.1), p.2) ≠ 0 := by
          have hlift : Tendsto (fun p : ℝ × ℝ ↦ ((fun _ : Fin 1 ↦ p.1), p.2))
              (𝓝 (0, z₀)) (𝓝 ((0 : Fin 1 → ℝ), z₀)) :=
            ((continuous_pi fun _ ↦ continuous_fst).prodMk continuous_snd).tendsto (0, z₀)
          have hUne : ∀ᶠ p in 𝓝 ((0 : Fin 1 → ℝ), z₀), U p ≠ 0 :=
            hU_an.continuousAt.eventually (isOpen_ne.mem_nhds hU0)
          filter_upwards [hlift.eventually (hfac.and hUne)] with p ⟨hf, hu⟩
          refine ⟨?_, hu⟩
          simpa only [Q1, TauCeti.Polynomial.eval_monicOfCoeff] using hf
        obtain ⟨δ, hδ_pos, hbox⟩ := Metric.mem_nhds_iff.mp hfac'
        -- Apply IH to the monic Weierstrass polynomial of degree k < d
        let cw : Fin (k + 1) → ℝ → ℝ := fun i w ↦
          if hlt : (i : ℕ) < k then C ⟨i, hlt⟩ (fun _ ↦ w) else 1
        have hcw_puis : ∀ i : Fin (k + 1), IsPuiseuxWith 1 (cw i) := fun i ↦ by
          dsimp only [cw]
          split_ifs with hlt
          · refine isPuiseuxWith_of_analyticAt one_pos ?_
            exact (hC_an ⟨i, hlt⟩).comp_of_eq
              (analyticAt_pi_iff.2 fun _ ↦ analyticAt_id) rfl
          · exact isPuiseuxWith_const one_pos 1
        have hcw_lead : ¬ cw (Fin.last k) =ᶠ[𝓝[>] 0] 0 := by
          intro h0
          have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝[>] 0] 0 := by
            simpa only [cw, Fin.val_last, lt_irrefl, ↓reduceDIte] using h0
          obtain ⟨w, hw⟩ := h1.exists
          exact one_ne_zero hw
        obtain ⟨M', y, hy_puis, hy_iff⟩ := ih k hk_lt hk_pos 1 cw hcw_puis hcw_lead
        have hy_puis' : ∀ l, IsPuiseuxWith (puiseuxRootFactor (d - 1)) (y l) := fun l ↦ by
          have h1 : IsPuiseuxWith (puiseuxRootFactor k) (y l) := by
            simpa only [one_mul] using hy_puis l
          exact h1.of_dvd (puiseuxRootFactor_dvd_of_le (Nat.le_sub_one_of_lt hk_lt))
            (puiseuxRootFactor_pos (d - 1))
        have hC_small : ∀ᶠ w : ℝ in 𝓝[>] 0,
            ∑ i : Fin k, |C i (fun _ ↦ w)| < min 1 (δ ^ k) := by
          have hCi : ∀ i : Fin k, ContinuousAt (fun w ↦ |C i (fun _ ↦ w)|) 0 := fun i ↦
            ((hC_an i).comp_of_eq
              (analyticAt_pi_iff.2 fun _ ↦ analyticAt_id) rfl).continuousAt.abs
          have hsum_cont : ContinuousAt (fun w : ℝ ↦ ∑ i : Fin k, |C i (fun _ ↦ w)|) 0 := by
            fun_prop
          have h0 : ∑ i : Fin k, |C i (fun _ ↦ (0 : ℝ))| = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have : (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := rfl
              rw [this, hC0 i, abs_zero]
          have hmin_pos : 0 < min 1 (δ ^ k) := lt_min one_pos (pow_pos hδ_pos k)
          have hlt0 : (fun w : ℝ ↦ ∑ i : Fin k, |C i (fun _ ↦ w)|) 0 < min 1 (δ ^ k) := by
            simpa only [h0] using hmin_pos
          exact (hsum_cont.eventually (Iio_mem_nhds hlt0)).filter_mono nhdsWithin_le_nhds
        have hcw_sum : ∀ (w t : ℝ), ∑ i : Fin (k + 1), cw i w * t ^ (i : ℕ) =
            t ^ k + ∑ i : Fin k, C i (fun _ ↦ w) * t ^ (i : ℕ) := by
          intro w t
          rw [Fin.sum_univ_castSucc, add_comm]
          congr 1
          · simp [cw]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [cw, i.isLt]
        refine ⟨δ, hδ_pos, M', y, hy_puis', ?_, fun l ↦ ?_⟩
        · have hw_ball_ev : ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Metric.ball (0 : ℝ) δ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)
          filter_upwards [hy_iff, hw_ball_ev, hC_small] with w hw_iff hw_ball hw_small z hz
          have hp_ball : (w, z) ∈ Metric.ball (0, z₀) δ := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Metric.mem_ball] using hw_ball,
              by simpa [Real.dist_eq] using hz⟩
          obtain ⟨hQeq, hUne⟩ := hbox hp_ball
          rw [hQeq, mul_eq_zero, or_iff_left hUne, ← hcw_sum w (z - z₀), hw_iff (z - z₀)]
          constructor
          · rintro ⟨l, hl⟩; exact ⟨l, by linarith⟩
          · rintro ⟨l, rfl⟩; exact ⟨l, by ring⟩
        · filter_upwards [hy_iff, hC_small] with w hw_iff hw_small
          have hroot :
              (y l w) ^ k + ∑ i : Fin k, C i (fun _ ↦ w) * (y l w) ^ (i : ℕ) = 0 := by
            rw [← hcw_sum w (y l w), hw_iff (y l w)]
            exact ⟨l, rfl⟩
          exact abs_lt_of_monic_small_coeffs hk_pos hδ_pos hroot hw_small
      choose δ hδ_pos M' y hy_puis hy_loc hy_small using hprep
      -- Global Cauchy bound R and compactness outside root neighborhoods
      let R : ℝ := 1 + ∑ j ∈ act, (|h j 0| + 1)
      have hR_pos : 0 < R := by
        have : 0 ≤ ∑ j ∈ act, (|h j 0| + 1) :=
          Finset.sum_nonneg fun j _ ↦ by linarith [abs_nonneg (h j 0)]
        linarith
      have hroot_bdd : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ z : ℝ, Q (w, z) = 0 → |z| ≤ R := by
        have hcoeff_bd : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ j ∈ act,
            |w ^ (e j) * h j (w ^ q)| ≤ |h j 0| + 1 := by
          rw [Filter.eventually_all_finset]
          intro j hj
          have hcont : ContinuousAt (fun w : ℝ ↦ h j (w ^ q)) 0 :=
            ((hh j hj).1.comp_of_eq (analyticAt_id.pow q) (zero_pow hq_pos.ne')).continuousAt
          have hball1 : ∀ᶠ w : ℝ in 𝓝 (0 : ℝ), |w| ≤ 1 := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with w hw
            exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
          have hball2 : ∀ᶠ w : ℝ in 𝓝 (0 : ℝ), |h j (w ^ q) - h j 0| < 1 := by
            simpa only [zero_pow hq_pos.ne', Real.dist_eq] using
              hcont.eventually (Metric.ball_mem_nhds (h j (0 ^ q)) zero_lt_one)
          filter_upwards [(hball1.and hball2).filter_mono nhdsWithin_le_nhds] with w ⟨hw1, hw2⟩
          rw [abs_mul, abs_pow]
          have h1 : |w| ^ e j ≤ 1 := pow_le_one₀ (abs_nonneg w) hw1
          have h2 : |h j (w ^ q)| ≤ |h j 0| + 1 := by
            have := abs_sub_abs_le_abs_sub (h j (w ^ q)) (h j 0); linarith
          nlinarith [abs_nonneg (h j (w ^ q))]
        filter_upwards [hcoeff_bd] with w hw z hz
        let cQ : Fin d → ℝ := fun j ↦ if j ∈ act then w ^ (e j) * h j (w ^ q) else 0
        have hQ_eq : z ^ d + ∑ j : Fin d, cQ j * z ^ (j : ℕ) = 0 := by
          have hsum : ∑ j : Fin d, cQ j * z ^ (j : ℕ) =
              ∑ j ∈ act, w ^ (e j) * h j (w ^ q) * z ^ (j : ℕ) := by
            rw [← Finset.sum_subset (Finset.subset_univ act)]
            · refine Finset.sum_congr rfl fun j hj ↦ by simp [cQ, hj]
            · intro j _ hj; simp [cQ, hj]
          simpa only [Q, hsum] using hz
        refine (abs_le_one_add_sum_of_monic_root hQ_eq).trans ?_
        dsimp only [R]
        have hsum_le : ∑ j : Fin d, |cQ j| ≤ ∑ j ∈ act, (|h j 0| + 1) := by
          have h1 : ∑ j : Fin d, |cQ j| = ∑ j ∈ act, |w ^ (e j) * h j (w ^ q)| := by
            rw [← Finset.sum_subset (Finset.subset_univ act)]
            · refine Finset.sum_congr rfl fun j hj ↦ by simp [cQ, hj]
            · intro j _ hj; simp [cQ, hj]
          rw [h1]
          exact Finset.sum_le_sum fun j hj ↦ hw j hj
        linarith
      -- Compactness on K = [-R, R] \ ⋃_{z₀ ∈ roots} (z₀ - δ z₀ / 2, z₀ + δ z₀ / 2)
      let K : Set ℝ := Set.Icc (-R) R \ ⋃ (z₀ : ℝ) (hz₀ : z₀ ∈ roots),
        Set.Ioo (z₀ - δ z₀ hz₀ / 2) (z₀ + δ z₀ hz₀ / 2)
      have hK_compact : IsCompact K :=
        isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo)
      have hK_ne0 : ∀ z ∈ K, Q (0, z) ≠ 0 := by
        intro z ⟨_, hnot⟩ hQz
        rw [hQ₀_eval] at hQz
        have hz_mem : z ∈ roots :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀_ne).mpr hQz)
        apply hnot
        refine Set.mem_iUnion₂.mpr ⟨z, hz_mem, ?_, ?_⟩ <;> linarith [hδ_pos z hz_mem]
      have hK_ev : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ z ∈ K, Q (w, z) ≠ 0 := by
        have hloc : ∀ z : ℝ, ∃ r > 0, z ∈ K →
            ∀ w z' : ℝ, |w| < r → |z' - z| < r → Q (w, z') ≠ 0 := by
          intro z
          by_cases hz : z ∈ K
          · have hne : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z), Q p ≠ 0 :=
              (hQ_an z).continuousAt.eventually (isOpen_ne.mem_nhds (hK_ne0 z hz))
            obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hne
            refine ⟨r, hr_pos, fun _ w z' hw hz' ↦ hr ?_⟩
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by simpa [Real.dist_eq] using hw, by simpa [Real.dist_eq] using hz'⟩
          · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
        choose r hr_pos hr_ne using hloc
        obtain ⟨F, hF_mem, hF_cov⟩ := hK_compact.elim_nhds_subcover
          (fun z ↦ Metric.ball z (r z)) fun z _ ↦ Metric.ball_mem_nhds z (hr_pos z)
        have hη_ev : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ z ∈ F, |w| < r z := by
          rw [Filter.eventually_all_finset]
          intro z _
          have hmem : ∀ᶠ w : ℝ in 𝓝 (0 : ℝ), |w| < r z := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (hr_pos z)] with w hw
            simpa [Metric.mem_ball, Real.dist_eq] using hw
          exact hmem.filter_mono nhdsWithin_le_nhds
        filter_upwards [hη_ev] with w hw z hz
        obtain ⟨z₀, hz₀F, hz_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
        exact hr_ne z₀ (hF_mem z₀ hz₀F) w z (hw z₀ hz₀F)
          (by simpa [Metric.mem_ball, Real.dist_eq] using hz_ball)
      let Idx := Σ z₀ : roots, Fin (M' z₀.val z₀.property)
      let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
      let pq : ℕ := p * q
      have hpq_pos : 0 < pq := Nat.mul_pos hp hq_pos
      let r : Fin (Fintype.card Idx) → ℝ → ℝ := fun k t ↦
        let idx := eIdx.symm k
        (t ^ ((pq : ℝ)⁻¹)) ^ (m j₀) *
          (idx.1.val + y idx.1.val idx.1.property idx.2 (t ^ ((pq : ℝ)⁻¹))) - s t
      have hr_puis :
          ∀ k : Fin (Fintype.card Idx), IsPuiseuxWith (p * puiseuxRootFactor d) (r k) := fun k ↦ by
        let idx := eIdx.symm k
        have hfac_pos : 0 < puiseuxRootFactor (d - 1) := puiseuxRootFactor_pos (d - 1)
        have hzpow : IsPuiseuxWith (puiseuxRootFactor (d - 1)) (fun w : ℝ ↦ w ^ (m j₀)) :=
          IsPuiseuxWith.of_dvd (p := 1) ⟨one_pos, m j₀, fun _ ↦ 1, analyticAt_const,
            Eventually.of_forall fun w ↦ by simp⟩ (one_dvd _) hfac_pos
        have hinner : IsPuiseuxWith (puiseuxRootFactor (d - 1))
            (fun w : ℝ ↦ w ^ (m j₀) * (idx.1.val + y idx.1.val idx.1.property idx.2 w)) :=
          hzpow.mul ((isPuiseuxWith_const hfac_pos _).add (hy_puis idx.1.val idx.1.property idx.2))
        have hcomp := hinner.comp_rpow_inv hpq_pos
        have hdvd1 : pq * puiseuxRootFactor (d - 1) ∣ p * puiseuxRootFactor d := by
          have hd_eq : puiseuxRootFactor d = d.factorial * puiseuxRootFactor (d - 1) := by
            obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
            simp [puiseuxRootFactor]
          rw [hd_eq]
          have hqdvd : q ∣ d.factorial := Nat.dvd_factorial hq_pos (Nat.sub_le d (j₀ : ℕ))
          rcases hqdvd with ⟨c₀, hc₀⟩
          refine ⟨c₀, ?_⟩
          dsimp only [pq]
          rw [hc₀]
          ring
        have h1 := hcomp.of_dvd hdvd1 hP_pos
        have h2 := hs.of_dvd (dvd_mul_right p _) hP_pos
        exact h1.sub h2
      refine ⟨Fintype.card Idx, r, hr_puis, ?_⟩
      rw [eventually_nhdsGT_zero_iff_pow hpq_pos]
      have hQ_roots : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ z : ℝ,
          Q (w, z) = 0 ↔ ∃ idx : Idx, z = idx.1.val + y idx.1.val idx.1.property idx.2 w := by
        have hloc_all : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ z₀ : roots,
            ∀ z : ℝ, |z - z₀.val| < δ z₀.val z₀.property →
              (Q (w, z) = 0 ↔
                ∃ l : Fin (M' z₀.val z₀.property), z = z₀.val + y z₀.val z₀.property l w) :=
          Filter.eventually_all.mpr fun z₀ ↦ hy_loc z₀.val z₀.property
        have hsmall_all : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ idx : Idx,
            |y idx.1.val idx.1.property idx.2 w| < δ idx.1.val idx.1.property :=
          Filter.eventually_all.mpr fun idx ↦ hy_small idx.1.val idx.1.property idx.2
        filter_upwards [hroot_bdd, hK_ev, hloc_all, hsmall_all]
          with w hbdd hK hloc hsmall z
        constructor
        · intro hQz
          have hz_Icc : z ∈ Set.Icc (-R) R := abs_le.mp (hbdd z hQz)
          have hz_notK : z ∉ K := fun hmem ↦ hK z hmem hQz
          have hz_U : z ∈ ⋃ (z₀ : ℝ) (hz₀ : z₀ ∈ roots),
              Set.Ioo (z₀ - δ z₀ hz₀ / 2) (z₀ + δ z₀ hz₀ / 2) := by
            by_contra hnot
            exact hz_notK ⟨hz_Icc, hnot⟩
          obtain ⟨z₀, hz₀, hz_lo, hz_hi⟩ := Set.mem_iUnion₂.mp hz_U
          have hdist : |z - z₀| < δ z₀ hz₀ := by
            rw [abs_lt]
            constructor <;> linarith [hδ_pos z₀ hz₀]
          obtain ⟨l, hl⟩ := (hloc ⟨z₀, hz₀⟩ z hdist).mp hQz
          exact ⟨⟨⟨z₀, hz₀⟩, l⟩, hl⟩
        · rintro ⟨idx, rfl⟩
          have hdist : |(idx.1.val + y idx.1.val idx.1.property idx.2 w) - idx.1.val| <
              δ idx.1.val idx.1.property := by
            simpa only [add_sub_cancel_left] using hsmall idx
          exact (hloc idx.1 _ hdist).mpr ⟨idx.2, rfl⟩
      have hact_w : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ j ∈ act,
          b j (w ^ pq) = (w ^ q) ^ (m j) * h j (w ^ q) := by
        rw [Filter.eventually_all_finset]
        intro j hj
        filter_upwards [(tendsto_pow_nhdsGT_zero hq_pos).eventually (hact_ev j hj)]
          with w hw
        simpa only [pq, mul_comm p q, pow_mul] using hw
      have hinact_w :
          ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ j : Fin d, j ∉ act → b j (w ^ pq) = 0 := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj : j ∈ act
        · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
        · filter_upwards [(tendsto_pow_nhdsGT_zero hpq_pos).eventually (hinact_ev j hj)]
            with w hw _
          exact hw
      filter_upwards [(tendsto_pow_nhdsGT_zero hpq_pos).eventually hmonic,
        hQ_roots, hact_w, hinact_w, self_mem_nhdsWithin]
        with w hmon hQ_iff hact_eq hinact_eq hw0 u
      rw [hmon u]
      have hsh := hshift (w ^ pq) (u + s (w ^ pq))
      rw [add_sub_cancel_right] at hsh
      rw [hsh]
      let v : ℝ := u + s (w ^ pq)
      let z : ℝ := v / w ^ (m j₀)
      have hwm_ne : w ^ (m j₀) ≠ 0 := (zpow_pos hw0 (m j₀)).ne'
      have hv_eq : v = w ^ (m j₀) * z := by
        dsimp only [z]; exact (mul_div_cancel₀ v hwm_ne).symm
      have hpoly_eq : v ^ d + ∑ j : Fin d, b j (w ^ pq) * v ^ (j : ℕ) =
          w ^ ((d : ℤ) * m j₀) * Q (w, z) := by
        have hsum_act : ∑ j : Fin d, b j (w ^ pq) * v ^ (j : ℕ) =
            ∑ j ∈ act, (w ^ q) ^ (m j) * h j (w ^ q) * v ^ (j : ℕ) := by
          rw [← Finset.sum_subset (Finset.subset_univ act)]
          · refine Finset.sum_congr rfl fun j hj ↦ by rw [hact_eq j hj]
          · intro j _ hj; rw [hinact_eq j hj, zero_mul]
        rw [hsum_act, hv_eq, mul_pow, ← zpow_natCast (w ^ (m j₀)), ← zpow_mul,
          mul_comm (m j₀) (d : ℤ)]
        dsimp only [Q]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mul_pow, ← zpow_natCast w q, ← zpow_mul, ← zpow_natCast (w ^ (m j₀)),
          ← zpow_mul]
        have hexp : w ^ ((q : ℤ) * m j) * w ^ (m j₀ * (j : ℤ)) =
            w ^ ((d : ℤ) * m j₀) * w ^ (e j) := by
          rw [← zpow_add₀ hw0.ne', ← zpow_natCast w (e j), ← zpow_add₀ hw0.ne',
            he_eq j hj]
          congr 1
          have hj_le : (j : ℕ) ≤ d := j.isLt.le
          have hsub : ((d - (j : ℕ) : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Int.ofNat_sub hj_le
          rw [hsub]
          ring
        calc
          w ^ ((q : ℤ) * m j) * h j (w ^ q) * (w ^ (m j₀ * (j : ℤ)) * z ^ (j : ℕ))
              = (w ^ ((q : ℤ) * m j) * w ^ (m j₀ * (j : ℤ))) *
                  (h j (w ^ q) * z ^ (j : ℕ)) := by ring
          _ = (w ^ ((d : ℤ) * m j₀) * w ^ (e j)) * (h j (w ^ q) * z ^ (j : ℕ)) := by
                rw [hexp]
          _ = w ^ ((d : ℤ) * m j₀) * (w ^ (e j) * h j (w ^ q) * z ^ (j : ℕ)) := by ring
      rw [hpoly_eq, mul_eq_zero, or_iff_right (zpow_pos hw0 _).ne', hQ_iff z]
      constructor
      · rintro ⟨idx, hz_eq⟩
        refine ⟨eIdx idx, ?_⟩
        dsimp only [r]
        rw [Equiv.symm_apply_apply, pow_rpow_inv hpq_pos hw0]
        have : u + s (w ^ pq) = w ^ (m j₀) * (idx.1.val + y idx.1.val idx.1.property idx.2 w) := by
          rw [← hz_eq]; exact hv_eq
        linarith
      · rintro ⟨k, hk⟩
        refine ⟨eIdx.symm k, ?_⟩
        dsimp only [r] at hk
        rw [pow_rpow_inv hpq_pos hw0] at hk
        dsimp only [z, v]
        rw [hk, sub_add_cancel, mul_div_cancel_left₀ _ hwm_ne]

/-- **Real Puiseux Root-Splitting Theorem**: for every polynomial
`P(t, u) = ∑_{i ≤ d} c_i(t) u^i` of degree `d ≥ 1` with Puiseux coefficients `c_i` and
leading coefficient `c_d` not eventually zero at `0⁺`, there exist finitely many Puiseux
functions `r_1, ..., r_M` capturing all real roots of `P(t, ·)` for all sufficiently small
`t > 0`. -/
theorem exists_finset_puiseux_roots (d : ℕ) (hd : 0 < d) (c : Fin (d + 1) → ℝ → ℝ)
    (hc : ∀ i, IsPuiseuxAtZero (c i))
    (hlead : ¬ c (Fin.last d) =ᶠ[𝓝[>] 0] 0) :
    ∃ (M : ℕ) (r : Fin M → ℝ → ℝ),
      (∀ j, IsPuiseuxAtZero (r j)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : ℝ,
        (∑ i : Fin (d + 1), c i t * u ^ (i : ℕ) = 0) ↔ ∃ j : Fin M, u = r j t := by
  obtain ⟨p, hp, m, h, hh, hev⟩ := exists_common_ramification c hc
  have hc' : ∀ i, IsPuiseuxWith p (c i) := fun i ↦ ⟨hp, m i, h i, hh i, hev i⟩
  obtain ⟨M, r, hr, hiff⟩ := exists_finset_puiseux_roots_with d hd p c hc' hlead
  exact ⟨M, r, fun j ↦ (hr j).toIsPuiseuxAtZero, hiff⟩

end Real
