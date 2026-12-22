module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Logarithmic Density on the Natural Numbers

This module develops harmonic logarithmic partial density `Nat.logPartialDensity` and logarithmic
density `Nat.HasLogarithmicDensity` for subsets $A \subseteq \mathbb{N}$ under standard Lean
axioms:

- Definitions and basic algebraic/order API for `Nat.logPartialDensity`: nonnegativity,
  monotonicity, empty set, finite additivity on disjoint sets, set difference, complement, and the
  symmetric-difference bound `Nat.abs_logPartialDensity_sub_le_symmDiff`.
- Properties of `Nat.HasLogarithmicDensity`: uniqueness, bounds $0 \le d \le 1$, monotonicity,
  vanishing on $\emptyset$, finite sets (`Set.Finite.hasLogarithmicDensity_zero`), and subsets of
  zero-density sets, full density $1$ on $\mathbb{N}$, complementation, finite additivity, set
  difference, and invariance under symmetric differences of logarithmic density $0$.
- Discrete-to-continuous equivalence `Nat.hasLogarithmicDensity_iff_nat` and vanishing of the
  logarithmic density of the prime numbers `Nat.hasLogarithmicDensity_primes_zero` via the
  Meissel--Mertens estimate.

## Main declarations

- `Nat.logPartialDensity`, `Nat.HasLogarithmicDensity`: harmonic partial density and logarithmic
  density of subsets of $\mathbb{N}$.
- `Nat.abs_logPartialDensity_sub_le_symmDiff`, `Nat.HasLogarithmicDensity.congr_of_symmDiff_zero`:
  symmetric-difference stability of logarithmic partial density and logarithmic density.
- `Set.Finite.hasLogarithmicDensity_zero`: every finite subset of $\mathbb{N}$ has logarithmic
  density $0$.
- `Nat.hasLogarithmicDensity_iff_nat`: discrete integer-parameter characterization of logarithmic
  density.
- `Nat.hasLogarithmicDensity_primes_zero`: the set of prime numbers has logarithmic density $0$.

## References

* Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson, *On the digits
  of the sum of proper divisors*, arXiv:2607.18981 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-- The logarithmic partial density of $A \subseteq \mathbb{N}$ up to $x \in \mathbb{R}$, defined
by $(\log x)^{-1} \sum_{n=1}^{\lfloor x \rfloor} \mathbf{1}_A(n) / n$. -/
noncomputable def logPartialDensity (A : Set ℕ) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A.indicator (fun k ↦ (k : ℝ)⁻¹) n

/-- Definitional equality for `Nat.logPartialDensity`. -/
theorem logPartialDensity_def (A : Set ℕ) :
    logPartialDensity A =
      fun x : ℝ ↦ (Real.log x)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A.indicator (fun k ↦ (k : ℝ)⁻¹) n := by
  rfl

/-- Pointwise evaluation formula for `Nat.logPartialDensity`. -/
@[simp]
theorem logPartialDensity_apply (A : Set ℕ) (x : ℝ) :
    logPartialDensity A x =
      (Real.log x)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A.indicator (fun k ↦ (k : ℝ)⁻¹) n := by
  rfl

/-- Filtered-sum expression for `Nat.logPartialDensity` when membership in $A$ is decidable. -/
theorem logPartialDensity_eq_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (x : ℝ) :
    logPartialDensity A x =
      (Real.log x)⁻¹ * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A), (n : ℝ)⁻¹ := by
  rw [logPartialDensity_apply, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; by_cases hn : n ∈ A <;> simp [hn]

/-- The logarithmic partial density of the empty set is identically $0$. -/
theorem logPartialDensity_empty (x : ℝ) : logPartialDensity ∅ x = 0 := by
  simp [logPartialDensity_apply]

/-- For $x \ge 1$, the logarithmic partial density of any set $A \subseteq \mathbb{N}$ is
nonnegative. -/
theorem logPartialDensity_nonneg (A : Set ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ logPartialDensity A x := by
  rw [logPartialDensity_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_nonneg hx))
    (Finset.sum_nonneg fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)

/-- For $x \ge 1$, `Nat.logPartialDensity` is monotone in the set $A \subseteq \mathbb{N}$. -/
theorem logPartialDensity_mono {A B : Set ℕ} (hAB : A ⊆ B) {x : ℝ} (hx : 1 ≤ x) :
    logPartialDensity A x ≤ logPartialDensity B x := by
  rw [logPartialDensity_apply, logPartialDensity_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
    Set.indicator_le_indicator_of_subset hAB (fun _ ↦ by positivity) n)
    (inv_nonneg.mpr (Real.log_nonneg hx))

/-- Finite additivity of `Nat.logPartialDensity` on disjoint subsets of $\mathbb{N}$. -/
theorem logPartialDensity_union_disjoint {A B : Set ℕ} (hAB : Disjoint A B) (x : ℝ) :
    logPartialDensity (A ∪ B) x = logPartialDensity A x + logPartialDensity B x := by
  simp only [logPartialDensity_apply, Set.indicator_union_of_disjoint hAB,
    Finset.sum_add_distrib, mul_add]

/-- Set-difference formula for `Nat.logPartialDensity` when $A \subseteq B$. -/
theorem logPartialDensity_sdiff_of_subset {A B : Set ℕ} (hAB : A ⊆ B) (x : ℝ) :
    logPartialDensity (B \ A) x = logPartialDensity B x - logPartialDensity A x := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have h := logPartialDensity_union_disjoint hdisj x
  rw [Set.union_sdiff_cancel hAB] at h; linarith

/-- Complement formula for `Nat.logPartialDensity`. -/
theorem logPartialDensity_compl (A : Set ℕ) (x : ℝ) :
    logPartialDensity Aᶜ x = logPartialDensity Set.univ x - logPartialDensity A x := by
  rw [Set.compl_eq_univ_sdiff]; exact logPartialDensity_sdiff_of_subset (Set.subset_univ A) x

/-- The difference between the logarithmic partial densities of $A$ and $B$ is bounded by the
logarithmic partial density of their symmetric difference $A \triangle B$. -/
theorem abs_logPartialDensity_sub_le_symmDiff (A B : Set ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |logPartialDensity A x - logPartialDensity B x| ≤ logPartialDensity (symmDiff A B) x := by
  have hA : logPartialDensity A x =
      logPartialDensity (A ∩ B) x + logPartialDensity (A \ B) x := by
    rw [← logPartialDensity_union_disjoint disjoint_inf_sdiff, Set.inter_union_sdiff]
  have hB : logPartialDensity B x =
      logPartialDensity (A ∩ B) x + logPartialDensity (B \ A) x := by
    rw [← logPartialDensity_union_disjoint (by rw [Set.inter_comm]; exact disjoint_inf_sdiff),
      Set.inter_comm, Set.inter_union_sdiff]
  have hsymm : logPartialDensity (symmDiff A B) x =
      logPartialDensity (A \ B) x + logPartialDensity (B \ A) x := by
    rw [Set.symmDiff_def, logPartialDensity_union_disjoint disjoint_sdiff_sdiff]
  have h1 := logPartialDensity_nonneg (A \ B) hx
  have h2 := logPartialDensity_nonneg (B \ A) hx
  rw [hA, hB, add_sub_add_left_eq_sub, hsymm, abs_le]; exact ⟨by linarith, by linarith⟩

/-- A subset $A \subseteq \mathbb{N}$ has logarithmic density $d \in \mathbb{R}$ if
$(\log x)^{-1} \sum_{n \le x,\, n \in A} 1/n \to d$ as $x \to \infty$. -/
def HasLogarithmicDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (logPartialDensity A) Filter.atTop (nhds d)

/-- Definitional equality for `Nat.HasLogarithmicDensity`. -/
theorem hasLogarithmicDensity_def (A : Set ℕ) (d : ℝ) :
    HasLogarithmicDensity A d = Filter.Tendsto (logPartialDensity A) Filter.atTop (nhds d) := by
  rfl

/-- Equivalence unfolding `Nat.HasLogarithmicDensity` into a `Filter.Tendsto` statement. -/
@[simp, grind =]
theorem hasLogarithmicDensity_iff (A : Set ℕ) (d : ℝ) :
    HasLogarithmicDensity A d ↔ Filter.Tendsto (logPartialDensity A) Filter.atTop (nhds d) :=
  Iff.rfl

private lemma log_succ_le_sum_inv (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hk2 hk1)
    rw [Real.log_div hk2.ne' hk1.ne'] at hlog
    have hdiff : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith

private lemma sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith

private lemma logPartialDensity_univ_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ logPartialDensity Set.univ x ∧ logPartialDensity Set.univ x ≤ 1 + (Real.log x)⁻¹ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have huniv : logPartialDensity Set.univ x =
      (Real.log x)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ := by simp [logPartialDensity_apply]
  rw [huniv]
  constructor
  · have h1 : Real.log x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ :=
      (Real.log_le_log hx0 (by push_cast; exact (Nat.lt_floor_add_one x).le)).trans
        (log_succ_le_sum_inv ⌊x⌋₊)
    calc (1 : ℝ) = (Real.log x)⁻¹ * Real.log x := (inv_mul_cancel₀ hlog.ne').symm
      _ ≤ (Real.log x)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlog.le)
  · have h2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹ ≤ 1 + Real.log x :=
      (sum_inv_le_one_add_log hfl).trans
        (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le hx0.le)) 1)
    calc (Real.log x)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)⁻¹
        ≤ (Real.log x)⁻¹ * (1 + Real.log x) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlog.le)
      _ = 1 + (Real.log x)⁻¹ := by rw [mul_add, mul_one, inv_mul_cancel₀ hlog.ne', add_comm]

private lemma tendsto_inv_log_atTop :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

/-- Logarithmic density is unique when it exists. -/
theorem HasLogarithmicDensity.unique {A : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasLogarithmicDensity A d₁) (h₂ : HasLogarithmicDensity A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every logarithmic density is nonnegative. -/
theorem HasLogarithmicDensity.nonneg {A : Set ℕ} {d : ℝ} (h : HasLogarithmicDensity A d) :
    0 ≤ d :=
  ge_of_tendsto h (Filter.eventually_atTop.mpr ⟨1, fun _ hx ↦ logPartialDensity_nonneg A hx⟩)

/-- Monotonicity of logarithmic density with respect to set inclusion. -/
theorem HasLogarithmicDensity.le_of_subset {A B : Set ℕ} {d₁ d₂ : ℝ}
    (hA : HasLogarithmicDensity A d₁) (hB : HasLogarithmicDensity B d₂) (hAB : A ⊆ B) :
    d₁ ≤ d₂ :=
  le_of_tendsto_of_tendsto hA hB
    (Filter.eventually_atTop.mpr ⟨1, fun _ hx ↦ logPartialDensity_mono hAB hx⟩)

/-- The empty set has logarithmic density $0$. -/
theorem hasLogarithmicDensity_empty : HasLogarithmicDensity ∅ 0 :=
  tendsto_const_nhds.congr fun x ↦ (logPartialDensity_empty x).symm

/-- The full set $\mathbb{N}$ has logarithmic density $1$. -/
theorem hasLogarithmicDensity_univ : HasLogarithmicDensity Set.univ 1 := by
  have hup : Filter.Tendsto (fun x : ℝ ↦ 1 + (Real.log x)⁻¹) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_inv_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact (logPartialDensity_univ_bounds hx).1
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact (logPartialDensity_univ_bounds hx).2

/-- Every logarithmic density is at most $1$. -/
theorem HasLogarithmicDensity.le_one {A : Set ℕ} {d : ℝ} (h : HasLogarithmicDensity A d) :
    d ≤ 1 :=
  h.le_of_subset hasLogarithmicDensity_univ (Set.subset_univ A)

/-- Any subset of a set of logarithmic density $0$ has logarithmic density $0$. -/
theorem hasLogarithmicDensity_zero_of_subset {A B : Set ℕ} (hAB : A ⊆ B)
    (hB : HasLogarithmicDensity B 0) : HasLogarithmicDensity A 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact logPartialDensity_nonneg A hx
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact logPartialDensity_mono hAB hx

/-- If $A$ has logarithmic density $d$, then its complement $A^c$ has logarithmic density
$1 - d$. -/
theorem HasLogarithmicDensity.compl {A : Set ℕ} {d : ℝ} (h : HasLogarithmicDensity A d) :
    HasLogarithmicDensity Aᶜ (1 - d) :=
  (hasLogarithmicDensity_univ.sub h).congr fun x ↦ (logPartialDensity_compl A x).symm

/-- Finite additivity of logarithmic density on disjoint subsets of $\mathbb{N}$. -/
theorem HasLogarithmicDensity.union_disjoint {A B : Set ℕ} {d₁ d₂ : ℝ}
    (hA : HasLogarithmicDensity A d₁) (hB : HasLogarithmicDensity B d₂)
    (hdisj : Disjoint A B) : HasLogarithmicDensity (A ∪ B) (d₁ + d₂) :=
  (hA.add hB).congr fun x ↦ (logPartialDensity_union_disjoint hdisj x).symm

/-- Set-difference rule for logarithmic density when $A \subseteq B$. -/
theorem HasLogarithmicDensity.sdiff_of_subset {A B : Set ℕ} {d₁ d₂ : ℝ}
    (hA : HasLogarithmicDensity A d₁) (hB : HasLogarithmicDensity B d₂) (hAB : A ⊆ B) :
    HasLogarithmicDensity (B \ A) (d₂ - d₁) :=
  (hB.sub hA).congr fun x ↦ (logPartialDensity_sdiff_of_subset hAB x).symm

private lemma hasLogarithmicDensity_of_symmDiff_zero {A B : Set ℕ} {d : ℝ}
    (hΔ : HasLogarithmicDensity (symmDiff A B) 0) (hA : HasLogarithmicDensity A d) :
    HasLogarithmicDensity B d := by
  have hdiff : Filter.Tendsto (fun x : ℝ ↦ logPartialDensity B x - logPartialDensity A x)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΔ
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_sub_comm]; exact abs_logPartialDensity_sub_le_symmDiff A B hx
  rw [hasLogarithmicDensity_iff]
  simpa only [add_zero, add_sub_cancel] using hA.add hdiff

/-- If $A \triangle B$ has logarithmic density $0$, then $A$ and $B$ have the same logarithmic
density. -/
theorem HasLogarithmicDensity.congr_of_symmDiff_zero {A B : Set ℕ} {d : ℝ}
    (hΔ : HasLogarithmicDensity (symmDiff A B) 0) :
    HasLogarithmicDensity A d ↔ HasLogarithmicDensity B d :=
  ⟨hasLogarithmicDensity_of_symmDiff_zero hΔ,
    hasLogarithmicDensity_of_symmDiff_zero (by rwa [symmDiff_comm])⟩

/-- Discrete-to-continuous equivalence for logarithmic density: $A$ has logarithmic density $d$
if and only if `Nat.logPartialDensity A N` tends to $d$ along $N \in \mathbb{N}$. -/
theorem hasLogarithmicDensity_iff_nat (A : Set ℕ) (d : ℝ) :
    HasLogarithmicDensity A d ↔
      Filter.Tendsto (fun N : ℕ ↦ logPartialDensity A (N : ℝ)) Filter.atTop (nhds d) := by
  refine ⟨fun h ↦ h.comp tendsto_natCast_atTop_atTop, fun hnat ↦ ?_⟩
  have hfl_top : Filter.Tendsto (fun x : ℝ ↦ ⌊x⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun x hx ↦ Nat.le_floor hx⟩
  have hfl : Filter.Tendsto (fun x : ℝ ↦ logPartialDensity A (⌊x⌋₊ : ℝ)) Filter.atTop (nhds d) :=
    hnat.comp hfl_top
  have hratio : Filter.Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ) / Real.log x)
      Filter.atTop (nhds 1) := by
    have hlo : Filter.Tendsto (fun x : ℝ ↦ 1 - Real.log 2 / Real.log x) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun x : ℝ ↦ Real.log 2 / Real.log x) Filter.atTop (nhds 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_log_atTop.const_mul (Real.log 2)
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      have hlog_le : Real.log x - Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := by
        rw [← Real.log_div (by linarith) two_ne_zero]
        exact Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x])
      rw [le_div_iff₀ hlog, sub_mul, one_mul, div_mul_cancel₀ _ hlog.ne']; exact hlog_le
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) :=
        Nat.cast_pos.mpr (Nat.le_floor (by norm_num; linarith))
      rw [div_le_one (Real.log_pos (by linarith))]
      exact Real.log_le_log hfl_pos (Nat.floor_le (by linarith))
  have hprod : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log (⌊x⌋₊ : ℝ) / Real.log x) * logPartialDensity A (⌊x⌋₊ : ℝ))
      Filter.atTop (nhds d) := by simpa only [one_mul] using hratio.mul hfl
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hlog_fl : Real.log (⌊x⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊x⌋₊ by omega))).ne'
  simp only [logPartialDensity_apply, Nat.floor_natCast]
  rw [div_eq_mul_inv, mul_comm (Real.log (⌊x⌋₊ : ℝ)) (Real.log x)⁻¹, mul_assoc,
    ← mul_assoc (Real.log (⌊x⌋₊ : ℝ)), mul_inv_cancel₀ hlog_fl, one_mul]

/-- The set of prime numbers has logarithmic density $0$. -/
theorem hasLogarithmicDensity_primes_zero : HasLogarithmicDensity {p : ℕ | p.Prime} 0 := by
  have hloglog : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x)
      Filter.atTop (nhds 0) := by
    have hinv_sqrt : Filter.Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have hup : Filter.Tendsto (fun t : ℝ ↦ 2 / Real.sqrt t) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv_sqrt.const_mul 2
    have hbase : Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        exact div_nonneg (Real.log_nonneg ht) (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
        have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
          conv_lhs => rw [← Real.sq_sqrt (show (0 : ℝ) ≤ t by linarith)]
          rw [Real.log_pow]; norm_num
        have hle : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
          linarith [Real.log_le_sub_one_of_pos hs]
        rw [hlog_sq, div_le_div_iff₀ (by linarith) hs]
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ t by linarith)]
    exact hbase.comp Real.tendsto_log_atTop
  have htail : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x)⁻¹ *
        (EulerProduct.meisselMertensConstant + 15 / Real.log x))
      Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto
        (fun x : ℝ ↦ EulerProduct.meisselMertensConstant + 15 / Real.log x)
        Filter.atTop (nhds EulerProduct.meisselMertensConstant) := by
      simpa only [add_zero, div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.add (tendsto_inv_log_atTop.const_mul 15)
    simpa only [zero_mul] using tendsto_inv_log_atTop.mul hinner
  have hupper : Filter.Tendsto
      (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x +
        (Real.log x)⁻¹ * (EulerProduct.meisselMertensConstant + 15 / Real.log x))
      Filter.atTop (nhds 0) := by simpa only [add_zero] using hloglog.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact logPartialDensity_nonneg _ (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hmert_le : EulerProduct.mertensSecondSum x ≤
        Real.log (Real.log x) + (EulerProduct.meisselMertensConstant + 15 / Real.log x) := by
      linarith [(abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)).2]
    have heq : logPartialDensity {p : ℕ | p.Prime} x =
        (Real.log x)⁻¹ * EulerProduct.mertensSecondSum x := by
      rw [logPartialDensity_eq_filter, EulerProduct.mertensSecondSum_eq,
        Nat.primesLE_eq_filter_Icc_one]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [one_div]
    rw [heq]
    calc (Real.log x)⁻¹ * EulerProduct.mertensSecondSum x
        ≤ (Real.log x)⁻¹ * (Real.log (Real.log x) +
            (EulerProduct.meisselMertensConstant + 15 / Real.log x)) :=
          mul_le_mul_of_nonneg_left hmert_le (inv_nonneg.mpr hlog.le)
      _ = Real.log (Real.log x) / Real.log x +
            (Real.log x)⁻¹ * (EulerProduct.meisselMertensConstant + 15 / Real.log x) := by ring

end Nat

namespace Set

/-- Every finite subset of $\mathbb{N}$ has logarithmic density $0$. -/
theorem Finite.hasLogarithmicDensity_zero {A : Set ℕ} (hA : A.Finite) :
    Nat.HasLogarithmicDensity A 0 := by
  classical
  let C : ℝ := ∑ n ∈ hA.toFinset, (n : ℝ)⁻¹
  have hup : Filter.Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹ * C) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    simpa only [zero_mul] using hinv.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact Nat.logPartialDensity_nonneg A hx
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Nat.logPartialDensity_eq_filter]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_nonneg (by linarith)))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ hA.mem_toFinset.mpr (Finset.mem_filter.mp hn).2) (fun _ _ _ ↦ by positivity)

end Set
