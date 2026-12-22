module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Discrete-Time Nonautonomous Linear Systems, Growth Rates, and $\mu$-Dichotomies

This module develops foundational infrastructure for discrete-time nonautonomous linear
systems $x_{n+1} = A_n x_n$ on real normed spaces, generalized discrete growth rates, their
piecewise-linear extensions and explicit inverses, discrete evolution families with backward
kernel-restriction inverses, nonuniform $\mu$-ordinary dichotomies and nonuniform $\mu$-dichotomies,
and time-rescaled discrete systems together with the technical scaling inequalities.

## Main declarations

- `Dynamics.IsDiscreteGrowthRate`, `Dynamics.discreteExpRate`, `Dynamics.discretePolyRate`,
  `Dynamics.HasBoundedDiscreteRatio`: discrete growth rates $\mu : \mathbb{N} \to \mathbb{R}$,
  canonical exponential and polynomial examples, and bounded successive-ratio condition
  $\mu_{n+1} / \mu_n \le \theta$.
- `Dynamics.discreteGrowthInterp`, `Dynamics.discreteGrowthInterpInv`,
  `Dynamics.bijOn_discreteGrowthInterp`, `Dynamics.continuousOn_discreteGrowthInterp`,
  `Dynamics.continuousOn_discreteGrowthInterpInv`: piecewise-linear extension $\widetilde{\mu}$ on
  $[0, +\infty)$ and its explicit inverse $\widetilde{\mu}^{-1}$ on $[1, +\infty)$.
- `Dynamics.discreteEvol`, `Dynamics.IsKerIsomorphism`, `Dynamics.discreteEvolBack`,
  `Dynamics.discreteEvolEquiv`: forward discrete evolution operator $\Phi_A(m, k)$,
  kernel-restriction isomorphism property, backward evolution operator $\Phi_A(m, k)$ on
  $\ker P_k$ for $m \le k$, and two-sided evolution automorphisms for invertible families.
- `Dynamics.HasDiscreteMuOrdinaryDichotomyWith`, `Dynamics.HasDiscreteMuOrdinaryDichotomy`,
  `Dynamics.HasDiscreteMuDichotomyWith`, `Dynamics.HasDiscreteMuDichotomyRel`,
  `Dynamics.HasDiscreteMuDichotomy`: nonuniform $\mu$-ordinary dichotomy and nonuniform
  $\mu$-dichotomy predicates, together with the implication from nonuniform $\mu$-dichotomy to
  nonuniform $\mu$-ordinary dichotomy at any positive scale.
- `Dynamics.rescaledIndex`, `Dynamics.discreteRescaledOp`, `Dynamics.discreteRescaledProj`,
  `Dynamics.le_mu_rescaledIndex_and_le_mul`, `Dynamics.mu_rescaledIndex_succ_div_le`,
  `Dynamics.mu_div_rescaledIndex_le_sq`: time-rescaled discrete system $Q^{\mu,\eta}$ and its
  scaling inequalities.
- Non-vacuity positive and negative witnesses on the nontrivial normed space $\mathbb{R}$.
-/

@[expose] public section

open Filter Set

namespace Dynamics

/-! ### Discrete growth rates -/

section DiscreteGrowthRate

/-- A sequence `μ : ℕ → ℝ` is a discrete growth rate if `μ 0 = 1`, `μ` is strictly increasing, and
`μ n → +∞` as `n → ∞`. -/
def IsDiscreteGrowthRate (μ : ℕ → ℝ) : Prop :=
  μ 0 = 1 ∧ StrictMono μ ∧ Tendsto μ atTop atTop

lemma isDiscreteGrowthRate_def (μ : ℕ → ℝ) :
    IsDiscreteGrowthRate μ ↔ μ 0 = 1 ∧ StrictMono μ ∧ Tendsto μ atTop atTop := Iff.rfl

@[simp, grind =]
lemma isDiscreteGrowthRate_iff {μ : ℕ → ℝ} :
    IsDiscreteGrowthRate μ ↔ μ 0 = 1 ∧ StrictMono μ ∧ Tendsto μ atTop atTop := Iff.rfl

namespace IsDiscreteGrowthRate

variable {μ : ℕ → ℝ}

lemma apply_zero (hμ : IsDiscreteGrowthRate μ) : μ 0 = 1 := hμ.1

lemma strictMono (hμ : IsDiscreteGrowthRate μ) : StrictMono μ := hμ.2.1

lemma tendsto_atTop (hμ : IsDiscreteGrowthRate μ) : Tendsto μ atTop atTop := hμ.2.2

lemma monotone (hμ : IsDiscreteGrowthRate μ) : Monotone μ := hμ.strictMono.monotone

lemma lt_of_lt (hμ : IsDiscreteGrowthRate μ) {m n : ℕ} (h : m < n) : μ m < μ n :=
  hμ.strictMono h

lemma le_of_le (hμ : IsDiscreteGrowthRate μ) {m n : ℕ} (h : m ≤ n) : μ m ≤ μ n :=
  hμ.monotone h

lemma one_le (hμ : IsDiscreteGrowthRate μ) (n : ℕ) : 1 ≤ μ n := by
  simpa only [hμ.apply_zero] using hμ.le_of_le (Nat.zero_le n)

lemma pos (hμ : IsDiscreteGrowthRate μ) (n : ℕ) : 0 < μ n :=
  lt_of_lt_of_le zero_lt_one (hμ.one_le n)

lemma sub_pos (hμ : IsDiscreteGrowthRate μ) (n : ℕ) : 0 < μ (n + 1) - μ n :=
  _root_.sub_pos.mpr (hμ.lt_of_lt (Nat.lt_succ_self n))

end IsDiscreteGrowthRate

/-- The canonical exponential discrete growth rate `n ↦ exp n`. -/
noncomputable def discreteExpRate (n : ℕ) : ℝ := Real.exp n

lemma discreteExpRate_def (n : ℕ) : discreteExpRate n = Real.exp n := rfl

@[simp, grind =]
lemma discreteExpRate_apply (n : ℕ) : discreteExpRate n = Real.exp n := rfl

/-- The exponential sequence `n ↦ exp n` is a discrete growth rate. -/
theorem isDiscreteGrowthRate_discreteExpRate : IsDiscreteGrowthRate discreteExpRate := by
  refine ⟨by simp [discreteExpRate], ?_, ?_⟩
  · intro m n hmn
    exact Real.exp_lt_exp.mpr (Nat.cast_lt.mpr hmn)
  · exact Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop

/-- The canonical polynomial discrete growth rate `n ↦ n + 1`. -/
def discretePolyRate (n : ℕ) : ℝ := (n : ℝ) + 1

lemma discretePolyRate_def (n : ℕ) : discretePolyRate n = (n : ℝ) + 1 := rfl

@[simp, grind =]
lemma discretePolyRate_apply (n : ℕ) : discretePolyRate n = (n : ℝ) + 1 := rfl

/-- The polynomial sequence `n ↦ n + 1` is a discrete growth rate. -/
theorem isDiscreteGrowthRate_discretePolyRate : IsDiscreteGrowthRate discretePolyRate := by
  refine ⟨by simp [discretePolyRate], ?_, ?_⟩
  · intro m n hmn
    dsimp [discretePolyRate]
    exact add_lt_add_left (Nat.cast_lt.mpr hmn) 1
  · exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp
      tendsto_natCast_atTop_atTop

/-- A discrete sequence `μ` has bounded successive ratios by `θ` if `μ (n + 1) / μ n ≤ θ` for all
`n : ℕ`. -/
def HasBoundedDiscreteRatio (μ : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ n : ℕ, μ (n + 1) / μ n ≤ θ

lemma hasBoundedDiscreteRatio_def (μ : ℕ → ℝ) (θ : ℝ) :
    HasBoundedDiscreteRatio μ θ ↔ ∀ n : ℕ, μ (n + 1) / μ n ≤ θ := Iff.rfl

@[simp, grind =]
lemma hasBoundedDiscreteRatio_iff {μ : ℕ → ℝ} {θ : ℝ} :
    HasBoundedDiscreteRatio μ θ ↔ ∀ n : ℕ, μ (n + 1) / μ n ≤ θ := Iff.rfl

/-- For any discrete growth rate with successive ratios bounded by `θ`, one has `1 ≤ θ`. -/
lemma HasBoundedDiscreteRatio.one_le_of_isDiscreteGrowthRate {μ : ℕ → ℝ} {θ : ℝ}
    (hθ : HasBoundedDiscreteRatio μ θ) (hμ : IsDiscreteGrowthRate μ) : 1 ≤ θ := by
  have h1 : μ 0 ≤ μ 1 := hμ.le_of_le (Nat.zero_le 1)
  have h0 : 0 < μ 0 := hμ.pos 0
  have hdiv : 1 ≤ μ 1 / μ 0 := (one_le_div h0).mpr h1
  exact le_trans hdiv (hθ 0)

lemma HasBoundedDiscreteRatio.mul_le {μ : ℕ → ℝ} {θ : ℝ}
    (hθ : HasBoundedDiscreteRatio μ θ) (hμ : IsDiscreteGrowthRate μ) (n : ℕ) :
    μ (n + 1) ≤ θ * μ n :=
  (div_le_iff₀ (hμ.pos n)).mp (hθ n)

/-- The exponential discrete growth rate has bounded successive ratio `exp 1`. -/
theorem hasBoundedDiscreteRatio_discreteExpRate :
    HasBoundedDiscreteRatio discreteExpRate (Real.exp 1) := by
  intro n
  simp only [discreteExpRate_apply, Nat.cast_add, Nat.cast_one, Real.exp_add]
  rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

/-- The polynomial discrete growth rate has bounded successive ratio `2`. -/
theorem hasBoundedDiscreteRatio_discretePolyRate :
    HasBoundedDiscreteRatio discretePolyRate 2 := by
  intro n
  simp only [discretePolyRate_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  push_cast
  linarith

end DiscreteGrowthRate

/-! ### Piecewise-linear extension and explicit inverse -/

section DiscreteGrowthInterp

/-- The piecewise-linear extension `t ↦ μ ⌊t⌋ + (t - ⌊t⌋) * (μ (⌊t⌋ + 1) - μ ⌊t⌋)` of a sequence
`μ : ℕ → ℝ` on `[0, +∞)`. -/
noncomputable def discreteGrowthInterp (μ : ℕ → ℝ) (t : ℝ) : ℝ :=
  let n := Nat.floor t
  μ n + (t - n) * (μ (n + 1) - μ n)

lemma discreteGrowthInterp_def (μ : ℕ → ℝ) (t : ℝ) :
    discreteGrowthInterp μ t =
      μ (Nat.floor t) + (t - Nat.floor t) * (μ (Nat.floor t + 1) - μ (Nat.floor t)) := rfl

@[simp, grind =]
lemma discreteGrowthInterp_nat (μ : ℕ → ℝ) (n : ℕ) :
    discreteGrowthInterp μ n = μ n := by
  simp [discreteGrowthInterp]

/-- On any closed unit interval `[n, n + 1]`, `discreteGrowthInterp μ` agrees with the affine
interpolant between `μ n` and `μ (n + 1)`. -/
lemma discreteGrowthInterp_of_mem_Icc (μ : ℕ → ℝ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    discreteGrowthInterp μ t = μ n + (t - n) * (μ (n + 1) - μ n) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfl : Nat.floor t = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht.1)).mpr
      ⟨ht.1, by simpa only [Nat.cast_add, Nat.cast_one] using hlt⟩
    simp [discreteGrowthInterp, hfl]
  · rw [discreteGrowthInterp_nat]
    push_cast
    ring

/-- For a discrete growth rate `μ`, `discreteGrowthInterp μ` is strictly increasing on `[0, +∞)`. -/
theorem strictMonoOn_discreteGrowthInterp {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    StrictMonoOn (discreteGrowthInterp μ) (Ici 0) := by
  intro s hs t ht hst
  set m := Nat.floor s
  set n := Nat.floor t
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs
  have hs_lt : s < m + 1 := Nat.lt_floor_add_one s
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < n + 1 := Nat.lt_floor_add_one t
  have hmn : m ≤ n := Nat.floor_mono (le_of_lt hst)
  have hms : discreteGrowthInterp μ s = μ m + (s - m) * (μ (m + 1) - μ m) := rfl
  have hnt : discreteGrowthInterp μ t = μ n + (t - n) * (μ (n + 1) - μ n) := rfl
  rw [hms, hnt]
  rcases eq_or_lt_of_le hmn with hEq | hLt
  · rw [← hEq]
    have hdiff : 0 < μ (m + 1) - μ m := hμ.sub_pos m
    have hsub : s - m < t - m := sub_lt_sub_right hst _
    linarith [mul_lt_mul_of_pos_right hsub hdiff]
  · have h1 : μ m + (s - m) * (μ (m + 1) - μ m) < μ (m + 1) := by
      have hdiff : 0 < μ (m + 1) - μ m := hμ.sub_pos m
      have hsub : s - m < 1 := by linarith
      nlinarith
    have h2 : μ (m + 1) ≤ μ n := hμ.le_of_le (Nat.succ_le_of_lt hLt)
    have h3 : μ n ≤ μ n + (t - n) * (μ (n + 1) - μ n) := by
      have hdiff : 0 ≤ μ (n + 1) - μ n := le_of_lt (hμ.sub_pos n)
      have hsub : 0 ≤ t - n := sub_nonneg.mpr hn_le
      nlinarith
    linarith

/-- For any sequence `μ : ℕ → ℝ`, `discreteGrowthInterp μ` is continuous on `[0, +∞)`. -/
theorem continuousOn_discreteGrowthInterp (μ : ℕ → ℝ) :
    ContinuousOn (discreteGrowthInterp μ) (Ici 0) := by
  intro t ht
  set n := Nat.floor t
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n + 1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  have h_affine (k : ℕ) :
      Continuous (fun x : ℝ ↦ μ k + (x - k) * (μ (k + 1) - μ k)) := by fun_prop
  have h_right : ContinuousWithinAt (discreteGrowthInterp μ) (Ici t) t := by
    have h_ev : discreteGrowthInterp μ =ᶠ[nhdsWithin t (Ici t)]
        (fun x : ℝ ↦ μ n + (x - n) * (μ (n + 1) - μ n)) := by
      have hmem : Ico t ((n + 1 : ℕ) : ℝ) ∈ nhdsWithin t (Ici t) := Ico_mem_nhdsGE ht_lt
      filter_upwards [hmem] with x hx
      exact discreteGrowthInterp_of_mem_Icc μ ⟨le_trans hn_le hx.1, le_of_lt hx.2⟩
    exact ((h_affine n).continuousWithinAt).congr_of_eventuallyEq h_ev
      (discreteGrowthInterp_of_mem_Icc μ ⟨hn_le, le_of_lt ht_lt⟩)
  rcases eq_or_lt_of_le hn_le with hEq | hLt
  · cases hn : n with
    | zero =>
      have ht0 : t = 0 := by rw [← hEq, hn, Nat.cast_zero]
      rw [ht0]
      simpa only [ht0] using h_right
    | succ k =>
      have ht_eq : ((k + 1 : ℕ) : ℝ) = t := by rwa [hn] at hEq
      have h_left : ContinuousWithinAt (discreteGrowthInterp μ) (Iic t) t := by
        have hk_lt : (k : ℝ) < t := by
          rw [← ht_eq]
          exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
        have h_ev : discreteGrowthInterp μ =ᶠ[nhdsWithin t (Iic t)]
            (fun x : ℝ ↦ μ k + (x - k) * (μ (k + 1) - μ k)) := by
          have hmem : Ioc (k : ℝ) t ∈ nhdsWithin t (Iic t) := Ioc_mem_nhdsLE hk_lt
          filter_upwards [hmem] with x hx
          exact discreteGrowthInterp_of_mem_Icc μ ⟨le_of_lt hx.1, ht_eq.symm ▸ hx.2⟩
        exact ((h_affine k).continuousWithinAt).congr_of_eventuallyEq h_ev
          (discreteGrowthInterp_of_mem_Icc μ ⟨le_of_lt hk_lt, ht_eq.symm.le⟩)
      exact (continuousAt_iff_continuous_left_right.mpr ⟨h_left, h_right⟩).continuousWithinAt
  · have h_ev : discreteGrowthInterp μ =ᶠ[nhds t]
        (fun x : ℝ ↦ μ n + (x - n) * (μ (n + 1) - μ n)) := by
      filter_upwards [Ioo_mem_nhds hLt ht_lt] with x hx
      exact discreteGrowthInterp_of_mem_Icc μ ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact (((h_affine n).continuousAt).congr_of_eventuallyEq h_ev).continuousWithinAt

/-- `discreteGrowthInterp μ` maps `[0, +∞)` into `[1, +∞)` for any discrete growth rate `μ`. -/
lemma mapsTo_discreteGrowthInterp {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    MapsTo (discreteGrowthInterp μ) (Ici 0) (Ici 1) := by
  intro t ht
  rw [mem_Ici]
  have h0 : discreteGrowthInterp μ 0 = 1 := by
    simpa only [Nat.cast_zero, hμ.apply_zero] using discreteGrowthInterp_nat μ 0
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact le_of_eq h0.symm
  · exact le_of_lt (h0 ▸ strictMonoOn_discreteGrowthInterp hμ (mem_Ici.mpr le_rfl) ht hpos)

/-- The explicit inverse `discreteGrowthInterpInv μ : ℝ → ℝ` of `discreteGrowthInterp μ` on
`[1, +∞)`, defined using `Nat.find` on `∃ n, y < μ (n + 1)` and defaulting to `0` outside the
domain. -/
noncomputable def discreteGrowthInterpInv (μ : ℕ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact
    if h : ∃ n : ℕ, y < μ (n + 1) then
      let n := Nat.find h
      (n : ℝ) + (y - μ n) / (μ (n + 1) - μ n)
    else 0

lemma discreteGrowthInterpInv_def (μ : ℕ → ℝ) (y : ℝ) :
    discreteGrowthInterpInv μ y =
      by
        classical
        exact
          if h : ∃ n : ℕ, y < μ (n + 1) then
            (Nat.find h : ℝ) + (y - μ (Nat.find h)) / (μ (Nat.find h + 1) - μ (Nat.find h))
          else 0 := rfl

private lemma exists_lt_succ_of_isDiscreteGrowthRate {μ : ℕ → ℝ}
    (hμ : IsDiscreteGrowthRate μ) (y : ℝ) : ∃ n : ℕ, y < μ (n + 1) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hμ.tendsto_atTop) (y + 1)
  refine ⟨N, ?_⟩
  have h1 : y + 1 ≤ μ (N + 1) := hN (N + 1) (Nat.le_succ N)
  linarith

private lemma nat_find_spec_of_mem_Ico {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    {n : ℕ} {y : ℝ} (hy_lo : μ n ≤ y) (hy_hi : y < μ (n + 1)) :
    Nat.find (exists_lt_succ_of_isDiscreteGrowthRate hμ y) = n := by
  classical
  have hle : Nat.find (exists_lt_succ_of_isDiscreteGrowthRate hμ y) ≤ n :=
    Nat.find_min' _ hy_hi
  by_contra hne
  have hlt : Nat.find (exists_lt_succ_of_isDiscreteGrowthRate hμ y) < n :=
    lt_of_le_of_ne hle hne
  have hsucc : Nat.find (exists_lt_succ_of_isDiscreteGrowthRate hμ y) + 1 ≤ n :=
    Nat.succ_le_of_lt hlt
  have h1 : μ (Nat.find (exists_lt_succ_of_isDiscreteGrowthRate hμ y) + 1) ≤ μ n :=
    hμ.le_of_le hsucc
  have h2 : y < μ (Nat.find (exists_lt_succ_of_isDiscreteGrowthRate hμ y) + 1) :=
    Nat.find_spec (exists_lt_succ_of_isDiscreteGrowthRate hμ y)
  linarith

/-- On any half-open interval `[μ n, μ (n + 1))`, `discreteGrowthInterpInv μ` takes the explicit
affine value `n + (y - μ n) / (μ (n + 1) - μ n)`. -/
lemma discreteGrowthInterpInv_of_mem_Ico {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    {n : ℕ} {y : ℝ} (hy : y ∈ Ico (μ n) (μ (n + 1))) :
    discreteGrowthInterpInv μ y = (n : ℝ) + (y - μ n) / (μ (n + 1) - μ n) := by
  classical
  have hex : ∃ k : ℕ, y < μ (k + 1) := ⟨n, hy.2⟩
  rw [discreteGrowthInterpInv, dite_eq_left_of_eq_true (eq_true hex)]
  have hfind : Nat.find hex = n := nat_find_spec_of_mem_Ico hμ hy.1 hy.2
  simp [hfind]

/-- For a discrete growth rate `μ` and `1 ≤ y`, `discreteGrowthInterpInv μ y` lies in `[0, +∞)`. -/
lemma mapsTo_discreteGrowthInterpInv {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    MapsTo (discreteGrowthInterpInv μ) (Ici 1) (Ici 0) := by
  classical
  intro y hy
  rw [mem_Ici] at hy ⊢
  have hex := exists_lt_succ_of_isDiscreteGrowthRate hμ y
  rw [discreteGrowthInterpInv, dite_eq_left_of_eq_true (eq_true hex)]
  set n := Nat.find hex
  have hlo : μ n ≤ y := by
    cases hn : n with
    | zero => simpa only [hμ.apply_zero] using hy
    | succ k =>
      by_contra hlt
      push Not at hlt
      have hklt : k < Nat.find hex := by omega
      exact Nat.find_min hex hklt hlt
  have hfrac : 0 ≤ (y - μ n) / (μ (n + 1) - μ n) :=
    div_nonneg (sub_nonneg.mpr hlo) (le_of_lt (hμ.sub_pos n))
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For a discrete growth rate `μ` and `1 ≤ y`, letting `n = ⌊discreteGrowthInterpInv μ y⌋`, we have
`μ n ≤ y < μ (n + 1)`. -/
theorem floor_discreteGrowthInterpInv_spec {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    {y : ℝ} (hy : 1 ≤ y) :
    let n := Nat.floor (discreteGrowthInterpInv μ y)
    μ n ≤ y ∧ y < μ (n + 1) := by
  classical
  have hex := exists_lt_succ_of_isDiscreteGrowthRate hμ y
  set k := Nat.find hex
  have hk_hi : y < μ (k + 1) := Nat.find_spec hex
  have hk_lo : μ k ≤ y := by
    cases hk : k with
    | zero => simpa only [hμ.apply_zero] using hy
    | succ j =>
      by_contra hlt
      push Not at hlt
      have hjlt : j < Nat.find hex := by omega
      exact Nat.find_min hex hjlt hlt
  have hinv : discreteGrowthInterpInv μ y = (k : ℝ) + (y - μ k) / (μ (k + 1) - μ k) :=
    discreteGrowthInterpInv_of_mem_Ico hμ ⟨hk_lo, hk_hi⟩
  have hfrac_nonneg : 0 ≤ (y - μ k) / (μ (k + 1) - μ k) :=
    div_nonneg (sub_nonneg.mpr hk_lo) (le_of_lt (hμ.sub_pos k))
  have hfrac_lt_one : (y - μ k) / (μ (k + 1) - μ k) < 1 :=
    (div_lt_one (hμ.sub_pos k)).mpr (sub_lt_sub_right hk_hi _)
  have hfl : Nat.floor (discreteGrowthInterpInv μ y) = k := by
    rw [hinv]
    exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
      ⟨by linarith, by linarith⟩
  dsimp only
  rw [hfl]
  exact ⟨hk_lo, hk_hi⟩

/-- `discreteGrowthInterp μ` is a left inverse to `discreteGrowthInterpInv μ` on `[1, +∞)`. -/
theorem discreteGrowthInterp_discreteGrowthInterpInv {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    {y : ℝ} (hy : 1 ≤ y) :
    discreteGrowthInterp μ (discreteGrowthInterpInv μ y) = y := by
  have hspec := floor_discreteGrowthInterpInv_spec hμ hy
  set n := Nat.floor (discreteGrowthInterpInv μ y)
  have hinv : discreteGrowthInterpInv μ y = (n : ℝ) + (y - μ n) / (μ (n + 1) - μ n) :=
    discreteGrowthInterpInv_of_mem_Ico hμ ⟨hspec.1, hspec.2⟩
  have hdiff_ne : μ (n + 1) - μ n ≠ 0 := ne_of_gt (hμ.sub_pos n)
  rw [discreteGrowthInterp_def]
  change μ n + (discreteGrowthInterpInv μ y - n) * (μ (n + 1) - μ n) = y
  rw [hinv, add_sub_cancel_left, div_mul_cancel₀ _ hdiff_ne, add_sub_cancel]

/-- `discreteGrowthInterpInv μ` is a left inverse to `discreteGrowthInterp μ` on `[0, +∞)`. -/
theorem discreteGrowthInterpInv_discreteGrowthInterp {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    {t : ℝ} (ht : 0 ≤ t) :
    discreteGrowthInterpInv μ (discreteGrowthInterp μ t) = t := by
  set n := Nat.floor t
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < n + 1 := Nat.lt_floor_add_one t
  have hdiff_pos : 0 < μ (n + 1) - μ n := hμ.sub_pos n
  have hval : discreteGrowthInterp μ t = μ n + (t - n) * (μ (n + 1) - μ n) := rfl
  have hy_lo : μ n ≤ discreteGrowthInterp μ t := by
    rw [hval]
    have h1 : 0 ≤ t - n := sub_nonneg.mpr hn_le
    nlinarith
  have hy_hi : discreteGrowthInterp μ t < μ (n + 1) := by
    rw [hval]
    have h1 : t - n < 1 := by linarith
    nlinarith
  rw [discreteGrowthInterpInv_of_mem_Ico hμ ⟨hy_lo, hy_hi⟩, hval, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (ne_of_gt hdiff_pos), add_sub_cancel]

lemma discreteGrowthInterpInv_apply {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) (n : ℕ) :
    discreteGrowthInterpInv μ (μ n) = n := by
  rw [← discreteGrowthInterp_nat μ n]
  exact discreteGrowthInterpInv_discreteGrowthInterp hμ (Nat.cast_nonneg n)

/-- `discreteGrowthInterp μ` maps `[0, +∞)` onto `[1, +∞)`. -/
theorem surjOn_discreteGrowthInterp {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    SurjOn (discreteGrowthInterp μ) (Ici 0) (Ici 1) := by
  intro y hy
  exact ⟨discreteGrowthInterpInv μ y, mapsTo_discreteGrowthInterpInv hμ hy,
    discreteGrowthInterp_discreteGrowthInterpInv hμ hy⟩

/-- `discreteGrowthInterp μ` is a bijection from `[0, +∞)` onto `[1, +∞)`. -/
theorem bijOn_discreteGrowthInterp {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    BijOn (discreteGrowthInterp μ) (Ici 0) (Ici 1) :=
  ⟨mapsTo_discreteGrowthInterp hμ,
    (strictMonoOn_discreteGrowthInterp hμ).injOn,
    surjOn_discreteGrowthInterp hμ⟩

/-- `discreteGrowthInterpInv μ` is strictly increasing on `[1, +∞)`. -/
theorem strictMonoOn_discreteGrowthInterpInv {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    StrictMonoOn (discreteGrowthInterpInv μ) (Ici 1) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hx' : discreteGrowthInterpInv μ x ∈ Ici 0 := mapsTo_discreteGrowthInterpInv hμ hx
  have hy' : discreteGrowthInterpInv μ y ∈ Ici 0 := mapsTo_discreteGrowthInterpInv hμ hy
  have hmono : discreteGrowthInterp μ (discreteGrowthInterpInv μ y) ≤
      discreteGrowthInterp μ (discreteGrowthInterpInv μ x) :=
    (strictMonoOn_discreteGrowthInterp hμ).monotoneOn hy' hx' hle
  rw [discreteGrowthInterp_discreteGrowthInterpInv hμ hx,
    discreteGrowthInterp_discreteGrowthInterpInv hμ hy] at hmono
  linarith

/-- On any closed interval `[μ n, μ (n + 1)]`, `discreteGrowthInterpInv μ` agrees with the affine
formula `n + (y - μ n) / (μ (n + 1) - μ n)`. -/
lemma discreteGrowthInterpInv_of_mem_Icc {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    {n : ℕ} {y : ℝ} (hy : y ∈ Icc (μ n) (μ (n + 1))) :
    discreteGrowthInterpInv μ y = (n : ℝ) + (y - μ n) / (μ (n + 1) - μ n) := by
  rcases lt_or_eq_of_le hy.2 with hlt | rfl
  · exact discreteGrowthInterpInv_of_mem_Ico hμ ⟨hy.1, hlt⟩
  · rw [discreteGrowthInterpInv_apply hμ (n + 1), div_self (ne_of_gt (hμ.sub_pos n)),
      Nat.cast_add, Nat.cast_one]

/-- `discreteGrowthInterpInv μ` is continuous on `[1, +∞)`. -/
theorem continuousOn_discreteGrowthInterpInv {μ : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ) :
    ContinuousOn (discreteGrowthInterpInv μ) (Ici 1) := by
  intro y hy
  have hspec := floor_discreteGrowthInterpInv_spec hμ hy
  set n := Nat.floor (discreteGrowthInterpInv μ y)
  have h_affine (k : ℕ) :
      Continuous (fun z : ℝ ↦ (k : ℝ) + (z - μ k) / (μ (k + 1) - μ k)) := by fun_prop
  have h_right : ContinuousWithinAt (discreteGrowthInterpInv μ) (Ici y) y := by
    have h_ev : discreteGrowthInterpInv μ =ᶠ[nhdsWithin y (Ici y)]
        (fun z : ℝ ↦ (n : ℝ) + (z - μ n) / (μ (n + 1) - μ n)) := by
      filter_upwards [Ico_mem_nhdsGE hspec.2] with z hz
      exact discreteGrowthInterpInv_of_mem_Icc hμ ⟨le_trans hspec.1 hz.1, le_of_lt hz.2⟩
    exact ((h_affine n).continuousWithinAt).congr_of_eventuallyEq h_ev
      (discreteGrowthInterpInv_of_mem_Icc hμ ⟨hspec.1, le_of_lt hspec.2⟩)
  rcases eq_or_lt_of_le hspec.1 with hEq | hLt
  · cases hn : n with
    | zero =>
      have hy1 : y = 1 := by rw [← hEq, hn, hμ.apply_zero]
      rw [hy1]
      simpa only [hy1] using h_right
    | succ k =>
      have hy_eq : μ (k + 1) = y := by rwa [hn] at hEq
      have h_left : ContinuousWithinAt (discreteGrowthInterpInv μ) (Iic y) y := by
        have hk_lt : μ k < y := by
          rw [← hy_eq]
          exact hμ.lt_of_lt (Nat.lt_succ_self k)
        have h_ev : discreteGrowthInterpInv μ =ᶠ[nhdsWithin y (Iic y)]
            (fun z : ℝ ↦ (k : ℝ) + (z - μ k) / (μ (k + 1) - μ k)) := by
          filter_upwards [Ioc_mem_nhdsLE hk_lt] with z hz
          exact discreteGrowthInterpInv_of_mem_Icc hμ ⟨le_of_lt hz.1, hy_eq.symm ▸ hz.2⟩
        exact ((h_affine k).continuousWithinAt).congr_of_eventuallyEq h_ev
          (discreteGrowthInterpInv_of_mem_Icc hμ ⟨le_of_lt hk_lt, hy_eq.symm.le⟩)
      exact (continuousAt_iff_continuous_left_right.mpr ⟨h_left, h_right⟩).continuousWithinAt
  · have h_ev : discreteGrowthInterpInv μ =ᶠ[nhds y]
        (fun z : ℝ ↦ (n : ℝ) + (z - μ n) / (μ (n + 1) - μ n)) := by
      filter_upwards [Ioo_mem_nhds hLt hspec.2] with z hz
      exact discreteGrowthInterpInv_of_mem_Icc hμ ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact (((h_affine n).continuousAt).congr_of_eventuallyEq h_ev).continuousWithinAt

end DiscreteGrowthInterp

/-! ### Discrete evolution family and kernel-restriction backward inverses -/

section DiscreteEvolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isIdempotentElem_clm_apply {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) :
    P (P x) = P x :=
  DFunLike.congr_fun hP x

private lemma sub_proj_mem_ker {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) :
    (ContinuousLinearMap.id ℝ X - P) x ∈ LinearMap.ker (P : X →ₗ[ℝ] X) := by
  rw [LinearMap.mem_ker]
  change P (x - P x) = 0
  rw [map_sub, isIdempotentElem_clm_apply hP x, sub_self]

/-- Helper recursion defining `A_{k+d-1} ∘ ⋯ ∘ A_k` by induction on the step count `d`. -/
def discreteEvolAux (A : ℕ → X →L[ℝ] X) (k : ℕ) : ℕ → X →L[ℝ] X
  | 0 => ContinuousLinearMap.id ℝ X
  | d + 1 => (A (k + d)).comp (discreteEvolAux A k d)

/-- The forward discrete evolution operator `Φ_A(m, k) = A_{m-1} ∘ ⋯ ∘ A_k` for `m ≥ k`, with
`Φ_A(k, k) = id` (and defaulting to `id` when `m < k`). -/
def discreteEvol (A : ℕ → X →L[ℝ] X) (m k : ℕ) : X →L[ℝ] X :=
  discreteEvolAux A k (m - k)

lemma discreteEvol_def (A : ℕ → X →L[ℝ] X) (m k : ℕ) :
    discreteEvol A m k = discreteEvolAux A k (m - k) := rfl

@[simp, grind =]
lemma discreteEvol_self (A : ℕ → X →L[ℝ] X) (k : ℕ) :
    discreteEvol A k k = ContinuousLinearMap.id ℝ X := by
  simp [discreteEvol, discreteEvolAux]

/-- Step relation on the left: for `k ≤ m`, `Φ_A(m + 1, k) = A_m ∘ Φ_A(m, k)`. -/
lemma discreteEvol_succ_left (A : ℕ → X →L[ℝ] X) {m k : ℕ} (hkm : k ≤ m) :
    discreteEvol A (m + 1) k = (A m).comp (discreteEvol A m k) := by
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  have hadd : k + (m - k) = m := by omega
  simp only [discreteEvol, hsub, discreteEvolAux, hadd]

@[simp, grind =]
lemma discreteEvol_succ_self (A : ℕ → X →L[ℝ] X) (k : ℕ) :
    discreteEvol A (k + 1) k = A k := by
  rw [discreteEvol_succ_left A le_rfl, discreteEvol_self, ContinuousLinearMap.comp_id]

/-- Cocycle (semigroup) law: for `k ≤ n ≤ m`, `Φ_A(m, n) ∘ Φ_A(n, k) = Φ_A(m, k)`. -/
theorem discreteEvol_comp (A : ℕ → X →L[ℝ] X) {m n k : ℕ} (hnm : n ≤ m) (hkn : k ≤ n) :
    (discreteEvol A m n).comp (discreteEvol A n k) = discreteEvol A m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have hle1 : n ≤ n + d := Nat.le_add_right n d
    have hle2 : k ≤ n + d := le_trans hkn hle1
    rw [← Nat.add_assoc, discreteEvol_succ_left A hle1, discreteEvol_succ_left A hle2,
      ContinuousLinearMap.comp_assoc, ih hle1]

/-- Step relation on the right: for `k + 1 ≤ m`, `Φ_A(m, k + 1) ∘ A_k = Φ_A(m, k)`. -/
lemma discreteEvol_succ_right (A : ℕ → X →L[ℝ] X) {m k : ℕ} (hkm : k + 1 ≤ m) :
    (discreteEvol A m (k + 1)).comp (A k) = discreteEvol A m k := by
  rw [← discreteEvol_succ_self A k, discreteEvol_comp A hkm (Nat.le_succ k)]

/-- One-step projection invariance `A_k ∘ P_k = P_{k+1} ∘ A_k` for all `k ≥ 1` is equivalent to
evolution-family invariance `Φ_A(m, k) ∘ P_k = P_m ∘ Φ_A(m, k)` for all `1 ≤ k ≤ m`. -/
theorem discreteEvol_commute_proj_iff (A P : ℕ → X →L[ℝ] X) :
    (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ↔
      (∀ m k : ℕ, 1 ≤ k → k ≤ m →
        (discreteEvol A m k).comp (P k) = (P m).comp (discreteEvol A m k)) := by
  constructor
  · intro h m k hk hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simp
    | succ d ih =>
      have hkd : k ≤ k + d := Nat.le_add_right k d
      have hkd1 : 1 ≤ k + d := le_trans hk hkd
      rw [← Nat.add_assoc, discreteEvol_succ_left A hkd, ContinuousLinearMap.comp_assoc,
        ih hkd, ← ContinuousLinearMap.comp_assoc, h (k + d) hkd1, ContinuousLinearMap.comp_assoc]
  · intro h k hk
    simpa only [discreteEvol_succ_self] using h (k + 1) k hk (Nat.le_succ k)

/-- An operator `T : X →L[ℝ] X` restricts to a topological linear isomorphism from `ker P₁` onto
`ker P₂`. -/
def IsKerIsomorphism (T P₁ P₂ : X →L[ℝ] X) : Prop :=
  ∃ e : (LinearMap.ker (P₁ : X →ₗ[ℝ] X)) ≃L[ℝ] (LinearMap.ker (P₂ : X →ₗ[ℝ] X)),
    ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e v : X) = T v

lemma isKerIsomorphism_def (T P₁ P₂ : X →L[ℝ] X) :
    IsKerIsomorphism T P₁ P₂ ↔
      ∃ e : (LinearMap.ker (P₁ : X →ₗ[ℝ] X)) ≃L[ℝ] (LinearMap.ker (P₂ : X →ₗ[ℝ] X)),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e v : X) = T v := Iff.rfl

@[simp, grind =]
lemma isKerIsomorphism_iff {T P₁ P₂ : X →L[ℝ] X} :
    IsKerIsomorphism T P₁ P₂ ↔
      ∃ e : (LinearMap.ker (P₁ : X →ₗ[ℝ] X)) ≃L[ℝ] (LinearMap.ker (P₂ : X →ₗ[ℝ] X)),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e v : X) = T v := Iff.rfl

/-- The identity operator restricts to a kernel isomorphism for any operator `P`. -/
lemma isKerIsomorphism_id (P : X →L[ℝ] X) :
    IsKerIsomorphism (ContinuousLinearMap.id ℝ X) P P :=
  ⟨ContinuousLinearEquiv.refl ℝ _, fun _ ↦ rfl⟩

/-- Composition of kernel-restriction isomorphisms is a kernel-restriction isomorphism. -/
lemma IsKerIsomorphism.comp {T₁ T₂ P₁ P₂ P₃ : X →L[ℝ] X}
    (h₂ : IsKerIsomorphism T₂ P₂ P₃) (h₁ : IsKerIsomorphism T₁ P₁ P₂) :
    IsKerIsomorphism (T₂.comp T₁) P₁ P₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  refine ⟨e₁.trans e₂, fun v ↦ ?_⟩
  simp [he₂ (e₁ v), he₁ v]

/-- One-step kernel-restriction isomorphisms for `A_k` (`k ≥ 1`) are equivalent to
kernel-restriction isomorphisms for `Φ_A(m, n)` for all `1 ≤ n ≤ m`. -/
theorem discreteEvol_isKerIsomorphism_iff (A P : ℕ → X →L[ℝ] X) :
    (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ↔
      (∀ m n : ℕ, 1 ≤ n → n ≤ m → IsKerIsomorphism (discreteEvol A m n) (P n) (P m)) := by
  constructor
  · intro h m n hn hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction d with
    | zero => simpa using isKerIsomorphism_id (P n)
    | succ d ih =>
      have hnd : n ≤ n + d := Nat.le_add_right n d
      rw [← Nat.add_assoc, discreteEvol_succ_left A hnd]
      exact (h (n + d) (le_trans hn hnd)).comp (ih hnd)
  · intro h k hk
    simpa only [discreteEvol_succ_self] using h (k + 1) k hk (Nat.le_succ k)

/-- If `e : X ≃L[ℝ] X` intertwines `P₁` and `P₂` (`e ∘ P₁ = P₂ ∘ e`), then `(e : X →L[ℝ] X)` is a
kernel-restriction isomorphism from `ker P₁` onto `ker P₂`. -/
theorem isKerIsomorphism_of_isInvertible (e : X ≃L[ℝ] X) {P₁ P₂ : X →L[ℝ] X}
    (hcomm : (e : X →L[ℝ] X).comp P₁ = P₂.comp (e : X →L[ℝ] X)) :
    IsKerIsomorphism (e : X →L[ℝ] X) P₁ P₂ := by
  have hmap : ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), e v ∈ LinearMap.ker (P₂ : X →ₗ[ℝ] X) := by
    intro v
    rw [LinearMap.mem_ker]
    change P₂ (e v) = 0
    have h1 := DFunLike.congr_fun hcomm (v : X)
    change e (P₁ v) = P₂ (e v) at h1
    have hv : P₁ v = 0 := v.property
    rw [← h1, hv, map_zero]
  have hinv : ∀ w : LinearMap.ker (P₂ : X →ₗ[ℝ] X),
      e.symm w ∈ LinearMap.ker (P₁ : X →ₗ[ℝ] X) := by
    intro w
    rw [LinearMap.mem_ker]
    change P₁ (e.symm w) = 0
    have h1 := DFunLike.congr_fun hcomm (e.symm w)
    change e (P₁ (e.symm w)) = P₂ (e (e.symm w)) at h1
    rw [e.apply_symm_apply] at h1
    have hw : P₂ w = 0 := w.property
    rw [hw] at h1
    exact e.injective (by simpa using h1)
  let fwd : LinearMap.ker (P₁ : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X) :=
    ((e : X →L[ℝ] X).comp (LinearMap.ker (P₁ : X →ₗ[ℝ] X)).subtypeL).codRestrict
      (LinearMap.ker (P₂ : X →ₗ[ℝ] X)) hmap
  let bwd : LinearMap.ker (P₂ : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P₁ : X →ₗ[ℝ] X) :=
    ((e.symm : X →L[ℝ] X).comp (LinearMap.ker (P₂ : X →ₗ[ℝ] X)).subtypeL).codRestrict
      (LinearMap.ker (P₁ : X →ₗ[ℝ] X)) hinv
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (ContinuousLinearMap.ext fun w ↦ Subtype.ext (e.apply_symm_apply (w : X)))
    (ContinuousLinearMap.ext fun v ↦ Subtype.ext (e.symm_apply_apply (v : X))), fun v ↦ rfl⟩

/-- The backward evolution operator `Φ_A(m, k) (Id - P_k)` for `m ≤ k`, obtained by inverting the
kernel restriction `Φ_A(k, m)|_{ker P_m} : ker P_m ≃L[ℝ] ker P_k` on the range `ker P_k` of
`Id - P_k` (and defaulting to `0` when the hypotheses fail). -/
noncomputable def discreteEvolBack (A P : ℕ → X →L[ℝ] X) (m k : ℕ) : X →L[ℝ] X := by
  classical
  exact
    if h : m ≤ k ∧ IsIdempotentElem (P k) ∧ IsKerIsomorphism (discreteEvol A k m) (P m) (P k) then
      let e := Classical.choose h.2.2
      let q : X →L[ℝ] LinearMap.ker (P k : X →ₗ[ℝ] X) :=
        (ContinuousLinearMap.id ℝ X - P k).codRestrict (LinearMap.ker (P k : X →ₗ[ℝ] X))
          fun x ↦ by
            rw [LinearMap.mem_ker]
            change P k (x - P k x) = 0
            have hidem : P k (P k x) = P k x := DFunLike.congr_fun h.2.1 x
            rw [map_sub, hidem, sub_self]
      ((LinearMap.ker (P m : X →ₗ[ℝ] X)).subtypeL.comp (e.symm : _ →L[ℝ] _)).comp q
    else 0

/-- Unique characterization of `discreteEvolBack A P m k`: for `m ≤ k`, idempotent `P k`, and a
kernel-restriction isomorphism `Φ_A(k, m)|_{ker P_m} : ker P_m ≃L[ℝ] ker P_k`, the backward
operator lands in `ker P_m`. -/
lemma discreteEvolBack_apply_mem_ker {A P : ℕ → X →L[ℝ] X} {m k : ℕ}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k)) (x : X) :
    discreteEvolBack A P m k x ∈ LinearMap.ker (P m : X →ₗ[ℝ] X) := by
  classical
  have h : m ≤ k ∧ IsIdempotentElem (P k) ∧ IsKerIsomorphism (discreteEvol A k m) (P m) (P k) :=
    ⟨hmk, hPk, hiso⟩
  rw [discreteEvolBack, dite_eq_left_of_eq_true (eq_true h)]
  exact Submodule.coe_mem _

/-- Left inverse relation: `Φ_A(k, m) ∘ discreteEvolBack A P m k = Id - P_k`. -/
theorem discreteEvol_comp_discreteEvolBack {A P : ℕ → X →L[ℝ] X} {m k : ℕ}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k)) :
    (discreteEvol A k m).comp (discreteEvolBack A P m k) = ContinuousLinearMap.id ℝ X - P k := by
  classical
  have h : m ≤ k ∧ IsIdempotentElem (P k) ∧ IsKerIsomorphism (discreteEvol A k m) (P m) (P k) :=
    ⟨hmk, hPk, hiso⟩
  ext x
  rw [ContinuousLinearMap.comp_apply, discreteEvolBack, dite_eq_left_of_eq_true (eq_true h)]
  set e := Classical.choose h.2.2
  have he : ∀ v : LinearMap.ker (P m : X →ₗ[ℝ] X), (e v : X) = discreteEvol A k m v :=
    Classical.choose_spec h.2.2
  let w : LinearMap.ker (P k : X →ₗ[ℝ] X) :=
    ⟨(ContinuousLinearMap.id ℝ X - P k) x, sub_proj_mem_ker hPk x⟩
  change discreteEvol A k m (e.symm w : X) = (ContinuousLinearMap.id ℝ X - P k) x
  rw [← he (e.symm w), e.apply_symm_apply]

/-- Uniqueness of `discreteEvolBack A P m k`: any continuous linear map landing in `ker P_m` whose
postcomposition with `Φ_A(k, m)` equals `Id - P_k` must equal `discreteEvolBack A P m k`. -/
theorem eq_discreteEvolBack_of_comp {A P : ℕ → X →L[ℝ] X} {m k : ℕ} {B : X →L[ℝ] X}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k))
    (hker : ∀ x : X, B x ∈ LinearMap.ker (P m : X →ₗ[ℝ] X))
    (hcomp : (discreteEvol A k m).comp B = ContinuousLinearMap.id ℝ X - P k) :
    B = discreteEvolBack A P m k := by
  rcases hiso with ⟨e, he⟩
  have hcomp_back := discreteEvol_comp_discreteEvolBack hmk hPk ⟨e, he⟩
  ext x
  have hBker : B x ∈ LinearMap.ker (P m : X →ₗ[ℝ] X) := hker x
  have hBackker : discreteEvolBack A P m k x ∈ LinearMap.ker (P m : X →ₗ[ℝ] X) :=
    discreteEvolBack_apply_mem_ker hmk hPk ⟨e, he⟩ x
  have heq : (e ⟨B x, hBker⟩ : X) = (e ⟨discreteEvolBack A P m k x, hBackker⟩ : X) := by
    rw [he, he]
    have h1 := DFunLike.congr_fun hcomp x
    have h2 := DFunLike.congr_fun hcomp_back x
    exact h1.trans h2.symm
  have hsub : (⟨B x, hBker⟩ : LinearMap.ker (P m : X →ₗ[ℝ] X)) =
      ⟨discreteEvolBack A P m k x, hBackker⟩ :=
    e.injective (Subtype.ext heq)
  exact congrArg Subtype.val hsub

lemma proj_comp_discreteEvolBack {A P : ℕ → X →L[ℝ] X} {m k : ℕ}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k)) :
    (P m).comp (discreteEvolBack A P m k) = 0 := by
  ext x
  exact discreteEvolBack_apply_mem_ker hmk hPk hiso x

lemma discreteEvolBack_comp_proj {A P : ℕ → X →L[ℝ] X} {m k : ℕ}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k)) :
    (discreteEvolBack A P m k).comp (P k) = 0 := by
  rcases hiso with ⟨e, he⟩
  have hcomp_back := discreteEvol_comp_discreteEvolBack hmk hPk ⟨e, he⟩
  ext x
  have hker : discreteEvolBack A P m k (P k x) ∈ LinearMap.ker (P m : X →ₗ[ℝ] X) :=
    discreteEvolBack_apply_mem_ker hmk hPk ⟨e, he⟩ (P k x)
  have hzero : (e ⟨discreteEvolBack A P m k (P k x), hker⟩ : X) = (e 0 : X) := by
    rw [map_zero, Submodule.coe_zero, he]
    have h1 := DFunLike.congr_fun hcomp_back (P k x)
    change discreteEvol A k m (discreteEvolBack A P m k (P k x)) = P k x - P k (P k x) at h1
    rw [h1, isIdempotentElem_clm_apply hPk x, sub_self]
  have hsub : (⟨discreteEvolBack A P m k (P k x), hker⟩ : LinearMap.ker (P m : X →ₗ[ℝ] X)) = 0 :=
    e.injective (Subtype.ext hzero)
  exact congrArg Subtype.val hsub

lemma discreteEvolBack_comp_id_sub_proj {A P : ℕ → X →L[ℝ] X} {m k : ℕ}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k)) :
    (discreteEvolBack A P m k).comp (ContinuousLinearMap.id ℝ X - P k) =
      discreteEvolBack A P m k := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    discreteEvolBack_comp_proj hmk hPk hiso, sub_zero]

@[simp, grind =]
lemma discreteEvolBack_self {A P : ℕ → X →L[ℝ] X} {k : ℕ} (hPk : IsIdempotentElem (P k)) :
    discreteEvolBack A P k k = ContinuousLinearMap.id ℝ X - P k := by
  symm
  refine eq_discreteEvolBack_of_comp le_rfl hPk (by simpa using isKerIsomorphism_id (P k)) ?_ ?_
  · exact sub_proj_mem_ker hPk
  · simp

/-- Backward cocycle law: for `m ≤ n ≤ k`, idempotent `P n, P k`, and kernel isomorphisms on
`(n, m)` and `(k, n)`, `discreteEvolBack A P m n ∘ discreteEvolBack A P n k =
discreteEvolBack A P m k`. -/
theorem discreteEvolBack_comp {A P : ℕ → X →L[ℝ] X} {m n k : ℕ}
    (hmn : m ≤ n) (hnk : n ≤ k)
    (hPn : IsIdempotentElem (P n)) (hPk : IsIdempotentElem (P k))
    (hiso₁ : IsKerIsomorphism (discreteEvol A n m) (P m) (P n))
    (hiso₂ : IsKerIsomorphism (discreteEvol A k n) (P n) (P k)) :
    (discreteEvolBack A P m n).comp (discreteEvolBack A P n k) = discreteEvolBack A P m k := by
  have hiso : IsKerIsomorphism (discreteEvol A k m) (P m) (P k) := by
    rw [← discreteEvol_comp A hnk hmn]
    exact hiso₂.comp hiso₁
  refine eq_discreteEvolBack_of_comp (le_trans hmn hnk) hPk hiso ?_ ?_
  · intro x
    exact discreteEvolBack_apply_mem_ker hmn hPn hiso₁ _
  · rw [← discreteEvol_comp A hnk hmn, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (discreteEvol A n m),
      discreteEvol_comp_discreteEvolBack hmn hPn hiso₁,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      proj_comp_discreteEvolBack hnk hPk hiso₂, sub_zero,
      discreteEvol_comp_discreteEvolBack hnk hPk hiso₂]

/-- Helper recursion defining the forward invertible evolution `E_{k+d-1} ∘ ⋯ ∘ E_k` on `X ≃L[ℝ] X`
by induction on the step count `d`. -/
def discreteEvolEquivAux (E : ℕ → X ≃L[ℝ] X) (k : ℕ) : ℕ → X ≃L[ℝ] X
  | 0 => ContinuousLinearEquiv.refl ℝ X
  | d + 1 => (discreteEvolEquivAux E k d).trans (E (k + d))

/-- The two-sided evolution automorphism `Φ_E(m, k) : X ≃L[ℝ] X` associated to a sequence of
invertible operators `E : ℕ → X ≃L[ℝ] X`. -/
def discreteEvolEquiv (E : ℕ → X ≃L[ℝ] X) (m k : ℕ) : X ≃L[ℝ] X :=
  if k ≤ m then discreteEvolEquivAux E k (m - k)
  else (discreteEvolEquivAux E m (k - m)).symm

lemma discreteEvolEquiv_def (E : ℕ → X ≃L[ℝ] X) (m k : ℕ) :
    discreteEvolEquiv E m k =
      if k ≤ m then discreteEvolEquivAux E k (m - k)
      else (discreteEvolEquivAux E m (k - m)).symm := rfl

private lemma discreteEvolEquivAux_toCLM (E : ℕ → X ≃L[ℝ] X) (k d : ℕ) :
    ((discreteEvolEquivAux E k d : X ≃L[ℝ] X) : X →L[ℝ] X) =
      discreteEvolAux (fun n ↦ (E n : X →L[ℝ] X)) k d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    ext x
    change (E (k + d)) ((discreteEvolEquivAux E k d) x) =
      (E (k + d)) (discreteEvolAux (fun n ↦ (E n : X →L[ℝ] X)) k d x)
    rw [← ih]
    rfl

lemma discreteEvolEquiv_toCLM_of_le (E : ℕ → X ≃L[ℝ] X) {m k : ℕ} (hkm : k ≤ m) :
    ((discreteEvolEquiv E m k : X ≃L[ℝ] X) : X →L[ℝ] X) =
      discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) m k := by
  rw [discreteEvolEquiv, ite_eq_left_of_eq_true _ _ (eq_true hkm),
    discreteEvolEquivAux_toCLM, discreteEvol]

@[simp, grind =]
lemma discreteEvolEquiv_self (E : ℕ → X ≃L[ℝ] X) (k : ℕ) :
    discreteEvolEquiv E k k = ContinuousLinearEquiv.refl ℝ X := by
  simp [discreteEvolEquiv, discreteEvolEquivAux]

lemma discreteEvolEquiv_symm (E : ℕ → X ≃L[ℝ] X) (m k : ℕ) :
    (discreteEvolEquiv E m k).symm = discreteEvolEquiv E k m := by
  by_cases hkm : k ≤ m
  · rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · rw [discreteEvolEquiv, ite_eq_left_of_eq_true _ _ (eq_true hkm),
        discreteEvolEquiv, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hlt))]
  · have hmk : m ≤ k := le_of_lt (not_le.mp hkm)
    rw [discreteEvolEquiv, ite_eq_right_of_eq_false _ _ (eq_false hkm),
      ContinuousLinearEquiv.symm_symm,
      discreteEvolEquiv, ite_eq_left_of_eq_true _ _ (eq_true hmk)]

/-- When `A_n = (E_n : X →L[ℝ] X)` is a sequence of invertible operators intertwining `P`, the
backward evolution operator `discreteEvolBack A P m k` equals `Φ_E(k, m)⁻¹ ∘ (Id - P_k)`. -/
theorem discreteEvolBack_eq_inv_comp_sub (E : ℕ → X ≃L[ℝ] X) (P : ℕ → X →L[ℝ] X) {m k : ℕ}
    (hmk : m ≤ k) (hPk : IsIdempotentElem (P k))
    (hcomm : (discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) k m).comp (P m) =
      (P k).comp (discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) k m)) :
    discreteEvolBack (fun n ↦ (E n : X →L[ℝ] X)) P m k =
      ((discreteEvolEquiv E k m).symm : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P k) := by
  have htoCLM : ((discreteEvolEquiv E k m : X ≃L[ℝ] X) : X →L[ℝ] X) =
      discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) k m :=
    discreteEvolEquiv_toCLM_of_le E hmk
  have hiso : IsKerIsomorphism (discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) k m) (P m) (P k) := by
    rw [← htoCLM]
    exact isKerIsomorphism_of_isInvertible (discreteEvolEquiv E k m) (by simpa [htoCLM] using hcomm)
  symm
  refine eq_discreteEvolBack_of_comp hmk hPk hiso ?_ ?_
  · intro x
    rw [LinearMap.mem_ker]
    change P m ((discreteEvolEquiv E k m).symm ((ContinuousLinearMap.id ℝ X - P k) x)) = 0
    have h1 := DFunLike.congr_fun hcomm
      ((discreteEvolEquiv E k m).symm ((ContinuousLinearMap.id ℝ X - P k) x))
    change discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) k m
      (P m ((discreteEvolEquiv E k m).symm ((ContinuousLinearMap.id ℝ X - P k) x))) =
      P k (discreteEvol (fun n ↦ (E n : X →L[ℝ] X)) k m
        ((discreteEvolEquiv E k m).symm ((ContinuousLinearMap.id ℝ X - P k) x))) at h1
    rw [← htoCLM] at h1
    change (discreteEvolEquiv E k m)
      (P m ((discreteEvolEquiv E k m).symm ((ContinuousLinearMap.id ℝ X - P k) x))) =
      P k ((discreteEvolEquiv E k m)
        ((discreteEvolEquiv E k m).symm ((ContinuousLinearMap.id ℝ X - P k) x))) at h1
    rw [(discreteEvolEquiv E k m).apply_symm_apply] at h1
    have hsub : P k ((ContinuousLinearMap.id ℝ X - P k) x) = 0 := sub_proj_mem_ker hPk x
    rw [hsub] at h1
    exact (discreteEvolEquiv E k m).injective (by simpa using h1)
  · ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← htoCLM]
    exact (discreteEvolEquiv E k m).apply_symm_apply _

end DiscreteEvolution

/-! ### Nonuniform `μ`-ordinary dichotomies and `μ`-dichotomies -/

section DiscreteDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Explicit-constant nonuniform `μ`-ordinary dichotomy for the discrete system `x_{n+1} = A_n x_n`
relative to projections `P`, with exponent `c ≥ 0`, scale `M > 0`, and constant `K ≥ 1`. -/
def HasDiscreteMuOrdinaryDichotomyWith (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (c M K : ℝ) : Prop :=
  0 ≤ c ∧ 0 < M ∧ 1 ≤ K ∧
  (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
  (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
  (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
  (∀ m k : ℕ, 1 ≤ k → k ≤ m → μ m / μ k ≤ M →
    ‖(discreteEvol A m k).comp (P k)‖ ≤ K * (μ k) ^ c) ∧
  (∀ m k : ℕ, 1 ≤ m → m ≤ k → μ k / μ m ≤ M →
    ‖discreteEvolBack A P m k‖ ≤ K * (μ k) ^ c)

lemma hasDiscreteMuOrdinaryDichotomyWith_def (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (c M K : ℝ) :
    HasDiscreteMuOrdinaryDichotomyWith A P μ c M K ↔
      0 ≤ c ∧ 0 < M ∧ 1 ≤ K ∧
      (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
      (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
      (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
      (∀ m k : ℕ, 1 ≤ k → k ≤ m → μ m / μ k ≤ M →
        ‖(discreteEvol A m k).comp (P k)‖ ≤ K * (μ k) ^ c) ∧
      (∀ m k : ℕ, 1 ≤ m → m ≤ k → μ k / μ m ≤ M →
        ‖discreteEvolBack A P m k‖ ≤ K * (μ k) ^ c) := Iff.rfl

@[simp, grind =]
lemma hasDiscreteMuOrdinaryDichotomyWith_iff {A P : ℕ → X →L[ℝ] X} {μ : ℕ → ℝ} {c M K : ℝ} :
    HasDiscreteMuOrdinaryDichotomyWith A P μ c M K ↔
      0 ≤ c ∧ 0 < M ∧ 1 ≤ K ∧
      (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
      (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
      (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
      (∀ m k : ℕ, 1 ≤ k → k ≤ m → μ m / μ k ≤ M →
        ‖(discreteEvol A m k).comp (P k)‖ ≤ K * (μ k) ^ c) ∧
      (∀ m k : ℕ, 1 ≤ m → m ≤ k → μ k / μ m ≤ M →
        ‖discreteEvolBack A P m k‖ ≤ K * (μ k) ^ c) := Iff.rfl

/-- Nonuniform `μ`-ordinary dichotomy for `x_{n+1} = A_n x_n` relative to projections `P`, with
exponent `c` and scale `M`. -/
def HasDiscreteMuOrdinaryDichotomy (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (c M : ℝ) : Prop :=
  ∃ K : ℝ, HasDiscreteMuOrdinaryDichotomyWith A P μ c M K

lemma hasDiscreteMuOrdinaryDichotomy_def (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (c M : ℝ) :
    HasDiscreteMuOrdinaryDichotomy A P μ c M ↔
      ∃ K : ℝ, HasDiscreteMuOrdinaryDichotomyWith A P μ c M K := Iff.rfl

@[simp, grind =]
lemma hasDiscreteMuOrdinaryDichotomy_iff {A P : ℕ → X →L[ℝ] X} {μ : ℕ → ℝ} {c M : ℝ} :
    HasDiscreteMuOrdinaryDichotomy A P μ c M ↔
      ∃ K : ℝ, HasDiscreteMuOrdinaryDichotomyWith A P μ c M K := Iff.rfl

/-- Explicit-constant nonuniform `μ`-dichotomy for `x_{n+1} = A_n x_n` relative to projections `P`,
with exponents `(ν, ε)` (`ν > 0`, `ε ≥ 0`) and constant `N ≥ 1`. -/
def HasDiscreteMuDichotomyWith (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (ν ε N : ℝ) : Prop :=
  0 < ν ∧ 0 ≤ ε ∧ 1 ≤ N ∧
  (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
  (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
  (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
  (∀ m k : ℕ, 1 ≤ k → k ≤ m →
    ‖(discreteEvol A m k).comp (P k)‖ ≤ N * (μ m / μ k) ^ (-ν) * (μ k) ^ ε) ∧
  (∀ m k : ℕ, 1 ≤ m → m ≤ k →
    ‖discreteEvolBack A P m k‖ ≤ N * (μ k / μ m) ^ (-ν) * (μ k) ^ ε)

lemma hasDiscreteMuDichotomyWith_def (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (ν ε N : ℝ) :
    HasDiscreteMuDichotomyWith A P μ ν ε N ↔
      0 < ν ∧ 0 ≤ ε ∧ 1 ≤ N ∧
      (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
      (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
      (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
      (∀ m k : ℕ, 1 ≤ k → k ≤ m →
        ‖(discreteEvol A m k).comp (P k)‖ ≤ N * (μ m / μ k) ^ (-ν) * (μ k) ^ ε) ∧
      (∀ m k : ℕ, 1 ≤ m → m ≤ k →
        ‖discreteEvolBack A P m k‖ ≤ N * (μ k / μ m) ^ (-ν) * (μ k) ^ ε) := Iff.rfl

@[simp, grind =]
lemma hasDiscreteMuDichotomyWith_iff {A P : ℕ → X →L[ℝ] X} {μ : ℕ → ℝ} {ν ε N : ℝ} :
    HasDiscreteMuDichotomyWith A P μ ν ε N ↔
      0 < ν ∧ 0 ≤ ε ∧ 1 ≤ N ∧
      (∀ k : ℕ, 1 ≤ k → IsIdempotentElem (P k)) ∧
      (∀ k : ℕ, 1 ≤ k → (A k).comp (P k) = (P (k + 1)).comp (A k)) ∧
      (∀ k : ℕ, 1 ≤ k → IsKerIsomorphism (A k) (P k) (P (k + 1))) ∧
      (∀ m k : ℕ, 1 ≤ k → k ≤ m →
        ‖(discreteEvol A m k).comp (P k)‖ ≤ N * (μ m / μ k) ^ (-ν) * (μ k) ^ ε) ∧
      (∀ m k : ℕ, 1 ≤ m → m ≤ k →
        ‖discreteEvolBack A P m k‖ ≤ N * (μ k / μ m) ^ (-ν) * (μ k) ^ ε) := Iff.rfl

/-- Nonuniform `μ`-dichotomy for `x_{n+1} = A_n x_n` relative to a fixed projection family `P`,
with exponents `(ν, ε)`. -/
def HasDiscreteMuDichotomyRel (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (ν ε : ℝ) : Prop :=
  ∃ N : ℝ, HasDiscreteMuDichotomyWith A P μ ν ε N

lemma hasDiscreteMuDichotomyRel_def (A P : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (ν ε : ℝ) :
    HasDiscreteMuDichotomyRel A P μ ν ε ↔
      ∃ N : ℝ, HasDiscreteMuDichotomyWith A P μ ν ε N := Iff.rfl

@[simp, grind =]
lemma hasDiscreteMuDichotomyRel_iff {A P : ℕ → X →L[ℝ] X} {μ : ℕ → ℝ} {ν ε : ℝ} :
    HasDiscreteMuDichotomyRel A P μ ν ε ↔
      ∃ N : ℝ, HasDiscreteMuDichotomyWith A P μ ν ε N := Iff.rfl

/-- Nonuniform `μ`-dichotomy for `x_{n+1} = A_n x_n` with exponents `(ν, ε)`, quantifying over the
projection sequence `P`. -/
def HasDiscreteMuDichotomy (A : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (ν ε : ℝ) : Prop :=
  ∃ P : ℕ → X →L[ℝ] X, HasDiscreteMuDichotomyRel A P μ ν ε

lemma hasDiscreteMuDichotomy_def (A : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (ν ε : ℝ) :
    HasDiscreteMuDichotomy A μ ν ε ↔
      ∃ P : ℕ → X →L[ℝ] X, HasDiscreteMuDichotomyRel A P μ ν ε := Iff.rfl

@[simp, grind =]
lemma hasDiscreteMuDichotomy_iff {A : ℕ → X →L[ℝ] X} {μ : ℕ → ℝ} {ν ε : ℝ} :
    HasDiscreteMuDichotomy A μ ν ε ↔
      ∃ P : ℕ → X →L[ℝ] X, HasDiscreteMuDichotomyRel A P μ ν ε := Iff.rfl

/-- Any nonuniform `μ`-dichotomy with parameters `(ν, ε, N)` for a discrete growth rate `μ` implies
a nonuniform `μ`-ordinary dichotomy with exponent `ε`, constant `N`, at every scale `M > 0`. -/
theorem HasDiscreteMuDichotomyWith.hasDiscreteMuOrdinaryDichotomyWith
    {A P : ℕ → X →L[ℝ] X} {μ : ℕ → ℝ} {ν ε N M : ℝ}
    (h : HasDiscreteMuDichotomyWith A P μ ν ε N) (hμ : IsDiscreteGrowthRate μ) (hM : 0 < M) :
    HasDiscreteMuOrdinaryDichotomyWith A P μ ε M N := by
  rcases h with ⟨hν, hε, hN, hidem, hcomm, hiso, hfwd, hbwd⟩
  refine ⟨hε, hM, hN, hidem, hcomm, hiso, ?_, ?_⟩
  · intro m k hk hkm _hscale
    have hratio : 1 ≤ μ m / μ k := (one_le_div (hμ.pos k)).mpr (hμ.le_of_le hkm)
    have hpow : (μ m / μ k) ^ (-ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hratio (by linarith)
    have h1 := hfwd m k hk hkm
    have hnonneg : 0 ≤ N * (μ k) ^ ε :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt (hμ.pos k)) ε)
    calc
      ‖(discreteEvol A m k).comp (P k)‖ ≤ N * (μ m / μ k) ^ (-ν) * (μ k) ^ ε := h1
      _ = (μ m / μ k) ^ (-ν) * (N * (μ k) ^ ε) := by ring
      _ ≤ 1 * (N * (μ k) ^ ε) := mul_le_mul_of_nonneg_right hpow hnonneg
      _ = N * (μ k) ^ ε := one_mul _
  · intro m k hm hmk _hscale
    have hratio : 1 ≤ μ k / μ m := (one_le_div (hμ.pos m)).mpr (hμ.le_of_le hmk)
    have hpow : (μ k / μ m) ^ (-ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hratio (by linarith)
    have h1 := hbwd m k hm hmk
    have hnonneg : 0 ≤ N * (μ k) ^ ε :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt (hμ.pos k)) ε)
    calc
      ‖discreteEvolBack A P m k‖ ≤ N * (μ k / μ m) ^ (-ν) * (μ k) ^ ε := h1
      _ = (μ k / μ m) ^ (-ν) * (N * (μ k) ^ ε) := by ring
      _ ≤ 1 * (N * (μ k) ^ ε) := mul_le_mul_of_nonneg_right hpow hnonneg
      _ = N * (μ k) ^ ε := one_mul _

end DiscreteDichotomy

/-! ### Time-rescaled discrete system and technical scaling lemma -/

section DiscreteRescaling

/-- The rescaled time index `⌊μ̃⁻¹(η n)⌋ + 1` mapping a discrete step `n` under rate `η` into the
time scale of rate `μ`. -/
noncomputable def rescaledIndex (μ η : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.floor (discreteGrowthInterpInv μ (η n)) + 1

lemma rescaledIndex_def (μ η : ℕ → ℝ) (n : ℕ) :
    rescaledIndex μ η n = Nat.floor (discreteGrowthInterpInv μ (η n)) + 1 := rfl

lemma one_le_rescaledIndex (μ η : ℕ → ℝ) (n : ℕ) : 1 ≤ rescaledIndex μ η n :=
  Nat.succ_le_succ (Nat.zero_le _)

lemma rescaledIndex_zero {μ η : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    (hη : IsDiscreteGrowthRate η) :
    rescaledIndex μ η 0 = 1 := by
  simp only [rescaledIndex, hη.apply_zero, ← hμ.apply_zero,
    discreteGrowthInterpInv_apply hμ 0, Nat.cast_zero, Nat.floor_zero, zero_add]

/-- For discrete growth rates `μ` and `η`, `rescaledIndex μ η` is monotone. -/
lemma monotone_rescaledIndex {μ η : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    (hη : IsDiscreteGrowthRate η) :
    Monotone (rescaledIndex μ η) := by
  intro m n hmn
  unfold rescaledIndex
  refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
  exact (strictMonoOn_discreteGrowthInterpInv hμ).monotoneOn
    (hη.one_le m) (hη.one_le n) (hη.le_of_le hmn)

/-- For discrete growth rates `μ` and `η`, `rescaledIndex μ η n → ∞` as `n → ∞`. -/
theorem tendsto_rescaledIndex_atTop {μ η : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    (hη : IsDiscreteGrowthRate η) :
    Tendsto (rescaledIndex μ η) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hη.tendsto_atTop) (μ b)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : μ b ≤ η n := hN n hn
  have h2 : (b : ℝ) ≤ discreteGrowthInterpInv μ (η n) := by
    rw [← discreteGrowthInterpInv_apply hμ b]
    exact (strictMonoOn_discreteGrowthInterpInv hμ).monotoneOn (hμ.one_le b) (hη.one_le n) h1
  have h3 : b ≤ Nat.floor (discreteGrowthInterpInv μ (η n)) := Nat.le_floor h2
  exact le_trans h3 (Nat.le_succ _)

/-- Every positive integer `k ≥ 1` lies in a unique half-open rescaled interval
`[rescaledIndex μ η j, rescaledIndex μ η (j + 1))` for some `j : ℕ`. -/
theorem exists_rescaledIndex_interval {μ η : ℕ → ℝ} (hμ : IsDiscreteGrowthRate μ)
    (hη : IsDiscreteGrowthRate η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j : ℕ, rescaledIndex μ η j ≤ k ∧ k < rescaledIndex μ η (j + 1) := by
  classical
  have hex : ∃ n : ℕ, k < rescaledIndex μ η n := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_rescaledIndex_atTop hμ hη)) (k + 1)
    exact ⟨N, Nat.lt_of_succ_le (hN N le_rfl)⟩
  set m := Nat.find hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    have hlt : k < rescaledIndex μ η 0 := hm0 ▸ Nat.find_spec hex
    rw [rescaledIndex_zero hμ hη] at hlt
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ k < rescaledIndex μ η (m - 1) := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    exact not_lt.mp hnot
  · have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    rw [hsucc]
    exact Nat.find_spec hex

/-- Part (i) of the technical scaling lemma: for discrete growth rates `μ, η` with `μ` having
successive ratios bounded by `θ`, one has `η r ≤ μ (rescaledIndex μ η r) ≤ θ * η r`. -/
theorem le_mu_rescaledIndex_and_le_mul {μ η : ℕ → ℝ} {θ : ℝ}
    (hμ : IsDiscreteGrowthRate μ) (hη : IsDiscreteGrowthRate η)
    (hθμ : HasBoundedDiscreteRatio μ θ) (r : ℕ) :
    η r ≤ μ (rescaledIndex μ η r) ∧ μ (rescaledIndex μ η r) ≤ θ * η r := by
  have hspec := floor_discreteGrowthInterpInv_spec hμ (hη.one_le r)
  set n := Nat.floor (discreteGrowthInterpInv μ (η r))
  have hθ_nonneg : 0 ≤ θ := le_trans zero_le_one (hθμ.one_le_of_isDiscreteGrowthRate hμ)
  refine ⟨le_of_lt hspec.2, ?_⟩
  calc
    μ (n + 1) ≤ θ * μ n := hθμ.mul_le hμ n
    _ ≤ θ * η r := mul_le_mul_of_nonneg_left hspec.1 hθ_nonneg

/-- Part (ii) of the technical scaling lemma: for discrete growth rates `μ, η` both having
successive ratios bounded by `θ`,
`μ (rescaledIndex μ η (r + 1)) / μ (rescaledIndex μ η r) ≤ θ ^ 2`. -/
theorem mu_rescaledIndex_succ_div_le {μ η : ℕ → ℝ} {θ : ℝ}
    (hμ : IsDiscreteGrowthRate μ) (hη : IsDiscreteGrowthRate η)
    (hθμ : HasBoundedDiscreteRatio μ θ) (hθη : HasBoundedDiscreteRatio η θ) (r : ℕ) :
    μ (rescaledIndex μ η (r + 1)) / μ (rescaledIndex μ η r) ≤ θ ^ 2 := by
  have h1 := le_mu_rescaledIndex_and_le_mul hμ hη hθμ r
  have h2 := le_mu_rescaledIndex_and_le_mul hμ hη hθμ (r + 1)
  have hθ_nonneg : 0 ≤ θ := le_trans zero_le_one (hθμ.one_le_of_isDiscreteGrowthRate hμ)
  have hpos_r : 0 < μ (rescaledIndex μ η r) := hμ.pos _
  rw [div_le_iff₀ hpos_r]
  calc
    μ (rescaledIndex μ η (r + 1)) ≤ θ * η (r + 1) := h2.2
    _ ≤ θ * (θ * η r) := mul_le_mul_of_nonneg_left (hθη.mul_le hη r) hθ_nonneg
    _ = θ ^ 2 * η r := by ring
    _ ≤ θ ^ 2 * μ (rescaledIndex μ η r) := mul_le_mul_of_nonneg_left h1.1 (sq_nonneg θ)

/-- Part (iii) of the technical scaling lemma: if
`rescaledIndex μ η n ≤ m ≤ rescaledIndex μ η (n + 1)`, then both
`μ m / μ (rescaledIndex μ η n) ≤ θ ^ 2` and `μ (rescaledIndex μ η (n + 1)) / μ m ≤ θ ^ 2`. -/
theorem mu_div_rescaledIndex_le_sq {μ η : ℕ → ℝ} {θ : ℝ}
    (hμ : IsDiscreteGrowthRate μ) (hη : IsDiscreteGrowthRate η)
    (hθμ : HasBoundedDiscreteRatio μ θ) (hθη : HasBoundedDiscreteRatio η θ)
    {n m : ℕ} (hlo : rescaledIndex μ η n ≤ m) (hhi : m ≤ rescaledIndex μ η (n + 1)) :
    μ m / μ (rescaledIndex μ η n) ≤ θ ^ 2 ∧
      μ (rescaledIndex μ η (n + 1)) / μ m ≤ θ ^ 2 := by
  have hsq := mu_rescaledIndex_succ_div_le hμ hη hθμ hθη n
  have hμ_lo : μ (rescaledIndex μ η n) ≤ μ m := hμ.le_of_le hlo
  have hμ_hi : μ m ≤ μ (rescaledIndex μ η (n + 1)) := hμ.le_of_le hhi
  constructor
  · exact le_trans (div_le_div_of_nonneg_right hμ_hi (le_of_lt (hμ.pos _))) hsq
  · exact le_trans (div_le_div_of_nonneg_left (le_of_lt (hμ.pos _)) (hμ.pos _) hμ_lo) hsq

section RescaledSystem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The time-rescaled discrete system operator `Q^{μ,η}_n = Φ_A(rescaledIndex μ η n,
rescaledIndex μ η (n - 1))`. -/
noncomputable def discreteRescaledOp (A : ℕ → X →L[ℝ] X) (μ η : ℕ → ℝ) (n : ℕ) : X →L[ℝ] X :=
  discreteEvol A (rescaledIndex μ η n) (rescaledIndex μ η (n - 1))

lemma discreteRescaledOp_def (A : ℕ → X →L[ℝ] X) (μ η : ℕ → ℝ) (n : ℕ) :
    discreteRescaledOp A μ η n =
      discreteEvol A (rescaledIndex μ η n) (rescaledIndex μ η (n - 1)) := rfl

/-- The time-rescaled projection family `P^η_k = P_{rescaledIndex μ η (k - 1)}`. -/
noncomputable def discreteRescaledProj (P : ℕ → X →L[ℝ] X) (μ η : ℕ → ℝ) (k : ℕ) : X →L[ℝ] X :=
  P (rescaledIndex μ η (k - 1))

lemma discreteRescaledProj_def (P : ℕ → X →L[ℝ] X) (μ η : ℕ → ℝ) (k : ℕ) :
    discreteRescaledProj P μ η k = P (rescaledIndex μ η (k - 1)) := rfl

/-- Evolution family identity for the time-rescaled system: for `n ≤ m`,
`Φ_{Q^{μ,η}}(m, n) = Φ_A(rescaledIndex μ η (m - 1), rescaledIndex μ η (n - 1))`. -/
theorem discreteEvol_discreteRescaledOp (A : ℕ → X →L[ℝ] X) {μ η : ℕ → ℝ}
    (hμ : IsDiscreteGrowthRate μ) (hη : IsDiscreteGrowthRate η)
    {m n : ℕ} (hnm : n ≤ m) :
    discreteEvol (discreteRescaledOp A μ η) m n =
      discreteEvol A (rescaledIndex μ η (m - 1)) (rescaledIndex μ η (n - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    have hmono := monotone_rescaledIndex hμ hη
    have hle1 : rescaledIndex μ η (n + d - 1) ≤ rescaledIndex μ η (n + d) :=
      hmono (Nat.sub_le _ _)
    have hle2 : rescaledIndex μ η (n - 1) ≤ rescaledIndex μ η (n + d - 1) :=
      hmono (Nat.sub_le_sub_right hnd 1)
    rw [← Nat.add_assoc, discreteEvol_succ_left _ hnd, ih hnd, discreteRescaledOp_def,
      discreteEvol_comp A hle1 hle2]
    congr 1

/-- Backward evolution identity for the time-rescaled system: for `m ≤ k`, under projection
idempotency and kernel-isomorphism hypotheses on `A, P`,
`discreteEvolBack (discreteRescaledOp A μ η) (discreteRescaledProj P μ η) m k =
discreteEvolBack A P (rescaledIndex μ η (m - 1)) (rescaledIndex μ η (k - 1))`. -/
theorem discreteEvolBack_discreteRescaledOp (A P : ℕ → X →L[ℝ] X) {μ η : ℕ → ℝ}
    (hμ : IsDiscreteGrowthRate μ) (hη : IsDiscreteGrowthRate η)
    (hidem : ∀ j : ℕ, 1 ≤ j → IsIdempotentElem (P j))
    (hiso : ∀ j : ℕ, 1 ≤ j → IsKerIsomorphism (A j) (P j) (P (j + 1)))
    {m k : ℕ} (hmk : m ≤ k) :
    discreteEvolBack (discreteRescaledOp A μ η) (discreteRescaledProj P μ η) m k =
      discreteEvolBack A P (rescaledIndex μ η (m - 1)) (rescaledIndex μ η (k - 1)) := by
  have hmono := monotone_rescaledIndex hμ hη
  have hidx_le : rescaledIndex μ η (m - 1) ≤ rescaledIndex μ η (k - 1) :=
    hmono (Nat.sub_le_sub_right hmk 1)
  have hm_idx : 1 ≤ rescaledIndex μ η (m - 1) := one_le_rescaledIndex μ η _
  have hk_idx : 1 ≤ rescaledIndex μ η (k - 1) := one_le_rescaledIndex μ η _
  have hPk : IsIdempotentElem (P (rescaledIndex μ η (k - 1))) := hidem _ hk_idx
  have hiso_A : IsKerIsomorphism
      (discreteEvol A (rescaledIndex μ η (k - 1)) (rescaledIndex μ η (m - 1)))
      (P (rescaledIndex μ η (m - 1))) (P (rescaledIndex μ η (k - 1))) :=
    (discreteEvol_isKerIsomorphism_iff A P).mp hiso _ _ hm_idx hidx_le
  have hQ : discreteEvol (discreteRescaledOp A μ η) k m =
      discreteEvol A (rescaledIndex μ η (k - 1)) (rescaledIndex μ η (m - 1)) :=
    discreteEvol_discreteRescaledOp A hμ hη hmk
  have hiso_Q : IsKerIsomorphism (discreteEvol (discreteRescaledOp A μ η) k m)
      (discreteRescaledProj P μ η m) (discreteRescaledProj P μ η k) := by
    simpa only [hQ, discreteRescaledProj_def] using hiso_A
  symm
  refine eq_discreteEvolBack_of_comp hmk hPk hiso_Q ?_ ?_
  · intro x
    simpa only [discreteRescaledProj_def] using
      discreteEvolBack_apply_mem_ker hidx_le hPk hiso_A x
  · simpa only [hQ, discreteRescaledProj_def] using
      discreteEvol_comp_discreteEvolBack hidx_le hPk hiso_A

end RescaledSystem

end DiscreteRescaling

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma discreteEvol_const_smul_id (c : ℝ) (m k : ℕ) (hkm : k ≤ m) :
    discreteEvol (fun _ : ℕ ↦ c • ContinuousLinearMap.id ℝ ℝ) m k =
      (c ^ (m - k)) • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    rw [← Nat.add_assoc, discreteEvol_succ_left _ hkd, ih hkd]
    have hsub1 : k + d - k = d := Nat.add_sub_cancel_left k d
    have hsub2 : k + d + 1 - k = d + 1 := by omega
    rw [hsub1, hsub2]
    ext
    simp [pow_succ', mul_comm]

/-- Concrete positive witness on the nontrivial normed space `ℝ`: the contraction family
`A_n = (1/2) • id` with `P_n = id` admits a uniform exponential dichotomy (`μ = discreteExpRate`,
`ν = log 2`, `ε = 0`, `N = 1`). -/
theorem exists_hasDiscreteMuDichotomyWith_real :
    HasDiscreteMuDichotomyWith
      (fun _ : ℕ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ)
      discreteExpRate (Real.log 2) 0 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hlog2, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    ext
    simp
  · intro _ _
    ext
    simp
  · intro _ _
    refine ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩
    have hv : (v : ℝ) = 0 := v.property
    change (v : ℝ) = ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (v : ℝ)
    simp [hv]
  · intro m k _hk hkm
    rw [discreteEvol_const_smul_id (1 / 2 : ℝ) m k hkm, ContinuousLinearMap.comp_id,
      norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num) _)]
    simp only [discreteExpRate_apply, Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub,
      ← Real.exp_mul]
    have hpow : (1 / 2 : ℝ) ^ (m - k) = Real.exp (-(Real.log 2 * ((m - k : ℕ) : ℝ))) := by
      have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [hhalf, ← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hpow, Nat.cast_sub hkm]
    apply le_of_eq
    congr 1
    ring
  · intro m k _hm hmk
    have hidem : IsIdempotentElem (ContinuousLinearMap.id ℝ ℝ) := by
      ext
      simp
    have hback : discreteEvolBack
        (fun _ : ℕ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) m k = 0 := by
      symm
      refine eq_discreteEvolBack_of_comp hmk hidem ?_ ?_ ?_
      · refine ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩
        have hv : (v : ℝ) = 0 := v.property
        change (v : ℝ) = discreteEvol
          (fun _ : ℕ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) k m (v : ℝ)
        rw [hv, map_zero]
      · intro x
        simp
      · simp
    rw [hback, norm_zero]
    have hpos : 0 < discreteExpRate k / discreteExpRate m :=
      div_pos (isDiscreteGrowthRate_discreteExpRate.pos k)
        (isDiscreteGrowthRate_discreteExpRate.pos m)
    have h1 : 0 ≤ (discreteExpRate k / discreteExpRate m) ^ (-Real.log 2) :=
      Real.rpow_nonneg (le_of_lt hpos) _
    have h2 : 0 ≤ (discreteExpRate k) ^ (0 : ℝ) :=
      Real.rpow_nonneg (le_of_lt (isDiscreteGrowthRate_discreteExpRate.pos k)) _
    exact mul_nonneg (mul_nonneg zero_le_one h1) h2

/-- Concrete negative witness on the nontrivial normed space `ℝ`: the constant identity family
`A_n = id` does not admit a uniform exponential dichotomy (`μ = discreteExpRate`, `ε = 0`) for any
`ν : ℝ`. -/
theorem not_hasDiscreteMuDichotomy_id_real (ν : ℝ) :
    ¬ HasDiscreteMuDichotomy
      (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) discreteExpRate ν 0 := by
  rintro ⟨P, N, hν, _hε, _hN, hidem, hcomm, _hiso, hfwd, hbwd⟩
  have hPconst : ∀ m : ℕ, 1 ≤ m → P m = P 1 := by
    intro m hm
    have h1 := (discreteEvol_commute_proj_iff
      (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) P).mp hcomm m 1 le_rfl hm
    have hev : discreteEvol (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) m 1 =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [← one_smul ℝ (ContinuousLinearMap.id ℝ ℝ)]
      simpa using discreteEvol_const_smul_id 1 m 1 hm
    rw [hev, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h1
    exact h1.symm
  have hidem1 : IsIdempotentElem (P 1) := hidem 1 le_rfl
  have h1_le : (1 : ℝ) ≤ ‖P 1‖ + ‖ContinuousLinearMap.id ℝ ℝ - P 1‖ := by
    have hsum : ContinuousLinearMap.id ℝ ℝ = P 1 + (ContinuousLinearMap.id ℝ ℝ - P 1) := by
      abel
    calc
      (1 : ℝ) = ‖ContinuousLinearMap.id ℝ ℝ‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖P 1 + (ContinuousLinearMap.id ℝ ℝ - P 1)‖ := by rw [← hsum]
      _ ≤ ‖P 1‖ + ‖ContinuousLinearMap.id ℝ ℝ - P 1‖ := norm_add_le _ _
  have hfwd_bound : ∀ m : ℕ, 1 ≤ m → ‖P 1‖ ≤ N * (Real.exp ((m : ℝ) - 1)) ^ (-ν) := by
    intro m hm
    have hev : discreteEvol (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) m 1 =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [← one_smul ℝ (ContinuousLinearMap.id ℝ ℝ)]
      simpa using discreteEvol_const_smul_id 1 m 1 hm
    have h := hfwd m 1 le_rfl hm
    simpa [hev, discreteExpRate_apply, Real.exp_sub] using h
  have hbwd_bound : ∀ k : ℕ, 1 ≤ k →
      ‖ContinuousLinearMap.id ℝ ℝ - P 1‖ ≤ N * (Real.exp ((k : ℝ) - 1)) ^ (-ν) := by
    intro k hk
    have hev : discreteEvol (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) k 1 =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [← one_smul ℝ (ContinuousLinearMap.id ℝ ℝ)]
      simpa using discreteEvol_const_smul_id 1 k 1 hk
    have hback : discreteEvolBack (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) P 1 k =
        ContinuousLinearMap.id ℝ ℝ - P 1 := by
      symm
      refine eq_discreteEvolBack_of_comp hk (hidem k hk) ?_ ?_ ?_
      · rw [hev, hPconst k hk]
        exact isKerIsomorphism_id (P 1)
      · exact sub_proj_mem_ker hidem1
      · rw [hev, ContinuousLinearMap.id_comp, hPconst k hk]
    have h := hbwd 1 k le_rfl hk
    simpa [hback, discreteExpRate_apply, Real.exp_sub] using h
  have htend : Tendsto (fun m : ℕ ↦ 2 * N * Real.exp (-ν * ((m : ℝ) - 1))) atTop (nhds 0) := by
    have hinner : Tendsto (fun m : ℕ ↦ -ν * ((m : ℝ) - 1)) atTop atBot := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) - 1) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).comp
          tendsto_natCast_atTop_atTop
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν) h1
    have h2 : Tendsto (fun m : ℕ ↦ Real.exp (-ν * ((m : ℝ) - 1))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hinner
    simpa only [mul_zero] using h2.const_mul (2 * N)
  have hle_zero : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have h1 := hfwd_bound m hm
    have h2 := hbwd_bound m hm
    have hexp : (Real.exp ((m : ℝ) - 1)) ^ (-ν) = Real.exp (-ν * ((m : ℝ) - 1)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [hexp] at h1 h2
    linarith
  linarith

/-- Non-vacuity negative witness for `IsDiscreteGrowthRate`: the constant sequence `1` is not a
discrete growth rate. -/
theorem not_isDiscreteGrowthRate_const_one : ¬ IsDiscreteGrowthRate (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro h
  have hlt : (1 : ℝ) < 1 := h.lt_of_lt (Nat.lt_succ_self 0)
  exact lt_irrefl 1 hlt

/-- Non-vacuity negative witness for `HasBoundedDiscreteRatio`: the super-exponential sequence
`n ↦ exp (n^2)` does not have bounded successive ratios for any `θ : ℝ`. -/
theorem not_hasBoundedDiscreteRatio_exp_sq (θ : ℝ) :
    ¬ HasBoundedDiscreteRatio (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 2)) θ := by
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 θ)
  have hbound := h N
  have hratio : Real.exp (((N + 1 : ℕ) : ℝ) ^ 2) / Real.exp ((N : ℝ) ^ 2) =
      Real.exp (2 * (N : ℝ) + 1) := by
    rw [← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [hratio] at hbound
  have h1 : 2 * (N : ℝ) + 1 < Real.exp (2 * (N : ℝ) + 1) := by
    have hexp := Real.add_one_le_exp (2 * (N : ℝ) + 1)
    linarith
  have hθ : θ < (N : ℝ) := lt_of_le_of_lt (le_max_right 0 θ) hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Non-vacuity negative witness for `IsKerIsomorphism` on `ℝ`: the zero operator does not
restrict to a kernel isomorphism for `P = 0`. -/
theorem not_isKerIsomorphism_zero_real :
    ¬ IsKerIsomorphism (0 : ℝ →L[ℝ] ℝ) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ →L[ℝ] ℝ) := by
  rintro ⟨e, he⟩
  have hmem : (1 : ℝ) ∈ LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) := by simp
  have h1 : (e ⟨1, hmem⟩ : ℝ) = 0 := by simpa using he ⟨1, hmem⟩
  have h0 : (⟨1, hmem⟩ : LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)) = 0 :=
    e.injective (Subtype.ext (by simp [h1]))
  have hcontra : (1 : ℝ) = 0 := congrArg Subtype.val h0
  exact one_ne_zero hcontra

end Witnesses

end Dynamics
