module

public import PaperLib.Statistics.TimeSeries.ARMAFilter
public import PaperLib.Statistics.TimeSeries.IntStationary

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Berkes–Hörmann–Schauer $M_p$-Mixing Processes, Lipschitz Permanence, and Causal AR(1)

This module develops Berkes–Hörmann–Schauer $M_p$-mixing for two-sided real-valued discrete-time
stochastic processes $X : \mathbb{Z} \to \Omega \to \mathbb{R}$, together with exponent
monotonicity, centering, pairwise and block-sum independence, Lipschitz permanence, causal AR(1)
strict stationarity and geometric $M_p$-mixing verification, and concrete nontrivial positive and
negative witnesses.

## Main declarations

- `ProbabilityTheory.IsMMixingFamily`, `ProbabilityTheory.IsMMixingWith`,
  `ProbabilityTheory.IsMMixing`: $M_p$-mixing approximating family, fixed-rate predicate, and
  existential $M_p$-mixing predicate on two-sided real-valued processes.
- `ProbabilityTheory.IsMMixingFamily.eLpNorm_toReal_le`,
  `ProbabilityTheory.IsMMixingFamily.integral_rpow_le`: real-valued $L^p$ norm and integral-moment
  bridge inequalities for the approximation error $X_t - \Psi_t^{(m)}$.
- `ProbabilityTheory.IsMMixingFamily.mono_exponent`, `ProbabilityTheory.IsMMixingFamily.sub_const`,
  `ProbabilityTheory.IsMMixingFamily.of_le`, `ProbabilityTheory.IsMMixingFamily.indepFun_pair`,
  `ProbabilityTheory.IsMMixingFamily.iIndepFun_sum_blocks`,
  `ProbabilityTheory.IsMMixingFamily.iIndepFun_sum_blocks_sub_integral`: exponent monotonicity,
  centering stability, rate domination, pairwise separation independence, and mutual independence
  of separated block sums and centered block sums.
- `ProbabilityTheory.IsMMixingFamily.comp_lipschitz`,
  `ProbabilityTheory.IsMMixingWith.comp_lipschitz_one`: Lipschitz permanence of $M_p$-mixing with
  rate scaling $L \varrho_m$ and exact rate preservation for $1$-Lipschitz maps.
- `ProbabilityTheory.isIntStationary_causalLinearProcess_pow`,
  `ProbabilityTheory.isMMixingFamily_causalLinearProcess_pow`,
  `ProbabilityTheory.isBigO_ar1_mMixingRate_rpow`: strict stationarity and geometric $M_p$-mixing
  ($p \ge 2$) of the causal AR(1) process $X_t = \sum_{k=0}^\infty \varphi^k \varepsilon_{t - k}$
  with $|\varphi| < 1$ and super-polynomial rate decay $O(m^{-A})$ for every $A \in \mathbb{R}$.
- `ProbabilityTheory.exists_nontrivial_isMMixing`,
  `ProbabilityTheory.exists_nontrivial_not_isMMixing`: positive i.i.d. Rademacher witness and
  negative time-constant Rademacher witness on `[Nontrivial]` probability spaces.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Definitions and Basic API for $M_p$-Mixing -/

section MMixingDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A family of approximations `Ψ : ℕ → ℤ → Ω → ℝ` witnesses that `X : ℤ → Ω → ℝ` is
$M_p$-mixing under `μ` with deterministic rate `ϱ : ℕ → ℝ` when:
1. $1 \le p$, every $X_t$ and every $\Psi_t^{(m)}$ ($m \ge 1$) lies in $L^p(\mu)$,
2. $\varrho_m \ge 0$ for all $m \ge 1$ and $\varrho_m \to 0$ as $m \to \infty$,
3. $\|X_t - \Psi_t^{(m)}\|_{L^p(\mu)} \le \varrho_m$ for all $m \ge 1$ and $t \in \mathbb{Z}$, and
4. for any finite collection of finite order-connected subsets $I_1, \dots, I_r \subset \mathbb{Z}$
   and integers $m_1, \dots, m_r \ge 1$ with $\max(m_i, m_j) < \mathrm{dist}(I_i, I_j)$ for
   $i \ne j$, the block random vectors $(\Psi_t^{(m_i)})_{t \in I_i}$ are mutually independent
   under `μ`. -/
def IsMMixingFamily (p : ℝ) (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (Ψ : ℕ → ℤ → Ω → ℝ) (ϱ : ℕ → ℝ) : Prop :=
  1 ≤ p ∧
    (∀ t : ℤ, MemLp (X t) (ENNReal.ofReal p) μ) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, MemLp (Ψ m t) (ENNReal.ofReal p) μ) ∧
    ((∀ m : ℕ, 1 ≤ m → 0 ≤ ϱ m) ∧ Tendsto ϱ atTop (𝓝 0)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ,
      eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ϱ m)) ∧
    (∀ (r : ℕ) (I : Fin r → Set ℤ) (m : Fin r → ℕ),
      (∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected) →
      (∀ i : Fin r, 1 ≤ m i) →
      Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j)) →
      iIndepFun (fun i ω (t : I i) ↦ Ψ (m i) t.val ω) μ)

/-- Definitional equality for `ProbabilityTheory.IsMMixingFamily`. -/
lemma isMMixingFamily_def (p : ℝ) (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (Ψ : ℕ → ℤ → Ω → ℝ) (ϱ : ℕ → ℝ) :
    IsMMixingFamily p X μ Ψ ϱ =
      (1 ≤ p ∧
        (∀ t : ℤ, MemLp (X t) (ENNReal.ofReal p) μ) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, MemLp (Ψ m t) (ENNReal.ofReal p) μ) ∧
        ((∀ m : ℕ, 1 ≤ m → 0 ≤ ϱ m) ∧ Tendsto ϱ atTop (𝓝 0)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ,
          eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ϱ m)) ∧
        (∀ (r : ℕ) (I : Fin r → Set ℤ) (m : Fin r → ℕ),
          (∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected) →
          (∀ i : Fin r, 1 ≤ m i) →
          Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j)) →
          iIndepFun (fun i ω (t : I i) ↦ Ψ (m i) t.val ω) μ)) := rfl

@[grind =]
lemma isMMixingFamily_iff {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} :
    IsMMixingFamily p X μ Ψ ϱ ↔
      1 ≤ p ∧
        (∀ t : ℤ, MemLp (X t) (ENNReal.ofReal p) μ) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, MemLp (Ψ m t) (ENNReal.ofReal p) μ) ∧
        ((∀ m : ℕ, 1 ≤ m → 0 ≤ ϱ m) ∧ Tendsto ϱ atTop (𝓝 0)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ,
          eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ϱ m)) ∧
        (∀ (r : ℕ) (I : Fin r → Set ℤ) (m : Fin r → ℕ),
          (∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected) →
          (∀ i : Fin r, 1 ≤ m i) →
          Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j)) →
          iIndepFun (fun i ω (t : I i) ↦ Ψ (m i) t.val ω) μ) := Iff.rfl

/-- `X : ℤ → Ω → ℝ` is $M_p$-mixing with deterministic rate `ϱ : ℕ → ℝ` under `μ` if there exists
an approximating family `Ψ` satisfying `ProbabilityTheory.IsMMixingFamily p X μ Ψ ϱ`. -/
def IsMMixingWith (p : ℝ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ϱ : ℕ → ℝ) : Prop :=
  ∃ Ψ : ℕ → ℤ → Ω → ℝ, IsMMixingFamily p X μ Ψ ϱ

/-- Definitional equality for `ProbabilityTheory.IsMMixingWith`. -/
lemma isMMixingWith_def (p : ℝ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ϱ : ℕ → ℝ) :
    IsMMixingWith p X μ ϱ = ∃ Ψ : ℕ → ℤ → Ω → ℝ, IsMMixingFamily p X μ Ψ ϱ := rfl

@[simp, grind =]
lemma isMMixingWith_iff {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω} {ϱ : ℕ → ℝ} :
    IsMMixingWith p X μ ϱ ↔ ∃ Ψ : ℕ → ℤ → Ω → ℝ, IsMMixingFamily p X μ Ψ ϱ := Iff.rfl

/-- `X : ℤ → Ω → ℝ` is $M_p$-mixing under `μ` if it is $M_p$-mixing with respect to some rate
sequence `ϱ : ℕ → ℝ`. -/
def IsMMixing (p : ℝ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ ϱ : ℕ → ℝ, IsMMixingWith p X μ ϱ

/-- Definitional equality for `ProbabilityTheory.IsMMixing`. -/
lemma isMMixing_def (p : ℝ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsMMixing p X μ = ∃ ϱ : ℕ → ℝ, IsMMixingWith p X μ ϱ := rfl

@[simp, grind =]
lemma isMMixing_iff {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsMMixing p X μ ↔ ∃ ϱ : ℕ → ℝ, IsMMixingWith p X μ ϱ := Iff.rfl

lemma IsMMixingFamily.isMMixingWith {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (h : IsMMixingFamily p X μ Ψ ϱ) :
    IsMMixingWith p X μ ϱ := ⟨Ψ, h⟩

lemma IsMMixingWith.isMMixing {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω} {ϱ : ℕ → ℝ}
    (h : IsMMixingWith p X μ ϱ) : IsMMixing p X μ := ⟨ϱ, h⟩

lemma IsMMixingFamily.isMMixing {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (h : IsMMixingFamily p X μ Ψ ϱ) :
    IsMMixing p X μ := h.isMMixingWith.isMMixing

/-! ### 2. Accessors, Real-$L^p$ Bridges, and Structural Properties -/

section Accessors

variable {p : ℝ} {X : ℤ → Ω → ℝ} {μ : Measure Ω} {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}

lemma IsMMixingFamily.one_le_exponent (h : IsMMixingFamily p X μ Ψ ϱ) : 1 ≤ p := h.1

lemma IsMMixingFamily.memLp_process (h : IsMMixingFamily p X μ Ψ ϱ) (t : ℤ) :
    MemLp (X t) (ENNReal.ofReal p) μ := h.2.1 t

lemma IsMMixingFamily.memLp_approx (h : IsMMixingFamily p X μ Ψ ϱ) {m : ℕ} (hm : 1 ≤ m) (t : ℤ) :
    MemLp (Ψ m t) (ENNReal.ofReal p) μ := h.2.2.1 m hm t

lemma IsMMixingFamily.rate_nonneg (h : IsMMixingFamily p X μ Ψ ϱ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ϱ m := h.2.2.2.1.1 m hm

lemma IsMMixingFamily.tendsto_rate (h : IsMMixingFamily p X μ Ψ ϱ) :
    Tendsto ϱ atTop (𝓝 0) := h.2.2.2.1.2

lemma IsMMixingFamily.eLpNorm_sub_le (h : IsMMixingFamily p X μ Ψ ϱ) {m : ℕ} (hm : 1 ≤ m) (t : ℤ) :
    eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ϱ m) :=
  h.2.2.2.2.1 m hm t

lemma IsMMixingFamily.iIndepFun_blocks (h : IsMMixingFamily p X μ Ψ ϱ) {r : ℕ}
    (I : Fin r → Set ℤ) (m : Fin r → ℕ)
    (hI : ∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected) (hm : ∀ i : Fin r, 1 ≤ m i)
    (hsep : Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j))) :
    iIndepFun (fun i ω (t : I i) ↦ Ψ (m i) t.val ω) μ :=
  h.2.2.2.2.2 r I m hI hm hsep

/-- Real-valued $L^p$ norm bound `(eLpNorm (X t - Ψ m t) (ofReal p) μ).toReal ≤ ϱ m`. -/
theorem IsMMixingFamily.eLpNorm_toReal_le (h : IsMMixingFamily p X μ Ψ ϱ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℤ) :
    (eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ).toReal ≤ ϱ m := by
  have hle := h.eLpNorm_sub_le hm t
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (h.rate_nonneg hm)] at hto

/-- Integral $L^p$ moment bound `(∫ ω, |X t ω - Ψ m t ω| ^ p ∂μ) ^ (1 / p) ≤ ϱ m`. -/
theorem IsMMixingFamily.integral_rpow_le (h : IsMMixingFamily p X μ Ψ ϱ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℤ) :
    (∫ ω, |X t ω - Ψ m t ω| ^ p ∂μ) ^ (1 / p) ≤ ϱ m := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one h.one_le_exponent
  have hmeas : AEStronglyMeasurable (fun ω ↦ X t ω - Ψ m t ω) μ :=
    ((h.memLp_process t).sub (h.memLp_approx hm t)).aestronglyMeasurable
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (p := ENNReal.ofReal p)
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hmeas
  rw [← toReal_eLpNorm, ENNReal.toReal_ofReal hp0.le, ← one_div] at hlp
  have heq : (∫ ω, |X t ω - Ψ m t ω| ^ p ∂μ) ^ (1 / p) =
      (eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ).toReal := by
    simpa only [Real.norm_eq_abs] using hlp.symm
  rw [heq]
  exact h.eLpNorm_toReal_le hm t

/-- On a probability space, $M_p$-mixing implies $M_q$-mixing for every exponent $1 \le q \le p$
with the same approximating family and rate sequence. -/
theorem IsMMixingFamily.mono_exponent [IsProbabilityMeasure μ] (h : IsMMixingFamily p X μ Ψ ϱ)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    IsMMixingFamily q X μ Ψ ϱ := by
  have hle : ENNReal.ofReal q ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hqp
  refine ⟨hq1, fun t ↦ (h.memLp_process t).mono_exponent hle,
    fun m hm t ↦ (h.memLp_approx hm t).mono_exponent hle,
    ⟨fun m hm ↦ h.rate_nonneg hm, h.tendsto_rate⟩, fun m hm t ↦ ?_, h.2.2.2.2.2⟩
  exact (eLpNorm_le_eLpNorm_of_exponent_le hle).trans (h.eLpNorm_sub_le hm t)

/-- Shifting `X` and `Ψ` by a deterministic constant `c : ℝ` preserves $M_p$-mixing with the same
rate sequence `ϱ` on any finite-measure space. -/
theorem IsMMixingFamily.sub_const [IsFiniteMeasure μ] (h : IsMMixingFamily p X μ Ψ ϱ) (c : ℝ) :
    IsMMixingFamily p (fun t ω ↦ X t ω - c) μ (fun m t ω ↦ Ψ m t ω - c) ϱ := by
  refine ⟨h.one_le_exponent,
    fun t ↦ (h.memLp_process t).sub (memLp_const c),
    fun m hm t ↦ (h.memLp_approx hm t).sub (memLp_const c),
    ⟨fun m hm ↦ h.rate_nonneg hm, h.tendsto_rate⟩,
    fun m hm t ↦ ?_,
    fun r I m hI hm hsep ↦ ?_⟩
  · have hsub : (fun ω ↦ (X t ω - c) - (Ψ m t ω - c)) = fun ω ↦ X t ω - Ψ m t ω := by
      ext ω; ring
    rw [hsub]
    exact h.eLpNorm_sub_le hm t
  · have hcomp : (fun i ω (t : I i) ↦ Ψ (m i) t.val ω - c) =
        fun i ↦ (fun (v : I i → ℝ) (t : I i) ↦ v t - c) ∘ (fun ω (t : I i) ↦ Ψ (m i) t.val ω) := rfl
    rw [hcomp]
    refine (h.iIndepFun_blocks I m hI hm hsep).comp _ fun i ↦ ?_
    exact measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).sub measurable_const

/-- Replacing `ϱ` by any larger sequence `ϱ'` with `ϱ' → 0` preserves `IsMMixingFamily`. -/
theorem IsMMixingFamily.of_le (h : IsMMixingFamily p X μ Ψ ϱ) {ϱ' : ℕ → ℝ}
    (hle : ∀ m : ℕ, 1 ≤ m → ϱ m ≤ ϱ' m) (htend : Tendsto ϱ' atTop (𝓝 0)) :
    IsMMixingFamily p X μ Ψ ϱ' :=
  ⟨h.one_le_exponent, h.memLp_process, fun _ hm t ↦ h.memLp_approx hm t,
    ⟨fun m hm ↦ (h.rate_nonneg hm).trans (hle m hm), htend⟩,
    fun m hm t ↦ (h.eLpNorm_sub_le hm t).trans (ENNReal.ofReal_le_ofReal (hle m hm)),
    h.2.2.2.2.2⟩

/-- Pairwise independence of single coordinates `Ψ m₁ s` and `Ψ m₂ t` whenever
`max m₁ m₂ < |s - t|`. -/
theorem IsMMixingFamily.indepFun_pair (h : IsMMixingFamily p X μ Ψ ϱ) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {s t : ℤ} (hsep : max m₁ m₂ < (s - t).natAbs) :
    IndepFun (Ψ m₁ s) (Ψ m₂ t) μ := by
  let I : Fin 2 → Set ℤ := ![{s}, {t}]
  let m : Fin 2 → ℕ := ![m₁, m₂]
  have hI : ∀ i : Fin 2, (I i).Finite ∧ (I i).OrdConnected := fun i ↦ by
    fin_cases i <;> exact ⟨Set.finite_singleton _, Set.ordConnected_singleton⟩
  have hm : ∀ i : Fin 2, 1 ≤ m i := fun i ↦ by fin_cases i <;> assumption
  have hdist : Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j)) := by
    intro i j hij
    rw [coe_lt_intSetDist_iff]
    intro a ha b hb
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [I] at ha hb
      subst ha; subst hb; exact hsep
    · simp only [I] at ha hb
      subst ha; subst hb
      rw [max_comm, ← Int.natAbs_neg, neg_sub]
      exact hsep
    · exact (hij rfl).elim
  have hind := (h.iIndepFun_blocks I m hI hm hdist).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have h0 : Measurable (fun v : I 0 → ℝ ↦ v ⟨s, by simp [I]⟩) := measurable_pi_apply _
  have h1 : Measurable (fun v : I 1 → ℝ ↦ v ⟨t, by simp [I]⟩) := measurable_pi_apply _
  simpa only [Function.comp_def, m, Matrix.cons_val_zero, Matrix.cons_val_one] using hind.comp h0 h1

/-- For separated finite integer intervals `I : Fin r → Set ℤ` with
`max (m i) (m j) < intSetDist (I i) (I j)`, the block sums
`ω ↦ ∑ t ∈ (hI i).1.toFinset, Ψ (m i) t ω` are mutually independent under `μ`. -/
theorem IsMMixingFamily.iIndepFun_sum_blocks (h : IsMMixingFamily p X μ Ψ ϱ) {r : ℕ}
    (I : Fin r → Set ℤ) (m : Fin r → ℕ)
    (hI : ∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected) (hm : ∀ i : Fin r, 1 ≤ m i)
    (hsep : Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j))) :
    iIndepFun (fun i ω ↦ ∑ t ∈ (hI i).1.toFinset, Ψ (m i) t ω) μ := by
  let S : ∀ i : Fin r, (I i → ℝ) → ℝ := fun i v ↦
    ∑ t ∈ (hI i).1.toFinset.attach, v ⟨t.val, (hI i).1.mem_toFinset.mp t.property⟩
  have hS_meas : ∀ i : Fin r, Measurable (S i) := fun i ↦
    Finset.measurable_sum _ fun t _ ↦
      measurable_pi_apply (⟨t.val, (hI i).1.mem_toFinset.mp t.property⟩ : I i)
  have hcomp : (fun i ω ↦ ∑ t ∈ (hI i).1.toFinset, Ψ (m i) t ω) =
      fun i ↦ S i ∘ (fun ω (t : I i) ↦ Ψ (m i) t.val ω) := by
    funext i ω
    exact (Finset.sum_attach (hI i).1.toFinset (fun t ↦ Ψ (m i) t ω)).symm
  rw [hcomp]
  exact (h.iIndepFun_blocks I m hI hm hsep).comp S hS_meas

/-- For separated finite integer intervals `I : Fin r → Set ℤ`, the centered block sums
`ω ↦ ∑ t ∈ (hI i).1.toFinset, (Ψ (m i) t ω - ∫ ω', Ψ (m i) t ω' ∂μ)` are mutually independent
under `μ`. -/
theorem IsMMixingFamily.iIndepFun_sum_blocks_sub_integral (h : IsMMixingFamily p X μ Ψ ϱ) {r : ℕ}
    (I : Fin r → Set ℤ) (m : Fin r → ℕ)
    (hI : ∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected) (hm : ∀ i : Fin r, 1 ≤ m i)
    (hsep : Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j))) :
    iIndepFun
      (fun i ω ↦ ∑ t ∈ (hI i).1.toFinset, (Ψ (m i) t ω - ∫ ω', Ψ (m i) t ω' ∂μ)) μ := by
  have hshift :
      (fun i ω ↦ ∑ t ∈ (hI i).1.toFinset, (Ψ (m i) t ω - ∫ ω', Ψ (m i) t ω' ∂μ)) =
      fun i ↦ (fun x : ℝ ↦ x - ∑ t ∈ (hI i).1.toFinset, ∫ ω', Ψ (m i) t ω' ∂μ) ∘
        (fun ω ↦ ∑ t ∈ (hI i).1.toFinset, Ψ (m i) t ω) := by
    funext i ω
    simp [Function.comp_apply, Finset.sum_sub_distrib]
  rw [hshift]
  exact (h.iIndepFun_sum_blocks I m hI hm hsep).comp _ fun _ ↦ measurable_id.sub measurable_const

end Accessors

end MMixingDefs

/-! ### 3. Lipschitz Permanence of $M_p$-Mixing -/

section LipschitzPermanence

private lemma continuous_of_abs_sub_le {h : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) : Continuous h := by
  have hlipWith : LipschitzWith (Real.toNNReal L) h :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using hlip x y
  exact hlipWith.continuous

private lemma memLp_comp_lipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p L : ℝ} {f : Ω → ℝ} {h : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) :
    MemLp (fun ω ↦ h (f ω)) (ENNReal.ofReal p) μ := by
  have hcont : Continuous h := continuous_of_abs_sub_le hL hlip
  have hmeas : AEStronglyMeasurable (fun ω ↦ h (f ω)) μ :=
    hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ |h 0| + L * |f ω|) (ENNReal.ofReal p) μ :=
    (memLp_const |h 0|).add ((hf.norm).const_mul L)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have htri : |h (f ω)| ≤ |h (f ω) - h 0| + |h 0| := by
    have := abs_add_le (h (f ω) - h 0) (h 0)
    simpa only [sub_add_cancel] using this
  have hlip0 := hlip (f ω) 0
  rw [sub_zero] at hlip0
  rw [Real.norm_eq_abs]
  linarith

/-- **Lipschitz permanence of $M_p$-mixing**: if `X` is $M_p$-mixing with approximating family `Ψ`
and rate `ϱ` on a finite-measure space, and `h : ℝ → ℝ` is $L$-Lipschitz ($L \ge 0$), then
`t ↦ h ∘ X t` is $M_p$-mixing with approximating family `m, t ↦ h ∘ Ψ m t` and rate
`m ↦ L * ϱ m`. -/
theorem IsMMixingFamily.comp_lipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p L : ℝ} {X : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}
    (hX : IsMMixingFamily p X μ Ψ ϱ) {h : ℝ → ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) :
    IsMMixingFamily p (fun t ω ↦ h (X t ω)) μ (fun m t ω ↦ h (Ψ m t ω)) (fun m ↦ L * ϱ m) := by
  have hcont : Continuous h := continuous_of_abs_sub_le hL hlip
  refine ⟨hX.one_le_exponent,
    fun t ↦ memLp_comp_lipschitz (hX.memLp_process t) hL hlip,
    fun m hm t ↦ memLp_comp_lipschitz (hX.memLp_approx hm t) hL hlip,
    ⟨fun m hm ↦ mul_nonneg hL (hX.rate_nonneg hm),
      by simpa only [mul_zero] using hX.tendsto_rate.const_mul L⟩,
    fun m hm t ↦ ?_,
    fun r I m hI hm hsep ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable (fun ω ↦ h (X t ω) - h (Ψ m t ω)) μ :=
      (hcont.comp_aestronglyMeasurable (hX.memLp_process t).aestronglyMeasurable).sub
        (hcont.comp_aestronglyMeasurable (hX.memLp_approx hm t).aestronglyMeasurable)
    have hpt : ∀ ω, ‖h (X t ω) - h (Ψ m t ω)‖ ≤ ‖L • (X t ω - Ψ m t ω)‖ := fun ω ↦ by
      rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
      exact hlip (X t ω) (Ψ m t ω)
    calc eLpNorm (fun ω ↦ h (X t ω) - h (Ψ m t ω)) (ENNReal.ofReal p) μ
        ≤ eLpNorm (L • fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ :=
          eLpNorm_mono hmeas hpt
      _ ≤ ‖L‖ₑ * eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ :=
          eLpNorm_const_smul_le
      _ = ENNReal.ofReal L * eLpNorm (fun ω ↦ X t ω - Ψ m t ω) (ENNReal.ofReal p) μ := by
          rw [Real.eNorm_of_nonneg hL]
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal (ϱ m) := by
          gcongr; exact hX.eLpNorm_sub_le hm t
      _ = ENNReal.ofReal (L * ϱ m) := (ENNReal.ofReal_mul hL).symm
  · have hcomp : (fun i ω (t : I i) ↦ h (Ψ (m i) t.val ω)) =
        fun i ↦ (fun (v : I i → ℝ) (t : I i) ↦ h (v t)) ∘ (fun ω (t : I i) ↦ Ψ (m i) t.val ω) := rfl
    rw [hcomp]
    refine (hX.iIndepFun_blocks I m hI hm hsep).comp _ fun i ↦ ?_
    exact measurable_pi_iff.mpr fun t ↦ hcont.measurable.comp (measurable_pi_apply t)

/-- Any $1$-Lipschitz map preserves `ProbabilityTheory.IsMMixingWith` with the identical rate
sequence `ϱ`. -/
theorem IsMMixingWith.comp_lipschitz_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ℝ} {X : ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (hX : IsMMixingWith p X μ ϱ)
    {h : ℝ → ℝ} (hlip : ∀ x y : ℝ, |h x - h y| ≤ |x - y|) :
    IsMMixingWith p (fun t ω ↦ h (X t ω)) μ ϱ := by
  obtain ⟨Ψ, hΨ⟩ := hX
  have h1 : ∀ x y : ℝ, |h x - h y| ≤ 1 * |x - y| := fun x y ↦ by simpa only [one_mul] using hlip x y
  refine ⟨fun m t ω ↦ h (Ψ m t ω), ?_⟩
  simpa only [one_mul] using hΨ.comp_lipschitz zero_le_one h1

end LipschitzPermanence

/-! ### 4. Causal AR(1) Stationarity, Geometric $M_p$-Mixing, and Super-Polynomial Decay -/

section CausalAR1

/-- Given mutually independent measurable random variables `ε : ℤ → Ω → ℝ` and pairwise disjoint
finite subsets `J : Fin r → Finset ℤ`, the block tuples `ω ↦ (s : J i) ↦ ε s.1 ω` are mutually
independent under `μ`. -/
private lemma iIndepFun_finset_blocks {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ} (hmeas : ∀ s : ℤ, Measurable (ε s))
    (hindep : iIndepFun ε μ) {r : ℕ} (J : Fin r → Finset ℤ)
    (hdisj : Pairwise (fun i j ↦ Disjoint (J i) (J j))) :
    iIndepFun (fun i ω (s : J i) ↦ ε s.val ω) μ := by
  let σ : Type := Σ i : Fin r, J i
  have hinj : Function.Injective (fun p : σ ↦ (p.2 : ℤ)) := by
    rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ hab
    dsimp only at hab
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) ha (hab ▸ hb)
    subst hij
    congr 1
    exact Subtype.ext hab
  have hindσ : iIndepFun (fun p : σ ↦ ε p.2.val) μ := hindep.precomp hinj
  have hmeasσ : ∀ p : σ, AEMeasurable (ε p.2.val) μ := fun p ↦ (hmeas p.2.val).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ AEMeasurable.of_eval fun s : J i ↦ (hmeas s.val).aemeasurable)]
  let e : ((p : σ) → ℝ) ≃ᵐ ((i : Fin r) → (s : J i) → ℝ) :=
    { toEquiv := Equiv.piCurry (fun (i : Fin r) (_ : J i) ↦ ℝ)
      measurable_toFun :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦
          measurable_pi_apply (⟨i, s⟩ : σ)
      measurable_invFun :=
        measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hprob : ∀ p : σ, IsProbabilityMeasure (μ.map (ε p.2.val)) := fun p ↦
    ⟨by rw [Measure.map_apply (hmeas p.2.val) .univ, Set.preimage_univ, measure_univ]⟩
  have he_map : (Measure.pi fun i : Fin r ↦ Measure.pi fun s : J i ↦ μ.map (ε s.val)).map e.symm =
      Measure.pi fun p : σ ↦ μ.map (ε p.2.val) := by
    refine (Measure.pi_eq fun A hA ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hA)]
    have hpre : e.symm ⁻¹' Set.univ.pi A =
        Set.univ.pi fun i : Fin r ↦ Set.univ.pi fun s : J i ↦ A ⟨i, s⟩ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, e,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
      exact ⟨fun h i s ↦ h ⟨i, s⟩, fun h ⟨i, s⟩ ↦ h i s⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : σ ↦ μ.map (ε p.2.val) (A p))).symm
  have hmap_lhs : μ.map (fun ω (i : Fin r) (s : J i) ↦ ε s.val ω) =
      (μ.map (fun ω (p : σ) ↦ ε p.2.val ω)).map e := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (AEMeasurable.of_eval hmeasσ)]
    rfl
  rw [hmap_lhs, hindσ.map_fun_eq_pi_map hmeasσ, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  congr 1
  funext i
  exact ((hindσ.precomp (g := fun s : J i ↦ (⟨i, s⟩ : σ))
    (fun _ _ h ↦ by cases h; rfl)).map_fun_eq_pi_map
      fun (s : J i) ↦ (hmeas s.val).aemeasurable).symm

/-- For separated finite integer intervals `I : Fin r → Set ℤ` with
`max (m i) (m j) < intSetDist (I i) (I j)`, the causal innovation index sets
`J i = ⋃ t ∈ I i, Icc (t - m i) t` are pairwise disjoint. -/
private lemma pairwise_disjoint_ar1_index_sets {r : ℕ} (I : Fin r → Set ℤ) (m : Fin r → ℕ)
    (hI : ∀ i : Fin r, (I i).Finite ∧ (I i).OrdConnected)
    (hsep : Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j))) :
    Pairwise (fun i j ↦
      Disjoint
        ((hI i).1.toFinset.biUnion fun t ↦ Finset.Icc (t - (m i : ℤ)) t)
        ((hI j).1.toFinset.biUnion fun t ↦ Finset.Icc (t - (m j : ℤ)) t)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro u hui huj
  rw [Finset.mem_biUnion] at hui huj
  obtain ⟨s, hs, hus⟩ := hui
  obtain ⟨t, ht, hut⟩ := huj
  rw [Finset.mem_Icc] at hus hut
  have hsI : s ∈ I i := (hI i).1.mem_toFinset.mp hs
  have htI : t ∈ I j := (hI j).1.mem_toFinset.mp ht
  have hlt : max (m i) (m j) < (s - t).natAbs :=
    (coe_lt_intSetDist_iff.mp (hsep hij)) s hsI t htI
  have hle_z : -(max (m i) (m j) : ℤ) ≤ s - t ∧ s - t ≤ (max (m i) (m j) : ℤ) := by
    have hmi : (m i : ℤ) ≤ (max (m i) (m j) : ℤ) := by exact_mod_cast le_max_left (m i) (m j)
    have hmj : (m j : ℤ) ≤ (max (m i) (m j) : ℤ) := by exact_mod_cast le_max_right (m i) (m j)
    constructor <;> linarith
  have hle_nat : (s - t).natAbs ≤ max (m i) (m j) := by
    have habs : |s - t| ≤ (max (m i) (m j) : ℤ) := abs_le.mpr hle_z
    exact_mod_cast (Int.natCast_natAbs (s - t) ▸ habs)
  omega

/-- Strict stationarity of the causal AR(1) process
`causalLinearProcess (fun k ↦ φ ^ k) ε` driven by i.i.d. measurable innovations `ε` with
`|φ| < 1` and `MemLp (ε 0) (ENNReal.ofReal p) μ` (`1 ≤ p`). -/
theorem isIntStationary_causalLinearProcess_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ} {p φ : ℝ} (hp : 1 ≤ p) (hφ : |φ| < 1)
    (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmem : MemLp (ε 0) (ENNReal.ofReal p) μ) :
    IsIntStationary (causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  have hbound : ∀ t : ℤ,
      eLpNorm (ε t) (ENNReal.ofReal p) μ ≤ eLpNorm (ε 0) (ENNReal.ofReal p) μ := fun t ↦
    le_of_eq ((hident t).eLpNorm_eq (ENNReal.ofReal p))
  have hX_aem : ∀ t : ℤ, AEMeasurable (causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε t) μ := fun t ↦
    (aestronglyMeasurable_causalLinearProcess_of_eLpNorm_le hp1 hmem.eLpNorm_ne_top hsumm
      (fun s ↦ (hmeas s).aestronglyMeasurable) hbound t).aemeasurable
  let F : (ℤ → ℝ) → (ℤ → ℝ) := fun x t ↦ ∑' k : ℕ, φ ^ k * x (t - (k : ℤ))
  have hF_meas : Measurable F := by
    refine Measurable.of_eval fun t ↦ ?_
    exact Measurable.tsum fun k ↦ measurable_const.mul (measurable_pi_apply (t - (k : ℤ)))
  have hstat_ε : IsIntStationary ε μ := isIntStationary_of_iIndepFun_identDistrib hindep hident
  have hpath : (fun ω (t : ℤ) ↦ causalLinearProcess (fun k ↦ φ ^ k) ε t ω) =
      F ∘ fun ω (t : ℤ) ↦ ε t ω := rfl
  have hcomm : intShift ℝ ∘ F = F ∘ intShift ℝ := by
    ext x t
    simp only [Function.comp_apply, intShift_apply, F]
    refine tsum_congr fun k ↦ ?_
    congr 2
    ring
  refine ⟨hX_aem, measurable_intShift, ?_⟩
  rw [hpath, ← AEMeasurable.map_map_of_aemeasurable hF_meas.aemeasurable hstat_ε.aemeasurable_path,
    Measure.map_map measurable_intShift hF_meas, hcomm,
    ← Measure.map_map hF_meas measurable_intShift, hstat_ε.measurePreserving_intShift.map_eq]

/-- **Causal AR(1) $M_p$-mixing**: for i.i.d. measurable innovations `ε : ℤ → Ω → ℝ` with
$\mathbb{E}[\varepsilon_0] = 0$, $\varepsilon_0 \in L^p(\mu)$ ($p \ge 2$), and $|\varphi| < 1$,
the causal AR(1) process `causalLinearProcess (fun k ↦ φ ^ k) ε` satisfies `IsMMixingFamily p`
with order-$m$ truncation `fun m t ω ↦ ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - k) ω` and
geometric rate `fun m ↦ |φ| ^ (m + 1) / (1 - |φ|) * (eLpNorm (ε 0) (ENNReal.ofReal p) μ).toReal`.
-/
theorem isMMixingFamily_causalLinearProcess_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ} {p φ : ℝ} (hp : 2 ≤ p) (hφ : |φ| < 1)
    (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (_hmean : ∫ ω, ε 0 ω ∂μ = 0)
    (hmem : MemLp (ε 0) (ENNReal.ofReal p) μ) :
    IsMMixingFamily p
      (causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε) μ
      (fun m t ω ↦ ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω)
      (fun m ↦ |φ| ^ (m + 1) / (1 - |φ|) * (eLpNorm (ε 0) (ENNReal.ofReal p) μ).toReal) := by
  have hp1_real : 1 ≤ p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1_real
  have h1sub : 0 < 1 - |φ| := sub_pos.mpr hφ
  have hsumm_pow : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  have hmem_t : ∀ t : ℤ, MemLp (ε t) (ENNReal.ofReal p) μ := fun t ↦
    (hident t).memLp_iff.mpr hmem
  have hbound : ∀ t : ℤ,
      eLpNorm (ε t) (ENNReal.ofReal p) μ ≤ eLpNorm (ε 0) (ENNReal.ofReal p) μ := fun t ↦
    le_of_eq ((hident t).eLpNorm_eq (ENNReal.ofReal p))
  refine ⟨hp1_real,
    fun t ↦ memLp_causalLinearProcess_of_eLpNorm_le hp1 hmem.eLpNorm_ne_top hsumm_pow
      (fun s ↦ (hmeas s).aestronglyMeasurable) hbound t,
    fun m _ t ↦ by
      dsimp only
      have hsum : (fun ω ↦ ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω) =
          ∑ k ∈ Finset.range (m + 1), fun ω ↦ φ ^ k * ε (t - (k : ℤ)) ω := by
        ext ω; simp
      rw [hsum]
      exact memLp_finsetSum' (Finset.range (m + 1)) fun k _ ↦
        (hmem_t (t - (k : ℤ))).const_mul (φ ^ k),
    ⟨fun m _ ↦ mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg φ) _) h1sub.le) ENNReal.toReal_nonneg,
      ?_⟩,
    fun m _ t ↦ ?_,
    fun r I m hI _ hsep ↦ ?_⟩
  · have hpow : Tendsto (fun m : ℕ ↦ |φ| ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ).comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto (fun m : ℕ ↦ |φ| ^ (m + 1) / (1 - |φ|)) atTop (𝓝 0) := by
      simpa only [zero_div] using hpow.div_const (1 - |φ|)
    simpa only [zero_mul] using hdiv.mul_const (eLpNorm (ε 0) (ENNReal.ofReal p) μ).toReal
  · let htail : ℕ → ℝ := fun k ↦ if m + 1 ≤ k then φ ^ k else 0
    have htail_summ : Summable (fun k : ℕ ↦ |htail k|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsumm_pow
      dsimp only [htail]
      split_ifs <;> simp
    have hdiff_ae : (fun ω ↦ causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε t ω -
        ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω) =ᵐ[μ]
        causalLinearProcess htail ε t := by
      filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le hp1 hmem.eLpNorm_ne_top hsumm_pow
        (fun s ↦ (hmeas s).aestronglyMeasurable) hbound t] with ω hω
      have hω' : Summable (fun k : ℕ ↦ φ ^ k * ε (t - (k : ℤ)) ω) := hω.of_abs
      have hsplit := hω'.sum_add_tsum_nat_add (m + 1)
      have hsub_eq : causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε t ω -
          ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω =
          ∑' k : ℕ, φ ^ (k + (m + 1)) * ε (t - ((k + (m + 1) : ℕ) : ℤ)) ω := by
        rw [causalLinearProcess_apply, ← hsplit, add_sub_cancel_left]
      rw [hsub_eq, causalLinearProcess_apply]
      have htail_ω : Summable (fun k : ℕ ↦ htail k * ε (t - (k : ℤ)) ω) := by
        refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hω).of_abs
        dsimp only [htail]
        split_ifs
        · exact le_rfl
        · simpa only [zero_mul, abs_zero] using abs_nonneg (φ ^ k * ε (t - (k : ℤ)) ω)
      have hsplit_tail := htail_ω.sum_add_tsum_nat_add (m + 1)
      have hzero_init : ∑ k ∈ Finset.range (m + 1), htail k * ε (t - (k : ℤ)) ω = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : ¬ m + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
        rw [show htail k = 0 from ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim, zero_mul]
      rw [← hsplit_tail, hzero_init, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hge : m + 1 ≤ k + (m + 1) := by omega
      rw [show htail (k + (m + 1)) = φ ^ (k + (m + 1)) from
        ite_eq_left_iff.mpr fun hlt ↦ (hlt hge).elim]
    have htsum_tail : ∑' k : ℕ, |htail k| = |φ| ^ (m + 1) / (1 - |φ|) := by
      have hsplit := htail_summ.sum_add_tsum_nat_add (m + 1)
      have hzero : ∑ k ∈ Finset.range (m + 1), |htail k| = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : ¬ m + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
        rw [show htail k = 0 from ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim, abs_zero]
      rw [← hsplit, hzero, zero_add]
      have hshift : (fun k : ℕ ↦ |htail (k + (m + 1))|) = fun k : ℕ ↦ |φ| ^ (m + 1) * |φ| ^ k := by
        funext k
        have hge : m + 1 ≤ k + (m + 1) := by omega
        have hht : htail (k + (m + 1)) = φ ^ (k + (m + 1)) :=
          ite_eq_left_iff.mpr fun hlt ↦ (hlt hge).elim
        rw [hht, abs_pow, pow_add, mul_comm]
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg φ) hφ, div_eq_mul_inv]
    calc eLpNorm (fun ω ↦ causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε t ω -
            ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω) (ENNReal.ofReal p) μ
        = eLpNorm (causalLinearProcess htail ε t) (ENNReal.ofReal p) μ :=
          eLpNorm_congr_ae hdiff_ae
      _ ≤ (∑' k : ℕ, ENNReal.ofReal |htail k|) * eLpNorm (ε 0) (ENNReal.ofReal p) μ :=
          eLpNorm_causalLinearProcess_le hp1 htail_summ (fun s ↦ (hmeas s).aestronglyMeasurable)
            hbound t
      _ = ENNReal.ofReal (|φ| ^ (m + 1) / (1 - |φ|)) *
            ENNReal.ofReal (eLpNorm (ε 0) (ENNReal.ofReal p) μ).toReal := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) htail_summ, htsum_tail,
            ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      _ = ENNReal.ofReal
            (|φ| ^ (m + 1) / (1 - |φ|) * (eLpNorm (ε 0) (ENNReal.ofReal p) μ).toReal) :=
          (ENNReal.ofReal_mul (div_nonneg (pow_nonneg (abs_nonneg φ) _) h1sub.le)).symm
  · let J : Fin r → Finset ℤ := fun i ↦
      (hI i).1.toFinset.biUnion fun t ↦ Finset.Icc (t - (m i : ℤ)) t
    have hdisj : Pairwise (fun i j ↦ Disjoint (J i) (J j)) :=
      pairwise_disjoint_ar1_index_sets I m hI hsep
    have hindJ : iIndepFun (fun i ω (s : J i) ↦ ε s.val ω) μ :=
      iIndepFun_finset_blocks hmeas hindep J hdisj
    have hmem_J : ∀ (i : Fin r) (t : I i) (k : ℕ), k ∈ Finset.range (m i + 1) →
        t.val - (k : ℤ) ∈ J i := fun i t k hk ↦ by
      rw [Finset.mem_biUnion]
      refine ⟨t.val, (hI i).1.mem_toFinset.mpr t.property, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · have hk' : k ≤ m i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_z : (k : ℤ) ≤ (m i : ℤ) := by exact_mod_cast hk'
        linarith
      · linarith [Nat.cast_nonneg (α := ℤ) k]
    let g : ∀ i : Fin r, (J i → ℝ) → (I i → ℝ) := fun i v t ↦
      ∑ k ∈ (Finset.range (m i +
          1)).attach, φ ^ k.val * v ⟨t.val - (k.val : ℤ), hmem_J i t k.val k.property⟩
    have hg_meas : ∀ i : Fin r, Measurable (g i) := fun i ↦ by
      refine measurable_pi_iff.mpr fun t ↦ ?_
      exact Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_pi_apply (⟨t.val -
            (k.val : ℤ), hmem_J i t k.val k.property⟩ : J i))
    have hcomp :
        (fun i ω (t : I i) ↦ ∑ k ∈ Finset.range (m i + 1), φ ^ k * ε (t.val - (k : ℤ)) ω) =
        fun i ↦ g i ∘ (fun ω (s : J i) ↦ ε s.val ω) := by
      funext i ω t
      change ∑ k ∈ Finset.range (m i + 1), φ ^ k * ε (t.val - (k : ℤ)) ω =
        ∑ k ∈ (Finset.range (m i + 1)).attach, φ ^ k.val * ε (t.val - (k.val : ℤ)) ω
      exact (Finset.sum_attach (Finset.range (m i + 1))
        (fun k ↦ φ ^ k * ε (t.val - (k : ℤ)) ω)).symm
    rw [hcomp]
    exact hindJ.comp g hg_meas

/-- Super-polynomial decay of the geometric causal AR(1) $M_p$-mixing rate: for $|\varphi| < 1$,
any constant $C \in \mathbb{R}$, and any exponent $A \in \mathbb{R}$,
`|φ| ^ (m + 1) / (1 - |φ|) * C = O(m ^ (-A))` as `m → ∞`. -/
theorem isBigO_ar1_mMixingRate_rpow {φ : ℝ} (hφ : |φ| < 1) (C A : ℝ) :
    (fun m : ℕ ↦ |φ| ^ (m + 1) / (1 - |φ|) * C) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A) := by
  by_cases hφ0 : φ = 0
  · subst hφ0
    refine Asymptotics.IsBigO.of_bound 0 ?_
    refine Eventually.of_forall fun m ↦ ?_
    simp [zero_pow (Nat.succ_ne_zero m)]
  · have habs_pos : 0 < |φ| := abs_pos.mpr hφ0
    have ha : 0 < -Real.log |φ| := neg_pos.mpr (Real.log_neg habs_pos hφ)
    have hlo_real := isLittleO_exp_neg_mul_rpow_atTop ha (-A)
    have hlo_nat : (fun m : ℕ ↦ Real.exp (-(-Real.log |φ|) * (m : ℝ))) =o[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ (-A) :=
      hlo_real.comp_tendsto tendsto_natCast_atTop_atTop
    have hpow_eq : (fun m : ℕ ↦ Real.exp (-(-Real.log |φ|) * (m : ℝ))) =
        fun m : ℕ ↦ |φ| ^ m := by
      funext m
      rw [neg_neg, ← Real.rpow_def_of_pos habs_pos, Real.rpow_natCast]
    rw [hpow_eq] at hlo_nat
    have hscale : (fun m : ℕ ↦ |φ| ^ (m + 1) / (1 - |φ|) * C) =
        fun m : ℕ ↦ (|φ| / (1 - |φ|) * C) * |φ| ^ m := by
      funext m
      rw [pow_succ']
      ring
    rw [hscale]
    exact (hlo_nat.const_mul_left (|φ| / (1 - |φ|) * C)).isBigO

end CausalAR1

/-! ### 5. Positive and Negative Witnesses on `[Nontrivial]` Probability Spaces -/

section Witnesses

private lemma isProbabilityMeasure_fairCoin :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by
    suffices (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 by simpa using this
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- Positive witness: on a `[Nontrivial]` probability space, an i.i.d. Rademacher sequence is
$M_p$-mixing with rate `0` (and unit variance) for every `1 ≤ p`. -/
theorem exists_nontrivial_isMMixing {p : ℝ} (hp : 1 ≤ p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ),
      IsMMixingWith p X μ (fun _ ↦ 0) ∧ IsMMixing p X μ ∧ Var[X 0; μ] = 1 := by
  let ν : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure ν := isProbabilityMeasure_fairCoin
  let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ ν
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ f (ω t)
  have hf : Measurable f := measurable_of_finite f
  have hX_meas : ∀ t : ℤ, Measurable (X t) := fun t ↦ hf.comp (measurable_pi_apply t)
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ ν) (X := fun _ : ℤ ↦ f) (fun _ ↦ hf)
  have hX_memLp : ∀ t : ℤ, MemLp (X t) (ENNReal.ofReal p) P := fun t ↦
    MemLp.of_bound (hX_meas t).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases h : ω t <;> simp [X, f, h])
  have hfam : IsMMixingFamily p X P (fun _ t ω ↦ X t ω) (fun _ ↦ 0) := by
    refine ⟨hp, hX_memLp, fun _ _ t ↦ hX_memLp t, ⟨fun _ _ ↦ le_rfl, tendsto_const_nhds⟩,
      fun _ _ t ↦ by simp, fun r I m hI hm hsep ↦ ?_⟩
    let J : Fin r → Finset ℤ := fun i ↦ (hI i).1.toFinset
    have hdisj : Pairwise (fun i j ↦ Disjoint (J i) (J j)) := by
      intro i j hij
      have hpos : (0 : ℕ∞) < intSetDist (I i) (I j) := by
        have hm1 : 1 ≤ max (m i) (m j) := (hm i).trans (le_max_left _ _)
        exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1))
          (hsep hij).le
      have hset : Disjoint (I i) (I j) := disjoint_of_zero_lt_intSetDist hpos
      rw [Finset.disjoint_left]
      intro a hai haj
      exact Set.disjoint_left.mp hset ((hI i).1.mem_toFinset.mp hai) ((hI j).1.mem_toFinset.mp haj)
    have hindJ : iIndepFun (fun i ω (s : J i) ↦ X s.val ω) P :=
      iIndepFun_finset_blocks hX_meas hX_indep J hdisj
    let g : ∀ i : Fin r, (J i → ℝ) → (I i → ℝ) := fun i v t ↦
      v ⟨t.val, (hI i).1.mem_toFinset.mpr t.property⟩
    have hg_meas : ∀ i : Fin r, Measurable (g i) := fun i ↦
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (⟨t.val,
          (hI i).1.mem_toFinset.mpr t.property⟩ : J i)
    exact hindJ.comp g hg_meas
  have hvar : Var[X 0; P] = 1 := by
    have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
    have hmap : P.map (fun ω : ℤ → Bool ↦ ω 0) = ν := by
      simpa [P] using Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) (0 : ℤ)
    have hmean : ∫ ω, X 0 ω ∂P = 0 := by
      change ∫ ω, f (ω 0) ∂P = 0
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable, hmap,
        integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure]
      simp [f]
    have hsq : ∀ ω : ℤ → Bool, X 0 ω ^ 2 = 1 := fun ω ↦ by
      cases h : ω 0 <;> simp [X, f, h]
    have hmem2 : MemLp (X 0) 2 P :=
      MemLp.of_bound (hX_meas 0).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by cases h : ω 0 <;> simp [X, f, h])
    rw [variance_eq_integral hmem2.aemeasurable, hmean]
    simp [hsq]
  exact ⟨ℤ → Bool, inferInstance, inferInstance, P, inferInstance, X,
    hfam.isMMixingWith, hfam.isMMixing, hvar⟩

/-- Negative witness: on a `[Nontrivial]` probability space, a constant-in-time Rademacher random
variable `X t ω = ξ ω` (`Var[ξ; μ] = 1`) is not $M_p$-mixing for any `1 ≤ p`. -/
theorem exists_nontrivial_not_isMMixing :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ),
      (∀ t : ℤ, Measurable (X t)) ∧ Var[X 0; μ] = 1 ∧ ∀ p : ℝ, 1 ≤ p → ¬ IsMMixing p X μ := by
  let ν : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure ν := isProbabilityMeasure_fairCoin
  let ξ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : ℤ → Bool → ℝ := fun _ b ↦ ξ b
  have hξ_meas : Measurable ξ := measurable_of_finite ξ
  have hfin : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have hmean : ∫ b, ξ b ∂ν = 0 := by
    rw [integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure]
    simp [ξ]
  have hsq : ∀ b : Bool, ξ b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [ξ]
  have hmem2 : MemLp ξ 2 ν :=
    MemLp.of_bound hξ_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ by cases b <;> simp [ξ])
  have hvar : Var[X 0; ν] = 1 := by
    change Var[ξ; ν] = 1
    rw [variance_eq_integral hmem2.aemeasurable, hmean]
    simp only [sub_zero, hsq, integral_const, smul_eq_mul, mul_one]
    exact probReal_univ
  refine ⟨Bool, inferInstance, inferInstance, ν, inferInstance, X,
    fun _ ↦ hξ_meas, hvar, fun p hp hmix ↦ ?_⟩
  obtain ⟨ϱ, Ψ, hfam⟩ := hmix
  have hfam1 : IsMMixingFamily 1 X ν Ψ ϱ := hfam.mono_exponent le_rfl hp
  have hev : ∀ᶠ m : ℕ in atTop, ϱ m < (1 / 4 : ℝ) :=
    hfam1.tendsto_rate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨m, hm1, hm_lt⟩ : ∃ m : ℕ, 1 ≤ m ∧ ϱ m < (1 / 4 : ℝ) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩
  have hind : IndepFun (Ψ m 0) (Ψ m ((m + 1 : ℕ) : ℤ)) ν := by
    refine hfam1.indepFun_pair hm1 hm1 ?_
    rw [max_self, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.lt_succ_self m
  have hint_err : ∀ t : ℤ, ∫ b, |ξ b - Ψ m t b| ∂ν < (1 / 4 : ℝ) := fun t ↦ by
    have hle := hfam1.integral_rpow_le hm1 t
    simp only [Real.rpow_one, div_one] at hle
    exact lt_of_le_of_lt hle hm_lt
  have hpt_err : ∀ (t : ℤ) (b : Bool), |ξ b - Ψ m t b| < (1 / 2 : ℝ) := fun t b ↦ by
    have hsum : ∫ x, |ξ x - Ψ m t x| ∂ν =
        (1 / 2 : ℝ) * |ξ true - Ψ m t true| + (1 / 2 : ℝ) * |ξ false - Ψ m t false| := by
      rw [integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure]
      simp [ENNReal.toReal_inv]
    have hlt := hint_err t
    rw [hsum] at hlt
    cases b <;> linarith [abs_nonneg (ξ true - Ψ m t true), abs_nonneg (ξ false - Ψ m t false)]
  have hpos_true : ∀ t : ℤ, 0 < Ψ m t true := fun t ↦ by
    have h := (abs_lt.mp (hpt_err t true)).2
    simp only [ξ, ↓reduceIte] at h
    linarith
  have hneg_false : ∀ t : ℤ, Ψ m t false < 0 := fun t ↦ by
    have h := (abs_lt.mp (hpt_err t false)).1
    simp only [ξ, Bool.false_eq_true, ↓reduceIte] at h
    linarith
  have hpre : ∀ t : ℤ, Ψ m t ⁻¹' Set.Ioi (0 : ℝ) = {true} := fun t ↦ by
    ext b
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff]
    cases b
    · simp [(hneg_false t).not_gt]
    · simp [hpos_true t]
  have hmul := hind.measure_inter_preimage_eq_mul (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
    measurableSet_Ioi measurableSet_Ioi
  rw [hpre 0, hpre ((m + 1 : ℕ) : ℤ), Set.inter_self] at hmul
  have hν_true : ν {true} = (2⁻¹ : ℝ≥0∞) := by
    simp [ν]
  rw [hν_true] at hmul
  have hneq : (2⁻¹ : ℝ≥0∞) ≠ 2⁻¹ * 2⁻¹ := by
    intro heq
    have hreal := congrArg ENNReal.toReal heq
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal
  exact hneq hmul

end Witnesses

end ProbabilityTheory
