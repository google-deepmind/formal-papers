module

public import PaperLib.Dynamics.HybridSystem.Preisach.Grid
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Delayed Bistable Relay and Continuous Preisach Operator

Elementary delayed bistable relays and the continuous Preisach hysteresis operator on
$L^2(\mathcal{T})$:

1. **Single-step delayed relay and sequential evolution (`Dynamics.relayStepBool`,
   `Dynamics.preisachRelay`)**: switches to `true` when $u > \alpha$, switches to `false` when
   $u < \beta$, retains its previous state when $\beta \le u \le \alpha$, satisfies stuttering
   invariance $\hat{\gamma}_{\alpha,\beta}[u \cdot (x, x)] =
   \hat{\gamma}_{\alpha,\beta}[u \cdot (x)]$, and is invariant under prepending initial zeros when
   $0 \le \beta \le \alpha$.
2. **Borel measurability and continuous Preisach operator (`Dynamics.preisachOperator`)**:
   measurability of the active relay set $\{(\alpha, \beta) \in \mathbb{R}^2 :
   \hat{\gamma}_{\alpha,\beta}[u] = 1\}$, linearity and positivity of
   $\mu \mapsto \mathcal{P}(\mu, u)$ on $L^2(\mathcal{T})$, and the Cauchy–Schwarz
   $L^2$-continuity bound $|\mathcal{P}(\mu, u)| \le \frac{1}{\sqrt{2}} \|\mu\|_{L^2(\mathcal{T})}$.
3. **Non-vacuity hysteresis witnesses (`Dynamics.exists_preisachRelay_hysteresis`,
   `Dynamics.exists_preisachOperator_ne`)**: concrete separation on upper vs.\ lower branches
   $[1, 1/2]$ and $[0, 1/2]$ at thresholds $(3/4, 1/4) \in \mathcal{T}$ and non-triviality of
   $\mathcal{P}(\mu, u)$ on $L^2(\mathcal{T})$.

## Main declarations

- `Dynamics.relayStepBool`, `Dynamics.relayStepBool_def`, `Dynamics.relayStepBool_of_gt`,
  `Dynamics.relayStepBool_of_lt`, `Dynamics.relayStepBool_of_mem_Icc`,
  `Dynamics.relayStepBool_idem`: single-step delayed relay transition.
- `Dynamics.preisachRelay`, `Dynamics.preisachRelay_def`, `Dynamics.preisachRelay_nil`,
  `Dynamics.preisachRelay_concat`, `Dynamics.preisachRelay_stutter`,
  `Dynamics.preisachRelay_cons_zero_of_nonneg`, `Dynamics.preisachRelay_cons_zero`,
  `Dynamics.measurableSet_preisachRelay_eq_true`, `Dynamics.measurable_preisachRelay_indicator`:
  discrete-time delayed Preisach relay and Borel measurability.
- `Dynamics.preisachOperator`, `Dynamics.preisachOperator_def`, `Dynamics.preisachOperator_nil`,
  `Dynamics.integrable_preisachRelay_mul`, `Dynamics.preisachOperator_add`,
  `Dynamics.preisachOperator_smul`, `Dynamics.preisachOperator_nonneg`,
  `Dynamics.abs_preisachOperator_le`, `Dynamics.preisachOperator_stutter`,
  `Dynamics.preisachOperator_cons_zero`: continuous Preisach operator on $L^2(\mathcal{T})$.
- `Dynamics.preisachRelay_hysteresis_up`, `Dynamics.preisachRelay_hysteresis_down`,
  `Dynamics.exists_preisachRelay_hysteresis`, `Dynamics.exists_preisachOperator_ne`:
  concrete hysteresis separation and operator non-triviality witnesses.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Dynamics

/-! ### 1. Delayed Preisach relay -/

section PreisachRelay

/-- Single-step delayed relay transition with upper threshold `α`, lower threshold `β`, input `u`,
and previous state `q : Bool`. -/
noncomputable def relayStepBool (α β u : ℝ) (q : Bool) : Bool :=
  if u > α then true else if u < β then false else q

/-- Definitional expansion of `Dynamics.relayStepBool`. -/
theorem relayStepBool_def (α β u : ℝ) (q : Bool) :
    relayStepBool α β u q = if u > α then true else if u < β then false else q :=
  rfl

/-- Above the upper threshold `α`, `relayStepBool` switches to `true`. -/
@[simp, grind =]
theorem relayStepBool_of_gt {α β u : ℝ} (h : u > α) (q : Bool) :
    relayStepBool α β u q = true := by
  simp [relayStepBool, h]

/-- Below the lower threshold `β` (when `β ≤ α`), `relayStepBool` switches to `false`. -/
theorem relayStepBool_of_lt {α β u : ℝ} (hβα : β ≤ α) (h : u < β) (q : Bool) :
    relayStepBool α β u q = false := by
  have hna : ¬ (u > α) := by linarith
  simp [relayStepBool, hna, h]

/-- Inside the hysteresis band `[β, α]`, `relayStepBool` preserves the previous state `q`. -/
theorem relayStepBool_of_mem_Icc {α β u : ℝ} (hβ : β ≤ u) (hα : u ≤ α) (q : Bool) :
    relayStepBool α β u q = q := by
  have hna : ¬ (u > α) := not_lt.mpr hα
  have hnb : ¬ (u < β) := not_lt.mpr hβ
  simp [relayStepBool, hna, hnb]

/-- Idempotence of a single relay transition `relayStepBool α β x` under repeated input `x`. -/
@[simp]
theorem relayStepBool_idem (α β x : ℝ) (q : Bool) :
    relayStepBool α β x (relayStepBool α β x q) = relayStepBool α β x q := by
  dsimp only [relayStepBool]
  split_ifs <;> rfl

/-- Discrete-time delayed Preisach relay with thresholds `(α, β)` driven by input sequence
`u : List ℝ` starting from the initial state `false`. -/
noncomputable def preisachRelay (α β : ℝ) (u : List ℝ) : Bool :=
  u.foldl (fun q x ↦ relayStepBool α β x q) false

/-- Definitional expansion of `Dynamics.preisachRelay`. -/
theorem preisachRelay_def (α β : ℝ) (u : List ℝ) :
    preisachRelay α β u = u.foldl (fun q x ↦ relayStepBool α β x q) false :=
  rfl

/-- Empty input leaves `Dynamics.preisachRelay` in the initial `false` state. -/
@[simp, grind =]
theorem preisachRelay_nil (α β : ℝ) : preisachRelay α β [] = false :=
  rfl

/-- Appending a single sample `x` to `u` advances `Dynamics.preisachRelay` by `relayStepBool`. -/
@[simp, grind =]
theorem preisachRelay_concat (α β : ℝ) (u : List ℝ) (x : ℝ) :
    preisachRelay α β (u ++ [x]) = relayStepBool α β x (preisachRelay α β u) := by
  simp [preisachRelay]

/-- Rate-independent stuttering invariance: repeating the last input `x` does not alter the
relay state. -/
theorem preisachRelay_stutter (α β : ℝ) (u : List ℝ) (x : ℝ) :
    preisachRelay α β (u ++ [x, x]) = preisachRelay α β (u ++ [x]) := by
  have hsplit : u ++ [x, x] = (u ++ [x]) ++ [x] := by simp
  rw [hsplit, preisachRelay_concat, preisachRelay_concat, relayStepBool_idem]

/-- Prepending an initial `0` sample leaves `Dynamics.preisachRelay` unchanged whenever `0 ≤ α`. -/
theorem preisachRelay_cons_zero_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (u : List ℝ) :
    preisachRelay α β (0 :: u) = preisachRelay α β u := by
  have hstep : relayStepBool α β 0 false = false := by
    have hna : ¬ ((0 : ℝ) > α) := not_lt.mpr hα
    simp [relayStepBool, hna]
  simp [preisachRelay, hstep]

/-- Prepending an initial `0` sample leaves `Dynamics.preisachRelay` unchanged whenever
`0 ≤ β` and `β ≤ α`. -/
theorem preisachRelay_cons_zero {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (u : List ℝ) :
    preisachRelay α β (0 :: u) = preisachRelay α β u :=
  preisachRelay_cons_zero_of_nonneg (hβ.trans hβα) u

private lemma measurableSet_foldl_relayStepBool (u : List ℝ) (q₀ : ℝ × ℝ → Bool)
    (hq₀ : MeasurableSet {p : ℝ × ℝ | q₀ p = true}) :
    MeasurableSet
      {p : ℝ × ℝ | u.foldl (fun q x ↦ relayStepBool p.1 p.2 x q) (q₀ p) = true} := by
  induction u using List.reverseRecOn with
  | nil => simpa using hq₀
  | append_singleton u x ih =>
    have heq :
        {p : ℝ × ℝ |
          (u ++ [x]).foldl (fun q y ↦ relayStepBool p.1 p.2 y q) (q₀ p) = true} =
        (Prod.fst ⁻¹' Iio x) ∪
          ((Prod.fst ⁻¹' Iio x)ᶜ ∩ (Prod.snd ⁻¹' Ioi x)ᶜ ∩
            {p : ℝ × ℝ | u.foldl (fun q y ↦ relayStepBool p.1 p.2 y q) (q₀ p) = true}) := by
      ext p
      simp only [List.foldl_concat, relayStepBool, mem_union, mem_ofPred_eq, mem_preimage,
        mem_Iio, mem_inter_iff, mem_compl_iff, mem_Ioi, gt_iff_lt]
      by_cases hxa : p.1 < x
      · simp [hxa]
      · by_cases hxb : x < p.2
        · simp [hxa, hxb]
        · simp [hxa, hxb]
    rw [heq]
    exact (measurableSet_Iio.preimage measurable_fst).union
      (((measurableSet_Iio.preimage measurable_fst).compl.inter
        (measurableSet_Ioi.preimage measurable_snd).compl).inter ih)

/-- For any input list `u : List ℝ`, the active relay region in $\mathbb{R}^2$ is Borel
measurable. -/
theorem measurableSet_preisachRelay_eq_true (u : List ℝ) :
    MeasurableSet {p : ℝ × ℝ | preisachRelay p.1 p.2 u = true} :=
  measurableSet_foldl_relayStepBool u (fun _ ↦ false) (by simp)

/-- For any input list `u : List ℝ`, the $\{0, 1\}$-valued Preisach relay indicator on
$\mathbb{R}^2$ is Borel measurable. -/
theorem measurable_preisachRelay_indicator (u : List ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) := by
  have heq : (fun p : ℝ × ℝ ↦ if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) =
      {p : ℝ × ℝ | preisachRelay p.1 p.2 u = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p
    simp [Set.indicator]
  rw [heq]
  exact measurable_const.indicator (measurableSet_preisachRelay_eq_true u)

end PreisachRelay

/-! ### 2. Continuous Preisach operator on L²(T) -/

section PreisachOperator

/-- Continuous Preisach hysteresis operator acting on $L^2(\mathcal{T})$ density weights $\mu$
and finite input histories $u : \mathrm{List}\,\mathbb{R}$:
$$\mathcal{P}(\mu, u) = \int_{\mathcal{T}} \mathbf{1}_{\{\gamma_{\alpha,\beta}(u) = \mathrm{true}\}}
\,\mu(\alpha, \beta)\,\mathrm{d}\alpha\,\mathrm{d}\beta.$$ -/
noncomputable def preisachOperator
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) : ℝ :=
  ∫ p in preisachTriangle, (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * μ p

/-- Definitional expansion of `Dynamics.preisachOperator`. -/
theorem preisachOperator_def
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) :
    preisachOperator μ u =
      ∫ p in preisachTriangle, (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * μ p :=
  rfl

/-- Evaluating `Dynamics.preisachOperator` on the empty history yields `0`. -/
@[simp]
theorem preisachOperator_nil
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    preisachOperator μ [] = 0 := by
  simp [preisachOperator]

private lemma memLp_preisachRelay_indicator (u : List ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ if preisachRelay p.1 p.2 u then (1 : ℝ) else 0)
      2 (volume.restrict preisachTriangle) := by
  have : IsFiniteMeasure (volume.restrict preisachTriangle) :=
    ⟨by simpa using volume_preisachTriangle_ne_top.lt_top⟩
  refine MemLp.of_bound (measurable_preisachRelay_indicator u).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ ?_)
  by_cases h : preisachRelay p.1 p.2 u <;> simp [h]

/-- For every $\mu \in L^2(\mathcal{T})$ and input history `u : List ℝ`, the Preisach integrand
is integrable on `preisachTriangle`. -/
theorem integrable_preisachRelay_mul
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * μ p)
      preisachTriangle :=
  (memLp_preisachRelay_indicator u).integrable_mul (Lp.memLp μ)

/-- Additivity of `Dynamics.preisachOperator` in the $L^2(\mathcal{T})$ weight $\mu$. -/
theorem preisachOperator_add
    (μ₁ μ₂ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) :
    preisachOperator (μ₁ + μ₂) u = preisachOperator μ₁ u + preisachOperator μ₂ u := by
  rw [preisachOperator_def, preisachOperator_def, preisachOperator_def]
  have hae : (fun p : ℝ × ℝ ↦ (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * (μ₁ + μ₂) p)
      =ᵐ[volume.restrict preisachTriangle]
      (fun p : ℝ × ℝ ↦
        (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * μ₁ p +
          (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * μ₂ p) := by
    filter_upwards [Lp.coeFn_add μ₁ μ₂] with p hp
    rw [hp, Pi.add_apply, mul_add]
  rw [integral_congr_ae hae]
  exact integral_add (integrable_preisachRelay_mul μ₁ u) (integrable_preisachRelay_mul μ₂ u)

/-- Scalar homogeneity of `Dynamics.preisachOperator` in the $L^2(\mathcal{T})$ weight $\mu$. -/
theorem preisachOperator_smul (c : ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) :
    preisachOperator (c • μ) u = c * preisachOperator μ u := by
  rw [preisachOperator_def, preisachOperator_def, ← integral_const_mul]
  have hae : (fun p : ℝ × ℝ ↦ (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * (c • μ) p)
      =ᵐ[volume.restrict preisachTriangle]
      (fun p : ℝ × ℝ ↦ c * ((if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) * μ p)) := by
    filter_upwards [Lp.coeFn_smul c μ] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul]
    ring
  exact integral_congr_ae hae

/-- Nonnegativity of `Dynamics.preisachOperator` for almost-everywhere nonnegative
$L^2(\mathcal{T})$ weights. -/
theorem preisachOperator_nonneg
    {μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)}
    (hμ : ∀ᵐ p ∂volume.restrict preisachTriangle, 0 ≤ μ p) (u : List ℝ) :
    0 ≤ preisachOperator μ u := by
  rw [preisachOperator_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hμ] with p hp
  have hind : 0 ≤ (if preisachRelay p.1 p.2 u then (1 : ℝ) else 0) := by
    by_cases h : preisachRelay p.1 p.2 u <;> simp [h]
  exact mul_nonneg hind hp

/-- Cauchy–Schwarz $L^2$-continuity bound for the Preisach operator:
$$|\mathcal{P}(\mu, u)| \le \frac{1}{\sqrt{2}} \|\mu\|_{L^2(\mathcal{T})}.$$ -/
theorem abs_preisachOperator_le
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) :
    |preisachOperator μ u| ≤ (1 / Real.sqrt 2) * ‖μ‖ := by
  let ν : Measure (ℝ × ℝ) := volume.restrict preisachTriangle
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using volume_preisachTriangle_ne_top.lt_top⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ if preisachRelay p.1 p.2 u then (1 : ℝ) else 0
  have hf_mem : MemLp f 2 ν := memLp_preisachRelay_indicator u
  let g : MeasureTheory.Lp ℝ 2 ν := hf_mem.toLp f
  have hg_coe : (g : ℝ × ℝ → ℝ) =ᵐ[ν] f := hf_mem.coeFn_toLp
  have hinner_eq : preisachOperator μ u = ⟪g, μ⟫_ℝ := by
    rw [preisachOperator_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_coe] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hp, mul_comm]
  have hg_sq : ‖g‖ ^ 2 ≤ 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae_sq :
        (fun p : ℝ × ℝ ↦ inner ℝ (g p) (g p)) =ᵐ[ν] (fun p : ℝ × ℝ ↦ f p * f p) := by
      filter_upwards [hg_coe] with p hp
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hp]
    rw [integral_congr_ae hae_sq]
    have hint_ff : Integrable (fun p : ℝ × ℝ ↦ f p * f p) ν := hf_mem.integrable_mul hf_mem
    have hle_one : ∀ p : ℝ × ℝ, f p * f p ≤ (1 : ℝ) := fun p ↦ by
      dsimp only [f]
      by_cases h : preisachRelay p.1 p.2 u <;> simp [h]
    have hmono := integral_mono hint_ff (integrable_const (1 : ℝ)) hle_one
    have hvol : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂ν = 1 / 2 := by
      simpa [ν, measureReal_def] using volume_real_preisachTriangle
    exact hmono.trans_eq hvol
  have hg_norm : ‖g‖ ≤ 1 / Real.sqrt 2 := by
    have hsqrt : ‖g‖ ≤ Real.sqrt (1 / 2) := Real.le_sqrt_of_sq_le hg_sq
    rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt
  rw [hinner_eq]
  exact (abs_real_inner_le_norm g μ).trans (mul_le_mul_of_nonneg_right hg_norm (norm_nonneg μ))

/-- Stuttering invariance of `Dynamics.preisachOperator`: repeating the last sample `x` leaves
the operator value unchanged. -/
theorem preisachOperator_stutter
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) (x : ℝ) :
    preisachOperator μ (u ++ [x, x]) = preisachOperator μ (u ++ [x]) := by
  simp_rw [preisachOperator_def, preisachRelay_stutter]

/-- Initial-zero invariance of `Dynamics.preisachOperator`: prepending `0` to `u` leaves the
integral over `preisachTriangle` unchanged since `0 ≤ β ≤ α` on `preisachTriangle`. -/
theorem preisachOperator_cons_zero
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) (u : List ℝ) :
    preisachOperator μ (0 :: u) = preisachOperator μ u := by
  rw [preisachOperator_def, preisachOperator_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with p hp
  rw [mem_preisachTriangle_iff] at hp
  rw [preisachRelay_cons_zero hp.1 hp.2.1 u]

end PreisachOperator

/-! ### 3. Non-vacuity hysteresis witnesses -/

section HysteresisWitnesses

/-- Concrete hysteresis witness on the upper branch: input `[1, 1/2]` leaves relay `(3/4, 1/4)` in
state `true`. -/
theorem preisachRelay_hysteresis_up :
    preisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) [1, 1 / 2] = true := by
  norm_num [preisachRelay, relayStepBool]

/-- Concrete hysteresis witness on the lower branch: input `[0, 1/2]` leaves relay `(3/4, 1/4)` in
state `false`. -/
theorem preisachRelay_hysteresis_down :
    preisachRelay (3 / 4 : ℝ) (1 / 4 : ℝ) [0, 1 / 2] = false := by
  norm_num [preisachRelay, relayStepBool]

/-- Non-vacuity hysteresis witness: there exist thresholds `(α, β) ∈ preisachTriangle` and two
input histories with identical final values that produce distinct relay outputs. -/
theorem exists_preisachRelay_hysteresis :
    ∃ α β : ℝ, (α, β) ∈ preisachTriangle ∧
      ∃ u₁ u₂ : List ℝ, u₁.getLast? = u₂.getLast? ∧
        preisachRelay α β u₁ ≠ preisachRelay α β u₂ := by
  refine ⟨3 / 4, 1 / 4, ?_, [1, 1 / 2], [0, 1 / 2], rfl, ?_⟩
  · rw [mem_preisachTriangle_iff]
    norm_num
  · rw [preisachRelay_hysteresis_up, preisachRelay_hysteresis_down]
    decide

/-- Non-vacuity witness for `Dynamics.preisachOperator`: there exist distinct weights
$\mu_1, \mu_2 \in L^2(\mathcal{T})$ and an input history $u$ on which `preisachOperator` takes
strictly different values. -/
theorem exists_preisachOperator_ne :
    ∃ μ₁ μ₂ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle),
      ∃ u : List ℝ, preisachOperator μ₁ u ≠ preisachOperator μ₂ u := by
  let ν : Measure (ℝ × ℝ) := volume.restrict preisachTriangle
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using volume_preisachTriangle_ne_top.lt_top⟩
  let hmem : MemLp (fun _ : ℝ × ℝ ↦ (1 : ℝ)) 2 ν := memLp_const 1
  let μ₁ : MeasureTheory.Lp ℝ 2 ν := hmem.toLp (fun _ : ℝ × ℝ ↦ (1 : ℝ))
  let μ₂ : MeasureTheory.Lp ℝ 2 ν := 0
  have hμ₁ : (μ₁ : ℝ × ℝ → ℝ) =ᵐ[ν] fun _ ↦ 1 := hmem.coeFn_toLp
  have hμ₂ : (μ₂ : ℝ × ℝ → ℝ) =ᵐ[ν] 0 := Lp.coeFn_zero ℝ 2 ν
  refine ⟨μ₁, μ₂, [2], ?_⟩
  have hzero : preisachOperator μ₂ [2] = 0 := by
    rw [preisachOperator_def]
    have hae : (fun p : ℝ × ℝ ↦ (if preisachRelay p.1 p.2 [2] then (1 : ℝ) else 0) * μ₂ p)
        =ᵐ[ν] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) := by
      filter_upwards [hμ₂] with p hp
      simp [hp]
    rw [integral_congr_ae hae, integral_zero]
  have hone : preisachOperator μ₁ [2] = 1 / 2 := by
    rw [preisachOperator_def]
    have htrig : ∀ᵐ p ∂ν,
        (if preisachRelay p.1 p.2 [2] then (1 : ℝ) else 0) * μ₁ p = 1 := by
      have hae_mem : ∀ᵐ p ∂ν, p ∈ preisachTriangle :=
        ae_restrict_mem measurableSet_preisachTriangle
      filter_upwards [hae_mem, hμ₁] with p hp hcoe
      rw [mem_preisachTriangle_iff] at hp
      have hgt : (2 : ℝ) > p.1 := by linarith
      have hrel : preisachRelay p.1 p.2 [2] = true := by
        simp [preisachRelay, relayStepBool, hgt]
      simp [hrel, hcoe]
    rw [integral_congr_ae htrig]
    simpa [ν, measureReal_def] using volume_real_preisachTriangle
  rw [hone, hzero]
  norm_num

end HysteresisWitnesses

end Dynamics

end
