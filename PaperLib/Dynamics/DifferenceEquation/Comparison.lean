module

public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison Functions: Class $\mathcal{L}$ and Sontag's Domination Lemma

This module develops textbook comparison-function theory on `[0, ∞)`, extending `ODE.IsClassK`,
`ODE.IsClassKInf`, and `ODE.IsClassKL` from `PaperLib.Analysis.ODE.ControlBarrier`:

1. **Class $\mathcal{L}$ functions (`ODE.IsClassL`)**: continuous, strictly decreasing functions
   $\sigma : \mathbb{R}_{\ge 0} \to \mathbb{R}$ tending to $0$ as $t \to +\infty$, with
   `_def`/`_iff` characterizations, positivity (`ODE.IsClassL.pos`), closure laws (positive scaling,
   addition, postcomposition with class-$\mathcal{K}$ functions), canonical witnesses
   (`exp (-c * t)`, `(t + 1)⁻¹`), and negative separation witness (`ODE.not_isClassL_const`).
2. **Sontag's $\mathcal{KL}$ domination lemma**: every Hahn–Khalil class-$\mathcal{KL}$ function
   $\beta : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ admits
   class-$\mathcal{K}_\infty$ functions $\theta_1, \theta_2$ satisfying
   $\beta(s, t) \le \theta_1(\theta_2(s) e^{-t})$ for all $s, t \ge 0$
   (`ODE.IsClassKL.exists_isClassKInf_exp_bound`), proved constructively via Sontag's 1998
   decomposition under standard Lean axioms.

## Main declarations

- `ODE.IsClassL`, `ODE.isClassL_def`, `ODE.isClassL_iff`, `ODE.IsClassL.pos`,
  `ODE.IsClassL.nonneg`, `ODE.IsClassL.const_mul`, `ODE.IsClassL.add`,
  `ODE.IsClassL.comp_isClassK`, `ODE.isClassL_exp_neg`, `ODE.isClassL_inv_add_one`,
  `ODE.not_isClassL_const`.
- `ODE.IsClassKL.exists_isClassKInf_exp_bound` (Sontag 1998, Proposition 7).

## References

* Assalé Adjé, *Extensions of $\mathcal{KL}$ and Lyapunov Functions for Discrete-time Dynamical
  System Peaks Analysis*, arXiv:2410.04896 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace ODE

/-! ## 1. Class $\mathcal{L}$ Comparison Functions -/

section ClassL

/-- Class $\mathcal{L}$: continuous on `[0, ∞)`, strictly decreasing on `[0, ∞)`, and converging
to `0` as `t → +∞`. -/
def IsClassL (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Ici 0) ∧ StrictAntiOn σ (Ici 0) ∧ Tendsto σ atTop (𝓝 0)

/-- Definitional equality expanding `ODE.IsClassL`. -/
theorem isClassL_def (σ : ℝ → ℝ) :
    IsClassL σ =
      (ContinuousOn σ (Ici 0) ∧ StrictAntiOn σ (Ici 0) ∧ Tendsto σ atTop (𝓝 0)) :=
  rfl

@[simp, grind =] theorem isClassL_iff {σ : ℝ → ℝ} :
    IsClassL σ ↔ ContinuousOn σ (Ici 0) ∧ StrictAntiOn σ (Ici 0) ∧ Tendsto σ atTop (𝓝 0) :=
  Iff.rfl

namespace IsClassL

variable {σ σ₁ σ₂ : ℝ → ℝ}

/-- Continuity on `[0, ∞)` for a class-$\mathcal{L}$ function. -/
theorem continuousOn (h : IsClassL σ) : ContinuousOn σ (Ici 0) := h.1

/-- Strict antitonicity on `[0, ∞)` for a class-$\mathcal{L}$ function. -/
theorem strictAntiOn (h : IsClassL σ) : StrictAntiOn σ (Ici 0) := h.2.1

/-- Antitonicity on `[0, ∞)` for a class-$\mathcal{L}$ function. -/
theorem antitoneOn (h : IsClassL σ) : AntitoneOn σ (Ici 0) := h.strictAntiOn.antitoneOn

/-- Convergence to `0` at `+∞` for a class-$\mathcal{L}$ function. -/
theorem tendsto_zero (h : IsClassL σ) : Tendsto σ atTop (𝓝 0) := h.2.2

/-- Every class-$\mathcal{L}$ function is strictly positive on `[0, ∞)`. -/
theorem pos (h : IsClassL σ) {t : ℝ} (ht : 0 ≤ t) : 0 < σ t := by
  have hle : (0 : ℝ) ≤ σ (t + 1) := le_of_tendsto h.tendsto_zero <|
    (eventually_ge_atTop (t + 1)).mono fun s hs ↦
      h.antitoneOn (show (0 : ℝ) ≤ t + 1 by linarith) (show (0 : ℝ) ≤ s by linarith) hs
  exact hle.trans_lt (h.strictAntiOn ht (show (0 : ℝ) ≤ t + 1 by linarith) (by linarith))

/-- Every class-$\mathcal{L}$ function is nonnegative on `[0, ∞)`. -/
theorem nonneg (h : IsClassL σ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ σ t := (h.pos ht).le

/-- Class $\mathcal{L}$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsClassL σ) {c : ℝ} (hc : 0 < c) : IsClassL (fun t ↦ c * σ t) :=
  ⟨continuousOn_const.mul h.continuousOn,
    fun _ ha _ hb hab ↦ mul_lt_mul_of_pos_left (h.strictAntiOn ha hb hab) hc,
    by simpa only [mul_zero] using h.tendsto_zero.const_mul c⟩

/-- Class $\mathcal{L}$ is closed under pointwise addition. -/
theorem add (h₁ : IsClassL σ₁) (h₂ : IsClassL σ₂) : IsClassL (fun t ↦ σ₁ t + σ₂ t) :=
  ⟨h₁.continuousOn.add h₂.continuousOn,
    fun _ ha _ hb hab ↦ add_lt_add (h₁.strictAntiOn ha hb hab) (h₂.strictAntiOn ha hb hab),
    by simpa only [add_zero] using h₁.tendsto_zero.add h₂.tendsto_zero⟩

/-- Postcomposition of a class-$\mathcal{L}$ function by a class-$\mathcal{K}$ function belongs to
class $\mathcal{L}$. -/
theorem comp_isClassK {γ : ℝ → ℝ} (hγ : IsClassK γ) (h : IsClassL σ) : IsClassL (γ ∘ σ) := by
  refine ⟨hγ.continuousOn.comp h.continuousOn (fun _ ht ↦ h.nonneg ht),
    fun _ ha _ hb hab ↦ hγ.strictMonoOn (h.nonneg hb) (h.nonneg ha) (h.strictAntiOn ha hb hab), ?_⟩
  have hlim : Tendsto σ atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h.tendsto_zero
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ h.nonneg ht)
  simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim

end IsClassL

/-- Exponential decay `t ↦ exp (-c * t)` (`0 < c`) belongs to class $\mathcal{L}$. -/
theorem isClassL_exp_neg {c : ℝ} (hc : 0 < c) : IsClassL (fun t : ℝ ↦ Real.exp (-c * t)) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun _ _ _ _ hab ↦ Real.exp_lt_exp.mpr (by nlinarith), ?_⟩
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)

/-- Reciprocal decay `t ↦ (t + 1)⁻¹` belongs to class $\mathcal{L}$. -/
theorem isClassL_inv_add_one : IsClassL (fun t : ℝ ↦ (t + 1)⁻¹) := by
  refine ⟨(continuousOn_id.add continuousOn_const).inv₀ fun x hx ↦ ?_,
    fun _ ha _ hb hab ↦ inv_strictAnti₀ (by linarith [mem_Ici.mp ha]) (by linarith), ?_⟩
  · change x + 1 ≠ 0; linarith [mem_Ici.mp hx]
  · exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- Negative witness: no constant function belongs to `ODE.IsClassL`. -/
theorem not_isClassL_const (c : ℝ) : ¬ IsClassL (fun _ : ℝ ↦ c) := fun h ↦
  lt_irrefl c (h.strictAntiOn le_rfl zero_le_one zero_lt_one)

end ClassL

/-! ## 2. Sontag's Class-$\mathcal{KL}$ Domination Lemma -/

section SontagLemma

/-- Auxiliary positive-argument smoothing of a nonnegative monotone function on `[0, ∞)` vanishing
at `0` from the right into an `ODE.IsClassKInf` majorant. -/
private theorem exists_isClassKInf_ge_of_monotoneOn {f : ℝ → ℝ}
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Ici 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hab ↦ (hf_mono.mono fun _ hx ↦ ha.trans (uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr.le) (hint hr.le (by linarith))).symm)
  have hα_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right f hr.ne' (a := (1 : ℝ)) (b := 2)
    have hadd := intervalIntegral.integral_comp_add_left
      (fun x ↦ f (x * r)) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd; rw [← hcomp, ← hadd]
  have hF_cont : ContinuousOn F (Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by linarith [mem_Ici.mp hx₀]
    have hint_u : MeasureTheory.IntegrableOn f (uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Icc 0 (x₀ + 1)) := by
      simpa [uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_u
    have hmem : Icc 0 (x₀ + 1) ∈ 𝓝[Ici 0] x₀ :=
      mem_nhdsWithin.mpr ⟨Iio (x₀ + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hα_bounds : ∀ {r : ℝ}, 0 < r → f r ≤ (F (2 * r) - F r) / r ∧
      (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi := hint hr.le (by linarith : r ≤ 2 * r)
    refine ⟨?_, ?_⟩
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := intervalIntegral.integral_mono_on (by linarith)
              intervalIntegrable_const hi fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
              intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
                fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · rw [hα0, hα_pos hlt]; linarith [(hf_nonneg r₂ hlt.le).trans (hα_bounds hlt).1]
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_avg hr₁_pos, hα_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1]) (by change 0 ≤ _; nlinarith [hb.1])
            (by nlinarith)
      have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1]) (by change 0 ≤ _; nlinarith [hs.1])
          (by nlinarith [hs.1])
      linarith
  have hα_cont : ContinuousOn α (Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, hα0]
      have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hr ↦ mul_pos two_pos (mem_Ioi.mp hr))
      have hf2 : Tendsto (fun r ↦ f (2 * r) + r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf_zero.comp h2).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hlim : Tendsto α (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hf_nonneg r hr0.le).trans (hα_bounds hr0).1])
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hα_bounds hr0).2]) hf2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [hα0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Ioi 0 ∈ 𝓝[Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [mem_Ioi.mp hx]
      have hcp : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      exact (hcp.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hα_pos hr)
        (hα_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  have hα_top : Tendsto α atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ ⟨max B 1, fun r hr ↦ by
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hr)
    rw [hα_pos hr0]; linarith [(hf_nonneg r hr0.le).trans (hα_bounds hr0).1, le_max_left B 1]⟩
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, hα_top⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr0
  · rw [hα0]
    exact ge_of_tendsto hf_zero (eventually_nhdsWithin_of_forall fun _ hs ↦
      hf_mono le_rfl (mem_Ioi.mp hs).le (mem_Ioi.mp hs).le)
  · rw [hα_pos hr0]; linarith [(hα_bounds hr0).1]

/-- **Sontag's class-$\mathcal{KL}$ domination lemma** (Sontag 1998): every
Hahn–Khalil class-$\mathcal{KL}$ function $\beta$ admits class-$\mathcal{K}_\infty$ functions
$\theta_1, \theta_2$ such that $\beta(s, t) \le \theta_1(\theta_2(s) e^{-t})$ for all
$s, t \ge 0$. -/
theorem IsClassKL.exists_isClassKInf_exp_bound {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β) :
    ∃ θ₁ θ₂ : ℝ → ℝ, IsClassKInf θ₁ ∧ IsClassKInf θ₂ ∧
      ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), β s t ≤ θ₁ (θ₂ s * Real.exp (-t)) := by
  classical
  have hex : ∀ n m : ℕ, ∃ T ≥ (0 : ℝ), β ((n : ℝ) + 1) T ≤ 1 / ((m : ℝ) + 1) := fun n m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨R, hR⟩ :=
      Metric.tendsto_atTop.mp (hβ.tendsto_right (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
        (1 / ((m : ℝ) + 1)) hpos
    refine ⟨max R 0, le_max_right R 0, ?_⟩
    have h1 := hR (max R 0) (le_max_left R 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (by positivity) (le_max_right R 0))] at h1
    exact h1.le
  choose Treq hTreq_nonneg hTreq_le using hex
  let baseM : ℕ → ℝ := fun n ↦
    (n : ℝ) + (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j ↦ Treq n j
  let M : ℕ → ℝ := Nat.rec (baseM 0) (fun k prev ↦ max (prev + 1) (baseM (k + 1)))
  have hM_ge_base : ∀ n, baseM n ≤ M n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hM_step : ∀ n, M n + 1 ≤ M (n + 1) := fun _ ↦ le_max_left _ _
  have hM_nonneg : ∀ n, 0 ≤ M n := fun n ↦ by
    have h0 : 0 ≤ Treq n 0 := hTreq_nonneg n 0
    have hsup : Treq n 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (Treq n) :=
      Finset.le_sup' (f := Treq n) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have h1 : (n : ℝ) + Treq n 0 ≤ baseM n := add_le_add le_rfl hsup
    linarith [Nat.cast_nonneg (α := ℝ) n, hM_ge_base n]
  have hM_ge_add_Treq : ∀ {n m : ℕ}, m ≤ n → (n : ℝ) + Treq n m ≤ M n := fun {n m} hmn ↦
    (add_le_add le_rfl (Finset.le_sup' (f := Treq n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))).trans (hM_ge_base n)
  let φ : ℝ → ℝ := fun s ↦
    let n := ⌊s⌋₊
    M n + (s - (n : ℝ)) * (M (n + 1) - M n)
  have hφ_eq_on : ∀ (n : ℕ) {s : ℝ}, (n : ℝ) ≤ s → s ≤ (n : ℝ) + 1 →
      φ s = M n + (s - (n : ℝ)) * (M (n + 1) - M n) := fun n s hns hsn1 ↦ by
    rcases eq_or_lt_of_le hsn1 with rfl | hlt
    · have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
        rw [← Nat.cast_add_one, Nat.floor_natCast]
      dsimp only [φ]; rw [hfl]; push_cast; ring
    · have hfl : ⌊s⌋₊ = n := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hns) |>.mpr ⟨hns, hlt⟩
      dsimp only [φ]; rw [hfl]
  have hφ_cont : ContinuousOn φ (Ici 0) := fun s₀ hs₀ ↦ by
    have hs₀0 : 0 ≤ s₀ := mem_Ici.mp hs₀
    let n := ⌊s₀⌋₊
    have hns₀ : (n : ℝ) ≤ s₀ := Nat.floor_le hs₀0
    have hs₀n1 : s₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one s₀
    have hright : ContinuousWithinAt φ (Icc (n : ℝ) ((n : ℝ) + 1)) s₀ := by
      have haff : Continuous (fun s : ℝ ↦ M n + (s - (n : ℝ)) * (M (n + 1) - M n)) := by
        fun_prop
      exact haff.continuousWithinAt.congr (fun s hs ↦ hφ_eq_on n hs.1 hs.2)
        (hφ_eq_on n hns₀ hs₀n1.le)
    rcases eq_or_lt_of_le hns₀ with hEq | hgt
    · rcases n with _ | k
      · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] s₀ := by
          have hs0 : s₀ = 0 := by simpa using hEq.symm
          rw [hs0]
          exact mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one,
            fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
        rw [Nat.cast_zero, zero_add] at hright
        exact hright.mono_of_mem_nhdsWithin hmem
      · have hs_eq : s₀ = (k : ℝ) + 1 := by simpa [Nat.cast_add_one] using hEq.symm
        have hleft : ContinuousWithinAt φ (Icc (k : ℝ) ((k : ℝ) + 1)) s₀ := by
          have haff : Continuous (fun s : ℝ ↦ M k + (s - (k : ℝ)) * (M (k + 1) - M k)) := by
            fun_prop
          exact haff.continuousWithinAt.congr (fun s hs ↦ hφ_eq_on k hs.1 hs.2)
            (hφ_eq_on k (by linarith) hs_eq.le)
        have hunion := hleft.union hright
        have hsub : Icc (k : ℝ) ((k : ℝ) + 2) ⊆
            Icc (k : ℝ) ((k : ℝ) + 1) ∪ Icc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := by
          intro x hx
          rcases le_total x ((k : ℝ) + 1) with hle | hge
          · exact Or.inl ⟨hx.1, hle⟩
          · exact Or.inr ⟨by push_cast; exact hge, by push_cast; linarith [hx.2]⟩
        have hmem : Icc (k : ℝ) ((k : ℝ) + 2) ∈ 𝓝[Ici 0] s₀ :=
          nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
        exact (hunion.mono hsub).mono_of_mem_nhdsWithin hmem
    · have hmem : Icc (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝[Ici 0] s₀ :=
        nhdsWithin_le_nhds (Icc_mem_nhds hgt hs₀n1)
      exact hright.mono_of_mem_nhdsWithin hmem
  have hφ_strict : StrictMonoOn φ (Ici 0) := by
    have hstep_mono : ∀ (n : ℕ) {a b : ℝ}, (n : ℝ) ≤ a → a < b → b ≤ (n : ℝ) + 1 → φ a < φ b :=
      fun n a b hna hab hbn1 ↦ by
        rw [hφ_eq_on n hna (hab.le.trans hbn1), hφ_eq_on n (hna.trans hab.le) hbn1]
        have hdiff : 0 < M (n + 1) - M n := by linarith [hM_step n]
        nlinarith
    have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun n ↦ by linarith [hM_step n]
    have hφ_nat : ∀ n : ℕ, φ (n : ℝ) = M n := fun n ↦ by
      rw [hφ_eq_on n le_rfl (by linarith)]; ring
    intro a ha b hb hab
    let na := ⌊a⌋₊; let nb := ⌊b⌋₊
    have hna_le : (na : ℝ) ≤ a := Nat.floor_le ha
    have ha_lt : a < (na : ℝ) + 1 := Nat.lt_floor_add_one a
    have hnb_le : (nb : ℝ) ≤ b := Nat.floor_le hb
    have hb_lt : b < (nb : ℝ) + 1 := Nat.lt_floor_add_one b
    have hnanb : na ≤ nb := Nat.floor_mono hab.le
    rcases eq_or_lt_of_le hnanb with hEq | hlt
    · exact hstep_mono na hna_le hab (hEq ▸ hb_lt.le)
    · have h1 : φ a < φ ((na + 1 : ℕ) : ℝ) :=
        hstep_mono na hna_le (by push_cast; exact ha_lt) (by push_cast; exact le_rfl)
      have h2 : φ ((na + 1 : ℕ) : ℝ) ≤ φ (nb : ℝ) := by
        rw [hφ_nat, hφ_nat]; exact hM_strict.monotone hlt
      have h3 : φ (nb : ℝ) ≤ φ b := by
        rcases eq_or_lt_of_le hnb_le with hEq' | hgt'
        · rw [hEq']
        · exact (hstep_mono nb le_rfl hgt' hb_lt.le).le
      exact lt_of_lt_of_le h1 (h2.trans h3)
  have hφ_nonneg : ∀ s, 0 ≤ s → 0 ≤ φ s := fun s hs ↦ by
    have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
    have hlt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
    rw [hφ_eq_on ⌊s⌋₊ hfl hlt.le]
    nlinarith [hM_nonneg ⌊s⌋₊, hM_step ⌊s⌋₊]
  have hφ_ge_M : ∀ s, 0 ≤ s → M ⌊s⌋₊ ≤ φ s := fun s hs ↦ by
    have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
    have hlt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
    rw [hφ_eq_on ⌊s⌋₊ hfl hlt.le]
    nlinarith [hM_step ⌊s⌋₊]
  let θ₂ : ℝ → ℝ := fun s ↦ s * Real.exp (φ s)
  have hθ₂ : IsClassKInf θ₂ := by
    refine ⟨⟨continuousOn_id.mul (Real.continuous_exp.comp_continuousOn hφ_cont), by simp [θ₂],
        fun a ha b hb hab ↦ ?_⟩, ?_⟩
    · dsimp only [θ₂]
      have hexp_lt : Real.exp (φ a) < Real.exp (φ b) :=
        Real.exp_lt_exp.mpr (hφ_strict ha hb hab)
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_mul]; exact mul_pos hab (Real.exp_pos _)
      · exact mul_lt_mul hab hexp_lt.le (Real.exp_pos _) (ha_pos.trans hab).le
    · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max B 0, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := (le_max_right B 0).trans hs
      have hge1 : 1 ≤ Real.exp (φ s) := Real.one_le_exp (hφ_nonneg s hs0)
      dsimp only [θ₂]
      nlinarith [le_max_left B 0]
  let S : ℝ → Set ℝ := fun r ↦ {y | ∃ s ≥ (0 : ℝ), ∃ t ≥ (0 : ℝ),
    θ₂ s * Real.exp (-t) ≤ r ∧ y = β s t}
  have hS_ne : ∀ {r : ℝ}, 0 ≤ r → (S r).Nonempty := fun {r} hr ↦
    ⟨0, 0, le_rfl, 0, le_rfl, by simp [θ₂, hr], (hβ.map_zero_left le_rfl).symm⟩
  have hS_bdd : ∀ {r : ℝ}, 0 ≤ r → BddAbove (S r) := fun {r} hr ↦ by
    let N : ℕ := ⌈Real.log (max r 1)⌉₊
    refine ⟨max 1 (β ((N : ℝ) + 1) 0), ?_⟩
    rintro _ ⟨s, hs, t, ht, hle, rfl⟩
    let n := ⌊s⌋₊
    by_cases hn : n < N
    · have hs_le : s ≤ (N : ℝ) + 1 := by
        have h1 : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
        have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.le
        linarith
      exact ((hβ.antitoneOn_right hs le_rfl ht ht).trans
        ((hβ.isClassK_left le_rfl).monotoneOn hs (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)
          hs_le)).trans (le_max_right _ _)
    · have hN_le : N ≤ n := Nat.le_of_not_lt hn
      by_cases hs1 : s < 1
      · exact ((hβ.antitoneOn_right hs le_rfl ht ht).trans
          ((hβ.isClassK_left le_rfl).monotoneOn hs (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) N]))).trans (le_max_right _ _)
      · have hs_ge1 : 1 ≤ s := le_of_not_gt hs1
        have hexp_le : Real.exp (M n - t) ≤ max r 1 := by
          calc Real.exp (M n - t) = Real.exp (M n) * Real.exp (-t) := by
                    rw [sub_eq_add_neg, Real.exp_add]
            _ ≤ Real.exp (φ s) * Real.exp (-t) :=
                    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hφ_ge_M s hs))
                      (Real.exp_pos _).le
            _ ≤ (s * Real.exp (φ s)) * Real.exp (-t) :=
                    mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos (φ s)])
                      (Real.exp_pos _).le
            _ ≤ r := hle
            _ ≤ max r 1 := le_max_left r 1
        have hsub_le : M n - t ≤ Real.log (max r 1) := by
          have := Real.log_le_log (Real.exp_pos _) hexp_le
          rwa [Real.log_exp] at this
        have hlog_le : Real.log (max r 1) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hN_le)
        have hT0_le : Treq n 0 ≤ t := by
          have := hM_ge_add_Treq (Nat.zero_le n)
          linarith
        have hs_le_n1 : s ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one s).le
        have hβ_le : β s t ≤ 1 / ((0 : ℕ) + 1 : ℝ) :=
          (((hβ.isClassK_left ht).monotoneOn hs (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
            hs_le_n1).trans
            (hβ.antitoneOn_right (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
              (hTreq_nonneg n 0) ht hT0_le)).trans
              (hTreq_le n 0)
        norm_num at hβ_le
        exact hβ_le.trans (le_max_left _ _)
  let η : ℝ → ℝ := fun r ↦ sSup (S r)
  have hη_nonneg : ∀ r, 0 ≤ r → 0 ≤ η r := fun r hr ↦ by
    have h0 : (0 : ℝ) ∈ S r := ⟨0, le_rfl, 0, le_rfl, by simp [θ₂, hr],
      (hβ.map_zero_left le_rfl).symm⟩
    exact le_csSup (hS_bdd hr) h0
  have hη_mono : MonotoneOn η (Ici 0) := fun r₁ hr₁ r₂ hr₂ h12 ↦
    csSup_le_csSup (hS_bdd hr₂) (hS_ne hr₁) fun y ⟨s, hs, t, ht, hle, hy⟩ ↦
      ⟨s, hs, t, ht, hle.trans h12, hy⟩
  have hη_zero : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    let Tfin : ℝ := (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun k ↦ Treq k m
    have hTfin_nonneg : 0 ≤ Tfin :=
      (hTreq_nonneg 0 m).trans (Finset.le_sup' (f := fun k ↦ Treq k m)
        (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := (hβ.isClassK_left le_rfl).exists_pos_forall_lt (half_pos hε)
    obtain ⟨R₁, hR₁⟩ :=
      Metric.tendsto_atTop.mp (hβ.tendsto_right zero_le_one) (ε / 2) (half_pos hε)
    let T₁ : ℝ := max R₁ 0
    have hT₁_nonneg : 0 ≤ T₁ := le_max_right R₁ 0
    let δ : ℝ := min (min (1 / 2) ((δ₁ / 2) ^ 2))
      (min (Real.exp (-Tfin) / 2) (Real.exp (-2 * T₁)))
    have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (Real.exp_pos _))
    refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hr_lt_δ : r < δ := by
      have h1 : |r - 0| < δ := by simpa [Real.dist_eq] using hdist
      rwa [sub_zero, abs_of_pos hr_pos] at h1
    have hη_le : η r ≤ ε / 2 := csSup_le (hS_ne hr_pos.le) fun y ⟨s, hs, t, ht, hle, hy⟩ ↦ by
      rw [hy]
      by_cases hs1 : s < 1
      · by_cases hs_sm : s < Real.sqrt r
        · have hsr_lt : Real.sqrt r < δ₁ := by
            have hr_sq : r < (δ₁ / 2) ^ 2 :=
              hr_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
            have hsq : Real.sqrt r < δ₁ / 2 := by
              rw [Real.sqrt_lt' (half_pos hδ₁)]; exact hr_sq
            linarith
          exact ((hβ.antitoneOn_right hs le_rfl ht ht).trans
            (hδ₁_lt s ⟨hs, hs_sm.trans hsr_lt⟩).le)
        · have hs_ge : Real.sqrt r ≤ s := le_of_not_gt hs_sm
          have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
          have h1e : 1 ≤ Real.exp (φ s) := Real.one_le_exp (hφ_nonneg s hs)
          have hsq_exp : Real.sqrt r * Real.exp (-t) ≤ r := by
            have h1 : Real.sqrt r ≤ θ₂ s := by dsimp only [θ₂]; nlinarith
            exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hle
          have hexp_le_sq : Real.exp (-t) ≤ Real.sqrt r := by
            have hmul : Real.sqrt r * Real.exp (-t) ≤ Real.sqrt r * Real.sqrt r := by
              rwa [Real.mul_self_sqrt hr_pos.le]
            exact le_of_mul_le_mul_left hmul hsq_pos
          have hsq_le_T1 : Real.sqrt r ≤ Real.exp (-T₁) := by
            have hr_le : r ≤ Real.exp (-2 * T₁) :=
              hr_lt_δ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
            calc Real.sqrt r ≤ Real.sqrt (Real.exp (-2 * T₁)) := Real.sqrt_le_sqrt hr_le
              _ = Real.exp (-T₁) := by
                    rw [← Real.exp_half]; congr 1; ring
          have ht_ge_T1 : T₁ ≤ t := by
            have := Real.exp_le_exp.mp (hexp_le_sq.trans hsq_le_T1)
            linarith
          have hβ1 : β 1 t < ε / 2 := by
            have hR := hR₁ t ((le_max_left R₁ 0).trans ht_ge_T1)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg zero_le_one ht)] at hR
          exact (((hβ.isClassK_left ht).monotoneOn hs zero_le_one hs1.le).trans hβ1.le)
      · have hs_ge1 : 1 ≤ s := le_of_not_gt hs1
        let n := ⌊s⌋₊
        have hexp_le : Real.exp (M n - t) ≤ r := by
          calc Real.exp (M n - t) = Real.exp (M n) * Real.exp (-t) := by
                    rw [sub_eq_add_neg, Real.exp_add]
            _ ≤ Real.exp (φ s) * Real.exp (-t) :=
                    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hφ_ge_M s hs))
                      (Real.exp_pos _).le
            _ ≤ (s * Real.exp (φ s)) * Real.exp (-t) :=
                    mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos (φ s)])
                      (Real.exp_pos _).le
            _ ≤ r := hle
        have hr_le_exp : r ≤ Real.exp (-Tfin) := by
          have h1 : r < Real.exp (-Tfin) / 2 :=
            hr_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          linarith [Real.exp_pos (-Tfin)]
        have hMn_sub : M n - t ≤ -Tfin := Real.exp_le_exp.mp (hexp_le.trans hr_le_exp)
        have hTreq_le_t : Treq n m ≤ t := by
          by_cases hmn : m ≤ n
          · have h1 := hM_ge_add_Treq hmn
            linarith [Nat.cast_nonneg (α := ℝ) n]
          · have hnm : n < m := Nat.lt_of_not_ge hmn
            have hTnm_le : Treq n m ≤ Tfin :=
              Finset.le_sup' (f := fun k ↦ Treq k m) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hnm))
            linarith [hM_nonneg n]
        have hs_le_n1 : s ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one s).le
        have hβ_le : β s t ≤ 1 / ((m : ℝ) + 1) :=
          (((hβ.isClassK_left ht).monotoneOn hs (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
            hs_le_n1).trans
            (hβ.antitoneOn_right (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
              (hTreq_nonneg n m) ht hTreq_le_t)).trans
              (hTreq_le n m)
        exact hβ_le.trans hm.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nonneg r hr_pos.le)]
    linarith
  obtain ⟨θ₁, hθ₁, hη_le_θ₁⟩ := exists_isClassKInf_ge_of_monotoneOn hη_nonneg hη_mono hη_zero
  refine ⟨θ₁, θ₂, hθ₁, hθ₂, fun s hs t ht ↦ ?_⟩
  have hr : 0 ≤ θ₂ s * Real.exp (-t) := mul_nonneg (hθ₂.isClassK.nonneg hs) (Real.exp_pos _).le
  have hmem : β s t ∈ S (θ₂ s * Real.exp (-t)) := ⟨s, hs, t, ht, le_rfl, rfl⟩
  exact (le_csSup (hS_bdd hr) hmem).trans (hη_le_θ₁ _ hr)

end SontagLemma

end ODE
