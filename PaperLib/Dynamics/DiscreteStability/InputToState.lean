module

public import PaperLib.Dynamics.HybridSystem.Stability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison Functions and Regional Discrete-Time Input-to-State Stability

Reusable infrastructure for discrete-time uncertain dynamical systems, comparison functions,
and regional Input-to-State Stability (ISS):

1. **Strict class $\mathcal{KL}$ functions (`Dynamics.IsStrictClassKL`)**:
   comparison functions $\beta : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to
   \mathbb{R}_{\ge 0}$ that belong to `ODE.IsClassK` in their first argument for every $t \ge 0$,
   are strictly antitone on $[0, \infty)$ in their second argument for every $r > 0$, and converge
   to $0$ as $t \to +\infty$ for every $r \ge 0$, with `_def`/`_iff`, projection lemmas,
   coercion, closure laws (`const_mul`, `comp_left`, `comp_outer`), and exponential-decay
   witnesses (`Dynamics.isStrictClassKL_mul_exp`).
2. **Upper $\mathcal{K}_\infty$ domination on compact neighborhoods of $0$
   (`Dynamics.exists_isClassKInf_ge_of_continuousOn_compact`)**:
   every continuous nonnegative function $V : \mathbb{X} \to \mathbb{R}$ vanishing at
   $0 \in \mathrm{int}(\mathbb{X})$ on a compact set $\mathbb{X}$ is dominated by
   $\sigma_2(\|x\|)$ for some $\sigma_2 \in \mathcal{K}_\infty$, proved via radial supremum
   envelopes and integral smoothing (`Dynamics.exists_isClassKInf_ge`).
3. **Uncertain discrete-time trajectories, robust positive invariance, and regional ISS
   (`Dynamics.discreteTraj`, `Dynamics.disturbSupNorm`, `Dynamics.IsRobustPosInvariant`,
   `Dynamics.IsRegionalISS`, `Dynamics.IsRegionalISSLyapunov`)**:
   iterated trajectories $x_{k+1} = f(x_k, w_k, \delta_k)$, finite-horizon disturbance supremum
   norms $\max_{0 \le i < k} \|w_i\|$, robust positive invariance on $\mathbb{X} \times \mathbb{W}
   \times \mathbb{P}$, regional ISS, and regional ISS-Lyapunov certificates.
4. **Regional ISS from regional ISS-Lyapunov functions
   (`Dynamics.isRegionalISS_of_isRegionalISSLyapunov`)**:
   construction of a contraction-rate dissipation envelope, invariant sublevel threshold, and
   continuous-time strict class-$\mathcal{KL}$ decay bound from any regional ISS-Lyapunov
   certificate, plus a continuous-candidate corollary
   (`Dynamics.isRegionalISSLyapunov_of_continuousOn`).
5. **Planar `EuclideanSpace ℝ (Fin 2)` non-vacuity and sharpness witnesses
   (`Dynamics.exists_isRegionalISS_witness_fin2`,
   `Dynamics.exists_not_isRegionalISS_of_not_rpi_fin2`,
   `Dynamics.exists_not_isRegionalISS_of_zero_not_interior_fin2`)**:
   active uncertain planar ISS system and sharpness counterexamples showing necessity of robust
   positive invariance and $0 \in \mathrm{int}(\mathbb{X})$.

## Main declarations

* `Dynamics.IsStrictClassKL`, `Dynamics.isStrictClassKL_def`, `Dynamics.isStrictClassKL_iff`,
  `Dynamics.IsStrictClassKL.isClassK_left`, `Dynamics.IsStrictClassKL.strictAntiOn_right`,
  `Dynamics.IsStrictClassKL.antitoneOn_right`, `Dynamics.IsStrictClassKL.tendsto_right`,
  `Dynamics.IsStrictClassKL.map_zero_left`, `Dynamics.IsStrictClassKL.nonneg`,
  `Dynamics.IsStrictClassKL.pos`, `Dynamics.IsStrictClassKL.isClassKL`,
  `Dynamics.IsStrictClassKL.const_mul`, `Dynamics.IsStrictClassKL.comp_left`,
  `Dynamics.IsStrictClassKL.comp_outer`, `Dynamics.IsStrictClassKL.add`,
  `Dynamics.isStrictClassKL_mul_exp`.
* `Dynamics.exists_isClassKInf_ge`, `Dynamics.exists_isClassKInf_ge_of_continuousOn_compact`.
* `Dynamics.discreteTraj`, `Dynamics.discreteTraj_def`, `Dynamics.discreteTraj_zero`,
  `Dynamics.discreteTraj_succ`, `Dynamics.discreteTraj_add`.
* `Dynamics.disturbSupNorm`, `Dynamics.disturbSupNorm_def`, `Dynamics.disturbSupNorm_zero`,
  `Dynamics.disturbSupNorm_nonneg`, `Dynamics.norm_apply_le_disturbSupNorm`,
  `Dynamics.disturbSupNorm_le_of_forall`, `Dynamics.disturbSupNorm_mono`.
* `Dynamics.IsRobustPosInvariant`, `Dynamics.isRobustPosInvariant_def`,
  `Dynamics.isRobustPosInvariant_iff`, `Dynamics.IsRobustPosInvariant.discreteTraj_mem`.
* `Dynamics.IsRegionalISS`, `Dynamics.isRegionalISS_def`, `Dynamics.isRegionalISS_iff`,
  `Dynamics.IsRegionalISSLyapunov`, `Dynamics.isRegionalISSLyapunov_def`,
  `Dynamics.isRegionalISSLyapunov_iff`.
* `Dynamics.isRegionalISS_of_isRegionalISSLyapunov`,
  `Dynamics.isRegionalISSLyapunov_of_continuousOn`.
* `Dynamics.exists_isRegionalISS_witness_fin2`,
  `Dynamics.exists_not_isRegionalISS_of_not_rpi_fin2`,
  `Dynamics.exists_not_isRegionalISS_of_zero_not_interior_fin2`.

## References

* Anilkumar Parsi, Marcell Bartos, Amber Srivastava, Sebastien Gros, Roy S. Smith, *Once upon a
  time step: A closed-loop approach to robust MPC design*, arXiv:2303.11021 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Dynamics

/-! ### Section 1: Strict class $\mathcal{KL}$ comparison functions -/

section StrictClassKL

/-- Strict class $\mathcal{KL}$ comparison functions: `β : ℝ → ℝ → ℝ` belongs to `ODE.IsClassK`
in its first argument for every `t ≥ 0`, is strictly antitone on `[0, ∞)` in its second argument
for every `r > 0`, and tends to `0` as `t → +∞` for every `r ≥ 0`. -/
def IsStrictClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ODE.IsClassK (fun r ↦ β r t)) ∧
    (∀ r, 0 < r → StrictAntiOn (fun t ↦ β r t) (Set.Ici 0)) ∧
    (∀ r, 0 ≤ r → Filter.Tendsto (fun t ↦ β r t) Filter.atTop (𝓝 0))

/-- Definitional equality for `Dynamics.IsStrictClassKL`. -/
lemma isStrictClassKL_def (β : ℝ → ℝ → ℝ) :
    IsStrictClassKL β =
      ((∀ t, 0 ≤ t → ODE.IsClassK (fun r ↦ β r t)) ∧
        (∀ r, 0 < r → StrictAntiOn (fun t ↦ β r t) (Set.Ici 0)) ∧
        (∀ r, 0 ≤ r → Filter.Tendsto (fun t ↦ β r t) Filter.atTop (𝓝 0))) := rfl

/-- Characterization of `Dynamics.IsStrictClassKL`. -/
@[simp, grind =] lemma isStrictClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsStrictClassKL β ↔
      (∀ t, 0 ≤ t → ODE.IsClassK (fun r ↦ β r t)) ∧
        (∀ r, 0 < r → StrictAntiOn (fun t ↦ β r t) (Set.Ici 0)) ∧
        (∀ r, 0 ≤ r → Filter.Tendsto (fun t ↦ β r t) Filter.atTop (𝓝 0)) := Iff.rfl

namespace IsStrictClassKL

variable {β : ℝ → ℝ → ℝ}

/-- Spatial class-$\mathcal{K}$ projection for `Dynamics.IsStrictClassKL`. -/
lemma isClassK_left (h : IsStrictClassKL β) {t : ℝ} (ht : 0 ≤ t) :
    ODE.IsClassK (fun r ↦ β r t) := h.1 t ht

/-- Strict temporal antitonicity projection for `Dynamics.IsStrictClassKL`. -/
lemma strictAntiOn_right (h : IsStrictClassKL β) {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun t ↦ β r t) (Set.Ici 0) := h.2.1 r hr

/-- Temporal antitonicity on `[0, ∞)` for all `r ≥ 0`. -/
lemma antitoneOn_right (h : IsStrictClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun t ↦ β r t) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · intro t₁ ht₁ t₂ ht₂ _
    change β 0 t₂ ≤ β 0 t₁
    rw [(h.isClassK_left ht₁).map_zero, (h.isClassK_left ht₂).map_zero]
  · exact (h.strictAntiOn_right hr_pos).antitoneOn

/-- Asymptotic decay projection for `Dynamics.IsStrictClassKL`. -/
lemma tendsto_right (h : IsStrictClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun t ↦ β r t) Filter.atTop (𝓝 0) := h.2.2 r hr

/-- Vanishing at `r = 0` for all `t ≥ 0`. -/
lemma map_zero_left (h : IsStrictClassKL β) {t : ℝ} (ht : 0 ≤ t) : β 0 t = 0 :=
  (h.isClassK_left ht).map_zero

/-- Nonnegativity on `[0, ∞) × [0, ∞)`. -/
lemma nonneg (h : IsStrictClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ β r t :=
  (h.isClassK_left ht).nonneg hr

/-- Strict positivity on `(0, ∞) × [0, ∞)`. -/
lemma pos (h : IsStrictClassKL β) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 < β r t :=
  (h.isClassK_left ht).pos hr

/-- Every strict class-$\mathcal{KL}$ function is an `ODE.IsClassKL` function. -/
lemma isClassKL (h : IsStrictClassKL β) : ODE.IsClassKL β :=
  ⟨h.1, fun _ hr ↦ ⟨h.antitoneOn_right hr, h.tendsto_right hr⟩⟩

/-- Closure of `Dynamics.IsStrictClassKL` under positive scalar multiplication. -/
lemma const_mul (h : IsStrictClassKL β) {c : ℝ} (hc : 0 < c) :
    IsStrictClassKL (fun r t ↦ c * β r t) :=
  ⟨fun _ ht ↦ (h.isClassK_left ht).const_mul hc,
    fun _ hr _ ha _ hb hab ↦ mul_lt_mul_of_pos_left (h.strictAntiOn_right hr ha hb hab) hc,
    fun _ hr ↦ by simpa only [mul_zero] using (h.tendsto_right hr).const_mul c⟩

/-- Closure of `Dynamics.IsStrictClassKL` under spatial precomposition by `ODE.IsClassK`. -/
lemma comp_left (h : IsStrictClassKL β) {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) :
    IsStrictClassKL (fun r t ↦ β (γ r) t) :=
  ⟨fun _ ht ↦ (h.isClassK_left ht).comp hγ,
    fun _ hr ↦ h.strictAntiOn_right (hγ.pos hr),
    fun _ hr ↦ h.tendsto_right (hγ.nonneg hr)⟩

/-- Closure of `Dynamics.IsStrictClassKL` under outer postcomposition by `ODE.IsClassK`. -/
lemma comp_outer {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) (h : IsStrictClassKL β) :
    IsStrictClassKL (fun r t ↦ γ (β r t)) :=
  ⟨fun _ ht ↦ hγ.comp (h.isClassK_left ht),
    fun _ hr _ ht₁ _ ht₂ hlt ↦ hγ.strictMonoOn (h.nonneg hr.le ht₂) (h.nonneg hr.le ht₁)
      (h.strictAntiOn_right hr ht₁ ht₂ hlt),
    fun _ hr ↦ (h.isClassKL.comp_outer hγ).tendsto_right hr⟩

/-- Closure of `Dynamics.IsStrictClassKL` under pointwise addition. -/
lemma add {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : IsStrictClassKL β₁) (h₂ : IsStrictClassKL β₂) :
    IsStrictClassKL (fun r t ↦ β₁ r t + β₂ r t) :=
  ⟨fun _ ht ↦ (h₁.isClassK_left ht).add (h₂.isClassK_left ht),
    fun _ hr _ ha _ hb hab ↦
      add_lt_add (h₁.strictAntiOn_right hr ha hb hab) (h₂.strictAntiOn_right hr ha hb hab),
    fun _ hr ↦ by simpa only [add_zero] using (h₁.tendsto_right hr).add (h₂.tendsto_right hr)⟩

end IsStrictClassKL

/-- Exponentially damped linear gains `(r, t) ↦ C * r * Real.exp (-c * t)` (`0 < C`, `0 < c`)
belong to `Dynamics.IsStrictClassKL`. -/
theorem isStrictClassKL_mul_exp {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    IsStrictClassKL (fun r t ↦ C * r * Real.exp (-c * t)) := by
  have hKL := ODE.isClassKL_mul_exp hC hc
  refine ⟨fun _ ht ↦ hKL.isClassK_left ht, fun r hr _ _ _ _ hlt ↦ ?_,
    fun _ hr ↦ hKL.tendsto_right hr⟩
  exact mul_lt_mul_of_pos_left (Real.exp_strictMono (by nlinarith)) (mul_pos hC hr)

end StrictClassKL

/-! ### Section 2: Upper $\mathcal{K}_\infty$ domination on compact neighborhoods of $0$ -/

section UpperClassKInf

/-- Every nonnegative monotone function `f` on `[0, ∞)` with `lim_{r → 0^+} f r = 0` is
dominated on `[0, ∞)` by an `ODE.IsClassKInf` function. -/
theorem exists_isClassKInf_ge {f : ℝ → ℝ} (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_zero : Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hab ↦ (hf_mono.mono fun _ hx ↦ ha.trans (Set.uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr.le) (hint hr.le (by linarith))).symm)
  have hα_eq_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right f hr.ne' (a := (1 : ℝ)) (b := 2)
    have hadd := intervalIntegral.integral_comp_add_left
      (fun x ↦ f (x * r)) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd; rw [← hcomp, ← hadd]
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : MeasureTheory.IntegrableOn f (Set.uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (Set.uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Set.Icc 0 (x₀ + 1)) := by
      simpa [Set.uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩)
  have hα_pos_bounds : ∀ {r : ℝ}, 0 < r → f r ≤ (F (2 * r) - F r) / r ∧
      (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi : IntervalIntegrable f MeasureTheory.volume r (2 * r) := hint hr.le (by linarith)
    refine ⟨?_, ?_⟩
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const hi fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
            intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · rw [hα0, hα_pos hlt]; linarith [(hf_nonneg r₂ hlt.le).trans (hα_pos_bounds hlt).1]
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_eq_avg hr₁_pos, hα_eq_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (Set.uIcc 0 1) :=
        fun r _ a ha b hb hab ↦ by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      linarith [intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1])
          (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])]
  have hα_cont : ContinuousOn α (Set.Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [Metric.continuousWithinAt_iff, hα0]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_zero (ε / 2) (half_pos hε)
      refine ⟨min (δ₁ / 2) (ε / 2), lt_min (half_pos hδ₁) (half_pos hε), fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le (hr : 0 ≤ r) with rfl | hr_pos
      · simpa [hα0] using hε
      · have hr_lt : r < min (δ₁ / 2) (ε / 2) := by
          simpa [Real.dist_eq, abs_of_pos hr_pos] using hdist
        have h2r_dist : dist (2 * r) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith [min_le_left (δ₁ / 2) (ε / 2)]
        have hf2r : f (2 * r) < ε / 2 := by
          have h1 := hball (by change 0 < 2 * r; linarith) h2r_dist
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg _ (by linarith))] at h1
        have hα_nn : 0 ≤ α r := by
          rw [hα_pos hr_pos]; linarith [(hf_nonneg r hr_pos.le).trans (hα_pos_bounds hr_pos).1]
        have hα_lt : α r < ε := by
          rw [hα_pos hr_pos]; linarith [(hα_pos_bounds hr_pos).2, min_le_right (δ₁ / 2) (ε / 2)]
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hα_nn]
    · have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Set.Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [Set.mem_Ioi.mp hx]
      have hcont_pos : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Set.Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Set.Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      exact (hcont_pos.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hα_pos hr)
        (hα_pos hr₀_pos)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos))
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, Filter.tendsto_atTop_atTop.mpr fun B ↦
    ⟨max B 1, fun r hr ↦ ?_⟩⟩, fun r hr ↦ ?_⟩
  · have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hr)
    rw [hα_pos hr0]
    linarith [(hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1, le_max_left B 1]
  · rcases eq_or_lt_of_le hr with rfl | hr0
    · rw [hα0]
      exact ge_of_tendsto hf_zero (eventually_nhdsWithin_of_forall fun _ hs ↦
        hf_mono le_rfl (Set.mem_Ioi.mp hs).le (Set.mem_Ioi.mp hs).le)
    · rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).1]

/-- Any continuous nonnegative function `V : E → ℝ` vanishing at `0 ∈ interior 𝕏` on a compact
set `𝕏` is bounded above on `𝕏` by `σ₂ ‖x‖` for an `ODE.IsClassKInf` function `σ₂`. -/
theorem exists_isClassKInf_ge_of_continuousOn_compact {E : Type*} [NormedAddCommGroup E]
    {𝕏 : Set E} (h𝕏 : IsCompact 𝕏) (h0 : (0 : E) ∈ interior 𝕏) {V : E → ℝ}
    (hV_cont : ContinuousOn V 𝕏) (hV0 : V 0 = 0) (hV_nonneg : ∀ x ∈ 𝕏, 0 ≤ V x) :
    ∃ σ₂ : ℝ → ℝ, ODE.IsClassKInf σ₂ ∧ ∀ x ∈ 𝕏, V x ≤ σ₂ ‖x‖ := by
  classical
  obtain ⟨xmax, hxmax, hmax⟩ := h𝕏.exists_isMaxOn ⟨0, interior_subset h0⟩ hV_cont
  let S : ℝ → Set ℝ := fun r ↦ insert 0 (V '' (𝕏 ∩ Metric.closedBall 0 r))
  let M : ℝ → ℝ := fun r ↦ sSup (S r)
  have hS_ne : ∀ r, (S r).Nonempty := fun r ↦ ⟨0, Set.mem_insert 0 _⟩
  have hS_bdd : ∀ r, BddAbove (S r) := fun r ↦ ⟨V xmax, fun y hy ↦ by
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨x, hx, rfl⟩
    · exact hV_nonneg xmax hxmax
    · exact hmax hx.1⟩
  have hM_nonneg : ∀ r, 0 ≤ r → 0 ≤ M r := fun r _ ↦ le_csSup (hS_bdd r) (Set.mem_insert 0 _)
  have hM_mono : MonotoneOn M (Set.Ici 0) := fun r₁ _ r₂ _ hrr ↦
    csSup_le_csSup (hS_bdd r₂) (hS_ne r₁) (Set.insert_subset_insert
      (Set.image_mono (Set.inter_subset_inter_right 𝕏 (Metric.closedBall_subset_closedBall hrr))))
  have hM_zero : Filter.Tendsto M (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hV_cont.continuousAt (mem_interior_iff_mem_nhds.mp h0)) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    have hr_lt : r < δ := by simpa [Real.dist_eq, abs_of_pos hr_pos] using hdist
    have hM_le : M r ≤ ε / 2 := csSup_le (hS_ne r) fun y hy ↦ by
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨x, hx, rfl⟩
      · exact (half_pos hε).le
      · have hVx_lt := hball ((Metric.mem_closedBall.mp hx.2).trans_lt hr_lt)
        rw [hV0, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nonneg x hx.1)] at hVx_lt
        exact hVx_lt.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nonneg r hr_pos.le)]
    linarith
  obtain ⟨σ₂, hσ₂, hσ₂_ge⟩ := exists_isClassKInf_ge hM_nonneg hM_mono hM_zero
  exact ⟨σ₂, hσ₂, fun x hx ↦ (le_csSup (hS_bdd ‖x‖) (Set.mem_insert_of_mem 0
    ⟨x, ⟨hx, Metric.mem_closedBall.mpr (by rw [dist_zero_right])⟩, rfl⟩)).trans
    (hσ₂_ge ‖x‖ (norm_nonneg x))⟩

end UpperClassKInf

/-! ### Section 3: Discrete-time uncertain trajectories and regional ISS definitions -/

section RegionalISSDefinitions

/-- Discrete-time uncertain system trajectory generated by `step : X → W → Δ → X` from initial
state `x₀`, disturbance sequence `w : ℕ → W`, and parameter sequence `δ : ℕ → Δ`. -/
def discreteTraj {X W Δ : Type*} (step : X → W → Δ → X) (x₀ : X) (w : ℕ → W) (δ : ℕ → Δ) :
    ℕ → X
  | 0 => x₀
  | k + 1 => step (discreteTraj step x₀ w δ k) (w k) (δ k)

/-- Definitional equality for `Dynamics.discreteTraj`. -/
lemma discreteTraj_def {X W Δ : Type*} (step : X → W → Δ → X) (x₀ : X) (w : ℕ → W) (δ : ℕ → Δ) :
    discreteTraj step x₀ w δ = Nat.rec x₀ (fun m xm ↦ step xm (w m) (δ m)) := by
  ext k; induction k with
  | zero => rfl
  | succ k ih => rw [discreteTraj, ih]

/-- Initial value of `Dynamics.discreteTraj`. -/
@[simp, grind =] lemma discreteTraj_zero {X W Δ : Type*} (step : X → W → Δ → X) (x₀ : X)
    (w : ℕ → W) (δ : ℕ → Δ) : discreteTraj step x₀ w δ 0 = x₀ := rfl

/-- One-step recurrence for `Dynamics.discreteTraj`. -/
@[simp, grind =] lemma discreteTraj_succ {X W Δ : Type*} (step : X → W → Δ → X) (x₀ : X)
    (w : ℕ → W) (δ : ℕ → Δ) (k : ℕ) :
    discreteTraj step x₀ w δ (k + 1) = step (discreteTraj step x₀ w δ k) (w k) (δ k) := rfl

/-- Semigroup shift identity for `Dynamics.discreteTraj`. -/
lemma discreteTraj_add {X W Δ : Type*} (step : X → W → Δ → X) (x₀ : X) (w : ℕ → W)
    (δ : ℕ → Δ) (m n : ℕ) :
    discreteTraj step x₀ w δ (m + n) =
      discreteTraj step (discreteTraj step x₀ w δ m) (fun k ↦ w (m + k)) (fun k ↦ δ (m + k)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, discreteTraj_succ, discreteTraj_succ, ih]

/-- Finite-horizon supremum norm `sup_{i < k} ‖w i‖` of a disturbance sequence `w : ℕ → W`,
returning `0` at horizon `k = 0`. -/
def disturbSupNorm {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ fun i : Fin k ↦ ‖w i‖

/-- Definitional equality for `Dynamics.disturbSupNorm`. -/
lemma disturbSupNorm_def {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    disturbSupNorm w k =
      if hk : k = 0 then 0
      else Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
        fun i : Fin k ↦ ‖w i‖ := rfl

/-- At horizon `0`, `Dynamics.disturbSupNorm` equals `0`. -/
@[simp, grind =] lemma disturbSupNorm_zero {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    disturbSupNorm w 0 = 0 := by
  simp [disturbSupNorm_def]

/-- `Dynamics.disturbSupNorm` is everywhere nonnegative. -/
lemma disturbSupNorm_nonneg {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    0 ≤ disturbSupNorm w k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [disturbSupNorm_def, hk, ↓reduceDIte]
    exact (norm_nonneg (w 0)).trans
      (Finset.le_sup' (fun i : Fin k ↦ ‖w i‖) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hk⟩))

/-- Every disturbance sample `w i` with `i < k` satisfies `‖w i‖ ≤ disturbSupNorm w k`. -/
lemma norm_apply_le_disturbSupNorm {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W)
    {i k : ℕ} (hik : i < k) : ‖w i‖ ≤ disturbSupNorm w k := by
  have hk : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) hik)
  simp only [disturbSupNorm_def, hk, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin k ↦ ‖w j‖) (Finset.mem_univ ⟨i, hik⟩)

/-- Uniform upper bound criterion for `Dynamics.disturbSupNorm`. -/
lemma disturbSupNorm_le_of_forall {W : Type*} [SeminormedAddCommGroup W] {w : ℕ → W}
    {k : ℕ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i < k, ‖w i‖ ≤ B) :
    disturbSupNorm w k ≤ B := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hB
  · simp only [disturbSupNorm_def, hk, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun i _ ↦ hw i.val i.isLt

/-- Monotonicity of `Dynamics.disturbSupNorm` in the horizon `k`. -/
lemma disturbSupNorm_mono {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    Monotone (disturbSupNorm w) := fun _ _ hmk ↦
  disturbSupNorm_le_of_forall (disturbSupNorm_nonneg w _) fun _ him ↦
    norm_apply_le_disturbSupNorm w (lt_of_lt_of_le him hmk)

/-- Robust positive invariance of `𝕏` under `step` with disturbances in `𝕎` and parameters in
`ℙ`: `step x w δ ∈ 𝕏` for all `x ∈ 𝕏`, `w ∈ 𝕎`, and `δ ∈ ℙ`. -/
def IsRobustPosInvariant {X W Δ : Type*} (step : X → W → Δ → X) (𝕏 : Set X) (𝕎 : Set W)
    (ℙ : Set Δ) : Prop :=
  ∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, step x w δ ∈ 𝕏

/-- Definitional equality for `Dynamics.IsRobustPosInvariant`. -/
lemma isRobustPosInvariant_def {X W Δ : Type*} (step : X → W → Δ → X) (𝕏 : Set X) (𝕎 : Set W)
    (ℙ : Set Δ) :
    IsRobustPosInvariant step 𝕏 𝕎 ℙ = (∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, step x w δ ∈ 𝕏) := rfl

/-- Characterization of `Dynamics.IsRobustPosInvariant`. -/
@[simp, grind =] lemma isRobustPosInvariant_iff {X W Δ : Type*} (step : X → W → Δ → X)
    (𝕏 : Set X) (𝕎 : Set W) (ℙ : Set Δ) :
    IsRobustPosInvariant step 𝕏 𝕎 ℙ ↔ ∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, step x w δ ∈ 𝕏 := Iff.rfl

/-- Every uncertain trajectory starting in a robustly positively invariant set `𝕏` under
admissible disturbances and parameters remains in `𝕏` for all `k : ℕ`. -/
theorem IsRobustPosInvariant.discreteTraj_mem {X W Δ : Type*} {step : X → W → Δ → X}
    {𝕏 : Set X} {𝕎 : Set W} {ℙ : Set Δ} (h : IsRobustPosInvariant step 𝕏 𝕎 ℙ)
    {x₀ : X} (hx₀ : x₀ ∈ 𝕏) {w : ℕ → W} (hw : ∀ i, w i ∈ 𝕎)
    {δ : ℕ → Δ} (hδ : ∀ i, δ i ∈ ℙ) (k : ℕ) :
    discreteTraj step x₀ w δ k ∈ 𝕏 := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => exact h _ ih (w k) (hw k) (δ k) (hδ k)

/-- Regional Input-to-State Stability (ISS) on `𝕏` for uncertain discrete-time systems:
`𝕏` is compact with `0 ∈ interior 𝕏` and robustly positively invariant under `(𝕎, ℙ)`, and
trajectories satisfy `‖x_k‖ ≤ β ‖x₀‖ k + λ₁ (disturbSupNorm w k)` for some `IsStrictClassKL`
function `β` and `ODE.IsClassK` gain `λ₁`. -/
def IsRegionalISS {E W Δ : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    (step : E → W → Δ → E) (𝕏 : Set E) (𝕎 : Set W) (ℙ : Set Δ) : Prop :=
  IsCompact 𝕏 ∧ (0 : E) ∈ interior 𝕏 ∧ IsRobustPosInvariant step 𝕏 𝕎 ℙ ∧
    ∃ β : ℝ → ℝ → ℝ, ∃ lam₁ : ℝ → ℝ, IsStrictClassKL β ∧ ODE.IsClassK lam₁ ∧
      ∀ x₀ ∈ 𝕏, ∀ w : ℕ → W, (∀ i, w i ∈ 𝕎) → ∀ δ : ℕ → Δ, (∀ i, δ i ∈ ℙ) → ∀ k : ℕ,
        ‖discreteTraj step x₀ w δ k‖ ≤ β ‖x₀‖ k + lam₁ (disturbSupNorm w k)

/-- Definitional equality for `Dynamics.IsRegionalISS`. -/
lemma isRegionalISS_def {E W Δ : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    (step : E → W → Δ → E) (𝕏 : Set E) (𝕎 : Set W) (ℙ : Set Δ) :
    IsRegionalISS step 𝕏 𝕎 ℙ =
      (IsCompact 𝕏 ∧ (0 : E) ∈ interior 𝕏 ∧ IsRobustPosInvariant step 𝕏 𝕎 ℙ ∧
        ∃ β : ℝ → ℝ → ℝ, ∃ lam₁ : ℝ → ℝ, IsStrictClassKL β ∧ ODE.IsClassK lam₁ ∧
          ∀ x₀ ∈ 𝕏, ∀ w : ℕ → W, (∀ i, w i ∈ 𝕎) → ∀ δ : ℕ → Δ, (∀ i, δ i ∈ ℙ) → ∀ k : ℕ,
            ‖discreteTraj step x₀ w δ k‖ ≤ β ‖x₀‖ k + lam₁ (disturbSupNorm w k)) := rfl

/-- Characterization of `Dynamics.IsRegionalISS`. -/
@[simp, grind =] lemma isRegionalISS_iff {E W Δ : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup W] (step : E → W → Δ → E) (𝕏 : Set E) (𝕎 : Set W) (ℙ : Set Δ) :
    IsRegionalISS step 𝕏 𝕎 ℙ ↔
      IsCompact 𝕏 ∧ (0 : E) ∈ interior 𝕏 ∧ IsRobustPosInvariant step 𝕏 𝕎 ℙ ∧
        ∃ β : ℝ → ℝ → ℝ, ∃ lam₁ : ℝ → ℝ, IsStrictClassKL β ∧ ODE.IsClassK lam₁ ∧
          ∀ x₀ ∈ 𝕏, ∀ w : ℕ → W, (∀ i, w i ∈ 𝕎) → ∀ δ : ℕ → Δ, (∀ i, δ i ∈ ℙ) → ∀ k : ℕ,
            ‖discreteTraj step x₀ w δ k‖ ≤ β ‖x₀‖ k + lam₁ (disturbSupNorm w k) := Iff.rfl

/-- Regional ISS-Lyapunov certificate on `(𝕏, 𝕎, ℙ)`: `V : E → ℝ` satisfies a
$\mathcal{K}_\infty$ sandwich `σ₁ ‖x‖ ≤ V x ≤ σ₂ ‖x‖` on `𝕏` and the one-step dissipation
inequality `V (step x w δ) - V x ≤ -σ₃ ‖x‖ + λ₂ ‖w‖` for all `x ∈ 𝕏`, `w ∈ 𝕎`, `δ ∈ ℙ`, with
`σ₁, σ₂, σ₃ ∈ ODE.IsClassKInf` and `λ₂ ∈ ODE.IsClassK`. -/
def IsRegionalISSLyapunov {E W Δ : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    (step : E → W → Δ → E) (𝕏 : Set E) (𝕎 : Set W) (ℙ : Set Δ) (V : E → ℝ) : Prop :=
  ∃ σ₁ σ₂ σ₃ : ℝ → ℝ, ∃ lam₂ : ℝ → ℝ,
    ODE.IsClassKInf σ₁ ∧ ODE.IsClassKInf σ₂ ∧ ODE.IsClassKInf σ₃ ∧ ODE.IsClassK lam₂ ∧
    (∀ x ∈ 𝕏, σ₁ ‖x‖ ≤ V x ∧ V x ≤ σ₂ ‖x‖) ∧
    (∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, V (step x w δ) - V x ≤ -σ₃ ‖x‖ + lam₂ ‖w‖)

/-- Definitional equality for `Dynamics.IsRegionalISSLyapunov`. -/
lemma isRegionalISSLyapunov_def {E W Δ : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    (step : E → W → Δ → E) (𝕏 : Set E) (𝕎 : Set W) (ℙ : Set Δ) (V : E → ℝ) :
    IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V =
      (∃ σ₁ σ₂ σ₃ : ℝ → ℝ, ∃ lam₂ : ℝ → ℝ,
        ODE.IsClassKInf σ₁ ∧ ODE.IsClassKInf σ₂ ∧ ODE.IsClassKInf σ₃ ∧ ODE.IsClassK lam₂ ∧
        (∀ x ∈ 𝕏, σ₁ ‖x‖ ≤ V x ∧ V x ≤ σ₂ ‖x‖) ∧
        (∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, V (step x w δ) - V x ≤ -σ₃ ‖x‖ + lam₂ ‖w‖)) := rfl

/-- Characterization of `Dynamics.IsRegionalISSLyapunov`. -/
@[simp, grind =] lemma isRegionalISSLyapunov_iff {E W Δ : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup W] (step : E → W → Δ → E) (𝕏 : Set E) (𝕎 : Set W) (ℙ : Set Δ)
    (V : E → ℝ) :
    IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V ↔
      ∃ σ₁ σ₂ σ₃ : ℝ → ℝ, ∃ lam₂ : ℝ → ℝ,
        ODE.IsClassKInf σ₁ ∧ ODE.IsClassKInf σ₂ ∧ ODE.IsClassKInf σ₃ ∧ ODE.IsClassK lam₂ ∧
        (∀ x ∈ 𝕏, σ₁ ‖x‖ ≤ V x ∧ V x ≤ σ₂ ‖x‖) ∧
        (∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, V (step x w δ) - V x ≤ -σ₃ ‖x‖ + lam₂ ‖w‖) := Iff.rfl

end RegionalISSDefinitions

/-! ### Section 4: Regional ISS from regional ISS-Lyapunov functions -/

section RegionalISSLyapunovTheorem

private lemma isClassKInf_min_half {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKInf (fun s ↦ min (α s) (s / 2)) := by
  refine ⟨⟨fun x hx ↦ (hα.isClassK.continuousOn x hx).min
      ((continuous_id.div_const 2).continuousAt.continuousWithinAt),
      by simp [hα.isClassK.map_zero], fun a ha b hb hab ↦ ?_⟩, ?_⟩
  · exact lt_min
      (lt_of_le_of_lt (min_le_left _ _) (hα.isClassK.strictMonoOn ha hb hab))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hα.tendsto_atTop.eventually_ge_atTop B)
    exact ⟨max R (2 * B), fun s hs ↦ le_min (hR s ((le_max_left R (2 * B)).trans hs))
      (by linarith [le_max_right R (2 * B)])⟩

private lemma exists_isClassKInf_dissipation_contraction {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ∃ αTilde : ℝ → ℝ, ODE.IsClassKInf αTilde ∧ (∀ s, 0 ≤ s → αTilde s ≤ α s) ∧
      ODE.IsClassKInf (fun s ↦ s - αTilde s) ∧
      ODE.IsClassKInf (fun s ↦ s - (1 / 2 : ℝ) * αTilde s) := by
  let q : ℝ → ℝ := fun s ↦ min (α s) (s / 2)
  have hq : ODE.IsClassKInf q := isClassKInf_min_half hα
  let S : ℝ → Set ℝ := fun s ↦ (fun t : ℝ ↦ q t + (1 / 2 : ℝ) * |s - t|) '' Set.Ici 0
  let g : ℝ → ℝ := fun s ↦ sInf (S s)
  have hS_ne : ∀ s, (S s).Nonempty := fun s ↦ ⟨q 0 + (1 / 2) * |s - 0|, 0, le_rfl, rfl⟩
  have hS_bdd : ∀ s, BddBelow (S s) := fun s ↦ ⟨0, fun y ⟨t, ht, hy⟩ ↦ by
    rw [← hy]; exact add_nonneg (hq.isClassK.nonneg ht) (mul_nonneg (by norm_num) (abs_nonneg _))⟩
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ le_csInf (hS_ne s) fun y ⟨t, ht, hy⟩ ↦ by
    rw [← hy]; exact add_nonneg (hq.isClassK.nonneg ht) (mul_nonneg (by norm_num) (abs_nonneg _))
  have hg_le_q : ∀ s, 0 ≤ s → g s ≤ q s := fun s hs ↦
    csInf_le (hS_bdd s) ⟨s, hs, by simp⟩
  have hg_zero : g 0 = 0 :=
    le_antisymm ((hg_le_q 0 le_rfl).trans_eq hq.isClassK.map_zero) (hg_nonneg 0)
  have hg_lip : ∀ s₁ s₂, |g s₂ - g s₁| ≤ (1 / 2 : ℝ) * |s₂ - s₁| := fun s₁ s₂ ↦ by
    have hsub : ∀ a b, g b - g a ≤ (1 / 2 : ℝ) * |b - a| := fun a b ↦ by
      have hle : g b - (1 / 2 : ℝ) * |b - a| ≤ g a := by
        refine le_csInf (hS_ne a) fun y ⟨t, ht, hy⟩ ↦ ?_
        have h1 : g b ≤ q t + (1 / 2 : ℝ) * |b - t| := csInf_le (hS_bdd b) ⟨t, ht, rfl⟩
        have h2 : |b - t| ≤ |a - t| + |b - a| := by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using abs_sub_le b a t
        linarith
      linarith
    exact abs_sub_le_iff.mpr ⟨hsub s₁ s₂, by rw [abs_sub_comm]; exact hsub s₂ s₁⟩
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Metric.continuous_iff.mpr fun s ε hε ↦ ⟨2 * ε, by positivity, fun s' hs' ↦ by
      rw [Real.dist_eq] at hs' ⊢; linarith [hg_lip s s']⟩).continuousOn
  have hg_strict : StrictMonoOn g (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    let F : ℝ → ℝ := fun t ↦ q t + (1 / 2 : ℝ) * |s₂ - t|
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      (hq.tendsto_atTop.eventually_ge_atTop (F 0 + 1))
    let M : ℝ := max M₀ s₂
    have hM_nonneg : 0 ≤ M := (hs₂ : 0 ≤ s₂).trans (le_max_right M₀ s₂)
    have hF_cont : ContinuousOn F (Set.Icc 0 M) :=
      (hq.isClassK.continuousOn.mono Set.Icc_subset_Ici_self).add
        (continuousOn_const.mul (continuous_const.sub continuous_id).abs.continuousOn)
    obtain ⟨t₂, ht₂, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hM_nonneg⟩ hF_cont
    have hF_le : ∀ t ∈ Set.Ici 0, F t₂ ≤ F t := fun t ht ↦ by
      rcases le_total t M with htM | hMt
      · exact hmin ⟨ht, htM⟩
      · have h1 : F 0 + 1 ≤ q t := hM₀ t ((le_max_left M₀ s₂).trans hMt)
        have h2 : q t ≤ F t := le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _))
        exact (hmin ⟨le_rfl, hM_nonneg⟩).trans (by linarith)
    have hg_s₂ : g s₂ = F t₂ :=
      le_antisymm (csInf_le (hS_bdd s₂) ⟨t₂, ht₂.1, rfl⟩)
        (le_csInf (hS_ne s₂) fun y ⟨t, ht, hy⟩ ↦ hy ▸ hF_le t ht)
    rcases le_or_gt t₂ s₁ with ht₂s₁ | hs₁t₂
    · have habs : |s₁ - t₂| < |s₂ - t₂| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₂s₁),
          abs_of_nonneg (sub_nonneg.mpr (ht₂s₁.trans hlt.le))]
        linarith
      have h1 : g s₁ ≤ q t₂ + (1 / 2 : ℝ) * |s₁ - t₂| := csInf_le (hS_bdd s₁) ⟨t₂, ht₂.1, rfl⟩
      rw [hg_s₂]; dsimp [F]; linarith
    · have hq_lt : q s₁ < q t₂ := hq.isClassK.strictMonoOn hs₁ ht₂.1 hs₁t₂
      have h1 : g s₁ ≤ q s₁ := hg_le_q s₁ hs₁
      have h2 : 0 ≤ (1 / 2 : ℝ) * |s₂ - t₂| := mul_nonneg (by norm_num) (abs_nonneg _)
      rw [hg_s₂]; dsimp [F]; linarith
  have hg_tendsto : Filter.Tendsto g Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hq.tendsto_atTop.eventually_ge_atTop B)
    refine ⟨max T 0 + 2 * max B 0, fun s hs ↦ le_csInf (hS_ne s) fun y ⟨t, ht, hy⟩ ↦ ?_⟩
    rw [← hy]
    rcases le_total (max T 0) t with hTt | htT
    · exact (hT t ((le_max_left T 0).trans hTt)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _)))
    · have hst : 2 * max B 0 ≤ s - t := by linarith
      have habs : 2 * max B 0 ≤ |s - t| := hst.trans (le_abs_self _)
      have h1 : B ≤ (1 / 2 : ℝ) * |s - t| := by linarith [le_max_left B 0]
      linarith [hq.isClassK.nonneg ht]
  have hlin : ∀ {c : ℝ}, 0 < c → c ≤ 1 → ODE.IsClassKInf (fun s ↦ s - c * g s) := by
    intro c hc0 hc1
    refine ⟨⟨continuousOn_id.sub (continuousOn_const.mul hg_cont), by simp [hg_zero],
        fun a _ b _ hab ↦ ?_⟩, Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
    · have h1 : g b - g a ≤ (1 / 2 : ℝ) * (b - a) := by
        have h := (abs_le.mp (hg_lip a b)).2
        rwa [abs_of_pos (sub_pos.mpr hab)] at h
      nlinarith
    · refine ⟨max (2 * B) 0, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := (le_max_right _ 0).trans hs
      have h1 : g s ≤ (1 / 2 : ℝ) * s := by
        have h := (abs_le.mp (hg_lip 0 s)).2
        rw [hg_zero, sub_zero, sub_zero, abs_of_nonneg hs0] at h
        exact h
      have h2 : 2 * B ≤ s := (le_max_left _ 0).trans hs
      have h3 : c * g s ≤ (1 / 2 : ℝ) * s := by nlinarith [hg_nonneg s]
      linarith
  exact ⟨g, ⟨⟨hg_cont, hg_zero, hg_strict⟩, hg_tendsto⟩,
    fun s hs ↦ (hg_le_q s hs).trans (min_le_left _ _),
    by simpa only [one_mul] using hlin zero_lt_one le_rfl,
    hlin one_half_pos (by norm_num)⟩

private lemma iterate_isClassKInf_decay {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ)
    (hψ_lt : ∀ s, 0 < s → ψ s < s) :
    (∀ k : ℕ, ODE.IsClassKInf (ψ^[k])) ∧
      (∀ r, 0 < r → ∀ k : ℕ, ψ^[k + 1] r < ψ^[k] r) ∧
      (∀ r, 0 ≤ r → Filter.Tendsto (fun k : ℕ ↦ ψ^[k] r) Filter.atTop (𝓝 0)) := by
  have hk_inf : ∀ k : ℕ, ODE.IsClassKInf (ψ^[k]) := fun k ↦ by
    induction k with
    | zero => simpa using ODE.isClassKInf_id
    | succ k ih => rw [Function.iterate_succ']; exact hψ.comp ih
  have hk_strict : ∀ r, 0 < r → ∀ k : ℕ, ψ^[k + 1] r < ψ^[k] r := fun r hr k ↦ by
    rw [Function.iterate_succ_apply']
    exact hψ_lt _ ((hk_inf k).isClassK.pos hr)
  refine ⟨hk_inf, hk_strict, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hz : ∀ k : ℕ, ψ^[k] 0 = 0 := fun k ↦ (hk_inf k).isClassK.map_zero
    simp [hz]
  · have hanti : Antitone (fun k : ℕ ↦ ψ^[k] r) :=
      antitone_nat_of_succ_le fun k ↦ (hk_strict r hr_pos k).le
    have hbdd : BddBelow (Set.range fun k : ℕ ↦ ψ^[k] r) :=
      ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ (hk_inf k).isClassK.nonneg hr⟩
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ψ^[k] r) Filter.atTop
        (𝓝 (⨅ k : ℕ, ψ^[k] r)) := tendsto_atTop_ciInf hanti hbdd
    set L : ℝ := ⨅ k : ℕ, ψ^[k] r
    have hL_nonneg : 0 ≤ L := le_ciInf fun k ↦ (hk_inf k).isClassK.nonneg hr
    have hlim_within : Filter.Tendsto (fun k : ℕ ↦ ψ^[k] r) Filter.atTop (𝓝[Set.Ici 0] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun k ↦ (hk_inf k).isClassK.nonneg hr)
    have hlim_succ : Filter.Tendsto (fun k : ℕ ↦ ψ^[k + 1] r) Filter.atTop (𝓝 (ψ L)) := by
      simpa only [Function.comp_def, Function.iterate_succ_apply'] using
        (hψ.isClassK.continuousOn L hL_nonneg).tendsto.comp hlim_within
    have hlim_shift : Filter.Tendsto (fun k : ℕ ↦ ψ^[k + 1] r) Filter.atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hfix : ψ L = L := tendsto_nhds_unique hlim_succ hlim_shift
    have hL0 : L = 0 := by
      by_contra hne
      exact (hψ_lt L (lt_of_le_of_ne hL_nonneg (Ne.symm hne))).ne hfix
    rwa [hL0] at hlim

private lemma strictClassKL_linearInterp {f : ℕ → ℝ → ℝ}
    (hfK : ∀ k : ℕ, ODE.IsClassK (f k))
    (hf_dec : ∀ r, 0 < r → ∀ k : ℕ, f (k + 1) r < f k r)
    (hf_lim : ∀ r, 0 ≤ r → Filter.Tendsto (fun k : ℕ ↦ f k r) Filter.atTop (𝓝 0)) :
    ∃ β : ℝ → ℝ → ℝ, IsStrictClassKL β ∧ ∀ (r : ℝ) (k : ℕ), β r k = f k r := by
  let β : ℝ → ℝ → ℝ := fun r t ↦
    (1 - (t - (Nat.floor t : ℝ))) * f (Nat.floor t) r +
      (t - (Nat.floor t : ℝ)) * f (Nat.floor t + 1) r
  have hf_anti : ∀ r, 0 < r → Antitone (fun k : ℕ ↦ f k r) := fun r hr ↦
    antitone_nat_of_succ_le fun k ↦ (hf_dec r hr k).le
  refine ⟨β, ⟨fun t ht ↦ ?_, fun r hr t₁ ht₁ t₂ ht₂ hlt ↦ ?_, fun r hr ↦ ?_⟩, fun r k ↦ ?_⟩
  · set k : ℕ := Nat.floor t
    set θ : ℝ := t - (k : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht)
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
    · have hfn : (fun r ↦ β r t) = fun r ↦ (1 - θ) * f k r := by
        ext r; simp [β, k, θ, ← hθ_eq]
      rw [hfn]; exact (hfK k).const_mul h1θ
    · exact ((hfK k).const_mul h1θ).add ((hfK (k + 1)).const_mul hθ_pos)
  · set k₁ : ℕ := Nat.floor t₁; set k₂ : ℕ := Nat.floor t₂
    set θ₁ : ℝ := t₁ - (k₁ : ℝ); set θ₂ : ℝ := t₂ - (k₂ : ℝ)
    have hθ₁0 : 0 ≤ θ₁ := sub_nonneg.mpr (Nat.floor_le ht₁)
    have hθ₁1 : θ₁ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₁)
    have hθ₂0 : 0 ≤ θ₂ := sub_nonneg.mpr (Nat.floor_le ht₂)
    have hθ₂1 : θ₂ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t₂)
    have hk12 : k₁ ≤ k₂ := Nat.floor_mono hlt.le
    rcases eq_or_lt_of_le hk12 with hkeq | hklt
    · have hθlt : θ₁ < θ₂ := by
        have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hkeq
        dsimp [θ₁, θ₂]; linarith
      have hdiff : β r t₂ - β r t₁ = (θ₂ - θ₁) * (f (k₁ + 1) r - f k₁ r) := by
        dsimp [β, θ₁, θ₂, k₁, k₂]; rw [show Nat.floor t₂ = Nat.floor t₁ from hkeq.symm]; ring
      nlinarith [sub_pos.mpr (hf_dec r hr k₁)]
    · have h1 : f (k₁ + 1) r < β r t₁ := by
        have hdiff : β r t₁ - f (k₁ + 1) r = (1 - θ₁) * (f k₁ r - f (k₁ + 1) r) := by
          dsimp [β]; ring
        nlinarith [sub_pos.mpr (hf_dec r hr k₁), sub_pos.mpr hθ₁1]
      have h2 : f k₂ r ≤ f (k₁ + 1) r := hf_anti r hr hklt
      have h3 : β r t₂ ≤ f k₂ r := by
        have hdiff : f k₂ r - β r t₂ = θ₂ * (f k₂ r - f (k₂ + 1) r) := by dsimp [β]; ring
        nlinarith [sub_nonneg.mpr (hf_dec r hr k₂).le]
      linarith
  · have hfloor_top : Filter.Tendsto Nat.floor Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun n : ℕ ↦ ⟨(n : ℝ), fun t ht ↦ Nat.le_floor ht⟩
    have hlim_k : Filter.Tendsto (fun t : ℝ ↦ f (Nat.floor t) r) Filter.atTop (𝓝 0) :=
      (hf_lim r hr).comp hfloor_top
    refine squeeze_zero' ?_ ?_ hlim_k
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)).le)
          ((hfK _).nonneg hr))
        (mul_nonneg (sub_nonneg.mpr (Nat.floor_le ht)) ((hfK _).nonneg hr))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hle : f (Nat.floor t + 1) r ≤ f (Nat.floor t) r := by
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · rw [(hfK _).map_zero, (hfK _).map_zero]
        · exact (hf_dec r hr_pos _).le
      have hdiff : f (Nat.floor t) r - β r t =
          (t - (Nat.floor t : ℝ)) * (f (Nat.floor t) r - f (Nat.floor t + 1) r) := by
        dsimp [β]; ring
      nlinarith [sub_nonneg.mpr (Nat.floor_le ht)]
  · simp [β]

private lemma lyapunov_traj_bound (v : ℕ → ℝ) (hv_nonneg : ∀ j, 0 ≤ v j)
    {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ) (hψ_le : ∀ s, 0 ≤ s → ψ s ≤ s)
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hstep : ∀ j < k, v (j + 1) ≤ max (ψ (v j)) B) :
    ∀ j ≤ k, v j ≤ max (ψ^[j] (v 0)) B := by
  have hψj_nonneg : ∀ m : ℕ, 0 ≤ ψ^[m] (v 0) := fun m ↦ by
    induction m with
    | zero => exact hv_nonneg 0
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact hψ.isClassK.nonneg ihm
  intro j
  induction j with
  | zero => intro _; exact le_max_left _ _
  | succ j ih =>
    intro hj
    have hj_lt : j < k := hj
    have ih_j := ih (Nat.le_of_succ_le hj)
    have hmono : ψ (v j) ≤ ψ (max (ψ^[j] (v 0)) B) :=
      hψ.isClassK.monotoneOn (hv_nonneg j) (le_max_of_le_left (hψj_nonneg j)) ih_j
    have hmax_le : ψ (max (ψ^[j] (v 0)) B) ≤ max (ψ^[j + 1] (v 0)) B := by
      rw [Function.iterate_succ_apply']
      rcases le_total (ψ^[j] (v 0)) B with hle | hge
      · rw [max_eq_right hle]
        exact (hψ_le B hB).trans (le_max_right _ _)
      · rw [max_eq_left hge]
        exact le_max_left _ _
    exact (hstep j hj_lt).trans (max_le (hmono.trans hmax_le) (le_max_right _ _))

/-- **Regional ISS from a regional ISS-Lyapunov certificate**: if `𝕏` is compact with
`0 ∈ interior 𝕏` and robustly positively invariant under `(𝕎, ℙ)`, and `V : E → ℝ` is a
regional ISS-Lyapunov function on `(𝕏, 𝕎, ℙ)`, then the uncertain discrete-time system is
regionally ISS on `(𝕏, 𝕎, ℙ)`. -/
theorem isRegionalISS_of_isRegionalISSLyapunov {E W Δ : Type*}
    [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    {step : E → W → Δ → E} {𝕏 : Set E} {𝕎 : Set W} {ℙ : Set Δ} {V : E → ℝ}
    (h𝕏 : IsCompact 𝕏) (h0 : (0 : E) ∈ interior 𝕏)
    (hrpi : IsRobustPosInvariant step 𝕏 𝕎 ℙ)
    (hV : IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V) :
    IsRegionalISS step 𝕏 𝕎 ℙ := by
  obtain ⟨σ₁, σ₂, σ₃, lam₂, hσ₁, hσ₂, hσ₃, hlam₂, hsand, hdec⟩ := hV
  let α : ℝ → ℝ := σ₃ ∘ invClassKInf σ₂ hσ₂
  have hα : ODE.IsClassKInf α := hσ₃.comp (isClassKInf_invClassKInf hσ₂)
  obtain ⟨αTilde, hαTilde, hαTilde_le, hφ, hψ⟩ := exists_isClassKInf_dissipation_contraction hα
  set φ : ℝ → ℝ := fun s ↦ s - αTilde s
  set ψ : ℝ → ℝ := fun s ↦ s - (1 / 2 : ℝ) * αTilde s
  have hψ_lt : ∀ s, 0 < s → ψ s < s := fun s hs ↦
    sub_lt_self s (mul_pos (by norm_num) (hαTilde.isClassK.pos hs))
  have hψ_le : ∀ s, 0 ≤ s → ψ s ≤ s := fun s hs ↦
    sub_le_self s (mul_nonneg (by norm_num) (hαTilde.isClassK.nonneg hs))
  obtain ⟨hψ_iter, hψ_dec, hψ_lim⟩ := iterate_isClassKInf_decay hψ hψ_lt
  obtain ⟨β₀, hβ₀, hβ₀_eq⟩ := strictClassKL_linearInterp (fun k ↦ (hψ_iter k).isClassK)
    hψ_dec hψ_lim
  let σ₁Inv : ℝ → ℝ := invClassKInf σ₁ hσ₁
  let αTildeInv : ℝ → ℝ := invClassKInf αTilde hαTilde
  let χ : ℝ → ℝ := fun d ↦ αTildeInv (2 * lam₂ d)
  let lam₁ : ℝ → ℝ := fun d ↦ σ₁Inv (2 * χ d)
  have hlam₁ : ODE.IsClassK lam₁ :=
    (isClassKInf_invClassKInf hσ₁).isClassK.comp
      (((isClassKInf_invClassKInf hαTilde).isClassK.comp
        (hlam₂.const_mul zero_lt_two)).const_mul zero_lt_two)
  let β : ℝ → ℝ → ℝ := fun r t ↦ σ₁Inv (2 * β₀ (σ₂ r) t)
  have hβ : IsStrictClassKL β :=
    hβ₀.comp_left hσ₂.isClassK |>.const_mul zero_lt_two |>.comp_outer
      (isClassKInf_invClassKInf hσ₁).isClassK
  refine ⟨h𝕏, h0, hrpi, β, lam₁, hβ, hlam₁, fun x₀ hx₀ w hw δ hδ k ↦ ?_⟩
  let x : ℕ → E := discreteTraj step x₀ w δ
  have hx_mem : ∀ j, x j ∈ 𝕏 := hrpi.discreteTraj_mem hx₀ hw hδ
  have hV_nonneg : ∀ j, 0 ≤ V (x j) := fun j ↦
    (hσ₁.isClassK.nonneg (norm_nonneg (x j))).trans (hsand (x j) (hx_mem j)).1
  let d : ℝ := disturbSupNorm w k
  have hd_nonneg : 0 ≤ d := disturbSupNorm_nonneg w k
  have hχ_nonneg : 0 ≤ χ d :=
    invClassKInf_mem_Ici hαTilde (mul_nonneg zero_le_two (hlam₂.nonneg hd_nonneg))
  have hstep : ∀ j < k, V (x (j + 1)) ≤ max (ψ (V (x j))) (χ d) := fun j hjk ↦ by
    have hxV : α (V (x j)) ≤ σ₃ ‖x j‖ := by
      have hle : invClassKInf σ₂ hσ₂ (V (x j)) ≤ ‖x j‖ := by
        simpa [invClassKInf_apply hσ₂ (norm_nonneg (x j))] using
          (invClassKInf_strictMonoOn hσ₂).monotoneOn (hV_nonneg j)
            (hσ₂.isClassK.nonneg (norm_nonneg (x j))) (hsand (x j) (hx_mem j)).2
      exact hσ₃.isClassK.monotoneOn (invClassKInf_mem_Ici hσ₂ (hV_nonneg j))
        (norm_nonneg (x j)) hle
    have hw_le : lam₂ ‖w j‖ ≤ lam₂ d :=
      hlam₂.monotoneOn (norm_nonneg (w j)) hd_nonneg (norm_apply_le_disturbSupNorm w hjk)
    have hdec_j : V (x (j + 1)) ≤ φ (V (x j)) + lam₂ d := by
      have h1 := hdec (x j) (hx_mem j) (w j) (hw j) (δ j) (hδ j)
      have h2 : αTilde (V (x j)) ≤ α (V (x j)) := hαTilde_le (V (x j)) (hV_nonneg j)
      have hstep_eq : x (j + 1) = step (x j) (w j) (δ j) := rfl
      rw [hstep_eq]; dsimp [φ]; linarith
    rcases le_total (V (x j)) (χ d) with hle | hge
    · have hφ_mono : φ (V (x j)) ≤ φ (χ d) := hφ.isClassK.monotoneOn (hV_nonneg j) hχ_nonneg hle
      have hαTildeχ : αTilde (χ d) = 2 * lam₂ d :=
        apply_invClassKInf hαTilde (mul_nonneg zero_le_two (hlam₂.nonneg hd_nonneg))
      have hlam₂_nn : 0 ≤ lam₂ d := hlam₂.nonneg hd_nonneg
      have hsub : φ (χ d) + lam₂ d ≤ χ d := by dsimp [φ]; rw [hαTildeχ]; linarith
      exact hdec_j.trans ((add_le_add_left hφ_mono (lam₂ d)).trans (hsub.trans (le_max_right _ _)))
    · have hαTilde_ge : 2 * lam₂ d ≤ αTilde (V (x j)) := by
        have h1 := hαTilde.isClassK.monotoneOn hχ_nonneg (hV_nonneg j) hge
        rwa [apply_invClassKInf hαTilde (mul_nonneg zero_le_two (hlam₂.nonneg hd_nonneg))] at h1
      have hsub : φ (V (x j)) + lam₂ d ≤ ψ (V (x j)) := by dsimp [φ, ψ]; linarith
      exact hdec_j.trans (hsub.trans (le_max_left _ _))
  have hVk := lyapunov_traj_bound (fun j ↦ V (x j)) hV_nonneg hψ hψ_le hχ_nonneg hstep k le_rfl
  have hA_nn : 0 ≤ ψ^[k] (σ₂ ‖x₀‖) :=
    (hψ_iter k).isClassK.nonneg (hσ₂.isClassK.nonneg (norm_nonneg x₀))
  have hVk_max : V (x k) ≤ max (2 * ψ^[k] (σ₂ ‖x₀‖)) (2 * χ d) := by
    have hinit : ψ^[k] (V x₀) ≤ ψ^[k] (σ₂ ‖x₀‖) :=
      (hψ_iter k).isClassK.monotoneOn (hV_nonneg 0) (hσ₂.isClassK.nonneg (norm_nonneg x₀))
        (hsand x₀ hx₀).2
    refine hVk.trans (max_le ?_ ?_)
    · exact hinit.trans (by linarith [le_max_left (2 * ψ^[k] (σ₂ ‖x₀‖)) (2 * χ d)])
    · exact (by linarith : χ d ≤ 2 * χ d).trans (le_max_right _ _)
  have hnorm_le : ‖x k‖ ≤ σ₁Inv (max (2 * ψ^[k] (σ₂ ‖x₀‖)) (2 * χ d)) := by
    have h1 : σ₁ ‖x k‖ ≤ max (2 * ψ^[k] (σ₂ ‖x₀‖)) (2 * χ d) :=
      (hsand (x k) (hx_mem k)).1.trans hVk_max
    simpa [σ₁Inv, invClassKInf_apply hσ₁ (norm_nonneg (x k))] using
      (invClassKInf_strictMonoOn hσ₁).monotoneOn (hσ₁.isClassK.nonneg (norm_nonneg (x k)))
        (le_max_of_le_left (mul_nonneg zero_le_two hA_nn)) h1
  have hsplit : σ₁Inv (max (2 * ψ^[k] (σ₂ ‖x₀‖)) (2 * χ d)) ≤
      σ₁Inv (2 * ψ^[k] (σ₂ ‖x₀‖)) + σ₁Inv (2 * χ d) := by
    have h1 : 0 ≤ σ₁Inv (2 * ψ^[k] (σ₂ ‖x₀‖)) :=
      (isClassKInf_invClassKInf hσ₁).isClassK.nonneg (mul_nonneg zero_le_two hA_nn)
    have h2 : 0 ≤ σ₁Inv (2 * χ d) :=
      (isClassKInf_invClassKInf hσ₁).isClassK.nonneg (mul_nonneg zero_le_two hχ_nonneg)
    rcases le_total (2 * ψ^[k] (σ₂ ‖x₀‖)) (2 * χ d) with hle | hge <;>
      [rw [max_eq_right hle]; rw [max_eq_left hge]] <;> linarith
  have hβ_eq : β ‖x₀‖ k = σ₁Inv (2 * ψ^[k] (σ₂ ‖x₀‖)) := by simp [β, hβ₀_eq]
  exact hnorm_le.trans (hsplit.trans_eq (by rw [hβ_eq]))

/-- A continuous function `V` on a compact neighborhood `𝕏` of `0` with `V 0 = 0`, a lower
$\mathcal{K}_\infty$ bound `σ₁ ‖x‖ ≤ V x`, and an ISS dissipation inequality on `(𝕏, 𝕎, ℙ)` is
a regional ISS-Lyapunov function on `(𝕏, 𝕎, ℙ)`. -/
theorem isRegionalISSLyapunov_of_continuousOn {E W Δ : Type*}
    [NormedAddCommGroup E] [SeminormedAddCommGroup W]
    {step : E → W → Δ → E} {𝕏 : Set E} {𝕎 : Set W} {ℙ : Set Δ} {V : E → ℝ}
    (h𝕏 : IsCompact 𝕏) (h0 : (0 : E) ∈ interior 𝕏)
    (hV_cont : ContinuousOn V 𝕏) (hV0 : V 0 = 0)
    {σ₁ σ₃ lam₂ : ℝ → ℝ} (hσ₁ : ODE.IsClassKInf σ₁) (hσ₃ : ODE.IsClassKInf σ₃)
    (hlam₂ : ODE.IsClassK lam₂)
    (hlow : ∀ x ∈ 𝕏, σ₁ ‖x‖ ≤ V x)
    (hdec : ∀ x ∈ 𝕏, ∀ w ∈ 𝕎, ∀ δ ∈ ℙ, V (step x w δ) - V x ≤ -σ₃ ‖x‖ + lam₂ ‖w‖) :
    IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V := by
  have hV_nonneg : ∀ x ∈ 𝕏, 0 ≤ V x := fun x hx ↦
    (hσ₁.isClassK.nonneg (norm_nonneg x)).trans (hlow x hx)
  obtain ⟨σ₂, hσ₂, hupp⟩ :=
    exists_isClassKInf_ge_of_continuousOn_compact h𝕏 h0 hV_cont hV0 hV_nonneg
  exact ⟨σ₁, σ₂, σ₃, lam₂, hσ₁, hσ₂, hσ₃, hlam₂, fun x hx ↦ ⟨hlow x hx, hupp x hx⟩, hdec⟩

end RegionalISSLyapunovTheorem

/-! ### Section 5: Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity and sharpness witnesses -/

section PlanarWitnesses

private abbrev PlaneE2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def contractiveStep (x w : PlaneE2) (δ : ℝ) : PlaneE2 :=
  ((1 / 2 + δ) • x) + w

private lemma mem_interior_closedBall_zero {r : ℝ} (hr : 0 < r) :
    (0 : PlaneE2) ∈ interior (Metric.closedBall (0 : PlaneE2) r) :=
  mem_interior.mpr ⟨Metric.ball 0 r, Metric.ball_subset_closedBall, isOpen_ball,
    Metric.mem_ball_self hr⟩

private lemma contractiveStep_norm_le {x w : PlaneE2} {δ : ℝ}
    (hδ : δ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    ‖contractiveStep x w δ‖ ≤ (3 / 4 : ℝ) * ‖x‖ + ‖w‖ := by
  have habs : |1 / 2 + δ| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  calc ‖contractiveStep x w δ‖
      ≤ ‖(1 / 2 + δ) • x‖ + ‖w‖ := norm_add_le _ _
    _ = |1 / 2 + δ| * ‖x‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (3 / 4 : ℝ) * ‖x‖ + ‖w‖ := by nlinarith [norm_nonneg x]

private lemma contractiveStep_lyapunov {𝕏 : Set PlaneE2} {𝕎 : Set PlaneE2} {ℙ : Set ℝ}
    (hℙ : ℙ ⊆ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    IsRegionalISSLyapunov contractiveStep 𝕏 𝕎 ℙ (fun x ↦ ‖x‖) := by
  refine ⟨id, id, fun r ↦ (1 / 4 : ℝ) * r, id, ODE.isClassKInf_id, ODE.isClassKInf_id,
    ODE.isClassKInf_mul_left (by norm_num), ODE.isClassK_id,
    fun x _ ↦ ⟨le_rfl, le_rfl⟩, fun x _ w _ δ hδ ↦ ?_⟩
  have hle := contractiveStep_norm_le (x := x) (w := w) (hℙ hδ)
  dsimp; linarith

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the uncertain contractive planar system
`step x w δ = (1/2 + δ) x + w` on `𝕏 = closedBall 0 1` with `𝕎 = closedBall 0 (1/4)` and
`ℙ = [-1/4, 1/4]` admits the regional ISS-Lyapunov function `V x = ‖x‖` and is regionally ISS. -/
theorem exists_isRegionalISS_witness_fin2 :
    ∃ (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ →
        EuclideanSpace ℝ (Fin 2))
      (𝕏 : Set (EuclideanSpace ℝ (Fin 2))) (𝕎 : Set (EuclideanSpace ℝ (Fin 2))) (ℙ : Set ℝ)
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V ∧ IsRegionalISS step 𝕏 𝕎 ℙ := by
  let 𝕏 : Set PlaneE2 := Metric.closedBall 0 1
  let 𝕎 : Set PlaneE2 := Metric.closedBall 0 (1 / 4)
  let ℙ : Set ℝ := Set.Icc (-1 / 4 : ℝ) (1 / 4)
  have hrpi : IsRobustPosInvariant contractiveStep 𝕏 𝕎 ℙ := fun x hx w hw δ hδ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hw ⊢
    linarith [contractiveStep_norm_le (x := x) (w := w) hδ]
  have hlyap : IsRegionalISSLyapunov contractiveStep 𝕏 𝕎 ℙ (fun x ↦ ‖x‖) :=
    contractiveStep_lyapunov Subset.rfl
  exact ⟨contractiveStep, 𝕏, 𝕎, ℙ, fun x ↦ ‖x‖, hlyap,
    isRegionalISS_of_isRegionalISSLyapunov (isCompact_closedBall 0 1)
      (mem_interior_closedBall_zero zero_lt_one) hrpi hlyap⟩

/-- **Sharpness witness for robust positive invariance**: enlarging the disturbance ball on
`EuclideanSpace ℝ (Fin 2)` to `𝕎 = closedBall 0 (1/2)` preserves compactness of
`𝕏 = closedBall 0 1`, `0 ∈ interior 𝕏`, and the regional ISS-Lyapunov certificate `V x = ‖x‖`,
yet violates `IsRobustPosInvariant` and hence `IsRegionalISS`. -/
theorem exists_not_isRegionalISS_of_not_rpi_fin2 :
    ∃ (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ →
        EuclideanSpace ℝ (Fin 2))
      (𝕏 : Set (EuclideanSpace ℝ (Fin 2))) (𝕎 : Set (EuclideanSpace ℝ (Fin 2))) (ℙ : Set ℝ)
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCompact 𝕏 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior 𝕏 ∧
        IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V ∧
        ¬ IsRobustPosInvariant step 𝕏 𝕎 ℙ ∧ ¬ IsRegionalISS step 𝕏 𝕎 ℙ := by
  let 𝕏 : Set PlaneE2 := Metric.closedBall 0 1
  let 𝕎 : Set PlaneE2 := Metric.closedBall 0 (1 / 2)
  let ℙ : Set ℝ := Set.Icc (-1 / 4 : ℝ) (1 / 4)
  have hnot_rpi : ¬ IsRobustPosInvariant contractiveStep 𝕏 𝕎 ℙ := fun hrpi ↦ by
    let e0 : PlaneE2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let w0 : PlaneE2 := (1 / 2 : ℝ) • e0
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hw0_norm : ‖w0‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
    have hmem := hrpi e0 (by rw [Metric.mem_closedBall, dist_zero_right, he0_norm])
      w0 (by rw [Metric.mem_closedBall, dist_zero_right, hw0_norm])
      (1 / 4) ⟨by norm_num, by norm_num⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hstep_eq : contractiveStep e0 w0 (1 / 4) = (5 / 4 : ℝ) • e0 := by
      rw [contractiveStep, ← add_smul]; norm_num
    rw [hstep_eq, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one] at hmem
    linarith
  exact ⟨contractiveStep, 𝕏, 𝕎, ℙ, fun x ↦ ‖x‖, isCompact_closedBall 0 1,
    mem_interior_closedBall_zero zero_lt_one, contractiveStep_lyapunov Subset.rfl, hnot_rpi,
    fun hiss ↦ hnot_rpi hiss.2.2.1⟩

/-- **Sharpness witness for `0 ∈ interior 𝕏`**: on the closed unit square
`𝕏 = [0, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)` with `𝕎 = {0}` and `ℙ = [0, 1/4]`, `𝕏` is compact,
`0 ∈ 𝕏`, `IsRobustPosInvariant` and `IsRegionalISSLyapunov` hold, yet `0 ∉ interior 𝕏` and hence
`IsRegionalISS` fails. -/
theorem exists_not_isRegionalISS_of_zero_not_interior_fin2 :
    ∃ (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ →
        EuclideanSpace ℝ (Fin 2))
      (𝕏 : Set (EuclideanSpace ℝ (Fin 2))) (𝕎 : Set (EuclideanSpace ℝ (Fin 2))) (ℙ : Set ℝ)
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCompact 𝕏 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ 𝕏 ∧
        IsRobustPosInvariant step 𝕏 𝕎 ℙ ∧ IsRegionalISSLyapunov step 𝕏 𝕎 ℙ V ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ interior 𝕏 ∧ ¬ IsRegionalISS step 𝕏 𝕎 ℙ := by
  let 𝕏 : Set PlaneE2 := {x : PlaneE2 | ∀ i : Fin 2, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1}
  let 𝕎 : Set PlaneE2 := {(0 : PlaneE2)}
  let ℙ : Set ℝ := Set.Icc (0 : ℝ) (1 / 4)
  have h𝕏_closed : IsClosed 𝕏 := by
    rw [show 𝕏 = ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Set.Icc (0 : ℝ) 1 by ext x; simp [𝕏]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have h𝕏_bdd : Bornology.IsBounded 𝕏 := by
    refine (Metric.isBounded_closedBall (x := (0 : PlaneE2)) (r := 2)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hsq : ∀ i : Fin 2, ‖x.ofLp i‖ ^ 2 ≤ 1 := fun i ↦ by
      rw [Real.norm_of_nonneg (hx i).1]; nlinarith [(hx i).1, (hx i).2]
    linarith [hsq 0, hsq 1]
  have hrpi : IsRobustPosInvariant contractiveStep 𝕏 𝕎 ℙ := fun x hx w hw δ hδ i ↦ by
    rw [Set.mem_singleton_iff.mp hw]
    simp only [contractiveStep, add_zero, PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (by linarith [hδ.1]) (hx i).1,
      by nlinarith [hδ.1, hδ.2, (hx i).1, (hx i).2]⟩
  have hnot_int : (0 : PlaneE2) ∉ interior 𝕏 := fun hint ↦ by
    obtain ⟨U, hU_sub, hU_open, h0_U⟩ := mem_interior.mp hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
    let y : PlaneE2 := (-ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hy_mem : y ∈ Metric.ball (0 : PlaneE2) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonpos (by linarith)]
      linarith
    have hy0 := (hU_sub (hball hy_mem) 0).1
    have hy_val : y.ofLp 0 = -ε / 2 := by simp [y]
    linarith
  exact ⟨contractiveStep, 𝕏, 𝕎, ℙ, fun x ↦ ‖x‖,
    Metric.isCompact_of_isClosed_isBounded h𝕏_closed h𝕏_bdd, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    hrpi, contractiveStep_lyapunov fun _ hδ ↦ ⟨by linarith [hδ.1], hδ.2⟩, hnot_int,
    fun hiss ↦ hnot_int hiss.2.1⟩

end PlanarWitnesses

end Dynamics
