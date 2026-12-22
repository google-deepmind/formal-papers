module

public import PaperLib.Dynamics.HybridSystem.Stability
public import PaperLib.Optimization.Control.InvariantSet

/-!
# Discrete Comparison Functions and Uncertain State Rollouts

Discrete-time comparison-function calculus and autonomous uncertain rollout foundations for
Input-to-State Practical Stability (ISpS) and Input-to-State Stability (ISS) in the sense of
Jiang–Wang (2001) and Limón–Alamo–Salas–Camacho (2006), built directly on `ODE.IsClassK`,
`ODE.IsClassKInf`, `ODE.IsClassKL`, `Dynamics.IsRobustPositiveInvariantSet`, and
`PaperLib.Dynamics.stateRollout`:

1. **Discrete comparison functions (`ODE.IsClassK.apply_add_le`, `Dynamics.IsDiscreteClassKL`)**:
   two-term and three-term weak triangle inequalities for class-$\mathcal{K}$ and
   class-$\mathcal{K}_\infty$ gains, discrete-time class-$\mathcal{KL}$ predicate
   `Dynamics.IsDiscreteClassKL` with `_def`/`_iff`, accessors, closure laws (`const_mul`, `add`,
   `comp_left`, `comp_outer`), the continuous-time restriction bridge
   `ODE.IsClassKL.isDiscreteClassKL`, geometric and exponential families, contraction iteration
   `Dynamics.isDiscreteClassKL_of_iterate`, and positive/non-tautology witnesses.
2. **Uncertain discrete-time trajectories (`Dynamics.uncertainRollout`,
   `Dynamics.disturbancePrefixSup`)**: autonomous uncertain rollout matching
   `PaperLib.Dynamics.stateRollout`
   with strict causality, time-shift semigroup identity, and robust positive invariance, plus the
   guarded prefix disturbance sup-norm `‖d_{[0, k-1]} - d₀‖` vanishing at `k = 0`.

## Main declarations

- `ODE.IsClassK.apply_add_le`, `ODE.IsClassK.apply_add_add_le`, `ODE.IsClassKInf.apply_add_le`,
  `ODE.IsClassKInf.apply_add_add_le`.
- `Dynamics.IsDiscreteClassKL`, `Dynamics.isDiscreteClassKL_def`, `Dynamics.isDiscreteClassKL_iff`,
  `Dynamics.IsDiscreteClassKL.const_mul`, `Dynamics.IsDiscreteClassKL.add`,
  `Dynamics.IsDiscreteClassKL.comp_left`, `Dynamics.IsDiscreteClassKL.comp_outer`,
  `ODE.IsClassKL.isDiscreteClassKL`, `Dynamics.isDiscreteClassKL_mul_pow`,
  `Dynamics.isDiscreteClassKL_mul_exp`, `Dynamics.isDiscreteClassKL_of_iterate`,
  `Dynamics.isDiscreteClassKL_half_pow_witness`, `Dynamics.not_isDiscreteClassKL_const_witness`.
- `Dynamics.uncertainRollout`, `Dynamics.uncertainRollout_def`, `Dynamics.uncertainRollout_zero`,
  `Dynamics.uncertainRollout_succ`, `Dynamics.uncertainRollout_eq_stateRollout`,
  `Dynamics.uncertainRollout_congr`, `Dynamics.uncertainRollout_add`,
  `Dynamics.uncertainRollout_mem_of_isRobustPositiveInvariantSet`.
- `Dynamics.disturbancePrefixSup`, `Dynamics.disturbancePrefixSup_def`,
  `Dynamics.disturbancePrefixSup_zero`, `Dynamics.disturbancePrefixSup_nonneg`,
  `Dynamics.norm_sub_le_disturbancePrefixSup`, `Dynamics.disturbancePrefixSup_le_iff`,
  `Dynamics.disturbancePrefixSup_monotone`, `Dynamics.disturbancePrefixSup_succ`,
  `Dynamics.disturbancePrefixSup_const`.

## References

* Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke, *Stability Properties of the Adaptive
  Horizon Multi-Stage MPC*, arXiv:2305.19448 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology
open PaperLib.Dynamics (stateRollout stateRollout_congr_control stateRollout_add)

/-! ## 1. Weak Triangle Inequalities and Discrete Comparison Functions -/

namespace ODE

section WeakTriangle

variable {α : ℝ → ℝ}

/-- Two-term weak triangle inequality for class-$\mathcal{K}$ functions:
`α (a + b) ≤ α (2 * a) + α (2 * b)` for `0 ≤ a, b`. -/
theorem IsClassK.apply_add_le (hα : IsClassK α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α (a + b) ≤ α (2 * a) + α (2 * b) := by
  have ha2 : 0 ≤ 2 * a := by linarith
  have hb2 : 0 ≤ 2 * b := by linarith
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rcases le_total a b with hle | hle
  · have h1 := hα.monotoneOn hab hb2 (by linarith)
    linarith [hα.nonneg ha2]
  · have h1 := hα.monotoneOn hab ha2 (by linarith)
    linarith [hα.nonneg hb2]

/-- Three-term weak triangle inequality for class-$\mathcal{K}$ functions:
`α (a + b + c) ≤ α (3 * a) + α (3 * b) + α (3 * c)` for `0 ≤ a, b, c`. -/
theorem IsClassK.apply_add_add_le (hα : IsClassK α) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    α (a + b + c) ≤ α (3 * a) + α (3 * b) + α (3 * c) := by
  have ha3 : 0 ≤ α (3 * a) := hα.nonneg (by linarith)
  have hb3 : 0 ≤ α (3 * b) := hα.nonneg (by linarith)
  have hc3 : 0 ≤ α (3 * c) := hα.nonneg (by linarith)
  have habc : 0 ≤ a + b + c := by linarith
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · have h1 := hα.monotoneOn habc (by linarith : (0 : ℝ) ≤ 3 * c) (by linarith)
    linarith
  · have h1 := hα.monotoneOn habc (by linarith : (0 : ℝ) ≤ 3 * b) (by linarith)
    linarith
  · rcases le_total a c with hac | hca
    · have h1 := hα.monotoneOn habc (by linarith : (0 : ℝ) ≤ 3 * c) (by linarith)
      linarith
    · have h1 := hα.monotoneOn habc (by linarith : (0 : ℝ) ≤ 3 * a) (by linarith)
      linarith
  · have h1 := hα.monotoneOn habc (by linarith : (0 : ℝ) ≤ 3 * a) (by linarith)
    linarith

/-- Two-term weak triangle inequality for class-$\mathcal{K}_\infty$ functions. -/
theorem IsClassKInf.apply_add_le (hα : IsClassKInf α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α (a + b) ≤ α (2 * a) + α (2 * b) :=
  hα.isClassK.apply_add_le ha hb

/-- Three-term weak triangle inequality for class-$\mathcal{K}_\infty$ functions. -/
theorem IsClassKInf.apply_add_add_le (hα : IsClassKInf α) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    α (a + b + c) ≤ α (3 * a) + α (3 * b) + α (3 * c) :=
  hα.isClassK.apply_add_add_le ha hb hc

end WeakTriangle

end ODE

namespace Dynamics

section DiscreteClassKL

/-- Discrete-time class $\mathcal{KL}$: `β : ℝ → ℕ → ℝ` is `ODE.IsClassK` in its first argument
for every `k : ℕ`, and antitone tending to `0` as `k → ∞` for every `0 ≤ r`. -/
def IsDiscreteClassKL (β : ℝ → ℕ → ℝ) : Prop :=
  (∀ k : ℕ, ODE.IsClassK (fun r ↦ β r k)) ∧
    (∀ r, 0 ≤ r → Antitone (fun k ↦ β r k) ∧ Tendsto (fun k ↦ β r k) atTop (𝓝 0))

/-- Definitional characterization of `Dynamics.IsDiscreteClassKL`. -/
theorem isDiscreteClassKL_def (β : ℝ → ℕ → ℝ) :
    IsDiscreteClassKL β =
      ((∀ k : ℕ, ODE.IsClassK (fun r ↦ β r k)) ∧
        (∀ r, 0 ≤ r → Antitone (fun k ↦ β r k) ∧ Tendsto (fun k ↦ β r k) atTop (𝓝 0))) := by rfl

@[simp, grind =] theorem isDiscreteClassKL_iff {β : ℝ → ℕ → ℝ} :
    IsDiscreteClassKL β ↔
      (∀ k : ℕ, ODE.IsClassK (fun r ↦ β r k)) ∧
        (∀ r, 0 ≤ r → Antitone (fun k ↦ β r k) ∧ Tendsto (fun k ↦ β r k) atTop (𝓝 0)) :=
  Iff.rfl

namespace IsDiscreteClassKL

variable {β β₁ β₂ : ℝ → ℕ → ℝ}

/-- Every time slice `r ↦ β r k` of a discrete class-$\mathcal{KL}$ function belongs to
`ODE.IsClassK`. -/
theorem isClassK_left (h : IsDiscreteClassKL β) (k : ℕ) : ODE.IsClassK (fun r ↦ β r k) := h.1 k

/-- Every nonnegative spatial slice `k ↦ β r k` (`0 ≤ r`) is antitone on `ℕ`. -/
theorem antitone_right (h : IsDiscreteClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Antitone (fun k ↦ β r k) := (h.2 r hr).1

/-- Every nonnegative spatial slice `k ↦ β r k` (`0 ≤ r`) tends to `0` as `k → ∞`. -/
theorem tendsto_right (h : IsDiscreteClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k ↦ β r k) atTop (𝓝 0) := (h.2 r hr).2

/-- A discrete class-$\mathcal{KL}$ function vanishes at `r = 0` for every `k : ℕ`. -/
theorem map_zero_left (h : IsDiscreteClassKL β) (k : ℕ) : β 0 k = 0 :=
  (h.isClassK_left k).map_zero

/-- A discrete class-$\mathcal{KL}$ function is nonnegative for `0 ≤ r` and every `k : ℕ`. -/
theorem nonneg (h : IsDiscreteClassKL β) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ β r k :=
  (h.isClassK_left k).nonneg hr

/-- Monotonicity of `Dynamics.IsDiscreteClassKL` in its spatial argument on `[0, ∞)`. -/
theorem mono_left (h : IsDiscreteClassKL β) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂)
    (k : ℕ) : β r₁ k ≤ β r₂ k :=
  (h.isClassK_left k).monotoneOn hr₁ (hr₁.trans hrr) hrr

/-- Antitonicity of `Dynamics.IsDiscreteClassKL` in its discrete-time argument for `0 ≤ r`. -/
theorem anti_right (h : IsDiscreteClassKL β) {r : ℝ} (hr : 0 ≤ r) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    β r k₂ ≤ β r k₁ :=
  h.antitone_right hr hk

/-- Combined spatial-monotone and time-antitone comparison inequality for
`Dynamics.IsDiscreteClassKL`. -/
theorem le_of_le_of_ge (h : IsDiscreteClassKL β) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) : β r₁ k₁ ≤ β r₂ k₂ :=
  (h.anti_right hr₁ hk).trans (h.mono_left hr₁ hrr k₂)

/-- Discrete class $\mathcal{KL}$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsDiscreteClassKL β) {c : ℝ} (hc : 0 < c) :
    IsDiscreteClassKL (fun r k ↦ c * β r k) :=
  ⟨fun k ↦ (h.isClassK_left k).const_mul hc, fun r hr ↦
    ⟨fun _ _ hk ↦ mul_le_mul_of_nonneg_left (h.anti_right hr hk) hc.le,
      by simpa only [mul_zero] using (h.tendsto_right hr).const_mul c⟩⟩

/-- Discrete class $\mathcal{KL}$ is closed under pointwise addition. -/
theorem add (h₁ : IsDiscreteClassKL β₁) (h₂ : IsDiscreteClassKL β₂) :
    IsDiscreteClassKL (fun r k ↦ β₁ r k + β₂ r k) :=
  ⟨fun k ↦ (h₁.isClassK_left k).add (h₂.isClassK_left k), fun r hr ↦
    ⟨fun _ _ hk ↦ add_le_add (h₁.anti_right hr hk) (h₂.anti_right hr hk),
      by simpa only [add_zero] using (h₁.tendsto_right hr).add (h₂.tendsto_right hr)⟩⟩

/-- Precomposition in the spatial argument by class $\mathcal{K}$ preserves
`Dynamics.IsDiscreteClassKL`. -/
theorem comp_left (h : IsDiscreteClassKL β) {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) :
    IsDiscreteClassKL (fun r k ↦ β (γ r) k) :=
  ⟨fun k ↦ (h.isClassK_left k).comp hγ, fun _ hr ↦
    ⟨h.antitone_right (hγ.nonneg hr), h.tendsto_right (hγ.nonneg hr)⟩⟩

/-- Postcomposition by class $\mathcal{K}$ preserves `Dynamics.IsDiscreteClassKL`. -/
theorem comp_outer {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) (h : IsDiscreteClassKL β) :
    IsDiscreteClassKL (fun r k ↦ γ (β r k)) := by
  refine ⟨fun k ↦ hγ.comp (h.isClassK_left k), fun r hr ↦ ⟨fun k₁ k₂ hk ↦
    hγ.monotoneOn (h.nonneg hr k₂) (h.nonneg hr k₁) (h.anti_right hr hk), ?_⟩⟩
  have hlim : Tendsto (fun k ↦ β r k) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.tendsto_right hr)
      (Eventually.of_forall fun k ↦ h.nonneg hr k)
  simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim

end IsDiscreteClassKL

end DiscreteClassKL

end Dynamics

namespace ODE

/-- Restricting a continuous-time `ODE.IsClassKL` function to `ℕ` yields a
`Dynamics.IsDiscreteClassKL` function. -/
theorem IsClassKL.isDiscreteClassKL {β : ℝ → ℝ → ℝ} (h : IsClassKL β) :
    Dynamics.IsDiscreteClassKL (fun r k ↦ β r (k : ℝ)) :=
  ⟨fun k ↦ h.isClassK_left (Nat.cast_nonneg k), fun _ hr ↦
    ⟨fun _ _ hle ↦ h.antitoneOn_right hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hle),
      (h.tendsto_right hr).comp tendsto_natCast_atTop_atTop⟩⟩

end ODE

namespace Dynamics

section DiscreteClassKLFamilies

/-- Geometrically damped linear gains `(r, k) ↦ C * r * μ ^ k` (`0 < C`, `0 < μ < 1`) belong to
`Dynamics.IsDiscreteClassKL`. -/
theorem isDiscreteClassKL_mul_pow {C μ : ℝ} (hC : 0 < C) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    IsDiscreteClassKL (fun r (k : ℕ) ↦ C * r * μ ^ k) := by
  refine ⟨fun k ↦ ?_, fun r hr ↦ ⟨fun _ _ hk ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hμ0.le hμ1.le hk) (mul_nonneg hC.le hr), ?_⟩⟩
  · convert ODE.isClassK_mul_left (mul_pos hC (pow_pos hμ0 k)) using 1; ext r; ring
  · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).const_mul (C * r)

/-- Exponentially damped discrete gains `(r, k) ↦ C * r * Real.exp (-c * k)` (`0 < C`, `0 < c`)
belong to `Dynamics.IsDiscreteClassKL`. -/
theorem isDiscreteClassKL_mul_exp {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    IsDiscreteClassKL (fun r (k : ℕ) ↦ C * r * Real.exp (-c * (k : ℝ))) :=
  (ODE.isClassKL_mul_exp hC hc).isDiscreteClassKL

/-- **Contraction iteration theorem**: for any `η : ℝ → ℝ` that is continuous on `[0, ∞)`, satisfies
`η 0 = 0`, `StrictMonoOn η (Ici 0)` (i.e. `ODE.IsClassK η`), and strictly contracts positive inputs
`∀ r > 0, η r < r`, the iterate map `(r, k) ↦ η^[k] r` belongs to `Dynamics.IsDiscreteClassKL`. -/
theorem isDiscreteClassKL_of_iterate {η : ℝ → ℝ} (hcont : ContinuousOn η (Ici 0)) (hzero : η 0 = 0)
    (hmono : StrictMonoOn η (Ici 0)) (hdec : ∀ r : ℝ, 0 < r → η r < r) :
    IsDiscreteClassKL (fun r (k : ℕ) ↦ η^[k] r) := by
  have hη : ODE.IsClassK η := ⟨hcont, hzero, hmono⟩
  have hη_le : ∀ r : ℝ, 0 ≤ r → η r ≤ r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · exact hzero.le
    · exact (hdec r hpos).le
  have hK : ∀ k : ℕ, ODE.IsClassK (fun r ↦ η^[k] r) := fun k ↦ by
    induction k with
    | zero => exact ODE.isClassK_id
    | succ k ih =>
      simpa only [Function.iterate_succ_apply', Function.comp_def] using hη.comp ih
  refine ⟨hK, fun r hr ↦ ?_⟩
  have ha_nonneg : ∀ k : ℕ, 0 ≤ η^[k] r := fun k ↦ (hK k).nonneg hr
  have ha_anti : Antitone (fun k : ℕ ↦ η^[k] r) := antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact hη_le _ (ha_nonneg k)
  refine ⟨ha_anti, ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ η^[k] r) atTop (𝓝 (⨅ k, η^[k] r)) :=
    tendsto_atTop_ciInf ha_anti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ ha_nonneg k⟩
  let L : ℝ := ⨅ k : ℕ, η^[k] r
  have hL_nonneg : 0 ≤ L := le_ciInf ha_nonneg
  have hlim_within : Tendsto (fun k : ℕ ↦ η^[k] r) atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall ha_nonneg)
  have hcomp : Tendsto (fun k : ℕ ↦ η (η^[k] r)) atTop (𝓝 (η L)) :=
    (hcont L hL_nonneg).tendsto.comp hlim_within
  have hshift : Tendsto (fun k : ℕ ↦ η (η^[k] r)) atTop (𝓝 L) := by
    simp_rw [← Function.iterate_succ_apply']
    exact (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hfix : η L = L := tendsto_nhds_unique hcomp hshift
  have hL_zero : L = 0 := by
    rcases eq_or_lt_of_le hL_nonneg with h0 | hpos
    · exact h0.symm
    · exact False.elim ((hdec L hpos).ne hfix)
  rw [show (⨅ k : ℕ, η^[k] r) = 0 from hL_zero] at hlim
  exact hlim

/-- Positive witness for `Dynamics.IsDiscreteClassKL`: `(r, k) ↦ r * (1 / 2) ^ k`. -/
theorem isDiscreteClassKL_half_pow_witness :
    IsDiscreteClassKL (fun r (k : ℕ) ↦ r * (1 / 2 : ℝ) ^ k) := by
  simpa using isDiscreteClassKL_mul_pow zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)

/-- Negative witness for `Dynamics.IsDiscreteClassKL`: `(r, k) ↦ r` does not decay to `0`. -/
theorem not_isDiscreteClassKL_const_witness : ¬ IsDiscreteClassKL (fun (r : ℝ) (_ : ℕ) ↦ r) :=
  fun h ↦ by
    have h0 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (h.tendsto_right zero_le_one)
    norm_num at h0

end DiscreteClassKLFamilies

/-! ## 2. Uncertain Discrete-Time Trajectories and Guarded Disturbance Sup-Norm -/

section UncertainTrajectories

variable {E D : Type*}

/-- Autonomous discrete-time uncertain state rollout `k ↦ uncertainRollout F x₀ d k` defined by
`uncertainRollout F x₀ d 0 = x₀` and
`uncertainRollout F x₀ d (k + 1) = F (uncertainRollout F x₀ d k) (d k)`. -/
def uncertainRollout (F : E → D → E) (x₀ : E) (d : ℕ → D) : ℕ → E
  | 0 => x₀
  | k + 1 => F (uncertainRollout F x₀ d k) (d k)

/-- Structural `Nat.rec` characterization of `Dynamics.uncertainRollout`. -/
theorem uncertainRollout_def (F : E → D → E) (x₀ : E) (d : ℕ → D) :
    uncertainRollout F x₀ d = Nat.rec x₀ (fun k xk ↦ F xk (d k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [uncertainRollout, ih]

@[simp, grind =] lemma uncertainRollout_zero (F : E → D → E) (x₀ : E) (d : ℕ → D) :
    uncertainRollout F x₀ d 0 = x₀ := by rfl

@[simp, grind =] lemma uncertainRollout_succ (F : E → D → E) (x₀ : E) (d : ℕ → D) (k : ℕ) :
    uncertainRollout F x₀ d (k + 1) = F (uncertainRollout F x₀ d k) (d k) := by rfl

/-- Exact bridge from `Dynamics.uncertainRollout` to `PaperLib.Dynamics.stateRollout`. -/
theorem uncertainRollout_eq_stateRollout (F : E → D → E) (x₀ : E) (d : ℕ → D) :
    uncertainRollout F x₀ d = stateRollout (fun _ ↦ F) x₀ d := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih]

/-- Strict causality of `Dynamics.uncertainRollout` with respect to disturbances `d t` (`t < k`). -/
theorem uncertainRollout_congr (F : E → D → E) {x₀ : E} {d₁ d₂ : ℕ → D} {k : ℕ}
    (hd : ∀ t < k, d₁ t = d₂ t) :
    uncertainRollout F x₀ d₁ k = uncertainRollout F x₀ d₂ k := by
  rw [uncertainRollout_eq_stateRollout, uncertainRollout_eq_stateRollout]
  exact stateRollout_congr_control hd

/-- Markov semigroup time-shift property for `Dynamics.uncertainRollout`. -/
theorem uncertainRollout_add (F : E → D → E) (x₀ : E) (d : ℕ → D) (m n : ℕ) :
    uncertainRollout F x₀ d (m + n) =
      uncertainRollout F (uncertainRollout F x₀ d m) (fun k ↦ d (m + k)) n := by
  simp only [uncertainRollout_eq_stateRollout]
  exact stateRollout_add (fun _ ↦ F) x₀ d m n

/-- Robust positive invariance keeps every step of `Dynamics.uncertainRollout` inside `Γ`. -/
theorem uncertainRollout_mem_of_isRobustPositiveInvariantSet {F : E → D → E} {Γ : Set E}
    {Ω : Set D} (hinv : IsRobustPositiveInvariantSet F univ Ω Γ) {x₀ : E} (hx₀ : x₀ ∈ Γ)
    {d : ℕ → D} {k : ℕ} (hd : ∀ j < k, d j ∈ Ω) :
    uncertainRollout F x₀ d k ∈ Γ := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [uncertainRollout_succ]
    exact hinv.step_mem (ih fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) (hd k (Nat.lt_succ_self k))

end UncertainTrajectories

section DisturbanceSup

variable {D : Type*} [NormedAddCommGroup D]

/-- Guarded prefix disturbance supremum `‖d_{[0, k - 1]} - d₀‖`, returning `0` at `k = 0` and
`max_{0 ≤ j < k} ‖d j - d₀‖` for `k ≥ 1`. -/
noncomputable def disturbancePrefixSup (d : ℕ → D) (d₀ : D) (k : ℕ) : ℝ :=
  if h : k = 0 then 0 else ((Finset.range k).image (fun j ↦ ‖d j - d₀‖)).max'
    ⟨‖d 0 - d₀‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h), rfl⟩⟩

/-- Definitional characterization of `Dynamics.disturbancePrefixSup`. -/
theorem disturbancePrefixSup_def (d : ℕ → D) (d₀ : D) (k : ℕ) :
    disturbancePrefixSup d d₀ k =
      if h : k = 0 then 0 else ((Finset.range k).image (fun j ↦ ‖d j - d₀‖)).max'
        ⟨‖d 0 - d₀‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h), rfl⟩⟩ :=
  by rfl

@[simp, grind =] theorem disturbancePrefixSup_zero (d : ℕ → D) (d₀ : D) :
    disturbancePrefixSup d d₀ 0 = 0 := by simp [disturbancePrefixSup]

/-- `Dynamics.disturbancePrefixSup` is everywhere nonnegative. -/
theorem disturbancePrefixSup_nonneg (d : ℕ → D) (d₀ : D) (k : ℕ) :
    0 ≤ disturbancePrefixSup d d₀ k := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [disturbancePrefixSup, hk, ↓reduceDIte]
    exact (norm_nonneg (d 0 - d₀)).trans
      (Finset.le_max' ((Finset.range k).image (fun j ↦ ‖d j - d₀‖)) ‖d 0 - d₀‖
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk), rfl⟩))

/-- Every prefix disturbance norm `‖d j - d₀‖` (`j < k`) is bounded by
`Dynamics.disturbancePrefixSup d d₀ k`. -/
theorem norm_sub_le_disturbancePrefixSup (d : ℕ → D) (d₀ : D) {j k : ℕ} (hjk : j < k) :
    ‖d j - d₀‖ ≤ disturbancePrefixSup d d₀ k := by
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hjk)
  simp only [disturbancePrefixSup, hk, ↓reduceDIte]
  exact Finset.le_max' ((Finset.range k).image (fun i ↦ ‖d i - d₀‖)) ‖d j - d₀‖
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, rfl⟩)

/-- Characterization of `Dynamics.disturbancePrefixSup d d₀ k ≤ M` for `0 ≤ M`. -/
theorem disturbancePrefixSup_le_iff (d : ℕ → D) (d₀ : D) {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    disturbancePrefixSup d d₀ k ≤ M ↔ ∀ j < k, ‖d j - d₀‖ ≤ M := by
  refine ⟨fun h j hj ↦ (norm_sub_le_disturbancePrefixSup d d₀ hj).trans h, fun h ↦ ?_⟩
  by_cases hk : k = 0
  · simp [hk, hM]
  · simp only [disturbancePrefixSup, hk, ↓reduceDIte]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact h j (Finset.mem_range.mp hj)

/-- `Dynamics.disturbancePrefixSup d d₀` is monotone nondecreasing in the horizon `k`. -/
theorem disturbancePrefixSup_monotone (d : ℕ → D) (d₀ : D) :
    Monotone (disturbancePrefixSup d d₀) := fun _ k₂ hk ↦
  (disturbancePrefixSup_le_iff d d₀ (disturbancePrefixSup_nonneg d d₀ k₂)).mpr fun _ hj ↦
    norm_sub_le_disturbancePrefixSup d d₀ (lt_of_lt_of_le hj hk)

/-- One-step recursion for `Dynamics.disturbancePrefixSup`. -/
theorem disturbancePrefixSup_succ (d : ℕ → D) (d₀ : D) (k : ℕ) :
    disturbancePrefixSup d d₀ (k + 1) = max (disturbancePrefixSup d d₀ k) ‖d k - d₀‖ := by
  refine le_antisymm ?_ (max_le (disturbancePrefixSup_monotone d d₀ (Nat.le_succ k))
    (norm_sub_le_disturbancePrefixSup d d₀ (Nat.lt_succ_self k)))
  rw [disturbancePrefixSup_le_iff d d₀ (le_max_of_le_left (disturbancePrefixSup_nonneg d d₀ k))]
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact (norm_sub_le_disturbancePrefixSup d d₀ hlt).trans (le_max_left _ _)
  · exact le_max_right _ _

@[simp, grind =] theorem disturbancePrefixSup_const (d₀ : D) (k : ℕ) :
    disturbancePrefixSup (fun _ ↦ d₀) d₀ k = 0 :=
  le_antisymm ((disturbancePrefixSup_le_iff _ d₀ le_rfl).mpr fun _ _ ↦ by simp)
    (disturbancePrefixSup_nonneg _ d₀ k)

end DisturbanceSup

end Dynamics
