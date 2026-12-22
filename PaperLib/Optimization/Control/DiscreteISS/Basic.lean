module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Discrete-Time Input-to-State Stability, Lyapunov Theorems, and Cascades

Discrete-time input-to-state stability (ISS) on seminormed additive commutative groups over
`PaperLib.Dynamics.stateRollout` and `ODE.IsClassK`/`ODE.IsClassKInf`/`ODE.IsClassKL`, proved under
standard Lean axioms:

1. `Dynamics.IsDiscreteISSAt`, `Dynamics.HasDiscreteISS`, `Dynamics.IsDiscreteISSLyapunovAt`
   (`_def`, `@[simp, grind =]` `_iff`, monotonicity, and trajectory API).
2. `Dynamics.exists_isClassKL_of_uniform_decay` (uniform family $\mathcal{KL}$-envelope theorem).
3. `Dynamics.isDiscreteISS_of_multiStepLyapunov`, `Dynamics.dwell_lyapunov_trajectory_iss`, and
   `Dynamics.isDiscreteISS_of_isDiscreteISSLyapunov` (discrete-time ISS Lyapunov sufficiency).
4. `Dynamics.isDiscreteISS_cascade`, `Dynamics.isDiscreteISS_cascade_of_lipschitz`, and
   `Dynamics.hasDiscreteISS_cascade_prod`.
5. `Dynamics.witness_linear_contraction_isDiscreteISS` and
   `Dynamics.witness_bounded_q_not_hasDiscreteISS`.

## Main declarations

- `Dynamics.IsDiscreteISSAt`, `Dynamics.HasDiscreteISS`, `Dynamics.IsDiscreteISSLyapunovAt`.
- `Dynamics.exists_isClassKL_of_uniform_decay`, `Dynamics.isDiscreteISS_of_multiStepLyapunov`,
  `Dynamics.isDiscreteISS_of_isDiscreteISSLyapunov`, `Dynamics.dwell_lyapunov_trajectory_iss`.
- `Dynamics.isDiscreteISS_cascade`, `Dynamics.isDiscreteISS_cascade_of_lipschitz`,
  `Dynamics.hasDiscreteISS_cascade_prod`.
- `Dynamics.witness_linear_contraction_isDiscreteISS`,
  `Dynamics.witness_bounded_q_not_hasDiscreteISS`.

## References

* Claus Danielson, Scott A. Bortoff, Ankush Chakrabarty, *Extremum Seeking Control with an
  Adaptive Gain Based On Gradient Estimation Error*, arXiv:2107.01176 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open PaperLib.Dynamics (stateRollout stateRollout_zero stateRollout_succ stateRollout_add)

namespace Dynamics

/-! ### Private $\mathcal{K}_\infty$ inverse and comparison helpers -/

private noncomputable def invKInf (α : ℝ → ℝ) (_ : ODE.IsClassKInf α) (y : ℝ) : ℝ :=
  if 0 ≤ y then Function.invFunOn α (Ici 0) y else 0

private lemma exists_eq_of_isClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ Ici (0 : ℝ), α x = y := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hα.tendsto_atTop.eventually_ge_atTop y)
  exact (intermediate_value_Icc (le_max_right R 0)
    (hα.isClassK.continuousOn.mono Icc_subset_Ici_self)
    ⟨by rwa [hα.isClassK.map_zero], hR _ (le_max_left R 0)⟩).imp fun _ hx ↦ ⟨hx.1.1, hx.2⟩

private lemma invKInf_mem_Ici {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    invKInf α hα y ∈ Ici (0 : ℝ) := by
  simp only [invKInf, hy, ↓reduceIte]; exact Function.invFunOn_mem (exists_eq_of_isClassKInf hα hy)

private lemma apply_invKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    α (invKInf α hα y) = y := by
  simp only [invKInf, hy, ↓reduceIte]; exact Function.invFunOn_eq (exists_eq_of_isClassKInf hα hy)

private lemma invKInf_apply {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x : ℝ} (hx : 0 ≤ x) :
    invKInf α hα (α x) = x :=
  hα.isClassK.strictMonoOn.injOn (invKInf_mem_Ici hα (hα.isClassK.nonneg hx)) hx
    (apply_invKInf hα (hα.isClassK.nonneg hx))

private lemma invKInf_strictMonoOn {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    StrictMonoOn (invKInf α hα) (Ici 0) := fun y₁ hy₁ y₂ hy₂ _ ↦ by_contra fun hnot ↦ by
  have hm := hα.isClassK.monotoneOn
    (invKInf_mem_Ici hα hy₂) (invKInf_mem_Ici hα hy₁) (not_lt.mp hnot)
  rw [apply_invKInf hα hy₂, apply_invKInf hα hy₁] at hm; linarith

private lemma isClassKInf_invKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKInf (invKInf α hα) := by
  refine ⟨⟨fun y₀ hy₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_,
      by simpa [hα.isClassK.map_zero] using invKInf_apply hα le_rfl, invKInf_strictMonoOn hα⟩,
    tendsto_atTop_atTop.mpr fun M ↦ ⟨α (max M 0), fun y hy ↦ (le_max_left M 0).trans <| by
      simpa [invKInf_apply hα (le_max_right M 0)] using (invKInf_strictMonoOn hα).monotoneOn
        (hα.isClassK.nonneg (le_max_right M 0))
        ((hα.isClassK.nonneg (le_max_right M 0)).trans hy) hy⟩⟩
  let x₀ := invKInf α hα y₀
  have hx₀ : 0 ≤ x₀ := invKInf_mem_Ici hα hy₀; have hx₀_app : α x₀ = y₀ := apply_invKInf hα hy₀
  rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
  · refine ⟨α ε, hα.isClassK.pos hε, fun y hy hd ↦ ?_⟩
    have hlt := invKInf_strictMonoOn hα hy (hα.isClassK.nonneg hε.le)
      (by simpa [Real.dist_eq, abs_of_nonneg hy] using hd)
    rw [invKInf_apply hα hε.le] at hlt
    have hz : invKInf α hα 0 = 0 := by simpa [hα.isClassK.map_zero] using invKInf_apply hα le_rfl
    simpa [Real.dist_eq, hz, abs_of_nonneg (invKInf_mem_Ici hα hy)] using hlt
  · have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀ fun h ↦ by
      rw [← h, hα.isClassK.map_zero] at hx₀_app; linarith
    let a := max 0 (x₀ - ε / 2); let b := x₀ + ε / 2
    have ha0 : 0 ≤ a := le_max_left _ _; have hb0 : 0 ≤ b := by dsimp [b]; linarith
    refine ⟨min (y₀ - α a) (α b - y₀), lt_min (sub_pos.mpr <| by
        simpa [hx₀_app] using hα.isClassK.strictMonoOn ha0 hx₀ (max_lt hx₀_pos (by linarith)))
      (sub_pos.mpr <| by
        simpa [hx₀_app] using hα.isClassK.strictMonoOn hx₀ hb0 (by dsimp [b]; linarith)),
      fun y hy hd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hd ⊢
    have hlo : a < invKInf α hα y := by
      simpa [invKInf_apply hα ha0] using invKInf_strictMonoOn hα (hα.isClassK.nonneg ha0) hy
        (by linarith [min_le_left (y₀ - α a) (α b - y₀)])
    have hhi : invKInf α hα y < b := by
      simpa [invKInf_apply hα hb0] using invKInf_strictMonoOn hα hy (hα.isClassK.nonneg hb0)
        (by linarith [min_le_right (y₀ - α a) (α b - y₀)])
    exact ⟨by linarith [le_max_right 0 (x₀ - ε / 2)], by dsimp [b] at hhi; linarith⟩

private lemma le_invKInf_of_le {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : α x ≤ y) : x ≤ invKInf α hα y := by
  simpa [invKInf_apply hα hx] using
    (invKInf_strictMonoOn hα).monotoneOn (hα.isClassK.nonneg hx) hy hle

private lemma invKInf_le_of_le {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ α y) : invKInf α hα x ≤ y := by
  simpa [invKInf_apply hα hy] using
    (invKInf_strictMonoOn hα).monotoneOn hx (hα.isClassK.nonneg hy) hle

private lemma invKInf_max_le {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : invKInf α hα (max a b) ≤ invKInf α hα a + invKInf α hα b := by
  have ha0 : 0 ≤ invKInf α hα a := invKInf_mem_Ici hα ha
  have hb0 : 0 ≤ invKInf α hα b := invKInf_mem_Ici hα hb
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith
  · rw [max_eq_left hba]; linarith

private lemma classK_add_le_max_two {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : γ (a + b) ≤ γ (2 * a) + γ (2 * b) := by
  have h1 := hγ.monotoneOn (add_nonneg ha hb) (le_trans (by linarith) (le_max_left (2 * a) (2 * b)))
    (by rcases le_total a b with _ | _ <;> [exact le_trans (by linarith) (le_max_right _ _);
      exact le_trans (by linarith) (le_max_left _ _)])
  rcases le_total (2 * a) (2 * b) with hab | hba
  · rw [max_eq_right hab] at h1; linarith [hγ.nonneg (by linarith : 0 ≤ 2 * a)]
  · rw [max_eq_left hba] at h1; linarith [hγ.nonneg (by linarith : 0 ≤ 2 * b)]

/-! ### 1. Discrete-time ISS and ISS Lyapunov predicates -/

section Definitions
variable {E D : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup D]

/-- Discrete-time Input-to-State Stability (ISS) for `x_{t+1} = f x_t d_t` about `xStar : E`. -/
def IsDiscreteISSAt (f : E → D → E) (xStar : E) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) : Prop :=
  ODE.IsClassKL β ∧ ODE.IsClassK γ ∧ ∀ (x₀ : E) (d : ℕ → D), BddAbove (Set.range fun s ↦ ‖d s‖) →
    ∀ t : ℕ, ‖stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar‖ ≤
      β ‖x₀ - xStar‖ t + γ (sSup (Set.range fun s ↦ ‖d s‖))

/-- Definitional characterization of `Dynamics.IsDiscreteISSAt`. -/
theorem isDiscreteISSAt_def (f : E → D → E) (xStar : E) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) :
    IsDiscreteISSAt f xStar β γ = (ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : E) (d : ℕ → D), BddAbove (Set.range fun s ↦ ‖d s‖) → ∀ t : ℕ,
        ‖stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar‖ ≤
          β ‖x₀ - xStar‖ t + γ (sSup (Set.range fun s ↦ ‖d s‖))) := rfl

/-- Unfolding equivalence for `Dynamics.IsDiscreteISSAt`. -/
@[simp, grind =]
theorem isDiscreteISSAt_iff {f : E → D → E} {xStar : E} {β : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} :
    IsDiscreteISSAt f xStar β γ ↔ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : E) (d : ℕ → D), BddAbove (Set.range fun s ↦ ‖d s‖) → ∀ t : ℕ,
        ‖stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar‖ ≤
          β ‖x₀ - xStar‖ t + γ (sSup (Set.range fun s ↦ ‖d s‖)) := Iff.rfl

/-- Existential discrete-time ISS property for `x_{t+1} = f x_t d_t` about `xStar : E`. -/
def HasDiscreteISS (f : E → D → E) (xStar : E) : Prop := ∃ β γ, IsDiscreteISSAt f xStar β γ

/-- Definitional characterization of `Dynamics.HasDiscreteISS`. -/
theorem hasDiscreteISS_def (f : E → D → E) (xStar : E) :
    HasDiscreteISS f xStar = ∃ β γ, IsDiscreteISSAt f xStar β γ := rfl

/-- Unfolding equivalence for `Dynamics.HasDiscreteISS`. -/
@[simp, grind =]
theorem hasDiscreteISS_iff {f : E → D → E} {xStar : E} :
    HasDiscreteISS f xStar ↔ ∃ β γ, IsDiscreteISSAt f xStar β γ := Iff.rfl

/-- Discrete-time ISS Lyapunov certificate for `x_{t+1} = f x_t d_t` about `xStar : E`. -/
def IsDiscreteISSLyapunovAt (f : E → D → E) (xStar : E) (V : E → ℝ) (p_lo p_hi q σ : ℝ → ℝ) :
    Prop :=
  ODE.IsClassKInf p_lo ∧ ODE.IsClassKInf p_hi ∧ ODE.IsClassKInf q ∧ ODE.IsClassK σ ∧
    (∀ z : E, p_lo ‖z‖ ≤ V z ∧ V z ≤ p_hi ‖z‖) ∧
    (∀ (x : E) (d : D), V (f x d - xStar) - V (x - xStar) ≤ -q ‖x - xStar‖ + σ ‖d‖)

/-- Definitional characterization of `Dynamics.IsDiscreteISSLyapunovAt`. -/
theorem isDiscreteISSLyapunovAt_def (f : E → D → E) (xStar : E) (V : E → ℝ)
    (p_lo p_hi q σ : ℝ → ℝ) :
    IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ =
      (ODE.IsClassKInf p_lo ∧ ODE.IsClassKInf p_hi ∧ ODE.IsClassKInf q ∧ ODE.IsClassK σ ∧
        (∀ z : E, p_lo ‖z‖ ≤ V z ∧ V z ≤ p_hi ‖z‖) ∧
        (∀ (x : E) (d : D), V (f x d - xStar) - V (x - xStar) ≤ -q ‖x - xStar‖ + σ ‖d‖)) := rfl

/-- Unfolding equivalence for `Dynamics.IsDiscreteISSLyapunovAt`. -/
@[simp, grind =]
theorem isDiscreteISSLyapunovAt_iff {f : E → D → E} {xStar : E} {V : E → ℝ}
    {p_lo p_hi q σ : ℝ → ℝ} :
    IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ ↔
      ODE.IsClassKInf p_lo ∧ ODE.IsClassKInf p_hi ∧ ODE.IsClassKInf q ∧ ODE.IsClassK σ ∧
        (∀ z : E, p_lo ‖z‖ ≤ V z ∧ V z ≤ p_hi ‖z‖) ∧
        (∀ (x : E) (d : D), V (f x d - xStar) - V (x - xStar) ≤ -q ‖x - xStar‖ + σ ‖d‖) :=
  Iff.rfl

section ISSAPI
variable {f : E → D → E} {xStar : E} {β β' : ℝ → ℝ → ℝ} {γ γ' : ℝ → ℝ}
lemma IsDiscreteISSAt.isClassKL (h : IsDiscreteISSAt f xStar β γ) : ODE.IsClassKL β := h.1

lemma IsDiscreteISSAt.isClassK (h : IsDiscreteISSAt f xStar β γ) : ODE.IsClassK γ := h.2.1

lemma IsDiscreteISSAt.hasDiscreteISS (h : IsDiscreteISSAt f xStar β γ) : HasDiscreteISS f xStar :=
  ⟨β, γ, h⟩

lemma IsDiscreteISSAt.norm_sub_le (h : IsDiscreteISSAt f xStar β γ) (x₀ : E) (d : ℕ → D)
    (hbdd : BddAbove (Set.range fun s ↦ ‖d s‖)) (t : ℕ) :
    ‖stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar‖ ≤
      β ‖x₀ - xStar‖ t + γ (sSup (Set.range fun s ↦ ‖d s‖)) := h.2.2 x₀ d hbdd t

lemma IsDiscreteISSAt.norm_sub_le_of_forall_le (h : IsDiscreteISSAt f xStar β γ) (x₀ : E)
    (d : ℕ → D) {M : ℝ} (hM : ∀ s : ℕ, ‖d s‖ ≤ M) (t : ℕ) :
    ‖stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar‖ ≤ β ‖x₀ - xStar‖ t + γ M := by
  have hbdd : BddAbove (Set.range fun s ↦ ‖d s‖) := ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have hsn := (norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hsl := csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact hM s)
  exact (h.norm_sub_le x₀ d hbdd t).trans
    (add_le_add le_rfl (h.isClassK.monotoneOn hsn (hsn.trans hsl) hsl))

lemma IsDiscreteISSAt.norm_sub_le_zero_disturbance (h : IsDiscreteISSAt f xStar β γ) (x₀ : E)
    (t : ℕ) :
    ‖stateRollout (fun _ x u ↦ f x u) x₀ (fun _ ↦ (0 : D)) t - xStar‖ ≤ β ‖x₀ - xStar‖ t := by
  simpa [h.isClassK.map_zero] using
    h.norm_sub_le_of_forall_le x₀ (fun _ ↦ (0 : D)) (M := 0) (fun _ ↦ by simp) t

lemma IsDiscreteISSAt.tendsto_zero_of_zero_disturbance (h : IsDiscreteISSAt f xStar β γ) (x₀ : E) :
    Tendsto (fun t : ℕ ↦ ‖stateRollout (fun _ x u ↦ f x u) x₀ (fun _ ↦ (0 : D)) t - xStar‖)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (h.norm_sub_le_zero_disturbance x₀)
    ((h.isClassKL.tendsto_right (norm_nonneg _)).comp tendsto_natCast_atTop_atTop)

lemma IsDiscreteISSAt.mono (h : IsDiscreteISSAt f xStar β γ) (hβ' : ODE.IsClassKL β')
    (hγ' : ODE.IsClassK γ') (hβ_le : ∀ r t, 0 ≤ r → 0 ≤ t → β r t ≤ β' r t)
    (hγ_le : ∀ r, 0 ≤ r → γ r ≤ γ' r) : IsDiscreteISSAt f xStar β' γ' :=
  ⟨hβ', hγ', fun x₀ d hbdd t ↦ (h.norm_sub_le x₀ d hbdd t).trans (add_le_add
    (hβ_le _ _ (norm_nonneg _) (Nat.cast_nonneg t))
    (hγ_le _ ((norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩))))⟩
end ISSAPI

section LyapunovAPI
variable {f : E → D → E} {xStar : E} {V : E → ℝ} {p_lo p_hi q σ : ℝ → ℝ}
lemma IsDiscreteISSLyapunovAt.isClassKInf_lo
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) : ODE.IsClassKInf p_lo := h.1

lemma IsDiscreteISSLyapunovAt.isClassKInf_hi
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) : ODE.IsClassKInf p_hi := h.2.1

lemma IsDiscreteISSLyapunovAt.isClassKInf_q
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) : ODE.IsClassKInf q := h.2.2.1

lemma IsDiscreteISSLyapunovAt.isClassK_sigma
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) : ODE.IsClassK σ := h.2.2.2.1

lemma IsDiscreteISSLyapunovAt.lower
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) (z : E) :
    p_lo ‖z‖ ≤ V z := (h.2.2.2.2.1 z).1

lemma IsDiscreteISSLyapunovAt.upper
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) (z : E) :
    V z ≤ p_hi ‖z‖ := (h.2.2.2.2.1 z).2

lemma IsDiscreteISSLyapunovAt.nonneg
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) (z : E) :
    0 ≤ V z := (h.isClassKInf_lo.isClassK.nonneg (norm_nonneg z)).trans (h.lower z)

lemma IsDiscreteISSLyapunovAt.map_zero
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) :
    V 0 = 0 := by
  have := h.lower 0; have := h.upper 0
  simp [h.1.isClassK.map_zero, h.2.1.isClassK.map_zero] at *; linarith

lemma IsDiscreteISSLyapunovAt.step_le
    (h : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ)
    (x : E) (d : D) : V (f x d - xStar) - V (x - xStar) ≤ -q ‖x - xStar‖ + σ ‖d‖ :=
  h.2.2.2.2.2 x d
end LyapunovAPI

end Definitions

/-! ### 2. Contractive Envelope Helpers -/

section LyapunovSufficiency

private lemma isClassKInf_min_half {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKInf (fun s ↦ min (s / 2) ((1 / 2) * α s)) := by
  refine ⟨⟨fun s hs ↦ ((continuousOn_id.div_const (2 : ℝ)) s hs).min
      ((continuousOn_const.mul hα.isClassK.continuousOn) s hs),
    by simp [hα.isClassK.map_zero], fun a ha b hb hab ↦ min_lt_min (by linarith)
      (mul_lt_mul_of_pos_left (hα.isClassK.strictMonoOn ha hb hab) (by norm_num))⟩,
    tendsto_atTop.mpr fun B ↦ ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop B,
    (hα.tendsto_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop B]
    with _ h1 h2; exact le_min h1 h2

private noncomputable def envelopeSup (α : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup ((fun u ↦ u - α u) '' Icc 0 s)

private noncomputable def envelopeStep (α : ℝ → ℝ) (s : ℝ) : ℝ :=
  (envelopeSup α s + s) / 2

private lemma exists_max_envelopeSup {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u ∈ Icc (0 : ℝ) s, u - α u = envelopeSup α s ∧
      ∀ v ∈ Icc (0 : ℝ) s, v - α v ≤ u - α u := by
  let φ : ℝ → ℝ := fun u ↦ u - α u
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs⟩
    (continuousOn_id.sub (hα.isClassK.continuousOn.mono Icc_subset_Ici_self))
  exact ⟨u, hu, (le_antisymm (csSup_le ⟨φ 0, 0, ⟨le_rfl, hs⟩, rfl⟩
    (by rintro _ ⟨v, hv, rfl⟩; exact hmax hv))
    (le_csSup ⟨φ u, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩ ⟨u, hu, rfl⟩) :
    envelopeSup α s = φ u).symm, fun _ hv ↦ hmax hv⟩

private lemma envelopeSup_zero {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) : envelopeSup α 0 = 0 := by
  obtain ⟨u, hu, hu_eq, _⟩ := exists_max_envelopeSup hα le_rfl
  simpa [le_antisymm hu.2 hu.1, hα.isClassK.map_zero] using hu_eq.symm

private lemma envelopeSup_lt_self {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {s : ℝ} (hs : 0 < s) :
    envelopeSup α s < s := by
  obtain ⟨u, hu, hu_eq, _⟩ := exists_max_envelopeSup hα hs.le
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [← hu_eq, hα.isClassK.map_zero, sub_zero]; exact hs
  · linarith [hα.isClassK.pos hu_pos, hu.2]

private lemma envelopeSup_mono {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    MonotoneOn (envelopeSup α) (Ici 0) := fun _ hs₁ _ hs₂ hle ↦ by
  obtain ⟨u₁, hu₁, _, _⟩ := exists_max_envelopeSup hα hs₁
  obtain ⟨_, _, _, hmax₂⟩ := exists_max_envelopeSup hα hs₂
  linarith [hmax₂ u₁ ⟨hu₁.1, hu₁.2.trans hle⟩]

private lemma continuousOn_envelopeSup {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ContinuousOn (envelopeSup α) (Ici 0) := fun s₀ hs₀ ↦
  Metric.continuousWithinAt_iff.mpr fun ε hε ↦ by
  let φ : ℝ → ℝ := fun u ↦ u - α u
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_id.sub (hα.isClassK.continuousOn.mono Icc_subset_Ici_self)) :
      UniformContinuousOn φ (Icc 0 (s₀ + 1))) ε hε
  have hdiff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ s₀ + 1 → b - a < δ →
      envelopeSup α b < envelopeSup α a + ε := fun {a b} ha hab hb hba ↦ by
    obtain ⟨u, hu, hu_eq, _⟩ := exists_max_envelopeSup hα (ha.trans hab)
    obtain ⟨w, _, hw_eq, hmax_a⟩ := exists_max_envelopeSup hα ha; let v := min u a
    have hφ_uv := hδ_unif u ⟨hu.1, hu.2.trans hb⟩ v
      ⟨le_min hu.1 ha, (min_le_right _ _).trans (hab.trans hb)⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]; dsimp [v]
        rcases le_total u a with hua | hau
        · rw [min_eq_left hua, sub_self]; exact hδ
        · rw [min_eq_right hau]; linarith [hu.2])
    rw [Real.dist_eq, abs_lt] at hφ_uv; have hφ_va := hmax_a v ⟨le_min hu.1 ha, min_le_right _ _⟩
    dsimp [φ] at hφ_uv hφ_va
    have : envelopeSup α b = φ u := hu_eq.symm; have : envelopeSup α a = φ w := hw_eq.symm; linarith
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hs_le : s ≤ s₀ + 1 := by linarith [(abs_lt.mp hdist).2, min_le_right δ 1]
  rcases le_total s s₀ with hss₀ | hs₀s
  · have := envelopeSup_mono hα hs hs₀ hss₀
    have := hdiff hs hss₀ (by linarith) (by linarith [(abs_lt.mp hdist).1, min_le_left δ 1])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have := envelopeSup_mono hα hs₀ hs hs₀s
    have := hdiff hs₀ hs₀s hs_le (by linarith [(abs_lt.mp hdist).2, min_le_left δ 1])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma isClassKInf_envelopeStep {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKInf (envelopeStep α) := by
  refine ⟨⟨((continuousOn_envelopeSup hα).add continuousOn_id).div_const 2,
    by simp [envelopeStep, envelopeSup_zero hα], fun a ha b hb hab ↦ by
      have := envelopeSup_mono hα ha hb hab.le; dsimp [envelopeStep]; linarith⟩,
    tendsto_atTop.mpr fun B ↦ ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop B,
    eventually_ge_atTop (0 : ℝ)] with s hsB hs0
  obtain ⟨_, _, _, hmax⟩ := exists_max_envelopeSup hα hs0
  have h0 := hmax 0 ⟨le_rfl, hs0⟩; rw [hα.isClassK.map_zero, sub_zero] at h0
  have hsB' : B ≤ s / 2 := hsB; dsimp [envelopeStep]; linarith

private lemma envelopeStep_lt_self {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {s : ℝ} (hs : 0 < s) :
    envelopeStep α s < s := by dsimp [envelopeStep]; linarith [envelopeSup_lt_self hα hs]

private lemma sub_le_envelopeStep {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {u s : ℝ}
    (hu : 0 ≤ u) (hus : u ≤ s) : u - α u ≤ envelopeStep α s := by
  obtain ⟨_, _, hw_eq, hmax⟩ := exists_max_envelopeSup hα (hu.trans hus)
  have hle_sup : u - α u ≤ envelopeSup α s := by rw [← hw_eq]; exact hmax u ⟨hu, hus⟩
  have hsup_le : envelopeSup α s ≤ s := by
    rcases eq_or_lt_of_le (hu.trans hus) with h0 | hpos
    · rw [← h0, envelopeSup_zero hα]
    · exact (envelopeSup_lt_self hα hpos).le
  dsimp [envelopeStep]; linarith

private lemma iterate_isClassKInf {h : ℝ → ℝ} (hh : ODE.IsClassKInf h) (k : ℕ) :
    ODE.IsClassKInf (h^[k]) := by
  induction k with | zero => simpa using ODE.isClassKInf_id | succ k ih =>
    rw [Function.iterate_succ']; exact hh.comp ih

private lemma iterate_antitone {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {r : ℝ} (hr : 0 ≤ r) :
    Antitone (fun k : ℕ ↦ (envelopeStep α)^[k] r) := by
  have hh := isClassKInf_envelopeStep hα; refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases eq_or_lt_of_le ((iterate_isClassKInf hh k).isClassK.nonneg hr) with heq | hpos
  · rw [Function.iterate_succ_apply', ← heq, hh.isClassK.map_zero]
  · rw [Function.iterate_succ_apply']; exact (envelopeStep_lt_self hα hpos).le

private lemma tendsto_iterate_envelopeStep {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {r : ℝ}
    (hr : 0 ≤ r) : Tendsto (fun k : ℕ ↦ (envelopeStep α)^[k] r) atTop (𝓝 0) := by
  have hh := isClassKInf_envelopeStep hα; let a := fun k ↦ (envelopeStep α)^[k] r
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ (iterate_isClassKInf hh k).isClassK.nonneg hr
  let L := ⨅ k : ℕ, a k
  have ha_lim : Tendsto a atTop (𝓝 L) :=
    tendsto_atTop_ciInf (iterate_antitone hα hr) ⟨0, by rintro _ ⟨k, rfl⟩; exact ha_nonneg k⟩
  have hL_nonneg : 0 ≤ L := le_ciInf ha_nonneg
  have hh_lim := (hh.isClassK.continuousOn L hL_nonneg).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_lim
      (Eventually.of_forall ha_nonneg))
  have ha_shift : Tendsto (fun k ↦ envelopeStep α (a k)) atTop (𝓝 L) := by
    rw [show (fun k ↦ envelopeStep α (a k)) = fun k ↦ a (k + 1) by
      ext k; simp [a, Function.iterate_succ_apply']]
    exact (tendsto_add_atTop_iff_nat 1).mpr ha_lim
  have hL0 : L = 0 := by
    have := tendsto_nhds_unique hh_lim ha_shift
    by_contra hne; linarith [envelopeStep_lt_self hα (lt_of_le_of_ne hL_nonneg (Ne.symm hne))]
  rwa [hL0] at ha_lim

private lemma tendsto_natFloor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ ht ↦ Nat.le_floor ht⟩

private noncomputable def interpKL (h : ℝ → ℝ) (r t : ℝ) : ℝ :=
  let k := Nat.floor t; let θ := t - (k : ℝ); (1 - θ) * h^[k] r + θ * h^[k + 1] r

private lemma interpKL_nat (h : ℝ → ℝ) (r : ℝ) (n : ℕ) : interpKL h r (n : ℝ) = h^[n] r := by
  simp [interpKL]

private lemma isClassKL_interpKL {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKL (interpKL (envelopeStep α)) := by
  let h := envelopeStep α; have hh := isClassKInf_envelopeStep hα
  have hθ_bd : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - (Nat.floor t : ℝ) ∧ t - (Nat.floor t : ℝ) < 1 :=
    fun t ht ↦ ⟨sub_nonneg.mpr (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
  refine ⟨fun t ht ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le (hθ_bd t ht).1 with hθ0 | hθ_pos
    · convert (iterate_isClassKInf hh (Nat.floor t)).isClassK using 1
      ext r; dsimp [interpKL, h]; rw [← hθ0]; simp
    · exact ((iterate_isClassKInf hh (Nat.floor t)).isClassK.const_mul
        (sub_pos.mpr (hθ_bd t ht).2)).add
        ((iterate_isClassKInf hh (Nat.floor t + 1)).isClassK.const_mul hθ_pos)
  · have ha_anti := iterate_antitone hα hr
    have hsand : ∀ t : ℝ, 0 ≤ t →
        h^[Nat.floor t + 1] r ≤ interpKL h r t ∧ interpKL h r t ≤ h^[Nat.floor t] r := fun t ht ↦ by
      have ⟨hθ0, _⟩ := hθ_bd t ht; have hθ1 : 0 ≤ 1 - (t - (Nat.floor t : ℝ)) := by linarith
      have hstep : h^[Nat.floor t + 1] r ≤ h^[Nat.floor t] r := ha_anti (Nat.le_succ _)
      rw [Function.iterate_succ_apply] at hstep; dsimp [interpKL]; constructor <;> nlinarith
    intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le (Nat.floor_mono hle) with hkeq | hklt
    · have hstep := ha_anti (Nat.le_succ (Nat.floor t₁)); dsimp [interpKL]
      change (1 - (t₂ - (Nat.floor t₂ : ℝ))) * h^[Nat.floor t₂] r +
          (t₂ - (Nat.floor t₂ : ℝ)) * h^[Nat.floor t₂ + 1] r ≤
        (1 - (t₁ - (Nat.floor t₁ : ℝ))) * h^[Nat.floor t₁] r +
          (t₁ - (Nat.floor t₁ : ℝ)) * h^[Nat.floor t₁ + 1] r
      rw [← hkeq]; nlinarith
    · exact (hsand t₂ ht₂).2.trans ((ha_anti hklt).trans (hsand t₁ ht₁).1)
  · refine squeeze_zero' ?_ ?_ ((tendsto_iterate_envelopeStep hα hr).comp tendsto_natFloor_atTop)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have ⟨hθ0, _⟩ := hθ_bd t ht
      exact add_nonneg (mul_nonneg (by linarith) ((iterate_isClassKInf hh _).isClassK.nonneg hr))
        (mul_nonneg hθ0 ((iterate_isClassKInf hh _).isClassK.nonneg hr))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have ⟨hθ0, _⟩ := hθ_bd t ht; have hθ1 : 0 ≤ 1 - (t - (Nat.floor t : ℝ)) := by linarith
      have hstep := iterate_antitone hα hr (Nat.le_succ (Nat.floor t)); dsimp only [interpKL]
      change (1 - (t - (Nat.floor t : ℝ))) * h^[Nat.floor t] r +
          (t - (Nat.floor t : ℝ)) * h^[Nat.floor t + 1] r ≤ h^[Nat.floor t] r; nlinarith

private lemma dwell_trapping {E : Type*} {V : E → ℝ} {z : ℕ → E} {M₀ M : ℝ}
    (hstep : ∀ t : ℕ, V (z (t + 1)) ≤ max (V (z t)) M₀)
    (hM₀ : M₀ ≤ M) {s : ℕ} (hs : V (z s) ≤ M) (m : ℕ) : V (z (s + m)) ≤ M := by
  induction m with | zero => simpa using hs | succ m ih =>
    rw [← Nat.add_assoc]; exact (hstep (s + m)).trans (max_le ih hM₀)

end LyapunovSufficiency

/-! ### 3. Uniform $\mathcal{KL}$ Envelopes, Multi-Step, and Dwell Lyapunov ISS Theorems -/

section DwellLyapunov

/-- **Uniform family $\mathcal{KL}$-envelope theorem**: if a family of nonnegative discrete-time
profiles `ψ i : ℕ → ℝ` indexed by `i : ι` with initial radii `r₀ i ≥ 0` satisfies a uniform
class-$\mathcal{K}$ stability bound `ψ i t ≤ α₀ (r₀ i)` and decays to `0` uniformly on every
bounded initial-radius shell `r₀ i ≤ R`, then there exists a single class-$\mathcal{KL}$ function
`β` dominating `ψ i t ≤ β (r₀ i) t` for all `i` and `t`. -/
theorem exists_isClassKL_of_uniform_decay {ι : Type*}
    {r₀ : ι → ℝ} {ψ : ι → ℕ → ℝ} {α₀ : ℝ → ℝ}
    (hα₀ : ODE.IsClassK α₀)
    (hr₀ : ∀ i, 0 ≤ r₀ i)
    (hψ_nonneg : ∀ i t, 0 ≤ ψ i t)
    (hψ_stab : ∀ i t, ψ i t ≤ α₀ (r₀ i))
    (hψ_decay : ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ T : ℕ, ∀ i, r₀ i ≤ R → ∀ t ≥ T, ψ i t ≤ ε) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ (i : ι) (t : ℕ), ψ i t ≤ β (r₀ i) t := by
  let S : ℕ → ℕ → Set ℝ := fun n k ↦ insert 0 {y | ∃ i : ι, ∃ s ≥ k, r₀ i ≤ (n : ℝ) + 1 ∧ y = ψ i s}
  let d : ℕ → ℕ → ℝ := fun n k ↦ sSup (S n k)
  have hbdd : ∀ n k : ℕ, BddAbove (S n k) := fun n k ↦ ⟨α₀ ((n : ℝ) + 1), by
    rintro _ (rfl | ⟨i, s, _, hr, rfl⟩)
    · exact hα₀.nonneg (by positivity)
    · exact (hψ_stab i s).trans (hα₀.monotoneOn (hr₀ i) (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
        hr)⟩
  have hd_nonneg : ∀ n k : ℕ, 0 ≤ d n k := fun n k ↦ le_csSup (hbdd n k) (mem_insert 0 _)
  have hd_mono_n : ∀ {n₁ n₂ : ℕ} (k : ℕ), n₁ ≤ n₂ → d n₁ k ≤ d n₂ k := fun {n₁ n₂} k hn ↦
    csSup_le_csSup (hbdd n₂ k) ⟨0, mem_insert 0 _⟩ (by
      rintro _ (rfl | ⟨i, s, hs, hr, rfl⟩)
      · exact mem_insert 0 _
      · exact Or.inr ⟨i, s, hs, hr.trans (add_le_add_left (Nat.cast_le.mpr hn) 1), rfl⟩)
  have hd_anti_k : ∀ n : ℕ, Antitone (d n) := fun n _ _ hk ↦
    csSup_le_csSup (hbdd n _) ⟨0, mem_insert 0 _⟩ (by
      rintro _ (rfl | ⟨i, s, hs, hr, rfl⟩)
      · exact mem_insert 0 _
      · exact Or.inr ⟨i, s, hk.trans hs, hr, rfl⟩)
  have hd_psi : ∀ (i : ι) {n : ℕ} (k : ℕ), r₀ i ≤ (n : ℝ) + 1 → ψ i k ≤ d n k := fun i {_} k hr ↦
    le_csSup (hbdd _ k) (Or.inr ⟨i, k, le_rfl, hr, rfl⟩)
  have hd_lim : ∀ n : ℕ, Tendsto (d n) atTop (𝓝 0) := fun n ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨T, hT⟩ := hψ_decay ((n : ℝ) + 1) (ε / 2) (by positivity) (half_pos hε)
    refine ⟨T, fun k hk ↦ ?_⟩
    have hle : d n k ≤ ε / 2 := csSup_le ⟨0, mem_insert 0 _⟩ (by
      rintro _ (rfl | ⟨i, s, hs, hr, rfl⟩)
      · exact (half_pos hε).le
      · exact hT i hr s (hk.trans hs))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg n k)]; linarith
  let H : ℕ → ℝ → ℝ := fun k r ↦
    (1 - (r - (Nat.floor r : ℝ))) * d (Nat.floor r) k +
      (r - (Nat.floor r : ℝ)) * d (Nat.floor r + 1) k
  let gSeg : ℕ → ℕ → ℝ → ℝ := fun k m x ↦
    (1 - (x - (m : ℝ))) * d m k + (x - (m : ℝ)) * d (m + 1) k
  have hg_cont : ∀ k m : ℕ, Continuous (gSeg k m) := fun k m ↦ by fun_prop
  have hH_seg : ∀ (k m : ℕ) {r : ℝ}, r ∈ Icc (m : ℝ) ((m : ℝ) + 1) → H k r = gSeg k m r := by
    intro k m r ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · have hfl : Nat.floor ((m : ℝ) + 1) = m + 1 := by exact_mod_cast Nat.floor_natCast (m + 1)
      dsimp only [H, gSeg]; rw [hfl]; push_cast; ring
    · have hfl : Nat.floor r = m :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hlo)).mpr ⟨hlo, hlt⟩
      dsimp only [H, gSeg]; rw [hfl]
  have hH_bounds : ∀ (k : ℕ) {r : ℝ}, 0 ≤ r →
      d (Nat.floor r) k ≤ H k r ∧ H k r ≤ d (Nat.floor r + 1) k := fun k {r} hr ↦ by
    have hmem : r ∈ Icc (Nat.floor r : ℝ) ((Nat.floor r : ℝ) + 1) :=
      ⟨Nat.floor_le hr, (Nat.lt_floor_add_one r).le⟩
    rw [hH_seg k (Nat.floor r) hmem]; dsimp only [gSeg]
    have hstep := hd_mono_n k (Nat.le_succ (Nat.floor r))
    constructor <;> nlinarith [hmem.1, hmem.2]
  have hH_mono : ∀ k : ℕ, MonotoneOn (H k) (Ici 0) := fun k a ha b hb hab ↦ by
    rcases eq_or_lt_of_le (Nat.floor_mono hab) with hfeq | hflt
    · have ha_mem : a ∈ Icc (Nat.floor a : ℝ) ((Nat.floor a : ℝ) + 1) :=
        ⟨Nat.floor_le ha, (Nat.lt_floor_add_one a).le⟩
      have hb_mem : b ∈ Icc (Nat.floor a : ℝ) ((Nat.floor a : ℝ) + 1) := by
        rw [hfeq]; exact ⟨Nat.floor_le hb, (Nat.lt_floor_add_one b).le⟩
      rw [hH_seg k _ ha_mem, hH_seg k _ hb_mem]; dsimp only [gSeg]
      nlinarith [hd_mono_n k (Nat.le_succ (Nat.floor a))]
    · exact (hH_bounds k ha).2.trans ((hd_mono_n k hflt).trans (hH_bounds k hb).1)
  have hH_cont : ∀ k : ℕ, ContinuousOn (H k) (Ici 0) := fun k r hr ↦ by
    have hr' : 0 ≤ r := hr
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, Nat.floor r = m := ⟨Nat.floor r, rfl⟩
    have hmr : (m : ℝ) ≤ r := hm_eq ▸ Nat.floor_le hr'
    have hrm1 : r < (m : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one r
    rcases eq_or_lt_of_le hmr with hrm | hlt
    · rcases m with _ | n
      · have hr0 : r = 0 := by simpa using hrm.symm
        subst hr0
        refine ((hg_cont k 0).continuousWithinAt (s := Ici (0 : ℝ))).congr_of_eventuallyEq
          (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦
            hH_seg k 0 ⟨by simpa using (hx.2 : 0 ≤ x), by simpa using (hx.1 : x < 1).le⟩⟩)
          (hH_seg k 0 ⟨by simp, by simp⟩)
      · have hrn : r = (n : ℝ) + 1 := by push_cast at hrm; exact hrm.symm
        have hleft : ContinuousWithinAt (H k) (Iic r) r :=
          ((hg_cont k n).continuousWithinAt (s := Iic r)).congr_of_eventuallyEq
            (mem_nhdsWithin.mpr ⟨Ioi (n : ℝ), isOpen_Ioi, mem_Ioi.mpr (by linarith), fun x hx ↦
              hH_seg k n ⟨(hx.1 : (n : ℝ) < x).le, (hx.2 : x ≤ r).trans_eq hrn⟩⟩)
            (hH_seg k n ⟨by linarith, hrn.le⟩)
        have hright : ContinuousWithinAt (H k) (Ici r) r :=
          ((hg_cont k (n + 1)).continuousWithinAt (s := Ici r)).congr_of_eventuallyEq
            (mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) + 2), isOpen_Iio, mem_Iio.mpr (by linarith),
              fun x hx ↦ hH_seg k (n + 1) ⟨by have h2 : r ≤ x := hx.2; push_cast; linarith,
                by have h1 : x < (n : ℝ) + 2 := hx.1; push_cast; linarith⟩⟩)
            (hH_seg k (n + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩)
        exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
    · exact (((hg_cont k m).continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hlt hrm1) fun x hx ↦
          hH_seg k m ⟨hx.1.le, hx.2.le⟩)) : ContinuousAt (H k) r).continuousWithinAt
  have hH_anti_k : ∀ {r : ℝ}, 0 ≤ r → Antitone (fun k ↦ H k r) := fun {r} hr _ _ hk ↦ by
    dsimp only [H]
    have h1 : 0 ≤ r - (Nat.floor r : ℝ) := sub_nonneg.mpr (Nat.floor_le hr)
    have h2 : 0 ≤ 1 - (r - (Nat.floor r : ℝ)) := by linarith [Nat.lt_floor_add_one r]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd_anti_k _ hk) h2)
      (mul_le_mul_of_nonneg_left (hd_anti_k _ hk) h1)
  have hH_lim : ∀ {r : ℝ}, 0 ≤ r → Tendsto (fun k ↦ H k r) atTop (𝓝 0) := fun {r} hr ↦
    squeeze_zero (fun k ↦ (hd_nonneg _ k).trans (hH_bounds k hr).1)
      (fun k ↦ (hH_bounds k hr).2) (hd_lim (Nat.floor r + 1))
  let β : ℝ → ℝ → ℝ := fun r t ↦ Real.sqrt (α₀ r * H (Nat.floor t) r) + r * Real.exp (-t)
  refine ⟨β, ⟨fun t _ ↦ ⟨((hα₀.continuousOn.mul (hH_cont (Nat.floor t))).sqrt).add
      (continuousOn_id.mul continuousOn_const), by simp [β, hα₀.map_zero],
      fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ add_lt_add_of_le_of_lt
        (Real.sqrt_le_sqrt (mul_le_mul (hα₀.monotoneOn hr₁ hr₂ hr₁₂.le)
          (hH_mono _ hr₁ hr₂ hr₁₂.le) ((hd_nonneg _ _).trans (hH_bounds _ hr₁).1)
          (hα₀.nonneg hr₂)))
        (mul_lt_mul_of_pos_right hr₁₂ (Real.exp_pos (-t)))⟩,
    fun r hr ↦ ⟨fun t₁ _ t₂ _ hle ↦ add_le_add
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (hH_anti_k hr (Nat.floor_mono hle)) (hα₀.nonneg hr)))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) hr),
      by
        have hmul_lim : Tendsto (fun t : ℝ ↦ α₀ r * H (Nat.floor t) r) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            ((hH_lim hr).comp tendsto_natFloor_atTop).const_mul (α₀ r)
        have hsqrt_lim :
            Tendsto (fun t : ℝ ↦ Real.sqrt (α₀ r * H (Nat.floor t) r)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hmul_lim
        have hexp_lim : Tendsto (fun t : ℝ ↦ r * Real.exp (-t)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul r
        simpa only [β, add_zero] using hsqrt_lim.add hexp_lim⟩⟩,
    fun i t ↦ ?_⟩
  have hH_psi : ψ i t ≤ H t (r₀ i) :=
    (hd_psi i t (Nat.lt_floor_add_one (r₀ i)).le).trans (hH_bounds t (hr₀ i)).1
  have hsq : ψ i t ≤ Real.sqrt (α₀ (r₀ i) * H t (r₀ i)) := by
    rw [← Real.sqrt_sq (hψ_nonneg i t), sq]
    exact Real.sqrt_le_sqrt (mul_le_mul (hψ_stab i t) hH_psi (hψ_nonneg i t) (hα₀.nonneg (hr₀ i)))
  dsimp only [β]; rw [Nat.floor_natCast]
  linarith [mul_nonneg (hr₀ i) (Real.exp_pos (-(t : ℝ))).le]

private lemma lyapunov_two_sigma {p_hi q σ : ℝ → ℝ} (hp_hi : ODE.IsClassKInf p_hi)
    (hq : ODE.IsClassKInf q) (hσ : ODE.IsClassK σ) {v r z : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hv_bd : v ≤ p_hi z) :
    let αTilde : ℝ → ℝ := fun s ↦ min (s / 2) ((1 / 2) * (q ∘ invKInf p_hi hp_hi) s)
    ∀ hαTilde : ODE.IsClassKInf αTilde, invKInf αTilde hαTilde (2 * σ r) ≤ v →
      2 * σ r ≤ αTilde v ∧ 2 * αTilde v ≤ q z := by
  intro αTilde hαTilde hinv
  have hnon := mul_nonneg two_pos.le (hσ.nonneg hr)
  have h2σ : 2 * σ r ≤ αTilde v := by
    have hm := hαTilde.isClassK.monotoneOn (invKInf_mem_Ici hαTilde hnon) hv hinv
    rwa [apply_invKInf hαTilde hnon] at hm
  have hα₃ := hq.isClassK.monotoneOn (invKInf_mem_Ici hp_hi hv) hz
    (invKInf_le_of_le hp_hi hv hz hv_bd)
  have hmin : αTilde v ≤ (1 / 2) * (q ∘ invKInf p_hi hp_hi) v := min_le_right _ _
  change αTilde v ≤ (1 / 2) * q (invKInf p_hi hp_hi v) at hmin
  exact ⟨h2σ, by linarith⟩

/-- **Uniform multi-step Lyapunov ISS**: if `V` is sandwiched between `ODE.IsClassKInf` bounds
`(p_lo, p_hi)`, satisfies `V (f x d - xStar) ≤ max (V (x - xStar)) (χ ‖d‖)`, and drops by
`q ‖x_t - xStar‖ - σ ‖d‖_∞` within `k ∈ [1, T]` steps along every bounded rollout, then `f` is
discrete-time ISS about `xStar`. -/
theorem isDiscreteISS_of_multiStepLyapunov {E D : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup D] {f : E → D → E} {xStar : E} {V : E → ℝ} {p_lo p_hi q χ σ : ℝ → ℝ}
    (hp_lo : ODE.IsClassKInf p_lo) (hp_hi : ODE.IsClassKInf p_hi) (hq : ODE.IsClassKInf q)
    (hχ : ODE.IsClassK χ) (hσ : ODE.IsClassK σ) {T : ℕ} (hT : 1 ≤ T)
    (hbounds : ∀ e : E, p_lo ‖e‖ ≤ V e ∧ V e ≤ p_hi ‖e‖)
    (hstep : ∀ (x : E) (d : D), V (f x d - xStar) ≤ max (V (x - xStar)) (χ ‖d‖))
    (hdwell : ∀ (x₀ : E) (d : ℕ → D), BddAbove (Set.range fun s ↦ ‖d s‖) → ∀ t : ℕ,
      ∃ k ∈ Icc 1 T, V (stateRollout (fun _ x u ↦ f x u) x₀ d (t + k) - xStar) ≤
        V (stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar) -
          q ‖stateRollout (fun _ x u ↦ f x u) x₀ d t - xStar‖ +
          σ (sSup (Set.range fun s ↦ ‖d s‖))) :
    HasDiscreteISS f xStar := by
  let αTilde : ℝ → ℝ := fun s ↦ min (s / 2) ((1 / 2) * (q ∘ invKInf p_hi hp_hi) s)
  have hαTilde := isClassKInf_min_half (hq.comp (isClassKInf_invKInf hp_hi))
  let h := envelopeStep αTilde; have hh := isClassKInf_envelopeStep hαTilde
  let β_V := interpKL h; have hβ_V := isClassKL_interpKL hαTilde
  let χ₀ : ℝ → ℝ := fun r ↦ χ r + (invKInf αTilde hαTilde (2 * σ r) + σ r)
  have hχ₀ := hχ.add (((isClassKInf_invKInf hαTilde).isClassK.comp (hσ.const_mul two_pos)).add hσ)
  let β : ℝ → ℝ → ℝ := fun r s ↦ invKInf p_lo hp_lo (β_V (p_hi r) (max 0 (s / (T : ℝ) - 1)))
  let γ : ℝ → ℝ := fun r ↦ invKInf p_lo hp_lo (χ₀ r)
  have hβ : ODE.IsClassKL β := by
    have hT_pos : (0 : ℝ) < T := by positivity
    refine ODE.IsClassKL.comp_outer (isClassKInf_invKInf hp_lo).isClassK
      ⟨fun _ _ ↦ (hβ_V.isClassK_left (le_max_left _ _)).comp hp_hi.isClassK,
        fun r hr ↦ ⟨fun _ _ _ _ hle ↦ hβ_V.antitoneOn_right (hp_hi.isClassK.nonneg hr)
          (le_max_left _ _) (le_max_left _ _) (max_le_max_left _
          (sub_le_sub_right (div_le_div_of_nonneg_right hle hT_pos.le) _)),
          (hβ_V.tendsto_right (hp_hi.isClassK.nonneg hr)).comp (tendsto_atTop_atTop.mpr fun B ↦
            ⟨(B + 1) * (T : ℝ), fun s hs ↦ le_max_of_le_right
              (by rw [le_sub_iff_add_le, le_div_iff₀ hT_pos]; exact hs)⟩)⟩⟩
  refine ⟨β, γ, hβ, (isClassKInf_invKInf hp_lo).isClassK.comp hχ₀, fun x₀ d hbdd t ↦ ?_⟩
  let x := stateRollout (fun _ x u ↦ f x u) x₀ d; let dInf := sSup (Set.range fun s ↦ ‖d s‖)
  have hdInf := (norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hVn : ∀ e : E, 0 ≤ V e := fun e ↦ (hp_lo.isClassK.nonneg (norm_nonneg e)).trans (hbounds e).1
  have htrap : ∀ s m : ℕ, V (x (s + m) - xStar) ≤ max (V (x s - xStar)) (χ₀ dInf) := fun s m ↦
    dwell_trapping (V := fun e ↦ V (e - xStar)) (z := x) (M₀ := χ₀ dInf) (fun k ↦ by
      have := hχ.monotoneOn (norm_nonneg _) hdInf (le_csSup hbdd ⟨k, rfl⟩)
      have := add_nonneg (invKInf_mem_Ici hαTilde (mul_nonneg two_pos.le (hσ.nonneg hdInf)))
        (hσ.nonneg hdInf)
      exact (hstep (x k) (d k)).trans (max_le_max_left _ (by dsimp [χ₀]; linarith)))
      (le_max_right _ _) (le_max_left _ _) m
  have hstrong : ∀ t : ℕ, V (x t - xStar) ≤ max (h^[t / T] (V (x₀ - xStar))) (χ₀ dInf) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    rcases lt_or_ge n T with hn_lt | hn_ge
    · rw [Nat.div_eq_of_lt hn_lt]; simpa [x] using htrap 0 n
    · let t₀ := n - T
      rcases le_or_gt (V (x t₀ - xStar)) (χ₀ dInf) with hv_lo | hv_hi
      · have htr := htrap t₀ (n - t₀); rw [Nat.add_sub_of_le (Nat.sub_le n T)] at htr
        exact htr.trans (max_le (hv_lo.trans (le_max_right _ _)) (le_max_right _ _))
      · obtain ⟨k, hk, hdrop⟩ := hdwell x₀ d hbdd t₀; let v := V (x t₀ - xStar)
        have hvn := hVn (x t₀ - xStar)
        have hinv : invKInf αTilde hαTilde (2 * σ dInf) ≤ v := by
          have := hχ.nonneg hdInf; have := hσ.nonneg hdInf; dsimp [χ₀] at hv_hi; linarith
        have ⟨h2σ, h2α⟩ := lyapunov_two_sigma hp_hi hq hσ hvn hdInf (norm_nonneg _)
          (hbounds (x t₀ - xStar)).2 hαTilde hinv
        have hdrop2 : V (x (t₀ + k) - xStar) ≤ v - αTilde v := by
          have := hαTilde.isClassK.nonneg hvn; linarith
        have hv_ih : v ≤ h^[t₀ / T] (V (x₀ - xStar)) := by
          rcases le_max_iff.mp (ih t₀ (Nat.sub_lt (lt_of_lt_of_le hT hn_ge) hT)) with h1 | h2
          exacts [h1, by linarith]
        have h_env : V (x (t₀ + k) - xStar) ≤ h^[n / T] (V (x₀ - xStar)) := by
          rw [show n / T = t₀ / T + 1 by have := Nat.div_eq_sub_div hT hn_ge; omega,
            Function.iterate_succ_apply']
          exact hdrop2.trans (sub_le_envelopeStep hαTilde hvn hv_ih)
        have htr := htrap (t₀ + k) (n - (t₀ + k))
        rw [Nat.add_sub_of_le (by have := hk.2; omega)] at htr
        exact htr.trans (max_le (h_env.trans (le_max_left _ _)) (le_max_right _ _))
  have hβ_hi : h^[t / T] (V (x₀ - xStar)) ≤ β_V (p_hi ‖x₀ - xStar‖) (max 0 ((t : ℝ) / T - 1)) := by
    have h1 := (iterate_isClassKInf hh (t / T)).isClassK.monotoneOn (hVn _)
      (hp_hi.isClassK.nonneg (norm_nonneg (x₀ - xStar))) (hbounds (x₀ - xStar)).2
    have h2 : h^[t / T] (p_hi ‖x₀ - xStar‖) = β_V (p_hi ‖x₀ - xStar‖) ((t / T : ℕ) : ℝ) := by
      dsimp only [β_V]; rw [interpKL_nat]
    exact h1.trans (h2 ▸ hβ_V.antitoneOn_right (hp_hi.isClassK.nonneg (norm_nonneg (x₀ - xStar)))
      (le_max_left _ _) (Nat.cast_nonneg _) (max_le (Nat.cast_nonneg _) (by
        have hT_pos : (0 : ℝ) < T := by positivity
        rw [sub_le_iff_le_add, div_le_iff₀ hT_pos]
        exact_mod_cast (show t ≤ (t / T + 1) * T by
          have := Nat.div_add_mod t T; have := Nat.mod_lt t hT; nlinarith))))
  calc ‖x t - xStar‖ ≤ invKInf p_lo hp_lo (V (x t - xStar)) :=
      le_invKInf_of_le hp_lo (norm_nonneg _) (hVn _) (hbounds (x t - xStar)).1
    _ ≤ invKInf p_lo hp_lo (max (β_V (p_hi ‖x₀ - xStar‖) (max 0 ((t : ℝ) / T - 1))) (χ₀ dInf)) :=
      (isClassKInf_invKInf hp_lo).isClassK.monotoneOn (hVn _)
        (le_max_of_le_right (hχ₀.nonneg hdInf)) ((hstrong t).trans (max_le_max_right _ hβ_hi))
    _ ≤ β ‖x₀ - xStar‖ t + γ dInf := invKInf_max_le hp_lo
      (hβ_V.nonneg (hp_hi.isClassK.nonneg (norm_nonneg _)) (le_max_left _ _)) (hχ₀.nonneg hdInf)

/-- **Discrete-time ISS Lyapunov sufficiency**: any discrete-time system `x_{t+1} = f x_t d_t`
admitting an `IsDiscreteISSLyapunovAt` certificate is discrete-time ISS. -/
theorem isDiscreteISS_of_isDiscreteISSLyapunov {E D : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup D] {f : E → D → E} {xStar : E} {V : E → ℝ} {p_lo p_hi q σ : ℝ → ℝ}
    (hV : IsDiscreteISSLyapunovAt f xStar V p_lo p_hi q σ) : HasDiscreteISS f xStar := by
  let αTilde : ℝ → ℝ := fun s ↦ min (s / 2) ((1 / 2) * (q ∘ invKInf p_hi hV.isClassKInf_hi) s)
  have hαTilde :=
    isClassKInf_min_half (hV.isClassKInf_q.comp (isClassKInf_invKInf hV.isClassKInf_hi))
  let χ : ℝ → ℝ := fun r ↦ invKInf αTilde hαTilde (2 * σ r) + σ r
  have hχ := ((isClassKInf_invKInf hαTilde).isClassK.comp
    (hV.isClassK_sigma.const_mul two_pos)).add hV.isClassK_sigma
  have hstep : ∀ (x : E) (d : D), V (f x d - xStar) ≤ max (V (x - xStar)) (χ ‖d‖) := fun x d ↦ by
    have hdec := hV.step_le x d
    rcases le_or_gt (V (x - xStar)) (invKInf αTilde hαTilde (2 * σ ‖d‖)) with _ | hhi
    · have := hV.isClassKInf_q.isClassK.nonneg (norm_nonneg (x - xStar))
      exact le_trans (by dsimp [χ]; linarith) (le_max_right _ _)
    · have ⟨h2σ, h2α⟩ := lyapunov_two_sigma hV.isClassKInf_hi hV.isClassKInf_q hV.isClassK_sigma
        (hV.nonneg _) (norm_nonneg d) (norm_nonneg _) (hV.upper _) hαTilde hhi.le
      have := hV.isClassK_sigma.nonneg (norm_nonneg d)
      exact le_trans (by linarith [hαTilde.isClassK.nonneg (hV.nonneg (x - xStar))])
        (le_max_left _ _)
  exact isDiscreteISS_of_multiStepLyapunov hV.isClassKInf_lo hV.isClassKInf_hi hV.isClassKInf_q
    hχ hV.isClassK_sigma (T := 1) le_rfl hV.2.2.2.2.1 hstep fun x₀ d hbdd t ↦
      ⟨1, ⟨le_rfl, le_rfl⟩, by
        rw [stateRollout_succ]
        have := hV.step_le (stateRollout (fun _ x u ↦ f x u) x₀ d t) (d t)
        have := hV.isClassK_sigma.monotoneOn (norm_nonneg _)
          ((norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩)) (le_csSup hbdd ⟨t, rfl⟩)
        linarith⟩

private lemma exists_isClassKL_envelope_of_tendsto_zero {r₀ M₀ : ℝ} (hr₀ : 0 < r₀) (hM₀ : 0 < M₀)
    {ψ : ℕ → ℝ} (hψ_nonneg : ∀ t : ℕ, 0 ≤ ψ t) (hψ_le : ∀ t : ℕ, ψ t ≤ M₀)
    (hψ_lim : Tendsto ψ atTop (𝓝 0)) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ t : ℕ, ψ t ≤ β r₀ t := by
  let env : ℕ → ℝ := fun k ↦ sSup (range fun m : ℕ ↦ ψ (k + m))
  have hbdd : ∀ k : ℕ, BddAbove (range fun m : ℕ ↦ ψ (k + m)) := fun k ↦
    ⟨M₀, by rintro _ ⟨m, rfl⟩; exact hψ_le _⟩
  have henv_ge : ∀ k : ℕ, ψ k ≤ env k := fun k ↦ le_csSup (hbdd k) ⟨0, by simp⟩
  have henv_nonneg : ∀ k : ℕ, 0 ≤ env k := fun k ↦ (hψ_nonneg k).trans (henv_ge k)
  have henv_anti : Antitone env := antitone_nat_of_succ_le fun k ↦ csSup_le_csSup (hbdd k)
    (range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact ⟨m + 1, congrArg ψ (by omega)⟩)
  have henv_lim : Tendsto env atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle : env k ≤ ε / 2 := csSup_le (range_nonempty _) (by
      rintro _ ⟨m, rfl⟩; have h1 := hN (k + m) (hk.trans (Nat.le_add_right k m))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nonneg _)] at h1; exact h1.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (henv_nonneg k)]; linarith
  let φ : ℝ → ℝ := fun t ↦ env (Nat.floor t) + M₀ * Real.exp (-t)
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ M₀ * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M₀
    simpa only [Function.comp_def, add_zero] using (henv_lim.comp tendsto_natFloor_atTop).add hexp
  let β : ℝ → ℝ → ℝ := fun r t ↦ (r / r₀) * φ t
  refine ⟨β, ⟨fun t _ ↦ ?_, fun r hr ↦ ⟨fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left
    (add_le_add (henv_anti (Nat.floor_mono hle))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) hM₀.le))
    (div_nonneg hr hr₀.le), by simpa only [mul_zero] using hφ_lim.const_mul (r / r₀)⟩⟩,
    fun t ↦ ?_⟩
  · have hc : (fun r ↦ (φ t / r₀) * r) = fun r ↦ β r t := by ext r; dsimp [β]; ring
    rw [← hc]; exact ODE.isClassK_mul_left (div_pos (add_pos_of_nonneg_of_pos (henv_nonneg _)
      (mul_pos hM₀ (Real.exp_pos _))) hr₀)
  · have hβ_eq : β r₀ t = env t + M₀ * Real.exp (-(t : ℝ)) := by
      dsimp [β, φ]; rw [div_self hr₀.ne', one_mul, Nat.floor_natCast]
    rw [hβ_eq]; linarith [henv_ge t, mul_pos hM₀ (Real.exp_pos (-(t : ℝ)))]

/-- **Generalized Lyapunov-with-dwell trajectory ISS lemma**: if `V` is sandwiched between
`ODE.IsClassKInf` bounds `(p_lo, p_hi)`, `V (z (t + 1)) ≤ max (V (z t)) (χ δ)` at every step,
and whenever `V (z t) > max ε (χ δ)` (`ε > 0`) the Lyapunov function drops by at least `q ‖z t‖`
(or enters `≤ max ε (χ δ)`) within finitely many steps `k ∈ [1, T]`, then `z` satisfies a
class-$\mathcal{KL}$ + class-$\mathcal{K}$ ISS trajectory bound. -/
theorem dwell_lyapunov_trajectory_iss {E : Type*} [SeminormedAddCommGroup E]
    {V : E → ℝ} {p_lo p_hi q χ : ℝ → ℝ}
    (hp_lo : ODE.IsClassKInf p_lo) (hp_hi : ODE.IsClassKInf p_hi)
    (hq : ODE.IsClassK q) (hχ : ODE.IsClassK χ)
    (hbounds : ∀ e : E, p_lo ‖e‖ ≤ V e ∧ V e ≤ p_hi ‖e‖)
    {z : ℕ → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ t : ℕ, V (z (t + 1)) ≤ max (V (z t)) (χ δ))
    (hdwell : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, 1 ≤ T ∧
      ∀ t : ℕ, max ε (χ δ) < V (z t) →
        ∃ k ∈ Icc 1 T, V (z (t + k)) ≤ max (V (z t) - q ‖z t‖) (max ε (χ δ))) :
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ t : ℕ, ‖z t‖ ≤ β ‖z 0‖ t + γ δ := by
  let γ : ℝ → ℝ := fun r ↦ invKInf p_lo hp_lo (χ r)
  have hγ := (isClassKInf_invKInf hp_lo).isClassK.comp hχ; have hχδ := hχ.nonneg hδ
  have hV_nonneg : ∀ e : E, 0 ≤ V e := fun e ↦
    (hp_lo.isClassK.nonneg (norm_nonneg e)).trans (hbounds e).1
  have hV_all : ∀ t : ℕ, V (z t) ≤ max (V (z 0)) (χ δ) := fun t ↦ by
    simpa using dwell_trapping (z := z) (s := 0) hstep (le_max_right _ _) (le_max_left _ _) t
  rcases eq_or_lt_of_le (norm_nonneg (z 0)) with hr₀_zero | hr₀_pos
  · refine ⟨fun r t ↦ 1 * r * Real.exp (-1 * t), γ,
      ODE.isClassKL_mul_exp zero_lt_one zero_lt_one, hγ, fun t ↦ ?_⟩
    have hV0 : V (z 0) ≤ 0 := by simpa [← hr₀_zero, hp_hi.isClassK.map_zero] using (hbounds (z 0)).2
    simpa [← hr₀_zero] using le_invKInf_of_le hp_lo (norm_nonneg _) hχδ
      ((hbounds (z t)).1.trans ((hV_all t).trans (max_le (hV0.trans hχδ) le_rfl)))
  · let r₀ := ‖z 0‖; let M₀ := invKInf p_lo hp_lo (p_hi r₀)
    have hM₀_pos := (isClassKInf_invKInf hp_lo).isClassK.pos (hp_hi.isClassK.pos hr₀_pos)
    let ψ : ℕ → ℝ := fun t ↦ max (‖z t‖ - γ δ) 0
    have hψ_le : ∀ t : ℕ, ψ t ≤ M₀ := fun t ↦ max_le (by
      have hzt := le_invKInf_of_le hp_lo (norm_nonneg _) (le_max_of_le_right hχδ)
        ((hbounds (z t)).1.trans ((hV_all t).trans (max_le_max_right _ (hbounds (z 0)).2)))
      linarith [hzt.trans (invKInf_max_le hp_lo (hp_hi.isClassK.nonneg hr₀_pos.le) hχδ)]) hM₀_pos.le
    have hψ_lim : Tendsto ψ atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      let ε' := ε / 2; have hε' : 0 < ε' := half_pos hε
      let εV := p_lo ε'; have hεV : 0 < εV := hp_lo.isClassK.pos hε'
      obtain ⟨T, _, hstep_dwell⟩ := hdwell εV hεV
      let η := q (invKInf p_hi hp_hi εV)
      have hη : 0 < η := hq.pos ((isClassKInf_invKInf hp_hi).isClassK.pos hεV)
      let V_top := max (V (z 0)) (χ δ)
      have hchain : ∀ m : ℕ, (∃ s ≤ m * T, V (z s) ≤ max εV (χ δ)) ∨
          (∃ s ≤ m * T, V (z s) ≤ V_top - (m : ℝ) * η) := fun m ↦ by
        induction m with
        | zero => exact Or.inr ⟨0, Nat.zero_le _, by simp [V_top]⟩
        | succ m ih =>
          rcases ih with ⟨s, hs_le, hsV⟩ | ⟨s, hs_le, hsV⟩
          · exact Or.inl ⟨s, hs_le.trans (Nat.mul_le_mul_right T (Nat.le_succ m)), hsV⟩
          · rcases le_or_gt (V (z s)) (max εV (χ δ)) with hdone | hgt
            · exact Or.inl ⟨s, hs_le.trans (Nat.mul_le_mul_right T (Nat.le_succ m)), hdone⟩
            · obtain ⟨k, hk, hdrop⟩ := hstep_dwell s hgt
              have hk_le : s + k ≤ (m + 1) * T := by have := hk.2; nlinarith [Nat.succ_mul m T]
              rcases le_or_gt (V (z (s + k))) (max εV (χ δ)) with hdone2 | _
              · exact Or.inl ⟨s + k, hk_le, hdone2⟩
              · have := hq.monotoneOn (invKInf_mem_Ici hp_hi hεV.le) (norm_nonneg _)
                  (invKInf_le_of_le hp_hi hεV.le (norm_nonneg _)
                    ((le_max_left εV (χ δ)).trans (hgt.le.trans (hbounds (z s)).2)))
                rcases le_max_iff.mp hdrop with h1 | h2
                exacts [Or.inr ⟨s + k, hk_le, by push_cast; linarith⟩, by linarith]
      obtain ⟨m, hm⟩ := exists_nat_gt (V_top / η)
      have hmul : V_top < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm
      obtain ⟨s, hs_le, hsV⟩ : ∃ s ≤ m * T, V (z s) ≤ max εV (χ δ) := by
        rcases hchain m with h_ok | ⟨s, _, _⟩; exacts [h_ok, by linarith [hV_nonneg (z s)]]
      refine ⟨m * T, fun t ht ↦ ?_⟩
      have hVt : V (z t) ≤ max εV (χ δ) := by
        rw [← Nat.add_sub_of_le (hs_le.trans ht)]
        exact dwell_trapping hstep (le_max_right _ _) hsV (t - s)
      have hzt2 : ‖z t‖ ≤ ε' + γ δ := by
        have h1 := (le_invKInf_of_le hp_lo (norm_nonneg _) (le_max_of_le_right hχδ)
          ((hbounds (z t)).1.trans hVt)).trans (invKInf_max_le hp_lo hεV.le hχδ)
        rwa [invKInf_apply hp_lo hε'.le] at h1
      have hψt : ψ t ≤ ε' := max_le (by linarith) hε'.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      dsimp only [ε'] at hψt; linarith
    obtain ⟨β, hβ, hβ_bound⟩ := exists_isClassKL_envelope_of_tendsto_zero hr₀_pos hM₀_pos
      (fun _ ↦ le_max_right _ _) hψ_le hψ_lim
    exact ⟨β, γ, hβ, hγ, fun t ↦ by linarith [le_max_left (‖z t‖ - γ δ) 0, hβ_bound t]⟩

end DwellLyapunov

/-! ### 4. Cascade ISS Theorem -/

section CascadeISS

private lemma isClassKL_add {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : ODE.IsClassKL β₁)
    (h₂ : ODE.IsClassKL β₂) : ODE.IsClassKL (fun r t ↦ β₁ r t + β₂ r t) :=
  ⟨fun t ht ↦ (h₁.isClassK_left ht).add (h₂.isClassK_left ht),
    fun r hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦
      add_le_add (h₁.antitoneOn_right hr ht₁ ht₂ hle) (h₂.antitoneOn_right hr ht₁ ht₂ hle),
      by simpa only [add_zero] using (h₁.tendsto_right hr).add (h₂.tendsto_right hr)⟩⟩

/-- **Discrete-time Cascade ISS Theorem**: given an ISS driving subsystem `z_{t+1} = F z_t d_t`
(`IsDiscreteISSAt F zStar β_z γ_z`) and an ISS driven subsystem `x_{t+1} = f x_t (uStar + v_t)`
(`IsDiscreteISSAt (fun x v ↦ f x (uStar + v)) xStar β_x γ_x`) coupled via `v_t = h z_t + d_t`
where `‖h z‖ ≤ L_h * ‖z - zStar‖`, the combined error `‖x_t - xStar‖ + ‖z_t - zStar‖` obeys an
explicit `ODE.IsClassKL` + `ODE.IsClassK` ISS bound. -/
theorem isDiscreteISS_cascade {E Z U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup U]
    {F : Z → U → Z} {zStar : Z} {β_z : ℝ → ℝ → ℝ} {γ_z : ℝ → ℝ}
    {f : E → U → E} {xStar : E} {uStar : U} {β_x : ℝ → ℝ → ℝ} {γ_x : ℝ → ℝ}
    {h : Z → U} {L_h : ℝ} (hz_iss : IsDiscreteISSAt F zStar β_z γ_z)
    (hx_iss : IsDiscreteISSAt (fun x v ↦ f x (uStar + v)) xStar β_x γ_x)
    (hh_bound : ∀ z : Z, ‖h z‖ ≤ L_h * ‖z - zStar‖) :
    ∃ (β_tot : ℝ → ℝ → ℝ) (γ_tot : ℝ → ℝ), ODE.IsClassKL β_tot ∧ ODE.IsClassK γ_tot ∧
      ∀ (x₀ : E) (z₀ : Z) (d : ℕ → U), BddAbove (Set.range fun s ↦ ‖d s‖) → ∀ t : ℕ,
        let zTraj := stateRollout (fun _ z u ↦ F z u) z₀ d
        let xTraj := stateRollout (fun s x u ↦ f x (uStar + (h (zTraj s) + u))) x₀ d
        ‖xTraj t - xStar‖ + ‖zTraj t - zStar‖ ≤
          β_tot (‖x₀ - xStar‖ + ‖z₀ - zStar‖) t + γ_tot (sSup (Set.range fun s ↦ ‖d s‖)) := by
  let L := max L_h 1; have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L_h 1)
  have hh_L : ∀ z : Z, ‖h z‖ ≤ L * ‖z - zStar‖ := fun z ↦
    (hh_bound z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let Φ₀ : ℝ → ℝ := fun r ↦ β_x r 0 + γ_x (2 * L * β_z r 0)
  let Ψ₀ : ℝ → ℝ := fun r ↦ γ_x (2 * (L * γ_z r + r))
  have hΦ₀ : ODE.IsClassK Φ₀ := (hx_iss.isClassKL.isClassK_left le_rfl).add
    (hx_iss.isClassK.comp ((hz_iss.isClassKL.isClassK_left le_rfl).const_mul (by positivity)))
  have hΨ₀ : ODE.IsClassK Ψ₀ := hx_iss.isClassK.comp
    ((((hz_iss.isClassK.const_mul hL_pos).add ODE.isClassK_id)).const_mul two_pos)
  let β₁ : ℝ → ℝ → ℝ := fun r t ↦ β_x (2 * Φ₀ r) (t / 2)
  let β₂ : ℝ → ℝ → ℝ := fun r t ↦ γ_x (2 * L * β_z r (max 0 ((t - 1) / 2)))
  have hβ₁ : ODE.IsClassKL β₁ :=
    ⟨fun _ ht ↦ (hx_iss.isClassKL.isClassK_left (div_nonneg ht two_pos.le)).comp
        (hΦ₀.const_mul two_pos),
      fun r hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦ hx_iss.isClassKL.antitoneOn_right
        (mul_nonneg two_pos.le (hΦ₀.nonneg hr)) (div_nonneg ht₁ two_pos.le)
        (div_nonneg ht₂ two_pos.le) (by linarith),
        (hx_iss.isClassKL.tendsto_right (mul_nonneg two_pos.le (hΦ₀.nonneg hr))).comp
          (tendsto_id.atTop_div_const two_pos)⟩⟩
  have hβ₂ : ODE.IsClassKL β₂ := by
    refine ⟨fun _ _ ↦ hx_iss.isClassK.comp
        ((hz_iss.isClassKL.isClassK_left (le_max_left _ _)).const_mul (by positivity)),
      fun r hr ↦ ⟨fun _ _ _ _ hle ↦ hx_iss.isClassK.monotoneOn
        (mul_nonneg (by positivity) (hz_iss.isClassKL.nonneg hr (le_max_left _ _)))
        (mul_nonneg (by positivity) (hz_iss.isClassKL.nonneg hr (le_max_left _ _)))
        (mul_le_mul_of_nonneg_left (hz_iss.isClassKL.antitoneOn_right hr (le_max_left _ _)
          (le_max_left _ _) (max_le_max_left _ (by linarith))) (by positivity)), ?_⟩⟩
    simpa only [Function.comp_def, hx_iss.isClassK.map_zero] using
      (hx_iss.isClassK.continuousOn 0 le_rfl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [Function.comp_def, mul_zero] using
            ((hz_iss.isClassKL.tendsto_right hr).comp (tendsto_atTop_atTop.mpr fun B ↦
              ⟨2 * B + 1, fun _ ht ↦ le_max_of_le_right (by linarith)⟩)).const_mul (2 * L))
          (Eventually.of_forall fun _ ↦
            mul_nonneg (by positivity) (hz_iss.isClassKL.nonneg hr (le_max_left _ _))))
  let β_tot : ℝ → ℝ → ℝ := fun r t ↦ (β₁ r t + β₂ r t) + β_z r t
  let γ_tot : ℝ → ℝ := fun r ↦ (β_x (2 * Ψ₀ r) 0 + Ψ₀ r) + γ_z r
  refine ⟨β_tot, γ_tot, isClassKL_add (isClassKL_add hβ₁ hβ₂) hz_iss.isClassKL,
    (((hx_iss.isClassKL.isClassK_left le_rfl).comp (hΨ₀.const_mul two_pos)).add hΨ₀).add
      hz_iss.isClassK, fun x₀ z₀ d hbdd t ↦ ?_⟩
  dsimp only; let zTraj := stateRollout (fun _ z u ↦ F z u) z₀ d
  let v := fun s ↦ h (zTraj s) + d s
  let xTraj := stateRollout (fun s x u ↦ f x (uStar + (h (zTraj s) + u))) x₀ d
  have hx_eq : ∀ k : ℕ, xTraj k = stateRollout (fun _ x w ↦ f x (uStar + w)) x₀ v k := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp [xTraj, v, ih]
  let r₀ := ‖x₀ - xStar‖ + ‖z₀ - zStar‖; let dInf := sSup (Set.range fun s ↦ ‖d s‖)
  have hr₀ := add_nonneg (norm_nonneg (x₀ - xStar)) (norm_nonneg (z₀ - zStar))
  have hdInf := (norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hz_bound : ∀ s : ℕ, ‖zTraj s - zStar‖ ≤ β_z r₀ s + γ_z dInf := fun s ↦ by
    have := hz_iss.norm_sub_le z₀ d hbdd s; have := (hz_iss.isClassKL.isClassK_left
      (Nat.cast_nonneg s)).monotoneOn (norm_nonneg _) hr₀ (le_add_of_nonneg_left (norm_nonneg _))
    linarith
  have hv_bound : ∀ s : ℕ, ‖v s‖ ≤ L * β_z r₀ s + (L * γ_z dInf + dInf) := fun s ↦ by
    calc ‖v s‖ ≤ ‖h (zTraj s)‖ + ‖d s‖ := norm_add_le _ _
      _ ≤ L * ‖zTraj s - zStar‖ + dInf := add_le_add (hh_L _) (le_csSup hbdd ⟨s, rfl⟩)
      _ ≤ L * (β_z r₀ s + γ_z dInf) + dInf := by gcongr; exact hz_bound s
      _ = L * β_z r₀ s + (L * γ_z dInf + dInf) := by ring
  let m := t / 2; let n := t - t / 2
  have hm_ge : max (0 : ℝ) (((t : ℝ) - 1) / 2) ≤ (m : ℝ) := max_le (Nat.cast_nonneg _) (by
    have : (t : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (by dsimp [m]; omega : t ≤ 2 * m + 1)
    linarith)
  have hn_ge : (t : ℝ) / 2 ≤ (n : ℝ) := by
    have : (t : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : t ≤ 2 * n)
    linarith
  have hxm_bound : ‖xTraj m - xStar‖ ≤ Φ₀ r₀ + Ψ₀ dInf := by
    rw [hx_eq m]
    have := hx_iss.norm_sub_le_of_forall_le x₀ v (fun s ↦ (hv_bound s).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hz_iss.isClassKL.antitoneOn_right hr₀ le_rfl
        (Nat.cast_nonneg s) (Nat.cast_nonneg s)) hL_pos.le) le_rfl)) m
    have := (hx_iss.isClassKL.antitoneOn_right (norm_nonneg _) le_rfl (Nat.cast_nonneg m)
      (Nat.cast_nonneg m)).trans ((hx_iss.isClassKL.isClassK_left le_rfl).monotoneOn
      (norm_nonneg _) hr₀ (le_add_of_nonneg_right (norm_nonneg _)))
    have h3 := classK_add_le_max_two hx_iss.isClassK
      (mul_nonneg hL_pos.le (hz_iss.isClassKL.nonneg hr₀ le_rfl))
      (add_nonneg (mul_nonneg hL_pos.le (hz_iss.isClassK.nonneg hdInf)) hdInf)
    rw [← mul_assoc] at h3; dsimp [Φ₀, Ψ₀] at *; linarith
  have hxt_raw : ‖xTraj t - xStar‖ ≤
      β_x ‖xTraj m - xStar‖ n + γ_x (L * β_z r₀ m + (L * γ_z dInf + dInf)) := by
    rw [show xTraj t = stateRollout (fun _ x w ↦ f x (uStar + w)) (xTraj m) (fun k ↦ v (m + k)) n
      from by rw [show t = m + n by dsimp [m, n]; omega, hx_eq, hx_eq, stateRollout_add]]
    exact hx_iss.norm_sub_le_of_forall_le (xTraj m) (fun k ↦ v (m + k)) (fun k ↦
      (hv_bound (m + k)).trans (add_le_add (mul_le_mul_of_nonneg_left
        (hz_iss.isClassKL.antitoneOn_right hr₀ (Nat.cast_nonneg m) (Nat.cast_nonneg (m + k))
          (Nat.cast_le.mpr (Nat.le_add_right m k))) hL_pos.le) le_rfl)) n
  have hβx_split : β_x ‖xTraj m - xStar‖ n ≤ β₁ r₀ t + β_x (2 * Ψ₀ dInf) 0 := by
    have := (hx_iss.isClassKL.isClassK_left (Nat.cast_nonneg n)).monotoneOn (norm_nonneg _)
      (add_nonneg (hΦ₀.nonneg hr₀) (hΨ₀.nonneg hdInf)) hxm_bound
    have := classK_add_le_max_two (hx_iss.isClassKL.isClassK_left (Nat.cast_nonneg n))
      (hΦ₀.nonneg hr₀) (hΨ₀.nonneg hdInf)
    have := hx_iss.isClassKL.antitoneOn_right (mul_nonneg two_pos.le (hΦ₀.nonneg hr₀))
      (div_nonneg (Nat.cast_nonneg t) two_pos.le) (Nat.cast_nonneg n) hn_ge
    have := hx_iss.isClassKL.antitoneOn_right (mul_nonneg two_pos.le (hΨ₀.nonneg hdInf))
      le_rfl (Nat.cast_nonneg n) (Nat.cast_nonneg n); linarith
  have hγx_split : γ_x (L * β_z r₀ m + (L * γ_z dInf + dInf)) ≤ β₂ r₀ t + Ψ₀ dInf := by
    have h1 := classK_add_le_max_two hx_iss.isClassK
      (mul_nonneg hL_pos.le (hz_iss.isClassKL.nonneg hr₀ (Nat.cast_nonneg m)))
      (add_nonneg (mul_nonneg hL_pos.le (hz_iss.isClassK.nonneg hdInf)) hdInf)
    have h2 : γ_x (2 * L * β_z r₀ m) ≤ β₂ r₀ t := hx_iss.isClassK.monotoneOn
      (mul_nonneg (by positivity) (hz_iss.isClassKL.nonneg hr₀ (Nat.cast_nonneg m)))
      (mul_nonneg (by positivity) (hz_iss.isClassKL.nonneg hr₀ (le_max_left _ _)))
      (mul_le_mul_of_nonneg_left (hz_iss.isClassKL.antitoneOn_right hr₀
        (le_max_left _ _) (Nat.cast_nonneg m) hm_ge) (by positivity))
    rw [← mul_assoc] at h1; dsimp [β₂, Ψ₀] at *; linarith
  dsimp only [β_tot, γ_tot]; linarith [hz_bound t]

/-- Lipschitz-plus-equilibrium-vanishing variant of `Dynamics.isDiscreteISS_cascade`. -/
theorem isDiscreteISS_cascade_of_lipschitz {E Z U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup U]
    {F : Z → U → Z} {zStar : Z} {β_z : ℝ → ℝ → ℝ} {γ_z : ℝ → ℝ}
    {f : E → U → E} {xStar : E} {uStar : U} {β_x : ℝ → ℝ → ℝ} {γ_x : ℝ → ℝ}
    {h : Z → U} {L_h : ℝ} (hz_iss : IsDiscreteISSAt F zStar β_z γ_z)
    (hx_iss : IsDiscreteISSAt (fun x v ↦ f x (uStar + v)) xStar β_x γ_x)
    (hh_zero : h zStar = 0) (hh_lip : ∀ z : Z, ‖h z - h zStar‖ ≤ L_h * ‖z - zStar‖) :
    ∃ (β_tot : ℝ → ℝ → ℝ) (γ_tot : ℝ → ℝ), ODE.IsClassKL β_tot ∧ ODE.IsClassK γ_tot ∧
      ∀ (x₀ : E) (z₀ : Z) (d : ℕ → U), BddAbove (Set.range fun s ↦ ‖d s‖) → ∀ t : ℕ,
        let zTraj := stateRollout (fun _ z u ↦ F z u) z₀ d
        let xTraj := stateRollout (fun s x u ↦ f x (uStar + (h (zTraj s) + u))) x₀ d
        ‖xTraj t - xStar‖ + ‖zTraj t - zStar‖ ≤
          β_tot (‖x₀ - xStar‖ + ‖z₀ - zStar‖) t + γ_tot (sSup (Set.range fun s ↦ ‖d s‖)) :=
  isDiscreteISS_cascade hz_iss hx_iss fun z ↦ by simpa [hh_zero] using hh_lip z

/-- Product-system formulation of `Dynamics.isDiscreteISS_cascade` in `HasDiscreteISS` form. -/
theorem hasDiscreteISS_cascade_prod {E Z U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup U]
    {F : Z → U → Z} {zStar : Z} {β_z : ℝ → ℝ → ℝ} {γ_z : ℝ → ℝ}
    {f : E → U → E} {xStar : E} {uStar : U} {β_x : ℝ → ℝ → ℝ} {γ_x : ℝ → ℝ}
    {h : Z → U} {L_h : ℝ} (hz_iss : IsDiscreteISSAt F zStar β_z γ_z)
    (hx_iss : IsDiscreteISSAt (fun x v ↦ f x (uStar + v)) xStar β_x γ_x)
    (hh_bound : ∀ z : Z, ‖h z‖ ≤ L_h * ‖z - zStar‖) :
    HasDiscreteISS (fun (xz : E × Z) (u : U) ↦ (f xz.1 (uStar + (h xz.2 + u)), F xz.2 u))
      (xStar, zStar) := by
  obtain ⟨β_tot, γ_tot, hβ, hγ, hbound⟩ := isDiscreteISS_cascade hz_iss hx_iss hh_bound
  refine ⟨fun r t ↦ β_tot (2 * r) t, γ_tot, hβ.comp_left (ODE.isClassK_mul_left two_pos), hγ,
    fun ⟨x₀, z₀⟩ d hbdd t ↦ ?_⟩
  let G : E × Z → U → E × Z := fun xz u ↦ (f xz.1 (uStar + (h xz.2 + u)), F xz.2 u)
  have hroll : ∀ k : ℕ, (stateRollout (fun _ xz u ↦ G xz u) (x₀, z₀) d k).2 =
        stateRollout (fun _ z u ↦ F z u) z₀ d k ∧
      (stateRollout (fun _ xz u ↦ G xz u) (x₀, z₀) d k).1 = stateRollout (fun s x u ↦
        f x (uStar + (h (stateRollout (fun _ z u ↦ F z u) z₀ d s) + u))) x₀ d k := fun k ↦ by
    induction k with | zero => exact ⟨rfl, rfl⟩ | succ k ih =>
      constructor <;> simp [stateRollout_succ, G, ih.1, ih.2]
  have hnorm_t : ‖stateRollout (fun _ xz u ↦ G xz u) (x₀, z₀) d t - (xStar, zStar)‖ ≤
      ‖(stateRollout (fun _ xz u ↦ G xz u) (x₀, z₀) d t).1 - xStar‖ +
        ‖(stateRollout (fun _ xz u ↦ G xz u) (x₀, z₀) d t).2 - zStar‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hmono : β_tot (‖x₀ - xStar‖ + ‖z₀ - zStar‖) t ≤ β_tot (2 * ‖(x₀, z₀) - (xStar, zStar)‖) t :=
    (hβ.isClassK_left (Nat.cast_nonneg t)).monotoneOn (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg two_pos.le (norm_nonneg _)) (by
        have h1 : ‖x₀ - xStar‖ ≤ ‖(x₀, z₀) - (xStar, zStar)‖ := le_max_left _ _
        have h2 : ‖z₀ - zStar‖ ≤ ‖(x₀, z₀) - (xStar, zStar)‖ := le_max_right _ _; linarith)
  have hb := hbound x₀ z₀ d hbdd t; rw [(hroll t).1, (hroll t).2] at hnorm_t
  exact hnorm_t.trans (hb.trans (add_le_add hmono le_rfl))

end CascadeISS

/-! ### 5. Positive Scalar Witness and Bounded-`q` Sharpness Counterexample -/

section Witnesses

/-- Positive scalar contractive linear witness `x_{t+1} = (1 / 2) * x_t + d_t`. -/
theorem witness_linear_contraction_isDiscreteISS :
    let f : ℝ → ℝ → ℝ := fun x d ↦ (1 / 2) * x + d
    IsDiscreteISSLyapunovAt f 0 (fun z ↦ |z|) id id (fun r ↦ (1 / 2) * r) id ∧
      HasDiscreteISS f 0 ∧
      IsDiscreteISSAt f 0 (fun r t ↦ r * Real.exp (-(1 / 2 : ℝ) * t)) (fun r ↦ 2 * r) := by
  intro f
  have hlyap : IsDiscreteISSLyapunovAt f 0 (fun z ↦ |z|) id id (fun r ↦ (1 / 2) * r) id :=
    ⟨ODE.isClassKInf_id, ODE.isClassKInf_id,
      ODE.isClassKInf_mul_left (by norm_num : (0 : ℝ) < 1 / 2),
      ODE.isClassK_id, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun x d ↦ by
        simp only [f, sub_zero, Real.norm_eq_abs, id_eq]
        have : |(1 / 2 : ℝ) * x + d| ≤ (1 / 2 : ℝ) * |x| + |d| := by
          calc |(1 / 2 : ℝ) * x + d| ≤ |(1 / 2 : ℝ) * x| + |d| := abs_add_le _ _
            _ = (1 / 2 : ℝ) * |x| + |d| := by rw [abs_mul, abs_of_pos (by norm_num)]
        linarith⟩
  have hkl : ODE.IsClassKL (fun r t ↦ r * Real.exp (-(1 / 2 : ℝ) * t)) := by
    convert ODE.isClassKL_mul_exp zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) using 1; ext r t; ring
  refine ⟨hlyap, isDiscreteISS_of_isDiscreteISSLyapunov hlyap,
    hkl, ODE.isClassK_mul_left two_pos, fun x₀ d hbdd t ↦ ?_⟩
  let dInf := sSup (Set.range fun s ↦ ‖d s‖)
  have hgeom : ∀ k : ℕ,
      |stateRollout (fun _ x u ↦ f x u) x₀ d k| ≤ (1 / 2 : ℝ) ^ k * |x₀| + 2 * dInf := fun k ↦ by
    induction k with
    | zero =>
      have hd := (norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
      simp only [stateRollout_zero, pow_zero, one_mul]; linarith
    | succ k ih =>
      rw [stateRollout_succ]; have hdk : |d k| ≤ dInf := le_csSup hbdd ⟨k, rfl⟩
      calc |f (stateRollout (fun _ x u ↦ f x u) x₀ d k) (d k)|
          ≤ (1 / 2 : ℝ) * |stateRollout (fun _ x u ↦ f x u) x₀ d k| + |d k| := by
            dsimp [f]; calc |(1 / 2 : ℝ) * _ + d k| ≤ |(1 / 2 : ℝ) * _| + |d k| := abs_add_le _ _
              _ = (1 / 2 : ℝ) * |_| + |d k| := by rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |x₀| + 2 * dInf) + dInf := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) * |x₀| + 2 * dInf := by rw [pow_succ']; ring
  have hpow_le : (1 / 2 : ℝ) ^ t ≤ Real.exp (-(1 / 2 : ℝ) * t) := calc
    (1 / 2 : ℝ) ^ t ≤ (Real.exp (-(1 / 2 : ℝ))) ^ t :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]) t
    _ = Real.exp (-(1 / 2 : ℝ) * t) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hmul := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg x₀)
  rw [mul_comm (Real.exp _)] at hmul
  simpa [dInf, sub_zero, Real.norm_eq_abs] using (hgeom t).trans (add_le_add hmul le_rfl)

/-- **Sharpness witness for `ODE.IsClassKInf q` in `Dynamics.IsDiscreteISSLyapunovAt`**:
`f x d = x * (|x| / (1 + |x|)) + d` satisfies `|f x d| - |x| ≤ -q |x| + |d|` with
`q r = r / (1 + r)` (`ODE.IsClassK`, not `ODE.IsClassKInf`), yet diverges under `d_t ≡ 1`. -/
theorem witness_bounded_q_not_hasDiscreteISS :
    let f : ℝ → ℝ → ℝ := fun x d ↦ x * (|x| / (1 + |x|)) + d
    let q : ℝ → ℝ := fun r ↦ r / (1 + r)
    ODE.IsClassK q ∧ ¬ ODE.IsClassKInf q ∧
      (∀ (x d : ℝ), |f x d - 0| - |x - 0| ≤ -q ‖x - 0‖ + id ‖d‖) ∧
      (∀ t : ℕ, (t : ℝ) ≤ (stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) t) ^ 2) ∧
      ¬ HasDiscreteISS f 0 := by
  intro f q
  have hlyap_ineq : ∀ (x d : ℝ), |f x d - 0| - |x - 0| ≤ -q ‖x - 0‖ + id ‖d‖ := fun x d ↦ by
    simp only [f, q, sub_zero, Real.norm_eq_abs, id_eq]
    have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have hmul : |x * (|x| / (1 + |x|))| = |x| - |x| / (1 + |x|) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg x) hpos.le)]; field_simp [hpos.ne']; ring
    linarith [abs_add_le (x * (|x| / (1 + |x|))) d]
  have htraj : ∀ t : ℕ, 0 ≤ stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) t ∧
      (t : ℝ) ≤ (stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) t) ^ 2 := fun t ↦ by
    induction t with
    | zero => simp [stateRollout_zero]
    | succ t ih =>
      let xt := stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) t
      have hpos : 0 < 1 + xt := by linarith [ih.1]
      have hnext : stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) (t + 1) = xt + 1 / (1 + xt) := by
        have hxt_alg : xt * (xt / (1 + xt)) + 1 = xt + 1 / (1 + xt) := by
          field_simp [hpos.ne']; ring
        rw [stateRollout_succ]; dsimp [f]
        change xt * (|xt| / (1 + |xt|)) + 1 = xt + 1 / (1 + xt)
        rw [abs_of_nonneg ih.1]; exact hxt_alg
      rw [hnext]; refine ⟨add_nonneg ih.1 (div_nonneg zero_le_one hpos.le), ?_⟩
      have hsq : (xt + 1 / (1 + xt)) ^ 2 = xt ^ 2 + (2 * xt * (1 + xt) + 1) / (1 + xt) ^ 2 := by
        field_simp [hpos.ne']; ring
      have hge1 : 1 ≤ (2 * xt * (1 + xt) + 1) / (1 + xt) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpos)]; nlinarith [ih.1]
      push_cast; linarith [ih.2]
  refine ⟨ODE.isClassK_div_one_add, ODE.not_isClassKInf_div_one_add, hlyap_ineq,
    fun t ↦ (htraj t).2, fun ⟨β, γ, hiss⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (γ 1) 0) ^ 2)
  have hN_bd := hiss.norm_sub_le_of_forall_le 0 (fun _ ↦ 1) (M := 1) (fun _ ↦ by simp) N
  simp only [sub_self, norm_zero, hiss.isClassKL.map_zero_left (Nat.cast_nonneg N), zero_add,
    sub_zero, Real.norm_eq_abs] at hN_bd
  have hsq_le : (stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) N) ^ 2 ≤ (max (γ 1) 0) ^ 2 := by
    rw [← sq_abs]; nlinarith [hN_bd.trans (le_max_left (γ 1) 0),
      abs_nonneg (stateRollout (fun _ x u ↦ f x u) 0 (fun _ ↦ 1) N)]
  linarith [(htraj N).2]

end Witnesses

end Dynamics
