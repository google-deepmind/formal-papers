module

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Adaptive Sub-Stepped Forward Euler and Combined-Step Strang Splitting

Abstract symmetric Strang operator splitting, combined interior step telescoping (half-step fusion
and interior-step merging), bridges to `TauCeti.Semigroups.StronglyContinuousSemigroup.strangStep`
and `StronglyContinuousGroup.strangStep`, uniform and state-adaptive forward Euler sub-stepping
with exact half-step additivity and CFL strong-stability preservation, Lipschitz and exponential
stability estimates on normed spaces, and non-commutativity, accuracy, and sharpness results on
`[Nontrivial E]`.

## Main declarations

- `strangSplitStep`, `strangCombinedInteriorStep`, `strangSplitStep_eq_comp`,
  `strangSplitStep_congr`, `strangSplitStep_iterate_eq_fused`,
  `strangSplitStep_iterate_eq_combined`, `strangSplitStep_iterate_eq_combined_of_pos`,
  `strangSplitStep_iterate_le_of_mono`: abstract symmetric Strang splitting and exact combined
  interior step telescoping over arbitrary horizons.
- `TauCeti.Semigroups.strangSplitStep_realOperator_eq`,
  `TauCeti.Semigroups.strangCombinedInteriorStep_realOperator_eq`,
  `TauCeti.Semigroups.strangSplitStep_realOperator_iterate_eq_pow`,
  `TauCeti.Semigroups.strangSplitStep_realOperator_iterate_eq_combined`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.strangStep_pow_succ_eq_comp`,
  `TauCeti.Semigroups.strangSplitStep_group_eq`,
  `TauCeti.Semigroups.strangSplitStep_group_iterate_eq_combined`: bridges between abstract Strang
  splitting and `C₀`-semigroup / `C₀`-group propagators.
- `substepForwardEuler`, `substepForwardEuler_iterate_div`, `substepForwardEuler_half_comp`,
  `substepForwardEuler_smul_id`, `substepForwardEuler_id`,
  `strangSplitStep_substepForwardEuler_iterate_eq_combined`,
  `substepForwardEuler_strong_stability`, `adaptiveSubstepForwardEuler`,
  `adaptiveSubstepForwardEuler_const_selector`,
  `adaptiveSubstepForwardEuler_eq_forwardEulerStep_of_eq_one`,
  `strangSplitStep_adaptiveSubstepForwardEuler_iterate_eq_combined`,
  `adaptiveSubstepForwardEuler_strong_stability`: uniform and state-adaptive forward Euler
  sub-stepping, exact half-step additivity, Strang telescoping, and CFL strong stability.
- `norm_strangSplitStep_sub_le`, `norm_strangSplitStep_iterate_sub_le`,
  `norm_strangSplitStep_iterate_sub_le_exp`, `norm_forwardEulerStep_sub_le`,
  `norm_forwardEulerStep_sub_le_abs`, `norm_substepForwardEuler_sub_le`,
  `norm_substepForwardEuler_sub_le_exp`, `norm_adaptiveSubstepForwardEuler_sub_le_of_eq`,
  `norm_adaptiveSubstepForwardEuler_sub_le_exp_of_eq`,
  `norm_adaptiveSubstepForwardEuler_sub_fixed_le_exp`,
  `norm_strangSplitStep_substepForwardEuler_iterate_sub_le`,
  `norm_strangSplitStep_substepForwardEuler_iterate_sub_le_exp`: Lipschitz and exponential
  stability estimates on normed groups and real normed vector spaces.
- `substepForwardEuler_two_id_ne_forwardEulerStep_id`, `exists_strangSplitStep_noncomm_witness`,
  `substepForwardEuler_two_id_local_error_lt`, `substepForwardEuler_lipschitz_sharp_witness`:
  non-commutativity, separation, accuracy, and sharpness results on nontrivial spaces.

## References

* Konstantinos A Mountris, Esther Pueyo, *A dual adaptive explicit time integration algorithm
  for efficiently solving the cardiac monodomain equation*, arXiv:2011.04747 (2020) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### Abstract Strang Splitting and Combined Interior Step Telescoping -/

section StrangSplitting
variable {X : Type*}

/-- Symmetric Strang operator splitting step
`S_{dt}(u) = φD (dt / 2) (φR dt (φD (dt / 2) u))` for two step-size-indexed propagator
families `φD φR : ℝ → X → X`. -/
@[expose] noncomputable def strangSplitStep (φD φR : ℝ → X → X) (dt : ℝ) (u : X) : X :=
  φD (dt / 2) (φR dt (φD (dt / 2) u))

/-- Definitional unfolding of `strangSplitStep`. -/
lemma strangSplitStep_def (φD φR : ℝ → X → X) :
    strangSplitStep φD φR = fun dt u ↦ φD (dt / 2) (φR dt (φD (dt / 2) u)) := rfl

/-- Evaluation formula for `strangSplitStep`. -/
@[simp, grind =] lemma strangSplitStep_apply (φD φR : ℝ → X → X) (dt : ℝ) (u : X) :
    strangSplitStep φD φR dt u = φD (dt / 2) (φR dt (φD (dt / 2) u)) := rfl

/-- Composition form `strangSplitStep φD φR dt = φD (dt / 2) ∘ φR dt ∘ φD (dt / 2)`. -/
theorem strangSplitStep_eq_comp (φD φR : ℝ → X → X) (dt : ℝ) :
    strangSplitStep φD φR dt = φD (dt / 2) ∘ φR dt ∘ φD (dt / 2) := rfl

/-- Congruence of `strangSplitStep` when the half-step outer propagators and full-step inner
propagators agree pointwise. -/
theorem strangSplitStep_congr {φD₁ φD₂ φR₁ φR₂ : ℝ → X → X} {dt : ℝ}
    (hD : ∀ x : X, φD₁ (dt / 2) x = φD₂ (dt / 2) x)
    (hR : ∀ x : X, φR₁ dt x = φR₂ dt x) (u : X) :
    strangSplitStep φD₁ φR₁ dt u = strangSplitStep φD₂ φR₂ dt u := by
  simp only [strangSplitStep_apply, hD, hR]

/-- A common fixed point of `φD (dt / 2)` and `φR dt` is fixed by `strangSplitStep φD φR dt`. -/
theorem strangSplitStep_eq_self_of_fixed {φD φR : ℝ → X → X} {dt : ℝ} {u : X}
    (hD : φD (dt / 2) u = u) (hR : φR dt u = u) :
    strangSplitStep φD φR dt u = u := by
  rw [strangSplitStep_apply, hD, hR, hD]

/-- Every iterate of `strangSplitStep φD φR dt` fixes any common fixed point of `φD (dt / 2)`
and `φR dt`. -/
theorem strangSplitStep_iterate_eq_self_of_fixed {φD φR : ℝ → X → X} {dt : ℝ} {u : X}
    (hD : φD (dt / 2) u = u) (hR : φR dt u = u) (N : ℕ) :
    (strangSplitStep φD φR dt)^[N] u = u :=
  Function.IsFixedPt.iterate (strangSplitStep_eq_self_of_fixed hD hR) N

/-- Combined interior Strang step `M_{dt}(u) = φR dt (φD dt u)` formed by fusing adjacent
half-steps of `φD` between successive Strang steps. -/
@[expose] def strangCombinedInteriorStep (φD φR : ℝ → X → X) (dt : ℝ) (u : X) : X :=
  φR dt (φD dt u)

/-- Definitional unfolding of `strangCombinedInteriorStep`. -/
lemma strangCombinedInteriorStep_def (φD φR : ℝ → X → X) :
    strangCombinedInteriorStep φD φR = fun dt u ↦ φR dt (φD dt u) := rfl

/-- Evaluation formula for `strangCombinedInteriorStep`. -/
@[simp, grind =] lemma strangCombinedInteriorStep_apply (φD φR : ℝ → X → X) (dt : ℝ) (u : X) :
    strangCombinedInteriorStep φD φR dt u = φR dt (φD dt u) := rfl

/-- Composition form `strangCombinedInteriorStep φD φR dt = φR dt ∘ φD dt`. -/
theorem strangCombinedInteriorStep_eq_comp (φD φR : ℝ → X → X) (dt : ℝ) :
    strangCombinedInteriorStep φD φR dt = φR dt ∘ φD dt := rfl

/-- Congruence of `strangCombinedInteriorStep` under pointwise agreement of `φD dt` and
`φR dt`. -/
theorem strangCombinedInteriorStep_congr {φD₁ φD₂ φR₁ φR₂ : ℝ → X → X} {dt : ℝ}
    (hD : ∀ x : X, φD₁ dt x = φD₂ dt x) (hR : ∀ x : X, φR₁ dt x = φR₂ dt x) (u : X) :
    strangCombinedInteriorStep φD₁ φR₁ dt u = strangCombinedInteriorStep φD₂ φR₂ dt u := by
  simp only [strangCombinedInteriorStep_apply, hD, hR]

/-- **General Fused-Step Strang Horizon Telescoping**: if two consecutive half-steps of `φD`
compose to a fused propagator `ψD : X → X`, then `N + 1` Strang steps telescope into one
initial half-step `φD (dt / 2)`, one `φR dt`, `N` fused interior steps `φR dt ∘ ψD`, and
one closing half-step `φD (dt / 2)`. -/
theorem strangSplitStep_iterate_eq_fused {φD φR : ℝ → X → X} {ψD : X → X} {dt : ℝ}
    (hfuse : ∀ x : X, φD (dt / 2) (φD (dt / 2) x) = ψD x) (N : ℕ) (u : X) :
    (strangSplitStep φD φR dt)^[N + 1] u =
      φD (dt / 2) ((fun x ↦ φR dt (ψD x))^[N] (φR dt (φD (dt / 2) u))) := by
  induction N with
  | zero => simp [strangSplitStep_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, strangSplitStep_apply, hfuse,
      ← Function.iterate_succ_apply' (fun x ↦ φR dt (ψD x)) m]

/-- Positive-horizon (`1 ≤ N`) form of `strangSplitStep_iterate_eq_fused`. -/
theorem strangSplitStep_iterate_eq_fused_of_pos {φD φR : ℝ → X → X} {ψD : X → X} {dt : ℝ}
    (hfuse : ∀ x : X, φD (dt / 2) (φD (dt / 2) x) = ψD x) {N : ℕ} (hN : 1 ≤ N) (u : X) :
    (strangSplitStep φD φR dt)^[N] u =
      φD (dt / 2) ((fun x ↦ φR dt (ψD x))^[N - 1] (φR dt (φD (dt / 2) u))) := by
  cases N with
  | zero => omega
  | succ m => simpa only [Nat.add_sub_cancel] using strangSplitStep_iterate_eq_fused hfuse m u

/-- **Combined Interior-Step Horizon Telescoping**: when `φD` satisfies the half-step additivity
law `φD (dt / 2) (φD (dt / 2) x) = φD dt x`, `N + 1` symmetric Strang steps collapse into one
opening half-step, one `φR dt`, `N` combined interior steps `strangCombinedInteriorStep φD φR dt`,
and one closing half-step. -/
theorem strangSplitStep_iterate_eq_combined {φD φR : ℝ → X → X} {dt : ℝ}
    (hadd : ∀ x : X, φD (dt / 2) (φD (dt / 2) x) = φD dt x) (N : ℕ) (u : X) :
    (strangSplitStep φD φR dt)^[N + 1] u =
      φD (dt / 2) ((strangCombinedInteriorStep φD φR dt)^[N] (φR dt (φD (dt / 2) u))) :=
  strangSplitStep_iterate_eq_fused (ψD := φD dt) hadd N u

/-- Positive-horizon (`1 ≤ N`) form of `strangSplitStep_iterate_eq_combined`. -/
theorem strangSplitStep_iterate_eq_combined_of_pos {φD φR : ℝ → X → X} {dt : ℝ}
    (hadd : ∀ x : X, φD (dt / 2) (φD (dt / 2) x) = φD dt x) {N : ℕ} (hN : 1 ≤ N) (u : X) :
    (strangSplitStep φD φR dt)^[N] u =
      φD (dt / 2) ((strangCombinedInteriorStep φD φR dt)^[N - 1] (φR dt (φD (dt / 2) u))) :=
  strangSplitStep_iterate_eq_fused_of_pos (ψD := φD dt) hadd hN u

/-- Monotone functional preservation under iterated Strang splitting: if both `φD (dt / 2)` and
`φR dt` are non-increasing for `J : X → ℝ`, then so is `(strangSplitStep φD φR dt)^[N]`. -/
theorem strangSplitStep_iterate_le_of_mono {J : X → ℝ} {φD φR : ℝ → X → X} {dt : ℝ}
    (hD : ∀ x : X, J (φD (dt / 2) x) ≤ J x) (hR : ∀ x : X, J (φR dt x) ≤ J x)
    (N : ℕ) (u : X) :
    J ((strangSplitStep φD φR dt)^[N] u) ≤ J u := by
  induction N with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', strangSplitStep_apply]
    exact (hD _).trans ((hR _).trans ((hD _).trans ih))

end StrangSplitting

/-! ### Semigroup and Group Bridges -/

namespace TauCeti.Semigroups
section SemigroupBridges
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `strangSplitStep` on `C₀`-semigroup real-time operators coincides with
`StronglyContinuousSemigroup.strangStep`. -/
theorem strangSplitStep_realOperator_eq (SA SB : StronglyContinuousSemigroup E)
    (h : ℝ) (u : E) :
    strangSplitStep (fun t x ↦ SA.realOperator t x) (fun t x ↦ SB.realOperator t x) h u =
      SA.strangStep SB h u := by
  rw [strangSplitStep_apply, SA.strangStep_apply]

/-- `strangCombinedInteriorStep` on `C₀`-semigroup real-time operators coincides with the
reversed Lie–Trotter step `SB.lieTrotterStep SA h`. -/
theorem strangCombinedInteriorStep_realOperator_eq (SA SB : StronglyContinuousSemigroup E)
    (h : ℝ) (u : E) :
    strangCombinedInteriorStep (fun t x ↦ SA.realOperator t x)
        (fun t x ↦ SB.realOperator t x) h u =
      SB.lieTrotterStep SA h u := by
  rw [strangCombinedInteriorStep_apply, SB.lieTrotterStep_apply]

/-- Iterating `strangSplitStep` on `C₀`-semigroup real-time operators agrees with applying
the operator power `(SA.strangStep SB h) ^ N`. -/
theorem strangSplitStep_realOperator_iterate_eq_pow (SA SB : StronglyContinuousSemigroup E)
    (h : ℝ) (N : ℕ) (u : E) :
    (strangSplitStep (fun t x ↦ SA.realOperator t x) (fun t x ↦ SB.realOperator t x) h)^[N] u =
      ((SA.strangStep SB h) ^ N) u := by
  induction N with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, strangSplitStep_realOperator_eq, pow_succ',
      mul_apply_eq_comp]

/-- Interior-step merging (half-step fusion) telescoping for `C₀`-semigroup Strang splitting at
`0 ≤ h`. -/
theorem strangSplitStep_realOperator_iterate_eq_combined
    (SA SB : StronglyContinuousSemigroup E) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) (u : E) :
    (strangSplitStep (fun t x ↦ SA.realOperator t x)
        (fun t x ↦ SB.realOperator t x) h)^[N + 1] u =
      SA.realOperator (h / 2)
        ((strangCombinedInteriorStep (fun t x ↦ SA.realOperator t x)
            (fun t x ↦ SB.realOperator t x) h)^[N]
          (SB.realOperator h (SA.realOperator (h / 2) u))) := by
  refine strangSplitStep_iterate_eq_combined (fun x ↦ ?_) N u
  have hh2 : 0 ≤ h / 2 := div_nonneg hh zero_le_two
  rw [← SA.realOperator_add_apply (h / 2) (h / 2) hh2 hh2 x, add_halves]

/-- Positive-horizon (`1 ≤ N`) combined-step telescoping for `C₀`-semigroup Strang splitting
at `0 ≤ h`. -/
theorem strangSplitStep_realOperator_iterate_eq_combined_of_pos
    (SA SB : StronglyContinuousSemigroup E) {h : ℝ} (hh : 0 ≤ h) {N : ℕ} (hN : 1 ≤ N)
    (u : E) :
    (strangSplitStep (fun t x ↦ SA.realOperator t x)
        (fun t x ↦ SB.realOperator t x) h)^[N] u =
      SA.realOperator (h / 2)
        ((strangCombinedInteriorStep (fun t x ↦ SA.realOperator t x)
            (fun t x ↦ SB.realOperator t x) h)^[N - 1]
          (SB.realOperator h (SA.realOperator (h / 2) u))) := by
  cases N with
  | zero => omega
  | succ m =>
    simpa only [Nat.add_sub_cancel] using
      strangSplitStep_realOperator_iterate_eq_combined SA SB hh m u

/-- Continuous-linear-map power telescoping for `StronglyContinuousSemigroup.strangStep` at
`0 ≤ h`: `(SA.strangStep SB h) ^ (N + 1)` factors through `(SB.lieTrotterStep SA h) ^ N`. -/
theorem StronglyContinuousSemigroup.strangStep_pow_succ_eq_comp
    (SA SB : StronglyContinuousSemigroup E) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    (SA.strangStep SB h) ^ (N + 1) =
      (SA.realOperator (h / 2)).comp
        (((SB.lieTrotterStep SA h) ^ N).comp
          ((SB.realOperator h).comp (SA.realOperator (h / 2)))) := by
  ext u
  rw [← strangSplitStep_realOperator_iterate_eq_pow,
    strangSplitStep_realOperator_iterate_eq_combined SA SB hh N u,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  congr 1
  have hiter : ∀ (m : ℕ) (w : E),
      (strangCombinedInteriorStep (fun t x ↦ SA.realOperator t x)
          (fun t x ↦ SB.realOperator t x) h)^[m] w =
        ((SB.lieTrotterStep SA h) ^ m) w := by
    intro m
    induction m with
    | zero => intro w; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', ih, strangCombinedInteriorStep_realOperator_eq,
        pow_succ', mul_apply_eq_comp]
  exact hiter N _

/-- `strangSplitStep` on `C₀`-groups coincides with `StronglyContinuousGroup.strangStep`. -/
theorem strangSplitStep_group_eq (UA UB : StronglyContinuousGroup E) (h : ℝ) (u : E) :
    strangSplitStep (fun t x ↦ UA t x) (fun t x ↦ UB t x) h u = UA.strangStep UB h u := by
  rw [strangSplitStep_apply, UA.strangStep_apply]

/-- Interior-step merging (half-step fusion) telescoping for `C₀`-group Strang splitting at
arbitrary real step sizes `h : ℝ`. -/
theorem strangSplitStep_group_iterate_eq_combined (UA UB : StronglyContinuousGroup E)
    (h : ℝ) (N : ℕ) (u : E) :
    (strangSplitStep (fun t x ↦ UA t x) (fun t x ↦ UB t x) h)^[N + 1] u =
      UA (h / 2)
        ((strangCombinedInteriorStep (fun t x ↦ UA t x) (fun t x ↦ UB t x) h)^[N]
          (UB h (UA (h / 2) u))) :=
  strangSplitStep_iterate_eq_combined
    (fun x ↦ by rw [← UA.map_add_apply (h / 2) (h / 2) x, add_halves]) N u

end SemigroupBridges
end TauCeti.Semigroups

/-! ### Uniform and State-Adaptive Forward Euler Sub-Stepping -/

section SubstepForwardEuler
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Uniform `k`-substep forward Euler advance `(forwardEulerStep L (dt / k))^[k] u` over a
macro time increment `dt : ℝ`. At `k = 0`, the zero-fold iterate returns `u`. -/
@[expose] noncomputable def substepForwardEuler (L : V → V) (k : ℕ) (dt : ℝ) (u : V) : V :=
  (forwardEulerStep L (dt / k))^[k] u

/-- Definitional unfolding of `substepForwardEuler`. -/
lemma substepForwardEuler_def (L : V → V) (k : ℕ) (dt : ℝ) (u : V) :
    substepForwardEuler L k dt u = (forwardEulerStep L (dt / k))^[k] u := rfl

/-- With `k = 0` substeps, `substepForwardEuler` is the identity map. -/
@[simp, grind =] lemma substepForwardEuler_zero (L : V → V) (dt : ℝ) (u : V) :
    substepForwardEuler L 0 dt u = u := rfl

/-- With `k = 1` substep, `substepForwardEuler` reduces to a single `forwardEulerStep`. -/
@[simp, grind =] lemma substepForwardEuler_one (L : V → V) (dt : ℝ) (u : V) :
    substepForwardEuler L 1 dt u = forwardEulerStep L dt u := by
  simp [substepForwardEuler_def]

/-- At zero macro step size `dt = 0`, `substepForwardEuler` fixes every state `u`. -/
@[simp, grind =] lemma substepForwardEuler_zero_step (L : V → V) (k : ℕ) (u : V) :
    substepForwardEuler L k 0 u = u := by
  rw [substepForwardEuler_def, zero_div]
  exact Function.IsFixedPt.iterate (by simp [Function.IsFixedPt, forwardEulerStep_apply]) k

/-- Any equilibrium state `u` with `L u = 0` is fixed by `substepForwardEuler L k dt`. -/
theorem substepForwardEuler_eq_self_of_apply_zero {L : V → V} {u : V} (hu : L u = 0)
    (k : ℕ) (dt : ℝ) : substepForwardEuler L k dt u = u := by
  rw [substepForwardEuler_def]
  exact Function.IsFixedPt.iterate (by simp [Function.IsFixedPt, forwardEulerStep_apply, hu]) k

/-- Congruence of `substepForwardEuler` under pointwise equality of the drift operator `L`. -/
theorem substepForwardEuler_congr {L₁ L₂ : V → V} (hL : ∀ x : V, L₁ x = L₂ x)
    (k : ℕ) (dt : ℝ) (u : V) :
    substepForwardEuler L₁ k dt u = substepForwardEuler L₂ k dt u := by
  have hstep : forwardEulerStep L₁ (dt / k) = forwardEulerStep L₂ (dt / k) := by
    ext x; simp [forwardEulerStep_apply, hL x]
  simp only [substepForwardEuler_def, hstep]

/-- Multiplicative substep composition law: iterating `m` macro steps of `l`-substep forward
Euler with step size `dt / m` equals a single `m * l`-substep forward Euler step of size
`dt`. -/
theorem substepForwardEuler_iterate_div (L : V → V) (m l : ℕ) (dt : ℝ) (u : V) :
    (substepForwardEuler L l (dt / m))^[m] u = substepForwardEuler L (m * l) dt u := by
  have hstep : dt / (m : ℝ) / (l : ℝ) = dt / ((m * l : ℕ) : ℝ) := by rw [div_div, Nat.cast_mul]
  change ((forwardEulerStep L (dt / (m : ℝ) / (l : ℝ)))^[l])^[m] u =
    (forwardEulerStep L (dt / ((m * l : ℕ) : ℝ)))^[m * l] u
  rw [hstep, ← Function.iterate_mul, mul_comm]

/-- **Exact Half-Step Additivity Law**: applying two `l`-substep forward Euler half-steps
of size `dt / 2` equals a single `2 * l`-substep forward Euler step of size `dt`. -/
theorem substepForwardEuler_half_comp (L : V → V) (l : ℕ) (dt : ℝ) (u : V) :
    substepForwardEuler L l (dt / 2) (substepForwardEuler L l (dt / 2) u) =
      substepForwardEuler L (2 * l) dt u := by
  simpa [Function.iterate_succ_apply'] using substepForwardEuler_iterate_div L 2 l dt u

/-- Closed-form action of `substepForwardEuler` on scalar linear drift `x ↦ c • x`:
`substepForwardEuler (fun x ↦ c • x) k dt u = (1 + dt / k * c) ^ k • u`. -/
theorem substepForwardEuler_smul_id (c : ℝ) (k : ℕ) (dt : ℝ) (u : V) :
    substepForwardEuler (fun x : V ↦ c • x) k dt u = (1 + dt / k * c) ^ k • u := by
  rw [substepForwardEuler_def]; set τ : ℝ := dt / k
  have hiter : ∀ m : ℕ, (forwardEulerStep (fun x : V ↦ c • x) τ)^[m] u =
      (1 + τ * c) ^ m • u := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, forwardEulerStep_apply, smul_smul, smul_smul,
        ← add_smul, pow_succ]
      congr 1; ring
  exact hiter k

/-- Closed-form action of `substepForwardEuler` on the identity drift `id`:
`substepForwardEuler id k dt u = (1 + dt / k) ^ k • u`. -/
theorem substepForwardEuler_id (k : ℕ) (dt : ℝ) (u : V) :
    substepForwardEuler (id : V → V) k dt u = (1 + dt / k) ^ k • u := by
  rw [substepForwardEuler_congr (L₂ := fun x : V ↦ (1 : ℝ) • x) (fun x ↦ by simp) k dt u,
    substepForwardEuler_smul_id, mul_one]

/-- **Strang Telescoping Corollary for Uniform Sub-Stepped Forward Euler**: `N + 1` symmetric
Strang steps with `l`-substep forward Euler diffusion half-steps collapse to `N` combined
interior steps using `2 * l`-substep forward Euler full steps, bracketed by two `l`-substep
half-steps. -/
theorem strangSplitStep_substepForwardEuler_iterate_eq_combined (L : V → V) (l : ℕ)
    (φR : ℝ → V → V) (dt : ℝ) (N : ℕ) (u : V) :
    (strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt)^[N + 1] u =
      substepForwardEuler L l (dt / 2)
        ((fun x ↦ φR dt (substepForwardEuler L (2 * l) dt x))^[N]
          (φR dt (substepForwardEuler L l (dt / 2) u))) :=
  strangSplitStep_iterate_eq_fused (substepForwardEuler_half_comp L l dt) N u

/-- Positive-horizon (`1 ≤ N`) form of
`strangSplitStep_substepForwardEuler_iterate_eq_combined`. -/
theorem strangSplitStep_substepForwardEuler_iterate_eq_combined_of_pos (L : V → V) (l : ℕ)
    (φR : ℝ → V → V) (dt : ℝ) {N : ℕ} (hN : 1 ≤ N) (u : V) :
    (strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt)^[N] u =
      substepForwardEuler L l (dt / 2)
        ((fun x ↦ φR dt (substepForwardEuler L (2 * l) dt x))^[N - 1]
          (φR dt (substepForwardEuler L l (dt / 2) u))) :=
  strangSplitStep_iterate_eq_fused_of_pos (substepForwardEuler_half_comp L l dt) hN u

/-- **CFL Strong Stability for Uniform Sub-Stepped Forward Euler**: if a functional `J : V → ℝ`
is non-increasing under `forwardEulerStep L τ` for all `τ ∈ [0, τ_FE]`, then `k`-substep
forward Euler preserves `J` whenever `0 ≤ dt` and `dt ≤ k * τ_FE`. -/
theorem substepForwardEuler_strong_stability {J : V → ℝ} {L : V → V} {τ_FE dt : ℝ} {k : ℕ}
    (u : V) (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ x : V, J (forwardEulerStep L τ x) ≤ J x)
    (hdt : 0 ≤ dt) (hcfl : dt ≤ (k : ℝ) * τ_FE) :
    J (substepForwardEuler L k dt u) ≤ J u := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hτ : dt / k ∈ Set.Icc 0 τ_FE :=
      ⟨div_nonneg hdt hk_real.le, (div_le_iff₀ hk_real).mpr (by linarith)⟩
    rw [substepForwardEuler_def]
    have hiter : ∀ m : ℕ, J ((forwardEulerStep L (dt / k))^[m] u) ≤ J u := fun m ↦ by
      induction m with
      | zero => exact le_rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hFE (dt / k) hτ _).trans ih
    exact hiter k

/-- State- and step-size-adaptive forward Euler sub-stepping with substep-count selector
`κ : ℝ → V → ℕ`: at `(dt, u)`, advances `u` by `κ dt u` uniform forward Euler substeps over
`[0, dt]`. -/
@[expose] noncomputable def adaptiveSubstepForwardEuler (L : V → V) (κ : ℝ → V → ℕ)
    (dt : ℝ) (u : V) : V :=
  substepForwardEuler L (κ dt u) dt u

/-- Definitional unfolding of `adaptiveSubstepForwardEuler`. -/
lemma adaptiveSubstepForwardEuler_def (L : V → V) (κ : ℝ → V → ℕ) :
    adaptiveSubstepForwardEuler L κ = fun dt u ↦ substepForwardEuler L (κ dt u) dt u := rfl

/-- Evaluation formula for `adaptiveSubstepForwardEuler`. -/
@[simp, grind =] lemma adaptiveSubstepForwardEuler_apply (L : V → V) (κ : ℝ → V → ℕ)
    (dt : ℝ) (u : V) :
    adaptiveSubstepForwardEuler L κ dt u = substepForwardEuler L (κ dt u) dt u := rfl

/-- With a constant substep selector `κ _ _ = k`, `adaptiveSubstepForwardEuler` reduces to
uniform `substepForwardEuler L k`. -/
theorem adaptiveSubstepForwardEuler_const_selector (L : V → V) (k : ℕ) (dt : ℝ) (u : V) :
    adaptiveSubstepForwardEuler L (fun _ _ ↦ k) dt u = substepForwardEuler L k dt u := rfl

/-- When the selector chooses a single substep (`κ dt u = 1`), `adaptiveSubstepForwardEuler`
equals `forwardEulerStep L dt u`. -/
theorem adaptiveSubstepForwardEuler_eq_forwardEulerStep_of_eq_one {L : V → V}
    {κ : ℝ → V → ℕ} {dt : ℝ} {u : V} (hκ : κ dt u = 1) :
    adaptiveSubstepForwardEuler L κ dt u = forwardEulerStep L dt u := by
  rw [adaptiveSubstepForwardEuler_apply, hκ, substepForwardEuler_one]

/-- When the selector chooses zero substeps (`κ dt u = 0`), `adaptiveSubstepForwardEuler`
returns `u`. -/
theorem adaptiveSubstepForwardEuler_eq_self_of_eq_zero {L : V → V} {κ : ℝ → V → ℕ}
    {dt : ℝ} {u : V} (hκ : κ dt u = 0) :
    adaptiveSubstepForwardEuler L κ dt u = u := by
  rw [adaptiveSubstepForwardEuler_apply, hκ, substepForwardEuler_zero]

/-- At zero macro step size `dt = 0`, `adaptiveSubstepForwardEuler` fixes every state `u`. -/
theorem adaptiveSubstepForwardEuler_zero_step (L : V → V) (κ : ℝ → V → ℕ)
    (u : V) : adaptiveSubstepForwardEuler L κ 0 u = u := by
  rw [adaptiveSubstepForwardEuler_apply, substepForwardEuler_zero_step]

/-- Any equilibrium state `u` with `L u = 0` is fixed by `adaptiveSubstepForwardEuler` for
every substep selector `κ`. -/
theorem adaptiveSubstepForwardEuler_eq_self_of_apply_zero {L : V → V} {κ : ℝ → V → ℕ}
    {u : V} (hu : L u = 0) (dt : ℝ) :
    adaptiveSubstepForwardEuler L κ dt u = u :=
  substepForwardEuler_eq_self_of_apply_zero hu (κ dt u) dt

/-- Congruence of `adaptiveSubstepForwardEuler` when the drift operators agree everywhere and
the substep selectors agree at `(dt, u)`. -/
theorem adaptiveSubstepForwardEuler_congr {L₁ L₂ : V → V} {κ₁ κ₂ : ℝ → V → ℕ} {dt : ℝ} {u : V}
    (hL : ∀ x : V, L₁ x = L₂ x) (hκ : κ₁ dt u = κ₂ dt u) :
    adaptiveSubstepForwardEuler L₁ κ₁ dt u = adaptiveSubstepForwardEuler L₂ κ₂ dt u := by
  rw [adaptiveSubstepForwardEuler_apply, adaptiveSubstepForwardEuler_apply, hκ]
  exact substepForwardEuler_congr hL (κ₂ dt u) dt u

/-- Interior-step merging telescoping for adaptive sub-stepped Strang splitting whenever the
half-step substep selector is spatially uniform (`κ (dt / 2) x = l` for all `x`). -/
theorem strangSplitStep_adaptiveSubstepForwardEuler_iterate_eq_combined {L : V → V}
    {κ : ℝ → V → ℕ} {l : ℕ} {dt : ℝ} (hκ : ∀ x : V, κ (dt / 2) x = l)
    (φR : ℝ → V → V) (N : ℕ) (u : V) :
    (strangSplitStep (adaptiveSubstepForwardEuler L κ) φR dt)^[N + 1] u =
      substepForwardEuler L l (dt / 2)
        ((fun x ↦ φR dt (substepForwardEuler L (2 * l) dt x))^[N]
          (φR dt (substepForwardEuler L l (dt / 2) u))) := by
  have hstep : strangSplitStep (adaptiveSubstepForwardEuler L κ) φR dt =
      strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt := by
    ext x
    exact strangSplitStep_congr
      (fun y ↦ by rw [adaptiveSubstepForwardEuler_apply, hκ y]) (fun _ ↦ rfl) x
  rw [hstep]
  exact strangSplitStep_substepForwardEuler_iterate_eq_combined L l φR dt N u

/-- **Pointwise CFL Strong Stability for State-Adaptive Forward Euler Sub-Stepping**: if
`J : V → ℝ` is non-increasing under `forwardEulerStep L τ` for all `τ ∈ [0, τ_FE]`, then
`adaptiveSubstepForwardEuler L κ dt u` preserves `J` whenever `0 ≤ dt` and
`dt ≤ (κ dt u : ℝ) * τ_FE`. -/
theorem adaptiveSubstepForwardEuler_strong_stability {J : V → ℝ} {L : V → V}
    {κ : ℝ → V → ℕ} {τ_FE dt : ℝ} (u : V)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ x : V, J (forwardEulerStep L τ x) ≤ J x)
    (hdt : 0 ≤ dt) (hcfl : dt ≤ (κ dt u : ℝ) * τ_FE) :
    J (adaptiveSubstepForwardEuler L κ dt u) ≤ J u :=
  substepForwardEuler_strong_stability u hFE hdt hcfl

end SubstepForwardEuler

/-! ### Lipschitz and Exponential Stability Bounds -/

section NormedGroupStability
variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_iterate_sub_le_pow {f : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ C * ‖u - v‖) (m : ℕ) (u v : E) :
    ‖f^[m] u - f^[m] v‖ ≤ C ^ m * ‖u - v‖ := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc
      ‖f (f^[n] u) - f (f^[n] v)‖ ≤ C * ‖f^[n] u - f^[n] v‖ := hf _ _
      _ ≤ C * (C ^ n * ‖u - v‖) := mul_le_mul_of_nonneg_left ih hC
      _ = C * C ^ n * ‖u - v‖ := by ring

/-- Single-step Lipschitz stability bound for `strangSplitStep` on a normed additive group:
if `φD (dt / 2)` is `CD`-Lipschitz and `φR dt` is `CR`-Lipschitz (`0 ≤ CD`, `0 ≤ CR`), then
`strangSplitStep φD φR dt` is `(CD ^ 2 * CR)`-Lipschitz. -/
theorem norm_strangSplitStep_sub_le {φD φR : ℝ → E → E} {CD CR dt : ℝ}
    (hCD : 0 ≤ CD) (hCR : 0 ≤ CR)
    (hD : ∀ u v : E, ‖φD (dt / 2) u - φD (dt / 2) v‖ ≤ CD * ‖u - v‖)
    (hR : ∀ u v : E, ‖φR dt u - φR dt v‖ ≤ CR * ‖u - v‖) (u v : E) :
    ‖strangSplitStep φD φR dt u - strangSplitStep φD φR dt v‖ ≤
      (CD ^ 2 * CR) * ‖u - v‖ := by
  rw [strangSplitStep_apply, strangSplitStep_apply]
  calc
    ‖φD (dt / 2) (φR dt (φD (dt / 2) u)) - φD (dt / 2) (φR dt (φD (dt / 2) v))‖
        ≤ CD * ‖φR dt (φD (dt / 2) u) - φR dt (φD (dt / 2) v)‖ := hD _ _
    _ ≤ CD * (CR * ‖φD (dt / 2) u - φD (dt / 2) v‖) :=
      mul_le_mul_of_nonneg_left (hR _ _) hCD
    _ ≤ CD * (CR * (CD * ‖u - v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD u v) hCR) hCD
    _ = (CD ^ 2 * CR) * ‖u - v‖ := by ring

/-- Iterated Lipschitz stability bound for `strangSplitStep` on a normed additive group:
`‖(strangSplitStep φD φR dt)^[N] u - (strangSplitStep φD φR dt)^[N] v‖ ≤`
`(CD ^ 2 * CR) ^ N * ‖u - v‖`. -/
theorem norm_strangSplitStep_iterate_sub_le {φD φR : ℝ → E → E} {CD CR dt : ℝ}
    (hCD : 0 ≤ CD) (hCR : 0 ≤ CR)
    (hD : ∀ u v : E, ‖φD (dt / 2) u - φD (dt / 2) v‖ ≤ CD * ‖u - v‖)
    (hR : ∀ u v : E, ‖φR dt u - φR dt v‖ ≤ CR * ‖u - v‖) (N : ℕ) (u v : E) :
    ‖(strangSplitStep φD φR dt)^[N] u - (strangSplitStep φD φR dt)^[N] v‖ ≤
      (CD ^ 2 * CR) ^ N * ‖u - v‖ :=
  norm_iterate_sub_le_pow (by positivity) (norm_strangSplitStep_sub_le hCD hCR hD hR) N u v

/-- Exponential growth-rate stability bound for iterated `strangSplitStep` on a normed
additive group: if `φD (dt / 2)` has Lipschitz factor `exp ((dt / 2) * ωD)` and `φR dt` has
Lipschitz factor `exp (dt * ωR)`, then `N` Strang steps have Lipschitz factor
`exp (N * dt * (ωD + ωR))`. -/
theorem norm_strangSplitStep_iterate_sub_le_exp {φD φR : ℝ → E → E} {ωD ωR dt : ℝ}
    (hD : ∀ u v : E, ‖φD (dt / 2) u - φD (dt / 2) v‖ ≤ Real.exp ((dt / 2) * ωD) * ‖u - v‖)
    (hR : ∀ u v : E, ‖φR dt u - φR dt v‖ ≤ Real.exp (dt * ωR) * ‖u - v‖)
    (N : ℕ) (u v : E) :
    ‖(strangSplitStep φD φR dt)^[N] u - (strangSplitStep φD φR dt)^[N] v‖ ≤
      Real.exp ((N : ℝ) * dt * (ωD + ωR)) * ‖u - v‖ := by
  refine (norm_strangSplitStep_iterate_sub_le (Real.exp_nonneg _) (Real.exp_nonneg _)
    hD hR N u v).trans_eq ?_
  congr 1; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring

end NormedGroupStability

section NormedSpaceStability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-step Lipschitz bound for `forwardEulerStep` at arbitrary step size `τ : ℝ`:
`‖forwardEulerStep L τ u - forwardEulerStep L τ v‖ ≤ (1 + |τ| * K) * ‖u - v‖`. -/
theorem norm_forwardEulerStep_sub_le_abs {L : E → E} {K : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (τ : ℝ) (u v : E) :
    ‖forwardEulerStep L τ u - forwardEulerStep L τ v‖ ≤ (1 + |τ| * K) * ‖u - v‖ := by
  have hsplit : forwardEulerStep L τ u - forwardEulerStep L τ v =
      (u - v) + τ • (L u - L v) := by
    rw [forwardEulerStep_apply, forwardEulerStep_apply, smul_sub]; abel
  have htri := hsplit ▸ norm_add_le (u - v) (τ • (L u - L v))
  rw [norm_smul, Real.norm_eq_abs] at htri
  linarith [mul_le_mul_of_nonneg_left (hL u v) (abs_nonneg τ)]

/-- One-step Lipschitz bound for `forwardEulerStep` at non-negative step size `0 ≤ τ`:
`‖forwardEulerStep L τ u - forwardEulerStep L τ v‖ ≤ (1 + τ * K) * ‖u - v‖`. -/
theorem norm_forwardEulerStep_sub_le {L : E → E} {K τ : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hτ : 0 ≤ τ) (u v : E) :
    ‖forwardEulerStep L τ u - forwardEulerStep L τ v‖ ≤ (1 + τ * K) * ‖u - v‖ := by
  simpa [abs_of_nonneg hτ] using norm_forwardEulerStep_sub_le_abs hL τ u v

/-- Compound Lipschitz bound for uniform `k`-substep forward Euler (`0 ≤ K`, `0 ≤ dt`):
`‖substepForwardEuler L k dt u - substepForwardEuler L k dt v‖ ≤ (1 + (dt / k) * K) ^ k * ‖u - v‖`.
-/
theorem norm_substepForwardEuler_sub_le {L : E → E} {K dt : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K) (hdt : 0 ≤ dt)
    (k : ℕ) (u v : E) :
    ‖substepForwardEuler L k dt u - substepForwardEuler L k dt v‖ ≤
      (1 + (dt / k) * K) ^ k * ‖u - v‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hτ : 0 ≤ dt / k := div_nonneg hdt (Nat.cast_nonneg k)
    rw [substepForwardEuler_def, substepForwardEuler_def]
    exact norm_iterate_sub_le_pow (by positivity) (norm_forwardEulerStep_sub_le hL hτ) k u v

/-- Substep-count-independent exponential Lipschitz bound for uniform `k`-substep forward Euler
(`0 ≤ K`, `0 ≤ dt`):
`‖substepForwardEuler L k dt u - substepForwardEuler L k dt v‖ ≤ Real.exp (dt * K) * ‖u - v‖`. -/
theorem norm_substepForwardEuler_sub_le_exp {L : E → E} {K dt : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K) (hdt : 0 ≤ dt)
    (k : ℕ) (u v : E) :
    ‖substepForwardEuler L k dt u - substepForwardEuler L k dt v‖ ≤
      Real.exp (dt * K) * ‖u - v‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [substepForwardEuler_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hdt hK))
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hpow : (1 + (dt / k) * K) ^ k ≤ Real.exp (dt * K) := calc
      (1 + (dt / k) * K) ^ k ≤ (Real.exp ((dt / k) * K)) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ((dt / k) * K)]) k
      _ = Real.exp ((k : ℝ) * ((dt / k) * K)) := (Real.exp_natCast_mul k _).symm
      _ = Real.exp (dt * K) := by congr 1; field_simp [hk_ne]
    exact (norm_substepForwardEuler_sub_le hL hK hdt k u v).trans
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

/-- Compound Lipschitz bound for `adaptiveSubstepForwardEuler` on any pair `(u, v)` receiving
the same substep count `κ dt u = κ dt v`. -/
theorem norm_adaptiveSubstepForwardEuler_sub_le_of_eq {L : E → E} {κ : ℝ → E → ℕ}
    {K dt : ℝ} (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K) (hdt : 0 ≤ dt)
    {u v : E} (hκ : κ dt u = κ dt v) :
    ‖adaptiveSubstepForwardEuler L κ dt u - adaptiveSubstepForwardEuler L κ dt v‖ ≤
      (1 + (dt / κ dt u) * K) ^ (κ dt u) * ‖u - v‖ := by
  rw [adaptiveSubstepForwardEuler_apply, adaptiveSubstepForwardEuler_apply, ← hκ]
  exact norm_substepForwardEuler_sub_le hL hK hdt (κ dt u) u v

/-- Substep-count-independent exponential Lipschitz bound for `adaptiveSubstepForwardEuler`
whenever `κ dt u = κ dt v`. -/
theorem norm_adaptiveSubstepForwardEuler_sub_le_exp_of_eq {L : E → E} {κ : ℝ → E → ℕ}
    {K dt : ℝ} (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K) (hdt : 0 ≤ dt)
    {u v : E} (hκ : κ dt u = κ dt v) :
    ‖adaptiveSubstepForwardEuler L κ dt u - adaptiveSubstepForwardEuler L κ dt v‖ ≤
      Real.exp (dt * K) * ‖u - v‖ := by
  rw [adaptiveSubstepForwardEuler_apply, adaptiveSubstepForwardEuler_apply, ← hκ]
  exact norm_substepForwardEuler_sub_le_exp hL hK hdt (κ dt u) u v

/-- Equilibrium stability bound for arbitrary state-adaptive forward Euler sub-stepping:
if `L u₀ = 0`, then for every selector `κ : ℝ → E → ℕ` (with no agreement assumption on `κ`),
`‖adaptiveSubstepForwardEuler L κ dt u - u₀‖ ≤ Real.exp (dt * K) * ‖u - u₀‖`. -/
theorem norm_adaptiveSubstepForwardEuler_sub_fixed_le_exp {L : E → E} {κ : ℝ → E → ℕ}
    {K dt : ℝ} {u₀ : E} (hL : ∀ u v : E, ‖L u - L v‖ ≤ K * ‖u - v‖) (hK : 0 ≤ K)
    (hdt : 0 ≤ dt) (hu₀ : L u₀ = 0) (u : E) :
    ‖adaptiveSubstepForwardEuler L κ dt u - u₀‖ ≤ Real.exp (dt * K) * ‖u - u₀‖ := by
  rw [adaptiveSubstepForwardEuler_apply]
  have hfix : substepForwardEuler L (κ dt u) dt u₀ = u₀ :=
    substepForwardEuler_eq_self_of_apply_zero hu₀ (κ dt u) dt
  simpa only [hfix] using norm_substepForwardEuler_sub_le_exp hL hK hdt (κ dt u) u u₀

/-- Compound Lipschitz stability bound for iterated Strang splitting with `l`-substep forward
Euler outer propagator and `CR`-Lipschitz inner propagator (`0 ≤ KD`, `0 ≤ CR`, `0 ≤ dt`). -/
theorem norm_strangSplitStep_substepForwardEuler_iterate_sub_le {L : E → E}
    {φR : ℝ → E → E} {KD CR dt : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ KD * ‖u - v‖) (hKD : 0 ≤ KD) (hCR : 0 ≤ CR)
    (hdt : 0 ≤ dt) (hR : ∀ u v : E, ‖φR dt u - φR dt v‖ ≤ CR * ‖u - v‖)
    (l N : ℕ) (u v : E) :
    ‖(strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt)^[N] u -
        (strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt)^[N] v‖ ≤
      ((1 + (dt / ((2 * l : ℕ) : ℝ)) * KD) ^ (2 * l) * CR) ^ N * ‖u - v‖ := by
  have hD : ∀ x y : E,
      ‖substepForwardEuler L l (dt / 2) x - substepForwardEuler L l (dt / 2) y‖ ≤
        (1 + (dt / ((2 * l : ℕ) : ℝ)) * KD) ^ l * ‖x - y‖ := fun x y ↦ by
    have hdiv : dt / 2 / (l : ℝ) = dt / ((2 * l : ℕ) : ℝ) := by
      rw [div_div, Nat.cast_mul, Nat.cast_ofNat]
    simpa [hdiv] using norm_substepForwardEuler_sub_le hL hKD (div_nonneg hdt zero_le_two) l x y
  refine (norm_strangSplitStep_iterate_sub_le (by positivity) hCR hD hR N u v).trans_eq ?_
  congr 1; rw [← pow_mul, mul_comm l 2]

/-- Substep-count-independent exponential stability bound for iterated Strang splitting with
`l`-substep forward Euler outer propagator and exponentially Lipschitz inner propagator. -/
theorem norm_strangSplitStep_substepForwardEuler_iterate_sub_le_exp {L : E → E}
    {φR : ℝ → E → E} {KD ωR dt : ℝ}
    (hL : ∀ u v : E, ‖L u - L v‖ ≤ KD * ‖u - v‖) (hKD : 0 ≤ KD) (hdt : 0 ≤ dt)
    (hR : ∀ u v : E, ‖φR dt u - φR dt v‖ ≤ Real.exp (dt * ωR) * ‖u - v‖)
    (l N : ℕ) (u v : E) :
    ‖(strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt)^[N] u -
        (strangSplitStep (fun τ ↦ substepForwardEuler L l τ) φR dt)^[N] v‖ ≤
      Real.exp ((N : ℝ) * dt * (KD + ωR)) * ‖u - v‖ :=
  norm_strangSplitStep_iterate_sub_le_exp
    (norm_substepForwardEuler_sub_le_exp hL hKD (div_nonneg hdt zero_le_two) l) hR N u v

end NormedSpaceStability

/-! ### Non-Commutativity, Accuracy, and Sharpness -/

section SeparationAndSharpness

/-- Separation of two-substep and single-step forward Euler: on any nontrivial real vector space
`E`, two-substep forward Euler for the identity drift differs from single-step forward Euler for
every nonzero step size `dt ≠ 0`. -/
theorem substepForwardEuler_two_id_ne_forwardEulerStep_id {E : Type*} [AddCommGroup E]
    [Module ℝ E] [Nontrivial E] {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ u : E, substepForwardEuler (id : E → E) 2 dt u ≠ forwardEulerStep (id : E → E) dt u := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨u, fun hEq ↦ hu ?_⟩
  have hdiff : substepForwardEuler (id : E → E) 2 dt u - forwardEulerStep (id : E → E) dt u =
      (dt ^ 2 / 4) • u := by
    rw [substepForwardEuler_id, forwardEulerStep_apply, id_eq,
      show u + dt • u = (1 + dt) • u by rw [add_smul, one_smul], ← sub_smul]
    congr 1; push_cast; ring
  rw [hEq, sub_self] at hdiff
  exact (smul_eq_zero.mp hdiff.symm).resolve_left (div_ne_zero (pow_ne_zero 2 hdt) (by norm_num))

/-- Non-commutativity and splitting separation: on any nontrivial real vector space
`E` and for every nonzero step size `dt ≠ 0`, there exist exact additive propagator families
`φD φR : ℝ → E → E` (both satisfying half-step additivity) and a state `u : E` such that
`strangSplitStep φD φR dt u` differs both from the reversed Strang step
`strangSplitStep φR φD dt u` and from the combined Lie–Trotter step
`strangCombinedInteriorStep φD φR dt u`. -/
theorem exists_strangSplitStep_noncomm_witness {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ φD φR : ℝ → E → E,
      (∀ x : E, φD (dt / 2) (φD (dt / 2) x) = φD dt x) ∧
      (∀ x : E, φR (dt / 2) (φR (dt / 2) x) = φR dt x) ∧
      ∃ u : E,
        strangSplitStep φD φR dt u ≠ strangSplitStep φR φD dt u ∧
        strangSplitStep φD φR dt u ≠ strangCombinedInteriorStep φD φR dt u := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hexp_ne : Real.exp (dt / 2) - 1 ≠ 0 := fun h0 ↦
    (div_ne_zero hdt two_ne_zero)
      (Real.exp_injective ((sub_eq_zero.mp h0).trans Real.exp_zero.symm))
  refine ⟨fun t x ↦ Real.exp t • x, fun t x ↦ x + t • v₀, ?_, ?_, 0, ?_, ?_⟩
  · intro x; dsimp only; rw [smul_smul, ← Real.exp_add, add_halves]
  · intro x; dsimp only; rw [add_assoc, ← add_smul, add_halves]
  · intro hEq
    have hdiff : strangSplitStep (fun t x ↦ Real.exp t • x) (fun t x ↦ x + t • v₀) dt 0 -
        strangSplitStep (fun t x ↦ x + t • v₀) (fun t x ↦ Real.exp t • x) dt 0 =
        (-(dt / 2 * (Real.exp (dt / 2) - 1) ^ 2)) • v₀ := by
      simp only [strangSplitStep_apply, smul_zero, zero_add, smul_smul]
      rw [← add_smul, ← sub_smul]
      congr 1
      have hexp : Real.exp dt = Real.exp (dt / 2) * Real.exp (dt / 2) := by
        rw [← Real.exp_add, add_halves]
      rw [hexp]; ring
    rw [hEq, sub_self] at hdiff
    have hcoeff : -(dt / 2 * (Real.exp (dt / 2) - 1) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hdt two_ne_zero) (pow_ne_zero 2 hexp_ne))
    exact hv₀ ((smul_eq_zero.mp hdiff.symm).resolve_left hcoeff)
  · intro hEq
    have hdiff : strangSplitStep (fun t x ↦ Real.exp t • x) (fun t x ↦ x + t • v₀) dt 0 -
        strangCombinedInteriorStep (fun t x ↦ Real.exp t • x) (fun t x ↦ x + t • v₀) dt 0 =
        (dt * (Real.exp (dt / 2) - 1)) • v₀ := by
      simp only [strangSplitStep_apply, strangCombinedInteriorStep_apply, smul_zero, zero_add,
        smul_smul]
      rw [← sub_smul]; congr 1; ring
    rw [hEq, sub_self] at hdiff
    exact hv₀ ((smul_eq_zero.mp hdiff.symm).resolve_left (mul_ne_zero hdt hexp_ne))

/-- Local accuracy improvement: on any nontrivial real normed space `E`, two-substep forward Euler
for `id` at `dt = 1` strictly improves upon single-step forward Euler against the exact exponential
flow `exp 1 • u`. -/
theorem substepForwardEuler_two_id_local_error_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ u : E, ‖substepForwardEuler (id : E → E) 2 1 u - Real.exp 1 • u‖ <
      ‖forwardEulerStep (id : E → E) 1 u - Real.exp 1 • u‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨u, ?_⟩
  have hexp_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, one_pow] at hsum
    norm_num [Nat.factorial] at hsum; linarith
  rw [substepForwardEuler_id, forwardEulerStep_apply, id_eq, one_smul,
    show (u + u : E) = (2 : ℝ) • u by rw [two_smul], ← sub_smul, ← sub_smul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |(1 + 1 / (2 : ℕ) : ℝ) ^ 2 - Real.exp 1| = Real.exp 1 - 9 / 4 := by
    rw [abs_of_neg (by norm_num; linarith)]; norm_num
  have h2 : |(2 : ℝ) - Real.exp 1| = Real.exp 1 - 2 := by
    rw [abs_of_neg (by linarith)]; ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr hu)

/-- Sharpness of `norm_substepForwardEuler_sub_le`: on any nontrivial real normed space `E`,
the compound Lipschitz factor `(1 + (dt / k) * K) ^ k` is attained with equality for the scalar
linear drift `x ↦ K • x` whenever `0 ≤ K` and `0 ≤ dt`. -/
theorem substepForwardEuler_lipschitz_sharp_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K dt : ℝ} (hK : 0 ≤ K) (hdt : 0 ≤ dt) (k : ℕ) :
    ∃ u : E, u ≠ 0 ∧
      ‖substepForwardEuler (fun x : E ↦ K • x) k dt u -
          substepForwardEuler (fun x : E ↦ K • x) k dt 0‖ =
        (1 + (dt / k) * K) ^ k * ‖u - 0‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨u, hu, ?_⟩
  rw [substepForwardEuler_smul_id, substepForwardEuler_smul_id, smul_zero, sub_zero, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end SeparationAndSharpness
