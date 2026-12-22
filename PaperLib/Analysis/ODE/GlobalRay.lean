module

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Global Non-Autonomous ODE Solutions on `[0, ∞)` and Operator-Energy Tracking Decay

This module develops two reusable Layer 3 components of non-autonomous ordinary differential
equation theory on real Banach and inner product spaces:

1. **Global Cauchy–Lipschitz–Picard theory on `[0, ∞)`**: we define `ODE.IsGlobalODESolutionIci`
   for continuous curves `x : ℝ → E` satisfying `x 0 = x₀` and
   `HasDerivWithinAt x (f t (x t)) (Set.Ici 0) t` for every `t ≥ 0`, together with its full
   evaluation, restriction, interior `HasDerivAt`, and Picard integral-equation API. For a Banach
   space `E` and a non-autonomous vector field `f : ℝ → E → E` that is continuous in time for every
   state and spatially Lipschitz with a continuous envelope `L : ℝ → ℝ` on `[0, ∞)`, we prove global
   forward uniqueness (`ODE.eqOn_of_isGlobalODESolutionIci`) via Grönwall's inequality and global
   existence and uniqueness (`ODE.exists_isGlobalODESolutionIci`,
   `ODE.existsUnique_isGlobalODESolutionIci`) by contracting an iterate of the Picard operator on
   each compact interval `[0, N]` and gluing across `N : ℕ` (Haraux's global Cauchy–Lipschitz
   proposition).
2. **Non-autonomous operator energy and tracking dissipation decay**: on a real inner product space
   `H`, we define the quadratic operator energy `ODE.operatorEnergy A u = (1 / 2) * ⟪A u, u⟫` for
   `A : H →L[ℝ] H`, establish its coercivity, boundedness, Cauchy–Schwarz, energy-seminorm triangle
   inequality, and differentiation API, and prove scalar exponential decay
   (`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`), variable-rate right-Dini linear differential
   comparison (`ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le`), an exponential
   integral-damping ratio limit (`ODE.tendsto_exp_neg_integral_mul_add_integral_zero`), and the
   non-autonomous Hilbert-space tracking decay theorem
   (`ODE.tendsto_norm_sub_zero_of_operatorEnergy_dissipation_of_param`).
3. **Concrete nontrivial witnesses**: exponential decay and constant non-solution witnesses for
   `ODE.IsGlobalODESolutionIci`, and identity/negated-identity sign witnesses for
   `ODE.operatorEnergy` on `ℝ`.

## Main declarations

- `ODE.IsGlobalODESolutionIci`, `ODE.isGlobalODESolutionIci_def`,
  `ODE.isGlobalODESolutionIci_iff`, `ODE.IsGlobalODESolutionIci.continuousOn`,
  `ODE.IsGlobalODESolutionIci.continuousOn_Icc`, `ODE.IsGlobalODESolutionIci.apply_zero`,
  `ODE.IsGlobalODESolutionIci.hasDerivWithinAt`, `ODE.IsGlobalODESolutionIci.hasDerivWithinAt_Ici`,
  `ODE.IsGlobalODESolutionIci.hasDerivWithinAt_Icc`, `ODE.IsGlobalODESolutionIci.hasDerivAt`,
  `ODE.IsGlobalODESolutionIci.eq_add_intervalIntegral`,
  `ODE.isGlobalODESolutionIci_of_eq_add_intervalIntegral`: global solution predicate on `[0, ∞)`
  and its differential/integral API.
- `ODE.eqOn_of_isGlobalODESolutionIci`, `ODE.exists_isGlobalODESolutionIci`,
  `ODE.existsUnique_isGlobalODESolutionIci`: global Cauchy–Lipschitz–Picard existence and
  uniqueness on `[0, ∞)` for non-autonomous vector fields with a continuous spatial Lipschitz
  envelope.
- `ODE.operatorEnergy`, `ODE.operatorEnergy_def`, `ODE.operatorEnergy_apply`,
  `ODE.operatorEnergy_zero`, `ODE.operatorEnergy_neg`, `ODE.operatorEnergy_smul`,
  `ODE.operatorEnergy_nonneg`, `ODE.mul_norm_sq_le_operatorEnergy`,
  `ODE.operatorEnergy_le_mul_norm_sq`, `ODE.inner_le_two_mul_sqrt_operatorEnergy`,
  `ODE.sqrt_operatorEnergy_add_le`, `ODE.hasDerivWithinAt_operatorEnergy`: quadratic operator
  energy API on real inner product spaces.
- `ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le`,
  `ODE.tendsto_exp_neg_integral_mul_add_integral_zero`,
  `ODE.tendsto_norm_sub_zero_of_operatorEnergy_dissipation_of_param`: variable-rate right-Dini
  comparison, exponential ratio damping, and non-autonomous tracking decay (alongside
  `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul` re-exported from
  `PaperLib.Analysis.ODE.LyapunovComparison`).
- `ODE.isGlobalODESolutionIci_exp_neg`, `ODE.not_isGlobalODESolutionIci_const_one_neg`,
  `ODE.operatorEnergy_id_real`, `ODE.exists_pos_operatorEnergy_id_real`,
  `ODE.exists_neg_operatorEnergy_neg_id_real`: nontrivial positive and negative witnesses.

## References

* Álvaro Castañeda, Ignacio Huerta, Gonzalo Robledo, *An application of a nonuniform global
  stability problem to the study of parametrized polynomial automorphisms*, arXiv:2108.06416
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace ODE

private lemma Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

/-! ## Global ODE Solutions on `[0, ∞)` -/

section GlobalRayDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **global ODE solution on `[0, ∞)`** for the time-dependent vector
field `f : ℝ → E → E` with initial value `x₀ : E` if `x` is continuous on `Set.Ici 0`, satisfies
`x 0 = x₀`, and has derivative `f t (x t)` within `Set.Ici 0` at every `t ∈ Set.Ici 0`. -/
def IsGlobalODESolutionIci (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧ ∀ t ∈ Ici 0, HasDerivWithinAt x (f t (x t)) (Ici 0) t

/-- Defining equality for `ODE.IsGlobalODESolutionIci`. -/
theorem isGlobalODESolutionIci_def (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) :
    IsGlobalODESolutionIci f x₀ x =
      (ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (f t (x t)) (Ici 0) t) :=
  rfl

/-- Characterization of `ODE.IsGlobalODESolutionIci` by its continuity, initial value, and
forward derivative conditions. -/
@[grind =]
theorem isGlobalODESolutionIci_iff {f : ℝ → E → E} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESolutionIci f x₀ x ↔
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (f t (x t)) (Ici 0) t :=
  Iff.rfl

variable {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}

/-- A global ODE solution on `[0, ∞)` is continuous on `Set.Ici 0`. -/
theorem IsGlobalODESolutionIci.continuousOn (hx : IsGlobalODESolutionIci f x₀ x) :
    ContinuousOn x (Ici 0) :=
  hx.1

/-- A global ODE solution on `[0, ∞)` is continuous on every compact interval `[0, T]`. -/
theorem IsGlobalODESolutionIci.continuousOn_Icc (hx : IsGlobalODESolutionIci f x₀ x) (T : ℝ) :
    ContinuousOn x (Icc 0 T) :=
  hx.1.mono Icc_subset_Ici_self

/-- A global ODE solution on `[0, ∞)` satisfies the initial condition `x 0 = x₀`. -/
theorem IsGlobalODESolutionIci.apply_zero (hx : IsGlobalODESolutionIci f x₀ x) : x 0 = x₀ :=
  hx.2.1

/-- A global ODE solution on `[0, ∞)` has derivative `f t (x t)` within `Set.Ici 0` at every
`t ≥ 0`. -/
theorem IsGlobalODESolutionIci.hasDerivWithinAt (hx : IsGlobalODESolutionIci f x₀ x)
    {t : ℝ} (ht : t ∈ Ici 0) : HasDerivWithinAt x (f t (x t)) (Ici 0) t :=
  hx.2.2 t ht

/-- A global ODE solution on `[0, ∞)` has right derivative `f t (x t)` within `Set.Ici t` at every
`t ≥ 0`. -/
theorem IsGlobalODESolutionIci.hasDerivWithinAt_Ici (hx : IsGlobalODESolutionIci f x₀ x)
    {t : ℝ} (ht : t ∈ Ici 0) : HasDerivWithinAt x (f t (x t)) (Ici t) t :=
  (hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)

/-- A global ODE solution on `[0, ∞)` has derivative `f t (x t)` within `[0, T]` at every
`t ∈ [0, T]`. -/
theorem IsGlobalODESolutionIci.hasDerivWithinAt_Icc (hx : IsGlobalODESolutionIci f x₀ x) (T : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt x (f t (x t)) (Icc 0 T) t :=
  (hx.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self

/-- At every strictly positive time `0 < t`, a global ODE solution on `[0, ∞)` has two-sided
derivative `f t (x t)`. -/
theorem IsGlobalODESolutionIci.hasDerivAt (hx : IsGlobalODESolutionIci f x₀ x)
    {t : ℝ} (ht : 0 < t) : HasDerivAt x (f t (x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Integral equation for a global ODE solution on `[0, ∞)`**: on a real Banach space `E`, if
`t ↦ f t (x t)` is continuous on `[0, ∞)`, then `x t = x₀ + ∫ s in (0 : ℝ)..t, f s (x s)` for all
`t ≥ 0`. -/
theorem IsGlobalODESolutionIci.eq_add_intervalIntegral [CompleteSpace E]
    (hx : IsGlobalODESolutionIci f x₀ x) (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici 0))
    {t : ℝ} (ht : t ∈ Ici 0) :
    x t = x₀ + ∫ s in (0 : ℝ)..t, f s (x s) := by
  have hint : IntervalIntegrable (fun s ↦ f s (x s)) volume 0 t :=
    (hfx.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..t, f s (x s) = x t - x 0 :=
    integral_eq_sub_of_hasDeriv_right (by rw [uIcc_of_le ht]; exact hx.continuousOn_Icc t)
      (fun s hs ↦ by
        rw [min_eq_left ht] at hs
        exact (hx.hasDerivAt hs.1).hasDerivWithinAt) hint
  rw [hftc, hx.apply_zero, add_sub_cancel]

/-- **Converse integral characterization on `[0, ∞)`**: on a real Banach space `E`, a continuous
curve `x` on `[0, ∞)` with continuous composition `t ↦ f t (x t)` on `[0, ∞)` satisfying
`x t = x₀ + ∫ s in (0 : ℝ)..t, f s (x s)` for all `t ≥ 0` is a global ODE solution on `[0, ∞)`. -/
theorem isGlobalODESolutionIci_of_eq_add_intervalIntegral [CompleteSpace E]
    (hx : ContinuousOn x (Ici 0)) (hfx : ContinuousOn (fun t ↦ f t (x t)) (Ici 0))
    (hint_eq : ∀ t ∈ Ici 0, x t = x₀ + ∫ s in (0 : ℝ)..t, f s (x s)) :
    IsGlobalODESolutionIci f x₀ x := by
  refine ⟨hx, by simpa using hint_eq 0 le_rfl, fun t ht ↦ ?_⟩
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ x₀ + ∫ s in (0 : ℝ)..τ, f s (x s))
      (f t (x t)) (Icc 0 T) t := by
    apply HasDerivWithinAt.const_add
    refine integral_hasDerivWithinAt_right
      ((hfx.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hfx.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hfx.mono Icc_subset_Ici_self) t ht_mem)
  exact (hprim.congr (fun s hs ↦ hint_eq s hs.1) (hint_eq t ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici (by linarith))

end GlobalRayDefs

/-! ## Global Cauchy–Lipschitz–Picard Existence and Uniqueness on `[0, ∞)` -/

section GlobalCauchyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Global forward uniqueness on `[0, ∞)`**: if `f : ℝ → E → E` is spatially Lipschitz on
`Set.Ici 0` with a continuous Lipschitz envelope `L : ℝ → ℝ`, then any two global ODE solutions on
`[0, ∞)` with the same initial value `x₀` coincide on `Set.Ici 0`. -/
theorem eqOn_of_isGlobalODESolutionIci {f : ℝ → E → E} {L : ℝ → ℝ} {x₀ : E} {x y : ℝ → E}
    (hL : ContinuousOn L (Ici 0))
    (hf_lip : ∀ t ∈ Ici 0, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖)
    (hx : IsGlobalODESolutionIci f x₀ x) (hy : IsGlobalODESolutionIci f x₀ y) :
    EqOn x y (Ici 0) := by
  intro t ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hL.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
  let K : ℝ≥0 := (max C 0).toNNReal
  have hK_le : ∀ s ∈ Ico 0 t, LipschitzOnWith K (f s) univ := fun s hs ↦
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hLs : L s ≤ (K : ℝ) := by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]
        have habs : |L s| ≤ C := by simpa [Real.norm_eq_abs] using hC s (Ico_subset_Icc_self hs)
        exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
      exact (hf_lip s hs.1 u v).trans (mul_le_mul_of_nonneg_right hLs (norm_nonneg _))
  have hdist := dist_le_of_trajectories_ODE_of_mem hK_le (hx.continuousOn_Icc t)
    (fun s hs ↦ hx.hasDerivWithinAt_Ici hs.1) (fun _ _ ↦ trivial)
    (hy.continuousOn_Icc t) (fun s hs ↦ hy.hasDerivWithinAt_Ici hs.1) (fun _ _ ↦ trivial)
    (by rw [hx.apply_zero, hy.apply_zero, dist_self]) t ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

omit [NormedSpace ℝ E] in
private theorem continuousOn_uncurry_Icc_of_lip {f : ℝ → E → E} {T K : ℝ} (hK : 0 ≤ K)
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖f t u - f t v‖ ≤ K * ‖u - v‖) :
    ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  have hlip : ∀ t ∈ Icc 0 T, LipschitzOnWith K.toNNReal (f t) univ := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
      exact hf_lip t ht u v
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry f) K.toNNReal hlip
    (fun u _ ↦ hf_cont u)

private noncomputable def picardRayOp {f : ℝ → E → E} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖f t u - f t v‖ ≤ K * ‖u - v‖)
    (x₀ : E) (y : C(Icc 0 T, E)) : C(Icc 0 T, E) where
  toFun t := x₀ + ∫ s in (0 : ℝ)..t.val, f s (IccExtend hT y s)
  continuous_toFun := by
    have hcomp : ContinuousOn (fun s ↦ f s (IccExtend hT y s)) (Icc 0 T) :=
      continuousOn_comp (continuousOn_uncurry_Icc_of_lip hK hf_cont hf_lip)
        y.continuous.Icc_extend'.continuousOn (fun _ _ ↦ trivial)
    have hI : IntegrableOn (fun s ↦ f s (IccExtend hT y s)) (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact hcomp.integrableOn_Icc
    have hprim := continuousOn_primitive_interval hI
    rw [uIcc_of_le hT] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtypeVal Subtype.prop

private theorem dist_iterate_picardRayOp_le {f : ℝ → E → E} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖f t u - f t v‖ ≤ K * ‖u - v‖)
    (x₀ : E) (n : ℕ) (y z : C(Icc 0 T, E)) (t : Icc 0 T) :
    dist ((picardRayOp hT hK hf_cont hf_lip x₀)^[n] y t)
        ((picardRayOp hT hK hf_cont hf_lip x₀)^[n] z t) ≤
      (K * t.val) ^ n / Nat.factorial n * dist y z := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ n ih =>
    set P := picardRayOp hT hK hf_cont hf_lip x₀
    set Y := P^[n] y
    set Z := P^[n] z
    have hcomp : ∀ W : C(Icc 0 T, E), ContinuousOn (fun s ↦ f s (IccExtend hT W s)) (Icc 0 T) :=
      fun W ↦ continuousOn_comp (continuousOn_uncurry_Icc_of_lip hK hf_cont hf_lip)
        W.continuous.Icc_extend'.continuousOn (fun _ _ ↦ trivial)
    have hint : ∀ W : C(Icc 0 T, E),
        IntervalIntegrable (fun s ↦ f s (IccExtend hT W s)) volume 0 t.val := fun W ↦
      ((hcomp W).mono <| by
        rw [uIcc_of_le t.property.1]
        exact Icc_subset_Icc_right t.property.2).intervalIntegrable
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖(x₀ + ∫ s in (0 : ℝ)..t.val, f s (IccExtend hT Y s)) -
        (x₀ + ∫ s in (0 : ℝ)..t.val, f s (IccExtend hT Z s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    calc ‖∫ s in (0 : ℝ)..t.val, (f s (IccExtend hT Y s) - f s (IccExtend hT Z s))‖
      _ ≤ ∫ s in (0 : ℝ)..t.val, K * ((K * s) ^ n / Nat.factorial n * dist y z) := by
          refine norm_integral_le_of_norm_le t.property.1 (Eventually.of_forall fun s hs ↦ ?_)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.property.2⟩
          rw [IccExtend_of_mem hT _ hs', IccExtend_of_mem hT _ hs']
          refine (hf_lip s hs' _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
          simpa [dist_eq_norm] using ih ⟨s, hs'⟩
      _ = (K * t.val) ^ (n + 1) / Nat.factorial (n + 1) * dist y z := by
          have hrew : ∫ s in (0 : ℝ)..t.val, K * ((K * s) ^ n / Nat.factorial n * dist y z) =
              K ^ (n + 1) * dist y z / Nat.factorial n * ∫ s in (0 : ℝ)..t.val, s ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext s; rw [mul_pow, pow_succ]; ring
          rw [hrew, integral_pow, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast; field_simp

private theorem exists_sol_on_Icc [CompleteSpace E] {f : ℝ → E → E} {T K : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Icc 0 T))
    (hf_lip : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖f t u - f t v‖ ≤ K * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f t (x t)) (Icc 0 T) t := by
  let P := picardRayOp hT hK hf_cont hf_lip x₀
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have hC : ContractingWith ((K * T) ^ n / Nat.factorial n).toNNReal P^[n] := by
    refine ⟨Real.toNNReal_lt_one.2 hn, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), ContinuousMap.dist_le (by positivity)]
    intro t
    refine (dist_iterate_picardRayOp_le hT hK hf_cont hf_lip x₀ n y z t).trans ?_
    have h1 : 0 ≤ K * t.val := mul_nonneg hK t.property.1
    have h2 : K * t.val ≤ K * T := mul_le_mul_of_nonneg_left t.property.2 hK
    gcongr
  let y : C(Icc 0 T, E) := hC.fixedPoint P^[n]
  have hy : IsFixedPt P y := hC.isFixedPt_fixedPoint_iterate
  let x : ℝ → E := IccExtend hT y
  have hx_cont : ContinuousOn x (Icc 0 T) := y.continuous.Icc_extend'.continuousOn
  have hx_pic : ∀ t ∈ Icc 0 T, x t = picard f 0 x₀ x t := fun t ht ↦ by
    rw [show x t = y ⟨t, ht⟩ from IccExtend_of_mem hT y ht]
    conv_lhs => rw [← hy]
    rfl
  have hunc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) :=
    continuousOn_uncurry_Icc_of_lip hK hf_cont hf_lip
  refine ⟨x, hx_cont, by simpa using hx_pic 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
  exact (hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hunc hx_cont (fun _ _ ↦ trivial) x₀ ht).congr
    hx_pic (hx_pic t ht)

/-- **Global Cauchy–Lipschitz–Picard existence theorem on `[0, ∞)`** (Haraux): on a real Banach
space `E`, if `f : ℝ → E → E` is continuous in time on `[0, ∞)` for every state `u : E` and
spatially Lipschitz with a continuous Lipschitz envelope `L : ℝ → ℝ` on `[0, ∞)`, then for every
initial condition `x₀ : E` there exists a global ODE solution `x : ℝ → E` on `[0, ∞)`. -/
theorem exists_isGlobalODESolutionIci [CompleteSpace E] {f : ℝ → E → E} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Ici 0))
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Ici 0))
    (hf_lip : ∀ t ∈ Ici 0, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalODESolutionIci f x₀ x := by
  classical
  have hbound_nat : ∀ N : ℕ, ∃ K ≥ 0, ∀ t ∈ Icc (0 : ℝ) N, ∀ u v : E,
      ‖f t u - f t v‖ ≤ K * ‖u - v‖ := fun N ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hL.mono (Icc_subset_Ici_self : Icc (0 : ℝ) N ⊆ Ici 0))
    refine ⟨max C 0, le_max_right _ _, fun t ht u v ↦ ?_⟩
    have habs : |L t| ≤ C := by simpa [Real.norm_eq_abs] using hC t ht
    have hLt : L t ≤ max C 0 := (le_abs_self (L t)).trans (habs.trans (le_max_left _ _))
    exact (hf_lip t ht.1 u v).trans (mul_le_mul_of_nonneg_right hLt (norm_nonneg _))
  have hex_nat : ∀ N : ℕ, ∃ x : ℝ → E, ContinuousOn x (Icc 0 N) ∧ x 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) N, HasDerivWithinAt x (f t (x t)) (Icc 0 N) t := fun N ↦ by
    obtain ⟨K, hK, hKlip⟩ := hbound_nat N
    exact exists_sol_on_Icc (Nat.cast_nonneg N) hK
      (fun u ↦ (hf_cont u).mono Icc_subset_Ici_self) hKlip x₀
  choose xN hxN_cont hxN_zero hxN_deriv using hex_nat
  have hagree : ∀ {M N : ℕ}, M ≤ N → EqOn (xN M) (xN N) (Icc 0 M) := by
    intro M N hMN t ht
    obtain ⟨K, hK, hKlip⟩ := hbound_nat M
    have hLip : ∀ s ∈ Ico (0 : ℝ) M, LipschitzOnWith K.toNNReal (f s) univ := fun s hs ↦
      LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
        exact hKlip s (Ico_subset_Icc_self hs) u v
    have hderiv_right : ∀ (R : ℕ), M ≤ R → ∀ (s : ℝ), s ∈ Ico (0 : ℝ) M →
        HasDerivWithinAt (xN R) (f s (xN R s)) (Ici s) s := fun R hMR s hs ↦ by
      have hsR : s ∈ Ico (0 : ℝ) R := ⟨hs.1, hs.2.trans_le (Nat.cast_le.mpr hMR)⟩
      exact ((hxN_deriv R s (Ico_subset_Icc_self hsR)).mono
        (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici hsR.2)
    have hdist := dist_le_of_trajectories_ODE_of_mem hLip (hxN_cont M)
      (hderiv_right M le_rfl) (fun _ _ ↦ trivial)
      ((hxN_cont N).mono (Icc_subset_Icc_right (Nat.cast_le.mpr hMN)))
      (hderiv_right N hMN) (fun _ _ ↦ trivial)
      (by rw [hxN_zero M, hxN_zero N, dist_self]) t ht
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  let x : ℝ → E := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hx_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) N → x t = xN N t := fun N t ht ↦ by
    let M : ℕ := ⌈max t 0⌉₊ + 1
    have htM : t ∈ Icc (0 : ℝ) M :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    rcases le_total M N with hMN | hNM
    · exact hagree hMN htM
    · exact (hagree hNM ht).symm
  have hlt_ceil : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  refine ⟨x, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · let N : ℕ := ⌈t⌉₊ + 1
    have htlt : t < (N : ℝ) := hlt_ceil t
    exact ((hxN_cont N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq N hs)
      (hx_eq N ⟨ht, htlt.le⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici htlt)
  · rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, hxN_zero 0]
  · let N : ℕ := ⌈t⌉₊ + 1
    have htlt : t < (N : ℝ) := hlt_ceil t
    have hxt : x t = xN N t := hx_eq N ⟨ht, htlt.le⟩
    rw [hxt]
    exact ((hxN_deriv N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq N hs) hxt).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici htlt)

/-- **Global Cauchy–Lipschitz–Picard existence and uniqueness on `[0, ∞)`**: under the hypotheses
of `ODE.exists_isGlobalODESolutionIci`, there exists a global ODE solution `x` on `[0, ∞)` and
every other global ODE solution with the same initial value coincides with `x` on `Set.Ici 0`. -/
theorem existsUnique_isGlobalODESolutionIci [CompleteSpace E] {f : ℝ → E → E} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Ici 0))
    (hf_cont : ∀ u : E, ContinuousOn (fun t ↦ f t u) (Ici 0))
    (hf_lip : ∀ t ∈ Ici 0, ∀ u v : E, ‖f t u - f t v‖ ≤ L t * ‖u - v‖) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalODESolutionIci f x₀ x ∧
      ∀ y : ℝ → E, IsGlobalODESolutionIci f x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx⟩ := exists_isGlobalODESolutionIci hL hf_cont hf_lip x₀
  exact ⟨x, hx, fun y hy ↦ eqOn_of_isGlobalODESolutionIci hL hf_lip hy hx⟩

end GlobalCauchyLipschitz

/-! ## Operator Energy on Real Inner Product Spaces -/

section OperatorEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **quadratic operator energy** `u ↦ (1 / 2) * ⟪A u, u⟫` associated with a continuous
linear operator `A : H →L[ℝ] H` on a real inner product space `H`. -/
noncomputable def operatorEnergy (A : H →L[ℝ] H) (u : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪A u, u⟫

/-- Defining equality for `ODE.operatorEnergy`. -/
theorem operatorEnergy_def (A : H →L[ℝ] H) (u : H) :
    operatorEnergy A u = (1 / 2 : ℝ) * ⟪A u, u⟫ :=
  rfl

/-- Pointwise evaluation of `ODE.operatorEnergy`. -/
@[simp, grind =]
theorem operatorEnergy_apply (A : H →L[ℝ] H) (u : H) :
    operatorEnergy A u = (1 / 2 : ℝ) * ⟪A u, u⟫ :=
  rfl

/-- `ODE.operatorEnergy` vanishes at the origin. -/
theorem operatorEnergy_zero (A : H →L[ℝ] H) : operatorEnergy A 0 = 0 := by simp

/-- `ODE.operatorEnergy` is even (`operatorEnergy A (-u) = operatorEnergy A u`). -/
theorem operatorEnergy_neg (A : H →L[ℝ] H) (u : H) :
    operatorEnergy A (-u) = operatorEnergy A u := by
  simp [operatorEnergy_apply]

/-- Quadratic scaling `operatorEnergy A (c • u) = c ^ 2 * operatorEnergy A u`. -/
theorem operatorEnergy_smul (A : H →L[ℝ] H) (c : ℝ) (u : H) :
    operatorEnergy A (c • u) = c ^ 2 * operatorEnergy A u := by
  simp only [operatorEnergy_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Nonnegativity of `ODE.operatorEnergy A u` when `A` is positive semidefinite. -/
theorem operatorEnergy_nonneg {A : H →L[ℝ] H} (hA : ∀ u : H, 0 ≤ ⟪A u, u⟫) (u : H) :
    0 ≤ operatorEnergy A u :=
  mul_nonneg (by norm_num) (hA u)

/-- Lower coercivity bound `(lam / 2) * ‖u‖ ^ 2 ≤ operatorEnergy A u` from
`lam * ‖u‖ ^ 2 ≤ ⟪A u, u⟫`. -/
theorem mul_norm_sq_le_operatorEnergy {A : H →L[ℝ] H} {lam : ℝ}
    (hA : ∀ u : H, lam * ‖u‖ ^ 2 ≤ ⟪A u, u⟫) (u : H) :
    (lam / 2) * ‖u‖ ^ 2 ≤ operatorEnergy A u := by
  rw [operatorEnergy_apply]
  linarith [hA u]

/-- Upper quadratic bound `operatorEnergy A u ≤ (L_A / 2) * ‖u‖ ^ 2` from `‖A u‖ ≤ L_A * ‖u‖`. -/
theorem operatorEnergy_le_mul_norm_sq {A : H →L[ℝ] H} {L_A : ℝ}
    (hA : ∀ u : H, ‖A u‖ ≤ L_A * ‖u‖) (u : H) :
    operatorEnergy A u ≤ (L_A / 2) * ‖u‖ ^ 2 := by
  rw [operatorEnergy_apply]
  have h1 : ⟪A u, u⟫ ≤ ‖A u‖ * ‖u‖ := real_inner_le_norm (A u) u
  have h2 : ‖A u‖ * ‖u‖ ≤ (L_A * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (hA u) (norm_nonneg u)
  linarith [show (L_A * ‖u‖) * ‖u‖ = L_A * ‖u‖ ^ 2 by ring]

/-- **Cauchy–Schwarz inequality for a symmetric positive-semidefinite operator**:
`⟪A u, v⟫ ≤ 2 * Real.sqrt (operatorEnergy A u) * Real.sqrt (operatorEnergy A v)`. -/
theorem inner_le_two_mul_sqrt_operatorEnergy {A : H →L[ℝ] H}
    (hAsym : ∀ u v : H, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hApos : ∀ u : H, 0 ≤ ⟪A u, u⟫) (u v : H) :
    ⟪A u, v⟫ ≤ 2 * Real.sqrt (operatorEnergy A u) * Real.sqrt (operatorEnergy A v) := by
  have hquad : ∀ r : ℝ, 0 ≤ ⟪A u, u⟫ + 2 * r * ⟪A u, v⟫ + r ^ 2 * ⟪A v, v⟫ := fun r ↦ by
    have h0 := hApos (u + r • v)
    have hexp : ⟪A (u + r • v), u + r • v⟫ =
        ⟪A u, u⟫ + 2 * r * ⟪A u, v⟫ + r ^ 2 * ⟪A v, v⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [show ⟪A v, u⟫ = ⟪A u, v⟫ by rw [hAsym, real_inner_comm]]; ring
    linarith
  have hsq : ⟪A u, v⟫ ^ 2 ≤ ⟪A u, u⟫ * ⟪A v, v⟫ := by
    by_cases hv : ⟪A v, v⟫ = 0
    · have hzero : ⟪A u, v⟫ = 0 := by
        by_contra hne
        have h1 := hquad (-(⟪A u, u⟫ + 1) / (2 * ⟪A u, v⟫))
        rw [hv, mul_zero, add_zero] at h1
        have hcalc : 2 * (-(⟪A u, u⟫ + 1) / (2 * ⟪A u, v⟫)) * ⟪A u, v⟫ = -(⟪A u, u⟫ + 1) := by
          field_simp [hne]
        linarith
      rw [hzero, hv]; simp
    · have hvpos : 0 < ⟪A v, v⟫ := lt_of_le_of_ne (hApos v) (Ne.symm hv)
      have hmin := hquad (-⟪A u, v⟫ / ⟪A v, v⟫)
      have hcalc : ⟪A u, u⟫ + 2 * (-⟪A u, v⟫ / ⟪A v, v⟫) * ⟪A u, v⟫ +
          (-⟪A u, v⟫ / ⟪A v, v⟫) ^ 2 * ⟪A v, v⟫ =
          (⟪A u, u⟫ * ⟪A v, v⟫ - ⟪A u, v⟫ ^ 2) / ⟪A v, v⟫ := by
        field_simp [hvpos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hprod : ⟪A u, u⟫ * ⟪A v, v⟫ =
      (2 * Real.sqrt (operatorEnergy A u) * Real.sqrt (operatorEnergy A v)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (operatorEnergy_nonneg hApos u),
      Real.sq_sqrt (operatorEnergy_nonneg hApos v), operatorEnergy_apply, operatorEnergy_apply]
    ring
  exact le_of_sq_le_sq (hsq.trans_eq hprod) (by positivity)

/-- **Triangle inequality for the operator-energy seminorm**: for symmetric positive-semidefinite
`A : H →L[ℝ] H`, `√(operatorEnergy A (u + v)) ≤ √(operatorEnergy A u) + √(operatorEnergy A v)`. -/
theorem sqrt_operatorEnergy_add_le {A : H →L[ℝ] H}
    (hAsym : ∀ u v : H, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hApos : ∀ u : H, 0 ≤ ⟪A u, u⟫) (u v : H) :
    Real.sqrt (operatorEnergy A (u + v)) ≤
      Real.sqrt (operatorEnergy A u) + Real.sqrt (operatorEnergy A v) := by
  have hcs := inner_le_two_mul_sqrt_operatorEnergy hAsym hApos u v
  have hexp : operatorEnergy A (u + v) = operatorEnergy A u + ⟪A u, v⟫ + operatorEnergy A v := by
    simp only [operatorEnergy_apply, map_add, inner_add_left, inner_add_right]
    rw [show ⟪A v, u⟫ = ⟪A u, v⟫ by rw [hAsym, real_inner_comm]]; ring
  have hle : operatorEnergy A (u + v) ≤
      (Real.sqrt (operatorEnergy A u) + Real.sqrt (operatorEnergy A v)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (operatorEnergy_nonneg hApos u),
      Real.sq_sqrt (operatorEnergy_nonneg hApos v)]
    linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

/-- **Differentiation of `ODE.operatorEnergy` along a curve**: if `A : H →L[ℝ] H` is symmetric and
`HasDerivWithinAt w w' s t`, then `τ ↦ operatorEnergy A (w τ)` has derivative `⟪A (w t), w'⟫`
within `s` at `t`. -/
theorem hasDerivWithinAt_operatorEnergy {A : H →L[ℝ] H}
    (hAsym : ∀ u v : H, ⟪A u, v⟫ = ⟪u, A v⟫)
    {w : ℝ → H} {w' : H} {s : Set ℝ} {t : ℝ} (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun τ ↦ operatorEnergy A (w τ)) ⟪A (w t), w'⟫ s t := by
  have hAw : HasDerivWithinAt (fun τ ↦ A (w τ)) (A w') s t :=
    A.hasFDerivAt.comp_hasDerivWithinAt t hw
  have hmul := (HasDerivWithinAt.inner ℝ hAw hw).const_mul (1 / 2 : ℝ)
  refine hmul.congr_deriv ?_
  rw [show ⟪A w', w t⟫ = ⟪A (w t), w'⟫ by rw [hAsym, real_inner_comm]]; ring

end OperatorEnergy

/-! ## Scalar Exponential Decay, Variable-Rate Dini Comparison, and Tracking Decay -/

section DissipationDecay

private lemma hasDerivWithinAt_intervalIntegral_Ici {f : ℝ → ℝ} {a b s : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hs : s ∈ Ico a b) :
    HasDerivWithinAt (fun τ ↦ ∫ u in a..τ, f u) (f s) (Ici s) s := by
  have hmem : Icc a b ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
  have hint : IntervalIntegrable f volume a s :=
    (hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
  exact integral_hasDerivWithinAt_right hint
    ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
      (nhdsWithin_le_of_mem hmem))
    ((hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)

/-- **Variable-rate linear right-Dini differential comparison on `[t₀, T]`**: if `φ`, `η`, and `g`
are continuous on `Icc t₀ T` and the right-hand lower Dini derivative of `φ` satisfies
`liminf_{τ → s⁺} slope φ s τ ≤ -η s * φ s + g s` for every `s ∈ Ico t₀ T`, then
`φ t ≤ Real.exp (-(∫ u in t₀..t, η u)) * (φ t₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, η u) * g s)`
for every `t ∈ Icc t₀ T`. -/
theorem le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le
    {φ η g : ℝ → ℝ} {t₀ T : ℝ}
    (hφ : ContinuousOn φ (Icc t₀ T)) (hη : ContinuousOn η (Icc t₀ T))
    (hg : ContinuousOn g (Icc t₀ T))
    (hdini : ∀ s ∈ Ico t₀ T, ∀ r, -η s * φ s + g s < r → ∃ᶠ τ in 𝓝[>] s, slope φ s τ < r) :
    ∀ t ∈ Icc t₀ T,
      φ t ≤ Real.exp (-(∫ u in t₀..t, η u)) *
        (φ t₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, η u) * g s) := by
  intro t ht
  have hle : t₀ ≤ T := ht.1.trans ht.2
  let E : ℝ → ℝ := fun τ ↦ ∫ u in t₀..τ, η u
  have hE_cont : ContinuousOn E (Icc t₀ T) := by
    have hI : IntegrableOn η (uIcc t₀ T) := by rw [uIcc_of_le hle]; exact hη.integrableOn_Icc
    simpa only [E, uIcc_of_le hle] using continuousOn_primitive_interval hI
  have hstep : ∀ ε : ℝ, 0 < ε →
      φ t ≤ Real.exp (-E t) * (φ t₀ + ∫ s in t₀..t, Real.exp (E s) * (g s + ε)) := fun ε hε ↦ by
    let h_int : ℝ → ℝ := fun s ↦ Real.exp (E s) * (g s + ε)
    have hh_cont : ContinuousOn h_int (Icc t₀ T) :=
      (Real.continuous_exp.comp_continuousOn hE_cont).mul (hg.add continuousOn_const)
    let F : ℝ → ℝ := fun τ ↦ ∫ s in t₀..τ, h_int s
    have hF_cont : ContinuousOn F (Icc t₀ T) := by
      have hI : IntegrableOn h_int (uIcc t₀ T) := by
        rw [uIcc_of_le hle]; exact hh_cont.integrableOn_Icc
      simpa only [F, uIcc_of_le hle] using continuousOn_primitive_interval hI
    let B : ℝ → ℝ := fun τ ↦ Real.exp (-E τ) * (φ t₀ + F τ)
    let B' : ℝ → ℝ := fun τ ↦ -η τ * B τ + (g τ + ε)
    have hB_cont : ContinuousOn B (Icc t₀ T) :=
      (Real.continuous_exp.comp_continuousOn hE_cont.neg).mul (continuousOn_const.add hF_cont)
    have hB_deriv : ∀ s ∈ Ico t₀ T, HasDerivWithinAt B (B' s) (Ici s) s := fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun τ ↦ Real.exp (-E τ)) (-η s * Real.exp (-E s)) (Ici s) s := by
        simpa [mul_comm] using (hasDerivWithinAt_intervalIntegral_Ici hη hs).neg.exp
      have h2 : HasDerivWithinAt (fun τ ↦ φ t₀ + F τ) (h_int s) (Ici s) s :=
        (hasDerivWithinAt_intervalIntegral_Ici hh_cont hs).const_add (φ t₀)
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [B', B, h_int]
      have hcancel : Real.exp (-E s) * Real.exp (E s) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (-η s * Real.exp (-E s)) * (φ t₀ + F s) + Real.exp (-E s) * (Real.exp (E s) * (g s + ε))
        _ = -η s * (Real.exp (-E s) * (φ t₀ + F s)) +
            (Real.exp (-E s) * Real.exp (E s)) * (g s + ε) := by ring
        _ = -η s * (Real.exp (-E s) * (φ t₀ + F s)) + (g s + ε) := by rw [hcancel, one_mul]
    exact image_le_of_liminf_slope_right_lt_deriv_boundary' hφ hdini (by simp [B, E, F])
      hB_cont hB_deriv (fun s _ hEq ↦ by dsimp only [B']; rw [hEq]; linarith) ht
  have hint_g : IntervalIntegrable (fun s ↦ Real.exp (E s) * g s) volume t₀ t :=
    (((Real.continuous_exp.comp_continuousOn hE_cont).mul hg).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hint_e : IntervalIntegrable (fun s ↦ Real.exp (E s)) volume t₀ t :=
    ((Real.continuous_exp.comp_continuousOn hE_cont).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  let A_rhs : ℝ := Real.exp (-E t) * (φ t₀ + ∫ s in t₀..t, Real.exp (E s) * g s)
  let C_rhs : ℝ := Real.exp (-E t) * ∫ s in t₀..t, Real.exp (E s)
  have hC_nonneg : 0 ≤ C_rhs :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg ht.1 fun s _ ↦ (Real.exp_pos _).le)
  have hbound_eps : ∀ ε > 0, φ t ≤ A_rhs + ε * C_rhs := fun ε hε ↦ by
    have hsplit : ∫ s in t₀..t, Real.exp (E s) * (g s + ε) =
        (∫ s in t₀..t, Real.exp (E s) * g s) + ε * ∫ s in t₀..t, Real.exp (E s) := by
      have hfn : (fun s ↦ Real.exp (E s) * (g s + ε)) =
          (fun s ↦ Real.exp (E s) * g s + ε * Real.exp (E s)) := by ext s; ring
      rw [hfn, integral_add hint_g (hint_e.const_mul ε), intervalIntegral.integral_const_mul]
    have h := hstep ε hε
    rw [hsplit] at h
    exact h.trans_eq (by dsimp only [A_rhs, C_rhs]; ring)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases hC_nonneg.eq_or_lt with hC0 | hCpos
  · have h1 := hbound_eps 1 zero_lt_one; rw [← hC0, mul_zero, add_zero] at h1; linarith
  · have h1 := hbound_eps (δ / C_rhs) (div_pos hδ hCpos)
    rwa [div_mul_cancel₀ δ hCpos.ne'] at h1

/-- **Exponential integral-damping ratio limit**: if `η` and `g` are continuous on `Set.Ici t₀`
with `0 < η t`, `0 ≤ g t`, `∫_{t₀}^t η → +∞`, and `g t / η t → 0` as `t → +∞`, then for every
`c : ℝ`,
`Real.exp (-(∫ s in t₀..t, η s)) * (c + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, η u) * g s) → 0`
as `t → +∞`. -/
theorem tendsto_exp_neg_integral_mul_add_integral_zero {η g : ℝ → ℝ} {t₀ : ℝ}
    (hη_cont : ContinuousOn η (Ici t₀)) (hg_cont : ContinuousOn g (Ici t₀))
    (hη_pos : ∀ t ∈ Ici t₀, 0 < η t) (hg_nonneg : ∀ t ∈ Ici t₀, 0 ≤ g t)
    (hη_int : Tendsto (fun t ↦ ∫ s in t₀..t, η s) atTop atTop)
    (hratio : Tendsto (fun t ↦ g t / η t) atTop (𝓝 0)) (c : ℝ) :
    Tendsto
      (fun t ↦ Real.exp (-(∫ s in t₀..t, η s)) *
        (c + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, η u) * g s))
      atTop (𝓝 0) := by
  let E : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, η u
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hratio.eventually (Iio_mem_nhds (half_pos hε)))
  let T : ℝ := max t₀ T₀
  have hT_ge : t₀ ≤ T := le_max_left _ _
  have hE_cont_Ici : ContinuousOn E (Ici t₀) := fun τ hτ ↦ by
    have hle : t₀ ≤ τ + 1 := by linarith [show t₀ ≤ τ from hτ]
    have hI : IntegrableOn η (uIcc t₀ (τ + 1)) := by
      rw [uIcc_of_le hle]; exact (hη_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    have hc : ContinuousOn E (Icc t₀ (τ + 1)) := by
      simpa only [E, uIcc_of_le hle] using continuousOn_primitive_interval hI
    exact (hc τ ⟨hτ, by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici (show τ < τ + 1 by linarith))
  let K : ℝ := |c| + ∫ s in t₀..T, Real.exp (E s) * g s
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-E t) * K) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.exp (-E t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hη_int)
    simpa only [zero_mul] using h1.mul_const K
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hexp_zero.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have hTt : T ≤ t := (le_max_left T T₁).trans ht
  have ht₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have ht₀ : t₀ ≤ t := hT_ge.trans hTt
  have hcont_eg : ContinuousOn (fun s ↦ Real.exp (E s) * g s) (Ici t₀) :=
    (Real.continuous_exp.comp_continuousOn hE_cont_Ici).mul hg_cont
  have hcont_eη : ContinuousOn (fun s ↦ Real.exp (E s) * η s) (Ici t₀) :=
    (Real.continuous_exp.comp_continuousOn hE_cont_Ici).mul hη_cont
  have huIcc_sub : uIcc T t ⊆ Ici t₀ := by
    rw [uIcc_of_le hTt]; exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_ge)
  have hint_t₀T : IntervalIntegrable (fun s ↦ Real.exp (E s) * g s) volume t₀ T :=
    (hcont_eg.mono (by rw [uIcc_of_le hT_ge]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_Tt : IntervalIntegrable (fun s ↦ Real.exp (E s) * g s) volume T t :=
    (hcont_eg.mono huIcc_sub).intervalIntegrable
  have hint_eη : IntervalIntegrable (fun s ↦ Real.exp (E s) * η s) volume T t :=
    (hcont_eη.mono huIcc_sub).intervalIntegrable
  have hftc_exp : ∫ s in T..t, Real.exp (E s) * η s = Real.exp (E t) - Real.exp (E T) := by
    refine integral_eq_sub_of_hasDeriv_right
      ((Real.continuous_exp.comp_continuousOn hE_cont_Ici).mono huIcc_sub) (fun s hs ↦ ?_) hint_eη
    rw [min_eq_left hTt] at hs
    have hs_gt : t₀ < s := hT_ge.trans_lt hs.1
    have hE_d : HasDerivAt E (η s) s :=
      integral_hasDerivAt_right
        ((hη_cont.mono (by rw [uIcc_of_le hs_gt.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hη_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_gt)
        (hη_cont.continuousAt (Ici_mem_nhds hs_gt))
    exact hE_d.exp.hasDerivWithinAt
  have htail : ∫ s in T..t, Real.exp (E s) * g s ≤ (ε / 2) * Real.exp (E t) := by
    have hpt : ∀ s ∈ Icc T t,
        Real.exp (E s) * g s ≤ (ε / 2) * (Real.exp (E s) * η s) := fun s hs ↦ by
      have hgs : g s ≤ (ε / 2) * η s :=
        ((div_lt_iff₀ (hη_pos s (hT_ge.trans hs.1))).mp
          (hT₀ s ((le_max_right t₀ T₀).trans hs.1))).le
      calc Real.exp (E s) * g s
        _ ≤ Real.exp (E s) * ((ε / 2) * η s) :=
            mul_le_mul_of_nonneg_left hgs (Real.exp_pos _).le
        _ = (ε / 2) * (Real.exp (E s) * η s) := by ring
    calc ∫ s in T..t, Real.exp (E s) * g s
      _ ≤ ∫ s in T..t, (ε / 2) * (Real.exp (E s) * η s) :=
          integral_mono_on hTt hint_Tt (hint_eη.const_mul (ε / 2)) hpt
      _ = (ε / 2) * (Real.exp (E t) - Real.exp (E T)) := by
          rw [intervalIntegral.integral_const_mul, hftc_exp]
      _ ≤ (ε / 2) * Real.exp (E t) := by nlinarith [Real.exp_pos (E T), half_pos hε]
  have hsplit : ∫ s in t₀..t, Real.exp (E s) * g s =
      (∫ s in t₀..T, Real.exp (E s) * g s) + ∫ s in T..t, Real.exp (E s) * g s :=
    (integral_add_adjacent_intervals hint_t₀T hint_Tt).symm
  have hint_nn : 0 ≤ ∫ s in t₀..t, Real.exp (E s) * g s :=
    integral_nonneg ht₀ fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hg_nonneg s hs.1)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos (-E t))]
  have habs_add : |c + ∫ s in t₀..t, Real.exp (E s) * g s| ≤
      K + (ε / 2) * Real.exp (E t) := by
    calc |c + ∫ s in t₀..t, Real.exp (E s) * g s|
      _ ≤ |c| + |∫ s in t₀..t, Real.exp (E s) * g s| := abs_add_le _ _
      _ = K + ∫ s in T..t, Real.exp (E s) * g s := by
          rw [abs_of_nonneg hint_nn, hsplit]; dsimp only [K]; ring
      _ ≤ K + (ε / 2) * Real.exp (E t) := by linarith
  have hcancel : Real.exp (-E t) * ((ε / 2) * Real.exp (E t)) = ε / 2 := by
    calc Real.exp (-E t) * ((ε / 2) * Real.exp (E t))
      _ = (ε / 2) * (Real.exp (-E t) * Real.exp (E t)) := by ring
      _ = ε / 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc Real.exp (-E t) * |c + ∫ s in t₀..t, Real.exp (E s) * g s|
    _ ≤ Real.exp (-E t) * (K + (ε / 2) * Real.exp (E t)) :=
        mul_le_mul_of_nonneg_left habs_add (Real.exp_pos _).le
    _ = Real.exp (-E t) * K + ε / 2 := by rw [mul_add, hcancel]
    _ < ε := by linarith [hT₁ t ht₁]

private theorem liminf_slope_sqrt_operatorEnergy_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {lam L_A t₀ M : ℝ} {x z v : ℝ → H} {η α α' : ℝ → ℝ}
    (hAsym : ∀ u w : H, ⟪A u, w⟫ = ⟪u, A w⟫) (hlam : 0 < lam) (hL_A : 0 ≤ L_A)
    (hA_coerc : ∀ u : H, lam * ‖u‖ ^ 2 ≤ ⟪A u, u⟫)
    (hA_bound : ∀ u : H, ‖A u‖ ≤ L_A * ‖u‖)
    (hα_cont : ContinuousOn α (Ici t₀)) (hα_pos : ∀ t ∈ Ici t₀, 0 < α t)
    (hx_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t) t)
    (hα_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt α (α' t) (Ici t) t)
    (hz_sens : ∀ s ∈ Ici t₀, ∀ᶠ τ in 𝓝[>] s, ‖z τ - z s‖ ≤ M * |α τ - α s| / α τ)
    (hdiss : ∀ s ∈ Ici t₀, ⟪A (x s - z s), v s⟫ ≤ -2 * η s * operatorEnergy A (x s - z s))
    (heq_zero : ∀ s ∈ Ici t₀, x s = z s → v s = 0)
    {s : ℝ} (hs : s ∈ Ici t₀) {r : ℝ}
    (hr : -η s * Real.sqrt (operatorEnergy A (x s - z s)) +
        Real.sqrt (L_A / 2) * M * (|α' s| / α s) < r) :
    ∃ᶠ τ in 𝓝[>] s, slope (fun t ↦ Real.sqrt (operatorEnergy A (x t - z t))) s τ < r := by
  have hApos : ∀ u : H, 0 ≤ ⟪A u, u⟫ := fun u ↦
    (mul_nonneg hlam.le (sq_nonneg _)).trans (hA_coerc u)
  have hsqrt_bound : ∀ u : H, Real.sqrt (operatorEnergy A u) ≤ Real.sqrt (L_A / 2) * ‖u‖ := fun u ↦
    (Real.sqrt_le_sqrt (operatorEnergy_le_mul_norm_sq hA_bound u)).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (operatorEnergy A (x t - z t))
  let ψ : ℝ → ℝ := fun τ ↦ Real.sqrt (operatorEnergy A (x τ - z s))
  let g_s : ℝ := Real.sqrt (L_A / 2) * M * (|α' s| / α s)
  let U₂ : ℝ → ℝ := fun τ ↦ Real.sqrt (L_A / 2) * M * (|slope α s τ| / α τ)
  have hU₂_tend : Tendsto U₂ (𝓝[>] s) (𝓝 g_s) := by
    have hα_sl : Tendsto (slope α s) (𝓝[>] s) (𝓝 (α' s)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp (hα_deriv s hs).Ioi_of_Ici
    have hα_lim : Tendsto α (𝓝[>] s) (𝓝 (α s)) :=
      (hα_cont s hs).tendsto.mono_left (nhdsWithin_mono s fun τ hτ ↦ hs.trans (le_of_lt hτ))
    exact (hα_sl.abs.div hα_lim (hα_pos s hs).ne').const_mul (Real.sqrt (L_A / 2) * M)
  have hU₂_ev : ∀ᶠ τ in 𝓝[>] s,
      Real.sqrt (operatorEnergy A (z τ - z s)) / (τ - s) ≤ U₂ τ := by
    filter_upwards [hz_sens s hs, self_mem_nhdsWithin] with τ hsens hτ_gt
    have hτs : 0 < τ - s := sub_pos.mpr hτ_gt
    have h1 : Real.sqrt (operatorEnergy A (z τ - z s)) / (τ - s) ≤
        Real.sqrt (L_A / 2) * (M * |α τ - α s| / α τ) / (τ - s) := by
      gcongr
      exact (hsqrt_bound _).trans (mul_le_mul_of_nonneg_left hsens (Real.sqrt_nonneg _))
    refine h1.trans_eq ?_
    have habs_sl : |slope α s τ| = |α τ - α s| / (τ - s) := by
      rw [slope_def_field, abs_div, abs_of_pos hτs]
    dsimp only [U₂]; rw [habs_sl]; ring
  have hU₁_ex : ∃ (U₁ : ℝ → ℝ) (L₁ : ℝ), L₁ ≤ -η s * φ s ∧
      Tendsto U₁ (𝓝[>] s) (𝓝 L₁) ∧ ∀ᶠ τ in 𝓝[>] s, slope ψ s τ ≤ U₁ τ := by
    by_cases hxz : x s = z s
    · refine ⟨fun τ ↦ Real.sqrt (L_A / 2) * ‖slope x s τ‖, 0, ?_, ?_, ?_⟩
      · simp [φ, hxz]
      · have hsl : Tendsto (slope x s) (𝓝[>] s) (𝓝 0) := by
          simpa [heq_zero s hs hxz] using
            (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp (hx_deriv s hs).Ioi_of_Ici
        simpa only [norm_zero, mul_zero] using hsl.norm.const_mul (Real.sqrt (L_A / 2))
      · filter_upwards [self_mem_nhdsWithin] with τ hτ_gt
        have hτs : 0 < τ - s := sub_pos.mpr hτ_gt
        rw [slope_def_field, show ψ s = 0 by simp [ψ, hxz], sub_zero]
        calc ψ τ / (τ - s)
          _ ≤ (Real.sqrt (L_A / 2) * ‖x τ - z s‖) / (τ - s) :=
              div_le_div_of_nonneg_right (hsqrt_bound _) hτs.le
          _ = Real.sqrt (L_A / 2) * ‖slope x s τ‖ := by
              rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτs),
                hxz, inv_mul_eq_div, mul_div_assoc]
    · have hEpos : 0 < operatorEnergy A (x s - z s) :=
        (by have := norm_pos_iff.mpr (sub_ne_zero.mpr hxz); positivity :
          0 < (lam / 2) * ‖x s - z s‖ ^ 2).trans_le
          (mul_norm_sq_le_operatorEnergy hA_coerc (x s - z s))
      have hφpos : 0 < φ s := Real.sqrt_pos.mpr hEpos
      have hE_d : HasDerivWithinAt (fun τ ↦ operatorEnergy A (x τ - z s))
          ⟪A (x s - z s), v s⟫ (Ici s) s :=
        hasDerivWithinAt_operatorEnergy hAsym ((hx_deriv s hs).sub_const (z s))
      have hψ_d : HasDerivWithinAt ψ (⟪A (x s - z s), v s⟫ / (2 * φ s)) (Ici s) s :=
        ((Real.hasDerivAt_sqrt hEpos.ne').comp_hasDerivWithinAt s hE_d).congr_deriv
          (by dsimp only [φ]; ring)
      have hL₁_le : ⟪A (x s - z s), v s⟫ / (2 * φ s) ≤ -η s * φ s := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : φ s ^ 2 = operatorEnergy A (x s - z s) :=
          Real.sq_sqrt (operatorEnergy_nonneg hApos _)
        calc ⟪A (x s - z s), v s⟫
          _ ≤ -2 * η s * operatorEnergy A (x s - z s) := hdiss s hs
          _ = -2 * η s * φ s ^ 2 := by rw [hsq]
          _ = -η s * φ s * (2 * φ s) := by ring
      exact ⟨slope ψ s, ⟪A (x s - z s), v s⟫ / (2 * φ s), hL₁_le,
        (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp hψ_d.Ioi_of_Ici,
        Eventually.of_forall fun _ ↦ le_rfl⟩
  obtain ⟨U₁, L₁, hL₁, hU₁_tend, hU₁_ev⟩ := hU₁_ex
  have hev_lt : ∀ᶠ τ in 𝓝[>] s, slope φ s τ < r := by
    filter_upwards [hU₁_ev, hU₂_ev,
      (hU₁_tend.add hU₂_tend).eventually (Iio_mem_nhds (show L₁ + g_s < r by linarith)),
      self_mem_nhdsWithin]
      with τ h1 h2 h3 hτ_gt
    have htri : φ τ ≤ ψ τ + Real.sqrt (operatorEnergy A (z τ - z s)) := by
      have hsplit : x τ - z τ = (x τ - z s) + -(z τ - z s) := by abel
      calc φ τ
        _ = Real.sqrt (operatorEnergy A ((x τ - z s) + -(z τ - z s))) := by
            dsimp only [φ]; rw [hsplit]
        _ ≤ ψ τ + Real.sqrt (operatorEnergy A (-(z τ - z s))) :=
            sqrt_operatorEnergy_add_le hAsym hApos _ _
        _ = ψ τ + Real.sqrt (operatorEnergy A (z τ - z s)) := by rw [operatorEnergy_neg]
    have hsl_le :
        slope φ s τ ≤ slope ψ s τ + Real.sqrt (operatorEnergy A (z τ - z s)) / (τ - s) := by
      rw [slope_def_field, slope_def_field, ← add_div]
      exact div_le_div_of_nonneg_right (by dsimp only [φ, ψ] at htri ⊢; linarith)
        (sub_pos.mpr hτ_gt).le
    exact hsl_le.trans_lt ((add_le_add h1 h2).trans_lt h3)
  exact hev_lt.frequently

/-- **Non-autonomous Hilbert-space operator-energy tracking decay**: let `A : H →L[ℝ] H` be a
symmetric, uniformly coercive (`lam * ‖u‖ ^ 2 ≤ ⟪A u, u⟫`, `0 < lam`), bounded
(`‖A u‖ ≤ L_A * ‖u‖`) operator on a real inner product space `H`. Suppose a curve `x` with right
derivative `v` tracks a moving reference curve `z` governed by a positive parameter `α` with
right-sensitivity `‖z τ - z s‖ ≤ M * |α τ - α s| / α τ`, operator-energy dissipation
`⟪A (x s - z s), v s⟫ ≤ -2 * η s * operatorEnergy A (x s - z s)`, and equilibrium at coincidence
(`x s = z s → v s = 0`). If `∫_{t₀}^t η → +∞` and the normalized tracking-drift ratio
`(√(L_A / 2) * M * (|α' t| / α t)) / η t → 0` as `t → +∞`, then `‖x t - z t‖ → 0` as `t → +∞`. -/
theorem tendsto_norm_sub_zero_of_operatorEnergy_dissipation_of_param
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {lam L_A t₀ M : ℝ}
    {x z v : ℝ → H} {η α α' : ℝ → ℝ}
    (hAsym : ∀ u w : H, ⟪A u, w⟫ = ⟪u, A w⟫)
    (hlam : 0 < lam)
    (hA_coerc : ∀ u : H, lam * ‖u‖ ^ 2 ≤ ⟪A u, u⟫)
    (hA_bound : ∀ u : H, ‖A u‖ ≤ L_A * ‖u‖)
    (hM : 0 ≤ M)
    (hx_cont : ContinuousOn x (Ici t₀))
    (hz_cont : ContinuousOn z (Ici t₀))
    (hη_cont : ContinuousOn η (Ici t₀))
    (hα_cont : ContinuousOn α (Ici t₀))
    (hα'_cont : ContinuousOn α' (Ici t₀))
    (hα_pos : ∀ t ∈ Ici t₀, 0 < α t)
    (hη_pos : ∀ t ∈ Ici t₀, 0 < η t)
    (hx_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t) t)
    (hα_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt α (α' t) (Ici t) t)
    (hz_sens : ∀ s ∈ Ici t₀, ∀ᶠ τ in 𝓝[>] s, ‖z τ - z s‖ ≤ M * |α τ - α s| / α τ)
    (hdiss : ∀ s ∈ Ici t₀, ⟪A (x s - z s), v s⟫ ≤ -2 * η s * operatorEnergy A (x s - z s))
    (heq_zero : ∀ s ∈ Ici t₀, x s = z s → v s = 0)
    (hη_int : Tendsto (fun t ↦ ∫ s in t₀..t, η s) atTop atTop)
    (hratio : Tendsto (fun t ↦ (Real.sqrt (L_A / 2) * M * (|α' t| / α t)) / η t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖x t - z t‖) atTop (𝓝 0) := by
  by_cases hL_A : 0 ≤ L_A
  · let φ : ℝ → ℝ := fun t ↦ Real.sqrt (operatorEnergy A (x t - z t))
    let g : ℝ → ℝ := fun t ↦ Real.sqrt (L_A / 2) * M * (|α' t| / α t)
    have hφ_cont : ContinuousOn φ (Ici t₀) := by
      have hw : ContinuousOn (fun t ↦ x t - z t) (Ici t₀) := hx_cont.sub hz_cont
      exact Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.mul ((A.continuous.comp_continuousOn hw).inner hw))
    have hg_cont : ContinuousOn g (Ici t₀) :=
      continuousOn_const.mul ((continuous_abs.comp_continuousOn hα'_cont).div hα_cont
        fun t ht ↦ (hα_pos t ht).ne')
    have hg_nonneg : ∀ t ∈ Ici t₀, 0 ≤ g t := fun t ht ↦
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM)
        (div_nonneg (abs_nonneg _) (hα_pos t ht).le)
    have hφ_le : ∀ t ∈ Ici t₀,
        φ t ≤ Real.exp (-(∫ s in t₀..t, η s)) *
          (φ t₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, η u) * g s) := fun t ht ↦
      le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le
        (hφ_cont.mono Icc_subset_Ici_self) (hη_cont.mono Icc_subset_Ici_self)
        (hg_cont.mono Icc_subset_Ici_self)
        (fun s hs r hr ↦ liminf_slope_sqrt_operatorEnergy_le hAsym hlam hL_A hA_coerc hA_bound
          hα_cont hα_pos hx_deriv hα_deriv hz_sens hdiss heq_zero hs.1 hr)
        t ⟨ht, le_rfl⟩
    have hbound_zero : Tendsto
        (fun t ↦ Real.sqrt (2 / lam) *
          (Real.exp (-(∫ s in t₀..t, η s)) *
            (φ t₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, η u) * g s)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_exp_neg_integral_mul_add_integral_zero hη_cont hg_cont hη_pos hg_nonneg
          hη_int hratio (φ t₀)).const_mul (Real.sqrt (2 / lam))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hnorm_le_φ : ‖x t - z t‖ ≤ Real.sqrt (2 / lam) * φ t := by
      have h2 : ‖x t - z t‖ ^ 2 ≤ (2 / lam) * operatorEnergy A (x t - z t) := by
        calc ‖x t - z t‖ ^ 2
          _ = (2 / lam) * ((lam / 2) * ‖x t - z t‖ ^ 2) := by field_simp [hlam.ne']
          _ ≤ (2 / lam) * operatorEnergy A (x t - z t) :=
              mul_le_mul_of_nonneg_left (mul_norm_sq_le_operatorEnergy hA_coerc _) (by positivity)
      calc ‖x t - z t‖
        _ = Real.sqrt (‖x t - z t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((2 / lam) * operatorEnergy A (x t - z t)) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (2 / lam) * φ t := Real.sqrt_mul (by positivity) _
    exact hnorm_le_φ.trans (mul_le_mul_of_nonneg_left (hφ_le t ht) (Real.sqrt_nonneg _))
  · have hnorm_zero : ∀ t, ‖x t - z t‖ = 0 := fun t ↦ by
      have h1 := hA_coerc (x t - z t)
      have h2 : ⟪A (x t - z t), x t - z t⟫ ≤ L_A * ‖x t - z t‖ ^ 2 := by
        have ha := real_inner_le_norm (A (x t - z t)) (x t - z t)
        have hb := mul_le_mul_of_nonneg_right (hA_bound (x t - z t)) (norm_nonneg (x t - z t))
        linarith [show (L_A * ‖x t - z t‖) * ‖x t - z t‖ = L_A * ‖x t - z t‖ ^ 2 by ring]
      exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    simp [hnorm_zero]

end DissipationDecay

/-! ## Concrete Nontrivial Witnesses -/

section Witnesses

/-- Active positive witness for `ODE.IsGlobalODESolutionIci` on `ℝ`: `t ↦ Real.exp (-t)` solves
`x' = -x` on `[0, ∞)` with `x 0 = 1`. -/
theorem isGlobalODESolutionIci_exp_neg :
    IsGlobalODESolutionIci (fun _ (x : ℝ) ↦ -x) (1 : ℝ) (fun t ↦ Real.exp (-t)) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, by simp, fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  exact hd.hasDerivWithinAt

/-- Active negative witness for `ODE.IsGlobalODESolutionIci` on `ℝ`: the constant curve `1` does
not solve `x' = -x` on `[0, ∞)` with initial value `1`. -/
theorem not_isGlobalODESolutionIci_const_one_neg :
    ¬ IsGlobalODESolutionIci (fun _ (x : ℝ) ↦ -x) (1 : ℝ) (fun _ ↦ (1 : ℝ)) := by
  intro h
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (-1) 1 := h.hasDerivAt zero_lt_one
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 1 := hasDerivAt_const 1 1
  linarith [hd1.unique hd0]

/-- Evaluation of `ODE.operatorEnergy` for the identity operator on `ℝ`. -/
theorem operatorEnergy_id_real (u : ℝ) :
    operatorEnergy (ContinuousLinearMap.id ℝ ℝ) u = u ^ 2 / 2 := by
  simp only [operatorEnergy_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Active positive witness for `ODE.operatorEnergy` on `ℝ` with `A = id`. -/
theorem exists_pos_operatorEnergy_id_real :
    ∃ u : ℝ, 0 < operatorEnergy (ContinuousLinearMap.id ℝ ℝ) u :=
  ⟨1, by rw [operatorEnergy_id_real]; norm_num⟩

/-- Active negative-sign witness for `ODE.operatorEnergy` on `ℝ` with `A = -id`. -/
theorem exists_neg_operatorEnergy_neg_id_real :
    ∃ u : ℝ, operatorEnergy (-ContinuousLinearMap.id ℝ ℝ) u < 0 :=
  ⟨1, by simp [operatorEnergy_apply]⟩

end Witnesses

end ODE
