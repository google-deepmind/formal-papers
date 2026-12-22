module

public import PaperLib.Analysis.Semigroups.Duhamel
public import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Semigroups.Group.InverseSemigroups

/-!
# Dyson–Phillips Perturbation Series, Cone Invariance, and Group Perturbations

For a strongly continuous semigroup `S₀` on a real Banach space `X` with generator `A` and a
bounded perturbation `H : X →L[ℝ] X`, this module constructs the Dyson–Phillips iterated
strong-integral operators `S₀.dysonPhillipsTerm H n t : X →L[ℝ] X` via `X`-valued Bochner
integrals (avoiding operator-space integration for merely strongly continuous semigroups), proves
their continuity on `[0, ∞)`, factorial operator-norm bounds, and Chapman–Kolmogorov convolution
law, establishes operator-norm convergence `∑' n, S₀.dysonPhillipsTerm H n t = S.realOperator t`
and compact-time uniform orbit convergence whenever `S` has generator `H + A` together with the
exact integral remainder recursion, two-growth-bound and Hille–Phillips truncation remainder
estimates (and sharpness of the `‖x‖` factor), proves closed-form formulas for commuting
perturbations and scalar shifts, proves Hahn–Banach preservation of closed convex cones and closed
submodules under Bochner integrals and Dyson–Phillips series, constructs bounded perturbations of
`C₀`-groups `U.perturb H` with two-sided growth bounds, and records spectral-shift resolvent
identities. All theorems are proved under standard Lean axioms.

## Main declarations

* `StronglyContinuousSemigroup.dysonPhillipsTerm`, `continuousOn_dysonPhillipsTerm_apply`,
  `StronglyContinuousSemigroup.norm_dysonPhillipsTerm_le`,
  `ContractionSemigroup.norm_dysonPhillipsTerm_le`,
  `StronglyContinuousSemigroup.dysonPhillipsTerm_add`: recursive strong Bochner-integral
  Dyson–Phillips terms, continuity on `[0, ∞)`, factorial operator-norm bounds, and
  Chapman–Kolmogorov convolution identity.
* `StronglyContinuousSemigroup.summable_norm_dysonPhillipsTerm`,
  `StronglyContinuousSemigroup.summable_dysonPhillipsTerm`,
  `StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm_of_generator_eq_vadd`,
  `StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm`,
  `StronglyContinuousSemigroup.realOperator_eq_tsum_dysonPhillipsTerm`,
  `StronglyContinuousSemigroup.realOperator_sub_sum_dysonPhillipsTerm_apply_eq`,
  `StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le`,
  `StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_growthBounds`,
  `StronglyContinuousSemigroup.hasGrowthBound_of_generator_eq_vadd`,
  `StronglyContinuousSemigroup.tendstoUniformlyOn_sum_dysonPhillipsTerm_apply`,
  `StronglyContinuousSemigroup.exists_stronglyContinuousSemigroup_hasSum_dysonPhillipsTerm`,
  `ContractionSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le`,
  `ContractionSemigroup.norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le`: operator-norm and
  compact-time uniform series convergence, exact remainder recursion, quantitative remainder
  bounds, and bounded-perturbation generation with series expansion.
* `StronglyContinuousSemigroup.dysonPhillipsTerm_eq_of_commutesWith`,
  `StronglyContinuousSemigroup.dysonPhillipsTerm_smul_id`: closed-form commuting perturbation and
  scalar-shift Dyson–Phillips operators.
* `MeasureTheory.mem_closed_convexCone_of_integrable`,
  `StronglyContinuousSemigroup.dysonPhillipsTerm_mapsTo_closed_convexCone`,
  `StronglyContinuousSemigroup.mapsTo_closed_convexCone_of_generator_eq_vadd`,
  `StronglyContinuousSemigroup.dysonPhillipsTerm_mapsTo_closed_submodule`,
  `StronglyContinuousSemigroup.mapsTo_closed_submodule_of_generator_eq_vadd`: closed convex cone
  and closed subspace invariance under Bochner integrals and Dyson–Phillips sums.
* `StronglyContinuousGroup.exists_generator_eq_vadd`, `StronglyContinuousGroup.perturb`,
  `StronglyContinuousGroup.HasGrowthBound.perturb`,
  `StronglyContinuousGroup.perturb_hasGrowthBound_of_norm_le_one`,
  `StronglyContinuousGroup.norm_perturb_le_exp_of_norm_le_one`: bounded perturbation theorem and
  two-sided growth bounds for `C₀`-groups.
* `StronglyContinuousSemigroup.generator_expShift_resolvent_eq`,
  `StronglyContinuousSemigroup.resolvent_expShift_eq`,
  `StronglyContinuousSemigroup.resolventFun_expShift_eq`: exponential-shift resolvent identities.
* `OperatorSemigroup.dysonPhillipsTerm_id_eq`,
  `OperatorSemigroup.dysonPhillipsTerm_id_smul_id_eq`,
  `OperatorSemigroup.not_norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_without_norm`:
  exact factorial and scalar exponential witnesses on `ℝ` and concrete sharpness counterexample
  omitting `‖x‖`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer, New York, 2000, Chapter III, Section 1,
  doi:10.1007/b97696.
* E. Hille and R. S. Phillips, *Functional Analysis and Semi-Groups*, Colloquium Publications 31,
  American Mathematical Society, Providence, RI, 1957 (reprinted 1996),
  doi:10.1090/coll/031.
* R. S. Phillips, *Perturbation theory for semi-groups of linear operators*, Trans. Amer. Math.
  Soc. 74 (1953), no. 2, 199–221, doi:10.1090/s0002-9947-1953-0054167-3.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, New York, 1983, Chapter 3,
  doi:10.1007/978-1-4612-5561-1.
* Adolf Mirotin, *Some remarks on the solution of the cell growth equation*, arXiv:2307.03255
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

open TauCeti.Semigroups

private lemma setIntegral_pow_Ioc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc (0 : ℝ) t, s ^ n = t ^ (n + 1) / (n + 1 : ℝ) := by
  have hne : (n + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ r ^ (n + 1) / (n + 1 : ℝ)) (s ^ n) s := fun s _ ↦ by
    have hd := (hasDerivAt_pow (n + 1) s).div_const (n + 1 : ℝ)
    push_cast at hd; rwa [mul_div_cancel_left₀ _ hne] at hd
  have hiiv := (continuous_pow n).intervalIntegrable (μ := volume) (0 : ℝ) t
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hiiv, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]

private lemma hasSum_pow_div_factorial (u : ℝ) :
    HasSum (fun j : ℕ ↦ u ^ j / (j.factorial : ℝ)) (Real.exp u) := by
  refine (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) u).congr_fun fun j ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul]

private lemma integrableOn_Ioc_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} (t : ℝ) (hφ : ContinuousOn φ (Icc 0 t)) : IntegrableOn φ (Ioc 0 t) volume :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-! ### 1. Dyson–Phillips iterated strong-integral terms and factorial bounds -/

section DysonPhillipsTerms

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuousOn_conv_step (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    {g : ℝ → X} (hg : ContinuousOn g (Ici 0)) (t : ℝ) :
    ContinuousOn (fun s ↦ S₀.realOperator (t - s) (H (g s))) (Icc 0 t) :=
  S₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
    ((H.continuous.comp_continuousOn hg).mono Icc_subset_Ici_self)

private lemma norm_setIntegral_conv_step_le (S₀ : StronglyContinuousSemigroup X)
    {ω M C : ℝ} (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) {n : ℕ}
    {g : ℝ → X} (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s : ℝ, 0 ≤ s → ‖g s‖ ≤ C * s ^ n / (n.factorial : ℝ) * Real.exp (ω * s))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (g s))‖ ≤
      M * ‖H‖ * C * t ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (ω * t) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  have hfn_int := integrableOn_Ioc_of_continuousOn_Icc t
    (continuousOn_conv_step S₀ H hg_cont t).norm
  let K : ℝ := M * ‖H‖ * C / (n.factorial : ℝ) * Real.exp (ω * t)
  have hrhs_int : IntegrableOn (fun s : ℝ ↦ K * s ^ n) (Ioc 0 t) volume :=
    integrableOn_Ioc_of_continuousOn_Icc t (continuousOn_const.mul (continuous_pow n).continuousOn)
  have hpt : ∀ s ∈ Ioc 0 t, ‖S₀.realOperator (t - s) (H (g s))‖ ≤ K * s ^ n := fun s hs ↦ by
    have hexp : Real.exp (ω * (t - s)) * Real.exp (ω * s) = Real.exp (ω * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖S₀.realOperator (t - s) (H (g s))‖
        ≤ ‖S₀.realOperator (t - s)‖ * (‖H‖ * ‖g s‖) :=
          ((S₀.realOperator (t - s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _))
      _ ≤ (M * Real.exp (ω * (t - s))) *
            (‖H‖ * (C * s ^ n / (n.factorial : ℝ) * Real.exp (ω * s))) :=
          mul_le_mul (hb.bound (t - s) (sub_nonneg.mpr hs.2))
            (mul_le_mul_of_nonneg_left (hg_bound s hs.1.le) (norm_nonneg H))
            (by positivity) (by positivity)
      _ = M * ‖H‖ * C / (n.factorial : ℝ) *
            (Real.exp (ω * (t - s)) * Real.exp (ω * s)) * s ^ n := by ring
      _ = K * s ^ n := by rw [hexp]
  calc ‖∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (g s))‖
      ≤ ∫ s in Ioc 0 t, ‖S₀.realOperator (t - s) (H (g s))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 t, K * s ^ n := setIntegral_mono_on hfn_int hrhs_int measurableSet_Ioc hpt
    _ = K * (t ^ (n + 1) / (n + 1 : ℝ)) := by rw [integral_const_mul, setIntegral_pow_Ioc n ht]
    _ = M * ‖H‖ * C * t ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (ω * t) := by
        dsimp only [K]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [div_eq_mul_inv, mul_inv]; ring

private lemma norm_op_conv_step_le (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) {n : ℕ} {op : ℝ → X →L[ℝ] X}
    (hcont : ∀ x : X, ContinuousOn (fun s ↦ op s x) (Ici 0))
    (hbound : ∀ {s : ℝ}, 0 ≤ s →
      ‖op s‖ ≤ M ^ (n + 1) * ‖H‖ ^ n * s ^ n / (n.factorial : ℝ) * Real.exp (ω * s))
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (op s x))‖ ≤
      M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) *
        Real.exp (ω * t) * ‖x‖ :=
  (norm_setIntegral_conv_step_le S₀ hb (C := M ^ (n + 1) * ‖H‖ ^ n * ‖x‖) H (hcont x)
    (fun s hs ↦ (((op s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hbound hs) (norm_nonneg x))).trans_eq (by ring))
    ht).trans_eq (by ring)

private def dysonPhillipsAux (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X) :
    ∀ n : ℕ, {op : ℝ → X →L[ℝ] X //
      (∀ x : X, ContinuousOn (fun t ↦ op t x) (Ici 0)) ∧
      (∀ {ω M : ℝ}, S₀.HasGrowthBound ω M → ∀ {t : ℝ}, 0 ≤ t →
        ‖op t‖ ≤ M ^ (n + 1) * ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * Real.exp (ω * t))}
  | 0 => ⟨fun t ↦ S₀.realOperator t, ⟨fun x ↦ S₀.realOperator_continuousOn_Ici x, fun hb _ ht ↦ by
      simpa only [zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        using hb.bound _ ht⟩⟩
  | n + 1 =>
    let prev := dysonPhillipsAux S₀ H n
    let ω₀ := S₀.existsGrowthBound.choose
    let M₀ := S₀.existsGrowthBound.choose_spec.choose
    let hb₀ : S₀.HasGrowthBound ω₀ M₀ := S₀.existsGrowthBound.choose_spec.choose_spec
    let nextOp : ℝ → X →L[ℝ] X := fun t ↦
      if ht : t ≤ 0 then 0
      else LinearMap.mkContinuous
        { toFun := fun x ↦ ∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (prev.val s x))
          map_add' := fun x y ↦ by
            have hx := integrableOn_Ioc_of_continuousOn_Icc t
              (continuousOn_conv_step S₀ H (prev.property.1 x) t)
            have hy := integrableOn_Ioc_of_continuousOn_Icc t
              (continuousOn_conv_step S₀ H (prev.property.1 y) t)
            simpa only [map_add] using integral_add hx hy
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, map_smul]
            exact integral_smul c fun s ↦ S₀.realOperator (t - s) (H (prev.val s x)) }
        (M₀ ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (ω₀ * t))
        (norm_op_conv_step_le S₀ hb₀ H prev.property.1 (prev.property.2 hb₀) (not_le.mp ht).le)
    ⟨nextOp, ⟨fun x ↦ by
        refine (S₀.continuousOn_duhamel
          (H.continuous.comp_continuousOn (prev.property.1 x)) 0).congr fun t ht ↦ ?_
        rw [S₀.duhamel_apply, ContinuousLinearMap.map_zero, zero_add]
        dsimp only [nextOp]; split_ifs with hle
        · obtain rfl : t = 0 := le_antisymm hle ht; simp
        · rfl,
      fun {ω M} hb {t} ht ↦ by
        have hM : 0 ≤ M := zero_le_one.trans hb.one_le
        dsimp only [nextOp]; split_ifs with hle
        · rw [norm_zero]; positivity
        · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
            (norm_op_conv_step_le S₀ hb H prev.property.1 (prev.property.2 hb) ht)⟩⟩

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- The `n`-th **Dyson–Phillips iterated strong-integral operator** `S_n(t) : X →L[ℝ] X` associated
with `S₀` and `H`, defined by `n = 0 ↦ S₀.realOperator t`, `0` for `t ≤ 0` when `n ≥ 1`, and the
`X`-valued Bochner integral `∫ s in (0, t], S₀.realOperator (t - s) (H (S_n(s) x))` for `t > 0`. -/
def dysonPhillipsTerm (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) (t : ℝ) : X →L[ℝ] X := (dysonPhillipsAux S₀ H n).val t

/-- Recursive pointwise characterization of `StronglyContinuousSemigroup.dysonPhillipsTerm`. -/
theorem dysonPhillipsTerm_def (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) (t : ℝ) (x : X) :
    S₀.dysonPhillipsTerm H n t x =
      match n with
      | 0 => S₀.realOperator t x
      | n + 1 => if t ≤ 0 then 0
          else ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)) := by
  cases n with
  | zero => rfl
  | succ n => simp only [dysonPhillipsTerm, dysonPhillipsAux]; split_ifs <;> rfl

/-- At index `0`, the Dyson–Phillips term coincides with `S₀.realOperator t`. -/
@[simp, grind =]
theorem dysonPhillipsTerm_zero (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X) (t : ℝ) :
    S₀.dysonPhillipsTerm H 0 t = S₀.realOperator t := by rw [dysonPhillipsTerm, dysonPhillipsAux]

/-- Pointwise evaluation of the zeroth Dyson–Phillips term. -/
theorem dysonPhillipsTerm_zero_apply (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (t : ℝ) (x : X) : S₀.dysonPhillipsTerm H 0 t x = S₀.realOperator t x := by
  rw [dysonPhillipsTerm_zero]

/-- For nonpositive time `t ≤ 0`, all positive-index Dyson–Phillips terms vanish. -/
theorem dysonPhillipsTerm_succ_of_nonpos (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) {t : ℝ} (ht : t ≤ 0) : S₀.dysonPhillipsTerm H (n + 1) t = 0 := by
  rw [dysonPhillipsTerm, dysonPhillipsAux]; exact dite_eq_left ht

/-- At `t = 0`, every positive-index Dyson–Phillips term vanishes. -/
@[simp]
theorem dysonPhillipsTerm_succ_zero_right (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) : S₀.dysonPhillipsTerm H (n + 1) 0 = 0 :=
  S₀.dysonPhillipsTerm_succ_of_nonpos H n le_rfl

/-- At nonnegative time `0 ≤ t`, `(S₀.dysonPhillipsTerm H (n + 1) t) x` is the `X`-valued Bochner
integral of `s ↦ S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x))` over `(0, t]`. -/
theorem dysonPhillipsTerm_succ_apply (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    S₀.dysonPhillipsTerm H (n + 1) t x =
      ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)) := by
  rw [dysonPhillipsTerm_def]; split_ifs with hle
  · obtain rfl : t = 0 := le_antisymm hle ht; simp
  · rfl

/-- Zero-initial-data Duhamel form of `dysonPhillipsTerm_succ_apply` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_succ_apply_eq_duhamel (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    S₀.dysonPhillipsTerm H (n + 1) t x =
      S₀.duhamelFlow (fun s ↦ H (S₀.dysonPhillipsTerm H n s x)) 0 t := by
  rw [S₀.dysonPhillipsTerm_succ_apply H n ht x, S₀.duhamel_apply, ContinuousLinearMap.map_zero,
    zero_add]

/-- When the perturbation is zero, all positive-index Dyson–Phillips terms vanish identically. -/
@[simp]
theorem dysonPhillipsTerm_zero_perturbation_succ (S₀ : StronglyContinuousSemigroup X)
    (n : ℕ) (t : ℝ) : S₀.dysonPhillipsTerm 0 (n + 1) t = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact S₀.dysonPhillipsTerm_succ_of_nonpos 0 n ht
  · ext x; simp [S₀.dysonPhillipsTerm_succ_apply 0 n ht.le x]

/-- Strong continuity of `t ↦ S₀.dysonPhillipsTerm H n t x` on `[0, ∞)`. -/
theorem continuousOn_dysonPhillipsTerm_apply (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) (x : X) :
    ContinuousOn (fun t ↦ S₀.dysonPhillipsTerm H n t x) (Set.Ici 0) :=
  (dysonPhillipsAux S₀ H n).property.1 x

/-- Bochner integrability of the Dyson–Phillips convolution integrand on `(0, t]`. -/
theorem integrableOn_dysonPhillipsTerm_convolution (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) (t : ℝ) (x : X) :
    IntegrableOn (fun s ↦ S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)))
      (Set.Ioc 0 t) volume :=
  integrableOn_Ioc_of_continuousOn_Icc t
    (continuousOn_conv_step S₀ H (S₀.continuousOn_dysonPhillipsTerm_apply H n x) t)

/-- Factorial operator-norm bound under `S₀.HasGrowthBound ω M` and `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_le (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S₀.dysonPhillipsTerm H n t‖ ≤
      M ^ (n + 1) * ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * Real.exp (ω * t) :=
  (dysonPhillipsAux S₀ H n).property.2 hb ht

/-- Factorial vector-norm bound under `S₀.HasGrowthBound ω M` and `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_apply_le (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S₀.dysonPhillipsTerm H n t x‖ ≤
      M ^ (n + 1) * ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * Real.exp (ω * t) * ‖x‖ :=
  ((S₀.dysonPhillipsTerm H n t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (S₀.norm_dysonPhillipsTerm_le hb H n ht) (norm_nonneg x))

/-- Contraction specialization `(ω = 0, M = 1)` of `norm_dysonPhillipsTerm_le`. -/
theorem norm_dysonPhillipsTerm_le_of_hasGrowthBound_zero_one
    (S₀ : StronglyContinuousSemigroup X) (hb : S₀.HasGrowthBound 0 1)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S₀.dysonPhillipsTerm H n t‖ ≤ ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) := by
  simpa using S₀.norm_dysonPhillipsTerm_le hb H n ht

/-- Contraction specialization `(ω = 0, M = 1)` of `norm_dysonPhillipsTerm_apply_le`. -/
theorem norm_dysonPhillipsTerm_apply_le_of_hasGrowthBound_zero_one
    (S₀ : StronglyContinuousSemigroup X) (hb : S₀.HasGrowthBound 0 1)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S₀.dysonPhillipsTerm H n t x‖ ≤ ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * ‖x‖ := by
  simpa using S₀.norm_dysonPhillipsTerm_apply_le hb H n ht x

/-- For every real time `t : ℝ`, `(S₀.dysonPhillipsTerm H (n + 1) t) x` equals the `X`-valued
Bochner integral of `s ↦ S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x))` over `(0, t]`,
vanishing automatically for `t ≤ 0` since `(0, t] = ∅`. -/
theorem dysonPhillipsTerm_succ_apply_eq_setIntegral (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) (t : ℝ) (x : X) :
    S₀.dysonPhillipsTerm H (n + 1) t x =
      ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S₀.dysonPhillipsTerm_succ_of_nonpos H n ht, zero_apply,
      Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]
  · exact S₀.dysonPhillipsTerm_succ_apply H n ht.le x

/-- First-order Dyson–Phillips correction formula at `n = 1` for every real time `t : ℝ`. -/
theorem dysonPhillipsTerm_one_apply (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (t : ℝ) (x : X) :
    S₀.dysonPhillipsTerm H 1 t x =
      ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (H (S₀.realOperator s x)) := by
  simp only [dysonPhillipsTerm_succ_apply_eq_setIntegral, dysonPhillipsTerm_zero]

/-- At nonpositive time `t ≤ 0`, `S₀.dysonPhillipsTerm H n t` equals `id` at `n = 0` and `0` at
`n ≥ 1`. -/
theorem dysonPhillipsTerm_of_nonpos (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    S₀.dysonPhillipsTerm H n t = if n = 0 then ContinuousLinearMap.id ℝ X else 0 := by
  cases n with
  | zero => simp [S₀.realOperator_of_nonpos ht]
  | succ m => simp [S₀.dysonPhillipsTerm_succ_of_nonpos H m ht]

/-- At `t = 0`, `S₀.dysonPhillipsTerm H n 0` equals `id` at `n = 0` and `0` at `n ≥ 1`. -/
theorem dysonPhillipsTerm_at_zero (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X) (n : ℕ) :
    S₀.dysonPhillipsTerm H n 0 = if n = 0 then ContinuousLinearMap.id ℝ X else 0 :=
  S₀.dysonPhillipsTerm_of_nonpos H n le_rfl

/-- Chapman–Kolmogorov convolution identity for Dyson–Phillips operators at nonnegative times:
`S₀.dysonPhillipsTerm H n (s + t) =
  ∑ k ∈ Finset.range (n + 1),
    (S₀.dysonPhillipsTerm H k s).comp (S₀.dysonPhillipsTerm H (n - k) t)`. -/
theorem dysonPhillipsTerm_add (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X) (n : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S₀.dysonPhillipsTerm H n (s + t) =
      ∑ k ∈ Finset.range (n + 1),
        (S₀.dysonPhillipsTerm H k s).comp (S₀.dysonPhillipsTerm H (n - k) t) := by
  induction n generalizing s t with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      dysonPhillipsTerm_zero, S₀.realOperator_add s t hs ht]
  | succ n ih =>
    ext x
    rw [sum_apply, Finset.sum_range_succ']
    simp only [Nat.sub_zero, ContinuousLinearMap.comp_apply, dysonPhillipsTerm_zero,
      dysonPhillipsTerm_succ_apply_eq_setIntegral]
    have hint := S₀.integrableOn_dysonPhillipsTerm_convolution H n (s + t) x
    have hunion : Set.Ioc 0 (s + t) = Set.Ioc 0 t ∪ Set.Ioc t (s + t) :=
      (Set.Ioc_union_Ioc_eq_Ioc ht (by linarith)).symm
    have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t (s + t)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      (hint.mono_set (Set.Ioc_subset_Ioc_left ht))]
    have hfirst :
        (∫ r in Set.Ioc 0 t, S₀.realOperator (s + t - r) (H (S₀.dysonPhillipsTerm H n r x))) =
          S₀.realOperator s
            (∫ r in Set.Ioc 0 t, S₀.realOperator (t - r) (H (S₀.dysonPhillipsTerm H n r x))) := by
      have hint_t := S₀.integrableOn_dysonPhillipsTerm_convolution H n t x
      rw [← (S₀.realOperator s).integral_comp_comm hint_t]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← S₀.realOperator_add_apply s (t - r) hs (sub_nonneg.mpr hr.2),
        show s + (t - r) = s + t - r by ring]
    have hsecond :
        (∫ r in Set.Ioc t (s + t),
          S₀.realOperator (s + t - r) (H (S₀.dysonPhillipsTerm H n r x))) =
          ∑ k ∈ Finset.range (n + 1),
            ∫ τ in Set.Ioc 0 s,
              S₀.realOperator (s - τ)
                (H (S₀.dysonPhillipsTerm H k τ (S₀.dysonPhillipsTerm H (n - k) t x))) := by
      have hshift :
          (∫ r in Set.Ioc t (s + t),
            S₀.realOperator (s + t - r) (H (S₀.dysonPhillipsTerm H n r x))) =
            ∫ τ in Set.Ioc 0 s,
              S₀.realOperator (s - τ) (H (S₀.dysonPhillipsTerm H n (τ + t) x)) := by
        let G : ℝ → X := fun τ ↦
          S₀.realOperator (s - τ) (H (S₀.dysonPhillipsTerm H n (τ + t) x))
        have hpt :
            (Set.Ioc t (s + t)).indicator
              (fun r ↦ S₀.realOperator (s + t - r) (H (S₀.dysonPhillipsTerm H n r x))) =
                fun r ↦ (Set.Ioc 0 s).indicator G (r - t) := by
          ext r
          by_cases hr : r ∈ Set.Ioc t (s + t)
          · have hsub : r - t ∈ Set.Ioc 0 s := ⟨sub_pos.mpr hr.1, by linarith [hr.2]⟩
            simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hsub, G, sub_add_cancel,
              show s - (r - t) = s + t - r by ring]
          · have hsub : r - t ∉ Set.Ioc 0 s :=
              fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩
            simp only [Set.indicator_of_notMem hr, Set.indicator_of_notMem hsub]
        rw [← integral_indicator measurableSet_Ioc, hpt,
          integral_sub_right_eq_self (fun τ ↦ (Set.Ioc 0 s).indicator G τ) t,
          integral_indicator measurableSet_Ioc]
      rw [hshift]
      have hpt_ih : ∀ τ ∈ Set.Ioc 0 s,
          S₀.realOperator (s - τ) (H (S₀.dysonPhillipsTerm H n (τ + t) x)) =
            ∑ k ∈ Finset.range (n + 1),
              S₀.realOperator (s - τ)
                (H (S₀.dysonPhillipsTerm H k τ (S₀.dysonPhillipsTerm H (n - k) t x))) := by
        intro τ hτ
        have hih := DFunLike.congr_fun (ih (le_of_lt hτ.1) ht) x
        rw [sum_apply] at hih; rw [hih, map_sum, map_sum]; rfl
      rw [setIntegral_congr_fun measurableSet_Ioc hpt_ih, integral_finsetSum]
      exact fun k _ ↦ S₀.integrableOn_dysonPhillipsTerm_convolution H k s
        (S₀.dysonPhillipsTerm H (n - k) t x)
    rw [hfirst, hsecond, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Nat.succ_sub_succ_eq_sub]

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

/-- Factorial operator-norm bound `‖S₀.dysonPhillipsTerm H n t‖ ≤ ‖H‖ ^ n * t ^ n / n!` for a
contraction semigroup `S₀` and `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_le (S₀ : ContractionSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H n t‖ ≤
      ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) :=
  S₀.toStronglyContinuousSemigroup.norm_dysonPhillipsTerm_le_of_hasGrowthBound_zero_one
    S₀.hasGrowthBound H n ht

/-- Pointwise vector-norm factorial bound for a contraction semigroup at `0 ≤ t`. -/
theorem norm_dysonPhillipsTerm_apply_le (S₀ : ContractionSemigroup X)
    (H : X →L[ℝ] X) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H n t x‖ ≤
      ‖H‖ ^ n * t ^ n / (n.factorial : ℝ) * ‖x‖ :=
  S₀.toStronglyContinuousSemigroup.norm_dysonPhillipsTerm_apply_le_of_hasGrowthBound_zero_one
    S₀.hasGrowthBound H n ht x

end TauCeti.Semigroups.ContractionSemigroup

end DysonPhillipsTerms

/-! ### 2. Dyson–Phillips series convergence and Hille–Phillips remainder bounds -/

section SeriesConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def iteratedDuhamelRemainder (S₀ S : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (x : X) : ℕ → ℝ → X
  | 0, t => S.realOperator t x
  | k + 1, t => ∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x k s))

private lemma continuousOn_iteratedDuhamelRemainder (S₀ S : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (x : X) : ∀ k : ℕ, ContinuousOn (iteratedDuhamelRemainder S₀ S H x k) (Ici 0)
  | 0 => S.realOperator_continuousOn_Ici x
  | k + 1 => by
    have ih := continuousOn_iteratedDuhamelRemainder S₀ S H x k
    refine (S₀.continuousOn_duhamel (H.continuous.comp_continuousOn ih) 0).congr fun t _ ↦ ?_
    rw [S₀.duhamel_apply, ContinuousLinearMap.map_zero, zero_add]; rfl

private lemma iteratedDuhamelRemainder_step {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (x : X) :
    ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → iteratedDuhamelRemainder S₀ S H x k t =
        S₀.dysonPhillipsTerm H k t x + iteratedDuhamelRemainder S₀ S H x (k + 1) t
  | 0, t, ht => by
    have hdu := StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht
    rwa [S₀.duhamel_apply] at hdu
  | k + 1, t, ht => by
    have ih : ∀ {s : ℝ}, 0 ≤ s → iteratedDuhamelRemainder S₀ S H x k s =
        S₀.dysonPhillipsTerm H k s x + iteratedDuhamelRemainder S₀ S H x (k + 1) s :=
      fun hs ↦ iteratedDuhamelRemainder_step hgen x k hs
    have h1 := S₀.integrableOn_dysonPhillipsTerm_convolution H k t x
    have h2 := integrableOn_Ioc_of_continuousOn_Icc t (continuousOn_conv_step S₀ H
      (continuousOn_iteratedDuhamelRemainder S₀ S H x (k + 1)) t)
    have hcongr : ∫ s in Ioc 0 t,
        S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x k s)) =
      ∫ s in Ioc 0 t, (S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H k s x)) +
        S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x (k + 1) s))) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [ih hs.1.le, map_add, map_add]
    change ∫ s in Ioc 0 t, S₀.realOperator (t - s) (H (iteratedDuhamelRemainder S₀ S H x k s)) = _
    rw [hcongr, integral_add h1 h2, ← S₀.dysonPhillipsTerm_succ_apply H k ht x]; rfl

private lemma realOperator_eq_sum_add_remainder {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (x : X)
    {t : ℝ} (ht : 0 ≤ t) : ∀ N : ℕ, S.realOperator t x =
      (∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) + iteratedDuhamelRemainder S₀ S H x N t
  | 0 => by simp [iteratedDuhamelRemainder]
  | N + 1 => by
    rw [realOperator_eq_sum_add_remainder hgen x ht N,
      iteratedDuhamelRemainder_step hgen x N ht, Finset.sum_range_succ, add_assoc]

private lemma norm_iteratedDuhamelRemainder_le (S₀ S : StronglyContinuousSemigroup X)
    {γ M₀ M₁ : ℝ} (hb₀ : S₀.HasGrowthBound γ M₀) (hb₁ : S.HasGrowthBound γ M₁)
    (H : X →L[ℝ] X) (x : X) : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
      ‖iteratedDuhamelRemainder S₀ S H x k t‖ ≤
        M₁ * M₀ ^ k * ‖H‖ ^ k * t ^ k / (k.factorial : ℝ) * Real.exp (γ * t) * ‖x‖
  | 0, t, ht => by
    simpa [iteratedDuhamelRemainder] using
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb₁.bound t ht) (norm_nonneg x))
  | k + 1, t, ht =>
    (norm_setIntegral_conv_step_le S₀ hb₀ (C := M₁ * M₀ ^ k * ‖H‖ ^ k * ‖x‖) H
      (continuousOn_iteratedDuhamelRemainder S₀ S H x k)
      (fun s hs ↦ (norm_iteratedDuhamelRemainder_le S₀ S hb₀ hb₁ H x k hs).trans_eq (by ring))
      ht).trans_eq (by ring)

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Absolute operator-norm summability of `fun n ↦ ‖S₀.dysonPhillipsTerm H n t‖` for all
`t : ℝ`. -/
theorem summable_norm_dysonPhillipsTerm (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (t : ℝ) : Summable (fun n : ℕ ↦ ‖S₀.dysonPhillipsTerm H n t‖) := by
  rcases lt_or_ge t 0 with ht | ht
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rcases n with _ | n
    · exact absurd (Finset.mem_singleton_self 0) hn
    · rw [S₀.dysonPhillipsTerm_succ_of_nonpos H n ht.le, norm_zero]
  · obtain ⟨ω, M, hb⟩ := S₀.existsGrowthBound
    refine (((hasSum_pow_div_factorial (M * ‖H‖ * t)).mul_left
      (M * Real.exp (ω * t))).summable).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    exact (S₀.norm_dysonPhillipsTerm_le hb H n ht).trans_eq (by ring)

/-- Operator-norm summability of `fun n ↦ S₀.dysonPhillipsTerm H n t` in `X →L[ℝ] X`. -/
theorem summable_dysonPhillipsTerm (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (t : ℝ) : Summable (fun n ↦ S₀.dysonPhillipsTerm H n t) :=
  (S₀.summable_norm_dysonPhillipsTerm H t).of_norm

/-- Pointwise vector-norm summability of `fun n ↦ S₀.dysonPhillipsTerm H n t x` in `X`. -/
theorem summable_dysonPhillipsTerm_apply (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) (t : ℝ) (x : X) : Summable (fun n ↦ S₀.dysonPhillipsTerm H n t x) :=
  (ContinuousLinearMap.apply ℝ X x).summable (S₀.summable_dysonPhillipsTerm H t)

/-- **Dyson–Phillips series convergence in operator norm**: if
`S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator`, then at every `0 ≤ t`,
`fun n ↦ S₀.dysonPhillipsTerm H n t` has sum `S.realOperator t` in `X →L[ℝ] X`. -/
theorem hasSum_dysonPhillipsTerm_of_generator_eq_vadd {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ S₀.dysonPhillipsTerm H n t) (S.realOperator t) := by
  have hsum := (S₀.summable_dysonPhillipsTerm H t).hasSum
  suffices heq : (∑' n, S₀.dysonPhillipsTerm H n t) = S.realOperator t by rwa [← heq]
  ext x
  have hsum_x := hsum.mapL (ContinuousLinearMap.apply ℝ X x)
  obtain ⟨ω₀, M₀, hb₀⟩ := S₀.existsGrowthBound
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  let γ : ℝ := max ω₀ ω₁
  have hb₀' : S₀.HasGrowthBound γ M₀ := hb₀.mono_omega (le_max_left ω₀ ω₁)
  have hb₁' : S.HasGrowthBound γ M₁ := hb₁.mono_omega (le_max_right ω₀ ω₁)
  have hrem_zero : Tendsto (fun N ↦ iteratedDuhamelRemainder S₀ S H x N t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((((hasSum_pow_div_factorial (M₀ * ‖H‖ * t)).mul_left
        (M₁ * Real.exp (γ * t) * ‖x‖)).summable).tendsto_atTop_zero)
    exact (norm_iteratedDuhamelRemainder_le S₀ S hb₀' hb₁' H x N ht).trans_eq (by ring)
  have hpart : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x)
      atTop (𝓝 (S.realOperator t x)) := by
    have hsub : (fun N ↦ ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) =
        fun N ↦ S.realOperator t x - iteratedDuhamelRemainder S₀ S H x N t :=
      funext fun N ↦ eq_sub_of_add_eq (realOperator_eq_sum_add_remainder hgen x ht N).symm
    rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub hrem_zero
  exact tendsto_nhds_unique hsum_x.tendsto_sum_nat hpart

/-- Pointwise vector-norm `HasSum` convergence of the Dyson–Phillips series for `0 ≤ t`. -/
theorem hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    HasSum (fun n ↦ S₀.dysonPhillipsTerm H n t x) (S.realOperator t x) :=
  (hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht).mapL (ContinuousLinearMap.apply ℝ X x)

/-- Operator-level `tsum` Dyson–Phillips representation of `S.realOperator t` for `0 ≤ t`. -/
theorem realOperator_eq_tsum_dysonPhillipsTerm {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t = ∑' n, S₀.dysonPhillipsTerm H n t :=
  (hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht).tsum_eq.symm

/-- Pointwise `tsum` Dyson–Phillips representation of `S.realOperator t x` for `0 ≤ t`. -/
theorem realOperator_apply_eq_tsum_dysonPhillipsTerm {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {t : ℝ} (ht : 0 ≤ t)
    (x : X) : S.realOperator t x = ∑' n, S₀.dysonPhillipsTerm H n t x :=
  (hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd hgen ht x).tsum_eq.symm

/-- **Hille–Phillips operator-norm truncation remainder bound** under `S₀.HasGrowthBound ω M` and
`0 ≤ t`. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t‖ ≤
      M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp ((ω + M * ‖H‖) * t) /
        ((n + 1).factorial : ℝ) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr
    (hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht)
  let C : ℝ := M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) /
    ((n + 1).factorial : ℝ)
  let u : ℝ := M * ‖H‖ * t
  have hmaj : HasSum (fun j : ℕ ↦ C * (u ^ j / (j.factorial : ℝ))) (C * Real.exp u) :=
    (hasSum_pow_div_factorial u).mul_left C
  have hterm : ∀ j : ℕ,
      ‖S₀.dysonPhillipsTerm H (j + (n + 1)) t‖ ≤ C * (u ^ j / (j.factorial : ℝ)) := fun j ↦ by
    have hfac : (j.factorial : ℝ) * ((n + 1).factorial : ℝ) ≤ ((j + (n + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add j (n + 1))
    have hpos_prod : 0 < (j.factorial : ℝ) * ((n + 1).factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    calc ‖S₀.dysonPhillipsTerm H (j + (n + 1)) t‖
        ≤ M ^ (j + (n + 1) + 1) * ‖H‖ ^ (j + (n + 1)) * t ^ (j + (n + 1)) /
            ((j + (n + 1)).factorial : ℝ) * Real.exp (ω * t) :=
          S₀.norm_dysonPhillipsTerm_le hb H (j + (n + 1)) ht
      _ = (M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) * u ^ j) /
            ((j + (n + 1)).factorial : ℝ) := by dsimp only [u]; ring
      _ ≤ (M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) * u ^ j) /
            ((j.factorial : ℝ) * ((n + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos_prod hfac
      _ = C * (u ^ j / (j.factorial : ℝ)) := by dsimp only [C]; ring
  have hle : ‖S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t‖ ≤
      C * Real.exp u :=
    le_of_tendsto_of_tendsto htail.tendsto_sum_nat.norm hmaj.tendsto_sum_nat <|
      Eventually.of_forall fun N ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
  refine hle.trans_eq ?_; dsimp only [C, u]
  have hexp : Real.exp (ω * t) * Real.exp (M * ‖H‖ * t) = Real.exp ((ω + M * ‖H‖) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (ω * t) /
        ((n + 1).factorial : ℝ) * Real.exp (M * ‖H‖ * t)
      = M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) *
          (Real.exp (ω * t) * Real.exp (M * ‖H‖ * t)) / ((n + 1).factorial : ℝ) := by ring
    _ = M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp ((ω + M * ‖H‖) * t) /
          ((n + 1).factorial : ℝ) := by rw [hexp]

/-- Vector-norm truncation remainder bound under growth bound `(ω, M)` and `0 ≤ t`. -/
theorem norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) {ω M : ℝ}
    (hb : S₀.HasGrowthBound ω M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t x‖ ≤
      M ^ (n + 2) * ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp ((ω + M * ‖H‖) * t) /
        ((n + 1).factorial : ℝ) * ‖x‖ := by
  have happ : S.realOperator t x - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t x =
      (S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t) x := by
    rw [sub_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [happ]
  exact ((S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t).le_opNorm x)
    |>.trans (mul_le_mul_of_nonneg_right
      (norm_realOperator_sub_sum_dysonPhillipsTerm_le hgen hb n ht) (norm_nonneg x))

/-- Contraction specialization (`hb : S₀.HasGrowthBound 0 1`) of the operator-norm remainder. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_zero_one
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    (hb : S₀.HasGrowthBound 0 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) := by
  simpa [mul_comm ‖H‖ t] using norm_realOperator_sub_sum_dysonPhillipsTerm_le hgen hb n ht

/-- Contraction specialization (`hb : S₀.HasGrowthBound 0 1`) of the vector-norm remainder. -/
theorem norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_of_zero_one
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    (hb : S₀.HasGrowthBound 0 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t x‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) * ‖x‖ := by
  simpa [mul_comm ‖H‖ t] using norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le hgen hb n ht x

/-- Exact integral remainder recursion for bounded perturbations: whenever
`S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator`, for every `n : ℕ`, `0 ≤ t`, and `x : X`,
`(S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t) x =
  ∫ s in Set.Ioc 0 t,
    S₀.realOperator (t - s)
      (H ((S.realOperator s - ∑ k ∈ Finset.range n, S₀.dysonPhillipsTerm H k s) x))`. -/
theorem realOperator_sub_sum_dysonPhillipsTerm_apply_eq
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (x : X) :
    (S.realOperator t - ∑ k ∈ Finset.range (n + 1), S₀.dysonPhillipsTerm H k t) x =
      ∫ s in Set.Ioc 0 t,
        S₀.realOperator (t - s)
          (H ((S.realOperator s - ∑ k ∈ Finset.range n, S₀.dysonPhillipsTerm H k s) x)) := by
  have hrem : ∀ (k : ℕ) {r : ℝ}, 0 ≤ r →
      (S.realOperator r - ∑ j ∈ Finset.range k, S₀.dysonPhillipsTerm H j r) x =
        iteratedDuhamelRemainder S₀ S H x k r := fun k {r} hr ↦ by
    rw [sub_apply, sum_apply, realOperator_eq_sum_add_remainder hgen x hr k, add_sub_cancel_left]
  rw [hrem (n + 1) ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hrem n hs.1.le]

/-- Quantitative two-growth-bound Dyson–Phillips truncation error estimate: whenever
`S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator` with growth bounds `S₀.HasGrowthBound ω₀ M₀`
and `S.HasGrowthBound ω₁ M₁`, for every `n : ℕ` and `0 ≤ t`,
`‖S.realOperator t - ∑ k ∈ Finset.range n, S₀.dysonPhillipsTerm H k t‖ ≤
  M₁ * (M₀ * ‖H‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (max ω₀ ω₁ * t)`. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_growthBounds
    {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    {ω₀ M₀ ω₁ M₁ : ℝ} (hb₀ : S₀.HasGrowthBound ω₀ M₀) (hb₁ : S.HasGrowthBound ω₁ M₁)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t - ∑ k ∈ Finset.range n, S₀.dysonPhillipsTerm H k t‖ ≤
      M₁ * (M₀ * ‖H‖ * t) ^ n / (n.factorial : ℝ) * Real.exp (max ω₀ ω₁ * t) := by
  have hM₀ : 0 ≤ M₀ := zero_le_one.trans hb₀.one_le
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hb₁.one_le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [sub_apply, sum_apply, realOperator_eq_sum_add_remainder hgen x ht n, add_sub_cancel_left]
  exact (norm_iteratedDuhamelRemainder_le S₀ S (hb₀.mono_omega (le_max_left ω₀ ω₁))
    (hb₁.mono_omega (le_max_right ω₀ ω₁)) H x n ht).trans_eq (by ring)

/-- Operator-norm Dyson–Phillips series convergence across all real times `t : ℝ`: whenever
`S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator`, `fun n ↦ S₀.dysonPhillipsTerm H n t` has
unconditional sum `S.realOperator t` in `X →L[ℝ] X`. -/
theorem hasSum_dysonPhillipsTerm {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (t : ℝ) :
    HasSum (fun n : ℕ ↦ S₀.dysonPhillipsTerm H n t) (S.realOperator t) := by
  rcases le_total t 0 with ht | ht
  · have hlim : S.realOperator t = S₀.dysonPhillipsTerm H 0 t := by
      rw [S.realOperator_of_nonpos ht, S₀.dysonPhillipsTerm_zero, S₀.realOperator_of_nonpos ht]
    rw [hlim]
    refine hasSum_single 0 fun n hn ↦ ?_
    rw [S₀.dysonPhillipsTerm_of_nonpos H n ht, ite_eq_right_iff]
    exact fun h ↦ absurd h hn
  · exact hasSum_dysonPhillipsTerm_of_generator_eq_vadd hgen ht

/-- Exact `tsum` equality for the Dyson–Phillips operator series across all `t : ℝ`. -/
theorem tsum_dysonPhillipsTerm_eq_realOperator {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (t : ℝ) :
    (∑' n : ℕ, S₀.dysonPhillipsTerm H n t) = S.realOperator t :=
  (S₀.hasSum_dysonPhillipsTerm hgen t).tsum_eq

/-- Pointwise Dyson–Phillips series convergence for every `t : ℝ` and `x : X`. -/
theorem hasSum_dysonPhillipsTerm_apply {S₀ S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (t : ℝ) (x : X) :
    HasSum (fun n : ℕ ↦ S₀.dysonPhillipsTerm H n t x) (S.realOperator t x) := by
  simpa only [ContinuousLinearMap.apply_apply] using
    (S₀.hasSum_dysonPhillipsTerm hgen t).mapL (ContinuousLinearMap.apply ℝ X x)

/-- Exact pointwise `tsum` equality for the Dyson–Phillips series across all `t : ℝ`. -/
theorem tsum_dysonPhillipsTerm_apply_eq_realOperator {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (t : ℝ) (x : X) :
    (∑' n : ℕ, S₀.dysonPhillipsTerm H n t x) = S.realOperator t x :=
  (S₀.hasSum_dysonPhillipsTerm_apply hgen t x).tsum_eq

/-- Uniqueness of the perturbed semigroup operator from Dyson–Phillips summability. -/
theorem eq_realOperator_of_hasSum_dysonPhillipsTerm {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (t : ℝ)
    {U : X →L[ℝ] X} (hU : HasSum (fun n : ℕ ↦ S₀.dysonPhillipsTerm H n t) U) :
    U = S.realOperator t :=
  hU.unique (S₀.hasSum_dysonPhillipsTerm hgen t)

/-- Any semigroup `T` generated by `(B : X →ₗ[ℝ] X) +ᵥ S.generator` inherits the quantitative
exponential growth bound `(ω + M * ‖B‖, M)` from `S.HasGrowthBound ω M` via the
Dyson–Phillips series. -/
theorem hasGrowthBound_of_generator_eq_vadd {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    T.HasGrowthBound (ω + M * ‖B‖) M := by
  refine hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  have hsum_norm := S.summable_norm_dysonPhillipsTerm B t
  have hexp : HasSum
      (fun n : ℕ ↦ (M * Real.exp (ω * t)) * ((M * ‖B‖ * t) ^ n / (n.factorial : ℝ)))
      ((M * Real.exp (ω * t)) * Real.exp (M * ‖B‖ * t)) :=
    (hasSum_pow_div_factorial (M * ‖B‖ * t)).mul_left _
  calc ‖T.realOperator t‖
      = ‖∑' n : ℕ, S.dysonPhillipsTerm B n t‖ := by
          rw [S.tsum_dysonPhillipsTerm_eq_realOperator hgen t]
    _ ≤ ∑' n : ℕ, ‖S.dysonPhillipsTerm B n t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (M * Real.exp (ω * t)) * ((M * ‖B‖ * t) ^ n / (n.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum (fun n ↦ (S.norm_dysonPhillipsTerm_le hb B n ht).trans_eq (by ring))
          hexp.summable
    _ = M * Real.exp ((ω + M * ‖B‖) * t) := by
        rw [hexp.tsum_eq, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Compact-time uniform convergence of the Dyson–Phillips partial sums to `S.realOperator t x`
on `[a, b]` for `0 ≤ a`. -/
theorem tendstoUniformlyOn_sum_dysonPhillipsTerm_apply {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator) (x : X)
    {a b : ℝ} (ha : 0 ≤ a) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x)
      (fun t ↦ S.realOperator t x) atTop (Set.Icc a b) := by
  obtain ⟨ω₀, M₀, hb₀⟩ := S₀.existsGrowthBound
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  set ω := max ω₀ ω₁
  have hM₀ : 0 ≤ M₀ := zero_le_one.trans hb₀.one_le
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hb₁.one_le
  set C : ℝ := max (Real.exp (ω * a)) (Real.exp (ω * b))
  have hC : 0 ≤ C := le_max_of_le_left (Real.exp_nonneg _)
  set R : ℝ := max b 0
  have hR : 0 ≤ R := le_max_right b 0
  have htail : Tendsto
      (fun N : ℕ ↦ (M₁ * C * ‖x‖) * ((M₀ * ‖H‖ * R) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((hasSum_pow_div_factorial (M₀ * ‖H‖ * R)).summable.tendsto_atTop_zero).const_mul
      (M₁ * C * ‖x‖)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htail (Metric.ball_mem_nhds 0 hε)] with N hN t ht
  have ht0 : 0 ≤ t := ha.trans ht.1
  have htR : t ≤ R := ht.2.trans (le_max_left b 0)
  have hexp_le : Real.exp (ω * t) ≤ C := by
    rcases le_total ω 0 with hω | hω
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 hω)).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω)).trans (le_max_right _ _)
  have hrem := (S.realOperator t - ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t).le_opNorm x
  have hnorm_rem := S₀.norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_growthBounds
    hgen hb₀ hb₁ N ht0
  have hdist :
      dist (S.realOperator t x) (∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) ≤
        (M₁ * C * ‖x‖) * ((M₀ * ‖H‖ * R) ^ N / (N.factorial : ℝ)) := by
    rw [dist_eq_norm]
    calc ‖S.realOperator t x - ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x‖
        = ‖(S.realOperator t - ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t) x‖ := by
          rw [sub_apply, sum_apply]
      _ ≤ ‖S.realOperator t - ∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t‖ * ‖x‖ := hrem
      _ ≤ (M₁ * (M₀ * ‖H‖ * t) ^ N / (N.factorial : ℝ) * Real.exp (ω * t)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hnorm_rem (norm_nonneg x)
      _ ≤ (M₁ * (M₀ * ‖H‖ * R) ^ N / (N.factorial : ℝ) * C) * ‖x‖ := by gcongr
      _ = (M₁ * C * ‖x‖) * ((M₀ * ‖H‖ * R) ^ N / (N.factorial : ℝ)) := by ring
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hN
  exact hdist.trans_lt hN

/-- Existence and Dyson–Phillips series representation for bounded perturbations: given a
strongly continuous semigroup `S₀` on a Banach space `X` with growth bound `(ω, M)` and any
`H : X →L[ℝ] X`, `(H : X →ₗ[ℝ] X) +ᵥ S₀.generator` generates a strongly continuous semigroup `S`
with growth bound `(ω + M * ‖H‖, M)` whose operators are the Dyson–Phillips series sums
`HasSum (fun n ↦ S₀.dysonPhillipsTerm H n t) (S.realOperator t)` for all `t : ℝ`. -/
theorem exists_stronglyContinuousSemigroup_hasSum_dysonPhillipsTerm
    (S₀ : StronglyContinuousSemigroup X) {ω M : ℝ} (hb : S₀.HasGrowthBound ω M) (H : X →L[ℝ] X) :
    ∃ S : StronglyContinuousSemigroup X,
      S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator ∧
        S.HasGrowthBound (ω + M * ‖H‖) M ∧
        ∀ t : ℝ, HasSum (fun n : ℕ ↦ S₀.dysonPhillipsTerm H n t) (S.realOperator t) := by
  obtain ⟨S, hgen, hgb⟩ := S₀.exists_generator_eq_vadd hb H
  exact ⟨S, hgen, hgb, fun t ↦ S₀.hasSum_dysonPhillipsTerm hgen t⟩

omit [CompleteSpace X] in
private theorem pow_comp_realOperator_of_comm {S₀ : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hcomm : ∀ s : ℝ, 0 ≤ s → H ∘L S₀.realOperator s = S₀.realOperator s ∘L H)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (H ^ n) ∘L S₀.realOperator s = S₀.realOperator s ∘L (H ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    calc (H ^ (n + 1)) ∘L S₀.realOperator s
        = (H ∘L H ^ n) ∘L S₀.realOperator s := by rw [pow_succ', ContinuousLinearMap.mul_def]
      _ = H ∘L ((H ^ n) ∘L S₀.realOperator s) := ContinuousLinearMap.comp_assoc _ _ _
      _ = H ∘L (S₀.realOperator s ∘L (H ^ n)) := by rw [ih]
      _ = (H ∘L S₀.realOperator s) ∘L (H ^ n) := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (S₀.realOperator s ∘L H) ∘L (H ^ n) := by rw [hcomm s hs]
      _ = S₀.realOperator s ∘L (H ∘L H ^ n) := ContinuousLinearMap.comp_assoc _ _ _
      _ = S₀.realOperator s ∘L (H ^ (n + 1)) := by
          rw [← ContinuousLinearMap.mul_def H (H ^ n), ← pow_succ']

/-- When `H` commutes with `S₀.realOperator s` at all nonnegative times `s ≥ 0`, every
Dyson–Phillips operator at `t ≥ 0` simplifies to `((t ^ n / n!) • H ^ n) ∘L S₀.realOperator t`. -/
theorem dysonPhillipsTerm_eq_of_commutesWith (S₀ : StronglyContinuousSemigroup X) (H : X →L[ℝ] X)
    (hcomm : ∀ s : ℝ, 0 ≤ s → H ∘L S₀.realOperator s = S₀.realOperator s ∘L H)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    S₀.dysonPhillipsTerm H n t = ((t ^ n / (n.factorial : ℝ)) • (H ^ n)) ∘L S₀.realOperator t := by
  induction n generalizing t with
  | zero => ext x; simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    ext x
    rw [S₀.dysonPhillipsTerm_succ_apply H n ht x]
    have hcongr : ∀ s ∈ Set.Ioc 0 t,
        S₀.realOperator (t - s) (H (S₀.dysonPhillipsTerm H n s x)) =
          ((s ^ n / (n.factorial : ℝ))) • ((H ^ (n + 1)) (S₀.realOperator t x)) := by
      intro s hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hcomm1 : S₀.realOperator (t - s) (H ((H ^ n) (S₀.realOperator s x))) =
          (H ^ (n + 1)) (S₀.realOperator (t - s) (S₀.realOperator s x)) := by
        have hstep : H ((H ^ n) (S₀.realOperator s x)) = (H ^ (n + 1)) (S₀.realOperator s x) := by
          simp [pow_succ']
        rw [hstep]
        exact (DFunLike.congr_fun (pow_comp_realOperator_of_comm hcomm (n + 1) hts) _).symm
      rw [ih hs.1.le, ContinuousLinearMap.comp_apply, smul_apply, map_smul, map_smul, hcomm1,
        ← S₀.realOperator_add_apply (t - s) s hts hs.1.le x, sub_add_cancel]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_smul_const, integral_div,
      setIntegral_pow_Ioc n ht]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [h1, h2]

/-- Closed-form Dyson–Phillips operators for a scalar shift perturbation `c • id`:
`S₀.dysonPhillipsTerm (c • id) n t = ((c * t) ^ n / n!) • S₀.realOperator t` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_smul_id (S₀ : StronglyContinuousSemigroup X) (c : ℝ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    S₀.dysonPhillipsTerm (c • ContinuousLinearMap.id ℝ X) n t =
      ((c * t) ^ n / (n.factorial : ℝ)) • S₀.realOperator t := by
  have hcomm : ∀ s : ℝ, 0 ≤ s →
      (c • ContinuousLinearMap.id ℝ X) ∘L S₀.realOperator s =
        S₀.realOperator s ∘L (c • ContinuousLinearMap.id ℝ X) := fun _ _ ↦ by ext x; simp
  rw [S₀.dysonPhillipsTerm_eq_of_commutesWith (c • ContinuousLinearMap.id ℝ X) hcomm n ht]
  ext x
  have hpow : (c • ContinuousLinearMap.id ℝ X) ^ n = (c ^ n) • ContinuousLinearMap.id ℝ X := by
    rw [smul_pow, ← ContinuousLinearMap.one_def, one_pow]
  rw [ContinuousLinearMap.comp_apply, smul_apply, smul_apply, hpow, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, mul_pow]
  congr 1; ring

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

/-- Hille–Phillips operator-norm truncation remainder bound for a contraction semigroup `S₀`. -/
theorem norm_realOperator_sub_sum_dysonPhillipsTerm_le
    (S₀ : ContractionSemigroup X) {S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.toStronglyContinuousSemigroup.generator)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t -
        ∑ k ∈ Finset.range (n + 1), S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H k t‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) :=
  StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_zero_one
    hgen S₀.hasGrowthBound n ht

/-- Hille–Phillips vector-norm truncation remainder bound for a contraction semigroup `S₀`,
multiplying by `‖x‖`. -/
theorem norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le
    (S₀ : ContractionSemigroup X) {S : StronglyContinuousSemigroup X} {H : X →L[ℝ] X}
    (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.toStronglyContinuousSemigroup.generator)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S.realOperator t x -
        ∑ k ∈ Finset.range (n + 1), S₀.toStronglyContinuousSemigroup.dysonPhillipsTerm H k t x‖ ≤
      ‖H‖ ^ (n + 1) * t ^ (n + 1) * Real.exp (t * ‖H‖) / ((n + 1).factorial : ℝ) * ‖x‖ :=
  StronglyContinuousSemigroup.norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_of_zero_one
    hgen S₀.hasGrowthBound n ht x

end TauCeti.Semigroups.ContractionSemigroup

end SeriesConvergence

/-! ### 3. Closed convex cone and closed submodule invariance -/

section ConeInvariance

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace MeasureTheory

/-- **Hahn–Banach Bochner-integral preservation for closed convex cones**: if `K : Set X` is closed,
convex, contains `0`, and is closed under positive real scalar multiplication, then for every
integrable `φ : Ω → X` taking values in `K` `μ`-almost everywhere, `(∫ s, φ s ∂μ) ∈ K`. -/
theorem mem_closed_convexCone_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : X) ∈ K)
    (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K) {φ : Ω → X}
    (hφ : Integrable φ μ) (hmem : ∀ᵐ s ∂μ, φ s ∈ K) : (∫ s, φ s ∂μ) ∈ K := by
  by_contra hnot
  obtain ⟨f, u, hfK, hu_int⟩ := geometric_hahn_banach_closed_point hKconv hKc hnot
  have hu_pos : 0 < u := by simpa only [map_zero] using hfK 0 hK0
  have hf_nonpos : ∀ w ∈ K, f w ≤ 0 := fun w hw ↦ by
    by_contra hfw; push Not at hfw
    have hscale := hfK (((|u| + 1) / f w) • w) (hKsmul _ (div_pos (by positivity) hfw) w hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw.ne'] at hscale
    linarith [le_abs_self u]
  have hint_le : (∫ s, f (φ s) ∂μ) ≤ 0 := by
    simpa only [Pi.zero_apply, integral_zero] using
      integral_mono_ae (f.integrable_comp hφ) (integrable_zero _ _ _)
        (hmem.mono fun s hs ↦ hf_nonpos (φ s) hs)
  rw [f.integral_comp_comm hφ] at hint_le; linarith

end MeasureTheory

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Closed convex cone invariance of every Dyson–Phillips term `S₀.dysonPhillipsTerm H n t`. -/
theorem dysonPhillipsTerm_mapsTo_closed_convexCone (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : X) ∈ K)
    (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K)
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) K K) (hH : MapsTo H K K)
    (n : ℕ) (t : ℝ) : MapsTo (S₀.dysonPhillipsTerm H n t) K K := by
  induction n generalizing t with
  | zero =>
    intro x hx; rcases le_or_gt 0 t with ht | ht
    · exact hS₀ t ht hx
    · simpa only [dysonPhillipsTerm_zero, S₀.realOperator_of_nonpos_apply ht.le] using hx
  | succ n ih =>
    intro x hx; rcases le_or_gt t 0 with ht | ht
    · simpa only [S₀.dysonPhillipsTerm_succ_of_nonpos H n ht, zero_apply] using hK0
    · rw [S₀.dysonPhillipsTerm_succ_apply H n ht.le x]
      refine mem_closed_convexCone_of_integrable hKc hKconv hK0 hKsmul
        (S₀.integrableOn_dysonPhillipsTerm_convolution H n t x).integrable ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hS₀ (t - s) (sub_nonneg.mpr hs.2) (hH (ih s hx))

/-- Closed convex cone invariance of the perturbed semigroup `S.realOperator t` for `0 ≤ t`. -/
theorem mapsTo_closed_convexCone_of_generator_eq_vadd {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    {K : Set X} (hKc : IsClosed K) (hKconv : Convex ℝ K) (hK0 : (0 : X) ∈ K)
    (hKsmul : ∀ r : ℝ, 0 < r → ∀ w ∈ K, r • w ∈ K)
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) K K) (hH : MapsTo H K K)
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (S.realOperator t) K K := by
  have hadd : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K := fun u hu v hv ↦ by
    have hmid := hKconv hu hv (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by positivity) (by positivity)
      (by norm_num)
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using
      hKsmul 2 zero_lt_two _ hmid
  have hsum_mem : ∀ x ∈ K, ∀ N : ℕ,
      (∑ k ∈ Finset.range N, S₀.dysonPhillipsTerm H k t x) ∈ K := fun x hx N ↦ by
    induction N with
    | zero => simpa using hK0
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact hadd _ ih _
        (S₀.dysonPhillipsTerm_mapsTo_closed_convexCone H hKc hKconv hK0 hKsmul hS₀ hH N t hx)
  exact fun x hx ↦ hKc.mem_of_tendsto
    (hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd hgen ht x).tendsto_sum_nat
    (Eventually.of_forall (hsum_mem x hx))

/-- Closed-subspace specialization of `dysonPhillipsTerm_mapsTo_closed_convexCone`. -/
theorem dysonPhillipsTerm_mapsTo_closed_submodule (S₀ : StronglyContinuousSemigroup X)
    (H : X →L[ℝ] X) {W : Submodule ℝ X} (hWc : IsClosed (W : Set X))
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) W W) (hH : MapsTo H W W)
    (n : ℕ) (t : ℝ) : MapsTo (S₀.dysonPhillipsTerm H n t) W W :=
  S₀.dysonPhillipsTerm_mapsTo_closed_convexCone H hWc W.convex W.zero_mem
    (fun r _ _ hw ↦ W.smul_mem r hw) hS₀ hH n t

/-- Closed-subspace specialization of `mapsTo_closed_convexCone_of_generator_eq_vadd`. -/
theorem mapsTo_closed_submodule_of_generator_eq_vadd {S₀ S : StronglyContinuousSemigroup X}
    {H : X →L[ℝ] X} (hgen : S.generator = (H : X →ₗ[ℝ] X) +ᵥ S₀.generator)
    {W : Submodule ℝ X} (hWc : IsClosed (W : Set X))
    (hS₀ : ∀ t : ℝ, 0 ≤ t → MapsTo (S₀.realOperator t) W W) (hH : MapsTo H W W)
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (S.realOperator t) W W :=
  mapsTo_closed_convexCone_of_generator_eq_vadd hgen hWc W.convex W.zero_mem
    (fun r _ _ hw ↦ W.smul_mem r hw) hS₀ hH ht

end TauCeti.Semigroups.StronglyContinuousSemigroup

end ConeInvariance

/-! ### 4. Bounded perturbations of `C₀`-groups and semigroup resolvent shifts -/

section GroupPerturbationAndResolventShift

private lemma neg_vadd_neg_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X →L[ℝ] X} {A : X →ₗ.[ℝ] X} :
    ((-H : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-A) = -((H : X →ₗ[ℝ] X) +ᵥ A) := by
  refine LinearPMap.ext rfl fun x hx hy ↦ ?_
  rw [LinearPMap.vadd_apply, LinearPMap.neg_apply, LinearPMap.neg_apply, LinearPMap.vadd_apply,
    ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply]; abel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-- **Bounded perturbation theorem for `C₀`-groups**: if `U` has two-sided growth bound `(ω, M)`
and `H : X →L[ℝ] X` is bounded, then `(H : X →ₗ[ℝ] X) +ᵥ U.generator` generates a `C₀`-group `V`
with two-sided growth bound `(ω + M * ‖H‖, M)`. -/
theorem exists_generator_eq_vadd (U : StronglyContinuousGroup X) {ω M : ℝ}
    (hb : U.HasGrowthBound ω M) (H : X →L[ℝ] X) :
    ∃ V : StronglyContinuousGroup X,
      V.generator = (H : X →ₗ[ℝ] X) +ᵥ U.generator ∧ V.HasGrowthBound (ω + M * ‖H‖) M := by
  obtain ⟨S₁, hS₁_gen, hS₁_b⟩ := U.toSemigroup.exists_generator_eq_vadd hb.toSemigroup H
  obtain ⟨S₂, hS₂_gen, hS₂_b⟩ :=
    U.reflect.toSemigroup.exists_generator_eq_vadd hb.reflect.toSemigroup (-H)
  rw [norm_neg] at hS₂_b
  have hneg : S₂.generator = -S₁.generator := by
    rw [hS₂_gen, ← U.reflect.generator_def, U.reflect_generator, U.generator_def,
      neg_vadd_neg_eq, hS₁_gen]
  have hST := StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg hneg
  have hTS := StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' hneg
  refine ⟨S₁.toGroupOfInverse S₂ hST hTS, ?_, hasGrowthBound_of_bound hb.one_le fun t ↦ ?_⟩
  · rw [generator_def, StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup, hS₁_gen,
      ← U.generator_def]
  · rcases le_or_gt 0 t with ht | ht
    · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonneg _ _ _ _ ht, abs_of_nonneg ht]
      exact hS₁_b.bound t ht
    · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonpos _ _ _ _ ht.le, abs_of_neg ht]
      exact hS₂_b.bound (-t) (by linarith)

/-- The unique `C₀`-group on `X` generated by `(H : X →ₗ[ℝ] X) +ᵥ U.generator`. -/
def perturb (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) : StronglyContinuousGroup X :=
  (U.exists_generator_eq_vadd U.existsGrowthBound.choose_spec.choose_spec H).choose

/-- The generator of `U.perturb H` is `(H : X →ₗ[ℝ] X) +ᵥ U.generator`. -/
@[simp]
theorem perturb_generator (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).generator = (H : X →ₗ[ℝ] X) +ᵥ U.generator :=
  (U.exists_generator_eq_vadd U.existsGrowthBound.choose_spec.choose_spec H).choose_spec.1

/-- The generator of `(U.perturb H).toSemigroup` is `(H : X →ₗ[ℝ] X) +ᵥ U.toSemigroup.generator`. -/
theorem perturb_toSemigroup_generator (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).toSemigroup.generator = (H : X →ₗ[ℝ] X) +ᵥ U.toSemigroup.generator := by
  rw [← (U.perturb H).generator_def, perturb_generator, U.generator_def]

/-- Bounded perturbation leaves the generator domain of a `C₀`-group unchanged. -/
@[simp]
theorem perturb_domain (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).domain = U.domain := by
  rw [← (U.perturb H).generator_domain, perturb_generator, LinearPMap.vadd_domain,
    U.generator_domain]

/-- Uniqueness characterization of `U.perturb H` from its generator. -/
theorem eq_perturb_of_generator_eq {U V : StronglyContinuousGroup X} {H : X →L[ℝ] X}
    (h : V.generator = (H : X →ₗ[ℝ] X) +ᵥ U.generator) : V = U.perturb H :=
  eq_of_generator_eq (h.trans (U.perturb_generator H).symm)

/-- Time reversal of `U.perturb H` is the perturbation of `U.reflect` by `-H`. -/
@[simp]
theorem perturb_reflect (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) :
    (U.perturb H).reflect = U.reflect.perturb (-H) :=
  eq_perturb_of_generator_eq (by
    rw [reflect_generator, perturb_generator, reflect_generator, neg_vadd_neg_eq])

/-- At `0 ≤ t`, `(U.perturb H) t` equals the Dyson–Phillips series of `(U.toSemigroup, H)`. -/
theorem perturb_apply_of_nonneg (U : StronglyContinuousGroup X) (H : X →L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) : (U.perturb H) t = ∑' n, U.toSemigroup.dysonPhillipsTerm H n t := by
  rw [← (U.perturb H).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.realOperator_eq_tsum_dysonPhillipsTerm
    (U.perturb_toSemigroup_generator H) ht

/-- At `t ≤ 0`, `(U.perturb H) t` equals the Dyson–Phillips series of `(U.reflect.toSemigroup, -H)`
at `-t`. -/
theorem perturb_apply_of_nonpos (U : StronglyContinuousGroup X) (H : X →L[ℝ] X)
    {t : ℝ} (ht : t ≤ 0) :
    (U.perturb H) t = ∑' n, U.reflect.toSemigroup.dysonPhillipsTerm (-H) n (-t) := by
  calc (U.perturb H) t = (U.perturb H).reflect (-t) := by rw [reflect_apply, neg_neg]
    _ = (U.reflect.perturb (-H)) (-t) := by rw [perturb_reflect]
    _ = ∑' n, U.reflect.toSemigroup.dysonPhillipsTerm (-H) n (-t) :=
        U.reflect.perturb_apply_of_nonneg (-H) (neg_nonneg.mpr ht)

/-- Explicit two-sided Dyson–Phillips series formula for `(U.perturb H) t` across all `t : ℝ`. -/
theorem perturb_def (U : StronglyContinuousGroup X) (H : X →L[ℝ] X) (t : ℝ) :
    (U.perturb H) t =
      if 0 ≤ t then ∑' n, U.toSemigroup.dysonPhillipsTerm H n t
      else ∑' n, U.reflect.toSemigroup.dysonPhillipsTerm (-H) n (-t) := by
  split_ifs with ht
  · exact U.perturb_apply_of_nonneg H ht
  · exact U.perturb_apply_of_nonpos H (not_le.mp ht).le

/-- Two-sided growth bound for `U.perturb H` from a two-sided growth bound `(ω, M)` of `U`. -/
theorem HasGrowthBound.perturb {U : StronglyContinuousGroup X} {ω M : ℝ}
    (hb : U.HasGrowthBound ω M) (H : X →L[ℝ] X) :
    (U.perturb H).HasGrowthBound (ω + M * ‖H‖) M := by
  obtain ⟨V, hVgen, hVb⟩ := U.exists_generator_eq_vadd hb H
  rwa [eq_perturb_of_generator_eq hVgen] at hVb

/-- If `‖U s‖ ≤ 1` for all `s : ℝ`, then `U.perturb H` has two-sided growth bound `(‖H‖, 1)`. -/
theorem perturb_hasGrowthBound_of_norm_le_one (U : StronglyContinuousGroup X)
    (H : X →L[ℝ] X) (hU : ∀ s : ℝ, ‖U s‖ ≤ 1) : (U.perturb H).HasGrowthBound ‖H‖ 1 := by
  simpa using ((U.hasGrowthBound_zero_one_iff.mpr hU).perturb H)

/-- Exponential operator-norm bound `‖(U.perturb H) t‖ ≤ exp (t * ‖H‖)` for `0 ≤ t` when
`‖U s‖ ≤ 1` for all `s : ℝ`. -/
theorem norm_perturb_le_exp_of_norm_le_one (U : StronglyContinuousGroup X)
    (H : X →L[ℝ] X) (hU : ∀ s : ℝ, ‖U s‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(U.perturb H) t‖ ≤ Real.exp (t * ‖H‖) := by
  simpa [abs_of_nonneg ht, mul_comm] using (U.perturb_hasGrowthBound_of_norm_le_one H hU).bound t

/-- Pointwise vector-norm bound `‖(U.perturb H) t x‖ ≤ exp (t * ‖H‖) * ‖x‖` for `0 ≤ t` when
`‖U s‖ ≤ 1` for all `s : ℝ`. -/
theorem norm_perturb_apply_le_exp_of_norm_le_one (U : StronglyContinuousGroup X)
    (H : X →L[ℝ] X) (hU : ∀ s : ℝ, ‖U s‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖(U.perturb H) t x‖ ≤ Real.exp (t * ‖H‖) * ‖x‖ :=
  (((U.perturb H) t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (U.norm_perturb_le_exp_of_norm_le_one H hU ht) (norm_nonneg x))

end TauCeti.Semigroups.StronglyContinuousGroup

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Generator resolvent shift identity for `S.expShift c` when `ω < lam + c`. -/
theorem generator_expShift_resolvent_eq (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (c : ℝ) {lam : ℝ} (hlam : ω < lam + c) :
    LinearPMap.resolvent (S.expShift c).generator lam =
      LinearPMap.resolvent S.generator (lam + c) := by
  rw [S.generator_expShift c]
  exact TauCeti.LinearPMap.resolvent_subScalar (S.mem_continuousResolventSet_generator hb hlam)

/-- Laplace-transform resolvent shift identity for `S.expShift c` when `ω' < lam` and
`ω < lam + c`. -/
theorem resolvent_expShift_eq (S : StronglyContinuousSemigroup X) {ω M ω' M' : ℝ}
    (hb : S.HasGrowthBound ω M) {c : ℝ} (hb' : (S.expShift c).HasGrowthBound ω' M')
    {lam : ℝ} (hlam' : ω' < lam) (hlam : ω < lam + c) :
    (S.expShift c).resolvent hb' lam hlam' = S.resolvent hb (lam + c) hlam := by
  rw [← (S.expShift c).generator_resolvent_eq hb' hlam', ← S.generator_resolvent_eq hb hlam]
  exact S.generator_expShift_resolvent_eq hb c hlam

/-- Totalized spectral-parameter resolvent shift identity for all `lam : ℝ`. -/
theorem resolventFun_expShift_eq (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (c lam : ℝ) :
    (S.expShift c).resolventFun (hb.expShift (lambda := c)) lam =
      S.resolventFun hb (lam + c) := by
  rcases lt_or_ge (ω - c) lam with hlt | hle
  · have hlt' : ω < lam + c := by linarith
    rw [(S.expShift c).resolventFun_of_lt _ hlt, S.resolventFun_of_lt hb hlt']
    exact S.resolvent_expShift_eq hb _ hlt hlt'
  · have hle' : lam + c ≤ ω := by linarith
    rw [(S.expShift c).resolventFun_of_le _ hle, S.resolventFun_of_le hb hle']

/-- Spectral-parameter resolvent shift identity for `resolventFun` under an arbitrary `hb'`. -/
theorem resolventFun_expShift_eq_of_lt (S : StronglyContinuousSemigroup X) {ω M ω' M' : ℝ}
    (hb : S.HasGrowthBound ω M) {c : ℝ} (hb' : (S.expShift c).HasGrowthBound ω' M')
    {lam : ℝ} (hlam' : ω' < lam) (hlam : ω < lam + c) :
    (S.expShift c).resolventFun hb' lam = S.resolventFun hb (lam + c) := by
  rw [(S.expShift c).resolventFun_of_lt hb' hlam', S.resolventFun_of_lt hb hlam]
  exact S.resolvent_expShift_eq hb hb' hlam' hlam

end TauCeti.Semigroups.StronglyContinuousSemigroup

end GroupPerturbationAndResolventShift

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

namespace OperatorSemigroup

private lemma id_realOperator_eq_id (r : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).realOperator r = ContinuousLinearMap.id ℝ ℝ := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

/-- Exact evaluation of the Dyson–Phillips terms on `ℝ` for `S₀ = StronglyContinuousSemigroup.id ℝ`
and `H = ContinuousLinearMap.id ℝ ℝ`: `S_n(t) x = (t ^ n / n!) * x` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_id_apply (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm (ContinuousLinearMap.id ℝ ℝ) n t x =
      t ^ n / (n.factorial : ℝ) * x := by
  induction n generalizing t with
  | zero => simp [id_realOperator_eq_id]
  | succ n ih =>
    rw [(StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm_succ_apply
      (ContinuousLinearMap.id ℝ ℝ) n ht x]
    have hcongr : ∫ s in Ioc 0 t,
        (StronglyContinuousSemigroup.id ℝ).realOperator (t - s)
          (ContinuousLinearMap.id ℝ ℝ
            ((StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm
              (ContinuousLinearMap.id ℝ ℝ) n s x)) =
      ∫ s in Ioc 0 t, (x / (n.factorial : ℝ)) * s ^ n :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [id_realOperator_eq_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
          ih hs.1.le]; ring
    rw [hcongr, integral_const_mul, setIntegral_pow_Ioc n ht,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv]; ring

/-- Operator-level exact Dyson–Phillips terms `(t ^ n / n!) • id` on `ℝ` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_id_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm (ContinuousLinearMap.id ℝ ℝ) n t =
      (t ^ n / (n.factorial : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp [dysonPhillipsTerm_id_apply n ht]

/-- Exact operator-norm attainment `‖S_n(t)‖ = t ^ n / n!` for `S₀ = id` and `H = id` on `ℝ` at
`0 ≤ t`, confirming sharpness of `ContractionSemigroup.norm_dysonPhillipsTerm_le`. -/
theorem norm_dysonPhillipsTerm_id (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm (ContinuousLinearMap.id ℝ ℝ) n t‖ =
      t ^ n / (n.factorial : ℝ) := by
  have hnn : 0 ≤ t ^ n / (n.factorial : ℝ) := by positivity
  rw [dysonPhillipsTerm_id_eq n ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn,
    ContinuousLinearMap.norm_id, mul_one]

/-- **Sharpness of the `‖x‖` factor in the vector-norm Dyson–Phillips remainder bound**: on `ℝ`,
for `S₀ = StronglyContinuousSemigroup.id ℝ` (`HasGrowthBound 0 1`), perturbation `H = id`, and
`S = StronglyContinuousSemigroup.ofBounded H` (`S.generator = H +ᵥ S₀.generator`), at `n = 0`,
`t = 1`, and `x = 2 : ℝ`, `‖S(1) x - S₀(1) x‖ = 2 * (e - 1)` strictly exceeds the unscaled bound
`‖H‖ ^ 1 * 1 ^ 1 * exp (1 * ‖H‖) / 1! = e`. -/
theorem not_norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_without_norm :
    let S₀ := StronglyContinuousSemigroup.id ℝ
    let H := ContinuousLinearMap.id ℝ ℝ
    let S := StronglyContinuousSemigroup.ofBounded H
    S₀.HasGrowthBound 0 1 ∧ S.generator = (H : ℝ →ₗ[ℝ] ℝ) +ᵥ S₀.generator ∧
      ¬ (‖S.realOperator 1 (2 : ℝ) -
            ∑ k ∈ Finset.range (0 + 1), S₀.dysonPhillipsTerm H k 1 (2 : ℝ)‖ ≤
          ‖H‖ ^ (0 + 1) * (1 : ℝ) ^ (0 + 1) * Real.exp (1 * ‖H‖) /
            ((0 + 1).factorial : ℝ)) := by
  dsimp only
  let S₀ := StronglyContinuousSemigroup.id ℝ
  let H := ContinuousLinearMap.id ℝ ℝ
  let S := StronglyContinuousSemigroup.ofBounded H
  have hgen : S.generator = (H : ℝ →ₗ[ℝ] ℝ) +ᵥ S₀.generator := by
    rw [StronglyContinuousSemigroup.ofBounded_generator,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    refine LinearPMap.ext rfl fun x _ _ ↦ ?_
    simp only [LinearPMap.vadd_apply, LinearPMap.zero_apply, add_zero]; rfl
  refine ⟨StronglyContinuousSemigroup.id_hasGrowthBound, hgen, ?_⟩
  have hS1 : S.realOperator 1 (2 : ℝ) = Real.exp 1 * 2 := by
    have hs1 := StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm_apply_of_generator_eq_vadd
      hgen (zero_le_one : (0 : ℝ) ≤ 1) (2 : ℝ)
    have hs2 : HasSum (fun k : ℕ ↦ S₀.dysonPhillipsTerm H k 1 (2 : ℝ)) (Real.exp 1 * 2) := by
      refine ((hasSum_pow_div_factorial 1).mul_right 2).congr_fun fun k ↦ ?_
      simpa only [S₀, H] using dysonPhillipsTerm_id_apply k zero_le_one (2 : ℝ)
    exact hs1.unique hs2
  have hsum0 : (∑ k ∈ Finset.range (0 + 1), S₀.dysonPhillipsTerm H k 1 (2 : ℝ)) = 2 := by
    simp [S₀, H, id_realOperator_eq_id]
  have hnormH : ‖H‖ = 1 := ContinuousLinearMap.norm_id
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [hS1, hsum0, hnormH, Real.norm_eq_abs, abs_of_pos (by linarith)]
  norm_num; linarith

/-- Scalar exponential witness for the Dyson–Phillips series on `ℝ`: perturbing the identity
semigroup by `c • id ℝ ℝ` yields `dysonPhillipsTerm n t x = ((c * t)^n / n!) * x`, summing to
`exp (c * t) * x` for `0 ≤ t`. -/
theorem dysonPhillipsTerm_id_smul_id_eq (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∀ n : ℕ, (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm
        (c • ContinuousLinearMap.id ℝ ℝ) n t x =
      ((c * t) ^ n / (n.factorial : ℝ)) * x) ∧
    HasSum
      (fun n : ℕ ↦ (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm
        (c • ContinuousLinearMap.id ℝ ℝ) n t x)
      (Real.exp (c * t) * x) := by
  have hterm : ∀ n : ℕ, (StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm
      (c • ContinuousLinearMap.id ℝ ℝ) n t x = ((c * t) ^ n / (n.factorial : ℝ)) * x := fun n ↦ by
    rw [(StronglyContinuousSemigroup.id ℝ).dysonPhillipsTerm_smul_id c n ht,
      smul_apply, id_realOperator_eq_id, ContinuousLinearMap.id_apply, smul_eq_mul]
  exact ⟨hterm, ((hasSum_pow_div_factorial (c * t)).mul_right x).congr_fun fun n ↦ hterm n⟩

private def diagExp2CLM (a b t : ℝ) : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
    ((Real.exp (a * t) • WithLp.fstL 2 ℝ ℝ ℝ).prod (Real.exp (b * t) • WithLp.sndL 2 ℝ ℝ ℝ))

@[simp]
private lemma diagExp2CLM_fst (a b t : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (diagExp2CLM a b t p).fst = Real.exp (a * t) * p.fst := by simp [diagExp2CLM]

@[simp]
private lemma diagExp2CLM_snd (a b t : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (diagExp2CLM a b t p).snd = Real.exp (b * t) * p.snd := by simp [diagExp2CLM]

private def diagExp2Semigroup (a b : ℝ) : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)) where
  toFun t := diagExp2CLM a b t
  map_zero' := by
    ext p : 1; apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    refine Prod.ext ?_ ?_ <;> simp [diagExp2CLM]
  map_add' s t := by
    ext p : 1; apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    refine Prod.ext ?_ ?_
    · change (diagExp2CLM a b (s + t : ℝ≥0) p).fst = (diagExp2CLM a b s (diagExp2CLM a b t p)).fst
      simp only [diagExp2CLM_fst, NNReal.coe_add, mul_add, Real.exp_add]; ring
    · change (diagExp2CLM a b (s + t : ℝ≥0) p).snd = (diagExp2CLM a b s (diagExp2CLM a b t p)).snd
      simp only [diagExp2CLM_snd, NNReal.coe_add, mul_add, Real.exp_add]; ring
  continuousAt_zero' p := by
    have hc : Continuous (fun t : ℝ≥0 ↦
        (Real.exp (a * (t : ℝ)) * p.fst, Real.exp (b * (t : ℝ)) * p.snd)) :=
      ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        continuous_const).prodMk
      ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        continuous_const)
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp hc).continuousAt

private lemma diagExp2Semigroup_realOperator (a b t : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    ((diagExp2Semigroup a b).realOperator t p).fst = Real.exp (a * max t 0) * p.fst ∧
    ((diagExp2Semigroup a b).realOperator t p).snd = Real.exp (b * max t 0) * p.snd := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  change (diagExp2CLM a b (t.toNNReal : ℝ) p).fst = _ ∧
    (diagExp2CLM a b (t.toNNReal : ℝ) p).snd = _
  simp [diagExp2CLM, Real.coe_toNNReal']

private def upperShift2CLM (c : ℝ) : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
    ((c • WithLp.sndL 2 ℝ ℝ ℝ).prod (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ))

@[simp]
private lemma upperShift2CLM_fst (c : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (upperShift2CLM c p).fst = c * p.snd := by simp [upperShift2CLM]

@[simp]
private lemma upperShift2CLM_snd (c : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (upperShift2CLM c p).snd = 0 := by simp [upperShift2CLM]

/-- Non-commuting nilpotent Dyson–Phillips witness on `WithLp 2 (ℝ × ℝ)`. -/
example {c : ℝ} (hc : c ≠ 0) :
    ∃ (S T : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)),
      B ∘L S.realOperator 1 ≠ S.realOperator 1 ∘L B ∧
      (∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, S.dysonPhillipsTerm B n t = 0) ∧
      T.generator = (B : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)) +ᵥ S.generator ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ p : WithLp 2 (ℝ × ℝ),
        ((S.dysonPhillipsTerm B 1 t p).fst = c * (Real.exp (-t) - Real.exp (-2 * t)) * p.snd) ∧
        (S.dysonPhillipsTerm B 1 t p).snd = 0) ∧
      (∀ {t : ℝ}, 0 ≤ t → T.realOperator t = S.realOperator t + S.dysonPhillipsTerm B 1 t) := by
  let S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)) := diagExp2Semigroup (-1) (-2)
  let B : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := upperShift2CLM c
  have hnoncomm : B ∘L S.realOperator 1 ≠ S.realOperator 1 ∘L B := by
    intro heq
    have hfst := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ p.fst)
      (DFunLike.congr_fun heq (WithLp.toLp 2 (0, 1)))
    simp only [ContinuousLinearMap.comp_apply, B, upperShift2CLM_fst] at hfst
    have hL : (S.realOperator 1 (WithLp.toLp 2 (0, 1))).snd = Real.exp (-2) := by
      simpa [S] using (diagExp2Semigroup_realOperator (-1) (-2) 1 (WithLp.toLp 2 (0, 1))).2
    have hR : (S.realOperator 1 (upperShift2CLM c (WithLp.toLp 2 (0, 1)))).fst =
        c * Real.exp (-1) := by
      simpa [S, mul_comm] using
        (diagExp2Semigroup_realOperator (-1) (-2) 1 (upperShift2CLM c (WithLp.toLp 2 (0, 1)))).1
    rw [hL, hR] at hfst
    exact (Real.exp_lt_exp.mpr (by norm_num)).ne (mul_left_cancel₀ hc hfst)
  have hsnd1 : ∀ (s : ℝ) (p : WithLp 2 (ℝ × ℝ)), (S.dysonPhillipsTerm B 1 s p).snd = 0 := by
    intro s p
    have hint1 : IntegrableOn (fun r ↦ S.realOperator (s - r) (B (S.realOperator r p)))
        (Set.Ioc 0 s) volume := by
      simpa [StronglyContinuousSemigroup.dysonPhillipsTerm_zero] using
        S.integrableOn_dysonPhillipsTerm_convolution B 0 s p
    change (WithLp.sndL 2 ℝ ℝ ℝ) (S.dysonPhillipsTerm B 1 s p) = 0
    rw [S.dysonPhillipsTerm_one_apply, ← (WithLp.sndL 2 ℝ ℝ ℝ).integral_comp_comm hint1]
    exact integral_eq_zero_of_ae (ae_of_all _ fun r ↦ by
      change (S.realOperator (s - r) (B (S.realOperator r p))).snd = 0
      rw [(diagExp2Semigroup_realOperator (-1) (-2) (s - r) _).2, upperShift2CLM_snd, mul_zero])
  have hge2 : ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, S.dysonPhillipsTerm B n t = 0 := by
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero =>
      intro t; ext p : 1; rw [S.dysonPhillipsTerm_succ_apply_eq_setIntegral]
      exact integral_eq_zero_of_ae (ae_of_all _ fun s ↦ by
        have hBs : B (S.dysonPhillipsTerm B 1 s p) = 0 := by
          apply (WithLp.equiv 2 (ℝ × ℝ)).injective
          refine Prod.ext ?_ (by simp [B])
          change (B (S.dysonPhillipsTerm B 1 s p)).fst = 0
          rw [upperShift2CLM_fst, hsnd1 s p, mul_zero]
        dsimp only [Pi.zero_apply]; rw [hBs, map_zero])
    | succ k ih =>
      intro t; ext p; rw [← add_assoc, S.dysonPhillipsTerm_succ_apply_eq_setIntegral]
      exact integral_eq_zero_of_ae (ae_of_all _ fun s ↦ by
        simp only [Pi.zero_apply, ih (by omega) s, zero_apply, map_zero])
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨T, hgen, _, hsum⟩ := S.exists_stronglyContinuousSemigroup_hasSum_dysonPhillipsTerm hb B
  refine ⟨S, T, B, hnoncomm, hge2, hgen, fun {t} ht p ↦ ⟨?_, hsnd1 t p⟩, fun {t} _ ↦ ?_⟩
  · have hint1 : IntegrableOn (fun s ↦ S.realOperator (t - s) (B (S.realOperator s p)))
        (Set.Ioc 0 t) volume := by
      simpa [StronglyContinuousSemigroup.dysonPhillipsTerm_zero] using
        S.integrableOn_dysonPhillipsTerm_convolution B 0 t p
    change (WithLp.fstL 2 ℝ ℝ ℝ) (S.dysonPhillipsTerm B 1 t p) = _
    rw [S.dysonPhillipsTerm_one_apply, ← (WithLp.fstL 2 ℝ ℝ ℝ).integral_comp_comm hint1]
    have hpt : ∀ s ∈ Set.Ioc 0 t,
        (WithLp.fstL 2 ℝ ℝ ℝ) (S.realOperator (t - s) (B (S.realOperator s p))) =
          (c * p.snd * Real.exp (-t)) * Real.exp (-s) := fun s hs ↦ by
      change (S.realOperator (t - s) (B (S.realOperator s p))).fst = _
      rw [(diagExp2Semigroup_realOperator (-1) (-2) (t - s) _).1, upperShift2CLM_fst,
        (diagExp2Semigroup_realOperator (-1) (-2) s p).2,
        max_eq_left (sub_nonneg.mpr hs.2), max_eq_left hs.1.le]
      have hexp : Real.exp (-1 * (t - s)) * Real.exp (-2 * s) = Real.exp (-t) * Real.exp (-s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-1 * (t - s)) * (c * (Real.exp (-2 * s) * p.snd))
          = c * p.snd * (Real.exp (-1 * (t - s)) * Real.exp (-2 * s)) := by ring
        _ = (c * p.snd * Real.exp (-t)) * Real.exp (-s) := by rw [hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_neg (f := Real.exp),
      integral_exp, neg_zero, Real.exp_zero]
    have hexp : Real.exp (-t) * (1 - Real.exp (-t)) = Real.exp (-t) - Real.exp (-2 * t) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    calc (c * p.snd * Real.exp (-t)) * (1 - Real.exp (-t))
        = c * p.snd * (Real.exp (-t) * (1 - Real.exp (-t))) := by ring
      _ = c * (Real.exp (-t) - Real.exp (-2 * t)) * p.snd := by rw [hexp]; ring
  · rw [← (hsum t).tsum_eq, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      exact hge2 n (by simp only [Finset.mem_range, not_lt] at hn; exact hn) t

end OperatorSemigroup

