module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Taylor Expansions of Semigroup Orbits, Positivity Comparison, and Conical-Supremum Extensions

This module establishes three foundational Layer 3 pillars for strongly continuous operator
semigroups (`StronglyContinuousSemigroup`) on real Banach spaces and positive operator extensions
on function spaces:

1. **Iterated generator powers and Taylor's theorem with Bochner integral remainder**:
   `StronglyContinuousSemigroup.generatorPow` applies the infinitesimal generator `n` times on
   the iterated domain `S.generator.domainPow n`, commutes with every `S.realOperator t`, and
   yields the vector-valued Taylor formula with integral remainder
   `S(t) x = ∑ k, (t^k / k!) • A^k x + (n!)⁻¹ • ∫₀ᵗ (t - s)^n S(s) A^{n+1} x ds`,
   together with its order-2 specialization and scalar functional evaluation bounds (including the
   Lagrange remainder form).
2. **Pointwise comparison for positive semigroups with generator bounded below**:
   For `eval : α → X →L[ℝ] ℝ` making `S` positive (`IsPosSemigroup eval S`) with generator
   bounded below by `q : α → ℝ` (`IsGeneratorBoundedBelow eval S q`), differentiating
   `s ↦ exp (-s * q z) * eval z (S(s) x)` on `S.domain` and extending via Cesàro averages gives
   `exp ((t₁ - t₀) * q z) * eval z (S(t₀) x) ≤ eval z (S(t₁) x)` (`0 ≤ t₀ ≤ t₁`).
3. **Conical-supremum extensions of positive operators**:
   `conicalSup A D S f x` extends an operator `A` from `D ∩ S` to an `EReal`-valued monotone,
   positively homogeneous, superadditive (and additive on nonnegative functions under lattice/cone
   closure) envelope, lifts the exponential comparison bound to `conicalSup` of semigroup
   operators, and extends integral representations via monotone convergence on natural cones
   (`IsNaturalCone D S`).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.generatorPow`:
  iterated application of the infinitesimal generator on `S.generator.domainPow n`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_taylor_add_integral`:
  Taylor's theorem with Bochner integral remainder for `C₀`-semigroup orbits.
* `StronglyContinuousSemigroup.realOperator_sub_self_sub_smul_generator_eq_integral`,
  `eval_realOperator_sub_self_sub_smul_generator_eq_integral`,
  `abs_eval_realOperator_sub_self_sub_smul_generator_le`,
  `exists_eval_realOperator_sub_self_sub_smul_generator_eq`:
  order-2 remainder formula, scalar functional evaluation, uniform remainder bound, and Lagrange
  mean-value representation.
* `TauCeti.Semigroups.IsPosEval`, `TauCeti.Semigroups.IsPosSemigroup`,
  `TauCeti.Semigroups.IsGeneratorBoundedBelow`:
  positivity and generator lower-bound predicates relative to an evaluation family.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.exp_mul_eval_le_eval_of_mem_domain`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.exp_mul_eval_le_eval`:
  integrated exponential comparison for positive `C₀`-semigroups with lower-bounded generators.
* `TauCeti.Semigroups.IsCone`, `TauCeti.Semigroups.conicalSup`,
  `TauCeti.Semigroups.conicalSupDomain`, `TauCeti.Semigroups.IsNaturalCone`:
  function cones, conical-supremum extension, its finiteness domain, and natural cones.
* `TauCeti.Semigroups.conicalSup_realOperator_le_exp_mul`,
  `TauCeti.Semigroups.conicalSup_eq_lintegral_of_naturalCone`:
  integrated comparison lifted to conical-supremum extensions and Lebesgue integral extension on
  natural cones.

## References

* Sajjad Lakzian, *Ricci curvature of semigroup walks on graphs and generator representations*,
  arXiv:2610.40301 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

namespace TauCeti.Semigroups

/-! ### 1. Iterated Generator Application and Taylor's Theorem with Integral Remainder -/

section GeneratorPow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- Apply the infinitesimal generator of `S` recursively `n` times to a vector
`x ∈ S.generator.domainPow n`. -/
def generatorPow (S : StronglyContinuousSemigroup X) :
    ∀ (n : ℕ) (x : X), x ∈ S.generator.domainPow n → X
  | 0, x, _ => x
  | n + 1, x, hx =>
      S.generatorPow n (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩)
        (LinearPMap.apply_mem_domainPow hx)

@[simp]
theorem generatorPow_zero (S : StronglyContinuousSemigroup X) (x : X)
    (hx : x ∈ S.generator.domainPow 0) :
    S.generatorPow 0 x hx = x := by
  rw [generatorPow]

@[simp]
theorem generatorPow_one (S : StronglyContinuousSemigroup X) (x : X)
    (hx : x ∈ S.generator.domainPow 1) :
    S.generatorPow 1 x hx =
      S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 0 hx⟩ := by
  rw [generatorPow, generatorPow_zero]

theorem generatorPow_succ (S : StronglyContinuousSemigroup X) (n : ℕ) (x : X)
    (hx : x ∈ S.generator.domainPow (n + 1)) :
    S.generatorPow (n + 1) x hx =
      S.generatorPow n (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩)
        (LinearPMap.apply_mem_domainPow hx) := by
  rw [generatorPow]

/-- Proof irrelevance for the iterated-domain membership argument of `generatorPow`. -/
theorem generatorPow_congr_mem (S : StronglyContinuousSemigroup X) {n : ℕ} {x : X}
    (hx₁ hx₂ : x ∈ S.generator.domainPow n) :
    S.generatorPow n x hx₁ = S.generatorPow n x hx₂ := rfl

/-- Congruence of `generatorPow` in both the vector and its iterated-domain proof. -/
theorem generatorPow_congr (S : StronglyContinuousSemigroup X) {n : ℕ} {x y : X} (hxy : x = y)
    {hx : x ∈ S.generator.domainPow n} {hy : y ∈ S.generator.domainPow n} :
    S.generatorPow n x hx = S.generatorPow n y hy := by
  subst hxy
  rfl

/-- Applying `S.generator` on the outside commutes with `S.generatorPow`:
`A^{n+1} x = A (A^n x)` for `x ∈ D(A^{n+1})`. -/
theorem generatorPow_succ_eq_generator (S : StronglyContinuousSemigroup X) (n : ℕ) (x : X)
    (hx : x ∈ S.generator.domainPow (n + 1)) :
    ∃ hmem : S.generatorPow n x (S.generator.domainPow_antitone (Nat.le_succ n) hx) ∈
        S.generator.domain,
      S.generatorPow (n + 1) x hx =
        S.generator ⟨S.generatorPow n x (S.generator.domainPow_antitone (Nat.le_succ n) hx),
          hmem⟩ := by
  induction n generalizing x with
  | zero =>
      refine ⟨LinearPMap.domainPow_succ_le_domain S.generator 0 hx, ?_⟩
      rw [generatorPow_one]
      exact congrArg S.generator (Subtype.ext rfl)
  | succ n ih =>
      obtain ⟨hmem, heq⟩ := ih _ (LinearPMap.apply_mem_domainPow hx)
      refine ⟨hmem, ?_⟩
      simpa only [generatorPow_succ] using heq

/-- Every vector in `D(A^{m + n})` has `A^m x ∈ D(A^n)`. -/
theorem generatorPow_mem_domainPow (S : StronglyContinuousSemigroup X) (m n : ℕ) (x : X)
    (hx : x ∈ S.generator.domainPow (m + n)) :
    S.generatorPow m x (S.generator.domainPow_antitone (Nat.le_add_right m n) hx) ∈
      S.generator.domainPow n := by
  induction m generalizing x with
  | zero =>
      simpa [generatorPow_zero] using hx
  | succ m ih =>
      have hx' : x ∈ S.generator.domainPow ((m + n) + 1) := by
        simpa [Nat.succ_add] using hx
      have hAx :
          S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator (m + n) hx'⟩ ∈
            S.generator.domainPow (m + n) :=
        LinearPMap.apply_mem_domainPow hx'
      simpa [generatorPow_succ] using ih _ hAx

private theorem generatorPow_cast {m k : ℕ} (h : m = k) (S : StronglyContinuousSemigroup X)
    (x : X) (hx : x ∈ S.generator.domainPow m) :
    S.generatorPow m x hx = S.generatorPow k x (h ▸ hx) := by
  subst h
  rfl

/-- Semigroup law for iterated generator powers: `A^{m + n} x = A^n (A^m x)`. -/
theorem generatorPow_add (S : StronglyContinuousSemigroup X) (m n : ℕ) (x : X)
    (hx : x ∈ S.generator.domainPow (m + n)) :
    S.generatorPow (m + n) x hx =
      S.generatorPow n
        (S.generatorPow m x (S.generator.domainPow_antitone (Nat.le_add_right m n) hx))
        (S.generatorPow_mem_domainPow m n x hx) := by
  induction m generalizing x with
  | zero =>
      simp [generatorPow_zero]
  | succ m ih =>
      have hx' : x ∈ S.generator.domainPow ((m + n) + 1) := by
        simpa [Nat.succ_add] using hx
      have hAx :
          S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator (m + n) hx'⟩ ∈
            S.generator.domainPow (m + n) :=
        LinearPMap.apply_mem_domainPow hx'
      calc S.generatorPow (m + 1 + n) x hx
          = S.generatorPow ((m + n) + 1) x hx' :=
            generatorPow_cast (Nat.succ_add m n) S x hx
        _ = S.generatorPow (m + n)
              (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator (m + n) hx'⟩)
              hAx := S.generatorPow_succ (m + n) x hx'
        _ = S.generatorPow n
              (S.generatorPow m
                (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator (m + n) hx'⟩)
                (S.generator.domainPow_antitone (Nat.le_add_right m n) hAx))
              (S.generatorPow_mem_domainPow m n _ hAx) := ih _ hAx
        _ = S.generatorPow n
              (S.generatorPow (m + 1) x
                (S.generator.domainPow_antitone (Nat.le_add_right (m + 1) n) hx))
              (S.generatorPow_mem_domainPow (m + 1) n x hx) :=
            S.generatorPow_congr (by rw [generatorPow_succ])

/-- Every semigroup operator `S.realOperator t` commutes with `generatorPow n`. -/
@[simp]
theorem generatorPow_realOperator_comm (S : StronglyContinuousSemigroup X) (t : ℝ) (n : ℕ)
    (x : X) (hx : x ∈ S.generator.domainPow n) :
    S.realOperator t (S.generatorPow n x hx) =
      S.generatorPow n (S.realOperator t x) (S.realOperator_mem_domainPow hx) := by
  induction n generalizing x with
  | zero => simp [generatorPow_zero]
  | succ n ih =>
      have hxd : x ∈ S.domain := by
        rw [← S.generator_domain]
        exact LinearPMap.domainPow_succ_le_domain S.generator n hx
      have hcomm : S.realOperator t (S.generator ⟨x, by rwa [S.generator_domain]⟩) =
          S.generator ⟨S.realOperator t x, by
            rw [S.generator_domain]
            exact S.realOperator_mem_domain hxd⟩ :=
        (S.realOperator_generator_map ⟨x, hxd⟩).symm
      rw [generatorPow_succ, generatorPow_succ, ih]
      exact S.generatorPow_congr hcomm

/-- `generatorPow n` is additive in the vector argument. -/
theorem generatorPow_add_vec (S : StronglyContinuousSemigroup X) (n : ℕ) (x y : X)
    (hx : x ∈ S.generator.domainPow n) (hy : y ∈ S.generator.domainPow n) :
    S.generatorPow n (x + y) ((S.generator.domainPow n).add_mem hx hy) =
      S.generatorPow n x hx + S.generatorPow n y hy := by
  induction n generalizing x y with
  | zero => simp [generatorPow_zero]
  | succ n ih =>
      rw [generatorPow_succ, generatorPow_succ, generatorPow_succ, ← ih]
      refine S.generatorPow_congr ?_
      change S.generator (⟨x, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩ +
        ⟨y, LinearPMap.domainPow_succ_le_domain S.generator n hy⟩) = _
      exact S.generator.map_add _ _

/-- `generatorPow n` is `ℝ`-homogeneous in the vector argument. -/
theorem generatorPow_smul_vec (S : StronglyContinuousSemigroup X) (n : ℕ) (c : ℝ) (x : X)
    (hx : x ∈ S.generator.domainPow n) :
    S.generatorPow n (c • x) ((S.generator.domainPow n).smul_mem c hx) =
      c • S.generatorPow n x hx := by
  induction n generalizing x with
  | zero => simp [generatorPow_zero]
  | succ n ih =>
      rw [generatorPow_succ, generatorPow_succ, ← ih]
      refine S.generatorPow_congr ?_
      change S.generator (c • ⟨x, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩) = _
      exact S.generator.map_smul c _

end StronglyContinuousSemigroup

end GeneratorPow

section TaylorTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

private lemma hasDerivAt_const_sub (t s : ℝ) : HasDerivAt (fun w : ℝ ↦ t - w) (-1) s := by
  have h : HasDerivAt (fun w : ℝ ↦ t - w) (0 - 1) s :=
    HasDerivAt.sub (hasDerivAt_const s t) (hasDerivAt_id s)
  simpa only [zero_sub] using h

private lemma hasDerivWithinAt_realOperator_generatorPow (S : StronglyContinuousSemigroup X)
    (n : ℕ) {x : X} (hx : x ∈ S.generator.domainPow (n + 1)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt
      (fun u : ℝ ↦ S.realOperator u
        (S.generatorPow n x (S.generator.domainPow_antitone (Nat.le_succ n) hx)))
      (S.realOperator s (S.generatorPow (n + 1) x hx)) (Set.Ici 0) s := by
  have hx' := S.generator.domainPow_antitone (Nat.le_succ n) hx
  obtain ⟨hmem, heq⟩ := S.generatorPow_succ_eq_generator n x hx
  have hmem' : S.generatorPow n x hx' ∈ S.domain := by rwa [← S.generator_domain]
  have hder := S.realOperator_hasDerivWithinAt_Ici ⟨S.generatorPow n x hx', hmem'⟩ hs
  rw [S.realOperator_generator_map ⟨S.generatorPow n x hx', hmem'⟩] at hder
  simpa only [← heq] using hder

private lemma taylor_step_integral (S : StronglyContinuousSemigroup X) (n : ℕ)
    {x : X} (hx : x ∈ S.generator.domainPow (n + 2)) {t : ℝ} (ht : 0 ≤ t) :
    ((n.factorial : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ n) •
        S.realOperator s
          (S.generatorPow (n + 1) x (S.generator.domainPow_antitone (Nat.le_succ (n + 1)) hx))) =
      ((t ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          S.generatorPow (n + 1) x (S.generator.domainPow_antitone (Nat.le_succ (n + 1)) hx)) +
        (((n + 1).factorial : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) •
          S.realOperator s (S.generatorPow (n + 2) x hx)) := by
  let y : X := S.generatorPow (n + 1) x (S.generator.domainPow_antitone (Nat.le_succ (n + 1)) hx)
  let z : X := S.generatorPow (n + 2) x hx
  let u : ℝ → ℝ := fun s ↦ -((t - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
  let u' : ℝ → ℝ := fun s ↦ (t - s) ^ n
  let v : ℝ → X := fun s ↦ S.realOperator s y
  let v' : ℝ → X := fun s ↦ S.realOperator s z
  have hu : ContinuousOn u [[0, t]] :=
    ((continuous_const.sub continuous_id).pow (n + 1) |>.div_const _).neg.continuousOn
  have hv : ContinuousOn v [[0, t]] :=
    (S.continuous_realOperator_apply y).continuousOn
  have huu' : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivWithinAt u (u' s) (Ioi s) s := by
    intro s _
    have hts := hasDerivAt_const_sub t s
    have hpow : HasDerivAt (fun w : ℝ ↦ (t - w) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (t - s) ^ n * (-1)) s :=
      (hasDerivAt_pow (n + 1) (t - s)).comp s hts
    have hneg := (hpow.div_const ((n + 1 : ℕ) : ℝ)).neg
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hval : -(((n + 1 : ℕ) : ℝ) * (t - s) ^ n * (-1) / ((n + 1 : ℕ) : ℝ)) = u' s := by
      dsimp [u']
      field_simp [hne]
    rw [hval] at hneg
    exact hneg.hasDerivWithinAt
  have hvv' : ∀ s ∈ Ioo (min 0 t) (max 0 t), HasDerivWithinAt v (v' s) (Ioi s) s := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rw [min_eq_left ht] at hs
      exact hs.1.le
    have hspos : 0 < s := by
      rw [min_eq_left ht] at hs
      exact hs.1
    have hder := S.hasDerivWithinAt_realOperator_generatorPow (n + 1) hx hs0
    have hderAt := hder.hasDerivAt (Ici_mem_nhds hspos)
    exact hderAt.hasDerivWithinAt
  have hu'int : IntervalIntegrable u' volume 0 t :=
    ((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 t
  have hv'int : IntervalIntegrable v' volume 0 t :=
    (S.continuous_realOperator_apply z).intervalIntegrable 0 t
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDeriv_right
    hu hv huu' hvv' hu'int hv'int
  have hEq : ∫ s in (0 : ℝ)..t, u' s • v s =
      u t • v t - u 0 • v 0 - ∫ s in (0 : ℝ)..t, u s • v' s := by
    have hibp' : (∫ s in (0 : ℝ)..t, u s • v' s) + (∫ s in (0 : ℝ)..t, u' s • v s) =
        u t • v t - u 0 • v 0 := by
      rw [hibp]
      abel
    exact eq_sub_of_add_eq' hibp'
  have hut : u t = 0 := by simp [u]
  have hu0 : u 0 = -(t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by simp [u]
  have hv0 : v 0 = y := S.realOperator_zero_apply y
  have hsub_u : -∫ s in (0 : ℝ)..t, u s • v' s =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) • v' s := by
    have hu_eq : ∀ s : ℝ,
        u s • v' s = -(((n + 1 : ℕ) : ℝ)⁻¹ • (((t - s) ^ (n + 1)) • v' s)) := by
      intro s
      dsimp [u]
      rw [neg_smul, smul_smul]
      congr 2
      ring
    simp_rw [hu_eq, intervalIntegral.integral_neg, neg_neg]
    rw [intervalIntegral.integral_smul]
  have hmain : ∫ s in (0 : ℝ)..t, ((t - s) ^ n) • v s =
      (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y +
        ((n + 1 : ℕ) : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) • v' s := by
    calc ∫ s in (0 : ℝ)..t, ((t - s) ^ n) • v s
        = ∫ s in (0 : ℝ)..t, u' s • v s := rfl
      _ = u t • v t - u 0 • v 0 - ∫ s in (0 : ℝ)..t, u s • v' s := hEq
      _ = (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y + (-∫ s in (0 : ℝ)..t, u s • v' s) := by
          rw [hut, zero_smul, zero_sub, hu0, hv0, neg_smul, neg_neg, sub_eq_add_neg]
      _ = (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y +
            ((n + 1 : ℕ) : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) • v' s := by
          rw [hsub_u]
  have hfac : (n.factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹ =
      (((n + 1).factorial : ℕ) : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
  calc ((n.factorial : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ n) • v s)
      = (n.factorial : ℝ)⁻¹ • ((t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) • y +
          ((n + 1 : ℕ) : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) • v' s) := by
        rw [hmain]
    _ = ((n.factorial : ℝ)⁻¹ * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) • y +
          ((n.factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹) •
            ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) • v' s := by
        rw [smul_add, smul_smul, smul_smul]
    _ = (t ^ (n + 1) / ((n + 1).factorial : ℝ)) • y +
          (((n + 1).factorial : ℝ)⁻¹ •
            ∫ s in (0 : ℝ)..t, ((t - s) ^ (n + 1)) • v' s) := by
        congr 1
        · congr 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp
        · rw [hfac]

/-- **Taylor's theorem with Bochner integral remainder for `C₀`-semigroups.**
For any `x ∈ D(A^{n + 1})` and `t ≥ 0`,
`S(t) x = ∑ k, (t^k / k!) • A^k x + (n!)⁻¹ • ∫₀ᵗ (t - s)^n S(s) A^{n+1} x ds`. -/
theorem realOperator_eq_taylor_add_integral (S : StronglyContinuousSemigroup X) (n : ℕ)
    {x : X} (hx : x ∈ S.generator.domainPow (n + 1)) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x =
      (∑ k : Fin (n + 1), (t ^ k.val / (k.val.factorial : ℝ)) •
        S.generatorPow k.val x (S.generator.domainPow_antitone (Nat.le_of_lt k.isLt) hx)) +
      ((n.factorial : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ((t - s) ^ n) •
        S.realOperator s (S.generatorPow (n + 1) x hx)) := by
  induction n with
  | zero =>
      simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul, inv_one,
        Fin.val_eq_zero, div_one, generatorPow_zero]
      have hsum : (∑ _ : Fin 1, x) = x := by simp
      have hzint : IntervalIntegrable (fun s : ℝ ↦ S.realOperator s (S.generatorPow 1 x hx))
          volume 0 t :=
        (S.continuous_realOperator_apply _).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
        ((S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self)
        (fun s hs ↦ (S.hasDerivWithinAt_realOperator_generatorPow 0 hx hs.1.le).mono
          (fun u (hu : s < u) ↦ (hs.1.le.trans hu.le : (0 : ℝ) ≤ u)))
        hzint
      rw [hsum, hftc, S.realOperator_zero_apply]
      abel
  | succ n ih =>
      have hx' : x ∈ S.generator.domainPow (n + 1) :=
        S.generator.domainPow_antitone (Nat.le_succ (n + 1)) hx
      rw [ih hx', S.taylor_step_integral n hx ht, ← add_assoc]
      congr 1
      symm
      rw [Fin.sum_univ_castSucc]
      rfl

/-- **Order-2 Taylor remainder formula for `C₀`-semigroups.**
For `x ∈ D(A^2)` and `t ≥ 0`,
`S(t) x - x - t • A x = ∫₀ᵗ (t - s) • S(s) (A^2 x) ds`. -/
theorem realOperator_sub_self_sub_smul_generator_eq_integral (S : StronglyContinuousSemigroup X)
    {x : X} (hx : x ∈ S.generator.domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t x - x - t •
        S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 1 hx⟩ =
      ∫ s in (0 : ℝ)..t, (t - s) • S.realOperator s (S.generatorPow 2 x hx) := by
  have h := S.realOperator_eq_taylor_add_integral 1 hx ht
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    generatorPow_zero, Fin.val_one, pow_one, Nat.factorial_one, generatorPow_one, inv_one] at h
  rw [h]
  abel

/-- Scalar evaluation of the order-2 Taylor remainder against a continuous linear functional
`ℓ : X →L[ℝ] ℝ`. -/
theorem eval_realOperator_sub_self_sub_smul_generator_eq_integral
    (S : StronglyContinuousSemigroup X) (ℓ : X →L[ℝ] ℝ)
    {x : X} (hx : x ∈ S.generator.domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    ℓ (S.realOperator t x - x - t •
        S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 1 hx⟩) =
      ∫ s in (0 : ℝ)..t, (t - s) * ℓ (S.realOperator s (S.generatorPow 2 x hx)) := by
  rw [S.realOperator_sub_self_sub_smul_generator_eq_integral hx ht]
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) • S.realOperator s (S.generatorPow 2 x hx)) volume 0 t :=
    ((continuous_const.sub continuous_id).smul
      (S.continuous_realOperator_apply _)).intervalIntegrable 0 t
  rw [← ℓ.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Quantitative order-2 remainder bound under a uniform bound `M` on `|ℓ (S(s) A^2 x)|` for
`s ∈ [0, t]`. -/
theorem abs_eval_realOperator_sub_self_sub_smul_generator_le
    (S : StronglyContinuousSemigroup X) (ℓ : X →L[ℝ] ℝ)
    {x : X} (hx : x ∈ S.generator.domainPow 2) {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, |ℓ (S.realOperator s (S.generatorPow 2 x hx))| ≤ M) :
    |ℓ (S.realOperator t x - x - t •
        S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 1 hx⟩)| ≤
      (t ^ 2 / 2) * M := by
  rw [S.eval_realOperator_sub_self_sub_smul_generator_eq_integral ℓ hx ht]
  have hf : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) * ℓ (S.realOperator s (S.generatorPow 2 x hx))) volume 0 t :=
    ((continuous_const.sub continuous_id).mul
      (ℓ.continuous.comp (S.continuous_realOperator_apply _))).intervalIntegrable 0 t
  have hg : IntervalIntegrable (fun s : ℝ ↦ (t - s) * M) volume 0 t :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 t
  have hle : |∫ s in (0 : ℝ)..t, (t - s) * ℓ (S.realOperator s (S.generatorPow 2 x hx))| ≤
      ∫ s in (0 : ℝ)..t, ‖(t - s) * ℓ (S.realOperator s (S.generatorPow 2 x hx))‖ := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun s : ℝ ↦ (t - s) * ℓ (S.realOperator s (S.generatorPow 2 x hx))) ht
  have hint_le : ∫ s in (0 : ℝ)..t,
      ‖(t - s) * ℓ (S.realOperator s (S.generatorPow 2 x hx))‖ ≤
      ∫ s in (0 : ℝ)..t, (t - s) * M :=
    intervalIntegral.integral_mono_on ht hf.norm hg fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hM s hs) (sub_nonneg.mpr hs.2)
  have hval : ∫ s in (0 : ℝ)..t, (t - s) * M = (t ^ 2 / 2) * M := by
    rw [intervalIntegral.integral_mul_const]
    have hint_ts : ∫ s in (0 : ℝ)..t, (t - s) = t ^ 2 / 2 := by
      have hderiv :
          ∀ s ∈ uIcc 0 t, HasDerivAt (fun w : ℝ ↦ -(t - w) ^ 2 / 2) (t - s) s := by
        intro s _
        have h1 := hasDerivAt_const_sub t s
        have h2 :
            HasDerivAt (fun w : ℝ ↦ (t - w) ^ 2) ((2 : ℝ) * (t - s) ^ (2 - 1) * (-1)) s :=
          (hasDerivAt_pow 2 (t - s)).comp s h1
        have h3 : HasDerivAt (fun w : ℝ ↦ -(t - w) ^ 2 / 2)
            (-((2 : ℝ) * (t - s) ^ (2 - 1) * (-1)) / 2) s := by
          simpa using (h2.neg).div_const 2
        have hval : -((2 : ℝ) * (t - s) ^ (2 - 1) * (-1)) / 2 = t - s := by ring
        rwa [hval] at h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable 0 t)]
      ring
    rw [hint_ts]
  exact (hle.trans hint_le).trans_eq hval

/-- **Lagrange form of the order-2 Taylor remainder for scalar evaluations of a `C₀`-semigroup.**
For `x ∈ D(A^2)`, `ℓ : X →L[ℝ] ℝ`, and `0 < t`, there exists `τ ∈ (0, t)` such that
`ℓ (S(t) x - x - t • A x) = (t^2 / 2) * ℓ (S(τ) A^2 x)`. -/
theorem exists_eval_realOperator_sub_self_sub_smul_generator_eq
    (S : StronglyContinuousSemigroup X) (ℓ : X →L[ℝ] ℝ)
    {x : X} (hx : x ∈ S.generator.domainPow 2) {t : ℝ} (ht : 0 < t) :
    ∃ τ ∈ Ioo 0 t,
      ℓ (S.realOperator t x - x - t •
          S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 1 hx⟩) =
        (t ^ 2 / 2) * ℓ (S.realOperator τ (S.generatorPow 2 x hx)) := by
  let φ : ℝ → ℝ := fun s ↦ ℓ (S.realOperator s x)
  let φ' : ℝ → ℝ := fun s ↦ ℓ (S.realOperator s
    (S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 1 hx⟩))
  let φ'' : ℝ → ℝ := fun s ↦ ℓ (S.realOperator s (S.generatorPow 2 x hx))
  have hx1 : x ∈ S.generator.domainPow 1 :=
    S.generator.domainPow_antitone (by decide : 1 ≤ 2) hx
  let F : ℝ → ℝ := fun s ↦ φ s - φ 0 - s * φ' 0
  let F' : ℝ → ℝ := fun s ↦ φ' s - φ' 0
  let G : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  let G' : ℝ → ℝ := fun s ↦ s
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    have hφc : Continuous φ := ℓ.continuous.comp (S.continuous_realOperator_apply x)
    exact ((hφc.sub continuous_const).sub (continuous_id.mul continuous_const)).continuousOn
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    ((continuous_id.pow 2).div_const 2).continuousOn
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s := by
    intro s hs
    have hder := S.hasDerivWithinAt_realOperator_generatorPow 0 hx1 hs.1.le
    have hderAt := hder.hasDerivAt (Ici_mem_nhds hs.1)
    have hφd : HasDerivAt φ (φ' s) s := by
      have hcomp := ℓ.hasFDerivAt.comp_hasDerivAt s hderAt
      have hfun : (⇑ℓ ∘ fun u ↦ S.realOperator u
          (S.generatorPow 0 x (S.generator.domainPow_antitone (Nat.le_succ 0) hx1))) = φ := by
        ext u; simp [φ, generatorPow_zero]
      have hder_eq : ℓ (S.realOperator s (S.generatorPow 1 x hx1)) = φ' s := by
        simp [φ', generatorPow_one]
      rwa [hfun, hder_eq] at hcomp
    have hmul : HasDerivAt (fun w : ℝ ↦ w * φ' 0) (φ' 0) s := by
      simpa using (hasDerivAt_id s).mul_const (φ' 0)
    exact (hφd.sub_const (φ 0)).sub hmul
  have hG_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt G (G' s) s := by
    intro s _
    have h2 := (hasDerivAt_pow 2 s).div_const 2
    have hval : (2 : ℝ) * s ^ (2 - 1) / 2 = s := by ring
    simpa only [G, G', Nat.cast_ofNat, hval] using h2
  obtain ⟨c, hc, hratio₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' ht hF_cont hF_deriv
    G G' hG_cont hG_deriv
  have hc0 : 0 < c := hc.1
  have hF'_cont : ContinuousOn F' (Icc 0 c) :=
    ((ℓ.continuous.comp (S.continuous_realOperator_apply _)).sub continuous_const).continuousOn
  have hG'_cont : ContinuousOn G' (Icc 0 c) := continuous_id.continuousOn
  have hF'_deriv : ∀ s ∈ Ioo 0 c, HasDerivAt F' (φ'' s) s := by
    intro s hs
    have hder := S.hasDerivWithinAt_realOperator_generatorPow 1 hx hs.1.le
    have hderAt := hder.hasDerivAt (Ici_mem_nhds hs.1)
    have hφ'd : HasDerivAt φ' (φ'' s) s := by
      have hcomp := ℓ.hasFDerivAt.comp_hasDerivAt s hderAt
      have hfun : (⇑ℓ ∘ fun u ↦ S.realOperator u
          (S.generatorPow 1 x (S.generator.domainPow_antitone (Nat.le_succ 1) hx))) = φ' := by
        ext u; simp [φ', generatorPow_one]
      have hder_eq : ℓ (S.realOperator s (S.generatorPow 2 x hx)) = φ'' s := rfl
      rwa [hfun, hder_eq] at hcomp
    exact hφ'd.sub_const (φ' 0)
  have hG'_deriv : ∀ s ∈ Ioo 0 c, HasDerivAt G' 1 s := fun s _ ↦ hasDerivAt_id s
  obtain ⟨τ, hτ, hratio₂⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope F' φ'' hc0 hF'_cont hF'_deriv
      G' (fun _ ↦ 1) hG'_cont hG'_deriv
  refine ⟨τ, ⟨hτ.1, hτ.2.trans hc.2⟩, ?_⟩
  have hF0 : F 0 = 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  have hF'0 : F' 0 = 0 := by simp [F']
  have hG'0 : G' 0 = 0 := by simp [G']
  have hFt : F t = ℓ (S.realOperator t x - x - t •
      S.generator ⟨x, LinearPMap.domainPow_succ_le_domain S.generator 1 hx⟩) := by
    simp only [F, φ, φ', S.realOperator_zero_apply, map_sub, map_smul, smul_eq_mul]
  simp only [hF0, hG0, sub_zero] at hratio₁
  simp only [hF'0, hG'0, sub_zero, mul_one] at hratio₂
  have hcne : c ≠ 0 := hc0.ne'
  have hGc : G' c = c := rfl
  rw [hGc] at hratio₁
  have hstep : G t * F' c = F t * c := hratio₁
  rw [← hratio₂] at hstep
  have hmul' : (G t * φ'' τ) * c = F t * c := by
    have hGc' : G' c = c := rfl
    rw [hGc'] at hstep
    linarith
  have heq_main : F t = G t * φ'' τ := (mul_right_cancel₀ hcne hmul').symm
  rw [← hFt, heq_main]

end StronglyContinuousSemigroup

end TaylorTheorem

/-! ### 2. Positive `C₀`-Semigroups with Lower-Bounded Generators and Integrated Comparison -/

section PositiveComparison

variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An operator `T : X →L[ℝ] X` is positive relative to an evaluation family
`eval : α → X →L[ℝ] ℝ` if `∀ w, 0 ≤ eval w x` implies `∀ z, 0 ≤ eval z (T x)`. -/
def IsPosEval (eval : α → X →L[ℝ] ℝ) (T : X →L[ℝ] X) : Prop :=
  ∀ x : X, (∀ w : α, 0 ≤ eval w x) → ∀ z : α, 0 ≤ eval z (T x)

theorem isPosEval_def (eval : α → X →L[ℝ] ℝ) (T : X →L[ℝ] X) :
    IsPosEval eval T ↔
      ∀ x : X, (∀ w : α, 0 ≤ eval w x) → ∀ z : α, 0 ≤ eval z (T x) :=
  Iff.rfl

/-- A `C₀`-semigroup `S` is positive relative to `eval` if `S t` is `eval`-positive for all
`t : ℝ≥0`. -/
def IsPosSemigroup (eval : α → X →L[ℝ] ℝ) (S : StronglyContinuousSemigroup X) : Prop :=
  ∀ t : ℝ≥0, IsPosEval eval (S t)

theorem isPosSemigroup_def (eval : α → X →L[ℝ] ℝ) (S : StronglyContinuousSemigroup X) :
    IsPosSemigroup eval S ↔ ∀ t : ℝ≥0, IsPosEval eval (S t) :=
  Iff.rfl

theorem isPosSemigroup_iff_realOperator (eval : α → X →L[ℝ] ℝ)
    (S : StronglyContinuousSemigroup X) :
    IsPosSemigroup eval S ↔ ∀ t : ℝ, IsPosEval eval (S.realOperator t) := by
  constructor
  · intro h t
    rw [S.realOperator_def]
    exact h t.toNNReal
  · intro h t
    simpa only [S.realOperator_coe] using h t

theorem IsPosSemigroup.realOperator {eval : α → X →L[ℝ] ℝ}
    {S : StronglyContinuousSemigroup X}
    (hS : IsPosSemigroup eval S) (t : ℝ) : IsPosEval eval (S.realOperator t) :=
  (isPosSemigroup_iff_realOperator eval S).mp hS t

theorem IsPosSemigroup.eval_realOperator_nonneg {eval : α → X →L[ℝ] ℝ}
    {S : StronglyContinuousSemigroup X} (hS : IsPosSemigroup eval S) (t : ℝ) {x : X}
    (hx : ∀ w : α, 0 ≤ eval w x) (z : α) :
    0 ≤ eval z (S.realOperator t x) :=
  hS.realOperator t x hx z

/-- Monotonicity of positive semigroup operators relative to `eval`: if `eval w x ≤ eval w y` for
all `w`, then `eval z (S.realOperator t x) ≤ eval z (S.realOperator t y)`. -/
theorem IsPosSemigroup.eval_realOperator_mono {eval : α → X →L[ℝ] ℝ}
    {S : StronglyContinuousSemigroup X} (hS : IsPosSemigroup eval S) (t : ℝ) {x y : X}
    (hxy : ∀ w : α, eval w x ≤ eval w y) (z : α) :
    eval z (S.realOperator t x) ≤ eval z (S.realOperator t y) := by
  have hdiff : ∀ w : α, 0 ≤ eval w (y - x) := fun w ↦ by
    rw [map_sub]
    exact sub_nonneg.mpr (hxy w)
  have hpos := hS.eval_realOperator_nonneg t hdiff z
  rw [map_sub, map_sub, sub_nonneg] at hpos
  exact hpos

/-- The generator of `S` is bounded below by `q : α → ℝ` relative to `eval` if for every
`x ∈ S.domain` with `eval w x ≥ 0` for all `w`, one has `q z * eval z x ≤ eval z (A x)`. -/
def IsGeneratorBoundedBelow (eval : α → X →L[ℝ] ℝ) (S : StronglyContinuousSemigroup X)
    (q : α → ℝ) : Prop :=
  ∀ (x : X) (hx : x ∈ S.domain), (∀ w : α, 0 ≤ eval w x) →
    ∀ z : α,
      q z * eval z x ≤ eval z (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩)

theorem isGeneratorBoundedBelow_def (eval : α → X →L[ℝ] ℝ)
    (S : StronglyContinuousSemigroup X) (q : α → ℝ) :
    IsGeneratorBoundedBelow eval S q ↔
      ∀ (x : X) (hx : x ∈ S.domain), (∀ w : α, 0 ≤ eval w x) →
        ∀ z : α, q z * eval z x ≤
          eval z (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩) :=
  Iff.rfl

namespace StronglyContinuousSemigroup

/-- **Integrated comparison theorem on the generator domain.**
If `S` is a positive `C₀`-semigroup on a real Banach space `X` with generator bounded below by
`q : α → ℝ`, then for `x ∈ S.domain` with `∀ w, 0 ≤ eval w x` and `0 ≤ t₀ ≤ t₁`,
`exp ((t₁ - t₀) * q z) * eval z (S(t₀) x) ≤ eval z (S(t₁) x)`. -/
theorem exp_mul_eval_le_eval_of_mem_domain [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (eval : α → X →L[ℝ] ℝ) (q : α → ℝ)
    (hpos : IsPosSemigroup eval S) (hbb : IsGeneratorBoundedBelow eval S q)
    {x : X} (hx : x ∈ S.domain) (hx0 : ∀ w : α, 0 ≤ eval w x)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (z : α) :
    Real.exp ((t₁ - t₀) * q z) * eval z (S.realOperator t₀ x) ≤
      eval z (S.realOperator t₁ x) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s * q z) * eval z (S.realOperator s x)
  have hcont : ContinuousOn g (Icc t₀ t₁) := by
    have h1 : Continuous fun s : ℝ ↦ Real.exp (-s * q z) :=
      Real.continuous_exp.comp (continuous_neg.mul continuous_const)
    have h2 : Continuous fun s : ℝ ↦ eval z (S.realOperator s x) :=
      (eval z).continuous.comp (S.continuous_realOperator_apply x)
    exact (h1.mul h2).continuousOn
  have hderiv : ∀ s ∈ interior (Icc t₀ t₁),
      HasDerivWithinAt g
        (Real.exp (-s * q z) *
          (eval z (S.generator ⟨S.realOperator s x, by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩) -
           q z * eval z (S.realOperator s x)))
        (interior (Icc t₀ t₁)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : 0 ≤ s := ht₀.trans hs.1.le
    have hspos : 0 < s := ht₀.trans_lt hs.1
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w * q z))
        (Real.exp (-s * q z) * (-q z)) s := by
      have hlin : HasDerivAt (fun w : ℝ ↦ -w * q z) (-q z) s := by
        simpa using ((hasDerivAt_id s).neg).mul_const (q z)
      exact (Real.hasDerivAt_exp (-s * q z)).comp s hlin
    have horb : HasDerivAt (fun w : ℝ ↦ S.realOperator w x)
        (S.generator ⟨S.realOperator s x, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩) s :=
      (S.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ hs0).hasDerivAt (Ici_mem_nhds hspos)
    have heval : HasDerivAt (fun w : ℝ ↦ eval z (S.realOperator w x))
        (eval z (S.generator ⟨S.realOperator s x, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩)) s :=
      (eval z).hasFDerivAt.comp_hasDerivAt s horb
    have hprod := hexp.mul heval
    have hval : Real.exp (-s * q z) * (-q z) * eval z (S.realOperator s x) +
        Real.exp (-s * q z) *
          eval z (S.generator ⟨S.realOperator s x, by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩) =
        Real.exp (-s * q z) *
          (eval z (S.generator ⟨S.realOperator s x, by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩) -
           q z * eval z (S.realOperator s x)) := by ring
    rw [hval] at hprod
    exact hprod.hasDerivWithinAt
  have hnonneg : ∀ s ∈ interior (Icc t₀ t₁),
      0 ≤ Real.exp (-s * q z) *
        (eval z (S.generator ⟨S.realOperator s x, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hx⟩) -
         q z * eval z (S.realOperator s x)) := by
    intro s hs
    rw [interior_Icc] at hs
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
    exact hbb (S.realOperator s x) (S.realOperator_mem_domain hx)
      (fun w ↦ hpos.eval_realOperator_nonneg s hx0 w) z
  have hmono : MonotoneOn g (Icc t₀ t₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁) hcont hderiv hnonneg
  have hle : g t₀ ≤ g t₁ := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at hle
  have hexp_pos : 0 < Real.exp (t₁ * q z) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hexp_pos.le
  calc Real.exp ((t₁ - t₀) * q z) * eval z (S.realOperator t₀ x)
      = Real.exp (t₁ * q z) * (Real.exp (-t₀ * q z) * eval z (S.realOperator t₀ x)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp (t₁ * q z) * (Real.exp (-t₁ * q z) * eval z (S.realOperator t₁ x)) := hmul
    _ = eval z (S.realOperator t₁ x) := by
        rw [← mul_assoc, ← Real.exp_add, show t₁ * q z + -t₁ * q z = 0 by ring,
          Real.exp_zero, one_mul]

/-- **Integrated comparison theorem for arbitrary nonnegative vectors (no domain hypothesis).**
For any `x : X` with `eval w x ≥ 0` for all `w`, `0 ≤ t₀ ≤ t₁`, and `z : α`,
`exp ((t₁ - t₀) * q z) * eval z (S(t₀) x) ≤ eval z (S(t₁) x)`. -/
theorem exp_mul_eval_le_eval [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (eval : α → X →L[ℝ] ℝ) (q : α → ℝ)
    (hpos : IsPosSemigroup eval S) (hbb : IsGeneratorBoundedBelow eval S q)
    {x : X} (hx0 : ∀ w : α, 0 ≤ eval w x)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (z : α) :
    Real.exp ((t₁ - t₀) * q z) * eval z (S.realOperator t₀ x) ≤
      eval z (S.realOperator t₁ x) := by
  let avg : ℝ → X := fun h ↦ (1 / h) • ∫ u in Ioc 0 h, S.realOperator u x
  have hmem : ∀ h : ℝ, avg h ∈ S.domain := fun h ↦
    S.domain.smul_mem (1 / h) (S.integral_orbit_mem_domain x h)
  have hnonneg : ∀ h : ℝ, 0 < h → ∀ w : α, 0 ≤ eval w (avg h) := by
    intro h hh w
    dsimp [avg]
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (one_div_nonneg.mpr hh.le) ?_
    have hint : IntegrableOn (fun u ↦ S.realOperator u x) (Ioc 0 h) volume :=
      ((S.continuous_realOperator_apply x).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← (eval w).integral_comp_comm hint, ← intervalIntegral.integral_of_le hh.le]
    exact intervalIntegral.integral_nonneg hh.le fun u _ ↦ hpos.eval_realOperator_nonneg u hx0 w
  have hineq : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.exp ((t₁ - t₀) * q z) * eval z (S.realOperator t₀ (avg h)) ≤
        eval z (S.realOperator t₁ (avg h)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact S.exp_mul_eval_le_eval_of_mem_domain eval q hpos hbb (hmem h) (hnonneg h hh) ht₀ ht z
  have hlim_avg : Tendsto avg (nhdsWithin 0 (Set.Ioi 0)) (nhds x) :=
    S.tendsto_average_orbit_zero x
  have hlim_lhs :
      Tendsto (fun h ↦ Real.exp ((t₁ - t₀) * q z) * eval z (S.realOperator t₀ (avg h)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp ((t₁ - t₀) * q z) * eval z (S.realOperator t₀ x))) :=
    tendsto_const_nhds.mul
      (((eval z).comp (S.realOperator t₀)).continuous.tendsto x |>.comp hlim_avg)
  have hlim_rhs : Tendsto (fun h ↦ eval z (S.realOperator t₁ (avg h)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval z (S.realOperator t₁ x))) :=
    ((eval z).comp (S.realOperator t₁)).continuous.tendsto x |>.comp hlim_avg
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hineq

end StronglyContinuousSemigroup

end PositiveComparison

/-! ### 3. Conical-Supremum Extension of Positive Operators -/

section ConicalSup

variable {α : Type*}

/-- A subset `S ⊆ (α → ℝ)` is a cone if it contains `0` and is closed under nonnegative
scalar multiplication. -/
def IsCone (S : Set (α → ℝ)) : Prop :=
  (0 : α → ℝ) ∈ S ∧ ∀ (c : ℝ), 0 ≤ c → ∀ f ∈ S, (c • f) ∈ S

theorem isCone_def (S : Set (α → ℝ)) :
    IsCone S ↔
      (0 : α → ℝ) ∈ S ∧ ∀ (c : ℝ), 0 ≤ c → ∀ f ∈ S, (c • f) ∈ S :=
  Iff.rfl

theorem isCone_iff (S : Set (α → ℝ)) :
    IsCone S ↔
      (0 : α → ℝ) ∈ S ∧
        ∀ (c : ℝ), 0 ≤ c → ∀ f ∈ S, (fun x ↦ c * f x) ∈ S :=
  Iff.rfl

theorem IsCone.zero_mem {S : Set (α → ℝ)} (hS : IsCone S) : (0 : α → ℝ) ∈ S := hS.1

theorem IsCone.smul_mem {S : Set (α → ℝ)} (hS : IsCone S) {c : ℝ} (hc : 0 ≤ c)
    {f : α → ℝ} (hf : f ∈ S) : (c • f) ∈ S :=
  hS.2 c hc f hf

/-- The conical-supremum extension of `A : (α → ℝ) → (α → ℝ)` from `D ∩ S`:
`⨆ g ∈ D ∩ S, g ≤ f, (A g x : EReal)`. -/
noncomputable def conicalSup (A : (α → ℝ) → (α → ℝ)) (D S : Set (α → ℝ))
    (f : α → ℝ) (x : α) : EReal :=
  ⨆ (g : α → ℝ) (_ : g ∈ D ∩ S) (_ : g ≤ f), (A g x : EReal)

/-- The effective finiteness domain of `conicalSup A D S`: functions for which the supremum is
neither `⊤` nor `⊥` at every point `x : α`. -/
def conicalSupDomain (A : (α → ℝ) → (α → ℝ)) (D S : Set (α → ℝ)) :
    Set (α → ℝ) :=
  { f : α → ℝ | ∀ x : α, conicalSup A D S f x ≠ ⊤ ∧ conicalSup A D S f x ≠ ⊥ }

theorem conicalSup_def (A : (α → ℝ) → (α → ℝ)) (D S : Set (α → ℝ))
    (f : α → ℝ) (x : α) :
    conicalSup A D S f x =
      ⨆ (g : α → ℝ) (_ : g ∈ D ∩ S) (_ : g ≤ f), (A g x : EReal) := by
  rw [conicalSup]

theorem mem_conicalSupDomain_iff (A : (α → ℝ) → (α → ℝ)) (D S : Set (α → ℝ))
    (f : α → ℝ) :
    f ∈ conicalSupDomain A D S ↔
      ∀ x : α, conicalSup A D S f x ≠ ⊤ ∧ conicalSup A D S f x ≠ ⊥ :=
  Iff.rfl

/-- Lower bound for `conicalSup`: any `g ∈ D ∩ S` with `g ≤ f` bounds `conicalSup A D S f x`
below by `(A g x : EReal)`. -/
theorem le_conicalSup (A : (α → ℝ) → (α → ℝ)) {D S : Set (α → ℝ)}
    {f g : α → ℝ} (hg : g ∈ D ∩ S) (hgf : g ≤ f) (x : α) :
    (A g x : EReal) ≤ conicalSup A D S f x :=
  le_iSup₂_of_le g hg (le_iSup (fun _ : g ≤ f ↦ (A g x : EReal)) hgf)

/-- Upper bound for `conicalSup`: if every `g ∈ D ∩ S` with `g ≤ f` satisfies
`(A g x : EReal) ≤ c`, then `conicalSup A D S f x ≤ c`. -/
theorem conicalSup_le {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    {f : α → ℝ} {x : α} {c : EReal}
    (hc : ∀ g ∈ D ∩ S, g ≤ f → (A g x : EReal) ≤ c) :
    conicalSup A D S f x ≤ c :=
  iSup₂_le fun g hg ↦ iSup_le fun hgf ↦ hc g hg hgf

/-- On `D ∩ S`, `conicalSup A D S` agrees with `A` whenever `A` is monotone on `D ∩ S`. -/
@[simp]
theorem conicalSup_eq_apply {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (hmono : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, g₁ ≤ g₂ → A g₁ ≤ A g₂)
    {f : α → ℝ} (hf : f ∈ D ∩ S) (x : α) :
    conicalSup A D S f x = (A f x : EReal) := by
  refine le_antisymm ?_ (le_conicalSup A hf le_rfl x)
  exact conicalSup_le fun g hg hgf ↦ EReal.coe_le_coe_iff.mpr (hmono g hg f hf hgf x)

/-- Monotonicity of `conicalSup` in the argument function. -/
theorem conicalSup_mono (A : (α → ℝ) → (α → ℝ)) (D S : Set (α → ℝ))
    {f₁ f₂ : α → ℝ} (hf : f₁ ≤ f₂) (x : α) :
    conicalSup A D S f₁ x ≤ conicalSup A D S f₂ x :=
  conicalSup_le fun _ hg hgf ↦ le_conicalSup A hg (hgf.trans hf) x

/-- Positivity of `conicalSup` on nonnegative functions when `0 ∈ D ∩ S` and `A 0 = 0`. -/
theorem conicalSup_nonneg {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (h0 : (0 : α → ℝ) ∈ D ∩ S) (hA0 : A 0 = 0) {f : α → ℝ} (hf : 0 ≤ f) (x : α) :
    0 ≤ conicalSup A D S f x := by
  have h := le_conicalSup A h0 hf x
  rwa [hA0, Pi.zero_apply, EReal.coe_zero] at h

private lemma conicalSup_smul_pos {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (hDS_smul : ∀ (c : ℝ), 0 < c → ∀ g ∈ D ∩ S, (c • g) ∈ D ∩ S)
    (hA_smul : ∀ (c : ℝ), 0 < c → ∀ g ∈ D ∩ S, A (c • g) = c • A g)
    {c : ℝ} (hc : 0 < c) (f : α → ℝ) (x : α) :
    conicalSup A D S (c • f) x = (c : EReal) * conicalSup A D S f x := by
  refine le_antisymm ?_ ?_
  · refine conicalSup_le fun g hg hgf ↦ ?_
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
    have hg' : (c⁻¹ • g) ∈ D ∩ S := hDS_smul c⁻¹ hc_inv g hg
    have hg'f : c⁻¹ • g ≤ f := fun y ↦ by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hc]
      exact hgf y
    have h1 := le_conicalSup A hg' hg'f x
    have hmul := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr hc.le)
    have hAg : (A g x : EReal) = (c : EReal) * (A (c⁻¹ • g) x : EReal) := by
      have heq := congr_fun (hA_smul c⁻¹ hc_inv g hg) x
      rw [Pi.smul_apply, smul_eq_mul] at heq
      rw [heq, ← EReal.coe_mul]
      congr 1
      field_simp [hc.ne']
    exact hAg.le.trans hmul
  · have hle_iff : ∀ u : EReal, (c : EReal) * u ≤ conicalSup A D S (c • f) x ↔
        u ≤ (c⁻¹ : EReal) * conicalSup A D S (c • f) x := by
      intro u
      constructor
      · intro hu
        have h := mul_le_mul_of_nonneg_left hu (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
        have hc1 : ((c⁻¹ : ℝ) : EReal) * (c : EReal) = 1 := by
          rw [← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one]
        have hinv : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * u) = u := by
          rw [← mul_assoc, hc1, one_mul]
        calc u = ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * u) := hinv.symm
          _ ≤ ((c⁻¹ : ℝ) : EReal) * conicalSup A D S (c • f) x := h
      · intro hu
        have h := mul_le_mul_of_nonneg_left hu (EReal.coe_nonneg.mpr hc.le)
        have hc1 : (c : EReal) * ((c⁻¹ : ℝ) : EReal) = 1 := by
          rw [← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one]
        have hinv : (c : EReal) * (((c⁻¹ : ℝ) : EReal) * conicalSup A D S (c • f) x) =
            conicalSup A D S (c • f) x := by
          rw [← mul_assoc, hc1, one_mul]
        calc (c : EReal) * u
            ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) * conicalSup A D S (c • f) x) := h
          _ = conicalSup A D S (c • f) x := hinv
    rw [hle_iff]
    refine conicalSup_le fun g hg hgf ↦ ?_
    have hcg : (c • g) ∈ D ∩ S := hDS_smul c hc g hg
    have hcgf : c • g ≤ c • f := fun y ↦ mul_le_mul_of_nonneg_left (hgf y) hc.le
    have h1 := le_conicalSup A hcg hcgf x
    have hmul := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
    have hAg : (A g x : EReal) = ((c⁻¹ : ℝ) : EReal) * (A (c • g) x : EReal) := by
      have heq := congr_fun (hA_smul c hc g hg) x
      rw [Pi.smul_apply, smul_eq_mul] at heq
      rw [heq, ← EReal.coe_mul]
      congr 1
      field_simp [hc.ne']
    exact hAg.le.trans hmul

/-- Positive homogeneity of `conicalSup` for `0 ≤ c` when `0 ∈ D ∩ S` with `A 0 = 0`,
`D ∩ S` is closed under positive scaling, and `A` is positively homogeneous on `D ∩ S`. -/
theorem conicalSup_smul {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (h0 : (0 : α → ℝ) ∈ D ∩ S) (hA0 : A 0 = 0)
    (hDS_smul : ∀ (c : ℝ), 0 < c → ∀ g ∈ D ∩ S, (c • g) ∈ D ∩ S)
    (hA_smul : ∀ (c : ℝ), 0 < c → ∀ g ∈ D ∩ S, A (c • g) = c • A g)
    (hA_mono : ∀ g ∈ D ∩ S, g ≤ 0 → A g ≤ 0)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) (x : α) :
    conicalSup A D S (c • f) x = (c : EReal) * conicalSup A D S f x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, EReal.coe_zero, zero_mul]
    refine le_antisymm ?_ ?_
    · exact conicalSup_le fun g hg hgf ↦ EReal.coe_nonpos.mpr (hA_mono g hg hgf x)
    · have h := le_conicalSup A h0 le_rfl x
      rwa [hA0, Pi.zero_apply, EReal.coe_zero] at h
  · exact conicalSup_smul_pos hDS_smul hA_smul hc_pos f x

/-- Superadditivity of `conicalSup` when `D ∩ S` is closed under addition and `A` is additive on
`D ∩ S`, assuming the left term is not `⊥` (automatic whenever `0 ∈ D ∩ S`, `A 0 = 0`,
and `0 ≤ f₁`). -/
theorem conicalSup_add_ge {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (hDS_add : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, g₁ + g₂ ∈ D ∩ S)
    (hA_add : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, A (g₁ + g₂) = A g₁ + A g₂)
    {f₁ f₂ : α → ℝ} (x : α) (hne₁ : conicalSup A D S f₁ x ≠ ⊥) :
    conicalSup A D S f₁ x + conicalSup A D S f₂ x ≤ conicalSup A D S (f₁ + f₂) x := by
  have hle_left : ∀ g₂ ∈ D ∩ S, g₂ ≤ f₂ →
      conicalSup A D S f₁ x + (A g₂ x : EReal) ≤ conicalSup A D S (f₁ + f₂) x := by
    intro g₂ hg₂ hg₂f₂
    by_cases htop : conicalSup A D S (f₁ + f₂) x = ⊤
    · simp [htop]
    · have hsub :
          conicalSup A D S f₁ x ≤ conicalSup A D S (f₁ + f₂) x - (A g₂ x : EReal) := by
        refine conicalSup_le fun g₁ hg₁ hg₁f₁ ↦ ?_
        have hsum_mem : g₁ + g₂ ∈ D ∩ S := hDS_add g₁ hg₁ g₂ hg₂
        have hsum_le : g₁ + g₂ ≤ f₁ + f₂ := add_le_add hg₁f₁ hg₂f₂
        have hle := le_conicalSup A hsum_mem hsum_le x
        have hAe : (A (g₁ + g₂) x : EReal) = (A g₁ x : EReal) + (A g₂ x : EReal) := by
          have heq := congr_fun (hA_add g₁ hg₁ g₂ hg₂) x
          rw [Pi.add_apply] at heq
          rw [heq, EReal.coe_add]
        rw [hAe] at hle
        exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
          (Or.inl (EReal.coe_ne_top _))).mpr hle
      exact EReal.add_le_of_le_sub hsub
  by_cases htop : conicalSup A D S (f₁ + f₂) x = ⊤
  · simp [htop]
  · have hsub₂ :
        conicalSup A D S f₂ x ≤ conicalSup A D S (f₁ + f₂) x - conicalSup A D S f₁ x := by
      refine conicalSup_le fun g₂ hg₂ hg₂f₂ ↦ ?_
      have h1 := hle_left g₂ hg₂ hg₂f₂
      rcases eq_or_ne (conicalSup A D S f₁ x) ⊤ with htop₁ | htop₁
      · rw [htop₁, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h1
        exact absurd (le_antisymm le_top h1) htop
      · rw [add_comm] at h1
        exact (EReal.le_sub_iff_add_le (Or.inl hne₁) (Or.inl htop₁)).mpr h1
    rw [add_comm]
    exact EReal.add_le_of_le_sub hsub₂

/-- Additivity of `conicalSup` on nonnegative functions `f₁, f₂ ≥ 0` when `D ∩ S` is closed
under addition, pointwise `min`, and nonnegative differences `g - min g f₁`. -/
theorem conicalSup_add_of_nonneg {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (h0 : (0 : α → ℝ) ∈ D ∩ S) (hA0 : A 0 = 0)
    (hDS_add : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, g₁ + g₂ ∈ D ∩ S)
    (hDS_min : ∀ g ∈ D ∩ S, ∀ f : α → ℝ, 0 ≤ f → min g f ∈ D ∩ S)
    (hDS_sub : ∀ g ∈ D ∩ S, ∀ f : α → ℝ, 0 ≤ f → g - min g f ∈ D ∩ S)
    (hA_add : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, A (g₁ + g₂) = A g₁ + A g₂)
    {f₁ f₂ : α → ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (x : α) :
    conicalSup A D S (f₁ + f₂) x = conicalSup A D S f₁ x + conicalSup A D S f₂ x := by
  have hne₁ : conicalSup A D S f₁ x ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (conicalSup_nonneg h0 hA0 hf₁ x))
  refine le_antisymm ?_ (conicalSup_add_ge hDS_add hA_add x hne₁)
  refine conicalSup_le fun g hg hgf ↦ ?_
  let g₁ : α → ℝ := min g f₁
  let g₂ : α → ℝ := g - min g f₁
  have hg₁ : g₁ ∈ D ∩ S := hDS_min g hg f₁ hf₁
  have hg₂ : g₂ ∈ D ∩ S := hDS_sub g hg f₁ hf₁
  have hg₁f₁ : g₁ ≤ f₁ := fun y ↦ min_le_right _ _
  have hg₂f₂ : g₂ ≤ f₂ := fun y ↦ by
    change g y - min (g y) (f₁ y) ≤ f₂ y
    have hgy : g y ≤ f₁ y + f₂ y := hgf y
    rcases le_total (g y) (f₁ y) with h | h
    · rw [min_eq_left h, sub_self]
      exact hf₂ y
    · rw [min_eq_right h]
      linarith
  have hg_eq : g = g₁ + g₂ := by
    ext y
    change g y = min (g y) (f₁ y) + (g y - min (g y) (f₁ y))
    ring
  have hAe : (A g x : EReal) = (A g₁ x : EReal) + (A g₂ x : EReal) := by
    have hA' : A g = A (g₁ + g₂) := congrArg A hg_eq
    have heq := congr_fun (hA'.trans (hA_add g₁ hg₁ g₂ hg₂)) x
    rw [Pi.add_apply] at heq
    rw [heq, EReal.coe_add]
  rw [hAe]
  exact add_le_add (le_conicalSup A hg₁ hg₁f₁ x) (le_conicalSup A hg₂ hg₂f₂ x)

/-- Specialization of `conicalSup_add_of_nonneg` when `D ∩ S` is the set of bounded functions
`{ g | BddAbove (Set.range (fun y ↦ |g y|)) }`. -/
theorem conicalSup_add_of_bdd {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (hDS : D ∩ S = { g : α → ℝ | BddAbove (Set.range fun y ↦ |g y|) })
    (hA0 : A 0 = 0)
    (hA_add : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, A (g₁ + g₂) = A g₁ + A g₂)
    {f₁ f₂ : α → ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (x : α) :
    conicalSup A D S (f₁ + f₂) x = conicalSup A D S f₁ x + conicalSup A D S f₂ x := by
  refine conicalSup_add_of_nonneg ?_ hA0 ?_ ?_ ?_ hA_add hf₁ hf₂ x
  · rw [hDS]
    exact ⟨0, by rintro _ ⟨y, rfl⟩; simp⟩
  · intro g₁ hg₁ g₂ hg₂
    rw [hDS] at hg₁ hg₂ ⊢
    obtain ⟨M₁, hM₁⟩ := hg₁
    obtain ⟨M₂, hM₂⟩ := hg₂
    refine ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add (hM₁ ⟨y, rfl⟩) (hM₂ ⟨y, rfl⟩))
  · intro g hg f hf
    rw [hDS] at hg ⊢
    obtain ⟨M, hM⟩ := hg
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    change |min (g y) (f y)| ≤ max M 0
    rcases le_total (g y) (f y) with h | h
    · rw [min_eq_left h]
      exact (hM ⟨y, rfl⟩).trans (le_max_left _ _)
    · rw [min_eq_right h, abs_of_nonneg (hf y)]
      have hgf : f y ≤ |g y| := h.trans (le_abs_self _)
      exact (hgf.trans (hM ⟨y, rfl⟩)).trans (le_max_left _ _)
  · intro g hg f hf
    rw [hDS] at hg ⊢
    obtain ⟨M, hM⟩ := hg
    refine ⟨2 * max M 0, ?_⟩
    rintro _ ⟨y, rfl⟩
    change |g y - min (g y) (f y)| ≤ 2 * max M 0
    have h1 : |g y| ≤ max M 0 := (hM ⟨y, rfl⟩).trans (le_max_left _ _)
    have h2 : |min (g y) (f y)| ≤ max M 0 := by
      rcases le_total (g y) (f y) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h, abs_of_nonneg (hf y)]
        exact (h.trans (le_abs_self _)).trans h1
    calc |g y - min (g y) (f y)|
        ≤ |g y| + |min (g y) (f y)| := abs_sub _ _
      _ ≤ max M 0 + max M 0 := add_le_add h1 h2
      _ = 2 * max M 0 := by ring

/-- Specialization of `conicalSup_add_of_nonneg` when `D ∩ S` is the set of finitely supported
functions `{ g | (Function.support g).Finite }`. -/
theorem conicalSup_add_of_finite_support {A : (α → ℝ) → (α → ℝ)}
    {D S : Set (α → ℝ)}
    (hDS : D ∩ S = { g : α → ℝ | (Function.support g).Finite })
    (hA0 : A 0 = 0)
    (hA_add : ∀ g₁ ∈ D ∩ S, ∀ g₂ ∈ D ∩ S, A (g₁ + g₂) = A g₁ + A g₂)
    {f₁ f₂ : α → ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (x : α) :
    conicalSup A D S (f₁ + f₂) x = conicalSup A D S f₁ x + conicalSup A D S f₂ x := by
  refine conicalSup_add_of_nonneg ?_ hA0 ?_ ?_ ?_ hA_add hf₁ hf₂ x
  · rw [hDS]; simp
  · intro g₁ hg₁ g₂ hg₂
    rw [hDS] at hg₁ hg₂ ⊢
    exact (hg₁.union hg₂).subset (Function.support_add g₁ g₂)
  · intro g hg f hf
    rw [hDS] at hg ⊢
    refine hg.subset fun y hy ↦ ?_
    rw [Function.mem_support] at hy ⊢
    intro hgy
    apply hy
    change min (g y) (f y) = 0
    rw [hgy]
    exact min_eq_left (hf y)
  · intro g hg f hf
    rw [hDS] at hg ⊢
    refine hg.subset fun y hy ↦ ?_
    rw [Function.mem_support] at hy ⊢
    intro hgy
    apply hy
    change g y - min (g y) (f y) = 0
    have hfy : 0 ≤ f y := hf y
    rw [hgy, min_eq_left hfy, sub_self]

/-- **Integrated exponential comparison lifted to `conicalSup`.**
Given a positive `C₀`-semigroup `S` on a real Banach space `X` with generator bounded below by
`q : α → ℝ`, a map `rep : (α → ℝ) → X` with `eval w (rep g) = g w` on `D ∩ S₀`, and
`∀ g ∈ D ∩ S₀, max g 0 ∈ D ∩ S₀`, for all `0 ≤ t ≤ t₀` and all `f ≥ 0`:
`conicalSup (fun g w ↦ eval w (S.realOperator t (rep g))) D S₀ f x ≤`
`  (Real.exp (-(t₀ - t) * q x) : EReal) *`
`    conicalSup (fun g w ↦ eval w (S.realOperator t₀ (rep g))) D S₀ f x`. -/
theorem conicalSup_realOperator_le_exp_mul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (eval : α → X →L[ℝ] ℝ) (q : α → ℝ)
    (hpos : IsPosSemigroup eval S) (hbb : IsGeneratorBoundedBelow eval S q)
    {D S₀ : Set (α → ℝ)} (rep : (α → ℝ) → X)
    (hrep : ∀ g ∈ D ∩ S₀, ∀ w : α, eval w (rep g) = g w)
    (hDS_pos : ∀ g ∈ D ∩ S₀, max g 0 ∈ D ∩ S₀)
    {t t₀ : ℝ} (ht : 0 ≤ t) (htt₀ : t ≤ t₀) {f : α → ℝ} (hf : 0 ≤ f) (x : α) :
    conicalSup (fun g w ↦ eval w (S.realOperator t (rep g))) D S₀ f x ≤
      (Real.exp (-(t₀ - t) * q x) : EReal) *
        conicalSup (fun g w ↦ eval w (S.realOperator t₀ (rep g))) D S₀ f x := by
  refine conicalSup_le fun g hg hgf ↦ ?_
  let gpos : α → ℝ := max g 0
  have hgpos : gpos ∈ D ∩ S₀ := hDS_pos g hg
  have hg_le_gpos : g ≤ gpos := fun w ↦ le_max_left _ _
  have hgpos_nonneg : ∀ w : α, 0 ≤ eval w (rep gpos) := fun w ↦ by
    rw [hrep gpos hgpos w]
    exact le_max_right _ _
  have hgpos_le_f : gpos ≤ f := fun w ↦ max_le (hgf w) (hf w)
  have hmono_t : eval x (S.realOperator t (rep g)) ≤ eval x (S.realOperator t (rep gpos)) :=
    hpos.eval_realOperator_mono t (fun w ↦ by
      rw [hrep g hg w, hrep gpos hgpos w]
      exact hg_le_gpos w) x
  have hcomp := S.exp_mul_eval_le_eval eval q hpos hbb hgpos_nonneg ht htt₀ x
  have hstep : eval x (S.realOperator t (rep g)) ≤
      Real.exp (-(t₀ - t) * q x) * eval x (S.realOperator t₀ (rep gpos)) := by
    have hexp_pos : 0 < Real.exp (-(t₀ - t) * q x) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hcomp hexp_pos.le
    have hid : Real.exp (-(t₀ - t) * q x) *
        (Real.exp ((t₀ - t) * q x) * eval x (S.realOperator t (rep gpos))) =
        eval x (S.realOperator t (rep gpos)) := by
      rw [← mul_assoc, ← Real.exp_add, show -(t₀ - t) * q x + (t₀ - t) * q x = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hid] at hmul
    exact hmono_t.trans hmul
  have hsup := le_conicalSup (fun g w ↦ eval w (S.realOperator t₀ (rep g))) hgpos hgpos_le_f x
  have hmul_ereal := mul_le_mul_of_nonneg_left hsup
    (EReal.coe_nonneg.mpr (Real.exp_pos (-(t₀ - t) * q x)).le)
  calc (eval x (S.realOperator t (rep g)) : EReal)
      ≤ (Real.exp (-(t₀ - t) * q x) * eval x (S.realOperator t₀ (rep gpos)) : EReal) :=
        EReal.coe_le_coe_iff.mpr hstep
    _ = (Real.exp (-(t₀ - t) * q x) : EReal) *
          (eval x (S.realOperator t₀ (rep gpos)) : EReal) := (EReal.coe_mul _ _).symm
    _ ≤ (Real.exp (-(t₀ - t) * q x) : EReal) *
          conicalSup (fun g w ↦ eval w (S.realOperator t₀ (rep g))) D S₀ f x := hmul_ereal

/-- A cone `S` is *natural* with respect to `D` if `D ∩ S` contains all bounded nonnegative
functions and is contained in all bounded functions. -/
def IsNaturalCone (D S : Set (α → ℝ)) : Prop :=
  { f : α → ℝ | (∀ x, 0 ≤ f x) ∧ BddAbove (Set.range f) } ⊆ D ∩ S ∧
    D ∩ S ⊆ { f : α → ℝ | BddAbove (Set.range fun x ↦ |f x|) }

theorem isNaturalCone_def (D S : Set (α → ℝ)) :
    IsNaturalCone D S ↔
      ({ f : α → ℝ | (∀ x, 0 ≤ f x) ∧ BddAbove (Set.range f) } ⊆ D ∩ S ∧
        D ∩ S ⊆ { f : α → ℝ | BddAbove (Set.range fun x ↦ |f x|) }) :=
  Iff.rfl

private lemma coe_ennreal_iSup_eq {ι : Type*} [Nonempty ι] (u : ι → ℝ≥0∞) :
    ((⨆ i : ι, u i : ℝ≥0∞) : EReal) = ⨆ i : ι, (u i : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup u i))
  refine le_of_forall_lt fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (le_iSup_of_le i (EReal.coe_ennreal_nonneg _))
  | coe c =>
      by_cases hc0 : c < 0
      · obtain ⟨i⟩ := ‹Nonempty ι›
        exact lt_of_lt_of_le ((EReal.coe_lt_coe_iff.mpr hc0).trans_le
          (EReal.coe_ennreal_nonneg _)) (le_iSup (fun j ↦ (u j : EReal)) i)
      · replace hc0 : 0 ≤ c := not_lt.mp hc0
        have hc_lt : ENNReal.ofReal c < ⨆ i : ι, u i := by
          rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hc0]
        obtain ⟨i, hi⟩ := lt_iSup_iff.mp hc_lt
        have hi' : (c : EReal) < (u i : EReal) := by
          have := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hi
          rwa [EReal.coe_ennreal_ofReal, max_eq_left hc0] at this
        exact lt_of_lt_of_le hi' (le_iSup (fun j ↦ (u j : EReal)) i)
  | top =>
      exact False.elim (lt_irrefl _ (lt_of_lt_of_le hc le_top))

/-- **Integral representation extension on natural cones.**
For a fixed point `x : α` and a finite measure `μ : Measure α`, if `A g x = ∫ y, g y ∂μ` for all
`g ∈ D ∩ S`, `IsNaturalCone D S`, and `f ≥ 0` is measurable, then
`conicalSup A D S f x = ((∫⁻ y, ENNReal.ofReal (f y) ∂μ) : EReal)`. -/
theorem conicalSup_eq_lintegral_of_naturalCone [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (hnat : IsNaturalCone D S) (x : α)
    (hA : ∀ g ∈ D ∩ S, A g x = ∫ y, g y ∂μ)
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) :
    conicalSup A D S f x = ((∫⁻ y, ENNReal.ofReal (f y) ∂μ : ℝ≥0∞) : EReal) := by
  let g_n : ℕ → α → ℝ := fun n y ↦ min (f y) (n : ℝ)
  have hg_mem : ∀ n : ℕ, g_n n ∈ D ∩ S := fun n ↦ by
    refine hnat.1 ⟨fun y ↦ le_min (hf_nonneg y) (Nat.cast_nonneg n), ?_⟩
    exact ⟨(n : ℝ), by rintro _ ⟨y, rfl⟩; exact min_le_right _ _⟩
  have hg_le : ∀ n : ℕ, g_n n ≤ f := fun n y ↦ min_le_left _ _
  have hg_meas : ∀ n : ℕ, Measurable (g_n n) := fun n ↦
    hf_meas.min measurable_const
  have hg_int : ∀ n : ℕ, Integrable (g_n n) μ := fun n ↦ by
    refine Integrable.of_bound (hg_meas n).aestronglyMeasurable (n : ℝ) ?_
    refine ae_of_all μ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nonneg y) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hle :
      conicalSup A D S f x ≤ ((∫⁻ y, ENNReal.ofReal (f y) ∂μ : ℝ≥0∞) : EReal) := by
    refine conicalSup_le fun g hg hgf ↦ ?_
    rw [hA g hg]
    by_cases hg_meas' : AEStronglyMeasurable g μ
    · obtain ⟨M, hM⟩ := hnat.2 hg
      have hg_int' : Integrable g μ :=
        Integrable.of_bound hg_meas' M
          (ae_of_all μ fun y ↦ by simpa [Real.norm_eq_abs] using hM ⟨y, rfl⟩)
      let g_pos : α → ℝ := fun y ↦ max (g y) 0
      have hg_pos_int : Integrable g_pos μ := hg_int'.pos_part
      have hg_le_pos : g ≤ g_pos := fun y ↦ le_max_left _ _
      have hint_le : ∫ y, g y ∂μ ≤ ∫ y, g_pos y ∂μ :=
        integral_mono hg_int' hg_pos_int hg_le_pos
      have h_ofReal : ((∫ y, g_pos y ∂μ : ℝ) : EReal) =
          ((ENNReal.ofReal (∫ y, g_pos y ∂μ) : ℝ≥0∞) : EReal) := by
        have hnn : 0 ≤ ∫ y, g_pos y ∂μ :=
          integral_nonneg fun y ↦ le_max_right _ _
        rw [EReal.coe_ennreal_ofReal]
        simp [max_eq_left hnn]
      have h_eq_lint : ENNReal.ofReal (∫ y, g_pos y ∂μ) =
          ∫⁻ y, ENNReal.ofReal (g_pos y) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hg_pos_int (ae_of_all μ fun y ↦ le_max_right _ _)
      have h_lint_le :
          ∫⁻ y, ENNReal.ofReal (g_pos y) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (max_le (hgf y) (hf_nonneg y))
      calc ((∫ y, g y ∂μ : ℝ) : EReal)
          ≤ ((∫ y, g_pos y ∂μ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hint_le
        _ = ((ENNReal.ofReal (∫ y, g_pos y ∂μ) : ℝ≥0∞) : EReal) := h_ofReal
        _ = ((∫⁻ y, ENNReal.ofReal (g_pos y) ∂μ : ℝ≥0∞) : EReal) := by rw [h_eq_lint]
        _ ≤ ((∫⁻ y, ENNReal.ofReal (f y) ∂μ : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_lint_le
    · rw [integral_non_aestronglyMeasurable hg_meas', EReal.coe_zero]
      exact EReal.coe_ennreal_nonneg _
  have hge :
      ((∫⁻ y, ENNReal.ofReal (f y) ∂μ : ℝ≥0∞) : EReal) ≤ conicalSup A D S f x := by
    let F_n : ℕ → α → ℝ≥0∞ := fun n y ↦ ENNReal.ofReal (g_n n y)
    have hF_meas : ∀ n, Measurable (F_n n) := fun n ↦ (hg_meas n).ennreal_ofReal
    have hF_mono : Monotone F_n := fun m n hmn y ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    have hF_sup : ∀ y, ⨆ n, F_n n y = ENNReal.ofReal (f y) := fun y ↦ by
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hg_le n y)) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (f y)
      refine le_iSup_of_le N ?_
      dsimp [F_n, g_n]
      rw [min_eq_left hN]
    have hlint_sup : ∫⁻ y, ENNReal.ofReal (f y) ∂μ = ⨆ n, ∫⁻ y, F_n n y ∂μ := by
      have heq : (fun y ↦ ENNReal.ofReal (f y)) = fun y ↦ ⨆ n, F_n n y :=
        funext fun y ↦ (hF_sup y).symm
      rw [heq]
      exact lintegral_iSup hF_meas hF_mono
    rw [hlint_sup, coe_ennreal_iSup_eq]
    refine iSup_le fun n ↦ ?_
    have h_eq : ((∫⁻ y, F_n n y ∂μ : ℝ≥0∞) : EReal) = (A (g_n n) x : EReal) := by
      have hnn : 0 ≤ᵐ[μ] g_n n :=
        ae_of_all μ fun y ↦ le_min (hf_nonneg y) (Nat.cast_nonneg n)
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) hnn, hA (g_n n) (hg_mem n)]
      have hnn_int : 0 ≤ ∫ y, g_n n y ∂μ :=
        integral_nonneg fun y ↦ le_min (hf_nonneg y) (Nat.cast_nonneg n)
      rw [EReal.coe_ennreal_ofReal]
      simp [max_eq_left hnn_int]
    rw [h_eq]
    exact le_conicalSup A (hg_mem n) (hg_le n) x
  exact le_antisymm hle hge

/-- Finite-valued integral extension corollary on natural cones: when
`conicalSup A D S f x < ⊤`, `f` is `μ`-integrable and
`(conicalSup A D S f x).toReal = ∫ y, f y ∂μ`. -/
theorem toReal_conicalSup_eq_integral_of_naturalCone [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A : (α → ℝ) → (α → ℝ)} {D S : Set (α → ℝ)}
    (hnat : IsNaturalCone D S) (x : α)
    (hA : ∀ g ∈ D ∩ S, A g x = ∫ y, g y ∂μ)
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hfin : conicalSup A D S f x < ⊤) :
    Integrable f μ ∧ (conicalSup A D S f x).toReal = ∫ y, f y ∂μ := by
  have heq := conicalSup_eq_lintegral_of_naturalCone μ hnat x hA hf_meas hf_nonneg
  rw [heq] at hfin ⊢
  have hlint_lt : ∫⁻ y, ENNReal.ofReal (f y) ∂μ < ⊤ :=
    EReal.coe_ennreal_lt_coe_ennreal_iff.mp hfin
  have hf_int : Integrable f μ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have heq_norm : (fun y ↦ ‖f y‖ₑ) = fun y ↦ ENNReal.ofReal (f y) := by
      ext y
      rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg (hf_nonneg y),
        ENNReal.ofReal_eq_coe_nnreal (hf_nonneg y)]
    simpa [HasFiniteIntegral, heq_norm] using hlint_lt
  refine ⟨hf_int, ?_⟩
  have heq_real : ∫⁻ y, ENNReal.ofReal (f y) ∂μ = ENNReal.ofReal (∫ y, f y ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ hf_nonneg)).symm
  have hnn : 0 ≤ ∫ y, f y ∂μ := integral_nonneg hf_nonneg
  rw [heq_real, EReal.coe_ennreal_ofReal, max_eq_left hnn, EReal.toReal_coe]

end ConicalSup

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `IsPosSemigroup`, `IsGeneratorBoundedBelow`, and `generatorPow`:
on the nontrivial space `Fin 2 → ℝ` with coordinate evaluations `eval i v = v i`, the semigroup
`S(t) v = exp (2 * t) • v` generated by `2 • id` is positive with generator bounded below by
`q = 2` (and not by `q = 3`), and `S.generatorPow n (fun _ ↦ 1) = fun _ ↦ 2 ^ n`. -/
theorem taylor_comparison_positive_witness :
    let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
    let S := StronglyContinuousSemigroup.ofBounded A
    let eval : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
    let v : Fin 2 → ℝ := fun _ ↦ 1
    IsPosSemigroup eval S ∧
      IsGeneratorBoundedBelow eval S (fun _ ↦ 2) ∧
      ¬ IsGeneratorBoundedBelow eval S (fun _ ↦ 3) ∧
      (∀ (n : ℕ) (hx : v ∈ S.generator.domainPow n),
        S.generatorPow n v hx = fun _ ↦ (2 : ℝ) ^ n) := by
  intro A S eval v
  have hdom : ∀ (n : ℕ) (y : Fin 2 → ℝ), y ∈ S.generator.domainPow n := by
    intro n y
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
        refine LinearPMap.mem_domainPow_succ.mpr ⟨?_, ih _⟩
        rw [StronglyContinuousSemigroup.generator_domain,
          StronglyContinuousSemigroup.ofBounded_domain_eq_top]
        trivial
  have hgen : ∀ (x : Fin 2 → ℝ) (hx : x ∈ S.generator.domain),
      S.generator ⟨x, hx⟩ = (2 : ℝ) • x := fun x hx ↦ by
    have heq : S.generator = (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toPMap ⊤ :=
      StronglyContinuousSemigroup.ofBounded_generator A
    have hval : S.generator ⟨x, hx⟩ = A x := by
      have hx' : x ∈ ((A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toPMap ⊤).domain := by trivial
      calc S.generator ⟨x, hx⟩
          = ((A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toPMap ⊤) ⟨x, hx'⟩ := by
            revert hx; rw [heq]; intro hx; rfl
        _ = A x := rfl
    rw [hval]
    simp [A]
  refine ⟨fun t x hx i ↦ ?_, fun x hx _ i ↦ ?_, fun hbb3 ↦ ?_, fun n hx ↦ ?_⟩
  · rw [StronglyContinuousSemigroup.ofBounded_apply_apply]
    have hsmul : (t : ℝ) • A = ((t : ℝ) * 2) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      simp [A, smul_smul]
    have hact :
        (((t : ℝ) * 2) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x = ((t : ℝ) * 2) • x := by simp
    have hexp : NormedSpace.exp (((t : ℝ) * 2) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x =
        Real.exp ((t : ℝ) * 2) • x := by
      rw [Real.exp_eq_exp_ℝ]
      exact ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hact
    rw [hsmul, hexp]
    simpa [eval] using mul_nonneg (Real.exp_pos _).le (hx i)
  · rw [hgen x (by rwa [S.generator_domain])]
    simp [eval]
  · have hvdom : v ∈ S.domain := by
      rw [StronglyContinuousSemigroup.ofBounded_domain_eq_top]; trivial
    have h3 := hbb3 v hvdom (fun _ ↦ by simp [eval, v]) 0
    rw [hgen v (by rwa [S.generator_domain])] at h3
    simp [eval, v] at h3
    norm_num at h3
  · induction n with
    | zero => simp [v]
    | succ n ih =>
        rw [StronglyContinuousSemigroup.generatorPow_succ]
        have h1 : S.generator ⟨v, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩ =
            (2 : ℝ) • v := hgen v (LinearPMap.domainPow_succ_le_domain S.generator n hx)
        have hcongr : S.generatorPow n
            (S.generator ⟨v, LinearPMap.domainPow_succ_le_domain S.generator n hx⟩)
            (LinearPMap.apply_mem_domainPow hx) =
            S.generatorPow n ((2 : ℝ) • v) ((S.generator.domainPow n).smul_mem 2 (hdom n v)) :=
          S.generatorPow_congr h1
        rw [hcongr, S.generatorPow_smul_vec n 2 v (hdom n v), ih (hdom n v)]
        ext i
        simp [pow_succ']

/-- Negative witness on `Fin 2 → ℝ`: the shear semigroup generated by
`A (x₀, x₁) = (-x₁, 0)` (with `A^2 = 0`, `exp (t A) (x₀, x₁) = (x₀ - t x₁, x₁)`)
fails `IsPosSemigroup` relative to coordinate evaluations `eval i x = x i`. -/
theorem not_isPosSemigroup_negative_witness :
    let eval : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
    let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v ↦ ![-(v 1), 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
        cont := by fun_prop }
    ¬ IsPosSemigroup eval (StronglyContinuousSemigroup.ofBounded A) := by
  intro eval A hpos
  have hA2 : A ^ 2 = 0 := by
    ext v i
    fin_cases i <;> simp [A, pow_two]
  have hexp1 : NormedSpace.exp ((1 : ℝ) • A) = 1 + A := by
    rw [one_smul, NormedSpace.exp_eq_tsum ℝ]
    have hterm :
        ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → ((n.factorial : ℝ)⁻¹ • A ^ n) = 0 := by
      intro n hn
      have hn2 : 2 ≤ n := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      rw [pow_add, hA2, mul_zero, smul_zero]
    dsimp only
    rw [tsum_eq_sum hterm, Finset.sum_pair zero_ne_one]
    simp
  have hnonneg : ∀ w : Fin 2, 0 ≤ eval w ![0, 1] := fun w ↦ by
    fin_cases w <;> simp [eval]
  have h0 := hpos 1 ![0, 1] hnonneg 0
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply, NNReal.coe_one, hexp1] at h0
  simp [eval, A] at h0
  norm_num at h0

/-- Positive and negative witnesses for `IsCone` and `IsNaturalCone` on `Fin 2 → ℝ`:
nonnegative functions form a cone and bounded functions form a natural cone, whereas the
singleton `{fun _ ↦ 1}` is not a cone and `{0}` is not a natural cone. -/
theorem cone_and_naturalCone_witnesses :
    let posCone : Set (Fin 2 → ℝ) := { f | ∀ i, 0 ≤ f i }
    let bddSet : Set (Fin 2 → ℝ) := { f | BddAbove (Set.range fun i ↦ |f i|) }
    IsCone posCone ∧ ¬ IsCone ({fun _ : Fin 2 ↦ (1 : ℝ)} : Set (Fin 2 → ℝ)) ∧
      IsNaturalCone Set.univ bddSet ∧ ¬ IsNaturalCone Set.univ ({0} : Set (Fin 2 → ℝ)) := by
  intro posCone bddSet
  refine ⟨⟨fun _ ↦ le_rfl, fun c hc f hf i ↦ mul_nonneg hc (hf i)⟩, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h.1 0
    simp at h0
  · refine ⟨fun f hf ↦ ⟨trivial, ?_⟩, fun f hf ↦ hf.2⟩
    obtain ⟨M, hM⟩ := hf.2
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [abs_of_nonneg (hf.1 i)]
    exact hM ⟨i, rfl⟩
  · intro h
    have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Set.univ ∩ ({0} : Set (Fin 2 → ℝ)) :=
      h.1 ⟨fun _ ↦ zero_le_one, ⟨1, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩⟩
    have h0 := congr_fun h1.2 0
    simp at h0

end Witnesses

end TauCeti.Semigroups
