module

public import PaperLib.Analysis.Semigroups.SpectralPersistence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

import PaperLib.Analysis.Semigroups.Balakrishnan.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds

/-!
# Fractional Powers of `P = I - R(1, A)` for Uniformly Bounded `C₀`-Semigroups

This module constructs and analyzes the fractional powers $P^r$ ($r \ge 0$) of the bounded
sectorial operator $P \coloneqq I - R(1, A) = -A R(1, A)$ associated with a uniformly bounded
complex-linear $C_0$-semigroup $(S(t))_{t \ge 0}$ on a complex Banach space $X$, without assuming
$0 \in \rho(A)$:

* `TauCeti.Semigroups.StronglyContinuousSemigroup.opP`: the bounded complex-linear operator
  $P = I - R(1, A)$.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolventP`: the resolvent
  $R_P(s) = (s + 1)^{-1} I + (s + 1)^{-2} R(s / (s + 1), A)$ of $-P$ for $s > 0$, satisfying
  $(s I + P) R_P(s) = R_P(s) (s I + P) = I$, $\|R_P(s)\| \le (1 + M) / s$, and
  $\|P R_P(s)\| \le 2 + M$.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.opPPowFrac` and
  `TauCeti.Semigroups.StronglyContinuousSemigroup.opPPow`: the fractional powers $P^\theta$
  ($0 < \theta < 1$) defined via the Balakrishnan integral
  $$P^\theta = \frac{\sin(\pi\theta)}{\pi} \int_0^\infty s^{\theta - 1} P R_P(s)\,\mathrm{d}s,$$
  and general powers $P^r = P^{\lfloor r \rfloor} P^{r - \lfloor r \rfloor}$ for $r \ge 0$.
* Sub-unit composition identity $P^\theta \circ P^{1 - \theta} = P$ (`opPPowFrac_comp_sub_one`)
  proved by realizing $-P$ as the generator of the uniformly bounded semigroup
  $T_P(t) = e^{-t} e^{t R(1, A)}$ (growth bound $(0, M)$ by Hille–Yosida power bounds) and passing
  to the limit $\varepsilon \downarrow 0$ in Balakrishnan's composition law for the shifted
  semigroup $T_P^\varepsilon(t) = e^{-\varepsilon t} T_P(t)$.
* Sub-unit moment inequality (`norm_opPPowFrac_apply_le`), higher-order moment interpolation
  (`norm_opP_apply_le_interp`), integer-power divisibility (`opP_pow_eq_comp_opPPow`),
  commutativity with resolvents and the semigroup, and concrete nontrivial witnesses on
  exponentially damped identity semigroups (`opPPow_expShift_one_id`,
  `opPPow_expShift_one_id_complex`).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.opP`, `opP_def`, `opP_apply`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolventP`, `resolventP_def`,
  `resolventP_apply`, `resolventP_identities`, `norm_resolventP_le`,
  `norm_opP_comp_resolventP_le`, `continuousOn_resolventP`,
  `integrableOn_rpow_sub_one_smul_opP_resolventP`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.opPPowFrac`, `opPPowFrac_def`,
  `opPPowFrac_apply`, `norm_opPPowFrac_apply_le`, `opPPowFrac_comp_sub_one`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.opPPow`, `opPPow_def`, `opPPow_natCast`,
  `opPPow_zero`, `opPPow_one`, `opPPow_of_neg`, `opPPow_eq_opPPowFrac`,
  `norm_opP_apply_le_interp`, `opP_pow_eq_comp_opPPow`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_expShift_eq`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_opP_comm`,
  `resolvent_opPPowFrac_comm`, `resolvent_opPPow_comm`, `realOperator_opP_comm`,
  `realOperator_opPPowFrac_comm`, `realOperator_opPPow_comm`
* `Semigroups.BattyChillTomilov.opP_expShift_one_id`,
  `Semigroups.BattyChillTomilov.opPPowFrac_expShift_one_id`,
  `Semigroups.BattyChillTomilov.opPPow_expShift_one_id`,
  `Semigroups.BattyChillTomilov.opPPow_expShift_one_id_complex`

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Section 1: Scalar integrability helper -/

section ScalarHelper

private lemma integrableOn_rpow_sub_one_div_add_Ioi {θ a : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) : IntegrableOn (fun s : ℝ ↦ s ^ (θ - 1) / (a + s)) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioo 0 a ∪ Ici a from Set.ext fun x ↦
    ⟨fun hx ↦ (lt_or_ge x a).imp (⟨hx, ·⟩) fun hax ↦ hax,
     fun h ↦ h.elim And.left (lt_of_lt_of_le ha)⟩]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ ↦ a⁻¹ * s ^ (θ - 1)) (Ioo 0 a) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul a⁻¹
    refine h1.mono' (ContinuousOn.aestronglyMeasurable (fun s hs ↦
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs.1.ne')).div
        (continuousAt_const.add continuousAt_id)
        (show a + s ≠ 0 by linarith [hs.1])).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) (by linarith [hs.1])),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (by linarith [hs.1]))
      (Real.rpow_nonneg hs.1.le _)
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : θ - 2 < -1) ha).mono'
      (ContinuousOn.aestronglyMeasurable (fun s hs ↦
        ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (lt_trans ha hs).ne')).div
          (continuousAt_const.add continuousAt_id)
          (show a + s ≠ 0 by linarith [mem_Ioi.mp hs])).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans ha hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)),
      show θ - 2 = (θ - 1) - 1 by ring, Real.rpow_sub hs0 (θ - 1) 1, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hs0 (by linarith)

end ScalarHelper

/-! ### Section 2: Core definitions and algebraic identities -/

section BasicDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The bounded complex-linear operator `P = I - R(1, A)` associated with a complex-linear
`C₀`-semigroup `S` on a complex normed space `X`. -/
def opP (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) : X →L[ℂ] X :=
  (1 : X →L[ℂ] X) - LinearPMap.resolvent (S.complexGenerator hS) 1

/-- Definitional unfolding of `StronglyContinuousSemigroup.opP`. -/
theorem opP_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.opP hS = (1 : X →L[ℂ] X) - LinearPMap.resolvent (S.complexGenerator hS) 1 := (rfl)

/-- Pointwise evaluation of `StronglyContinuousSemigroup.opP`. -/
@[simp, grind =]
theorem opP_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (x : X) :
    S.opP hS x = x - LinearPMap.resolvent (S.complexGenerator hS) 1 x := (rfl)

/-- The resolvent `R_P(s) = (s + 1)⁻¹ I + (s + 1)⁻² R(s / (s + 1), A)` of `-P` for `s : ℝ`
(agreeing with `(s I + P)⁻¹` whenever `S` is uniformly bounded and `s > 0`). -/
def resolventP (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (s : ℝ) :
    X →L[ℂ] X :=
  (((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) +
    ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) •
      LinearPMap.resolvent (S.complexGenerator hS) (((s / (s + 1) : ℝ) : ℂ))

/-- Definitional unfolding of `StronglyContinuousSemigroup.resolventP`. -/
theorem resolventP_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (s : ℝ) :
    S.resolventP hS s =
      (((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) +
        ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) •
          LinearPMap.resolvent (S.complexGenerator hS) (((s / (s + 1) : ℝ) : ℂ)) := (rfl)

/-- Pointwise evaluation of `StronglyContinuousSemigroup.resolventP`. -/
@[simp, grind =]
theorem resolventP_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (s : ℝ) (x : X) :
    S.resolventP hS s x =
      (((s + 1)⁻¹ : ℝ) : ℂ) • x +
        ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) •
          LinearPMap.resolvent (S.complexGenerator hS) (((s / (s + 1) : ℝ) : ℂ)) x := (rfl)

/-- Fractional power `P ^ θ` defined via the Balakrishnan resolvent integral
`(sin (π θ) / π) • ∫ s in Ioi 0, s ^ (θ - 1) • (P ∘L R_P(s))` (representing `P ^ θ` for
`0 < θ < 1` when `S` is uniformly bounded on a Banach space). -/
def opPPowFrac (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (θ : ℝ) :
    X →L[ℂ] X :=
  (Real.sin (Real.pi * θ) / Real.pi) •
    ∫ s in Ioi (0 : ℝ), (s ^ (θ - 1) : ℝ) • (S.opP hS ∘L S.resolventP hS s)

/-- Definitional unfolding of `StronglyContinuousSemigroup.opPPowFrac`. -/
theorem opPPowFrac_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (θ : ℝ) :
    S.opPPowFrac hS θ =
      (Real.sin (Real.pi * θ) / Real.pi) •
        ∫ s in Ioi (0 : ℝ), (s ^ (θ - 1) : ℝ) • (S.opP hS ∘L S.resolventP hS s) := (rfl)

/-- General fractional power `P ^ r` for `r ≥ 0` (and `0` for `r < 0`), defined as `P ^ ⌊r⌋₊`
when `r ∈ ℕ` and `(P ^ ⌊r⌋₊) ∘L P ^ (r - ⌊r⌋₊)` otherwise. -/
def opPPow (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (r : ℝ) :
    X →L[ℂ] X :=
  if r < 0 then 0
  else if r - (⌊r⌋₊ : ℝ) = 0 then S.opP hS ^ ⌊r⌋₊
  else (S.opP hS ^ ⌊r⌋₊) ∘L S.opPPowFrac hS (r - (⌊r⌋₊ : ℝ))

/-- Definitional unfolding of `StronglyContinuousSemigroup.opPPow`. -/
theorem opPPow_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (r : ℝ) :
    S.opPPow hS r =
      if r < 0 then 0
      else if r - (⌊r⌋₊ : ℝ) = 0 then S.opP hS ^ ⌊r⌋₊
      else (S.opP hS ^ ⌊r⌋₊) ∘L S.opPPowFrac hS (r - (⌊r⌋₊ : ℝ)) := (rfl)

/-- At natural integer exponents `n : ℕ`, `opPPow S hS n = P ^ n`. -/
@[simp, grind =]
theorem opPPow_natCast (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (n : ℕ) :
    S.opPPow hS (n : ℝ) = S.opP hS ^ n := by
  simp [opPPow, not_lt.mpr (Nat.cast_nonneg n)]

/-- At `r = 0`, `opPPow S hS 0 = 1`. -/
@[simp, grind =]
theorem opPPow_zero (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.opPPow hS 0 = 1 := by
  simpa using S.opPPow_natCast hS 0

/-- At `r = 1`, `opPPow S hS 1 = P`. -/
@[simp, grind =]
theorem opPPow_one (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.opPPow hS 1 = S.opP hS := by
  simpa using S.opPPow_natCast hS 1

/-- For negative exponents `r < 0`, `opPPow S hS r = 0`. -/
theorem opPPow_of_neg (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {r : ℝ} (hr : r < 0) : S.opPPow hS r = 0 := by
  simp [opPPow, hr]

/-- For sub-unit exponents `0 < r < 1`, `opPPow S hS r` coincides with `opPPowFrac S hS r`. -/
theorem opPPow_eq_opPPowFrac (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : S.opPPow hS r = S.opPPowFrac hS r := by
  have hfl : ⌊r⌋₊ = 0 := Nat.floor_eq_zero.mpr hr1
  simp [opPPow, not_lt.mpr hr0.le, hfl, hr0.ne', ContinuousLinearMap.one_def]

/-- For a complex-linear `C₀`-semigroup `S` on a complex normed space `X` and any `r : ℝ`, the
complex generator of the exponentially shifted semigroup `S.expShift r` is
`LinearPMap.subScalar (S.complexGenerator hS) (r : ℂ)`. -/
theorem complexGenerator_expShift_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (r : ℝ) :
    (S.expShift r).complexGenerator (hS.expShift r) =
      LinearPMap.subScalar (S.complexGenerator hS) (r : ℂ) := by
  refine StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
  rw [S.generator_expShift r]
  refine LinearPMap.ext (by ext; simp) fun x hx hy ↦ ?_
  rw [LinearPMap.restrictScalars_apply, LinearPMap.subScalar_apply, LinearPMap.subScalar_apply,
    S.complexGenerator_apply hS, Complex.coe_smul]

end BasicDefs

/-! ### Section 3: Resolvent bounds, integrability, moment inequality, and commutativity -/

section ResolventAndMoment

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Left and right inverse identities for `resolventP S hS s = (s I + P)⁻¹`, together with the
resulting identities for `P ∘L R_P(s)` and `R_P(s) ∘L P`, for a complex-linear `C₀`-semigroup `S`
with growth bound `(0, M)` on a complex Banach space `X` and every `s > 0`. -/
theorem resolventP_identities (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) {s : ℝ} (hs : 0 < s) :
    ((s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS) ∘L S.resolventP hS s = 1 ∧
      S.resolventP hS s ∘L ((s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS) = 1 ∧
      S.opP hS ∘L S.resolventP hS s = 1 - (s : ℂ) • S.resolventP hS s ∧
      S.resolventP hS s ∘L S.opP hS = 1 - (s : ℂ) • S.resolventP hS s := by
  set A := S.complexGenerator hS; set R1 := A.resolvent 1; set μ : ℝ := s / (s + 1)
  have hs1 : 0 < s + 1 := by linarith
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  have hμ_mem : (μ : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb
      (by rw [Complex.ofReal_re]; exact div_pos hs hs1)
  set Rμ := A.resolvent (μ : ℂ)
  have hres1 : R1 ∘L Rμ = (((s + 1 : ℝ) : ℂ)) • (Rμ - R1) := by
    have h := LinearPMap.resolvent_sub_resolvent h1_mem hμ_mem
    have hμ_sub : (μ : ℂ) - 1 = -((((s + 1)⁻¹ : ℝ) : ℂ)) := by
      have hreal : μ - 1 = -(s + 1)⁻¹ := by dsimp [μ]; field_simp [hs1.ne']; ring
      exact_mod_cast hreal
    rw [hμ_sub] at h
    have hneg : Rμ - R1 = ((((s + 1)⁻¹ : ℝ) : ℂ)) • (R1 ∘L Rμ) := by
      rw [← neg_sub R1 Rμ, h, neg_smul, neg_neg]
    rw [hneg, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs1.ne', Complex.ofReal_one,
      one_smul]
  have hcomm : Rμ ∘L R1 = R1 ∘L Rμ := LinearPMap.resolvent_comm hμ_mem h1_mem
  have hsp : (s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS =
      (((s + 1 : ℝ) : ℂ)) • (1 : X →L[ℂ] X) - R1 := by
    dsimp only [opP, R1, A]; push_cast; module
  have hc1 : (((s + 1 : ℝ) : ℂ)) * (((s + 1)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs1.ne', Complex.ofReal_one]
  have hc2 : (((s + 1 : ℝ) : ℂ)) * ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) = (((s + 1)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hs1.ne']
  have hleft : ((s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS) ∘L S.resolventP hS s = 1 := by
    rw [hsp]; dsimp only [resolventP]
    have hcomp1 : ((((s + 1 : ℝ) : ℂ)) • (1 : X →L[ℂ] X)) ∘L
        ((((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) + ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) • Rμ) =
        (1 : X →L[ℂ] X) + (((s + 1)⁻¹ : ℝ) : ℂ) • Rμ := by
      ext x; simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self,
        smul_add, smul_smul, hc1, hc2, one_smul]
    have hcomp2 : R1 ∘L
        ((((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) + ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) • Rμ) =
        (((s + 1)⁻¹ : ℝ) : ℂ) • Rμ := by
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.one_def,
        ContinuousLinearMap.comp_id, hres1, smul_smul, mul_comm, hc2, smul_sub]; module
    change ((((s + 1 : ℝ) : ℂ)) • (1 : X →L[ℂ] X) - R1) ∘L
        ((((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) + ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) • Rμ) = 1
    rw [ContinuousLinearMap.sub_comp, hcomp1, hcomp2, add_sub_cancel_right]
  have hright : S.resolventP hS s ∘L ((s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS) = 1 := by
    have hcomm_rp : S.resolventP hS s ∘L ((s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS) =
        ((s : ℂ) • (1 : X →L[ℂ] X) + S.opP hS) ∘L S.resolventP hS s := by
      rw [hsp]
      change ((((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) + ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) • Rμ) ∘L
          ((((s + 1 : ℝ) : ℂ)) • (1 : X →L[ℂ] X) - R1) =
        ((((s + 1 : ℝ) : ℂ)) • (1 : X →L[ℂ] X) - R1) ∘L
          ((((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) + ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) • Rμ)
      simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
        hcomm]
      module
    rw [hcomm_rp, hleft]
  refine ⟨hleft, hright, eq_sub_of_add_eq' ?_, eq_sub_of_add_eq' ?_⟩
  · simpa only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using hleft
  · simpa only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] using hright

/-- Resolvent norm estimate `‖R_P(s)‖ ≤ (1 + M) / s` for a complex-linear `C₀`-semigroup `S` with
growth bound `(0, M)` on a complex Banach space `X` and every `s > 0`. -/
theorem norm_resolventP_le (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {s : ℝ} (hs : 0 < s) :
    ‖S.resolventP hS s‖ ≤ (1 + M) / s := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le; have hs1 : 0 < s + 1 := by linarith
  have hhy : ‖LinearPMap.resolvent (S.complexGenerator hS) ((s / (s + 1) : ℝ) : ℂ)‖ ≤
      M / (s / (s + 1)) := by
    have h := S.norm_resolvent_complexGenerator_le hS hb
      (by rw [Complex.ofReal_re]; exact div_pos hs hs1)
    rwa [Complex.ofReal_re, sub_zero] at h
  dsimp only [resolventP]
  calc ‖(((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) +
          ((((s + 1) ^ 2)⁻¹ : ℝ) : ℂ) •
            LinearPMap.resolvent (S.complexGenerator hS) ((s / (s + 1) : ℝ) : ℂ)‖
      ≤ (s + 1)⁻¹ * 1 + ((s + 1) ^ 2)⁻¹ * (M / (s / (s + 1))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs1.le)]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hhy (by positivity)
    _ ≤ (1 + M) / s := by
        rw [mul_one, show ((s + 1) ^ 2)⁻¹ * (M / (s / (s + 1))) = M / (s * (s + 1)) by
          field_simp [hs.ne', hs1.ne']]
        have h1 : (s + 1)⁻¹ ≤ 1 / s := by rw [one_div]; exact inv_anti₀ hs (by linarith)
        have h2 : M / (s * (s + 1)) ≤ M / s :=
          div_le_div_of_nonneg_left hM_pos.le hs (by nlinarith)
        linarith [show (1 + M) / s = 1 / s + M / s by ring]

/-- Uniform bound `‖P ∘L R_P(s)‖ ≤ 2 + M` for a complex-linear `C₀`-semigroup `S` with growth
bound `(0, M)` on a complex Banach space `X` and every `s > 0`. -/
theorem norm_opP_comp_resolventP_le (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) {s : ℝ} (hs : 0 < s) :
    ‖S.opP hS ∘L S.resolventP hS s‖ ≤ 2 + M := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  rw [(S.resolventP_identities hS hb hs).2.2.1]
  calc ‖(1 : X →L[ℂ] X) - (s : ℂ) • S.resolventP hS s‖ ≤ 1 + s * ((1 + M) / s) := by
        refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact mul_le_mul_of_nonneg_left (S.norm_resolventP_le hS hb hs) hs.le
    _ = 2 + M := by field_simp [hs.ne']; ring

/-- Operator-norm continuity of `s ↦ R_P(s)` on `(0, ∞)` for a complex-linear `C₀`-semigroup `S`
with growth bound `(0, M)` on a complex Banach space `X`. -/
theorem continuousOn_resolventP (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    ContinuousOn (S.resolventP hS) (Ioi 0) := by
  intro s hs; have hs0 : 0 < s := mem_Ioi.mp hs; have hs1 : 0 < s + 1 := by linarith
  have hμ_mem := S.mem_continuousResolventSet_complexGenerator hS hb
    (by rw [Complex.ofReal_re]; exact div_pos hs0 hs1)
  have h1 : ContinuousAt (fun u : ℝ ↦ (((u + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X)) s :=
    (Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_id.add continuousAt_const).inv₀ hs1.ne')).smul continuousAt_const
  have h2_sc : ContinuousAt (fun u : ℝ ↦ ((((u + 1) ^ 2)⁻¹ : ℝ) : ℂ)) s :=
    Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_id.add continuousAt_const).pow 2).inv₀ (pow_ne_zero 2 hs1.ne'))
  have h2_res : ContinuousAt
      (fun u : ℝ ↦ LinearPMap.resolvent (S.complexGenerator hS) ((u / (u + 1) : ℝ) : ℂ)) s :=
    ContinuousAt.comp (f := fun u : ℝ ↦ ((u / (u + 1) : ℝ) : ℂ))
      (LinearPMap.analyticOnNhd_resolvent _ _ hμ_mem).continuousAt
      (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_id.div (continuousAt_id.add continuousAt_const) hs1.ne'))
  exact (h1.add (h2_sc.smul h2_res)).continuousWithinAt

/-- Operator-norm Bochner integrability of `s ↦ s ^ (θ - 1) • (P ∘L R_P(s))` on `(0, ∞)` for a
complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space `X` and
every `0 < θ < 1`. -/
theorem integrableOn_rpow_sub_one_smul_opP_resolventP (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IntegrableOn (fun s : ℝ ↦ (s ^ (θ - 1) : ℝ) • (S.opP hS ∘L S.resolventP hS s)) (Ioi 0) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set C₀ : ℝ := 2 * (2 + M + (1 + M) * ‖S.opP hS‖)
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (s ^ (θ - 1) : ℝ) • (S.opP hS ∘L S.resolventP hS s))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    have hcL := (ContinuousLinearMap.compL ℂ X X X (S.opP hS)).continuous.continuousAt
      (x := S.resolventP hS s)
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (mem_Ioi.mp hs).ne')).continuousWithinAt.smul
      (hcL.comp_continuousWithinAt (S.continuousOn_resolventP hS hb s hs))
  refine ((integrableOn_rpow_sub_one_div_add_Ioi hθ0 hθ1 zero_lt_one).const_mul C₀).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
  have hbd : ‖S.opP hS ∘L S.resolventP hS s‖ ≤ C₀ / (1 + s) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases hs1 : s ≤ 1
    · exact (mul_le_mul (S.norm_opP_comp_resolventP_le hS hb hs0) (by linarith : 1 + s ≤ 2)
        (by positivity) (by positivity)).trans (by dsimp [C₀]; nlinarith [norm_nonneg (S.opP hS)])
    · push Not at hs1
      have h2 : ‖S.opP hS ∘L S.resolventP hS s‖ ≤ (1 + M) * ‖S.opP hS‖ / s :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left (S.norm_resolventP_le hS hb hs0) (norm_nonneg _)).trans_eq
            (by ring))
      calc ‖S.opP hS ∘L S.resolventP hS s‖ * (1 + s)
          ≤ ((1 + M) * ‖S.opP hS‖ / s) * (2 * s) :=
            mul_le_mul h2 (by linarith) (by positivity) (by positivity)
        _ = 2 * ((1 + M) * ‖S.opP hS‖) := by field_simp [hs0.ne']
        _ ≤ C₀ := by dsimp [C₀]; linarith
  exact (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)

/-- Pointwise Bochner-integral evaluation of `opPPowFrac S hS θ x` for a complex-linear
`C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space `X` and `0 < θ < 1`. -/
theorem opPPowFrac_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : X) :
    S.opPPowFrac hS θ x =
      (Real.sin (Real.pi * θ) / Real.pi) •
        ∫ s in Ioi (0 : ℝ), (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s x)) := by
  dsimp only [opPPowFrac]; rw [smul_apply]; congr 1
  exact (((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).integral_comp_comm
    (S.integrableOn_rpow_sub_one_smul_opP_resolventP hS hb hθ0 hθ1)).symm

/-- Sub-unit moment inequality for `P ^ θ`: for a complex-linear `C₀`-semigroup `S` with growth
bound `(0, M)` on a complex Banach space `X`, `0 < θ < 1`, and every `y : X`,
`‖P ^ θ y‖ ≤ (3 + 2 * M) * ‖P y‖ ^ θ * ‖y‖ ^ (1 - θ)`. -/
theorem norm_opPPowFrac_apply_le (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : X) :
    ‖S.opPPowFrac hS θ y‖ ≤ (3 + 2 * M) * ‖S.opP hS y‖ ^ θ * ‖y‖ ^ (1 - θ) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  by_cases hPy0 : S.opP hS y = 0
  · have hzero : S.opPPowFrac hS θ y = 0 := by
      rw [S.opPPowFrac_apply hS hb hθ0 hθ1 y]
      have hcongr :
          ∫ s in Ioi (0 : ℝ), (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s y)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have h := (S.resolventP_identities hS hb (mem_Ioi.mp hs)).2.2
        have hcomm_y : S.opP hS (S.resolventP hS s y) = S.resolventP hS s (S.opP hS y) :=
          congrArg (· y) (h.1.trans h.2.symm)
        rw [hcomm_y, hPy0, ContinuousLinearMap.map_zero, smul_zero]
      rw [hcongr, smul_zero]
    rw [hzero, norm_zero]; positivity
  have hPy_pos : 0 < ‖S.opP hS y‖ := norm_pos_iff.mpr hPy0
  have hy_pos : 0 < ‖y‖ :=
    norm_pos_iff.mpr fun hy0 ↦ hPy0 (by rw [hy0, ContinuousLinearMap.map_zero])
  set δ : ℝ := ‖S.opP hS y‖ / ‖y‖; have hδ_pos : 0 < δ := div_pos hPy_pos hy_pos
  have hsin_pos : 0 < Real.sin (Real.pi * θ) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) Real.pi_pos
  rw [S.opPPowFrac_apply hS hb hθ0 hθ1 y, norm_smul, Real.norm_of_nonneg hsin_pos.le]
  have hint_vec : IntegrableOn
      (fun s : ℝ ↦ (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s y))) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ X y).restrictScalars ℝ).integrable_comp
      (S.integrableOn_rpow_sub_one_smul_opP_resolventP hS hb hθ0 hθ1)
  rw [show Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ from (Ioc_union_Ioi_eq_Ioi hδ_pos.le).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_vec.mono_set Ioc_subset_Ioi_self) (hint_vec.mono_set (Ioi_subset_Ioi hδ_pos.le))]
  have hpart1 : ‖∫ s in Ioc 0 δ, (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s y))‖ ≤
      (2 + M) * ‖y‖ * (δ ^ θ / θ) := by
    have hint1 : IntegrableOn (fun s : ℝ ↦ (2 + M) * ‖y‖ * s ^ (θ - 1)) (Ioc 0 δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    refine (norm_integral_le_of_norm_le hint1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      have hnorm : ‖S.opP hS (S.resolventP hS s y)‖ ≤ (2 + M) * ‖y‖ :=
        ((S.opP hS ∘L S.resolventP hS s).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (S.norm_opP_comp_resolventP_le hS hb hs.1) hy_pos.le)
      exact (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hs.1.le _)).trans_eq (by ring)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < θ - 1)),
        Real.zero_rpow (by linarith : θ - 1 + 1 ≠ 0), sub_zero, show θ - 1 + 1 = θ by ring]
  have hpart2 : ‖∫ s in Ioi δ, (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s y))‖ ≤
      (1 + M) * ‖S.opP hS y‖ * (δ ^ (θ - 1) / (1 - θ)) := by
    have hint2 := (integrableOn_Ioi_rpow_of_lt (by linarith : θ - 2 < -1) hδ_pos).const_mul
      ((1 + M) * ‖S.opP hS y‖)
    refine (norm_integral_le_of_norm_le hint2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans hδ_pos hs
      have h := (S.resolventP_identities hS hb hs0).2.2
      rw [show S.opP hS (S.resolventP hS s y) = S.resolventP hS s (S.opP hS y) from
          congrArg (· y) (h.1.trans h.2.symm),
        norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      have hnorm : ‖S.resolventP hS s (S.opP hS y)‖ ≤ ((1 + M) / s) * ‖S.opP hS y‖ :=
        ((S.resolventP hS s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (S.norm_resolventP_le hS hb hs0) hPy_pos.le)
      refine (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hs0.le _)).trans_eq ?_
      rw [show θ - 2 = (θ - 1) - 1 by ring, Real.rpow_sub hs0 (θ - 1) 1, Real.rpow_one]; ring
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hδ_pos,
        show θ - 2 + 1 = θ - 1 by ring, show -(δ ^ (θ - 1)) / (θ - 1) = δ ^ (θ - 1) / (1 - θ) by
          field_simp [h1θ.ne', (show θ - 1 ≠ 0 by linarith)]; ring]
  have hsin1 : (Real.sin (Real.pi * θ) / Real.pi) / θ ≤ 1 := by
    rw [div_le_one hθ0, div_le_iff₀ Real.pi_pos]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * θ)]
  have hsin2 : (Real.sin (Real.pi * θ) / Real.pi) / (1 - θ) ≤ 1 := by
    rw [div_le_one h1θ, div_le_iff₀ Real.pi_pos,
      show Real.pi * θ = Real.pi - Real.pi * (1 - θ) by ring, Real.sin_pi_sub]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * (1 - θ))]
  set Q := ‖S.opP hS y‖ ^ θ * ‖y‖ ^ (1 - θ)
  have hδ1 : ‖y‖ * δ ^ θ = Q := by
    dsimp [δ, Q]; rw [Real.div_rpow hPy_pos.le hy_pos.le]
    have hpow : ‖y‖ / ‖y‖ ^ θ = ‖y‖ ^ (1 - θ) := by rw [Real.rpow_sub hy_pos, Real.rpow_one]
    linear_combination ‖S.opP hS y‖ ^ θ * hpow
  have hδ2 : ‖S.opP hS y‖ * δ ^ (θ - 1) = Q := by
    dsimp [δ, Q]; rw [Real.div_rpow hPy_pos.le hy_pos.le]
    have hpow1 : ‖S.opP hS y‖ * ‖S.opP hS y‖ ^ (θ - 1) = ‖S.opP hS y‖ ^ θ := by
      rw [show θ - 1 = θ + (-1) by ring, Real.rpow_add hPy_pos, Real.rpow_neg_one]
      field_simp [hPy_pos.ne']
    have hpow2 : (‖y‖ ^ (θ - 1))⁻¹ = ‖y‖ ^ (1 - θ) := by
      rw [← Real.rpow_neg hy_pos.le]; congr 1; ring
    rw [div_eq_mul_inv, hpow2, ← mul_assoc, hpow1]
  calc (Real.sin (Real.pi * θ) / Real.pi) *
          ‖(∫ s in Ioc 0 δ, (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s y))) +
            ∫ s in Ioi δ, (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s y))‖
      ≤ ((Real.sin (Real.pi * θ) / Real.pi) / θ) * ((2 + M) * (‖y‖ * δ ^ θ)) +
          ((Real.sin (Real.pi * θ) / Real.pi) / (1 - θ)) *
            ((1 + M) * (‖S.opP hS y‖ * δ ^ (θ - 1))) :=
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2))
          hsin_pos.le).trans_eq (by ring)
    _ = ((Real.sin (Real.pi * θ) / Real.pi) / θ) * ((2 + M) * Q) +
          ((Real.sin (Real.pi * θ) / Real.pi) / (1 - θ)) * ((1 + M) * Q) := by rw [hδ1, hδ2]
    _ ≤ 1 * ((2 + M) * Q) + 1 * ((1 + M) * Q) := by gcongr
    _ = (3 + 2 * M) * ‖S.opP hS y‖ ^ θ * ‖y‖ ^ (1 - θ) := by dsimp [Q]; ring

/-- For a complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space
`X`, `R(z, A)` commutes with `P = I - R(1, A)` for every `z ∈ ρ(A)`. -/
theorem resolvent_opP_comm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) :
    LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.opP hS =
      S.opP hS ∘L LinearPMap.resolvent (S.complexGenerator hS) z := by
  have h1 : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  dsimp only [opP]
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    LinearPMap.resolvent_comm hz h1]

/-- For a complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space
`X`, `R(z, A)` commutes with `P ^ θ` for every `z ∈ ρ(A)` and `0 < θ < 1`. -/
theorem resolvent_opPPowFrac_comm (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.opPPowFrac hS θ =
      S.opPPowFrac hS θ ∘L LinearPMap.resolvent (S.complexGenerator hS) z := by
  set Rz := LinearPMap.resolvent (S.complexGenerator hS) z; ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    S.opPPowFrac_apply hS hb hθ0 hθ1 x, S.opPPowFrac_apply hS hb hθ0 hθ1,
    ← Complex.coe_smul, ← Complex.coe_smul, map_smul]; congr 1
  have hint : IntegrableOn
      (fun s : ℝ ↦ (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s x))) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).integrable_comp
      (S.integrableOn_rpow_sub_one_smul_opP_resolventP hS hb hθ0 hθ1)
  change (Rz.restrictScalars ℝ) _ = _
  rw [← (Rz.restrictScalars ℝ).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hμ : ((s / (s + 1) : ℝ) : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb
      (by rw [Complex.ofReal_re]; exact div_pos hs0 (by linarith))
  have hRz_RP : Rz ∘L S.resolventP hS s = S.resolventP hS s ∘L Rz := by
    dsimp only [resolventP]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      LinearPMap.resolvent_comm hz hμ]
  change Rz ((s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s x))) = _
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]; congr 1
  rw [show Rz (S.opP hS (S.resolventP hS s x)) = (Rz ∘L S.opP hS) (S.resolventP hS s x) from rfl,
    S.resolvent_opP_comm hS hb hz, ContinuousLinearMap.comp_apply,
    show Rz (S.resolventP hS s x) = (Rz ∘L S.resolventP hS s) x from rfl,
    hRz_RP, ContinuousLinearMap.comp_apply]

/-- For a complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space
`X`, `S(t)` commutes with `P = I - R(1, A)` for every `t : ℝ`. -/
theorem realOperator_opP_comm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) (t : ℝ) (x : X) :
    S.realOperator t (S.opP hS x) = S.opP hS (S.realOperator t x) := by
  have h1 : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  dsimp only [opP]; rw [sub_apply, sub_apply, ContinuousLinearMap.map_sub, one_apply_eq_self,
    one_apply_eq_self, S.realOperator_resolvent_comm hS h1 t x]

/-- For a complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space
`X`, `S(t)` commutes with `P ^ θ` for every `0 < θ < 1` and `t : ℝ`. -/
theorem realOperator_opPPowFrac_comm (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℝ) (x : X) :
    S.realOperator t (S.opPPowFrac hS θ x) = S.opPPowFrac hS θ (S.realOperator t x) := by
  rw [S.opPPowFrac_apply hS hb hθ0 hθ1 x, S.opPPowFrac_apply hS hb hθ0 hθ1, map_smul]; congr 1
  have hint : IntegrableOn
      (fun s : ℝ ↦ (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s x))) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).integrable_comp
      (S.integrableOn_rpow_sub_one_smul_opP_resolventP hS hb hθ0 hθ1)
  rw [← (S.realOperator t).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hμ : ((s / (s + 1) : ℝ) : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb
      (by rw [Complex.ofReal_re]; exact div_pos hs0 (by linarith))
  have hS_RP : S.realOperator t (S.resolventP hS s x) = S.resolventP hS s (S.realOperator t x) := by
    dsimp only [resolventP]
    rw [add_apply, add_apply, ContinuousLinearMap.map_add, smul_apply, smul_apply, smul_apply,
      smul_apply, hS.realOperator_map_smul, hS.realOperator_map_smul, one_apply_eq_self,
      one_apply_eq_self, S.realOperator_resolvent_comm hS hμ t x]
  change S.realOperator t ((s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s x))) = _
  rw [map_smul, S.realOperator_opP_comm hS hb t, hS_RP]

end ResolventAndMoment

/-! ### Section 4: Sub-unit composition law `P^θ ∘ P^{1 - θ} = P` -/

section CompositionLaw

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private def semigroupNegP (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    StronglyContinuousSemigroup X :=
  StronglyContinuousSemigroup.ofBounded ((-S.opP hS).restrictScalars ℝ)

private lemma semigroupNegP_isComplexLinear {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) : (semigroupNegP S hS).IsComplexLinear := by
  refine StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    (A := ((-S.opP hS) : X →ₗ[ℂ] X).toPMap ⊤) _ ?_
  dsimp only [semigroupNegP]; rw [StronglyContinuousSemigroup.ofBounded_generator]
  exact LinearPMap.ext (by ext; simp) fun _ _ _ ↦ by simp

private lemma semigroupNegP_complexGenerator {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) :
    (semigroupNegP S hS).complexGenerator (semigroupNegP_isComplexLinear hS) =
      ((-S.opP hS) : X →ₗ[ℂ] X).toPMap ⊤ := by
  refine StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
  dsimp only [semigroupNegP]; rw [StronglyContinuousSemigroup.ofBounded_generator]
  exact LinearPMap.ext (by ext; simp) fun _ _ _ ↦ by simp

private lemma semigroupNegP_hasGrowthBound {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    (semigroupNegP S hS).HasGrowthBound 0 M := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  dsimp only [semigroupNegP]; rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht]
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  set R1 : X →L[ℝ] X := (LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ
  have hnegP : t • (-S.opP hS).restrictScalars ℝ = (-t) • (1 : X →L[ℝ] X) + t • R1 := by
    ext x; simp [opP, R1]; module
  rw [hnegP, NormedSpace.exp_add_of_commute (Commute.one_left _ |>.smul_left _ |>.smul_right _)]
  have hpow : ∀ n : ℕ, ‖(t • R1) ^ n‖ ≤ M * t ^ n := fun n ↦ by
    rw [smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg ht n), mul_comm]
    have hR1_pow : ‖R1 ^ n‖ ≤ M := by
      have hcoe :
          R1 ^ n = ((LinearPMap.resolvent (S.complexGenerator hS) 1) ^ n).restrictScalars ℝ := by
        ext x; simp [R1, FunLike.coe_pow_eq_iterate]
      rw [hcoe, ContinuousLinearMap.norm_restrictScalars]
      simpa using S.norm_resolvent_complexGenerator_pow_le hS hb (by simp : (0 : ℝ) < (1 : ℂ).re) n
    exact mul_le_mul_of_nonneg_right hR1_pow (pow_nonneg ht n)
  calc ‖NormedSpace.exp ((-t) • (1 : X →L[ℝ] X)) * NormedSpace.exp (t • R1)‖
      ≤ ‖NormedSpace.exp ((-t) • (1 : X →L[ℝ] X))‖ * ‖NormedSpace.exp (t • R1)‖ := norm_mul_le _ _
    _ ≤ Real.exp (-t) * (M * Real.exp t) := by
        gcongr
        · exact TauCeti.norm_exp_smul_one_le ContinuousLinearMap.norm_id_le (-t)
        · exact TauCeti.norm_exp_le_mul_exp_of_norm_pow_le hpow
    _ = M * (Real.exp (-t) * Real.exp t) := by ring
    _ = M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma semigroupNegP_resolvent_eq {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) {s : ℝ} (hs : 0 < s) :
    LinearPMap.resolvent
      ((semigroupNegP S hS).complexGenerator (semigroupNegP_isComplexLinear hS)) (s : ℂ) =
        S.resolventP hS s := by
  rw [semigroupNegP_complexGenerator]
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun _ ↦ trivial, fun y ↦ ?_, fun x ↦ ?_⟩
  · have h := congrArg (· y) (S.resolventP_identities hS hb hs).1
    simpa [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, sub_eq_add_neg] using h
  · have h := congrArg (· (x : X)) (S.resolventP_identities hS hb hs).2.1
    change S.resolventP hS s ((s : ℂ) • (x : X) - (-S.opP hS) (x : X)) = (x : X)
    rw [neg_apply, sub_neg_eq_add]
    simpa only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self] using h

private lemma tendsto_opPPowFrac_shift {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto
      (fun ε : ℝ ↦ (Real.sin (Real.pi * r) / Real.pi) •
        ∫ s in Ioi (0 : ℝ),
          (s ^ (r - 1) : ℝ) • ((S.opP hS + (ε : ℂ) • (1 : X →L[ℂ] X)) ∘L S.resolventP hS (s + ε)))
      (𝓝[>] 0) (𝓝 (S.opPPowFrac hS r)) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  let Pε : ℝ → X →L[ℂ] X := fun ε ↦ S.opP hS + (ε : ℂ) • (1 : X →L[ℂ] X)
  dsimp only [opPPowFrac]; refine Tendsto.const_smul ?_ _
  set C₁ : ℝ := 2 * (2 + M + (1 + M) * (‖S.opP hS‖ + 1))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ C₁ * (s ^ (r - 1) / (1 + s))) ?_ ?_
    ((integrableOn_rpow_sub_one_div_add_Ioi hr0 hr1 zero_lt_one).const_mul C₁) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    have hcont_R : ContinuousAt (fun u : ℝ ↦ S.resolventP hS (u + ε)) s :=
      ContinuousAt.comp (f := fun u : ℝ ↦ u + ε)
        ((S.continuousOn_resolventP hS hb).continuousAt
          (Ioi_mem_nhds (add_pos (mem_Ioi.mp hs) hε0)))
        (continuousAt_id.add continuousAt_const)
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (mem_Ioi.mp hs).ne')).continuousWithinAt.smul
      ((ContinuousLinearMap.compL ℂ X X X (Pε ε)).continuous.continuousAt.comp
        hcont_R).continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1; have hε1 : ε < 1 := hε.2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hPεR : Pε ε ∘L S.resolventP hS (s + ε) = 1 - (s : ℂ) • S.resolventP hS (s + ε) := by
      have hid := (S.resolventP_identities hS hb (add_pos hs0 hε0)).1
      have hsplit : ((s + ε : ℝ) : ℂ) • (1 : X →L[ℂ] X) + S.opP hS =
          (s : ℂ) • (1 : X →L[ℂ] X) + Pε ε := by dsimp only [Pε]; push_cast; module
      rw [hsplit, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ← ContinuousLinearMap.one_def] at hid
      exact eq_sub_of_add_eq' hid
    have hbd : ‖Pε ε ∘L S.resolventP hS (s + ε)‖ ≤ C₁ / (1 + s) := by
      rw [le_div_iff₀ (by positivity)]
      by_cases hs1 : s ≤ 1
      · have hsm : ‖Pε ε ∘L S.resolventP hS (s + ε)‖ ≤ 2 + M := by
          rw [hPεR]
          calc ‖(1 : X →L[ℂ] X) - (s : ℂ) • S.resolventP hS (s + ε)‖
              ≤ 1 + s * ((1 + M) / (s + ε)) := by
                refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
                exact mul_le_mul_of_nonneg_left
                  (S.norm_resolventP_le hS hb (add_pos hs0 hε0)) hs0.le
            _ ≤ 1 + s * ((1 + M) / s) := by gcongr; linarith
            _ = 2 + M := by field_simp [hs0.ne']; ring
        exact (mul_le_mul hsm (by linarith : 1 + s ≤ 2) (by positivity) (by positivity)).trans
          (by dsimp [C₁]; nlinarith [norm_nonneg (S.opP hS)])
      · push Not at hs1
        have hPε_le : ‖Pε ε‖ ≤ ‖S.opP hS‖ + 1 := by
          dsimp only [Pε]
          calc ‖S.opP hS + (ε : ℂ) • (1 : X →L[ℂ] X)‖ ≤ ‖S.opP hS‖ + ε * 1 :=
                (norm_add_le _ _).trans (add_le_add le_rfl (by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
                  exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hε0.le))
            _ ≤ ‖S.opP hS‖ + 1 := by linarith
        have hbg : ‖Pε ε ∘L S.resolventP hS (s + ε)‖ ≤ (1 + M) * (‖S.opP hS‖ + 1) / s := by
          calc ‖Pε ε ∘L S.resolventP hS (s + ε)‖ ≤ (‖S.opP hS‖ + 1) * ((1 + M) / (s + ε)) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hPε_le
                  (S.norm_resolventP_le hS hb (add_pos hs0 hε0)) (norm_nonneg _) (by positivity))
            _ ≤ (‖S.opP hS‖ + 1) * ((1 + M) / s) := by gcongr; linarith
            _ = (1 + M) * (‖S.opP hS‖ + 1) / s := by ring
        calc ‖Pε ε ∘L S.resolventP hS (s + ε)‖ * (1 + s)
            ≤ ((1 + M) * (‖S.opP hS‖ + 1) / s) * (2 * s) :=
              mul_le_mul hbg (by linarith) (by positivity) (by positivity)
          _ = 2 * ((1 + M) * (‖S.opP hS‖ + 1)) := by field_simp [hs0.ne']
          _ ≤ C₁ := by dsimp [C₁]; linarith
    exact (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hPε_tend : Tendsto Pε (𝓝[>] 0) (𝓝 (S.opP hS)) := by
      have h : ContinuousAt Pε 0 :=
        continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).smul continuousAt_const)
      simpa [Pε] using (h.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    have hR_tend :
        Tendsto (fun ε : ℝ ↦ S.resolventP hS (s + ε)) (𝓝[>] 0) (𝓝 (S.resolventP hS s)) := by
      have hc : ContinuousAt (S.resolventP hS) (s + 0) :=
        (S.continuousOn_resolventP hS hb).continuousAt (Ioi_mem_nhds (by simpa using hs0))
      have hcomp := (ContinuousAt.comp (f := fun ε : ℝ ↦ s + ε) hc
        (continuousAt_const.add continuousAt_id)).continuousWithinAt (s := Ioi (0 : ℝ))
      simpa [Function.comp_def] using hcomp.tendsto
    exact tendsto_const_nhds.smul
      (((ContinuousLinearMap.compL ℂ X X X).continuous₂.tendsto _).comp
        (hPε_tend.prodMk_nhds hR_tend))

/-- Sub-unit composition law `P ^ θ ∘L P ^ (1 - θ) = P` for a complex-linear `C₀`-semigroup `S`
with growth bound `(0, M)` on a complex Banach space `X` and every `0 < θ < 1`. -/
theorem opPPowFrac_comp_sub_one (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    S.opPPowFrac hS θ ∘L S.opPPowFrac hS (1 - θ) = S.opP hS := by
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1; have h1θ1 : 1 - θ < 1 := by linarith
  set T := semigroupNegP S hS
  have hT_cl : T.IsComplexLinear := semigroupNegP_isComplexLinear hS
  have hT_hb : T.HasGrowthBound 0 M := semigroupNegP_hasGrowthBound hS hb
  let Pε : ℝ → X →L[ℂ] X := fun ε ↦ S.opP hS + (ε : ℂ) • (1 : X →L[ℂ] X)
  let F : ℝ → ℝ → X →L[ℂ] X := fun ε r ↦ (Real.sin (Real.pi * r) / Real.pi) •
    ∫ s in Ioi (0 : ℝ), (s ^ (r - 1) : ℝ) • (Pε ε ∘L S.resolventP hS (s + ε))
  have htend_lhs := ((ContinuousLinearMap.compL ℂ X X X).continuous₂.tendsto _).comp
    ((tendsto_opPPowFrac_shift hS hb hθ0 hθ1).prodMk_nhds
      (tendsto_opPPowFrac_shift hS hb h1θ0 h1θ1))
  have htend_rhs : Tendsto Pε (𝓝[>] 0) (𝓝 (S.opP hS)) := by
    have h : ContinuousAt Pε 0 :=
      continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).smul continuousAt_const)
    simpa [Pε] using (h.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  refine tendsto_nhds_unique (htend_lhs.congr' ?_) htend_rhs
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := mem_Ioi.mp hε
  set Tε := T.expShift ε; have hTε_cl : Tε.IsComplexLinear := hT_cl.expShift ε
  have hTε_hb_neg : Tε.HasGrowthBound (-ε) M := by simpa [Tε] using hT_hb.expShift (lambda := ε)
  have hTε_hb : Tε.HasGrowthBound 0 M := hTε_hb_neg.mono_omega (by linarith)
  have h0_mem : (0 : ℂ) ∈ (Tε.complexGenerator hTε_cl).continuousResolventSet :=
    Tε.mem_continuousResolventSet_complexGenerator hTε_cl hTε_hb_neg (by simp [hε0])
  have hres_Tε : ∀ {s : ℝ}, 0 ≤ s →
      LinearPMap.resolvent (Tε.complexGenerator hTε_cl) (s : ℂ) = S.resolventP hS (s + ε) := by
    intro s hs
    rw [T.complexGenerator_expShift_eq hT_cl ε,
      TauCeti.LinearPMap.resolvent_subScalar (A := T.complexGenerator hT_cl) (omega := (ε : ℂ))
        (lambda := (s : ℂ))
        (T.mem_continuousResolventSet_complexGenerator hT_cl hT_hb (by simp; linarith)),
      ← Complex.ofReal_add]
    exact semigroupNegP_resolvent_eq hS hb (by linarith)
  have hPε_invL : Pε ε ∘L S.resolventP hS ε = 1 := by
    have h := (S.resolventP_identities hS hb hε0).1; rwa [add_comm] at h
  have hPε_invR : S.resolventP hS ε ∘L Pε ε = 1 := by
    have h := (S.resolventP_identities hS hb hε0).2.1; rwa [add_comm] at h
  have hF_eq : ∀ {r : ℝ}, 0 < r → r < 1 →
      F ε r = Pε ε ∘L Tε.balakrishnanInv hTε_cl (1 - r) := fun {r} hr0 hr1 ↦ by
    have h1r0 : 0 < 1 - r := sub_pos.mpr hr1; have h1r1 : 1 - r < 1 := by linarith
    dsimp only [F]
    rw [Tε.balakrishnanInv_def hTε_cl (1 - r), ContinuousLinearMap.comp_smul,
      show Real.pi * (1 - r) = Real.pi - Real.pi * r by ring, Real.sin_pi_sub]; congr 1
    let L : (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) :=
      (ContinuousLinearMap.compL ℂ X X X (Pε ε)).restrictScalars ℝ
    have hint := Tε.integrableOn_rpow_neg_smul_resolvent hTε_cl hTε_hb h0_mem h1r0 h1r1
    change _ = L _; rw [← L.integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    change (s ^ (r - 1) : ℝ) • (Pε ε ∘L S.resolventP hS (s + ε)) =
      Pε ε ∘L ((s ^ (-(1 - r)) : ℝ) • LinearPMap.resolvent (Tε.complexGenerator hTε_cl) (s : ℂ))
    rw [ContinuousLinearMap.comp_smul, hres_Tε (mem_Ioi.mp hs).le, show -(1 - r) = r - 1 by ring]
  have hB_comm_R0 : Tε.balakrishnanInv hTε_cl (1 - θ) ∘L S.resolventP hS ε =
      S.resolventP hS ε ∘L Tε.balakrishnanInv hTε_cl (1 - θ) := by
    have h0_eq : S.resolventP hS ε = LinearPMap.resolvent (Tε.complexGenerator hTε_cl) 0 := by
      simpa using (hres_Tε le_rfl).symm
    rw [h0_eq]
    exact (Tε.resolvent_balakrishnanInv_comm hTε_cl hTε_hb h0_mem h0_mem h1θ0 h1θ1).symm
  have hPε_comm : Tε.balakrishnanInv hTε_cl (1 - θ) ∘L Pε ε =
      Pε ε ∘L Tε.balakrishnanInv hTε_cl (1 - θ) := by
    set B := Tε.balakrishnanInv hTε_cl (1 - θ)
    calc B ∘L Pε ε = (Pε ε ∘L S.resolventP hS ε) ∘L (B ∘L Pε ε) := by
          rw [hPε_invL, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = Pε ε ∘L ((S.resolventP hS ε ∘L B) ∘L Pε ε) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Pε ε ∘L ((B ∘L S.resolventP hS ε) ∘L Pε ε) := by rw [← hB_comm_R0]
      _ = Pε ε ∘L (B ∘L (S.resolventP hS ε ∘L Pε ε)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Pε ε ∘L B := by rw [hPε_invR, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hbal := Tε.balakrishnanInv_comp_sub_one hTε_cl hTε_hb h0_mem h1θ0 h1θ1
  rw [sub_sub_cancel] at hbal
  change F ε θ ∘L F ε (1 - θ) = Pε ε
  rw [hF_eq hθ0 hθ1, show F ε (1 - θ) = Pε ε ∘L Tε.balakrishnanInv hTε_cl θ by
    have h := hF_eq h1θ0 h1θ1; rwa [sub_sub_cancel] at h]
  calc (Pε ε ∘L Tε.balakrishnanInv hTε_cl (1 - θ)) ∘L (Pε ε ∘L Tε.balakrishnanInv hTε_cl θ)
      = Pε ε ∘L ((Tε.balakrishnanInv hTε_cl (1 - θ) ∘L Pε ε) ∘L Tε.balakrishnanInv hTε_cl θ) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = Pε ε ∘L (Pε ε ∘L (Tε.balakrishnanInv hTε_cl (1 - θ) ∘L Tε.balakrishnanInv hTε_cl θ)) := by
        rw [hPε_comm]; simp only [ContinuousLinearMap.comp_assoc]
    _ = Pε ε ∘L (Pε ε ∘L S.resolventP hS ε) := by
        rw [hbal, show LinearPMap.resolvent (Tε.complexGenerator hTε_cl) 0 = S.resolventP hS ε by
          simpa using hres_Tε le_rfl]
    _ = Pε ε := by rw [hPε_invL, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

end CompositionLaw

/-! ### Section 5: General powers `P^r`, moment interpolation, and integer-power divisibility -/

section GeneralPowers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- For a complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space
`X`, `R(z, A)` commutes with `P ^ r` for every `z ∈ ρ(A)` and `r : ℝ`. -/
theorem resolvent_opPPow_comm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) (r : ℝ) :
    LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.opPPow hS r =
      S.opPPow hS r ∘L LinearPMap.resolvent (S.complexGenerator hS) z := by
  have hpow : ∀ n : ℕ, LinearPMap.resolvent (S.complexGenerator hS) z ∘L (S.opP hS ^ n) =
      (S.opP hS ^ n) ∘L LinearPMap.resolvent (S.complexGenerator hS) z := fun n ↦ by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
        ContinuousLinearMap.comp_assoc, S.resolvent_opP_comm hS hb hz,
        ← ContinuousLinearMap.comp_assoc]
  dsimp only [opPPow]; split_ifs with hr hθ
  · simp
  · exact hpow ⌊r⌋₊
  · have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (not_lt.mp hr))) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [← ContinuousLinearMap.comp_assoc, hpow ⌊r⌋₊, ContinuousLinearMap.comp_assoc,
      S.resolvent_opPPowFrac_comm hS hb hz hθ0 hθ1, ← ContinuousLinearMap.comp_assoc]

/-- For a complex-linear `C₀`-semigroup `S` with growth bound `(0, M)` on a complex Banach space
`X`, `S(t)` commutes with `P ^ r` for every `r, t : ℝ`. -/
theorem realOperator_opPPow_comm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) (r t : ℝ) (x : X) :
    S.realOperator t (S.opPPow hS r x) = S.opPPow hS r (S.realOperator t x) := by
  have hpow : ∀ (n : ℕ) (y : X), S.realOperator t ((S.opP hS ^ n) y) =
      (S.opP hS ^ n) (S.realOperator t y) := fun n ↦ by
    induction n with
    | zero => intro y; simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      intro y; rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        S.realOperator_opP_comm hS hb t y, ContinuousLinearMap.comp_apply]
  dsimp only [opPPow]; split_ifs with hr hθ
  · simp
  · exact hpow ⌊r⌋₊ x
  · have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (not_lt.mp hr))) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [ContinuousLinearMap.comp_apply, hpow,
      S.realOperator_opPPowFrac_comm hS hb hθ0 hθ1 t x, ContinuousLinearMap.comp_apply]

private lemma norm_opP_apply_le_sq_interp {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) (z : X) :
    ‖S.opP hS z‖ ≤ (3 + 2 * M) ^ 4 * ‖(S.opP hS ^ 2) z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) := by
  set P := S.opP hS; have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have h1_mem : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  by_cases hPz0 : P z = 0
  · rw [hPz0, norm_zero]; positivity
  have hPz_pos : 0 < ‖P z‖ := norm_pos_iff.mpr hPz0
  have hz_pos : 0 < ‖z‖ :=
    norm_pos_iff.mpr fun hz0 ↦ hPz0 (by rw [hz0, ContinuousLinearMap.map_zero])
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  set J := S.opPPowFrac hS (1 / 2)
  have hJJ : J (J z) = P z := by
    have hc := S.opPPowFrac_comp_sub_one hS hb hh0 hh1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc; exact congrArg (· z) hc
  have hcomm : P (J z) = J (P z) := by
    have hcomm_op : P ∘L J = J ∘L P := by
      dsimp only [P, opP, J]
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
        S.resolvent_opPPowFrac_comm hS hb h1_mem hh0 hh1]
    exact congrArg (· z) hcomm_op
  set K := 3 + 2 * M; have hK_pos : 0 < K := by positivity
  have h1 : ‖P z‖ ≤ K * ‖J (P z)‖ ^ (1 / 2 : ℝ) * ‖J z‖ ^ (1 / 2 : ℝ) := by
    have h := S.norm_opPPowFrac_apply_le hS hb hh0 hh1 (J z)
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at h; simpa only [J, P, K, hJJ, hcomm] using h
  have h2_pow : ‖J (P z)‖ ^ (1 / 2 : ℝ) ≤
      K ^ (1 / 2 : ℝ) * ‖(P ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖P z‖ ^ (1 / 4 : ℝ) := by
    have h := S.norm_opPPowFrac_apply_le hS hb hh0 hh1 (P z)
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, show P (P z) = (P ^ 2) z by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]] at h
    refine (Real.rpow_le_rpow (norm_nonneg _) h (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hPz_pos.le]; norm_num
  have h3_pow : ‖J z‖ ^ (1 / 2 : ℝ) ≤
      K ^ (1 / 2 : ℝ) * ‖P z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
    have h := S.norm_opPPowFrac_apply_le hS hb hh0 hh1 z
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    refine (Real.rpow_le_rpow (norm_nonneg _) h (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_mul hPz_pos.le, ← Real.rpow_mul hz_pos.le]; norm_num
  have hcomb : ‖P z‖ ≤
      K ^ 2 * ‖(P ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖P z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
    refine h1.trans ((by gcongr : K * ‖J (P z)‖ ^ (1 / 2 : ℝ) * ‖J z‖ ^ (1 / 2 : ℝ) ≤
      K * (K ^ (1 / 2 : ℝ) * ‖(P ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖P z‖ ^ (1 / 4 : ℝ)) *
        (K ^ (1 / 2 : ℝ) * ‖P z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ))).trans (le_of_eq ?_))
    have hK_sq : K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = K := by rw [← Real.rpow_add hK_pos]; norm_num
    have hP_half : ‖P z‖ ^ (1 / 4 : ℝ) * ‖P z‖ ^ (1 / 4 : ℝ) = ‖P z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hPz_pos]; norm_num
    linear_combination K * ‖(P ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) *
      (K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) * hP_half + ‖P z‖ ^ (1 / 2 : ℝ) * hK_sq)
  have hhalf_cancel : ‖P z‖ ^ (1 / 2 : ℝ) ≤
      K ^ 2 * ‖(P ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hPz_pos (1 / 2 : ℝ))
    rw [← Real.rpow_add hPz_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact hcomb.trans_eq (by ring)
  have hsq := Real.rpow_le_rpow (by positivity) hhalf_cancel (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← Real.rpow_mul hPz_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast K 2, ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul hz_pos.le, show ((2 : ℕ) : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at hsq

private lemma norm_opP_apply_le_pow_interp {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ y : X,
      ‖S.opP hS y‖ ≤ C * ‖(S.opP hS ^ n) y‖ ^ (1 / (n : ℝ)) * ‖y‖ ^ (1 - 1 / (n : ℝ)) := by
  set P := S.opP hS; have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set K := (3 + 2 * M) ^ 4
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact ⟨1, zero_lt_one, fun y ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Cn, hCn_pos, hCn⟩ := ih (Nat.le_add_left 1 m)
    set k : ℕ := m + 1; have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨(K * Cn ^ (1 / 2 : ℝ)) ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)),
      by positivity, fun z ↦ ?_⟩
    by_cases hPz0 : P z = 0
    · rw [hPz0, norm_zero]; positivity
    have hPz_pos : 0 < ‖P z‖ := norm_pos_iff.mpr hPz0
    have hz_pos : 0 < ‖z‖ :=
      norm_pos_iff.mpr fun hz0 ↦ hPz0 (by rw [hz0, ContinuousLinearMap.map_zero])
    have hstep := hCn (P z)
    change ‖P (P z)‖ ≤ Cn * ‖(P ^ k) (P z)‖ ^ (1 / (k : ℝ)) * ‖P z‖ ^ (1 - 1 / (k : ℝ)) at hstep
    rw [show P (P z) = (P ^ 2) z by
        rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply],
      show (P ^ k) (P z) = (P ^ (k + 1)) z by change (P ^ k * P) z = _; rw [← pow_succ]] at hstep
    have hstep_half : ‖(P ^ 2) z‖ ^ (1 / 2 : ℝ) ≤ Cn ^ (1 / 2 : ℝ) *
        ‖(P ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) * ‖P z‖ ^ ((1 - 1 / (k : ℝ)) / 2) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hstep (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCn_pos.le (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hPz_pos.le]
      congr 2 <;> · congr 1; ring
    have hcomb : ‖P z‖ ≤ (K * Cn ^ (1 / 2 : ℝ)) * ‖(P ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) *
        ‖z‖ ^ (1 / 2 : ℝ) * ‖P z‖ ^ ((1 - 1 / (k : ℝ)) / 2) :=
      (norm_opP_apply_le_sq_interp hS hb z).trans
        ((by gcongr : K * ‖(P ^ 2) z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) ≤
          K * (Cn ^ (1 / 2 : ℝ) * ‖(P ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) *
            ‖P z‖ ^ ((1 - 1 / (k : ℝ)) / 2)) * ‖z‖ ^ (1 / 2 : ℝ)).trans_eq (by ring))
    have hdiv : ‖P z‖ ^ (((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) ≤ (K * Cn ^ (1 / 2 : ℝ)) *
        ‖(P ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) * ‖z‖ ^ (1 / 2 : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hPz_pos ((1 - 1 / (k : ℝ)) / 2))
      rw [← Real.rpow_add hPz_pos, show (((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) +
        ((1 - 1 / (k : ℝ)) / 2) = 1 by push_cast; field_simp [hk_pos.ne']; ring, Real.rpow_one]
      exact hcomb
    have hpow := Real.rpow_le_rpow (by positivity) hdiv
      (by positivity : 0 ≤ (2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ))
    rwa [← Real.rpow_mul hPz_pos.le,
      show (((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) * ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) = 1 by
        field_simp [hk_pos.ne', hk1_pos.ne'], Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hz_pos.le,
      show (1 / (2 * (k : ℝ))) * ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) by
        field_simp [hk_pos.ne', hk1_pos.ne'],
      show (1 / 2 : ℝ) * ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) = 1 - 1 / ((k + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hk1_pos.ne']; ring] at hpow

/-- Higher-order moment interpolation for `P`: for a complex-linear `C₀`-semigroup `S` with growth
bound `(0, M)` on a complex Banach space `X` and every `r ≥ 1`, there exists `C > 0` such that
`‖P y‖ ≤ C * ‖P ^ r y‖ ^ (1 / r) * ‖y‖ ^ (1 - 1 / r)` for all `y : X`. -/
theorem norm_opP_apply_le_interp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {r : ℝ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ y : X, ‖S.opP hS y‖ ≤ C * ‖S.opPPow hS r y‖ ^ (1 / r) * ‖y‖ ^ (1 - 1 / r) := by
  set P := S.opP hS; have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set n : ℕ := ⌊r⌋₊; have hn1 : 1 ≤ n := (Nat.le_floor_iff hr_pos.le).mpr (by simpa using hr)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨Cn, hCn_pos, hCn⟩ := norm_opP_apply_le_pow_interp hS hb hn1
  set θ : ℝ := r - (n : ℝ)
  by_cases hθ : θ = 0
  · exact ⟨Cn, hCn_pos, fun y ↦ by rw [sub_eq_zero.mp hθ, S.opPPow_natCast hS]; exact hCn y⟩
  · have hθ0 : 0 < θ := lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le hr_pos.le)) (Ne.symm hθ)
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1; have h1θ1 : 1 - θ < 1 := by linarith
    set K := 3 + 2 * M; have hK_pos : 0 < K := by positivity
    set γ : ℝ := (r - 1) / (n : ℝ)
    have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hr) hn_pos.le
    set p : ℝ := (n : ℝ) / ((1 - θ) * r); have hp_pos : 0 < p := by positivity
    refine ⟨(K * Cn ^ (1 - θ) * K ^ γ) ^ p, by positivity, fun y ↦ ?_⟩
    have hneg_eq : S.opPPow hS r y = (P ^ n) (S.opPPowFrac hS θ y) := by
      simp [opPPow, not_lt.mpr hr_pos.le, hθ, P, n, θ]
    by_cases hPy0 : P y = 0
    · rw [hPy0, norm_zero]; positivity
    have hPy_pos : 0 < ‖P y‖ := norm_pos_iff.mpr hPy0
    have hy_pos : 0 < ‖y‖ :=
      norm_pos_iff.mpr fun hy0 ↦ hPy0 (by rw [hy0, ContinuousLinearMap.map_zero])
    set Jθ := S.opPPowFrac hS θ
    have hcomp : S.opPPowFrac hS (1 - θ) (Jθ y) = P y := by
      have hc := S.opPPowFrac_comp_sub_one hS hb h1θ0 h1θ1
      rw [sub_sub_cancel] at hc; exact congrArg (· y) hc
    have hb1 : ‖P y‖ ≤ K * ‖P (Jθ y)‖ ^ (1 - θ) * ‖Jθ y‖ ^ θ := by
      have h := S.norm_opPPowFrac_apply_le hS hb h1θ0 h1θ1 (Jθ y)
      rw [sub_sub_cancel] at h; simpa only [P, K, hcomp] using h
    have hb2_pow : ‖P (Jθ y)‖ ^ (1 - θ) ≤ Cn ^ (1 - θ) * ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
        ‖Jθ y‖ ^ ((1 - 1 / (n : ℝ)) * (1 - θ)) := by
      have hb2 : ‖P (Jθ y)‖ ≤
          Cn * ‖S.opPPow hS r y‖ ^ (1 / (n : ℝ)) * ‖Jθ y‖ ^ (1 - 1 / (n : ℝ)) := by
        rw [hneg_eq]; exact hCn (Jθ y)
      refine (Real.rpow_le_rpow (norm_nonneg _) hb2 h1θ0.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCn_pos.le (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      congr 2; congr 1; ring
    have hJθ_pos : 0 < ‖Jθ y‖ := by
      by_contra hle
      have hP0 : P y = 0 := by
        rw [← hcomp, norm_le_zero_iff.mp (not_lt.mp hle), ContinuousLinearMap.map_zero]
      exact hPy_pos.ne' (by rw [hP0, norm_zero])
    have hmid : ‖P y‖ ≤
        K * Cn ^ (1 - θ) * ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) * ‖Jθ y‖ ^ γ := by
      refine hb1.trans ((by gcongr : K * ‖P (Jθ y)‖ ^ (1 - θ) * ‖Jθ y‖ ^ θ ≤
        K * (Cn ^ (1 - θ) * ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
          ‖Jθ y‖ ^ ((1 - 1 / (n : ℝ)) * (1 - θ))) * ‖Jθ y‖ ^ θ).trans (le_of_eq ?_))
      have hγ_eq : (1 - 1 / (n : ℝ)) * (1 - θ) + θ = γ := by
        dsimp [γ, θ]; field_simp [hn_pos.ne']; ring
      have hpow_add := Real.rpow_add hJθ_pos ((1 - 1 / (n : ℝ)) * (1 - θ)) θ
      rw [hγ_eq] at hpow_add
      linear_combination -(K * Cn ^ (1 - θ) * ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) * hpow_add)
    have hb3_pow : ‖Jθ y‖ ^ γ ≤ K ^ γ * ‖P y‖ ^ (θ * γ) * ‖y‖ ^ ((1 - θ) * γ) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) (S.norm_opPPowFrac_apply_le hS hb hθ0 hθ1 y)
        hγ_nonneg).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
        ← Real.rpow_mul hPy_pos.le, ← Real.rpow_mul hy_pos.le]
    have hdiv : ‖P y‖ ^ ((1 - θ) * r / (n : ℝ)) ≤ (K * Cn ^ (1 - θ) * K ^ γ) *
        ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) * ‖y‖ ^ ((1 - θ) * γ) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hPy_pos (θ * γ))
      rw [← Real.rpow_add hPy_pos,
        show ((1 - θ) * r / (n : ℝ)) + θ * γ = 1 by dsimp [γ, θ]; field_simp [hn_pos.ne']; ring,
        Real.rpow_one]
      exact hmid.trans ((by gcongr : K * Cn ^ (1 - θ) * ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
          ‖Jθ y‖ ^ γ ≤ K * Cn ^ (1 - θ) * ‖S.opPPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
            (K ^ γ * ‖P y‖ ^ (θ * γ) * ‖y‖ ^ ((1 - θ) * γ))).trans_eq (by ring))
    have hpow := Real.rpow_le_rpow (by positivity) hdiv hp_pos.le
    rwa [← Real.rpow_mul hPy_pos.le,
      show ((1 - θ) * r / (n : ℝ)) * p = 1 by
        dsimp [p]; field_simp [hn_pos.ne', h1θ0.ne', hr_pos.ne'],
      Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul hy_pos.le,
      show ((1 - θ) / (n : ℝ)) * p = 1 / r by
        dsimp [p]; field_simp [hn_pos.ne', h1θ0.ne', hr_pos.ne'],
      show ((1 - θ) * γ) * p = 1 - 1 / r by
        dsimp [p, γ]; field_simp [hn_pos.ne', h1θ0.ne', hr_pos.ne']] at hpow

/-- Integer-power divisibility for `P`: for a complex-linear `C₀`-semigroup `S` with growth bound
`(0, M)` on a complex Banach space `X`, whenever `1 ≤ r ≤ N`, there exists a bounded
complex-linear operator `W : X →L[ℂ] X` with `P ^ N = W ∘L P ^ r`. -/
theorem opP_pow_eq_comp_opPPow (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {r : ℝ} (hr : 1 ≤ r) {N : ℕ} (hN : r ≤ (N : ℝ)) :
    ∃ W : X →L[ℂ] X, S.opP hS ^ N = W ∘L S.opPPow hS r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set n : ℕ := ⌊r⌋₊; set θ : ℝ := r - (n : ℝ)
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hr_pos.le)
  have hθ_lt : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
  by_cases hθ : θ = 0
  · have hN_ge : n ≤ N := by exact_mod_cast (by linarith [sub_eq_zero.mp hθ] : (n : ℝ) ≤ (N : ℝ))
    refine ⟨S.opP hS ^ (N - n), ?_⟩
    rw [sub_eq_zero.mp hθ, S.opPPow_natCast hS, ← ContinuousLinearMap.mul_def, ← pow_add,
      Nat.sub_add_cancel hN_ge]
  · have hθ0 : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm hθ)
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ_lt; have h1θ1 : 1 - θ < 1 := by linarith
    have hN_ge : n + 1 ≤ N :=
      Nat.succ_le_of_lt (by exact_mod_cast (by linarith : (n : ℝ) < (N : ℝ)))
    refine ⟨(S.opP hS ^ (N - (n + 1))) ∘L S.opPPowFrac hS (1 - θ), ?_⟩
    have hP_comm : ∀ (k : ℕ), S.opPPowFrac hS (1 - θ) ∘L (S.opP hS ^ k) =
        (S.opP hS ^ k) ∘L S.opPPowFrac hS (1 - θ) := fun k ↦ by
      have h1_mem : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet :=
        S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
      have hc1 : S.opP hS ∘L S.opPPowFrac hS (1 - θ) = S.opPPowFrac hS (1 - θ) ∘L S.opP hS := by
        dsimp only [opP]; rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
          S.resolvent_opPPowFrac_comm hS hb h1_mem h1θ0 h1θ1]
      induction k with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ k ih =>
        rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
          ContinuousLinearMap.comp_assoc, hc1.symm, ← ContinuousLinearMap.comp_assoc]
    have hr_def : S.opPPow hS r = (S.opP hS ^ n) ∘L S.opPPowFrac hS θ := by
      simp [opPPow, not_lt.mpr hr_pos.le, hθ, n, θ]
    have hsub : S.opPPowFrac hS (1 - θ) ∘L S.opPPowFrac hS θ = S.opP hS := by
      have hc := S.opPPowFrac_comp_sub_one hS hb h1θ0 h1θ1; rwa [sub_sub_cancel] at hc
    rw [hr_def, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (S.opPPowFrac _ _),
      hP_comm n, ContinuousLinearMap.comp_assoc (S.opP hS ^ n), hsub,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, ← pow_add, ← pow_succ, show N - (n + 1) + n + 1 = N by omega]

end GeneralPowers

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace Semigroups.BattyChillTomilov

open TauCeti.Semigroups

/-! ### Section 6: Concrete nontrivial witnesses on exponentially damped semigroups -/

section Witnesses

private lemma sin_pi_mul_integral_rpow_sub_one_div_one_add {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (Real.sin (Real.pi * θ) / Real.pi) * ∫ s in Ioi (0 : ℝ), s ^ (θ - 1) / (1 + s) = 1 := by
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1θ1 : 1 - θ < 1 := by linarith
  have hbal := congrArg (· (1 : ℂ)) (TauCeti.Semigroups.balakrishnanInv_expNegOne_eq_id h1θ0 h1θ1)
  set S₀ := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hb₀ : S₀.HasGrowthBound 0 1 := by
    simpa [S₀] using ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
      (lambda := 1)).mono_omega (by norm_num : (0 : ℝ) - 1 ≤ 0)
  have h0 := (TauCeti.Semigroups.expNegOne_resolvent_nonneg_eq 0 le_rfl).1
  rw [S₀.balakrishnanInv_apply TauCeti.Semigroups.expNegOne_isComplexLinear hb₀ h0 h1θ0 h1θ1 1,
    ContinuousLinearMap.id_apply] at hbal
  have hint : ∫ s in Ioi (0 : ℝ),
        (s ^ (-(1 - θ)) : ℝ) • LinearPMap.resolvent
          (S₀.complexGenerator TauCeti.Semigroups.expNegOne_isComplexLinear) (s : ℂ) (1 : ℂ) =
      ((∫ s in Ioi (0 : ℝ), s ^ (θ - 1) / (1 + s) : ℝ) : ℂ) := by
    rw [show ((∫ s in Ioi (0 : ℝ), s ^ (θ - 1) / (1 + s) : ℝ) : ℂ) =
        ∫ s in Ioi (0 : ℝ), ((s ^ (θ - 1) / (1 + s) : ℝ) : ℂ) from
      (integral_ofReal (f := fun s : ℝ ↦ s ^ (θ - 1) / (1 + s))).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [(TauCeti.Semigroups.expNegOne_resolvent_nonneg_eq s (mem_Ioi.mp hs).le).2, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Complex.real_smul, ← Complex.ofReal_mul,
      div_eq_mul_inv, show -(1 - θ) = θ - 1 by ring]
  rw [hint, show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub,
    Complex.real_smul, ← Complex.ofReal_mul] at hbal
  exact Complex.ofReal_injective (by simpa using hbal)

private lemma expShift_one_id_resolvent_nonneg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] {s : ℝ} (hs : 0 ≤ s) :
    LinearPMap.resolvent
      (((StronglyContinuousSemigroup.id X).expShift 1).complexGenerator
        ((StronglyContinuousSemigroup.id_isComplexLinear (X := X)).expShift 1)) (s : ℂ) =
      (((s + 1)⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) := by
  have hs1 : 0 < s + 1 := by linarith
  have hdom : ∀ y : X, y ∈ ((StronglyContinuousSemigroup.id X).complexGenerator
      (StronglyContinuousSemigroup.id_isComplexLinear (X := X))).domain := fun y ↦ by
    rw [StronglyContinuousSemigroup.complexGenerator_domain,
      StronglyContinuousSemigroup.mem_complexDomain_iff]
    exact StronglyContinuousSemigroup.mem_id_domain y
  have happ : ∀ (y : X) (hy : y ∈ ((StronglyContinuousSemigroup.id X).complexGenerator
      (StronglyContinuousSemigroup.id_isComplexLinear (X := X))).domain),
      (StronglyContinuousSemigroup.id X).complexGenerator
        (StronglyContinuousSemigroup.id_isComplexLinear (X := X)) ⟨y, hy⟩ = 0 := fun y hy ↦ by
    rw [StronglyContinuousSemigroup.complexGenerator_apply]
    have hsub : ∀ (A : X →ₗ.[ℝ] X) (_ : A = 0) (v : A.domain), A v = 0 := by
      rintro A rfl v; rfl
    exact hsub _ StronglyContinuousSemigroup.id_generator_eq_zero _
  rw [(StronglyContinuousSemigroup.id X).complexGenerator_expShift_eq
    (StronglyContinuousSemigroup.id_isComplexLinear (X := X)) 1]
  refine LinearPMap.resolvent_eq_of_isResolventAt
    ((TauCeti.LinearPMap.isResolventAt_subScalar_iff).mpr ⟨fun y ↦ hdom _, fun y ↦ ?_, fun x ↦ ?_⟩)
  · rw [happ _ _, sub_zero]
    change ((s : ℂ) + (1 : ℂ)) • ((((s + 1)⁻¹ : ℝ) : ℂ) • y) = y
    rw [smul_smul, show ((s : ℂ) + 1) * (((s + 1)⁻¹ : ℝ) : ℂ) =
      (((s + 1) * (s + 1)⁻¹ : ℝ) : ℂ) by push_cast; ring, mul_inv_cancel₀ hs1.ne',
      Complex.ofReal_one, one_smul]
  · rw [happ _ _, sub_zero]
    change (((s + 1)⁻¹ : ℝ) : ℂ) • (((s : ℂ) + 1) • (x : X)) = (x : X)
    rw [smul_smul, show (((s + 1)⁻¹ : ℝ) : ℂ) * ((s : ℂ) + 1) =
      (((s + 1)⁻¹ * (s + 1) : ℝ) : ℂ) by push_cast; ring, inv_mul_cancel₀ hs1.ne',
      Complex.ofReal_one, one_smul]

/-- Explicit evaluation of `opP` on the exponentially damped identity semigroup
`S = (id X).expShift 1` (generator `A = -I`) on any complex normed space `X`:
`opP S hS = (2⁻¹ : ℂ) • 1`. -/
theorem opP_expShift_one_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ((StronglyContinuousSemigroup.id X).expShift 1).opP
        ((StronglyContinuousSemigroup.id_isComplexLinear (X := X)).expShift 1) =
      ((2⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) := by
  rw [StronglyContinuousSemigroup.opP_def]
  have hR1 := expShift_one_id_resolvent_nonneg X (s := 1) zero_le_one
  rw [Complex.ofReal_one, show (1 : ℝ) + 1 = 2 by norm_num] at hR1
  rw [hR1]; ext x
  simp only [sub_apply, smul_apply, one_apply_eq_self]
  rw [show x - ((2⁻¹ : ℝ) : ℂ) • x = ((1 : ℂ) - ((2⁻¹ : ℝ) : ℂ)) • x by rw [sub_smul, one_smul]]
  congr 1; push_cast; norm_num

/-- Explicit evaluation of `opPPowFrac` on the exponentially damped identity semigroup
`S = (id X).expShift 1` on any complex Banach space `X`: for every `0 < θ < 1`,
`opPPowFrac S hS θ = (2 ^ (-θ) : ℂ) • 1`. -/
theorem opPPowFrac_expShift_one_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ((StronglyContinuousSemigroup.id X).expShift 1).opPPowFrac
        ((StronglyContinuousSemigroup.id_isComplexLinear (X := X)).expShift 1) θ =
      (((2 : ℝ) ^ (-θ) : ℝ) : ℂ) • (1 : X →L[ℂ] X) := by
  set S := (StronglyContinuousSemigroup.id X).expShift 1
  set hS := (StronglyContinuousSemigroup.id_isComplexLinear (X := X)).expShift 1
  have hb : S.HasGrowthBound 0 1 := by
    simpa [S] using ((StronglyContinuousSemigroup.id_hasGrowthBound (X := X)).expShift
      (lambda := 1)).mono_omega (by norm_num : (0 : ℝ) - 1 ≤ 0)
  have hP : S.opP hS = ((2⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) := opP_expShift_one_id X
  have hRP : ∀ {s : ℝ}, 0 < s →
      S.resolventP hS s = ((((s + 2⁻¹)⁻¹ : ℝ) : ℂ)) • (1 : X →L[ℂ] X) := fun {s} hs ↦ by
    have hs1 : 0 < s + 1 := by linarith
    have hμ_nn : 0 ≤ s / (s + 1) := div_nonneg hs.le hs1.le
    rw [StronglyContinuousSemigroup.resolventP_def, expShift_one_id_resolvent_nonneg X hμ_nn,
      smul_smul, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 2; field_simp [hs1.ne', show 2 * s + 1 ≠ 0 by linarith]; ring
  ext x
  rw [S.opPPowFrac_apply hS hb hθ0 hθ1 x, smul_apply, one_apply_eq_self]
  have hint_eq : ∫ s in Ioi (0 : ℝ), (s ^ (θ - 1) : ℝ) • (S.opP hS (S.resolventP hS s x)) =
      (∫ s in Ioi (0 : ℝ), s ^ (θ - 1) * (2⁻¹ * (s + 2⁻¹)⁻¹)) • x := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hP, hRP (mem_Ioi.mp hs), smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self,
      smul_smul, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.coe_smul]
  rw [hint_eq, smul_smul]
  have hchg : ∫ s in Ioi (0 : ℝ), s ^ (θ - 1) * (2⁻¹ * (s + 2⁻¹)⁻¹) =
      (2 : ℝ) ^ (-θ) * ∫ u in Ioi (0 : ℝ), u ^ (θ - 1) / (1 + u) := by
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ s ^ (θ - 1) * (2⁻¹ * (s + 2⁻¹)⁻¹)) (0 : ℝ) (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [mul_zero, inv_inv, smul_eq_mul] at hsub
    have hrewrite : ∫ u in Ioi (0 : ℝ), (2⁻¹ * u) ^ (θ - 1) * (2⁻¹ * (2⁻¹ * u + 2⁻¹)⁻¹) =
        (2 : ℝ) ^ (1 - θ) * ∫ u in Ioi (0 : ℝ), u ^ (θ - 1) / (1 + u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) hu0.le,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), show ((2 : ℝ) ^ (θ - 1))⁻¹ = 2 ^ (1 - θ) by
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring]
      field_simp [show 1 + u ≠ 0 by linarith]; ring
    rw [hrewrite] at hsub
    have hval : ∫ s in Ioi (0 : ℝ), s ^ (θ - 1) * (2⁻¹ * (s + 2⁻¹)⁻¹) =
        (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (1 - θ) * ∫ u in Ioi (0 : ℝ), u ^ (θ - 1) / (1 + u)) := by
      linarith
    rw [hval, ← mul_assoc]
    congr 1
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hchg, show (Real.sin (Real.pi * θ) / Real.pi) *
      ((2 : ℝ) ^ (-θ) * ∫ u in Ioi (0 : ℝ), u ^ (θ - 1) / (1 + u)) =
      (2 : ℝ) ^ (-θ) *
        ((Real.sin (Real.pi * θ) / Real.pi) * ∫ u in Ioi (0 : ℝ), u ^ (θ - 1) / (1 + u)) by ring,
    sin_pi_mul_integral_rpow_sub_one_div_one_add hθ0 hθ1, mul_one, Complex.coe_smul]

/-- Explicit evaluation of `opPPow` on the exponentially damped identity semigroup
`S = (id X).expShift 1` on any complex Banach space `X`: for every `r ≥ 0`,
`opPPow S hS r = (2 ^ (-r) : ℂ) • 1`. -/
theorem opPPow_expShift_one_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {r : ℝ} (hr : 0 ≤ r) :
    ((StronglyContinuousSemigroup.id X).expShift 1).opPPow
        ((StronglyContinuousSemigroup.id_isComplexLinear (X := X)).expShift 1) r =
      (((2 : ℝ) ^ (-r) : ℝ) : ℂ) • (1 : X →L[ℂ] X) := by
  set S := (StronglyContinuousSemigroup.id X).expShift 1
  set hS := (StronglyContinuousSemigroup.id_isComplexLinear (X := X)).expShift 1
  have hP : S.opP hS = ((2⁻¹ : ℝ) : ℂ) • (1 : X →L[ℂ] X) := opP_expShift_one_id X
  have hP_pow : ∀ n : ℕ, S.opP hS ^ n = (((2 : ℝ) ^ (-(n : ℝ)) : ℝ) : ℂ) • (1 : X →L[ℂ] X) := by
    intro n
    rw [hP, smul_pow, one_pow, ← Complex.ofReal_pow, inv_pow,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp only [StronglyContinuousSemigroup.opPPow_def, not_lt.mpr hr, ↓reduceIte]
  split_ifs with hθ
  · rw [hP_pow, ← sub_eq_zero.mp hθ]
  · have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le hr)) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [hP_pow, opPPowFrac_expShift_one_id X hθ0 hθ1, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ← ContinuousLinearMap.one_def, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 3; ring

/-- Concrete nontrivial witness on `ℂ`: the exponentially damped identity semigroup
`S = (id ℂ).expShift 1` (generator `A = -I`) has growth bound `(0, 1)`, satisfies
`opP S hS = (2⁻¹ : ℂ) • 1 ≠ 0`, and satisfies `opPPow S hS r = (2 ^ (-r) : ℂ) • 1 ≠ 0` for
every `r ≥ 0`. -/
theorem opPPow_expShift_one_id_complex {r : ℝ} (hr : 0 ≤ r) :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).HasGrowthBound 0 1 ∧
      ((StronglyContinuousSemigroup.id ℂ).expShift 1).opP
          ((StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift 1) =
        ((2⁻¹ : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) ∧
      ((StronglyContinuousSemigroup.id ℂ).expShift 1).opP
          ((StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift 1) ≠ 0 ∧
      ((StronglyContinuousSemigroup.id ℂ).expShift 1).opPPow
          ((StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift 1) r =
        (((2 : ℝ) ^ (-r) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) ∧
      ((StronglyContinuousSemigroup.id ℂ).expShift 1).opPPow
          ((StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift 1) r ≠ 0 := by
  have hb : ((StronglyContinuousSemigroup.id ℂ).expShift 1).HasGrowthBound 0 1 := by
    simpa using ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
      (lambda := 1)).mono_omega (by norm_num : (0 : ℝ) - 1 ≤ 0)
  have hP := opP_expShift_one_id ℂ
  have hPr := opPPow_expShift_one_id ℂ hr
  refine ⟨hb, hP, ?_, hPr, ?_⟩
  · rw [hP]; intro h0
    have h1 := congrArg (· (1 : ℂ)) h0
    simp at h1
  · rw [hPr]; intro h0
    have h1 := congrArg (· (1 : ℂ)) h0
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, zero_apply,
      Complex.ofReal_eq_zero] at h1
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-r)).ne' h1

end Witnesses

end Semigroups.BattyChillTomilov

end
