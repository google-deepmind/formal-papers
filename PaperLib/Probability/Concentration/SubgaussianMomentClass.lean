/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Sub-Gaussian Moment Classes, MGF Equivalence, and Gaussian Stability

Sub-Gaussian $L^p$-moment growth classes (`IsSubgaussianMomentBounded`) and centered unit-variance
sub-Gaussian classes $\Gamma_B$ (`IsSubgaussianUnitVar`), together with two-way moment--MGF
equivalence bridges against `ProbabilityTheory.HasSubgaussianMGF`, Gaussian convolution stability,
and positive and negative witnesses. All results are proved under standard Lean axioms.

Allowing general measures `P : Measure Ω` and `B = 0` in `IsSubgaussianMomentBounded` accommodates
$P$-a.e. vanishing observables and measure-preserving tail-to-moment transfers without requiring a
probability-measure assumption until probability-specific MGF bridges are invoked.

## Main definitions

* `PaperLib.ProbabilityTheory.IsSubgaussianMomentBounded`: sub-Gaussian $L^p$-moment growth bound
  $B \ge 0$ with $X \in L^p(P)$ and $(\int |X|^p\,dP)^{1 / p} \le B \sqrt{p}$ for all $p \ge 1$.
* `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar`: centered unit-variance class $\Gamma_B$
  combining `IsSubgaussianMomentBounded X P B` with $\int X\,dP = 0$ and $\int X^2\,dP = 1$.

## Main results

* `PaperLib.ProbabilityTheory.IsSubgaussianMomentBounded.add`,
  `PaperLib.ProbabilityTheory.IsSubgaussianMomentBounded.const_mul`,
  `PaperLib.ProbabilityTheory.HasLaw.isSubgaussianMomentBounded_iff`,
  `PaperLib.ProbabilityTheory.HasLaw.isSubgaussianUnitVar_iff`: algebraic closure and law
  invariance.
* `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar.one_div_sqrt_two_le`,
  `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar.pos_bound`: lower bound $B \ge 1 / \sqrt{2} > 0$.
* `PaperLib.ProbabilityTheory.HasSubgaussianMGF.isSubgaussianMomentBounded`,
  `PaperLib.ProbabilityTheory.IsSubgaussianMomentBounded.hasSubgaussianMGF_of_integral_eq_zero`,
  `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar.hasSubgaussianMGF`: two-way moment--MGF bridges
  on probability spaces.
* `PaperLib.ProbabilityTheory.isSubgaussianUnitVar_map_conv_gaussianReal`: stability of $\Gamma_B$
  under normalized convolution with $\mathcal{N}(0, \sigma^2)$ for every $\sigma \ge 0$.
* `PaperLib.ProbabilityTheory.isSubgaussianUnitVar_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.isSubgaussianUnitVar_gaussianReal_zero_one`,
  `PaperLib.ProbabilityTheory.not_isSubgaussianUnitVar_zero`,
  `PaperLib.ProbabilityTheory.not_isSubgaussianMomentBounded_exp_sq_gaussianReal`: canonical
  positive and negative witnesses.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018. DOI: `10.1017/9781108231596`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013.
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* Mark Rudelson and Roman Vershynin, "The Littlewood–Offord problem and invertibility of random
  matrices", *Advances in Mathematics* (2008). DOI: `10.1016/j.aim.2008.01.010`.
* Mark Rudelson and Roman Vershynin, "Smallest singular value of a random rectangular matrix",
  *Communications on Pure and Applied Mathematics* (2009). DOI: `10.1002/cpa.20294`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sub-Gaussian $\psi_2$-moment norm and the $\Gamma_B$ unit-variance class -/

section MomentBounded

/-- Sub-Gaussian $L^p$-moment growth bound: $B \ge 0$ and for all $p \ge 1$,
$X \in L^p(P)$ with $(\int |X|^p\,dP)^{1 / p} \le B \sqrt{p}$.

General measures `P : Measure Ω` and `B = 0` are permitted to accommodate $P$-a.e. vanishing
observables and measure-preserving transfers. -/
public def IsSubgaussianMomentBounded {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ p : ℝ, 1 ≤ p →
    MemLp X (ENNReal.ofReal p) P ∧ (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p

/-- Characterization of `PaperLib.ProbabilityTheory.IsSubgaussianMomentBounded`. -/
public theorem isSubgaussianMomentBounded_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) (B : ℝ) :
    IsSubgaussianMomentBounded X P B ↔ 0 ≤ B ∧ ∀ p : ℝ, 1 ≤ p →
      MemLp X (ENNReal.ofReal p) P ∧ (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p := Iff.rfl

/-- Centered unit-variance sub-Gaussian class $\Gamma_B$: `IsSubgaussianMomentBounded X P B`
together with $\int X\,dP = 0$ and $\int X^2\,dP = 1$.

Defined over general measures `P : Measure Ω` (inheriting the general-measure convention of
`IsSubgaussianMomentBounded`); the unit second-moment condition automatically forces
$B \ge 1 / \sqrt{2} > 0$. -/
public def IsSubgaussianUnitVar {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (B : ℝ) : Prop :=
  IsSubgaussianMomentBounded X P B ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = 1

/-- Characterization of `PaperLib.ProbabilityTheory.IsSubgaussianUnitVar`. -/
public theorem isSubgaussianUnitVar_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) (B : ℝ) :
    IsSubgaussianUnitVar X P B ↔
      IsSubgaussianMomentBounded X P B ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = 1 := Iff.rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {B B₁ B₂ : ℝ}

/-- The moment-growth constant $B$ in `IsSubgaussianMomentBounded X P B` is nonnegative. -/
public theorem IsSubgaussianMomentBounded.nonneg (h : IsSubgaussianMomentBounded X P B) :
    0 ≤ B := h.1

/-- Membership in $L^p(P)$ for every real $p \ge 1$. -/
public theorem IsSubgaussianMomentBounded.memLp_ofReal (h : IsSubgaussianMomentBounded X P B)
    {p : ℝ} (hp : 1 ≤ p) : MemLp X (ENNReal.ofReal p) P := (h.2 p hp).1

/-- Normalized $L^p$-moment bound $(\int |X|^p\,dP)^{1 / p} \le B \sqrt{p}$ for $p \ge 1$. -/
public theorem IsSubgaussianMomentBounded.rpow_integral_abs_rpow_le
    (h : IsSubgaussianMomentBounded X P B) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ B * Real.sqrt p := (h.2 p hp).2

/-- Unnormalized $L^p$-moment bound $\int |X|^p\,dP \le (B \sqrt{p})^p$ for $p \ge 1$. -/
public theorem IsSubgaussianMomentBounded.integral_abs_rpow_le
    (h : IsSubgaussianMomentBounded X P B) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, |X ω| ^ p ∂P ≤ (B * Real.sqrt p) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hI : 0 ≤ ∫ ω, |X ω| ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hpow : ((∫ ω, |X ω| ^ p ∂P) ^ (1 / p)) ^ p = ∫ ω, |X ω| ^ p ∂P := by
    rw [← Real.rpow_mul hI, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact hpow ▸ Real.rpow_le_rpow (Real.rpow_nonneg hI _) (h.rpow_integral_abs_rpow_le hp) hp_pos.le

/-- Membership in $L^k(P)$ for every natural exponent $k \ge 1$. -/
public theorem IsSubgaussianMomentBounded.memLp_natCast (h : IsSubgaussianMomentBounded X P B)
    {k : ℕ} (hk : 1 ≤ k) : MemLp X (k : ℝ≥0∞) P := by
  simpa [ENNReal.ofReal_natCast] using h.memLp_ofReal (Nat.one_le_cast.mpr hk)

/-- Integrability of any sub-Gaussian moment-bounded random variable. -/
public theorem IsSubgaussianMomentBounded.integrable (h : IsSubgaussianMomentBounded X P B) :
    Integrable X P := memLp_one_iff_integrable.mp (by simpa using h.memLp_natCast le_rfl)

/-- Square-integrability (`MemLp X 2 P`) of any sub-Gaussian moment-bounded random variable. -/
public theorem IsSubgaussianMomentBounded.memLp_two (h : IsSubgaussianMomentBounded X P B) :
    MemLp X 2 P := by simpa using h.memLp_natCast (k := 2) (by omega)

/-- Fourth-moment `MemLp` membership (`MemLp X 4 P`) of a sub-Gaussian moment-bounded variable. -/
public theorem IsSubgaussianMomentBounded.memLp_four (h : IsSubgaussianMomentBounded X P B) :
    MemLp X 4 P := by simpa using h.memLp_natCast (k := 4) (by omega)

private lemma IsSubgaussianMomentBounded.aemeasurable (h : IsSubgaussianMomentBounded X P B) :
    AEMeasurable X P := h.integrable.aestronglyMeasurable.aemeasurable

private lemma IsSubgaussianMomentBounded.integrable_pow_two_mul
    (h : IsSubgaussianMomentBounded X P B) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ X ω ^ (2 * k)) P := by
  simpa only [Real.norm_eq_abs, (even_two_mul k).pow_abs] using
    (h.memLp_natCast (k := 2 * k) (by omega)).integrable_norm_pow (by omega)

private lemma IsSubgaussianMomentBounded.integral_pow_two_mul_le
    (h : IsSubgaussianMomentBounded X P B) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, X ω ^ (2 * k) ∂P ≤ ((2 * k : ℕ) : ℝ) ^ k * B ^ (2 * k) := by
  have h1 := h.integral_abs_rpow_le (p := (2 * k : ℕ)) (by exact_mod_cast (by omega : 1 ≤ 2 * k))
  have hfun : (fun ω ↦ |X ω| ^ ((2 * k : ℕ) : ℝ)) = fun ω ↦ X ω ^ (2 * k) := by
    ext ω; rw [Real.rpow_natCast, (even_two_mul k).pow_abs]
  rw [hfun, Real.rpow_natCast, mul_pow, pow_mul (Real.sqrt _),
    Real.sq_sqrt (Nat.cast_nonneg (2 * k))] at h1; linarith

/-- Monotonicity of `IsSubgaussianMomentBounded` in the constant $B$. -/
public theorem IsSubgaussianMomentBounded.mono (h : IsSubgaussianMomentBounded X P B₁)
    (hle : B₁ ≤ B₂) : IsSubgaussianMomentBounded X P B₂ :=
  ⟨h.nonneg.trans hle, fun p hp ↦ ⟨h.memLp_ofReal hp,
    (h.rpow_integral_abs_rpow_le hp).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg p))⟩⟩

/-- Almost-everywhere congruence of `IsSubgaussianMomentBounded`. -/
public theorem IsSubgaussianMomentBounded.congr (h : IsSubgaussianMomentBounded X P B)
    (hXY : X =ᵐ[P] Y) : IsSubgaussianMomentBounded Y P B := by
  refine ⟨h.nonneg, fun p hp ↦ ⟨(h.memLp_ofReal hp).ae_eq hXY, ?_⟩⟩
  have hae : (fun ω ↦ |Y ω| ^ p) =ᵐ[P] fun ω ↦ |X ω| ^ p :=
    hXY.symm.mono fun _ hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae hae]; exact h.rpow_integral_abs_rpow_le hp

/-- Symmetry of `IsSubgaussianMomentBounded` under negation. -/
public theorem IsSubgaussianMomentBounded.neg (h : IsSubgaussianMomentBounded X P B) :
    IsSubgaussianMomentBounded (-X) P B :=
  ⟨h.nonneg, fun p hp ↦ ⟨(h.memLp_ofReal hp).neg,
    by simpa only [Pi.neg_apply, abs_neg] using h.rpow_integral_abs_rpow_le hp⟩⟩

/-- Scaling of `IsSubgaussianMomentBounded` under multiplication by a real constant $c$. -/
public theorem IsSubgaussianMomentBounded.const_mul (h : IsSubgaussianMomentBounded X P B)
    (c : ℝ) : IsSubgaussianMomentBounded (fun ω ↦ c * X ω) P (|c| * B) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.nonneg, fun p hp ↦ ⟨(h.memLp_ofReal hp).const_mul c, ?_⟩⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hI : 0 ≤ ∫ ω, |X ω| ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrew : (fun ω ↦ |c * X ω| ^ p) = fun ω ↦ |c| ^ p * |X ω| ^ p := by
    ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (X ω))]
  rw [hrew, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hI,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.rpow_integral_abs_rpow_le hp) (abs_nonneg c)

private lemma integrable_abs_rpow_of_memLp {Z : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hZ : MemLp Z (ENNReal.ofReal p) P) : Integrable (fun ω ↦ |Z ω| ^ p) P := by
  have h1 := hZ.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1; simpa only [Real.norm_eq_abs] using h1

private lemma eLpNorm_ofReal_eq_ofReal_rpow {Z : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hZ : MemLp Z (ENNReal.ofReal p) P) :
    eLpNorm Z (ENNReal.ofReal p) P = ENNReal.ofReal ((∫ ω, |Z ω| ^ p ∂P) ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hZ.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have hEq : ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |Z ω| ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_of_memLp hp hZ)
      (ae_of_all P fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hEq, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity)]

/-- Triangle inequality for `IsSubgaussianMomentBounded` via Minkowski's inequality in $L^p(P)$. -/
public theorem IsSubgaussianMomentBounded.add (hX : IsSubgaussianMomentBounded X P B₁)
    (hY : IsSubgaussianMomentBounded Y P B₂) :
    IsSubgaussianMomentBounded (fun ω ↦ X ω + Y ω) P (B₁ + B₂) := by
  refine ⟨add_nonneg hX.nonneg hY.nonneg, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmem : MemLp (X + Y) (ENNReal.ofReal p) P := (hX.memLp_ofReal hp).add (hY.memLp_ofReal hp)
  refine ⟨hmem, ?_⟩
  have htri : eLpNorm (X + Y) (ENNReal.ofReal p) P ≤
      eLpNorm X (ENNReal.ofReal p) P + eLpNorm Y (ENNReal.ofReal p) P :=
    eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
  rw [eLpNorm_ofReal_eq_ofReal_rpow hp_pos hmem,
    eLpNorm_ofReal_eq_ofReal_rpow hp_pos (hX.memLp_ofReal hp),
    eLpNorm_ofReal_eq_ofReal_rpow hp_pos (hY.memLp_ofReal hp),
    ← ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) p) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)] at htri
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htri).trans
    (by linarith [hX.rpow_integral_abs_rpow_le hp, hY.rpow_integral_abs_rpow_le hp])

/-- Pullback of `IsSubgaussianMomentBounded` along a measure-preserving map. -/
public theorem IsSubgaussianMomentBounded.comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {f : Ω' → Ω} (hX : IsSubgaussianMomentBounded X P B)
    (hf : MeasurePreserving f Q P) : IsSubgaussianMomentBounded (X ∘ f) Q B := by
  refine ⟨hX.nonneg, fun p hp ↦ ⟨(hX.memLp_ofReal hp).comp_measurePreserving hf, ?_⟩⟩
  have hint := integrable_abs_rpow_of_memLp (zero_lt_one.trans_le hp) (hX.memLp_ofReal hp)
  have hcomp : ∫ ω', |X (f ω')| ^ p ∂Q = ∫ ω, |X ω| ^ p ∂(Q.map f) :=
    (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hint.aestronglyMeasurable)).symm
  rw [hf.map_eq] at hcomp; dsimp only [Function.comp_apply]; rw [hcomp]
  exact hX.rpow_integral_abs_rpow_le hp

/-- Law-invariance of `IsSubgaussianMomentBounded` under `ProbabilityTheory.HasLaw`. -/
public theorem HasLaw.isSubgaussianMomentBounded_iff {μ : Measure ℝ} (hX : HasLaw X μ P) :
    IsSubgaussianMomentBounded X P B ↔ IsSubgaussianMomentBounded id μ B := by
  simp only [PaperLib.ProbabilityTheory.isSubgaussianMomentBounded_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have hmem : MemLp X (ENNReal.ofReal p) P ↔ MemLp id (ENNReal.ofReal p) μ := by
    rw [← hX.map_eq, memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable]; rfl
  have hint : ∫ ω, |X ω| ^ p ∂P = ∫ x : ℝ, |x| ^ p ∂μ :=
    hX.integral_comp (f := fun x : ℝ ↦ |x| ^ p)
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)).aestronglyMeasurable)
  rw [hmem, hint]; rfl

/-- Law-invariance of `IsSubgaussianUnitVar` under `ProbabilityTheory.HasLaw`. -/
public theorem HasLaw.isSubgaussianUnitVar_iff {μ : Measure ℝ} (hX : HasLaw X μ P) :
    IsSubgaussianUnitVar X P B ↔ IsSubgaussianUnitVar id μ B := by
  have h2 : ∫ ω, X ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂μ :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) ((continuous_pow 2).aestronglyMeasurable)
  simp only [PaperLib.ProbabilityTheory.isSubgaussianUnitVar_iff,
    HasLaw.isSubgaussianMomentBounded_iff hX, hX.integral_eq, h2, id_eq]

/-- Underlying moment-growth bound of a variable in $\Gamma_B$. -/
public theorem IsSubgaussianUnitVar.isSubgaussianMomentBounded (h : IsSubgaussianUnitVar X P B) :
    IsSubgaussianMomentBounded X P B := h.1

/-- Vanishing expectation $\int X\,dP = 0$ for $X \in \Gamma_B$. -/
public theorem IsSubgaussianUnitVar.integral_eq_zero (h : IsSubgaussianUnitVar X P B) :
    ∫ ω, X ω ∂P = 0 := h.2.1

/-- Unit second moment $\int X^2\,dP = 1$ for $X \in \Gamma_B$. -/
public theorem IsSubgaussianUnitVar.integral_sq_eq_one (h : IsSubgaussianUnitVar X P B) :
    ∫ ω, X ω ^ 2 ∂P = 1 := h.2.2

/-- Integrability of any $X \in \Gamma_B$. -/
public theorem IsSubgaussianUnitVar.integrable (h : IsSubgaussianUnitVar X P B) :
    Integrable X P := h.1.integrable

/-- Square-integrability (`MemLp X 2 P`) of any $X \in \Gamma_B$. -/
public theorem IsSubgaussianUnitVar.memLp_two (h : IsSubgaussianUnitVar X P B) :
    MemLp X 2 P := h.1.memLp_two

/-- Fourth-moment `MemLp` membership (`MemLp X 4 P`) of any $X \in \Gamma_B$. -/
public theorem IsSubgaussianUnitVar.memLp_four (h : IsSubgaussianUnitVar X P B) :
    MemLp X 4 P := h.1.memLp_four

/-- Monotonicity of `IsSubgaussianUnitVar` in the constant $B$. -/
public theorem IsSubgaussianUnitVar.mono (h : IsSubgaussianUnitVar X P B₁) (hle : B₁ ≤ B₂) :
    IsSubgaussianUnitVar X P B₂ := ⟨h.1.mono hle, h.2⟩

/-- Symmetry of `IsSubgaussianUnitVar` under negation. -/
public theorem IsSubgaussianUnitVar.neg (h : IsSubgaussianUnitVar X P B) :
    IsSubgaussianUnitVar (-X) P B :=
  ⟨h.1.neg, by rw [show (-X) = fun ω ↦ -X ω from rfl, integral_neg, h.2.1, neg_zero],
    by simpa [Pi.neg_apply] using h.2.2⟩

/-- Scaling of `IsSubgaussianUnitVar` by a sign $c \in \{-1, 1\}$ ($c^2 = 1$). -/
public theorem IsSubgaussianUnitVar.const_mul (h : IsSubgaussianUnitVar X P B) {c : ℝ}
    (hc : c ^ 2 = 1) : IsSubgaussianUnitVar (fun ω ↦ c * X ω) P B := by
  have habs : |c| = 1 := by nlinarith [sq_abs c, abs_nonneg c]
  refine ⟨by simpa [habs] using h.1.const_mul c, by simp [integral_const_mul, h.2.1], ?_⟩
  rw [show (fun ω ↦ (c * X ω) ^ 2) = fun ω ↦ X ω ^ 2 by ext ω; rw [mul_pow, hc, one_mul], h.2.2]

/-- Evaluating the $p = 2$ moment condition on $\int X^2\,dP = 1$ forces $1 / \sqrt{2} \le B$. -/
public theorem IsSubgaussianUnitVar.one_div_sqrt_two_le (h : IsSubgaussianUnitVar X P B) :
    1 / Real.sqrt 2 ≤ B := by
  have h2 := h.1.rpow_integral_abs_rpow_le (p := 2) one_le_two
  rw [show (fun ω ↦ |X ω| ^ (2 : ℝ)) = fun ω ↦ X ω ^ 2 by ext ω; rw [Real.rpow_two, sq_abs],
    h.2.2, Real.one_rpow] at h2
  rwa [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]

/-- Strictly positive sub-Gaussian constant $0 < B$ for every $X \in \Gamma_B$. -/
public theorem IsSubgaussianUnitVar.pos_bound (h : IsSubgaussianUnitVar X P B) : 0 < B :=
  (div_pos one_pos (Real.sqrt_pos.mpr two_pos)).trans_le h.one_div_sqrt_two_le

end MomentBounded

/-! ### 2. Equivalence bridges with `HasSubgaussianMGF`, Gaussian perturbation, and witnesses -/

section MGFBridges

private lemma nat_factorial_le_pow_pred : ∀ m : ℕ, 1 ≤ m → m.factorial ≤ m ^ (m - 1)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | k + 2, _ =>
    (Nat.factorial_succ (k + 1)).trans_le <|
      (Nat.mul_le_mul_left (k + 2) (nat_factorial_le_pow_pred (k + 1) (by omega))).trans <|
        (Nat.mul_le_mul_left (k + 2) (Nat.pow_le_pow_left (by omega) k)).trans_eq
          (pow_succ' (k + 2) k).symm

private lemma hoeffdingMomentConst_rpow_le_sqrt {p : ℝ} (hp : 2 < p) :
    hoeffdingMomentConst p ^ (1 / p) ≤ Real.sqrt p := by
  have hp_pos : 0 < p := by linarith
  suffices h : hoeffdingMomentConst p ≤ (Real.sqrt p) ^ p by
    exact (Real.rpow_le_rpow (hoeffdingMomentConst_nonneg p) h (by positivity)).trans_eq
      (by rw [← Real.rpow_mul (Real.sqrt_nonneg p), mul_one_div_cancel hp_pos.ne', Real.rpow_one])
  rw [hoeffdingMomentConst_of_one_lt (by linarith)]
  have hrec : p * Real.Gamma (p / 2) = 2 * Real.Gamma (p / 2 + 1) := by
    rw [Real.Gamma_add_one (by positivity)]; ring
  have h2pow : 2 * (2 : ℝ) ^ (-p / 2) ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two (by linarith : -p / 2 ≤ -1)
    norm_num at this; linarith
  set m : ℕ := ⌈p / 2⌉₊
  have hm_ge2 : 2 ≤ m := Nat.succ_le_of_lt
    (Nat.one_lt_cast.mp ((by linarith : (1 : ℝ) < p / 2).trans_le (Nat.le_ceil _)))
  have hm_lt : (m : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha : p / 2 + 1 ∈ Ici (2 : ℝ) := by change (2 : ℝ) ≤ p / 2 + 1; linarith
  have hb : (m : ℝ) + 1 ∈ Ici (2 : ℝ) := by
    change (2 : ℝ) ≤ (m : ℝ) + 1; exact_mod_cast (by omega : 2 ≤ m + 1)
  have hG : Real.Gamma (p / 2 + 1) ≤ p ^ (p / 2) :=
    (Real.Gamma_strictMonoOn_Ici.monotoneOn ha hb (by linarith [Nat.le_ceil (p / 2)])).trans <|
      (Real.Gamma_nat_eq_factorial m).trans_le <|
        (by exact_mod_cast nat_factorial_le_pow_pred m (by omega) :
          (m.factorial : ℝ) ≤ ((m ^ (m - 1) : ℕ) : ℝ)).trans <|
          (by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) _ :
            ((m ^ (m - 1) : ℕ) : ℝ) ≤ p ^ (m - 1)).trans <|
            (Real.rpow_natCast p (m - 1)).symm.trans_le <|
              Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith)
  have hsqrt : p ^ (p / 2) = (Real.sqrt p) ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; congr 1; ring
  calc 2 ^ (-p / 2) * p * Real.Gamma (p / 2)
      = (2 * 2 ^ (-p / 2)) * Real.Gamma (p / 2 + 1) := by rw [mul_assoc, hrec]; ring
    _ ≤ 1 * p ^ (p / 2) :=
        mul_le_mul h2pow hG (Real.Gamma_pos_of_pos (by positivity)).le zero_le_one
    _ = (Real.sqrt p) ^ p := by rw [one_mul, hsqrt]

/-- **MGF-to-moment sub-Gaussian bridge**: on a probability space, `HasSubgaussianMGF X c P`
implies `IsSubgaussianMomentBounded X P (2 * Real.sqrt c)`. -/
public theorem HasSubgaussianMGF.isSubgaussianMomentBounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    IsSubgaussianMomentBounded X P (2 * Real.sqrt (c : ℝ)) := by
  set σ : ℝ := 2 * Real.sqrt (c : ℝ)
  have hσ : 0 ≤ σ := by positivity
  have hparam : Real.toNNReal (σ ^ 2 / 4) = c := NNReal.coe_injective <| by
    rw [Real.coe_toNNReal _ (by positivity)]; dsimp [σ]; rw [mul_pow, Real.sq_sqrt c.coe_nonneg]
    ring
  have hXσ : HasSubgaussianMGF X (Real.toNNReal (σ ^ 2 / 4)) P := hparam.symm ▸ hX
  refine ⟨hσ, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hint := (hXσ.integrable_abs_rpow_and_integral_le hσ hp_pos).1
  have hmem : MemLp X (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff hX.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    simpa only [Real.norm_eq_abs] using hint
  refine ⟨hmem, ?_⟩
  by_cases hp2 : p ≤ 2
  · have h2 := (hXσ.integrable_abs_rpow_and_integral_le hσ two_pos).2
    rw [show (2 : ℝ) ^ (-(2 : ℝ) / 2) * 2 * Real.Gamma ((2 : ℝ) / 2) = 1 by norm_num,
      one_mul, Real.rpow_two] at h2
    have hle_eLp : eLpNorm X (ENNReal.ofReal p) P ≤ eLpNorm X (ENNReal.ofReal 2) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2)
    rw [eLpNorm_ofReal_eq_ofReal_rpow hp_pos hmem,
      eLpNorm_ofReal_eq_ofReal_rpow two_pos (by simpa using hX.memLp 2)] at hle_eLp
    have h2_le : (∫ ω, |X ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ σ :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2) h2
        (by positivity)).trans_eq (by rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ]; norm_num)
    have h2_nn : 0 ≤ (∫ ω, |X ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2) _
    exact (((ENNReal.ofReal_le_ofReal_iff h2_nn).mp hle_eLp).trans h2_le).trans
      (le_mul_of_one_le_right hσ (Real.one_le_sqrt.mpr hp))
  · push Not at hp2
    exact (hXσ.rpow_integral_abs_rpow_le_hoeffdingMomentConst hσ hp_pos).trans
      ((mul_le_mul_of_nonneg_right (hoeffdingMomentConst_rpow_le_sqrt hp2) hσ).trans_eq
        (mul_comm _ _))

private lemma two_mul_pow_mul_factorial_le_four_pow_mul_two_mul_factorial (k : ℕ) :
    ((2 * k : ℕ) : ℝ) ^ k * (k.factorial : ℝ) ≤ 4 ^ k * ((2 * k).factorial : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hexp : ((2 * k : ℕ) : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp ((2 * k : ℕ)) :=
      (Finset.single_le_sum (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self (2 * k)))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (2 * k)) (2 * k + 1))
    have he8 : Real.exp ((2 * k : ℕ)) ≤ 8 ^ k := by
      have he1 : Real.exp 1 ≤ (28 / 10 : ℝ) := by linarith [Real.exp_one_lt_d9]
      rw [show Real.exp ((2 * k : ℕ)) = (Real.exp 1 ^ 2) ^ k by
        rw [← exp_natCast_mul, ← exp_natCast_mul]; push_cast; ring_nf]
      exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he1 2) k).trans
        (pow_le_pow_left₀ (by positivity) (by norm_num) k)
    have h1 : ((2 * k : ℕ) : ℝ) ^ (2 * k) ≤ 8 ^ k * ((2 * k).factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp (hexp.trans he8)
    have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h2 : 2 ^ k * (((2 * k : ℕ) : ℝ) ^ k * (k.factorial : ℝ)) ≤ ((2 * k : ℕ) : ℝ) ^ (2 * k) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity))
        (by positivity)).trans_eq (by rw [pow_mul', Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring)
    exact le_of_mul_le_mul_left
      (h2.trans (h1.trans_eq (by rw [← mul_assoc, ← mul_pow]; norm_num))) (by positivity)

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_even_exp_add_exp_neg (u : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * u ^ (2 * k) / ((2 * k).factorial : ℝ))
      (Real.exp u + Real.exp (-u)) := by
  have hadd : HasSum (fun n : ℕ ↦ (u ^ n + (-u) ^ n) / (n.factorial : ℝ))
      (Real.exp u + Real.exp (-u)) :=
    by simpa [add_div] using (hasSum_exp_real u).add (hasSum_exp_real (-u))
  rw [← (mul_right_injective₀ (a := 2) two_ne_zero).hasSum_iff] at hadd
  · exact hadd.congr_fun fun k ↦ by
      dsimp only [Function.comp_apply]; rw [(even_two_mul k).neg_pow]; ring
  · intro n hn; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact absurd ⟨k, rfl⟩ hn
    · rw [(Odd.neg_pow ⟨k, rfl⟩ u)]; ring

private lemma integrable_and_integral_exp_add_exp_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {D : ℝ}
    (hZ : IsSubgaussianMomentBounded Z P D) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Z ω)) P ∧
      ∫ ω, (Real.exp (t * Z ω) + Real.exp (-(t * Z ω))) ∂P ≤
        2 * Real.exp (4 * D ^ 2 * t ^ 2) := by
  have hD : 0 ≤ D := hZ.nonneg
  have hpoint (ω : Ω) :
      ∑' k : ℕ, ENNReal.ofReal (2 * (t * Z ω) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
        ENNReal.ofReal (Real.exp (t * Z ω) + Real.exp (-(t * Z ω))) := by
    have hs := hasSum_even_exp_add_exp_neg (t * Z ω)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      have := Even.pow_nonneg (even_two_mul k) (t * Z ω); positivity) hs.summable, hs.tsum_eq]
  have hterm_le (k : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (2 * (t * Z ω) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂P ≤
        ENNReal.ofReal (2 * ((4 * D ^ 2 * t ^ 2) ^ k / (k.factorial : ℝ))) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hint_k : Integrable
          (fun ω ↦ 2 * (t * Z ω) ^ (2 * k) / ((2 * k).factorial : ℝ)) P :=
        (((hZ.integrable_pow_two_mul hk1).const_mul (2 * t ^ (2 * k))).div_const
          (((2 * k).factorial : ℝ))).congr
          (ae_of_all P fun ω ↦ by dsimp only; rw [mul_pow]; ring)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all P fun ω ↦ by
        have := Even.pow_nonneg (even_two_mul k) (t * Z ω); positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpull : ∫ ω, 2 * (t * Z ω) ^ (2 * k) / ((2 * k).factorial : ℝ) ∂P =
          (2 * t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ ω, Z ω ^ (2 * k) ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [mul_pow]; ring)
      rw [hpull]
      have ht_nn : 0 ≤ t ^ (2 * k) := Even.pow_nonneg (even_two_mul k) t
      have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcomb := two_mul_pow_mul_factorial_le_four_pow_mul_two_mul_factorial k
      calc (2 * t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ ω, Z ω ^ (2 * k) ∂P
          ≤ (2 * t ^ (2 * k) / ((2 * k).factorial : ℝ)) * (((2 * k : ℕ) : ℝ) ^ k * D ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left (hZ.integral_pow_two_mul_le hk1) (by positivity)
        _ = (2 * (D ^ 2) ^ k * t ^ (2 * k)) * (((2 * k : ℕ) : ℝ) ^ k / ((2 * k).factorial : ℝ)) :=
            by rw [pow_mul D 2 k]; ring
        _ ≤ (2 * (D ^ 2) ^ k * t ^ (2 * k)) * (4 ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hfac_pos hkfac_pos).mpr hcomb)
              (by positivity)
        _ = 2 * ((4 * D ^ 2 * t ^ 2) ^ k / (k.factorial : ℝ)) := by rw [pow_mul t 2 k]; ring
  have hs_rhs := (hasSum_exp_real (4 * D ^ 2 * t ^ 2)).mul_left 2
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z ω) + Real.exp (-(t * Z ω))) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (4 * D ^ 2 * t ^ 2)) := by
    rw [lintegral_congr fun ω ↦ (hpoint ω).symm, lintegral_tsum fun k ↦
      ((((hZ.aemeasurable.const_mul t).pow_const (2 * k)).const_mul 2).div_const _).ennreal_ofReal]
    exact (tsum_le_tsum hterm_le).trans_eq <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_rhs.summable, hs_rhs.tsum_eq]
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * Z ω) + Real.exp (-(t * Z ω))) P :=
    ⟨(((hZ.aemeasurable.const_mul t).exp).add
        ((hZ.aemeasurable.const_mul t).neg.exp)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all P fun _ ↦ by positivity)).mpr
        (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_sum.mono' ((hZ.aemeasurable.const_mul t).exp.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_pos (-(t * Z ω))]), ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all P fun _ ↦ by positivity)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

/-- **Moment-to-MGF sub-Gaussian bridge**: on a probability space, any centered random variable
satisfying `IsSubgaussianMomentBounded X P B` has a sub-Gaussian MGF with variance proxy
`32 * B ^ 2`. -/
public theorem IsSubgaussianMomentBounded.hasSubgaussianMGF_of_integral_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {B : ℝ}
    (hX : IsSubgaussianMomentBounded X P B) (hmean : ∫ ω, X ω ∂P = 0) :
    HasSubgaussianMGF X ⟨32 * B ^ 2, by positivity⟩ P := by
  refine ⟨fun t ↦ (integrable_and_integral_exp_add_exp_neg_le hX t).1, fun t ↦ ?_⟩
  have hint_neg := (integrable_and_integral_exp_add_exp_neg_le hX (-t)).1
  have hjensen : 1 ≤ ∫ ω, Real.exp ((-t) * X ω) ∂P := by
    have h1 := integral_mono
      (integrable_fun_add (integrable_const 1) (hX.integrable.const_mul (-t)))
      hint_neg fun ω ↦ by dsimp only; linarith [Real.add_one_le_exp ((-t) * X ω)]
    rwa [integral_add (integrable_const 1) (hX.integrable.const_mul (-t)), integral_const,
      probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero] at h1
  let Z : Ω × Ω → ℝ := fun p ↦ X p.1 - X p.2
  have hZ_bdd : IsSubgaussianMomentBounded Z (P.prod P) (B + B) := by
    have h1 := hX.comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := P) (ν := P))
    have h2 := (hX.comp_measurePreserving
      (MeasureTheory.measurePreserving_snd (μ := P) (ν := P))).neg
    simpa only [Z, sub_eq_add_neg, Function.comp_def, Pi.neg_apply] using h1.add h2
  have hZ_exp := integrable_and_integral_exp_add_exp_neg_le hZ_bdd t
  have hswap : ∫ p : Ω × Ω, Real.exp (-(t * Z p)) ∂(P.prod P) =
      ∫ p : Ω × Ω, Real.exp (t * Z p) ∂(P.prod P) := by
    have hmp : MeasurePreserving Prod.swap (P.prod P) (P.prod P) := Measure.measurePreserving_swap
    have h1 : ∫ p : Ω × Ω, Real.exp (t * Z p) ∂(P.prod P) =
        ∫ p : Ω × Ω, Real.exp (t * Z (Prod.swap p)) ∂(P.prod P) := by
      nth_rw 1 [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hZ_exp.1.aestronglyMeasurable)
    rw [h1]; exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp [Z]; congr 1; ring)
  have hZ_int_neg : Integrable (fun p : Ω × Ω ↦ Real.exp (-(t * Z p))) (P.prod P) := by
    simpa [neg_mul] using (integrable_and_integral_exp_add_exp_neg_le hZ_bdd (-t)).1
  have hZ_bound : ∫ p : Ω × Ω, Real.exp (t * Z p) ∂(P.prod P) ≤ Real.exp (16 * B ^ 2 * t ^ 2) := by
    have hsum := hZ_exp.2
    rw [integral_add hZ_exp.1 hZ_int_neg, hswap,
      show 4 * (B + B) ^ 2 * t ^ 2 = 16 * B ^ 2 * t ^ 2 by ring] at hsum; linarith
  calc mgf X P t
      ≤ (∫ ω₁, Real.exp (t * X ω₁) ∂P) * (∫ ω₂, Real.exp ((-t) * X ω₂) ∂P) := by
        rw [mgf]; exact (mul_one _).symm.trans_le
          (mul_le_mul_of_nonneg_left hjensen (integral_nonneg fun _ ↦ Real.exp_nonneg _))
    _ = ∫ p : Ω × Ω, Real.exp (t * Z p) ∂(P.prod P) :=
        (integral_prod_mul (fun ω₁ ↦ Real.exp (t * X ω₁))
          (fun ω₂ ↦ Real.exp ((-t) * X ω₂))).symm.trans
          (integral_congr_ae (ae_of_all _ fun p ↦ by
            dsimp only [Z]; rw [← Real.exp_add]; congr 1; ring))
    _ ≤ Real.exp ((⟨32 * B ^ 2, by positivity⟩ : ℝ≥0) * t ^ 2 / 2) :=
        hZ_bound.trans_eq (by congr 1; push_cast; ring)

/-- Every variable in $\Gamma_B$ on a probability space has a sub-Gaussian MGF with variance proxy
`32 * B ^ 2`. -/
public theorem IsSubgaussianUnitVar.hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {B : ℝ}
    (hX : IsSubgaussianUnitVar X P B) :
    HasSubgaussianMGF X ⟨32 * B ^ 2, by positivity⟩ P :=
  hX.1.hasSubgaussianMGF_of_integral_eq_zero hX.2.1

/-- **Stability of $\Gamma_B$ under independent Gaussian perturbation**: if $\mu$ is a probability
measure on $\mathbb{R}$ with `IsSubgaussianUnitVar id μ B` and $\sigma \ge 0$, then the
variance-normalized convolution $(\mu * \mathcal{N}(0, \sigma^2))$ pushed forward by
$(1 + \sigma^2)^{-1/2}$ satisfies `IsSubgaussianUnitVar id _ (B + 2 * σ)`. -/
public theorem isSubgaussianUnitVar_map_conv_gaussianReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {B σ : ℝ} (hμ : IsSubgaussianUnitVar id μ B)
    (hσ0 : 0 ≤ σ) :
    IsSubgaussianUnitVar id
      ((μ.conv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
        (fun x ↦ (Real.sqrt (1 + σ ^ 2))⁻¹ * x)) (B + 2 * σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let ν : Measure ℝ := gaussianReal 0 v
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  set s : ℝ := (Real.sqrt (1 + σ ^ 2))⁻¹
  let Q : Measure (ℝ × ℝ) := μ.prod ν
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith))
  have hs_sq : s ^ 2 * (1 + σ ^ 2) = 1 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hlaw : HasLaw (fun p : ℝ × ℝ ↦ s * (p.1 + p.2)) ((μ.conv ν).map (fun x ↦ s * x)) Q :=
    ⟨by fun_prop, by rw [Measure.conv, Measure.map_map (by fun_prop) (by fun_prop)]; rfl⟩
  rw [← HasLaw.isSubgaussianUnitVar_iff hlaw]
  have hfst : HasLaw Prod.fst μ Q := (MeasureTheory.measurePreserving_fst (μ := μ) (ν := ν)).hasLaw
  have hsnd : HasLaw Prod.snd ν Q := (MeasureTheory.measurePreserving_snd (μ := μ) (ν := ν)).hasLaw
  have hX_bdd : IsSubgaussianMomentBounded Prod.fst Q B :=
    (HasLaw.isSubgaussianMomentBounded_iff hfst).mpr hμ.1
  have hν_subg : HasSubgaussianMGF id v ν :=
    ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
      fun t ↦ by rw [mgf_id_gaussianReal]; dsimp only; rw [zero_mul, zero_add]⟩
  have hG_bdd : IsSubgaussianMomentBounded Prod.snd Q (2 * σ) := by
    have h1 := (HasLaw.isSubgaussianMomentBounded_iff hsnd).mpr
      (HasSubgaussianMGF.isSubgaussianMomentBounded hν_subg)
    rwa [show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_sq hσ0] at h1
  have hsum_bdd : IsSubgaussianMomentBounded (fun p : ℝ × ℝ ↦ s * (p.1 + p.2)) Q (B + 2 * σ) :=
    ((hX_bdd.add hG_bdd).const_mul s).mono (by rw [abs_of_pos hs_pos]; nlinarith [hμ.1.nonneg])
  have hμ0 : ∫ x : ℝ, x ∂μ = 0 := hμ.2.1
  have hμ2 : ∫ x : ℝ, x ^ 2 ∂μ = 1 := hμ.2.2
  have hν0 : ∫ y : ℝ, y ∂ν = 0 := integral_id_gaussianReal
  have hmean : ∫ p : ℝ × ℝ, s * (p.1 + p.2) ∂Q = 0 := by
    rw [integral_const_mul, integral_add hX_bdd.integrable hG_bdd.integrable,
      hfst.integral_eq, hsnd.integral_eq, hμ0, hν0, add_zero, mul_zero]
  have hν_sq : ∫ y : ℝ, y ^ 2 ∂ν = σ ^ 2 := by
    have hv : variance (fun x : ℝ ↦ x) (gaussianReal 0 v) = v := variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simp only [sub_zero] at hv; exact hv
  have hsq : ∫ p : ℝ × ℝ, (s * (p.1 + p.2)) ^ 2 ∂Q = 1 := by
    have hX2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) Q := hX_bdd.integrable_pow_two_mul le_rfl
    have hG2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) Q := hG_bdd.integrable_pow_two_mul le_rfl
    have hXG : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) Q :=
      (hX_bdd.memLp_two.integrable_mul hG_bdd.memLp_two).const_mul 2
    have hfst2 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂Q = ∫ x : ℝ, x ^ 2 ∂μ :=
      hfst.integral_comp (f := fun x ↦ x ^ 2) ((continuous_pow 2).aestronglyMeasurable)
    have hsnd2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂Q = ∫ y : ℝ, y ^ 2 ∂ν :=
      hsnd.integral_comp (f := fun y ↦ y ^ 2) ((continuous_pow 2).aestronglyMeasurable)
    have hexpand : (fun p : ℝ × ℝ ↦ (s * (p.1 + p.2)) ^ 2) =
        fun p ↦ s ^ 2 * ((p.1 ^ 2 + 2 * (p.1 * p.2)) + p.2 ^ 2) := by ext p; ring
    rw [hexpand, integral_const_mul, integral_add (integrable_fun_add hX2 hXG) hG2,
      integral_add hX2 hXG, integral_const_mul,
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hfst2, hsnd2, hμ0, hν0, hμ2, hν_sq]
    simpa using hs_sq
  exact ⟨hsum_bdd, hmean, hsq⟩

/-- Positive witness: `TauCeti.Probability.rademacherMeasure` lies in $\Gamma_1$. -/
public theorem isSubgaussianUnitVar_rademacherMeasure :
    IsSubgaussianUnitVar id TauCeti.Probability.rademacherMeasure 1 := by
  refine ⟨⟨zero_le_one, fun p hp ↦ ?_⟩, TauCeti.Probability.integral_id_rademacherMeasure,
    by simp [TauCeti.Probability.integral_pow_rademacherMeasure]⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨(integrable_norm_rpow_iff aestronglyMeasurable_id (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top).mp (TauCeti.Probability.integrable_rademacherMeasure _), ?_⟩
  have hae : (fun x : ℝ ↦ |x| ^ p) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp
  dsimp only [id_eq]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, Real.one_rpow, one_mul]
  exact Real.one_le_sqrt.mpr hp

/-- Positive witness: the standard Gaussian measure `gaussianReal 0 1` lies in $\Gamma_2$. -/
public theorem isSubgaussianUnitVar_gaussianReal_zero_one :
    IsSubgaussianUnitVar id (gaussianReal 0 1) 2 := by
  have hsubg : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
      fun t ↦ by rw [mgf_id_gaussianReal]; dsimp only; rw [zero_mul, zero_add]⟩
  have hmom := HasSubgaussianMGF.isSubgaussianMomentBounded hsubg
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one] at hmom
  have hv : variance (fun x : ℝ ↦ x) (gaussianReal 0 1) = (1 : ℝ≥0) := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  exact ⟨hmom, integral_id_gaussianReal, by simpa using hv⟩

/-- Negative witness: the identically zero random variable never lies in $\Gamma_B$. -/
public theorem not_isSubgaussianUnitVar_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ) : ¬ IsSubgaussianUnitVar (0 : Ω → ℝ) P B := by
  intro h; have hsq := h.integral_sq_eq_one; simp at hsq

/-- Negative witness on $(\mathbb{R}, \mathcal{N}(0, 1))$: the super-exponential observable
$x \mapsto \exp(x^2)$ fails `IsSubgaussianMomentBounded` for every $B \in \mathbb{R}$. -/
public theorem not_isSubgaussianMomentBounded_exp_sq_gaussianReal (B : ℝ) :
    ¬ IsSubgaussianMomentBounded (fun x : ℝ ↦ Real.exp (x ^ 2)) (gaussianReal 0 1) B := by
  intro h; have hint := h.integrable
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hconst : Integrable (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹) volume :=
    hint.mono' aestronglyMeasurable_const (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg hc_pos.le, gaussianPDF_def,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      exact ((mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ x ^ 2 / 2))
          hc_pos.le)).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring))
  have : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure hc_pos.ne').mp hconst
  exact absurd Real.volume_univ (measure_ne_top volume univ)

end MGFBridges

end PaperLib.ProbabilityTheory
