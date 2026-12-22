module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sobolev Coercivity, Reaction Absorption, and Pointwise Oscillation Upgrade

This module collects the analytical bridge estimates used in the proof of the
Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity theorem for
divergence-form second-order linear uniformly elliptic Dirichlet problems
$-\mathrm{div}(a \nabla u) + c u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$, with
$f \in L^r(\Omega, \mu)$ ($r > \max(1, n / 2)$):

1. Uniform Poincaré coercivity on finite-measure open domains for zero-drift uniformly elliptic
   forms with bounded nonnegative potential $c$.
2. Quantitative $W_0^{1,2}(\Omega, \mu)$ a priori norm bounds deduced from coercivity together with
   an a.e. $L^\infty$ bound $|u| \le K_{\mathrm{st}} \|f\|_{L^r(\Omega, \mu)}$.
3. Sobolev--Hölder pairing integrability of $f v$ for $f \in L^r(\Omega, \mu)$ and
   $v \in W_0^{1,2}(\Omega, \mu)$.
4. Absorption of the zeroth-order reaction term $c u$ into the modified supercritical forcing
   $g = f - c u \in L^r(\Omega, \mu)$ to reduce the weak equation to pure principal form.
5. Interior continuity of the zero-extended precise representative and scale-invariant interior
   ball oscillation bounds matching the global Hölder patching theorem.
6. Pointwise boundary power-law decay upgraded from a.e. boundary oscillation decay under uniform
   exterior measure density.

## Main declarations

* `TauCeti.PDE.exists_poincare_coercive_constant`: uniform Poincaré coercivity constant on a
  finite-measure open domain for zero-drift uniformly elliptic forms.
* `TauCeti.PDE.norm_w1p0_le_of_coercive_and_ae_abs_le`: $W_0^{1,2}$ a priori norm estimate from
  coercivity and an a.e. $L^\infty$ bound in terms of $\|f\|_{L^r}$.
* `TauCeti.PDE.absorb_reaction_term`: absorption of $c u$ into $g = f - c u \in L^r(\Omega, \mu)$
  with uniform $L^r$ norm control and reduction to pure principal weak form.
* `TauCeti.PDE.interior_continuity_and_ball_oscillation`: interior continuity, uniform bound, and
  scale-invariant interior ball oscillation estimate for the indicator precise representative.
* `TauCeti.PDE.boundary_decay_of_hasExteriorMeasureDensity`: pointwise boundary power-law decay
  upgraded from inhomogeneous a.e. boundary decay under uniform exterior measure density.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### Auxiliary Sobolev, absorption, interior Hölder, and boundary-upgrade estimates -/

section Helpers

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private lemma card_mul_two_sub_lt_two_mul {r : ℝ≥0} (hr : 1 < r)
    (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    (Fintype.card ι : ℝ) * (2 - r) < 2 * r := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  nlinarith [mul_pos hn (sub_pos.mpr hr1)]

/-- Uniform Poincaré coercivity constant on a finite-measure open set `Omega ⊆ ℝ^ι` for zero-drift
uniformly elliptic forms with bounded nonnegative potential `c`. -/
theorem exists_poincare_coercive_constant [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} (hOmega : mu Omega ≠ ∞) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Lam gamma : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {c : EuclideanSpace ℝ ι → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      ∀ w : W1p0 mu Omega 2,
        c₀ * ‖(w : W1p mu Omega 2)‖ ^ 2 ≤
          energyFormH1 a 0 c (w : W1p mu Omega 2) (w : W1p mu Omega 2) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 (mu.restrict Omega) ≤
        P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOmega), fun v ↦
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt hOmega
        (le_rfl : (2 : ℝ≥0∞) ≤ (2 : ℝ≥0)) (by simp) (by rw [hfin]; positivity) v.property⟩
  have hPR : ∀ v : W1p0 mu Omega 2,
      ‖W1p.value (v : W1p mu Omega 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p mu Omega 2)‖ :=
    fun v ↦ by
    simpa [ENNReal.toReal_mul, ← Lp.norm_def] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
  exact ⟨lam / (P.toReal ^ 2 + 1), by positivity, fun hell ha hc hc_bound hc_nonneg w ↦
    hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) ha hc
      (fun _ _ ↦ rfl) hc_bound hc_nonneg (hPR w)⟩

omit [Nonempty ι] in
/-- Combining Poincaré coercivity with an a.e. `L^∞` bound `|u| ≤ K_st * ‖f‖_{L^r}` on a
finite-measure open domain yields the quantitative `W_0^{1,2}` a priori norm bound
`‖u‖ ≤ √(K_st * μ(Ω)^(1 - r⁻¹) / c₀) * ‖f‖_{L^r}`. -/
theorem norm_w1p0_le_of_coercive_and_ae_abs_le {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
    {r : ℝ≥0} {c₀ K_st : ℝ} {u : W1p0 mu Omega 2}
    (hOmega : mu Omega ≠ ∞) (hr : 1 < r) (hc₀ : 0 < c₀) (hK_st : 0 ≤ K_st)
    (hf : MemLp f r (mu.restrict Omega))
    (hcoer : c₀ * ‖(u : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 a 0 c (u : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hsol : energyFormH1 a 0 c (u : W1p mu Omega 2) (u : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu)
    (hae : ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (u : W1p mu Omega 2) x| ≤ K_st * (eLpNorm f r (mu.restrict Omega)).toReal) :
    ‖(u : W1p mu Omega 2)‖ ≤ Real.sqrt (K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) / c₀) *
      (eLpNorm f r (mu.restrict Omega)).toReal := by
  set ν := mu.restrict (Omega : Set (EuclideanSpace ℝ ι))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hOmega
  set F : ℝ := (eLpNorm f r ν).toReal
  have hF_nn : 0 ≤ F := ENNReal.toReal_nonneg
  have hr1 : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hr.le
  have hf1_int : Integrable f ν := hf.integrable hr1
  have hf_l1 : ∫ x in Omega, ‖f x‖ ∂mu ≤ mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) * F := by
    have h := hf.integral_norm_le_mul_eLpNorm hr1
    have hvol : (ν univ ^ (1 - 1 / ((r : ℝ≥0∞)).toReal)).toReal =
        mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) := by
      rw [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, one_div]; rfl
    rw [hvol] at h
    exact h
  have hmul_int : Integrable (fun x ↦ f x * W1p.value (u : W1p mu Omega 2) x) ν := by
    have hu_top : MemLp (W1p.value (u : W1p mu Omega 2)) ∞ ν :=
      MemLp.of_bound (Lp.memLp (W1p.value (u : W1p mu Omega 2))).aestronglyMeasurable (K_st * F)
        (hae.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
    exact (hu_top.integrable_mul (memLp_one_iff_integrable.2 hf1_int)).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  have hint_le : ∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu ≤
      K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) * F ^ 2 := by
    calc ∫ x in Omega, f x * W1p.value (u : W1p mu Omega 2) x ∂mu
        ≤ ∫ x in Omega, |f x| * (K_st * F) ∂mu := by
          refine integral_mono_ae hmul_int (hf1_int.norm.mul_const (K_st * F)) ?_
          filter_upwards [hae] with x hx
          calc f x * W1p.value (u : W1p mu Omega 2) x
              ≤ |f x * W1p.value (u : W1p mu Omega 2) x| := le_abs_self _
            _ = |f x| * |W1p.value (u : W1p mu Omega 2) x| := abs_mul _ _
            _ ≤ |f x| * (K_st * F) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = (∫ x in Omega, ‖f x‖ ∂mu) * (K_st * F) := by
          simp_rw [← Real.norm_eq_abs]; exact integral_mul_const _ _
      _ ≤ (mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) * F) * (K_st * F) :=
          mul_le_mul_of_nonneg_right hf_l1 (mul_nonneg hK_st hF_nn)
      _ = K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) * F ^ 2 := by ring
  have hsq : ‖(u : W1p mu Omega 2)‖ ^ 2 ≤
      (K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) / c₀) * F ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith [hcoer.trans_eq hsol, hint_le]
  have hrad_nn : 0 ≤ K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) / c₀ :=
    div_nonneg (mul_nonneg hK_st (Real.rpow_nonneg measureReal_nonneg _)) hc₀.le
  calc ‖(u : W1p mu Omega 2)‖ = Real.sqrt (‖(u : W1p mu Omega 2)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) / c₀) * F ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) / c₀) * F := by
        rw [Real.sqrt_mul hrad_nn, Real.sqrt_sq hF_nn]

/-- Absorbing the zeroth-order reaction term `c u` into `g = f - c u` preserves `L^r(Omega, mu)`
integrability with a uniform constant and converts the weak equation `-div(a ∇u) + c u = f` to
pure principal form `-div(a ∇u) = g`. -/
theorem absorb_reaction_term [DecidableEq ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
    {lam Lam gamma K_st : ℝ} {r : ℝ≥0} {u : W1p0 mu Omega 2}
    (hOmega : mu Omega ≠ ∞) (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hgamma : 0 ≤ gamma) (hK_st : 0 ≤ K_st)
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hf : MemLp f r (mu.restrict Omega))
    (hsol : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hae : ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (u : W1p mu Omega 2) x| ≤ K_st * (eLpNorm f r (mu.restrict Omega)).toReal) :
    let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ f x - c x * W1p.value (u : W1p mu Omega 2) x
    MemLp g r (mu.restrict Omega) ∧
      (eLpNorm g r (mu.restrict Omega)).toReal ≤
        (1 + gamma * K_st * mu.real (Omega : Set _) ^ ((r : ℝ)⁻¹)) *
          (eLpNorm f r (mu.restrict Omega)).toReal ∧
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  intro g
  set ν := mu.restrict (Omega : Set (EuclideanSpace ℝ ι))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hOmega
  set F : ℝ := (eLpNorm f r ν).toReal
  have hF_nn : 0 ≤ F := ENNReal.toReal_nonneg
  have hcu_bound : ∀ᵐ x ∂ν, ‖c x * W1p.value (u : W1p mu Omega 2) x‖ ≤ gamma * (K_st * F) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hae] with x hxO hux
    rw [norm_mul, Real.norm_eq_abs (W1p.value _ x)]
    exact mul_le_mul (hc_bound x hxO) hux (abs_nonneg _) hgamma
  have hcu_mem : MemLp (fun x ↦ c x * W1p.value (u : W1p mu Omega 2) x) r ν :=
    MemLp.of_bound (hc.mul (Lp.memLp (W1p.value (u : W1p mu Omega 2))).aestronglyMeasurable)
      (gamma * (K_st * F)) hcu_bound
  have hg_mem : MemLp g r ν := hf.sub hcu_mem
  have hcu_eLp : (eLpNorm (fun x ↦ c x * W1p.value (u : W1p mu Omega 2) x) r ν).toReal ≤
      gamma * K_st * mu.real (Omega : Set _) ^ ((r : ℝ)⁻¹) * F := by
    have hle := eLpNorm_le_of_ae_bound hcu_mem.aestronglyMeasurable hcu_bound (p := (r : ℝ≥0∞))
    have hfin : ν univ ^ (r : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (gamma * (K_st * F)) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simpa [ν] using hOmega))
        ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      Measure.restrict_apply_univ, ENNReal.coe_toReal] at hto
    exact hto.trans_eq (by dsimp only [Measure.real]; ring)
  have hg_eLp : (eLpNorm g r ν).toReal ≤
      (1 + gamma * K_st * mu.real (Omega : Set _) ^ ((r : ℝ)⁻¹)) * F := by
    have h1 : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hr.le
    have htri : eLpNorm g r ν ≤ eLpNorm f r ν +
        eLpNorm (fun x ↦ c x * W1p.value (u : W1p mu Omega 2) x) r ν := eLpNorm_sub_le h1
    have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,
      hcu_mem.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hf.eLpNorm_ne_top hcu_mem.eLpNorm_ne_top] at hsum
    linarith
  refine ⟨hg_mem, hg_eLp, fun v ↦ ?_⟩
  have hrn' : (finrank ℝ (EuclideanSpace ℝ ι) : ℝ) * (2 - r) < 2 * r := by
    rw [finrank_euclideanSpace]
    exact card_mul_two_sub_lt_two_mul hr hrn
  have hfv_int := W1p0.integrable_mul_value_of_memLp hOmega hr hrn' hf v
  have hcuv_int := W1p0.integrable_mul_value_of_memLp hOmega hr hrn' hcu_mem v
  have hcoeff0 : MemLp (fun x ↦ energyIntegrand (a x) (0 : EuclideanSpace ℝ ι) (0 : ℝ)) ⊤ ν :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0) hell.upper_nonneg
      ha aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcoeffc : MemLp (fun x ↦ energyIntegrand (a x) (0 : EuclideanSpace ℝ ι) (c x)) ⊤ ν :=
    memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) hell.upper_nonneg
      ha aestronglyMeasurable_const hc (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
      (fun _ _ ↦ by simp) hc_bound
  have hsplit : energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, c x * W1p.value (u : W1p mu Omega 2) x *
          W1p.value (v : W1p mu Omega 2) x ∂mu := by
    have hsub := energyFormH1_sub (a := a) (b := 0) (c := c) (a' := a) (b' := 0) (c' := 0)
      hcoeffc hcoeff0 (u : W1p mu Omega 2) (v : W1p mu Omega 2)
    have hdiff_eq : energyFormH1 (a - a) (0 - 0) (c - 0)
        (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, c x * W1p.value (u : W1p mu Omega 2) x *
          W1p.value (v : W1p mu Omega 2) x ∂mu := by
      rw [energyFormH1_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [energyIntegrand_apply, jetField_apply, mul_assoc]
    linarith
  have hsub_int : ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu =
      (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) -
        ∫ x in Omega, c x * W1p.value (u : W1p mu Omega 2) x *
          W1p.value (v : W1p mu Omega 2) x ∂mu := by
    rw [← integral_sub hfv_int hcuv_int]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [g]; ring)
  linarith [hsol v]

omit [Nonempty ι] in
/-- An a.e. bound `|W1p.value u| ≤ M` on an open subset `U ⊆ Omega` upgrades to a pointwise bound
on any function `uc` continuous on `Omega` and agreeing a.e. with `W1p.value u` on `Omega`. -/
private lemma abs_le_of_continuousOn_of_ae_abs_le {Omega : Opens (EuclideanSpace ℝ ι)}
    {U : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_sub : U ⊆ (Omega : Set _))
    {u : W1p mu Omega 2} {uc : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hcont : ContinuousOn uc (Omega : Set _))
    (hae_eq : uc =ᵐ[mu.restrict Omega] W1p.value u)
    (hae_le : ∀ᵐ x ∂mu.restrict U, |W1p.value u x| ≤ M) :
    ∀ x ∈ U, |uc x| ≤ M := by
  intro x hx
  by_contra hgt
  push Not at hgt
  have hcont_at : ContinuousAt (fun z ↦ |uc z|) x :=
    (hcont.continuousAt (Omega.isOpen.mem_nhds (hU_sub hx))).abs
  have hmem : {z | M < |uc z|} ∈ 𝓝 x := hcont_at.preimage_mem_nhds (Ioi_mem_nhds hgt)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem (hU_open.mem_nhds hx))
  have hball_U : ball x ε ⊆ U := fun z hz ↦ (hε_sub hz).2
  have hae_ball : ∀ᵐ z ∂mu.restrict (ball x ε), |uc z| ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hball_U.trans hU_sub) hae_eq,
      ae_restrict_of_ae_restrict_of_subset hball_U hae_le] with z hzeq hzle
    rwa [hzeq]
  have hneBot : (ae (mu.restrict (ball x ε))).NeBot :=
    ae_restrict_neBot.mpr (measure_ball_pos mu x hε).ne'
  obtain ⟨z, hz_le, hz_ball⟩ := (hae_ball.and (ae_restrict_mem isOpen_ball.measurableSet)).exists
  have hz_gt : M < |uc z| := (hε_sub hz_ball).1
  linarith

/-- For a nonempty open ball `ball x R ⊆ Omega` in a bounded set `Omega ⊆ ℝ^ι`, `R ≤ diam Omega`. -/
private lemma radius_le_diam_of_ball_subset {Omega : Set (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded Omega) {x : EuclideanSpace ℝ ι} {R : ℝ}
    (hR : 0 < R) (hsub : ball x R ⊆ Omega) :
    R ≤ Metric.diam Omega := by
  classical
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single (Classical.arbitrary ι) 1
  have he : ‖e‖ = 1 := by simp [e]
  let t : ℝ := max (R - ε / 2) 0
  have ht_lt : t < R := max_lt (by linarith) hR
  have ht_nn : 0 ≤ t := le_max_right _ _
  have hx_mem : x ∈ Omega := hsub (mem_ball_self hR)
  have hy_mem : x + t • e ∈ Omega := hsub (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht_nn, he, mul_one]; exact ht_lt)
  have hdist : dist (x + t • e) x = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, he,
      mul_one]
  linarith [hdist ▸ Metric.dist_le_diam_of_mem hb hy_mem hx_mem, le_max_left (R - ε / 2) 0]

/-- Interior continuity, pointwise `L^∞` bound, and scale-invariant interior ball oscillation
estimate for the zero-extended precise representative of a weak solution to `-div(a ∇u) = g` on a
bounded open domain `Omega ⊆ ℝ^ι`, in the exact form required by global Hölder patching. -/
theorem interior_continuity_and_ball_oscillation [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} {lam Lam K_g M₀ F : ℝ} {r : ℝ≥0} {u : W1p0 mu Omega 2}
    {α₁ : ℝ≥0} {C_int C₂ : ℝ} {α : ℝ≥0}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hlam : 0 < lam) (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hα0 : 0 < α) (hα_le_α₁ : (α : ℝ) ≤ (α₁ : ℝ))
    (hα_le_gap : (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r)
    (hC_int : 0 < C_int) (hK_g : 0 ≤ K_g) (hF : 0 ≤ F)
    (hC₂_eq : C₂ = C_int * (4 : ℝ) ^ (α₁ : ℝ) *
      max ((4 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)))
        ((max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι)))) ^
          (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * K_g / lam))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hg : MemLp g r (mu.restrict Omega))
    (hg_norm : (eLpNorm g r (mu.restrict Omega)).toReal ≤ K_g * F)
    (hu_eq : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu_ae_bound : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u : W1p mu Omega 2) x| ≤ M₀)
    (hhol_int : ∀ {B : Opens (EuclideanSpace ℝ ι)} {w : W1p mu B 2}
      {K : Set (EuclideanSpace ℝ ι)} {ρ : ℝ},
      UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict B) →
      MemLp g r (mu.restrict B) →
      (∀ v : W1p0 mu B 2, energyFormH1 a 0 0 w (v : W1p mu B 2) =
        ∫ x in B, g x * W1p.value (v : W1p mu B 2) x ∂mu) →
      0 < ρ → cthickening ρ K ⊆ (B : Set (EuclideanSpace ℝ ι)) →
      HolderOnWith (C_int * ρ ^ (-(α₁ : ℝ)) *
        (ρ ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in B, W1p.value w y ^ 2 ∂mu) +
          ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm g r (mu.restrict B)).toReal / lam)).toNNReal α₁
        (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value w)) K) :
    let uc : EuclideanSpace ℝ ι → ℝ :=
      (Omega : Set (EuclideanSpace ℝ ι)).indicator
        (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value (u : W1p mu Omega 2)))
    ContinuousOn uc (Omega : Set (EuclideanSpace ℝ ι)) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |uc x| ≤ M₀) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ R : ℝ, 0 < R →
        ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ y ∈ closedBall x (R / 2),
          |uc x - uc y| ≤ C₂ * (dist x y / R) ^ (α : ℝ) *
            (sSup ((fun z ↦ |uc z|) '' ball x R) + R ^ (α : ℝ) * F)) := by
  intro uc
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα0
  have hα₁_pos : 0 < (α₁ : ℝ) := lt_of_lt_of_le hα_pos hα_le_α₁
  have hgap_pos : 0 < 2 - (Fintype.card ι : ℝ) / r := by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast zero_lt_one.trans hr
    exact sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by linarith))
  have hball_hol : ∀ {x : EuclideanSpace ℝ ι} {R : ℝ} (hR : 0 < R)
      (hBΩ : ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι))),
      let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x R, isOpen_ball⟩
      HolderOnWith (C_int * (R / 4) ^ (-(α₁ : ℝ)) *
        ((R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in B, W1p.value (W1p.restrictL (show B ≤ Omega from hBΩ)
            (u : W1p mu Omega 2)) y ^ 2 ∂mu) +
          (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm g r (mu.restrict B)).toReal / lam)).toNNReal α₁
        uc (closedBall x (R / 2)) := by
    intro x R hR hBΩ B
    have hB_le : B ≤ Omega := hBΩ
    have hK_sub : cthickening (R / 4) (closedBall x (R / 2)) ⊆ (B : Set (EuclideanSpace ℝ ι)) := by
      rw [cthickening_closedBall (by positivity) (by positivity)]
      exact closedBall_subset_ball (by linarith)
    have hhol_B := hhol_int (B := B) (w := W1p.restrictL hB_le (u : W1p mu Omega 2))
      (K := closedBall x (R / 2)) (ρ := R / 4)
      (hell.mono_set hBΩ) (ha.mono_measure (Measure.restrict_mono hBΩ le_rfl))
      (hg.mono_measure (Measure.restrict_mono hBΩ le_rfl))
      (energyFormH1_restrictL_eq_setIntegral hB_le hu_eq) (by positivity) hK_sub
    have heq : ∀ z ∈ closedBall x (R / 2),
        TauCeti.MeasureTheory.preciseRepresentative mu
          (W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2))) z = uc z := fun z hz ↦ by
      have hzB : z ∈ ball x R := closedBall_subset_ball (by linarith) hz
      dsimp only [uc]
      rw [indicator_of_mem (hBΩ hzB)]
      exact TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds hzB)
        (W1p.value_restrictL_ae hB_le (u : W1p mu Omega 2))
    intro z hz y hy
    rw [← heq z hz, ← heq y hy]
    exact hhol_B z hz y hy
  have hcont : ContinuousOn uc (Omega : Set (EuclideanSpace ℝ ι)) := by
    intro x hx
    obtain ⟨R, hR, hBΩ⟩ := Metric.isOpen_iff.mp Omega.isOpen x hx
    exact ((hball_hol hR hBΩ).continuousOn (NNReal.coe_pos.1 hα₁_pos)).continuousAt
      (closedBall_mem_nhds x (half_pos hR)) |>.continuousWithinAt
  have hae_uc : uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega 2) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
      W1p.ae_eq_preciseRepresentative (u : W1p mu Omega 2)] with x hxΩ hpr
    simp [uc, indicator_of_mem hxΩ, hpr]
  have hpt_M₀ : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |uc x| ≤ M₀ :=
    abs_le_of_continuousOn_of_ae_abs_le Omega.isOpen Subset.rfl hcont hae_uc hu_ae_bound
  refine ⟨hcont, hpt_M₀, fun x _ R hR hBΩ y hy ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x R, isOpen_ball⟩
  have hB_le : B ≤ Omega := hBΩ
  set S : ℝ := sSup ((fun z ↦ |uc z|) '' ball x R)
  have hS_bdd : BddAbove ((fun z ↦ |uc z|) '' ball x R) :=
    ⟨M₀, by rintro _ ⟨z, hz, rfl⟩; exact hpt_M₀ z (hBΩ hz)⟩
  have hS_nn : 0 ≤ S := (abs_nonneg (uc x)).trans (le_csSup hS_bdd ⟨x, mem_ball_self hR, rfl⟩)
  have hL2_le : √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu) ≤
      R ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S := by
    have hint_le : ∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu ≤
        mu.real (ball x R) * S ^ 2 := by
      have hae_B : ∀ᵐ z ∂mu.restrict B,
          W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ≤ S ^ 2 := by
        filter_upwards [W1p.value_restrictL_ae hB_le (u : W1p mu Omega 2),
          ae_restrict_of_ae_restrict_of_subset hBΩ hae_uc,
          ae_restrict_mem isOpen_ball.measurableSet] with z h1z h2z hzB
        rw [h1z, ← h2z, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_csSup hS_bdd ⟨z, hzB, rfl⟩) 2
      have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      calc ∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu
          ≤ ∫ _ in B, S ^ 2 ∂mu :=
            integral_mono_ae (Lp.memLp _).integrable_sq (integrable_const _) hae_B
        _ = mu.real (ball x R) * S ^ 2 := by
            simp [B, Measure.real, integral_const, smul_eq_mul]
    have hvol : mu.real (ball x R) = R ^ (Fintype.card ι) *
        mu.real (ball (0 : EuclideanSpace ℝ ι) 1) := by
      simpa [finrank_euclideanSpace] using mu.addHaar_real_ball_of_pos x hR
    rw [hvol] at hint_le
    calc √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu)
        ≤ √(R ^ (Fintype.card ι) * mu.real (ball (0 : EuclideanSpace ℝ ι) 1) * S ^ 2) :=
          Real.sqrt_le_sqrt hint_le
      _ = √(R ^ (Fintype.card ι)) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hS_nn]
      _ = R ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_one_div]
  have hdist := (hball_hol hR hBΩ).dist_le (mem_closedBall_self (half_pos hR).le) hy
  rw [Real.dist_eq] at hdist
  have hR4_pos : 0 < R / 4 := by positivity
  have hR_le_D : R ≤ max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι))) :=
    (radius_le_diam_of_ball_subset hb hR hBΩ).trans (le_max_right _ _)
  have hterm1 : (R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
      √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu) ≤
      (4 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S := by
    have hpow : (R / 4) ^ (-(Fintype.card ι : ℝ) / 2) * R ^ ((Fintype.card ι : ℝ) / 2) =
        (4 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
        show -(Fintype.card ι : ℝ) / 2 = -((Fintype.card ι : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_assoc,
        mul_comm ((4 : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero,
        one_mul]
    calc (R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu)
        ≤ (R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
          (R ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S) :=
          mul_le_mul_of_nonneg_left hL2_le (Real.rpow_nonneg hR4_pos.le _)
      _ = ((R / 4) ^ (-(Fintype.card ι : ℝ) / 2) * R ^ ((Fintype.card ι : ℝ) / 2)) *
            √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S := by ring
      _ = (4 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
            √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) * S := by rw [hpow]
  have hterm2 : (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) *
      (eLpNorm g r (mu.restrict B)).toReal / lam ≤
      (max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι)))) ^
        (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * K_g / lam * (R ^ (α : ℝ) * F) := by
    have hgB : (eLpNorm g r (mu.restrict B)).toReal ≤ K_g * F :=
      (ENNReal.toReal_mono hg.eLpNorm_ne_top
        (eLpNorm_mono_measure g (Measure.restrict_mono hBΩ le_rfl))).trans hg_norm
    have hR4_le : (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) ≤
        R ^ (2 - (Fintype.card ι : ℝ) / r) :=
      Real.rpow_le_rpow hR4_pos.le (by linarith) hgap_pos.le
    have hR_split : R ^ (2 - (Fintype.card ι : ℝ) / r) ≤
        (max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι)))) ^
          (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * R ^ (α : ℝ) := by
      calc R ^ (2 - (Fintype.card ι : ℝ) / r)
          = R ^ ((2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) + (α : ℝ)) := by congr 1; ring
        _ = R ^ (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * R ^ (α : ℝ) := Real.rpow_add hR _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hR.le hR_le_D (sub_nonneg.2 hα_le_gap)) (Real.rpow_nonneg hR.le _)
    calc (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm g r (mu.restrict B)).toReal / lam
        ≤ R ^ (2 - (Fintype.card ι : ℝ) / r) * (K_g * F) / lam := by gcongr
      _ ≤ ((max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι)))) ^
            (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * R ^ (α : ℝ)) * (K_g * F) / lam := by gcongr
      _ = _ := by ring
  set M_in : ℝ := max ((4 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
      √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)))
    ((max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι)))) ^
      (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * K_g / lam)
  have hsum_le : (R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
      √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu) +
      (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm g r (mu.restrict B)).toReal / lam ≤
      M_in * (S + R ^ (α : ℝ) * F) := by
    have h1 : (R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
        √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu) ≤ M_in * S :=
      hterm1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
    have h2 : (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) *
        (eLpNorm g r (mu.restrict B)).toReal / lam ≤ M_in * (R ^ (α : ℝ) * F) :=
      hterm2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.rpow_nonneg hR.le _) hF))
    linarith
  have hR4_neg : (R / 4) ^ (-(α₁ : ℝ)) = (4 : ℝ) ^ (α₁ : ℝ) * R ^ (-(α₁ : ℝ)) := by
    rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_comm]
  have hdist_le_R : dist x y / R ≤ 1 := by
    rw [div_le_one hR]
    have : dist y x ≤ R / 2 := mem_closedBall.mp hy
    rw [dist_comm] at this; linarith
  have hratio : R ^ (-(α₁ : ℝ)) * dist x y ^ (α₁ : ℝ) ≤ (dist x y / R) ^ (α : ℝ) := by
    rw [Real.rpow_neg hR.le, mul_comm, ← div_eq_mul_inv, ← Real.div_rpow dist_nonneg hR.le]
    rcases eq_or_lt_of_le (div_nonneg (dist_nonneg (x := x) (y := y)) hR.le) with h0 | hpos
    · rw [← h0, Real.zero_rpow hα₁_pos.ne', Real.zero_rpow hα_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hdist_le_R hα_le_α₁
  have hcoeff_nn : 0 ≤ C_int * (R / 4) ^ (-(α₁ : ℝ)) *
      ((R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
        √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu) +
        (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm g r (mu.restrict B)).toReal / lam) := by
    positivity
  rw [Real.coe_toNNReal _ hcoeff_nn] at hdist
  have hM_in_nn : 0 ≤ M_in := le_trans (by positivity) (le_max_left _ _)
  calc |uc x - uc y|
      ≤ C_int * (R / 4) ^ (-(α₁ : ℝ)) *
          ((R / 4) ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ z in B, W1p.value (W1p.restrictL hB_le (u : W1p mu Omega 2)) z ^ 2 ∂mu) +
            (R / 4) ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm g r (mu.restrict B)).toReal / lam) *
          dist x y ^ (α₁ : ℝ) := hdist
    _ ≤ C_int * ((4 : ℝ) ^ (α₁ : ℝ) * R ^ (-(α₁ : ℝ))) * (M_in * (S + R ^ (α : ℝ) * F)) *
          dist x y ^ (α₁ : ℝ) := by
        rw [← hR4_neg]; gcongr
    _ = (C_int * (4 : ℝ) ^ (α₁ : ℝ) * M_in) * (R ^ (-(α₁ : ℝ)) * dist x y ^ (α₁ : ℝ)) *
          (S + R ^ (α : ℝ) * F) := by ring
    _ ≤ C₂ * (dist x y / R) ^ (α : ℝ) * (S + R ^ (α : ℝ) * F) := by
        rw [hC₂_eq]
        have hC2_nn : 0 ≤ C_int * (4 : ℝ) ^ (α₁ : ℝ) * M_in := by positivity
        have hSR_nn : 0 ≤ S + R ^ (α : ℝ) * F := add_nonneg hS_nn (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC2_nn) hSR_nn

omit [Nonempty ι] in
/-- Pointwise boundary power-law decay for `uc` from inhomogeneous a.e. boundary decay. -/
private lemma boundary_decay_pointwise_of_ae {Omega : Opens (EuclideanSpace ℝ ι)}
    {u : W1p0 mu Omega 2} {uc : EuclideanSpace ℝ ι → ℝ} {R₀ β B_bd M₀ : ℝ} {α : ℝ≥0}
    (hR₀ : 0 < R₀) (hα0 : 0 < α) (hα1 : α ≤ 1) (hα_le_β : (α : ℝ) ≤ β)
    (hB_bd : 0 ≤ B_bd) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn uc (Omega : Set (EuclideanSpace ℝ ι)))
    (hae_eq : uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega 2))
    (hpt_M₀ : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |uc x| ≤ M₀)
    (hbd_ae : ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), ∀ s : ℝ, 0 < s → s ≤ R₀ / 2 →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ s),
        |W1p.value (u : W1p mu Omega 2) x| ≤ (s / R₀) ^ β * B_bd) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      dist x x₀ ≤ R₀ / 2 →
      |uc x| ≤ max (2 * M₀) B_bd * (dist x x₀ / R₀) ^ (α : ℝ) := by
  intro x hx x₀ hx₀ hdist_le
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα0
  have hα_le1 : (α : ℝ) ≤ 1 := NNReal.coe_le_one.2 hα1
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos hα_le_β
  have hdist_pos : 0 < dist x x₀ := by
    rw [dist_pos]
    rintro rfl
    exact hx₀.2 (Omega.isOpen.interior_eq.symm ▸ hx)
  have hratio_le1 : dist x x₀ / R₀ ≤ 1 := (div_le_one hR₀).mpr (by linarith)
  rcases eq_or_lt_of_le hdist_le with heq | hlt
  · have hhalf : (1 / 2 : ℝ) ≤ (dist x x₀ / R₀) ^ (α : ℝ) := by
      rw [heq, show R₀ / 2 / R₀ = 1 / 2 by field_simp]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hα_le1
    calc |uc x| ≤ M₀ := hpt_M₀ x hx
      _ = (2 * M₀) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 * M₀) * (dist x x₀ / R₀) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ ≤ max (2 * M₀) B_bd * (dist x x₀ / R₀) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · have hpt_s : ∀ s : ℝ, dist x x₀ < s → s ≤ R₀ / 2 → |uc x| ≤ (s / R₀) ^ β * B_bd := by
      intro s hxs hsR₀
      exact abs_le_of_continuousOn_of_ae_abs_le (Omega.isOpen.inter isOpen_ball)
        inter_subset_left hcont hae_eq (hbd_ae x₀ hx₀ s (hdist_pos.trans hxs) hsR₀) x
        ⟨hx, by rw [mem_ball]; exact hxs⟩
    have hlim : |uc x| ≤ (dist x x₀ / R₀) ^ β * B_bd := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hcont_f : ContinuousAt (fun s : ℝ ↦ (s / R₀) ^ β * B_bd) (dist x x₀) :=
        (((continuous_id.div_const R₀).rpow_const fun _ ↦ Or.inr hβ_pos.le).mul_const
          B_bd).continuousAt
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_f ε hε
      let s := min (R₀ / 2) (dist x x₀ + δ / 2)
      have hxs : dist x x₀ < s := lt_min hlt (by linarith)
      have hs_dist : dist s (dist x x₀) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxs)]
        linarith [min_le_right (R₀ / 2) (dist x x₀ + δ / 2)]
      have hf_close := hδ_ball hs_dist
      rw [Real.dist_eq] at hf_close
      linarith [hpt_s s hxs (min_le_left _ _), (abs_lt.mp hf_close).2]
    have hpow : (dist x x₀ / R₀) ^ β ≤ (dist x x₀ / R₀) ^ (α : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hdist_pos hR₀) hratio_le1 hα_le_β
    calc |uc x| ≤ (dist x x₀ / R₀) ^ β * B_bd := hlim
      _ ≤ (dist x x₀ / R₀) ^ (α : ℝ) * B_bd := mul_le_mul_of_nonneg_right hpow hB_bd
      _ ≤ (dist x x₀ / R₀) ^ (α : ℝ) * max (2 * M₀) B_bd :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
      _ = max (2 * M₀) B_bd * (dist x x₀ / R₀) ^ (α : ℝ) := mul_comm _ _

omit [Nonempty ι] in
/-- Upgrades an inhomogeneous a.e. boundary power-law decay estimate on balls centered at boundary
points of a domain with uniform exterior measure density `(θ₀, R₀)` to a pointwise boundary decay
bound `|uc x| ≤ C₁ * (dist x x₀ / R₀) ^ α * F` for any interior-continuous a.e. representative
`uc` of `u ∈ W_0^{1,2}(Omega, mu)`. -/
theorem boundary_decay_of_hasExteriorMeasureDensity
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → ℝ} {θ₀ R₀ lam K_st K_g F β C_bd C₁ : ℝ} {r : ℝ≥0}
    {u : W1p0 mu Omega 2} {uc : EuclideanSpace ℝ ι → ℝ} {α : ℝ≥0}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α ≤ 1) (hα_le_β : (α : ℝ) ≤ β)
    (hC_bd : 0 < C_bd) (hK_st : 0 ≤ K_st) (hK_g : 0 ≤ K_g) (hF : 0 ≤ F)
    (hC₁_eq : C₁ = max (2 * K_st)
      (C_bd * (K_st + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * K_g / lam)))
    (hg : MemLp g r (mu.restrict Omega))
    (hg_norm : (eLpNorm g r (mu.restrict Omega)).toReal ≤ K_g * F)
    (hu_ae : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u : W1p mu Omega 2) x| ≤ K_st * F)
    (hcont : ContinuousOn uc (Omega : Set (EuclideanSpace ℝ ι)))
    (hae_uc : uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega 2))
    (hpt_M₀ : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |uc x| ≤ K_st * F)
    (hbd_dec : ∀ {x₀ : EuclideanSpace ℝ ι} {s M₀ : ℝ},
      HasExteriorMeasureDensityAt mu (Omega : Set _) θ₀ R₀ x₀ →
      MemLp g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀)) →
      0 < s → s ≤ R₀ / 2 → 0 ≤ M₀ →
      (∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ R₀),
        |W1p.value (u : W1p mu Omega 2) x| ≤ M₀) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ s),
        |W1p.value (u : W1p mu Omega 2) x| ≤ C_bd * (s / R₀) ^ β *
          (M₀ + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀))).toReal / lam)) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      dist x x₀ ≤ R₀ / 2 →
      |uc x| ≤ C₁ * (dist x x₀ / R₀) ^ (α : ℝ) * F := by
  have hR₀ : 0 < R₀ := hdens.scale_pos
  set C_bd_eff : ℝ := C_bd * (K_st + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * K_g / lam)
  have hC_bd_eff_nn : 0 ≤ C_bd_eff := by positivity
  have hbd_ae : ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∀ s : ℝ, 0 < s → s ≤ R₀ / 2 →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ s),
        |W1p.value (u : W1p mu Omega 2) x| ≤ (s / R₀) ^ β * (C_bd_eff * F) := by
    intro x₀ hx₀ s hs hsR₀
    have hg_loc : MemLp g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀)) :=
      hg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hu_loc : ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ R₀),
        |W1p.value (u : W1p mu Omega 2) x| ≤ K_st * F :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hu_ae
    have hg_loc_norm : (eLpNorm g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀))).toReal ≤
        K_g * F :=
      (ENNReal.toReal_mono hg.eLpNorm_ne_top
        (eLpNorm_mono_measure g (Measure.restrict_mono inter_subset_left le_rfl))).trans hg_norm
    refine (hbd_dec (hdens.at_frontier hx₀) hg_loc hs hsR₀ (mul_nonneg hK_st hF) hu_loc).mono
      fun x hx ↦ ?_
    have h1 : R₀ ^ (2 - (Fintype.card ι : ℝ) / r) *
        (eLpNorm g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀))).toReal / lam ≤
        R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * (K_g * F) / lam := by gcongr
    have hterm : K_st * F + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) *
        (eLpNorm g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀))).toReal / lam ≤
        (K_st + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * K_g / lam) * F := by
      linarith [show R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * (K_g * F) / lam =
        R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * K_g / lam * F by ring]
    calc |W1p.value (u : W1p mu Omega 2) x|
        ≤ C_bd * (s / R₀) ^ β * (K_st * F + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm g r (mu.restrict ((Omega : Set _) ∩ ball x₀ R₀))).toReal / lam) := hx
      _ ≤ C_bd * (s / R₀) ^ β *
            ((K_st + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * K_g / lam) * F) := by gcongr
      _ = (s / R₀) ^ β * (C_bd_eff * F) := by dsimp only [C_bd_eff]; ring
  have hpt := boundary_decay_pointwise_of_ae hR₀ hα0 hα1 hα_le_β (mul_nonneg hC_bd_eff_nn hF)
    (mul_nonneg hK_st hF) hcont hae_uc hpt_M₀ hbd_ae
  intro x hx x₀ hx₀ hdist
  have hmax : max (2 * (K_st * F)) (C_bd_eff * F) = C₁ * F := by
    rw [hC₁_eq, ← mul_assoc, ← max_mul_of_nonneg _ _ hF]
  exact (hpt x hx x₀ hx₀ hdist).trans_eq (by rw [hmax]; ring)

end Helpers

end TauCeti.PDE
