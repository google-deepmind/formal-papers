module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Steinhaus $p$-th Moments and Kluyver's Bessel Integral Formula

This module defines continuous Steinhaus $p$-th moments $\mathcal{S}_p(y)$ over the product
Haar probability measure on $\mathbb{T}^\iota$, proves rotational invariance, moment monotonicity,
the exact scalar $L^2$ Parseval norm $\mathcal{S}_2(a) = \|a\|_{\ell_2}$, coordinate lower bounds,
and Kluyver's Bessel $J_0$ integral formula for the scalar $L^1$ Steinhaus average.

## Main declarations

- `BanachLocalTheory.steinhausMoment`, `BanachLocalTheory.steinhausMoment_def`,
  `BanachLocalTheory.steinhausMoment_nonneg`, `BanachLocalTheory.steinhausMoment_rpow`,
  `BanachLocalTheory.steinhausMoment_one_eq_integral`, `BanachLocalTheory.steinhausMoment_fin_eq`,
  `BanachLocalTheory.steinhausMoment_zero`, `BanachLocalTheory.steinhausMoment_of_isEmpty`,
  `BanachLocalTheory.steinhausMoment_comp_equiv`, `BanachLocalTheory.steinhausMoment_smul`,
  `BanachLocalTheory.steinhausMoment_le_mul`, `BanachLocalTheory.steinhausMoment_mono`:
  Steinhaus $p$-th moments and structural properties.
- `BanachLocalTheory.steinhausMoment_scalar_abs`, `BanachLocalTheory.steinhausMoment_two_scalar`,
  `BanachLocalTheory.steinhausMoment_one_le_norm_toLp_two`,
  `BanachLocalTheory.norm_apply_le_steinhausMoment_one`:
  rotational invariance, exact $L^2$ Parseval norm, and $L^1$--$L^2$ / coordinate bounds.
- `BanachLocalTheory.integral_besselJ_zero_mul_norm_sum_steinhaus`,
  `BanachLocalTheory.integrableOn_Ioi_one_sub_prod_besselJ_zero_div_sq`,
  `BanachLocalTheory.kluyver_steinhaus_integral`, `BanachLocalTheory.kluyver_steinhausMoment_one`:
  Kluyver's Bessel $J_0$ integral formula for
  $\mathbb{E}_{z \in \mathbb{T}^\iota} |\sum_{i \in \iota} a_i z_i|$.

## References

* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace BanachLocalTheory

open TauCeti

section SteinhausMoment

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]

private lemma continuous_coe_circle : Continuous fun z : Circle ↦ (z : ℂ) :=
  continuous_subtypeVal.comp (continuous_id (X := Circle))

private lemma continuous_steinhausSum (y : ι → E) :
    Continuous fun z : ι → Circle ↦ ∑ i : ι, (z i : ℂ) • y i :=
  continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_coe_circle.comp (continuous_apply i)).smul continuous_const

private lemma integrable_steinhaus_norm_rpow {p : ℝ} (hp : 0 ≤ p) (y : ι → E) :
    Integrable (fun z : ι → Circle ↦ ‖∑ i : ι, (z i : ℂ) • y i‖ ^ p)
      (Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle) := by
  have hcont : Continuous fun z : ι → Circle ↦ ‖∑ i : ι, (z i : ℂ) • y i‖ ^ p :=
    ((continuous_steinhausSum y).norm).rpow_const fun _ ↦ Or.inr hp
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The **Steinhaus $p$-th moment**
$\mathcal{S}_p(y) = \bigl(\int_{\mathbb{T}^\iota} \|\sum_{i \in \iota} z_i y_i\|^p\,
d\mu_{\mathbb{T}}^\iota(z)\bigr)^{1/p}$ of a finite family `y : ι → E` in a complex seminormed
space, integrated against the product Haar probability measure on `ι → Circle`. -/
def steinhausMoment (p : ℝ) (y : ι → E) : ℝ :=
  (∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • y i‖ ^ p
    ∂Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle) ^ p⁻¹

/-- Defining formula for `BanachLocalTheory.steinhausMoment`. -/
theorem steinhausMoment_def (p : ℝ) (y : ι → E) :
    steinhausMoment p y =
      (∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • y i‖ ^ p
        ∂Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle) ^ p⁻¹ := by
  rw [steinhausMoment]

/-- Steinhaus $p$-th moments are nonnegative for every real exponent `p`. -/
theorem steinhausMoment_nonneg (p : ℝ) (y : ι → E) : 0 ≤ steinhausMoment p y := by
  refine Real.rpow_nonneg (integral_nonneg fun z ↦ ?_) _
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- Raising `steinhausMoment p y` to a nonzero exponent `p` recovers the $p$-th Steinhaus
integral moment. -/
theorem steinhausMoment_rpow {p : ℝ} (hp : p ≠ 0) (y : ι → E) :
    steinhausMoment p y ^ p =
      ∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • y i‖ ^ p
        ∂Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle := by
  have hnn : 0 ≤ ∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • y i‖ ^ p
      ∂Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [steinhausMoment_def, ← Real.rpow_mul hnn, inv_mul_cancel₀ hp, Real.rpow_one]

/-- The first Steinhaus moment `steinhausMoment 1 y` equals the direct $L^1$ Haar expectation
$\int_{\mathbb{T}^\iota} \|\sum_{i \in \iota} z_i y_i\|\,d\mu_{\mathbb{T}}^\iota(z)$. -/
theorem steinhausMoment_one_eq_integral (y : ι → E) :
    steinhausMoment 1 y =
      ∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • y i‖
        ∂Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle := by
  rw [steinhausMoment_def, inv_one, Real.rpow_one]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ Real.rpow_one _)

/-- On `Fin n`, `steinhausMoment p y` coincides with integration against `TauCeti.haarProb
(Fin n → Circle)`. -/
theorem steinhausMoment_fin_eq {n : ℕ} (p : ℝ) (y : Fin n → E) :
    steinhausMoment p y =
      (∫ z : Fin n → Circle, ‖∑ i : Fin n, (z i : ℂ) • y i‖ ^ p
        ∂TauCeti.haarProb (Fin n → Circle)) ^ p⁻¹ := by
  rw [steinhausMoment_def, Circle.haarProb_pi_eq n]

/-- The zero family has Steinhaus $p$-th moment `0` for every `0 < p`. -/
@[simp]
theorem steinhausMoment_zero {p : ℝ} (hp : 0 < p) :
    steinhausMoment p (0 : ι → E) = 0 := by
  rw [steinhausMoment_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Every family indexed by an empty type has Steinhaus $p$-th moment `0` for every `0 < p`. -/
@[simp]
theorem steinhausMoment_of_isEmpty [IsEmpty ι] {p : ℝ} (hp : 0 < p) (y : ι → E) :
    steinhausMoment p y = 0 := by
  rw [steinhausMoment_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Reindexing a finite family along an equivalence preserves its Steinhaus $p$-th moment. -/
theorem steinhausMoment_comp_equiv (p : ℝ) (e : κ ≃ ι) (y : ι → E) :
    steinhausMoment p (y ∘ e) = steinhausMoment p y := by
  rw [steinhausMoment_def, steinhausMoment_def]
  congr 1
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ TauCeti.haarProb Circle) e
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 2
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- Scaling a family by a complex scalar `c` scales its Steinhaus $p$-th moment (`0 < p`) by
`‖c‖`. -/
theorem steinhausMoment_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (y : ι → E) :
    steinhausMoment p (fun i ↦ c • y i) = ‖c‖ * steinhausMoment p y := by
  have hs (z : ι → Circle) : ∑ i : ι, (z i : ℂ) • (c • y i) = c • ∑ i : ι, (z i : ℂ) • y i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [steinhausMoment_def, steinhausMoment_def]
  simp_rw [hs, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Pointwise norm domination of Steinhaus sums bounds `steinhausMoment p` (`0 < p`). -/
theorem steinhausMoment_le_mul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ} (hp : 0 < p) {y : ι → E} {z : ι → F} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ w : ι → Circle, ‖∑ i, (w i : ℂ) • y i‖ ≤ K * ‖∑ i, (w i : ℂ) • z i‖) :
    steinhausMoment p y ≤ K * steinhausMoment p z := by
  refine (Real.rpow_le_rpow_iff (steinhausMoment_nonneg p y)
    (mul_nonneg hK (steinhausMoment_nonneg p z)) hp).1 ?_
  rw [Real.mul_rpow hK (steinhausMoment_nonneg p z), steinhausMoment_rpow hp.ne',
    steinhausMoment_rpow hp.ne', ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ((integrable_steinhaus_norm_rpow hp.le z).const_mul (K ^ p))
    (Eventually.of_forall fun w ↦ ?_)
  exact (Real.rpow_le_rpow (norm_nonneg _) (h w) hp.le).trans_eq
    (Real.mul_rpow hK (norm_nonneg _))

/-- **Monotonicity of Steinhaus moments.** For `0 < p ≤ q`, `S_p(y) ≤ S_q(y)`. -/
theorem steinhausMoment_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (y : ι → E) :
    steinhausMoment p y ≤ steinhausMoment q y := by
  have hq : 0 < q := hp.trans_le hpq
  let μ : Measure (ι → Circle) := Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle
  have hprob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let f : (ι → Circle) → ℝ := fun w ↦ ‖∑ i, (w i : ℂ) • y i‖
  have hf_nn : ∀ w, 0 ≤ f w := fun _ ↦ norm_nonneg _
  have hr : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hint_q : Integrable ((fun x : ℝ ↦ x ^ (q / p)) ∘ fun w ↦ f w ^ p) μ := by
    have heq : ((fun x : ℝ ↦ x ^ (q / p)) ∘ fun w ↦ f w ^ p) = fun w ↦ f w ^ q := funext fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (hf_nn w), mul_div_cancel₀ _ hp.ne']
    rw [heq]
    exact integrable_steinhaus_norm_rpow hq.le y
  have hjen := ConvexOn.map_integral_le (convexOn_rpow hr)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hr))
    (isClosed_Ici (a := (0 : ℝ))) (Eventually.of_forall fun w ↦ Real.rpow_nonneg (hf_nn w) p)
    (integrable_steinhaus_norm_rpow hp.le y) hint_q
  have hpow_le : (∫ w, f w ^ p ∂μ) ^ (q / p) ≤ ∫ w, f w ^ q ∂μ := by
    refine hjen.trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (hf_nn w), mul_div_cancel₀ _ hp.ne']
  refine (Real.rpow_le_rpow_iff (steinhausMoment_nonneg p y)
    (steinhausMoment_nonneg q y) hq).1 ?_
  rw [steinhausMoment_rpow hq.ne', steinhausMoment_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (hf_nn _) p), inv_mul_eq_div]
  exact hpow_le

private def steinhausMulEquiv (u : ι → Circle) : (ι → Circle) ≃ᵐ (ι → Circle) where
  toEquiv := Equiv.piCongrRight fun i ↦ Equiv.mulLeft (u i)
  measurable_toFun := measurable_pi_iff.2 fun i ↦
    (continuous_const.mul (continuous_apply i)).measurable
  measurable_invFun := measurable_pi_iff.2 fun i ↦
    (continuous_const.mul (continuous_apply i)).measurable

private lemma steinhausMulEquiv_apply (u z : ι → Circle) (i : ι) :
    steinhausMulEquiv u z i = u i * z i := rfl

private lemma measurePreserving_steinhausMulEquiv (u : ι → Circle) :
    MeasurePreserving (steinhausMulEquiv u)
      (Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle)
      (Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle) :=
  MeasureTheory.measurePreserving_pi _ _ fun i ↦
    MeasureTheory.measurePreserving_mul_left (TauCeti.haarProb Circle) (u i)

/-- **Rotational invariance of scalar Steinhaus moments**: replacing `a : ι → ℂ` by
`i ↦ (‖a i‖ : ℂ)` preserves `steinhausMoment p a` for all `p : ℝ`. -/
theorem steinhausMoment_scalar_abs (p : ℝ) (a : ι → ℂ) :
    steinhausMoment p (fun i ↦ ((‖a i‖ : ℝ) : ℂ)) = steinhausMoment p a := by
  classical
  let u : ι → Circle := fun i ↦ if h : a i = 0 then 1 else
    ⟨a i / (‖a i‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr h)])⟩
  have hu (i : ι) : (u i : ℂ) * ((‖a i‖ : ℝ) : ℂ) = a i := by
    by_cases h : a i = 0
    · simp [u, h]
    · simp only [u, h, ↓reduceDIte]
      exact div_mul_cancel₀ (a i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
  rw [steinhausMoment_def, steinhausMoment_def]
  congr 1
  have hmp := measurePreserving_steinhausMulEquiv u
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [steinhausMulEquiv_apply, Circle.coe_mul, smul_eq_mul, smul_eq_mul]
  calc ((u i : ℂ) * (z i : ℂ)) * (‖a i‖ : ℂ)
      = (z i : ℂ) * ((u i : ℂ) * (‖a i‖ : ℂ)) := by ring
    _ = (z i : ℂ) * a i := by rw [hu i]

/-- **Exact $L^2$ Parseval identity for scalar Steinhaus moments**:
`steinhausMoment 2 a = ‖WithLp.toLp 2 a‖` for every `a : ι → ℂ`. -/
theorem steinhausMoment_two_scalar (a : ι → ℂ) :
    steinhausMoment 2 a = ‖WithLp.toLp 2 a‖ := by
  classical
  let μ : Measure (ι → Circle) := Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle
  have h2_norm : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ i : ι, ‖a i‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℂ) (WithLp.toLp 2 a)
  have hterm (i j : ι) :
      ∫ z : ι → Circle, ((z i : ℂ) * (z j : ℂ)⁻¹) ∂μ = if i = j then (1 : ℂ) else 0 := by
    have heq : (fun z : ι → Circle ↦ (z i : ℂ) * (z j : ℂ)⁻¹) = fun z : ι → Circle ↦
        ∏ k : ι, (z k : ℂ) ^ ((if k = i then (1 : ℤ) else 0) - if k = j then 1 else 0) := by
      ext z
      by_cases hij : i = j
      · subst hij; simp [Circle.coe_ne_zero]
      · rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (z k : ℂ) ^ ((if k = i then (1 : ℤ) else 0) - if k = j then 1 else 0))
          (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (z k : ℂ) ^ ((if k = i then (1 : ℤ) else 0) - if k = j then 1 else 0) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
            simp [hk.2, hk.1]
        simp [hij, Ne.symm hij, hrest]
    rw [heq, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : ι ↦ Circle)
      (μ := fun _ : ι ↦ TauCeti.haarProb Circle)
      (fun k (ζ : Circle) ↦ (ζ : ℂ) ^ ((if k = i then (1 : ℤ) else 0) - if k = j then 1 else 0))]
    trans ∏ k : ι,
        if (if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0) = 0 then (1 : ℂ) else 0
    · refine Finset.prod_congr rfl fun k _ ↦ Circle.integral_zpow_haarProb _
    · by_cases hij : i = j
      · subst hij; simp
      · have hi0 : (if (if i = i then (1 : ℤ) else 0) - (if i = j then 1 else 0) = 0
            then (1 : ℂ) else 0) = 0 := by
          simp [hij]
        rw [ite_eq_right fun h ↦ absurd h hij]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
  have hsq : ((∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • a i‖ ^ (2 : ℝ) ∂μ : ℝ) : ℂ) =
      ((∑ i : ι, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    have hcongr : (fun z : ι → Circle ↦ ((‖∑ i : ι, (z i : ℂ) • a i‖ ^ 2 : ℝ) : ℂ)) =
        fun z : ι → Circle ↦ ∑ i : ι, ∑ j : ι, (a i * star (a j)) * ((z i : ℂ) * (z j : ℂ)⁻¹) := by
      ext z
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Finset.sum_mul]
      simp_rw [smul_eq_mul, map_sum, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (z i : ℂ) * a i * ((z j : ℂ)⁻¹ * star (a j)) = _
      ring
    simp_rw [Real.rpow_two]
    trans ∫ z : ι → Circle, ((‖∑ i : ι, (z i : ℂ) • a i‖ ^ 2 : ℝ) : ℂ) ∂μ
    · exact (integral_ofReal (μ := μ)
        (f := fun z : ι → Circle ↦ ‖∑ i : ι, (z i : ℂ) • a i‖ ^ 2)).symm
    have hint_ij (i j : ι) : Integrable (fun z : ι → Circle ↦
        (a i * star (a j)) * ((z i : ℂ) * (z j : ℂ)⁻¹)) μ :=
      (Continuous.integrable_of_hasCompactSupport
        (by fun_prop (disch := intro w; exact Circle.coe_ne_zero _))
        (HasCompactSupport.of_compactSpace _))
    rw [hcongr, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    trans ∑ i : ι, ∑ j : ι, (a i * star (a j)) * if i = j then (1 : ℂ) else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hterm]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [steinhausMoment_def]
  have hsq' : ∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • a i‖ ^ (2 : ℝ) ∂μ = ∑ i : ι, ‖a i‖ ^ 2 :=
    Complex.ofReal_injective hsq
  rw [hsq', ← h2_norm, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- **Scalar $L^1$--$L^2$ Steinhaus upper bound**: `steinhausMoment 1 a ≤ ‖WithLp.toLp 2 a‖`. -/
theorem steinhausMoment_one_le_norm_toLp_two (a : ι → ℂ) :
    steinhausMoment 1 a ≤ ‖WithLp.toLp 2 a‖ :=
  (steinhausMoment_mono zero_lt_one one_le_two a).trans_eq (steinhausMoment_two_scalar a)

/-- Every vector in a finite family has norm at most the first Steinhaus moment of the family. -/
theorem norm_apply_le_steinhausMoment_one (y : ι → E) (i : ι) :
    ‖y i‖ ≤ steinhausMoment 1 y := by
  classical
  let u : ι → Circle := fun j ↦ if j = i then 1 else -1
  let σ := steinhausMulEquiv u
  have hσ_mp := measurePreserving_steinhausMulEquiv u
  have hsum_add (z : ι → Circle) :
      (∑ j : ι, (z j : ℂ) • y j) + (∑ j : ι, (σ z j : ℂ) • y j) =
        (2 : ℂ) • ((z i : ℂ) • y i) := by
    rw [← Finset.sum_add_distrib, ← Fintype.sum_ite_eq' i fun j ↦ (2 : ℂ) • ((z j : ℂ) • y j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      have h1 : σ z j = z j := by simp [σ, steinhausMulEquiv_apply, u]
      simp [h1, two_smul]
    · have hneg : (σ z j : ℂ) = -(z j : ℂ) := by
        simp [σ, steinhausMulEquiv_apply, u, hj]
      simp [hj, hneg, neg_smul]
  have hpt (z : ι → Circle) :
      2 * ‖y i‖ ≤ ‖∑ j : ι, (z j : ℂ) • y j‖ + ‖∑ j : ι, (σ z j : ℂ) • y j‖ := by
    have h2 : ‖(2 : ℂ) • ((z i : ℂ) • y i)‖ = 2 * ‖y i‖ := by
      rw [norm_smul, norm_smul, Circle.norm_coe, one_mul, Complex.norm_ofNat]
    rw [← h2, ← hsum_add z]
    exact norm_add_le _ _
  have hint1 : Integrable (fun z : ι → Circle ↦ ‖∑ j : ι, (z j : ℂ) • y j‖)
      (Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle) := by
    simpa only [Real.rpow_one] using integrable_steinhaus_norm_rpow zero_le_one y
  have hint2 : Integrable (fun z : ι → Circle ↦ ‖∑ j : ι, (σ z j : ℂ) • y j‖)
      (Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle) :=
    (hσ_mp.integrable_comp_of_integrable hint1).congr (Eventually.of_forall fun _ ↦ rfl)
  have hmono := integral_mono (integrable_const (2 * ‖y i‖)) (hint1.add hint2) hpt
  have hadd_int : (∫ z : ι → Circle,
        ((fun w : ι → Circle ↦ ‖∑ j : ι, (w j : ℂ) • y j‖) +
          (fun w : ι → Circle ↦ ‖∑ j : ι, (steinhausMulEquiv u w j : ℂ) • y j‖)) z
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle)) =
      (∫ z : ι → Circle, ‖∑ j : ι, (z j : ℂ) • y j‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle)) +
      ∫ z : ι → Circle, ‖∑ j : ι, (steinhausMulEquiv u z j : ℂ) • y j‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) :=
    integral_add hint1 hint2
  have hσ_int : (∫ z : ι → Circle, ‖∑ j : ι, (steinhausMulEquiv u z j : ℂ) • y j‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle)) =
      ∫ z : ι → Circle, ‖∑ j : ι, (z j : ℂ) • y j‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) :=
    hσ_mp.integral_comp' (g := fun z : ι → Circle ↦ ‖∑ j : ι, (z j : ℂ) • y j‖)
  rw [integral_const, hadd_int, hσ_int, probReal_univ, one_smul,
    ← two_mul, ← steinhausMoment_one_eq_integral] at hmono
  linarith

/-- **Haar expectation of $J_0(\|\sum_i a_i z_i\| t)$**: for any finite `a : ι → ℂ` and `t : ℝ`,
$\int_{\mathbb{T}^\iota} J_0(\|\sum_{i \in \iota} a_i z_i\| t)\,d\mu_{\mathbb{T}}^\iota(z) =
\prod_{i \in \iota} J_0(\|a_i\| t)$. -/
theorem integral_besselJ_zero_mul_norm_sum_steinhaus (a : ι → ℂ) (t : ℝ) :
    ∫ z : ι → Circle, Real.besselJ 0 (‖∑ i : ι, a i * (z i : ℂ)‖ * t)
      ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) =
      ∏ i : ι, Real.besselJ 0 (‖a i‖ * t) := by
  let μ : Measure (ι → Circle) := Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle
  let H : (ι → Circle) → Circle → ℂ := fun z ω ↦
    Complex.exp (Complex.I * (t : ℂ) * (((ω : ℂ) * ∑ i : ι, a i * (z i : ℂ)).re : ℂ))
  have hprod_eval (ω : Circle) :
      ∫ z : ι → Circle, H z ω ∂μ = ((∏ i : ι, Real.besselJ 0 (‖a i‖ * t) : ℝ) : ℂ) := by
    have hfactor : (fun z : ι → Circle ↦ H z ω) = fun z : ι → Circle ↦
        ∏ i : ι, Complex.exp (Complex.I * (t : ℂ) * (((z i : ℂ) * ((ω : ℂ) * a i)).re : ℂ)) :=
      funext fun z ↦ by
        dsimp only [H]
        rw [← Complex.exp_sum, Finset.mul_sum]
        congr 1
        have hre_sum : (∑ i : ι, (ω : ℂ) * (a i * (z i : ℂ))).re =
            ∑ i : ι, ((z i : ℂ) * ((ω : ℂ) * a i)).re := by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [show (ω : ℂ) * (a i * (z i : ℂ)) = (z i : ℂ) * ((ω : ℂ) * a i) by ring]
        rw [hre_sum, Complex.ofReal_sum, Finset.mul_sum]
    have hfub := MeasureTheory.integral_fintype_prod_eq_prod
      (E := fun _ : ι ↦ Circle) (μ := fun _ : ι ↦ TauCeti.haarProb Circle)
      (fun i (ζ : Circle) ↦
        Complex.exp (Complex.I * (t : ℂ) * (((ζ : ℂ) * ((ω : ℂ) * a i)).re : ℂ)))
    rw [hfactor, hfub]
    trans ∏ i : ι, (Real.besselJ 0 (‖a i‖ * t) : ℂ)
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Circle.integral_exp_I_mul_re_haarProb t ((ω : ℂ) * a i), norm_mul, Circle.norm_coe,
        one_mul]
    · exact (Complex.ofReal_prod _ _).symm
  have hcont_joint : Continuous (Function.uncurry H) := by
    dsimp only [Function.uncurry, H]
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp ((continuous_coe_circle.comp continuous_snd).mul
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
          (continuous_coe_circle.comp ((continuous_apply i).comp continuous_fst)))))))
  have hswap := integral_integral_swap
    (hcont_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
      Integrable (Function.uncurry H) (μ.prod (TauCeti.haarProb Circle)))
  have hlhs : (∫ z, ∫ ω, H z ω ∂TauCeti.haarProb Circle ∂μ) =
      ((∫ z : ι → Circle, Real.besselJ 0 (‖∑ i : ι, a i * (z i : ℂ)‖ * t) ∂μ : ℝ) : ℂ) := by
    simp_rw [H, Circle.integral_exp_I_mul_re_haarProb t]
    exact integral_ofReal
  have hrhs : (∫ ω, ∫ z, H z ω ∂μ ∂TauCeti.haarProb Circle) =
      ((∏ i : ι, Real.besselJ 0 (‖a i‖ * t) : ℝ) : ℂ) := by
    simp_rw [hprod_eval]
    rw [integral_const, probReal_univ, one_smul]
  rw [hlhs, hrhs] at hswap
  exact Complex.ofReal_injective hswap

private lemma integrableOn_div_sq_Ioi_of_bounds {f : ℝ → ℝ} (hf : Measurable f) {C M : ℝ}
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, |f t| ≤ C * t ^ 2) (h1 : ∀ t ∈ Ioi (1 : ℝ), |f t| ≤ M) :
    IntegrableOn (fun t : ℝ ↦ f t / t ^ 2) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ ↦ f t / t ^ 2) := hf.div (measurable_id.pow_const 2)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht.1),
      div_le_iff₀ (sq_pos_of_pos ht.1)]
    exact h0 t ht
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul M).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0), Real.rpow_neg ht0.le,
      Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h1 t ht) (sq_nonneg t)

private lemma abs_one_sub_prod_le_sum_abs_one_sub {κ : Type*} (s : Finset κ) (u : κ → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) :
    |1 - ∏ i ∈ s, u i| ≤ ∑ i ∈ s, |1 - u i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hsplit : 1 - u j * ∏ i ∈ t, u i = (1 - u j) + u j * (1 - ∏ i ∈ t, u i) := by ring
    have hprod_le : |u j| ≤ 1 := hu j (Finset.mem_insert_self j t)
    have hih := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rw [hsplit]
    calc |(1 - u j) + u j * (1 - ∏ i ∈ t, u i)|
        ≤ |1 - u j| + |u j| * |1 - ∏ i ∈ t, u i| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |1 - u j| + 1 * ∑ i ∈ t, |1 - u i| := by gcongr
      _ = |1 - u j| + ∑ i ∈ t, |1 - u i| := by rw [one_mul]

/-- Integrability of the Kluyver integrand
$t \mapsto (1 - \prod_{i \in \iota} J_0(\|a_i\| t)) / t^2$ on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_sub_prod_besselJ_zero_div_sq (a : ι → ℂ) :
    IntegrableOn (fun t : ℝ ↦ (1 - ∏ i : ι, Real.besselJ 0 (‖a i‖ * t)) / t ^ 2) (Ioi 0) := by
  refine integrableOn_div_sq_Ioi_of_bounds
    (measurable_const.sub (Finset.measurable_prod _ fun i _ ↦
      Real.continuous_besselJ_zero.measurable.comp (measurable_const.mul measurable_id)))
    (C := ∑ i : ι, ‖a i‖ ^ 2 / 2) (M := 2) (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have hbound := abs_one_sub_prod_le_sum_abs_one_sub Finset.univ
      (fun i : ι ↦ Real.besselJ 0 (‖a i‖ * t)) fun i _ ↦ Real.abs_besselJ_zero_le_one _
    refine hbound.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ 1 - Real.besselJ 0 (‖a i‖ * t) :=
      sub_nonneg.mpr ((le_abs_self _).trans (Real.abs_besselJ_zero_le_one _))
    rw [abs_of_nonneg hnn]
    exact (Real.one_sub_besselJ_zero_le_sq_div_two (‖a i‖ * t)).trans_eq (by ring)
  · have hprod_abs : |∏ i : ι, Real.besselJ 0 (‖a i‖ * t)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        fun i _ ↦ Real.abs_besselJ_zero_le_one _
    have hb := abs_le.mp hprod_abs
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- **Kluyver's Bessel integral formula** (`def:blt-steinhaus-moment(ii)`):
$\int_{\mathbb{T}^\iota} |\sum_{i \in \iota} a_i z_i|\,d\mu_{\mathbb{T}}^\iota(z) =
\int_0^\infty (1 - \prod_{i \in \iota} J_0(\|a_i\| t))\,\frac{dt}{t^2}$. -/
theorem kluyver_steinhaus_integral (a : ι → ℂ) :
    ∫ z : ι → Circle, ‖∑ i : ι, a i * (z i : ℂ)‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) =
      ∫ t in Ioi (0 : ℝ), (1 - ∏ i : ι, Real.besselJ 0 (‖a i‖ * t)) / t ^ 2 := by
  let μ : Measure (ι → Circle) := Measure.pi fun _ : ι ↦ TauCeti.haarProb Circle
  let G : (ι → Circle) → ℝ → ℝ := fun z t ↦
    (1 - Real.besselJ 0 (‖∑ i : ι, a i * (z i : ℂ)‖ * t)) / t ^ 2
  have hsum_cont : Continuous fun z : ι → Circle ↦ ‖∑ i : ι, a i * (z i : ℂ)‖ := by
    refine (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_coe_circle.comp (continuous_apply i))).norm
  have hG_meas : Measurable (Function.uncurry G) :=
    (measurable_const.sub (Real.continuous_besselJ_zero.measurable.comp
      ((hsum_cont.measurable.comp measurable_fst).mul measurable_snd))).div
      (measurable_snd.pow_const 2)
  have hG_norm (z : ι → Circle) :
      ∫ t in Ioi (0 : ℝ), ‖Function.uncurry G (z, t)‖ = ‖∑ i : ι, a i * (z i : ℂ)‖ := by
    have hnn : (fun t ↦ ‖Function.uncurry G (z, t)‖) =ᵐ[volume.restrict (Ioi 0)] G z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact Real.norm_of_nonneg (div_nonneg
        (sub_nonneg.mpr ((le_abs_self _).trans (Real.abs_besselJ_zero_le_one _))) (sq_nonneg t))
    rw [integral_congr_ae hnn]
    exact Real.integral_one_sub_besselJ_zero_mul_norm_div_sq_Ioi _
  have hG_prod : Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦
      Real.integrableOn_one_sub_besselJ_zero_mul_div_sq_Ioi ‖∑ i : ι, a i * (z i : ℂ)‖, ?_⟩
    exact (hsum_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (Eventually.of_forall fun z ↦ (hG_norm z).symm)
  have hswap := integral_integral_swap hG_prod
  have hlhs : (∫ z, (∫ t in Ioi (0 : ℝ), G z t) ∂μ) =
      ∫ z : ι → Circle, ‖∑ i : ι, a i * (z i : ℂ)‖ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z ↦
      Real.integral_one_sub_besselJ_zero_mul_norm_div_sq_Ioi _)
  have hrhs : (∫ t in Ioi (0 : ℝ), (∫ z, G z t ∂μ)) =
      ∫ t in Ioi (0 : ℝ), (1 - ∏ i : ι, Real.besselJ 0 (‖a i‖ * t)) / t ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [G]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    have hb_int : Integrable
        (fun z : ι → Circle ↦ Real.besselJ 0 (‖∑ i : ι, a i * (z i : ℂ)‖ * t)) μ :=
      (Real.continuous_besselJ_zero.comp
        (hsum_cont.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) hb_int, integral_const, probReal_univ, one_smul,
      integral_besselJ_zero_mul_norm_sum_steinhaus a t]
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Kluyver's Bessel integral formula for `steinhausMoment 1`**:
`steinhausMoment 1 a = ∫ t in Ioi 0, (1 - ∏ i, Real.besselJ 0 (‖a i‖ * t)) / t ^ 2`. -/
theorem kluyver_steinhausMoment_one (a : ι → ℂ) :
    steinhausMoment 1 a =
      ∫ t in Ioi (0 : ℝ), (1 - ∏ i : ι, Real.besselJ 0 (‖a i‖ * t)) / t ^ 2 := by
  rw [steinhausMoment_one_eq_integral, ← kluyver_steinhaus_integral]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hsum : (∑ i : ι, (z i : ℂ) • a i) = ∑ i : ι, a i * (z i : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hsum]

end SteinhausMoment

end BanachLocalTheory

end
