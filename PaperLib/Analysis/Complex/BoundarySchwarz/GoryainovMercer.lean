module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Complex.BoundarySchwarz.Boundary
import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import PaperLib.Dynamics.Complex.BlaschkeProduct
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Goryainov's Inequality, Mercer's Bound, and the Dubinin–Mercer Boundary Schwarz Lemma

For a holomorphic self-map $f$ of `Metric.ball (0 : ℂ) 1` fixing the origin
(`Complex.IsSchwarzMap`), this module establishes:

1. **Goryainov's boundary Schwarz extremal family** (`PaperLib.Complex.goryainovExtremal`) and
   exact equality attainment in Goryainov's inequality.
2. **Goryainov's inequality** (`PaperLib.Complex.norm_deriv_zero_sub_inv_le_one_sub_inv`): at any
   boundary fixed point $b = 1$ with angular derivative $c$ (`HasAngularDerivAt f 1 1 c`),
   $$\|f'(0) - c^{-1}\| \le 1 - \|c\|^{-1}.$$
3. **Mercer's second-derivative bound**
   (`PaperLib.Complex.norm_iteratedDeriv_two_div_two_le_one_sub_sq_norm_deriv_zero`) and the
   **Dubinin–Mercer second-order boundary Schwarz inequality**
   (`PaperLib.Complex.dubinin_mercer_boundary_schwarz_le`): for any non-rotation Schwarz map $f$
   with $\|b\| = \|f(b)\| = 1$ and disk derivative $f'$ at $b$,
   $$\|f'\| \ge 1 + \frac{2 (1 - \|f'(0)\|)^2}{1 - \|f'(0)\|^2 + \|f''(0)/2\|}.$$

## Main declarations

- `PaperLib.Complex.goryainovExtremal`, `PaperLib.Complex.goryainovExtremal_def`,
  `PaperLib.Complex.goryainovExtremal_apply`, `PaperLib.Complex.isSchwarzMap_goryainovExtremal`,
  `PaperLib.Complex.hasDerivAt_goryainovExtremal_zero`, `PaperLib.Complex.goryainovExtremal_one`,
  `PaperLib.Complex.hasDerivAt_goryainovExtremal_one`,
  `PaperLib.Complex.hasAngularDerivAt_goryainovExtremal_one`,
  `PaperLib.Complex.norm_deriv_zero_sub_inv_eq_of_goryainovExtremal`.
- `PaperLib.Complex.one_le_norm_of_isSchwarzMap_of_hasAngularDerivAt`,
  `PaperLib.Complex.hasAngularDerivAt_dslope_zero_of_hasAngularDerivAt`,
  `PaperLib.Complex.norm_deriv_zero_sub_inv_le_one_sub_inv`,
  `PaperLib.Complex.hasAngularDerivAt_of_hasDerivWithinAt_ball`,
  `PaperLib.Complex.norm_deriv_zero_sub_inv_le_of_hasDerivWithinAt_ball`.
- `PaperLib.Complex.norm_iteratedDeriv_two_div_two_le_one_sub_sq_norm_deriv_zero`,
  `PaperLib.Complex.dubinin_mercer_boundary_schwarz_le`,
  `PaperLib.Complex.dubinin_mercer_boundary_schwarz_le_of_differentiableAt`.

## References

- P. R. Mercer, *Sharpened Versions of the Schwarz Lemma*, J. Math. Anal. Appl. **205** (1997),
  no. 2, 508–511, DOI `10.1006/jmaa.1997.5217`.
- P. R. Mercer, *Boundary Schwarz inequalities arising from Rogosinski's lemma*, J. Classical Anal.
  (2018), DOI `10.7153/jca-2018-12-08`.
- C. C. Cowen and Ch. Pommerenke, *Inequalities for the Angular Derivative of an Analytic
  Function in the Unit Disk*, J. London Math. Soc. (1982), DOI `10.1112/jlms/s2-26.2.271`.
- Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  DOI `10.1007/978-3-662-02770-7`.
- J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978,
  DOI `10.1007/978-1-4612-6313-5`.
* V. N. Dubinin, *Some remarks on rotation theorems for complex polynomials*, arXiv:2102.01376
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Goryainov's boundary Schwarz extremal family -/

/-- Goryainov's extremal Schwarz map
$g_a(z) = z \frac{1 - \overline{a}}{1 - a} \frac{z - a}{1 - \overline{a} z}$ for $\|a\| < 1$,
mapping $1 \mapsto 1$ with $g_a'(0) = -a \frac{1 - \overline{a}}{1 - a}$ and attaining equality in
Goryainov's boundary Schwarz inequality. -/
noncomputable def goryainovExtremal (a z : ℂ) : ℂ :=
  z * (((1 - conj a) / (1 - a)) * ((z - a) / (1 - conj a * z)))

/-- Definitional unfolding of `goryainovExtremal`. -/
theorem goryainovExtremal_def (a z : ℂ) :
    goryainovExtremal a z = z * (((1 - conj a) / (1 - a)) * ((z - a) / (1 - conj a * z))) := by
  rfl

/-- Evaluation formula for `goryainovExtremal`. -/
theorem goryainovExtremal_apply (a z : ℂ) :
    goryainovExtremal a z = z * (((1 - conj a) / (1 - a)) * ((z - a) / (1 - conj a * z))) := by
  rfl

private lemma one_sub_ne_zero_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) : (1 : ℂ) - a ≠ 0 := by
  intro h0
  have ha1 : a = 1 := (sub_eq_zero.mp h0).symm
  rw [ha1, norm_one] at ha
  exact lt_irrefl 1 ha

private lemma one_sub_conj_ne_zero_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    (1 : ℂ) - conj a ≠ 0 := by
  refine one_sub_ne_zero_of_norm_lt_one ?_
  rwa [norm_conj]

private lemma norm_one_sub_conj_div_one_sub {a : ℂ} (ha : ‖a‖ < 1) :
    ‖(1 - conj a) / (1 - a)‖ = 1 := by
  have hne : (1 : ℂ) - a ≠ 0 := one_sub_ne_zero_of_norm_lt_one ha
  have hconj : 1 - conj a = conj (1 - a) := by simp
  rw [norm_div, hconj, norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

private lemma one_sub_conj_mul_self_eq_ofReal (a : ℂ) :
    (1 : ℂ) - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  have hm : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hm, ← Complex.ofReal_one, ← Complex.ofReal_sub]

private lemma one_sub_mul_one_sub_conj_eq_ofReal (a : ℂ) :
    (1 - a) * (1 - conj a) = ((‖1 - a‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : 1 - conj a = conj (1 - a) := by simp
  rw [hconj, Complex.mul_conj', Complex.ofReal_pow]

/-- For $\|a\| < 1$, `goryainovExtremal a` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_goryainovExtremal {a : ℂ} (ha : ‖a‖ < 1) :
    IsSchwarzMap (goryainovExtremal a) := by
  refine isSchwarzMap_iff.mpr ⟨?_, ?_, by simp [goryainovExtremal_apply]⟩
  · have hmoeb : DifferentiableOn ℂ (blaschkeFactor a) (ball (0 : ℂ) 1) :=
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
    have hfun : goryainovExtremal a =
        fun z ↦ z * (((1 - conj a) / (1 - a)) * blaschkeFactor a z) := by
      ext z
      rw [goryainovExtremal_apply, blaschkeFactor_def]
    rw [hfun]
    exact differentiableOn_id.mul (hmoeb.const_mul ((1 - conj a) / (1 - a)))
  · intro z hz
    rw [mem_ball_zero_iff]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hbf_lt : ‖blaschkeFactor a z‖ < 1 := norm_blaschkeFactor_lt_one ha hz
    rw [goryainovExtremal_apply, ← blaschkeFactor_def, norm_mul, norm_mul,
      norm_one_sub_conj_div_one_sub ha, one_mul]
    nlinarith [norm_nonneg z, norm_nonneg (blaschkeFactor a z)]

/-- At $z = 0$, `goryainovExtremal a` has complex derivative $-a \frac{1 - \overline{a}}{1 - a}$. -/
theorem hasDerivAt_goryainovExtremal_zero (a : ℂ) :
    HasDerivAt (goryainovExtremal a) (-a * ((1 - conj a) / (1 - a))) 0 := by
  have hmoeb : HasDerivAt (fun z ↦ (z - a) / (1 - conj a * z)) (1 - conj a * a) 0 := by
    simpa using TauCeti.hasDerivAt_unitDiscMoebiusFormula a 0 (by simp)
  have hfac : HasDerivAt (fun z ↦ ((1 - conj a) / (1 - a)) * ((z - a) / (1 - conj a * z)))
      (((1 - conj a) / (1 - a)) * (1 - conj a * a)) 0 :=
    hmoeb.const_mul _
  have hprod := (hasDerivAt_id' (0 : ℂ)).fun_mul hfac
  have hprod' := hprod.congr_of_eventuallyEq (Eventually.of_forall (goryainovExtremal_apply a))
  refine hprod'.congr_deriv ?_
  have hden : (1 : ℂ) - conj a * 0 = 1 := by simp
  rw [hden, one_mul, zero_mul, add_zero, div_one, zero_sub]
  ring

/-- Evaluation of `goryainovExtremal a` at $z = 1$ for $\|a\| < 1$. -/
@[simp]
theorem goryainovExtremal_one {a : ℂ} (ha : ‖a‖ < 1) : goryainovExtremal a 1 = 1 := by
  have h1a : (1 : ℂ) - a ≠ 0 := one_sub_ne_zero_of_norm_lt_one ha
  have h1ca : (1 : ℂ) - conj a ≠ 0 := one_sub_conj_ne_zero_of_norm_lt_one ha
  rw [goryainovExtremal_apply, one_mul, mul_one]
  field_simp [h1a, h1ca]

/-- At the boundary point $z = 1$, `goryainovExtremal a` has complex derivative
$1 + \frac{1 - \|a\|^2}{\|1 - a\|^2}$ whenever $\|a\| < 1$. -/
theorem hasDerivAt_goryainovExtremal_one {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (goryainovExtremal a) ((1 + (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 : ℝ) : ℂ) 1 := by
  have h1a : (1 : ℂ) - a ≠ 0 := one_sub_ne_zero_of_norm_lt_one ha
  have h1ca : (1 : ℂ) - conj a ≠ 0 := one_sub_conj_ne_zero_of_norm_lt_one ha
  have hden1 : (1 : ℂ) - conj a * 1 ≠ 0 := by simpa using h1ca
  have hmoeb : HasDerivAt (fun z ↦ (z - a) / (1 - conj a * z))
      ((1 - conj a * a) / (1 - conj a * 1) ^ 2) 1 :=
    TauCeti.hasDerivAt_unitDiscMoebiusFormula a 1 hden1
  have hfac : HasDerivAt (fun z ↦ ((1 - conj a) / (1 - a)) * ((z - a) / (1 - conj a * z)))
      (((1 - conj a) / (1 - a)) * ((1 - conj a * a) / (1 - conj a * 1) ^ 2)) 1 :=
    hmoeb.const_mul _
  have hprod := (hasDerivAt_id' (1 : ℂ)).fun_mul hfac
  have hprod' := hprod.congr_of_eventuallyEq (Eventually.of_forall (goryainovExtremal_apply a))
  refine hprod'.congr_deriv ?_
  have hca_a : (1 : ℂ) - ((‖a‖ : ℂ) ^ 2) = 1 - conj a * a := by
    rw [one_sub_conj_mul_self_eq_ofReal]
    push_cast
    rfl
  have hnorm_sq : ((‖1 - a‖ : ℂ) ^ 2) = (1 - a) * (1 - conj a) := by
    rw [one_sub_mul_one_sub_conj_eq_ofReal]
    push_cast
    rfl
  push_cast
  rw [hca_a, hnorm_sq]
  field_simp [h1a, h1ca]

/-- Transfer of `HasDerivWithinAt` on `Metric.ball (0 : ℂ) 1` at a unimodular boundary point $b$
with $\|f(b)\| = 1$ to `HasAngularDerivAt f b (f b) f'`. -/
theorem hasAngularDerivAt_of_hasDerivWithinAt_ball {f : ℂ → ℂ} {b f' : ℂ}
    (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    HasAngularDerivAt f b (f b) f' := by
  refine hasAngularDerivAt_iff.mpr ⟨hb, hfb, hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
  have hb_not_mem : b ∉ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hb]
    exact lt_irrefl 1
  have hslope : Tendsto (slope f b) (𝓝[ball (0 : ℂ) 1] b) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' hb_not_mem).mp hdf
  have hstolz : Tendsto (slope f b) (𝓝[stolzRegion b M] b) (𝓝 f') :=
    hslope.mono_left (nhdsWithin_mono b (stolzRegion_subset_ball b M))
  refine hstolz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hbz : b - z ≠ 0 := by
    intro h0
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp (stolzRegion_subset_ball b M hz)
    rw [← sub_eq_zero.mp h0, hb] at hlt
    exact lt_irrefl 1 hlt
  have hzb : z - b ≠ 0 := fun h0 ↦ hbz (by linear_combination -h0)
  rw [slope_def_field, div_eq_div_iff hzb hbz]
  ring

/-- At $z = 1$, `goryainovExtremal a` has angular derivative $1 + \frac{1 - \|a\|^2}{\|1 - a\|^2}$
whenever $\|a\| < 1$. -/
theorem hasAngularDerivAt_goryainovExtremal_one {a : ℂ} (ha : ‖a‖ < 1) :
    HasAngularDerivAt (goryainovExtremal a) 1 1
      ((1 + (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 : ℝ) : ℂ) := by
  have hval : goryainovExtremal a 1 = 1 := goryainovExtremal_one ha
  have h := hasAngularDerivAt_of_hasDerivWithinAt_ball norm_one (by rw [hval, norm_one])
    (hasDerivAt_goryainovExtremal_one ha).hasDerivWithinAt
  rwa [hval] at h

/-- Exact equality attainment in Goryainov's inequality for `goryainovExtremal a` ($\|a\| < 1$). -/
theorem norm_deriv_zero_sub_inv_eq_of_goryainovExtremal {a : ℂ} (ha : ‖a‖ < 1) :
    ‖deriv (goryainovExtremal a) 0 - ((1 + (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 : ℝ) : ℂ)⁻¹‖ =
      1 - ‖((1 + (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 : ℝ) : ℂ)‖⁻¹ := by
  have h1a : (1 : ℂ) - a ≠ 0 := one_sub_ne_zero_of_norm_lt_one ha
  have h1ca : (1 : ℂ) - conj a ≠ 0 := one_sub_conj_ne_zero_of_norm_lt_one ha
  have hc_pos : 0 < 1 + (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 := by
    have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hd2 : 0 < ‖1 - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1a)
    positivity
  set c_real : ℝ := 1 + (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 with hc_real_def
  set c : ℂ := (c_real : ℂ) with hc_def
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hnorm_c : ‖c‖ = c_real := by
    rw [hc_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hd0 : deriv (goryainovExtremal a) 0 = -a * ((1 - conj a) / (1 - a)) :=
    (hasDerivAt_goryainovExtremal_zero a).deriv
  have hca_a : (1 : ℂ) - ((‖a‖ : ℂ) ^ 2) = 1 - conj a * a := by
    rw [one_sub_conj_mul_self_eq_ofReal]
    push_cast
    rfl
  have hnorm_sq : ((‖1 - a‖ : ℂ) ^ 2) = (1 - a) * (1 - conj a) := by
    rw [one_sub_mul_one_sub_conj_eq_ofReal]
    push_cast
    rfl
  have hid : c * deriv (goryainovExtremal a) 0 - 1 = -((1 - conj a * a) / (1 - a) ^ 2) := by
    rw [hd0, hc_def, hc_real_def]
    push_cast
    rw [hca_a, hnorm_sq]
    field_simp [h1a, h1ca]
    ring
  have hmul_norm : ‖c * deriv (goryainovExtremal a) 0 - 1‖ = c_real - 1 := by
    rw [hid, norm_neg, norm_div, one_sub_conj_mul_self_eq_ofReal, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by nlinarith [norm_nonneg a] : 0 < 1 - ‖a‖ ^ 2), hc_real_def]
    ring
  have hsub :
      deriv (goryainovExtremal a) 0 - c⁻¹ = c⁻¹ * (c * deriv (goryainovExtremal a) 0 - 1) := by
    field_simp [hc_ne]
  rw [hsub, norm_mul, norm_inv, hnorm_c, hmul_norm]
  field_simp [hc_pos.ne']

/-! ### Goryainov's inequality -/

/-- For a Schwarz map `f` with angular derivative `c` at `1` (`f(1) = 1`), `1 ≤ ‖c‖`. -/
theorem one_le_norm_of_isSchwarzMap_of_hasAngularDerivAt {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {c : ℂ} (h : HasAngularDerivAt f 1 1 c) : 1 ≤ ‖c‖ := by
  have hj := julia_lemma_of_hasAngularDerivAt hf.differentiableOn hf.mapsTo h 0
    (mem_ball_self one_pos)
  simpa [hf.map_zero] using hj

/-- If a Schwarz map `f` has angular derivative `c` at `1` with value `1`, then its
origin difference quotient `dslope f 0` has angular derivative `c - 1` at `1` with value `1`. -/
theorem hasAngularDerivAt_dslope_zero_of_hasAngularDerivAt {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {c : ℂ} (h : HasAngularDerivAt f 1 1 c) :
    HasAngularDerivAt (dslope f 0) 1 1 (c - 1) := by
  refine hasAngularDerivAt_iff.mpr ⟨norm_one, norm_one, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  have hlim_z : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[stolzRegion 1 M] 1) (𝓝 (1 : ℂ)⁻¹) :=
    ((tendsto_id (x := 𝓝 (1 : ℂ))).mono_left nhdsWithin_le_nhds).inv₀ one_ne_zero
  have hlim_q : Tendsto (fun z : ℂ ↦ (1 - f z) / (1 - z) - 1) (𝓝[stolzRegion 1 M] 1) (𝓝 (c - 1)) :=
    (hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp h).2.2 M hM).sub_const 1
  have hprod : Tendsto (fun z : ℂ ↦ z⁻¹ * ((1 - f z) / (1 - z) - 1))
      (𝓝[stolzRegion 1 M] 1) (𝓝 ((1 : ℂ)⁻¹ * (c - 1))) := hlim_z.mul hlim_q
  rw [inv_one, one_mul] at hprod
  refine hprod.congr' ?_
  have hball : ball (1 : ℂ) (1 / 2) ∈ 𝓝[stolzRegion 1 M] (1 : ℂ) :=
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hball] with z hz hzball
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, mem_ball, dist_zero_left, norm_one] at hzball
    norm_num at hzball
  have h1z : (1 : ℂ) - z ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp (stolzRegion_subset_ball 1 M hz)
    rw [hz1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hdsl : dslope f 0 z = f z / z := by
    rw [dslope_of_ne f hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
  rw [hdsl]
  field_simp [hz0, h1z]
  ring

/-- **Goryainov's inequality**: if `f` is a Schwarz map with angular derivative `c` at `1`
(`HasAngularDerivAt f 1 1 c`), then
$$\|f'(0) - c^{-1}\| \le 1 - \|c\|^{-1}.$$ -/
theorem norm_deriv_zero_sub_inv_le_one_sub_inv {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {c : ℂ} (h : HasAngularDerivAt f 1 1 c) :
    ‖deriv f 0 - c⁻¹‖ ≤ 1 - ‖c‖⁻¹ := by
  obtain ⟨hc_pos, hc_real⟩ := h.eq_real_of_fixedPt hf.differentiableOn hf.mapsTo
  have h1c : 1 ≤ ‖c‖ := one_le_norm_of_isSchwarzMap_of_hasAngularDerivAt hf h
  by_cases hrot : IsDiscRotation f
  · rcases isDiscRotation_iff_exists_norm_eq_one.mp hrot with ⟨u, -, heq⟩
    have hrad1 : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * 1)) (𝓝[<] 1) (𝓝 1) :=
      h.hasNontangentialLimit.tendsto_radial norm_one
    have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    have hrad2 : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * 1)) (𝓝[<] 1) (𝓝 u) := by
      have hcont : Continuous fun r : ℝ ↦ u * (r : ℂ) :=
        continuous_const.mul Complex.continuous_ofReal
      have hlim : Tendsto (fun r : ℝ ↦ u * (r : ℂ)) (𝓝[<] 1) (𝓝 u) := by
        simpa using (hcont.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
      refine hlim.congr' ?_
      filter_upwards [hioo] with r hr
      have hmem : (r : ℂ) * 1 ∈ ball (0 : ℂ) 1 := by
        rw [mul_one, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
        exact hr.2
      simpa using (heq hmem).symm
    have hu1 : u = 1 := tendsto_nhds_unique hrad2 hrad1
    have heq_id : EqOn f id (ball (0 : ℂ) 1) := by
      intro z hz
      rw [heq hz, hu1]
      dsimp only
      rw [one_mul]
      rfl
    have hd0 : deriv f 0 = 1 := by
      have hev : f =ᶠ[𝓝 (0 : ℂ)] id :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, ball_mem_nhds 0 one_pos, heq_id⟩
      rw [hev.deriv_eq, deriv_id 0]
    have hang1 : HasAngularDerivAt f 1 1 1 := by
      refine hasAngularDerivAt_iff.mpr
        ⟨norm_one, norm_one, hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h1z : (1 : ℂ) - z ≠ 0 := by
        intro h0
        have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
        have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp (stolzRegion_subset_ball 1 M hz)
        rw [hz1, norm_one] at hlt
        exact lt_irrefl 1 hlt
      rw [heq_id (stolzRegion_subset_ball 1 M hz), id, div_self h1z]
    have hc1 : c = 1 := h.unique_deriv hang1
    rw [hd0, hc1, inv_one, norm_one, inv_one, sub_self, norm_zero, sub_self]
  · set g : ℂ → ℂ := dslope f 0 with hg_def
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr hf.differentiableOn
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      mapsTo_dslope_zero_ball_of_not_isDiscRotation hf hrot
    have hg0 : g 0 = deriv f 0 := dslope_same f 0
    have hg_ang : HasAngularDerivAt g 1 1 (c - 1) :=
      hasAngularDerivAt_dslope_zero_of_hasAngularDerivAt hf h
    have hj := julia_lemma_of_hasAngularDerivAt hg_diff hg_maps hg_ang 0 (mem_ball_self one_pos)
    simp only [hg0, sub_zero, norm_one, one_pow, norm_zero, zero_pow two_ne_zero, div_one,
      mul_one] at hj
    have hc1_norm : ‖c - 1‖ = ‖c‖ - 1 := by
      nth_rw 1 [hc_real]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h1c)]
    rw [hc1_norm] at hj
    have ha_lt : ‖deriv f 0‖ < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hf).mpr hrot
    have hden_pos : 0 < 1 - ‖deriv f 0‖ ^ 2 := by nlinarith [norm_nonneg (deriv f 0)]
    have hle1 : ‖1 - deriv f 0‖ ^ 2 ≤ (‖c‖ - 1) * (1 - ‖deriv f 0‖ ^ 2) :=
      (div_le_iff₀ hden_pos).mp hj
    have hexp1 : ‖1 - deriv f 0‖ ^ 2 = 1 - 2 * (deriv f 0).re + ‖deriv f 0‖ ^ 2 := by
      repeat rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    have hexp2 :
        ‖(‖c‖ : ℂ) * deriv f 0 - 1‖ ^ 2 =
          ‖c‖ ^ 2 * ‖deriv f 0‖ ^ 2 - 2 * ‖c‖ * (deriv f 0).re + 1 := by
      conv_lhs => rw [← Complex.normSq_eq_norm_sq]
      rw [← Complex.normSq_eq_norm_sq (deriv f 0)]
      simp [Complex.normSq_apply]
      ring
    have hdiff_id :
        ‖(‖c‖ : ℂ) * deriv f 0 - 1‖ ^ 2 - (‖c‖ - 1) ^ 2 =
          ‖c‖ * (‖1 - deriv f 0‖ ^ 2 - (‖c‖ - 1) * (1 - ‖deriv f 0‖ ^ 2)) := by
      rw [hexp1, hexp2]
      ring
    have hsq_le : ‖(‖c‖ : ℂ) * deriv f 0 - 1‖ ^ 2 ≤ (‖c‖ - 1) ^ 2 := by
      have hnonpos : ‖(‖c‖ : ℂ) * deriv f 0 - 1‖ ^ 2 - (‖c‖ - 1) ^ 2 ≤ 0 := by
        rw [hdiff_id]
        exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr hle1)
      linarith
    have hlin_le : ‖(‖c‖ : ℂ) * deriv f 0 - 1‖ ≤ ‖c‖ - 1 := by
      nlinarith [norm_nonneg ((‖c‖ : ℂ) * deriv f 0 - 1), sub_nonneg.mpr h1c]
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
    have hrew : deriv f 0 - c⁻¹ = c⁻¹ * ((‖c‖ : ℂ) * deriv f 0 - 1) := by
      rw [← hc_real]
      field_simp [hc_ne]
    rw [hrew, norm_mul, norm_inv]
    calc
      ‖c‖⁻¹ * ‖(‖c‖ : ℂ) * deriv f 0 - 1‖ ≤ ‖c‖⁻¹ * (‖c‖ - 1) :=
        mul_le_mul_of_nonneg_left hlin_le (inv_nonneg.mpr hc_pos.le)
      _ = 1 - ‖c‖⁻¹ := by
        field_simp [hc_pos.ne']

/-- Boundary-derivative form of Goryainov's inequality at `b = 1` with `f 1 = 1`. -/
theorem norm_deriv_zero_sub_inv_le_of_hasDerivWithinAt_ball {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {f' : ℂ} (hf1 : f 1 = 1) (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) 1) :
    ‖deriv f 0 - f'⁻¹‖ ≤ 1 - ‖f'‖⁻¹ := by
  have hang : HasAngularDerivAt f 1 1 f' := by
    have h := hasAngularDerivAt_of_hasDerivWithinAt_ball norm_one (by rw [hf1, norm_one]) hdf
    rwa [hf1] at h
  exact norm_deriv_zero_sub_inv_le_one_sub_inv hf hang

/-! ### Mercer's second-derivative bound and Dubinin–Mercer boundary Schwarz inequality -/

private lemma deriv_dslope_zero_eq_iteratedDeriv_two_div_two {f : ℂ → ℂ} (hf : IsSchwarzMap f) :
    deriv (dslope f 0) 0 = iteratedDeriv 2 f 0 / 2 := by
  set g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr hf.differentiableOn
  have hf_eq : f = fun z ↦ z * g z := funext fun z ↦ by
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, hf.map_zero, sub_zero] at h
    exact h.symm
  have hderiv_eq : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z + z * deriv g z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hfz : HasDerivAt f (1 * g z + z * deriv g z) z := by
      rw [hf_eq]
      exact (hasDerivAt_id' z).fun_mul hgz
    simpa [one_mul] using hfz.deriv
  have hg_d0 : HasDerivAt g (deriv g 0) 0 :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hg'_d0 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    ((hg_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have h2_eq : iteratedDeriv 2 f 0 = 2 * deriv g 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
    have hd := hg_d0.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hg'_d0)
    rw [hd.deriv]
    ring
  rw [h2_eq]
  ring

/-- **Mercer's second-derivative bound**: every Schwarz map $f$ satisfies
$$\|f''(0)/2\| \le 1 - \|f'(0)\|^2.$$ -/
theorem norm_iteratedDeriv_two_div_two_le_one_sub_sq_norm_deriv_zero {f : ℂ → ℂ}
    (hf : IsSchwarzMap f) :
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 1 - ‖deriv f 0‖ ^ 2 := by
  by_cases hrot : IsDiscRotation f
  · rcases isDiscRotation_iff_exists_norm_eq_one.mp hrot with ⟨u, -, heq⟩
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ u * z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, ball_mem_nhds 0 one_pos, heq⟩
    have h2 : iteratedDeriv 2 f 0 = 0 := by
      rw [hev.iteratedDeriv_eq 2]
      have h1 : deriv (fun z : ℂ ↦ u * z) = fun _ ↦ u := by
        ext z
        simp
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]
    have hd0 : ‖deriv f 0‖ = 1 := hrot.norm_deriv_zero
    rw [h2, zero_div, norm_zero, hd0, one_pow, sub_self]
  · set g : ℂ → ℂ := dslope f 0 with hg_def
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr hf.differentiableOn
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      mapsTo_dslope_zero_ball_of_not_isDiscRotation hf hrot
    have hg0 : g 0 = deriv f 0 := dslope_same f 0
    rw [← deriv_dslope_zero_eq_iteratedDeriv_two_div_two hf, ← hg_def, ← hg0]
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg_diff hg_maps (mem_ball_self one_pos)
    have hg0_lt : ‖g 0‖ < 1 := mem_ball_zero_iff.mp (hg_maps (mem_ball_self one_pos))
    have hpos : 0 < 1 - ‖g 0‖ ^ 2 := by nlinarith [norm_nonneg (g 0)]
    simpa [div_le_one hpos] using hsp

/-- **Dubinin–Mercer second-order boundary Schwarz inequality**: if `f` is a non-rotation Schwarz
map ($\|f'(0)\| \ne 1$) with $\|z\| = \|f(z)\| = 1$ and disk derivative $f'$ at $z$, then
$$\|f'\| \ge 1 + \frac{2 (1 - \|f'(0)\|)^2}{1 - \|f'(0)\|^2 + \|f''(0)/2\|}.$$ -/
theorem dubinin_mercer_boundary_schwarz_le {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ‖deriv f 0‖ ≠ 1) {z f' : ℂ} (hz : ‖z‖ = 1) (hfz : ‖f z‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) z) :
    1 + 2 * (1 - ‖deriv f 0‖) ^ 2 /
      (1 - ‖deriv f 0‖ ^ 2 + ‖iteratedDeriv 2 f 0 / 2‖) ≤ ‖f'‖ := by
  have hnotrot : ¬ IsDiscRotation f :=
    (norm_deriv_zero_eq_one_iff_isDiscRotation hf).not.mp hrot
  have ha_lt : ‖deriv f 0‖ < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hf).mpr hnotrot
  set g : ℂ → ℂ := dslope f 0 with hg_def
  set a : ℂ := deriv f 0 with ha_def
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).mpr hf.differentiableOn
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_dslope_zero_ball_of_not_isDiscRotation hf hnotrot
  have hg0 : g 0 = a := dslope_same f 0
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hfz0 : f z ≠ 0 := norm_ne_zero_iff.mp (hfz.symm ▸ one_ne_zero)
  have hgz_eq : g z = f z / z := by
    rw [hg_def, dslope_of_ne f hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
  have hgz_norm : ‖g z‖ = 1 := by
    rw [hgz_eq, norm_div, hfz, hz, div_one]
  set g' : ℂ := (z * f' - f z) / z ^ 2 with hg'_def
  have hdg : HasDerivWithinAt g g' (ball (0 : ℂ) 1) z := by
    have hid : HasDerivWithinAt id (1 : ℂ) (ball (0 : ℂ) 1) z :=
      (hasDerivAt_id z).hasDerivWithinAt
    have hdiv : HasDerivWithinAt (fun w ↦ f w / w) ((f' * z - f z * 1) / z ^ 2)
        (ball (0 : ℂ) 1) z := hdf.div hid hz0
    have hdiv' : HasDerivWithinAt (fun w ↦ f w / w) g' (ball (0 : ℂ) 1) z := by
      refine hdiv.congr_deriv ?_
      rw [hg'_def]
      ring
    have hev : (fun w ↦ f w / w) =ᶠ[𝓝[ball (0 : ℂ) 1] z] g := by
      have hne0 : {w : ℂ | w ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz0
      filter_upwards [nhdsWithin_le_nhds hne0] with w hw
      rw [hg_def, dslope_of_ne f hw, slope_def_field, hf.map_zero, sub_zero, sub_zero]
    exact hdiv'.congr_of_eventuallyEq hev.symm hgz_eq
  have hmult_f : z * f' / f z = (‖f'‖ : ℂ) :=
    boundary_multiplier_eq_norm hf.mapsTo hz hfz hdf
  have hmult_g : z * g' / g z = (‖g'‖ : ℂ) :=
    boundary_multiplier_eq_norm hg_maps hz hgz_norm hdg
  have hmult_rel : z * g' / g z = z * f' / f z - 1 := by
    rw [hg'_def, hgz_eq]
    field_simp [hz0, hfz0]
  have hg'_norm : ‖g'‖ = ‖f'‖ - 1 := by
    have heq_c : ((‖g'‖ : ℝ) : ℂ) = ((‖f'‖ - 1 : ℝ) : ℂ) := by
      push_cast
      rw [← hmult_g, ← hmult_f, hmult_rel]
    exact Complex.ofReal_injective heq_c
  -- Compose with `blaschkeFactor a` to get a Schwarz map `h` fixing `0`.
  set h : ℂ → ℂ := blaschkeFactor a ∘ g with hh_def
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).congr
      (fun w _ ↦ blaschkeFactor_def a w) |>.comp hg_diff hg_maps
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [hh_def, Function.comp_apply, mem_ball_zero_iff]
    exact norm_blaschkeFactor_lt_one ha_lt (hg_maps hw)
  have hh : IsSchwarzMap h :=
    isSchwarzMap_iff.mpr ⟨hh_diff, hh_maps, by simp [hh_def, hg0]⟩
  have hhz_norm : ‖h z‖ = 1 := by
    rw [hh_def, Function.comp_apply]
    exact norm_blaschkeFactor_eq_one ha_lt (mem_sphere_zero_iff_norm.mpr hgz_norm)
  -- Compute `‖deriv h 0‖ = ‖iteratedDeriv 2 f 0 / 2‖ / (1 - ‖a‖ ^ 2)`.
  have hca_a : (1 : ℂ) - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) :=
    one_sub_conj_mul_self_eq_ofReal a
  have ha_sq_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hca_a_ne : (1 : ℂ) - conj a * a ≠ 0 := by
    rw [hca_a]
    exact Complex.ofReal_ne_zero.mpr ha_sq_pos.ne'
  have hderiv_g_eq : deriv g 0 = iteratedDeriv 2 f 0 / 2 :=
    deriv_dslope_zero_eq_iteratedDeriv_two_div_two hf
  have hderiv_h_0 : HasDerivAt h (deriv g 0 / (1 - conj a * a)) 0 := by
    have hB0 : HasDerivAt (blaschkeFactor a) ((1 - conj a * a) / (1 - conj a * a) ^ 2) a :=
      (TauCeti.hasDerivAt_unitDiscMoebiusFormula a a hca_a_ne).congr_of_eventuallyEq
        (Eventually.of_forall (blaschkeFactor_def a))
    have hB0' : HasDerivAt (blaschkeFactor a) (1 / (1 - conj a * a)) (g 0) := by
      rw [hg0]
      refine hB0.congr_deriv ?_
      field_simp [hca_a_ne]
    have hg0_at : HasDerivAt g (deriv g 0) 0 :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    refine (hB0'.comp 0 hg0_at).congr_deriv ?_
    ring
  have hnorm_dh0 : ‖deriv h 0‖ = ‖iteratedDeriv 2 f 0 / 2‖ / (1 - ‖a‖ ^ 2) := by
    rw [hderiv_h_0.deriv, hderiv_g_eq, hca_a, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha_sq_pos]
  -- Compute `HasDerivWithinAt h h' (ball 0 1) z` and apply Osserman's boundary Schwarz lemma.
  have hden_gz : (1 : ℂ) - conj a * g z ≠ 0 := by
    intro h0
    have h1 : ‖conj a * g z‖ = 1 := by
      have heq : conj a * g z = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one]
    rw [norm_mul, norm_conj, hgz_norm, mul_one] at h1
    exact ha_lt.ne h1
  set h' : ℂ := ((1 - conj a * a) / (1 - conj a * g z) ^ 2) * g' with hh'_def
  have hdh : HasDerivWithinAt h h' (ball (0 : ℂ) 1) z := by
    have hBz : HasDerivAt (blaschkeFactor a)
        ((1 - conj a * a) / (1 - conj a * g z) ^ 2) (g z) :=
      (TauCeti.hasDerivAt_unitDiscMoebiusFormula a (g z) hden_gz).congr_of_eventuallyEq
        (Eventually.of_forall (blaschkeFactor_def a))
    exact hBz.comp_hasDerivWithinAt z hdg
  have h_osserman := two_div_le_norm_of_hasDerivWithinAt_ball hh hz hhz_norm hdh
  have htri_den : 1 - ‖a‖ ≤ ‖(1 : ℂ) - conj a * g z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (conj a * g z)
    simpa [norm_mul, norm_conj, hgz_norm] using htri
  have ha1_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  have hden_sq_ge : (1 - ‖a‖) ^ 2 ≤ ‖(1 : ℂ) - conj a * g z‖ ^ 2 := by
    nlinarith [norm_nonneg ((1 : ℂ) - conj a * g z)]
  have hh'_le : ‖h'‖ ≤ ((1 + ‖a‖) / (1 - ‖a‖)) * (‖f'‖ - 1) := by
    rw [hh'_def, norm_mul, norm_div, norm_pow, hca_a, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha_sq_pos, hg'_norm]
    have hq_le : (1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - conj a * g z‖ ^ 2 ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
      have hfac : (1 + ‖a‖) / (1 - ‖a‖) = (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 := by
        field_simp [ha1_pos.ne']
        ring
      rw [hfac]
      exact div_le_div_of_nonneg_left ha_sq_pos.le (sq_pos_of_pos ha1_pos) hden_sq_ge
    have hg'_nonneg : 0 ≤ ‖f'‖ - 1 := by
      rw [← hg'_norm]
      exact norm_nonneg _
    exact mul_le_mul_of_nonneg_right hq_le hg'_nonneg
  have hcomb : 2 / (1 + ‖iteratedDeriv 2 f 0 / 2‖ / (1 - ‖a‖ ^ 2)) ≤
      ((1 + ‖a‖) / (1 - ‖a‖)) * (‖f'‖ - 1) := by
    rw [← hnorm_dh0]
    exact h_osserman.trans hh'_le
  have hscale_pos : 0 < (1 - ‖a‖) / (1 + ‖a‖) := div_pos ha1_pos (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hcomb hscale_pos.le
  have hrhs : ((1 - ‖a‖) / (1 + ‖a‖)) * (((1 + ‖a‖) / (1 - ‖a‖)) * (‖f'‖ - 1)) = ‖f'‖ - 1 := by
    have h1pa : 1 + ‖a‖ ≠ 0 := by positivity
    field_simp [ha1_pos.ne', h1pa]
  have hlhs : ((1 - ‖a‖) / (1 + ‖a‖)) *
      (2 / (1 + ‖iteratedDeriv 2 f 0 / 2‖ / (1 - ‖a‖ ^ 2))) =
      2 * (1 - ‖a‖) ^ 2 / (1 - ‖a‖ ^ 2 + ‖iteratedDeriv 2 f 0 / 2‖) := by
    have h1pa : 1 + ‖a‖ ≠ 0 := by positivity
    have hden_b : 1 - ‖a‖ ^ 2 + ‖iteratedDeriv 2 f 0 / 2‖ ≠ 0 := by positivity
    field_simp [ha1_pos.ne', h1pa, ha_sq_pos.ne', hden_b]
    ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- `DifferentiableAt` corollary of the Dubinin–Mercer second-order boundary Schwarz inequality. -/
theorem dubinin_mercer_boundary_schwarz_le_of_differentiableAt {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ‖deriv f 0‖ ≠ 1) {z : ℂ} (hz : ‖z‖ = 1) (hfz : ‖f z‖ = 1)
    (hdf : DifferentiableAt ℂ f z) :
    1 + 2 * (1 - ‖deriv f 0‖) ^ 2 /
      (1 - ‖deriv f 0‖ ^ 2 + ‖iteratedDeriv 2 f 0 / 2‖) ≤ ‖deriv f z‖ :=
  dubinin_mercer_boundary_schwarz_le hf hrot hz hfz hdf.hasDerivAt.hasDerivWithinAt

end PaperLib.Complex
