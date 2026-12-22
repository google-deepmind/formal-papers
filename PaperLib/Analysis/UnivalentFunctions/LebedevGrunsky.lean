module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Grunsky

import PaperLib.Analysis.UnivalentFunctions.GrunskyInequality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Odd Square-Root Lift, Odd Grunsky Inequalities, and Lebedev's Relations

This module develops the canonical odd square-root lift `Complex.oddSqrtLift` on the normalized
univalent class $\mathcal{S}$ (`Complex.IsSchlicht`), parity vanishing for Taylor and Grunsky
coefficients of odd holomorphic maps, the finite and $\ell^2$ odd Grunsky inequalities with their
low-order column bounds, and Lebedev's six polynomial relations expressing $a_2, a_3, a_4, a_5$
and $\omega_{3,3}, \omega_{3,5}$ of $h = \mathrm{oddSqrtLift}\, f$ in terms of $\omega_{1,1},
\omega_{1,3}, \omega_{1,5}, \omega_{1,7}$.

## Main declarations

* `Complex.oddSqrtLift`, `Complex.oddSqrtLift_def`, `Complex.IsSchlicht.isSchlicht_oddSqrtLift`,
  `Complex.IsSchlicht.oddSqrtLift_neg`, `Complex.IsSchlicht.oddSqrtLift_sq`,
  `Complex.IsSchlicht.oddSqrtLift_eq_of_sq`, `Complex.oddSqrtLift_congr`,
  `Complex.oddSqrtLift_id`: canonical odd square-root lift in $\mathcal{S}$.
* `Complex.taylorCoeffZero_even_eq_zero_of_odd`, `Complex.grunskyLog_neg_neg_of_odd`,
  `Complex.grunskyCoeff_eq_zero_of_odd_add`: parity vanishing for odd maps on `Metric.ball 0 1`.
* `Complex.summable_odd_grunsky_ineq_finite_of_isSchlicht`,
  `Complex.tsum_odd_grunsky_ineq_finite_le_of_isSchlicht`,
  `Complex.summable_odd_grunsky_row_mul_of_isSchlicht`,
  `Complex.summable_odd_grunsky_ineq_of_isSchlicht`,
  `Complex.tsum_odd_grunsky_ineq_le_of_isSchlicht`, `Complex.odd_grunsky_two_var_trunc`,
  `Complex.odd_grunsky_col1_le_one`, `Complex.norm_grunskyCoeff_one_one_le_one_of_odd`,
  `Complex.norm_grunskyCoeff_one_three_le_of_odd`, `Complex.norm_grunskyCoeff_one_five_le_of_odd`,
  `Complex.norm_grunskyCoeff_one_seven_le_of_odd`, `Complex.odd_grunsky_col3_le`,
  `Complex.norm_grunskyCoeff_three_three_le_of_odd`: odd Grunsky inequalities and column bounds.
* `Complex.taylorCoeffZero_two_eq_grunsky_oddSqrtLift`,
  `Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift`,
  `Complex.taylorCoeffZero_four_eq_grunsky_oddSqrtLift`,
  `Complex.taylorCoeffZero_five_eq_grunsky_oddSqrtLift`,
  `Complex.grunsky_oddSqrtLift_rel_three_three`,
  `Complex.grunsky_oddSqrtLift_rel_three_five`,
  `Complex.grunskyCoeff_three_three_oddSqrtLift`,
  `Complex.grunskyCoeff_three_five_oddSqrtLift`: Lebedev's six polynomial relations.

## References

* Milutin Obradović, Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$
  of univalent functions*, arXiv:2411.13102 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Canonical odd square-root lift -/

/-- Canonical odd square-root lift $h \in \mathcal{S}$ of $f \in \mathcal{S}$ satisfying
$h(z)^2 = f(z^2)$ on `Metric.ball (0 : ℂ) 1` (defaulting to `id` off `Complex.IsSchlicht`). -/
noncomputable def oddSqrtLift (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : IsSchlicht f then (exists_odd_isSchlicht_sq_eq hf).choose else id

/-- Definitional formula for `Complex.oddSqrtLift`. -/
theorem oddSqrtLift_def (f : ℂ → ℂ) :
    oddSqrtLift f = by
      classical
      exact if hf : IsSchlicht f then (exists_odd_isSchlicht_sq_eq hf).choose else id := by
  rfl

/-- For `hf : IsSchlicht f`, `Complex.oddSqrtLift f` belongs to `Complex.IsSchlicht`. -/
theorem IsSchlicht.isSchlicht_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsSchlicht (oddSqrtLift f) := by
  classical
  simp only [oddSqrtLift_def, hf, ↓reduceDIte]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.1

/-- For `hf : IsSchlicht f`, `Complex.oddSqrtLift f` is odd on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.oddSqrtLift_neg {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : oddSqrtLift f (-z) = -oddSqrtLift f z := by
  classical
  simp only [oddSqrtLift_def, hf, ↓reduceDIte]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.1 z hz

/-- For `hf : IsSchlicht f`, `(oddSqrtLift f z) ^ 2 = f (z ^ 2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.oddSqrtLift_sq {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : oddSqrtLift f z ^ 2 = f (z ^ 2) := by
  classical
  simp only [oddSqrtLift_def, hf, ↓reduceDIte]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.2.1 z hz

/-- Uniqueness of the normalized holomorphic square-root lift on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.oddSqrtLift_eq_of_sq {f h' : ℂ → ℂ} (hf : IsSchlicht f)
    (hh'd : DifferentiableOn ℂ h' (Metric.ball 0 1)) (hdh'0 : deriv h' 0 = 1)
    (hh'sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h' z ^ 2 = f (z ^ 2)) :
    Set.EqOn h' (oddSqrtLift f) (Metric.ball 0 1) := by
  classical
  simp only [oddSqrtLift_def, hf, ↓reduceDIte]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.2.2.1 h' hh'd hdh'0 hh'sq

/-- Congruence of `Complex.oddSqrtLift` with respect to agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem oddSqrtLift_congr {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (oddSqrtLift f₁) (oddSqrtLift f₂) (Metric.ball 0 1) := by
  classical
  by_cases hf₁ : IsSchlicht f₁
  · have hf₂ : IsSchlicht f₂ := hf₁.congr heq
    have hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, oddSqrtLift f₁ z ^ 2 = f₂ (z ^ 2) := by
      intro z hz
      have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
      rw [hf₁.oddSqrtLift_sq hz, heq hz2]
    exact hf₂.oddSqrtLift_eq_of_sq hf₁.isSchlicht_oddSqrtLift.differentiableOn
      hf₁.isSchlicht_oddSqrtLift.deriv_zero hsq
  · have hf₂ : ¬ IsSchlicht f₂ := fun h2 ↦ hf₁ (h2.congr heq.symm)
    simp only [oddSqrtLift_def, hf₁, hf₂, ↓reduceDIte]
    exact Set.eqOn_refl id (Metric.ball 0 1)

/-- The canonical odd square-root lift of `id` agrees with `id` on `Metric.ball (0 : ℂ) 1`. -/
theorem oddSqrtLift_id : Set.EqOn (oddSqrtLift id) id (Metric.ball 0 1) :=
  (isSchlicht_id.oddSqrtLift_eq_of_sq differentiableOn_id (deriv_id 0) fun _ _ ↦ rfl).symm

/-! ### Parity vanishing for odd functions on the unit disc -/

/-- Even-indexed Taylor coefficients of an odd holomorphic function on `Metric.ball (0 : ℂ) 1`
vanish. -/
theorem taylorCoeffZero_even_eq_zero_of_odd {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z) (k : ℕ) :
    taylorCoeffZero h (2 * k) = 0 := by
  have hsum_neg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n * taylorCoeffZero h n) * z ^ n) (-h z) := by
    intro z hz
    have hmz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    rw [← hodd z hz]
    exact (hasSum_taylorCoeffZero_mul_pow hh hmz).congr_fun fun n ↦ by
      rw [neg_pow]; ring
  have heq := taylorCoeffZero_eq_of_hasSum_on_ball hsum_neg (2 * k)
  have hneg : taylorCoeffZero (fun z ↦ -h z) (2 * k) = -taylorCoeffZero h (2 * k) := by
    have hsum' : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ (-taylorCoeffZero h n) * z ^ n) (-h z) := by
      intro z hz
      exact (hasSum_taylorCoeffZero_mul_pow hh hz).neg.congr_fun fun n ↦ by ring
    exact taylorCoeffZero_eq_of_hasSum_on_ball hsum' (2 * k)
  rw [hneg, pow_mul, neg_one_sq, one_pow, one_mul] at heq
  have h2 : (2 : ℂ) * taylorCoeffZero h (2 * k) = 0 := by linear_combination -heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma dslope_neg_neg_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z)
    {u v : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) (hv : v ∈ Metric.ball (0 : ℂ) 1) :
    dslope h (-v) (-u) = dslope h v u := by
  rcases eq_or_ne u v with rfl | huv
  · rw [dslope_same, dslope_same]
    have hev : (fun w ↦ h (-w)) =ᶠ[𝓝 u] fun w ↦ -h w := by
      filter_upwards [isOpen_ball.mem_nhds hu] with w hw
      exact hodd w hw
    have hcomp : HasDerivAt (fun w : ℂ ↦ h (-w)) (-deriv h (-u)) u := by
      have hm : -u ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hu
      have hd := (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
      have hneg_id : HasDerivAt (fun w : ℂ ↦ -w) (-1 : ℂ) u := (hasDerivAt_id u).neg
      exact (hd.comp u hneg_id).congr_deriv (by ring)
    have hneg : HasDerivAt (fun w ↦ -h w) (-deriv h u) u :=
      (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.neg
    have hdeq : -deriv h (-u) = -deriv h u :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique hneg
    exact neg_inj.mp hdeq
  · have hne : -u ≠ -v := fun h1 ↦ huv (neg_inj.mp h1)
    rw [dslope_of_ne _ hne, dslope_of_ne _ huv, slope_def_field, slope_def_field,
      hodd u hu, hodd v hv]
    have hsub : -u - -v ≠ 0 := sub_ne_zero.mpr hne
    have hsub' : u - v ≠ 0 := sub_ne_zero.mpr huv
    field_simp [hsub, hsub']
    ring

/-- Parity symmetry of the Grunsky logarithm for an odd schlicht function:
$L_h(-t, -z) = L_h(t, z)$ for all $t, z \in B(0, 1)$. -/
theorem grunskyLog_neg_neg_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    grunskyLog h (-t) (-z) = grunskyLog h t z := by
  rw [grunskyLog_def, grunskyLog_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hst : (s : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [mem_ball_zero_iff.mp ht, norm_nonneg t, hs.2]
  have hsz : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, hs.2]
  let Q : ℂ × ℂ → ℂ := fun p ↦ dslope h p.2 p.1
  let neg2 : ℂ × ℂ →L[ℂ] ℂ × ℂ := -ContinuousLinearMap.id ℂ (ℂ × ℂ)
  have hQ_ev : Q ∘ neg2 =ᶠ[𝓝 ((s : ℂ) * t, (s : ℂ) * z)] Q := by
    have hmem : Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 ∈
        𝓝 ((s : ℂ) * t, (s : ℂ) * z) := (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hst, hsz⟩
    filter_upwards [hmem] with p hp
    exact dslope_neg_neg_of_odd hh hodd hp.1 hp.2
  have hQ_diff : DifferentiableAt ℂ Q (neg2 ((s : ℂ) * t, (s : ℂ) * z)) := by
    have han : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Complex.exp (grunskyLog h p.1 p.2))
        (neg2 ((s : ℂ) * t, (s : ℂ) * z)) :=
      ((analyticOnNhd_grunskyLog hh (-((s : ℂ) * t), -((s : ℂ) * z))
        ⟨by simpa [mem_ball_zero_iff] using hst,
          by simpa [mem_ball_zero_iff] using hsz⟩).cexp)
    refine (han.congr ?_).differentiableAt
    have hmem : Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 ∈
        𝓝 (neg2 ((s : ℂ) * t, (s : ℂ) * z)) := by
      refine (isOpen_ball.prod isOpen_ball).mem_nhds ⟨?_, ?_⟩
      · simpa [neg2, mem_ball_zero_iff] using hst
      · simpa [neg2, mem_ball_zero_iff] using hsz
    filter_upwards [hmem] with p hp
    exact exp_grunskyLog_eq_dslope hh hp.1 hp.2
  have hcomp := fderiv_comp ((s : ℂ) * t, (s : ℂ) * z) hQ_diff neg2.differentiableAt
  rw [hQ_ev.fderiv_eq, neg2.fderiv] at hcomp
  have hval := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ ↦ L (t, z)) hcomp
  simp only [ContinuousLinearMap.comp_apply] at hval
  have hden : dslope h ((s : ℂ) * (-z)) ((s : ℂ) * (-t)) =
      dslope h ((s : ℂ) * z) ((s : ℂ) * t) := by
    rw [mul_neg, mul_neg]
    exact dslope_neg_neg_of_odd hh hodd hst hsz
  have hneg_arg : neg2 ((s : ℂ) * t, (s : ℂ) * z) = ((s : ℂ) * (-t), (s : ℂ) * (-z)) := by
    ext <;> simp [neg2]
  have hneg_dir : neg2 (t, z) = (-t, -z) := by ext <;> simp [neg2]
  change fderiv ℂ Q ((s : ℂ) * (-t), (s : ℂ) * (-z)) (-t, -z) /
      dslope h ((s : ℂ) * (-z)) ((s : ℂ) * (-t)) =
    fderiv ℂ Q ((s : ℂ) * t, (s : ℂ) * z) (t, z) /
      dslope h ((s : ℂ) * z) ((s : ℂ) * t)
  rw [hden]
  congr 1
  rw [hneg_arg, hneg_dir] at hval
  exact hval.symm

private lemma iteratedDeriv_comp_neg_zero {F : ℂ → ℂ} (n : ℕ) :
    iteratedDeriv n (fun u : ℂ ↦ F (-u)) 0 = (-1 : ℂ) ^ n * iteratedDeriv n F 0 := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun w : ℂ ↦ F (-w)) = fun u ↦ -(deriv F (-u)) := by
      ext u
      exact deriv_comp_neg F u
    rw [hd, iteratedDeriv_fun_neg, ih (F := deriv F), pow_succ']
    ring

/-- Odd-parity vanishing of Grunsky coefficients: for an odd schlicht function `h`,
`grunskyCoeff h p q = 0` whenever `Odd (p + q)`. -/
theorem grunskyCoeff_eq_zero_of_odd_add {h : ℂ → ℂ} (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z)
    {p q : ℕ} (hpq : Odd (p + q)) : grunskyCoeff h p q = 0 := by
  let gp : ℂ → ℂ := fun z ↦ (p.factorial : ℂ)⁻¹ * iteratedDeriv p (fun u ↦ grunskyLog h u z) 0
  have hgp_sym : ∀ z ∈ Metric.ball (0 : ℂ) 1, gp (-z) = (-1 : ℂ) ^ p * gp z := by
    intro z hz
    have hmz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hev : (fun u ↦ grunskyLog h u (-z)) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ grunskyLog h (-u) z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with u hu
      simpa using (grunskyLog_neg_neg_of_odd hh hodd hu hmz).symm
    dsimp [gp]
    rw [hev.iteratedDeriv_eq p, iteratedDeriv_comp_neg_zero (F := fun u ↦ grunskyLog h u z) p]
    ring
  have hsum1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * grunskyCoeff h p k) * z ^ k) (gp (-z)) := by
    intro z hz
    have hmz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    exact (hasSum_grunskyCoeff_row hh hmz p).congr_fun fun k ↦ by rw [neg_pow]; ring
  have hsum2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ p * grunskyCoeff h p k) * z ^ k) (gp (-z)) := by
    intro z hz
    rw [hgp_sym z hz]
    exact ((hasSum_grunskyCoeff_row hh hz p).mul_left ((-1 : ℂ) ^ p)).congr_fun fun k ↦ by ring
  have heq : (-1 : ℂ) ^ q * grunskyCoeff h p q = (-1 : ℂ) ^ p * grunskyCoeff h p q := by
    have hc1 := taylorCoeffZero_eq_of_hasSum_on_ball hsum1 q
    have hc2 := taylorCoeffZero_eq_of_hasSum_on_ball hsum2 q
    exact hc1.symm.trans hc2
  have hmul : (-1 : ℂ) ^ (p + q) * grunskyCoeff h p q =
      (-1 : ℂ) ^ (p + p) * grunskyCoeff h p q := by
    calc (-1 : ℂ) ^ (p + q) * grunskyCoeff h p q
        = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ q * grunskyCoeff h p q) := by rw [pow_add, mul_assoc]
      _ = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * grunskyCoeff h p q) := by rw [heq]
      _ = (-1 : ℂ) ^ (p + p) * grunskyCoeff h p q := by rw [pow_add, mul_assoc]
  rw [hpq.neg_one_pow, show p + p = 2 * p by omega, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
  have h2 : (2 : ℂ) * grunskyCoeff h p q = 0 := by linear_combination -hmul
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Odd Grunsky inequalities and finite column bounds -/

private noncomputable def oddSupportSeq (x : ℕ → ℂ) (p : ℕ) : ℂ :=
  if p % 2 = 1 then x p else 0

private lemma oddSupportSeq_odd (x : ℕ → ℂ) (k : ℕ) :
    oddSupportSeq x (2 * k + 1) = x (2 * k + 1) := by
  simp [oddSupportSeq]

private lemma oddSupportSeq_even (x : ℕ → ℂ) (k : ℕ) :
    oddSupportSeq x (2 * k) = 0 := by
  simp [oddSupportSeq]

private lemma sum_Icc_two_mul_oddSupportSeq (M : ℕ) (g : ℕ → ℂ) (x : ℕ → ℂ) :
    (∑ p ∈ Finset.Icc 1 (2 * M), g p * oddSupportSeq x p) =
      ∑ k ∈ Finset.range M, g (2 * k + 1) * x (2 * k + 1) := by
  have hIcc : Finset.Icc 1 (2 * M) =
      Finset.image (fun k : ℕ ↦ 2 * k + 1) (Finset.range M) ∪
        Finset.image (fun k : ℕ ↦ 2 * k + 2) (Finset.range M) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hp1, hp2⟩
      rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
      · right; refine ⟨k - 1, by omega, by omega⟩
      · left; refine ⟨k, by omega, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint
      (Finset.image (fun k : ℕ ↦ 2 * k + 1) (Finset.range M))
      (Finset.image (fun k : ℕ ↦ 2 * k + 2) (Finset.range M)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨a, _, rfl⟩
    rcases hp2 with ⟨b, _, hb⟩
    omega
  rw [hIcc, Finset.sum_union hdisj]
  have heven : ∑ p ∈ Finset.image (fun k : ℕ ↦ 2 * k + 2) (Finset.range M),
      g p * oddSupportSeq x p = 0 := by
    rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, oddSupportSeq_even, mul_zero]
  rw [heven, add_zero, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [oddSupportSeq_odd]

private lemma sum_Icc_two_mul_norm_oddSupportSeq (M : ℕ) (x : ℕ → ℂ) :
    (∑ p ∈ Finset.Icc 1 (2 * M), ‖oddSupportSeq x p‖ ^ 2 / (p : ℝ)) =
      ∑ k ∈ Finset.range M, ‖x (2 * k + 1)‖ ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
  have hIcc : Finset.Icc 1 (2 * M) =
      Finset.image (fun k : ℕ ↦ 2 * k + 1) (Finset.range M) ∪
        Finset.image (fun k : ℕ ↦ 2 * k + 2) (Finset.range M) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hp1, hp2⟩
      rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
      · right; refine ⟨k - 1, by omega, by omega⟩
      · left; refine ⟨k, by omega, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint
      (Finset.image (fun k : ℕ ↦ 2 * k + 1) (Finset.range M))
      (Finset.image (fun k : ℕ ↦ 2 * k + 2) (Finset.range M)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨a, _, rfl⟩
    rcases hp2 with ⟨b, _, hb⟩
    omega
  rw [hIcc, Finset.sum_union hdisj]
  have heven : ∑ p ∈ Finset.image (fun k : ℕ ↦ 2 * k + 2) (Finset.range M),
      ‖oddSupportSeq x p‖ ^ 2 / (p : ℝ) = 0 := by
    rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, oddSupportSeq_even, norm_zero,
      zero_pow two_ne_zero, zero_div]
  rw [heven, add_zero, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [oddSupportSeq_odd]

private lemma tsum_even_le_of_nonneg {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n) :
    (∑' k : ℕ, f (2 * k)) ≤ ∑' n : ℕ, f n := by
  have hs : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (i := fun k : ℕ ↦ 2 * k) (fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab)
  refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
  have h_eq : (∑ k ∈ Finset.range N, f (2 * k)) =
      ∑ n ∈ (Finset.range N).image (fun k : ℕ ↦ 2 * k), f n := by
    rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
  rw [h_eq]
  exact hf.sum_le_tsum _ fun n _ ↦ hf0 n

/-- **Odd finite Grunsky inequality (summability):** for `h ∈ Complex.IsSchlicht`, `M : ℕ`, and
`x : ℕ → ℂ`, the odd-indexed Grunsky quadratic form is summable. -/
theorem summable_odd_grunsky_ineq_finite_of_isSchlicht {h : ℂ → ℂ} (hh : IsSchlicht h)
    (M : ℕ) (x : ℕ → ℂ) :
    Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.range M, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)‖ ^ 2) := by
  have hs :=
    (summable_grunsky_ineq_finite_of_isSchlicht hh (2 * M) (oddSupportSeq x)).comp_injective
      (i := fun k : ℕ ↦ 2 * k) (fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab)
  refine hs.congr fun k ↦ ?_
  dsimp [Function.comp_def]
  rw [sum_Icc_two_mul_oddSupportSeq M (fun p ↦ grunskyCoeff h p (2 * k + 1)) x]

/-- **Odd finite Grunsky inequality:** for `h ∈ Complex.IsSchlicht`, `M : ℕ`, and `x : ℕ → ℂ`,
$\sum_{k=0}^\infty (2k+1) \left|\sum_{p=0}^{M-1} \omega_{2p+1, 2k+1} x_{2p+1}\right|^2 \le
\sum_{p=0}^{M-1} |x_{2p+1}|^2 / (2p+1)$. -/
theorem tsum_odd_grunsky_ineq_finite_le_of_isSchlicht {h : ℂ → ℂ} (hh : IsSchlicht h)
    (M : ℕ) (x : ℕ → ℂ) :
    (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.range M, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)‖ ^ 2) ≤
      ∑ p ∈ Finset.range M, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) := by
  have hs_full := summable_grunsky_ineq_finite_of_isSchlicht hh (2 * M) (oddSupportSeq x)
  have hle_full := tsum_grunsky_ineq_finite_le_of_isSchlicht hh (2 * M) (oddSupportSeq x)
  have hsub := tsum_even_le_of_nonneg hs_full (fun _ ↦ by positivity)
  have hlhs : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.range M, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)‖ ^ 2) =
      ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) *
        ‖∑ p ∈ Finset.Icc 1 (2 * M),
          grunskyCoeff h p (2 * k + 1) * oddSupportSeq x p‖ ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    rw [sum_Icc_two_mul_oddSupportSeq M (fun p ↦ grunskyCoeff h p (2 * k + 1)) x]
  rw [sum_Icc_two_mul_norm_oddSupportSeq M x] at hle_full
  rw [hlhs]
  exact hsub.trans hle_full

private lemma summable_oddSupportSeq_norm_sq {x : ℕ → ℂ}
    (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ))) :
    Summable (fun p : ℕ ↦ ‖oddSupportSeq x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) ∧
      (∑' p : ℕ, ‖oddSupportSeq x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) =
        ∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) := by
  have hev : (fun p : ℕ ↦ ‖oddSupportSeq x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) =
      fun p : ℕ ↦ if Even p then ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) else 0 := by
    ext p
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : Even (k + k) := ⟨k, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
        show k + k + 1 = 2 * k + 1 by omega, oddSupportSeq_odd]
    · have hk : ¬ Even (2 * k + 1) := by simp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, oddSupportSeq_even, norm_zero,
        zero_pow two_ne_zero, zero_div]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab
  have hhas : HasSum (fun p : ℕ ↦
      if Even p then ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) else 0)
      (∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ)) := by
    rw [← hinj.hasSum_iff (f := fun p : ℕ ↦
        if Even p then ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) else 0)]
    · have hsub : (fun k : ℕ ↦ if Even (2 * k) then ‖x (2 * k + 1)‖ ^ 2 / ((2 * k + 1 : ℕ) : ℝ)
          else 0) = fun k : ℕ ↦ ‖x (2 * k + 1)‖ ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
        ext k
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨k, by omega⟩)
      simpa [Function.comp_def, hsub] using hx.hasSum
    · intro p hp
      rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact False.elim (hp ⟨k, by dsimp only; omega⟩)
      · have hnot : ¬ Even (2 * k + 1) := by simp
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  rw [hev]
  exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- Summability of the odd-indexed Grunsky row sum
$\sum_{p=0}^\infty \omega_{2p+1, 2k+1} x_{2p+1}$ whenever
$\sum_{p=0}^\infty |x_{2p+1}|^2 / (2p+1) < \infty$. -/
theorem summable_odd_grunsky_row_mul_of_isSchlicht {h : ℂ → ℂ} (hh : IsSchlicht h)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ)))
    (k : ℕ) :
    Summable (fun p : ℕ ↦ grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)) := by
  obtain ⟨hx', _⟩ := summable_oddSupportSeq_norm_sq hx
  have hs := (summable_grunsky_row_mul_of_isSchlicht hh hx' (Nat.succ_pos (2 * k))).comp_injective
    (i := fun p : ℕ ↦ 2 * p) (fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab)
  refine hs.congr fun p ↦ ?_
  dsimp [Function.comp_def]
  rw [oddSupportSeq_odd]

private lemma tsum_oddSupportSeq_row_mul {h : ℂ → ℂ} (hh : IsSchlicht h)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ)))
    (k : ℕ) :
    (∑' p : ℕ, grunskyCoeff h (p + 1) (2 * k + 1) * oddSupportSeq x (p + 1)) =
      ∑' p : ℕ, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1) := by
  have hs_odd := summable_odd_grunsky_row_mul_of_isSchlicht hh hx k
  have hinj : Function.Injective (fun p : ℕ ↦ 2 * p) :=
    fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab
  have hhas : HasSum (fun p : ℕ ↦ grunskyCoeff h (p + 1) (2 * k + 1) * oddSupportSeq x (p + 1))
      (∑' p : ℕ, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)) := by
    rw [← hinj.hasSum_iff (f := fun p : ℕ ↦
        grunskyCoeff h (p + 1) (2 * k + 1) * oddSupportSeq x (p + 1))]
    · simpa [Function.comp_def, oddSupportSeq_odd] using hs_odd.hasSum
    · intro p hp
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact False.elim (hp ⟨m, by dsimp only; omega⟩)
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, oddSupportSeq_even, mul_zero]
  exact hhas.tsum_eq

/-- **Full $\ell^2$ odd Grunsky inequality (summability):** for `h ∈ Complex.IsSchlicht` and
`x` with $\sum_{p=0}^\infty |x_{2p+1}|^2 / (2p+1) < \infty$, the odd-indexed Grunsky quadratic
series converges. -/
theorem summable_odd_grunsky_ineq_of_isSchlicht {h : ℂ → ℂ} (hh : IsSchlicht h)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ))) :
    Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)‖ ^ 2) := by
  obtain ⟨hx', _⟩ := summable_oddSupportSeq_norm_sq hx
  have hs := (summable_grunsky_ineq_of_isSchlicht hh hx').comp_injective
    (i := fun k : ℕ ↦ 2 * k) (fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab)
  refine hs.congr fun k ↦ ?_
  dsimp [Function.comp_def]
  rw [tsum_oddSupportSeq_row_mul hh hx k]

/-- **Full $\ell^2$ odd Grunsky inequality:** for `h ∈ Complex.IsSchlicht` and `x` with
$\sum_{p=0}^\infty |x_{2p+1}|^2 / (2p+1) < \infty$,
$\sum_{k=0}^\infty (2k+1) \left|\sum_{p=0}^\infty \omega_{2p+1, 2k+1} x_{2p+1}\right|^2 \le
\sum_{p=0}^\infty |x_{2p+1}|^2 / (2p+1)$. -/
theorem tsum_odd_grunsky_ineq_le_of_isSchlicht {h : ℂ → ℂ} (hh : IsSchlicht h)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ))) :
    (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)‖ ^ 2) ≤
      ∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) := by
  obtain ⟨hx', hx_eq⟩ := summable_oddSupportSeq_norm_sq hx
  have hs_full := summable_grunsky_ineq_of_isSchlicht hh hx'
  have hle_full := tsum_grunsky_ineq_le_of_isSchlicht hh hx'
  have hsub := tsum_even_le_of_nonneg hs_full (fun _ ↦ by positivity)
  have hlhs : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, grunskyCoeff h (2 * p + 1) (2 * k + 1) * x (2 * p + 1)‖ ^ 2) =
      ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) *
        ‖∑' p : ℕ, grunskyCoeff h (p + 1) (2 * k + 1) * oddSupportSeq x (p + 1)‖ ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    rw [tsum_oddSupportSeq_row_mul hh hx k]
  rw [hlhs]
  exact hsub.trans (hle_full.trans_eq hx_eq)

/-- Two-variable four-term truncation of the odd Grunsky inequality:
$|\omega_{1,1} x_1 + \omega_{3,1} x_3|^2 + 3|\omega_{1,3} x_1 + \omega_{3,3} x_3|^2 +
5|\omega_{1,5} x_1 + \omega_{3,5} x_3|^2 + 7|\omega_{1,7} x_1 + \omega_{3,7} x_3|^2 \le
|x_1|^2 + |x_3|^2 / 3$. -/
theorem odd_grunsky_two_var_trunc {h : ℂ → ℂ} (hh : IsSchlicht h) (x₁ x₃ : ℂ) :
    ‖grunskyCoeff h 1 1 * x₁ + grunskyCoeff h 3 1 * x₃‖ ^ 2 +
      3 * ‖grunskyCoeff h 1 3 * x₁ + grunskyCoeff h 3 3 * x₃‖ ^ 2 +
      5 * ‖grunskyCoeff h 1 5 * x₁ + grunskyCoeff h 3 5 * x₃‖ ^ 2 +
      7 * ‖grunskyCoeff h 1 7 * x₁ + grunskyCoeff h 3 7 * x₃‖ ^ 2 ≤
      ‖x₁‖ ^ 2 + ‖x₃‖ ^ 2 / 3 := by
  let x : ℕ → ℂ := fun p ↦ if p = 1 then x₁ else if p = 3 then x₃ else 0
  have hs := summable_odd_grunsky_ineq_finite_of_isSchlicht hh 2 x
  have hle := tsum_odd_grunsky_ineq_finite_le_of_isSchlicht hh 2 x
  have hpart := hs.sum_le_tsum (Finset.range 4) fun _ _ ↦ by positivity
  have hcomb := hpart.trans hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcomb
  simpa [x, one_mul] using hcomb

/-- First-column truncation of the odd Grunsky inequality:
$|\omega_{1,1}|^2 + 3|\omega_{1,3}|^2 + 5|\omega_{1,5}|^2 + 7|\omega_{1,7}|^2 \le 1$. -/
theorem odd_grunsky_col1_le_one {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 1 1‖ ^ 2 + 3 * ‖grunskyCoeff h 1 3‖ ^ 2 +
      5 * ‖grunskyCoeff h 1 5‖ ^ 2 + 7 * ‖grunskyCoeff h 1 7‖ ^ 2 ≤ 1 := by
  simpa using odd_grunsky_two_var_trunc hh 1 0

/-- Bound $|\omega_{1,1}| \le 1$ from the first-column odd Grunsky inequality. -/
theorem norm_grunskyCoeff_one_one_le_one_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 1 1‖ ≤ 1 := by
  have hle := odd_grunsky_col1_le_one hh
  nlinarith [norm_nonneg (grunskyCoeff h 1 1), sq_nonneg ‖grunskyCoeff h 1 3‖,
    sq_nonneg ‖grunskyCoeff h 1 5‖, sq_nonneg ‖grunskyCoeff h 1 7‖]

/-- Bound $|\omega_{1,3}| \le 1 / \sqrt{3}$ from the first-column odd Grunsky inequality. -/
theorem norm_grunskyCoeff_one_three_le_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 1 3‖ ≤ 1 / Real.sqrt 3 := by
  have hle := odd_grunsky_col1_le_one hh
  have hsq : (Real.sqrt 3 * ‖grunskyCoeff h 1 3‖) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖grunskyCoeff h 1 1‖, sq_nonneg ‖grunskyCoeff h 1 5‖,
      sq_nonneg ‖grunskyCoeff h 1 7‖]
  have hmul : Real.sqrt 3 * ‖grunskyCoeff h 1 3‖ ≤ 1 := by
    nlinarith [Real.sqrt_nonneg 3, norm_nonneg (grunskyCoeff h 1 3)]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)

/-- Bound $|\omega_{1,5}| \le 1 / \sqrt{5}$ from the first-column odd Grunsky inequality. -/
theorem norm_grunskyCoeff_one_five_le_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 1 5‖ ≤ 1 / Real.sqrt 5 := by
  have hle := odd_grunsky_col1_le_one hh
  have hsq : (Real.sqrt 5 * ‖grunskyCoeff h 1 5‖) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖grunskyCoeff h 1 1‖, sq_nonneg ‖grunskyCoeff h 1 3‖,
      sq_nonneg ‖grunskyCoeff h 1 7‖]
  have hmul : Real.sqrt 5 * ‖grunskyCoeff h 1 5‖ ≤ 1 := by
    nlinarith [Real.sqrt_nonneg 5, norm_nonneg (grunskyCoeff h 1 5)]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)

/-- Bound $|\omega_{1,7}| \le 1 / \sqrt{7}$ from the first-column odd Grunsky inequality. -/
theorem norm_grunskyCoeff_one_seven_le_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 1 7‖ ≤ 1 / Real.sqrt 7 := by
  have hle := odd_grunsky_col1_le_one hh
  have hsq : (Real.sqrt 7 * ‖grunskyCoeff h 1 7‖) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖grunskyCoeff h 1 1‖, sq_nonneg ‖grunskyCoeff h 1 3‖,
      sq_nonneg ‖grunskyCoeff h 1 5‖]
  have hmul : Real.sqrt 7 * ‖grunskyCoeff h 1 7‖ ≤ 1 := by
    nlinarith [Real.sqrt_nonneg 7, norm_nonneg (grunskyCoeff h 1 7)]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)

/-- Third-column truncation of the odd Grunsky inequality:
$|\omega_{1,3}|^2 + 3|\omega_{3,3}|^2 \le 1 / 3$. -/
theorem odd_grunsky_col3_le {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 1 3‖ ^ 2 + 3 * ‖grunskyCoeff h 3 3‖ ^ 2 ≤ 1 / 3 := by
  have hle := odd_grunsky_two_var_trunc hh 0 1
  rw [grunskyCoeff_comm hh 3 1] at hle
  simp only [mul_zero, zero_add, mul_one, norm_zero, zero_pow two_ne_zero, norm_one, one_pow]
    at hle
  nlinarith [sq_nonneg ‖grunskyCoeff h 3 5‖, sq_nonneg ‖grunskyCoeff h 3 7‖]

/-- Explicit bound on $|\omega_{3,3}|$ in terms of $|\omega_{1,3}|$:
$|\omega_{3,3}| \le \frac{1}{3} \sqrt{1 - 3 |\omega_{1,3}|^2}$. -/
theorem norm_grunskyCoeff_three_three_le_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h) :
    ‖grunskyCoeff h 3 3‖ ≤ 1 / 3 * Real.sqrt (1 - 3 * ‖grunskyCoeff h 1 3‖ ^ 2) := by
  have hle := odd_grunsky_col3_le hh
  have hsq : (3 * ‖grunskyCoeff h 3 3‖) ^ 2 ≤ 1 - 3 * ‖grunskyCoeff h 1 3‖ ^ 2 := by linarith
  have hsqrt : 3 * ‖grunskyCoeff h 3 3‖ ≤ Real.sqrt (1 - 3 * ‖grunskyCoeff h 1 3‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-! ### Lebedev's six polynomial relations for `oddSqrtLift` -/

private noncomputable def taylorPS (g : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0

private lemma coeff_taylorPS (g : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorPS g) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 := by
  simp [taylorPS]

private lemma coeff_taylorPS_eq_taylorCoeffZero (g : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorPS g) = taylorCoeffZero g n := by
  rw [coeff_taylorPS, taylorCoeffZero_def, div_eq_inv_mul, mul_comm]

private lemma taylorPS_congr_nhds {g₁ g₂ : ℂ → ℂ} (h : g₁ =ᶠ[𝓝 (0 : ℂ)] g₂) :
    taylorPS g₁ = taylorPS g₂ := by
  ext n
  simp only [coeff_taylorPS, h.iteratedDeriv_eq n]

private lemma taylorPS_const (a : ℂ) : taylorPS (fun _ : ℂ ↦ a) = PowerSeries.C a := by
  ext n
  rcases n with _ | n <;> simp [coeff_taylorPS, iteratedDeriv_const]

private lemma taylorPS_id : taylorPS (fun z : ℂ ↦ z) = PowerSeries.X := by
  ext n
  rcases n with _ | _ | n <;>
    simp [coeff_taylorPS, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]

private lemma taylorPS_add {g₁ g₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorPS (fun z ↦ g₁ z + g₂ z) = taylorPS g₁ + taylorPS g₂ := by
  ext n
  simp only [map_add, coeff_taylorPS]
  rw [iteratedDeriv_fun_add h₁.contDiffAt h₂.contDiffAt, mul_add]

private lemma taylorPS_sub {g₁ g₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorPS (fun z ↦ g₁ z - g₂ z) = taylorPS g₁ - taylorPS g₂ := by
  ext n
  simp only [map_sub, coeff_taylorPS]
  rw [iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt, mul_sub]

private lemma taylorPS_mul {g₁ g₂ : ℂ → ℂ} (h₁ : AnalyticAt ℂ g₁ 0) (h₂ : AnalyticAt ℂ g₂ 0) :
    taylorPS (fun z ↦ g₁ z * g₂ z) = taylorPS g₁ * taylorPS g₂ := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_taylorPS]
  rw [iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : ((n.factorial : ℕ) : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hnk_pos : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [hfac]
  field_simp [hnk_pos, hfk, hfnk]

private lemma taylorPS_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    taylorPS (fun z ↦ g z ^ j) = taylorPS g ^ j := by
  induction j with
  | zero => simp [taylorPS_const]
  | succ j ih =>
    have hgj : AnalyticAt ℂ (fun z ↦ g z ^ j) 0 := hg.pow j
    have hmul := taylorPS_mul hgj hg
    simp_rw [pow_succ]
    rw [hmul, ih]

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f z t ≠ 0 :=
  exp_grunskyLog_eq_dslope hf ht hz ▸ Complex.exp_ne_zero _

private lemma isSchlicht_map_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 :=
  fun h ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (h.trans hf.map_zero.symm))

private lemma analyticOnNhd_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 1) := by
  intro z hz
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp (grunskyLog f w 0)) z :=
    ((analyticOnNhd_grunskyLog hf (z, 0) ⟨hz, mem_ball_self one_pos⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).cexp
  refine han.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact exp_grunskyLog_eq_dslope hf hw (mem_ball_self one_pos)

private lemma analyticOnNhd_inv_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (fun z ↦ (dslope f 0 z)⁻¹) (Metric.ball 0 1) := fun z hz ↦
  (analyticOnNhd_dslope_zero hf z hz).inv
    (dslope_ne_zero_of_isSchlicht hf hz (mem_ball_self one_pos))

private lemma hasSum_dslope_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * w ^ n) (dslope f 0 w) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [dslope_same, hf.deriv_zero]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    rcases n with _ | n
    · simp [hf.deriv_zero]
    · simp [zero_pow (Nat.succ_ne_zero n)]
  · have hs := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hw
    have hshift := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Finset.sum_range_one, pow_zero, mul_one, taylorCoeffZero_zero, hf.map_zero,
      sub_zero] at hshift
    have hds : dslope f 0 w = w⁻¹ * f w := by
      rw [dslope_of_ne _ hw0, slope_def_field, hf.map_zero, sub_zero, sub_zero, div_eq_inv_mul]
    rw [hds]
    refine (hshift.mul_left w⁻¹).congr_fun fun n ↦ ?_
    rw [pow_succ']
    field_simp [hw0]

private lemma coeff_taylorPS_inv_dslope_zero {h : ℂ → ℂ} (hh : IsSchlicht h) :
    PowerSeries.coeff 0 (taylorPS (fun z ↦ (dslope h 0 z)⁻¹)) = 1 ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 1) (taylorPS (fun z ↦ (dslope h 0 z)⁻¹)) =
        -grunskyCoeff h 1 k := by
  let q : ℂ → ℂ := fun w ↦ (dslope h 0 w)⁻¹
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else -grunskyCoeff h 1 (n - 1)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hh.deriv_zero]
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (q z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hq0]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
      rcases n with _ | n <;> simp [a, zero_pow (Nat.succ_ne_zero _)]
    · have hrow := hasSum_grunskyCoeff_row hh hz 1
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one] at hrow
      have hd_gr : deriv (fun u ↦ grunskyLog h u z) 0 = z⁻¹ - (h z)⁻¹ := by
        rw [(hasDerivAt_grunskyLog hh h0 hz).deriv]
        have hev : (fun u ↦ dslope h z u) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ (h u - h z) / (u - z) := by
          have hmem : Metric.ball (0 : ℂ) ‖z‖ ∈ 𝓝 (0 : ℂ) :=
            isOpen_ball.mem_nhds (mem_ball_self (norm_pos_iff.mpr hz0))
          filter_upwards [hmem] with u hu
          have huz : u ≠ z := fun h1 ↦ by subst h1; exact lt_irrefl _ (mem_ball_zero_iff.mp hu)
          rw [dslope_of_ne _ huz, slope_def_field]
        have hh0 : HasDerivAt h 1 0 :=
          hh.deriv_zero ▸ (hh.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds h0)).hasDerivAt
        have hquo : HasDerivAt (fun u ↦ (h u - h z) / (u - z))
            ((1 * (0 - z) - (h 0 - h z) * 1) / (0 - z) ^ 2) 0 :=
          (hh0.sub_const (h z)).div ((hasDerivAt_id 0).sub_const z) (sub_ne_zero.mpr hz0.symm)
        have hds0 : dslope h z 0 = h z / z := by
          rw [dslope_of_ne _ hz0.symm, slope_def_field, hh.map_zero, zero_sub, zero_sub,
            neg_div_neg_eq]
        rw [hev.deriv_eq, hquo.deriv, hds0, hh.map_zero]
        have hhz : h z ≠ 0 := isSchlicht_map_ne_zero hh hz hz0
        field_simp [hz0, hhz]
        ring
      rw [hd_gr] at hrow
      have hrow_mul := (hrow.neg).mul_left z
      have hqz : z * -(z⁻¹ - (h z)⁻¹) = q z - 1 := by
        have hds : q z = z / h z := by
          dsimp [q]
          rw [dslope_of_ne _ hz0, slope_def_field, hh.map_zero, sub_zero, sub_zero, inv_div]
        have hhz : h z ≠ 0 := isSchlicht_map_ne_zero hh hz hz0
        rw [hds]
        field_simp [hz0, hhz]
        ring
      rw [hqz] at hrow_mul
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, pow_zero, mul_one, a, ite_true]
      exact hrow_mul.congr_fun fun m ↦ by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        ring
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [coeff_taylorPS_eq_taylorCoeffZero, taylorCoeffZero_eq_of_hasSum_on_ball hsum 0]
    simp [a]
  · rw [coeff_taylorPS_eq_taylorCoeffZero, taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)]
    simp [a]

private lemma coeff_taylorPS_dslope_sq {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    PowerSeries.coeff n (taylorPS (fun z ↦ dslope f 0 (z ^ 2))) =
      if Even n then taylorCoeffZero f (n / 2 + 1) else 0 := by
  let b : ℕ → ℂ := fun m ↦ if Even m then taylorCoeffZero f (m / 2 + 1) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ b m * z ^ m) (dslope f 0 (z ^ 2)) := by
    intro z hz
    have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hs := hasSum_dslope_zero_of_isSchlicht hf hz2
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
      fun a b hab ↦ by dsimp only at hab; omega
    rw [← hinj.hasSum_iff (f := fun m : ℕ ↦ b m * z ^ m)]
    · refine hs.congr_fun fun k ↦ ?_
      have hk : Even (2 * k) := ⟨k, by omega⟩
      simp only [Function.comp_def, b, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
        Nat.mul_div_right k zero_lt_two, pow_mul]
    · intro m hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact False.elim (hm ⟨k, by dsimp only; omega⟩)
      · have hnot : ¬ Even (2 * k + 1) := by simp
        simp [b, hnot]
  rw [coeff_taylorPS_eq_taylorCoeffZero]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

private lemma taylorCoeffZero_three_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero (oddSqrtLift f) 3 = grunskyCoeff (oddSqrtLift f) 1 1 := by
  let h := oddSqrtLift f
  have hh : IsSchlicht h := hf.isSchlicht_oddSqrtLift
  have hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z := fun z hz ↦ hf.oddSqrtLift_neg hz
  let g : ℂ → ℂ := dslope h 0
  let q : ℂ → ℂ := fun z ↦ (dslope h 0 z)⁻¹
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticAt ℂ g 0 := analyticOnNhd_dslope_zero hh 0 h0
  have hq_an : AnalyticAt ℂ q 0 := analyticOnNhd_inv_dslope_zero hh 0 h0
  have hmul_ev : (fun z ↦ q z * g z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact inv_mul_cancel₀ (dslope_ne_zero_of_isSchlicht hh hz h0)
  have hps : taylorPS q * taylorPS g = 1 := by
    rw [← taylorPS_mul hq_an hg_an, taylorPS_congr_nhds hmul_ev, taylorPS_const]
    exact map_one PowerSeries.C
  have h2 := congrArg (PowerSeries.coeff 2) hps
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    show (2 : ℕ) ≠ 0 by omega, ite_false] at h2
  have hq_c := coeff_taylorPS_inv_dslope_zero hh
  have hq0 : PowerSeries.coeff 0 (taylorPS q) = 1 := hq_c.1
  have hq1 : PowerSeries.coeff 1 (taylorPS q) = -grunskyCoeff h 1 0 := hq_c.2 0
  have hq1_zero : grunskyCoeff h 1 0 = 0 := grunskyCoeff_eq_zero_of_odd_add hh hodd (by decide)
  have hq2 : PowerSeries.coeff 2 (taylorPS q) = -grunskyCoeff h 1 1 := hq_c.2 1
  have hg_c : ∀ m : ℕ, PowerSeries.coeff m (taylorPS g) = taylorCoeffZero h (m + 1) := by
    intro m
    rw [coeff_taylorPS_eq_taylorCoeffZero]
    exact taylorCoeffZero_eq_of_hasSum_on_ball
      (fun z hz ↦ hasSum_dslope_zero_of_isSchlicht hh hz) m
  rw [hq0, hq1, hq1_zero, neg_zero, hq2, hg_c 0, hg_c 1, hg_c 2, taylorCoeffZero_one,
    hh.deriv_zero, zero_mul, add_zero, one_mul, mul_one] at h2
  linear_combination h2

private lemma iteratedDeriv_three_grunskyLog_of_odd {h : ℂ → ℂ} (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (6 : ℂ)⁻¹ * iteratedDeriv 3 (fun u ↦ grunskyLog h u z) 0 =
      (1 / 3 : ℂ) * z⁻¹ ^ 3 - taylorCoeffZero h 3 * (h z)⁻¹ - (1 / 3 : ℂ) * (h z)⁻¹ ^ 3 := by
  have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : Metric.ball (0 : ℂ) ‖z‖ ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hz_lt.le
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhz_ne : h z ≠ 0 := isSchlicht_map_ne_zero hh hz hz0
  have hev_deriv : deriv (fun u ↦ grunskyLog h u z) =ᶠ[𝓝 (0 : ℂ)]
      fun t ↦ (z - t)⁻¹ - deriv h t / (h z - h t) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hzr)] with t ht
    have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := hsub ht
    have htz : t ≠ z := fun h1 ↦ by subst h1; exact lt_irrefl _ (mem_ball_zero_iff.mp ht)
    have hhtz : h t - h z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ htz (hh.injOn ht1 hz h1)
    rw [(hasDerivAt_grunskyLog hh ht1 hz).deriv]
    have hev_ds : (fun u ↦ dslope h z u) =ᶠ[𝓝 t] fun u ↦ (h u - h z) / (u - z) := by
      have hmem : {z}ᶜ ∈ 𝓝 t := isClosed_singleton.isOpen_compl.mem_nhds htz
      filter_upwards [hmem] with u hu
      rw [dslope_of_ne _ hu, slope_def_field]
    have hht_an : HasDerivAt h (deriv h t) t :=
      (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
    have hquo : HasDerivAt (fun u ↦ (h u - h z) / (u - z))
        ((deriv h t * (t - z) - (h t - h z) * 1) / (t - z) ^ 2) t :=
      (hht_an.sub_const (h z)).div ((hasDerivAt_id t).sub_const z) (sub_ne_zero.mpr htz)
    have hds : dslope h z t = (h t - h z) / (t - z) := by
      rw [dslope_of_ne _ htz, slope_def_field]
    rw [hev_ds.deriv_eq, hquo.deriv, hds]
    have hzt : z - t ≠ 0 := sub_ne_zero.mpr htz.symm
    have htz' : t - z ≠ 0 := sub_ne_zero.mpr htz
    have hzt_h : h z - h t ≠ 0 := sub_ne_zero.mpr fun h1 ↦ htz (hh.injOn ht1 hz h1.symm)
    field_simp [htz', hzt, hhtz, hzt_h]
    ring
  have hinv_d2 : iteratedDeriv 2 (fun t : ℂ ↦ (z - t)⁻¹) 0 = 2 * z⁻¹ ^ 3 := by
    have hev1 : deriv (fun t : ℂ ↦ (z - t)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun t ↦ (z - t)⁻¹ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hzr)] with t ht
      have hzt : z - t ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        subst h1; exact lt_irrefl _ (mem_ball_zero_iff.mp ht)
      have hd1 : HasDerivAt (fun u : ℂ ↦ z - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub z
      have hinv := hd1.inv hzt
      refine hinv.deriv.trans ?_
      rw [sq, neg_neg, one_div, mul_inv]
      ring
    have hd2 : HasDerivAt (fun t : ℂ ↦ (z - t)⁻¹ ^ 2) (2 * z⁻¹ ^ 3) 0 := by
      have hd1 : HasDerivAt (fun u : ℂ ↦ z - u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_sub z
      have hinv := hd1.inv (by simpa using hz0)
      have hsq := hinv.pow 2
      refine hsq.congr_deriv ?_
      simp only [Pi.inv_apply, sub_zero, Nat.reduceSub, pow_one]
      rw [neg_neg, div_eq_mul_inv, one_mul, inv_pow]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq, hd2.deriv]
  let A : ℂ → ℂ := deriv h
  let B : ℂ → ℂ := fun t ↦ h z - h t
  let R : ℂ → ℂ := fun t ↦ A t / B t
  have hh_an : AnalyticAt ℂ h 0 := (hh.differentiableOn.analyticOnNhd isOpen_ball) 0 h0
  have hA_an : AnalyticAt ℂ A 0 := hh_an.deriv
  have hB_an : AnalyticAt ℂ B 0 := analyticAt_const.sub hh_an
  have hB0 : B 0 = h z := by simp [B, hh.map_zero]
  have hB0_ne : B 0 ≠ 0 := by rw [hB0]; exact hhz_ne
  have hR_an : AnalyticAt ℂ R 0 := hA_an.div hB_an hB0_ne
  have hRB_ev : (fun t ↦ R t * B t) =ᶠ[𝓝 (0 : ℂ)] A := by
    have hmem : {t : ℂ | B t ≠ 0} ∈ 𝓝 (0 : ℂ) := hB_an.continuousAt.eventually_ne hB0_ne
    filter_upwards [hmem] with t ht
    exact div_mul_cancel₀ (A t) ht
  have hd2_h0 : iteratedDeriv 2 h 0 = 0 := by
    have ht2 := taylorCoeffZero_even_eq_zero_of_odd hh.differentiableOn hodd 1
    rw [Nat.mul_one, taylorCoeffZero_def, Nat.factorial_two] at ht2
    linear_combination (2 : ℂ) * ht2
  have hdA0 : deriv A 0 = 0 := by
    change deriv (deriv h) 0 = 0
    rw [← iteratedDeriv_one (f := h), ← iteratedDeriv_succ]
    exact hd2_h0
  have hdB0 : deriv B 0 = -1 := by
    have hd : HasDerivAt B (-deriv h 0) 0 := by
      simpa using hh_an.differentiableAt.hasDerivAt.const_sub (h z)
    rw [hd.deriv, hh.deriv_zero]
  have hdR0 : deriv R 0 = (h z)⁻¹ ^ 2 := by
    have hA_d : HasDerivAt A 0 0 := (hA_an.differentiableAt.hasDerivAt).congr_deriv hdA0
    have hB_d : HasDerivAt B (-1) 0 := (hB_an.differentiableAt.hasDerivAt).congr_deriv hdB0
    have hq := hA_d.div hB_d hB0_ne
    refine hq.deriv.trans ?_
    rw [show A 0 = 1 by simp [A, hh.deriv_zero], hB0]
    field_simp [hhz_ne]
    ring
  have hd2_RB : iteratedDeriv 2 (fun t ↦ R t * B t) 0 = iteratedDeriv 2 A 0 :=
    hRB_ev.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul hR_an.contDiffAt hB_an.contDiffAt] at hd2_RB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_ofNat,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 by rfl] at hd2_RB
  have hd2_B0 : iteratedDeriv 2 B 0 = 0 := by
    have h1 : iteratedDeriv 2 (fun t : ℂ ↦ h z - h t) 0 =
        iteratedDeriv 2 (fun _ : ℂ ↦ h z) 0 - iteratedDeriv 2 h 0 :=
      iteratedDeriv_fun_sub analyticAt_const.contDiffAt hh_an.contDiffAt
    rw [show B = fun t ↦ h z - h t from rfl, h1]
    simp [iteratedDeriv_const, hd2_h0]
  have hd2_A0 : iteratedDeriv 2 A 0 = 6 * taylorCoeffZero h 3 := by
    have ht3 : taylorCoeffZero h 3 = iteratedDeriv 3 h 0 / 6 := by
      rw [taylorCoeffZero_def]; norm_num [Nat.factorial]
    have hs3 : iteratedDeriv 3 h 0 = iteratedDeriv 2 A 0 := by
      rw [iteratedDeriv_succ']
    linear_combination -hs3 - 6 * ht3
  rw [hB0, hd2_B0, mul_zero, zero_add, hdR0, hdB0, hd2_A0] at hd2_RB
  have hR_d2 : iteratedDeriv 2 R 0 = 6 * taylorCoeffZero h 3 * (h z)⁻¹ + 2 * (h z)⁻¹ ^ 3 := by
    apply mul_right_cancel₀ hhz_ne
    calc iteratedDeriv 2 R 0 * h z
        = 6 * taylorCoeffZero h 3 + 2 * (h z)⁻¹ ^ 2 := by linear_combination hd2_RB
      _ = (6 * taylorCoeffZero h 3 * (h z)⁻¹ + 2 * (h z)⁻¹ ^ 3) * h z := by
          field_simp [hhz_ne]
  have hinv_an0 : AnalyticAt ℂ (fun t : ℂ ↦ (z - t)⁻¹) 0 :=
    (analyticAt_const.sub analyticAt_id).inv (by simpa using hz0)
  rw [iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq 2,
    iteratedDeriv_fun_sub hinv_an0.contDiffAt hR_an.contDiffAt, hinv_d2]
  change (6 : ℂ)⁻¹ * (2 * z⁻¹ ^ 3 - iteratedDeriv 2 R 0) = _
  rw [hR_d2]
  ring

private lemma coeff_taylorPS_row3_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) (m : ℕ) :
    PowerSeries.coeff m (taylorPS (fun z ↦
      1 - 3 * grunskyCoeff (oddSqrtLift f) 1 1 * z ^ 2 * (dslope (oddSqrtLift f) 0 z)⁻¹ -
        ((dslope (oddSqrtLift f) 0 z)⁻¹) ^ 3)) =
      if m < 3 then 0 else 3 * grunskyCoeff (oddSqrtLift f) 3 (m - 3) := by
  let h := oddSqrtLift f
  have hh : IsSchlicht h := hf.isSchlicht_oddSqrtLift
  have hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z := fun z hz ↦ hf.oddSqrtLift_neg hz
  let q : ℂ → ℂ := fun z ↦ (dslope h 0 z)⁻¹
  let ω := grunskyCoeff h
  let G : ℂ → ℂ := fun z ↦ 1 - 3 * ω 1 1 * z ^ 2 * q z - q z ^ 3
  let b : ℕ → ℂ := fun k ↦ if k < 3 then 0 else 3 * ω 3 (k - 3)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ b k * z ^ k) (G z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have hq0 : q 0 = 1 := by simp [q, dslope_same, hh.deriv_zero]
      have hG0 : G 0 = 0 := by simp [G, hq0]
      rw [hG0]
      refine hasSum_zero.congr_fun fun k ↦ ?_
      rcases lt_or_ge k 3 with hk | hk
      · simp [b, hk]
      · simp [b, not_lt.mpr hk, zero_pow (by omega : k ≠ 0)]
    · have hrow := (hasSum_grunskyCoeff_row hh hz 3).mul_left (3 * z ^ 3)
      have hc3 : taylorCoeffZero h 3 = ω 1 1 := taylorCoeffZero_three_oddSqrtLift hf
      have hid := iteratedDeriv_three_grunskyLog_of_odd hh hodd hz hz0
      have hfac3 : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3, hid, hc3] at hrow
      have hqz : z * (h z)⁻¹ = q z := by
        dsimp [q]
        rw [dslope_of_ne _ hz0, slope_def_field, hh.map_zero, sub_zero, sub_zero, inv_div,
          div_eq_mul_inv]
      have hhz : h z ≠ 0 := isSchlicht_map_ne_zero hh hz hz0
      have hG_eq :
          3 * z ^ 3 *
              ((1 / 3 : ℂ) * z⁻¹ ^ 3 - ω 1 1 * (h z)⁻¹ - (1 / 3 : ℂ) * (h z)⁻¹ ^ 3) =
            G z := by
        dsimp [G]
        rw [← hqz]
        field_simp [hz0, hhz]
      rw [hG_eq] at hrow
      refine (hasSum_nat_add_iff' 3).mp ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, b,
        show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
        ite_true, zero_mul, add_zero, sub_zero]
      refine hrow.congr_fun fun k ↦ ?_
      have hge : ¬ k + 3 < 3 := by omega
      simp only [ite_eq_right_iff.mpr (fun h1 ↦ False.elim (hge h1)), Nat.add_sub_cancel,
        pow_add]
      ring
  rw [coeff_taylorPS_eq_taylorCoeffZero]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum m

private lemma lebedev_algebraic_relations {f : ℂ → ℂ} (hf : IsSchlicht f) :
    let ω := grunskyCoeff (oddSqrtLift f)
    let a := taylorCoeffZero f
    (3 * ω 1 5 - 3 * ω 1 1 * ω 1 3 + ω 1 1 ^ 3 - 3 * ω 3 3 = 0) ∧
    (ω 1 7 - ω 3 5 - ω 1 1 * ω 3 3 - ω 1 3 ^ 2 + (1 / 3 : ℂ) * ω 1 1 ^ 4 = 0) ∧
    (a 2 = 2 * ω 1 1) ∧
    (a 3 = 2 * ω 1 3 + 3 * ω 1 1 ^ 2) ∧
    (a 4 = 2 * ω 3 3 + 8 * ω 1 1 * ω 1 3 + (10 / 3 : ℂ) * ω 1 1 ^ 3) ∧
    (a 5 = 2 * ω 3 5 + 8 * ω 1 1 * ω 3 3 + 5 * ω 1 3 ^ 2 +
      18 * ω 1 1 ^ 2 * ω 1 3 + (7 / 3 : ℂ) * ω 1 1 ^ 4) := by
  intro ω a
  let h := oddSqrtLift f
  have hh : IsSchlicht h := hf.isSchlicht_oddSqrtLift
  have hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z := fun z hz ↦ hf.oddSqrtLift_neg hz
  let q : ℂ → ℂ := fun z ↦ (dslope h 0 z)⁻¹
  let D : ℂ → ℂ := fun z ↦ dslope f 0 (z ^ 2)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_an : AnalyticAt ℂ q 0 := analyticOnNhd_inv_dslope_zero hh 0 h0
  have hD_an : AnalyticAt ℂ D 0 :=
    (analyticOnNhd_dslope_zero hf 0 h0).comp_of_eq (analyticAt_id.pow 2) (by simp)
  let Q : PowerSeries ℂ := taylorPS q
  let PD : PowerSeries ℂ := taylorPS D
  have hq_coeffs := coeff_taylorPS_inv_dslope_zero hh
  have hω_odd : ∀ k : ℕ, grunskyCoeff h 1 (2 * k) = 0 := fun k ↦
    grunskyCoeff_eq_zero_of_odd_add hh hodd ⟨k, by omega⟩
  have hω_eq : ∀ p q' : ℕ, grunskyCoeff h p q' = ω p q' := fun _ _ ↦ rfl
  have hcQ0 : PowerSeries.coeff 0 Q = 1 := hq_coeffs.1
  have hcQ1 : PowerSeries.coeff 1 Q = 0 := by rw [hq_coeffs.2 0, hω_odd 0, neg_zero]
  have hcQ2 : PowerSeries.coeff 2 Q = -ω 1 1 := by rw [hq_coeffs.2 1, hω_eq]
  have hcQ3 : PowerSeries.coeff 3 Q = 0 := by rw [hq_coeffs.2 2, hω_odd 1, neg_zero]
  have hcQ4 : PowerSeries.coeff 4 Q = -ω 1 3 := by rw [hq_coeffs.2 3, hω_eq]
  have hcQ5 : PowerSeries.coeff 5 Q = 0 := by rw [hq_coeffs.2 4, hω_odd 2, neg_zero]
  have hcQ6 : PowerSeries.coeff 6 Q = -ω 1 5 := by rw [hq_coeffs.2 5, hω_eq]
  have hcQ7 : PowerSeries.coeff 7 Q = 0 := by rw [hq_coeffs.2 6, hω_odd 3, neg_zero]
  have hcQ8 : PowerSeries.coeff 8 Q = -ω 1 7 := by rw [hq_coeffs.2 7, hω_eq]
  have hD_c := coeff_taylorPS_dslope_sq hf
  have hcD0 : PowerSeries.coeff 0 PD = 1 := by
    rw [hD_c 0, ite_eq_left_iff.mpr (fun h1 ↦ False.elim (h1 ⟨0, rfl⟩))]
    simp [taylorCoeffZero_one, hf.deriv_zero]
  have hcD1 : PowerSeries.coeff 1 PD = 0 := by
    rw [hD_c 1]; exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega
  have hcD2 : PowerSeries.coeff 2 PD = a 2 := by
    rw [hD_c 2, ite_eq_left_iff.mpr (fun h1 ↦ False.elim (h1 ⟨1, rfl⟩))]
  have hcD3 : PowerSeries.coeff 3 PD = 0 := by
    rw [hD_c 3]; exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega
  have hcD4 : PowerSeries.coeff 4 PD = a 3 := by
    rw [hD_c 4, ite_eq_left_iff.mpr (fun h1 ↦ False.elim (h1 ⟨2, rfl⟩))]
  have hcD5 : PowerSeries.coeff 5 PD = 0 := by
    rw [hD_c 5]; exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega
  have hcD6 : PowerSeries.coeff 6 PD = a 4 := by
    rw [hD_c 6, ite_eq_left_iff.mpr (fun h1 ↦ False.elim (h1 ⟨3, rfl⟩))]
  have hcD7 : PowerSeries.coeff 7 PD = 0 := by
    rw [hD_c 7]; exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega
  have hcD8 : PowerSeries.coeff 8 PD = a 5 := by
    rw [hD_c 8, ite_eq_left_iff.mpr (fun h1 ↦ False.elim (h1 ⟨4, rfl⟩))]
  have hrow3_ps : taylorPS (fun z ↦ 1 - 3 * ω 1 1 * z ^ 2 * q z - q z ^ 3) =
      1 - PowerSeries.C (3 * ω 1 1) * PowerSeries.X ^ 2 * Q - Q ^ 3 := by
    have h1 : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ 3 * ω 1 1 * z ^ 2 * q z) 0 :=
      (analyticAt_const.mul (analyticAt_id.pow 2)).mul hq_an
    have h3 : AnalyticAt ℂ (fun z : ℂ ↦ q z ^ 3) 0 := hq_an.pow 3
    have h2a : AnalyticAt ℂ (fun z : ℂ ↦ 3 * ω 1 1 * z ^ 2) 0 :=
      analyticAt_const.mul (analyticAt_id.pow 2)
    have hs1 : taylorPS (fun z ↦ (1 - 3 * ω 1 1 * z ^ 2 * q z) - q z ^ 3) =
        taylorPS (fun z ↦ 1 - 3 * ω 1 1 * z ^ 2 * q z) - taylorPS (fun z ↦ q z ^ 3) :=
      taylorPS_sub (g₁ := fun z ↦ 1 - 3 * ω 1 1 * z ^ 2 * q z) (g₂ := fun z ↦ q z ^ 3)
        (h1.sub h2) h3
    have hs2 : taylorPS (fun z ↦ (1 : ℂ) - 3 * ω 1 1 * z ^ 2 * q z) =
        taylorPS (fun _ : ℂ ↦ (1 : ℂ)) - taylorPS (fun z ↦ 3 * ω 1 1 * z ^ 2 * q z) :=
      taylorPS_sub (g₁ := fun _ ↦ (1 : ℂ)) (g₂ := fun z ↦ 3 * ω 1 1 * z ^ 2 * q z) h1 h2
    rw [hs1, hs2, taylorPS_const, map_one, taylorPS_pow hq_an 3, taylorPS_mul h2a hq_an,
      taylorPS_mul (g₁ := fun _ : ℂ ↦ 3 * ω 1 1) (g₂ := fun z : ℂ ↦ z ^ 2)
        analyticAt_const (analyticAt_id.pow 2),
      taylorPS_const, taylorPS_pow (g := fun z : ℂ ↦ z) analyticAt_id 2, taylorPS_id]
  have hrel33_aux : PowerSeries.coeff 6
      (1 - PowerSeries.C (3 * ω 1 1) * PowerSeries.X ^ 2 * Q - Q ^ 3) = 3 * ω 3 3 := by
    rw [← hrow3_ps, coeff_taylorPS_row3_oddSqrtLift hf 6]
    simp [ω]
  have hrel35_aux : PowerSeries.coeff 8
      (1 - PowerSeries.C (3 * ω 1 1) * PowerSeries.X ^ 2 * Q - Q ^ 3) = 3 * ω 3 5 := by
    rw [← hrow3_ps, coeff_taylorPS_row3_oddSqrtLift hf 8]
    simp [ω]
  have hc_x2_mul : ∀ (m : ℕ) (S : PowerSeries ℂ),
      PowerSeries.coeff (m + 2) (PowerSeries.C (3 * ω 1 1) * PowerSeries.X ^ 2 * S) =
        3 * ω 1 1 * PowerSeries.coeff m S := by
    intro m S
    rw [mul_assoc, mul_comm (PowerSeries.X ^ 2) S, ← mul_assoc, PowerSeries.coeff_mul_X_pow,
      PowerSeries.coeff_C_mul]
  have hQ2_c : ∀ k ≤ 8, PowerSeries.coeff k (Q ^ 2) =
      if k = 0 then 1
      else if k = 2 then -2 * ω 1 1
      else if k = 4 then ω 1 1 ^ 2 - 2 * ω 1 3
      else if k = 6 then 2 * ω 1 1 * ω 1 3 - 2 * ω 1 5
      else if k = 8 then ω 1 3 ^ 2 + 2 * ω 1 1 * ω 1 5 - 2 * ω 1 7
      else 0 := by
    intro k hk
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    interval_cases k <;>
      simp [Finset.sum_range_succ, hcQ0, hcQ1, hcQ2, hcQ3, hcQ4, hcQ5, hcQ6, hcQ7, hcQ8] <;>
      ring
  have hcQ2_0 : PowerSeries.coeff 0 (Q ^ 2) = 1 := by simpa using hQ2_c 0 (by omega)
  have hcQ2_1 : PowerSeries.coeff 1 (Q ^ 2) = 0 := by simpa using hQ2_c 1 (by omega)
  have hcQ2_2 : PowerSeries.coeff 2 (Q ^ 2) = -2 * ω 1 1 := by simpa using hQ2_c 2 (by omega)
  have hcQ2_3 : PowerSeries.coeff 3 (Q ^ 2) = 0 := by simpa using hQ2_c 3 (by omega)
  have hcQ2_4 : PowerSeries.coeff 4 (Q ^ 2) = ω 1 1 ^ 2 - 2 * ω 1 3 := by
    simpa using hQ2_c 4 (by omega)
  have hcQ2_5 : PowerSeries.coeff 5 (Q ^ 2) = 0 := by simpa using hQ2_c 5 (by omega)
  have hcQ2_6 : PowerSeries.coeff 6 (Q ^ 2) = 2 * ω 1 1 * ω 1 3 - 2 * ω 1 5 := by
    simpa using hQ2_c 6 (by omega)
  have hcQ2_7 : PowerSeries.coeff 7 (Q ^ 2) = 0 := by simpa using hQ2_c 7 (by omega)
  have hcQ2_8 : PowerSeries.coeff 8 (Q ^ 2) = ω 1 3 ^ 2 + 2 * ω 1 1 * ω 1 5 - 2 * ω 1 7 := by
    simpa using hQ2_c 8 (by omega)
  have hQ3_6 : PowerSeries.coeff 6 (Q ^ 3) =
      -3 * ω 1 5 + 6 * ω 1 1 * ω 1 3 - ω 1 1 ^ 3 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hcQ2_0, hcQ2_1, hcQ2_2, hcQ2_3, hcQ2_4, hcQ2_5, hcQ2_6]
    simp [hcQ0, hcQ1, hcQ2, hcQ3, hcQ4, hcQ5, hcQ6]
    ring
  have hQ3_8 : PowerSeries.coeff 8 (Q ^ 3) =
      -3 * ω 1 7 + 6 * ω 1 1 * ω 1 5 + 3 * ω 1 3 ^ 2 - 3 * ω 1 1 ^ 2 * ω 1 3 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hcQ2_0, hcQ2_1, hcQ2_2, hcQ2_3, hcQ2_4, hcQ2_5, hcQ2_6, hcQ2_7, hcQ2_8]
    simp [hcQ0, hcQ1, hcQ2, hcQ3, hcQ4, hcQ5, hcQ6, hcQ7, hcQ8]
    ring
  rw [map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub,
    hc_x2_mul 4 Q, hcQ4, hQ3_6] at hrel33_aux
  rw [map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub,
    hc_x2_mul 6 Q, hcQ6, hQ3_8] at hrel35_aux
  have hrel33 : 3 * ω 1 5 - 3 * ω 1 1 * ω 1 3 + ω 1 1 ^ 3 - 3 * ω 3 3 = 0 := by
    linear_combination hrel33_aux
  have hrel35 : ω 1 7 - ω 3 5 - ω 1 1 * ω 3 3 - ω 1 3 ^ 2 + (1 / 3 : ℂ) * ω 1 1 ^ 4 = 0 := by
    linear_combination (hrel35_aux + ω 1 1 * hrel33) / 3
  have hsq_id : (fun z : ℂ ↦ q z ^ 2 * D z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hq_sq : dslope h 0 z ^ 2 = D z := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [D, dslope_same, hh.deriv_zero, hf.deriv_zero]
      · have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
        dsimp [D]
        rw [dslope_of_ne _ hz0, dslope_of_ne _ hz2_ne, slope_def_field, slope_def_field,
          hh.map_zero, hf.map_zero, sub_zero, sub_zero, div_pow, hf.oddSqrtLift_sq hz]
        ring
    have hne : dslope h 0 z ≠ 0 := dslope_ne_zero_of_isSchlicht hh hz h0
    dsimp [q]
    rw [← hq_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hne)]
  have hQ2D : Q ^ 2 * PD = 1 := by
    dsimp only [Q, PD]
    rw [← taylorPS_pow hq_an 2,
      ← taylorPS_mul (g₁ := fun z ↦ q z ^ 2) (g₂ := D) (hq_an.pow 2) hD_an,
      taylorPS_congr_nhds hsq_id, taylorPS_const, map_one]
  have hc2 := congrArg (PowerSeries.coeff 2) hQ2D
  have hc4 := congrArg (PowerSeries.coeff 4) hQ2D
  have hc6 := congrArg (PowerSeries.coeff 6) hQ2D
  have hc8 := congrArg (PowerSeries.coeff 8) hQ2D
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)] at hc2 hc4 hc6 hc8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceSub] at hc2 hc4 hc6 hc8
  rw [hcQ2_0, hcQ2_1, hcQ2_2, hcD0, hcD1, hcD2] at hc2
  rw [hcQ2_0, hcQ2_1, hcQ2_2, hcQ2_3, hcQ2_4, hcD0, hcD1, hcD2, hcD3, hcD4] at hc4
  rw [hcQ2_0, hcQ2_1, hcQ2_2, hcQ2_3, hcQ2_4, hcQ2_5, hcQ2_6,
    hcD0, hcD1, hcD2, hcD3, hcD4, hcD5, hcD6] at hc6
  rw [hcQ2_0, hcQ2_1, hcQ2_2, hcQ2_3, hcQ2_4, hcQ2_5, hcQ2_6, hcQ2_7, hcQ2_8,
    hcD0, hcD1, hcD2, hcD3, hcD4, hcD5, hcD6, hcD7, hcD8] at hc8
  have ha2 : a 2 = 2 * ω 1 1 := by linear_combination hc2
  have ha3 : a 3 = 2 * ω 1 3 + 3 * ω 1 1 ^ 2 := by
    linear_combination hc4 + 2 * ω 1 1 * ha2
  have ha4 : a 4 = 2 * ω 3 3 + 8 * ω 1 1 * ω 1 3 + (10 / 3 : ℂ) * ω 1 1 ^ 3 := by
    linear_combination
      hc6 + 2 * ω 1 1 * ha3 - (ω 1 1 ^ 2 - 2 * ω 1 3) * ha2 + (2 / 3 : ℂ) * hrel33
  have ha5 : a 5 = 2 * ω 3 5 + 8 * ω 1 1 * ω 3 3 + 5 * ω 1 3 ^ 2 +
      18 * ω 1 1 ^ 2 * ω 1 3 + (7 / 3 : ℂ) * ω 1 1 ^ 4 := by
    linear_combination hc8 + 2 * ω 1 1 * ha4 - (ω 1 1 ^ 2 - 2 * ω 1 3) * ha3 -
      (2 * ω 1 1 * ω 1 3 - 2 * ω 1 5) * ha2 + (2 : ℂ) * hrel35 +
      (2 / 3 : ℂ) * ω 1 1 * hrel33
  exact ⟨hrel33, hrel35, ha2, ha3, ha4, ha5⟩

/-- Lebedev's relation for $a_2$: for $f \in \mathcal{S}$ and $h = \mathrm{oddSqrtLift}\, f$,
$a_2(f) = 2\,\omega_{1,1}(h)$. -/
theorem taylorCoeffZero_two_eq_grunsky_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 2 = 2 * grunskyCoeff (oddSqrtLift f) 1 1 :=
  (lebedev_algebraic_relations hf).2.2.1

/-- Lebedev's relation for $a_3$: for $f \in \mathcal{S}$ and $h = \mathrm{oddSqrtLift}\, f$,
$a_3(f) = 2\,\omega_{1,3}(h) + 3\,\omega_{1,1}(h)^2$. -/
theorem taylorCoeffZero_three_eq_grunsky_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 3 =
      2 * grunskyCoeff (oddSqrtLift f) 1 3 + 3 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 :=
  (lebedev_algebraic_relations hf).2.2.2.1

/-- Lebedev's relation for $a_4$: for $f \in \mathcal{S}$ and $h = \mathrm{oddSqrtLift}\, f$,
$a_4(f) = 2\,\omega_{3,3}(h) + 8\,\omega_{1,1}(h)\,\omega_{1,3}(h) +
\frac{10}{3}\,\omega_{1,1}(h)^3$. -/
theorem taylorCoeffZero_four_eq_grunsky_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 4 =
      2 * grunskyCoeff (oddSqrtLift f) 3 3 +
        8 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 3 +
        (10 / 3 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 :=
  (lebedev_algebraic_relations hf).2.2.2.2.1

/-- Lebedev's relation for $a_5$: for $f \in \mathcal{S}$ and $h = \mathrm{oddSqrtLift}\, f$,
$a_5(f) = 2\,\omega_{3,5}(h) + 8\,\omega_{1,1}(h)\,\omega_{3,3}(h) + 5\,\omega_{1,3}(h)^2 +
18\,\omega_{1,1}(h)^2\,\omega_{1,3}(h) + \frac{7}{3}\,\omega_{1,1}(h)^4$. -/
theorem taylorCoeffZero_five_eq_grunsky_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 5 =
      2 * grunskyCoeff (oddSqrtLift f) 3 5 +
        8 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 3 3 +
        5 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 +
        18 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 * grunskyCoeff (oddSqrtLift f) 1 3 +
        (7 / 3 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4 :=
  (lebedev_algebraic_relations hf).2.2.2.2.2

/-- Lebedev's fifth polynomial relation for $h = \mathrm{oddSqrtLift}\, f$:
$3\,\omega_{1,5}(h) - 3\,\omega_{1,1}(h)\,\omega_{1,3}(h) + \omega_{1,1}(h)^3 -
3\,\omega_{3,3}(h) = 0$. -/
theorem grunsky_oddSqrtLift_rel_three_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    3 * grunskyCoeff (oddSqrtLift f) 1 5 -
        3 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 3 +
        grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 - 3 * grunskyCoeff (oddSqrtLift f) 3 3 = 0 :=
  (lebedev_algebraic_relations hf).1

/-- Lebedev's sixth polynomial relation for $h = \mathrm{oddSqrtLift}\, f$:
$\omega_{1,7}(h) - \omega_{3,5}(h) - \omega_{1,1}(h)\,\omega_{3,3}(h) - \omega_{1,3}(h)^2 +
\frac{1}{3}\,\omega_{1,1}(h)^4 = 0$. -/
theorem grunsky_oddSqrtLift_rel_three_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    grunskyCoeff (oddSqrtLift f) 1 7 - grunskyCoeff (oddSqrtLift f) 3 5 -
        grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 3 3 -
        grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 +
        (1 / 3 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4 = 0 :=
  (lebedev_algebraic_relations hf).2.1

/-- Solved form of Lebedev's $(3, 3)$ relation:
$\omega_{3,3}(h) = \omega_{1,5}(h) - \omega_{1,1}(h)\,\omega_{1,3}(h) +
\frac{1}{3}\,\omega_{1,1}(h)^3$. -/
theorem grunskyCoeff_three_three_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    grunskyCoeff (oddSqrtLift f) 3 3 =
      grunskyCoeff (oddSqrtLift f) 1 5 -
        grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 3 +
        (1 / 3 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 := by
  linear_combination -(grunsky_oddSqrtLift_rel_three_three hf) / 3

/-- Solved form of Lebedev's $(3, 5)$ relation:
$\omega_{3,5}(h) = \omega_{1,7}(h) - \omega_{1,1}(h)\,\omega_{3,3}(h) - \omega_{1,3}(h)^2 +
\frac{1}{3}\,\omega_{1,1}(h)^4$. -/
theorem grunskyCoeff_three_five_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    grunskyCoeff (oddSqrtLift f) 3 5 =
      grunskyCoeff (oddSqrtLift f) 1 7 -
        grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 3 3 -
        grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 +
        (1 / 3 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4 := by
  linear_combination -(grunsky_oddSqrtLift_rel_three_five hf)

end Complex
