module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PeriodicPoincare

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lotka–Volterra Predator–Prey Dynamics: Positive Orthant, First Integral, and Periodicity

Autonomous Lotka–Volterra predator–prey dynamics on the open positive planar orthant
`ODE.posOrthant2D ⊆ EuclideanSpace ℝ (Fin 2)` for equilibrium parameters `0 < xBar` and
`0 < yBar`:

$$\dot{x}_0 = x_0 (x_1 - \bar{y}), \qquad \dot{x}_1 = x_1 (\bar{x} - x_0).$$

1. **Positive orthant and smooth vector field**: `ODE.posOrthant2D` (`_def`, `_iff`, openness),
   `ODE.lotkaVolterraField` (`_def`, `_apply`, `_zero`, `_one`), unique interior equilibrium
   characterization `ODE.lotkaVolterraField_eq_zero_iff`, global `C^∞` smoothness
   (`ODE.contDiff_lotkaVolterraField`), and local Lipschitz continuity
   (`ODE.locallyLipschitz_lotkaVolterraField`, `ODE.locallyLipschitzOn_lotkaVolterraField`).
2. **Conserved Lotka–Volterra energy and compact sublevel trapping**: `ODE.lotkaVolterraEnergy`
   (`_def`, `_apply`), nonnegativity (`ODE.lotkaVolterraEnergy_nonneg`), equilibrium zero
   characterization (`ODE.lotkaVolterraEnergy_eq_zero_iff`), continuity on `ODE.posOrthant2D`
   (`ODE.continuousOn_lotkaVolterraEnergy`), explicit positive lower and upper coordinate bounds
   (`ODE.exists_coord_bounds_lotkaVolterraSublevel`), closedness and compactness of energy
   sublevels (`ODE.isClosed_lotkaVolterraSublevel`, `ODE.isCompact_lotkaVolterraSublevel`), and
   exact conservation along local and global forward ODE solutions
   (`ODE.lotkaVolterraEnergy_comp_const_of_isLocalForwardODESol`,
   `ODE.lotkaVolterraEnergy_comp_const_of_isGlobalForwardODESol`).
3. **Global forward existence and uniqueness**: `ODE.existsUnique_globalForwardODESol_lotkaVolterra`
   via the Lyapunov sublevel theorem `ODE.exists_globalForwardODESol_of_lyapunov_sublevel`.
4. **Exact global periodicity**: `ODE.exists_pos_periodic_lotkaVolterra` constructs a global
   `T_per`-periodic ODE solution (`ODE.IsNonautPeriodicODESol`) for every positive initial state
   `x₀ ∈ ODE.posOrthant2D` — constant at the equilibrium `(xBar, yBar)` and non-constant away
   from equilibrium via log-polar winding angle, uniform angular-velocity lower bound on the compact
   energy level set, intermediate-value return time, strict monotonicity of the radial log-energy,
   and periodic gluing (`ODE.exists_isNonautPeriodicODESol_of_eq_endpoint`).
5. **Witnesses**: constant equilibrium orbit at `(1, 1)`, non-constant periodic orbit at
   `(9 / 4, 17 / 4)`, and unbounded boundary escape outside `ODE.posOrthant2D` at `(0, 2)`.

## Main declarations

* `ODE.posOrthant2D`, `ODE.posOrthant2D_def`, `ODE.mem_posOrthant2D_iff`,
  `ODE.isOpen_posOrthant2D`.
* `ODE.lotkaVolterraField`, `ODE.lotkaVolterraField_def`, `ODE.lotkaVolterraField_apply`,
  `ODE.lotkaVolterraField_zero`, `ODE.lotkaVolterraField_one`,
  `ODE.lotkaVolterraField_eq_zero_iff`, `ODE.contDiff_lotkaVolterraField`,
  `ODE.locallyLipschitz_lotkaVolterraField`, `ODE.locallyLipschitzOn_lotkaVolterraField`.
* `ODE.lotkaVolterraEnergy`, `ODE.lotkaVolterraEnergy_def`, `ODE.lotkaVolterraEnergy_apply`,
  `ODE.lotkaVolterraEnergy_nonneg`, `ODE.lotkaVolterraEnergy_eq_zero_iff`,
  `ODE.continuousOn_lotkaVolterraEnergy`, `ODE.exists_coord_bounds_lotkaVolterraSublevel`,
  `ODE.isClosed_lotkaVolterraSublevel`, `ODE.isCompact_lotkaVolterraSublevel`,
  `ODE.lotkaVolterraEnergy_comp_const_of_isLocalForwardODESol`,
  `ODE.lotkaVolterraEnergy_comp_const_of_isGlobalForwardODESol`.
* `ODE.existsUnique_globalForwardODESol_lotkaVolterra`.
* `ODE.exists_pos_periodic_lotkaVolterra`.
* `ODE.exists_const_periodic_lotkaVolterra_witness`,
  `ODE.exists_nonconst_periodic_lotkaVolterra_witness`,
  `ODE.exists_unbounded_boundary_lotkaVolterra_witness`.

## References

* P. -Y. Bouchet, C. Audet, L. Bourdin, *A derivative-free approach to optimal control problems
  with piecewise constant Mayer cost function*, arXiv:2112.00413 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ## Private Calculus and Inequality Helpers -/

private lemma constOn_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = f a := by
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf_cont
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hf_deriv t ht).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hanti_neg : AntitoneOn (fun t ↦ -f t) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf_cont.neg
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        simpa only [neg_zero] using (hf_deriv t ht).fun_neg.hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  intro t ht
  have hle : f t ≤ f a := hanti ⟨le_rfl, hab⟩ ht ht.1
  have hge : -f t ≤ -f a := hanti_neg ⟨le_rfl, hab⟩ ht ht.1
  linarith

private lemma constOn_Icc_complex_of_hasDerivAt_zero {w : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hw_cont : ContinuousOn w (Icc a b)) (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w 0 t) :
    ∀ t ∈ Icc a b, w t = w a := by
  have hre : ∀ t ∈ Icc a b, (w t).re = (w a).re :=
    constOn_Icc_of_hasDerivAt_zero hab (Complex.continuous_re.comp_continuousOn hw_cont)
      fun t ht ↦ by
        simpa [Function.comp_def] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hw_deriv t ht)
  have him : ∀ t ∈ Icc a b, (w t).im = (w a).im :=
    constOn_Icc_of_hasDerivAt_zero hab (Complex.continuous_im.comp_continuousOn hw_cont)
      fun t ht ↦ by
        simpa [Function.comp_def] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hw_deriv t ht)
  intro t ht
  exact Complex.ext (hre t ht) (him t ht)

private lemma single_log_sub_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma single_log_sub_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u - 1 - Real.log u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos hu hne]

private lemma log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, div_self hb.ne', Real.log_one]⟩
  have hdiv : a / b = 1 :=
    (Real.log_eq_zero.mp h).elim (fun h0 ↦ False.elim ((div_pos ha hb).ne' h0))
      (fun h1 ↦ h1.elim id (fun hneg ↦ False.elim (by linarith [div_pos ha hb])))
  exact (div_eq_one_iff_eq hb.ne').mp hdiv

private lemma single_log_sub_bounds {u M : ℝ} (hu : 0 < u) (hle : u - 1 - Real.log u ≤ M) :
    Real.exp (-(M + 1)) ≤ u ∧ u ≤ 2 * (M + 1) := by
  have hlow_log : -(M + 1) ≤ Real.log u := by linarith
  have hlow : Real.exp (-(M + 1)) ≤ u :=
    (Real.exp_le_exp.mpr hlow_log).trans_eq (Real.exp_log hu)
  have hlog_half : Real.log u ≤ u / 2 := by
    have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hu)
    have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
    have h3 : Real.log u = Real.log (u / 2) + Real.log 2 := by
      rw [← Real.log_mul (half_pos hu).ne' two_ne_zero, div_mul_cancel₀ u two_ne_zero]
    linarith
  exact ⟨hlow, by linarith⟩

private lemma mul_exp_sub_one_nonneg (u : ℝ) : 0 ≤ u * (Real.exp u - 1) := by
  rcases le_total 0 u with hu | hu
  · exact mul_nonneg hu (sub_nonneg.mpr (Real.one_le_exp hu))
  · exact mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu))

private lemma mul_exp_sub_one_pos {u : ℝ} (hu : u ≠ 0) : 0 < u * (Real.exp u - 1) := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact mul_pos_of_neg_of_neg hlt (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt))
  · exact mul_pos hgt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))

private lemma coord_hasDerivAt_of_hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ x s i) (v i) t := by
  simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hx

/-! ## 1. Positive Planar Orthant -/

section PosOrthant

/-- The open positive quadrant `{(x, y) ∈ ℝ² | 0 < x ∧ 0 < y}` in `EuclideanSpace ℝ (Fin 2)`. -/
def posOrthant2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ 0 < p 1}

/-- Defining equality for `ODE.posOrthant2D`. -/
theorem posOrthant2D_def :
    posOrthant2D = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1} := rfl

/-- Membership characterization for `ODE.posOrthant2D`. -/
@[simp, grind =]
theorem mem_posOrthant2D_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ posOrthant2D ↔ 0 < p 0 ∧ 0 < p 1 := Iff.rfl

/-- `ODE.posOrthant2D` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_posOrthant2D : IsOpen posOrthant2D :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)

end PosOrthant

/-! ## 2. Lotka–Volterra Vector Field and Regularity -/

section VectorField

/-- The planar autonomous Lotka–Volterra predator–prey vector field
`v(p) = (p₀ * (p₁ - yBar), p₁ * (xBar - p₀))` centered at `(xBar, yBar)`. -/
def lotkaVolterraField (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0 * (p 1 - yBar), p 1 * (xBar - p 0)]

/-- Defining equality for `ODE.lotkaVolterraField`. -/
theorem lotkaVolterraField_def (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraField xBar yBar p =
      WithLp.toLp 2 ![p 0 * (p 1 - yBar), p 1 * (xBar - p 0)] := rfl

/-- Coordinatewise evaluation of `ODE.lotkaVolterraField`. -/
@[simp, grind =]
theorem lotkaVolterraField_apply (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    lotkaVolterraField xBar yBar p i = ![p 0 * (p 1 - yBar), p 1 * (xBar - p 0)] i := rfl

/-- Zeroth coordinate of `ODE.lotkaVolterraField`. -/
theorem lotkaVolterraField_zero (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraField xBar yBar p 0 = p 0 * (p 1 - yBar) := rfl

/-- First coordinate of `ODE.lotkaVolterraField`. -/
theorem lotkaVolterraField_one (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraField xBar yBar p 1 = p 1 * (xBar - p 0) := rfl

/-- Inside `ODE.posOrthant2D`, the unique equilibrium of `ODE.lotkaVolterraField xBar yBar` is
`WithLp.toLp 2 ![xBar, yBar]`. -/
theorem lotkaVolterraField_eq_zero_iff {xBar yBar : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ posOrthant2D) :
    lotkaVolterraField xBar yBar p = 0 ↔ p = WithLp.toLp 2 ![xBar, yBar] := by
  rw [mem_posOrthant2D_iff] at hp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : lotkaVolterraField xBar yBar p 0 = 0 := by rw [h]; rfl
    have h1 : lotkaVolterraField xBar yBar p 1 = 0 := by rw [h]; rfl
    rw [lotkaVolterraField_zero, mul_eq_zero] at h0
    rw [lotkaVolterraField_one, mul_eq_zero] at h1
    have hp1 : p 1 = yBar := sub_eq_zero.mp (h0.resolve_left hp.1.ne')
    have hp0 : p 0 = xBar := (sub_eq_zero.mp (h1.resolve_left hp.2.ne')).symm
    ext i; fin_cases i <;> simp [hp0, hp1]
  · subst h; ext i; fin_cases i <;> simp

/-- `ODE.lotkaVolterraField xBar yBar` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_lotkaVolterraField (xBar yBar : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (lotkaVolterraField xBar yBar) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have heq : lotkaVolterraField xBar yBar =
      fun p ↦ e ![p 0 * (p 1 - yBar), p 1 * (xBar - p 0)] := rfl
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hc0 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hc1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  fin_cases i
  · exact hc0.mul (hc1.sub contDiff_const)
  · exact hc1.mul (contDiff_const.sub hc0)

/-- `ODE.lotkaVolterraField xBar yBar` is locally Lipschitz everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitz_lotkaVolterraField (xBar yBar : ℝ) :
    LocallyLipschitz (lotkaVolterraField xBar yBar) :=
  ((contDiff_lotkaVolterraField xBar yBar).of_le (by simp)).locallyLipschitz

/-- `ODE.lotkaVolterraField xBar yBar` is locally Lipschitz on any subset `S` of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitzOn_lotkaVolterraField (xBar yBar : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    LocallyLipschitzOn S (lotkaVolterraField xBar yBar) :=
  (locallyLipschitz_lotkaVolterraField xBar yBar).locallyLipschitzOn

end VectorField

/-! ## 3. Lotka–Volterra Energy, Compact Sublevels, and Conservation -/

section Energy

/-- The conserved Lotka–Volterra Lyapunov energy (first integral)
`H(p) = (p₀ - xBar - xBar * log (p₀ / xBar)) + (p₁ - yBar - yBar * log (p₁ / yBar))`. -/
noncomputable def lotkaVolterraEnergy (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 - xBar - xBar * Real.log (p 0 / xBar)) + (p 1 - yBar - yBar * Real.log (p 1 / yBar))

/-- Defining equality for `ODE.lotkaVolterraEnergy`. -/
theorem lotkaVolterraEnergy_def (xBar yBar : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraEnergy xBar yBar p =
      (p 0 - xBar - xBar * Real.log (p 0 / xBar)) +
        (p 1 - yBar - yBar * Real.log (p 1 / yBar)) := rfl

/-- Evaluation of `ODE.lotkaVolterraEnergy` on `WithLp.toLp 2 ![x, y]`. -/
@[simp, grind =]
theorem lotkaVolterraEnergy_apply (xBar yBar x y : ℝ) :
    lotkaVolterraEnergy xBar yBar (WithLp.toLp 2 ![x, y]) =
      (x - xBar - xBar * Real.log (x / xBar)) + (y - yBar - yBar * Real.log (y / yBar)) := by
  simp [lotkaVolterraEnergy_def]

private lemma lotkaVolterraEnergy_split {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    (p : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraEnergy xBar yBar p =
      xBar * (p 0 / xBar - 1 - Real.log (p 0 / xBar)) +
        yBar * (p 1 / yBar - 1 - Real.log (p 1 / yBar)) := by
  rw [lotkaVolterraEnergy_def, mul_sub, mul_sub, mul_div_cancel₀ _ hxBar.ne', mul_one,
    mul_sub, mul_sub, mul_div_cancel₀ _ hyBar.ne', mul_one]

/-- For `0 < xBar` and `0 < yBar`, `ODE.lotkaVolterraEnergy xBar yBar` is nonnegative on
`ODE.posOrthant2D`. -/
theorem lotkaVolterraEnergy_nonneg {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ posOrthant2D) :
    0 ≤ lotkaVolterraEnergy xBar yBar p := by
  rw [mem_posOrthant2D_iff] at hp
  rw [lotkaVolterraEnergy_split hxBar hyBar]
  exact add_nonneg (mul_nonneg hxBar.le (single_log_sub_nonneg (div_pos hp.1 hxBar)))
    (mul_nonneg hyBar.le (single_log_sub_nonneg (div_pos hp.2 hyBar)))

/-- Inside `ODE.posOrthant2D` (`0 < xBar`, `0 < yBar`), `ODE.lotkaVolterraEnergy xBar yBar p = 0`
if and only if `p` equals the equilibrium `(xBar, yBar)`. -/
theorem lotkaVolterraEnergy_eq_zero_iff {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ posOrthant2D) :
    lotkaVolterraEnergy xBar yBar p = 0 ↔ p 0 = xBar ∧ p 1 = yBar := by
  rw [mem_posOrthant2D_iff] at hp
  rw [lotkaVolterraEnergy_split hxBar hyBar]
  have ha := mul_nonneg hxBar.le (single_log_sub_nonneg (div_pos hp.1 hxBar))
  have hb := mul_nonneg hyBar.le (single_log_sub_nonneg (div_pos hp.2 hyBar))
  rw [add_eq_zero_iff_of_nonneg ha hb, mul_eq_zero, mul_eq_zero]
  simp only [hxBar.ne', hyBar.ne', false_or,
    single_log_sub_eq_zero_iff (div_pos hp.1 hxBar),
    single_log_sub_eq_zero_iff (div_pos hp.2 hyBar),
    div_eq_one_iff_eq hxBar.ne', div_eq_one_iff_eq hyBar.ne']

/-- For `0 < xBar` and `0 < yBar`, `ODE.lotkaVolterraEnergy xBar yBar` is continuous on
`ODE.posOrthant2D`. -/
theorem continuousOn_lotkaVolterraEnergy {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar) :
    ContinuousOn (lotkaVolterraEnergy xBar yBar) posOrthant2D := by
  have hc0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) posOrthant2D :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
  have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) posOrthant2D :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
  have hlog0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / xBar))
      posOrthant2D :=
    (hc0.div_const xBar).log fun p hp ↦ (div_pos (mem_posOrthant2D_iff.mp hp).1 hxBar).ne'
  have hlog1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 1 / yBar))
      posOrthant2D :=
    (hc1.div_const yBar).log fun p hp ↦ (div_pos (mem_posOrthant2D_iff.mp hp).2 hyBar).ne'
  rw [continuousOn_congr (fun p _ ↦ lotkaVolterraEnergy_def xBar yBar p)]
  exact (((hc0.sub continuousOn_const).sub (continuousOn_const.mul hlog0)).add
    ((hc1.sub continuousOn_const).sub (continuousOn_const.mul hlog1)))

private lemma coord_bounds_of_single_term {u bar m C M : ℝ} (hu : 0 < u) (hbar : 0 < bar)
    (hm_pos : 0 < m) (hm_le : m ≤ bar) (hdiv_le : C / m ≤ M)
    (hterm : bar * (u / bar - 1 - Real.log (u / bar)) ≤ C) :
    m * Real.exp (-(M + 1)) ≤ u ∧ u ≤ bar * (2 * (M + 1)) := by
  have h0 : 0 ≤ bar * (u / bar - 1 - Real.log (u / bar)) :=
    mul_nonneg hbar.le (single_log_sub_nonneg (div_pos hu hbar))
  have hle : u / bar - 1 - Real.log (u / bar) ≤ M :=
    ((le_div_iff₀' hbar).mpr hterm).trans
      ((div_le_div_of_nonneg_left (h0.trans hterm) hm_pos hm_le).trans hdiv_le)
  obtain ⟨hlow, hup⟩ := single_log_sub_bounds (div_pos hu hbar) hle
  refine ⟨?_, ((div_le_iff₀ hbar).mp hup).trans_eq (mul_comm _ _)⟩
  calc m * Real.exp (-(M + 1))
      ≤ bar * Real.exp (-(M + 1)) := mul_le_mul_of_nonneg_right hm_le (Real.exp_pos _).le
    _ = Real.exp (-(M + 1)) * bar := mul_comm _ _
    _ ≤ u := (le_div_iff₀ hbar).mp hlow

/-- Every energy sublevel `{p ∈ ODE.posOrthant2D | ODE.lotkaVolterraEnergy xBar yBar p ≤ C}` admits
uniform positive lower and upper coordinate bounds `0 < a ≤ p i ≤ b`, keeping it strictly away
from both the coordinate axes and infinity. -/
theorem exists_coord_bounds_lotkaVolterraSublevel {xBar yBar : ℝ} (hxBar : 0 < xBar)
    (hyBar : 0 < yBar) (C : ℝ) :
    ∃ a b : ℝ, 0 < a ∧
      ∀ p ∈ posOrthant2D, lotkaVolterraEnergy xBar yBar p ≤ C →
        ∀ i : Fin 2, a ≤ p i ∧ p i ≤ b := by
  let M : ℝ := max (C / min xBar yBar) 0
  let a : ℝ := min xBar yBar * Real.exp (-(M + 1))
  let b : ℝ := max xBar yBar * (2 * (M + 1))
  have ha_pos : 0 < a := mul_pos (lt_min hxBar hyBar) (Real.exp_pos _)
  have hfac : 0 ≤ 2 * (M + 1) := mul_nonneg zero_le_two (add_nonneg (le_max_right _ _) zero_le_one)
  refine ⟨a, b, ha_pos, fun p hp hE i ↦ ?_⟩
  rw [mem_posOrthant2D_iff] at hp
  rw [lotkaVolterraEnergy_split hxBar hyBar] at hE
  have h0_nn : 0 ≤ xBar * (p 0 / xBar - 1 - Real.log (p 0 / xBar)) :=
    mul_nonneg hxBar.le (single_log_sub_nonneg (div_pos hp.1 hxBar))
  have h1_nn : 0 ≤ yBar * (p 1 / yBar - 1 - Real.log (p 1 / yBar)) :=
    mul_nonneg hyBar.le (single_log_sub_nonneg (div_pos hp.2 hyBar))
  fin_cases i
  · have ht0 : xBar * (p 0 / xBar - 1 - Real.log (p 0 / xBar)) ≤ C := by linarith only [hE, h1_nn]
    obtain ⟨hlow, hup⟩ := coord_bounds_of_single_term hp.1 hxBar (lt_min hxBar hyBar)
      (min_le_left _ _) (le_max_left _ _) ht0
    exact ⟨hlow, hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac)⟩
  · have ht1 : yBar * (p 1 / yBar - 1 - Real.log (p 1 / yBar)) ≤ C := by linarith only [hE, h0_nn]
    obtain ⟨hlow, hup⟩ := coord_bounds_of_single_term hp.2 hyBar (lt_min hxBar hyBar)
      (min_le_right _ _) (le_max_left _ _) ht1
    exact ⟨hlow, hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hfac)⟩

private lemma lotkaVolterraSublevel_eq_box_inter {xBar yBar : ℝ} (hxBar : 0 < xBar)
    (hyBar : 0 < yBar) (C : ℝ) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact B ∧ B ⊆ posOrthant2D ∧
        {p ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar p ≤ C} =
          B ∩ lotkaVolterraEnergy xBar yBar ⁻¹' Iic C := by
  obtain ⟨a, b, ha_pos, hbounds⟩ := exists_coord_bounds_lotkaVolterraSublevel hxBar hyBar C
  let toE : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := toE '' (Icc a b ×ˢ Icc a b)
  have htoE_cont : Continuous toE :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hB_comp : IsCompact B := (isCompact_Icc.prod isCompact_Icc).image htoE_cont
  have hB_sub : B ⊆ posOrthant2D := by
    rintro p ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨ha_pos.trans_le hu.1, ha_pos.trans_le hv.1⟩
  refine ⟨B, hB_comp, hB_sub, ?_⟩
  ext p
  refine ⟨fun ⟨hp, hE⟩ ↦ ⟨⟨(p 0, p 1), ⟨hbounds p hp hE 0, hbounds p hp hE 1⟩, ?_⟩, hE⟩,
    fun ⟨hpB, hE⟩ ↦ ⟨hB_sub hpB, hE⟩⟩
  ext i; fin_cases i <;> rfl

/-- For `0 < xBar`, `0 < yBar`, and any `C : ℝ`, the sublevel set
`{p ∈ ODE.posOrthant2D | ODE.lotkaVolterraEnergy xBar yBar p ≤ C}` is compact in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_lotkaVolterraSublevel {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    (C : ℝ) :
    IsCompact {p ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar p ≤ C} := by
  obtain ⟨B, hB_comp, hB_sub, hEq⟩ := lotkaVolterraSublevel_eq_box_inter hxBar hyBar C
  rw [hEq]
  exact hB_comp.of_isClosed_subset
    (((continuousOn_lotkaVolterraEnergy hxBar hyBar).mono hB_sub).preimage_isClosed_of_isClosed
      hB_comp.isClosed isClosed_Iic)
    inter_subset_left

/-- For `0 < xBar`, `0 < yBar`, and any `C : ℝ`, the sublevel set
`{p ∈ ODE.posOrthant2D | ODE.lotkaVolterraEnergy xBar yBar p ≤ C}` is closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_lotkaVolterraSublevel {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    (C : ℝ) :
    IsClosed {p ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar p ≤ C} :=
  (isCompact_lotkaVolterraSublevel hxBar hyBar C).isClosed

/-- **Exact energy conservation along local forward solutions**: for `0 < xBar` and `0 < yBar`,
`ODE.lotkaVolterraEnergy xBar yBar` is constant along every local forward solution of
`ODE.lotkaVolterraField xBar yBar` inside `ODE.posOrthant2D`. -/
theorem lotkaVolterraEnergy_comp_const_of_isLocalForwardODESol {xBar yBar : ℝ}
    (hxBar : 0 < xBar) (hyBar : 0 < yBar) {x₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsLocalForwardODESol (lotkaVolterraField xBar yBar) posOrthant2D x₀ T x) :
    ∀ t ∈ Icc 0 T, lotkaVolterraEnergy xBar yBar (x t) = lotkaVolterraEnergy xBar yBar x₀ := by
  have hcont : ContinuousOn (fun t ↦ lotkaVolterraEnergy xBar yBar (x t)) (Icc 0 T) :=
    (continuousOn_lotkaVolterraEnergy hxBar hyBar).comp hx.continuousOn fun t ht ↦ hx.mem_domain ht
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ lotkaVolterraEnergy xBar yBar (x s)) 0 t := fun t ht ↦ by
    have hx_d := hx.hasDerivAt ht
    have hmem := hx.mem_domain (Ioo_subset_Icc_self ht)
    rw [mem_posOrthant2D_iff] at hmem
    have h0 := coord_hasDerivAt_of_hasDerivAt hx_d 0
    have h1 := coord_hasDerivAt_of_hasDerivAt hx_d 1
    rw [lotkaVolterraField_zero] at h0
    rw [lotkaVolterraField_one] at h1
    have hl0 := (h0.div_const xBar).log (div_pos hmem.1 hxBar).ne'
    have hl1 := (h1.div_const yBar).log (div_pos hmem.2 hyBar).ne'
    refine (((h0.sub_const xBar).sub (hl0.const_mul xBar)).add
      ((h1.sub_const yBar).sub (hl1.const_mul yBar))).congr_deriv ?_
    field_simp [hxBar.ne', hyBar.ne', hmem.1.ne', hmem.2.ne']
    ring
  intro t ht
  simpa [hx.apply_zero] using constOn_Icc_of_hasDerivAt_zero hx.nonneg hcont hderiv t ht

/-- **Exact energy conservation along global forward solutions**: for `0 < xBar` and `0 < yBar`,
`ODE.lotkaVolterraEnergy xBar yBar` is constant on `[0, ∞)` along every global forward solution of
`ODE.lotkaVolterraField xBar yBar` inside `ODE.posOrthant2D`. -/
theorem lotkaVolterraEnergy_comp_const_of_isGlobalForwardODESol {xBar yBar : ℝ}
    (hxBar : 0 < xBar) (hyBar : 0 < yBar) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGlobalForwardODESol (lotkaVolterraField xBar yBar) posOrthant2D x₀ x) :
    ∀ t ∈ Ici 0, lotkaVolterraEnergy xBar yBar (x t) = lotkaVolterraEnergy xBar yBar x₀ :=
  fun t ht ↦ lotkaVolterraEnergy_comp_const_of_isLocalForwardODESol hxBar hyBar
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

end Energy

/-! ## 4. Global Forward Existence and Uniqueness -/

section GlobalExistence

/-- **Global forward existence and uniqueness for Lotka–Volterra**: for `0 < xBar`, `0 < yBar`,
and any positive initial state `x₀ ∈ ODE.posOrthant2D`, there exists a global forward ODE solution
`x` on `[0, ∞)` staying inside `ODE.posOrthant2D` with constant `ODE.lotkaVolterraEnergy`, and any
other global forward solution in `ODE.posOrthant2D` starting at `x₀` coincides with `x` on `[0, ∞)`.
-/
theorem existsUnique_globalForwardODESol_lotkaVolterra {xBar yBar : ℝ} (hxBar : 0 < xBar)
    (hyBar : 0 < yBar) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ posOrthant2D) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGlobalForwardODESol (lotkaVolterraField xBar yBar) posOrthant2D x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ posOrthant2D) ∧
      (∀ t ∈ Ici 0, lotkaVolterraEnergy xBar yBar (x t) = lotkaVolterraEnergy xBar yBar x₀) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsGlobalForwardODESol (lotkaVolterraField xBar yBar) posOrthant2D x₀ y →
          EqOn y x (Ici 0) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar z ≤ lotkaVolterraEnergy xBar yBar x₀}
  have hK : IsCompact K :=
    isCompact_lotkaVolterraSublevel hxBar hyBar (lotkaVolterraEnergy xBar yBar x₀)
  have hmono : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsLocalForwardODESol (lotkaVolterraField xBar yBar) posOrthant2D x₀ T x →
        AntitoneOn (lotkaVolterraEnergy xBar yBar ∘ x) (Icc 0 T) := by
    intro T _ x hx a ha b hb _
    have hca := lotkaVolterraEnergy_comp_const_of_isLocalForwardODESol hxBar hyBar hx a ha
    have hcb := lotkaVolterraEnergy_comp_const_of_isLocalForwardODESol hxBar hyBar hx b hb
    dsimp only [Function.comp_def]
    rw [hca, hcb]
  obtain ⟨x, hx, _, _, huniq⟩ := exists_globalForwardODESol_of_lyapunov_sublevel
    isOpen_posOrthant2D (locallyLipschitzOn_lotkaVolterraField xBar yBar posOrthant2D)
    hK (fun _ hz ↦ hz.1) hx₀ Subset.rfl hmono
  exact ⟨x, hx, fun t ht ↦ hx.mem_domain ht,
    lotkaVolterraEnergy_comp_const_of_isGlobalForwardODESol hxBar hyBar hx, huniq⟩

end GlobalExistence

/-! ## 5. Exact Global Periodicity -/

section Periodicity

/-- Clockwise log-polar angular speed around `(xBar, yBar)` for Lotka–Volterra dynamics on
`ODE.posOrthant2D \ {WithLp.toLp 2 ![xBar, yBar]}`. -/
noncomputable def lvAngularRate (xBar yBar : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((z 0 - xBar) * Real.log (z 0 / xBar) + (z 1 - yBar) * Real.log (z 1 / yBar)) /
    (Real.log (z 0 / xBar) ^ 2 + Real.log (z 1 / yBar) ^ 2)

/-- Defining equality for `ODE.lvAngularRate`. -/
theorem lvAngularRate_def (xBar yBar : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lvAngularRate xBar yBar z =
      ((z 0 - xBar) * Real.log (z 0 / xBar) + (z 1 - yBar) * Real.log (z 1 / yBar)) /
        (Real.log (z 0 / xBar) ^ 2 + Real.log (z 1 / yBar) ^ 2) := rfl

/-- Evaluation of `ODE.lvAngularRate` on `WithLp.toLp 2 ![x, y]`. -/
@[simp, grind =]
theorem lvAngularRate_apply (xBar yBar x y : ℝ) :
    lvAngularRate xBar yBar (WithLp.toLp 2 ![x, y]) =
      ((x - xBar) * Real.log (x / xBar) + (y - yBar) * Real.log (y / yBar)) /
        (Real.log (x / xBar) ^ 2 + Real.log (y / yBar) ^ 2) := by
  simp [lvAngularRate_def]

private lemma log_sq_add_log_sq_pos {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ posOrthant2D)
    (hzE : lotkaVolterraEnergy xBar yBar z ≠ 0) :
    0 < Real.log (z 0 / xBar) ^ 2 + Real.log (z 1 / yBar) ^ 2 := by
  rw [mem_posOrthant2D_iff] at hz
  have hne : ¬ (z 0 = xBar ∧ z 1 = yBar) := fun heq ↦
    hzE ((lotkaVolterraEnergy_eq_zero_iff hxBar hyBar hz).mpr heq)
  by_cases h0 : Real.log (z 0 / xBar) = 0
  · have hx0 : z 0 = xBar := (log_div_eq_zero_iff hz.1 hxBar).mp h0
    have hx1 : z 1 ≠ yBar := fun h1 ↦ hne ⟨hx0, h1⟩
    have h1 : Real.log (z 1 / yBar) ≠ 0 :=
      fun hl ↦ hx1 ((log_div_eq_zero_iff hz.2 hyBar).mp hl)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)

/-- **Uniform positive angular speed on positive energy level sets**: for `0 < xBar`, `0 < yBar`,
`0 < E`, and `x₀ ∈ ODE.posOrthant2D` with `ODE.lotkaVolterraEnergy xBar yBar x₀ = E`, there exists
`δ > 0` bounding `ODE.lvAngularRate xBar yBar z` below across the entire energy level set
`{z ∈ ODE.posOrthant2D | ODE.lotkaVolterraEnergy xBar yBar z = E}`. -/
theorem exists_angular_rate_lower_bound_of_energy_pos {xBar yBar E : ℝ}
    (hxBar : 0 < xBar) (hyBar : 0 < yBar) (hE_pos : 0 < E)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ posOrthant2D)
    (hx₀E : lotkaVolterraEnergy xBar yBar x₀ = E) :
    ∃ δ > (0 : ℝ), ∀ z ∈ posOrthant2D, lotkaVolterraEnergy xBar yBar z = E →
      δ ≤ lvAngularRate xBar yBar z := by
  let K_sub : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar z ≤ E}
  let K_eq : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar z = E}
  have hK_sub_comp : IsCompact K_sub := isCompact_lotkaVolterraSublevel hxBar hyBar E
  have hK_eq_eq : K_eq = K_sub ∩ lotkaVolterraEnergy xBar yBar ⁻¹' {E} := by
    ext z
    exact ⟨fun ⟨hz, hzE⟩ ↦ ⟨⟨hz, hzE.le⟩, hzE⟩, fun ⟨⟨hz, _⟩, hzE⟩ ↦ ⟨hz, hzE⟩⟩
  have hK_eq_sub : K_eq ⊆ posOrthant2D := fun _ hz ↦ hz.1
  have hK_sub_sub : K_sub ⊆ posOrthant2D := fun _ hz ↦ hz.1
  have hK_eq_closed : IsClosed K_eq := by
    rw [hK_eq_eq]
    exact ((continuousOn_lotkaVolterraEnergy hxBar hyBar).mono
      hK_sub_sub).preimage_isClosed_of_isClosed hK_sub_comp.isClosed isClosed_singleton
  have hK_eq_comp : IsCompact K_eq :=
    hK_sub_comp.of_isClosed_subset hK_eq_closed (by rw [hK_eq_eq]; exact inter_subset_left)
  have hdenom_pos : ∀ z ∈ K_eq,
      0 < Real.log (z 0 / xBar) ^ 2 + Real.log (z 1 / yBar) ^ 2 :=
    fun z ⟨hz, hzE⟩ ↦ log_sq_add_log_sq_pos hxBar hyBar hz (by linarith)
  have hcont : ContinuousOn (lvAngularRate xBar yBar) K_eq := by
    have hc0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) K_eq :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
    have hc1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) K_eq :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
    have hl0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (z 0 / xBar)) K_eq :=
      (hc0.div_const xBar).log fun z hz ↦ (div_pos (hK_eq_sub hz).1 hxBar).ne'
    have hl1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (z 1 / yBar)) K_eq :=
      (hc1.div_const yBar).log fun z hz ↦ (div_pos (hK_eq_sub hz).2 hyBar).ne'
    exact (((hc0.sub continuousOn_const).mul hl0).add
      ((hc1.sub continuousOn_const).mul hl1)).div
      ((hl0.pow 2).add (hl1.pow 2)) fun z hz ↦ (hdenom_pos z hz).ne'
  obtain ⟨z_min, hz_min_mem, hmin⟩ := hK_eq_comp.exists_isMinOn ⟨x₀, hx₀, hx₀E⟩ hcont
  have hrate_pos : 0 < lvAngularRate xBar yBar z_min := by
    have hden := hdenom_pos z_min hz_min_mem
    have hz_pos := hz_min_mem.1
    rw [mem_posOrthant2D_iff] at hz_pos
    have hnum_eq : (z_min 0 - xBar) * Real.log (z_min 0 / xBar) +
          (z_min 1 - yBar) * Real.log (z_min 1 / yBar) =
        xBar * (Real.log (z_min 0 / xBar) * (Real.exp (Real.log (z_min 0 / xBar)) - 1)) +
          yBar * (Real.log (z_min 1 / yBar) * (Real.exp (Real.log (z_min 1 / yBar)) - 1)) := by
      rw [Real.exp_log (div_pos hz_pos.1 hxBar), Real.exp_log (div_pos hz_pos.2 hyBar),
        show z_min 0 - xBar = xBar * (z_min 0 / xBar - 1) by
          rw [mul_sub, mul_div_cancel₀ _ hxBar.ne', mul_one],
        show z_min 1 - yBar = yBar * (z_min 1 / yBar - 1) by
          rw [mul_sub, mul_div_cancel₀ _ hyBar.ne', mul_one]]
      ring
    have hnum_pos : 0 < (z_min 0 - xBar) * Real.log (z_min 0 / xBar) +
        (z_min 1 - yBar) * Real.log (z_min 1 / yBar) := by
      rw [hnum_eq]
      have hne : ¬ (z_min 0 = xBar ∧ z_min 1 = yBar) := fun heq ↦ by
        have h0 := (lotkaVolterraEnergy_eq_zero_iff hxBar hyBar hz_pos).mpr heq
        linarith [hz_min_mem.2]
      by_cases h0 : z_min 0 = xBar
      · have h1 : z_min 1 ≠ yBar := fun h1 ↦ hne ⟨h0, h1⟩
        exact add_pos_of_nonneg_of_pos (mul_nonneg hxBar.le (mul_exp_sub_one_nonneg _))
          (mul_pos hyBar (mul_exp_sub_one_pos
            fun hl ↦ h1 ((log_div_eq_zero_iff hz_pos.2 hyBar).mp hl)))
      · exact add_pos_of_pos_of_nonneg
          (mul_pos hxBar (mul_exp_sub_one_pos
            fun hl ↦ h0 ((log_div_eq_zero_iff hz_pos.1 hxBar).mp hl)))
          (mul_nonneg hyBar.le (mul_exp_sub_one_nonneg _))
    exact div_pos hnum_pos hden
  exact ⟨lvAngularRate xBar yBar z_min, hrate_pos, fun z hz hzE ↦ hmin ⟨hz, hzE⟩⟩

private lemma unit_log_vec_eq_mul_exp {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGlobalForwardODESol (lotkaVolterraField xBar yBar) posOrthant2D x₀ x)
    (hr_pos : ∀ t ≥ 0,
      0 < Real.log (x t 0 / xBar) ^ 2 + Real.log (x t 1 / yBar) ^ 2) :
    let p : ℝ → ℝ := fun t ↦ Real.log (x t 0 / xBar)
    let q : ℝ → ℝ := fun t ↦ Real.log (x t 1 / yBar)
    let dθ : ℝ → ℝ := fun t ↦ -lvAngularRate xBar yBar (x t)
    let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, dθ s
    let u : ℝ → ℂ := fun t ↦
      ((p t : ℂ) + (q t : ℂ) * Complex.I) / (Real.sqrt (p t ^ 2 + q t ^ 2) : ℂ)
    ContinuousOn dθ (Ici 0) ∧ ContinuousOn θ (Ici 0) ∧
    (∀ t > 0, HasDerivAt θ (dθ t) t) ∧
    ∀ t ≥ 0, u t = u 0 * Complex.exp (Complex.I * (θ t : ℂ)) := by
  intro p q dθ θ u
  have hx0_cont : ContinuousOn (fun t ↦ x t 0) (Ici 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hx.continuousOn
  have hx1_cont : ContinuousOn (fun t ↦ x t 1) (Ici 0) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hx.continuousOn
  have hp_cont : ContinuousOn p (Ici 0) :=
    (hx0_cont.div_const xBar).log fun t ht ↦ (div_pos (hx.mem_domain ht).1 hxBar).ne'
  have hq_cont : ContinuousOn q (Ici 0) :=
    (hx1_cont.div_const yBar).log fun t ht ↦ (div_pos (hx.mem_domain ht).2 hyBar).ne'
  have hdθ_cont : ContinuousOn dθ (Ici 0) :=
    ((((hx0_cont.sub continuousOn_const).mul hp_cont).add
      ((hx1_cont.sub continuousOn_const).mul hq_cont)).div
      ((hp_cont.pow 2).add (hq_cont.pow 2)) fun t ht ↦ (hr_pos t ht).ne').neg
  have hθ_int : ∀ T ≥ 0, IntervalIntegrable dθ MeasureTheory.volume 0 T := fun T hT ↦
    (hdθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hθ_cont : ContinuousOn θ (Ici 0) := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    have hcont_Icc : ContinuousOn θ (Icc 0 (t + 1)) := by
      simpa only [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] using
        intervalIntegral.continuousOn_primitive_interval' (hθ_int (t + 1) (by linarith))
          left_mem_uIcc
    exact (hcont_Icc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
  have hθ_deriv : ∀ t > 0, HasDerivAt θ (dθ t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right (hθ_int t ht.le)
      ((hdθ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hdθ_cont.continuousAt (Ici_mem_nhds ht))
  have hr_cont : ContinuousOn (fun t ↦ Real.sqrt (p t ^ 2 + q t ^ 2)) (Ici 0) :=
    ((hp_cont.pow 2).add (hq_cont.pow 2)).sqrt
  have hu_cont : ContinuousOn u (Ici 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn hp_cont).add
      ((Complex.continuous_ofReal.comp_continuousOn hq_cont).mul continuousOn_const)).div
      (Complex.continuous_ofReal.comp_continuousOn hr_cont) fun t ht ↦
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr_pos t ht)).ne'
  let w : ℝ → ℂ := fun t ↦ u t * Complex.exp (-Complex.I * (θ t : ℂ))
  have hw_cont : ContinuousOn w (Ici 0) :=
    hu_cont.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).comp_continuousOn hθ_cont)
  have hw_deriv : ∀ t > 0, HasDerivAt w 0 t := fun t ht ↦ by
    have hmem := hx.mem_domain ht.le
    rw [mem_posOrthant2D_iff] at hmem
    have hxd := hx.hasDerivAt ht
    have hx0d := coord_hasDerivAt_of_hasDerivAt hxd 0
    have hx1d := coord_hasDerivAt_of_hasDerivAt hxd 1
    rw [lotkaVolterraField_zero] at hx0d
    rw [lotkaVolterraField_one] at hx1d
    have hp_d : HasDerivAt p (x t 1 - yBar) t := by
      refine ((hx0d.div_const xBar).log (div_pos hmem.1 hxBar).ne').congr_deriv ?_
      field_simp [hxBar.ne', hmem.1.ne']
    have hq_d : HasDerivAt q (xBar - x t 0) t := by
      refine ((hx1d.div_const yBar).log (div_pos hmem.2 hyBar).ne').congr_deriv ?_
      field_simp [hyBar.ne', hmem.2.ne']
    have hrSq_pos : 0 < p t ^ 2 + q t ^ 2 := hr_pos t ht.le
    have hr_d : HasDerivAt (fun s ↦ Real.sqrt (p s ^ 2 + q s ^ 2))
        ((2 * p t * (x t 1 - yBar) + 2 * q t * (xBar - x t 0)) /
          (2 * Real.sqrt (p t ^ 2 + q t ^ 2))) t :=
      (((hp_d.pow 2).add (hq_d.pow 2)).congr_deriv (by ring)).sqrt hrSq_pos.ne'
    have hz_d : HasDerivAt (fun s ↦ (p s : ℂ) + (q s : ℂ) * Complex.I)
        (((x t 1 - yBar : ℝ) : ℂ) + ((xBar - x t 0 : ℝ) : ℂ) * Complex.I) t :=
      hp_d.ofReal_comp.add (hq_d.ofReal_comp.mul_const Complex.I)
    have hrc_d : HasDerivAt (fun s ↦ (Real.sqrt (p s ^ 2 + q s ^ 2) : ℂ))
        ((((2 * p t * (x t 1 - yBar) + 2 * q t * (xBar - x t 0)) /
          (2 * Real.sqrt (p t ^ 2 + q t ^ 2)) : ℝ) : ℂ)) t :=
      hr_d.ofReal_comp
    have hr_ne : (Real.sqrt (p t ^ 2 + q t ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrSq_pos).ne'
    have hu_d : HasDerivAt u (Complex.I * (dθ t : ℂ) * u t) t := by
      refine (hz_d.div hrc_d hr_ne).congr_deriv ?_
      have hdθ_eq : dθ t = (p t * (xBar - x t 0) - q t * (x t 1 - yBar)) /
          (p t ^ 2 + q t ^ 2) := by simp only [dθ, lvAngularRate, p, q]; ring
      have hpq_ne : (p t : ℂ) ^ 2 + (q t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hrSq_pos.ne'
      have hsqrt_sq : (Real.sqrt (p t ^ 2 + q t ^ 2) : ℂ) ^ 2 =
          (p t : ℂ) ^ 2 + (q t : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hrSq_pos.le
      dsimp only [u]; rw [hdθ_eq]; push_cast; field_simp [hr_ne, hpq_ne]
      rw [hsqrt_sq]; ring_nf; simp only [Complex.I_sq]; ring
    have hexp_d : HasDerivAt (fun s ↦ Complex.exp (-Complex.I * (θ s : ℂ)))
        ((-Complex.I * (dθ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) t :=
      (((hθ_deriv t ht).ofReal_comp.const_mul (-Complex.I)).cexp.congr_deriv (by ring))
    exact (hu_d.mul hexp_d).congr_deriv (by ring)
  refine ⟨hdθ_cont, hθ_cont, hθ_deriv, fun t ht ↦ ?_⟩
  have hw_eq : w t = w 0 :=
    constOn_Icc_complex_of_hasDerivAt_zero ht (hw_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hw_deriv s hs.1) t ⟨ht, le_rfl⟩
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  have hw0 : w 0 = u 0 := by simp [w, hθ0]
  rw [hw0] at hw_eq
  calc u t
      = u t * (Complex.exp (-Complex.I * (θ t : ℂ)) * Complex.exp (Complex.I * (θ t : ℂ))) := by
          rw [← Complex.exp_add]; simp
    _ = w t * Complex.exp (Complex.I * (θ t : ℂ)) := by ring
    _ = u 0 * Complex.exp (Complex.I * (θ t : ℂ)) := by rw [hw_eq]

/-- **Strict radial monotonicity of the logarithmic Lotka–Volterra energy**: for `0 < xBar`,
`0 < yBar`, and `(p₀, q₀) ≠ (0, 0)`, if `0 < lam` preserves the logarithmic energy along the ray
`(lam * p₀, lam * q₀)`, then `lam = 1`. -/
theorem eq_of_log_energy_ray {xBar yBar p₀ q₀ lam : ℝ}
    (hxBar : 0 < xBar) (hyBar : 0 < yBar) (hlam : 0 < lam) (hpq_ne : p₀ ≠ 0 ∨ q₀ ≠ 0)
    (hE : xBar * (Real.exp (lam * p₀) - lam * p₀ - 1) +
        yBar * (Real.exp (lam * q₀) - lam * q₀ - 1) =
      xBar * (Real.exp p₀ - p₀ - 1) + yBar * (Real.exp q₀ - q₀ - 1)) :
    lam = 1 := by
  let Φ : ℝ → ℝ := fun μ ↦
    xBar * (Real.exp (μ * p₀) - μ * p₀ - 1) + yBar * (Real.exp (μ * q₀) - μ * q₀ - 1)
  let Φ' : ℝ → ℝ := fun μ ↦
    xBar * (Real.exp (μ * p₀) * p₀ - p₀) + yBar * (Real.exp (μ * q₀) * q₀ - q₀)
  have hΦ_mono : StrictMonoOn Φ (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := Φ') (convex_Ioi 0)
      (by fun_prop) (fun μ _ ↦ ?_) (fun μ hμ ↦ ?_)
    · have hp_d : HasDerivAt (fun s ↦ Real.exp (s * p₀) - s * p₀ - 1)
          (Real.exp (μ * p₀) * p₀ - p₀) μ := by
        have h1 : HasDerivAt (fun s ↦ s * p₀) p₀ μ := by simpa using (hasDerivAt_id' μ).mul_const p₀
        exact (h1.exp.sub h1).sub_const 1
      have hq_d : HasDerivAt (fun s ↦ Real.exp (s * q₀) - s * q₀ - 1)
          (Real.exp (μ * q₀) * q₀ - q₀) μ := by
        have h1 : HasDerivAt (fun s ↦ s * q₀) q₀ μ := by simpa using (hasDerivAt_id' μ).mul_const q₀
        exact (h1.exp.sub h1).sub_const 1
      exact ((hp_d.const_mul xBar).add (hq_d.const_mul yBar)).hasDerivWithinAt
    · rw [interior_Ioi] at hμ
      have hμ_pos : 0 < μ := hμ
      have hmul_eq : μ * Φ' μ = xBar * ((μ * p₀) * (Real.exp (μ * p₀) - 1)) +
          yBar * ((μ * q₀) * (Real.exp (μ * q₀) - 1)) := by dsimp only [Φ']; ring
      have hrhs_pos : 0 < xBar * ((μ * p₀) * (Real.exp (μ * p₀) - 1)) +
          yBar * ((μ * q₀) * (Real.exp (μ * q₀) - 1)) := by
        rcases hpq_ne with hp0 | hq0
        · exact add_pos_of_pos_of_nonneg
            (mul_pos hxBar (mul_exp_sub_one_pos (mul_ne_zero hμ_pos.ne' hp0)))
            (mul_nonneg hyBar.le (mul_exp_sub_one_nonneg _))
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg hxBar.le (mul_exp_sub_one_nonneg _))
            (mul_pos hyBar (mul_exp_sub_one_pos (mul_ne_zero hμ_pos.ne' hq0)))
      nlinarith
  have hE' : Φ lam = Φ 1 := by simpa [Φ] using hE
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · exact False.elim ((hΦ_mono hlam (zero_lt_one' ℝ) hlt).ne hE')
  · rfl
  · exact False.elim ((hΦ_mono (zero_lt_one' ℝ) hlam hgt).ne hE'.symm)

/-- **Exact global periodicity of positive Lotka–Volterra orbits**: for `0 < xBar`, `0 < yBar`, and
every positive initial state `x₀ ∈ ODE.posOrthant2D`, there exist a period `T_per > 0` and a global
`T_per`-periodic solution `γ : ℝ → EuclideanSpace ℝ (Fin 2)` (`ODE.IsNonautPeriodicODESol`) of
`ODE.lotkaVolterraField xBar yBar` starting at `x₀`, staying in `ODE.posOrthant2D` for all
`t : ℝ`, and conserving `ODE.lotkaVolterraEnergy xBar yBar`. At the equilibrium `(xBar, yBar)`, `γ`
is constant; at every other point of `ODE.posOrthant2D`, `γ` is non-constant. -/
theorem exists_pos_periodic_lotkaVolterra {xBar yBar : ℝ} (hxBar : 0 < xBar) (hyBar : 0 < yBar)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ posOrthant2D) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T_per : ℝ), 0 < T_per ∧
      IsNonautPeriodicODESol T_per (fun _ ↦ lotkaVolterraField xBar yBar) γ ∧
      γ 0 = x₀ ∧
      (∀ t : ℝ, γ t ∈ posOrthant2D) ∧
      (∀ t : ℝ, lotkaVolterraEnergy xBar yBar (γ t) = lotkaVolterraEnergy xBar yBar x₀) ∧
      (x₀ ≠ WithLp.toLp 2 ![xBar, yBar] → ∃ t : ℝ, γ t ≠ x₀) ∧
      (x₀ = WithLp.toLp 2 ![xBar, yBar] → γ = fun _ ↦ x₀) := by
  by_cases heq : x₀ = WithLp.toLp 2 ![xBar, yBar]
  · refine ⟨fun _ ↦ x₀, 1, zero_lt_one, ⟨fun _ ↦ rfl, fun t ↦ ?_⟩, rfl, fun _ ↦ hx₀,
      fun _ ↦ rfl, fun hne ↦ False.elim (hne heq), fun _ ↦ rfl⟩
    dsimp only
    rw [(lotkaVolterraField_eq_zero_iff hx₀).mpr heq]
    exact hasDerivAt_const t x₀
  · let E : ℝ := lotkaVolterraEnergy xBar yBar x₀
    have hE_pos : 0 < E := by
      have hnn := lotkaVolterraEnergy_nonneg hxBar hyBar hx₀
      have hne : E ≠ 0 := fun h ↦ by
        obtain ⟨h0, h1⟩ := (lotkaVolterraEnergy_eq_zero_iff hxBar hyBar hx₀).mp h
        apply heq
        ext i; fin_cases i <;> simp [h0, h1]
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    obtain ⟨x, hx, hx_mem, hx_E, _⟩ :=
      existsUnique_globalForwardODESol_lotkaVolterra hxBar hyBar hx₀
    obtain ⟨δ, hδ_pos, hδ_lb⟩ :=
      exists_angular_rate_lower_bound_of_energy_pos hxBar hyBar hE_pos hx₀ rfl
    have hr_pos : ∀ t ≥ 0,
        0 < Real.log (x t 0 / xBar) ^ 2 + Real.log (x t 1 / yBar) ^ 2 := fun t ht ↦
      log_sq_add_log_sq_pos hxBar hyBar (hx_mem t ht) (by linarith [hx_E t ht])
    let p : ℝ → ℝ := fun t ↦ Real.log (x t 0 / xBar)
    let q : ℝ → ℝ := fun t ↦ Real.log (x t 1 / yBar)
    let dθ : ℝ → ℝ := fun t ↦ -lvAngularRate xBar yBar (x t)
    let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, dθ s
    let u : ℝ → ℂ := fun t ↦
      ((p t : ℂ) + (q t : ℂ) * Complex.I) / (Real.sqrt (p t ^ 2 + q t ^ 2) : ℂ)
    obtain ⟨hdθ_cont, hθ_cont, _, hu_eq⟩ := unit_log_vec_eq_mul_exp hxBar hyBar hx hr_pos
    let T₁ : ℝ := (2 * Real.pi) / δ
    have hT₁_pos : 0 < T₁ := div_pos (by positivity) hδ_pos
    have hθ_T₁ : θ T₁ ≤ -(2 * Real.pi) := by
      have hdθ_le : ∀ s ∈ Icc 0 T₁, dθ s ≤ -δ :=
        fun s hs ↦ neg_le_neg (hδ_lb (x s) (hx_mem s hs.1) (hx_E s hs.1))
      have hint : IntervalIntegrable dθ MeasureTheory.volume 0 T₁ :=
        (hdθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT₁_pos.le
      calc θ T₁ = ∫ s in (0 : ℝ)..T₁, dθ s := rfl
        _ ≤ ∫ s in (0 : ℝ)..T₁, (-δ : ℝ) :=
            intervalIntegral.integral_mono_on hT₁_pos.le hint intervalIntegrable_const hdθ_le
        _ = -δ * T₁ := by simp [intervalIntegral.integral_const]; ring
        _ = -(2 * Real.pi) := by dsimp [T₁]; field_simp [hδ_pos.ne']
    have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
    have hivt : -(2 * Real.pi) ∈ Icc (θ T₁) (θ 0) :=
      ⟨hθ_T₁, by rw [hθ0]; linarith [Real.pi_pos]⟩
    obtain ⟨T_per, hT_mem, hθ_per⟩ :=
      intermediate_value_Icc' hT₁_pos.le (hθ_cont.mono Icc_subset_Ici_self) hivt
    change θ T_per = -(2 * Real.pi) at hθ_per
    have hT_per_pos : 0 < T_per := by
      refine lt_of_le_of_ne hT_mem.1 fun h0 ↦ ?_
      rw [← h0, hθ0] at hθ_per
      linarith [Real.pi_pos]
    have hu_per : u T_per = u 0 := by
      have hu_T : u T_per = u 0 * Complex.exp (Complex.I * (θ T_per : ℂ)) :=
        hu_eq T_per hT_mem.1
      rw [hu_T, hθ_per]
      have hexp1 : Complex.exp (Complex.I * ((-(2 * Real.pi) : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((-(2 * Real.pi) : ℝ) : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      rw [hexp1, mul_one]
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (p t ^ 2 + q t ^ 2)
    have hr0_pos : 0 < r 0 := Real.sqrt_pos.mpr (hr_pos 0 le_rfl)
    have hrT_pos : 0 < r T_per := Real.sqrt_pos.mpr (hr_pos T_per hT_mem.1)
    let lam : ℝ := r T_per / r 0
    have hlam_pos : 0 < lam := div_pos hrT_pos hr0_pos
    have hre_eq : p T_per / r T_per = p 0 / r 0 := by simpa [u, r] using congrArg Complex.re hu_per
    have him_eq : q T_per / r T_per = q 0 / r 0 := by simpa [u, r] using congrArg Complex.im hu_per
    have hp_lam : p T_per = lam * p 0 := by
      dsimp only [lam]; field_simp [hr0_pos.ne', hrT_pos.ne'] at hre_eq ⊢; linarith
    have hq_lam : q T_per = lam * q 0 := by
      dsimp only [lam]; field_simp [hr0_pos.ne', hrT_pos.ne'] at him_eq ⊢; linarith
    have hpq_ne : p 0 ≠ 0 ∨ q 0 ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hsq0 : p 0 ^ 2 + q 0 ^ 2 = 0 := by rw [hboth.1, hboth.2]; norm_num
      linarith [hr_pos 0 le_rfl]
    have hlog_eq : ∀ t ≥ 0,
        xBar * (Real.exp (p t) - p t - 1) + yBar * (Real.exp (q t) - q t - 1) =
          lotkaVolterraEnergy xBar yBar (x t) := fun t ht ↦ by
      rw [lotkaVolterraEnergy_split hxBar hyBar]
      simp only [p, q]
      rw [Real.exp_log (div_pos (hx_mem t ht).1 hxBar),
        Real.exp_log (div_pos (hx_mem t ht).2 hyBar)]
      ring
    have hE_T : xBar * (Real.exp (lam * p 0) - lam * p 0 - 1) +
        yBar * (Real.exp (lam * q 0) - lam * q 0 - 1) =
        xBar * (Real.exp (p 0) - p 0 - 1) + yBar * (Real.exp (q 0) - q 0 - 1) := by
      rw [← hp_lam, ← hq_lam, hlog_eq T_per hT_mem.1, hlog_eq 0 le_rfl,
        hx_E T_per hT_mem.1, hx.apply_zero]
    have hlam_one : lam = 1 := eq_of_log_energy_ray hxBar hyBar hlam_pos hpq_ne hE_T
    have hx_ret : x (0 + T_per) = x 0 := by
      rw [zero_add]
      have hp_eq : p T_per = p 0 := by rw [hp_lam, hlam_one, one_mul]
      have hq_eq : q T_per = q 0 := by rw [hq_lam, hlam_one, one_mul]
      have hx0_eq : x T_per 0 = x 0 0 := by
        have h := congrArg Real.exp hp_eq
        dsimp only [p] at h
        rw [Real.exp_log (div_pos (hx_mem T_per hT_mem.1).1 hxBar),
          Real.exp_log (div_pos (hx_mem 0 le_rfl).1 hxBar)] at h
        exact mul_right_cancel₀ hxBar.ne' ((div_eq_div_iff hxBar.ne' hxBar.ne').mp h)
      have hx1_eq : x T_per 1 = x 0 1 := by
        have h := congrArg Real.exp hq_eq
        dsimp only [q] at h
        rw [Real.exp_log (div_pos (hx_mem T_per hT_mem.1).2 hyBar),
          Real.exp_log (div_pos (hx_mem 0 le_rfl).2 hyBar)] at h
        exact mul_right_cancel₀ hyBar.ne' ((div_eq_div_iff hyBar.ne' hyBar.ne').mp h)
      ext i; fin_cases i <;> simp [hx0_eq, hx1_eq]
    let K_per : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z ∈ posOrthant2D | lotkaVolterraEnergy xBar yBar z = E}
    have hx_K : ∀ t ∈ Icc 0 (0 + T_per), x t ∈ K_per := fun t ht ↦ by
      rw [zero_add] at ht; exact ⟨hx_mem t ht.1, hx_E t ht.1⟩
    have hx_sol : IsNonautODESolOn (fun _ ↦ lotkaVolterraField xBar yBar) x (Icc 0 (0 + T_per)) :=
      fun t ht ↦ by rw [zero_add] at ht ⊢; exact (hx.restrict_Icc hT_per_pos.le).hasDerivWithinAt ht
    obtain ⟨γ, hγ_per, hγ_eqOn, hγ_K⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint
      hT_per_pos (fun _ _ ↦ rfl) hx_K hx_sol hx_ret
    have hγ0 : γ 0 = x₀ := by rw [hγ_eqOn ⟨le_rfl, by linarith⟩, hx.apply_zero]
    have hγ_nonconst : x₀ ≠ WithLp.toLp 2 ![xBar, yBar] → ∃ t : ℝ, γ t ≠ x₀ := by
      intro _; by_contra hconst; push Not at hconst
      have hγ_const : γ = fun _ ↦ x₀ := funext hconst
      have hd0 : HasDerivAt γ (lotkaVolterraField xBar yBar (γ 0)) 0 := hγ_per.2 0
      rw [hγ_const] at hd0; dsimp only at hd0
      exact heq ((lotkaVolterraField_eq_zero_iff hx₀).mp (hd0.unique (hasDerivAt_const 0 x₀)))
    exact ⟨γ, T_per, hT_per_pos, hγ_per, hγ0, fun t ↦ (hγ_K t).1, fun t ↦ (hγ_K t).2,
      hγ_nonconst, fun h ↦ False.elim (heq h)⟩

end Periodicity

/-! ## 6. Concrete Periodic Orbit and Boundary Witnesses -/

section Witnesses

/-- **Equilibrium constant orbit witness**: at `(xBar, yBar) = (1, 1)` and initial state `(1, 1)`,
`ODE.exists_pos_periodic_lotkaVolterra` produces the constant periodic equilibrium orbit with zero
energy. -/
theorem exists_const_periodic_lotkaVolterra_witness :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T_per : ℝ), 0 < T_per ∧
      IsNonautPeriodicODESol T_per (fun _ ↦ lotkaVolterraField 1 1) γ ∧
      γ = (fun _ ↦ WithLp.toLp 2 ![1, 1]) ∧
      (∀ t : ℝ, γ t ∈ posOrthant2D) ∧
      (∀ t : ℝ, lotkaVolterraEnergy 1 1 (γ t) = 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx₀ : x₀ ∈ posOrthant2D := by rw [mem_posOrthant2D_iff]; norm_num [x₀]
  obtain ⟨γ, T_per, hT, hper, _, hmem, hE, _, hconst⟩ :=
    exists_pos_periodic_lotkaVolterra zero_lt_one zero_lt_one hx₀
  have hE0 : lotkaVolterraEnergy 1 1 x₀ = 0 := by simp [x₀]
  exact ⟨γ, T_per, hT, hper, hconst rfl, hmem, fun t ↦ (hE t).trans hE0⟩

/-- **Non-equilibrium periodic orbit witness**: at `(xBar, yBar) = (1, 1)` and initial state
`(9 / 4, 17 / 4)`, there exist `T_per > 0` and a non-constant `T_per`-periodic ODE solution staying
inside `ODE.posOrthant2D` with constant `ODE.lotkaVolterraEnergy`. -/
theorem exists_nonconst_periodic_lotkaVolterra_witness :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T_per : ℝ), 0 < T_per ∧
      IsNonautPeriodicODESol T_per (fun _ ↦ lotkaVolterraField 1 1) γ ∧
      γ 0 = WithLp.toLp 2 ![9 / 4, 17 / 4] ∧
      (∃ t : ℝ, γ t ≠ WithLp.toLp 2 ![9 / 4, 17 / 4]) ∧
      (∀ t : ℝ, γ t ∈ posOrthant2D) ∧
      (∀ t : ℝ, lotkaVolterraEnergy 1 1 (γ t) =
        lotkaVolterraEnergy 1 1 (WithLp.toLp 2 ![9 / 4, 17 / 4])) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, 17 / 4]
  have hx₀ : x₀ ∈ posOrthant2D := by rw [mem_posOrthant2D_iff]; norm_num [x₀]
  have hne : x₀ ≠ WithLp.toLp 2 ![1, 1] := fun h ↦ by
    have h0 : x₀ 0 = (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 0 := by rw [h]
    norm_num [x₀] at h0
  obtain ⟨γ, T_per, hT, hper, h0, hmem, hE, hnc, _⟩ :=
    exists_pos_periodic_lotkaVolterra zero_lt_one zero_lt_one hx₀
  exact ⟨γ, T_per, hT, hper, h0, hnc hne, hmem, hE⟩

/-- **Boundary sharpness witness**: starting outside `ODE.posOrthant2D` at `(0, 2)`, the unique
global forward solution of `ODE.lotkaVolterraField 1 1` is `t ↦ WithLp.toLp 2 ![0, 2 * Real.exp t]`,
which remains outside `ODE.posOrthant2D` and grows unboundedly, admitting no periodic solution. -/
theorem exists_unbounded_boundary_lotkaVolterra_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, 2 * Real.exp t]
    x₀ ∉ posOrthant2D ∧
    (∀ t : ℝ, HasDerivAt γ (lotkaVolterraField 1 1 (γ t)) t) ∧
    (∀ t : ℝ, γ t ∉ posOrthant2D) ∧
    ¬ ∃ T > (0 : ℝ), Function.Periodic γ T := by
  intro x₀ γ
  refine ⟨by norm_num [x₀], fun t ↦ ?_, fun t ht ↦ ?_, fun ⟨T, hT, hper⟩ ↦ ?_⟩
  · have hcoord : ∀ s, γ s = (2 * Real.exp s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      fun s ↦ by ext i; fin_cases i <;> simp [γ, EuclideanSpace.single]
    have hderiv_s :
        HasDerivAt (fun s ↦ (2 * Real.exp s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          ((2 * Real.exp t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
      ((Real.hasDerivAt_exp t).const_mul (2 : ℝ)).smul_const _
    have heq_f : lotkaVolterraField 1 1 (γ t) =
        (2 * Real.exp t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [γ, EuclideanSpace.single]
    rw [heq_f]
    exact hderiv_s.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoord)
  · rw [mem_posOrthant2D_iff] at ht
    simp [γ] at ht
  · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (hper 0)
    simp only [zero_add, Real.exp_zero, mul_one, γ,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    have hexp : Real.exp T = 1 := by linarith
    exact hT.ne' (Real.exp_injective (hexp.trans Real.exp_zero.symm))

end Witnesses

end ODE
