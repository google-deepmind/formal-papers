module

public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariateHestenes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Steklov Mollification and Butzer–Berens / DeVore–Lorentz Bounds on $[0, 1]^2$

Twice-iterated tensor-product Steklov mollifiers on $\mathbb{R}^2$, exact second-derivative
finite-difference representations, vanishing $K_2(f, 0) = 0$, the Butzer–Berens upper bound
$K_2(f, \delta) \le C\,(\omega_2(f; \sqrt{\delta}) + \min(1, \delta)\|f\|_{C(I^2)})$, and the
affine-subtracted DeVore–Lorentz bound on `C(unitInterval × unitInterval, ℝ)`:

- `ContinuousMap.steklov1D`, `ContinuousMap.steklovX`, `ContinuousMap.steklovY`,
  `ContinuousMap.steklov2D`: one-dimensional and tensor-product bivariate Steklov operators.
- `ContinuousMap.contDiff_two_steklov2D`: $C^2$ regularity and exact second-derivative
  finite-difference representations of `steklov2D F h`.
- `ContinuousMap.bivariatePeetreK2Functional_zero`: $K_2(f, 0) = 0$.
- `ContinuousMap.bivariatePeetreK2Functional_le_butzerBerens`:
  $K_2(f, \delta) \le 58254 \, (\omega_2(f; \sqrt{\delta}) + \min(1, \delta)\,\|f\|_{C(I^2)})$.
- `ContinuousMap.exists_affine_bivariatePeetreK2Functional_le`: affine-subtracted DeVore–Lorentz
  upper bound eliminating $\|f\|_{C(I^2)}$.
- `ContinuousMap.exists_nontrivial_bivariateModulus_witness`: nontrivial positivity and vanishing
  witnesses on $C([0, 1]^2, \mathbb{R})$.

## Main declarations

- `ContinuousMap.steklov1D`, `ContinuousMap.steklovX`, `ContinuousMap.steklovY`,
  `ContinuousMap.steklov2D`, `ContinuousMap.contDiff_two_steklov2D`,
  `ContinuousMap.bivariatePeetreK2Functional_zero`,
  `ContinuousMap.bivariatePeetreK2Functional_le_butzerBerens`,
  `ContinuousMap.exists_affine_bivariatePeetreK2Functional_le`,
  `ContinuousMap.exists_nontrivial_bivariateModulus_witness`.

## References

* Jaspreet Kaur, Meenu Goyal, Khursheed J. Ansari, *Fractional $\alpha$-Bernstein-Kantorovich
  operators of order $\beta$: A new construction and approximation results*, arXiv:2409.17594
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ContinuousMap

open Filter MeasureTheory Topology

section BivariateSteklovAndEquivalence

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := abs_sub a b

/-- One-dimensional Steklov average of `φ` with step size `h`:
`(1 / h) * ∫ u in (x - h / 2)..(x + h / 2), φ u`. -/
noncomputable def steklov1D (φ : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (1 / h) * ∫ u in (x - h / 2)..(x + h / 2), φ u

private lemma steklov1D_eq_centered (φ : ℝ → ℝ) (h x : ℝ) :
    steklov1D φ h x = (1 / h) * ∫ u in (-h / 2)..(h / 2), φ (x + u) := by
  dsimp [steklov1D]; congr 1
  have hshift := intervalIntegral.integral_comp_add_right φ x (a := -h / 2) (b := h / 2)
  rw [show -h / 2 + x = x - h / 2 by ring, show h / 2 + x = x + h / 2 by ring] at hshift
  exact hshift.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by rw [add_comm])

private lemma abs_steklov1D_le {φ : ℝ → ℝ} (hφ : Continuous φ) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ u, |φ u| ≤ M) (t : ℝ) : |steklov1D φ h t| ≤ M := by
  rw [steklov1D_eq_centered, abs_mul, abs_of_pos (one_div_pos.mpr hh)]
  have hle : -h / 2 ≤ h / 2 := by linarith
  have hi := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun u ↦ φ (t + u)) hle
  have hc : ∫ u in (-h / 2)..(h / 2), |φ (t + u)| ≤ ∫ _ in (-h / 2)..(h / 2), M :=
    intervalIntegral.integral_mono_on hle
      ((by fun_prop : Continuous fun u ↦ |φ (t + u)|).intervalIntegrable (-h / 2) (h / 2))
      intervalIntegrable_const fun u _ ↦ hM (t + u)
  rw [intervalIntegral.integral_const, smul_eq_mul, show h / 2 - -h / 2 = h by ring] at hc
  calc (1 / h) * |∫ u in (-h / 2)..(h / 2), φ (t + u)|
      ≤ (1 / h) * (h * M) := mul_le_mul_of_nonneg_left (hi.trans hc) (by positivity)
    _ = M := by field_simp [hh.ne']

private lemma hasDerivAt_steklov1D {φ : ℝ → ℝ} (hφ : Continuous φ) (h x : ℝ) :
    HasDerivAt (steklov1D φ h) ((φ (x + h / 2) - φ (x - h / 2)) / h) x := by
  have heq : steklov1D φ h =
      fun y ↦ (1 / h) * ((∫ u in (0 : ℝ)..(y + h / 2), φ u) -
        ∫ u in (0 : ℝ)..(y - h / 2), φ u) := by
    ext y; dsimp [steklov1D]; congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := volume) 0 (y - h / 2))
      (hφ.intervalIntegrable (μ := volume) (y - h / 2) (y + h / 2))
    linarith
  rw [heq]
  have hd_add : HasDerivAt (fun y ↦ ∫ u in (0 : ℝ)..(y + h / 2), φ u) (φ (x + h / 2)) x := by
    simpa [Function.comp_def] using
      ((hφ.integral_hasStrictDerivAt 0 (x + h / 2)).hasDerivAt.comp x
        ((hasDerivAt_id' x).add_const (h / 2)))
  have hd_sub : HasDerivAt (fun y ↦ ∫ u in (0 : ℝ)..(y - h / 2), φ u) (φ (x - h / 2)) x := by
    simpa [Function.comp_def] using
      ((hφ.integral_hasStrictDerivAt 0 (x - h / 2)).hasDerivAt.comp x
        ((hasDerivAt_id' x).sub_const (h / 2)))
  exact ((hd_add.sub hd_sub).const_mul (1 / h)).congr_deriv (by ring)

private noncomputable def steklovX (F : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  steklov1D (fun x ↦ F (x, p.2)) h p.1

private noncomputable def steklovY (F : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  steklov1D (fun y ↦ F (p.1, y)) h p.2

private noncomputable def steklov2D (F : ℝ × ℝ → ℝ) (h : ℝ) : ℝ × ℝ → ℝ :=
  steklovX (steklovX (steklovY (steklovY F h) h) h) h

private lemma steklovX_eq_centered (F : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) :
    steklovX F h p = (1 / h) * ∫ u in (-h / 2)..(h / 2), F (p.1 + u, p.2) :=
  steklov1D_eq_centered (fun x ↦ F (x, p.2)) h p.1

private lemma steklovY_eq_centered (F : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) :
    steklovY F h p = (1 / h) * ∫ v in (-h / 2)..(h / 2), F (p.1, p.2 + v) :=
  steklov1D_eq_centered (fun y ↦ F (p.1, y)) h p.2

private lemma continuous_steklovX {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h : ℝ) :
    Continuous (steklovX F h) := by
  rw [show steklovX F h = fun p ↦ (1 / h) * ∫ u in (-h / 2)..(h / 2), F (p.1 + u, p.2) from
    funext (steklovX_eq_centered F h)]
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (u : ℝ) ↦ F (p.1 + u, p.2)) (by fun_prop) (-h / 2) (h / 2))

private lemma continuous_steklovY {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h : ℝ) :
    Continuous (steklovY F h) := by
  rw [show steklovY F h = fun p ↦ (1 / h) * ∫ v in (-h / 2)..(h / 2), F (p.1, p.2 + v) from
    funext (steklovY_eq_centered F h)]
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (v : ℝ) ↦ F (p.1, p.2 + v)) (by fun_prop) (-h / 2) (h / 2))

private lemma steklovX_steklovY_comm {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h : ℝ) (p : ℝ × ℝ) :
    steklovX (steklovY F h) h p = steklovY (steklovX F h) h p := by
  rw [steklovX_eq_centered, steklovY_eq_centered]
  simp_rw [steklovY_eq_centered, steklovX_eq_centered, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hint : IntegrableOn
      (Function.uncurry fun u v : ℝ ↦ F (p.1 + u, p.2 + v))
      (Set.uIoc (-h / 2) (h / 2) ×ˢ Set.uIoc (-h / 2) (h / 2)) :=
    ((hF.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_const.add continuous_snd))).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  exact intervalIntegral_intervalIntegral_swap hint

private lemma abs_steklov2D_le {F : ℝ × ℝ → ℝ} (hF : Continuous F) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ p : ℝ × ℝ, |F p| ≤ M) (p : ℝ × ℝ) :
    |steklov2D F h p| ≤ M := by
  have b1 : ∀ q : ℝ × ℝ, |steklovY F h q| ≤ M := fun q ↦
    abs_steklov1D_le (by fun_prop) hh (fun v ↦ hM (q.1, v)) q.2
  have b2 : ∀ q : ℝ × ℝ, |steklovY (steklovY F h) h q| ≤ M := fun q ↦
    abs_steklov1D_le ((continuous_steklovY hF h).comp (by fun_prop)) hh (fun v ↦ b1 (q.1, v)) q.2
  have hY2 := continuous_steklovY (continuous_steklovY hF h) h
  have b3 : ∀ q : ℝ × ℝ, |steklovX (steklovY (steklovY F h) h) h q| ≤ M := fun q ↦
    abs_steklov1D_le (hY2.comp (by fun_prop)) hh (fun u ↦ b2 (u, q.2)) q.1
  exact abs_steklov1D_le ((continuous_steklovX hY2 h).comp (by fun_prop)) hh
    (fun u ↦ b3 (u, p.2)) p.1

private lemma steklovY_steklovY_eq (F : ℝ × ℝ → ℝ) (h x y : ℝ) :
    steklovY (steklovY F h) h (x, y) =
      (1 / h ^ 2) * ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
        F (x, y + v1 + v2) := by
  rw [steklovY_eq_centered]
  simp_rw [steklovY_eq_centered, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  congr 1
  ring

private lemma steklovX_steklovX_eq (F : ℝ × ℝ → ℝ) (h x y : ℝ) :
    steklovX (steklovX F h) h (x, y) =
      (1 / h ^ 2) * ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
        F (x + u1 + u2, y) := by
  rw [steklovX_eq_centered]
  simp_rw [steklovX_eq_centered, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  congr 1
  ring

private lemma steklovX_steklovY_eq (F : ℝ × ℝ → ℝ) (h x y : ℝ) :
    steklovX (steklovY F h) h (x, y) =
      (1 / h ^ 2) * ∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
        F (x + u, y + v) := by
  rw [steklovX_eq_centered]
  simp_rw [steklovY_eq_centered, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  congr 1
  ring

private lemma steklov2D_eq (F : ℝ × ℝ → ℝ) (h x y : ℝ) :
    steklov2D F h (x, y) =
      (1 / h ^ 4) * ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
        ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (x + u1 + u2, y + v1 + v2) := by
  unfold steklov2D
  rw [steklovX_steklovX_eq (steklovY (steklovY F h) h)]
  simp_rw [steklovY_steklovY_eq F, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  congr 1
  ring

private lemma integral2_add {a b : ℝ} {G₁ G₂ : ℝ × ℝ → ℝ} (h1 : Continuous G₁)
    (h2 : Continuous G₂) :
    (∫ u in a..b, ∫ v in a..b, G₁ (u, v)) + (∫ u in a..b, ∫ v in a..b, G₂ (u, v)) =
      ∫ u in a..b, ∫ v in a..b, (G₁ (u, v) + G₂ (u, v)) := by
  have hi : ∀ {G : ℝ × ℝ → ℝ}, Continuous G →
      IntervalIntegrable (fun u ↦ ∫ v in a..b, G (u, v)) volume a b := fun {G} hG ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v ↦ G (u, v)) hG a b).intervalIntegrable a b
  rw [← intervalIntegral.integral_add (hi h1) (hi h2)]
  refine intervalIntegral.integral_congr fun u _ ↦ (intervalIntegral.integral_add
    ((h1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((h2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm

private lemma integral2_comb {a b : ℝ} {G₁ G₂ G₃ G₄ : ℝ × ℝ → ℝ}
    (h1 : Continuous G₁) (h2 : Continuous G₂) (h3 : Continuous G₃) (h4 : Continuous G₄)
    (c₁ c₂ c₃ c₄ : ℝ) :
    c₁ * (∫ u in a..b, ∫ v in a..b, G₁ (u, v)) +
      c₂ * (∫ u in a..b, ∫ v in a..b, G₂ (u, v)) +
      c₃ * (∫ u in a..b, ∫ v in a..b, G₃ (u, v)) +
      c₄ * (∫ u in a..b, ∫ v in a..b, G₄ (u, v)) =
      ∫ u in a..b, ∫ v in a..b,
        (c₁ * G₁ (u, v) + c₂ * G₂ (u, v) + c₃ * G₃ (u, v) + c₄ * G₄ (u, v)) := by
  have hc₁ : Continuous fun q ↦ c₁ * G₁ q := by fun_prop
  have hc₂ : Continuous fun q ↦ c₂ * G₂ q := by fun_prop
  have hc₃ : Continuous fun q ↦ c₃ * G₃ q := by fun_prop
  have hc₄ : Continuous fun q ↦ c₄ * G₄ q := by fun_prop
  have h12 : Continuous fun q ↦ c₁ * G₁ q + c₂ * G₂ q := by fun_prop
  have h123 : Continuous fun q ↦ c₁ * G₁ q + c₂ * G₂ q + c₃ * G₃ q := by fun_prop
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [integral2_add hc₁ hc₂, integral2_add h12 hc₃, integral2_add h123 hc₄]

private lemma contDiff_one_of_partials {g gx gy : ℝ × ℝ → ℝ}
    (hgx : Continuous gx) (hgy : Continuous gy)
    (hdx : ∀ x y, HasDerivAt (fun t ↦ g (t, y)) (gx (x, y)) x)
    (hdy : ∀ x y, HasDerivAt (fun s ↦ g (x, s)) (gy (x, y)) y) :
    ContDiff ℝ 1 g ∧
      ∀ p : ℝ × ℝ, fderiv ℝ g p (1, 0) = gx p ∧ fderiv ℝ g p (0, 1) = gy p := by
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cont : Continuous L := (hgx.smul continuous_const).add (hgy.smul continuous_const)
  have hfderiv : ∀ p : ℝ × ℝ, HasFDerivAt g (L p) p := by
    rintro ⟨x, y⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hgx_ball⟩ :=
      Metric.continuousAt_iff.mp hgx.continuousAt (ε / 3) (by positivity)
    have hdy_o := (hdy x y).isLittleO
    rw [Asymptotics.isLittleO_iff] at hdy_o
    obtain ⟨δ₂, hδ₂, hdy_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hdy_o (by positivity : (0 : ℝ) < ε / 3))
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨dx, dy⟩ hv ↦ ?_⟩
    rw [mem_ball_zero_iff] at hv
    have hdx_lt : ‖(dx, dy)‖ < δ₁ := hv.trans_le (min_le_left _ _)
    have hdy_lt : ‖dy‖ < δ₂ := (le_max_right |dx| |dy|).trans_lt (hv.trans_le (min_le_right _ _))
    let ψ : ℝ → ℝ := fun t ↦ g (x + t, y + dy) - t * gx (x, y)
    have hψ_deriv : ∀ t ∈ Set.uIcc 0 dx,
        HasDerivWithinAt ψ (gx (x + t, y + dy) - gx (x, y)) (Set.uIcc 0 dx) t := fun t _ ↦ by
      have hd1 := ((hdx (x + t) (y + dy)).comp t
        ((hasDerivAt_id' t).const_add x)).congr_deriv (mul_one _)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * gx (x, y)) (gx (x, y)) t := by
        simpa using (hasDerivAt_id' t).mul_const (gx (x, y))
      exact (hd1.sub hd2).hasDerivWithinAt
    have hψ_bound : ∀ t ∈ Set.uIcc 0 dx, ‖gx (x + t, y + dy) - gx (x, y)‖ ≤ ε / 3 :=
      fun t ht ↦ by
        have htdx : |t| ≤ |dx| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
        have hdist : dist (x + t, y + dy) (x, y) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left]
          exact (max_le_max htdx le_rfl).trans_lt hdx_lt
        exact (hgx_ball hdist).le
    have hmvt := (convex_uIcc 0 dx).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_bound Set.left_mem_uIcc Set.right_mem_uIcc
    have hψ0 : ψ 0 = g (x, y + dy) := by simp [ψ]
    have hψdx : ψ dx = g (x + dx, y + dy) - dx * gx (x, y) := rfl
    rw [hψdx, hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdy_mem : y + dy ∈ Metric.ball y δ₂ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hdy_lt
    have hdy_b := hdy_ball (y + dy) hdy_mem
    simp only [Real.norm_eq_abs, smul_eq_mul, add_sub_cancel_left] at hdy_b
    have hL_val : L (x, y) (dx, dy) = dx * gx (x, y) + dy * gy (x, y) := by
      dsimp [L]; simp [mul_comm]
    have hid : (x, y) + (dx, dy) = (x + dx, y + dy) := rfl
    rw [hid, hL_val, Real.norm_eq_abs]
    have hsplit : g (x + dx, y + dy) - g (x, y) - (dx * gx (x, y) + dy * gy (x, y)) =
        (g (x + dx, y + dy) - dx * gx (x, y) - g (x, y + dy)) +
          (g (x, y + dy) - g (x, y) - dy * gy (x, y)) := by ring
    rw [hsplit]
    have htri := abs_add_le
      (g (x + dx, y + dy) - dx * gx (x, y) - g (x, y + dy))
      (g (x, y + dy) - g (x, y) - dy * gy (x, y))
    have h1 : ε / 3 * |dx| ≤ ε / 3 * ‖(dx, dy)‖ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : ε / 3 * |dy| ≤ ε / 3 * ‖(dx, dy)‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hε_bound : ε / 3 * ‖(dx, dy)‖ + ε / 3 * ‖(dx, dy)‖ ≤ ε * ‖(dx, dy)‖ := by
      nlinarith [norm_nonneg (dx, dy)]
    linarith
  have hC1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_fderiv.mpr ⟨fun p ↦ (hfderiv p).differentiableAt, by
      rw [show fderiv ℝ g = L from funext fun p ↦ (hfderiv p).fderiv]; exact hL_cont⟩
  refine ⟨hC1, fun p ↦ ?_⟩
  rw [(hfderiv p).fderiv]
  simp [L]

private lemma fderiv_shift_x {H : ℝ × ℝ → ℝ} (hH : Differentiable ℝ H) (h : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ (H (q.1 + h / 2, q.2) - H (q.1 - h / 2, q.2)) / h) p v =
      (fderiv ℝ H (p.1 + h / 2, p.2) v - fderiv ℝ H (p.1 - h / 2, p.2) v) / h := by
  have ha : HasFDerivAt (fun q : ℝ × ℝ ↦ H (q.1 + h / 2, q.2))
      ((fderiv ℝ H (p.1 + h / 2, p.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hH _).hasFDerivAt.comp p ((hasFDerivAt_fst.add_const (h / 2)).prodMk hasFDerivAt_snd)
  have hb : HasFDerivAt (fun q : ℝ × ℝ ↦ H (q.1 - h / 2, q.2))
      ((fderiv ℝ H (p.1 - h / 2, p.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hH _).hasFDerivAt.comp p ((hasFDerivAt_fst.sub_const (h / 2)).prodMk hasFDerivAt_snd)
  have hc : HasFDerivAt (fun q : ℝ × ℝ ↦ (H (q.1 + h / 2, q.2) - H (q.1 - h / 2, q.2)) / h)
      (h⁻¹ • (fderiv ℝ H (p.1 + h / 2, p.2) ∘SL
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) -
        fderiv ℝ H (p.1 - h / 2, p.2) ∘SL
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    simpa only [div_eq_inv_mul, Pi.sub_apply] using (ha.sub hb).const_mul h⁻¹
  rw [hc.fderiv]
  simp [div_eq_inv_mul]

private lemma fderiv_shift_y {K : ℝ × ℝ → ℝ} (hK : Differentiable ℝ K) (h : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ (K (q.1, q.2 + h / 2) - K (q.1, q.2 - h / 2)) / h) p v =
      (fderiv ℝ K (p.1, p.2 + h / 2) v - fderiv ℝ K (p.1, p.2 - h / 2) v) / h := by
  have ha : HasFDerivAt (fun q : ℝ × ℝ ↦ K (q.1, q.2 + h / 2))
      ((fderiv ℝ K (p.1, p.2 + h / 2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hK _).hasFDerivAt.comp p (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const (h / 2)))
  have hb : HasFDerivAt (fun q : ℝ × ℝ ↦ K (q.1, q.2 - h / 2))
      ((fderiv ℝ K (p.1, p.2 - h / 2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hK _).hasFDerivAt.comp p (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const (h / 2)))
  have hc : HasFDerivAt (fun q : ℝ × ℝ ↦ (K (q.1, q.2 + h / 2) - K (q.1, q.2 - h / 2)) / h)
      (h⁻¹ • (fderiv ℝ K (p.1, p.2 + h / 2) ∘SL
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) -
        fderiv ℝ K (p.1, p.2 - h / 2) ∘SL
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    simpa only [div_eq_inv_mul, Pi.sub_apply] using (ha.sub hb).const_mul h⁻¹
  rw [hc.fderiv]
  simp [div_eq_inv_mul]

private lemma contDiff_two_steklov2D {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h : ℝ) :
    ContDiff ℝ 2 (steklov2D F h) ∧
      (∀ p : ℝ × ℝ,
        fderiv ℝ (fun q ↦ fderiv ℝ (steklov2D F h) q (1, 0)) p (1, 0) =
          (1 / h ^ 2) * ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
            (F (p.1 + h, p.2 + v1 + v2) - 2 * F (p.1, p.2 + v1 + v2) +
              F (p.1 - h, p.2 + v1 + v2)) / h ^ 2) ∧
      (∀ p : ℝ × ℝ,
        fderiv ℝ (fun q ↦ fderiv ℝ (steklov2D F h) q (1, 0)) p (0, 1) =
          (1 / h ^ 2) * ∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
            (F (p.1 + u + h / 2, p.2 + v + h / 2) -
              F (p.1 + u + h / 2, p.2 + v - h / 2) -
              F (p.1 + u - h / 2, p.2 + v + h / 2) +
              F (p.1 + u - h / 2, p.2 + v - h / 2)) / h ^ 2) ∧
      (∀ p : ℝ × ℝ,
        fderiv ℝ (fun q ↦ fderiv ℝ (steklov2D F h) q (0, 1)) p (0, 1) =
          (1 / h ^ 2) * ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
            (F (p.1 + u1 + u2, p.2 + h) - 2 * F (p.1 + u1 + u2, p.2) +
              F (p.1 + u1 + u2, p.2 - h)) / h ^ 2) := by
  let S1 : ℝ × ℝ → ℝ := steklovX F h
  let S2 : ℝ × ℝ → ℝ := steklovY F h
  let M : ℝ × ℝ → ℝ := steklovX (steklovY F h) h
  have hS1 : Continuous S1 := continuous_steklovX hF h
  have hS2 : Continuous S2 := continuous_steklovY hF h
  have hM : Continuous M := continuous_steklovX hS2 h
  have hM_swap : M = steklovY (steklovX F h) h := funext (steklovX_steklovY_comm hF h)
  let H : ℝ × ℝ → ℝ := steklovX (steklovY (steklovY F h) h) h
  let K : ℝ × ℝ → ℝ := steklovY (steklovX (steklovX F h) h) h
  have hH_swap : H = steklovY M h := by
    ext p; rw [show H p = steklovX (steklovY S2 h) h p from rfl, steklovX_steklovY_comm hS2 h p]
  have hK_swap : K = steklovX M h := by
    ext p
    rw [show K p = steklovY (steklovX S1 h) h p from rfl, ← steklovX_steklovY_comm hS1 h p,
      ← hM_swap]
  let Hx : ℝ × ℝ → ℝ := fun p ↦
    (steklovY (steklovY F h) h (p.1 + h / 2, p.2) -
      steklovY (steklovY F h) h (p.1 - h / 2, p.2)) / h
  let Hy : ℝ × ℝ → ℝ := fun p ↦ (M (p.1, p.2 + h / 2) - M (p.1, p.2 - h / 2)) / h
  let Kx : ℝ × ℝ → ℝ := fun p ↦ (M (p.1 + h / 2, p.2) - M (p.1 - h / 2, p.2)) / h
  let Ky : ℝ × ℝ → ℝ := fun p ↦
    (steklovX (steklovX F h) h (p.1, p.2 + h / 2) -
      steklovX (steklovX F h) h (p.1, p.2 - h / 2)) / h
  have hY2 : Continuous (steklovY (steklovY F h) h) := continuous_steklovY hS2 h
  have hX2 : Continuous (steklovX (steklovX F h) h) := continuous_steklovX hS1 h
  have hH_C1 := contDiff_one_of_partials (g := H) (gx := Hx) (gy := Hy)
    (by fun_prop) (by fun_prop)
    (fun x y ↦ hasDerivAt_steklov1D
      (φ := fun t ↦ steklovY (steklovY F h) h (t, y))
      (hY2.comp (continuous_id.prodMk continuous_const)) h x)
    (fun x y ↦ by
      rw [hH_swap]
      exact hasDerivAt_steklov1D (φ := fun s ↦ M (x, s))
        (hM.comp (continuous_const.prodMk continuous_id)) h y)
  have hK_C1 := contDiff_one_of_partials (g := K) (gx := Kx) (gy := Ky)
    (by fun_prop) (by fun_prop)
    (fun x y ↦ by
      rw [hK_swap]
      exact hasDerivAt_steklov1D (φ := fun t ↦ M (t, y))
        (hM.comp (continuous_id.prodMk continuous_const)) h x)
    (fun x y ↦ hasDerivAt_steklov1D
      (φ := fun s ↦ steklovX (steklovX F h) h (x, s))
      (hX2.comp (continuous_const.prodMk continuous_id)) h y)
  let G : ℝ × ℝ → ℝ := steklov2D F h
  have hG_K : G = steklovY K h := by
    ext p
    have h1 : steklovX (steklovY S2 h) h = steklovY M h :=
      funext (steklovX_steklovY_comm hS2 h)
    calc G p = steklovX (steklovX (steklovY S2 h) h) h p := rfl
      _ = steklovX (steklovY M h) h p := by rw [h1]
      _ = steklovY (steklovX M h) h p := steklovX_steklovY_comm hM h p
      _ = steklovY K h p := by rw [← hK_swap]
  let Gx : ℝ × ℝ → ℝ := fun p ↦ (H (p.1 + h / 2, p.2) - H (p.1 - h / 2, p.2)) / h
  let Gy : ℝ × ℝ → ℝ := fun p ↦ (K (p.1, p.2 + h / 2) - K (p.1, p.2 - h / 2)) / h
  have hGx_C1 : ContDiff ℝ 1 Gx :=
    ((hH_C1.1.comp (by fun_prop)).sub (hH_C1.1.comp (by fun_prop))).div_const h
  have hGy_C1 : ContDiff ℝ 1 Gy :=
    ((hK_C1.1.comp (by fun_prop)).sub (hK_C1.1.comp (by fun_prop))).div_const h
  have hG_C1 := contDiff_one_of_partials (g := G) (gx := Gx) (gy := Gy)
    hGx_C1.continuous hGy_C1.continuous
    (fun x y ↦ hasDerivAt_steklov1D (φ := fun t ↦ H (t, y))
      (hH_C1.1.continuous.comp (continuous_id.prodMk continuous_const)) h x)
    (fun x y ↦ by
      rw [hG_K]
      exact hasDerivAt_steklov1D (φ := fun s ↦ K (x, s))
        (hK_C1.1.continuous.comp (continuous_const.prodMk continuous_id)) h y)
  have hfd_G : fderiv ℝ G = fun p ↦
      Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext p
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
    have hdecomp : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (hG_C1.2 p).1, (hG_C1.2 p).2]
    simp [smul_eq_mul, mul_comm]
  have hC2 : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hG_C1.1.differentiable one_ne_zero) p, by simp, ?_⟩
    rw [hfd_G]
    exact (hGx_C1.smul contDiff_const).add (hGy_C1.smul contDiff_const)
  have hGx_eq : (fun q ↦ fderiv ℝ G q (1, 0)) = Gx := funext fun q ↦ (hG_C1.2 q).1
  have hGy_eq : (fun q ↦ fderiv ℝ G q (0, 1)) = Gy := funext fun q ↦ (hG_C1.2 q).2
  have hH_diff : Differentiable ℝ H := hH_C1.1.differentiable one_ne_zero
  have hK_diff : Differentiable ℝ K := hK_C1.1.differentiable one_ne_zero
  refine ⟨hC2, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hGx_eq, fderiv_shift_x hH_diff h p (1, 0), (hH_C1.2 _).1, (hH_C1.2 _).1]
    dsimp [Hx]
    simp_rw [steklovY_steklovY_eq F]
    simp only [show p.1 + h / 2 + h / 2 = p.1 + h by ring,
      show p.1 + h / 2 - h / 2 = p.1 by ring,
      show p.1 - h / 2 + h / 2 = p.1 by ring,
      show p.1 - h / 2 - h / 2 = p.1 - h by ring]
    have hcomb := integral2_comb (a := -h / 2) (b := h / 2)
      (G₁ := fun q ↦ F (p.1 + h, p.2 + q.1 + q.2))
      (G₂ := fun q ↦ F (p.1, p.2 + q.1 + q.2))
      (G₃ := fun q ↦ F (p.1 - h, p.2 + q.1 + q.2))
      (G₄ := fun _ ↦ (0 : ℝ))
      (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      (1 / h ^ 4) (-2 / h ^ 4) (1 / h ^ 4) 0
    have hlin : ((((1 / h ^ 2 * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1 + h, p.2 + v1 + v2)) -
        1 / h ^ 2 * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1, p.2 + v1 + v2))) / h) -
        ((1 / h ^ 2 * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1, p.2 + v1 + v2)) -
        1 / h ^ 2 * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1 - h, p.2 + v1 + v2))) / h)) / h) =
        (1 / h ^ 4) * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1 + h, p.2 + v1 + v2)) +
        (-2 / h ^ 4) * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1, p.2 + v1 + v2)) +
        (1 / h ^ 4) * (∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          F (p.1 - h, p.2 + v1 + v2)) +
        0 * (∫ _ in (-h / 2)..(h / 2), ∫ _ in (-h / 2)..(h / 2), (0 : ℝ)) := by ring
    rw [hlin, hcomb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v1 _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v2 _ ↦ ?_
    dsimp only; ring
  · rw [hGx_eq, fderiv_shift_x hH_diff h p (0, 1), (hH_C1.2 _).2, (hH_C1.2 _).2]
    dsimp [Hy, M]
    simp_rw [steklovX_steklovY_eq F]
    have hcomb := integral2_comb (a := -h / 2) (b := h / 2)
      (G₁ := fun q ↦ F (p.1 + h / 2 + q.1, p.2 + h / 2 + q.2))
      (G₂ := fun q ↦ F (p.1 + h / 2 + q.1, p.2 - h / 2 + q.2))
      (G₃ := fun q ↦ F (p.1 - h / 2 + q.1, p.2 + h / 2 + q.2))
      (G₄ := fun q ↦ F (p.1 - h / 2 + q.1, p.2 - h / 2 + q.2))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (1 / h ^ 4) (-1 / h ^ 4) (-1 / h ^ 4) (1 / h ^ 4)
    have hlin : ((((1 / h ^ 2 * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 + h / 2 + u, p.2 + h / 2 + v)) -
        1 / h ^ 2 * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 + h / 2 + u, p.2 - h / 2 + v))) / h) -
        ((1 / h ^ 2 * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 - h / 2 + u, p.2 + h / 2 + v)) -
        1 / h ^ 2 * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 - h / 2 + u, p.2 - h / 2 + v))) / h)) / h) =
        (1 / h ^ 4) * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 + h / 2 + u, p.2 + h / 2 + v)) +
        (-1 / h ^ 4) * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 + h / 2 + u, p.2 - h / 2 + v)) +
        (-1 / h ^ 4) * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 - h / 2 + u, p.2 + h / 2 + v)) +
        (1 / h ^ 4) * (∫ u in (-h / 2)..(h / 2), ∫ v in (-h / 2)..(h / 2),
          F (p.1 - h / 2 + u, p.2 - h / 2 + v)) := by ring
    rw [hlin, hcomb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only
    rw [show p.1 + h / 2 + u = p.1 + u + h / 2 by ring,
      show p.2 + h / 2 + v = p.2 + v + h / 2 by ring,
      show p.2 - h / 2 + v = p.2 + v - h / 2 by ring,
      show p.1 - h / 2 + u = p.1 + u - h / 2 by ring]
    ring
  · rw [hGy_eq, fderiv_shift_y hK_diff h p (0, 1), (hK_C1.2 _).2, (hK_C1.2 _).2]
    dsimp [Ky]
    simp_rw [steklovX_steklovX_eq F]
    simp only [show p.2 + h / 2 + h / 2 = p.2 + h by ring,
      show p.2 + h / 2 - h / 2 = p.2 by ring,
      show p.2 - h / 2 + h / 2 = p.2 by ring,
      show p.2 - h / 2 - h / 2 = p.2 - h by ring]
    have hcomb := integral2_comb (a := -h / 2) (b := h / 2)
      (G₁ := fun q ↦ F (p.1 + q.1 + q.2, p.2 + h))
      (G₂ := fun q ↦ F (p.1 + q.1 + q.2, p.2))
      (G₃ := fun q ↦ F (p.1 + q.1 + q.2, p.2 - h))
      (G₄ := fun _ ↦ (0 : ℝ))
      (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      (1 / h ^ 4) (-2 / h ^ 4) (1 / h ^ 4) 0
    have hlin : ((((1 / h ^ 2 * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2 + h)) -
        1 / h ^ 2 * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2))) / h) -
        ((1 / h ^ 2 * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2)) -
        1 / h ^ 2 * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2 - h))) / h)) / h) =
        (1 / h ^ 4) * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2 + h)) +
        (-2 / h ^ 4) * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2)) +
        (1 / h ^ 4) * (∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          F (p.1 + u1 + u2, p.2 - h)) +
        0 * (∫ _ in (-h / 2)..(h / 2), ∫ _ in (-h / 2)..(h / 2), (0 : ℝ)) := by ring
    rw [hlin, hcomb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u1 _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u2 _ ↦ ?_
    dsimp only; ring

private lemma abs_double_integral_le_of_le {a b : ℝ} (hab : a ≤ b) {G : ℝ × ℝ → ℝ}
    (hG : Continuous G) {M : ℝ} (hM : ∀ u ∈ Set.uIcc a b, ∀ v ∈ Set.uIcc a b, |G (u, v)| ≤ M) :
    |∫ u in a..b, ∫ v in a..b, G (u, v)| ≤ M * (b - a) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a Set.left_mem_uIcc a Set.left_mem_uIcc)
  have hi : ∀ u ∈ Set.uIcc a b, |∫ v in a..b, G (u, v)| ≤ M * (b - a) := fun u hu ↦ by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun v ↦ G (u, v)) hab
    have hc_v : Continuous fun v ↦ |G (u, v)| := by fun_prop
    have h2 : ∫ v in a..b, |G (u, v)| ≤ ∫ _ in a..b, M :=
      intervalIntegral.integral_mono_on hab (hc_v.intervalIntegrable a b)
        intervalIntegrable_const fun v hv ↦ hM u hu v (Set.Icc_subset_uIcc hv)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact h1.trans (h2.trans_eq (mul_comm _ _))
  have houter1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun u ↦ ∫ v in a..b, G (u, v)) hab
  have hc_abs : Continuous fun u ↦ |∫ v in a..b, G (u, v)| :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v ↦ G (u, v)) (hG.comp (continuous_fst.prodMk continuous_snd)) a b).abs
  have houter2 : ∫ u in a..b, |∫ v in a..b, G (u, v)| ≤ ∫ _ in a..b, M * (b - a) :=
    intervalIntegral.integral_mono_on hab (hc_abs.intervalIntegrable a b)
      intervalIntegrable_const fun u hu ↦ hi u (Set.Icc_subset_uIcc hu)
  rw [intervalIntegral.integral_const, smul_eq_mul] at houter2
  exact houter1.trans (houter2.trans_eq (by ring))

private lemma integral_centered_neg (φ : ℝ → ℝ) (h : ℝ) :
    ∫ u in (-h / 2)..(h / 2), φ u = ∫ u in (-h / 2)..(h / 2), φ (-u) := by
  have hcomp := intervalIntegral.integral_comp_neg φ (a := -h / 2) (b := h / 2)
  rw [show -(-h / 2) = h / 2 by ring, show -(h / 2) = -h / 2 by ring] at hcomp
  exact hcomp.symm

private lemma abs_steklov2D_hestenesXY_sub_le (f : C(unitInterval × unitInterval, ℝ))
    {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) (p : unitInterval × unitInterval) :
    |steklov2D (bivariateHestenesExtension f) h (p.1, p.2) - f p| ≤
      2774 * f.bivariateSecondModulus h := by
  let F := bivariateHestenesExtension f
  have hF : Continuous F := continuous_bivariateHestenesExtension f
  have hmem := bivariateHestenesExtension_of_mem f (p :=
      ((p.1 : ℝ), (p.2 : ℝ))) ⟨p.1.property, p.2.property⟩
  rw [← hmem]
  change |steklov2D F h (p.1, p.2) - F (p.1, p.2)| ≤ 2774 * f.bivariateSecondModulus h
  rw [steklov2D_eq F]
  let Ipos : ℝ := ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
    ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
      F ((p.1 : ℝ) + u1 + u2, (p.2 : ℝ) + v1 + v2)
  let Ineg : ℝ := ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
    ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
      F ((p.1 : ℝ) - u1 - u2, (p.2 : ℝ) - v1 - v2)
  have hI_eq : Ipos = Ineg := by
    dsimp [Ipos, Ineg]
    rw [integral_centered_neg]; refine intervalIntegral.integral_congr fun u1 _ ↦ ?_
    rw [integral_centered_neg]; refine intervalIntegral.integral_congr fun u2 _ ↦ ?_
    rw [integral_centered_neg]; refine intervalIntegral.integral_congr fun v1 _ ↦ ?_
    rw [integral_centered_neg]; refine intervalIntegral.integral_congr fun v2 _ ↦ ?_
    ring_nf
  let Iconst : ℝ := ∫ _ in (-h / 2)..(h / 2), ∫ _ in (-h / 2)..(h / 2),
    ∫ _ in (-h / 2)..(h / 2), ∫ _ in (-h / 2)..(h / 2), (-2 * F (p.1, p.2))
  have hIconst : Iconst = h ^ 4 * (-2 * F (p.1, p.2)) := by
    dsimp [Iconst]
    simp only [intervalIntegral.integral_const, smul_eq_mul, show h / 2 - -h / 2 = h by ring]
    ring
  have hid : (1 / h ^ 4) * Ipos - F (p.1, p.2) =
      (1 / (2 * h ^ 4)) * ((Ipos + Ineg) + Iconst) := by
    rw [hI_eq, hIconst]
    field_simp [hh.ne']
    ring
  rw [hid]
  let Gpos : ℝ × ℝ → ℝ × ℝ → ℝ := fun u v ↦ F ((p.1 : ℝ) + u.1 + u.2, (p.2 : ℝ) + v.1 + v.2)
  let Gneg : ℝ × ℝ → ℝ × ℝ → ℝ := fun u v ↦ F ((p.1 : ℝ) - u.1 - u.2, (p.2 : ℝ) - v.1 - v.2)
  have hi_v : ∀ (G : ℝ × ℝ → ℝ × ℝ → ℝ), Continuous (Function.uncurry G) →
      ∀ u : ℝ × ℝ, IntervalIntegrable (fun v1 ↦ ∫ v2 in (-h / 2)..(h / 2), G u (v1, v2))
        volume (-h / 2) (h / 2) := fun G hG u ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v1 v2 ↦ G u (v1, v2))
      (hG.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      (-h / 2) (h / 2)).intervalIntegrable (-h / 2) (h / 2)
  have hi_u : ∀ (G : ℝ × ℝ → ℝ × ℝ → ℝ), Continuous (Function.uncurry G) →
      ∀ u1 : ℝ, IntervalIntegrable
        (fun u2 ↦ ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), G (u1, u2) (v1, v2))
        volume (-h / 2) (h / 2) := fun G hG u1 ↦ by
    have hc1 : Continuous (fun q : ℝ × ℝ ↦
        ∫ v2 in (-h / 2)..(h / 2), G (u1, q.1) (q.2, v2)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) (v2 : ℝ) ↦ G (u1, q.1) (q.2, v2))
        (hG.comp ((continuous_const.prodMk continuous_fst.fst).prodMk
          (continuous_fst.snd.prodMk continuous_snd))) (-h / 2) (h / 2)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u2 v1 ↦ ∫ v2 in (-h / 2)..(h / 2), G (u1, u2) (v1, v2))
      hc1 (-h / 2) (h / 2)).intervalIntegrable (-h / 2) (h / 2)
  have hGpos : Continuous (Function.uncurry Gpos) := by
    dsimp [Gpos, Function.uncurry]; fun_prop
  have hGneg : Continuous (Function.uncurry Gneg) := by
    dsimp [Gneg, Function.uncurry]; fun_prop
  have hi_outer : ∀ (G : ℝ × ℝ → ℝ × ℝ → ℝ), Continuous (Function.uncurry G) →
      IntervalIntegrable
        (fun u1 ↦ ∫ u2 in (-h / 2)..(h / 2), ∫ v1 in (-h / 2)..(h / 2),
          ∫ v2 in (-h / 2)..(h / 2), G (u1, u2) (v1, v2)) volume (-h / 2) (h / 2) :=
    fun G hG ↦ by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          ∫ v2 in (-h / 2)..(h / 2), G q.1 (q.2, v2)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : (ℝ × ℝ) × ℝ) (v2 : ℝ) ↦ G q.1 (q.2, v2))
          (hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
          (-h / 2) (h / 2)
      have h2 : Continuous (fun q : ℝ × ℝ ↦
          ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), G q (v1, v2)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : ℝ × ℝ) (v1 : ℝ) ↦ ∫ v2 in (-h / 2)..(h / 2), G q (v1, v2))
          h1 (-h / 2) (h / 2)
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u1 u2 ↦
          ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), G (u1, u2) (v1, v2))
        h2 (-h / 2) (h / 2)).intervalIntegrable (-h / 2) (h / 2)
  have hpos_neg : Ipos + Ineg =
      ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
        ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2),
          (Gpos (u1, u2) (v1, v2) + Gneg (u1, u2) (v1, v2)) := by
    rw [show Ipos = ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
        ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), Gpos (u1, u2) (v1, v2) from rfl,
      show Ineg = ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
        ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), Gneg (u1, u2) (v1, v2) from rfl]
    rw [← intervalIntegral.integral_add (hi_outer Gpos hGpos) (hi_outer Gneg hGneg)]
    refine intervalIntegral.integral_congr fun u1 _ ↦ ?_
    rw [← intervalIntegral.integral_add (hi_u Gpos hGpos u1) (hi_u Gneg hGneg u1)]
    refine intervalIntegral.integral_congr fun u2 _ ↦ ?_
    rw [← intervalIntegral.integral_add (hi_v Gpos hGpos (u1, u2)) (hi_v Gneg hGneg (u1, u2))]
    refine intervalIntegral.integral_congr fun v1 _ ↦ ?_
    exact (intervalIntegral.integral_add
      ((hGpos.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable (-h / 2) (h / 2))
      ((hGneg.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable (-h / 2) (h / 2))).symm
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    Gpos q.1 q.2 - 2 * F (p.1, p.2) + Gneg q.1 q.2
  have hD_cont : Continuous D := by dsimp [D]; fun_prop
  have hcomb : (Ipos + Ineg) + Iconst =
      ∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
        ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), D ((u1, u2), (v1, v2)) := by
    rw [hpos_neg]
    dsimp [Iconst, D]
    let Gsum : ℝ × ℝ → ℝ × ℝ → ℝ := fun u v ↦ Gpos u v + Gneg u v
    have hGsum : Continuous (Function.uncurry Gsum) := by
      dsimp [Gsum, Function.uncurry]; exact hGpos.add hGneg
    have ho2 : IntervalIntegrable
        (fun _ : ℝ ↦ ∫ _ in (-h / 2)..(h / 2), ∫ _ in (-h / 2)..(h / 2),
          ∫ _ in (-h / 2)..(h / 2), (-2 * F (p.1, p.2))) volume (-h / 2) (h / 2) :=
      intervalIntegrable_const
    rw [← intervalIntegral.integral_add (hi_outer Gsum hGsum) ho2]
    refine intervalIntegral.integral_congr fun u1 _ ↦ ?_
    rw [← intervalIntegral.integral_add (hi_u Gsum hGsum u1) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun u2 _ ↦ ?_
    rw [← intervalIntegral.integral_add (hi_v Gsum hGsum (u1, u2)) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun v1 _ ↦ ?_
    rw [← intervalIntegral.integral_add
      (f := fun v2 ↦ Gsum (u1, u2) (v1, v2)) (g := fun _ ↦ -2 * F (p.1, p.2))
      ((hGsum.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable (-h / 2) (h / 2))
      intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun v2 _ ↦ ?_; dsimp only [Gsum]; ring
  have hle : -h / 2 ≤ h / 2 := by linarith
  have hD_bound : ∀ u1 ∈ Set.uIcc (-h / 2) (h / 2), ∀ u2 ∈ Set.uIcc (-h / 2) (h / 2),
      ∀ v1 ∈ Set.uIcc (-h / 2) (h / 2), ∀ v2 ∈ Set.uIcc (-h / 2) (h / 2),
        |D ((u1, u2), (v1, v2))| ≤ 5548 * f.bivariateSecondModulus h := by
    intro u1 hu1 u2 hu2 v1 hv1 v2 hv2
    rw [Set.uIcc_of_le hle] at hu1 hu2 hv1 hv2
    have hu_abs : |u1 + u2| ≤ h :=
      abs_le.mpr ⟨by linarith [hu1.1, hu2.1], by linarith [hu1.2, hu2.2]⟩
    have hv_abs : |v1 + v2| ≤ h :=
      abs_le.mpr ⟨by linarith [hv1.1, hv2.1], by linarith [hv1.2, hv2.2]⟩
    have hb := abs_bivariateHestenesExtension_secondDiff_le f hh hh8
      (x := (p.1 : ℝ)) (y := (p.2 : ℝ)) (u := u1 + u2) (v := v1 + v2)
      (by linarith [p.1.property.1]) (by linarith [p.1.property.2])
      (by linarith [p.2.property.1]) (by linarith [p.2.property.2]) hu_abs hv_abs
    dsimp [D, Gpos, Gneg, F]
    simpa only [show (p.1 : ℝ) + u1 + u2 = (p.1 : ℝ) + (u1 + u2) by ring,
      show (p.2 : ℝ) + v1 + v2 = (p.2 : ℝ) + (v1 + v2) by ring,
      show (p.1 : ℝ) - u1 - u2 = (p.1 : ℝ) - (u1 + u2) by ring,
      show (p.2 : ℝ) - v1 - v2 = (p.2 : ℝ) - (v1 + v2) by ring] using hb
  have hinter : ∀ u1 ∈ Set.uIcc (-h / 2) (h / 2), ∀ u2 ∈ Set.uIcc (-h / 2) (h / 2),
      |∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), D ((u1, u2), (v1, v2))| ≤
        5548 * f.bivariateSecondModulus h * h ^ 2 := fun u1 hu1 u2 hu2 ↦ by
    have hb := abs_double_integral_le_of_le hle
      (G := fun q ↦ D ((u1, u2), q)) (hD_cont.comp (continuous_const.prodMk continuous_id))
      (fun v1 hv1 v2 hv2 ↦ hD_bound u1 hu1 u2 hu2 v1 hv1 v2 hv2)
    rwa [show h / 2 - -h / 2 = h by ring] at hb
  have houter := abs_double_integral_le_of_le hle
    (G := fun u ↦ ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), D (u, v1, v2))
    (by
      have hc : Continuous
          (fun q : (ℝ × ℝ) × ℝ ↦ ∫ v2 in (-h / 2)..(h / 2), D (q.1, (q.2, v2))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : (ℝ × ℝ) × ℝ) (v2 : ℝ) ↦ D (q.1, (q.2, v2)))
          (hD_cont.comp (continuous_fst.fst.prodMk
            (continuous_fst.snd.prodMk continuous_snd))) (-h / 2) (h / 2)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (u : ℝ × ℝ) (v1 : ℝ) ↦ ∫ v2 in (-h / 2)..(h / 2), D (u, (v1, v2)))
        hc (-h / 2) (h / 2))
    hinter
  rw [show h / 2 - -h / 2 = h by ring] at houter
  rw [hcomb, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * h ^ 4))]
  calc (1 / (2 * h ^ 4)) *
        |∫ u1 in (-h / 2)..(h / 2), ∫ u2 in (-h / 2)..(h / 2),
          ∫ v1 in (-h / 2)..(h / 2), ∫ v2 in (-h / 2)..(h / 2), D ((u1, u2), (v1, v2))|
      ≤ (1 / (2 * h ^ 4)) * (5548 * f.bivariateSecondModulus h * h ^ 2 * h ^ 2) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 2774 * f.bivariateSecondModulus h := by field_simp [hh.ne']; ring

private lemma abs_secondDeriv_steklov2D_hestenesXY_le (f : C(unitInterval × unitInterval, ℝ))
    {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |fderiv ℝ (fun q ↦ fderiv ℝ (steklov2D (bivariateHestenesExtension f) h) q (1, 0)) p (1, 0)| ≤
        11096 * f.bivariateSecondModulus h / h ^ 2 ∧
      |fderiv ℝ (fun q ↦ fderiv ℝ (steklov2D (bivariateHestenesExtension f) h) q (1, 0)) p (0, 1)| ≤
        11096 * f.bivariateSecondModulus h / h ^ 2 ∧
      |fderiv ℝ (fun q ↦ fderiv ℝ (steklov2D (bivariateHestenesExtension f) h) q (0, 1)) p (0, 1)| ≤
        11096 * f.bivariateSecondModulus h / h ^ 2 := by
  let F := bivariateHestenesExtension f
  have hF : Continuous F := continuous_bivariateHestenesExtension f
  obtain ⟨_, hxx, hxy, hyy⟩ := contDiff_two_steklov2D hF h
  have hle : -h / 2 ≤ h / 2 := by linarith
  have hnn : 0 ≤ f.bivariateSecondModulus h := f.bivariateSecondModulus_nonneg h
  refine ⟨?_, ?_, ?_⟩
  · rw [hxx p, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2)]
    have hb := abs_double_integral_le_of_le hle
      (G := fun q ↦ (F (p.1 + h, p.2 + q.1 + q.2) - 2 * F (p.1, p.2 + q.1 + q.2) +
        F (p.1 - h, p.2 + q.1 + q.2)) / h ^ 2)
      (by fun_prop) (M := 11096 * f.bivariateSecondModulus h / h ^ 2) fun v1 hv1 v2 hv2 ↦ by
        rw [Set.uIcc_of_le hle] at hv1 hv2
        rw [abs_div, abs_of_pos (sq_pos_of_pos hh)]
        have hd := abs_bivariateHestenesExtension_secondDiff_x f (y := p.2 + v1 + v2)
          (by linarith [hp.2.1, hv1.1, hv2.1]) (by linarith [hp.2.2, hv1.2, hv2.2])
          (x := p.1) (u := h) (τ := h) (by rw [abs_of_pos hh]) (by linarith)
          (by rw [abs_of_pos hh]; linarith [hp.1.1]) (by rw [abs_of_pos hh]; linarith [hp.1.2])
        exact div_le_div_of_nonneg_right (hd.trans (by linarith)) (sq_nonneg h)
    rw [show h / 2 - -h / 2 = h by ring] at hb
    calc (1 / h ^ 2) * _
        ≤ (1 / h ^ 2) * (11096 * f.bivariateSecondModulus h / h ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 11096 * f.bivariateSecondModulus h / h ^ 2 := by field_simp [hh.ne']
  · rw [hxy p, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2)]
    have hb := abs_double_integral_le_of_le hle
      (G := fun q ↦ (F (p.1 + q.1 + h / 2, p.2 + q.2 + h / 2) -
        F (p.1 + q.1 + h / 2, p.2 + q.2 - h / 2) -
        F (p.1 + q.1 - h / 2, p.2 + q.2 + h / 2) +
        F (p.1 + q.1 - h / 2, p.2 + q.2 - h / 2)) / h ^ 2)
      (by fun_prop) (M := 11096 * f.bivariateSecondModulus h / h ^ 2) fun u hu v hv ↦ by
        rw [Set.uIcc_of_le hle] at hu hv
        rw [abs_div, abs_of_pos (sq_pos_of_pos hh)]
        have h1 := abs_bivariateHestenesExtension_secondDiff_le f hh hh8
          (x := p.1 + u) (y := p.2 + v) (u := h / 2) (v := h / 2)
          (by linarith [hp.1.1, hu.1]) (by linarith [hp.1.2, hu.2])
          (by linarith [hp.2.1, hv.1]) (by linarith [hp.2.2, hv.2])
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        have h2 := abs_bivariateHestenesExtension_secondDiff_le f hh hh8
          (x := p.1 + u) (y := p.2 + v) (u := h / 2) (v := -h / 2)
          (by linarith [hp.1.1, hu.1]) (by linarith [hp.1.2, hu.2])
          (by linarith [hp.2.1, hv.1]) (by linarith [hp.2.2, hv.2])
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hid : F (p.1 + u + h / 2, p.2 + v + h / 2) -
            F (p.1 + u + h / 2, p.2 + v - h / 2) -
            F (p.1 + u - h / 2, p.2 + v + h / 2) +
            F (p.1 + u - h / 2, p.2 + v - h / 2) =
            (F (p.1 + u + h / 2, p.2 + v + h / 2) - 2 * F (p.1 + u, p.2 + v) +
              F (p.1 + u - h / 2, p.2 + v - h / 2)) -
            (F (p.1 + u + h / 2, p.2 + v - h / 2) - 2 * F (p.1 + u, p.2 + v) +
              F (p.1 + u - h / 2, p.2 + v + h / 2)) := by ring
        rw [hid]
        have htri := abs_sub_le_add_abs
          (F (p.1 + u + h / 2, p.2 + v + h / 2) - 2 * F (p.1 + u, p.2 + v) +
            F (p.1 + u - h / 2, p.2 + v - h / 2))
          (F (p.1 + u + h / 2, p.2 + v - h / 2) - 2 * F (p.1 + u, p.2 + v) +
            F (p.1 + u - h / 2, p.2 + v + h / 2))
        simp only [show p.2 + v + -h / 2 = p.2 + v - h / 2 by ring,
          show p.2 + v - -h / 2 = p.2 + v + h / 2 by ring] at h2
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg h)
    rw [show h / 2 - -h / 2 = h by ring] at hb
    calc (1 / h ^ 2) * _
        ≤ (1 / h ^ 2) * (11096 * f.bivariateSecondModulus h / h ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 11096 * f.bivariateSecondModulus h / h ^ 2 := by field_simp [hh.ne']
  · rw [hyy p, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2)]
    have hb := abs_double_integral_le_of_le hle
      (G := fun q ↦ (F (p.1 + q.1 + q.2, p.2 + h) - 2 * F (p.1 + q.1 + q.2, p.2) +
        F (p.1 + q.1 + q.2, p.2 - h)) / h ^ 2)
      (by fun_prop) (M := 11096 * f.bivariateSecondModulus h / h ^ 2) fun u1 hu1 u2 hu2 ↦ by
        rw [Set.uIcc_of_le hle] at hu1 hu2
        rw [abs_div, abs_of_pos (sq_pos_of_pos hh)]
        have hd := abs_bivariateHestenesExtension_secondDiff_y f (x := p.1 + u1 + u2)
          (by linarith [hp.1.1, hu1.1, hu2.1]) (by linarith [hp.1.2, hu1.2, hu2.2])
          (y := p.2) (v := h) (τ := h) (by rw [abs_of_pos hh]) (by linarith)
          (by rw [abs_of_pos hh]; linarith [hp.2.1]) (by rw [abs_of_pos hh]; linarith [hp.2.2])
        exact div_le_div_of_nonneg_right (hd.trans (by linarith)) (sq_nonneg h)
    rw [show h / 2 - -h / 2 = h by ring] at hb
    calc (1 / h ^ 2) * _
        ≤ (1 / h ^ 2) * (11096 * f.bivariateSecondModulus h / h ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 11096 * f.bivariateSecondModulus h / h ^ 2 := by field_simp [hh.ne']

private lemma abs_firstDeriv_1D_le {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt φ (ψ₁ t) t) (h2 : ∀ t, HasDerivAt ψ₁ (ψ₂ t) t)
    {B₀ B₂ : ℝ} (hB₀ : ∀ t ∈ unitInterval, |φ t| ≤ B₀)
    (hB₂ : ∀ t ∈ unitInterval, |ψ₂ t| ≤ B₂) {x : ℝ} (hx : x ∈ unitInterval) :
    |ψ₁ x| ≤ 4 * B₀ + B₂ := by
  let x' : ℝ := if x ≤ 1 / 2 then x + 1 / 2 else x - 1 / 2
  have hx' : x' ∈ unitInterval := by
    dsimp [x']; split_ifs <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hgap : max x x' - min x x' = 1 / 2 := by
    dsimp [x']; split_ifs with hle
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  have hab : min x x' < max x x' := by linarith
  have hmvt1 := exists_hasDerivAt_eq_slope φ ψ₁ hab
    (fun t _ ↦ (h1 t).continuousAt.continuousWithinAt) (fun t _ ↦ h1 t)
  obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt1
  have hξ_mem : ξ ∈ unitInterval :=
    ⟨(le_min hx.1 hx'.1).trans hξ.1.le, hξ.2.le.trans (max_le hx.2 hx'.2)⟩
  have hmin_mem : min x x' ∈ unitInterval := ⟨le_min hx.1 hx'.1, min_le_of_left_le hx.2⟩
  have hmax_mem : max x x' ∈ unitInterval := ⟨le_max_of_le_left hx.1, max_le hx.2 hx'.2⟩
  have hψ1_ξ : |ψ₁ ξ| ≤ 4 * B₀ := by
    rw [hξ_eq, abs_div, abs_of_pos (sub_pos.mpr hab), hgap]
    have hsub := abs_sub_le_add_abs (φ (max x x')) (φ (min x x'))
    linarith [hB₀ (max x x') hmax_mem, hB₀ (min x x') hmin_mem]
  have hmvt2 := (convex_uIcc x ξ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ₁) (f' := ψ₂) (C := B₂)
    (fun t _ ↦ (h2 t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      refine hB₂ t ?_
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hx.1.trans h1, h2.trans hξ_mem.2⟩
      · exact ⟨hξ_mem.1.trans h1, h2.trans hx.2⟩)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp_rw [Real.norm_eq_abs] at hmvt2
  have hxξ : |ξ - x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.2, hξ_mem.1], by linarith [hx.1, hξ_mem.2]⟩
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ x hx)
  have htri := abs_sub_abs_le_abs_sub (ψ₁ x) (ψ₁ ξ)
  rw [abs_sub_comm (ψ₁ x) (ψ₁ ξ)] at htri
  linarith [mul_le_mul_of_nonneg_left hxξ hB₂_nn]

private lemma abs_firstDeriv_le_of_contDiff_two {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {B₀ B₂ : ℝ} (hB₀ : ∀ p ∈ unitSquare, |G p| ≤ B₀)
    (hB₂ : ∀ p ∈ unitSquare,
      |fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0)) p (1, 0)| ≤ B₂ ∧
      |fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1)) p (0, 1)| ≤ B₂)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |fderiv ℝ G p (1, 0)| ≤ 4 * B₀ + B₂ ∧ |fderiv ℝ G p (0, 1)| ≤ 4 * B₀ + B₂ := by
  have h1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) le_rfl
  have h1x : Differentiable ℝ (fun q ↦ fderiv ℝ G q (1, 0)) :=
    (hfd.clm_apply contDiff_const).differentiable (by norm_num)
  have h1y : Differentiable ℝ (fun q ↦ fderiv ℝ G q (0, 1)) :=
    (hfd.clm_apply contDiff_const).differentiable (by norm_num)
  refine ⟨?_, ?_⟩
  · refine abs_firstDeriv_1D_le (φ := fun t ↦ G (t, p.2))
      (ψ₁ := fun t ↦ fderiv ℝ G (t, p.2) (1, 0))
      (ψ₂ := fun t ↦ fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0)) (t, p.2) (1, 0))
      (fun t ↦ by
        simpa [Function.comp_def] using ((h1 (t, p.2)).hasFDerivAt.comp t
          ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t p.2).hasFDerivAt)).hasDerivAt)
      (fun t ↦ by
        simpa [Function.comp_def] using ((h1x (t, p.2)).hasFDerivAt.comp t
          ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t p.2).hasFDerivAt)).hasDerivAt)
      (fun t ht ↦ hB₀ (t, p.2) ⟨ht, hp.2⟩)
      (fun t ht ↦ (hB₂ (t, p.2) ⟨ht, hp.2⟩).1) hp.1
  · refine abs_firstDeriv_1D_le (φ := fun s ↦ G (p.1, s))
      (ψ₁ := fun s ↦ fderiv ℝ G (p.1, s) (0, 1))
      (ψ₂ := fun s ↦ fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1)) (p.1, s) (0, 1))
      (fun s ↦ by
        simpa [Function.comp_def] using ((h1 (p.1, s)).hasFDerivAt.comp s
          ((hasDerivAt_const s p.1).hasFDerivAt.prodMk (hasDerivAt_id' s).hasFDerivAt)).hasDerivAt)
      (fun s ↦ by
        simpa [Function.comp_def] using ((h1y (p.1, s)).hasFDerivAt.comp s
          ((hasDerivAt_const s p.1).hasFDerivAt.prodMk (hasDerivAt_id' s).hasFDerivAt)).hasDerivAt)
      (fun s hs ↦ hB₀ (p.1, s) ⟨hp.1, hs⟩)
      (fun s hs ↦ (hB₂ (p.1, s) ⟨hp.1, hs⟩).2) hp.2

private lemma steklov2D_hestenes_deriv_bounds (f : C(unitInterval × unitInterval, ℝ))
    {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    let G := steklov2D (bivariateHestenesExtension f) h
    ContDiff ℝ 2 G ∧
      (∀ q ∈ unitSquare, |G q| ≤ 169 * ‖f‖) ∧
      (∀ q ∈ unitSquare,
        |fderiv ℝ G q (1, 0)| ≤ 4 * (169 * ‖f‖) + 11096 * f.bivariateSecondModulus h / h ^ 2 ∧
        |fderiv ℝ G q (0, 1)| ≤ 4 * (169 * ‖f‖) + 11096 * f.bivariateSecondModulus h / h ^ 2) ∧
      (∀ q ∈ unitSquare,
        |fderiv ℝ (fun r ↦ fderiv ℝ G r (1, 0)) q (1, 0)| ≤
          11096 * f.bivariateSecondModulus h / h ^ 2 ∧
        |fderiv ℝ (fun r ↦ fderiv ℝ G r (1, 0)) q (0, 1)| ≤
          11096 * f.bivariateSecondModulus h / h ^ 2 ∧
        |fderiv ℝ (fun r ↦ fderiv ℝ G r (0, 1)) q (0, 1)| ≤
          11096 * f.bivariateSecondModulus h / h ^ 2) := by
  have hF := continuous_bivariateHestenesExtension f
  have hC2 := (contDiff_two_steklov2D hF h).1
  have hB₀ : ∀ q ∈ unitSquare, |steklov2D (bivariateHestenesExtension f) h q| ≤ 169 * ‖f‖ :=
    fun q _ ↦ abs_steklov2D_le hF hh (abs_bivariateHestenesExtension_le f) q
  have hB₂ := fun (q : ℝ × ℝ) (hq : q ∈ unitSquare) ↦
    abs_secondDeriv_steklov2D_hestenesXY_le f hh hh8 hq
  have hB₁ := fun (q : ℝ × ℝ) (hq : q ∈ unitSquare) ↦
    abs_firstDeriv_le_of_contDiff_two hC2 hB₀
      (fun r hr ↦ ⟨(hB₂ r hr).1, (hB₂ r hr).2.2⟩) hq
  exact ⟨hC2, hB₀, hB₁, hB₂⟩

/-- Vanishing $K_2(f, 0) = 0$ on `C(unitInterval × unitInterval, ℝ)`. -/
@[simp, grind =]
theorem bivariatePeetreK2Functional_zero (f : C(unitInterval × unitInterval, ℝ)) :
    f.bivariatePeetreK2Functional 0 = 0 := by
  refine le_antisymm ?_ (f.bivariatePeetreK2Functional_nonneg le_rfl)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have htend : Tendsto (fun δ ↦ f.bivariateSecondModulus δ) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro η hη
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 3) (by positivity)
    refine ⟨δ / 2, half_pos hδ, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (f.bivariateSecondModulus_nonneg r)]
    rw [Real.dist_eq, sub_zero] at hr
    rcases le_or_gt r 0 with hr0 | hr_pos
    · rw [f.bivariateSecondModulus_of_nonpos hr0]; exact hη
    · rw [bivariateSecondModulus_def]
      refine (csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_).trans_lt
        (by linarith : η / 3 + η / 3 < η)
      rintro v (rfl | ⟨x, y, u, v', hx0, hx1, hx2, huv, rfl⟩)
      · positivity
      · have hstep : Real.sqrt (u ^ 2 + v' ^ 2) < δ :=
          huv.trans_lt (lt_of_le_of_lt (le_abs_self r) (by linarith))
        have hu_le : |u| ≤ Real.sqrt (u ^ 2 + v' ^ 2) :=
          (Real.sqrt_sq_eq_abs u).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v')))
        have hv_le : |v'| ≤ Real.sqrt (u ^ 2 + v' ^ 2) :=
          (Real.sqrt_sq_eq_abs v').symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u)))
        have d1 : dist ((⟨x + 2 * u, hx2.1⟩ : unitInterval), (⟨y + 2 * v', hx2.2⟩ : unitInterval))
            ((⟨x + u, hx1.1⟩ : unitInterval), (⟨y + v', hx1.2⟩ : unitInterval)) < δ := by
          rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [show x + 2 * u - (x + u) = u by ring,
            show y + 2 * v' - (y + v') = v' by ring]
          exact (max_le hu_le hv_le).trans_lt hstep
        have d2 : dist ((⟨x + u, hx1.1⟩ : unitInterval), (⟨y + v', hx1.2⟩ : unitInterval))
            ((⟨x, hx0.1⟩ : unitInterval), (⟨y, hx0.2⟩ : unitInterval)) < δ := by
          rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [add_sub_cancel_left]
          exact (max_le hu_le hv_le).trans_lt hstep
        have b1 := (huc d1).le
        have b2 := (huc d2).le
        rw [Real.dist_eq] at b1 b2
        have hid : f (⟨x + 2 * u, hx2.1⟩, ⟨y + 2 * v', hx2.2⟩) -
            2 * f (⟨x + u, hx1.1⟩, ⟨y + v', hx1.2⟩) + f (⟨x, hx0.1⟩, ⟨y, hx0.2⟩) =
            (f (⟨x + 2 * u, hx2.1⟩, ⟨y + 2 * v', hx2.2⟩) -
              f (⟨x + u, hx1.1⟩, ⟨y + v', hx1.2⟩)) -
            (f (⟨x + u, hx1.1⟩, ⟨y + v', hx1.2⟩) - f (⟨x, hx0.1⟩, ⟨y, hx0.2⟩)) := by ring
        rw [hid]
        exact (abs_sub_le_add_abs _ _).trans (add_le_add b1 b2)
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 2774) (by positivity)
  let h : ℝ := min (1 / 8) (η / 2)
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hh8 : h ≤ 1 / 8 := min_le_left _ _
  have hh_lt : dist h 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hmod_lt : f.bivariateSecondModulus h < ε / 2774 := by
    have hb := hη hh_lt
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (f.bivariateSecondModulus_nonneg h)] at hb
  obtain ⟨hC2, hB₀, hB₁, hB₂⟩ := steklov2D_hestenes_deriv_bounds f hh_pos hh8
  have hmod_nn := f.bivariateSecondModulus_nonneg h
  have h0_nn : 0 ≤ 169 * ‖f‖ := by positivity
  have h1_nn : 0 ≤ 4 * (169 * ‖f‖) + 11096 * f.bivariateSecondModulus h / h ^ 2 := by positivity
  have h2_nn : 0 ≤ 11096 * f.bivariateSecondModulus h / h ^ 2 := by positivity
  have hb := f.bivariatePeetreK2Functional_le_of_contDiff le_rfl
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2774) hmod_nn) h0_nn h1_nn h2_nn hC2
    (fun p ↦ (abs_sub_comm _ _).trans_le (abs_steklov2D_hestenesXY_sub_le f hh_pos hh8 p))
    hB₀ hB₁ hB₂
  linarith

private lemma bivariatePeetreK2Functional_le_steklov_bound
    (f : C(unitInterval × unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    f.bivariatePeetreK2Functional (h ^ 2) ≤
      58254 * f.bivariateSecondModulus h + 1521 * h ^ 2 * ‖f‖ := by
  obtain ⟨hC2, hB₀, hB₁, hB₂⟩ := steklov2D_hestenes_deriv_bounds f hh hh8
  have hmod_nn := f.bivariateSecondModulus_nonneg h
  have h0_nn : 0 ≤ 169 * ‖f‖ := by positivity
  have h1_nn : 0 ≤ 4 * (169 * ‖f‖) + 11096 * f.bivariateSecondModulus h / h ^ 2 := by positivity
  have h2_nn : 0 ≤ 11096 * f.bivariateSecondModulus h / h ^ 2 := by positivity
  have hb := f.bivariatePeetreK2Functional_le_of_contDiff (sq_nonneg h)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2774) hmod_nn) h0_nn h1_nn h2_nn hC2
    (fun p ↦ (abs_sub_comm _ _).trans_le (abs_steklov2D_hestenesXY_sub_le f hh hh8 p))
    hB₀ hB₁ hB₂
  have hsimp : 2774 * f.bivariateSecondModulus h +
      h ^ 2 * (169 * ‖f‖ + 2 * (4 * (169 * ‖f‖) + 11096 * f.bivariateSecondModulus h / h ^ 2) +
        3 * (11096 * f.bivariateSecondModulus h / h ^ 2)) =
      58254 * f.bivariateSecondModulus h + 1521 * h ^ 2 * ‖f‖ := by
    field_simp [hh.ne']; ring
  exact hb.trans_eq hsimp

private lemma bivariatePeetreK2Functional_le_norm (f : C(unitInterval × unitInterval, ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ) : f.bivariatePeetreK2Functional δ ≤ ‖f‖ := by
  rw [bivariatePeetreK2Functional_def]
  have hbdd : BddBelow {r : ℝ | ∃ (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare),
      r = ‖f - restrictUnitSquare g hg.continuousOn‖ + δ * bivariateC2Norm g hg} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg hδ (bivariateC2Norm_nonneg g hg))
  have hz : ContDiffOn ℝ 2 (0 : ℝ × ℝ → ℝ) unitSquare := contDiffOn_const
  refine (csInf_le hbdd ⟨0, hz, rfl⟩).trans ?_
  have h0 : restrictUnitSquare (0 : ℝ × ℝ → ℝ) hz.continuousOn = 0 := rfl
  rw [h0, bivariateC2Norm_zero, sub_zero, mul_zero, add_zero]

/-- Butzer–Berens upper bound relating Peetre's $K_2$-functional on $C([0, 1]^2, \mathbb{R})$ to
the bivariate second-order modulus of smoothness: for every $f \in C([0, 1]^2, \mathbb{R})$ and
$\delta \ge 0$,
$$K_2(f, \delta) \le 58254 \, \bigl(\omega_2(f; \sqrt{\delta}) +
\min(1, \delta)\,\|f\|_{C(I^2)}\bigr).$$ -/
theorem bivariatePeetreK2Functional_le_butzerBerens
    (f : C(unitInterval × unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    f.bivariatePeetreK2Functional δ ≤
      58254 * (f.bivariateSecondModulus (Real.sqrt δ) + min 1 δ * ‖f‖) := by
  have hmod_nn := f.bivariateSecondModulus_nonneg (Real.sqrt δ)
  have hmin_nn : 0 ≤ min 1 δ := le_min zero_le_one hδ
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · by_cases hδ64 : δ ≤ 1 / 64
    · let h : ℝ := Real.sqrt δ
      have hh : 0 < h := Real.sqrt_pos.mpr hδ_pos
      have hh_sq : h ^ 2 = δ := Real.sq_sqrt hδ
      have hh8 : h ≤ 1 / 8 := by
        simpa [h, show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
          using Real.sqrt_le_sqrt hδ64
      have hb := bivariatePeetreK2Functional_le_steklov_bound f hh hh8
      rw [hh_sq] at hb
      have hmin : min 1 δ = δ := min_eq_right (by linarith)
      rw [hmin]
      nlinarith [norm_nonneg f]
    · have hgt : 1 / 64 < δ := not_le.mp hδ64
      have hb := bivariatePeetreK2Functional_le_norm f hδ
      have hmin64 : 1 ≤ 64 * min 1 δ := by
        rcases le_total 1 δ with h1 | h1
        · rw [min_eq_left h1]; norm_num
        · rw [min_eq_right h1]; linarith
      nlinarith [norm_nonneg f]

private lemma norm_sub_chord_1D_le {ψ : C(unitInterval, ℝ)} {M : ℝ}
    (hψ : ∀ t u : ℝ, (ht0 : t ∈ unitInterval) → (ht1 : t + u ∈ unitInterval) →
      (ht2 : t + 2 * u ∈ unitInterval) →
      |ψ ⟨t + 2 * u, ht2⟩ - 2 * ψ ⟨t + u, ht1⟩ + ψ ⟨t, ht0⟩| ≤ M)
    (x : unitInterval) :
    |ψ x - ((1 - (x : ℝ)) * ψ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ +
      (x : ℝ) * ψ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩)| ≤ M := by
  let y₀ : ℝ := ψ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let y₁ : ℝ := ψ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let g : C(unitInterval, ℝ) := ⟨fun t ↦ ψ t - ((1 - (t : ℝ)) * y₀ + (t : ℝ) * y₁), by fun_prop⟩
  have hg0 : g ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by simp [g, y₀]
  have hg1 : g ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by simp [g, y₁]
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    g.continuous.abs.continuousOn
  have hmax_le : |g x₀| ≤ M := by
    rcases le_or_gt (x₀ : ℝ) (1 / 2) with hle | hgt
    · have m0 : (0 : ℝ) ∈ unitInterval := Set.left_mem_Icc.mpr zero_le_one
      have m1 : (0 : ℝ) + (x₀ : ℝ) ∈ unitInterval := ⟨by linarith [x₀.property.1], by linarith⟩
      have m2 : (0 : ℝ) + 2 * (x₀ : ℝ) ∈ unitInterval := ⟨by linarith [x₀.property.1], by linarith⟩
      have hb := hψ 0 (x₀ : ℝ) m0 m1 m2
      have h2x : |g ⟨0 + 2 * (x₀ : ℝ), m2⟩| ≤ |g x₀| := hx₀_max (Set.mem_univ _)
      have hid : g ⟨0 + 2 * (x₀ : ℝ), m2⟩ - 2 * g x₀ + g ⟨0, m0⟩ =
          ψ ⟨0 + 2 * (x₀ : ℝ), m2⟩ - 2 * ψ ⟨0 + (x₀ : ℝ), m1⟩ + ψ ⟨0, m0⟩ := by
        simp only [g, ContinuousMap.coe_mk,
          show (⟨0 + (x₀ : ℝ), m1⟩ : unitInterval) = x₀ from Subtype.ext (by ring)]
        ring
      rw [← hid, hg0, add_zero] at hb
      have htri := abs_sub_abs_le_abs_sub (2 * g x₀) (g ⟨0 + 2 * (x₀ : ℝ), m2⟩)
      rw [abs_mul, abs_of_nonneg zero_le_two, abs_sub_comm] at htri
      linarith
    · let u : ℝ := 1 - (x₀ : ℝ)
      have m0 : 1 - 2 * u ∈ unitInterval :=
        ⟨by dsimp [u]; linarith [x₀.property.1, x₀.property.2], by dsimp [u]; linarith
            [x₀.property.1, x₀.property.2]⟩
      have m1 : (1 - 2 * u) + u ∈ unitInterval :=
        ⟨by dsimp [u]; linarith [x₀.property.1, x₀.property.2], by dsimp [u]; linarith
            [x₀.property.1, x₀.property.2]⟩
      have m2 : (1 - 2 * u) + 2 * u ∈ unitInterval :=
        ⟨by dsimp [u]; linarith [x₀.property.1, x₀.property.2], by dsimp [u]; linarith
            [x₀.property.1, x₀.property.2]⟩
      have hb := hψ (1 - 2 * u) u m0 m1 m2
      have h2u : |g ⟨1 - 2 * u, m0⟩| ≤ |g x₀| := hx₀_max (Set.mem_univ _)
      have hid : g ⟨(1 - 2 * u) + 2 * u, m2⟩ - 2 * g x₀ + g ⟨1 - 2 * u, m0⟩ =
          ψ ⟨(1 - 2 * u) + 2 * u, m2⟩ - 2 * ψ ⟨(1 - 2 * u) + u, m1⟩ + ψ ⟨1 - 2 * u, m0⟩ := by
        simp only [g, ContinuousMap.coe_mk,
          show (⟨(1 - 2 * u) + u, m1⟩ : unitInterval) = x₀ from
            Subtype.ext (by dsimp [u]; ring)]
        ring
      have h1_eq : (⟨(1 - 2 * u) + 2 * u, m2⟩ : unitInterval) =
          ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by ring)
      rw [← hid, h1_eq, hg1, zero_sub] at hb
      have htri := abs_sub_abs_le_abs_sub (2 * g x₀) (g ⟨1 - 2 * u, m0⟩)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      have heq : |-(2 * g x₀) + g ⟨1 - 2 * u, m0⟩| = |2 * g x₀ - g ⟨1 - 2 * u, m0⟩| := by
        rw [← abs_neg]; congr 1; ring
      rw [heq] at hb
      linarith
  exact (hx₀_max (Set.mem_univ x)).trans hmax_le

private lemma norm_sub_bivariateAffine_le (f : C(unitInterval × unitInterval, ℝ)) :
    let a : ℝ := f (1, 0) - f (0, 0)
    let b : ℝ := f (0, 1) - f (0, 0)
    let c : ℝ := f (0, 0)
    let f₀ : C(unitInterval × unitInterval, ℝ) :=
      ⟨fun p ↦ f p - (a * p.1 + b * p.2 + c), by fun_prop⟩
    ‖f₀‖ ≤ 4 * f.bivariateSecondModulus 1 := by
  intro a b c f₀
  have hmod : ∀ r, f₀.bivariateSecondModulus r = f.bivariateSecondModulus r := fun r ↦ by
    convert f.bivariateSecondModulus_sub_affine a b c r using 2
  set M := f.bivariateSecondModulus 1
  have hM_nn : 0 ≤ M := f.bivariateSecondModulus_nonneg 1
  have h00 : f₀ (0, 0) = 0 := by simp [f₀, c]
  have h10 : f₀ (1, 0) = 0 := by simp [f₀, a, c]
  have h01 : f₀ (0, 1) = 0 := by simp [f₀, b, c]
  have hmid : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h11 : |f₀ (1, 1)| ≤ 2 * M := by
    have hstep : Real.sqrt ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ≤ 1 := by
      have hsq : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq zero_le_one)
    have hstep' : Real.sqrt ((-1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ≤ 1 := by
      have hsq : (-1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq zero_le_one)
    have h0_mem : (0 : ℝ) ∈ unitInterval := Set.left_mem_Icc.mpr zero_le_one
    have h1_mem : (1 : ℝ) ∈ unitInterval := Set.right_mem_Icc.mpr zero_le_one
    have h0h : (0 : ℝ) + 1 / 2 ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have h01_mem : (0 : ℝ) + 2 * (1 / 2) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have h1nh : (1 : ℝ) + (-1 / 2) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have h10_mem : (1 : ℝ) + 2 * (-1 / 2) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have d1 := f₀.abs_bivariateSecondDiff_le (x := 0) (y := 0) (u := 1 / 2) (v := 1 / 2)
      ⟨h0_mem, h0_mem⟩ ⟨h0h, h0h⟩ ⟨h01_mem, h01_mem⟩ hstep
    have d2 := f₀.abs_bivariateSecondDiff_le (x := 1) (y := 0) (u := -1 / 2) (v := 1 / 2)
      ⟨h1_mem, h0_mem⟩ ⟨h1nh, h0h⟩ ⟨h10_mem, h01_mem⟩ hstep'
    rw [hmod] at d1 d2
    have e00 : ((⟨0, h0_mem⟩, ⟨0, h0_mem⟩) : unitInterval × unitInterval) = (0, 0) := rfl
    have e10 : ((⟨1, h1_mem⟩, ⟨0, h0_mem⟩) : unitInterval × unitInterval) = (1, 0) := rfl
    have e01 : ((⟨0 + 2 * (1 / 2), h01_mem⟩, ⟨0 + 2 * (1 / 2), h01_mem⟩) :
        unitInterval × unitInterval) = (1, 1) :=
      Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num))
    have e01' : ((⟨1 + 2 * (-1 / 2), h10_mem⟩, ⟨0 + 2 * (1 / 2), h01_mem⟩) :
        unitInterval × unitInterval) = (0, 1) :=
      Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num))
    have em1 : ((⟨0 + (1 / 2 : ℝ), h0h⟩, ⟨0 + (1 / 2 : ℝ), h0h⟩) :
        unitInterval × unitInterval) = (⟨1 / 2, hmid⟩, ⟨1 / 2, hmid⟩) :=
      Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num))
    have em2 : ((⟨1 + (-1 / 2 : ℝ), h1nh⟩, ⟨0 + (1 / 2 : ℝ), h0h⟩) :
        unitInterval × unitInterval) = (⟨1 / 2, hmid⟩, ⟨1 / 2, hmid⟩) :=
      Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num))
    rw [e01, em1, e00, h00, add_zero] at d1
    rw [e01', em2, e10, h01, h10, zero_sub, add_zero, abs_neg] at d2
    have h11_tri := abs_add_le
      (f₀ (1, 1) - 2 * f₀ (⟨1 / 2, hmid⟩, ⟨1 / 2, hmid⟩))
      (2 * f₀ (⟨1 / 2, hmid⟩, ⟨1 / 2, hmid⟩))
    rw [sub_add_cancel] at h11_tri
    exact h11_tri.trans ((add_le_add d1 d2).trans_eq (two_mul M).symm)
  have hhoriz : ∀ (y : unitInterval) (x : unitInterval),
      |f₀ (x, y) - ((1 - (x : ℝ)) * f₀ (0, y) + (x : ℝ) * f₀ (1, y))| ≤ M := fun y x ↦ by
    refine norm_sub_chord_1D_le (ψ := ⟨fun t ↦ f₀ (t, y), by fun_prop⟩)
      (fun t u ht0 ht1 ht2 ↦ ?_) x
    have hu : |u| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht0.2, ht1.1], by linarith [ht0.1, ht1.2]⟩
    have hstep : Real.sqrt (u ^ 2 + (0 : ℝ) ^ 2) ≤ 1 := by
      simpa [Real.sqrt_sq_eq_abs] using hu
    have hy1 : (y : ℝ) + 0 ∈ unitInterval := by simp [y.property]
    have hy2 : (y : ℝ) + 2 * 0 ∈ unitInterval := by simp [y.property]
    have hb := f₀.abs_bivariateSecondDiff_le (x := t) (y := y) (u := u) (v := 0)
      ⟨ht0, y.property⟩ ⟨ht1, hy1⟩ ⟨ht2, hy2⟩ hstep
    rw [hmod] at hb
    refine (le_trans (le_of_eq ?_) hb)
    congr 1
    have eq1 : ((⟨t + 2 * u, ht2⟩, ⟨(y : ℝ) + 2 * 0, hy2⟩) :
        unitInterval × unitInterval) = (⟨t + 2 * u, ht2⟩, y) :=
      Prod.ext rfl (Subtype.ext (by ring))
    have eq2 : ((⟨t + u, ht1⟩, ⟨(y : ℝ) + 0, hy1⟩) :
        unitInterval × unitInterval) = (⟨t + u, ht1⟩, y) :=
      Prod.ext rfl (Subtype.ext (by ring))
    rw [eq1, eq2]
    rfl
  have hbot : ∀ x : unitInterval, |f₀ (x, 0)| ≤ M := fun x ↦ by
    have hb := hhoriz ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ x
    have ex : (x, (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (x, 0) := rfl
    have e0 : ((0 : unitInterval),
        (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (0, 0) := rfl
    have e1 : ((1 : unitInterval),
        (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (1, 0) := rfl
    simpa [ex, e0, e1, h00, h10] using hb
  have htop : ∀ x : unitInterval, |f₀ (x, 1)| ≤ 3 * M := fun x ↦ by
    have hb := hhoriz ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ x
    have ex : (x, (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (x, 1) := rfl
    have e0 : ((0 : unitInterval),
        (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (0, 1) := rfl
    have e1 : ((1 : unitInterval),
        (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (1, 1) := rfl
    rw [ex, e0, e1, h01, mul_zero, zero_add] at hb
    have htri := abs_sub_abs_le_abs_sub (f₀ (x, 1)) ((x : ℝ) * f₀ (1, 1))
    rw [abs_mul, abs_of_nonneg x.property.1] at htri
    have hxm : (x : ℝ) * |f₀ (1, 1)| ≤ 1 * (2 * M) :=
      mul_le_mul x.property.2 h11 (abs_nonneg _) zero_le_one
    linarith
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨x, y⟩
  rw [Real.norm_eq_abs]
  have hvert := norm_sub_chord_1D_le (ψ := ⟨fun s ↦ f₀ (x, s), by fun_prop⟩) (M := M)
    (fun s v hs0 hs1 hs2 ↦ ?_) y
  · simp only [ContinuousMap.coe_mk] at hvert
    have e0 : (x, (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (x, 0) := rfl
    have e1 : (x, (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : unitInterval)) = (x, 1) := rfl
    rw [e0, e1] at hvert
    have hchord : |(1 - (y : ℝ)) * f₀ (x, 0) + (y : ℝ) * f₀ (x, 1)| ≤
        (1 - (y : ℝ)) * M + (y : ℝ) * (3 * M) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr y.property.2)]
        exact mul_le_mul_of_nonneg_left (hbot x) (sub_nonneg.mpr y.property.2)
      · rw [abs_mul, abs_of_nonneg y.property.1]
        exact mul_le_mul_of_nonneg_left (htop x) y.property.1
    have hcomb : (1 - (y : ℝ)) * M + (y : ℝ) * (3 * M) ≤ 3 * M := by
        nlinarith [y.property.1, y.property.2]
    calc |f₀ (x, y)|
        = |(f₀ (x, y) - ((1 - (y : ℝ)) * f₀ (x, 0) + (y : ℝ) * f₀ (x, 1))) +
            ((1 - (y : ℝ)) * f₀ (x, 0) + (y : ℝ) * f₀ (x, 1))| := by ring_nf
      _ ≤ |f₀ (x, y) - ((1 - (y : ℝ)) * f₀ (x, 0) + (y : ℝ) * f₀ (x, 1))| +
            |(1 - (y : ℝ)) * f₀ (x, 0) + (y : ℝ) * f₀ (x, 1)| := abs_add_le _ _
      _ ≤ M + ((1 - (y : ℝ)) * M + (y : ℝ) * (3 * M)) := add_le_add hvert hchord
      _ ≤ M + 3 * M := add_le_add le_rfl hcomb
      _ = 4 * M := by ring
  · have hv : |v| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs0.2, hs1.1], by linarith [hs0.1, hs1.2]⟩
    have hstep : Real.sqrt ((0 : ℝ) ^ 2 + v ^ 2) ≤ 1 := by
      simpa [Real.sqrt_sq_eq_abs] using hv
    have hx1 : (x : ℝ) + 0 ∈ unitInterval := by simp [x.property]
    have hx2 : (x : ℝ) + 2 * 0 ∈ unitInterval := by simp [x.property]
    have hb := f₀.abs_bivariateSecondDiff_le (x := x) (y := s) (u := 0) (v := v)
      ⟨x.property, hs0⟩ ⟨hx1, hs1⟩ ⟨hx2, hs2⟩ hstep
    rw [hmod] at hb
    refine (le_trans (le_of_eq ?_) hb)
    congr 1
    have eq1 : ((⟨(x : ℝ) + 2 * 0, hx2⟩, ⟨s + 2 * v, hs2⟩) :
        unitInterval × unitInterval) = (x, ⟨s + 2 * v, hs2⟩) :=
      Prod.ext (Subtype.ext (by ring)) rfl
    have eq2 : ((⟨(x : ℝ) + 0, hx1⟩, ⟨s + v, hs1⟩) :
        unitInterval × unitInterval) = (x, ⟨s + v, hs1⟩) :=
      Prod.ext (Subtype.ext (by ring)) rfl
    rw [eq1, eq2]
    rfl

/-- Affine-subtracted DeVore–Lorentz upper bound on `C(unitInterval × unitInterval, ℝ)`: for every
$f \in C([0, 1]^2, \mathbb{R})$ and $\delta > 0$, subtracting a suitable affine function
$L(x, y) = a x + b y + c$ eliminates $\|f\|_{C(I^2)}$ from the Butzer–Berens bound, yielding
$g \in C^2(I^2)$ with
$$\|f - L|_{I^2} - g\|_{C(I^2)} + \delta \|g\|_{C^2(I^2)} \le
70422 \, \omega_2(f; \sqrt{\delta}).$$ -/
theorem exists_affine_bivariatePeetreK2Functional_le
    (f : C(unitInterval × unitInterval, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a b c : ℝ) (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare),
      ∀ p : unitInterval × unitInterval,
        |f p - (a * p.1 + b * p.2 + c) - g (p.1, p.2)| +
          δ * bivariateC2Norm g hg ≤
        70422 * f.bivariateSecondModulus (Real.sqrt δ) := by
  let a : ℝ := f (1, 0) - f (0, 0)
  let b : ℝ := f (0, 1) - f (0, 0)
  let c : ℝ := f (0, 0)
  let f₀ : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p ↦ f p - (a * p.1 + b * p.2 + c), by fun_prop⟩
  have hf₀_norm : ‖f₀‖ ≤ 4 * f.bivariateSecondModulus 1 := norm_sub_bivariateAffine_le f
  have hmod₀ : ∀ r, f₀.bivariateSecondModulus r = f.bivariateSecondModulus r := fun r ↦ by
    convert f.bivariateSecondModulus_sub_affine a b c r using 2
  let h : ℝ := Real.sqrt δ
  have hh : 0 < h := Real.sqrt_pos.mpr hδ
  have hh_sq : h ^ 2 = δ := Real.sq_sqrt hδ.le
  have hdil : f.bivariateSecondModulus 1 ≤ (1 + 1 / h) ^ 2 * f.bivariateSecondModulus h := by
    have hmul := f.bivariateSecondModulus_mul_le (lam := 1 / h) (δ := h) (by positivity) hh
    rwa [one_div_mul_cancel hh.ne'] at hmul
  by_cases hh8 : h ≤ 1 / 8
  · obtain ⟨hC2, hB₀, hB₁, hB₂⟩ := steklov2D_hestenes_deriv_bounds f₀ hh hh8
    let S : ℝ × ℝ → ℝ := steklov2D (bivariateHestenesExtension f₀) h
    have hSC2 : ContDiff ℝ 2 S := hC2
    refine ⟨a, b, c, S, hSC2.contDiffOn, fun p ↦ ?_⟩
    have hpt :
        |f p - (a * p.1 + b * p.2 + c) - S (p.1, p.2)| ≤
          2774 * f.bivariateSecondModulus h := by
      rw [abs_sub_comm, ← hmod₀ h]
      exact abs_steklov2D_hestenesXY_sub_le f₀ hh hh8 p
    have hc2 :
        bivariateC2Norm S hSC2.contDiffOn ≤
          1521 * ‖f₀‖ + 55480 * f.bivariateSecondModulus h / h ^ 2 := by
      have hf_mod_nn : 0 ≤ f.bivariateSecondModulus h := f.bivariateSecondModulus_nonneg h
      have n0 : ‖restrictUnitSquare S hSC2.contDiffOn.continuousOn‖ ≤ 169 * ‖f₀‖ := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro q; simpa [S, Real.norm_eq_abs] using hB₀ (q.1, q.2) ⟨q.1.property, q.2.property⟩
      have nx : ‖restrictUnitSquare (bivariatePartialX S)
          (continuousOn_bivariatePartialX hSC2.contDiffOn)‖ ≤
          4 * (169 * ‖f₀‖) + 11096 * f.bivariateSecondModulus h / h ^ 2 := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro q
        rw [restrictUnitSquare_apply, Real.norm_eq_abs,
          (partial_eq_of_contDiff_two hSC2 ⟨q.1.property, q.2.property⟩).1, ← hmod₀ h]
        exact (hB₁ (q.1, q.2) ⟨q.1.property, q.2.property⟩).1
      have ny : ‖restrictUnitSquare (bivariatePartialY S)
          (continuousOn_bivariatePartialY hSC2.contDiffOn)‖ ≤
          4 * (169 * ‖f₀‖) + 11096 * f.bivariateSecondModulus h / h ^ 2 := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro q
        rw [restrictUnitSquare_apply, Real.norm_eq_abs,
          (partial_eq_of_contDiff_two hSC2 ⟨q.1.property, q.2.property⟩).2.1, ← hmod₀ h]
        exact (hB₁ (q.1, q.2) ⟨q.1.property, q.2.property⟩).2
      have nxx : ‖restrictUnitSquare (bivariatePartialXX S)
          (continuousOn_bivariatePartialXX hSC2.contDiffOn)‖ ≤
          11096 * f.bivariateSecondModulus h / h ^ 2 := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro q
        rw [restrictUnitSquare_apply, Real.norm_eq_abs,
          (partial_eq_of_contDiff_two hSC2 ⟨q.1.property, q.2.property⟩).2.2.1, ← hmod₀ h]
        exact (hB₂ (q.1, q.2) ⟨q.1.property, q.2.property⟩).1
      have nxy : ‖restrictUnitSquare (bivariatePartialXY S)
          (continuousOn_bivariatePartialXY hSC2.contDiffOn)‖ ≤
          11096 * f.bivariateSecondModulus h / h ^ 2 := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro q
        rw [restrictUnitSquare_apply, Real.norm_eq_abs,
          (partial_eq_of_contDiff_two hSC2 ⟨q.1.property, q.2.property⟩).2.2.2.1, ← hmod₀ h]
        exact (hB₂ (q.1, q.2) ⟨q.1.property, q.2.property⟩).2.1
      have nyy : ‖restrictUnitSquare (bivariatePartialYY S)
          (continuousOn_bivariatePartialYY hSC2.contDiffOn)‖ ≤
          11096 * f.bivariateSecondModulus h / h ^ 2 := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro q
        rw [restrictUnitSquare_apply, Real.norm_eq_abs,
          (partial_eq_of_contDiff_two hSC2 ⟨q.1.property, q.2.property⟩).2.2.2.2, ← hmod₀ h]
        exact (hB₂ (q.1, q.2) ⟨q.1.property, q.2.property⟩).2.2
      calc bivariateC2Norm S hSC2.contDiffOn
          = ‖restrictUnitSquare S hSC2.contDiffOn.continuousOn‖ +
              ‖restrictUnitSquare (bivariatePartialX S)
                (continuousOn_bivariatePartialX hSC2.contDiffOn)‖ +
              ‖restrictUnitSquare (bivariatePartialY S)
                (continuousOn_bivariatePartialY hSC2.contDiffOn)‖ +
              ‖restrictUnitSquare (bivariatePartialXX S)
                (continuousOn_bivariatePartialXX hSC2.contDiffOn)‖ +
              ‖restrictUnitSquare (bivariatePartialXY S)
                (continuousOn_bivariatePartialXY hSC2.contDiffOn)‖ +
              ‖restrictUnitSquare (bivariatePartialYY S)
                (continuousOn_bivariatePartialYY hSC2.contDiffOn)‖ :=
            bivariateC2Norm_def S hSC2.contDiffOn
        _ ≤ 169 * ‖f₀‖ +
              (4 * (169 * ‖f₀‖) + 11096 * f.bivariateSecondModulus h / h ^ 2) +
              (4 * (169 * ‖f₀‖) + 11096 * f.bivariateSecondModulus h / h ^ 2) +
              11096 * f.bivariateSecondModulus h / h ^ 2 +
              11096 * f.bivariateSecondModulus h / h ^ 2 +
              11096 * f.bivariateSecondModulus h / h ^ 2 := by gcongr
        _ = 1521 * ‖f₀‖ + 55480 * f.bivariateSecondModulus h / h ^ 2 := by ring
    have hsq_dil : h ^ 2 * f.bivariateSecondModulus 1 ≤ 2 * f.bivariateSecondModulus h := by
      have h1 : h ^ 2 * ((1 + 1 / h) ^ 2 * f.bivariateSecondModulus h) =
          (h + 1) ^ 2 * f.bivariateSecondModulus h := by field_simp [hh.ne']
      have h2 : (h + 1) ^ 2 ≤ 2 := by nlinarith
      calc h ^ 2 * f.bivariateSecondModulus 1
          ≤ h ^ 2 * ((1 + 1 / h) ^ 2 * f.bivariateSecondModulus h) :=
            mul_le_mul_of_nonneg_left hdil (sq_nonneg h)
        _ = (h + 1) ^ 2 * f.bivariateSecondModulus h := h1
        _ ≤ 2 * f.bivariateSecondModulus h :=
            mul_le_mul_of_nonneg_right h2 (f.bivariateSecondModulus_nonneg h)
    have hterm : δ * bivariateC2Norm S hSC2.contDiffOn ≤ 67648 * f.bivariateSecondModulus h := by
      rw [← hh_sq]
      calc h ^ 2 * bivariateC2Norm S hSC2.contDiffOn
          ≤ h ^ 2 * (1521 * ‖f₀‖ + 55480 * f.bivariateSecondModulus h / h ^ 2) :=
            mul_le_mul_of_nonneg_left hc2 (sq_nonneg h)
        _ = 1521 * (h ^ 2 * ‖f₀‖) + 55480 * f.bivariateSecondModulus h := by
            field_simp [hh.ne']
        _ ≤ 1521 * (4 * (h ^ 2 * f.bivariateSecondModulus 1)) +
            55480 * f.bivariateSecondModulus h := by nlinarith [sq_nonneg h, hf₀_norm]
        _ ≤ 1521 * (4 * (2 * f.bivariateSecondModulus h)) +
            55480 * f.bivariateSecondModulus h := by nlinarith
        _ = 67648 * f.bivariateSecondModulus h := by ring
    linarith
  · have hgt : 1 / 8 < h := not_le.mp hh8
    have hinv : 1 / h < 8 := by
      simpa [one_div_one_div] using one_div_lt_one_div_of_lt (by norm_num) hgt
    have hdil81 : f.bivariateSecondModulus 1 ≤ 81 * f.bivariateSecondModulus h := by
      have hsq : (1 + 1 / h) ^ 2 ≤ (1 + 8) ^ 2 := by nlinarith [one_div_pos.mpr hh]
      exact hdil.trans
        ((mul_le_mul_of_nonneg_right hsq (f.bivariateSecondModulus_nonneg h)).trans_eq
          (by norm_num))
    refine ⟨a, b, c, 0, contDiffOn_const, fun p ↦ ?_⟩
    have hpt : |f p - (a * p.1 + b * p.2 + c) - (0 : ℝ)| ≤
        324 * f.bivariateSecondModulus h := by
      rw [sub_zero]
      have hp_le : |f₀ p| ≤ ‖f₀‖ := by simpa [Real.norm_eq_abs] using f₀.norm_coe_le_norm p
      exact hp_le.trans (hf₀_norm.trans (by linarith))
    rw [bivariateC2Norm_zero, mul_zero, add_zero]
    exact hpt.trans (by linarith [f.bivariateSecondModulus_nonneg h])

/-- Nontriviality and vanishing witnesses on `C(unitInterval × unitInterval, ℝ)`: $f(x, y) = x^2$
has strictly positive bivariate second-order modulus at scale $1/4$, while the zero function has
vanishing Peetre $K_2$-functional for every $\delta \ge 0$. -/
theorem exists_nontrivial_bivariateModulus_witness :
    (∃ f : C(unitInterval × unitInterval, ℝ), 0 < f.bivariateSecondModulus (1 / 4)) ∧
    (∃ g : C(unitInterval × unitInterval, ℝ), ∀ δ : ℝ, 0 ≤ δ →
      g.bivariatePeetreK2Functional δ = 0) := by
  refine ⟨⟨⟨fun p ↦ (p.1 : ℝ) ^ 2, by fun_prop⟩, ?_⟩, ⟨0, fun δ hδ ↦ ?_⟩⟩
  · have hstep : Real.sqrt ((1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ≤ 1 / 4 := by
      have hsq : (1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have h0 : (0 : ℝ) ∈ unitInterval := Set.left_mem_Icc.mpr zero_le_one
    have h1 : (0 : ℝ) + (1 / 4 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have h2 : (0 : ℝ) + 2 * (1 / 4 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have hy1 : (0 : ℝ) + (0 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have hy2 : (0 : ℝ) + 2 * (0 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have hb := (⟨fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) ^ 2,
      by fun_prop⟩ : C(unitInterval × unitInterval, ℝ)).abs_bivariateSecondDiff_le
      (x := 0) (y := 0) (u := 1 / 4) (v := 0) ⟨h0, h0⟩ ⟨h1, hy1⟩ ⟨h2, hy2⟩ hstep
    simp only [ContinuousMap.coe_mk] at hb; norm_num at hb; linarith
  · have hb :=
      (0 : C(unitInterval × unitInterval, ℝ)).bivariatePeetreK2Functional_le_butzerBerens hδ
    have h0mod : (0 : C(unitInterval × unitInterval, ℝ)).bivariateSecondModulus (Real.sqrt δ) =
        0 := by
      refine le_antisymm ?_
        ((0 : C(unitInterval × unitInterval, ℝ)).bivariateSecondModulus_nonneg _)
      simpa using
        (0 : C(unitInterval × unitInterval, ℝ)).bivariateSecondModulus_le_four_mul_norm
          (Real.sqrt δ)
    rw [h0mod, norm_zero, mul_zero, add_zero, mul_zero] at hb
    exact le_antisymm hb
      ((0 : C(unitInterval × unitInterval, ℝ)).bivariatePeetreK2Functional_nonneg hδ)

end BivariateSteklovAndEquivalence

end ContinuousMap
