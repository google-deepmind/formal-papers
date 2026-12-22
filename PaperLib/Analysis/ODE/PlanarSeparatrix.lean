module

public import PaperLib.Analysis.ODE.BriotBouquet

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Analytic.Hadamard

/-!
# Planar Singular ODEs and Saddle Separatrices

Local analytic and $C^1$ theory of planar singular first-order ordinary differential equations
$$
  G(x, y)\,y'(x) = F(x, y)
$$
near an isolated equilibrium $(x_0, y_0)$ where $F(x_0, y_0) = G(x_0, y_0) = 0$ with linearization
$DG(x_0, y_0)(u, v) = a u + b v$ and $DF(x_0, y_0)(u, v) = c u + d v$. For any characteristic
slope $m$ solving $b m^2 + (a - d) m - c = 0$ with nonzero directional eigenvalue
$\lambda_{\mathrm{dir}} = a + b m$, the transverse eigenvalue is $\lambda_{\mathrm{trans}} =
d - b m$ and the characteristic ratio is $\beta = (d - b m) / (a + b m)$.

## Main declarations

- `ODE.IsPlanarSingularSol` (`isPlanarSingularSol_def`, `isPlanarSingularSol_iff`, `.analyticAt`,
  `.eval`, `.deriv`, `.eventually_eq`, `.congr_of_eventuallyEq`).
- `ODE.exists_unique_analyticAt_planarSingularODE`,
  `ODE.exists_unique_analyticAt_planarSaddle_separatrix`.
- `ODE.eventuallyEq_nhdsWithin_Ioi_of_planarSaddle`,
  `ODE.eventuallyEq_nhdsWithin_Iio_of_planarSaddle`.
- Saddle witnesses: `ODE.isPlanarSingularSol_saddle_witness`,
  `ODE.not_isPlanarSingularSol_saddle_zero`, `ODE.eventuallyEq_saddle_witness_Ioi`.

## References

* Fabio Nunes da Silva, Keti Tenenblat, *Soliton Solutions to the Curve Shortening Flow on the
  2-dimensional hyperbolic plane*, arXiv:2101.07916 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace ODE

/-! ### 1. Planar Analytic Singular ODE Solution Predicate and API -/

/-- A function `y : ℝ → ℝ` is a real-analytic solution of the planar singular ODE
`G(x, y) * y'(x) = F(x, y)` through `(x₀, y₀)` with slope `m` if `y` is real-analytic at `x₀`,
`y x₀ = y₀`, `deriv y x₀ = m`, and `G (x, y x) * deriv y x = F (x, y x)` on a neighborhood of
`x₀`. -/
def IsPlanarSingularSol (F G : ℝ × ℝ → ℝ) (x₀ y₀ m : ℝ) (y : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ y x₀ ∧ y x₀ = y₀ ∧ deriv y x₀ = m ∧
    ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x)

theorem isPlanarSingularSol_def (F G : ℝ × ℝ → ℝ) (x₀ y₀ m : ℝ) (y : ℝ → ℝ) :
    IsPlanarSingularSol F G x₀ y₀ m y =
      (AnalyticAt ℝ y x₀ ∧ y x₀ = y₀ ∧ deriv y x₀ = m ∧
        ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x)) := rfl

@[simp, grind =]
theorem isPlanarSingularSol_iff {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ} :
    IsPlanarSingularSol F G x₀ y₀ m y ↔
      AnalyticAt ℝ y x₀ ∧ y x₀ = y₀ ∧ deriv y x₀ = m ∧
        ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x) := Iff.rfl

theorem IsPlanarSingularSol.analyticAt {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarSingularSol F G x₀ y₀ m y) : AnalyticAt ℝ y x₀ := hy.1

theorem IsPlanarSingularSol.eval {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarSingularSol F G x₀ y₀ m y) : y x₀ = y₀ := hy.2.1

theorem IsPlanarSingularSol.deriv {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarSingularSol F G x₀ y₀ m y) : _root_.deriv y x₀ = m := hy.2.2.1

theorem IsPlanarSingularSol.eventually_eq {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarSingularSol F G x₀ y₀ m y) :
    ∀ᶠ x in 𝓝 x₀, G (x, y x) * _root_.deriv y x = F (x, y x) := hy.2.2.2

/-- Being a real-analytic solution of a planar singular ODE depends only on the germ at `x₀`. -/
theorem IsPlanarSingularSol.congr_of_eventuallyEq {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y y' : ℝ → ℝ}
    (hy : IsPlanarSingularSol F G x₀ y₀ m y) (hyy' : y' =ᶠ[𝓝 x₀] y) :
    IsPlanarSingularSol F G x₀ y₀ m y' := by
  refine ⟨hy.analyticAt.congr hyy'.symm, hyy'.eq_of_nhds.trans hy.eval,
    hyy'.deriv.eq_of_nhds.trans hy.deriv, ?_⟩
  filter_upwards [hy.eventually_eq, hyy', hyy'.deriv] with x hx hyx hdx
  rw [hyx, hdx, hx]

/-! ### 2. Planar Analytic Singular ODE Existence and Uniqueness via Briot–Bouquet -/

section AnalyticReduction

private lemma analyticAt_blowup {H : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ}
    (hH : AnalyticAt ℝ H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0) :
    ∃ Ht : ℝ × ℝ → ℝ, AnalyticAt ℝ Ht (0, 0) ∧
      (∀ w : ℝ, Ht (0, w) = fderiv ℝ H (x₀, y₀) (1, m + w)) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), H (x₀ + p.1, y₀ + p.1 * (m + p.2)) = p.1 * Ht p := by
  obtain ⟨M, hM_an, hM0, hM_eq⟩ := hH.exists_analyticAt_eventually_sub_eq
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (x₀ + p.1, y₀ + p.1 * (m + p.2))
  have hΦ_an : AnalyticAt ℝ Φ (0, 0) :=
    (analyticAt_const.add analyticAt_fst).prod
      (analyticAt_const.add (analyticAt_fst.mul (analyticAt_const.add analyticAt_snd)))
  have hΦ0 : Φ (0, 0) = (x₀, y₀) := by simp [Φ]
  have hMΦ : AnalyticAt ℝ (fun p ↦ M (Φ p)) (0, 0) := hM_an.comp_of_eq hΦ_an hΦ0
  let Ht : ℝ × ℝ → ℝ := fun p ↦ M (Φ p) (1, m + p.2)
  have hHt_eq : Ht = fun p ↦ M (Φ p) (1, 0) + (m + p.2) * M (Φ p) (0, 1) := by
    funext p
    have hv : ((1 : ℝ), m + p.2) = ((1 : ℝ), (0 : ℝ)) + (m + p.2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    simp only [Ht, hv, map_add, map_smul, smul_eq_mul]
  have hHt_an : AnalyticAt ℝ Ht (0, 0) := by
    rw [hHt_eq]
    have h1 : AnalyticAt ℝ (fun p ↦ M (Φ p) (1, 0)) (0, 0) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp hMΦ
    have h2 : AnalyticAt ℝ (fun p ↦ M (Φ p) (0, 1)) (0, 0) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp hMΦ
    exact h1.add ((analyticAt_const.add analyticAt_snd).mul h2)
  refine ⟨Ht, hHt_an, fun w ↦ by simp [Ht, Φ, hM0], ?_⟩
  filter_upwards [(hΦ_an.continuousAt.tendsto.mono_right (by rw [hΦ0])).eventually hM_eq] with p hp
  have hsub : Φ p - (x₀, y₀) = p.1 • ((1 : ℝ), m + p.2) := by ext <;> simp [Φ]
  rw [hH0, sub_zero, hsub, map_smul, smul_eq_mul] at hp
  exact hp

/-- **Planar analytic singular ODE existence and uniqueness.**
If `F, G : ℝ × ℝ → ℝ` are real-analytic at `(x₀, y₀)`, vanish at `(x₀, y₀)`, have linearization
`DG(x₀, y₀)(u, v) = a * u + b * v` and `DF(x₀, y₀)(u, v) = c * u + d * v`, and `m` is a
characteristic slope (`b * m ^ 2 + (a - d) * m - c = 0`) with nonzero directional eigenvalue
`a + b * m ≠ 0` and non-resonant ratio `(d - b * m) / (a + b * m) - 1 ∉ ℕ_{>0}`, then there exists
a real-analytic solution `y` of `G(x, y) * y'(x) = F(x, y)` through `(x₀, y₀)` with slope `m`,
unique up to equality of germs at `x₀`. -/
theorem exists_unique_analyticAt_planarSingularODE {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : AnalyticAt ℝ F (x₀, y₀)) (hG : AnalyticAt ℝ G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hnonres : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ (d - b * m) / (a + b * m) - 1) :
    ∃ y : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m y ∧
      ∀ y' : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m y' → y' =ᶠ[𝓝 x₀] y := by
  obtain ⟨Ft, hFt_an, hFt0, hFt_eq⟩ := analyticAt_blowup (m := m) hF hF0
  obtain ⟨Gt, hGt_an, hGt0, hGt_eq⟩ := analyticAt_blowup (m := m) hG hG0
  have hFt0' : ∀ w : ℝ, Ft (0, w) = c + d * (m + w) := fun w ↦ by rw [hFt0, hdF.fderiv]; simp
  have hGt0' : ∀ w : ℝ, Gt (0, w) = a + b * (m + w) := fun w ↦ by rw [hGt0, hdG.fderiv]; simp
  have hGt00 : Gt (0, 0) ≠ 0 := by simpa [hGt0'] using hlam
  let lam : ℝ := (d - b * m) / (a + b * m) - 1
  let f : ℝ × ℝ → ℝ := fun p ↦ Ft p / Gt p - m - p.2 - lam * p.2
  have hf_rhs : IsBriotBouquetRHS f := by
    refine ⟨(((hFt_an.div hGt_an hGt00).sub analyticAt_const).sub analyticAt_snd).sub
      (analyticAt_const.mul analyticAt_snd), ?_, ?_⟩
    · simp only [f, hFt0', hGt0', add_zero, sub_zero, mul_zero]
      rw [sub_eq_zero, div_eq_iff hlam]; linarith
    · have hfn : (fun w : ℝ ↦ f (0, w)) =
          fun w ↦ (c + d * (m + w)) / (a + b * (m + w)) - m - w - lam * w := by
        ext w; simp [f, hFt0', hGt0']
      rw [hfn]
      have hd1 : HasDerivAt (fun w : ℝ ↦ c + d * (m + w)) d 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add m |>.const_mul d |>.const_add c)
      have hd2 : HasDerivAt (fun w : ℝ ↦ a + b * (m + w)) b 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add m |>.const_mul b |>.const_add a)
      have hdq := hd1.div hd2 (by simpa using hlam)
      have hdf : HasDerivAt (fun w : ℝ ↦ (c + d * (m + w)) / (a + b * (m + w)) - m - w - lam * w)
          ((d * (a + b * (m + 0)) - (c + d * (m + 0)) * b) / (a + b * (m + 0)) ^ 2 - 1 - lam * 1)
          0 :=
        ((hdq.sub_const m).fun_sub (hasDerivAt_id' (0 : ℝ))).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).const_mul lam)
      rw [hdf.deriv]; simp only [lam, add_zero, mul_one]
      have hcd : c + d * m = m * (a + b * m) := by linarith
      rw [hcd]; field_simp [hlam]; ring
  obtain ⟨w, hw, hw_uniq⟩ := exists_unique_isBriotBouquetSol hnonres hf_rhs
  let y : ℝ → ℝ := fun x ↦ y₀ + (x - x₀) * (m + w (x - x₀))
  have hy_an : AnalyticAt ℝ y x₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
      (analyticAt_const.add (hw.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const)
        (by simp))))
  have hy0 : y x₀ = y₀ := by simp [y]
  have hy_deriv0 : deriv y x₀ = m := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - x₀) 1 x₀ := (hasDerivAt_id' x₀).sub_const x₀
    have hda : DifferentiableAt ℝ (fun x : ℝ ↦ m + w (x - x₀)) x₀ :=
      (analyticAt_const.add (hw.analyticAt.comp_of_eq
        (analyticAt_id.sub analyticAt_const) (by simp))).differentiableAt
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x - x₀) * (m + w (x - x₀)))
        (1 * (m + w (x₀ - x₀))) x₀ := by simpa using hd1.fun_mul hda.hasDerivAt
    simpa [y, hw.eval_zero] using (hd2.const_add y₀).deriv
  have hsub : Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    simpa using (continuous_sub_right x₀).tendsto x₀
  have ht_pair : Tendsto (fun x : ℝ ↦ (x - x₀, w (x - x₀))) (𝓝 x₀) (𝓝 (0, 0)) :=
    hsub.prodMk_nhds ((by simpa [hw.eval_zero] using hw.analyticAt.continuousAt.tendsto :
      Tendsto w (𝓝 0) (𝓝 0)).comp hsub)
  have hy_sol : ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x) := by
    have hw_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ w t :=
      hw.analyticAt.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
    filter_upwards [ht_pair.eventually hFt_eq, ht_pair.eventually hGt_eq,
      ht_pair.eventually (hGt_an.continuousAt.eventually_ne hGt00),
      hsub.eventually hw.eventually_eq, hsub.eventually hw_diff] with x hFx hGx hGne hwx hwd
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [hy0, hF0, hG0]
    · have hdx : deriv y x = m + w (x - x₀) + (x - x₀) * deriv w (x - x₀) := by
        have h1 : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
        have h2 : HasDerivAt (fun z : ℝ ↦ m + w (z - x₀)) (deriv w (x - x₀)) x := by
          simpa using (hwd.hasDerivAt.comp x h1).const_add m
        simpa [y, one_mul] using ((h1.fun_mul h2).const_add y₀).deriv
      have hxy : (x, y x) = (x₀ + (x - x₀), y₀ + (x - x₀) * (m + w (x - x₀))) := by
        ext <;> simp [y]
      rw [hxy, hFx, hGx, hdx]
      have hdy : m + w (x - x₀) + (x - x₀) * deriv w (x - x₀) =
          Ft (x - x₀, w (x - x₀)) / Gt (x - x₀, w (x - x₀)) := by
        dsimp only [f] at hwx; linarith
      rw [hdy]; field_simp [hGne]
  refine ⟨y, ⟨hy_an, hy0, hy_deriv0, hy_sol⟩, fun y' hy' ↦ ?_⟩
  let h : ℝ → ℝ := fun t ↦ y' (x₀ + t) - y₀ - m * t
  have hh_an : AnalyticAt ℝ h 0 :=
    ((hy'.analyticAt.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).sub
      analyticAt_const).sub (analyticAt_const.mul analyticAt_id)
  have hh0 : h 0 = 0 := by simp [h, hy'.eval]
  have hh'0 : deriv h 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ y' (x₀ + t)) (deriv y' x₀) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ x₀ + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x₀
      simpa [Function.comp_def] using (by simpa using hy'.analyticAt.differentiableAt.hasDerivAt :
        HasDerivAt y' (deriv y' x₀) (x₀ + 0)).comp 0 h0
    have h2 : HasDerivAt h (deriv y' x₀ - m) 0 := by
      simpa [h] using (h1.sub_const y₀).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul m)
    rw [h2.deriv, hy'.deriv, sub_self]
  obtain ⟨My, hMy_an, hMy0, hMy_eq⟩ := hh_an.exists_analyticAt_eventually_sub_eq
  let w' : ℝ → ℝ := fun t ↦ My t 1
  have hw'_an : AnalyticAt ℝ w' 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt _).comp hMy_an
  have hw'0 : w' 0 = 0 := by change My 0 1 = 0; rw [hMy0]; exact hh'0
  have hy'_repr : ∀ᶠ t in 𝓝 (0 : ℝ), y' (x₀ + t) = y₀ + t * (m + w' t) := by
    filter_upwards [hMy_eq] with t ht
    rw [hh0, sub_zero, sub_zero] at ht
    have hmul : My t t = t * w' t := by simpa [w', smul_eq_mul] using map_smul (My t) t (1 : ℝ)
    dsimp only [h] at ht; linarith
  have hw'_pair : Tendsto (fun t : ℝ ↦ (t, w' t)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds (by simpa [hw'0] using hw'_an.continuousAt.tendsto)
  have hw'_sol : IsBriotBouquetSol lam f w' := by
    refine ⟨hw'_an, hw'0, ?_⟩
    have hadd : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝 0) (𝓝 x₀) := by
      simpa using (continuous_const_add x₀).tendsto (0 : ℝ)
    have hderiv_eq : (fun t ↦ y' (x₀ + t)) =ᶠ[𝓝 0] (fun t ↦ y₀ + t * (m + w' t)) := hy'_repr
    have hw'_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ w' t :=
      hw'_an.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
    filter_upwards [hy'_repr, hderiv_eq.deriv, hadd.eventually hy'.eventually_eq,
      hw'_pair.eventually hFt_eq, hw'_pair.eventually hGt_eq,
      hw'_pair.eventually (hGt_an.continuousAt.eventually_ne hGt00), hw'_diff] with
        t hyt hdt hsolt hFt hGt hGne hwd
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hw'0, hf_rhs.eval_zero]
    · have hd_lhs : deriv (fun s ↦ y' (x₀ + s)) t = deriv y' (x₀ + t) :=
        deriv_comp_const_add y' x₀ t
      have hd_rhs : deriv (fun s ↦ y₀ + s * (m + w' s)) t = m + w' t + t * deriv w' t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ m + w' s) (deriv w' t) t := hwd.hasDerivAt.const_add m
        simpa [one_mul] using (((hasDerivAt_id' t).fun_mul h2).const_add y₀).deriv
      rw [hd_lhs, hd_rhs] at hdt; rw [hyt, hdt, hFt, hGt] at hsolt
      have hmul : t * (Gt (t, w' t) * (m + w' t + t * deriv w' t)) = t * Ft (t, w' t) := by
        linarith
      have hdiv : m + w' t + t * deriv w' t = Ft (t, w' t) / Gt (t, w' t) :=
        (eq_div_iff hGne).mpr (by rw [mul_comm]; exact mul_left_cancel₀ ht0 hmul)
      dsimp only [f]; linarith
  have hww' : w' =ᶠ[𝓝 0] w := hw_uniq w' hw'_sol
  filter_upwards [hsub.eventually hy'_repr, hsub.eventually hww'] with x hx hwx
  simpa [y, add_sub_cancel, hwx] using hx

/-- **Analytic planar saddle separatrix existence and uniqueness.**
Special case of `exists_unique_analyticAt_planarSingularODE` for a hyperbolic saddle
`(d - b * m) / (a + b * m) < 0`, where the non-resonance condition holds automatically. -/
theorem exists_unique_analyticAt_planarSaddle_separatrix {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : AnalyticAt ℝ F (x₀, y₀)) (hG : AnalyticAt ℝ G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) :
    ∃ y : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m y ∧
      ∀ y' : ℝ → ℝ, IsPlanarSingularSol F G x₀ y₀ m y' → y' =ᶠ[𝓝 x₀] y :=
  exists_unique_analyticAt_planarSingularODE hF hG hF0 hG0 hdG hdF hm hlam fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

end AnalyticReduction

/-! ### 3. Local $C^2$ Taylor Bounds, 1D Barrier Lemmas, and Reflections -/

section LocalHelpers

private lemma eval_lin (p q : ℝ) (z : ℝ × ℝ) :
    (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) z =
      p * z.1 + q * z.2 := by simp

private lemma tendsto_sub_self_Ioi (x₀ : ℝ) : Tendsto (fun x : ℝ ↦ x - x₀) (𝓝[>] x₀) (𝓝 0) :=
  (by simpa using (continuous_sub_right x₀).tendsto x₀ :
    Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0)).mono_left nhdsWithin_le_nhds

/-- Local quadratic remainder bound for differences of a `C²` function at `p₀`. -/
private lemma exists_bound_sub_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} {L : E →L[ℝ] ℝ} {p₀ : E}
    (hH : ContDiffAt ℝ 2 H p₀) (hdH : HasFDerivAt H L p₀) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ ball p₀ r, ∀ q ∈ ball p₀ r,
      |H p - H q - L (p - q)| ≤ C * max ‖p - p₀‖ ‖q - p₀‖ * ‖p - q‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ H) p₀ := hH.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, s, hs, hLip⟩ := h1.exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp (hH.eventually (by norm_num))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨r, hr, K, K.val_nonneg, fun p hp q hq ↦ ?_⟩
  let ρ : ℝ := max ‖p - p₀‖ ‖q - p₀‖
  have hρ_lt : ρ < r := max_lt (by simpa [mem_ball, dist_eq_norm] using hp)
    (by simpa [mem_ball, dist_eq_norm] using hq)
  have hS_sub : closedBall p₀ ρ ⊆ ball p₀ r := fun z hz ↦ (mem_closedBall.mp hz).trans_lt hρ_lt
  have hdiff : ∀ z ∈ closedBall p₀ ρ, HasFDerivAt (fun w ↦ H w - L w) (fderiv ℝ H z - L) z :=
    fun z hz ↦ ((hball₂ z (ball_subset_ball (min_le_right _ _) (hS_sub hz))).differentiableAt
      (by norm_num)).hasFDerivAt.fun_sub L.hasFDerivAt
  have hbound : ∀ z ∈ closedBall p₀ ρ, ‖fderiv ℝ H z - L‖ ≤ (K : ℝ) * ρ := fun z hz ↦ by
    have hz_s : z ∈ s := hball₁ (ball_subset_ball (min_le_left _ _) (hS_sub hz))
    have hp₀_s : p₀ ∈ s := hball₁ (mem_ball_self hr₁)
    have hdist := hLip.dist_le_mul z hz_s p₀ hp₀_s
    rw [dist_eq_norm, dist_eq_norm, hdH.fderiv] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz)
      K.val_nonneg)
  have hq_mem : q ∈ closedBall p₀ ρ := by rw [mem_closedBall, dist_eq_norm]; exact le_max_right _ _
  have hp_mem : p ∈ closedBall p₀ ρ := by rw [mem_closedBall, dist_eq_norm]; exact le_max_left _ _
  have hmv := (convex_closedBall p₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hdiff z hz).hasFDerivWithinAt) hbound hq_mem hp_mem
  simpa [Real.norm_eq_abs, map_sub, sub_sub_sub_comm] using hmv

private lemma exists_bound_self_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → ℝ} {L : E →L[ℝ] ℝ} {p₀ : E}
    (hH : ContDiffAt ℝ 2 H p₀) (hH0 : H p₀ = 0) (hdH : HasFDerivAt H L p₀) :
    ∃ r > 0, ∃ C ≥ 0, ∀ p ∈ ball p₀ r, |H p - L (p - p₀)| ≤ C * ‖p - p₀‖ ^ 2 := by
  obtain ⟨r, hr, C, hC, hbd⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hH hdH
  refine ⟨r, hr, C, hC, fun p hp ↦ ?_⟩
  have h := hbd p hp p₀ (mem_ball_self hr)
  rw [hH0, sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _), mul_assoc, ← sq] at h
  exact h

private lemma eventually_norm_and_ball_of_slope_bd {x₀ y₀ M : ℝ} (hM : 1 ≤ M) {y : ℝ → ℝ}
    (hq : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M) :
    (∀ᶠ x in 𝓝[>] x₀, ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ≤ M * (x - x₀)) ∧
      ∀ r > 0, ∀ᶠ x in 𝓝[>] x₀, ((x, y x) : ℝ × ℝ) ∈ ball (x₀, y₀) r := by
  have hnorm : ∀ᶠ x in 𝓝[>] x₀, ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ≤ M * (x - x₀) := by
    filter_upwards [self_mem_nhdsWithin, hq] with x hx hqx
    have hx0 : 0 < x - x₀ := sub_pos.mpr hx
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Prod.fst_sub, Prod.snd_sub, abs_of_pos hx0]
    refine max_le (by nlinarith) ?_
    have := mul_le_mul_of_nonneg_right hqx hx0.le
    rwa [abs_div, abs_of_pos hx0, div_mul_cancel₀ _ hx0.ne'] at this
  refine ⟨hnorm, fun r hr ↦ ?_⟩
  have hlt : ∀ᶠ x in 𝓝[>] x₀, M * (x - x₀) < r :=
    (by simpa using (tendsto_sub_self_Ioi x₀).const_mul M :
      Tendsto (fun x : ℝ ↦ M * (x - x₀)) (𝓝[>] x₀) (𝓝 0)).eventually (gt_mem_nhds hr)
  filter_upwards [hnorm, hlt] with x h1 h2
  rw [mem_ball, dist_eq_norm]; exact h1.trans_lt h2

private lemma eventually_slope_abs_le_of_tendsto {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m)) :
    ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ |m| + 1 := by
  filter_upwards [hslope.eventually (Metric.ball_mem_nhds m zero_lt_one)] with x hx
  rw [Real.dist_eq] at hx
  linarith [abs_sub_abs_le_abs_sub ((y x - y₀) / (x - x₀)) m]

private lemma eventually_div_sub_lin_bound_Ioi {H : ℝ × ℝ → ℝ} {x₀ y₀ p q M : ℝ}
    (hH : ContDiffAt ℝ 2 H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0)
    (hdH : HasFDerivAt H
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hM : 1 ≤ M) {y : ℝ → ℝ}
    (hq : ∀ᶠ x in 𝓝[>] x₀, |(y x - y₀) / (x - x₀)| ≤ M) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[>] x₀,
      |H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀)))| ≤ C * (x - x₀) := by
  obtain ⟨rH, hrH, CH, hCH, hbdH⟩ := exists_bound_self_fderiv_of_contDiffAt_two hH hH0 hdH
  obtain ⟨hnorm, hball⟩ := eventually_norm_and_ball_of_slope_bd hM hq
  refine ⟨CH * M ^ 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hball rH hrH, hnorm] with x hx hmem hn
  have hx0 : 0 < x - x₀ := sub_pos.mpr hx
  have h1 := hbdH (x, y x) hmem; rw [eval_lin] at h1
  have hdiv : H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀))) =
      (H (x, y x) - (p * (x - x₀) + q * (y x - y₀))) / (x - x₀) := by field_simp [hx0.ne']
  rw [hdiv, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  calc |H (x, y x) - (p * (x - x₀) + q * (y x - y₀))|
      ≤ CH * ‖((x, y x) : ℝ × ℝ) - (x₀, y₀)‖ ^ 2 := h1
    _ ≤ CH * (M * (x - x₀)) ^ 2 := by gcongr
    _ = CH * M ^ 2 * (x - x₀) * (x - x₀) := by ring

private lemma tendsto_div_sub_of_contDiffAt_two_Ioi {H : ℝ × ℝ → ℝ} {x₀ y₀ p q m : ℝ}
    (hH : ContDiffAt ℝ 2 H (x₀, y₀)) (hH0 : H (x₀, y₀) = 0)
    (hdH : HasFDerivAt H
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    {y : ℝ → ℝ} (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m)) :
    Tendsto (fun x ↦ H (x, y x) / (x - x₀)) (𝓝[>] x₀) (𝓝 (p + q * m)) := by
  obtain ⟨C, _, hbd⟩ := eventually_div_sub_lin_bound_Ioi hH hH0 hdH (by linarith [abs_nonneg m])
    (eventually_slope_abs_le_of_tendsto hslope)
  have hlin : Tendsto (fun x ↦ p + q * ((y x - y₀) / (x - x₀))) (𝓝[>] x₀) (𝓝 (p + q * m)) :=
    tendsto_const_nhds.add (hslope.const_mul q)
  have herr : Tendsto (fun x ↦ H (x, y x) / (x - x₀) - (p + q * ((y x - y₀) / (x - x₀))))
      (𝓝[>] x₀) (𝓝 0) :=
    squeeze_zero_norm' (a := fun x ↦ C * (x - x₀)) (hbd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
      (by simpa using (tendsto_sub_self_Ioi x₀).const_mul C)
  simpa using herr.add hlin

private lemma tendsto_deriv_of_tendsto_slope_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0) {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hsol : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    Tendsto (deriv y) (𝓝[>] x₀) (𝓝 m) := by
  have hdivG := tendsto_div_sub_of_contDiffAt_two_Ioi hG hG0 hdG hslope
  have hdivF := tendsto_div_sub_of_contDiffAt_two_Ioi hF hF0 hdF hslope
  have hquot : Tendsto (fun x ↦ (F (x, y x) / (x - x₀)) / (G (x, y x) / (x - x₀)))
      (𝓝[>] x₀) (𝓝 m) := by
    have hcm : (c + d * m) / (a + b * m) = m := by rw [div_eq_iff hlam]; linarith
    have hdiv := hdivF.div hdivG hlam; rw [hcm] at hdiv; exact hdiv
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsol, hdivG.eventually_ne hlam] with x hx hsolx hGne
  have hGx_ne : G (x, y x) ≠ 0 := fun h0 ↦ hGne (by simp [h0])
  rw [div_div_div_cancel_right₀ (sub_pos.mpr hx).ne', ← hsolx.2, mul_div_cancel_left₀ _ hGx_ne]

/-- Unified difference-ODE remainder bound for two solutions `y₁, y₂` with bounded secant slopes
and bounded `deriv y₂` on `𝓝[>] x₀`. -/
private lemma eventually_diff_ode_bound_Ioi {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d M : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hM : 1 ≤ M) {y₁ y₂ : ℝ → ℝ}
    (hq₁ : ∀ᶠ x in 𝓝[>] x₀, |(y₁ x - y₀) / (x - x₀)| ≤ M)
    (hq₂ : ∀ᶠ x in 𝓝[>] x₀, |(y₂ x - y₀) / (x - x₀)| ≤ M)
    (hd₂ : ∀ᶠ x in 𝓝[>] x₀, |deriv y₂ x| ≤ M)
    (hsol₁ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₁ x ∧ G (x, y₁ x) * deriv y₁ x = F (x, y₁ x))
    (hsol₂ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₂ x ∧ G (x, y₂ x) * deriv y₂ x = F (x, y₂ x)) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[>] x₀,
      |G (x, y₁ x) * deriv (fun t ↦ y₁ t - y₂ t) x - (d - b * deriv y₂ x) * (y₁ x - y₂ x)| ≤
        C * (x - x₀) * |y₁ x - y₂ x| := by
  obtain ⟨rF, hrF, CF, hCF, hbdF⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hF hdF
  obtain ⟨rG, hrG, CG, hCG, hbdG⟩ := exists_bound_sub_fderiv_of_contDiffAt_two hG hdG
  obtain ⟨hn₁, hb₁⟩ := eventually_norm_and_ball_of_slope_bd hM hq₁
  obtain ⟨hn₂, hb₂⟩ := eventually_norm_and_ball_of_slope_bd hM hq₂
  refine ⟨(CF + CG * M) * M, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsol₁, hsol₂, hb₁ rF hrF, hb₂ rF hrF, hb₁ rG hrG, hb₂ rG hrG,
    hn₁, hn₂, hd₂] with x hx h1 h2 hp1F hp2F hp1G hp2G hn1 hn2 hd2b
  have hx0 : 0 ≤ x - x₀ := (sub_pos.mpr hx).le
  have heq : G (x, y₁ x) * deriv (fun t ↦ y₁ t - y₂ t) x - (d - b * deriv y₂ x) * (y₁ x - y₂ x) =
      (F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)) -
        (G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)) * deriv y₂ x := by
    rw [deriv_fun_sub h1.1 h2.1]; linarith [h1.2, h2.2]
  have hpdiff : ‖((x, y₁ x) : ℝ × ℝ) - (x, y₂ x)‖ = |y₁ x - y₂ x| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp
  have hFdiff := hbdF (x, y₁ x) hp1F (x, y₂ x) hp2F
  have hGdiff := hbdG (x, y₁ x) hp1G (x, y₂ x) hp2G
  rw [eval_lin, hpdiff] at hFdiff hGdiff
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, zero_add] at hFdiff hGdiff
  have hmax : max ‖((x, y₁ x) : ℝ × ℝ) - (x₀, y₀)‖ ‖((x, y₂ x) : ℝ × ℝ) - (x₀, y₀)‖ ≤
      M * (x - x₀) := max_le hn1 hn2
  have hFrem : |F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)| ≤
      CF * (M * (x - x₀)) * |y₁ x - y₂ x| :=
    hFdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hCF) (abs_nonneg _))
  have hGrem : |G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)| ≤
      CG * (M * (x - x₀)) * |y₁ x - y₂ x| :=
    hGdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hCG) (abs_nonneg _))
  rw [heq]
  have htri : |(F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)) -
      (G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)) * deriv y₂ x| ≤
      |F (x, y₁ x) - F (x, y₂ x) - d * (y₁ x - y₂ x)| +
        |G (x, y₁ x) - G (x, y₂ x) - b * (y₁ x - y₂ x)| * |deriv y₂ x| := by
    rw [← abs_mul]; exact abs_sub _ _
  calc _ ≤ CF * (M * (x - x₀)) * |y₁ x - y₂ x| +
          (CG * (M * (x - x₀)) * |y₁ x - y₂ x|) * M := htri.trans (by gcongr)
    _ = (CF + CG * M) * M * (x - x₀) * |y₁ x - y₂ x| := by ring

/-- Horizontal reflection `x ↦ 2 * x₀ - x` maps `𝓝[>] x₀` to `𝓝[<] x₀`. -/
private lemma tendsto_reflect_Ioi_Iio (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝[>] x₀) (𝓝[<] x₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have h : Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝 x₀) (𝓝 (2 * x₀ - x₀)) :=
        (continuous_const.sub continuous_id).tendsto x₀
      rw [show 2 * x₀ - x₀ = x₀ by ring] at h
      exact h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 2 * x₀ - x < x₀; linarith [Set.mem_Ioi.mp hx]

/-- Horizontal reflection `x ↦ 2 * x₀ - x` maps `𝓝[<] x₀` to `𝓝[>] x₀`. -/
private lemma tendsto_reflect_Iio_Ioi (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝[<] x₀) (𝓝[>] x₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have h : Tendsto (fun x : ℝ ↦ 2 * x₀ - x) (𝓝 x₀) (𝓝 (2 * x₀ - x₀)) :=
        (continuous_const.sub continuous_id).tendsto x₀
      rw [show 2 * x₀ - x₀ = x₀ by ring] at h
      exact h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x₀ < 2 * x₀ - x; linarith [Set.mem_Iio.mp hx]

private lemma hasFDerivAt_reflect_fst {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ H (2 * x₀ - z.1, z.2))
      ((-p) • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
  let R : ℝ × ℝ → ℝ × ℝ := fun z ↦ (2 * x₀ - z.1, z.2)
  have hR : HasFDerivAt R
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x₀, y₀) :=
    (by simpa using (hasFDerivAt_const (2 * x₀) (x₀, y₀)).fun_sub hasFDerivAt_fst :
      HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * x₀ - z.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ))
        (x₀, y₀)).prodMk hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun z : ℝ × ℝ ↦ H (R z))
      ((p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (x₀, y₀) :=
    ((Prod.ext (by ring) rfl : R (x₀, y₀) = (x₀, y₀)) ▸ hdH).comp (x₀, y₀) hR
  rwa [show (-p) • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ =
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) by ext <;> simp]

private lemma hasFDerivAt_reflect_fst_neg {H : ℝ × ℝ → ℝ} {x₀ y₀ p q : ℝ}
    (hdH : HasFDerivAt H
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ -H (2 * x₀ - z.1, z.2))
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + (-q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀) := by
  have h := (hasFDerivAt_reflect_fst hdH).fun_neg
  rwa [show p • ContinuousLinearMap.fst ℝ ℝ ℝ + (-q) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      -((-p) • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ) by ext <;> simp]

private lemma contDiffAt_reflect_fst {H : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ} (hH : ContDiffAt ℝ 2 H (x₀, y₀)) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ H (2 * x₀ - z.1, z.2)) (x₀, y₀) :=
  (show ContDiffAt ℝ 2 H (2 * x₀ - x₀, y₀) by rwa [show 2 * x₀ - x₀ = x₀ by ring]).comp (x₀, y₀)
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)

private lemma reflect_slope_Iio_to_Ioi {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hsl : Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m)) :
    Tendsto (fun x ↦ (y (2 * x₀ - x) - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 (-m)) := by
  refine (hsl.comp (tendsto_reflect_Ioi_Iio x₀)).neg.congr fun x ↦ ?_
  simp only [Function.comp_apply]
  rw [show 2 * x₀ - x - x₀ = -(x - x₀) by ring, div_neg, neg_neg]

private lemma reflect_sol_Iio_to_Ioi {F G : ℝ × ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * deriv y x = F (x, y x)) :
    ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ (fun t ↦ y (2 * x₀ - t)) x ∧
      G (2 * x₀ - x, y (2 * x₀ - x)) * deriv (fun t ↦ y (2 * x₀ - t)) x =
        -F (2 * x₀ - x, y (2 * x₀ - x)) := by
  filter_upwards [(tendsto_reflect_Ioi_Iio x₀).eventually hsol] with x hx
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * x₀ - t) (-1) x := by
    simpa using (hasDerivAt_const x (2 * x₀)).fun_sub (hasDerivAt_id' x)
  have hd : HasDerivAt (fun t : ℝ ↦ y (2 * x₀ - t)) (-deriv y (2 * x₀ - x)) x := by
    simpa [Function.comp_def] using hx.1.hasDerivAt.comp x hlin
  exact ⟨hd.differentiableAt, by rw [hd.deriv]; linarith [hx.2]⟩
end LocalHelpers

/-! ### 4. One-Sided $C^1$ Uniqueness of Planar Saddle Separatrices -/

section SaddleUniqueness

/-- **Right-sided $C^1$ uniqueness of a planar saddle separatrix.**
If `F, G` are $C^2$ at `(x₀, y₀)` with `F(x₀, y₀) = G(x₀, y₀) = 0`, linearization `(a, b; c, d)`,
characteristic slope `m` with `a + b * m ≠ 0` and saddle ratio `(d - b * m) / (a + b * m) < 0`,
then any two differentiable solutions `y₁, y₂` on `𝓝[>] x₀` approaching `(x₀, y₀)` with slope `m`
coincide on a right-hand neighborhood of `x₀`. -/
theorem eventuallyEq_nhdsWithin_Ioi_of_planarSaddle {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) {y₁ y₂ : ℝ → ℝ}
    (hslope₁ : Tendsto (fun x ↦ (y₁ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hsol₁ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₁ x ∧ G (x, y₁ x) * deriv y₁ x = F (x, y₁ x))
    (hslope₂ : Tendsto (fun x ↦ (y₂ x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m))
    (hsol₂ : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ y₂ x ∧ G (x, y₂ x) * deriv y₂ x = F (x, y₂ x)) :
    y₁ =ᶠ[𝓝[>] x₀] y₂ := by
  have hd₂ : Tendsto (deriv y₂) (𝓝[>] x₀) (𝓝 m) :=
    tendsto_deriv_of_tendsto_slope_Ioi hF hG hF0 hG0 hdG hdF hm hlam hslope₂ hsol₂
  have hG₁_div := tendsto_div_sub_of_contDiffAt_two_Ioi hG hG0 hdG hslope₁
  have hd₂_bd : ∀ᶠ x in 𝓝[>] x₀, |deriv y₂ x| ≤ |m| + 1 := by
    filter_upwards [hd₂.eventually (Metric.ball_mem_nhds m zero_lt_one)] with x hx
    rw [Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub (deriv y₂ x) m]
  obtain ⟨C, hC, hdiff_bd⟩ := eventually_diff_ode_bound_Ioi hF hG hdG hdF
    (by linarith [abs_nonneg m]) (eventually_slope_abs_le_of_tendsto hslope₁)
    (eventually_slope_abs_le_of_tendsto hslope₂) hd₂_bd hsol₁ hsol₂
  let δ : ℝ → ℝ := fun x ↦ y₁ x - y₂ x
  have hy_lim : ∀ {y : ℝ → ℝ}, Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 m) →
      Tendsto (fun x ↦ y x - y₀) (𝓝[>] x₀) (𝓝 0) := fun {y} hsl ↦ by
    have hmul : Tendsto (fun x ↦ ((y x - y₀) / (x - x₀)) * (x - x₀)) (𝓝[>] x₀) (𝓝 (m * 0)) :=
      hsl.mul (tendsto_sub_self_Ioi x₀)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ _ (sub_pos.mpr hx).ne'
  have hδ_lim : Tendsto δ (𝓝[>] x₀) (𝓝 0) := by
    simpa [δ] using (hy_lim hslope₁).sub (hy_lim hslope₂)
  have hG_sign : ∀ᶠ x in 𝓝[>] x₀,
      (d - b * deriv y₂ x) / (G (x, y₁ x) / (x - x₀)) +
        C * (x - x₀) / |G (x, y₁ x) / (x - x₀)| < 0 := by
    have h1 : Tendsto (fun x ↦ (d - b * deriv y₂ x) / (G (x, y₁ x) / (x - x₀)))
        (𝓝[>] x₀) (𝓝 ((d - b * m) / (a + b * m))) :=
      (tendsto_const_nhds.sub (hd₂.const_mul b)).div hG₁_div hlam
    have h2 : Tendsto (fun x ↦ C * (x - x₀) / |G (x, y₁ x) / (x - x₀)|) (𝓝[>] x₀) (𝓝 0) := by
      have hnum : Tendsto (fun x ↦ C * (x - x₀)) (𝓝[>] x₀) (𝓝 0) := by
        simpa using (tendsto_sub_self_Ioi x₀).const_mul C
      have hdiv := hnum.div hG₁_div.abs (abs_ne_zero.mpr hlam)
      rw [zero_div] at hdiv; exact hdiv
    have h12 : Tendsto (fun x ↦ (d - b * deriv y₂ x) / (G (x, y₁ x) / (x - x₀)) +
        C * (x - x₀) / |G (x, y₁ x) / (x - x₀)|) (𝓝[>] x₀) (𝓝 ((d - b * m) / (a + b * m))) := by
      simpa using h1.add h2
    exact h12.eventually (gt_mem_nhds hsaddle)
  have hderiv_nonpos : ∀ᶠ x in 𝓝[>] x₀,
      DifferentiableAt ℝ (fun t ↦ δ t ^ 2) x ∧ deriv (fun t ↦ δ t ^ 2) x ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hsol₁, hsol₂, hdiff_bd, hG₁_div.eventually_ne hlam,
      hG_sign] with x hx h1 h2 hbd hGne hneg
    have hx0 : 0 < x - x₀ := sub_pos.mpr hx
    have hδ_diff : DifferentiableAt ℝ δ x := h1.1.sub h2.1
    refine ⟨hδ_diff.pow 2, ?_⟩
    rw [show deriv (fun t ↦ δ t ^ 2) x = 2 * δ x * deriv δ x by
      simpa [pow_one] using (hδ_diff.hasDerivAt.fun_pow 2).deriv]
    have hGx_ne : G (x, y₁ x) ≠ 0 := fun h0 ↦ hGne (by simp [h0])
    let R : ℝ := G (x, y₁ x) * deriv δ x - (d - b * deriv y₂ x) * δ x
    have hprod : δ x * deriv δ x =
        ((d - b * deriv y₂ x) / (G (x, y₁ x) / (x - x₀))) * (δ x ^ 2 / (x - x₀)) +
          δ x * R / G (x, y₁ x) := by
      have : deriv δ x = ((d - b * deriv y₂ x) * δ x + R) / G (x, y₁ x) := by
        rw [eq_div_iff hGx_ne]; dsimp only [R]; ring
      rw [this]; field_simp [hGx_ne, hx0.ne']
    have hR_term : δ x * R / G (x, y₁ x) ≤
        (C * (x - x₀) / |G (x, y₁ x) / (x - x₀)|) * (δ x ^ 2 / (x - x₀)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_div, abs_mul, abs_div, abs_of_pos hx0]
      have h1 : |δ x| * |R| ≤ (C * (x - x₀)) * δ x ^ 2 := by
        calc |δ x| * |R| ≤ |δ x| * (C * (x - x₀) * |δ x|) :=
              mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
          _ = (C * (x - x₀)) * (|δ x| * |δ x|) := by ring
          _ = (C * (x - x₀)) * δ x ^ 2 := by rw [← sq, sq_abs]
      calc |δ x| * |R| / |G (x, y₁ x)|
          ≤ (C * (x - x₀)) * δ x ^ 2 / |G (x, y₁ x)| := div_le_div_of_nonneg_right h1 (abs_nonneg _)
        _ = (C * (x - x₀) / (|G (x, y₁ x)| / (x - x₀))) * (δ x ^ 2 / (x - x₀)) := by
            field_simp [abs_ne_zero.mpr hGx_ne, hx0.ne']
    have hprod_le : δ x * deriv δ x ≤ 0 :=
      (show δ x * deriv δ x ≤ ((d - b * deriv y₂ x) / (G (x, y₁ x) / (x - x₀)) +
        C * (x - x₀) / |G (x, y₁ x) / (x - x₀)|) * (δ x ^ 2 / (x - x₀)) by
        rw [hprod, add_mul]; linarith).trans
        (mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity))
    linarith
  obtain ⟨b₁, hb₁, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hderiv_nonpos
  have hanti : AntitoneOn (fun t ↦ δ t ^ 2) (Ioo x₀ b₁) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo x₀ b₁)
      (fun t ht ↦ (hIoo ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hIoo (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht ↦ (hIoo (interior_subset ht)).2)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b₁, hb₁, fun x hx ↦ ?_⟩
  have hle : ∀ᶠ t in 𝓝[>] x₀, δ x ^ 2 ≤ δ t ^ 2 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x, hx.1, fun t ht ↦
      hanti ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2.le⟩
  have hsq0 : δ x ^ 2 ≤ 0 :=
    ge_of_tendsto (by simpa using hδ_lim.pow 2 : Tendsto (fun t ↦ δ t ^ 2) (𝓝[>] x₀) (𝓝 0)) hle
  exact sub_eq_zero.mp (by nlinarith : δ x = 0)

/-- **Left-sided $C^1$ uniqueness of a planar saddle separatrix.**
Symmetric counterpart of `eventuallyEq_nhdsWithin_Ioi_of_planarSaddle` on `𝓝[<] x₀`. -/
theorem eventuallyEq_nhdsWithin_Iio_of_planarSaddle {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) {y₁ y₂ : ℝ → ℝ}
    (hslope₁ : Tendsto (fun x ↦ (y₁ x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m))
    (hsol₁ : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y₁ x ∧ G (x, y₁ x) * deriv y₁ x = F (x, y₁ x))
    (hslope₂ : Tendsto (fun x ↦ (y₂ x - y₀) / (x - x₀)) (𝓝[<] x₀) (𝓝 m))
    (hsol₂ : ∀ᶠ x in 𝓝[<] x₀, DifferentiableAt ℝ y₂ x ∧ G (x, y₂ x) * deriv y₂ x = F (x, y₂ x)) :
    y₁ =ᶠ[𝓝[<] x₀] y₂ := by
  have heq := eventuallyEq_nhdsWithin_Ioi_of_planarSaddle
    (contDiffAt_reflect_fst hF).neg (contDiffAt_reflect_fst hG)
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hF0])
    (by simp [show 2 * x₀ - x₀ = x₀ by ring, hG0])
    (hasFDerivAt_reflect_fst hdG) (hasFDerivAt_reflect_fst_neg hdF)
    (by linarith : b * (-m) ^ 2 + (-a - -d) * (-m) - c = 0)
    (by intro h; exact hlam (by linarith) : -a + b * (-m) ≠ 0)
    (by rw [show -d - b * (-m) = -(d - b * m) by ring, show -a + b * (-m) = -(a + b * m) by ring,
      neg_div_neg_eq]; exact hsaddle)
    (reflect_slope_Iio_to_Ioi hslope₁) (reflect_sol_Iio_to_Ioi hsol₁)
    (reflect_slope_Iio_to_Ioi hslope₂) (reflect_sol_Iio_to_Ioi hsol₂)
  filter_upwards [(tendsto_reflect_Iio_Ioi x₀).eventually heq] with x hx
  simpa using hx

end SaddleUniqueness

/-! ### 5. Concrete Saddle Separatrix Witnesses -/

section SaddleWitnesses

/-- Positive witness for `IsPlanarSingularSol`: `y ≡ 0` solves the hyperbolic saddle equation
`x * y'(x) = -y(x)` through `(0, 0)` with slope `0`. -/
theorem isPlanarSingularSol_saddle_witness :
    IsPlanarSingularSol (fun p : ℝ × ℝ ↦ -p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 (fun _ ↦ 0) :=
  ⟨analyticAt_const, rfl, deriv_const 0 (0 : ℝ), Eventually.of_forall fun _ ↦ by simp⟩

/-- Negative witness for `IsPlanarSingularSol`: `y(x) = x` has `deriv y 0 = 1 ≠ 0` and fails
to solve `x * y'(x) = -y(x)` with slope `0` at `(0, 0)`. -/
theorem not_isPlanarSingularSol_saddle_zero :
    ¬ IsPlanarSingularSol (fun p : ℝ × ℝ ↦ -p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 id := fun h ↦ by
  have hd := h.deriv
  simp at hd

/-- Active witness for `eventuallyEq_nhdsWithin_Ioi_of_planarSaddle`: any differentiable solution
`y` of `x * y'(x) = -y(x)` on `𝓝[>] 0` satisfying `y(x) / x → 0` as `x → 0⁺` vanishes on a
right-hand neighborhood of `0`. -/
theorem eventuallyEq_saddle_witness_Ioi {y : ℝ → ℝ}
    (hslope : Tendsto (fun x ↦ y x / x) (𝓝[>] 0) (𝓝 0))
    (hsol : ∀ᶠ x in 𝓝[>] 0, DifferentiableAt ℝ y x ∧ x * deriv y x = -y x) :
    y =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
  have hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ -p.2) (0, 0) := contDiffAt_snd.neg
  have hG : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ p.1) (0, 0) := contDiffAt_fst
  have hdG : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
    simpa using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).fun_neg
  exact eventuallyEq_nhdsWithin_Ioi_of_planarSaddle (m := 0) hF hG (by simp) rfl hdG hdF
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hslope) (by simpa using hsol)
    (tendsto_const_nhds.congr fun x ↦ by simp)
    (Eventually.of_forall fun x ↦ ⟨differentiableAt_const _, by simp⟩)

end SaddleWitnesses

end ODE

end
