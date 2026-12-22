module

public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Divisor
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic

/-!
# Double-Pole Quadratic Residues and Jenkins--Strebel Ring Poles

Double-pole quadratic residues (`quadResidue`) of meromorphic quadratic differentials on Riemann
surfaces, chart independence (`quadResidue_eq_of_mem_maximalAtlas`), quadratic-square and pullback
scaling (`quadResidue_sq`, `quadResidue_pullback`), Jenkins--Strebel ring poles
(`IsStrebelRingPole`), and explicit witnesses on `OnePoint ℂ` (`sphereUnitStrebelOneForm`).

## Main declarations

* `TauCeti.RiemannSurface.QuadraticDifferential.quadResidue`,
  `TauCeti.RiemannSurface.QuadraticDifferential.quadResidue_sq`,
  `TauCeti.RiemannSurface.QuadraticDifferential.quadResidue_pullback`,
  `TauCeti.RiemannSurface.QuadraticDifferential.quadResidue_eq_of_mem_maximalAtlas`.
* `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelRingPole`,
  `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelRingPole.pullback`,
  `TauCeti.RiemannSurface.QuadraticDifferential.strebelCircumference`,
  `TauCeti.RiemannSurface.QuadraticDifferential.strebelCircumference_def`,
  `TauCeti.RiemannSurface.QuadraticDifferential.strebelCircumference_eq_of_isStrebelRingPole`.
* `TauCeti.RiemannSurface.sphereUnitStrebelOneForm`,
  `TauCeti.RiemannSurface.isStrebelRingPole_sphereUnitStrebelOneForm_sq`,
  `TauCeti.RiemannSurface.exists_strebelRingPole_and_not_strebelRingPole_sphere`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

/-! ### Double-pole quadratic residue and Jenkins--Strebel ring poles -/

namespace QuadraticDifferential

section QuadResidue

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The **double-pole quadratic residue** `qres_x(q) ∈ ℂ` of a quadratic differential `q` at
`x : X`: the contour residue at `z₀ = chartAt ℂ x x` of `(z - z₀) * q.coeff (chartAt ℂ x) z`. -/
def quadResidue (q : QuadraticDifferential X) (x : X) : ℂ :=
  Contour.residue (fun z ↦ (z - chartAt ℂ x x) * q.coeff (chartAt ℂ x) z) (chartAt ℂ x x)

/-- Definitional formula for `QuadraticDifferential.quadResidue`. -/
theorem quadResidue_def (q : QuadraticDifferential X) (x : X) :
    q.quadResidue x =
      Contour.residue (fun z ↦ (z - chartAt ℂ x x) * q.coeff (chartAt ℂ x) z) (chartAt ℂ x x) :=
  rfl

/-- `quadResidue` at `x` depends only on the values of `q` on a punctured neighbourhood of `x`. -/
theorem quadResidue_congr {q₁ q₂ : QuadraticDifferential X} {x : X}
    (h : ∀ᶠ y in 𝓝[≠] x, q₁ y = q₂ y) : q₁.quadResidue x = q₂.quadResidue x :=
  Contour.residue_congr_nhdsNE ((coeff_chartAt_eventuallyEq h).mono fun z hz ↦ by
    dsimp only; rw [hz])

/-- Double-pole quadratic residues are homogeneous under constant complex scalar multiplication. -/
@[simp, grind =]
theorem quadResidue_const_smul (c : ℂ) (q : QuadraticDifferential X) (x : X) :
    (c • q).quadResidue x = c * q.quadResidue x := by
  have heq : (fun z ↦ (z - chartAt ℂ x x) * (c • q).coeff (chartAt ℂ x) z) =
      fun z ↦ c * ((z - chartAt ℂ x x) * q.coeff (chartAt ℂ x) z) := by
    funext z; simp only [coeff_const_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [quadResidue_def, heq, Contour.residue_const_mul, ← quadResidue_def]

private theorem meromorphicOrderAt_sub_mul_nonneg {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : _root_.MeromorphicAt f z₀) (h : (-1 : WithTop ℤ) ≤ _root_.meromorphicOrderAt f z₀) :
    0 ≤ _root_.meromorphicOrderAt (fun z ↦ (z - z₀) * f z) z₀ := by
  have hsub : _root_.MeromorphicAt (fun z : ℂ ↦ z - z₀) z₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hm := _root_.meromorphicOrderAt_mul hsub hf
  rw [meromorphicOrderAt_id_sub_const] at hm
  change 0 ≤ _root_.meromorphicOrderAt ((fun z ↦ z - z₀) * f) z₀; rw [hm]
  rcases eq_or_ne (_root_.meromorphicOrderAt f z₀) ⊤ with htop | hnt
  · simp [htop]
  · lift _root_.meromorphicOrderAt f z₀ to ℤ using hnt with k hk
    have hk1 : (-1 : ℤ) ≤ k :=
      WithTop.coe_le_coe.mp ((show ((-1 : ℤ) : WithTop ℤ) = (-1 : WithTop ℤ) from rfl) ▸ h)
    rw [show (1 : WithTop ℤ) + (k : WithTop ℤ) = ((1 + k : ℤ) : WithTop ℤ) from rfl]
    exact WithTop.coe_nonneg.mpr (by omega)

/-- If `q` is meromorphic at `x` with order at least `-1` (in particular if `q` is holomorphic at
`x` or has at most a simple pole), then `q.quadResidue x = 0`. -/
theorem quadResidue_eq_zero_of_neg_one_le_order {q : QuadraticDifferential X} {x : X}
    (hq : q.MeromorphicAt x) (h : (-1 : WithTop ℤ) ≤ q.order x) : q.quadResidue x = 0 :=
  Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
    (((analyticAt_id.sub analyticAt_const).meromorphicAt).mul hq)
    (meromorphicOrderAt_sub_mul_nonneg hq (order_def q x ▸ h))

/-- A quadratic differential holomorphic at `x` has vanishing double-pole quadratic residue. -/
theorem HolomorphicAt.quadResidue_eq_zero {q : QuadraticDifferential X} {x : X}
    (hq : q.HolomorphicAt x) : q.quadResidue x = 0 :=
  quadResidue_eq_zero_of_neg_one_le_order hq.meromorphicAt
    (le_trans (show (-1 : WithTop ℤ) ≤ 0 by decide) hq.order_nonneg)

/-- The zero quadratic differential has vanishing double-pole quadratic residue everywhere. -/
@[simp, grind =]
theorem quadResidue_zero (x : X) : (0 : QuadraticDifferential X).quadResidue x = 0 :=
  (holomorphicAt_zero x).quadResidue_eq_zero

/-- Conversely, if `q` is meromorphic at `x` with `-2 ≤ q.order x` and `q.quadResidue x ≠ 0`, then
`q` has an exact double pole `q.order x = (-2 : ℤ)`. -/
theorem order_eq_neg_two_of_quadResidue_ne_zero {q : QuadraticDifferential X} {x : X}
    (hq : q.MeromorphicAt x) (hord : (-2 : WithTop ℤ) ≤ q.order x)
    (hres : q.quadResidue x ≠ 0) : q.order x = (-2 : ℤ) := by
  rcases eq_or_ne (q.order x) ⊤ with htop | hnt
  · exfalso; exact hres (quadResidue_eq_zero_of_neg_one_le_order hq (htop ▸ le_top))
  · lift q.order x to ℤ using hnt with k hk
    have hk2 : (-2 : ℤ) ≤ k :=
      WithTop.coe_le_coe.mp ((show ((-2 : ℤ) : WithTop ℤ) = (-2 : WithTop ℤ) from rfl) ▸ hord)
    by_contra hne
    have hk_ne : k ≠ -2 := fun h ↦ hne (congrArg (fun m : ℤ ↦ (m : WithTop ℤ)) h)
    have hk1 : (-1 : WithTop ℤ) ≤ q.order x := by
      rw [← hk]
      change ((-1 : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
    exact hres (quadResidue_eq_zero_of_neg_one_le_order hq hk1)

/-- **Quadratic residue of the square of a `1`-form.** If `ω` is meromorphic at `x` with at most a
simple pole (`-1 ≤ ω.order x`), then `ω.sq.quadResidue x = (ω.residue x) ^ 2`. -/
theorem quadResidue_sq {ω : OneForm X} {x : X}
    (hω : ω.MeromorphicAt x) (hord : (-1 : WithTop ℤ) ≤ ω.order x) :
    ω.sq.quadResidue x = (ω.residue x) ^ 2 := by
  set z₀ := chartAt ℂ x x
  have hωm : _root_.MeromorphicAt (ω.coeff (chartAt ℂ x)) z₀ :=
    (OneForm.meromorphicAt_def ω x).mp hω
  have htend : Tendsto (fun z ↦ (z - z₀) * ω.coeff (chartAt ℂ x) z)
      (𝓝[≠] z₀) (𝓝 (ω.residue x)) := by
    rw [OneForm.residue_def]
    exact Contour.tendsto_sub_mul_nhds_residue hωm (OneForm.order_def ω x ▸ hord)
  have htend_sq : Tendsto (fun z ↦ (z - z₀) * ((z - z₀) * ω.sq.coeff (chartAt ℂ x) z))
      (𝓝[≠] z₀) (𝓝 ((ω.residue x) ^ 2)) :=
    (htend.pow 2).congr fun z ↦ by simp only [coeff_sq, Pi.pow_apply]; ring
  exact Contour.residue_eq_of_tendsto_sub_mul
    (((analyticAt_id.sub analyticAt_const).meromorphicAt).mul (meromorphicAt_sq hω)) htend_sq

private theorem quadResidue_pullback_local {f Φ : ℂ → ℂ} {w₀ : ℂ}
    (hf : _root_.MeromorphicAt f (Φ w₀))
    (hord : (-2 : WithTop ℤ) ≤ _root_.meromorphicOrderAt f (Φ w₀))
    (hΦ : AnalyticAt ℂ Φ w₀) (hnc : ¬ EventuallyConst Φ (𝓝 w₀)) :
    Contour.residue (fun w ↦ (w - w₀) * (f (Φ w) * (deriv Φ w) ^ 2)) w₀ =
      (analyticOrderNatAt (fun w ↦ Φ w - Φ w₀) w₀ : ℂ) ^ 2 *
        Contour.residue (fun z ↦ (z - Φ w₀) * f z) (Φ w₀) := by
  have hsub_an : AnalyticAt ℂ (fun w ↦ Φ w - Φ w₀) w₀ := hΦ.sub analyticAt_const
  have htop : analyticOrderAt (fun w ↦ Φ w - Φ w₀) w₀ ≠ ⊤ :=
    fun h ↦ hnc (eventuallyConst_iff_analyticOrderAt_sub_eq_top.mpr h)
  set m := analyticOrderNatAt (fun w ↦ Φ w - Φ w₀) w₀
  have hm_eq : analyticOrderAt (fun w ↦ Φ w - Φ w₀) w₀ = m := by
    rw [← Nat.cast_analyticOrderNatAt htop]
  obtain ⟨h, hh_an, hh_ne, hΦ_eq⟩ := hsub_an.analyticOrderAt_eq_natCast.mp hm_eq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hm0 ↦ hh_ne ?_
    have h0 := hΦ_eq.self_of_nhds; simp [hm0] at h0; exact h0.symm
  obtain ⟨g, hg_an, hf_eq⟩ :=
    Contour.exists_analyticAt_eventuallyEq_zpow_smul hf
      (show ((-2 : ℤ) : WithTop ℤ) ≤ _root_.meromorphicOrderAt f (Φ w₀) from hord)
  have hres_z : Contour.residue (fun z ↦ (z - Φ w₀) * f z) (Φ w₀) = g (Φ w₀) := by
    have hev : (fun z ↦ (z - Φ w₀) * f z) =ᶠ[𝓝[≠] Φ w₀]
        fun z ↦ (z - Φ w₀) ^ (-1 : ℤ) • g z := by
      filter_upwards [hf_eq, self_mem_nhdsWithin] with z hz hzne
      rw [hz, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hp : (z - Φ w₀) * (z - Φ w₀) ^ (-2 : ℤ) = (z - Φ w₀) ^ (-1 : ℤ) := by
        have hzp := zpow_one_add₀ (sub_ne_zero.mpr hzne) (-2 : ℤ)
        norm_num at hzp; simpa using hzp.symm
      rw [hp]
    simpa using Contour.residue_eq_of_eventuallyEq_zpow_smul (by norm_num) hg_an hev
  have hderiv_eq : deriv Φ =ᶠ[𝓝 w₀]
      fun w ↦ (w - w₀) ^ k * (((k + 1 : ℕ) : ℂ) * h w + (w - w₀) * deriv h w) := by
    have hΦ_eq' : Φ =ᶠ[𝓝 w₀] fun w ↦ Φ w₀ + (w - w₀) ^ (k + 1) * h w := by
      filter_upwards [hΦ_eq] with w hw; rw [hk, smul_eq_mul] at hw; linear_combination hw
    filter_upwards [hΦ_eq'.deriv, hh_an.eventually_analyticAt] with w hw hhw
    have hd1 : HasDerivAt (fun u ↦ (u - w₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (w - w₀) ^ k) w := by
      simpa using ((hasDerivAt_id' w).sub_const w₀).fun_pow (k + 1)
    rw [hw, ((hd1.fun_mul hhw.differentiableAt.hasDerivAt).const_add (Φ w₀)).deriv]; ring
  set G : ℂ → ℂ := fun w ↦
    g (Φ w) * ((((k + 1 : ℕ) : ℂ) * h w + (w - w₀) * deriv h w) ^ 2 / (h w) ^ 2)
  have hG_an : AnalyticAt ℂ G w₀ :=
    (hg_an.comp hΦ).mul ((by fun_prop : AnalyticAt ℂ
      (fun w ↦ (((k + 1 : ℕ) : ℂ) * h w + (w - w₀) * deriv h w) ^ 2) w₀).div
        (hh_an.pow 2) (pow_ne_zero 2 hh_ne))
  have hG_val : G w₀ = (m : ℂ) ^ 2 * g (Φ w₀) := by
    simp only [G, hk, sub_self, zero_mul, add_zero, mul_pow]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hh_ne), mul_comm]
  have hev_w : (fun w ↦ (w - w₀) * (f (Φ w) * (deriv Φ w) ^ 2)) =ᶠ[𝓝[≠] w₀]
      fun w ↦ (w - w₀) ^ (-1 : ℤ) • G w := by
    filter_upwards [Tendsto.eventually (hΦ.map_nhdsNE hnc) hf_eq, nhdsWithin_le_nhds hΦ_eq,
      nhdsWithin_le_nhds hderiv_eq,
      nhdsWithin_le_nhds (hh_an.continuousAt.eventually_ne hh_ne),
      self_mem_nhdsWithin] with w hfw hΦw hdw hhw hwne
    have hw_sub : w - w₀ ≠ 0 := sub_ne_zero.mpr hwne
    simp only [smul_eq_mul] at hfw hΦw ⊢
    rw [hfw, hdw, hΦw, hk]; simp only [G, zpow_neg, zpow_ofNat]; field_simp [hw_sub, hhw]; ring
  have hres_w : Contour.residue
      (fun w ↦ (w - w₀) * (f (Φ w) * (deriv Φ w) ^ 2)) w₀ = G w₀ := by
    simpa using Contour.residue_eq_of_eventuallyEq_zpow_smul (by norm_num) hG_an hev_w
  rw [hres_w, hG_val, hres_z]

/-- **Pullback scaling of the double-pole quadratic residue.** -/
theorem quadResidue_pullback [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {q : QuadraticDifferential Y} {φ : X → Y} {x : X}
    (hq : q.MeromorphicAt (φ x)) (hord : (-2 : WithTop ℤ) ≤ q.order (φ x))
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hnc : ¬ EventuallyConst φ (𝓝 x)) :
    (q.pullback φ).quadResidue x = (localMultiplicity φ x : ℂ) ^ 2 * q.quadResidue (φ x) := by
  let Φ := (chartAt ℂ (φ x) ∘ φ) ∘ (chartAt ℂ x).symm
  have hcx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hΦx : Φ (chartAt ℂ x x) = chartAt ℂ (φ x) (φ x) := by simp [Φ, hcx]
  have hΦ_an : AnalyticAt ℂ Φ (chartAt ℂ x x) := analyticAt_chartAt_comp_comp_chartAt_symm hf
  have hΦ_nc : ¬ EventuallyConst Φ (𝓝 (chartAt ℂ x x)) :=
    not_eventuallyConst_chartAt_comp_comp_chartAt_symm hf hnc
  have hev : (fun w ↦ (w - chartAt ℂ x x) * (q.pullback φ).coeff (chartAt ℂ x) w) =ᶠ[𝓝[≠]
      (chartAt ℂ x x)]
      fun w ↦ (w - chartAt ℂ x x) * (q.coeff (chartAt ℂ (φ x)) (Φ w) * (deriv Φ w) ^ 2) := by
    filter_upwards [nhdsWithin_le_nhds (q.coeff_pullback_eventuallyEq hf)] with w hw
    simp only [hw, Pi.mul_apply, Pi.pow_apply, comp_apply, Φ]
  rw [quadResidue_def, Contour.residue_congr_nhdsNE hev,
    quadResidue_pullback_local (Φ := Φ) (by rwa [hΦx]) (by rwa [hΦx, ← order_def]) hΦ_an hΦ_nc]
  simp only [Φ, comp_apply, hcx, ← localMultiplicity_def, quadResidue_def]

/-- **Chart independence of the double-pole quadratic residue.** -/
theorem quadResidue_eq_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {e : OpenPartialHomeomorph X ℂ} {x : X}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source)
    (hq : q.MeromorphicAt x) (hord : (-2 : WithTop ℤ) ≤ q.order x) :
    Contour.residue (fun w ↦ (w - e x) * q.coeff e w) (e x) = q.quadResidue x := by
  have hcx := mem_chart_source ℂ x
  set ψ := chartAt ℂ x ∘ e.symm
  have hψ_an : AnalyticAt ℂ ψ (e x) :=
    TauCeti.analyticAt_symm_trans he (chart_mem_maximalAtlas x) hx hcx
  have hψ' := TauCeti.deriv_symm_trans_ne_zero he (chart_mem_maximalAtlas x) hx hcx
  have hψx : ψ (e x) = chartAt ℂ x x := by simp [ψ, e.left_inv hx]
  have hm1 : analyticOrderNatAt (fun w ↦ ψ w - ψ (e x)) (e x) = 1 := by
    rw [analyticOrderNatAt, hψ_an.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hψ', ENat.toNat_one]
  have hψ_nc : ¬ EventuallyConst ψ (𝓝 (e x)) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top,
      hψ_an.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hψ']; exact ENat.one_ne_top
  have hev : (fun w ↦ (w - e x) * q.coeff e w) =ᶠ[𝓝[≠] (e x)]
      fun w ↦ (w - e x) * (q.coeff (chartAt ℂ x) (ψ w) * (deriv ψ w) ^ 2) := by
    filter_upwards [nhdsWithin_le_nhds
      (q.coeff_eventuallyEq (chart_mem_maximalAtlas x) he hcx hx)] with w hw
    simp only [hw, Pi.mul_apply, Pi.pow_apply, comp_apply, ψ]
  rw [Contour.residue_congr_nhdsNE hev,
    quadResidue_pullback_local (by rwa [hψx]) (by rwa [hψx, ← order_def]) hψ_an hψ_nc,
    hm1, hψx, Nat.cast_one, one_pow, one_mul, quadResidue_def]

/-- A point `x : X` is a **Jenkins--Strebel ring pole** of circumference `L : ℝ` for `q` when
`0 < L`, `q` is meromorphic at `x` with `q.order x = (-2 : ℤ)`, and
`q.quadResidue x = -((L : ℂ) / (2 * Real.pi)) ^ 2`. -/
def IsStrebelRingPole (q : QuadraticDifferential X) (x : X) (L : ℝ) : Prop :=
  0 < L ∧ q.MeromorphicAt x ∧ q.order x = (-2 : ℤ) ∧
    q.quadResidue x = -(((L : ℂ) / (2 * Real.pi)) ^ 2)

/-- Characterization of `QuadraticDifferential.IsStrebelRingPole`. -/
@[simp, grind =]
theorem isStrebelRingPole_iff (q : QuadraticDifferential X) (x : X) (L : ℝ) :
    q.IsStrebelRingPole x L ↔
      0 < L ∧ q.MeromorphicAt x ∧ q.order x = (-2 : ℤ) ∧
        q.quadResidue x = -(((L : ℂ) / (2 * Real.pi)) ^ 2) := Iff.rfl

/-- The circumference `L > 0` of a Jenkins--Strebel ring pole at `x` is uniquely determined. -/
theorem IsStrebelRingPole.eq_of_isStrebelRingPole {q : QuadraticDifferential X} {x : X}
    {L₁ L₂ : ℝ} (h₁ : q.IsStrebelRingPole x L₁) (h₂ : q.IsStrebelRingPole x L₂) : L₁ = L₂ := by
  have hsq_c : (((L₁ / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 = (((L₂ / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 := by
    push_cast; exact neg_inj.mp (h₁.2.2.2.symm.trans h₂.2.2.2)
  have hsq_r : (L₁ / (2 * Real.pi)) ^ 2 = (L₂ / (2 * Real.pi)) ^ 2 := by exact_mod_cast hsq_c
  have hpi : 0 < 2 * Real.pi := by positivity
  have hl₁ := h₁.1; have hl₂ := h₂.1
  have hmul : (L₁ - L₂) * (L₁ + L₂) = 0 := by
    have := congrArg (· * (2 * Real.pi) ^ 2) (sub_eq_zero.mpr hsq_r)
    field_simp [hpi.ne'] at this; linarith
  rcases mul_eq_zero.mp hmul with hsub | hadd <;> linarith

/-- **Pullback of a Jenkins--Strebel ring pole.** -/
theorem IsStrebelRingPole.pullback [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {q : QuadraticDifferential Y} {φ : X → Y} {x : X} {L : ℝ}
    (hpole : q.IsStrebelRingPole (φ x) L)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hnc : ¬ EventuallyConst φ (𝓝 x)) :
    (q.pullback φ).IsStrebelRingPole x ((localMultiplicity φ x : ℝ) * L) := by
  rcases hpole with ⟨hL, hq, hord, hres⟩
  have hm_pos : 0 < localMultiplicity φ x := (localMultiplicity_pos_iff hf).2 hnc
  refine ⟨mul_pos (Nat.cast_pos.mpr hm_pos) hL, hq.pullback hf, ?_, ?_⟩
  · rw [order_pullback_of_eq_int hq hord hf hnc]; congr 1; ring
  · rw [quadResidue_pullback hq (by rw [hord]; rfl) hf hnc, hres]; push_cast; ring

/-- Intrinsic Jenkins--Strebel ring-pole circumference `2π √(-Re(quadResidue q p))` at `p`. -/
def strebelCircumference (q : QuadraticDifferential X) (p : X) : ℝ :=
  2 * Real.pi * Real.sqrt (-(q.quadResidue p).re)

/-- Definitional formula for `QuadraticDifferential.strebelCircumference`. -/
lemma strebelCircumference_def (q : QuadraticDifferential X) (p : X) :
    q.strebelCircumference p = 2 * Real.pi * Real.sqrt (-(q.quadResidue p).re) := rfl

/-- At any Jenkins--Strebel ring pole of circumference `L > 0`, `q.strebelCircumference p = L`. -/
theorem strebelCircumference_eq_of_isStrebelRingPole {q : QuadraticDifferential X} {p : X} {L : ℝ}
    (hp : q.IsStrebelRingPole p L) : q.strebelCircumference p = L := by
  rw [strebelCircumference_def, hp.2.2.2]
  have hre : (-(((L : ℂ) / (2 * Real.pi)) ^ 2)).re = -((L / (2 * Real.pi)) ^ 2) := by
    have h : ((L : ℂ) / (2 * Real.pi)) ^ 2 = (((L / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.neg_re, Complex.ofReal_re]
  rw [hre, neg_neg, Real.sqrt_sq (div_nonneg hp.1.le (by positivity))]
  field_simp [Real.pi_ne_zero]

end QuadResidue

end QuadraticDifferential

/-! ### Explicit non-vacuity and non-tautology witnesses on `OnePoint ℂ` -/

section Witnesses

/-- Explicit meromorphic `1`-form `(i / (2π z)) dz` on `OnePoint ℂ`, whose quadratic square has a
Jenkins--Strebel ring pole of circumference `1` at `0`. -/
def sphereUnitStrebelOneForm : OneForm (OnePoint ℂ) :=
  (Complex.I / (2 * Real.pi)) •
    ((affineChart : OnePoint ℂ → ℂ)⁻¹ • sphereCoordinateDifferential)

/-- Definitional formula for `sphereUnitStrebelOneForm`. -/
theorem sphereUnitStrebelOneForm_def :
    sphereUnitStrebelOneForm =
      (Complex.I / (2 * Real.pi)) •
        ((affineChart : OnePoint ℂ → ℂ)⁻¹ • sphereCoordinateDifferential) := rfl

/-- In the affine coordinate chart on `OnePoint ℂ`, `sphereUnitStrebelOneForm` has local
coefficient `z ↦ (i / (2π)) * z⁻¹`. -/
@[simp, grind =]
theorem coeff_sphereUnitStrebelOneForm_affineChart :
    sphereUnitStrebelOneForm.coeff affineChart =
      fun z ↦ (Complex.I / (2 * Real.pi)) * z⁻¹ := by
  funext z; rw [sphereUnitStrebelOneForm_def]; simp

/-- `sphereUnitStrebelOneForm` is meromorphic at every point of `OnePoint ℂ`. -/
theorem meromorphicAt_sphereUnitStrebelOneForm (x : OnePoint ℂ) :
    sphereUnitStrebelOneForm.MeromorphicAt x := by
  have hm : RiemannSurface.MeromorphicAt (affineChart : OnePoint ℂ → ℂ) x := by
    rw [← MeromorphicFunction.finitePart_coordinate]
    exact MeromorphicFunction.coordinate.meromorphicAt_finitePart x
  exact ((meromorphicAt_sphereCoordinateDifferential x).smul hm.inv).const_smul _

/-- `sphereUnitStrebelOneForm` has a simple pole (`order = -1`) at `0 : OnePoint ℂ`. -/
theorem order_sphereUnitStrebelOneForm_zero :
    sphereUnitStrebelOneForm.order ((0 : ℂ) : OnePoint ℂ) = (-1 : ℤ) := by
  have hc : (Complex.I / (2 * Real.pi) : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [sphereUnitStrebelOneForm_def, OneForm.order_const_smul hc, OneForm.order_def,
    chartAt_coe, affineChart_coe]
  have hcoeff : ((affineChart : OnePoint ℂ → ℂ)⁻¹ • sphereCoordinateDifferential).coeff
      affineChart = (id : ℂ → ℂ)⁻¹ := by funext z; simp
  rw [hcoeff, _root_.meromorphicOrderAt_inv, _root_.meromorphicOrderAt_id]; rfl

/-- `sphereUnitStrebelOneForm` has residue `i / (2π)` at `0 : OnePoint ℂ`. -/
theorem residue_sphereUnitStrebelOneForm_zero :
    sphereUnitStrebelOneForm.residue ((0 : ℂ) : OnePoint ℂ) = Complex.I / (2 * Real.pi) := by
  rw [OneForm.residue_def, chartAt_coe, affineChart_coe,
    coeff_sphereUnitStrebelOneForm_affineChart]
  simpa using Contour.residue_const_mul_sub_inv (Complex.I / (2 * Real.pi)) 0

/-- **Positive witness for `IsStrebelRingPole` on `OnePoint ℂ`.** -/
theorem isStrebelRingPole_sphereUnitStrebelOneForm_sq :
    sphereUnitStrebelOneForm.sq.IsStrebelRingPole ((0 : ℂ) : OnePoint ℂ) 1 := by
  have hω := meromorphicAt_sphereUnitStrebelOneForm ((0 : ℂ) : OnePoint ℂ)
  have hord := order_sphereUnitStrebelOneForm_zero
  refine ⟨zero_lt_one, QuadraticDifferential.meromorphicAt_sq hω, ?_, ?_⟩
  · rw [QuadraticDifferential.order_sq hω, hord, two_nsmul, ← WithTop.coe_add]; norm_num
  · rw [QuadraticDifferential.quadResidue_sq hω (by rw [hord]; rfl),
      residue_sphereUnitStrebelOneForm_zero, div_pow, Complex.I_sq]
    push_cast; ring

/-- **Existential positive and negative witnesses on `[Nontrivial (OnePoint ℂ)]`.** -/
theorem exists_strebelRingPole_and_not_strebelRingPole_sphere :
    Nontrivial (OnePoint ℂ) ∧
      (∃ q : QuadraticDifferential (OnePoint ℂ),
        q.IsStrebelRingPole ((0 : ℂ) : OnePoint ℂ) 1) ∧
      (∃ q : QuadraticDifferential (OnePoint ℂ),
        ¬ q.IsStrebelRingPole ((0 : ℂ) : OnePoint ℂ) 1) ∧
      (0 : QuadraticDifferential (OnePoint ℂ)) ∈
        holomorphicQuadraticDifferentials (OnePoint ℂ) ∧
      sphereCoordinateDifferential.sq ∉
        holomorphicQuadraticDifferentials (OnePoint ℂ) := by
  refine ⟨⟨((0 : ℂ) : OnePoint ℂ), ∞, OnePoint.coe_ne_infty 0⟩,
    ⟨sphereUnitStrebelOneForm.sq, isStrebelRingPole_sphereUnitStrebelOneForm_sq⟩,
    ⟨sphereCoordinateDifferential.sq, fun h ↦ ?_⟩,
    Submodule.zero_mem _, fun hhol ↦ ?_⟩
  · have h0 : sphereCoordinateDifferential.sq.order ((0 : ℂ) : OnePoint ℂ) = 0 := by
      rw [QuadraticDifferential.order_sq (meromorphicAt_sphereCoordinateDifferential _),
        order_sphereCoordinateDifferential_coe, smul_zero]
    exact (by decide : (0 : WithTop ℤ) ≠ ((-2 : ℤ) : WithTop ℤ)) (h0.symm.trans h.2.2.1)
  · have hnn := (mem_holomorphicQuadraticDifferentials.1 hhol ∞).order_nonneg
    rw [QuadraticDifferential.order_sq (meromorphicAt_sphereCoordinateDifferential ∞),
      order_sphereCoordinateDifferential_infty, two_nsmul, ← WithTop.coe_add] at hnn
    exact (by decide : ¬ (0 : WithTop ℤ) ≤ ((-4 : ℤ) : WithTop ℤ)) hnn

end Witnesses

end TauCeti.RiemannSurface
