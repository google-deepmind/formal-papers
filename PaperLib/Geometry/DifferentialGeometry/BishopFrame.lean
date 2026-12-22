module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Orthonormal Moving Frames and Bishop's Theorem in Euclidean Space

This module develops smooth orthonormal moving frames along regular curves in Euclidean space
`EuclideanSpace ℝ (Fin m)` and proves Bishop's existence theorem and $\mathrm{O}(n)$-classification
for rotation-minimizing (normal-parallel) frames in $\mathbb{R}^{n+1}$:

1. Open-interval diffeomorphism to $\mathbb{R}$, smooth $\mathbb{S}^1$ angle lifting, and global
   existence/uniqueness for smooth $\mathrm{O}(m)$-valued solutions of $Z' = X Z$.
2. Frame rows, row-orthonormality of $\mathrm{O}(m)$, regular / unit-speed / $2$-regular curves,
   linear independence of $(\gamma', \gamma'')$, and smooth unit-speed reparametrization.
3. Adapted orthonormal moving frames, skew-symmetric frame coefficient matrices, block-diagonal
   lifted normal matrices $\mathrm{diag}(1, Q)$, and the $\mathrm{O}(m)$ gauge ODE
   $G' = X_1 G - G X_0$.
4. Bishop matrices, Bishop's existence theorem with prescribed initial frame, the $\mathrm{O}(n)$
   classification of Bishop frames, and concrete Euclidean $4$-space witnesses.

## Main declarations

- `InnerProductGeometry.exists_contDiff_diffeo_open_interval`,
  `InnerProductGeometry.exists_contDiffOn_angle_lift`,
  `InnerProductGeometry.exists_orthogonal_matrix_ode_on`,
  `InnerProductGeometry.eqOn_of_hasDerivAt_matrix_mul_left`.
- `InnerProductGeometry.frameRow`, `InnerProductGeometry.IsRegularCurveOn`,
  `InnerProductGeometry.IsArcLengthCurveOn`, `InnerProductGeometry.IsTwoRegularCurveOn`,
  `InnerProductGeometry.isTwoRegularCurveOn_iff_linearIndependent`,
  `InnerProductGeometry.exists_arcLength_reparam_on`.
- `InnerProductGeometry.IsCurveFrameOn`, `InnerProductGeometry.HasFrameCoeffMatrixOn`,
  `InnerProductGeometry.frameCoeffMatrix`, `InnerProductGeometry.liftNormalMatrix`,
  `InnerProductGeometry.hasDerivAt_frameTransform`,
  `InnerProductGeometry.hasDerivAt_mul_of_frameTransform`.
- `InnerProductGeometry.bishopMatrix`, `InnerProductGeometry.IsBishopFrameOn`,
  `InnerProductGeometry.AdmitsBishopFrameOn`,
  `InnerProductGeometry.exists_orthogonal_with_row_zero`,
  `InnerProductGeometry.exists_isBishopFrameOn_with_init`,
  `InnerProductGeometry.IsRegularCurveOn.admitsBishopFrameOn`,
  `InnerProductGeometry.isBishopFrameOn_iff_exists_orthogonal`.

## References

* Hiraku Nozawa, Subaru Nomoto, *Generalized Bishop frames on curves on E^4*, arXiv:2201.03022
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

namespace InnerProductGeometry

/-! ### Section 1: Open-interval diffeomorphism, circle angle lift, and $\mathrm{O}(m)$ ODEs -/

section OpenIntervalODE

private lemma not_open_endpoint {S : Set ℝ} {x : ℝ} (hS : IsOpen S) (hx : x ∈ S) :
    (¬ ∀ y ∈ S, x ≤ y) ∧ (¬ ∀ y ∈ S, y ≤ x) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hS x hx
  have hlt : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : x - ε / 2 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg]; exact hlt
    linarith [h _ (hb hm)]
  · have hm : x + ε / 2 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring]; exact hlt
    linarith [h _ (hb hm)]

private lemma isOpen_interval_cases {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    I = univ ∨ (∃ a < s₀, I = Ioi a) ∨ (∃ b > s₀, I = Iio b) ∨
      (∃ a b, a < s₀ ∧ s₀ < b ∧ I = Ioo a b) := by
  have hmem := hI_conn.isPreconnected.mem_intervals
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h
  · rw [h] at hI_open hs₀
    exact ((not_open_endpoint hI_open ⟨le_rfl, hs₀.1.trans hs₀.2⟩).1 fun _ hy ↦ hy.1).elim
  · rw [h] at hI_open hs₀
    exact ((not_open_endpoint hI_open ⟨le_rfl, hs₀.1.trans_lt hs₀.2⟩).1 fun _ hy ↦ hy.1).elim
  · rw [h] at hI_open hs₀
    exact ((not_open_endpoint hI_open ⟨hs₀.1.trans_le hs₀.2, le_rfl⟩).2 fun _ hy ↦ hy.2).elim
  · rw [h] at hs₀; exact Or.inr <| Or.inr <| Or.inr ⟨sInf I, sSup I, hs₀.1, hs₀.2, h⟩
  · rw [h] at hI_open; exact ((not_open_endpoint hI_open le_rfl).1 fun _ hy ↦ hy).elim
  · rw [h] at hs₀; exact Or.inr <| Or.inl ⟨sInf I, hs₀, h⟩
  · rw [h] at hI_open; exact ((not_open_endpoint hI_open le_rfl).2 fun _ hy ↦ hy).elim
  · rw [h] at hs₀; exact Or.inr <| Or.inr <| Or.inl ⟨sSup I, hs₀, h⟩
  · exact Or.inl h
  · rw [h] at hs₀; exact hs₀.elim

/-- Every nonempty open connected interval $I \subseteq \mathbb{R}$ containing $s_0$ admits an
orientation-preserving $C^\infty$ diffeomorphism $\varphi : \mathbb{R} \to I$ with smooth inverse
$\psi$ on $I$ centered at $\varphi(0) = s_0$ and $\psi(s_0) = 0$. -/
theorem exists_contDiff_diffeo_open_interval {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiffOn ℝ ∞ ψ I ∧
      φ 0 = s₀ ∧ ψ s₀ = 0 ∧ (∀ u, φ u ∈ I) ∧ (∀ u, 0 < deriv φ u) ∧
      (∀ u, ψ (φ u) = u) ∧ ∀ s ∈ I, φ (ψ s) = s := by
  rcases isOpen_interval_cases hI_open hI_conn hs₀ with
    rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · refine ⟨fun u ↦ s₀ + u, fun s ↦ s - s₀, contDiff_const.add contDiff_id,
      (contDiff_id.sub contDiff_const).contDiffOn, by ring, by ring, fun _ ↦ mem_univ _,
      fun u ↦ ?_, fun _ ↦ by ring, fun _ _ ↦ by ring⟩
    rw [(by simpa using (hasDerivAt_id u).const_add s₀ : HasDerivAt (fun x ↦ s₀ + x) 1 u).deriv]
    positivity
  · have hpos : 0 < s₀ - a := sub_pos.mpr ha
    refine ⟨fun u ↦ a + (s₀ - a) * Real.exp u, fun s ↦ Real.log ((s - a) / (s₀ - a)),
      contDiff_const.add (contDiff_const.mul Real.contDiff_exp),
      Real.contDiffOn_log.comp (((contDiff_id.sub contDiff_const).div_const (s₀ - a)).contDiffOn)
        fun s hs ↦ (div_pos (sub_pos.mpr hs) hpos).ne',
      by simp, by simp [div_self hpos.ne'],
      fun u ↦ by simp only [mem_Ioi]; linarith [mul_pos hpos (Real.exp_pos u)],
      fun u ↦ ?_, fun u ↦ ?_, fun s hs ↦ ?_⟩
    · have hd : HasDerivAt (fun x ↦ a + (s₀ - a) * Real.exp x) ((s₀ - a) * Real.exp u) u := by
        simpa using ((Real.hasDerivAt_exp u).const_mul (s₀ - a)).const_add a
      rw [hd.deriv]; exact mul_pos hpos (Real.exp_pos u)
    · dsimp only
      rw [show (a + (s₀ - a) * Real.exp u - a) / (s₀ - a) = Real.exp u by
        field_simp [hpos.ne']; ring, Real.log_exp]
    · dsimp only; rw [Real.exp_log (div_pos (sub_pos.mpr hs) hpos)]; field_simp [hpos.ne']; ring
  · have hpos : 0 < b - s₀ := sub_pos.mpr hb
    refine ⟨fun u ↦ b - (b - s₀) * Real.exp (-u), fun s ↦ -Real.log ((b - s) / (b - s₀)),
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)),
      (Real.contDiffOn_log.comp (((contDiff_const.sub contDiff_id).div_const (b - s₀)).contDiffOn)
        fun s hs ↦ (div_pos (sub_pos.mpr hs) hpos).ne').neg,
      by simp, by simp [div_self hpos.ne'],
      fun u ↦ by simp only [mem_Iio]; linarith [mul_pos hpos (Real.exp_pos (-u))],
      fun u ↦ ?_, fun u ↦ ?_, fun s hs ↦ ?_⟩
    · have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
      have hd : HasDerivAt (fun x ↦ b - (b - s₀) * Real.exp (-x)) ((b - s₀) * Real.exp (-u)) u :=
        ((hasDerivAt_const u b).sub (hexp.const_mul (b - s₀))).congr_deriv (by ring)
      rw [hd.deriv]; exact mul_pos hpos (Real.exp_pos (-u))
    · dsimp only
      rw [show (b - (b - (b - s₀) * Real.exp (-u))) / (b - s₀) = Real.exp (-u) by
        field_simp [hpos.ne']; ring, Real.log_exp, neg_neg]
    · dsimp only; rw [neg_neg, Real.exp_log (div_pos (sub_pos.mpr hs) hpos)]
      field_simp [hpos.ne']; ring
  · have hpa : 0 < s₀ - a := sub_pos.mpr ha
    have hpb : 0 < b - s₀ := sub_pos.mpr hb
    have hab : 0 < b - a := by linarith
    let c : ℝ := (s₀ - a) / (b - s₀)
    have hc : 0 < c := div_pos hpa hpb
    let φ : ℝ → ℝ := fun u ↦ (a + b * c * Real.exp u) / (1 + c * Real.exp u)
    let ψ : ℝ → ℝ := fun s ↦ Real.log (((s - a) / (b - s)) / c)
    have hden : ∀ u, 0 < 1 + c * Real.exp u := fun u ↦ by positivity
    refine ⟨φ, ψ,
      (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).div
        (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)) fun u ↦ (hden u).ne',
      Real.contDiffOn_log.comp
        ((((contDiff_id.sub contDiff_const).contDiffOn).div
          ((contDiff_const.sub contDiff_id).contDiffOn)
          fun s hs ↦ (sub_pos.mpr (mem_Ioo.mp hs).2).ne').div_const c)
        fun s hs ↦ (div_pos (div_pos (sub_pos.mpr (mem_Ioo.mp hs).1)
          (sub_pos.mpr (mem_Ioo.mp hs).2)) hc).ne',
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [φ, c]; rw [Real.exp_zero, mul_one, mul_one]; field_simp [hpb.ne']; ring
    · dsimp only [ψ, c]; rw [div_self hc.ne', Real.log_one]
    · intro u; refine ⟨?_, ?_⟩ <;> dsimp only [φ]
      · rw [lt_div_iff₀ (hden u)]; nlinarith [mul_pos hc (Real.exp_pos u)]
      · rw [div_lt_iff₀ (hden u)]; nlinarith [mul_pos hc (Real.exp_pos u)]
    · intro u
      have hd1 : HasDerivAt (fun x ↦ a + b * c * Real.exp x) (b * c * Real.exp u) u := by
        simpa using ((Real.hasDerivAt_exp u).const_mul (b * c)).const_add a
      have hd2 : HasDerivAt (fun x ↦ 1 + c * Real.exp x) (c * Real.exp u) u := by
        simpa using ((Real.hasDerivAt_exp u).const_mul c).const_add 1
      have hq : HasDerivAt φ (((b - a) * c * Real.exp u) / (1 + c * Real.exp u) ^ 2) u :=
        (hd1.div hd2 (hden u).ne').congr_deriv (by ring)
      rw [hq.deriv]
      exact div_pos (mul_pos (mul_pos hab hc) (Real.exp_pos u)) (pow_pos (hden u) 2)
    · intro u
      have hdne : (1 + c * Real.exp u) ≠ 0 := (hden u).ne'
      have h1 : φ u - a = (b - a) * (c * Real.exp u) / (1 + c * Real.exp u) := by
        dsimp only [φ]; field_simp [hdne]; ring
      have h2 : b - φ u = (b - a) / (1 + c * Real.exp u) := by
        dsimp only [φ]; field_simp [hdne]; ring
      dsimp only [ψ]
      rw [h1, h2, show (b - a) * (c * Real.exp u) / (1 + c * Real.exp u) /
        ((b - a) / (1 + c * Real.exp u)) / c = Real.exp u by field_simp [hab.ne', hdne, hc.ne'],
        Real.log_exp]
    · intro s hs
      have hs1 : 0 < s - a := sub_pos.mpr (mem_Ioo.mp hs).1
      have hs2 : 0 < b - s := sub_pos.mpr (mem_Ioo.mp hs).2
      dsimp only [φ, ψ]; rw [Real.exp_log (div_pos (div_pos hs1 hs2) hc)]
      rw [show 1 + c * ((s - a) / (b - s) / c) = (b - a) / (b - s) by
        field_simp [hc.ne', hs2.ne']; ring]
      field_simp [hc.ne', hs2.ne', hab.ne']; ring

/-- **Smooth $\mathbb{S}^1$ angle lifting on open intervals**: every $C^\infty$ unit-circle map
$(u_1, u_2) : I \to \mathbb{S}^1$ on a nonempty open connected interval $I \subseteq \mathbb{R}$
lifts to a $C^\infty$ angle function $\theta$ on $I$ with $\cos\theta = u_1$, $\sin\theta = u_2$,
and $\theta'(s) = u_1(s) u'_2(s) - u_2(s) u'_1(s)$ for all $s \in I$. -/
theorem exists_contDiffOn_angle_lift {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContDiffOn ℝ ∞ u₁ I) (hu₂ : ContDiffOn ℝ ∞ u₂ I)
    (hunit : ∀ s ∈ I, u₁ s ^ 2 + u₂ s ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
      (∀ s ∈ I, Real.cos (θ s) = u₁ s ∧ Real.sin (θ s) = u₂ s) ∧
      ∀ s ∈ I, HasDerivAt θ (u₁ s * deriv u₂ s - u₂ s * deriv u₁ s) s := by
  obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
  obtain ⟨φ, ψ, hφ, hψ, _, _, hφ_mem, _, _, hφψ⟩ :=
    exists_contDiff_diffeo_open_interval hI_open hI_conn hs₀
  let v₁ : ℝ → ℝ := u₁ ∘ φ
  let v₂ : ℝ → ℝ := u₂ ∘ φ
  have hv₁ : ContDiff ℝ ∞ v₁ := hu₁.comp_contDiff hφ hφ_mem
  have hv₂ : ContDiff ℝ ∞ v₂ := hu₂.comp_contDiff hφ hφ_mem
  have hv_unit : ∀ t, v₁ t ^ 2 + v₂ t ^ 2 = 1 := fun t ↦ hunit (φ t) (hφ_mem t)
  have hv_orth : ∀ t, v₁ t * deriv v₁ t + v₂ t * deriv v₂ t = 0 := fun t ↦ by
    have hd1 := ((hv₁.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have hd2 := ((hv₂.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have hsum := ((hd1.pow 2).add (hd2.pow 2)).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hv_unit))
    norm_num at hsum; linarith
  let z₀ : ℂ := ⟨v₁ 0, v₂ 0⟩
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h0 := hv_unit 0; simp only [z₀, sq] at h0 ⊢; rw [h0, Real.sqrt_one]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₀_norm; norm_num at hz₀_norm
  let θ₀ : ℝ := Complex.arg z₀
  have hcos₀ : Real.cos θ₀ = v₁ 0 := by rw [Complex.cos_arg hz₀_ne, hz₀_norm, div_one]
  have hsin₀ : Real.sin θ₀ = v₂ 0 := by rw [Complex.sin_arg, hz₀_norm, div_one]
  let g : ℝ → ℝ := fun t ↦ v₁ t * deriv v₂ t - v₂ t * deriv v₁ t
  have hg_smooth : ContDiff ℝ ∞ g :=
    (hv₁.mul (contDiff_infty_iff_deriv.mp hv₂).2).sub
      (hv₂.mul (contDiff_infty_iff_deriv.mp hv₁).2)
  let θt : ℝ → ℝ := fun t ↦ θ₀ + ∫ r in (0 : ℝ)..t, g r
  have hθt_hasDeriv : ∀ t, HasDerivAt θt (g t) t := fun t ↦
    ((hg_smooth.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add θ₀
  have hθt_smooth : ContDiff ℝ ∞ θt := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hθt_hasDeriv t).differentiableAt, ?_⟩
    rw [show deriv θt = g from funext fun t ↦ (hθt_hasDeriv t).deriv]; exact hg_smooth
  let F : ℝ → ℝ := fun t ↦ v₁ t * Real.cos (θt t) + v₂ t * Real.sin (θt t)
  have hF_deriv : ∀ t, HasDerivAt F 0 t := fun t ↦ by
    have hd1 := ((hv₁.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have hd2 := ((hv₂.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    refine ((hd1.mul ((Real.hasDerivAt_cos (θt t)).comp t (hθt_hasDeriv t))).add
      (hd2.mul ((Real.hasDerivAt_sin (θt t)).comp t (hθt_hasDeriv t)))).congr_deriv ?_
    simp only [Function.comp_apply, g]
    linear_combination Real.cos (θt t) * (-deriv v₁ t * hv_unit t + v₁ t * hv_orth t) +
      Real.sin (θt t) * (-deriv v₂ t * hv_unit t + v₂ t * hv_orth t)
  have hF_eq_one : ∀ t, F t = 1 := fun t ↦ by
    rw [is_const_of_deriv_eq_zero (fun r ↦ (hF_deriv r).differentiableAt)
      (fun r ↦ (hF_deriv r).deriv) t 0]
    dsimp only [F, θt]; rw [intervalIntegral.integral_same, add_zero, hcos₀, hsin₀]
    linarith [hv_unit 0, sq (v₁ 0), sq (v₂ 0)]
  have hθt_trig : ∀ t, Real.cos (θt t) = v₁ t ∧ Real.sin (θt t) = v₂ t := fun t ↦ by
    have hFt := hF_eq_one t; dsimp only [F] at hFt
    have hsq : (Real.cos (θt t) - v₁ t) ^ 2 + (Real.sin (θt t) - v₂ t) ^ 2 = 0 := by
      linarith [Real.cos_sq_add_sin_sq (θt t), hv_unit t]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (θt t) - v₂ t)])),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.cos (θt t) - v₁ t)]))⟩
  let θ : ℝ → ℝ := θt ∘ ψ
  have hθ_smooth : ContDiffOn ℝ ∞ θ I := hθt_smooth.comp_contDiffOn hψ
  have hθ_trig : ∀ s ∈ I, Real.cos (θ s) = u₁ s ∧ Real.sin (θ s) = u₂ s := fun s hs ↦ by
    simpa only [θ, Function.comp_apply, v₁, v₂, hφψ s hs] using hθt_trig (ψ s)
  refine ⟨θ, hθ_smooth, hθ_trig, fun s hs ↦ ?_⟩
  have hθ_diff : HasDerivAt θ (deriv θ s) s :=
    ((hθ_smooth.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  refine hθ_diff.congr_deriv ?_
  have hd_u₁ : HasDerivAt u₁ (deriv u₁ s) s :=
    ((hu₁.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hd_u₂ : HasDerivAt u₂ (deriv u₂ s) s :=
    ((hu₂.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have h1 := ((Real.hasDerivAt_cos (θ s)).comp s hθ_diff).unique
    (hd_u₁.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦
      (hθ_trig r hr).1))
  have h2 := ((Real.hasDerivAt_sin (θ s)).comp s hθ_diff).unique
    (hd_u₂.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦
      (hθ_trig r hr).2))
  rw [(hθ_trig s hs).2] at h1; rw [(hθ_trig s hs).1] at h2
  linear_combination -deriv θ s * hunit s hs + u₁ s * h2 - u₂ s * h1

private lemma orth_mul_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) : A * Aᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (n := Fin m) (R := ℝ)).mp hA

private lemma orth_transpose_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Aᵀ * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (n := Fin m) (R := ℝ)).mp hA

private lemma contDiff_dysonSeriesLeft_infty {m : ℕ} {X : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (TauCeti.dysonSeriesLeft X) := by
  rw [contDiff_infty]; intro n
  exact (TauCeti.contDiff_dysonSeriesLeft (n := n) (hX.of_le (by simp))).of_le
    (by exact_mod_cast Nat.le_succ n)

private lemma dysonSeriesLeft_mem_orthogonalGroup {m : ℕ} {X : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hX : Continuous X) (hskew : ∀ t, (X t)ᵀ = -X t) (t : ℝ) :
    TauCeti.dysonSeriesLeft X t ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  have hΓ := TauCeti.hasDerivAt_dysonSeriesLeft hX
  have hΓt : ∀ s, HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft X r)ᵀ)
      (-(TauCeti.dysonSeriesLeft X s)ᵀ * X s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft X r)ᵀ)
        ((X s * TauCeti.dysonSeriesLeft X s)ᵀ) s :=
      hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦
        hasDerivAt_matrix_iff_entrywise.mp (hΓ s) j i
    refine h1.congr_deriv ?_
    rw [Matrix.transpose_mul, hskew s, Matrix.mul_neg, Matrix.neg_mul]
  have hd : ∀ s, HasDerivAt (fun r ↦ (TauCeti.dysonSeriesLeft X r)ᵀ * TauCeti.dysonSeriesLeft X r)
      0 s := fun s ↦ ((hΓt s).mul (hΓ s)).congr_deriv (by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [TauCeti.dysonSeriesLeft_zero] using hconst

/-- **Global existence of smooth $\mathrm{O}(m)$-valued solutions to skew-symmetric linear ODEs on
open intervals**: for any $C^\infty$ skew-symmetric matrix path $X$ on a nonempty open connected
interval $I \subseteq \mathbb{R}$, $s_0 \in I$, and $Z_0 \in \mathrm{O}(m)$, there exists a
$C^\infty$ map $Z : \mathbb{R} \to M_m(\mathbb{R})$ on $I$ with $Z(s_0) = Z_0$,
$Z(s) \in \mathrm{O}(m)$, and $Z'(s) = X(s) Z(s)$ for all $s \in I$. -/
theorem exists_orthogonal_matrix_ode_on {m : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    {X : ℝ → Matrix (Fin m) (Fin m) ℝ} (hX : ContDiffOn ℝ ∞ X I)
    (hskew : ∀ s ∈ I, (X s)ᵀ = -X s)
    {Z₀ : Matrix (Fin m) (Fin m) ℝ} (hZ₀ : Z₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ∃ Z : ℝ → Matrix (Fin m) (Fin m) ℝ, ContDiffOn ℝ ∞ Z I ∧ Z s₀ = Z₀ ∧
      (∀ s ∈ I, Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      ∀ s ∈ I, HasDerivAt Z (X s * Z s) s := by
  obtain ⟨φ, ψ, hφ, hψ, _, hψ0, hφ_mem, _, _, hφψ⟩ :=
    exists_contDiff_diffeo_open_interval hI_open hI_conn hs₀
  let Xt : ℝ → Matrix (Fin m) (Fin m) ℝ := fun u ↦ deriv φ u • X (φ u)
  have hXt_smooth : ContDiff ℝ ∞ Xt :=
    (contDiff_infty_iff_deriv.mp hφ).2.smul (hX.comp_contDiff hφ hφ_mem)
  have hXt_skew : ∀ u, (Xt u)ᵀ = -Xt u := fun u ↦ by
    simp only [Xt, Matrix.transpose_smul, hskew (φ u) (hφ_mem u), smul_neg]
  let Γ : ℝ → Matrix (Fin m) (Fin m) ℝ := TauCeti.dysonSeriesLeft Xt
  let Z : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ Γ (ψ s) * Z₀
  refine ⟨Z, ((contDiff_dysonSeriesLeft_infty hXt_smooth).comp_contDiffOn hψ).mul contDiffOn_const,
    ?_, fun s _ ↦ Submonoid.mul_mem _
      (dysonSeriesLeft_mem_orthogonalGroup hXt_smooth.continuous hXt_skew (ψ s)) hZ₀,
    fun s hs ↦ ?_⟩
  · dsimp only [Z, Γ]; rw [hψ0, TauCeti.dysonSeriesLeft_zero, one_mul]
  · have hψ_deriv : HasDerivAt ψ (deriv ψ s) s :=
      ((hψ.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hφ_deriv : HasDerivAt φ (deriv φ (ψ s)) (ψ s) :=
      ((hφ.differentiable (by simp)).differentiableAt (x := ψ s)).hasDerivAt
    have hcomp_ev : (φ ∘ ψ) =ᶠ[𝓝 s] id := Filter.eventually_of_mem (hI_open.mem_nhds hs) hφψ
    have hcomp_id : deriv φ (ψ s) * deriv ψ s = 1 := by
      have h := (hφ_deriv.comp s hψ_deriv).unique ((hasDerivAt_id s).congr_of_eventuallyEq hcomp_ev)
      simpa using h
    have hΓ_d := (TauCeti.hasDerivAt_dysonSeriesLeft hXt_smooth.continuous (ψ s)).scomp s hψ_deriv
    refine (hΓ_d.mul_const Z₀).congr_deriv ?_
    dsimp only [Z, Γ, Xt]
    rw [hφψ s hs, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_comm (deriv ψ s),
      hcomp_id, one_smul, mul_assoc]

/-- **Uniqueness for left-linear matrix ODEs on open preconnected intervals**: two solutions of
$Z'(s) = X(s) Z(s)$ on an open preconnected set $I \subseteq \mathbb{R}$ with continuous
coefficient matrix $X$ that agree at one point $s_0 \in I$ coincide everywhere on $I$. -/
theorem eqOn_of_hasDerivAt_matrix_mul_left {m : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {X Z₁ Z₂ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hX : ContinuousOn X I)
    (hZ₁ : ∀ s ∈ I, HasDerivAt Z₁ (X s * Z₁ s) s)
    (hZ₂ : ∀ s ∈ I, HasDerivAt Z₂ (X s * Z₂ s) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (heq₀ : Z₁ s₀ = Z₂ s₀) :
    EqOn Z₁ Z₂ I := by
  obtain ⟨φ, ψ, hφ, _, hφ0, _, hφ_mem, _, _, hφψ⟩ :=
    exists_contDiff_diffeo_open_interval hI_open ⟨⟨s₀, hs₀⟩, hI_conn⟩ hs₀
  let Xt : ℝ → Matrix (Fin m) (Fin m) ℝ := fun u ↦ deriv φ u • X (φ u)
  have hXt_cont : Continuous Xt :=
    (contDiff_infty_iff_deriv.mp hφ).2.continuous.smul (hX.comp_continuous hφ.continuous hφ_mem)
  have hcomp_ode : ∀ (Z : ℝ → Matrix (Fin m) (Fin m) ℝ),
      (∀ s ∈ I, HasDerivAt Z (X s * Z s) s) →
      ∀ u, HasDerivAt (Z ∘ φ) (Xt u * (Z ∘ φ) u) u := fun Z hZ u ↦ by
    have hφd : HasDerivAt φ (deriv φ u) u :=
      ((hφ.differentiable (by simp)).differentiableAt (x := u)).hasDerivAt
    refine ((hZ (φ u) (hφ_mem u)).scomp u hφd).congr_deriv ?_
    simp only [Xt, Function.comp_apply, smul_mul_assoc]
  intro s hs
  have h1 := TauCeti.eq_dysonSeriesLeft_mul hXt_cont (hcomp_ode Z₁ hZ₁) (ψ s)
  have h2 := TauCeti.eq_dysonSeriesLeft_mul hXt_cont (hcomp_ode Z₂ hZ₂) (ψ s)
  simp only [Function.comp_apply, hφψ s hs, hφ0] at h1 h2; rw [h1, h2, heq₀]

end OpenIntervalODE

/-! ### Section 2: Frame rows, curve regularity classes, and arc-length reparametrization -/

section FrameRowsAndCurves

/-- Row $i$ of a real $m \times m$ matrix $Z$, viewed as a vector in `EuclideanSpace ℝ (Fin m)`. -/
def frameRow {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 (Z i)

lemma frameRow_def {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    frameRow Z i = toLp 2 (Z i) := rfl

@[simp, grind =] lemma ofLp_frameRow {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    ofLp (frameRow Z i) = Z i := rfl

@[simp, grind =] lemma frameRow_apply {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (frameRow Z i).ofLp j = Z i j := rfl

private lemma inner_frameRow_eq_mul_transpose {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ⟪frameRow Z i, frameRow Z j⟫ = (Z * Zᵀ) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [ofLp_frameRow, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-- A real $m \times m$ matrix lies in $\mathrm{O}(m)$ if and only if its rows form an orthonormal
family in `EuclideanSpace ℝ (Fin m)`. -/
theorem mem_orthogonalGroup_iff_orthonormal_frameRow {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ} :
    Z ∈ Matrix.orthogonalGroup (Fin m) ℝ ↔ Orthonormal ℝ (frameRow Z) := by
  rw [Matrix.mem_orthogonalGroup_iff, orthonormal_iff_ite, ← Matrix.ext_iff]
  exact forall₂_congr fun i j ↦ by rw [inner_frameRow_eq_mul_transpose, Matrix.one_apply]

/-- Every row of an orthogonal matrix has unit Euclidean norm. -/
theorem norm_frameRow_eq_one {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i : Fin m) : ‖frameRow Z i‖ = 1 :=
  (mem_orthogonalGroup_iff_orthonormal_frameRow.mp hZ).1 i

/-- Inner product of two rows of an orthogonal matrix is the Kronecker delta. -/
theorem inner_frameRow_eq_ite {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i j : Fin m) :
    ⟪frameRow Z i, frameRow Z j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (mem_orthogonalGroup_iff_orthonormal_frameRow.mp hZ) i j

/-- Orthonormal expansion of any vector $v \in \mathbb{R}^m$ in the rows of an orthogonal matrix
$Z \in \mathrm{O}(m)$. -/
theorem eq_sum_inner_frameRow {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, ⟪frameRow Z i, v⟫ • frameRow Z i := by
  ext j
  have hZtZ := congrFun (congrFun (orth_transpose_mul hZ) j)
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ofLp_frameRow,
    PiLp.smul_apply, smul_eq_mul, frameRow_apply]
  calc v.ofLp j = ∑ k : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) j k * v.ofLp k := by
        simp [Matrix.one_apply]
    _ = ∑ k : Fin m, (Zᵀ * Z) j k * v.ofLp k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hZtZ k]
    _ = ∑ k : Fin m, (∑ i : Fin m, Z i j * Z i k) * v.ofLp k := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ i : Fin m, (∑ k : Fin m, v.ofLp k * Z i k) * Z i j := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_euclidean_iff_coord {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {s : ℝ} :
    HasDerivAt f v s ↔ ∀ j : Fin m, HasDerivAt (fun t ↦ (f t).ofLp j) (v.ofLp j) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun j ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j ∘L
      ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.toSpanSingleton ℝ (v.ofLp j) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- Differentiability of a row curve $s \mapsto \mathrm{frameRow}(Z(s), i)$ is equivalent to
entrywise differentiability of row $i$. -/
theorem hasDerivAt_frameRow_iff {m : ℕ} {Z : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {v : EuclideanSpace ℝ (Fin m)} {i : Fin m} {s : ℝ} :
    HasDerivAt (fun t ↦ frameRow (Z t) i) v s ↔
      ∀ j : Fin m, HasDerivAt (fun t ↦ Z t i j) (v.ofLp j) s :=
  hasDerivAt_euclidean_iff_coord

private lemma hasDerivAt_frameRow_of_matrix {m : ℕ} {Z : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {Z' : Matrix (Fin m) (Fin m) ℝ} {s : ℝ} (hZ : HasDerivAt Z Z' s) (i : Fin m) :
    HasDerivAt (fun t ↦ frameRow (Z t) i) (frameRow Z' i) s :=
  hasDerivAt_frameRow_iff.mpr fun j ↦ hasDerivAt_matrix_iff_entrywise.mp hZ i j

private lemma contDiffOn_matrix_iff_entrywise {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {I : Set ℝ} {k : WithTop ℕ∞} :
    ContDiffOn ℝ k A I ↔ ∀ i j, ContDiffOn ℝ k (fun t ↦ A t i j) I := by
  let entryCLM : Fin m → Fin n → (Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ) := fun i j ↦
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖
        simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j
  let ofCLM : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.mkContinuous
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      n fun f ↦ by
        have hsup : ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖f i j‖₊) ≤
            (n : NNReal) * ‖f‖₊ := Finset.sup_le fun i _ ↦
          (Finset.sum_le_sum fun j _ ↦
            (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)).trans (by simp)
        change ‖Matrix.of f‖ ≤ (n : ℝ) * ‖f‖
        rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup
  refine ⟨fun hA i j ↦ (entryCLM i j).contDiff.comp_contDiffOn hA, fun h ↦ ?_⟩
  exact ofCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ h i j)

private lemma contDiffOn_transpose_matrix {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {I : Set ℝ} {k : WithTop ℕ∞} (hA : ContDiffOn ℝ k A I) :
    ContDiffOn ℝ k (fun t ↦ (A t)ᵀ) I := by
  rw [contDiffOn_matrix_iff_entrywise] at hA ⊢; exact fun i j ↦ hA j i

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is *regular on $I$* if it is $C^\infty$ on $I$
and $\gamma'(s) \neq 0$ for all $s \in I$. -/
def IsRegularCurveOn {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, deriv γ s ≠ 0

lemma isRegularCurveOn_def {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) :
    IsRegularCurveOn γ I ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, deriv γ s ≠ 0 := Iff.rfl

@[simp, grind =] lemma isRegularCurveOn_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)} {I : Set ℝ} :
    IsRegularCurveOn γ I ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, deriv γ s ≠ 0 := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is *regular* on $\mathbb{R}$. -/
def IsRegularCurve {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop := IsRegularCurveOn γ univ

lemma isRegularCurve_def {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsRegularCurve γ ↔ IsRegularCurveOn γ univ := Iff.rfl

@[simp, grind =] lemma isRegularCurve_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsRegularCurve γ ↔ ContDiff ℝ ∞ γ ∧ ∀ s, deriv γ s ≠ 0 := by
  simp [isRegularCurve_def, contDiffOn_univ]

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is *unit-speed* on $I$. -/
def IsArcLengthCurveOn {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, ‖deriv γ s‖ = 1

lemma isArcLengthCurveOn_def {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) :
    IsArcLengthCurveOn γ I ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, ‖deriv γ s‖ = 1 := Iff.rfl

@[simp, grind =] lemma isArcLengthCurveOn_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {I : Set ℝ} : IsArcLengthCurveOn γ I ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, ‖deriv γ s‖ = 1 := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is *unit-speed* on $\mathbb{R}$. -/
def IsArcLengthCurve {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop := IsArcLengthCurveOn γ univ

lemma isArcLengthCurve_def {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsArcLengthCurve γ ↔ IsArcLengthCurveOn γ univ := Iff.rfl

@[simp, grind =] lemma isArcLengthCurve_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsArcLengthCurve γ ↔ ContDiff ℝ ∞ γ ∧ ∀ s, ‖deriv γ s‖ = 1 := by
  simp [isArcLengthCurve_def, contDiffOn_univ]

/-- Every unit-speed curve on $I$ is regular on $I$. -/
theorem IsArcLengthCurveOn.isRegularCurveOn {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)} {I : Set ℝ}
    (hγ : IsArcLengthCurveOn γ I) : IsRegularCurveOn γ I :=
  ⟨hγ.1, fun s hs h0 ↦ by have := hγ.2 s hs; simp [h0] at this⟩

/-- Along a unit-speed curve on $I$, the unit tangent coincides with $\gamma'(s)$. -/
theorem curveTangent_eq_deriv_of_isArcLengthCurveOn {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {I : Set ℝ} (hγ : IsArcLengthCurveOn γ I) {s : ℝ} (hs : s ∈ I) :
    curveTangent γ s = deriv γ s := by
  rw [curveTangent_def, hγ.2 s hs, inv_one, one_smul]

/-- Along a unit-speed curve on an open set $I$, $T'_\gamma(s) = \gamma''(s)$. -/
theorem deriv_curveTangent_eq_deriv_deriv_of_isArcLengthCurveOn {m : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} {I : Set ℝ} (hI_open : IsOpen I)
    (hγ : IsArcLengthCurveOn γ I) {s : ℝ} (hs : s ∈ I) :
    deriv (curveTangent γ) s = deriv (deriv γ) s := by
  have hev : curveTangent γ =ᶠ[𝓝 s] deriv γ :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs) fun _ hr ↦
      curveTangent_eq_deriv_of_isArcLengthCurveOn hγ hr
  exact hev.deriv_eq

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is *$2$-regular on $I$* if it is regular on $I$
and $T'_\gamma(s) \neq 0$ for all $s \in I$. -/
def IsTwoRegularCurveOn {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) : Prop :=
  IsRegularCurveOn γ I ∧ ∀ s ∈ I, deriv (curveTangent γ) s ≠ 0

lemma isTwoRegularCurveOn_def {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) :
    IsTwoRegularCurveOn γ I ↔ IsRegularCurveOn γ I ∧ ∀ s ∈ I, deriv (curveTangent γ) s ≠ 0 :=
  Iff.rfl

@[simp, grind =] lemma isTwoRegularCurveOn_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {I : Set ℝ} : IsTwoRegularCurveOn γ I ↔
      ContDiffOn ℝ ∞ γ I ∧ (∀ s ∈ I, deriv γ s ≠ 0) ∧ ∀ s ∈ I, deriv (curveTangent γ) s ≠ 0 := by
  rw [isTwoRegularCurveOn_def, isRegularCurveOn_iff, and_assoc]

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is *$2$-regular* on $\mathbb{R}$. -/
def IsTwoRegularCurve {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsTwoRegularCurveOn γ univ

lemma isTwoRegularCurve_def {m : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsTwoRegularCurve γ ↔ IsTwoRegularCurveOn γ univ := Iff.rfl

@[simp, grind =] lemma isTwoRegularCurve_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsTwoRegularCurve γ ↔
      ContDiff ℝ ∞ γ ∧ (∀ s, deriv γ s ≠ 0) ∧ ∀ s, deriv (curveTangent γ) s ≠ 0 := by
  simp [isTwoRegularCurve_def, contDiffOn_univ]

/-- On an open set $I$, a unit-speed curve is $2$-regular iff $\gamma''(s) \neq 0$ on $I$. -/
theorem isTwoRegularCurveOn_of_isArcLengthCurveOn_iff {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {I : Set ℝ} (hI_open : IsOpen I) (hγ : IsArcLengthCurveOn γ I) :
    IsTwoRegularCurveOn γ I ↔ ∀ s ∈ I, deriv (deriv γ) s ≠ 0 := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ⟨hγ.isRegularCurveOn, fun s hs ↦ ?_⟩⟩
  · rw [← deriv_curveTangent_eq_deriv_deriv_of_isArcLengthCurveOn hI_open hγ hs]; exact h.2 s hs
  · rw [deriv_curveTangent_eq_deriv_deriv_of_isArcLengthCurveOn hI_open hγ hs]; exact h s hs

/-- On an open set $I \subseteq \mathbb{R}$, a curve $\gamma : \mathbb{R} \to \mathbb{R}^m$ is
$2$-regular on $I$ if and only if it is $C^\infty$ on $I$ and $(\gamma'(s), \gamma''(s))$ is
linearly independent for every $s \in I$. -/
theorem isTwoRegularCurveOn_iff_linearIndependent {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {I : Set ℝ} (hI_open : IsOpen I) :
    IsTwoRegularCurveOn γ I ↔
      ContDiffOn ℝ ∞ γ I ∧ ∀ s ∈ I, LinearIndependent ℝ ![deriv γ s, deriv (deriv γ) s] := by
  constructor
  · rintro ⟨⟨hγ_smooth, hγ_reg⟩, hT'⟩
    refine ⟨hγ_smooth, fun s hs ↦ ?_⟩
    have hγ2 : ContDiffAt ℝ 2 γ s :=
      (hγ_smooth.contDiffAt (hI_open.mem_nhds hs)).of_le (by simp)
    have hacc_ne : curveNormalAccel γ s ≠ 0 := fun h0 ↦
      hT' s hs (by rw [deriv_curveTangent_eq_curveNormalAccel hγ2 (hγ_reg s hs), h0, smul_zero])
    rw [linearIndependent_fin2]
    refine ⟨fun h0 ↦ hacc_ne ?_, fun a ha ↦ hacc_ne ?_⟩
    · have h0' : deriv (deriv γ) s = 0 := h0; rw [curveNormalAccel_def, h0']; simp
    · have ha' : a • deriv (deriv γ) s = deriv γ s := ha
      have ha_ne : a ≠ 0 := fun h ↦ hγ_reg s hs (by simpa [h] using ha'.symm)
      have hdd : deriv (deriv γ) s = a⁻¹ • deriv γ s := by
        rw [← ha', smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      rw [curveNormalAccel_def, hdd, real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
      have hn : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr (hγ_reg s hs)
      rw [show (‖deriv γ s‖ ^ 2)⁻¹ * (a⁻¹ * ‖deriv γ s‖ ^ 2) = a⁻¹ by field_simp [hn], sub_self]
  · rintro ⟨hγ_smooth, hli⟩
    have hreg : ∀ s ∈ I, deriv γ s ≠ 0 := fun s hs h0 ↦ by
      have := (linearIndependent_fin2.mp (hli s hs)).2 0; simp [h0] at this
    refine ⟨⟨hγ_smooth, hreg⟩, fun s hs hT0 ↦ ?_⟩
    have hγ2 : ContDiffAt ℝ 2 γ s :=
      (hγ_smooth.contDiffAt (hI_open.mem_nhds hs)).of_le (by simp)
    rw [deriv_curveTangent_eq_curveNormalAccel hγ2 (hreg s hs), smul_eq_zero] at hT0
    have hacc0 : curveNormalAccel γ s = 0 :=
      hT0.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hreg s hs)))
    let c : ℝ := (‖deriv γ s‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) s, deriv γ s⟫
    have hdd : deriv (deriv γ) s = c • deriv γ s := by
      rw [curveNormalAccel_def, sub_eq_zero, smul_smul] at hacc0; exact hacc0
    have ⟨hdd_ne, hno⟩ := linearIndependent_fin2.mp (hli s hs)
    have hc_ne : c ≠ 0 := fun hc0 ↦
      hdd_ne (by change deriv (deriv γ) s = 0; rw [hdd, hc0, zero_smul])
    exact hno c⁻¹ (by
      change c⁻¹ • deriv (deriv γ) s = deriv γ s
      rw [hdd, smul_smul, inv_mul_cancel₀ hc_ne, one_smul])

private lemma contDiffOn_curveTangent {m : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin m)} {I : Set ℝ}
    (hI_open : IsOpen I) (hγ : IsRegularCurveOn γ I) :
    ContDiffOn ℝ ∞ (curveTangent γ) I := by
  have hd : ContDiffOn ℝ ∞ (deriv γ) I := hγ.1.deriv_of_isOpen hI_open (by simp)
  have hnorm : ContDiffOn ℝ ∞ (fun s ↦ ‖deriv γ s‖) I := fun s hs ↦ (hd s hs).norm ℝ (hγ.2 s hs)
  have h : ContDiffOn ℝ ∞ (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) I :=
    (hnorm.inv fun s hs ↦ norm_ne_zero_iff.mpr (hγ.2 s hs)).smul hd
  exact h.congr fun s _ ↦ curveTangent_def γ s

/-- **Smooth unit-speed reparametrization on open intervals**: every regular curve $\gamma$ on a
nonempty open connected interval $I \subseteq \mathbb{R}$ with basepoint $t_0 \in I$ admits a
smooth orientation-preserving arc-length reparametrization $\tau : J \to I$ (with inverse
$\sigma : I \to J$ satisfying $\sigma(t_0) = 0$) on an open connected interval $J \subseteq
\mathbb{R}$ such that $\gamma \circ \tau$ is unit-speed on $J$ and shares the unit tangent
$T_{\gamma \circ \tau}(s) = T_\gamma(\tau(s))$. -/
theorem exists_arcLength_reparam_on {m : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hγ : IsRegularCurveOn γ I) :
    ∃ (J : Set ℝ) (sFn τ : ℝ → ℝ),
      IsOpen J ∧ IsConnected J ∧ (0 : ℝ) ∈ J ∧
      ContDiffOn ℝ ∞ sFn I ∧ ContDiffOn ℝ ∞ τ J ∧
      sFn t₀ = 0 ∧ (∀ t ∈ I, sFn t ∈ J) ∧ (∀ s ∈ J, τ s ∈ I) ∧
      (∀ t ∈ I, τ (sFn t) = t) ∧ (∀ s ∈ J, sFn (τ s) = s) ∧
      (∀ t ∈ I, HasDerivAt sFn ‖deriv γ t‖ t) ∧
      (∀ s ∈ J, HasDerivAt τ ‖deriv γ (τ s)‖⁻¹ s) ∧
      IsArcLengthCurveOn (γ ∘ τ) J ∧
      ∀ s ∈ J, curveTangent (γ ∘ τ) s = curveTangent γ (τ s) := by
  obtain ⟨φ, ψ, hφ, hψ, _, hψ0, hφ_mem, hφ_pos, hψφ, hφψ⟩ :=
    exists_contDiff_diffeo_open_interval hI_open hI_conn ht₀
  have hspd_smooth : ContDiffOn ℝ ∞ (fun t ↦ ‖deriv γ t‖) I := fun t ht ↦
    ((hγ.1.deriv_of_isOpen hI_open (by simp)) t ht).norm ℝ (hγ.2 t ht)
  let f : ℝ → ℝ := fun u ↦ deriv φ u * ‖deriv γ (φ u)‖
  have hf_smooth : ContDiff ℝ ∞ f :=
    (contDiff_infty_iff_deriv.mp hφ).2.mul (hspd_smooth.comp_contDiff hφ hφ_mem)
  have hf_pos : ∀ u, 0 < f u := fun u ↦
    mul_pos (hφ_pos u) (norm_pos_iff.mpr (hγ.2 (φ u) (hφ_mem u)))
  let S : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, f r
  have hS_deriv : ∀ u, HasDerivAt S (f u) u := fun u ↦
    (hf_smooth.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hS_smooth : ContDiff ℝ ∞ S := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun u ↦ (hS_deriv u).differentiableAt, ?_⟩
    rw [show deriv S = f from funext fun u ↦ (hS_deriv u).deriv]; exact hf_smooth
  have hS_strictMono : StrictMono S := strictMono_of_hasDerivAt_pos hS_deriv hf_pos
  let J : Set ℝ := range S
  have hJ_conn : IsConnected J := by
    simpa only [J, image_univ] using isConnected_univ.image S hS_smooth.continuous.continuousOn
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, rfl⟩
    refine Filter.mem_of_superset
      (Ioo_mem_nhds (hS_strictMono (by linarith : u - 1 < u))
        (hS_strictMono (by linarith : u < u + 1))) fun y hy ↦ ?_
    obtain ⟨v, _, rfl⟩ := intermediate_value_Icc (by linarith : u - 1 ≤ u + 1)
      hS_smooth.continuous.continuousOn ⟨hy.1.le, hy.2.le⟩
    exact ⟨v, rfl⟩
  let Sinv : ℝ → ℝ := Function.invFun S
  have hSinv_left : ∀ u, Sinv (S u) = u := Function.leftInverse_invFun hS_strictMono.injective
  have hSinv_right : ∀ s ∈ J, S (Sinv s) = s := fun s ⟨u, hu⟩ ↦ by rw [← hu, hSinv_left]
  have hSinv_ds : ∀ s ∈ J, HasDerivAt Sinv (f (Sinv s))⁻¹ s ∧ ContDiffAt ℝ ∞ Sinv s :=
    fun s hs ↦ by
      let u := Sinv s
      have hSu : S u = s := hSinv_right s hs
      have hstrict : HasStrictDerivAt S (f u) u :=
        hS_smooth.contDiffAt.hasStrictDerivAt (hS_deriv u) (by simp)
      let ph := (hstrict.hasStrictFDerivAt_equiv (hf_pos u).ne').toOpenPartialHomeomorph S
      have hu_src : u ∈ ph.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
      have hs_tgt : s ∈ ph.target :=
        hSu ▸ HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target _
      have hsymm_s : ph.symm s = u := by
        have : ph u = s := hSu; rw [← this]; exact ph.left_inv hu_src
      have hsymm_eq : Sinv =ᶠ[𝓝 s] ph.symm := by
        filter_upwards [ph.open_target.mem_nhds hs_tgt] with y hy
        have h1 : S (ph.symm y) = y := ph.right_inv hy
        have h2 := hSinv_left (ph.symm y); rw [h1] at h2; exact h2
      exact ⟨((ph.hasStrictDerivAt_symm hs_tgt (hf_pos u).ne'
        (by rw [hsymm_s]; exact hstrict)).hasDerivAt).congr_of_eventuallyEq hsymm_eq,
        (ph.contDiffAt_symm_deriv (hf_pos u).ne' hs_tgt
          (by rw [hsymm_s]; exact hS_deriv u) hS_smooth.contDiffAt).congr_of_eventuallyEq hsymm_eq⟩
  let sFn : ℝ → ℝ := S ∘ ψ
  let τ : ℝ → ℝ := φ ∘ Sinv
  have hsFn_deriv : ∀ t ∈ I, HasDerivAt sFn ‖deriv γ t‖ t := fun t ht ↦ by
    have hψd : HasDerivAt ψ (deriv ψ t) t :=
      ((hψ.contDiffAt (hI_open.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hφd : HasDerivAt φ (deriv φ (ψ t)) (ψ t) :=
      ((hφ.differentiable (by simp)).differentiableAt (x := ψ t)).hasDerivAt
    have hcomp_ev : (φ ∘ ψ) =ᶠ[𝓝 t] id := Filter.eventually_of_mem (hI_open.mem_nhds ht) hφψ
    have hcomp : deriv φ (ψ t) * deriv ψ t = 1 := by
      simpa using (hφd.comp t hψd).unique ((hasDerivAt_id t).congr_of_eventuallyEq hcomp_ev)
    refine ((hS_deriv (ψ t)).comp t hψd).congr_deriv ?_
    dsimp only [f]; rw [hφψ t ht]
    calc deriv φ (ψ t) * ‖deriv γ t‖ * deriv ψ t
        = (deriv φ (ψ t) * deriv ψ t) * ‖deriv γ t‖ := by ring
      _ = ‖deriv γ t‖ := by rw [hcomp, one_mul]
  have hτ_deriv : ∀ s ∈ J, HasDerivAt τ ‖deriv γ (τ s)‖⁻¹ s := fun s hs ↦ by
    have hφd : HasDerivAt φ (deriv φ (Sinv s)) (Sinv s) :=
      ((hφ.differentiable (by simp)).differentiableAt (x := Sinv s)).hasDerivAt
    refine (hφd.comp s (hSinv_ds s hs).1).congr_deriv ?_
    dsimp only [f, τ, Function.comp_apply]; field_simp [(hφ_pos (Sinv s)).ne']
  have hcomp_deriv : ∀ s ∈ J, HasDerivAt (γ ∘ τ) (curveTangent γ (τ s)) s := fun s hs ↦ by
    have hγd : HasDerivAt γ (deriv γ (τ s)) (τ s) :=
      ((hγ.1.contDiffAt (hI_open.mem_nhds (hφ_mem (Sinv s)))).differentiableAt (by simp)).hasDerivAt
    refine (hγd.scomp s (hτ_deriv s hs)).congr_deriv ?_; rw [curveTangent_def]
  have harc : IsArcLengthCurveOn (γ ∘ τ) J := by
    refine ⟨hγ.1.comp (hφ.comp_contDiffOn fun s hs ↦ (hSinv_ds s hs).2.contDiffWithinAt)
      fun s _ ↦ hφ_mem (Sinv s), fun s hs ↦ ?_⟩
    rw [(hcomp_deriv s hs).deriv]; exact norm_curveTangent (hγ.2 (τ s) (hφ_mem (Sinv s)))
  refine ⟨J, sFn, τ, hJ_open, hJ_conn, ⟨0, by simp [S]⟩, hS_smooth.comp_contDiffOn hψ,
    hφ.comp_contDiffOn fun s hs ↦ (hSinv_ds s hs).2.contDiffWithinAt,
    by simp [sFn, hψ0, S], fun t _ ↦ ⟨ψ t, rfl⟩, fun s _ ↦ hφ_mem (Sinv s),
    fun t ht ↦ by simp [τ, sFn, hSinv_left, hφψ t ht],
    fun s hs ↦ by simp [sFn, τ, hψφ, hSinv_right s hs], hsFn_deriv, hτ_deriv, harc, fun s hs ↦ ?_⟩
  rw [curveTangent_eq_deriv_of_isArcLengthCurveOn harc hs, (hcomp_deriv s hs).deriv]

end FrameRowsAndCurves

/-! ### Section 3: Adapted orthonormal frames, lifted normal matrices, and gauge ODE -/

section AdaptedFramesAndGauge

/-- An *adapted orthonormal moving frame* along $\gamma : \mathbb{R} \to \mathbb{R}^m$ on $I$. -/
def IsCurveFrameOn {m : ℕ} [NeZero m] (γ : ℝ → EuclideanSpace ℝ (Fin m))
    (Z : ℝ → Matrix (Fin m) (Fin m) ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ Z I ∧ (∀ s ∈ I, Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
    ∀ s ∈ I, frameRow (Z s) 0 = curveTangent γ s

lemma isCurveFrameOn_def {m : ℕ} [NeZero m] (γ : ℝ → EuclideanSpace ℝ (Fin m))
    (Z : ℝ → Matrix (Fin m) (Fin m) ℝ) (I : Set ℝ) :
    IsCurveFrameOn γ Z I ↔ ContDiffOn ℝ ∞ Z I ∧
      (∀ s ∈ I, Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      ∀ s ∈ I, frameRow (Z s) 0 = curveTangent γ s := Iff.rfl

@[simp, grind =] lemma isCurveFrameOn_iff {m : ℕ} [NeZero m] {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {Z : ℝ → Matrix (Fin m) (Fin m) ℝ} {I : Set ℝ} :
    IsCurveFrameOn γ Z I ↔ ContDiffOn ℝ ∞ Z I ∧
      (∀ s ∈ I, Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      ∀ s ∈ I, frameRow (Z s) 0 = curveTangent γ s := Iff.rfl

/-- Global adapted orthonormal moving frame along $\gamma$ on $\mathbb{R}$. -/
def IsCurveFrame {m : ℕ} [NeZero m] (γ : ℝ → EuclideanSpace ℝ (Fin m))
    (Z : ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop := IsCurveFrameOn γ Z univ

lemma isCurveFrame_def {m : ℕ} [NeZero m] (γ : ℝ → EuclideanSpace ℝ (Fin m))
    (Z : ℝ → Matrix (Fin m) (Fin m) ℝ) : IsCurveFrame γ Z ↔ IsCurveFrameOn γ Z univ := Iff.rfl

@[simp, grind =] lemma isCurveFrame_iff {m : ℕ} [NeZero m] {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {Z : ℝ → Matrix (Fin m) (Fin m) ℝ} :
    IsCurveFrame γ Z ↔ ContDiff ℝ ∞ Z ∧ (∀ s, Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      ∀ s, frameRow (Z s) 0 = curveTangent γ s := by simp [isCurveFrame_def, contDiffOn_univ]

/-- Predicate asserting that $X : \mathbb{R} \to M_m(\mathbb{R})$ is a $C^\infty$ frame coefficient
matrix of $Z$ on $I$, meaning $Z'(s) = X(s) Z(s)$ for all $s \in I$. -/
def HasFrameCoeffMatrixOn {m : ℕ} (Z X : ℝ → Matrix (Fin m) (Fin m) ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ X I ∧ ∀ s ∈ I, HasDerivAt Z (X s * Z s) s

lemma hasFrameCoeffMatrixOn_def {m : ℕ} (Z X : ℝ → Matrix (Fin m) (Fin m) ℝ) (I : Set ℝ) :
    HasFrameCoeffMatrixOn Z X I ↔
      ContDiffOn ℝ ∞ X I ∧ ∀ s ∈ I, HasDerivAt Z (X s * Z s) s := Iff.rfl

@[simp, grind =] lemma hasFrameCoeffMatrixOn_iff {m : ℕ} {Z X : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {I : Set ℝ} : HasFrameCoeffMatrixOn Z X I ↔
      ContDiffOn ℝ ∞ X I ∧ ∀ s ∈ I, HasDerivAt Z (X s * Z s) s := Iff.rfl

/-- Global frame coefficient matrix predicate on $\mathbb{R}$. -/
def HasFrameCoeffMatrix {m : ℕ} (Z X : ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  HasFrameCoeffMatrixOn Z X univ

lemma hasFrameCoeffMatrix_def {m : ℕ} (Z X : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    HasFrameCoeffMatrix Z X ↔ HasFrameCoeffMatrixOn Z X univ := Iff.rfl

@[simp, grind =] lemma hasFrameCoeffMatrix_iff {m : ℕ} {Z X : ℝ → Matrix (Fin m) (Fin m) ℝ} :
    HasFrameCoeffMatrix Z X ↔ ContDiff ℝ ∞ X ∧ ∀ s, HasDerivAt Z (X s * Z s) s := by
  simp [hasFrameCoeffMatrix_def, contDiffOn_univ]

/-- Canonical frame coefficient matrix $X_Z(s) = Z'(s) Z(s)^\top$. -/
noncomputable def frameCoeffMatrix {m : ℕ} (Z : ℝ → Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  deriv Z s * (Z s)ᵀ

lemma frameCoeffMatrix_def {m : ℕ} (Z : ℝ → Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    frameCoeffMatrix Z s = deriv Z s * (Z s)ᵀ := rfl

/-- Uniqueness of the frame coefficient matrix at any orthogonal point: if $Z(s) \in \mathrm{O}(m)$
and $Z'(s) = X(s) Z(s)$, then $X(s) = Z'(s) Z(s)^\top$. -/
theorem frameCoeffMatrix_unique {m : ℕ} {Z X : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : ℝ}
    (hZ_orth : Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_deriv : HasDerivAt Z (X s * Z s) s) :
    X s = frameCoeffMatrix Z s := by
  have hd : deriv Z s = X s * Z s := hZ_deriv.deriv
  rw [frameCoeffMatrix_def, hd, Matrix.mul_assoc, orth_mul_transpose hZ_orth, Matrix.mul_one]

/-- Every adapted orthonormal moving frame $Z$ on an open set $I$ admits its canonical matrix
`frameCoeffMatrix Z` as a smooth frame coefficient matrix on $I$. -/
theorem hasFrameCoeffMatrixOn_frameCoeffMatrix {m : ℕ} [NeZero m]
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} {Z : ℝ → Matrix (Fin m) (Fin m) ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hZ : IsCurveFrameOn γ Z I) :
    HasFrameCoeffMatrixOn Z (frameCoeffMatrix Z) I := by
  refine ⟨(hZ.1.deriv_of_isOpen hI_open (by simp)).mul (contDiffOn_transpose_matrix hZ.1),
    fun s hs ↦ ?_⟩
  have hZd : HasDerivAt Z (deriv Z s) s :=
    ((hZ.1.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  refine hZd.congr_deriv ?_
  rw [frameCoeffMatrix_def, Matrix.mul_assoc, orth_transpose_mul (hZ.2.1 s hs), Matrix.mul_one]

/-- **Skew-symmetry of orthogonal frame coefficient matrices**: if $Z(s) \in \mathrm{O}(m)$ and
$Z'(s) = X(s) Z(s)$ on an open set $I$, then $X(s)^\top = -X(s)$ for all $s \in I$. -/
theorem transpose_eq_neg_of_hasDerivAt_orthogonal {m : ℕ} {Z X : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {I : Set ℝ} (hI_open : IsOpen I)
    (hZ_orth : ∀ s ∈ I, Z s ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_deriv : ∀ s ∈ I, HasDerivAt Z (X s * Z s) s) :
    ∀ s ∈ I, (X s)ᵀ = -X s := fun s hs ↦ by
  have hZd := hZ_deriv s hs
  have hZt : HasDerivAt (fun r ↦ (Z r)ᵀ) ((X s * Z s)ᵀ) s :=
    hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ hasDerivAt_matrix_iff_entrywise.mp hZd j i
  have hev : (fun r ↦ Z r * (Z r)ᵀ) =ᶠ[𝓝 s] fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ orth_mul_transpose (hZ_orth r hr)
  have hzero := (hZd.mul hZt).unique
    ((hasDerivAt_const s (1 : Matrix (Fin m) (Fin m) ℝ)).congr_of_eventuallyEq hev)
  have hZZt : Z s * (Z s)ᵀ = 1 := orth_mul_transpose (hZ_orth s hs)
  rw [Matrix.transpose_mul, Matrix.mul_assoc (X s), hZZt, Matrix.mul_one,
    ← Matrix.mul_assoc (Z s), hZZt, Matrix.one_mul] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- Block-diagonal lifted normal transformation $\mathrm{diag}(1, Q) \in M_{n+1}(\mathbb{R})$
for $Q \in M_n(\mathbb{R})$. -/
def liftNormalMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ Q i' j') j) i

lemma liftNormalMatrix_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    liftNormalMatrix Q = Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ Q i' j') j) i := rfl

@[simp, grind =] lemma liftNormalMatrix_zero_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    liftNormalMatrix Q 0 0 = 1 := rfl

@[simp, grind =] lemma liftNormalMatrix_zero_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : liftNormalMatrix Q 0 j.succ = 0 := rfl

@[simp, grind =] lemma liftNormalMatrix_succ_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : liftNormalMatrix Q i.succ 0 = 0 := rfl

@[simp, grind =] lemma liftNormalMatrix_succ_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : liftNormalMatrix Q i.succ j.succ = Q i j := rfl

@[simp] lemma liftNormalMatrix_one {n : ℕ} :
    liftNormalMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero j').symm]
  · simp
  · simp [Matrix.one_apply]

/-- Multiplicativity of `InnerProductGeometry.liftNormalMatrix`. -/
theorem liftNormalMatrix_mul {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) :
    liftNormalMatrix (Q₁ * Q₂) = liftNormalMatrix Q₁ * liftNormalMatrix Q₂ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] lemma liftNormalMatrix_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (liftNormalMatrix Q)ᵀ = liftNormalMatrix Qᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Nonsingular inverse compatibility of `InnerProductGeometry.liftNormalMatrix`. -/
theorem liftNormalMatrix_inv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q.det) :
    (liftNormalMatrix Q)⁻¹ = liftNormalMatrix Q⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [← liftNormalMatrix_mul, Matrix.mul_nonsing_inv Q hQ, liftNormalMatrix_one]

/-- A lifted normal matrix $\mathrm{diag}(1, Q)$ is orthogonal iff $Q \in \mathrm{O}(n)$. -/
@[simp] theorem liftNormalMatrix_mem_orthogonalGroup_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    liftNormalMatrix Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↔
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff, liftNormalMatrix_transpose,
    ← liftNormalMatrix_mul, ← liftNormalMatrix_one]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg liftNormalMatrix h⟩
  ext i j; simpa using congrFun (congrFun h i.succ) j.succ

/-- An orthogonal matrix $G \in \mathrm{O}(n + 1)$ fixes the $0$-th standard basis vector as row
$0$ if and only if $G = \mathrm{diag}(1, Q)$ for some $Q \in \mathrm{O}(n)$. -/
theorem orthogonal_row_zero_eq_single_iff_exists_liftNormalMatrix {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    G 0 = Pi.single 0 1 ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, G = liftNormalMatrix Q := by
  constructor
  · intro hrow0
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ G i.succ j.succ
    have hcol0 : ∀ i : Fin n, G i.succ 0 = 0 := fun i ↦ by
      have hmul := congrFun (congrFun (orth_mul_transpose hG) i.succ) 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero i)] at hmul
      have h00 : G 0 0 = 1 := by simpa using congrFun hrow0 0
      have h0s : ∀ k : Fin n, G 0 k.succ = 0 := fun k ↦ by
        simpa [Fin.succ_ne_zero] using congrFun hrow0 k.succ
      simpa [Matrix.transpose_apply, h00, h0s] using hmul
    have hGeq : G = liftNormalMatrix Q := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa using congrFun hrow0 0
      · simpa [Fin.succ_ne_zero] using congrFun hrow0 j'.succ
      · exact hcol0 i'
      · rfl
    exact ⟨Q, liftNormalMatrix_mem_orthogonalGroup_iff.mp (hGeq ▸ hG), hGeq⟩
  · rintro ⟨Q, _, rfl⟩
    ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [Fin.succ_ne_zero]

private lemma inv_eq_transpose_of_orthogonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) : A⁻¹ = Aᵀ :=
  Matrix.inv_eq_right_inv (orth_mul_transpose hA)

private lemma isUnit_det_of_orthogonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) : IsUnit A.det :=
  Matrix.UnitaryGroup.det_isUnit ⟨A, hA⟩

/-- **Forward orthogonal gauge transformation ODE**: if $Z_0, Z_1$ are $\mathrm{O}(m)$-valued paths
solving $Z'_k = X_k Z_k$ on $I$, then $G(s) = Z_1(s) Z_0(s)^{-1}$ lies in $\mathrm{O}(m)$ and
satisfies $G'(s) = X_1(s) G(s) - G(s) X_0(s)$ on $I$. -/
theorem hasDerivAt_frameTransform {m : ℕ} {I : Set ℝ}
    {Z₀ Z₁ X₀ X₁ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hZ₀_orth : ∀ s ∈ I, Z₀ s ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ₀_deriv : ∀ s ∈ I, HasDerivAt Z₀ (X₀ s * Z₀ s) s)
    (hZ₁_orth : ∀ s ∈ I, Z₁ s ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ₁_deriv : ∀ s ∈ I, HasDerivAt Z₁ (X₁ s * Z₁ s) s) :
    (∀ s ∈ I, Z₁ s * (Z₀ s)⁻¹ ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      ∀ s ∈ I, HasDerivAt (fun r ↦ Z₁ r * (Z₀ r)⁻¹)
        (X₁ s * (Z₁ s * (Z₀ s)⁻¹) - (Z₁ s * (Z₀ s)⁻¹) * X₀ s) s := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [inv_eq_transpose_of_orthogonal (hZ₀_orth s hs)]
    exact Submonoid.mul_mem _ (hZ₁_orth s hs)
      (Matrix.transpose_mem_unitaryGroup_iff.mpr (hZ₀_orth s hs))
  · have hdet := isUnit_det_of_orthogonal (hZ₀_orth s hs)
    refine ((hZ₁_deriv s hs).mul (hasDerivAt_matrix_inv (hZ₀_deriv s hs) hdet)).congr_deriv ?_
    have hcancel : Z₀ s * (Z₀ s)⁻¹ = 1 := Matrix.mul_nonsing_inv (Z₀ s) hdet
    calc X₁ s * Z₁ s * (Z₀ s)⁻¹ + Z₁ s * (-(Z₀ s)⁻¹ * (X₀ s * Z₀ s) * (Z₀ s)⁻¹)
        = X₁ s * (Z₁ s * (Z₀ s)⁻¹) + -(Z₁ s * (Z₀ s)⁻¹ * X₀ s * (Z₀ s * (Z₀ s)⁻¹)) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = X₁ s * (Z₁ s * (Z₀ s)⁻¹) - (Z₁ s * (Z₀ s)⁻¹) * X₀ s := by
          rw [hcancel, Matrix.mul_one, sub_eq_add_neg]

/-- When two adapted curve frames $Z_0, Z_1$ along $\gamma$ in $\mathbb{R}^{n+1}$ are related by
$G(s) = Z_1(s) Z_0(s)^{-1}$, $G(s)$ is a lifted normal orthogonal transformation
$\mathrm{diag}(1, Q)$ for every $s \in I$. -/
theorem exists_liftNormalMatrix_frameTransform {n : ℕ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {Z₀ Z₁ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hZ₀ : IsCurveFrameOn γ Z₀ I) (hZ₁ : IsCurveFrameOn γ Z₁ I) :
    ∀ s ∈ I, ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      Z₁ s * (Z₀ s)⁻¹ = liftNormalMatrix Q := fun s hs ↦ by
  have hG_orth : Z₁ s * (Z₀ s)⁻¹ ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
    rw [inv_eq_transpose_of_orthogonal (hZ₀.2.1 s hs)]
    exact Submonoid.mul_mem _ (hZ₁.2.1 s hs)
      (Matrix.transpose_mem_unitaryGroup_iff.mpr (hZ₀.2.1 s hs))
  refine (orthogonal_row_zero_eq_single_iff_exists_liftNormalMatrix hG_orth).mp ?_
  rw [inv_eq_transpose_of_orthogonal (hZ₀.2.1 s hs)]
  ext j
  have hrow0 : Z₁ s 0 = Z₀ s 0 := congrArg ofLp ((hZ₁.2.2 s hs).trans (hZ₀.2.2 s hs).symm)
  have hmul : (Z₁ s * (Z₀ s)ᵀ) 0 j = (Z₀ s * (Z₀ s)ᵀ) 0 j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow0]
  rw [hmul, orth_mul_transpose (hZ₀.2.1 s hs), Matrix.one_apply, Pi.single_apply]
  by_cases hj : j = 0 <;> simp [hj, eq_comm]

/-- **Converse orthogonal gauge transformation ODE**: if $Z_0$ is $\mathrm{O}(m)$-valued solving
$Z'_0 = X_0 Z_0$ on $I$ and $G$ is $\mathrm{O}(m)$-valued solving $G' = X_1 G - G X_0$ on $I$,
then $Z_1(s) = G(s) Z_0(s)$ lies in $\mathrm{O}(m)$ and solves $Z'_1 = X_1 Z_1$ on $I$. -/
theorem hasDerivAt_mul_of_frameTransform {m : ℕ} {I : Set ℝ}
    {Z₀ G X₀ X₁ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hZ₀_orth : ∀ s ∈ I, Z₀ s ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ₀_deriv : ∀ s ∈ I, HasDerivAt Z₀ (X₀ s * Z₀ s) s)
    (hG_orth : ∀ s ∈ I, G s ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hG_deriv : ∀ s ∈ I, HasDerivAt G (X₁ s * G s - G s * X₀ s) s) :
    (∀ s ∈ I, G s * Z₀ s ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      ∀ s ∈ I, HasDerivAt (fun r ↦ G r * Z₀ r) (X₁ s * (G s * Z₀ s)) s := by
  refine ⟨fun s hs ↦ Submonoid.mul_mem _ (hG_orth s hs) (hZ₀_orth s hs), fun s hs ↦ ?_⟩
  refine ((hG_deriv s hs).mul (hZ₀_deriv s hs)).congr_deriv ?_
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, sub_add_cancel]

/-- Multiplying an adapted curve frame $Z_0$ on the left by a smooth lifted normal orthogonal map
$s \mapsto \mathrm{diag}(1, \overline{G}(s))$ produces an adapted curve frame along $\gamma$. -/
theorem isCurveFrameOn_liftNormalMatrix_mul {n : ℕ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {Z₀ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Gbar : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hZ₀ : IsCurveFrameOn γ Z₀ I) (hGbar_smooth : ContDiffOn ℝ ∞ Gbar I)
    (hGbar_orth : ∀ s ∈ I, Gbar s ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsCurveFrameOn γ (fun s ↦ liftNormalMatrix (Gbar s) * Z₀ s) I := by
  have hlift_smooth : ContDiffOn ℝ ∞ (fun s ↦ liftNormalMatrix (Gbar s)) I := by
    rw [contDiffOn_matrix_iff_entrywise] at hGbar_smooth ⊢
    intro i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa using contDiffOn_const
    · simpa using contDiffOn_const
    · simpa using contDiffOn_const
    · simpa using hGbar_smooth i' j'
  refine ⟨hlift_smooth.mul hZ₀.1, fun s hs ↦
    Submonoid.mul_mem _ (liftNormalMatrix_mem_orthogonalGroup_iff.mpr (hGbar_orth s hs))
      (hZ₀.2.1 s hs), fun s hs ↦ ?_⟩
  rw [← hZ₀.2.2 s hs]; ext j; simp [frameRow_apply, Matrix.mul_apply, Fin.sum_univ_succ]

end AdaptedFramesAndGauge

/-! ### Section 4: Bishop matrices, Bishop's Theorem, and $\mathrm{O}(n)$ classification -/

section BishopTheorem

/-- The $(n + 1) \times (n + 1)$ skew-symmetric Bishop coefficient matrix associated to
$b \in \mathbb{R}^n$. -/
def bishopMatrix {n : ℕ} (b : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (0 : ℝ) (fun j' ↦ b j') j)
      (fun i' ↦ Fin.cases (-b i') (fun _ ↦ 0) j) i

lemma bishopMatrix_def {n : ℕ} (b : Fin n → ℝ) :
    bishopMatrix b = Matrix.of fun i j ↦
      Fin.cases (Fin.cases (0 : ℝ) (fun j' ↦ b j') j)
        (fun i' ↦ Fin.cases (-b i') (fun _ ↦ 0) j) i := rfl

@[simp, grind =] lemma bishopMatrix_zero_zero {n : ℕ} (b : Fin n → ℝ) :
    bishopMatrix b 0 0 = 0 := rfl

@[simp, grind =] lemma bishopMatrix_zero_succ {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    bishopMatrix b 0 j.succ = b j := rfl

@[simp, grind =] lemma bishopMatrix_succ_zero {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    bishopMatrix b i.succ 0 = -b i := rfl

@[simp, grind =] lemma bishopMatrix_succ_succ {n : ℕ} (b : Fin n → ℝ) (i j : Fin n) :
    bishopMatrix b i.succ j.succ = 0 := rfl

/-- Every Bishop matrix is skew-symmetric: $M_{\mathrm{B}}(b)^\top = -M_{\mathrm{B}}(b)$. -/
@[simp] theorem transpose_bishopMatrix {n : ℕ} (b : Fin n → ℝ) :
    (bishopMatrix b)ᵀ = -bishopMatrix b := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Conjugation of a Bishop matrix by $\mathrm{diag}(1, Q)$ ($Q \in \mathrm{O}(n)$) acts on the
curvature vector by left multiplication $b \mapsto Q b$. -/
theorem liftNormalMatrix_mul_bishopMatrix_mul_inv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Fin n → ℝ) :
    liftNormalMatrix Q * bishopMatrix b * (liftNormalMatrix Q)⁻¹ = bishopMatrix (Q *ᵥ b) := by
  rw [inv_eq_transpose_of_orthogonal (liftNormalMatrix_mem_orthogonalGroup_iff.mpr hQ),
    liftNormalMatrix_transpose]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- A pair $(B, b)$ is a *Bishop frame* along $\gamma : \mathbb{R} \to \mathbb{R}^{n+1}$ on $I$. -/
def IsBishopFrameOn {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)))
    (B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  IsCurveFrameOn γ B I ∧ ContDiffOn ℝ ∞ b I ∧ HasFrameCoeffMatrixOn B (fun s ↦ bishopMatrix (b s)) I

lemma isBishopFrameOn_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)))
    (B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : ℝ → Fin n → ℝ) (I : Set ℝ) :
    IsBishopFrameOn γ B b I ↔ IsCurveFrameOn γ B I ∧ ContDiffOn ℝ ∞ b I ∧
      HasFrameCoeffMatrixOn B (fun s ↦ bishopMatrix (b s)) I := Iff.rfl

@[simp, grind =] lemma isBishopFrameOn_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : ℝ → Fin n → ℝ} {I : Set ℝ} :
    IsBishopFrameOn γ B b I ↔ IsCurveFrameOn γ B I ∧ ContDiffOn ℝ ∞ b I ∧
      HasFrameCoeffMatrixOn B (fun s ↦ bishopMatrix (b s)) I := Iff.rfl

/-- Global Bishop frame predicate on $\mathbb{R}$. -/
def IsBishopFrame {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)))
    (B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : ℝ → Fin n → ℝ) : Prop :=
  IsBishopFrameOn γ B b univ

lemma isBishopFrame_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)))
    (B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : ℝ → Fin n → ℝ) :
    IsBishopFrame γ B b ↔ IsBishopFrameOn γ B b univ := Iff.rfl

@[simp, grind =] lemma isBishopFrame_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : ℝ → Fin n → ℝ} :
    IsBishopFrame γ B b ↔ IsCurveFrame γ B ∧ ContDiff ℝ ∞ b ∧
      HasFrameCoeffMatrix B (fun s ↦ bishopMatrix (b s)) := by
  simp [isBishopFrame_def, contDiffOn_univ]

/-- Predicate asserting that $\gamma$ admits a Bishop frame on $I$. -/
def AdmitsBishopFrameOn {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) (I : Set ℝ) : Prop :=
  ∃ B b, IsBishopFrameOn γ B b I

lemma admitsBishopFrameOn_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) (I : Set ℝ) :
    AdmitsBishopFrameOn γ I ↔ ∃ B b, IsBishopFrameOn γ B b I := Iff.rfl

@[simp, grind =] lemma admitsBishopFrameOn_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {I : Set ℝ} : AdmitsBishopFrameOn γ I ↔ ∃ B b, IsBishopFrameOn γ B b I := Iff.rfl

/-- Predicate asserting that $\gamma$ admits a global Bishop frame on $\mathbb{R}$. -/
def AdmitsBishopFrame {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  AdmitsBishopFrameOn γ univ

lemma admitsBishopFrame_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    AdmitsBishopFrame γ ↔ AdmitsBishopFrameOn γ univ := Iff.rfl

@[simp, grind =] lemma admitsBishopFrame_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))} :
    AdmitsBishopFrame γ ↔ ∃ B b, IsBishopFrame γ B b := Iff.rfl

/-- Every unit vector $v \in \mathbb{R}^{n+1}$ is row $0$ of some $B_0 \in \mathrm{O}(n + 1)$. -/
theorem exists_orthogonal_with_row_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) :
    ∃ B₀ ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ, frameRow B₀ 0 = v := by
  have hf_orth : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict fun _ ↦ v) := by
    refine ⟨fun ⟨_, _⟩ ↦ hv, fun ⟨_, hi⟩ ⟨_, hj⟩ hij ↦ ?_⟩
    exact (hij (Subtype.ext ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm))).elim
  obtain ⟨e, he⟩ := hf_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let B₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ (e i).ofLp j
  have hrow : ∀ i, frameRow B₀ i = e i := fun i ↦ by ext j; rfl
  refine ⟨B₀, mem_orthogonalGroup_iff_orthonormal_frameRow.mpr ?_, ?_⟩
  · simpa only [show frameRow B₀ = e from funext hrow] using e.orthonormal
  · rw [hrow 0, he 0 (mem_singleton 0)]

private lemma contDiffOn_bishopMatrix {n : ℕ} {b : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hb : ContDiffOn ℝ ∞ b I) : ContDiffOn ℝ ∞ (fun s ↦ bishopMatrix (b s)) I := by
  rw [contDiffOn_matrix_iff_entrywise]; intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simpa using contDiffOn_const
  · simpa using contDiffOn_pi.mp hb j'
  · simpa using (contDiffOn_pi.mp hb i').neg
  · simpa using contDiffOn_const

/-- **Bishop's Theorem (initial-value form)**: for any regular curve
$\gamma : \mathbb{R} \to \mathbb{R}^{n+1}$ on a nonempty open connected interval
$I \subseteq \mathbb{R}$, any $s_0 \in I$, and any initial adapted orthogonal frame
$B_0 \in \mathrm{O}(n + 1)$ with row $0$ equal to $T_\gamma(s_0)$, there exist $B$ and $b$
forming a Bishop frame $(B, b)$ along $\gamma$ on $I$ with $B(s_0) = B_0$. -/
theorem exists_isBishopFrameOn_with_init {n : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hγ : IsRegularCurveOn γ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    {B₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB₀ : B₀ ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hB₀_row0 : frameRow B₀ 0 = curveTangent γ s₀) :
    ∃ B b, IsBishopFrameOn γ B b I ∧ B s₀ = B₀ := by
  let T : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := curveTangent γ
  have hT_smooth : ContDiffOn ℝ ∞ T I := contDiffOn_curveTangent hI_open hγ
  have hT'_smooth : ContDiffOn ℝ ∞ (deriv T) I := hT_smooth.deriv_of_isOpen hI_open (by simp)
  have hT_unit : ∀ s ∈ I, ‖T s‖ = 1 := fun s hs ↦ norm_curveTangent (hγ.2 s hs)
  have hT_orth : ∀ s ∈ I, ⟪T s, deriv T s⟫ = 0 := fun s hs ↦ by
    have hTd : HasDerivAt T (deriv T s) s :=
      ((hT_smooth.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hev : (fun r ↦ ‖T r‖ ^ 2) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ by
        dsimp only; rw [hT_unit r hr, one_pow]
    have h0 := hTd.norm_sq.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
    linarith
  let W : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun s ↦
    Matrix.of fun p q ↦ (deriv T s).ofLp p * (T s).ofLp q - (T s).ofLp p * (deriv T s).ofLp q
  have hW_smooth : ContDiffOn ℝ ∞ W I := contDiffOn_matrix_iff_entrywise.mpr fun p q ↦
    ((contDiffOn_euclidean.mp hT'_smooth p).mul (contDiffOn_euclidean.mp hT_smooth q)).sub
      ((contDiffOn_euclidean.mp hT_smooth p).mul (contDiffOn_euclidean.mp hT'_smooth q))
  have hW_skew : ∀ s ∈ I, (W s)ᵀ = -W s := fun s _ ↦ by
    ext p q; simp only [W, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]; ring
  obtain ⟨M, hM_smooth, hM0, hM_orth, hM_deriv⟩ := exists_orthogonal_matrix_ode_on hI_open hI_conn
    hs₀ hW_smooth hW_skew (Matrix.transpose_mem_unitaryGroup_iff.mpr hB₀)
  let B : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun s ↦ (M s)ᵀ
  have hB_smooth : ContDiffOn ℝ ∞ B I := contDiffOn_transpose_matrix hM_smooth
  have hB0 : B s₀ = B₀ := by simp [B, hM0]
  have hB_orth : ∀ s ∈ I, B s ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := fun s hs ↦
    Matrix.transpose_mem_unitaryGroup_iff.mpr (hM_orth s hs)
  have hB_deriv : ∀ s ∈ I, HasDerivAt B (-B s * W s) s := fun s hs ↦ by
    have h1 : HasDerivAt B ((W s * M s)ᵀ) s :=
      hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦
        hasDerivAt_matrix_iff_entrywise.mp (hM_deriv s hs) j i
    refine h1.congr_deriv ?_
    rw [Matrix.transpose_mul, hW_skew s hs, Matrix.mul_neg, Matrix.neg_mul]
  have hrow_deriv : ∀ s ∈ I, ∀ i : Fin (n + 1),
      HasDerivAt (fun r ↦ frameRow (B r) i)
        (⟪frameRow (B s) i, T s⟫ • deriv T s - ⟪frameRow (B s) i, deriv T s⟫ • T s) s :=
    fun s hs i ↦ by
      refine (hasDerivAt_frameRow_of_matrix (hB_deriv s hs) i).congr_deriv ?_
      ext q
      simp only [frameRow_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, W, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ofLp_frameRow,
        Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hrow0_eq : ∀ s ∈ I, frameRow (B s) 0 = T s := by
    let g : ℝ → ℝ := fun r ↦ ⟪frameRow (B r) 0, T r⟫
    have hg_deriv : ∀ s ∈ I, HasDerivAt g 0 s := fun s hs ↦ by
      have hTd : HasDerivAt T (deriv T s) s :=
        ((hT_smooth.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      refine ((hrow_deriv s hs 0).inner ℝ hTd).congr_deriv ?_
      have h1 : ⟪deriv T s, T s⟫ = 0 := by rw [real_inner_comm]; exact hT_orth s hs
      have h2 : ⟪T s, T s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT_unit s hs, one_pow]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; ring
    have hg_const : ∀ s ∈ I, ⟪frameRow (B s) 0, T s⟫ = 1 := fun s hs ↦ by
      have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn.isPreconnected
        (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hg_deriv r hr).deriv) hs hs₀
      change g s = 1; rw [hconst]; dsimp only [g]
      rw [hB0, hB₀_row0, real_inner_self_eq_norm_sq, hT_unit s₀ hs₀, one_pow]
    intro s hs
    have hsq : ‖frameRow (B s) 0 - T s‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_frameRow_eq_one (hB_orth s hs) 0, hT_unit s hs, hg_const s hs]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let b : ℝ → Fin n → ℝ := fun s j ↦ ⟪deriv T s, frameRow (B s) j.succ⟫
  have hb_smooth : ContDiffOn ℝ ∞ b I := contDiffOn_pi.mpr fun j ↦
    hT'_smooth.inner ℝ
      (contDiffOn_euclidean.mpr fun q ↦ (contDiffOn_matrix_iff_entrywise.mp hB_smooth) j.succ q)
  have hB_ode : ∀ s ∈ I, HasDerivAt B (bishopMatrix (b s) * B s) s := fun s hs ↦ by
    refine (hB_deriv s hs).congr_deriv ?_
    have hT'_exp : deriv T s = ∑ j : Fin n, b s j • frameRow (B s) j.succ := by
      have hexp := eq_sum_inner_frameRow (hB_orth s hs) (deriv T s)
      rw [Fin.sum_univ_succ, hrow0_eq s hs, hT_orth s hs, zero_smul, zero_add] at hexp
      simpa only [b, real_inner_comm (deriv T s)] using hexp
    ext i q
    have hLHS : (-B s * W s) i q =
        (⟪frameRow (B s) i, T s⟫ • deriv T s - ⟪frameRow (B s) i, deriv T s⟫ • T s).ofLp q :=
      congrFun (congrArg ofLp
        ((hasDerivAt_frameRow_of_matrix (hB_deriv s hs) i).unique (hrow_deriv s hs i))) q
    rw [hLHS]; refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [hrow0_eq s hs, real_inner_self_eq_norm_sq, hT_unit s hs, one_pow, one_smul,
        hT_orth s hs, zero_smul, sub_zero, hT'_exp]
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · have horth_i : ⟪frameRow (B s) i'.succ, T s⟫ = 0 := by
        rw [← hrow0_eq s hs, inner_frameRow_eq_ite (hB_orth s hs) i'.succ 0]
        simp [Fin.succ_ne_zero]
      rw [horth_i, zero_smul, zero_sub, ← hrow0_eq s hs]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, b, real_inner_comm]
  exact ⟨B, b, ⟨⟨hB_smooth, hB_orth, hrow0_eq⟩, hb_smooth,
    ⟨contDiffOn_bishopMatrix hb_smooth, hB_ode⟩⟩, hB0⟩

/-- **Bishop's Theorem**: every regular curve $\gamma : \mathbb{R} \to \mathbb{R}^{n+1}$ on a
nonempty open connected interval $I \subseteq \mathbb{R}$ admits a Bishop frame on $I$. -/
theorem IsRegularCurveOn.admitsBishopFrameOn {n : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hγ : IsRegularCurveOn γ I) :
    AdmitsBishopFrameOn γ I := by
  obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
  obtain ⟨B₀, hB₀, hB₀_row0⟩ := exists_orthogonal_with_row_zero (norm_curveTangent (hγ.2 s₀ hs₀))
  obtain ⟨B, b, hB, _⟩ := exists_isBishopFrameOn_with_init hI_open hI_conn hγ hs₀ hB₀ hB₀_row0
  exact ⟨B, b, hB⟩

/-- **$\mathrm{O}(n)$-classification of Bishop frames**: given a Bishop frame $(B, b)$ along
$\gamma : \mathbb{R} \to \mathbb{R}^{n+1}$ on a nonempty open connected interval $I$, another
adapted curve frame $B_1$ with coefficient matrix $X_1$ on $I$ is a Bishop frame with
$X_1 = M_{\mathrm{B}}(b_1)$ on $I$ if and only if there exists a constant orthogonal matrix
$Q \in \mathrm{O}(n)$ such that $B_1(s) = \mathrm{diag}(1, Q) B(s)$ and
$X_1(s) = \mathrm{diag}(1, Q) M_{\mathrm{B}}(b(s)) \mathrm{diag}(1, Q)^{-1}$ for all $s \in I$. -/
theorem isBishopFrameOn_iff_exists_orthogonal {n : ℕ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsConnected I) {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {B B₁ X₁ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : ℝ → Fin n → ℝ}
    (hB : IsBishopFrameOn γ B b I) (hB₁ : IsCurveFrameOn γ B₁ I)
    (hX₁ : HasFrameCoeffMatrixOn B₁ X₁ I) :
    (∃ b₁, IsBishopFrameOn γ B₁ b₁ I ∧ ∀ s ∈ I, X₁ s = bishopMatrix (b₁ s)) ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ s ∈ I, B₁ s = liftNormalMatrix Q * B s) ∧
        ∀ s ∈ I, X₁ s = liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ := by
  constructor
  · rintro ⟨b₁, _, hX₁_eq⟩
    obtain ⟨_, hG_deriv⟩ := hasDerivAt_frameTransform hB.1.2.1 hB.2.2.2 hB₁.2.1 hX₁.2
    have hG_lift := exists_liftNormalMatrix_frameTransform hB.1 hB₁
    have hG_block_zero : ∀ s ∈ I, ∀ i j : Fin n,
        HasDerivAt (fun r ↦ (B₁ r * (B r)⁻¹) i.succ j.succ) 0 s := fun s hs i j ↦ by
      obtain ⟨Q, _, hGQ⟩ := hG_lift s hs
      refine (hasDerivAt_matrix_iff_entrywise.mp (hG_deriv s hs) i.succ j.succ).congr_deriv ?_
      rw [Matrix.sub_apply, hX₁_eq s hs, hGQ]; simp [Matrix.mul_apply, Fin.sum_univ_succ]
    obtain ⟨s₀, hs₀⟩ := hI_conn.nonempty
    obtain ⟨Q, hQ_orth, hGs₀⟩ := hG_lift s₀ hs₀
    have hG_const : ∀ s ∈ I, B₁ s * (B s)⁻¹ = liftNormalMatrix Q := fun s hs ↦ by
      obtain ⟨Qs, _, hGQs⟩ := hG_lift s hs
      rw [hGQs]; congr 1; ext i j
      have hc := hI_open.is_const_of_deriv_eq_zero hI_conn.isPreconnected
        (fun r hr ↦ (hG_block_zero r hr i j).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hG_block_zero r hr i j).deriv) hs hs₀
      have h1 : (B₁ s * (B s)⁻¹) i.succ j.succ = Qs i j := by rw [hGQs]; simp
      have h0 : (B₁ s₀ * (B s₀)⁻¹) i.succ j.succ = Q i j := by rw [hGs₀]; simp
      rw [← h1, hc, h0]
    refine ⟨Q, hQ_orth, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hdet := isUnit_det_of_orthogonal (hB.1.2.1 s hs)
      calc B₁ s = (B₁ s * (B s)⁻¹) * B s := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (B s) hdet, Matrix.mul_one]
        _ = liftNormalMatrix Q * B s := by rw [hG_const s hs]
    · have hG_ev : (fun r ↦ B₁ r * (B r)⁻¹) =ᶠ[𝓝 s] fun _ ↦ liftNormalMatrix Q :=
        Filter.eventually_of_mem (hI_open.mem_nhds hs) hG_const
      have h0 := (hG_deriv s hs).unique
        ((hasDerivAt_const s (liftNormalMatrix Q)).congr_of_eventuallyEq hG_ev)
      rw [hG_const s hs, sub_eq_zero] at h0
      have hQdet := isUnit_det_of_orthogonal (liftNormalMatrix_mem_orthogonalGroup_iff.mpr hQ_orth)
      calc X₁ s = (X₁ s * liftNormalMatrix Q) * (liftNormalMatrix Q)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQdet, Matrix.mul_one]
        _ = liftNormalMatrix Q * bishopMatrix (b s) * (liftNormalMatrix Q)⁻¹ := by rw [h0]
  · rintro ⟨Q, hQ_orth, _, hX₁_eq⟩
    let b₁ : ℝ → Fin n → ℝ := fun s ↦ Q *ᵥ b s
    have hb₁_smooth : ContDiffOn ℝ ∞ b₁ I := contDiffOn_pi.mpr fun i ↦ by
      have hsum : ContDiffOn ℝ ∞ (fun s ↦ ∑ j : Fin n, Q i j * b s j) I :=
        ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (contDiffOn_pi.mp hB.2.1 j)
      exact hsum.congr fun s _ ↦ rfl
    have hX₁_bishop : ∀ s ∈ I, X₁ s = bishopMatrix (b₁ s) := fun s hs ↦ by
      rw [hX₁_eq s hs, liftNormalMatrix_mul_bishopMatrix_mul_inv hQ_orth]
    refine ⟨b₁, ⟨hB₁, hb₁_smooth, contDiffOn_bishopMatrix hb₁_smooth, fun s hs ↦ ?_⟩, hX₁_bishop⟩
    dsimp only; rw [← hX₁_bishop s hs]; exact hX₁.2 s hs

/-! ### Section 5: Concrete Euclidean $4$-space witnesses -/

/-- The planar unit circle $t \mapsto (\cos t, \sin t, 0, 0)$ in $\mathbb{R}^4$. -/
noncomputable def unitCircle4 (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![Real.cos t, Real.sin t, 0, 0]

lemma unitCircle4_def (t : ℝ) : unitCircle4 t = toLp 2 ![Real.cos t, Real.sin t, 0, 0] := rfl

private lemma hasDerivAt_unitCircle4 (t : ℝ) :
    HasDerivAt unitCircle4 (toLp 2 ![-Real.sin t, Real.cos t, 0, 0]) t := by
  refine hasDerivAt_euclidean_iff_coord.mpr fun i ↦ ?_
  fin_cases i
  · simpa [unitCircle4_def] using Real.hasDerivAt_cos t
  · simpa [unitCircle4_def] using Real.hasDerivAt_sin t
  · simpa [unitCircle4_def] using hasDerivAt_const t (0 : ℝ)
  · simpa [unitCircle4_def] using hasDerivAt_const t (0 : ℝ)

private lemma hasDerivAt_deriv_unitCircle4 (t : ℝ) :
    HasDerivAt (deriv unitCircle4) (toLp 2 ![-Real.cos t, -Real.sin t, 0, 0]) t := by
  rw [show deriv unitCircle4 = fun s ↦ toLp 2 ![-Real.sin s, Real.cos s, 0, 0] from
    funext fun s ↦ (hasDerivAt_unitCircle4 s).deriv]
  refine hasDerivAt_euclidean_iff_coord.mpr fun i ↦ ?_
  fin_cases i
  · simpa using (Real.hasDerivAt_sin t).fun_neg
  · simpa using Real.hasDerivAt_cos t
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The planar unit circle in $\mathbb{R}^4$ is unit-speed and $2$-regular on $\mathbb{R}$. -/
theorem isTwoRegularCurve_unitCircle4 : IsTwoRegularCurve unitCircle4 := by
  have hsmooth : ContDiff ℝ ∞ unitCircle4 := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i
    · simpa [unitCircle4_def] using Real.contDiff_cos
    · simpa [unitCircle4_def] using Real.contDiff_sin
    · simpa [unitCircle4_def] using contDiff_const
    · simpa [unitCircle4_def] using contDiff_const
  have harc : IsArcLengthCurveOn unitCircle4 univ := by
    refine ⟨hsmooth.contDiffOn, fun t _ ↦ ?_⟩
    rw [(hasDerivAt_unitCircle4 t).deriv]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_four]; linarith [Real.sin_sq_add_cos_sq t]
  rw [isTwoRegularCurve_def, isTwoRegularCurveOn_of_isArcLengthCurveOn_iff isOpen_univ harc]
  intro t _ h0
  rw [(hasDerivAt_deriv_unitCircle4 t).deriv] at h0
  have hc : -Real.cos t = 0 := by simpa using congrFun (congrArg ofLp h0) 0
  have hs : -Real.sin t = 0 := by simpa using congrFun (congrArg ofLp h0) 1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The planar unit circle in $\mathbb{R}^4$ admits a global Bishop frame on $\mathbb{R}$. -/
theorem admitsBishopFrame_unitCircle4 : AdmitsBishopFrame unitCircle4 :=
  isTwoRegularCurve_unitCircle4.1.admitsBishopFrameOn isOpen_univ isConnected_univ

/-- The cuspidal cubic curve $t \mapsto (t^3, 0, 0, 0)$ in $\mathbb{R}^4$. -/
noncomputable def cusp4 (t : ℝ) : EuclideanSpace ℝ (Fin 4) := toLp 2 ![t ^ 3, 0, 0, 0]

lemma cusp4_def (t : ℝ) : cusp4 t = toLp 2 ![t ^ 3, 0, 0, 0] := rfl

/-- The cuspidal cubic curve $t \mapsto (t^3, 0, 0, 0)$ in $\mathbb{R}^4$ is not regular on
$\mathbb{R}$. -/
theorem not_isRegularCurve_cusp4 : ¬ IsRegularCurve cusp4 := by
  intro hreg
  have hd : HasDerivAt cusp4 0 0 := by
    refine hasDerivAt_euclidean_iff_coord.mpr fun i ↦ ?_
    fin_cases i
    · simpa [cusp4_def] using (hasDerivAt_pow 3 (0 : ℝ))
    · simpa [cusp4_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [cusp4_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [cusp4_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact (isRegularCurve_iff.mp hreg).2 0 hd.deriv

end BishopTheorem

end InnerProductGeometry
