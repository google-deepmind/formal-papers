module

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Analysis.Viscosity.EllipticComparison
import PaperLib.Analysis.Viscosity.Semijet
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Published PDE Regularity Pillars for Regularized Normalized $p(\cdot)$-Laplace Equations

Canonical PDE pillars and base-case / sharpness witnesses (under standard Lean axioms) for the
approximation and regularity theory of normalized variable-exponent $p(\cdot)$-Laplace equations:

* `PaperLib.NormalizedPLaplace.gilbargTrudinger_regNormalizedPLaplace_dirichlet`:
  Classical Dirichlet solvability in $C^\infty(B(z, R)) \cap C(\overline{B(z, R)})$ for the
  uniformly elliptic regularized equation
  $-\Delta v - (p(x) - 2)\frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$
  with continuous boundary datum on $\partial B(z, R)$ (Gilbarg–Trudinger, 2001, Theorems 15.18
  and 6.17).
* `PaperLib.NormalizedPLaplace.siltakoski_normalizedPLaplace_comparison`:
  Viscosity comparison principle for $-\Delta^N_{p(\cdot)} v + v = h$ on bounded open domains with
  Lipschitz exponent $p$ (Siltakoski, 2022, Appendix; proved under standard Lean axioms).
* `PaperLib.NormalizedPLaplace.siltakoski_regNormalizedPLaplace_holder_grad`:
  Uniform interior $L^\infty$ and $C^{0,\alpha}$ gradient estimate independent of
  $\varepsilon \in (0, 1]$ for classical regularized solutions (Siltakoski, 2022, Theorem 1.1 and
  Section 3).
* `PaperLib.NormalizedPLaplace.siltakoski_normalizedPLaplace_eq_of_eqOn_frontier`:
  Uniqueness corollary for viscosity solutions sharing boundary values (proved under standard Lean
  axioms).
* Base case (under standard Lean axioms)
  (`PaperLib.NormalizedPLaplace.isClassicalRegNormalizedPLaplaceSolution_half_norm_sq_add_const`)
  and hypothesis-sharpness counterexamples
  (`PaperLib.NormalizedPLaplace.not_comparison_on_univ_without_bounded`,
  `PaperLib.NormalizedPLaplace.not_uniform_grad_bound_without_rhs_bound`).

## Main results

* `PaperLib.NormalizedPLaplace.gilbargTrudinger_regNormalizedPLaplace_dirichlet`
* `PaperLib.NormalizedPLaplace.siltakoski_normalizedPLaplace_comparison`
* `PaperLib.NormalizedPLaplace.siltakoski_regNormalizedPLaplace_holder_grad`
* `PaperLib.NormalizedPLaplace.siltakoski_normalizedPLaplace_eq_of_eqOn_frontier`
* `PaperLib.NormalizedPLaplace.isClassicalRegNormalizedPLaplaceSolution_half_norm_sq_add_const`
* `PaperLib.NormalizedPLaplace.not_comparison_on_univ_without_bounded`
* `PaperLib.NormalizedPLaplace.not_uniform_grad_bound_without_rhs_bound`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
* J. Siltakoski, *Hölder gradient regularity for the inhomogeneous normalized $p(x)$-Laplace
  equation*, J. Math. Anal. Appl. 513 (2022), no. 1, Paper 126187.
* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian NNReal RealInnerProductSpace

namespace PaperLib.NormalizedPLaplace

/-! ### Section 1: Base Calculus Helpers -/

section BaseCalculusHelpers

private lemma gradient_half_norm_sq_add_const {n : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + c) x = x := by
  rw [TauCeti.gradient_add_const]
  simpa [one_div] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x

private lemma hessianOperator_half_norm_sq_add_const {n : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + c) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [← TauCeti.fderiv_gradient,
    show (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + c)) = id from
      funext (gradient_half_norm_sq_add_const c)]
  exact fderiv_id

end BaseCalculusHelpers

/-! ### Section 2: Classical Dirichlet Solvability Pillar and Quadratic Base Case -/

section DirichletSolvabilityPillar

/-- Classical Dirichlet solvability in $C^\infty(B(z, R)) \cap C(\overline{B(z, R)})$ for the
regularized normalized $p(\cdot)$-Laplace equation
$-\Delta v - (p(x) - 2) \frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$ on a ball
$B(z, R) \subset \mathbb{R}^n$ ($n \ge 2$, $\varepsilon > 0$) with continuous boundary datum
$\psi \in C(\partial B(z, R))$ and smooth coefficients $p, g$ defined on an open neighborhood
$V \supseteq \overline{B(z, R)}$ satisfying $1 < t_- \le p(x) \le t_+$.

Cited from D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order* (Springer, 2001), Theorems 15.18 and 6.17 (with continuous-data uniform boundary
approximation and comparison). -/
megatheorem gilbargTrudinger_regNormalizedPLaplace_dirichlet {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hBV : Metric.closedBall z R ⊆ V)
    {p g ψ : EuclideanSpace ℝ (Fin n) → ℝ} {ε t_minus t_plus : ℝ} (hε : 0 < ε)
    (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp_cd : ContDiffOn ℝ ∞ p V) (hg_cd : ContDiffOn ℝ ∞ g V)
    (hp_bnd : ∀ x ∈ Metric.closedBall z R, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hψ : ContinuousOn ψ (Metric.sphere z R)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ v (Metric.ball z R) ∧
        ContinuousOn v (Metric.closedBall z R) ∧
        Set.EqOn v ψ (Metric.sphere z R) ∧
        IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g ε v

/-- Unconditional base case (under standard Lean axioms) for both Dirichlet solvability and gradient
  regularity:
for $R > 0$ and $\varepsilon > 0$, $B(z, R)$ is nonempty, $\|x\|^2 + \varepsilon > 0$ everywhere,
and the smooth quadratic function $v(x) = \frac{1}{2}\|x\|^2 + c$ satisfies the regularized
normalized $p(\cdot)$-Laplace equation for any exponent $p$ with explicit source
$g_0(x) = -n - (p(x) - 2)\frac{\|x\|^2}{\|x\|^2 + \varepsilon} + v(x)$, has explicit gradient
bound `‖∇ v x‖ ≤ ‖z‖ + R` on $B(z, R)$, and is $1$-Lipschitz in gradient. -/
theorem isClassicalRegNormalizedPLaplaceSolution_half_norm_sq_add_const {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + c
    let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      -(n : ℝ) - (p x - 2) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε)) + v x
    (Metric.ball z R).Nonempty ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 < ‖x‖ ^ 2 + ε) ∧
      ContDiffOn ℝ ∞ v (Metric.ball z R) ∧
      IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g₀ ε v ∧
      (∀ x ∈ Metric.ball z R, ‖∇ v x‖ ≤ ‖z‖ + R) ∧
      HolderOnWith 1 1 (∇ v) (Metric.ball z R) := by
  intro v g₀
  have hne : (Metric.ball z R).Nonempty := ⟨z, Metric.mem_ball_self hR⟩
  have hden : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ‖x‖ ^ 2 + ε := fun x ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hv_cd : ContDiff ℝ ∞ v := (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap = (n : ℝ) := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
  have hsol : IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g₀ ε v := by
    refine isClassicalRegNormalizedPLaplaceSolution_iff.mpr ⟨(hv_cd.of_le (by simp)).contDiffOn, ?_⟩
    intro x _
    rw [gradient_half_norm_sq_add_const, hessianOperator_half_norm_sq_add_const,
      regNormalizedPLaplaceOp_def, htr, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hgrad_bnd : ∀ x ∈ Metric.ball z R, ‖∇ v x‖ ≤ ‖z‖ + R := fun x hx ↦ by
    rw [gradient_half_norm_sq_add_const]
    calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R + ‖z‖ := by
          linarith [show ‖x - z‖ < R by simpa [Metric.mem_ball, dist_eq_norm] using hx]
      _ = ‖z‖ + R := add_comm _ _
  have hhold : HolderOnWith 1 1 (∇ v) (Metric.ball z R) := by
    rw [show ∇ v = id from funext (gradient_half_norm_sq_add_const c)]
    exact holderWith_id.holderOnWith _
  exact ⟨hne, hden, hv_cd.contDiffOn, hsol, hgrad_bnd, hhold⟩

end DirichletSolvabilityPillar

/-! ### Section 3: Viscosity Comparison Pillar, Sharpness Witness, and Uniqueness Corollary -/

section ComparisonPillar

private lemma continuousAt_regNormalizedPLaplaceOp_zero {n : ℕ}
    {p₀ : ℝ} {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ≠ 0)
    (X₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContinuousAt
      (fun t : ℝ × EuclideanSpace ℝ (Fin n) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
        regNormalizedPLaplaceOp t.1 0 t.2.1 t.2.2)
      (p₀, q₀, X₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have htr : Continuous (fun X : E →L[ℝ] E ↦ LinearMap.trace ℝ E X.toLinearMap) := by
    have hfun : (fun X : E →L[ℝ] E ↦ LinearMap.trace ℝ E X.toLinearMap) =
        fun X ↦ ∑ i : Fin n, ⟪X (b i), b i⟫_ℝ := by
      funext X
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      simp [EuclideanSpace.inner_single_right]
    rw [hfun]
    fun_prop
  have hden : ‖q₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀)
  have heq : (fun t : ℝ × E × (E →L[ℝ] E) ↦ regNormalizedPLaplaceOp t.1 0 t.2.1 t.2.2) =
      fun t ↦ -(LinearMap.trace ℝ E t.2.2.toLinearMap) -
        (t.1 - 2) * (⟪t.2.2 t.2.1, t.2.1⟫_ℝ / ‖t.2.1‖ ^ 2) := by
    funext t
    rw [regNormalizedPLaplaceOp_def, add_zero]
  rw [heq]
  refine (htr.comp (continuous_snd.comp continuous_snd)).continuousAt.neg.sub ?_
  refine ((continuous_fst.sub continuous_const).continuousAt).mul ?_
  have happ : Continuous (fun s : E × (E →L[ℝ] E) ↦ s.2 s.1) :=
    continuous_snd.clm_apply continuous_fst
  have hnum : ContinuousAt (fun t : ℝ × E × (E →L[ℝ] E) ↦ ⟪t.2.2 t.2.1, t.2.1⟫_ℝ)
      (p₀, q₀, X₀) :=
    ((happ.comp continuous_snd).inner (continuous_fst.comp continuous_snd)).continuousAt
  have hden_cont : ContinuousAt (fun t : ℝ × E × (E →L[ℝ] E) ↦ ‖t.2.1‖ ^ 2) (p₀, q₀, X₀) :=
    (((continuous_fst.comp continuous_snd).norm).pow 2).continuousAt
  exact hnum.div hden_cont hden

private lemma regNormalizedPLaplaceOp_le_of_mem_closedUpperSemijet {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p h v₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_cont : ContinuousOn p U) (hh : ContinuousOn h U)
    (hv₁_sub : IsNormalizedPLaplaceViscositySubsolution U p (fun x ↦ h x - v₁ x) v₁)
    {x q : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hq : q ≠ 0)
    {X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hjet : (q, X) ∈ TauCeti.PDE.closedUpperSemijet U v₁ x) :
    regNormalizedPLaplaceOp (p x) 0 q X ≤ h x - v₁ x := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hjet
  rcases hjet with ⟨_, _, xs, ps, Xs, hmem, hxs, hv₁_lim, hps, hXs⟩
  have hv₁_sub' := (isNormalizedPLaplaceViscositySubsolution_iff_localMax hU).mp hv₁_sub
  have hps_ne : ∀ᶠ m in atTop, ps m ≠ 0 := hps.eventually (isOpen_ne.mem_nhds hq)
  have hm_ineq : ∀ᶠ m in atTop,
      regNormalizedPLaplaceOp (p (xs m)) 0 (ps m) (Xs m) ≤ h (xs m) - v₁ (xs m) := by
    filter_upwards [hps_ne] with m hm_ne
    have hxm : xs m ∈ U := (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem m)).1
    have hk_ineq : ∀ k : ℕ,
        regNormalizedPLaplaceOp (p (xs m)) 0 (ps m)
          (Xs m + ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) ≤ h (xs m) - v₁ (xs m) := by
      intro k
      let φ : E → ℝ := fun y ↦
        v₁ (xs m) + ⟪ps m, y - xs m⟫_ℝ +
          1 / 2 * ⟪(Xs m + ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) (y - xs m),
            y - xs m⟫_ℝ
      obtain ⟨hφ_cd, hφ_touch, hφ_grad, hφ_hess⟩ :=
        TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet (hmem m)
          (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
      have hmax : IsLocalMax (fun y ↦ v₁ y - φ y) (xs m) := by
        rw [IsLocalMax, IsMaxFilter]
        rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at hφ_touch
        have ht := hφ_touch.2.2
        rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hxm)] at ht
        filter_upwards [ht] with y hy
        have hself : v₁ (xs m) - φ (xs m) = 0 := by simp [φ]
        rw [hself]
        by_cases hy0 : y = xs m
        · subst hy0; simp [φ]
        · exact sub_nonpos.mpr (hy hy0).le
      have hres := hv₁_sub'.2 (xs m) hxm φ (hφ_cd.contDiffOn.of_le le_top) hmax
      have hφ_grad' : ∇ φ (xs m) = ps m := hφ_grad
      have hφ_hess' : TauCeti.hessianOperator φ (xs m) =
          Xs m + ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E := hφ_hess
      rw [hφ_grad', hφ_hess'] at hres
      rwa [negNormalizedPLaplaceLower_of_ne_zero _ hm_ne] at hres
    have hlim_δ : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_smul : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_δ
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    have hlim_X : Tendsto (fun k : ℕ ↦ Xs m + ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 (Xs m)) := by
      rw [show 𝓝 (Xs m) = 𝓝 (Xs m + 0) from
        congrArg 𝓝 (ContinuousLinearMap.ext fun v ↦ (add_zero (Xs m v)).symm)]
      exact (tendsto_const_nhds (x := Xs m)).add hlim_smul
    have hlim_op : Tendsto (fun k : ℕ ↦ regNormalizedPLaplaceOp (p (xs m)) 0 (ps m)
          (Xs m + ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E))
        atTop (𝓝 (regNormalizedPLaplaceOp (p (xs m)) 0 (ps m) (Xs m))) :=
      (continuousAt_regNormalizedPLaplaceOp_zero hm_ne (Xs m)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_X))
    exact le_of_tendsto hlim_op (.of_forall hk_ineq)
  have hp_lim : Tendsto (fun m ↦ p (xs m)) atTop (𝓝 (p x)) :=
    ((hp_cont x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp hxs
  have hh_lim : Tendsto (fun m ↦ h (xs m)) atTop (𝓝 (h x)) :=
    ((hh x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp hxs
  have hlhs : Tendsto (fun m ↦ regNormalizedPLaplaceOp (p (xs m)) 0 (ps m) (Xs m))
      atTop (𝓝 (regNormalizedPLaplaceOp (p x) 0 q X)) :=
    (continuousAt_regNormalizedPLaplaceOp_zero hq X).tendsto.comp
      (hp_lim.prodMk_nhds (hps.prodMk_nhds hXs))
  exact le_of_tendsto_of_tendsto hlhs (hh_lim.sub hv₁_lim) hm_ineq

private lemma le_regNormalizedPLaplaceOp_of_mem_closedLowerSemijet {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p h v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_cont : ContinuousOn p U) (hh : ContinuousOn h U)
    (hv₂_sup : IsNormalizedPLaplaceViscositySupersolution U p (fun x ↦ h x - v₂ x) v₂)
    {y q : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) (hq : q ≠ 0)
    {Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hjet : (q, Y) ∈ TauCeti.PDE.closedLowerSemijet U v₂ y) :
    h y - v₂ y ≤ regNormalizedPLaplaceOp (p y) 0 q Y := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff] at hjet
  rcases hjet with ⟨_, _, ys, ps, Ys, hmem, hys, hv₂_lim, hps, hYs⟩
  have hv₂_sup' := (isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hU).mp hv₂_sup
  have hps_ne : ∀ᶠ m in atTop, ps m ≠ 0 := hps.eventually (isOpen_ne.mem_nhds hq)
  have hm_ineq : ∀ᶠ m in atTop,
      h (ys m) - v₂ (ys m) ≤ regNormalizedPLaplaceOp (p (ys m)) 0 (ps m) (Ys m) := by
    filter_upwards [hps_ne] with m hm_ne
    have hym : ys m ∈ U := (TauCeti.PDE.mem_lowerSemijet_iff.mp (hmem m)).1
    have hk_ineq : ∀ k : ℕ,
        h (ys m) - v₂ (ys m) ≤ regNormalizedPLaplaceOp (p (ys m)) 0 (ps m)
          (Ys m - ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) := by
      intro k
      let φ : E → ℝ := fun z ↦
        v₂ (ys m) + ⟪ps m, z - ys m⟫_ℝ +
          1 / 2 * ⟪(Ys m - ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) (z - ys m),
            z - ys m⟫_ℝ
      obtain ⟨hφ_cd, hφ_touch, hφ_grad, hφ_hess⟩ :=
        TauCeti.PDE.strictTouchesFromBelowOn_quadratic_of_mem_lowerSemijet (hmem m)
          (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
      have hmin : IsLocalMin (fun z ↦ v₂ z - φ z) (ys m) := by
        rw [IsLocalMin, IsMinFilter]
        rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at hφ_touch
        have ht := hφ_touch.2.2
        rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hym)] at ht
        filter_upwards [ht] with z hz
        have hself : v₂ (ys m) - φ (ys m) = 0 := by simp [φ]
        rw [hself]
        by_cases hz0 : z = ys m
        · subst hz0; simp [φ]
        · exact sub_nonneg.mpr (hz hz0).le
      have hres := hv₂_sup'.2 (ys m) hym φ (hφ_cd.contDiffOn.of_le le_top) hmin
      have hφ_grad' : ∇ φ (ys m) = ps m := hφ_grad
      have hφ_hess' : TauCeti.hessianOperator φ (ys m) =
          Ys m - ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E := hφ_hess
      rw [hφ_grad', hφ_hess'] at hres
      rwa [negNormalizedPLaplaceUpper_of_ne_zero _ hm_ne] at hres
    have hlim_δ : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_smul : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_δ
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    have hlim_Y : Tendsto (fun k : ℕ ↦ Ys m - ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 (Ys m)) := by
      rw [show 𝓝 (Ys m) = 𝓝 (Ys m - 0) from
        congrArg 𝓝 (ContinuousLinearMap.ext fun v ↦ (sub_zero (Ys m v)).symm)]
      exact (tendsto_const_nhds (x := Ys m)).sub hlim_smul
    have hlim_op : Tendsto (fun k : ℕ ↦ regNormalizedPLaplaceOp (p (ys m)) 0 (ps m)
          (Ys m - ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E))
        atTop (𝓝 (regNormalizedPLaplaceOp (p (ys m)) 0 (ps m) (Ys m))) :=
      (continuousAt_regNormalizedPLaplaceOp_zero hm_ne (Ys m)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_Y))
    exact ge_of_tendsto hlim_op (.of_forall hk_ineq)
  have hp_lim : Tendsto (fun m ↦ p (ys m)) atTop (𝓝 (p y)) :=
    ((hp_cont y hy).continuousAt (hU.mem_nhds hy)).tendsto.comp hys
  have hh_lim : Tendsto (fun m ↦ h (ys m)) atTop (𝓝 (h y)) :=
    ((hh y hy).continuousAt (hU.mem_nhds hy)).tendsto.comp hys
  have hrhs : Tendsto (fun m ↦ regNormalizedPLaplaceOp (p (ys m)) 0 (ps m) (Ys m))
      atTop (𝓝 (regNormalizedPLaplaceOp (p y) 0 q Y)) :=
    (continuousAt_regNormalizedPLaplaceOp_zero hq Y).tendsto.comp
      (hp_lim.prodMk_nhds (hps.prodMk_nhds hYs))
  exact le_of_tendsto_of_tendsto (hh_lim.sub hv₂_lim) hrhs hm_ineq

private lemma quartic_diff_grad_and_hessian {n : ℕ} {c : ℝ} (hc : 0 < c) :
    let E := EuclideanSpace ℝ (Fin n)
    let E2 := WithLp 2 (E × E)
    let φ : E2 → ℝ := fun z ↦ (c / 4) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 4
    ContDiff ℝ ∞ φ ∧
      (∀ z : E2,
        ∇ φ z = WithLp.toLp 2
          ((c * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2) •
              ((WithLp.ofLp z).1 - (WithLp.ofLp z).2),
            -((c * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2) •
              ((WithLp.ofLp z).1 - (WithLp.ofLp z).2)))) ∧
      (∀ z : E2, (WithLp.ofLp z).1 ≠ (WithLp.ofLp z).2 →
        let A := TauCeti.hessianOperator φ z
        let κ := (c * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2)⁻¹
        0 < κ ∧ ∀ ξ η : E,
          ⟪A (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
            κ * ‖A (WithLp.toLp 2 (ξ, η))‖ ^ 2 ≤
            21 * c * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2 * ‖ξ - η‖ ^ 2) := by
  intro E E2 φ
  let D : E2 →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap
  have hD_apply : ∀ z : E2, D z = (WithLp.ofLp z).1 - (WithLp.ofLp z).2 := fun _ ↦ rfl
  have hφ_eq : φ = fun z : E2 ↦ (c / 4) * ⟪D z, D z⟫_ℝ ^ 2 := by
    funext z
    rw [real_inner_self_eq_norm_sq, hD_apply]
    dsimp [φ]
    ring
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [hφ_eq]
    exact contDiff_const.mul ((D.contDiff.inner ℝ D.contDiff).pow 2)
  let B : E → E →L[ℝ] E := fun w ↦
    (c * ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ E + (2 * c) • ((innerSL ℝ w).smulRight w)
  have hB_apply : ∀ w v : E,
      B w v = (c * ‖w‖ ^ 2) • v + (2 * c * ⟪w, v⟫_ℝ) • w := fun w v ↦ by
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, mul_assoc]
  have hgrad_φ : ∀ z : E2,
      ∇ φ z = WithLp.toLp 2
        ((c * ‖D z‖ ^ 2) • D z, -((c * ‖D z‖ ^ 2) • D z)) := fun z ↦ by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ E2
        (WithLp.toLp 2 ((c * ‖D z‖ ^ 2) • D z, -((c * ‖D z‖ ^ 2) • D z)))) z := by
      have h1 :=
        (((D.hasFDerivAt (x := z)).inner ℝ (D.hasFDerivAt (x := z))).pow 2).const_mul (c / 4)
      rw [← hφ_eq] at h1
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, Nat.add_one_sub_one, pow_one]
      have hic : ⟪D h, D z⟫_ℝ = ⟪D z, D h⟫_ℝ := real_inner_comm _ _
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, real_inner_self_eq_norm_sq,
        inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
        ← hD_apply h, real_inner_smul_left, hic]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hhess_eval : ∀ z : E2, ∀ ξ η : E,
      TauCeti.hessianOperator φ z (WithLp.toLp 2 (ξ, η)) =
        WithLp.toLp 2 (B (D z) (ξ - η), -(B (D z) (ξ - η))) := fun z ξ η ↦ by
    let qFun : E → E := fun w ↦ (c * ⟪w, w⟫_ℝ) • w
    have hqFun_fderiv : ∀ w : E, HasFDerivAt qFun (B w) w := fun w ↦ by
      have hs : HasFDerivAt (fun y : E ↦ c * ⟪y, y⟫_ℝ) ((2 * c) • innerSL ℝ w) w := by
        have h_in := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
        refine (h_in.const_mul c).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, smul_eq_mul]
        change c * (⟪w, v⟫_ℝ + ⟪v, w⟫_ℝ) = 2 * c * ⟪w, v⟫_ℝ
        rw [real_inner_comm v w]
        ring
      refine (hs.smul (hasFDerivAt_id w)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, B, add_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq]
      change (c * ‖w‖ ^ 2) • v + (2 * c * ⟪w, v⟫_ℝ) • w =
        (c * ‖w‖ ^ 2) • v + (2 * c) • (⟪w, v⟫_ℝ • w)
      rw [smul_smul, mul_assoc]
    let gGrad : E2 → E2 := fun x ↦ WithLp.toLp 2 (qFun (D x), -(qFun (D x)))
    have hgGrad_eq : ∇ φ = gGrad := funext fun x ↦ by
      rw [hgrad_φ x]
      simp [gGrad, qFun]
    let Hx : E2 →L[ℝ] E2 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
        (((B (D z)).comp D).prod (-((B (D z)).comp D)))
    have hfd_g : HasFDerivAt gGrad Hx z := by
      have hcomp : HasFDerivAt (fun x : E2 ↦ qFun (D x)) ((B (D z)).comp D) z :=
        (hqFun_fderiv (D z)).comp z D.hasFDerivAt
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.hasFDerivAt.comp
        z (hcomp.prodMk hcomp.neg)
    rw [← TauCeti.fderiv_gradient, hgGrad_eq, hfd_g.fderiv]
    rfl
  refine ⟨hφ_cd, hgrad_φ, fun z hne ↦ ?_⟩
  have hDz_ne : D z ≠ 0 := sub_ne_zero.mpr hne
  have hDz_sq : 0 < ‖D z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hDz_ne)
  have hκ : 0 < (c * ‖D z‖ ^ 2)⁻¹ := inv_pos.mpr (mul_pos hc hDz_sq)
  refine ⟨hκ, fun ξ η ↦ ?_⟩
  have hA := hhess_eval z ξ η
  have hB_norm : ‖B (D z) (ξ - η)‖ ≤ 3 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ := by
    rw [hB_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hc.le (sq_nonneg _)),
      Real.norm_eq_abs]
    have hcs : |2 * c * ⟪D z, ξ - η⟫_ℝ| * ‖D z‖ ≤ 2 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      calc 2 * c * |⟪D z, ξ - η⟫_ℝ| * ‖D z‖
          ≤ 2 * c * (‖D z‖ * ‖ξ - η‖) * ‖D z‖ := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = 2 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ := by ring
    linarith
  have hinner_le : ⟪TauCeti.hessianOperator φ z (WithLp.toLp 2 (ξ, η)),
      WithLp.toLp 2 (ξ, η)⟫_ℝ ≤ 3 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ ^ 2 := by
    rw [hA, WithLp.prod_inner_apply]
    change ⟪B (D z) (ξ - η), ξ⟫_ℝ + ⟪-(B (D z) (ξ - η)), η⟫_ℝ ≤ _
    rw [inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
    calc ⟪B (D z) (ξ - η), ξ - η⟫_ℝ
        ≤ ‖B (D z) (ξ - η)‖ * ‖ξ - η‖ := real_inner_le_norm _ _
      _ ≤ (3 * c * ‖D z‖ ^ 2 * ‖ξ - η‖) * ‖ξ - η‖ :=
          mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)
      _ = 3 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ ^ 2 := by ring
  have hnorm_sq_le : ‖TauCeti.hessianOperator φ z (WithLp.toLp 2 (ξ, η))‖ ^ 2 ≤
      18 * (c * ‖D z‖ ^ 2) ^ 2 * ‖ξ - η‖ ^ 2 := by
    rw [hA, WithLp.prod_norm_sq_eq_of_L2]
    change ‖B (D z) (ξ - η)‖ ^ 2 + ‖-(B (D z) (ξ - η))‖ ^ 2 ≤ _
    rw [norm_neg]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hB_norm 2
    nlinarith
  have hmul : (c * ‖D z‖ ^ 2)⁻¹ * (18 * (c * ‖D z‖ ^ 2) ^ 2 * ‖ξ - η‖ ^ 2) =
      18 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ ^ 2 := by
    have hne0 : c * ‖D z‖ ^ 2 ≠ 0 := (mul_pos hc hDz_sq).ne'
    field_simp [hne0]
  calc ⟪TauCeti.hessianOperator φ z (WithLp.toLp 2 (ξ, η)), WithLp.toLp 2 (ξ, η)⟫_ℝ +
        (c * ‖D z‖ ^ 2)⁻¹ * ‖TauCeti.hessianOperator φ z (WithLp.toLp 2 (ξ, η))‖ ^ 2
      ≤ 3 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ ^ 2 +
          (c * ‖D z‖ ^ 2)⁻¹ * (18 * (c * ‖D z‖ ^ 2) ^ 2 * ‖ξ - η‖ ^ 2) := by
        gcongr
    _ = 21 * c * ‖D z‖ ^ 2 * ‖ξ - η‖ ^ 2 := by
        rw [hmul, hD_apply]; ring

private lemma neg_regNormalizedPLaplaceOp_sub_le_of_coupled_le {n : ℕ} (hn : 2 ≤ n)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ≠ 0) {p₁ p₂ t_minus M_quad : ℝ}
    (ht_minus : 1 < t_minus) (hp₁ : t_minus ≤ p₁) (hp₂ : t_minus ≤ p₂)
    (hM_quad : 0 ≤ M_quad)
    {X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hXY : ∀ ξ η : EuclideanSpace ℝ (Fin n),
      ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ M_quad * ‖ξ - η‖ ^ 2) :
    regNormalizedPLaplaceOp p₂ 0 q Y - regNormalizedPLaplaceOp p₁ 0 q X ≤
      M_quad * ((p₁ - p₂) ^ 2 / (4 * (t_minus - 1))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn0 : 0 < n := by omega
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let e : E := (‖q‖⁻¹) • q
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
  let s : Set (Fin n) := {⟨0, hn0⟩}
  let w : Fin n → E := fun i ↦ if i = ⟨0, hn0⟩ then e else 0
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : (i : Fin n) = ⟨0, hn0⟩ := Set.mem_singleton_iff.mp i.property
      simp [w, hi, he_norm]
    · have hi : (i : Fin n) = ⟨0, hn0⟩ := Set.mem_singleton_iff.mp i.property
      have hj : (j : Fin n) = ⟨0, hn0⟩ := Set.mem_singleton_iff.mp j.property
      exact absurd (Subtype.ext (hi.trans hj.symm)) hij
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb0⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  have he0 : b ⟨0, hn0⟩ = e := by simpa [w] using hb0 ⟨0, hn0⟩ (Set.mem_singleton _)
  have htr_eq : ∀ Z : E →L[ℝ] E,
      LinearMap.trace ℝ E Z.toLinearMap = ∑ i : Fin n, ⟪Z (b i), b i⟫_ℝ := fun Z ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact real_inner_comm _ _
  have hquad_e : ∀ Z : E →L[ℝ] E, ⟪Z q, q⟫_ℝ / ‖q‖ ^ 2 = ⟪Z e, e⟫_ℝ := fun Z ↦ by
    simp only [e, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hqn.ne']
  have hop_sum : ∀ (p₀ : ℝ) (Z : E →L[ℝ] E),
      -regNormalizedPLaplaceOp p₀ 0 q Z =
        (p₀ - 1) * ⟪Z e, e⟫_ℝ + ∑ i ∈ Finset.univ.erase ⟨0, hn0⟩, ⟪Z (b i), b i⟫_ℝ :=
    fun p₀ Z ↦ by
      rw [regNormalizedPLaplaceOp_def, add_zero, htr_eq Z, hquad_e Z,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ⟪Z (b i), b i⟫_ℝ) (Finset.mem_univ ⟨0, hn0⟩),
        he0]
      ring
  have htail : ∑ i ∈ Finset.univ.erase ⟨0, hn0⟩, (⟪X (b i), b i⟫_ℝ - ⟪Y (b i), b i⟫_ℝ) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by simpa using hXY (b i) (b i)
  have hp₁_pos : 0 < p₁ - 1 := by linarith
  have hp₂_pos : 0 < p₂ - 1 := by linarith
  let s₁ : ℝ := Real.sqrt (p₁ - 1)
  let s₂ : ℝ := Real.sqrt (p₂ - 1)
  have hs₁ : s₁ ^ 2 = p₁ - 1 := Real.sq_sqrt hp₁_pos.le
  have hs₂ : s₂ ^ 2 = p₂ - 1 := Real.sq_sqrt hp₂_pos.le
  have hhead : (p₁ - 1) * ⟪X e, e⟫_ℝ - (p₂ - 1) * ⟪Y e, e⟫_ℝ ≤
      M_quad * (s₁ - s₂) ^ 2 := by
    have heq1 : (p₁ - 1) * ⟪X e, e⟫_ℝ - (p₂ - 1) * ⟪Y e, e⟫_ℝ =
        ⟪X (s₁ • e), s₁ • e⟫_ℝ - ⟪Y (s₂ • e), s₂ • e⟫_ℝ := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← hs₁, ← hs₂]
      ring
    rw [heq1]
    refine (hXY (s₁ • e) (s₂ • e)).trans_eq ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs]
  have hsqrt_diff : (s₁ - s₂) ^ 2 ≤ (p₁ - p₂) ^ 2 / (4 * (t_minus - 1)) := by
    have ht0 : 0 < t_minus - 1 := sub_pos.mpr ht_minus
    have hs₁_ge : Real.sqrt (t_minus - 1) ≤ s₁ := Real.sqrt_le_sqrt (by linarith)
    have hs₂_ge : Real.sqrt (t_minus - 1) ≤ s₂ := Real.sqrt_le_sqrt (by linarith)
    have hsum_ge : 2 * Real.sqrt (t_minus - 1) ≤ s₁ + s₂ := by linarith
    have hsum_pos : 0 < s₁ + s₂ := by positivity
    have hsq_ge : 4 * (t_minus - 1) ≤ (s₁ + s₂) ^ 2 := by
      calc 4 * (t_minus - 1) = (2 * Real.sqrt (t_minus - 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt ht0.le]; norm_num
        _ ≤ (s₁ + s₂) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_ge 2
    have hid : (s₁ - s₂) * (s₁ + s₂) = p₁ - p₂ := by
      calc (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 := by ring
        _ = (p₁ - 1) - (p₂ - 1) := by rw [hs₁, hs₂]
        _ = p₁ - p₂ := by ring
    calc (s₁ - s₂) ^ 2 = (s₁ - s₂) ^ 2 * (s₁ + s₂) ^ 2 / (s₁ + s₂) ^ 2 := by
          field_simp [hsum_pos.ne']
      _ = (p₁ - p₂) ^ 2 / (s₁ + s₂) ^ 2 := by rw [← mul_pow, hid]
      _ ≤ (p₁ - p₂) ^ 2 / (4 * (t_minus - 1)) := by
          gcongr
  have hsum_split : ∀ a b c d : ℝ, (a + c) - (b + d) = (a - b) + (c - d) := fun _ _ _ _ ↦ by ring
  calc regNormalizedPLaplaceOp p₂ 0 q Y - regNormalizedPLaplaceOp p₁ 0 q X
      = (-regNormalizedPLaplaceOp p₁ 0 q X) - (-regNormalizedPLaplaceOp p₂ 0 q Y) := by ring
    _ = ((p₁ - 1) * ⟪X e, e⟫_ℝ - (p₂ - 1) * ⟪Y e, e⟫_ℝ) +
          ∑ i ∈ Finset.univ.erase ⟨0, hn0⟩, (⟪X (b i), b i⟫_ℝ - ⟪Y (b i), b i⟫_ℝ) := by
        rw [hop_sum p₁ X, hop_sum p₂ Y, hsum_split, ← Finset.sum_sub_distrib]
    _ ≤ M_quad * (s₁ - s₂) ^ 2 + 0 := add_le_add hhead htail
    _ ≤ M_quad * ((p₁ - p₂) ^ 2 / (4 * (t_minus - 1))) := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left hsqrt_diff hM_quad

/-- Viscosity comparison principle for $-\Delta^N_{p(\cdot)} v + v = h$ on bounded open subsets
$U \subset \mathbb{R}^n$ ($n \ge 2$) with locally bounded Lipschitz exponent
$1 < t_- \le p(x) \le t_+$ and continuous source $h$. -/
theorem siltakoski_normalizedPLaplace_comparison {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {p h v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ} {t_minus t_plus : ℝ} {Lp : ℝ≥0}
    (ht_minus : 1 < t_minus) (_ht_plus : t_minus ≤ t_plus)
    (hp_bnd : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hp_lip : LipschitzOnWith Lp p U)
    (hh : ContinuousOn h U)
    (hv₁_cont : ContinuousOn v₁ (closure U)) (hv₂_cont : ContinuousOn v₂ (closure U))
    (hv₁_sub : IsNormalizedPLaplaceViscositySubsolution U p (fun x ↦ h x - v₁ x) v₁)
    (hv₂_sup : IsNormalizedPLaplaceViscositySupersolution U p (fun x ↦ h x - v₂ x) v₂)
    (hbdry : ∀ z ∈ frontier U, v₁ z ≤ v₂ z) :
    ∀ x ∈ U, v₁ x ≤ v₂ x := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨z₁, hz₁U, hz₁_lt⟩ := hnot
  let E := EuclideanSpace ℝ (Fin n)
  let E2 := WithLp 2 (E × E)
  have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
  obtain ⟨z₀, hz₀K, hz₀_max⟩ :=
    hK.exists_isMaxOn ⟨z₁, subset_closure hz₁U⟩ (hv₁_cont.sub hv₂_cont)
  let M : ℝ := v₁ z₀ - v₂ z₀
  have hM : 0 < M := lt_of_lt_of_le (sub_pos.mpr hz₁_lt) (hz₀_max (subset_closure hz₁U))
  obtain ⟨C₁, hC₁⟩ := hK.exists_isMaxOn ⟨z₀, hz₀K⟩ hv₁_cont
  obtain ⟨C₂, hC₂⟩ := hK.exists_isMinOn ⟨z₀, hz₀K⟩ hv₂_cont
  have hstep : ∀ j : ℕ, ∃ z ∈ closure U ×ˢ closure U, ∀ w ∈ closure U ×ˢ closure U,
      v₁ w.1 - v₂ w.2 - (((j : ℝ) + 1) / 4) * ‖w.1 - w.2‖ ^ 4 ≤
        v₁ z.1 - v₂ z.2 - (((j : ℝ) + 1) / 4) * ‖z.1 - z.2‖ ^ 4 := fun j ↦ by
    have h1 : ContinuousOn (fun w : E × E ↦ v₁ w.1) (closure U ×ˢ closure U) :=
      hv₁_cont.comp continuous_fst.continuousOn fun _ hw ↦ hw.1
    have h2 : ContinuousOn (fun w : E × E ↦ v₂ w.2) (closure U ×ˢ closure U) :=
      hv₂_cont.comp continuous_snd.continuousOn fun _ hw ↦ hw.2
    have h3 : Continuous (fun w : E × E ↦ (((j : ℝ) + 1) / 4) * ‖w.1 - w.2‖ ^ 4) := by
      fun_prop
    exact (hK.prod hK).exists_isMaxOn
      ⟨(z₀, z₀), Set.mk_mem_prod hz₀K hz₀K⟩ ((h1.sub h2).sub h3.continuousOn)
  choose zs hzsK hzs_max using hstep
  have hM_le : ∀ j,
      M ≤ v₁ (zs j).1 - v₂ (zs j).2 - (((j : ℝ) + 1) / 4) * ‖(zs j).1 - (zs j).2‖ ^ 4 :=
    fun j ↦ by simpa [M] using hzs_max j (z₀, z₀) ⟨hz₀K, hz₀K⟩
  have hdiff_lim : Tendsto (fun j ↦ ‖(zs j).1 - (zs j).2‖) atTop (𝓝 0) := by
    let C : ℝ := 4 * (v₁ C₁ - v₂ C₂ - M)
    have hpow4_lim : Tendsto (fun j ↦ ‖(zs j).1 - (zs j).2‖ ^ 4) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ pow_nonneg (norm_nonneg _) 4)
        (g := fun j : ℕ ↦ C / ((j : ℝ) + 1)) (fun j ↦ ?_) ?_
      · have h1 := hM_le j
        have h2 : v₁ (zs j).1 ≤ v₁ C₁ := hC₁.2 (hzsK j).1
        have h3 : v₂ C₂ ≤ v₂ (zs j).2 := hC₂.2 (hzsK j).2
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
        dsimp [C]; linarith
      · have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul hinv
    have hnorm4 : Tendsto (fun j ↦ (‖(zs j).1 - (zs j).2‖ ^ 4) ^ ((1 / 4 : ℝ))) atTop
        (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num)).tendsto 0 |>.comp hpow4_lim
    rw [Real.zero_rpow (by norm_num)] at hnorm4
    refine hnorm4.congr fun j ↦ ?_
    rw [← Real.rpow_natCast ‖(zs j).1 - (zs j).2‖ 4,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  obtain ⟨xHat, hxHatK, φ, hφ_mono, hx_lim⟩ := hK.tendsto_subseq (fun j ↦ (hzsK j).1)
  have hy_lim : Tendsto (fun k ↦ (zs (φ k)).2) atTop (𝓝 xHat) := by
    simpa only [sub_zero, Function.comp_apply, sub_sub_cancel] using hx_lim.sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_lim.comp hφ_mono.tendsto_atTop))
  have hxHat_gt : M ≤ v₁ xHat - v₂ xHat := by
    have hv₁_xHat : Tendsto (fun k ↦ v₁ (zs (φ k)).1) atTop (𝓝 (v₁ xHat)) :=
      ((hv₁_cont xHat hxHatK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (.of_forall fun k ↦ (hzsK (φ k)).1)))
    have hv₂_xHat : Tendsto (fun k ↦ v₂ (zs (φ k)).2) atTop (𝓝 (v₂ xHat)) :=
      ((hv₂_cont xHat hxHatK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
          (.of_forall fun k ↦ (hzsK (φ k)).2)))
    refine ge_of_tendsto (hv₁_xHat.sub hv₂_xHat) (.of_forall fun k ↦ ?_)
    have hnn : 0 ≤ (((φ k : ℝ) + 1) / 4) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4 := by positivity
    linarith [hM_le (φ k)]
  have hxHat_U : xHat ∈ U := by
    by_contra hnotU
    linarith [hbdry xHat ⟨hxHatK, by rwa [hU.interior_eq]⟩]
  have hp_cont : ContinuousOn p U := hp_lip.continuousOn
  have hpen_lim : Tendsto
      (fun k ↦ (((φ k : ℝ) + 1) / 4) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4) atTop (𝓝 0) := by
    have hv₂_lim1 : Tendsto (fun k ↦ v₂ (zs (φ k)).1) atTop (𝓝 (v₂ xHat)) :=
      ((hv₂_cont xHat hxHatK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (.of_forall fun k ↦ (hzsK (φ k)).1)))
    have hv₂_lim2 : Tendsto (fun k ↦ v₂ (zs (φ k)).2) atTop (𝓝 (v₂ xHat)) :=
      ((hv₂_cont xHat hxHatK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
          (.of_forall fun k ↦ (hzsK (φ k)).2)))
    refine squeeze_zero (fun _ ↦ by positivity)
      (g := fun k ↦ v₂ (zs (φ k)).1 - v₂ (zs (φ k)).2) (fun k ↦ ?_) ?_
    · have hcmp := hzs_max (φ k) ((zs (φ k)).1, (zs (φ k)).1)
        ⟨(hzsK (φ k)).1, (hzsK (φ k)).1⟩
      simp only [sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0), mul_zero, sub_zero] at hcmp
      linarith
    · simpa only [sub_self] using hv₂_lim1.sub hv₂_lim2
  let C_err : ℝ := 21 * ((Lp : ℝ) ^ 2 / (4 * (t_minus - 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hx_lim.eventually (hU.mem_nhds hxHat_U)).and (hy_lim.eventually (hU.mem_nhds hxHat_U)))
  have hmain_bound : ∀ k ≥ N,
      v₁ (zs (φ k)).1 - v₂ (zs (φ k)).2 ≤
        h (zs (φ k)).1 - h (zs (φ k)).2 +
          C_err * (((φ k : ℝ) + 1) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4) := by
    intro k hkN
    let xk := (zs (φ k)).1
    let yk := (zs (φ k)).2
    have hxkU : xk ∈ U := (hN k hkN).1
    have hykU : yk ∈ U := (hN k hkN).2
    let c : ℝ := (φ k : ℝ) + 1
    have hc : 0 < c := by positivity
    by_cases heq : xk = yk
    · have hsub_max : IsLocalMax
          (fun x ↦ v₁ x - (c / 4) * ‖x - yk‖ ^ 4) xk := by
        rw [IsLocalMax, IsMaxFilter]
        filter_upwards [hU.mem_nhds hxkU] with x hxU
        have hcmp := hzs_max (φ k) (x, yk) ⟨subset_closure hxU, (hzsK (φ k)).2⟩
        linarith
      have hsup_min : IsLocalMin
          (fun y ↦ v₂ y - (-(c / 4) * ‖xk - y‖ ^ 4)) yk := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [hU.mem_nhds hykU] with y hyU
        have hcmp := hzs_max (φ k) (xk, y) ⟨(hzsK (φ k)).1, subset_closure hyU⟩
        linarith
      have hcd1 : ContDiff ℝ 2 (fun x ↦ (c / 4) * ‖x - yk‖ ^ 4) := by
        have hid : ContDiff ℝ ∞ (fun x : E ↦ ⟪x - yk, x - yk⟫_ℝ) :=
          (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
        have hpow : ContDiff ℝ ∞ (fun x : E ↦ (c / 4) * ⟪x - yk, x - yk⟫_ℝ ^ 2) :=
          contDiff_const.mul (hid.pow 2)
        have hpow_eq : (fun x : E ↦ (c / 4) * ‖x - yk‖ ^ 4) =
            fun x : E ↦ (c / 4) * ⟪x - yk, x - yk⟫_ℝ ^ 2 := by
          funext x; rw [real_inner_self_eq_norm_sq]; ring
        rw [hpow_eq]
        exact hpow.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcd2 : ContDiff ℝ 2 (fun y ↦ -(c / 4) * ‖xk - y‖ ^ 4) := by
        have hneg : (fun y ↦ -(c / 4) * ‖xk - y‖ ^ 4) = fun y ↦ -((c / 4) * ‖y - xk‖ ^ 4) := by
          funext y; rw [norm_sub_rev]; ring
        rw [hneg]
        have hid : ContDiff ℝ ∞ (fun y : E ↦ ⟪y - xk, y - xk⟫_ℝ) :=
          (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
        have hpow : ContDiff ℝ ∞ (fun y : E ↦ -((c / 4) * ⟪y - xk, y - xk⟫_ℝ ^ 2)) :=
          (contDiff_const.mul (hid.pow 2)).neg
        have hpow_eq : (fun y : E ↦ -((c / 4) * ‖y - xk‖ ^ 4)) =
            fun y : E ↦ -((c / 4) * ⟪y - xk, y - xk⟫_ℝ ^ 2) := by
          funext y; rw [real_inner_self_eq_norm_sq]; ring
        rw [hpow_eq]
        exact hpow.of_le (WithTop.coe_le_coe.mpr le_top)
      have hhasGrad : ∀ x : E,
          HasGradientAt (fun y ↦ (c / 4) * ‖y - yk‖ ^ 4)
            ((c * ‖x - yk‖ ^ 2) • (x - yk)) x := fun x ↦ by
        refine hasGradientAt_iff_hasFDerivAt.mpr ?_
        have hsq : HasFDerivAt (fun y : E ↦ ⟪y - yk, y - yk⟫_ℝ)
            ((2 : ℝ) • innerSL ℝ (x - yk)) x := by
          have hd : HasFDerivAt (fun y : E ↦ y - yk) (ContinuousLinearMap.id ℝ E) x :=
            (hasFDerivAt_id x).sub_const yk
          refine (hd.inner ℝ hd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply,
            innerSL_apply_apply, smul_eq_mul]
          rw [real_inner_comm v (x - yk)]; ring
        have hpow := (hsq.pow 2).const_mul (c / 4)
        have hfun : (fun y : E ↦ (c / 4) * ‖y - yk‖ ^ 4) =
            fun y ↦ (c / 4) * ⟪y - yk, y - yk⟫_ℝ ^ 2 := by
          funext y; rw [real_inner_self_eq_norm_sq]; ring
        rw [hfun]
        refine hpow.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one,
          innerSL_apply_apply, real_inner_self_eq_norm_sq]
        rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
        ring
      have hhasNegGrad : ∀ x : E,
          HasGradientAt (fun y ↦ -((c / 4) * ‖y - yk‖ ^ 4))
            (-((c * ‖x - yk‖ ^ 2) • (x - yk))) x := fun x ↦ by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.mp (hhasGrad x)).neg
      have hgrad_all : ∀ x : E,
          ∇ (fun y ↦ (c / 4) * ‖y - yk‖ ^ 4) x =
            (c * ‖x - yk‖ ^ 2) • (x - yk) := fun x ↦ (hhasGrad x).gradient
      have hgrad1 : ∇ (fun x ↦ (c / 4) * ‖x - yk‖ ^ 4) xk = 0 := by
        rw [hgrad_all, heq, sub_self, smul_zero]
      have hgrad2 : ∇ (fun y ↦ -(c / 4) * ‖xk - y‖ ^ 4) yk = 0 := by
        have h1 : (fun y ↦ -(c / 4) * ‖xk - y‖ ^ 4) = fun y ↦ -((c / 4) * ‖y - yk‖ ^ 4) := by
          funext y; rw [heq, norm_sub_rev]; ring
        rw [h1, (hhasNegGrad yk).gradient, sub_self, smul_zero, neg_zero]
      have hfd0 : HasFDerivAt (fun x : E ↦ (c * ‖x - yk‖ ^ 2) • (x - yk))
          (0 : E →L[ℝ] E) yk := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
        have hr : 0 < (ε / c) ^ (1 / 2 : ℝ) := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with d hd
        rw [mem_ball, dist_zero_right] at hd
        simp only [add_sub_cancel_left, sub_self, smul_zero, sub_zero,
          zero_apply, norm_smul, Real.norm_of_nonneg (mul_nonneg hc.le (sq_nonneg _))]
        have hsq : ‖d‖ ^ 2 ≤ ε / c := by
          calc ‖d‖ ^ 2 ≤ ((ε / c) ^ (1 / 2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hd.le 2
            _ = ε / c := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
        calc c * ‖d‖ ^ 2 * ‖d‖ ≤ c * (ε / c) * ‖d‖ := by gcongr
          _ = ε * ‖d‖ := by field_simp [hc.ne']
      have hhess1 : TauCeti.hessianOperator (fun x ↦ (c / 4) * ‖x - yk‖ ^ 4) xk = 0 := by
        rw [← TauCeti.fderiv_gradient, show ∇ (fun x ↦ (c / 4) * ‖x - yk‖ ^ 4) =
          fun x ↦ (c * ‖x - yk‖ ^ 2) • (x - yk) from funext hgrad_all, heq, hfd0.fderiv]
      have hhess2 : TauCeti.hessianOperator (fun y ↦ -(c / 4) * ‖xk - y‖ ^ 4) yk = 0 := by
        have h1 : (fun y ↦ -(c / 4) * ‖xk - y‖ ^ 4) = fun y ↦ -((c / 4) * ‖y - yk‖ ^ 4) := by
          funext y; rw [heq, norm_sub_rev]; ring
        rw [h1, ← TauCeti.fderiv_gradient,
          show ∇ (fun y ↦ -((c / 4) * ‖y - yk‖ ^ 4)) =
            -fun y ↦ (c * ‖y - yk‖ ^ 2) • (y - yk) from
              funext fun y ↦ (hhasNegGrad y).gradient,
          fderiv_neg, hfd0.fderiv, neg_zero]
      have hsub_res := ((isNormalizedPLaplaceViscositySubsolution_iff_localMax hU).mp hv₁_sub).2
        xk hxkU _ (hcd1.contDiffOn) hsub_max
      have hsup_res := ((isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hU).mp hv₂_sup).2
        yk hykU _ (hcd2.contDiffOn) hsup_min
      rw [hgrad1, hhess1] at hsub_res
      rw [hgrad2, hhess2] at hsup_res
      have hlow0 : negNormalizedPLaplaceLower (p xk) (0 : E) 0 = 0 := by
        rcases le_or_gt 2 (p xk) with hp2 | hp2
        · rw [negNormalizedPLaplaceLower_zero_of_two_le hp2, TauCeti.PDE.symmMaxEigenvalue_zero]
          simp
        · rw [negNormalizedPLaplaceLower_zero_of_lt_two hp2, TauCeti.PDE.symmMinEigenvalue_zero]
          simp
      have hup0 : negNormalizedPLaplaceUpper (p yk) (0 : E) 0 = 0 := by
        rcases le_or_gt 2 (p yk) with hp2 | hp2
        · rw [negNormalizedPLaplaceUpper_zero_of_two_le hp2, TauCeti.PDE.symmMinEigenvalue_zero]
          simp
        · rw [negNormalizedPLaplaceUpper_zero_of_lt_two hp2, TauCeti.PDE.symmMaxEigenvalue_zero]
          simp
      rw [hlow0] at hsub_res
      rw [hup0] at hsup_res
      change v₁ xk - v₂ yk ≤ h xk - h yk + C_err * (c * ‖xk - yk‖ ^ 4)
      rw [heq] at hsub_res ⊢
      simp only [sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero]
      linarith
    · obtain ⟨hφ_cd, hgrad_φ, hhess_φ⟩ := quartic_diff_grad_and_hessian hc
      let φ₂ : E2 → ℝ := fun z ↦ (c / 4) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 4
      let z_k : E2 := WithLp.toLp 2 (xk, yk)
      obtain ⟨hκ, hA_bound⟩ := hhess_φ z_k heq
      have hmax_loc : IsLocalMaxOn
          (fun z : E2 ↦ v₁ (WithLp.ofLp z).1 + (-v₂) (WithLp.ofLp z).2 - φ₂ z)
          {z : E2 | (WithLp.ofLp z).1 ∈ U ∧ (WithLp.ofLp z).2 ∈ U} z_k := by
        refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
        have hcmp := hzs_max (φ k) ((WithLp.ofLp z).1, (WithLp.ofLp z).2)
          ⟨subset_closure hz.1, subset_closure hz.2⟩
        simp only [φ₂, Pi.neg_apply] at hcmp ⊢
        linarith
      obtain ⟨X, Y', _, _, hX_cl, hY'_cl, _, hhi⟩ :=
        Viscosity.crandallIshii_two_usc hU hU hxkU hykU
          (hv₁_cont.mono subset_closure).upperSemicontinuousOn
          (hv₂_cont.mono subset_closure).neg.upperSemicontinuousOn
          (hφ_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hmax_loc hκ
      let q_k : E := (c * ‖xk - yk‖ ^ 2) • (xk - yk)
      have hq_ne : q_k ≠ 0 :=
        smul_ne_zero (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)))).ne'
          (sub_ne_zero.mpr heq)
      have hgrad_k := hgrad_φ z_k
      simp only [z_k] at hgrad_k
      rw [hgrad_k, WithLp.ofLp_toLp] at hX_cl hY'_cl
      let Y := -Y'
      have hY_cl : (q_k, Y) ∈ TauCeti.PDE.closedLowerSemijet U v₂ yk := by
        rw [TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet]
        simpa [Y, q_k] using hY'_cl
      have hsub_ineq := regNormalizedPLaplaceOp_le_of_mem_closedUpperSemijet hU hp_cont hh
        hv₁_sub hxkU hq_ne hX_cl
      have hsup_ineq := le_regNormalizedPLaplaceOp_of_mem_closedLowerSemijet hU hp_cont hh
        hv₂_sup hykU hq_ne hY_cl
      have hXY : ∀ ξ η : E,
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ (21 * c * ‖xk - yk‖ ^ 2) * ‖ξ - η‖ ^ 2 := by
        intro ξ η
        have h1 := hhi ξ η
        have hY_inner : ⟪Y' η, η⟫_ℝ = -⟪Y η, η⟫_ℝ := by simp [Y, inner_neg_left]
        rw [hY_inner] at h1
        have h2 := hA_bound ξ η
        simp only [z_k] at h2
        linarith
      have hdiff_op := neg_regNormalizedPLaplaceOp_sub_le_of_coupled_le hn hq_ne ht_minus
        (hp_bnd xk hxkU).1 (hp_bnd yk hykU).1 (by positivity) hXY
      have hlip_p : (p xk - p yk) ^ 2 ≤ (Lp : ℝ) ^ 2 * ‖xk - yk‖ ^ 2 := by
        have hdist := hp_lip.dist_le_mul xk hxkU yk hykU
        rw [Real.dist_eq, dist_eq_norm] at hdist
        calc (p xk - p yk) ^ 2 = |p xk - p yk| ^ 2 := (sq_abs _).symm
          _ ≤ ((Lp : ℝ) * ‖xk - yk‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist 2
          _ = (Lp : ℝ) ^ 2 * ‖xk - yk‖ ^ 2 := by ring
      have hdiv_le : (p xk - p yk) ^ 2 / (4 * (t_minus - 1)) ≤
          ((Lp : ℝ) ^ 2 / (4 * (t_minus - 1))) * ‖xk - yk‖ ^ 2 := by
        have ht0 : 0 < 4 * (t_minus - 1) := by linarith
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hlip_p ht0.le
      have hbound_op : regNormalizedPLaplaceOp (p yk) 0 q_k Y -
          regNormalizedPLaplaceOp (p xk) 0 q_k X ≤
          C_err * (c * ‖xk - yk‖ ^ 4) := by
        refine hdiff_op.trans ?_
        calc (21 * c * ‖xk - yk‖ ^ 2) * ((p xk - p yk) ^ 2 / (4 * (t_minus - 1)))
            ≤ (21 * c * ‖xk - yk‖ ^ 2) * (((Lp : ℝ) ^ 2 / (4 * (t_minus - 1))) * ‖xk - yk‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv_le (by positivity)
          _ = C_err * (c * ‖xk - yk‖ ^ 4) := by dsimp [C_err]; ring
      linarith
  have hh_lim1 : Tendsto (fun k ↦ h (zs (φ k)).1) atTop (𝓝 (h xHat)) :=
    ((hh xHat hxHat_U).continuousAt (hU.mem_nhds hxHat_U)).tendsto.comp hx_lim
  have hh_lim2 : Tendsto (fun k ↦ h (zs (φ k)).2) atTop (𝓝 (h xHat)) :=
    ((hh xHat hxHat_U).continuousAt (hU.mem_nhds hxHat_U)).tendsto.comp hy_lim
  have hrhs_lim : Tendsto
      (fun k ↦ h (zs (φ k)).1 - h (zs (φ k)).2 +
        C_err * (((φ k : ℝ) + 1) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4))
      atTop (𝓝 0) := by
    have hc4 : Tendsto (fun k ↦ ((φ k : ℝ) + 1) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4)
        atTop (𝓝 0) := by
      have hmul4 : (fun k ↦ ((φ k : ℝ) + 1) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4) =
          fun k ↦ 4 * ((((φ k : ℝ) + 1) / 4) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4) := by
        funext k; ring
      rw [hmul4]
      simpa using hpen_lim.const_mul 4
    simpa only [sub_self, mul_zero, add_zero] using (hh_lim1.sub hh_lim2).add (hc4.const_mul C_err)
  have hM_le_sub : ∀ᶠ k in atTop,
      M ≤ h (zs (φ k)).1 - h (zs (φ k)).2 +
        C_err * (((φ k : ℝ) + 1) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4) := by
    filter_upwards [eventually_ge_atTop N] with k hkN
    have hnn : 0 ≤ (((φ k : ℝ) + 1) / 4) * ‖(zs (φ k)).1 - (zs (φ k)).2‖ ^ 4 := by positivity
    linarith [hM_le (φ k), hmain_bound k hkN]
  have hM_nonpos : M ≤ 0 := ge_of_tendsto hrhs_lim hM_le_sub
  linarith

/-- Sharpness of `Bornology.IsBounded U` in `siltakoski_normalizedPLaplace_comparison`: on the
unbounded domain $U = \mathbb{R}^2$ (where $\partial U = \emptyset$ makes boundary inequality
vacuous), $v_1(x) = e^{x_0}$ and $v_2(x) = 0$ are both smooth viscosity solutions to
$-\Delta^N_2 v = 0 - v$ satisfying $v_1 \le v_2$ on $\partial \mathbb{R}^2$, yet
$v_1(0) > v_2(0)$. -/
theorem not_comparison_on_univ_without_bounded :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let v₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0)
    let v₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    IsNormalizedPLaplaceViscositySolution U p (fun x ↦ -v₁ x) v₁ ∧
      IsNormalizedPLaplaceViscositySolution U p (fun x ↦ -v₂ x) v₂ ∧
      (∀ z ∈ frontier U, v₁ z ≤ v₂ z) ∧
      v₂ 0 < v₁ 0 := by
  intro U p v₁ v₂
  have hcoord0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    change ContDiff ℝ ∞ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))
    exact ContinuousLinearMap.contDiff _
  have hv₁_cd : ContDiff ℝ ∞ v₁ := hcoord0.exp
  have hgrad₁ : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ v₁ x = Real.exp (x 0) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ by
      have hp0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hpr := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
        refine hpr.congr_fderiv ?_
        ext w
        simp [EuclideanSpace.inner_single_left]
      have hexp : HasDerivAt Real.exp (Real.exp (x 0)) (x 0) := Real.hasDerivAt_exp (x 0)
      exact (HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        hexp hp0).gradient
  have hhess₁_eval : ∀ x w : EuclideanSpace ℝ (Fin 2),
      TauCeti.hessianOperator v₁ x w =
        (Real.exp (x 0) * w 0) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := fun x w ↦ by
    rw [← TauCeti.fderiv_gradient, show ∇ v₁ = fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (y 0) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) from
        funext hgrad₁]
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (y 0))
        ((Real.exp (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x := by
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      change HasFDerivAt (Real.exp ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) _ x
      exact (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x hproj
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (y 0) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
        (((Real.exp (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).smulRight
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) x :=
      hexp.smul_const (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    rw [hd.fderiv]
    simp [ContinuousLinearMap.smulRight_apply]
  have htr₁ : ∀ x : EuclideanSpace ℝ (Fin 2),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.hessianOperator v₁ x).toLinearMap = v₁ x := fun x ↦ by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp only [b, EuclideanSpace.basisFun_apply]
    rw [Fin.sum_univ_two, hhess₁_eval x (EuclideanSpace.single 0 1),
      hhess₁_eval x (EuclideanSpace.single 1 1)]
    simp [v₁, EuclideanSpace.inner_single_left]
  have hv₁_sol : IsNormalizedPLaplaceViscositySolution U p (fun x ↦ -v₁ x) v₁ := by
    refine isNormalizedPLaplaceViscositySolution_of_contDiffOn isOpen_univ
      (fun _ _ ↦ by norm_num) (hv₁_cd.of_le (by simp)).contDiffOn fun x _ ↦ ?_
    have hq : ∇ v₁ x ≠ 0 := by
      rw [hgrad₁]
      exact smul_ne_zero (Real.exp_pos _).ne' (by simp [EuclideanSpace.single])
    rw [negNormalizedPLaplaceUpper_of_ne_zero _ hq, negNormalizedPLaplaceLower_of_ne_zero _ hq,
      regNormalizedPLaplaceOp_def, htr₁ x]
    simp [p, v₁]
  have hv₂_sol : IsNormalizedPLaplaceViscositySolution U p (fun x ↦ -v₂ x) v₂ := by
    refine isNormalizedPLaplaceViscositySolution_of_contDiffOn isOpen_univ
      (fun _ _ ↦ by norm_num) (contDiff_const.contDiffOn) fun x _ ↦ ?_
    have hgrad₂_all : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ v₂ y = 0 := fun y ↦ by
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hasFDerivAt_const (0 : ℝ) y
    have hgrad₂ : ∇ v₂ x = 0 := hgrad₂_all x
    have hhess₂ : TauCeti.hessianOperator v₂ x = 0 := by
      rw [← TauCeti.fderiv_gradient, show ∇ v₂ = 0 from funext hgrad₂_all]
      simp
    rw [hgrad₂, hhess₂, negNormalizedPLaplaceUpper_zero_of_two_le (by norm_num),
      negNormalizedPLaplaceLower_zero_of_two_le (by norm_num)]
    simp [p, v₂]
  refine ⟨hv₁_sol, hv₂_sol, fun z hz ↦ ?_, by simp [v₁, v₂]⟩
  simp [U] at hz

/-- Uniqueness corollary for two continuous-up-to-boundary viscosity solutions of
$-\Delta^N_{p(\cdot)} v + v = h$ on a bounded open set $U \subset \mathbb{R}^n$ ($n \ge 2$)
sharing the same values on $\partial U$. -/
theorem siltakoski_normalizedPLaplace_eq_of_eqOn_frontier {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {p h v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ} {t_minus t_plus : ℝ} {Lp : ℝ≥0}
    (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp_bnd : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hp_lip : LipschitzOnWith Lp p U)
    (hh : ContinuousOn h U)
    (hv₁_cont : ContinuousOn v₁ (closure U)) (hv₂_cont : ContinuousOn v₂ (closure U))
    (hv₁_sol : IsNormalizedPLaplaceViscositySolution U p (fun x ↦ h x - v₁ x) v₁)
    (hv₂_sol : IsNormalizedPLaplaceViscositySolution U p (fun x ↦ h x - v₂ x) v₂)
    (hbdry : Set.EqOn v₁ v₂ (frontier U)) :
    Set.EqOn v₁ v₂ U := by
  obtain ⟨_, hv₁_sup, hv₁_sub⟩ := isNormalizedPLaplaceViscositySolution_iff.mp hv₁_sol
  obtain ⟨_, hv₂_sup, hv₂_sub⟩ := isNormalizedPLaplaceViscositySolution_iff.mp hv₂_sol
  have hle : ∀ x ∈ U, v₁ x ≤ v₂ x :=
    siltakoski_normalizedPLaplace_comparison hn hU hU_bdd ht_minus ht_plus hp_bnd hp_lip hh
      hv₁_cont hv₂_cont hv₁_sub hv₂_sup fun z hz ↦ (hbdry hz).le
  have hge : ∀ x ∈ U, v₂ x ≤ v₁ x :=
    siltakoski_normalizedPLaplace_comparison hn hU hU_bdd ht_minus ht_plus hp_bnd hp_lip hh
      hv₂_cont hv₁_cont hv₂_sub hv₁_sup fun z hz ↦ (hbdry hz).symm.le
  intro x hx
  exact le_antisymm (hle x hx) (hge x hx)

end ComparisonPillar

/-! ### Section 4: Uniform $C^{1,\alpha}$ Gradient Regularity Pillar and Source-Bound Sharpness -/

section HolderGradientPillar

/-- Uniform interior $L^\infty$ and $C^{0,\alpha}$ gradient estimate (independent of
$\varepsilon \in (0, 1]$ and ball center $z \in \mathbb{R}^n$) for classical solutions to the
regularized normalized $p(\cdot)$-Laplace equation
$-\Delta v - (p(x) - 2)\frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$ on
$B(z, R)$ with $n \ge 2$, $1 < t_- \le p \le t_+$, $L_p$-Lipschitz $p$, and bounded $g, v$.

Cited from J. Siltakoski, *Hölder gradient regularity for the inhomogeneous normalized
$p(x)$-Laplace equation*, J. Math. Anal. Appl. 513 (2022), no. 1, Paper 126187, Theorem 1.1 and
Section 3. -/
megatheorem siltakoski_regNormalizedPLaplace_holder_grad {n : ℕ} (hn : 2 ≤ n)
    {t_minus t_plus : ℝ} (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (Lp : ℝ≥0) {Mg Mv r R : ℝ} (hMg : 0 ≤ Mg) (hMv : 0 ≤ Mv)
    (hr : 0 < r) (hrR : r < R) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
        (p g v : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ε → ε ≤ 1 →
        (∀ x ∈ Metric.ball z R, t_minus ≤ p x ∧ p x ≤ t_plus) →
        LipschitzOnWith Lp p (Metric.ball z R) →
        (∀ x ∈ Metric.ball z R, |g x| ≤ Mg) →
        (∀ x ∈ Metric.ball z R, |v x| ≤ Mv) →
        IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g ε v →
        (∀ x ∈ Metric.ball z r, ‖∇ v x‖ ≤ C) ∧
          HolderOnWith C.toNNReal α (∇ v) (Metric.ball z r)

/-- Sharpness of the source bound `∀ x ∈ ball z R, |g x| ≤ Mg` in
`siltakoski_regNormalizedPLaplace_holder_grad`: dropping the $L^\infty$ bound on $g$ permits
solutions $v_k(x) = \sin(k x_0)/\sqrt{k}$ on $B(0, 2) \subset \mathbb{R}^2$ ($p \equiv 2$,
$\varepsilon = 1$) satisfying $|v_k| \le 1$ globally while
$\|\nabla v_k(0)\| = \sqrt{k} \to \infty$. -/
theorem not_uniform_grad_bound_without_rhs_bound :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (g v : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, |v x| ≤ 1) →
        IsClassicalRegNormalizedPLaplaceSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
          (fun _ ↦ 2) g 1 v →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖∇ v x‖ ≤ C := by
  rintro ⟨C, _hC, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2)
  have hk_pos : (0 : ℝ) < k := by
    have : 0 ≤ C ^ 2 := sq_nonneg C
    linarith
  have hk_nat_pos : 0 < k := Nat.cast_pos.mp hk_pos
  let rk : ℝ := Real.sqrt k
  have hrk_pos : 0 < rk := Real.sqrt_pos.mpr hk_pos
  have hrk_sq : rk ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sin ((k : ℝ) * x 0) / rk
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (((k : ℝ) ^ 2 + 1) : ℝ) * v x
  have hcoord0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (k : ℝ) * x 0) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (k : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x)
    exact contDiff_const.mul (ContinuousLinearMap.contDiff _)
  have hv_cd : ContDiff ℝ ∞ v := ((Real.contDiff_sin.comp hcoord0).div_const rk)
  have hv_bnd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, |v x| ≤ 1 := fun x _ ↦ by
    dsimp [v]
    rw [abs_div, abs_of_pos hrk_pos]
    have h1 : 1 ≤ rk := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_nat_pos
      simpa [rk] using Real.sqrt_le_sqrt hk1
    exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans h1) hrk_pos.le
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ v x = (rk * Real.cos ((k : ℝ) * x 0)) •
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := fun x ↦ by
    have hlin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (k : ℝ) * y 0)
        ((k : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hpr := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
        (x := x)).const_mul (k : ℝ)
      refine hpr.congr_fderiv ?_
      ext w
      simp [EuclideanSpace.inner_single_left]
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t / rk) (Real.cos ((k : ℝ) * x 0) / rk)
        ((k : ℝ) * x 0) := (Real.hasDerivAt_sin ((k : ℝ) * x 0)).div_const rk
    have hcomp : HasGradientAt v ((Real.cos ((k : ℝ) * x 0) / rk) •
        ((k : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) x := by
      change HasGradientAt
        ((fun t : ℝ ↦ Real.sin t / rk) ∘ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (k : ℝ) * y 0)) _ x
      exact HasDerivAt.comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ (k : ℝ) * y 0) hsin hlin
    rw [hcomp.gradient, smul_smul]
    congr 1
    rw [← hrk_sq]
    field_simp [hrk_pos.ne']
  have hhess_eval : ∀ x w : EuclideanSpace ℝ (Fin 2),
      TauCeti.hessianOperator v x w =
        (-(k : ℝ) * rk * Real.sin ((k : ℝ) * x 0) * w 0) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) :=
    fun x w ↦ by
      rw [← TauCeti.fderiv_gradient, show ∇ v = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (rk * Real.cos ((k : ℝ) * y 0)) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) from funext hgrad]
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (k : ℝ) * y 0)
          ((k : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)).const_mul (k : ℝ)
      have hcos : HasDerivAt (fun t : ℝ ↦ rk * Real.cos t) (-rk * Real.sin ((k : ℝ) * x 0))
          ((k : ℝ) * x 0) := by
        simpa [neg_mul] using (Real.hasDerivAt_cos ((k : ℝ) * x 0)).const_mul rk
      have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ rk * Real.cos ((k : ℝ) * y 0))
          ((-rk * Real.sin ((k : ℝ) * x 0)) •
            ((k : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x := by
        change HasFDerivAt
          ((fun t : ℝ ↦ rk * Real.cos t) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ (k : ℝ) * y 0) _ x
        exact hcos.comp_hasFDerivAt x hlin
      have hd : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ (rk * Real.cos ((k : ℝ) * y 0)) •
            (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
          (((-rk * Real.sin ((k : ℝ) * x 0)) • ((k : ℝ) •
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).smulRight
            (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) x :=
        hcomp.smul_const (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      congr 1
      change (-rk * Real.sin ((k : ℝ) * x 0)) * ((k : ℝ) * w 0) = _
      ring
  have htr : ∀ x : EuclideanSpace ℝ (Fin 2),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.hessianOperator v x).toLinearMap =
        -(k : ℝ) ^ 2 * v x := fun x ↦ by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp only [b, EuclideanSpace.basisFun_apply]
    have hterm0 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        TauCeti.hessianOperator v x (EuclideanSpace.single 0 1)⟫_ℝ =
        -(k : ℝ) * rk * Real.sin ((k : ℝ) * x 0) := by
      rw [hhess_eval x (EuclideanSpace.single 0 1)]
      simp [EuclideanSpace.inner_single_left]
    have hterm1 : ⟪(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        TauCeti.hessianOperator v x (EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
      rw [hhess_eval x (EuclideanSpace.single 1 1)]
      simp
    rw [Fin.sum_univ_two, hterm0, hterm1, add_zero]
    dsimp only [v]
    rw [← hrk_sq]
    field_simp [hrk_pos.ne']
  have hsol : IsClassicalRegNormalizedPLaplaceSolution
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) (fun _ ↦ 2) g 1 v := by
    refine isClassicalRegNormalizedPLaplaceSolution_iff.mpr
      ⟨(hv_cd.of_le (by simp)).contDiffOn, fun x _ ↦ ?_⟩
    rw [regNormalizedPLaplaceOp_def, htr x]
    simp [g]
    ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hgrad0 := hbound g v hv_bnd hsol 0 h0_mem
  have hnorm0 : ‖∇ v 0‖ = rk := by
    rw [hgrad 0]
    simp [norm_smul, Real.norm_of_nonneg hrk_pos.le]
  rw [hnorm0] at hgrad0
  have hlt : C < rk := (Real.lt_sqrt_of_sq_lt hk)
  linarith

end HolderGradientPillar

end PaperLib.NormalizedPLaplace
