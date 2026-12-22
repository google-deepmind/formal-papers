module

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counter-Propagating Linear Hyperbolic System, Riemann Fan, and Viscous Solutions

Theory (under standard Lean axioms) of the $2 \times 2$ counter-propagating diagonal linear
hyperbolic system
$\partial_t u + \partial_x F(u) = 0$ with $F(u_0, u_1) = (-u_0, u_1)$ and characteristic speeds
$\lambda_0 = -1 < \lambda_1 = 1$, finitely-jumped piecewise-constant initial profiles, self-similar
two-wave Lax Riemann fans, and classical parabolic viscosity approximations.

## Main declarations

- `counterPropFlux`, `counterPropEigval`, `counterPropEigvec`, `counterPropCoord`,
  `counterPropFlow`: explicit $2 \times 2$ counter-propagating flux, eigenframe, coordinate
  projections, and characteristic semigroup.
- `isStrictlyHyperbolicOn_counterProp`, `hasLaxDichotomyOn_counterProp`,
  `entropy_eq_of_counterProp`, `entropyFlux_eq_of_counterProp`,
  `isLaxConvexEntropyPairOn_counterProp`: strict hyperbolicity, linear degeneracy, and complete
  coordinate separation of entropy--entropy flux pairs.
- `counterPropFlow_zero`, `counterPropFlow_add`, `counterPropFlow_spatialShift`,
  `distributionalTV_counterPropCoord_counterPropFlow`, `distributionalTV_counterPropFlow_le`,
  `eLpNorm_counterPropFlow_sub_one_le`, `eLpNorm_counterPropFlow_sub_spacetime_le`,
  `eLpNorm_counterPropFlow_sub_cone_le`, `counterPropFlow_ae_eq_on_cone`: semigroup,
  translation equivariance, $\mathrm{BV}$ stability, space-time $L^1$-Lipschitz stability,
  characteristic cone contraction, and finite speed of propagation.
- `isWeakConservationSolutionOn_counterPropFlow`, `satisfiesLaxEntropyIneqOn_counterPropFlow`:
  distributional weak conservation and Lax entropy admissibility for all $L^\infty$ initial data.
- `IsPiecewiseConstantWithFiniteJumps`, `riemannStepOrigin`, `counterPropStepProfile`:
  finitely-jumped piecewise-constant profiles, local jump characterization, step witnesses, and
  linear non-example.
- `counterPropRiemannFan`, `isWeakConservationSolutionOn_counterPropRiemannFan`,
  `satisfiesLaxEntropyIneqOn_counterPropRiemannFan`,
  `counterPropFlow_ae_eq_riemannFan_of_isPiecewiseConstantWithFiniteJumps`: self-similar two-wave
  Riemann solver and short-time local coincidence for piecewise-constant initial data.
- `IsViscousConservationSolutionOn`, `counterPropViscousExp`,
  `isViscousConservationSolutionOn_counterPropViscousExp`,
  `exists_isViscousConservationSolutionOn`, `exists_not_isViscousConservationSolutionOn`:
  classical parabolic viscosity conservation solutions and positive/negative witnesses.
-/

@[expose] public section

open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace MeasureTheory

/-! ### Section 1: The $2 \times 2$ Counter-Propagating Linear Hyperbolic System -/

section CounterPropSystem

/-- Counter-propagating $2 \times 2$ diagonal linear hyperbolic flux
$F(u_0, u_1) = (-u_0, u_1)$ with characteristic speeds $-1 < 1$. -/
noncomputable def counterPropFlux (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-u 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional equation for `counterPropFlux`. -/
lemma counterPropFlux_def :
    counterPropFlux = fun u ↦
      (-u 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- Zeroth coordinate of `counterPropFlux u` equals $-u_0$. -/
@[simp, grind =]
lemma counterPropFlux_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    counterPropFlux u 0 = -u 0 := by simp [counterPropFlux]

/-- First coordinate of `counterPropFlux u` equals $u_1$. -/
@[simp, grind =]
lemma counterPropFlux_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    counterPropFlux u 1 = u 1 := by simp [counterPropFlux]

/-- `counterPropFlux` maps the zero state to zero. -/
@[simp]
lemma counterPropFlux_zero : counterPropFlux 0 = 0 := by ext i; fin_cases i <;> simp

/-- Characteristic wave speeds $\lambda_0 = -1$ and $\lambda_1 = 1$ of `counterPropFlux`. -/
def counterPropEigval (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then -1 else 1

/-- Definitional equation for `counterPropEigval`. -/
lemma counterPropEigval_def :
    counterPropEigval = fun i _ ↦ if i = 0 then (-1 : ℝ) else 1 := rfl

/-- Pointwise evaluation of `counterPropEigval`. -/
@[simp, grind =]
lemma counterPropEigval_apply (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    counterPropEigval i u = if i = 0 then -1 else 1 := rfl

/-- Standard orthonormal characteristic eigenvector fields $r_i(u) = l_i(u) = e_i$ of
`counterPropFlux`. -/
noncomputable def counterPropEigvec (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional equation for `counterPropEigvec`. -/
lemma counterPropEigvec_def :
    counterPropEigvec = fun i _ ↦ EuclideanSpace.single i (1 : ℝ) := rfl

/-- Pointwise evaluation of `counterPropEigvec` as the $i$-th standard basis vector. -/
@[simp, grind =]
lemma counterPropEigvec_apply (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    counterPropEigvec i u = EuclideanSpace.single i (1 : ℝ) := rfl

/-- Fréchet derivative of `counterPropFlux` at any state $u \in \mathbb{R}^2$. -/
theorem hasFDerivAt_counterPropFlux (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt counterPropFlux
      ((-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u := by
  rw [counterPropFlux_def]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg.smul_const _).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const _)

/-- The Fréchet derivative of `counterPropFlux` at any state acts as `counterPropFlux`. -/
@[simp]
lemma fderiv_counterPropFlux_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ counterPropFlux u v = counterPropFlux v := by
  rw [(hasFDerivAt_counterPropFlux u).fderiv]; ext i; fin_cases i <;> simp

/-- The $2 \times 2$ counter-propagating system is strictly hyperbolic on $\mathbb{R}^2$. -/
theorem isStrictlyHyperbolicOn_counterProp :
    IsStrictlyHyperbolicOn Set.univ counterPropFlux
      counterPropEigval counterPropEigvec counterPropEigvec := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (3 : ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (3 : ℕ∞))
  refine ⟨isOpen_univ, ((hp0.neg.smul contDiff_const).add (hp1.smul contDiff_const)).contDiffOn,
    fun i ↦ by fin_cases i <;> exact contDiffOn_const,
    fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
    fun _ _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun u _ i ↦ by
      rw [fderiv_counterPropFlux_apply]; fin_cases i <;> ext k <;> fin_cases k <;> simp,
    fun u _ i w ↦ by
      rw [fderiv_counterPropFlux_apply]; fin_cases i <;> simp [EuclideanSpace.inner_single_left],
    fun _ _ _ ↦ by simp,
    fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]⟩

/-- Both characteristic families of `counterPropFlux` are linearly degenerate on $\mathbb{R}^2$. -/
theorem isLinearlyDegenerateOn_counterProp (i : Fin 2) :
    IsLinearlyDegenerateOn Set.univ counterPropEigval counterPropEigvec i := fun _ _ ↦ by
  fin_cases i <;> simp [show counterPropEigval 0 = fun _ ↦ (-1 : ℝ) from rfl,
    show counterPropEigval 1 = fun _ ↦ (1 : ℝ) from rfl]

/-- The $2 \times 2$ counter-propagating system satisfies the Lax characteristic dichotomy. -/
theorem hasLaxDichotomyOn_counterProp :
    HasLaxDichotomyOn Set.univ counterPropEigval counterPropEigvec :=
  fun i ↦ Or.inr (isLinearlyDegenerateOn_counterProp i)

private lemma counterProp_q_sub_mul_eta_eq {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsSystemEntropyPairOn Set.univ counterPropFlux η q)
    (u₀ v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (hv : counterPropFlux v = c • v) (s : ℝ) :
    q (u₀ + s • v) - c * η (u₀ + s • v) = q u₀ - c * η u₀ := by
  have hdf : ∀ r, HasDerivAt (fun r ↦ q (u₀ + r • v) - c * η (u₀ + r • v)) 0 r := fun r ↦ by
    have hp : HasDerivAt (fun r : ℝ ↦ u₀ + r • v) v r := by
      simpa using ((hasDerivAt_id r).smul_const v).const_add u₀
    have hm : u₀ + r • v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := trivial
    refine (((hηq.differentiableAt_entropyFlux hm).hasFDerivAt.comp_hasDerivAt r hp).sub
      (((hηq.differentiableAt_entropy hm).hasFDerivAt.comp_hasDerivAt r hp).const_mul
        c)).congr_deriv ?_
    rw [hηq.fderiv_entropyFlux_eq hm v, fderiv_counterPropFlux_apply, hv,
      ContinuousLinearMap.map_smul, smul_eq_mul, sub_self]
  simpa using is_const_of_deriv_eq_zero (fun r ↦ (hdf r).differentiableAt)
    (fun r ↦ (hdf r).deriv) s 0

/-- For any entropy pair $(\eta, q)$ compatible with `counterPropFlux`, $q + \eta$ is constant
along lines parallel to $e_0$. -/
theorem counterProp_q_add_eta {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsSystemEntropyPairOn Set.univ counterPropFlux η q) (b a : ℝ) :
    q (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) +
        η (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) =
      q (b • EuclideanSpace.single 1 1) + η (b • EuclideanSpace.single 1 1) := by
  have h := counterProp_q_sub_mul_eta_eq hηq (b • EuclideanSpace.single 1 1)
    (EuclideanSpace.single 0 1) (-1) (by ext i; fin_cases i <;> simp) a
  rw [add_comm (b • _)] at h; linarith

/-- For any entropy pair $(\eta, q)$ compatible with `counterPropFlux`, $q - \eta$ is constant
along lines parallel to $e_1$. -/
theorem counterProp_q_sub_eta {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsSystemEntropyPairOn Set.univ counterPropFlux η q) (a b : ℝ) :
    q (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) -
        η (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) =
      q (a • EuclideanSpace.single 0 1) - η (a • EuclideanSpace.single 0 1) := by
  simpa using counterProp_q_sub_mul_eta_eq hηq (a • EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) 1 (by ext i; fin_cases i <;> simp) b

private lemma counterProp_entropy_flux_decomp {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsSystemEntropyPairOn Set.univ counterPropFlux η q) (u : EuclideanSpace ℝ (Fin 2)) :
    (η u = η (u 0 • EuclideanSpace.single 0 1) + η (u 1 • EuclideanSpace.single 1 1) - η 0) ∧
      (q u = -η (u 0 • EuclideanSpace.single 0 1) + η (u 1 • EuclideanSpace.single 1 1) + q 0) := by
  have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have eq1 := counterProp_q_add_eta hηq (u 1) (u 0)
  have eq2 := counterProp_q_sub_eta hηq (u 0) (u 1)
  have eq10 := counterProp_q_add_eta hηq 0 (u 0)
  have eq20 := counterProp_q_sub_eta hηq 0 (u 1)
  simp only [zero_smul, add_zero, zero_add] at eq10 eq20
  rw [← hu] at eq1 eq2; constructor <;> linarith

/-- Coordinate-separable decomposition of any entropy $\eta$ compatible with `counterPropFlux`. -/
theorem entropy_eq_of_counterProp {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsSystemEntropyPairOn Set.univ counterPropFlux η q) (u : EuclideanSpace ℝ (Fin 2)) :
    η u = η (u 0 • EuclideanSpace.single 0 1) + η (u 1 • EuclideanSpace.single 1 1) - η 0 :=
  (counterProp_entropy_flux_decomp hηq u).1

/-- Coordinate-separable decomposition of any entropy flux $q$ compatible with
`counterPropFlux`. -/
theorem entropyFlux_eq_of_counterProp {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsSystemEntropyPairOn Set.univ counterPropFlux η q) (u : EuclideanSpace ℝ (Fin 2)) :
    q u = -η (u 0 • EuclideanSpace.single 0 1) + η (u 1 • EuclideanSpace.single 1 1) + q 0 :=
  (counterProp_entropy_flux_decomp hηq u).2

/-- Quadratic energy entropy $\eta(u) = \frac{1}{2}(u_0^2 + u_1^2)$ for `counterPropFlux`. -/
noncomputable def counterPropEntropy (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (u 0 * u 0) + (1 / 2 : ℝ) * (u 1 * u 1)

/-- Associated quadratic entropy flux $q(u) = \frac{1}{2}(-u_0^2 + u_1^2)$ for
`counterPropFlux`. -/
noncomputable def counterPropEntropyFlux (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * (u 0 * u 0) + (1 / 2 : ℝ) * (u 1 * u 1)

/-- Pointwise evaluation of `counterPropEntropy`. -/
@[simp, grind =]
lemma counterPropEntropy_apply (u : EuclideanSpace ℝ (Fin 2)) :
    counterPropEntropy u = (1 / 2 : ℝ) * (u 0 * u 0) + (1 / 2 : ℝ) * (u 1 * u 1) := rfl

/-- Pointwise evaluation of `counterPropEntropyFlux`. -/
@[simp, grind =]
lemma counterPropEntropyFlux_apply (u : EuclideanSpace ℝ (Fin 2)) :
    counterPropEntropyFlux u = -(1 / 2 : ℝ) * (u 0 * u 0) + (1 / 2 : ℝ) * (u 1 * u 1) := rfl

/-- `(counterPropEntropy, counterPropEntropyFlux)` is a convex Lax entropy pair for
`counterPropFlux` on $\mathbb{R}^2$. -/
theorem isLaxConvexEntropyPairOn_counterProp :
    IsLaxConvexEntropyPairOn Set.univ counterPropFlux
      counterPropEntropy counterPropEntropyFlux := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hη : ∀ u, HasFDerivAt counterPropEntropy (u 0 • p0 + u 1 • p1) u := fun u ↦ by
    dsimp only [counterPropEntropy]
    exact ((((p0.hasFDerivAt (x := u)).mul (p0.hasFDerivAt (x := u))).const_mul (1 / 2 : ℝ)).add
      (((p1.hasFDerivAt (x := u)).mul (p1.hasFDerivAt (x := u))).const_mul (1 / 2 : ℝ)))
      |>.congr_fderiv (by ext v; simp [p0, p1]; ring)
  have hq : ∀ u, HasFDerivAt counterPropEntropyFlux (-(u 0) • p0 + u 1 • p1) u := fun u ↦ by
    dsimp only [counterPropEntropyFlux]
    exact ((((p0.hasFDerivAt (x := u)).mul (p0.hasFDerivAt (x := u))).const_mul (-(1 / 2 : ℝ))).add
      (((p1.hasFDerivAt (x := u)).mul (p1.hasFDerivAt (x := u))).const_mul (1 / 2 : ℝ)))
      |>.congr_fderiv (by ext v; simp [p0, p1]; ring)
  have hη2 : ∀ u, HasFDerivAt (fderiv ℝ counterPropEntropy)
      (p0.smulRight p0 + p1.smulRight p1) u := fun u ↦ by
    rw [show fderiv ℝ counterPropEntropy = fun w ↦ w 0 • p0 + w 1 • p1 by
      ext w v; rw [(hη w).fderiv]]
    exact ((p0.hasFDerivAt (x := u)).smul_const p0).add ((p1.hasFDerivAt (x := u)).smul_const p1)
  refine ⟨isOpen_univ,
    ((contDiff_const.mul (p0.contDiff.mul p0.contDiff)).add
      (contDiff_const.mul (p1.contDiff.mul p1.contDiff))).contDiffOn,
    ((contDiff_const.mul (p0.contDiff.mul p0.contDiff)).add
      (contDiff_const.mul (p1.contDiff.mul p1.contDiff))).contDiffOn,
    fun u _ ↦ ⟨(hasFDerivAt_counterPropFlux u).differentiableAt,
      (hη u).differentiableAt, (hq u).differentiableAt, fun v ↦ by
        rw [(hq u).fderiv, (hη u).fderiv, fderiv_counterPropFlux_apply]; simp [p0, p1]⟩,
    fun u _ v ↦ by
      rw [(hη2 u).fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)⟩

end CounterPropSystem

/-! ### Section 2: Counter-Propagating Characteristic Semigroup, Stability, and Cone Contraction -/

section CounterPropFlowSection

/-- Coordinate projection $u \mapsto u_i e_i$ on $\mathbb{R}^2$ state profiles. -/
noncomputable def counterPropCoord (i : Fin 2) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  u x i • EuclideanSpace.single i (1 : ℝ)

/-- Definitional equation for `counterPropCoord`. -/
lemma counterPropCoord_def (i : Fin 2) :
    counterPropCoord i = fun u x ↦ u x i • EuclideanSpace.single i (1 : ℝ) := rfl

/-- Coordinatewise evaluation of `counterPropCoord i u x`. -/
@[simp, grind =]
lemma counterPropCoord_apply (i : Fin 2) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ) (j : Fin 2) :
    counterPropCoord i u x j = if j = i then u x i else 0 := by
  by_cases hj : j = i <;> simp [counterPropCoord, hj]

/-- Coordinate projection of the zero profile is zero. -/
@[simp]
lemma counterPropCoord_zero (i : Fin 2) : counterPropCoord i 0 = 0 := by ext x j; simp

/-- Decomposition of a profile into the sum of its two `counterPropCoord` projections. -/
lemma counterPropCoord_add_eq (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    counterPropCoord 0 u x + counterPropCoord 1 u x = u x := by ext i; fin_cases i <;> simp

/-- Commutation of `counterPropCoord` with `spatialShift`. -/
lemma counterPropCoord_spatialShift (i : Fin 2) (h : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropCoord i (spatialShift h u) = spatialShift h (counterPropCoord i u) := by
  ext x j; by_cases hj : j = i <;> simp [hj]

/-- Pointwise Euclidean norm of `counterPropCoord i u x` equals $\lvert u(x)_i \rvert$. -/
@[simp]
lemma norm_counterPropCoord (i : Fin 2) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    ‖counterPropCoord i u x‖ = |u x i| := by
  dsimp only [counterPropCoord]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- `counterPropCoord i` preserves global $L^1(\mathbb{R})$ integrability. -/
lemma integrable_counterPropCoord (i : Fin 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : Integrable u volume) : Integrable (counterPropCoord i u) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu).smul_const _

/-- `counterPropCoord i` preserves local integrability on $\mathbb{R}$. -/
lemma locallyIntegrable_counterPropCoord (i : Fin 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : LocallyIntegrable u volume) : LocallyIntegrable (counterPropCoord i u) volume :=
  fun x ↦ by
    obtain ⟨s, hs, hsi⟩ := hu x
    exact ⟨s, hs, ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hsi).smul_const _⟩

/-- The sum of the coordinatewise total variations is bounded by $2\,\mathrm{TV}(u)$. -/
theorem distributionalTV_counterPropCoord_add_le (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    distributionalTV (counterPropCoord 0 u) + distributionalTV (counterPropCoord 1 u) ≤
      2 * distributionalTV u := by
  rw [two_mul]; exact add_le_add (distributionalTV_coord_le 0 u) (distributionalTV_coord_le 1 u)

/-- Counter-propagating characteristic evolution $(S(t) u)(x) = (u_0(x + t), u_1(x - t))$
solving $\partial_t u + \partial_x F(u) = 0$ for `counterPropFlux`. -/
noncomputable def counterPropFlow (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  u (x + t) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    u (x - t) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional equation for `counterPropFlow`. -/
lemma counterPropFlow_def :
    counterPropFlow = fun t u x ↦
      u (x + t) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u (x - t) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- Zeroth coordinate of `counterPropFlow t u x` equals $u(x + t)_0$. -/
@[simp, grind =]
lemma counterPropFlow_apply_zero (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    counterPropFlow t u x 0 = u (x + t) 0 := by simp [counterPropFlow]

/-- First coordinate of `counterPropFlow t u x` equals $u(x - t)_1$. -/
@[simp, grind =]
lemma counterPropFlow_apply_one (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    counterPropFlow t u x 1 = u (x - t) 1 := by simp [counterPropFlow]

/-- Semigroup identity law `counterPropFlow 0 u = u`. -/
@[simp]
theorem counterPropFlow_zero (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropFlow 0 u = u := by ext x i; fin_cases i <;> simp

/-- Group composition law `counterPropFlow (t + s) u = counterPropFlow t (counterPropFlow s u)`
for all $t, s \in \mathbb{R}$. -/
theorem counterPropFlow_add (t s : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropFlow (t + s) u = counterPropFlow t (counterPropFlow s u) := by
  ext x i; fin_cases i <;> simp <;> ring_nf

/-- Spatial translation equivariance of `counterPropFlow` under `spatialShift`. -/
theorem counterPropFlow_spatialShift (t h : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropFlow t (spatialShift h u) = spatialShift h (counterPropFlow t u) := by
  ext x i; fin_cases i <;> simp <;> ring_nf

/-- Action of `counterPropFlow t` on coordinate $0$ is a spatial shift by $-t$. -/
lemma counterPropCoord_counterPropFlow_zero (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropCoord 0 (counterPropFlow t u) = spatialShift (-t) (counterPropCoord 0 u) := by
  ext x j; fin_cases j <;> simp [sub_neg_eq_add]

/-- Action of `counterPropFlow t` on coordinate $1$ is a spatial shift by $t$. -/
lemma counterPropCoord_counterPropFlow_one (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropCoord 1 (counterPropFlow t u) = spatialShift t (counterPropCoord 1 u) := by
  ext x j; fin_cases j <;> simp

/-- Decomposition of `counterPropFlow t u` as a sum of shifted coordinate projections. -/
lemma counterPropFlow_eq_add_spatialShift (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    counterPropFlow t u =
      spatialShift (-t) (counterPropCoord 0 u) + spatialShift t (counterPropCoord 1 u) := by
  ext x j; fin_cases j <;> simp [sub_neg_eq_add]

private lemma aesm_counterPropCoord (i : Fin 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : AEStronglyMeasurable u volume) : AEStronglyMeasurable (counterPropCoord i u) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hu).smul_const _

private lemma aesm_counterPropFlow (t : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : AEStronglyMeasurable u volume) : AEStronglyMeasurable (counterPropFlow t u) volume := by
  rw [counterPropFlow_eq_add_spatialShift]
  exact ((aesm_counterPropCoord 0 hu).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (-t)).quasiMeasurePreserving).add
    ((aesm_counterPropCoord 1 hu).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume t).quasiMeasurePreserving)

/-- `counterPropFlow t` preserves global $L^1(\mathbb{R})$ integrability. -/
@[simp]
theorem integrable_counterPropFlow_iff (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Integrable (counterPropFlow t u) volume ↔ Integrable u volume := by
  have hfwd : ∀ (s : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2)),
      Integrable v volume → Integrable (counterPropFlow s v) volume := fun s v hv ↦ by
    rw [counterPropFlow_eq_add_spatialShift]
    exact ((integrable_spatialShift_iff (-s) _).mpr (integrable_counterPropCoord 0 hv)).add
      ((integrable_spatialShift_iff s _).mpr (integrable_counterPropCoord 1 hv))
  exact ⟨fun h ↦ by simpa [← counterPropFlow_add] using hfwd (-t) (counterPropFlow t u) h, hfwd t u⟩

/-- `counterPropFlow t` preserves local integrability on $\mathbb{R}$. -/
@[simp]
theorem locallyIntegrable_counterPropFlow_iff (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    LocallyIntegrable (counterPropFlow t u) volume ↔ LocallyIntegrable u volume := by
  have hfwd : ∀ (s : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2)),
      LocallyIntegrable v volume → LocallyIntegrable (counterPropFlow s v) volume := fun s v hv ↦ by
    rw [counterPropFlow_eq_add_spatialShift]
    exact ((locallyIntegrable_spatialShift_iff (-s) _).mpr
        (locallyIntegrable_counterPropCoord 0 hv)).add
      ((locallyIntegrable_spatialShift_iff s _).mpr (locallyIntegrable_counterPropCoord 1 hv))
  exact ⟨fun h ↦ by simpa [← counterPropFlow_add] using hfwd (-t) (counterPropFlow t u) h, hfwd t u⟩

/-- `counterPropFlow t` preserves integrable state perturbations around any equilibrium
$\bar{u} \in \mathbb{R}^2$. -/
theorem isIntegrableStatePerturbation_counterPropFlow (t : ℝ) (uBar : EuclideanSpace ℝ (Fin 2))
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : IsIntegrableStatePerturbation Set.univ uBar u) :
    IsIntegrableStatePerturbation Set.univ uBar (counterPropFlow t u) := by
  refine ⟨(locallyIntegrable_counterPropFlow_iff t u).mpr hu.locallyIntegrable,
    Filter.Eventually.of_forall fun _ ↦ trivial, ?_⟩
  rw [show (fun x ↦ counterPropFlow t u x - uBar) = counterPropFlow t (fun x ↦ u x - uBar) by
    ext x i; fin_cases i <;> simp]
  exact (integrable_counterPropFlow_iff t _).mpr hu.integrable_sub

/-- `counterPropFlow t` preserves $L^\infty(\mathbb{R})$ membership. -/
theorem memLp_top_counterPropFlow (t : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : MemLp u ∞ volume) : MemLp (counterPropFlow t u) ∞ volume := by
  rw [counterPropFlow_eq_add_spatialShift]
  have hc : ∀ i : Fin 2, MemLp (counterPropCoord i u) ∞ volume := fun i ↦
    hu.mono (aesm_counterPropCoord i hu.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_counterPropCoord]; exact PiLp.norm_apply_le (u x) i)
  exact ((hc 0).comp_measurePreserving (measurePreserving_sub_right volume (-t))).add
    ((hc 1).comp_measurePreserving (measurePreserving_sub_right volume t))

/-- Exact conservation of each characteristic coordinate's distributional total variation under
`counterPropFlow`. -/
theorem distributionalTV_counterPropCoord_counterPropFlow (i : Fin 2) (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    distributionalTV (counterPropCoord i (counterPropFlow t u)) =
      distributionalTV (counterPropCoord i u) := by
  fin_cases i
  · change distributionalTV (counterPropCoord 0 (counterPropFlow t u)) =
      distributionalTV (counterPropCoord 0 u)
    rw [counterPropCoord_counterPropFlow_zero, distributionalTV_spatialShift]
  · change distributionalTV (counterPropCoord 1 (counterPropFlow t u)) =
      distributionalTV (counterPropCoord 1 u)
    rw [counterPropCoord_counterPropFlow_one, distributionalTV_spatialShift]

/-- Exact conservation of the coordinatewise $\ell^1$ total-variation sum under
`counterPropFlow`. -/
theorem distributionalTV_counterPropCoord_sum_counterPropFlow (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    distributionalTV (counterPropCoord 0 (counterPropFlow t u)) +
        distributionalTV (counterPropCoord 1 (counterPropFlow t u)) =
      distributionalTV (counterPropCoord 0 u) + distributionalTV (counterPropCoord 1 u) := by
  rw [distributionalTV_counterPropCoord_counterPropFlow,
    distributionalTV_counterPropCoord_counterPropFlow]

/-- The distributional total variation of `counterPropFlow t u` is bounded by the sum of the
coordinatewise total variations of $u$. -/
theorem distributionalTV_counterPropFlow_le_sum_coord (t : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : LocallyIntegrable u volume) :
    distributionalTV (counterPropFlow t u) ≤
      distributionalTV (counterPropCoord 0 u) + distributionalTV (counterPropCoord 1 u) := by
  rw [counterPropFlow_eq_add_spatialShift]
  have h0 := (locallyIntegrable_spatialShift_iff (-t) _).mpr
    (locallyIntegrable_counterPropCoord 0 hu)
  have h1 := (locallyIntegrable_spatialShift_iff t _).mpr
    (locallyIntegrable_counterPropCoord 1 hu)
  exact (distributionalTV_add_le h0 h1).trans
    (by rw [distributionalTV_spatialShift, distributionalTV_spatialShift])

/-- Uniform $\mathrm{BV}$ stability bound for `counterPropFlow`: for every locally integrable
$u : \mathbb{R} \to \mathbb{R}^2$ and $t \in \mathbb{R}$,
$\mathrm{TV}(S(t) u) \le 2\,\mathrm{TV}(u)$. -/
theorem distributionalTV_counterPropFlow_le (t : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : LocallyIntegrable u volume) :
    distributionalTV (counterPropFlow t u) ≤ 2 * distributionalTV u :=
  (distributionalTV_counterPropFlow_le_sum_coord t hu).trans
    (distributionalTV_counterPropCoord_add_le u)

private lemma setLIntegral_add_le_closedBall {x₀ R t c : ℝ} (hc : |c| ≤ |t|) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Metric.closedBall x₀ (R - |t|), f (x + c) ∂volume ≤
      ∫⁻ y in Metric.closedBall x₀ R, f y ∂volume := by
  let s := Metric.closedBall x₀ (R - |t|)
  have hpre : (fun x : ℝ ↦ x + c) '' s ⊆ Metric.closedBall x₀ R := by
    rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
    calc |(x + c) - x₀| = |(x - x₀) + c| := by ring_nf
      _ ≤ |x - x₀| + |c| := abs_add_le _ _
      _ ≤ (R - |t|) + |t| := add_le_add hx hc
      _ = R := sub_add_cancel R |t|
  have hmp := measurePreserving_add_right volume c
  have heq := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight c).measurableEmbedding f
    ((fun x : ℝ ↦ x + c) '' s)
  rw [Set.preimage_image_eq s (add_left_injective c)] at heq
  exact heq.trans_le (lintegral_mono_set hpre)

/-- Spatial $L^1(\mathbb{R})$ Lipschitz stability of `counterPropFlow`:
$\lVert S(t) u - S(t) w \rVert_{L^1(\mathbb{R})} \le 2\,\lVert u - w \rVert_{L^1(\mathbb{R})}$. -/
theorem eLpNorm_counterPropFlow_sub_one_le (t : ℝ) {u w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : AEStronglyMeasurable u volume) (hw : AEStronglyMeasurable w volume) :
    eLpNorm (fun x ↦ counterPropFlow t u x - counterPropFlow t w x) 1 volume ≤
      2 * eLpNorm (fun x ↦ u x - w x) 1 volume := by
  have hd : AEStronglyMeasurable (fun x ↦ u x - w x) volume := hu.sub hw
  have hsp : ∀ (i : Fin 2) (r : ℝ),
      eLpNorm (spatialShift r (counterPropCoord i (fun x ↦ u x - w x))) 1 volume ≤
        eLpNorm (fun x ↦ u x - w x) 1 volume := fun i r ↦ by
    rw [show spatialShift r (counterPropCoord i (fun x ↦ u x - w x)) =
        counterPropCoord i (fun x ↦ u x - w x) ∘ fun x ↦ x - r from rfl,
      eLpNorm_comp_measurePreserving (aesm_counterPropCoord i hd)
        (measurePreserving_sub_right volume r)]
    exact eLpNorm_mono_ae (aesm_counterPropCoord i hd) (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_counterPropCoord]; exact PiLp.norm_apply_le (u x - w x) i)
  rw [show (fun x ↦ counterPropFlow t u x - counterPropFlow t w x) =
      spatialShift (-t) (counterPropCoord 0 (fun x ↦ u x - w x)) +
        spatialShift t (counterPropCoord 1 (fun x ↦ u x - w x)) by
      ext x i; fin_cases i <;> simp [sub_neg_eq_add], two_mul]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add (hsp 0 (-t)) (hsp 1 t))

/-- Space-time $L^1(\mathbb{R})$ Lipschitz stability of `counterPropFlow`: for any locally
integrable $u, w : \mathbb{R} \to \mathbb{R}^2$ and all $t, s \in \mathbb{R}$,
$\lVert S(t) u - S(s) w \rVert_{L^1} \le 2\,(\lVert u - w \rVert_{L^1} +
\mathrm{TV}(w)\,\lvert t - s \rvert)$. -/
theorem eLpNorm_counterPropFlow_sub_spacetime_le {u w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : LocallyIntegrable u volume) (hw : LocallyIntegrable w volume) (t s : ℝ) :
    eLpNorm (fun x ↦ counterPropFlow t u x - counterPropFlow s w x) 1 volume ≤
      2 * (eLpNorm (fun x ↦ u x - w x) 1 volume + distributionalTV w * ENNReal.ofReal |t - s|) := by
  rw [show (fun x ↦ counterPropFlow t u x - counterPropFlow s w x) =
      (fun x ↦ counterPropFlow t u x - counterPropFlow t w x) +
        (fun x ↦ counterPropFlow t w x - counterPropFlow s w x) by ext x; simp [Pi.add_apply]]
  refine (eLpNorm_add_le (f := fun x ↦ counterPropFlow t u x - counterPropFlow t w x)
      (g := fun x ↦ counterPropFlow t w x - counterPropFlow s w x) le_rfl).trans ?_
  rw [mul_add]
  refine add_le_add
    (eLpNorm_counterPropFlow_sub_one_le t hu.aestronglyMeasurable hw.aestronglyMeasurable) ?_
  by_cases hts : t = s
  · subst hts; simp
  by_cases htop : distributionalTV w = ⊤
  · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hts))).ne',
      ENNReal.mul_top (by norm_num)]
    exact le_top
  · have htm : ∀ (i : Fin 2) (r₁ r₂ : ℝ),
        eLpNorm (fun x ↦ spatialShift r₁ (counterPropCoord i w) x -
          spatialShift r₂ (counterPropCoord i w) x) 1 volume ≤
          distributionalTV (counterPropCoord i w) * ENNReal.ofReal |r₁ - r₂| := fun i r₁ r₂ ↦ by
      have hli := locallyIntegrable_counterPropCoord i hw
      have hli_sub : LocallyIntegrable
          (fun y ↦ spatialShift (r₁ - r₂) (counterPropCoord i w) y - counterPropCoord i w y)
          volume := ((locallyIntegrable_spatialShift_iff (r₁ - r₂) _).mpr hli).sub hli
      rw [show (fun x ↦ spatialShift r₁ (counterPropCoord i w) x -
            spatialShift r₂ (counterPropCoord i w) x) =
          (fun y ↦ spatialShift (r₁ - r₂) (counterPropCoord i w) y -
            counterPropCoord i w y) ∘ fun x ↦ x - r₂ by
          ext x; simp only [Function.comp_apply, spatialShift_apply]
          rw [show x - r₂ - (r₁ - r₂) = x - r₁ by ring],
        eLpNorm_comp_measurePreserving hli_sub.aestronglyMeasurable
          (measurePreserving_sub_right volume r₂)]
      have htv := (ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top htop (distributionalTV_coord_le i w))).symm
      have hle := eLpNorm_spatialShift_sub_le_of_distributionalTV_le ENNReal.toReal_nonneg
        (r₁ - r₂) hli htv.le
      rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← htv] at hle
    rw [show (fun x ↦ counterPropFlow t w x - counterPropFlow s w x) =
        (fun x ↦ spatialShift (-t) (counterPropCoord 0 w) x -
            spatialShift (-s) (counterPropCoord 0 w) x) +
          (fun x ↦ spatialShift t (counterPropCoord 1 w) x -
            spatialShift s (counterPropCoord 1 w) x) by
        ext x i; fin_cases i <;> simp [sub_neg_eq_add]]
    have h0 := htm 0 (-t) (-s)
    rw [show |-t - -s| = |t - s| by rw [← abs_neg]; ring_nf] at h0
    refine (eLpNorm_add_le le_rfl).trans ((add_le_add h0 (htm 1 t s)).trans ?_)
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_left (distributionalTV_counterPropCoord_add_le w) _

/-- Finite-$\mathrm{BV}$ specialization of `eLpNorm_counterPropFlow_sub_spacetime_le` with explicit
total-variation bound $\mathrm{TV}(w) \le \delta$. -/
theorem eLpNorm_counterPropFlow_sub_le_of_distributionalTV_le
    {u w : ℝ → EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hu : LocallyIntegrable u volume) (hw : LocallyIntegrable w volume)
    (htv : distributionalTV w ≤ ENNReal.ofReal δ) (t s : ℝ) :
    eLpNorm (fun x ↦ counterPropFlow t u x - counterPropFlow s w x) 1 volume ≤
      2 * (eLpNorm (fun x ↦ u x - w x) 1 volume + ENNReal.ofReal δ * ENNReal.ofReal |t - s|) :=
  (eLpNorm_counterPropFlow_sub_spacetime_le hu hw t s).trans
    (mul_le_mul_right (add_le_add_right (mul_le_mul_left htv _) _) _)

/-- Characteristic cone contraction for `counterPropFlow` in $L^1$: on every closed ball
$\overline{B}(x_0, R - \lvert t \rvert)$,
$\lVert S(t) u - S(t) w \rVert_{L^1(\overline{B}(x_0, R - \lvert t \rvert))} \le
2\,\lVert u - w \rVert_{L^1(\overline{B}(x_0, R))}$. -/
theorem eLpNorm_counterPropFlow_sub_cone_le (x₀ R t : ℝ)
    {u w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : AEStronglyMeasurable u volume) (hw : AEStronglyMeasurable w volume) :
    eLpNorm (fun x ↦ counterPropFlow t u x - counterPropFlow t w x) 1
        (volume.restrict (Metric.closedBall x₀ (R - |t|))) ≤
      2 * eLpNorm (fun x ↦ u x - w x) 1 (volume.restrict (Metric.closedBall x₀ R)) := by
  have hd : AEStronglyMeasurable (fun x ↦ u x - w x) volume := hu.sub hw
  have hflow_sub : (fun x ↦ counterPropFlow t u x - counterPropFlow t w x) =
      counterPropFlow t (fun x ↦ u x - w x) := by ext x i; fin_cases i <;> simp
  rw [hflow_sub, eLpNorm_one_eq_lintegral_eNorm (aesm_counterPropFlow t hd).restrict,
    eLpNorm_one_eq_lintegral_eNorm hd.restrict, two_mul]
  have hm0 : AEMeasurable (fun x ↦ ‖u (x + t) - w (x + t)‖ₑ)
      (volume.restrict (Metric.closedBall x₀ (R - |t|))) :=
    (hd.aemeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume t).quasiMeasurePreserving).eNorm.mono_measure
      Measure.restrict_le_self
  calc ∫⁻ x in Metric.closedBall x₀ (R - |t|), ‖counterPropFlow t (fun y ↦ u y - w y) x‖ₑ ∂volume
      ≤ ∫⁻ x in Metric.closedBall x₀ (R - |t|),
          (‖u (x + t) - w (x + t)‖ₑ + ‖u (x + (-t)) - w (x + (-t))‖ₑ) ∂volume :=
        lintegral_mono fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [counterPropFlow]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, sub_eq_add_neg]
          · exact PiLp.norm_apply_le (u (x + t) - w (x + t)) 0
          · exact PiLp.norm_apply_le (u (x + (-t)) - w (x + (-t))) 1
    _ = (∫⁻ x in Metric.closedBall x₀ (R - |t|), ‖u (x + t) - w (x + t)‖ₑ ∂volume) +
          ∫⁻ x in Metric.closedBall x₀ (R - |t|), ‖u (x + (-t)) - w (x + (-t))‖ₑ ∂volume :=
        lintegral_add_left' hm0 _
    _ ≤ (∫⁻ y in Metric.closedBall x₀ R, ‖u y - w y‖ₑ ∂volume) +
          ∫⁻ y in Metric.closedBall x₀ R, ‖u y - w y‖ₑ ∂volume :=
        add_le_add
          (setLIntegral_add_le_closedBall (t := t) (c := t) le_rfl (fun y ↦ ‖u y - w y‖ₑ))
          (setLIntegral_add_le_closedBall (t := t) (c := -t) (by rw [abs_neg])
            (fun y ↦ ‖u y - w y‖ₑ))

/-- Finite speed of propagation (unit characteristic speed) for `counterPropFlow`: if $u$ and $w$
agree almost everywhere on $\overline{B}(x_0, R)$, then $S(t) u$ and $S(t) w$ agree almost
everywhere on $\overline{B}(x_0, R - \lvert t \rvert)$. -/
theorem counterPropFlow_ae_eq_on_cone {x₀ R t : ℝ} {u w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (huw : u =ᵐ[volume.restrict (Metric.closedBall x₀ R)] w) :
    counterPropFlow t u =ᵐ[volume.restrict (Metric.closedBall x₀ (R - |t|))]
      counterPropFlow t w := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_closedBall] at huw ⊢
  have hpos : ∀ᵐ x ∂volume, x + t ∈ Metric.closedBall x₀ R → u (x + t) = w (x + t) :=
    (quasiMeasurePreserving_add_right volume t).tendsto_ae.eventually huw
  have hneg : ∀ᵐ x ∂volume, x - t ∈ Metric.closedBall x₀ R → u (x - t) = w (x - t) := by
    simpa only [sub_eq_add_neg] using
      (quasiMeasurePreserving_add_right volume (-t)).tendsto_ae.eventually huw
  filter_upwards [hpos, hneg] with x hp hm hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have hxp : x + t ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    calc |(x + t) - x₀| = |(x - x₀) + t| := by ring_nf
      _ ≤ |x - x₀| + |t| := abs_add_le _ _
      _ ≤ R := by linarith
  have hxm : x - t ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    calc |(x - t) - x₀| = |(x - x₀) - t| := by ring_nf
      _ ≤ |x - x₀| + |t| := abs_sub _ _
      _ ≤ R := by linarith
  ext i; fin_cases i <;> simp [hp hxp, hm hxm]

private lemma locallyIntegrableOn_traveling {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg_asm : AEStronglyMeasurable g volume) {M : ℝ} (hg_bd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M) (c : ℝ) :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ g (p.2 - c * p.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
  (memLp_top_of_bound
    (hg_asm.comp_quasiMeasurePreserving (quasiMeasurePreserving_characteristicShear c)) M
    ((quasiMeasurePreserving_characteristicShear c).tendsto_ae.eventually hg_bd)).locallyIntegrable
      le_top |>.locallyIntegrableOn _

private lemma integrableOn_deriv_smoothCompactTest_smul_traveling {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) {g : ℝ → E}
    (hg_asm : AEStronglyMeasurable g volume) {M : ℝ} (hg_bd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M) (c : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (deriv (fun t ↦ φ (t, p.2)) p.1 + c * deriv (fun x ↦ φ (p.1, x)) p.2) •
        g (p.2 - c * p.1)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
  (((integrable_deriv_t_smoothCompactTest hφ).add
    ((integrable_deriv_x_smoothCompactTest hφ).const_mul c)).smul_of_top_left
    (memLp_top_of_bound
      (hg_asm.comp_quasiMeasurePreserving (quasiMeasurePreserving_characteristicShear c)) M
      ((quasiMeasurePreserving_characteristicShear c).tendsto_ae.eventually hg_bd))).integrableOn

private lemma memLp_top_exists_bound {E : Type*} [NormedAddCommGroup E] {u₀ : ℝ → E}
    (hu₀ : MemLp u₀ ∞ volume) : ∃ M : ℝ, ∀ᵐ x ∂volume, ‖u₀ x‖ ≤ M := by
  refine ⟨(eLpNorm u₀ ∞ volume).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := u₀) (μ := volume)] with x hx
  rw [← eLpNorm_exponent_top hu₀.aestronglyMeasurable] at hx
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by simpa [ofReal_norm, ENNReal.ofReal_toReal hu₀.eLpNorm_ne_top] using hx)

/-- For every essentially bounded measurable profile $u_0 \in L^\infty(\mathbb{R}; \mathbb{R}^2)$,
`counterPropFlow` yields a distributional weak conservation solution of
$\partial_t u + \partial_x F(u) = 0$ on $(0, \infty) \times \mathbb{R}$. -/
theorem isWeakConservationSolutionOn_counterPropFlow {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : MemLp u₀ ∞ volume) :
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) counterPropFlux
      (fun p ↦ counterPropFlow p.1 u₀ p.2) := by
  obtain ⟨M, hM⟩ := memLp_top_exists_bound hu₀
  have hc_asm : ∀ i, AEStronglyMeasurable (counterPropCoord i u₀) volume := fun i ↦
    aesm_counterPropCoord i hu₀.aestronglyMeasurable
  have hc_bd : ∀ i, ∀ᵐ x ∂volume, ‖counterPropCoord i u₀ x‖ ≤ M := fun i ↦
    hM.mono fun x hx ↦ by rw [norm_counterPropCoord]; exact (PiLp.norm_apply_le (u₀ x) i).trans hx
  have htrav : ∀ i (c : ℝ), LocallyIntegrableOn
      (fun p : ℝ × ℝ ↦ counterPropCoord i u₀ (p.2 - c * p.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
    fun i c ↦ locallyIntegrableOn_traveling (hc_asm i) (hc_bd i) c
  have hu_eq : (fun p : ℝ × ℝ ↦ counterPropFlow p.1 u₀ p.2) =
      fun p ↦ counterPropCoord 0 u₀ (p.2 - (-1) * p.1) + counterPropCoord 1 u₀ (p.2 - 1 * p.1) := by
    ext p i; fin_cases i <;> simp
  have hF_eq : (counterPropFlux ∘ fun p : ℝ × ℝ ↦ counterPropFlow p.1 u₀ p.2) = fun p ↦
      -counterPropCoord 0 u₀ (p.2 - (-1) * p.1) + counterPropCoord 1 u₀ (p.2 - 1 * p.1) := by
    ext p i; fin_cases i <;> simp
  refine ⟨hu_eq ▸ (htrav 0 (-1)).add (htrav 1 1), hF_eq ▸ (htrav 0 (-1)).neg.add (htrav 1 1),
    fun φ hφ ↦ ?_⟩
  simp_rw [show ∀ p : ℝ × ℝ, deriv (fun t ↦ φ (t, p.2)) p.1 • counterPropFlow p.1 u₀ p.2 +
      deriv (fun x ↦ φ (p.1, x)) p.2 • counterPropFlux (counterPropFlow p.1 u₀ p.2) =
      (deriv (fun t ↦ φ (t, p.2)) p.1 + (-1) * deriv (fun x ↦ φ (p.1, x)) p.2) •
        counterPropCoord 0 u₀ (p.2 - (-1) * p.1) +
      (deriv (fun t ↦ φ (t, p.2)) p.1 + 1 * deriv (fun x ↦ φ (p.1, x)) p.2) •
        counterPropCoord 1 u₀ (p.2 - 1 * p.1) from fun p ↦ by
    ext i; fin_cases i <;> simp <;> ring]
  rw [integral_add
      (integrableOn_deriv_smoothCompactTest_smul_traveling hφ (hc_asm 0) (hc_bd 0) (-1))
      (integrableOn_deriv_smoothCompactTest_smul_traveling hφ (hc_asm 1) (hc_bd 1) 1),
    integral_traveling_weak_zero (-1) hφ (hc_asm 0) (hc_bd 0),
    integral_traveling_weak_zero 1 hφ (hc_asm 1) (hc_bd 1), add_zero]

/-- For every essentially bounded measurable profile $u_0 \in L^\infty(\mathbb{R}; \mathbb{R}^2)$
and every convex Lax entropy pair $(\eta, q)$ of `counterPropFlux`, `counterPropFlow` satisfies the
distributional Lax entropy inequality on $(0, \infty) \times \mathbb{R}$. -/
theorem satisfiesLaxEntropyIneqOn_counterPropFlow {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : MemLp u₀ ∞ volume) {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsLaxConvexEntropyPairOn Set.univ counterPropFlux η q) :
    SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
      (fun p ↦ counterPropFlow p.1 u₀ p.2) := by
  let D := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  obtain ⟨R, hR⟩ := memLp_top_exists_bound hu₀
  have hη_cont : Continuous η := (contDiffOn_univ.mp hηq.contDiffOn_entropy).continuous
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R 0)) hη_cont.continuousOn
  have hg_asm : ∀ i, AEStronglyMeasurable (fun x ↦ η (counterPropCoord i u₀ x)) volume := fun i ↦
    hη_cont.comp_aestronglyMeasurable (aesm_counterPropCoord i hu₀.aestronglyMeasurable)
  have hg_bd : ∀ i, ∀ᵐ x ∂volume, ‖η (counterPropCoord i u₀ x)‖ ≤ M := fun i ↦
    hR.mono fun x hx ↦ hM _ (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_counterPropCoord]
      exact ((PiLp.norm_apply_le (u₀ x) i).trans hx).trans (le_max_left _ _))
  have htrav : ∀ i (c : ℝ),
      LocallyIntegrableOn (fun p : ℝ × ℝ ↦ η (counterPropCoord i u₀ (p.2 - c * p.1))) D volume :=
    fun i c ↦ locallyIntegrableOn_traveling (hg_asm i) (hg_bd i) c
  have hcoord : ∀ (i : Fin 2) (t x : ℝ),
      (counterPropFlow t u₀ x) i • EuclideanSpace.single i (1 : ℝ) =
        counterPropCoord i u₀ (x - (if i = 0 then (-1 : ℝ) else 1) * t) := fun i t x ↦ by
    fin_cases i <;> ext j <;> fin_cases j <;> simp
  have hη_eq : (η ∘ fun p : ℝ × ℝ ↦ counterPropFlow p.1 u₀ p.2) = fun p ↦
      (η (counterPropCoord 0 u₀ (p.2 - (-1) * p.1)) +
        η (counterPropCoord 1 u₀ (p.2 - 1 * p.1))) + (-η 0) := by
    ext p; dsimp only [Function.comp_apply]
    rw [entropy_eq_of_counterProp hηq.isSystemEntropyPairOn, hcoord 0, hcoord 1]
    simp only [↓reduceIte, one_ne_zero]; ring
  have hq_eq : (q ∘ fun p : ℝ × ℝ ↦ counterPropFlow p.1 u₀ p.2) = fun p ↦
      (-η (counterPropCoord 0 u₀ (p.2 - (-1) * p.1)) +
        η (counterPropCoord 1 u₀ (p.2 - 1 * p.1))) + q 0 := by
    ext p; dsimp only [Function.comp_apply]
    rw [entropyFlux_eq_of_counterProp hηq.isSystemEntropyPairOn, hcoord 0, hcoord 1]
    simp only [↓reduceIte, one_ne_zero, one_mul, neg_mul, sub_neg_eq_add]
  refine ⟨hη_eq ▸ ((htrav 0 (-1)).add (htrav 1 1)).add
      ((locallyIntegrable_const _).locallyIntegrableOn D),
    hq_eq ▸ ((htrav 0 (-1)).neg.add (htrav 1 1)).add
      ((locallyIntegrable_const _).locallyIntegrableOn D), fun φ hφ ↦ ?_⟩
  have hφs := hφ.isSmoothCompactTestOn
  have hi : ∀ i (c : ℝ), Integrable (fun p : ℝ × ℝ ↦
      (deriv (fun t ↦ φ (t, p.2)) p.1 + c * deriv (fun x ↦ φ (p.1, x)) p.2) •
        η (counterPropCoord i u₀ (p.2 - c * p.1))) (volume.restrict D) := fun i c ↦
    integrableOn_deriv_smoothCompactTest_smul_traveling hφs (hg_asm i) (hg_bd i) c
  have hi01 : Integrable (fun p : ℝ × ℝ ↦
      (deriv (fun t ↦ φ (t, p.2)) p.1 + (-1) * deriv (fun x ↦ φ (p.1, x)) p.2) •
        η (counterPropCoord 0 u₀ (p.2 - (-1) * p.1)) +
      (deriv (fun t ↦ φ (t, p.2)) p.1 + 1 * deriv (fun x ↦ φ (p.1, x)) p.2) •
        η (counterPropCoord 1 u₀ (p.2 - 1 * p.1))) (volume.restrict D) := (hi 0 (-1)).add (hi 1 1)
  have hic : Integrable (fun p : ℝ × ℝ ↦
      (-η 0) * deriv (fun t ↦ φ (t, p.2)) p.1 + q 0 * deriv (fun x ↦ φ (p.1, x)) p.2)
        (volume.restrict D) :=
    (((integrable_deriv_t_smoothCompactTest hφs).const_mul (-η 0)).add
      ((integrable_deriv_x_smoothCompactTest hφs).const_mul (q 0))).integrableOn
  simp_rw [show ∀ p : ℝ × ℝ, η (counterPropFlow p.1 u₀ p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      q (counterPropFlow p.1 u₀ p.2) * deriv (fun x ↦ φ (p.1, x)) p.2 =
      ((deriv (fun t ↦ φ (t, p.2)) p.1 + (-1) * deriv (fun x ↦ φ (p.1, x)) p.2) •
        η (counterPropCoord 0 u₀ (p.2 - (-1) * p.1)) +
      (deriv (fun t ↦ φ (t, p.2)) p.1 + 1 * deriv (fun x ↦ φ (p.1, x)) p.2) •
        η (counterPropCoord 1 u₀ (p.2 - 1 * p.1))) +
      ((-η 0) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        q 0 * deriv (fun x ↦ φ (p.1, x)) p.2) from fun p ↦ by
    have h1 := congrFun hη_eq p; have h2 := congrFun hq_eq p
    dsimp only [Function.comp_apply] at h1 h2; rw [h1, h2]; simp only [smul_eq_mul]; ring]
  rw [integral_add hi01 hic, integral_add (hi 0 (-1)) (hi 1 1),
    integral_traveling_weak_zero (-1) hφs (hg_asm 0) (hg_bd 0),
    integral_traveling_weak_zero 1 hφs (hg_asm 1) (hg_bd 1), add_zero, zero_add,
    integral_add ((integrable_deriv_t_smoothCompactTest hφs).const_mul (-η 0)).integrableOn
      ((integrable_deriv_x_smoothCompactTest hφs).const_mul (q 0)).integrableOn,
    integral_const_mul, integral_const_mul, integral_deriv_t_smoothCompactTest_eq_zero hφs,
    integral_deriv_x_smoothCompactTest_eq_zero hφs, mul_zero, mul_zero, add_zero]

end CounterPropFlowSection

/-! ### Section 3: Finitely-Jumped Piecewise-Constant Profiles and Step Witnesses -/

section PiecewiseConstant

open Filter

/-- Finitely-jumped piecewise-constant profile $u_0 : \mathbb{R} \to E$ with jump locus contained
in a finite set `jumps`: constant on every open interval $(a, b)$ disjoint from `jumps` and
admitting left and right spatial limits at every $x_0 \in \text{jumps}$. -/
def IsPiecewiseConstantWithFiniteJumps {E : Type*} [TopologicalSpace E] (jumps : Finset ℝ)
    (u₀ : ℝ → E) : Prop :=
  (∀ a b : ℝ, a < b → Disjoint ↑jumps (Set.Ioo a b) →
    ∃ c : E, ∀ x ∈ Set.Ioo a b, u₀ x = c) ∧
    (∀ x₀ ∈ jumps, ∃ uLeft : E, Tendsto u₀ (nhdsWithin x₀ (Set.Iio x₀)) (nhds uLeft)) ∧
    ∀ x₀ ∈ jumps, ∃ uRight : E, Tendsto u₀ (nhdsWithin x₀ (Set.Ioi x₀)) (nhds uRight)

section PiecewiseConstantAPI
variable {E : Type*} [TopologicalSpace E] {jumps : Finset ℝ} {u₀ : ℝ → E}

/-- Unfolding characterization of `IsPiecewiseConstantWithFiniteJumps`. -/
@[grind =]
lemma isPiecewiseConstantWithFiniteJumps_iff :
    IsPiecewiseConstantWithFiniteJumps jumps u₀ ↔
      (∀ a b : ℝ, a < b → Disjoint ↑jumps (Set.Ioo a b) →
        ∃ c : E, ∀ x ∈ Set.Ioo a b, u₀ x = c) ∧
        (∀ x₀ ∈ jumps, ∃ uLeft : E, Tendsto u₀ (nhdsWithin x₀ (Set.Iio x₀)) (nhds uLeft)) ∧
        ∀ x₀ ∈ jumps, ∃ uRight : E, Tendsto u₀ (nhdsWithin x₀ (Set.Ioi x₀)) (nhds uRight) :=
  Iff.rfl

/-- A finitely-jumped piecewise-constant profile is constant on any jump-free open interval. -/
lemma IsPiecewiseConstantWithFiniteJumps.exists_const_on_Ioo
    (h : IsPiecewiseConstantWithFiniteJumps jumps u₀) {a b : ℝ} (hab : a < b)
    (hdisj : Disjoint ↑jumps (Set.Ioo a b)) :
    ∃ c : E, ∀ x ∈ Set.Ioo a b, u₀ x = c := h.1 a b hab hdisj

/-- Existence of a left spatial limit at each point of the jump set. -/
lemma IsPiecewiseConstantWithFiniteJumps.exists_tendsto_left_of_mem
    (h : IsPiecewiseConstantWithFiniteJumps jumps u₀) {x₀ : ℝ} (hx₀ : x₀ ∈ jumps) :
    ∃ uLeft : E, Tendsto u₀ (nhdsWithin x₀ (Set.Iio x₀)) (nhds uLeft) := h.2.1 x₀ hx₀

/-- Existence of a right spatial limit at each point of the jump set. -/
lemma IsPiecewiseConstantWithFiniteJumps.exists_tendsto_right_of_mem
    (h : IsPiecewiseConstantWithFiniteJumps jumps u₀) {x₀ : ℝ} (hx₀ : x₀ ∈ jumps) :
    ∃ uRight : E, Tendsto u₀ (nhdsWithin x₀ (Set.Ioi x₀)) (nhds uRight) := h.2.2 x₀ hx₀

/-- Two points in a jump-free open interval share the same profile value. -/
lemma IsPiecewiseConstantWithFiniteJumps.eq_of_mem_Ioo_of_disjoint
    (h : IsPiecewiseConstantWithFiniteJumps jumps u₀) {a b x y : ℝ}
    (hdisj : Disjoint ↑jumps (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    u₀ x = u₀ y := by
  obtain ⟨c, hc⟩ := h.exists_const_on_Ioo (hx.1.trans hx.2) hdisj; rw [hc x hx, hc y hy]

/-- Every finitely-jumped piecewise-constant profile is locally a two-state step function on a
punctured neighborhood $(x_0 - R_0, x_0 + R_0) \setminus \{x_0\}$ around every $x_0 \in \mathbb{R}$.
-/
theorem IsPiecewiseConstantWithFiniteJumps.exists_localJump
    (hu₀ : IsPiecewiseConstantWithFiniteJumps jumps u₀) (x₀ : ℝ) :
    ∃ (uMinus uPlus : E) (R₀ : ℝ), 0 < R₀ ∧
      ∀ x ∈ Set.Ioo (x₀ - R₀) (x₀ + R₀) \ {x₀},
        u₀ x = if x < x₀ then uMinus else uPlus := by
  let S : Finset ℝ := (jumps.erase x₀).image (fun y ↦ |y - x₀|)
  let R₀ : ℝ := if hS : S.Nonempty then S.min' hS else 1
  have hR₀ : 0 < R₀ := by
    by_cases hS : S.Nonempty
    · have hmem : R₀ ∈ S := by simpa [R₀, hS] using S.min'_mem hS
      obtain ⟨y, hy, hyR⟩ := Finset.mem_image.mp hmem
      exact hyR ▸ abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1)
    · simp [R₀, hS]
  have hle_abs : ∀ y ∈ jumps, y ≠ x₀ → R₀ ≤ |y - x₀| := fun y hy hne ↦ by
    have hd : |y - x₀| ∈ S := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hy⟩)
    simpa [R₀, show S.Nonempty from ⟨_, hd⟩] using S.min'_le _ hd
  have hdisj_left : Disjoint ↑jumps (Set.Ioo (x₀ - R₀) x₀) := Set.disjoint_left.mpr fun y hy hm ↦ by
    have hle := hle_abs y hy (ne_of_lt hm.2)
    rw [abs_of_neg (by linarith [hm.2])] at hle; linarith [hm.1]
  have hdisj_right : Disjoint ↑jumps (Set.Ioo x₀ (x₀ + R₀)) :=
    Set.disjoint_left.mpr fun y hy hm ↦ by
      have hle := hle_abs y hy (ne_of_gt hm.1)
      rw [abs_of_pos (by linarith [hm.1])] at hle; linarith [hm.2]
  obtain ⟨uMinus, hMinus⟩ := hu₀.exists_const_on_Ioo (by linarith) hdisj_left
  obtain ⟨uPlus, hPlus⟩ := hu₀.exists_const_on_Ioo (by linarith) hdisj_right
  refine ⟨uMinus, uPlus, R₀, hR₀, fun x ⟨⟨hx1, hx2⟩, hne⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hne
  by_cases hlt : x < x₀
  · simpa [hlt] using hMinus x ⟨hx1, hlt⟩
  · simpa [hlt] using hPlus x ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne), hx2⟩

/-- Almost-everywhere closed-ball local jump characterization of a finitely-jumped
piecewise-constant profile around every $x_0 \in \mathbb{R}$. -/
theorem IsPiecewiseConstantWithFiniteJumps.exists_ae_eq_localJump
    (hu₀ : IsPiecewiseConstantWithFiniteJumps jumps u₀) (x₀ : ℝ) :
    ∃ (uMinus uPlus : E) (R : ℝ), 0 < R ∧
      ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ R),
        u₀ x = if x < x₀ then uMinus else uPlus := by
  obtain ⟨uMinus, uPlus, R₀, hR₀, hloc⟩ := hu₀.exists_localJump x₀
  refine ⟨uMinus, uPlus, R₀ / 2, half_pos hR₀, ?_⟩
  rw [ae_restrict_iff' measurableSet_closedBall]
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ x₀ := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx hball
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hball
  exact hloc x ⟨⟨by linarith, by linarith⟩, hx⟩

/-- A piecewise-constant profile with empty jump set is globally constant. -/
theorem IsPiecewiseConstantWithFiniteJumps.exists_const_of_empty
    (hu₀ : IsPiecewiseConstantWithFiniteJumps ∅ u₀) : ∃ c : E, ∀ x : ℝ, u₀ x = c := by
  obtain ⟨c, hc⟩ := hu₀.exists_const_on_Ioo (a := -1) (b := 1) (by norm_num) (by simp)
  exact ⟨c, fun x ↦ (hu₀.eq_of_mem_Ioo_of_disjoint
      (a := min (-1) (x - 1)) (b := max 1 (x + 1)) (by simp)
      ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
        lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩).symm.trans
    (hc 0 ⟨by norm_num, by norm_num⟩)⟩

end PiecewiseConstantAPI

/-- Canonical step initial profile $y \mapsto u_-$ ($y < 0$), $u_+$ ($y \ge 0$) at the origin. -/
noncomputable def riemannStepOrigin {E : Type*} (uLeft uRight : E) (y : ℝ) : E :=
  if y < 0 then uLeft else uRight

/-- Definitional equation for `riemannStepOrigin`. -/
lemma riemannStepOrigin_def {E : Type*} (uLeft uRight : E) :
    riemannStepOrigin uLeft uRight = fun y ↦ if y < 0 then uLeft else uRight := rfl

/-- Pointwise evaluation of `riemannStepOrigin`. -/
@[simp, grind =]
lemma riemannStepOrigin_apply {E : Type*} (uLeft uRight : E) (y : ℝ) :
    riemannStepOrigin uLeft uRight y = if y < 0 then uLeft else uRight := rfl

/-- Evaluation of `riemannStepOrigin` on the negative half-line $y < 0$. -/
lemma riemannStepOrigin_of_lt {E : Type*} (uLeft uRight : E) {y : ℝ} (hy : y < 0) :
    riemannStepOrigin uLeft uRight y = uLeft := by simp [riemannStepOrigin, hy]

/-- Evaluation of `riemannStepOrigin` on the nonnegative half-line $y \ge 0$. -/
lemma riemannStepOrigin_of_nonneg {E : Type*} (uLeft uRight : E) {y : ℝ} (hy : 0 ≤ y) :
    riemannStepOrigin uLeft uRight y = uRight := by simp [riemannStepOrigin, not_lt.mpr hy]

/-- `riemannStepOrigin` with identical left and right states is constant. -/
@[simp]
lemma riemannStepOrigin_self {E : Type*} (u : E) : riemannStepOrigin u u = fun _ ↦ u := by
  ext y; simp [riemannStepOrigin]

/-- Borel measurability of `riemannStepOrigin`. -/
lemma measurable_riemannStepOrigin {E : Type*} [MeasurableSpace E] (uLeft uRight : E) :
    Measurable (riemannStepOrigin uLeft uRight) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Essential boundedness ($L^\infty$) of `riemannStepOrigin`. -/
lemma memLp_top_riemannStepOrigin {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (uLeft uRight : E) :
    MemLp (riemannStepOrigin uLeft uRight) ∞ volume :=
  memLp_top_of_bound (measurable_riemannStepOrigin uLeft uRight).aestronglyMeasurable
    (max ‖uLeft‖ ‖uRight‖) (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [riemannStepOrigin]; split_ifs
      exacts [le_max_left _ _, le_max_right _ _])

/-- `riemannStepOrigin` is piecewise constant with jump locus $\{0\}$. -/
theorem isPiecewiseConstantWithFiniteJumps_riemannStepOrigin {E : Type*} [TopologicalSpace E]
    (uLeft uRight : E) :
    IsPiecewiseConstantWithFiniteJumps {(0 : ℝ)} (riemannStepOrigin uLeft uRight) := by
  refine ⟨fun a b _ hdisj ↦ ?_, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · have h0 : (0 : ℝ) ∉ Set.Ioo a b := fun h ↦ Set.disjoint_left.mp hdisj (by simp) h
    simp only [Set.mem_Ioo, not_and_or, not_lt] at h0
    rcases h0 with ha | hb
    · exact ⟨uRight, fun x hx ↦ by simp [riemannStepOrigin, not_lt.mpr (ha.trans hx.1.le)]⟩
    · exact ⟨uLeft, fun x hx ↦ by simp [riemannStepOrigin, hx.2.trans_le hb]⟩
  · rcases Finset.mem_singleton.mp hx₀ with rfl
    refine ⟨uLeft, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0); simp [riemannStepOrigin, hx]
  · rcases Finset.mem_singleton.mp hx₀ with rfl
    refine ⟨uRight, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [riemannStepOrigin, not_lt.mpr hx.le]

/-- Non-constant step witness for `riemannStepOrigin` in $\mathbb{R}^2$. -/
theorem riemannStepOrigin_neg_one_ne_two :
    riemannStepOrigin (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (-1) ≠
    riemannStepOrigin (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 2 := by
  intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num [riemannStepOrigin] at h0

/-- Compactly supported step perturbation $\frac{1}{2} \mathbf{1}_{(0, 1]} e_0$ with unit
distributional total variation. -/
noncomputable def counterPropStepProfile : ℝ → EuclideanSpace ℝ (Fin 2) :=
  Set.indicator (Set.Ioc (0 : ℝ) 1) fun _ ↦ (2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional equation for `counterPropStepProfile`. -/
lemma counterPropStepProfile_def :
    counterPropStepProfile = Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun _ ↦ (2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := rfl

/-- Zeroth coordinate evaluation of `counterPropStepProfile`. -/
@[simp, grind =]
lemma counterPropStepProfile_apply_zero (x : ℝ) :
    counterPropStepProfile x 0 = if 0 < x ∧ x ≤ 1 then 2⁻¹ else 0 := by
  by_cases hx : 0 < x ∧ x ≤ 1 <;> simp [counterPropStepProfile, hx]

/-- First coordinate of `counterPropStepProfile` vanishes identically. -/
@[simp, grind =]
lemma counterPropStepProfile_apply_one (x : ℝ) : counterPropStepProfile x 1 = 0 := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1 <;> simp [counterPropStepProfile, hx]

/-- `counterPropStepProfile` is integrable on $\mathbb{R}$. -/
theorem integrable_counterPropStepProfile : Integrable counterPropStepProfile volume :=
  (integrableOn_const (hs := by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

/-- The distributional total variation of `counterPropStepProfile` is at most $1$. -/
theorem distributionalTV_counterPropStepProfile_le :
    distributionalTV counterPropStepProfile ≤ ENNReal.ofReal 1 := by
  refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩; refine ENNReal.ofReal_le_ofReal ?_
  have heq : (fun x : ℝ ↦ inner ℝ (counterPropStepProfile x) (deriv φ x)) =
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (2⁻¹ : ℝ) * deriv (fun y ↦ φ y 0) x) := by
    ext x
    have hd : deriv (fun y ↦ φ y 0) x = deriv φ x 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt x
        (hφ.contDiff.differentiable one_ne_zero x).hasDerivAt).deriv
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1 <;>
      simp [counterPropStepProfile, hx, hd, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hd_cont : Continuous (deriv fun y ↦ φ y 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hφ.contDiff).continuous_deriv le_rfl
  rw [heq, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub' (fun y ↦ φ y 0) rfl
      (fun y _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
        hφ.contDiff).differentiable one_ne_zero y)) hd_cont.continuousOn]
  have h1 : |φ 1 0| ≤ 1 := by simpa using (PiLp.norm_apply_le (φ 1) 0).trans (hφ.norm_le_one 1)
  have h0 : |φ 0 0| ≤ 1 := by simpa using (PiLp.norm_apply_le (φ 0) 0).trans (hφ.norm_le_one 0)
  linarith [(abs_le.mp h1).2, (abs_le.mp h0).1]

/-- `counterPropStepProfile` is piecewise constant with finite jump locus $\{0, 1\}$. -/
theorem isPiecewiseConstantWithFiniteJumps_counterPropStepProfile :
    IsPiecewiseConstantWithFiniteJumps {(0 : ℝ), 1} counterPropStepProfile := by
  let c : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  refine ⟨fun a b _ hdisj ↦ ?_, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · have h0 : (0 : ℝ) ∉ Set.Ioo a b := fun h ↦ Set.disjoint_left.mp hdisj (by simp) h
    have h1 : (1 : ℝ) ∉ Set.Ioo a b := fun h ↦ Set.disjoint_left.mp hdisj (by simp) h
    simp only [Set.mem_Ioo, not_and_or, not_lt] at h0 h1
    rcases h0 with ha0 | hb0
    · rcases h1 with ha1 | hb1
      · exact ⟨0, fun x hx ↦ Set.indicator_of_notMem
          (fun hm : x ∈ Set.Ioc (0 : ℝ) 1 ↦ by linarith [hm.2, hx.1]) (fun _ ↦ c)⟩
      · exact ⟨c, fun x hx ↦ Set.indicator_of_mem
          (⟨ha0.trans_lt hx.1, hx.2.le.trans hb1⟩ : x ∈ Set.Ioc (0 : ℝ) 1) (fun _ ↦ c)⟩
    · exact ⟨0, fun x hx ↦ Set.indicator_of_notMem
        (fun hm : x ∈ Set.Ioc (0 : ℝ) 1 ↦ by linarith [hm.1, hx.2]) (fun _ ↦ c)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with rfl | rfl
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      exact (Set.indicator_of_notMem
        (fun hm : x ∈ Set.Ioc (0 : ℝ) 1 ↦ by linarith [hm.1]) (fun _ ↦ c)).symm
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact (Set.indicator_of_mem (⟨hx.1, hx.2.le⟩ : x ∈ Set.Ioc (0 : ℝ) 1) (fun _ ↦ c)).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with rfl | rfl
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact (Set.indicator_of_mem (⟨hx.1, hx.2.le⟩ : x ∈ Set.Ioc (0 : ℝ) 1) (fun _ ↦ c)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      exact (Set.indicator_of_notMem
        (fun hm : x ∈ Set.Ioc (0 : ℝ) 1 ↦ by linarith [hm.2]) (fun _ ↦ c)).symm

/-- Non-constant step witness: `counterPropStepProfile` distinguishes $-1$ and $1 / 2$. -/
theorem counterPropStepProfile_neg_one_ne_half :
    counterPropStepProfile (-1) ≠ counterPropStepProfile (1 / 2) := by
  intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num [counterPropStepProfile, Set.indicator] at h0

/-- Evolving `counterPropStepProfile` for unit time moves it strictly away from its initial state.
-/
theorem counterPropFlow_one_counterPropStepProfile_ne :
    counterPropFlow 1 counterPropStepProfile ≠ counterPropStepProfile := fun heq ↦ by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun heq (2⁻¹ : ℝ))
  simp only [counterPropFlow_apply_zero, counterPropStepProfile_apply_zero] at h; norm_num at h

/-- Negative non-vacuity witness for `IsPiecewiseConstantWithFiniteJumps`: the linear profile
$x \mapsto (x, 0)$ is not piecewise constant with respect to any finite jump set. -/
theorem not_isPiecewiseConstantWithFiniteJumps_linear (jumps : Finset ℝ) :
    ¬ IsPiecewiseConstantWithFiniteJumps jumps
      (fun x : ℝ ↦ WithLp.toLp 2 ![x, (0 : ℝ)]) := by
  intro h
  let M : ℝ := if hne : jumps.Nonempty then jumps.max' hne + 1 else 0
  have hdisj : Disjoint ↑jumps (Set.Ioo M (M + 3)) := Set.disjoint_left.mpr fun x hx hmem ↦ by
    have hne : jumps.Nonempty := ⟨x, hx⟩
    have hle : x ≤ jumps.max' hne := jumps.le_max' x hx
    have hM : M = jumps.max' hne + 1 := by simp [M, hne]
    linarith [hmem.1]
  have heq := h.eq_of_mem_Ioo_of_disjoint hdisj
    (x := M + 1) (y := M + 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0

/-- Non-tautology witness refuting `IsPiecewiseConstantWithFiniteJumps`. -/
theorem exists_not_isPiecewiseConstantWithFiniteJumps :
    ∃ (jumps : Finset ℝ) (u₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsPiecewiseConstantWithFiniteJumps jumps u₀ :=
  ⟨∅, fun x : ℝ ↦ WithLp.toLp 2 ![x, (0 : ℝ)], not_isPiecewiseConstantWithFiniteJumps_linear ∅⟩

end PiecewiseConstant

/-! ### Section 4: Self-Similar Two-Wave Riemann Fan and Short-Time Local Coincidence -/

section CounterPropRiemannFanSection

/-- Canonical self-similar two-wave Lax Riemann fan $W(u_-, u_+)(\xi)$ for `counterPropFlux` with
characteristic speeds $\lambda_0 = -1$ and $\lambda_1 = 1$, transitioning from $u_-$ ($\xi < -1$)
through $((u_+)_0, (u_-)_1)$ ($-1 \le \xi < 1$) to $u_+$ ($\xi \ge 1$). -/
noncomputable def counterPropRiemannFan (uLeft uRight : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (if ξ < -1 then uLeft 0 else uRight 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (if ξ < 1 then uLeft 1 else uRight 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional equation for `counterPropRiemannFan`. -/
lemma counterPropRiemannFan_def :
    counterPropRiemannFan = fun uLeft uRight ξ ↦
      (if ξ < -1 then uLeft 0 else uRight 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (if ξ < 1 then uLeft 1 else uRight 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- Pointwise evaluation of `counterPropRiemannFan`. -/
@[simp, grind =]
lemma counterPropRiemannFan_apply (uLeft uRight : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    counterPropRiemannFan uLeft uRight ξ =
      (if ξ < -1 then uLeft 0 else uRight 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (if ξ < 1 then uLeft 1 else uRight 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- For $\xi < -1$ (left of the $-1$-characteristic wave), `counterPropRiemannFan` equals $u_-$. -/
theorem counterPropRiemannFan_of_lt_neg_one (uLeft uRight : EuclideanSpace ℝ (Fin 2))
    {ξ : ℝ} (hξ : ξ < -1) : counterPropRiemannFan uLeft uRight ξ = uLeft := by
  have hξ1 : ξ < 1 := by linarith
  ext i; fin_cases i <;> simp [counterPropRiemannFan, hξ, hξ1]

/-- For $-1 \le \xi < 1$ (between the two characteristic waves), `counterPropRiemannFan` equals
the intermediate state $((u_+)_0, (u_-)_1)$. -/
theorem counterPropRiemannFan_of_mem_Ico (uLeft uRight : EuclideanSpace ℝ (Fin 2))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ico (-1 : ℝ) 1) :
    counterPropRiemannFan uLeft uRight ξ =
      uRight 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        uLeft 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h0 : ¬ ξ < -1 := not_lt.mpr hξ.1
  ext i; fin_cases i <;> simp [counterPropRiemannFan, h0, hξ.2]

/-- For $\xi > 1$ (right of the $+1$-characteristic wave), `counterPropRiemannFan` equals $u_+$. -/
theorem counterPropRiemannFan_of_gt_one (uLeft uRight : EuclideanSpace ℝ (Fin 2))
    {ξ : ℝ} (hξ : 1 < ξ) : counterPropRiemannFan uLeft uRight ξ = uRight := by
  have hξ0 : ¬ ξ < -1 := by linarith
  have hξ1 : ¬ ξ < 1 := by linarith
  ext i; fin_cases i <;> simp [counterPropRiemannFan, hξ0, hξ1]

/-- Equal left and right states yield a constant Riemann fan. -/
lemma counterPropRiemannFan_self (u : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    counterPropRiemannFan u u ξ = u := by ext i; fin_cases i <;> simp [counterPropRiemannFan]

/-- Pointwise norm bound on `counterPropRiemannFan` in terms of its left and right states. -/
theorem norm_counterPropRiemannFan_le (uLeft uRight : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    ‖counterPropRiemannFan uLeft uRight ξ‖ ≤ 2 * (‖uLeft‖ + ‖uRight‖) := by
  have h0 : |if ξ < -1 then uLeft 0 else uRight 0| ≤ ‖uLeft‖ + ‖uRight‖ := by
    split_ifs
    · linarith [Real.norm_eq_abs (uLeft 0) ▸ PiLp.norm_apply_le uLeft 0, norm_nonneg uRight]
    · linarith [Real.norm_eq_abs (uRight 0) ▸ PiLp.norm_apply_le uRight 0, norm_nonneg uLeft]
  have h1 : |if ξ < 1 then uLeft 1 else uRight 1| ≤ ‖uLeft‖ + ‖uRight‖ := by
    split_ifs
    · linarith [Real.norm_eq_abs (uLeft 1) ▸ PiLp.norm_apply_le uLeft 1, norm_nonneg uRight]
    · linarith [Real.norm_eq_abs (uRight 1) ▸ PiLp.norm_apply_le uRight 1, norm_nonneg uLeft]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]; linarith

/-- For every $t > 0$ and $x \in \mathbb{R}$, evaluating `counterPropRiemannFan` at $\xi = x / t$
coincides with `counterPropFlow` applied to `riemannStepOrigin` at $(t, x)$. -/
theorem counterPropRiemannFan_div_eq_counterPropFlow
    (uLeft uRight : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    counterPropRiemannFan uLeft uRight (x / t) =
      counterPropFlow t (riemannStepOrigin uLeft uRight) x := by
  have h0 : (x / t < -1) ↔ (x + t < 0) := by
    rw [div_lt_iff₀ ht]; constructor <;> intro h <;> linarith
  have h1 : (x / t < 1) ↔ (x - t < 0) := by
    rw [div_lt_iff₀ ht]; constructor <;> intro h <;> linarith
  simp only [counterPropRiemannFan, counterPropFlow, riemannStepOrigin, h0, h1]
  ext i; fin_cases i <;> split_ifs <;> simp

/-- The self-similar two-wave Riemann fan $(t, x) \mapsto W(u_-, u_+)(x / t)$ is a distributional
weak conservation solution of `counterPropFlux` on $(0, \infty) \times \mathbb{R}$. -/
theorem isWeakConservationSolutionOn_counterPropRiemannFan
    (uLeft uRight : EuclideanSpace ℝ (Fin 2)) :
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) counterPropFlux
      (fun p ↦ counterPropRiemannFan uLeft uRight (p.2 / p.1)) := by
  have hD : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hflow := isWeakConservationSolutionOn_counterPropFlow
    (memLp_top_riemannStepOrigin uLeft uRight)
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ counterPropRiemannFan uLeft uRight (p.2 / p.1))
      (fun p ↦ counterPropFlow p.1 (riemannStepOrigin uLeft uRight) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p hp ↦
    counterPropRiemannFan_div_eq_counterPropFlow uLeft uRight hp.1 p.2
  refine ⟨hflow.locallyIntegrableOn_state.congr
      (heq.symm.eventuallyEq_of_mem (self_mem_ae_restrict hD)),
    hflow.locallyIntegrableOn_flux.congr
      ((heq.symm.comp_left (g := counterPropFlux)).eventuallyEq_of_mem (self_mem_ae_restrict hD)),
    fun φ hφ ↦ (setIntegral_congr_fun hD fun p hp ↦ by
      dsimp only; rw [counterPropRiemannFan_div_eq_counterPropFlow uLeft uRight hp.1]).trans
      (hflow.weak_eq hφ)⟩

/-- For every convex entropy--entropy flux pair $(\eta, q)$ of `counterPropFlux`, the self-similar
two-wave Riemann fan $(t, x) \mapsto W(u_-, u_+)(x / t)$ satisfies the Lax entropy dissipation
inequality on $(0, \infty) \times \mathbb{R}$. -/
theorem satisfiesLaxEntropyIneqOn_counterPropRiemannFan
    (uLeft uRight : EuclideanSpace ℝ (Fin 2)) {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsLaxConvexEntropyPairOn Set.univ counterPropFlux η q) :
    SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
      (fun p ↦ counterPropRiemannFan uLeft uRight (p.2 / p.1)) := by
  have hD : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hflow := satisfiesLaxEntropyIneqOn_counterPropFlow
    (memLp_top_riemannStepOrigin uLeft uRight) hηq
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ counterPropRiemannFan uLeft uRight (p.2 / p.1))
      (fun p ↦ counterPropFlow p.1 (riemannStepOrigin uLeft uRight) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p hp ↦
    counterPropRiemannFan_div_eq_counterPropFlow uLeft uRight hp.1 p.2
  refine ⟨hflow.locallyIntegrableOn_entropy.congr
      ((heq.symm.comp_left (g := η)).eventuallyEq_of_mem (self_mem_ae_restrict hD)),
    hflow.locallyIntegrableOn_entropyFlux.congr
      ((heq.symm.comp_left (g := q)).eventuallyEq_of_mem (self_mem_ae_restrict hD)),
    fun φ hφ ↦ (hflow.entropy_ineq hφ).trans_eq
      (setIntegral_congr_fun hD fun p hp ↦ by
        dsimp only; rw [counterPropRiemannFan_div_eq_counterPropFlow uLeft uRight hp.1]).symm⟩

/-- Set-comprehension form of `satisfiesLaxEntropyIneqOn_counterPropRiemannFan` on
$\{p \in \mathbb{R} \times \mathbb{R} : 0 < p_1\}$. -/
theorem satisfiesLaxEntropyIneqOn_counterPropRiemannFan_halfSpace
    (uLeft uRight : EuclideanSpace ℝ (Fin 2)) {η q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hηq : IsLaxConvexEntropyPairOn Set.univ counterPropFlux η q) :
    SatisfiesLaxEntropyIneqOn {p : ℝ × ℝ | 0 < p.1} η q
      (fun p ↦ counterPropRiemannFan uLeft uRight (p.2 / p.1)) := by
  have hset : {p : ℝ × ℝ | 0 < p.1} = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by ext p; simp
  simpa only [hset] using satisfiesLaxEntropyIneqOn_counterPropRiemannFan uLeft uRight hηq

/-- Local jump coincidence for `counterPropFlow`: if $u_0$ agrees almost everywhere on
$\overline{B}(x_0, R_0)$ with the local step profile transitioning from $u_-$ ($x < x_0$) to
$u_+$ ($x \ge x_0$), then for every $t \in (0, R_0 / 2)$, `counterPropFlow t u₀` coincides almost
everywhere on $\overline{B}(x_0, R_0 / 2)$ with the centered self-similar Riemann wave fan
$x \mapsto W(u_-, u_+)((x - x_0) / t)$. -/
theorem counterPropFlow_ae_eq_riemannFan_of_localJump
    (uMinus uPlus : EuclideanSpace ℝ (Fin 2)) {x₀ R₀ : ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ R₀),
      u₀ x = if x < x₀ then uMinus else uPlus)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (R₀ / 2)) :
    ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R₀ / 2)),
      counterPropFlow t u₀ x = counterPropRiemannFan uMinus uPlus ((x - x₀) / t) := by
  have ht0 : 0 < t := ht.1
  have htR : t < R₀ / 2 := ht.2
  rw [ae_restrict_iff' measurableSet_closedBall] at hu₀ ⊢
  have hshift_pos : ∀ᵐ x ∂volume, x + t ∈ Metric.closedBall x₀ R₀ →
      u₀ (x + t) = if x + t < x₀ then uMinus else uPlus :=
    (quasiMeasurePreserving_add_right volume t).tendsto_ae.eventually hu₀
  have hshift_neg : ∀ᵐ x ∂volume, x - t ∈ Metric.closedBall x₀ R₀ →
      u₀ (x - t) = if x - t < x₀ then uMinus else uPlus := by
    simpa only [sub_eq_add_neg] using
      (quasiMeasurePreserving_add_right volume (-t)).tendsto_ae.eventually hu₀
  filter_upwards [hshift_pos, hshift_neg] with x hpos hneg hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  have hxp : x + t ∈ Metric.closedBall x₀ R₀ := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith
  have hxm : x - t ∈ Metric.closedBall x₀ R₀ := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith
  have h0 : ((x - x₀) / t < -1) ↔ (x + t < x₀) := by
    rw [div_lt_iff₀ ht0]; constructor <;> intro h <;> linarith
  have h1 : ((x - x₀) / t < 1) ↔ (x - t < x₀) := by
    rw [div_lt_iff₀ ht0]; constructor <;> intro h <;> linarith
  dsimp only [counterPropFlow, counterPropRiemannFan]
  rw [hpos hxp, hneg hxm]; simp only [h0, h1]
  ext i; fin_cases i <;> split_ifs <;> simp

/-- Short-time local Riemann wave-fan coincidence for `counterPropFlow`: for every finitely-jumped
piecewise-constant initial profile $u_0$ and every $x_0 \in \mathbb{R}$, there exist states
$u_-, u_+ \in \mathbb{R}^2$ and a radius $R > 0$ such that for all $t \in (0, R / 2)$,
`counterPropFlow t u₀` agrees almost everywhere on $\overline{B}(x_0, R / 2)$ with
$x \mapsto W(u_-, u_+)((x - x_0) / t)$. -/
theorem counterPropFlow_ae_eq_riemannFan_of_isPiecewiseConstantWithFiniteJumps {jumps : Finset ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hu₀ : IsPiecewiseConstantWithFiniteJumps jumps u₀)
    (x₀ : ℝ) :
    ∃ (uMinus uPlus : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) (R / 2),
        ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ (R / 2)),
          counterPropFlow t u₀ x = counterPropRiemannFan uMinus uPlus ((x - x₀) / t) := by
  obtain ⟨uMinus, uPlus, R, hR, hae⟩ := hu₀.exists_ae_eq_localJump x₀
  exact ⟨uMinus, uPlus, R, hR, fun t ht ↦
    counterPropFlow_ae_eq_riemannFan_of_localJump uMinus uPlus hae ht⟩

/-- Global Riemann wave-fan coincidence for a jump-free piecewise-constant profile: if $u_0$ has
empty jump set, then there exists $c \in \mathbb{R}^2$ such that for all $x_0, t \in \mathbb{R}$,
`counterPropFlow t u₀` coincides everywhere with $x \mapsto W(c, c)((x - x_0) / t) = c$. -/
theorem counterPropFlow_ae_eq_riemannFan_of_empty_jumps
    {u₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hu₀ : IsPiecewiseConstantWithFiniteJumps ∅ u₀) :
    ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x₀ t : ℝ,
      ∀ᵐ x ∂volume,
        counterPropFlow t u₀ x = counterPropRiemannFan c c ((x - x₀) / t) := by
  obtain ⟨c, hc⟩ := hu₀.exists_const_of_empty
  refine ⟨c, fun x₀ t ↦ Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [counterPropRiemannFan_self]; ext i; fin_cases i <;> simp [hc]

end CounterPropRiemannFanSection

/-! ### Section 5: Classical Parabolic Viscosity Conservation Solutions -/

section ViscousConservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {ε : ℝ} {u₀ : ℝ → E} {uε : ℝ → ℝ → E}

variable (F ε u₀ uε) in
/-- Classical parabolic viscosity solution $u^\varepsilon$ of
$\partial_t u^\varepsilon + \partial_x F(u^\varepsilon) = \varepsilon \partial_{xx} u^\varepsilon$
on $(0, \infty) \times \mathbb{R}$ with viscosity $\varepsilon > 0$, initial slice agreeing almost
everywhere with $u_0$, and strong $L^1_{\mathrm{loc}}(\mathbb{R})$ initial-trace attainment as
$t \to 0^+$. -/
def IsViscousConservationSolutionOn : Prop :=
  0 < ε ∧ ContDiffOn ℝ 2 (Function.uncurry uε) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    uε 0 =ᵐ[volume] u₀ ∧
    (∀ K : Set ℝ, IsCompact K →
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ uε t x - u₀ x) 1 (volume.restrict K))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ uε s x) t + deriv (fun y ↦ F (uε t y)) x = ε • deriv (deriv (uε t)) x

/-- Unfolding characterization of `IsViscousConservationSolutionOn`. -/
@[grind =]
lemma isViscousConservationSolutionOn_iff :
    IsViscousConservationSolutionOn F ε u₀ uε ↔
      0 < ε ∧ ContDiffOn ℝ 2 (Function.uncurry uε) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        uε 0 =ᵐ[volume] u₀ ∧
        (∀ K : Set ℝ, IsCompact K →
          Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ uε t x - u₀ x) 1 (volume.restrict K))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        ∀ t > 0, ∀ x : ℝ,
          deriv (fun s ↦ uε s x) t + deriv (fun y ↦ F (uε t y)) x =
            ε • deriv (deriv (uε t)) x := Iff.rfl

section ViscousProj
variable (h : IsViscousConservationSolutionOn F ε u₀ uε)
include h
/-- Positivity of the viscosity parameter $\varepsilon > 0$. -/
lemma IsViscousConservationSolutionOn.epsilon_pos : 0 < ε := h.1

/-- Joint $C^2$ regularity of a viscous solution on $(0, \infty) \times \mathbb{R}$. -/
lemma IsViscousConservationSolutionOn.contDiffOn :
    ContDiffOn ℝ 2 (Function.uncurry uε) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := h.2.1

/-- Spatial $C^2$ regularity of the time slice `uε t` at any positive time $t > 0$. -/
lemma IsViscousConservationSolutionOn.contDiff_slice {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (uε t) :=
  h.contDiffOn.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, trivial⟩

/-- Almost-everywhere agreement of the initial time slice with $u_0$. -/
lemma IsViscousConservationSolutionOn.ae_eq_zero : uε 0 =ᵐ[volume] u₀ := h.2.2.1

/-- Strong $L^1$ initial-trace convergence on any compact set $K$ as $t \to 0^+$. -/
lemma IsViscousConservationSolutionOn.tendsto_zero {K : Set ℝ} (hK : IsCompact K) :
    Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ uε t x - u₀ x) 1 (volume.restrict K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := h.2.2.2.1 K hK

/-- Pointwise satisfaction of the parabolic viscosity conservation PDE for $t > 0$. -/
lemma IsViscousConservationSolutionOn.pde_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ uε s x) t + deriv (fun y ↦ F (uε t y)) x = ε • deriv (deriv (uε t)) x :=
  h.2.2.2.2 t ht x
end ViscousProj

/-- Explicit stationary viscous boundary-layer profile
$u^\varepsilon(t, x) = e^{x / \varepsilon} e_1$ solving the parabolic `counterPropFlux` equation
for every $\varepsilon > 0$. -/
noncomputable def counterPropViscousExp (ε _ x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (x / ε) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional equation for `counterPropViscousExp`. -/
lemma counterPropViscousExp_def :
    counterPropViscousExp = fun ε _ x ↦
      Real.exp (x / ε) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- Zeroth coordinate of `counterPropViscousExp` vanishes identically. -/
@[simp, grind =]
lemma counterPropViscousExp_apply_zero (ε t x : ℝ) :
    counterPropViscousExp ε t x 0 = 0 := by simp [counterPropViscousExp]

/-- First coordinate of `counterPropViscousExp` equals $e^{x / \varepsilon}$. -/
@[simp, grind =]
lemma counterPropViscousExp_apply_one (ε t x : ℝ) :
    counterPropViscousExp ε t x 1 = Real.exp (x / ε) := by simp [counterPropViscousExp]

/-- For every $\varepsilon > 0$, `counterPropViscousExp ε` is a non-constant classical parabolic
viscosity solution of `counterPropFlux`. -/
theorem isViscousConservationSolutionOn_counterPropViscousExp {ε : ℝ} (hε : 0 < ε) :
    IsViscousConservationSolutionOn counterPropFlux ε
      (counterPropViscousExp ε 0) (counterPropViscousExp ε) := by
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine ⟨hε, ((Real.contDiff_exp.comp (contDiff_snd.div_const ε)).smul contDiff_const).contDiffOn,
    Filter.EventuallyEq.rfl, fun _ _ ↦ by simp [counterPropViscousExp], fun t _ x ↦ ?_⟩
  have hflux : ∀ y, counterPropFlux (counterPropViscousExp ε t y) =
      counterPropViscousExp ε t y := fun y ↦ by ext i; fin_cases i <;> simp
  have hd1 : ∀ y, HasDerivAt (fun z ↦ Real.exp (z / ε) • e1)
      ((ε⁻¹ * Real.exp (y / ε)) • e1) y := fun y ↦ by
    have h := (((hasDerivAt_id' y).div_const ε).exp).smul_const e1
    rwa [one_div, mul_comm] at h
  have hderiv1 : ∀ y, deriv (counterPropViscousExp ε t) y = (ε⁻¹ * Real.exp (y / ε)) • e1 :=
    fun y ↦ (hd1 y).deriv
  have hderiv2 : deriv (deriv (counterPropViscousExp ε t)) x =
      (ε⁻¹ * (ε⁻¹ * Real.exp (x / ε))) • e1 := by
    rw [show deriv (counterPropViscousExp ε t) = ε⁻¹ • fun y ↦ Real.exp (y / ε) • e1 from
      funext fun y ↦ by rw [hderiv1 y, Pi.smul_apply, smul_smul]]
    simpa [smul_smul] using ((hd1 x).const_smul ε⁻¹).deriv
  simp_rw [hflux]
  rw [show (fun s ↦ counterPropViscousExp ε s x) = fun _ ↦ counterPropViscousExp ε t x from rfl,
    deriv_const t (counterPropViscousExp ε t x), hderiv1 x, hderiv2, zero_add,
    smul_smul, mul_inv_cancel_left₀ hε.ne']

/-- Non-degenerate positive witness for `IsViscousConservationSolutionOn` in dimension $2$ using
`counterPropViscousExp` on `counterPropFlux`. -/
theorem exists_isViscousConservationSolutionOn :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
      (u₀ : ℝ → EuclideanSpace ℝ (Fin 2))
      (uε : {u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) // u 0 0 ≠ u 0 1}),
      IsViscousConservationSolutionOn F ε u₀ uε.val := by
  refine ⟨counterPropFlux, 1, counterPropViscousExp 1 0,
    ⟨counterPropViscousExp 1, fun h ↦ ?_⟩,
    isViscousConservationSolutionOn_counterPropViscousExp zero_lt_one⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [counterPropViscousExp_apply_one, Real.exp_zero, div_one] at h1
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Non-tautology witness refuting `IsViscousConservationSolutionOn` via negative viscosity. -/
theorem exists_not_isViscousConservationSolutionOn :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
      (u₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (uε : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsViscousConservationSolutionOn F ε u₀ uε :=
  ⟨counterPropFlux, -1, 0, fun _ _ ↦ 0, fun h ↦ by linarith [h.epsilon_pos]⟩

/-- Non-tautology witness refuting `IsViscousConservationSolutionOn` with strictly positive
viscosity $\varepsilon = 1 > 0$ (failing the parabolic PDE). -/
theorem exists_not_isViscousConservationSolutionOn_of_pos :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (uε : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsViscousConservationSolutionOn F 1 u₀ uε := by
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  refine ⟨0, fun _ ↦ 0, fun t _ ↦ t • e0, fun h ↦ ?_⟩
  have hpde := h.pde_eq zero_lt_one 0
  have hdt : deriv (fun s : ℝ ↦ s • e0) 1 = e0 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const e0).deriv
  have hdx : deriv (fun _ : ℝ ↦ (1 : ℝ) • e0) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) :=
    funext fun y ↦ deriv_const y _
  rw [hdt, hdx] at hpde
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpde
  simp [e0] at h0

end ViscousConservation

end MeasureTheory
