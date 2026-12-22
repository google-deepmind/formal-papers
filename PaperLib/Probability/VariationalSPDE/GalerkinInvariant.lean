module

public import PaperLib.Probability.VariationalSPDE.MonotoneCoercive
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Convergence
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Dirichlet
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Eigenbasis
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Eigenfunction
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Projection
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Faedo–Galerkin Projections and Weak-Limit Minty Identification

Deterministic operator-projection and weak-limit identification infrastructure for the
Faedo–Galerkin method in variational stochastic partial differential equations. Given a continuous
linear trial embedding $e : F \to_L V$ and a pivot projection $P_H : H \to_L H$, this module
constructs the Faedo–Galerkin projected drift $A_e : F \to F^*$ and projected diffusion
$B_{e, P_H} : F \to \mathcal{L}(U, H)$, proves uniform subspace-independent inheritance of
hemicontinuity, $c$-shifted dissipativity, Krylov–Rozovskii joint variational monotonicity,
Liu–Röckner local variational monotonicity, $p$-coercivity, and $(p - 1)$-growth under contractive
pivot projections ($\|P_H\| \le 1$), bridges `TauCeti.PDE.existsUnique_galerkinSolution` to global
$C^1$ autonomous linear Galerkin trajectories, exhibits non-contractive counterexamples when
$\|P_H\| > 1$, and establishes the integral Minty–Browder weak-limit drift identification theorem
on $\sigma$-finite measure spaces and separable Banach spaces.

## Main declarations

* `ProbabilityTheory.galerkinDrift`, `ProbabilityTheory.galerkinDiffusion`,
  `ProbabilityTheory.norm_galerkinDrift_le`: Faedo–Galerkin projected drift and diffusion operators
  and their algebraic/functorial calculus.
* `ContinuousLinearMap.IsHilbertSchmidt.comp_left`,
  `ProbabilityTheory.hilbertSchmidtNorm_comp_le_of_norm_le_one`: contractive left-composition
  stability and Hilbert–Schmidt norm contraction under $\|P_H\| \le 1$.
* `ProbabilityTheory.IsHemicontinuous.galerkinDrift`,
  `ProbabilityTheory.IsShiftedDissipative.galerkinDrift`,
  `ProbabilityTheory.IsVariationalMonotone.galerkin`,
  `ProbabilityTheory.IsLocallyVariationalMonotone.galerkin`,
  `ProbabilityTheory.IsVariationalCoercive.galerkin`,
  `ProbabilityTheory.IsVariationalCoercive.galerkin_isometry`,
  `ProbabilityTheory.HasVariationalGrowth.galerkinDrift`: uniform subspace-independent inheritance
  of variational SPDE hypotheses.
* `ProbabilityTheory.existsUnique_galerkinLinearTrajectory`,
  `ProbabilityTheory.not_isVariationalMonotone_galerkin_two_smul_id`,
  `ProbabilityTheory.not_isVariationalMonotone_galerkin_two_smul_id_euclideanFinTwo`,
  `ProbabilityTheory.isVariationalMonotone_galerkin_cubicAllenCahnDrift_const`,
  `ProbabilityTheory.isVariationalCoercive_galerkin_cubicAllenCahnDrift_const`: autonomous linear
  Galerkin $C^1$ solvability, non-contractive counterexamples, and cubic Allen–Cahn Galerkin
  specializations.
* `ProbabilityTheory.integrable_sub_apply_of_minty_dominated`,
  `ProbabilityTheory.integral_sub_apply_nonpos_of_minty`,
  `ProbabilityTheory.integral_sub_apply_eq_zero_of_minty`,
  `ProbabilityTheory.ae_eq_comp_of_forall_setIntegral_sub_apply_eq_zero`,
  `ProbabilityTheory.ae_eq_comp_of_integral_minty_indicator`,
  `ProbabilityTheory.ae_eq_const_iff_integral_minty_indicator`,
  `ProbabilityTheory.ae_eq_cubicAllenCahnDrift_restrict_Icc_iff`,
  `ProbabilityTheory.not_ae_eq_zero_cubicAllenCahnDrift_single_restrict_Icc`: integral
  Minty–Browder directional orthogonality, almost-everywhere functional identification on separable
  spaces, indicator Minty weak-limit identification, and concrete witnesses on
  `EuclideanSpace ℝ (Fin 2)` over `Measure.restrict volume (Set.Icc (0 : ℝ) 1)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal Topology

namespace ProbabilityTheory

/-! ### Faedo–Galerkin projected drift and diffusion operators -/

section GalerkinProjection

section Drift

variable {G F V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Given a continuous linear trial map $e : F \to_L V$ and a dual-valued drift operator
$A : V \to V^*$, the **Faedo–Galerkin projected drift** $A_e : F \to F^*$ evaluates at $x, y \in F$
via $\langle A_e(x), y \rangle = \langle A(e(x)), e(y) \rangle$. -/
def galerkinDrift (e : F →L[ℝ] V) (A : V → StrongDual ℝ V) (x : F) : StrongDual ℝ F :=
  (A (e x)).comp e

/-- Definitional formula $A_e(x) = A(e(x)) \circ e$ for `ProbabilityTheory.galerkinDrift`. -/
theorem galerkinDrift_def (e : F →L[ℝ] V) (A : V → StrongDual ℝ V) (x : F) :
    galerkinDrift e A x = (A (e x)).comp e := rfl

/-- Evaluation formula $\langle A_e(x), y \rangle = \langle A(e(x)), e(y) \rangle$ for
`ProbabilityTheory.galerkinDrift`. -/
@[simp, grind =]
theorem galerkinDrift_apply (e : F →L[ℝ] V) (A : V → StrongDual ℝ V) (x y : F) :
    galerkinDrift e A x y = A (e x) (e y) := rfl

/-- Projecting the zero drift operator yields the zero operator on $F$. -/
@[simp]
theorem galerkinDrift_zero (e : F →L[ℝ] V) :
    galerkinDrift e (0 : V → StrongDual ℝ V) = 0 := by
  ext x y; simp

/-- Pointwise addition of drifts commutes with `ProbabilityTheory.galerkinDrift`. -/
theorem galerkinDrift_add (e : F →L[ℝ] V) (A₁ A₂ : V → StrongDual ℝ V) :
    galerkinDrift e (A₁ + A₂) = galerkinDrift e A₁ + galerkinDrift e A₂ := by
  ext x y; simp

/-- Pointwise subtraction of drifts commutes with `ProbabilityTheory.galerkinDrift`. -/
theorem galerkinDrift_sub (e : F →L[ℝ] V) (A₁ A₂ : V → StrongDual ℝ V) :
    galerkinDrift e (A₁ - A₂) = galerkinDrift e A₁ - galerkinDrift e A₂ := by
  ext x y; simp

/-- Pointwise negation of a drift commutes with `ProbabilityTheory.galerkinDrift`. -/
theorem galerkinDrift_neg (e : F →L[ℝ] V) (A : V → StrongDual ℝ V) :
    galerkinDrift e (-A) = -galerkinDrift e A := by
  ext x y; simp

/-- Pointwise real scalar multiplication commutes with `ProbabilityTheory.galerkinDrift`. -/
theorem galerkinDrift_smul (e : F →L[ℝ] V) (r : ℝ) (A : V → StrongDual ℝ V) :
    galerkinDrift e (r • A) = r • galerkinDrift e A := by
  ext x y; simp

/-- Projecting a drift along the identity trial map leaves it unchanged. -/
@[simp]
theorem galerkinDrift_id (A : V → StrongDual ℝ V) :
    galerkinDrift (ContinuousLinearMap.id ℝ V) A = A := by
  ext x y; simp

/-- Contravariant composition law $(A_{e_1})_{e_2} = A_{e_1 \circ e_2}$ for nested trial maps. -/
theorem galerkinDrift_comp (e₁ : F →L[ℝ] V) (e₂ : G →L[ℝ] F) (A : V → StrongDual ℝ V) :
    galerkinDrift (e₁.comp e₂) A = galerkinDrift e₂ (galerkinDrift e₁ A) := by
  ext x y; simp

/-- Dual operator-norm bound $\|A_e(x)\|_{F^*} \le \|A(e(x))\|_{V^*} \|e\|$ for the projected
drift. -/
theorem norm_galerkinDrift_le (e : F →L[ℝ] V) (A : V → StrongDual ℝ V) (x : F) :
    ‖galerkinDrift e A x‖ ≤ ‖A (e x)‖ * ‖e‖ := by
  rw [galerkinDrift_def]
  exact ContinuousLinearMap.opNorm_comp_le (A (e x)) e

end Drift

section Diffusion

variable {G F V U H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Given a continuous linear trial map $e : F \to_L V$, a bounded linear pivot operator
$P_H : H \to_L H$, and a diffusion coefficient $B : V \to \mathcal{L}(U, H)$, the
**Faedo–Galerkin projected diffusion** $B_{e, P_H} : F \to \mathcal{L}(U, H)$ is defined by
$B_{e, P_H}(x) = P_H \circ B(e(x))$. -/
def galerkinDiffusion (e : F →L[ℝ] V) (P_H : H →L[ℝ] H) (B : V → (U →L[ℝ] H)) (x : F) :
    U →L[ℝ] H :=
  P_H.comp (B (e x))

/-- Evaluation formula $B_{e, P_H}(x) = P_H \circ B(e(x))$ for
`ProbabilityTheory.galerkinDiffusion`. -/
theorem galerkinDiffusion_apply (e : F →L[ℝ] V) (P_H : H →L[ℝ] H) (B : V → (U →L[ℝ] H)) (x : F) :
    galerkinDiffusion e P_H B x = P_H.comp (B (e x)) := rfl

/-- Pointwise evaluation $B_{e, P_H}(x)(u) = P_H(B(e(x))(u))$ for
`ProbabilityTheory.galerkinDiffusion`. -/
@[simp, grind =]
theorem galerkinDiffusion_apply_apply (e : F →L[ℝ] V) (P_H : H →L[ℝ] H)
    (B : V → (U →L[ℝ] H)) (x : F) (u : U) :
    galerkinDiffusion e P_H B x u = P_H (B (e x) u) := rfl

/-- Projecting the zero diffusion operator yields the zero operator on $F$. -/
@[simp]
theorem galerkinDiffusion_zero (e : F →L[ℝ] V) (P_H : H →L[ℝ] H) :
    galerkinDiffusion e P_H (0 : V → (U →L[ℝ] H)) = 0 := by
  ext x u; simp

/-- Pointwise addition of diffusions commutes with `ProbabilityTheory.galerkinDiffusion`. -/
theorem galerkinDiffusion_add (e : F →L[ℝ] V) (P_H : H →L[ℝ] H) (B₁ B₂ : V → (U →L[ℝ] H)) :
    galerkinDiffusion e P_H (B₁ + B₂) =
      galerkinDiffusion e P_H B₁ + galerkinDiffusion e P_H B₂ := by
  ext x u; simp

/-- Pointwise subtraction of diffusions commutes with `ProbabilityTheory.galerkinDiffusion`. -/
theorem galerkinDiffusion_sub (e : F →L[ℝ] V) (P_H : H →L[ℝ] H) (B₁ B₂ : V → (U →L[ℝ] H)) :
    galerkinDiffusion e P_H (B₁ - B₂) =
      galerkinDiffusion e P_H B₁ - galerkinDiffusion e P_H B₂ := by
  ext x u; simp

/-- Pointwise real scalar multiplication commutes with `ProbabilityTheory.galerkinDiffusion`. -/
theorem galerkinDiffusion_smul (e : F →L[ℝ] V) (P_H : H →L[ℝ] H) (r : ℝ)
    (B : V → (U →L[ℝ] H)) :
    galerkinDiffusion e P_H (r • B) = r • galerkinDiffusion e P_H B := by
  ext x u; simp

/-- Projecting a diffusion along the identity trial and pivot maps leaves it unchanged. -/
@[simp]
theorem galerkinDiffusion_id (B : V → (U →L[ℝ] H)) :
    galerkinDiffusion (ContinuousLinearMap.id ℝ V) (ContinuousLinearMap.id ℝ H) B = B := by
  ext x u; simp

/-- Composition law for nested Faedo–Galerkin diffusion projections. -/
theorem galerkinDiffusion_comp (e₁ : F →L[ℝ] V) (e₂ : G →L[ℝ] F) (P₁ P₂ : H →L[ℝ] H)
    (B : V → (U →L[ℝ] H)) :
    galerkinDiffusion (e₁.comp e₂) (P₂.comp P₁) B =
      galerkinDiffusion e₂ P₂ (galerkinDiffusion e₁ P₁ B) := by
  ext x u; simp

end Diffusion

end GalerkinProjection

/-! ### Uniform subspace-independent inheritance of variational hypotheses -/

section GalerkinInheritance

section DeterministicInheritance

variable {F V H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private lemma galerkinDrift_sub_apply_sub (e : F →L[ℝ] V) (A : V → StrongDual ℝ V) (x y : F) :
    (galerkinDrift e A x - galerkinDrift e A y) (x - y) = (A (e x) - A (e y)) (e x - e y) := by
  rw [sub_apply, galerkinDrift_apply, galerkinDrift_apply, e.map_sub, ← sub_apply]

/-- If $A : V \to V^*$ is hemicontinuous, then for every continuous linear map $e : F \to_L V$,
the projected drift $A_e : F \to F^*$ is hemicontinuous. -/
theorem IsHemicontinuous.galerkinDrift {A : V → StrongDual ℝ V} (hA : IsHemicontinuous A)
    (e : F →L[ℝ] V) : IsHemicontinuous (ProbabilityTheory.galerkinDrift e A) := by
  rw [isHemicontinuous_iff]
  intro x y z
  have hfun : (fun t : ℝ ↦ ProbabilityTheory.galerkinDrift e A (x + t • y) z) =
      fun t : ℝ ↦ A (e x + t • e y) (e z) := by
    ext t
    rw [galerkinDrift_apply, map_add, map_smul]
  rw [hfun]
  exact hA.continuous_eval_line (e x) (e y) (e z)

/-- If $A : V \to V^*$ is $c$-shifted dissipative relative to $\iota : V \to_L H$, then for every
continuous linear map $e : F \to_L V$, the projected drift $A_e$ is $c$-shifted dissipative
relative to $\iota \circ e$ with the identical constant $c$. -/
theorem IsShiftedDissipative.galerkinDrift {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V} {c : ℝ}
    (hA : IsShiftedDissipative ι A c) (e : F →L[ℝ] V) :
    IsShiftedDissipative (ι.comp e) (ProbabilityTheory.galerkinDrift e A) c := by
  rw [isShiftedDissipative_iff]
  intro x y
  rw [galerkinDrift_sub_apply_sub, ContinuousLinearMap.comp_apply, e.map_sub]
  exact hA.sub_apply_sub_le (e x) (e y)

/-- If $A : V \to V^*$ has variational $(p - 1)$-growth with constants $(p, C, M)$, then for every
continuous linear map $e : F \to_L V$, the projected drift $A_e : F \to F^*$ has variational
$(p - 1)$-growth with constants $(p, C \|e\|^p, M \|e\|)$. -/
theorem HasVariationalGrowth.galerkinDrift {A : V → StrongDual ℝ V} {p C M : ℝ}
    (hA : HasVariationalGrowth A p C M) (e : F →L[ℝ] V) :
    HasVariationalGrowth (ProbabilityTheory.galerkinDrift e A) p (C * ‖e‖ ^ p) (M * ‖e‖) := by
  rw [hasVariationalGrowth_iff]
  have hp1_pos : 0 < p - 1 := by linarith [hA.one_lt_exp]
  refine ⟨hA.one_lt_exp, mul_nonneg hA.nonneg_coeff (Real.rpow_nonneg (norm_nonneg e) p),
    mul_nonneg hA.nonneg_const (norm_nonneg e), fun x ↦ ?_⟩
  have hex_rpow : ‖e x‖ ^ (p - 1) ≤ ‖e‖ ^ (p - 1) * ‖x‖ ^ (p - 1) := by
    calc ‖e x‖ ^ (p - 1) ≤ (‖e‖ * ‖x‖) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (e.le_opNorm x) hp1_pos.le
      _ = ‖e‖ ^ (p - 1) * ‖x‖ ^ (p - 1) :=
          Real.mul_rpow (norm_nonneg e) (norm_nonneg x)
  have he_pow : ‖e‖ ^ (p - 1) * ‖e‖ = ‖e‖ ^ p := by
    have hp0 : p - 1 + 1 ≠ 0 := by linarith [hA.one_lt_exp]
    rw [← Real.rpow_add_one' (norm_nonneg e) hp0, sub_add_cancel]
  calc ‖ProbabilityTheory.galerkinDrift e A x‖
      ≤ ‖A (e x)‖ * ‖e‖ := norm_galerkinDrift_le e A x
    _ ≤ (C * ‖e x‖ ^ (p - 1) + M) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (hA.norm_le (e x)) (norm_nonneg e)
    _ ≤ (C * (‖e‖ ^ (p - 1) * ‖x‖ ^ (p - 1)) + M) * ‖e‖ :=
        mul_le_mul_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hex_rpow hA.nonneg_coeff) M)
          (norm_nonneg e)
    _ = C * (‖e‖ ^ (p - 1) * ‖e‖) * ‖x‖ ^ (p - 1) + M * ‖e‖ := by ring
    _ = C * ‖e‖ ^ p * ‖x‖ ^ (p - 1) + M * ‖e‖ := by rw [he_pow]

end DeterministicInheritance

section StochasticInheritance

variable {F V H U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Composing a Hilbert–Schmidt operator $T : U \to_L H$ on the left with a continuous linear
contraction $P_H : H \to_L H$ ($\|P_H\| \le 1$) does not increase the Hilbert–Schmidt norm:
$\|P_H \circ T\|_{\mathrm{HS}} \le \|T\|_{\mathrm{HS}}$. -/
theorem hilbertSchmidtNorm_comp_le_of_norm_le_one {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1)
    {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    (P_H.comp T).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  have hle := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le P_H T
    (ContinuousLinearMap.id ℝ U) b (hT.hilbertSchmidtEnergy_ne_top b)
  rw [ContinuousLinearMap.comp_id] at hle
  exact (hle.trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg P_H) T.hilbertSchmidtNorm_nonneg)
    ContinuousLinearMap.norm_id_le)).trans
    (mul_le_of_le_one_left T.hilbertSchmidtNorm_nonneg hP)

private lemma sq_hilbertSchmidtNorm_galerkinDiffusion_sub_le (e : F →L[ℝ] V)
    {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1) {B : V → (U →L[ℝ] H)}
    (hB : ∀ v : V, (B v).IsHilbertSchmidt) (x y : F) :
    (galerkinDiffusion e P_H B x - galerkinDiffusion e P_H B y).hilbertSchmidtNorm ^ 2 ≤
      (B (e x) - B (e y)).hilbertSchmidtNorm ^ 2 := by
  have hsub : galerkinDiffusion e P_H B x - galerkinDiffusion e P_H B y =
      P_H.comp (B (e x) - B (e y)) := by
    rw [galerkinDiffusion_apply, galerkinDiffusion_apply, ← ContinuousLinearMap.comp_sub]
  rw [hsub]
  exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (hilbertSchmidtNorm_comp_le_of_norm_le_one hP ((hB (e x)).sub (hB (e y)))) 2

/-- **Uniform Galerkin inheritance of joint variational monotonicity.** If $(A, B)$ satisfies
`ProbabilityTheory.IsVariationalMonotone` relative to $\iota$ with constant $c$, and
$P_H : H \to_L H$ satisfies $\|P_H\| \le 1$, then $(A_e, B_{e, P_H})$ satisfies
`ProbabilityTheory.IsVariationalMonotone` relative to $\iota \circ e$ with the **identical**
constant $c$. -/
theorem IsVariationalMonotone.galerkin {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {c : ℝ} (h : IsVariationalMonotone ι A B c)
    (e : F →L[ℝ] V) {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1) :
    IsVariationalMonotone (ι.comp e) (galerkinDrift e A) (galerkinDiffusion e P_H B) c := by
  rw [isVariationalMonotone_iff]
  refine ⟨fun x ↦ (h.isHilbertSchmidt (e x)).comp_left P_H, fun x y ↦ ?_⟩
  have hhs := sq_hilbertSchmidtNorm_galerkinDiffusion_sub_le e hP h.isHilbertSchmidt x y
  rw [galerkinDrift_sub_apply_sub, ContinuousLinearMap.comp_apply, e.map_sub]
  linarith [h.two_mul_sub_add_hilbertSchmidtNorm_sq_le (e x) (e y)]

/-- **Uniform Galerkin inheritance of local variational monotonicity.** If $(A, B)$ satisfies
`ProbabilityTheory.IsLocallyVariationalMonotone` relative to $\iota$ with parameters
$(c, \rho, \eta)$, and $\|P_H\| \le 1$, then $(A_e, B_{e, P_H})$ satisfies
`ProbabilityTheory.IsLocallyVariationalMonotone` relative to $\iota \circ e$ with parameters
$(c, \rho \circ e, \eta \circ e)$. -/
theorem IsLocallyVariationalMonotone.galerkin {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {c : ℝ} {ρ η : V → ℝ}
    (h : IsLocallyVariationalMonotone ι A B c ρ η)
    (e : F →L[ℝ] V) {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1) :
    IsLocallyVariationalMonotone (ι.comp e) (galerkinDrift e A) (galerkinDiffusion e P_H B)
      c (ρ ∘ e) (η ∘ e) := by
  rw [isLocallyVariationalMonotone_iff]
  refine ⟨fun x ↦ (h.isHilbertSchmidt (e x)).comp_left P_H,
    fun x ↦ h.rho_nonneg (e x), fun x ↦ h.eta_nonneg (e x), fun x y ↦ ?_⟩
  have hhs := sq_hilbertSchmidtNorm_galerkinDiffusion_sub_le e hP h.isHilbertSchmidt x y
  rw [galerkinDrift_sub_apply_sub, ContinuousLinearMap.comp_apply, e.map_sub]
  simp only [Function.comp_apply]
  linarith [h.two_mul_sub_add_hilbertSchmidtNorm_sq_le (e x) (e y)]

/-- **Uniform Galerkin inheritance of joint variational $p$-coercivity.** If $(A, B)$ satisfies
`ProbabilityTheory.IsVariationalCoercive` relative to $\iota$ with parameters $(p, \alpha, c, K)$,
$\|P_H\| \le 1$, and $\gamma \|x\| \le \|e(x)\|$ for all $x \in F$ with $\gamma > 0$, then
$(A_e, B_{e, P_H})$ satisfies `ProbabilityTheory.IsVariationalCoercive` relative to
$\iota \circ e$ with parameters $(p, \alpha \gamma^p, c, K)$. -/
theorem IsVariationalCoercive.galerkin {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {p α c K : ℝ} (h : IsVariationalCoercive ι A B p α c K)
    (e : F →L[ℝ] V) {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (he_low : ∀ x : F, γ * ‖x‖ ≤ ‖e x‖) :
    IsVariationalCoercive (ι.comp e) (galerkinDrift e A) (galerkinDiffusion e P_H B)
      p (α * γ ^ p) c K := by
  rw [isVariationalCoercive_iff]
  have hp_nonneg : 0 ≤ p := by linarith [h.one_lt_exp]
  refine ⟨h.one_lt_exp, mul_pos h.alpha_pos (Real.rpow_pos_of_pos hγ p),
    fun x ↦ (h.isHilbertSchmidt (e x)).comp_left P_H, fun x ↦ ?_⟩
  have hhs_le : (galerkinDiffusion e P_H B x).hilbertSchmidtNorm ^ 2 ≤
      (B (e x)).hilbertSchmidtNorm ^ 2 := by
    rw [galerkinDiffusion_apply]
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hilbertSchmidtNorm_comp_le_of_norm_le_one hP (h.isHilbertSchmidt (e x))) 2
  have hrpow_le : α * γ ^ p * ‖x‖ ^ p ≤ α * ‖e x‖ ^ p := by
    have h1 : (γ * ‖x‖) ^ p ≤ ‖e x‖ ^ p :=
      Real.rpow_le_rpow (mul_nonneg hγ.le (norm_nonneg x)) (he_low x) hp_nonneg
    rw [Real.mul_rpow hγ.le (norm_nonneg x)] at h1
    calc α * γ ^ p * ‖x‖ ^ p = α * (γ ^ p * ‖x‖ ^ p) := mul_assoc _ _ _
      _ ≤ α * ‖e x‖ ^ p := mul_le_mul_of_nonneg_left h1 h.alpha_pos.le
  rw [galerkinDrift_apply, ContinuousLinearMap.comp_apply]
  linarith [h.coercive_bound (e x)]

/-- When $e : F \to_L V$ is an isometric embedding and $\|P_H\| \le 1$,
`ProbabilityTheory.IsVariationalCoercive` transfers to $(A_e, B_{e, P_H})$ with the **identical**
parameters $(p, \alpha, c, K)$. -/
theorem IsVariationalCoercive.galerkin_isometry {ι : V →L[ℝ] H} {A : V → StrongDual ℝ V}
    {B : V → (U →L[ℝ] H)} {p α c K : ℝ} (h : IsVariationalCoercive ι A B p α c K)
    {e : F →L[ℝ] V} (he : Isometry e) {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1) :
    IsVariationalCoercive (ι.comp e) (galerkinDrift e A) (galerkinDiffusion e P_H B)
      p α c K := by
  simpa only [Real.one_rpow, mul_one] using
    h.galerkin e hP zero_lt_one fun x ↦ by rw [one_mul, he.norm_map_of_map_zero e.map_zero]

end StochasticInheritance

/-! ### Autonomous linear Galerkin solvability, non-contractive counterexamples, and Allen–Cahn -/

section LinearGalerkinAndCounterexamples

/-- **Global $C^1$ solvability of autonomous linear Galerkin trajectories.** If $F$ is
finite-dimensional, $\iota \circ e$ is injective, $L : V \to_L V^*$ is a bounded linear energy
operator, and $f : \mathbb{R} \to V^*$ is continuous, then for every $x_0 \in F$ and
$t_0 \in \mathbb{R}$ there exists a unique $C^1$ trajectory $u : \mathbb{R} \to F$ with
$u(t_0) = x_0$ satisfying
$\langle (\iota \circ e)(u'(t)), (\iota \circ e)(y) \rangle =
\langle (-L)_e(u(t)), y \rangle + \langle f(t), e(y) \rangle$ for all $t \in \mathbb{R}$ and
$y \in F$. -/
theorem existsUnique_galerkinLinearTrajectory
    {F V H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (e : F →L[ℝ] V) (he : Function.Injective (ι.comp e))
    (L : V →L[ℝ] StrongDual ℝ V) {f : ℝ → StrongDual ℝ V} (hf : Continuous f)
    (x₀ : F) (t₀ : ℝ) :
    ∃! u : ℝ → F, u t₀ = x₀ ∧ ContDiff ℝ 1 u ∧ ∀ t : ℝ, ∀ y : F,
      ⟪(ι.comp e) (deriv u t), (ι.comp e) y⟫_ℝ =
        galerkinDrift e (fun v ↦ -L v) (u t) y + f t (e y) := by
  have heq : ∀ u : ℝ → F,
      (∀ t : ℝ, ∀ y : F, ⟪(ι.comp e) (deriv u t), (ι.comp e) y⟫_ℝ =
        galerkinDrift e (fun v ↦ -L v) (u t) y + f t (e y)) ↔
      (∀ t : ℝ, ∀ y : F, ⟪ι (e (deriv u t)), ι (e y)⟫_ℝ + L (e (u t)) (e y) = f t (e y)) := by
    intro u
    refine forall₂_congr fun t y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, galerkinDrift_apply, neg_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simpa only [heq] using TauCeti.PDE.existsUnique_galerkinSolution ι L e he hf x₀ t₀

private lemma hilbertSchmidtNorm_real_eq_norm_apply_one (T : ℝ →L[ℝ] ℝ) :
    T.hilbertSchmidtNorm = ‖T 1‖ := by
  rw [T.hilbertSchmidtNorm_eq_sqrt (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  simp [ENNReal.toReal_pow, Real.sqrt_sq_eq_abs]

/-- On $V = H = U = \mathbb{R}$ with $\iota = \mathrm{Id}_{\mathbb{R}}$, $A = 0$, and
$B(x) = x \, \mathrm{Id}_{\mathbb{R}}$, the pair $(A, B)$ satisfies joint variational monotonicity
with constant $c = 1$. -/
theorem isVariationalMonotone_smul_id_real :
    IsVariationalMonotone (ContinuousLinearMap.id ℝ ℝ)
      (0 : ℝ → StrongDual ℝ ℝ)
      (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ) 1 := by
  rw [isVariationalMonotone_iff]
  refine ⟨fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _, fun u v ↦ ?_⟩
  rw [← sub_smul, hilbertSchmidtNorm_real_eq_norm_apply_one]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Sharpness of the contraction hypothesis $\|P_H\| \le 1$ on $\mathbb{R}$.** For $A = 0$ and
$B(x) = x \, \mathrm{Id}_{\mathbb{R}}$, $(A, B)$ satisfies `ProbabilityTheory.IsVariationalMonotone`
with $c = 1$, whereas under the non-contractive operator $P_H = 2 \, \mathrm{Id}_{\mathbb{R}}$
($\|P_H\| = 2 > 1$), $(A_{\mathrm{Id}}, B_{\mathrm{Id}, 2\,\mathrm{Id}})$ violates
`ProbabilityTheory.IsVariationalMonotone` with $c = 1$. -/
theorem not_isVariationalMonotone_galerkin_two_smul_id :
    ¬ IsVariationalMonotone
        ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ))
        (galerkinDrift (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ → StrongDual ℝ ℝ))
        (galerkinDiffusion (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ)) 1 := by
  rw [isVariationalMonotone_iff]
  rintro ⟨-, h⟩
  have h10 := h 1 0
  have hdiff :
      (galerkinDiffusion (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ) 1 -
        galerkinDiffusion (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ) 0).hilbertSchmidtNorm = 2 := by
    rw [hilbertSchmidtNorm_real_eq_norm_apply_one]
    simp
  rw [hdiff] at h10
  simp at h10

private lemma sq_hilbertSchmidtNorm_id_euclideanFinTwo :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm ^ 2 = 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  rw [(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).sq_hilbertSchmidtNorm b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  have hnorm (i : Fin 2) : ‖b i‖ₑ = 1 := by
    rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one]
  simp only [ContinuousLinearMap.id_apply, hnorm, one_pow, Fin.sum_univ_two, ENNReal.toReal_add,
    ENNReal.one_ne_top, ne_eq, not_false_eq_true, ENNReal.toReal_one]
  norm_num

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: with $A = 0$ and
$B(x) = \langle e_0, x \rangle \, \mathrm{Id}_{\mathbb{R}^2}$, $(A, B)$ satisfies joint variational
monotonicity with constant $c = 2$. -/
theorem isVariationalMonotone_inner_single_id_euclideanFinTwo :
    IsVariationalMonotone (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 2 := by
  rw [isVariationalMonotone_iff]
  refine ⟨fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _, fun u v ↦ ?_⟩
  have hnorm_e : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hzero :
      ((0 : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) u -
        (0 : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) v) (u - v) =
        0 := by simp
  rw [hzero, mul_zero, zero_add, ← sub_smul, ← inner_sub_right,
    ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
    sq_hilbertSchmidtNorm_id_euclideanFinTwo, ContinuousLinearMap.id_apply, Real.norm_eq_abs,
    sq_abs, mul_comm]
  have hcs := abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (u - v)
  rw [hnorm_e, one_mul] at hcs
  have hsq : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), u - v⟫_ℝ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  linarith

/-- Non-contractive counterexample on `EuclideanSpace ℝ (Fin 2)`: projecting
$B(x) = \langle e_0, x \rangle \, \mathrm{Id}_{\mathbb{R}^2}$ by the non-contraction
$P_H = 2 \, \mathrm{Id}_{\mathbb{R}^2}$ breaks joint variational monotonicity at $c = 2$. -/
theorem not_isVariationalMonotone_galerkin_two_smul_id_euclideanFinTwo :
    ¬ IsVariationalMonotone
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))
        (galerkinDrift (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (0 : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))))
        (galerkinDiffusion (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (fun x : EuclideanSpace ℝ (Fin 2) ↦
            ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) 2 := by
  rw [isVariationalMonotone_iff]
  rintro ⟨-, h⟩
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hstep := h e₀ 0
  have hnorm_e : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single, norm_one]
  have hdiff_eq :
      galerkinDiffusion (ContinuousLinearMap.id ℝ E) ((2 : ℝ) • ContinuousLinearMap.id ℝ E)
        (fun x : E ↦ ⟪e₀, x⟫_ℝ • ContinuousLinearMap.id ℝ E) e₀ -
      galerkinDiffusion (ContinuousLinearMap.id ℝ E) ((2 : ℝ) • ContinuousLinearMap.id ℝ E)
        (fun x : E ↦ ⟪e₀, x⟫_ℝ • ContinuousLinearMap.id ℝ E) 0 =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    ext u i
    simp [hnorm_e]
  have hzero_drift :
      (galerkinDrift (ContinuousLinearMap.id ℝ E) (0 : E → StrongDual ℝ E) e₀ -
        galerkinDrift (ContinuousLinearMap.id ℝ E) (0 : E → StrongDual ℝ E) 0)
        (e₀ - 0) = 0 := by simp
  rw [hzero_drift, hdiff_eq, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
    sq_hilbertSchmidtNorm_id_euclideanFinTwo] at hstep
  simp only [mul_zero, zero_add, Real.norm_eq_abs, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, sub_zero, hnorm_e] at hstep
  norm_num at hstep

/-- **Positive Galerkin specialization for the cubic Allen–Cahn drift (monotonicity).** For
$\kappa \ge 0$, any trial map $e : F \to_L H$, any contraction $P_H : H \to_L H$ ($\|P_H\| \le 1$),
and any constant $B_0 \in \mathcal{L}_2(U, H)$, the Galerkin pair
$((A_{\lambda, \kappa})_e, (B_0)_{e, P_H})$ satisfies joint variational monotonicity relative to $e$
with constant $2 \lambda$. -/
theorem isVariationalMonotone_galerkin_cubicAllenCahnDrift_const
    {F H U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {lam kap : ℝ} (hkap : 0 ≤ kap) (e : F →L[ℝ] H) {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1)
    {B₀ : U →L[ℝ] H} (hB₀ : B₀.IsHilbertSchmidt) :
    IsVariationalMonotone e (galerkinDrift e (cubicAllenCahnDrift lam kap))
      (galerkinDiffusion e P_H (fun _ ↦ B₀)) (2 * lam) := by
  simpa only [ContinuousLinearMap.id_comp] using
    (isVariationalMonotone_cubicAllenCahnDrift_const hkap hB₀).galerkin e hP

/-- **Positive Galerkin specialization for the cubic Allen–Cahn drift ($4$-coercivity).** For
$\kappa > 0$, an isometric embedding $e : F \to_L H$, a contraction $P_H : H \to_L H$
($\|P_H\| \le 1$), and constant $B_0 \in \mathcal{L}_2(U, H)$, the Galerkin pair
$((A_{\lambda, \kappa})_e, (B_0)_{e, P_H})$ satisfies joint variational $4$-coercivity relative to
$e$ with identical parameters $(4, \kappa, 2 \lambda, \|B_0\|_{\mathrm{HS}}^2 + \kappa)$. -/
theorem isVariationalCoercive_galerkin_cubicAllenCahnDrift_const
    {F H U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {lam kap : ℝ} (hkap : 0 < kap) {e : F →L[ℝ] H} (he : Isometry e)
    {P_H : H →L[ℝ] H} (hP : ‖P_H‖ ≤ 1) {B₀ : U →L[ℝ] H} (hB₀ : B₀.IsHilbertSchmidt) :
    IsVariationalCoercive e (galerkinDrift e (cubicAllenCahnDrift lam kap))
      (galerkinDiffusion e P_H (fun _ ↦ B₀)) 4 kap (2 * lam) (B₀.hilbertSchmidtNorm ^ 2 + kap) := by
  simpa only [ContinuousLinearMap.id_comp] using
    (isVariationalCoercive_cubicAllenCahnDrift_const hkap hB₀).galerkin_isometry he hP

end LinearGalerkinAndCounterexamples

end GalerkinInheritance

/-! ### Integral Minty–Browder identification of weak drift limits -/

section WeakLimitMinty

section DirectionalMinty

variable {Z : Type*} {mZ : MeasurableSpace Z} {μ : Measure Z}
  {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private lemma tendsto_sub_apply_invAddOne {A : V → StrongDual ℝ V} (hhemi : IsHemicontinuous A)
    (XBar : Z → V) (ξBar : Z → StrongDual ℝ V) (ψ : Z → V) (z : Z) :
    Tendsto (fun n : ℕ ↦ (A (XBar z + (1 / ((n : ℝ) + 1)) • ψ z) - ξBar z) (ψ z))
      atTop (𝓝 ((A (XBar z) - ξBar z) (ψ z))) := by
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hc_line : Continuous fun t : ℝ ↦ (A (XBar z + t • ψ z) - ξBar z) (ψ z) := by
    simp only [sub_apply]
    exact (hhemi.continuous_eval_line (XBar z) (ψ z) (ψ z)).sub continuous_const
  have hlim : Tendsto (fun n : ℕ ↦ (A (XBar z + εSeq n • ψ z) - ξBar z) (ψ z))
      atTop (𝓝 ((A (XBar z + (0 : ℝ) • ψ z) - ξBar z) (ψ z))) :=
    (hc_line.continuousAt (x := 0)).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [εSeq, zero_smul, add_zero] using hlim

/-- Pointwise hemicontinuity along $\varepsilon_n = \frac{1}{n + 1}$ and uniform integrable
domination on $(0, 1]$ imply $\mu$-integrability of the limit pairing
$z \mapsto \langle A(\bar{X}(z)) - \bar{\xi}(z), \psi(z) \rangle$. -/
theorem integrable_sub_apply_of_minty_dominated
    {A : V → StrongDual ℝ V} (hhemi : IsHemicontinuous A)
    (XBar : Z → V) (ξBar : Z → StrongDual ℝ V) (ψ : Z → V)
    {g : Z → ℝ} (hg_int : Integrable g μ)
    (hg_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᵐ z ∂μ, |(A (XBar z + ε • ψ z) - ξBar z) (ψ z)| ≤ g z)
    (h_meas0 : AEStronglyMeasurable (fun z ↦ (A (XBar z) - ξBar z) (ψ z)) μ) :
    Integrable (fun z ↦ (A (XBar z) - ξBar z) (ψ z)) μ := by
  refine hg_int.mono' h_meas0 ?_
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ hg_bound (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    (by simpa using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n))] with z hzb
  rw [Real.norm_eq_abs]
  have habs_lim :
      Tendsto (fun n : ℕ ↦ |(A (XBar z + (1 / ((n : ℝ) + 1)) • ψ z) - ξBar z) (ψ z)|)
        atTop (𝓝 |(A (XBar z) - ξBar z) (ψ z)|) :=
    continuous_abs.continuousAt.tendsto.comp (tendsto_sub_apply_invAddOne hhemi XBar ξBar ψ z)
  exact le_of_tendsto_of_tendsto' habs_lim tendsto_const_nhds hzb

/-- **Directional integral Minty–Browder inequality.** If $A : V \to V^*$ is hemicontinuous and the
perturbed pairings along $\bar{X} + \varepsilon \psi$ satisfy the integrated $c$-shifted Minty
inequality and dominated convergence bound for $\varepsilon \in (0, 1]$, then
$\int_Z \langle A(\bar{X}(z)) - \bar{\xi}(z), \psi(z) \rangle \,\mathrm{d}\mu(z) \le 0$. -/
theorem integral_sub_apply_nonpos_of_minty
    (ι : V →L[ℝ] H) {A : V → StrongDual ℝ V} (hhemi : IsHemicontinuous A) (c : ℝ)
    (XBar : Z → V) (ξBar : Z → StrongDual ℝ V) (ψ : Z → V)
    (h_eps_int : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun z ↦ (A (XBar z + ε • ψ z) - ξBar z) (ψ z)) μ)
    (h_minty : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ z, (A (XBar z + ε • ψ z) - ξBar z) (ε • ψ z) ∂μ ≤
        ∫ z, c * ‖ι (ε • ψ z)‖ ^ 2 ∂μ)
    {g : Z → ℝ} (hg_int : Integrable g μ)
    (hg_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᵐ z ∂μ, |(A (XBar z + ε • ψ z) - ξBar z) (ψ z)| ≤ g z) :
    ∫ z, (A (XBar z) - ξBar z) (ψ z) ∂μ ≤ 0 := by
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hstep (n : ℕ) :
      ∫ z, (A (XBar z + εSeq n • ψ z) - ξBar z) (ψ z) ∂μ ≤
        εSeq n * (c * ∫ z, ‖ι (ψ z)‖ ^ 2 ∂μ) := by
    have hm := h_minty (εSeq n) Nat.one_div_pos_of_nat
      (by simpa [εSeq] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n))
    have hlhs :
        (∫ z, (A (XBar z + εSeq n • ψ z) - ξBar z) (εSeq n • ψ z) ∂μ) =
          εSeq n * ∫ z, (A (XBar z + εSeq n • ψ z) - ξBar z) (ψ z) ∂μ := by
      simp_rw [map_smul, smul_eq_mul]
      exact integral_const_mul _ _
    have hrhs :
        (∫ z, c * ‖ι (εSeq n • ψ z)‖ ^ 2 ∂μ) =
          εSeq n * (εSeq n * (c * ∫ z, ‖ι (ψ z)‖ ^ 2 ∂μ)) := by
      have hfun : (fun z ↦ c * ‖ι (εSeq n • ψ z)‖ ^ 2) =
          fun z ↦ (εSeq n * (εSeq n * c)) * ‖ι (ψ z)‖ ^ 2 := by
        ext z
        rw [ι.map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hfun, integral_const_mul]
      ring
    rw [hlhs, hrhs] at hm
    exact le_of_mul_le_mul_left hm Nat.one_div_pos_of_nat
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ z, (A (XBar z + εSeq n • ψ z) - ξBar z) (ψ z) ∂μ)
        atTop (𝓝 (∫ z, (A (XBar z) - ξBar z) (ψ z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ Integrable.aestronglyMeasurable <| h_eps_int (εSeq n) Nat.one_div_pos_of_nat
        (by simpa [εSeq] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)))
      hg_int (fun n ↦ ?_)
      (Eventually.of_forall (tendsto_sub_apply_invAddOne hhemi XBar ξBar ψ))
    filter_upwards [hg_bound (εSeq n) Nat.one_div_pos_of_nat
      (by simpa [εSeq] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n))] with z hz
    rwa [Real.norm_eq_abs]
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ εSeq n * (c * ∫ z, ‖ι (ψ z)‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa using hε_tendsto.mul_const (c * ∫ z, ‖ι (ψ z)‖ ^ 2 ∂μ)
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hstep)

/-- **Bilateral integral Minty–Browder orthogonality.** If the directional Minty–Browder
hypotheses hold in both directions $+\psi$ and $-\psi$, then
$\int_Z \langle A(\bar{X}(z)) - \bar{\xi}(z), \psi(z) \rangle \,\mathrm{d}\mu(z) = 0$. -/
theorem integral_sub_apply_eq_zero_of_minty
    (ι : V →L[ℝ] H) {A : V → StrongDual ℝ V} (hhemi : IsHemicontinuous A) (c : ℝ)
    (XBar : Z → V) (ξBar : Z → StrongDual ℝ V) (ψ : Z → V)
    (h_pos_int : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun z ↦ (A (XBar z + ε • ψ z) - ξBar z) (ψ z)) μ)
    (h_pos_minty : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ z, (A (XBar z + ε • ψ z) - ξBar z) (ε • ψ z) ∂μ ≤
        ∫ z, c * ‖ι (ε • ψ z)‖ ^ 2 ∂μ)
    {g₁ : Z → ℝ} (hg₁Int : Integrable g₁ μ)
    (hg₁Bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᵐ z ∂μ, |(A (XBar z + ε • ψ z) - ξBar z) (ψ z)| ≤ g₁ z)
    (h_neg_int : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun z ↦ (A (XBar z + ε • (-ψ z)) - ξBar z) (-ψ z)) μ)
    (h_neg_minty : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ z, (A (XBar z + ε • (-ψ z)) - ξBar z) (ε • (-ψ z)) ∂μ ≤
        ∫ z, c * ‖ι (ε • (-ψ z))‖ ^ 2 ∂μ)
    {g₂ : Z → ℝ} (hg₂Int : Integrable g₂ μ)
    (hg₂Bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᵐ z ∂μ, |(A (XBar z + ε • (-ψ z)) - ξBar z) (-ψ z)| ≤ g₂ z) :
    ∫ z, (A (XBar z) - ξBar z) (ψ z) ∂μ = 0 := by
  have hle := integral_sub_apply_nonpos_of_minty ι hhemi c XBar ξBar ψ
    h_pos_int h_pos_minty hg₁Int hg₁Bound
  have hge := integral_sub_apply_nonpos_of_minty ι hhemi c XBar ξBar (-ψ)
    h_neg_int h_neg_minty hg₂Int hg₂Bound
  have hneg_eq :
      (∫ z, (A (XBar z) - ξBar z) ((-ψ) z) ∂μ) =
        -∫ z, (A (XBar z) - ξBar z) (ψ z) ∂μ := by
    simp_rw [Pi.neg_apply, map_neg]
    exact integral_neg _
  linarith

end DirectionalMinty

section SeparableIdentification

variable {Z : Type*} {mZ : MeasurableSpace Z} {μ : Measure Z} [SigmaFinite μ]
  {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Almost-everywhere functional identification on separable spaces.** On a $\sigma$-finite
measure space $(Z, \mu)$ and a separable real normed space $V$, if for every $w \in V$ and every
finite-measure measurable set $S \subseteq Z$ ($\mu(S) < \infty$) the pairing
$z \mapsto \langle A(\bar{X}(z)) - \bar{\xi}(z), w \rangle$ is integrable on $S$ with vanishing
set integral $\int_S \langle A(\bar{X}(z)) - \bar{\xi}(z), w \rangle \,\mathrm{d}\mu(z) = 0$, then
$\bar{\xi}(z) = A(\bar{X}(z))$ in $V^*$ for $\mu$-almost every $z \in Z$. -/
theorem ae_eq_comp_of_forall_setIntegral_sub_apply_eq_zero
    (A : V → StrongDual ℝ V) (XBar : Z → V) (ξBar : Z → StrongDual ℝ V)
    (h_int : ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
      IntegrableOn (fun z ↦ (A (XBar z) - ξBar z) w) S μ)
    (h_zero : ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
      ∫ z in S, (A (XBar z) - ξBar z) w ∂μ = 0) :
    ∀ᵐ z ∂μ, ξBar z = A (XBar z) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
  have hae_w (w : V) : ∀ᵐ z ∂μ, (A (XBar z) - ξBar z) w = 0 :=
    ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (h_int w) (h_zero w)
  have hae_D : ∀ᵐ z ∂μ, ∀ w ∈ D, ξBar z w = A (XBar z) w := by
    rw [ae_ball_iff hD_count]
    intro w _
    filter_upwards [hae_w w] with z hz
    rw [sub_apply, sub_eq_zero] at hz
    exact hz.symm
  filter_upwards [hae_D] with z hz
  exact DFunLike.ext' <|
    (ξBar z).continuous.ext_on hD_dense (A (XBar z)).continuous hz

/-- **End-to-end Integral Minty–Browder Weak-Limit Identification Theorem.** On a $\sigma$-finite
measure space $(Z, \mu)$ and a separable real normed space $V$, if $A : V \to V^*$ is
hemicontinuous and for every $w \in V$ and every finite-measure measurable set $S \subseteq Z$
($\mu(S) < \infty$) the indicator test field $\psi_{S, w} = \mathbf{1}_S w$ satisfies the
integrated $c$-shifted Minty inequality and dominated convergence bound on $(0, 1]$, then
$\bar{\xi}(z) = A(\bar{X}(z))$ in $V^*$ for $\mu$-almost every $z \in Z$. -/
theorem ae_eq_comp_of_integral_minty_indicator
    (ι : V →L[ℝ] H) {A : V → StrongDual ℝ V} (hhemi : IsHemicontinuous A) (c : ℝ)
    (XBar : Z → V) (ξBar : Z → StrongDual ℝ V)
    (h_int0 : ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
      IntegrableOn (fun z ↦ (A (XBar z) - ξBar z) w) S μ)
    (h_eps_int : ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        Integrable (fun z ↦
          (A (XBar z + ε • S.indicator (fun _ ↦ w) z) - ξBar z)
            (S.indicator (fun _ ↦ w) z)) μ)
    (h_minty : ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ z, (A (XBar z + ε • S.indicator (fun _ ↦ w) z) - ξBar z)
            (ε • S.indicator (fun _ ↦ w) z) ∂μ ≤
          ∫ z, c * ‖ι (ε • S.indicator (fun _ ↦ w) z)‖ ^ 2 ∂μ)
    (h_dom : ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
      ∃ g : Z → ℝ, Integrable g μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ᵐ z ∂μ,
          |(A (XBar z + ε • S.indicator (fun _ ↦ w) z) - ξBar z)
            (S.indicator (fun _ ↦ w) z)| ≤ g z) :
    ∀ᵐ z ∂μ, ξBar z = A (XBar z) := by
  refine ae_eq_comp_of_forall_setIntegral_sub_apply_eq_zero A XBar ξBar h_int0 ?_
  intro w S hS hμS
  obtain ⟨g₁, hg₁Int, hg₁Bound⟩ := h_dom w S hS hμS
  obtain ⟨g₂, hg₂Int, hg₂Bound⟩ := h_dom (-w) S hS hμS
  have hind_neg (z : Z) : -(S.indicator (fun _ : Z ↦ w) z) = S.indicator (fun _ : Z ↦ -w) z := by
    by_cases hz : z ∈ S <;> simp [hz]
  have hzero := integral_sub_apply_eq_zero_of_minty ι hhemi c XBar ξBar
    (S.indicator (fun _ ↦ w))
    (h_eps_int w S hS hμS)
    (h_minty w S hS hμS)
    hg₁Int hg₁Bound
    (fun ε hε0 hε1 ↦ by simp_rw [hind_neg]; exact h_eps_int (-w) S hS hμS ε hε0 hε1)
    (fun ε hε0 hε1 ↦ by simp_rw [hind_neg]; exact h_minty (-w) S hS hμS ε hε0 hε1)
    hg₂Int
    (fun ε hε0 hε1 ↦ by simp_rw [hind_neg]; exact hg₂Bound ε hε0 hε1)
  have hfun_eq :
      (fun z ↦ (A (XBar z) - ξBar z) (S.indicator (fun _ ↦ w) z)) =
        S.indicator (fun z ↦ (A (XBar z) - ξBar z) w) := by
    ext z; by_cases hz : z ∈ S <;> simp [hz]
  rw [hfun_eq, integral_indicator hS] at hzero
  exact hzero

/-- **Two-way indicator Minty characterization for constant fields.** For a hemicontinuous
$c$-shifted dissipative operator $A : V \to V^*$ on a separable space $V$ and a $\sigma$-finite
measure $\mu$, a constant functional $\xi_0 \in V^*$ equals $A(x_0)$ $\mu$-almost everywhere if and
only if the integrated indicator Minty inequality holds for every $w \in V$, every finite-measure
measurable set $S$, and every $\varepsilon \in (0, 1]$. -/
theorem ae_eq_const_iff_integral_minty_indicator
    (ι : V →L[ℝ] H) {A : V → StrongDual ℝ V} (hhemi : IsHemicontinuous A)
    {c : ℝ} (hdiss : IsShiftedDissipative ι A c) (x₀ : V) (ξ₀ : StrongDual ℝ V) :
    (∀ᵐ _ ∂μ, ξ₀ = A x₀) ↔
      ∀ w : V, ∀ S : Set Z, MeasurableSet S → μ S < ∞ →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∫ z, (A (x₀ + ε • S.indicator (fun _ ↦ w) z) - ξ₀)
              (ε • S.indicator (fun _ ↦ w) z) ∂μ ≤
            ∫ z, c * ‖ι (ε • S.indicator (fun _ ↦ w) z)‖ ^ 2 ∂μ := by
  refine ⟨fun hae w S hS hμS ε _ _ ↦ ?_, fun h_minty ↦ ?_⟩
  · have hfun1 :
        (fun z ↦ (A (x₀ + ε • S.indicator (fun _ ↦ w) z) - ξ₀)
          (ε • S.indicator (fun _ ↦ w) z)) =
          S.indicator (fun _ ↦ (A (x₀ + ε • w) - ξ₀) (ε • w)) := by
      ext z; by_cases hz : z ∈ S <;> simp [hz]
    have hfun2 :
        (fun z ↦ c * ‖ι (ε • S.indicator (fun _ ↦ w) z)‖ ^ 2) =
          S.indicator (fun _ ↦ c * ‖ι (ε • w)‖ ^ 2) := by
      ext z; by_cases hz : z ∈ S <;> simp [hz]
    rw [hfun1, hfun2]
    refine integral_mono_ae
      ((integrableOn_const hμS.ne).integrable_indicator hS)
      ((integrableOn_const hμS.ne).integrable_indicator hS) ?_
    filter_upwards [hae] with z hz
    by_cases hzs : z ∈ S
    · simp only [hzs, indicator_of_mem, hz]
      simpa using hdiss.sub_apply_sub_le (x₀ + ε • w) x₀
    · simp [hzs]
  · refine ae_eq_comp_of_integral_minty_indicator ι hhemi c
      (fun _ ↦ x₀) (fun _ ↦ ξ₀)
      (fun _ _ _ hμS ↦ integrableOn_const hμS.ne)
      (fun w S hS hμS ε _ _ ↦ ?_) h_minty (fun w S hS hμS ↦ ?_)
    · have hfun :
          (fun z ↦ (A (x₀ + ε • S.indicator (fun _ ↦ w) z) - ξ₀)
            (S.indicator (fun _ ↦ w) z)) =
            S.indicator (fun _ ↦ (A (x₀ + ε • w) - ξ₀) w) := by
        ext z; by_cases hz : z ∈ S <;> simp [hz]
      rw [hfun]
      exact (integrableOn_const hμS.ne).integrable_indicator hS
    · have hc_line : Continuous fun t : ℝ ↦ (A (x₀ + t • w) - ξ₀) w := by
        simp only [sub_apply]
        exact (hhemi.continuous_eval_line x₀ w w).sub continuous_const
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hc_line.continuousOn
      refine ⟨S.indicator (fun _ ↦ max C 0),
        (integrableOn_const hμS.ne).integrable_indicator hS, fun ε hε0 hε1 ↦ ?_⟩
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ S
      · simp only [hz, indicator_of_mem]
        exact (Real.norm_eq_abs _ ▸ hC ε ⟨hε0.le, hε1⟩).trans (le_max_left C 0)
      · simp [hz]

end SeparableIdentification

/-! ### Concrete separating witnesses on `EuclideanSpace ℝ (Fin 2)` over `Icc (0 : ℝ) 1` -/

section ConcreteMintyWitnesses

/-- Concrete positive & equivalence witness on `EuclideanSpace ℝ (Fin 2)` over
`Measure.restrict volume (Set.Icc (0 : ℝ) 1)`: for the defocusing cubic Allen–Cahn drift
($\kappa \ge 0$), almost-everywhere equality $\xi_0 = A_{\lambda, \kappa}(v_0)$ on $[0, 1]$ is
equivalent to the integrated indicator Minty inequality on $[0, 1]$. -/
theorem ae_eq_cubicAllenCahnDrift_restrict_Icc_iff (lam : ℝ) {kap : ℝ} (hkap : 0 ≤ kap)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (ξ₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    (∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1), ξ₀ = cubicAllenCahnDrift lam kap v₀) ↔
      ∀ w : EuclideanSpace ℝ (Fin 2), ∀ S : Set ℝ,
        MeasurableSet S → (volume.restrict (Icc (0 : ℝ) 1)) S < ∞ →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            ∫ z, (cubicAllenCahnDrift lam kap (v₀ + ε • S.indicator (fun _ ↦ w) z) - ξ₀)
                (ε • S.indicator (fun _ ↦ w) z) ∂volume.restrict (Icc (0 : ℝ) 1) ≤
              ∫ z, lam * ‖ε • S.indicator (fun _ ↦ w) z‖ ^ 2
                ∂volume.restrict (Icc (0 : ℝ) 1) := by
  simpa only [ContinuousLinearMap.id_apply] using
    ae_eq_const_iff_integral_minty_indicator
      (μ := volume.restrict (Icc (0 : ℝ) 1))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (isHemicontinuous_cubicAllenCahnDrift lam kap)
      (isShiftedDissipative_cubicAllenCahnDrift hkap) v₀ ξ₀

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)` over
`Measure.restrict volume (Set.Icc (0 : ℝ) 1)`: the zero functional is not almost everywhere equal
to $A_{0, 1}(e_0)$ on $[0, 1]$. -/
theorem not_ae_eq_zero_cubicAllenCahnDrift_single_restrict_Icc :
    ¬ (∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1),
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) =
          cubicAllenCahnDrift 0 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro hae
  have hne : (volume.restrict (Icc (0 : ℝ) 1)) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hfalse : ∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1), False := by
    filter_upwards [hae] with _ h
    have hv := DFunLike.congr_fun h (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [zero_apply, cubicAllenCahnDrift_apply_self, PiLp.norm_single, norm_one] at hv
    norm_num at hv
  have h0 := ae_iff.mp hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at h0
  exact hne h0

/-- Consequently, for $v_0 = e_0 \in \mathbb{R}^2$ and $\xi_0 = 0$, the integrated indicator Minty
inequality on `Measure.restrict volume (Set.Icc (0 : ℝ) 1)` fails for $A_{0, 1}$. -/
theorem not_forall_integral_minty_zero_cubicAllenCahnDrift_restrict_Icc :
    ¬ (∀ w : EuclideanSpace ℝ (Fin 2), ∀ S : Set ℝ,
        MeasurableSet S → (volume.restrict (Icc (0 : ℝ) 1)) S < ∞ →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            ∫ z, (cubicAllenCahnDrift 0 1
                (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + ε • S.indicator (fun _ ↦ w) z) - 0)
                (ε • S.indicator (fun _ ↦ w) z) ∂volume.restrict (Icc (0 : ℝ) 1) ≤
              ∫ z, (0 : ℝ) * ‖ε • S.indicator (fun _ ↦ w) z‖ ^ 2
                ∂volume.restrict (Icc (0 : ℝ) 1)) := by
  intro h
  exact not_ae_eq_zero_cubicAllenCahnDrift_single_restrict_Icc
    ((ae_eq_cubicAllenCahnDrift_restrict_Icc_iff 0 zero_le_one
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).mpr h)

end ConcreteMintyWitnesses

end WeakLimitMinty

end ProbabilityTheory
