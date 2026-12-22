module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.ParametricAnalytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pfaffian Systems and Local Frobenius Integrability

Frobenius zero-curvature integrability, uniqueness on connected open sets, necessity of zero
curvature, and local real-analytic solvability on open rectangles for linear Pfaffian systems
`∂₁ v = M₁ v`, `∂₂ v = M₂ v`, proved under standard Lean axioms.

## Main declarations

* `ODE.pfaffianCurvature`, `ODE.IsPfaffianIntegrableOn`, `ODE.IsPfaffianSolutionOn`,
  `ODE.IsPfaffianMatrixSolutionOn`: zero-curvature tensor `∂₂ M₁ - ∂₁ M₂ + [M₁, M₂]` and
  Pfaffian solution predicates.
* `ODE.eqOn_of_isPfaffianSolutionOn`, `ODE.eqOn_of_isPfaffianMatrixSolutionOn`: global uniqueness
  on open connected sets in `ℝ × ℝ`.
* `ODE.pfaffianCurvature_eq_zero_of_basis_solutions`,
  `ODE.isPfaffianIntegrableOn_of_forall_exists_solution`,
  `ODE.isPfaffianIntegrableOn_of_isPfaffianMatrixSolutionOn`: necessity of zero curvature.
* `ODE.exists_unique_pfaffian_fundamentalMatrix_rectangle_analytic`,
  `ODE.exists_unique_pfaffian_rectangle_analytic`: Frobenius theorem on open rectangles `I₁ ×ˢ I₂`.
* `ODE.exists_pfaffianIntegrableWitness`, `ODE.exists_pfaffianNonIntegrableWitness`: explicit
  `2 × 2` zero-curvature and nonzero-curvature witnesses on `ℝ × ℝ`.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace ODE

/-! ### 1. Pfaffian Curvature, Solution Predicates, Uniqueness, and Necessity -/

/-- Pfaffian curvature `∂₂ M₁ - ∂₁ M₂ + [M₁, M₂]` of a pair of matrix fields
`M₁, M₂ : ℝ × ℝ → Matrix n n ℂ` at `x : ℝ × ℝ`. -/
def pfaffianCurvature {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (x : ℝ × ℝ) : Matrix n n ℂ :=
  fderiv ℝ M₁ x (0, 1) - fderiv ℝ M₂ x (1, 0) + (M₁ x * M₂ x - M₂ x * M₁ x)

theorem pfaffianCurvature_def {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ) :
    pfaffianCurvature M₁ M₂ = fun x ↦
      fderiv ℝ M₁ x (0, 1) - fderiv ℝ M₂ x (1, 0) + (M₁ x * M₂ x - M₂ x * M₁ x) := by
  ext x i j; rw [pfaffianCurvature]

theorem pfaffianCurvature_apply {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (x : ℝ × ℝ) :
    pfaffianCurvature M₁ M₂ x =
      fderiv ℝ M₁ x (0, 1) - fderiv ℝ M₂ x (1, 0) + (M₁ x * M₂ x - M₂ x * M₁ x) := by
  rw [pfaffianCurvature]

/-- Frobenius zero-curvature integrability condition `pfaffianCurvature M₁ M₂ x = 0` for all
`x ∈ U`. -/
def IsPfaffianIntegrableOn {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ U, pfaffianCurvature M₁ M₂ x = 0

theorem isPfaffianIntegrableOn_def {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (U : Set (ℝ × ℝ)) :
    IsPfaffianIntegrableOn M₁ M₂ U = ∀ x ∈ U, pfaffianCurvature M₁ M₂ x = 0 := by
  rw [IsPfaffianIntegrableOn]

theorem isPfaffianIntegrableOn_iff {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (U : Set (ℝ × ℝ)) :
    IsPfaffianIntegrableOn M₁ M₂ U ↔ ∀ x ∈ U, pfaffianCurvature M₁ M₂ x = 0 := by
  rw [IsPfaffianIntegrableOn]

/-- Predicate stating that `v : ℝ × ℝ → n → ℂ` satisfies the linear Pfaffian system
`∂₁ v = M₁ *ᵥ v` and `∂₂ v = M₂ *ᵥ v` at every point `x ∈ U`. -/
def IsPfaffianSolutionOn {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (v : ℝ × ℝ → n → ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ U, HasDerivAt (fun t ↦ v (t, x.2)) (M₁ x *ᵥ v x) x.1 ∧
    HasDerivAt (fun s ↦ v (x.1, s)) (M₂ x *ᵥ v x) x.2

theorem isPfaffianSolutionOn_def {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (v : ℝ × ℝ → n → ℂ) (U : Set (ℝ × ℝ)) :
    IsPfaffianSolutionOn M₁ M₂ v U =
      (∀ x ∈ U, HasDerivAt (fun t ↦ v (t, x.2)) (M₁ x *ᵥ v x) x.1 ∧
        HasDerivAt (fun s ↦ v (x.1, s)) (M₂ x *ᵥ v x) x.2) := by
  rw [IsPfaffianSolutionOn]

theorem isPfaffianSolutionOn_iff {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (v : ℝ × ℝ → n → ℂ) (U : Set (ℝ × ℝ)) :
    IsPfaffianSolutionOn M₁ M₂ v U ↔
      ∀ x ∈ U, HasDerivAt (fun t ↦ v (t, x.2)) (M₁ x *ᵥ v x) x.1 ∧
        HasDerivAt (fun s ↦ v (x.1, s)) (M₂ x *ᵥ v x) x.2 := by
  rw [IsPfaffianSolutionOn]

/-- Predicate stating that `Φ : ℝ × ℝ → Matrix n n ℂ` satisfies the matrix linear Pfaffian
system `∂₁ Φ = M₁ * Φ` and `∂₂ Φ = M₂ * Φ` at every point `x ∈ U`. -/
def IsPfaffianMatrixSolutionOn {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (Φ : ℝ × ℝ → Matrix n n ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ U, HasDerivAt (fun t ↦ Φ (t, x.2)) (M₁ x * Φ x) x.1 ∧
    HasDerivAt (fun s ↦ Φ (x.1, s)) (M₂ x * Φ x) x.2

theorem isPfaffianMatrixSolutionOn_def {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (Φ : ℝ × ℝ → Matrix n n ℂ) (U : Set (ℝ × ℝ)) :
    IsPfaffianMatrixSolutionOn M₁ M₂ Φ U =
      (∀ x ∈ U, HasDerivAt (fun t ↦ Φ (t, x.2)) (M₁ x * Φ x) x.1 ∧
        HasDerivAt (fun s ↦ Φ (x.1, s)) (M₂ x * Φ x) x.2) := by
  rw [IsPfaffianMatrixSolutionOn]

theorem isPfaffianMatrixSolutionOn_iff {n : Type*} [Fintype n] (M₁ M₂ : ℝ × ℝ → Matrix n n ℂ)
    (Φ : ℝ × ℝ → Matrix n n ℂ) (U : Set (ℝ × ℝ)) :
    IsPfaffianMatrixSolutionOn M₁ M₂ Φ U ↔
      ∀ x ∈ U, HasDerivAt (fun t ↦ Φ (t, x.2)) (M₁ x * Φ x) x.1 ∧
        HasDerivAt (fun s ↦ Φ (x.1, s)) (M₂ x * Φ x) x.2 := by
  rw [IsPfaffianMatrixSolutionOn]

theorem IsPfaffianSolutionOn.mono {n : Type*} [Fintype n] {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    {v : ℝ × ℝ → n → ℂ} {U V : Set (ℝ × ℝ)} (hv : IsPfaffianSolutionOn M₁ M₂ v U)
    (hVU : V ⊆ U) : IsPfaffianSolutionOn M₁ M₂ v V := fun x hx ↦ hv x (hVU hx)

theorem IsPfaffianMatrixSolutionOn.mono {n : Type*} [Fintype n] {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    {Φ : ℝ × ℝ → Matrix n n ℂ} {U V : Set (ℝ × ℝ)} (hΦ : IsPfaffianMatrixSolutionOn M₁ M₂ Φ U)
    (hVU : V ⊆ U) : IsPfaffianMatrixSolutionOn M₁ M₂ Φ V := fun x hx ↦ hΦ x (hVU hx)

private lemma hasDerivAt_matrix_iff' {n : Type*} [Finite n] {f : ℝ → Matrix n n ℂ}
    {f' : Matrix n n ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j : n, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ : Fintype n := Fintype.ofFinite n
  exact ⟨fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j,
    fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j⟩

private lemma hasDerivAt_finset_sum' {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ}
    {t : ℝ} (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i ∈ u, f i s) (∑ i ∈ u, f' i) t :=
  (HasDerivAt.sum hf).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

private lemma isPfaffianMatrixSolutionOn_iff_cols {n : Type*} [Fintype n]
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} {Φ : ℝ × ℝ → Matrix n n ℂ} {U : Set (ℝ × ℝ)} :
    IsPfaffianMatrixSolutionOn M₁ M₂ Φ U ↔
      ∀ j : n, IsPfaffianSolutionOn M₁ M₂ (fun x i ↦ Φ x i j) U := by
  constructor
  · intro hΦ j x hx
    obtain ⟨h1, h2⟩ := hΦ x hx
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (hasDerivAt_matrix_iff'.mp h1) i j
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (hasDerivAt_matrix_iff'.mp h2) i j
  · intro hcol x hx
    refine ⟨hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_, hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_⟩
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        hasDerivAt_pi.mp ((hcol j x hx).1) i
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        hasDerivAt_pi.mp ((hcol j x hx).2) i

private lemma ball_prod_eq (x : ℝ × ℝ) (r : ℝ) :
    Metric.ball x r = Metric.ball x.1 r ×ˢ Metric.ball x.2 r := by
  ext y; simp [Metric.mem_ball, Prod.dist_eq, max_lt_iff]

/-- Uniqueness on a convex product box `I₁ ×ˢ I₂` for vector solutions of a continuous Pfaffian
system agreeing at one point `x₀ ∈ I₁ ×ˢ I₂`. -/
theorem eqOn_box_of_isPfaffianSolutionOn {n : Type*} [Fintype n] {I₁ I₂ : Set ℝ}
    (hI₁ : Convex ℝ I₁) (hI₂ : Convex ℝ I₂) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ I₁ ×ˢ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : ContinuousOn M₁ (I₁ ×ˢ I₂))
    (hM₂ : ContinuousOn M₂ (I₁ ×ˢ I₂)) {v₁ v₂ : ℝ × ℝ → n → ℂ}
    (h0 : v₁ x₀ = v₂ x₀) (hv₁ : IsPfaffianSolutionOn M₁ M₂ v₁ (I₁ ×ˢ I₂))
    (hv₂ : IsPfaffianSolutionOn M₁ M₂ v₂ (I₁ ×ˢ I₂)) : Set.EqOn v₁ v₂ (I₁ ×ˢ I₂) := by
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  have hrow : v₁ (y₁, x₀.2) = v₂ (y₁, x₀.2) :=
    eqOn_of_hasDerivAt_linearODE hI₁ hx₀.1
      (hM₁.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hx₀.2⟩)
      (v₁ := fun t ↦ v₁ (t, x₀.2)) (v₂ := fun t ↦ v₂ (t, x₀.2))
      h0 (fun t ht ↦ (hv₁ (t, x₀.2) ⟨ht, hx₀.2⟩).1)
      (fun t ht ↦ (hv₂ (t, x₀.2) ⟨ht, hx₀.2⟩).1) hy₁
  exact eqOn_of_hasDerivAt_linearODE hI₂ hx₀.2
    (hM₂.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hy₁, hs⟩)
    (v₁ := fun s ↦ v₁ (y₁, s)) (v₂ := fun s ↦ v₂ (y₁, s))
    hrow (fun s hs ↦ (hv₁ (y₁, s) ⟨hy₁, hs⟩).2)
    (fun s hs ↦ (hv₂ (y₁, s) ⟨hy₁, hs⟩).2) hy₂

/-- Global uniqueness on an open preconnected set `U ⊆ ℝ × ℝ` for vector solutions of a
continuous Pfaffian system agreeing at a basepoint `x₀ ∈ U`. -/
theorem eqOn_of_isPfaffianSolutionOn {n : Type*} [Fintype n] {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : ContinuousOn M₁ U) (hM₂ : ContinuousOn M₂ U)
    {v₁ v₂ : ℝ × ℝ → n → ℂ} (h0 : v₁ x₀ = v₂ x₀)
    (hv₁ : IsPfaffianSolutionOn M₁ M₂ v₁ U) (hv₂ : IsPfaffianSolutionOn M₁ M₂ v₂ U) :
    Set.EqOn v₁ v₂ U := by
  let E : Set (ℝ × ℝ) := {x ∈ U | v₁ x = v₂ x}
  have hE_open : IsOpen E := by
    rw [isOpen_iff_forall_mem_open]; intro x ⟨hxU, hxeq⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hbox : Metric.ball x.1 r ×ˢ Metric.ball x.2 r ⊆ U := by
      simpa [ball_prod_eq] using hball
    have heq_box : Set.EqOn v₁ v₂ (Metric.ball x.1 r ×ˢ Metric.ball x.2 r) :=
      eqOn_box_of_isPfaffianSolutionOn (convex_ball x.1 r) (convex_ball x.2 r)
        ⟨mem_ball_self hr, mem_ball_self hr⟩ (hM₁.mono hbox) (hM₂.mono hbox) hxeq
        (fun p hp ↦ hv₁ p (hbox hp)) (fun p hp ↦ hv₂ p (hbox hp))
    exact ⟨Metric.ball x r, fun y hy ↦
      ⟨hball hy, heq_box (by simpa [ball_prod_eq] using hy)⟩, isOpen_ball, mem_ball_self hr⟩
  have hEc_open : IsOpen (U \ E) := by
    rw [isOpen_iff_forall_mem_open]; intro x ⟨hxU, hxne⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hbox : Metric.ball x.1 r ×ˢ Metric.ball x.2 r ⊆ U := by
      simpa [ball_prod_eq] using hball
    refine ⟨Metric.ball x r, fun y hy ↦ ⟨hball hy, fun hyE ↦ hxne ⟨hxU, ?_⟩⟩, isOpen_ball,
      mem_ball_self hr⟩
    exact eqOn_box_of_isPfaffianSolutionOn (convex_ball x.1 r) (convex_ball x.2 r)
      (by simpa [ball_prod_eq] using hy) (hM₁.mono hbox) (hM₂.mono hbox) hyE.2
      (fun p hp ↦ hv₁ p (hbox hp)) (fun p hp ↦ hv₂ p (hbox hp))
      ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hcov : U ⊆ E ∪ (U \ E) := fun y hy ↦ (em (y ∈ E)).imp_right fun hn ↦ ⟨hy, hn⟩
  rcases hU_conn.subset_or_subset hE_open hEc_open disjoint_sdiff_self_right hcov with
    hsub | hsub
  · exact fun x hx ↦ (hsub hx).2
  · exfalso; exact (hsub hx₀).2 ⟨hx₀, h0⟩

/-- Global uniqueness on an open preconnected set `U ⊆ ℝ × ℝ` for matrix solutions of a
continuous Pfaffian system agreeing at a basepoint `x₀ ∈ U`. -/
theorem eqOn_of_isPfaffianMatrixSolutionOn {n : Type*} [Fintype n] {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : ContinuousOn M₁ U) (hM₂ : ContinuousOn M₂ U)
    {Φ₁ Φ₂ : ℝ × ℝ → Matrix n n ℂ} (h0 : Φ₁ x₀ = Φ₂ x₀)
    (hΦ₁ : IsPfaffianMatrixSolutionOn M₁ M₂ Φ₁ U)
    (hΦ₂ : IsPfaffianMatrixSolutionOn M₁ M₂ Φ₂ U) : Set.EqOn Φ₁ Φ₂ U := by
  intro x hx; ext i j
  exact congrFun (eqOn_of_isPfaffianSolutionOn hU hU_conn hx₀ hM₁ hM₂
    (funext fun r ↦ congrArg (fun M : Matrix n n ℂ ↦ M r j) h0)
    (isPfaffianMatrixSolutionOn_iff_cols.mp hΦ₁ j)
    (isPfaffianMatrixSolutionOn_iff_cols.mp hΦ₂ j) hx) i

private def matEntryCLM {n : Type*} [Fintype n] (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      simp only [one_mul, LinearMap.coe_mk]
      exact Matrix.norm_apply_le_norm A

private lemma matEntryCLM_apply {n : Type*} [Fintype n] (i j : n) (A : Matrix n n ℂ) :
    matEntryCLM i j A = A i j := rfl

private def matOfPiCLM {n : Type*} [Fintype n] : (n → n → ℂ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      simp only [one_mul]
      rw [Matrix.norm_le_iff (norm_nonneg f)]
      intro i j
      exact (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)

private lemma matOfPiCLM_apply {n : Type*} [Fintype n] (f : n → n → ℂ) :
    matOfPiCLM f = Matrix.of f := rfl

private lemma hasFDerivAt_matrix_mulVec {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] {M : E → Matrix n n ℂ} {v : E → n → ℂ} {x : E}
    (hM : DifferentiableAt ℝ M x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ M y *ᵥ v y) x ∧
      ∀ u : E, fderiv ℝ (fun y ↦ M y *ᵥ v y) x u =
        fderiv ℝ M x u *ᵥ v x + M x *ᵥ fderiv ℝ v x u := by
  let L : n → E →L[ℝ] ℂ := fun i ↦ ∑ j : n,
    (M x i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
      (fderiv ℝ v x)) +
      v x j • ((matEntryCLM i j).comp (fderiv ℝ M x)))
  have hpi : HasFDerivAt (fun y ↦ M y *ᵥ v y) (ContinuousLinearMap.pi L) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hsum : HasFDerivAt (fun y ↦ ∑ j : n, M y i j * v y j) (L i) x :=
      (HasFDerivAt.sum fun j _ ↦ by
        have hMij : HasFDerivAt (fun y ↦ M y i j) ((matEntryCLM i j).comp (fderiv ℝ M x)) x :=
          (matEntryCLM i j).hasFDerivAt.comp x hM.hasFDerivAt
        have hvj : HasFDerivAt (fun y ↦ v y j)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
              (fderiv ℝ v x)) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).hasFDerivAt.comp x
            hv.hasFDerivAt
        exact hMij.mul hvj).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])
    exact hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Matrix.mulVec, dotProduct])
  refine ⟨hpi.differentiableAt, fun u ↦ ?_⟩
  rw [hpi.fderiv]; ext i
  simp only [L, ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matEntryCLM_apply,
    smul_eq_mul, Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [add_comm]; simp only [mul_comm]

private lemma hasFDerivAt_matrix_mul {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] {M N : E → Matrix n n ℂ} {x : E}
    (hM : DifferentiableAt ℝ M x) (hN : DifferentiableAt ℝ N x) :
    DifferentiableAt ℝ (fun y ↦ M y * N y) x ∧
      ∀ u : E, fderiv ℝ (fun y ↦ M y * N y) x u =
        fderiv ℝ M x u * N x + M x * fderiv ℝ N x u := by
  let Lij : n → n → E →L[ℝ] ℂ := fun i j ↦ ∑ l : n,
    (M x i l • ((matEntryCLM l j).comp (fderiv ℝ N x)) +
      N x l j • ((matEntryCLM i l).comp (fderiv ℝ M x)))
  let L : E →L[ℝ] (n → n → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ Lij i j
  have hL : HasFDerivAt (fun y (i j : n) ↦ (M y * N y) i j) L x := by
    refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
    have hsum : HasFDerivAt (fun y ↦ ∑ l : n, M y i l * N y l j) (Lij i j) x :=
      (HasFDerivAt.sum fun l _ ↦ by
        have hMil : HasFDerivAt (fun y ↦ M y i l) ((matEntryCLM i l).comp (fderiv ℝ M x)) x :=
          (matEntryCLM i l).hasFDerivAt.comp x hM.hasFDerivAt
        have hNlj : HasFDerivAt (fun y ↦ N y l j) ((matEntryCLM l j).comp (fderiv ℝ N x)) x :=
          (matEntryCLM l j).hasFDerivAt.comp x hN.hasFDerivAt
        exact hMil.mul hNlj).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [Matrix.mul_apply])
  have hpi : HasFDerivAt (fun y ↦ M y * N y) (matOfPiCLM.comp L) x :=
    (matOfPiCLM.hasFDerivAt.comp x hL).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hpi.differentiableAt, fun u ↦ ?_⟩
  rw [hpi.fderiv]; ext i j
  simp only [matOfPiCLM_apply, L, Lij, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply, matEntryCLM_apply,
    Matrix.of_apply, smul_eq_mul, Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply]
  rw [add_comm]; simp only [mul_comm]

private lemma fderiv_apply_fst_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {x : ℝ × ℝ} {v : F} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t ↦ f (t, x.2)) v x.1) : fderiv ℝ f x (1, 0) = v := by
  have hd2 : HasDerivAt (fun t ↦ f (t, x.2)) (fderiv ℝ f x (1, 0)) x.1 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x.1 hline
  exact hd2.unique hd

private lemma fderiv_apply_snd_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {x : ℝ × ℝ} {v : F} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun s ↦ f (x.1, s)) v x.2) : fderiv ℝ f x (0, 1) = v := by
  have hd2 : HasDerivAt (fun s ↦ f (x.1, s)) (fderiv ℝ f x (0, 1)) x.2 := by
    have hline : HasDerivAt (fun s : ℝ ↦ (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x.2 hline
  exact hd2.unique hd

private lemma differentiableAt_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) (u : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y u) x :=
  ((ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).differentiableAt

private lemma fderiv_fderiv_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) (u w : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y u) x w = fderiv ℝ (fderiv ℝ f) x w u := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : HasFDerivAt (fun y ↦ fderiv ℝ f y u)
      ((ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [hev.fderiv]; rfl

/-- Necessity along any `C^2` local Pfaffian solution: `pfaffianCurvature M₁ M₂ x *ᵥ v x = 0`. -/
theorem pfaffianCurvature_mulVec_eq_zero_of_contDiffAt {n : Type*} [Fintype n]
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} {v : ℝ × ℝ → n → ℂ} {x : ℝ × ℝ}
    (hM₁ : DifferentiableAt ℝ M₁ x) (hM₂ : DifferentiableAt ℝ M₂ x) (hv : ContDiffAt ℝ 2 v x)
    (hsol : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t ↦ v (t, y.2)) (M₁ y *ᵥ v y) y.1 ∧
      HasDerivAt (fun s ↦ v (y.1, s)) (M₂ y *ᵥ v y) y.2) :
    pfaffianCurvature M₁ M₂ x *ᵥ v x = 0 := by
  have hv_cd_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v y := hv.eventually (by simp)
  have hv_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    hv_cd_nhds.mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have h1_ev : (fun y ↦ fderiv ℝ v y (1, 0)) =ᶠ[𝓝 x] fun y ↦ M₁ y *ᵥ v y := by
    filter_upwards [hv_diff_nhds, hsol] with y hy_diff hy_sol
    exact fderiv_apply_fst_of_hasDerivAt hy_diff hy_sol.1
  have h2_ev : (fun y ↦ fderiv ℝ v y (0, 1)) =ᶠ[𝓝 x] fun y ↦ M₂ y *ᵥ v y := by
    filter_upwards [hv_diff_nhds, hsol] with y hy_diff hy_sol
    exact fderiv_apply_snd_of_hasDerivAt hy_diff hy_sol.2
  have hv_diff : DifferentiableAt ℝ v x := hv.differentiableAt two_ne_zero
  have h1x : fderiv ℝ v x (1, 0) = M₁ x *ᵥ v x := h1_ev.self_of_nhds
  have h2x : fderiv ℝ v x (0, 1) = M₂ x *ᵥ v x := h2_ev.self_of_nhds
  have hd21 : fderiv ℝ (fderiv ℝ v) x (0, 1) (1, 0) =
      fderiv ℝ M₁ x (0, 1) *ᵥ v x + M₁ x *ᵥ (M₂ x *ᵥ v x) := by
    rw [← fderiv_fderiv_apply_eq hv (1, 0) (0, 1), h1_ev.fderiv_eq,
      (hasFDerivAt_matrix_mulVec hM₁ hv_diff).2 (0, 1), h2x]
  have hd12 : fderiv ℝ (fderiv ℝ v) x (1, 0) (0, 1) =
      fderiv ℝ M₂ x (1, 0) *ᵥ v x + M₂ x *ᵥ (M₁ x *ᵥ v x) := by
    rw [← fderiv_fderiv_apply_eq hv (0, 1) (1, 0), h2_ev.fderiv_eq,
      (hasFDerivAt_matrix_mulVec hM₂ hv_diff).2 (1, 0), h1x]
  have hsymm : fderiv ℝ (fderiv ℝ v) x (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ v) x (1, 0) (0, 1) :=
    (hv.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  rw [hd21, hd12] at hsymm
  rw [pfaffianCurvature_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext i
  have hsymm_i := congrFun hsymm i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsymm_i ⊢
  linear_combination hsymm_i

/-- Pointwise necessity of zero Pfaffian curvature from `C^2` solutions taking standard basis
values at `x ∈ U`. -/
theorem pfaffianCurvature_eq_zero_of_basis_solutions {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} {x : ℝ × ℝ} (hx : x ∈ U)
    (hM₁ : DifferentiableAt ℝ M₁ x) (hM₂ : DifferentiableAt ℝ M₂ x)
    (hbasis : ∀ j : n, ∃ v : ℝ × ℝ → n → ℂ, ContDiffAt ℝ 2 v x ∧ v x = Pi.single j 1 ∧
      IsPfaffianSolutionOn M₁ M₂ v U) : pfaffianCurvature M₁ M₂ x = 0 := by
  ext i j
  obtain ⟨v, hv_cd, hvx, hv_sol⟩ := hbasis j
  have hmul := pfaffianCurvature_mulVec_eq_zero_of_contDiffAt hM₁ hM₂ hv_cd
    (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ hv_sol y hy)
  have hi := congrFun hmul i
  simpa [hvx, Matrix.mulVec, dotProduct, Pi.single_apply] using hi

/-- Necessity of Frobenius integrability on an open set `U`: if for every `x₀ ∈ U` and `v₀ : n → ℂ`
there exists a `C^2` Pfaffian solution on `U` with `v x₀ = v₀`, then `IsPfaffianIntegrableOn`. -/
theorem isPfaffianIntegrableOn_of_forall_exists_solution {n : Type*} [Fintype n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : DifferentiableOn ℝ M₁ U) (hM₂ : DifferentiableOn ℝ M₂ U)
    (hex : ∀ x₀ ∈ U, ∀ v₀ : n → ℂ, ∃ v : ℝ × ℝ → n → ℂ, ContDiffOn ℝ 2 v U ∧ v x₀ = v₀ ∧
      IsPfaffianSolutionOn M₁ M₂ v U) : IsPfaffianIntegrableOn M₁ M₂ U := by
  classical
  intro x hx
  refine pfaffianCurvature_eq_zero_of_basis_solutions hU hx
    (hM₁.differentiableAt (hU.mem_nhds hx)) (hM₂.differentiableAt (hU.mem_nhds hx)) fun j ↦ ?_
  obtain ⟨v, hv_cd, hvx, hv_sol⟩ := hex x hx (Pi.single j 1)
  exact ⟨v, hv_cd.contDiffAt (hU.mem_nhds hx), hvx, hv_sol⟩

/-- Necessity of Frobenius integrability on an open set `U` from an invertible `C^2` Pfaffian
matrix solution `Φ` on `U`. -/
theorem isPfaffianIntegrableOn_of_isPfaffianMatrixSolutionOn {n : Type*} [Fintype n] [DecidableEq n]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ}
    (hM₁ : DifferentiableOn ℝ M₁ U) (hM₂ : DifferentiableOn ℝ M₂ U)
    {Φ : ℝ × ℝ → Matrix n n ℂ} (hΦ_cd : ContDiffOn ℝ 2 Φ U)
    (hΦ_unit : ∀ x ∈ U, IsUnit (Φ x)) (hΦ_sol : IsPfaffianMatrixSolutionOn M₁ M₂ Φ U) :
    IsPfaffianIntegrableOn M₁ M₂ U := by
  intro x hx
  have hcol_cd : ∀ j : n, ContDiffAt ℝ 2 (fun y i ↦ Φ y i j) x := fun j ↦ by
    have hproj : ContDiffAt ℝ 2 (fun A : Matrix n n ℂ ↦ fun i ↦ A i j) (Φ x) :=
      (ContinuousLinearMap.pi fun i ↦ matEntryCLM i j).contDiff.contDiffAt
    exact hproj.comp x (hΦ_cd.contDiffAt (hU.mem_nhds hx))
  have hmul : pfaffianCurvature M₁ M₂ x * Φ x = 0 := by
    ext i j
    have hmul_j := pfaffianCurvature_mulVec_eq_zero_of_contDiffAt
      (hM₁.differentiableAt (hU.mem_nhds hx)) (hM₂.differentiableAt (hU.mem_nhds hx))
      (hcol_cd j) (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦
        isPfaffianMatrixSolutionOn_iff_cols.mp hΦ_sol j y hy)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hmul_j i
  have hdet := (Matrix.isUnit_iff_isUnit_det (Φ x)).mp (hΦ_unit x hx)
  calc
    pfaffianCurvature M₁ M₂ x = pfaffianCurvature M₁ M₂ x * (Φ x * (Φ x)⁻¹) := by
      rw [Matrix.mul_nonsing_inv (Φ x) hdet, mul_one]
    _ = (pfaffianCurvature M₁ M₂ x * Φ x) * (Φ x)⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hmul, zero_mul]

/-! ### 2. Frobenius Integrability on Open Rectangles `I₁ ×ˢ I₂` -/

private lemma analyticAt_matrix_iff' {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] {F : X → Matrix n n ℂ} {x₀ : X} :
    AnalyticAt ℝ F x₀ ↔ ∀ i j : n, AnalyticAt ℝ (fun x ↦ F x i j) x₀ :=
  analyticAt_pi_iff.trans (forall_congr' fun _ ↦ analyticAt_pi_iff)

private lemma analyticAt_matrix_mul' {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] {F G : X → Matrix n n ℂ} {x₀ : X}
    (hF : AnalyticAt ℝ F x₀) (hG : AnalyticAt ℝ G x₀) :
    AnalyticAt ℝ (fun x ↦ F x * G x) x₀ := by
  classical
  rw [analyticAt_matrix_iff'] at hF hG ⊢
  exact fun i j ↦ Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ (hF i l).mul (hG l j)

private lemma analyticAt_matrix_mulVec' {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] {F : X → Matrix n n ℂ} {v : X → n → ℂ} {x₀ : X}
    (hF : AnalyticAt ℝ F x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x ↦ F x *ᵥ v x) x₀ := by
  classical
  rw [analyticAt_matrix_iff'] at hF; rw [analyticAt_pi_iff] at hv ⊢
  exact fun i ↦ Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (hF i j).mul (hv j)

private lemma hasDerivAt_matrix_mul_const {n : Type*} [Fintype n] {F : ℝ → Matrix n n ℂ}
    {F' C : Matrix n n ℂ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ F τ * C) (F' * C) t := by
  refine hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_
  have hsum := hasDerivAt_finset_sum' Finset.univ fun l _ ↦
    ((hasDerivAt_matrix_iff'.mp hF) i l).mul_const (C l j)
  exact hsum.congr_deriv (by simp [Matrix.mul_apply])

private lemma hasDerivAt_matrix_mulVec_const {n : Type*} [Fintype n] {F : ℝ → Matrix n n ℂ}
    {F' : Matrix n n ℂ} {v₀ : n → ℂ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ F τ *ᵥ v₀) (F' *ᵥ v₀) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum := hasDerivAt_finset_sum' Finset.univ fun j _ ↦
    ((hasDerivAt_matrix_iff'.mp hF) i j).mul_const (v₀ j)
  exact hsum.congr_deriv (by simp [Matrix.mulVec, dotProduct])

/-- Local Frobenius theorem (fundamental matrix version): on an open rectangle `I₁ ×ˢ I₂`
(`I₁, I₂` open and convex) where `M₁, M₂` are real-analytic and `IsPfaffianIntegrableOn`, there
exists a unique invertible, jointly real-analytic fundamental matrix `Φ` solving `∂₁ Φ = M₁ * Φ`,
`∂₂ Φ = M₂ * Φ` with `Φ x₀ = 1`. -/
theorem exists_unique_pfaffian_fundamentalMatrix_rectangle_analytic {n : Type*} [Fintype n]
    [DecidableEq n] {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ I₁ ×ˢ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂)) :
    ∃ Φ : ℝ × ℝ → Matrix n n ℂ, AnalyticOnNhd ℝ Φ (I₁ ×ˢ I₂) ∧ Φ x₀ = 1 ∧
      (∀ x ∈ I₁ ×ˢ I₂, IsUnit (Φ x)) ∧ IsPfaffianMatrixSolutionOn M₁ M₂ Φ (I₁ ×ˢ I₂) ∧
      ∀ Ψ : ℝ × ℝ → Matrix n n ℂ, Ψ x₀ = 1 → IsPfaffianMatrixSolutionOn M₁ M₂ Ψ (I₁ ×ˢ I₂) →
        Set.EqOn Ψ Φ (I₁ ×ˢ I₂) := by
  let a₀ := x₀.1; let b₀ := x₀.2
  have hM₁_line : AnalyticOnNhd ℝ (fun p : ℝ × Unit ↦ M₁ (p.1, b₀)) (I₁ ×ˢ Set.univ) :=
    fun p hp ↦ (hM₁ (p.1, b₀) ⟨hp.1, hx₀.2⟩).comp_of_eq
      ((ContinuousLinearMap.fst ℝ ℝ Unit).analyticAt p |>.prod analyticAt_const) rfl
  obtain ⟨W_prod, hW_an, hW_init, hW_unit, hW_ode, -⟩ :=
    exists_unique_parametric_fundamentalMatrix_analytic hI₁ hI₁_conv isOpen_univ hx₀.1 hM₁_line
  let W : ℝ → Matrix n n ℂ := fun t ↦ W_prod (t, ())
  have hW_an1 : AnalyticOnNhd ℝ W I₁ := fun t ht ↦
    (hW_an (t, ()) ⟨ht, trivial⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  let M₂_swap : ℝ × ℝ → Matrix n n ℂ := fun q ↦ M₂ (q.2, q.1)
  have hM₂_swap : AnalyticOnNhd ℝ M₂_swap (I₂ ×ˢ I₁) := fun q hq ↦
    (hM₂ (q.2, q.1) ⟨hq.2, hq.1⟩).comp_of_eq
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt q) rfl
  obtain ⟨Ψ, hΨ_an, hΨ_init, hΨ_unit, hΨ_ode, -⟩ :=
    exists_unique_parametric_fundamentalMatrix_analytic hI₂ hI₂_conv hI₁ hx₀.2 hM₂_swap
  let Φ : ℝ × ℝ → Matrix n n ℂ := fun p ↦ Ψ (p.2, p.1) * W p.1
  have hΦ_an : AnalyticOnNhd ℝ Φ (I₁ ×ˢ I₂) := fun p hp ↦
    analyticAt_matrix_mul'
      ((hΨ_an (p.2, p.1) ⟨hp.2, hp.1⟩).comp_of_eq
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt p) rfl)
      ((hW_an1 p.1 hp.1).comp_of_eq ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p) rfl)
  have hΦ_init : Φ x₀ = 1 := by
    dsimp [Φ, W, a₀, b₀]; rw [hΨ_init x₀.1 hx₀.1, hW_init () trivial, one_mul]
  have hΦ_unit : ∀ x ∈ I₁ ×ˢ I₂, IsUnit (Φ x) := fun x hx ↦
    (hΨ_unit x.2 hx.2 x.1 hx.1).mul (hW_unit x.1 hx.1 () trivial)
  have hΦ_snd : ∀ x ∈ I₁ ×ˢ I₂, HasDerivAt (fun s ↦ Φ (x.1, s)) (M₂ x * Φ x) x.2 := fun x hx ↦ by
    have hd := hasDerivAt_matrix_mul_const (C := W x.1) (hΨ_ode x.2 hx.2 x.1 hx.1)
    simpa [Φ, M₂_swap, Matrix.mul_assoc] using hd
  have hM₁_diff : ∀ x ∈ I₁ ×ˢ I₂, DifferentiableAt ℝ M₁ x := fun x hx ↦
    (hM₁ x hx).differentiableAt
  have hM₂_diff : ∀ x ∈ I₁ ×ˢ I₂, DifferentiableAt ℝ M₂ x := fun x hx ↦
    (hM₂ x hx).differentiableAt
  let Z : ℝ × ℝ → Matrix n n ℂ := fun x ↦ fderiv ℝ Φ x (1, 0) - M₁ x * Φ x
  have hZ_eq : ∀ x ∈ I₁ ×ˢ I₂, Z x = 0 := by
    intro x hx
    have hZ_b0 : Z (x.1, b₀) = 0 := by
      have hev : (fun t ↦ Φ (t, b₀)) =ᶠ[𝓝 x.1] W := by
        filter_upwards [hI₁.mem_nhds hx.1] with t ht
        simp [Φ, b₀, hΨ_init t ht]
      have hderiv_Φ : HasDerivAt (fun t ↦ Φ (t, b₀)) (M₁ (x.1, b₀) * Φ (x.1, b₀)) x.1 := by
        have hW_at := hW_ode x.1 hx.1 () trivial
        refine (hW_at.congr_of_eventuallyEq hev).congr_deriv ?_
        simp [Φ, b₀, hΨ_init x.1 hx.1, W]
      have hf1 : fderiv ℝ Φ (x.1, b₀) (1, 0) = M₁ (x.1, b₀) * Φ (x.1, b₀) :=
        fderiv_apply_fst_of_hasDerivAt ((hΦ_an (x.1, b₀) ⟨hx.1, hx₀.2⟩).differentiableAt)
          hderiv_Φ
      simp [Z, hf1]
    have hZ_ode : ∀ s ∈ I₂, HasDerivAt (fun τ ↦ Z (x.1, τ)) (M₂ (x.1, s) * Z (x.1, s)) s := by
      intro s hs
      set y : ℝ × ℝ := (x.1, s)
      have hy : y ∈ I₁ ×ˢ I₂ := ⟨hx.1, hs⟩
      have hΦ_cd : ContDiffAt ℝ 2 Φ y := (hΦ_an y hy).contDiffAt
      have hΦ_diff : DifferentiableAt ℝ Φ y := hΦ_cd.differentiableAt two_ne_zero
      have h2_ev : (fun p ↦ fderiv ℝ Φ p (0, 1)) =ᶠ[𝓝 y] fun p ↦ M₂ p * Φ p := by
        filter_upwards [(hI₁.prod hI₂).mem_nhds hy] with p hp
        exact fderiv_apply_snd_of_hasDerivAt ((hΦ_an p hp).differentiableAt)
          (hasDerivAt_matrix_iff'.mpr fun i j ↦ (hasDerivAt_matrix_iff'.mp (hΦ_snd p hp)) i j)
      have hdf1 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ Φ p (1, 0)) y :=
        differentiableAt_fderiv_apply hΦ_cd ((1 : ℝ), (0 : ℝ))
      have hZ_diff_y : DifferentiableAt ℝ Z y :=
        hdf1.sub (hasFDerivAt_matrix_mul (hM₁_diff y hy) hΦ_diff).1
      have hd_f1 : fderiv ℝ (fun p ↦ fderiv ℝ Φ p (1, 0)) y (0, 1) =
          fderiv ℝ M₂ y (1, 0) * Φ y + M₂ y * fderiv ℝ Φ y (1, 0) := by
        have h1 := fderiv_fderiv_apply_eq hΦ_cd ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
        have h2 := (hΦ_cd.isSymmSndFDerivAt (by simp)).eq ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
        have h3 := fderiv_fderiv_apply_eq hΦ_cd ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
        have h4 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] Matrix n n ℂ ↦ L ((1 : ℝ), (0 : ℝ)))
          h2_ev.fderiv_eq
        have h5 := (hasFDerivAt_matrix_mul (hM₂_diff y hy) hΦ_diff).2 ((1 : ℝ), (0 : ℝ))
        exact h1.trans (h2.trans (h3.symm.trans (h4.trans h5)))
      have h2_y : fderiv ℝ Φ y (0, 1) = M₂ y * Φ y := h2_ev.self_of_nhds
      have hd_M1Φ : fderiv ℝ (fun p ↦ M₁ p * Φ p) y (0, 1) =
          fderiv ℝ M₁ y (0, 1) * Φ y + M₁ y * (M₂ y * Φ y) := by
        rw [(hasFDerivAt_matrix_mul (hM₁_diff y hy) hΦ_diff).2 (0, 1), h2_y]
      have hd_Z : fderiv ℝ Z y (0, 1) = M₂ y * Z y := by
        have hsub : fderiv ℝ Z y =
            fderiv ℝ (fun p ↦ fderiv ℝ Φ p (1, 0)) y - fderiv ℝ (fun p ↦ M₁ p * Φ p) y :=
          fderiv_sub hdf1 (hasFDerivAt_matrix_mul (hM₁_diff y hy) hΦ_diff).1
        rw [hsub, sub_apply, hd_f1, hd_M1Φ]
        have hcurv : pfaffianCurvature M₁ M₂ y = 0 := hint y hy
        rw [pfaffianCurvature_apply] at hcurv
        have hcurv_eq :
            fderiv ℝ M₂ y (1, 0) - fderiv ℝ M₁ y (0, 1) = M₁ y * M₂ y - M₂ y * M₁ y := by
          ext i j
          have hcurv_ij := congrFun (congrFun hcurv i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hcurv_ij ⊢
          linear_combination -hcurv_ij
        dsimp [Z]
        calc
          fderiv ℝ M₂ y (1, 0) * Φ y + M₂ y * fderiv ℝ Φ y (1, 0) -
              (fderiv ℝ M₁ y (0, 1) * Φ y + M₁ y * (M₂ y * Φ y))
              = (fderiv ℝ M₂ y (1, 0) - fderiv ℝ M₁ y (0, 1)) * Φ y +
                  M₂ y * fderiv ℝ Φ y (1, 0) - M₁ y * (M₂ y * Φ y) := by
                simp only [sub_mul]; abel
          _ = (M₁ y * M₂ y - M₂ y * M₁ y) * Φ y +
                  M₂ y * fderiv ℝ Φ y (1, 0) - M₁ y * (M₂ y * Φ y) := by rw [hcurv_eq]
          _ = M₂ y * (fderiv ℝ Φ y (1, 0) - M₁ y * Φ y) := by
                simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel
      have hline : HasDerivAt (fun τ : ℝ ↦ (x.1, τ)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s x.1).prodMk (hasDerivAt_id s)
      refine hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_
      have hZ_ij :=
        ((matEntryCLM i j).hasFDerivAt.comp y hZ_diff_y.hasFDerivAt).comp_hasDerivAt s hline
      refine hZ_ij.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      change matEntryCLM i j (fderiv ℝ Z y (0, 1)) = _
      rw [matEntryCLM_apply, hd_Z]
    exact eqOn_of_hasDerivAt_matrix_linearODE hI₂_conv hx₀.2
      (hM₂.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx.1, hs⟩)
      (Y₁ := fun s ↦ Z (x.1, s)) (Y₂ := fun _ ↦ (0 : Matrix n n ℂ))
      hZ_b0 hZ_ode (fun _ _ ↦ hasDerivAt_matrix_iff'.mpr fun i j ↦ by
        simpa using hasDerivAt_const _ (0 : ℂ)) hx.2
  have hΦ_fst : ∀ x ∈ I₁ ×ˢ I₂, HasDerivAt (fun t ↦ Φ (t, x.2)) (M₁ x * Φ x) x.1 := by
    intro x hx
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    have hZ0 : fderiv ℝ Φ x (1, 0) = M₁ x * Φ x := sub_eq_zero.mp (hZ_eq x hx)
    refine hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_
    have hd := ((matEntryCLM i j).hasFDerivAt.comp x
      (hΦ_an x hx).differentiableAt.hasFDerivAt).comp_hasDerivAt x.1 hline
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    change matEntryCLM i j (fderiv ℝ Φ x (1, 0)) = _
    rw [matEntryCLM_apply, hZ0]
  refine ⟨Φ, hΦ_an, hΦ_init, hΦ_unit, fun x hx ↦ ⟨hΦ_fst x hx, hΦ_snd x hx⟩,
    fun Ψ hΨ0 hΨsol ↦ eqOn_of_isPfaffianMatrixSolutionOn (hI₁.prod hI₂)
      (hI₁_conv.prod hI₂_conv).isPreconnected hx₀ hM₁.continuousOn hM₂.continuousOn
      (hΨ0.trans hΦ_init.symm) hΨsol fun x hx ↦ ⟨hΦ_fst x hx, hΦ_snd x hx⟩⟩

/-- Local Frobenius theorem (vector Cauchy problem): on an open rectangle `I₁ ×ˢ I₂`
(`I₁, I₂` open and convex) where `M₁, M₂` are real-analytic and `IsPfaffianIntegrableOn`, there
exists a unique jointly real-analytic solution `v` with `v x₀ = v₀`. -/
theorem exists_unique_pfaffian_rectangle_analytic {n : Type*} [Fintype n]
    {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁) (hI₁_conv : Convex ℝ I₁)
    (hI₂ : IsOpen I₂) (hI₂_conv : Convex ℝ I₂) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ I₁ ×ˢ I₂)
    {M₁ M₂ : ℝ × ℝ → Matrix n n ℂ} (hM₁ : AnalyticOnNhd ℝ M₁ (I₁ ×ˢ I₂))
    (hM₂ : AnalyticOnNhd ℝ M₂ (I₁ ×ˢ I₂)) (hint : IsPfaffianIntegrableOn M₁ M₂ (I₁ ×ˢ I₂))
    (v₀ : n → ℂ) :
    ∃ v : ℝ × ℝ → n → ℂ, AnalyticOnNhd ℝ v (I₁ ×ˢ I₂) ∧ v x₀ = v₀ ∧
      IsPfaffianSolutionOn M₁ M₂ v (I₁ ×ˢ I₂) ∧
      ∀ w : ℝ × ℝ → n → ℂ, w x₀ = v₀ → IsPfaffianSolutionOn M₁ M₂ w (I₁ ×ˢ I₂) →
        Set.EqOn w v (I₁ ×ˢ I₂) := by
  classical
  obtain ⟨Φ, hΦ_an, hΦ_init, -, hΦ_sol, -⟩ :=
    exists_unique_pfaffian_fundamentalMatrix_rectangle_analytic hI₁ hI₁_conv hI₂ hI₂_conv hx₀
      hM₁ hM₂ hint
  let v : ℝ × ℝ → n → ℂ := fun x ↦ Φ x *ᵥ v₀
  have hv_an : AnalyticOnNhd ℝ v (I₁ ×ˢ I₂) := fun x hx ↦
    analyticAt_matrix_mulVec' (hΦ_an x hx) analyticAt_const
  have hv_init : v x₀ = v₀ := by simp [v, hΦ_init]
  have hv_sol : IsPfaffianSolutionOn M₁ M₂ v (I₁ ×ˢ I₂) := fun x hx ↦
    ⟨by simpa [v, Matrix.mulVec_mulVec] using hasDerivAt_matrix_mulVec_const (hΦ_sol x hx).1,
     by simpa [v, Matrix.mulVec_mulVec] using hasDerivAt_matrix_mulVec_const (hΦ_sol x hx).2⟩
  refine ⟨v, hv_an, hv_init, hv_sol, fun w hw0 hwsol ↦
    eqOn_box_of_isPfaffianSolutionOn hI₁_conv hI₂_conv hx₀ hM₁.continuousOn hM₂.continuousOn
      (hw0.trans hv_init.symm) hwsol hv_sol⟩

/-! ### 3. Explicit `2 × 2` Zero-Curvature and Nonzero-Curvature Examples -/

/-- Explicit zero-curvature example on `ℝ × ℝ`: `M₁(x, y) = cos x * J`, `M₂(x, y) = cos y * J`
(`J = !![0, 1; -1, 0]`) satisfies `IsPfaffianIntegrableOn` and admits an explicit global
real-analytic invertible fundamental matrix. -/
theorem exists_pfaffianIntegrableWitness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let M₁ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ (Real.cos p.1 : ℂ) • J
    let M₂ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ (Real.cos p.2 : ℂ) • J
    AnalyticOnNhd ℝ M₁ Set.univ ∧ AnalyticOnNhd ℝ M₂ Set.univ ∧
      IsPfaffianIntegrableOn M₁ M₂ Set.univ ∧
      ∃ Φ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ, AnalyticOnNhd ℝ Φ Set.univ ∧ Φ (0, 0) = 1 ∧
        (∀ x, IsUnit (Φ x)) ∧ IsPfaffianMatrixSolutionOn M₁ M₂ Φ Set.univ := by
  intro J M₁ M₂
  have hc1 : ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (Real.cos q.1 : ℂ)) p := fun p ↦
    (Complex.ofRealCLM.analyticAt _).comp
      (Real.analyticAt_cos.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p))
  have hc2 : ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (Real.cos q.2 : ℂ)) p := fun p ↦
    (Complex.ofRealCLM.analyticAt _).comp
      (Real.analyticAt_cos.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p))
  have hM₁_an : AnalyticOnNhd ℝ M₁ Set.univ := fun p _ ↦
    analyticAt_matrix_iff'.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₁, J])
      · exact (hc1 p).congr (Eventually.of_forall fun _ ↦ by simp [M₁, J])
      · exact (hc1 p).neg.congr (Eventually.of_forall fun _ ↦ by simp [M₁, J])
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₁, J])
  have hM₂_an : AnalyticOnNhd ℝ M₂ Set.univ := fun p _ ↦
    analyticAt_matrix_iff'.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₂, J])
      · exact (hc2 p).congr (Eventually.of_forall fun _ ↦ by simp [M₂, J])
      · exact (hc2 p).neg.congr (Eventually.of_forall fun _ ↦ by simp [M₂, J])
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₂, J])
  let Φ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦
    let θ := Real.sin p.1 + Real.sin p.2
    !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)]
  have hΦ_an : AnalyticOnNhd ℝ Φ Set.univ := fun p _ ↦ by
    have hθ : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.sin q.1 + Real.sin q.2) p :=
      (Real.analyticAt_sin.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p)).add
        (Real.analyticAt_sin.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p))
    have hcθ : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (Real.cos (Real.sin q.1 + Real.sin q.2) : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_cos.comp hθ)
    have hsθ : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (Real.sin (Real.sin q.1 + Real.sin q.2) : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_sin.comp hθ)
    exact analyticAt_matrix_iff'.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact hcθ.congr (Eventually.of_forall fun _ ↦ by simp [Φ])
      · exact hsθ.congr (Eventually.of_forall fun _ ↦ by simp [Φ])
      · exact hsθ.neg.congr (Eventually.of_forall fun _ ↦ by simp [Φ])
      · exact hcθ.congr (Eventually.of_forall fun _ ↦ by simp [Φ])
  have hΦ_0 : Φ (0, 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  have hΦ_unit : ∀ p : ℝ × ℝ, IsUnit (Φ p) := fun p ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp only [Φ, Matrix.det_fin_two_of]
    norm_cast
    rw [mul_neg, sub_neg_eq_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    exact one_ne_zero
  have hΦ_sol : IsPfaffianMatrixSolutionOn M₁ M₂ Φ Set.univ := fun p _ ↦ by
    refine ⟨hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_, hasDerivAt_matrix_iff'.mpr fun i j ↦ ?_⟩
    · have hang : HasDerivAt (fun t ↦ Real.sin t + Real.sin p.2) (Real.cos p.1) p.1 := by
        simpa using (Real.hasDerivAt_sin p.1).add_const (Real.sin p.2)
      have hcos : HasDerivAt (fun t ↦ (Real.cos (Real.sin t + Real.sin p.2) : ℂ))
          ((-Real.sin (Real.sin p.1 + Real.sin p.2) * Real.cos p.1 : ℝ) : ℂ) p.1 :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hang.cos).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hsin : HasDerivAt (fun t ↦ (Real.sin (Real.sin t + Real.sin p.2) : ℂ))
          ((Real.cos (Real.sin p.1 + Real.sin p.2) * Real.cos p.1 : ℝ) : ℂ) p.1 :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hang.sin).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      fin_cases i <;> fin_cases j
      · convert hcos using 1
        · ext t; simp [Φ]
        · simp [Φ, M₁, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · convert hsin using 1
        · ext t; simp [Φ]
        · simp [Φ, M₁, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · convert hsin.neg using 1
        · ext t; simp [Φ]
        · simp [Φ, M₁, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · convert hcos using 1
        · ext t; simp [Φ]
        · simp [Φ, M₁, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · have hang : HasDerivAt (fun s ↦ Real.sin p.1 + Real.sin s) (Real.cos p.2) p.2 := by
        simpa using (Real.hasDerivAt_sin p.2).const_add (Real.sin p.1)
      have hcos : HasDerivAt (fun s ↦ (Real.cos (Real.sin p.1 + Real.sin s) : ℂ))
          ((-Real.sin (Real.sin p.1 + Real.sin p.2) * Real.cos p.2 : ℝ) : ℂ) p.2 :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 hang.cos).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hsin : HasDerivAt (fun s ↦ (Real.sin (Real.sin p.1 + Real.sin s) : ℂ))
          ((Real.cos (Real.sin p.1 + Real.sin p.2) * Real.cos p.2 : ℝ) : ℂ) p.2 :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 hang.sin).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      fin_cases i <;> fin_cases j
      · convert hcos using 1
        · ext s; simp [Φ]
        · simp [Φ, M₂, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · convert hsin using 1
        · ext s; simp [Φ]
        · simp [Φ, M₂, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · convert hsin.neg using 1
        · ext s; simp [Φ]
        · simp [Φ, M₂, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · convert hcos using 1
        · ext s; simp [Φ]
        · simp [Φ, M₂, J, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hint : IsPfaffianIntegrableOn M₁ M₂ Set.univ :=
    isPfaffianIntegrableOn_of_isPfaffianMatrixSolutionOn isOpen_univ
      hM₁_an.differentiableOn hM₂_an.differentiableOn (hΦ_an.contDiffOn isOpen_univ.uniqueDiffOn)
      (fun x _ ↦ hΦ_unit x) hΦ_sol
  exact ⟨hM₁_an, hM₂_an, hint, Φ, hΦ_an, hΦ_0, hΦ_unit, hΦ_sol⟩

/-- Explicit non-integrable example on `ℝ × ℝ`: `M₁(x, y) = !![0, (y : ℂ); 0, 0]`, `M₂ = 0` has
nonzero curvature at `(0, 0)` and admits no invertible `C^2` matrix solution on `ℝ × ℝ`. -/
theorem exists_pfaffianNonIntegrableWitness :
    let M₁ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ !![0, (p.2 : ℂ); 0, 0]
    let M₂ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 0
    pfaffianCurvature M₁ M₂ (0, 0) ≠ 0 ∧ ¬ IsPfaffianIntegrableOn M₁ M₂ Set.univ ∧
      ¬ ∃ Φ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ 2 Φ Set.univ ∧
        (∀ x, IsUnit (Φ x)) ∧ IsPfaffianMatrixSolutionOn M₁ M₂ Φ Set.univ := by
  intro M₁ M₂
  have hM₁_an : AnalyticOnNhd ℝ M₁ Set.univ := fun p _ ↦
    analyticAt_matrix_iff'.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₁])
      · exact ((Complex.ofRealCLM.analyticAt _).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p)).congr
          (Eventually.of_forall fun _ ↦ by simp [M₁])
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₁])
      · exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p).congr
          (Eventually.of_forall fun _ ↦ by simp [M₁])
  have hM₂_an : AnalyticOnNhd ℝ M₂ Set.univ := fun _ _ ↦ analyticAt_const
  have hd_M1 : fderiv ℝ M₁ (0, 0) (0, 1) = !![(0 : ℂ), 1; 0, 0] := by
    have h01 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_id (0 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hd_ij : ∀ i j : Fin 2, HasDerivAt (fun s ↦ M₁ (0, s) i j)
        ((!![(0 : ℂ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simpa [M₁] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
      · simpa [M₁] using h01
      · simpa [M₁] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
      · simpa [M₁] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    exact fderiv_apply_snd_of_hasDerivAt (hM₁_an (0, 0) trivial).differentiableAt
      (hasDerivAt_matrix_iff'.mpr hd_ij)
  have hd_M2 : fderiv ℝ M₂ (0, 0) (1, 0) = 0 := by simp [M₂]
  have hcurv : pfaffianCurvature M₁ M₂ (0, 0) = !![(0 : ℂ), 1; 0, 0] := by
    rw [pfaffianCurvature_apply, hd_M1, hd_M2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
  have hne : pfaffianCurvature M₁ M₂ (0, 0) ≠ 0 := by
    intro hzero
    have h01 := congrFun (congrFun hzero 0) 1
    rw [hcurv] at h01
    norm_num at h01
  have hnot_int : ¬ IsPfaffianIntegrableOn M₁ M₂ Set.univ := fun hint ↦ hne (hint (0, 0) trivial)
  refine ⟨hne, hnot_int, ?_⟩
  rintro ⟨Φ, hΦ_cd, hΦ_u, hΦ_sol⟩
  exact hnot_int (isPfaffianIntegrableOn_of_isPfaffianMatrixSolutionOn isOpen_univ
    hM₁_an.differentiableOn hM₂_an.differentiableOn hΦ_cd (fun x _ ↦ hΦ_u x) hΦ_sol)

end ODE
