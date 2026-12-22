module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Parametric Real-Analytic Linear Ordinary Differential Equations

Global existence, uniqueness, fundamental-matrix invertibility, joint real-analyticity in time and
finite-dimensional parameters, parameter periodicity, and conjugate-transpose adjoint evolution for
parametric linear systems `∂_t v(t, μ) = M(t, μ) *ᵥ v(t, μ)`, `v(t₀, μ) = v₀(μ)`.

## Main declarations

* `ODE.eqOn_of_hasDerivAt_linearODE`, `ODE.eqOn_of_hasDerivAt_matrix_linearODE`: global uniqueness
  on convex intervals for vector and matrix solutions.
* `ODE.exists_unique_parametric_fundamentalMatrix_analytic`,
  `ODE.exists_unique_parametric_linearODE_analytic`: existence, uniqueness, invertibility, and
  joint real-analyticity of `Φ : ℝ × P → Matrix n n ℂ` and `v : ℝ × P → n → ℂ` on `I ×ˢ U`.
* `ODE.parametric_linearODE_periodic_zsmul`, `ODE.parametric_linearODE_periodic_int_mul`,
  `ODE.parametric_fundamentalMatrix_periodic_int_mul`: invariance under integer parameter shifts.
* `ODE.analyticOnNhd_star_comp`, `ODE.hasDerivAt_star_of_parametric_linearODE`,
  `ODE.hasDerivAt_star_of_isHermitian_linearODE`, `ODE.hasDerivAt_star_of_skewHermitian_linearODE`,
  `ODE.parametric_linearODE_star_periodic_int_mul`: conjugate analyticity, adjoint evolution, and
  periodicity of `star v`.
* `ODE.parametricPeriodicWitnessMatrix`, `ODE.parametricPeriodicWitnessSol`,
  `ODE.exists_parametricPeriodicWitness`: explicit nonautonomous `2 × 2` `2π`-periodic witness.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Elementwise NNReal

namespace ODE

/-! ### 1. Matrix Norm Bounds, Entrywise Analyticity, and Linear ODE Uniqueness -/

private lemma continuousOn_sum {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {u : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_matrix_iff {n : Type*} [Finite n] {f : ℝ → Matrix n n ℂ}
    {f' : Matrix n n ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j : n, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ : Fintype n := Fintype.ofFinite n
  exact ⟨fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j,
   fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j⟩

private lemma hasDerivAt_finset_sum {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ}
    {t : ℝ} (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ ∑ i ∈ u, f i s) (∑ i ∈ u, f' i) t :=
  (HasDerivAt.sum hf).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

private def matrixEntryCLM {n : Type*} (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) i)

private lemma norm_one_matrix_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma norm_mul_matrix_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ‖A * B‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]; intro i j; rw [Matrix.mul_apply]
  calc
    ‖∑ l : n, A i l * B l j‖ ≤ ∑ l : n, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun _ _ ↦ by
        rw [norm_mul]
        exact mul_le_mul A.norm_apply_le_norm B.norm_apply_le_norm (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_mulVec_matrix_le {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  calc
    ‖∑ j : n, A i j * v j‖ ≤ ∑ j : n, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul A.norm_apply_le_norm (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma analyticAt_matrix_iff {𝕜 X n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace 𝕜 ℂ] [Fintype n]
    {F : X → Matrix n n ℂ} {x₀ : X} :
    AnalyticAt 𝕜 F x₀ ↔ ∀ i j : n, AnalyticAt 𝕜 (fun x ↦ F x i j) x₀ :=
  analyticAt_pi_iff.trans (forall_congr' fun _ ↦ analyticAt_pi_iff)

private lemma analyticAt_matrix_mul {𝕜 X n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAlgebra 𝕜 ℂ] [Fintype n]
    {F G : X → Matrix n n ℂ} {x₀ : X} (hF : AnalyticAt 𝕜 F x₀) (hG : AnalyticAt 𝕜 G x₀) :
    AnalyticAt 𝕜 (fun x ↦ F x * G x) x₀ := by
  classical
  rw [analyticAt_matrix_iff] at hF hG ⊢
  exact fun i j ↦ Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ (hF i l).mul (hG l j)

private lemma analyticAt_matrix_mulVec {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] {F : X → Matrix n n ℂ} {v : X → n → ℂ} {x₀ : X}
    (hF : AnalyticAt ℝ F x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x ↦ F x *ᵥ v x) x₀ := by
  classical
  rw [analyticAt_matrix_iff] at hF; rw [analyticAt_pi_iff] at hv ⊢
  exact fun i ↦ Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (hF i j).mul (hv j)

private lemma analyticAt_matrix_det {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] [DecidableEq n] {F : X → Matrix n n ℂ} {x₀ : X} (hF : AnalyticAt ℝ F x₀) :
    AnalyticAt ℝ (fun x ↦ (F x).det) x₀ := by
  rw [analyticAt_matrix_iff] at hF
  have hterm : ∀ σ : Equiv.Perm n,
      AnalyticAt ℝ (fun x ↦ Equiv.Perm.sign σ • ∏ i : n, F x (σ i) i) x₀ := fun σ ↦
    ((Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hF (σ i) i).const_smul
      (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).congr
      (Eventually.of_forall fun _ ↦ by simp [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ])
  exact (Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ hterm σ).congr
    (Eventually.of_forall fun _ ↦ by simp [Matrix.det_apply])

private lemma analyticAt_matrix_inv {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] [DecidableEq n] {F : X → Matrix n n ℂ} {x₀ : X}
    (hF : AnalyticAt ℝ F x₀) (hu : IsUnit (F x₀)) : AnalyticAt ℝ (fun x ↦ (F x)⁻¹) x₀ := by
  have hdet_ne : (F x₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (F x₀)).mp hu).ne_zero
  have hinv_c : AnalyticAt ℝ (fun z : ℂ ↦ z⁻¹) (F x₀).det :=
    ((analyticAt_id (𝕜 := ℂ) (z := (F x₀).det)).inv hdet_ne).restrictScalars
  have hdet_inv : AnalyticAt ℝ (fun x ↦ ((F x).det)⁻¹) x₀ :=
    (hinv_c.comp_of_eq (analyticAt_matrix_det hF) rfl).congr (Eventually.of_forall fun _ ↦ rfl)
  rw [analyticAt_matrix_iff] at hF ⊢; intro i j
  have hupd : AnalyticAt ℝ (fun x ↦ (F x).updateRow j (Pi.single i 1)) x₀ :=
    analyticAt_matrix_iff.mpr fun r c ↦ by
      by_cases hrj : r = j
      · subst hrj; simp [Matrix.updateRow_self, analyticAt_const]
      · simp [Matrix.updateRow_ne hrj, hF r c]
  have hadj : AnalyticAt ℝ (fun x ↦ (F x).adjugate i j) x₀ := by
    simpa [Matrix.adjugate_apply] using analyticAt_matrix_det hupd
  exact (hdet_inv.mul hadj).congr (Eventually.of_forall fun _ ↦ by simp [Matrix.inv_def])

/-- Global uniqueness on a convex set `I ⊆ ℝ` for vector solutions of a continuous nonautonomous
linear ordinary differential equation `v'(t) = A(t) *ᵥ v(t)`. -/
theorem eqOn_of_hasDerivAt_linearODE {n : Type*} [Fintype n] {I : Set ℝ} (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {A : ℝ → Matrix n n ℂ} (hA : ContinuousOn A I) {v₁ v₂ : ℝ → n → ℂ}
    (h0 : v₁ t₀ = v₂ t₀) (hv₁ : ∀ t ∈ I, HasDerivAt v₁ (A t *ᵥ v₁ t) t)
    (hv₂ : ∀ t ∈ I, HasDerivAt v₂ (A t *ᵥ v₂ t) t) : Set.EqOn v₁ v₂ I := by
  intro t ht; set a := min t₀ t; set b := max t₀ t
  have hsub : Icc a b ⊆ I := hI_conv.ordConnected.uIcc_subset ht₀ ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  have hbound := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := v₁ - v₂)
    (f' := fun τ ↦ A τ *ᵥ (v₁ τ - v₂ τ)) (a := a) (b := b) (t₀ := t₀) (δ := 0)
    (K := (Fintype.card n : ℝ) * max C 0) (ε := 0) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun τ hτ ↦ by
      simpa [Matrix.mulVec_sub] using
        ((hv₁ τ (hsub hτ)).sub (hv₂ τ (hsub hτ))).hasDerivWithinAt (s := Icc a b))
    (by simp [h0]) (fun τ hτ ↦ by
      rw [add_zero, ← Pi.sub_apply]
      exact (norm_mulVec_matrix_le _ _).trans (by gcongr; exact (hC τ hτ).trans (le_max_left C 0)))
    t ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [gronwallBound_ε0_δ0] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

/-- Global uniqueness on a convex set `I ⊆ ℝ` for matrix solutions of a continuous nonautonomous
linear ordinary differential equation `Y'(t) = A(t) * Y(t)`. -/
theorem eqOn_of_hasDerivAt_matrix_linearODE {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {A : ℝ → Matrix n n ℂ} (hA : ContinuousOn A I)
    {Y₁ Y₂ : ℝ → Matrix n n ℂ} (h0 : Y₁ t₀ = Y₂ t₀) (hY₁ : ∀ t ∈ I, HasDerivAt Y₁ (A t * Y₁ t) t)
    (hY₂ : ∀ t ∈ I, HasDerivAt Y₂ (A t * Y₂ t) t) : Set.EqOn Y₁ Y₂ I := by
  intro t ht; ext i j
  have hcol : ∀ Y : ℝ → Matrix n n ℂ, (∀ τ ∈ I, HasDerivAt Y (A τ * Y τ) τ) →
      ∀ τ ∈ I, HasDerivAt (fun s r ↦ Y s r j) (A τ *ᵥ fun r ↦ Y τ r j) τ := fun Y hY τ hτ ↦
    hasDerivAt_pi.mpr fun r ↦ by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        (hasDerivAt_matrix_iff.mp (hY τ hτ)) r j
  exact congrFun (eqOn_of_hasDerivAt_linearODE hI_conv ht₀ hA
    (funext fun r ↦ congrArg (fun M : Matrix n n ℂ ↦ M r j) h0)
    (hcol Y₁ hY₁) (hcol Y₂ hY₂) ht) i

/-! ### 2. Global Fundamental Matrix for Fixed Parameter via Clamped Dyson Propagators -/

private def matToCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : (n → ℂ) →L[ℂ] (n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

private def clmToMat {n : Type*} [Fintype n] [DecidableEq n]
    (T : (n → ℂ) →L[ℂ] (n → ℂ)) : Matrix n n ℂ :=
  LinearMap.toMatrix' T.toLinearMap

private lemma clmToMat_mul {n : Type*} [Fintype n] [DecidableEq n]
    (S T : (n → ℂ) →L[ℂ] (n → ℂ)) : clmToMat (S * T) = clmToMat S * clmToMat T :=
  LinearMap.toMatrix'_comp S.toLinearMap T.toLinearMap

private lemma clmToMat_matToCLM {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    clmToMat (matToCLM A) = A := Matrix.toMatrix'_mulVecLin A

private def clmToMatCLM (n : Type*) [Fintype n] [DecidableEq n] :
    ((n → ℂ) →L[ℂ] (n → ℂ)) →L[ℝ] Matrix n n ℂ :=
  have : FiniteDimensional ℂ ((n → ℂ) →L[ℂ] (n → ℂ)) := inferInstance
  have : FiniteDimensional ℝ ((n → ℂ) →L[ℂ] (n → ℂ)) := Module.Finite.trans ℂ _
  LinearMap.toContinuousLinearMap
    { toFun := clmToMat
      map_add' := fun _ _ ↦ by ext i j; simp [clmToMat, LinearMap.toMatrix'_apply]
      map_smul' := fun _ _ ↦ by ext i j; simp [clmToMat, LinearMap.toMatrix'_apply] }

private lemma continuous_matToCLM {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (matToCLM (n := n)) := by
  have : FiniteDimensional ℝ (Matrix n n ℂ) := Module.Finite.trans ℂ (Matrix n n ℂ)
  let f : Matrix n n ℂ →ₗ[ℝ] ((n → ℂ) →L[ℂ] (n → ℂ)) :=
    { toFun := matToCLM, map_add' := fun _ _ ↦ by ext v i; simp [matToCLM]
      map_smul' := fun _ _ ↦ by ext v i; simp [matToCLM] }
  exact f.continuous_of_finiteDimensional

private lemma exists_global_fundamentalMatrix_fixed_param {n : Type*} [Fintype n] [DecidableEq n]
    {I : Set ℝ} (hI : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {A : ℝ → Matrix n n ℂ} (hA : ContinuousOn A I) :
    ∃ Φ : ℝ → Matrix n n ℂ, Φ t₀ = 1 ∧ (∀ t ∈ I, IsUnit (Φ t)) ∧
      ∀ t ∈ I, HasDerivAt Φ (A t * Φ t) t := by
  classical
  have hex : ∀ x : I, ∃ (a b : ℝ) (Ψ : ℝ → Matrix n n ℂ),
      Icc a b ⊆ I ∧ t₀ ∈ Ioo a b ∧ (x : ℝ) ∈ Ioo a b ∧ Ψ t₀ = 1 ∧ (∀ τ, IsUnit (Ψ τ)) ∧
      ∀ τ ∈ Ioo a b, HasDerivAt Ψ (A τ * Ψ τ) τ := by
    rintro ⟨t, ht⟩
    have hmin : min t₀ t ∈ I := by rcases min_choice t₀ t with h | h <;> simp [h, ht₀, ht]
    have hmax : max t₀ t ∈ I := by rcases max_choice t₀ t with h | h <;> simp [h, ht₀, ht]
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hI (min t₀ t) hmin
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hI (max t₀ t) hmax
    let a := min t₀ t - r₁ / 2; let b := max t₀ t + r₂ / 2
    have hsub : Icc a b ⊆ I := hI_conv.ordConnected.out
      (hball₁ (by simp [a, abs_of_pos, hr₁, div_lt_self hr₁ one_lt_two]))
      (hball₂ (by simp [b, abs_of_pos, hr₂, div_lt_self hr₂ one_lt_two]))
    have ht₀_ab : t₀ ∈ Ioo a b :=
      ⟨(sub_lt_self _ (half_pos hr₁)).trans_le (min_le_left _ _),
        (le_max_left _ _).trans_lt (lt_add_of_pos_right _ (half_pos hr₂))⟩
    have ht_ab : t ∈ Ioo a b :=
      ⟨(sub_lt_self _ (half_pos hr₁)).trans_le (min_le_right _ _),
        (le_max_right _ _).trans_lt (lt_add_of_pos_right _ (half_pos hr₂))⟩
    let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
    let p : ℝ → ((n → ℂ) →L[ℂ] (n → ℂ)) := fun s ↦ matToCLM (A (clamp (t₀ + s)))
    have hp : Continuous p := continuous_matToCLM.comp (hA.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_id)).comp
        (continuous_const.add continuous_id)) fun _ ↦
        hsub ⟨le_max_left _ _, max_le (ht₀_ab.1.trans ht₀_ab.2).le (min_le_left _ _)⟩)
    refine ⟨a, b, fun τ ↦ clmToMat (TauCeti.dysonSeriesLeft p (τ - t₀)),
      hsub, ht₀_ab, ht_ab, by simp [TauCeti.dysonSeriesLeft_zero, clmToMat], fun τ ↦ ?_,
      fun τ hτ ↦ ?_⟩
    · dsimp only; obtain ⟨u, hu⟩ := TauCeti.isUnit_dysonSeriesLeft hp (τ - t₀); rw [← hu]
      exact ⟨⟨clmToMat u.val, clmToMat u.inv,
        by rw [← clmToMat_mul, u.val_inv]; exact LinearMap.toMatrix'_id,
        by rw [← clmToMat_mul, u.inv_val]; exact LinearMap.toMatrix'_id⟩, rfl⟩
    · have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hp (τ - t₀)).scomp τ
        ((hasDerivAt_id' τ).sub_const t₀)
      have hclamp : clamp (t₀ + (τ - t₀)) = τ := by
        dsimp only [clamp]; rw [add_sub_cancel, min_eq_right hτ.2.le, max_eq_right hτ.1.le]
      refine ((clmToMatCLM n).hasFDerivAt.comp_hasDerivAt τ hd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      change clmToMat ((1 : ℝ) • (p (τ - t₀) * TauCeti.dysonSeriesLeft p (τ - t₀))) = _
      rw [one_smul, clmToMat_mul]; simp only [p, hclamp, clmToMat_matToCLM]
  choose aFn bFn ΨFn hsubFn ht₀Fn htFn hΨ0Fn hΨuFn hΨdFn using hex
  let Φ : ℝ → Matrix n n ℂ := fun t ↦ if ht : t ∈ I then ΨFn ⟨t, ht⟩ t else 1
  have hagree : ∀ (x : I) (s : ℝ), s ∈ Ioo (aFn x) (bFn x) → Φ s = ΨFn x s := by
    intro x s hs; have hsI : s ∈ I := hsubFn x (Ioo_subset_Icc_self hs)
    simp only [Φ, hsI, ↓reduceDIte]
    let y : I := ⟨s, hsI⟩; let J := Ioo (max (aFn x) (aFn y)) (min (bFn x) (bFn y))
    have hJx : J ⊆ Ioo (aFn x) (bFn x) := fun _ hτ ↦
      ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    have hJy : J ⊆ Ioo (aFn y) (bFn y) := fun _ hτ ↦
      ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
    exact eqOn_of_hasDerivAt_matrix_linearODE (convex_Ioo _ _)
      ⟨max_lt (ht₀Fn x).1 (ht₀Fn y).1, lt_min (ht₀Fn x).2 (ht₀Fn y).2⟩
      (hA.mono fun _ hτ ↦ hsubFn x (Ioo_subset_Icc_self (hJx hτ)))
      ((hΨ0Fn y).trans (hΨ0Fn x).symm)
      (fun τ hτ ↦ hΨdFn y τ (hJy hτ)) (fun τ hτ ↦ hΨdFn x τ (hJx hτ))
      ⟨max_lt hs.1 (htFn y).1, lt_min hs.2 (htFn y).2⟩
  refine ⟨Φ, by simp [Φ, ht₀, hΨ0Fn ⟨t₀, ht₀⟩],
    fun t ht ↦ by simp [Φ, ht, hΨuFn ⟨t, ht⟩ t], fun t ht ↦ ?_⟩
  let x : I := ⟨t, ht⟩; rw [hagree x t (htFn x)]
  refine (hΨdFn x t (htFn x)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (htFn x)] with s hs using hagree x s hs

/-! ### 3. Local Complexified Picard Series and Joint Real-Analyticity on `Fin (d + 1) → ℝ` -/

private lemma exists_matrix_complexification {m : ℕ} {n : Type*} [Fintype n]
    {M : (Fin m → ℝ) → Matrix n n ℂ} {a : Fin m → ℝ} (hM : AnalyticAt ℝ M a) :
    ∃ R > (0 : ℝ), ∃ Mℂ : (Fin m → ℂ) → Matrix n n ℂ,
      AnalyticOnNhd ℂ Mℂ (ball (fun k ↦ (a k : ℂ)) R) ∧
      ∀ x ∈ ball a R, Mℂ (fun k ↦ (x k : ℂ)) = M x := by
  let f : (Fin m → ℝ) → ((n × n) × Fin 2) → ℝ := fun x p ↦
    if p.2 = 0 then (M x p.1.1 p.1.2).re else (M x p.1.1 p.1.2).im
  have hf : AnalyticAt ℝ f a := analyticAt_pi_iff.mpr fun ⟨⟨i, j⟩, k⟩ ↦ by
    fin_cases k
    · exact (Complex.reCLM.analyticAt _).comp ((analyticAt_matrix_iff.mp hM) i j)
    · exact (Complex.imCLM.analyticAt _).comp ((analyticAt_matrix_iff.mp hM) i j)
  obtain ⟨R, hR, F, hF_an, hF_eq, -⟩ := hf.exists_complexification_pi
  refine ⟨R, hR, fun z i j ↦ F z ((i, j), 0) + F z ((i, j), 1) * Complex.I,
    fun z hz ↦ analyticAt_matrix_iff.mpr fun i j ↦
      ((analyticAt_pi_iff.mp (hF_an z hz)) ((i, j), 0)).add
        (((analyticAt_pi_iff.mp (hF_an z hz)) ((i, j), 1)).mul analyticAt_const),
    fun x hx ↦ ?_⟩
  ext i j
  have h0 := congrFun (hF_eq x hx) ((i, j), 0); have h1 := congrFun (hF_eq x hx) ((i, j), 1)
  simp only [f, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff] at h0 h1
  dsimp only; rw [h0, h1]; exact Complex.re_add_im (M x i j)

private def clamp01 (θ : ℝ) : ℝ := max 0 (min 1 θ)

private lemma clamp01_mem (θ : ℝ) : clamp01 θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private def radialPoint {d : ℕ} (z₀ z : Fin (d + 1) → ℂ) (w : ℂ) : Fin (d + 1) → ℂ :=
  Fin.cons (z₀ 0 + w * (z 0 - z₀ 0)) (Fin.tail z)

private lemma radialPoint_mem_ball {d : ℕ} {z₀ z : Fin (d + 1) → ℂ} {r : ℝ}
    (hz : z ∈ ball z₀ r) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    radialPoint z₀ z (θ : ℂ) ∈ ball z₀ r := by
  have hr : 0 < r := pos_of_mem_ball hz; rw [mem_ball_iff_norm] at hz ⊢
  refine (pi_norm_lt_iff hr).mpr fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k
  · simp only [radialPoint, Pi.sub_apply, Fin.cons_zero]
    rw [show z₀ 0 + (θ : ℂ) * (z 0 - z₀ 0) - z₀ 0 = (θ : ℂ) * (z 0 - z₀ 0) by ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans_lt
      ((norm_le_pi_norm (z - z₀) 0).trans_lt hz)
  · exact (norm_le_pi_norm (z - z₀) j.succ).trans_lt hz

private lemma analyticAt_radialPoint {d : ℕ} (z₀ : Fin (d + 1) → ℂ) (p : (Fin (d + 1) → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (Fin (d + 1) → ℂ) × ℂ ↦ radialPoint z₀ q.1 q.2) p := by
  rw [analyticAt_pi_iff]; refine fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k
  · have hz0 := ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (d + 1))).comp
      (ContinuousLinearMap.fst ℂ (Fin (d + 1) → ℂ) ℂ)).analyticAt p
    exact analyticAt_const.add (((ContinuousLinearMap.snd ℂ (Fin (d + 1) → ℂ) ℂ).analyticAt p).mul
      (hz0.sub analyticAt_const))
  · exact ((ContinuousLinearMap.proj (R := ℂ) j.succ).comp
      (ContinuousLinearMap.fst ℂ (Fin (d + 1) → ℂ) ℂ)).analyticAt p

private def picardTerm {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (Mℂ : (Fin (d + 1) → ℂ) → Matrix n n ℂ) (z₀ : Fin (d + 1) → ℂ) :
    ℕ → (Fin (d + 1) → ℂ) → Matrix n n ℂ
  | 0 => fun _ ↦ 1
  | k + 1 => fun z i j ↦ ∫ θ in Icc (0 : ℝ) 1,
      (z 0 - z₀ 0) * (Mℂ (radialPoint z₀ z (clamp01 θ)) *
        picardTerm Mℂ z₀ k (radialPoint z₀ z (clamp01 θ))) i j

private lemma picardEntry_norm_le {d : ℕ} {n : Type*} [Fintype n]
    {Mℂ G : (Fin (d + 1) → ℂ) → Matrix n n ℂ} {z₀ z : Fin (d + 1) → ℂ} {r B C : ℝ}
    (hz : z ∈ ball z₀ r) (hM_bdd : ∀ w ∈ ball z₀ r, ‖Mℂ w‖ ≤ B)
    (hG_bdd : ∀ w ∈ ball z₀ r, ‖G w‖ ≤ C) (hC : 0 ≤ C)
    (hcontr : (Fintype.card n : ℝ) * B * r ≤ 1 / 2) (i j : n) (θ : ℝ) :
    ‖(z 0 - z₀ 0) * (Mℂ (radialPoint z₀ z (clamp01 θ)) *
        G (radialPoint z₀ z (clamp01 θ))) i j‖ ≤ (1 / 2 : ℝ) * C := by
  set w := radialPoint z₀ z (clamp01 θ)
  have hmem : w ∈ ball z₀ r := radialPoint_mem_ball hz (clamp01_mem θ)
  have hr0 : 0 ≤ r := (pos_of_mem_ball hz).le
  have hB0 : 0 ≤ B := (norm_nonneg (Mℂ w)).trans (hM_bdd w hmem)
  have hz0_le : ‖z 0 - z₀ 0‖ ≤ r := (norm_le_pi_norm (z - z₀) 0).trans (mem_ball_iff_norm.mp hz).le
  rw [norm_mul]
  calc
    ‖z 0 - z₀ 0‖ * ‖(Mℂ w * G w) i j‖ ≤ r * ((Fintype.card n : ℝ) * ‖Mℂ w‖ * ‖G w‖) :=
      mul_le_mul hz0_le ((Mℂ w * G w).norm_apply_le_norm.trans (norm_mul_matrix_le _ _))
        (norm_nonneg _) hr0
    _ ≤ r * ((Fintype.card n : ℝ) * B * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (hM_bdd w hmem) (Nat.cast_nonneg _))
        (hG_bdd w hmem) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB0)) hr0
    _ = ((Fintype.card n : ℝ) * B * r) * C := by ring
    _ ≤ (1 / 2 : ℝ) * C := mul_le_mul_of_nonneg_right hcontr hC

private lemma picardTerm_analyticOnNhd_and_bound {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {Mℂ : (Fin (d + 1) → ℂ) → Matrix n n ℂ} {z₀ : Fin (d + 1) → ℂ} {r B : ℝ}
    (hM_an : AnalyticOnNhd ℂ Mℂ (ball z₀ r)) (hM_bdd : ∀ z ∈ ball z₀ r, ‖Mℂ z‖ ≤ B)
    (hcontr : (Fintype.card n : ℝ) * B * r ≤ 1 / 2) (k : ℕ) :
    AnalyticOnNhd ℂ (picardTerm Mℂ z₀ k) (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r, ‖picardTerm Mℂ z₀ k z‖ ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    exact ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ by simpa [picardTerm] using norm_one_matrix_le⟩
  | succ k ih =>
    rcases ih with ⟨hk_an, hk_bdd⟩
    refine ⟨fun z hz ↦ analyticAt_matrix_iff.mpr fun i j ↦ ?_,
      fun z hz ↦ (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_⟩
    · let F : ((Fin (d + 1) → ℂ) × ℂ) → ℂ := fun q ↦
        (q.1 0 - z₀ 0) * (Mℂ (radialPoint z₀ q.1 q.2) *
          picardTerm Mℂ z₀ k (radialPoint z₀ q.1 q.2)) i j
      have hf_joint : ∀ w ∈ Complex.ofReal '' Icc (0 : ℝ) 1, AnalyticAt ℂ F (z, w) := by
        rintro _ ⟨θ, hθ, rfl⟩
        have hmem := radialPoint_mem_ball hz hθ
        have hrad := analyticAt_radialPoint z₀ (z, (θ : ℂ))
        have hlin : AnalyticAt ℂ (fun q : (Fin (d + 1) → ℂ) × ℂ ↦ q.1 0 - z₀ 0) (z, (θ : ℂ)) :=
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (d + 1))).comp
            (ContinuousLinearMap.fst ℂ (Fin (d + 1) → ℂ) ℂ)).analyticAt _).sub analyticAt_const
        have hmul := analyticAt_matrix_mul
          ((hM_an _ hmem).comp_of_eq hrad rfl) ((hk_an _ hmem).comp_of_eq hrad rfl)
        exact hlin.mul ((analyticAt_matrix_iff.mp hmul) i j)
      have hint := TauCeti.analyticAt_integral_smul (p := z)
        (isCompact_Icc.image Complex.continuous_ofReal)
        (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id)))
        (fun θ ↦ ⟨clamp01 θ, clamp01_mem θ, rfl⟩) hf_joint
        (by simp : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Icc (0 : ℝ) 1)))
      simpa [picardTerm, F, clamp01, one_smul] using hint
    · have hbd : ∀ θ ∈ Icc (0 : ℝ) 1,
          ‖(z 0 - z₀ 0) * (Mℂ (radialPoint z₀ z (clamp01 θ)) *
              picardTerm Mℂ z₀ k (radialPoint z₀ z (clamp01 θ))) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        fun θ _ ↦ by
          rw [pow_succ']
          exact picardEntry_norm_le hz hM_bdd hk_bdd (by positivity) hcontr i j θ
      exact (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hbd).trans_eq
        (by simp)

private lemma exists_local_analytic_propagator_fin {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {W : Set (Fin (d + 1) → ℝ)} (hW : IsOpen W) {M : (Fin (d + 1) → ℝ) → Matrix n n ℂ}
    (hM : AnalyticOnNhd ℝ M W) {a : Fin (d + 1) → ℝ} (ha : a ∈ W) :
    ∃ r > (0 : ℝ), ball a r ⊆ W ∧ ∃ S : (Fin (d + 1) → ℝ) → Matrix n n ℂ,
      AnalyticOnNhd ℝ S (ball a r) ∧ (∀ x ∈ ball a r, x 0 = a 0 → S x = 1) ∧
      (∀ x ∈ ball a r, IsUnit (S x)) ∧
      ∀ x ∈ ball a r, HasDerivAt (fun τ : ℝ ↦ S (Fin.cons τ (Fin.tail x))) (M x * S x) (x 0) := by
  let z₀ : Fin (d + 1) → ℂ := fun k ↦ (a k : ℂ)
  obtain ⟨R₁, hR₁, Mℂ, hMℂ_an, hMℂ_eq⟩ := exists_matrix_complexification (hM a ha)
  obtain ⟨R₂, hR₂, hW_ball⟩ := Metric.isOpen_iff.mp hW a ha
  obtain ⟨R₃, hR₃, hMℂ_near⟩ :=
    Metric.continuousAt_iff.mp (hMℂ_an z₀ (mem_ball_self hR₁)).continuousAt 1 zero_lt_one
  set B : ℝ := ‖Mℂ z₀‖ + 1; have hB_pos : 0 < B := by positivity
  set r₀ : ℝ := min (min R₁ R₂) (min R₃ (1 / (2 * ((Fintype.card n : ℝ) + 1) * B)))
  have hr₀ : 0 < r₀ := lt_min (lt_min hR₁ hR₂) (lt_min hR₃ (by positivity))
  have hr₀_R₁ : r₀ ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_R₂ : r₀ ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_R₃ : r₀ ≤ R₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hM_bdd : ∀ z ∈ ball z₀ r₀, ‖Mℂ z‖ ≤ B := fun z hz ↦ by
    have hlt : ‖Mℂ z - Mℂ z₀‖ < 1 := by
      simpa [dist_eq_norm] using hMℂ_near (ball_subset_ball hr₀_R₃ hz)
    linarith [norm_sub_norm_le (Mℂ z) (Mℂ z₀)]
  have hcontr : (Fintype.card n : ℝ) * B * r₀ ≤ 1 / 2 := by
    have hdenom : 0 < 2 * ((Fintype.card n : ℝ) + 1) * B := by positivity
    have hmul := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      r₀ ≤ 1 / (2 * ((Fintype.card n : ℝ) + 1) * B)) hdenom.le
    rw [mul_one_div_cancel hdenom.ne'] at hmul
    nlinarith [hr₀.le, hB_pos.le, (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)]
  have hM_an_r₀ : AnalyticOnNhd ℂ Mℂ (ball z₀ r₀) := hMℂ_an.mono (ball_subset_ball hr₀_R₁)
  have hterms := fun k ↦ picardTerm_analyticOnNhd_and_bound hM_an_r₀ hM_bdd hcontr k
  let Sℂ : (Fin (d + 1) → ℂ) → Matrix n n ℂ := fun z ↦ ∑' k : ℕ, picardTerm Mℂ z₀ k z
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := summable_geometric_two
  have hSℂ_cont : ContinuousOn Sℂ (ball z₀ r₀) :=
    (tendstoUniformlyOn_tsum_nat hgeom fun k z hz ↦ (hterms k).2 z hz).continuousOn
      (Eventually.of_forall fun _ ↦
        continuousOn_sum _ fun k _ ↦ (hterms k).1.continuousOn).frequently
  have hSℂ_an : AnalyticOnNhd ℂ Sℂ (ball z₀ r₀) := by
    refine hSℂ_cont.analyticOnNhd_of_differentiableAt_update isOpen_ball fun y hy i ↦ ?_
    have hupd_diff : Differentiable ℂ (fun w : ℂ ↦ Function.update y i w) :=
      differentiable_pi.mpr fun j ↦ by
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
    let U_i : Set ℂ := {w : ℂ | Function.update y i w ∈ ball z₀ r₀}
    have hU_open : IsOpen U_i := isOpen_ball.preimage hupd_diff.continuous
    exact (Complex.differentiableOn_tsum_of_summable_norm hgeom
      (fun k ↦ ((hterms k).1.differentiableOn).comp hupd_diff.differentiableOn fun _ hw ↦ hw)
      hU_open (fun k _ hw ↦ (hterms k).2 _ hw)).differentiableAt
      (hU_open.mem_nhds (by simpa [U_i] using hy))
  let embCLM : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)
  have hemb_ball : ∀ x ∈ ball a r₀, embCLM x ∈ ball z₀ r₀ := fun x hx ↦ by
    rw [mem_ball_iff_norm] at hx ⊢; refine (pi_norm_lt_iff hr₀).mpr fun k ↦ ?_
    simp only [embCLM, z₀, Pi.sub_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact (norm_le_pi_norm (x - a) k).trans_lt hx
  let S : (Fin (d + 1) → ℝ) → Matrix n n ℂ := fun x ↦ Sℂ (embCLM x)
  have hS_an : AnalyticOnNhd ℝ S (ball a r₀) := fun x hx ↦ by
    have h1 : AnalyticAt ℝ Sℂ (embCLM x) := (hSℂ_an (embCLM x) (hemb_ball x hx)).restrictScalars
    exact h1.comp (embCLM.analyticAt x)
  have hS_diag : ∀ x ∈ ball a r₀, x 0 = a 0 → S x = 1 := fun x _ hx0 ↦ by
    have hsucc : ∀ k : ℕ, picardTerm Mℂ z₀ (k + 1) (embCLM x) = 0 := fun k ↦ by
      ext i j; simp [picardTerm, embCLM, z₀, hx0]
    have hsum_x : Summable (fun k : ℕ ↦ picardTerm Mℂ z₀ k (embCLM x)) :=
      Summable.of_norm_bounded hgeom fun k ↦ by
        cases k with
        | zero => simpa [picardTerm] using norm_one_matrix_le
        | succ k => simp [hsucc k]
    change (∑' k : ℕ, picardTerm Mℂ z₀ k (embCLM x)) = 1
    rw [hsum_x.tsum_eq_zero_add]; simp only [hsucc, tsum_zero, add_zero]; rfl
  have hdet_a : (S a).det = 1 := by rw [hS_diag a (mem_ball_self hr₀) rfl, Matrix.det_one]
  obtain ⟨R₄, hR₄, hdet_near⟩ := Metric.continuousAt_iff.mp
    (analyticAt_matrix_det (hS_an a (mem_ball_self hr₀))).continuousAt (1 / 2) (by norm_num)
  set r : ℝ := min r₀ R₄; have hr : 0 < r := lt_min hr₀ hR₄; have hr_r₀ : r ≤ r₀ := min_le_left _ _
  refine ⟨r, hr, (ball_subset_ball hr_r₀).trans ((ball_subset_ball hr₀_R₂).trans hW_ball),
    S, hS_an.mono (ball_subset_ball hr_r₀),
    fun x hx hx0 ↦ hS_diag x (ball_subset_ball hr_r₀ hx) hx0, fun x hx ↦ ?_,
    fun x hx ↦ hasDerivAt_matrix_iff.mpr fun i j ↦ ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hzero
    have hd := hdet_near (ball_subset_ball (min_le_right _ _) hx)
    rw [hzero, hdet_a] at hd; norm_num at hd
  · have hx_r₀ : x ∈ ball a r₀ := ball_subset_ball hr_r₀ hx
    let line : ℝ → Fin (d + 1) → ℝ := fun τ ↦ Fin.cons τ (Fin.tail x)
    let g : ℝ → ℂ := fun u ↦ (M (line u) * S (line u)) i j
    have hline_ball : ∀ τ ∈ Ioo (a 0 - r₀) (a 0 + r₀), line τ ∈ ball a r₀ := fun τ hτ ↦ by
      rw [mem_ball_iff_norm] at hx_r₀ ⊢
      refine (pi_norm_lt_iff hr₀).mpr fun k ↦ Fin.cases ?_ (fun m ↦ ?_) k
      · simp only [line, Pi.sub_apply, Fin.cons_zero, Real.norm_eq_abs]
        exact abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      · exact (norm_le_pi_norm (x - a) m.succ).trans_lt hx_r₀
    have hx0_Ioo : x 0 ∈ Ioo (a 0 - r₀) (a 0 + r₀) := by
      have h0 : |x 0 - a 0| < r₀ := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (x - a) 0).trans_lt (mem_ball_iff_norm.mp hx_r₀)
      exact ⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩
    have hint_eq : ∀ τ ∈ Ioo (a 0 - r₀) (a 0 + r₀),
        S (Fin.cons τ (Fin.tail x)) i j = (1 : Matrix n n ℂ) i j + ∫ u in a 0..τ, g u := by
      intro τ hτ
      let z := embCLM (line τ); have hz : z ∈ ball z₀ r₀ := hemb_ball _ (hline_ball τ hτ)
      let F_k : ℕ → ℝ → ℂ := fun k θ ↦ (z 0 - z₀ 0) * (Mℂ (radialPoint z₀ z (clamp01 θ)) *
        picardTerm Mℂ z₀ k (radialPoint z₀ z (clamp01 θ))) i j
      have hF_int : ∀ k, Integrable (F_k k) (volume.restrict (Icc (0 : ℝ) 1)) := fun k ↦ by
        refine Continuous.integrableOn_Icc ?_
        have hrad_cont : Continuous (fun θ : ℝ ↦ radialPoint z₀ z (clamp01 θ)) :=
          continuous_pi_iff.mpr fun m ↦ Fin.cases (continuous_const.add
            ((Complex.continuous_ofReal.comp
              (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const))
            (fun _ ↦ continuous_const) m
        have hmem_all := fun θ : ℝ ↦ radialPoint_mem_ball hz (clamp01_mem θ)
        have hM_c := hM_an_r₀.continuousOn.comp_continuous hrad_cont hmem_all
        have hp_c := (hterms k).1.continuousOn.comp_continuous hrad_cont hmem_all
        have hsum_c : ContinuousOn (fun θ : ℝ ↦ ∑ l : n,
            Mℂ (radialPoint z₀ z (clamp01 θ)) i l *
              picardTerm Mℂ z₀ k (radialPoint z₀ z (clamp01 θ)) l j) Set.univ :=
          continuousOn_sum _ fun l _ ↦
            (((continuous_apply l).comp ((continuous_apply i).comp hM_c)).mul
              ((continuous_apply j).comp ((continuous_apply l).comp hp_c))).continuousOn
        exact continuous_const.mul (continuousOn_univ.mp hsum_c)
      have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ θ in Icc (0 : ℝ) 1, ‖F_k k θ‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Icc
          fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_) (hgeom.mul_left (1 / 2 : ℝ))
        have hbd : ∀ θ ∈ Icc (0 : ℝ) 1, ‖F_k k θ‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun θ _ ↦
          picardEntry_norm_le hz hM_bdd (hterms k).2 (by positivity) hcontr i j θ
        exact (setIntegral_mono_on (hF_int k).norm
          (integrableOn_const (hs := (measure_Icc_lt_top (μ := volume)).ne))
          measurableSet_Icc hbd).trans_eq (by simp)
      have hsum_z : Summable (fun k : ℕ ↦ picardTerm Mℂ z₀ k z) :=
        Summable.of_norm_bounded hgeom fun k ↦ (hterms k).2 z hz
      have hsum_ij : Summable (fun k : ℕ ↦ picardTerm Mℂ z₀ k z i j) :=
        Summable.of_norm_bounded hgeom fun k ↦
          (picardTerm Mℂ z₀ k z).norm_apply_le_norm.trans ((hterms k).2 z hz)
      have htsum_S : S (Fin.cons τ (Fin.tail x)) i j =
          (1 : Matrix n n ℂ) i j + ∫ θ in Icc (0 : ℝ) 1, ∑' k : ℕ, F_k k θ := by
        change matrixEntryCLM i j (∑' k : ℕ, picardTerm Mℂ z₀ k z) = _
        rw [(matrixEntryCLM i j).map_tsum hsum_z]
        change (∑' k : ℕ, picardTerm Mℂ z₀ k z i j) = _
        rw [hsum_ij.tsum_eq_zero_add]
        exact congrArg ((1 : Matrix n n ℂ) i j + ·)
          (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum)
      rw [htsum_S]; congr 1
      have hpoint : ∀ θ ∈ Icc (0 : ℝ) 1,
          (∑' k : ℕ, F_k k θ) = (τ - a 0) • g ((τ - a 0) * θ + a 0) := by
        intro θ hθ; set y := line ((τ - a 0) * θ + a 0)
        have hseg : y ∈ ball a r₀ := hline_ball _
          ⟨by nlinarith [hτ.1, hτ.2, hθ.1, hθ.2], by nlinarith [hτ.1, hτ.2, hθ.1, hθ.2]⟩
        have hrad_eq : radialPoint z₀ z (clamp01 θ) = embCLM y := by
          rw [clamp01, min_eq_right hθ.2, max_eq_right hθ.1]; ext m
          refine Fin.cases ?_ (fun _ ↦ ?_) m
          · simp [radialPoint, z, y, embCLM, line, z₀]; ring
          · simp [radialPoint, z, y, embCLM, line, Fin.tail]
        have hM_y : Mℂ (embCLM y) = M y := hMℂ_eq y (ball_subset_ball hr₀_R₁ hseg)
        have hsum_y : Summable (fun k : ℕ ↦ picardTerm Mℂ z₀ k (embCLM y)) :=
          Summable.of_norm_bounded hgeom fun k ↦ (hterms k).2 _ (hemb_ball _ hseg)
        let entryCLM : Matrix n n ℂ →L[ℝ] ℂ :=
          ∑ l : n, ((ContinuousLinearMap.mul ℝ ℂ) ((z 0 - z₀ 0) * M y i l)).comp
            (matrixEntryCLM l j)
        have hentry : ∀ X : Matrix n n ℂ, entryCLM X = (z 0 - z₀ 0) * (M y * X) i j := fun X ↦ by
          simp only [entryCLM, matrixEntryCLM, sum_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_apply', Matrix.mul_apply, Finset.mul_sum, mul_assoc]
          rfl
        have hFk : ∀ k, F_k k θ = entryCLM (picardTerm Mℂ z₀ k (embCLM y)) := fun k ↦ by
          dsimp only [F_k]; rw [hrad_eq, hM_y, hentry]
        simp_rw [hFk]; rw [← entryCLM.map_tsum hsum_y]
        change entryCLM (S y) = _; rw [hentry]
        simp [g, y, z, embCLM, line, z₀, Complex.real_smul]
      rw [setIntegral_congr_fun measurableSet_Icc hpoint,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add]
      simp [mul_zero, zero_add, mul_one, sub_add_cancel]
    have hcont_l : ContinuousOn line (Ioo (a 0 - r₀) (a 0 + r₀)) :=
      continuousOn_pi.mpr fun m ↦ Fin.cases continuousOn_id (fun _ ↦ continuousOn_const) m
    have hM_l := (hM.continuousOn.mono ((ball_subset_ball hr₀_R₂).trans hW_ball)).comp
      hcont_l hline_ball
    have hS_l := hS_an.continuousOn.comp hcont_l hline_ball
    have hcont_g : ContinuousOn g (Ioo (a 0 - r₀) (a 0 + r₀)) :=
      continuousOn_sum _ fun l _ ↦
        ((continuousOn_pi.mp (continuousOn_pi.mp hM_l i) l)).mul
          (continuousOn_pi.mp (continuousOn_pi.mp hS_l l) j)
    have huIcc : uIcc (a 0) (x 0) ⊆ Ioo (a 0 - r₀) (a 0 + r₀) :=
      (convex_Ioo _ _).ordConnected.uIcc_subset ⟨by linarith, by linarith⟩ hx0_Ioo
    have hnhds : Ioo (a 0 - r₀) (a 0 + r₀) ∈ 𝓝 (x 0) := isOpen_Ioo.mem_nhds hx0_Ioo
    have hftc := (intervalIntegral.integral_hasDerivAt_right (hcont_g.mono huIcc).intervalIntegrable
      ⟨Ioo (a 0 - r₀) (a 0 + r₀), hnhds, hcont_g.aestronglyMeasurable measurableSet_Ioo⟩
      (hcont_g.continuousAt hnhds)).const_add ((1 : Matrix n n ℂ) i j)
    have hgx : g (x 0) = (M x * S x) i j := by dsimp [g, line]; rw [Fin.cons_self_tail]
    rw [hgx] at hftc
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with τ hτ using hint_eq τ hτ

/-! ### 4. Main Theorems: Fundamental Matrix and Parametric Cauchy Problem -/

/-- Existence, uniqueness, invertibility, and joint real-analyticity of the fundamental matrix
`Φ : ℝ × P → Matrix n n ℂ` solving `∂_t Φ(t, μ) = M(t, μ) * Φ(t, μ)` with `Φ(t₀, μ) = 1` on
`I ×ˢ U`, for any finite-dimensional real parameter space `P`. -/
theorem exists_unique_parametric_fundamentalMatrix_analytic
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : Type*} [Fintype n] [DecidableEq n] {I : Set ℝ} {U : Set P}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ × P → Matrix n n ℂ} (hM : AnalyticOnNhd ℝ M (I ×ˢ U)) :
    ∃ Φ : ℝ × P → Matrix n n ℂ, AnalyticOnNhd ℝ Φ (I ×ˢ U) ∧ (∀ μ ∈ U, Φ (t₀, μ) = 1) ∧
      (∀ t ∈ I, ∀ μ ∈ U, IsUnit (Φ (t, μ))) ∧
      (∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ Φ (τ, μ)) (M (t, μ) * Φ (t, μ)) t) ∧
      ∀ Ψ : ℝ × P → Matrix n n ℂ, (∀ μ ∈ U, Ψ (t₀, μ) = 1) →
        (∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ Ψ (τ, μ)) (M (t, μ) * Ψ (t, μ)) t) →
        Set.EqOn Ψ Φ (I ×ˢ U) := by
  classical
  have hex_μ : ∀ μ : U, ∃ Φ_μ : ℝ → Matrix n n ℂ, Φ_μ t₀ = 1 ∧ (∀ t ∈ I, IsUnit (Φ_μ t)) ∧
      ∀ t ∈ I, HasDerivAt Φ_μ (M (t, μ.val) * Φ_μ t) t := fun ⟨μ, hμ⟩ ↦
    exists_global_fundamentalMatrix_fixed_param hI hI_conv ht₀
      (hM.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hμ⟩)
  choose Φ_μ hΦ0 hΦu hΦd using hex_μ
  let Φ : ℝ × P → Matrix n n ℂ := fun p ↦ if hμ : p.2 ∈ U then Φ_μ ⟨p.2, hμ⟩ p.1 else 1
  have hΦ_init : ∀ μ ∈ U, Φ (t₀, μ) = 1 := fun μ hμ ↦ by simp [Φ, hμ, hΦ0 ⟨μ, hμ⟩]
  have hΦ_unit : ∀ t ∈ I, ∀ μ ∈ U, IsUnit (Φ (t, μ)) := fun t ht μ hμ ↦ by
    simp [Φ, hμ, hΦu ⟨μ, hμ⟩ t ht]
  have hΦ_ode : ∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ Φ (τ, μ)) (M (t, μ) * Φ (t, μ)) t :=
    fun t ht μ hμ ↦ by simpa [Φ, hμ] using hΦd ⟨μ, hμ⟩ t ht
  have hΦ_uniq : ∀ Ψ : ℝ × P → Matrix n n ℂ, (∀ μ ∈ U, Ψ (t₀, μ) = 1) →
      (∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ Ψ (τ, μ)) (M (t, μ) * Ψ (t, μ)) t) →
      Set.EqOn Ψ Φ (I ×ˢ U) := fun Ψ hΨ0 hΨd ⟨t, μ⟩ ⟨ht, hμ⟩ ↦
    eqOn_of_hasDerivAt_matrix_linearODE hI_conv ht₀
      (hM.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hμ⟩)
      ((hΨ0 μ hμ).trans (hΦ_init μ hμ).symm)
      (fun τ hτ ↦ hΨd τ hτ μ hμ) (fun τ hτ ↦ hΦ_ode τ hτ μ hμ) ht
  set d := Module.finrank ℝ P
  let eP : P ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv
  let eProdLin : (ℝ × P) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun p ↦ Fin.cons p.1 (eP p.2), invFun := fun x ↦ (x 0, eP.symm (Fin.tail x))
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ by ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp
      map_smul' := fun _ _ ↦ by ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp }
  let eProd : (ℝ × P) ≃L[ℝ] (Fin (d + 1) → ℝ) := eProdLin.toContinuousLinearEquiv
  let W : Set (Fin (d + 1) → ℝ) := eProd.symm ⁻¹' (I ×ˢ U)
  have hW_open : IsOpen W := (hI.prod hU).preimage eProd.symm.continuous
  let M_fin : (Fin (d + 1) → ℝ) → Matrix n n ℂ := fun x ↦ M (eProd.symm x)
  have hM_fin : AnalyticOnNhd ℝ M_fin W := fun x hx ↦
    (hM (eProd.symm x) hx).comp (eProd.symm.analyticAt x)
  have hloc : ∀ s ∈ I, ∀ μ₁ ∈ U, ∃ δ > (0 : ℝ), ∃ V ∈ 𝓝 μ₁,
      Ioo (s - δ) (s + δ) ⊆ I ∧ V ⊆ U ∧ IsOpen V ∧ ∃ S : ℝ × P → Matrix n n ℂ,
        AnalyticOnNhd ℝ S (Ioo (s - δ) (s + δ) ×ˢ V) ∧
        (∀ t ∈ Ioo (s - δ) (s + δ), ∀ μ ∈ V, IsUnit (S (t, μ))) ∧
        ∀ t ∈ Ioo (s - δ) (s + δ), ∀ μ ∈ V, Φ (t, μ) = S (t, μ) * Φ (s, μ) := by
    intro s hs μ₁ hμ₁
    let a : Fin (d + 1) → ℝ := eProd (s, μ₁)
    have ha_mem : a ∈ W := by simp [W, a, eProd, eProdLin, hs, hμ₁]
    obtain ⟨r, hr, hball_W, S_fin, hS_fin_an, hS_fin_diag, hS_fin_unit, hS_fin_ode⟩ :=
      exists_local_analytic_propagator_fin hW_open hM_fin ha_mem
    let V : Set P := eP ⁻¹' ball (eP μ₁) r
    have hV_open : IsOpen V := isOpen_ball.preimage eP.continuous
    have hμ₁_V : μ₁ ∈ V := mem_ball_self hr
    have hprod_ball : ∀ t ∈ Ioo (s - r) (s + r), ∀ μ ∈ V, eProd (t, μ) ∈ ball a r := by
      intro t ht μ hμ; rw [mem_ball_iff_norm]
      refine (pi_norm_lt_iff hr).mpr fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k
      · rw [Pi.sub_apply, show eProd (t, μ) 0 - a 0 = t - s from rfl, Real.norm_eq_abs]
        exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [Pi.sub_apply, show eProd (t, μ) j.succ - a j.succ = eP μ j - eP μ₁ j from rfl]
        exact (norm_le_pi_norm (eP μ - eP μ₁) j).trans_lt (mem_ball_iff_norm.mp hμ)
    have hI_sub : Ioo (s - r) (s + r) ⊆ I := fun t ht ↦ by
      simpa [eProd] using (hball_W (hprod_ball t ht μ₁ hμ₁_V)).1
    have hV_sub : V ⊆ U := fun μ hμ ↦ by
      simpa [eProd] using (hball_W (hprod_ball s ⟨by linarith, by linarith⟩ μ hμ)).2
    let S : ℝ × P → Matrix n n ℂ := fun p ↦ S_fin (eProd p)
    have hS_an : AnalyticOnNhd ℝ S (Ioo (s - r) (s + r) ×ˢ V) := fun p hp ↦
      (hS_fin_an (eProd p) (hprod_ball p.1 hp.1 p.2 hp.2)).comp (eProd.analyticAt p)
    refine ⟨r, hr, V, hV_open.mem_nhds hμ₁_V, hI_sub, hV_sub, hV_open, S, hS_an,
      fun t ht μ hμ ↦ hS_fin_unit _ (hprod_ball t ht μ hμ), fun t ht μ hμ ↦ ?_⟩
    have hs_Ioo : s ∈ Ioo (s - r) (s + r) := ⟨by linarith, by linarith⟩
    have hS_mul_ode : ∀ τ ∈ Ioo (s - r) (s + r),
        HasDerivAt (fun u ↦ S (u, μ) * Φ (s, μ)) (M (τ, μ) * (S (τ, μ) * Φ (s, μ))) τ := by
      intro τ hτ
      have hd_fin : HasDerivAt (fun u ↦ S (u, μ)) (M (τ, μ) * S (τ, μ)) τ := by
        simpa [S, M_fin, eProd, eProdLin] using hS_fin_ode (eProd (τ, μ)) (hprod_ball τ hτ μ hμ)
      refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
      have hsum := hasDerivAt_finset_sum Finset.univ fun l _ ↦
        ((hasDerivAt_matrix_iff.mp hd_fin) i l).mul_const (Φ (s, μ) l j)
      exact hsum.congr_deriv (by simp [← Matrix.mul_apply, Matrix.mul_assoc])
    have hS_init : S (s, μ) * Φ (s, μ) = Φ (s, μ) := by
      rw [show S (s, μ) = 1 from hS_fin_diag (eProd (s, μ)) (hprod_ball s hs_Ioo μ hμ) rfl, one_mul]
    exact eqOn_of_hasDerivAt_matrix_linearODE (convex_Ioo _ _) hs_Ioo
      (hM.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hτ ↦ ⟨hI_sub hτ, hV_sub hμ⟩)
      hS_init.symm (fun τ hτ ↦ hΦ_ode τ (hI_sub hτ) μ (hV_sub hμ)) hS_mul_ode ht
  have hΦ_an : AnalyticOnNhd ℝ Φ (I ×ˢ U) := by
    rintro ⟨t₁, μ₁⟩ ⟨ht₁, hμ₁⟩
    let A : Set ℝ := {s ∈ I | AnalyticAt ℝ (fun μ ↦ Φ (s, μ)) μ₁}
    have ht₀_A : t₀ ∈ A := ⟨ht₀, (analyticAt_const (v := (1 : Matrix n n ℂ))).congr
      (by filter_upwards [hU.mem_nhds hμ₁] with μ hμ using (hΦ_init μ hμ).symm)⟩
    have hA_open : IsOpen A := by
      rw [isOpen_iff_forall_mem_open]; intro s ⟨hs, hs_an⟩
      obtain ⟨δ, hδ, V, hV_nhds, hI_sub, _, _, S, hS_an, _, hΦ_eq⟩ := hloc s hs μ₁ hμ₁
      refine ⟨Ioo (s - δ) (s + δ), fun t ht ↦ ⟨hI_sub ht, ?_⟩, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      have hSt : AnalyticAt ℝ (fun μ ↦ S (t, μ)) μ₁ :=
        ((hS_an (t, μ₁) ⟨ht, mem_of_mem_nhds hV_nhds⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl).congr (Eventually.of_forall fun _ ↦ rfl)
      refine (analyticAt_matrix_mul hSt hs_an).congr ?_
      filter_upwards [hV_nhds] with μ hμ using (hΦ_eq t ht μ hμ).symm
    have hAc_open : IsOpen (I \ A) := by
      rw [isOpen_iff_forall_mem_open]; intro s ⟨hs, hs_not⟩
      obtain ⟨δ, hδ, V, hV_nhds, hI_sub, _, _, S, hS_an, hS_unit, hΦ_eq⟩ := hloc s hs μ₁ hμ₁
      refine ⟨Ioo (s - δ) (s + δ), fun t ht ↦ ⟨hI_sub ht, fun ht_A ↦ hs_not ⟨hs, ?_⟩⟩,
        isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      have hμ₁_V := mem_of_mem_nhds hV_nhds
      have hSt : AnalyticAt ℝ (fun μ ↦ S (t, μ)) μ₁ :=
        ((hS_an (t, μ₁) ⟨ht, hμ₁_V⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).congr
          (Eventually.of_forall fun _ ↦ rfl)
      refine (analyticAt_matrix_mul (analyticAt_matrix_inv hSt (hS_unit t ht μ₁ hμ₁_V))
        ht_A.2).congr ?_
      filter_upwards [hV_nhds] with μ hμ
      have hdet_u := (Matrix.isUnit_iff_isUnit_det _).mp (hS_unit t ht μ hμ)
      rw [hΦ_eq t ht μ hμ, Matrix.nonsing_inv_mul_cancel_left _ _ hdet_u]
    have hI_sub_A : I ⊆ A := by
      have hcov : I ⊆ A ∪ (I \ A) := fun y hy ↦ (em (y ∈ A)).imp_right fun hn ↦ ⟨hy, hn⟩
      rcases hI_conv.isPreconnected.subset_or_subset hA_open hAc_open disjoint_sdiff_self_right hcov
        with hsub1 | hsub2
      · exact hsub1
      · exfalso; exact (hsub2 ht₀).2 ht₀_A
    obtain ⟨δ, hδ, V, hV_nhds, _, _, hV_open, S, hS_an, _, hΦ_eq⟩ := hloc t₁ ht₁ μ₁ hμ₁
    have ht₁_Ioo : t₁ ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
    have hΦs_at : AnalyticAt ℝ (fun p : ℝ × P ↦ Φ (t₁, p.2)) (t₁, μ₁) :=
      (hI_sub_A ht₁).2.comp_of_eq ((ContinuousLinearMap.snd ℝ ℝ P).analyticAt (t₁, μ₁)) rfl
    refine (analyticAt_matrix_mul (hS_an (t₁, μ₁) ⟨ht₁_Ioo, mem_of_mem_nhds hV_nhds⟩)
      hΦs_at).congr ?_
    filter_upwards [(isOpen_Ioo.prod hV_open).mem_nhds ⟨ht₁_Ioo, mem_of_mem_nhds hV_nhds⟩] with p hp
      using (hΦ_eq p.1 hp.1 p.2 hp.2).symm
  exact ⟨Φ, hΦ_an, hΦ_init, hΦ_unit, hΦ_ode, hΦ_uniq⟩

/-- Existence, uniqueness, and joint real-analyticity of the solution `v : ℝ × P → n → ℂ` to the
parametric linear Cauchy problem `∂_t v(t, μ) = M(t, μ) *ᵥ v(t, μ)`, `v(t₀, μ) = v₀(μ)` on
`I ×ˢ U`, for any finite-dimensional real parameter space `P`. -/
theorem exists_unique_parametric_linearODE_analytic
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : Type*} [Fintype n] {I : Set ℝ} {U : Set P}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ × P → Matrix n n ℂ} (hM : AnalyticOnNhd ℝ M (I ×ˢ U))
    {v₀ : P → n → ℂ} (hv₀ : AnalyticOnNhd ℝ v₀ U) :
    ∃ v : ℝ × P → n → ℂ, AnalyticOnNhd ℝ v (I ×ˢ U) ∧ (∀ μ ∈ U, v (t₀, μ) = v₀ μ) ∧
      (∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t) ∧
      ∀ w : ℝ × P → n → ℂ, (∀ μ ∈ U, w (t₀, μ) = v₀ μ) →
        (∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ w (τ, μ)) (M (t, μ) *ᵥ w (t, μ)) t) →
        Set.EqOn w v (I ×ˢ U) := by
  classical
  obtain ⟨Φ, hΦ_an, hΦ_init, -, hΦ_ode, -⟩ :=
    exists_unique_parametric_fundamentalMatrix_analytic hI hI_conv hU ht₀ hM
  let v : ℝ × P → n → ℂ := fun p ↦ Φ p *ᵥ v₀ p.2
  have hv_an : AnalyticOnNhd ℝ v (I ×ˢ U) := fun p hp ↦
    analyticAt_matrix_mulVec (hΦ_an p hp)
      ((hv₀ p.2 hp.2).comp ((ContinuousLinearMap.snd ℝ ℝ P).analyticAt p))
  have hv_init : ∀ μ ∈ U, v (t₀, μ) = v₀ μ := fun μ hμ ↦ by simp [v, hΦ_init μ hμ]
  have hv_ode : ∀ t ∈ I, ∀ μ ∈ U, HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t :=
    fun t ht μ hμ ↦ hasDerivAt_pi.mpr fun i ↦ by
      have hsum := hasDerivAt_finset_sum Finset.univ fun j _ ↦
        ((hasDerivAt_matrix_iff.mp (hΦ_ode t ht μ hμ)) i j).mul_const (v₀ μ j)
      have hval : (∑ j : n, (M (t, μ) * Φ (t, μ)) i j * v₀ μ j) = (M (t, μ) *ᵥ v (t, μ)) i := by
        change ((M (t, μ) * Φ (t, μ)) *ᵥ v₀ μ) i = (M (t, μ) *ᵥ (Φ (t, μ) *ᵥ v₀ μ)) i
        rw [Matrix.mulVec_mulVec]
      exact hsum.congr_deriv hval
  refine ⟨v, hv_an, hv_init, hv_ode, fun w hw0 hwd ⟨t, μ⟩ ⟨ht, hμ⟩ ↦ ?_⟩
  exact eqOn_of_hasDerivAt_linearODE hI_conv ht₀
    (hM.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hμ⟩)
    ((hw0 μ hμ).trans (hv_init μ hμ).symm)
    (fun τ hτ ↦ hwd τ hτ μ hμ) (fun τ hτ ↦ hv_ode τ hτ μ hμ) ht

/-! ### 5. Parameter Periodicity and Conjugate-Transpose Adjoint Evolution -/

/-- Integer-multiple parameter periodicity `v (t, μ + m • a) = v (t, μ)` for solutions of a
parametric linear ODE system with `a`-periodic generator and initial values. -/
theorem parametric_linearODE_periodic_zsmul {P : Type*} [AddCommGroup P]
    {n : Type*} [Fintype n] {I : Set ℝ} (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ × P → Matrix n n ℂ} (hM_cont : ∀ μ : P, ContinuousOn (fun τ ↦ M (τ, μ)) I)
    {v : ℝ × P → n → ℂ}
    (hv_ode : ∀ t ∈ I, ∀ μ : P, HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t)
    {a : P} (hM_per : ∀ t ∈ I, ∀ μ : P, M (t, μ + a) = M (t, μ))
    (hv₀_per : ∀ μ : P, v (t₀, μ + a) = v (t₀, μ)) :
    ∀ t ∈ I, ∀ μ : P, ∀ m : ℤ, v (t, μ + m • a) = v (t, μ) := by
  have hstep : ∀ t ∈ I, ∀ μ : P, v (t, μ + a) = v (t, μ) := fun t ht μ ↦
    eqOn_of_hasDerivAt_linearODE hI_conv ht₀ (hM_cont μ) (hv₀_per μ)
      (fun τ hτ ↦ by simpa [hM_per τ hτ μ] using hv_ode τ hτ (μ + a))
      (fun τ hτ ↦ hv_ode τ hτ μ) ht
  have hnat : ∀ (k : ℕ) (t : ℝ), t ∈ I → ∀ μ : P, v (t, μ + k • a) = v (t, μ) := fun k ↦ by
    induction k with
    | zero => intro t _ μ; simp
    | succ k ih => intro t ht μ; rw [succ_nsmul, ← add_assoc, hstep t ht (μ + k • a), ih t ht μ]
  intro t ht μ m; cases m with
  | ofNat k => simpa using hnat k t ht μ
  | negSucc k =>
    rw [← hnat (k + 1) t ht (μ + Int.negSucc k • a)]; congr 2
    rw [Int.negSucc_eq, neg_smul, ← natCast_zsmul, Nat.cast_add, Nat.cast_one]; abel

/-- Real-parameter periodicity `v (t, μ + (m : ℝ) * a) = v (t, μ)` for all `m : ℤ` when the
generator `M` and initial data at `t₀` have period `a : ℝ`. -/
theorem parametric_linearODE_periodic_int_mul {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ × ℝ → Matrix n n ℂ} (hM_cont : ∀ μ : ℝ, ContinuousOn (fun τ ↦ M (τ, μ)) I)
    {v : ℝ × ℝ → n → ℂ}
    (hv_ode : ∀ t ∈ I, ∀ μ : ℝ, HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t)
    {a : ℝ} (hM_per : ∀ t ∈ I, ∀ μ : ℝ, M (t, μ + a) = M (t, μ))
    (hv₀_per : ∀ μ : ℝ, v (t₀, μ + a) = v (t₀, μ)) :
    ∀ t ∈ I, ∀ μ : ℝ, ∀ m : ℤ, v (t, μ + (m : ℝ) * a) = v (t, μ) := fun t ht μ m ↦ by
  simpa [zsmul_eq_mul] using
    parametric_linearODE_periodic_zsmul hI_conv ht₀ hM_cont hv_ode hM_per hv₀_per t ht μ m

/-- Real-parameter periodicity `Φ (t, μ + (m : ℝ) * a) = Φ (t, μ)` for all `m : ℤ` for a
fundamental matrix `Φ` with `Φ (t₀, μ) = 1` when `M` has period `a : ℝ`. -/
theorem parametric_fundamentalMatrix_periodic_int_mul {n : Type*} [Fintype n] [DecidableEq n]
    {I : Set ℝ} (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ × ℝ → Matrix n n ℂ} (hM_cont : ∀ μ : ℝ, ContinuousOn (fun τ ↦ M (τ, μ)) I)
    {Φ : ℝ × ℝ → Matrix n n ℂ} (hΦ_init : ∀ μ : ℝ, Φ (t₀, μ) = 1)
    (hΦ_ode : ∀ t ∈ I, ∀ μ : ℝ, HasDerivAt (fun τ ↦ Φ (τ, μ)) (M (t, μ) * Φ (t, μ)) t)
    {a : ℝ} (hM_per : ∀ t ∈ I, ∀ μ : ℝ, M (t, μ + a) = M (t, μ)) :
    ∀ t ∈ I, ∀ μ : ℝ, ∀ m : ℤ, Φ (t, μ + (m : ℝ) * a) = Φ (t, μ) := by
  intro t ht μ m; ext i j
  let col : ℝ × ℝ → n → ℂ := fun p r ↦ Φ p r j
  have hcol_ode : ∀ τ ∈ I, ∀ ν : ℝ,
      HasDerivAt (fun s ↦ col (s, ν)) (M (τ, ν) *ᵥ col (τ, ν)) τ := fun τ hτ ν ↦
    hasDerivAt_pi.mpr fun r ↦ by
      simpa [col, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        (hasDerivAt_matrix_iff.mp (hΦ_ode τ hτ ν)) r j
  exact congrFun (parametric_linearODE_periodic_int_mul hI_conv ht₀ hM_cont hcol_ode hM_per
    (fun ν ↦ funext fun r ↦ by simp [col, hΦ_init]) t ht μ m) i

private def starPiCLM (n : Type*) : (n → ℂ) →L[ℝ] (n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

/-- Componentwise complex conjugation preserves real-analyticity of vector-valued functions
`v : X → n → ℂ` on any subset `S`. -/
theorem analyticOnNhd_star_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : Type*} [Fintype n] {S : Set X} {v : X → n → ℂ} (hv : AnalyticOnNhd ℝ v S) :
    AnalyticOnNhd ℝ (fun x ↦ star (v x)) S := fun x hx ↦
  ((starPiCLM n).analyticAt (v x)).comp (hv x hx)

/-- Row-vector conjugate-transpose ODE `∂_t (star v)(t, μ) = star (v (t, μ)) ᵥ* (M (t, μ))ᴴ`
associated with `∂_t v(t, μ) = M(t, μ) *ᵥ v(t, μ)`. -/
theorem hasDerivAt_star_of_parametric_linearODE {P : Type*} {n : Type*} [Fintype n]
    {M : ℝ × P → Matrix n n ℂ} {v : ℝ × P → n → ℂ} {t : ℝ} {μ : P}
    (hv : HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t) :
    HasDerivAt (fun τ ↦ star (v (τ, μ))) (star (v (t, μ)) ᵥ* (M (t, μ))ᴴ) t := by
  have hstar : ∀ w : n → ℂ, starPiCLM n w = star w := fun _ ↦ rfl
  simpa [Function.comp_def, hstar, Matrix.star_mulVec] using
    (starPiCLM n).hasFDerivAt.comp_hasDerivAt t hv

/-- Specialization of `hasDerivAt_star_of_parametric_linearODE` when `M(t, μ)` is Hermitian:
`∂_t (star v)(t, μ) = star (v (t, μ)) ᵥ* M (t, μ)`. -/
theorem hasDerivAt_star_of_isHermitian_linearODE {P : Type*} {n : Type*} [Fintype n]
    {M : ℝ × P → Matrix n n ℂ} {v : ℝ × P → n → ℂ} {t : ℝ} {μ : P}
    (hv : HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t) (hH : (M (t, μ)).IsHermitian) :
    HasDerivAt (fun τ ↦ star (v (τ, μ))) (star (v (t, μ)) ᵥ* M (t, μ)) t := by
  simpa [hH.eq] using hasDerivAt_star_of_parametric_linearODE hv

/-- Specialization of `hasDerivAt_star_of_parametric_linearODE` when `M(t, μ)` is skew-Hermitian
(`(M (t, μ))ᴴ = -M (t, μ)`): `∂_t (star v)(t, μ) = -(star (v (t, μ)) ᵥ* M (t, μ))`. -/
theorem hasDerivAt_star_of_skewHermitian_linearODE {P : Type*} {n : Type*} [Fintype n]
    {M : ℝ × P → Matrix n n ℂ} {v : ℝ × P → n → ℂ} {t : ℝ} {μ : P}
    (hv : HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t) (hS : (M (t, μ))ᴴ = -M (t, μ)) :
    HasDerivAt (fun τ ↦ star (v (τ, μ))) (-(star (v (t, μ)) ᵥ* M (t, μ))) t := by
  simpa [hS, Matrix.vecMul_neg] using hasDerivAt_star_of_parametric_linearODE hv

/-- Combined joint real-analyticity, conjugate-transpose row-vector ODE, and integer-period
invariance of `star (v (t, μ))` on `I ×ˢ Set.univ`. -/
theorem parametric_linearODE_star_periodic_int_mul {n : Type*} [Fintype n] {I : Set ℝ}
    (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {M : ℝ × ℝ → Matrix n n ℂ} (hM : AnalyticOnNhd ℝ M (I ×ˢ Set.univ))
    {v : ℝ × ℝ → n → ℂ} (hv : AnalyticOnNhd ℝ v (I ×ˢ Set.univ))
    (hv_ode : ∀ t ∈ I, ∀ μ : ℝ, HasDerivAt (fun τ ↦ v (τ, μ)) (M (t, μ) *ᵥ v (t, μ)) t)
    {a : ℝ} (hM_per : ∀ t ∈ I, ∀ μ : ℝ, M (t, μ + a) = M (t, μ))
    (hv₀_per : ∀ μ : ℝ, v (t₀, μ + a) = v (t₀, μ)) :
    AnalyticOnNhd ℝ (fun p ↦ star (v p)) (I ×ˢ Set.univ) ∧
      (∀ t ∈ I, ∀ μ : ℝ, HasDerivAt (fun τ ↦ star (v (τ, μ)))
        (star (v (t, μ)) ᵥ* (M (t, μ))ᴴ) t) ∧
      ∀ t ∈ I, ∀ μ : ℝ, ∀ m : ℤ, star (v (t, μ + (m : ℝ) * a)) = star (v (t, μ)) := by
  have hM_cont : ∀ μ : ℝ, ContinuousOn (fun τ ↦ M (τ, μ)) I := fun μ ↦
    hM.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, trivial⟩
  exact ⟨analyticOnNhd_star_comp hv,
    fun t ht μ ↦ hasDerivAt_star_of_parametric_linearODE (hv_ode t ht μ),
    fun t ht μ m ↦ congrArg star
      (parametric_linearODE_periodic_int_mul hI_conv ht₀ hM_cont hv_ode hM_per hv₀_per t ht μ m)⟩

/-! ### 6. Explicit Nonautonomous `2 × 2` Periodic Parametric Witness -/

/-- Nonautonomous `2 × 2` real-analytic generator `M(t, μ) = cos t * !![0, cos μ; -cos μ, 0]`. -/
def parametricPeriodicWitnessMatrix (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else ((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ))
    else (if j = 0 then -((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) else 0)

theorem parametricPeriodicWitnessMatrix_def (p : ℝ × ℝ) :
    parametricPeriodicWitnessMatrix p = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else ((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ))
      else (if j = 0 then -((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) else 0) := by
  unfold parametricPeriodicWitnessMatrix; rfl

/-- Closed-form jointly real-analytic solution `v(t, μ)` to
`∂_t v = parametricPeriodicWitnessMatrix (t, μ) *ᵥ v` with `v(0, μ) = ![1, 0]`. -/
def parametricPeriodicWitnessSol (p : ℝ × ℝ) : Fin 2 → ℂ := fun i ↦
  if i = 0 then (Real.cos (Real.sin p.1 * Real.cos p.2) : ℂ)
  else -((Real.sin (Real.sin p.1 * Real.cos p.2) : ℂ))

theorem parametricPeriodicWitnessSol_def (p : ℝ × ℝ) :
    parametricPeriodicWitnessSol p = fun i ↦
      if i = 0 then (Real.cos (Real.sin p.1 * Real.cos p.2) : ℂ)
      else -((Real.sin (Real.sin p.1 * Real.cos p.2) : ℂ)) := by
  unfold parametricPeriodicWitnessSol; rfl

/-- Non-vacuity witness certifying joint real-analyticity, closed-form ODE satisfaction, and
`2π`-periodicity of `parametricPeriodicWitnessMatrix` and `parametricPeriodicWitnessSol` on
`ℝ × ℝ`. -/
theorem exists_parametricPeriodicWitness :
    AnalyticOnNhd ℝ parametricPeriodicWitnessMatrix (Set.univ ×ˢ Set.univ) ∧
      AnalyticOnNhd ℝ parametricPeriodicWitnessSol (Set.univ ×ˢ Set.univ) ∧
      (∀ μ : ℝ, parametricPeriodicWitnessSol (0, μ) = ![1, 0]) ∧
      (∀ t μ : ℝ, HasDerivAt (fun τ ↦ parametricPeriodicWitnessSol (τ, μ))
        (parametricPeriodicWitnessMatrix (t, μ) *ᵥ parametricPeriodicWitnessSol (t, μ)) t) ∧
      ∀ t μ : ℝ, ∀ m : ℤ,
        parametricPeriodicWitnessSol (t, μ + (m : ℝ) * (2 * Real.pi)) =
          parametricPeriodicWitnessSol (t, μ) := by
  have hprod_cos : ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.cos q.1 * Real.cos q.2) p :=
    fun p ↦ (Real.analyticAt_cos.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p)).mul
      (Real.analyticAt_cos.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p))
  have hM_an : AnalyticOnNhd ℝ parametricPeriodicWitnessMatrix (Set.univ ×ˢ Set.univ) := by
    intro p _; rw [analyticAt_matrix_iff]; intro i j
    fin_cases i <;> fin_cases j <;> dsimp [parametricPeriodicWitnessMatrix]
    · exact analyticAt_const
    · exact (Complex.ofRealCLM.analyticAt _).comp (hprod_cos p)
    · exact ((Complex.ofRealCLM.analyticAt _).comp (hprod_cos p)).neg
    · exact analyticAt_const
  have hv_an : AnalyticOnNhd ℝ parametricPeriodicWitnessSol (Set.univ ×ˢ Set.univ) := by
    intro p _; rw [analyticAt_pi_iff]; intro i
    have hang : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.sin q.1 * Real.cos q.2) p :=
      (Real.analyticAt_sin.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p)).mul
        (Real.analyticAt_cos.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p))
    fin_cases i
    · exact (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_cos.comp hang)
    · exact ((Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_sin.comp hang)).neg
  have hv_init : ∀ μ : ℝ, parametricPeriodicWitnessSol (0, μ) = ![1, 0] := fun μ ↦ by
    ext i; fin_cases i <;> simp [parametricPeriodicWitnessSol]
  have hv_ode : ∀ t μ : ℝ, HasDerivAt (fun τ ↦ parametricPeriodicWitnessSol (τ, μ))
      (parametricPeriodicWitnessMatrix (t, μ) *ᵥ parametricPeriodicWitnessSol (t, μ)) t := by
    intro t μ; rw [hasDerivAt_pi]; intro i
    have hang : HasDerivAt (fun τ ↦ Real.sin τ * Real.cos μ) (Real.cos t * Real.cos μ) t :=
      (Real.hasDerivAt_sin t).mul_const (Real.cos μ)
    fin_cases i
    · refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hang.cos).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [parametricPeriodicWitnessSol]) |>.congr_deriv ?_
      simp [parametricPeriodicWitnessMatrix, parametricPeriodicWitnessSol, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; ring
    · refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hang.sin.neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [parametricPeriodicWitnessSol]) |>.congr_deriv ?_
      simp [parametricPeriodicWitnessMatrix, parametricPeriodicWitnessSol, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; ring
  have hM_per : ∀ t ∈ (Set.univ : Set ℝ), ∀ μ : ℝ,
      parametricPeriodicWitnessMatrix (t, μ + 2 * Real.pi) =
        parametricPeriodicWitnessMatrix (t, μ) := fun t _ μ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parametricPeriodicWitnessMatrix, Real.cos_add_two_pi]
  have hM_cont : ∀ μ : ℝ, ContinuousOn (fun τ ↦ parametricPeriodicWitnessMatrix (τ, μ)) Set.univ :=
    fun μ ↦ hM_an.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ _ ↦ ⟨trivial, trivial⟩
  exact ⟨hM_an, hv_an, hv_init, hv_ode, fun t μ m ↦
    parametric_linearODE_periodic_int_mul convex_univ (mem_univ (0 : ℝ)) hM_cont
      (fun τ _ ν ↦ hv_ode τ ν) hM_per (fun μ ↦ by simp [hv_init]) t trivial μ m⟩

end ODE
