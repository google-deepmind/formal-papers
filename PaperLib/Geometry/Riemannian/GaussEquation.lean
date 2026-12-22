module

public import PaperLib.Geometry.Riemannian.IsometricEmbeddingWitnesses
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic

import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SecondDerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Second Fundamental Form, Gauss Equation, and Maximum-Sphere Rigidity

Under standard Lean axioms, development of the second fundamental form and the Gauss equation for
`C³` isometric
immersions into finite-dimensional real inner product spaces, together with maximum-sphere
sectional curvature positivity at any global maximizer of `‖f ·‖` and its rigidity corollaries for
compact hyperbolic hypersurfaces, round spheres, and the flat `2`-torus in `ℝ³`.

## Main declarations
- `TauCeti.Manifold.secondFundamentalForm`, `TauCeti.Manifold.secondFundamentalForm_symm`,
  `TauCeti.Manifold.secondFundamentalForm_eq_sub_leviCivita`,
  `TauCeti.Manifold.inner_curvatureTensor_eq_secondFundamentalForm`.
- `TauCeti.forall_sectionalCurvature_pos_of_isMaxOn_norm_of_isIsometricImmersion_three_codim_one`,
  `TauCeti.exists_forall_sectionalCurvature_pos_of_isIsometricImmersion_three_codim_one`.
- `TauCeti.HyperbolicMetric.not_exists_isIsometricImmersion_three`,
  `TauCeti.not_exists_isIsometricImmersion_three_of_isHyperbolic_compactSpace`,
  `TauCeti.exists_one_le_norm_of_isIsometricImmersion_three_sphere`,
  `TauCeti.not_exists_isIsometricImmersion_three_flatTorusTwo_euclideanSpace_three`.

## References

* Muhittin Evren Aydin, Rafael Lopez, Gabriel-Eduard Vilcu, *Classification of separable
  hypersurfaces with constant sectional curvature*, arXiv:2309.06025 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology VectorField
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology
noncomputable section

namespace TauCeti

/-! ### 1. Second fundamental form and Gauss equation -/

section SecondFundamentalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace Manifold

/-- The second fundamental form of `f : M → F` at `x : M`: the normal component of
`D_u (df (extend v))` orthogonal to `range (df_x)`. -/
def secondFundamentalForm [IsManifold I 1 M] (f : M → F) (x : M) (u v : TangentSpace I x) : F :=
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection
    (mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u)

/-- Unfolding identity for `secondFundamentalForm`. -/
theorem secondFundamentalForm_def [IsManifold I 1 M] (f : M → F) (x : M) (u v : TangentSpace I x) :
    secondFundamentalForm I f x u v =
      (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection
        (mvfderiv I (fun y ↦ mvfderiv I f y
          ((FiberBundle.extend E v : Π y : M, TangentSpace I y) y)) x u) := by rfl

/-- The second fundamental form takes values in the normal space `(range (df_x))ᗮ`. -/
theorem secondFundamentalForm_mem_orthogonal_range [IsManifold I 1 M] (f : M → F) (x : M)
    (u v : TangentSpace I x) :
    secondFundamentalForm I f x u v ∈ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- The second fundamental form is orthogonal to every tangent image `df_x w`. -/
theorem inner_secondFundamentalForm_mvfderiv_eq_zero [IsManifold I 1 M] (f : M → F) (x : M)
    (u v w : TangentSpace I x) :
    inner ℝ (secondFundamentalForm I f x u v) (mvfderiv I f x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (secondFundamentalForm_mem_orthogonal_range I f x u v)

/-- Additivity of the second fundamental form in its first tangent-vector argument. -/
@[simp]
theorem secondFundamentalForm_add_left [IsManifold I 1 M] (f : M → F) (x : M)
    (u₁ u₂ v : TangentSpace I x) :
    secondFundamentalForm I f x (u₁ + u₂) v =
      secondFundamentalForm I f x u₁ v + secondFundamentalForm I f x u₂ v := by
  simp [secondFundamentalForm_def]
  abel

/-- Scalar homogeneity of the second fundamental form in its first tangent-vector argument. -/
@[simp]
theorem secondFundamentalForm_smul_left [IsManifold I 1 M] (f : M → F) (x : M) (a : ℝ)
    (u v : TangentSpace I x) :
    secondFundamentalForm I f x (a • u) v = a • secondFundamentalForm I f x u v := by
  simp [secondFundamentalForm_def]

/-- For a `C²` map `f : M → F`, `II_x(u, v)` is independent of the differentiable extension `V`. -/
theorem secondFundamentalForm_eq_of_section [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) {V : Π y : M, TangentSpace I y}
    (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    secondFundamentalForm I f x u (V x) =
      (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection
        (mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  let P := (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection
  have hcomm {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      P (mvfderiv I (fun y ↦ mvfderiv I f y (B y)) x (A x)) =
        P (mvfderiv I (fun y ↦ mvfderiv I f y (A y)) x (B x)) := by
    have h0 : P (mvfderiv I f x (mlieBracket I A B x)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero
        (LinearMap.mem_range_self (mvfderiv I f x).toLinearMap _)
    rw [mvfderiv_mlieBracket hf hn hA hB, map_sub] at h0
    exact sub_eq_zero.mp h0
  have h1 := hcomm (FiberBundle.mdifferentiableAt_extend I E u)
    (FiberBundle.mdifferentiableAt_extend I E (V x))
  have h2 := hcomm (FiberBundle.mdifferentiableAt_extend I E u) hV
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h1
  rw [FiberBundle.extend_apply_self] at h2
  rw [secondFundamentalForm_def]
  exact h1.trans h2.symm

/-- The second fundamental form of a `C²` map is symmetric. -/
theorem secondFundamentalForm_symm [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (u v : TangentSpace I x) :
    secondFundamentalForm I f x u v = secondFundamentalForm I f x v u := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  have h0 : (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection
      (mvfderiv I f x (mlieBracket I (FiberBundle.extend E u) (FiberBundle.extend E v) x)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_range_self (mvfderiv I f x).toLinearMap _)
  rw [mvfderiv_mlieBracket hf hn (FiberBundle.mdifferentiableAt_extend I E u)
    (FiberBundle.mdifferentiableAt_extend I E v), map_sub,
    FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h0
  exact sub_eq_zero.mp h0

/-- Additivity of the second fundamental form in its second argument for `C²` maps. -/
@[simp]
theorem secondFundamentalForm_add_right [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (u v₁ v₂ : TangentSpace I x) :
    secondFundamentalForm I f x u (v₁ + v₂) =
      secondFundamentalForm I f x u v₁ + secondFundamentalForm I f x u v₂ := by
  rw [secondFundamentalForm_symm I hf u (v₁ + v₂), secondFundamentalForm_add_left,
    secondFundamentalForm_symm I hf v₁ u, secondFundamentalForm_symm I hf v₂ u]

/-- Scalar homogeneity of the second fundamental form in its second argument for `C²` maps. -/
@[simp]
theorem secondFundamentalForm_smul_right [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (a : ℝ) (u v : TangentSpace I x) :
    secondFundamentalForm I f x u (a • v) = a • secondFundamentalForm I f x u v := by
  rw [secondFundamentalForm_symm I hf u (a • v), secondFundamentalForm_smul_left,
    secondFundamentalForm_symm I hf v u]

/-- **Gauss formula decomposition**: `II_x(u, V x) = D_u (df V) - df_x (∇_u V)`. -/
theorem secondFundamentalForm_eq_sub_leviCivita [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 2 f) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    secondFundamentalForm I f x u (V x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u -
        mvfderiv I f x (leviCivitaConnection I M V x u) := by
  have hmem : mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u -
      mvfderiv I f x (leviCivitaConnection I M V x u) ∈
        (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm, inner_sub_left]
    have hlc := (isLeviCivitaConnection_leviCivitaConnection I
      (M := M)).inner_apply_eq_inner_mvfderiv (hf.contMDiff x)
      (Filter.Eventually.of_forall fun y a b ↦ by
        rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv])
      (FiberBundle.mdifferentiableAt_extend I E u) hV w
    rw [FiberBundle.extend_apply_self] at hlc
    have hiso : inner ℝ (mvfderiv I f x (leviCivitaConnection I M V x u)) (mvfderiv I f x w) =
        inner ℝ (leviCivitaConnection I M V x u) w := by
      rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
    change inner ℝ _ (mvfderiv I f x w) - inner ℝ _ (mvfderiv I f x w) = 0
    linarith
  have hproj := Submodule.starProjection_eq_self_iff.mpr hmem
  rwa [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero (v := mvfderiv I f x _)
    (LinearMap.mem_range_self (mvfderiv I f x).toLinearMap _), sub_zero,
    ← secondFundamentalForm_eq_of_section I (hf.contMDiff x) hV u] at hproj

/-- **The Gauss equation**: for any `C³` isometric immersion `f : M → F`,
`⟪R_x(u, v) w, z⟫ = ⟪II_x(v, w), II_x(u, z)⟫ - ⟪II_x(u, w), II_x(v, z)⟫`. -/
theorem inner_curvatureTensor_eq_secondFundamentalForm [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 3 f) (x : M) (u v w z : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) z =
      inner ℝ (secondFundamentalForm I f x v w) (secondFundamentalForm I f x u z) -
        inner ℝ (secondFundamentalForm I f x u w) (secondFundamentalForm I f x v z) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let lc := leviCivitaConnection I M
  have hf2 := hf.of_le (r' := 2) (by norm_num)
  have hlc := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hg : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace I y,
      inner ℝ a b = inner ℝ (mvfderiv I f y a) (mvfderiv I f y b) :=
    Filter.Eventually.of_forall fun y a b ↦ by
      rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hWd := hW.mdifferentiable (by simp)
  have hZd := hZ.mdifferentiable (by simp)
  have hcmd_dfW : ContMDiff I 𝓘(ℝ, F) 2 (fun y ↦ mvfderiv I f y (W y)) :=
    (hf.contMDiff.contMDiff_mvfderiv_apply (m := 2) (by norm_num)).comp (hW.of_le (by simp))
  have hn2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  have hterm : ∀ {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)),
      inner ℝ (lc (fun y ↦ lc W y (B y)) x (A x)) (Z x) =
        inner ℝ (mvfderiv I (fun y ↦ mvfderiv I (fun t ↦ mvfderiv I f t (W t)) y (B y)) x (A x))
          (mvfderiv I f x (Z x)) +
        inner ℝ (secondFundamentalForm I f x (B x) (W x))
          (secondFundamentalForm I f x (A x) (Z x)) := fun {A B} hA hB ↦ by
    have hBWd := (lc.contMDiff_apply hB hW).mdifferentiable (by simp)
    have h1 := hlc.inner_apply_eq_inner_mvfderiv (hf2.contMDiff x) hg
      (hA.mdifferentiable (by simp) x) (hBWd x) (Z x)
    let N : M → F := fun y ↦ secondFundamentalForm I f y (B y) (W y)
    have hN_eq : N = fun y ↦ mvfderiv I (fun t ↦ mvfderiv I f t (W t)) y (B y) -
        mvfderiv I f y (lc W y (B y)) :=
      funext fun y ↦ secondFundamentalForm_eq_sub_leviCivita I hf2 (hWd y) (B y)
    have hmd_D := mdifferentiableAt_mvfderiv_apply (hcmd_dfW x) le_rfl
      (hB.mdifferentiable (by simp) x)
    have hmd_N : MDiffAt N x := hN_eq ▸
      hmd_D.sub (mdifferentiableAt_mvfderiv_apply (hf2.contMDiff x) le_rfl (hBWd x))
    have hprod := mvfderiv_inner_apply (𝕜 := ℝ) hmd_N
      (mdifferentiableAt_mvfderiv_apply (hf2.contMDiff x) le_rfl (hZd x)) (A x)
    rw [show (fun y ↦ inner ℝ (N y) (mvfderiv I f y (Z y))) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ inner_secondFundamentalForm_mvfderiv_eq_zero I f y (B y) (W y) (Z y),
      mvfderiv_const, zero_apply] at hprod
    have hdiff_sub : mvfderiv I (fun y ↦ mvfderiv I f y (lc W y (B y))) x (A x) =
        mvfderiv I (fun y ↦ mvfderiv I (fun t ↦ mvfderiv I f t (W t)) y (B y)) x (A x) -
          mvfderiv I N x (A x) := by
      rw [show (fun y ↦ mvfderiv I f y (lc W y (B y))) =
          (fun y ↦ mvfderiv I (fun t ↦ mvfderiv I f t (W t)) y (B y)) - N from
        funext fun y ↦ by dsimp only [Pi.sub_apply]; rw [hN_eq]; exact (sub_sub_cancel _ _).symm,
        mvfderiv_sub hmd_D hmd_N, sub_apply]
    have hN_dz : inner ℝ (N x) (mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) x (A x)) =
        inner ℝ (secondFundamentalForm I f x (B x) (W x))
          (secondFundamentalForm I f x (A x) (Z x)) := by
      rw [show mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) x (A x) =
          secondFundamentalForm I f x (A x) (Z x) + mvfderiv I f x (lc Z x (A x)) by
        rw [secondFundamentalForm_eq_sub_leviCivita I hf2 (hZd x) (A x), sub_add_cancel],
        inner_add_right, inner_secondFundamentalForm_mvfderiv_eq_zero, add_zero]
    rw [h1, hdiff_sub, inner_sub_left]
    linarith
  rw [← hXx, ← hYx, ← hWx, ← hZx, lc.curvatureTensor_apply x hX hY hW, curvatureOperator_apply,
    inner_sub_left, inner_sub_left, hterm hX hY, hterm hY hX, hlc.inner_apply_eq_inner_mvfderiv
      (hf2.contMDiff x) hg ((contMDiff_mlieBracket hX hY).mdifferentiable (by simp) x) (hWd x)
      (Z x), mvfderiv_mlieBracket (hcmd_dfW x) hn2 (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x), inner_sub_left]
  ring

end Manifold

/-! ### 2. Maximum-sphere curvature positivity and rigidity corollaries -/

open TauCeti.Manifold in
/-- **Maximum-sphere curvature positivity at any global maximizer**: if a boundaryless Hausdorff
smooth Riemannian manifold `M` of dimension `n ≥ 2` admits a `C³` isometric immersion
`f : M → F` into an `(n + 1)`-dimensional real inner product space and `p : M` globally
maximizes `‖f ·‖`, then `f p ≠ 0` and every `2`-plane at `p` has sectional curvature at least
`1 / ‖f p‖ ^ 2 > 0`. -/
theorem forall_sectionalCurvature_pos_of_isMaxOn_norm_of_isIsometricImmersion_three_codim_one
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hE2 : 2 ≤ Module.finrank ℝ E) (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 3 f)
    {p : M} (hp : IsMaxOn (fun x ↦ ‖f x‖) Set.univ p) :
    f p ≠ 0 ∧ ∀ u v : TangentSpace I p, LinearIndependent ℝ ![u, v] →
      1 / ‖f p‖ ^ 2 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p u v := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let q : F → ℝ := fun y ↦ (1 / 2 : ℝ) * inner ℝ y y
  let φ : M → ℝ := q ∘ f
  have hφ_cmd : ContMDiff I 𝓘(ℝ) 2 φ :=
    ((contDiff_const (c := (1 / 2 : ℝ)) (n := (2 : ℕ∞ω))).mul
      (contDiff_id.inner ℝ contDiff_id)).contMDiff.comp (hf.contMDiff.of_le (by norm_num))
  have hφ_mvf : ∀ x (v : TangentSpace I x), mvfderiv I φ x v = inner ℝ (f x) (mvfderiv I f x v) :=
    fun x v ↦ by
      have hq_fd : HasFDerivAt q (innerSL ℝ (f x)) (f x) := by
        have hL : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (f x, f x)).comp
            ((ContinuousLinearMap.id ℝ F).prod (.id ℝ F))) = innerSL ℝ (f x) := by
          ext w
          simp [real_inner_comm]
          ring
        simpa only [q, id_eq, hL] using
          ((hasFDerivAt_id (f x)).inner ℝ (hasFDerivAt_id (f x))).const_mul (1 / 2 : ℝ)
      rw [mvfderiv_comp_hasFDerivAt hq_fd (hf.mdifferentiableAt (by norm_num) x) v]
      rfl
  have hp_max : IsMaxOn φ Set.univ p := fun x hx ↦ by
    change φ x ≤ φ p
    have hle : ‖f x‖ ≤ ‖f p‖ := hp hx
    simp only [φ, q, Function.comp_apply, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (f x), norm_nonneg (f p)]
  have hloc : IsLocalMax φ p := hp_max.isLocalMax Filter.univ_mem
  have hfp_ne : f p ≠ 0 := fun h0 ↦ by
    have hfz : f = fun _ ↦ (0 : F) := funext fun x ↦ by
      have hx : φ x ≤ φ p := hp_max (Set.mem_univ x)
      simp only [φ, q, Function.comp_apply, h0, real_inner_self_eq_norm_sq, norm_zero] at hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
    obtain ⟨v₀, hv⟩ := exists_ne (0 : E)
    let v : TangentSpace I p := v₀
    have hv' : v ≠ 0 := hv
    have hnorm := hf.norm_mfderiv p v
    rw [hfz, mfderiv_const, zero_apply, norm_zero] at hnorm
    exact hv' (norm_eq_zero.mp hnorm.symm)
  have hR_pos : 0 < ‖f p‖ := norm_pos_iff.mpr hfp_ne
  have hp_int : I.IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  have hcrit : mvfderiv I φ p = 0 := mem_criticalPoints.1 (hloc.mem_criticalPoints hp_int)
  let K := LinearMap.range (mvfderiv I f p).toLinearMap
  have hfp_orth : f p ∈ Kᗮ := Submodule.mem_orthogonal _ _ |>.mpr fun _ ⟨v, hv⟩ ↦ by
    rw [← hv]
    change inner ℝ (mvfderiv I f p v) (f p) = 0
    rw [real_inner_comm, ← hφ_mvf p v, hcrit, zero_apply]
  let ν : F := ‖f p‖⁻¹ • f p
  have hν_mem : ν ∈ Kᗮ := Kᗮ.smul_mem _ hfp_orth
  have hν_inner : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq,
      show ‖ν‖ = 1 by simp [ν, norm_smul, inv_mul_cancel₀ hR_pos.ne'], one_pow]
  have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
    have hK_dim : Module.finrank ℝ K = Module.finrank ℝ E := LinearMap.finrank_range_of_inj
      fun a b hab ↦ by
        have hab' : mvfderiv I f p a = mvfderiv I f p b := hab
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hab'
        exact hf.mfderiv_injective p ((NormedSpace.fromTangentSpace (f p)).injective hab')
    have := Submodule.finrank_add_finrank_orthogonal K
    omega
  have horth_eq : ∀ z ∈ Kᗮ, z = inner ℝ ν z • ν := fun z hz ↦ by
    have htop : (ℝ ∙ (⟨ν, hν_mem⟩ : Kᗮ)) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (by intro h; simp [Subtype.ext_iff, ν, hR_pos.ne', hfp_ne] at h),
        hKorth_dim]
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (show (⟨z, hz⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
    have hzc : c • ν = z := congrArg Subtype.val hc
    rw [← hzc, inner_smul_right, hν_inner, mul_one]
  let h (u v : TangentSpace I p) : ℝ := -inner ℝ ν (secondFundamentalForm I f p u v)
  have hII_eq (u v : TangentSpace I p) : secondFundamentalForm I f p u v = (-h u v) • ν := by
    simpa [h] using horth_eq _ (secondFundamentalForm_mem_orthogonal_range I f p u v)
  have hf2p : ContMDiffAt I 𝓘(ℝ, F) 2 f p := (hf.contMDiff.of_le (by norm_num)) p
  have h_quad : ∀ u : TangentSpace I p, (1 / ‖f p‖) * ‖u‖ ^ 2 ≤ h u u := fun u ↦ by
    let U : Π y : M, TangentSpace I y := FiberBundle.extend E u
    have hhess := Manifold.hessian_self_nonpos_of_isLocalMax (hφ_cmd p) hp_int hloc u
    rw [Manifold.hessian_eq_criticalHessian (hφ_cmd p) hp_int hcrit,
      ← mvfderiv_mvfderiv_extend_eq_criticalHessian (hφ_cmd p) hp_int,
      show (fun y ↦ mvfderiv I φ y (U y)) = fun y ↦ inner ℝ (f y) (mvfderiv I f y (U y)) from
        funext fun y ↦ hφ_mvf y (U y),
      mvfderiv_inner_apply (hf.mdifferentiableAt (by norm_num) p) (mdifferentiableAt_mvfderiv_apply
        hf2p (by simp)
        (FiberBundle.mdifferentiableAt_extend I E u)) u] at hhess
    have hfirst : inner ℝ (mvfderiv I f p u) (mvfderiv I f p (U p)) = ‖u‖ ^ 2 := by
      have hUp : U p = u := FiberBundle.extend_apply_self E u
      rw [hUp, ← Manifold.inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv,
        real_inner_self_eq_norm_sq]
    have hsecond : inner ℝ (f p) (mvfderiv I (fun y ↦ mvfderiv I f y (U y)) p u) =
        -(‖f p‖ * h u u) := by
      have h1 : inner ℝ (f p) (mvfderiv I (fun y ↦ mvfderiv I f y (U y)) p u) =
          inner ℝ (f p) (secondFundamentalForm I f p u u) := by
        conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr hfp_orth]
        rw [Submodule.inner_starProjection_left_eq_right, secondFundamentalForm_def]
      have hfp_eq : f p = ‖f p‖ • ν := by
        dsimp [ν]
        rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      rw [h1, hII_eq u u, inner_smul_right, show inner ℝ (f p) ν = ‖f p‖ by
        conv_lhs => rw [hfp_eq]
        rw [inner_smul_left, hν_inner, conj_trivial, mul_one]]
      ring
    rw [hfirst, hsecond] at hhess
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hR_pos]
    linarith
  let C (u v : TangentSpace I p) : ℝ := h u v - (1 / ‖f p‖) * inner ℝ u v
  have hC_nonneg (w : TangentSpace I p) : 0 ≤ C w w := by
    dsimp [C]
    rw [real_inner_self_eq_norm_sq]
    linarith [h_quad w]
  have hC_cs (a b : TangentSpace I p) : C a b ^ 2 ≤ C a a * C b b := by
    have hpoly (t : ℝ) : 0 ≤ C a a + 2 * t * C a b + t ^ 2 * C b b := by
      have h0 := hC_nonneg (a + t • b)
      have hexp : C (a + t • b) (a + t • b) = C a a + 2 * t * C a b + t ^ 2 * C b b := by
        dsimp [C, h]
        simp only [secondFundamentalForm_add_left, secondFundamentalForm_smul_left,
          secondFundamentalForm_add_right I hf2p, secondFundamentalForm_smul_right I hf2p,
          inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, conj_trivial]
        rw [secondFundamentalForm_symm I hf2p b a, real_inner_comm b a]
        ring
      linarith
    by_cases hbb : C b b = 0
    · have hab0 : C a b = 0 := by
        by_contra hne
        have h2 : 2 * C a b ≠ 0 := mul_ne_zero two_ne_zero hne
        have hlin := hpoly (-(C a a + 1) / (2 * C a b))
        rw [hbb] at hlin
        have : C a a + 2 * (-(C a a + 1) / (2 * C a b)) * C a b = -1 := by field_simp [h2]; ring
        linarith
      rw [hab0, hbb]
      norm_num
    · have hbb_pos : 0 < C b b := lt_of_le_of_ne (hC_nonneg b) (Ne.symm hbb)
      have hmul := mul_nonneg hbb_pos.le (hpoly (-(C a b) / C b b))
      have : C b b * (C a a + 2 * (-(C a b) / C b b) * C a b +
          (-(C a b) / C b b) ^ 2 * C b b) = C a a * C b b - C a b ^ 2 := by
        field_simp [hbb_pos.ne']
        ring
      linarith
  refine ⟨hfp_ne, fun u v huv ↦ ?_⟩
  have hu_ne : u ≠ 0 := by simpa using huv.ne_zero (0 : Fin 2)
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  let t : ℝ := -inner ℝ u v / ‖u‖ ^ 2
  let v' : TangentSpace I p := v + t • u
  have huv'_orth : inner ℝ u v' = 0 := by
    dsimp [v', t]
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hu_sq_pos.ne']
    ring
  have hv'_ne : v' ≠ 0 := fun h0 ↦ (LinearIndependent.pair_iff' hu_ne).mp huv (-t)
    (by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left h0).symm)
  have hv'_sq_pos : 0 < ‖v'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv'_ne)
  let lc := leviCivitaConnection I M
  rw [← lc.sectionalCurvature_add_smul_right (isMetricCompatible_leviCivitaConnection I) p u v t]
  change 1 / ‖f p‖ ^ 2 ≤ lc.sectionalCurvature (isMetricCompatible_leviCivitaConnection I) p u v'
  rw [sectionalCurvature_apply, Matrix.real_det_gram_fin_two, huv'_orth, zero_pow two_ne_zero,
    sub_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    inner_curvatureTensor_eq_secondFundamentalForm I hf p u v' v' u, hII_eq v' v', hII_eq u u,
    hII_eq u v', hII_eq v' u]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, hν_inner, mul_one]
  rw [show h v' u = h u v' by simp only [h, secondFundamentalForm_symm I hf2p v' u],
    show h u v' = C u v' by dsimp [C]; rw [huv'_orth, mul_zero, sub_zero],
    show h u u = C u u + (1 / ‖f p‖) * ‖u‖ ^ 2 by dsimp [C]; rw [real_inner_self_eq_norm_sq]; ring,
    show h v' v' = C v' v' + (1 / ‖f p‖) * ‖v'‖ ^ 2 by
      dsimp [C]; rw [real_inner_self_eq_norm_sq]; ring,
    le_div_iff₀ (mul_pos hu_sq_pos hv'_sq_pos),
    show -(C u u + 1 / ‖f p‖ * ‖u‖ ^ 2) * -(C v' v' + 1 / ‖f p‖ * ‖v'‖ ^ 2) - -C u v' * -C u v' =
      (C u u * C v' v' - C u v' ^ 2) + (1 / ‖f p‖) * (C u u * ‖v'‖ ^ 2 + C v' v' * ‖u‖ ^ 2) +
        (1 / ‖f p‖ ^ 2) * (‖u‖ ^ 2 * ‖v'‖ ^ 2) by ring]
  have hcs := hC_cs u v'
  have hcu := hC_nonneg u
  have hcv := hC_nonneg v'
  have hinv_pos : 0 ≤ 1 / ‖f p‖ := by positivity
  nlinarith [mul_nonneg hinv_pos (mul_nonneg hcu hv'_sq_pos.le),
    mul_nonneg hinv_pos (mul_nonneg hcv hu_sq_pos.le)]

/-- **Compact maximum-sphere positivity theorem**: if a nonempty compact Hausdorff boundaryless
smooth Riemannian manifold `M` of dimension `n ≥ 2` admits a `C³` isometric immersion into `F` of
dimension `n + 1`, then there exists a global maximizer `p` of `‖f ·‖` such that `f p ≠ 0` and
every `2`-plane at `p` has sectional curvature at least `1 / ‖f p‖ ^ 2 > 0`. -/
theorem exists_forall_sectionalCurvature_pos_of_isIsometricImmersion_three_codim_one
    [FiniteDimensional ℝ E] [I.Boundaryless] [Nonempty M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hE2 : 2 ≤ Module.finrank ℝ E) (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 3 f) :
    ∃ p : M, IsMaxOn (fun x ↦ ‖f x‖) Set.univ p ∧ f p ≠ 0 ∧
      ∀ u v : TangentSpace I p, LinearIndependent ℝ ![u, v] →
        1 / ‖f p‖ ^ 2 ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v := by
  obtain ⟨p, -, hp⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.contMDiff.continuous.norm.continuousOn
  exact ⟨p, hp,
    forall_sectionalCurvature_pos_of_isMaxOn_norm_of_isIsometricImmersion_three_codim_one
      I hE2 hcodim hf hp⟩

/-- **standard Lean axioms Corollary B (No `C³` compact hyperbolic hypersurface)**: a compact
connected
boundaryless smooth manifold of dimension `n ≥ 2` with a hyperbolic metric admits no `C³`
isometric immersion into a real inner product space of dimension `n + 1`. -/
theorem HyperbolicMetric.not_exists_isIsometricImmersion_three
    [FiniteDimensional ℝ E] [I.Boundaryless] [Nonempty M] [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [IsManifold I ∞ M] (hE2 : 2 ≤ Module.finrank ℝ E)
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    (g : HyperbolicMetric (I := I) (M := M)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    ¬∃ f : M → F, IsIsometricImmersion I 𝓘(ℝ, F) 3 f := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  rintro ⟨f, hf⟩
  obtain ⟨p, -, hfp, hK⟩ :=
    exists_forall_sectionalCurvature_pos_of_isIsometricImmersion_three_codim_one I hE2 hcodim hf
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨(e₀ : TangentSpace I p), he₀⟩ := exists_ne (0 : E)
  obtain ⟨(e₁ : TangentSpace I p), hli⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (by omega : 1 < Module.finrank ℝ E) he₀
  have hpos : 0 < 1 / ‖f p‖ ^ 2 := by positivity
  have hle := hK e₀ e₁ hli
  rw [(g.hasConstantSectionalCurvature.hasSectionalCurvatureAt p).sectionalCurvature_eq e₀ e₁ hli]
    at hle
  linarith

/-- Every compact connected boundaryless smooth hyperbolic manifold of dimension `n ≥ 2` admits a
hyperbolic metric with no `C³` isometric immersion into any `(n + 1)`-dimensional real inner
product space. -/
theorem not_exists_isIsometricImmersion_three_of_isHyperbolic_compactSpace
    [FiniteDimensional ℝ E] [I.Boundaryless] [Nonempty M] [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [IsManifold I ∞ M] (hE2 : 2 ≤ Module.finrank ℝ E)
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    (hHyp : IsHyperbolic (I := I) (M := M)) :
    ∃ g : HyperbolicMetric (I := I) (M := M),
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
      ¬∃ f : M → F, IsIsometricImmersion I 𝓘(ℝ, F) 3 f := by
  rw [isHyperbolic_iff] at hHyp
  rcases hHyp with ⟨g⟩
  exact ⟨g, g.not_exists_isIsometricImmersion_three I hE2 hcodim⟩

/-- **standard Lean axioms Corollary C (No `C³` shrinking of the round sphere in codimension
`1`)**:
for `n ≥ 2`, every `C³` isometric immersion `f : Sⁿ → F` into an `(n + 1)`-dimensional inner
product space reaches norm at least `1` at some point. -/
theorem exists_one_le_norm_of_isIsometricImmersion_three_sphere {n : ℕ} (hn : 2 ≤ n)
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [Fact (Module.finrank ℝ E' = n + 1)] (hcodim : Module.finrank ℝ F = n + 1)
    {f : Metric.sphere (0 : E') 1 → F} (hf : IsIsometricImmersion (𝓡 n) 𝓘(ℝ, F) 3 f) :
    ∃ p : Metric.sphere (0 : E') 1, 1 ≤ ‖f p‖ := by
  have hE' : 0 < Module.finrank ℝ E' := by
    have : Module.finrank ℝ E' = n + 1 := Fact.out
    omega
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos hE'
  have : Nontrivial E' := Module.nontrivial_of_finrank_pos hE'
  have : Nonempty (Metric.sphere (0 : E') 1) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E')
    exact ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩⟩
  have hE2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact hn
  obtain ⟨p, -, hfp, hK⟩ :=
    exists_forall_sectionalCurvature_pos_of_isIsometricImmersion_three_codim_one
      (𝓡 n) hE2 (by rw [finrank_euclideanSpace_fin]; exact hcodim) hf
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos
      (by omega : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  obtain ⟨(e₀ : TangentSpace (𝓡 n) p), he₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨(e₁ : TangentSpace (𝓡 n) p), hli⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank
      (by omega : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) he₀
  have hle := hK e₀ e₁ hli
  rw [((hasConstantSectionalCurvature_sphere (E := E') (n := n)).hasSectionalCurvatureAt
    p).sectionalCurvature_eq e₀ e₁ hli, one_div,
    inv_le_one₀ (sq_pos_of_pos (norm_pos_iff.mpr hfp))] at hle
  exact ⟨p, by nlinarith [norm_nonneg (f p)]⟩

end SecondFundamentalForm

section FlatTorusRigidity

attribute [local instance] TauCeti.roundMetricCircle finrank_real_complex_fact'
  circleChartedSpaceAux instIsContMDiffRiemannianBundleCircleIso

/-- **standard Lean axioms Corollary A (No `C³` flat torus in `ℝ³`)**: the flat `2`-torus `S¹ ×
S¹` with its
product round metric admits no `C³` isometric immersion into `ℝ³`. -/
theorem not_exists_isIsometricImmersion_three_flatTorusTwo_euclideanSpace_three :
    ¬∃ f : Circle × Circle → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion ((𝓡 1).prod (𝓡 1)) (𝓡 3) 3 f := by
  rintro ⟨f, hf⟩
  have hE2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  obtain ⟨p, -, hfp, hK⟩ :=
    exists_forall_sectionalCurvature_pos_of_isIsometricImmersion_three_codim_one
      ((𝓡 1).prod (𝓡 1)) hE2
      (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]) hf
  have : Nontrivial (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (by omega :
      0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
  obtain ⟨(e₀ : TangentSpace ((𝓡 1).prod (𝓡 1)) p), he₀⟩ :=
    exists_ne (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  obtain ⟨(e₁ : TangentSpace ((𝓡 1).prod (𝓡 1)) p), hli⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank (by omega :
      1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) he₀
  have hpos : 0 < 1 / ‖f p‖ ^ 2 := by positivity
  have hle := hK e₀ e₁ hli
  rw [sectionalCurvature_apply, curvatureTensor_flatTorusTwo_eq_zero p e₀ e₁ e₁, inner_zero_left,
    zero_div] at hle
  linarith

end FlatTorusRigidity

end TauCeti

end
