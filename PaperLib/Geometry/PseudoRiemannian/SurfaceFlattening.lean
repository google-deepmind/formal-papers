module

public import PaperLib.Geometry.PseudoRiemannian.FlatCoordinates
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Two-Dimensional Ricci-Flatness and Smooth One-Parameter Surface Flattening

This module proves under standard Lean axioms that two-dimensional Ricci-flat pseudo-Riemannian
metrics are flat and constructs jointly smooth flat coordinates (with jointly smooth inverses)
for smooth one-parameter families of flat or Ricci-flat positive-definite two-dimensional metrics:

1. **Two-dimensional Ricci-flatness implies flatness**: any quadrilinear curvature-type form on a
   2D real vector space with vanishing nondegenerate weighted Ricci contraction vanishes
   identically; consequently, any 2D Ricci-flat smooth pseudo-Riemannian manifold (or `C²`
   coordinate metric) has vanishing Riemann curvature.
2. **Smooth 2×2 Cholesky factorization**: explicit upper-triangular Cholesky factor
   `cholesky2D A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` of a symmetric positive-definite bilinear form
   `A`, depending `C^∞`-smoothly on `A`.
3. **Jointly smooth 1-parameter 2D flat coordinates**: parameterized Frobenius integration of the
   parallel frame system initialized by `cholesky2D (h (u, x₀))` together with the inverse
   function theorem on `(u, x) ↦ (u, x̄_u(x))` yields jointly smooth flat coordinates and inverses.
4. **Exponential 1-parameter 2D metric witness**: explicit instantiation on the non-constant
   family `h(u, x) = exp(2 u) dx₀² + dx₁²`.

## Main declarations

- `PseudoRiemannian.curvature_eq_zero_of_ricci_eq_zero_dim_two`,
  `PseudoRiemannian.coordCurvature_last_pair_antisymm`,
  `PseudoRiemannian.coordRicci_eq_sum_pseudoOrthonormal`,
  `PseudoRiemannian.coordCurvature_eq_zero_of_coordRicci_eq_zero`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric`
  `.curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_finrank_eq_two`
- `PseudoRiemannian.cholesky2D`, `PseudoRiemannian.cholesky2D_def`,
  `PseudoRiemannian.cholesky2D_apply_zero`, `PseudoRiemannian.cholesky2D_apply_one`,
  `PseudoRiemannian.cholesky2D_pos`, `PseudoRiemannian.cholesky2D_isInvertible`,
  `PseudoRiemannian.cholesky2D_metric_eq`, `PseudoRiemannian.contDiffAt_cholesky2D`
- `PseudoRiemannian.exists_smooth_2d_flatCoords_of_coordCurvature_eq_zero`,
  `PseudoRiemannian.exists_smooth_2d_flatCoords_of_coordRicci_eq_zero`
- `PseudoRiemannian.expMetric2D`, `PseudoRiemannian.expMetric2D_smooth_flatCoords_witness`

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set Topology
open CovariantDerivative (ContMDiffCovariantDerivative)
open scoped ContDiff Manifold

/-! ### 1. Two-Dimensional Ricci-Flatness Implies Flatness -/

namespace PseudoRiemannian

section DimTwoFlat

/-- **Algebraic 2D Ricci-flatness implies flatness.** Any quadrilinear form `T` on a 2-dimensional
real vector space antisymmetric in its first two and last two arguments with vanishing weighted
trace `∑ i, ε i * T (b i) y z (b i) = 0` (`ε i ≠ 0`) vanishes identically. -/
theorem curvature_eq_zero_of_ricci_eq_zero_dim_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h12 : ∀ u v w z, T u v w z = -T v u w z) (h34 : ∀ u v w z, T u v w z = -T u v z w)
    (ε : Fin 2 → ℝ) (hε : ∀ i, ε i ≠ 0)
    (hric : ∀ y z, ∑ i : Fin 2, ε i * T (b i) y z (b i) = 0) : T = 0 := by
  have hself12 (u w z : V) : T u u w z = 0 := by linarith [h12 u u w z]
  have hself34 (u v w : V) : T u v w w = 0 := by linarith [h34 u v w w]
  have h1001 : T (b 1) (b 0) (b 0) (b 1) = 0 := by
    have h := hric (b 0) (b 0)
    rw [Fin.sum_univ_two, hself12 (b 0) (b 0) (b 0), mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (hε 1)
  have h0101 : T (b 0) (b 1) (b 0) (b 1) = 0 := by rw [h12, h1001, neg_zero]
  have h0110 : T (b 0) (b 1) (b 1) (b 0) = 0 := by rw [h34, h0101, neg_zero]
  have h1010 : T (b 1) (b 0) (b 1) (b 0) = 0 := by rw [h34, h1001, neg_zero]
  refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
  simp only [LinearMap.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [hself12, hself34, h0101, h0110, h1001, h1010]

section CoordDimTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Last-pair antisymmetry of `coordCurvature G z` lowered by `G z`. -/
theorem coordCurvature_last_pair_antisymm {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hG : ContDiffAt ℝ 2 G z) (hsymm : ∀ᶠ y in 𝓝 z, (G y).toBilinForm.IsSymm)
    (hnd : (G z).toBilinForm.Nondegenerate) (a c w d : E) :
    G z (coordCurvature G z a c w) d = -G z w (coordCurvature G z a c d) := by
  let Γ := TauCeti.Manifold.christoffelSecondKind G
  have hG_diff_nhds : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hnd_nhds : ∀ᶠ y in 𝓝 z, (G y).toBilinForm.Nondegenerate :=
    hG.continuousAt.eventually_toBilinForm_nondegenerate hnd
  have hΓ_diff : DifferentiableAt ℝ Γ z :=
    (TauCeti.Manifold.contDiffAt_christoffelSecondKind hG (n := 1) (by norm_num)
      hnd).differentiableAt one_ne_zero
  have hG_diff : DifferentiableAt ℝ G z := hG.differentiableAt (by simp)
  have hLHS_diff : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hSchwarz : fderiv ℝ (fderiv ℝ G) z a c w d = fderiv ℝ (fderiv ℝ G) z c a w d := by
    have hsym2 := ((hG.clm_apply (contDiffAt_const (c := w))).clm_apply
      (contDiffAt_const (c := d))).isSymmSndFDerivAt (by norm_num)
    rw [← TauCeti.fderiv_fderiv_clm_apply_const_apply₂ hG_diff_nhds hLHS_diff w d a c,
      ← TauCeti.fderiv_fderiv_clm_apply_const_apply₂ hG_diff_nhds hLHS_diff w d c a]
    exact hsym2.eq a c
  have h_eq (x₁ x₂ : E) :
      fderiv ℝ (fderiv ℝ G) z x₁ x₂ w d =
        G z (Γ z x₁ (Γ z x₂ w)) d + G z (Γ z x₂ w) (Γ z x₁ d) + G z (fderiv ℝ Γ z x₁ x₂ w) d +
          (G z (Γ z x₁ w) (Γ z x₂ d) + G z w (Γ z x₁ (Γ z x₂ d)) +
            G z w (fderiv ℝ Γ z x₁ x₂ d)) := by
    have hev : (fun y ↦ fderiv ℝ G y x₂ w d) =ᶠ[𝓝 z]
        fun y ↦ G y (Γ y x₂ w) d + G y w (Γ y x₂ d) := by
      filter_upwards [hG_diff_nhds, hsymm.eventually_nhds, hnd_nhds] with y _ hy_symm hy_nd
      exact TauCeti.Manifold.fderiv_apply_eq_christoffelSecondKind_add hy_symm hy_nd x₂ w d
    have hLHS_eq :
        fderiv ℝ (fun y ↦ fderiv ℝ G y x₂ w d) z x₁ = fderiv ℝ (fderiv ℝ G) z x₁ x₂ w d := by
      let φ : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ d).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) x₂))
      exact congrArg (fun T : E →L[ℝ] ℝ ↦ T x₁)
        (φ.hasFDerivAt.comp z hLHS_diff.hasFDerivAt).fderiv
    have hΓw : DifferentiableAt ℝ (fun y ↦ Γ y x₂ w) z :=
      (hΓ_diff.clm_apply (differentiableAt_const x₂)).clm_apply (differentiableAt_const w)
    have hΓd : DifferentiableAt ℝ (fun y ↦ Γ y x₂ d) z :=
      (hΓ_diff.clm_apply (differentiableAt_const x₂)).clm_apply (differentiableAt_const d)
    have hadd_fd :
        fderiv ℝ (fun y ↦ G y (Γ y x₂ w) d + G y w (Γ y x₂ d)) z =
          fderiv ℝ (fun y ↦ G y (Γ y x₂ w) d) z + fderiv ℝ (fun y ↦ G y w (Γ y x₂ d)) z :=
      (((hG_diff.clm_apply hΓw).clm_apply (differentiableAt_const d)).hasFDerivAt.add
        ((hG_diff.clm_apply (differentiableAt_const w)).clm_apply hΓd).hasFDerivAt).fderiv
    have hfd := congrArg (fun T : E →L[ℝ] ℝ ↦ T x₁) hev.fderiv_eq
    rw [hLHS_eq, hadd_fd, add_apply,
      TauCeti.fderiv_bilin_apply hG_diff hΓw (differentiableAt_const d) x₁,
      TauCeti.fderiv_bilin_apply hG_diff (differentiableAt_const w) hΓd x₁,
      TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const x₂)) w x₁,
      TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const x₂)) d x₁,
      TauCeti.fderiv_clm_apply_const_apply hΓ_diff x₂ x₁,
      TauCeti.Manifold.fderiv_apply_eq_christoffelSecondKind_add hsymm hnd x₁ (Γ z x₂ w) d,
      TauCeti.Manifold.fderiv_apply_eq_christoffelSecondKind_add hsymm hnd x₁ w (Γ z x₂ d)] at hfd
    simpa only [fderiv_const_apply, map_zero, zero_apply, add_zero] using hfd
  have hsymm_G (u v : E) : G z u v = G z v u := hsymm.self_of_nhds.eq u v
  have hΓ_comm_nhds : ∀ᶠ y in 𝓝 z, ∀ u v : E, Γ y u v = Γ y v u :=
    hsymm.eventually_nhds.mono fun _ hy u v ↦ TauCeti.Manifold.christoffelSecondKind_comm hy u v
  have hΓ_comm_z (u v : E) : Γ z u v = Γ z v u := hΓ_comm_nhds.self_of_nhds u v
  have hdΓ_comm (u v₁ v₂ : E) : fderiv ℝ Γ z u v₁ v₂ = fderiv ℝ Γ z u v₂ v₁ :=
    TauCeti.fderiv_apply_apply_comm (hΓ_comm_nhds.mono fun _ hy ↦ hy v₁ v₂) u
  have hdiff := congrArg₂ (· - ·) (h_eq a c) (h_eq c a)
  rw [hSchwarz, sub_self] at hdiff
  have hcurv_fn (u : E) :
      coordCurvature G z a c u =
        fderiv ℝ Γ z a c u - fderiv ℝ Γ z c a u + Γ z a (Γ z c u) - Γ z c (Γ z a u) := by
    rw [coordCurvature_def, hdΓ_comm a c u, hdΓ_comm c a u, hΓ_comm_z a (Γ z c u),
      hΓ_comm_z c (Γ z a u), hΓ_comm_z c u, hΓ_comm_z a u]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [hcurv_fn w, hcurv_fn d]
  simp only [map_sub, map_add, sub_apply, add_apply]
  linarith [hdiff, hsymm_G (Γ z c w) (Γ z a d), hsymm_G (Γ z a w) (Γ z c d)]

/-- Pseudo-orthonormal basis formula for `coordRicci G z u v`. -/
theorem coordRicci_eq_sum_pseudoOrthonormal {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hnd : (G z).toBilinForm.Nondegenerate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, G z (b i) (b j) = if i = j then ε i else 0) (u v : E) :
    coordRicci G z u v = ∑ i, ε i * G z (coordCurvature G z (b i) u v) (b i) := by
  rw [coordRicci_def, ← (G z).toBilinForm.metricTrace_compLeft hnd (coordCurvatureEndo G z u v),
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ hnd _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  simp only [LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toBilinForm_apply,
    coordCurvatureEndo_apply]

/-- **2D coordinate Ricci-flatness implies coordinate flatness.** -/
theorem coordCurvature_eq_zero_of_coordRicci_eq_zero (hdim : Module.finrank ℝ E = 2)
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hG : ContDiffAt ℝ 2 G z) (hsymm : ∀ᶠ y in 𝓝 z, (G y).toBilinForm.IsSymm)
    (hnd : (G z).toBilinForm.Nondegenerate) (hric : coordRicci G z = 0) :
    coordCurvature G z = 0 := by
  obtain ⟨b_dim, hb_dim⟩ := exists_pseudoOrthonormalBasis (G z).toBilinForm hsymm.self_of_nhds hnd
  let b : Module.Basis (Fin 2) ℝ E := b_dim.reindex (finCongr hdim)
  let ε : Fin 2 → ℝ := fun i ↦
    orderedSignatureSigns (sigNeg (G z).toBilinForm.toQuadraticMap)
      (Module.finrank ℝ E) ((finCongr hdim).symm i)
  have hb : ∀ i j : Fin 2, G z (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    simpa only [b, Module.Basis.reindex_apply, Equiv.apply_eq_iff_eq, ε,
      ContinuousLinearMap.toBilinForm_apply] using
      hb_dim ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  let T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun a c ↦ LinearMap.mk₂ ℝ (fun w d ↦ G z (coordCurvature G z a c w) d)
        (fun w₁ w₂ d ↦ by rw [coordCurvature_add_right, map_add, add_apply])
        (fun r w d ↦ by rw [coordCurvature_smul_right, map_smul, smul_apply])
        (fun w d₁ d₂ ↦ map_add (G z (coordCurvature G z a c w)) d₁ d₂)
        (fun r w d ↦ map_smul (G z (coordCurvature G z a c w)) r d))
      (fun a₁ a₂ c ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.add_apply, coordCurvature_add_left,
          map_add, add_apply])
      (fun r a c ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, coordCurvature_smul_left,
          map_smul, smul_apply])
      (fun a c₁ c₂ ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.add_apply, coordCurvature_add_mid,
          map_add, add_apply])
      (fun r a c ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, coordCurvature_smul_mid,
          map_smul, smul_apply])
  have h12 : ∀ a c w d, T a c w d = -T c a w d := fun a c w d ↦ by
    change G z (coordCurvature G z a c w) d = -G z (coordCurvature G z c a w) d
    rw [coordCurvature_antisymm, map_neg, neg_apply]
  have h34 : ∀ a c w d, T a c w d = -T a c d w := fun a c w d ↦ by
    change G z (coordCurvature G z a c w) d = -G z (coordCurvature G z a c d) w
    have hsymm_G : G z w (coordCurvature G z a c d) = G z (coordCurvature G z a c d) w :=
      hsymm.self_of_nhds.eq w (coordCurvature G z a c d)
    rw [coordCurvature_last_pair_antisymm hG hsymm hnd a c w d, hsymm_G]
  have hricT : ∀ y w, ∑ i : Fin 2, ε i * T (b i) y w (b i) = 0 := fun y w ↦ by
    change ∑ i : Fin 2, ε i * G z (coordCurvature G z (b i) y w) (b i) = 0
    rw [← coordRicci_eq_sum_pseudoOrthonormal hnd b ε (fun _ ↦ orderedSignatureSigns_sq _ _ _)
      hb y w, hric]; rfl
  have hT0 := curvature_eq_zero_of_ricci_eq_zero_dim_two b T h12 h34 ε
    (fun _ ↦ orderedSignatureSigns_ne_zero _ _ _) hricT
  ext a c w
  refine hnd.1 _ fun d ↦ ?_
  change T a c w d = 0; rw [hT0]; rfl

end CoordDimTwo

end DimTwoFlat

end PseudoRiemannian

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **2D Ricci-flat pseudo-Riemannian manifolds are flat.** -/
theorem curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_finrank_eq_two
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (hdim : Module.finrank ℝ E = 2)
    {x : M} (hric : cov.ricciTensor x = 0) : cov.curvatureTensor x = 0 := by
  obtain ⟨e, he⟩ := g.exists_pseudoOrthonormalEquiv hdim x
  let b : Module.Basis (Fin 2) ℝ (TangentSpace I x) := (Pi.basisFun ℝ (Fin 2)).map e.toLinearEquiv
  let ε : Fin 2 → ℝ := fun i ↦ PseudoRiemannian.orderedSignatureSigns (g.signature x).2 2 i
  have hb : ∀ i j : Fin 2, g x (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    simp only [b, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      Pi.basisFun_apply, he]
    classical
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply, ε]
    · intro k _ hki; simp [Pi.single_apply, hki]
    · simp
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a c ↦ (g x).toBilinForm.compLeft (cov.curvatureTensor x a c))
      (fun a₁ a₂ c ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by simp [map_add])
      (fun r a c ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by simp)
      (fun a c₁ c₂ ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by simp [map_add])
      (fun r a c ↦ LinearMap.ext fun w ↦ LinearMap.ext fun d ↦ by simp)
  have h12 : ∀ a c w d, T a c w d = -T c a w d := fun a c w d ↦ by
    change g x (cov.curvatureTensor x a c w) d = -g x (cov.curvatureTensor x c a w) d
    rw [cov.curvatureTensor_antisymm x a c, LinearMap.neg_apply, map_neg, neg_apply]
  have h34 : ∀ a c w d, T a c w d = -T a c d w := fun a c w d ↦ by
    change g x (cov.curvatureTensor x a c w) d = -g x (cov.curvatureTensor x a c d) w
    rw [hcov.apply_curvatureTensor_eq_neg x a c w d, g.apply_comm x]
  have hricT : ∀ y w, ∑ i : Fin 2, ε i * T (b i) y w (b i) = 0 := fun y w ↦ by
    change ∑ i : Fin 2, ε i * g x (cov.curvatureTensor x (b i) y w) (b i) = 0
    rw [← g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε
      (fun _ ↦ PseudoRiemannian.orderedSignatureSigns_sq _ _ _) hb y w, hric]; rfl
  have hT0 := PseudoRiemannian.curvature_eq_zero_of_ricci_eq_zero_dim_two b T h12 h34 ε
    (fun _ ↦ PseudoRiemannian.orderedSignatureSigns_ne_zero _ _ _) hricT
  ext a c w
  refine (g.nondegenerate x).1 _ fun d ↦ ?_
  change T a c w d = 0; rw [hT0]; rfl

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 2. Smooth Two-by-Two Cholesky Factorization -/

namespace PseudoRiemannian

section Cholesky2D

/-- Smooth 2×2 upper-triangular Cholesky factor `B(A) : ℝ² →L ℝ²` of a symmetric
positive-definite bilinear form `A : ℝ² →L ℝ² →L ℝ`. -/
def cholesky2D (A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  let a11 := A (Pi.single 0 1) (Pi.single 0 1)
  let a12 := A (Pi.single 0 1) (Pi.single 1 1)
  let a22 := A (Pi.single 1 1) (Pi.single 1 1)
  ({ toFun := fun v ↦
        ![Real.sqrt a11 * v 0 + (a12 / Real.sqrt a11) * v 1,
          Real.sqrt (a22 - a12 ^ 2 / a11) * v 1]
     map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring } :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap

theorem cholesky2D_def (A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (v : Fin 2 → ℝ) :
    cholesky2D A v =
      ![Real.sqrt (A (Pi.single 0 1) (Pi.single 0 1)) * v 0 +
          (A (Pi.single 0 1) (Pi.single 1 1) /
            Real.sqrt (A (Pi.single 0 1) (Pi.single 0 1))) * v 1,
        Real.sqrt (A (Pi.single 1 1) (Pi.single 1 1) -
          A (Pi.single 0 1) (Pi.single 1 1) ^ 2 /
            A (Pi.single 0 1) (Pi.single 0 1)) * v 1] := by rfl

@[simp, grind =]
theorem cholesky2D_apply_zero (A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (v : Fin 2 → ℝ) :
    cholesky2D A v 0 =
      Real.sqrt (A (Pi.single 0 1) (Pi.single 0 1)) * v 0 +
        (A (Pi.single 0 1) (Pi.single 1 1) /
          Real.sqrt (A (Pi.single 0 1) (Pi.single 0 1))) * v 1 := by rfl

@[simp, grind =]
theorem cholesky2D_apply_one (A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (v : Fin 2 → ℝ) :
    cholesky2D A v 1 =
      Real.sqrt (A (Pi.single 1 1) (Pi.single 1 1) -
        A (Pi.single 0 1) (Pi.single 1 1) ^ 2 / A (Pi.single 0 1) (Pi.single 0 1)) * v 1 := by rfl

/-- Positivity of the diagonal radicands of `cholesky2D A` for symmetric positive-definite `A`. -/
theorem cholesky2D_pos {A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hsymm : A.toBilinForm.IsSymm) (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < A v v) :
    0 < A (Pi.single 0 1) (Pi.single 0 1) ∧
      0 < A (Pi.single 1 1) (Pi.single 1 1) -
        A (Pi.single 0 1) (Pi.single 1 1) ^ 2 / A (Pi.single 0 1) (Pi.single 0 1) := by
  have ha11 : 0 < A (Pi.single 0 1) (Pi.single 0 1) :=
    hpos _ fun h ↦ by simpa using congrFun h 0
  let c : ℝ := -(A (Pi.single 0 1) (Pi.single 1 1) / A (Pi.single 0 1) (Pi.single 0 1))
  let w : Fin 2 → ℝ := c • Pi.single 0 1 + Pi.single 1 1
  have hww := hpos w fun h ↦ by simpa [w] using congrFun h 1
  have hsymm10 : A (Pi.single 1 1) (Pi.single 0 1) = A (Pi.single 0 1) (Pi.single 1 1) :=
    hsymm.eq (Pi.single 1 1) (Pi.single 0 1)
  have hcalc : A w w = A (Pi.single 1 1) (Pi.single 1 1) -
      A (Pi.single 0 1) (Pi.single 1 1) ^ 2 / A (Pi.single 0 1) (Pi.single 0 1) := by
    simp only [w, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, c]
    rw [hsymm10]; field_simp [ha11.ne']; ring
  exact ⟨ha11, hcalc ▸ hww⟩

/-- Invertibility of `cholesky2D A` for symmetric positive-definite `A`. -/
theorem cholesky2D_isInvertible {A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hsymm : A.toBilinForm.IsSymm) (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < A v v) :
    (cholesky2D A).IsInvertible := by
  obtain ⟨ha11, ha22⟩ := cholesky2D_pos hsymm hpos
  have hinj : Function.Injective (cholesky2D A) := by
    refine (injective_iff_map_eq_zero (cholesky2D A)).mpr fun v hv ↦ ?_
    have hv1 := congrFun hv 1
    rw [cholesky2D_apply_one] at hv1
    have hv1_zero : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left (Real.sqrt_pos.mpr ha22).ne'
    have hv0 := congrFun hv 0
    rw [cholesky2D_apply_zero, hv1_zero, mul_zero, add_zero] at hv0
    have hv0_zero : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left (Real.sqrt_pos.mpr ha11).ne'
    ext i; fin_cases i <;> assumption
  exact ⟨(LinearEquiv.ofBijective (cholesky2D A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, by ext v; rfl⟩

/-- Pullback of the Euclidean inner product under `cholesky2D A` reproduces `A`. -/
theorem cholesky2D_metric_eq {A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hsymm : A.toBilinForm.IsSymm) (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < A v v)
    (u v : Fin 2 → ℝ) :
    ∑ i : Fin 2, cholesky2D A u i * cholesky2D A v i = A u v := by
  obtain ⟨ha11, ha22⟩ := cholesky2D_pos hsymm hpos
  have hexp (x : Fin 2 → ℝ) : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hsymm10 : A (Pi.single 1 1) (Pi.single 0 1) = A (Pi.single 0 1) (Pi.single 1 1) :=
    hsymm.eq (Pi.single 1 1) (Pi.single 0 1)
  have hA : A u v =
      A (Pi.single 0 1) (Pi.single 0 1) * (u 0 * v 0) +
        A (Pi.single 0 1) (Pi.single 1 1) * (u 0 * v 1 + u 1 * v 0) +
        A (Pi.single 1 1) (Pi.single 1 1) * (u 1 * v 1) := by
    conv_lhs => rw [hexp u, hexp v]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hsymm10]; ring
  rw [Fin.sum_univ_two, cholesky2D_apply_zero, cholesky2D_apply_zero, cholesky2D_apply_one,
    cholesky2D_apply_one, hA]
  set s1 := Real.sqrt (A (Pi.single 0 1) (Pi.single 0 1))
  set s2 := Real.sqrt (A (Pi.single 1 1) (Pi.single 1 1) -
    A (Pi.single 0 1) (Pi.single 1 1) ^ 2 / A (Pi.single 0 1) (Pi.single 0 1))
  have hs1 : s1 ^ 2 = A (Pi.single 0 1) (Pi.single 0 1) := Real.sq_sqrt ha11.le
  have hs2 : s2 ^ 2 = A (Pi.single 1 1) (Pi.single 1 1) -
      A (Pi.single 0 1) (Pi.single 1 1) ^ 2 / A (Pi.single 0 1) (Pi.single 0 1) :=
    Real.sq_sqrt ha22.le
  have hs1_ne : s1 ≠ 0 := (Real.sqrt_pos.mpr ha11).ne'
  have hmul : s1 * (A (Pi.single 0 1) (Pi.single 1 1) / s1) = A (Pi.single 0 1) (Pi.single 1 1) :=
    mul_div_cancel₀ _ hs1_ne
  calc
    (s1 * u 0 + (A (Pi.single 0 1) (Pi.single 1 1) / s1) * u 1) *
        (s1 * v 0 + (A (Pi.single 0 1) (Pi.single 1 1) / s1) * v 1) +
        s2 * u 1 * (s2 * v 1)
      = s1 ^ 2 * (u 0 * v 0) +
          (s1 * (A (Pi.single 0 1) (Pi.single 1 1) / s1)) * (u 0 * v 1 + u 1 * v 0) +
          (A (Pi.single 0 1) (Pi.single 1 1) ^ 2 / s1 ^ 2 + s2 ^ 2) * (u 1 * v 1) := by
          rw [← div_pow]; ring
    _ = _ := by rw [hmul, hs1, hs2]; ring

/-- Smoothness of `cholesky2D` at any symmetric positive-definite bilinear form `A`. -/
theorem contDiffAt_cholesky2D {n : WithTop ℕ∞}
    {A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hsymm : A.toBilinForm.IsSymm) (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < A v v) :
    ContDiffAt ℝ n cholesky2D A := by
  obtain ⟨ha11, ha22⟩ := cholesky2D_pos hsymm hpos
  have ha_eval (u v : Fin 2 → ℝ) :
      ContDiffAt ℝ n (fun A' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ ↦ A' u v) A :=
    ((contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const).contDiffAt
  have hsqrt1 : ContDiffAt ℝ n
      (fun A' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ ↦
        Real.sqrt (A' (Pi.single 0 1) (Pi.single 0 1))) A :=
    (ha_eval _ _).sqrt ha11.ne'
  have hsqrt2 : ContDiffAt ℝ n
      (fun A' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ ↦
        Real.sqrt (A' (Pi.single 1 1) (Pi.single 1 1) -
          A' (Pi.single 0 1) (Pi.single 1 1) ^ 2 / A' (Pi.single 0 1) (Pi.single 0 1))) A :=
    ((ha_eval _ _).sub (((ha_eval _ _).pow 2).div (ha_eval _ _) ha11.ne')).sqrt ha22.ne'
  rw [← contDiffWithinAt_univ]
  refine contDiffWithinAt_clm_apply.2 fun v ↦ ?_
  rw [contDiffWithinAt_univ, contDiffAt_pi]
  intro i; fin_cases i
  · exact (hsqrt1.mul contDiffAt_const).add
      (((ha_eval _ _).div hsqrt1 (Real.sqrt_pos.mpr ha11).ne').mul contDiffAt_const)
  · exact hsqrt2.mul contDiffAt_const

end Cholesky2D

/-! ### 3. Jointly Smooth One-Parameter Two-Dimensional Flat Coordinates -/

section ParamFlat2D

private def paramChristoffel (h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    (p : ℝ) (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  TauCeti.Manifold.christoffelSecondKind (fun x' ↦ h (p, x')) x

private def paramFlatFrameODE (h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) :
    (Fin 2 → ℝ) × (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) →
      (Fin 2 → ℝ) →L[ℝ] (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :=
  fun q ↦
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod ((q.2.2.2).prod
      ((ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) q.2.2.2).comp
        (paramChristoffel h q.2.1 q.1)))

private theorem contDiffOn_paramChristoffel {W : Set (ℝ × (Fin 2 → ℝ))} (hW : IsOpen W)
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hh : ContDiffOn ℝ ∞ h W) (hnd : ∀ q ∈ W, (h q).toBilinForm.Nondegenerate) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ paramChristoffel h q.1 q.2) W := by
  intro q₀ hq₀
  have hh_at : ContDiffAt ℝ ∞ h q₀ := hh.contDiffAt (hW.mem_nhds hq₀)
  let jet : ℝ × (Fin 2 → ℝ) →
      ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) ×
        ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) :=
    fun q ↦ (h q, (fderiv ℝ h q).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)))
  have hjet_at : ContDiffAt ℝ ∞ jet q₀ :=
    hh_at.prodMk (((ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (ℝ × (Fin 2 → ℝ))
      ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))).contDiff.contDiffAt.comp q₀
      (hh_at.fderiv_right (by simp)))
  have hjet_inv : (jet q₀).1.IsInvertible :=
    ContinuousLinearMap.isInvertible_of_separatingLeft (hnd q₀ hq₀).1
  have heq : (fun q : ℝ × (Fin 2 → ℝ) ↦ paramChristoffel h q.1 q.2) =ᶠ[𝓝 q₀]
      TauCeti.Manifold.christoffelSecondKindOfJet ∘ jet := by
    filter_upwards [hW.mem_nhds hq₀] with q hq
    have hq_diff : DifferentiableAt ℝ h q :=
      (hh.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
    have hslice : fderiv ℝ (fun x' ↦ h (q.1, x')) q.2 =
        (fderiv ℝ h q).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)) :=
      (hq_diff.hasFDerivAt.comp q.2
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).fderiv
    simp only [Function.comp_apply, paramChristoffel, TauCeti.Manifold.christoffelSecondKind_def,
      jet, hslice]
  exact ((hjet_inv.contDiffAt_christoffelSecondKindOfJet (n := ∞)).comp q₀
    hjet_at |>.congr_of_eventuallyEq heq).contDiffWithinAt

private theorem contDiffOn_paramFlatFrameODE {W : Set (ℝ × (Fin 2 → ℝ))} (hW : IsOpen W)
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hh : ContDiffOn ℝ ∞ h W) (hnd : ∀ q ∈ W, (h q).toBilinForm.Nondegenerate) :
    ContDiffOn ℝ ∞ (paramFlatFrameODE h)
      {q : (Fin 2 → ℝ) × (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) |
        (q.2.1, q.1) ∈ W} := by
  let S := {q : (Fin 2 → ℝ) × (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) |
    (q.2.1, q.1) ∈ W}
  have hΓ : ContDiffOn ℝ ∞
      (fun q : (Fin 2 → ℝ) × (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ↦
        paramChristoffel h q.2.1 q.1) S :=
    (contDiffOn_paramChristoffel hW hh hnd).comp (contDiffOn_snd.fst.prodMk contDiffOn_fst)
      fun _ hq ↦ hq
  intro q hq
  refine contDiffWithinAt_clm_apply.2 fun a ↦ contDiffWithinAt_const.prodMk
    (((contDiff_snd.snd.snd.contDiffAt.clm_apply contDiffAt_const).contDiffWithinAt).prodMk
      ((contDiff_snd.snd.snd.contDiffAt.contDiffWithinAt).clm_comp
        ((hΓ q hq).clm_apply contDiffWithinAt_const)))

private theorem isFrobeniusIntegrableAt_paramFlatFrameODE
    {W : Set (ℝ × (Fin 2 → ℝ))} (hW : IsOpen W)
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} (hh : ContDiffOn ℝ ∞ h W)
    (hsymm : ∀ q ∈ W, (h q).toBilinForm.IsSymm)
    (hnd : ∀ q ∈ W, (h q).toBilinForm.Nondegenerate)
    (hcurv : ∀ q ∈ W, coordCurvature (fun x' ↦ h (q.1, x')) q.2 = 0)
    {q : (Fin 2 → ℝ) × (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)))}
    (hq : (q.2.1, q.1) ∈ W) :
    TauCeti.IsFrobeniusIntegrableAt (paramFlatFrameODE h) q := by
  let Y := (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
  have hS_open :
      IsOpen {q' : (Fin 2 → ℝ) × (ℝ × Y) | (q'.2.1, q'.1) ∈ W} :=
    hW.preimage (continuous_snd.fst.prodMk continuous_fst)
  have hF_diff : DifferentiableAt ℝ (paramFlatFrameODE h) q :=
    ((contDiffOn_paramFlatFrameODE hW hh hnd).contDiffAt (hS_open.mem_nhds hq)).differentiableAt
      (by simp)
  have hslice_open : IsOpen {x' : Fin 2 → ℝ | (q.2.1, x') ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have hΓ_comm : ∀ x' ∈ {x' : Fin 2 → ℝ | (q.2.1, x') ∈ W}, ∀ u v : Fin 2 → ℝ,
      paramChristoffel h q.2.1 x' u v = paramChristoffel h q.2.1 x' v u := fun x' hx' u v ↦
    TauCeti.Manifold.christoffelSecondKind_comm
      (Filter.eventually_of_mem (hslice_open.mem_nhds hx') fun y hy ↦ hsymm (q.2.1, y) hy) u v
  have hΓx_diff : DifferentiableAt ℝ (paramChristoffel h q.2.1) q.1 :=
    (((contDiffOn_paramChristoffel hW hh hnd).contDiffAt (hW.mem_nhds hq)).comp q.1
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h_deriv (a dφ : Fin 2 → ℝ) (dL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (c w : Fin 2 → ℝ) :
      (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).1 = 0 ∧
      (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).2.1 = dL c ∧
      (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).2.2 w =
        dL (paramChristoffel h q.2.1 q.1 c w) +
          q.2.2.2 (fderiv ℝ (paramChristoffel h q.2.1) q.1 a c w) := by
    let γ : ℝ → (Fin 2 → ℝ) × (ℝ × Y) :=
      fun t ↦ (q.1 + t • a, (q.2.1, q.2.2.1 + t • dφ, q.2.2.2 + t • dL))
    have hγ : HasDerivAt γ (a, (0, dφ, dL)) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q.1).prodMk
        ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk
          ((((hasDerivAt_id (0 : ℝ)).smul_const dφ).const_add q.2.2.1).prodMk
            (((hasDerivAt_id (0 : ℝ)).smul_const dL).const_add q.2.2.2)))).congr_deriv (by simp)
    have hF_γ0 : HasFDerivAt (paramFlatFrameODE h) (fderiv ℝ (paramFlatFrameODE h) q) (γ 0) := by
      simpa [γ] using hF_diff.hasFDerivAt
    have hF0 : HasDerivAt (fun t : ℝ ↦ paramFlatFrameODE h (γ t))
        (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL))) 0 :=
      hF_γ0.comp_hasDerivAt (0 : ℝ) hγ
    have hFγ : HasDerivAt (fun t : ℝ ↦ paramFlatFrameODE h (γ t) c)
        (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c) 0 :=
      (hF0.clm_apply (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by simp [γ])
    have hFγ1 : HasDerivAt (fun t : ℝ ↦ (paramFlatFrameODE h (γ t) c).1)
        (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
    have hFγ_snd : HasDerivAt (fun t : ℝ ↦ (paramFlatFrameODE h (γ t) c).2)
        (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
    have hFγ2 : HasDerivAt (fun t : ℝ ↦ (paramFlatFrameODE h (γ t) c).2.1)
        (fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).2.1 0 :=
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ)
        ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ_snd
    have hFγ3 : HasDerivAt (fun t : ℝ ↦ (paramFlatFrameODE h (γ t) c).2.2 w)
        ((fderiv ℝ (paramFlatFrameODE h) q (a, (0, dφ, dL)) c).2.2 w) 0 :=
      (((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ)
        ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hFγ_snd).clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv (by simp)
    have hLγ : HasDerivAt (fun t : ℝ ↦ q.2.2.2 + t • dL) dL 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const dL).const_add q.2.2.2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ (q.2.2.2 + t • dL) c) (dL c) 0 :=
      (hLγ.clm_apply (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by simp)
    have hΓγ : HasDerivAt (fun t : ℝ ↦ paramChristoffel h q.2.1 (q.1 + t • a) c w)
        (fderiv ℝ (paramChristoffel h q.2.1) q.1 a c w) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ q.1 + t • a) a 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q.1).congr_deriv (by simp)
      have hΓ_q0 : HasFDerivAt (paramChristoffel h q.2.1)
          (fderiv ℝ (paramChristoffel h q.2.1) q.1) (q.1 + (0 : ℝ) • a) := by
        simpa using hΓx_diff.hasFDerivAt
      have hΓ0 : HasDerivAt (fun t : ℝ ↦ paramChristoffel h q.2.1 (q.1 + t • a))
          (fderiv ℝ (paramChristoffel h q.2.1) q.1 a) 0 :=
        hΓ_q0.comp_hasDerivAt (0 : ℝ) hline
      have hΓ1 : HasDerivAt (fun t : ℝ ↦ paramChristoffel h q.2.1 (q.1 + t • a) c)
          (fderiv ℝ (paramChristoffel h q.2.1) q.1 a c) 0 :=
        (hΓ0.clm_apply (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by simp)
      exact (hΓ1.clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv (by simp)
    have h3 : HasDerivAt
        (fun t : ℝ ↦ (q.2.2.2 + t • dL) (paramChristoffel h q.2.1 (q.1 + t • a) c w))
        (dL (paramChristoffel h q.2.1 q.1 c w) +
          q.2.2.2 (fderiv ℝ (paramChristoffel h q.2.1) q.1 a c w)) 0 :=
      (hLγ.clm_apply hΓγ).congr_deriv (by simp)
    exact ⟨hFγ1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)), hFγ2.unique h2, hFγ3.unique h3⟩
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro a c
  have hqa : paramFlatFrameODE h q a =
      (0, q.2.2.2 a, q.2.2.2.comp (paramChristoffel h q.2.1 q.1 a)) := rfl
  have hqc : paramFlatFrameODE h q c =
      (0, q.2.2.2 c, q.2.2.2.comp (paramChristoffel h q.2.1 q.1 c)) := rfl
  rw [hqa, hqc]
  refine Prod.ext ?_ (Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_))
  · rw [(h_deriv a _ _ c 0).1, (h_deriv c _ _ a 0).1]
  · rw [(h_deriv a _ _ c 0).2.1, (h_deriv c _ _ a 0).2.1]
    exact congrArg q.2.2.2 (hΓ_comm q.1 hq a c)
  · rw [(h_deriv a _ _ c w).2.2, (h_deriv c _ _ a w).2.2]
    simp only [ContinuousLinearMap.comp_apply]
    have hsymm_dΓ (u v₁ v₂ : Fin 2 → ℝ) :
        fderiv ℝ (paramChristoffel h q.2.1) q.1 u v₁ v₂ =
          fderiv ℝ (paramChristoffel h q.2.1) q.1 u v₂ v₁ :=
      TauCeti.fderiv_apply_apply_comm
        (Filter.eventually_of_mem (hslice_open.mem_nhds hq) fun x' hx' ↦
          hΓ_comm x' hx' v₁ v₂) u
    have hdiff :
        fderiv ℝ (paramChristoffel h q.2.1) q.1 a c w +
          paramChristoffel h q.2.1 q.1 a (paramChristoffel h q.2.1 q.1 c w) -
          (fderiv ℝ (paramChristoffel h q.2.1) q.1 c a w +
            paramChristoffel h q.2.1 q.1 c (paramChristoffel h q.2.1 q.1 a w)) = 0 := by
      have hc0 : coordCurvature (fun x' ↦ h (q.2.1, x')) q.1 a c w = 0 := by
        simp [hcurv (q.2.1, q.1) hq]
      rw [← hc0, coordCurvature_def]
      change _ = fderiv ℝ (paramChristoffel h q.2.1) q.1 a w c -
        fderiv ℝ (paramChristoffel h q.2.1) q.1 c w a +
        paramChristoffel h q.2.1 q.1 (paramChristoffel h q.2.1 q.1 w c) a -
        paramChristoffel h q.2.1 q.1 (paramChristoffel h q.2.1 q.1 w a) c
      rw [hsymm_dΓ a c w, hsymm_dΓ c a w, hΓ_comm q.1 hq a (paramChristoffel h q.2.1 q.1 c w),
        hΓ_comm q.1 hq c (paramChristoffel h q.2.1 q.1 a w),
        hΓ_comm q.1 hq c w, hΓ_comm q.1 hq a w]
      abel
    rw [← map_add q.2.2.2, ← map_add q.2.2.2,
      add_comm (paramChristoffel h q.2.1 q.1 a _), add_comm (paramChristoffel h q.2.1 q.1 c _),
      sub_eq_zero.mp hdiff]

private theorem eventually_prod_ball {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {a : α} {b : β} {P : α → β → Prop} (h : ∀ᶠ q : α × β in 𝓝 (a, b), P q.1 q.2) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ ∀ x ∈ Metric.ball a r₁, ∀ y ∈ Metric.ball b r₂, P x y := by
  change {q : α × β | P q.1 q.2} ∈ 𝓝 (a, b) at h
  rw [nhds_prod_eq] at h
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp hU₂
  exact ⟨r₁, r₂, hr₁, hr₂, fun x hx y hy ↦ hU_sub (Set.mk_mem_prod (hb₁ hx) (hb₂ hy))⟩

private theorem exists_param_flatFrame_solution
    {W : Set (ℝ × (Fin 2 → ℝ))} (hW : IsOpen W) {u₀ : ℝ} {x₀ : Fin 2 → ℝ} (hu₀x₀ : (u₀, x₀) ∈ W)
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} (hh : ContDiffOn ℝ ∞ h W)
    (hsymm : ∀ q ∈ W, (h q).toBilinForm.IsSymm)
    (hpos : ∀ q ∈ W, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < h q v v)
    (hcurv : ∀ q ∈ W, coordCurvature (fun x' ↦ h (q.1, x')) q.2 = 0) :
    ∃ (δ₀ ρ : ℝ) (xbar : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (L_sol : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)),
      0 < δ₀ ∧ 0 < ρ ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ xbar q.1 q.2)
        (Metric.ball u₀ δ₀ ×ˢ Metric.ball x₀ ρ) ∧
      (∀ u ∈ Metric.ball u₀ δ₀, xbar u x₀ = 0) ∧
      L_sol u₀ x₀ = cholesky2D (h (u₀, x₀)) ∧
      (∀ u ∈ Metric.ball u₀ δ₀, ∀ x ∈ Metric.ball x₀ ρ, HasFDerivAt (xbar u) (L_sol u x) x) ∧
      (∀ u ∈ Metric.ball u₀ δ₀, ∀ x ∈ Metric.ball x₀ ρ, ∀ u₁ v₁ : Fin 2 → ℝ,
        h (u, x) u₁ v₁ = ∑ i : Fin 2, fderiv ℝ (xbar u) x u₁ i * fderiv ℝ (xbar u) x v₁ i) := by
  have hnd : ∀ q ∈ W, (h q).toBilinForm.Nondegenerate := fun q hq ↦
    LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun v hv ↦ by
      by_contra hv0; exact (hpos q hq v hv0).ne' (hv v)
  let S := {q : (Fin 2 → ℝ) × (ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) |
    (q.2.1, q.1) ∈ W}
  have hS_open : IsOpen S := hW.preimage (continuous_snd.fst.prodMk continuous_fst)
  let B₀ := cholesky2D (h (u₀, x₀))
  let y₀ : ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := (u₀, 0, B₀)
  have hF_smooth : ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) (paramFlatFrameODE h) S := by
    simpa using contDiffOn_paramFlatFrameODE hW hh hnd
  have hint : ∀ᶠ q in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt (paramFlatFrameODE h) q :=
    Filter.eventually_of_mem (hS_open.mem_nhds hu₀x₀)
      fun _ hq ↦ isFrobeniusIntegrableAt_paramFlatFrameODE hW hh hsymm hnd hcurv hq
  obtain ⟨U_sol, V_sol, hV_open, hx₀y₀_V, hU_smooth', _, hU_init, hU_ode⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := ⊤) hF_smooth
      (hS_open.mem_nhds hu₀x₀) hint
  have hU_smooth : ContDiffOn ℝ ∞ U_sol V_sol := hU_smooth'.of_le (by simp)
  let q₀ : ℝ → ℝ × (Fin 2 → ℝ) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    fun u ↦ (u, 0, cholesky2D (h (u, x₀)))
  let I₀ : Set ℝ := {u | (u, x₀) ∈ W}
  have hI₀_open : IsOpen I₀ := hW.preimage (continuous_id.prodMk continuous_const)
  have hq₀_at_all : ∀ u ∈ I₀, ContDiffAt ℝ ∞ q₀ u := fun u hu ↦
    contDiffAt_id.prodMk (contDiffAt_const.prodMk ((contDiffAt_cholesky2D (hsymm _ hu)
      (hpos _ hu)).comp u ((hh.contDiffAt (hW.mem_nhds hu)).comp u
        (contDiffAt_id.prodMk contDiffAt_const))))
  have hq₀_I₀ : ContDiffOn ℝ ∞ q₀ I₀ := fun u hu ↦ (hq₀_at_all u hu).contDiffWithinAt
  let xbar : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u x ↦ (U_sol (x, q₀ u)).2.1
  let L_sol : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    fun u x ↦ (U_sol (x, q₀ u)).2.2
  let p_sol : ℝ → (Fin 2 → ℝ) → ℝ := fun u x ↦ (U_sol (x, q₀ u)).1
  have hL₀ : L_sol u₀ x₀ = B₀ := congrArg (fun z ↦ z.2.2) (hU_init (q₀ u₀) hx₀y₀_V)
  have hpair_cont :
      ContinuousAt (fun q : ℝ × (Fin 2 → ℝ) ↦ (q.2, q₀ q.1)) (u₀, x₀) :=
    continuousAt_snd.prodMk
      ((hq₀_at_all u₀ hu₀x₀).continuousAt.comp (continuousAt_fst : ContinuousAt Prod.fst (u₀, x₀)))
  have hU_cont : ContinuousAt U_sol (x₀, q₀ u₀) :=
    (hU_smooth.contDiffAt (hV_open.mem_nhds hx₀y₀_V)).continuousAt
  have hL_inv_nhds : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 (u₀, x₀), (L_sol q.1 q.2).IsInvertible := by
    let M : ℝ := 1 + ‖B₀.inverse‖
    have hL_cont : ContinuousAt (fun q : ℝ × (Fin 2 → ℝ) ↦ L_sol q.1 q.2) (u₀, x₀) :=
      continuousAt_snd.snd.comp (hU_cont.comp (x := (u₀, x₀)) hpair_cont)
    have htend : Filter.Tendsto (fun q : ℝ × (Fin 2 → ℝ) ↦ M * ‖L_sol q.1 q.2 - B₀‖)
        (𝓝 (u₀, x₀)) (𝓝 (M * ‖L_sol u₀ x₀ - B₀‖)) :=
      continuousAt_const.mul ((hL_cont.sub continuousAt_const).norm)
    have hlt : M * ‖L_sol u₀ x₀ - B₀‖ < (1 : ℝ) := by simp [hL₀]
    filter_upwards [htend.eventually (Iio_mem_nhds hlt)] with q hq
    exact (cholesky2D_isInvertible (hsymm _ hu₀x₀) (hpos _ hu₀x₀)).of_mul_norm_sub_lt
      (le_add_of_nonneg_left zero_le_one) hq
  have hV_pre : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 (u₀, x₀), (q.2, q₀ q.1) ∈ V_sol :=
    Filter.eventually_of_mem (hpair_cont.preimage_mem_nhds (hV_open.mem_nhds hx₀y₀_V)) fun _ hq ↦ hq
  have hWI_nhds : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 (u₀, x₀), q ∈ W ∧ q.1 ∈ I₀ :=
    Filter.eventually_of_mem (Filter.inter_mem (hW.mem_nhds hu₀x₀)
      (continuousAt_fst.preimage_mem_nhds (hI₀_open.mem_nhds hu₀x₀))) fun _ hq ↦ hq
  obtain ⟨δ₀, ρ, hδ₀, hρ, hrect₀⟩ := eventually_prod_ball
    (P := fun u x ↦ ((u, x) ∈ W ∧ u ∈ I₀) ∧ (x, q₀ u) ∈ V_sol ∧ (L_sol u x).IsInvertible)
    (hWI_nhds.and (hV_pre.and hL_inv_nhds))
  have hp_eq : ∀ u ∈ Metric.ball u₀ δ₀, ∀ x ∈ Metric.ball x₀ ρ, p_sol u x = u :=
    fun u hu x hx ↦ by
      have hderiv (x' : Fin 2 → ℝ) (hx' : x' ∈ Metric.ball x₀ ρ) :
          DifferentiableWithinAt ℝ (p_sol u) (Metric.ball x₀ ρ) x' ∧
            fderivWithin ℝ (p_sol u) (Metric.ball x₀ ρ) x' = 0 := by
        have hfst := (hU_ode (x', q₀ u) (hrect₀ u hu x' hx').2.1).fst
        refine ⟨hfst.differentiableAt.differentiableWithinAt, ?_⟩
        rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hx')
          hfst.differentiableAt, hfst.fderiv]; rfl
      rw [(convex_ball x₀ ρ).is_const_of_fderivWithin_eq_zero (fun x' hx' ↦ (hderiv x' hx').1)
        (fun x' hx' ↦ (hderiv x' hx').2) hx (Metric.mem_ball_self hρ)]
      exact congrArg Prod.fst (hU_init (q₀ u) (hrect₀ u hu x₀ (Metric.mem_ball_self hρ)).2.1)
  have hxbar_smooth : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ xbar q.1 q.2)
      (Metric.ball u₀ δ₀ ×ˢ Metric.ball x₀ ρ) :=
    contDiff_snd.fst.comp_contDiffOn (hU_smooth.comp (contDiffOn_snd.prodMk
      (hq₀_I₀.comp contDiffOn_fst fun q hq ↦ (hrect₀ q.1 hq.1 q.2 hq.2).1.2))
      fun q hq ↦ (hrect₀ q.1 hq.1 q.2 hq.2).2.1)
  have hxbar_deriv : ∀ u ∈ Metric.ball u₀ δ₀, ∀ x ∈ Metric.ball x₀ ρ,
      HasFDerivAt (xbar u) (L_sol u x) x :=
    fun u hu x hx ↦ (hU_ode (x, q₀ u) (hrect₀ u hu x hx).2.1).snd.fst
  refine ⟨δ₀, ρ, xbar, L_sol, hδ₀, hρ, hxbar_smooth, fun u hu ↦
    congrArg (fun z ↦ z.2.1) (hU_init (q₀ u) (hrect₀ u hu x₀ (Metric.mem_ball_self hρ)).2.1),
    hL₀, hxbar_deriv, fun u hu x hx u₁ v₁ ↦ ?_⟩
  have hconst := eq_of_flatFrameODE_solution (hW.preimage (continuous_const.prodMk continuous_id))
    (fun x' hx' ↦ hsymm (u, x') hx') (fun x' hx' ↦ hnd (u, x') hx')
    (fun x' hx' ↦ ((hh.contDiffAt (hW.mem_nhds hx')).comp x'
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    hρ (fun x' hx' ↦ (hrect₀ u hu x' hx').1.1)
    (fun x' hx' ↦ (hU_ode (x', q₀ u) (hrect₀ u hu x' hx').2.1).snd.snd.differentiableAt)
    (fun x' hx' ↦ (hrect₀ u hu x' hx').2.2)
    (fun x' hx' a ↦ by
      rw [(hU_ode (x', q₀ u) (hrect₀ u hu x' hx').2.1).snd.snd.fderiv]
      simp only [paramFlatFrameODE, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply]
      rw [show (U_sol (x', q₀ u)).1 = u from hp_eq u hu x' hx']
      rfl)
    hx (L_sol u x u₁) (L_sol u x v₁)
  have hL₀_u : L_sol u x₀ = cholesky2D (h (u, x₀)) :=
    congrArg (fun z ↦ z.2.2) (hU_init (q₀ u) (hrect₀ u hu x₀ (Metric.mem_ball_self hρ)).2.1)
  rw [(hrect₀ u hu x hx).2.2.inverse_apply_self u₁,
    (hrect₀ u hu x hx).2.2.inverse_apply_self v₁, hL₀_u] at hconst
  have hx₀_W : (u, x₀) ∈ W := (hrect₀ u hu x₀ (Metric.mem_ball_self hρ)).1.1
  have hchol_inv := cholesky2D_isInvertible (hsymm _ hx₀_W) (hpos _ hx₀_W)
  have hchol_eq := cholesky2D_metric_eq (hsymm _ hx₀_W) (hpos _ hx₀_W)
    ((cholesky2D (h (u, x₀))).inverse (L_sol u x u₁))
    ((cholesky2D (h (u, x₀))).inverse (L_sol u x v₁))
  rw [hchol_inv.self_apply_inverse, hchol_inv.self_apply_inverse] at hchol_eq
  rw [hconst, ← hchol_eq, (hxbar_deriv u hu x hx).fderiv]

/-- **Jointly smooth 1-parameter 2D flat coordinates (coordinate-curvature hypothesis).** -/
theorem exists_smooth_2d_flatCoords_of_coordCurvature_eq_zero
    {W : Set (ℝ × (Fin 2 → ℝ))} (hW : IsOpen W) {u₀ : ℝ} {x₀ : Fin 2 → ℝ} (hu₀x₀ : (u₀, x₀) ∈ W)
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} (hh : ContDiffOn ℝ ∞ h W)
    (hsymm : ∀ q ∈ W, (h q).toBilinForm.IsSymm)
    (hpos : ∀ q ∈ W, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < h q v v)
    (hcurv : ∀ q ∈ W, coordCurvature (fun x' ↦ h (q.1, x')) q.2 = 0) :
    ∃ (δ r_x r_y : ℝ) (xbar x_of : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < δ ∧ 0 < r_x ∧ 0 < r_y ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ xbar q.1 q.2)
        (Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball x₀ r_x) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ x_of q.1 q.2)
        (Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball 0 r_y) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), xbar u x₀ = 0) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ x ∈ Metric.ball x₀ r_x, x_of u (xbar u x) = x) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ y ∈ Metric.ball 0 r_y,
        x_of u y ∈ Metric.ball x₀ r_x ∧ xbar u (x_of u y) = y) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ x ∈ Metric.ball x₀ r_x, ∀ u₁ v₁ : Fin 2 → ℝ,
        h (u, x) u₁ v₁ = ∑ i : Fin 2, fderiv ℝ (xbar u) x u₁ i * fderiv ℝ (xbar u) x v₁ i) := by
  obtain ⟨δ₀, ρ, xbar, L_sol, hδ₀, hρ, hxbar_smooth, hxbar_init, hL₀, hxbar_deriv, hpullback⟩ :=
    exists_param_flatFrame_solution hW hu₀x₀ hh hsymm hpos hcurv
  let Φ : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun q ↦ (q.1, xbar q.1 q.2)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ (Metric.ball u₀ δ₀ ×ˢ Metric.ball x₀ ρ) :=
    contDiffOn_fst.prodMk hxbar_smooth
  have hΦ_diff : DifferentiableAt ℝ Φ (u₀, x₀) :=
    (hΦ_smooth.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδ₀, Metric.mem_ball_self hρ⟩)).differentiableAt (by simp)
  have hΦ_fst : (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (fderiv ℝ Φ (u₀, x₀)) =
      ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Fin 2 → ℝ)).comp (u₀, x₀)
      hΦ_diff.hasFDerivAt).unique hasFDerivAt_fst
  have hΦ_diag :
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).comp
        ((fderiv ℝ Φ (u₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) =
        cholesky2D (h (u₀, x₀)) := by
    have hinr : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (u₀, x))
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)) x₀ :=
      ((hasFDerivAt_const u₀ x₀).prodMk (hasFDerivAt_id x₀)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hcomp := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin 2 → ℝ)).comp x₀
      (hΦ_diff.hasFDerivAt.comp x₀ hinr)
    have hbar := hxbar_deriv u₀ (Metric.mem_ball_self hδ₀) x₀ (Metric.mem_ball_self hρ)
    rw [hL₀] at hbar; exact hcomp.unique hbar
  obtain ⟨e_Φ, he_Φ⟩ := (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hΦ_fst).mpr
    (hΦ_diag ▸ cholesky2D_isInvertible (hsymm _ hu₀x₀) (hpos _ hu₀x₀))
  obtain ⟨Ψ, hΨ_fun, hx₀_Ψ, hΨ_src, hΨ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_smooth
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ⟨Metric.mem_ball_self hδ₀, Metric.mem_ball_self hρ⟩ (by simp) he_Φ
  let x_of : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u y ↦ (Ψ.symm (u, y)).2
  obtain ⟨δ₁, r_x, hδ₁, hr_x, hrect₁⟩ := eventually_prod_ball (P := fun u x ↦ (u, x) ∈ Ψ.source)
    (Filter.eventually_of_mem (Ψ.open_source.mem_nhds hx₀_Ψ)
      fun (q : ℝ × (Fin 2 → ℝ)) hq ↦ hq)
  let T_open : Set (ℝ × (Fin 2 → ℝ)) :=
    Ψ.target ∩ Ψ.symm ⁻¹' (Metric.ball u₀ δ₁ ×ˢ Metric.ball x₀ r_x)
  have hT_open : IsOpen T_open :=
    Ψ.continuousOn_symm.isOpen_inter_preimage Ψ.open_target
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hu₀0_T : (u₀, (0 : Fin 2 → ℝ)) ∈ T_open := by
    have hΨ0 : Ψ (u₀, x₀) = (u₀, 0) := by
      simp [hΨ_fun, Φ, hxbar_init u₀ (Metric.mem_ball_self hδ₀)]
    refine ⟨hΨ0 ▸ Ψ.map_source hx₀_Ψ, ?_⟩
    rw [Set.mem_preimage, ← hΨ0, Ψ.left_inv hx₀_Ψ]
    exact ⟨Metric.mem_ball_self hδ₁, Metric.mem_ball_self hr_x⟩
  obtain ⟨δ₂, r_y, hδ₂, hr_y, hrect₂⟩ := eventually_prod_ball (P := fun u y ↦ (u, y) ∈ T_open)
    (Filter.eventually_of_mem (hT_open.mem_nhds hu₀0_T)
      fun (q : ℝ × (Fin 2 → ℝ)) hq ↦ hq)
  let δ := min δ₁ δ₂
  have hI_ball₁ : Set.Ioo (u₀ - δ) (u₀ + δ) ⊆ Metric.ball u₀ δ₁ := by
    rw [← Real.ball_eq_Ioo]; exact Metric.ball_subset_ball (min_le_left δ₁ δ₂)
  have hI_ball₂ : Set.Ioo (u₀ - δ) (u₀ + δ) ⊆ Metric.ball u₀ δ₂ := by
    rw [← Real.ball_eq_Ioo]; exact Metric.ball_subset_ball (min_le_right δ₁ δ₂)
  have hsub_src : Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball x₀ r_x ⊆
      Metric.ball u₀ δ₀ ×ˢ Metric.ball x₀ ρ := fun q hq ↦
    hΨ_src (hrect₁ q.1 (hI_ball₁ hq.1) q.2 hq.2)
  have hsub_tgt : Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball 0 r_y ⊆ Ψ.target :=
    fun q hq ↦ (hrect₂ q.1 (hI_ball₂ hq.1) q.2 hq.2).1
  refine ⟨δ, r_x, r_y, xbar, x_of, lt_min hδ₁ hδ₂, hr_x, hr_y,
    hxbar_smooth.mono hsub_src, (contDiff_snd.comp_contDiffOn (hΨ_symm.mono hsub_tgt)).congr
      (fun _ _ ↦ rfl),
    fun u hu ↦ hxbar_init u (hsub_src (Set.mk_mem_prod hu (Metric.mem_ball_self hr_x))).1,
    ?_, ?_, fun u hu x hx ↦ hpullback u (hsub_src (Set.mk_mem_prod hu hx)).1 x
      (hsub_src (Set.mk_mem_prod hu hx)).2⟩
  · intro u hu x hx
    have hlinv := Ψ.left_inv (hrect₁ u (hI_ball₁ hu) x hx)
    rw [hΨ_fun] at hlinv; exact congrArg Prod.snd hlinv
  · intro u hu y hy
    have hmem := hrect₂ u (hI_ball₂ hu) y hy
    have hrinv := Ψ.right_inv hmem.1
    rw [hΨ_fun] at hrinv
    refine ⟨hmem.2.2, ?_⟩
    have hfst : (Ψ.symm (u, y)).1 = u := by simpa [Φ] using congrArg Prod.fst hrinv
    have heq : xbar u (x_of u y) = (Φ (Ψ.symm (u, y))).2 := by
      simp only [Φ, x_of, hfst]
    exact heq.trans (congrArg Prod.snd hrinv)

/-- **Jointly smooth 1-parameter 2D flat coordinates (Ricci-flat hypothesis).** -/
theorem exists_smooth_2d_flatCoords_of_coordRicci_eq_zero
    {W : Set (ℝ × (Fin 2 → ℝ))} (hW : IsOpen W) {u₀ : ℝ} {x₀ : Fin 2 → ℝ} (hu₀x₀ : (u₀, x₀) ∈ W)
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} (hh : ContDiffOn ℝ ∞ h W)
    (hsymm : ∀ q ∈ W, (h q).toBilinForm.IsSymm)
    (hpos : ∀ q ∈ W, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < h q v v)
    (hric : ∀ q ∈ W, coordRicci (fun x' ↦ h (q.1, x')) q.2 = 0) :
    ∃ (δ r_x r_y : ℝ) (xbar x_of : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < δ ∧ 0 < r_x ∧ 0 < r_y ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ xbar q.1 q.2)
        (Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball x₀ r_x) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ x_of q.1 q.2)
        (Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball 0 r_y) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), xbar u x₀ = 0) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ x ∈ Metric.ball x₀ r_x, x_of u (xbar u x) = x) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ y ∈ Metric.ball 0 r_y,
        x_of u y ∈ Metric.ball x₀ r_x ∧ xbar u (x_of u y) = y) ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ x ∈ Metric.ball x₀ r_x, ∀ u₁ v₁ : Fin 2 → ℝ,
        h (u, x) u₁ v₁ = ∑ i : Fin 2, fderiv ℝ (xbar u) x u₁ i * fderiv ℝ (xbar u) x v₁ i) :=
  exists_smooth_2d_flatCoords_of_coordCurvature_eq_zero hW hu₀x₀ hh hsymm hpos fun q hq ↦
    coordCurvature_eq_zero_of_coordRicci_eq_zero (Module.finrank_fin_fun ℝ)
      (((hh.contDiffAt (hW.mem_nhds hq)).comp q.2
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp))
      (Filter.eventually_of_mem ((hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq)
        fun y hy ↦ hsymm (q.1, y) hy)
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun v hv ↦ by
        by_contra hv0; exact (hpos q hq v hv0).ne' (hv v))
      (hric q hq)

end ParamFlat2D

/-! ### 4. Concrete One-Parameter Two-Dimensional Metric Witness -/

section Witness2D

/-- Smooth 1-parameter family of positive-definite Ricci-flat metrics on `Fin 2 → ℝ` given by
`h(u, x)(v, w) = exp(2 u) v₀ w₀ + v₁ w₁`. -/
def expMetric2D (q : ℝ × (Fin 2 → ℝ)) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  Real.exp (2 * q.1) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

theorem expMetric2D_def (q : ℝ × (Fin 2 → ℝ)) :
    expMetric2D q =
      Real.exp (2 * q.1) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by rfl

@[simp, grind =]
theorem expMetric2D_apply (q : ℝ × (Fin 2 → ℝ)) (v w : Fin 2 → ℝ) :
    expMetric2D q v w = Real.exp (2 * q.1) * (v 0 * w 0) + v 1 * w 1 := by
  simp only [expMetric2D_def, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- **Concrete 1-parameter 2D flattening witness.** The family `expMetric2D` varies nontrivially
with `u`, is smooth, symmetric, positive definite, and Ricci-flat on `ℝ × (Fin 2 → ℝ)`, and
admits jointly smooth flat coordinates and inverses around any `(u₀, x₀)`. -/
theorem expMetric2D_smooth_flatCoords_witness (u₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    expMetric2D (0, x₀) ≠ expMetric2D (1, x₀) ∧
      ∃ (δ r_x r_y : ℝ) (xbar x_of : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
        0 < δ ∧ 0 < r_x ∧ 0 < r_y ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ xbar q.1 q.2)
          (Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball x₀ r_x) ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) ↦ x_of q.1 q.2)
          (Set.Ioo (u₀ - δ) (u₀ + δ) ×ˢ Metric.ball 0 r_y) ∧
        (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), xbar u x₀ = 0) ∧
        (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ x ∈ Metric.ball x₀ r_x, x_of u (xbar u x) = x) ∧
        (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ y ∈ Metric.ball 0 r_y,
          x_of u y ∈ Metric.ball x₀ r_x ∧ xbar u (x_of u y) = y) ∧
        (∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ), ∀ x ∈ Metric.ball x₀ r_x, ∀ u₁ v₁ : Fin 2 → ℝ,
          expMetric2D (u, x) u₁ v₁ =
            ∑ i : Fin 2, fderiv ℝ (xbar u) x u₁ i * fderiv ℝ (xbar u) x v₁ i) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hval := congrArg (fun B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ ↦
      B (Pi.single 0 1) (Pi.single 0 1)) heq
    simp only [expMetric2D_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
      mul_one, mul_zero, add_zero] at hval
    have hlt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [Real.exp_zero] at hval
    linarith
  · have hh : ContDiffOn ℝ ∞ expMetric2D Set.univ :=
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
        contDiff_const).add contDiff_const).contDiffOn
    have hsymm : ∀ q ∈ (Set.univ : Set (ℝ × (Fin 2 → ℝ))), (expMetric2D q).toBilinForm.IsSymm :=
      fun _ _ ↦ ⟨fun v w ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          expMetric2D_apply, expMetric2D_apply, mul_comm (v 0), mul_comm (v 1)]⟩
    have hpos : ∀ q ∈ (Set.univ : Set (ℝ × (Fin 2 → ℝ))), ∀ v : Fin 2 → ℝ,
        v ≠ 0 → 0 < expMetric2D q v v := fun q _ v hv ↦ by
      rw [expMetric2D_apply]
      have hexp : 0 < Real.exp (2 * q.1) := Real.exp_pos _
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext i; fin_cases i <;> assumption)
        nlinarith [mul_self_pos.mpr hv1]
      · nlinarith [mul_pos hexp (mul_self_pos.mpr hv0), mul_self_nonneg (v 1)]
    have hric : ∀ q ∈ (Set.univ : Set (ℝ × (Fin 2 → ℝ))),
        coordRicci (fun x' ↦ expMetric2D (q.1, x')) q.2 = 0 := fun _ _ ↦
      coordRicci_eq_zero_of_coordCurvature_eq_zero (coordCurvature_eq_zero_of_eventually_const
        (Filter.Eventually.of_forall fun _ ↦ by ext v w; simp [expMetric2D_apply]))
    exact exists_smooth_2d_flatCoords_of_coordRicci_eq_zero isOpen_univ (Set.mem_univ (u₀, x₀))
      hh hsymm hpos hric

end Witness2D

end PseudoRiemannian

end
