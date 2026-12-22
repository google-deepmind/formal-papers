module

public import PaperLib.Geometry.Finsler.Randers

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Randers Spray Coefficients and $S$-Curvature

First and second vertical derivatives of a Randers norm (`hasFDerivAt_riemannianNorm`,
`hasFDerivAt_randersNorm`, `velDerivHalfSq_randersNorm`, `fundamentalTensor_randersNorm`), the
exact spray decomposition `G_F = G_α + (e_{00}/(2F) - s_0) y + α s^♯(y)`
(`sprayCoeff_randersMetric`), and Shen's Randers $S$-curvature formula
`S = (n + 1)(e_{00}/(2F) - s_0 - ρ_0)` (`sCurvature_randersMetric`) on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Vertical calculus**: `hasFDerivAt_riemannianNorm`, `hasFDerivAt_randersNorm`,
  `velDerivHalfSq_randersNorm`, `fundamentalTensor_randersNorm`.
- **Spray & $S$-curvature**: `sprayCoeff_randersMetric`, `sCurvature_randersMetric`,
  `sCurvature_randersMetric_zero_covector`.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *The Funk-Finsler Structure in the
  Constant Curvature Spaces*, arXiv:2502.16149 (2025) (source licensed under CC0 1.0).
-/

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

section Helpers

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev basisVec (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private lemma eq_sum_basisVec (v : Euc n) : v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma inner_eq_dotProduct (u v : Euc n) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private noncomputable def mulVecCLM (M : Matrix (Fin n) (Fin n) ℝ) : Euc n →L[ℝ] Euc n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [WithLp.ofLp_add, mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [WithLp.ofLp_smul, mulVec_smul] }

private lemma inner_mulVecCLM {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (u v : Euc n) :
    ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have hsymm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_mulVec, ← mulVec_transpose, hsymm,
    dotProduct_comm]

private lemma inner_mulVec_riemannian {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (u v : Euc n) : ⟪mulVecCLM A u, v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) :=
  inner_mulVecCLM hA u v

private lemma matrix_symm_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

end Helpers

end FinslerGeometry

public section

namespace FinslerGeometry

/-! ### 1. Vertical Derivatives and Fundamental Tensor of a Randers Norm -/

section VerticalCalculus

variable {n : ℕ}

/-- Fréchet derivative of `riemannianNorm A` at `y ≠ 0`:
`D_y α(y)(v) = (yᵀ A v) / α(y)`. -/
theorem hasFDerivAt_riemannianNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (riemannianNorm A)
      ((riemannianNorm A y)⁻¹ • innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp))) y := by
  have hα : 0 < riemannianNorm A y := riemannianNorm_pos hA hy
  have hq : 0 < y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (hy <| WithLp.ofLp_injective 2 ·)
  let q : Euc n → ℝ := fun v ↦ ⟪mulVecCLM A v, v⟫
  have hq_eq : (fun v ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) = q := funext fun v ↦ by
    simp only [q]; exact (inner_mulVec_riemannian hA v v).symm
  have hq_fd : HasFDerivAt q ((2 : ℝ) • innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp))) y := by
    have h1 := (mulVecCLM A).hasFDerivAt.inner ℝ (hasFDerivAt_id y)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply ℝ, smul_eq_mul, id_eq, mulVecCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_mulVecCLM hA y w, inner_mulVecCLM hA w y, dotProduct_mulVec, ← mulVec_transpose,
      matrix_symm_eq hA, dotProduct_comm]
    ring
  have hq_norm : (fun x ↦ Real.sqrt x) ∘ q = riemannianNorm A :=
    funext fun v ↦ by simp only [Function.comp_apply, riemannianNorm_apply, ← hq_eq]
  have hsqrt := (Real.hasDerivAt_sqrt hq.ne').comp_hasFDerivAt y hq_fd
  rw [hq_norm] at hsqrt
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, smul_eq_mul, riemannianNorm_apply]
  field_simp [hα.ne']

/-- Fréchet derivative of `randersNorm A b` at `y ≠ 0`:
`D_y F(y)(v) = (yᵀ A v) / α(y) + ⟪b, v⟫`. -/
theorem hasFDerivAt_randersNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (randersNorm A b)
      ((riemannianNorm A y)⁻¹ • innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp)) + innerSL ℝ b) y := by
  have heq : randersNorm A b = fun v ↦ riemannianNorm A v + innerSL ℝ b v :=
    funext fun v ↦ rfl
  rw [heq]; exact (hasFDerivAt_riemannianNorm hA hy).add (innerSL ℝ b).hasFDerivAt

/-- First vertical derivative of `½ F²`:
`velDerivHalfSq (fun _ w ↦ randersNorm A b w) x y = F(y) • D_y F(y)`. -/
theorem velDerivHalfSq_randersNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    velDerivHalfSq (fun (_ : EuclideanSpace ℝ (Fin n)) w ↦ randersNorm A b w) x y =
      randersNorm A b y •
        ((riemannianNorm A y)⁻¹ • innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp)) + innerSL ℝ b) := by
  have hF := hasFDerivAt_randersNorm hA b hy
  have hhs := ((hF.pow 2).const_mul (1 / 2 : ℝ)).fderiv
  change fderiv ℝ (halfSq (randersNorm A b)) y = _ at hhs
  rw [velDerivHalfSq_def, hhs]
  ext v; simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- **Randers Fundamental Tensor Formula.** For `A.PosDef` and `y ≠ 0`,
`g_y(u, v) = (ℓ u + ⟪b, u⟫)(ℓ v + ⟪b, v⟫) + (F(y)/α(y))(uᵀ A v - ℓ u * ℓ v)`,
where `α(y) = riemannianNorm A y` and `ℓ(w) = (yᵀ A w) / α(y)`. -/
theorem fundamentalTensor_randersNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    let αy := riemannianNorm A y
    let ℓu := y.ofLp ⬝ᵥ (A *ᵥ u.ofLp) / αy
    let ℓv := y.ofLp ⬝ᵥ (A *ᵥ v.ofLp) / αy
    fundamentalTensor (randersNorm A b) y u v =
      (ℓu + ⟪b, u⟫) * (ℓv + ⟪b, v⟫) +
        (randersNorm A b y / αy) * (u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) - ℓu * ℓv) := by
  intro αy ℓu ℓv
  have hα : 0 < αy := riemannianNorm_pos hA hy
  let L : Euc n → Euc n →L[ℝ] ℝ :=
    fun w : Euc n ↦ (riemannianNorm A w)⁻¹ • innerSL ℝ (WithLp.toLp 2 (A *ᵥ w.ofLp)) + innerSL ℝ b
  have hvel : fderiv ℝ (halfSq (randersNorm A b)) =ᶠ[𝓝 y]
      fun w ↦ randersNorm A b w • L w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with w hw
    exact velDerivHalfSq_randersNorm hA b 0 hw
  have hF_fd := hasFDerivAt_randersNorm hA b hy
  have hα_inv_fd : HasFDerivAt (fun w : Euc n ↦ (riemannianNorm A w)⁻¹)
      ((-(αy ^ 2)⁻¹) • ((riemannianNorm A y)⁻¹ •
        innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp)))) y := by
    have hc := (hasDerivAt_inv hα.ne').comp_hasFDerivAt y (hasFDerivAt_riemannianNorm hA hy)
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_smul, αy]
  have hM_fd : HasFDerivAt (fun w : Euc n ↦ innerSL ℝ (WithLp.toLp 2 (A *ᵥ w.ofLp)))
      ((innerSL ℝ (E := Euc n)).toContinuousLinearMap.comp (mulVecCLM A)) y :=
    (innerSL ℝ (E := Euc n)).hasFDerivAt.comp y (mulVecCLM A).hasFDerivAt
  have hL_fd : HasFDerivAt
      ((fun w : Euc n ↦ (riemannianNorm A w)⁻¹) •
        (fun w : Euc n ↦ innerSL ℝ (WithLp.toLp 2 (A *ᵥ w.ofLp))) +
        fun _ : Euc n ↦ innerSL ℝ b)
      ((riemannianNorm A y)⁻¹ •
          ((innerSL ℝ (E := Euc n)).toContinuousLinearMap.comp (mulVecCLM A)) +
        ((-(αy ^ 2)⁻¹) • ((riemannianNorm A y)⁻¹ •
          innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp)))).smulRight
            (innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp)))) y := by
    simpa only [add_zero] using (hα_inv_fd.smul hM_fd).add (hasFDerivAt_const (innerSL ℝ b) y)
  have hL_eq : (fun w : Euc n ↦ randersNorm A b w • L w) = randersNorm A b •
      ((fun w : Euc n ↦ (riemannianNorm A w)⁻¹) •
        (fun w : Euc n ↦ innerSL ℝ (WithLp.toLp 2 (A *ᵥ w.ofLp))) +
        fun _ : Euc n ↦ innerSL ℝ b) := rfl
  have hprod := (hF_fd.smul hL_fd).fderiv
  rw [fundamentalTensor_apply, hvel.fderiv_eq, hL_eq, hprod]
  have hAuv : ((innerSL ℝ (E := Euc n)).toContinuousLinearMap.comp (mulVecCLM A)) u v =
      u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := inner_mulVec_riemannian hA u v
  have hLy : ((fun w : Euc n ↦ (riemannianNorm A w)⁻¹) •
      (fun w : Euc n ↦ innerSL ℝ (WithLp.toLp 2 (A *ᵥ w.ofLp))) +
      fun _ : Euc n ↦ innerSL ℝ b) y =
      (riemannianNorm A y)⁻¹ • innerSL ℝ (WithLp.toLp 2 (A *ᵥ y.ofLp)) + innerSL ℝ b := rfl
  rw [hLy]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply ℝ, smul_eq_mul, inner_mulVecCLM hA, hAuv, inv_eq_one_div]
  have hα_ne : riemannianNorm A y ≠ 0 := hα.ne'
  dsimp only [ℓu, ℓv, αy]
  field_simp [hα_ne]; ring

end VerticalCalculus

/-! ### 2. Randers Spray Coefficients and $S$-Curvature Formula -/

section RandersSprayAndSCurvature

variable {n : ℕ}

/-- **Randers Spray Decomposition.**
For a smooth Randers metric `F = α + β` on an open set `U` (`hb_lt : covectorNormSq A b < 1`),
`sprayCoeff F x y = sprayCoeff α x y + P x y • y + Q x y`,
where `P x y = randersE A b x y y / (2 * F x y) - ⟪randersSVec A b x, y⟫` and
`Q x y = riemannianNorm (A x) y • randersSSharp A b x y`. -/
theorem sprayCoeff_randersMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    let F := randersMetric A b
    let α := fun z w ↦ riemannianNorm (A z) w
    let P := randersE A b x y y / (2 * F x y) - ⟪randersSVec A b x, y⟫
    let Q := α x y • randersSSharp A b x y
    sprayCoeff F x y = sprayCoeff α x y + P • y + Q := by
  intro F α P Q
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  have hFx : IsMinkowskiNorm (F x) := hF.2 x hx
  have hAx : (A x).PosDef := hA_pd x hx
  have hα_pos : 0 < α x y := riemannianNorm_pos hAx hy
  have hF_pos : 0 < F x y := hFx.pos_of_ne_zero hy
  have hF_eq_norm : F x = randersNorm (A x) (b x) := funext fun _ ↦ rfl
  let α₀ := α x y; let F₀ := F x y
  let ℓ : Euc n → ℝ := fun w ↦ y.ofLp ⬝ᵥ (A x *ᵥ w.ofLp) / α₀
  let ℓhat : Euc n → ℝ := fun w ↦ ℓ w + ⟪b x, w⟫
  have hℓ_y : ℓ y = α₀ := by
    dsimp only [ℓ, α₀, α]; rw [← sq_riemannianNorm hAx.posSemidef y]; field_simp [hα_pos.ne']
  have hℓhat_y : ℓhat y = F₀ := by
    dsimp only [ℓhat, F₀, F, randersMetric_apply, randersNorm_apply]; rw [hℓ_y]
  have hg_y : ∀ u v : Euc n, fundamentalTensor (F x) y u v =
      ℓhat u * ℓhat v + (F₀ / α₀) * (u.ofLp ⬝ᵥ (A x *ᵥ v.ofLp) - ℓ u * ℓ v) := fun u v ↦ by
    rw [hF_eq_norm]; exact fundamentalTensor_randersNorm hAx (b x) hy u v
  have hA_entry : ∀ i j, DifferentiableAt ℝ (fun z ↦ A z i j) x := by
    let evA (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact fun i j ↦
      (((evA i j).contDiff.comp_contDiffOn hA_cd).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp)
  have hbil_diff : ∀ u v : Euc n, DifferentiableAt ℝ (fun z ↦ u.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) x := by
    intro u v
    rw [show (fun z ↦ u.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) =
        fun z ↦ ∑ i : Fin n, ∑ j : Fin n, u i * v j * A z i j from funext fun z ↦ by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hA_entry i j).const_mul (u i * v j)
  have hbd : DifferentiableAt ℝ b x :=
    (hb_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hα_quad : ∀ w : Euc n,
      fderiv ℝ (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp)) x w =
        2 * (y.ofLp ⬝ᵥ (A x *ᵥ (riemannianChristoffel A x y w).ofLp)) := fun w ↦ by
    rw [metricCompat_riemannianChristoffel hU hA_cd hA_pd hx y y w]
    have hsym : (riemannianChristoffel A x y w).ofLp ⬝ᵥ (A x *ᵥ y.ofLp) =
        y.ofLp ⬝ᵥ (A x *ᵥ (riemannianChristoffel A x y w).ofLp) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, matrix_symm_eq hAx, dotProduct_comm]
    linarith
  have hα_z_fd : HasFDerivAt (fun z ↦ α z y)
      (LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ y.ofLp ⬝ᵥ (A x *ᵥ (riemannianChristoffel A x y w).ofLp) / α₀
          map_add' := fun w₁ w₂ ↦ by simp only [map_add, WithLp.ofLp_add, mulVec_add,
            dotProduct_add, add_div]
          map_smul' := fun r w ↦ by
            dsimp only
            rw [RingHom.id_apply, map_smul, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul,
              smul_eq_mul]; ring }) x := by
    let qz : Euc n → ℝ := fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp)
    have hqz_pos : 0 < qz x := by
      simpa only [qz, star_trivial] using
        hAx.dotProduct_mulVec_pos (hy <| WithLp.ofLp_injective 2 ·)
    have hsq := (Real.hasDerivAt_sqrt hqz_pos.ne').comp_hasFDerivAt x (hbil_diff y y).hasFDerivAt
    have hq_norm : (fun x ↦ Real.sqrt x) ∘ qz = fun z ↦ α z y := rfl
    rw [hq_norm] at hsq
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hα_quad w]
    have hα0 : Real.sqrt (qz x) = α₀ := rfl
    rw [hα0]; field_simp [hα_pos.ne']
  have hDα_val : ∀ w : Euc n,
      fderiv ℝ (fun z ↦ α z y) x w =
        y.ofLp ⬝ᵥ (A x *ᵥ (riemannianChristoffel A x y w).ofLp) / α₀ := fun w ↦ by
    rw [hα_z_fd.fderiv]; rfl
  have heqF : (fun z ↦ F z y) = (fun z ↦ α z y) + (innerSL ℝ y) ∘ b := funext fun z ↦ by
    simp [F, α, randersMetric_apply, randersNorm_apply, real_inner_comm]
  have hDF_val : ∀ w : Euc n,
      fderiv ℝ (fun z ↦ F z y) x w =
        fderiv ℝ (fun z ↦ α z y) x w + ⟪fderiv ℝ b x w, y⟫ := fun w ↦ by
    have hsum := hα_z_fd.add ((innerSL ℝ y).hasFDerivAt.comp x hbd.hasFDerivAt)
    rw [heqF, hsum.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ,
      real_inner_comm y]
    rw [hα_z_fd.fderiv]
  have hF_d : DifferentiableAt ℝ (fun z ↦ F z y) x := by
    rw [heqF]
    exact hα_z_fd.differentiableAt.add ((innerSL ℝ y).differentiableAt.comp x hbd)
  have hpos_val : ∀ w : Euc n,
      posDerivHalfSq F x y w = F₀ * fderiv ℝ (fun z ↦ F z y) x w := fun w ↦ by
    have hhs := ((hF_d.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ (halfSq (fun z ↦ F z y)) x = _ at hhs
    rw [posDerivHalfSq_apply, show (fun z ↦ halfSq (F z) y) = halfSq (fun z ↦ F z y) from rfl, hhs]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    change (1 / 2 : ℝ) * (2 * F₀ ^ (2 - 1) * fderiv ℝ (fun z ↦ F z y) x w) = _
    ring
  have hev_vel : ∀ v : Euc n, (fun z ↦ velDerivHalfSq F z y v) =ᶠ[𝓝 x]
      fun z ↦ F z y * ((y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) / α z y + ⟪b z, v⟫) := fun v ↦ by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hvz : velDerivHalfSq F z y =
        velDerivHalfSq (fun (_ : Euc n) w ↦ randersNorm (A z) (b z) w) z y := rfl
    rw [hvz, velDerivHalfSq_randersNorm (hA_pd z hz) (b z) z hy]
    simp only [smul_apply, add_apply, innerSL_apply_apply ℝ, smul_eq_mul,
      inner_mulVecCLM (hA_pd z hz) y v]
    change F z y * ((α z y)⁻¹ * (y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) + ⟪b z, v⟫) = _
    rw [div_eq_inv_mul]
  have hvel_diff : DifferentiableAt ℝ (fun z ↦ velDerivHalfSq F z y) x := by
    let g_clm : Euc n → (Euc n →L[ℝ] ℝ) := fun z ↦
      F z y • ((riemannianNorm (A z) y)⁻¹ •
        innerSL ℝ (WithLp.toLp 2 (A z *ᵥ y.ofLp)) + innerSL ℝ (b z))
    have hev_g : (fun z ↦ velDerivHalfSq F z y) =ᶠ[𝓝 x] g_clm := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact velDerivHalfSq_randersNorm (hA_pd z hz) (b z) z hy
    rw [hev_g.differentiableAt_iff]
    have hαi_d : DifferentiableAt ℝ (fun z ↦ (α z y)⁻¹) x :=
      hα_z_fd.differentiableAt.inv hα_pos.ne'
    have hA_mv : DifferentiableAt ℝ (fun z ↦ innerSL ℝ (WithLp.toLp 2 (A z *ᵥ y.ofLp))) x := by
      have heq : (fun z ↦ innerSL ℝ (WithLp.toLp 2 (A z *ᵥ y.ofLp))) =
          fun z ↦ ∑ i : Fin n, (∑ j : Fin n, A z i j * y j) • innerSL ℝ (basisVec i) :=
        funext fun z ↦ by
          ext w
          simp only [innerSL_apply_apply ℝ, sum_apply, smul_apply, smul_eq_mul]
          conv_lhs => rw [eq_sum_basisVec (WithLp.toLp 2 (A z *ᵥ y.ofLp)), sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left]; congr 1
      rw [heq]
      exact DifferentiableAt.fun_sum fun i _ ↦
        (DifferentiableAt.fun_sum fun j _ ↦ (hA_entry i j).mul_const (y j)).smul_const _
    have hb_d : DifferentiableAt ℝ (fun z ↦ innerSL ℝ (b z)) x :=
      (innerSL ℝ (E := Euc n)).differentiableAt.comp x hbd
    exact hF_d.smul ((hαi_d.smul hA_mv).add hb_d)
  have hDx_vel : ∀ v : Euc n, fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y v =
      fderiv ℝ (fun z ↦ F z y) x y * ℓhat v + F₀ * (
        (fderiv ℝ (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) x y / α₀ -
          (y.ofLp ⬝ᵥ (A x *ᵥ v.ofLp)) * fderiv ℝ (fun z ↦ α z y) x y / α₀ ^ 2) +
        ⟪fderiv ℝ b x y, v⟫) := fun v ↦ by
    have hev := hev_vel v
    have hq_inv : HasFDerivAt (fun z ↦ (α z y)⁻¹)
        (-(α₀ ^ 2)⁻¹ • fderiv ℝ (fun z ↦ α z y) x) x :=
      ((hasDerivAt_inv hα_pos.ne').comp_hasFDerivAt x
        hα_z_fd.differentiableAt.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul, α₀])
    have hdiv_fd : HasFDerivAt (fun z ↦ (y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) / α z y)
        ((α₀ ^ 2)⁻¹ • (α₀ • fderiv ℝ (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) x -
          (y.ofLp ⬝ᵥ (A x *ᵥ v.ofLp)) • fderiv ℝ (fun z ↦ α z y) x)) x := by
      rw [show (fun z ↦ (y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) / α z y) =
          (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) * fun z ↦ (α z y)⁻¹ from
        funext fun z ↦ div_eq_mul_inv _ _]
      refine ((hbil_diff y v).hasFDerivAt.mul hq_inv).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, inv_eq_one_div]
      dsimp only [α₀]; field_simp [hα_pos.ne']; ring
    have hbv_fd := (innerSL ℝ v).hasFDerivAt.comp x hbd.hasFDerivAt
    have hfd_v := (hF_d.hasFDerivAt.mul (hdiv_fd.add hbv_fd)).fderiv
    have heval := DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      hvel_diff.hasFDerivAt).fderiv y
    change fderiv ℝ (fun z ↦ velDerivHalfSq F z y v) x y =
      fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y v at heval
    have hmul_eq : (fun z ↦ F z y * (y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp) / α z y + ⟪b z, v⟫)) =
        (fun z ↦ F z y) * ((fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ v.ofLp) / α z y) + (innerSL ℝ v) ∘ b) :=
      funext fun z ↦ by simp [real_inner_comm]
    rw [← heval, hev.fderiv_eq, hmul_eq, hfd_v]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Pi.add_apply, Function.comp_apply, smul_eq_mul, innerSL_apply_apply ℝ]
    rw [real_inner_comm (b x) v, real_inner_comm (fderiv ℝ b x y) v]
    dsimp only [ℓhat, ℓ, F₀, α₀]
    simp only [inv_eq_one_div]
    field_simp [(riemannianNorm_pos hAx hy).ne']; ring
  have hrhs_eq : ∀ v : Euc n, sprayRHS F x y v =
      fundamentalTensor (F x) y ((2 : ℝ) • (sprayCoeff α x y + P • y + Q)) v := fun v ↦ by
    have h2G : (2 : ℝ) • sprayCoeff α x y = riemannianChristoffel A x y y := by
      rw [sprayCoeff_riemannianMetric hU hA_cd hA_pd hx y, smul_smul]; norm_num
    have hDα_y : fderiv ℝ (fun z ↦ α z y) x y = ℓ (riemannianChristoffel A x y y) := by
      rw [hDα_val y]
    have hDα_v : fderiv ℝ (fun z ↦ α z y) x v = ℓ (riemannianChristoffel A x y v) := by
      rw [hDα_val v]
    have hmc := metricCompat_riemannianChristoffel hU hA_cd hA_pd hx y v y
    have hG_Gbar : fundamentalTensor (F x) y ((2 : ℝ) • sprayCoeff α x y) v =
        ℓhat (riemannianChristoffel A x y y) * ℓhat v +
          (F₀ / α₀) * ((riemannianChristoffel A x y y).ofLp ⬝ᵥ (A x *ᵥ v.ofLp) -
            ℓ (riemannianChristoffel A x y y) * ℓ v) := by
      rw [h2G, hg_y]
    have hG_Py : fundamentalTensor (F x) y ((2 : ℝ) • (P • y)) v =
        (randersE A b x y y - 2 * F₀ * ⟪randersSVec A b x, y⟫) * ℓhat v := by
      have hgy : fundamentalTensor (F x) y y v = F₀ * ℓhat v := by
        rw [hg_y, hℓhat_y, hℓ_y]
        have hsub : y.ofLp ⬝ᵥ (A x *ᵥ v.ofLp) - α₀ * ℓ v = 0 := by
          dsimp only [ℓ]; field_simp [(show α₀ ≠ 0 from hα_pos.ne')]; ring
        rw [hsub, mul_zero, add_zero]
      rw [smul_smul, map_smul, smul_apply, smul_eq_mul, hgy]
      dsimp only [P]; field_simp [hF_pos.ne']; ring
    have hG_Q : fundamentalTensor (F x) y ((2 : ℝ) • Q) v =
        2 * α₀ * ⟪randersSVec A b x, y⟫ * ℓhat v + 2 * F₀ * randersS A b x v y := by
      have hQ_y : ℓ (randersSSharp A b x y) = 0 := by
        dsimp only [ℓ]; rw [dotProduct_mulVec_randersSSharp hAx, randersS_self, zero_div]
      have hQ_b : ⟪b x, randersSSharp A b x y⟫ = ⟪randersSVec A b x, y⟫ :=
        (inner_randersSVec_eq_inner_randersSSharp hAx y).symm
      have hQ_v : (randersSSharp A b x y).ofLp ⬝ᵥ (A x *ᵥ v.ofLp) = randersS A b x v y := by
        rw [dotProduct_mulVec, ← mulVec_transpose, matrix_symm_eq hAx, dotProduct_comm,
          dotProduct_mulVec_randersSSharp hAx]
      rw [map_smul, smul_apply, smul_eq_mul]
      dsimp only [Q]
      rw [map_smul, smul_apply, smul_eq_mul, hg_y, show ℓhat (randersSSharp A b x y) =
          ⟪randersSVec A b x, y⟫ by dsimp only [ℓhat]; rw [hQ_y, zero_add, hQ_b],
        hQ_y, zero_mul, sub_zero, hQ_v]
      dsimp only [α₀]; field_simp [hα_pos.ne']
    have hE_yy : randersE A b x y y =
        covDerivOneForm A b x y y + 2 * ⟪b x, y⟫ * ⟪randersSVec A b x, y⟫ := by
      rw [randersE_apply, randersR_apply]; ring
    have hS_eq : randersS A b x v y =
        (1 / 2 : ℝ) * (⟪fderiv ℝ b x y, v⟫ - ⟪fderiv ℝ b x v, y⟫) := by
      rw [randersS_apply, covDerivOneForm_apply, covDerivOneForm_apply,
        riemannianChristoffel_symm A x v y]; ring
    have hF₀_eq : F₀ = α₀ + ⟪b x, y⟫ := by
      rw [show F₀ = randersMetric A b x y from rfl, randersMetric_apply, randersNorm_apply]
    rw [smul_add, smul_add, map_add, map_add, add_apply, add_apply, hG_Gbar, hG_Py, hG_Q,
      hE_yy, sprayRHS_apply, hDx_vel v, hpos_val v, hDF_val y, hDF_val v, hDα_y, hDα_v, hmc,
      riemannianChristoffel_symm A x v y, covDerivOneForm_apply, hS_eq, hF₀_eq]
    have hr : riemannianNorm (A x) y ≠ 0 := (riemannianNorm_pos hAx hy).ne'
    dsimp only [α₀, α, ℓhat, ℓ]
    field_simp [hr]
    ring
  have hdiff : (2 : ℝ) • sprayCoeff F x y - (2 : ℝ) • (sprayCoeff α x y + P • y + Q) = 0 := by
    by_contra h0
    exact (hFx.fundamentalTensor_pos hy h0).ne' <| by
      have hsp := fundamentalTensor_two_smul_sprayCoeff (F := F) hFx hy
      change fundamentalTensor (F x) y ((2 : ℝ) • sprayCoeff F x y -
          (2 : ℝ) • (sprayCoeff α x y + P • y + Q))
          ((2 : ℝ) • sprayCoeff F x y - (2 : ℝ) • (sprayCoeff α x y + P • y + Q)) = 0
      simp only [map_sub, sub_apply, hsp, hrhs_eq, sub_self]
  have h1 := congrArg ((1 / 2 : ℝ) • ·) (sub_eq_zero.mp hdiff)
  conv at h1 => lhs; rw [smul_smul]
  conv at h1 => rhs; rw [smul_smul]
  rwa [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at h1

private lemma contDiffOn_covectorNormSq
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ covectorNormSq (A z) (b z)) U := by
  let evA (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hA_entry : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ A z i j) U :=
    fun i j ↦ (evA i j).contDiff.comp_contDiffOn hA_cd
  let hmCLM : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hAinv_entry : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ (A z)⁻¹ i j) U := fun i j ↦ by
    have hd := (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn hA_cd
    rw [show (fun z ↦ (A z)⁻¹ i j) = fun z ↦
        (A z).det⁻¹ * ((A z).updateRow j (Pi.single i (1 : ℝ))).det from funext fun z ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        Matrix.adjugate_apply]]
    refine (hd.inv fun z hz ↦ (hA_pd z hz).det_pos.ne').mul
      ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn ?_)
    rw [show (fun z ↦ (A z).updateRow j (Pi.single i (1 : ℝ))) =
        hmCLM ∘ fun z a c ↦ (A z).updateRow j (Pi.single i (1 : ℝ)) a c from
      funext fun z ↦ by ext a c; simp [hmCLM]]
    refine hmCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr fun c ↦ ?_)
    by_cases ha : a = j
    · subst ha; simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simpa only [Matrix.updateRow_ne ha] using hA_entry a c
  have hb_entry : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ b z i) U :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hb_cd
  rw [show (fun z ↦ covectorNormSq (A z) (b z)) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, b z i * ((A z)⁻¹ i j * b z j) from funext fun z ↦ by
    simp only [covectorNormSq_apply, dotProduct, mulVec, Finset.mul_sum]]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (hb_entry i).mul ((hAinv_entry i j).mul (hb_entry j))

/-- **Randers $S$-Curvature Formula.** For `n ≥ 2` and a smooth Randers metric `F = α + β`
on an open set `U` (`covectorNormSq A b < 1`),
`sCurvature F x y = (n + 1) * (e_{00} / (2 * F) - s_0 - ρ_0)`,
where `ρ(z) = (1 / 2) * log (1 - covectorNormSq (A z) (b z))` and `ρ_0 = fderiv ℝ ρ x y`. -/
theorem sCurvature_randersMetric (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    let F := randersMetric A b
    let e00 := randersE A b x y y
    let s0 := ⟪randersSVec A b x, y⟫
    let rho0 := fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z))) x y
    sCurvature F x y = ((n : ℝ) + 1) * (e00 / (2 * F x y) - s0 - rho0) := by
  intro F e00 s0 rho0
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  have hFx : IsMinkowskiNorm (F x) := hF.2 x hx
  have hAx : (A x).PosDef := hA_pd x hx
  let α : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  have hα := isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd
  let Pfn : Euc n → ℝ := fun w ↦ randersE A b x w w / (2 * F x w) - ⟪randersSVec A b x, w⟫
  let Qfn : Euc n → Euc n := fun w ↦ α x w • randersSSharp A b x w
  have hsp_eq : sprayCoeff F x =ᶠ[𝓝 y] fun w ↦ sprayCoeff α x w + Pfn w • w + Qfn w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with w hw
    exact sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hw
  have hP_cd : ContDiffOn ℝ ∞ Pfn ({(0 : Euc n)}ᶜ : Set _) := by
    have he_cd : ContDiffOn ℝ ∞ (fun w : Euc n ↦ randersE A b x w w) ({(0 : Euc n)}ᶜ : Set _) :=
      (((randersE A b x).contDiff.clm_apply contDiff_id).contDiffOn)
    have hden_cd : ContDiffOn ℝ ∞ (fun w : Euc n ↦ 2 * F x w) ({(0 : Euc n)}ᶜ : Set _) :=
      contDiffOn_const.mul hFx.contDiffOn
    have hden_ne : ∀ w ∈ ({(0 : Euc n)}ᶜ : Set _), 2 * F x w ≠ 0 :=
      fun w hw ↦ mul_ne_zero two_ne_zero (hFx.pos_of_ne_zero hw).ne'
    exact (he_cd.div hden_cd hden_ne).sub (innerSL ℝ (randersSVec A b x)).contDiff.contDiffOn
  have hP_diff : DifferentiableAt ℝ Pfn y :=
    (hP_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hP_hom : LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : Euc n)}ᶜ : Set _) Pfn := by
    intro w hw t ht
    have hFt : F x (t • w) = t * F x w := hFx.smul_pos ht w
    have hFt_ne : F x w ≠ 0 := (hFx.pos_of_ne_zero hw).ne'
    dsimp only [Pfn]
    have h1 : randersE A b x (t • w) (t • w) = t * t * randersE A b x w w := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [h1, real_inner_smul_right, hFt, Real.rpow_one, smul_eq_mul]
    field_simp [ht.ne', hFt_ne]
  have hP_euler : fderiv ℝ Pfn y y = Pfn y :=
    (hP_hom.fderiv_apply_self_real hy hP_diff).trans (one_mul _)
  have hQ_diff : DifferentiableAt ℝ Qfn y := by
    have hα_d : DifferentiableAt ℝ (α x) y :=
      ((hα.2 x hx).contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
        (by simp)
    exact hα_d.smul (randersSSharp A b x).differentiableAt
  have hGα_d : DifferentiableAt ℝ (sprayCoeff α x) y :=
    ((hα.contDiffOn_sprayCoeff hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hPy_d : DifferentiableAt ℝ (fun w ↦ Pfn w • w) y := hP_diff.smul differentiableAt_id
  have hN_eq : nonlinearConn F x y =
      nonlinearConn α x y + fderiv ℝ (fun w ↦ Pfn w • w) y + fderiv ℝ Qfn y := by
    have hsum : (fun w ↦ sprayCoeff α x w + Pfn w • w + Qfn w) =
        (sprayCoeff α x + fun w ↦ Pfn w • w) + Qfn := rfl
    rw [nonlinearConn_def, hsp_eq.fderiv_eq, hsum,
      ((hGα_d.hasFDerivAt.add hPy_d.hasFDerivAt).add hQ_diff.hasFDerivAt).fderiv]; rfl
  have hPy_tr : ∑ m : Fin n, fderiv ℝ (fun w ↦ Pfn w • w) y (basisVec m) m =
      ((n : ℝ) + 1) * Pfn y := by
    have hfd := (hP_diff.hasFDerivAt.smul (hasFDerivAt_id y)).fderiv
    change fderiv ℝ (fun w ↦ Pfn w • w) y = _ at hfd
    rw [hfd]
    have hbm : ∀ m : Fin n, (basisVec m).ofLp m = 1 := fun m ↦ by
      simp [basisVec, EuclideanSpace.single]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id_eq]
    simp_rw [hbm, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hy_exp : ∑ m : Fin n, fderiv ℝ Pfn y (basisVec m) * y.ofLp m = fderiv ℝ Pfn y y := by
      conv_rhs => arg 2; rw [eq_sum_basisVec y]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hy_exp, hP_euler]; ring
  have hQ_tr : ∑ m : Fin n, fderiv ℝ Qfn y (basisVec m) m = 0 := by
    have hα_fd := hasFDerivAt_riemannianNorm hAx hy
    have hfd := (hα_fd.smul (randersSSharp A b x).hasFDerivAt).fderiv
    change fderiv ℝ Qfn y = _ at hfd
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply ℝ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_mulVecCLM hAx y, Finset.sum_add_distrib]
    have ht1 : ∑ m : Fin n, α x y * (randersSSharp A b x (basisVec m)).ofLp m = 0 := by
      rw [← Finset.mul_sum]
      have hss : ∑ m : Fin n, (randersSSharp A b x (basisVec m)).ofLp m = 0 := by
        simp_rw [randersSSharp_apply]
        have hinvT : (A x)⁻¹ᵀ = (A x)⁻¹ := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.posDef_inv_iff.mpr hAx).isHermitian.eq
        have hskew : ∑ m : Fin n, ∑ h : Fin n,
            (A x)⁻¹ m h * randersS A b x (basisVec h) (basisVec m) =
            -(∑ m : Fin n, ∑ h : Fin n,
              (A x)⁻¹ m h * randersS A b x (basisVec h) (basisVec m)) := by
          calc ∑ m : Fin n, ∑ h : Fin n,
                (A x)⁻¹ m h * randersS A b x (basisVec h) (basisVec m)
              = ∑ h : Fin n, ∑ m : Fin n,
                  (A x)⁻¹ m h * randersS A b x (basisVec h) (basisVec m) := Finset.sum_comm
            _ = ∑ h : Fin n, ∑ m : Fin n,
                  -((A x)⁻¹ h m * randersS A b x (basisVec m) (basisVec h)) := by
                refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
                rw [show (A x)⁻¹ m h = (A x)⁻¹ h m from congrFun (congrFun hinvT h) m,
                  randersS_skew A b x (basisVec h) (basisVec m)]; ring
            _ = -(∑ h : Fin n, ∑ m : Fin n,
                  (A x)⁻¹ h m * randersS A b x (basisVec m) (basisVec h)) := by
                simp only [Finset.sum_neg_distrib]
        linarith
      rw [hss, mul_zero]
    have ht2 : ∑ m : Fin n, (riemannianNorm (A x) y)⁻¹ *
        (y.ofLp ⬝ᵥ (A x *ᵥ (basisVec m).ofLp)) * (randersSSharp A b x y).ofLp m = 0 := by
      have hsum : ∑ m : Fin n, (riemannianNorm (A x) y)⁻¹ *
            (y.ofLp ⬝ᵥ (A x *ᵥ (basisVec m).ofLp)) * (randersSSharp A b x y).ofLp m =
          (riemannianNorm (A x) y)⁻¹ *
            (y.ofLp ⬝ᵥ (A x *ᵥ (randersSSharp A b x y).ofLp)) := by
        conv_rhs => rw [eq_sum_basisVec (randersSSharp A b x y)]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul, dotProduct_sum,
          dotProduct_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum, dotProduct_mulVec_randersSSharp hAx, randersS_self, mul_zero]
    change (∑ m : Fin n, riemannianNorm (A x) y * (randersSSharp A b x (basisVec m)).ofLp m) +
      (∑ m : Fin n, (riemannianNorm (A x) y)⁻¹ * (y.ofLp ⬝ᵥ (A x *ᵥ (basisVec m).ofLp)) *
        (randersSSharp A b x y).ofLp m) = 0
    rw [show riemannianNorm (A x) y = α x y from rfl, ht1, ht2, add_zero]
  have hdiv_eq : sprayDiv F x y = sprayDiv α x y + ((n : ℝ) + 1) * Pfn y := by
    rw [sprayDiv_apply, sprayDiv_apply, hN_eq]
    simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib, hPy_tr, hQ_tr, add_zero]
  have hcov_cd : ContDiffOn ℝ ∞ (fun z ↦ covectorNormSq (A z) (b z)) U :=
    contDiffOn_covectorNormSq hA_cd hb_cd hA_pd
  have h1c_pos : ∀ z ∈ U, 0 < 1 - covectorNormSq (A z) (b z) := fun z hz ↦ by
    linarith [hb_lt z hz]
  have hdet_pos : ∀ z ∈ U, 0 < Real.sqrt (A z).det :=
    fun z hz ↦ Real.sqrt_pos.mpr (hA_pd z hz).det_pos
  have hσ_pos : ∀ z ∈ U, 0 < busemannHausdorffSigma (F z) := fun z hz ↦ by
    rw [show F z = randersNorm (A z) (b z) from rfl,
      busemannHausdorffSigma_randersNorm hn (hA_pd z hz) (hb_lt z hz)]
    exact mul_pos (Real.rpow_pos_of_pos (h1c_pos z hz) _) (hdet_pos z hz)
  have h1c_cd : ContDiffOn ℝ 1 (fun z ↦ 1 - covectorNormSq (A z) (b z)) U :=
    ((contDiffOn_const.sub hcov_cd).of_le (by simp))
  have hdet_cd : ContDiffOn ℝ 1 (fun z ↦ Real.sqrt (A z).det) U :=
    (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn hA_cd).of_le
      (by simp)).sqrt fun z hz ↦ (hA_pd z hz).det_pos.ne'
  have hσ_cd : ContDiffOn ℝ 1 (fun z ↦ busemannHausdorffSigma (F z)) U := by
    have hpow : ContDiffOn ℝ 1
        (fun z ↦ Real.exp ((((n : ℝ) + 1) / 2) * Real.log (1 - covectorNormSq (A z) (b z)))) U :=
      (contDiffOn_const.mul (h1c_cd.log fun z hz ↦ (h1c_pos z hz).ne')).exp
    refine (hpow.mul hdet_cd).congr fun z hz ↦ ?_
    change busemannHausdorffSigma (randersNorm (A z) (b z)) = Real.exp _ * _
    rw [busemannHausdorffSigma_randersNorm hn (hA_pd z hz) (hb_lt z hz),
      Real.rpow_def_of_pos (h1c_pos z hz), mul_comm (Real.log _)]
  have hlog_eq : (fun z ↦ Real.log (busemannHausdorffSigma (F z))) =ᶠ[𝓝 x]
      fun z ↦ ((n : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z))) +
        Real.log (Real.sqrt (A z).det) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [show F z = randersNorm (A z) (b z) from rfl,
      busemannHausdorffSigma_randersNorm hn (hA_pd z hz) (hb_lt z hz),
      Real.log_mul (Real.rpow_pos_of_pos (h1c_pos z hz) _).ne' (hdet_pos z hz).ne',
      Real.log_rpow (h1c_pos z hz)]
    ring
  have hρ_d : DifferentiableAt ℝ
      (fun z ↦ (1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z))) x :=
    ((contDiffOn_const.mul (h1c_cd.log fun z hz ↦ (h1c_pos z hz).ne')).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hlogdet_d : DifferentiableAt ℝ (fun z ↦ Real.log (Real.sqrt (A z).det)) x :=
    ((hdet_cd.log fun z hz ↦ (hdet_pos z hz).ne').contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hlogσ_fd : fderiv ℝ (fun z ↦ Real.log (busemannHausdorffSigma (F z))) x y =
      ((n : ℝ) + 1) * rho0 + fderiv ℝ (fun z ↦ Real.log (Real.sqrt (A z).det)) x y := by
    have hfsum : (fun z ↦ ((n : ℝ) + 1) *
          ((1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z))) +
          Real.log (Real.sqrt (A z).det)) =
        (fun z ↦ ((n : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z)))) +
          fun z ↦ Real.log (Real.sqrt (A z).det) := rfl
    rw [hlog_eq.fderiv_eq, hfsum,
      ((hρ_d.hasFDerivAt.const_mul ((n : ℝ) + 1)).add hlogdet_d.hasFDerivAt).fderiv]
    simp [rho0]
  rw [sCurvature_eq_sCurvatureWith, sCurvatureWith_eq_sprayDiv_sub hU hF hσ_cd hσ_pos hx hy,
    hdiv_eq, hlogσ_fd, sprayDiv_riemannianMetric hU hA_cd hA_pd hx hy]
  dsimp only [Pfn, e00, s0, rho0]; ring

/-- When the drift `1`-form vanishes (`b = 0`), `sCurvature (randersMetric A 0) x y = 0`. -/
theorem sCurvature_randersMetric_zero_covector (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sCurvature (randersMetric A (fun _ ↦ 0)) x y = 0 := by
  have hb_lt : ∀ z ∈ U, covectorNormSq (A z) 0 < 1 := fun _ _ ↦ by
    rw [covectorNormSq_zero]; norm_num
  rw [sCurvature_randersMetric hn hU hA_cd contDiffOn_const hA_pd hb_lt hx hy]
  have hcov : ∀ z, randersR A (fun _ ↦ (0 : Euc n)) z y y = 0 := fun z ↦ by
    have hz : fderiv ℝ (fun _ : Euc n ↦ (0 : Euc n)) z = 0 := fderiv_const_apply (0 : Euc n)
    simp [randersR_apply, covDerivOneForm_apply, hz]
  have he0 : randersE A (fun _ ↦ (0 : Euc n)) x y y = 0 := by
    simp [randersE_apply, hcov x]
  have hs0 : randersSVec A (fun _ ↦ (0 : Euc n)) x = 0 := by
    ext j; simp [randersSVec_apply]
  have hρ0 : fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) 0)) x y = 0 := by
    simp
  rw [he0, hs0, inner_zero_left, hρ0]; ring

end RandersSprayAndSCurvature

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vanishing Randers $S$-curvature witness on `ℝ²`: for `A ≡ 1` and radial
`1`-form `b(x) = (1/2) x` on the unit ball `Metric.ball 0 1`, `sCurvature F 0 y = (3 / 4) ‖y‖`
for all `y ≠ 0`. -/
theorem sCurvature_randersMetric_witness :
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    ∀ y ≠ (0 : EuclideanSpace ℝ (Fin 2)),
      sCurvature (randersMetric A b) 0 y = (3 / 4 : ℝ) * ‖y‖ := by
  intro A b y hy
  let U : Set (Euc 2) := Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : Euc 2) ∈ U := by simp [U]
  have hA_cd : ContDiffOn ℝ ∞ A U := contDiffOn_const
  have hb_cd : ContDiffOn ℝ ∞ b U := (contDiff_const_smul (1 / 2 : ℝ)).contDiffOn
  have hA_pd : ∀ x ∈ U, (A x).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1 := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have h1 : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 2 : ℝ) • x) =
        (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      rw [covectorNormSq_one, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    rw [show A x = 1 from rfl, show b x = (1 / 2 : ℝ) • x from rfl, h1]
    nlinarith [norm_nonneg x]
  rw [sCurvature_randersMetric (by omega) hU hA_cd hb_cd hA_pd hb_lt h0U hy]
  have hb0 : b 0 = 0 := smul_zero _
  have hdb0 : fderiv ℝ b 0 = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) :=
    (((hasFDerivAt_id (0 : Euc 2)).const_smul (1 / 2 : ℝ)).fderiv)
  have he00 : randersE A b 0 y y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    simp only [randersE_apply, randersR_apply, covDerivOneForm_apply, hb0, inner_zero_left,
      zero_mul, add_zero, sub_zero, hdb0, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hs0 : randersSVec A b 0 = 0 := by
    ext j; simp [randersSVec_apply, hb0]
  have hF0 : randersMetric A b 0 y = ‖y‖ := by
    rw [randersMetric_apply, randersNorm_apply, show A 0 = 1 from rfl, riemannianNorm_one, hb0,
      inner_zero_left, add_zero]
  have hρ0 : fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z))) 0 y =
      0 := by
    have hcov_eq : (fun z : Euc 2 ↦ (1 / 2 : ℝ) * Real.log (1 - covectorNormSq (A z) (b z))) =
        fun z ↦ (1 / 2 : ℝ) * Real.log (1 - (1 / 4 : ℝ) * ‖z‖ ^ 2) := funext fun z ↦ by
      dsimp only [A, b]
      rw [covectorNormSq_one, norm_smul, Real.norm_of_nonneg (by norm_num)]; congr 2; ring
    have hsq : HasFDerivAt (fun z : Euc 2 ↦ ‖z‖ ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := (hasFDerivAt_id (0 : Euc 2)).inner ℝ (hasFDerivAt_id (0 : Euc 2))
      have heq : (fun z : Euc 2 ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
      rw [heq]; refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)
    have hn_fd : HasFDerivAt (fun z : Euc 2 ↦ 1 - (1 / 4 : ℝ) * ‖z‖ ^ 2)
        (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h0 : HasFDerivAt (fun z : Euc 2 ↦ (1 : ℝ) - (1 / 4 : ℝ) * ‖z‖ ^ 2)
          ((0 : Euc 2 →L[ℝ] ℝ) - (1 / 4 : ℝ) • (0 : Euc 2 →L[ℝ] ℝ)) 0 :=
        (hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub (hsq.const_mul (1 / 4 : ℝ))
      exact h0.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hlog : HasFDerivAt (fun z : Euc 2 ↦ (1 / 2 : ℝ) * Real.log (1 - (1 / 4 : ℝ) * ‖z‖ ^ 2))
        ((1 / 2 : ℝ) • (1 - (1 / 4 : ℝ) * ‖(0 : Euc 2)‖ ^ 2)⁻¹ • (0 : Euc 2 →L[ℝ] ℝ)) 0 :=
      ((Real.hasDerivAt_log (by norm_num :
        (1 - (1 / 4 : ℝ) * ‖(0 : Euc 2)‖ ^ 2) ≠ 0)).comp_hasFDerivAt (0 : Euc 2) hn_fd).const_mul
          (1 / 2 : ℝ)
    rw [hcov_eq, hlog.fderiv]; simp
  rw [he00, hs0, inner_zero_left, hF0, hρ0]
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hyn]; ring

end Witnesses

end FinslerGeometry
