module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Planar Curvature Isometry and Reparametrization Invariance

Bridges planar differential geometry on `EuclideanSpace ℝ (Fin 2)` with complex turning integrals
on `ℂ` via the canonical real-linear isometry `planarToComplex`, defines the orientation sign
`planarIsometrySign` of a planar isometry, and establishes full isometry invariance and `C²`
reparametrization invariance of planar signed curvature and its line integral under standard Lean
axioms.

## Main declarations

* `EuclideanGeometry.planarToComplex`: canonical linear isometry
  `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
* `EuclideanGeometry.turningIntegral_planarToComplex_comp`: identification of complex
  `TauCeti.turningIntegral` with `∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖`.
* `EuclideanGeometry.planarIsometrySign`: orientation sign `±1` of any planar isometry, proved
  equal to the determinant of its Mazur–Ulam linear part (`planarIsometrySign_eq_det`).
* `EuclideanGeometry.planarSignedCurvature_isometryEquiv_comp`: pointwise transformation law
  `κ(f ∘ γ) = planarIsometrySign f * κ(γ)` under arbitrary planar isometries.
* `EuclideanGeometry.integral_planarSignedCurvature_mul_norm_comp_of_pos`,
  `EuclideanGeometry.integral_planarSignedCurvature_mul_norm_comp_of_neg`,
  `EuclideanGeometry.integral_planarSignedCurvature_mul_norm_comp_sub`,
  `EuclideanGeometry.integral_planarSignedCurvature_mul_norm_eq_neg_of_isometryEquiv`:
  orientation-preserving and orientation-reversing `C²` reparametrization and shared-arc
  cancellation formulas for integrated signed curvature.

## References

* Gábor Domokos, Ákos G. Horváth, Krisztina Regős, *A two-vertex theorem for normal tilings*,
  arXiv:2110.02323 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

/-! ### Section 1: Euclidean-to-Complex Bridge -/

section ComplexBridge

/-- Canonical real-linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`. -/
noncomputable def planarToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by apply Complex.ext <;> rfl
  norm_map' v := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]

@[simp, grind =]
theorem planarToComplex_re (v : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex v).re = v 0 := by rfl

@[simp, grind =]
theorem planarToComplex_im (v : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex v).im = v 1 := by rfl

@[simp, grind =]
theorem planarToComplex_symm_zero (z : ℂ) :
    planarToComplex.symm z 0 = z.re := by rfl

@[simp, grind =]
theorem planarToComplex_symm_one (z : ℂ) :
    planarToComplex.symm z 1 = z.im := by rfl

/-- Under `planarToComplex`, counterclockwise quarter-turn `rot90` is multiplication by `I`. -/
theorem planarToComplex_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (rot90 v) = Complex.I * planarToComplex v := by
  apply Complex.ext <;> simp [rot90_def]

/-- The planar cross product equals `Im (conj (planarToComplex u) * planarToComplex v)`. -/
theorem planarCross_eq_conj_mul_im (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = (starRingEnd ℂ (planarToComplex u) * planarToComplex v).im := by
  rw [planarCross_def]; simp [Complex.mul_im]; ring

/-- The real inner product equals `Re (conj (planarToComplex u) * planarToComplex v)`. -/
theorem inner_eq_conj_mul_re (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = (starRingEnd ℂ (planarToComplex u) * planarToComplex v).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [Complex.mul_re]; ring

private lemma deriv_linearIsometryEquiv_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (γ : ℝ → E) (t : ℝ) : deriv (L ∘ γ) t = L (deriv γ t) := by
  by_cases h : DifferentiableAt ℝ γ t
  · exact (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      h.hasDerivAt).deriv
  · have hnd : ¬DifferentiableAt ℝ (L ∘ γ) t := fun hd ↦ h <| by
      rw [show γ = L.symm ∘ (L ∘ γ) from funext fun s ↦ by simp]
      exact L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t hd
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hnd, map_zero]

section CurveBridge

variable (γ : ℝ → EuclideanSpace ℝ (Fin 2))

/-- Differentiation commutes unconditionally with `planarToComplex`. -/
theorem deriv_planarToComplex_comp (t : ℝ) :
    deriv (planarToComplex ∘ γ) t = planarToComplex (deriv γ t) :=
  deriv_linearIsometryEquiv_comp planarToComplex γ t

/-- Second differentiation commutes unconditionally with `planarToComplex`. -/
theorem deriv_deriv_planarToComplex_comp (t : ℝ) :
    deriv (deriv (planarToComplex ∘ γ)) t = planarToComplex (deriv (deriv γ) t) := by
  rw [show deriv (planarToComplex ∘ γ) = planarToComplex ∘ deriv γ from
    funext (deriv_planarToComplex_comp γ), deriv_planarToComplex_comp]

/-- Pointwise bridge between complex `TauCeti.angleDeriv` and Euclidean signed curvature. -/
theorem angleDeriv_deriv_planarToComplex_comp (t : ℝ) :
    TauCeti.angleDeriv (deriv (planarToComplex ∘ γ)) t =
      planarSignedCurvature γ t * ‖deriv γ t‖ := by
  rw [TauCeti.angleDeriv_apply, deriv_planarToComplex_comp, deriv_deriv_planarToComplex_comp,
    ← planarCross_eq_conj_mul_im, LinearIsometryEquiv.norm_map, planarSignedCurvature_def]
  by_cases h : ‖deriv γ t‖ = 0
  · simp [h]
  · field_simp [h]

/-- Integral bridge between `TauCeti.turningIntegral` and Euclidean signed curvature. -/
theorem turningIntegral_planarToComplex_comp (a b : ℝ) :
    TauCeti.turningIntegral (planarToComplex ∘ γ) a b =
      ∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖ := by
  rw [TauCeti.turningIntegral_def]
  exact intervalIntegral.integral_congr fun t _ ↦ angleDeriv_deriv_planarToComplex_comp γ t

end CurveBridge

end ComplexBridge

/-! ### Section 2: Orientation Sign and Full Isometry Invariance -/

section IsometryInvariance

variable (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))

/-- Orientation sign `planarCross (L e₀) (L e₁)` of a planar isometry `f`, where
`L = f.toRealLinearIsometryEquiv` is its Mazur–Ulam linear part. -/
noncomputable def planarIsometrySign : ℝ :=
  planarCross (f.toRealLinearIsometryEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (f.toRealLinearIsometryEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 1))

theorem planarIsometrySign_def : planarIsometrySign f =
    planarCross (f.toRealLinearIsometryEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (f.toRealLinearIsometryEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by rfl

/-- Any linear isometry equivalence on `EuclideanSpace ℝ (Fin 2)` scales `planarCross` by its
value on `(e₀, e₁)`. -/
theorem planarCross_linearIsometryEquiv
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (L u) (L v) =
      planarCross (L (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) * planarCross u v := by
  set e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  set e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hdec : ∀ w : EuclideanSpace ℝ (Fin 2), w = w 0 • e₀ + w 1 • e₁ := fun w ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  conv_lhs => rw [hdec u, hdec v]
  simp only [planarCross_def, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]; ring

/-- The orientation sign of any planar isometry is `1` or `-1`. -/
theorem planarIsometrySign_eq_one_or_neg_one :
    planarIsometrySign f = 1 ∨ planarIsometrySign f = -1 := by
  have hlag := planarCross_sq_add_inner_sq
    (f.toRealLinearIsometryEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (f.toRealLinearIsometryEquiv (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  rw [LinearIsometryEquiv.inner_map_map,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1] at hlag
  exact sq_eq_one_iff.mp (by rw [planarIsometrySign_def]; linarith)

/-- The orientation sign of a planar isometry equals the determinant of its linear part. -/
theorem planarIsometrySign_eq_det :
    planarIsometrySign f = LinearMap.det (f.toRealLinearIsometryEquiv.toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, planarIsometrySign_def, planarCross_def]
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, mul_comm]

/-- Any translation `IsometryEquiv.addLeft c` is orientation-preserving (`planarIsometrySign = 1`).
-/
theorem planarIsometrySign_addLeft (c : EuclideanSpace ℝ (Fin 2)) :
    planarIsometrySign (IsometryEquiv.addLeft c) = 1 := by
  rw [planarIsometrySign_def]
  have hlin : ∀ v : EuclideanSpace ℝ (Fin 2),
      (IsometryEquiv.addLeft c).toRealLinearIsometryEquiv v = v := fun v ↦ by
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [hlin, hlin, planarCross_def]
  simp

/-- Differentiation commutes unconditionally with any planar isometry `f` via its linear part. -/
theorem deriv_isometryEquiv_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (f ∘ γ) t = f.toRealLinearIsometryEquiv (deriv γ t) := by
  rw [show f ∘ γ = fun s ↦ f 0 + f.toRealLinearIsometryEquiv (γ s) from funext fun s ↦ by
      simp only [Function.comp_apply, f.toRealLinearIsometryEquiv_apply]; abel, deriv_const_add]
  exact deriv_linearIsometryEquiv_comp f.toRealLinearIsometryEquiv γ t

/-- Full isometry transformation law for planar signed curvature. -/
theorem planarSignedCurvature_isometryEquiv_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (f ∘ γ) t = planarIsometrySign f * planarSignedCurvature γ t := by
  have hd2 : deriv (deriv (f ∘ γ)) t = f.toRealLinearIsometryEquiv (deriv (deriv γ) t) := by
    rw [show deriv (f ∘ γ) = f.toRealLinearIsometryEquiv ∘ deriv γ from
      funext (deriv_isometryEquiv_comp f γ)]
    exact deriv_linearIsometryEquiv_comp f.toRealLinearIsometryEquiv (deriv γ) t
  rw [planarSignedCurvature_def, planarSignedCurvature_def, deriv_isometryEquiv_comp, hd2,
    planarCross_linearIsometryEquiv, LinearIsometryEquiv.norm_map, ← planarIsometrySign_def,
    mul_div_assoc]

/-- Orientation-preserving planar isometries preserve signed curvature pointwise. -/
theorem planarSignedCurvature_isometryEquiv_comp_of_pos (hf : planarIsometrySign f = 1)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (f ∘ γ) t = planarSignedCurvature γ t := by
  rw [planarSignedCurvature_isometryEquiv_comp, hf, one_mul]

/-- Orientation-reversing planar isometries negate signed curvature pointwise. -/
theorem planarSignedCurvature_isometryEquiv_comp_of_neg (hf : planarIsometrySign f = -1)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (f ∘ γ) t = -planarSignedCurvature γ t := by
  rw [planarSignedCurvature_isometryEquiv_comp, hf, neg_one_mul]

/-- Integrated signed curvature transforms by `planarIsometrySign f` under any planar isometry. -/
theorem integral_planarSignedCurvature_mul_norm_isometryEquiv_comp
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (∫ t in a..b, planarSignedCurvature (f ∘ γ) t * ‖deriv (f ∘ γ) t‖) =
      planarIsometrySign f * ∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [planarSignedCurvature_isometryEquiv_comp, deriv_isometryEquiv_comp,
      LinearIsometryEquiv.norm_map, mul_assoc]

/-- Orientation-preserving planar isometries preserve integrated signed curvature. -/
theorem integral_planarSignedCurvature_mul_norm_isometryEquiv_of_pos
    (hf : planarIsometrySign f = 1) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (∫ t in a..b, planarSignedCurvature (f ∘ γ) t * ‖deriv (f ∘ γ) t‖) =
      ∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖ := by
  rw [integral_planarSignedCurvature_mul_norm_isometryEquiv_comp, hf, one_mul]

/-- Orientation-reversing planar isometries negate integrated signed curvature. -/
theorem integral_planarSignedCurvature_mul_norm_isometryEquiv_of_neg
    (hf : planarIsometrySign f = -1) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (∫ t in a..b, planarSignedCurvature (f ∘ γ) t * ‖deriv (f ∘ γ) t‖) =
      -(∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖) := by
  rw [integral_planarSignedCurvature_mul_norm_isometryEquiv_comp, hf, neg_one_mul]

end IsometryInvariance

/-! ### Section 3: Reparametrization Invariance and Shared-Arc Cancellation -/

section Reparametrization

private lemma continuousOn_planarSignedCurvature_mul_norm {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set ℝ} (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t) (hreg : ∀ t ∈ s, deriv γ t ≠ 0) :
    ContinuousOn (fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖) s := by
  have heq : (fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖) =
      fun t ↦ ((starRingEnd ℂ (deriv (planarToComplex ∘ γ) t)) *
        deriv (deriv (planarToComplex ∘ γ)) t).im / ‖deriv (planarToComplex ∘ γ) t‖ ^ 2 :=
    funext fun t ↦ by
      rw [← angleDeriv_deriv_planarToComplex_comp, TauCeti.angleDeriv_apply]
  rw [heq]
  have h1 : ContinuousOn (deriv (planarToComplex ∘ γ)) s := fun t ht ↦ by
    have hcd : ContDiffAt ℝ 2 (planarToComplex ∘ γ) t :=
      planarToComplex.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
        t (hγ t ht)
    exact (hcd.derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (deriv (deriv (planarToComplex ∘ γ))) s := fun t ht ↦ by
    have hcd : ContDiffAt ℝ 2 (planarToComplex ∘ γ) t :=
      planarToComplex.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
        t (hγ t ht)
    have hd1 : ContDiffAt ℝ 1 (deriv (planarToComplex ∘ γ)) t :=
      hcd.derivWithin (m := 1) (by norm_num)
    exact (hd1.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  refine (Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn h1).mul h2)).div
    (h1.norm.pow 2) fun t ht ↦ pow_ne_zero 2 ?_
  rw [deriv_planarToComplex_comp, LinearIsometryEquiv.norm_map]
  exact norm_ne_zero_iff.mpr (hreg t ht)

/-- Two Euclidean curves agreeing on `[a, b]` have equal integrated signed curvature on `a..b`. -/
theorem integral_planarSignedCurvature_mul_norm_congr_eqOn {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hab : a ≤ b) (heq : EqOn γ' γ (Icc a b)) :
    (∫ t in a..b, planarSignedCurvature γ' t * ‖deriv γ' t‖) =
      ∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖ :=
  intervalIntegral.integral_congr_ae <| by
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ b} = 0)] with t htb ht
    rw [uIoc_of_le hab] at ht
    have hd1 : deriv γ' =ᶠ[𝓝 t] deriv γ := (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b,
      Ioo_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htb), fun s hs ↦ heq (Ioo_subset_Icc_self hs)⟩).deriv
    rw [planarSignedCurvature_def, planarSignedCurvature_def, hd1.self_of_nhds, hd1.deriv_eq]

/-- Reversing the parameter by `s ↦ a + b - s` negates integrated signed curvature on `a..b`. -/
theorem integral_planarSignedCurvature_mul_norm_comp_sub
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hγ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 γ t) :
    (∫ s in a..b, planarSignedCurvature (fun u ↦ γ (a + b - u)) s *
        ‖deriv (fun u ↦ γ (a + b - u)) s‖) =
      -(∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖) := by
  rw [intervalIntegral.integral_congr fun s hs ↦ show
      planarSignedCurvature (fun u ↦ γ (a + b - u)) s * ‖deriv (fun u ↦ γ (a + b - u)) s‖ =
        -(planarSignedCurvature γ (a + b - s) * ‖deriv γ (a + b - s)‖) by
    have hmem : a + b - s ∈ uIcc a b := by
      rcases le_total a b with h | h <;> [rw [uIcc_of_le h] at hs ⊢; rw [uIcc_of_ge h] at hs ⊢] <;>
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hφ' : HasDerivAt (fun u : ℝ ↦ a + b - u) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (a + b)
    have hκ := planarSignedCurvature_comp_of_neg hφ' (by norm_num)
      (ContDiffAt.sub (contDiffAt_const (c := a + b)) contDiffAt_id) (hγ _ hmem)
    have hd : deriv (fun u ↦ γ (a + b - u)) s = -deriv γ (a + b - s) := by
      simpa [Function.comp_def] using
        (((hγ _ hmem).differentiableAt (by norm_num)).hasDerivAt.scomp s hφ').deriv
    rw [show (fun u ↦ γ (a + b - u)) = γ ∘ (fun u ↦ a + b - u) from rfl, hκ,
      show γ ∘ (fun u ↦ a + b - u) = fun u ↦ γ (a + b - u) from rfl, hd, norm_neg, neg_mul],
    intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖)]
  simp

/-- Orientation-preserving `C²` reparametrization invariance of integrated signed curvature. -/
theorem integral_planarSignedCurvature_mul_norm_comp_of_pos
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ s ∈ Icc a b, ContDiffAt ℝ 2 φ s ∧ 0 < deriv φ s)
    (hγ : ∀ t ∈ Icc (φ a) (φ b), ContDiffAt ℝ 2 γ t)
    (hreg : ∀ t ∈ Icc (φ a) (φ b), deriv γ t ≠ 0) :
    (∫ s in a..b, planarSignedCurvature (γ ∘ φ) s * ‖deriv (γ ∘ φ) s‖) =
      ∫ t in φ a..φ b, planarSignedCurvature γ t * ‖deriv γ t‖ := by
  have hφ_diff : ∀ s ∈ Icc a b, HasDerivAt φ (deriv φ s) s := fun s hs ↦
    ((hφ s hs).1.differentiableAt (by norm_num)).hasDerivAt
  have hφ_mono : MonotoneOn φ (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun s hs ↦ (hφ_diff s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_diff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hφ s (interior_subset hs)).2.le)
  have hmaps : MapsTo φ (Icc a b) (Icc (φ a) (φ b)) := fun s hs ↦
    ⟨hφ_mono (left_mem_Icc.mpr hab) hs hs.1, hφ_mono hs (right_mem_Icc.mpr hab) hs.2⟩
  have hφ'_cont : ContinuousOn (deriv φ) (uIcc a b) := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    exact ((hφ s hs).1.derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖) (φ '' uIcc a b) :=
    (continuousOn_planarSignedCurvature_mul_norm hγ hreg).mono (by
      rw [uIcc_of_le hab]; exact hmaps.image_subset)
  rw [intervalIntegral.integral_congr fun s hs ↦ show
      planarSignedCurvature (γ ∘ φ) s * ‖deriv (γ ∘ φ) s‖ =
        (planarSignedCurvature γ (φ s) * ‖deriv γ (φ s)‖) * deriv φ s by
    rw [uIcc_of_le hab] at hs
    have hmem := hmaps hs
    have hκ := planarSignedCurvature_comp_of_pos (hφ_diff s hs) (hφ s hs).2 (hφ s hs).1
      (hγ _ hmem)
    have hd : deriv (γ ∘ φ) s = deriv φ s • deriv γ (φ s) :=
      (((hγ _ hmem).differentiableAt (by norm_num)).hasDerivAt.scomp s (hφ_diff s hs)).deriv
    rw [hκ, hd, norm_smul, Real.norm_of_nonneg (hφ s hs).2.le]; ring]
  exact intervalIntegral.integral_comp_mul_deriv'
    (f := φ) (g := fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖)
    (fun s hs ↦ hφ_diff s (by rwa [uIcc_of_le hab] at hs)) hφ'_cont hf_cont

/-- Orientation-reversing `C²` reparametrization negates integrated signed curvature. -/
theorem integral_planarSignedCurvature_mul_norm_comp_of_neg
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ s ∈ Icc a b, ContDiffAt ℝ 2 φ s ∧ deriv φ s < 0)
    (hγ : ∀ t ∈ Icc (φ b) (φ a), ContDiffAt ℝ 2 γ t)
    (hreg : ∀ t ∈ Icc (φ b) (φ a), deriv γ t ≠ 0) :
    (∫ s in a..b, planarSignedCurvature (γ ∘ φ) s * ‖deriv (γ ∘ φ) s‖) =
      -(∫ t in φ b..φ a, planarSignedCurvature γ t * ‖deriv γ t‖) := by
  have hφ_diff : ∀ s ∈ Icc a b, HasDerivAt φ (deriv φ s) s := fun s hs ↦
    ((hφ s hs).1.differentiableAt (by norm_num)).hasDerivAt
  have hφ_anti : AntitoneOn φ (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun s hs ↦ (hφ_diff s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_diff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hφ s (interior_subset hs)).2.le)
  have hmaps : MapsTo φ (Icc a b) (Icc (φ b) (φ a)) := fun s hs ↦
    ⟨hφ_anti hs (right_mem_Icc.mpr hab) hs.2, hφ_anti (left_mem_Icc.mpr hab) hs hs.1⟩
  have hφ'_cont : ContinuousOn (deriv φ) (uIcc a b) := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    exact ((hφ s hs).1.derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖) (φ '' uIcc a b) :=
    (continuousOn_planarSignedCurvature_mul_norm hγ hreg).mono (by
      rw [uIcc_of_le hab]; exact hmaps.image_subset)
  rw [intervalIntegral.integral_congr fun s hs ↦ show
      planarSignedCurvature (γ ∘ φ) s * ‖deriv (γ ∘ φ) s‖ =
        (planarSignedCurvature γ (φ s) * ‖deriv γ (φ s)‖) * deriv φ s by
    rw [uIcc_of_le hab] at hs
    have hmem := hmaps hs
    have hκ := planarSignedCurvature_comp_of_neg (hφ_diff s hs) (hφ s hs).2 (hφ s hs).1
      (hγ _ hmem)
    have hd : deriv (γ ∘ φ) s = deriv φ s • deriv γ (φ s) :=
      (((hγ _ hmem).differentiableAt (by norm_num)).hasDerivAt.scomp s (hφ_diff s hs)).deriv
    rw [hκ, hd, norm_smul, Real.norm_of_nonpos (hφ s hs).2.le]; ring]
  exact (intervalIntegral.integral_comp_mul_deriv'
    (f := φ) (g := fun t ↦ planarSignedCurvature γ t * ‖deriv γ t‖)
    (fun s hs ↦ hφ_diff s (by rwa [uIcc_of_le hab] at hs)) hφ'_cont hf_cont).trans
    (intervalIntegral.integral_symm _ _)

/-- Shared-arc negation corollary: if a planar isometry `f` maps a `C²` arc `γ` on `[a, b]` to
`γ'` such that either `f` is orientation-preserving and reverses the arc orientation, or `f` is
orientation-reversing and preserves the arc orientation, then the integrated signed curvature of
`γ'` on `[a, b]` is the negation of that of `γ`. -/
theorem integral_planarSignedCurvature_mul_norm_eq_neg_of_isometryEquiv
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 γ t)
    (hcase : (planarIsometrySign f = 1 ∧ EqOn γ' (fun s ↦ f (γ (a + b - s))) (Icc a b)) ∨
      (planarIsometrySign f = -1 ∧ EqOn γ' (f ∘ γ) (Icc a b))) :
    (∫ t in a..b, planarSignedCurvature γ' t * ‖deriv γ' t‖) =
      -(∫ t in a..b, planarSignedCurvature γ t * ‖deriv γ t‖) := by
  rcases hcase with ⟨hf, heq⟩ | ⟨hf, heq⟩
  · rw [integral_planarSignedCurvature_mul_norm_congr_eqOn hab heq,
      show (fun s ↦ f (γ (a + b - s))) = f ∘ (fun s ↦ γ (a + b - s)) from rfl,
      integral_planarSignedCurvature_mul_norm_isometryEquiv_of_pos f hf,
      integral_planarSignedCurvature_mul_norm_comp_sub (by rwa [uIcc_of_le hab])]
  · rw [integral_planarSignedCurvature_mul_norm_congr_eqOn hab heq,
      integral_planarSignedCurvature_mul_norm_isometryEquiv_of_neg f hf]

end Reparametrization

end EuclideanGeometry
