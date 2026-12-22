module

public import PaperLib.Geometry.Lorentzian.WeylHodge

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Ehlers--Kundt Type B1 Static Vacuum Spacetime

Explicit global geometry of the Ehlers--Kundt type B1 static vacuum metric
$$ds^2 = -r^2\, d\tau^2 + (1 - 2m/r)^{-1}\, dr^2 + (1 - 2m/r)\, dy^2 +
  r^2 \cosh^2 \tau\, d\varphi^2$$
on $U_m = \{(\tau, r, y, \varphi) \in \mathbb{R}^4 \mid r > 2m\}$ (`ehlersKundtB1Domain m`) for
`m > 0`, proved under standard Lean axioms: domain, orientation, smooth Lorentzian orthonormal
frame (`IsLorentzianMetric 3`), Lie brackets, Levi-Civita connection, curvature, Ricci-flatness,
`IsEinstein`, Weyl tensor, quadratic scalar `48 (m / r^3)^2`, right Hodge dual, rank-`1`
self-dual Weyl expansion, `a = 24 (m / r^3)^2 ≠ 0`, `b = 48 (m / r^3)^3`, `w = -m / r^3`, and
`petrovTensorD = 0`.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section
open Bundle CovariantDerivative LinearMap.BilinForm Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section
namespace Lorentzian

local notation "E4" => EuclideanSpace ℝ (Fin 4)
private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

/-! ### 1. Domain, Orientation, Metric, and Positively-Oriented Orthonormal Frame -/

/-- Open exterior domain `{x ∈ ℝ⁴ | 2 * m < x 1}` of the Ehlers--Kundt type B1 metric. -/
def ehlersKundtB1Domain (m : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{x : E4 | 2 * m < x 1}, isOpen_lt continuous_const (proj4 1).continuous⟩

theorem ehlersKundtB1Domain_def (m : ℝ) : (ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))) =
    {x : EuclideanSpace ℝ (Fin 4) | 2 * m < x 1} := by rfl

@[simp, grind =] theorem mem_ehlersKundtB1Domain_iff (m : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ ehlersKundtB1Domain m ↔ 2 * m < x 1 := by rfl

/-- When `0 < m`, `(0, 3m, 0, 0)` lies in `ehlersKundtB1Domain m`. -/
theorem witness_mem_ehlersKundtB1Domain {m : ℝ} (hm : 0 < m) :
    (WithLp.toLp 2 ![0, 3 * m, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ ehlersKundtB1Domain m := by
  change 2 * m < (![0, 3 * m, 0, 0] : Fin 4 → ℝ) 1; simp; linarith

/-- When `0 < m`, `ehlersKundtB1Domain m` is nonempty. -/
theorem nonempty_ehlersKundtB1Domain {m : ℝ} (hm : 0 < m) :
    (ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))).Nonempty :=
  ⟨WithLp.toLp 2 ![0, 3 * m, 0, 0], witness_mem_ehlersKundtB1Domain hm⟩

/-- Canonical manifold orientation on `ehlersKundtB1Domain m` restricted from `E4`. -/
def ehlersKundtB1Orientation (m : ℝ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ehlersKundtB1Domain m) (Fin 4) :=
  (TauCeti.Manifold.Orientation.model ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)
    (by simp)).restrict (ehlersKundtB1Domain m)

theorem ehlersKundtB1Orientation_def (m : ℝ) : ehlersKundtB1Orientation m =
    (TauCeti.Manifold.Orientation.model ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)
      (by simp)).restrict (ehlersKundtB1Domain m) := by rfl

private lemma r_pos_of_mem {m : ℝ} (hm : 0 < m) {x : E4} (hx : x ∈ ehlersKundtB1Domain m) :
    0 < x 1 := lt_trans (by positivity) hx

private lemma f_pos_of_mem {m : ℝ} (hm : 0 < m) {x : E4} (hx : x ∈ ehlersKundtB1Domain m) :
    0 < 1 - 2 * m / x 1 := sub_pos.mpr ((div_lt_one (r_pos_of_mem hm hx)).mpr hx)

private def ekAmbBilin (m : ℝ) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (-(z 1 ^ 2)) • (proj4 0).smulRight (proj4 0) + (1 - 2 * m / z 1)⁻¹ • (proj4 1).smulRight (proj4 1)
    + (1 - 2 * m / z 1) • (proj4 2).smulRight (proj4 2) +
    (z 1 ^ 2 * Real.cosh (z 0) ^ 2) • (proj4 3).smulRight (proj4 3)

private lemma ekAmbBilin_apply (m : ℝ) (z u v : E4) : ekAmbBilin m z u v = -(z 1 ^ 2) * (u 0 * v 0)
    + (1 - 2 * m / z 1)⁻¹ * (u 1 * v 1) + (1 - 2 * m / z 1) * (u 2 * v 2) +
      z 1 ^ 2 * Real.cosh (z 0) ^ 2 * (u 3 * v 3) := by
  simp only [ekAmbBilin, _root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, proj4,
    EuclideanSpace.coe_proj, smul_eq_mul]

private def openToE4 {m : ℝ} (x : ehlersKundtB1Domain m) : TangentSpace 𝓘(ℝ, E4) x ≃L[ℝ] E4 :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val)

private lemma openToE4_apply {m : ℝ} (x : ehlersKundtB1Domain m) (u : TangentSpace 𝓘(ℝ, E4) x) :
    openToE4 x u = mvfderiv 𝓘(ℝ, E4) (Subtype.val : ehlersKundtB1Domain m → E4) x u := by
  rw [openToE4, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.mvfderiv_subtype_val_apply]

private def ekBilinField (m : ℝ) (x : ehlersKundtB1Domain m) :
    TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ := (openToE4 x).symm.arrowCongr
  ((openToE4 x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ekAmbBilin m x.val)

private lemma ekBilinField_apply (m : ℝ) (x : ehlersKundtB1Domain m)
    (u v : TangentSpace 𝓘(ℝ, E4) x) :
    ekBilinField m x u v = ekAmbBilin m x.val (openToE4 x u) (openToE4 x v) := by
        simp [ekBilinField]

private lemma contMDiff_ekBilin (m : ℝ) (hm : 0 < m) : ContMDiff 𝓘(ℝ, E4)
    (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞ (fun x : ehlersKundtB1Domain m ↦
      TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x (ekBilinField m x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, E4))
    (W := fun y : ehlersKundtB1Domain m ↦ TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ) (ekBilinField m)).2
    fun X hX ↦ (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, E4))
      (W := Bundle.Trivial (ehlersKundtB1Domain m) ℝ) (fun y ↦ ekBilinField m y (X y))).2
    fun Y hY x ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
  have hc {Z : Π y : ehlersKundtB1Domain m, TangentSpace 𝓘(ℝ, E4) y} (hZ : CMDiff ∞ (T% Z))
      (i : Fin 4) : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y ↦ openToE4 y (Z y) i) :=
    (proj4 i).contDiff.contMDiff.comp <| ((contMDiff_snd_tangentBundle_modelSpace E4 𝓘(ℝ, E4)).comp
      ((contMDiff_subtypeVal (I := 𝓘(ℝ, E4)) (U := ehlersKundtB1Domain m)).contMDiff_tangentMap
        le_rfl |>.comp hZ)).congr fun y ↦ by
      change _ = (tangentMap 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : ehlersKundtB1Domain m → E4)
        (T% Z y)).snd; rw [TauCeti.Manifold.tangentMap_subtype_val]; rfl
  have hx (i : Fin 4) : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : ehlersKundtB1Domain m ↦ y.val i) :=
    (proj4 i).contDiff.contMDiff.comp contMDiff_subtypeVal
  have hf : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : ehlersKundtB1Domain m ↦ 1 - 2 * m / y.val 1) :=
    ((contMDiff_const (c := (1 : ℝ))).sub ((contMDiff_const (c := 2 * m)).mul
      ((hx 1).inv₀ fun y ↦ (r_pos_of_mem hm y.property).ne'))).congr fun y ↦ by
        simp only [Pi.mul_apply, div_eq_mul_inv]
  exact (((((hx 1).pow 2).neg.mul ((hc hX 0).mul (hc hY 0))).add ((hf.inv₀ fun y ↦
    (f_pos_of_mem hm y.property).ne').mul ((hc hX 1).mul (hc hY 1)))).add (hf.mul ((hc hX 2).mul
    (hc hY 2)))).add ((((hx 1).pow 2).mul ((Real.contDiff_cosh.contMDiff.comp (hx 0)).pow 2)).mul
    ((hc hX 3).mul (hc hY 3))) |>.congr (fun y ↦ by
      simp only [ekBilinField_apply, ekAmbBilin_apply, Pi.add_apply, Pi.mul_apply]; rfl) x

private lemma ekBilin_isSymm (m : ℝ) (x : ehlersKundtB1Domain m) :
    (ekBilinField m x).toBilinForm.IsSymm := ⟨fun _ _ ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, ekBilinField_apply, ekAmbBilin_apply]; ring⟩

private lemma ekBilin_nondegenerate {m : ℝ} (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    (ekBilinField m x).toBilinForm.Nondegenerate := by
  have hr := (r_pos_of_mem hm x.property).ne'; have hf := (f_pos_of_mem hm x.property).ne'
  have hc := (Real.cosh_pos (x.val 0)).ne'
  have hsep : ∀ u : TangentSpace 𝓘(ℝ, E4) x, (∀ v, (ekBilinField m x).toBilinForm u v = 0) →
      u = 0 := fun u hu ↦ (openToE4 x).injective <| by
    rw [map_zero]; ext i; have hi := hu ((openToE4 x).symm (EuclideanSpace.single i 1))
    simp only [ContinuousLinearMap.toBilinForm_apply, ekBilinField_apply,
      (openToE4 x).apply_symm_apply, ekAmbBilin_apply] at hi
    fin_cases i <;> simpa [PiLp.single_apply, hr, hf, hc] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (ekBilin_isSymm m x).eq u v ▸ hv u⟩

/-- The **Ehlers--Kundt type B1 static vacuum spacetime metric**
`ds² = -r² dτ² + (1 - 2m/r)⁻¹ dr² + (1 - 2m/r) dy² + r² cosh² τ dφ²` on `ehlersKundtB1Domain m`.
-/
def ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := ehlersKundtB1Domain m) where
  toContMDiffSection := ⟨ekBilinField m, contMDiff_ekBilin m hm⟩
  symm := ekBilin_isSymm m; nondegenerate := ekBilin_nondegenerate hm

theorem ehlersKundtB1Metric_def (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) : ehlersKundtB1Metric m hm x u v =
      -(x.val 1 ^ 2) * (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 * mvfderiv 𝓘(ℝ, E4) Subtype.val x v 0)
      + (1 - 2 * m / x.val 1)⁻¹ * (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 1 *
        mvfderiv 𝓘(ℝ, E4) Subtype.val x v 1) + (1 - 2 * m / x.val 1) *
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 2 * mvfderiv 𝓘(ℝ, E4) Subtype.val x v 2) +
      x.val 1 ^ 2 * Real.cosh (x.val 0) ^ 2 *
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3 * mvfderiv 𝓘(ℝ, E4) Subtype.val x v 3) := by
  change ekBilinField m x u v = _
  rw [ekBilinField_apply, ekAmbBilin_apply, openToE4_apply, openToE4_apply]

@[simp, grind =] theorem ehlersKundtB1Metric_apply (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    ehlersKundtB1Metric m hm x u v = -(x.val 1 ^ 2) * (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 *
        mvfderiv 𝓘(ℝ, E4) Subtype.val x v 0) + (1 - 2 * m / x.val 1)⁻¹ *
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 1 * mvfderiv 𝓘(ℝ, E4) Subtype.val x v 1) +
      (1 - 2 * m / x.val 1) * (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 2 *
        mvfderiv 𝓘(ℝ, E4) Subtype.val x v 2) + x.val 1 ^ 2 * Real.cosh (x.val 0) ^ 2 *
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3 * mvfderiv 𝓘(ℝ, E4) Subtype.val x v 3) :=
  ehlersKundtB1Metric_def m hm x u v

private def ekScale (m : ℝ) (i : Fin 4) (z : E4) : ℝ := match i with
  | 0 => (z 1)⁻¹ | 1 => Real.sqrt (1 - 2 * m / z 1)
  | 2 => (Real.sqrt (1 - 2 * m / z 1))⁻¹ | 3 => (z 1 * Real.cosh (z 0))⁻¹

private def ambCoordVec (i : Fin 4) : Π z : E4, TangentSpace 𝓘(ℝ, E4) z :=
  fun _ ↦ EuclideanSpace.single i 1

private def ekCoordVec (m : ℝ) (i : Fin 4) (x : ehlersKundtB1Domain m) :
    TangentSpace 𝓘(ℝ, E4) x := (openToE4 x).symm (EuclideanSpace.single i 1)

private lemma mpullback_ekCoordVec (m : ℝ) (i : Fin 4) : mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4)
    (Subtype.val : ehlersKundtB1Domain m → E4) (ambCoordVec i) = ekCoordVec m i := by
  funext x; rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]; rfl

private lemma contMDiff_ekCoordVec (m : ℝ) (i : Fin 4) : CMDiff ∞ (T% (ekCoordVec m i)) := by
  rw [← mpullback_ekCoordVec]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mpullback_vectorField
    contMDiff_subtypeVal (fun _ ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv)
    le_rfl

private lemma mlieBracket_ekCoordVec (m : ℝ) (i j : Fin 4) (x : ehlersKundtB1Domain m) :
    mlieBracket 𝓘(ℝ, E4) (ekCoordVec m i) (ekCoordVec m j) x = 0 := by
  have md (k : Fin 4) := ((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
    contDiffAt_const).mdifferentiableAt (x := x.val) one_ne_zero (f := T% (ambCoordVec k))
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, E4)) (I' := 𝓘(ℝ, E4))
    (f := (Subtype.val : ehlersKundtB1Domain m → E4)) (md i) (md j)
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E4)) (U := ehlersKundtB1Domain m) (n := 2) x) (by simp)
  have h0 : mlieBracket 𝓘(ℝ, E4) (ambCoordVec i) (ambCoordVec j) x.val = 0 :=
    mlieBracket_const_model_space (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x.val
  rw [← mpullback_ekCoordVec, ← mpullback_ekCoordVec, ← h, mpullback_apply, h0, map_zero]

/-- Global smooth Lorentzian orthonormal frame `(e₀, e₁, e₂, e₃)` of `ehlersKundtB1Metric m hm`. -/
def ehlersKundtB1Frame (m : ℝ) (_hm : 0 < m) (i : Fin 4) (x : ehlersKundtB1Domain m) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := ekScale m i x.val • ekCoordVec m i x

theorem ehlersKundtB1Frame_def (m : ℝ) (hm : 0 < m) (i : Fin 4) (x : ehlersKundtB1Domain m) :
    ehlersKundtB1Frame m hm i x = (match i with
      | 0 => (x.val 1)⁻¹ | 1 => Real.sqrt (1 - 2 * m / x.val 1)
      | 2 => (Real.sqrt (1 - 2 * m / x.val 1))⁻¹ | 3 => (x.val 1 * Real.cosh (x.val 0))⁻¹) •
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm (EuclideanSpace.single i 1)) := by
  fin_cases i <;> rfl

private lemma ekScale_pos {m : ℝ} (hm : 0 < m) (i : Fin 4) {z : E4}
    (hz : z ∈ ehlersKundtB1Domain m) : 0 < ekScale m i z := by
  have hr := r_pos_of_mem hm hz; have hf := f_pos_of_mem hm hz
  fin_cases i <;> [exact inv_pos.mpr hr; exact Real.sqrt_pos.mpr hf;
    exact inv_pos.mpr (Real.sqrt_pos.mpr hf); exact inv_pos.mpr (mul_pos hr (Real.cosh_pos (z 0)))]

private lemma contDiffAt_ekScale {m : ℝ} (hm : 0 < m) (i : Fin 4) {z : E4}
    (hz : z ∈ ehlersKundtB1Domain m) : ContDiffAt ℝ ∞ (ekScale m i) z := by
  have hr := (r_pos_of_mem hm hz).ne'; have hf := (f_pos_of_mem hm hz).ne'
  have hsq : ContDiffAt ℝ ∞ (fun y : E4 ↦ Real.sqrt (1 - 2 * m / y 1)) z :=
    ((Real.contDiffAt_sqrt hf).comp z (contDiffAt_const.sub (contDiffAt_const.mul
      ((proj4 1).contDiff.contDiffAt.inv hr)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv, proj4])
  fin_cases i <;> [exact (proj4 1).contDiff.contDiffAt.inv hr; exact hsq;
    exact hsq.inv (Real.sqrt_pos.mpr (f_pos_of_mem hm hz)).ne';
    exact ((proj4 1).contDiff.contDiffAt.mul (Real.contDiff_cosh.contDiffAt.comp z
      (proj4 0).contDiff.contDiffAt)).inv (mul_ne_zero hr (Real.cosh_pos (z 0)).ne')]

/-- Each frame field `ehlersKundtB1Frame m hm i` is globally `C^∞` on `ehlersKundtB1Domain m`. -/
theorem contMDiff_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (i : Fin 4) :
    CMDiff ∞ (T% (ehlersKundtB1Frame m hm i)) :=
  ContMDiff.smul_section (fun x ↦ (contDiffAt_ekScale hm i x.property).contMDiffAt.comp x
    contMDiff_subtypeVal.contMDiffAt) (contMDiff_ekCoordVec m i)

private lemma mdiffAt_ekFrame (m : ℝ) (hm : 0 < m) (i : Fin 4) (x : ehlersKundtB1Domain m) :
    MDiffAt (T% (ehlersKundtB1Frame m hm i)) x :=
  (contMDiff_ehlersKundtB1Frame m hm i x).mdifferentiableAt (by simp)

private lemma mvfderiv_subtype_val_ekCoordVec (m : ℝ) (i : Fin 4) (x : ehlersKundtB1Domain m) :
    mvfderiv 𝓘(ℝ, E4) Subtype.val x (ekCoordVec m i x) = EuclideanSpace.single i 1 := by
  rw [← openToE4_apply, ekCoordVec, (openToE4 x).apply_symm_apply]

/-- Pseudo-orthonormality of `ehlersKundtB1Frame` with respect to `ehlersKundtB1Metric m hm`. -/
theorem ehlersKundtB1Metric_frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) (i j : Fin 4) :
    ehlersKundtB1Metric m hm x (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x) =
      if i = j then lorentzSign4 i else 0 := by
  have hr_ne := (r_pos_of_mem hm x.property).ne'; have hf_pos := f_pos_of_mem hm x.property
  have hcosh_ne := (Real.cosh_pos (x.val 0)).ne'
  have hrm : x.val 1 - 2 * m ≠ 0 := sub_ne_zero.mpr (show 2 * m < x.val 1 from x.property).ne'
  have hsq : Real.sqrt (1 - 2 * m / x.val 1) ^ 2 = 1 - 2 * m / x.val 1 := Real.sq_sqrt hf_pos.le
  rw [ehlersKundtB1Metric_apply]
  fin_cases i <;> fin_cases j <;> simp only [ehlersKundtB1Frame, ekScale, map_smul,
    mvfderiv_subtype_val_ekCoordVec, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq, lorentzSign4_zero,
    lorentzSign4_one, lorentzSign4_two, lorentzSign4_three, mul_one, mul_zero, zero_mul, add_zero,
    zero_add, neg_mul] <;>
    first | (rw [← sq, hsq]; field_simp [hrm]) | (rw [← mul_inv, ← sq, hsq]; field_simp [hrm]) |
      field_simp

/-- Pointwise linear independence of `ehlersKundtB1Frame m hm` at every `x`. -/
theorem linearIndependent_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ ehlersKundtB1Frame m hm i x) := by
  refine Fintype.linearIndependent_iff.2 fun c hc j ↦ ?_
  have hj := congrArg (fun u ↦ ehlersKundtB1Metric m hm x u (ehlersKundtB1Frame m hm j x)) hc
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    ehlersKundtB1Metric_frame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    map_zero, _root_.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (lorentzSign4_ne_zero j)

/-- Pointwise basis of `TangentSpace 𝓘(ℝ, E4) x` from `ehlersKundtB1Frame`. -/
def ehlersKundtB1Basis (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_ehlersKundtB1Frame m hm x)
    (by simp [TauCeti.finrank_tangentSpace])

theorem ehlersKundtB1Basis_def (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    ehlersKundtB1Basis m hm x = basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_ehlersKundtB1Frame m hm x) (by simp [TauCeti.finrank_tangentSpace]) := by
  rfl

@[simp, grind =] theorem ehlersKundtB1Basis_apply (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) (i : Fin 4) :
    ehlersKundtB1Basis m hm x i = ehlersKundtB1Frame m hm i x := by simp [ehlersKundtB1Basis_def]

/-- Metric pairing table of `ehlersKundtB1Metric m hm` on `ehlersKundtB1Basis m hm`. -/
theorem ehlersKundtB1Metric_basis (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) (i j : Fin 4) :
    ehlersKundtB1Metric m hm x (ehlersKundtB1Basis m hm x i) (ehlersKundtB1Basis m hm x j) =
      if i = j then lorentzSign4 i else 0 := by
  rw [ehlersKundtB1Basis_apply, ehlersKundtB1Basis_apply, ehlersKundtB1Metric_frame]

/-- `ehlersKundtB1Basis m hm x` is positively oriented for `ehlersKundtB1Orientation m`. -/
theorem ehlersKundtB1Basis_orientation (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    (ehlersKundtB1Basis m hm x).orientation = (ehlersKundtB1Orientation m).orientationAt x := by
  let w : Fin 4 → ℝˣ := fun i ↦ Units.mk0 (ekScale m i x.val) (ekScale_pos hm i x.property).ne'
  let bStd : Module.Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let bSc : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) (x : E4)) := bStd.unitsSMul w
  have hbb' (i : Fin 4) : mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : ehlersKundtB1Domain m → E4) x
      (ehlersKundtB1Basis m hm x i) = bSc i := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    refine (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).injective ?_
    change openToE4 x (ehlersKundtB1Basis m hm x i) = (bStd.unitsSMul w) i
    rw [ehlersKundtB1Basis_apply, ehlersKundtB1Frame, map_smul, ekCoordVec,
      (openToE4 x).apply_symm_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl
  let oAmb : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) E4 (Fin 4) :=
    TauCeti.Manifold.Orientation.model bStd.orientation (by simp)
  refine ((TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (ehlersKundtB1Basis m hm x) bSc hbb').mp
      (oAmb.isOrientationPreservingAt_restrict (ehlersKundtB1Domain m) x)).mpr ?_
  rw [TauCeti.Manifold.Orientation.orientationAt_model]
  refine ((bStd.orientation_eq_iff_det_pos (bStd.unitsSMul w)).mpr ?_).symm
  rw [bStd.det_unitsSMul_self]; exact Finset.prod_pos fun i _ ↦ ekScale_pos hm i x.property

/-- `ehlersKundtB1Metric m hm` has Lorentzian signature `(3, 1)` on `ehlersKundtB1Domain m`. -/
theorem isLorentzianMetric_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) :
    IsLorentzianMetric 3 (ehlersKundtB1Metric m hm) :=
  (isLorentzianMetric_iff 3 (ehlersKundtB1Metric m hm)).mpr fun x ↦
    signature_eq_of_lorentzBasis (ehlersKundtB1Metric m hm) x (ehlersKundtB1Basis m hm x)
      (ehlersKundtB1Metric_basis m hm x)

/-! ### 2. Lie Brackets and Exact Levi-Civita Connection on `ehlersKundtB1Frame` -/

private def ekAlpha (m : ℝ) (z : E4) : ℝ := Real.sqrt (1 - 2 * m / z 1) / z 1

private def ekBeta (z : E4) : ℝ := Real.sinh (z 0) / (z 1 * Real.cosh (z 0))

private def ekGamma (m : ℝ) (z : E4) : ℝ := m / (z 1 ^ 2 * Real.sqrt (1 - 2 * m / z 1))

private def ekW0 (m : ℝ) (z : E4) : ℝ := m / z 1 ^ 3

private lemma ekAlpha_mul_ekGamma {m : ℝ} (hm : 0 < m) {z : E4} (hz : z ∈ ehlersKundtB1Domain m) :
    ekAlpha m z * ekGamma m z = ekW0 m z := by
  have hr := (r_pos_of_mem hm hz).ne'; set s := Real.sqrt (1 - 2 * m / z 1)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (f_pos_of_mem hm hz)).ne'
  change (s / z 1) * (m / (z 1 ^ 2 * s)) = m / z 1 ^ 3; field_simp

private def L01 (a b : ℝ) : E4 →L[ℝ] ℝ := a • proj4 0 + b • proj4 1

private lemma L01_smul (c a b : ℝ) : c • L01 a b = L01 (c * a) (c * b) := by ext w; simp [L01]; ring

private lemma L01_add (a0 a1 b0 b1 : ℝ) : L01 a0 a1 + L01 b0 b1 = L01 (a0 + b0) (a1 + b1) := by
  ext w; simp [L01]; ring

private def HasD01 (f : E4 → ℝ) (z : E4) (a b : ℝ) : Prop := HasFDerivAt f (L01 a b) z

private lemma hasD01_x0 (z : E4) : HasD01 (fun w ↦ w 0) z 1 0 := by
  simpa [HasD01, L01, proj4] using (proj4 0).hasFDerivAt (x := z)

private lemma hasD01_r (z : E4) : HasD01 (fun w ↦ w 1) z 0 1 := by
  simpa [HasD01, L01, proj4] using (proj4 1).hasFDerivAt (x := z)

private lemma hasD01_congr {f g : E4 → ℝ} {z : E4} {a b a' b' : ℝ} (h : HasD01 f z a b)
    (hfg : ∀ w, f w = g w) (h0 : a = a') (h1 : b = b') : HasD01 g z a' b' :=
  h0 ▸ h1 ▸ h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ (hfg w).symm)

private lemma hasD01_const (z : E4) (c : ℝ) : HasD01 (fun _ ↦ c) z 0 0 := by
  simpa [HasD01, L01] using hasFDerivAt_const c z

private lemma hasD01_comp1 {f : E4 → ℝ} {z : E4} {a b : ℝ} (hf : HasD01 f z a b) {g : ℝ → ℝ}
    {g' : ℝ} (hg : HasDerivAt g g' (f z)) : HasD01 (fun w ↦ g (f w)) z (g' * a) (g' * b) := by
  rw [HasD01, ← L01_smul]; exact hg.comp_hasFDerivAt z hf

private lemma hasD01_add {f g : E4 → ℝ} {z : E4} {a0 a1 b0 b1 : ℝ} (hf : HasD01 f z a0 a1)
    (hg : HasD01 g z b0 b1) : HasD01 (fun w ↦ f w + g w) z (a0 + b0) (a1 + b1) := by
  rw [HasD01, ← L01_add]; exact hf.add hg

private lemma hasD01_mul {f g : E4 → ℝ} {z : E4} {a0 a1 b0 b1 : ℝ} (hf : HasD01 f z a0 a1)
    (hg : HasD01 g z b0 b1) :
    HasD01 (fun w ↦ f w * g w) z (a0 * g z + f z * b0) (a1 * g z + f z * b1) := by
  rw [HasD01, show L01 (a0 * g z + f z * b0) (a1 * g z + f z * b1) =
    f z • L01 b0 b1 + g z • L01 a0 a1 by ext w; simp [L01]; ring]; exact hf.mul hg

private lemma hasD01_cmul (c : ℝ) {f : E4 → ℝ} {z : E4} {a b : ℝ} (h : HasD01 f z a b) :
    HasD01 (fun w ↦ c * f w) z (c * a) (c * b) := by
  rw [HasD01, ← L01_smul]; exact h.const_smul c

private lemma hasD01_mvfderiv {f : E4 → ℝ} {z : E4} {a b : ℝ} (h : HasD01 f z a b) {m : ℝ}
    {x : ehlersKundtB1Domain m} (hx : x.val = z) (i : Fin 4) : mvfderiv 𝓘(ℝ, E4)
      (fun y : ehlersKundtB1Domain m ↦ f y.val) x (ekCoordVec m i x) = match i with
      | 0 => a | 1 => b | _ => 0 := by
  subst hx; rw [show (fun y : ehlersKundtB1Domain m ↦ f y.val) = f ∘ Subtype.val from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt h.differentiableAt
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero), h.fderiv,
    mvfderiv_subtype_val_ekCoordVec]; fin_cases i <;> simp [L01, proj4]

private def ekD0 (i : Fin 4) (z : E4) : ℝ :=
  match i with | 3 => -(Real.sinh (z 0) / (z 1 * Real.cosh (z 0) ^ 2)) | _ => 0

private def ekD1 (m : ℝ) (i : Fin 4) (z : E4) : ℝ := match i with
  | 0 => -(z 1 ^ 2)⁻¹ | 1 => ekGamma m z | 2 => -(ekGamma m z / (1 - 2 * m / z 1))
  | 3 => -(1 / (z 1 ^ 2 * Real.cosh (z 0)))

private lemma hasD01_ekSqrt {m : ℝ} (hm : 0 < m) {z : E4} (hz : z ∈ ehlersKundtB1Domain m) :
    HasD01 (fun y : E4 ↦ Real.sqrt (1 - 2 * m / y 1)) z 0 (ekGamma m z) := by
  have hr := (r_pos_of_mem hm hz).ne'; have hf := (f_pos_of_mem hm hz).ne'
  have hdiv : HasD01 (fun y : E4 ↦ 1 - 2 * m / y 1) z 0 (2 * m / z 1 ^ 2) :=
    hasD01_congr (hasD01_add (hasD01_const z 1)
      (hasD01_cmul (-2 * m) (hasD01_comp1 (hasD01_r z) (hasDerivAt_inv hr))))
      (fun w ↦ by dsimp only; ring) (by ring) (by field_simp; ring)
  exact hasD01_congr (hasD01_comp1 hdiv (Real.hasDerivAt_sqrt hf)) (fun _ ↦ rfl) (by ring)
    (by simp only [ekGamma]; field_simp)

private lemma hasD01_ekScale {m : ℝ} (hm : 0 < m) (i : Fin 4) {z : E4}
    (hz : z ∈ ehlersKundtB1Domain m) : HasD01 (ekScale m i) z (ekD0 i z) (ekD1 m i z) := by
  have hr := (r_pos_of_mem hm hz).ne'; have hf := f_pos_of_mem hm hz
  have hs := (Real.sqrt_pos.mpr hf).ne'; have hc := (Real.cosh_pos (z 0)).ne'
  have hsq : Real.sqrt (1 - 2 * m / z 1) ^ 2 = 1 - 2 * m / z 1 := Real.sq_sqrt hf.le
  fin_cases i
  · exact hasD01_congr (hasD01_comp1 (hasD01_r z) (hasDerivAt_inv hr)) (fun _ ↦ rfl)
      (by simp [ekD0]) (by simp [ekD1])
  · exact hasD01_congr (hasD01_ekSqrt hm hz) (fun _ ↦ rfl) (by simp [ekD0]) (by simp [ekD1])
  · exact hasD01_congr (hasD01_comp1 (hasD01_ekSqrt hm hz) (hasDerivAt_inv hs)) (fun _ ↦ rfl)
      (by simp [ekD0]) (by simp [ekD1, hsq]; ring)
  · exact hasD01_congr (hasD01_comp1 (hasD01_mul (hasD01_r z) (hasD01_comp1 (hasD01_x0 z)
      (Real.hasDerivAt_cosh (z 0)))) (hasDerivAt_inv (mul_ne_zero hr hc))) (fun _ ↦ rfl)
      (by simp [ekD0]; field_simp) (by simp [ekD1]; field_simp)

/-- Closed-form Lie bracket table `[e_i, e_j]` on `ehlersKundtB1Frame m hm`. -/
def ehlersKundtB1BracketFrame (m : ℝ) (hm : 0 < m) (i j : Fin 4) (x : ehlersKundtB1Domain m) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  let e := fun k ↦ ehlersKundtB1Frame m hm k x
  match i, j with
  | 0, 1 => ekAlpha m x.val • e 0 | 1, 0 => (-ekAlpha m x.val) • e 0
  | 0, 3 => (-ekBeta x.val) • e 3 | 3, 0 => ekBeta x.val • e 3
  | 1, 2 => (-ekGamma m x.val) • e 2 | 2, 1 => ekGamma m x.val • e 2
  | 1, 3 => (-ekAlpha m x.val) • e 3 | 3, 1 => ekAlpha m x.val • e 3 | _, _ => 0

theorem ehlersKundtB1BracketFrame_def (m : ℝ) (hm : 0 < m) (i j : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1BracketFrame m hm i j x =
      let α := Real.sqrt (1 - 2 * m / x.val 1) / x.val 1
      let β := Real.sinh (x.val 0) / (x.val 1 * Real.cosh (x.val 0))
      let γ := m / (x.val 1 ^ 2 * Real.sqrt (1 - 2 * m / x.val 1))
      let e := fun k ↦ ehlersKundtB1Frame m hm k x
      match i, j with
      | 0, 1 => α • e 0 | 1, 0 => (-α) • e 0 | 0, 3 => (-β) • e 3 | 3, 0 => β • e 3
      | 1, 2 => (-γ) • e 2 | 2, 1 => γ • e 2 | 1, 3 => (-α) • e 3 | 3, 1 => α • e 3
      | _, _ => 0 := by rfl

/-- Exact manifold Lie brackets of all pairs of vector fields in `ehlersKundtB1Frame m hm`. -/
@[simp] theorem mlieBracket_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (i j : Fin 4)
    (x : ehlersKundtB1Domain m) : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (ehlersKundtB1Frame m hm i) (ehlersKundtB1Frame m hm j) x =
      ehlersKundtB1BracketFrame m hm i j x := by
  have hr := (r_pos_of_mem hm x.property).ne'; have hf := f_pos_of_mem hm x.property
  have hcosh := (Real.cosh_pos (x.val 0)).ne'; set s := Real.sqrt (1 - 2 * m / x.val 1)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hf).ne'; have hsq : s ^ 2 = 1 - 2 * m / x.val 1 :=
    Real.sq_sqrt hf.le; have hs_eq : Real.sqrt (1 - 2 * m / x.val 1) = s := rfl
  let sc (k : Fin 4) (y : ehlersKundtB1Domain m) := ekScale m k y.val
  have md (k : Fin 4) : MDiffAt (sc k) x := ((contDiffAt_ekScale hm k x.property).contMDiffAt.comp x
    contMDiff_subtypeVal.contMDiffAt).mdifferentiableAt (by simp)
  have mc (k : Fin 4) : MDiffAt (T% (ekCoordVec m k)) x :=
    (contMDiff_ekCoordVec m k x).mdifferentiableAt (by simp)
  change mlieBracket 𝓘(ℝ, E4) (sc i • ekCoordVec m i) (sc j • ekCoordVec m j) x = _
  rw [mlieBracket_smul_left (md i) (mc i), mlieBracket_smul_right (md j) (mc j),
    mlieBracket_ekCoordVec, smul_zero, add_zero]
  simp only [sc, Pi.smul_apply', map_smul, smul_eq_mul, smul_smul, neg_smul,
    hasD01_mvfderiv (hasD01_ekScale hm _ x.property) rfl]; rw [add_comm, ← sub_eq_add_neg]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [ehlersKundtB1BracketFrame, ehlersKundtB1Frame, ekD0, ekD1, ekScale, ekAlpha, ekBeta,
      ekGamma, hs_eq, smul_smul, mul_zero, zero_smul, sub_zero, zero_sub, sub_self] <;>
    ((first | (simp only [← neg_smul]; congr 1) | congr 1);
      first | (rw [← hsq]; field_simp [hr, hs]) | field_simp [hr, hs, hcosh])

/-- Closed-form Levi-Civita covariant derivative table `∇_{e_i} e_j` on `ehlersKundtB1Frame`. -/
def ehlersKundtB1ConnFrame (m : ℝ) (hm : 0 < m) (i j : Fin 4) (x : ehlersKundtB1Domain m) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  let e := fun k ↦ ehlersKundtB1Frame m hm k x
  match i, j with
  | 0, 0 => ekAlpha m x.val • e 1 | 0, 1 => ekAlpha m x.val • e 0
  | 2, 1 => ekGamma m x.val • e 2 | 2, 2 => (-ekGamma m x.val) • e 1
  | 3, 0 => ekBeta x.val • e 3 | 3, 1 => ekAlpha m x.val • e 3
  | 3, 3 => ekBeta x.val • e 0 - ekAlpha m x.val • e 1 | _, _ => 0

theorem ehlersKundtB1ConnFrame_def (m : ℝ) (hm : 0 < m) (i j : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1ConnFrame m hm i j x =
      let α := Real.sqrt (1 - 2 * m / x.val 1) / x.val 1
      let β := Real.sinh (x.val 0) / (x.val 1 * Real.cosh (x.val 0))
      let γ := m / (x.val 1 ^ 2 * Real.sqrt (1 - 2 * m / x.val 1))
      let e := fun k ↦ ehlersKundtB1Frame m hm k x
      match i, j with
      | 0, 0 => α • e 1 | 0, 1 => α • e 0 | 2, 1 => γ • e 2 | 2, 2 => (-γ) • e 1
      | 3, 0 => β • e 3 | 3, 1 => α • e 3 | 3, 3 => β • e 0 - α • e 1 | _, _ => 0 := by rfl

private def lorentzSignZ (i : Fin 4) : ℤ := match i with | 0 => -1 | _ => 1

private lemma lorentzSignZ_cast (i : Fin 4) : (lorentzSignZ i : ℝ) = lorentzSign4 i := by
  fin_cases i <;> simp [lorentzSignZ]

private lemma lorentzSignZ_castC (i : Fin 4) : (lorentzSignZ i : ℂ) = (lorentzSign4 i : ℂ) := by
  fin_cases i <;> simp [lorentzSignZ]

private def evalLin3 (α β γ : ℝ) (c : ℤ × ℤ × ℤ) : ℝ := c.1 * α + c.2.1 * β + c.2.2 * γ

private def ekBrZ (i j l : Fin 4) : ℤ × ℤ × ℤ := match i, j, l with
  | 0, 1, 0 => (1, 0, 0) | 1, 0, 0 => (-1, 0, 0) | 0, 3, 3 => (0, -1, 0) | 3, 0, 3 => (0, 1, 0)
  | 1, 2, 2 => (0, 0, -1) | 2, 1, 2 => (0, 0, 1) | 1, 3, 3 => (-1, 0, 0) | 3, 1, 3 => (1, 0, 0)
  | _, _, _ => (0, 0, 0)

private def ekConnZ (i j l : Fin 4) : ℤ × ℤ × ℤ := match i, j, l with
  | 0, 0, 1 => (1, 0, 0) | 0, 1, 0 => (1, 0, 0) | 2, 1, 2 => (0, 0, 1) | 2, 2, 1 => (0, 0, -1)
  | 3, 0, 3 => (0, 1, 0) | 3, 1, 3 => (1, 0, 0) | 3, 3, 0 => (0, 1, 0) | 3, 3, 1 => (-1, 0, 0)
  | _, _, _ => (0, 0, 0)

private lemma ehlersKundtB1BracketFrame_eq_sum (m : ℝ) (hm : 0 < m) (i j : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1BracketFrame m hm i j x = ∑ l : Fin 4,
      evalLin3 (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val) (ekBrZ i j l) •
        ehlersKundtB1Frame m hm l x := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, ehlersKundtB1BracketFrame, ekBrZ, evalLin3]

private lemma ehlersKundtB1ConnFrame_eq_sum (m : ℝ) (hm : 0 < m) (i j : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1ConnFrame m hm i j x = ∑ l : Fin 4,
      evalLin3 (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val) (ekConnZ i j l) •
        ehlersKundtB1Frame m hm l x := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, ehlersKundtB1ConnFrame, ekConnZ, evalLin3, sub_eq_add_neg]

private lemma metric_sum_frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (c : Fin 4 → ℝ) (k : Fin 4) : ehlersKundtB1Metric m hm x
      (∑ l : Fin 4, c l • ehlersKundtB1Frame m hm l x) (ehlersKundtB1Frame m hm k x) =
        c k * lorentzSign4 k := by
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    ehlersKundtB1Metric_frame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma eq_of_forall_ehlersKundtB1Frame_eq {m : ℝ} (hm : 0 < m)
    {x : ehlersKundtB1Domain m} {u v : TangentSpace 𝓘(ℝ, E4) x}
    (h : ∀ k : Fin 4, ehlersKundtB1Metric m hm x u (ehlersKundtB1Frame m hm k x) =
        ehlersKundtB1Metric m hm x v (ehlersKundtB1Frame m hm k x)) : u = v := by
  rw [← sub_eq_zero]; refine ((ehlersKundtB1Metric m hm).nondegenerate x).1 _ fun w ↦ ?_
  rw [← (ehlersKundtB1Basis m hm x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, ehlersKundtB1Basis_apply, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero, Finset.sum_const_zero]

private lemma ekKoszulZ : ∀ a b c : Fin 4, ∀ t : Fin 3,
    let g := ![fun p : ℤ × ℤ × ℤ ↦ p.1, fun p ↦ p.2.1, fun p ↦ p.2.2] t
    2 * (g (ekConnZ a b c) * lorentzSignZ c) = g (ekBrZ a b c) * lorentzSignZ c -
      g (ekBrZ a c b) * lorentzSignZ b - g (ekBrZ b c a) * lorentzSignZ a := by decide

/-- Exact Levi-Civita covariant derivative `∇_{e_i} e_j` on `ehlersKundtB1Frame` via Koszul. -/
@[simp] theorem leviCivitaConnection_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (i j : Fin 4)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).leviCivitaConnection
      (ehlersKundtB1Frame m hm j) x (ehlersKundtB1Frame m hm i x) =
      ehlersKundtB1ConnFrame m hm i j x := by
  refine eq_of_forall_ehlersKundtB1Frame_eq hm fun k ↦ ?_
  have hkos := (ehlersKundtB1Metric m hm).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_ekFrame m hm i x) (mdiffAt_ekFrame m hm j x) (mdiffAt_ekFrame m hm k x)
  have hconst (p q : Fin 4) : (fun y ↦ ehlersKundtB1Metric m hm y (ehlersKundtB1Frame m hm p y)
      (ehlersKundtB1Frame m hm q y)) = fun _ ↦ if p = q then lorentzSign4 p else 0 :=
    funext fun y ↦ ehlersKundtB1Metric_frame m hm y p q
  rw [ContMDiffNondegenerateMetric.koszul_apply, hconst j k, hconst k i, hconst i j] at hkos
  simp only [mvfderiv_const, _root_.zero_apply, add_zero, sub_zero, zero_add,
    mlieBracket_ehlersKundtB1Frame, ehlersKundtB1BracketFrame_eq_sum, metric_sum_frame] at hkos
  have c1 := congrArg (fun z : ℤ ↦ (z : ℝ) * ekAlpha m x.val) (ekKoszulZ i j k 0)
  have c2 := congrArg (fun z : ℤ ↦ (z : ℝ) * ekBeta x.val) (ekKoszulZ i j k 1)
  have c3 := congrArg (fun z : ℤ ↦ (z : ℝ) * ekGamma m x.val) (ekKoszulZ i j k 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, lorentzSignZ_cast] at c1 c2 c3
  rw [ehlersKundtB1ConnFrame_eq_sum, metric_sum_frame]; simp only [evalLin3] at hkos ⊢
  linear_combination (hkos - c1 - c2 - c3) / 2

/-! ### 3. Curvature, Ricci-Flatness, Einstein Property, and Weyl Tensor -/

private structure Q6 where (w a b c d e : ℤ) deriving DecidableEq

private def addQ6 (p q : Q6) : Q6 := ⟨p.w+q.w, p.a+q.a, p.b+q.b, p.c+q.c, p.d+q.d, p.e+q.e⟩

private def subQ6 (p q : Q6) : Q6 := ⟨p.w-q.w, p.a-q.a, p.b-q.b, p.c-q.c, p.d-q.d, p.e-q.e⟩

private def smulQ6 (k : ℤ) (p : Q6) : Q6 := ⟨k*p.w, k*p.a, k*p.b, k*p.c, k*p.d, k*p.e⟩

private def sum4Q6 (f : Fin 4 → Q6) : Q6 := addQ6 (addQ6 (f 0) (f 1)) (addQ6 (f 2) (f 3))

private def mulLin3 (a b : ℤ × ℤ × ℤ) : Q6 := ⟨a.1 * b.2.2 + a.2.2 * b.1, a.1 * b.1,
  a.2.1 * b.2.1, a.2.2 * b.2.2, a.1 * b.2.1 + a.2.1 * b.1, a.2.1 * b.2.2 + a.2.2 * b.2.1⟩

private def dLin3 (i : Fin 4) (c : ℤ × ℤ × ℤ) : Q6 :=
  let dA : Q6 := if i = 1 then ⟨1, -1, 0, 0, 0, 0⟩ else ⟨0, 0, 0, 0, 0, 0⟩
  let dB : Q6 := match i with | 0 => ⟨2,1,-1,0,0,0⟩ | 1 => ⟨0,0,0,0,-1,0⟩ | _ => ⟨0,0,0,0,0,0⟩
  let dG : Q6 := if i = 1 then ⟨-2, 0, 0, -1, 0, 0⟩ else ⟨0, 0, 0, 0, 0, 0⟩
  addQ6 (smulQ6 c.1 dA) (addQ6 (smulQ6 c.2.1 dB) (smulQ6 c.2.2 dG))

private def evalQ6 (W0 α β γ : ℝ) (q : Q6) : ℝ :=
  q.w * W0 + q.a * α ^ 2 + q.b * β ^ 2 + q.c * γ ^ 2 + q.d * (α * β) + q.e * (β * γ)

private lemma evalQ6_add (W0 α β γ : ℝ) (p q : Q6) : evalQ6 W0 α β γ (addQ6 p q) =
    evalQ6 W0 α β γ p + evalQ6 W0 α β γ q := by simp only [evalQ6, addQ6, Int.cast_add]; ring

private lemma evalQ6_sub (W0 α β γ : ℝ) (p q : Q6) : evalQ6 W0 α β γ (subQ6 p q) =
    evalQ6 W0 α β γ p - evalQ6 W0 α β γ q := by simp only [evalQ6, subQ6, Int.cast_sub]; ring

private lemma evalQ6_sum4 (W0 α β γ : ℝ) (f : Fin 4 → Q6) : evalQ6 W0 α β γ (sum4Q6 f) =
    ∑ p : Fin 4, evalQ6 W0 α β γ (f p) := by simp only [sum4Q6, Fin.sum_univ_four, evalQ6_add]; ring

private lemma evalQ6_mulLin3 {W0 α β γ : ℝ} (hαγ : α * γ = W0) (a b : ℤ × ℤ × ℤ) :
    evalQ6 W0 α β γ (mulLin3 a b) = evalLin3 α β γ a * evalLin3 α β γ b := by
  simp only [evalQ6, mulLin3, evalLin3, Int.cast_add, Int.cast_mul]; rw [← hαγ]; ring

private lemma evalLin3_diff_deriv {m : ℝ} (hm : 0 < m) (c : ℤ × ℤ × ℤ)
    (x : ehlersKundtB1Domain m) : MDiffAt (fun y : ehlersKundtB1Domain m ↦
      evalLin3 (ekAlpha m y.val) (ekBeta y.val) (ekGamma m y.val) c) x ∧
          ∀ i : Fin 4, mvfderiv 𝓘(ℝ, E4)
        (fun y : ehlersKundtB1Domain m ↦ evalLin3 (ekAlpha m y.val) (ekBeta y.val)
            (ekGamma m y.val) c)
        x (ehlersKundtB1Frame m hm i x) =
        evalQ6 (ekW0 m x.val) (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val) (dLin3 i c) := by
  have hr := (r_pos_of_mem hm x.property).ne'; have hf := f_pos_of_mem hm x.property
  have hc := (Real.cosh_pos (x.val 0)).ne'
  have hrm : x.val 1 - 2 * m ≠ 0 := sub_ne_zero.mpr (show 2 * m < x.val 1 from x.property).ne'
  set s := Real.sqrt (1 - 2 * m / x.val 1); have hs' : s ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
  have hsq : s ^ 2 = 1 - 2 * m / x.val 1 := Real.sq_sqrt hf.le
  have hs_eq : Real.sqrt (1 - 2 * m / x.val 1) = s := rfl
  have hA : HasD01 (ekAlpha m) x.val 0 ((ekW0 m x.val - ekAlpha m x.val ^ 2) / ekScale m 1 x.val) :=
    hasD01_congr (hasD01_mul (hasD01_ekScale hm 1 x.property) (hasD01_ekScale hm 0 x.property))
      (fun y ↦ by simp [ekAlpha, ekScale, div_eq_mul_inv]) (by simp [ekD0]) (by
        dsimp only [ekScale, ekD1, ekAlpha, ekW0, ekGamma]; rw [hs_eq]
        field_simp [hr, hs', hrm]; rw [hsq]; field_simp [hr]; ring)
  have hB : HasD01 ekBeta x.val ((2 * ekW0 m x.val + ekAlpha m x.val ^ 2 - ekBeta x.val ^ 2) /
      ekScale m 0 x.val) (-(ekAlpha m x.val * ekBeta x.val) / ekScale m 1 x.val) :=
    hasD01_congr (hasD01_mul (hasD01_comp1 (hasD01_x0 x.val) (Real.hasDerivAt_sinh _))
      (hasD01_ekScale hm 3 x.property)) (fun y ↦ by simp [ekBeta, ekScale, div_eq_mul_inv])
      (by dsimp only [ekScale, ekD0, ekAlpha, ekBeta, ekW0]; rw [hs_eq]; field_simp [hr, hc]
          rw [hsq, show Real.cosh (x.val 0) ^ 2 = Real.sinh (x.val 0) ^ 2 + 1 by
            linarith [Real.cosh_sq_sub_sinh_sq (x.val 0)]]; field_simp [hr]; ring)
      (by dsimp only [ekScale, ekD1, ekAlpha, ekBeta]; rw [hs_eq]; field_simp [hr, hs', hc]; ring)
  have hG : HasD01 (ekGamma m) x.val 0 ((-2 * ekW0 m x.val -
      ekGamma m x.val ^ 2) / ekScale m 1 x.val) :=
    hasD01_congr (hasD01_cmul m (hasD01_mul (hasD01_mul (hasD01_ekScale hm 0 x.property)
      (hasD01_ekScale hm 0 x.property)) (hasD01_ekScale hm 2 x.property)))
      (fun y ↦ by simp only [ekGamma, ekScale, div_eq_mul_inv, mul_inv, sq]) (by simp [ekD0]) (by
        dsimp only [ekScale, ekD1, ekGamma, ekW0]; rw [hs_eq]
        field_simp [hr, hs', hrm]; rw [hsq]; field_simp [hr]; ring)
  have hlin := hasD01_add (hasD01_add (hasD01_cmul c.1 hA) (hasD01_cmul c.2.1 hB))
    (hasD01_cmul c.2.2 hG)
  refine ⟨hlin.differentiableAt.mdifferentiableAt.comp x
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero), fun i ↦ ?_⟩
  dsimp only [evalLin3]; rw [ehlersKundtB1Frame, map_smul, smul_eq_mul, hasD01_mvfderiv hlin rfl i]
  have hs0 := (ekScale_pos hm 0 x.property).ne'; have hs1 := (ekScale_pos hm 1 x.property).ne'
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [dLin3, evalQ6, addQ6, smulQ6, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;>
    (field_simp [hs0, hs1]; ring)

private def ekCurvQ6 (i j k l : Fin 4) : Q6 := subQ6 (subQ6
  (addQ6 (dLin3 i (ekConnZ j k l)) (sum4Q6 fun p ↦ mulLin3 (ekConnZ j k p) (ekConnZ i p l)))
  (addQ6 (dLin3 j (ekConnZ i k l)) (sum4Q6 fun p ↦ mulLin3 (ekConnZ i k p) (ekConnZ j p l))))
  (sum4Q6 fun p ↦ mulLin3 (ekBrZ i j p) (ekConnZ p k l))

private def ekCurvZ (i j k l : Fin 4) : ℤ := match i, j, k, l with
  | 0,1,0,1 | 0,1,1,0 | 0,2,0,2 | 0,2,2,0 | 3,1,1,3 | 1,3,3,1 | 3,2,2,3 | 2,3,3,2 => -1
  | 1,0,0,1 | 1,0,1,0 | 2,0,0,2 | 2,0,2,0 | 1,3,1,3 | 3,1,3,1 | 2,3,2,3 | 3,2,3,2 => 1
  | 0,3,0,3 | 0,3,3,0 | 2,1,1,2 | 1,2,2,1 => 2
  | 3,0,0,3 | 3,0,3,0 | 1,2,1,2 | 2,1,2,1 => -2 | _, _, _, _ => 0

private lemma ekCurvQ6_eq : ∀ i j k l : Fin 4,
    ekCurvQ6 i j k l = (⟨ekCurvZ i j k l, 0, 0, 0, 0, 0⟩ : Q6) := by decide

/-- Closed-form `(1, 3)` curvature table `R(e_i, e_j) e_k` on `ehlersKundtB1Frame m hm`. -/
def ehlersKundtB1CurvFrame (m : ℝ) (hm : 0 < m) (i j k : Fin 4) (x : ehlersKundtB1Domain m) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  let w0 := m / x.val 1 ^ 3; let e := fun l ↦ ehlersKundtB1Frame m hm l x
  let cp (a b : Fin 4) (c₁ c₂ : ℝ) :=
    let v := if k = a then c₁ • e b else if k = b then c₂ • e a else 0
    if i = a ∧ j = b then v else if i = b ∧ j = a then -v else 0
  cp 0 1 (-w0) (-w0) + cp 0 2 (-w0) (-w0) + cp 0 3 (2 * w0) (2 * w0) +
    cp 1 2 (-2 * w0) (2 * w0) + cp 1 3 w0 (-w0) + cp 2 3 w0 (-w0)

theorem ehlersKundtB1CurvFrame_def (m : ℝ) (hm : 0 < m) (i j k : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1CurvFrame m hm i j k x =
      let w0 := m / x.val 1 ^ 3; let e := fun l ↦ ehlersKundtB1Frame m hm l x
      let cp (a b : Fin 4) (c₁ c₂ : ℝ) :=
        let v := if k = a then c₁ • e b else if k = b then c₂ • e a else 0
        if i = a ∧ j = b then v else if i = b ∧ j = a then -v else 0
      cp 0 1 (-w0) (-w0) + cp 0 2 (-w0) (-w0) + cp 0 3 (2 * w0) (2 * w0) +
        cp 1 2 (-2 * w0) (2 * w0) + cp 1 3 w0 (-w0) + cp 2 3 w0 (-w0) := by rfl

private def pairZ (a b p q : Fin 4) (z₁ z₂ : ℤ) (i j k l : Fin 4) : ℤ :=
  if i = a ∧ j = b then (if k = p ∧ l = q then z₁ else if k = q ∧ l = p then z₂ else 0)
  else if i = b ∧ j = a then (if k = p ∧ l = q then -z₁ else if k = q ∧ l = p then -z₂ else 0)
  else 0

private lemma pairZ_mul_vec {V : Type*} [AddCommGroup V] [Module ℝ V] (w0 : ℝ) (e : Fin 4 → V)
    {a b : Fin 4} (hab : a ≠ b) (z₁ z₂ : ℤ) (i j k : Fin 4) :
    (let v := if k = a then ((z₁ : ℝ) * w0) • e b else if k = b then ((z₂ : ℝ) * w0) • e a else 0
     if i = a ∧ j = b then v else if i = b ∧ j = a then -v else 0) =
      ∑ l : Fin 4, ((pairZ a b a b z₁ z₂ i j k l : ℝ) * w0) • e l := by
  by_cases hij : i = a ∧ j = b <;> by_cases hji : i = b ∧ j = a <;> by_cases hka : k = a <;>
    by_cases hkb : k = b <;> simp [pairZ, hij, hji, hka, hkb, hab, hab.symm, neg_smul]

private lemma pairZ_mul_real (a b p q : Fin 4) (z₁ z₂ : ℤ) (w0 : ℝ) (i j k l : Fin 4) :
    (pairZ a b p q z₁ z₂ i j k l : ℝ) * w0 =
      if i = a ∧ j = b then (if k = p ∧ l = q then (z₁ : ℝ) * w0 else
        if k = q ∧ l = p then (z₂ : ℝ) * w0 else 0)
      else if i = b ∧ j = a then (if k = p ∧ l = q then -((z₁ : ℝ) * w0) else
        if k = q ∧ l = p then -((z₂ : ℝ) * w0) else 0) else 0 := by
  simp only [pairZ]; split_ifs <;> simp

private lemma ehlersKundtB1CurvFrame_eq_sum (m : ℝ) (hm : 0 < m) (i j k : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1CurvFrame m hm i j k x =
      ∑ l : Fin 4, ((ekCurvZ i j k l : ℝ) * ekW0 m x.val) • ehlersKundtB1Frame m hm l x := by
  have hz := (by decide : ∀ p q r s : Fin 4, pairZ 0 1 0 1 (-1) (-1) p q r s +
    pairZ 0 2 0 2 (-1) (-1) p q r s + pairZ 0 3 0 3 2 2 p q r s + pairZ 1 2 1 2 (-2) 2 p q r s +
    pairZ 1 3 1 3 1 (-1) p q r s + pairZ 2 3 2 3 1 (-1) p q r s = ekCurvZ p q r s) i j k
  rw [ehlersKundtB1CurvFrame_def]; dsimp only
  let pv {a b : Fin 4} (h : a ≠ b) :=
    pairZ_mul_vec (m / x.val 1 ^ 3) (fun l ↦ ehlersKundtB1Frame m hm l x) h
  change _ = ∑ l : Fin 4, ((ekCurvZ i j k l : ℝ) * (m / x.val 1 ^ 3)) •
    ehlersKundtB1Frame m hm l x
  simp_rw [← hz, Int.cast_add, add_mul, add_smul, Finset.sum_add_distrib]
  rw [← pv (by decide), ← pv (by decide), ← pv (by decide), ← pv (by decide), ← pv (by decide),
    ← pv (by decide)]; simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul]

private lemma cov_connFrame {m : ℝ} (hm : 0 < m) (i j k : Fin 4) (x : ehlersKundtB1Domain m) :
    (ehlersKundtB1Metric m hm).leviCivitaConnection
      (fun y ↦ (ehlersKundtB1Metric m hm).leviCivitaConnection (ehlersKundtB1Frame m hm k) y
        (ehlersKundtB1Frame m hm j y)) x (ehlersKundtB1Frame m hm i x) =
      ∑ l : Fin 4, evalQ6 (ekW0 m x.val) (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val)
        (addQ6 (dLin3 i (ekConnZ j k l))
          (sum4Q6 fun p ↦ mulLin3 (ekConnZ j k p) (ekConnZ i p l))) •
        ehlersKundtB1Frame m hm l x := by
  let cov := (ehlersKundtB1Metric m hm).leviCivitaConnection
  let E := evalQ6 (ekW0 m x.val) (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val)
  have hsec : (fun y ↦ cov (ehlersKundtB1Frame m hm k) y (ehlersKundtB1Frame m hm j y)) =
      ∑ p : Fin 4, (fun y : ehlersKundtB1Domain m ↦ evalLin3 (ekAlpha m y.val) (ekBeta y.val)
        (ekGamma m y.val) (ekConnZ j k p)) • ehlersKundtB1Frame m hm p := by
    funext y; rw [leviCivitaConnection_ehlersKundtB1Frame, ehlersKundtB1ConnFrame_eq_sum,
      Finset.sum_apply]; rfl
  change cov (fun y ↦ cov (ehlersKundtB1Frame m hm k) y (ehlersKundtB1Frame m hm j y)) x
    (ehlersKundtB1Frame m hm i x) = _
  rw [hsec, cov.isCovariantDerivativeOnUniv.sum (fun p _ ↦ (evalLin3_diff_deriv hm
      (ekConnZ j k p) x).1.smul_section (mdiffAt_ekFrame m hm p x)), _root_.sum_apply]
  have hs (p : Fin 4) : cov ((fun y : ehlersKundtB1Domain m ↦ evalLin3 (ekAlpha m y.val)
      (ekBeta y.val) (ekGamma m y.val) (ekConnZ j k p)) • ehlersKundtB1Frame m hm p) x
      (ehlersKundtB1Frame m hm i x) =
      E (dLin3 i (ekConnZ j k p)) • ehlersKundtB1Frame m hm p x +
        ∑ l : Fin 4, E (mulLin3 (ekConnZ j k p) (ekConnZ i p l)) • ehlersKundtB1Frame m hm l x := by
    rw [cov.isCovariantDerivativeOnUniv.leibniz_apply (mdiffAt_ekFrame m hm p x)
        (evalLin3_diff_deriv hm (ekConnZ j k p) x).1 _ (Set.mem_univ x),
      (evalLin3_diff_deriv hm (ekConnZ j k p) x).2 i]
    dsimp only [cov]; rw [leviCivitaConnection_ehlersKundtB1Frame, ehlersKundtB1ConnFrame_eq_sum,
      Finset.smul_sum, add_comm]
    simp_rw [smul_smul, ← evalQ6_mulLin3 (ekAlpha_mul_ekGamma hm x.property)]; rfl
  simp_rw [hs, Finset.sum_add_distrib]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_smul, evalQ6_add, evalQ6_sum4, add_smul]

/-- Exact curvature operator `R(e_i, e_j) e_k` on `ehlersKundtB1Frame`. -/
theorem curvatureOperator_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (i j k : Fin 4)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).leviCivitaConnection.curvatureOperator
      (ehlersKundtB1Frame m hm i) (ehlersKundtB1Frame m hm j) (ehlersKundtB1Frame m hm k) x =
      ehlersKundtB1CurvFrame m hm i j k x := by
  let E := evalQ6 (ekW0 m x.val) (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val)
  rw [curvatureOperator_apply, cov_connFrame hm i j k x, cov_connFrame hm j i k x,
    mlieBracket_ehlersKundtB1Frame, ehlersKundtB1BracketFrame_eq_sum]
  have hbr : (ehlersKundtB1Metric m hm).leviCivitaConnection (ehlersKundtB1Frame m hm k) x
      (∑ p : Fin 4, evalLin3 (ekAlpha m x.val) (ekBeta x.val) (ekGamma m x.val) (ekBrZ i j p) •
        ehlersKundtB1Frame m hm p x) = ∑ l : Fin 4, E (sum4Q6 fun p ↦
          mulLin3 (ekBrZ i j p) (ekConnZ p k l)) • ehlersKundtB1Frame m hm l x := by
    simp only [map_sum, map_smul, leviCivitaConnection_ehlersKundtB1Frame,
      ehlersKundtB1ConnFrame_eq_sum, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [E]
    rw [evalQ6_sum4, Finset.sum_smul]
    simp_rw [smul_smul, ← evalQ6_mulLin3 (ekAlpha_mul_ekGamma hm x.property)]
  rw [hbr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ehlersKundtB1CurvFrame_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← sub_smul, ← sub_smul, ← evalQ6_sub, ← evalQ6_sub]
  change E (ekCurvQ6 i j k l) • _ = _; rw [ekCurvQ6_eq]; simp [E, evalQ6]

/-- Exact `(1, 3)` curvature tensor of `ehlersKundtB1Metric m hm` on `ehlersKundtB1Frame`. -/
@[simp] theorem curvatureTensor_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (i j k : Fin 4)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).leviCivitaConnection.curvatureTensor x
      (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x) =
      ehlersKundtB1CurvFrame m hm i j k x := by
  rw [(ehlersKundtB1Metric m hm).leviCivitaConnection.curvatureTensor_apply x
      (contMDiff_ehlersKundtB1Frame m hm i) (contMDiff_ehlersKundtB1Frame m hm j)
      (contMDiff_ehlersKundtB1Frame m hm k), curvatureOperator_ehlersKundtB1Frame]

/-- Closed-form lowered `(0, 4)` Riemann tensor `Rm(e_i, e_j, e_k, e_l)` on `ehlersKundtB1Frame`. -/
def ehlersKundtB1RiemannFrame (m : ℝ) (_hm : 0 < m) (i j k l : Fin 4)
    (x : ehlersKundtB1Domain m) : ℝ :=
  let w0 := m / x.val 1 ^ 3
  let rp (a b : Fin 4) (c : ℝ) : ℝ :=
    if i = a ∧ j = b then (if k = a ∧ l = b then c else if k = b ∧ l = a then -c else 0)
    else if i = b ∧ j = a then (if k = a ∧ l = b then -c else if k = b ∧ l = a then c else 0)
    else 0
  rp 0 1 (-w0) + rp 0 2 (-w0) + rp 0 3 (2 * w0) + rp 1 2 (-2 * w0) + rp 1 3 w0 + rp 2 3 w0

theorem ehlersKundtB1RiemannFrame_def (m : ℝ) (hm : 0 < m) (i j k l : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1RiemannFrame m hm i j k l x =
      let w0 := m / x.val 1 ^ 3
      let rp (a b : Fin 4) (c : ℝ) : ℝ :=
        if i = a ∧ j = b then (if k = a ∧ l = b then c else if k = b ∧ l = a then -c else 0)
        else if i = b ∧ j = a then (if k = a ∧ l = b then -c else if k = b ∧ l = a then c else 0)
        else 0
      rp 0 1 (-w0) + rp 0 2 (-w0) + rp 0 3 (2 * w0) + rp 1 2 (-2 * w0) +
        rp 1 3 w0 + rp 2 3 w0 := by rfl

private def ekRmZ (i j k l : Fin 4) : ℤ := ekCurvZ i j k l * lorentzSignZ l

private lemma ehlersKundtB1RiemannFrame_eq (m : ℝ) (hm : 0 < m) (i j k l : Fin 4)
    (x : ehlersKundtB1Domain m) :
    ehlersKundtB1RiemannFrame m hm i j k l x = (ekRmZ i j k l : ℝ) * ekW0 m x.val := by
  have hz := (by decide : ∀ a b c d : Fin 4, pairZ 0 1 0 1 (-1) 1 a b c d +
    pairZ 0 2 0 2 (-1) 1 a b c d + pairZ 0 3 0 3 2 (-2) a b c d + pairZ 1 2 1 2 (-2) 2 a b c d +
    pairZ 1 3 1 3 1 (-1) a b c d + pairZ 2 3 2 3 1 (-1) a b c d = ekRmZ a b c d) i j k l
  rw [ehlersKundtB1RiemannFrame_def]; dsimp only
  change _ = (ekRmZ i j k l : ℝ) * (m / x.val 1 ^ 3); rw [← hz]
  simp only [Int.cast_add, add_mul, pairZ_mul_real, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    neg_mul, one_mul, neg_neg]

/-- Exact lowered `(0, 4)` Riemann tensor of `ehlersKundtB1Metric m hm` on `ehlersKundtB1Frame`. -/
theorem riemannTensor_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i j k l : Fin 4) : (ehlersKundtB1Metric m hm).riemannTensor
      (ehlersKundtB1Metric m hm).leviCivitaConnection x (ehlersKundtB1Frame m hm i x)
      (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x) (ehlersKundtB1Frame m hm l x) =
      ehlersKundtB1RiemannFrame m hm i j k l x := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_ehlersKundtB1Frame,
    ehlersKundtB1CurvFrame_eq_sum, metric_sum_frame, ehlersKundtB1RiemannFrame_eq]
  simp only [ekRmZ, Int.cast_mul, lorentzSignZ_cast]; ring

/-- `ehlersKundtB1Metric m hm` is Ricci-flat (`Ric = 0`) everywhere on `ehlersKundtB1Domain m`. -/
@[simp] theorem ricciTensor_ehlersKundtB1Metric_eq_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    (ehlersKundtB1Metric m hm).leviCivitaConnection.ricciTensor x = 0 := by
  refine (ehlersKundtB1Basis m hm x).ext fun u ↦ (ehlersKundtB1Basis m hm x).ext fun v ↦ ?_
  rw [ehlersKundtB1Basis_apply, ehlersKundtB1Basis_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, (ehlersKundtB1Metric m hm).ricciTensor_eq_sum_pseudoOrthonormal _ x
      (ehlersKundtB1Basis m hm x) lorentzSign4 lorentzSign4_sq (ehlersKundtB1Metric_basis m hm x)]
  simp only [ehlersKundtB1Basis_apply, ← ContMDiffNondegenerateMetric.riemannTensor_apply,
    riemannTensor_ehlersKundtB1Frame, ehlersKundtB1RiemannFrame_eq]
  simpa [Int.cast_sum, Int.cast_mul, lorentzSignZ_cast, Finset.sum_mul, mul_assoc] using congrArg
    (fun z : ℤ ↦ (z : ℝ) * ekW0 m x.val) ((by decide : ∀ a b : Fin 4, ∑ i : Fin 4,
      lorentzSignZ i * ekRmZ i a b i = 0) u v)

/-- The scalar curvature of `ehlersKundtB1Metric m hm` vanishes identically. -/
@[simp] theorem scalarCurvature_ehlersKundtB1Metric_eq_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).scalarCurvature
      (ehlersKundtB1Metric m hm).leviCivitaConnection x = 0 := by
  rw [(ehlersKundtB1Metric m hm).scalarCurvature_def, ricciTensor_ehlersKundtB1Metric_eq_zero,
    LinearMap.BilinForm.metricTrace_zero]

/-- The Schouten tensor of `ehlersKundtB1Metric m hm` vanishes identically. -/
@[simp] theorem schoutenTensor_ehlersKundtB1Metric_eq_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).schoutenTensor
      (ehlersKundtB1Metric m hm).leviCivitaConnection x = 0 := by
  ext u v; simp [ContMDiffNondegenerateMetric.schoutenTensor_apply]

/-- `ehlersKundtB1Metric m hm` is Einstein with zero Einstein constant (`Ric = 0`). -/
theorem isEinsteinWith_zero_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) :
    (ehlersKundtB1Metric m hm).IsEinsteinWith
      (ehlersKundtB1Metric m hm).leviCivitaConnection 0 :=
  (ContMDiffNondegenerateMetric.isEinsteinWith_iff _ _ _).mpr fun _ ↦ by simp

/-- `ehlersKundtB1Metric m hm` is a globally smooth Einstein Lorentzian spacetime. -/
theorem isEinstein_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) :
    (ehlersKundtB1Metric m hm).IsEinstein :=
  (isEinsteinWith_zero_ehlersKundtB1Metric m hm).isEinstein

/-- Exact lowered `(0, 4)` Weyl tensor of `ehlersKundtB1Metric m hm` on `ehlersKundtB1Frame`. -/
theorem weylTensor_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i j k l : Fin 4) : (ehlersKundtB1Metric m hm).weylTensor
      (ehlersKundtB1Metric m hm).leviCivitaConnection x (ehlersKundtB1Frame m hm i x)
      (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x) (ehlersKundtB1Frame m hm l x) =
      ehlersKundtB1RiemannFrame m hm i j k l x := by
  rw [ContMDiffNondegenerateMetric.weylTensor_apply, riemannTensor_ehlersKundtB1Frame]; simp

/-- **Quadratic Weyl scalar of the Ehlers--Kundt type B1 metric**: `W ·_g W = 48 * (m / r^3)^2`. -/
theorem weylQuadScalar_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    ((ehlersKundtB1Metric m hm) x).toBilinForm.weylQuadScalar
        ((ehlersKundtB1Metric m hm).nondegenerate x) ((ehlersKundtB1Metric m hm).weylTensor
          (ehlersKundtB1Metric m hm).leviCivitaConnection x) =
      48 * (m / x.val 1 ^ 3) ^ 2 := by
  rw [LinearMap.BilinForm.weylQuadScalar_eq_sum_pseudoOrthonormal _ _ _
      (ehlersKundtB1Basis m hm x) lorentzSign4 lorentzSign4_sq (ehlersKundtB1Metric_basis m hm x)]
  simp only [ehlersKundtB1Basis_apply, weylTensor_ehlersKundtB1Frame, ehlersKundtB1RiemannFrame_eq,
    ← lorentzSignZ_cast]
  have hc := congrArg (fun z : ℤ ↦ (z : ℝ) * ekW0 m x.val ^ 2) (by decide : (∑ i : Fin 4,
    ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, lorentzSignZ i * lorentzSignZ j * lorentzSignZ k *
      lorentzSignZ l * ekRmZ i j k l ^ 2) = 48)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.sum_mul] at hc
  trans 48 * ekW0 m x.val ^ 2
  · rw [← hc]; simp only [mul_pow, mul_assoc]
  · rfl

/-! ### 4. Right Hodge Dual, Self-Dual Weyl Curvature, Complex Scalars, and Petrov Type D -/

private def sumFin4 {α : Type*} [Add α] (f : Fin 4 → α) : α := f 0 + f 1 + f 2 + f 3

private def delta4Z (i j k l r c : Fin 4) : ℤ := if ![i, j, k, l] c = r then 1 else 0

private def cmpZ (a b : Fin 4) : ℤ := if a < b then 1 else if b < a then -1 else 0

private def etaZ (i j k l : Fin 4) : ℤ :=
  cmpZ i j * cmpZ i k * cmpZ i l * cmpZ j k * cmpZ j l * cmpZ k l

private lemma etaZ_eq_det (i j k l : Fin 4) :
    (Matrix.of (delta4Z i j k l)).det = etaZ i j k l := by
  rw [Matrix.det_fin_four]; revert i j k l; decide

private lemma basis_det_eq_etaZ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    e.det ![e i, e j, e k, e l] = (etaZ i j k l : ℝ) := by
  have hv (c : Fin 4) : ![e i, e j, e k, e l] c = e (![i, j, k, l] c) := by fin_cases c <;> rfl
  rw [e.det_apply, show e.toMatrix ![e i, e j, e k, e l] = (Int.castRingHom ℝ).mapMatrix
      (Matrix.of (delta4Z i j k l)) by ext r c; simp [Module.Basis.toMatrix_apply, hv, delta4Z,
      Finsupp.single_apply, eq_comm], ← RingHom.map_det (Int.castRingHom ℝ),
    Int.coe_castRingHom, etaZ_eq_det]

/-- Closed-form right Hodge dual `W*(e_i, e_j, e_k, e_l)` on `ehlersKundtB1Frame m hm`. -/
def ehlersKundtB1RightDualFrame (m : ℝ) (_hm : 0 < m) (i j k l : Fin 4)
    (x : ehlersKundtB1Domain m) : ℝ :=
  let w0 := m / x.val 1 ^ 3
  let dp (a b p q : Fin 4) (c : ℝ) : ℝ :=
    if i = a ∧ j = b then (if k = p ∧ l = q then c else if k = q ∧ l = p then -c else 0)
    else if i = b ∧ j = a then (if k = p ∧ l = q then -c else if k = q ∧ l = p then c else 0)
    else 0
  dp 0 1 2 3 (-w0) + dp 0 2 1 3 w0 + dp 0 3 1 2 (2 * w0) + dp 1 2 0 3 (2 * w0) +
    dp 1 3 0 2 w0 + dp 2 3 0 1 (-w0)

theorem ehlersKundtB1RightDualFrame_def (m : ℝ) (hm : 0 < m) (i j k l : Fin 4)
    (x : ehlersKundtB1Domain m) : ehlersKundtB1RightDualFrame m hm i j k l x =
      let w0 := m / x.val 1 ^ 3
      let dp (a b p q : Fin 4) (c : ℝ) : ℝ :=
        if i = a ∧ j = b then (if k = p ∧ l = q then c else if k = q ∧ l = p then -c else 0)
        else if i = b ∧ j = a then (if k = p ∧ l = q then -c else if k = q ∧ l = p then c else 0)
        else 0
      dp 0 1 2 3 (-w0) + dp 0 2 1 3 w0 + dp 0 3 1 2 (2 * w0) + dp 1 2 0 3 (2 * w0) +
        dp 1 3 0 2 w0 + dp 2 3 0 1 (-w0) := by rfl

private def ekDualZ (i j k l : Fin 4) : ℤ := match i, j, k, l with
  | 0,1,2,3 | 1,0,3,2 | 2,3,0,1 | 3,2,1,0 | 0,2,3,1 | 2,0,1,3 | 1,3,2,0 | 3,1,0,2 => -1
  | 0,1,3,2 | 1,0,2,3 | 2,3,1,0 | 3,2,0,1 | 0,2,1,3 | 2,0,3,1 | 1,3,0,2 | 3,1,2,0 => 1
  | 0,3,1,2 | 3,0,2,1 | 1,2,0,3 | 2,1,3,0 => 2
  | 0,3,2,1 | 3,0,1,2 | 1,2,3,0 | 2,1,0,3 => -2 | _, _, _, _ => 0

private lemma ehlersKundtB1RightDualFrame_eq (m : ℝ) (hm : 0 < m) (i j k l : Fin 4)
    (x : ehlersKundtB1Domain m) :
    ehlersKundtB1RightDualFrame m hm i j k l x = (ekDualZ i j k l : ℝ) * ekW0 m x.val := by
  have hz : ∀ a b c d : Fin 4, pairZ 0 1 2 3 (-1) 1 a b c d + pairZ 0 2 1 3 1 (-1) a b c d +
      pairZ 0 3 1 2 2 (-2) a b c d + pairZ 1 2 0 3 2 (-2) a b c d + pairZ 1 3 0 2 1 (-1) a b c d +
      pairZ 2 3 0 1 (-1) 1 a b c d = ekDualZ a b c d := by decide
  rw [ehlersKundtB1RightDualFrame_def]; dsimp only
  change _ = (ekDualZ i j k l : ℝ) * (m / x.val 1 ^ 3); rw [← hz i j k l]
  simp only [Int.cast_add, add_mul, pairZ_mul_real, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    neg_mul, one_mul, neg_neg]

/-- Exact right Hodge dual `W*` of `ehlersKundtB1Metric m hm` on `ehlersKundtB1Frame`. -/
theorem weylRightDual_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i j k l : Fin 4) : weylRightDual (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
      (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x)
      (ehlersKundtB1Frame m hm k x) (ehlersKundtB1Frame m hm l x) =
      ehlersKundtB1RightDualFrame m hm i j k l x := by
  let b := ehlersKundtB1Basis m hm x
  have h1 := weylRightDual_eq_sum_lorentzBasis (ehlersKundtB1Metric m hm)
    (ehlersKundtB1Orientation m) x b (ehlersKundtB1Metric_basis m hm x) (b i) (b j) (b k) (b l)
  rw [lorentzianVolumeForm_eq_det_of_lorentzBasis _ _ _ b (ehlersKundtB1Basis_orientation m hm x)
    (ehlersKundtB1Metric_basis m hm x)] at h1
  simp_rw [basis_det_eq_etaZ, b, ehlersKundtB1Basis_apply, penroseWeylTensor_apply,
    weylTensor_ehlersKundtB1Frame, ehlersKundtB1RiemannFrame_eq] at h1
  have hc := congrArg (fun z : ℤ ↦ (1 / 2 : ℝ) * ((z : ℝ) * ekW0 m x.val)) ((by decide : ∀ a b c d :
    Fin 4, sumFin4 (fun p ↦ sumFin4 fun q ↦ lorentzSignZ p * lorentzSignZ q * etaZ c d p q *
      (-ekRmZ a b p q)) = 2 * ekDualZ a b c d) i j k l)
  simp only [sumFin4, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
    lorentzSignZ_cast] at hc
  rw [h1, ehlersKundtB1RightDualFrame_eq]; simp only [Fin.sum_univ_four] at *; linear_combination hc

/-- Exact complex self-dual Weyl curvature on `ehlersKundtB1Frame`. -/
theorem selfDualWeyl_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i j k l : Fin 4) : selfDualWeyl (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
      (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x)
      (ehlersKundtB1Frame m hm l x) = (1 / 2 : ℂ) * ((-ehlersKundtB1RiemannFrame m hm i j k l x :
        ℂ) - Complex.I * (ehlersKundtB1RightDualFrame m hm i j k l x : ℂ)) := by
  rw [selfDualWeyl_apply, penroseWeylTensor_apply, weylTensor_ehlersKundtB1Frame,
    weylRightDual_ehlersKundtB1Frame, Complex.ofReal_neg]

private def czMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def czSum4 (f : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  (sumFin4 fun i ↦ (f i).1, sumFin4 fun i ↦ (f i).2)

private def cplxZ (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + Complex.I * (a.2 : ℂ)

private lemma cplxZ_mul (a b : ℤ × ℤ) : cplxZ (czMul a b) = cplxZ a * cplxZ b := by
  simp only [cplxZ, czMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(a.2 : ℂ) * (b.2 : ℂ) * Complex.I_sq

private lemma cplxZ_sq (a : ℤ × ℤ) : cplxZ a ^ 2 = cplxZ (czMul a a) := by rw [sq, cplxZ_mul]

private lemma cplxZ_smul (k : ℤ) (a : ℤ × ℤ) : cplxZ (k * a.1, k * a.2) = (k : ℂ) * cplxZ a := by
  simp only [cplxZ, Int.cast_mul]; ring

private lemma cplxZ_sum4 (f : Fin 4 → ℤ × ℤ) : ∑ i : Fin 4, cplxZ (f i) = cplxZ (czSum4 f) := by
  simp only [Fin.sum_univ_four, czSum4, sumFin4, cplxZ, Int.cast_add]; ring

private def ekSDZ (i j k l : Fin 4) : ℤ × ℤ := (-ekRmZ i j k l, -ekDualZ i j k l)

private lemma selfDualWeyl_frame_eq_cplxZ (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i j k l : Fin 4) : selfDualWeyl (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
      (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x)
      (ehlersKundtB1Frame m hm l x) =
          (((ekW0 m x.val : ℝ) / 2 : ℝ) : ℂ) * cplxZ (ekSDZ i j k l) := by
  rw [selfDualWeyl_ehlersKundtB1Frame, ehlersKundtB1RiemannFrame_eq, ehlersKundtB1RightDualFrame_eq]
  simp only [cplxZ, ekSDZ, Int.cast_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]; ring

private def ekZZ (i j : Fin 4) : ℤ × ℤ := match i, j with
  | 1, 2 => (1, 0) | 2, 1 => (-1, 0) | 0, 3 => (0, -1) | 3, 0 => (0, 1) | _, _ => (0, 0)

private def bivZ (i j k l : Fin 4) : ℤ :=
  (if i = k then lorentzSignZ i else 0) * (if j = l then lorentzSignZ j else 0) -
    (if i = l then lorentzSignZ i else 0) * (if j = k then lorentzSignZ j else 0)

private lemma selfDualMetricG_ekFrame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i j k l : Fin 4) : selfDualMetricG (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
      (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x)
      (ehlersKundtB1Frame m hm l x) = (1 / 2 : ℂ) * cplxZ (bivZ i j k l, -etaZ i j k l) := by
  let B := ehlersKundtB1Basis m hm x; simp_rw [← ehlersKundtB1Basis_apply m hm x]
  rw [selfDualMetricG_apply, lorentzianVolumeForm_eq_det_of_lorentzBasis _ _ _ B
    (ehlersKundtB1Basis_orientation m hm x) (ehlersKundtB1Metric_basis m hm x), basis_det_eq_etaZ]
  simp only [ehlersKundtB1Basis_apply, bivectorMetricG_apply, ehlersKundtB1Metric_frame,
    ← lorentzSignZ_cast, bivZ, cplxZ]; split_ifs <;> push_cast <;> ring

private lemma sum_lorentz_quad4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis (Fin 4) ℝ V) (W G : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (z : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (w0 : ℂ) (h : ∀ i j k l : Fin 4, W (B i) (B j) (B k) (B l) =
      w0 * ((3 / 2 : ℂ) * z (B i) (B j) * z (B k) (B l) - G (B i) (B j) (B k) (B l)))
    (a b c d : V) : W a b c d = w0 * ((3 / 2 : ℂ) * z a b * z c d - G a b c d) := by
  let D : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun u v ↦ LinearMap.mk₂ ℝ
    (fun p q ↦ W u v p q - w0 * ((3 / 2 : ℂ) * z u v * z p q - G u v p q))
    (fun _ _ _ ↦ by simp [map_add, mul_add]; ring) (fun _ _ _ ↦ by simp [Complex.real_smul]; ring)
    (fun _ _ _ ↦ by simp [map_add, mul_add]; ring) (fun _ _ _ ↦ by simp [Complex.real_smul]; ring))
    (fun _ _ _ ↦ by ext; simp [map_add]; ring) (fun _ _ _ ↦ by ext; simp [Complex.real_smul]; ring)
    (fun _ _ _ ↦ by ext; simp [map_add]; ring) (fun _ _ _ ↦ by ext; simp [Complex.real_smul]; ring)
  have hD : D = 0 := B.ext fun i ↦ B.ext fun j ↦ B.ext fun k ↦ B.ext fun l ↦ by simp [D, h i j k l]
  have h0 : D a b c d = 0 := by rw [hD]; simp
  exact sub_eq_zero.mp h0

/-- Exact rank-`1` Petrov type D eigen-bivector expansion of `selfDualWeyl` on
`ehlersKundtB1Metric m hm`. -/
theorem selfDualWeyl_ehlersKundtB1Metric_apply (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) (a b c d : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    let g := ehlersKundtB1Metric m hm; let e := ehlersKundtB1Frame m hm
    let z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x → ℂ := fun u v ↦
      ((g x (e 1 x) u * g x (e 2 x) v - g x (e 2 x) u * g x (e 1 x) v : ℝ) : ℂ) +
        Complex.I * ((g x (e 0 x) u * g x (e 3 x) v - g x (e 3 x) u * g x (e 0 x) v : ℝ) : ℂ)
    selfDualWeyl g (ehlersKundtB1Orientation m) x a b c d =
      ((m / x.val 1 ^ 3 : ℝ) : ℂ) * ((3 / 2 : ℂ) * z a b * z c d -
        selfDualMetricG g (ehlersKundtB1Orientation m) x a b c d) := by
  let g := ehlersKundtB1Metric m hm; let e := ehlersKundtB1Frame m hm
  let zL : TangentSpace 𝓘(ℝ, E4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E4) x →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ
    (fun u v ↦ ((g x (e 1 x) u * g x (e 2 x) v - g x (e 2 x) u * g x (e 1 x) v : ℝ) : ℂ) +
      Complex.I * ((g x (e 0 x) u * g x (e 3 x) v - g x (e 3 x) u * g x (e 0 x) v : ℝ) : ℂ))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, Complex.ofReal_add, Complex.ofReal_sub]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, Complex.real_smul]; push_cast; ring)
    (fun _ _ _ ↦ by simp only [map_add, mul_add, Complex.ofReal_add, Complex.ofReal_sub]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, Complex.real_smul]; push_cast; ring)
  let B := ehlersKundtB1Basis m hm x
  refine sum_lorentz_quad4 B (selfDualWeyl g (ehlersKundtB1Orientation m) x)
    (selfDualMetricG g (ehlersKundtB1Orientation m) x) zL ((m / x.val 1 ^ 3 : ℝ) : ℂ) ?_ a b c d
  intro i j k l
  have hzL (p q : Fin 4) : zL (B p) (B q) = cplxZ (ekZZ p q) := by
    simp only [zL, LinearMap.mk₂_apply, B, ehlersKundtB1Basis_apply, e, g,
      ehlersKundtB1Metric_frame]
    rcases fin4_cases p with rfl|rfl|rfl|rfl <;> rcases fin4_cases q with rfl|rfl|rfl|rfl <;>
      simp [ekZZ, cplxZ]
  have hcomp : ∀ p q r s : Fin 4, ekSDZ p q r s = (3 * (czMul (ekZZ p q) (ekZZ r s)).1 -
      bivZ p q r s, 3 * (czMul (ekZZ p q) (ekZZ r s)).2 + etaZ p q r s) := by decide
  simp only [B, ehlersKundtB1Basis_apply] at *; dsimp only [g]
  rw [hzL i j, hzL k l, mul_assoc, ← cplxZ_mul, selfDualMetricG_ekFrame m hm x i j k l,
    selfDualWeyl_frame_eq_cplxZ, hcomp i j k l]
  simp only [cplxZ, ekW0, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  push_cast; ring

/-- Exact quadratic complex Weyl scalar `a = 24 * (m / r^3)^2` of `ehlersKundtB1Metric m hm`. -/
theorem weylScalarA_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    weylScalarA (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x =
      ((24 * (m / x.val 1 ^ 3) ^ 2 : ℝ) : ℂ) := by
  rw [weylScalarA_eq_sum_lorentzBasis _ _ _ (ehlersKundtB1Basis m hm x)
    (ehlersKundtB1Metric_basis m hm x)]
  simp only [ehlersKundtB1Basis_apply, selfDualWeyl_frame_eq_cplxZ, mul_pow, cplxZ_sq]
  have hc := congrArg cplxZ (by decide : czSum4 (fun i ↦ czSum4 fun j ↦ czSum4 fun k ↦
    czSum4 fun l ↦ let c := lorentzSignZ i * lorentzSignZ j * lorentzSignZ k * lorentzSignZ l
    let z := czMul (ekSDZ i j k l) (ekSDZ i j k l); (c * z.1, c * z.2)) = (96, 0))
  simp only [← cplxZ_sum4, cplxZ_smul, Int.cast_mul, lorentzSignZ_castC] at hc
  rw [show cplxZ (96, 0) = 96 from by simp [cplxZ]] at hc
  simp_rw [mul_left_comm _ (((ekW0 m x.val / 2 : ℝ) : ℂ) ^ 2), ← Finset.mul_sum]
  rw [hc]; simp only [ekW0]; push_cast; ring

/-- `weylScalarA` of `ehlersKundtB1Metric m hm` is nowhere vanishing on `ehlersKundtB1Domain m`. -/
theorem weylScalarA_ehlersKundtB1Metric_ne_zero (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    weylScalarA (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x ≠ 0 := by
  rw [weylScalarA_ehlersKundtB1Metric, Complex.ofReal_ne_zero]
  have hr : 0 < x.val 1 := r_pos_of_mem hm x.property; positivity

private def ekCompZ (i j k l : Fin 4) : ℤ × ℤ :=
  (8 * bivZ i j k l + 4 * (ekSDZ i j k l).1, -8 * etaZ i j k l + 4 * (ekSDZ i j k l).2)

private lemma selfDualWeylCompose_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) (i j k l : Fin 4) :
    selfDualWeylCompose (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
        (ehlersKundtB1Frame m hm i x) (ehlersKundtB1Frame m hm j x) (ehlersKundtB1Frame m hm k x)
        (ehlersKundtB1Frame m hm l x) =
      (((ekW0 m x.val / 2 : ℝ) ^ 2 : ℝ) : ℂ) * cplxZ (ekCompZ i j k l) := by
  rw [selfDualWeylCompose_eq_sum_lorentzBasis _ _ _ (ehlersKundtB1Basis m hm x)
    (ehlersKundtB1Metric_basis m hm x)]
  simp only [ehlersKundtB1Basis_apply, selfDualWeyl_frame_eq_cplxZ]
  have hc := congrArg cplxZ ((by decide : ∀ a b c d : Fin 4, czSum4 (fun p ↦ czSum4 fun q ↦
    let s := lorentzSignZ p * lorentzSignZ q; let z := czMul (ekSDZ a b p q) (ekSDZ p q c d)
    (s * z.1, s * z.2)) = ekCompZ a b c d) i j k l)
  simp only [← cplxZ_sum4, cplxZ_smul, cplxZ_mul, Int.cast_mul, lorentzSignZ_castC] at hc
  rw [← hc]; simp only [Finset.mul_sum]; iterate 2 refine Finset.sum_congr rfl fun _ _ ↦ ?_
  push_cast; ring

private lemma dualBasis_ehlersKundtB1Basis (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i : Fin 4) : ((ehlersKundtB1Metric m hm x).toBilinForm.dualBasis
      ((ehlersKundtB1Metric m hm).nondegenerate x) (ehlersKundtB1Basis m hm x)) i =
      lorentzSign4 i • ehlersKundtB1Frame m hm i x := by
  refine congrFun (((ehlersKundtB1Metric m hm x).toBilinForm.dualBasis_eq_iff
    ((ehlersKundtB1Metric m hm).nondegenerate x) (ehlersKundtB1Basis m hm x)
    fun k ↦ lorentzSign4 k • ehlersKundtB1Frame m hm k x).2 fun k j ↦ ?_) i
  simp only [ContinuousLinearMap.toBilinForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ehlersKundtB1Basis_apply, ehlersKundtB1Metric_frame]
  by_cases hkj : k = j <;> simp [hkj, eq_comm, ← sq, lorentzSign4_sq]

/-- Exact cubic complex Weyl scalar `b = 48 * (m / r^3)^3` of `ehlersKundtB1Metric m hm`. -/
theorem weylScalarB_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    weylScalarB (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x =
      ((48 * (m / x.val 1 ^ 3) ^ 3 : ℝ) : ℂ) := by
  rw [weylScalarB_eq_sum_compose_dualBasis _ _ _ (ehlersKundtB1Basis m hm x)]
  simp only [dualBasis_ehlersKundtB1Basis, ehlersKundtB1Basis_apply, map_smul,
    LinearMap.smul_apply, Complex.real_smul, selfDualWeylCompose_ehlersKundtB1Frame,
    selfDualWeyl_frame_eq_cplxZ]
  have hc := congrArg cplxZ (by decide : czSum4 (fun i ↦ czSum4 fun j ↦ czSum4 fun p ↦
    czSum4 fun q ↦ let s := lorentzSignZ i * lorentzSignZ j * lorentzSignZ p * lorentzSignZ q
    let z := czMul (ekCompZ i j p q) (ekSDZ p q i j); (s * z.1, s * z.2)) = (384, 0))
  simp only [← cplxZ_sum4, cplxZ_smul, cplxZ_mul, Int.cast_mul, lorentzSignZ_castC] at hc
  rw [show cplxZ (384, 0) = 384 from by simp [cplxZ]] at hc
  trans ((ekW0 m x.val / 2 : ℝ) ^ 3 : ℂ) * 384
  · rw [← hc]; simp only [Finset.mul_sum]; iterate 4 refine Finset.sum_congr rfl fun _ _ ↦ ?_
    push_cast; ring
  · simp only [ekW0]; push_cast; ring

/-- Exact complex Weyl eigenvalue scalar `weylScalarW = -(m / r^3)` of `ehlersKundtB1Metric`. -/
theorem weylScalarW_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x =
      -((m / x.val 1 ^ 3 : ℝ) : ℂ) := by
  have hr_ne := (r_pos_of_mem hm x.property).ne'
  rw [weylScalarW_def, weylScalarA_ehlersKundtB1Metric, weylScalarB_ehlersKundtB1Metric]
  push_cast; field_simp; ring

/-- The Ferrando--Sáez Petrov type D concomitant `petrovTensorD` vanishes identically on `U_m`. -/
theorem petrovTensorD_ehlersKundtB1Metric_eq_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    petrovTensorD (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x = 0 := by
  let B := ehlersKundtB1Basis m hm x
  refine B.ext fun i ↦ B.ext fun j ↦ B.ext fun k ↦ B.ext fun l ↦ ?_; rw [petrovTensorD_apply]
  simp only [B, ehlersKundtB1Basis_apply, LinearMap.zero_apply,
    selfDualWeylCompose_ehlersKundtB1Frame, weylScalarA_ehlersKundtB1Metric,
    weylScalarB_ehlersKundtB1Metric, selfDualWeyl_frame_eq_cplxZ, selfDualMetricG_ekFrame m hm]
  have hrm : (m / x.val 1 ^ 3 : ℂ) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (r_pos_of_mem hm x.property).ne'))
  simp only [ekCompZ, ekW0, cplxZ, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  push_cast; field_simp; ring

end Lorentzian
end
