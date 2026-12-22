module

public import PaperLib.Geometry.Lorentzian.WeylHodge

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Ingoing Kerr--NUT Spacetime Domain, Metric, and Frames

Explicit global metric and frame geometry of the three-parameter family of ingoing Kerr--NUT
metrics $g_{M_0, a_0, n_0}$ (mass $M_0$, rotation $a_0$, NUT charge $n_0$) on the open domain
$U_{a_0, n_0} = \{(v, r, y, \varphi) \in \mathbb{R}^4 \mid -1 < y < 1,\ r^2 + \rho^2 > 0\}$,
where $\rho = n_0 + a_0 y$, $\Sigma = r^2 + \rho^2$, $\Delta = r^2 - 2 M_0 r + a_0^2 - n_0^2$,
$P = 1 - y^2$, $A = a_0 P - 2 n_0 y$, and $B = r^2 + a_0^2 + n_0^2$:

1. **Domain and parameter functions**: constructs `kerrNUTDomain a₀ n₀`, `kerrNUTOrientation`,
   and proves positivity of `kerrNUTSigma` and `kerrNUTP` plus the identity `B - a₀ A = Σ`.
2. **Metric and rational frame**: constructs `ingoingKerrNUTMetric M₀ a₀ n₀`, the smooth
   square-root-free rational frame `kerrNUTRationalFrame a₀ n₀` (`kerrNUTRationalBasis`), its
   coordinate formula `mvfderiv_subtype_val_kerrNUTRationalFrame`, metric pairing table, and
   explicit rational dual basis `dualBasis_kerrNUTRationalBasis`.
3. **Orthonormal Lorentzian frame**: constructs the smooth positively-oriented orthonormal frame
   `kerrNUTLorentzFrame` (`kerrNUTLorentzBasis`) and proves `IsLorentzianMetric 3`.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle LinearMap.BilinForm Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

/-! ### 1. Domain, Orientation, and Parameter Functions -/

/-- Auxiliary polar coordinate `ρ(z) = n₀ + a₀ * z 2`. -/
@[expose] def kerrNUTRho (a₀ n₀ : ℝ) (z : E4) : ℝ := n₀ + a₀ * z 2

theorem kerrNUTRho_def (a₀ n₀ : ℝ) (z : E4) : kerrNUTRho a₀ n₀ z = n₀ + a₀ * z 2 := by rfl

/-- Radial-polar conformal function `Σ(z) = z 1 ^ 2 + (n₀ + a₀ * z 2) ^ 2`. -/
@[expose] def kerrNUTSigma (a₀ n₀ : ℝ) (z : E4) : ℝ := z 1 ^ 2 + kerrNUTRho a₀ n₀ z ^ 2

theorem kerrNUTSigma_def (a₀ n₀ : ℝ) (z : E4) :
    kerrNUTSigma a₀ n₀ z = z 1 ^ 2 + kerrNUTRho a₀ n₀ z ^ 2 := by rfl

/-- Horizon polynomial `Δ(z) = z 1 ^ 2 - 2 * M₀ * z 1 + a₀ ^ 2 - n₀ ^ 2`. -/
@[expose] def kerrNUTDelta (M₀ a₀ n₀ : ℝ) (z : E4) : ℝ := z 1 ^ 2 - 2 * M₀ * z 1 + a₀ ^ 2 - n₀ ^ 2

theorem kerrNUTDelta_def (M₀ a₀ n₀ : ℝ) (z : E4) :
    kerrNUTDelta M₀ a₀ n₀ z = z 1 ^ 2 - 2 * M₀ * z 1 + a₀ ^ 2 - n₀ ^ 2 := by rfl

/-- Angular polynomial `P(z) = 1 - z 2 ^ 2`. -/
@[expose] def kerrNUTP (z : E4) : ℝ := 1 - z 2 ^ 2

theorem kerrNUTP_def (z : E4) : kerrNUTP z = 1 - z 2 ^ 2 := by rfl

/-- Frame-dragging potential `A(z) = a₀ * P(z) - 2 * n₀ * z 2`. -/
@[expose] def kerrNUTA (a₀ n₀ : ℝ) (z : E4) : ℝ := a₀ * kerrNUTP z - 2 * n₀ * z 2

theorem kerrNUTA_def (a₀ n₀ : ℝ) (z : E4) :
    kerrNUTA a₀ n₀ z = a₀ * kerrNUTP z - 2 * n₀ * z 2 := by rfl

/-- Radial-parameter polynomial `B(z) = z 1 ^ 2 + a₀ ^ 2 + n₀ ^ 2`. -/
@[expose] def kerrNUTB (a₀ n₀ : ℝ) (z : E4) : ℝ := z 1 ^ 2 + a₀ ^ 2 + n₀ ^ 2

theorem kerrNUTB_def (a₀ n₀ : ℝ) (z : E4) :
    kerrNUTB a₀ n₀ z = z 1 ^ 2 + a₀ ^ 2 + n₀ ^ 2 := by rfl

/-- Fundamental algebraic identity `B(z) - a₀ * A(z) = Σ(z)`. -/
theorem kerrNUTB_sub_mul_kerrNUTA (a₀ n₀ : ℝ) (z : E4) :
    kerrNUTB a₀ n₀ z - a₀ * kerrNUTA a₀ n₀ z = kerrNUTSigma a₀ n₀ z := by
  simp only [kerrNUTB_def, kerrNUTA_def, kerrNUTP_def, kerrNUTSigma_def, kerrNUTRho_def]; ring

private lemma continuous_kerrNUTSigma (a₀ n₀ : ℝ) : Continuous (kerrNUTSigma a₀ n₀) :=
  ((proj4 1).continuous.pow 2).add
    ((continuous_const.add (continuous_const.mul (proj4 2).continuous)).pow 2)

/-- Open domain `{x ∈ ℝ⁴ | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1 ^ 2 + (n₀ + a₀ * x 2) ^ 2}` of the
ingoing Kerr--NUT spacetime. -/
def kerrNUTDomain (a₀ n₀ : ℝ) : TopologicalSpace.Opens E4 :=
  ⟨{x : E4 | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1 ^ 2 + (n₀ + a₀ * x 2) ^ 2},
    (isOpen_lt continuous_const (proj4 2).continuous).inter
      ((isOpen_lt (proj4 2).continuous continuous_const).inter
        (isOpen_lt continuous_const (continuous_kerrNUTSigma a₀ n₀)))⟩

theorem kerrNUTDomain_def (a₀ n₀ : ℝ) :
    (kerrNUTDomain a₀ n₀ : Set E4) =
      {x : E4 | -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1 ^ 2 + (n₀ + a₀ * x 2) ^ 2} := by rfl

@[simp, grind =] theorem mem_kerrNUTDomain_iff (a₀ n₀ : ℝ) (x : E4) :
    x ∈ kerrNUTDomain a₀ n₀ ↔
      -1 < x 2 ∧ x 2 < 1 ∧ 0 < x 1 ^ 2 + (n₀ + a₀ * x 2) ^ 2 := by rfl

/-- For every `(a₀, n₀)`, `(0, 1, 0, 0)` belongs to `kerrNUTDomain a₀ n₀`. -/
theorem witness_mem_kerrNUTDomain (a₀ n₀ : ℝ) :
    (WithLp.toLp 2 ![0, 1, 0, 0] : E4) ∈ kerrNUTDomain a₀ n₀ := by
  rw [mem_kerrNUTDomain_iff]; simp only [Matrix.cons_val_two, Matrix.cons_val_one]
  exact ⟨by norm_num, by norm_num, add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _)⟩

/-- For every `(a₀, n₀)`, `kerrNUTDomain a₀ n₀` is nonempty. -/
theorem nonempty_kerrNUTDomain (a₀ n₀ : ℝ) : (kerrNUTDomain a₀ n₀ : Set E4).Nonempty :=
  ⟨WithLp.toLp 2 ![0, 1, 0, 0], witness_mem_kerrNUTDomain a₀ n₀⟩

/-- Canonical manifold orientation on `kerrNUTDomain a₀ n₀` restricted from `ℝ⁴`. -/
def kerrNUTOrientation (a₀ n₀ : ℝ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, E4) (kerrNUTDomain a₀ n₀) (Fin 4) :=
  (TauCeti.Manifold.Orientation.model
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) (by simp)).restrict
      (kerrNUTDomain a₀ n₀)

theorem kerrNUTOrientation_def (a₀ n₀ : ℝ) :
    kerrNUTOrientation a₀ n₀ =
      (TauCeti.Manifold.Orientation.model
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) (by simp)).restrict
          (kerrNUTDomain a₀ n₀) := by rfl

/-- Positivity of `kerrNUTSigma a₀ n₀ z` on `kerrNUTDomain a₀ n₀`. -/
theorem kerrNUTSigma_pos {a₀ n₀ : ℝ} {z : E4} (hz : z ∈ kerrNUTDomain a₀ n₀) :
    0 < kerrNUTSigma a₀ n₀ z := hz.2.2

/-- Non-vanishing of `kerrNUTSigma a₀ n₀ z` on `kerrNUTDomain a₀ n₀`. -/
theorem kerrNUTSigma_ne_zero {a₀ n₀ : ℝ} {z : E4} (hz : z ∈ kerrNUTDomain a₀ n₀) :
    kerrNUTSigma a₀ n₀ z ≠ 0 := (kerrNUTSigma_pos hz).ne'

/-- Positivity of `kerrNUTP z` on `kerrNUTDomain a₀ n₀`. -/
theorem kerrNUTP_pos {a₀ n₀ : ℝ} {z : E4} (hz : z ∈ kerrNUTDomain a₀ n₀) : 0 < kerrNUTP z := by
  rw [kerrNUTP_def, show 1 - z 2 ^ 2 = (1 - z 2) * (1 + z 2) by ring]
  exact mul_pos (sub_pos.mpr hz.2.1) (by linarith [hz.1])

/-- Non-vanishing of `kerrNUTP z` on `kerrNUTDomain a₀ n₀`. -/
theorem kerrNUTP_ne_zero {a₀ n₀ : ℝ} {z : E4} (hz : z ∈ kerrNUTDomain a₀ n₀) :
    kerrNUTP z ≠ 0 := (kerrNUTP_pos hz).ne'

private lemma sig_val_pos {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    0 < kerrNUTSigma a₀ n₀ x.val := x.property.2.2

private lemma sig_val_ne {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    kerrNUTSigma a₀ n₀ x.val ≠ 0 := (sig_val_pos x).ne'

private lemma P_val_pos {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) : 0 < kerrNUTP x.val :=
    kerrNUTP_pos x.property

private lemma P_val_ne {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) : kerrNUTP x.val ≠ 0 :=
    (P_val_pos x).ne'

/-! ### 2. Smooth Ingoing Kerr--NUT Metric and Rational Frame -/

private def kerrNUTAmbBilin (M₀ a₀ n₀ : ℝ) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let α := proj4 0 - kerrNUTA a₀ n₀ z • proj4 3
  let β := a₀ • proj4 0 - kerrNUTB a₀ n₀ z • proj4 3
  (-(kerrNUTDelta M₀ a₀ n₀ z / kerrNUTSigma a₀ n₀ z)) • α.smulRight α +
    α.smulRight (proj4 1) + (proj4 1).smulRight α +
    (kerrNUTSigma a₀ n₀ z / kerrNUTP z) • (proj4 2).smulRight (proj4 2) +
    (kerrNUTP z / kerrNUTSigma a₀ n₀ z) • β.smulRight β

private lemma kerrNUTAmbBilin_apply (M₀ a₀ n₀ : ℝ) (z u w : E4) :
    kerrNUTAmbBilin M₀ a₀ n₀ z u w =
      -(kerrNUTDelta M₀ a₀ n₀ z / kerrNUTSigma a₀ n₀ z) *
          ((u 0 - kerrNUTA a₀ n₀ z * u 3) * (w 0 - kerrNUTA a₀ n₀ z * w 3)) +
        (u 0 - kerrNUTA a₀ n₀ z * u 3) * w 1 + (w 0 - kerrNUTA a₀ n₀ z * w 3) * u 1 +
        (kerrNUTSigma a₀ n₀ z / kerrNUTP z) * (u 2 * w 2) +
        (kerrNUTP z / kerrNUTSigma a₀ n₀ z) *
          ((a₀ * u 0 - kerrNUTB a₀ n₀ z * u 3) * (a₀ * w 0 - kerrNUTB a₀ n₀ z * w 3)) := by
  simp only [kerrNUTAmbBilin, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, proj4, EuclideanSpace.coe_proj, smul_eq_mul]; ring

private def openToE4 {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) : TangentSpace 𝓘(ℝ, E4) x ≃L[ℝ] E4 :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val)

private lemma openToE4_apply {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) (u : TangentSpace 𝓘(ℝ, E4) x) :
    openToE4 x u = mvfderiv 𝓘(ℝ, E4) (Subtype.val : kerrNUTDomain a₀ n₀ → E4) x u := by
  rw [openToE4, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.mvfderiv_subtype_val_apply]

private def kerrNUTBilinField (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ :=
  let e := openToE4 x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (kerrNUTAmbBilin M₀ a₀ n₀ x.val)

private lemma kerrNUTBilinField_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (u w : TangentSpace 𝓘(ℝ, E4) x) :
    kerrNUTBilinField M₀ a₀ n₀ x u w =
      kerrNUTAmbBilin M₀ a₀ n₀ x.val (openToE4 x u) (openToE4 x w) := by
  simp only [kerrNUTBilinField, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm]

private lemma contMDiff_kerrNUTBilin (M₀ a₀ n₀ : ℝ) :
    ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x : kerrNUTDomain a₀ n₀ ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x
        (kerrNUTBilinField M₀ a₀ n₀ x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, E4))
    (W := fun y : kerrNUTDomain a₀ n₀ ↦ TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ)
    (kerrNUTBilinField M₀ a₀ n₀)).2 fun X hX ↦ (TauCeti.Manifold.contMDiff_hom_iff
      (V := TangentSpace 𝓘(ℝ, E4)) (W := Bundle.Trivial (kerrNUTDomain a₀ n₀) ℝ)
      (fun y ↦ kerrNUTBilinField M₀ a₀ n₀ y (X y))).2 fun Y hY ↦ ?_
  have hc {Z : Π y : kerrNUTDomain a₀ n₀, TangentSpace 𝓘(ℝ, E4) y}
      (hZ : CMDiff ∞ (T% Z)) (i : Fin 4) :
      ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : kerrNUTDomain a₀ n₀ ↦ openToE4 y (Z y) i) :=
    (proj4 i).contDiff.contMDiff.comp <| ((contMDiff_snd_tangentBundle_modelSpace E4 𝓘(ℝ, E4)).comp
      ((contMDiff_subtypeVal (I := 𝓘(ℝ, E4)) (U := kerrNUTDomain a₀ n₀)).contMDiff_tangentMap
        le_rfl |>.comp hZ)).congr fun y ↦ by
      change _ = (tangentMap 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : kerrNUTDomain a₀ n₀ → E4)
        (T% Z y)).snd
      rw [TauCeti.Manifold.tangentMap_subtype_val]; rfl
  have hx (i : Fin 4) : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : kerrNUTDomain a₀ n₀ ↦ y.val i) :=
    (proj4 i).contDiff.contMDiff.comp contMDiff_subtypeVal
  have hs : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun y : kerrNUTDomain a₀ n₀ ↦ kerrNUTSigma a₀ n₀ y.val) :=
    ((hx 1).pow 2).add
      (((contMDiff_const (c := n₀)).add ((contMDiff_const (c := a₀)).mul (hx 2))).pow 2)
  have hd : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun y : kerrNUTDomain a₀ n₀ ↦ kerrNUTDelta M₀ a₀ n₀ y.val) :=
    ((((hx 1).pow 2).sub ((contMDiff_const (c := 2 * M₀)).mul (hx 1))).add
      (contMDiff_const (c := a₀ ^ 2 - n₀ ^ 2))).congr fun y ↦ by
        simp only [kerrNUTDelta_def, Pi.add_apply, Pi.mul_apply]; ring
  have hP : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : kerrNUTDomain a₀ n₀ ↦ kerrNUTP y.val) :=
    (contMDiff_const (c := (1 : ℝ))).sub ((hx 2).pow 2)
  have hA : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : kerrNUTDomain a₀ n₀ ↦ kerrNUTA a₀ n₀ y.val) :=
    ((contMDiff_const (c := a₀)).mul hP).sub ((contMDiff_const (c := 2 * n₀)).mul (hx 2))
  have hB : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun y : kerrNUTDomain a₀ n₀ ↦ kerrNUTB a₀ n₀ y.val) :=
    (((hx 1).pow 2).add (contMDiff_const (c := a₀ ^ 2 + n₀ ^ 2))).congr fun y ↦ by
      simp only [kerrNUTB_def, Pi.add_apply]; ring
  have hαX := (hc hX 0).sub (hA.mul (hc hX 3)); have hαY := (hc hY 0).sub (hA.mul (hc hY 3))
  have hβX := ((contMDiff_const (c := a₀)).mul (hc hX 0)).sub (hB.mul (hc hX 3))
  have hβY := ((contMDiff_const (c := a₀)).mul (hc hY 0)).sub (hB.mul (hc hY 3))
  have hval := (((((hd.mul (hs.inv₀ sig_val_ne)).neg.mul (hαX.mul hαY)).add
    (hαX.mul (hc hY 1))).add (hαY.mul (hc hX 1))).add
    ((hs.mul (hP.inv₀ P_val_ne)).mul ((hc hX 2).mul (hc hY 2)))).add
    ((hP.mul (hs.inv₀ sig_val_ne)).mul (hβX.mul hβY))
  have hBilin : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun y : kerrNUTDomain a₀ n₀ ↦ kerrNUTBilinField M₀ a₀ n₀ y (X y) (Y y)) :=
    hval.congr fun y ↦ by
      simp only [kerrNUTBilinField_apply, kerrNUTAmbBilin_apply, div_eq_mul_inv, Pi.add_apply,
        Pi.mul_apply]
  intro x; rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, hBilin x⟩

private lemma kerrNUTBilin_isSymm (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    (kerrNUTBilinField M₀ a₀ n₀ x).toBilinForm.IsSymm :=
  ⟨fun u w ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, kerrNUTBilinField_apply,
    kerrNUTAmbBilin_apply]; ring⟩

private lemma kerrNUTBilin_nondegenerate (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    (kerrNUTBilinField M₀ a₀ n₀ x).toBilinForm.Nondegenerate := by
  have hs := sig_val_ne x; have hP := P_val_ne x; have hBA := kerrNUTB_sub_mul_kerrNUTA a₀ n₀ x.val
  have hsep : ∀ u : TangentSpace 𝓘(ℝ, E4) x,
      (∀ w, (kerrNUTBilinField M₀ a₀ n₀ x).toBilinForm u w = 0) → u = 0 := by
    intro u hu; apply (openToE4 x).injective; rw [map_zero]; set u' := openToE4 x u
    have ht (w' : E4) : kerrNUTAmbBilin M₀ a₀ n₀ x.val u' w' = 0 := by
      simpa only [ContinuousLinearMap.toBilinForm_apply, kerrNUTBilinField_apply,
        (openToE4 x).apply_symm_apply] using hu ((openToE4 x).symm w')
    have h1 : u' 0 - kerrNUTA a₀ n₀ x.val * u' 3 = 0 := by
      simpa [kerrNUTAmbBilin_apply, PiLp.single_apply] using ht (EuclideanSpace.single 1 1)
    have h0 : u' 1 = 0 := by
      have hw := ht (kerrNUTB a₀ n₀ x.val • EuclideanSpace.single 0 1 +
        a₀ • EuclideanSpace.single 3 1)
      simp only [kerrNUTAmbBilin_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        h1, zero_mul] at hw
      exact (mul_eq_zero.mp (by rw [← hBA]; linear_combination hw)).resolve_left hs
    have h2 : u' 2 = 0 := by
      have hw := ht (EuclideanSpace.single 2 1)
      simp only [kerrNUTAmbBilin_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, sub_self, zero_mul, mul_one, add_zero, zero_add] at hw
      exact (mul_eq_zero.mp hw).resolve_left (div_ne_zero hs hP)
    have hβ : a₀ * u' 0 - kerrNUTB a₀ n₀ x.val * u' 3 = 0 := by
      have hw := ht (kerrNUTA a₀ n₀ x.val • EuclideanSpace.single 0 1 + EuclideanSpace.single 3 1)
      simp only [kerrNUTAmbBilin_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        h1, h0, h2, sub_self] at hw
      rw [show a₀ * kerrNUTA a₀ n₀ x.val - kerrNUTB a₀ n₀ x.val = -kerrNUTSigma a₀ n₀ x.val by
        linarith] at hw
      exact (mul_eq_zero.mp (by linear_combination hw)).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hP hs)) hs)
    have h3 : u' 3 = 0 :=
      (mul_eq_zero.mp (by rw [← hBA]; linear_combination a₀ * h1 - hβ)).resolve_left hs
    have h0' : u' 0 = 0 := by linear_combination h1 + kerrNUTA a₀ n₀ x.val * h3
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(kerrNUTBilin_isSymm M₀ a₀ n₀ x).eq]; exact hv u⟩

/-- The **ingoing Kerr--NUT vacuum metric** $g_{M_0, a_0, n_0}$ on `kerrNUTDomain a₀ n₀`. -/
def ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := kerrNUTDomain a₀ n₀) where
  toContMDiffSection := ⟨kerrNUTBilinField M₀ a₀ n₀, contMDiff_kerrNUTBilin M₀ a₀ n₀⟩
  symm := kerrNUTBilin_isSymm M₀ a₀ n₀
  nondegenerate := kerrNUTBilin_nondegenerate M₀ a₀ n₀

theorem ingoingKerrNUTMetric_def (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (u w : TangentSpace 𝓘(ℝ, E4) x) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x u w =
      -(kerrNUTDelta M₀ a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val) *
        ((mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 - kerrNUTA a₀ n₀ x.val *
          mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3) * (mvfderiv 𝓘(ℝ, E4) Subtype.val x w 0 -
            kerrNUTA a₀ n₀ x.val * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 3)) +
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 - kerrNUTA a₀ n₀ x.val *
          mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3) * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 1 +
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x w 0 - kerrNUTA a₀ n₀ x.val *
          mvfderiv 𝓘(ℝ, E4) Subtype.val x w 3) * mvfderiv 𝓘(ℝ, E4) Subtype.val x u 1 +
        (kerrNUTSigma a₀ n₀ x.val / kerrNUTP x.val) *
          (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 2 * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 2) +
        (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) *
          ((a₀ * mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 - kerrNUTB a₀ n₀ x.val *
            mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3) * (a₀ * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 0 -
              kerrNUTB a₀ n₀ x.val * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 3)) := by
  change kerrNUTBilinField M₀ a₀ n₀ x u w = _
  rw [kerrNUTBilinField_apply, kerrNUTAmbBilin_apply, openToE4_apply, openToE4_apply]

@[simp, grind =] theorem ingoingKerrNUTMetric_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (u w : TangentSpace 𝓘(ℝ, E4) x) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x u w =
      -(kerrNUTDelta M₀ a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val) *
        ((mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 - kerrNUTA a₀ n₀ x.val *
          mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3) * (mvfderiv 𝓘(ℝ, E4) Subtype.val x w 0 -
            kerrNUTA a₀ n₀ x.val * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 3)) +
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 - kerrNUTA a₀ n₀ x.val *
          mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3) * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 1 +
        (mvfderiv 𝓘(ℝ, E4) Subtype.val x w 0 - kerrNUTA a₀ n₀ x.val *
          mvfderiv 𝓘(ℝ, E4) Subtype.val x w 3) * mvfderiv 𝓘(ℝ, E4) Subtype.val x u 1 +
        (kerrNUTSigma a₀ n₀ x.val / kerrNUTP x.val) *
          (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 2 * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 2) +
        (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) *
          ((a₀ * mvfderiv 𝓘(ℝ, E4) Subtype.val x u 0 - kerrNUTB a₀ n₀ x.val *
            mvfderiv 𝓘(ℝ, E4) Subtype.val x u 3) * (a₀ * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 0 -
              kerrNUTB a₀ n₀ x.val * mvfderiv 𝓘(ℝ, E4) Subtype.val x w 3)) :=
  ingoingKerrNUTMetric_def M₀ a₀ n₀ x u w

private def kerrNUTRationalFrameVec (a₀ n₀ : ℝ) (i : Fin 4) (z : E4) : E4 :=
  match i with
  | 0 => kerrNUTB a₀ n₀ z • EuclideanSpace.single 0 1 + a₀ • EuclideanSpace.single 3 1
  | 1 => EuclideanSpace.single 1 1 | 2 => EuclideanSpace.single 2 1
  | 3 => kerrNUTA a₀ n₀ z • EuclideanSpace.single 0 1 + EuclideanSpace.single 3 1

private def ambRationalField (a₀ n₀ : ℝ) (i : Fin 4) : Π z : E4, TangentSpace 𝓘(ℝ, E4) z :=
  fun z ↦ kerrNUTRationalFrameVec a₀ n₀ i z

/-- Smooth square-root-free rational frame `(U₀, U₁, U₂, U₃)` on `kerrNUTDomain a₀ n₀`. -/
def kerrNUTRationalFrame (a₀ n₀ : ℝ) (i : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    TangentSpace 𝓘(ℝ, E4) x :=
  (openToE4 x).symm (kerrNUTRationalFrameVec a₀ n₀ i x.val)

theorem kerrNUTRationalFrame_def (a₀ n₀ : ℝ) (i : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTRationalFrame a₀ n₀ i x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm (match i with
          | 0 => kerrNUTB a₀ n₀ x.val • EuclideanSpace.single 0 1 + a₀ • EuclideanSpace.single 3 1
          | 1 => EuclideanSpace.single 1 1 | 2 => EuclideanSpace.single 2 1
          | 3 => kerrNUTA a₀ n₀ x.val • EuclideanSpace.single 0 1 +
              EuclideanSpace.single 3 1)) := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

/-- Coordinate image of `kerrNUTRationalFrame a₀ n₀ i x` under the open inclusion `Subtype.val`.
-/
theorem mvfderiv_subtype_val_kerrNUTRationalFrame (a₀ n₀ : ℝ) (i : Fin 4)
    (x : kerrNUTDomain a₀ n₀) :
    mvfderiv 𝓘(ℝ, E4) Subtype.val x (kerrNUTRationalFrame a₀ n₀ i x) =
      match i with
      | 0 => kerrNUTB a₀ n₀ x.val • EuclideanSpace.single 0 1 + a₀ • EuclideanSpace.single 3 1
      | 1 => EuclideanSpace.single 1 1 | 2 => EuclideanSpace.single 2 1
      | 3 => kerrNUTA a₀ n₀ x.val • EuclideanSpace.single 0 1 + EuclideanSpace.single 3 1 := by
  rw [← openToE4_apply, kerrNUTRationalFrame, (openToE4 x).apply_symm_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

private lemma mpullback_kerrNUTRationalFrame (a₀ n₀ : ℝ) (i : Fin 4) :
    VectorField.mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : kerrNUTDomain a₀ n₀ → E4)
        (ambRationalField a₀ n₀ i) = kerrNUTRationalFrame a₀ n₀ i := by
  funext x; rw [VectorField.mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]; rfl

private lemma contDiff_kerrNUTRationalFrameVec (a₀ n₀ : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (kerrNUTRationalFrameVec a₀ n₀ i) := by
  have hx1 : ContDiff ℝ ∞ (fun z : E4 ↦ z 1) := (proj4 1).contDiff
  have hx2 : ContDiff ℝ ∞ (fun z : E4 ↦ z 2) := (proj4 2).contDiff
  have hB : ContDiff ℝ ∞ (kerrNUTB a₀ n₀) := ((hx1.pow 2).add contDiff_const).add contDiff_const
  have hA : ContDiff ℝ ∞ (kerrNUTA a₀ n₀) :=
    (contDiff_const.mul (contDiff_const.sub (hx2.pow 2))).sub (contDiff_const.mul hx2)
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    first | exact contDiff_const | exact (hB.smul contDiff_const).add contDiff_const |
      exact (hA.smul contDiff_const).add contDiff_const

/-- Each rational frame field `kerrNUTRationalFrame a₀ n₀ i` is `C^∞` on `kerrNUTDomain a₀ n₀`. -/
theorem contMDiff_kerrNUTRationalFrame (a₀ n₀ : ℝ) (i : Fin 4) :
    CMDiff ∞ (T% (kerrNUTRationalFrame a₀ n₀ i)) := by
  rw [← mpullback_kerrNUTRationalFrame]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_kerrNUTRationalFrameVec a₀ n₀ i)).mpullback_vectorField contMDiff_subtypeVal
    (fun x ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv)
    le_rfl

/-- Metric pairing table of `ingoingKerrNUTMetric` on the rational frame `kerrNUTRationalFrame`. -/
theorem ingoingKerrNUTMetric_rationalFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j : Fin 4) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x (kerrNUTRationalFrame a₀ n₀ i x)
        (kerrNUTRationalFrame a₀ n₀ j x) =
      match i, j with
      | 0, 0 => -kerrNUTDelta M₀ a₀ n₀ x.val * kerrNUTSigma a₀ n₀ x.val
      | 0, 1 | 1, 0 => kerrNUTSigma a₀ n₀ x.val
      | 2, 2 => kerrNUTSigma a₀ n₀ x.val / kerrNUTP x.val
      | 3, 3 => kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val | _, _ => 0 := by
  have hs_ne := sig_val_ne x
  have hB_eq : kerrNUTB a₀ n₀ x.val = kerrNUTSigma a₀ n₀ x.val + a₀ * kerrNUTA a₀ n₀ x.val := by
    linarith [kerrNUTB_sub_mul_kerrNUTA a₀ n₀ x.val]
  rw [ingoingKerrNUTMetric_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [mvfderiv_subtype_val_kerrNUTRationalFrame, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add, sub_zero] <;>
    (try rw [hB_eq]) <;> first | ring1 | (field_simp [hs_ne]; ring)

/-- Pointwise linear independence of `kerrNUTRationalFrame a₀ n₀` at every `x`. -/
theorem linearIndependent_kerrNUTRationalFrame (a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ kerrNUTRationalFrame a₀ n₀ i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hs_ne := sig_val_ne x; have hP_ne := P_val_ne x
  have hp (k : Fin 4) : ∑ i : Fin 4, c i * ingoingKerrNUTMetric 0 a₀ n₀ x
      (kerrNUTRationalFrame a₀ n₀ i x) (kerrNUTRationalFrame a₀ n₀ k x) = 0 := by
    simpa only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, map_zero,
      _root_.zero_apply] using
      congrArg (fun u ↦ ingoingKerrNUTMetric 0 a₀ n₀ x u (kerrNUTRationalFrame a₀ n₀ k x)) hc
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  simp only [Fin.sum_univ_four, Fin.isValue, ingoingKerrNUTMetric_rationalFrame, mul_zero,
    add_zero, zero_add] at h0 h1 h2 h3
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right hs_ne
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by rw [hc0, zero_mul, zero_add] at h0; exact h0)).resolve_right hs_ne
  have hc2 : c 2 = 0 := (mul_eq_zero.mp h2).resolve_right (div_ne_zero hs_ne hP_ne)
  have hc3 : c 3 = 0 := (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hP_ne hs_ne)
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> assumption

/-- Pointwise basis of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x` formed by
`kerrNUTRationalFrame a₀ n₀`. -/
def kerrNUTRationalBasis (a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_kerrNUTRationalFrame a₀ n₀ x)
    (by simp [TauCeti.finrank_tangentSpace])

theorem kerrNUTRationalBasis_def (a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTRationalBasis a₀ n₀ x = basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_kerrNUTRationalFrame a₀ n₀ x)
      (by simp [TauCeti.finrank_tangentSpace]) := by rfl

@[simp, grind =] theorem kerrNUTRationalBasis_apply (a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i : Fin 4) : kerrNUTRationalBasis a₀ n₀ x i = kerrNUTRationalFrame a₀ n₀ i x := by
  simp [kerrNUTRationalBasis_def]

/-- Dual basis of `kerrNUTRationalBasis a₀ n₀ x` with respect to `ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem dualBasis_kerrNUTRationalBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i : Fin 4) :
    ((ingoingKerrNUTMetric M₀ a₀ n₀ x).toBilinForm.dualBasis
        ((ingoingKerrNUTMetric M₀ a₀ n₀).nondegenerate x) (kerrNUTRationalBasis a₀ n₀ x)) i =
      let sig := kerrNUTSigma a₀ n₀ x.val; let del := kerrNUTDelta M₀ a₀ n₀ x.val
      let P := kerrNUTP x.val; let U := fun k ↦ kerrNUTRationalFrame a₀ n₀ k x
      match i with
      | 0 => sig⁻¹ • U 1
      | 1 => sig⁻¹ • U 0 + (del / sig) • U 1
      | 2 => (P / sig) • U 2
      | 3 => (P * sig)⁻¹ • U 3 := by
  have hs := sig_val_ne x; have hP := P_val_ne x
  refine congrFun (((ingoingKerrNUTMetric M₀ a₀ n₀ x).toBilinForm.dualBasis_eq_iff
    ((ingoingKerrNUTMetric M₀ a₀ n₀).nondegenerate x) (kerrNUTRationalBasis a₀ n₀ x)
    fun k ↦ match k with
      | 0 => (kerrNUTSigma a₀ n₀ x.val)⁻¹ • kerrNUTRationalFrame a₀ n₀ 1 x
      | 1 => (kerrNUTSigma a₀ n₀ x.val)⁻¹ • kerrNUTRationalFrame a₀ n₀ 0 x +
          (kerrNUTDelta M₀ a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val) •
            kerrNUTRationalFrame a₀ n₀ 1 x
      | 2 => (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) • kerrNUTRationalFrame a₀ n₀ 2 x
      | 3 => (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val)⁻¹ •
          kerrNUTRationalFrame a₀ n₀ 3 x).2 fun k j ↦ ?_) i
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl
  all_goals
    simp only [ContinuousLinearMap.toBilinForm_apply, kerrNUTRationalBasis_apply,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ingoingKerrNUTMetric_rationalFrame, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  all_goals field_simp [hs, hP]
  all_goals ring

/-! ### 3. Smooth Lorentzian Orthonormal Frame and Global Signature `(3, 1)` -/

/-- Pointwise Lorentzian orthonormal frame `(e₀, e₁, e₂, e₃)` of `ingoingKerrNUTMetric M₀ a₀ n₀`. -/
def kerrNUTLorentzFrame (M₀ a₀ n₀ : ℝ) (i : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    TangentSpace 𝓘(ℝ, E4) x :=
  let U := fun k ↦ kerrNUTRationalFrame a₀ n₀ k x
  let sig := kerrNUTSigma a₀ n₀ x.val; let del := kerrNUTDelta M₀ a₀ n₀ x.val
  let Px := kerrNUTP x.val
  match i with
  | 0 => (1 / Real.sqrt 2) • (sig⁻¹ • U 0 + (del / (2 * sig) - 1) • U 1)
  | 1 => (1 / Real.sqrt 2) • (sig⁻¹ • U 0 + (del / (2 * sig) + 1) • U 1)
  | 2 => Real.sqrt (Px / sig) • U 2 | 3 => (1 / Real.sqrt (Px * sig)) • U 3

theorem kerrNUTLorentzFrame_def (M₀ a₀ n₀ : ℝ) (i : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTLorentzFrame M₀ a₀ n₀ i x = match i with
      | 0 => (1 / Real.sqrt 2) • ((kerrNUTSigma a₀ n₀ x.val)⁻¹ • kerrNUTRationalFrame a₀ n₀ 0 x +
          (kerrNUTDelta M₀ a₀ n₀ x.val / (2 * kerrNUTSigma a₀ n₀ x.val) - 1) •
            kerrNUTRationalFrame a₀ n₀ 1 x)
      | 1 => (1 / Real.sqrt 2) • ((kerrNUTSigma a₀ n₀ x.val)⁻¹ • kerrNUTRationalFrame a₀ n₀ 0 x +
          (kerrNUTDelta M₀ a₀ n₀ x.val / (2 * kerrNUTSigma a₀ n₀ x.val) + 1) •
            kerrNUTRationalFrame a₀ n₀ 1 x)
      | 2 => Real.sqrt (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) • kerrNUTRationalFrame a₀ n₀ 2 x
      | 3 => (1 / Real.sqrt (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val)) •
          kerrNUTRationalFrame a₀ n₀ 3 x := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

/-- Each Lorentzian orthonormal frame field `kerrNUTLorentzFrame M₀ a₀ n₀ i` is `C^∞`. -/
theorem contMDiff_kerrNUTLorentzFrame (M₀ a₀ n₀ : ℝ) (i : Fin 4) :
    CMDiff ∞ (T% (kerrNUTLorentzFrame M₀ a₀ n₀ i)) := by
  have hx1 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun x : kerrNUTDomain a₀ n₀ ↦ x.val 1) :=
    (proj4 1).contDiff.contMDiff.comp contMDiff_subtypeVal
  have hx2 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun x : kerrNUTDomain a₀ n₀ ↦ x.val 2) :=
    (proj4 2).contDiff.contMDiff.comp contMDiff_subtypeVal
  have hs : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun x : kerrNUTDomain a₀ n₀ ↦ kerrNUTSigma a₀ n₀ x.val) :=
    ((hx1.pow 2).add
      (((contMDiff_const (c := n₀)).add ((contMDiff_const (c := a₀)).mul hx2)).pow 2))
  have hd : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun x : kerrNUTDomain a₀ n₀ ↦ kerrNUTDelta M₀ a₀ n₀ x.val) :=
    ((((hx1.pow 2).sub ((contMDiff_const (c := 2 * M₀)).mul hx1)).add
      (contMDiff_const (c := a₀ ^ 2 - n₀ ^ 2))).congr fun y ↦ by
        simp only [kerrNUTDelta_def, Pi.add_apply, Pi.mul_apply]; ring)
  have hP : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun x : kerrNUTDomain a₀ n₀ ↦ kerrNUTP x.val) :=
    (contMDiff_const (c := (1 : ℝ))).sub (hx2.pow 2)
  have hs_inv : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun x : kerrNUTDomain a₀ n₀ ↦ (kerrNUTSigma a₀ n₀ x.val)⁻¹) := hs.inv₀ sig_val_ne
  have hPS_div : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun x : kerrNUTDomain a₀ n₀ ↦ Real.sqrt (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val)) :=
    fun x ↦ (Real.contDiffAt_sqrt (div_pos (P_val_pos x) (sig_val_pos x)).ne').contMDiffAt.comp x
      ((hP x).mul (hs_inv x))
  have hPS_mul : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞
      (fun x : kerrNUTDomain a₀ n₀ ↦ Real.sqrt (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val)) :=
    fun x ↦ (Real.contDiffAt_sqrt (mul_pos (P_val_pos x) (sig_val_pos x)).ne').contMDiffAt.comp x
      ((hP x).mul (hs x))
  have h01 (c : ℝ) : CMDiff ∞ (T% (fun x : kerrNUTDomain a₀ n₀ ↦
      (1 / Real.sqrt 2) • ((kerrNUTSigma a₀ n₀ x.val)⁻¹ • kerrNUTRationalFrame a₀ n₀ 0 x +
        (kerrNUTDelta M₀ a₀ n₀ x.val / (2 * kerrNUTSigma a₀ n₀ x.val) + c) •
          kerrNUTRationalFrame a₀ n₀ 1 x))) :=
    contMDiff_const.smul_section
      ((hs_inv.smul_section (contMDiff_kerrNUTRationalFrame a₀ n₀ 0)).add_section
        ((((hd.mul (((contMDiff_const (c := (2 : ℝ))).mul hs).inv₀ fun x ↦
            mul_ne_zero two_ne_zero (sig_val_ne x))).congr fun x ↦ by
              simp only [Pi.mul_apply, div_eq_mul_inv]).add
          contMDiff_const).smul_section (contMDiff_kerrNUTRationalFrame a₀ n₀ 1)))
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact (h01 (-1)).congr fun x ↦ by
      simp only [kerrNUTLorentzFrame_def, sub_eq_add_neg]
  · exact (h01 1).congr fun x ↦ by simp only [kerrNUTLorentzFrame_def]
  · exact (hPS_div.smul_section (contMDiff_kerrNUTRationalFrame a₀ n₀ 2)).congr fun x ↦ by
      simp only [kerrNUTLorentzFrame_def]; rfl
  · exact (((contMDiff_const (c := (1 : ℝ))).mul (hPS_mul.inv₀ fun x ↦
      (Real.sqrt_pos.mpr (mul_pos (P_val_pos x) (sig_val_pos x))).ne')).smul_section
        (contMDiff_kerrNUTRationalFrame a₀ n₀ 3)).congr fun x ↦ by
      simp only [kerrNUTLorentzFrame_def, div_eq_mul_inv]; rfl

private lemma sqrt_P_div_sqrt_PS {P S : ℝ} (hP : 0 < P) (hS : 0 < S) :
    Real.sqrt (P / S) / Real.sqrt (P * S) = S⁻¹ := by
  have hsqP : Real.sqrt P ≠ 0 := by positivity
  have hsqS : Real.sqrt S ≠ 0 := by positivity
  rw [Real.sqrt_div hP.le, Real.sqrt_mul hP.le]; field_simp [hsqP, hsqS]; rw [Real.sq_sqrt hS.le]

/-- Orthonormality table of `ingoingKerrNUTMetric M₀ a₀ n₀` on `kerrNUTLorentzFrame`. -/
theorem ingoingKerrNUTMetric_lorentzFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i j : Fin 4) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x (kerrNUTLorentzFrame M₀ a₀ n₀ i x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ j x) = if i = j then lorentzSign4 i else 0 := by
  have hs_pos := sig_val_pos x; have hP_pos := P_val_pos x
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hPS_sq : Real.sqrt (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) ^ 2 =
      kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val := Real.sq_sqrt (div_pos hP_pos hs_pos).le
  have hPmS_sq : Real.sqrt (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val) ^ 2 =
      kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val := Real.sq_sqrt (mul_pos hP_pos hs_pos).le
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [kerrNUTLorentzFrame_def, map_smul, map_add, _root_.smul_apply, _root_.add_apply,
      smul_eq_mul, ingoingKerrNUTMetric_rationalFrame, ↓reduceIte, Fin.reduceEq, lorentzSign4_zero,
      lorentzSign4_one, lorentzSign4_two, lorentzSign4_three, mul_zero, add_zero] <;>
  first | ring1 | (field_simp; simp only [h2_sq, hPS_sq, hPmS_sq])
  all_goals first | ring1 | field_simp [hs_pos.ne']

/-- Pointwise linear independence of `kerrNUTLorentzFrame M₀ a₀ n₀` at every `x`. -/
theorem linearIndependent_kerrNUTLorentzFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ kerrNUTLorentzFrame M₀ a₀ n₀ i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj := congrArg (fun u ↦
    ingoingKerrNUTMetric M₀ a₀ n₀ x u (kerrNUTLorentzFrame M₀ a₀ n₀ j x)) hc
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ingoingKerrNUTMetric_lorentzFrame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, map_zero, _root_.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (lorentzSign4_ne_zero j)

/-- Pointwise positively-oriented Lorentzian orthonormal basis of `ingoingKerrNUTMetric M₀ a₀ n₀`
at `x : kerrNUTDomain a₀ n₀`. -/
def kerrNUTLorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_kerrNUTLorentzFrame M₀ a₀ n₀ x)
    (by simp [TauCeti.finrank_tangentSpace])

theorem kerrNUTLorentzBasis_def (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTLorentzBasis M₀ a₀ n₀ x = basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_kerrNUTLorentzFrame M₀ a₀ n₀ x)
      (by simp [TauCeti.finrank_tangentSpace]) := by rfl

@[simp, grind =] theorem kerrNUTLorentzBasis_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i : Fin 4) : kerrNUTLorentzBasis M₀ a₀ n₀ x i = kerrNUTLorentzFrame M₀ a₀ n₀ i x := by
  simp [kerrNUTLorentzBasis_def]

/-- Metric pairing table of `ingoingKerrNUTMetric M₀ a₀ n₀` on `kerrNUTLorentzBasis`. -/
theorem ingoingKerrNUTMetric_lorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i j : Fin 4) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x (kerrNUTLorentzBasis M₀ a₀ n₀ x i)
        (kerrNUTLorentzBasis M₀ a₀ n₀ x j) = if i = j then lorentzSign4 i else 0 := by
  rw [kerrNUTLorentzBasis_apply, kerrNUTLorentzBasis_apply, ingoingKerrNUTMetric_lorentzFrame]

/-- At every point `x : kerrNUTDomain a₀ n₀`, `kerrNUTLorentzBasis M₀ a₀ n₀ x` is positively
oriented with respect to `kerrNUTOrientation a₀ n₀`. -/
theorem kerrNUTLorentzBasis_orientation (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    (kerrNUTLorentzBasis M₀ a₀ n₀ x).orientation = (kerrNUTOrientation a₀ n₀).orientationAt x := by
  let bStd : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) (x : E4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let bE : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) (x : E4)) :=
    (kerrNUTLorentzBasis M₀ a₀ n₀ x).map (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).toLinearEquiv
  have hbb' (i : Fin 4) : mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4)
      (Subtype.val : kerrNUTDomain a₀ n₀ → E4) x (kerrNUTLorentzBasis M₀ a₀ n₀ x i) = bE i := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
  let oAmb : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) E4 (Fin 4) :=
    TauCeti.Manifold.Orientation.model
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) (by simp)
  refine ((TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (kerrNUTLorentzBasis M₀ a₀ n₀ x) bE hbb').mp
    (oAmb.isOrientationPreservingAt_restrict (kerrNUTDomain a₀ n₀) x)).mpr ?_
  rw [TauCeti.Manifold.Orientation.orientationAt_model]; change bE.orientation = bStd.orientation
  rw [eq_comm, bStd.orientation_eq_iff_det_pos bE, bStd.det_apply]
  have hs_pos := sig_val_pos x; have hP_pos := P_val_pos x
  have hopen (k : Fin 4) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x (kerrNUTRationalFrame a₀ n₀ k x)) =
      kerrNUTRationalFrameVec a₀ n₀ k x.val := by
    change openToE4 x _ = _; rw [openToE4_apply, mvfderiv_subtype_val_kerrNUTRationalFrame]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl
  have hcol (i j : Fin 4) : (bStd.toMatrix bE) i j =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val (bE j)) i := by
    rw [Module.Basis.toMatrix_apply]
    change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val (bE j))) i = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hdet_eq : (bStd.toMatrix bE).det = (kerrNUTSigma a₀ n₀ x.val)⁻¹ := by
    rw [Matrix.det_fin_four]
    simp only [hcol, bE, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def, map_smul, map_add, hopen,
      kerrNUTRationalFrameVec, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    calc _ = ((kerrNUTB a₀ n₀ x.val - a₀ * kerrNUTA a₀ n₀ x.val) / kerrNUTSigma a₀ n₀ x.val) *
          ((Real.sqrt 2 ^ 2)⁻¹ * 2) * (Real.sqrt (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) /
            Real.sqrt (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val)) := by ring
      _ = (kerrNUTSigma a₀ n₀ x.val)⁻¹ := by
          rw [kerrNUTB_sub_mul_kerrNUTA, Real.sq_sqrt (by norm_num),
            sqrt_P_div_sqrt_PS hP_pos hs_pos]; field_simp [hs_pos.ne']
  rw [hdet_eq]; exact inv_pos.mpr hs_pos

/-- The ingoing Kerr--NUT metric has global Lorentzian signature `(3, 1)` on `kerrNUTDomain`. -/
theorem isLorentzianMetric_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) :
    IsLorentzianMetric 3 (ingoingKerrNUTMetric M₀ a₀ n₀) :=
  (isLorentzianMetric_iff 3 (ingoingKerrNUTMetric M₀ a₀ n₀)).mpr fun x ↦
    signature_eq_of_lorentzBasis (ingoingKerrNUTMetric M₀ a₀ n₀) x
      (kerrNUTLorentzBasis M₀ a₀ n₀ x) (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x)

end Lorentzian

end
