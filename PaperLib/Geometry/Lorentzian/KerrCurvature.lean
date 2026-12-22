module

public import PaperLib.Geometry.Lorentzian.KerrMetric

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Ingoing Kerr--NUT Connection, Curvature, Riemann Tensor, and Ricci-Flatness

Closed-form differential geometry of the ingoing Kerr--NUT metric `ingoingKerrNUTMetric M₀ a₀ n₀`
in the square-root-free rational frame `kerrNUTRationalFrame a₀ n₀` on `kerrNUTDomain a₀ n₀`:

1. **Lie brackets and Levi-Civita connection**: closed-form Lie brackets
   `mlieBracket_kerrNUTRationalFrame` and Koszul evaluation of all `16` covariant derivatives
   `leviCivitaConnection_kerrNUTRationalFrame` (`kerrNUTConnCoeff`, `kerrNUTConnFrame`).
2. **Curvature, Riemann tensor, and Ricci-flatness**: exact `(1, 3)` curvature
   `curvatureTensor_kerrNUTRationalFrame` and `(0, 4)` Riemann tensor
   `riemannTensor_kerrNUTRationalFrame` in terms of `kerrNUTN1` and `kerrNUTN2`, proving global
   Ricci-flatness (`Ric = 0`), `IsEinsteinWith ... 0`, `IsEinstein`, `scalarCurvature = 0`,
   `schoutenTensor = 0`, and `penroseWeylTensor = -riemannTensor`.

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

private lemma ord4_cases {a b : Fin 4} (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega

private def mux4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃

private lemma sig_val_ne {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    kerrNUTSigma a₀ n₀ x.val ≠ 0 := kerrNUTSigma_ne_zero x.property

private lemma P_val_ne {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    kerrNUTP x.val ≠ 0 := kerrNUTP_ne_zero x.property

private def openToE4 {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) : TangentSpace 𝓘(ℝ, E4) x ≃L[ℝ] E4 :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val)

private def kerrNUTRationalFrameVec (a₀ n₀ : ℝ) (i : Fin 4) (z : E4) : E4 :=
  match i with
  | 0 => kerrNUTB a₀ n₀ z • EuclideanSpace.single 0 1 + a₀ • EuclideanSpace.single 3 1
  | 1 => EuclideanSpace.single 1 1 | 2 => EuclideanSpace.single 2 1
  | 3 => kerrNUTA a₀ n₀ z • EuclideanSpace.single 0 1 + EuclideanSpace.single 3 1

private def ambRationalField (a₀ n₀ : ℝ) (i : Fin 4) : Π z : E4, TangentSpace 𝓘(ℝ, E4) z :=
  fun z ↦ kerrNUTRationalFrameVec a₀ n₀ i z

private lemma openToE4_rationalFrame (a₀ n₀ : ℝ) (i : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    openToE4 x (kerrNUTRationalFrame a₀ n₀ i x) = kerrNUTRationalFrameVec a₀ n₀ i x.val := by
  have h1 : openToE4 x (kerrNUTRationalFrame a₀ n₀ i x) =
      mvfderiv 𝓘(ℝ, E4) (Subtype.val : kerrNUTDomain a₀ n₀ → E4) x
        (kerrNUTRationalFrame a₀ n₀ i x) := by
    rw [openToE4, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.mvfderiv_subtype_val_apply]
  rw [h1, mvfderiv_subtype_val_kerrNUTRationalFrame]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

private lemma mpullback_kerrNUTRationalFrame (a₀ n₀ : ℝ) (i : Fin 4) :
    mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : kerrNUTDomain a₀ n₀ → E4)
        (ambRationalField a₀ n₀ i) = kerrNUTRationalFrame a₀ n₀ i := by
  funext x; rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe, kerrNUTRationalFrame_def]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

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

private lemma mdifferentiableAt_kerrNUTRationalFrame (a₀ n₀ : ℝ) (i : Fin 4)
    (x : kerrNUTDomain a₀ n₀) : MDiffAt (T% (kerrNUTRationalFrame a₀ n₀ i)) x :=
  (contMDiff_kerrNUTRationalFrame a₀ n₀ i x).mdifferentiableAt (by simp)

private lemma eq_of_forall_rationalFrame_eq (M₀ a₀ n₀ : ℝ) {x : kerrNUTDomain a₀ n₀}
    {u w : TangentSpace 𝓘(ℝ, E4) x}
    (h : ∀ k : Fin 4, ingoingKerrNUTMetric M₀ a₀ n₀ x u (kerrNUTRationalFrame a₀ n₀ k x) =
      ingoingKerrNUTMetric M₀ a₀ n₀ x w (kerrNUTRationalFrame a₀ n₀ k x)) : u = w := by
  rw [← sub_eq_zero]
  refine ((ingoingKerrNUTMetric M₀ a₀ n₀).nondegenerate x).1 _ fun z ↦ ?_
  rw [← (kerrNUTRationalBasis a₀ n₀ x).sum_repr z]
  simp only [map_sum, map_smul, smul_eq_mul, kerrNUTRationalBasis_apply, map_sub,
    LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero,
    Finset.sum_const_zero]

/-! ### 1. Lie Brackets and Levi-Civita Connection on `kerrNUTRationalFrame` -/

private structure RYV where (val dr dy : ℝ)

private abbrev RYV.const (c : ℝ) : RYV := ⟨c, 0, 0⟩

private abbrev RYV.neg (a : RYV) : RYV := ⟨-a.val, -a.dr, -a.dy⟩

private abbrev RYV.add (a b : RYV) : RYV := ⟨a.val + b.val, a.dr + b.dr, a.dy + b.dy⟩

private abbrev RYV.sub (a b : RYV) : RYV := ⟨a.val - b.val, a.dr - b.dr, a.dy - b.dy⟩

private abbrev RYV.mul (a b : RYV) : RYV :=
  ⟨a.val * b.val, a.dr * b.val + a.val * b.dr, a.dy * b.val + a.val * b.dy⟩

private abbrev RYV.div (a b : RYV) : RYV :=
  ⟨a.val / b.val, (a.dr * b.val - a.val * b.dr) / b.val ^ 2,
    (a.dy * b.val - a.val * b.dy) / b.val ^ 2⟩

private abbrev RYV.sq (a : RYV) : RYV := ⟨a.val ^ 2, 2 * a.val * a.dr, 2 * a.val * a.dy⟩

private def RYF (z : E4) (f : E4 → ℝ) (v : RYV) : Prop :=
  f z = v.val ∧ HasFDerivAt f (v.dr • proj4 1 + v.dy • proj4 2) z

private lemma ryf_const (z : E4) (c : ℝ) : RYF z (fun _ ↦ c) (RYV.const c) :=
  ⟨rfl, by simpa using hasFDerivAt_const c z⟩

private lemma ryf_r (z : E4) : RYF z (fun w ↦ w 1) ⟨z 1, 1, 0⟩ :=
  ⟨rfl, by simpa [proj4] using (proj4 1).hasFDerivAt (x := z)⟩

private lemma ryf_y (z : E4) : RYF z (fun w ↦ w 2) ⟨z 2, 0, 1⟩ :=
  ⟨rfl, by simpa [proj4] using (proj4 2).hasFDerivAt (x := z)⟩

private lemma ryf_congr_v {z : E4} {f : E4 → ℝ} {a b : RYV} (h : RYF z f a)
    (hv : a.val = b.val) (hdr : a.dr = b.dr) (hdy : a.dy = b.dy) : RYF z f b :=
  ⟨h.1.trans hv, hdr ▸ hdy ▸ h.2⟩

private lemma ryf_neg {z : E4} {f : E4 → ℝ} {a : RYV} (h : RYF z f a) :
    RYF z (fun w ↦ -f w) a.neg :=
  ⟨congrArg Neg.neg h.1, by
    rw [show (-a.dr) • proj4 1 + (-a.dy) • proj4 2 = -(a.dr • proj4 1 + a.dy • proj4 2) by
      ext w; simp; ring]
    exact h.2.neg⟩

private lemma ryf_add {z : E4} {f g : E4 → ℝ} {a b : RYV} (hf : RYF z f a) (hg : RYF z g b) :
    RYF z (fun w ↦ f w + g w) (a.add b) :=
  ⟨congrArg₂ (· + ·) hf.1 hg.1, by
    rw [show (a.dr + b.dr) • proj4 1 + (a.dy + b.dy) • proj4 2 =
      (a.dr • proj4 1 + a.dy • proj4 2) + (b.dr • proj4 1 + b.dy • proj4 2) by ext w; simp; ring]
    exact hf.2.add hg.2⟩

private lemma ryf_sub {z : E4} {f g : E4 → ℝ} {a b : RYV} (hf : RYF z f a) (hg : RYF z g b) :
    RYF z (fun w ↦ f w - g w) (a.sub b) :=
  ⟨congrArg₂ (· - ·) hf.1 hg.1, by
    rw [show (a.dr - b.dr) • proj4 1 + (a.dy - b.dy) • proj4 2 =
      (a.dr • proj4 1 + a.dy • proj4 2) - (b.dr • proj4 1 + b.dy • proj4 2) by ext w; simp; ring]
    exact hf.2.sub hg.2⟩

private lemma ryf_mul {z : E4} {f g : E4 → ℝ} {a b : RYV} (hf : RYF z f a) (hg : RYF z g b) :
    RYF z (fun w ↦ f w * g w) (a.mul b) :=
  ⟨congrArg₂ (· * ·) hf.1 hg.1, by
    rw [show (a.dr * b.val + a.val * b.dr) • proj4 1 + (a.dy * b.val + a.val * b.dy) • proj4 2 =
      f z • (b.dr • proj4 1 + b.dy • proj4 2) + g z • (a.dr • proj4 1 + a.dy • proj4 2) by
      ext w; simp [hf.1, hg.1]; ring]
    exact hf.2.mul hg.2⟩

private lemma ryf_div {z : E4} {f g : E4 → ℝ} {a b : RYV} (hf : RYF z f a) (hg : RYF z g b)
    (hb : b.val ≠ 0) : RYF z (fun w ↦ f w / g w) (a.div b) := by
  refine ⟨congrArg₂ (· / ·) hf.1 hg.1, ?_⟩
  have hd : f z • (-(g z ^ 2)⁻¹ • (b.dr • proj4 1 + b.dy • proj4 2)) +
      (g z)⁻¹ • (a.dr • proj4 1 + a.dy • proj4 2) =
      ((a.dr * b.val - a.val * b.dr) / b.val ^ 2) • proj4 1 +
        ((a.dy * b.val - a.val * b.dy) / b.val ^ 2) • proj4 2 := by
    ext w; simp [hf.1, hg.1]; field_simp [hb]; ring
  rw [show (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _, ← hd]
  exact hf.2.mul ((hasDerivAt_inv (hg.1.symm ▸ hb)).comp_hasFDerivAt z hg.2)

private lemma ryf_sq {z : E4} {f : E4 → ℝ} {a : RYV} (hf : RYF z f a) :
    RYF z (fun w ↦ f w ^ 2) a.sq := by
  simpa only [← sq] using ryf_congr_v (ryf_mul hf hf) (by ring) (by ring) (by ring)

private lemma RYF.mdiffAt {a₀ n₀ : ℝ} {x : kerrNUTDomain a₀ n₀} {f : E4 → ℝ} {v : RYV}
    (h : RYF x.val f v) : MDiffAt (fun y : kerrNUTDomain a₀ n₀ ↦ f y.val) x :=
  h.2.differentiableAt.mdifferentiableAt.comp x
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)

private lemma RYF.mvfderiv_eq {a₀ n₀ : ℝ} {x : kerrNUTDomain a₀ n₀} {f : E4 → ℝ} {v : RYV}
    (h : RYF x.val f v) (i : Fin 4) :
    mvfderiv 𝓘(ℝ, E4) (fun y : kerrNUTDomain a₀ n₀ ↦ f y.val) x (kerrNUTRationalFrame a₀ n₀ i x) =
      mux4 0 v.dr v.dy 0 i := by
  rw [show (fun y : kerrNUTDomain a₀ n₀ ↦ f y.val) = f ∘ Subtype.val from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt h.2.differentiableAt
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
    h.2.fderiv, mvfderiv_subtype_val_kerrNUTRationalFrame]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, proj4, EuclideanSpace.coe_proj]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [mux4]

private lemma ryf_rho (a₀ n₀ : ℝ) (z : E4) :
    RYF z (kerrNUTRho a₀ n₀) ⟨kerrNUTRho a₀ n₀ z, 0, a₀⟩ :=
  ryf_congr_v (ryf_add (ryf_const z n₀) (ryf_mul (ryf_const z a₀) (ryf_y z)))
    rfl (by ring) (by ring)

private lemma ryf_sig (a₀ n₀ : ℝ) (z : E4) :
    RYF z (kerrNUTSigma a₀ n₀) ⟨kerrNUTSigma a₀ n₀ z, 2 * z 1, 2 * a₀ * kerrNUTRho a₀ n₀ z⟩ :=
  ryf_congr_v (ryf_add (ryf_sq (ryf_r z)) (ryf_sq (ryf_rho a₀ n₀ z))) rfl (by ring) (by ring)

private lemma ryf_del (M₀ a₀ n₀ : ℝ) (z : E4) :
    RYF z (kerrNUTDelta M₀ a₀ n₀) ⟨kerrNUTDelta M₀ a₀ n₀ z, 2 * (z 1 - M₀), 0⟩ :=
  ryf_congr_v (ryf_sub (ryf_add (ryf_sub (ryf_sq (ryf_r z))
    (ryf_mul (ryf_const z (2 * M₀)) (ryf_r z))) (ryf_sq (ryf_const z a₀)))
    (ryf_sq (ryf_const z n₀))) rfl (by ring) (by ring)

private lemma ryf_P (z : E4) : RYF z kerrNUTP ⟨kerrNUTP z, 0, -2 * z 2⟩ :=
  ryf_congr_v (ryf_sub (ryf_const z 1) (ryf_sq (ryf_y z))) rfl (by ring) (by ring)

private lemma ryf_A (a₀ n₀ : ℝ) (z : E4) :
    RYF z (kerrNUTA a₀ n₀) ⟨kerrNUTA a₀ n₀ z, 0, -2 * kerrNUTRho a₀ n₀ z⟩ :=
  ryf_congr_v (ryf_sub (ryf_mul (ryf_const z a₀) (ryf_P z))
    (ryf_mul (ryf_const z (2 * n₀)) (ryf_y z))) rfl (by ring) (by rw [kerrNUTRho_def]; ring)

private lemma ryf_B (a₀ n₀ : ℝ) (z : E4) :
    RYF z (kerrNUTB a₀ n₀) ⟨kerrNUTB a₀ n₀ z, 2 * z 1, 0⟩ :=
  ryf_congr_v (ryf_add (ryf_add (ryf_sq (ryf_r z)) (ryf_sq (ryf_const z a₀)))
    (ryf_sq (ryf_const z n₀))) rfl (by ring) (by ring)

/-- Closed-form Lie bracket table `[U_i, U_j]` on `kerrNUTRationalFrame a₀ n₀`. -/
def kerrNUTBracketFrame (a₀ n₀ : ℝ) (i j : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    TangentSpace 𝓘(ℝ, E4) x :=
  let U := fun k ↦ kerrNUTRationalFrame a₀ n₀ k x
  let sig := kerrNUTSigma a₀ n₀ x.val; let r := x.val 1; let ρ := kerrNUTRho a₀ n₀ x.val
  match i, j with
  | 0, 1 => (-2 * r / sig) • (U 0 - a₀ • U 3) | 1, 0 => (2 * r / sig) • (U 0 - a₀ • U 3)
  | 2, 3 => (-2 * ρ / sig) • (U 0 - a₀ • U 3) | 3, 2 => (2 * ρ / sig) • (U 0 - a₀ • U 3)
  | _, _ => 0

theorem kerrNUTBracketFrame_def (a₀ n₀ : ℝ) (i j : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTBracketFrame a₀ n₀ i j x =
      match i, j with
      | 0, 1 => (-2 * x.val 1 / kerrNUTSigma a₀ n₀ x.val) •
          (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x)
      | 1, 0 => (2 * x.val 1 / kerrNUTSigma a₀ n₀ x.val) •
          (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x)
      | 2, 3 => (-2 * kerrNUTRho a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val) •
          (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x)
      | 3, 2 => (2 * kerrNUTRho a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val) •
          (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x)
      | _, _ => 0 := by rfl

private lemma fderiv_kerrNUTRationalFrameVec (a₀ n₀ : ℝ) (j : Fin 4) (z v : E4) :
    fderiv ℝ (kerrNUTRationalFrameVec a₀ n₀ j) z v =
      match j with
      | 0 => (2 * z 1 * v 1) • EuclideanSpace.single 0 1 | 1 => 0 | 2 => 0
      | 3 => (-2 * kerrNUTRho a₀ n₀ z * v 2) • EuclideanSpace.single 0 1 := by
  have hB := (ryf_B a₀ n₀ z).2; have hA := (ryf_A a₀ n₀ z).2
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rw [show kerrNUTRationalFrameVec a₀ n₀ 0 = fun w ↦
        kerrNUTB a₀ n₀ w • EuclideanSpace.single 0 1 + a₀ • EuclideanSpace.single 3 1 from rfl,
      ((hB.smul_const _).add_const _).fderiv]; simp [proj4, mul_assoc]
  · change fderiv ℝ (fun _ : E4 ↦ (EuclideanSpace.single 1 1 : E4)) z v = 0; simp
  · change fderiv ℝ (fun _ : E4 ↦ (EuclideanSpace.single 2 1 : E4)) z v = 0; simp
  · rw [show kerrNUTRationalFrameVec a₀ n₀ 3 = fun w ↦
        kerrNUTA a₀ n₀ w • EuclideanSpace.single 0 1 + EuclideanSpace.single 3 1 from rfl,
      ((hA.smul_const _).add_const _).fderiv]; simp [proj4, mul_assoc]

/-- Exact manifold Lie brackets `[U_i, U_j]` of all pairs in `kerrNUTRationalFrame a₀ n₀`. -/
@[simp] theorem mlieBracket_kerrNUTRationalFrame (a₀ n₀ : ℝ) (i j : Fin 4)
    (x : kerrNUTDomain a₀ n₀) :
    mlieBracket 𝓘(ℝ, E4) (kerrNUTRationalFrame a₀ n₀ i) (kerrNUTRationalFrame a₀ n₀ j) x =
      kerrNUTBracketFrame a₀ n₀ i j x := by
  have hs_ne := sig_val_ne x
  have hB_eq : kerrNUTB a₀ n₀ x.val = kerrNUTSigma a₀ n₀ x.val + a₀ * kerrNUTA a₀ n₀ x.val := by
    linarith [kerrNUTB_sub_mul_kerrNUTA a₀ n₀ x.val]
  have hmd (k : Fin 4) : MDiffAt (T% (ambRationalField a₀ n₀ k)) x.val :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      (contDiff_kerrNUTRationalFrameVec a₀ n₀ k)).mdifferentiableAt (by simp) (x := x.val)
  have hpull := mpullback_mlieBracket (I := 𝓘(ℝ, E4)) (I' := 𝓘(ℝ, E4))
    (f := (Subtype.val : kerrNUTDomain a₀ n₀ → E4))
    (V := ambRationalField a₀ n₀ i) (W := ambRationalField a₀ n₀ j) (hmd i) (hmd j)
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E4)) (U := kerrNUTDomain a₀ n₀) (n := 2) x) (by simp)
  apply (openToE4 x).injective
  rw [← mpullback_kerrNUTRationalFrame a₀ n₀ i, ← mpullback_kerrNUTRationalFrame a₀ n₀ j, ← hpull]
  have hbr : openToE4 x (mpullback 𝓘(ℝ, E4) 𝓘(ℝ, E4) Subtype.val
        (mlieBracket 𝓘(ℝ, E4) (ambRationalField a₀ n₀ i) (ambRationalField a₀ n₀ j)) x) =
      fderiv ℝ (kerrNUTRationalFrameVec a₀ n₀ j) x.val (kerrNUTRationalFrameVec a₀ n₀ i x.val) -
        fderiv ℝ (kerrNUTRationalFrameVec a₀ n₀ i) x.val
            (kerrNUTRationalFrameVec a₀ n₀ j x.val) := by
    simp only [openToE4, ContinuousLinearEquiv.trans_apply, mpullback_apply,
      TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      NormedSpace.fromTangentSpace_apply]
    rw [mlieBracket_eq_lieBracket]; rfl
  rw [hbr, fderiv_kerrNUTRationalFrameVec, fderiv_kerrNUTRationalFrameVec]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, kerrNUTBracketFrame_def, map_smul, map_sub, map_zero,
      openToE4_rationalFrame, kerrNUTRationalFrameVec, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
      sub_zero, zero_sub]
  all_goals first | exact sub_self _ |
    (ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.single_apply,
        PiLp.zero_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, sub_zero, neg_zero] <;> (try rw [hB_eq]) <;>
      first | ring1 | (field_simp [hs_ne]; ring))

private def connRYV (M₀ a₀ r y ρ sig del P : ℝ) : Fin 4 → Fin 4 → Fin 4 → RYV :=
  let r' : RYV := ⟨r, 1, 0⟩; let y' : RYV := ⟨y, 0, 1⟩
  let ρ' : RYV := ⟨ρ, 0, a₀⟩; let S : RYV := ⟨sig, 2 * r, 2 * a₀ * ρ⟩
  let D : RYV := ⟨del, 2 * (r - M₀), 0⟩; let P' : RYV := ⟨P, 0, -2 * y⟩
  let ca := RYV.const a₀; let nca := RYV.const (-a₀); let PS := P'.mul S; let Z := RYV.const 0
  let K₁ := ((r'.sub (RYV.const M₀)).mul S).sub (r'.mul D)
  let K₂ := (y'.mul S).add ((ca.mul P').mul ρ'); let K₃ := (y'.mul S).sub ((ca.mul P').mul ρ')
  let c02 := mux4 (ca.mul ρ' |>.div S) Z Z (ρ'.neg.mul D |>.div PS)
  let c03 := mux4 (nca.mul P' |>.mul r' |>.div S) (nca.mul P' |>.mul r' |>.mul D |>.div S)
    (P'.mul ρ' |>.mul D |>.div S) Z
  let c12 := mux4 Z (ca.mul ρ' |>.div S) (r'.div S) (ρ'.div PS)
  let c13 := mux4 Z (ca.mul P' |>.mul r' |>.div S) (P'.neg.mul ρ' |>.div S) (r'.div S)
  mux4
    (mux4 (mux4 (K₁.div S) (D.mul K₁ |>.div S) ((ca.mul P' |>.mul ρ').mul D |>.div S) Z)
      (mux4 Z (K₁.neg.div S) (nca.mul P' |>.mul ρ' |>.div S) (ca.mul r' |>.div S)) c02 c03)
    (mux4 (mux4 ((RYV.const 2).mul r' |>.div S) (K₁.neg.div S) (nca.mul P' |>.mul ρ' |>.div S)
        (nca.mul r' |>.div S)) (mux4 Z Z Z Z) c12 c13)
    (mux4 c02 c12 (mux4 (r'.neg.div PS) (r'.neg.mul D |>.div PS) (K₂.div PS) Z)
      (mux4 (ρ'.neg.div S) Z Z (K₃.neg.div PS)))
    (mux4 c03 c13 (mux4 (ρ'.div S) Z Z (K₂.neg.div PS))
      (mux4 (P'.neg.mul r' |>.div S) (P'.neg.mul r' |>.mul D |>.div S) (P'.mul K₂ |>.div S) Z))

private abbrev connAlg (M₀ a₀ r y ρ sig del P : ℝ) (i j m : Fin 4) : ℝ :=
  (connRYV M₀ a₀ r y ρ sig del P i j m).val

/-- Exact Levi-Civita connection coefficients `Γ^m_{ij}` of `ingoingKerrNUTMetric` in
`kerrNUTRationalFrame`. -/
def kerrNUTConnCoeff (M₀ a₀ n₀ : ℝ) (i j m : Fin 4) (z : E4) : ℝ :=
  connAlg M₀ a₀ (z 1) (z 2) (kerrNUTRho a₀ n₀ z) (kerrNUTSigma a₀ n₀ z)
    (kerrNUTDelta M₀ a₀ n₀ z) (kerrNUTP z) i j m

theorem kerrNUTConnCoeff_def (M₀ a₀ n₀ : ℝ) (i j m : Fin 4) (z : E4) :
    kerrNUTConnCoeff M₀ a₀ n₀ i j m z =
      let sig := kerrNUTSigma a₀ n₀ z; let del := kerrNUTDelta M₀ a₀ n₀ z
      let ρ := kerrNUTRho a₀ n₀ z; let P := kerrNUTP z
      let K₁ := (z 1 - M₀) * sig - z 1 * del
      let K₂ := z 2 * sig + a₀ * P * ρ; let K₃ := z 2 * sig - a₀ * P * ρ
      match i, j, m with
      | 0, 0, 0 => K₁ / sig | 0, 0, 1 => del * K₁ / sig | 0, 0, 2 => a₀ * P * ρ * del / sig
      | 0, 1, 1 => -K₁ / sig | 0, 1, 2 => -a₀ * P * ρ / sig | 0, 1, 3 => a₀ * z 1 / sig
      | 0, 2, 0 => a₀ * ρ / sig | 0, 2, 3 => -ρ * del / (P * sig)
      | 0, 3, 0 => -a₀ * P * z 1 / sig | 0, 3, 1 => -a₀ * P * z 1 * del / sig
      | 0, 3, 2 => P * ρ * del / sig | 1, 0, 0 => 2 * z 1 / sig | 1, 0, 1 => -K₁ / sig
      | 1, 0, 2 => -a₀ * P * ρ / sig | 1, 0, 3 => -a₀ * z 1 / sig | 1, 2, 1 => a₀ * ρ / sig
      | 1, 2, 2 => z 1 / sig | 1, 2, 3 => ρ / (P * sig) | 1, 3, 1 => a₀ * P * z 1 / sig
      | 1, 3, 2 => -P * ρ / sig | 1, 3, 3 => z 1 / sig | 2, 0, 0 => a₀ * ρ / sig
      | 2, 0, 3 => -ρ * del / (P * sig) | 2, 1, 1 => a₀ * ρ / sig | 2, 1, 2 => z 1 / sig
      | 2, 1, 3 => ρ / (P * sig) | 2, 2, 0 => -z 1 / (P * sig)
      | 2, 2, 1 => -z 1 * del / (P * sig) | 2, 2, 2 => K₂ / (P * sig) | 2, 3, 0 => -ρ / sig
      | 2, 3, 3 => -K₃ / (P * sig) | 3, 0, 0 => -a₀ * P * z 1 / sig
      | 3, 0, 1 => -a₀ * P * z 1 * del / sig | 3, 0, 2 => P * ρ * del / sig
      | 3, 1, 1 => a₀ * P * z 1 / sig | 3, 1, 2 => -P * ρ / sig | 3, 1, 3 => z 1 / sig
      | 3, 2, 0 => ρ / sig | 3, 2, 3 => -K₂ / (P * sig) | 3, 3, 0 => -P * z 1 / sig
      | 3, 3, 1 => -P * z 1 * del / sig | 3, 3, 2 => P * K₂ / sig | _, _, _ => 0 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;> rfl

/-- Closed-form Levi-Civita covariant derivative table `∇_{U_i} U_j` on `kerrNUTRationalFrame`. -/
def kerrNUTConnFrame (M₀ a₀ n₀ : ℝ) (i j : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    TangentSpace 𝓘(ℝ, E4) x :=
  ∑ m : Fin 4, kerrNUTConnCoeff M₀ a₀ n₀ i j m x.val • kerrNUTRationalFrame a₀ n₀ m x

theorem kerrNUTConnFrame_def (M₀ a₀ n₀ : ℝ) (i j : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTConnFrame M₀ a₀ n₀ i j x =
      ∑ m : Fin 4, kerrNUTConnCoeff M₀ a₀ n₀ i j m x.val • kerrNUTRationalFrame a₀ n₀ m x := by rfl

private def dgAlg (M₀ a₀ r y ρ sig del P : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  mux4 (mux4 (mux4 0 0 0 0) (mux4 0 0 0 0) (mux4 0 0 0 0) (mux4 0 0 0 0))
    (mux4 (mux4 (-(2 * (r - M₀) * sig + 2 * r * del)) (2 * r) 0 0) (mux4 (2 * r) 0 0 0)
      (mux4 0 0 (2 * r / P) 0) (mux4 0 0 0 (2 * r * P)))
    (mux4 (mux4 (-2 * a₀ * ρ * del) (2 * a₀ * ρ) 0 0) (mux4 (2 * a₀ * ρ) 0 0 0)
      (mux4 0 0 ((2 * a₀ * ρ * P + 2 * y * sig) / P ^ 2) 0)
      (mux4 0 0 0 (2 * a₀ * P * ρ - 2 * y * sig)))
    (mux4 (mux4 0 0 0 0) (mux4 0 0 0 0) (mux4 0 0 0 0) (mux4 0 0 0 0))

private lemma mvfderiv_rationalFrame_metric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i p q : Fin 4) :
    mvfderiv 𝓘(ℝ, E4) (fun y : kerrNUTDomain a₀ n₀ ↦
          ingoingKerrNUTMetric M₀ a₀ n₀ y (kerrNUTRationalFrame a₀ n₀ p y)
            (kerrNUTRationalFrame a₀ n₀ q y)) x (kerrNUTRationalFrame a₀ n₀ i x) =
      dgAlg M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val) (kerrNUTSigma a₀ n₀ x.val)
        (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i p q := by
  have hP_ne := P_val_ne x
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    simp_rw [ingoingKerrNUTMetric_rationalFrame]
  · rw [show (fun y : kerrNUTDomain a₀ n₀ ↦ -kerrNUTDelta M₀ a₀ n₀ y.val * kerrNUTSigma a₀ n₀
      y.val) =
        fun y : kerrNUTDomain a₀ n₀ ↦ -(kerrNUTDelta M₀ a₀ n₀ y.val * kerrNUTSigma a₀ n₀ y.val) from
        funext fun _ ↦ by ring,
      (ryf_neg (ryf_mul (ryf_del M₀ a₀ n₀ x.val) (ryf_sig a₀ n₀ x.val))).mvfderiv_eq i]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [dgAlg, mux4] <;> ring
  · rw [(ryf_sig a₀ n₀ x.val).mvfderiv_eq i]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [dgAlg, mux4]
  case inr.inl.inl =>
    rw [(ryf_sig a₀ n₀ x.val).mvfderiv_eq i]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [dgAlg, mux4]
  case inr.inr.inl.inr.inr.inl =>
    rw [(ryf_div (ryf_sig a₀ n₀ x.val) (ryf_P x.val) hP_ne).mvfderiv_eq i]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [dgAlg, mux4] <;> field_simp [hP_ne]
  case inr.inr.inr.inr.inr.inr =>
    rw [(ryf_mul (ryf_P x.val) (ryf_sig a₀ n₀ x.val)).mvfderiv_eq i]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [dgAlg, mux4] <;> ring
  all_goals
    rw [mvfderiv_const, _root_.zero_apply]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl

private def gConnAlg (M₀ a₀ r y ρ sig del P : ℝ) (i j : Fin 4) : Fin 4 → ℝ :=
  mux4 (sig * (connAlg M₀ a₀ r y ρ sig del P i j 1 - del * connAlg M₀ a₀ r y ρ sig del P i j 0))
    (sig * connAlg M₀ a₀ r y ρ sig del P i j 0)
    ((sig / P) * connAlg M₀ a₀ r y ρ sig del P i j 2)
    (P * sig * connAlg M₀ a₀ r y ρ sig del P i j 3)

private def brAlg (a₀ r ρ sig : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  let v01 := mux4 (-2 * r / sig) 0 0 (2 * a₀ * r / sig)
  let v10 := mux4 (2 * r / sig) 0 0 (-2 * a₀ * r / sig)
  let v23 := mux4 (-2 * ρ / sig) 0 0 (2 * a₀ * ρ / sig)
  let v32 := mux4 (2 * ρ / sig) 0 0 (-2 * a₀ * ρ / sig)
  let z := mux4 (0 : ℝ) 0 0 0
  mux4 (mux4 z v01 z z) (mux4 v10 z z z) (mux4 z z z v23) (mux4 z z v32 z)

private def gBracketAlg (a₀ r ρ sig del P : ℝ) (p q r' : Fin 4) : ℝ :=
  mux4 (mux4 0 (-2 * r / sig) 0 0) (mux4 (2 * r / sig) 0 0 0)
    (mux4 0 0 0 (-2 * ρ / sig)) (mux4 0 0 (2 * ρ / sig) 0) p q *
  mux4 (-del * sig) sig 0 (-a₀ * P * sig) r'

private lemma g_connFrame_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i j k : Fin 4) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x (kerrNUTConnFrame M₀ a₀ n₀ i j x)
        (kerrNUTRationalFrame a₀ n₀ k x) =
      gConnAlg M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val) (kerrNUTSigma a₀ n₀ x.val)
        (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i j k := by
  rw [kerrNUTConnFrame_def, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      ingoingKerrNUTMetric_rationalFrame, kerrNUTConnCoeff, gConnAlg, mux4] <;> ring

private lemma g_bracketFrame_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (p q r : Fin 4) :
    ingoingKerrNUTMetric M₀ a₀ n₀ x (kerrNUTBracketFrame a₀ n₀ p q x)
        (kerrNUTRationalFrame a₀ n₀ r x) =
      gBracketAlg a₀ (x.val 1) (kerrNUTRho a₀ n₀ x.val) (kerrNUTSigma a₀ n₀ x.val)
        (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) p q r := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    simp only [kerrNUTBracketFrame_def, gBracketAlg, mux4, map_smul, map_sub, map_zero,
      _root_.smul_apply, _root_.sub_apply, _root_.zero_apply, smul_eq_mul,
      ingoingKerrNUTMetric_rationalFrame] <;> ring

private lemma koszul_alg_aux (M₀ a₀ r y ρ sig del P : ℝ) (hs : sig ≠ 0) (hP : P ≠ 0)
    (i j k : Fin 4) :
    2 * gConnAlg M₀ a₀ r y ρ sig del P i j k =
      dgAlg M₀ a₀ r y ρ sig del P i j k + dgAlg M₀ a₀ r y ρ sig del P j k i -
        dgAlg M₀ a₀ r y ρ sig del P k i j + gBracketAlg a₀ r ρ sig del P i j k -
        gBracketAlg a₀ r ρ sig del P i k j - gBracketAlg a₀ r ρ sig del P j k i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [gConnAlg, connAlg, connRYV, dgAlg, gBracketAlg, mux4] <;>
    first | ring1 | (field_simp [hs, hP]; ring)

/-- Exact evaluation of `(ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection` on all `16` pairs
of `kerrNUTRationalFrame a₀ n₀` via Koszul's formula. -/
@[simp] theorem leviCivitaConnection_kerrNUTRationalFrame (M₀ a₀ n₀ : ℝ) (i j : Fin 4)
    (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection (kerrNUTRationalFrame a₀ n₀ j) x
        (kerrNUTRationalFrame a₀ n₀ i x) =
      kerrNUTConnFrame M₀ a₀ n₀ i j x := by
  refine eq_of_forall_rationalFrame_eq M₀ a₀ n₀ fun k ↦ ?_
  have hkos := (ingoingKerrNUTMetric M₀ a₀ n₀).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_kerrNUTRationalFrame a₀ n₀ i x)
    (mdifferentiableAt_kerrNUTRationalFrame a₀ n₀ j x)
    (mdifferentiableAt_kerrNUTRationalFrame a₀ n₀ k x)
  rw [ContMDiffNondegenerateMetric.koszul_apply, mlieBracket_kerrNUTRationalFrame,
    mlieBracket_kerrNUTRationalFrame, mlieBracket_kerrNUTRationalFrame,
    g_bracketFrame_apply, g_bracketFrame_apply, g_bracketFrame_apply,
    mvfderiv_rationalFrame_metric, mvfderiv_rationalFrame_metric,
    mvfderiv_rationalFrame_metric] at hkos
  have halg := koszul_alg_aux M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val)
    (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
    (sig_val_ne x) (P_val_ne x) i j k
  rw [← g_connFrame_apply M₀ a₀ n₀ x i j k] at halg; linarith

/-! ### 2. Curvature, Riemann Tensor, and Ricci-Flatness -/

/-- Real Weyl numerator polynomial `N₁ = M₀ (r³ - 3 r ρ²) + n₀ (3 r² ρ - ρ³)`. -/
@[expose] def kerrNUTN1 (M₀ a₀ n₀ : ℝ) (z : E4) : ℝ :=
  let ρ := kerrNUTRho a₀ n₀ z
  M₀ * (z 1 ^ 3 - 3 * z 1 * ρ ^ 2) + n₀ * (3 * z 1 ^ 2 * ρ - ρ ^ 3)

theorem kerrNUTN1_def (M₀ a₀ n₀ : ℝ) (z : E4) :
    kerrNUTN1 M₀ a₀ n₀ z =
      M₀ * (z 1 ^ 3 - 3 * z 1 * kerrNUTRho a₀ n₀ z ^ 2) +
        n₀ * (3 * z 1 ^ 2 * kerrNUTRho a₀ n₀ z - kerrNUTRho a₀ n₀ z ^ 3) := by rfl

/-- Imaginary Weyl numerator polynomial `N₂ = n₀ (r³ - 3 r ρ²) - M₀ (3 r² ρ - ρ³)`. -/
@[expose] def kerrNUTN2 (M₀ a₀ n₀ : ℝ) (z : E4) : ℝ :=
  let ρ := kerrNUTRho a₀ n₀ z
  n₀ * (z 1 ^ 3 - 3 * z 1 * ρ ^ 2) - M₀ * (3 * z 1 ^ 2 * ρ - ρ ^ 3)

theorem kerrNUTN2_def (M₀ a₀ n₀ : ℝ) (z : E4) :
    kerrNUTN2 M₀ a₀ n₀ z =
      n₀ * (z 1 ^ 3 - 3 * z 1 * kerrNUTRho a₀ n₀ z ^ 2) -
        M₀ * (3 * z 1 ^ 2 * kerrNUTRho a₀ n₀ z - kerrNUTRho a₀ n₀ z ^ 3) := by rfl

private abbrev connRYVx (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i j m : Fin 4) : RYV :=
  connRYV M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val) (kerrNUTSigma a₀ n₀ x.val)
    (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i j m

private lemma ryf_conn {M₀ a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) (i j m : Fin 4) :
    RYF x.val (kerrNUTConnCoeff M₀ a₀ n₀ i j m) (connRYVx M₀ a₀ n₀ x i j m) := by
  have hr := ryf_r x.val; have hy := ryf_y x.val; have hρ := ryf_rho a₀ n₀ x.val
  have hS := ryf_sig a₀ n₀ x.val; have hD := ryf_del M₀ a₀ n₀ x.val; have hP := ryf_P x.val
  have hca := ryf_const x.val a₀; have hnca := ryf_const x.val (-a₀)
  have hPS := ryf_mul hP hS; have hs0 := sig_val_ne x; have hps0 := mul_ne_zero (P_val_ne x) hs0
  have hK₁ := ryf_sub (ryf_mul (ryf_sub hr (ryf_const x.val M₀)) hS) (ryf_mul hr hD)
  have hK₂ := ryf_add (ryf_mul hy hS) (ryf_mul (ryf_mul hca hP) hρ)
  have hK₃ := ryf_sub (ryf_mul hy hS) (ryf_mul (ryf_mul hca hP) hρ)
  have divS {f : E4 → ℝ} {a : RYV} (hf : RYF x.val f a) :
      RYF x.val (fun z ↦ f z / kerrNUTSigma a₀ n₀ z) (a.div _) := ryf_div hf hS hs0
  have divPS {f : E4 → ℝ} {a : RYV} (hf : RYF x.val f a) :
      RYF x.val (fun z ↦ f z / (kerrNUTP z * kerrNUTSigma a₀ n₀ z)) (a.div _) :=
    ryf_div hf hPS hps0
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals first
    | exact ryf_const x.val 0 | exact divS hK₁ | exact divS (ryf_mul hD hK₁)
    | exact divS (ryf_mul (ryf_mul (ryf_mul hca hP) hρ) hD) | exact divS (ryf_neg hK₁)
    | exact divS (ryf_mul (ryf_mul hnca hP) hρ) | exact divS (ryf_mul hca hr)
    | exact divS (ryf_mul hca hρ) | exact divPS (ryf_mul (ryf_neg hρ) hD)
    | exact divS (ryf_mul (ryf_mul hnca hP) hr)
    | exact divS (ryf_mul (ryf_mul (ryf_mul hnca hP) hr) hD)
    | exact divS (ryf_mul (ryf_mul hP hρ) hD) | exact divS (ryf_mul (ryf_const x.val 2) hr)
    | exact divS (ryf_mul hnca hr) | exact divS hr | exact divS hρ | exact divPS hρ
    | exact divS (ryf_mul (ryf_mul hca hP) hr) | exact divS (ryf_mul (ryf_neg hP) hρ)
    | exact divPS (ryf_neg hr) | exact divPS (ryf_mul (ryf_neg hr) hD) | exact divPS hK₂
    | exact divS (ryf_neg hρ) | exact divPS (ryf_neg hK₃) | exact divPS (ryf_neg hK₂)
    | exact divS (ryf_mul (ryf_neg hP) hr)
    | exact divS (ryf_mul (ryf_mul (ryf_neg hP) hr) hD) | exact divS (ryf_mul hP hK₂)

private def curvAlgLtMux (sig del P N₁ N₂ : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  let z4 := mux4 (0 : ℝ) 0 0 0; let z44 := mux4 z4 z4 z4 z4
  mux4
    (mux4 z44
      (mux4 (mux4 (2 * N₁ / sig ^ 2) (2 * del * N₁ / sig ^ 2) 0 0)
        (mux4 0 (-2 * N₁ / sig ^ 2) 0 0) (mux4 0 0 0 (-2 * N₂ / (P * sig ^ 2)))
        (mux4 0 0 (2 * P * N₂ / sig ^ 2) 0))
      (mux4 (mux4 0 0 (-del * N₁ / sig ^ 2) 0) (mux4 0 0 (N₁ / sig ^ 2) (-N₂ / (P * sig ^ 2)))
        (mux4 (-N₁ / (P * sig ^ 2)) 0 0 0) (mux4 (N₂ / sig ^ 2) (del * N₂ / sig ^ 2) 0 0))
      (mux4 (mux4 0 0 0 (-del * N₁ / sig ^ 2)) (mux4 0 0 (P * N₂ / sig ^ 2) (N₁ / sig ^ 2))
        (mux4 (-N₂ / sig ^ 2) (-del * N₂ / sig ^ 2) 0 0) (mux4 (-P * N₁ / sig ^ 2) 0 0 0)))
    (mux4 z44 z44
      (mux4 (mux4 0 0 (N₁ / sig ^ 2) (N₂ / (P * sig ^ 2))) z4
        (mux4 0 (-N₁ / (P * sig ^ 2)) 0 0) (mux4 0 (-N₂ / sig ^ 2) 0 0))
      (mux4 (mux4 0 0 (-P * N₂ / sig ^ 2) (N₁ / sig ^ 2)) z4
        (mux4 0 (N₂ / sig ^ 2) 0 0) (mux4 0 (-P * N₁ / sig ^ 2) 0 0)))
    (mux4 z44 z44 z44
      (mux4 (mux4 (-2 * N₂ / sig ^ 2) (-2 * del * N₂ / sig ^ 2) 0 0)
        (mux4 0 (2 * N₂ / sig ^ 2) 0 0) (mux4 0 0 0 (-2 * N₁ / (P * sig ^ 2)))
        (mux4 0 0 (2 * P * N₁ / sig ^ 2) 0)))
    (mux4 z44 z44 z44 z44)

private def curvAlg (sig del P N₁ N₂ : ℝ) (i j k m : Fin 4) : ℝ :=
  if i < j then curvAlgLtMux sig del P N₁ N₂ i j k m
  else if j < i then -curvAlgLtMux sig del P N₁ N₂ j i k m else 0

/-- Closed-form `(1, 3)` curvature tensor coefficients `R^m_{ijk}` on `kerrNUTRationalFrame`. -/
def kerrNUTCurvCoeff (M₀ a₀ n₀ : ℝ) (i j k m : Fin 4) (z : E4) : ℝ :=
  curvAlg (kerrNUTSigma a₀ n₀ z) (kerrNUTDelta M₀ a₀ n₀ z) (kerrNUTP z)
    (kerrNUTN1 M₀ a₀ n₀ z) (kerrNUTN2 M₀ a₀ n₀ z) i j k m

private lemma curvAlgLtMux_eq_match (sig del P N₁ N₂ : ℝ) {a b : Fin 4} (hab : a < b)
    (c d : Fin 4) :
    curvAlgLtMux sig del P N₁ N₂ a b c d = match a, b, c, d with
      | 0, 1, 0, 0 => 2 * N₁ / sig ^ 2 | 0, 1, 0, 1 => 2 * del * N₁ / sig ^ 2
      | 0, 1, 1, 1 => -2 * N₁ / sig ^ 2 | 0, 1, 2, 3 => -2 * N₂ / (P * sig ^ 2)
      | 0, 1, 3, 2 => 2 * P * N₂ / sig ^ 2 | 0, 2, 0, 2 => -del * N₁ / sig ^ 2
      | 0, 2, 1, 2 => N₁ / sig ^ 2 | 0, 2, 1, 3 => -N₂ / (P * sig ^ 2)
      | 0, 2, 2, 0 => -N₁ / (P * sig ^ 2) | 0, 2, 3, 0 => N₂ / sig ^ 2
      | 0, 2, 3, 1 => del * N₂ / sig ^ 2 | 0, 3, 0, 3 => -del * N₁ / sig ^ 2
      | 0, 3, 1, 2 => P * N₂ / sig ^ 2 | 0, 3, 1, 3 => N₁ / sig ^ 2
      | 0, 3, 2, 0 => -N₂ / sig ^ 2 | 0, 3, 2, 1 => -del * N₂ / sig ^ 2
      | 0, 3, 3, 0 => -P * N₁ / sig ^ 2 | 1, 2, 0, 2 => N₁ / sig ^ 2
      | 1, 2, 0, 3 => N₂ / (P * sig ^ 2) | 1, 2, 2, 1 => -N₁ / (P * sig ^ 2)
      | 1, 2, 3, 1 => -N₂ / sig ^ 2 | 1, 3, 0, 2 => -P * N₂ / sig ^ 2
      | 1, 3, 0, 3 => N₁ / sig ^ 2 | 1, 3, 2, 1 => N₂ / sig ^ 2
      | 1, 3, 3, 1 => -P * N₁ / sig ^ 2 | 2, 3, 0, 0 => -2 * N₂ / sig ^ 2
      | 2, 3, 0, 1 => -2 * del * N₂ / sig ^ 2 | 2, 3, 1, 1 => 2 * N₂ / sig ^ 2
      | 2, 3, 2, 3 => -2 * N₁ / (P * sig ^ 2) | 2, 3, 3, 2 => 2 * P * N₁ / sig ^ 2
      | _, _, _, _ => 0 := by
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;> rfl

theorem kerrNUTCurvCoeff_def (M₀ a₀ n₀ : ℝ) (i j k m : Fin 4) (z : E4) :
    kerrNUTCurvCoeff M₀ a₀ n₀ i j k m z =
      let sig := kerrNUTSigma a₀ n₀ z; let del := kerrNUTDelta M₀ a₀ n₀ z
      let P := kerrNUTP z; let N₁ := kerrNUTN1 M₀ a₀ n₀ z; let N₂ := kerrNUTN2 M₀ a₀ n₀ z
      let f (a b c d : Fin 4) : ℝ := match a, b, c, d with
        | 0, 1, 0, 0 => 2 * N₁ / sig ^ 2 | 0, 1, 0, 1 => 2 * del * N₁ / sig ^ 2
        | 0, 1, 1, 1 => -2 * N₁ / sig ^ 2 | 0, 1, 2, 3 => -2 * N₂ / (P * sig ^ 2)
        | 0, 1, 3, 2 => 2 * P * N₂ / sig ^ 2 | 0, 2, 0, 2 => -del * N₁ / sig ^ 2
        | 0, 2, 1, 2 => N₁ / sig ^ 2 | 0, 2, 1, 3 => -N₂ / (P * sig ^ 2)
        | 0, 2, 2, 0 => -N₁ / (P * sig ^ 2) | 0, 2, 3, 0 => N₂ / sig ^ 2
        | 0, 2, 3, 1 => del * N₂ / sig ^ 2 | 0, 3, 0, 3 => -del * N₁ / sig ^ 2
        | 0, 3, 1, 2 => P * N₂ / sig ^ 2 | 0, 3, 1, 3 => N₁ / sig ^ 2
        | 0, 3, 2, 0 => -N₂ / sig ^ 2 | 0, 3, 2, 1 => -del * N₂ / sig ^ 2
        | 0, 3, 3, 0 => -P * N₁ / sig ^ 2 | 1, 2, 0, 2 => N₁ / sig ^ 2
        | 1, 2, 0, 3 => N₂ / (P * sig ^ 2) | 1, 2, 2, 1 => -N₁ / (P * sig ^ 2)
        | 1, 2, 3, 1 => -N₂ / sig ^ 2 | 1, 3, 0, 2 => -P * N₂ / sig ^ 2
        | 1, 3, 0, 3 => N₁ / sig ^ 2 | 1, 3, 2, 1 => N₂ / sig ^ 2
        | 1, 3, 3, 1 => -P * N₁ / sig ^ 2 | 2, 3, 0, 0 => -2 * N₂ / sig ^ 2
        | 2, 3, 0, 1 => -2 * del * N₂ / sig ^ 2 | 2, 3, 1, 1 => 2 * N₂ / sig ^ 2
        | 2, 3, 2, 3 => -2 * N₁ / (P * sig ^ 2) | 2, 3, 3, 2 => 2 * P * N₁ / sig ^ 2
        | _, _, _, _ => 0
      if i < j then f i j k m else if j < i then -f j i k m else 0 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
    rfl

/-- Closed-form `(1, 3)` curvature table `R(U_i, U_j) U_k` on `kerrNUTRationalFrame a₀ n₀`. -/
def kerrNUTCurvFrame (M₀ a₀ n₀ : ℝ) (i j k : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    TangentSpace 𝓘(ℝ, E4) x :=
  ∑ m : Fin 4, kerrNUTCurvCoeff M₀ a₀ n₀ i j k m x.val • kerrNUTRationalFrame a₀ n₀ m x

theorem kerrNUTCurvFrame_def (M₀ a₀ n₀ : ℝ) (i j k : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTCurvFrame M₀ a₀ n₀ i j k x =
      ∑ m : Fin 4, kerrNUTCurvCoeff M₀ a₀ n₀ i j k m x.val •
        kerrNUTRationalFrame a₀ n₀ m x := by rfl

private def dU_ryv (idx : Fin 4) (v : RYV) : ℝ := mux4 0 v.dr v.dy 0 idx

private def curvAlgExpr (M₀ a₀ r y ρ sig del P : ℝ) (i j k m : Fin 4) : ℝ :=
  let cr := fun p q l ↦ connRYV M₀ a₀ r y ρ sig del P p q l
  let ca := fun p q l ↦ connAlg M₀ a₀ r y ρ sig del P p q l
  dU_ryv i (cr j k m) - dU_ryv j (cr i k m) +
    (∑ p : Fin 4, ca j k p * ca i p m) - (∑ p : Fin 4, ca i k p * ca j p m) -
    (∑ p : Fin 4, brAlg a₀ r ρ sig i j p * ca p k m)

private lemma curv_alg_lt (M₀ a₀ n₀ r y ρ sig del P N₁ N₂ : ℝ) (hs : sig ≠ 0) (hP : P ≠ 0)
    (hρ : ρ = n₀ + a₀ * y) (hsig : sig = r ^ 2 + ρ ^ 2)
    (hdel : del = r ^ 2 - 2 * M₀ * r + a₀ ^ 2 - n₀ ^ 2) (hPeq : P = 1 - y ^ 2)
    (hN1 : N₁ = M₀ * (r ^ 3 - 3 * r * ρ ^ 2) + n₀ * (3 * r ^ 2 * ρ - ρ ^ 3))
    (hN2 : N₂ = n₀ * (r ^ 3 - 3 * r * ρ ^ 2) - M₀ * (3 * r ^ 2 * ρ - ρ ^ 3))
    {i j : Fin 4} (hij : i < j) (k m : Fin 4) :
    curvAlgExpr M₀ a₀ r y ρ sig del P i j k m = curvAlgLtMux sig del P N₁ N₂ i j k m := by
  rcases ord4_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [curvAlgExpr, dU_ryv, curvAlgLtMux, connRYV, connAlg, brAlg, Fin.sum_univ_four,
        mux4] <;>
      first | ring1 | (field_simp [hs, hP]; simp only [hsig, hdel, hPeq, hN1, hN2, hρ]; ring1))

private lemma cov_connFrame {M₀ a₀ n₀ : ℝ} (i j k : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection (fun y ↦
        (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection (kerrNUTRationalFrame a₀ n₀ k) y
          (kerrNUTRationalFrame a₀ n₀ j y)) x (kerrNUTRationalFrame a₀ n₀ i x) =
      ∑ m : Fin 4, (dU_ryv i (connRYVx M₀ a₀ n₀ x j k m) +
        ∑ p : Fin 4, connAlg M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val)
            (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) j k p *
          connAlg M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val)
            (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i p m) •
          kerrNUTRationalFrame a₀ n₀ m x := by
  let cov := (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection
  let U := fun p y ↦ kerrNUTRationalFrame a₀ n₀ p y
  let f : Fin 4 → kerrNUTDomain a₀ n₀ → ℝ := fun p y ↦ kerrNUTConnCoeff M₀ a₀ n₀ j k p y.val
  have hsec : (fun y ↦ cov (U k) y (U j y)) = ∑ p : Fin 4, f p • U p := by
    funext y; rw [leviCivitaConnection_kerrNUTRationalFrame, kerrNUTConnFrame_def, Finset.sum_apply]
    rfl
  rw [hsec, cov.isCovariantDerivativeOnUniv.sum
    (fun p _ ↦ (ryf_conn x j k p).mdiffAt.smul_section
      (mdifferentiableAt_kerrNUTRationalFrame a₀ n₀ p x)) (Set.mem_univ x), _root_.sum_apply]
  have hterm (p : Fin 4) : cov (f p • U p) x (U i x) =
      dU_ryv i (connRYVx M₀ a₀ n₀ x j k p) • U p x +
      ∑ m : Fin 4, (connAlg M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val)
          (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) j k p *
        connAlg M₀ a₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val)
          (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i p m) •
        U m x := by
    rw [cov.isCovariantDerivativeOnUniv.leibniz_apply
      (mdifferentiableAt_kerrNUTRationalFrame a₀ n₀ p x) (ryf_conn x j k p).mdiffAt (U i x)
      (Set.mem_univ x), (ryf_conn x j k p).mvfderiv_eq i]
    dsimp only [cov]; rw [leviCivitaConnection_kerrNUTRationalFrame, kerrNUTConnFrame_def,
      Finset.smul_sum, add_comm]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by simp only [smul_smul]; rfl
  refine (Finset.sum_congr rfl fun p _ ↦ hterm p).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_smul, add_smul]

/-- Exact curvature operator `R(U_i, U_j) U_k` of `ingoingKerrNUTMetric` on
`kerrNUTRationalFrame`. -/
theorem curvatureOperator_kerrNUTRationalFrame (M₀ a₀ n₀ : ℝ) (i j k : Fin 4)
    (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection.curvatureOperator
        (kerrNUTRationalFrame a₀ n₀ i) (kerrNUTRationalFrame a₀ n₀ j)
        (kerrNUTRationalFrame a₀ n₀ k) x =
      kerrNUTCurvFrame M₀ a₀ n₀ i j k x := by
  have hlt {a b : Fin 4} (hab : a < b) :
      (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection.curvatureOperator
          (kerrNUTRationalFrame a₀ n₀ a) (kerrNUTRationalFrame a₀ n₀ b)
          (kerrNUTRationalFrame a₀ n₀ k) x =
        ∑ m : Fin 4, curvAlgLtMux (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val) a b k m •
          kerrNUTRationalFrame a₀ n₀ m x := by
    let cov := (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection
    let br := brAlg a₀ (x.val 1) (kerrNUTRho a₀ n₀ x.val) (kerrNUTSigma a₀ n₀ x.val)
    have hbr_eq : mlieBracket 𝓘(ℝ, E4) (kerrNUTRationalFrame a₀ n₀ a)
          (kerrNUTRationalFrame a₀ n₀ b) x =
        ∑ p : Fin 4, br a b p • kerrNUTRationalFrame a₀ n₀ p x := by
      rw [mlieBracket_kerrNUTRationalFrame]
      rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
        simp only [kerrNUTBracketFrame_def, br, brAlg, Fin.sum_univ_four, mux4] <;> module
    rw [curvatureOperator_apply, cov_connFrame a b k x, cov_connFrame b a k x, hbr_eq, map_sum]
    have hbr_cov : ∑ p : Fin 4, cov (kerrNUTRationalFrame a₀ n₀ k) x
          (br a b p • kerrNUTRationalFrame a₀ n₀ p x) =
        ∑ m : Fin 4, (∑ p : Fin 4, br a b p * connAlg M₀ a₀ (x.val 1) (x.val 2)
            (kerrNUTRho a₀ n₀ x.val) (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
            (kerrNUTP x.val) p k m) • kerrNUTRationalFrame a₀ n₀ m x := by
      dsimp only [cov]
      simp_rw [map_smul, leviCivitaConnection_kerrNUTRationalFrame, kerrNUTConnFrame_def,
        Finset.smul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun p _ ↦ by simp only [kerrNUTConnCoeff, smul_smul]
    rw [hbr_cov, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← sub_smul, ← sub_smul]
    have he := curv_alg_lt M₀ a₀ n₀ (x.val 1) (x.val 2) (kerrNUTRho a₀ n₀ x.val)
      (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
      (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val) (sig_val_ne x) (P_val_ne x)
      (kerrNUTRho_def a₀ n₀ x.val) (kerrNUTSigma_def a₀ n₀ x.val) (kerrNUTDelta_def M₀ a₀ n₀ x.val)
      (kerrNUTP_def x.val) (kerrNUTN1_def M₀ a₀ n₀ x.val) (kerrNUTN2_def M₀ a₀ n₀ x.val) hab k m
    dsimp only [curvAlgExpr, br] at he ⊢; rw [← he]; congr 1; ring
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hlt hij]; simp only [kerrNUTCurvFrame, kerrNUTCurvCoeff, curvAlg, hij, ↓reduceIte]
  · rw [curvatureOperator_self]; simp [kerrNUTCurvFrame, kerrNUTCurvCoeff, curvAlg]
  · rw [curvatureOperator_antisymm, Pi.neg_apply, hlt hij, ← Finset.sum_neg_distrib]
    simp only [kerrNUTCurvFrame, kerrNUTCurvCoeff, curvAlg, hij, Fin.lt_asymm hij, ↓reduceIte]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [neg_smul]

/-- Exact `(1, 3)` curvature tensor of `ingoingKerrNUTMetric` on `kerrNUTRationalFrame`. -/
@[simp] theorem curvatureTensor_kerrNUTRationalFrame (M₀ a₀ n₀ : ℝ) (i j k : Fin 4)
    (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection.curvatureTensor x
        (kerrNUTRationalFrame a₀ n₀ i x) (kerrNUTRationalFrame a₀ n₀ j x)
        (kerrNUTRationalFrame a₀ n₀ k x) =
      kerrNUTCurvFrame M₀ a₀ n₀ i j k x := by
  rw [(ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection.curvatureTensor_apply x
    (contMDiff_kerrNUTRationalFrame a₀ n₀ i) (contMDiff_kerrNUTRationalFrame a₀ n₀ j)
    (contMDiff_kerrNUTRationalFrame a₀ n₀ k), curvatureOperator_kerrNUTRationalFrame]

private def riemannAlgLtMux (sig del P N₁ N₂ : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  let z4 := mux4 (0 : ℝ) 0 0 0; let z44 := mux4 z4 z4 z4 z4
  mux4
    (mux4 z44
      (mux4 (mux4 0 (2 * N₁ / sig) 0 0) z4 (mux4 0 0 0 (-2 * N₂ / sig)) z4)
      (mux4 (mux4 0 0 (-del * N₁ / (P * sig)) 0) (mux4 0 0 (N₁ / (P * sig)) (-N₂ / sig)) z4 z4)
      (mux4 (mux4 0 0 0 (-P * del * N₁ / sig)) (mux4 0 0 (N₂ / sig) (P * N₁ / sig)) z4 z4))
    (mux4 z44 z44
      (mux4 (mux4 0 0 (N₁ / (P * sig)) (N₂ / sig)) z4 z4 z4)
      (mux4 (mux4 0 0 (-N₂ / sig) (P * N₁ / sig)) z4 z4 z4))
    (mux4 z44 z44 z44 (mux4 (mux4 0 (-2 * N₂ / sig) 0 0) z4 (mux4 0 0 0 (-2 * N₁ / sig)) z4))
    (mux4 z44 z44 z44 z44)

private def riemannAlg (sig del P N₁ N₂ : ℝ) (i j k l : Fin 4) : ℝ :=
  (if i < j then (1 : ℝ) else if j < i then -1 else 0) *
    (if k < l then (1 : ℝ) else if l < k then -1 else 0) *
    riemannAlgLtMux sig del P N₁ N₂ (min i j) (max i j) (min k l) (max k l)

/-- Closed-form lowered `(0, 4)` Riemann tensor `Rm(U_i, U_j, U_k, U_l)` on
`kerrNUTRationalFrame`. -/
def kerrNUTRiemannFrame (M₀ a₀ n₀ : ℝ) (i j k l : Fin 4) (x : kerrNUTDomain a₀ n₀) : ℝ :=
  riemannAlg (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
    (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val) i j k l

theorem kerrNUTRiemannFrame_def (M₀ a₀ n₀ : ℝ) (i j k l : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTRiemannFrame M₀ a₀ n₀ i j k l x =
      let sig := kerrNUTSigma a₀ n₀ x.val; let del := kerrNUTDelta M₀ a₀ n₀ x.val
      let P := kerrNUTP x.val; let N₁ := kerrNUTN1 M₀ a₀ n₀ x.val
      let N₂ := kerrNUTN2 M₀ a₀ n₀ x.val
      let f (a b c d : Fin 4) : ℝ := match a, b, c, d with
        | 0, 1, 0, 1 => 2 * N₁ / sig | 0, 1, 2, 3 => -2 * N₂ / sig
        | 0, 2, 0, 2 => -del * N₁ / (P * sig) | 0, 2, 1, 2 => N₁ / (P * sig)
        | 0, 2, 1, 3 => -N₂ / sig | 0, 3, 0, 3 => -P * del * N₁ / sig
        | 0, 3, 1, 2 => N₂ / sig | 0, 3, 1, 3 => P * N₁ / sig
        | 1, 2, 0, 2 => N₁ / (P * sig) | 1, 2, 0, 3 => N₂ / sig
        | 1, 3, 0, 2 => -N₂ / sig | 1, 3, 0, 3 => P * N₁ / sig
        | 2, 3, 0, 1 => -2 * N₂ / sig | 2, 3, 2, 3 => -2 * N₁ / sig | _, _, _, _ => 0
      (if i < j then (1 : ℝ) else if j < i then -1 else 0) *
        (if k < l then (1 : ℝ) else if l < k then -1 else 0) *
        f (min i j) (max i j) (min k l) (max k l) := by
  by_cases hij : i = j
  · subst hij; simp [kerrNUTRiemannFrame, riemannAlg]
  by_cases hkl : k = l
  · subst hkl; simp [kerrNUTRiemannFrame, riemannAlg]
  have hab : min i j < max i j := min_lt_max.mpr hij
  have hcd : min k l < max k l := min_lt_max.mpr hkl
  simp only [kerrNUTRiemannFrame, riemannAlg]; congr 1
  generalize min i j = a at hab ⊢; generalize max i j = b at hab ⊢
  generalize min k l = c at hcd ⊢; generalize max k l = d at hcd ⊢
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma riemannAlg_antisymm_first (sig del P N₁ N₂ : ℝ) (i j k l : Fin 4) :
    riemannAlg sig del P N₁ N₂ i j k l = -riemannAlg sig del P N₁ N₂ j i k l := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [riemannAlg, min_comm, max_comm, h, Fin.lt_asymm h, ↓reduceIte]; ring
  · simp only [riemannAlg, lt_self_iff_false, ↓reduceIte, zero_mul, neg_zero]
  · simp only [riemannAlg, min_comm, max_comm, h, Fin.lt_asymm h, ↓reduceIte]; ring

private lemma riemannAlg_antisymm_last (sig del P N₁ N₂ : ℝ) (i j k l : Fin 4) :
    riemannAlg sig del P N₁ N₂ i j k l = -riemannAlg sig del P N₁ N₂ i j l k := by
  rcases lt_trichotomy k l with h | rfl | h
  · simp only [riemannAlg, min_comm, max_comm, h, Fin.lt_asymm h, ↓reduceIte]; ring
  · simp only [riemannAlg, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, neg_zero]
  · simp only [riemannAlg, min_comm, max_comm, h, Fin.lt_asymm h, ↓reduceIte]; ring

/-- Exact lowered `(0, 4)` Riemann tensor of `ingoingKerrNUTMetric` on `kerrNUTRationalFrame`. -/
theorem riemannTensor_kerrNUTRationalFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).riemannTensor
        (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection x
        (kerrNUTRationalFrame a₀ n₀ i x) (kerrNUTRationalFrame a₀ n₀ j x)
        (kerrNUTRationalFrame a₀ n₀ k x) (kerrNUTRationalFrame a₀ n₀ l x) =
      kerrNUTRiemannFrame M₀ a₀ n₀ i j k l x := by
  let g := ingoingKerrNUTMetric M₀ a₀ n₀
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hlt {a b c d : Fin 4} (hab : a < b) (hcd : c < d) :
      g.riemannTensor g.leviCivitaConnection x (kerrNUTRationalFrame a₀ n₀ a x)
        (kerrNUTRationalFrame a₀ n₀ b x) (kerrNUTRationalFrame a₀ n₀ c x)
        (kerrNUTRationalFrame a₀ n₀ d x) = kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x := by
    rw [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_kerrNUTRationalFrame,
      kerrNUTCurvFrame, map_sum, _root_.sum_apply, Fin.sum_univ_four]
    dsimp only [g]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, ingoingKerrNUTMetric_rationalFrame,
      kerrNUTCurvCoeff, curvAlg, hab, ↓reduceIte, kerrNUTRiemannFrame, riemannAlg, hcd,
      min_eq_left hab.le, max_eq_right hab.le, min_eq_left hcd.le, max_eq_right hcd.le, one_mul]
    have hs := sig_val_ne x; have hP := P_val_ne x
    rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [curvAlgLtMux, riemannAlgLtMux, mux4] <;>
      first | ring1 | (field_simp [hs, hP]; ring)
  have hl {a b : Fin 4} (hab : a < b) :
      g.riemannTensor g.leviCivitaConnection x (kerrNUTRationalFrame a₀ n₀ a x)
        (kerrNUTRationalFrame a₀ n₀ b x) (kerrNUTRationalFrame a₀ n₀ k x)
        (kerrNUTRationalFrame a₀ n₀ l x) = kerrNUTRiemannFrame M₀ a₀ n₀ a b k l x := by
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact hlt hab hkl
    · have hs := hmc.riemannTensor_antisymm_last x (kerrNUTRationalFrame a₀ n₀ a x)
        (kerrNUTRationalFrame a₀ n₀ b x) (kerrNUTRationalFrame a₀ n₀ k x)
        (kerrNUTRationalFrame a₀ n₀ k x)
      simp only [kerrNUTRiemannFrame, riemannAlg, lt_self_iff_false, ↓reduceIte, mul_zero,
        zero_mul]
      linarith
    · rw [hmc.riemannTensor_antisymm_last, hlt hab hkl, kerrNUTRiemannFrame,
        riemannAlg_antisymm_last _ _ _ _ _ a b l k, neg_neg]; rfl
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hl hij
  · have hs := g.riemannTensor_antisymm_first g.leviCivitaConnection x
      (kerrNUTRationalFrame a₀ n₀ i x) (kerrNUTRationalFrame a₀ n₀ i x)
      (kerrNUTRationalFrame a₀ n₀ k x) (kerrNUTRationalFrame a₀ n₀ l x)
    simp only [kerrNUTRiemannFrame, riemannAlg, lt_self_iff_false, ↓reduceIte, zero_mul]
    linarith
  · rw [g.riemannTensor_antisymm_first, hl hij, kerrNUTRiemannFrame,
      riemannAlg_antisymm_first _ _ _ _ _ j i k l, neg_neg]; rfl

/-- `ingoingKerrNUTMetric M₀ a₀ n₀` is globally Ricci-flat (`Ric = 0`) on `kerrNUTDomain a₀ n₀`. -/
@[simp] theorem ricciTensor_ingoingKerrNUTMetric_eq_zero (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection.ricciTensor x = 0 := by
  let b := kerrNUTRationalBasis a₀ n₀ x
  refine b.ext fun u ↦ b.ext fun v ↦ ?_
  rw [kerrNUTRationalBasis_apply, kerrNUTRationalBasis_apply, LinearMap.zero_apply,
    LinearMap.zero_apply,
    (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection.ricciTensor_eq_sum x b, Fin.sum_univ_four]
  simp only [b, kerrNUTRationalBasis_apply, curvatureTensor_kerrNUTRationalFrame,
    kerrNUTCurvFrame, kerrNUTCurvCoeff, Fin.sum_univ_four]
  simp_rw [← kerrNUTRationalBasis_apply a₀ n₀ x]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, curvAlg]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    simp [curvAlgLtMux, mux4] <;> ring

/-- `ingoingKerrNUTMetric M₀ a₀ n₀` is Einstein with Einstein constant `0`. -/
theorem isEinsteinWith_zero_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).IsEinsteinWith
      (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection 0 := by
  rw [ContMDiffNondegenerateMetric.isEinsteinWith_iff]; intro x; simp

/-- `ingoingKerrNUTMetric M₀ a₀ n₀` is an Einstein Lorentzian manifold for all `(M₀, a₀, n₀)`. -/
theorem isEinstein_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).IsEinstein :=
  (isEinsteinWith_zero_ingoingKerrNUTMetric M₀ a₀ n₀).isEinstein

/-- The scalar curvature of `ingoingKerrNUTMetric M₀ a₀ n₀` vanishes identically. -/
@[simp] theorem scalarCurvature_ingoingKerrNUTMetric_eq_zero (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).scalarCurvature
        (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection x = 0 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, ricciTensor_ingoingKerrNUTMetric_eq_zero,
    LinearMap.BilinForm.metricTrace_zero]

/-- The Schouten tensor of `ingoingKerrNUTMetric M₀ a₀ n₀` vanishes identically. -/
@[simp] theorem schoutenTensor_ingoingKerrNUTMetric_eq_zero (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) :
    (ingoingKerrNUTMetric M₀ a₀ n₀).schoutenTensor
        (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection x = 0 := by
  ext u v; simp [ContMDiffNondegenerateMetric.schoutenTensor_apply]

/-- Because `ingoingKerrNUTMetric` is Ricci-flat, `penroseWeylTensor` equals `-riemannTensor`. -/
theorem penroseWeylTensor_ingoingKerrNUTMetric_eq_neg_riemann (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) (a b c d : TangentSpace 𝓘(ℝ, E4) x) :
    penroseWeylTensor (ingoingKerrNUTMetric M₀ a₀ n₀) x a b c d =
      -(ingoingKerrNUTMetric M₀ a₀ n₀).riemannTensor
        (ingoingKerrNUTMetric M₀ a₀ n₀).leviCivitaConnection x a b c d := by
  simp [penroseWeylTensor_apply, ContMDiffNondegenerateMetric.weylTensor_apply]

end Lorentzian

end
