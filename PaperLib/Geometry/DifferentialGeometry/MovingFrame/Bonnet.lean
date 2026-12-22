module

public import PaperLib.Geometry.DifferentialGeometry.MovingFrame.Coframe

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Bonnet's Fundamental Local Surface Theorem and Rigid-Motion Uniqueness

This module proves Bonnet's fundamental local existence, necessity, and Euclidean rigid-motion
uniqueness theorem for `C¹` coframes and connection one-forms in `ℝ³`:

1. **Adapted frame realizations and `C²` bootstrap**: `MovingFrame.RealizesSurfaceFrameOn` encodes
   a `C²` immersion `σ` with a `C¹` right-handed orthonormal frame `(e₁, e₂, e₃)` realizing
   `(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)`, proving `IsCoframeOn`, frame derivative expansion, `C¹` coframe
   regularity, and `C²` frame bootstrap (`MovingFrame.contDiffOn_two_frame_of_realizes`).
2. **Necessity of structure equations**: Schwarz symmetry of second Fréchet derivatives gives
   `MovingFrame.RealizesSurfaceFrameOn.isSurfaceFrameFormsOn` and
   `MovingFrame.isCoframeOn_and_isSurfaceFrameFormsOn_of_locally_realizes`.
3. **Local existence**: skew-symmetric `3 × 3` connection matrices solved via
   `TauCeti.linearPropagator` and Duhamel–FTC flat-connection integration yield local `C²`
   realizations (`MovingFrame.exists_realizesSurfaceFrameOn_of_isSurfaceFrameFormsOn`).
4. **Rigid-motion uniqueness, unified iff, and Beltrami witnesses**: uniqueness up to
   orientation-preserving Euclidean rigid motions
   (`MovingFrame.exists_rigidMotion_of_realizesSurfaceFrameOn`),
   `MovingFrame.bonnet_local_surface_iff`, and Beltrami's `K = -1` horocycle pseudospherical coframe
   vs. Gauss-obstructed witnesses.

## Main declarations

- `MovingFrame.RealizesSurfaceFrameOn`, `MovingFrame.RealizesSurfaceFrameOn.isCoframeOn`,
  `MovingFrame.RealizesSurfaceFrameOn.fderiv_frame`, `MovingFrame.contDiffOn_two_frame_of_realizes`.
- `MovingFrame.RealizesSurfaceFrameOn.isSurfaceFrameFormsOn`,
  `MovingFrame.isCoframeOn_and_isSurfaceFrameFormsOn_of_locally_realizes`.
- `MovingFrame.connMatrixDx`, `MovingFrame.connMatrixDy`,
  `MovingFrame.exists_realizesSurfaceFrameOn_of_isSurfaceFrameFormsOn`.
- `MovingFrame.RealizesSurfaceFrameOn.comp_rigidMotion`,
  `MovingFrame.exists_rigidMotion_of_realizesSurfaceFrameOn`,
  `MovingFrame.bonnet_local_surface_iff`.
- `MovingFrame.beltramiHorocycleSet`, `MovingFrame.beltramiOmega1`, `MovingFrame.beltramiOmega2`,
  `MovingFrame.beltramiOmega12`, `MovingFrame.beltramiOmega13`, `MovingFrame.beltramiOmega23`,
  `MovingFrame.isSurfaceFrameFormsOn_beltrami`,
  `MovingFrame.exists_pseudospherical_surface_beltrami`,
  `MovingFrame.not_isSurfaceFrameFormsOn_beltrami_zero_secondFund`,
  `MovingFrame.not_exists_realizesSurfaceFrameOn_beltrami_zero_secondFund`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Set WithLp
open intervalIntegral
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

namespace MovingFrame

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Ω¹" => (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ¹" => (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ²" => (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ

/-! ### Adapted orthonormal frame realizations and `C²` bootstrap -/

section RealizationAndBootstrap

/-- `(σ, e₁, e₂, e₃)` **realizes** planar one-forms `(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)` as an adapted
right-handed orthonormal moving frame on `W ⊆ ℝ × ℝ` if `σ` is a `C²` immersion on `W`,
`(e₁, e₂, e₃)` is a `C¹` right-handed orthonormal frame on `W`, `Dσ = ω₁ e₁ + ω₂ e₂`, and
`ω₁₂ = ⟨De₁, e₂⟩`, `ω₁₃ = ⟨De₁, e₃⟩`, `ω₂₃ = ⟨De₂, e₃⟩` on `W`. -/
def RealizesSurfaceFrameOn (W : Set (ℝ × ℝ)) (σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³)
    (ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹) : Prop :=
  ContDiffOn ℝ 2 σ W ∧ ContDiffOn ℝ 1 e₁ W ∧ ContDiffOn ℝ 1 e₂ W ∧ ContDiffOn ℝ 1 e₃ W ∧
    (∀ p ∈ W, Injective (fderiv ℝ σ p)) ∧ (∀ p ∈ W, IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p)) ∧
    (∀ p ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ σ p v = (ω₁ p (fun _ ↦ v)) • e₁ p + (ω₂ p (fun _ ↦ v)) • e₂ p) ∧
    (∀ p ∈ W, ∀ v : ℝ × ℝ, ⟪fderiv ℝ e₁ p v, e₂ p⟫ = ω₁₂ p (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧ ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v))

theorem realizesSurfaceFrameOn_def (W : Set (ℝ × ℝ)) (σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³)
    (ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹) :
    RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ ↔
      ContDiffOn ℝ 2 σ W ∧ ContDiffOn ℝ 1 e₁ W ∧ ContDiffOn ℝ 1 e₂ W ∧ ContDiffOn ℝ 1 e₃ W ∧
        (∀ p ∈ W, Injective (fderiv ℝ σ p)) ∧ (∀ p ∈ W, IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p)) ∧
        (∀ p ∈ W, ∀ v : ℝ × ℝ,
          fderiv ℝ σ p v = (ω₁ p (fun _ ↦ v)) • e₁ p + (ω₂ p (fun _ ↦ v)) • e₂ p) ∧
        (∀ p ∈ W, ∀ v : ℝ × ℝ, ⟪fderiv ℝ e₁ p v, e₂ p⟫ = ω₁₂ p (fun _ ↦ v) ∧
          ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧
          ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v)) := by rfl

@[simp, grind =]
theorem realizesSurfaceFrameOn_iff {W : Set (ℝ × ℝ)} {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³}
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹} :
    RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ ↔
      ContDiffOn ℝ 2 σ W ∧ ContDiffOn ℝ 1 e₁ W ∧ ContDiffOn ℝ 1 e₂ W ∧ ContDiffOn ℝ 1 e₃ W ∧
        (∀ p ∈ W, Injective (fderiv ℝ σ p)) ∧ (∀ p ∈ W, IsRightHandedFrame3 (e₁ p) (e₂ p) (e₃ p)) ∧
        (∀ p ∈ W, ∀ v : ℝ × ℝ,
          fderiv ℝ σ p v = (ω₁ p (fun _ ↦ v)) • e₁ p + (ω₂ p (fun _ ↦ v)) • e₂ p) ∧
        (∀ p ∈ W, ∀ v : ℝ × ℝ, ⟪fderiv ℝ e₁ p v, e₂ p⟫ = ω₁₂ p (fun _ ↦ v) ∧
          ⟪fderiv ℝ e₁ p v, e₃ p⟫ = ω₁₃ p (fun _ ↦ v) ∧
          ⟪fderiv ℝ e₂ p v, e₃ p⟫ = ω₂₃ p (fun _ ↦ v)) := by rfl

/-- Monotonicity of `RealizesSurfaceFrameOn` under shrinking the domain `W' ⊆ W`. -/
theorem RealizesSurfaceFrameOn.mono {W W' : Set (ℝ × ℝ)} {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³}
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) (hsub : W' ⊆ W) :
    RealizesSurfaceFrameOn W' σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ := by
  rcases h with ⟨hσ, he₁, he₂, he₃, hinj, hfr, hdσ, hconn⟩
  exact ⟨hσ.mono hsub, he₁.mono hsub, he₂.mono hsub, he₃.mono hsub, fun p hp ↦ hinj p (hsub hp),
    fun p hp ↦ hfr p (hsub hp), fun p hp ↦ hdσ p (hsub hp), fun p hp ↦ hconn p (hsub hp)⟩

/-- At every point of a realization, `(ω₁ p).wedge (ω₂ p) ≠ 0`. -/
theorem RealizesSurfaceFrameOn.wedge_ne_zero {W : Set (ℝ × ℝ)} {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³}
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) {p : ℝ × ℝ} (hp : p ∈ W) :
    (ω₁ p).wedge (ω₂ p) ≠ 0 := by
  rw [← coframeFirstFundForm_pos_iff_wedge_ne_zero]; intro v hv
  have hnorm : ‖fderiv ℝ σ p v‖ ^ 2 = coframeFirstFundForm ω₁ ω₂ p v := by
    rw [← real_inner_self_eq_norm_sq, h.2.2.2.2.2.2.1 p hp v, coframeFirstFundForm_apply]
    have hfr := h.2.2.2.2.2.1 p hp
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hfr.inner_t_t, hfr.inner_n_n, hfr.inner_t_n, hfr.inner_n_t]; ring
  have hfv : fderiv ℝ σ p v ≠ 0 := fun h0 ↦
    hv (h.2.2.2.2.1 p hp (h0.trans (map_zero (fderiv ℝ σ p)).symm))
  rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hfv)

/-- Any realization on `W` induces a coframe `IsCoframeOn W ω₁ ω₂`. -/
theorem RealizesSurfaceFrameOn.isCoframeOn {W : Set (ℝ × ℝ)} {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³}
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) : IsCoframeOn W ω₁ ω₂ :=
  fun _ hp ↦ h.wedge_ne_zero hp

private lemma inner_fderiv_add_eq_zero_of_const {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {f g : ℝ × ℝ → ℝ³} {c : ℝ} {p : ℝ × ℝ} (hp : p ∈ W)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hconst : ∀ q ∈ W, ⟪f q, g q⟫ = c) (v : ℝ × ℝ) :
    ⟪fderiv ℝ f p v, g p⟫ + ⟪f p, fderiv ℝ g p v⟫ = 0 := by
  have hev : (fun q ↦ ⟪f q, g q⟫) =ᶠ[𝓝 p] fun _ ↦ c := by
    filter_upwards [hW.mem_nhds hp] with q hq using hconst q hq
  simpa [add_comm] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L v)
    ((hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜 := ℝ) c p).congr_of_eventuallyEq hev))

/-- **Frame derivative expansion.** On an open set `W`, `RealizesSurfaceFrameOn` expands the
Fréchet derivatives of `e₁, e₂, e₃` in the orthonormal basis `(e₁ p, e₂ p, e₃ p)`. -/
theorem RealizesSurfaceFrameOn.fderiv_frame {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    {p : ℝ × ℝ} (hp : p ∈ W) (v : ℝ × ℝ) :
    fderiv ℝ e₁ p v = (ω₁₂ p (fun _ ↦ v)) • e₂ p + (ω₁₃ p (fun _ ↦ v)) • e₃ p ∧
    fderiv ℝ e₂ p v = -(ω₁₂ p (fun _ ↦ v)) • e₁ p + (ω₂₃ p (fun _ ↦ v)) • e₃ p ∧
    fderiv ℝ e₃ p v = -(ω₁₃ p (fun _ ↦ v)) • e₁ p - (ω₂₃ p (fun _ ↦ v)) • e₂ p := by
  rcases h with ⟨_, he₁_c, he₂_c, he₃_c, _, hfr, _, hconn⟩
  have he₁ := (he₁_c.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have he₂ := (he₂_c.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have he₃ := (he₃_c.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have hp_fr := hfr p hp
  rcases hconn p hp v with ⟨h12, h13, h23⟩
  have h11 : ⟪e₁ p, fderiv ℝ e₁ p v⟫ = 0 := by
    linarith [inner_fderiv_add_eq_zero_of_const hW hp he₁ he₁ (fun q hq ↦ (hfr q hq).inner_t_t) v,
      real_inner_comm (e₁ p) (fderiv ℝ e₁ p v)]
  have h22 : ⟪e₂ p, fderiv ℝ e₂ p v⟫ = 0 := by
    linarith [inner_fderiv_add_eq_zero_of_const hW hp he₂ he₂ (fun q hq ↦ (hfr q hq).inner_n_n) v,
      real_inner_comm (e₂ p) (fderiv ℝ e₂ p v)]
  have h33 : ⟪e₃ p, fderiv ℝ e₃ p v⟫ = 0 := by
    linarith [inner_fderiv_add_eq_zero_of_const hW hp he₃ he₃ (fun q hq ↦ (hfr q hq).inner_b_b) v,
      real_inner_comm (e₃ p) (fderiv ℝ e₃ p v)]
  have h21 : ⟪e₁ p, fderiv ℝ e₂ p v⟫ = -(ω₁₂ p (fun _ ↦ v)) := by
    linarith [inner_fderiv_add_eq_zero_of_const hW hp he₁ he₂ (fun q hq ↦ (hfr q hq).inner_t_n) v]
  have h31 : ⟪e₁ p, fderiv ℝ e₃ p v⟫ = -(ω₁₃ p (fun _ ↦ v)) := by
    linarith [inner_fderiv_add_eq_zero_of_const hW hp he₁ he₃ (fun q hq ↦ (hfr q hq).inner_t_b) v]
  have h32 : ⟪e₂ p, fderiv ℝ e₃ p v⟫ = -(ω₂₃ p (fun _ ↦ v)) := by
    linarith [inner_fderiv_add_eq_zero_of_const hW hp he₂ he₃ (fun q hq ↦ (hfr q hq).inner_n_b) v]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hp_fr.eq_inner_smul_add (fderiv ℝ e₁ p v)]
    rw [h11, real_inner_comm (fderiv ℝ e₁ p v) (e₂ p), h12,
      real_inner_comm (fderiv ℝ e₁ p v) (e₃ p), h13, zero_smul, zero_add]
  · conv_lhs => rw [hp_fr.eq_inner_smul_add (fderiv ℝ e₂ p v)]
    rw [h21, h22, real_inner_comm (fderiv ℝ e₂ p v) (e₃ p), h23, zero_smul, add_zero, neg_smul]
  · conv_lhs => rw [hp_fr.eq_inner_smul_add (fderiv ℝ e₃ p v)]
    rw [h31, h32, h33, zero_smul, add_zero, neg_smul, neg_smul, sub_eq_add_neg]

/-- On an open set `W`, `RealizesSurfaceFrameOn` automatically implies `ContDiffOn ℝ 1 ω₁ W` and
`ContDiffOn ℝ 1 ω₂ W`. -/
theorem RealizesSurfaceFrameOn.contDiffOn_coframe {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) :
    ContDiffOn ℝ 1 ω₁ W ∧ ContDiffOn ℝ 1 ω₂ W := by
  rcases h with ⟨hσ, he₁, he₂, _, _, hfr, hdσ, _⟩
  have hdσ_c1 : ContDiffOn ℝ 1 (fderiv ℝ σ) W := hσ.fderiv_of_isOpen hW le_rfl
  have hv1 : ContDiffOn ℝ 1 (fun q ↦ fderiv ℝ σ q (1, 0)) W := hdσ_c1.clm_apply contDiffOn_const
  have hv2 : ContDiffOn ℝ 1 (fun q ↦ fderiv ℝ σ q (0, 1)) W := hdσ_c1.clm_apply contDiffOn_const
  refine ⟨contDiffOn_planeOneForm_iff.mpr ⟨?_, ?_⟩, contDiffOn_planeOneForm_iff.mpr ⟨?_, ?_⟩⟩
  · exact (hv1.inner ℝ he₁).congr fun q hq ↦ by
      simp [coeffDx_def, hdσ q hq (1, 0), inner_add_left, real_inner_smul_left,
        (hfr q hq).norm_t, (hfr q hq).inner_n_t]
  · exact (hv2.inner ℝ he₁).congr fun q hq ↦ by
      simp [coeffDy_def, hdσ q hq (0, 1), inner_add_left, real_inner_smul_left,
        (hfr q hq).norm_t, (hfr q hq).inner_n_t]
  · exact (hv1.inner ℝ he₂).congr fun q hq ↦ by
      simp [coeffDx_def, hdσ q hq (1, 0), inner_add_left, real_inner_smul_left,
        (hfr q hq).inner_t_n, (hfr q hq).norm_n]
  · exact (hv2.inner ℝ he₂).congr fun q hq ↦ by
      simp [coeffDy_def, hdσ q hq (0, 1), inner_add_left, real_inner_smul_left,
        (hfr q hq).inner_t_n, (hfr q hq).norm_n]

/-- **`C²` regularity bootstrap for adapted orthonormal frames.** If `(σ, e₁, e₂, e₃)` realizes
`(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)` on an open set `W` and `ω₁₂, ω₁₃, ω₂₃` are `C¹` on `W`, then `e₁, e₂,
e₃` are automatically `C²` on `W`. -/
theorem contDiffOn_two_frame_of_realizes {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ W) (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ W)
    (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ W) :
    ContDiffOn ℝ 2 e₁ W ∧ ContDiffOn ℝ 2 e₂ W ∧ ContDiffOn ℝ 2 e₃ W := by
  let toCLM : Λ¹ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv
  let smulL := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℝ³
  have hclm_smul {α : Ω¹} {f : ℝ × ℝ → ℝ³}
      (hα : ContDiffOn ℝ 1 α W) (hf : ContDiffOn ℝ 1 f W) :
      ContDiffOn ℝ 1 (fun q ↦ (toCLM (α q)).smulRight (f q)) W :=
    (smulL.contDiff.comp_contDiffOn (toCLM.contDiff.comp_contDiffOn hα)).clm_apply hf
  have h_app (α : Λ¹) (u : ℝ³) (v : ℝ × ℝ) :
      ((toCLM α).smulRight u) v = (α (fun _ ↦ v)) • u := by simp [toCLM]
  have ⟨_, he₁, he₂, he₃, _⟩ := h
  have hc2 {e : ℝ × ℝ → ℝ³} {df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ³}
      (he : ContDiffOn ℝ 1 e W) (hdf : ContDiffOn ℝ 1 df W)
      (heq : ∀ q ∈ W, ∀ v, fderiv ℝ e q v = df q v) : ContDiffOn ℝ 2 e W := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hW]
    exact ⟨he.differentiableOn one_ne_zero, by simp,
      hdf.congr fun q hq ↦ ContinuousLinearMap.ext (heq q hq)⟩
  refine ⟨hc2 he₁ ((hclm_smul hω₁₂ he₂).add (hclm_smul hω₁₃ he₃)) fun q hq v ↦ ?_,
    hc2 he₂ ((hclm_smul hω₁₂.neg he₁).add (hclm_smul hω₂₃ he₃)) fun q hq v ↦ ?_,
    hc2 he₃ ((hclm_smul hω₁₃.neg he₁).add (hclm_smul hω₂₃.neg he₂)) fun q hq v ↦ ?_⟩
  · rw [(h.fderiv_frame hW hq v).1, add_apply, h_app, h_app]
  · rw [(h.fderiv_frame hW hq v).2.1, add_apply, h_app, h_app]; simp [neg_smul]
  · rw [(h.fderiv_frame hW hq v).2.2, add_apply, h_app, h_app]; simp [neg_smul, sub_eq_add_neg]

end RealizationAndBootstrap

/-! ### Forward direction (Necessity of the Cartan structure equations) -/

section Necessity

private lemma mixed_fderiv_vector_expansion {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {σ e₁ e₂ e₃ f : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ α₁ α₂ α₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    {p : ℝ × ℝ} (hp : p ∈ W) (hf : ContDiffAt ℝ 2 f p)
    (hα₁ : DifferentiableAt ℝ α₁ p) (hα₂ : DifferentiableAt ℝ α₂ p)
    (hα₃ : DifferentiableAt ℝ α₃ p)
    (hdf : ∀ q ∈ W, ∀ v : ℝ × ℝ, fderiv ℝ f q v =
      (α₁ q (fun _ ↦ v)) • e₁ q + (α₂ q (fun _ ↦ v)) • e₂ q + (α₃ q (fun _ ↦ v)) • e₃ q) :
    extDeriv α₁ p = (α₂ p).wedge (-ω₁₂ p) + (α₃ p).wedge (-ω₁₃ p) ∧
    extDeriv α₂ p = (α₁ p).wedge (ω₁₂ p) + (α₃ p).wedge (-ω₂₃ p) ∧
    extDeriv α₃ p = (α₁ p).wedge (ω₁₃ p) + (α₂ p).wedge (ω₂₃ p) := by
  have he₁ := (h.2.1.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have he₂ := (h.2.2.1.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have he₃ := (h.2.2.2.1.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have hsymm : fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p (1, 0) -
      fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) p (0, 1) = 0 := by
    rw [(hf.hasFDerivAt_fderiv_apply le_rfl (0, 1)).fderiv,
      (hf.hasFDerivAt_fderiv_apply le_rfl (1, 0)).fderiv]
    simp [(hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
  have happ_diff {α : Ω¹} (hα : DifferentiableAt ℝ α p) (z : ℝ × ℝ) :
      DifferentiableAt ℝ (fun q ↦ α q (fun _ ↦ z)) p := by
    simpa [Function.comp_def] using
      (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ z)).differentiableAt.comp p hα
  have hterm (α : Ω¹) (hα : DifferentiableAt ℝ α p) (g : ℝ × ℝ → ℝ³) (hg : DifferentiableAt ℝ g p) :
      fderiv ℝ (fun q ↦ (α q (fun _ ↦ (0, 1))) • g q) p (1, 0) -
        fderiv ℝ (fun q ↦ (α q (fun _ ↦ (1, 0))) • g q) p (0, 1) =
      (extDeriv α p ![(1, 0), (0, 1)]) • g p +
        ((α p (fun _ ↦ (0, 1))) • fderiv ℝ g p (1, 0) -
          (α p (fun _ ↦ (1, 0))) • fderiv ℝ g p (0, 1)) := by
    rw [((happ_diff hα (0, 1)).hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv,
      ((happ_diff hα (1, 0)).hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv,
      add_apply, add_apply, smul_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      TauCeti.extDeriv_apply_pair_of_differentiableAt hα (1, 0) (0, 1)]
    module
  have hsplit (z v : ℝ × ℝ) : fderiv ℝ (fun q ↦
      (α₁ q (fun _ ↦ z)) • e₁ q + (α₂ q (fun _ ↦ z)) • e₂ q + (α₃ q (fun _ ↦ z)) • e₃ q) p v =
      fderiv ℝ (fun q ↦ (α₁ q (fun _ ↦ z)) • e₁ q) p v +
        fderiv ℝ (fun q ↦ (α₂ q (fun _ ↦ z)) • e₂ q) p v +
        fderiv ℝ (fun q ↦ (α₃ q (fun _ ↦ z)) • e₃ q) p v := by
    rw [((((happ_diff hα₁ z).fun_smul he₁).hasFDerivAt.fun_add
      ((happ_diff hα₂ z).fun_smul he₂).hasFDerivAt).fun_add
      ((happ_diff hα₃ z).fun_smul he₃).hasFDerivAt).fderiv]
    simp [add_apply]
  have hev_w : (fun q ↦ fderiv ℝ f q (0, 1)) =ᶠ[𝓝 p] fun q ↦
      (α₁ q (fun _ ↦ (0, 1))) • e₁ q + (α₂ q (fun _ ↦ (0, 1))) • e₂ q +
        (α₃ q (fun _ ↦ (0, 1))) • e₃ q := by
    filter_upwards [hW.mem_nhds hp] with q hq using hdf q hq (0, 1)
  have hev_u : (fun q ↦ fderiv ℝ f q (1, 0)) =ᶠ[𝓝 p] fun q ↦
      (α₁ q (fun _ ↦ (1, 0))) • e₁ q + (α₂ q (fun _ ↦ (1, 0))) • e₂ q +
        (α₃ q (fun _ ↦ (1, 0))) • e₃ q := by
    filter_upwards [hW.mem_nhds hp] with q hq using hdf q hq (1, 0)
  rw [hev_w.fderiv_eq, hev_u.fderiv_eq, hsplit (0, 1) (1, 0), hsplit (1, 0) (0, 1)] at hsymm
  have hcomb : (fderiv ℝ (fun q ↦ (α₁ q (fun _ ↦ (0, 1))) • e₁ q) p (1, 0) -
        fderiv ℝ (fun q ↦ (α₁ q (fun _ ↦ (1, 0))) • e₁ q) p (0, 1)) +
      (fderiv ℝ (fun q ↦ (α₂ q (fun _ ↦ (0, 1))) • e₂ q) p (1, 0) -
        fderiv ℝ (fun q ↦ (α₂ q (fun _ ↦ (1, 0))) • e₂ q) p (0, 1)) +
      (fderiv ℝ (fun q ↦ (α₃ q (fun _ ↦ (0, 1))) • e₃ q) p (1, 0) -
        fderiv ℝ (fun q ↦ (α₃ q (fun _ ↦ (1, 0))) • e₃ q) p (0, 1)) = 0 := by
    rw [← hsymm]; abel
  rw [hterm α₁ hα₁ e₁ he₁, hterm α₂ hα₂ e₂ he₂, hterm α₃ hα₃ e₃ he₃] at hcomb
  rcases h.fderiv_frame hW hp (1, 0) with ⟨he1u, he2u, he3u⟩
  rcases h.fderiv_frame hW hp (0, 1) with ⟨he1w, he2w, he3w⟩
  rw [he1u, he2u, he3u, he1w, he2w, he3w] at hcomb
  have hfr := h.2.2.2.2.2.1 p hp
  have h10 : (![(1, 0)] : Fin 1 → ℝ × ℝ) = fun _ ↦ (1, 0) := by funext i; fin_cases i; rfl
  have h01 : (![(0, 1)] : Fin 1 → ℝ × ℝ) = fun _ ↦ (0, 1) := by funext i; fin_cases i; rfl
  have hc1 := congrArg (inner ℝ (e₁ p)) hcomb
  have hc2 := congrArg (inner ℝ (e₂ p)) hcomb
  have hc3 := congrArg (inner ℝ (e₃ p)) hcomb
  simp only [inner_zero_right, inner_add_right, inner_sub_right, real_inner_smul_right,
    hfr.inner_t_t, hfr.inner_n_n, hfr.inner_b_b,
    hfr.inner_t_n, hfr.inner_n_t, hfr.inner_t_b, hfr.inner_b_t, hfr.inner_n_b, hfr.inner_b_n]
    at hc1 hc2 hc3
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [planeTwoForm_ext_iff, _root_.add_apply,
      ContinuousAlternatingMap.wedge_apply_one_one,
      ContinuousAlternatingMap.wedge_apply_one_one] <;>
    (conv_rhs => simp only [_root_.neg_apply, h10, h01])
  · linear_combination hc1
  · linear_combination hc2
  · linear_combination hc3

/-- **Necessity of the Cartan structure equations.** On an open domain `W`, any realization
`RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃` with `C¹` connection forms `ω₁₂, ω₁₃, ω₂₃`
satisfies all six extrinsic Cartan structure equations `IsSurfaceFrameFormsOn W`. -/
theorem RealizesSurfaceFrameOn.isSurfaceFrameFormsOn {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ W) (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ W)
    (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ W) :
    IsSurfaceFrameFormsOn W ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ := by
  obtain ⟨hω₁, hω₂⟩ := h.contDiffOn_coframe hW
  obtain ⟨he₁_2, he₂_2, _⟩ := contDiffOn_two_frame_of_realizes hW h hω₁₂ hω₁₃ hω₂₃
  intro p hp
  have hnhds := hW.mem_nhds hp
  have hd_ω₁ := (hω₁.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd_ω₂ := (hω₂.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd_ω₁₂ := (hω₁₂.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd_ω₁₃ := (hω₁₃.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd_ω₂₃ := (hω₂₃.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd_zero : DifferentiableAt ℝ (0 : Ω¹) p := differentiableAt_const 0
  have h_sig := mixed_fderiv_vector_expansion hW h hp (h.1.contDiffAt hnhds) hd_ω₁ hd_ω₂ hd_zero
    (fun q hq v ↦ by simp [h.2.2.2.2.2.2.1 q hq v])
  have h_e1 := mixed_fderiv_vector_expansion hW h hp (he₁_2.contDiffAt hnhds) hd_zero hd_ω₁₂ hd_ω₁₃
    (fun q hq v ↦ by simp [(h.fderiv_frame hW hq v).1])
  have h_e2 := mixed_fderiv_vector_expansion hW h hp (he₂_2.contDiffAt hnhds) hd_ω₁₂.neg hd_zero
    hd_ω₂₃ (fun q hq v ↦ by simp [(h.fderiv_frame hW hq v).2.1, neg_smul])
  have hd0 : extDeriv (0 : Ω¹) p = 0 :=
    congrFun (ContinuousAlternatingMap.extDeriv_const (0 : Λ¹)) p
  refine ⟨by simpa using h_sig.1, by simpa using h_sig.2.1, ?_,
    by simpa using h_e1.2.1, by simpa using h_e1.2.2, by simpa using h_e2.2.2⟩
  have h3 := h_sig.2.2; rw [hd0] at h3; exact h3.symm

/-- **Local-to-global necessity.** If `U ⊆ ℝ × ℝ` is open, `ω₁₂, ω₁₃, ω₂₃` are `C¹` on `U`, and
every `p₀ ∈ U` admits an open neighborhood `W ⊆ U` carrying a surface frame realization of
`(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)`, then `IsCoframeOn U ω₁ ω₂` and
`IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃` hold on `U`. -/
theorem isCoframeOn_and_isSurfaceFrameFormsOn_of_locally_realizes
    {U : Set (ℝ × ℝ)} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ U) (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ U)
    (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ U)
    (hloc : ∀ p₀ ∈ U, ∃ W ⊆ U, IsOpen W ∧ p₀ ∈ W ∧
      ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³,
        RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) :
    IsCoframeOn U ω₁ ω₂ ∧ IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨W, _, _, hpW, σ, e₁, e₂, e₃, hreal⟩ := hloc p hp
    exact hreal.wedge_ne_zero hpW
  · obtain ⟨W, hWU, hW, hpW, σ, e₁, e₂, e₃, hreal⟩ := hloc p hp
    exact hreal.isSurfaceFrameFormsOn hW (hω₁₂.mono hWU) (hω₁₃.mono hWU) (hω₂₃.mono hWU) p hpW

end Necessity

/-! ### Backward direction (Existence — Bonnet's Local Surface Theorem) -/

section Existence

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def matEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j

private def matOfCLM : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    3 fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin 3)).sup fun i ↦ ∑ j : Fin 3, ‖f i j‖₊) ≤
          (3 : NNReal) * ‖f‖₊ := Finset.sup_le fun i _ ↦
        (Finset.sum_le_sum fun j _ ↦
          (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)).trans_eq (by simp)
      change ‖Matrix.of f‖ ≤ (3 : ℝ) * ‖f‖; rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup

private lemma contDiffOn_matrix3_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : WithTop ℕ∞} {M : X → Matrix (Fin 3) (Fin 3) ℝ} {s : Set X} :
    ContDiffOn ℝ r M s ↔ ∀ i j : Fin 3, ContDiffOn ℝ r (fun x ↦ M x i j) s :=
  ⟨fun h i j ↦ (matEntryCLM i j).contDiff.comp_contDiffOn h, fun h ↦
    matOfCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ h i j)⟩

private lemma continuousOn_matrix3_iff {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 3) (Fin 3) ℝ} {s : Set X} :
    ContinuousOn M s ↔ ∀ i j : Fin 3, ContinuousOn (fun x ↦ M x i j) s :=
  ⟨fun h i j ↦ (matEntryCLM i j).continuous.comp_continuousOn h, fun h ↦
    matOfCLM.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j)⟩

/-- Skew-symmetric `3 × 3` matrix constructor `[[0, a, b], [-a, 0, c], [-b, -c, 0]]`. -/
def skewMatrix3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => a | 0, 2 => b
    | 1, 0 => -a | 1, 1 => 0 | 1, 2 => c
    | 2, 0 => -b | 2, 1 => -c | 2, 2 => 0

@[simp] theorem transpose_skewMatrix3 (a b c : ℝ) :
    (skewMatrix3 a b c)ᵀ = -skewMatrix3 a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMatrix3]

private lemma contDiffOn_skewMatrix3 {U : Set (ℝ × ℝ)} {a b c : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U) (hc : ContDiffOn ℝ 1 c U) :
    ContDiffOn ℝ 1 (fun p ↦ skewMatrix3 (a p) (b p) (c p)) U := by
  rw [contDiffOn_matrix3_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp only [skewMatrix3, of_apply]
  exacts [contDiffOn_const, ha, hb, ha.neg, contDiffOn_const, hc, hb.neg, hc.neg, contDiffOn_const]

/-- The `dx`-component `3 × 3` skew-symmetric Cartan connection matrix field `A(p)`. -/
def connMatrixDx (ω₁₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  skewMatrix3 (coeffDx ω₁₂ p) (coeffDx ω₁₃ p) (coeffDx ω₂₃ p)

/-- The `dt`-component `3 × 3` skew-symmetric Cartan connection matrix field `B(p)`. -/
def connMatrixDy (ω₁₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  skewMatrix3 (coeffDy ω₁₂ p) (coeffDy ω₁₃ p) (coeffDy ω₂₃ p)

@[simp] theorem transpose_connMatrixDx (ω₁₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) :
    (connMatrixDx ω₁₂ ω₁₃ ω₂₃ p)ᵀ = -connMatrixDx ω₁₂ ω₁₃ ω₂₃ p := transpose_skewMatrix3 _ _ _

@[simp] theorem transpose_connMatrixDy (ω₁₂ ω₁₃ ω₂₃ : Ω¹) (p : ℝ × ℝ) :
    (connMatrixDy ω₁₂ ω₁₃ ω₂₃ p)ᵀ = -connMatrixDy ω₁₂ ω₁₃ ω₂₃ p := transpose_skewMatrix3 _ _ _

private lemma contDiffOn_connMatrixDx {U : Set (ℝ × ℝ)} {ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h12 : ContDiffOn ℝ 1 ω₁₂ U) (h13 : ContDiffOn ℝ 1 ω₁₃ U) (h23 : ContDiffOn ℝ 1 ω₂₃ U) :
    ContDiffOn ℝ 1 (connMatrixDx ω₁₂ ω₁₃ ω₂₃) U :=
  contDiffOn_skewMatrix3 (contDiffOn_planeOneForm_iff.mp h12).1
    (contDiffOn_planeOneForm_iff.mp h13).1 (contDiffOn_planeOneForm_iff.mp h23).1

private lemma contDiffOn_connMatrixDy {U : Set (ℝ × ℝ)} {ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h12 : ContDiffOn ℝ 1 ω₁₂ U) (h13 : ContDiffOn ℝ 1 ω₁₃ U) (h23 : ContDiffOn ℝ 1 ω₂₃ U) :
    ContDiffOn ℝ 1 (connMatrixDy ω₁₂ ω₁₃ ω₂₃) U :=
  contDiffOn_skewMatrix3 (contDiffOn_planeOneForm_iff.mp h12).2
    (contDiffOn_planeOneForm_iff.mp h13).2 (contDiffOn_planeOneForm_iff.mp h23).2

/-- **Zero-curvature matrix compatibility.** Under `IsSurfaceFrameFormsOn U`, the `3 × 3`
connection matrices `A = connMatrixDx` and `B = connMatrixDy` satisfy
`∂_x B(p) - ∂_t A(p) = A(p) * B(p) - B(p) * A(p)` at every `p ∈ U`. -/
theorem connMatrix_compatibility_of_isSurfaceFrameFormsOn {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h12 : ContDiffOn ℝ 1 ω₁₂ U) (h13 : ContDiffOn ℝ 1 ω₁₃ U) (h23 : ContDiffOn ℝ 1 ω₂₃ U)
    (hsurf : IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun x ↦ connMatrixDy ω₁₂ ω₁₃ ω₂₃ (x, p.2)) p.1 -
        deriv (fun t ↦ connMatrixDx ω₁₂ ω₁₃ ω₂₃ (p.1, t)) p.2 =
      connMatrixDx ω₁₂ ω₁₃ ω₂₃ p * connMatrixDy ω₁₂ ω₁₃ ω₂₃ p -
        connMatrixDy ω₁₂ ω₁₃ ω₂₃ p * connMatrixDx ω₁₂ ω₁₃ ω₂₃ p := by
  have hnhds := hU.mem_nhds hp
  have hA_d := ((contDiffOn_connMatrixDx h12 h13 h23).differentiableOn one_ne_zero p hp
    |>.differentiableAt hnhds)
  have hB_d := ((contDiffOn_connMatrixDy h12 h13 h23).differentiableOn one_ne_zero p hp
    |>.differentiableAt hnhds)
  have hBx := TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) hB_d
  have hAt := TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) hA_d
  have hBx_entry := hasDerivAt_matrix_iff_entrywise.mp (hBx.deriv ▸ hBx)
  have hAt_entry := hasDerivAt_matrix_iff_entrywise.mp (hAt.deriv ▸ hAt)
  have hd12 := (h12.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd13 := (h13.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  have hd23 := (h23.differentiableOn one_ne_zero p hp).differentiableAt hnhds
  rcases hsurf p hp with ⟨_, _, _, hg12, hc13, hc23⟩
  have he12 : deriv (fun x ↦ coeffDy ω₁₂ (x, p.2)) p.1 -
      deriv (fun t ↦ coeffDx ω₁₂ (p.1, t)) p.2 =
      -(coeffDx ω₁₃ p * coeffDy ω₂₃ p - coeffDy ω₁₃ p * coeffDx ω₂₃ p) := by
    have h := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) hg12
    rwa [extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hd12, _root_.smul_apply,
      wedge_realPlaneDx_realPlaneDy_std, smul_eq_mul, mul_one,
      _root_.neg_apply, wedge_apply_std_basis] at h
  have he13 : deriv (fun x ↦ coeffDy ω₁₃ (x, p.2)) p.1 -
      deriv (fun t ↦ coeffDx ω₁₃ (p.1, t)) p.2 =
      coeffDx ω₁₂ p * coeffDy ω₂₃ p - coeffDy ω₁₂ p * coeffDx ω₂₃ p := by
    have h := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) hc13
    rwa [extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hd13, _root_.smul_apply,
      wedge_realPlaneDx_realPlaneDy_std, smul_eq_mul, mul_one, wedge_apply_std_basis] at h
  have he23 : deriv (fun x ↦ coeffDy ω₂₃ (x, p.2)) p.1 -
      deriv (fun t ↦ coeffDx ω₂₃ (p.1, t)) p.2 =
      -(coeffDx ω₁₂ p) * coeffDy ω₁₃ p + coeffDy ω₁₂ p * coeffDx ω₁₃ p := by
    have h := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) hc23
    rw [extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hd23, _root_.smul_apply,
      wedge_realPlaneDx_realPlaneDy_std, smul_eq_mul, mul_one,
      wedge_neg_left, _root_.neg_apply, wedge_apply_std_basis] at h; linarith
  ext i j
  change (deriv (fun x ↦ connMatrixDy ω₁₂ ω₁₃ ω₂₃ (x, p.2)) p.1) i j -
      (deriv (fun t ↦ connMatrixDx ω₁₂ ω₁₃ ω₂₃ (p.1, t)) p.2) i j = _
  rw [← (hBx_entry i j).deriv, ← (hAt_entry i j).deriv]; fin_cases i <;> fin_cases j <;>
    simp only [connMatrixDx, connMatrixDy, skewMatrix3, of_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_three, deriv_const]
  · ring
  · linarith [he12]
  · linarith [he13]
  · rw [deriv.fun_neg, deriv.fun_neg]; linarith [he12]
  · ring
  · linarith [he23]
  · rw [deriv.fun_neg, deriv.fun_neg]; linarith [he13]
  · rw [deriv.fun_neg, deriv.fun_neg]; linarith [he23]
  · ring

private lemma hasFDerivAt_of_partial_derivs {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {f fx ft : ℝ × ℝ → G}
    (hfx : ∀ q ∈ W, HasDerivAt (fun x ↦ f (x, q.2)) (fx q) q.1)
    (hft : ∀ q ∈ W, HasDerivAt (fun t ↦ f (q.1, t)) (ft q) q.2)
    {p : ℝ × ℝ} (hp : p ∈ W) (hfx_cont : ContinuousAt fx p) :
    HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ft p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hev1 : ∀ᶠ q in 𝓝 p, ‖fx q - fx p‖ < c / 2 :=
    ((hfx_cont.sub continuousAt_const).norm).eventually (gt_mem_nhds (by simpa using half_pos hc))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds hp) hev1)
  have hev_t := continuousAt_snd.eventually
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hft p hp)) (half_pos hc))
  filter_upwards [Metric.ball_mem_nhds p hr_pos, hev_t] with q hq_ball hq_t
  have hq_dist : max |q.1 - p.1| |q.2 - p.2| < r := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq_ball
  have hq2_r : |q.2 - p.2| < r := lt_of_le_of_lt (le_max_right _ _) hq_dist
  have hq1_r : |q.1 - p.1| < r := lt_of_le_of_lt (le_max_left _ _) hq_dist
  have hxq_mem {x : ℝ} (hx : x ∈ Ioo (p.1 - r) (p.1 + r)) : (x, q.2) ∈ Metric.ball p r := by
    have hx_r : |x - p.1| < r := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, hx_r, hq2_r]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y ↦ f (y, q.2) - (y - p.1) • fx p) (s := Ioo (p.1 - r) (p.1 + r))
    (x := p.1) (y := q.1)
    (fun x hx ↦ ((hfx (x, q.2) (hr_sub (hxq_mem hx)).1).sub
      (by simpa using ((hasDerivAt_id x).sub_const p.1).smul_const (fx p))).hasDerivWithinAt)
    (fun x hx ↦ (hr_sub (hxq_mem hx)).2.le) (convex_Ioo (p.1 - r) (p.1 + r))
    ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
    (by rcases abs_lt.mp hq1_r with ⟨hL, hR⟩; exact ⟨by linarith, by linarith⟩)
  simp only [sub_self, zero_smul, sub_zero] at hmvt
  have hsplit : f q - f p -
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ft p)) (q - p)) =
      (f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) • fx p) +
        (f (p.1, q.2) - f p - (q.2 - p.2) • ft p) := by simp [add_apply]; abel
  rw [hsplit]
  have hn1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
  have hn2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  rw [sub_right_comm (f (q.1, q.2))] at hmvt
  calc ‖(f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) • fx p) +
          (f (p.1, q.2) - f p - (q.2 - p.2) • ft p)‖
      ≤ ‖f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) • fx p‖ +
          ‖f (p.1, q.2) - f p - (q.2 - p.2) • ft p‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖q.1 - p.1‖ + c / 2 * ‖q.2 - p.2‖ := add_le_add hmvt hq_t
    _ ≤ c / 2 * ‖q - p‖ + c / 2 * ‖q - p‖ := by gcongr
    _ = c * ‖q - p‖ := by ring

private lemma hasDerivAt_intervalIntegral_of_continuousOn_Ioo
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {a b x₀ x : ℝ} {f : ℝ → G} (hf : ContinuousOn f (Ioo a b))
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun u ↦ ∫ y in x₀..u, f y) (f x) x := by
  let c : ℝ := (a + min x₀ x) / 2; let d : ℝ := (max x₀ x + b) / 2
  have hc_lt : c < min x₀ x := by dsimp [c]; linarith [lt_min hx₀.1 hx.1]
  have hd_gt : max x₀ x < d := by dsimp [d]; linarith [max_lt hx₀.2 hx.2]
  have hcd : c ≤ d := le_of_lt (hc_lt.trans ((min_le_max).trans_lt hd_gt))
  have hsub : Icc c d ⊆ Ioo a b := fun y hy ↦
    ⟨lt_of_lt_of_le (by dsimp [c]; linarith [lt_min hx₀.1 hx.1]) hy.1,
     lt_of_le_of_lt hy.2 (by dsimp [d]; linarith [max_lt hx₀.2 hx.2])⟩
  have hx_mem : x ∈ Ioo c d :=
    ⟨lt_of_lt_of_le hc_lt (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hd_gt⟩
  have hx₀_mem : x₀ ∈ Icc c d :=
    ⟨le_of_lt (lt_of_lt_of_le hc_lt (min_le_left _ _)),
     le_of_lt (lt_of_le_of_lt (le_max_left _ _) hd_gt)⟩
  have hcont_ext := TauCeti.continuous_extendIcc_of_continuousOn hcd (hf.mono hsub)
  have hd_ext := (hcont_ext.integral_hasStrictDerivAt x₀ x).hasDerivAt
  rw [TauCeti.extendIcc_of_mem hcd f (Ioo_subset_Icc_self hx_mem)] at hd_ext
  refine hd_ext.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with u hu
  exact intervalIntegral.integral_congr fun y hy ↦ (TauCeti.extendIcc_of_mem hcd f
    ((convex_Icc c d).ordConnected.uIcc_subset hx₀_mem (Ioo_subset_Icc_self hu) hy)).symm

private lemma det_eq_tripleProduct3_rows (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.det = tripleProduct3 (toLp 2 (M 0)) (toLp 2 (M 1)) (toLp 2 (M 2)) := by
  rw [Matrix.det_fin_three, tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]
  simp only [ofLp_cross3, cross_apply, dotProduct, Fin.sum_univ_three, Fin.isValue]
  dsimp; ring

private lemma isRightHandedFrame3_rows_of_orthogonal_det_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : M * Mᵀ = 1) (hdet : M.det = 1) :
    IsRightHandedFrame3 (toLp 2 (M 0)) (toLp 2 (M 1)) (toLp 2 (M 2)) := by
  let r0 : ℝ³ := toLp 2 (M 0); let r1 : ℝ³ := toLp 2 (M 1); let r2 : ℝ³ := toLp 2 (M 2)
  have hinner (i j : Fin 3) : ⟪toLp 2 (M i), toLp 2 (M j)⟫ = (M * Mᵀ) i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [Matrix.mul_apply, dotProduct]
  have h00 : ⟪r0, r0⟫ = 1 := by simpa [r0, horth] using hinner 0 0
  have h11 : ⟪r1, r1⟫ = 1 := by simpa [r1, horth] using hinner 1 1
  have h22 : ⟪r2, r2⟫ = 1 := by simpa [r2, horth] using hinner 2 2
  have h01 : ⟪r0, r1⟫ = 0 := by simpa [r0, r1, horth] using hinner 0 1
  have hn0 : ‖r0‖ = 1 := by nlinarith [real_inner_self_eq_norm_sq r0, norm_nonneg r0]
  have hn1 : ‖r1‖ = 1 := by nlinarith [real_inner_self_eq_norm_sq r1, norm_nonneg r1]
  have hnc : ‖cross3 r0 r1‖ = 1 := by rw [norm_cross3_of_inner_eq_zero h01, hn0, hn1, mul_one]
  have htp : ⟪r2, cross3 r0 r1⟫ = 1 := by
    rw [← tripleProduct3_def, ← tripleProduct3_cyclic r1 r2 r0,
      ← tripleProduct3_cyclic r0 r1 r2, ← det_eq_tripleProduct3_rows, hdet]
  have htp' : ⟪cross3 r0 r1, r2⟫ = 1 := by rwa [real_inner_comm]
  have hdiff_zero : ‖r2 - cross3 r0 r1‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, h22, htp, htp', real_inner_self_eq_norm_sq, hnc]
    norm_num
  exact (isRightHandedFrame3_iff _ _ _).mpr
    ⟨hn0, hn1, h01, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))⟩

/-- Duhamel–FTC flat special-orthogonal `3 × 3` matrix propagator on an open rectangle in `U`. -/
private lemma exists_flat_specialOrthogonal_matrix
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ U) (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ U)
    (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ U) (hsurf : IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    {x₀ t₀ δ : ℝ} (hδ : 0 < δ)
    (hbox_U : Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ U) :
    let W := Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (t₀ - δ) (t₀ + δ)
    ∃ F : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn F W ∧
      (∀ q ∈ W, HasFDerivAt F
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (connMatrixDx ω₁₂ ω₁₃ ω₂₃ q * F q) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (connMatrixDy ω₁₂ ω₁₃ ω₂₃ q * F q)) q) ∧
      (∀ q ∈ W, F q * (F q)ᵀ = 1) ∧ (∀ q ∈ W, (F q).det = 1) := by
  intro W
  have hx_le : x₀ - δ ≤ x₀ + δ := by linarith
  have ht_le : t₀ - δ ≤ t₀ + δ := by linarith
  let Ix := Ioo (x₀ - δ) (x₀ + δ); let It := Ioo (t₀ - δ) (t₀ + δ)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hx₀_mem : x₀ ∈ Ix := ⟨by linarith, by linarith⟩
  have ht₀_mem : t₀ ∈ It := ⟨by linarith, by linarith⟩
  have hp₀_W : (x₀, t₀) ∈ W := ⟨hx₀_mem, ht₀_mem⟩
  have hW_U : W ⊆ U := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hbox_U
  let A := connMatrixDx ω₁₂ ω₁₃ ω₂₃; let B := connMatrixDy ω₁₂ ω₁₃ ω₂₃
  have hA_c1 : ContDiffOn ℝ 1 A U := contDiffOn_connMatrixDx hω₁₂ hω₁₃ hω₂₃
  have hB_c1 : ContDiffOn ℝ 1 B U := contDiffOn_connMatrixDy hω₁₂ hω₁₃ hω₂₃
  let B₀_ext := TauCeti.extendIcc (t₀ - δ) (t₀ + δ) ht_le (fun s ↦ B (x₀, s))
  let F₁ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ TauCeti.linearPropagator B₀_ext t t₀
  let M : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t y ↦ A (y, t)
  let M_ext : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ TauCeti.extendIcc (x₀ - δ) (x₀ + δ) hx_le (M t)
  let F : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun q ↦ TauCeti.linearPropagator (M_ext q.2) q.1 x₀ * F₁ q.2
  have hB₀_cont : ContinuousOn (fun s ↦ B (x₀, s)) (Icc (t₀ - δ) (t₀ + δ)) :=
    hB_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ hbox_U ⟨⟨by linarith, by linarith⟩, hs⟩
  have hF₁_t₀ : F₁ t₀ = 1 :=
    TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn ht_le hB₀_cont) t₀
  have hF₁_deriv : ∀ t ∈ It, HasDerivAt F₁ (B (x₀, t) * F₁ t) t := fun t ht ↦
    TauCeti.hasDerivAt_linearPropagator_extendIcc_left ht_le hB₀_cont (Ioo_subset_Icc_self ht) t₀
  have hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (It ×ˢ Icc (x₀ - δ) (x₀ + δ)) :=
    hA_c1.continuousOn.comp continuous_swap.continuousOn
      fun p hp ↦ hbox_U ⟨hp.2, Ioo_subset_Icc_self hp.1⟩
  have hF_p₀ : F (x₀, t₀) = 1 := by
    have hMx₀ : ContinuousOn (M t₀) (Icc (x₀ - δ) (x₀ + δ)) :=
      hA_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ hbox_U ⟨hy, Ioo_subset_Icc_self ht₀_mem⟩
    dsimp only [F]
    rw [TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn hx_le hMx₀) x₀,
      hF₁_t₀, mul_one]
  have hF_dx : ∀ q ∈ W, HasDerivAt (fun x ↦ F (x, q.2)) (A q * F q) q.1 := fun q ⟨hqx, hqt⟩ ↦
    ((TauCeti.hasDerivAt_linearPropagator_extendIcc_left hx_le
      (hA_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ hbox_U ⟨hy, Ioo_subset_Icc_self hqt⟩)
      (Ioo_subset_Icc_self hqx) x₀).mul_const (F₁ q.2)).congr_deriv (Matrix.mul_assoc _ _ _)
  let span1 : Matrix (Fin 3) (Fin 3) ℝ ≃L[ℝ] (ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) :=
    ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Matrix (Fin 3) (Fin 3) ℝ)
  let DM : ℝ → ℝ → ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    fun t y ↦ ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ A (y, t) (0, 1))
  have hDM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ DM p.1 p.2) (It ×ˢ Icc (x₀ - δ) (x₀ + δ)) :=
    span1.continuous.comp_continuousOn
      (((hA_c1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).comp
        continuous_swap.continuousOn fun p hp ↦ hbox_U ⟨hp.2, Ioo_subset_Icc_self hp.1⟩)
  have hM_fderiv : ∀ t ∈ It, ∀ y ∈ Icc (x₀ - δ) (x₀ + δ),
      HasFDerivAt (fun τ ↦ M τ y) (DM t y) t := fun t ht y hy ↦
    (TauCeti.hasDerivAt_slice_right (a := y) (t := t)
      ((hA_c1.differentiableOn one_ne_zero (y, t) (hbox_U ⟨hy, Ioo_subset_Icc_self ht⟩))
        |>.differentiableAt (hU.mem_nhds (hbox_U ⟨hy, Ioo_subset_Icc_self ht⟩)))).hasFDerivAt
  have hF_dt : ∀ q ∈ W, HasDerivAt (fun t ↦ F (q.1, t)) (B q * F q) q.2 := by
    intro q ⟨hqx, hqt⟩
    have hfd := (TauCeti.hasFDerivAt_linearPropagator_extendIcc isOpen_Ioo hx_le
      hM_cont hDM_cont hM_fderiv hqt q.1 x₀).hasDerivAt
    have hMt_cont : Continuous (M_ext q.2) :=
      (TauCeti.continuousOn_extendIcc_prod hx_le hM_cont).comp_continuous
        (continuous_const.prodMk continuous_id) fun y ↦ ⟨hqt, trivial⟩
    have hDMt_cont : Continuous (TauCeti.extendIcc (x₀ - δ) (x₀ + δ) hx_le (DM q.2)) :=
      (TauCeti.continuousOn_extendIcc_prod hx_le hDM_cont).comp_continuous
        (continuous_const.prodMk continuous_id) fun y ↦ ⟨hqt, trivial⟩
    rw [TauCeti.linearPropagatorFDeriv_apply hMt_cont hDMt_cont q.1 x₀ 1] at hfd
    have huIcc_sub : uIcc x₀ q.1 ⊆ Icc (x₀ - δ) (x₀ + δ) :=
      (convex_Icc _ _).ordConnected.uIcc_subset
        (Ioo_subset_Icc_self hx₀_mem) (Ioo_subset_Icc_self hqx)
    have hg_deriv : ∀ y ∈ uIcc x₀ q.1,
        HasDerivAt (fun z ↦ TauCeti.linearPropagator (M_ext q.2) q.1 z * B (z, q.2) *
          TauCeti.linearPropagator (M_ext q.2) z x₀)
          (TauCeti.linearPropagator (M_ext q.2) q.1 y *
            (TauCeti.extendIcc (x₀ - δ) (x₀ + δ) hx_le (DM q.2) y 1) *
            TauCeti.linearPropagator (M_ext q.2) y x₀) y := by
      intro y hy
      have hy_box : y ∈ Icc (x₀ - δ) (x₀ + δ) := huIcc_sub hy
      have hyU : (y, q.2) ∈ U := hbox_U ⟨hy_box, Ioo_subset_Icc_self hqt⟩
      have hMt_c : ContinuousOn (M q.2) (Icc (x₀ - δ) (x₀ + δ)) :=
        hA_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ hbox_U ⟨hz, Ioo_subset_Icc_self hqt⟩
      have hdL : HasDerivAt (fun z ↦ TauCeti.linearPropagator (M_ext q.2) q.1 z)
          (-(TauCeti.linearPropagator (M_ext q.2) q.1 y * M q.2 y)) y :=
        TauCeti.hasDerivAt_linearPropagator_extendIcc_right hx_le hMt_c q.1 hy_box
      have hdR : HasDerivAt (fun z ↦ TauCeti.linearPropagator (M_ext q.2) z x₀)
          (M q.2 y * TauCeti.linearPropagator (M_ext q.2) y x₀) y :=
        TauCeti.hasDerivAt_linearPropagator_extendIcc_left hx_le hMt_c hy_box x₀
      have hdB := TauCeti.hasDerivAt_slice_left (s := y) (b := q.2)
        ((hB_c1.differentiableOn one_ne_zero (y, q.2) hyU).differentiableAt (hU.mem_nhds hyU))
      have hdA_eq : DM q.2 y 1 = deriv (fun s ↦ A (y, s)) q.2 := by
        rw [show DM q.2 y 1 = fderiv ℝ A (y, q.2) (0, 1) by simp [DM],
          (TauCeti.hasDerivAt_slice_right (a := y) (t := q.2)
            ((hA_c1.differentiableOn one_ne_zero (y, q.2) hyU).differentiableAt
              (hU.mem_nhds hyU))).deriv]
      have hcompat := connMatrix_compatibility_of_isSurfaceFrameFormsOn hU hω₁₂ hω₁₃ hω₂₃ hsurf hyU
      have hAt_eq : deriv (fun s ↦ A (y, s)) q.2 =
          deriv (fun z ↦ B (z, q.2)) y - (A (y, q.2) * B (y, q.2) - B (y, q.2) * A (y, q.2)) := by
        ext i j; have h_ij := congrFun (congrFun hcompat i) j
        change (deriv (fun x ↦ connMatrixDy ω₁₂ ω₁₃ ω₂₃ (x, q.2)) y) i j -
            (deriv (fun t ↦ connMatrixDx ω₁₂ ω₁₃ ω₂₃ (y, t)) q.2) i j =
          (connMatrixDx ω₁₂ ω₁₃ ω₂₃ (y, q.2) * connMatrixDy ω₁₂ ω₁₃ ω₂₃ (y, q.2)) i j -
            (connMatrixDy ω₁₂ ω₁₃ ω₂₃ (y, q.2) * connMatrixDx ω₁₂ ω₁₃ ω₂₃ (y, q.2)) i j at h_ij
        change deriv (fun s ↦ A (y, s)) q.2 i j = deriv (fun z ↦ B (z, q.2)) y i j -
          ((A (y, q.2) * B (y, q.2)) i j - (B (y, q.2) * A (y, q.2)) i j); linarith
      refine ((hdL.mul (hdB.deriv ▸ hdB)).mul hdR).congr_deriv ?_
      rw [TauCeti.extendIcc_of_mem hx_le (DM q.2) hy_box, hdA_eq, hAt_eq]
      dsimp only [M, Pi.mul_apply]; noncomm_ring
    have hg_int : IntervalIntegrable
        (fun y ↦ TauCeti.linearPropagator (M_ext q.2) q.1 y *
          (TauCeti.extendIcc (x₀ - δ) (x₀ + δ) hx_le (DM q.2) y 1) *
          TauCeti.linearPropagator (M_ext q.2) y x₀) MeasureTheory.volume x₀ q.1 :=
      (((TauCeti.continuous_linearPropagator hMt_cont).comp
        (continuous_const.prodMk continuous_id) |>.mul (hDMt_cont.clm_apply continuous_const)).mul
        ((TauCeti.continuous_linearPropagator hMt_cont).comp
          (continuous_id.prodMk continuous_const))).intervalIntegrable x₀ q.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_int,
      TauCeti.linearPropagator_self hMt_cont q.1,
      TauCeti.linearPropagator_self hMt_cont x₀, one_mul, mul_one] at hfd
    exact (hfd.mul (hF₁_deriv q.2 hqt)).congr_deriv (by dsimp only [F]; noncomm_ring)
  have hF_cont : ContinuousOn F W := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ TauCeti.linearPropagator (M_ext q.2) q.1 x₀) W :=
      (TauCeti.continuousOn_parametric_linearPropagator_extendIcc hx_le hM_cont).comp
        (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).continuousOn
        fun q hq ↦ ⟨hq.2, trivial⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ F₁ q.2) W :=
      (HasDerivAt.continuousOn fun t ht ↦ hF₁_deriv t ht).comp continuous_snd.continuousOn
        fun q hq ↦ hq.2
    exact h1.mul h2
  have hF_fderiv : ∀ q ∈ W, HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (A q * F q) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (B q * F q)) q := fun q hq ↦
    hasFDerivAt_of_partial_derivs hW_open hF_dx hF_dt hq
      ((hA_c1.continuousOn.mono hW_U |>.mul hF_cont).continuousAt (hW_open.mem_nhds hq))
  have horth_deriv {X G : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
      (hX : HasDerivAt X (G s * X s) s) (hskew : (G s)ᵀ = -G s) :
      HasDerivAt (fun u ↦ (X u)ᵀ * X u) 0 s := by
    have hXt : HasDerivAt (fun u ↦ (X u)ᵀ) ((G s * X s)ᵀ) s :=
      hasDerivAt_matrix_iff_entrywise.mpr fun i j ↦ (hasDerivAt_matrix_iff_entrywise.mp hX) j i
    exact (hXt.mul hX).congr_deriv (by
      rw [Matrix.transpose_mul, hskew, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
        neg_add_cancel])
  have hFtF_x₀ : ∀ t ∈ It, (F (x₀, t))ᵀ * F (x₀, t) = 1 := fun t ht ↦ by
    have hd : ∀ s ∈ It, HasDerivAt (fun u ↦ (F (x₀, u))ᵀ * F (x₀, u)) 0 s := fun s hs ↦
      horth_deriv (X := fun u ↦ F (x₀, u)) (G := fun u ↦ B (x₀, u))
        (hF_dt (x₀, s) ⟨hx₀_mem, hs⟩) (transpose_connMatrixDy _ _ _ (x₀, s))
    simpa [hF_p₀] using isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd s hs).deriv) ht ht₀_mem
  have hFFt : ∀ q ∈ W, F q * (F q)ᵀ = 1 := fun q ⟨hqx, hqt⟩ ↦ by
    have hd : ∀ x ∈ Ix, HasDerivAt (fun y ↦ (F (y, q.2))ᵀ * F (y, q.2)) 0 x := fun x hx ↦
      horth_deriv (X := fun y ↦ F (y, q.2)) (G := fun y ↦ A (y, q.2))
        (hF_dx (x, q.2) ⟨hx, hqt⟩) (transpose_connMatrixDx _ _ _ (x, q.2))
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x hx).deriv) hqx hx₀_mem
    rw [hFtF_x₀ q.2 hqt] at heq; exact mul_eq_one_comm.mp heq
  have hdetF : ∀ q ∈ W, (F q).det = 1 := by
    have hdet_sq : ∀ q ∈ W, (F q).det ^ 2 = 1 := fun q hq ↦ by
      have h := congrArg Matrix.det (hFFt q hq)
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    have hpre : IsPreconnected W := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hdet_cont : ContinuousOn (fun q ↦ (F q).det) W :=
      continuous_id.matrix_det.comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
          (continuousOn_matrix3_iff.mp hF_cont) i j)
    intro q hq; by_contra hne
    have hneg1 : (F q).det = -1 := (sq_eq_one_iff.mp (hdet_sq q hq)).resolve_left hne
    have h0_in : (0 : ℝ) ∈ Icc ((F q).det) ((F (x₀, t₀)).det) :=
      ⟨by rw [hneg1]; norm_num, by rw [hF_p₀, Matrix.det_one]; norm_num⟩
    rcases hpre.intermediate_value hq hp₀_W hdet_cont h0_in with ⟨z, hz, hz0⟩
    dsimp only at hz0
    have h1 := hdet_sq z hz; rw [hz0] at h1; norm_num at h1
  exact ⟨F, hF_cont, hF_fderiv, hFFt, hdetF⟩

/-- **Existence of local adapted moving frames and immersions (Bonnet's Local Surface Theorem).**
Let `U ⊆ ℝ × ℝ` be open, and let `ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃` be `C¹` planar one-forms on `U` satisfying
`IsCoframeOn U ω₁ ω₂` and `IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃`. Then for every
`p₀ = (x₀, t₀) ∈ U`, there exist `δ > 0` and maps `σ, e₁, e₂, e₃ : ℝ × ℝ → ℝ³` realizing
`(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)` on `Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (t₀ - δ) (t₀ + δ) ⊆ U`. -/
theorem exists_realizesSurfaceFrameOn_of_isSurfaceFrameFormsOn
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (hω₁ : ContDiffOn ℝ 1 ω₁ U) (hω₂ : ContDiffOn ℝ 1 ω₂ U)
    (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ U) (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ U)
    (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ U)
    (hcof : IsCoframeOn U ω₁ ω₂) (hsurf : IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) :
    ∃ δ > 0, ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³,
      Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ) ⊆ U ∧
        RealizesSurfaceFrameOn (Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ))
          σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp₀)
  let x₀ := p₀.1; let t₀ := p₀.2; let δ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  let Ix := Ioo (x₀ - δ) (x₀ + δ); let It := Ioo (t₀ - δ) (t₀ + δ); let W := Ix ×ˢ It
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hx₀_mem : x₀ ∈ Ix := ⟨by linarith, by linarith⟩
  have ht₀_mem : t₀ ∈ It := ⟨by linarith, by linarith⟩
  have hbox_U : Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ U := fun q ⟨hqx, hqt⟩ ↦
    hr_ball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |q.1 - x₀| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hqx.2], by linarith [hqx.1]⟩
      have h2 : |q.2 - t₀| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hqt.2], by linarith [hqt.1]⟩
      exact lt_of_le_of_lt (max_le h1 h2) (half_lt_self hr_pos))
  have hW_U : W ⊆ U := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hbox_U
  obtain ⟨F, hF_cont, hF_fderiv, hFFt, hdetF⟩ :=
    exists_flat_specialOrthogonal_matrix hU hω₁₂ hω₁₃ hω₂₃ hsurf hδ hbox_U
  let rowCLM (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ³ :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ Fin 3 → ℝ) i)
  let e₁ : ℝ × ℝ → ℝ³ := fun q ↦ rowCLM 0 (F q)
  let e₂ : ℝ × ℝ → ℝ³ := fun q ↦ rowCLM 1 (F q)
  let e₃ : ℝ × ℝ → ℝ³ := fun q ↦ rowCLM 2 (F q)
  have hrow_eq (i : Fin 3) (M' : Matrix (Fin 3) (Fin 3) ℝ) : rowCLM i M' = toLp 2 (M' i) := rfl
  have hrow_c1 (i : Fin 3) : ContDiffOn ℝ 1 (fun q ↦ rowCLM i (F q)) W := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hW_open]
    refine ⟨fun q hq ↦ ((rowCLM i).hasFDerivAt.comp q (hF_fderiv q hq)).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    let L1 := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℝ³ (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let L2 := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℝ³ (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hA_cont := (contDiffOn_connMatrixDx hω₁₂ hω₁₃ hω₂₃).continuousOn.mono hW_U
    have hB_cont := (contDiffOn_connMatrixDy hω₁₂ hω₁₃ hω₂₃).continuousOn.mono hW_U
    refine ((L1.continuous.comp_continuousOn
      ((rowCLM i).continuous.comp_continuousOn (hA_cont.mul hF_cont))).add
      (L2.continuous.comp_continuousOn
        ((rowCLM i).continuous.comp_continuousOn (hB_cont.mul hF_cont)))).congr
      fun q hq ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hd_i := ((rowCLM i).hasFDerivAt.comp q (hF_fderiv q hq)).fderiv
    change fderiv ℝ (rowCLM i ∘ F) q v = _
    rw [hd_i, ContinuousLinearMap.comp_apply]
    simp [L1, L2, add_apply, map_add, map_smul]
  have he₁_c1 : ContDiffOn ℝ 1 e₁ W := hrow_c1 0
  have he₂_c1 : ContDiffOn ℝ 1 e₂ W := hrow_c1 1
  have he₃_c1 : ContDiffOn ℝ 1 e₃ W := hrow_c1 2
  have hfr_W : ∀ q ∈ W, IsRightHandedFrame3 (e₁ q) (e₂ q) (e₃ q) := fun q hq ↦
    isRightHandedFrame3_rows_of_orthogonal_det_one (hFFt q hq) (hdetF q hq)
  have hdf_e : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ e₁ q v = (ω₁₂ q (fun _ ↦ v)) • e₂ q + (ω₁₃ q (fun _ ↦ v)) • e₃ q ∧
      fderiv ℝ e₂ q v = -(ω₁₂ q (fun _ ↦ v)) • e₁ q + (ω₂₃ q (fun _ ↦ v)) • e₃ q := by
    intro q hq v
    have hd0 := ((rowCLM 0).hasFDerivAt.comp q (hF_fderiv q hq)).fderiv
    have hd1 := ((rowCLM 1).hasFDerivAt.comp q (hF_fderiv q hq)).fderiv
    refine ⟨?_, ?_⟩
    · change fderiv ℝ (rowCLM 0 ∘ F) q v = _
      rw [hd0, ContinuousLinearMap.comp_apply, hrow_eq]; ext k
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', e₂, e₃, hrow_eq, PiLp.add_apply, PiLp.smul_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        connMatrixDx, connMatrixDy, skewMatrix3, of_apply,
        apply_eq_coeffDx_mul_add_coeffDy_mul, smul_eq_mul]; ring
    · change fderiv ℝ (rowCLM 1 ∘ F) q v = _
      rw [hd1, ContinuousLinearMap.comp_apply, hrow_eq]; ext k
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', e₁, e₃, hrow_eq, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, connMatrixDx, connMatrixDy, skewMatrix3, of_apply,
        apply_eq_coeffDx_mul_add_coeffDy_mul, smul_eq_mul, neg_smul]; ring
  have hconn_W : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      ⟪fderiv ℝ e₁ q v, e₂ q⟫ = ω₁₂ q (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₁ q v, e₃ q⟫ = ω₁₃ q (fun _ ↦ v) ∧
      ⟪fderiv ℝ e₂ q v, e₃ q⟫ = ω₂₃ q (fun _ ↦ v) := fun q hq v ↦ by
    have hfr := hfr_W q hq; rcases hdf_e q hq v with ⟨hd1, hd2⟩; rw [hd1, hd2]
    simp [inner_add_left, real_inner_smul_left, hfr.norm_n, hfr.inner_b_n,
      hfr.inner_n_b, hfr.norm_b, hfr.inner_t_b]
  let Pσ : ℝ × ℝ → ℝ³ := fun q ↦ (coeffDx ω₁ q) • e₁ q + (coeffDx ω₂ q) • e₂ q
  let Qσ : ℝ × ℝ → ℝ³ := fun q ↦ (coeffDy ω₁ q) • e₁ q + (coeffDy ω₂ q) • e₂ q
  have hPσ_c1 : ContDiffOn ℝ 1 Pσ W :=
    (((contDiffOn_planeOneForm_iff.mp hω₁).1.mono hW_U).smul he₁_c1).add
      (((contDiffOn_planeOneForm_iff.mp hω₂).1.mono hW_U).smul he₂_c1)
  have hQσ_c1 : ContDiffOn ℝ 1 Qσ W :=
    (((contDiffOn_planeOneForm_iff.mp hω₁).2.mono hW_U).smul he₁_c1).add
      (((contDiffOn_planeOneForm_iff.mp hω₂).2.mono hW_U).smul he₂_c1)
  have hPQ_curl : ∀ q ∈ W, fderiv ℝ Pσ q (0, 1) = fderiv ℝ Qσ q (1, 0) := by
    intro q hq
    have hnhds := hW_open.mem_nhds hq; have hqU := hW_U hq; have hnhdsU := hU.mem_nhds hqU
    have hx1 := ((contDiffOn_planeOneForm_iff.mp hω₁).1.differentiableOn one_ne_zero q hqU
      |>.differentiableAt hnhdsU)
    have hy1 := ((contDiffOn_planeOneForm_iff.mp hω₁).2.differentiableOn one_ne_zero q hqU
      |>.differentiableAt hnhdsU)
    have hx2 := ((contDiffOn_planeOneForm_iff.mp hω₂).1.differentiableOn one_ne_zero q hqU
      |>.differentiableAt hnhdsU)
    have hy2 := ((contDiffOn_planeOneForm_iff.mp hω₂).2.differentiableOn one_ne_zero q hqU
      |>.differentiableAt hnhdsU)
    have he1d := (he₁_c1.differentiableOn one_ne_zero q hq).differentiableAt hnhds
    have he2d := (he₂_c1.differentiableOn one_ne_zero q hq).differentiableAt hnhds
    change fderiv ℝ Pσ q (0, 1) = fderiv ℝ Qσ q (1, 0)
    rw [((hx1.hasFDerivAt.fun_smul he1d.hasFDerivAt).fun_add
      (hx2.hasFDerivAt.fun_smul he2d.hasFDerivAt)).fderiv,
      ((hy1.hasFDerivAt.fun_smul he1d.hasFDerivAt).fun_add
      (hy2.hasFDerivAt.fun_smul he2d.hasFDerivAt)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rcases hdf_e q hq (0, 1) with ⟨he1_01, he2_01⟩; rcases hdf_e q hq (1, 0) with ⟨he1_10, he2_10⟩
    rw [he1_01, he2_01, he1_10, he2_10]
    have hdω₁ := (hω₁.differentiableOn one_ne_zero q hqU).differentiableAt hnhdsU
    have hdω₂ := (hω₂.differentiableOn one_ne_zero q hqU).differentiableAt hnhdsU
    rcases hsurf q hqU with ⟨hs1, hs2, hs3, _, _, _⟩
    have hc_e1 : fderiv ℝ (coeffDy ω₁) q (1, 0) - fderiv ℝ (coeffDx ω₁) q (0, 1) =
        -(coeffDx ω₂ q * coeffDy ω₁₂ q - coeffDy ω₂ q * coeffDx ω₁₂ q) := by
      have h := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) hs1
      rwa [TauCeti.extDeriv_apply_pair_of_differentiableAt hdω₁ (1, 0) (0, 1),
        wedge_neg_right, _root_.neg_apply, wedge_apply_std_basis] at h
    have hc_e2 : fderiv ℝ (coeffDy ω₂) q (1, 0) - fderiv ℝ (coeffDx ω₂) q (0, 1) =
        coeffDx ω₁ q * coeffDy ω₁₂ q - coeffDy ω₁ q * coeffDx ω₁₂ q := by
      have h := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) hs2
      rwa [TauCeti.extDeriv_apply_pair_of_differentiableAt hdω₂ (1, 0) (0, 1),
        wedge_apply_std_basis] at h
    have hc_e3 : (coeffDx ω₁ q * coeffDy ω₁₃ q - coeffDy ω₁ q * coeffDx ω₁₃ q) +
        (coeffDx ω₂ q * coeffDy ω₂₃ q - coeffDy ω₂ q * coeffDx ω₂₃ q) = 0 := by
      have h := congrArg (fun η : Λ² ↦ η ![(1, 0), (0, 1)]) hs3
      rwa [_root_.add_apply, wedge_apply_std_basis, wedge_apply_std_basis] at h
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← coeffDx_def, ← coeffDy_def]
    have hk1 := congrArg (fun c : ℝ ↦ c * (e₁ q).ofLp k) hc_e1
    have hk2 := congrArg (fun c : ℝ ↦ c * (e₂ q).ofLp k) hc_e2
    have hk3 := congrArg (fun c : ℝ ↦ c * (e₃ q).ofLp k) hc_e3
    dsimp only at hk1 hk2 hk3; linarith
  let σ : ℝ × ℝ → ℝ³ := fun q ↦ (∫ s in t₀..q.2, Qσ (x₀, s)) + (∫ y in x₀..q.1, Pσ (y, q.2))
  have hσ_dx : ∀ q ∈ W, HasDerivAt (fun x ↦ σ (x, q.2)) (Pσ q) q.1 := fun q ⟨hqx, hqt⟩ ↦ by
    have hcont : ContinuousOn (fun y ↦ Pσ (y, q.2)) Ix :=
      hPσ_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, hqt⟩
    simpa only [zero_add] using (hasDerivAt_const q.1 (∫ s in t₀..q.2, Qσ (x₀, s))).fun_add
      (hasDerivAt_intervalIntegral_of_continuousOn_Ioo hcont hx₀_mem hqx)
  have hσ_dt : ∀ q ∈ W, HasDerivAt (fun t ↦ σ (q.1, t)) (Qσ q) q.2 := by
    intro q ⟨hqx, hqt⟩
    have hQ_cont : ContinuousOn (fun s ↦ Qσ (x₀, s)) It :=
      hQσ_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hx₀_mem, hs⟩
    have hd1 := hasDerivAt_intervalIntegral_of_continuousOn_Ioo hQ_cont ht₀_mem hqt
    let swapCLE := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    let Gswap : ℝ × ℝ → ℝ³ := Pσ ∘ swapCLE
    have hGswap_c1 : ContDiffOn ℝ 1 Gswap (It ×ˢ Ix) :=
      hPσ_c1.comp swapCLE.contDiff.contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have huIcc_Ix : uIcc x₀ q.1 ⊆ Ix := (convex_Ioo _ _).ordConnected.uIcc_subset hx₀_mem hqx
    have hsub_seg : {q.2} ×ˢ uIcc x₀ q.1 ⊆ It ×ˢ Ix := fun p hp ↦
      ⟨(mem_singleton_iff.mp hp.1) ▸ hqt, huIcc_Ix hp.2⟩
    have hd2_pair := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
      (isOpen_Ioo.prod isOpen_Ioo) hGswap_c1 hsub_seg
    have hd2_int_eq : (∫ y in x₀..q.1, fderiv ℝ Gswap (q.2, y) (1, 0)) = Qσ q - Qσ (x₀, q.2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ Qσ (z, q.2))
        (fun y hy ↦ ?_) hd2_pair.1
      have hyW : (y, q.2) ∈ W := ⟨huIcc_Ix hy, hqt⟩
      have hP_d := (hPσ_c1.differentiableOn one_ne_zero _ hyW).differentiableAt
        (hW_open.mem_nhds hyW)
      have hQ_d := (hQσ_c1.differentiableOn one_ne_zero _ hyW).differentiableAt
        (hW_open.mem_nhds hyW)
      have hc : HasFDerivAt Gswap
          ((fderiv ℝ Pσ (y, q.2)).comp swapCLE.toContinuousLinearMap) (q.2, y) :=
        HasFDerivAt.comp (q.2, y) hP_d.hasFDerivAt swapCLE.hasFDerivAt
      rw [hc.fderiv]; change HasDerivAt _ (fderiv ℝ Pσ (y, q.2) (0, 1)) y
      rw [hPQ_curl (y, q.2) hyW]
      exact TauCeti.hasDerivAt_slice_left (s := y) (b := q.2) hQ_d
    exact (hd1.fun_add (hd2_int_eq ▸ hd2_pair.2)).congr_deriv (add_sub_cancel _ _)
  have hσ_fderiv : ∀ q ∈ W, HasFDerivAt σ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pσ q) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Qσ q)) q := fun q hq ↦
    hasFDerivAt_of_partial_derivs hW_open hσ_dx hσ_dt hq
      (hPσ_c1.continuousOn.continuousAt (hW_open.mem_nhds hq))
  have hd_uv : ∀ q ∈ W, ∀ v : ℝ × ℝ,
      fderiv ℝ σ q v = (ω₁ q (fun _ ↦ v)) • e₁ q + (ω₂ q (fun _ ↦ v)) • e₂ q := fun q hq v ↦ by
    rw [(hσ_fderiv q hq).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, Pσ, Qσ,
      apply_eq_coeffDx_mul_add_coeffDy_mul]; module
  have hσ_c2 : ContDiffOn ℝ 2 σ W := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hW_open]
    refine ⟨fun q hq ↦ (hσ_fderiv q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    let L1 := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℝ³ (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let L2 := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) ℝ³ (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact ((L1.contDiff.comp_contDiffOn hPσ_c1).add
      (L2.contDiff.comp_contDiffOn hQσ_c1)).congr fun q hq ↦
        ContinuousLinearMap.ext fun v ↦ by rw [(hσ_fderiv q hq).fderiv]; rfl
  refine ⟨δ, hδ, σ, e₁, e₂, e₃, hW_U, hσ_c2, he₁_c1, he₂_c1, he₃_c1, ?_, hfr_W, hd_uv, hconn_W⟩
  intro q hq u v huv
  have hsub : fderiv ℝ σ q (u - v) = 0 := by rw [map_sub, huv, sub_self]
  rw [hd_uv q hq (u - v)] at hsub
  have hfr := hfr_W q hq
  have hc1 : ω₁ q (fun _ ↦ u - v) = 0 := by
    have h0 := congrArg (inner ℝ (e₁ q)) hsub
    rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hfr.inner_t_t, hfr.inner_t_n] at h0; linarith
  have hc2 : ω₂ q (fun _ ↦ u - v) = 0 := by
    have h0 := congrArg (inner ℝ (e₂ q)) hsub
    rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hfr.inner_n_t, hfr.inner_n_n] at h0; linarith
  by_contra hne
  have hpos := (coframeFirstFundForm_pos_iff_wedge_ne_zero ω₁ ω₂ q).mpr
    (hcof q (hW_U hq)) (u - v) (sub_ne_zero.mpr hne)
  simp [coframeFirstFundForm_apply, hc1, hc2] at hpos

end Existence

/-! ### Euclidean rigid-motion invariance, uniqueness, and unified Bonnet theorem -/

section RigidMotionUniqueness

/-- **Rigid-motion invariance.** Composing a surface frame realization `(σ, e₁, e₂, e₃)` with any
cross-product-preserving linear isometry `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³` and translation `c : ℝ³` yields a
realization of the same one-forms. -/
theorem RealizesSurfaceFrameOn.comp_rigidMotion {W : Set (ℝ × ℝ)}
    {σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hcross : ∀ u v : ℝ³, R (cross3 u v) = cross3 (R u) (R v)) (c : ℝ³) :
    RealizesSurfaceFrameOn W (fun p ↦ R (σ p) + c) (R ∘ e₁) (R ∘ e₂) (R ∘ e₃)
      ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ := by
  rcases h with ⟨hσ, he₁, he₂, he₃, hinj, hfr, hdσ, hconn⟩
  have hfderiv_R (g : ℝ × ℝ → ℝ³) (p v : ℝ × ℝ) :
      fderiv ℝ (R ∘ g) p v = R (fderiv ℝ g p v) := by
    rw [show R ∘ g = ⇑R.toContinuousLinearEquiv ∘ g from rfl,
      R.toContinuousLinearEquiv.comp_fderiv]; rfl
  have hfderiv_aff (p v : ℝ × ℝ) :
      fderiv ℝ (fun q ↦ R (σ q) + c) p v = R (fderiv ℝ σ p v) := by
    rw [fderiv_add_const]; exact hfderiv_R σ p v
  refine ⟨(R.contDiff.comp_contDiffOn hσ).add contDiffOn_const,
    R.contDiff.comp_contDiffOn he₁, R.contDiff.comp_contDiffOn he₂, R.contDiff.comp_contDiffOn he₃,
    fun p hp u v huv ↦ hinj p hp (R.injective (by rw [← hfderiv_aff, ← hfderiv_aff, huv])),
    fun p hp ↦ ?_, fun p hp v ↦ ?_, fun p hp v ↦ ?_⟩
  · have hp_fr := hfr p hp
    exact (isRightHandedFrame3_iff _ _ _).mpr ⟨by simp [hp_fr.norm_t], by simp [hp_fr.norm_n],
      by simp [hp_fr.inner_t_n],
      by dsimp only [Function.comp_apply]; rw [← hp_fr.cross3_t_n, hcross]⟩
  · rw [hfderiv_aff, hdσ p hp v, map_add, map_smul, map_smul]; rfl
  · rcases hconn p hp v with ⟨h12, h13, h23⟩
    simp only [Function.comp_apply, hfderiv_R, R.inner_map_map, h12, h13, h23, and_self]

private def frameTransitionLM (t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun v := ⟪t₁, v⟫ • t₂ + ⟪n₁, v⟫ • n₂ + ⟪b₁, v⟫ • b₂
  map_add' _ _ := by simp only [inner_add_right]; module
  map_smul' _ _ := by simp only [real_inner_smul_right, RingHom.id_apply]; module

private def frameTransitionLIE {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toLinearEquiv :=
    { frameTransitionLM t₁ n₁ b₁ t₂ n₂ b₂ with
      invFun := frameTransitionLM t₂ n₂ b₂ t₁ n₁ b₁
      left_inv := fun v ↦ by
        simp only [AddHom.toFun_eq_coe, frameTransitionLM, LinearMap.coe_mk, AddHom.coe_mk,
          inner_add_right, real_inner_smul_right, hf₂.inner_t_t, hf₂.inner_n_n, hf₂.inner_b_b,
          hf₂.inner_t_n, hf₂.inner_n_t, hf₂.inner_t_b, hf₂.inner_b_t, hf₂.inner_n_b,
          hf₂.inner_b_n, mul_one, mul_zero, add_zero, zero_add]
        exact (hf₁.eq_inner_smul_add v).symm
      right_inv := fun w ↦ by
        simp only [AddHom.toFun_eq_coe, frameTransitionLM, LinearMap.coe_mk, AddHom.coe_mk,
          inner_add_right, real_inner_smul_right, hf₁.inner_t_t, hf₁.inner_n_n, hf₁.inner_b_b,
          hf₁.inner_t_n, hf₁.inner_n_t, hf₁.inner_t_b, hf₁.inner_b_t, hf₁.inner_n_b,
          hf₁.inner_b_n, mul_one, mul_zero, add_zero, zero_add]
        exact (hf₂.eq_inner_smul_add w).symm }
  norm_map' v := by
    change ‖frameTransitionLM t₁ n₁ b₁ t₂ n₂ b₂ v‖ = ‖v‖
    have hsq : ‖frameTransitionLM t₁ n₁ b₁ t₂ n₂ b₂ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      conv_rhs => rw [hf₁.eq_inner_smul_add v]
      simp only [frameTransitionLM, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, hf₁.inner_t_t,
        hf₁.inner_n_n, hf₁.inner_b_b, hf₁.inner_t_n, hf₁.inner_n_t, hf₁.inner_t_b,
        hf₁.inner_b_t, hf₁.inner_n_b, hf₁.inner_b_n, hf₂.inner_t_t, hf₂.inner_n_n,
        hf₂.inner_b_b, hf₂.inner_t_n, hf₂.inner_n_t, hf₂.inner_t_b, hf₂.inner_b_t,
        hf₂.inner_n_b, hf₂.inner_b_n]
    nlinarith [norm_nonneg (frameTransitionLM t₁ n₁ b₁ t₂ n₂ b₂ v), norm_nonneg v]

private lemma frameTransitionLIE_frames {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) :
    frameTransitionLIE hf₁ hf₂ t₁ = t₂ ∧
      frameTransitionLIE hf₁ hf₂ n₁ = n₂ ∧ frameTransitionLIE hf₁ hf₂ b₁ = b₂ := by
  have happ (v : ℝ³) : frameTransitionLIE hf₁ hf₂ v =
      ⟪t₁, v⟫ • t₂ + ⟪n₁, v⟫ • n₂ + ⟪b₁, v⟫ • b₂ := rfl
  exact ⟨by simp [happ, hf₁.norm_t, hf₁.inner_n_t, hf₁.inner_b_t],
    by simp [happ, hf₁.inner_t_n, hf₁.norm_n, hf₁.inner_b_n],
    by simp [happ, hf₁.inner_t_b, hf₁.inner_n_b, hf₁.norm_b]⟩

private lemma frameTransitionLIE_cross3 {t₁ n₁ b₁ t₂ n₂ b₂ : ℝ³}
    (hf₁ : IsRightHandedFrame3 t₁ n₁ b₁) (hf₂ : IsRightHandedFrame3 t₂ n₂ b₂) (u v : ℝ³) :
    frameTransitionLIE hf₁ hf₂ (cross3 u v) =
      cross3 (frameTransitionLIE hf₁ hf₂ u) (frameTransitionLIE hf₁ hf₂ v) := by
  rcases frameTransitionLIE_frames hf₁ hf₂ with ⟨ht, hn, hb⟩
  conv_lhs => rw [hf₁.eq_inner_smul_add u, hf₁.eq_inner_smul_add v]
  conv_rhs => rw [hf₁.eq_inner_smul_add u, hf₁.eq_inner_smul_add v]
  simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
    hf₁.cross3_t_n, hf₁.cross3_n_t, hf₁.cross3_n_b, hf₁.cross3_b_n, hf₁.cross3_b_t,
    hf₁.cross3_t_b, map_add, map_smul, map_neg, ht, hn, hb, hf₂.cross3_t_n, hf₂.cross3_n_t,
    hf₂.cross3_n_b, hf₂.cross3_b_n, hf₂.cross3_b_t, hf₂.cross3_t_b, smul_neg, smul_zero,
    zero_add, add_zero]

private lemma det_eq_one_of_cross3_preserving (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hcross : ∀ u v : ℝ³, R (cross3 u v) = cross3 (R u) (R v)) :
    LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 := by
  let std := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis; rw [← LinearMap.det_toMatrix std]
  let M := LinearMap.toMatrix std std (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³)
  have hcol (j : Fin 3) : toLp 2 (Mᵀ j) = R (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
    ext i; simp [M, Matrix.transpose_apply, LinearMap.toMatrix_apply, std,
      EuclideanSpace.basisFun_apply]
  rw [← Matrix.det_transpose, det_eq_tripleProduct3_rows, hcol 0, hcol 1, hcol 2,
    tripleProduct3_def, ← hcross, R.inner_map_map, ← tripleProduct3_def]
  exact isRightHandedFrame3_basisFun.tripleProduct3_eq_one

/-- **Uniqueness up to orientation-preserving Euclidean rigid motion.** On any connected open set
`W ⊆ ℝ × ℝ`, if `(σ, e₁, e₂, e₃)` and `(σ', e₁', e₂', e₃')` both realize
`(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)`, then there exist a linear isometry `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³` with `det R = 1`
(`R (u × v) = R u × R v`) and a translation vector `c : ℝ³` such that `σ' p = R (σ p) + c` and
`eᵢ' p = R (eᵢ p)` for all `p ∈ W`. -/
theorem exists_rigidMotion_of_realizesSurfaceFrameOn {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hconn : IsConnected W)
    {σ e₁ e₂ e₃ σ' e₁' e₂' e₃' : ℝ × ℝ → ℝ³} {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (h : RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃)
    (h' : RealizesSurfaceFrameOn W σ' e₁' e₂' e₃' ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) :
    ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
      LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
      (∀ u v : ℝ³, R (cross3 u v) = cross3 (R u) (R v)) ∧
      ∀ p ∈ W, σ' p = R (σ p) + c ∧
        e₁' p = R (e₁ p) ∧ e₂' p = R (e₂ p) ∧ e₃' p = R (e₃ p) := by
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  let R := frameTransitionLIE (h.2.2.2.2.2.1 p₀ hp₀) (h'.2.2.2.2.2.1 p₀ hp₀)
  have hR_cross := frameTransitionLIE_cross3 (h.2.2.2.2.2.1 p₀ hp₀) (h'.2.2.2.2.2.1 p₀ hp₀)
  have hR_det := det_eq_one_of_cross3_preserving R hR_cross
  rcases frameTransitionLIE_frames (h.2.2.2.2.2.1 p₀ hp₀) (h'.2.2.2.2.2.1 p₀ hp₀) with
    ⟨hR1, hR2, hR3⟩
  let c : ℝ³ := σ' p₀ - R (σ p₀); have hR_real := h.comp_rigidMotion R hR_cross c
  let δ₁ := fun q ↦ e₁' q - R (e₁ q); let δ₂ := fun q ↦ e₂' q - R (e₂ q)
  let δ₃ := fun q ↦ e₃' q - R (e₃ q)
  let Φ : ℝ × ℝ → ℝ := fun q ↦ ⟪δ₁ q, δ₁ q⟫ + ⟪δ₂ q, δ₂ q⟫ + ⟪δ₃ q, δ₃ q⟫
  have hΦ_diff : ∀ q ∈ W, HasFDerivAt Φ (0 : (ℝ × ℝ) →L[ℝ] ℝ) q := by
    intro q hq; have hnhds := hW.mem_nhds hq
    have hd_sub {g g' : ℝ × ℝ → ℝ³} (hg' : ContDiffOn ℝ 1 g' W) (hg : ContDiffOn ℝ 1 g W) :=
      ((hg'.differentiableOn one_ne_zero q hq).differentiableAt hnhds).hasFDerivAt.sub
        ((hg.differentiableOn one_ne_zero q hq).differentiableAt hnhds).hasFDerivAt
    refine (((hd_sub h'.2.1 hR_real.2.1).inner ℝ (hd_sub h'.2.1 hR_real.2.1)).add
      ((hd_sub h'.2.2.1 hR_real.2.2.1).inner ℝ (hd_sub h'.2.2.1 hR_real.2.2.1)) |>.add
      ((hd_sub h'.2.2.2.1 hR_real.2.2.2.1).inner ℝ (hd_sub h'.2.2.2.1 hR_real.2.2.2.1)))
      |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rcases h'.fderiv_frame hW hq v with ⟨hf1', hf2', hf3'⟩
    rcases hR_real.fderiv_frame hW hq v with ⟨hf1R, hf2R, hf3R⟩
    simp only [add_apply, zero_apply]
    change (⟪δ₁ q, fderiv ℝ e₁' q v - fderiv ℝ (R ∘ e₁) q v⟫ +
        ⟪fderiv ℝ e₁' q v - fderiv ℝ (R ∘ e₁) q v, δ₁ q⟫) +
      (⟪δ₂ q, fderiv ℝ e₂' q v - fderiv ℝ (R ∘ e₂) q v⟫ +
        ⟪fderiv ℝ e₂' q v - fderiv ℝ (R ∘ e₂) q v, δ₂ q⟫) +
      (⟪δ₃ q, fderiv ℝ e₃' q v - fderiv ℝ (R ∘ e₃) q v⟫ +
        ⟪fderiv ℝ e₃' q v - fderiv ℝ (R ∘ e₃) q v, δ₃ q⟫) = 0
    rw [hf1', hf2', hf3', hf1R, hf2R, hf3R]
    have hd1_sub : ((ω₁₂ q (fun _ ↦ v)) • e₂' q + (ω₁₃ q (fun _ ↦ v)) • e₃' q) -
        ((ω₁₂ q (fun _ ↦ v)) • (R ∘ e₂) q + (ω₁₃ q (fun _ ↦ v)) • (R ∘ e₃) q) =
        (ω₁₂ q (fun _ ↦ v)) • δ₂ q + (ω₁₃ q (fun _ ↦ v)) • δ₃ q := by
      simp only [Function.comp_apply, δ₂, δ₃]; module
    have hd2_sub : (-(ω₁₂ q (fun _ ↦ v)) • e₁' q + (ω₂₃ q (fun _ ↦ v)) • e₃' q) -
        (-(ω₁₂ q (fun _ ↦ v)) • (R ∘ e₁) q + (ω₂₃ q (fun _ ↦ v)) • (R ∘ e₃) q) =
        -(ω₁₂ q (fun _ ↦ v)) • δ₁ q + (ω₂₃ q (fun _ ↦ v)) • δ₃ q := by
      simp only [Function.comp_apply, δ₁, δ₃]; module
    have hd3_sub : (-(ω₁₃ q (fun _ ↦ v)) • e₁' q - (ω₂₃ q (fun _ ↦ v)) • e₂' q) -
        (-(ω₁₃ q (fun _ ↦ v)) • (R ∘ e₁) q - (ω₂₃ q (fun _ ↦ v)) • (R ∘ e₂) q) =
        -(ω₁₃ q (fun _ ↦ v)) • δ₁ q - (ω₂₃ q (fun _ ↦ v)) • δ₂ q := by
      simp only [Function.comp_apply, δ₁, δ₂]; module
    rw [hd1_sub, hd2_sub, hd3_sub]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (δ₂ q) (δ₁ q), real_inner_comm (δ₃ q) (δ₁ q),
      real_inner_comm (δ₃ q) (δ₂ q)]; ring
  have hΦ_zero : ∀ p ∈ W, Φ p = 0 := fun p hp ↦
    (hW.is_const_of_fderiv_eq_zero hconn.isPreconnected
      (fun q hq ↦ (hΦ_diff q hq).differentiableAt.differentiableWithinAt)
      (fun q hq ↦ (hΦ_diff q hq).fderiv) hp hp₀).trans
      (by simp [Φ, δ₁, δ₂, δ₃, R, hR1, hR2, hR3])
  have he_eq : ∀ p ∈ W, e₁' p = R (e₁ p) ∧ e₂' p = R (e₂ p) ∧ e₃' p = R (e₃ p) := by
    intro p hp; have h0 := hΦ_zero p hp; simp only [Φ, real_inner_self_eq_norm_sq] at h0
    have hs1 := sq_nonneg ‖δ₁ p‖; have hs2 := sq_nonneg ‖δ₂ p‖; have hs3 := sq_nonneg ‖δ₃ p‖
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))⟩
  let Ψ : ℝ × ℝ → ℝ³ := fun q ↦ σ' q - R (σ q)
  have hΨ_diff : ∀ q ∈ W, HasFDerivAt Ψ (0 : (ℝ × ℝ) →L[ℝ] ℝ³) q := by
    intro q hq; have hnhds := hW.mem_nhds hq
    have hσ'd := (h'.1.differentiableOn (by norm_num) q hq).differentiableAt hnhds
    have hσRd : DifferentiableAt ℝ (fun z ↦ R (σ z)) q :=
      R.differentiableAt.comp q ((h.1.differentiableOn (by norm_num) q hq).differentiableAt hnhds)
    refine (hσ'd.hasFDerivAt.sub hσRd.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    have hfR : fderiv ℝ (fun z ↦ R (σ z)) q v = R (fderiv ℝ σ q v) := by
      rw [show (fun z ↦ R (σ z)) = ⇑R.toContinuousLinearEquiv ∘ σ from rfl,
        R.toContinuousLinearEquiv.comp_fderiv]; rfl
    rcases he_eq q hq with ⟨he1, he2, _⟩
    simp only [sub_apply, zero_apply, hfR,
      h'.2.2.2.2.2.2.1 q hq v, h.2.2.2.2.2.2.1 q hq v, map_add, map_smul, he1, he2, sub_self]
  refine ⟨R, c, hR_det, hR_cross, fun p hp ↦ ⟨?_, he_eq p hp⟩⟩
  have hΨ_eq := hW.is_const_of_fderiv_eq_zero hconn.isPreconnected
    (fun q hq ↦ (hΨ_diff q hq).differentiableAt.differentiableWithinAt)
    (fun q hq ↦ (hΨ_diff q hq).fderiv) hp hp₀
  exact eq_add_of_sub_eq' hΨ_eq

/-- **Bonnet's Fundamental Local Surface Theorem.** Let `U ⊆ ℝ × ℝ` be open and let
`ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃` be `C¹` planar one-forms on `U`. Then `(ω₁, ω₂, ω₁₂, ω₁₃, ω₂₃)` admits a
local `C²` surface immersion and adapted right-handed frame realization around every point of `U`,
unique up to orientation-preserving Euclidean rigid motion on connected open neighborhoods, if and
only if `IsCoframeOn U ω₁ ω₂` and `IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃` hold. -/
theorem bonnet_local_surface_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹}
    (hω₁ : ContDiffOn ℝ 1 ω₁ U) (hω₂ : ContDiffOn ℝ 1 ω₂ U) (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ U)
    (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ U) (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ U) :
    ((∀ p₀ ∈ U, ∃ W ⊆ U, IsOpen W ∧ IsConnected W ∧ p₀ ∈ W ∧
        ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³,
          RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) ∧
      (∀ W ⊆ U, IsOpen W → IsConnected W →
        ∀ σ e₁ e₂ e₃ σ' e₁' e₂' e₃' : ℝ × ℝ → ℝ³,
          RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ →
          RealizesSurfaceFrameOn W σ' e₁' e₂' e₃' ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ →
          ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
            LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
            (∀ u v : ℝ³, R (cross3 u v) = cross3 (R u) (R v)) ∧
            ∀ p ∈ W, σ' p = R (σ p) + c ∧
              e₁' p = R (e₁ p) ∧ e₂' p = R (e₂ p) ∧ e₃' p = R (e₃ p))) ↔
      (IsCoframeOn U ω₁ ω₂ ∧ IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) := by
  refine ⟨fun ⟨hloc, _⟩ ↦ isCoframeOn_and_isSurfaceFrameFormsOn_of_locally_realizes
      hω₁₂ hω₁₃ hω₂₃ (fun p₀ hp₀ ↦ by
        obtain ⟨W, hWU, hWo, _, hpW, hreal⟩ := hloc p₀ hp₀; exact ⟨W, hWU, hWo, hpW, hreal⟩),
    fun ⟨hcof, hsurf⟩ ↦ ⟨fun p₀ hp₀ ↦ ?_, fun W _ hWo hWc _ _ _ _ _ _ _ _ h1 h2 ↦
      exists_rigidMotion_of_realizesSurfaceFrameOn hWo hWc h1 h2⟩⟩
  obtain ⟨δ, hδ, σ, e₁, e₂, e₃, hWU, hreal⟩ :=
    exists_realizesSurfaceFrameOn_of_isSurfaceFrameFormsOn hU hω₁ hω₂ hω₁₂ hω₁₃ hω₂₃
      hcof hsurf hp₀
  have hp₀_mem : p₀ ∈ Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ), hWU, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨p₀, hp₀_mem⟩, isPreconnected_Ioo.prod isPreconnected_Ioo⟩, hp₀_mem, σ, e₁, e₂, e₃, hreal⟩

end RigidMotionUniqueness

/-! ### Beltrami pseudospherical horocycle witness (`K = -1`) and Gauss-obstruction witness -/

section PseudosphericalWitnesses

/-- The open horocycle half-plane `{(x, t) ∈ ℝ × ℝ : 1 < t}` of the Poincaré upper half-plane. -/
def beltramiHorocycleSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 < p.2}

theorem isOpen_beltramiHorocycleSet : IsOpen beltramiHorocycleSet :=
  isOpen_lt continuous_const continuous_snd

theorem nonempty_beltramiHorocycleSet : beltramiHorocycleSet.Nonempty :=
  ⟨(0, 2), by simp [beltramiHorocycleSet]⟩

/-- First Beltrami horocycle coframe one-form `ω₁ = t⁻¹ dx`. -/
def beltramiOmega1 : Ω¹ := planeOneForm (fun p ↦ p.2⁻¹) (fun _ ↦ 0)

/-- Second Beltrami horocycle coframe one-form `ω₂ = t⁻¹ dt`. -/
def beltramiOmega2 : Ω¹ := planeOneForm (fun _ ↦ 0) (fun p ↦ p.2⁻¹)

/-- Beltrami Levi-Civita connection one-form `ω₁₂ = t⁻¹ dx`. -/
def beltramiOmega12 : Ω¹ := planeOneForm (fun p ↦ p.2⁻¹) (fun _ ↦ 0)

/-- First Beltrami extrinsic normal connection one-form `ω₁₃ = (√(t² - 1) / t) dx`. -/
def beltramiOmega13 : Ω¹ := planeOneForm (fun p ↦ Real.sqrt (p.2 ^ 2 - 1) / p.2) (fun _ ↦ 0)

/-- Second Beltrami extrinsic normal connection one-form `ω₂₃ = -(1 / (t √(t² - 1))) dt`. -/
def beltramiOmega23 : Ω¹ :=
  planeOneForm (fun _ ↦ 0) (fun p ↦ -(1 / (p.2 * Real.sqrt (p.2 ^ 2 - 1))))

private lemma contDiffOn_planeOneForm_mk {P Q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    ContDiffOn ℝ 1 (planeOneForm P Q) U :=
  contDiffOn_planeOneForm_iff.mpr
    ⟨hP.congr fun q _ ↦ coeffDx_planeOneForm P Q q,
     hQ.congr fun q _ ↦ coeffDy_planeOneForm P Q q⟩

private lemma contDiffOn_beltrami_forms :
    ContDiffOn ℝ 1 beltramiOmega1 beltramiHorocycleSet ∧
    ContDiffOn ℝ 1 beltramiOmega2 beltramiHorocycleSet ∧
    ContDiffOn ℝ 1 beltramiOmega12 beltramiHorocycleSet ∧
    ContDiffOn ℝ 1 beltramiOmega13 beltramiHorocycleSet ∧
    ContDiffOn ℝ 1 beltramiOmega23 beltramiHorocycleSet := by
  have ht_ne : ∀ p ∈ beltramiHorocycleSet, p.2 ≠ 0 := fun p (hp : 1 < p.2) ↦ by linarith
  have hsq_ne : ∀ p ∈ beltramiHorocycleSet, p.2 ^ 2 - 1 ≠ 0 := fun p (hp : 1 < p.2) ↦ by nlinarith
  have hsqrt_ne : ∀ p ∈ beltramiHorocycleSet, p.2 * Real.sqrt (p.2 ^ 2 - 1) ≠ 0 :=
    fun p (hp : 1 < p.2) ↦ mul_ne_zero (ht_ne p hp) (ne_of_gt (Real.sqrt_pos_of_pos (by nlinarith)))
  have hinv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2⁻¹) beltramiHorocycleSet :=
    contDiff_snd.contDiffOn.inv ht_ne
  have hsqrt : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 - 1)) beltramiHorocycleSet :=
    ((contDiff_snd.pow 2).sub contDiff_const).contDiffOn.sqrt hsq_ne
  exact ⟨contDiffOn_planeOneForm_mk hinv contDiffOn_const,
    contDiffOn_planeOneForm_mk contDiffOn_const hinv,
    contDiffOn_planeOneForm_mk hinv contDiffOn_const,
    contDiffOn_planeOneForm_mk (hsqrt.div contDiff_snd.contDiffOn ht_ne) contDiffOn_const,
    contDiffOn_planeOneForm_mk contDiffOn_const
      (contDiffOn_const.div (contDiff_snd.contDiffOn.mul hsqrt) hsqrt_ne).neg⟩

/-- `(beltramiOmega1, beltramiOmega2)` is a nonvanishing coframe on `beltramiHorocycleSet`. -/
theorem isCoframeOn_beltrami :
    IsCoframeOn beltramiHorocycleSet beltramiOmega1 beltramiOmega2 := fun p (h1 : 1 < p.2) ↦ by
  rw [wedge_ne_zero_iff_det_ne_zero]
  simp only [beltramiOmega1, beltramiOmega2, coeffDx_planeOneForm, coeffDy_planeOneForm,
    mul_zero, sub_zero]
  exact mul_ne_zero (inv_ne_zero (by linarith)) (inv_ne_zero (by linarith))

private lemma extDeriv_inv_snd_dx {p : ℝ × ℝ} (ht : p.2 ≠ 0) :
    extDeriv (planeOneForm (fun q : ℝ × ℝ ↦ q.2⁻¹) (fun _ ↦ 0)) p =
      (p.2⁻¹ ^ 2) • ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  have hP : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2⁻¹) p := differentiableAt_snd.inv ht
  rw [extDeriv_planeOneForm_of_differentiableAt hP (differentiableAt_const (0 : ℝ)),
    deriv_const, (hasDerivAt_inv ht).deriv]
  congr 1; field_simp [ht]; ring

/-- `(beltramiOmega1, beltramiOmega2, beltramiOmega12)` is a pseudospherical triad (`K = -1`) on
`beltramiHorocycleSet` (hence its `𝔰𝔩(2, ℝ)` matrix satisfies `dΩ = Ω ∧ Ω`). -/
theorem isPseudosphericalTriadOn_beltrami :
    IsPseudosphericalTriadOn beltramiHorocycleSet
      beltramiOmega1 beltramiOmega2 beltramiOmega12 := fun p (hp : 1 < p.2) ↦ by
  have ht : p.2 ≠ 0 := by linarith
  have hd1 : extDeriv beltramiOmega1 p =
      (p.2⁻¹ ^ 2) • ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := extDeriv_inv_snd_dx ht
  have hd2 : extDeriv beltramiOmega2 p = 0 := by
    have hQ : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2⁻¹) p := differentiableAt_snd.inv ht
    rw [beltramiOmega2, extDeriv_planeOneForm_of_differentiableAt
      (differentiableAt_const (0 : ℝ)) hQ]; simp
  refine ⟨by rw [hd1, wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega12 beltramiOmega2 p]
             simp [beltramiOmega12, beltramiOmega2, sq],
    by rw [hd2, show beltramiOmega12 = beltramiOmega1 from rfl,
         ContinuousAlternatingMap.wedge_self_of_odd (by decide)],
    by rw [show beltramiOmega12 = beltramiOmega1 from rfl, hd1,
         wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega1 beltramiOmega2 p]
       simp [beltramiOmega1, beltramiOmega2, sq]⟩

/-- **Positive compatibility witness (`K = -1`).** Beltrami's five horocycle one-forms satisfy all
six extrinsic Cartan surface structure equations on `beltramiHorocycleSet`. -/
theorem isSurfaceFrameFormsOn_beltrami :
    IsSurfaceFrameFormsOn beltramiHorocycleSet
      beltramiOmega1 beltramiOmega2 beltramiOmega12 beltramiOmega13 beltramiOmega23 := by
  intro p (h1 : 1 < p.2)
  have ht : p.2 ≠ 0 := by linarith
  have hsq_pos : 0 < p.2 ^ 2 - 1 := by nlinarith
  have hsqrt_ne : Real.sqrt (p.2 ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hsq_pos)
  rcases isPseudosphericalTriadOn_beltrami p h1 with ⟨hp1, hp2, hp3⟩
  refine ⟨by rwa [wedge_neg_right_eq_wedge_comm], hp2, ?_, ?_, ?_, ?_⟩
  · rw [wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega1 beltramiOmega13 p,
      wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega2 beltramiOmega23 p]
    simp [beltramiOmega1, beltramiOmega2, beltramiOmega13, beltramiOmega23]
  · rw [hp3, wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega1 beltramiOmega2 p,
      wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega13 beltramiOmega23 p, ← neg_smul]
    congr 1; simp only [beltramiOmega1, beltramiOmega2, beltramiOmega13, beltramiOmega23,
      coeffDx_planeOneForm, coeffDy_planeOneForm, mul_zero, sub_zero]; field_simp [ht, hsqrt_ne]
  · have hdy_sq : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * p.2) p.2 := by
      simpa using (hasDerivAt_pow 2 p.2).sub_const (1 : ℝ)
    have hdy_div : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 - 1) / y)
        (((2 * p.2) / (2 * Real.sqrt (p.2 ^ 2 - 1)) * p.2 - Real.sqrt (p.2 ^ 2 - 1) * 1) /
          p.2 ^ 2) p.2 := (hdy_sq.sqrt (ne_of_gt hsq_pos)).div (hasDerivAt_id p.2) ht
    have hP13 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.sqrt (q.2 ^ 2 - 1) / q.2) p := by
      simpa [Function.comp_def] using hdy_div.differentiableAt.comp p differentiableAt_snd
    rw [beltramiOmega13, extDeriv_planeOneForm_of_differentiableAt hP13
      (differentiableAt_const (0 : ℝ)),
      wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega12 beltramiOmega23 p,
      deriv_const]
    dsimp only; rw [hdy_div.deriv]
    simp only [beltramiOmega12, beltramiOmega23, coeffDx_planeOneForm, coeffDy_planeOneForm,
      zero_mul, sub_zero]; congr 1
    have hsq_eq : Real.sqrt (p.2 ^ 2 - 1) ^ 2 = p.2 ^ 2 - 1 := Real.sq_sqrt hsq_pos.le
    field_simp [ht, hsqrt_ne]; rw [hsq_eq]; ring
  · have hd23 := (contDiffOn_beltrami_forms.2.2.2.2.differentiableOn one_ne_zero p h1
      |>.differentiableAt (isOpen_beltramiHorocycleSet.mem_nhds h1))
    rw [extDeriv_eq_smul_realPlaneDx_wedge_realPlaneDy hd23,
      wedge_neg_left, wedge_eq_smul_realPlaneDx_wedge_realPlaneDy beltramiOmega12 beltramiOmega13 p]
    simp [beltramiOmega12, beltramiOmega13, beltramiOmega23]

/-- **Local pseudospherical surface existence (`K = -1`).** Every point `p₀` of
`beltramiHorocycleSet` admits a `C²` surface immersion `σ` on an open rectangle `W ⊆
beltramiHorocycleSet` around `p₀` realizing the Beltrami horocycle coframe with Gaussian curvature
identically `-1`. -/
theorem exists_pseudospherical_surface_beltrami {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ beltramiHorocycleSet) :
    ∃ δ > 0, ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³,
      let W := Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ)
      W ⊆ beltramiHorocycleSet ∧
      RealizesSurfaceFrameOn W σ e₁ e₂ e₃
        beltramiOmega1 beltramiOmega2 beltramiOmega12 beltramiOmega13 beltramiOmega23 ∧
      ∀ p ∈ W, ParametricSurface.gaussCurvature (σ ∘ planeEquivEuclidean.symm)
        (planeEquivEuclidean p) = -1 := by
  rcases contDiffOn_beltrami_forms with ⟨hc1, hc2, hc12, hc13, hc23⟩
  obtain ⟨δ, hδ, σ, e₁, e₂, e₃, hWU, hreal⟩ :=
    exists_realizesSurfaceFrameOn_of_isSurfaceFrameFormsOn isOpen_beltramiHorocycleSet
      hc1 hc2 hc12 hc13 hc23 isCoframeOn_beltrami isSurfaceFrameFormsOn_beltrami hp₀
  refine ⟨δ, hδ, σ, e₁, e₂, e₃, hWU, hreal, fun p hp ↦ ?_⟩
  have hW_open : IsOpen (Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hnhds := hW_open.mem_nhds hp; have hpU := hWU hp
  have hnhdsU := isOpen_beltramiHorocycleSet.mem_nhds hpU
  exact gaussCurvature_eq_of_adaptedFrame hW_open (K := fun _ ↦ -1) hp hreal.1
    ((hreal.2.1.differentiableOn one_ne_zero p hp).differentiableAt hnhds)
    ((hreal.2.2.1.differentiableOn one_ne_zero p hp).differentiableAt hnhds)
    ((hc1.differentiableOn one_ne_zero p hpU).differentiableAt hnhdsU)
    ((hc2.differentiableOn one_ne_zero p hpU).differentiableAt hnhdsU)
    (hreal.2.2.2.2.2.1 p hp) (fun q hq ↦ hreal.2.2.2.2.2.2.1 q hq)
    (fun v ↦ ⟨(hreal.2.2.2.2.2.2.2 p hp v).2.1, (hreal.2.2.2.2.2.2.2 p hp v).2.2⟩)
    (isCoframeOn_beltrami p hpU) (isSurfaceFrameFormsOn_beltrami p hpU).2.2.2.1
    (by simpa using (isPseudosphericalTriadOn_beltrami p hpU).2.2)

/-- **Negative Gauss-obstruction witness.** Pairing `(beltramiOmega1, beltramiOmega2,
beltramiOmega12)` with `(0, 0)` violates `IsSurfaceFrameFormsOn`. -/
theorem not_isSurfaceFrameFormsOn_beltrami_zero_secondFund :
    ¬ IsSurfaceFrameFormsOn beltramiHorocycleSet
        beltramiOmega1 beltramiOmega2 beltramiOmega12 0 0 := fun hsurf ↦ by
  have hgauss := (hsurf (0, 2) (by simp [beltramiHorocycleSet])).2.2.2.1
  have hd12 : extDeriv beltramiOmega12 (0, 2) =
      ((2 : ℝ)⁻¹ ^ 2) • ((Prod.realPlaneDx (0, 2)).wedge (Prod.realPlaneDy (0, 2))) :=
    extDeriv_inv_snd_dx (by norm_num)
  rw [hd12, Pi.zero_apply, ContinuousAlternatingMap.wedge_zero_left, neg_zero,
    smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff] at hgauss; norm_num at hgauss

/-- **Local non-realizability of the Gauss-obstructed quintuple.** Around every point
`p₀ ∈ beltramiHorocycleSet`, no open neighborhood `W` of `p₀` admits a surface frame realization of
`(beltramiOmega1, beltramiOmega2, beltramiOmega12, 0, 0)`. -/
theorem not_exists_realizesSurfaceFrameOn_beltrami_zero_secondFund
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ beltramiHorocycleSet)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hpW : p₀ ∈ W) :
    ¬ ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³, RealizesSurfaceFrameOn W σ e₁ e₂ e₃
        beltramiOmega1 beltramiOmega2 beltramiOmega12 0 0 := by
  rintro ⟨σ, e₁, e₂, e₃, hreal⟩
  have hgauss := ((hreal.mono inter_subset_left).isSurfaceFrameFormsOn
    (hW.inter isOpen_beltramiHorocycleSet)
    (contDiffOn_beltrami_forms.2.2.1.mono inter_subset_right)
    contDiffOn_const contDiffOn_const p₀ ⟨hpW, hp₀⟩).2.2.2.1
  have ht : p₀.2 ≠ 0 := by have h1 : 1 < p₀.2 := hp₀; linarith
  rw [beltramiOmega12, extDeriv_inv_snd_dx ht, Pi.zero_apply,
    ContinuousAlternatingMap.wedge_zero_left, neg_zero,
    smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff] at hgauss
  exact pow_ne_zero 2 (inv_ne_zero ht) hgauss

end PseudosphericalWitnesses
end MovingFrame
end
