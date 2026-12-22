module

public import PaperLib.Geometry.Finsler.Curvature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Landsberg, Berwald, and Douglas Metrics and Projective Flatness

Landsberg curvature and Landsberg, Berwald, and Douglas metrics (`landsbergCurvature`,
`IsLandsbergMetricOn`, `IsBerwaldMetricOn`, `IsDouglasMetricOn`), Berwald properties of
Riemannian metrics (`isBerwaldMetricOn_riemannianMetric`), projective flatness and local
projective flatness (`IsProjectivelyFlatOn`, `IsLocallyProjectivelyFlatOn`), the spray
collinearity characterization (`isProjectivelyFlatOn_iff_sprayCoeff_collinear`), the projective
change formula for Riemann curvature (`riemannCurvature_of_spray_add_smul`), and the
Beltrami--Klein and parabolic separating witnesses.

## Main declarations

- **Landsberg, Berwald, and Douglas metrics**: `landsbergCurvature`,
  `landsbergCurvature_eq_neg_half_fundamentalTensor`, `IsLandsbergMetricOn`, `IsBerwaldMetricOn`,
  `IsBerwaldMetricOn.berwaldCurvature_eq_zero`, `IsBerwaldMetricOn.isLandsbergMetricOn`,
  `IsBerwaldMetricOn.isDouglasMetricOn`, `IsDouglasMetricOn`, `isBerwaldMetricOn_riemannianMetric`.
- **Projective flatness & change**: `IsProjectivelyFlatOn`,
  `isProjectivelyFlatOn_iff_sprayCoeff_collinear`, `IsProjectivelyFlatOn.isDouglasMetricOn`,
  `IsLocallyProjectivelyFlatOn`, `IsProjectivelyFlatOn.isLocallyProjectivelyFlatOn`,
  `riemannCurvature_of_spray_add_smul`.
- **Witnesses**: `landsbergCurvature_euclidean`, `isLandsbergMetricOn_euclidean`,
  `isBerwaldMetricOn_euclidean`, `isDouglasMetricOn_euclidean`, `isProjectivelyFlatOn_euclidean`,
  `isLocallyProjectivelyFlatOn_euclidean`, `isConstantSectionalCurvatureRiemannianOn_beltrami`,
  `isLocallyProjectivelyFlat_not_projectivelyFlat_parabola`.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *The Funk-Finsler Structure in the
  Constant Curvature Spaces*, arXiv:2502.16149 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

section CalculusHelpers

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev basisVec (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private noncomputable def matrixOfCLM (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

private noncomputable abbrev toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] Euc n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap

private lemma eq_sum_basisVec (v : Euc n) : v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_congr_nhds {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → G} {f' : E →L[ℝ] G} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hg : HasFDerivAt g f' x) (heq : ∀ z ∈ s, f z = g z) : fderiv ℝ f x = f' :=
  (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hs heq)).trans hg.fderiv

private lemma differentiableAt_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → E →L[ℝ] ℝ} {g : E → E} {x : E} (hL : DifferentiableAt ℝ L x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun z ↦ (L z).smulRight (g z)) x :=
  (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).hasFDerivAt.comp x hL.hasFDerivAt).clm_apply
    hg.hasFDerivAt).differentiableAt

private lemma fderiv_eval {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x) (u : G) (v : E) :
    fderiv ℝ (fun z ↦ f z u) x v = fderiv ℝ f x v u :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ H u).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

private lemma hasFDerivAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma contDiffOn_pair_deriv_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (E × E)} (hS : IsOpen S) {g : E × E → G}
    (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun w ↦ g (p.1, w)) p.2) S :=
  (((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inr ℝ E E)).contDiff
    |>.comp_contDiffOn (hg.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hasFDerivAt_pair_right ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma diffAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U) {g : E → E → G}
    (hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2) (U ×ˢ ({(0 : E)}ᶜ : Set E)))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (fun z ↦ g z y) x :=
  ((hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ ⟨hz, hy⟩).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)

private lemma diffAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {g : E → E → G}
    (hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2) (U ×ˢ ({(0 : E)}ᶜ : Set E)))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (g x) y :=
  ((hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw ↦ ⟨hx, hw⟩).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

private lemma contDiffOn_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) : ContDiffOn ℝ ∞ A s := by
  rw [show A = matrixOfCLM n ∘ fun x i j ↦ A x i j from by ext x i j; rfl]
  exact (matrixOfCLM n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

end CalculusHelpers

/-! ### 1. Landsberg, Berwald, and Douglas Metrics -/

section LandsbergBerwaldDouglas

variable {n : ℕ}

/-- The Landsberg curvature `L(x, y)(u, v, w) = -(1 / 2) * D_y(½ F(x)²)(y)(B(x, y)(u, v, w))`. -/
@[expose] noncomputable def landsbergCurvature
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y u v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / 2 : ℝ) * fderiv ℝ (halfSq (F x)) y (berwaldCurvature F x y u v w)

/-- Definitional formula for `FinslerGeometry.landsbergCurvature`. -/
theorem landsbergCurvature_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y u v w : EuclideanSpace ℝ (Fin n)) : landsbergCurvature F x y u v w =
      -(1 / 2 : ℝ) * fderiv ℝ (halfSq (F x)) y (berwaldCurvature F x y u v w) := rfl

/-- Evaluation formula for `FinslerGeometry.landsbergCurvature`. -/
@[simp, grind =] theorem landsbergCurvature_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y u v w : EuclideanSpace ℝ (Fin n)) : landsbergCurvature F x y u v w =
      -(1 / 2 : ℝ) * fderiv ℝ (halfSq (F x)) y (berwaldCurvature F x y u v w) := rfl

/-- Fundamental-tensor form `L(x, y)(u, v, w) = -(1 / 2) * g_y(y, B(x, y)(u, v, w))`. -/
theorem landsbergCurvature_eq_neg_half_fundamentalTensor
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    landsbergCurvature F x y u v w =
      -(1 / 2 : ℝ) * fundamentalTensor (F x) y y (berwaldCurvature F x y u v w) := by
  rw [landsbergCurvature_apply, hFx.fundamentalTensor_apply_self_left hy]

/-- A metric `F` is a *Landsberg metric* on `U` if `landsbergCurvature F` vanishes
on `U ×ˢ {0}ᶜ`. -/
@[expose] def IsLandsbergMetricOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ U, ∀ y ≠ 0, ∀ u v w, landsbergCurvature F x y u v w = 0

/-- Definitional formula for `FinslerGeometry.IsLandsbergMetricOn`. -/
theorem isLandsbergMetricOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : IsLandsbergMetricOn F U =
      (∀ x ∈ U, ∀ y ≠ 0, ∀ u v w, landsbergCurvature F x y u v w = 0) := rfl

/-- Characterization of `FinslerGeometry.IsLandsbergMetricOn`. -/
@[simp, grind =] theorem isLandsbergMetricOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} : IsLandsbergMetricOn F U ↔
      ∀ x ∈ U, ∀ y ≠ 0, ∀ u v w, landsbergCurvature F x y u v w = 0 := Iff.rfl

/-- A metric `F` is a *Berwald metric* on `U` if `sprayCoeff F x y = (1 / 2) • Γ x y y` on
`U ×ˢ {0}ᶜ` for a symmetric continuous bilinear map `Γ x`. -/
@[expose] def IsBerwaldMetricOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
    ∀ x ∈ U, (∀ u v, Γ x u v = Γ x v u) ∧ ∀ y ≠ 0, sprayCoeff F x y = (1 / 2 : ℝ) • Γ x y y

/-- Definitional formula for `FinslerGeometry.IsBerwaldMetricOn`. -/
theorem isBerwaldMetricOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : IsBerwaldMetricOn F U =
      (∃ Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ x ∈ U, (∀ u v, Γ x u v = Γ x v u) ∧
          ∀ y ≠ 0, sprayCoeff F x y = (1 / 2 : ℝ) • Γ x y y) := rfl

/-- Characterization of `FinslerGeometry.IsBerwaldMetricOn`. -/
@[simp, grind =] theorem isBerwaldMetricOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} : IsBerwaldMetricOn F U ↔
      ∃ Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ x ∈ U, (∀ u v, Γ x u v = Γ x v u) ∧
          ∀ y ≠ 0, sprayCoeff F x y = (1 / 2 : ℝ) • Γ x y y := Iff.rfl

/-- Every Berwald metric has identically vanishing Berwald curvature on `U ×ˢ {0}ᶜ`. -/
theorem IsBerwaldMetricOn.berwaldCurvature_eq_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hB : IsBerwaldMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    berwaldCurvature F x y = 0 := by
  obtain ⟨Γ, hΓ⟩ := hB; obtain ⟨hsym, hsp⟩ := hΓ x hx
  have hN : ∀ {w : Euc n}, w ≠ 0 → nonlinearConn F x w = Γ x w := fun {w} hw ↦ by
    have hfd := (((Γ x).hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id w)).const_smul (1 / 2 : ℝ)
    rw [nonlinearConn_def, fderiv_congr_nhds (g := fun v ↦ (1 / 2 : ℝ) • Γ x v v)
      (isOpen_compl_singleton.mem_nhds hw) hfd fun v hv ↦ hsp v hv]
    ext u i; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, hsym w u, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, id_eq]; ring
  have heqB : berwaldConn F x =ᶠ[𝓝 y] fun _ ↦ Γ x :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun w hw ↦ by
      rw [berwaldConn_def, fderiv_congr_nhds (isOpen_compl_singleton.mem_nhds hw)
        (Γ x).hasFDerivAt fun v hv ↦ hN hv]
  rw [berwaldCurvature_def, heqB.fderiv_eq, fderiv_const_apply]

/-- Every Berwald metric is a Landsberg metric. -/
theorem IsBerwaldMetricOn.isLandsbergMetricOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hB : IsBerwaldMetricOn F U) :
    IsLandsbergMetricOn F U := fun _ hx _ hy u v w ↦ by
  rw [landsbergCurvature_apply, hB.berwaldCurvature_eq_zero hx hy]
  simp only [zero_apply, map_zero, mul_zero]

/-- A metric `F` is a *Douglas metric* on `U` if `G^i(x, ξ) ξ^j - G^j(x, ξ) ξ^i` is a
homogeneous cubic polynomial in `ξ` for each `x ∈ U` and `i, j : Fin n`. -/
@[expose] def IsDouglasMetricOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ U, ∀ i j : Fin n, ∃ c : Fin n → Fin n → Fin n → ℝ, ∀ ξ ≠ 0,
    sprayCoeff F x ξ i * ξ j - sprayCoeff F x ξ j * ξ i =
      ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, c a b d * ξ a * ξ b * ξ d

/-- Definitional formula for `FinslerGeometry.IsDouglasMetricOn`. -/
theorem isDouglasMetricOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : IsDouglasMetricOn F U =
      (∀ x ∈ U, ∀ i j : Fin n, ∃ c : Fin n → Fin n → Fin n → ℝ, ∀ ξ ≠ 0,
        sprayCoeff F x ξ i * ξ j - sprayCoeff F x ξ j * ξ i =
          ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, c a b d * ξ a * ξ b * ξ d) := rfl

/-- Characterization of `FinslerGeometry.IsDouglasMetricOn`. -/
@[simp, grind =] theorem isDouglasMetricOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} : IsDouglasMetricOn F U ↔
      ∀ x ∈ U, ∀ i j : Fin n, ∃ c : Fin n → Fin n → Fin n → ℝ, ∀ ξ ≠ 0,
        sprayCoeff F x ξ i * ξ j - sprayCoeff F x ξ j * ξ i =
          ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, c a b d * ξ a * ξ b * ξ d := Iff.rfl

/-- Every Berwald metric is a Douglas metric. -/
theorem IsBerwaldMetricOn.isDouglasMetricOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hB : IsBerwaldMetricOn F U) :
    IsDouglasMetricOn F U := by
  obtain ⟨Γ, hΓ⟩ := hB; intro x hx i j
  refine ⟨fun a b d ↦ (1 / 2 : ℝ) * (Γ x (basisVec a) (basisVec b) i * (if d = j then 1 else 0) -
    Γ x (basisVec a) (basisVec b) j * (if d = i then 1 else 0)), fun ξ hξ ↦ ?_⟩
  have hcoord : ∀ m : Fin n, sprayCoeff F x ξ m =
      (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, Γ x (basisVec a) (basisVec b) m * ξ a * ξ b := by
    intro m; rw [(hΓ x hx).2 ξ hξ]; simp only [PiLp.smul_apply, smul_eq_mul]; congr 1
    conv_lhs => rw [eq_sum_basisVec ξ]
    simp only [map_sum, map_smul, sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [(hΓ x hx).1 (basisVec b) (basisVec a)]; ring
  have hsub : ∀ a b d : Fin n, (1 / 2 : ℝ) *
      (Γ x (basisVec a) (basisVec b) i * (if d = j then 1 else 0) -
        Γ x (basisVec a) (basisVec b) j * (if d = i then 1 else 0)) * ξ a * ξ b * ξ d =
      (1 / 2 : ℝ) * (Γ x (basisVec a) (basisVec b) i * ξ a * ξ b * (if d = j then ξ d else 0) -
        Γ x (basisVec a) (basisVec b) j * ξ a * ξ b * (if d = i then ξ d else 0)) := fun _ _ _ ↦ by
    split_ifs <;> ring
  rw [hcoord i, hcoord j]; simp only [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private noncomputable def riemannianBil (M : Matrix (Fin n) (Fin n) ℝ) :
    Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
          map_add' := fun _ _ ↦ by simp [WithLp.ofLp_add, mulVec_add, dotProduct_add]
          map_smul' := fun _ _ ↦ by simp [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul] }
      map_add' := fun _ _ ↦ by ext v; simp [WithLp.ofLp_add, add_dotProduct]
      map_smul' := fun _ _ ↦ by ext v; simp [WithLp.ofLp_smul, smul_dotProduct] }

private noncomputable def riemannianChristoffelVal (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x u v : Euc n) (k : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (fderiv ℝ A x v *ᵥ (basisVec k).ofLp) +
    v.ofLp ⬝ᵥ (fderiv ℝ A x u *ᵥ (basisVec k).ofLp) - (1 / 2 : ℝ) *
    (u.ofLp ⬝ᵥ (fderiv ℝ A x (basisVec k) *ᵥ v.ofLp) +
      v.ofLp ⬝ᵥ (fderiv ℝ A x (basisVec k) *ᵥ u.ofLp)))

private lemma riemannianChristoffelVal_symm (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x u v : Euc n) : riemannianChristoffelVal A x u v = riemannianChristoffelVal A x v u :=
  funext fun _ ↦ by simp only [riemannianChristoffelVal]; ring

private lemma riemannianChristoffelVal_add (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x u₁ u₂ v : Euc n) : riemannianChristoffelVal A x (u₁ + u₂) v =
      riemannianChristoffelVal A x u₁ v + riemannianChristoffelVal A x u₂ v :=
  funext fun _ ↦ by simp only [riemannianChristoffelVal, Pi.add_apply, map_add, add_mulVec,
    WithLp.ofLp_add, add_dotProduct, mulVec_add, dotProduct_add]; ring

private lemma riemannianChristoffelVal_smul (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x : Euc n) (r : ℝ) (u v : Euc n) :
    riemannianChristoffelVal A x (r • u) v = r • riemannianChristoffelVal A x u v :=
  funext fun _ ↦ by simp only [riemannianChristoffelVal, Pi.smul_apply, map_smul, smul_mulVec,
    WithLp.ofLp_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

private noncomputable def riemannianChristoffelOp (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x : Euc n) : Euc n →L[ℝ] Euc n →L[ℝ] Euc n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ toLpCLM n ((A x)⁻¹ *ᵥ riemannianChristoffelVal A x u v)
          map_add' := fun v₁ v₂ ↦ by
            rw [riemannianChristoffelVal_symm A x u (v₁ + v₂), riemannianChristoffelVal_add,
              riemannianChristoffelVal_symm A x v₁ u, riemannianChristoffelVal_symm A x v₂ u,
              mulVec_add, map_add]
          map_smul' := fun r v ↦ by
            rw [riemannianChristoffelVal_symm A x u (r • v), riemannianChristoffelVal_smul,
              riemannianChristoffelVal_symm A x v u, mulVec_smul, map_smul]; rfl }
      map_add' := fun _ _ ↦ by ext v i; simp [riemannianChristoffelVal_add, mulVec_add]
      map_smul' := fun _ _ ↦ by ext v i; simp [riemannianChristoffelVal_smul, mulVec_smul] }

/-- Every smooth Riemannian metric `(x, y) ↦ riemannianNorm (A x) y` is a Berwald metric. -/
theorem isBerwaldMetricOn_riemannianMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    IsBerwaldMetricOn (fun x y ↦ riemannianNorm (A x) y) U := by
  refine ⟨riemannianChristoffelOp A, fun x hx ↦ ⟨fun u v ↦ ?_, fun y _ ↦ ?_⟩⟩
  · ext i; simp [riemannianChristoffelOp, riemannianChristoffelVal_symm A x u v]
  · let F : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
    have hhs : ∀ z ∈ U, ∀ w : Euc n, halfSq (F z) w = (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (A z *ᵥ w.ofLp)) :=
      fun z hz w ↦ by rw [halfSq_apply, sq_riemannianNorm (hA_pd z hz).posSemidef w]; ring
    have hvel : ∀ z ∈ U, ∀ y' w : Euc n, velDerivHalfSq F z y' w = y'.ofLp ⬝ᵥ (A z *ᵥ w.ofLp) :=
      fun z hz y' w ↦ by
        have hsym : (A z)ᵀ = A z := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hA_pd z hz).isHermitian.eq
        have hfd := (((riemannianBil (A z)).hasFDerivAt.clm_apply
          (hasFDerivAt_id y')).const_mul (1 / 2 : ℝ)).fderiv
        change fderiv ℝ (fun v ↦ (1 / 2 : ℝ) * riemannianBil (A z) v v) y' = _ at hfd
        have hsb : riemannianBil (A z) y' w = riemannianBil (A z) w y' := by
          change y'.ofLp ⬝ᵥ (A z *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (A z *ᵥ y'.ofLp)
          rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym]
        rw [velDerivHalfSq_apply, show halfSq (F z) =
          fun v ↦ (1 / 2 : ℝ) * riemannianBil (A z) v v from funext (hhs z hz), hfd]
        simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsb]
        change (1 / 2 : ℝ) * (riemannianBil (A z) w y' + riemannianBil (A z) w y') =
          riemannianBil (A z) y' w; rw [← hsb]; ring
    have hAd := (hA_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hpos : ∀ w : Euc n, posDerivHalfSq F x y w =
        (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (fderiv ℝ A x w *ᵥ y.ofLp)) := fun w ↦ by
      let evy : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)
          map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
          map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul] }
      rw [posDerivHalfSq_apply, fderiv_congr_nhds (g := fun z ↦ (1 / 2 : ℝ) * (evy ∘ A) z)
        (hU.mem_nhds hx) ((evy.hasFDerivAt.comp x hAd.hasFDerivAt).const_mul (1 / 2 : ℝ))
        fun z hz ↦ hhs z hz y]; rfl
    have hvel_val : ∀ w : Euc n,
        fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y w = y.ofLp ⬝ᵥ (fderiv ℝ A x y *ᵥ w.ofLp) :=
      fun w ↦ by
        let evb : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Euc n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ riemannianBil M y
            map_add' := fun _ _ ↦ by ext v; simp [riemannianBil, add_mulVec, dotProduct_add]
            map_smul' := fun _ _ ↦ by ext v; simp [riemannianBil, smul_mulVec, dotProduct_smul] }
        rw [fderiv_congr_nhds (hU.mem_nhds hx) (evb.hasFDerivAt.comp x hAd.hasFDerivAt)
          fun z hz ↦ by ext v; exact hvel z hz y v]; rfl
    have hRHS_eq : ∀ k : Fin n, sprayRHS F x y (basisVec k) = riemannianChristoffelVal A x y y k :=
      fun k ↦ by rw [sprayRHS_apply, hvel_val (basisVec k), hpos (basisVec k)]
                 simp only [riemannianChristoffelVal]; ring
    ext i; rw [sprayCoeff_apply, fundamentalMatrix_riemannianNorm (hA_pd x hx) y]
    change (1 / 2 : ℝ) * ∑ j : Fin n, (A x)⁻¹ i j * sprayRHS F x y (basisVec j) =
      (1 / 2 : ℝ) * ((A x)⁻¹ *ᵥ riemannianChristoffelVal A x y y) i
    simp_rw [hRHS_eq]; rfl

end LandsbergBerwaldDouglas

/-! ### 2. Projective Flatness, Local Charts, and Projective Change of Curvature -/

section ProjectiveFlatness

variable {n : ℕ}

/-- A Finsler metric `F` is *projectively flat* on `U` if every Finsler geodesic `γ` in `U` with
nonvanishing velocity has locally straight image `γ t = f t • a + b` near each `t₀`. -/
@[expose] def IsProjectivelyFlatOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ), IsOpen I →
    (∀ t ∈ I, γ t ∈ U ∧ deriv γ t ≠ 0) → IsFinslerGeodesic F γ I →
    ∀ t₀ ∈ I, ∃ J ∈ 𝓝 t₀, ∃ a b : EuclideanSpace ℝ (Fin n), ∃ f : ℝ → ℝ, ∀ t ∈ J, γ t = f t • a + b

/-- Definitional formula for `FinslerGeometry.IsProjectivelyFlatOn`. -/
theorem isProjectivelyFlatOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : IsProjectivelyFlatOn F U =
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ), IsOpen I →
        (∀ t ∈ I, γ t ∈ U ∧ deriv γ t ≠ 0) → IsFinslerGeodesic F γ I →
        ∀ t₀ ∈ I, ∃ J ∈ 𝓝 t₀, ∃ a b : EuclideanSpace ℝ (Fin n), ∃ f : ℝ → ℝ,
          ∀ t ∈ J, γ t = f t • a + b) := rfl

/-- Characterization of `FinslerGeometry.IsProjectivelyFlatOn`. -/
@[simp, grind =] theorem isProjectivelyFlatOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} : IsProjectivelyFlatOn F U ↔
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ), IsOpen I →
        (∀ t ∈ I, γ t ∈ U ∧ deriv γ t ≠ 0) → IsFinslerGeodesic F γ I →
        ∀ t₀ ∈ I, ∃ J ∈ 𝓝 t₀, ∃ a b : EuclideanSpace ℝ (Fin n), ∃ f : ℝ → ℝ,
          ∀ t ∈ J, γ t = f t • a + b := Iff.rfl

private lemma continuousOn_sprayCoeff_comp {F : Euc n → Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) {γ : ℝ → Euc n} {J : Set ℝ}
    (hγ : ContinuousOn γ J) (hγ' : ContinuousOn (deriv γ) J)
    (hmem : ∀ t ∈ J, γ t ∈ U ∧ deriv γ t ≠ 0) :
    ContinuousOn (fun t ↦ sprayCoeff F (γ t) (deriv γ t)) J :=
  (hF.contDiffOn_uncurry_sprayCoeff hU).continuousOn.comp (f := fun t ↦ (γ t, deriv γ t))
    (hγ.prodMk hγ') hmem

/-- **Projective Flatness Spray Characterization.** For a smooth Finsler metric `F` on an open
set `U ⊆ ℝⁿ`, `F` is projectively flat on `U` if and only if the spray coefficients `G(x, ξ)` are
everywhere collinear with `ξ` on `U ×ˢ {0}ᶜ`. -/
theorem isProjectivelyFlatOn_iff_sprayCoeff_collinear
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    IsProjectivelyFlatOn F U ↔
      ∃ μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
        ∀ x ∈ U, ∀ ξ ≠ 0, sprayCoeff F x ξ = μ x ξ • ξ := by
  let S : Set (Euc n × Euc n) := U ×ˢ ({0}ᶜ : Set _)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  constructor
  · intro hpf; refine ⟨fun x ξ ↦ ⟪sprayCoeff F x ξ, ξ⟫ / ‖ξ‖ ^ 2, fun x hx ξ hξ ↦ ?_⟩
    let Φ : Euc n × Euc n → Euc n × Euc n := fun p ↦ (p.2, -(2 : ℝ) • sprayCoeff F p.1 p.2)
    have hΦ : ContDiffAt ℝ 1 Φ (x, ξ) := ((contDiffOn_snd.prodMk
      ((hF.contDiffOn_uncurry_sprayCoeff hU).const_smul (-(2 : ℝ)))).contDiffAt
      (hS.mem_nhds (show (x, ξ) ∈ S from ⟨hx, hξ⟩))).of_le (by norm_num)
    obtain ⟨α, hα0, ε, hε, hα⟩ :=
      hΦ.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
    let γ : ℝ → Euc n := fun t ↦ (α t).1; let v : ℝ → Euc n := fun t ↦ (α t).2
    have hγ_d : ∀ t ∈ Ioo (-ε) ε, HasDerivAt γ (v t) t := fun t ht ↦
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt.comp_hasDerivAt t
        (hα t (by simpa using ht))
    have hv_d : ∀ t ∈ Ioo (-ε) ε, HasDerivAt v (-(2 : ℝ) • sprayCoeff F (γ t) (v t)) t :=
      fun t ht ↦ (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp_hasDerivAt t
        (hα t (by simpa using ht))
    have hγ0 : γ 0 = x := congrArg Prod.fst hα0; have hv0 : v 0 = ξ := congrArg Prod.snd hα0
    have h0m : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (isOpen_Ioo.mem_nhds h0m)
      (Filter.inter_mem ((hγ_d 0 h0m).continuousAt.preimage_mem_nhds (hU.mem_nhds (hγ0 ▸ hx)))
        ((hv_d 0 h0m).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (hv0 ▸ hξ))))
    let I : Set ℝ := Ioo (-δ) δ; have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hIm : ∀ t ∈ I, t ∈ Ioo (-ε) ε ∧ γ t ∈ U ∧ v t ≠ 0 :=
      fun t ht ↦ hδ_sub (by simpa [I, Real.ball_eq_Ioo] using ht)
    have hdv : ∀ t ∈ I, deriv γ t = v t := fun t ht ↦ (hγ_d t (hIm t ht).1).deriv
    have hgeo : IsFinslerGeodesic F γ I := fun t ht ↦ ⟨(hγ_d t (hIm t ht).1).differentiableAt, by
      rw [hdv t ht]; exact (hv_d t (hIm t ht).1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hdv s hs)⟩
    obtain ⟨J, hJ, a, b, f, hf⟩ :=
      hpf γ I isOpen_Ioo (fun t ht ↦ by rw [hdv t ht]; exact (hIm t ht).2) hgeo 0 h0I
    have ha_ne : a ≠ 0 := fun ha0 ↦ hξ <| by
      have heq : γ =ᶠ[𝓝 0] fun _ ↦ b :=
        Filter.eventually_of_mem hJ fun t ht ↦ by rw [hf t ht, ha0, smul_zero, zero_add]
      simpa only [hv0] using
        ((hγ_d 0 h0m).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const 0 b)
    let g : ℝ → ℝ := fun t ↦ ⟪γ t - b, a⟫ / ‖a‖ ^ 2
    have hg_d : ∀ t ∈ I, HasDerivAt g (⟪v t, a⟫ / ‖a‖ ^ 2) t := fun t ht ↦ by
      simpa only [g, inner_zero_right, zero_add] using
        (((hγ_d t (hIm t ht).1).sub_const b).inner ℝ (hasDerivAt_const t a)).div_const (‖a‖ ^ 2)
    have hdg0 : HasDerivAt (fun t ↦ ⟪v t, a⟫ / ‖a‖ ^ 2)
        (⟪-(2 : ℝ) • sprayCoeff F x ξ, a⟫ / ‖a‖ ^ 2) 0 := by
      simpa only [hγ0, hv0, inner_zero_right, zero_add] using
        ((hv_d 0 h0m).inner ℝ (hasDerivAt_const 0 a)).div_const (‖a‖ ^ 2)
    have hγl : γ =ᶠ[𝓝 0] fun t ↦ g t • a + b := Filter.eventually_of_mem hJ fun t ht ↦ by
      dsimp only [g]; rw [hf t ht, add_sub_cancel_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr ha_ne)).ne']
    have hξa : ξ = (⟪ξ, a⟫ / ‖a‖ ^ 2) • a := by
      simpa only [hv0] using ((hγ_d 0 h0m).congr_of_eventuallyEq hγl.symm).unique
        ((hg_d 0 h0I).smul_const a |>.add_const b)
    have hca : ⟪ξ, a⟫ / ‖a‖ ^ 2 ≠ 0 := fun hc ↦ hξ (by rwa [hc, zero_smul] at hξa)
    have hdvl : deriv γ =ᶠ[𝓝 0] fun t ↦ (⟪v t, a⟫ / ‖a‖ ^ 2) • a :=
      Filter.eventually_of_mem (Filter.inter_mem (isOpen_Ioo.mem_nhds h0I) hγl.eventually_nhds)
        fun t ⟨ht, hl⟩ ↦ by rw [hdv t ht]; exact ((hγ_d t (hIm t ht).1).congr_of_eventuallyEq
          (hl.mono fun _ h ↦ h.symm)).unique ((hg_d t ht).smul_const a |>.add_const b)
    have hdd := ((hgeo 0 h0I).2.congr_of_eventuallyEq hdvl.symm).unique (hdg0.smul_const a)
    rw [hγ0, hdv 0 h0I, hv0] at hdd
    let μ₀ := -(1 / 2 : ℝ) * (⟪-(2 : ℝ) • sprayCoeff F x ξ, a⟫ / ‖a‖ ^ 2) * (⟪ξ, a⟫ / ‖a‖ ^ 2)⁻¹
    have hcol : sprayCoeff F x ξ = μ₀ • ξ := by
      have hsp_a : sprayCoeff F x ξ =
          (-(1 / 2 : ℝ) * (⟪-(2 : ℝ) • sprayCoeff F x ξ, a⟫ / ‖a‖ ^ 2)) • a := by
        simpa only [smul_smul, show -(1 / 2 : ℝ) * -(2 : ℝ) = 1 by norm_num, one_smul] using
          congrArg (-(1 / 2 : ℝ) • ·) hdd
      conv_rhs => rw [hξa, smul_smul, mul_assoc, inv_mul_cancel₀ hca, mul_one]
      exact hsp_a
    have hμ : ⟪sprayCoeff F x ξ, ξ⟫ / ‖ξ‖ ^ 2 = μ₀ := by
      rw [hcol, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hξ)).ne']
    dsimp only; rw [hμ]; exact hcol
  · rintro ⟨μ, hμ⟩ γ I hI hγU hgeo t₀ ht₀
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
    let J : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
    have hJs : J ⊆ I := fun t ht ↦ hδ_sub (by simpa [J, Real.ball_eq_Ioo] using ht)
    have ht₀J : t₀ ∈ J := ⟨sub_lt_self t₀ hδ, lt_add_of_pos_right t₀ hδ⟩
    let p : ℝ → ℝ := fun t ↦ ⟪sprayCoeff F (γ t) (deriv γ t), deriv γ t⟫ / ‖deriv γ t‖ ^ 2
    have hγc : ContinuousOn γ J := fun t ht ↦ (hgeo t (hJs ht)).1.continuousAt.continuousWithinAt
    have hγ'c : ContinuousOn (deriv γ) J :=
      fun t ht ↦ (hgeo t (hJs ht)).2.differentiableAt.continuousAt.continuousWithinAt
    have hp_c : ContinuousOn p J :=
      ((continuousOn_sprayCoeff_comp hU hF hγc hγ'c fun t ht ↦ hγU t (hJs ht)).inner hγ'c).div
        (hγ'c.norm.pow 2) fun t ht ↦ (sq_pos_of_pos (norm_pos_iff.mpr (hγU t (hJs ht)).2)).ne'
    have hp_eq : ∀ t ∈ J, sprayCoeff F (γ t) (deriv γ t) = p t • deriv γ t := fun t ht ↦ by
      have hm := hγU t (hJs ht); have hsp := hμ (γ t) hm.1 (deriv γ t) hm.2
      have hμv : μ (γ t) (deriv γ t) = p t := by
        have hin := congrArg (fun v ↦ ⟪v, deriv γ t⟫) hsp
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hin
        dsimp only [p]
        rw [hin, mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hm.2)).ne']
      rwa [hμv] at hsp
    have hId : ∀ {q : ℝ → ℝ}, ContinuousOn q J → ∀ t ∈ J,
        HasDerivAt (fun s ↦ ∫ r in t₀..s, q r) (q t) t := fun hq t ht ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hq.mono (ordConnected_Ioo.uIcc_subset ht₀J ht)).intervalIntegrable)
        (hq.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hq.continuousWithinAt ht).continuousAt (isOpen_Ioo.mem_nhds ht))
    let h : ℝ → ℝ := fun t ↦ Real.exp (2 * ∫ s in t₀..t, p s)
    have hh_d : ∀ t ∈ J, HasDerivAt h (2 * p t * h t) t := fun t ht ↦ by
      simpa only [h, mul_comm (h t) (2 * p t)] using ((hId hp_c t ht).const_mul 2).exp
    have hhv_c : ∀ t ∈ J, h t • deriv γ t = deriv γ t₀ := fun t ht ↦ by
      have hd : ∀ s ∈ J, HasDerivAt (fun r ↦ h r • deriv γ r) 0 s := fun s hs ↦
        ((hh_d s hs).smul (hgeo s (hJs hs)).2).congr_deriv (by rw [hp_eq s hs]; module)
      simpa only [h, intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_smul] using
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ (hd s hs).deriv) ht ht₀J
    let f : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, (h s)⁻¹
    have hh_ic : ContinuousOn (fun s ↦ (h s)⁻¹) J := ContinuousOn.inv₀
      (fun t ht ↦ (hh_d t ht).continuousAt.continuousWithinAt) fun _ _ ↦ (Real.exp_pos _).ne'
    refine ⟨J, isOpen_Ioo.mem_nhds ht₀J, deriv γ t₀, γ t₀, f, fun t ht ↦ ?_⟩
    have hd : ∀ s ∈ J, HasDerivAt (fun r ↦ γ r - (f r • deriv γ t₀ + γ t₀)) 0 s := fun s hs ↦ by
      have hγ's : deriv γ s = (h s)⁻¹ • deriv γ t₀ := by
        rw [← hhv_c s hs, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
      have hsub := (hgeo s (hJs hs)).1.hasDerivAt.sub
        (((hId hh_ic s hs).smul_const (deriv γ t₀)).add_const (γ t₀))
      rwa [hγ's, sub_self] at hsub
    simpa only [f, intervalIntegral.integral_same, zero_smul, zero_add, sub_self, sub_eq_zero] using
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hd s hs).deriv) ht ht₀J

/-- Every smooth projectively flat Finsler metric on an open set `U` is a Douglas metric. -/
theorem IsProjectivelyFlatOn.isDouglasMetricOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hpf : IsProjectivelyFlatOn F U) : IsDouglasMetricOn F U := by
  obtain ⟨μ, hμ⟩ := (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU hF).mp hpf
  intro x hx i j; refine ⟨fun _ _ _ ↦ 0, fun ξ hξ ↦ ?_⟩
  rw [hμ x hx ξ hξ]; simp only [PiLp.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero]; ring

/-- A Finsler metric `F` is *locally projectively flat* on `U` if every `x ∈ U` lies in the
image `V ⊆ U` of a `C^∞` diffeomorphism chart `φ : W → V` (with inverse `ψ : V → W`) on which
`pullback φ F` is projectively flat on `W`. -/
@[expose] def IsLocallyProjectivelyFlatOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ U, ∃ W V : Set (EuclideanSpace ℝ (Fin n)),
    ∃ φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsOpen W ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ MapsTo φ W V ∧ MapsTo ψ V W ∧
        (∀ y ∈ W, ψ (φ y) = y) ∧ (∀ z ∈ V, φ (ψ z) = z) ∧
        ContDiffOn ℝ ∞ φ W ∧ ContDiffOn ℝ ∞ ψ V ∧ IsProjectivelyFlatOn (pullback φ F) W

/-- Definitional formula for `FinslerGeometry.IsLocallyProjectivelyFlatOn`. -/
theorem isLocallyProjectivelyFlatOn_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : IsLocallyProjectivelyFlatOn F U =
      (∀ x ∈ U, ∃ W V : Set (EuclideanSpace ℝ (Fin n)),
        ∃ φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsOpen W ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ MapsTo φ W V ∧ MapsTo ψ V W ∧
            (∀ y ∈ W, ψ (φ y) = y) ∧ (∀ z ∈ V, φ (ψ z) = z) ∧
            ContDiffOn ℝ ∞ φ W ∧ ContDiffOn ℝ ∞ ψ V ∧
            IsProjectivelyFlatOn (pullback φ F) W) := rfl

/-- Characterization of `FinslerGeometry.IsLocallyProjectivelyFlatOn`. -/
@[simp, grind =] theorem isLocallyProjectivelyFlatOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} : IsLocallyProjectivelyFlatOn F U ↔
      ∀ x ∈ U, ∃ W V : Set (EuclideanSpace ℝ (Fin n)),
        ∃ φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsOpen W ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ MapsTo φ W V ∧ MapsTo ψ V W ∧
            (∀ y ∈ W, ψ (φ y) = y) ∧ (∀ z ∈ V, φ (ψ z) = z) ∧
            ContDiffOn ℝ ∞ φ W ∧ ContDiffOn ℝ ∞ ψ V ∧
            IsProjectivelyFlatOn (pullback φ F) W := Iff.rfl

/-- Every projectively flat Finsler metric on an open set `U` is locally projectively flat. -/
theorem IsProjectivelyFlatOn.isLocallyProjectivelyFlatOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hpf : IsProjectivelyFlatOn F U) :
    IsLocallyProjectivelyFlatOn F U := fun x hx ↦ by
  have hpb : pullback (id : Euc n → Euc n) F = F := by
    ext y v; rw [pullback_apply, id_eq, show (id : _ → _) = fun z ↦ z from rfl, fderiv_fun_id]; rfl
  refine ⟨U, U, id, id, hU, hU, hx, Subset.rfl, mapsTo_id U, mapsTo_id U,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, contDiffOn_id, contDiffOn_id, by rwa [hpb]⟩

/-- **Projective Change of Riemann Curvature.** When two smooth Finsler metrics `F₀, F₁` on open
`U` have sprays related by `G₁(x, ξ) = G₀(x, ξ) + P(x, ξ) • ξ` for a `C^∞` positively
`1`-homogeneous projective factor `P : U ×ˢ {0}ᶜ → ℝ`,
`R₁(x, ξ)(u) - R₀(x, ξ)(u) = (P² - P_{|0}) • u + (2 P_{|u} - P_{;u|0} - P D_ξ P(u)) • ξ`,
where `P_{|v} = D_x P(v) - D_ξ P(N₀(v))` and
`P_{;u|0} = D_x(D_ξ P(u))(ξ) - D²_ξ P(N₀(ξ), u) - D_ξ P(N₀(u))` with respect to `F₀`. -/
theorem riemannCurvature_of_spray_add_smul
    {F₀ F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hF₀ : IsSmoothFinslerMetricOn F₀ U) (_hF₁ : IsSmoothFinslerMetricOn F₁ U)
    (hP_cd : ContDiffOn ℝ ∞ (Function.uncurry P) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)))
    (hP_hom : ∀ x ∈ U, LorentzFinsler.IsPosHomogeneousOn 1
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) (P x))
    (hG : ∀ x ∈ U, ∀ ξ ≠ 0, sprayCoeff F₁ x ξ = sprayCoeff F₀ x ξ + P x ξ • ξ)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    riemannCurvature F₁ x ξ u - riemannCurvature F₀ x ξ u =
      (P x ξ ^ 2 -
        (fderiv ℝ (fun z ↦ P z ξ) x ξ - fderiv ℝ (P x) ξ (nonlinearConn F₀ x ξ ξ))) • u +
      (2 * (fderiv ℝ (fun z ↦ P z ξ) x u - fderiv ℝ (P x) ξ (nonlinearConn F₀ x ξ u)) -
        (fderiv ℝ (fun z ↦ fderiv ℝ (P z) ξ u) x ξ -
          fderiv ℝ (fun w ↦ fderiv ℝ (P x) w u) ξ (nonlinearConn F₀ x ξ ξ) -
          fderiv ℝ (P x) ξ (nonlinearConn F₀ x ξ u)) -
        P x ξ * fderiv ℝ (P x) ξ u) • ξ := by
  let S : Set (Euc n × Euc n) := U ×ˢ ({0}ᶜ : Set _)
  let dPy : Euc n → Euc n → Euc n →L[ℝ] ℝ := fun z w ↦ fderiv ℝ (P z) w
  have hd_Px := diffAt_pair_left hU hP_cd hx hξ
  have hd_Py : ∀ {z}, z ∈ U → ∀ {w}, w ≠ 0 → DifferentiableAt ℝ (P z) w :=
    fun hz _ hw ↦ diffAt_pair_right hP_cd hz hw
  have hd_Gx := diffAt_pair_left hU (hF₀.contDiffOn_uncurry_sprayCoeff hU) hx hξ
  have hd_Nx := diffAt_pair_left hU (hF₀.contDiffOn_uncurry_nonlinearConn hU) hx hξ
  have hd_Ny := ((hF₀.contDiffOn_nonlinearConn hU hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)
  have hd_dPy_cd : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ dPy p.1 p.2) S :=
    contDiffOn_pair_deriv_right (hU.prod isOpen_compl_singleton) hP_cd
  have hd_dPy_x := diffAt_pair_left hU hd_dPy_cd hx hξ
  have hd_dPy_y := diffAt_pair_right hd_dPy_cd hx hξ
  have hPe : dPy x ξ ξ = P x ξ :=
    ((hP_hom x hx).fderiv_apply_self_real hξ (hd_Py hx hξ)).trans (one_mul _)
  have hPe2 : fderiv ℝ (dPy x) ξ ξ u = 0 := by
    have h0 : LorentzFinsler.IsPosHomogeneousOn 0 ({0}ᶜ : Set _) (dPy x) := by
      simpa only [sub_self] using (hP_hom x hx).fderiv isOpen_compl_singleton
        LorentzFinsler.isPosCone_compl_singleton_zero
        fun w hw ↦ (hd_Py hx hw).differentiableWithinAt
    have he := h0.fderiv_apply_self hξ hd_dPy_y; rw [zero_smul] at he; rw [he, zero_apply]
  have hΔN : ∀ {z}, z ∈ U → ∀ {w}, w ≠ 0 → nonlinearConn F₁ z w =
      nonlinearConn F₀ z w + ((dPy z w).smulRight w + P z w • ContinuousLinearMap.id ℝ _) :=
    fun {z} hz {w} hw ↦ by
      have hGzd := ((hF₀.contDiffOn_sprayCoeff hU hz).contDiffAt
        (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)
      rw [nonlinearConn_def, fderiv_congr_nhds (isOpen_compl_singleton.mem_nhds hw)
        (hGzd.hasFDerivAt.add ((hd_Py hz hw).hasFDerivAt.smul (hasFDerivAt_id w)))
        fun y hy ↦ hG z hz y hy]
      ext v; simp [dPy, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, add_comm]
  have hΔNv : ∀ z ∈ U, ∀ w ≠ 0, ∀ v,
      nonlinearConn F₁ z w v = nonlinearConn F₀ z w v + (dPy z w v • w + P z w • v) :=
    fun z hz w hw v ↦ by rw [hΔN hz hw]; simp [ContinuousLinearMap.smulRight_apply]
  have hT1 : (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F₁ z ξ) x u -
      (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F₀ z ξ) x u =
      (2 * fderiv ℝ (fun z ↦ P z ξ) x u) • ξ := by
    rw [fderiv_congr_nhds (hU.mem_nhds hx)
      (hd_Gx.hasFDerivAt.add (hd_Px.hasFDerivAt.smul_const ξ)) fun z hz ↦ hG z hz ξ hξ]
    simp [ContinuousLinearMap.smulRight_apply, smul_add, smul_smul]
  have hT2 : -(fderiv ℝ (fun z ↦ nonlinearConn F₁ z ξ) x ξ u -
      fderiv ℝ (fun z ↦ nonlinearConn F₀ z ξ) x ξ u) =
      -(fderiv ℝ (fun z ↦ fderiv ℝ (P z) ξ u) x ξ) • ξ - (fderiv ℝ (fun z ↦ P z ξ) x ξ) • u := by
    let Δx : Euc n → Euc n →L[ℝ] Euc n :=
      fun z ↦ (dPy z ξ).smulRight ξ + P z ξ • ContinuousLinearMap.id ℝ _
    have hd_Δx : DifferentiableAt ℝ Δx x :=
      (differentiableAt_smulRight hd_dPy_x (differentiableAt_const ξ)).add
        (hd_Px.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ _)).differentiableAt
    have hfd_add : fderiv ℝ (fun z ↦ nonlinearConn F₁ z ξ) x =
        fderiv ℝ (fun z ↦ nonlinearConn F₀ z ξ) x + fderiv ℝ Δx x :=
      fderiv_congr_nhds (hU.mem_nhds hx) (hd_Nx.hasFDerivAt.add hd_Δx.hasFDerivAt)
        fun z hz ↦ hΔN hz hξ
    have hfd_u := ((((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      hd_dPy_x.hasFDerivAt).smul_const ξ).add (hd_Px.hasFDerivAt.smul_const u)).fderiv
    change fderiv ℝ (fun z ↦ Δx z u) x = _ at hfd_u
    rw [hfd_add, add_apply, add_apply, add_sub_cancel_left, ← fderiv_eval hd_Δx u ξ, hfd_u,
      add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, fderiv_eval hd_dPy_x u ξ]
    simp only [dPy, neg_add, neg_smul]; abel
  have hT3 : (2 : ℝ) • berwaldConn F₁ x ξ (sprayCoeff F₁ x ξ) u -
      (2 : ℝ) • berwaldConn F₀ x ξ (sprayCoeff F₀ x ξ) u =
      (2 * P x ξ) • nonlinearConn F₀ x ξ u + 2 • ((fderiv ℝ (dPy x) ξ (sprayCoeff F₀ x ξ) u) • ξ +
        dPy x ξ u • sprayCoeff F₀ x ξ + dPy x ξ (sprayCoeff F₀ x ξ) • u) +
        (2 * P x ξ * dPy x ξ u) • ξ + (2 * P x ξ ^ 2) • u := by
    let Δy : Euc n → Euc n →L[ℝ] Euc n :=
      fun w ↦ (dPy x w).smulRight w + P x w • ContinuousLinearMap.id ℝ _
    have hd_Δy : DifferentiableAt ℝ Δy ξ :=
      (differentiableAt_smulRight hd_dPy_y differentiableAt_id).add
        ((hd_Py hx hξ).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ _)).differentiableAt
    have hB₁ : berwaldConn F₁ x ξ = berwaldConn F₀ x ξ + fderiv ℝ Δy ξ := by
      have hd_sum : HasFDerivAt (fun w ↦ nonlinearConn F₀ x w + Δy w)
          (berwaldConn F₀ x ξ + fderiv ℝ Δy ξ) ξ := hd_Ny.hasFDerivAt.add hd_Δy.hasFDerivAt
      rw [berwaldConn_def]
      exact fderiv_congr_nhds (isOpen_compl_singleton.mem_nhds hξ) hd_sum fun w hw ↦ hΔN hx hw
    have hΔB : ∀ v, fderiv ℝ Δy ξ v u =
        (fderiv ℝ (dPy x) ξ v u) • ξ + dPy x ξ u • v + dPy x ξ v • u := fun v ↦ by
      have hfd_u := ((((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp ξ
        hd_dPy_y.hasFDerivAt).smul (hasFDerivAt_id ξ)).add
        ((hd_Py hx hξ).hasFDerivAt.smul_const u)).fderiv
      change fderiv ℝ (fun w ↦ Δy w u) ξ = _ at hfd_u
      rw [← fderiv_eval hd_Δy u v, hfd_u]; simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply, id_eq, dPy]; abel
    rw [hB₁, hG x hx ξ hξ]; simp only [add_apply, map_add, hΔB, hF₀.berwaldConn_apply_self hU hx hξ,
      smul_apply, map_smul, hPe2, zero_smul, zero_add, hPe, smul_add, smul_smul]; module
  have hT4 : -(nonlinearConn F₁ x ξ (nonlinearConn F₁ x ξ u) -
      nonlinearConn F₀ x ξ (nonlinearConn F₀ x ξ u)) =
      -(2 * dPy x ξ u) • sprayCoeff F₀ x ξ - (2 * P x ξ) • nonlinearConn F₀ x ξ u -
        dPy x ξ (nonlinearConn F₀ x ξ u) • ξ - (3 * P x ξ * dPy x ξ u) • ξ -
        (P x ξ ^ 2) • u := by
    rw [hΔNv x hx ξ hξ u, map_add, map_add, map_smul, map_smul,
      hΔNv x hx ξ hξ (nonlinearConn F₀ x ξ u), hΔNv x hx ξ hξ ξ, hΔNv x hx ξ hξ u,
      hF₀.nonlinearConn_apply_self hU hx hξ, hPe]; simp only [smul_add, smul_smul]; module
  have hsplit : riemannCurvature F₁ x ξ u - riemannCurvature F₀ x ξ u =
      ((2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F₁ z ξ) x u -
        (2 : ℝ) • fderiv ℝ (fun z ↦ sprayCoeff F₀ z ξ) x u) +
      -(fderiv ℝ (fun z ↦ nonlinearConn F₁ z ξ) x ξ u -
        fderiv ℝ (fun z ↦ nonlinearConn F₀ z ξ) x ξ u) +
      ((2 : ℝ) • berwaldConn F₁ x ξ (sprayCoeff F₁ x ξ) u -
        (2 : ℝ) • berwaldConn F₀ x ξ (sprayCoeff F₀ x ξ) u) +
      -(nonlinearConn F₁ x ξ (nonlinearConn F₁ x ξ u) -
        nonlinearConn F₀ x ξ (nonlinearConn F₀ x ξ u)) := by
    simp only [riemannCurvature_apply]; abel
  have hS : fderiv ℝ (dPy x) ξ (sprayCoeff F₀ x ξ) u =
      (1 / 2 : ℝ) * fderiv ℝ (fun w ↦ fderiv ℝ (P x) w u) ξ (nonlinearConn F₀ x ξ ξ) := by
    rw [hF₀.nonlinearConn_apply_self hU hx hξ, map_smul, smul_eq_mul,
      fderiv_eval hd_dPy_y u (sprayCoeff F₀ x ξ)]; ring
  have hN0 : fderiv ℝ (P x) ξ (nonlinearConn F₀ x ξ ξ) = 2 * fderiv ℝ (P x) ξ (sprayCoeff F₀ x ξ) :=
    by rw [hF₀.nonlinearConn_apply_self hU hx hξ, map_smul, smul_eq_mul]
  rw [hsplit, hT1, hT2, hT3, hT4, hS, hN0]; simp only [dPy, smul_add, sub_smul]; module

end ProjectiveFlatness

/-! ### 3. Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin n)`, `landsbergCurvature` of the Euclidean metric vanishes. -/
theorem landsbergCurvature_euclidean {n : ℕ} (x y u v w : EuclideanSpace ℝ (Fin n)) :
    landsbergCurvature (fun (_ z : EuclideanSpace ℝ (Fin n)) ↦ ‖z‖) x y u v w = 0 := by
  rw [landsbergCurvature_apply, berwaldCurvature_euclidean]; simp

/-- The Euclidean metric is a Landsberg metric on any domain `U`. -/
theorem isLandsbergMetricOn_euclidean {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsLandsbergMetricOn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) U :=
  fun _ _ _ _ u v w ↦ landsbergCurvature_euclidean _ _ u v w

/-- The Euclidean metric is a Berwald metric on any domain `U`. -/
theorem isBerwaldMetricOn_euclidean {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsBerwaldMetricOn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) U :=
  ⟨0, fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun y _ ↦ by simp [sprayCoeff_euclidean]⟩⟩

/-- The Euclidean metric is a Douglas metric on any domain `U`. -/
theorem isDouglasMetricOn_euclidean {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsDouglasMetricOn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) U :=
  (isBerwaldMetricOn_euclidean U).isDouglasMetricOn

/-- The Euclidean metric is projectively flat on any open domain `U`. -/
theorem isProjectivelyFlatOn_euclidean {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) : IsProjectivelyFlatOn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) U :=
  (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU
    ⟨isSmoothFinslerMetric_euclidean.1.mono (prod_subset_prod_left (subset_univ U)),
      fun _ _ ↦ isMinkowskiNorm_norm⟩).mpr
    ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ by simp [sprayCoeff_euclidean]⟩

/-- The Euclidean metric is locally projectively flat on any open domain `U`. -/
theorem isLocallyProjectivelyFlatOn_euclidean {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) :
    IsLocallyProjectivelyFlatOn (fun (_ y : EuclideanSpace ℝ (Fin n)) ↦ ‖y‖) U :=
  (isProjectivelyFlatOn_euclidean hU).isLocallyProjectivelyFlatOn hU

/-- Non-zero constant curvature witness: the Beltrami--Klein metric on the open unit ball
`Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin n)` has constant sectional curvature `-1` and is
projectively flat on `Metric.ball 0 1`. -/
theorem isConstantSectionalCurvatureRiemannianOn_beltrami {n : ℕ} :
    let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
      (1 - ‖x‖ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((1 - ‖x‖ ^ 2) ^ 2)⁻¹ • Matrix.of fun i j ↦ x i * x j
    IsConstantSectionalCurvatureRiemannianOn A (Metric.ball 0 1) (-1) ∧
      IsProjectivelyFlatOn (fun x y ↦ riemannianNorm (A x) y) (Metric.ball 0 1) := by
  intro A; let U : Set (Euc n) := Metric.ball 0 1; have hU : IsOpen U := Metric.isOpen_ball
  let s : Euc n → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hs_pos : ∀ x ∈ U, 0 < s x := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    nlinarith [norm_nonneg x]
  have hinner : ∀ u v : Euc n, ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hA_bil : ∀ z u v : Euc n, u.ofLp ⬝ᵥ (A z *ᵥ v.ofLp) =
      (s z)⁻¹ * ⟪u, v⟫ + ((s z) ^ 2)⁻¹ * ⟪z, u⟫ * ⟪z, v⟫ := fun z u v ↦ by
    have hmv : ∀ i : Fin n, (A z *ᵥ v.ofLp) i = (s z)⁻¹ * v i + ((s z) ^ 2)⁻¹ * z i * ⟪z, v⟫ :=
      fun i ↦ by
        simp only [mulVec, dotProduct, A, s, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_boole, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hinner]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, hmv, mul_add, Finset.sum_add_distrib, hinner]; congr 1
    · simp only [mul_left_comm (u _), ← Finset.mul_sum]
    · simp_rw [show ∀ i : Fin n, u.ofLp i * ((s z ^ 2)⁻¹ * z.ofLp i * ∑ j, z.ofLp j * v.ofLp j) =
        ((s z ^ 2)⁻¹ * (z.ofLp i * u.ofLp i)) * ∑ j, z.ofLp j * v.ofLp j from fun _ ↦ by ring,
        ← Finset.sum_mul, ← Finset.mul_sum]
  have hA_pd : ∀ x ∈ U, (A x).PosDef := fun x hx ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [A, Matrix.one_apply, eq_comm, mul_comm]
    · have hy_ne : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
      simpa only [star_trivial, WithLp.ofLp_toLp, hA_bil x (WithLp.toLp 2 v) (WithLp.toLp 2 v),
        real_inner_self_eq_norm_sq, mul_assoc, ← sq] using add_pos_of_pos_of_nonneg
        (mul_pos (inv_pos.mpr (hs_pos x hx)) (sq_pos_of_pos (norm_pos_iff.mpr hy_ne)))
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg (s x))) (sq_nonneg ⟪x, WithLp.toLp 2 v⟫))
  have hs_cd : ContDiffOn ℝ ∞ s U := contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn
  have hA_cd : ContDiffOn ℝ ∞ A U :=
    ((hs_cd.inv fun x hx ↦ (hs_pos x hx).ne').smul contDiffOn_const).add
      (((hs_cd.pow 2).inv fun x hx ↦ (sq_pos_of_pos (hs_pos x hx)).ne').smul
        (contDiffOn_matrix_of fun i j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).contDiffOn))
  let F : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  have hF := isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd
  have hF_eucl : IsSmoothFinslerMetricOn (fun (_ y : Euc n) ↦ ‖y‖) U :=
    ⟨isSmoothFinslerMetric_euclidean.1.mono (prod_subset_prod_left (subset_univ U)),
      fun _ _ ↦ isMinkowskiNorm_norm⟩
  let P : Euc n → Euc n → ℝ := fun x ξ ↦ ⟪x, ξ⟫ / s x
  have hP_cd : ContDiffOn ℝ ∞ (Function.uncurry P) (U ×ˢ ({0}ᶜ : Set _)) :=
    (contDiff_inner (𝕜 := ℝ)).contDiffOn.div (hs_cd.comp contDiffOn_fst fun _ hp ↦ hp.1)
      fun _ hp ↦ (hs_pos _ hp.1).ne'
  have hP_hom : ∀ x ∈ U, LorentzFinsler.IsPosHomogeneousOn 1 ({0}ᶜ : Set _) (P x) :=
    fun _ _ _ _ _ _ ↦ by simp only [P, real_inner_smul_right, Real.rpow_one, smul_eq_mul]; ring
  have hs_fd : ∀ z ∈ U, HasFDerivAt s ((-2 : ℝ) • innerSL ℝ z) z := fun z _ ↦
    ((hasFDerivAt_const (1 : ℝ) z).sub (hasFDerivAt_id z).norm_sq).congr_fderiv (by ext v; simp)
  have hs_inv_d : ∀ z ∈ U, HasFDerivAt (fun q ↦ (s q)⁻¹)
      (((2 : ℝ) * ((s z) ^ 2)⁻¹) • innerSL ℝ z) z := fun z hz ↦
    ((hasDerivAt_inv (hs_pos z hz).ne').comp_hasFDerivAt z (hs_fd z hz)).congr_fderiv
      (by ext v; simp [smul_apply, smul_eq_mul]; ring)
  have hhs_eq : ∀ z ∈ U, ∀ w : Euc n, halfSq (F z) w =
      (1 / 2 : ℝ) * ((s z)⁻¹ * ‖w‖ ^ 2 + ((s z) ^ 2)⁻¹ * ⟪z, w⟫ ^ 2) := fun z hz w ↦ by
    rw [halfSq_apply, sq_riemannianNorm (hA_pd z hz).posSemidef w, hA_bil,
      real_inner_self_eq_norm_sq]; ring
  have hg_val : ∀ x ∈ U, ∀ ξ u v : Euc n, fundamentalTensor (F x) ξ u v =
      (s x)⁻¹ * ⟪u, v⟫ + ((s x) ^ 2)⁻¹ * ⟪x, u⟫ * ⟪x, v⟫ := fun x hx ξ u v ↦ by
    rw [← hA_bil x u v, ← fundamentalMatrix_riemannianNorm (hA_pd x hx) ξ,
      dotProduct_mulVec_fundamentalMatrix_bilinear, WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hG_eq : ∀ x ∈ U, ∀ ξ ≠ 0, sprayCoeff F x ξ = P x ξ • ξ := fun x hx ξ hξ ↦ by
    have hFx := hF.2 x hx
    have hs_inv2_d : HasFDerivAt (fun q ↦ ((s q) ^ 2)⁻¹)
        (((4 : ℝ) * ((s x) ^ 3)⁻¹) • innerSL ℝ x) x :=
      ((hasDerivAt_inv (sq_pos_of_pos (hs_pos x hx)).ne').comp_hasFDerivAt x
        ((hs_fd x hx).pow 2)).congr_fderiv <| by
          ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
          field_simp [(hs_pos x hx).ne']; ring
    have hpos_eq : ∀ w : Euc n, posDerivHalfSq F x ξ w = ((s x) ^ 2)⁻¹ * ⟪x, w⟫ * ‖ξ‖ ^ 2 +
        2 * ((s x) ^ 3)⁻¹ * ⟪x, w⟫ * ⟪x, ξ⟫ ^ 2 + ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪w, ξ⟫ := fun w ↦ by
      have hiz : HasFDerivAt (fun z ↦ ⟪ξ, z⟫ ^ 2) ((2 * ⟪x, ξ⟫) • innerSL ℝ ξ) x :=
        (((innerSL ℝ ξ).hasFDerivAt (x := x)).pow 2).congr_fderiv <| by
          ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
          change 2 * ⟪ξ, x⟫ ^ (2 - 1) * (innerSL ℝ ξ v) = _; rw [real_inner_comm x ξ]; ring
      rw [posDerivHalfSq_apply, fderiv_congr_nhds (hU.mem_nhds hx)
        ((((hs_inv_d x hx).mul_const (‖ξ‖ ^ 2)).add (hs_inv2_d.mul hiz)).const_mul (1 / 2 : ℝ))
        fun z hz ↦ by simp only [Pi.add_apply, Pi.mul_apply, hhs_eq z hz ξ, real_inner_comm z ξ]]
      simp only [smul_apply, add_apply, smul_eq_mul]
      change (1 / 2 : ℝ) * (‖ξ‖ ^ 2 * (2 * (s x ^ 2)⁻¹ * ⟪x, w⟫) + ((s x ^ 2)⁻¹ *
        (2 * ⟪x, ξ⟫ * ⟪ξ, w⟫) + ⟪ξ, x⟫ ^ 2 * (4 * (s x ^ 3)⁻¹ * ⟪x, w⟫))) = _
      rw [real_inner_comm ξ x, real_inner_comm ξ w]; ring
    have hvel_eq : ∀ z ∈ U, velDerivHalfSq F z ξ =
        (s z)⁻¹ • innerSL ℝ ξ + (((s z) ^ 2)⁻¹ * ⟪ξ, z⟫) • innerSL ℝ z := fun z hz ↦ by
      have hfd := (((((hasFDerivAt_id ξ).norm_sq).const_mul (s z)⁻¹).add
        ((((innerSL ℝ z).hasFDerivAt (x := ξ)).pow 2).const_mul ((s z) ^ 2)⁻¹)).const_mul
        (1 / 2 : ℝ)).fderiv
      rw [velDerivHalfSq_def, show halfSq (F z) = fun w ↦
        (1 / 2 : ℝ) * ((s z)⁻¹ * ‖w‖ ^ 2 + ((s z) ^ 2)⁻¹ * ⟪z, w⟫ ^ 2) from funext (hhs_eq z hz)]
      refine hfd.trans (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq]
      change (1 / 2 : ℝ) * ((s z)⁻¹ * (2 * ⟪ξ, v⟫) +
        (s z ^ 2)⁻¹ * (2 * ⟪z, ξ⟫ ^ (2 - 1) * ⟪z, v⟫)) = _; rw [real_inner_comm z ξ]; simp; ring
    have hDx_vel : ∀ w : Euc n, fderiv ℝ (fun z ↦ velDerivHalfSq F z ξ) x ξ w =
        3 * ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪ξ, w⟫ + 4 * ((s x) ^ 3)⁻¹ * ⟪x, ξ⟫ ^ 2 * ⟪x, w⟫ +
          ((s x) ^ 2)⁻¹ * ‖ξ‖ ^ 2 * ⟪x, w⟫ := fun w ↦ by
      rw [fderiv_congr_nhds (hU.mem_nhds hx) (((hs_inv_d x hx).smul_const (innerSL ℝ ξ)).add
        ((hs_inv2_d.mul ((innerSL ℝ ξ).hasFDerivAt (x := x))).smul
          ((innerSL ℝ (E := Euc n)).hasFDerivAt (x := x)))) fun z hz ↦ hvel_eq z hz]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      change 2 * (s x ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪ξ, w⟫ + (((s x ^ 2)⁻¹ * ⟪ξ, x⟫) * ⟪ξ, w⟫ +
        ((s x ^ 2)⁻¹ * ⟪ξ, ξ⟫ + ⟪ξ, x⟫ * (4 * (s x ^ 3)⁻¹ * ⟪x, ξ⟫)) * ⟪x, w⟫) = _
      rw [real_inner_self_eq_norm_sq, real_inner_comm ξ x]; ring
    have hrhs : ∀ w : Euc n, sprayRHS F x ξ w =
        fundamentalTensor (F x) ξ ((2 : ℝ) • (P x ξ • ξ)) w := fun w ↦ by
      rw [sprayRHS_apply, hDx_vel w, hpos_eq w]; simp only [map_smul, smul_apply, smul_eq_mul,
        hg_val x hx ξ ξ w, P, real_inner_comm w ξ]; field_simp [(hs_pos x hx).ne']; ring
    have hdiff : (2 : ℝ) • sprayCoeff F x ξ - (2 : ℝ) • (P x ξ • ξ) = 0 := by_contra fun h0 ↦
      (hFx.fundamentalTensor_pos hξ h0).ne' <| by
        have hsp := fundamentalTensor_two_smul_sprayCoeff (F := F) hFx hξ
        change fundamentalTensor (F x) ξ ((2 : ℝ) • sprayCoeff F x ξ - (2 : ℝ) • (P x ξ • ξ))
          ((2 : ℝ) • sprayCoeff F x ξ - (2 : ℝ) • (P x ξ • ξ)) = 0
        simp only [map_sub, sub_apply, hsp, hrhs, sub_self]
    have h1 := congrArg ((1 / 2 : ℝ) • ·) (sub_eq_zero.mp hdiff)
    conv at h1 => lhs; rw [smul_smul]
    conv at h1 => rhs; rw [smul_smul]
    rwa [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at h1
  refine ⟨fun x hx ξ hξ u ↦ ?_, (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU hF).mpr
    ⟨P, hG_eq⟩⟩
  have hrc := riemannCurvature_of_spray_add_smul hU hF_eucl hF hP_cd hP_hom
    (fun z hz w hw ↦ by rw [sprayCoeff_euclidean, zero_add, hG_eq z hz w hw]) hx hξ u
  rw [riemannCurvature_euclidean, zero_apply, sub_zero, nonlinearConn_euclidean] at hrc
  simp only [zero_apply, map_zero, sub_zero] at hrc
  have hPx : ∀ v : Euc n, fderiv ℝ (fun z ↦ P z ξ) x v =
      ⟪v, ξ⟫ * (s x)⁻¹ + 2 * ⟪x, ξ⟫ * ⟪x, v⟫ * ((s x) ^ 2)⁻¹ := fun v ↦ by
    rw [show (fun z ↦ P z ξ) = fun z ↦ (innerSL ℝ ξ z) * (s z)⁻¹ from funext fun z ↦ by
      simp [P, div_eq_mul_inv, real_inner_comm]]
    refine (DFunLike.congr_fun ((((innerSL ℝ ξ).hasFDerivAt (x := x)).mul
      (hs_inv_d x hx)).fderiv) v).trans ?_
    change ⟪ξ, x⟫ * (2 * (s x ^ 2)⁻¹ * ⟪x, v⟫) + (s x)⁻¹ * ⟪ξ, v⟫ = _
    rw [real_inner_comm ξ x, real_inner_comm ξ v]; ring
  have hPy : ∀ z ∈ U, fderiv ℝ (P z) ξ = (s z)⁻¹ • innerSL ℝ z := fun z _ ↦ by
    rw [show P z = fun w ↦ (s z)⁻¹ * ((innerSL ℝ z) w) from funext fun w ↦ by
      dsimp only [P]; rw [div_eq_mul_inv, mul_comm]; rfl]
    exact (((innerSL ℝ z).hasFDerivAt (x := ξ)).const_mul (s z)⁻¹).fderiv.trans
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_apply])
  have hDxy : fderiv ℝ (fun z ↦ fderiv ℝ (P z) ξ u) x ξ =
      2 * ⟪x, ξ⟫ * ⟪x, u⟫ * ((s x) ^ 2)⁻¹ + ⟪ξ, u⟫ * (s x)⁻¹ := by
    rw [fderiv_congr_nhds (hU.mem_nhds hx) ((hs_inv_d x hx).mul
      ((innerSL ℝ u).hasFDerivAt (x := x))) fun z hz ↦ by
        change fderiv ℝ (P z) ξ u = (s z)⁻¹ * ⟪u, z⟫; rw [hPy z hz, real_inner_comm]; rfl]
    change (s x)⁻¹ * ⟪u, ξ⟫ + ⟪u, x⟫ * (2 * (s x ^ 2)⁻¹ * ⟪x, ξ⟫) = _
    rw [real_inner_comm u ξ, real_inner_comm u x]; ring
  have hFsq : F x ξ ^ 2 = (s x)⁻¹ * ‖ξ‖ ^ 2 + ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ ^ 2 := by
    rw [sq_riemannianNorm (hA_pd x hx).posSemidef ξ, hA_bil, real_inner_self_eq_norm_sq]; ring
  rw [hrc, hPx ξ, hPx u, hDxy, show fderiv ℝ (P x) ξ u = (s x)⁻¹ * ⟪x, u⟫ by rw [hPy x hx]; rfl,
    real_inner_self_eq_norm_sq, hFsq, hg_val x hx ξ ξ u, real_inner_comm u ξ]
  simp only [P, div_eq_mul_inv, neg_smul, smul_sub, sub_smul, add_smul, ← inv_pow]
  ext i; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Separating witness between `IsLocallyProjectivelyFlatOn` and `IsProjectivelyFlatOn`:
pulling back the Euclidean metric on `ℝ²` along `ψ(x₀, x₁) = (x₀, x₁ - x₀²)` produces a smooth
Finsler metric on `Set.univ` that is locally projectively flat yet not projectively flat. -/
theorem isLocallyProjectivelyFlat_not_projectivelyFlat_parabola :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsSmoothFinslerMetric F ∧ IsLocallyProjectivelyFlatOn F Set.univ ∧
        ¬ IsProjectivelyFlatOn F Set.univ := by
  let φ : Euc 2 → Euc 2 := fun y ↦ !₂[y 0, y 1 + y 0 ^ 2]
  let ψ : Euc 2 → Euc 2 := fun x ↦ !₂[x 0, x 1 - x 0 ^ 2]
  let F : Euc 2 → Euc 2 → ℝ := pullback ψ (fun _ w ↦ ‖w‖)
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hφ_cd : ContDiff ℝ ∞ φ := (toLpCLM 2).contDiff.comp <|
    contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨p0.contDiff, p1.contDiff.add (p0.contDiff.pow 2)⟩)
  have hψ_cd : ContDiff ℝ ∞ ψ := (toLpCLM 2).contDiff.comp <|
    contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨p0.contDiff, p1.contDiff.sub (p0.contDiff.pow 2)⟩)
  have hψφ : ∀ y, ψ (φ y) = y := fun y ↦ by ext i; fin_cases i <;> simp [φ, ψ]
  have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by ext i; fin_cases i <;> simp [φ, ψ]
  have hcomp_id : ∀ f g : Euc 2 → Euc 2, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ z, f (g z) = z) → ∀ z, (fderiv ℝ f (g z)).comp (fderiv ℝ g z) =
        ContinuousLinearMap.id ℝ _ := fun f g hf hg hfg z ↦ by
    rw [← ((hf.differentiable (by simp) (g z)).hasFDerivAt.comp z
      (hg.differentiable (by simp) z).hasFDerivAt).fderiv,
      show f ∘ g = fun x ↦ x from funext hfg, fderiv_fun_id]
  have hF := isSmoothFinslerMetric_euclidean.pullback isOpen_univ (mapsTo_univ _ _) hψ_cd.contDiffOn
    fun x _ ↦ ⟨hψ_cd.differentiable (by simp) x, fun u v huv ↦ by
      simpa only [← ContinuousLinearMap.comp_apply, hcomp_id φ ψ hφ_cd hψ_cd hφψ x,
        ContinuousLinearMap.id_apply] using congrArg (fderiv ℝ φ (ψ x)) huv⟩
  have hpb : pullback φ F = fun _ w ↦ ‖w‖ := by
    ext y w; dsimp only [F]; rw [pullback_apply, pullback_apply]
    change ‖((fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y)) w‖ = ‖w‖
    rw [hcomp_id ψ φ hψ_cd hφ_cd hψφ y, ContinuousLinearMap.id_apply]
  refine ⟨F, hF, fun x _ ↦ ⟨Set.univ, Set.univ, φ, ψ, isOpen_univ, isOpen_univ, mem_univ x,
    Subset.rfl, mapsTo_univ _ _, mapsTo_univ _ _, fun y _ ↦ hψφ y, fun z _ ↦ hφψ z,
    hφ_cd.contDiffOn, hψ_cd.contDiffOn,
    by rw [hpb]; exact isProjectivelyFlatOn_euclidean isOpen_univ⟩, fun hpf ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := (isProjectivelyFlatOn_iff_sprayCoeff_collinear isOpen_univ hF).mp hpf
  let e₀ : Euc 2 := basisVec 0; let e₁ : Euc 2 := basisVec 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀] at this
  have hψ_fd : ∀ x v, fderiv ℝ ψ x v = !₂[v 0, v 1 - 2 * x 0 * v 0] := fun x v ↦ by
    have h1 : HasFDerivAt (fun z : Euc 2 ↦ z 1 - z 0 ^ 2) (p1 - (2 * x 0) • p0) x :=
      (p1.hasFDerivAt.sub ((p0.hasFDerivAt (x := x)).pow 2)).congr_fderiv (by ext w; simp [p0, p1])
    have hpi : HasFDerivAt (fun z : Euc 2 ↦ ![z 0, z 1 - z 0 ^ 2])
        (ContinuousLinearMap.pi ![p0, p1 - (2 * x 0) • p0]) x :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [p0.hasFDerivAt, h1]
    rw [show ψ = toLpCLM 2 ∘ fun z ↦ ![z 0, z 1 - z 0 ^ 2] from rfl,
      ((toLpCLM 2).hasFDerivAt.comp x hpi).fderiv]; ext i; fin_cases i <;> rfl
  have hhs : ∀ z w, halfSq (F z) w = (1 / 2 : ℝ) * (w 0 ^ 2 + (w 1 - 2 * z 0 * w 0) ^ 2) :=
    fun z w ↦ by dsimp only [F]; rw [halfSq_apply, pullback_apply, hψ_fd z w,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hg0 : fundamentalMatrix (F 0) e₀ = 1 := by
    rw [show F 0 = fun w ↦ ‖w‖ from funext fun w ↦ (by
      dsimp only [F]; rw [pullback_apply, hψ_fd 0 w]; congr 1; ext i; fin_cases i <;> simp),
      fundamentalMatrix_norm]
  have hpos0 : posDerivHalfSq F 0 e₀ = 0 := by
    have h0 : HasFDerivAt (fun z : Euc 2 ↦ (1 / 2 : ℝ) + 2 * z 0 ^ 2) 0 0 :=
      ((hasFDerivAt_const (1 / 2 : ℝ) (0 : Euc 2)).add
        (((p0.hasFDerivAt (x := (0 : Euc 2))).pow 2).const_mul 2)).congr_fderiv
        (by ext w; simp [p0])
    rw [posDerivHalfSq_def, show (fun z ↦ halfSq (F z) e₀) = fun z ↦ (1 / 2 : ℝ) + 2 * z 0 ^ 2
      from funext fun z ↦ by rw [hhs z e₀]; simp [e₀]; ring, h0.fderiv]
  have hvel : ∀ z, velDerivHalfSq F z e₀ = p0 + (-2 * z 0) • (p1 - (2 * z 0) • p0) := fun z ↦ by
    have hsq := (((p0.hasFDerivAt (x := e₀)).pow 2).add
      ((p1.hasFDerivAt.sub ((p0.hasFDerivAt (x := e₀)).const_mul (2 * z 0))).pow 2)).const_mul
      (1 / 2 : ℝ)
    change HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * (w 0 ^ 2 + (w 1 - 2 * z 0 * w 0) ^ 2)) _ e₀ at hsq
    rw [velDerivHalfSq_def, show halfSq (F z) = fun w ↦
      (1 / 2 : ℝ) * (w 0 ^ 2 + (w 1 - 2 * z 0 * w 0) ^ 2) from funext (hhs z), hsq.fderiv]
    ext w; simp [e₀, p0, p1, smul_eq_mul]; ring
  have hDx_vel : fderiv ℝ (fun z ↦ velDerivHalfSq F z e₀) 0 e₀ e₁ = -2 := by
    have hd_sq : HasFDerivAt (fun z : Euc 2 ↦ 4 * z 0 ^ 2) 0 (0 : Euc 2) :=
      (((p0.hasFDerivAt (x := (0 : Euc 2))).pow 2).const_mul (4 : ℝ)).congr_fderiv
        (by ext w; simp [p0])
    have hfd := ((hasFDerivAt_const p0 (0 : Euc 2)).add
      (((p0.hasFDerivAt (x := (0 : Euc 2))).const_mul (-2 : ℝ)).smul_const p1)).add
      (hd_sq.smul_const p0)
    change HasFDerivAt (fun z : Euc 2 ↦ p0 + (-2 * z 0) • p1 + (4 * z 0 ^ 2) • p0) _ 0 at hfd
    rw [show (fun z ↦ velDerivHalfSq F z e₀) = fun z ↦ (p0 + (-2 * z 0) • p1) + (4 * z 0 ^ 2) • p0
      from funext fun z ↦ by
        ext w; rw [hvel z]; simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]; ring,
      hfd.fderiv]; simp [e₀, e₁, p0, p1]
  have hsp1 : sprayCoeff F 0 e₀ 1 = -1 := by
    rw [sprayCoeff_apply, hg0, Fin.sum_univ_two, inv_one]; simp only [Fin.isValue,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add, sprayRHS_apply,
      hpos0, zero_apply, sub_zero]
    change (1 / 2 : ℝ) * fderiv ℝ (fun z ↦ velDerivHalfSq F z e₀) 0 e₀ e₁ = -1
    rw [hDx_vel]; norm_num
  have h1 := congrArg (fun v : Euc 2 ↦ v 1) (hμ 0 (mem_univ 0) e₀ he₀)
  simp only [PiLp.smul_apply, smul_eq_mul] at h1
  have he₀1 : e₀ 1 = 0 := by simp [e₀, basisVec, EuclideanSpace.single]
  rw [hsp1, he₀1, mul_zero] at h1; norm_num at h1

end Witnesses

end FinslerGeometry
