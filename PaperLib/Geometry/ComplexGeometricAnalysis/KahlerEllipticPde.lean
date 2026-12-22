/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger

import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Inverse
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic

/-!
# Global Smooth Elliptic Regularity and Kähler Elliptic Solver

On a closed smooth Riemannian manifold, weak `H¹` solutions of `-Δ u + V u = f` with smooth
potential `V` and smooth right-hand side `f` have global smooth classical representatives.
Specializing to a compact Kähler manifold `(M, σ)` yields a maximum-principle `C⁰` bound and a
global smooth solver for the general elliptic equation `c Δ_{g_σ} u - V u = f` (`c > 0`, `V > 0`).
All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Geometry.Riemannian.exists_smooth_of_weak_elliptic`:
  smooth regularity for weak `H¹` solutions of `-Δ u + V u = f` on a closed smooth Riemannian
  manifold.
- `PaperLib.Geometry.Kahler.abs_le_of_kahlerLaplacian_sub_mul`,
  `PaperLib.Geometry.Kahler.abs_le_of_kahlerLaplacian_sub`:
  maximum-principle `C⁰` bounds for `c Δ_{g_σ} v - V v` (`c ≥ 0`, `V > 0` or `V ≥ m > 0`).
- `PaperLib.Geometry.Kahler.existsUnique_smooth_kahlerLaplacian_sub_eq`:
  global smooth solver for `c Δ_{g_σ} u - V u = f` (`c > 0`, `V > 0`).
-/

noncomputable section

open Bundle FiberBundle Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace PaperLib.Geometry.Riemannian

/-! ### Part 1: Global smooth regularity on closed smooth Riemannian manifolds -/

section GlobalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Global smooth elliptic regularity on a closed smooth Riemannian manifold.**
If `w ∈ H¹(M)` solves `D(w, v) = ∫_M (f - V w) v dV` for all `v ∈ H¹(M)` with smooth `V, f`,
then `w` has a global smooth representative `u : C^∞⟮I, M; ℝ⟯` satisfying `-Δ u + V u = f`
classically at every point of `M`. -/
public theorem exists_smooth_of_weak_elliptic (V f : C^∞⟮I, M; ℝ⟯) (w : SobolevH1 I M)
    (hw : ∀ v : SobolevH1 I M,
      SobolevH1.dirichletForm w v =
        ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp v x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      SobolevH1.toLp w =ᵐ[riemannianVolume I M] u ∧
        ∀ x : M, -laplaceBeltrami I u x + V x * u x = f x := by
  have hw' (φ : C^∞⟮I, M; ℝ⟯) :
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth φ) +
          ∫ x, V x * SobolevH1.toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, f x * φ x ∂riemannianVolume I M := by
    have h := hw (SobolevH1.ofSmooth φ)
    have hrhs :
        ∫ x, (f x - V x * SobolevH1.toLp w x) * SobolevH1.toLp (SobolevH1.ofSmooth φ) x
            ∂riemannianVolume I M =
          ∫ x, (f x - V x * SobolevH1.toLp w x) * φ x ∂riemannianVolume I M :=
      integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ by
        dsimp only; rw [hx])
    have hfφ : Integrable (fun x ↦ f x * φ x) (riemannianVolume I M) :=
      ((map_continuous f).mul (map_continuous φ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hVφ : Integrable (fun x ↦ V x * SobolevH1.toLp w x * φ x) (riemannianVolume I M) := by
      have h2 := (Lp.memLp (SobolevH1.toLp w)).integrable_mul
        (((map_continuous V).mul (map_continuous φ)).memLp_of_hasCompactSupport (p := 2)
          (HasCompactSupport.of_compactSpace _))
      refine h2.congr (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      ring
    rw [hrhs] at h
    simp_rw [sub_mul] at h
    rw [integral_sub hfφ hVφ] at h
    linarith
  obtain ⟨u, hu_eq, hu_pde⟩ :=
    SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
      V.contMDiff f.contMDiff hw'
  exact ⟨u, hu_eq ▸ SobolevH1.toLp_ofSmooth_ae_eq u, hu_pde⟩

end GlobalRegularity

end PaperLib.Geometry.Riemannian

/-! ### Part 2: Maximum principle and smooth solver for `c Δ_{g_σ} u - V u = f` -/

namespace PaperLib.Geometry.Kahler

section KahlerSolvers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **Maximum-principle `C⁰` bound** for `c Δ_{g_σ} v - V v` with `V > 0`: if `0 ≤ c` and
`|c Δ_{g_σ} v x - V x * v x| ≤ K * V x` everywhere on compact `M`, then `|v x| ≤ K`. -/
public theorem abs_le_of_kahlerLaplacian_sub_mul {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 ≤ c) {V : M → ℝ} (hV : ∀ x : M, 0 < V x)
    {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) {K : ℝ}
    (hK : ∀ x : M, |c * hσ.kahlerLaplacian v x - V x * v x| ≤ K * V x) (x : M) :
    |v x| ≤ K := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hΔ_eq (y : M) : hσ.kahlerLaplacian v y = laplaceBeltrami 𝓘(ℝ, E) v y :=
    hσ.kahlerLaplacian_eq_laplaceBeltrami v y
  have : Nonempty M := ⟨x⟩
  obtain ⟨xmax, hxmax, hmax_Δ⟩ := exists_forall_ge_and_laplaceBeltrami_nonpos (I := 𝓘(ℝ, E)) hv
  obtain ⟨xmin, hxmin, hmin_Δ⟩ := exists_forall_le_and_laplaceBeltrami_nonneg (I := 𝓘(ℝ, E)) hv
  have hupper : v x ≤ K := by
    have h1 := (abs_le.mp (hK xmax)).1
    rw [hΔ_eq] at h1
    have hmul : V xmax * v xmax ≤ V xmax * K := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc hmax_Δ]
    exact (hxmax x).trans (le_of_mul_le_mul_left hmul (hV xmax))
  have hlower : -K ≤ v x := by
    have h1 := (abs_le.mp (hK xmin)).2
    rw [hΔ_eq] at h1
    have hmul : V xmin * (-K) ≤ V xmin * v xmin := by
      nlinarith [mul_nonneg hc hmin_Δ]
    exact (le_of_mul_le_mul_left hmul (hV xmin)).trans (hxmin x)
  exact abs_le.mpr ⟨hlower, hupper⟩

omit [T2Space M] in
/-- **Maximum-principle `C⁰` bound** for `c Δ_{g_σ} v - V v` with `0 < m ≤ V`: if `0 ≤ c` and
`|c Δ_{g_σ} v x - V x * v x| ≤ K` everywhere on compact `M`, then `|v x| ≤ K / m`. -/
public theorem abs_le_of_kahlerLaplacian_sub {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {c : ℝ} (hc : 0 ≤ c) {V : M → ℝ} {m : ℝ} (hm : 0 < m)
    (hV : ∀ x : M, m ≤ V x) {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) {K : ℝ}
    (hK : ∀ x : M, |c * hσ.kahlerLaplacian v x - V x * v x| ≤ K) (x : M) :
    |v x| ≤ K / m := by
  refine abs_le_of_kahlerLaplacian_sub_mul hσ hc (fun y ↦ hm.trans_le (hV y)) hv (fun y ↦ ?_) x
  have hK_nonneg : 0 ≤ K := (abs_nonneg _).trans (hK y)
  calc |c * hσ.kahlerLaplacian v y - V y * v y|
      ≤ K := hK y
    _ = (K / m) * m := by field_simp [hm.ne']
    _ ≤ (K / m) * V y := mul_le_mul_of_nonneg_left (hV y) (div_nonneg hK_nonneg hm.le)

/-- **Global smooth solver for `c Δ_{g_σ} u - V u = f`** on a compact connected Kähler
manifold for any scalar `c > 0` and smooth positive potential `V > 0`. -/
public theorem existsUnique_smooth_kahlerLaplacian_sub_eq [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {c : ℝ} (hc : 0 < c) (V : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hV : ∀ x : M, 0 < V x)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃! u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M, c * hσ.kahlerLaplacian u x - V x * u x = f x := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let Vc : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x ↦ c⁻¹ * V x, contMDiff_const.mul V.contMDiff⟩
  let fc : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x ↦ (-c⁻¹) * f x, contMDiff_const.mul f.contMDiff⟩
  have hVc₀ : ∀ x : M, 0 ≤ Vc x := fun x ↦ mul_nonneg (inv_nonneg.mpr hc.le) (hV x).le
  have hVc_ne : ∃ x : M, Vc x ≠ 0 := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    exact ⟨x₀, (mul_pos (inv_pos.mpr hc) (hV x₀)).ne'⟩
  obtain ⟨u, hu, huniq⟩ := existsUnique_smoothSchrodinger_eq (I := 𝓘(ℝ, E)) hVc₀ hVc_ne fc
  have hiff (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
      c * hσ.kahlerLaplacian w x - V x * w x = f x ↔
        -laplaceBeltrami 𝓘(ℝ, E) w x + Vc x * w x = fc x := by
    rw [hσ.kahlerLaplacian_eq_laplaceBeltrami w x]
    dsimp only [Vc, fc, ContMDiffMap.coeFn_mk]
    have hc_ne : c ≠ 0 := hc.ne'
    constructor <;> intro h
    · calc -laplaceBeltrami 𝓘(ℝ, E) w x + c⁻¹ * V x * w x
          = (-c⁻¹) * (c * laplaceBeltrami 𝓘(ℝ, E) w x - V x * w x) := by
            field_simp [hc_ne]; ring
        _ = (-c⁻¹) * f x := congrArg ((-c⁻¹) * ·) h
    · calc c * laplaceBeltrami 𝓘(ℝ, E) w x - V x * w x
          = (-c) * (-laplaceBeltrami 𝓘(ℝ, E) w x + c⁻¹ * V x * w x) := by
            field_simp [hc_ne]; ring
        _ = (-c) * ((-c⁻¹) * f x) := congrArg ((-c) * ·) h
        _ = f x := by field_simp [hc_ne]
  exact ⟨u, fun x ↦ (hiff u x).mpr (hu x), fun w hw ↦ huniq w fun x ↦ (hiff w x).mp (hw x)⟩

end KahlerSolvers

end PaperLib.Geometry.Kahler
