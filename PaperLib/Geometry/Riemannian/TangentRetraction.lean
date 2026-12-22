/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.SasakiMetric
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic

/-!
# Manifold Retractions and Retraction-Based Distances

This module develops the intrinsic calculus of `C^n` retractions `R : TM → M`, invertible
retraction charts `(U_x, D_x)`, retraction-based distances `dist^R_x(y) = ‖R_x⁻¹(y)‖`, and their
specialization to the Riemannian exponential and logarithm on normal domains.

## Main definitions and results

* `RiemannianGeometry.IsManifoldRetraction`: a `C^n` map `R : TM → M` defined on an open
  neighbourhood `U` of the zero section satisfying `R_x(0_x) = x` and `(dR_x)_{0_x} = id_{T_x M}`.
* `RiemannianGeometry.IsInvertibleRetractionChart` and `RiemannianGeometry.retractionInv`: local
  inverse charts `(U_x, D_x)` for `R_x` and the smooth inverse `R_x⁻¹`.
* `RiemannianGeometry.IsManifoldRetraction.exists_invertibleChart`: existence of an invertible
  retraction chart around `0_x` via the manifold inverse function theorem.
* `RiemannianGeometry.retractionDist`: the retraction-based distance `‖R_x⁻¹(y)‖`, specializing to
  the Riemannian distance and the radial adjoint identity on normal balls.

## References

* P.-A. Absil, R. Mahony, and R. Sepulchre, *Optimization Algorithms on Matrix Manifolds*,
  Princeton University Press, 2008, Ch. 4 and Ch. 8.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, Ch. 3 and Ch. 10.
* Estefanía Loayza-Romero, Benedikt Sibum, Kathrin Welker, *Retraction based regression methods
  on Riemannian manifolds*, arXiv:2606.02116 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Manifold retractions and local inverse charts -/

section ManifoldRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A `C^n` retraction `R : TM → M` on an open neighbourhood `U` of the zero section of `TM`,
satisfying `R_x(0_x) = x` and `(dR_x)_{0_x} = id_{T_x M}` at every `x ∈ M`. -/
structure IsManifoldRetraction (n : WithTop ℕ∞) (R : TangentBundle I M → M)
    (U : Set (TangentBundle I M)) : Prop where
  /-- The domain `U ⊆ TM` is open. -/
  isOpen : IsOpen U
  /-- Every zero tangent vector belongs to `U`. -/
  zero_mem : ∀ x : M, TotalSpace.mk' E x (0 : TangentSpace I x) ∈ U
  /-- `R` is `C^n` on `U`. -/
  contMDiffOn : ContMDiffOn I.tangent I n R U
  /-- `R_x(0_x) = x` for every `x ∈ M`. -/
  apply_zero : ∀ x : M, R (TotalSpace.mk' E x 0) = x
  /-- `(dR_x)_{0_x} = id_{T_x M}` for every `x ∈ M`. -/
  mfderiv_zero : ∀ x : M,
    (mfderiv 𝓘(ℝ, E) I
      (fun v : E ↦ R (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v))) 0).comp
      (tangentSpaceCastModel I x).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (TangentSpace I x)

/-- An invertible retraction chart `(U_x, D_x)` for `R` at `x`: open sets `U_x ⊆ T_x M`
(with `0_x ∈ U_x`) and `D_x ⊆ M` such that `{x} × U_x ⊆ U` and `R_x` restricts to a `C^n`
bijective local diffeomorphism from `U_x` onto `D_x`. When `R_x(0_x) = x`, it follows that
`x ∈ D_x` (`self_mem_target`), and the inverse `R_x⁻¹` is `C^n` on `D_x`
(`contMDiffOn_retractionInv`). -/
structure IsInvertibleRetractionChart (n : WithTop ℕ∞) (R : TangentBundle I M → M)
    (U : Set (TangentBundle I M)) (x : M) (Ux : Set (TangentSpace I x)) (Dx : Set M) : Prop where
  /-- The tangent-space domain `U_x` is open. -/
  isOpen_source : IsOpen Ux
  /-- The manifold image `D_x` is open. -/
  isOpen_target : IsOpen Dx
  /-- `0_x ∈ U_x`. -/
  zero_mem_source : (0 : TangentSpace I x) ∈ Ux
  /-- `{x} × U_x ⊆ U`. -/
  subset_domain : ∀ v ∈ Ux, TotalSpace.mk' E x v ∈ U
  /-- `R_x` maps `U_x` into `D_x`. -/
  mapsTo : MapsTo (fun v : TangentSpace I x ↦ R (TotalSpace.mk' E x v)) Ux Dx
  /-- `R_x` is injective on `U_x`. -/
  injOn : InjOn (fun v : TangentSpace I x ↦ R (TotalSpace.mk' E x v)) Ux
  /-- `R_x` maps `U_x` onto `D_x`. -/
  surjOn : SurjOn (fun v : TangentSpace I x ↦ R (TotalSpace.mk' E x v)) Ux Dx
  /-- `R_x` is a `C^n` local diffeomorphism at every point of `U_x`. -/
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I n
      (fun v : E ↦ R (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v)))
      ((tangentSpaceCastModel I x).symm ⁻¹' Ux)

/-- Local inverse `R_x⁻¹ : M → T_x M` of `R_x` relative to `U_x`. -/
@[expose]
def retractionInv (R : TangentBundle I M → M) (x : M) (Ux : Set (TangentSpace I x)) :
    M → TangentSpace I x :=
  invFunOn (fun v : TangentSpace I x ↦ R (TotalSpace.mk' E x v)) Ux

omit [IsManifold I 1 M] in
/-- Definitional unfolding lemma for `retractionInv`. -/
theorem retractionInv_def (R : TangentBundle I M → M) (x : M) (Ux : Set (TangentSpace I x)) :
    retractionInv R x Ux = invFunOn (fun v : TangentSpace I x ↦ R (TotalSpace.mk' E x v)) Ux :=
  rfl

namespace IsInvertibleRetractionChart

variable {n : WithTop ℕ∞} {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
  {x : M} {Ux : Set (TangentSpace I x)} {Dx : Set M}

omit [IsManifold I 1 M] in
/-- `R_x⁻¹(R_x(v)) = v` for `v ∈ U_x`. -/
theorem retractionInv_apply (h : IsInvertibleRetractionChart n R U x Ux Dx)
    {v : TangentSpace I x} (hv : v ∈ Ux) :
    retractionInv R x Ux (R (TotalSpace.mk' E x v)) = v :=
  h.injOn.leftInvOn_invFunOn hv

omit [IsManifold I 1 M] in
/-- `R_x(R_x⁻¹(y)) = y` for `y ∈ D_x`. -/
theorem apply_retractionInv (h : IsInvertibleRetractionChart n R U x Ux Dx)
    {y : M} (hy : y ∈ Dx) :
    R (TotalSpace.mk' E x (retractionInv R x Ux y)) = y :=
  invFunOn_eq (h.surjOn hy)

omit [IsManifold I 1 M] in
/-- `R_x⁻¹(y) ∈ U_x` for `y ∈ D_x`. -/
theorem retractionInv_mem (h : IsInvertibleRetractionChart n R U x Ux Dx)
    {y : M} (hy : y ∈ Dx) :
    retractionInv R x Ux y ∈ Ux :=
  invFunOn_mem (h.surjOn hy)

omit [IsManifold I 1 M] in
/-- `x ∈ D_x` when `R_x(0_x) = x`. -/
theorem self_mem_target (h : IsInvertibleRetractionChart n R U x Ux Dx)
    (h0 : R (TotalSpace.mk' E x 0) = x) : x ∈ Dx := by
  rw [← h0]
  exact h.mapsTo h.zero_mem_source

omit [IsManifold I 1 M] in
/-- `R_x⁻¹(x) = 0_x` when `R_x(0_x) = x`. -/
theorem retractionInv_self (h : IsInvertibleRetractionChart n R U x Ux Dx)
    (h0 : R (TotalSpace.mk' E x 0) = x) :
    retractionInv R x Ux x = 0 := by
  calc
    retractionInv R x Ux x = retractionInv R x Ux (R (TotalSpace.mk' E x 0)) := by rw [h0]
    _ = 0 := h.retractionInv_apply h.zero_mem_source

omit [IsManifold I 1 M] in
/-- `R_x⁻¹` (read in `E`) is `C^n` on `D_x`. -/
theorem contMDiffOn_retractionInv (h : IsInvertibleRetractionChart n R U x Ux Dx) :
    ContMDiffOn I 𝓘(ℝ, E) n
      (fun y : M ↦ tangentSpaceCastModel I x (retractionInv R x Ux y)) Dx := by
  let fE : E → M := fun v ↦ R (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v))
  let UxE : Set E := (tangentSpaceCastModel I x).symm ⁻¹' Ux
  have hUxE_open : IsOpen UxE :=
    h.isOpen_source.preimage (tangentSpaceCastModel I x).symm.continuous
  have hinjE : InjOn fE UxE := fun u hu v hv huv ↦
    (tangentSpaceCastModel I x).symm.injective (h.injOn hu hv huv)
  have himg : fE '' UxE = Dx := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact h.mapsTo hu
    · intro hy
      obtain ⟨v, hv, rfl⟩ := h.surjOn hy
      exact ⟨tangentSpaceCastModel I x v, by simpa [UxE] using hv, by simp [fE]⟩
  have hinv_eq : EqOn (fun y : M ↦ tangentSpaceCastModel I x (retractionInv R x Ux y))
      (invFunOn fE UxE) Dx := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := h.surjOn hy
    have hvE : tangentSpaceCastModel I x v ∈ UxE := by simpa [UxE] using hv
    have h1 := hinjE.leftInvOn_invFunOn hvE
    have h2 := h.retractionInv_apply hv
    dsimp only
    rw [h2]
    simpa [fE] using h1.symm
  refine ContMDiffOn.congr ?_ hinv_eq
  rw [← himg]
  exact h.isLocalDiffeomorphOn.contMDiffOn_invFunOn hUxE_open hinjE

omit [IsManifold I 1 M] in
/-- `R_x⁻¹` (read in `E`) is differentiable at every `y ∈ D_x` when `1 ≤ n`. -/
theorem mdifferentiableAt_retractionInv (h : IsInvertibleRetractionChart n R U x Ux Dx)
    (hn : 1 ≤ n) {y : M} (hy : y ∈ Dx) :
    MDifferentiableAt I 𝓘(ℝ, E)
      (fun z : M ↦ tangentSpaceCastModel I x (retractionInv R x Ux z)) y := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  exact (h.contMDiffOn_retractionInv.contMDiffAt
    (h.isOpen_target.mem_nhds hy)).mdifferentiableAt hn0

/-- Chain rule: `(dR_x⁻¹)_x = id_{T_x M}` when `1 ≤ n` and `R` is a retraction. -/
theorem mfderiv_retractionInv_self (h : IsInvertibleRetractionChart n R U x Ux Dx)
    (hR : IsManifoldRetraction n R U) (hn : 1 ≤ n) :
    (tangentSpaceCastModel I x).symm.toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E)
          (fun y : M ↦ tangentSpaceCastModel I x (retractionInv R x Ux y)) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  have hx : x ∈ Dx := h.self_mem_target (hR.apply_zero x)
  let fE : E → M := fun v ↦ R (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v))
  let gE : M → E := fun y ↦ tangentSpaceCastModel I x (retractionInv R x Ux y)
  have hUxE_open : IsOpen ((tangentSpaceCastModel I x).symm ⁻¹' Ux) :=
    h.isOpen_source.preimage (tangentSpaceCastModel I x).symm.continuous
  have h0_mem : (0 : E) ∈ (tangentSpaceCastModel I x).symm ⁻¹' Ux := by
    simpa using h.zero_mem_source
  have heq : gE ∘ fE =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [hUxE_open.mem_nhds h0_mem] with u hu
    dsimp only [Function.comp_apply, gE, fE, id_eq]
    rw [h.retractionInv_apply (v := (tangentSpaceCastModel I x).symm u) hu,
      ContinuousLinearEquiv.apply_symm_apply]
  have hfE0 : MDifferentiableAt 𝓘(ℝ, E) I fE 0 :=
    ((h.isLocalDiffeomorphOn ⟨0, h0_mem⟩).contMDiffAt).mdifferentiableAt hn0
  have hfE_val : fE 0 = x := by
    simpa [fE] using hR.apply_zero x
  have hgE : MDifferentiableAt I 𝓘(ℝ, E) gE x := h.mdifferentiableAt_retractionInv hn hx
  have hgE0 : HasMFDerivAt I 𝓘(ℝ, E) gE (fE 0) (mfderiv I 𝓘(ℝ, E) gE (fE 0)) := by
    rw [hfE_val]
    exact hgE.hasMFDerivAt
  have hcomp := hasMFDerivAt_unique
    (hgE0.comp (0 : E) hfE0.hasMFDerivAt)
    ((hasMFDerivAt_id (0 : E)).congr_of_eventuallyEq_abuse heq)
  rw [hfE_val] at hcomp
  ext v
  have hv : (mfderiv I 𝓘(ℝ, E) gE x) ((mfderiv 𝓘(ℝ, E) I fE 0) (tangentSpaceCastModel I x v)) =
      tangentSpaceCastModel I x v :=
    DFunLike.congr_fun hcomp (tangentSpaceCastModel I x v)
  have hR0 : (mfderiv 𝓘(ℝ, E) I fE 0) (tangentSpaceCastModel I x v) = v :=
    DFunLike.congr_fun (hR.mfderiv_zero x) v
  have hv2 : (mfderiv I 𝓘(ℝ, E) gE x) v = tangentSpaceCastModel I x v := by
    rw [← hR0]
    exact hv.trans (congrArg (tangentSpaceCastModel I x) hR0.symm)
  change (tangentSpaceCastModel I x).symm ((mfderiv I 𝓘(ℝ, E) gE x) v) = v
  rw [hv2, ContinuousLinearEquiv.symm_apply_apply]

end IsInvertibleRetractionChart

/-- **Inverse function theorem for retractions**: every `C^n` retraction (`1 ≤ n`) on a
finite-dimensional smooth manifold admits an invertible retraction chart `(U_x, D_x)` around
`0_x` at every `x ∈ M`. -/
theorem IsManifoldRetraction.exists_invertibleChart
    [FiniteDimensional ℝ E]
    {n : WithTop ℕ∞} [IsManifold I n M] (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : IsManifoldRetraction n R U) (x : M) :
    ∃ (Ux : Set (TangentSpace I x)) (Dx : Set M),
      IsInvertibleRetractionChart n R U x Ux Dx := by
  let fE : E → M := fun v ↦ R (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v))
  have hsec_open : IsOpen {v : E | TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v) ∈ U} :=
    hR.isOpen.preimage ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x).comp
      (tangentSpaceCastModel I x).symm.continuous)
  have hsec_0 :
      (0 : E) ∈ {v : E | TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v) ∈ U} := by
    simpa using hR.zero_mem x
  have hsec_smooth : ContMDiffOn 𝓘(ℝ, E) I n fE
      {v : E | TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v) ∈ U} := by
    have hmk : ContMDiff 𝓘(ℝ, E) I.tangent ⊤
        (fun v : E ↦ TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v)) :=
      contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ⊤)
        (contDiff_id (𝕜 := ℝ)).contMDiff x
    exact hR.contMDiffOn.comp (hmk.of_le le_top).contMDiffOn fun _ hv ↦ hv
  have hint0 : (modelWithCornersSelf ℝ E).IsInteriorPoint (0 : E) :=
    (ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℝ, E))).mpr (by simp)
  have hmf0 : mfderiv 𝓘(ℝ, E) I fE 0 = (tangentSpaceCastModel I x).symm.toContinuousLinearMap := by
    ext (u : E)
    have h := DFunLike.congr_fun (hR.mfderiv_zero x) ((tangentSpaceCastModel I x).symm u)
    have h' : (mfderiv 𝓘(ℝ, E) I fE 0)
        ((tangentSpaceCastModel I x) ((tangentSpaceCastModel I x).symm u)) =
        (tangentSpaceCastModel I x).symm u := h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h'
    exact h'
  have hloc0 : IsLocalDiffeomorphAt 𝓘(ℝ, E) I n fE 0 :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hsec_smooth hsec_open hsec_0
      hint0 hn (e := (tangentSpaceCastModel I x).symm) hmf0.symm
  obtain ⟨W, hW_nhds, hinjW⟩ := hloc0.exists_mem_nhds_injOn
  obtain ⟨V, hV_sub, hV_open, hV_0⟩ := _root_.mem_nhds_iff.mp hW_nhds
  let UxE : Set E :=
    V ∩ {v : E | TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v) ∈ U} ∩
      {v : E | IsLocalDiffeomorphAt 𝓘(ℝ, E) I n fE v}
  have hUxE_open : IsOpen UxE :=
    (hV_open.inter hsec_open).inter
      (isOpen_iff_mem_nhds.2 fun _ (hz : IsLocalDiffeomorphAt 𝓘(ℝ, E) I n fE _) ↦
        hz.eventually)
  have hUxE_0 : (0 : E) ∈ UxE := ⟨⟨hV_0, hsec_0⟩, hloc0⟩
  have hlocUxE : IsLocalDiffeomorphOn 𝓘(ℝ, E) I n fE UxE := fun v ↦ v.property.2
  have hinjUxE : InjOn fE UxE := hinjW.mono fun v hv ↦ hV_sub hv.1.1
  let Ux : Set (TangentSpace I x) := (tangentSpaceCastModel I x).symm '' UxE
  have hUx_open : IsOpen Ux := (tangentSpaceCastModel I x).symm.isOpenMap UxE hUxE_open
  have hUx_0 : (0 : TangentSpace I x) ∈ Ux := ⟨0, hUxE_0, by simp⟩
  have hpre : (tangentSpaceCastModel I x).symm ⁻¹' Ux = UxE := by
    ext u
    simp [Ux, (tangentSpaceCastModel I x).symm.injective.eq_iff]
  let Rx : TangentSpace I x → M := fun v ↦ R (TotalSpace.mk' E x v)
  have hinjUx : InjOn Rx Ux := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    rw [hinjUxE hu₁ hu₂ heq]
  have himg_eq : Rx '' Ux = fE '' UxE := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(tangentSpaceCastModel I x).symm u, ⟨u, hu, rfl⟩, rfl⟩
  let Dx : Set M := Rx '' Ux
  have hDx_open : IsOpen Dx := by
    dsimp only [Dx]
    rw [himg_eq]
    exact hlocUxE.isLocalHomeomorphOn.isOpen_image hUxE_open
  exact ⟨Ux, Dx,
    { isOpen_source := hUx_open
      isOpen_target := hDx_open
      zero_mem_source := hUx_0
      subset_domain := by
        rintro _ ⟨u, hu, rfl⟩
        exact hu.1.2
      mapsTo := mapsTo_image Rx Ux
      injOn := hinjUx
      surjOn := Subset.rfl
      isLocalDiffeomorphOn := by
        rw [hpre]
        exact hlocUxE }⟩

end ManifoldRetraction

/-! ### 2. Retraction-based distances and Riemannian exponential specialization -/

section RetractionDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Retraction-based distance `dist^R_x(y) = ‖R_x⁻¹(y)‖_{g_x}` from `x` to `y` associated with an
invertible retraction chart `(U_x, D_x)`. -/
@[expose]
def retractionDist (R : TangentBundle I M → M) (x : M) (Ux : Set (TangentSpace I x)) (y : M) : ℝ :=
  ‖retractionInv R x Ux y‖

/-- Simplification lemma for `retractionDist`. -/
@[simp]
theorem retractionDist_apply (R : TangentBundle I M → M) (x : M) (Ux : Set (TangentSpace I x))
    (y : M) :
    retractionDist R x Ux y = ‖retractionInv R x Ux y‖ :=
  rfl

namespace IsInvertibleRetractionChart

variable {n : WithTop ℕ∞} {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
  {x : M} {Ux : Set (TangentSpace I x)} {Dx : Set M}

/-- `dist^R_x(y) ≥ 0` everywhere. -/
theorem retractionDist_nonneg (y : M) : 0 ≤ retractionDist R x Ux y :=
  norm_nonneg _

/-- On `D_x`, `dist^R_x(y) = 0 ↔ y = x`. -/
theorem retractionDist_eq_zero_iff (h : IsInvertibleRetractionChart n R U x Ux Dx)
    (h0 : R (TotalSpace.mk' E x 0) = x) {y : M} (hy : y ∈ Dx) :
    retractionDist R x Ux y = 0 ↔ y = x := by
  rw [retractionDist, norm_eq_zero]
  constructor
  · intro hinv
    have happ := h.apply_retractionInv hy
    rw [hinv, h0] at happ
    exact happ.symm
  · rintro rfl
    exact h.retractionInv_self h0

/-- The squared retraction-based distance `y ↦ dist^R_x(y)^2 = g_x(R_x⁻¹(y), R_x⁻¹(y))` is `C^n` on
`D_x`. -/
theorem contMDiffOn_retractionDist_sq
    (h : IsInvertibleRetractionChart n R U x Ux Dx) :
    ContMDiffOn I 𝓘(ℝ, ℝ) n (fun y : M ↦ retractionDist R x Ux y ^ 2) Dx := by
  have hcast_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) n
      (fun u : E ↦ (tangentSpaceCastModel I x).symm u) :=
    ((tangentSpaceCastModel I x).symm.toContinuousLinearMap.contDiff (𝕜 := ℝ)).contMDiff.of_le
      (le_top : n ≤ _)
  have hinv_cd : ContMDiffOn I 𝓘(ℝ, TangentSpace I x) n (retractionInv R x Ux) Dx := by
    have heq_inv : retractionInv R x Ux =
        (fun u : E ↦ (tangentSpaceCastModel I x).symm u) ∘
          (fun y : M ↦ tangentSpaceCastModel I x (retractionInv R x Ux y)) := by
      ext y
      exact ((tangentSpaceCastModel I x).symm_apply_apply _).symm
    rw [heq_inv]
    exact hcast_md.comp_contMDiffOn h.contMDiffOn_retractionInv
  have hsq_md : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, ℝ) n
      (fun v : TangentSpace I x ↦ inner ℝ v v) :=
    ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := TangentSpace I x)).contDiff.comp
      (contDiff_id.prodMk contDiff_id)).contMDiff.of_le (le_top : n ≤ _)
  have heq : (fun y : M ↦ retractionDist R x Ux y ^ 2) =
      (fun v : TangentSpace I x ↦ inner ℝ v v) ∘ retractionInv R x Ux := by
    ext y
    exact (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  exact hsq_md.comp_contMDiffOn hinv_cd

end IsInvertibleRetractionChart

end RetractionDistance

section ExponentialSpecialization

open TauCeti.Manifold

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a normal domain `U_y`, `retractionInv` for `riemannianExp` coincides with `riemannianLog`. -/
theorem retractionInv_riemannianExp_eq
    (y : M) (Uy : Set (TangentSpace I y)) :
    retractionInv (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) y Uy =
      riemannianLog I M y Uy := by
  rw [retractionInv, TauCeti.Manifold.riemannianLog_def]

/-- On a normal ball `exp_y '' ball 0 r` inside a normal domain `U_y`, the retraction-based
distance `dist^{exp}_y(z)` equals the Riemannian distance `dist y z`. -/
theorem retractionDist_riemannianExp_eq_dist
    [I.Boundaryless] [IsRiemannianManifold I M] {y : M} {Uy : Set (TangentSpace I y)}
    (h : IsNormalDomain I M y Uy) {r : ℝ} (hU : Metric.ball 0 r ⊆ Uy)
    {z : M} (hz : z ∈ riemannianExp I M y '' Metric.ball 0 r) :
    retractionDist (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.snd) y Uy z =
      dist y z := by
  rw [retractionDist, retractionInv_riemannianExp_eq, dist_edist]
  have hed := h.edist_eq_enorm_riemannianLog_of_mem_ball hU hz
  rw [hed, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

/-- The Riemannian exponential map `(x, v) ↦ exp_x(v)` is a `C^∞` retraction on its natural open
domain `{z ∈ TM | z.2 ∈ expDomain I M z.proj}`. -/
theorem isManifoldRetraction_riemannianExp :
    IsManifoldRetraction ∞
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} where
  isOpen := isOpen_setOfPred_mem_expDomain
  zero_mem x := TauCeti.Manifold.zero_mem_expDomain (I := I) (M := M) x
  contMDiffOn := contMDiffOn_riemannianExp_tangentBundle
  apply_zero x := riemannianExp_zero x
  mfderiv_zero x := by
    ext v
    have hexp_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0 :=
      ((contMDiffOn_riemannianExp (I := I) (M := M) x).contMDiffAt
        ((isOpen_expDomain (I := I) (M := M) x).mem_nhds
          (TauCeti.Manifold.zero_mem_expDomain (I := I) (M := M) x))).mdifferentiableAt (by simp)
    have hexp0 : HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x)
        ((tangentSpaceCastModel I x).symm 0)
        (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x)
          ((tangentSpaceCastModel I x).symm 0)) := by
      rw [map_zero]
      exact hexp_diff.hasMFDerivAt
    have hcast0 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x)
        (fun u : E ↦ (tangentSpaceCastModel I x).symm u) 0
        (tangentSpaceCastModel I x).symm.toContinuousLinearMap :=
      (tangentSpaceCastModel I x).symm.toContinuousLinearMap.hasMFDerivAt
    have hfn : (fun u : E ↦ riemannianExp I M x ((tangentSpaceCastModel I x).symm u)) =
        riemannianExp I M x ∘ (fun u : E ↦ (tangentSpaceCastModel I x).symm u) := rfl
    have hmf : mfderiv 𝓘(ℝ, E) I
        (fun u : E ↦ riemannianExp I M x ((tangentSpaceCastModel I x).symm u)) 0 =
        (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x)
          ((tangentSpaceCastModel I x).symm 0)).comp
          (tangentSpaceCastModel I x).symm.toContinuousLinearMap := by
      rw [hfn]
      exact (hexp0.comp (0 : E) hcast0).mfderiv
    change (mfderiv 𝓘(ℝ, E) I
      (fun u : E ↦ riemannianExp I M x ((tangentSpaceCastModel I x).symm u)) 0)
      (tangentSpaceCastModel I x v) = v
    rw [hmf]
    change (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x)
      ((tangentSpaceCastModel I x).symm 0))
      ((tangentSpaceCastModel I x).symm (tangentSpaceCastModel I x v)) = v
    rw [ContinuousLinearEquiv.symm_apply_apply, map_zero, mfderiv_riemannianExp_apply_zero]

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every normal domain `U_y` at `y` induces an invertible retraction chart `(U_y, exp_y '' U_y)`
for `riemannianExp`. -/
theorem isInvertibleRetractionChart_riemannianExp
    {y : M} {Uy : Set (TangentSpace I y)} (h : IsNormalDomain I M y Uy) :
    IsInvertibleRetractionChart ∞
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj}
      y Uy (riemannianExp I M y '' Uy) where
  isOpen_source := h.isOpen
  isOpen_target := h.isOpen_image
  zero_mem_source := h.zero_mem
  subset_domain _ hv := h.subset_expDomain hv
  mapsTo := mapsTo_image (riemannianExp I M y) Uy
  injOn := h.injOn
  surjOn := Subset.rfl
  isLocalDiffeomorphOn := by
    intro u
    have hu : (tangentSpaceCastModel I y).symm u ∈ Uy := u.property
    have hloc := h.isLocalDiffeomorphOn ⟨(tangentSpaceCastModel I y).symm u, hu⟩
    have hcast_md : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I y) ∞
        (fun w : E ↦ (tangentSpaceCastModel I y).symm w) univ :=
      (((tangentSpaceCastModel I y).symm.toContinuousLinearMap.contDiff
        (𝕜 := ℝ)).contMDiff.of_le (le_top : (∞ : WithTop ℕ∞) ≤ _)).contMDiffOn
    have hcast : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I y) ∞
        (fun w : E ↦ (tangentSpaceCastModel I y).symm w) u :=
      TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
        hcast_md
        isOpen_univ (mem_univ _)
        ((ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℝ, E))).mpr (by simp))
        (by simp) (e := (tangentSpaceCastModel I y).symm)
        (((tangentSpaceCastModel I y).symm.toContinuousLinearMap.mfderiv_eq).symm)
    exact IsLocalDiffeomorphAt.comp (hg := hloc) (hf := hcast)

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

/-- Reversing a radial geodesic segment from `y` to `z = exp_y(v)` (`v ∈ expDomain I M y`) gives
`exp_z(-d(exp_y)_v(v)) = y`. -/
theorem riemannianExp_neg_mfderiv_riemannianExp
    {y : M} {v : TangentSpace I y} (hv : v ∈ expDomain I M y) :
    riemannianExp I M (riemannianExp I M y v)
      (-mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v v) = y := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let γ : ℝ → M := maximalGeodesic I M y v
  have h0_mem : (0 : ℝ) ∈ geodesicInterval I M y v := zero_mem_geodesicInterval
  have h1_mem : (1 : ℝ) ∈ geodesicInterval I M y v := mem_expDomain_iff.mp hv
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_geodesicInterval.mem_nhds h0_mem)
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_geodesicInterval.mem_nhds h1_mem)
  let ε : ℝ := min r0 r1
  have hε : 0 < ε := lt_min hr0_pos hr1_pos
  have hIoo : Ioo (-ε) (1 + ε) ⊆ geodesicInterval I M y v := by
    intro t ht
    rcases le_or_gt t (1 / 2) with hleft | hright
    · rcases le_or_gt t 0 with hneg | hpos
      · exact hr0_sub (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, sub_zero, abs_of_nonpos hneg]; linarith [ht.1, min_le_left r0 r1]))
      · exact ordConnected_geodesicInterval.out h0_mem h1_mem ⟨hpos.le, by linarith⟩
    · rcases le_or_gt t 1 with hle1 | hgt1
      · exact ordConnected_geodesicInterval.out h0_mem h1_mem ⟨by linarith, hle1⟩
      · exact hr1_sub (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt1)]
          linarith [ht.2, min_le_right r0 r1]))
  have hγ : IsGeodesicCurveOn I γ (Ioo (-ε) (1 + ε)) :=
    (isGeodesicCurveOnFrom_maximalGeodesic y v).isGeodesicCurveOn.mono
      (uniqueDiffOn_Ioo _ _) hIoo
  have hγ1 : γ 1 = riemannianExp I M y v :=
    (riemannianExp_def y v).symm
  have hvel1 : curveVelocity I γ 1 =
      mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v v := by
    have hcurve : γ = fun s : ℝ ↦ riemannianExp I M y (s • v) := by
      ext s
      exact (riemannianExp_smul y v s).symm
    rw [hcurve, curveVelocity_riemannianExp_smul (by simpa using hv), one_smul]
  have htrans := hγ.maximalGeodesic_sub_eq (τ := 1) (t := 0)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [zero_sub, hγ1, hvel1] at htrans
  dsimp only [γ] at htrans
  rw [maximalGeodesic_zero] at htrans
  rw [← neg_one_smul ℝ, riemannianExp_smul]
  exact htrans

/-- **Radial adjoint identity on normal domains**: when `z = exp_y(v)` with `v ∈ U_y` and
`-d(exp_y)_v(v) ∈ U_z`, `g_y(log_y(z), (d log_y)_z(w)) = g_z(-log_z(y), w)` for all
`w ∈ T_z M`. -/
theorem inner_riemannianLog_mfderiv_riemannianLog
    {y : M} {Uy : Set (TangentSpace I y)} (hy : IsNormalDomain I M y Uy)
    {v : TangentSpace I y} (hv : v ∈ Uy)
    {Uz : Set (TangentSpace I (riemannianExp I M y v))}
    (hz : IsNormalDomain I M (riemannianExp I M y v) Uz)
    (hrev : -mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v v ∈ Uz)
    (w : TangentSpace I (riemannianExp I M y v)) :
    inner ℝ (riemannianLog I M y Uy (riemannianExp I M y v))
        (mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I M y Uy)
          (riemannianExp I M y v) w) =
      inner ℝ (-riemannianLog I M (riemannianExp I M y v) Uz y) w := by
  have hcomp : mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v
      (mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I M y Uy)
        (riemannianExp I M y v) w) = w := by
    have h := DFunLike.congr_fun (hy.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) w
    exact (ContinuousLinearMap.comp_apply _ _ w).symm.trans h
  have hgauss : inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v v)
      (mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v
        (mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I M y Uy) (riemannianExp I M y v) w)) =
      inner ℝ v
        (mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I M y Uy) (riemannianExp I M y v) w) :=
    inner_mfderiv_riemannianExp_radial (hy.subset_expDomain hv)
  have hgauss' :
      inner ℝ v (mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I M y Uy)
        (riemannianExp I M y v) w) =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v v) w := by
    rw [← hgauss, hcomp]
  have hlog_y : riemannianLog I M (riemannianExp I M y v) Uz y =
      -mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) v v := by
    have hback := riemannianExp_neg_mfderiv_riemannianExp (hy.subset_expDomain hv)
    have happly := hz.riemannianLog_riemannianExp hrev
    rwa [hback] at happly
  have hlog_eq : riemannianLog I M y Uy (riemannianExp I M y v) = v :=
    hy.riemannianLog_riemannianExp hv
  conv_lhs =>
    arg 2
    rw [hlog_eq]
  rw [hgauss', hlog_y, neg_neg]

end

end ExponentialSpecialization

end RiemannianGeometry

end
