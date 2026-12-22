/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeEstimate
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Orientation.CoordinateBall
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Covector

/-!
# Oriented Coordinate Charts for the Hodge Laplacian

This file transfers the Euclidean local Gårding inequality and divergence-form testing identities
of `HodgeEstimate` onto any oriented smooth Riemannian manifold `(M, g, o)` modelled on `Euc m`
(`m ≥ 1`):

1. **Global oriented coordinate balls (`HodgeChart`)**: via
   `Manifold.Orientation.exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt`, every
   point `p : M` is the center `e 0 = p` of a global orientation-preserving open embedding and
   smooth local diffeomorphism `e : Euc m → M`. Pulling `g` back along `e` yields a global smooth
   Riemannian metric `c.metric` on `Euc m` making `e` an orientation-preserving local Riemannian
   isometry.
2. **Pullback, pushforward, Gårding inequality, and scalar divergence-form testing on `M`**:
   for every `c : HodgeChart o p`, we export `c.pullForm`, `c.pushForm`, `c.pushFun`, `c.coord`,
   `c.gInv`, `c.coeffB`, `c.coeffC`, `c.formWeight`, `c.testForm`, local Gårding inequality on `M`,
   and the exact scalar divergence-form weak identity for `Δ`.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace Matrix BigOperators

noncomputable section

namespace TauCeti

namespace HodgeLocal

/-! ### Section 1: Global Oriented Coordinate Charts and Pullback/Pushforward -/

/-- A global orientation-preserving coordinate ball centered at `p : M`: an open embedding and
smooth local diffeomorphism `e : Euc m → M` with `e 0 = p` preserving orientations everywhere. -/
structure HodgeChart {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold (𝓡 m) ∞ M] (o : Manifold.Orientation (𝓡 m) M (Fin m)) (p : M) where
  /-- The smooth orientation-preserving coordinate embedding `Euc m → M`. -/
  e : Euc m → M
  e_zero : e 0 = p
  openEmbedding : IsOpenEmbedding e
  localDiffeo : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ e
  orientPres : ∀ x : Euc m, (stdOrientation m).IsOrientationPreservingAt o e x

/-- Every point of a positive-dimensional oriented smooth manifold modelled on `Euc m` is the
center of a `HodgeChart`. -/
theorem exists_hodgeChart {m : ℕ} (hm : 0 < m) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (p : M) :
    Nonempty (HodgeChart o p) := by
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have _ : Nontrivial (Euc m) := inferInstance
  obtain ⟨e, he0, he, hde, hor⟩ :=
    Manifold.Orientation.exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt
      (stdOrientation m) o p
  exact ⟨⟨e, he0, he, hde, hor⟩⟩

namespace HodgeChart

section SmoothChart

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
  (c : HodgeChart o p)

/-- The chart viewed as a global partial diffeomorphism from `Euc m` to `M`. -/
def partialDiffeo : PartialDiffeomorph (𝓡 m) (𝓡 m) (Euc m) M ∞ :=
  (c.localDiffeo.isLocalDiffeomorphOn Set.univ).partialDiffeomorphOfInjOn isOpen_univ
    c.openEmbedding.injective.injOn

@[simp]
theorem partialDiffeo_source : c.partialDiffeo.source = Set.univ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _

@[simp]
theorem partialDiffeo_target : c.partialDiffeo.target = Set.range c.e := by
  rw [partialDiffeo, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, Set.image_univ]

@[simp]
theorem coe_partialDiffeo : ⇑c.partialDiffeo = c.e :=
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _

/-- The open subset `range c.e` of `M`. -/
def openRange : Opens M :=
  ⟨c.partialDiffeo.target, c.partialDiffeo.open_target⟩

@[simp]
theorem coe_openRange : (c.openRange : Set M) = Set.range c.e :=
  c.partialDiffeo_target

/-- The smooth diffeomorphism `Euc m ≃ₘ^∞ c.openRange` induced by `c.e`. -/
def diffeoRange : Euc m ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ c.openRange :=
  (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞)
    ⟨c.partialDiffeo.source, c.partialDiffeo.open_source⟩
    (SetLike.coe_injective (by simp [partialDiffeo_source]))).symm.trans
    c.partialDiffeo.toDiffeomorphSourceTarget

@[simp]
theorem diffeoRange_apply_val (x : Euc m) : (c.diffeoRange x : M) = c.e x := by
  change (c.partialDiffeo.toDiffeomorphSourceTarget
    ((Diffeomorph.ofTop (I := 𝓡 m) (n := ∞)
      ⟨c.partialDiffeo.source, c.partialDiffeo.open_source⟩
      (SetLike.coe_injective (by simp [partialDiffeo_source]))).symm x) : M) = c.e x
  rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe,
    Diffeomorph.coe_ofTop_symm_apply, coe_partialDiffeo]

theorem e_diffeoRange_symm (y : c.openRange) : c.e (c.diffeoRange.symm y) = y.val := by
  have h := congrArg Subtype.val (c.diffeoRange.apply_symm_apply y)
  simpa only [diffeoRange_apply_val] using h

/-- Pullback of smooth `k`-forms from `M` to `Euc m` along `c.e`. -/
def pullForm (k : ℕ) :
    SmoothForm (𝓡 m) M ℝ k →ₗ[ℝ] SmoothForm (𝓡 m) (Euc m) ℝ k :=
  SmoothForm.mpullback c.e c.localDiffeo.contMDiff

@[simp]
theorem coe_pullForm (k : ℕ) (α : SmoothForm (𝓡 m) M ℝ k) :
    (c.pullForm k α).val = mpullback (𝓡 m) (𝓡 m) c.e α.val :=
  SmoothForm.coe_mpullback c.e c.localDiffeo.contMDiff α

/-- Coordinate functions `α_I(x)` of a smooth `k`-form `α` on `M` in the chart `c`. -/
def coord {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (x : Euc m) : ℝ :=
  tangentFormCoord ((c.pullForm k α).val x) I

/-- Specification of `HodgeChart.coord` in terms of `pullForm` and `tangentFormCoord`. -/
theorem coord_eq {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (x : Euc m) :
    c.coord α I x = tangentFormCoord ((c.pullForm k α).val x) I := by rfl

theorem contDiff_coord {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) :
    ContDiff ℝ ∞ (c.coord α I) :=
  contDiff_tangentFormCoord (c.pullForm k α) I

theorem coord_add {k : ℕ} (α β : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (x : Euc m) :
    c.coord (α + β) I x = c.coord α I x + c.coord β I x := by
  simp only [coord, map_add, Submodule.coe_add, Pi.add_apply, tangentFormCoord_add]

theorem coord_smul {k : ℕ} (r : ℝ) (α : SmoothForm (𝓡 m) M ℝ k)
    (I : MultiIdx m k) (x : Euc m) :
    c.coord (r • α) I x = r * c.coord α I x := by
  simp only [coord, map_smul, SetLike.val_smul, Pi.smul_apply, tangentFormCoord_smul]

theorem coord_funSMul {k : ℕ} (f : C^∞⟮𝓡 m, M; ℝ⟯) (α : SmoothForm (𝓡 m) M ℝ k)
    (I : MultiIdx m k) (x : Euc m) :
    c.coord (SmoothForm.funSMulₗ f α) I x = f (c.e x) * c.coord α I x := by
  simp only [coord, coe_pullForm]
  have hpt : mpullback (𝓡 m) (𝓡 m) c.e (SmoothForm.funSMulₗ f α).val x =
      f (c.e x) • mpullback (𝓡 m) (𝓡 m) c.e α.val x := by
    ext v
    simp [mpullback_apply]
  rw [hpt, tangentFormCoord_smul]

theorem tsupport_pullForm_subset {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k α).val ⊆
      c.e ⁻¹' _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val := by
  rw [coe_pullForm]
  exact RoughForm.tsupport_mpullback_subset_preimage c.localDiffeo.contMDiff.continuous α.val

section Pushforward

variable [T2Space M]

/-- Pushforward (extension by zero) of a compactly supported smooth `k`-form on `Euc m` to `M`. -/
def pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val)) :
    SmoothForm (𝓡 m) M ℝ k :=
  let βU : compactlySupportedForms (𝓡 m) c.openRange k :=
    ⟨SmoothForm.mpullback c.diffeoRange.symm c.diffeoRange.symm.contMDiff β,
      (mem_compactlySupportedForms (𝓡 m)).mpr <| by
        rw [SmoothForm.coe_mpullback]
        exact RoughForm.isCompact_tsupport_mpullback
          c.diffeoRange.symm.toHomeomorph.isProperMap hβ⟩
  let βTop : SmoothForm (𝓡 m) (⊤ : Opens M) ℝ k :=
    (compactlySupportedForms.extendByZero (I := 𝓡 m) (le_top : c.openRange ≤ ⊤) k βU).val
  SmoothForm.mpullback (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) (⊤ : Opens M) rfl).symm
    (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) (⊤ : Opens M) rfl).symm.contMDiff βTop

private theorem coe_pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val)) :
    (c.pushForm β hβ).val =
      mpullback (𝓡 m) (𝓡 m)
        (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) (⊤ : Opens M) rfl).symm
        (RoughForm.extendByZero (⊤ : Opens M)
          (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.val)) := by
  dsimp only [pushForm]
  rw [SmoothForm.coe_mpullback, compactlySupportedForms.coe_extendByZero, SmoothForm.coe_mpullback]

/-- Pulling back a pushed-forward form along `c.e` recovers the original form on `Euc m`. -/
@[simp]
theorem pullForm_pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val)) :
    c.pullForm k (c.pushForm β hβ) = β := by
  apply Subtype.ext
  rw [coe_pullForm, c.coe_pushForm]
  let ΦTop : (⊤ : Opens M) ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M :=
    Diffeomorph.ofTop (⊤ : Opens M) rfl
  let incl : c.openRange → (⊤ : Opens M) := Opens.inclusion le_top
  have hcomp : (ΦTop.symm : M → (⊤ : Opens M)) ∘ c.e = incl ∘ c.diffeoRange := by
    funext x
    apply Subtype.ext
    simp [ΦTop, incl, Diffeomorph.coe_ofTop_symm_apply, diffeoRange_apply_val]
  rw [← mpullback_comp (c.localDiffeo.contMDiff.mdifferentiable (by simp))
    (ΦTop.symm.contMDiff.mdifferentiable (by simp)), hcomp,
    mpullback_comp (c.diffeoRange.contMDiff.mdifferentiable (by simp))
      ((contMDiff_inclusion (n := ∞) le_top).mdifferentiable (by simp)),
    RoughForm.mpullback_inclusion_extendByZero,
    ← mpullback_comp (c.diffeoRange.contMDiff.mdifferentiable (by simp))
      (c.diffeoRange.symm.contMDiff.mdifferentiable (by simp))]
  have hid : (c.diffeoRange.symm : c.openRange → Euc m) ∘ c.diffeoRange = id :=
    funext c.diffeoRange.symm_apply_apply
  rw [hid, mpullback_id]

/-- The support of a pushed-forward form lies in `c.e '' tsupport β`. -/
theorem tsupport_pushForm_subset {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val)) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pushForm β hβ).val ⊆
      c.e '' _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val := by
  rw [c.coe_pushForm]
  let ΦTop : (⊤ : Opens M) ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M :=
    Diffeomorph.ofTop (⊤ : Opens M) rfl
  have h1 : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
        (mpullback (𝓡 m) (𝓡 m) ΦTop.symm
          (RoughForm.extendByZero (⊤ : Opens M)
            (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.val))) ⊆
      ΦTop.symm ⁻¹' _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
        (RoughForm.extendByZero (⊤ : Opens M)
          (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.val)) :=
    RoughForm.tsupport_mpullback_subset_preimage ΦTop.symm.continuous _
  have hβU : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
      (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.val)) :=
    RoughForm.isCompact_tsupport_mpullback c.diffeoRange.symm.toHomeomorph.isProperMap hβ
  have h2 := RoughForm.tsupport_extendByZero_subset (I := 𝓡 m) (M := M)
    (U := c.openRange) (W := (⊤ : Opens M)) (le_top : c.openRange ≤ ⊤) hβU
  have h3 := RoughForm.tsupport_mpullback_subset_preimage (I := 𝓡 m) (I' := 𝓡 m)
    c.diffeoRange.symm.continuous β.val
  intro y hy
  have hy2 := h2 (h1 hy)
  obtain ⟨u, hu, heq⟩ := hy2
  refine ⟨c.diffeoRange.symm u, h3 hu, ?_⟩
  have hval : (u : M) = y := by
    have := congrArg Subtype.val heq
    simpa [ΦTop] using this
  rw [c.e_diffeoRange_symm, hval]

theorem isCompact_tsupport_pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val)) :
    IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pushForm β hβ).val) :=
  (hβ.image c.localDiffeo.contMDiff.continuous).of_isClosed_subset
    (isClosed_tsupport _) (c.tsupport_pushForm_subset β hβ)

private theorem isCompact_tsupport_ofFunction (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) :
    IsCompact (_root_.tsupport (α := Euc m [⋀^Fin 0]→L[ℝ] ℝ)
      (SmoothForm.ofFunction (I := 𝓡 m) χ).val) := by
  refine hχ.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx ?_) (isClosed_tsupport _)
  rw [SmoothForm.coe_ofFunction]
  ext v
  simp [RoughForm.ofFunction_apply, h0]
  rfl

/-- Pushforward (extension by zero) of a compactly supported smooth scalar function on `Euc m` to
a smooth scalar function on `M`. -/
def pushFun (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (hχ : HasCompactSupport (χ : Euc m → ℝ)) :
    C^∞⟮𝓡 m, M; ℝ⟯ :=
  let η := c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ)
    (isCompact_tsupport_ofFunction χ hχ)
  ⟨fun y ↦ η.val y 0, by
    have heq : η.val = RoughForm.ofFunction (𝓡 m) (fun y ↦ η.val y 0) := by
      funext y
      ext v
      rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]
    have hsm := η.isSmoothForm
    rw [heq] at hsm
    exact (isSmoothForm_ofFunction_iff (I := 𝓡 m)).mp hsm⟩

@[simp]
theorem pushFun_apply_e (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) (x : Euc m) :
    c.pushFun χ hχ (c.e x) = χ x := by
  have h0 := isCompact_tsupport_ofFunction χ hχ
  have hpull := congrFun (congrArg Subtype.val
    (c.pullForm_pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0)) x
  have hev := congrFun (congrArg DFunLike.coe hpull) 0
  have hfun :
      (fun i : Fin 0 ↦
        mfderiv (𝓡 m) (𝓡 m) c.e x ((0 : Fin 0 → TangentSpace (𝓡 m) x) i)) =
      (0 : Fin 0 → TangentSpace (𝓡 m) (c.e x)) := Subsingleton.elim _ _
  rw [coe_pullForm, mpullback_apply, hfun, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply] at hev
  exact hev

theorem tsupport_pushFun_subset (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) :
    tsupport (c.pushFun χ hχ : M → ℝ) ⊆ c.e '' tsupport (χ : Euc m → ℝ) := by
  have h0 := isCompact_tsupport_ofFunction χ hχ
  have hsub1 : tsupport (c.pushFun χ hχ : M → ℝ) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin 0]→L[ℝ] ℝ)
        (c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0).val :=
    closure_minimal
      (fun y hy ↦ subset_closure fun hzero ↦ hy (by
        change (c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0).val y 0 = 0
        have hzero' : (c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0).val y = 0 := hzero
        rw [hzero']
        rfl))
      (isClosed_tsupport _)
  have hsub2 : _root_.tsupport (α := Euc m [⋀^Fin 0]→L[ℝ] ℝ)
      (SmoothForm.ofFunction (I := 𝓡 m) χ).val ⊆ tsupport (χ : Euc m → ℝ) :=
    closure_minimal
      (fun x hx ↦ subset_closure fun hzero ↦ hx (by
        rw [SmoothForm.coe_ofFunction]
        ext v
        simp [RoughForm.ofFunction_apply, hzero]
        rfl))
      (isClosed_tsupport _)
  exact hsub1.trans ((c.tsupport_pushForm_subset _ h0).trans (image_mono hsub2))

theorem pushFun_apply_of_notMem_range (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) {y : M} (hy : y ∉ Set.range c.e) :
    c.pushFun χ hχ y = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  exact hy ((image_subset_range _ _) (c.tsupport_pushFun_subset χ hχ hmem))

theorem pushFun_mem_Icc (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ))
    (hbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (y : M) :
    0 ≤ c.pushFun χ hχ y ∧ c.pushFun χ hχ y ≤ 1 := by
  by_cases hy : y ∈ Set.range c.e
  · obtain ⟨x, rfl⟩ := hy
    rw [c.pushFun_apply_e χ hχ x]
    exact hbound x
  · rw [c.pushFun_apply_of_notMem_range χ hχ hy]
    exact ⟨le_rfl, zero_le_one⟩

end Pushforward

end SmoothChart

/-! ### Section 2: Pulled-Back Metric, Gårding Inequality, and Divergence-Form Testing on `M` -/

section MetricChart

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M} (c : HodgeChart o p)

/-- The smooth Riemannian metric on `Euc m` pulled back from `M` along `c.e`. -/
def metric : ContMDiffRiemannianMetric (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 m) (n := ∞) (F := Euc m) (V := TangentSpace (M := M) (𝓡 m))).pullback
    c.e (by simpa using c.localDiffeo.contMDiff)
    (fun x ↦ (c.localDiffeo.isInvertible_mfderiv (by simp) x).injective)

@[instance_reducible]
private def chartRiemBundle : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) :=
  ⟨c.metric.toRiemannianMetric⟩

private theorem isLocalRiemannianIsometry_e :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    IsLocalRiemannianIsometry (𝓡 m) (𝓡 m) c.e := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact
    { contMDiff := c.localDiffeo.contMDiff
      isInvertible_mfderiv := c.localDiffeo.isInvertible_mfderiv (by simp)
      inner_mfderiv := fun x v w ↦ by
        change _ = c.metric.inner x v w
        rw [metric, ContMDiffRiemannianMetric.pullback_inner,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        rfl }

private theorem alternatingFormInner_mpullback_e {k : ℕ}
    (α β : RoughForm (𝓡 m) M ℝ k) (x : Euc m) :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    alternatingFormInner (TangentSpace (𝓡 m) x) k
        (mpullback (𝓡 m) (𝓡 m) c.e α x) (mpullback (𝓡 m) (𝓡 m) c.e β x) =
      alternatingFormInner (TangentSpace (𝓡 m) (c.e x)) k (α (c.e x)) (β (c.e x)) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  obtain ⟨e, he⟩ := c.isLocalRiemannianIsometry_e.exists_linearIsometryEquiv_eq_mfderiv x
  have heC : e.toContinuousLinearMap = mfderiv (𝓡 m) (𝓡 m) c.e x := ContinuousLinearMap.ext he
  have hpull (γ : RoughForm (𝓡 m) M ℝ k) :
      mpullback (𝓡 m) (𝓡 m) c.e γ x =
        (γ (c.e x)).compContinuousLinearMap e.toContinuousLinearMap := by
    ext v
    rw [mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, heC]
    rfl
  rw [hpull α, hpull β]
  exact e.alternatingFormInner_compContinuousLinearMap (α (c.e x)) (β (c.e x))

private theorem integralTopForm_inner_mpullback_e {k : ℕ} {α β : RoughForm (𝓡 m) M ℝ k}
    (hαβ : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α y) (β y) •
        riemannianVolumeForm o y) ⊆ Set.range c.e) :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α y) (β y) • riemannianVolumeForm o y) =
      integralTopForm (stdOrientation m) (fun x ↦
        alternatingFormInner (TangentSpace (𝓡 m) x) k
          (mpullback (𝓡 m) (𝓡 m) c.e α x) (mpullback (𝓡 m) (𝓡 m) c.e β x) •
        riemannianVolumeForm (stdOrientation m) x) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  rw [← c.openEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt c.orientPres hαβ]
  congr 1
  funext x
  rw [c.alternatingFormInner_mpullback_e α β x,
    ← mpullback_riemannianVolumeForm_apply_of_isOrientationPreservingAt (c.orientPres x)
      (c.isLocalRiemannianIsometry_e.inner_mfderiv x)]
  ext v
  simp [mpullback_apply]

private theorem pullForm_hodgeStar {k l : ℕ} (hkl : k + l = m) (α : SmoothForm (𝓡 m) M ℝ k) :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
      Bundle.instIsContMDiffRiemannianBundle c.metric
    SmoothForm.hodgeStar (stdOrientation m) hkl (c.pullForm k α) =
      c.pullForm l (SmoothForm.hodgeStar o hkl α) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  apply Subtype.ext
  funext x
  let _ := (stdOrientation m).fact_finrank_tangentSpace x
  let _ := o.fact_finrank_tangentSpace (c.e x)
  obtain ⟨e, he⟩ := c.isLocalRiemannianIsometry_e.exists_linearIsometryEquiv_eq_mfderiv x
  have heC : (e.toContinuousLinearEquiv :
      TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) (c.e x)) =
      mfderiv (𝓡 m) (𝓡 m) c.e x := ContinuousLinearMap.ext he
  have heI : e.toLinearIsometry.toContinuousLinearMap = mfderiv (𝓡 m) (𝓡 m) c.e x :=
    ContinuousLinearMap.ext he
  have hmap : _root_.Orientation.map (Fin m) e.toLinearEquiv
      ((stdOrientation m).orientationAt x) = o.orientationAt (c.e x) :=
    (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq (stdOrientation m) o c.e x
      e.toContinuousLinearEquiv heC).mp (c.orientPres x)
  have hpull (j : ℕ) (γ : SmoothForm (𝓡 m) M ℝ j) :
      (c.pullForm j γ).val x =
        (γ.val (c.e x)).compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap := by
    ext v
    rw [coe_pullForm, mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      heI]
    rfl
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, hpull k α, hpull l _,
    SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply]
  have h := ((stdOrientation m).orientationAt x).formHodgeStar_compContinuousLinearMap e
    (hkl.trans ((stdOrientation m).fact_finrank_tangentSpace x).out.symm)
    (hkl.trans (o.fact_finrank_tangentSpace (c.e x)).out.symm) (α.val (c.e x))
  rw [hmap] at h
  exact h.symm

private theorem pullForm_codifferential {k l : ℕ} (hkl : k + 1 + l = m)
    (β : SmoothForm (𝓡 m) M ℝ (k + 1)) :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
      Bundle.instIsContMDiffRiemannianBundle c.metric
    SmoothForm.codifferential (stdOrientation m) hkl (c.pullForm (k + 1) β) =
      c.pullForm k (SmoothForm.codifferential o hkl β) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  dsimp only
  have hlk : l + 1 + k = m := by omega
  have hmext :
      mextDerivₗ (𝓡 m) l (c.pullForm l (SmoothForm.hodgeStar o hkl β)) =
        c.pullForm (l + 1) (mextDerivₗ (𝓡 m) l (SmoothForm.hodgeStar o hkl β)) :=
    SmoothForm.mextDerivₗ_mpullback c.e c.localDiffeo.contMDiff l _
  rw [SmoothForm.codifferential_apply (stdOrientation m) hkl hlk,
    SmoothForm.codifferential_apply o hkl hlk, c.pullForm_hodgeStar hkl β, hmext,
    c.pullForm_hodgeStar hlk, map_smul]

private theorem pullForm_hodgeLaplacian {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
      Bundle.instIsContMDiffRiemannianBundle c.metric
    SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α) =
      c.pullForm k (SmoothForm.hodgeLaplacian o hkl α) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  dsimp only
  rw [SmoothForm.hodgeLaplacian_def, SmoothForm.hodgeLaplacian_def]
  exact SmoothForm.laplacian_mpullback c.localDiffeo.contMDiff
    (fun j γ ↦ SmoothForm.mextDerivₗ_mpullback c.e c.localDiffeo.contMDiff j γ)
    (fun hkl' β ↦ c.pullForm_codifferential hkl' β) hkl α

/-- Inverse metric matrix `g^{pq}(x)` in the chart `c`. -/
def gInv (x : Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  HodgeLocal.gInv x

/-- First-order coupling coefficient `B^I_{Jq}(x)` of `Δ` in the chart `c`. -/
def coeffB {k l : ℕ} (hkl : k + l = m) (x : Euc m) (I J : MultiIdx m k) (q : Fin m) : ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  HodgeLocal.hodgeCoeffB hkl x I J q

/-- Zeroth-order coupling coefficient `C^I_J(x)` of `Δ` in the chart `c`. -/
def coeffC {k l : ℕ} (hkl : k + l = m) (x : Euc m) (I J : MultiIdx m k) : ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  HodgeLocal.hodgeCoeffC hkl x I J

/-- Weighted form Gram matrix `H_{IJ}(x) = √(det g(x)) G^{IJ}(x)` in the chart `c`. -/
def formWeight (k : ℕ) (x : Euc m) : Matrix (MultiIdx m k) (MultiIdx m k) ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  HodgeLocal.formWeight k x

/-- Riemannian volume density `√(det g(x))` in the chart `c`. -/
def volDensity (x : Euc m) : ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  HodgeLocal.gVolDensity x

theorem gInv_isSymm (x : Euc m) : (c.gInv x).IsSymm := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.gInv_isSymm x

theorem gInv_posDef (x : Euc m) : (c.gInv x).PosDef := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.gInv_posDef x

theorem contDiff_gInv (p q : Fin m) : ContDiff ℝ ∞ (fun x ↦ c.gInv x p q) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_gInv p q

theorem contDiff_coeffB {k l : ℕ} (hkl : k + l = m) (I J : MultiIdx m k) (q : Fin m) :
    ContDiff ℝ ∞ (fun x ↦ c.coeffB hkl x I J q) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_hodgeCoeffB hkl I J q

theorem contDiff_coeffC {k l : ℕ} (hkl : k + l = m) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x ↦ c.coeffC hkl x I J) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_hodgeCoeffC hkl I J

theorem formWeight_isSymm (k : ℕ) (x : Euc m) : (c.formWeight k x).IsSymm := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.formWeight_isSymm k x

theorem formWeight_posDef (k : ℕ) (x : Euc m) : (c.formWeight k x).PosDef := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.formWeight_posDef k x

theorem contDiff_formWeight (k : ℕ) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x ↦ c.formWeight k x I J) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_formWeight k I J

theorem exists_formWeight_bounds (k : ℕ) {K : Set (Euc m)} (hK : IsCompact K) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x ∈ K, ∀ v : MultiIdx m k → ℝ,
      c₁ * ∑ I : MultiIdx m k, (v I) ^ 2 ≤
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, c.formWeight k x I J * v I * v J ∧
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, c.formWeight k x I J * v I * v J ≤
        c₂ * ∑ I : MultiIdx m k, (v I) ^ 2 := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_forall_posDef_quadratic_bound hK
    (A := fun x ↦ c.formWeight k x)
    (fun I J ↦ (c.contDiff_formWeight k I J).continuous)
    (fun x ↦ c.formWeight_posDef k x)
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_forall_abs_le hK
    (ι := MultiIdx m k × MultiIdx m k)
    (f := fun p x ↦ c.formWeight k x p.1 p.2)
    (fun p ↦ (c.contDiff_formWeight k p.1 p.2).continuous)
  let N : ℝ := Fintype.card (MultiIdx m k)
  refine ⟨c₁, hc₁, N * M + 1, by positivity, fun x hx v ↦ ⟨hlow x hx v, ?_⟩⟩
  calc ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, c.formWeight k x I J * v I * v J
      ≤ ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, M * ((v I) ^ 2 + (v J) ^ 2) / 2 := by
        refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J _ ↦ ?_
        have hab : |v I * v J| ≤ ((v I) ^ 2 + (v J) ^ 2) / 2 := by
          rw [abs_mul, ← sq_abs (v I), ← sq_abs (v J)]
          nlinarith [sq_nonneg (|v I| - |v J|)]
        calc c.formWeight k x I J * v I * v J
            ≤ |c.formWeight k x I J * (v I * v J)| := by rw [← mul_assoc]; exact le_abs_self _
          _ = |c.formWeight k x I J| * |v I * v J| := abs_mul _ _
          _ ≤ M * (((v I) ^ 2 + (v J) ^ 2) / 2) :=
              mul_le_mul (hM (I, J) x hx) hab (abs_nonneg _) hM0
          _ = M * ((v I) ^ 2 + (v J) ^ 2) / 2 := by ring
    _ = N * M * ∑ I : MultiIdx m k, (v I) ^ 2 := by
        have hsp (I J : MultiIdx m k) :
            M * ((v I) ^ 2 + (v J) ^ 2) / 2 = (M / 2) * (v I) ^ 2 + (M / 2) * (v J) ^ 2 := by
          ring
        simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ (N * M + 1) * ∑ I : MultiIdx m k, (v I) ^ 2 := by
        have hnn : 0 ≤ ∑ I : MultiIdx m k, (v I) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith

section MetricChartPush

variable [T2Space M]

/-- Pushed-forward inverse-weight test form on `M` associated to multi-index `I` and compactly
supported smooth scalar function `φ` on `Euc m`. -/
def testForm {k : ℕ} (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) : SmoothForm (𝓡 m) M ℝ k :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  c.pushForm
    (HodgeLocal.invWeightTestForm k I φ)
    (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp)

theorem tsupport_testForm_subset {k : ℕ} (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).val ⊆
      c.e '' tsupport (φ : Euc m → ℝ) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact (c.tsupport_pushForm_subset (HodgeLocal.invWeightTestForm k I φ)
      (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp)).trans
    (image_mono (HodgeLocal.tsupport_invWeightTestForm_subset k I φ))

theorem isCompact_tsupport_testForm {k : ℕ} (I : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
      (c.testForm I φ hsupp).val) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact c.isCompact_tsupport_pushForm (HodgeLocal.invWeightTestForm k I φ)
    (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp)

omit [T2Space M] in
/-- Expressing the global `L²` pairing on `M` in chart coordinates when one factor has compact
support inside `range c.e`. -/
theorem integral_inner_eq_integral_formWeight (_hm : 0 < m) {k l : ℕ} (_hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k)
    (hsupp :
      (IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val) ∧
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ Set.range c.e) ∨
      (IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val) ∧
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ Set.range c.e)) :
    integralTopForm o (fun y ↦
        alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (β.val y) •
          riemannianVolumeForm o y) =
    ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
      c.formWeight k x I J * c.coord α I x * c.coord β J x := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  have hsubL : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (β.val y) •
        riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : α.val y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (β.val y) •
        riemannianVolumeForm o y = 0
      rw [h0', LinearMap.map_zero₂, zero_smul])) (isClosed_tsupport _)
  have hsubR : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (β.val y) •
        riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.val :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : β.val y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (β.val y) •
        riemannianVolumeForm o y = 0
      rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
  have hφr : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (β.val y) •
        riemannianVolumeForm o y) ⊆ Set.range c.e := by
    rcases hsupp with ⟨_, hr⟩ | ⟨_, hr⟩
    · exact hsubL.trans hr
    · exact hsubR.trans hr
  rw [c.integralTopForm_inner_mpullback_e hφr]
  have hcs : HasCompactSupport (fun x : Euc m ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((c.pullForm k α).val x) ((c.pullForm k β).val x)) := by
    rcases hsupp with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · have hcE :
          IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k α).val) :=
        ((c.openEmbedding.isCompact_preimage_iff hr).mpr hc).of_isClosed_subset
          (isClosed_tsupport _) (c.tsupport_pullForm_subset α)
      exact hasCompactSupport_inner_left (c.pullForm k α) (c.pullForm k β) hcE
    · have hcE :
          IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k β).val) :=
        ((c.openEmbedding.isCompact_preimage_iff hr).mpr hc).of_isClosed_subset
          (isClosed_tsupport _) (c.tsupport_pullForm_subset β)
      exact hasCompactSupport_inner_right (c.pullForm k α) (c.pullForm k β) hcE
  rw [← c.coe_pullForm k α, ← c.coe_pullForm k β]
  exact integralTopForm_inner_eq_integral_formWeight (c.pullForm k α) (c.pullForm k β) hcs

omit [T2Space M] in
/-- **Local Gårding inequality on `M`** in the coordinate chart `c`: for every compact
`K ⊆ Euc m`, there exist `c₀ > 0` and `C ≥ 0` bounding the coordinate gradient `L²` norm by
`∫_M ⟨Δ α, α⟩ vol + C ∫_M ⟨α, α⟩ vol` for forms supported in `c.e '' K`. -/
theorem garding_compactSupport (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    {K : Set (Euc m)} (hK : IsCompact K) :
    ∃ c₀ > 0, ∃ C ≥ 0, ∀ α : SmoothForm (𝓡 m) M ℝ k,
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ c.e '' K →
      c₀ * ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ p : Fin m,
          (fderiv ℝ (c.coord α I) x (stdBasis m p)) ^ 2 ≤
        integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
            ((SmoothForm.hodgeLaplacian o hkl α).val y) (α.val y) •
          riemannianVolumeForm o y) +
        C * integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
            (α.val y) (α.val y) •
          riemannianVolumeForm o y) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  obtain ⟨c₀, hc₀, C, hC, hG⟩ := HodgeLocal.garding_compactSupport hm hkl hK
  refine ⟨c₀, hc₀, C, hC, fun α hαK ↦ ?_⟩
  have hαr : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ Set.range c.e :=
    hαK.trans (image_subset_range _ _)
  have hpullK :
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k α).val ⊆ K := by
    intro x hx
    have hmem := hαK (c.tsupport_pullForm_subset α hx)
    obtain ⟨z, hzK, hzeq⟩ := hmem
    rwa [c.openEmbedding.injective hzeq] at hzK
  have hΔpull : c.pullForm k (SmoothForm.hodgeLaplacian o hkl α) =
      SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α) :=
    (c.pullForm_hodgeLaplacian hkl α).symm
  have hI1 : integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).val y) (α.val y) • riemannianVolumeForm o y) =
      integralTopForm (stdOrientation m)
        (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α)).val x)
          ((c.pullForm k α).val x) • riemannianVolumeForm (stdOrientation m) x) := by
    have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
          ((SmoothForm.hodgeLaplacian o hkl α).val y) (α.val y) • riemannianVolumeForm o y) ⊆
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val :=
      closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
        have h0' : α.val y = 0 := h0
        change alternatingFormInner (TangentSpace (𝓡 m) y) k
          ((SmoothForm.hodgeLaplacian o hkl α).val y) (α.val y) • riemannianVolumeForm o y = 0
        rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
    rw [c.integralTopForm_inner_mpullback_e (hsub.trans hαr)]
    have hΔval : mpullback (𝓡 m) (𝓡 m) c.e (SmoothForm.hodgeLaplacian o hkl α).val =
        (SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α)).val := by
      rw [← c.coe_pullForm k (SmoothForm.hodgeLaplacian o hkl α), hΔpull]
    rw [hΔval, ← c.coe_pullForm k α]
  have hI2 : integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.val y) (α.val y) • riemannianVolumeForm o y) =
      integralTopForm (stdOrientation m)
        (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((c.pullForm k α).val x) ((c.pullForm k α).val x) •
          riemannianVolumeForm (stdOrientation m) x) := by
    have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
          (α.val y) (α.val y) • riemannianVolumeForm o y) ⊆
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.val :=
      closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
        have h0' : α.val y = 0 := h0
        change alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (α.val y) •
          riemannianVolumeForm o y = 0
        rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
    rw [c.integralTopForm_inner_mpullback_e (hsub.trans hαr), ← c.coe_pullForm k α]
  rw [hI1, hI2]
  exact hG (c.pullForm k α) hpullK

/-- Testing any smooth `k`-form `α` on `M` against `c.testForm I φ hsupp` extracts
`∫ c.coord α I x * φ x`. -/
theorem integral_inner_testForm (_hm : 0 < m) {k l : ℕ} (_hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.val y) ((c.testForm I φ hsupp).val y) • riemannianVolumeForm o y) =
    ∫ x : Euc m, c.coord α I x * φ x := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  have hβr : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).val ⊆
      Set.range c.e := (c.tsupport_testForm_subset I φ hsupp).trans (image_subset_range _ _)
  have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.val y) ((c.testForm I φ hsupp).val y) • riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).val :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : (c.testForm I φ hsupp).val y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.val y) ((c.testForm I φ hsupp).val y) • riemannianVolumeForm o y = 0
      rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
  rw [c.integralTopForm_inner_mpullback_e (hsub.trans hβr)]
  have hpull_test : mpullback (𝓡 m) (𝓡 m) c.e (c.testForm I φ hsupp).val =
      (HodgeLocal.invWeightTestForm k I φ).val := by
    rw [← c.coe_pullForm k (c.testForm I φ hsupp)]
    exact congrArg Subtype.val (c.pullForm_pushForm (HodgeLocal.invWeightTestForm k I φ)
      (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp))
  rw [hpull_test, ← c.coe_pullForm k α]
  exact integralTopForm_inner_invWeightTestForm (c.pullForm k α) I φ hsupp

/-- **Scalar divergence-form weak identity on `M`**: testing `Δ α` against `c.testForm I φ hsupp`
yields the weak form of `-∂_p(g^{pq} ∂_q (c.coord α I))` plus smooth lower-order terms. -/
theorem integral_inner_hodgeLaplacian_testForm (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).val y) ((c.testForm I φ hsupp).val y) •
        riemannianVolumeForm o y) =
    ∫ x : Euc m,
      ((∑ p : Fin m, ∑ q : Fin m,
        c.gInv x p q * fderiv ℝ (c.coord α I) x (stdBasis m q) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m p)) +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) +
       ∑ J : MultiIdx m k,
        c.coeffC hkl x I J * c.coord α J x) * φ x) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  have hβr : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).val ⊆
      Set.range c.e := (c.tsupport_testForm_subset I φ hsupp).trans (image_subset_range _ _)
  have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).val y) ((c.testForm I φ hsupp).val y) •
        riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).val :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : (c.testForm I φ hsupp).val y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).val y) ((c.testForm I φ hsupp).val y) •
        riemannianVolumeForm o y = 0
      rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
  rw [c.integralTopForm_inner_mpullback_e (hsub.trans hβr)]
  have hpull_test : mpullback (𝓡 m) (𝓡 m) c.e (c.testForm I φ hsupp).val =
      (HodgeLocal.invWeightTestForm k I φ).val := by
    rw [← c.coe_pullForm k (c.testForm I φ hsupp)]
    exact congrArg Subtype.val (c.pullForm_pushForm (HodgeLocal.invWeightTestForm k I φ)
      (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp))
  have hΔpull : mpullback (𝓡 m) (𝓡 m) c.e (SmoothForm.hodgeLaplacian o hkl α).val =
      (SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α)).val := by
    rw [← c.coe_pullForm k (SmoothForm.hodgeLaplacian o hkl α)]
    exact congrArg Subtype.val (c.pullForm_hodgeLaplacian hkl α).symm
  rw [hpull_test, hΔpull]
  exact integralTopForm_inner_hodgeLaplacian_invWeightTestForm hm hkl (c.pullForm k α) I φ hsupp

end MetricChartPush

end MetricChart

end HodgeChart

end HodgeLocal

end TauCeti
