/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.RenaultINorm
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Subgroupoid
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Reduced Groupoid $C^*$-Algebra $C_r^*(\Sigma; G)$ and Fourier Coefficients

Given a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module
constructs the reduced twisted groupoid $C^*$-algebra `ReducedGroupoidCStar E` ($C_r^*(\Sigma; G)$)
and its Fourier coefficient embedding into `VanishingAtInfinitySection E` ($C_0(\Sigma; G)$):

1. **Fiber and direct-sum $\ell^2$-spaces**: `FiberL2 E x` ($\ell^2(\Sigma_x; G_x)$) and
   `GroupoidL2 E` ($\bigoplus_{x \in G^{(0)}}^2 \ell^2(\Sigma_x; G_x)$), realized via `lp · 2`.
2. **Left regular representations (`fiberRepCLM` and `directSumRepCLM`)**: Schur's test gives
   `‖fiberRepCLM f x‖ ≤ f.iNorm` and `‖directSumRepCLM f‖ ≤ f.iNorm`, yielding a non-unital
   $*$-algebra homomorphism from `CompactlySupportedSection E` into bounded operators on
   `GroupoidL2 E`.
3. **Reduced $C^*$-algebra (`ReducedGroupoidCStar E`)**: the operator-norm closure of the image of
   `CompactlySupportedSection E`, equipped with `NonUnitalCStarAlgebra`, spectral `PartialOrder`,
   `StarOrderedRing`, the canonical dense embedding `toReducedGroupoidCStar`, the reduced norm
   `reducedNorm`, and contractive $*$-homomorphic fiber representations `fiberRepOfCStar x` and
   `fiberRepStarAlgHom x`.
4. **Fourier coefficients and open support (`fourierCoeff`, `sectionOpenSupport`, `openSupport`)**:
   the contractive, injective linear map
   `fourierCoeff : ReducedGroupoidCStar E →L[ℂ] VanishingAtInfinitySection E` extending the
   inclusion $C_c(\Sigma; G) \hookrightarrow C_0(\Sigma; G)$, open supports
   `openSupport a = {γ | fourierCoeff a γ ≠ 0}`, and `sectionsSupportedIn E U`.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.FiberL2`, `CStarAlgebra.EtaleGroupoid.GroupoidL2`,
  `CStarAlgebra.EtaleGroupoid.fiberSingle`, `CStarAlgebra.EtaleGroupoid.groupoidSingle`,
  `CStarAlgebra.EtaleGroupoid.fiberProj`.
* `CStarAlgebra.EtaleGroupoid.fiberRepFun`, `CStarAlgebra.EtaleGroupoid.fiberRepFun_def`,
  `CStarAlgebra.EtaleGroupoid.fiberRepCLM`, `CStarAlgebra.EtaleGroupoid.directSumRepCLM`,
  `CStarAlgebra.EtaleGroupoid.directSumRepAlgHom`.
* `CStarAlgebra.EtaleGroupoid.ReducedGroupoidCStar`,
  `CStarAlgebra.EtaleGroupoid.instNonUnitalCStarAlgebraReducedGroupoidCStar`,
  `CStarAlgebra.EtaleGroupoid.instPartialOrderReducedGroupoidCStar`,
  `CStarAlgebra.EtaleGroupoid.instStarOrderedRingReducedGroupoidCStar`,
  `CStarAlgebra.EtaleGroupoid.toReducedGroupoidCStar`,
  `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.reducedNorm`,
  `CStarAlgebra.EtaleGroupoid.fiberRepOfCStar`,
  `CStarAlgebra.EtaleGroupoid.fiberRepStarAlgHom`,
  `CStarAlgebra.EtaleGroupoid.norm_le_of_forall_norm_fiberRepOfCStar_le`.
* `CStarAlgebra.EtaleGroupoid.fourierCoeff`, `CStarAlgebra.EtaleGroupoid.fourierCoeff_injective`,
  `CStarAlgebra.EtaleGroupoid.sectionOpenSupport`, `CStarAlgebra.EtaleGroupoid.openSupport`,
  `CStarAlgebra.EtaleGroupoid.sectionsSupportedIn`.

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology InnerProductSpace
open Filter CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section FiberAndGroupoidL2

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- The fiber Hilbert space $\ell^2(\Sigma_x; G_x)$ of square-summable sections of `E` along the
source fiber $G_x$. -/
abbrev FiberL2 (E : Twist G) (x : G) : Type _ :=
  lp (fun η : SourceFiber G x ↦ LineFiber E η.val) 2

/-- The direct-sum Hilbert space $\bigoplus_{x \in G^{(0)}}^2 \ell^2(\Sigma_x; G_x)$ carrying the
direct sum of all left regular fiber representations. -/
abbrev GroupoidL2 (E : Twist G) : Type _ :=
  lp (fun x : G ↦ FiberL2 E x) 2

/-- Single-arrow vector in `FiberL2 E x`. -/
noncomputable def fiberSingle (E : Twist G) {x : G} (η : SourceFiber G x)
    (v : LineFiber E η.val) : FiberL2 E x := by
  classical exact lp.single (E := fun η : SourceFiber G x ↦ LineFiber E η.val) 2 η v

@[simp] theorem fiberSingle_apply_self (E : Twist G) {x : G} (η : SourceFiber G x)
    (v : LineFiber E η.val) : fiberSingle E η v η = v := by
  classical exact lp.single_apply_self (E := fun η : SourceFiber G x ↦ LineFiber E η.val) 2 η v

theorem fiberSingle_apply_ne (E : Twist G) {x : G} {η₁ η₂ : SourceFiber G x}
    (h : η₂ ≠ η₁) (v : LineFiber E η₁.val) : fiberSingle E η₁ v η₂ = 0 := by
  classical exact lp.single_apply_ne (E := fun η : SourceFiber G x ↦ LineFiber E η.val) 2 η₁ v h

@[simp] theorem norm_fiberSingle (E : Twist G) {x : G} (η : SourceFiber G x)
    (v : LineFiber E η.val) : ‖fiberSingle E η v‖ = ‖v‖ := by
  classical
  exact lp.norm_single (p := (2 : ENNReal)) (E := fun η : SourceFiber G x ↦ LineFiber E η.val)
    (by norm_num) η v

theorem inner_fiberSingle_left (E : Twist G) {x : G} (η : SourceFiber G x)
    (v : LineFiber E η.val) (ξ : FiberL2 E x) :
    ⟪fiberSingle E η v, ξ⟫_ℂ = ⟪v, ξ η⟫_ℂ := by
  classical exact lp.inner_single_left (G := fun η : SourceFiber G x ↦ LineFiber E η.val) η v ξ

theorem inner_fiberSingle_right (E : Twist G) {x : G} (η : SourceFiber G x)
    (ξ : FiberL2 E x) (v : LineFiber E η.val) :
    ⟪ξ, fiberSingle E η v⟫_ℂ = ⟪ξ η, v⟫_ℂ := by
  rw [← inner_conj_symm, inner_fiberSingle_left, inner_conj_symm]

/-- Matrix-element extensionality for bounded operators on `FiberL2 E x`. -/
theorem fiberL2_ext_op {E : Twist G} {x : G} {A B : FiberL2 E x →L[ℂ] FiberL2 E x}
    (h : ∀ (η₁ η₂ : SourceFiber G x) (v₁ : LineFiber E η₁.val) (v₂ : LineFiber E η₂.val),
      ⟪fiberSingle E η₁ v₁, A (fiberSingle E η₂ v₂)⟫_ℂ =
        ⟪fiberSingle E η₁ v₁, B (fiberSingle E η₂ v₂)⟫_ℂ) :
    A = B := by
  have hsingle : ∀ (η₂ : SourceFiber G x) (v₂ : LineFiber E η₂.val),
      A (fiberSingle E η₂ v₂) = B (fiberSingle E η₂ v₂) := by
    intro η₂ v₂
    refine lp.ext (funext fun η₁ ↦ ?_)
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    let w := A (fiberSingle E η₂ v₂) η₁ - B (fiberSingle E η₂ v₂) η₁
    have h0 : ⟪fiberSingle E η₁ w, A (fiberSingle E η₂ v₂) - B (fiberSingle E η₂ v₂)⟫_ℂ = 0 := by
      rw [inner_sub_right, sub_eq_zero]
      exact h η₁ η₂ w v₂
    rwa [inner_fiberSingle_left E η₁] at h0
  ext ξ η₁
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  let u := A ξ η₁ - B ξ η₁
  have hadj : A.adjoint (fiberSingle E η₁ u) = B.adjoint (fiberSingle E η₁ u) := by
    refine lp.ext (funext fun η₂ ↦ ?_)
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    let w := A.adjoint (fiberSingle E η₁ u) η₂ - B.adjoint (fiberSingle E η₁ u) η₂
    have hw : ⟪fiberSingle E η₂ w, A.adjoint (fiberSingle E η₁ u) -
        B.adjoint (fiberSingle E η₁ u)⟫_ℂ = 0 := by
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, hsingle η₂ w, sub_self]
    rwa [inner_fiberSingle_left E η₂] at hw
  have h0 : ⟪fiberSingle E η₁ u, (A - B) ξ⟫_ℂ = 0 := by
    rw [sub_apply, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      hadj, sub_self]
  rwa [inner_fiberSingle_left E η₁] at h0

/-- Single-fiber vector in `GroupoidL2 E`. -/
noncomputable def groupoidSingle (E : Twist G) (x : G) (ξ : FiberL2 E x) : GroupoidL2 E := by
  classical exact lp.single 2 x ξ

@[simp] theorem groupoidSingle_apply_self (E : Twist G) (x : G) (ξ : FiberL2 E x) :
    groupoidSingle E x ξ x = ξ := by
  classical simp [groupoidSingle]

@[simp] theorem norm_groupoidSingle (E : Twist G) (x : G) (ξ : FiberL2 E x) :
    ‖groupoidSingle E x ξ‖ = ‖ξ‖ := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  simp [groupoidSingle, lp.norm_single]

/-- Canonical contractive projection `GroupoidL2 E →L[ℂ] FiberL2 E x` onto the `x`-th fiber. -/
noncomputable def fiberProj (E : Twist G) (x : G) : GroupoidL2 E →L[ℂ] FiberL2 E x where
  toFun Ξ := Ξ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (lp.lipschitzWith_one_eval 2 x).continuous

@[simp] theorem fiberProj_apply (E : Twist G) (x : G) (Ξ : GroupoidL2 E) :
    fiberProj E x Ξ = Ξ x := rfl

theorem norm_fiberProj_le (E : Twist G) (x : G) : ‖fiberProj E x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ξ ↦ by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) Ξ x

end FiberAndGroupoidL2

/-! ### Left Regular Fiber Representations and Schur Bound -/

section LeftRegularRepresentation

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] {E : Twist G}

/-- Pointwise formula for the left regular representation `(π_x(f) ξ)(γ)` on `SourceFiber G x`. -/
noncomputable def fiberRepFun (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x)
    (γ : SourceFiber G x) : LineFiber E γ.val :=
  ∑ α ∈ CompactlySupportedSection.rangeSupportFinset f γ.val.right,
    LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
      (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (f α.val)
        (ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
          by rw [gmul_left]; exact γ.property⟩))

/-- Definitional formula for `fiberRepFun`. -/
theorem fiberRepFun_def (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x)
    (γ : SourceFiber G x) :
    fiberRepFun f x ξ γ =
      ∑ α ∈ CompactlySupportedSection.rangeSupportFinset f γ.val.right,
        LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
          (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (f α.val)
            (ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
              by rw [gmul_left]; exact γ.property⟩)) := rfl

theorem fiberRepFun_eq_sum_of_subset (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x)
    (γ : SourceFiber G x) {F : Finset (RangeFiber G γ.val.right)}
    (hF : CompactlySupportedSection.rangeSupportFinset f γ.val.right ⊆ F) :
    fiberRepFun f x ξ γ =
      ∑ α ∈ F, LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
        (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (f α.val)
          (ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
            by rw [gmul_left]; exact γ.property⟩)) := by
  refine Finset.sum_subset hF fun α _ hαF ↦ ?_
  have hf0 : f α.val = 0 := by
    by_contra hne
    exact hαF (CompactlySupportedSection.mem_rangeSupportFinset_of_apply_ne_zero hne)
  simp [hf0]

private lemma norm_fiberRepFun_sq_le (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x)
    (γ : SourceFiber G x) :
    ‖fiberRepFun f x ξ γ‖ ^ 2 ≤
      f.iNorm * ∑ α ∈ CompactlySupportedSection.rangeSupportFinset f γ.val.right,
        ‖f α.val‖ *
          ‖ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
            by rw [gmul_left]; exact γ.property⟩‖ ^ 2 := by
  let F := CompactlySupportedSection.rangeSupportFinset f γ.val.right
  let a : RangeFiber G γ.val.right → ℝ := fun α ↦ Real.sqrt ‖f α.val‖
  let b : RangeFiber G γ.val.right → ℝ := fun α ↦
    Real.sqrt ‖f α.val‖ *
      ‖ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
        by rw [gmul_left]; exact γ.property⟩‖
  have hnorm_le : ‖fiberRepFun f x ξ γ‖ ≤ ∑ α ∈ F, a α * b α := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul]
    dsimp [a, b]
    rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have hcs : (∑ α ∈ F, a α * b α) ^ 2 ≤ (∑ α ∈ F, a α ^ 2) * (∑ α ∈ F, b α ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq F a b
  have ha_sum : ∑ α ∈ F, a α ^ 2 ≤ f.iNorm := by
    have heq : ∑ α ∈ F, a α ^ 2 = CompactlySupportedSection.rangeL1Norm f γ.val.right :=
      Finset.sum_congr rfl fun α _ ↦ Real.sq_sqrt (norm_nonneg _)
    rw [heq]
    exact CompactlySupportedSection.rangeL1Norm_le_iNorm f γ.val.right
  have hb_sum : ∑ α ∈ F, b α ^ 2 =
      ∑ α ∈ F, ‖f α.val‖ *
        ‖ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
          by rw [gmul_left]; exact γ.property⟩‖ ^ 2 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc ‖fiberRepFun f x ξ γ‖ ^ 2
      ≤ (∑ α ∈ F, a α * b α) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (fiberRepFun f x ξ γ)]) hnorm_le
    _ ≤ (∑ α ∈ F, a α ^ 2) * (∑ α ∈ F, b α ^ 2) := hcs
    _ ≤ f.iNorm * ∑ α ∈ F, b α ^ 2 :=
        mul_le_mul_of_nonneg_right ha_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = f.iNorm * ∑ α ∈ F,
          ‖f α.val‖ *
            ‖ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
              by rw [gmul_left]; exact γ.property⟩‖ ^ 2 := by
        rw [hb_sum]

/-- Square-summability and $I$-norm bound for `fiberRepFun`. -/
theorem memℓp_fiberRepFun (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x) :
    Memℓp (fiberRepFun f x ξ) 2 ∧
      ∑' γ : SourceFiber G x, ‖fiberRepFun f x ξ γ‖ ^ 2 ≤ (f.iNorm * ‖ξ‖) ^ 2 := by
  classical
  have hfin : ∀ s : Finset (SourceFiber G x),
      ∑ γ ∈ s, ‖fiberRepFun f x ξ γ‖ ^ 2 ≤ (f.iNorm * ‖ξ‖) ^ 2 := by
    intro s
    let sPair : Finset (Σ γ : SourceFiber G x, RangeFiber G γ.val.right) :=
      s.sigma fun γ ↦ CompactlySupportedSection.rangeSupportFinset f γ.val.right
    let φ : (Σ γ : SourceFiber G x, RangeFiber G γ.val.right) →
        (Σ η : SourceFiber G x, SourceFiber G η.val.right) := fun p ↦
      ⟨⟨gmul (ginv p.2.val) p.1.val (by rw [ginv_left]; exact p.2.property),
        by rw [gmul_left]; exact p.1.property⟩,
       ⟨p.2.val, by simp⟩⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨γ₁, α₁⟩ ⟨γ₂, α₂⟩ h
      have hα : α₁.val = α₂.val := congrArg (fun q ↦ q.2.val) h
      have hη : gmul (ginv α₁.val) γ₁.val (by rw [ginv_left]; exact α₁.property) =
          gmul (ginv α₂.val) γ₂.val (by rw [ginv_left]; exact α₂.property) :=
        congrArg (fun q ↦ q.1.val) h
      have h1 : gmul α₁.val (gmul (ginv α₁.val) γ₁.val (by rw [ginv_left]; exact α₁.property))
          (by rw [gmul_right, ginv_right]) =
          gmul α₂.val (gmul (ginv α₂.val) γ₂.val (by rw [ginv_left]; exact α₂.property))
          (by rw [gmul_right, ginv_right]) :=
        gmul_congr hα hη (by rw [gmul_right, ginv_right]) (by rw [gmul_right, ginv_right])
      have hγ : γ₁.val = γ₂.val :=
        (gmul_gmul_ginv_left α₁.property).symm.trans (h1.trans (gmul_gmul_ginv_left α₂.property))
      have hγ' : γ₁ = γ₂ := Subtype.ext hγ
      subst hγ'
      have hα' : α₁ = α₂ := Subtype.ext hα
      subst hα'
      rfl
    let sEta : Finset (SourceFiber G x) :=
      sPair.image fun p ↦
        ⟨gmul (ginv p.2.val) p.1.val (by rw [ginv_left]; exact p.2.property),
          by rw [gmul_left]; exact p.1.property⟩
    let sTarget : Finset (Σ η : SourceFiber G x, SourceFiber G η.val.right) :=
      sEta.sigma fun η ↦ CompactlySupportedSection.sourceSupportFinset f η.val.right
    have hsub : sPair.map ⟨φ, hφ_inj⟩ ⊆ sTarget := by
      intro q hq
      rcases Finset.mem_map.mp hq with ⟨⟨γ, α⟩, hp, rfl⟩
      rw [Finset.mem_sigma] at hp ⊢
      refine ⟨Finset.mem_image.mpr ⟨⟨γ, α⟩, Finset.mem_sigma.mpr hp, rfl⟩, ?_⟩
      have hα_supp := CompactlySupportedSection.mem_rangeSupportFinset_iff.mp hp.2
      rw [CompactlySupportedSection.mem_sourceSupportFinset_iff]
      exact hα_supp
    calc ∑ γ ∈ s, ‖fiberRepFun f x ξ γ‖ ^ 2
        ≤ ∑ γ ∈ s, f.iNorm *
            ∑ α ∈ CompactlySupportedSection.rangeSupportFinset f γ.val.right,
              ‖f α.val‖ *
                ‖ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
                  by rw [gmul_left]; exact γ.property⟩‖ ^ 2 :=
          Finset.sum_le_sum fun γ _ ↦ norm_fiberRepFun_sq_le f x ξ γ
      _ = f.iNorm * ∑ p ∈ sPair,
            ‖f p.2.val‖ *
              ‖ξ ⟨gmul (ginv p.2.val) p.1.val (by rw [ginv_left]; exact p.2.property),
                by rw [gmul_left]; exact p.1.property⟩‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_sigma]
      _ = f.iNorm * ∑ q ∈ sPair.map ⟨φ, hφ_inj⟩, ‖f q.2.val‖ * ‖ξ q.1‖ ^ 2 := by
          rw [Finset.sum_map]
          rfl
      _ ≤ f.iNorm * ∑ q ∈ sTarget, ‖f q.2.val‖ * ‖ξ q.1‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ f.iNorm_nonneg
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = f.iNorm * ∑ η ∈ sEta, ‖ξ η‖ ^ 2 *
            CompactlySupportedSection.sourceL1Norm f η.val.right := by
          congr 1
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [CompactlySupportedSection.sourceL1Norm_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      _ ≤ f.iNorm * ∑ η ∈ sEta, ‖ξ η‖ ^ 2 * f.iNorm := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ ↦ ?_) f.iNorm_nonneg
          exact mul_le_mul_of_nonneg_left (CompactlySupportedSection.sourceL1Norm_le_iNorm f _)
            (sq_nonneg _)
      _ = f.iNorm ^ 2 * ∑ η ∈ sEta, ‖ξ η‖ ^ 2 := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ f.iNorm ^ 2 * ‖ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ξ sEta
      _ = (f.iNorm * ‖ξ‖) ^ 2 := by ring
  have hsumm : Summable fun γ : SourceFiber G x ↦ ‖fiberRepFun f x ξ γ‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  refine ⟨memℓp_gen (by simpa using hsumm), Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

/-- Left regular fiber representation `π_x(f) : FiberL2 E x →L[ℂ] FiberL2 E x`. -/
noncomputable def fiberRepCLM (f : CompactlySupportedSection E) (x : G) :
    FiberL2 E x →L[ℂ] FiberL2 E x :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fiberRepFun f x ξ, (memℓp_fiberRepFun f x ξ).1⟩
      map_add' := fun ξ₁ ξ₂ ↦ lp.ext (funext fun γ ↦ by
        change fiberRepFun f x (ξ₁ + ξ₂) γ = fiberRepFun f x ξ₁ γ + fiberRepFun f x ξ₂ γ
        simp only [fiberRepFun, add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [LineFiber.fiberMul_add_right, LineFiber.fiberCast_add])
      map_smul' := fun c ξ ↦ lp.ext (funext fun γ ↦ by
        change fiberRepFun f x (c • ξ) γ = c • fiberRepFun f x ξ γ
        simp only [fiberRepFun, smul_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [LineFiber.fiberMul_smul_right, LineFiber.fiberCast_smul]) }
    f.iNorm
    fun ξ ↦ by
      have hpos : 0 < (2 : ENNReal).toReal := by norm_num
      let ψ : lp (fun η : SourceFiber G x ↦ LineFiber E η.val) 2 :=
        ⟨fiberRepFun f x ξ, (memℓp_fiberRepFun f x ξ).1⟩
      have hsq : ‖ψ‖ ^ (2 : ENNReal).toReal ≤ (f.iNorm * ‖ξ‖) ^ (2 : ENNReal).toReal := by
        rw [lp.norm_rpow_eq_tsum hpos]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        exact (memℓp_fiberRepFun f x ξ).2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg f.iNorm_nonneg (norm_nonneg _))).mp hsq

@[simp] theorem fiberRepCLM_apply (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x)
    (γ : SourceFiber G x) :
    fiberRepCLM f x ξ γ = fiberRepFun f x ξ γ := rfl

theorem norm_fiberRepCLM_le (f : CompactlySupportedSection E) (x : G) :
    ‖fiberRepCLM f x‖ ≤ f.iNorm :=
  LinearMap.mkContinuous_norm_le _ f.iNorm_nonneg _

theorem fiberRepCLM_add (f g : CompactlySupportedSection E) (x : G) :
    fiberRepCLM (f + g) x = fiberRepCLM f x + fiberRepCLM g x := by
  classical
  ext ξ γ
  simp only [add_apply, fiberRepCLM_apply]
  let F := CompactlySupportedSection.rangeSupportFinset f γ.val.right ∪
    CompactlySupportedSection.rangeSupportFinset g γ.val.right
  have hsub : CompactlySupportedSection.rangeSupportFinset (f + g) γ.val.right ⊆ F := by
    intro α hα
    simp only [F, Finset.mem_union, CompactlySupportedSection.mem_rangeSupportFinset_iff] at hα ⊢
    exact CompactlySupportedSection.sectionSupport_add_subset f g hα
  rw [fiberRepFun_eq_sum_of_subset (f + g) x ξ γ hsub]
  change ∑ α ∈ F, LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
      (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) ((f + g) α.val)
        (ξ ⟨gmul (ginv α.val) γ.val (by rw [ginv_left]; exact α.property),
          by rw [gmul_left]; exact γ.property⟩)) =
    fiberRepFun f x ξ γ + fiberRepFun g x ξ γ
  rw [fiberRepFun_eq_sum_of_subset f x ξ γ Finset.subset_union_left,
    fiberRepFun_eq_sum_of_subset g x ξ γ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (f α.val + g α.val) _) = _
  rw [LineFiber.fiberMul_add_left, LineFiber.fiberCast_add]

theorem fiberRepCLM_smul (c : ℂ) (f : CompactlySupportedSection E) (x : G) :
    fiberRepCLM (c • f) x = c • fiberRepCLM f x := by
  ext ξ γ
  simp only [smul_apply, fiberRepCLM_apply]
  have hsub : CompactlySupportedSection.rangeSupportFinset (c • f) γ.val.right ⊆
      CompactlySupportedSection.rangeSupportFinset f γ.val.right := by
    intro α hα
    rw [CompactlySupportedSection.mem_rangeSupportFinset_iff] at hα ⊢
    exact CompactlySupportedSection.sectionSupport_smul_subset c f hα
  rw [fiberRepFun_eq_sum_of_subset (c • f) x ξ γ hsub, fiberRepFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (c • f α.val) _) = _
  rw [LineFiber.fiberMul_smul_left, LineFiber.fiberCast_smul]

omit [IsEtaleGroupoid G] in
private lemma fiberSingle_apply_of_eq (E : Twist G) {x : G} {η₁ η₂ : SourceFiber G x}
    (h : η₁ = η₂) (v : LineFiber E η₂.val) :
    fiberSingle E η₂ v η₁ = LineFiber.fiberCast (congrArg Subtype.val h.symm) v := by
  subst h
  exact fiberSingle_apply_self E _ v

theorem inner_fiberRepCLM_single (f : CompactlySupportedSection E) (x : G)
    (η₁ η₂ : SourceFiber G x) (v₁ : LineFiber E η₁.val) (v₂ : LineFiber E η₂.val) :
    ⟪fiberSingle E η₁ v₁, fiberRepCLM f x (fiberSingle E η₂ v₂)⟫_ℂ =
      ⟪v₁, LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right (η₁.property.trans η₂.property.symm))
        (LineFiber.fiberMul (by simp)
          (f (gmul η₁.val (ginv η₂.val)
              (by rw [ginv_right, η₁.property, η₂.property]))) v₂)⟫_ℂ := by
  classical
  rw [inner_fiberSingle_left, fiberRepCLM_apply]
  let α₀ : RangeFiber G η₁.val.right :=
    ⟨gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property]), by simp⟩
  rw [fiberRepFun_eq_sum_of_subset f x (fiberSingle E η₂ v₂) η₁ (Finset.subset_insert _ _),
    Finset.sum_eq_single α₀]
  · have harg :
        (⟨gmul (ginv α₀.val) η₁.val
            (by simp [α₀.property]), by simp [η₁.property]⟩ : SourceFiber G x) = η₂ := by
      apply Subtype.ext
      exact LineFiber.gmul_ginv_gmul_left (η₁.property.trans η₂.property.symm)
    rw [fiberSingle_apply_of_eq E harg v₂]
    congr 1
    induction f α₀.val using LineFiber.ind with
    | h z₁ σ₁ =>
      induction v₂ using LineFiber.ind with
      | h z₂ σ₂ =>
        simp only [LineFiber.fiberCast_mk, LineFiber.fiberMul_mk]
  · intro α _ hα0
    have hne :
        (⟨gmul (ginv α.val) η₁.val
            (by simp [α.property]), by simp [η₁.property]⟩ : SourceFiber G x) ≠ η₂ := by
      intro heq
      apply hα0
      apply Subtype.ext
      have heq' : gmul (ginv α.val) η₁.val (by simp [α.property]) = η₂.val :=
          congrArg Subtype.val heq
      have h1 : gmul α.val η₂.val
          (by rw [← congrArg Quiver.Total.right heq', gmul_right, ginv_right]) = η₁.val := by
        calc gmul α.val η₂.val _
            = gmul α.val (gmul (ginv α.val) η₁.val (by simp [α.property]))
                (by rw [gmul_right, ginv_right]) :=
              gmul_congr rfl heq'.symm _ _
          _ = η₁.val := gmul_gmul_ginv_left α.property
      exact gmul_eq_cancel_right h1
    rw [fiberSingle_apply_ne E hne v₂]
    simp
  · intro hmem
    exact False.elim (hmem (Finset.mem_insert_self _ _))

theorem fiberRepCLM_star (f : CompactlySupportedSection E) (x : G) :
    fiberRepCLM (star f) x = star (fiberRepCLM f x) := by
  refine fiberL2_ext_op fun η₁ η₂ v₁ v₂ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_fiberRepCLM_single, ← inner_conj_symm (y := fiberSingle E η₂ v₂),
    inner_fiberRepCLM_single,
    LineFiber.inner_fiberMul_eq_inner_fiberStar (η₁.property.trans η₂.property.symm),
    ← inner_conj_symm (y := v₂)]
  congr 1
  have harg : ginv (gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property])) =
      gmul η₂.val (ginv η₁.val) (by rw [ginv_right, η₁.property, η₂.property]) :=
    (ginv_gmul η₁.val (ginv η₂.val) _).trans
      (gmul_congr (ginv_ginv η₂.val) rfl _ _)
  have hf_congr : LineFiber.fiberCast harg
      (f (ginv (gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property])))) =
      f (gmul η₂.val (ginv η₁.val) (by rw [ginv_right, η₁.property, η₂.property])) :=
    LineFiber.fiberCast_apply f.toFun harg
  dsimp [CompactlySupportedSection.star_apply]
  let α₂ := ginv (gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property]))
  rw [← hf_congr]
  induction f α₂ using LineFiber.ind with
  | h z₁ σ₁ =>
    induction v₁ using LineFiber.ind with
    | h z₂ σ₂ =>
      simp only [LineFiber.fiberCast_mk, LineFiber.fiberStar_mk, LineFiber.fiberMul_mk,
        star_star, E.inv_inv]

theorem fiberRepCLM_mul [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]
    (f g : CompactlySupportedSection E) (x : G) :
    fiberRepCLM (f * g) x = fiberRepCLM f x ∘L fiberRepCLM g x := by
  classical
  refine fiberL2_ext_op fun η₁ η₂ v₁ v₂ ↦ ?_
  rw [ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left (A := fiberRepCLM f x),
    ← ContinuousLinearMap.star_eq_adjoint, ← fiberRepCLM_star]
  let φ : SourceFiber G η₂.val.right ↪ SourceFiber G x :=
    ⟨fun β ↦ ⟨gmul β.val η₂.val (by simp [β.property]), by simp [η₂.property]⟩, fun β₁ β₂ h ↦ by
      have h1 := congrArg
        (fun ζ : SourceFiber G x ↦ gmul ζ.val (ginv η₂.val)
            (by rw [ginv_right, ζ.property, η₂.property])) h
      dsimp only at h1
      have hL : β₁.val = gmul (gmul β₁.val η₂.val (by simp [β₁.property])) (ginv η₂.val)
          (by rw [ginv_right, gmul_left, η₂.property]) :=
        gmul_eq_cancel_right rfl
      have hR : gmul (gmul β₂.val η₂.val (by simp [β₂.property])) (ginv η₂.val)
          (by rw [ginv_right, gmul_left, η₂.property]) = β₂.val :=
        (gmul_eq_cancel_right rfl).symm
      exact Subtype.ext (hL.trans (h1.trans hR))⟩
  let F_g := CompactlySupportedSection.sourceSupportFinset g η₂.val.right
  have htsum :
      ⟪fiberRepCLM (star f) x (fiberSingle E η₁ v₁),
          fiberRepCLM g x (fiberSingle E η₂ v₂)⟫_ℂ =
        ∑ ζ ∈ F_g.map φ,
          ⟪fiberRepCLM (star f) x (fiberSingle E η₁ v₁) ζ,
            fiberRepCLM g x (fiberSingle E η₂ v₂) ζ⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_eq_sum fun ζ hζ ↦ ?_
    have hg0 : fiberRepCLM g x (fiberSingle E η₂ v₂) ζ = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← inner_fiberSingle_left, inner_fiberRepCLM_single]
      have hgb : g (gmul ζ.val (ginv η₂.val) (by rw [ginv_right, ζ.property, η₂.property])) =
          0 := by
        by_contra hne
        let β : SourceFiber G η₂.val.right :=
          ⟨gmul ζ.val (ginv η₂.val) (by rw [ginv_right, ζ.property, η₂.property]), by simp⟩
        have hβ : β ∈ F_g :=
          CompactlySupportedSection.mem_sourceSupportFinset_of_apply_ne_zero (η := β) hne
        apply hζ
        refine Finset.mem_map.mpr ⟨β, hβ, Subtype.ext ?_⟩
        exact LineFiber.gmul_ginv_gmul_right (ζ.property.trans η₂.property.symm)
      rw [hgb, LineFiber.zero_fiberMul,
        ← LineFiber.mk_zero (Classical.arbitrary (E.Fiber _)),
        LineFiber.fiberCast_mk, LineFiber.mk_zero, inner_zero_right]
    rw [hg0, inner_zero_right]
  rw [htsum, Finset.sum_map, inner_fiberRepCLM_single,
    LineFiber.inner_fiberMul_eq_inner_fiberStar (η₁.property.trans η₂.property.symm),
    ← inner_conj_symm (y := v₂)]
  let γ₀ := gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property])
  have hγ₀_left : γ₀.left = η₂.val.right := by simp [γ₀]
  rw [CompactlySupportedSection.mul_apply,
    CompactlySupportedSection.convFun_eq_sum_of_subset
      (Finset.Subset.refl (CompactlySupportedSection.sourceSupportFinset g γ₀.left))]
  have hsum_comm :
      LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_left (η₁.property.trans η₂.property.symm))
        (LineFiber.fiberMul (by simp)
          (∑ β ∈ CompactlySupportedSection.sourceSupportFinset g γ₀.left,
            f.convTerm g γ₀ β).fiberStar v₁) =
      ∑ β ∈ CompactlySupportedSection.sourceSupportFinset g γ₀.left,
        LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_left (η₁.property.trans η₂.property.symm))
          (LineFiber.fiberMul (by simp) (f.convTerm g γ₀ β).fiberStar v₁) := by
    induction CompactlySupportedSection.sourceSupportFinset g γ₀.left using Finset.induction_on with
    | empty => simp [LineFiber.fiberStar_zero, LineFiber.zero_fiberMul]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, LineFiber.fiberStar_add,
        LineFiber.fiberMul_add_left, LineFiber.fiberCast_add, ih]
  rw [hsum_comm, inner_sum, map_sum]
  let e : SourceFiber G γ₀.left ≃ SourceFiber G η₂.val.right :=
    { toFun := fun β ↦ ⟨β.val, β.property.trans hγ₀_left⟩
      invFun := fun β' ↦ ⟨β'.val, β'.property.trans hγ₀_left.symm⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine Finset.sum_equiv e (s := g.sourceSupportFinset γ₀.left) (t := F_g)
    (fun β ↦ by simp [F_g, CompactlySupportedSection.mem_sourceSupportFinset_iff, e])
    fun β _ ↦ ?_
  rcases β with ⟨β_val, hβ⟩
  let β : SourceFiber G η₂.val.right := ⟨β_val, hβ.trans hγ₀_left⟩
  change _ = ⟪((fiberRepCLM (star f) x) (fiberSingle E η₁ v₁)) (φ β),
    ((fiberRepCLM g x) (fiberSingle E η₂ v₂)) (φ β)⟫_ℂ
  rw [← inner_fiberSingle_left, inner_fiberRepCLM_single]
  conv_rhs =>
    rw [← inner_conj_symm, ← inner_fiberSingle_left, inner_fiberRepCLM_single]
  congr 1
  rw [CompactlySupportedSection.convTerm_def]
  have harg_g : gmul (φ β).val (ginv η₂.val) (by rw [ginv_right, (φ β).property, η₂.property]) =
      β.val := by
    have hL : β.val = gmul (gmul β.val η₂.val (by simp [β.property])) (ginv η₂.val)
        (by rw [ginv_right, gmul_left, η₂.property]) :=
      gmul_eq_cancel_right rfl
    exact hL.symm
  have hg_congr : LineFiber.fiberCast harg_g
      (g (gmul (φ β).val (ginv η₂.val) (by rw [ginv_right, (φ β).property, η₂.property]))) =
          g β.val :=
    LineFiber.fiberCast_apply g.toFun harg_g
  have harg_f : ginv (gmul (φ β).val (ginv η₁.val) (by rw [ginv_right,
      (φ β).property, η₁.property])) =
      gmul γ₀ (ginv β.val) (by simp [γ₀, β.property]) := by
    have h1 : gmul (φ β).val (ginv η₁.val) (by rw [ginv_right, (φ β).property, η₁.property]) =
        gmul β.val (ginv γ₀) (by simp [γ₀, β.property]) := by
      dsimp [φ, γ₀]
      have hinv : ginv (gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property])) =
          gmul η₂.val (ginv η₁.val) (by rw [ginv_right, η₁.property, η₂.property]) :=
        (ginv_gmul η₁.val (ginv η₂.val) _).trans
          (gmul_congr (ginv_ginv η₂.val) rfl _ _)
      exact (gmul_assoc β.val η₂.val (ginv η₁.val) (by simp [β.property])
          (by rw [ginv_right, η₁.property, η₂.property])).trans
        (gmul_congr rfl hinv.symm _ _)
    exact (congrArg ginv h1).trans
      ((ginv_gmul β.val (ginv γ₀) _).trans (gmul_congr (ginv_ginv γ₀) rfl _ _))
  have hf_congr : LineFiber.fiberCast harg_f
      (f (ginv (gmul (φ β).val (ginv η₁.val) (by rw [ginv_right, (φ β).property, η₁.property])))) =
      f (gmul γ₀ (ginv β.val) (by simp [γ₀, β.property])) :=
    LineFiber.fiberCast_apply f.toFun harg_f
  let α_f := ginv (gmul (φ β).val (ginv η₁.val) (by rw [ginv_right, (φ β).property, η₁.property]))
  let α_g := gmul (φ β).val (ginv η₂.val) (by rw [ginv_right, (φ β).property, η₂.property])
  rw [CompactlySupportedSection.star_apply, ← hf_congr, ← hg_congr]
  have h_outer : gmul (ginv γ₀) η₁.val (by simp [γ₀]) = η₂.val :=
    (gmul_congr
      ((ginv_gmul η₁.val (ginv η₂.val) _).trans (gmul_congr (ginv_ginv η₂.val) rfl _ _))
      rfl _ _).trans (LineFiber.gmul_ginv_gmul_right (η₂.property.trans η₁.property.symm))
  have h_rhs_f : ginv (gmul γ₀ (ginv β.val) (by simp [γ₀, β.property])) =
      gmul (φ β).val (ginv η₁.val) (by rw [ginv_right, (φ β).property, η₁.property]) :=
    (congrArg ginv harg_f).symm.trans (ginv_ginv _)
  conv_rhs =>
    rw [← inner_conj_symm,
      LineFiber.inner_fiberMul_eq_inner_fiberStar ((φ β).property.trans η₂.property.symm),
      inner_conj_symm]
  congr 1
  induction f α_f using LineFiber.ind with
  | h z₁ σ₁ =>
    induction g α_g using LineFiber.ind with
    | h z₂ σ₂ =>
      induction v₁ using LineFiber.ind with
      | h w₁ τ₁ =>
        simp only [LineFiber.fiberCast_mk, LineFiber.fiberStar_mk, LineFiber.fiberMul_mk,
          star_mul]
        congr 1
        · ring
        · apply Subtype.ext
          calc E.mul (E.inv (E.mul σ₁.val σ₂.val _)) τ₁.val _
              = E.mul (E.mul (E.inv σ₂.val) (E.inv σ₁.val) _) τ₁.val _ := by
                congr 1
                exact E.inv_mul σ₁.val σ₂.val _
            _ = E.mul (E.inv σ₂.val) (E.mul (E.inv σ₁.val) τ₁.val _) _ :=
                E.mul_assoc (E.inv σ₂.val) (E.inv σ₁.val) τ₁.val _ _

end LeftRegularRepresentation

/-! ### Direct-Sum Representation and the Reduced Groupoid $C^*$-Algebra $C_r^*(\Sigma; G)$ -/

section ReducedCStarAlgebra

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] {E : Twist G}

/-- Membership in `ℓ^2` for the direct-sum representation image of `Ξ : GroupoidL2 E`. -/
theorem memℓp_directSumRep (f : CompactlySupportedSection E) (Ξ : GroupoidL2 E) :
    Memℓp (fun x : G ↦ fiberRepCLM f x (Ξ x)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum : Summable fun x : G ↦ f.iNorm ^ 2 * ‖Ξ x‖ ^ (2 : ENNReal).toReal :=
    ((lp.memℓp Ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)).mul_left (f.iNorm ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun x ↦ ?_) hsum
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hx := (fiberRepCLM f x).le_opNorm (Ξ x)
  calc ‖fiberRepCLM f x (Ξ x)‖ ^ 2
      ≤ (‖fiberRepCLM f x‖ * ‖Ξ x‖) ^ 2 :=
        sq_le_sq'
          (by nlinarith [norm_nonneg (fiberRepCLM f x (Ξ x)), norm_nonneg (fiberRepCLM f x),
            norm_nonneg (Ξ x)])
          hx
    _ ≤ (f.iNorm * ‖Ξ x‖) ^ 2 :=
        sq_le_sq'
          (by nlinarith [f.iNorm_nonneg, norm_nonneg (fiberRepCLM f x), norm_nonneg (Ξ x)])
          (mul_le_mul_of_nonneg_right (norm_fiberRepCLM_le f x) (norm_nonneg _))
    _ = f.iNorm ^ 2 * ‖Ξ x‖ ^ 2 := by ring

/-- Direct sum of the left regular fiber representations on `GroupoidL2 E`. -/
noncomputable def directSumRepCLM (f : CompactlySupportedSection E) :
    GroupoidL2 E →L[ℂ] GroupoidL2 E :=
  LinearMap.mkContinuous
    { toFun := fun Ξ ↦ ⟨fun x ↦ fiberRepCLM f x (Ξ x), memℓp_directSumRep f Ξ⟩
      map_add' := fun Ξ₁ Ξ₂ ↦
        lp.ext (funext fun x ↦ map_add (fiberRepCLM f x) (Ξ₁ x) (Ξ₂ x))
      map_smul' := fun c Ξ ↦
        lp.ext (funext fun x ↦ map_smul (fiberRepCLM f x) c (Ξ x)) }
    f.iNorm
    fun Ξ ↦ by
      have hpos : 0 < (2 : ENNReal).toReal := by norm_num
      let Ψ : lp (fun x : G ↦ FiberL2 E x) 2 :=
        ⟨fun x ↦ fiberRepCLM f x (Ξ x), memℓp_directSumRep f Ξ⟩
      have hsq : ‖Ψ‖ ^ (2 : ENNReal).toReal ≤ (f.iNorm * ‖Ξ‖) ^ (2 : ENNReal).toReal := by
        rw [lp.norm_rpow_eq_tsum hpos, Real.mul_rpow f.iNorm_nonneg (norm_nonneg Ξ),
          lp.norm_rpow_eq_tsum hpos, ← tsum_mul_left]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        refine Summable.tsum_le_tsum (fun x ↦ ?_)
          (((lp.memℓp Ψ).summable hpos).congr fun x ↦ by simp)
          ((((lp.memℓp Ξ).summable hpos).mul_left (f.iNorm ^ 2)).congr fun x ↦ by simp)
        have hx := (fiberRepCLM f x).le_opNorm (Ξ x)
        calc ‖Ψ x‖ ^ 2
            ≤ (‖fiberRepCLM f x‖ * ‖Ξ x‖) ^ 2 :=
              sq_le_sq'
                (by nlinarith [norm_nonneg (Ψ x), norm_nonneg (fiberRepCLM f x), norm_nonneg (Ξ x)])
                hx
          _ ≤ (f.iNorm * ‖Ξ x‖) ^ 2 :=
              sq_le_sq'
                (by nlinarith [f.iNorm_nonneg, norm_nonneg (fiberRepCLM f x), norm_nonneg (Ξ x)])
                (mul_le_mul_of_nonneg_right (norm_fiberRepCLM_le f x) (norm_nonneg _))
          _ = f.iNorm ^ 2 * ‖Ξ x‖ ^ 2 := by ring
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg f.iNorm_nonneg (norm_nonneg _))).mp hsq

@[simp] theorem directSumRepCLM_apply (f : CompactlySupportedSection E)
    (Ξ : GroupoidL2 E) (x : G) :
    directSumRepCLM f Ξ x = fiberRepCLM f x (Ξ x) := rfl

theorem norm_directSumRepCLM_le (f : CompactlySupportedSection E) :
    ‖directSumRepCLM f‖ ≤ f.iNorm :=
  LinearMap.mkContinuous_norm_le _ f.iNorm_nonneg _

section HausdorffLocallyCompact

variable [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

/-- Non-unital $*$-algebra homomorphism from $C_c(\Sigma; G)$ to $\mathcal{B}(\mathcal{H}_E)$. -/
noncomputable def directSumRepAlgHom (E : Twist G) :
    CompactlySupportedSection E →⋆ₙₐ[ℂ] (GroupoidL2 E →L[ℂ] GroupoidL2 E) where
  toFun := directSumRepCLM
  map_zero' := by
    ext Ξ x η
    simp only [directSumRepCLM_apply, fiberRepCLM_apply, zero_apply]
    unfold fiberRepFun
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : (0 : CompactlySupportedSection E) α.val = 0 := rfl
    rw [h0, LineFiber.zero_fiberMul, ← LineFiber.mk_zero (Classical.arbitrary (E.Fiber _)),
      LineFiber.fiberCast_mk, LineFiber.mk_zero]
  map_add' f g := by ext Ξ x; simp [fiberRepCLM_add]
  map_mul' f g := by ext Ξ x; simp [fiberRepCLM_mul]
  map_smul' c f := by ext Ξ x; simp [fiberRepCLM_smul]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.eq_adjoint_iff _ _ |>.mpr fun Ξ₁ Ξ₂ ↦ ?_
    simp only [lp.inner_eq_tsum, directSumRepCLM_apply]
    refine tsum_congr fun x ↦ ?_
    change ⟪fiberRepCLM (star f) x (Ξ₁ x), Ξ₂ x⟫_ℂ = ⟪Ξ₁ x, fiberRepCLM f x (Ξ₂ x)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← fiberRepCLM_star]

/-- The image of $C_c(\Sigma; G)$ inside $\mathcal{B}(\mathcal{H}_E)$ as a non-unital
$*$-subalgebra. -/
noncomputable def reducedGroupoidCStarSubalgebra (E : Twist G) :
    NonUnitalStarSubalgebra ℂ (GroupoidL2 E →L[ℂ] GroupoidL2 E) :=
  (directSumRepAlgHom E).range

/-- The reduced twisted groupoid $C^*$-algebra $C_r^*(\Sigma; G)$, defined as the operator-norm
closure of the image of $C_c(\Sigma; G)$ in $\mathcal{B}(\mathcal{H}_E)$. -/
def ReducedGroupoidCStar (E : Twist G) : Type _ :=
  ↥(reducedGroupoidCStarSubalgebra E).topologicalClosure

instance instCoeOutReducedGroupoidCStar (E : Twist G) :
    CoeOut (ReducedGroupoidCStar E) (GroupoidL2 E →L[ℂ] GroupoidL2 E) where
  coe a := a.val

instance instIsClosedReducedGroupoidCStarSubalgebraClosure (E : Twist G) :
    IsClosed ((reducedGroupoidCStarSubalgebra E).topologicalClosure :
      Set (GroupoidL2 E →L[ℂ] GroupoidL2 E)) :=
  (reducedGroupoidCStarSubalgebra E).isClosed_topologicalClosure

/-- Canonical `NonUnitalCStarAlgebra` structure on `ReducedGroupoidCStar E`. -/
noncomputable instance instNonUnitalCStarAlgebraReducedGroupoidCStar (E : Twist G) :
    NonUnitalCStarAlgebra (ReducedGroupoidCStar E) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra
    (reducedGroupoidCStarSubalgebra E).topologicalClosure

noncomputable instance instNormedSpaceRealReducedGroupoidCStar (E : Twist G) :
    NormedSpace ℝ (ReducedGroupoidCStar E) :=
  NormedSpace.restrictScalars ℝ ℂ (ReducedGroupoidCStar E)

instance instIsScalarTowerRealComplexReducedGroupoidCStar (E : Twist G) :
    IsScalarTower ℝ ℂ (ReducedGroupoidCStar E) where
  smul_assoc r c a := Subtype.ext (smul_assoc r c a.val)

instance instIsScalarTowerRealReducedGroupoidCStar (E : Twist G) :
    IsScalarTower ℝ (ReducedGroupoidCStar E) (ReducedGroupoidCStar E) where
  smul_assoc r a b := Subtype.ext (smul_assoc r a.val b.val)

instance instSMulCommClassRealReducedGroupoidCStar (E : Twist G) :
    SMulCommClass ℝ (ReducedGroupoidCStar E) (ReducedGroupoidCStar E) where
  smul_comm r a b := Subtype.ext (smul_comm r a.val b.val)

instance instStarModuleRealReducedGroupoidCStar (E : Twist G) :
    StarModule ℝ (ReducedGroupoidCStar E) where
  star_smul r a := by
    change star ((r : ℂ) • a) = (r : ℂ) • star a
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal]

/-- Spectral partial order on `ReducedGroupoidCStar E`. -/
noncomputable instance instPartialOrderReducedGroupoidCStar (E : Twist G) :
    PartialOrder (ReducedGroupoidCStar E) :=
  CStarAlgebra.spectralOrder (ReducedGroupoidCStar E)

/-- Spectral `StarOrderedRing` structure on `ReducedGroupoidCStar E`. -/
instance instStarOrderedRingReducedGroupoidCStar (E : Twist G) :
    StarOrderedRing (ReducedGroupoidCStar E) :=
  CStarAlgebra.spectralOrderedRing (ReducedGroupoidCStar E)

/-- Extensionality for elements of `ReducedGroupoidCStar E`. -/
@[ext] theorem ReducedGroupoidCStar.ext {a b : ReducedGroupoidCStar E}
    (h : (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) = (b : GroupoidL2 E →L[ℂ] GroupoidL2 E)) :
    a = b :=
  Subtype.ext h

@[simp] theorem ReducedGroupoidCStar.coe_zero :
    ((0 : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) = 0 := rfl

@[simp] theorem ReducedGroupoidCStar.coe_add (a b : ReducedGroupoidCStar E) :
    ((a + b : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) =
      (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) + (b : GroupoidL2 E →L[ℂ] GroupoidL2 E) := rfl

@[simp] theorem ReducedGroupoidCStar.coe_sub (a b : ReducedGroupoidCStar E) :
    ((a - b : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) =
      (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) - (b : GroupoidL2 E →L[ℂ] GroupoidL2 E) := rfl

@[simp] theorem ReducedGroupoidCStar.coe_smul (c : ℂ) (a : ReducedGroupoidCStar E) :
    ((c • a : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) =
      c • (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) := rfl

@[simp] theorem ReducedGroupoidCStar.coe_mul (a b : ReducedGroupoidCStar E) :
    ((a * b : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) =
      (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) * (b : GroupoidL2 E →L[ℂ] GroupoidL2 E) := rfl

@[simp] theorem ReducedGroupoidCStar.coe_star (a : ReducedGroupoidCStar E) :
    ((star a : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) =
      star (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) := rfl

/-- Canonical non-unital $*$-algebra embedding $C_c(\Sigma; G) \to C_r^*(\Sigma; G)$. -/
noncomputable def toReducedGroupoidCStar (E : Twist G) :
    CompactlySupportedSection E →⋆ₙₐ[ℂ] ReducedGroupoidCStar E where
  toFun f := ⟨directSumRepCLM f, NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨f, rfl⟩⟩
  map_zero' := Subtype.ext (directSumRepAlgHom E).map_zero'
  map_add' f g := Subtype.ext ((directSumRepAlgHom E).map_add' f g)
  map_mul' f g := Subtype.ext ((directSumRepAlgHom E).map_mul' f g)
  map_smul' c f := Subtype.ext ((directSumRepAlgHom E).map_smul' c f)
  map_star' f := Subtype.ext ((directSumRepAlgHom E).map_star' f)

@[simp] theorem coe_toReducedGroupoidCStar (f : CompactlySupportedSection E) :
    (toReducedGroupoidCStar E f : GroupoidL2 E →L[ℂ] GroupoidL2 E) = directSumRepCLM f := rfl

theorem denseRange_toReducedGroupoidCStar (E : Twist G) :
    DenseRange (toReducedGroupoidCStar E) := by
  classical
  intro a
  rw [mem_closure_iff_nhds]
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  rcases Metric.mem_closure_iff.mp a.property ε hε with ⟨_, ⟨f, rfl⟩, hdist⟩
  rw [dist_comm] at hdist
  exact ⟨toReducedGroupoidCStar E f, hball hdist, ⟨f, rfl⟩⟩

/-- The reduced $C^*$-norm $\|f\|_r$ on $C_c(\Sigma; G)$. -/
noncomputable def CompactlySupportedSection.reducedNorm (f : CompactlySupportedSection E) : ℝ :=
  ‖toReducedGroupoidCStar E f‖

/-- Definitional formula for `CompactlySupportedSection.reducedNorm`. -/
theorem CompactlySupportedSection.reducedNorm_def (f : CompactlySupportedSection E) :
    f.reducedNorm = ‖toReducedGroupoidCStar E f‖ := rfl

theorem CompactlySupportedSection.reducedNorm_nonneg (f : CompactlySupportedSection E) :
    0 ≤ f.reducedNorm :=
  norm_nonneg _

theorem CompactlySupportedSection.reducedNorm_le_iNorm (f : CompactlySupportedSection E) :
    f.reducedNorm ≤ f.iNorm :=
  norm_directSumRepCLM_le f

/-- Contractive fiber representation
$\pi_x : C_r^*(\Sigma; G) \to \mathcal{B}(\ell^2(\Sigma_x; G_x))$ extending `fiberRepCLM · x`. -/
noncomputable def fiberRepOfCStar (E : Twist G) (x : G) :
    ReducedGroupoidCStar E →L[ℂ] (FiberL2 E x →L[ℂ] FiberL2 E x) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ fiberProj E x ∘L (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) ∘L
        (by classical exact lp.singleContinuousLinearMap ℂ (fun y : G ↦ FiberL2 E y) 2 x)
      map_add' := fun a b ↦ by ext ξ γ; simp [ReducedGroupoidCStar.coe_add]
      map_smul' := fun c a ↦ by ext ξ γ; simp [ReducedGroupoidCStar.coe_smul] }
    1
    fun a ↦ by
      classical
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun ξ ↦ ?_
      change ‖(a : GroupoidL2 E →L[ℂ] GroupoidL2 E)
          (lp.singleContinuousLinearMap ℂ (fun y : G ↦ FiberL2 E y) 2 x ξ) x‖ ≤ ‖a‖ * ‖ξ‖
      have hsingle : ‖lp.singleContinuousLinearMap ℂ (fun y : G ↦ FiberL2 E y) 2 x ξ‖ = ‖ξ‖ := by
        have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
        exact lp.norm_single (by norm_num : (0 : ENNReal) < 2) x ξ
      have ha_norm : ‖(a : GroupoidL2 E →L[ℂ] GroupoidL2 E)‖ = ‖a‖ := rfl
      exact (lp.norm_apply_le_norm (by norm_num) _ x).trans
        (((a : GroupoidL2 E →L[ℂ] GroupoidL2 E).le_opNorm _).trans (by rw [hsingle, ha_norm]))

@[simp] theorem fiberRepOfCStar_toReducedGroupoidCStar (x : G) (f : CompactlySupportedSection E) :
    fiberRepOfCStar E x (toReducedGroupoidCStar E f) = fiberRepCLM f x := by
  classical ext ξ η; simp [fiberRepOfCStar]

theorem norm_fiberRepOfCStar_le (x : G) (a : ReducedGroupoidCStar E) :
    ‖fiberRepOfCStar E x a‖ ≤ ‖a‖ := by
  have hop : ‖fiberRepOfCStar E x‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((fiberRepOfCStar E x).le_opNorm a).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg a)).trans_eq (one_mul ‖a‖))

/-- Every element of `ReducedGroupoidCStar E` acts fiberwise on `GroupoidL2 E` via
`fiberRepOfCStar E x`. -/
theorem coe_reducedGroupoidCStar_apply (a : ReducedGroupoidCStar E)
    (Ξ : GroupoidL2 E) (x : G) :
    (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ x = fiberRepOfCStar E x a (Ξ x) := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  let C : ℝ := ‖Ξ‖ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hC)
  rcases Metric.mem_closure_iff.mp (denseRange_toReducedGroupoidCStar E a) δ hδ with
    ⟨_, ⟨f, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist
  let d : ReducedGroupoidCStar E := a - toReducedGroupoidCStar E f
  have hsplit : (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ x - fiberRepOfCStar E x a (Ξ x) =
      (d : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ x - fiberRepOfCStar E x d (Ξ x) := by
    simp only [d, ReducedGroupoidCStar.coe_sub, sub_apply, map_sub,
      fiberRepOfCStar_toReducedGroupoidCStar, coe_toReducedGroupoidCStar, directSumRepCLM_apply]
    abel
  rw [hsplit]
  have h1 : ‖(d : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ x‖ ≤ δ * ‖Ξ‖ :=
    (lp.norm_apply_le_norm (by norm_num) _ x).trans
      (((d : GroupoidL2 E →L[ℂ] GroupoidL2 E).le_opNorm Ξ).trans
        (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)))
  have h2 : ‖fiberRepOfCStar E x d (Ξ x)‖ ≤ δ * ‖Ξ‖ :=
    ((fiberRepOfCStar E x d).le_opNorm (Ξ x)).trans
      (mul_le_mul ((norm_fiberRepOfCStar_le x d).trans hdist.le)
        (lp.norm_apply_le_norm (by norm_num) Ξ x) (norm_nonneg _) hδ.le)
  calc ‖(d : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ x - fiberRepOfCStar E x d (Ξ x)‖
      ≤ δ * ‖Ξ‖ + δ * ‖Ξ‖ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * C * δ := by nlinarith
    _ = ε := by dsimp [δ]; field_simp [hC.ne']

@[simp] theorem fiberRepOfCStar_mul (x : G) (a b : ReducedGroupoidCStar E) :
    fiberRepOfCStar E x (a * b) = fiberRepOfCStar E x a * fiberRepOfCStar E x b := by
  classical
  ext ξ η
  have hsingle :
      (lp.singleContinuousLinearMap ℂ (fun y : G ↦ FiberL2 E y) 2 x ξ) x = ξ := by simp
  change ((a * b : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E)
      (lp.singleContinuousLinearMap ℂ (fun y : G ↦ FiberL2 E y) 2 x ξ) x η =
    (fiberRepOfCStar E x a (fiberRepOfCStar E x b ξ)) η
  rw [ReducedGroupoidCStar.coe_mul, mul_apply_eq_comp,
    coe_reducedGroupoidCStar_apply, coe_reducedGroupoidCStar_apply, hsingle]

@[simp] theorem fiberRepOfCStar_star (x : G) (a : ReducedGroupoidCStar E) :
    fiberRepOfCStar E x (star a) = star (fiberRepOfCStar E x a) := by
  classical
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ξ₁ ξ₂ ↦ ?_
  let ι := lp.singleContinuousLinearMap ℂ (fun y : G ↦ FiberL2 E y) 2 x
  have hL : ⟪fiberRepOfCStar E x (star a) ξ₁, ξ₂⟫_ℂ =
      ⟪((star a : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) (ι ξ₁), ι ξ₂⟫_ℂ := by
    conv_rhs => rw [lp.inner_eq_tsum]
    symm
    refine (tsum_eq_single x fun y hy ↦ ?_).trans ?_
    · have hy0 : (ι ξ₂) y = 0 := by simp [ι, lp.single_apply, hy]
      rw [hy0, inner_zero_right]
    · change ⟪((star a : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) (ι ξ₁) x,
        (ι ξ₂) x⟫_ℂ = _
      rw [coe_reducedGroupoidCStar_apply]
      simp [ι]
  have hR : ⟪(ι ξ₁), (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) (ι ξ₂)⟫_ℂ =
      ⟪ξ₁, fiberRepOfCStar E x a ξ₂⟫_ℂ := by
    conv_lhs => rw [lp.inner_eq_tsum]
    refine (tsum_eq_single x fun y hy ↦ ?_).trans ?_
    · have hy0 : (ι ξ₁) y = 0 := by simp [ι, lp.single_apply, hy]
      rw [hy0, inner_zero_left]
    · change ⟪(ι ξ₁) x, (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) (ι ξ₂) x⟫_ℂ = _
      rw [coe_reducedGroupoidCStar_apply]
      simp [ι]
  rw [hL, ReducedGroupoidCStar.coe_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, hR]

/-- Fiber representation
$\pi_x : C_r^*(\Sigma; G) \to⋆ₙₐ[\mathbb{C}] \mathcal{B}(\ell^2(\Sigma_x; G_x))$ as a non-unital
$*$-algebra homomorphism. -/
noncomputable def fiberRepStarAlgHom (E : Twist G) (x : G) :
    ReducedGroupoidCStar E →⋆ₙₐ[ℂ] (FiberL2 E x →L[ℂ] FiberL2 E x) where
  toFun := fiberRepOfCStar E x
  map_zero' := map_zero (fiberRepOfCStar E x)
  map_add' := map_add (fiberRepOfCStar E x)
  map_mul' := fiberRepOfCStar_mul x
  map_smul' := map_smul (fiberRepOfCStar E x)
  map_star' := fiberRepOfCStar_star x

@[simp] theorem fiberRepStarAlgHom_apply (E : Twist G) (x : G) (a : ReducedGroupoidCStar E) :
    fiberRepStarAlgHom E x a = fiberRepOfCStar E x a := rfl

/-- Direct-sum norm bound: if `‖fiberRepOfCStar E x a‖ ≤ C` for all `x : G` and `0 ≤ C`, then
`‖a‖ ≤ C`. -/
theorem norm_le_of_forall_norm_fiberRepOfCStar_le {a : ReducedGroupoidCStar E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : G, ‖fiberRepOfCStar E x a‖ ≤ C) : ‖a‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) hC fun Ξ ↦ ?_
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  let Ψ : GroupoidL2 E := (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ
  have hsq : ‖Ψ‖ ^ (2 : ENNReal).toReal ≤ (C * ‖Ξ‖) ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum hpos, Real.mul_rpow hC (norm_nonneg Ξ),
      lp.norm_rpow_eq_tsum hpos, ← tsum_mul_left]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.tsum_le_tsum (fun x ↦ ?_)
      (((lp.memℓp Ψ).summable hpos).congr fun x ↦ by simp)
      ((((lp.memℓp Ξ).summable hpos).mul_left (C ^ 2)).congr fun x ↦ by simp)
    have hx : Ψ x = fiberRepOfCStar E x a (Ξ x) := coe_reducedGroupoidCStar_apply a Ξ x
    rw [hx]
    calc ‖fiberRepOfCStar E x a (Ξ x)‖ ^ 2
        ≤ (‖fiberRepOfCStar E x a‖ * ‖Ξ x‖) ^ 2 :=
          sq_le_sq'
            (by nlinarith [norm_nonneg (fiberRepOfCStar E x a (Ξ x)),
                  norm_nonneg (fiberRepOfCStar E x a), norm_nonneg (Ξ x)])
            ((fiberRepOfCStar E x a).le_opNorm (Ξ x))
      _ ≤ (C * ‖Ξ x‖) ^ 2 :=
          sq_le_sq'
            (by nlinarith [hC, norm_nonneg (fiberRepOfCStar E x a), norm_nonneg (Ξ x)])
            (mul_le_mul_of_nonneg_right (h x) (norm_nonneg (Ξ x)))
      _ = C ^ 2 * ‖Ξ x‖ ^ 2 := by ring
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

end HausdorffLocallyCompact

end ReducedCStarAlgebra

/-! ### Fourier Coefficients and Open Support -/

section FourierCoefficients

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
  [LocallyCompactSpace (Quiver.Total G)] {E : Twist G}

/-- Raw $\gamma$-th Fourier coefficient of $a \in C_r^*(\Sigma; G)$ extracted from the left regular
fiber representation at $s(\gamma)$. -/
noncomputable def fourierCoeffRaw (a : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    LineFiber E γ :=
  let σ : E.Fiber γ := Classical.arbitrary (E.Fiber γ)
  let u₀ : SourceFiber G γ.left := ⟨gunit γ.left, gunit_left γ.left⟩
  let e₀ : LineFiber E (gunit γ.left) :=
    LineFiber.mk 1 ⟨E.unitEmbed 1 γ.left, E.proj_unitEmbed 1 γ.left⟩
  let η₀ : SourceFiber G γ.left := ⟨γ, rfl⟩
  LineFiber.mk
    ⟪fiberSingle E η₀ (LineFiber.mk 1 σ), fiberRepOfCStar E γ.left a (fiberSingle E u₀ e₀)⟫_ℂ σ

theorem norm_fourierCoeffRaw_apply_le (a : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    ‖fourierCoeffRaw a γ‖ ≤ ‖a‖ := by
  dsimp [fourierCoeffRaw]
  set σ : E.Fiber γ := Classical.arbitrary (E.Fiber γ)
  set u₀ : SourceFiber G γ.left := ⟨gunit γ.left, gunit_left γ.left⟩
  set e₀ : LineFiber E (gunit γ.left) :=
    LineFiber.mk 1 ⟨E.unitEmbed 1 γ.left, E.proj_unitEmbed 1 γ.left⟩
  set η₀ : SourceFiber G γ.left := ⟨γ, rfl⟩
  rw [LineFiber.norm_mk]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, LineFiber.norm_mk]
  have h1 : ‖fiberSingle E η₀ (LineFiber.mk 1 σ)‖ = 1 := by simp
  have h2 : ‖fiberSingle E u₀ e₀‖ = 1 := by rw [norm_fiberSingle, he₀]
  calc ‖⟪fiberSingle E η₀ (LineFiber.mk 1 σ),
          fiberRepOfCStar E γ.left a (fiberSingle E u₀ e₀)⟫_ℂ‖
      ≤ ‖fiberSingle E η₀ (LineFiber.mk 1 σ)‖ *
          ‖fiberRepOfCStar E γ.left a (fiberSingle E u₀ e₀)‖ := norm_inner_le_norm _ _
    _ = ‖fiberRepOfCStar E γ.left a (fiberSingle E u₀ e₀)‖ := by rw [h1, one_mul]
    _ ≤ ‖fiberRepOfCStar E γ.left a‖ * ‖fiberSingle E u₀ e₀‖ :=
          (fiberRepOfCStar E γ.left a).le_opNorm _
    _ ≤ ‖a‖ * 1 :=
          mul_le_mul (norm_fiberRepOfCStar_le γ.left a) h2.le (norm_nonneg _) (norm_nonneg _)
    _ = ‖a‖ := mul_one _

theorem fourierCoeffRaw_add (a b : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    fourierCoeffRaw (a + b) γ = fourierCoeffRaw a γ + fourierCoeffRaw b γ := by
  dsimp [fourierCoeffRaw]
  rw [map_add, add_apply, inner_add_right, LineFiber.mk_add_mk]

theorem fourierCoeffRaw_smul (c : ℂ) (a : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    fourierCoeffRaw (c • a) γ = c • fourierCoeffRaw a γ := by
  dsimp [fourierCoeffRaw]
  rw [map_smul, smul_apply, inner_smul_right, LineFiber.smul_mk]

theorem fourierCoeffRaw_sub (a b : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    fourierCoeffRaw (a - b) γ = fourierCoeffRaw a γ - fourierCoeffRaw b γ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, fourierCoeffRaw_add, fourierCoeffRaw_smul,
    neg_one_smul, ← sub_eq_add_neg]

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma mk_mul_unitEmbed_one (E : Twist G) {γ₁ γ₂ u : Quiver.Total G}
    (hu : u = gunit γ₁.left) (hleft : γ₁.left = u.right)
    (harg : gmul γ₁ u hleft = γ₂) (hγ : γ₁ = γ₂) (z : ℂ) (τ : E.Fiber γ₁) :
    LineFiber.fiberCast harg
      (LineFiber.fiberMul (by exact hleft) (LineFiber.mk z τ)
        (LineFiber.mk 1 ⟨E.unitEmbed 1 γ₁.left, (E.proj_unitEmbed 1 γ₁.left).trans hu.symm⟩)) =
    LineFiber.fiberCast hγ (LineFiber.mk z τ) := by
  subst hu
  subst hγ
  rw [LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, LineFiber.fiberCast_mk, mul_one]
  congr 1
  apply Subtype.ext
  have hl : γ₁.left = (E.proj τ.val).left := congrArg Quiver.Total.left τ.property.symm
  calc E.mul τ.val (E.unitEmbed 1 γ₁.left) (by rw [τ.property, E.proj_unitEmbed]; rfl)
      = E.mul τ.val (E.unitEmbed 1 (E.proj τ.val).left) (by rw [E.proj_unitEmbed]; rfl) := by
        congr 1
        exact congrArg (E.unitEmbed 1) hl
    _ = τ.val := E.mul_unitEmbed_one τ.val

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma mk_inner_unit_eq_self (E : Twist G) {γ : Quiver.Total G}
    (σ : E.Fiber γ) (v : LineFiber E γ) :
    LineFiber.mk ⟪LineFiber.mk 1 σ, v⟫_ℂ σ = v := by
  induction v using LineFiber.ind with
  | h z τ =>
    obtain ⟨u, hu, _⟩ := E.existsUnique_smulCircle_of_proj_eq (τ.property.trans σ.property.symm)
    have hτ : τ = ⟨E.smulCircle u σ.val, (E.proj_smulCircle u σ.val).trans σ.property⟩ :=
        Subtype.ext hu.symm
    subst hτ
    have hstar : star (u : ℂ) * (u : ℂ) = 1 := by
      have h1 : ((Complex.normSq (u : ℂ) : ℝ) : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply] at h1
      exact h1
    have h1 : LineFiber.mk z ⟨E.smulCircle u σ.val, (E.proj_smulCircle u σ.val).trans σ.property⟩ =
        LineFiber.mk (z * (u : ℂ)) σ := by
      rw [← LineFiber.mk_smulCircle u (z * (u : ℂ)) σ]
      congr 1
      calc z = 1 * z := (one_mul z).symm
        _ = (star (u : ℂ) * (u : ℂ)) * z := by rw [hstar]
        _ = star (u : ℂ) * (z * (u : ℂ)) := by ring
    rw [h1, LineFiber.inner_mk, star_one, one_mul, ← h1]

theorem fourierCoeffRaw_toReducedGroupoidCStar (f : CompactlySupportedSection E)
    (γ : Quiver.Total G) :
    fourierCoeffRaw (toReducedGroupoidCStar E f) γ = f γ := by
  dsimp [fourierCoeffRaw]
  set σ : E.Fiber γ := Classical.arbitrary (E.Fiber γ)
  set u₀ : SourceFiber G γ.left := ⟨gunit γ.left, gunit_left γ.left⟩
  set e₀ : LineFiber E (gunit γ.left) :=
    LineFiber.mk 1 ⟨E.unitEmbed 1 γ.left, E.proj_unitEmbed 1 γ.left⟩
  set η₀ : SourceFiber G γ.left := ⟨γ, rfl⟩
  have harg : gmul η₀.val (ginv u₀.val) (by rw [ginv_right]; rfl) = γ := by
    calc gmul η₀.val (ginv u₀.val) (by rw [ginv_right]; rfl)
        = gmul γ (gunit γ.left) (by rw [gunit_right]) := by
          change gmul γ (ginv (gunit γ.left)) _ = _
          congr 1; exact ginv_gunit γ.left
      _ = γ := gmul_gunit γ rfl
  have hu : u₀.val = gunit (gmul η₀.val (ginv u₀.val) (by rw [ginv_right]; rfl)).left := by
    rw [harg]
  have he₀ : e₀ = LineFiber.mk 1
      ⟨E.unitEmbed 1 (gmul η₀.val (ginv u₀.val) (by rw [ginv_right]; rfl)).left,
        (E.proj_unitEmbed 1 _).trans hu.symm⟩ := by
    simp only [e₀, harg]
  rw [fiberRepOfCStar_toReducedGroupoidCStar, inner_fiberRepCLM_single]
  have hprod : LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right
      (η₀.property.trans u₀.property.symm))
      (LineFiber.fiberMul (by simp)
        (f (gmul η₀.val (ginv u₀.val) (by rw [ginv_right]; rfl))) e₀) = f γ := by
    rw [he₀]
    have hcast := LineFiber.fiberCast_apply f.toFun harg
    induction hv : f (gmul η₀.val (ginv u₀.val) (by rw [ginv_right]; rfl)) using LineFiber.ind with
    | h z τ =>
      rw [hv] at hcast
      exact (mk_mul_unitEmbed_one E hu _
        (LineFiber.gmul_ginv_gmul_right (η₀.property.trans u₀.property.symm)) harg z τ).trans hcast
  rw [hprod]
  exact mk_inner_unit_eq_self E σ (f γ)

/-- Continuity of the raw Fourier coefficient section `fourierCoeffRaw a`. -/
theorem isContinuousSection_fourierCoeffRaw (a : ReducedGroupoidCStar E) :
    IsContinuousSection E (fourierCoeffRaw a) := by
  intro B S hB hS hproj
  have hex : ∀ n : ℕ, ∃ g : CompactlySupportedSection E,
      dist a (toReducedGroupoidCStar E g) < 1 / ((n : ℝ) + 1) := by
    intro n
    rcases Metric.mem_closure_iff.mp (denseRange_toReducedGroupoidCStar E a)
      (1 / ((n : ℝ) + 1)) (by positivity) with ⟨_, ⟨g, rfl⟩, hg⟩
    exact ⟨g, hg⟩
  choose g hg using hex
  have hunif : TendstoUniformly
      (fun n : ℕ ↦ fun b : B ↦ LineFiber.coord ⟨S b, hproj b⟩ (g n b.val))
      (fun b : B ↦ LineFiber.coord ⟨S b, hproj b⟩ (fourierCoeffRaw a b.val)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn b ↦ ?_⟩
    have hdiff : LineFiber.coord ⟨S b, hproj b⟩ (g n b.val) -
        LineFiber.coord ⟨S b, hproj b⟩ (fourierCoeffRaw a b.val) =
        (LineFiber.equivOfLift ⟨S b, hproj b⟩).symm
          (fourierCoeffRaw (toReducedGroupoidCStar E (g n) - a) b.val) := by
      rw [fourierCoeffRaw_sub, fourierCoeffRaw_toReducedGroupoidCStar]
      exact (map_sub (LineFiber.equivOfLift ⟨S b, hproj b⟩).symm (g n b.val)
        (fourierCoeffRaw a b.val)).symm
    rw [dist_eq_norm, norm_sub_rev, hdiff, LinearIsometryEquiv.norm_map]
    have h1 : ‖toReducedGroupoidCStar E (g n) - a‖ < 1 / ((n : ℝ) + 1) := by
      rw [← dist_eq_norm, dist_comm]
      exact hg n
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    linarith [norm_fourierCoeffRaw_apply_le (toReducedGroupoidCStar E (g n) - a) b.val]
  exact hunif.continuous ((Filter.Eventually.of_forall fun n ↦
    (g n).continuous_toFun B S hB hS hproj).frequently)

/-- Vanishing at infinity of the norm of `fourierCoeffRaw a`. -/
theorem tendsto_cocompact_fourierCoeffRaw (a : ReducedGroupoidCStar E) :
    Tendsto (fun γ ↦ ‖fourierCoeffRaw a γ‖) (cocompact (Quiver.Total G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := denseRange_toReducedGroupoidCStar E a
  rcases Metric.mem_closure_iff.mp hdense (ε / 2) (half_pos hε) with ⟨_, ⟨f, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist
  have h0 := (f.toVanishingAtInfinitySection.tendsto_norm_cocompact).eventually
    (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
  filter_upwards [h0] with γ hγ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hγ ⊢
  calc ‖fourierCoeffRaw a γ‖
      ≤ ‖f γ‖ + ‖fourierCoeffRaw a γ - f γ‖ := norm_le_insert' _ _
    _ = ‖f γ‖ + ‖fourierCoeffRaw (a - toReducedGroupoidCStar E f) γ‖ := by
        rw [← fourierCoeffRaw_toReducedGroupoidCStar f γ, ← fourierCoeffRaw_sub]
    _ ≤ ‖f γ‖ + ‖a - toReducedGroupoidCStar E f‖ :=
        add_le_add_right (norm_fourierCoeffRaw_apply_le _ γ) _
    _ < ε / 2 + ε / 2 := add_lt_add hγ hdist
    _ = ε := add_halves ε

/-- Contractive Fourier coefficient map `j : C_r^*(Σ; G) →L[ℂ] C_0(Σ; G)`. -/
noncomputable def fourierCoeff : ReducedGroupoidCStar E →L[ℂ] VanishingAtInfinitySection E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        { toFun := fourierCoeffRaw a
          continuous_toFun := isContinuousSection_fourierCoeffRaw a
          tendsto_norm_cocompact := tendsto_cocompact_fourierCoeffRaw a }
      map_add' := fun a b ↦ VanishingAtInfinitySection.ext fun γ ↦ fourierCoeffRaw_add a b γ
      map_smul' := fun c a ↦ VanishingAtInfinitySection.ext fun γ ↦ fourierCoeffRaw_smul c a γ }
    1
    fun a ↦ by
      rw [one_mul]
      refine VanishingAtInfinitySection.norm_le_of_forall_apply_le (norm_nonneg a) fun γ ↦ ?_
      exact norm_fourierCoeffRaw_apply_le a γ

@[simp] theorem fourierCoeff_apply (a : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    fourierCoeff a γ = fourierCoeffRaw a γ := rfl

theorem norm_fourierCoeff_le (a : ReducedGroupoidCStar E) : ‖fourierCoeff a‖ ≤ ‖a‖ := by
  have hop : ‖(fourierCoeff : ReducedGroupoidCStar E →L[ℂ] VanishingAtInfinitySection E)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖fourierCoeff a‖
      ≤ ‖(fourierCoeff : ReducedGroupoidCStar E →L[ℂ] VanishingAtInfinitySection E)‖ * ‖a‖ :=
        fourierCoeff.le_opNorm a
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg a)
    _ = ‖a‖ := one_mul ‖a‖

@[simp] theorem fourierCoeff_toReducedGroupoidCStar (f : CompactlySupportedSection E) :
    fourierCoeff (toReducedGroupoidCStar E f) = f.toVanishingAtInfinitySection :=
  VanishingAtInfinitySection.ext fun γ ↦ fourierCoeffRaw_toReducedGroupoidCStar f γ

theorem CompactlySupportedSection.supNorm_le_reducedNorm (f : CompactlySupportedSection E) :
    f.supNorm ≤ f.reducedNorm := by
  calc f.supNorm
      = ‖f.toVanishingAtInfinitySection‖ := rfl
    _ = ‖fourierCoeff (toReducedGroupoidCStar E f)‖ := by rw [fourierCoeff_toReducedGroupoidCStar]
    _ ≤ ‖toReducedGroupoidCStar E f‖ := norm_fourierCoeff_le _
    _ = f.reducedNorm := rfl

/-- Injectivity of the Fourier coefficient map $j : C_r^*(\Sigma; G) \to C_0(\Sigma; G)$. -/
theorem fourierCoeff_injective : Function.Injective (fourierCoeff (E := E)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hmat : ∀ (x : G) (η₁ η₂ : SourceFiber G x)
      (v₁ : LineFiber E η₁.val) (v₂ : LineFiber E η₂.val),
      ⟪fiberSingle E η₁ v₁, fiberRepOfCStar E x a (fiberSingle E η₂ v₂)⟫_ℂ = 0 := by
    intro x η₁ η₂ v₁ v₂
    have hdense := denseRange_toReducedGroupoidCStar E a
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_zero_right]
    let C : ℝ := ‖v₁‖ * ‖v₂‖ + 1
    have hC : 0 < C := by positivity
    let δ : ℝ := ε / (2 * C)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hC)
    rcases Metric.mem_closure_iff.mp hdense δ hδ with ⟨_, ⟨f, rfl⟩, hdist⟩
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hdist' : ‖a - toReducedGroupoidCStar E f‖ ≤ δ := by
      rw [norm_sub_rev]
      exact hdist.le
    let γ₀ := gmul η₁.val (ginv η₂.val) (by rw [ginv_right, η₁.property, η₂.property])
    have hfnorm : ‖f γ₀‖ ≤ δ := by
      have hf0 : f γ₀ = (fourierCoeff (toReducedGroupoidCStar E f) - fourierCoeff a) γ₀ := by
        rw [ha]; simp
      rw [hf0, ← map_sub]
      exact (norm_fourierCoeffRaw_apply_le _ γ₀).trans hdist.le
    have h1 :
        ‖⟪fiberSingle E η₁ v₁,
          fiberRepOfCStar E x (a - toReducedGroupoidCStar E f) (fiberSingle E η₂ v₂)⟫_ℂ‖ ≤
          ‖v₁‖ * ‖v₂‖ * δ := by
      calc ‖⟪fiberSingle E η₁ v₁,
              fiberRepOfCStar E x (a - toReducedGroupoidCStar E f) (fiberSingle E η₂ v₂)⟫_ℂ‖
          ≤ ‖fiberSingle E η₁ v₁‖ *
              ‖fiberRepOfCStar E x (a - toReducedGroupoidCStar E f) (fiberSingle E η₂ v₂)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖fiberSingle E η₁ v₁‖ *
              (‖fiberRepOfCStar E x (a - toReducedGroupoidCStar E f)‖ *
                ‖fiberSingle E η₂ v₂‖) :=
            mul_le_mul_of_nonneg_left
              ((fiberRepOfCStar E x _).le_opNorm _) (norm_nonneg _)
        _ = ‖v₁‖ * (‖fiberRepOfCStar E x (a - toReducedGroupoidCStar E f)‖ * ‖v₂‖) := by
            rw [norm_fiberSingle, norm_fiberSingle]
        _ ≤ ‖v₁‖ * (δ * ‖v₂‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                ((norm_fiberRepOfCStar_le x _).trans hdist') (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖v₁‖ * ‖v₂‖ * δ := by ring
    have h2 :
        ‖⟪fiberSingle E η₁ v₁,
          fiberRepOfCStar E x (toReducedGroupoidCStar E f) (fiberSingle E η₂ v₂)⟫_ℂ‖ ≤
          ‖v₁‖ * ‖v₂‖ * δ := by
      rw [fiberRepOfCStar_toReducedGroupoidCStar, inner_fiberRepCLM_single]
      calc ‖⟪v₁, _⟫_ℂ‖
          ≤ ‖v₁‖ * ‖LineFiber.fiberCast _ (LineFiber.fiberMul _ (f γ₀) v₂)‖ :=
            norm_inner_le_norm _ _
        _ = ‖v₁‖ * (‖f γ₀‖ * ‖v₂‖) := by
            rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul]
        _ ≤ ‖v₁‖ * (δ * ‖v₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfnorm (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖v₁‖ * ‖v₂‖ * δ := by ring
    have hsplit :
        ⟪fiberSingle E η₁ v₁, fiberRepOfCStar E x a (fiberSingle E η₂ v₂)⟫_ℂ =
          ⟪fiberSingle E η₁ v₁,
            fiberRepOfCStar E x (a - toReducedGroupoidCStar E f) (fiberSingle E η₂ v₂)⟫_ℂ +
          ⟪fiberSingle E η₁ v₁,
            fiberRepOfCStar E x (toReducedGroupoidCStar E f) (fiberSingle E η₂ v₂)⟫_ℂ := by
      rw [← inner_add_right, ← add_apply, ← map_add, sub_add_cancel]
    calc ‖⟪fiberSingle E η₁ v₁, fiberRepOfCStar E x a (fiberSingle E η₂ v₂)⟫_ℂ‖
        ≤ ‖v₁‖ * ‖v₂‖ * δ + ‖v₁‖ * ‖v₂‖ * δ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 * (‖v₁‖ * ‖v₂‖) * δ := by ring
      _ ≤ 2 * C * δ := by
          gcongr
          linarith
      _ = ε := by
          dsimp [δ]
          field_simp [hC.ne']
  have hrep0 : ∀ x : G, fiberRepOfCStar E x a = 0 := fun x ↦
    fiberL2_ext_op fun η₁ η₂ v₁ v₂ ↦ by simp [hmat x η₁ η₂ v₁ v₂]
  apply ReducedGroupoidCStar.ext
  ext Ξ x γ
  simp only [ReducedGroupoidCStar.coe_zero, zero_apply]
  rw [coe_reducedGroupoidCStar_apply a Ξ x, hrep0 x, zero_apply, FunLike.coe_zero, Pi.zero_apply]

end FourierCoefficients

/-! ### Open Support and Sections Supported in Open Sets -/

section SectionOpenSupport

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] {E : Twist G}

/-- The open (set-theoretic) support `{γ ∈ G | f γ ≠ 0}` of a section `f : ∀ γ, LineFiber E γ`,
as opposed to its closed topological support `sectionSupport E f = closure {γ | f γ ≠ 0}`. -/
def sectionOpenSupport (E : Twist G) (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    Set (Quiver.Total G) :=
  {γ : Quiver.Total G | f γ ≠ 0}

/-- Definitional formula for `sectionOpenSupport`. -/
theorem sectionOpenSupport_def (E : Twist G) (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    sectionOpenSupport E f = {γ : Quiver.Total G | f γ ≠ 0} := rfl

@[simp] theorem mem_sectionOpenSupport_iff {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    {γ : Quiver.Total G} :
    γ ∈ sectionOpenSupport E f ↔ f γ ≠ 0 := Iff.rfl

theorem sectionOpenSupport_subset_sectionSupport (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    sectionOpenSupport E f ⊆ sectionSupport E f :=
  subset_closure

@[simp] theorem closure_sectionOpenSupport_eq_sectionSupport
    (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    closure (sectionOpenSupport E f) = sectionSupport E f := rfl

/-- The open support of any continuous section `f` is open in `Quiver.Total G`. -/
theorem isOpen_sectionOpenSupport {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) : IsOpen (sectionOpenSupport E f) := by
  rw [isOpen_iff_mem_nhds]
  intro γ₀ hγ₀
  obtain ⟨B, S, hB, hγ₀B, hS, hproj⟩ := E.locallyTrivial γ₀
  have hcont := hf B S hB hS hproj
  have hne : LineFiber.coord ⟨S ⟨γ₀, hγ₀B⟩, hproj ⟨γ₀, hγ₀B⟩⟩ (f γ₀) ≠ 0 := fun h0 ↦
    hγ₀ (by rw [← LineFiber.mk_coord ⟨S ⟨γ₀, hγ₀B⟩, hproj ⟨γ₀, hγ₀B⟩⟩ (f γ₀), h0,
      LineFiber.mk_zero])
  have hopenB : IsOpen {b : B | LineFiber.coord ⟨S b, hproj b⟩ (f b.val) ≠ 0} :=
    isOpen_ne.preimage hcont
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopenB
  refine Filter.mem_of_superset ((hB.isOpen.inter hVopen).mem_nhds ⟨hγ₀B, ?_⟩) ?_
  · have : (⟨γ₀, hγ₀B⟩ : B) ∈ {b : B | LineFiber.coord ⟨S b, hproj b⟩ (f b.val) ≠ 0} := hne
    rwa [← hVeq] at this
  · intro γ ⟨hγB, hγV⟩ h0
    have hmem : (⟨γ, hγB⟩ : B) ∈ {b : B | LineFiber.coord ⟨S b, hproj b⟩ (f b.val) ≠ 0} := by
      rwa [← hVeq]
    exact hmem (by
      have h0' : f γ = 0 := h0
      dsimp only [Set.mem_ofPred_eq]
      rw [h0', ← LineFiber.mk_zero ⟨S ⟨γ, hγB⟩, hproj ⟨γ, hγB⟩⟩, LineFiber.coord_mk])

/-- If `f ∈ C_0(Σ; G)` satisfies `sectionOpenSupport E f.toFun ⊆ U`, then the restricted norm
`u ↦ ‖f u.1‖` vanishes at infinity on `U` in the subspace topology. -/
theorem VanishingAtInfinitySection.tendsto_norm_cocompact_subtype
    (f : VanishingAtInfinitySection E) {U : Set (Quiver.Total G)}
    (hU : sectionOpenSupport E f.toFun ⊆ U) :
    Tendsto (fun u : U ↦ ‖f u.val‖) (cocompact U) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := (f.tendsto_norm_cocompact).eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
  rcases mem_cocompact.mp hc with ⟨C, hC_comp, hC_sub⟩
  let K : Set (Quiver.Total G) := {γ | ε / 2 ≤ ‖f γ‖}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (IsContinuousSection.continuous_norm f.continuous_toFun)
  have hK_sub_C : K ⊆ C := fun γ hγ ↦ by
    by_contra hnotC
    have hlt : dist ‖f γ‖ 0 < ε / 2 := hC_sub hnotC
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith [show ε / 2 ≤ ‖f γ‖ from hγ]
  have hK_comp : IsCompact K := hC_comp.of_isClosed_subset hK_closed hK_sub_C
  have hK_sub_U : K ⊆ U := fun γ hγ ↦ hU fun h0 ↦ by
    have hle : ε / 2 ≤ ‖f γ‖ := hγ
    rw [h0, norm_zero] at hle
    linarith
  let L : Set U := Subtype.val ⁻¹' K
  have hL_img : Subtype.val '' L = K := Set.image_preimage_eq_iff.mpr (by simpa using hK_sub_U)
  have hL_comp : IsCompact L :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hL_img.symm ▸ hK_comp)
  refine mem_cocompact.mpr ⟨L, hL_comp, fun u hu ↦ ?_⟩
  have hlt : ‖f u.val‖ < ε / 2 := lt_of_not_ge hu
  change dist ‖f u.val‖ 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

end SectionOpenSupport

section OpenSupport

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
  [LocallyCompactSpace (Quiver.Total G)] {E : Twist G}

/-- The open support `supp(a) = {γ ∈ G | j(a)(γ) ≠ 0}` of an element `a ∈ C_r^*(Σ; G)`. -/
def openSupport (a : ReducedGroupoidCStar E) : Set (Quiver.Total G) :=
  {γ : Quiver.Total G | fourierCoeff a γ ≠ 0}

/-- Definitional formula for `openSupport`. -/
theorem openSupport_def (a : ReducedGroupoidCStar E) :
    openSupport a = {γ : Quiver.Total G | fourierCoeff a γ ≠ 0} := rfl

theorem openSupport_eq_sectionOpenSupport (a : ReducedGroupoidCStar E) :
    openSupport a = sectionOpenSupport E (fourierCoeff a).toFun := rfl

@[simp] theorem mem_openSupport_iff (a : ReducedGroupoidCStar E) (γ : Quiver.Total G) :
    γ ∈ openSupport a ↔ fourierCoeff a γ ≠ 0 := Iff.rfl

theorem isOpen_openSupport (a : ReducedGroupoidCStar E) : IsOpen (openSupport a) :=
  isOpen_sectionOpenSupport (fourierCoeff a).continuous_toFun

/-- The subalgebra image `C_c(Σ|_U; U) ⊆ C_r^*(Σ; G)` of compactly supported sections whose support
is contained in `U`. -/
def sectionsSupportedIn (E : Twist G) (U : Set (Quiver.Total G)) :
    Set (ReducedGroupoidCStar E) :=
  {a | ∃ f : CompactlySupportedSection E,
    sectionSupport E f.toFun ⊆ U ∧ toReducedGroupoidCStar E f = a}

theorem sectionsSupportedIn_mono {U V : Set (Quiver.Total G)} (hUV : U ⊆ V) :
    sectionsSupportedIn E U ⊆ sectionsSupportedIn E V := by
  rintro a ⟨f, hf, rfl⟩
  exact ⟨f, hf.trans hUV, rfl⟩

end OpenSupport

end CStarAlgebra.EtaleGroupoid
