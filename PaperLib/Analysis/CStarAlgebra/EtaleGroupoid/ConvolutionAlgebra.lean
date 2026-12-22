/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Twist

import Mathlib.Topology.UrysohnsLemma

/-!
# Compactly Supported Twist Sections, Local Trivializations, and Involution

Given a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module
constructs the involutive complex vector space `C_c(Σ; G)` of compactly supported continuous
sections of the associated Hermitian complex line bundle:

1. **Line-bundle fiber transport and local circle transitions**: `LineFiber.fiberCast` algebraic
   lemmas, twist inversion involution `Twist.inv_inv`, and continuity of local circle transitions
   `Twist.exists_continuous_circle_of_proj_eq` via the closed graph theorem.
2. **Compactly supported sections (`CompactlySupportedSection E`)**: complex vector space structure,
   embedding into `VanishingAtInfinitySection E` (`C_0(Σ; G)`), pointwise multiplication by
   continuous scalar functions, bisection-supported section constructors `bisectionSection`, and
   point-value realization `exists_compactlySupportedSection_apply_eq`.
3. **Involution (`star`)**: fiberwise conjugate-linear inversion
   `(f^*)(\gamma) = \overline{f(\gamma^{-1})}` preserving continuity and compact support, with
   `InvolutiveStar`, `StarAddMonoid`, and `StarModule ℂ` instances.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.Twist.inv_inv`
* `CStarAlgebra.EtaleGroupoid.Twist.exists_continuous_circle_of_proj_eq`
* `CStarAlgebra.EtaleGroupoid.sectionSupport`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.toVanishingAtInfinitySection`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.supNorm`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.smulContinuousMap`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.smulRealContinuousMap`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.bisectionSection`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.exists_compactlySupportedSection_apply_eq`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.instInvolutiveStar`

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology
open Filter CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section FiberCastAndTransition

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

@[simp] theorem LineFiber.coord_zero {E : Twist G} {γ : Quiver.Total G} (σ : E.Fiber γ) :
    LineFiber.coord σ 0 = 0 := by
  rw [← LineFiber.mk_zero σ, LineFiber.coord_mk]

@[simp] theorem LineFiber.fiberCast_eq_zero_iff {E : Twist G} {γ₁ γ₂ : Quiver.Total G}
    (h : γ₁ = γ₂) (v : LineFiber E γ₁) :
    LineFiber.fiberCast h v = 0 ↔ v = 0 := by
  subst h; rfl

@[simp] theorem LineFiber.norm_fiberCast {E : Twist G} {γ₁ γ₂ : Quiver.Total G}
    (h : γ₁ = γ₂) (v : LineFiber E γ₁) :
    ‖LineFiber.fiberCast h v‖ = ‖v‖ := by
  subst h; rfl

theorem LineFiber.fiberCast_add {E : Twist G} {γ₁ γ₂ : Quiver.Total G}
    (h : γ₁ = γ₂) (v₁ v₂ : LineFiber E γ₁) :
    LineFiber.fiberCast h (v₁ + v₂) = LineFiber.fiberCast h v₁ + LineFiber.fiberCast h v₂ := by
  subst h; rfl

theorem LineFiber.fiberCast_smul {E : Twist G} {γ₁ γ₂ : Quiver.Total G}
    (h : γ₁ = γ₂) (c : ℂ) (v : LineFiber E γ₁) :
    LineFiber.fiberCast h (c • v) = c • LineFiber.fiberCast h v := by
  subst h; rfl

theorem LineFiber.fiberCast_apply {E : Twist G} (f : ∀ γ : Quiver.Total G, LineFiber E γ)
    {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) :
    LineFiber.fiberCast h (f γ₁) = f γ₂ := by
  subst h; rfl

/-- Involution law `(σ⁻¹)⁻¹ = σ` in a twist `E`. -/
@[simp] theorem Twist.inv_inv (E : Twist G) (σ : E.carrier) : E.inv (E.inv σ) = σ := by
  calc E.inv (E.inv σ)
      = E.mul (E.inv (E.inv σ)) (E.unitEmbed 1 (E.proj (E.inv (E.inv σ))).left)
          (by simp [E.proj_unitEmbed]) := (E.mul_unitEmbed_one _).symm
    _ = E.mul (E.inv (E.inv σ)) (E.mul (E.inv σ) σ (by simp [E.proj_inv]))
          (by rw [E.proj_mul, gmul_right]; simp [E.proj_inv]) := by
          congr 1
          exact (congrArg (E.unitEmbed 1) (by simp [E.proj_inv])).trans
            (E.inv_mul_cancel σ).symm
    _ = E.mul (E.mul (E.inv (E.inv σ)) (E.inv σ) (by simp [E.proj_inv])) σ
          (by rw [E.proj_mul, gmul_left]; simp [E.proj_inv]) :=
          (E.mul_assoc _ _ _ (by simp [E.proj_inv]) (by simp [E.proj_inv])).symm
    _ = E.mul (E.unitEmbed 1 (E.proj σ).right) σ
          (by rw [E.proj_unitEmbed, gunit_left]) := by
          congr 1
          exact (E.inv_mul_cancel (E.inv σ)).trans
            (congrArg (E.unitEmbed 1) (by simp [E.proj_inv]))
    _ = σ := E.unitEmbed_one_mul σ

/-- **Continuity of local circle transitions**: if `S₁, S₂ : X → E.carrier` are two continuous
local sections of a twist `E` with the same projection `E.proj (S₁ x) = E.proj (S₂ x)`, then the
unique circle transition `u : X → Circle` satisfying `E.smulCircle (u x) (S₂ x) = S₁ x` is
continuous (by the closed graph theorem on compact `Circle` into Hausdorff `E.carrier`). -/
theorem Twist.exists_continuous_circle_of_proj_eq (E : Twist G) {X : Type*} [TopologicalSpace X]
    {S₁ S₂ : X → E.carrier} (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hproj : ∀ x : X, E.proj (S₁ x) = E.proj (S₂ x)) :
    ∃ u : X → Circle, Continuous u ∧ ∀ x : X, E.smulCircle (u x) (S₂ x) = S₁ x := by
  choose u hu_eq hu_uniq using fun x ↦ E.existsUnique_smulCircle_of_proj_eq (hproj x)
  refine ⟨u, ?_, hu_eq⟩
  rw [continuous_iff_isClosed]
  intro F hF
  let graph : Set (X × Circle) := {p | E.smulCircle p.2 (S₂ p.1) = S₁ p.1}
  have hgraph : IsClosed graph :=
    isClosed_eq
      (E.continuous_smulCircle.comp (Continuous.prodMk continuous_snd (hS₂.comp continuous_fst)))
      (hS₁.comp continuous_fst)
  have hpre : u ⁻¹' F = Prod.fst '' ((Set.univ ×ˢ F) ∩ graph) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, graph, Set.mem_ofPred_eq]
    constructor
    · intro hxF
      exact ⟨(x, u x), ⟨hxF, hu_eq x⟩, rfl⟩
    · rintro ⟨⟨x', z⟩, ⟨hzF, hxz⟩, rfl⟩
      have hzu : z = u x' := (hu_uniq x' z hxz).trans (hu_uniq x' (u x') (hu_eq x')).symm
      rwa [← hzu]
  rw [hpre]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_univ.prod hF).inter hgraph)

end FiberCastAndTransition

section CompactlySupported

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- Topological support `closure {γ | f γ ≠ 0}` of a section `f : ∀ γ, LineFiber E γ`. -/
def sectionSupport (E : Twist G) (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    Set (Quiver.Total G) :=
  closure {γ : Quiver.Total G | f γ ≠ 0}

/-- Definitional formula for `sectionSupport`. -/
theorem sectionSupport_def (E : Twist G) (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    sectionSupport E f = closure {γ : Quiver.Total G | f γ ≠ 0} := rfl

@[simp] theorem sectionSupport_zero (E : Twist G) :
    sectionSupport E (fun _ ↦ 0) = ∅ := by
  simp [sectionSupport]

theorem sectionSupport_eq_tsupport_norm (E : Twist G)
    (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    sectionSupport E f = tsupport (fun γ ↦ ‖f γ‖) := by
  simp only [sectionSupport, tsupport, Function.support, ne_eq, norm_eq_zero]

/-- The space `C_c(Σ; G)` of compactly supported continuous sections of the Hermitian line bundle
associated to a twist `E`. -/
structure CompactlySupportedSection (E : Twist G) where
  /-- Underlying section `γ ↦ f(γ) ∈ L_γ`. -/
  toFun : ∀ γ : Quiver.Total G, LineFiber E γ
  /-- Continuity of the section in local trivializations. -/
  continuous_toFun : IsContinuousSection E toFun
  /-- Compactness of the topological support `closure {γ | toFun γ ≠ 0}`. -/
  hasCompactSupport_toFun : IsCompact (sectionSupport E toFun)

namespace CompactlySupportedSection

variable {E : Twist G}

instance instCoeFun : CoeFun (CompactlySupportedSection E)
    (fun _ ↦ ∀ γ : Quiver.Total G, LineFiber E γ) :=
  ⟨CompactlySupportedSection.toFun⟩

@[ext] theorem ext {f g : CompactlySupportedSection E} (h : ∀ γ, f γ = g γ) : f = g := by
  cases f; cases g; congr 1; exact funext h

/-- A compactly supported continuous section vanishes at infinity, yielding an element of
`VanishingAtInfinitySection E` (`C_0(Σ; G)`). -/
noncomputable def toVanishingAtInfinitySection (f : CompactlySupportedSection E) :
    VanishingAtInfinitySection E where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  tendsto_norm_cocompact := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Filter.tendsto_def]
    intro S hS
    rw [mem_cocompact]
    refine ⟨sectionSupport E f.toFun, f.hasCompactSupport_toFun, fun γ hγ ↦ ?_⟩
    have hf0 : f γ = 0 := by
      by_contra hne
      exact hγ (subset_closure hne)
    have h0 : ‖f γ‖ = 0 := by rw [hf0, norm_zero]
    simpa only [Set.mem_preimage, Real.norm_eq_abs, abs_norm, h0] using mem_of_mem_nhds hS

@[simp] theorem toVanishingAtInfinitySection_apply (f : CompactlySupportedSection E)
    (γ : Quiver.Total G) :
    f.toVanishingAtInfinitySection γ = f γ := rfl

theorem toVanishingAtInfinitySection_injective :
    Function.Injective (toVanishingAtInfinitySection (E := E)) := fun _ _ h ↦
  ext fun γ ↦ congrArg (fun s ↦ s γ) h

/-- Supremum norm `‖f‖_∞` on `CompactlySupportedSection E` inherited from `C_0(Σ; G)`. -/
noncomputable def supNorm (f : CompactlySupportedSection E) : ℝ :=
  ‖f.toVanishingAtInfinitySection‖

theorem supNorm_nonneg (f : CompactlySupportedSection E) : 0 ≤ f.supNorm :=
  norm_nonneg _

theorem norm_apply_le_supNorm (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    ‖f γ‖ ≤ f.supNorm :=
  f.toVanishingAtInfinitySection.norm_apply_le γ

theorem supNorm_le_of_forall_apply_le {f : CompactlySupportedSection E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ γ, ‖f γ‖ ≤ C) : f.supNorm ≤ C :=
  VanishingAtInfinitySection.norm_le_of_forall_apply_le hC h

noncomputable instance instZero : Zero (CompactlySupportedSection E) where
  zero :=
    { toFun := fun _ ↦ 0
      continuous_toFun := IsContinuousSection.zero
      hasCompactSupport_toFun := by
        simp [sectionSupport] }

@[simp] theorem zero_apply (γ : Quiver.Total G) : (0 : CompactlySupportedSection E) γ = 0 := rfl

noncomputable instance instAdd : Add (CompactlySupportedSection E) where
  add f g :=
    { toFun := fun γ ↦ f γ + g γ
      continuous_toFun := f.continuous_toFun.add g.continuous_toFun
      hasCompactSupport_toFun := by
        refine (IsCompact.union f.hasCompactSupport_toFun
          g.hasCompactSupport_toFun).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ (isClosed_closure.union isClosed_closure))
        intro γ hγ
        simp only [Set.mem_ofPred_eq, ne_eq] at hγ
        by_cases hf0 : f γ = 0
        · rw [hf0, zero_add] at hγ
          exact Or.inr (subset_closure hγ)
        · exact Or.inl (subset_closure hf0) }

@[simp] theorem add_apply (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    (f + g) γ = f γ + g γ := rfl

noncomputable instance instSMulComplex : SMul ℂ (CompactlySupportedSection E) where
  smul c f :=
    { toFun := fun γ ↦ c • f γ
      continuous_toFun := f.continuous_toFun.smul c
      hasCompactSupport_toFun := by
        refine f.hasCompactSupport_toFun.of_isClosed_subset isClosed_closure (closure_mono ?_)
        intro γ hγ
        simp only [Set.mem_ofPred_eq, ne_eq] at hγ ⊢
        intro hf0
        exact hγ (by simp [hf0]) }

@[simp] theorem smul_apply (c : ℂ) (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    (c • f) γ = c • f γ := rfl

noncomputable instance instNeg : Neg (CompactlySupportedSection E) where
  neg f :=
    { toFun := fun γ ↦ -f γ
      continuous_toFun := f.continuous_toFun.neg
      hasCompactSupport_toFun := by
        refine f.hasCompactSupport_toFun.of_isClosed_subset isClosed_closure (closure_mono ?_)
        intro γ hγ
        simpa using hγ }

@[simp] theorem neg_apply (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    (-f) γ = -f γ := rfl

noncomputable instance instSub : Sub (CompactlySupportedSection E) where
  sub f g :=
    { toFun := fun γ ↦ f γ - g γ
      continuous_toFun := f.continuous_toFun.sub g.continuous_toFun
      hasCompactSupport_toFun := by
        refine (IsCompact.union f.hasCompactSupport_toFun
          g.hasCompactSupport_toFun).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ (isClosed_closure.union isClosed_closure))
        intro γ hγ
        simp only [Set.mem_ofPred_eq, ne_eq] at hγ
        by_cases hf0 : f γ = 0
        · rw [hf0, zero_sub, neg_eq_zero] at hγ
          exact Or.inr (subset_closure hγ)
        · exact Or.inl (subset_closure hf0) }

@[simp] theorem sub_apply (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    (f - g) γ = f γ - g γ := rfl

noncomputable instance instAddCommGroup : AddCommGroup (CompactlySupportedSection E) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul n a :=
    { toFun := fun γ ↦ n • a γ
      continuous_toFun := by
        have heq : (fun γ ↦ n • a γ) = fun γ ↦ (n : ℂ) • a γ := by
          ext γ; rw [Int.cast_smul_eq_zsmul]
        rw [heq]
        exact a.continuous_toFun.smul (n : ℂ)
      hasCompactSupport_toFun := by
        refine a.hasCompactSupport_toFun.of_isClosed_subset isClosed_closure (closure_mono ?_)
        intro γ hγ
        simp only [Set.mem_ofPred_eq, ne_eq] at hγ ⊢
        intro ha0
        exact hγ (by simp [ha0]) }
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

noncomputable instance instModule : Module ℂ (CompactlySupportedSection E) where
  one_smul _ := ext fun _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul ℂ _

/-- Canonical `ℂ`-linear embedding `C_c(Σ; G) →ₗ[ℂ] C_0(Σ; G)`. -/
noncomputable def toVanishingAtInfinityLinearMap :
    CompactlySupportedSection E →ₗ[ℂ] VanishingAtInfinitySection E where
  toFun := toVanishingAtInfinitySection
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise multiplication of a compactly supported section by a continuous complex function. -/
noncomputable def smulContinuousMap (h : C(Quiver.Total G, ℂ))
    (f : CompactlySupportedSection E) : CompactlySupportedSection E where
  toFun γ := h γ • f γ
  continuous_toFun := f.continuous_toFun.smul_continuousMap h
  hasCompactSupport_toFun := by
    refine f.hasCompactSupport_toFun.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro γ hγ
    simp only [Set.mem_ofPred_eq, ne_eq] at hγ ⊢
    intro hf0
    exact hγ (by simp [hf0])

@[simp] theorem smulContinuousMap_apply (h : C(Quiver.Total G, ℂ))
    (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    smulContinuousMap h f γ = h γ • f γ := rfl

theorem sectionSupport_smulContinuousMap_subset (h : C(Quiver.Total G, ℂ))
    (f : CompactlySupportedSection E) :
    sectionSupport E (smulContinuousMap h f) ⊆ tsupport h ∩ sectionSupport E f := by
  refine closure_minimal ?_ (isClosed_closure.inter isClosed_closure)
  intro γ hγ
  simp only [Set.mem_ofPred_eq, smulContinuousMap_apply, ne_eq, smul_eq_zero, not_or] at hγ
  exact ⟨subset_tsupport h hγ.1, subset_closure hγ.2⟩

/-- Pointwise multiplication of a compactly supported section by a real-valued continuous
function. -/
noncomputable def smulRealContinuousMap (h : C(Quiver.Total G, ℝ))
    (f : CompactlySupportedSection E) : CompactlySupportedSection E :=
  smulContinuousMap ⟨fun γ ↦ (h γ : ℂ), Complex.continuous_ofReal.comp h.continuous⟩ f

@[simp] theorem smulRealContinuousMap_apply (h : C(Quiver.Total G, ℝ))
    (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    smulRealContinuousMap h f γ = (h γ : ℂ) • f γ := rfl

theorem sectionSupport_smulRealContinuousMap_subset (h : C(Quiver.Total G, ℝ))
    (f : CompactlySupportedSection E) :
    sectionSupport E (smulRealContinuousMap h f) ⊆ tsupport h ∩ sectionSupport E f := by
  refine (sectionSupport_smulContinuousMap_subset _ f).trans (Set.inter_subset_inter_left _ ?_)
  refine closure_minimal (fun γ hγ ↦ subset_tsupport h ?_) isClosed_closure
  simpa using hγ

section BisectionConstruction

/-- Extension by zero of a compactly supported continuous function `χ : C_c(G, ℂ)` with
`tsupport χ ⊆ B` along a continuous local section `S : B → E.carrier` of an open bisection `B`. -/
noncomputable def bisectionSection
    (B : Set (Quiver.Total G)) (S : B → E.carrier)
    (hB : IsOpenBisection B) (hS : Continuous S) (hproj : ∀ δ : B, E.proj (S δ) = δ.val)
    (χ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ) (hχB : tsupport χ ⊆ B) :
    CompactlySupportedSection E where
  toFun γ := by
    classical
    exact if hγ : γ ∈ B then LineFiber.mk (χ γ) ⟨S ⟨γ, hγ⟩, hproj ⟨γ, hγ⟩⟩ else 0
  continuous_toFun := by
    classical
    intro B' S' hB' hS' hproj'
    rw [continuous_iff_continuousAt]
    intro δ₀
    by_cases hδ₀ : δ₀.val ∈ B
    · let U : Set B' := {x : B' | x.val ∈ B}
      have hUo : IsOpen U := hB.isOpen.preimage continuous_subtypeVal
      have hδ₀U : δ₀ ∈ U := hδ₀
      let S_U : U → E.carrier := fun y ↦ S ⟨y.val.val, y.property⟩
      let S'_U : U → E.carrier := fun y ↦ S' y.val
      have hS_U : Continuous S_U :=
        hS.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk fun y ↦ y.property)
      have hS'_U : Continuous S'_U := hS'.comp continuous_subtypeVal
      have hproj_eq : ∀ y : U, E.proj (S_U y) = E.proj (S'_U y) := fun y ↦
        (hproj ⟨y.val.val, y.property⟩).trans (hproj' y.val).symm
      obtain ⟨u, hu_cont, hu_spec⟩ := E.exists_continuous_circle_of_proj_eq hS_U hS'_U hproj_eq
      have hcoord_eq : ∀ y : U,
          LineFiber.coord ⟨S' y.val, hproj' y.val⟩
            (if hγ : y.val.val ∈ B then
              LineFiber.mk (χ y.val.val) ⟨S ⟨y.val.val, hγ⟩, hproj ⟨y.val.val, hγ⟩⟩
            else 0) = χ y.val.val * (u y : ℂ) := by
        intro y
        split_ifs with hmem
        · have hlift : (⟨S ⟨y.val.val, hmem⟩, hproj ⟨y.val.val, hmem⟩⟩ : E.Fiber y.val.val) =
              ⟨E.smulCircle (u y) (S' y.val),
               (E.proj_smulCircle (u y) (S' y.val)).trans (hproj' y.val)⟩ :=
            Subtype.ext (hu_spec y).symm
          let z : Circle := u y
          have hcircle : star (z : ℂ) * (z : ℂ) = 1 := by
            rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
              inv_mul_cancel, Circle.coe_one]
          have hmk : LineFiber.mk (χ y.val.val) ⟨S ⟨y.val.val, hmem⟩, hproj ⟨y.val.val, hmem⟩⟩ =
              LineFiber.mk (χ y.val.val * (u y : ℂ)) ⟨S' y.val, hproj' y.val⟩ := by
            rw [hlift,
              ← LineFiber.mk_smulCircle (u y) (χ y.val.val * (u y : ℂ)) ⟨S' y.val, hproj' y.val⟩]
            congr 1
            change χ y.val.val = star (z : ℂ) * (χ y.val.val * (z : ℂ))
            symm
            calc star (z : ℂ) * (χ y.val.val * (z : ℂ))
                = (star (z : ℂ) * (z : ℂ)) * χ y.val.val := by ring
              _ = 1 * χ y.val.val := by rw [hcircle]
              _ = χ y.val.val := one_mul _
          rw [hmk, LineFiber.coord_mk]
        · exact absurd y.property hmem
      have hcontU : Continuous
          ((fun δ : B' ↦ LineFiber.coord ⟨S' δ, hproj' δ⟩
            (if hγ : δ.val ∈ B then
              LineFiber.mk (χ δ.val) ⟨S ⟨δ.val, hγ⟩, hproj ⟨δ.val, hγ⟩⟩
            else 0)) ∘ Subtype.val : U → ℂ) := by
        have hfun : ((fun δ : B' ↦ LineFiber.coord ⟨S' δ, hproj' δ⟩
              (if hγ : δ.val ∈ B then
                LineFiber.mk (χ δ.val) ⟨S ⟨δ.val, hγ⟩, hproj ⟨δ.val, hγ⟩⟩
              else 0)) ∘ Subtype.val : U → ℂ) =
            fun y : U ↦ χ y.val.val * (u y : ℂ) := funext hcoord_eq
        rw [hfun]
        exact (χ.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).mul
          (continuous_subtypeVal.comp hu_cont)
      exact (hUo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨δ₀, hδ₀U⟩)).mp
        hcontU.continuousAt
    · have hnot_mem : δ₀.val ∉ tsupport χ := fun hmem ↦ hδ₀ (hχB hmem)
      have hopen : IsOpen {δ : B' | δ.val ∉ tsupport χ} :=
        isClosed_closure.isOpen_compl.preimage continuous_subtypeVal
      have hev : (fun δ : B' ↦ LineFiber.coord ⟨S' δ, hproj' δ⟩
          (if hγ : δ.val ∈ B then
            LineFiber.mk (χ δ.val) ⟨S ⟨δ.val, hγ⟩, hproj ⟨δ.val, hγ⟩⟩
          else 0)) =ᶠ[𝓝 δ₀] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hnot_mem] with δ hδ
        have hχ0 : χ δ.val = 0 := by
          by_contra hne
          exact hδ (subset_tsupport χ (Function.mem_support.mpr hne))
        by_cases hδB : δ.val ∈ B
        · simp [hδB, hχ0]
        · simp [hδB]
      exact continuousAt_const.congr hev.symm
  hasCompactSupport_toFun := by
    classical
    refine χ.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro γ hγ
    simp only [Set.mem_ofPred_eq, ne_eq] at hγ
    rw [Function.mem_support]
    intro hχ0
    apply hγ
    by_cases hγB : γ ∈ B
    · simp [hγB, hχ0]
    · simp [hγB]

theorem bisectionSection_apply_of_mem
    {B : Set (Quiver.Total G)} {S : B → E.carrier}
    {hB : IsOpenBisection B} {hS : Continuous S} {hproj : ∀ δ : B, E.proj (S δ) = δ.val}
    {χ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ} {hχB : tsupport χ ⊆ B}
    {γ : Quiver.Total G} (hγ : γ ∈ B) :
    bisectionSection B S hB hS hproj χ hχB γ =
      LineFiber.mk (χ γ) ⟨S ⟨γ, hγ⟩, hproj ⟨γ, hγ⟩⟩ := by
  classical
  simp [bisectionSection, hγ]

theorem bisectionSection_apply_of_notMem
    {B : Set (Quiver.Total G)} {S : B → E.carrier}
    {hB : IsOpenBisection B} {hS : Continuous S} {hproj : ∀ δ : B, E.proj (S δ) = δ.val}
    {χ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ} {hχB : tsupport χ ⊆ B}
    {γ : Quiver.Total G} (hγ : γ ∉ B) :
    bisectionSection B S hB hS hproj χ hχB γ = 0 := by
  classical
  simp [bisectionSection, hγ]

theorem sectionSupport_bisectionSection_subset
    {B : Set (Quiver.Total G)} {S : B → E.carrier}
    {hB : IsOpenBisection B} {hS : Continuous S} {hproj : ∀ δ : B, E.proj (S δ) = δ.val}
    {χ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ} {hχB : tsupport χ ⊆ B} :
    sectionSupport E (bisectionSection B S hB hS hproj χ hχB) ⊆ tsupport χ := by
  classical
  refine closure_minimal (fun γ hγ ↦ subset_tsupport χ ?_) isClosed_closure
  simp only [Set.mem_ofPred_eq, ne_eq] at hγ
  rw [Function.mem_support]
  intro hχ0
  apply hγ
  by_cases hγB : γ ∈ B
  · simp [bisectionSection, hγB, hχ0]
  · simp [bisectionSection, hγB]

/-- **Point-value realization in `C_c(Σ; G)`**: in a locally compact Hausdorff étale groupoid,
for every arrow `γ` and fiber vector `v ∈ L_γ`, there exists `f ∈ C_c(Σ; G)` with `f γ = v`
and `‖f‖_∞ = ‖v‖`. -/
theorem exists_compactlySupportedSection_apply_eq [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)]
    (γ : Quiver.Total G) (v : LineFiber E γ) :
    ∃ f : CompactlySupportedSection E, f γ = v ∧ f.supNorm = ‖v‖ := by
  obtain ⟨B, S, hB, hγB, hS, hproj⟩ := E.locallyTrivial γ
  obtain ⟨φ, hφγ, hφc, hφB, hφ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hB.isOpen
      (Set.singleton_subset_iff.mpr hγB)
  let σ : E.Fiber γ := ⟨S ⟨γ, hγB⟩, hproj ⟨γ, hγB⟩⟩
  let z : ℂ := LineFiber.coord σ v
  let χ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ :=
    ⟨⟨fun δ ↦ (φ δ : ℂ) * z, (Complex.continuous_ofReal.comp φ.continuous).mul continuous_const⟩,
     by
       refine HasCompactSupport.mono hφc fun δ hδ ↦ ?_
       simp only [Function.mem_support, ne_eq] at hδ ⊢
       intro hφ_zero
       exact hδ (by simp [hφ_zero])⟩
  have hχB : tsupport χ ⊆ B := by
    refine (closure_minimal (fun δ hδ ↦ subset_tsupport φ ?_) isClosed_closure).trans hφB
    simp only [Function.mem_support, ne_eq] at hδ
    rw [Function.mem_support]
    intro hφ_zero
    exact hδ (by simp [χ, hφ_zero])
  refine ⟨bisectionSection B S hB hS hproj χ hχB, ?_, ?_⟩
  · rw [bisectionSection_apply_of_mem hγB]
    have hχγ : χ γ = z := by simp [χ, hφγ rfl]
    rw [hχγ]
    exact LineFiber.mk_coord σ v
  · refine le_antisymm ?_ ?_
    · refine supNorm_le_of_forall_apply_le (norm_nonneg v) fun δ ↦ ?_
      by_cases hδB : δ ∈ B
      · rw [bisectionSection_apply_of_mem hδB, LineFiber.norm_mk]
        have h1 : ‖χ δ‖ = |φ δ| * ‖z‖ := by
          simp [χ, Complex.norm_real, Real.norm_eq_abs]
        rw [h1, abs_of_nonneg (hφ01 δ).1]
        have hznorm : ‖z‖ = ‖v‖ := by
          conv_rhs => rw [← LineFiber.mk_coord σ v, LineFiber.norm_mk]
        rw [hznorm]
        exact mul_le_of_le_one_left (norm_nonneg v) (hφ01 δ).2
      · rw [bisectionSection_apply_of_notMem hδB, norm_zero]
        exact norm_nonneg v
    · have hγ_eq : bisectionSection B S hB hS hproj χ hχB γ = v := by
        rw [bisectionSection_apply_of_mem hγB]
        have hχγ : χ γ = z := by simp [χ, hφγ rfl]
        rw [hχγ]
        exact LineFiber.mk_coord σ v
      calc ‖v‖ = ‖bisectionSection B S hB hS hproj χ hχB γ‖ := by rw [hγ_eq]
        _ ≤ (bisectionSection B S hB hS hproj χ hχB).supNorm := norm_apply_le_supNorm _ γ

end BisectionConstruction

/-! ### Section 2: Involution on `C_c(Σ; G)` -/

section Involution

variable [IsEtaleGroupoid G]

/-- Fiberwise involution `(star f)(γ) = \overline{f(γ^{-1})}` on sections. -/
noncomputable def starSection (E : Twist G) (f : ∀ γ : Quiver.Total G, LineFiber E γ)
    (γ : Quiver.Total G) : LineFiber E γ :=
  LineFiber.fiberCast (ginv_ginv γ) (LineFiber.fiberStar (f (ginv γ)))

theorem isContinuousSection_starSection {f : ∀ γ : Quiver.Total G, LineFiber E γ}
    (hf : IsContinuousSection E f) : IsContinuousSection E (starSection E f) := by
  intro B S hB hS hproj
  rw [continuous_iff_continuousAt]
  intro δ₀
  obtain ⟨B₁, S₁, hB₁, hγ₁B₁, hS₁, hproj₁⟩ := E.locallyTrivial (ginv δ₀.val)
  let U : Set B := {δ : B | ginv δ.val ∈ B₁}
  have hUo : IsOpen U := (hB₁.isOpen.preimage continuous_ginv).preimage continuous_subtypeVal
  have hδ₀U : δ₀ ∈ U := hγ₁B₁
  let B' : Set (Quiver.Total G) := ginv '' (Subtype.val '' U)
  have hU_open_G : IsOpen (Subtype.val '' U) :=
    hB.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hUo
  have hB'_bis : IsOpenBisection B' :=
    (hB.subset_of_isOpen hU_open_G (Subtype.coe_image_subset B U)).inv
  have hB'_sub : B' ⊆ B₁ := by
    rintro _ ⟨_, ⟨δ, hδU, rfl⟩, rfl⟩
    exact hδU
  let S'_lift : B' → E.carrier := fun η ↦ S₁ ⟨η.val, hB'_sub η.property⟩
  have hS'_cont : Continuous S'_lift :=
    hS₁.comp (continuous_subtypeVal.subtype_mk fun η ↦ hB'_sub η.property)
  have hS'_proj : ∀ η : B', E.proj (S'_lift η) = η.val := fun η ↦ hproj₁ ⟨η.val, hB'_sub η.property⟩
  have hcont_on : Continuous (fun η : B' ↦ LineFiber.coord ⟨S'_lift η, hS'_proj η⟩ (f η.val)) :=
    hf B' S'_lift hB'_bis hS'_cont hS'_proj
  let ginv_to_B' : U → B' := fun y ↦ ⟨ginv y.val.val, ⟨y.val.val, ⟨y.val, y.property, rfl⟩, rfl⟩⟩
  have hginv_cont : Continuous ginv_to_B' :=
    (continuous_ginv.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  let S_inv : U → E.carrier := fun y ↦ E.inv (S'_lift (ginv_to_B' y))
  have hS_inv_cont : Continuous S_inv := E.continuous_inv.comp (hS'_cont.comp hginv_cont)
  have hS_inv_proj : ∀ y : U, E.proj (S_inv y) = y.val.val := fun y ↦ by
    dsimp [S_inv, S'_lift, ginv_to_B']
    rw [E.proj_inv, hproj₁, ginv_ginv]
  obtain ⟨u, hu_cont, hu_spec⟩ :=
    E.exists_continuous_circle_of_proj_eq hS_inv_cont (hS.comp continuous_subtypeVal)
      (fun y ↦ (hS_inv_proj y).trans (hproj y.val).symm)
  have heqU : ∀ y : U,
      LineFiber.coord ⟨S y.val, hproj y.val⟩ (starSection E f y.val.val) =
        (u y : ℂ) * star (LineFiber.coord ⟨S'_lift (ginv_to_B' y), hS'_proj (ginv_to_B' y)⟩
          (f (ginv y.val.val))) := by
    intro y
    let σ₁ : E.Fiber (ginv y.val.val) := ⟨S'_lift (ginv_to_B' y), hS'_proj (ginv_to_B' y)⟩
    let σ₀ : E.Fiber y.val.val := ⟨S y.val, hproj y.val⟩
    let z : ℂ := LineFiber.coord σ₁ (f (ginv y.val.val))
    have hf_eq : f (ginv y.val.val) = LineFiber.mk z σ₁ := (LineFiber.mk_coord σ₁ _).symm
    have hstar_eq : starSection E f y.val.val =
        LineFiber.mk (star z) ⟨S_inv y, hS_inv_proj y⟩ := by
      rw [starSection, hf_eq, LineFiber.fiberStar_mk, LineFiber.fiberCast_mk]
    have hlift : (⟨S_inv y, hS_inv_proj y⟩ : E.Fiber y.val.val) =
        ⟨E.smulCircle (u y) σ₀.val, (E.proj_smulCircle (u y) σ₀.val).trans σ₀.property⟩ :=
      Subtype.ext (hu_spec y).symm
    let w : Circle := u y
    have hcircle : star (w : ℂ) * ((w : ℂ) * star z) = star z := by
      calc star (w : ℂ) * ((w : ℂ) * star z)
          = (star (w : ℂ) * (w : ℂ)) * star z := by ring
        _ = 1 * star z := by
            rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
              inv_mul_cancel, Circle.coe_one]
        _ = star z := one_mul _
    rw [hstar_eq, hlift]
    change LineFiber.coord σ₀ (LineFiber.mk (star z)
        ⟨E.smulCircle w σ₀.val, (E.proj_smulCircle w σ₀.val).trans σ₀.property⟩) = (w : ℂ) * star z
    conv_lhs => rw [← hcircle]
    rw [LineFiber.mk_smulCircle w ((w : ℂ) * star z) σ₀, LineFiber.coord_mk]
  have hcontU : Continuous (fun y : U ↦
      LineFiber.coord ⟨S y.val, hproj y.val⟩ (starSection E f y.val.val)) := by
    have hfun : (fun y : U ↦ LineFiber.coord ⟨S y.val, hproj y.val⟩ (starSection E f y.val.val)) =
        fun y : U ↦ (u y : ℂ) * star (LineFiber.coord ⟨S'_lift (ginv_to_B' y),
          hS'_proj (ginv_to_B' y)⟩ (f (ginv y.val.val))) :=
      funext heqU
    rw [hfun]
    exact (continuous_subtypeVal.comp hu_cont).mul
      (continuous_star.comp (hcont_on.comp hginv_cont))
  exact (hUo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨δ₀, hδ₀U⟩)).mp
    hcontU.continuousAt

theorem sectionSupport_starSection_eq (E : Twist G)
    (f : ∀ γ : Quiver.Total G, LineFiber E γ) :
    sectionSupport E (starSection E f) = ginv '' sectionSupport E f := by
  have hsupp : {γ : Quiver.Total G | starSection E f γ ≠ 0} =
      ginv '' {γ : Quiver.Total G | f γ ≠ 0} := by
    ext γ
    simp only [Set.mem_ofPred_eq, starSection, ne_eq, LineFiber.fiberCast_eq_zero_iff,
      Set.mem_image]
    constructor
    · intro hγ
      refine ⟨ginv γ, fun h0 ↦ hγ ?_, ginv_ginv γ⟩
      rw [h0, LineFiber.fiberStar_zero]
    · rintro ⟨η, hη, rfl⟩ h0
      apply hη
      have hnorm : ‖f (ginv (ginv η))‖ = 0 := by
        rw [← LineFiber.norm_fiberStar, h0, norm_zero]
      have h0' : f (ginv (ginv η)) = 0 := norm_eq_zero.mp hnorm
      rwa [ginv_ginv] at h0'
  simp only [sectionSupport, hsupp]
  exact ((inverseHomeomorph G).image_closure _).symm

noncomputable instance instStar : Star (CompactlySupportedSection E) where
  star f :=
    { toFun := starSection E f.toFun
      continuous_toFun := isContinuousSection_starSection f.continuous_toFun
      hasCompactSupport_toFun := by
        rw [sectionSupport_starSection_eq]
        exact f.hasCompactSupport_toFun.image continuous_ginv }

@[simp] theorem star_apply (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    (star f) γ = LineFiber.fiberCast (ginv_ginv γ) (LineFiber.fiberStar (f (ginv γ))) := rfl

theorem norm_star_apply (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    ‖(star f) γ‖ = ‖f (ginv γ)‖ := by
  rw [star_apply, LineFiber.norm_fiberCast, LineFiber.norm_fiberStar]

theorem sectionSupport_star_eq (f : CompactlySupportedSection E) :
    sectionSupport E (star f).toFun = ginv '' sectionSupport E f.toFun :=
  sectionSupport_starSection_eq E f.toFun

noncomputable instance instInvolutiveStar : InvolutiveStar (CompactlySupportedSection E) where
  star_involutive f := ext fun γ ↦ by
    obtain ⟨σ⟩ := E.instNonemptyFiber γ
    let z : ℂ := LineFiber.coord σ (f γ)
    have hf : f γ = LineFiber.mk z σ := (LineFiber.mk_coord σ _).symm
    have hginv_eq : f (ginv (ginv γ)) =
        LineFiber.mk z ⟨σ.val, σ.property.trans (ginv_ginv γ).symm⟩ := by
      rw [← LineFiber.fiberCast_apply f (ginv_ginv γ).symm, hf, LineFiber.fiberCast_mk]
    let σ' : E.Fiber (ginv γ) := ⟨E.inv σ.val, (E.proj_inv σ.val).trans (congrArg ginv σ.property)⟩
    have h1 : (star f) (ginv γ) = LineFiber.mk (star z) σ' := by
      rw [star_apply, hginv_eq, LineFiber.fiberStar_mk, LineFiber.fiberCast_mk]
    have h2 : (star (star f)) γ =
        LineFiber.mk (star (star z))
          ⟨E.inv σ'.val, ((E.proj_inv σ'.val).trans (congrArg ginv σ'.property)).trans
              (ginv_ginv γ)⟩ := by
      rw [star_apply, h1, LineFiber.fiberStar_mk, LineFiber.fiberCast_mk]
    have hσ_eq :
        (⟨E.inv σ'.val, ((E.proj_inv σ'.val).trans (congrArg ginv σ'.property)).trans
            (ginv_ginv γ)⟩ :
          E.Fiber γ) = σ := by
      apply Subtype.ext
      simp only [σ', E.inv_inv]
    rw [h2, hσ_eq, star_star, ← hf]

noncomputable instance instStarAddMonoid : StarAddMonoid (CompactlySupportedSection E) where
  star_add f g := ext fun γ ↦ by
    simp only [star_apply, add_apply, LineFiber.fiberStar_add, LineFiber.fiberCast_add]

noncomputable instance instStarModule : StarModule ℂ (CompactlySupportedSection E) where
  star_smul c f := ext fun γ ↦ by
    simp only [star_apply, smul_apply, LineFiber.fiberStar_smul, LineFiber.fiberCast_smul]

end Involution

end CompactlySupportedSection

end CompactlySupported

end CStarAlgebra.EtaleGroupoid
