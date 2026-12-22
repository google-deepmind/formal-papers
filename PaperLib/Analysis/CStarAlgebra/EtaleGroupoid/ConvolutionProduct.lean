/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.ConvolutionAlgebra

/-!
# Convolution Product and Associative $*$-Algebra Structure on $C_c(\Sigma; G)$

Given a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module
endows `CompactlySupportedSection E` (`C_c(Σ; G)`) with its associative convolution product `*`,
proves continuity via bisection partitions of unity, and establishes the `NonUnitalRing` and
`StarRing` structures:

1. **Twist and line-bundle multiplicativity**: anti-multiplicativity of twist inversion
   `Twist.inv_mul`, associativity `LineFiber.fiberMul_assoc`, and anti-multiplicativity
   `LineFiber.fiberStar_fiberMul` of fiberwise operations.
2. **Fiberwise convolution sum (`convFun`)**: finite fiber sums over source and range fibers,
   compact support bound
   `sectionSupport E (f * g) ⊆ gsetMul (sectionSupport E f) (sectionSupport E g)`, and continuity
   proved by decomposing `f` with a bisection partition of unity.
3. **Associative $*$-algebra structure**: `NonUnitalRing`, `StarRing`,
   `SMulCommClass ℂ`, and `IsScalarTower ℂ` on `CompactlySupportedSection E`.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.Twist.inv_mul`
* `CStarAlgebra.EtaleGroupoid.LineFiber.fiberMul_assoc`
* `CStarAlgebra.EtaleGroupoid.LineFiber.fiberStar_fiberMul`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.sourceSupportFinset`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.rangeSupportFinset`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.convFun`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.instMul`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.instNonUnitalRing`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.instStarRing`

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology
open Filter CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section TwistAndFiberAlgebra

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- Anti-multiplicativity `(σ₁ σ₂)⁻¹ = σ₂⁻¹ σ₁⁻¹` in a twist `E`. -/
theorem Twist.inv_mul (E : Twist G) (σ₁ σ₂ : E.carrier)
    (h : (E.proj σ₁).left = (E.proj σ₂).right) :
    E.inv (E.mul σ₁ σ₂ h) =
      E.mul (E.inv σ₂) (E.inv σ₁) (by rw [E.proj_inv, E.proj_inv]; simp [h]) := by
  let w := E.mul (E.inv σ₂) (E.inv σ₁) (by rw [E.proj_inv, E.proj_inv]; simp [h])
  have h12 : (E.proj (E.mul σ₁ σ₂ h)).left = (E.proj w).right := by
    simp [w, E.proj_mul, E.proj_inv]
  have hprod : E.mul (E.mul σ₁ σ₂ h) w h12 =
      E.unitEmbed 1 (E.proj (E.mul σ₁ σ₂ h)).right := by
    calc E.mul (E.mul σ₁ σ₂ h) w h12
        = E.mul σ₁ (E.mul σ₂ w (by simp [w, E.proj_mul, E.proj_inv]))
            (by simp [E.proj_mul, h]) :=
            E.mul_assoc σ₁ σ₂ w h (by simp [w, E.proj_mul, E.proj_inv])
      _ = E.mul σ₁ (E.mul (E.mul σ₂ (E.inv σ₂) (by simp [E.proj_inv])) (E.inv σ₁)
            (by simp [E.proj_mul, E.proj_inv, h]))
            (by simp [E.proj_mul, h]) := by
            congr 1
            exact (E.mul_assoc σ₂ (E.inv σ₂) (E.inv σ₁)
              (by simp [E.proj_inv]) (by simp [E.proj_inv, h])).symm
      _ = E.mul σ₁ (E.mul (E.unitEmbed 1 (E.proj σ₂).right) (E.inv σ₁)
            (by simp [E.proj_unitEmbed, E.proj_inv, h]))
            (by simp [E.proj_mul, E.proj_unitEmbed, h]) := by
            congr 2
            exact E.mul_inv_cancel σ₂
      _ = E.mul σ₁ (E.inv σ₁) (by simp [E.proj_inv]) := by
            congr 1
            have hunit : E.unitEmbed 1 (E.proj σ₂).right =
                E.unitEmbed 1 (E.proj (E.inv σ₁)).right :=
              congrArg (E.unitEmbed 1) (by simp [E.proj_inv, h])
            calc E.mul (E.unitEmbed 1 (E.proj σ₂).right) (E.inv σ₁)
                  (by simp [E.proj_unitEmbed, E.proj_inv, h])
                = E.mul (E.unitEmbed 1 (E.proj (E.inv σ₁)).right) (E.inv σ₁)
                    (by simp [E.proj_unitEmbed]) := by congr 1
              _ = E.inv σ₁ := E.unitEmbed_one_mul (E.inv σ₁)
      _ = E.unitEmbed 1 (E.proj σ₁).right := E.mul_inv_cancel σ₁
      _ = E.unitEmbed 1 (E.proj (E.mul σ₁ σ₂ h)).right := by simp [E.proj_mul]
  have hw_left : (E.proj (E.inv (E.mul σ₁ σ₂ h))).left = (E.proj (E.mul σ₁ σ₂ h)).right := by
    simp [E.proj_inv]
  calc E.inv (E.mul σ₁ σ₂ h)
      = E.mul (E.inv (E.mul σ₁ σ₂ h)) (E.unitEmbed 1 (E.proj (E.inv (E.mul σ₁ σ₂ h))).left)
          (by simp [E.proj_unitEmbed]) := (E.mul_unitEmbed_one _).symm
    _ = E.mul (E.inv (E.mul σ₁ σ₂ h)) (E.mul (E.mul σ₁ σ₂ h) w h12)
          (by simp [E.proj_mul, hw_left]) := by
          congr 1
          exact (congrArg (E.unitEmbed 1) (by simp [E.proj_inv])).trans hprod.symm
    _ = E.mul (E.mul (E.inv (E.mul σ₁ σ₂ h)) (E.mul σ₁ σ₂ h) hw_left) w
          (by rw [E.proj_mul, gmul_left]; exact h12) :=
          (E.mul_assoc _ _ _ hw_left h12).symm
    _ = E.mul (E.unitEmbed 1 (E.proj w).right) w
          (by simp [E.proj_unitEmbed]) := by
          congr 1
          exact (E.inv_mul_cancel (E.mul σ₁ σ₂ h)).trans (congrArg (E.unitEmbed 1) h12)
    _ = w := E.unitEmbed_one_mul w

/-- Associativity of fiberwise multiplication `L_α × L_β × L_γ → L_{αβγ}`. -/
theorem LineFiber.fiberMul_assoc {E : Twist G} {α β γ : Quiver.Total G}
    (h₁ : α.left = β.right) (h₂ : β.left = γ.right)
    (u : LineFiber E α) (v : LineFiber E β) (w : LineFiber E γ) :
    LineFiber.fiberCast (gmul_assoc α β γ h₁ h₂)
      (LineFiber.fiberMul (by simp [h₂]) (LineFiber.fiberMul h₁ u v) w) =
      LineFiber.fiberMul (by simp [h₁]) u (LineFiber.fiberMul h₂ v w) := by
  induction u using LineFiber.ind with
  | h a σ =>
    induction v using LineFiber.ind with
    | h b τ =>
      induction w using LineFiber.ind with
      | h c ρ =>
        rw [LineFiber.fiberMul_mk, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk,
          LineFiber.fiberMul_mk, LineFiber.fiberMul_mk]
        congr 1
        · ring
        · apply Subtype.ext
          exact E.mul_assoc σ.val τ.val ρ.val (by rw [σ.property, τ.property]; exact h₁)
              (by rw [τ.property, ρ.property]; exact h₂)

/-- Anti-multiplicativity `(u \cdot v)^* = v^* \cdot u^*` of fiberwise multiplication and
involution. -/
theorem LineFiber.fiberStar_fiberMul {E : Twist G} {α β : Quiver.Total G}
    (h : α.left = β.right) (u : LineFiber E α) (v : LineFiber E β) :
    LineFiber.fiberCast (ginv_gmul α β h) (LineFiber.fiberStar (LineFiber.fiberMul h u v)) =
      LineFiber.fiberMul (by simp [h]) (LineFiber.fiberStar v) (LineFiber.fiberStar u) := by
  induction u using LineFiber.ind with
  | h a σ =>
    induction v using LineFiber.ind with
    | h b τ =>
      rw [LineFiber.fiberMul_mk, LineFiber.fiberStar_mk, LineFiber.fiberCast_mk,
        LineFiber.fiberStar_mk, LineFiber.fiberStar_mk, LineFiber.fiberMul_mk]
      congr 1
      · rw [star_mul]
      · apply Subtype.ext
        exact E.inv_mul σ.val τ.val (by rw [σ.property, τ.property]; exact h)

end TwistAndFiberAlgebra

section Convolution

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
/-- Geometric cancellation `α (α⁻¹ γ) = γ` when `α.right = γ.right`. -/
theorem gmul_gmul_ginv_left {γ α : Quiver.Total G} (hα : α.right = γ.right) :
    gmul α (gmul (ginv α) γ (by simp [hα])) (by simp) = γ := by
  obtain ⟨x, y, p⟩ := γ
  obtain ⟨z, w, q⟩ := α
  dsimp at hα
  subst hα
  simp [ginv_def]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
/-- Geometric cancellation `α⁻¹ (α η) = η` when `α.left = η.right`. -/
theorem ginv_gmul_gmul_left {α η : Quiver.Total G} (h : α.left = η.right) :
    gmul (ginv α) (gmul α η h) (by simp) = η := by
  obtain ⟨x, y, p⟩ := α
  obtain ⟨z, w, q⟩ := η
  dsimp at h
  subst h
  simp [ginv_def]

/-- The geometric set product `gsetMul K₁ K₂` of two compact sets in a Hausdorff étale groupoid
is compact. -/
theorem IsCompact.gsetMul [T2Space (Quiver.Total G)] {K₁ K₂ : Set (Quiver.Total G)}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    IsCompact (CStarAlgebra.EtaleGroupoid.gsetMul K₁ K₂) := by
  have : T2Space G := t2Space_obj
  let compPairs : Set (Quiver.Total G × Quiver.Total G) :=
    {p | p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ p.1.left = p.2.right}
  have hclosed : IsClosed compPairs := by
    dsimp only [compPairs]
    exact (h₁.isClosed.preimage continuous_fst).inter
      ((h₂.isClosed.preimage continuous_snd).inter
        (isClosed_eq (continuous_source.comp continuous_fst)
          (continuous_target.comp continuous_snd)))
  have hcomp_pairs : IsCompact compPairs :=
    (h₁.prod h₂).of_isClosed_subset hclosed fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have : CompactSpace compPairs := isCompact_iff_compactSpace.mp hcomp_pairs
  have himg : CStarAlgebra.EtaleGroupoid.gsetMul K₁ K₂ =
      (fun p : compPairs ↦ gmul p.val.1 p.val.2 p.property.2.2) '' Set.univ := by
    ext γ
    simp only [CStarAlgebra.EtaleGroupoid.mem_gsetMul_iff, Set.mem_image,
      Set.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨α, hα, β, hβ, hcomp_eq, rfl⟩
      exact ⟨(α, β), ⟨hα, hβ, hcomp_eq⟩, rfl⟩
    · rintro ⟨⟨α, β⟩, ⟨hα, hβ, hcomp_eq⟩, rfl⟩
      exact ⟨α, hα, β, hβ, hcomp_eq, rfl⟩
  rw [himg]
  exact isCompact_univ.image (IsEtaleGroupoid.continuous_gmul.comp
    (((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk fun p : compPairs ↦ p.property.2.2))

namespace CompactlySupportedSection

variable {E : Twist G}

omit [IsEtaleGroupoid G] in
private lemma fiberStar_sum {ι : Type*} (s : Finset ι) {α : Quiver.Total G}
    (v : ι → LineFiber E α) :
    LineFiber.fiberStar (∑ i ∈ s, v i) = ∑ i ∈ s, LineFiber.fiberStar (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [IsEtaleGroupoid G] in
private lemma fiberCast_sum {ι : Type*} (s : Finset ι) {α β : Quiver.Total G} (h : α = β)
    (v : ι → LineFiber E α) :
    LineFiber.fiberCast h (∑ i ∈ s, v i) = ∑ i ∈ s, LineFiber.fiberCast h (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LineFiber.fiberCast_add, ih]

omit [IsEtaleGroupoid G] in
private lemma fiberMul_sum_left {ι : Type*} (s : Finset ι) {α β : Quiver.Total G}
    (h : α.left = β.right) (v : ι → LineFiber E α) (w : LineFiber E β) :
    LineFiber.fiberMul h (∑ i ∈ s, v i) w = ∑ i ∈ s, LineFiber.fiberMul h (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LineFiber.fiberMul_add_left, ih]

omit [IsEtaleGroupoid G] in
private lemma fiberMul_sum_right {ι : Type*} (s : Finset ι) {α β : Quiver.Total G}
    (h : α.left = β.right) (v : LineFiber E α) (w : ι → LineFiber E β) :
    LineFiber.fiberMul h v (∑ i ∈ s, w i) = ∑ i ∈ s, LineFiber.fiberMul h v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LineFiber.fiberMul_add_right, ih]

omit [IsEtaleGroupoid G] in
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → CompactlySupportedSection E)
    (γ : Quiver.Total G) :
    (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [IsEtaleGroupoid G] in
theorem sectionSupport_add_subset (f g : CompactlySupportedSection E) :
    sectionSupport E (f + g).toFun ⊆ sectionSupport E f.toFun ∪ sectionSupport E g.toFun := by
  refine closure_minimal ?_ (isClosed_closure.union isClosed_closure)
  intro γ hγ
  simp only [Set.mem_ofPred_eq, add_apply, ne_eq] at hγ
  by_cases hf0 : f γ = 0
  · rw [hf0, zero_add] at hγ
    exact Or.inr (subset_closure hγ)
  · exact Or.inl (subset_closure hf0)

omit [IsEtaleGroupoid G] in
theorem sectionSupport_smul_subset (c : ℂ) (f : CompactlySupportedSection E) :
    sectionSupport E (c • f).toFun ⊆ sectionSupport E f.toFun := by
  refine closure_minimal (fun γ hγ ↦ subset_closure ?_) isClosed_closure
  simp only [Set.mem_ofPred_eq, smul_apply, ne_eq] at hγ ⊢
  intro hf0
  exact hγ (by simp [hf0])

/-- Finite subset of `SourceFiber G x` containing the support of `f` on `G_x`. -/
noncomputable def sourceSupportFinset (f : CompactlySupportedSection E) (x : G) :
    Finset (SourceFiber G x) :=
  ((IsCompact.finite_inter_sourceFiber f.hasCompactSupport_toFun x).toFinset).preimage
    Subtype.val Subtype.val_injective.injOn

@[simp] theorem mem_sourceSupportFinset_iff {f : CompactlySupportedSection E} {x : G}
    {η : SourceFiber G x} :
    η ∈ sourceSupportFinset f x ↔ η.val ∈ sectionSupport E f.toFun := by
  simp only [sourceSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
    Set.mem_inter_iff, and_iff_left_iff_imp]
  exact fun _ ↦ η.property

theorem mem_sourceSupportFinset_of_apply_ne_zero {f : CompactlySupportedSection E} {x : G}
    {η : SourceFiber G x} (hη : f η.val ≠ 0) :
    η ∈ sourceSupportFinset f x :=
  mem_sourceSupportFinset_iff.mpr (subset_closure hη)

theorem sourceSupportFinset_add_subset (f g : CompactlySupportedSection E) (x : G)
    [DecidableEq (SourceFiber G x)] :
    sourceSupportFinset (f + g) x ⊆ sourceSupportFinset f x ∪ sourceSupportFinset g x := by
  intro η hη
  rw [Finset.mem_union]
  simp only [mem_sourceSupportFinset_iff] at hη ⊢
  exact sectionSupport_add_subset f g hη

/-- Finite subset of `RangeFiber G x` containing the support of `f` on `G^x`. -/
noncomputable def rangeSupportFinset (f : CompactlySupportedSection E) (x : G) :
    Finset (RangeFiber G x) :=
  ((IsCompact.finite_inter_rangeFiber f.hasCompactSupport_toFun x).toFinset).preimage
    Subtype.val Subtype.val_injective.injOn

@[simp] theorem mem_rangeSupportFinset_iff {f : CompactlySupportedSection E} {x : G}
    {α : RangeFiber G x} :
    α ∈ rangeSupportFinset f x ↔ α.val ∈ sectionSupport E f.toFun := by
  simp only [rangeSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
    Set.mem_inter_iff, and_iff_left_iff_imp]
  exact fun _ ↦ α.property

theorem mem_rangeSupportFinset_of_apply_ne_zero {f : CompactlySupportedSection E} {x : G}
    {α : RangeFiber G x} (hα : f α.val ≠ 0) :
    α ∈ rangeSupportFinset f x :=
  mem_rangeSupportFinset_iff.mpr (subset_closure hα)

/-- Single summand `f(γ η⁻¹) g(η) ∈ L_γ` for `η ∈ G_{s(γ)}`. -/
noncomputable def convTerm (f g : CompactlySupportedSection E) (γ : Quiver.Total G)
    (η : SourceFiber G γ.left) : LineFiber E γ :=
  LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right η.property.symm)
    (LineFiber.fiberMul (by simp)
      (f (gmul γ (ginv η.val) (by rw [ginv_right]; exact η.property.symm))) (g η.val))

omit [IsEtaleGroupoid G] in
/-- Definitional formula for `convTerm`. -/
theorem convTerm_def (f g : CompactlySupportedSection E) (γ : Quiver.Total G)
    (η : SourceFiber G γ.left) :
    convTerm f g γ η = LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right η.property.symm)
      (LineFiber.fiberMul (by simp)
        (f (gmul γ (ginv η.val) (by rw [ginv_right]; exact η.property.symm))) (g η.val)) := rfl

omit [IsEtaleGroupoid G] in
theorem convTerm_eq_zero_of_right_eq_zero (f g : CompactlySupportedSection E)
    (γ : Quiver.Total G) {η : SourceFiber G γ.left} (hg : g η.val = 0) :
    convTerm f g γ η = 0 := by
  simp [convTerm, hg]

omit [IsEtaleGroupoid G] in
theorem convTerm_eq_zero_of_left_eq_zero (f g : CompactlySupportedSection E)
    (γ : Quiver.Total G) {η : SourceFiber G γ.left}
    (hf : f (gmul γ (ginv η.val) (by rw [ginv_right]; exact η.property.symm)) = 0) :
    convTerm f g γ η = 0 := by
  simp [convTerm, hf]

/-- Pointwise convolution
`(f * g)(γ) = \sum_{\eta \in G_{s(\gamma)}} f(\gamma\eta^{-1}) g(\eta)`. -/
noncomputable def convFun (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    LineFiber E γ :=
  ∑ η ∈ sourceSupportFinset g γ.left, convTerm f g γ η

/-- Definitional formula for `convFun`. -/
theorem convFun_def (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun f g γ = ∑ η ∈ sourceSupportFinset g γ.left, convTerm f g γ η := rfl

theorem convFun_eq_sum_of_subset {f g : CompactlySupportedSection E} {γ : Quiver.Total G}
    {F : Finset (SourceFiber G γ.left)} (hF : sourceSupportFinset g γ.left ⊆ F) :
    convFun f g γ = ∑ η ∈ F, convTerm f g γ η := by
  refine Finset.sum_subset hF fun η _ hηF ↦ ?_
  apply convTerm_eq_zero_of_right_eq_zero
  by_contra hg
  exact hηF (mem_sourceSupportFinset_of_apply_ne_zero hg)

/-- Range-fiber summand `f(α) g(α⁻¹ γ) ∈ L_γ` for `α ∈ G^{r(γ)}`. -/
noncomputable def convRangeTerm (f g : CompactlySupportedSection E) (γ : Quiver.Total G)
    (α : RangeFiber G γ.right) : LineFiber E γ :=
  LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
    (LineFiber.fiberMul (by simp)
      (f α.val) (g (gmul (ginv α.val) γ (by rw [ginv_left]; exact α.property))))

omit [IsEtaleGroupoid G] in
/-- Definitional formula for `convRangeTerm`. -/
theorem convRangeTerm_def (f g : CompactlySupportedSection E) (γ : Quiver.Total G)
    (α : RangeFiber G γ.right) :
    convRangeTerm f g γ α = LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
      (LineFiber.fiberMul (by simp)
        (f α.val) (g (gmul (ginv α.val) γ (by rw [ginv_left]; exact α.property)))) := rfl

omit [IsEtaleGroupoid G] in
theorem fiberCast_eq_of_eq {δ₁ δ₂ γ : Quiver.Total G}
    (hδ : δ₁ = δ₂) (h₁ : δ₁ = γ) (h₂ : δ₂ = γ)
    (v₁ : LineFiber E δ₁) (v₂ : LineFiber E δ₂)
    (hv : LineFiber.fiberCast hδ v₁ = v₂) :
    LineFiber.fiberCast h₁ v₁ = LineFiber.fiberCast h₂ v₂ := by
  subst hδ
  exact congrArg (LineFiber.fiberCast h₁) hv

omit [IsEtaleGroupoid G] in
private lemma section_congr_apply (f : CompactlySupportedSection E)
    {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) :
    LineFiber.fiberCast h (f γ₁) = f γ₂ := by
  subst h
  rfl

omit [IsEtaleGroupoid G] in
private lemma fiberMul_congr_right {α₁ α₂ β₁ β₂ : Quiver.Total G}
    (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (h₁ : α₁.left = β₁.right) (h₂ : α₂.left = β₂.right)
    (u₁ : LineFiber E α₁) (u₂ : LineFiber E α₂)
    (v₁ : LineFiber E β₁) (v₂ : LineFiber E β₂)
    (hu : LineFiber.fiberCast hα u₁ = u₂)
    (hv : LineFiber.fiberCast hβ v₁ = v₂) :
    LineFiber.fiberCast (gmul_congr hα hβ h₁ h₂) (LineFiber.fiberMul h₁ u₁ v₁) =
      LineFiber.fiberMul h₂ u₂ v₂ := by
  subst hα hβ hu hv
  rfl

omit [IsEtaleGroupoid G] in
theorem convTerm_eq_convRangeTerm (f g : CompactlySupportedSection E) (γ : Quiver.Total G)
    (η : SourceFiber G γ.left) :
    convTerm f g γ η = convRangeTerm f g γ (sourceFiberEquivRangeFiberOfArrow γ η) := by
  dsimp [convTerm, convRangeTerm]
  have harg : gmul (ginv (sourceFiberEquivRangeFiberOfArrow γ η).val) γ
      (by rw [ginv_left]; exact (sourceFiberEquivRangeFiberOfArrow γ η).property) = η.val :=
    (gmul_congr (congrArg ginv (sourceFiberEquivRangeFiberOfArrow_apply γ η)) rfl _ _).trans
      (LineFiber.gmul_ginv_gmul_left η.property.symm)
  refine fiberCast_eq_of_eq (gmul_congr rfl harg.symm _ _) _ _ _ _ ?_
  exact fiberMul_congr_right rfl harg.symm _ _ _ _ _ _ rfl (section_congr_apply g harg.symm)

theorem convFun_eq_sum_range_of_subset {f g : CompactlySupportedSection E} {γ : Quiver.Total G}
    {F : Finset (RangeFiber G γ.right)} (hF : rangeSupportFinset f γ.right ⊆ F) :
    convFun f g γ = ∑ α ∈ F, convRangeTerm f g γ α := by
  classical
  let e := sourceFiberEquivRangeFiberOfArrow γ
  let F' : Finset (SourceFiber G γ.left) :=
    sourceSupportFinset g γ.left ∪ F.map e.symm.toEmbedding
  have h1 : convFun f g γ = ∑ η ∈ F', convTerm f g γ η :=
    convFun_eq_sum_of_subset Finset.subset_union_left
  have h2 : ∑ η ∈ F', convTerm f g γ η = ∑ α ∈ F'.map e.toEmbedding, convRangeTerm f g γ α := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun η _ ↦ convTerm_eq_convRangeTerm f g γ η
  rw [h1, h2]
  refine (Finset.sum_subset ?_ fun α _ hαF ↦ ?_).symm
  · intro α hα
    rw [Finset.mem_map]
    refine ⟨e.symm α, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨α, hα, rfl⟩),
      e.apply_symm_apply α⟩
  · have hf0 : f α.val = 0 := by
      by_contra hfne
      exact hαF (hF (mem_rangeSupportFinset_of_apply_ne_zero hfne))
    simp [convRangeTerm, hf0]

theorem sectionSupport_convFun_subset [T2Space (Quiver.Total G)]
    (f g : CompactlySupportedSection E) :
    sectionSupport E (convFun f g) ⊆
      gsetMul (sectionSupport E f.toFun) (sectionSupport E g.toFun) := by
  have hcomp : IsCompact (gsetMul (sectionSupport E f.toFun) (sectionSupport E g.toFun)) :=
    IsCompact.gsetMul f.hasCompactSupport_toFun g.hasCompactSupport_toFun
  refine closure_minimal ?_ hcomp.isClosed
  intro γ hγ
  simp only [Set.mem_ofPred_eq, convFun, ne_eq] at hγ
  obtain ⟨η, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hf_ne : f (gmul γ (ginv η.val) (by rw [ginv_right]; exact η.property.symm)) ≠ 0 := fun hf0 ↦
    hterm (convTerm_eq_zero_of_left_eq_zero f g γ hf0)
  have hg_ne : g η.val ≠ 0 := fun hg0 ↦
    hterm (convTerm_eq_zero_of_right_eq_zero f g γ hg0)
  exact ⟨gmul γ (ginv η.val)
      (by rw [ginv_right]; exact η.property.symm), subset_closure hf_ne, η.val,
    subset_closure hg_ne, by simp, LineFiber.gmul_ginv_gmul_right η.property.symm⟩

theorem hasCompactSupport_convFun [T2Space (Quiver.Total G)]
    (f g : CompactlySupportedSection E) :
    IsCompact (sectionSupport E (convFun f g)) :=
  (IsCompact.gsetMul f.hasCompactSupport_toFun g.hasCompactSupport_toFun).of_isClosed_subset
    isClosed_closure (sectionSupport_convFun_subset f g)

/-! ### Bilinearity and Continuity of `convFun` -/

theorem convFun_add_left (f₁ f₂ g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun (f₁ + f₂) g γ = convFun f₁ g γ + convFun f₂ g γ := by
  simp only [convFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  dsimp [convTerm]
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (f₁ _ + f₂ _) (g _)) = _
  rw [LineFiber.fiberMul_add_left, LineFiber.fiberCast_add]

theorem convFun_zero_left (g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun 0 g γ = 0 := by
  simp only [convFun]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  dsimp [convTerm]
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (0 : LineFiber E _) (g _)) = 0
  simp

theorem convFun_sum_left {ι : Type*} (s : Finset ι) (f : ι → CompactlySupportedSection E)
    (g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun (∑ i ∈ s, f i) g γ = ∑ i ∈ s, convFun (f i) g γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convFun_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, convFun_add_left, ih]

theorem convFun_add_right (f g₁ g₂ : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun f (g₁ + g₂) γ = convFun f g₁ γ + convFun f g₂ γ := by
  classical
  let F := sourceSupportFinset g₁ γ.left ∪ sourceSupportFinset g₂ γ.left
  have hF : sourceSupportFinset (g₁ + g₂) γ.left ⊆ F := by
    intro η hη
    have hη' := sourceSupportFinset_add_subset g₁ g₂ γ.left hη
    rw [Finset.mem_union] at hη'
    exact Finset.mem_union.mpr hη'
  rw [convFun_eq_sum_of_subset (F := F) hF,
    convFun_eq_sum_of_subset (F := F) Finset.subset_union_left,
    convFun_eq_sum_of_subset (F := F) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  dsimp [convTerm]
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (f _) (g₁ _ + g₂ _)) = _
  rw [LineFiber.fiberMul_add_right, LineFiber.fiberCast_add]

theorem convFun_zero_right (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun f 0 γ = 0 := by
  simp only [convFun]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  dsimp [convTerm]
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (f _) (0 : LineFiber E _)) = 0
  simp

theorem convFun_smul_left (c : ℂ) (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun (c • f) g γ = c • convFun f g γ := by
  simp only [convFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  dsimp [convTerm]
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (c • f _) (g _)) = _
  rw [LineFiber.fiberMul_smul_left, LineFiber.fiberCast_smul]

theorem convFun_smul_right (c : ℂ) (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    convFun f (c • g) γ = c • convFun f g γ := by
  rw [convFun_eq_sum_of_subset (F := sourceSupportFinset g γ.left) (fun η hη ↦ by
      simp only [sourceSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
        Set.mem_inter_iff] at hη ⊢
      exact ⟨sectionSupport_smul_subset c g hη.1, hη.2⟩)]
  simp only [convFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  dsimp [convTerm]
  change LineFiber.fiberCast _ (LineFiber.fiberMul _ (f _) (c • g _)) = _
  rw [LineFiber.fiberMul_smul_right, LineFiber.fiberCast_smul]

private lemma isContinuousSection_convFun_of_subset_bisection [T2Space (Quiver.Total G)]
    {f g : CompactlySupportedSection E} {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) (hfB : sectionSupport E f.toFun ⊆ B) :
    IsContinuousSection E (convFun f g) := by
  classical
  have : T2Space G := t2Space_obj
  intro B' S' hB' hS' hproj'
  rw [continuous_iff_continuousAt]
  intro δ₀
  let K_r : Set G := Quiver.Total.right '' sectionSupport E f.toFun
  have hKr_closed : IsClosed K_r := (f.hasCompactSupport_toFun.image continuous_target).isClosed
  by_cases hδ₀ : δ₀.val.right ∈ K_r
  · obtain ⟨α₀, hα₀_supp, hα₀_r⟩ := hδ₀
    have hα₀B : α₀ ∈ B := hfB hα₀_supp
    let emb_r := hB.isOpenEmbedding_right
    let V_r : Set G := Set.range (B.domRestrict Quiver.Total.right)
    have hVr_open : IsOpen V_r := emb_r.isOpen_range
    have hδ₀Vr : δ₀.val.right ∈ V_r := ⟨⟨α₀, hα₀B⟩, hα₀_r⟩
    let U : Set B' := {δ : B' | δ.val.right ∈ V_r}
    have hUo : IsOpen U := hVr_open.preimage (continuous_target.comp continuous_subtypeVal)
    let rHomeo : B ≃ₜ V_r := emb_r.isEmbedding.toHomeomorph
    let αMap : U → B := fun y ↦ rHomeo.symm ⟨y.val.val.right, y.property⟩
    have hαMap_cont : Continuous αMap :=
      rHomeo.symm.continuous.comp
        ((continuous_target.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
          fun y ↦ y.property)
    have hαMap_r : ∀ y : U, (αMap y).val.right = y.val.val.right := fun y ↦
      congrArg Subtype.val (rHomeo.apply_symm_apply ⟨y.val.val.right, y.property⟩)
    let βMap : U → Quiver.Total G :=
        fun y ↦ gmul (ginv (αMap y).val) y.val.val (by simp [hαMap_r y])
    have hβMap_cont : Continuous βMap :=
      IsEtaleGroupoid.continuous_gmul.comp
        (((continuous_ginv.comp (continuous_subtypeVal.comp hαMap_cont)).prodMk
          (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
            fun y ↦ by simp [hαMap_r y])
    let y₀ : U := ⟨δ₀, hδ₀Vr⟩
    obtain ⟨B₁, S₁, hB₁, hα₀B₁, hS₁, hproj₁⟩ := E.locallyTrivial (αMap y₀).val
    obtain ⟨B₂, S₂, hB₂, hβ₀B₂, hS₂, hproj₂⟩ := E.locallyTrivial (βMap y₀)
    let W : Set U := {y : U | (αMap y).val ∈ B₁ ∧ βMap y ∈ B₂}
    have hWo : IsOpen W :=
      (hB₁.isOpen.preimage (continuous_subtypeVal.comp hαMap_cont)).inter
        (hB₂.isOpen.preimage hβMap_cont)
    have hy₀W : y₀ ∈ W := ⟨hα₀B₁, hβ₀B₂⟩
    let p₁ : W → B₁ := fun w ↦ ⟨(αMap w.val).val, w.property.1⟩
    let p₂ : W → B₂ := fun w ↦ ⟨βMap w.val, w.property.2⟩
    have hp₁_cont : Continuous p₁ :=
      (continuous_subtypeVal.comp (hαMap_cont.comp continuous_subtypeVal)).subtype_mk _
    have hp₂_cont : Continuous p₂ :=
      (hβMap_cont.comp continuous_subtypeVal).subtype_mk _
    let c₁ : W → ℂ := fun w ↦
      LineFiber.coord ⟨S₁ (p₁ w), hproj₁ (p₁ w)⟩ (f (αMap w.val).val)
    let c₂ : W → ℂ := fun w ↦
      LineFiber.coord ⟨S₂ (p₂ w), hproj₂ (p₂ w)⟩ (g (βMap w.val))
    have hc₁_cont : Continuous c₁ := (f.continuous_toFun B₁ S₁ hB₁ hS₁ hproj₁).comp hp₁_cont
    have hc₂_cont : Continuous c₂ := (g.continuous_toFun B₂ S₂ hB₂ hS₂ hproj₂).comp hp₂_cont
    have hcomp_S : ∀ w : W, (E.proj (S₁ (p₁ w))).left = (E.proj (S₂ (p₂ w))).right := fun w ↦ by
      rw [hproj₁, hproj₂]
      dsimp [p₁, p₂, βMap]
      simp
    let S_mul : W → E.carrier := fun w ↦
      E.mul (S₁ (p₁ w)) (S₂ (p₂ w)) (hcomp_S w)
    have hS_mul_cont : Continuous S_mul :=
      E.continuous_mul.comp
        (((hS₁.comp hp₁_cont).prodMk (hS₂.comp hp₂_cont)).subtype_mk hcomp_S)
    have hS_mul_proj : ∀ w : W, E.proj (S_mul w) = w.val.val.val := fun w ↦ by
      dsimp [S_mul]
      rw [E.proj_mul]
      exact (gmul_congr (hproj₁ (p₁ w)) (hproj₂ (p₂ w)) _ _).trans
        (gmul_gmul_ginv_left (hαMap_r w.val))
    obtain ⟨u, hu_cont, hu_spec⟩ :=
      E.exists_continuous_circle_of_proj_eq hS_mul_cont
        (hS'.comp (continuous_subtypeVal.comp continuous_subtypeVal))
        (fun w ↦ (hS_mul_proj w).trans (hproj' w.val.val).symm)
    have heqW : ∀ w : W,
        LineFiber.coord ⟨S' w.val.val, hproj' w.val.val⟩ (convFun f g w.val.val.val) =
          (u w : ℂ) * (c₁ w * c₂ w) := by
      intro w
      let α_w : RangeFiber G w.val.val.val.right := ⟨(αMap w.val).val, hαMap_r w.val⟩
      have hsub : rangeSupportFinset f w.val.val.val.right ⊆ {α_w} := by
        intro α hα
        simp only [rangeSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
          Set.mem_inter_iff] at hα
        rw [Finset.mem_singleton]
        apply Subtype.ext
        exact hB.injOn_right (hfB hα.1) (αMap w.val).property (hα.2.trans (hαMap_r w.val).symm)
      rw [convFun_eq_sum_range_of_subset hsub, Finset.sum_singleton]
      let σ₁ : E.Fiber (αMap w.val).val := ⟨S₁ (p₁ w), hproj₁ (p₁ w)⟩
      let σ₂ : E.Fiber (βMap w.val) := ⟨S₂ (p₂ w), hproj₂ (p₂ w)⟩
      have hf_eq : f (αMap w.val).val = LineFiber.mk (c₁ w) σ₁ := (LineFiber.mk_coord σ₁ _).symm
      have hg_eq : g (βMap w.val) = LineFiber.mk (c₂ w) σ₂ := (LineFiber.mk_coord σ₂ _).symm
      have hterm_eq : convRangeTerm f g w.val.val.val α_w =
          LineFiber.mk (c₁ w * c₂ w) ⟨S_mul w, hS_mul_proj w⟩ := by
        dsimp [convRangeTerm]
        change LineFiber.fiberCast (gmul_gmul_ginv_left (hαMap_r w.val))
            (LineFiber.fiberMul (by simp) (f (αMap w.val).val) (g (βMap w.val))) =
          LineFiber.mk (c₁ w * c₂ w) ⟨S_mul w, hS_mul_proj w⟩
        rw [hf_eq, hg_eq, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk]
      let σ' : E.Fiber w.val.val.val := ⟨S' w.val.val, hproj' w.val.val⟩
      have hlift : (⟨S_mul w, hS_mul_proj w⟩ : E.Fiber w.val.val.val) =
          ⟨E.smulCircle (u w) σ'.val, (E.proj_smulCircle (u w) σ'.val).trans σ'.property⟩ :=
        Subtype.ext (hu_spec w).symm
      let z : Circle := u w
      have hcircle : star (z : ℂ) * ((u w : ℂ) * (c₁ w * c₂ w)) = c₁ w * c₂ w := by
        calc star (z : ℂ) * ((z : ℂ) * (c₁ w * c₂ w))
            = (star (z : ℂ) * (z : ℂ)) * (c₁ w * c₂ w) := by ring
          _ = 1 * (c₁ w * c₂ w) := by
              rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
                inv_mul_cancel, Circle.coe_one]
          _ = c₁ w * c₂ w := one_mul _
      rw [hterm_eq, hlift]
      change LineFiber.coord σ'
          (LineFiber.mk (c₁ w * c₂ w)
            ⟨E.smulCircle z σ'.val, (E.proj_smulCircle z σ'.val).trans σ'.property⟩) =
        (u w : ℂ) * (c₁ w * c₂ w)
      conv_lhs => rw [← hcircle]
      rw [LineFiber.mk_smulCircle z ((u w : ℂ) * (c₁ w * c₂ w)) σ', LineFiber.coord_mk]
    have hcontW : Continuous (fun w : W ↦
        LineFiber.coord ⟨S' w.val.val, hproj' w.val.val⟩ (convFun f g w.val.val.val)) := by
      have hfun : (fun w : W ↦
          LineFiber.coord ⟨S' w.val.val, hproj' w.val.val⟩ (convFun f g w.val.val.val)) =
          fun w : W ↦ (u w : ℂ) * (c₁ w * c₂ w) := funext heqW
      rw [hfun]
      exact (continuous_subtypeVal.comp hu_cont).mul (hc₁_cont.mul hc₂_cont)
    have hcontAtU : ContinuousAt
        (fun y : U ↦ LineFiber.coord ⟨S' y.val, hproj' y.val⟩ (convFun f g y.val.val)) y₀ :=
      (hWo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y₀, hy₀W⟩)).mp hcontW.continuousAt
    exact (hUo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := y₀)).mp hcontAtU
  · let U : Set B' := {δ : B' | δ.val.right ∉ K_r}
    have hUo : IsOpen U :=
      hKr_closed.isOpen_compl.preimage (continuous_target.comp continuous_subtypeVal)
    have hev : (fun δ : B' ↦ LineFiber.coord ⟨S' δ, hproj' δ⟩ (convFun f g δ.val)) =ᶠ[𝓝 δ₀]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hUo.mem_nhds hδ₀] with δ hδU
      have hempty : rangeSupportFinset f δ.val.right = ∅ := by
        ext α
        simp only [rangeSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
          Set.mem_inter_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hα_supp, hα_r⟩
        exact hδU ⟨α.val, hα_supp, hα_r⟩
      rw [convFun_eq_sum_range_of_subset (f := f) (g := g) (F := ∅) (by rw [hempty]),
        Finset.sum_empty, LineFiber.coord_zero]
    exact continuousAt_const.congr hev.symm

theorem isContinuousSection_convFun [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (f g : CompactlySupportedSection E) :
    IsContinuousSection E (convFun f g) := by
  classical
  let K := sectionSupport E f.toFun
  have hK : IsCompact K := f.hasCompactSupport_toFun
  choose B hB_bis hB_mem using fun γ : K ↦
    exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ γ.val)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun γ : K ↦ B γ) (fun γ ↦ (hB_bis γ).isOpen)
    fun γ hγ ↦ Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (hB_mem ⟨γ, hγ⟩).1⟩
  have hKt : K ⊆ ⋃ i : t, B i.val := fun γ hγ ↦ by
    obtain ⟨a, ha, hγa⟩ := Set.mem_iUnion₂.mp (ht hγ)
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hγa⟩
  obtain ⟨χ, _, hχB, hχ_sum, _⟩ :=
    exists_bisection_partitionOfUnity hK (fun i : t ↦ B i.val) (fun i : t ↦ hB_bis i.val) hKt
  let fi : t → CompactlySupportedSection E := fun i ↦
    smulRealContinuousMap (χ i).toContinuousMap f
  have hf_decomp : f = ∑ i : t, fi i := by
    ext γ
    have hsmul_sum : (∑ i : t, (χ i γ : ℂ)) • f γ = ∑ i : t, fi i γ :=
      Finset.sum_smul
    rw [sum_apply, ← hsmul_sum]
    by_cases hγK : γ ∈ K
    · have h1 : (∑ i : t, (χ i γ : ℂ)) = 1 := by
        exact_mod_cast hχ_sum γ hγK
      rw [h1, one_smul]
    · have hf0 : f γ = 0 := by
        by_contra hne
        exact hγK (subset_closure hne)
      rw [hf0, smul_zero]
  have hconv_eq : convFun f g = fun γ ↦ ∑ i : t, convFun (fi i) g γ := by
    ext γ
    conv_lhs => rw [hf_decomp]
    exact convFun_sum_left Finset.univ fi g γ
  rw [hconv_eq]
  clear hconv_eq hf_decomp hχ_sum
  induction (Finset.univ : Finset t) using Finset.induction_on with
  | empty =>
    simpa using (IsContinuousSection.zero (E := E))
  | insert a s ha ih =>
    have hstep : (fun γ ↦ ∑ i ∈ insert a s, convFun (fi i) g γ) =
        fun γ ↦ convFun (fi a) g γ + ∑ i ∈ s, convFun (fi i) g γ := by
      ext γ
      exact Finset.sum_insert ha
    rw [hstep]
    refine IsContinuousSection.add ?_ ih
    exact isContinuousSection_convFun_of_subset_bisection (hB_bis a.val)
      ((sectionSupport_smulRealContinuousMap_subset _ f).trans
        (Set.inter_subset_left.trans (hχB a)))

/-! ### Associative $*$-Algebra Structure on `CompactlySupportedSection E` -/

section AlgebraInstances

variable [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

noncomputable instance instMul : Mul (CompactlySupportedSection E) where
  mul f g :=
    { toFun := convFun f g
      continuous_toFun := isContinuousSection_convFun f g
      hasCompactSupport_toFun := hasCompactSupport_convFun f g }

@[simp] theorem mul_apply (f g : CompactlySupportedSection E) (γ : Quiver.Total G) :
    (f * g) γ = convFun f g γ := rfl

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma triple_term_assoc (f g h : CompactlySupportedSection E) (x y : G) (p : x ⟶ y)
    (α : RangeFiber G y) (η : SourceFiber G x) :
    LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right η.property.symm)
      (LineFiber.fiberMul (by simp)
        (convRangeTerm f g (gmul ⟨x, y, p⟩ (ginv η.val) (by rw [ginv_right]; exact η.property.symm))
          ⟨α.val, by rw [gmul_right]; exact α.property⟩) (h η.val)) =
    LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
      (LineFiber.fiberMul (by simp)
        (f α.val) (convTerm g h (gmul (ginv α.val) ⟨x, y, p⟩ (by rw [ginv_left]; exact α.property))
          ⟨η.val, by rw [gmul_left]; exact η.property⟩)) := by
  obtain ⟨⟨a, b, q⟩, hα⟩ := α
  obtain ⟨⟨c, d, r⟩, hη⟩ := η
  dsimp at hα hη
  cases hα
  cases hη
  dsimp [convRangeTerm, convTerm]
  have hβ_eq :
      gmul (gmul (ginv ⟨a, y, q⟩) ⟨x, y, p⟩ (by rw [ginv_left])) (ginv ⟨x, d, r⟩)
        (by rw [gmul_left, ginv_right]) =
      gmul (ginv ⟨a, y, q⟩) (gmul ⟨x, y, p⟩ (ginv ⟨x, d, r⟩) (by rw [ginv_right]))
        (by rw [ginv_left, gmul_right]) :=
    gmul_assoc (ginv ⟨a, y, q⟩) ⟨x, y, p⟩ (ginv ⟨x, d, r⟩) (by rw [ginv_left]) (by rw [ginv_right])
  have hg_congr :
      LineFiber.fiberCast hβ_eq
        (g (gmul (gmul (ginv ⟨a, y, q⟩) ⟨x, y, p⟩ (by rw [ginv_left])) (ginv ⟨x, d, r⟩)
          (by rw [gmul_left, ginv_right]))) =
      g (gmul (ginv ⟨a, y, q⟩) (gmul ⟨x, y, p⟩ (ginv ⟨x, d, r⟩) (by rw [ginv_right]))
        (by rw [ginv_left, gmul_right])) :=
    section_congr_apply g hβ_eq
  let β₂ := gmul (gmul (ginv ⟨a, y, q⟩) ⟨x, y, p⟩ (by rw [ginv_left])) (ginv ⟨x, d, r⟩)
    (by rw [gmul_left, ginv_right])
  rw [← hg_congr]
  induction f ⟨a, y, q⟩ using LineFiber.ind with
  | h z₁ σ₁ =>
    induction g β₂ using LineFiber.ind with
    | h z₂ σ₂ =>
      induction h ⟨x, d, r⟩ using LineFiber.ind with
      | h z₃ σ₃ =>
        simp only [LineFiber.fiberCast_mk, LineFiber.fiberMul_mk]
        congr 1
        · ring
        · apply Subtype.ext
          exact E.mul_assoc σ₁.val σ₂.val σ₃.val
            (by rw [σ₁.property, σ₂.property]; simp [β₂])
                (by rw [σ₂.property, σ₃.property]; simp [β₂])

theorem mul_assoc_section (f g h : CompactlySupportedSection E) :
    (f * g) * h = f * (g * h) := by
  ext ⟨x, y, p⟩
  simp only [mul_apply]
  let F_f := rangeSupportFinset f y
  let F_h := sourceSupportFinset h x
  rw [convFun_eq_sum_of_subset (f := f * g) (g := h) (F := F_h) (Finset.Subset.refl _),
    convFun_eq_sum_range_of_subset (f := f) (g := g * h) (F := F_f) (Finset.Subset.refl _)]
  have hL : ∀ η ∈ F_h,
      convTerm (f * g) h ⟨x, y, p⟩ η =
        ∑ α ∈ F_f,
          LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right η.property.symm)
            (LineFiber.fiberMul (by simp)
              (convRangeTerm f g (gmul ⟨x, y, p⟩ (ginv η.val)
                  (by rw [ginv_right]; exact η.property.symm))
                ⟨α.val, by rw [gmul_right]; exact α.property⟩) (h η.val)) := by
    intro η _
    dsimp [convTerm, mul_apply]
    let emb : RangeFiber G y ↪
        RangeFiber G (gmul ⟨x, y, p⟩ (ginv η.val)
            (by rw [ginv_right]; exact η.property.symm)).right :=
      ⟨fun α ↦ ⟨α.val, by rw [gmul_right]; exact α.property⟩,
       fun a₁ a₂ h ↦ by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have hsub : rangeSupportFinset f
        (gmul ⟨x, y, p⟩ (ginv η.val) (by rw [ginv_right]; exact η.property.symm)).right ⊆
        F_f.map emb := by
      intro α hα
      simp only [rangeSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
        Set.mem_inter_iff] at hα
      have hαy : α.val.right = y := hα.2.trans (gmul_right _ _ _)
      exact Finset.mem_map.mpr ⟨⟨α.val, hαy⟩, by
        simp only [F_f, rangeSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
          Set.mem_inter_iff]
        exact ⟨hα.1, hαy⟩, Subtype.ext rfl⟩
    rw [convFun_eq_sum_range_of_subset (F := F_f.map emb) hsub, Finset.sum_map,
      fiberMul_sum_left, fiberCast_sum]
    rfl
  have hR : ∀ α ∈ F_f,
      convRangeTerm f (g * h) ⟨x, y, p⟩ α =
        ∑ η ∈ F_h,
          LineFiber.fiberCast (gmul_gmul_ginv_left α.property)
            (LineFiber.fiberMul (by simp)
              (f α.val) (convTerm g h (gmul (ginv α.val) ⟨x, y, p⟩
                  (by rw [ginv_left]; exact α.property))
                ⟨η.val, by rw [gmul_left]; exact η.property⟩)) := by
    intro α _
    dsimp [convRangeTerm, mul_apply]
    let emb : SourceFiber G x ↪
        SourceFiber G (gmul (ginv α.val) ⟨x, y, p⟩ (by rw [ginv_left]; exact α.property)).left :=
      ⟨fun η ↦ ⟨η.val, by rw [gmul_left]; exact η.property⟩,
       fun a₁ a₂ h ↦ by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have hsub : sourceSupportFinset h
        (gmul (ginv α.val) ⟨x, y, p⟩ (by rw [ginv_left]; exact α.property)).left ⊆
        F_h.map emb := by
      intro η hη
      simp only [sourceSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
        Set.mem_inter_iff] at hη
      have hηx : η.val.left = x := hη.2.trans (gmul_left _ _ _)
      exact Finset.mem_map.mpr ⟨⟨η.val, hηx⟩, by
        simp only [F_h, sourceSupportFinset, Finset.mem_preimage, Set.Finite.mem_toFinset,
          Set.mem_inter_iff]
        exact ⟨hη.1, hηx⟩, Subtype.ext rfl⟩
    rw [convFun_eq_sum_of_subset (F := F_h.map emb) hsub, Finset.sum_map,
      fiberMul_sum_right, fiberCast_sum]
    rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun η _ ↦
    triple_term_assoc f g h x y p α η

noncomputable instance instNonUnitalRing : NonUnitalRing (CompactlySupportedSection E) where
  mul_assoc := mul_assoc_section
  left_distrib f g h := ext fun γ ↦ convFun_add_right f g h γ
  right_distrib f g h := ext fun γ ↦ convFun_add_left f g h γ
  zero_mul f := ext fun γ ↦ convFun_zero_left f γ
  mul_zero f := ext fun γ ↦ convFun_zero_right f γ

noncomputable instance instSMulCommClass :
    SMulCommClass ℂ (CompactlySupportedSection E) (CompactlySupportedSection E) where
  smul_comm c f g := ext fun γ ↦ (convFun_smul_right c f g γ).symm

noncomputable instance instIsScalarTower :
    IsScalarTower ℂ (CompactlySupportedSection E) (CompactlySupportedSection E) where
  smul_assoc c f g := ext fun γ ↦ convFun_smul_left c f g γ

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma convFun_eq_sum_range_of_eq {f g : CompactlySupportedSection E}
    {γ : Quiver.Total G} {x : G} (hx : γ.right = x)
    (F : Finset (RangeFiber G x)) (hF : rangeSupportFinset f x ⊆ F) :
    convFun f g γ = ∑ α ∈ F, convRangeTerm f g γ ⟨α.val, α.property.trans hx.symm⟩ := by
  subst hx
  exact convFun_eq_sum_range_of_subset hF

noncomputable instance instStarRing :
    StarRing (CompactlySupportedSection E) where
  star_add := star_add
  star_mul f g := ext fun ⟨x, y, p⟩ ↦ by
    classical
    simp only [star_apply, mul_apply]
    let e := sourceFiberEquivRangeFiber x
    have hsupp_star :
        sourceSupportFinset (star f) x =
          (rangeSupportFinset f x).map e.symm.toEmbedding := by
      ext η
      rw [Finset.mem_map]
      simp only [sourceSupportFinset, rangeSupportFinset, Finset.mem_preimage,
        Set.Finite.mem_toFinset, Set.mem_inter_iff, e]
      constructor
      · rintro ⟨hη_supp, hη_l⟩
        have hη_r : (ginv η.val).right = x := by simpa using hη_l
        refine ⟨⟨ginv η.val, hη_r⟩, ⟨?_, hη_r⟩, Subtype.ext (ginv_ginv η.val)⟩
        dsimp only
        rw [sectionSupport_star_eq] at hη_supp
        obtain ⟨α, hα_supp, hα_eq⟩ := hη_supp
        have : ginv η.val = α := by rw [← hα_eq, ginv_ginv]
        rw [this]
        exact hα_supp
      · rintro ⟨α, ⟨hα_supp, _⟩, rfl⟩
        refine ⟨?_, by simpa using α.property⟩
        rw [sectionSupport_star_eq]
        exact ⟨α.val, hα_supp, rfl⟩
    rw [convFun_eq_sum_range_of_eq (ginv_right ⟨x, y, p⟩) (rangeSupportFinset f x)
        (Finset.Subset.refl _),
      fiberStar_sum, fiberCast_sum,
      convFun_eq_sum_of_subset (F := sourceSupportFinset (star f) x) (Finset.Subset.refl _),
      hsupp_star, Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp [convRangeTerm, convTerm, star_apply]
    have hf_arg : ginv (e.symm α).val = α.val := ginv_ginv α.val
    have hg_arg :
        ginv (gmul ⟨x, y, p⟩ (ginv (e.symm α).val) (by rw [ginv_right]; exact
            (e.symm α).property.symm)) =
        gmul (ginv α.val) (ginv ⟨x, y, p⟩)
          (by rw [ginv_left]; exact α.property.trans (ginv_right ⟨x, y, p⟩).symm) :=
      (ginv_gmul ⟨x, y, p⟩ (ginv (e.symm α).val) _).trans
        (gmul_congr (congrArg ginv (ginv_ginv α.val)) rfl _ _)
    have hf_congr : LineFiber.fiberCast hf_arg (f (ginv (e.symm α).val)) = f α.val :=
      section_congr_apply f hf_arg
    have hg_congr :
        LineFiber.fiberCast hg_arg
          (g (ginv (gmul ⟨x, y, p⟩ (ginv (e.symm α).val)
            (by rw [ginv_right]; exact (e.symm α).property.symm)))) =
        g (gmul (ginv α.val) (ginv ⟨x, y, p⟩)
          (by rw [ginv_left]; exact α.property.trans (ginv_right ⟨x, y, p⟩).symm)) :=
      section_congr_apply g hg_arg
    let α₂ := ginv (e.symm α).val
    let β₂ := ginv (gmul ⟨x, y, p⟩ (ginv (e.symm α).val)
      (by rw [ginv_right]; exact (e.symm α).property.symm))
    rw [← hf_congr, ← hg_congr]
    induction f α₂ using LineFiber.ind with
    | h z₁ σ₁ =>
      induction g β₂ using LineFiber.ind with
      | h z₂ σ₂ =>
        simp only [LineFiber.fiberCast_mk, LineFiber.fiberMul_mk, LineFiber.fiberStar_mk]
        congr 1
        · rw [star_mul]
        · apply Subtype.ext
          exact E.inv_mul σ₁.val σ₂.val (by rw [σ₁.property, σ₂.property]; simp [α₂, β₂])

end AlgebraInstances

end CompactlySupportedSection

end Convolution

end CStarAlgebra.EtaleGroupoid
