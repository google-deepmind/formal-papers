/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.ConvolutionProduct

/-!
# Renault $I$-Norm on $C_c(\Sigma; G)$

For a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module defines
the Renault $I$-norm
`\|f\|_I = \max\{\sup_{x \in G^{(0)}} \sum_{\gamma \in G_x} \|f(\gamma)\|,
  \sup_{x \in G^{(0)}} \sum_{\gamma \in G^x} \|f(\gamma)\|\}`
on `CompactlySupportedSection E` (`C_c(Σ; G)`) and establishes its core algebraic and norm
inequalities:

* `\|f\|_\infty \le \|f\|_I` (`supNorm_le_iNorm`)
* `\|f^*\|_I = \|f\|_I` (`iNorm_star`)
* `\|f * g\|_I \le \|f\|_I \|g\|_I` (`iNorm_mul_le`)

## Main declarations

* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.sourceL1Norm`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.rangeL1Norm`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.iNorm`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.supNorm_le_iNorm`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.iNorm_star`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.iNorm_mul_le`

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology
open CategoryTheory

namespace CStarAlgebra.EtaleGroupoid

section INorm

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] {E : Twist G}

namespace CompactlySupportedSection

/-- Source-fiber $\ell^1$-norm `\sum_{\eta \in G_x} \|f(\eta)\|`. -/
noncomputable def sourceL1Norm (f : CompactlySupportedSection E) (x : G) : ℝ :=
  ∑ η ∈ sourceSupportFinset f x, ‖f η.val‖

/-- Definitional formula for `sourceL1Norm`. -/
theorem sourceL1Norm_def (f : CompactlySupportedSection E) (x : G) :
    sourceL1Norm f x = ∑ η ∈ sourceSupportFinset f x, ‖f η.val‖ := rfl

/-- Range-fiber $\ell^1$-norm `\sum_{\alpha \in G^x} \|f(\alpha)\|`. -/
noncomputable def rangeL1Norm (f : CompactlySupportedSection E) (x : G) : ℝ :=
  ∑ α ∈ rangeSupportFinset f x, ‖f α.val‖

/-- Definitional formula for `rangeL1Norm`. -/
theorem rangeL1Norm_def (f : CompactlySupportedSection E) (x : G) :
    rangeL1Norm f x = ∑ α ∈ rangeSupportFinset f x, ‖f α.val‖ := rfl

@[simp] theorem sourceL1Norm_zero (x : G) :
    sourceL1Norm (0 : CompactlySupportedSection E) x = 0 := by
  simp [sourceL1Norm]

@[simp] theorem rangeL1Norm_zero (x : G) :
    rangeL1Norm (0 : CompactlySupportedSection E) x = 0 := by
  simp [rangeL1Norm]

theorem sourceL1Norm_nonneg (f : CompactlySupportedSection E) (x : G) :
    0 ≤ sourceL1Norm f x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem rangeL1Norm_nonneg (f : CompactlySupportedSection E) (x : G) :
    0 ≤ rangeL1Norm f x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem sourceL1Norm_eq_sum_of_subset (f : CompactlySupportedSection E) (x : G)
    {F : Finset (SourceFiber G x)} (hF : sourceSupportFinset f x ⊆ F) :
    sourceL1Norm f x = ∑ η ∈ F, ‖f η.val‖ := by
  refine Finset.sum_subset hF fun η _ hηF ↦ ?_
  have hf0 : f η.val = 0 := by
    by_contra hne
    exact hηF (mem_sourceSupportFinset_of_apply_ne_zero hne)
  rw [hf0, norm_zero]

theorem rangeL1Norm_eq_sum_of_subset (f : CompactlySupportedSection E) (x : G)
    {F : Finset (RangeFiber G x)} (hF : rangeSupportFinset f x ⊆ F) :
    rangeL1Norm f x = ∑ α ∈ F, ‖f α.val‖ := by
  refine Finset.sum_subset hF fun α _ hαF ↦ ?_
  have hf0 : f α.val = 0 := by
    by_contra hne
    exact hαF (mem_rangeSupportFinset_of_apply_ne_zero hne)
  rw [hf0, norm_zero]

theorem bddAbove_range_sourceL1Norm (f : CompactlySupportedSection E) :
    BddAbove (Set.range (sourceL1Norm f)) := by
  obtain ⟨N, _, hN⟩ := exists_ncard_inter_fiber_le f.hasCompactSupport_toFun
  refine ⟨(N : ℝ) * f.supNorm, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hcard : (sourceSupportFinset f x).card ≤ N := by
    have hfin := IsCompact.finite_inter_sourceFiber f.hasCompactSupport_toFun x
    have : Finite ↑(sectionSupport E f.toFun ∩ sourceFiber G x) := hfin.to_subtype
    let incl : sourceSupportFinset f x → ↑(sectionSupport E f.toFun ∩ sourceFiber G x) :=
      fun η ↦ ⟨η.val.val, ⟨mem_sourceSupportFinset_iff.mp η.property, η.val.property⟩⟩
    have hinj : Function.Injective incl := fun η₁ η₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) h))
    have hle := Nat.card_le_card_of_injective incl hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
    rw [Nat.card_coe_set_eq] at hle
    exact hle.trans (hN x).2.1
  calc sourceL1Norm f x
      ≤ ∑ _ ∈ sourceSupportFinset f x, f.supNorm :=
        Finset.sum_le_sum fun η _ ↦ norm_apply_le_supNorm f η.val
    _ = ((sourceSupportFinset f x).card : ℝ) * f.supNorm := by simp
    _ ≤ (N : ℝ) * f.supNorm :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (supNorm_nonneg f)

theorem bddAbove_range_rangeL1Norm (f : CompactlySupportedSection E) :
    BddAbove (Set.range (rangeL1Norm f)) := by
  obtain ⟨N, _, hN⟩ := exists_ncard_inter_fiber_le f.hasCompactSupport_toFun
  refine ⟨(N : ℝ) * f.supNorm, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hcard : (rangeSupportFinset f x).card ≤ N := by
    have hfin := IsCompact.finite_inter_rangeFiber f.hasCompactSupport_toFun x
    have : Finite ↑(sectionSupport E f.toFun ∩ rangeFiber G x) := hfin.to_subtype
    let incl : rangeSupportFinset f x → ↑(sectionSupport E f.toFun ∩ rangeFiber G x) :=
      fun α ↦ ⟨α.val.val, ⟨mem_rangeSupportFinset_iff.mp α.property, α.val.property⟩⟩
    have hinj : Function.Injective incl := fun α₁ α₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) h))
    have hle := Nat.card_le_card_of_injective incl hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
    rw [Nat.card_coe_set_eq] at hle
    exact hle.trans (hN x).2.2.2
  calc rangeL1Norm f x
      ≤ ∑ _ ∈ rangeSupportFinset f x, f.supNorm :=
        Finset.sum_le_sum fun α _ ↦ norm_apply_le_supNorm f α.val
    _ = ((rangeSupportFinset f x).card : ℝ) * f.supNorm := by simp
    _ ≤ (N : ℝ) * f.supNorm :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (supNorm_nonneg f)

/-- The Renault $I$-norm
`\|f\|_I = \max\{\sup_{x \in G^{(0)}} \sum_{\gamma \in G_x} \|f(\gamma)\|,
  \sup_{x \in G^{(0)}} \sum_{\gamma \in G^x} \|f(\gamma)\|\}`. -/
noncomputable def iNorm (f : CompactlySupportedSection E) : ℝ :=
  max (⨆ x : G, sourceL1Norm f x) (⨆ x : G, rangeL1Norm f x)

/-- Definitional formula for `iNorm`. -/
theorem iNorm_def (f : CompactlySupportedSection E) :
    f.iNorm = max (⨆ x : G, sourceL1Norm f x) (⨆ x : G, rangeL1Norm f x) := rfl

@[simp] theorem iNorm_zero : (0 : CompactlySupportedSection E).iNorm = 0 := by
  simp [iNorm]

theorem sourceL1Norm_le_iNorm (f : CompactlySupportedSection E) (x : G) :
    sourceL1Norm f x ≤ f.iNorm :=
  (le_ciSup (bddAbove_range_sourceL1Norm f) x).trans (le_max_left _ _)

theorem rangeL1Norm_le_iNorm (f : CompactlySupportedSection E) (x : G) :
    rangeL1Norm f x ≤ f.iNorm :=
  (le_ciSup (bddAbove_range_rangeL1Norm f) x).trans (le_max_right _ _)

theorem iNorm_nonneg (f : CompactlySupportedSection E) : 0 ≤ f.iNorm := by
  by_cases hG : Nonempty G
  · obtain ⟨x⟩ := hG
    exact (sourceL1Norm_nonneg f x).trans (sourceL1Norm_le_iNorm f x)
  · simp [iNorm, not_nonempty_iff.mp hG]

theorem norm_apply_le_sourceL1Norm (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    ‖f γ‖ ≤ sourceL1Norm f γ.left := by
  by_cases h0 : f γ = 0
  · rw [h0, norm_zero]
    exact sourceL1Norm_nonneg f γ.left
  · let η : SourceFiber G γ.left := ⟨γ, rfl⟩
    exact Finset.single_le_sum (f := fun ξ : SourceFiber G γ.left ↦ ‖f ξ.val‖)
      (fun _ _ ↦ norm_nonneg _) (mem_sourceSupportFinset_of_apply_ne_zero (η := η) h0)

theorem supNorm_le_iNorm (f : CompactlySupportedSection E) : f.supNorm ≤ f.iNorm :=
  supNorm_le_of_forall_apply_le (iNorm_nonneg f) fun γ ↦
    (norm_apply_le_sourceL1Norm f γ).trans (sourceL1Norm_le_iNorm f γ.left)

theorem sourceL1Norm_star (f : CompactlySupportedSection E) (x : G) :
    sourceL1Norm (star f) x = rangeL1Norm f x := by
  classical
  let e := sourceFiberEquivRangeFiber x
  have hsupp :
      sourceSupportFinset (star f) x = (rangeSupportFinset f x).map e.symm.toEmbedding := by
    ext η
    rw [Finset.mem_map, mem_sourceSupportFinset_iff]
    simp only [mem_rangeSupportFinset_iff, e]
    constructor
    · intro hη_supp
      have hη_l : (ginv η.val).right = x := by rw [ginv_right]; exact η.property
      refine ⟨⟨ginv η.val, hη_l⟩, ?_, Subtype.ext (ginv_ginv η.val)⟩
      rw [sectionSupport_star_eq] at hη_supp
      obtain ⟨α, hα_supp, hα_eq⟩ := hη_supp
      have : ginv η.val = α := by rw [← hα_eq, ginv_ginv]
      exact this.symm ▸ hα_supp
    · rintro ⟨α, hα_supp, rfl⟩
      rw [sectionSupport_star_eq]
      exact ⟨α.val, hα_supp, rfl⟩
  rw [sourceL1Norm, hsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change ‖(star f) (ginv α.val)‖ = ‖f α.val‖
  rw [norm_star_apply, ginv_ginv]

theorem rangeL1Norm_star (f : CompactlySupportedSection E) (x : G) :
    rangeL1Norm (star f) x = sourceL1Norm f x := by
  have h := sourceL1Norm_star (star f) x
  rw [star_star] at h
  exact h.symm

@[simp] theorem iNorm_star (f : CompactlySupportedSection E) : (star f).iNorm = f.iNorm := by
  simp only [iNorm, sourceL1Norm_star, rangeL1Norm_star, max_comm]

private lemma sourceL1Norm_mul_le [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (f g : CompactlySupportedSection E) (x : G) :
    sourceL1Norm (f * g) x ≤ f.iNorm * g.iNorm := by
  classical
  let term : SourceFiber G x → SourceFiber G x → ℝ := fun γ η ↦
    ‖f (gmul γ.val (ginv η.val) (by simp [γ.property, η.property]))‖ * ‖g η.val‖
  have hpoint : ∀ γ : SourceFiber G x,
      ‖(f * g) γ.val‖ ≤ ∑ η ∈ sourceSupportFinset g x, term γ η := by
    rintro ⟨γ', hγx⟩
    subst hγx
    rw [mul_apply, convFun_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
    rw [convTerm_def]
    dsimp [term]
    rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul]
  calc sourceL1Norm (f * g) x
      ≤ ∑ γ ∈ sourceSupportFinset (f * g) x, ∑ η ∈ sourceSupportFinset g x, term γ η :=
        Finset.sum_le_sum fun γ _ ↦ hpoint γ
    _ = ∑ η ∈ sourceSupportFinset g x, ∑ γ ∈ sourceSupportFinset (f * g) x, term γ η :=
        Finset.sum_comm
    _ ≤ ∑ η ∈ sourceSupportFinset g x, ‖g η.val‖ * f.iNorm := by
        refine Finset.sum_le_sum fun η _ ↦ ?_
        let φ : SourceFiber G x → SourceFiber G η.val.right := fun γ ↦
          ⟨gmul γ.val (ginv η.val) (by simp [γ.property, η.property]), by simp⟩
        have hφ_inj : Function.Injective φ := fun γ₁ γ₂ h ↦ by
          have h1 := LineFiber.gmul_ginv_gmul_right (γ₁.property.trans η.property.symm)
          have h2 := LineFiber.gmul_ginv_gmul_right (γ₂.property.trans η.property.symm)
          have hmul := congrArg (fun a : SourceFiber G η.val.right ↦ gmul a.val η.val a.property) h
          dsimp [φ] at hmul
          exact Subtype.ext (h1.symm.trans (hmul.trans h2))
        let F := sourceSupportFinset f η.val.right ∪
          (sourceSupportFinset (f * g) x).map ⟨φ, hφ_inj⟩
        have hinner : ∑ γ ∈ sourceSupportFinset (f * g) x, ‖f (φ γ).val‖ ≤ f.iNorm := by
          calc ∑ γ ∈ sourceSupportFinset (f * g) x, ‖f (φ γ).val‖
              = ∑ α ∈ (sourceSupportFinset (f * g) x).map ⟨φ, hφ_inj⟩, ‖f α.val‖ := by
                rw [Finset.sum_map]
                rfl
            _ ≤ ∑ α ∈ F, ‖f α.val‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                  fun _ _ _ ↦ norm_nonneg _
            _ = sourceL1Norm f η.val.right :=
                (sourceL1Norm_eq_sum_of_subset f η.val.right Finset.subset_union_left).symm
            _ ≤ f.iNorm := sourceL1Norm_le_iNorm f η.val.right
        calc ∑ γ ∈ sourceSupportFinset (f * g) x, term γ η
            = (∑ γ ∈ sourceSupportFinset (f * g) x, ‖f (φ γ).val‖) * ‖g η.val‖ := by
              simp only [term, φ, Finset.sum_mul]
          _ ≤ f.iNorm * ‖g η.val‖ :=
              mul_le_mul_of_nonneg_right hinner (norm_nonneg _)
          _ = ‖g η.val‖ * f.iNorm := mul_comm _ _
    _ = sourceL1Norm g x * f.iNorm := by
        simp only [sourceL1Norm, Finset.sum_mul]
    _ ≤ g.iNorm * f.iNorm :=
        mul_le_mul_of_nonneg_right (sourceL1Norm_le_iNorm g x) (iNorm_nonneg f)
    _ = f.iNorm * g.iNorm := mul_comm _ _

private lemma rangeL1Norm_mul_le [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (f g : CompactlySupportedSection E) (x : G) :
    rangeL1Norm (f * g) x ≤ f.iNorm * g.iNorm := by
  classical
  let term : RangeFiber G x → RangeFiber G x → ℝ := fun γ α ↦
    ‖f α.val‖ * ‖g (gmul (ginv α.val) γ.val (by simp [α.property, γ.property]))‖
  have hpoint : ∀ γ : RangeFiber G x,
      ‖(f * g) γ.val‖ ≤ ∑ α ∈ rangeSupportFinset f x, term γ α := by
    rintro ⟨γ', hγx⟩
    subst hγx
    rw [mul_apply, convFun_eq_sum_range_of_subset (Finset.Subset.refl _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [convRangeTerm_def]
    dsimp [term]
    rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul]
  calc rangeL1Norm (f * g) x
      ≤ ∑ γ ∈ rangeSupportFinset (f * g) x, ∑ α ∈ rangeSupportFinset f x, term γ α :=
        Finset.sum_le_sum fun γ _ ↦ hpoint γ
    _ = ∑ α ∈ rangeSupportFinset f x, ∑ γ ∈ rangeSupportFinset (f * g) x, term γ α :=
        Finset.sum_comm
    _ ≤ ∑ α ∈ rangeSupportFinset f x, ‖f α.val‖ * g.iNorm := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        let ψ : RangeFiber G x → RangeFiber G α.val.left := fun γ ↦
          ⟨gmul (ginv α.val) γ.val (by simp [α.property, γ.property]), by simp⟩
        have hψ_inj : Function.Injective ψ := fun γ₁ γ₂ h ↦ by
          have h1 := gmul_gmul_ginv_left (α.property.trans γ₁.property.symm)
          have h2 := gmul_gmul_ginv_left (α.property.trans γ₂.property.symm)
          have hmul := congrArg (fun a : RangeFiber G α.val.left ↦ gmul α.val a.val
              (by simp [a.property])) h
          dsimp [ψ] at hmul
          exact Subtype.ext (h1.symm.trans (hmul.trans h2))
        let F := rangeSupportFinset g α.val.left ∪
          (rangeSupportFinset (f * g) x).map ⟨ψ, hψ_inj⟩
        have hinner : ∑ γ ∈ rangeSupportFinset (f * g) x, ‖g (ψ γ).val‖ ≤ g.iNorm := by
          calc ∑ γ ∈ rangeSupportFinset (f * g) x, ‖g (ψ γ).val‖
              = ∑ β ∈ (rangeSupportFinset (f * g) x).map ⟨ψ, hψ_inj⟩, ‖g β.val‖ := by
                rw [Finset.sum_map]
                rfl
            _ ≤ ∑ β ∈ F, ‖g β.val‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                  fun _ _ _ ↦ norm_nonneg _
            _ = rangeL1Norm g α.val.left :=
                (rangeL1Norm_eq_sum_of_subset g α.val.left Finset.subset_union_left).symm
            _ ≤ g.iNorm := rangeL1Norm_le_iNorm g α.val.left
        calc ∑ γ ∈ rangeSupportFinset (f * g) x, term γ α
            = ‖f α.val‖ * ∑ γ ∈ rangeSupportFinset (f * g) x, ‖g (ψ γ).val‖ := by
              simp only [term, ψ, Finset.mul_sum]
          _ ≤ ‖f α.val‖ * g.iNorm :=
              mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
    _ = rangeL1Norm f x * g.iNorm := by
        simp only [rangeL1Norm, Finset.sum_mul]
    _ ≤ f.iNorm * g.iNorm :=
        mul_le_mul_of_nonneg_right (rangeL1Norm_le_iNorm f x) (iNorm_nonneg g)

theorem iNorm_mul_le [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (f g : CompactlySupportedSection E) :
    (f * g).iNorm ≤ f.iNorm * g.iNorm := by
  refine max_le ?_ ?_
  · by_cases hG : Nonempty G
    · exact ciSup_le (sourceL1Norm_mul_le f g)
    · simp [not_nonempty_iff.mp hG, mul_nonneg (iNorm_nonneg f) (iNorm_nonneg g)]
  · by_cases hG : Nonempty G
    · exact ciSup_le (rangeL1Norm_mul_le f g)
    · simp [not_nonempty_iff.mp hG, mul_nonneg (iNorm_nonneg f) (iNorm_nonneg g)]

end CompactlySupportedSection

end INorm

end CStarAlgebra.EtaleGroupoid
