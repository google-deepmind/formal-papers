module

public import PaperLib.Combinatorics.EuclideanRamsey.Basic

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Euclidean Gallai–Ramsey Arrows and the Canonical Ramsey Property

Foundational pseudometric and Euclidean-space infrastructure for canonical (Gallai–Ramsey)
Euclidean Ramsey theory built on `Set.AreCongruent`, `Set.EuclideanArrow`, and
`Set.IsEuclideanRamsey` (`PaperLib.Combinatorics.EuclideanRamsey.Basic`).

## Main declarations

- `Set.HasMonochromaticCopy`: monochromatic congruent copy of a target set `K` in `S`.
- `Set.HasRainbowCopy`: injectively colored (rainbow) congruent copy of `K` in `S`.
- `Set.EuclideanGallaiArrow`: Euclidean Gallai–Ramsey arrow $S \xrightarrow{r} (K_1,
  K_2)_{\mathrm{Gallai}}$, with functoriality, scaling, dimension monotonicity, and pigeonhole
  reduction to `Set.EuclideanArrow`.
- `Set.HasCanonicalRamseyProperty`: configurations admitting a uniform dimension `n₀` for
  diagonal Gallai–Ramsey arrows at all `r ≥ 1`, with closure, boundary evaluations, and
  bounded-color dimension stabilization from `Set.IsEuclideanRamsey`.

## References

* Gennian Ge, Yang Shu, Zixiang Xu, *All rectangles exhibit canonical Ramsey property*,
  arXiv:2508.02465 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Set

/-! ### 1. Monochromatic and Rainbow Congruent Copies -/

section Copies

variable {E F G α : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- A colored subset `S : Set E` (with coloring `χ : S → α`) admits a **monochromatic copy** of
`K : Set F` if there exist a color `c : α` and a subset `K' ⊆ S` congruent to `K` on which `χ`
is constant with value `c`. -/
def HasMonochromaticCopy (K : Set F) (S : Set E) (χ : S → α) : Prop :=
  ∃ (c : α) (K' : Set E) (hsub : K' ⊆ S),
    K.AreCongruent K' ∧ ∀ x (hx : x ∈ K'), χ ⟨x, hsub hx⟩ = c

/-- Definitional equality for `Set.HasMonochromaticCopy`. -/
theorem hasMonochromaticCopy_def (K : Set F) (S : Set E) (χ : S → α) :
    HasMonochromaticCopy K S χ =
      (∃ (c : α) (K' : Set E) (hsub : K' ⊆ S),
        K.AreCongruent K' ∧ ∀ x (hx : x ∈ K'), χ ⟨x, hsub hx⟩ = c) := by
  unfold HasMonochromaticCopy; rfl

/-- Equivalence characterization of `Set.HasMonochromaticCopy`. -/
@[grind =]
theorem hasMonochromaticCopy_iff {K : Set F} {S : Set E} {χ : S → α} :
    HasMonochromaticCopy K S χ ↔
      ∃ (c : α) (K' : Set E) (hsub : K' ⊆ S),
        K.AreCongruent K' ∧ ∀ x (hx : x ∈ K'), χ ⟨x, hsub hx⟩ = c := by
  unfold HasMonochromaticCopy; rfl

private lemma congruent_restrict_subset {K₁ K₂ : Set F} (hsub : K₁ ⊆ K₂)
    {K' : Set E} {e : K₂ ≃ K'}
    (he : Congruent (fun x : K₂ ↦ (x : F)) (fun x : K₂ ↦ (e x : E))) :
    ∃ K₁' : Set E, K₁' ⊆ K' ∧ K₁.AreCongruent K₁' := by
  let g : K₁ → E := fun x ↦ (e ⟨x.val, hsub x.property⟩ : E)
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext hab)))
  let K₁' : Set E := Set.range g
  have hK₁sub : K₁' ⊆ K' := by rintro _ ⟨x, rfl⟩; exact (e ⟨x.val, hsub x.property⟩).property
  refine ⟨K₁', hK₁sub, Equiv.ofInjective g hg_inj, fun x₁ x₂ ↦ ?_⟩
  exact he ⟨x₁.val, hsub x₁.property⟩ ⟨x₂.val, hsub x₂.property⟩

/-- Downward monotonicity of `Set.HasMonochromaticCopy` in the target configuration `K`. -/
theorem HasMonochromaticCopy.mono_target {K₁ K₂ : Set F} {S : Set E} {χ : S → α}
    (hsub : K₁ ⊆ K₂) (h : HasMonochromaticCopy K₂ S χ) : HasMonochromaticCopy K₁ S χ := by
  obtain ⟨c, K', hKsub, ⟨e, he⟩, hmono⟩ := hasMonochromaticCopy_iff.mp h
  obtain ⟨K₁', hK₁sub, hcong⟩ := congruent_restrict_subset hsub he
  exact hasMonochromaticCopy_iff.mpr
    ⟨c, K₁', hK₁sub.trans hKsub, hcong, fun x hx ↦ hmono x (hK₁sub hx)⟩

/-- Congruence invariance of `Set.HasMonochromaticCopy` in the target configuration `K`. -/
theorem HasMonochromaticCopy.of_areCongruent_target {K₁ : Set F} {K₂ : Set G} {S : Set E}
    {χ : S → α} (hK : K₁.AreCongruent K₂) (h : HasMonochromaticCopy K₁ S χ) :
    HasMonochromaticCopy K₂ S χ := by
  obtain ⟨c, K', hsub, hcong, hmono⟩ := hasMonochromaticCopy_iff.mp h
  exact hasMonochromaticCopy_iff.mpr ⟨c, K', hsub, hK.symm.trans hcong, hmono⟩

/-- A colored subset `S : Set E` (with coloring `χ : S → α`) admits a **rainbow copy** of
`K : Set F` if there exists a subset `K' ⊆ S` congruent to `K` on which `χ` is injective. -/
def HasRainbowCopy (K : Set F) (S : Set E) (χ : S → α) : Prop :=
  ∃ (K' : Set E) (hsub : K' ⊆ S),
    K.AreCongruent K' ∧ Function.Injective (fun x : K' ↦ χ ⟨x.val, hsub x.property⟩)

/-- Definitional equality for `Set.HasRainbowCopy`. -/
theorem hasRainbowCopy_def (K : Set F) (S : Set E) (χ : S → α) :
    HasRainbowCopy K S χ =
      (∃ (K' : Set E) (hsub : K' ⊆ S),
        K.AreCongruent K' ∧ Function.Injective (fun x : K' ↦ χ ⟨x.val, hsub x.property⟩)) := by
  unfold HasRainbowCopy; rfl

/-- Equivalence characterization of `Set.HasRainbowCopy`. -/
@[grind =]
theorem hasRainbowCopy_iff {K : Set F} {S : Set E} {χ : S → α} :
    HasRainbowCopy K S χ ↔
      ∃ (K' : Set E) (hsub : K' ⊆ S),
        K.AreCongruent K' ∧ Function.Injective (fun x : K' ↦ χ ⟨x.val, hsub x.property⟩) := by
  unfold HasRainbowCopy; rfl

/-- Downward monotonicity of `Set.HasRainbowCopy` in the target configuration `K`. -/
theorem HasRainbowCopy.mono_target {K₁ K₂ : Set F} {S : Set E} {χ : S → α}
    (hsub : K₁ ⊆ K₂) (h : HasRainbowCopy K₂ S χ) : HasRainbowCopy K₁ S χ := by
  obtain ⟨K', hKsub, ⟨e, he⟩, hinj⟩ := hasRainbowCopy_iff.mp h
  obtain ⟨K₁', hK₁sub, hcong⟩ := congruent_restrict_subset hsub he
  refine hasRainbowCopy_iff.mpr ⟨K₁', hK₁sub.trans hKsub, hcong, fun a b hab ↦ ?_⟩
  have heq : (⟨a.val, hK₁sub a.property⟩ : K') = ⟨b.val, hK₁sub b.property⟩ :=
    hinj (a₁ := ⟨a.val, hK₁sub a.property⟩) (a₂ := ⟨b.val, hK₁sub b.property⟩) hab
  exact Subtype.ext (congrArg (fun z : K' ↦ (z : E)) heq)

/-- Congruence invariance of `Set.HasRainbowCopy` in the target configuration `K`. -/
theorem HasRainbowCopy.of_areCongruent_target {K₁ : Set F} {K₂ : Set G} {S : Set E}
    {χ : S → α} (hK : K₁.AreCongruent K₂) (h : HasRainbowCopy K₁ S χ) :
    HasRainbowCopy K₂ S χ := by
  obtain ⟨K', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp h
  exact hasRainbowCopy_iff.mpr ⟨K', hsub, hK.symm.trans hcong, hinj⟩

end Copies

/-! ### 2. Euclidean Gallai–Ramsey Arrows -/

section GallaiArrows

variable {E F₁ F₂ G H : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F₁]
  [PseudoMetricSpace F₂] [PseudoMetricSpace G] [PseudoMetricSpace H]

/-- `S.EuclideanGallaiArrow r K₁ K₂` holds when every `r`-coloring of `S` yields either a
monochromatic congruent copy of `K₁` or a rainbow congruent copy of `K₂` inside `S`. -/
def EuclideanGallaiArrow (S : Set E) (r : ℕ) (K₁ : Set F₁) (K₂ : Set F₂) : Prop :=
  ∀ χ : S → Fin r, HasMonochromaticCopy K₁ S χ ∨ HasRainbowCopy K₂ S χ

/-- Definitional unfolding of `Set.EuclideanGallaiArrow`. -/
theorem euclideanGallaiArrow_def (S : Set E) (r : ℕ) (K₁ : Set F₁) (K₂ : Set F₂) :
    S.EuclideanGallaiArrow r K₁ K₂ =
      (∀ χ : S → Fin r, HasMonochromaticCopy K₁ S χ ∨ HasRainbowCopy K₂ S χ) := by
  unfold EuclideanGallaiArrow; rfl

/-- Equivalence characterization of `Set.EuclideanGallaiArrow`. -/
@[grind =]
theorem euclideanGallaiArrow_iff {S : Set E} {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂} :
    S.EuclideanGallaiArrow r K₁ K₂ ↔
      ∀ χ : S → Fin r, HasMonochromaticCopy K₁ S χ ∨ HasRainbowCopy K₂ S χ := by
  unfold EuclideanGallaiArrow; rfl

/-- Characterization of `EuclideanGallaiArrow` on `Set.univ` via ambient colorings `E → Fin r`
(valid for all `r : ℕ`). -/
theorem euclideanGallaiArrow_univ_iff {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂} :
    (Set.univ : Set E).EuclideanGallaiArrow r K₁ K₂ ↔
      ∀ χ : E → Fin r,
        (∃ (c : Fin r) (K₁' : Set E), K₁.AreCongruent K₁' ∧ ∀ x ∈ K₁', χ x = c) ∨
        (∃ (K₂' : Set E), K₂.AreCongruent K₂' ∧ Set.InjOn χ K₂') := by
  rw [euclideanGallaiArrow_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rcases h (fun x ↦ χ x.val) with hmono | hrain
    · obtain ⟨c, K₁', _, hcong, hcol⟩ := hasMonochromaticCopy_iff.mp hmono
      exact Or.inl ⟨c, K₁', hcong, fun x hx ↦ hcol x hx⟩
    · obtain ⟨K₂', _, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
      refine Or.inr ⟨K₂', hcong, fun x hx y hy heq ↦ ?_⟩
      exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq)
  · rcases h (fun x ↦ χ ⟨x, Set.mem_univ x⟩) with ⟨c, K₁', hcong, hcol⟩ | ⟨K₂', hcong, hinj⟩
    · exact Or.inl (hasMonochromaticCopy_iff.mpr
        ⟨c, K₁', Set.subset_univ K₁', hcong, fun x hx ↦ hcol x hx⟩)
    · refine Or.inr (hasRainbowCopy_iff.mpr
        ⟨K₂', Set.subset_univ K₂', hcong, fun x y heq ↦ ?_⟩)
      exact Subtype.ext (hinj x.property y.property heq)

/-- For positive `r`, `S.EuclideanGallaiArrow r K₁ K₂` holds iff every ambient `r`-coloring
yields a monochromatic copy of `K₁` or a rainbow copy of `K₂` inside `S`. -/
theorem euclideanGallaiArrow_iff_ambient {S : Set E} {r : ℕ} (hr : 0 < r)
    {K₁ : Set F₁} {K₂ : Set F₂} :
    S.EuclideanGallaiArrow r K₁ K₂ ↔
      ∀ χ : E → Fin r,
        (∃ (c : Fin r) (K₁' : Set E), K₁' ⊆ S ∧ K₁.AreCongruent K₁' ∧ ∀ x ∈ K₁', χ x = c) ∨
        (∃ (K₂' : Set E), K₂' ⊆ S ∧ K₂.AreCongruent K₂' ∧ Set.InjOn χ K₂') := by
  classical
  rw [euclideanGallaiArrow_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rcases h (fun x ↦ χ x.val) with hmono | hrain
    · obtain ⟨c, K₁', hsub, hcong, hcol⟩ := hasMonochromaticCopy_iff.mp hmono
      exact Or.inl ⟨c, K₁', hsub, hcong, fun x hx ↦ hcol x hx⟩
    · obtain ⟨K₂', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
      refine Or.inr ⟨K₂', hsub, hcong, fun x hx y hy heq ↦ ?_⟩
      exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq)
  · let c₀ : Fin r := ⟨0, hr⟩
    rcases h (fun x ↦ if hx : x ∈ S then χ ⟨x, hx⟩ else c₀) with
      ⟨c, K₁', hsub, hcong, hcol⟩ | ⟨K₂', hsub, hcong, hinj⟩
    · refine Or.inl (hasMonochromaticCopy_iff.mpr ⟨c, K₁', hsub, hcong, fun x hx ↦ ?_⟩)
      simpa [hsub hx] using hcol x hx
    · refine Or.inr (hasRainbowCopy_iff.mpr ⟨K₂', hsub, hcong, fun x y heq ↦ ?_⟩)
      apply Subtype.ext
      apply hinj x.property y.property
      simpa [hsub x.property, hsub y.property] using heq

/-- Any ordinary monochromatic arrow `S.EuclideanArrow r K₁` implies the Gallai–Ramsey arrow
`S.EuclideanGallaiArrow r K₁ K₂`. -/
theorem EuclideanArrow.euclideanGallaiArrow_left {S : Set E} {r : ℕ}
    {K₁ : Set F₁} {K₂ : Set F₂} (h : S.EuclideanArrow r K₁) :
    S.EuclideanGallaiArrow r K₁ K₂ := fun χ ↦
  Or.inl (hasMonochromaticCopy_iff.mpr (euclideanArrow_iff.mp h χ))

/-- Upward monotonicity of `EuclideanGallaiArrow` in the host set `S`. -/
theorem EuclideanGallaiArrow.mono_left {S₁ S₂ : Set E} {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂}
    (hsub : S₁ ⊆ S₂) (h : S₁.EuclideanGallaiArrow r K₁ K₂) : S₂.EuclideanGallaiArrow r K₁ K₂ := by
  intro χ
  rcases h (fun x ↦ χ ⟨x.val, hsub x.property⟩) with hmono | hrain
  · obtain ⟨c, K₁', hKsub, hcong, hcol⟩ := hasMonochromaticCopy_iff.mp hmono
    exact Or.inl (hasMonochromaticCopy_iff.mpr
      ⟨c, K₁', hKsub.trans hsub, hcong, fun x hx ↦ hcol x hx⟩)
  · obtain ⟨K₂', hKsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
    exact Or.inr (hasRainbowCopy_iff.mpr ⟨K₂', hKsub.trans hsub, hcong, hinj⟩)

/-- Downward monotonicity of `EuclideanGallaiArrow` in both target sets `K₁` and `K₂`. -/
theorem EuclideanGallaiArrow.mono_right {S : Set E} {r : ℕ}
    {K₁ K₁' : Set F₁} {K₂ K₂' : Set F₂} (h₁ : K₁' ⊆ K₁) (h₂ : K₂' ⊆ K₂)
    (h : S.EuclideanGallaiArrow r K₁ K₂) : S.EuclideanGallaiArrow r K₁' K₂' := fun χ ↦
  (h χ).elim (fun hmono ↦ Or.inl (hmono.mono_target h₁))
    (fun hrain ↦ Or.inr (hrain.mono_target h₂))

/-- Transport of `EuclideanGallaiArrow` along a congruence of host sets. -/
theorem EuclideanGallaiArrow.of_areCongruent_left {S₁ : Set E} {S₂ : Set G} {r : ℕ}
    {K₁ : Set F₁} {K₂ : Set F₂} (hS : S₁.AreCongruent S₂)
    (h : S₁.EuclideanGallaiArrow r K₁ K₂) : S₂.EuclideanGallaiArrow r K₁ K₂ := by
  obtain ⟨eS, heS⟩ := hS
  intro χ
  rcases h (fun x ↦ χ (eS x)) with hmono | hrain
  · obtain ⟨c, K₁', hsub, hcong, hcol⟩ := hasMonochromaticCopy_iff.mp hmono
    let g : K₁' → G := fun x ↦ (eS ⟨x.val, hsub x.property⟩ : G)
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext (Subtype.mk.inj (eS.injective (Subtype.ext hab)))
    let K₁'' : Set G := Set.range g
    have hK₁''sub : K₁'' ⊆ S₂ := by
      rintro _ ⟨x, rfl⟩
      exact (eS ⟨x.val, hsub x.property⟩).property
    let eK : K₁' ≃ K₁'' := Equiv.ofInjective g hg_inj
    have hcong' : K₁'.AreCongruent K₁'' :=
      ⟨eK, fun x₁ x₂ ↦ heS ⟨x₁.val, hsub x₁.property⟩ ⟨x₂.val, hsub x₂.property⟩⟩
    refine Or.inl (hasMonochromaticCopy_iff.mpr
      ⟨c, K₁'', hK₁''sub, hcong.trans hcong', fun y hy ↦ ?_⟩)
    rcases hy with ⟨x, rfl⟩
    exact hcol x.val x.property
  · obtain ⟨K₂', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
    let g : K₂' → G := fun x ↦ (eS ⟨x.val, hsub x.property⟩ : G)
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext (Subtype.mk.inj (eS.injective (Subtype.ext hab)))
    let K₂'' : Set G := Set.range g
    have hK₂''sub : K₂'' ⊆ S₂ := by
      rintro _ ⟨x, rfl⟩
      exact (eS ⟨x.val, hsub x.property⟩).property
    let eK : K₂' ≃ K₂'' := Equiv.ofInjective g hg_inj
    have hcong' : K₂'.AreCongruent K₂'' :=
      ⟨eK, fun x₁ x₂ ↦ heS ⟨x₁.val, hsub x₁.property⟩ ⟨x₂.val, hsub x₂.property⟩⟩
    refine Or.inr (hasRainbowCopy_iff.mpr ⟨K₂'', hK₂''sub, hcong.trans hcong', fun a b hab ↦ ?_⟩)
    rcases a with ⟨_, x, rfl⟩
    rcases b with ⟨_, y, rfl⟩
    exact Subtype.ext (congrArg g (hinj hab))

/-- Congruence invariance of `EuclideanGallaiArrow` in the host set. -/
theorem AreCongruent.euclideanGallaiArrow_left_iff {S₁ : Set E} {S₂ : Set G} {r : ℕ}
    {K₁ : Set F₁} {K₂ : Set F₂} (hS : S₁.AreCongruent S₂) :
    S₁.EuclideanGallaiArrow r K₁ K₂ ↔ S₂.EuclideanGallaiArrow r K₁ K₂ :=
  ⟨EuclideanGallaiArrow.of_areCongruent_left hS,
    EuclideanGallaiArrow.of_areCongruent_left hS.symm⟩

/-- Transport of `EuclideanGallaiArrow` along a congruence of the monochromatic target `K₁`. -/
theorem EuclideanGallaiArrow.of_areCongruent_right₁ {S : Set E} {r : ℕ}
    {K₁ : Set F₁} {K₁' : Set G} {K₂ : Set F₂} (hK : K₁.AreCongruent K₁')
    (h : S.EuclideanGallaiArrow r K₁ K₂) : S.EuclideanGallaiArrow r K₁' K₂ := fun χ ↦
  (h χ).elim (fun hmono ↦ Or.inl (hmono.of_areCongruent_target hK)) Or.inr

/-- Congruence invariance of `EuclideanGallaiArrow` in the monochromatic target `K₁`. -/
theorem AreCongruent.euclideanGallaiArrow_right₁_iff {S : Set E} {r : ℕ}
    {K₁ : Set F₁} {K₁' : Set G} {K₂ : Set F₂} (hK : K₁.AreCongruent K₁') :
    S.EuclideanGallaiArrow r K₁ K₂ ↔ S.EuclideanGallaiArrow r K₁' K₂ :=
  ⟨EuclideanGallaiArrow.of_areCongruent_right₁ hK,
    EuclideanGallaiArrow.of_areCongruent_right₁ hK.symm⟩

/-- Transport of `EuclideanGallaiArrow` along a congruence of the rainbow target `K₂`. -/
theorem EuclideanGallaiArrow.of_areCongruent_right₂ {S : Set E} {r : ℕ}
    {K₁ : Set F₁} {K₂ : Set F₂} {K₂' : Set H} (hK : K₂.AreCongruent K₂')
    (h : S.EuclideanGallaiArrow r K₁ K₂) : S.EuclideanGallaiArrow r K₁ K₂' := fun χ ↦
  (h χ).elim Or.inl (fun hrain ↦ Or.inr (hrain.of_areCongruent_target hK))

/-- Congruence invariance of `EuclideanGallaiArrow` in the rainbow target `K₂`. -/
theorem AreCongruent.euclideanGallaiArrow_right₂_iff {S : Set E} {r : ℕ}
    {K₁ : Set F₁} {K₂ : Set F₂} {K₂' : Set H} (hK : K₂.AreCongruent K₂') :
    S.EuclideanGallaiArrow r K₁ K₂ ↔ S.EuclideanGallaiArrow r K₁ K₂' :=
  ⟨EuclideanGallaiArrow.of_areCongruent_right₂ hK,
    EuclideanGallaiArrow.of_areCongruent_right₂ hK.symm⟩

/-- Pushforward of `EuclideanGallaiArrow` along an injective isometry into a superset. -/
theorem EuclideanGallaiArrow.of_isometry_of_injective {S₁ : Set E} {S₂ : Set G} {r : ℕ}
    {K₁ : Set F₁} {K₂ : Set F₂} {f : E → G} (hf : Isometry f) (hinj : Function.Injective f)
    (hsub : f '' S₁ ⊆ S₂) (h : S₁.EuclideanGallaiArrow r K₁ K₂) :
    S₂.EuclideanGallaiArrow r K₁ K₂ :=
  (h.of_areCongruent_left (AreCongruent.of_isometry hf hinj)).mono_left hsub

/-- Pushforward of `EuclideanGallaiArrow` along an isometry from a metric space. -/
theorem EuclideanGallaiArrow.of_isometry {E' : Type*} [MetricSpace E'] {S₁ : Set E'}
    {S₂ : Set G} {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂} {f : E' → G} (hf : Isometry f)
    (hsub : f '' S₁ ⊆ S₂) (h : S₁.EuclideanGallaiArrow r K₁ K₂) :
    S₂.EuclideanGallaiArrow r K₁ K₂ :=
  h.of_isometry_of_injective hf hf.injective hsub

/-- Monotonicity of `EuclideanGallaiArrow` under decreasing positive color counts `r₁ ≤ r₂`. -/
theorem EuclideanGallaiArrow.of_le_colors {S : Set E} {r₁ r₂ : ℕ} {K₁ : Set F₁} {K₂ : Set F₂}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (h : S.EuclideanGallaiArrow r₂ K₁ K₂) :
    S.EuclideanGallaiArrow r₁ K₁ K₂ := by
  intro χ
  rcases h (fun x ↦ Fin.castLE hr (χ x)) with hmono | hrain
  · obtain ⟨c, K₁', hsub, hcong, hcol⟩ := hasMonochromaticCopy_iff.mp hmono
    rcases K₁'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl (hasMonochromaticCopy_iff.mpr
        ⟨⟨0, hr₁⟩, ∅, hsub, hcong, fun _ hx ↦ hx.elim⟩)
    · refine Or.inl (hasMonochromaticCopy_iff.mpr
        ⟨χ ⟨x₀, hsub hx₀⟩, K₁', hsub, hcong, fun x hx ↦ ?_⟩)
      apply Fin.ext
      have hx_eq := congrArg Fin.val (hcol x hx)
      have hx₀_eq := congrArg Fin.val (hcol x₀ hx₀)
      simpa using hx_eq.trans hx₀_eq.symm
  · obtain ⟨K₂', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
    refine Or.inr (hasRainbowCopy_iff.mpr ⟨K₂', hsub, hcong, fun a b hab ↦ ?_⟩)
    exact hinj (congrArg (Fin.castLE hr) hab)

end GallaiArrows

section GallaiArrowScaling

variable {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

private lemma areCongruent_image_smul_of_areCongruent {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set V} {K' : Set W} {s : ℝ} (hs : s ≠ 0) (hK : K.AreCongruent K') :
    ((s • ·) '' K).AreCongruent ((s • ·) '' K') := by
  obtain ⟨e, he⟩ := hK
  have hmem_inv : ∀ y ∈ (s • ·) '' K, s⁻¹ • y ∈ K := by
    rintro _ ⟨t, ht, rfl⟩
    simpa [inv_smul_smul₀ hs] using ht
  have hmem_inv' : ∀ z ∈ (s • ·) '' K', s⁻¹ • z ∈ K' := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [inv_smul_smul₀ hs] using hx
  let he_scaled : ((s • ·) '' K : Set V) ≃ ((s • ·) '' K' : Set W) :=
    { toFun := fun y ↦ ⟨s • (e ⟨s⁻¹ • y.val, hmem_inv y.val y.property⟩).val, ⟨_,
        (e _).property, rfl⟩⟩
      invFun := fun z ↦ ⟨s • (e.symm ⟨s⁻¹ • z.val, hmem_inv' z.val z.property⟩).val, ⟨_,
          (e.symm _).property, rfl⟩⟩
      left_inv := fun ⟨_, t, ht, rfl⟩ ↦ Subtype.ext (by simp [inv_smul_smul₀ hs])
      right_inv := fun ⟨_, x, hx, rfl⟩ ↦ Subtype.ext (by simp [inv_smul_smul₀ hs]) }
  refine ⟨he_scaled, congruent_iff_dist_eq.mpr fun y₁ y₂ ↦ ?_⟩
  have hd := he.dist_eq ⟨s⁻¹ • y₁.val, hmem_inv y₁.val y₁.property⟩ ⟨s⁻¹ • y₂.val, hmem_inv y₂.val
      y₂.property⟩
  have hnorm : ‖s⁻¹ • y₁.val - s⁻¹ • y₂.val‖ =
      ‖(e ⟨s⁻¹ • y₁.val, hmem_inv y₁.val y₁.property⟩).val -
        (e ⟨s⁻¹ • y₂.val, hmem_inv y₂.val y₂.property⟩).val‖ := by
    simpa [dist_eq_norm] using hd
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv] at hnorm
  change dist y₁.val y₂.val = dist (s • (e ⟨s⁻¹ • y₁.val, hmem_inv y₁.val y₁.property⟩).val)
    (s • (e ⟨s⁻¹ • y₂.val, hmem_inv y₂.val y₂.property⟩).val)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← hnorm,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hs), one_mul]

/-- Simultaneous nonzero scaling preserves `EuclideanGallaiArrow`. -/
theorem EuclideanGallaiArrow.image_smul {S : Set E} {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂}
    {s : ℝ} (hs : s ≠ 0) (h : S.EuclideanGallaiArrow r K₁ K₂) :
    ((s • ·) '' S).EuclideanGallaiArrow r ((s • ·) '' K₁) ((s • ·) '' K₂) := by
  intro χ
  let χ₀ : S → Fin r := fun x ↦ χ ⟨s • x.val, ⟨x.val, x.property, rfl⟩⟩
  rcases h χ₀ with hmono | hrain
  · obtain ⟨c, K₁', hsub, hcong, hcol⟩ := hasMonochromaticCopy_iff.mp hmono
    refine Or.inl (hasMonochromaticCopy_iff.mpr
      ⟨c, (s • ·) '' K₁', Set.image_mono hsub,
        areCongruent_image_smul_of_areCongruent hs hcong, ?_⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact hcol x hx
  · obtain ⟨K₂', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
    refine Or.inr (hasRainbowCopy_iff.mpr
      ⟨(s • ·) '' K₂', Set.image_mono hsub,
        areCongruent_image_smul_of_areCongruent hs hcong, fun a b hab ↦ ?_⟩)
    rcases a with ⟨_, x, hx, rfl⟩
    rcases b with ⟨_, y, hy, rfl⟩
    have hxy : (⟨x, hx⟩ : K₂') = ⟨y, hy⟩ := hinj hab
    exact Subtype.ext (congrArg (fun z : K₂' ↦ s • z.val) hxy)

/-- Simultaneous nonzero scaling equivalence for `EuclideanGallaiArrow`. -/
theorem euclideanGallaiArrow_image_smul_iff {S : Set E} {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂}
    {s : ℝ} (hs : s ≠ 0) :
    ((s • ·) '' S).EuclideanGallaiArrow r ((s • ·) '' K₁) ((s • ·) '' K₂) ↔
      S.EuclideanGallaiArrow r K₁ K₂ := by
  refine ⟨fun h ↦ ?_, EuclideanGallaiArrow.image_smul hs⟩
  have h' := h.image_smul (inv_ne_zero hs)
  have hS : (s⁻¹ • ·) '' ((s • ·) '' S) = S := by ext x; simp [inv_smul_smul₀ hs]
  have hK₁ : (s⁻¹ • ·) '' ((s • ·) '' K₁) = K₁ := by ext y; simp [inv_smul_smul₀ hs]
  have hK₂ : (s⁻¹ • ·) '' ((s • ·) '' K₂) = K₂ := by ext z; simp [inv_smul_smul₀ hs]
  rwa [hS, hK₁, hK₂] at h'

end GallaiArrowScaling

section GallaiArrowDim

/-- Ambient Euclidean Gallai–Ramsey arrows are monotone in dimension `m ≤ n`. -/
theorem EuclideanGallaiArrow.mono_dim {F₁ F₂ : Type*} [PseudoMetricSpace F₁]
    [PseudoMetricSpace F₂] {m n r : ℕ} (hmn : m ≤ n) {K₁ : Set F₁} {K₂ : Set F₂}
    (h : (Set.univ : Set (EuclideanSpace ℝ (Fin m))).EuclideanGallaiArrow r K₁ K₂) :
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanGallaiArrow r K₁ K₂ := by
  let emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hmn)
  exact h.of_isometry emb.isometry (Set.subset_univ _)

end GallaiArrowDim

/-! ### 3. Canonical Ramsey Configurations -/

section CanonicalRamsey

section CanonicalPseudoMetric

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A configuration `T : Set E` has the **canonical Euclidean Ramsey property** if `T` is finite
and there exists a single ambient dimension `n₀ : ℕ` such that for every color count `r ≥ 1`,
every `r`-coloring of `ℝ^{n₀}` yields either a monochromatic congruent copy of `T` or a rainbow
congruent copy of `T`. -/
def HasCanonicalRamseyProperty (T : Set E) : Prop :=
  T.Finite ∧ ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r →
    (Set.univ : Set (EuclideanSpace ℝ (Fin n₀))).EuclideanGallaiArrow r T T

/-- Definitional unfolding of `Set.HasCanonicalRamseyProperty`. -/
theorem hasCanonicalRamseyProperty_def (T : Set E) :
    T.HasCanonicalRamseyProperty =
      (T.Finite ∧ ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r →
        (Set.univ : Set (EuclideanSpace ℝ (Fin n₀))).EuclideanGallaiArrow r T T) := by
  unfold HasCanonicalRamseyProperty
  rfl

/-- Equivalence characterization of `Set.HasCanonicalRamseyProperty`. -/
@[grind =]
theorem hasCanonicalRamseyProperty_iff {T : Set E} :
    T.HasCanonicalRamseyProperty ↔
      T.Finite ∧ ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r →
        (Set.univ : Set (EuclideanSpace ℝ (Fin n₀))).EuclideanGallaiArrow r T T := by
  unfold HasCanonicalRamseyProperty
  rfl

/-- Dimension-monotone characterization of `Set.HasCanonicalRamseyProperty`. -/
theorem hasCanonicalRamseyProperty_iff_forall_ge {T : Set E} :
    T.HasCanonicalRamseyProperty ↔
      T.Finite ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanGallaiArrow r T T := by
  rw [hasCanonicalRamseyProperty_iff]
  refine ⟨fun ⟨hfin, n₀, hn₀⟩ ↦ ⟨hfin, n₀, fun n hn r hr ↦ (hn₀ r hr).mono_dim hn⟩,
    fun ⟨hfin, n₀, hn₀⟩ ↦ ⟨hfin, n₀, fun r hr ↦ hn₀ n₀ le_rfl r hr⟩⟩

/-- Every subset of a configuration with the canonical Ramsey property also has the canonical
Ramsey property. -/
theorem HasCanonicalRamseyProperty.mono {T₁ T₂ : Set E} (hsub : T₁ ⊆ T₂)
    (h : T₂.HasCanonicalRamseyProperty) : T₁.HasCanonicalRamseyProperty := by
  obtain ⟨hfin, n₀, hn₀⟩ := hasCanonicalRamseyProperty_iff.mp h
  exact hasCanonicalRamseyProperty_iff.mpr
    ⟨hfin.subset hsub, n₀, fun r hr ↦ (hn₀ r hr).mono_right hsub hsub⟩

/-- Transport of `Set.HasCanonicalRamseyProperty` across congruent configurations. -/
theorem HasCanonicalRamseyProperty.of_areCongruent {T₁ : Set E} {T₂ : Set F}
    (hc : T₁.AreCongruent T₂) (h : T₁.HasCanonicalRamseyProperty) :
    T₂.HasCanonicalRamseyProperty := by
  obtain ⟨hfin, n₀, hn₀⟩ := hasCanonicalRamseyProperty_iff.mp h
  obtain ⟨e, he⟩ := hc
  have : Finite T₁ := hfin.to_subtype
  have : Finite T₂ := Finite.of_equiv T₁ e
  refine hasCanonicalRamseyProperty_iff.mpr ⟨Set.toFinite T₂, n₀, fun r hr ↦ ?_⟩
  exact ((hn₀ r hr).of_areCongruent_right₁ ⟨e, he⟩).of_areCongruent_right₂ ⟨e, he⟩

/-- Congruence invariance of `Set.HasCanonicalRamseyProperty`. -/
theorem AreCongruent.hasCanonicalRamseyProperty_iff {T₁ : Set E} {T₂ : Set F}
    (hc : T₁.AreCongruent T₂) :
    T₁.HasCanonicalRamseyProperty ↔ T₂.HasCanonicalRamseyProperty :=
  ⟨HasCanonicalRamseyProperty.of_areCongruent hc,
    HasCanonicalRamseyProperty.of_areCongruent hc.symm⟩

/-- The empty configuration has the canonical Ramsey property. -/
@[simp]
theorem hasCanonicalRamseyProperty_empty : (∅ : Set E).HasCanonicalRamseyProperty :=
  hasCanonicalRamseyProperty_iff.mpr
    ⟨Set.finite_empty, 0, fun _ hr ↦ (euclideanArrow_empty_right hr).euclideanGallaiArrow_left⟩

/-- Every singleton configuration `{x}` has the canonical Ramsey property. -/
@[simp]
theorem hasCanonicalRamseyProperty_singleton (x : E) :
    ({x} : Set E).HasCanonicalRamseyProperty :=
  hasCanonicalRamseyProperty_iff.mpr ⟨Set.finite_singleton x, 0, fun r _ ↦
    (euclideanArrow_singleton_right ⟨0, Set.mem_univ 0⟩ r x).euclideanGallaiArrow_left⟩

end CanonicalPseudoMetric

section CanonicalScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling a configuration by any real factor `s : ℝ` preserves the canonical Ramsey property. -/
theorem HasCanonicalRamseyProperty.image_smul {T : Set E} (s : ℝ)
    (h : T.HasCanonicalRamseyProperty) : ((s • ·) '' T).HasCanonicalRamseyProperty := by
  by_cases hs : s = 0
  · subst hs
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · have himg : ((0 : ℝ) • ·) '' T = {(0 : E)} := by
        ext x
        simp only [Set.mem_image, zero_smul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h'⟩ ↦ h'.symm, fun h' ↦ let ⟨t, ht⟩ := hne; ⟨t, ht, h'.symm⟩⟩
      rw [himg]
      exact hasCanonicalRamseyProperty_singleton 0
  · obtain ⟨hfin, n₀, hn₀⟩ := hasCanonicalRamseyProperty_iff.mp h
    refine hasCanonicalRamseyProperty_iff.mpr ⟨hfin.image _, n₀, fun r hr ↦ ?_⟩
    have hS : (s • ·) '' (Set.univ : Set (EuclideanSpace ℝ (Fin n₀))) = Set.univ := by
      ext v
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨s⁻¹ • v, smul_inv_smul₀ hs v⟩
    simpa [hS] using (hn₀ r hr).image_smul hs

end CanonicalScaling

section CanonicalMetric

variable {E : Type*} [MetricSpace E]

/-- Every two-point configuration `{x, y}` in a metric space has the canonical Ramsey property in
dimension `n₀ = 1` (by coloring `{0, dist x y}` in `ℝ¹`, which is either monochromatic or
rainbow). -/
theorem hasCanonicalRamseyProperty_pair (x y : E) :
    ({x, y} : Set E).HasCanonicalRamseyProperty := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp
  refine hasCanonicalRamseyProperty_iff.mpr ⟨(Set.finite_singleton y).insert x, 1, fun r hr ↦ ?_⟩
  rw [euclideanGallaiArrow_univ_iff]
  intro χ
  let p₀ : EuclideanSpace ℝ (Fin 1) := 0
  let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (dist x y)
  have hp_dist : dist p₀ p₁ = dist x y := by
    rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  let f : E → EuclideanSpace ℝ (Fin 1) := fun z ↦ if z = x then p₀ else p₁
  have hf_dist : ∀ a ∈ ({x, y} : Set E), ∀ b ∈ ({x, y} : Set E), dist a b = dist (f a) (f b) := by
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · simp
    · simp only [Set.mem_singleton_iff] at hb; subst hb; simp [f, Ne.symm hxy, hp_dist]
    · simp only [Set.mem_singleton_iff] at ha; subst ha
      simp only [f, Ne.symm hxy, ↓reduceIte]; rw [dist_comm p₁ p₀, dist_comm, hp_dist]
    · simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp
  have hf_inj : Set.InjOn f {x, y} := fun a ha b hb heq ↦
    dist_eq_zero.mp (by rw [hf_dist a ha b hb, heq, dist_self])
  have hf_img : f '' ({x, y} : Set E) = {p₀, p₁} := by
    ext w
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [Ne.symm hxy])
    · rintro (rfl | rfl)
      · exact ⟨x, Or.inl rfl, by simp⟩
      · exact ⟨y, Or.inr rfl, by simp [Ne.symm hxy]⟩
  have hcong : ({x, y} : Set E).AreCongruent {p₀, p₁} := by
    rw [← hf_img]
    exact ⟨Equiv.Set.imageOfInjOn f {x, y} hf_inj,
      congruent_iff_dist_eq.mpr fun a b ↦ hf_dist a.val a.property b.val b.property⟩
  by_cases hcol : χ p₀ = χ p₁
  · refine Or.inl ⟨χ p₀, {p₀, p₁}, hcong, ?_⟩
    rintro w (rfl | hw)
    · rfl
    · simp only [Set.mem_singleton_iff] at hw; subst hw; exact hcol.symm
  · refine Or.inr ⟨{p₀, p₁}, hcong, ?_⟩
    rintro a (rfl | ha) b (rfl | hb) heq
    · rfl
    · simp only [Set.mem_singleton_iff] at hb; subst hb; exact (hcol heq).elim
    · simp only [Set.mem_singleton_iff] at ha; subst ha; exact (hcol heq.symm).elim
    · simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; rfl

end CanonicalMetric

end CanonicalRamsey

/-! ### 4. Pigeonhole Reduction and Bounded-Color Stabilization -/

section Bridges

/-- **Pigeonhole bridge**: when `K₂` is finite and `r < K₂.ncard`, no rainbow congruent copy
of `K₂` can exist in any `r`-coloring, so
`S.EuclideanGallaiArrow r K₁ K₂ ↔ S.EuclideanArrow r K₁`. -/
theorem euclideanGallaiArrow_iff_euclideanArrow_of_lt_ncard {E F₁ F₂ : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F₁] [PseudoMetricSpace F₂]
    {S : Set E} {r : ℕ} {K₁ : Set F₁} {K₂ : Set F₂}
    (hK₂_fin : K₂.Finite) (hr : r < K₂.ncard) :
    S.EuclideanGallaiArrow r K₁ K₂ ↔ S.EuclideanArrow r K₁ := by
  refine ⟨fun h χ ↦ ?_, fun h ↦ h.euclideanGallaiArrow_left⟩
  rcases h χ with hmono | hrain
  · exact hasMonochromaticCopy_iff.mp hmono
  · obtain ⟨K₂', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
    exfalso
    have hcard_eq : K₂.ncard = K₂'.ncard := hcong.ncard_eq
    have hK₂'_fin : K₂'.Finite := by
      rcases hcong with ⟨e, _⟩
      have : Finite K₂ := hK₂_fin.to_subtype
      have : Finite K₂' := Finite.of_equiv K₂ e
      exact Set.toFinite K₂'
    have hle : K₂'.ncard ≤ (Set.univ : Set (Fin r)).ncard := by
      rw [← Nat.card_coe_set_eq K₂', ← Nat.card_coe_set_eq (Set.univ : Set (Fin r))]
      exact Nat.card_le_card_of_injective
        (fun x : K₂' ↦ (⟨χ ⟨x.val, hsub x.property⟩, Set.mem_univ _⟩ : (Set.univ : Set (Fin r))))
        fun a b hab ↦ hinj (congrArg Subtype.val hab)
    have hfin_card : (Set.univ : Set (Fin r)).ncard = r := by simp [Set.ncard_univ]
    omega

/-- Any Euclidean Ramsey configuration `T` satisfies the bounded-color diagonal Gallai–Ramsey
arrow in all sufficiently large dimensions `n ≥ n₀` for all `1 ≤ r ≤ R`. -/
theorem IsEuclideanRamsey.exists_dim_euclideanGallaiArrow_le {E : Type*} [PseudoMetricSpace E]
    {T : Set E} (hT : T.IsEuclideanRamsey) (R : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r → r ≤ R →
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanGallaiArrow r T T := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact ⟨0, fun _ _ r hr₁ hrR ↦ absurd (hr₁.trans hrR) (by decide)⟩
  · obtain ⟨n₀, hn₀⟩ := hT.exists_dim hR
    refine ⟨n₀, fun n hn r hr₁ hrR ↦ ?_⟩
    have hn' : (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow R T := by
      let emb : EuclideanSpace ℝ (Fin n₀) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn)
      exact hn₀.of_isometry emb.isometry (Set.subset_univ _)
    exact (hn'.of_le_colors hr₁ hrR).euclideanGallaiArrow_left

end Bridges

end Set
