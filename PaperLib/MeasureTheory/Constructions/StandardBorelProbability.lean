module

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import PaperLib.SetTheory.Descriptive.LusinNovikov
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Standard Borel Closure Properties for Probability Measures, Coproducts, and Sections

This module establishes the standard Borel space closure and Borel-isomorphism properties used for
constructions on Borel spaces:

1. **Probability measures**: `MeasureTheory.ProbabilityMeasure X` equipped with its Giry
   $\sigma$-algebra is a `StandardBorelSpace` whenever $X$ is a `StandardBorelSpace`, and the Dirac
   map `diracProba : X → ProbabilityMeasure X` is a `MeasurableEmbedding`.
2. **Sums and countable coproducts**: binary sums $\alpha \oplus \beta$ and countable dependent
   coproducts $\Sigma (i : \iota), \alpha\,i$ of standard Borel spaces are `StandardBorelSpace`.
3. **Borel-space embeddings, bijective inverses, and sections**: every standard Borel space is
   measurably equivalent to a measurable subset of `unitInterval`, any measurable bijection from a
   standard Borel space onto a countably separated measurable space upgrades to a `MeasurableEquiv`,
   and any measurable injection from a nonempty standard Borel space into a countably separated
   measurable space admits a measurable left inverse.

## Main declarations

- `MeasureTheory.ProbabilityMeasure.instStandardBorelSpace`: `StandardBorelSpace` instance on
  `ProbabilityMeasure X`.
- `StandardBorelSpace.sum`, `StandardBorelSpace.sigma`: `StandardBorelSpace` instances for binary
  sums and countable dependent coproducts.
- `MeasureTheory.measurableEmbedding_diracProba`: the Dirac embedding into `ProbabilityMeasure X`
  is a `MeasurableEmbedding` on standard Borel spaces.
- `StandardBorelSpace.exists_measurableEquiv_unitInterval_subset`: measurable equivalence of any
  standard Borel space with a measurable subset of `[0, 1]`.
- `Measurable.measurableEquivOfBijective`, `Measurable.exists_leftInverse`: measurable inverse of a
  measurable bijection and measurable left inverse of a measurable injection.
- `standardBorelSpace_probabilityMeasure_natFunReal`, `standardBorelSpace_sigma_finFunReal`,
  `exists_measurableEquiv_probabilityMeasure_unitInterval_subset`: concrete infinite-dimensional
  standard Borel witnesses.

## References

* Julian Gerstenberg, *Exchangeable Laws in Borel Data Structures*, arXiv:2208.10667 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function MeasureTheory unitInterval

section ProbabilityMeasures

namespace MeasureTheory.ProbabilityMeasure

/-- If `X` is a standard Borel space, then `ProbabilityMeasure X` equipped with the Giry
$\sigma$-algebra is a standard Borel space. -/
instance instStandardBorelSpace (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) := by
  obtain ⟨τ, hb, hp⟩ := ‹StandardBorelSpace X›.polish
  let _ : TopologicalSpace X := τ
  have : BorelSpace X := hb
  have : PolishSpace X := hp
  exact standardBorel_of_polish

end MeasureTheory.ProbabilityMeasure

/-- On a standard Borel space `X`, `diracProba : X → ProbabilityMeasure X` is a measurable
embedding for the Giry $\sigma$-algebra. -/
theorem MeasureTheory.measurableEmbedding_diracProba {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] :
    MeasurableEmbedding (diracProba : X → ProbabilityMeasure X) :=
  measurable_diracProba.measurableEmbedding injective_diracProba

end ProbabilityMeasures

section SumsAndCoproducts

/-- A binary sum of two standard Borel spaces is a standard Borel space. -/
instance StandardBorelSpace.sum {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] : StandardBorelSpace (α ⊕ β) := by
  let f : α ⊕ β → Bool × ℝ :=
    Sum.elim (fun a ↦ (false, embeddingReal α a)) (fun b ↦ (true, embeddingReal β b))
  have hinj : Injective f := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · simp only [f, Sum.elim_inl, Prod.mk.injEq, true_and] at h
      exact congrArg Sum.inl ((measurableEmbedding_embeddingReal α).injective h)
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Sum.elim_inr, Prod.mk.injEq, true_and] at h
      exact congrArg Sum.inr ((measurableEmbedding_embeddingReal β).injective h)
  have hf_meas : Measurable f :=
    (measurable_const.prodMk (measurable_embeddingReal α)).sumElim
      (measurable_const.prodMk (measurable_embeddingReal β))
  have hf_img : ∀ ⦃s : Set (α ⊕ β)⦄, MeasurableSet s → MeasurableSet (f '' s) := by
    intro s hs
    have himg : f '' s =
        ({false} ×ˢ (embeddingReal α '' (Sum.inl ⁻¹' s))) ∪
        ({true} ×ˢ (embeddingReal β '' (Sum.inr ⁻¹' s))) := by
      ext ⟨b, r⟩
      simp only [mem_image, mem_union, mem_prod, mem_singleton_iff, mem_preimage, f]
      constructor
      · rintro ⟨a | b', hx, hab⟩
        · left
          simp only [Sum.elim_inl, Prod.mk.injEq] at hab
          exact ⟨hab.1.symm, ⟨a, hx, hab.2⟩⟩
        · right
          simp only [Sum.elim_inr, Prod.mk.injEq] at hab
          exact ⟨hab.1.symm, ⟨b', hx, hab.2⟩⟩
      · rintro (⟨rfl, ⟨a, ha, rfl⟩⟩ | ⟨rfl, ⟨b', hb', rfl⟩⟩)
        · exact ⟨Sum.inl a, ha, rfl⟩
        · exact ⟨Sum.inr b', hb', rfl⟩
    rw [himg]
    have h1 : MeasurableSet ({false} ×ˢ (embeddingReal α '' (Sum.inl ⁻¹' s))) :=
      (measurableSet_singleton false).prod
        ((measurableEmbedding_embeddingReal α).measurableSet_image.mpr (measurable_inl hs))
    have h2 : MeasurableSet ({true} ×ˢ (embeddingReal β '' (Sum.inr ⁻¹' s))) :=
      (measurableSet_singleton true).prod
        ((measurableEmbedding_embeddingReal β).measurableSet_image.mpr (measurable_inr hs))
    exact h1.union h2
  exact MeasurableEmbedding.standardBorel ⟨hinj, hf_meas, hf_img⟩

/-- A countable dependent sum (coproduct) of standard Borel spaces is a standard Borel space. -/
instance StandardBorelSpace.sigma {ι : Type*} {α : ι → Type*} [Countable ι]
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] :
    StandardBorelSpace (Σ i, α i) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let f : (Σ i, α i) → ℕ × ℝ := fun ⟨i, x⟩ ↦ (e i, embeddingReal (α i) x)
  have hinj : Injective f := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain rfl : i₁ = i₂ := he h.1
    exact congrArg (Sigma.mk i₁) ((measurableEmbedding_embeddingReal (α i₁)).injective h.2)
  have hf_meas : Measurable f := by
    intro u hu
    refine MeasurableSpace.measurableSet_iInf.mpr fun i ↦ ?_
    change MeasurableSet (Sigma.mk i ⁻¹' (f ⁻¹' u))
    have hcomp : f ∘ Sigma.mk i = fun x ↦ (e i, embeddingReal (α i) x) := rfl
    rw [← preimage_comp, hcomp]
    exact (measurable_const.prodMk (measurable_embeddingReal (α i))) hu
  have hf_img : ∀ ⦃s : Set (Σ i, α i)⦄, MeasurableSet s → MeasurableSet (f '' s) := by
    intro s hs
    have himg : f '' s =
        ⋃ i : ι, ({e i} ×ˢ (embeddingReal (α i) '' (Sigma.mk i ⁻¹' s))) := by
      ext ⟨n, r⟩
      simp only [mem_image, mem_iUnion, mem_prod, mem_singleton_iff, mem_preimage, f]
      constructor
      · rintro ⟨⟨i, x⟩, hx, hfx⟩
        simp only [Prod.mk.injEq] at hfx
        exact ⟨i, hfx.1.symm, ⟨x, hx, hfx.2⟩⟩
      · rintro ⟨i, rfl, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨i, x⟩, hx, rfl⟩
    rw [himg]
    refine MeasurableSet.iUnion fun i ↦ ?_
    have hsi : MeasurableSet (Sigma.mk i ⁻¹' s) :=
      (MeasurableSpace.measurableSet_iInf.mp hs i : MeasurableSet (Sigma.mk i ⁻¹' s))
    exact (measurableSet_singleton (e i)).prod
      ((measurableEmbedding_embeddingReal (α i)).measurableSet_image.mpr hsi)
  exact MeasurableEmbedding.standardBorel ⟨hinj, hf_meas, hf_img⟩

end SumsAndCoproducts

section EmbeddingsAndSections

/-- A standard Borel space is measurably equivalent to a measurable subset of `[0, 1]`. -/
theorem StandardBorelSpace.exists_measurableEquiv_unitInterval_subset (α : Type*)
    [MeasurableSpace α] [StandardBorelSpace α] :
    ∃ s : Set unitInterval, MeasurableSet s ∧ Nonempty (α ≃ᵐ s) := by
  have hf := measurableEmbedding_sigmoid_comp_embeddingReal α
  exact ⟨range (unitInterval.sigmoid ∘ embeddingReal α), hf.measurableSet_range, ⟨hf.equivRange⟩⟩

/-- A measurable bijection from a standard Borel space onto a countably separated measurable
space is a measurable equivalence. -/
noncomputable def Measurable.measurableEquivOfBijective {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {f : α → β} (hf : Measurable f) (hbij : Bijective f) : α ≃ᵐ β where
  toEquiv := Equiv.ofBijective f hbij
  measurable_toFun := hf
  measurable_invFun := by
    intro s hs
    rw [← Equiv.image_eq_preimage_symm (Equiv.ofBijective f hbij) s]
    exact (hf.measurableEmbedding hbij.injective).measurableSet_image' hs

/-- Underlying equivalence of `Measurable.measurableEquivOfBijective`. -/
theorem Measurable.measurableEquivOfBijective_def {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {f : α → β} (hf : Measurable f) (hbij : Bijective f) :
    (hf.measurableEquivOfBijective hbij).toEquiv = Equiv.ofBijective f hbij := rfl

@[simp]
theorem Measurable.measurableEquivOfBijective_apply {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {f : α → β} (hf : Measurable f) (hbij : Bijective f) (x : α) :
    hf.measurableEquivOfBijective hbij x = f x := rfl

@[simp]
theorem Measurable.measurableEquivOfBijective_apply_symm {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {f : α → β} (hf : Measurable f) (hbij : Bijective f) (x : α) :
    (hf.measurableEquivOfBijective hbij).symm (f x) = x :=
  (hf.measurableEquivOfBijective hbij).symm_apply_apply x

/-- Every measurable injection from a nonempty standard Borel space into a countably separated
measurable space admits a measurable left inverse. -/
theorem Measurable.exists_leftInverse {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β] {f : α → β}
    (hf : Measurable f) (hinj : Injective f) :
    ∃ g : β → α, Measurable g ∧ LeftInverse g f :=
  let emb := hf.measurableEmbedding hinj
  ⟨emb.invFun, emb.measurable_invFun, emb.leftInverse_invFun⟩

end EmbeddingsAndSections

section Witnesses

/-- Concrete standard Borel witness for probability measures on sequence space `ℕ → ℝ`. -/
theorem standardBorelSpace_probabilityMeasure_natFunReal :
    StandardBorelSpace (ProbabilityMeasure (ℕ → ℝ)) :=
  inferInstance

/-- Concrete standard Borel witness for the countable coproduct `Σ k : ℕ, Fin k → ℝ`. -/
theorem standardBorelSpace_sigma_finFunReal :
    StandardBorelSpace (Σ k : ℕ, Fin k → ℝ) :=
  inferInstance

/-- Concrete `[0, 1]`-embedding witness for `ProbabilityMeasure (ℕ → ℝ)`. -/
theorem exists_measurableEquiv_probabilityMeasure_unitInterval_subset :
    ∃ s : Set unitInterval, MeasurableSet s ∧ Nonempty (ProbabilityMeasure (ℕ → ℝ) ≃ᵐ s) :=
  StandardBorelSpace.exists_measurableEquiv_unitInterval_subset (ProbabilityMeasure (ℕ → ℝ))

end Witnesses
