module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.MinimalFibration
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RealizationProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Triviality of Minimal Kan Fibrations over `Δ[n]` and Realization as Fiber Bundles

This module proves Quillen's local trivialization theorem for minimal Kan fibrations and its
geometric realization consequence:

1. **Fiberwise endomorphisms homotopic to the identity**: for any minimal Kan fibration
   `q : E ⟶ B`, any fiberwise endomorphism `e : E ⟶ E` (`e ≫ q = q`) fiberwise homotopic to
   `𝟙 E` is an isomorphism (`SSet.isIso_of_fiberwiseHomotopic_id`).
2. **Triviality over `Δ[n]`**: every minimal Kan fibration `q : M ⟶ Δ[n]` is isomorphic over
   `Δ[n]` to the trivial projection `snd : F ⊗ Δ[n] ⟶ Δ[n]` where `F` is the fiber over vertex `0`
   (`SSet.trivial_minimal_fibration_over_stdSimplex`).
3. **Pullback trivialization over arbitrary simplices**: for any minimal Kan fibration `q : M ⟶ B`
   and any simplex `σ : Δ[n] ⟶ B`, the pullback of `q` along `σ` is trivial over `Δ[n]`, hence
   `|q| : |M| ⟶ |B|` is a trivial bundle over every `|σ| : |Δ[n]| ⟶ |B|`
   (`SSet.exists_trivialization_toTop_pullback_stdSimplex`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 1. Fiberwise Endomorphisms Homotopic to the Identity on Minimal Fibrations -/

private lemma stdSimplex_map_comp_eq {a b c : SimplexCategory}
    (f₁ : a ⟶ b) (g₁ : b ⟶ c) {b' : SimplexCategory} (f₂ : a ⟶ b') (g₂ : b' ⟶ c)
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    SSet.stdSimplex.{u}.map f₁ ≫ SSet.stdSimplex.map g₁ =
      SSet.stdSimplex.map f₂ ≫ SSet.stdSimplex.map g₂ := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

private lemma stdSimplex_map_comp_eq_id {a b : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ a) (h : f ≫ g = 𝟙 a) :
    SSet.stdSimplex.{u}.map f ≫ SSet.stdSimplex.map g = 𝟙 (SSet.stdSimplex.obj a) := by
  rw [← CategoryTheory.Functor.map_comp, h]
  exact CategoryTheory.Functor.map_id _ _

/-- Any fiberwise endomorphism `e : E ⟶ E` of a minimal Kan fibration `q : E ⟶ B` that is
fiberwise homotopic to `𝟙 E` is an isomorphism. -/
theorem isIso_of_fiberwiseHomotopic_id {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsMinimalFibration q) (e : E ⟶ E) (heq : e ≫ q = q)
    (H : E ⊗ Δ[1] ⟶ E) (hH₀ : ι₀ ≫ H = 𝟙 E) (hH₁ : ι₁ ≫ H = e) (hHq : H ≫ q = fst _ _ ≫ q) :
    IsIso e := by
  have : Fibration q := hq.toFibration
  suffices hbij : ∀ n : ℕ, Function.Bijective (e.app (op ⦋n⦌)) by
    have : ∀ m : SimplexCategoryᵒᵖ, IsIso (e.app m) := fun m ↦ by
      rcases m with ⟨Δ⟩
      induction Δ using SimplexCategory.rec with | _ n =>
      exact (isIso_iff_bijective _).2 (hbij n)
    exact NatIso.isIso_of_isIso_app e
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  have hrel_of_same_ι₁ {σ τ : Δ[n] ⟶ E} (hbd : ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ)
      (K₁ K₂ : Δ[n] ⊗ Δ[1] ⟶ E)
      (hK₁₀ : ι₀ ≫ K₁ = σ) (hK₂₀ : ι₀ ≫ K₂ = τ) (hK₁₂_end : ι₁ ≫ K₁ = ι₁ ≫ K₂)
      (hKbd : ∂Δ[n].ι ▷ Δ[1] ≫ K₁ = ∂Δ[n].ι ▷ Δ[1] ≫ K₂)
      (hK₁q : K₁ ≫ q = fst _ _ ≫ σ ≫ q) (hK₂q : K₂ ≫ q = fst _ _ ≫ τ ≫ q) :
      σ = τ := by
    have hq_eq : σ ≫ q = τ ≫ q := by
      have h1 : (ι₁ ≫ K₁) ≫ q = σ ≫ q := by rw [Category.assoc, hK₁q, ι₁_fst_assoc]
      have h2 : (ι₁ ≫ K₂) ≫ q = τ ≫ q := by rw [Category.assoc, hK₂q, ι₁_fst_assoc]
      rw [← h1, hK₁₂_end, h2]
    have hpo : IsPushout ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2))
        ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2))
        ((Δ[n] : SSet.{u}) ◁ horn₂₂.ι₀₂) ((Δ[n] : SSet.{u}) ◁ horn₂₂.ι₁₂) :=
      horn₂₂.isPushout.map (tensorLeft (Δ[n] : SSet.{u}))
    have hcompat₂ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ K₁ =
        (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ K₂ := by
      rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₁₂_end]
    let f₁ : (Δ[n] : SSet.{u}) ⊗ Λ[2, 2] ⟶ E := hpo.desc K₁ K₂ hcompat₂
    let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
      (∂Δ[n] : SSet.{u}) ◁ stdSimplex.σ (0 : Fin 2) ≫ ∂Δ[n].ι ▷ Δ[1] ≫ K₁
    have hcompat : ∂Δ[n].ι ▷ (Λ[2, 2] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ Λ[2, 2].ι ≫ f₂ := by
      have hpo_bd := horn₂₂.isPushout.map (tensorLeft (∂Δ[n] : SSet.{u}))
      refine hpo_bd.hom_ext ?_ ?_
      · change (∂Δ[n] : SSet.{u}) ◁ horn₂₂.ι₀₂ ≫ ∂Δ[n].ι ▷ (Λ[2, 2] : SSet.{u}) ≫ f₁ =
          (∂Δ[n] : SSet.{u}) ◁ horn₂₂.ι₀₂ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 2].ι ≫ f₂
        rw [whisker_exchange_assoc, hpo.inl_desc]
        dsimp [f₂]
        rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₂.ι₀₂ ≫ Λ[2, 2].ι ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]
          exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp]
      · change (∂Δ[n] : SSet.{u}) ◁ horn₂₂.ι₁₂ ≫ ∂Δ[n].ι ▷ (Λ[2, 2] : SSet.{u}) ≫ f₁ =
          (∂Δ[n] : SSet.{u}) ◁ horn₂₂.ι₁₂ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 2].ι ≫ f₂
        rw [whisker_exchange_assoc, hpo.inr_desc, ← hKbd]
        dsimp [f₂]
        rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₂.ι₁₂ ≫ Λ[2, 2].ι ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]
          exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp]
    let b : (Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ B := fst _ _ ≫ σ ≫ q
    have hb₁ : f₁ ≫ q = Δ[n] ◁ Λ[2, 2].ι ≫ b := hpo.hom_ext
      (by rw [IsPushout.inl_desc_assoc, hK₁q]; simp [b, whiskerLeft_fst_assoc])
      (by rw [IsPushout.inr_desc_assoc, hK₂q, ← hq_eq]; simp [b, whiskerLeft_fst_assoc])
    have hb₂ : f₂ ≫ q = ∂Δ[n].ι ▷ Δ[2] ≫ b := by
      dsimp [f₂, b]
      rw [Category.assoc, Category.assoc, hK₁q, whiskerRight_fst_assoc, whiskerLeft_fst_assoc,
        whiskerRight_fst_assoc]
    obtain ⟨L, hL₁, hL₂, hLq⟩ :=
      lift_pushoutProduct_horn ∂Δ[n].ι (2 : Fin 3) f₁ f₂ hcompat b hb₁ hb₂
    apply hq.eq_of_fiberwiseRelBoundaryHomotopic
    rw [fiberwiseRelBoundaryHomotopic_iff]
    refine ⟨hbd, hq_eq, Δ[n] ◁ stdSimplex.δ (2 : Fin 3) ≫ L, ?_, ?_, ?_, ?_⟩
    · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← whiskerLeft_comp_assoc]
      have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ Λ[2, 2].ι := by
        rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inl_desc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK₁₀]
    · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← whiskerLeft_comp_assoc]
      have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂ ≫ Λ[2, 2].ι := by
        rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inr_desc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK₂₀]
    · rw [← whisker_exchange_assoc, hL₂]
      dsimp [f₂]
      rw [← whiskerLeft_comp_assoc]
      have hδσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
        stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδσ, whiskerLeft_comp_assoc, whisker_exchange_assoc]
      have hι₀ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ K₁ = fst _ _ ≫ σ := by
        rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK₁₀,
          ← Category.assoc, ← fstStdSimplexZeroIso_hom, (fstStdSimplexZeroIso _).inv_hom_id,
          Category.id_comp]
      rw [hι₀, whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
    · rw [Category.assoc, hLq]
      simp [b]
  have hrel_of_same_ι₀ {σ τ : Δ[n] ⟶ E} (hbd : ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ)
      (K₁ K₂ : Δ[n] ⊗ Δ[1] ⟶ E)
      (hK₁₁ : ι₁ ≫ K₁ = σ) (hK₂₁ : ι₁ ≫ K₂ = τ) (hK₁₂_start : ι₀ ≫ K₁ = ι₀ ≫ K₂)
      (hKbd : ∂Δ[n].ι ▷ Δ[1] ≫ K₁ = ∂Δ[n].ι ▷ Δ[1] ≫ K₂)
      (hK₁q : K₁ ≫ q = fst _ _ ≫ σ ≫ q) (hK₂q : K₂ ≫ q = fst _ _ ≫ τ ≫ q) :
      σ = τ := by
    have hq_eq : σ ≫ q = τ ≫ q := by
      have h1 : (ι₀ ≫ K₁) ≫ q = σ ≫ q := by rw [Category.assoc, hK₁q, ι₀_fst_assoc]
      have h2 : (ι₀ ≫ K₂) ≫ q = τ ≫ q := by rw [Category.assoc, hK₂q, ι₀_fst_assoc]
      rw [← h1, hK₁₂_start, h2]
    have hpo : IsPushout ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2))
        ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2))
        ((Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₁) ((Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₂) :=
      horn₂₀.isPushout.map (tensorLeft (Δ[n] : SSet.{u}))
    have hcompat₀ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ K₁ =
        (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ K₂ := by
      rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK₁₂_start]
    let f₁ : (Δ[n] : SSet.{u}) ⊗ Λ[2, 0] ⟶ E := hpo.desc K₁ K₂ hcompat₀
    let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
      (∂Δ[n] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2) ≫ ∂Δ[n].ι ▷ Δ[1] ≫ K₁
    have hcompat : ∂Δ[n].ι ▷ (Λ[2, 0] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ Λ[2, 0].ι ≫ f₂ := by
      have hpo_bd := horn₂₀.isPushout.map (tensorLeft (∂Δ[n] : SSet.{u}))
      refine hpo_bd.hom_ext ?_ ?_
      · change (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₁ ≫ ∂Δ[n].ι ▷ (Λ[2, 0] : SSet.{u}) ≫ f₁ =
          (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₁ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 0].ι ≫ f₂
        rw [whisker_exchange_assoc, hpo.inl_desc]
        dsimp [f₂]
        rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]
          exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp]
      · change (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₂ ≫ ∂Δ[n].ι ▷ (Λ[2, 0] : SSet.{u}) ≫ f₁ =
          (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₂ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 0].ι ≫ f₂
        rw [whisker_exchange_assoc, hpo.inr_desc, ← hKbd]
        dsimp [f₂]
        rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]
          exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp]
    let b : (Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ B := fst _ _ ≫ σ ≫ q
    have hb₁ : f₁ ≫ q = Δ[n] ◁ Λ[2, 0].ι ≫ b := hpo.hom_ext
      (by rw [IsPushout.inl_desc_assoc, hK₁q]; simp [b, whiskerLeft_fst_assoc])
      (by rw [IsPushout.inr_desc_assoc, hK₂q, ← hq_eq]; simp [b, whiskerLeft_fst_assoc])
    have hb₂ : f₂ ≫ q = ∂Δ[n].ι ▷ Δ[2] ≫ b := by
      dsimp [f₂, b]
      rw [Category.assoc, Category.assoc, hK₁q, whiskerRight_fst_assoc, whiskerLeft_fst_assoc,
        whiskerRight_fst_assoc]
    obtain ⟨L, hL₁, hL₂, hLq⟩ :=
      lift_pushoutProduct_horn ∂Δ[n].ι (0 : Fin 3) f₁ f₂ hcompat b hb₁ hb₂
    apply hq.eq_of_fiberwiseRelBoundaryHomotopic
    rw [fiberwiseRelBoundaryHomotopic_iff]
    refine ⟨hbd, hq_eq, Δ[n] ◁ stdSimplex.δ (0 : Fin 3) ≫ L, ?_, ?_, ?_, ?_⟩
    · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← whiskerLeft_comp_assoc]
      have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ Λ[2, 0].ι := by
        rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inl_desc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₁₁]
    · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← whiskerLeft_comp_assoc]
      have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ Λ[2, 0].ι := by
        rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inr_desc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₂₁]
    · rw [← whisker_exchange_assoc, hL₂]
      dsimp [f₂]
      rw [← whiskerLeft_comp_assoc]
      have hδσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδσ, whiskerLeft_comp_assoc, whisker_exchange_assoc]
      have hι₁ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ K₁ = fst _ _ ≫ σ := by
        rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₁₁,
          ← Category.assoc, ← fstStdSimplexZeroIso_hom, (fstStdSimplexZeroIso _).inv_hom_id,
          Category.id_comp]
      rw [hι₁, whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
    · rw [Category.assoc, hLq]
      simp [b]
  have hdim_lt : ∀ {Δ : SimplexCategory} (a : (∂Δ[n] : SSet.{u}).obj (op Δ)),
      (image (stdSimplex.objEquiv a.val)).len < n := by
    intro Δ a
    let θ := stdSimplex.objEquiv a.val
    by_contra hge
    push Not at hge
    have hinj : Function.Injective (image.ι θ).toOrderHom :=
      SimplexCategory.mono_iff_injective.1 inferInstance
    have hle : (image θ).len ≤ n := by
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at this
      omega
    have heq : (image θ).len = n := le_antisymm hle hge
    have hsurj_ι : Function.Surjective (image.ι θ).toOrderHom :=
      (Finite.injective_iff_surjective_of_equiv
        (finCongr (congrArg (· + 1) heq))).1 hinj
    have hsurj_e : Function.Surjective (factorThruImage θ).toOrderHom :=
      SimplexCategory.epi_iff_surjective.1 inferInstance
    exact a.property (by
      change Function.Surjective θ.toOrderHom
      rw [← image.fac θ]
      exact hsurj_ι.comp hsurj_e)
  have hι_mem : ∀ {Δ : SimplexCategory} (a : (∂Δ[n] : SSet.{u}).obj (op Δ)),
      stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv a.val)) ∈
        ∂Δ[n].obj (op (image (stdSimplex.objEquiv a.val))) := by
    intro Δ a hsurj_ι
    have hsurj_ι' : Function.Surjective (image.ι (stdSimplex.objEquiv a.val)).toOrderHom :=
      hsurj_ι
    have hsurj_e : Function.Surjective (factorThruImage (stdSimplex.objEquiv a.val)).toOrderHom :=
      SimplexCategory.epi_iff_surjective.1 inferInstance
    exact a.property (by
      change Function.Surjective (stdSimplex.objEquiv a.val).toOrderHom
      rw [← image.fac (stdSimplex.objEquiv a.val)]
      exact hsurj_ι'.comp hsurj_e)
  have hbd_lift (u : (∂Δ[n] : SSet.{u}) ⟶ E) : ∃ v : (∂Δ[n] : SSet.{u}) ⟶ E, v ≫ e = u := by
    have hbij_im {Δ : SimplexCategory} (a : (∂Δ[n] : SSet.{u}).obj (op Δ)) :
        Function.Bijective (e.app (op (image (stdSimplex.objEquiv a.val)))) :=
      ih _ (hdim_lt a)
    let liftIm {Δ : SimplexCategory} (a : (∂Δ[n] : SSet.{u}).obj (op Δ)) :
        E.obj (op (image (stdSimplex.objEquiv a.val))) :=
      (Equiv.ofBijective _ (hbij_im a)).symm
        (u.app (op (image (stdSimplex.objEquiv a.val))) ⟨_, hι_mem a⟩)
    have hliftIm_spec {Δ : SimplexCategory} (a : (∂Δ[n] : SSet.{u}).obj (op Δ)) :
        e.app _ (liftIm a) = u.app _ ⟨_, hι_mem a⟩ :=
      (Equiv.ofBijective _ (hbij_im a)).apply_symm_apply _
    let v : (∂Δ[n] : SSet.{u}) ⟶ E :=
      { app := fun Δ ↦ TypeCat.ofHom fun a ↦
          E.map (factorThruImage (stdSimplex.objEquiv a.val)).op (liftIm a)
        naturality := fun Δ₁ Δ₂ φ ↦ by
          ext a
          dsimp
          let θ := stdSimplex.objEquiv a.val
          let a' := (∂Δ[n] : SSet.{u}).map φ a
          have hθ' : stdSimplex.objEquiv a'.val = φ.unop ≫ θ := rfl
          let k : image (stdSimplex.objEquiv a'.val) ⟶ image θ :=
            image.lift
              { I := image θ
                m := image.ι θ
                e := φ.unop ≫ factorThruImage θ
                fac := by rw [Category.assoc, image.fac]; exact hθ'.symm }
          have hkm : k ≫ image.ι θ = image.ι (stdSimplex.objEquiv a'.val) := image.lift_fac _
          have hek : factorThruImage (stdSimplex.objEquiv a'.val) ≫ k =
              φ.unop ≫ factorThruImage θ := by
            rw [← cancel_mono (image.ι θ), Category.assoc, hkm, image.fac, Category.assoc,
              image.fac]
            exact hθ'.symm
          have hk_lift : E.map k.op (liftIm a) = liftIm a' := by
            apply (hbij_im a').1
            have hnat := ConcreteCategory.congr_hom (e.naturality k.op) (liftIm a)
            have hunat := ConcreteCategory.congr_hom (u.naturality k.op) ⟨_, hι_mem a⟩
            have hmk : (∂Δ[n] : SSet.{u}).map k.op ⟨_, hι_mem a⟩ = ⟨_, hι_mem a'⟩ := by
              apply Subtype.ext
              apply stdSimplex.objEquiv.injective
              exact hkm
            rw [hliftIm_spec a']
            change (E.map k.op ≫ e.app _) (liftIm a) = _
            rw [hnat, ConcreteCategory.comp_apply, hliftIm_spec a]
            have hu' : E.map k.op (u.app _ ⟨_, hι_mem a⟩) =
                u.app _ ((∂Δ[n] : SSet.{u}).map k.op ⟨_, hι_mem a⟩) := by
              simpa [ConcreteCategory.comp_apply] using hunat.symm
            rw [hu', hmk]
          change E.map (factorThruImage (stdSimplex.objEquiv a'.val)).op (liftIm a') =
            E.map φ (E.map (factorThruImage θ).op (liftIm a))
          symm
          have hop : (factorThruImage θ).op ≫ φ =
              k.op ≫ (factorThruImage (stdSimplex.objEquiv a'.val)).op :=
            Quiver.Hom.unop_inj hek.symm
          rw [← ConcreteCategory.comp_apply, ← E.map_comp, hop, E.map_comp,
            ConcreteCategory.comp_apply, hk_lift] }
    refine ⟨v, ?_⟩
    ext Δ a
    dsimp [v]
    have hnat : e.app Δ (E.map (factorThruImage (stdSimplex.objEquiv a.val)).op (liftIm a)) =
        E.map (factorThruImage (stdSimplex.objEquiv a.val)).op (e.app _ (liftIm a)) := by
      simp
    have hunat : E.map (factorThruImage (stdSimplex.objEquiv a.val)).op (u.app _ ⟨_, hι_mem a⟩) =
        u.app Δ ((∂Δ[n] : SSet.{u}).map (factorThruImage (stdSimplex.objEquiv a.val)).op
          ⟨_, hι_mem a⟩) := by
      simpa [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom
          (u.naturality (factorThruImage (stdSimplex.objEquiv a.val)).op).symm ⟨_, hι_mem a⟩
    have ha_eq : (∂Δ[n] : SSet.{u}).map (factorThruImage (stdSimplex.objEquiv a.val)).op
        ⟨_, hι_mem a⟩ = a := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      change factorThruImage (stdSimplex.objEquiv a.val) ≫ image.ι (stdSimplex.objEquiv a.val) =
        stdSimplex.objEquiv a.val
      exact image.fac _
    change e.app Δ (E.map (factorThruImage (stdSimplex.objEquiv a.val)).op (liftIm a)) = u.app Δ a
    rw [hnat, hliftIm_spec a, hunat, ha_eq]
  have hbd_inj {u₁ u₂ : (∂Δ[n] : SSet.{u}) ⟶ E} (hu : u₁ ≫ e = u₂ ≫ e) : u₁ = u₂ := by
    ext Δ a
    let θ := stdSimplex.objEquiv a.val
    let a₀ : (∂Δ[n] : SSet.{u}).obj (op (image θ)) := ⟨_, hι_mem a⟩
    have ha_eq : (∂Δ[n] : SSet.{u}).map (factorThruImage θ).op a₀ = a := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      change factorThruImage θ ≫ image.ι θ = θ
      exact image.fac _
    have h0 : u₁.app _ a₀ = u₂.app _ a₀ := (ih _ (hdim_lt a)).1
      (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op (image θ))) a₀)
    have hn₁ : u₁.app Δ ((∂Δ[n] : SSet.{u}).map (factorThruImage θ).op a₀) =
        E.map (factorThruImage θ).op (u₁.app _ a₀) := by
      simpa [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (u₁.naturality (factorThruImage θ).op) a₀
    have hn₂ : u₂.app Δ ((∂Δ[n] : SSet.{u}).map (factorThruImage θ).op a₀) =
        E.map (factorThruImage θ).op (u₂.app _ a₀) := by
      simpa [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (u₂.naturality (factorThruImage θ).op) a₀
    change u₁.app Δ a = u₂.app Δ a
    rw [← ha_eq, hn₁, hn₂, h0]
  constructor
  · intro x y hxy
    let σ := yonedaEquiv.symm x
    let τ := yonedaEquiv.symm y
    have hσe : σ ≫ e = τ ≫ e := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxy
    have hbd : ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ :=
      hbd_inj (by rw [Category.assoc, Category.assoc, hσe])
    have heq_στ : σ = τ :=
      hrel_of_same_ι₁ hbd (σ ▷ Δ[1] ≫ H) (τ ▷ Δ[1] ≫ H)
        (by rw [ι₀_comp_assoc, hH₀, Category.comp_id])
        (by rw [ι₀_comp_assoc, hH₀, Category.comp_id])
        (by rw [ι₁_comp_assoc, ι₁_comp_assoc, hH₁, hσe])
        (by rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hbd])
        (by rw [Category.assoc, hHq, whiskerRight_fst_assoc])
        (by rw [Category.assoc, hHq, whiskerRight_fst_assoc])
    exact yonedaEquiv.symm.injective heq_στ
  · intro y
    let σ_y := yonedaEquiv.symm y
    obtain ⟨u₀, hu₀⟩ := hbd_lift (∂Δ[n].ι ≫ σ_y)
    let f₁ : (Δ[n] : SSet.{u}) ⊗ (Λ[1, 1] : SSet.{u}) ⟶ E := fst _ _ ≫ σ_y
    let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ E := u₀ ▷ Δ[1] ≫ H
    have : IsIso (horn.ι.{u} (1 : Fin 2) 0 (by decide)) := horn.isIso_ι_one 1 0 (by decide)
    have he₁_ι : horn.ι.{u} (1 : Fin 2) 0 (by decide) ≫ Λ[1, 1].ι = stdSimplex.δ (0 : Fin 2) :=
      horn.ι_ι 1 0 (by decide)
    have hcompat : ∂Δ[n].ι ▷ (Λ[1, 1] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ Λ[1, 1].ι ≫ f₂ := by
      rw [← cancel_epi ((∂Δ[n] : SSet.{u}) ◁ horn.ι (1 : Fin 2) 0 (by decide)),
        whisker_exchange_assoc, ← whiskerLeft_comp_assoc, he₁_ι,
        ← cancel_epi (fstStdSimplexZeroIso (∂Δ[n] : SSet.{u})).inv,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc]
      dsimp [f₁, f₂]
      rw [whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
        ← Category.assoc (fstStdSimplexZeroIso _).inv, ← fstStdSimplexZeroIso_hom,
        (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp,
        ι₁_comp_assoc, hH₁, hu₀]
    let b : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ B := fst _ _ ≫ σ_y ≫ q
    have hb₁ : f₁ ≫ q = Δ[n] ◁ Λ[1, 1].ι ≫ b := by
      dsimp [f₁, b]; rw [Category.assoc, whiskerLeft_fst_assoc]
    have hb₂ : f₂ ≫ q = ∂Δ[n].ι ▷ Δ[1] ≫ b := by
      dsimp [f₂, b]
      rw [Category.assoc, hHq, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
      have huq : u₀ ≫ q = ∂Δ[n].ι ≫ σ_y ≫ q := by
        calc u₀ ≫ q = u₀ ≫ e ≫ q := by rw [heq]
          _ = (u₀ ≫ e) ≫ q := (Category.assoc _ _ _).symm
          _ = ∂Δ[n].ι ≫ σ_y ≫ q := by rw [hu₀, Category.assoc]
      rw [huq]
    obtain ⟨K, hK₁, hK₂, hKq⟩ :=
      lift_pushoutProduct_horn ∂Δ[n].ι (1 : Fin 2) f₁ f₂ hcompat b hb₁ hb₂
    have hK_end : ι₁ ≫ K = σ_y := by
      rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc,
        ← he₁_ι, whiskerLeft_comp_assoc, hK₁]
      dsimp [f₁]
      rw [whiskerLeft_fst_assoc, ← Category.assoc, ← fstStdSimplexZeroIso_hom,
        (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp]
    let σ_x : Δ[n] ⟶ E := ι₀ ≫ K
    have hbd_x : ∂Δ[n].ι ≫ σ_x = u₀ := by
      dsimp [σ_x]
      rw [← ι₀_comp_assoc, hK₂]
      dsimp [f₂]
      rw [ι₀_comp_assoc, hH₀, Category.comp_id]
    have hbd_xe : ∂Δ[n].ι ≫ (σ_x ≫ e) = ∂Δ[n].ι ≫ σ_y := by
      rw [← Category.assoc, hbd_x, hu₀]
    have hxe_eq : σ_x ≫ e = σ_y :=
      hrel_of_same_ι₀ hbd_xe (σ_x ▷ Δ[1] ≫ H) K
        (by rw [ι₁_comp_assoc, hH₁])
        hK_end
        (by rw [ι₀_comp_assoc, hH₀, Category.comp_id])
        (by rw [← comp_whiskerRight_assoc, hbd_x, hK₂])
        (by
          rw [Category.assoc, hHq, whiskerRight_fst_assoc]
          have hqxe : (σ_x ≫ e) ≫ q = σ_x ≫ q := by rw [Category.assoc, heq]
          rw [hqxe])
        hKq
    refine ⟨yonedaEquiv σ_x, ?_⟩
    rw [← yonedaEquiv_comp, hxe_eq, Equiv.apply_symm_apply]

/-! ### 2. Triviality of Minimal Kan Fibrations over `Δ[n]` -/

/-- The canonical vertex `0` of `Δ[n]`. -/
abbrev stdSimplexVertexZero (n : ℕ) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (⦋0⦌.const ⦋n⦌ 0)

private lemma stdSimplexVertexZero_eq (n : ℕ) :
    stdSimplexVertexZero.{u} n = stdSimplex.obj₀Equiv.symm 0 := by
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  rfl

/-- If `q : M ⟶ B` is a minimal Kan fibration, then for any vertex `b : B _⦋0⦌` and any
`X : SSet.{u}`, the projection `snd (fiber q b) X : fiber q b ⊗ X ⟶ X` is a minimal Kan
fibration. -/
theorem isMinFib_snd_fiber {M B : SSet.{u}} {q : M ⟶ B} (hq : IsMinimalFibration q)
    (b : B _⦋0⦌) (X : SSet.{u}) :
    IsMinimalFibration (snd (fiber q b : SSet.{u}) X) := by
  have hminF : IsMinimalKanComplex (fiber q b : SSet.{u}) :=
    fiber.isMinimalKanComplex q b
  have hmin0 : IsMinimalFibration (stdSimplex.isTerminalObj₀.from (fiber q b : SSet.{u})) :=
    (isMinimalKanComplex_iff_isMinimalFibration_to_stdSimplex_zero _).1 hminF
  have hpb : IsPullback (fst (fiber q b : SSet.{u}) X) (snd (fiber q b : SSet.{u}) X)
      (stdSimplex.isTerminalObj₀.from (fiber q b : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from X) :=
    { w := stdSimplex.isTerminalObj₀.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ CartesianMonoidalCategory.lift s.fst s.snd)
        (fun _ ↦ CartesianMonoidalCategory.lift_fst _ _)
        (fun _ ↦ CartesianMonoidalCategory.lift_snd _ _)
        (fun s m h₁ h₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · simpa using h₁
          · simpa using h₂)⟩ }
  exact hmin0.of_isPullback hpb

/-- **Triviality of Minimal Kan Fibrations over `Δ[n]`.**
Every minimal Kan fibration `q : M ⟶ Δ[n]` is isomorphic over `Δ[n]` to the trivial projection
`snd : (fiber q v₀) ⊗ Δ[n] ⟶ Δ[n]`. -/
theorem trivial_minimal_fibration_over_stdSimplex {n : ℕ} {M : SSet.{u}} (q : M ⟶ Δ[n])
    (hq : IsMinimalFibration q) :
    ∃ φ : (fiber q (stdSimplexVertexZero n) : SSet.{u}) ⊗ Δ[n] ≅ M,
      φ.hom ≫ q = snd _ _ := by
  have : Fibration q := hq.toFibration
  let v₀ := stdSimplexVertexZero n
  let F := fiber q v₀
  have hF_const : F.ι ≫ q = const v₀ :=
    (range_le_fiber_iff F.ι q v₀).1 (by simp [F])
  let c := stdSimplex.contraction.{u} n
  have hc₀ : ι₀ ≫ c.h = const v₀ := c.h₀.trans (congrArg const (stdSimplexVertexZero_eq n).symm)
  have hc₁ : ι₁ ≫ c.h = 𝟙 (Δ[n] : SSet.{u}) := c.h₁
  -- Step 1: lift `G : (F ⊗ Δ[n]) ⊗ Δ[1] ⟶ M` starting at `fst ≫ F.ι` over `snd ▷ Δ[1] ≫ c.h`.
  have hanod₀ : anodyneExtensions (((F : SSet.{u}) ⊗ Δ[n]) ◁ Λ[1, 0].ι) :=
    (anodyneExtensions.horn_ι (0 : Fin 2)).whiskerLeft _
  have : HasLiftingProperty (((F : SSet.{u}) ⊗ Δ[n]) ◁ Λ[1, 0].ι) q :=
    hanod₀ q ((modelCategoryQuillen.fibration_iff q).1 inferInstance)
  let topG : ((F : SSet.{u}) ⊗ Δ[n]) ⊗ Λ[1, 0] ⟶ M := fst _ _ ≫ fst _ _ ≫ F.ι
  let botG : ((F : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1] ⟶ Δ[n] :=
    snd (F : SSet.{u}) Δ[n] ▷ Δ[1] ≫ c.h
  have : IsIso (horn.ι.{u} (0 : Fin 2) 1 (by decide)) := horn.isIso_ι_one 0 1 (by decide)
  have he₀_ι : horn.ι.{u} (0 : Fin 2) 1 (by decide) ≫ Λ[1, 0].ι = stdSimplex.δ (1 : Fin 2) :=
    horn.ι_ι 0 1 (by decide)
  have hsqG : CommSq topG (((F : SSet.{u}) ⊗ Δ[n]) ◁ Λ[1, 0].ι) q botG := ⟨by
    rw [← cancel_epi (((F : SSet.{u}) ⊗ Δ[n]) ◁ horn.ι (0 : Fin 2) 1 (by decide)),
      ← whiskerLeft_comp_assoc, he₀_ι,
      ← cancel_epi (fstStdSimplexZeroIso ((F : SSet.{u}) ⊗ Δ[n])).inv,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc]
    dsimp [topG, botG]
    rw [Category.assoc, Category.assoc, whiskerLeft_fst_assoc,
      ← Category.assoc (fstStdSimplexZeroIso _).inv, ← fstStdSimplexZeroIso_hom,
      (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp, hF_const,
      ι₀_comp_assoc, hc₀]
    ext Δ p; rfl⟩
  let G : ((F : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1] ⟶ M := hsqG.lift
  have hG₀ : ι₀ ≫ G = fst _ _ ≫ F.ι := by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← he₀_ι,
      whiskerLeft_comp_assoc, hsqG.fac_left]
    dsimp [topG]
    rw [whiskerLeft_fst_assoc, ← Category.assoc, ← fstStdSimplexZeroIso_hom,
      (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp]
  have hGq : G ≫ q = snd _ _ ▷ Δ[1] ≫ c.h := hsqG.fac_right
  let φ : (F : SSet.{u}) ⊗ Δ[n] ⟶ M := ι₁ ≫ G
  have hφq : φ ≫ q = snd _ _ := by
    dsimp [φ]
    rw [Category.assoc, hGq, ι₁_comp_assoc, hc₁, Category.comp_id]
  -- Step 2: lift `K : M ⊗ Δ[1] ⟶ M` ending at `𝟙 M` over `q ▷ Δ[1] ≫ c.h`.
  have hanod₁ : anodyneExtensions (M ◁ Λ[1, 1].ι) :=
    (anodyneExtensions.horn_ι (1 : Fin 2)).whiskerLeft M
  have : HasLiftingProperty (M ◁ Λ[1, 1].ι) q :=
    hanod₁ q ((modelCategoryQuillen.fibration_iff q).1 inferInstance)
  let topK : M ⊗ Λ[1, 1] ⟶ M := fst _ _
  let botK : M ⊗ Δ[1] ⟶ Δ[n] := q ▷ Δ[1] ≫ c.h
  have : IsIso (horn.ι.{u} (1 : Fin 2) 0 (by decide)) := horn.isIso_ι_one 1 0 (by decide)
  have he₁_ι : horn.ι.{u} (1 : Fin 2) 0 (by decide) ≫ Λ[1, 1].ι = stdSimplex.δ (0 : Fin 2) :=
    horn.ι_ι 1 0 (by decide)
  have hsqK : CommSq topK (M ◁ Λ[1, 1].ι) q botK := ⟨by
    rw [← cancel_epi (M ◁ horn.ι (1 : Fin 2) 0 (by decide)), ← whiskerLeft_comp_assoc, he₁_ι,
      ← cancel_epi (fstStdSimplexZeroIso M).inv,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc]
    dsimp [topK, botK]
    rw [whiskerLeft_fst_assoc, ← Category.assoc (fstStdSimplexZeroIso _).inv,
      ← fstStdSimplexZeroIso_hom, (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp,
      ι₁_comp_assoc, hc₁, Category.comp_id]⟩
  let K : M ⊗ Δ[1] ⟶ M := hsqK.lift
  have hK₁ : ι₁ ≫ K = 𝟙 M := by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← he₁_ι,
      whiskerLeft_comp_assoc, hsqK.fac_left]
    dsimp [topK]
    rw [whiskerLeft_fst, ← fstStdSimplexZeroIso_hom, (fstStdSimplexZeroIso _).inv_hom_id]
  have hKq : K ≫ q = q ▷ Δ[1] ≫ c.h := hsqK.fac_right
  have hK₀_fib : Subcomplex.range (ι₀ ≫ K) ≤ F := by
    rw [range_le_fiber_iff, Category.assoc, hKq, ι₀_comp_assoc, hc₀]
    ext Δ p; rfl
  let rM : M ⟶ F := Subcomplex.lift (ι₀ ≫ K) hK₀_fib
  have hrM_ι : rM ≫ F.ι = ι₀ ≫ K := Subcomplex.lift_ι _ _
  let ψ : M ⟶ (F : SSet.{u}) ⊗ Δ[n] := CartesianMonoidalCategory.lift rM q
  have hψq : ψ ≫ snd _ _ = q := CartesianMonoidalCategory.lift_snd _ _
  -- Step 3: `ψ ≫ φ` is fiberwise homotopic to `𝟙 M` over `Δ[n]` (via `horn₂₀`), hence an iso!
  have hiso_ψφ : IsIso (ψ ≫ φ) := by
    have hpo : IsPushout (M ◁ stdSimplex.δ (1 : Fin 2)) (M ◁ stdSimplex.δ (1 : Fin 2))
        (M ◁ horn₂₀.ι₀₁) (M ◁ horn₂₀.ι₀₂) :=
      horn₂₀.isPushout.map (tensorLeft M)
    let G' : M ⊗ Δ[1] ⟶ M := ψ ▷ Δ[1] ≫ G
    have hG'₀ : ι₀ ≫ G' = ι₀ ≫ K := by
      dsimp [G']
      rw [ι₀_comp_assoc, hG₀, ← Category.assoc, CartesianMonoidalCategory.lift_fst, hrM_ι]
    have hG'₁ : ι₁ ≫ G' = ψ ≫ φ := by
      dsimp [G', φ]; rw [ι₁_comp_assoc]
    have hG'q : G' ≫ q = q ▷ Δ[1] ≫ c.h := by
      dsimp [G']
      rw [Category.assoc, hGq, ← comp_whiskerRight_assoc, hψq]
    have hcompat₀ : M ◁ stdSimplex.δ (1 : Fin 2) ≫ K = M ◁ stdSimplex.δ (1 : Fin 2) ≫ G' := by
      rw [← cancel_epi (fstStdSimplexZeroIso M).inv,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hG'₀]
    let f₁ : M ⊗ Λ[2, 0] ⟶ M := hpo.desc K G' hcompat₀
    let bot : M ⊗ Δ[2] ⟶ Δ[n] :=
      q ▷ Δ[2] ≫ Δ[n] ◁ stdSimplex.σ (1 : Fin 2) ≫ c.h
    have hanod20 : anodyneExtensions (M ◁ Λ[2, 0].ι) :=
      (anodyneExtensions.horn_ι (0 : Fin 3)).whiskerLeft M
    have : HasLiftingProperty (M ◁ Λ[2, 0].ι) q :=
      hanod20 q ((modelCategoryQuillen.fibration_iff q).1 inferInstance)
    have hsq : CommSq f₁ (M ◁ Λ[2, 0].ι) q bot := ⟨hpo.hom_ext
      (by
        rw [IsPushout.inl_desc_assoc, hKq, ← whiskerLeft_comp_assoc]
        dsimp [bot]
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]; exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp])
      (by
        rw [IsPushout.inr_desc_assoc, hG'q, ← whiskerLeft_comp_assoc]
        dsimp [bot]
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]; exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp])⟩
    let H_M : M ⊗ Δ[1] ⟶ M := M ◁ stdSimplex.δ (0 : Fin 3) ≫ hsq.lift
    refine isIso_of_fiberwiseHomotopic_id hq (ψ ≫ φ) (by rw [Category.assoc, hφq, hψq]) H_M ?_ ?_ ?_
    · dsimp [H_M]
      rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← whiskerLeft_comp_assoc]
      have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ Λ[2, 0].ι := by
        rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hsq.fac_left, hpo.inl_desc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₁]
    · dsimp [H_M]
      rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← whiskerLeft_comp_assoc]
      have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ Λ[2, 0].ι := by
        rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hsq.fac_left, hpo.inr_desc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hG'₁]
    · dsimp [H_M]
      rw [Category.assoc, hsq.fac_right]
      dsimp [bot]
      rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
      have hδσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδσ, whiskerLeft_comp_assoc]
      have hι₁ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ c.h =
          fst Δ[n] Δ[0] := by
        rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hc₁,
          ← fstStdSimplexZeroIso_hom, (fstStdSimplexZeroIso _).inv_hom_id]
      rw [hι₁, whiskerLeft_fst, whiskerRight_fst]
  -- Step 4: `φ ≫ ψ` is fiberwise homotopic to `𝟙 (F ⊗ Δ[n])` over `Δ[n]` (via `horn₂₂`), hence iso!
  have hiso_φψ : IsIso (φ ≫ ψ) := by
    let P := (F : SSet.{u}) ⊗ Δ[n]
    have hpo : IsPushout (P ◁ stdSimplex.δ (0 : Fin 2)) (P ◁ stdSimplex.δ (0 : Fin 2))
        (P ◁ horn₂₂.ι₀₂) (P ◁ horn₂₂.ι₁₂) :=
      horn₂₂.isPushout.map (tensorLeft P)
    let K' : P ⊗ Δ[1] ⟶ M := φ ▷ Δ[1] ≫ K
    have hK'₀ : ι₀ ≫ K' = φ ≫ rM ≫ F.ι := by
      dsimp [K']; rw [ι₀_comp_assoc, hrM_ι]
    have hK'₁ : ι₁ ≫ K' = φ := by
      dsimp [K']; rw [ι₁_comp_assoc, hK₁, Category.comp_id]
    have hK'q : K' ≫ q = snd _ _ ▷ Δ[1] ≫ c.h := by
      dsimp [K']; rw [Category.assoc, hKq, ← comp_whiskerRight_assoc, hφq]
    have hcompat₂ : P ◁ stdSimplex.δ (0 : Fin 2) ≫ G = P ◁ stdSimplex.δ (0 : Fin 2) ≫ K' := by
      rw [← cancel_epi (fstStdSimplexZeroIso P).inv,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK'₁]
    let f₁ : P ⊗ Λ[2, 2] ⟶ M := hpo.desc G K' hcompat₂
    let bot : P ⊗ Δ[2] ⟶ Δ[n] :=
      snd (F : SSet.{u}) Δ[n] ▷ Δ[2] ≫ Δ[n] ◁ stdSimplex.σ (0 : Fin 2) ≫ c.h
    have hanod22 : anodyneExtensions (P ◁ Λ[2, 2].ι) :=
      (anodyneExtensions.horn_ι (2 : Fin 3)).whiskerLeft P
    have : HasLiftingProperty (P ◁ Λ[2, 2].ι) q :=
      hanod22 q ((modelCategoryQuillen.fibration_iff q).1 inferInstance)
    have hsq : CommSq f₁ (P ◁ Λ[2, 2].ι) q bot := ⟨hpo.hom_ext
      (by
        rw [IsPushout.inl_desc_assoc, hGq, ← whiskerLeft_comp_assoc]
        dsimp [bot]
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₂.ι₀₂ ≫ Λ[2, 2].ι ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]; exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp])
      (by
        rw [IsPushout.inr_desc_assoc, hK'q, ← whiskerLeft_comp_assoc]
        dsimp [bot]
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
        have hδσ : horn₂₂.ι₁₂ ≫ Λ[2, 2].ι ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
          rw [horn.ι_ι_assoc]; exact stdSimplex_map_comp_eq_id _ _ (by decide)
        rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp])⟩
    let L₀₁ : P ⊗ Δ[1] ⟶ M := P ◁ stdSimplex.δ (2 : Fin 3) ≫ hsq.lift
    have hL₀₁_fib : Subcomplex.range L₀₁ ≤ F := by
      rw [range_le_fiber_iff]
      dsimp [L₀₁]
      rw [Category.assoc, hsq.fac_right]
      dsimp [bot]
      rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
      have hδσ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
        stdSimplex_map_comp_eq _ _ _ _ (by decide)
      rw [hδσ, whiskerLeft_comp_assoc]
      have hι₀ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ c.h =
          fst Δ[n] Δ[0] ≫ const v₀ := by
        rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hc₀,
          ← Category.assoc, ← fstStdSimplexZeroIso_hom, (fstStdSimplexZeroIso _).inv_hom_id,
          Category.id_comp]
      rw [hι₀]
      ext Δ p; rfl
    let H_F : P ⊗ Δ[1] ⟶ F := Subcomplex.lift L₀₁ hL₀₁_fib
    let H_P : P ⊗ Δ[1] ⟶ P :=
      CartesianMonoidalCategory.lift H_F (fst P Δ[1] ≫ snd (F : SSet.{u}) Δ[n])
    refine isIso_of_fiberwiseHomotopic_id (isMinFib_snd_fiber hq v₀ Δ[n]) (φ ≫ ψ)
      (by rw [Category.assoc, hψq, hφq]) H_P ?_ ?_ (CartesianMonoidalCategory.lift_snd _ _)
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← cancel_mono F.ι, Category.assoc,
          Subcomplex.lift_ι, Category.id_comp]
        dsimp [L₀₁]
        rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← whiskerLeft_comp_assoc]
        have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ Λ[2, 2].ι := by
          rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
        rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hsq.fac_left, hpo.inl_desc,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hG₀]
      · dsimp [H_P]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ι₀_fst_assoc, Category.id_comp]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst, ← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι]
        dsimp [L₀₁]
        rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc,
          ← whiskerLeft_comp_assoc]
        have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂ ≫ Λ[2, 2].ι := by
          rw [horn.ι_ι]; exact stdSimplex_map_comp_eq _ _ _ _ (by decide)
        rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hsq.fac_left, hpo.inr_desc,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK'₀]
        simp [φ, Category.assoc]
      · dsimp [H_P]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ι₁_fst_assoc, Category.assoc,
          hψq, hφq]
  have hiso_φ : IsIso φ :=
    ⟨ψ ≫ inv (φ ≫ ψ),
      by rw [← Category.assoc, IsIso.hom_inv_id],
      by
        rw [← cancel_epi (ψ ≫ φ), Category.comp_id, Category.assoc]
        calc ψ ≫ φ ≫ (ψ ≫ inv (φ ≫ ψ)) ≫ φ
            = ψ ≫ ((φ ≫ ψ) ≫ inv (φ ≫ ψ)) ≫ φ := by simp only [Category.assoc]
          _ = ψ ≫ φ := by rw [IsIso.hom_inv_id, Category.id_comp]⟩
  exact ⟨@asIso _ _ _ _ φ hiso_φ, hφq⟩

/-! ### 3. Pullbacks of Minimal Fibrations and Realization as Locally Trivial Bundles -/

/-- For any minimal Kan fibration `q : M ⟶ B` and any simplex `σ : Δ[n] ⟶ B`, the pullback of
`q` along `σ` is isomorphic over `Δ[n]` to `F ⊗ Δ[n] ⟶ Δ[n]` where `F` is the fiber of `q` over
the `0`-th vertex of `σ`. -/
theorem exists_trivialization_pullback_stdSimplex {M B : SSet.{u}} (q : M ⟶ B)
    (hq : IsMinimalFibration q) {n : ℕ} (σ : Δ[n] ⟶ B) :
    let b₀ : B _⦋0⦌ := σ.app (op ⦋0⦌) (stdSimplexVertexZero n)
    ∃ φ : (fiber q b₀ : SSet.{u}) ⊗ Δ[n] ≅ pullback q σ,
      φ.hom ≫ pullback.snd q σ = snd _ _ := by
  intro b₀
  have hmin_pb : IsMinimalFibration (pullback.snd q σ) :=
    hq.of_isPullback (IsPullback.of_hasPullback q σ)
  obtain ⟨φ₀, hφ₀⟩ := trivial_minimal_fibration_over_stdSimplex (pullback.snd q σ) hmin_pb
  let Fpb := fiber (pullback.snd q σ) (stdSimplexVertexZero n)
  let Fq := fiber q b₀
  have hto_range : Subcomplex.range (Fpb.ι ≫ pullback.fst q σ) ≤ Fq := by
    rw [range_le_fiber_iff, Category.assoc, pullback.condition, ← Category.assoc]
    have hpb : Fpb.ι ≫ pullback.snd q σ = const (stdSimplexVertexZero n) :=
      (range_le_fiber_iff Fpb.ι (pullback.snd q σ) (stdSimplexVertexZero n)).1 (by simp [Fpb])
    rw [hpb]
    ext Δ p
    exact ConcreteCategory.congr_hom (σ.naturality (Δ.unop.const ⦋0⦌ 0).op) (stdSimplexVertexZero n)
  let e_inv : (Fpb : SSet.{u}) ⟶ Fq := Subcomplex.lift (Fpb.ι ≫ pullback.fst q σ) hto_range
  have hlift_pb_cond : Fq.ι ≫ q = const (stdSimplexVertexZero n) ≫ σ := by
    have hFq : Fq.ι ≫ q = const b₀ := (range_le_fiber_iff Fq.ι q b₀).1 (by simp [Fq])
    rw [hFq]
    ext Δ p
    exact (ConcreteCategory.congr_hom (σ.naturality (Δ.unop.const ⦋0⦌ 0).op)
      (stdSimplexVertexZero n)).symm
  let pb_map : (Fq : SSet.{u}) ⟶ pullback q σ :=
    pullback.lift Fq.ι (const (stdSimplexVertexZero n)) hlift_pb_cond
  have hpb_range : Subcomplex.range pb_map ≤ Fpb := by
    rw [range_le_fiber_iff]
    exact pullback.lift_snd _ _ _
  let e_hom : (Fq : SSet.{u}) ⟶ Fpb := Subcomplex.lift pb_map hpb_range
  let e : (Fq : SSet.{u}) ≅ Fpb :=
    { hom := e_hom
      inv := e_inv
      hom_inv_id := by
        rw [← cancel_mono Fq.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
          Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono Fpb.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
        · rw [Category.assoc, pullback.lift_snd]
          have hpb : Fpb.ι ≫ pullback.snd q σ = const (stdSimplexVertexZero n) :=
            (range_le_fiber_iff Fpb.ι (pullback.snd q σ) (stdSimplexVertexZero n)).1 (by simp [Fpb])
          rw [hpb]
          ext Δ p; rfl }
  refine ⟨(e ⊗ᵢ Iso.refl Δ[n]) ≪≫ φ₀, ?_⟩
  dsimp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  rw [Category.assoc, hφ₀]
  exact whiskerRight_snd e.hom Δ[n]

/-- **Geometric Realization Trivialization over Every Simplex.**
For any minimal Kan fibration `q : M ⟶ B` and any simplex `σ : Δ[n] ⟶ B` with `0`-th vertex `b₀`,
there exists an isomorphism `e : |fiber q b₀| ⊗ |Δ[n]| ≅ |pullback q σ|` over `|Δ[n]|`. -/
theorem exists_trivialization_toTop_pullback_stdSimplex {M B : SSet.{u}} (q : M ⟶ B)
    (hq : IsMinimalFibration q) {n : ℕ} (σ : Δ[n] ⟶ B) :
    let b₀ : B _⦋0⦌ := σ.app (op ⦋0⦌) (stdSimplexVertexZero n)
    ∃ (e : |(fiber q b₀ : SSet.{u})| ⊗ |(Δ[n] : SSet.{u})| ≅ |pullback q σ|),
      e.hom ≫ toTop.map (pullback.snd q σ) = snd _ _ ∧
      e.hom ≫ toTop.map (pullback.fst q σ) ≫ toTop.map q = snd _ _ ≫ toTop.map σ := by
  intro b₀
  obtain ⟨φ, hφ⟩ := exists_trivialization_pullback_stdSimplex q hq σ
  have : IsIso (toTopProdComparison (Δ[n] : SSet.{u}) (fiber q b₀ : SSet.{u})) :=
    isIso_toTopProdComparison_of_finite Δ[n] (fiber q b₀ : SSet.{u})
  let prodIso := asIso (toTopProdComparison (Δ[n] : SSet.{u}) (fiber q b₀ : SSet.{u}))
  let swapIso : |(fiber q b₀ : SSet.{u})| ⊗ |(Δ[n] : SSet.{u})| ≅
      |(fiber q b₀ : SSet.{u}) ⊗ Δ[n]| :=
    (β_ _ _) ≪≫ prodIso.symm ≪≫ toTop.mapIso (β_ Δ[n] (fiber q b₀ : SSet.{u}))
  have hswap_snd : swapIso.hom ≫ toTop.map (snd (fiber q b₀ : SSet.{u}) Δ[n]) =
      snd |(fiber q b₀ : SSet.{u})| |(Δ[n] : SSet.{u})| := by
    dsimp [swapIso]
    rw [Category.assoc, Category.assoc, ← toTop.map_comp]
    have hβ : (β_ (Δ[n] : SSet.{u}) (fiber q b₀ : SSet.{u})).hom ≫
        snd (fiber q b₀ : SSet.{u}) Δ[n] = fst Δ[n] (fiber q b₀ : SSet.{u}) := by simp
    rw [hβ, ← toTopProdComparison_fst]
    change (β_ _ _).hom ≫ prodIso.inv ≫ prodIso.hom ≫ fst _ _ = snd _ _
    rw [Iso.inv_hom_id_assoc]
    simp
  refine ⟨swapIso ≪≫ toTop.mapIso φ, ?_, ?_⟩
  · dsimp
    rw [Category.assoc, ← toTop.map_comp, hφ, hswap_snd]
  · dsimp
    rw [Category.assoc, ← toTop.map_comp, pullback.condition, toTop.map_comp,
      ← Category.assoc (toTop.map φ.hom), ← toTop.map_comp, hφ, ← Category.assoc, hswap_snd]

end SSet
