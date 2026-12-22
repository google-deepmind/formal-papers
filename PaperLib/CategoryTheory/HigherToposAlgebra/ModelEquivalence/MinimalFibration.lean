module

public import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Existence of Minimal Kan Fibrations as Strong Fiberwise Deformation Retracts

This module proves Quillen's theorem that every Kan fibration `p : E ⟶ B` contains a subcomplex
`M : E.Subcomplex` (`SSet.exists_minimal_subcomplex_sdr`) such that:

1. the restriction `M.ι ≫ p : M ⟶ B` is a **minimal Kan fibration** (`IsMinimalFibration`);
2. `M` is a **strong fiberwise deformation retract** of `E` over `B`, i.e., there exist a
   retraction `r : E ⟶ M` (`M.ι ≫ r = 𝟙 M`, `r ≫ M.ι ≫ p = p`) and a fiberwise homotopy
   `H : E ⊗ Δ[1] ⟶ E` with `ι₀ ≫ H = 𝟙 E`, `ι₁ ≫ H = r ≫ M.ι`, `M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι`,
   and `H ≫ p = fst _ _ ≫ p`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 1. Pushout-Product Horn Lifting and Fiberwise Homotopy Equivalence -/

/-- Lifting helper for the pushout-product of a monomorphism `i : A ⟶ B` with a horn inclusion
`Λ[m + 1, k].ι` against a Kan fibration `p : E ⟶ X`. -/
lemma lift_pushoutProduct_horn {A B E X : SSet.{u}} (i : A ⟶ B) [Mono i] {m : ℕ}
    (k : Fin (m + 2)) {p : E ⟶ X} [Fibration p]
    (f₁ : B ⊗ (Λ[m + 1, k] : SSet.{u}) ⟶ E) (f₂ : A ⊗ Δ[m + 1] ⟶ E)
    (hcompat : i ▷ (Λ[m + 1, k] : SSet.{u}) ≫ f₁ = A ◁ Λ[m + 1, k].ι ≫ f₂)
    (b : B ⊗ Δ[m + 1] ⟶ X)
    (hb₁ : f₁ ≫ p = B ◁ Λ[m + 1, k].ι ≫ b) (hb₂ : f₂ ≫ p = i ▷ Δ[m + 1] ≫ b) :
    ∃ L : B ⊗ Δ[m + 1] ⟶ E,
      B ◁ Λ[m + 1, k].ι ≫ L = f₁ ∧ i ▷ Δ[m + 1] ≫ L = f₂ ∧ L ≫ p = b := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i Λ[m + 1, k].ι
  have hanod : anodyneExtensions sq.ι :=
    anodyneExtensions_pushoutObjObjι sq (anodyneExtensions.horn_ι k)
  have : HasLiftingProperty sq.ι p :=
    hanod p ((modelCategoryQuillen.fibration_iff p).1 inferInstance)
  let top : sq.pt ⟶ E := sq.isPushout.desc f₁ f₂ (by simpa [sq] using hcompat)
  have hinl : sq.inl ≫ sq.ι = B ◁ Λ[m + 1, k].ι := sq.inl_ι
  have hinr : sq.inr ≫ sq.ι = i ▷ Δ[m + 1] := sq.inr_ι
  have hsq : CommSq top sq.ι p b := ⟨sq.isPushout.hom_ext
    (by dsimp [top]; rw [IsPushout.inl_desc_assoc, hb₁, ← Category.assoc, hinl])
    (by dsimp [top]; rw [IsPushout.inr_desc_assoc, hb₂, ← Category.assoc, hinr])⟩
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · rw [← hinl, Category.assoc, hsq.fac_left]
    exact sq.isPushout.inl_desc _ _ _
  · rw [← hinr, Category.assoc, hsq.fac_left]
    exact sq.isPushout.inr_desc _ _ _

/-- For a Kan fibration `p`, if `σ ~ τ` and `σ ~ ρ` fiberwise relative to `∂Δ[n]`, then `τ ~ ρ`. -/
lemma fiberwiseRelBoundaryHomotopic_symm_trans {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ τ ρ : Δ[n] ⟶ E}
    (hστ : FiberwiseRelBoundaryHomotopic p σ τ) (hσρ : FiberwiseRelBoundaryHomotopic p σ ρ) :
    FiberwiseRelBoundaryHomotopic p τ ρ := by
  rw [fiberwiseRelBoundaryHomotopic_iff] at hστ hσρ ⊢
  obtain ⟨hbd₁, hp₁, H₁, h₁₀, h₁₁, h₁bd, h₁p⟩ := hστ
  obtain ⟨hbd₂, hp₂, H₂, h₂₀, h₂₁, h₂bd, h₂p⟩ := hσρ
  refine ⟨hbd₁.symm.trans hbd₂, hp₁.symm.trans hp₂, ?_⟩
  have hpo : IsPushout ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2))
      ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2))
      ((Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₁) ((Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₂) :=
    horn₂₀.isPushout.map (tensorLeft (Δ[n] : SSet.{u}))
  have hcompat₀ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ H₁ =
      (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ H₂ := by
    rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, h₁₀, h₂₀]
  let f₁ : (Δ[n] : SSet.{u}) ⊗ Λ[2, 0] ⟶ E := hpo.desc H₁ H₂ hcompat₀
  let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ E := fst _ _ ≫ ∂Δ[n].ι ≫ σ
  have hcompat : (∂Δ[n].ι ▷ (Λ[2, 0] : SSet.{u})) ≫ f₁ =
      (∂Δ[n] : SSet.{u}) ◁ Λ[2, 0].ι ≫ f₂ := by
    have hpo_bd := horn₂₀.isPushout.map (tensorLeft (∂Δ[n] : SSet.{u}))
    refine hpo_bd.hom_ext ?_ ?_
    · change (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₁ ≫ ∂Δ[n].ι ▷ (Λ[2, 0] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₁ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 0].ι ≫ f₂
      rw [whisker_exchange_assoc, hpo.inl_desc, h₁bd]
      simp [f₂]
    · change (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₂ ≫ ∂Δ[n].ι ▷ (Λ[2, 0] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ horn₂₀.ι₀₂ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 0].ι ≫ f₂
      rw [whisker_exchange_assoc, hpo.inr_desc, h₂bd]
      simp [f₂]
  let b : (Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ B := fst _ _ ≫ σ ≫ p
  have hb₁ : f₁ ≫ p = Δ[n] ◁ Λ[2, 0].ι ≫ b := hpo.hom_ext
    (by rw [IsPushout.inl_desc_assoc, h₁p]; simp [b, whiskerLeft_fst_assoc])
    (by rw [IsPushout.inr_desc_assoc, h₂p]; simp [b, whiskerLeft_fst_assoc])
  have hb₂ : f₂ ≫ p = ∂Δ[n].ι ▷ Δ[2] ≫ b := by
    simp [f₂, b, whiskerRight_fst_assoc]
  obtain ⟨L, hL₁, hL₂, hLp⟩ := lift_pushoutProduct_horn ∂Δ[n].ι (0 : Fin 3) f₁ f₂ hcompat b hb₁ hb₂
  refine ⟨Δ[n] ◁ stdSimplex.δ (0 : Fin 3) ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← whiskerLeft_comp_assoc]
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ Λ[2, 0].ι := by
      rw [horn.ι_ι]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg SSet.stdSimplex.map (by decide)
    rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inl_desc,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, h₁₁]
  · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← whiskerLeft_comp_assoc]
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ Λ[2, 0].ι := by
      rw [horn.ι_ι]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg SSet.stdSimplex.map (by decide)
    rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inr_desc,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, h₂₁]
  · rw [← whisker_exchange_assoc, hL₂]
    simp [f₂, hbd₁]
  · rw [Category.assoc, hLp]
    simp [b, hp₁]

private lemma fibRelBdry_symm {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ τ : Δ[n] ⟶ E} (h : FiberwiseRelBoundaryHomotopic p σ τ) :
    FiberwiseRelBoundaryHomotopic p τ σ :=
  fiberwiseRelBoundaryHomotopic_symm_trans h (FiberwiseRelBoundaryHomotopic.refl p σ)

private lemma fibRelBdry_trans {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ τ ρ : Δ[n] ⟶ E}
    (h₁ : FiberwiseRelBoundaryHomotopic p σ τ) (h₂ : FiberwiseRelBoundaryHomotopic p τ ρ) :
    FiberwiseRelBoundaryHomotopic p σ ρ :=
  fiberwiseRelBoundaryHomotopic_symm_trans (fibRelBdry_symm h₁) h₂

/-- Concatenating a fiberwise homotopy `K₁` from `σ` to `σ'` with a boundary-stationary fiberwise
homotopy `K₂` from `σ'` to `τ` produces a fiberwise homotopy `K` from `σ` to `τ` with the same
boundary restriction as `K₁`. -/
lemma fiberwiseHomotopy_trans_rel {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ σ' τ : Δ[n] ⟶ E}
    (K₁ : Δ[n] ⊗ Δ[1] ⟶ E) (hK₁₀ : ι₀ ≫ K₁ = σ) (hK₁₁ : ι₁ ≫ K₁ = σ')
    (hK₁p : K₁ ≫ p = fst _ _ ≫ σ ≫ p)
    (hrel : FiberwiseRelBoundaryHomotopic p σ' τ) :
    ∃ K : Δ[n] ⊗ Δ[1] ⟶ E,
      ι₀ ≫ K = σ ∧ ι₁ ≫ K = τ ∧
      ∂Δ[n].ι ▷ Δ[1] ≫ K = ∂Δ[n].ι ▷ Δ[1] ≫ K₁ ∧
      K ≫ p = fst _ _ ≫ σ ≫ p := by
  rw [fiberwiseRelBoundaryHomotopic_iff] at hrel
  obtain ⟨_, _, K₂, hK₂₀, hK₂₁, hK₂bd, hK₂p⟩ := hrel
  have hpo : IsPushout ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2))
      ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2))
      ((Δ[n] : SSet.{u}) ◁ horn₂₁.ι₀₁) ((Δ[n] : SSet.{u}) ◁ horn₂₁.ι₁₂) :=
    horn₂₁.isPushout.map (tensorLeft (Δ[n] : SSet.{u}))
  have hcompat₁ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ K₁ =
      (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ K₂ := by
    rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK₁₁, hK₂₀]
  let f₁ : (Δ[n] : SSet.{u}) ⊗ Λ[2, 1] ⟶ E := hpo.desc K₁ K₂ hcompat₁
  let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
    (∂Δ[n] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2) ≫ ∂Δ[n].ι ▷ Δ[1] ≫ K₁
  have hcompat : (∂Δ[n].ι ▷ (Λ[2, 1] : SSet.{u})) ≫ f₁ =
      (∂Δ[n] : SSet.{u}) ◁ Λ[2, 1].ι ≫ f₂ := by
    have hpo_bd := horn₂₁.isPushout.map (tensorLeft (∂Δ[n] : SSet.{u}))
    refine hpo_bd.hom_ext ?_ ?_
    · change (∂Δ[n] : SSet.{u}) ◁ horn₂₁.ι₀₁ ≫ ∂Δ[n].ι ▷ (Λ[2, 1] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ horn₂₁.ι₀₁ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 1].ι ≫ f₂
      rw [whisker_exchange_assoc, hpo.inl_desc]
      dsimp [f₂]
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
      have hδσ : horn₂₁.ι₀₁ ≫ Λ[2, 1].ι ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        rw [horn.ι_ι_assoc]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 (stdSimplex.obj ⦋1⦌)
        rw [← Functor.map_comp,
          (by decide : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌)]
        exact CategoryTheory.Functor.map_id _ _
      rw [Category.assoc, hδσ, whiskerLeft_id, Category.id_comp]
    · change (∂Δ[n] : SSet.{u}) ◁ horn₂₁.ι₁₂ ≫ ∂Δ[n].ι ▷ (Λ[2, 1] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ horn₂₁.ι₁₂ ≫ (∂Δ[n] : SSet.{u}) ◁ Λ[2, 1].ι ≫ f₂
      rw [whisker_exchange_assoc, hpo.inr_desc, hK₂bd]
      dsimp [f₂]
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
      have hδσ : horn₂₁.ι₁₂ ≫ Λ[2, 1].ι ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
        rw [horn.ι_ι_assoc]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
            stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
            stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg SSet.stdSimplex.map (by decide)
      rw [Category.assoc, hδσ, whiskerLeft_comp_assoc, whisker_exchange_assoc]
      have hι₁ : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ K₁ = fst _ _ ≫ σ' := by
        rw [← cancel_epi (fstStdSimplexZeroIso (Δ[n] : SSet.{u})).inv,
          fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₁₁]
        simp
      rw [hι₁, whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
  have hp_eq : σ' ≫ p = σ ≫ p := by
    rw [← hK₁₁, Category.assoc, hK₁p, ι₁_fst_assoc]
  let b : (Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ B := fst _ _ ≫ σ ≫ p
  have hb₁ : f₁ ≫ p = Δ[n] ◁ Λ[2, 1].ι ≫ b := hpo.hom_ext
    (by rw [IsPushout.inl_desc_assoc, hK₁p]; simp [b, whiskerLeft_fst_assoc])
    (by rw [IsPushout.inr_desc_assoc, hK₂p, hp_eq]; simp [b, whiskerLeft_fst_assoc])
  have hb₂ : f₂ ≫ p = ∂Δ[n].ι ▷ Δ[2] ≫ b := by
    dsimp [f₂, b]
    rw [Category.assoc, Category.assoc, hK₁p, whiskerRight_fst_assoc, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc]
  obtain ⟨L, hL₁, hL₂, hLp⟩ := lift_pushoutProduct_horn ∂Δ[n].ι (1 : Fin 3) f₁ f₂ hcompat b hb₁ hb₂
  refine ⟨Δ[n] ◁ stdSimplex.δ (1 : Fin 3) ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, ← whiskerLeft_comp_assoc]
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₀₁ ≫ Λ[2, 1].ι := by
      rw [horn.ι_ι]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg SSet.stdSimplex.map (by decide)
    rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inl_desc,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc, hK₁₀]
  · rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, ← whiskerLeft_comp_assoc]
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₁₂ ≫ Λ[2, 1].ι := by
      rw [horn.ι_ι]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg SSet.stdSimplex.map (by decide)
    rw [hδ, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hL₁, hpo.inr_desc,
      fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero_assoc, hK₂₁]
  · rw [← whisker_exchange_assoc, hL₂]
    dsimp [f₂]
    rw [← whiskerLeft_comp_assoc]
    have hδσ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 (stdSimplex.obj ⦋1⦌)
      rw [← Functor.map_comp,
        (by decide : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌)]
      exact CategoryTheory.Functor.map_id _ _
    rw [hδσ, whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, hLp]
    simp [b]

/-! ### 2. Uniqueness of Degenerate Simplices with Matching Faces -/

/-- Two degenerate `(n + 1)`-simplices of any simplicial set whose codimension-1 faces all agree
are equal. -/
lemma eq_of_degenerate_of_δ_eq {E : SSet.{u}} {n : ℕ} {i j : Fin (n + 1)}
    {u v : E _⦋n⦌} (hδ : ∀ k : Fin (n + 2), E.δ k (E.σ i u) = E.δ k (E.σ j v)) :
    E.σ i u = E.σ j v := by
  have hstep : ∀ {a b : Fin (n + 1)} {x y : E _⦋n⦌}, a ≤ b →
      (∀ k : Fin (n + 2), E.δ k (E.σ a x) = E.δ k (E.σ b y)) → E.σ a x = E.σ b y := by
    intro a b x y hab h
    rcases hab.eq_or_lt with rfl | hlt
    · have h1 := h a.castSucc
      have hself (z : E _⦋n⦌) : E.δ a.castSucc (E.σ a z) = z :=
        ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := E) (i := a)) z
      rw [hself x, hself y] at h1
      rw [h1]
    · obtain _ | m := n
      · exact absurd hlt (by have := a.isLt; have := b.isLt; omega)
      have hx : x = E.δ a.castSucc (E.σ b y) := by
        have h1 := h a.castSucc
        have hself : E.δ a.castSucc (E.σ a x) = x :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := E) (i := a)) x
        rwa [hself] at h1
      have hy : y = E.δ b.succ (E.σ a x) := by
        have h1 := (h b.succ).symm
        have hself : E.δ b.succ (E.σ b y) = y :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := E) (i := b)) y
        rwa [hself] at h1
      let b' : Fin (m + 1) := b.pred (Fin.ne_zero_of_lt hlt)
      have hb'_succ : b'.succ = b := Fin.succ_pred _ _
      have ha_le_b' : a ≤ b'.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
        have : a.val < b.val := hlt
        omega
      let a' : Fin (m + 1) := a.castPred (Fin.ne_last_of_lt hlt)
      have ha'_cast : a'.castSucc = a := Fin.castSucc_castPred _ _
      have ha'_le_b' : a' ≤ b' := by
        rw [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
        have : a.val < b.val := hlt
        omega
      have h1 : E.δ a.castSucc (E.σ b y) = E.σ b' (E.δ a y) := by
        have hid := SimplicialObject.δ_comp_σ_of_le (X := E) (i := a) (j := b') ha_le_b'
        rw [hb'_succ] at hid
        simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hid y
      have h2 : E.δ b.succ (E.σ a x) = E.σ a' (E.δ b x) := by
        have hid := SimplicialObject.δ_comp_σ_of_gt (X := E) (i := b) (j := a') (by
          rw [ha'_cast]; exact hlt)
        rw [ha'_cast] at hid
        simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hid x
      have hδbx : E.δ b x = E.δ a y := by
        rw [hx, h1]
        have hself : E.δ b'.succ (E.σ b' (E.δ a y)) = E.δ a y :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := E) (i := b')) _
        rwa [hb'_succ] at hself
      have hσσ := SimplicialObject.σ_comp_σ (X := E) ha'_le_b'
      rw [ha'_cast, hb'_succ] at hσσ
      calc E.σ a x = E.σ a (E.σ b' (E.δ a y)) := by rw [hx, h1]
        _ = E.σ b (E.σ a' (E.δ a y)) := by
          simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hσσ (E.δ a y)
        _ = E.σ b y := by rw [← hδbx, ← h2, ← hy]
  rcases le_total i j with hij | hji
  · exact hstep hij hδ
  · exact (hstep hji fun k ↦ (hδ k).symm).symm

/-! ### 3. Constructing a Subcomplex from `δ` and `σ` Closure -/

/-- A family of sets `S n ⊆ E _⦋n⦌` closed under all face maps `δ` and degeneracy maps `σ`
defines a subcomplex of `E`. -/
private def subcomplexOfδσ {E : SSet.{u}} (S : (n : ℕ) → Set (E _⦋n⦌))
    (hδ : ∀ {n : ℕ} (j : Fin (n + 2)) {x : E _⦋n + 1⦌}, x ∈ S (n + 1) → E.δ j x ∈ S n)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)) {x : E _⦋n⦌}, x ∈ S n → E.σ i x ∈ S (n + 1)) :
    E.Subcomplex where
  obj m := S m.unop.len
  map {m₁ m₂} f x hx := by
    let P : MorphismProperty SimplexCategory :=
      fun Δ₂ Δ₁ θ ↦ ∀ y : E.obj (op Δ₁), y ∈ S Δ₁.len → E.map θ.op y ∈ S Δ₂.len
    have hmono : ∀ {Δ₂ Δ₁ : SimplexCategory} (θ : Δ₂ ⟶ Δ₁) [Mono θ], P θ := by
      intro Δ₂ Δ₁ θ hθ
      refine SimplexCategory.mono_induction (motive := P)
        (fun Δ y hy ↦ by simpa using hy)
        (fun {Δ₁ Δ₂} g j hg y hy ↦ by
          rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
          exact hg _ (hδ j hy)) θ
    have hepi : ∀ {Δ₂ Δ₁ : SimplexCategory} (θ : Δ₂ ⟶ Δ₁) [Epi θ], P θ := by
      intro Δ₂ Δ₁ θ hθ
      refine SimplexCategory.epi_induction (motive := P)
        (fun Δ y hy ↦ by simpa using hy)
        (fun {Δ₁ Δ₂} g i hg y hy ↦ by
          rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
          exact hσ i (hg y hy)) θ
    have hfac : f = (factorThruImage f.unop ≫ image.ι f.unop).op := by
      rw [image.fac]; rfl
    change E.map f x ∈ S m₂.unop.len
    rw [hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact hepi (factorThruImage f.unop) _ (hmono (image.ι f.unop) x hx)

/-! ### 4. Inductive Construction of the Minimal Subcomplex -/

/-- Auxiliary setoid on any subtype `T : Set (E _⦋n⦌)` induced by fiberwise homotopy relative to
`∂Δ[n]`. -/
private def fiberwiseSubtypeSetoid {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} (T : Set (E _⦋n⦌)) : Setoid T where
  r x y := FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x.val) (yonedaEquiv.symm y.val)
  iseqv :=
    ⟨fun _ ↦ FiberwiseRelBoundaryHomotopic.refl p _,
      fun h ↦ fibRelBdry_symm h,
      fun h₁ h₂ ↦ fibRelBdry_trans h₁ h₂⟩

/-- Representative selection on a subset `T ⊆ E _⦋n⦌` with preferred subset `D ⊆ T` (having at most
one element in each fiberwise homotopy class): pick the unique element of `D` in a class if one
exists, otherwise pick `Quotient.out` of the class in `T`. -/
private noncomputable def selectReps {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} (T D : Set (E _⦋n⦌)) : Set (E _⦋n⦌) :=
  let s := fiberwiseSubtypeSetoid p T
  {x | ∃ hx : x ∈ T,
    x ∈ D ∨
    (¬ ∃ y, y ∈ D ∧ FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)) ∧
      x = (@Quotient.out _ s (@Quotient.mk _ s ⟨x, hx⟩)).val}

private lemma selectReps_subset {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} {T D : Set (E _⦋n⦌)} : selectReps p T D ⊆ T := fun _ ⟨hx, _⟩ ↦ hx

private lemma mem_selectReps_of_mem_preferred {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} {T D : Set (E _⦋n⦌)} (hDT : D ⊆ T)
    {x : E _⦋n⦌} (hxD : x ∈ D) : x ∈ selectReps p T D :=
  ⟨hDT hxD, Or.inl hxD⟩

private lemma exists_mem_selectReps_homotopic {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} {T D : Set (E _⦋n⦌)} (hDT : D ⊆ T)
    {x : E _⦋n⦌} (hx : x ∈ T) :
    ∃ y ∈ selectReps p T D,
      FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y) := by
  by_cases h : ∃ y, y ∈ D ∧
      FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)
  · obtain ⟨y, hyD, hxy⟩ := h
    exact ⟨y, ⟨hDT hyD, Or.inl hyD⟩, hxy⟩
  · let s := fiberwiseSubtypeSetoid p T
    let q : T := @Quotient.out _ s (@Quotient.mk _ s ⟨x, hx⟩)
    have hxq : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm q.val) :=
      @Quotient.exact _ s ⟨x, hx⟩ q (@Quotient.out_eq _ s (@Quotient.mk _ s ⟨x, hx⟩)).symm
    have hqnot : ¬ ∃ y, y ∈ D ∧
        FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm q.val) (yonedaEquiv.symm y) := by
      rintro ⟨y, hyD, hqy⟩
      exact h ⟨y, hyD, fibRelBdry_trans hxq hqy⟩
    refine ⟨q.val, ⟨q.property, Or.inr ⟨hqnot, ?_⟩⟩, hxq⟩
    have hqmk : @Quotient.mk _ s q = @Quotient.mk _ s ⟨x, hx⟩ :=
      @Quotient.out_eq _ s (@Quotient.mk _ s ⟨x, hx⟩)
    exact congrArg Subtype.val (congrArg (@Quotient.out _ s) hqmk.symm)

private lemma eq_of_mem_selectReps_of_homotopic {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} {T D : Set (E _⦋n⦌)}
    (hDuniq : ∀ x ∈ D, ∀ y ∈ D,
      FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y) → x = y)
    {x y : E _⦋n⦌} (hx : x ∈ selectReps p T D) (hy : y ∈ selectReps p T D)
    (hxy : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)) :
    x = y := by
  rcases hx with ⟨hxT, hxD | ⟨hxnot, hxEq⟩⟩
  · rcases hy with ⟨_, hyD | ⟨hynot, _⟩⟩
    · exact hDuniq x hxD y hyD hxy
    · exact absurd ⟨x, hxD, fibRelBdry_symm hxy⟩ hynot
  · rcases hy with ⟨hyT, hyD | ⟨_, hyEq⟩⟩
    · exact absurd ⟨y, hyD, hxy⟩ hxnot
    · let s := fiberwiseSubtypeSetoid p T
      have hq : @Quotient.mk _ s ⟨x, hxT⟩ = @Quotient.mk _ s ⟨y, hyT⟩ :=
        @Quotient.sound _ s ⟨x, hxT⟩ ⟨y, hyT⟩ hxy
      rw [hxEq, hyEq, hq]

/-- Candidate set in degree `n + 1`: simplices all of whose faces lie in `Sprev`. -/
private def minimalCand {E : SSet.{u}} {n : ℕ} (Sprev : Set (E _⦋n⦌)) : Set (E _⦋n + 1⦌) :=
  {x | ∀ j : Fin (n + 2), E.δ j x ∈ Sprev}

/-- Degenerate candidate set in degree `n + 1`: degeneracies of simplices in `Sprev` whose faces
all lie in `Sprev`. -/
private def minimalDeg {E : SSet.{u}} {n : ℕ} (Sprev : Set (E _⦋n⦌)) : Set (E _⦋n + 1⦌) :=
  {x | x ∈ minimalCand Sprev ∧ ∃ (i : Fin (n + 1)) (u : E _⦋n⦌), u ∈ Sprev ∧ x = E.σ i u}

/-- The inductively chosen set of `n`-simplices for the minimal subcomplex of `p : E ⟶ B`. -/
private noncomputable def minimalSet {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    (n : ℕ) → Set (E _⦋n⦌)
  | 0 => selectReps p Set.univ ∅
  | n + 1 => selectReps p (minimalCand (minimalSet p n)) (minimalDeg (minimalSet p n))

/-- Any two degenerate simplices that are fiberwise homotopic relative to `∂Δ[n + 1]` have the
same faces, hence are equal. -/
private lemma minimalDeg_unique {E B : SSet.{u}} (p : E ⟶ B)
    {n : ℕ} (Sprev : Set (E _⦋n⦌)) {x y : E _⦋n + 1⦌}
    (hx : x ∈ minimalDeg Sprev) (hy : y ∈ minimalDeg Sprev)
    (hxy : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)) :
    x = y := by
  obtain ⟨_, i, u, _, rfl⟩ := hx
  obtain ⟨_, j, v, _, rfl⟩ := hy
  refine eq_of_degenerate_of_δ_eq fun k ↦ ?_
  have hbd : ∂Δ[n + 1].ι ≫ yonedaEquiv.symm (E.σ i u) =
      ∂Δ[n + 1].ι ≫ yonedaEquiv.symm (E.σ j v) :=
    ((fiberwiseRelBoundaryHomotopic_iff p _ _).1 hxy).1
  have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ k) ∈ ∂Δ[n + 1].obj (op ⦋n⦌) := by
    intro hsurj
    obtain ⟨a, ha⟩ := hsurj k
    exact Fin.succAbove_ne k a ha
  have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hbd (op ⦋n⦌))
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ k), hmem⟩
  simpa [SimplicialObject.δ, yonedaEquiv_symm_app] using happ

/-- Simultaneous closure of `minimalSet p` under faces `δ` and degeneracies `σ`. -/
private lemma minimalSet_closed_δ_σ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (n : ℕ) :
    (∀ (j : Fin (n + 2)) {x : E _⦋n + 1⦌}, x ∈ minimalSet p (n + 1) →
      E.δ j x ∈ minimalSet p n) ∧
    (∀ (i : Fin (n + 1)) {u : E _⦋n⦌}, u ∈ minimalSet p n →
      E.σ i u ∈ minimalSet p (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun j _ hx ↦ (selectReps_subset p hx) j, fun i u hu ↦ ?_⟩
    have hcand : E.σ i u ∈ minimalCand (minimalSet p 0) := by
      intro j
      fin_cases i
      fin_cases j
      · have h0 : E.δ (0 : Fin 2) (E.σ (0 : Fin 1) u) = u :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := E) (i := 0)) u
        change E.δ (0 : Fin 2) (E.σ (0 : Fin 1) u) ∈ minimalSet p 0
        rwa [h0]
      · have h1 : E.δ (1 : Fin 2) (E.σ (0 : Fin 1) u) = u :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := E) (i := 0)) u
        change E.δ (1 : Fin 2) (E.σ (0 : Fin 1) u) ∈ minimalSet p 0
        rwa [h1]
    exact mem_selectReps_of_mem_preferred p (D := minimalDeg (minimalSet p 0))
      (fun _ h ↦ h.1) ⟨hcand, i, u, hu, rfl⟩
  | succ m ih =>
    refine ⟨fun j _ hx ↦ (selectReps_subset p hx) j, fun i u hu ↦ ?_⟩
    have hcand : E.σ i u ∈ minimalCand (minimalSet p (m + 1)) := by
      intro j
      rcases lt_trichotomy j i.castSucc with hlt | rfl | hgt
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 2), j'.castSucc = j :=
          ⟨j.castPred (Fin.ne_last_of_lt (hlt.trans (Fin.castSucc_lt_succ (i := i)))),
            Fin.castSucc_castPred _ _⟩
        have hlt' : j' < i := by
          rw [Fin.lt_def] at hlt ⊢
          exact hlt
        let i' : Fin (m + 1) := i.pred (Fin.ne_zero_of_lt hlt')
        have hi'_succ : i'.succ = i := Fin.succ_pred _ _
        have hid := SimplicialObject.δ_comp_σ_of_le (X := E) (i := j') (j := i') (by
          rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
          have : j'.val < i.val := hlt'
          omega)
        rw [hi'_succ] at hid
        have heq : E.δ j'.castSucc (E.σ i u) = E.σ i' (E.δ j' u) := by
          simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hid u
        rw [heq]
        exact ih.2 i' (ih.1 j' hu)
      · have hself : E.δ i.castSucc (E.σ i u) = u :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := E) (i := i)) u
        rwa [hself]
      · rcases eq_or_lt_of_le (show i.succ ≤ j from hgt) with rfl | hgt'
        · have hself : E.δ i.succ (E.σ i u) = u :=
            ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := E) (i := i)) u
          rwa [hself]
        · obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 2), j'.succ = j :=
            ⟨j.pred (Fin.ne_zero_of_lt hgt'), Fin.succ_pred _ _⟩
          have hlt' : i < j' := by
            rw [Fin.lt_def] at hgt' ⊢
            simpa using hgt'
          let i' : Fin (m + 1) := i.castPred (Fin.ne_last_of_lt hlt')
          have hi'_cast : i'.castSucc = i := Fin.castSucc_castPred _ _
          have hid := SimplicialObject.δ_comp_σ_of_gt (X := E) (i := j') (j := i') (by
            rw [hi'_cast]; exact hlt')
          rw [hi'_cast] at hid
          have heq : E.δ j'.succ (E.σ i u) = E.σ i' (E.δ j' u) := by
            simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hid u
          rw [heq]
          exact ih.2 i' (ih.1 j' hu)
    exact mem_selectReps_of_mem_preferred p (D := minimalDeg (minimalSet p (m + 1)))
      (fun _ h ↦ h.1) ⟨hcand, i, u, hu, rfl⟩

/-- The canonical minimal subcomplex of a Kan fibration `p : E ⟶ B`. -/
noncomputable def minimalSubcomplex {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] : E.Subcomplex :=
  subcomplexOfδσ (minimalSet p)
    (fun j _ hx ↦ (minimalSet_closed_δ_σ p _).1 j hx)
    (fun i _ hx ↦ (minimalSet_closed_δ_σ p _).2 i hx)

/-- Every simplex of `E` whose boundary lies in `minimalSubcomplex p` is fiberwise homotopic
relative to `∂Δ[n]` to a simplex in `minimalSubcomplex p`. -/
private lemma exists_minimalSubcomplex_homotopic {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} (σ : Δ[n] ⟶ E)
    (hbd : Subcomplex.range (∂Δ[n].ι ≫ σ) ≤ minimalSubcomplex p) :
    ∃ τ : Δ[n] ⟶ minimalSubcomplex p,
      FiberwiseRelBoundaryHomotopic p σ (τ ≫ (minimalSubcomplex p).ι) := by
  cases n with
  | zero =>
    obtain ⟨y, hyM, hhom⟩ := exists_mem_selectReps_homotopic p (D := ∅) (Set.empty_subset _)
      (Set.mem_univ (yonedaEquiv σ))
    refine ⟨yonedaEquiv.symm (⟨y, hyM⟩ : (minimalSubcomplex p : SSet.{u}) _⦋0⦌), ?_⟩
    have hcomp : yonedaEquiv.symm (⟨y, hyM⟩ : (minimalSubcomplex p : SSet.{u}) _⦋0⦌) ≫
        (minimalSubcomplex p).ι = yonedaEquiv.symm y := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [hcomp]
    simpa [Equiv.symm_apply_apply] using hhom
  | succ m =>
    have hcand : yonedaEquiv σ ∈ minimalCand (minimalSet p m) := by
      intro j
      have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈ ∂Δ[m + 1].obj (op ⦋m⦌) := by
        intro hsurj
        obtain ⟨a, ha⟩ := hsurj j
        exact Fin.succAbove_ne j a ha
      have hrange := hbd (op ⦋m⦌) ⟨⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩, rfl⟩
      have heq : (∂Δ[m + 1].ι ≫ σ).app (op ⦋m⦌)
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩ = E.δ j (yonedaEquiv σ) := by
        change σ.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) =
          E.map (SimplexCategory.δ j).op (σ.app (op ⦋m + 1⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
        have hnat := ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.δ j).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌))
        have hmap : Δ[m + 1].map (SimplexCategory.δ j).op (stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌)) =
            stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
          apply stdSimplex.objEquiv.injective
          change SimplexCategory.δ j ≫ 𝟙 ⦋m + 1⦌ = SimplexCategory.δ j
          exact Category.comp_id _
        rw [← hmap]
        exact hnat
      rw [heq] at hrange
      exact hrange
    obtain ⟨y, hyM, hhom⟩ := exists_mem_selectReps_homotopic p
      (D := minimalDeg (minimalSet p m)) (fun _ h ↦ h.1) hcand
    refine ⟨yonedaEquiv.symm (⟨y, hyM⟩ : (minimalSubcomplex p : SSet.{u}) _⦋m + 1⦌), ?_⟩
    have hcomp : yonedaEquiv.symm (⟨y, hyM⟩ : (minimalSubcomplex p : SSet.{u}) _⦋m + 1⦌) ≫
        (minimalSubcomplex p).ι = yonedaEquiv.symm y := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [hcomp]
    simpa [Equiv.symm_apply_apply] using hhom

/-- Rigidity of `minimalSubcomplex p`: two simplices in `minimalSubcomplex p` that are fiberwise
homotopic in `E` relative to `∂Δ[n]` are equal. -/
private lemma eq_of_minimalSubcomplex_homotopic {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} {σ τ : Δ[n] ⟶ minimalSubcomplex p}
    (h : FiberwiseRelBoundaryHomotopic p (σ ≫ (minimalSubcomplex p).ι)
      (τ ≫ (minimalSubcomplex p).ι)) :
    σ = τ := by
  apply yonedaEquiv.injective
  apply Subtype.ext
  have h' : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm (yonedaEquiv σ).val)
      (yonedaEquiv.symm (yonedaEquiv τ).val) := by
    have hσ : yonedaEquiv.symm (yonedaEquiv σ).val = σ ≫ (minimalSubcomplex p).ι := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
      rfl
    have hτ : yonedaEquiv.symm (yonedaEquiv τ).val = τ ≫ (minimalSubcomplex p).ι := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
      rfl
    rwa [hσ, hτ]
  cases n with
  | zero =>
    exact eq_of_mem_selectReps_of_homotopic p (D := ∅) (fun _ hx ↦ hx.elim)
      (yonedaEquiv σ).property (yonedaEquiv τ).property h'
  | succ m =>
    exact eq_of_mem_selectReps_of_homotopic p (D := minimalDeg (minimalSet p m))
      (fun _ hx _ hy hxy ↦ minimalDeg_unique p _ hx hy hxy)
      (yonedaEquiv σ).property (yonedaEquiv τ).property h'

/-! ### 5. Skeletal Strong Fiberwise Deformation Retraction onto `minimalSubcomplex p` -/

private lemma le_skeletonOfMono_ι {E : SSet.{u}} (M : E.Subcomplex) (n : ℕ) :
    M ≤ skeletonOfMono M.ι n := by
  have h1 : M ≤ Subcomplex.range M.ι := by simp
  exact h1.trans (le_sup_left (b := E.skeleton n))

private lemma range_comp_le {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g := by
  rintro m _ ⟨a, rfl⟩
  exact ⟨f.app m a, rfl⟩

/-- Auxiliary data for stage `n` of the skeletal strong fiberwise deformation retraction of `E`
onto `M = minimalSubcomplex p`. -/
private structure StageDeform {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (n : ℕ) where
  H : (skeletonOfMono (minimalSubcomplex p).ι n : SSet.{u}) ⊗ Δ[1] ⟶ E
  h₀ : ι₀ ≫ H = (skeletonOfMono (minimalSubcomplex p).ι n).ι
  h₁ : Subcomplex.range (ι₁ ≫ H) ≤ minimalSubcomplex p
  hM : Subcomplex.homOfLE (le_skeletonOfMono_ι (minimalSubcomplex p) n) ▷ Δ[1] ≫ H =
    fst _ _ ≫ (minimalSubcomplex p).ι
  hp : H ≫ p = fst _ _ ≫ (skeletonOfMono (minimalSubcomplex p).ι n).ι ≫ p

/-- Base stage `n = 0`: `skeletonOfMono M.ι 0 = M`, with constant homotopy `fst ≫ M.ι`. -/
private noncomputable def stageDeformZero {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    StageDeform p 0 := by
  let M := minimalSubcomplex p
  have h0 : skeletonOfMono M.ι 0 = M := by
    rw [skeletonOfMono_zero]; simp
  refine
    { H := fst _ _ ≫ (skeletonOfMono M.ι 0).ι
      h₀ := by
        rw [ι₀_fst_assoc]
      h₁ := by
        rw [ι₁_fst_assoc]
        have hr : Subcomplex.range (skeletonOfMono M.ι 0).ι = skeletonOfMono M.ι 0 := by simp
        rw [hr, h0]
      hM := by
        rw [whiskerRight_fst_assoc]
        rfl
      hp := by rw [Category.assoc] }

/-- Inductive step `n ↦ n + 1`: extend `H_n` cell by cell over `Cell M.ι n` using horn lifting
for `∂Δ[n] ↪ Δ[n]` against `Λ[1, 0] ↪ Δ[1]`, followed by `fiberwiseHomotopy_trans_rel` into `M`. -/
private noncomputable def stageDeformSucc {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} (d : StageDeform p n) : StageDeform p (n + 1) := by
  let M := minimalSubcomplex p
  let r_n := relativeCellComplexOfMono.r M.ι n
  let b_n := relativeCellComplexOfMono.b M.ι n
  let t_n := relativeCellComplexOfMono.t M.ι n
  let l_n := relativeCellComplexOfMono.l M.ι n
  have hpo : IsPushout (t_n ▷ Δ[1]) (l_n ▷ Δ[1]) (r_n ▷ Δ[1]) (b_n ▷ Δ[1]) :=
    (relativeCellComplexOfMono.isPushout M.ι n).map (tensorRight Δ[1])
  have hcell (cell : relativeCellComplexOfMono.Cell M.ι n) :
      ∃ K : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ E,
        ι₀ ≫ K = cell.map ∧
        Subcomplex.range (ι₁ ≫ K) ≤ M ∧
        ∂Δ[n].ι ▷ Δ[1] ≫ K = (cell.ιSigmaBoundary ≫ t_n) ▷ Δ[1] ≫ d.H ∧
        K ≫ p = fst _ _ ≫ cell.map ≫ p := by
    have : IsIso (horn.ι.{u} (0 : Fin 2) 1 (by decide)) := horn.isIso_ι_one 0 1 (by decide)
    have he₀_ι : horn.ι.{u} (0 : Fin 2) 1 (by decide) ≫ Λ[1, 0].ι = stdSimplex.δ (1 : Fin 2) :=
      horn.ι_ι 0 1 (by decide)
    let f₁ : (Δ[n] : SSet.{u}) ⊗ (Λ[1, 0] : SSet.{u}) ⟶ E :=
      fst _ _ ≫ cell.map
    let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ E := (cell.ιSigmaBoundary ≫ t_n) ▷ Δ[1] ≫ d.H
    have hcell_bd : cell.ιSigmaBoundary ≫ t_n ≫ (skeletonOfMono M.ι n).ι =
        ∂Δ[n].ι ≫ cell.map := by
      simp [t_n]
    have hcompat : ∂Δ[n].ι ▷ (Λ[1, 0] : SSet.{u}) ≫ f₁ =
        (∂Δ[n] : SSet.{u}) ◁ Λ[1, 0].ι ≫ f₂ := by
      rw [← cancel_epi ((∂Δ[n] : SSet.{u}) ◁ horn.ι (0 : Fin 2) 1 (by decide)),
        whisker_exchange_assoc, ← whiskerLeft_comp_assoc, he₀_ι,
        ← cancel_epi (fstStdSimplexZeroIso (∂Δ[n] : SSet.{u})).inv,
        fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc]
      dsimp [f₁, f₂]
      rw [whiskerLeft_fst_assoc, whiskerRight_fst_assoc,
        ← Category.assoc (fstStdSimplexZeroIso _).inv, ← fstStdSimplexZeroIso_hom,
        (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp,
        ι₀_comp_assoc, d.h₀, Category.assoc]
      exact hcell_bd.symm
    let b : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ B := fst _ _ ≫ cell.map ≫ p
    have hb₁ : f₁ ≫ p = Δ[n] ◁ Λ[1, 0].ι ≫ b := by
      dsimp [f₁, b]; rw [Category.assoc, whiskerLeft_fst_assoc]
    have hb₂ : f₂ ≫ p = ∂Δ[n].ι ▷ Δ[1] ≫ b := by
      dsimp [f₂, b]
      rw [Category.assoc, d.hp, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
      have h1 := congrArg (fun g ↦ fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ g ≫ p) hcell_bd
      simpa only [Category.assoc] using h1
    obtain ⟨K₁, hK₁₁, hK₁₂, hK₁p⟩ :=
      lift_pushoutProduct_horn ∂Δ[n].ι (0 : Fin 2) f₁ f₂ hcompat b hb₁ hb₂
    have hK₁₀ : ι₀ ≫ K₁ = cell.map := by
      rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one_assoc,
        ← he₀_ι, whiskerLeft_comp_assoc, hK₁₁]
      dsimp [f₁]
      rw [whiskerLeft_fst_assoc, ← Category.assoc, ← fstStdSimplexZeroIso_hom,
        (fstStdSimplexZeroIso _).inv_hom_id, Category.id_comp]
    have hbd_M : Subcomplex.range (∂Δ[n].ι ≫ ι₁ ≫ K₁) ≤ M := by
      rw [← ι₁_comp_assoc, hK₁₂]
      dsimp [f₂]
      rw [ι₁_comp_assoc]
      exact (range_comp_le _ _).trans d.h₁
    obtain ⟨τ, hτ⟩ := exists_minimalSubcomplex_homotopic p (ι₁ ≫ K₁) hbd_M
    obtain ⟨K, hK₀, hK₁, hKbd, hKp⟩ :=
      fiberwiseHomotopy_trans_rel K₁ hK₁₀ rfl hK₁p hτ
    refine ⟨K, hK₀, ?_, hKbd.trans hK₁₂, hKp⟩
    rw [hK₁]
    exact (range_comp_le _ _).trans (by simp [M])
  choose K hK₀ hK₁ hKbd hKp using hcell
  let colimB : IsColimit ((tensorRight Δ[1]).mapCocone
      (Cofan.mk (∐ fun _ : relativeCellComplexOfMono.Cell M.ι n ↦ (Δ[n] : SSet.{u}))
        (Sigma.ι fun _ : relativeCellComplexOfMono.Cell M.ι n ↦ (Δ[n] : SSet.{u})))) :=
    isColimitOfPreserves (tensorRight Δ[1]) (coproductIsCoproduct _)
  let Ksigma : relativeCellComplexOfMono.sigmaStdSimplex M.ι n ⊗ Δ[1] ⟶ E :=
    colimB.desc (Cocone.mk E
      { app := fun ⟨cell⟩ ↦ K cell
        naturality := fun ⟨c₁⟩ ⟨c₂⟩ f ↦ by
          have h : c₁ = c₂ := Discrete.eq_of_hom f
          subst h
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf
          simp })
  have hKsigma_ι (cell : relativeCellComplexOfMono.Cell M.ι n) :
      cell.ιSigmaStdSimplex ▷ Δ[1] ≫ Ksigma = K cell :=
    colimB.fac _ ⟨cell⟩
  let colimBd : IsColimit ((tensorRight Δ[1]).mapCocone
      (Cofan.mk (∐ fun _ : relativeCellComplexOfMono.Cell M.ι n ↦ (∂Δ[n] : SSet.{u}))
        (Sigma.ι fun _ : relativeCellComplexOfMono.Cell M.ι n ↦ (∂Δ[n] : SSet.{u})))) :=
    isColimitOfPreserves (tensorRight Δ[1]) (coproductIsCoproduct _)
  have hcompat_po : t_n ▷ Δ[1] ≫ d.H = l_n ▷ Δ[1] ≫ Ksigma := by
    refine colimBd.hom_ext fun ⟨cell⟩ ↦ ?_
    change cell.ιSigmaBoundary ▷ Δ[1] ≫ t_n ▷ Δ[1] ≫ d.H =
      cell.ιSigmaBoundary ▷ Δ[1] ≫ l_n ▷ Δ[1] ≫ Ksigma
    rw [← comp_whiskerRight_assoc cell.ιSigmaBoundary t_n,
      ← comp_whiskerRight_assoc cell.ιSigmaBoundary l_n,
      relativeCellComplexOfMono.Cell.ι_l, comp_whiskerRight_assoc ∂Δ[n].ι, hKsigma_ι, hKbd]
  let Hnext : (skeletonOfMono M.ι (n + 1) : SSet.{u}) ⊗ Δ[1] ⟶ E :=
    hpo.desc d.H Ksigma hcompat_po
  have hrH : r_n ▷ Δ[1] ≫ Hnext = d.H := hpo.inl_desc _ _ _
  have hbH : b_n ▷ Δ[1] ≫ Hnext = Ksigma := hpo.inr_desc _ _ _
  have hpo_base : IsPushout t_n l_n r_n b_n := relativeCellComplexOfMono.isPushout M.ι n
  refine
    { H := Hnext
      h₀ := hpo_base.hom_ext
        (by rw [← ι₀_comp_assoc, hrH, d.h₀]; rfl)
        (by
          refine Limits.Sigma.hom_ext _ _ fun cell ↦ ?_
          change cell.ιSigmaStdSimplex ≫ b_n ≫ ι₀ ≫ Hnext =
            cell.ιSigmaStdSimplex ≫ b_n ≫ (skeletonOfMono M.ι (n + 1)).ι
          rw [← ι₀_comp_assoc b_n, hbH, ← ι₀_comp_assoc, hKsigma_ι, hK₀]
          simp [b_n])
      h₁ := by
        have hleg₁ : r_n ≫ ι₁ ≫ Hnext = ι₁ ≫ d.H := by
          rw [← ι₁_comp_assoc, hrH]
        have hleg₂ (cell : relativeCellComplexOfMono.Cell M.ι n) :
            (cell.ιSigmaStdSimplex ≫ b_n) ≫ ι₁ ≫ Hnext = ι₁ ≫ K cell := by
          rw [Category.assoc, ← ι₁_comp_assoc b_n, hbH, ← ι₁_comp_assoc, hKsigma_ι]
        rintro m _ ⟨y, rfl⟩
        have hsurj := Types.jointly_surjective_of_isColimit
          (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj m) hpo_base.isColimit) y
        rcases hsurj with ⟨j, z, hz⟩
        cases j with
        | none =>
          have h1 : (ι₁ ≫ Hnext).app m y = (ι₁ ≫ d.H).app m (t_n.app m z) := by
            rw [← hz]
            have hleg0 : (t_n ≫ r_n) ≫ ι₁ ≫ Hnext = t_n ≫ ι₁ ≫ d.H := by
              rw [Category.assoc, hleg₁]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hleg0 m) z
          rw [h1]
          exact d.h₁ m ⟨t_n.app m z, rfl⟩
        | some p' =>
          cases p' with
          | left =>
            have h1 : (ι₁ ≫ Hnext).app m y = (ι₁ ≫ d.H).app m z := by
              rw [← hz]; exact ConcreteCategory.congr_hom (NatTrans.congr_app hleg₁ m) z
            rw [h1]
            exact d.h₁ m ⟨z, rfl⟩
          | right =>
            obtain ⟨cell, w, rfl⟩ :=
              relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective z
            have h2 : (ι₁ ≫ Hnext).app m y = (ι₁ ≫ K cell).app m w := by
              rw [← hz]; exact ConcreteCategory.congr_hom (NatTrans.congr_app (hleg₂ cell) m) w
            rw [h2]
            exact hK₁ cell m ⟨w, rfl⟩
      hM := by
        have hfac : Subcomplex.homOfLE (le_skeletonOfMono_ι M (n + 1)) =
            Subcomplex.homOfLE (le_skeletonOfMono_ι M n) ≫ r_n := rfl
        rw [hfac, comp_whiskerRight_assoc, hrH, d.hM]
      hp := hpo.hom_ext
        (by rw [IsPushout.inl_desc_assoc, d.hp, whiskerRight_fst_assoc]; rfl)
        (by
          refine colimB.hom_ext fun ⟨cell⟩ ↦ ?_
          change cell.ιSigmaStdSimplex ▷ Δ[1] ≫ b_n ▷ Δ[1] ≫ Hnext ≫ p =
            cell.ιSigmaStdSimplex ▷ Δ[1] ≫ b_n ▷ Δ[1] ≫
              fst _ _ ≫ (skeletonOfMono M.ι (n + 1)).ι ≫ p
          rw [← Category.assoc (b_n ▷ Δ[1]), hbH, ← Category.assoc _ Ksigma p, hKsigma_ι, hKp,
            whiskerRight_fst_assoc, whiskerRight_fst_assoc]
          have hc : cell.ιSigmaStdSimplex ≫ b_n ≫ (skeletonOfMono M.ι (n + 1)).ι = cell.map := by
            simp [b_n]
          have h1 := congrArg (fun g ↦ fst (Δ[n] : SSet.{u}) Δ[1] ≫ g ≫ p) hc
          simpa only [Category.assoc] using h1.symm) }

private lemma stageDeformSucc_compat {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n : ℕ} (d : StageDeform p n) :
    relativeCellComplexOfMono.r (minimalSubcomplex p).ι n ▷ Δ[1] ≫
      (stageDeformSucc p d).H = d.H :=
  IsPushout.inl_desc _ _ _ _

/-- The tower of stage deformations `n ↦ StageDeform p n` satisfying compatibility along `r_n`. -/
private noncomputable def stageDeformTower {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    (n : ℕ) → StageDeform p n
  | 0 => stageDeformZero p
  | n + 1 => stageDeformSucc p (stageDeformTower p n)

private lemma stageDeformTower_compat {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (n : ℕ) :
    relativeCellComplexOfMono.r (minimalSubcomplex p).ι n ▷ Δ[1] ≫
      (stageDeformTower p (n + 1)).H = (stageDeformTower p n).H :=
  stageDeformSucc_compat p (stageDeformTower p n)

/-- **Existence of Minimal Kan Fibrations as Strong Fiberwise Deformation Retracts.**
Every Kan fibration `p : E ⟶ B` contains a subcomplex `M : E.Subcomplex` (`minimalSubcomplex p`)
such that:
1. `M.ι ≫ p : M ⟶ B` is a minimal Kan fibration (`IsMinimalFibration`);
2. there exist a retraction `r : E ⟶ M` and a homotopy `H : E ⊗ Δ[1] ⟶ E` with
   `M.ι ≫ r = 𝟙 M`, `r ≫ M.ι ≫ p = p`, `ι₀ ≫ H = 𝟙 E`, `ι₁ ≫ H = r ≫ M.ι`,
   `M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι`, and `H ≫ p = fst _ _ ≫ p`. -/
theorem exists_minimal_subcomplex_sdr {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ∃ (M : E.Subcomplex) (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E),
      IsMinimalFibration (M.ι ≫ p) ∧
      M.ι ≫ r = 𝟙 (M : SSet.{u}) ∧
      r ≫ M.ι ≫ p = p ∧
      ι₀ ≫ H = 𝟙 E ∧
      ι₁ ≫ H = r ≫ M.ι ∧
      M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι ∧
      H ≫ p = fst _ _ ≫ p := by
  let M := minimalSubcomplex p
  let cE : Cocone ((skeletonOfMono M.ι).monotone.functor ⋙ Subcomplex.toSSetFunctor) :=
    { pt := E
      ι :=
        { app := fun n ↦ (skeletonOfMono M.ι n).ι
          naturality := fun _ _ _ ↦ rfl } }
  have hcE : IsColimit cE := (relativeCellComplexOfMono M.ι).isColimit
  have hc_colim : IsColimit ((tensorRight Δ[1]).mapCocone cE) :=
    isColimitOfPreserves (tensorRight Δ[1]) hcE
  have hnat : ∀ {m n : ℕ} (h : m ≤ n),
      Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone h) ▷ Δ[1] ≫
        (stageDeformTower p n).H = (stageDeformTower p m).H := by
    intro m n h
    induction h with
    | refl =>
      change 𝟙 ((skeletonOfMono M.ι m : SSet.{u})) ▷ Δ[1] ≫ (stageDeformTower p m).H = _
      rw [id_whiskerRight, Category.id_comp]
    | @step k hmk ih =>
      have hcomp : Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone (Nat.le_succ_of_le hmk)) =
          Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone hmk) ≫
            relativeCellComplexOfMono.r M.ι k := rfl
      rw [hcomp, comp_whiskerRight_assoc, stageDeformTower_compat p k, ih]
  let H : E ⊗ Δ[1] ⟶ E := hc_colim.desc
    { pt := E
      ι :=
        { app := fun n ↦ (stageDeformTower p n).H
          naturality := fun m n f ↦ by
            change Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone (leOfHom f)) ▷ Δ[1] ≫
              (stageDeformTower p n).H = (stageDeformTower p m).H ≫ 𝟙 E
            rw [Category.comp_id]
            exact hnat (leOfHom f) } }
  have hH_app (n : ℕ) : (skeletonOfMono M.ι n).ι ▷ Δ[1] ≫ H = (stageDeformTower p n).H :=
    hc_colim.fac _ n
  have hH₀ : ι₀ ≫ H = 𝟙 E := hcE.hom_ext fun n ↦ by
    change (skeletonOfMono M.ι n).ι ≫ ι₀ ≫ H = (skeletonOfMono M.ι n).ι ≫ 𝟙 E
    rw [← ι₀_comp_assoc, hH_app n, (stageDeformTower p n).h₀, Category.comp_id]
  have hHM : M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι := by
    have hfac : M.ι = Subcomplex.homOfLE (le_skeletonOfMono_ι M 0) ≫
        (skeletonOfMono M.ι 0).ι := rfl
    rw [hfac, comp_whiskerRight_assoc, hH_app 0, (stageDeformTower p 0).hM]
    rfl
  have hHp : H ≫ p = fst _ _ ≫ p := hc_colim.hom_ext fun n ↦ by
    change (skeletonOfMono M.ι n).ι ▷ Δ[1] ≫ H ≫ p =
      (skeletonOfMono M.ι n).ι ▷ Δ[1] ≫ fst E Δ[1] ≫ p
    rw [← Category.assoc _ H p, hH_app n, (stageDeformTower p n).hp, whiskerRight_fst_assoc]
  have hH₁_range : Subcomplex.range (ι₁ ≫ H) ≤ M := by
    rintro m _ ⟨y, rfl⟩
    obtain ⟨n, z, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj m) hcE) y
    have hcomp : (skeletonOfMono M.ι n).ι ≫ ι₁ ≫ H = ι₁ ≫ (stageDeformTower p n).H := by
      rw [← ι₁_comp_assoc, hH_app n]
    have heq : (ι₁ ≫ H).app m ((skeletonOfMono M.ι n).ι.app m z) =
        (ι₁ ≫ (stageDeformTower p n).H).app m z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcomp m) z
    change (ι₁ ≫ H).app m ((skeletonOfMono M.ι n).ι.app m z) ∈ M.obj m
    rw [heq]
    exact (stageDeformTower p n).h₁ m ⟨z, rfl⟩
  let r : E ⟶ M := Subcomplex.lift (ι₁ ≫ H) hH₁_range
  have hrι : r ≫ M.ι = ι₁ ≫ H := Subcomplex.lift_ι _ _
  have hιr : M.ι ≫ r = 𝟙 (M : SSet.{u}) := by
    rw [← cancel_mono M.ι, Category.assoc, hrι, Category.id_comp, ← ι₁_comp_assoc, hHM,
      ι₁_fst_assoc]
  have hrp : r ≫ M.ι ≫ p = p := by
    rw [← Category.assoc, hrι, Category.assoc, hHp, ι₁_fst_assoc]
  have hfibM : Fibration (M.ι ≫ p) := by
    have hret : RetractArrow (M.ι ≫ p) p :=
      { i := Arrow.homMk M.ι (𝟙 B) (by simp)
        r := Arrow.homMk r (𝟙 B) (by simp [hrp])
        retract := by ext <;> simp [hιr] }
    rw [HomotopicalAlgebra.fibration_iff]
    exact (fibrations SSet.{u}).of_retract hret
      ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  have hminM : IsMinimalFibration (M.ι ≫ p) :=
    (isMinimalFibration_iff (M.ι ≫ p)).2 ⟨hfibM, fun {n σ τ} h ↦ by
      rw [fiberwiseRelBoundaryHomotopic_iff] at h
      obtain ⟨hbd, hp', K, hK₀, hK₁, hKbd, hKp⟩ := h
      exact eq_of_minimalSubcomplex_homotopic p
        ((fiberwiseRelBoundaryHomotopic_iff p _ _).2
          ⟨by rw [← Category.assoc, hbd, Category.assoc],
            by rw [Category.assoc, hp', ← Category.assoc],
            K ≫ M.ι,
            by rw [← Category.assoc, hK₀],
            by rw [← Category.assoc, hK₁],
            by rw [← Category.assoc, hKbd, Category.assoc, Category.assoc],
            by rw [Category.assoc, hKp, Category.assoc]⟩)⟩
  exact ⟨M, r, H, hminM, hιr, hrp, hH₀, hrι.symm, hHM, hHp⟩

end SSet
