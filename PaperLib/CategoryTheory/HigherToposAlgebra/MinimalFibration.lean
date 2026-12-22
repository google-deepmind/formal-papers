module

public import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Existence and Local Triviality of Minimal Kan Fibrations

This module develops the existence of minimal sub-fibrations and the local triviality of minimal
Kan fibrations over standard simplices, following Quillen and Goerss–Jardine (Chapter I, §10):

1. **Pushout-product lifting and anodyne inclusions**: a unified lifting helper for subcomplex
   union-products (`SSet.exists_lift_unionProd`) and anodyneness of the initial-vertex inclusion
   `const 0 : Δ[0] ⟶ Δ[n]` (`SSet.anodyneExtensions_const_zero`).
2. **Equivalence relation properties of fiberwise relative boundary homotopy**: symmetry and
   transitivity of `SSet.FiberwiseRelBoundaryHomotopic` for any Kan fibration.
3. **Minimal sub-fibrations**: every Kan fibration `p : E ⟶ B` admits a subcomplex
   `M : E.Subcomplex` such that `M.ι ≫ p` is a minimal Kan fibration and `M` is a fiberwise
   strong deformation retract of `E` over `B` (`SSet.sf_ex_minimalSubfib`). In particular
   `M.ι` is both a realization `WeakEquivalence` and a Kerodon `IsWeakHomotopyEquivalence`, and
   induces fiberwise homotopy equivalences on every fiber.
4. **Goerss–Jardine rigidity and triviality over `Δ[n]`**: every endomorphism of a minimal Kan
   fibration fiberwise homotopic to the identity is an isomorphism
   (`SSet.isIso_of_isMinimalFibration_of_fiberwiseHomotopy_id`), and every minimal Kan fibration
   over `Δ[n]` is canonically isomorphic over `Δ[n]` to `F ⊗ Δ[n]`
   (`SSet.exists_iso_fiber_tensor_stdSimplex`).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MorphismProperty
  HomotopicalAlgebra

open scoped Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 1. Pushout-Product Lifting and Anodyne Inclusions -/

section AnodyneHelpers

/-- Unified lifting lemma for `S.unionProd T ↪ X ⊗ Y` against a Kan fibration `p : E ⟶ B` when
`T.ι` is anodyne. -/
lemma exists_lift_unionProd {X Y E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    (S : X.Subcomplex) (T : Y.Subcomplex) (hT : anodyneExtensions T.ι)
    (f₁ : X ⊗ (T : SSet.{u}) ⟶ E) (f₂ : (S : SSet.{u}) ⊗ Y ⟶ E) (g : X ⊗ Y ⟶ B)
    (hcompat : S.ι ▷ (T : SSet.{u}) ≫ f₁ = (S : SSet.{u}) ◁ T.ι ≫ f₂)
    (hf₁ : f₁ ≫ p = X ◁ T.ι ≫ g) (hf₂ : f₂ ≫ p = S.ι ▷ Y ≫ g) :
    ∃ H : X ⊗ Y ⟶ E,
      X ◁ T.ι ≫ H = f₁ ∧ S.ι ▷ Y ≫ H = f₂ ∧ H ≫ p = g := by
  have hpo := Subcomplex.unionProd.isPushout S T
  let φ : (S.unionProd T : SSet.{u}) ⟶ E := hpo.desc f₁ f₂ hcompat
  have hsq : CommSq φ (S.unionProd T).ι p g := by
    refine ⟨hpo.hom_ext ?_ ?_⟩
    · rw [hpo.inl_desc_assoc, hf₁, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [hpo.inr_desc_assoc, hf₂, Subcomplex.unionProd.ι₂_ι_assoc]
  have := anodyneExtensions_unionProd_ι S T hT p (mem_fibrations p)
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hsq.fac_left, hpo.inl_desc]
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hsq.fac_left, hpo.inr_desc]

private lemma whiskerLeft_const_zero (X Y : SSet.{u}) :
    X ◁ (const (X := Y) (stdSimplex.obj₀Equiv.{u}.symm 0) : Y ⟶ Δ[1]) =
      fst X Y ≫ ι₀ := by
  ext : 1 <;> simp [comp_const]

private lemma whiskerLeft_const_one (X Y : SSet.{u}) :
    X ◁ (const (X := Y) (stdSimplex.obj₀Equiv.{u}.symm 1) : Y ⟶ Δ[1]) =
      fst X Y ≫ ι₁ := by
  ext : 1 <;> simp [comp_const]

/-- The inclusion `const 0 : Δ[0] ⟶ Δ[n]` of the initial vertex is an anodyne extension, being a
direct retract of `ι₀ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]`. -/
lemma anodyneExtensions_const_zero (n : ℕ) :
    anodyneExtensions (const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))) :
      Δ[0] ⟶ Δ[n]) := by
  let v₀ : Δ[n] _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))
  let g : (Δ[n] : SSet.{u}) ⟶ Δ[1] :=
    yonedaEquiv.symm (stdSimplex.objMk (m := op ⦋n⦌)
      ⟨fun i ↦ if i = 0 then 0 else 1, fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (hj ▸ hij)) hi
        · exact le_rfl⟩)
  have hret : RetractArrow (const v₀ : Δ[0] ⟶ Δ[n]) (ι₀ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]) :=
    { i := CategoryTheory.Arrow.homMk (const v₀) (lift (𝟙 Δ[n]) g) (by
        dsimp only [CategoryTheory.Arrow.mk_hom]
        refine CartesianMonoidalCategory.hom_ext _ _ (by ext ⟨⟨m⟩⟩ x; rfl) ?_
        apply NatTrans.ext; funext m
        induction m using Opposite.rec with | op m =>
        induction m using SimplexCategory.rec with | _ m =>
        ext x k
        change (g.app (op ⦋m⦌)
            ((const (stdSimplex.const n 0 (op ⦋0⦌))).app (op ⦋m⦌) x) k).val =
          ((const (stdSimplex.const 1 0 (op ⦋0⦌))).app (op ⦋m⦌)
            ((const (stdSimplex.const n 0 (op ⦋0⦌))).app (op ⦋m⦌) x) k).val
        rw [stdSimplex.hom_app_apply, Equiv.apply_symm_apply, stdSimplex.const_app_apply,
          stdSimplex.const_app_apply]
        rfl)
      r := CategoryTheory.Arrow.homMk (stdSimplex.isTerminalObj₀.from Δ[n])
        (stdSimplex.contraction n).h (by
          dsimp only [CategoryTheory.Arrow.mk_hom]
          rw [(stdSimplex.contraction n).h₀, comp_const])
      retract := by
        ext : 1
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · change lift (𝟙 Δ[n]) g ≫ (stdSimplex.contraction n).h = 𝟙 Δ[n]
          ext ⟨⟨m⟩⟩ x k
          change ((stdSimplex.contraction n).h.app (op ⦋m⦌) (x, g.app (op ⦋m⦌) x) k).val =
            (x k).val
          rw [stdSimplex.contraction_h_app_apply, stdSimplex.hom_app_apply, Equiv.apply_symm_apply]
          change (if (if x k = 0 then (0 : Fin 2) else 1) = 0 then
            (0 : Fin (n + 1)) else x k).val = (x k).val
          by_cases hxk : x k = 0 <;> simp [hxk] }
  exact anodyneExtensions.of_retract hret (anodyneExtensions_ι₀ Δ[n])

end AnodyneHelpers

/-! ### 2. Equivalence Relation Properties of Fiberwise Relative Boundary Homotopy -/

section HomotopyEquivRel

variable {E B : SSet.{u}}

private lemma whiskerLeft_horn₂₀_isPushout (X : SSet.{u}) :
    IsPushout (X ◁ stdSimplex.{u}.δ (1 : Fin 2)) (X ◁ stdSimplex.{u}.δ (1 : Fin 2))
      (X ◁ horn₂₀.ι₀₁) (X ◁ horn₂₀.ι₀₂) :=
  horn₂₀.isPushout.{u}.map (MonoidalCategory.tensorLeft X)

private lemma whiskerLeft_horn₂₁_isPushout (X : SSet.{u}) :
    IsPushout (X ◁ stdSimplex.{u}.δ (0 : Fin 2)) (X ◁ stdSimplex.{u}.δ (1 : Fin 2))
      (X ◁ horn₂₁.ι₀₁) (X ◁ horn₂₁.ι₁₂) :=
  horn₂₁.isPushout.{u}.map (MonoidalCategory.tensorLeft X)

private lemma whiskerLeft_horn₂₂_isPushout (X : SSet.{u}) :
    IsPushout (X ◁ stdSimplex.{u}.δ (0 : Fin 2)) (X ◁ stdSimplex.{u}.δ (0 : Fin 2))
      (X ◁ horn₂₂.ι₀₂) (X ◁ horn₂₂.ι₁₂) :=
  horn₂₂.isPushout.{u}.map (MonoidalCategory.tensorLeft X)

private lemma stdSimplex_δ_one_comp_δ_zero :
    stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  yonedaEquiv.injective (by ext k; fin_cases k; rfl)

private lemma stdSimplex_δ_zero_comp_δ_zero :
    stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  yonedaEquiv.injective (by ext k; fin_cases k; rfl)

private lemma stdSimplex_δ_one_comp_δ_one :
    stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  yonedaEquiv.injective (by ext k; fin_cases k; rfl)

private lemma stdSimplex_δ_two_comp_σ_one :
    stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] :=
  yonedaEquiv.injective (by ext k; fin_cases k <;> rfl)

private lemma stdSimplex_δ_one_comp_σ_one :
    stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 Δ[1] :=
  yonedaEquiv.injective (by ext k; fin_cases k <;> rfl)

private lemma stdSimplex_δ_zero_comp_σ_one :
    stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      const (stdSimplex.obj₀Equiv.{u}.symm 1) :=
  yonedaEquiv.injective (by ext k; fin_cases k <;> rfl)

private lemma stdSimplex_δ_one_comp_σ_zero :
    stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] :=
  yonedaEquiv.injective (by ext k; fin_cases k <;> rfl)

private lemma stdSimplex_δ_zero_comp_σ_zero :
    stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] :=
  yonedaEquiv.injective (by ext k; fin_cases k <;> rfl)

private lemma stdSimplex_δ_two_comp_σ_zero :
    stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      const (stdSimplex.obj₀Equiv.{u}.symm 0) := by
  apply yonedaEquiv.injective; ext k; fin_cases k <;> rfl

private lemma fstStdSimplexZero_comp_ι₀ (X : SSet.{u}) :
    (fstStdSimplexZeroIso X).hom ≫ ι₀ = X ◁ stdSimplex.δ (1 : Fin 2) := by
  rw [fstStdSimplexZeroIso_hom, whiskerLeft_stdSimplex_δ_one]

private lemma fstStdSimplexZero_comp_ι₁ (X : SSet.{u}) :
    (fstStdSimplexZeroIso X).hom ≫ ι₁ = X ◁ stdSimplex.δ (0 : Fin 2) := by
  rw [fstStdSimplexZeroIso_hom, whiskerLeft_stdSimplex_δ_zero]

private lemma ι₀_comp_whiskerLeft_δ_zero {X Y : SSet.{u}} (W : X ⊗ Δ[2] ⟶ Y) :
    ι₀ ≫ X ◁ stdSimplex.δ (0 : Fin 3) ≫ W =
      ι₁ ≫ X ◁ stdSimplex.δ (2 : Fin 3) ≫ W := by
  rw [← cancel_epi (fstStdSimplexZeroIso X).hom, reassoc_of% fstStdSimplexZero_comp_ι₀,
    reassoc_of% fstStdSimplexZero_comp_ι₁, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, stdSimplex_δ_one_comp_δ_zero]

private lemma ι₁_comp_whiskerLeft_δ_zero {X Y : SSet.{u}} (W : X ⊗ Δ[2] ⟶ Y) :
    ι₁ ≫ X ◁ stdSimplex.δ (0 : Fin 3) ≫ W =
      ι₁ ≫ X ◁ stdSimplex.δ (1 : Fin 3) ≫ W := by
  rw [← cancel_epi (fstStdSimplexZeroIso X).hom, reassoc_of% fstStdSimplexZero_comp_ι₁,
    reassoc_of% fstStdSimplexZero_comp_ι₁, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, stdSimplex_δ_zero_comp_δ_zero]

private lemma ι₀_comp_whiskerLeft_δ_one {X Y : SSet.{u}} (W : X ⊗ Δ[2] ⟶ Y) :
    ι₀ ≫ X ◁ stdSimplex.δ (1 : Fin 3) ≫ W =
      ι₀ ≫ X ◁ stdSimplex.δ (2 : Fin 3) ≫ W := by
  rw [← cancel_epi (fstStdSimplexZeroIso X).hom, reassoc_of% fstStdSimplexZero_comp_ι₀,
    reassoc_of% fstStdSimplexZero_comp_ι₀, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, stdSimplex_δ_one_comp_δ_one]

private lemma ι₁_comp_whiskerLeft_δ_one {X Y : SSet.{u}} (W : X ⊗ Δ[2] ⟶ Y) :
    ι₁ ≫ X ◁ stdSimplex.δ (1 : Fin 3) ≫ W =
      ι₁ ≫ X ◁ stdSimplex.δ (0 : Fin 3) ≫ W := (ι₁_comp_whiskerLeft_δ_zero W).symm

private lemma ι₀_comp_whiskerLeft_δ_two {X Y : SSet.{u}} (W : X ⊗ Δ[2] ⟶ Y) :
    ι₀ ≫ X ◁ stdSimplex.δ (2 : Fin 3) ≫ W =
      ι₀ ≫ X ◁ stdSimplex.δ (1 : Fin 3) ≫ W := (ι₀_comp_whiskerLeft_δ_one W).symm

private lemma ι₁_comp_whiskerLeft_δ_two {X Y : SSet.{u}} (W : X ⊗ Δ[2] ⟶ Y) :
    ι₁ ≫ X ◁ stdSimplex.δ (2 : Fin 3) ≫ W =
      ι₀ ≫ X ◁ stdSimplex.δ (0 : Fin 3) ≫ W := (ι₀_comp_whiskerLeft_δ_zero W).symm

/-- For a Kan fibration `p`, if `σ` is fiberwise rel-boundary homotopic to both `τ` and `ρ`, then
`τ` is fiberwise rel-boundary homotopic to `ρ`. -/
private lemma mlzFib_symm_trans {p : E ⟶ B} [Fibration p] {n : ℕ}
    {σ τ ρ : Δ[n] ⟶ E}
    (h₁ : FiberwiseRelBoundaryHomotopic p σ τ)
    (h₂ : FiberwiseRelBoundaryHomotopic p σ ρ) :
    FiberwiseRelBoundaryHomotopic p τ ρ := by
  rw [fiberwiseRelBoundaryHomotopic_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hbd₁, hp₁, H₁, h₁₀, h₁₁, hrel₁, hH₁⟩
  rcases h₂ with ⟨hbd₂, hp₂, H₂, h₂₀, h₂₁, hrel₂, hH₂⟩
  have hpo := whiskerLeft_horn₂₀_isPushout (Δ[n] : SSet.{u})
  let f₁ : (Δ[n] : SSet.{u}) ⊗ (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ E :=
    hpo.desc H₁ H₂ (by
      rw [whiskerLeft_stdSimplex_δ_one, Category.assoc, Category.assoc, h₁₀, h₂₀])
  let f₂ : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ E := fst _ _ ≫ ∂Δ[n].ι ≫ σ
  have hpo_bd := whiskerLeft_horn₂₀_isPushout (∂Δ[n] : SSet.{u})
  have hcompat : ∂Δ[n].ι ▷ (Λ[2, (0 : Fin 3)] : SSet.{u}) ≫ f₁ =
      (∂Δ[n] : SSet.{u}) ◁ Λ[2, (0 : Fin 3)].ι ≫ f₂ := by
    refine hpo_bd.hom_ext ?_ ?_
    · rw [whisker_exchange_assoc, hpo.inl_desc, hrel₁]
      simp [f₂, whiskerLeft_fst_assoc]
    · rw [whisker_exchange_assoc, hpo.inr_desc, hrel₂]
      simp [f₂, whiskerLeft_fst_assoc]
  have hf₁ : f₁ ≫ p =
      (Δ[n] : SSet.{u}) ◁ Λ[2, (0 : Fin 3)].ι ≫ fst _ _ ≫ σ ≫ p := by
    refine hpo.hom_ext ?_ ?_
    · rw [hpo.inl_desc_assoc, hH₁]; simp [whiskerLeft_fst_assoc]
    · rw [hpo.inr_desc_assoc, hH₂]; simp [whiskerLeft_fst_assoc]
  have hf₂ : f₂ ≫ p = ∂Δ[n].ι ▷ Δ[2] ≫ fst _ _ ≫ σ ≫ p := by
    simp [f₂, whiskerRight_fst_assoc]
  obtain ⟨W, hW₁, hW₂, hWp⟩ := exists_lift_unionProd ∂Δ[n] Λ[2, (0 : Fin 3)]
    (.horn_ι 0) f₁ f₂ (fst _ _ ≫ σ ≫ p) hcompat hf₁ hf₂
  have hW_δ2 : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3) ≫ W = H₁ := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inl_desc]
  have hW_δ1 : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ W = H₂ := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inr_desc]
  refine ⟨hbd₁.symm.trans hbd₂, hp₁.symm.trans hp₂,
    (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3) ≫ W, ?_, ?_, ?_, ?_⟩
  · rw [ι₀_comp_whiskerLeft_δ_zero, hW_δ2, h₁₁]
  · rw [ι₁_comp_whiskerLeft_δ_zero, hW_δ1, h₂₁]
  · rw [← whisker_exchange_assoc, hW₂]
    simp [f₂, whiskerLeft_fst_assoc, hbd₁]
  · rw [Category.assoc, hWp]
    simp [whiskerLeft_fst_assoc, hp₁]

/-- Symmetry of fiberwise relative boundary homotopy for a Kan fibration. -/
private lemma mlzFib_symm {p : E ⟶ B} [Fibration p] {n : ℕ}
    {σ τ : Δ[n] ⟶ E} (h : FiberwiseRelBoundaryHomotopic p σ τ) :
    FiberwiseRelBoundaryHomotopic p τ σ :=
  mlzFib_symm_trans h (.refl p σ)

/-- Transitivity of fiberwise relative boundary homotopy for a Kan fibration. -/
private lemma mlzFib_trans {p : E ⟶ B} [Fibration p] {n : ℕ}
    {σ τ ρ : Δ[n] ⟶ E} (h₁ : FiberwiseRelBoundaryHomotopic p σ τ)
    (h₂ : FiberwiseRelBoundaryHomotopic p τ ρ) :
    FiberwiseRelBoundaryHomotopic p σ ρ :=
  mlzFib_symm_trans (mlzFib_symm h₁) h₂

end HomotopyEquivRel

/-! ### 3. Degenerate Uniqueness and Minimal Sub-Fibrations -/

section MinimalSubfibration

/-- Two degenerate simplices in any simplicial set with identical faces are equal. -/
lemma eq_of_σ_of_δ_eq {X : SSet.{u}} {n : ℕ} {j k : Fin (n + 1)} {a b : X _⦋n⦌}
    (h : ∀ i : Fin (n + 2), X.δ i (X.σ j a) = X.δ i (X.σ k b)) :
    X.σ j a = X.σ k b := by
  have aux : ∀ {j k : Fin (n + 1)} {a b : X _⦋n⦌}, j < k →
      (∀ i : Fin (n + 2), X.δ i (X.σ j a) = X.δ i (X.σ k b)) →
      X.σ j a = X.σ k b := by
    intro j k a b hjk h
    obtain _ | m := n
    · exact absurd hjk (by omega)
    obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k', rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    have hle : j' ≤ k' := by
      rw [Fin.lt_def] at hjk
      change j'.val ≤ k'.val
      simpa using Nat.lt_succ_iff.1 hjk
    have h1 : a = X.σ k' (X.δ j'.castSucc b) := by
      have hi := h j'.castSucc.castSucc
      rw [δ_comp_σ_self_apply] at hi
      rw [hi]
      exact ConcreteCategory.congr_hom (X.δ_comp_σ_of_le (i := j'.castSucc) (j := k')
        (Fin.castSucc_le_castSucc_iff.2 hle)) b
    have h2 : b = X.σ j' (X.δ k'.succ a) := by
      have hi := (h k'.succ.succ).symm
      rw [δ_comp_σ_succ_apply] at hi
      rw [hi]
      exact ConcreteCategory.congr_hom (X.δ_comp_σ_of_gt (i := k'.succ) (j := j')
        (Fin.castSucc_lt_succ_iff.2 hle)) a
    have hb : X.σ j' (X.δ j'.castSucc b) = b := by
      conv_lhs => rw [h2, δ_comp_σ_self_apply]
      exact h2.symm
    rw [h1]
    have hσσ : X.σ j'.castSucc (X.σ k' (X.δ j'.castSucc b)) =
        X.σ k'.succ (X.σ j' (X.δ j'.castSucc b)) :=
      ConcreteCategory.congr_hom (X.σ_comp_σ hle) (X.δ j'.castSucc b)
    rw [hσσ, hb]
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact aux hlt h
  · have hab : a = b := by
      simpa [δ_comp_σ_self_apply] using h j.castSucc
    rw [hab]
  · exact (aux hgt (fun i ↦ (h i).symm)).symm

/-- Build a subcomplex from a family of sets of `n`-simplices closed under all face maps `δ` and
degeneracy maps `σ`. -/
private def subcomplexOfClosed (E : SSet.{u}) (S : ∀ n : ℕ, Set (E _⦋n⦌))
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)) {x : E _⦋n + 1⦌},
      x ∈ S (n + 1) → E.δ i x ∈ S n)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)) {x : E _⦋n⦌},
      x ∈ S n → E.σ i x ∈ S (n + 1)) :
    E.Subcomplex where
  obj m := S m.unop.len
  map {m n} f x hx := by
    induction m using Opposite.rec with | op m =>
    induction n using Opposite.rec with | op n =>
    induction m using SimplexCategory.rec with | _ m =>
    induction n using SimplexCategory.rec with | _ n =>
    suffices ∀ (k : ℕ) (n m : ℕ) (g : ⦋n⦌ ⟶ ⦋m⦌) (y : E _⦋m⦌),
        n + m ≤ k → y ∈ S m → E.map g.op y ∈ S n from
      this (n + m) n m f.unop x le_rfl hx
    intro k
    induction k with
    | zero =>
      intro n m g y hk hy
      obtain rfl : n = 0 := by omega
      obtain rfl : m = 0 := by omega
      have hg : g = 𝟙 ⦋0⦌ := by
        ext i
        exact (Nat.lt_one_iff.1 (g.toOrderHom i).isLt).trans (Nat.lt_one_iff.1 i.isLt).symm
      simpa [hg] using hy
    | succ k ih =>
      intro n m g y hk hy
      by_cases hinj : Function.Injective g.toOrderHom
      · by_cases hsurj : Function.Surjective g.toOrderHom
        · have hcard : n + 1 = m + 1 := by
            simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
          obtain rfl : n = m := Nat.succ.inj hcard
          have hmono : Mono g := SimplexCategory.mono_iff_injective.2 hinj
          have hg : g = 𝟙 ⦋n⦌ := SimplexCategory.eq_id_of_mono g
          simpa [hg] using hy
        · obtain _ | m := m
          · exact absurd (fun j ↦ ⟨0, Fin.ext <|
              (Nat.lt_one_iff.1 (g.toOrderHom 0).isLt).trans
                (Nat.lt_one_iff.1 j.isLt).symm⟩) hsurj
          obtain ⟨i, g', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective g hsurj
          rw [op_comp, Functor.map_comp, comp_apply]
          exact ih n m g' (E.δ i y) (by omega) (hδ i hy)
      · obtain _ | n := n
        · exact absurd (fun a b _ ↦ Fin.ext <|
            (Nat.lt_one_iff.1 a.isLt).trans (Nat.lt_one_iff.1 b.isLt).symm) hinj
        obtain ⟨i, g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective g hinj
        rw [op_comp, Functor.map_comp, comp_apply]
        exact hσ i (ih n m g' y (by omega) hy)

private def setoid_fiberwiseRelBoundary {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (n : ℕ) :
    Setoid (E _⦋n⦌) where
  r x y := FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)
  iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ mlzFib_symm h, fun h₁ h₂ ↦ mlzFib_trans h₁ h₂⟩

private noncomputable def chooseMinimalRep {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    (S_prev : Set (E _⦋n⦌)) :
    Quotient ((setoid_fiberwiseRelBoundary p (n + 1)).comap
      (Subtype.val : {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ S_prev} → E _⦋n + 1⦌)) →
    {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ S_prev} :=
  fun q ↦
    @dite _ (∃ z : {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ S_prev},
        Quotient.mk _ z = q ∧ z.val ∈ E.degenerate (n + 1))
      (Classical.propDecidable _)
      (fun h ↦ h.choose)
      (fun _ ↦ Quotient.out q)

private lemma chooseMinimalRep_mk {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    (S_prev : Set (E _⦋n⦌))
    (q : Quotient ((setoid_fiberwiseRelBoundary p (n + 1)).comap
      (Subtype.val : {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ S_prev} → E _⦋n + 1⦌))) :
    Quotient.mk _ (chooseMinimalRep p S_prev q) = q := by
  unfold chooseMinimalRep
  by_cases h : ∃ z : {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ S_prev},
      Quotient.mk _ z = q ∧ z.val ∈ E.degenerate (n + 1)
  · simp [h, h.choose_spec.1]
  · simp [h, Quotient.out_eq q]

/-- Recursive family of minimal simplices of a Kan fibration `p : E ⟶ B`. -/
private noncomputable def minimalSimplices {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (n : ℕ) :
    Set (E _⦋n⦌) :=
  Nat.rec
    (Set.ofPred fun x ↦
      Quotient.out (Quotient.mk (setoid_fiberwiseRelBoundary p 0) x) = x)
    (fun m S_prev ↦
      Set.ofPred fun x ↦
        ∃ hx : ∀ i : Fin (m + 2), E.δ i x ∈ S_prev,
          (chooseMinimalRep p S_prev (Quotient.mk _ ⟨x, hx⟩)).val = x)
    n

private lemma mem_minimalSimplices_succ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {x : E _⦋n + 1⦌} :
    x ∈ minimalSimplices p (n + 1) ↔
      ∃ hx : ∀ i : Fin (n + 2), E.δ i x ∈ minimalSimplices p n,
        (chooseMinimalRep p (minimalSimplices p n) (Quotient.mk _ ⟨x, hx⟩)).val = x :=
  Iff.rfl

private lemma minimalSimplices_δ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    (i : Fin (n + 2)) {x : E _⦋n + 1⦌} (hx : x ∈ minimalSimplices p (n + 1)) :
    E.δ i x ∈ minimalSimplices p n :=
  (mem_minimalSimplices_succ p).1 hx |>.1 i

private lemma minimalSimplices_σ_of_cand {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    (j : Fin (n + 1)) {y : E _⦋n⦌}
    (hcand : ∀ i : Fin (n + 2), E.δ i (E.σ j y) ∈ minimalSimplices p n) :
    E.σ j y ∈ minimalSimplices p (n + 1) := by
  rw [mem_minimalSimplices_succ]
  refine ⟨hcand, ?_⟩
  set q := Quotient.mk ((setoid_fiberwiseRelBoundary p (n + 1)).comap
    (Subtype.val : {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ minimalSimplices p n} →
      E _⦋n + 1⦌))
    ⟨E.σ j y, hcand⟩
  have hex : ∃ z : {x : E _⦋n + 1⦌ // ∀ i, E.δ i x ∈ minimalSimplices p n},
      Quotient.mk _ z = q ∧ z.val ∈ E.degenerate (n + 1) :=
    ⟨⟨E.σ j y, hcand⟩, rfl, E.σ_mem_degenerate j y⟩
  have hspec := hex.choose_spec
  have hchoose : chooseMinimalRep p (minimalSimplices p n) q = hex.choose := by
    simp [chooseMinimalRep, hex]
  rw [hchoose]
  have hrel : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm hex.choose.val)
      (yonedaEquiv.symm (E.σ j y)) := Quotient.exact hspec.1
  rw [fiberwiseRelBoundaryHomotopic_iff] at hrel
  have hfaces : ∀ i : Fin (n + 2), E.δ i hex.choose.val = E.δ i (E.σ j y) := fun i ↦ by
    have hi := congrArg yonedaEquiv (boundary.ι i ≫= hrel.1)
    simpa [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] using hi
  have hdeg : hex.choose.val ∈ ⋃ k : Fin (n + 1), Set.range (E.σ k) := by
    simpa [degenerate_eq_iUnion_range_σ] using hspec.2
  rw [Set.mem_iUnion] at hdeg
  obtain ⟨k, b, hb⟩ := hdeg
  rw [← hb] at hfaces ⊢
  exact eq_of_σ_of_δ_eq hfaces

private lemma minimalSimplices_σ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ∀ {n : ℕ} (j : Fin (n + 1)) {y : E _⦋n⦌},
      y ∈ minimalSimplices p n → E.σ j y ∈ minimalSimplices p (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro j y hy
    refine minimalSimplices_σ_of_cand p j fun i ↦ ?_
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    fin_cases i
    · change E.δ (0 : Fin 1).castSucc (E.σ 0 y) ∈ _; rwa [δ_comp_σ_self_apply]
    · change E.δ (0 : Fin 1).succ (E.σ 0 y) ∈ _; rwa [δ_comp_σ_succ_apply]
  | succ m ih =>
    intro j y hy
    refine minimalSimplices_σ_of_cand p j fun i ↦ ?_
    rcases lt_trichotomy i j.castSucc with hlt | rfl | hgt
    · obtain ⟨i', rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
      obtain ⟨j', rfl⟩ := j.eq_succ_of_ne_zero (by
        intro hj0; subst hj0; exact absurd hlt (Fin.not_lt_zero _))
      have hle' : i' ≤ j'.castSucc := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hlt; simp at hlt ⊢; omega
      rw [δ_comp_σ_of_le_apply hle']
      exact ih j' (minimalSimplices_δ p i' hy)
    · rw [δ_comp_σ_self_apply]; exact hy
    · have hle : j.succ ≤ i := Fin.le_def.2 (Nat.succ_le_of_lt hgt)
      rcases eq_or_lt_of_le hle with rfl | hgt'
      · rw [δ_comp_σ_succ_apply]; exact hy
      · obtain ⟨i', rfl⟩ := i.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hgt)
        obtain ⟨j', rfl⟩ := j.eq_castSucc_of_ne_last (by
          intro hjl
          rw [hjl, Fin.succ_last] at hgt'
          exact absurd hgt' (not_lt_of_ge (Fin.le_last _)))
        have hgt'' : j'.castSucc < i' := by
          rw [Fin.lt_def] at hgt' ⊢; simp at hgt' ⊢; omega
        rw [δ_comp_σ_of_gt_apply hgt'']
        exact ih j' (minimalSimplices_δ p i' hy)

/-- The minimal subcomplex `minimalSubcomplex p : E.Subcomplex` of a Kan fibration `p : E ⟶ B`. -/
private noncomputable def minimalSubcomplex {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    E.Subcomplex :=
  subcomplexOfClosed E (minimalSimplices p)
    (fun i _ hx ↦ minimalSimplices_δ p i hx)
    (fun i _ hx ↦ minimalSimplices_σ p i hx)

private lemma minimalSubcomplex_unique {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {x y : E _⦋n⦌} (hx : x ∈ minimalSimplices p n) (hy : y ∈ minimalSimplices p n)
    (h : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)) :
    x = y := by
  obtain _ | m := n
  · have hq : Quotient.mk (setoid_fiberwiseRelBoundary p 0) x =
        Quotient.mk (setoid_fiberwiseRelBoundary p 0) y := Quotient.sound h
    exact hx.symm.trans ((congrArg Quotient.out hq).trans hy)
  · rcases (mem_minimalSimplices_succ p).1 hx with ⟨hxc, hxr⟩
    rcases (mem_minimalSimplices_succ p).1 hy with ⟨hyc, hyr⟩
    have hq : Quotient.mk ((setoid_fiberwiseRelBoundary p (m + 1)).comap
        (Subtype.val : {z : E _⦋m + 1⦌ // ∀ i, E.δ i z ∈ minimalSimplices p m} →
          E _⦋m + 1⦌))
        ⟨x, hxc⟩ = Quotient.mk _ ⟨y, hyc⟩ := Quotient.sound h
    exact hxr.symm.trans ((congrArg (fun q ↦ (chooseMinimalRep p (minimalSimplices p m) q).val)
      hq).trans hyr)

private lemma minimalSubcomplex_exists_rep {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    (σ : Δ[n] ⟶ E)
    (hbd : Subcomplex.range (∂Δ[n].ι ≫ σ) ≤ minimalSubcomplex p) :
    ∃ τ : Δ[n] ⟶ E,
      Subcomplex.range τ ≤ minimalSubcomplex p ∧
      FiberwiseRelBoundaryHomotopic p σ τ := by
  let x : E _⦋n⦌ := yonedaEquiv σ
  obtain _ | m := n
  · let y : E _⦋0⦌ := Quotient.out (Quotient.mk (setoid_fiberwiseRelBoundary p 0) x)
    have hy : y ∈ minimalSimplices p 0 := by
      change Quotient.out (Quotient.mk (setoid_fiberwiseRelBoundary p 0) y) = y
      rw [Quotient.out_eq]
    have hrel : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm y) (yonedaEquiv.symm x) :=
      @Quotient.exact _ (setoid_fiberwiseRelBoundary p 0) _ _
        (Quotient.out_eq (Quotient.mk (setoid_fiberwiseRelBoundary p 0) x))
    refine ⟨yonedaEquiv.symm y, ?_, ?_⟩
    · rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
      exact hy
    · simpa [x] using mlzFib_symm hrel
  · have hcand : ∀ i : Fin (m + 2), E.δ i x ∈ minimalSimplices p m := fun i ↦ by
      have hi : E.δ i x =
          (boundary.ι i ≫ ∂Δ[m + 1].ι ≫ σ).app _ (yonedaEquiv (𝟙 Δ[m])) := by
        rw [← stdSimplex.yonedaEquiv_eq_app_id, boundary.ι_ι_assoc,
          stdSimplex.yonedaEquiv_δ_comp]
      rw [hi]
      exact hbd _ ⟨(boundary.ι i).app _ (yonedaEquiv (𝟙 Δ[m])), rfl⟩
    set q := Quotient.mk ((setoid_fiberwiseRelBoundary p (m + 1)).comap
      (Subtype.val : {z : E _⦋m + 1⦌ // ∀ i, E.δ i z ∈ minimalSimplices p m} →
        E _⦋m + 1⦌))
      ⟨x, hcand⟩
    let y := chooseMinimalRep p (minimalSimplices p m) q
    have hy_mk : Quotient.mk _ y = q := chooseMinimalRep_mk p (minimalSimplices p m) q
    have hy : y.val ∈ minimalSimplices p (m + 1) :=
      (mem_minimalSimplices_succ p).2 ⟨y.property, by rw [hy_mk]⟩
    have hrel : FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm y.val) (yonedaEquiv.symm x) :=
      Quotient.exact hy_mk
    refine ⟨yonedaEquiv.symm y.val, ?_, ?_⟩
    · rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
      exact hy
    · simpa [x] using mlzFib_symm hrel

/-- Inductive step data for building the fiberwise strong deformation retraction of `E` onto
`minimalSubcomplex p` along `skeletonOfMono (minimalSubcomplex p).ι`. -/
private structure DeformStep {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (d : ℕ) where
  H : (skeletonOfMono (minimalSubcomplex p).ι d : SSet.{u}) ⊗ Δ[1] ⟶ E
  h₀ : ι₀ ≫ H = (skeletonOfMono (minimalSubcomplex p).ι d).ι
  h₁ : Subcomplex.range (ι₁ ≫ H) ≤ minimalSubcomplex p
  hp : H ≫ p = fst _ _ ≫ (skeletonOfMono (minimalSubcomplex p).ι d).ι ≫ p

private noncomputable def deformStepZero {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    DeformStep p 0 where
  H := fst _ _ ≫ (skeletonOfMono (minimalSubcomplex p).ι 0).ι
  h₀ := by simp
  h₁ := by
    rw [ι₁_fst_assoc]
    rintro m _ ⟨⟨x, hx⟩, rfl⟩
    rw [skeletonOfMono_zero] at hx
    rcases hx with ⟨y, rfl⟩
    exact y.property
  hp := by simp

private lemma deformStep_cell {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {d : ℕ}
    (s : DeformStep p d) (c : relativeCellComplexOfMono.Cell (minimalSubcomplex p).ι d) :
    ∃ Hc : Δ[d] ⊗ Δ[1] ⟶ E,
      ∂Δ[d].ι ▷ Δ[1] ≫ Hc =
        (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t (minimalSubcomplex p).ι d) ▷ Δ[1] ≫
          s.H ∧
      ι₀ ≫ Hc = c.map ∧
      Subcomplex.range (ι₁ ≫ Hc) ≤ minimalSubcomplex p ∧
      Hc ≫ p = fst _ _ ≫ c.map ≫ p := by
  let t_c : (∂Δ[d] : SSet.{u}) ⟶ skeletonOfMono (minimalSubcomplex p).ι d :=
    c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t (minimalSubcomplex p).ι d
  have ht_c : t_c ≫ (skeletonOfMono (minimalSubcomplex p).ι d).ι = ∂Δ[d].ι ≫ c.map := by
    dsimp [t_c]
    rw [Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
  obtain ⟨Hc', hHc'₀, hHc'₂, hHc'p⟩ := exists_lift_cylinder_ι₀_of_mono ∂Δ[d].ι p
    (fst _ _ ≫ c.map ≫ p) c.map (t_c ▷ Δ[1] ≫ s.H)
    (by rw [ι₀_fst_assoc])
    (by rw [Category.assoc, s.hp, whiskerRight_fst_assoc, reassoc_of% ht_c,
      whiskerRight_fst_assoc])
    (by rw [ι₀_comp_assoc, s.h₀, ht_c])
  let σ' : Δ[d] ⟶ E := ι₁ ≫ Hc'
  have hbd_σ' : Subcomplex.range (∂Δ[d].ι ≫ σ') ≤ minimalSubcomplex p := by
    have h1 : ∂Δ[d].ι ≫ σ' = t_c ≫ ι₁ ≫ s.H := by
      dsimp [σ']; rw [← ι₁_comp_assoc, hHc'₂, ← ι₁_comp_assoc]
    rw [h1, Subcomplex.range_comp]
    exact (Subcomplex.image_le_range _ _).trans s.h₁
  obtain ⟨τ, hτM, hτrel⟩ := minimalSubcomplex_exists_rep p σ' hbd_σ'
  rw [fiberwiseRelBoundaryHomotopic_iff] at hτrel
  rcases hτrel with ⟨hbd_τ, hp_τ, K, hK₀, hK₁, hKrel, hKp⟩
  have hpo := whiskerLeft_horn₂₁_isPushout (Δ[d] : SSet.{u})
  let f₁ : (Δ[d] : SSet.{u}) ⊗ (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ E :=
    hpo.desc Hc' K (by
      rw [whiskerLeft_stdSimplex_δ_zero, whiskerLeft_stdSimplex_δ_one,
        Category.assoc, Category.assoc, hK₀])
  let f₂ : (∂Δ[d] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
    (∂Δ[d] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2) ≫ t_c ▷ Δ[1] ≫ s.H
  have hpo_bd := whiskerLeft_horn₂₁_isPushout (∂Δ[d] : SSet.{u})
  have hcompat : ∂Δ[d].ι ▷ (Λ[2, (1 : Fin 3)] : SSet.{u}) ≫ f₁ =
      (∂Δ[d] : SSet.{u}) ◁ Λ[2, (1 : Fin 3)].ι ≫ f₂ := by
    refine hpo_bd.hom_ext ?_ ?_
    · rw [whisker_exchange_assoc, hpo.inl_desc, hHc'₂]
      dsimp [f₂]
      rw [← whiskerLeft_comp_assoc, horn.ι_ι, ← whiskerLeft_comp_assoc,
        stdSimplex_δ_two_comp_σ_one, whiskerLeft_id, Category.id_comp]
    · rw [whisker_exchange_assoc, hpo.inr_desc, hKrel]
      dsimp [f₂]
      rw [← whiskerLeft_comp_assoc, horn.ι_ι, ← whiskerLeft_comp_assoc,
        stdSimplex_δ_zero_comp_σ_one, whiskerLeft_const_one, Category.assoc, ι₁_comp_assoc]
      have hbd_eq : ∂Δ[d].ι ≫ σ' = t_c ≫ ι₁ ≫ s.H := by
        dsimp [σ']; rw [← ι₁_comp_assoc, hHc'₂, ← ι₁_comp_assoc]
      rw [hbd_eq]
  have hf₁ : f₁ ≫ p =
      (Δ[d] : SSet.{u}) ◁ Λ[2, (1 : Fin 3)].ι ≫ fst _ _ ≫ c.map ≫ p := by
    refine hpo.hom_ext ?_ ?_
    · rw [hpo.inl_desc_assoc, hHc'p]; simp [whiskerLeft_fst_assoc]
    · rw [hpo.inr_desc_assoc, hKp]
      have hσ'p : σ' ≫ p = c.map ≫ p := by
        dsimp [σ']; rw [Category.assoc, hHc'p, ι₁_fst_assoc]
      rw [hσ'p]; simp [whiskerLeft_fst_assoc]
  have hf₂ : f₂ ≫ p = ∂Δ[d].ι ▷ Δ[2] ≫ fst _ _ ≫ c.map ≫ p := by
    dsimp [f₂]
    rw [Category.assoc, Category.assoc, s.hp, whiskerRight_fst_assoc, reassoc_of% ht_c,
      whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
  obtain ⟨W, hW₁, hW₂, hWp⟩ := exists_lift_unionProd (p := p)
    ∂Δ[d] Λ[2, (1 : Fin 3)] (.horn_ι 1) f₁ f₂ (fst _ _ ≫ c.map ≫ p) hcompat hf₁ hf₂
  have hW_δ2 : (Δ[d] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3) ≫ W = Hc' := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inl_desc]
  have hW_δ0 : (Δ[d] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3) ≫ W = K := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inr_desc]
  refine ⟨(Δ[d] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ W, ?_, ?_, ?_, ?_⟩
  · rw [← whisker_exchange_assoc, hW₂]
    dsimp [f₂]
    rw [← whiskerLeft_comp_assoc, stdSimplex_δ_one_comp_σ_one, whiskerLeft_id, Category.id_comp]
  · rw [ι₀_comp_whiskerLeft_δ_one, hW_δ2, hHc'₀]
  · rw [ι₁_comp_whiskerLeft_δ_one, hW_δ0, hK₁]; exact hτM
  · rw [Category.assoc, hWp, whiskerLeft_fst_assoc]

private noncomputable def deformStepSucc {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {d : ℕ}
    (s : DeformStep p d) :
    {s' : DeformStep p (d + 1) //
      (relativeCellComplexOfMono.r (minimalSubcomplex p).ι d) ▷ Δ[1] ≫ s'.H = s.H} := by
  let i := (minimalSubcomplex p).ι
  let Hc (c : relativeCellComplexOfMono.Cell i d) : Δ[d] ⊗ Δ[1] ⟶ E :=
    (deformStep_cell p s c).choose
  have hHc (c : relativeCellComplexOfMono.Cell i d) := (deformStep_cell p s c).choose_spec
  have hpo := (relativeCellComplexOfMono.isPushout i d).map (MonoidalCategory.tensorRight Δ[1])
  have hcoprod := isColimitCofanMkObjOfIsColimit
    (G := MonoidalCategory.tensorRight (Δ[1] : SSet.{u})) _ _
    (coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell i d) ↦ (Δ[d] : SSet.{u})))
  have hcoprod_bd := isColimitCofanMkObjOfIsColimit
    (G := MonoidalCategory.tensorRight (Δ[1] : SSet.{u})) _ _
    (coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell i d) ↦ (∂Δ[d] : SSet.{u})))
  let g : (relativeCellComplexOfMono.sigmaStdSimplex i d) ⊗ Δ[1] ⟶ E :=
    hcoprod.desc (Cofan.mk E Hc)
  have hg_ι (c : relativeCellComplexOfMono.Cell i d) :
      c.ιSigmaStdSimplex ▷ Δ[1] ≫ g = Hc c :=
    hcoprod.fac (Cofan.mk E Hc) ⟨c⟩
  have hcomm : (relativeCellComplexOfMono.t i d) ▷ Δ[1] ≫ s.H =
      (relativeCellComplexOfMono.l i d) ▷ Δ[1] ≫ g := by
    refine hcoprod_bd.hom_ext fun ⟨c⟩ ↦ ?_
    change c.ιSigmaBoundary ▷ Δ[1] ≫ (relativeCellComplexOfMono.t i d) ▷ Δ[1] ≫ s.H =
      c.ιSigmaBoundary ▷ Δ[1] ≫ (relativeCellComplexOfMono.l i d) ▷ Δ[1] ≫ g
    rw [← comp_whiskerRight_assoc]
    conv_rhs => rw [← comp_whiskerRight_assoc, c.ι_l, comp_whiskerRight_assoc, hg_ι c]
    exact (hHc c).1.symm
  let H' : (skeletonOfMono i (d + 1) : SSet.{u}) ⊗ Δ[1] ⟶ E := hpo.desc s.H g hcomm
  have hH'_r : (relativeCellComplexOfMono.r i d) ▷ Δ[1] ≫ H' = s.H := hpo.inl_desc _ _ _
  have hH'_b : (relativeCellComplexOfMono.b i d) ▷ Δ[1] ≫ H' = g := hpo.inr_desc _ _ _
  have hpo0 := relativeCellComplexOfMono.isPushout i d
  refine ⟨{
    H := H'
    h₀ := by
      refine hpo0.hom_ext ?_ ?_
      · rw [← ι₀_comp_assoc, hH'_r, s.h₀]; rfl
      · refine Sigma.hom_ext _ _ fun c ↦ ?_
        change c.ιSigmaStdSimplex ≫ _ = _
        rw [← ι₀_comp_assoc, ← ι₀_comp_assoc, hH'_b, hg_ι c, (hHc c).2.1]
        exact (c.ι_b_ι).symm
    h₁ := by
      rintro m _ ⟨x, rfl⟩
      have hx_mem : x ∈ Set.range ((relativeCellComplexOfMono.r i d).app m) ∪
          Set.range ((relativeCellComplexOfMono.b i d).app m) := by
        rw [relativeCellComplexOfMono.range_r_app_union_range_b_app]; trivial
      rcases hx_mem with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · have h1 : (ι₁ ≫ H').app m ((relativeCellComplexOfMono.r i d).app m y) =
            (ι₁ ≫ s.H).app m y :=
          congrArg (fun f : (skeletonOfMono i d : SSet.{u}) ⟶ E ↦ f.app m y)
            (show relativeCellComplexOfMono.r i d ≫ ι₁ ≫ H' = ι₁ ≫ s.H by
              rw [← ι₁_comp_assoc, hH'_r])
        rw [h1]; exact s.h₁ m ⟨y, rfl⟩
      · induction m using Opposite.rec with | op m =>
        induction m using SimplexCategory.rec with | _ m =>
        obtain ⟨c, w, rfl⟩ := relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective z
        have h1 : (ι₁ ≫ H').app _ ((relativeCellComplexOfMono.b i d).app _
            (c.ιSigmaStdSimplex.app _ w)) = (ι₁ ≫ Hc c).app _ w :=
          congrArg (fun f : Δ[d] ⟶ E ↦ f.app _ w)
            (show c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i d ≫ ι₁ ≫ H' =
                ι₁ ≫ Hc c by
              rw [← ι₁_comp_assoc, ← ι₁_comp_assoc, hH'_b, hg_ι c])
        rw [h1]; exact (hHc c).2.2.1 _ ⟨w, rfl⟩
    hp := by
      refine hpo.hom_ext ?_ ?_
      · change (relativeCellComplexOfMono.r i d) ▷ Δ[1] ≫ H' ≫ p =
          (relativeCellComplexOfMono.r i d) ▷ Δ[1] ≫
            fst _ _ ≫ (skeletonOfMono i (d + 1)).ι ≫ p
        rw [reassoc_of% hH'_r, s.hp, whiskerRight_fst_assoc]; rfl
      · refine hcoprod.hom_ext fun ⟨c⟩ ↦ ?_
        change c.ιSigmaStdSimplex ▷ Δ[1] ≫
            (relativeCellComplexOfMono.b i d) ▷ Δ[1] ≫ H' ≫ p =
          c.ιSigmaStdSimplex ▷ Δ[1] ≫ (relativeCellComplexOfMono.b i d) ▷ Δ[1] ≫
            fst _ _ ≫ (skeletonOfMono i (d + 1)).ι ≫ p
        rw [reassoc_of% hH'_b, reassoc_of% (hg_ι c), (hHc c).2.2.2,
          whiskerRight_fst_assoc, whiskerRight_fst_assoc, c.ι_b_ι_assoc] }, hH'_r⟩

private noncomputable def deformStepRec {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (d : ℕ) :
    DeformStep p d :=
  Nat.rec (deformStepZero p) (fun _ s ↦ (deformStepSucc p s).val) d

private lemma deformStepRec_compat {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {d d' : ℕ}
    (h : d ≤ d') :
    (Subcomplex.homOfLE ((skeletonOfMono (minimalSubcomplex p).ι).monotone h)) ▷ Δ[1] ≫
      (deformStepRec p d').H = (deformStepRec p d).H := by
  induction h with
  | refl =>
    have hid : Subcomplex.homOfLE
        ((skeletonOfMono (minimalSubcomplex p).ι).monotone (le_refl d)) =
        𝟙 (skeletonOfMono (minimalSubcomplex p).ι d : SSet.{u}) := rfl
    rw [hid, id_whiskerRight, Category.id_comp]
  | @step m hdm ih =>
    have hcomp : Subcomplex.homOfLE
        ((skeletonOfMono (minimalSubcomplex p).ι).monotone (Nat.le_succ_of_le hdm)) =
        Subcomplex.homOfLE ((skeletonOfMono (minimalSubcomplex p).ι).monotone hdm) ≫
          relativeCellComplexOfMono.r (minimalSubcomplex p).ι m := rfl
    rw [hcomp, comp_whiskerRight_assoc]
    change _ ▷ Δ[1] ≫ (relativeCellComplexOfMono.r (minimalSubcomplex p).ι m) ▷ Δ[1] ≫
      (deformStepSucc p (deformStepRec p m)).val.H = _
    rw [(deformStepSucc p (deformStepRec p m)).property, ih]

private lemma mem_skeletonOfMono_of_lt {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {m : SimplexCategoryᵒᵖ} {d : ℕ} (h : m.unop.len < d) (x : E.obj m) :
    x ∈ (skeletonOfMono (minimalSubcomplex p).ι d).obj m := by
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ m =>
  exact skeleton_le_skeletonOfMono _ d _ (E.mem_skeleton x h)

private lemma deformStepRec_app_eq {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {m : SimplexCategoryᵒᵖ} {d d' : ℕ} (h : d ≤ d')
    (x : E.obj m) (hx : x ∈ (skeletonOfMono (minimalSubcomplex p).ι d).obj m)
    (hx' : x ∈ (skeletonOfMono (minimalSubcomplex p).ι d').obj m)
    (t : (Δ[1] : SSet.{u}).obj m) :
    (deformStepRec p d').H.app m (⟨x, hx'⟩, t) =
      (deformStepRec p d).H.app m (⟨x, hx⟩, t) :=
  congrArg (fun f : (skeletonOfMono (minimalSubcomplex p).ι d : SSet.{u}) ⊗ Δ[1] ⟶ E ↦
    f.app m (⟨x, hx⟩, t)) (deformStepRec_compat p h)

/-- Fiberwise strong deformation retraction `E ⊗ Δ[1] ⟶ E` onto `minimalSubcomplex p`. -/
private noncomputable def deformHomotopy {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    E ⊗ Δ[1] ⟶ E where
  app m := ↾fun z ↦
    (deformStepRec p (m.unop.len + 1)).H.app m
      (⟨z.1, mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) z.1⟩, z.2)
  naturality m n φ := by
    ext ⟨x, t⟩
    let d := max m.unop.len n.unop.len + 1
    have hmd : m.unop.len + 1 ≤ d := Nat.succ_le_succ (le_max_left _ _)
    have hnd : n.unop.len + 1 ≤ d := Nat.succ_le_succ (le_max_right _ _)
    have hxm : x ∈ (skeletonOfMono (minimalSubcomplex p).ι d).obj m :=
      mem_skeletonOfMono_of_lt p (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmd) x
    have hxn : E.map φ x ∈ (skeletonOfMono (minimalSubcomplex p).ι d).obj n :=
      mem_skeletonOfMono_of_lt p (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnd) (E.map φ x)
    change (deformStepRec p (n.unop.len + 1)).H.app n
        (⟨E.map φ x, mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) (E.map φ x)⟩,
          (Δ[1] : SSet.{u}).map φ t) =
      E.map φ ((deformStepRec p (m.unop.len + 1)).H.app m
        (⟨x, mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) x⟩, t))
    rw [← deformStepRec_app_eq p hmd x _ hxm t, ← deformStepRec_app_eq p hnd (E.map φ x) _ hxn]
    exact ConcreteCategory.congr_hom ((deformStepRec p d).H.naturality φ)
      ((⟨x, hxm⟩, t) : ((skeletonOfMono (minimalSubcomplex p).ι d : SSet.{u}) ⊗ Δ[1]).obj m)

private lemma deformHomotopy_ι₀ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ι₀ ≫ deformHomotopy p = 𝟙 E := by
  ext m x
  exact congrArg (fun f : (skeletonOfMono (minimalSubcomplex p).ι (m.unop.len + 1) :
      SSet.{u}) ⟶ E ↦ f.app m ⟨x, mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) x⟩)
    (deformStepRec p (m.unop.len + 1)).h₀

private lemma deformHomotopy_ι₁_range {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    Subcomplex.range (ι₁ ≫ deformHomotopy p) ≤ minimalSubcomplex p := by
  rintro m _ ⟨x, rfl⟩
  exact (deformStepRec p (m.unop.len + 1)).h₁ m
    ⟨⟨x, mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) x⟩, rfl⟩

private lemma deformHomotopy_rel {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    (minimalSubcomplex p).ι ▷ Δ[1] ≫ deformHomotopy p =
      fst _ _ ≫ (minimalSubcomplex p).ι := by
  ext m ⟨⟨x, hx⟩, t⟩
  have hx0 : x ∈ (skeletonOfMono (minimalSubcomplex p).ι 0).obj m := by
    rw [skeletonOfMono_zero]; exact ⟨⟨x, hx⟩, rfl⟩
  exact deformStepRec_app_eq p (Nat.zero_le (m.unop.len + 1)) x hx0
    (mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) x) t

private lemma deformHomotopy_comp_p {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    deformHomotopy p ≫ p = fst _ _ ≫ p := by
  ext m ⟨x, t⟩
  exact congrArg (fun f : (skeletonOfMono (minimalSubcomplex p).ι (m.unop.len + 1) :
      SSet.{u}) ⊗ Δ[1] ⟶ B ↦
    f.app m (⟨x, mem_skeletonOfMono_of_lt p (Nat.lt_succ_self _) x⟩, t))
    (deformStepRec p (m.unop.len + 1)).hp

/-- A strong deformation retraction `i : M ⟶ E` with `i ≫ r = 𝟙 M` and
`H : Homotopy (𝟙 E) (r ≫ i)` is a realization `WeakEquivalence`. -/
lemma weakEquivalence_of_deformRetract {M E : SSet.{u}} (i : M ⟶ E) (r : E ⟶ M)
    (hir : i ≫ r = 𝟙 M) (H : Homotopy (𝟙 E) (r ≫ i)) :
    WeakEquivalence i := by
  rw [modelCategoryQuillen.weakEquivalence_iff]
  let heq : ContinuousMap.HomotopyEquiv |M| |E| :=
    { toFun := (toTop.map i).hom
      invFun := (toTop.map r).hom
      left_inv := by
        have hcomp : (toTop.map r).hom.comp (toTop.map i).hom = ContinuousMap.id |M| := by
          ext x; change (toTop.map i ≫ toTop.map r) x = x
          rw [← CategoryTheory.Functor.map_comp, hir, CategoryTheory.Functor.map_id]; rfl
        rw [hcomp]
      right_inv := by
        have hH := H.toTop.symm
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hH
        exact ⟨hH⟩ }
  exact heq.isWeakHomotopyEquivalence

/-- A strong deformation retraction `i : M ⟶ E` with `i ≫ r = 𝟙 M` and
`H : Homotopy (𝟙 E) (r ≫ i)` is a Kerodon `IsWeakHomotopyEquivalence`. -/
lemma isWeakHomotopyEquivalence_of_deformRetract {M E : SSet.{u}} (i : M ⟶ E) (r : E ⟶ M)
    (hir : i ≫ r = 𝟙 M) (H : Homotopy (𝟙 E) (r ≫ i)) :
    IsWeakHomotopyEquivalence i := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ ↦ ⟨fun g ↦ ⟨r ≫ g, ?_⟩, fun h h' ⟨K⟩ ↦ ?_⟩
  · have h1 : i ≫ r ≫ g = g := by rw [← Category.assoc, hir, Category.id_comp]
    exact ⟨.ofEq (congrArg _ h1)⟩
  · have H1 := H.postcomp h; rw [Category.id_comp, Category.assoc] at H1
    have H2 := H.postcomp h'; rw [Category.id_comp, Category.assoc] at H2
    obtain ⟨H2'⟩ := H2.nonempty_symm
    obtain ⟨H12⟩ := H1.nonempty_trans (K.precomp r)
    exact H12.nonempty_trans H2'

/-- **Existence of Minimal Sub-Fibrations**: every Kan fibration `p : E ⟶ B` contains a subcomplex
`M : E.Subcomplex` such that `M.ι ≫ p` is a minimal Kan fibration and `M` is a fiberwise strong
deformation retract of `E` over `B`. -/
theorem sf_ex_minimalSubfib {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ∃ (M : E.Subcomplex) (r : E ⟶ M) (H : E ⊗ Δ[1] ⟶ E),
      IsMinimalFibration (M.ι ≫ p) ∧
      M.ι ≫ r = 𝟙 (M : SSet.{u}) ∧
      ι₀ ≫ H = 𝟙 E ∧
      ι₁ ≫ H = r ≫ M.ι ∧
      M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι ∧
      H ≫ p = fst _ _ ≫ p := by
  let M : E.Subcomplex := minimalSubcomplex p
  let H : E ⊗ Δ[1] ⟶ E := deformHomotopy p
  have hH₀ : ι₀ ≫ H = 𝟙 E := deformHomotopy_ι₀ p
  have hH₁_le : Subcomplex.range (ι₁ ≫ H) ≤ M := deformHomotopy_ι₁_range p
  have hHrel : M.ι ▷ Δ[1] ≫ H = fst _ _ ≫ M.ι := deformHomotopy_rel p
  have hHp : H ≫ p = fst _ _ ≫ p := deformHomotopy_comp_p p
  let r : E ⟶ M := Subcomplex.lift (ι₁ ≫ H) hH₁_le
  have hrM : r ≫ M.ι = ι₁ ≫ H := Subcomplex.lift_ι _ _
  have hMr : M.ι ≫ r = 𝟙 (M : SSet.{u}) := by
    rw [← cancel_mono M.ι, Category.assoc, hrM, ← ι₁_comp_assoc, hHrel, ι₁_fst_assoc,
      Category.id_comp]
  have hrp : r ≫ M.ι ≫ p = p := by
    rw [← Category.assoc, hrM, Category.assoc, hHp, ι₁_fst_assoc]
  have hfib : Fibration (M.ι ≫ p) := by
    have hret : RetractArrow (M.ι ≫ p) p :=
      { i := CategoryTheory.Arrow.homMk M.ι (𝟙 B) (by simp)
        r := CategoryTheory.Arrow.homMk r (𝟙 B) (by simp [hrp])
        retract := by ext <;> simp [hMr] }
    have hp : (fibrations SSet.{u}) p := mem_fibrations p
    rw [HomotopicalAlgebra.fibration_iff]
    have : (fibrations SSet.{u}).IsStableUnderRetracts := by
      rw [modelCategoryQuillen.fibrations_eq]; infer_instance
    exact (fibrations SSet.{u}).of_retract hret hp
  have hmin : IsMinimalFibration (M.ι ≫ p) := by
    refine { eq_of_fiberwiseRelBoundaryHomotopic := fun {n σ τ} h ↦ ?_ }
    rw [fiberwiseRelBoundaryHomotopic_iff] at h
    rcases h with ⟨hbd, hστ, K, hK₀, hK₁, hKrel, hKp⟩
    have hrelE : FiberwiseRelBoundaryHomotopic p (σ ≫ M.ι) (τ ≫ M.ι) := by
      rw [fiberwiseRelBoundaryHomotopic_iff]
      exact ⟨by rw [← Category.assoc, ← Category.assoc, hbd],
        by rw [Category.assoc, Category.assoc, hστ],
        K ≫ M.ι, by rw [← Category.assoc, hK₀], by rw [← Category.assoc, hK₁],
        by rw [← Category.assoc, hKrel, Category.assoc, Category.assoc],
        by rw [Category.assoc, hKp, Category.assoc]⟩
    have hσ : yonedaEquiv.symm (yonedaEquiv σ).val = σ ≫ M.ι :=
      yonedaEquiv.injective (by simp [yonedaEquiv_comp])
    have hτ : yonedaEquiv.symm (yonedaEquiv τ).val = τ ≫ M.ι :=
      yonedaEquiv.injective (by simp [yonedaEquiv_comp])
    have heq := minimalSubcomplex_unique p (yonedaEquiv σ).property (yonedaEquiv τ).property
      (by rw [hσ, hτ]; exact hrelE)
    exact (cancel_mono M.ι).1 (yonedaEquiv.injective heq)
  exact ⟨M, r, H, hmin, hMr, hH₀, hrM.symm, hHrel, hHp⟩

/-- A fiberwise strong deformation retraction over `B` restricts to a strong deformation retraction
on every fiber over a vertex `b : B _⦋0⦌`, hence induces both a `WeakEquivalence` and an
`IsWeakHomotopyEquivalence` on fibers. -/
lemma fiber_deformRetract_of_fiberwise {M E B : SSet.{u}} {p : E ⟶ B} {i : M ⟶ E} {r : E ⟶ M}
    {H : E ⊗ Δ[1] ⟶ E} (hir : i ≫ r = 𝟙 M) (hH₀ : ι₀ ≫ H = 𝟙 E)
    (hH₁ : ι₁ ≫ H = r ≫ i) (hHp : H ≫ p = fst _ _ ≫ p) (b : B _⦋0⦌) :
    let i_b : (fiber (i ≫ p) b : SSet.{u}) ⟶ fiber p b :=
      Subcomplex.lift ((fiber (i ≫ p) b).ι ≫ i) (by
        rw [range_le_fiber_iff, Category.assoc]
        exact (range_le_fiber_iff (fiber (i ≫ p) b).ι (i ≫ p) b).1
          (by rintro _ _ ⟨x, rfl⟩; exact x.property))
    WeakEquivalence i_b ∧ IsWeakHomotopyEquivalence i_b := by
  intro i_b
  have hrp : r ≫ i ≫ p = p := by
    rw [← Category.assoc, ← hH₁, Category.assoc, hHp, ι₁_fst_assoc]
  let r_b : (fiber p b : SSet.{u}) ⟶ fiber (i ≫ p) b :=
    Subcomplex.lift ((fiber p b).ι ≫ r) (by
      rw [range_le_fiber_iff, Category.assoc, hrp]
      exact (range_le_fiber_iff (fiber p b).ι p b).1 (by rintro _ _ ⟨x, rfl⟩; exact x.property))
  have hir_b : i_b ≫ r_b = 𝟙 (fiber (i ≫ p) b : SSet.{u}) := by
    rw [← cancel_mono (fiber (i ≫ p) b).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, Category.assoc, hir, Category.comp_id,
      Category.id_comp]
  let H_b : (fiber p b : SSet.{u}) ⊗ Δ[1] ⟶ fiber p b :=
    Subcomplex.lift ((fiber p b).ι ▷ Δ[1] ≫ H) (by
      rw [range_le_fiber_iff, Category.assoc, hHp, whiskerRight_fst_assoc]
      have hf : (fiber p b).ι ≫ p = const b :=
        (range_le_fiber_iff (fiber p b).ι p b).1 (by rintro _ _ ⟨x, rfl⟩; exact x.property)
      rw [hf, comp_const])
  have hHb₀ : ι₀ ≫ H_b = 𝟙 (fiber p b : SSet.{u}) := by
    rw [← cancel_mono (fiber p b).ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, hH₀,
      Category.comp_id, Category.id_comp]
  have hHb₁ : ι₁ ≫ H_b = r_b ≫ i_b := by
    rw [← cancel_mono (fiber p b).ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, hH₁,
      Category.assoc, Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc,
      Subcomplex.lift_ι]
  exact ⟨weakEquivalence_of_deformRetract i_b r_b hir_b (.mk' H_b hHb₀ hHb₁),
    isWeakHomotopyEquivalence_of_deformRetract i_b r_b hir_b (.mk' H_b hHb₀ hHb₁)⟩

end MinimalSubfibration

/-! ### 4. Goerss–Jardine Rigidity and Triviality over Standard Simplices -/

section LocalTriviality

/-- Given an endomorphism `g : E ⟶ E` that is bijective in dimensions `< m`, every map
`∂Δ[m] ⟶ E` lifts along `g`. -/
private lemma exists_lift_boundary_of_bijective {E : SSet.{u}} (g : E ⟶ E) {m : ℕ}
    (hbij : ∀ k < m, Function.Bijective (g.app (op ⦋k⦌))) (τ : Δ[m] ⟶ E) :
    ∃ φ : (∂Δ[m] : SSet.{u}) ⟶ E, φ ≫ g = ∂Δ[m].ι ≫ τ := by
  obtain _ | k := m
  · let φ : (∂Δ[0] : SSet.{u}) ⟶ E :=
      { app d := ↾fun ⟨x, hx⟩ ↦ False.elim (by
          rw [boundary_zero] at hx; exact hx)
        naturality d d' f := by
          ext ⟨x, hx⟩; rw [boundary_zero] at hx; exact False.elim hx }
    exact ⟨φ, boundary.hom_ext₀⟩
  · let f (j : Fin (k + 2)) : Δ[k] ⟶ E :=
      yonedaEquiv.symm ((hbij k (Nat.lt_succ_self k)).2 (E.δ j (yonedaEquiv τ))).choose
    have hfg (j : Fin (k + 2)) : f j ≫ g = stdSimplex.δ j ≫ τ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact ((hbij k (Nat.lt_succ_self k)).2 (E.δ j (yonedaEquiv τ))).choose_spec
    have hcompat : boundary.IsCompatible f := by
      obtain _ | r := k
      · simp
      · rw [boundary.isCompatible_iff]
        intro j l hjl
        apply yonedaEquiv.injective
        apply (hbij r (by omega)).1
        have hcomp_eq : (stdSimplex.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫ f j) ≫ g =
            (stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫ f l) ≫ g := by
          rw [Category.assoc, Category.assoc, hfg j, hfg l]
          have hτ := boundary.IsCompatible.of_hom (∂Δ[r + 2].ι ≫ τ)
          have hstep := hτ.δ_pred_comp j l hjl
          simpa only [boundary.ι_ι_assoc] using hstep
        simpa only [yonedaEquiv_comp] using congrArg yonedaEquiv hcomp_eq
    refine ⟨hcompat.desc, boundary.hom_ext fun j ↦ ?_⟩
    rw [boundary.IsCompatible.ι_desc_assoc, hfg j, boundary.ι_ι_assoc]

/-- **Goerss–Jardine Lemma I.10.4**: every fiberwise endomorphism of a minimal Kan fibration that
is fiberwise homotopic to the identity is an isomorphism. -/
theorem isIso_of_isMinimalFibration_of_fiberwiseHomotopy_id {E B : SSet.{u}} {p : E ⟶ B}
    [IsMinimalFibration p] (g : E ⟶ E) (hgp : g ≫ p = p)
    (G : E ⊗ Δ[1] ⟶ E) (hG₀ : ι₀ ≫ G = g) (hG₁ : ι₁ ≫ G = 𝟙 E)
    (hGp : G ≫ p = fst _ _ ≫ p) : IsIso g := by
  suffices hbij : ∀ m : ℕ, Function.Bijective (g.app (op ⦋m⦌)) by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Δ
    induction Δ using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ m =>
    rw [isIso_iff_bijective]
    exact hbij m
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    constructor
    · -- Injectivity at `m`
      intro x y hxy
      let σ : Δ[m] ⟶ E := yonedaEquiv.symm x
      let τ : Δ[m] ⟶ E := yonedaEquiv.symm y
      have hσg : σ ≫ g = τ ≫ g := by
        apply yonedaEquiv.injective
        simp only [σ, τ, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hxy
      have hσp : σ ≫ p = τ ≫ p := by
        rw [← hgp, ← Category.assoc, ← Category.assoc, hσg]
      have hbd : ∂Δ[m].ι ≫ σ = ∂Δ[m].ι ≫ τ := by
        obtain _ | k := m
        · exact boundary.hom_ext₀
        · refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
          apply (ih k (Nat.lt_succ_self k)).1
          have hface : (boundary.ι j ≫ ∂Δ[k + 1].ι ≫ σ) ≫ g =
              (boundary.ι j ≫ ∂Δ[k + 1].ι ≫ τ) ≫ g := by
            simp only [Category.assoc, hσg]
          simpa only [yonedaEquiv_comp] using congrArg yonedaEquiv hface
      have hpo := whiskerLeft_horn₂₀_isPushout (Δ[m] : SSet.{u})
      let f₁ : (Δ[m] : SSet.{u}) ⊗ (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ E :=
        hpo.desc (σ ▷ Δ[1] ≫ G) (τ ▷ Δ[1] ≫ G) (by
          rw [whiskerLeft_stdSimplex_δ_one, Category.assoc, Category.assoc,
            ι₀_comp_assoc, ι₀_comp_assoc, hG₀, hσg])
      let f₂ : (∂Δ[m] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
        (∂Δ[m] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2) ≫ (∂Δ[m].ι ≫ σ) ▷ Δ[1] ≫ G
      have hpo_bd := whiskerLeft_horn₂₀_isPushout (∂Δ[m] : SSet.{u})
      have hcompat : ∂Δ[m].ι ▷ (Λ[2, (0 : Fin 3)] : SSet.{u}) ≫ f₁ =
          (∂Δ[m] : SSet.{u}) ◁ Λ[2, (0 : Fin 3)].ι ≫ f₂ := by
        refine hpo_bd.hom_ext ?_ ?_
        · rw [whisker_exchange_assoc, hpo.inl_desc, ← comp_whiskerRight_assoc]
          dsimp [f₂]
          rw [← whiskerLeft_comp_assoc, horn.ι_ι, ← whiskerLeft_comp_assoc,
            stdSimplex_δ_two_comp_σ_one, whiskerLeft_id, Category.id_comp]
        · rw [whisker_exchange_assoc, hpo.inr_desc, ← comp_whiskerRight_assoc, ← hbd]
          dsimp [f₂]
          rw [← whiskerLeft_comp_assoc, horn.ι_ι, ← whiskerLeft_comp_assoc,
            stdSimplex_δ_one_comp_σ_one, whiskerLeft_id, Category.id_comp]
      have hf₁ : f₁ ≫ p =
          (Δ[m] : SSet.{u}) ◁ Λ[2, (0 : Fin 3)].ι ≫ fst _ _ ≫ σ ≫ p := by
        refine hpo.hom_ext ?_ ?_
        · rw [hpo.inl_desc_assoc, Category.assoc, hGp, whiskerRight_fst_assoc,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
        · rw [hpo.inr_desc_assoc, Category.assoc, hGp, whiskerRight_fst_assoc, ← hσp,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
      have hf₂ : f₂ ≫ p = ∂Δ[m].ι ▷ Δ[2] ≫ fst _ _ ≫ σ ≫ p := by
        dsimp [f₂]
        rw [Category.assoc, Category.assoc, hGp, whiskerRight_fst_assoc, whiskerLeft_fst_assoc,
          whiskerRight_fst_assoc, Category.assoc]
      obtain ⟨W, hW₁, hW₂, hWp⟩ := exists_lift_unionProd (p := p) ∂Δ[m]
        Λ[2, (0 : Fin 3)] (.horn_ι 0) f₁ f₂ (fst _ _ ≫ σ ≫ p) hcompat hf₁ hf₂
      have hW_δ2 :
          (Δ[m] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3) ≫ W = σ ▷ Δ[1] ≫ G := by
        rw [← horn.ι_ι (0 : Fin 3) 2 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inl_desc]
      have hW_δ1 :
          (Δ[m] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ W = τ ▷ Δ[1] ≫ G := by
        rw [← horn.ι_ι (0 : Fin 3) 1 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inr_desc]
      have hrel : FiberwiseRelBoundaryHomotopic p σ τ := by
        rw [fiberwiseRelBoundaryHomotopic_iff]
        refine ⟨hbd, hσp,
          (Δ[m] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3) ≫ W, ?_, ?_, ?_, ?_⟩
        · rw [ι₀_comp_whiskerLeft_δ_zero, hW_δ2, ι₁_comp_assoc, hG₁, Category.comp_id]
        · rw [ι₁_comp_whiskerLeft_δ_zero, hW_δ1, ι₁_comp_assoc, hG₁, Category.comp_id]
        · rw [← whisker_exchange_assoc, hW₂]
          dsimp [f₂]
          rw [← whiskerLeft_comp_assoc, stdSimplex_δ_zero_comp_σ_one, whiskerLeft_const_one,
            Category.assoc, ι₁_comp_assoc, hG₁, Category.comp_id]
        · rw [Category.assoc, hWp, whiskerLeft_fst_assoc]
      exact yonedaEquiv.symm.injective
        (IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic hrel)
    · -- Surjectivity at `m`
      intro y
      let τ : Δ[m] ⟶ E := yonedaEquiv.symm y
      obtain ⟨φ, hφg⟩ := exists_lift_boundary_of_bijective g ih τ
      have hφp : φ ≫ p = ∂Δ[m].ι ≫ τ ≫ p := by
        rw [← hgp, ← Category.assoc, hφg, Category.assoc, hgp]
      -- Step 1: lift `Δ[m] ⊗ Λ[1, 0] ∪ ∂Δ[m] ⊗ Δ[1] ↪ Δ[m] ⊗ Δ[1]`
      obtain ⟨K, hK₀, hK₂, hKp⟩ := exists_lift_cylinder_ι₀_of_mono ∂Δ[m].ι p
        (fst _ _ ≫ τ ≫ p) τ (φ ▷ Δ[1] ≫ G)
        (by rw [ι₀_fst_assoc])
        (by rw [Category.assoc, hGp, whiskerRight_fst_assoc, hφp, whiskerRight_fst_assoc])
        (by rw [ι₀_comp_assoc, hG₀, hφg])
      let σ : Δ[m] ⟶ E := ι₁ ≫ K
      have hbd_σ : ∂Δ[m].ι ≫ σ = φ := by
        dsimp [σ]
        rw [← ι₁_comp_assoc, hK₂, ι₁_comp_assoc, hG₁, Category.comp_id]
      have hσp : σ ≫ p = τ ≫ p := by
        dsimp [σ]; rw [Category.assoc, hKp, ι₁_fst_assoc]
      -- Step 2: glue `σ ▷ Δ[1] ≫ G` and `K` on `Δ[m] ⊗ Λ[2, 2] ∪ ∂Δ[m] ⊗ Δ[2]`
      have hpo := whiskerLeft_horn₂₂_isPushout (Δ[m] : SSet.{u})
      let f₁ : (Δ[m] : SSet.{u}) ⊗ (Λ[2, (2 : Fin 3)] : SSet.{u}) ⟶ E :=
        hpo.desc (σ ▷ Δ[1] ≫ G) K (by
          rw [whiskerLeft_stdSimplex_δ_zero, Category.assoc, Category.assoc,
            ι₁_comp_assoc, hG₁, Category.comp_id])
      let f₂ : (∂Δ[m] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
        (∂Δ[m] : SSet.{u}) ◁ stdSimplex.σ (0 : Fin 2) ≫ φ ▷ Δ[1] ≫ G
      have hpo_bd := whiskerLeft_horn₂₂_isPushout (∂Δ[m] : SSet.{u})
      have hcompat : ∂Δ[m].ι ▷ (Λ[2, (2 : Fin 3)] : SSet.{u}) ≫ f₁ =
          (∂Δ[m] : SSet.{u}) ◁ Λ[2, (2 : Fin 3)].ι ≫ f₂ := by
        refine hpo_bd.hom_ext ?_ ?_
        · rw [whisker_exchange_assoc, hpo.inl_desc, ← comp_whiskerRight_assoc, hbd_σ]
          dsimp [f₂]
          rw [← whiskerLeft_comp_assoc, horn.ι_ι, ← whiskerLeft_comp_assoc,
            stdSimplex_δ_one_comp_σ_zero, whiskerLeft_id, Category.id_comp]
        · rw [whisker_exchange_assoc, hpo.inr_desc, hK₂]
          dsimp [f₂]
          rw [← whiskerLeft_comp_assoc, horn.ι_ι, ← whiskerLeft_comp_assoc,
            stdSimplex_δ_zero_comp_σ_zero, whiskerLeft_id, Category.id_comp]
      have hf₁ : f₁ ≫ p =
          (Δ[m] : SSet.{u}) ◁ Λ[2, (2 : Fin 3)].ι ≫ fst _ _ ≫ τ ≫ p := by
        refine hpo.hom_ext ?_ ?_
        · rw [hpo.inl_desc_assoc, Category.assoc, hGp, whiskerRight_fst_assoc, hσp,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
        · rw [hpo.inr_desc_assoc, hKp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
      have hf₂ : f₂ ≫ p = ∂Δ[m].ι ▷ Δ[2] ≫ fst _ _ ≫ τ ≫ p := by
        dsimp [f₂]
        rw [Category.assoc, Category.assoc, hGp, whiskerRight_fst_assoc, hφp,
          whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
      obtain ⟨W, hW₁, hW₂, hWp⟩ := exists_lift_unionProd (p := p) ∂Δ[m]
        Λ[2, (2 : Fin 3)] (.horn_ι 2) f₁ f₂ (fst _ _ ≫ τ ≫ p) hcompat hf₁ hf₂
      have hW_δ1 :
          (Δ[m] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ W = σ ▷ Δ[1] ≫ G := by
        rw [← horn.ι_ι (2 : Fin 3) 1 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inl_desc]
      have hW_δ0 : (Δ[m] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3) ≫ W = K := by
        rw [← horn.ι_ι (2 : Fin 3) 0 (by simp), whiskerLeft_comp_assoc, hW₁, hpo.inr_desc]
      have hrel : FiberwiseRelBoundaryHomotopic p (σ ≫ g) τ := by
        rw [fiberwiseRelBoundaryHomotopic_iff]
        refine ⟨by rw [← Category.assoc, hbd_σ, hφg], by rw [Category.assoc, hgp, hσp],
          (Δ[m] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3) ≫ W, ?_, ?_, ?_, ?_⟩
        · rw [ι₀_comp_whiskerLeft_δ_two, hW_δ1, ι₀_comp_assoc, hG₀]
        · rw [ι₁_comp_whiskerLeft_δ_two, hW_δ0, hK₀]
        · rw [← whisker_exchange_assoc, hW₂]
          dsimp [f₂]
          rw [← whiskerLeft_comp_assoc, stdSimplex_δ_two_comp_σ_zero, whiskerLeft_const_zero,
            Category.assoc, ι₀_comp_assoc, hG₀, ← hbd_σ, Category.assoc]
        · rw [Category.assoc, hWp, whiskerLeft_fst_assoc, Category.assoc, hgp, hσp]
      have hσg_eq : σ ≫ g = τ :=
        IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic hrel
      exact ⟨yonedaEquiv σ, by rw [← yonedaEquiv_comp, hσg_eq, Equiv.apply_symm_apply]⟩

/-- The `2`-simplex contraction map `T_Δ : Δ[n] ⊗ Δ[2] ⟶ Δ[n]` sending `(i, 0) ↦ 0` and
`(i, 1), (i, 2) ↦ i`. -/
private noncomputable def stdSimplexDoubleContraction (n : ℕ) :
    (Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ Δ[n] where
  app m := ↾fun p ↦ stdSimplex.objMk
    ⟨fun k ↦ if stdSimplex.asOrderHom p.2 k = 0 then 0 else stdSimplex.asOrderHom p.1 k,
      fun k l hkl ↦ by
        dsimp only
        split_ifs with hk hl hl
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (hl ▸ (stdSimplex.asOrderHom p.2).monotone hkl)) hk
        · exact (stdSimplex.asOrderHom p.1).monotone hkl⟩
  naturality m m' φ := by ext p; rfl

private lemma stdSimplexDoubleContraction_δ₂ (n : ℕ) :
    (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3) ≫ stdSimplexDoubleContraction n =
      (stdSimplex.contraction n).h := by
  ext ⟨⟨m⟩⟩ ⟨x, t⟩ k
  let d := (stdSimplex.δ (2 : Fin 3)).app (op ⦋m⦌) t k
  have ht : d = 0 ↔ t k = 0 := by
    dsimp [d]; rw [stdSimplex.hom_app_apply]; generalize t k = a; fin_cases a <;> decide
  change (if d = 0 then (0 : Fin (n + 1)) else x k).val =
    ((stdSimplex.contraction n).h.app (op ⦋m⦌) (x, t) k).val
  rw [stdSimplex.contraction_h_app_apply]
  simp [ht]

private lemma stdSimplexDoubleContraction_δ₁ (n : ℕ) :
    (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ stdSimplexDoubleContraction n =
      (stdSimplex.contraction n).h := by
  ext ⟨⟨m⟩⟩ ⟨x, t⟩ k
  let d := (stdSimplex.δ (1 : Fin 3)).app (op ⦋m⦌) t k
  have ht : d = 0 ↔ t k = 0 := by
    dsimp [d]; rw [stdSimplex.hom_app_apply]; generalize t k = a; fin_cases a <;> decide
  change (if d = 0 then (0 : Fin (n + 1)) else x k).val =
    ((stdSimplex.contraction n).h.app (op ⦋m⦌) (x, t) k).val
  rw [stdSimplex.contraction_h_app_apply]
  simp [ht]

private lemma stdSimplexDoubleContraction_δ₀ (n : ℕ) :
    (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3) ≫ stdSimplexDoubleContraction n =
      fst (Δ[n] : SSet.{u}) Δ[1] := by
  ext ⟨⟨m⟩⟩ ⟨x, t⟩ k
  let d := (stdSimplex.δ (0 : Fin 3)).app (op ⦋m⦌) t k
  have ht : d ≠ 0 := by
    dsimp [d]; rw [stdSimplex.hom_app_apply]; generalize t k = a; fin_cases a <;> decide
  change (if d = 0 then (0 : Fin (n + 1)) else x k).val = (x k).val
  simp [ht]

/-- Lifting the contraction of `Δ[n]` to `0` against any Kan fibration `q : X ⟶ Δ[n]`,
stationary on the fiber over `0`. -/
private lemma exists_contraction_lift {X : SSet.{u}} {n : ℕ} (q : X ⟶ Δ[n]) [Fibration q] :
    let v₀ : Δ[n] _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))
    let F := fiber q v₀
    ∃ K : X ⊗ Δ[1] ⟶ X,
      ι₁ ≫ K = 𝟙 X ∧
      F.ι ▷ Δ[1] ≫ K = fst _ _ ≫ F.ι ∧
      K ≫ q = q ▷ Δ[1] ≫ (stdSimplex.contraction n).h := by
  intro v₀ F
  have hFq : F.ι ≫ q = const v₀ :=
    (range_le_fiber_iff F.ι q v₀).1 (by rintro _ _ ⟨x, rfl⟩; exact x.property)
  have hconst_c : (const v₀ : (F : SSet.{u}) ⟶ Δ[n]) ▷ Δ[1] ≫ (stdSimplex.contraction n).h =
      fst _ _ ≫ const v₀ := by
    ext ⟨⟨m⟩⟩ ⟨x, t⟩ k
    change ((stdSimplex.contraction n).h.app (op ⦋m⦌)
      ((const (stdSimplex.const n 0 (op ⦋0⦌))).app (op ⦋m⦌) x, t) k).val =
      ((const (stdSimplex.const n 0 (op ⦋0⦌))).app (op ⦋m⦌) x k).val
    rw [stdSimplex.contraction_h_app_apply, stdSimplex.const_app_apply]
    split_ifs <;> rfl
  exact exists_lift_cylinder_ι₁_of_mono F.ι q (q ▷ Δ[1] ≫ (stdSimplex.contraction n).h)
    (𝟙 X) (fst _ _ ≫ F.ι)
    (by rw [Category.id_comp, ι₁_comp_assoc, (stdSimplex.contraction n).h₁, Category.comp_id])
    (by rw [Category.assoc, hFq, ← comp_whiskerRight_assoc, hFq, hconst_c])
    (by rw [Category.comp_id, ι₁_fst_assoc])

/-- Any fiberwise endomorphism of a Kan fibration over `Δ[n]` restricting to the identity on the
fiber over vertex `0` is fiberwise homotopic to the identity over `Δ[n]`. -/
private lemma exists_fiberwiseHomotopy_id_of_fiber_id {X : SSet.{u}} {n : ℕ} (q : X ⟶ Δ[n])
    [Fibration q] (g : X ⟶ X) (hgq : g ≫ q = q)
    (hgF : (fiber q (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1)))).ι ≫ g =
      (fiber q (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1)))).ι) :
    ∃ G : X ⊗ Δ[1] ⟶ X,
      ι₀ ≫ G = g ∧ ι₁ ≫ G = 𝟙 X ∧ G ≫ q = fst _ _ ≫ q := by
  let v₀ : Δ[n] _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))
  let F := fiber q v₀
  obtain ⟨K, hK₁, hKrel, hKq⟩ := exists_contraction_lift q
  have hK₀_le : Subcomplex.range (ι₀ ≫ K) ≤ F := by
    rw [range_le_fiber_iff, Category.assoc, hKq, ι₀_comp_assoc, (stdSimplex.contraction n).h₀,
      comp_const]
  let rF : X ⟶ F := Subcomplex.lift (ι₀ ≫ K) hK₀_le
  have hrF : rF ≫ F.ι = ι₀ ≫ K := Subcomplex.lift_ι _ _
  have hK₀g : ι₀ ≫ K ≫ g = ι₀ ≫ K := by
    rw [← Category.assoc, ← hrF, Category.assoc, hgF]
  have hpo := whiskerLeft_horn₂₀_isPushout X
  let f₁ : X ⊗ (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ X :=
    hpo.desc (K ≫ g) K (by
      rw [whiskerLeft_stdSimplex_δ_one, Category.assoc, Category.assoc, hK₀g])
  have hf₁ : f₁ ≫ q =
      X ◁ Λ[2, (0 : Fin 3)].ι ≫ q ▷ Δ[2] ≫ stdSimplexDoubleContraction n := by
    refine hpo.hom_ext ?_ ?_
    · rw [hpo.inl_desc_assoc, Category.assoc, hgq, hKq, ← whiskerLeft_comp_assoc, horn.ι_ι,
        whisker_exchange_assoc, stdSimplexDoubleContraction_δ₂]
    · rw [hpo.inr_desc_assoc, hKq, ← whiskerLeft_comp_assoc, horn.ι_ι,
        whisker_exchange_assoc, stdSimplexDoubleContraction_δ₁]
  have hsq : CommSq f₁ (X ◁ Λ[2, (0 : Fin 3)].ι) q
      (q ▷ Δ[2] ≫ stdSimplexDoubleContraction n) := ⟨hf₁⟩
  have := anodyneExtensions.whiskerLeft (.horn_ι (n := 2) 0) X q (mem_fibrations q)
  let W : X ⊗ Δ[2] ⟶ X := hsq.lift
  have hW_δ2 : X ◁ stdSimplex.δ (2 : Fin 3) ≫ W = K ≫ g := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by simp), whiskerLeft_comp_assoc, hsq.fac_left, hpo.inl_desc]
  have hW_δ1 : X ◁ stdSimplex.δ (1 : Fin 3) ≫ W = K := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by simp), whiskerLeft_comp_assoc, hsq.fac_left, hpo.inr_desc]
  refine ⟨X ◁ stdSimplex.δ (0 : Fin 3) ≫ W, ?_, ?_, ?_⟩
  · rw [ι₀_comp_whiskerLeft_δ_zero, hW_δ2, ← Category.assoc, hK₁, Category.id_comp]
  · rw [ι₁_comp_whiskerLeft_δ_zero, hW_δ1, hK₁]
  · rw [Category.assoc, hsq.fac_right, whisker_exchange_assoc,
      stdSimplexDoubleContraction_δ₀, whiskerRight_fst]

/-- The projection `snd F Δ[n] : F ⊗ Δ[n] ⟶ Δ[n]` from a product with a minimal Kan complex
`F` is a minimal Kan fibration. -/
instance isMinimalFibration_snd_stdSimplex (F : SSet.{u}) [IsMinimalKanComplex F] (n : ℕ) :
    IsMinimalFibration (snd F (Δ[n] : SSet.{u})) := by
  have hF : IsMinimalFibration (stdSimplex.isTerminalObj₀.from F) :=
    (isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from
      stdSimplex.isTerminalObj₀).1 ‹_›
  have hpb : IsPullback (fst F (Δ[n] : SSet.{u})) (snd F Δ[n])
      (stdSimplex.isTerminalObj₀.from F) (stdSimplex.isTerminalObj₀.from Δ[n]) :=
    { w := stdSimplex.isTerminalObj₀.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst s.snd)
        (fun s ↦ lift_fst _ _) (fun s ↦ lift_snd _ _)
        (fun s m h₁ h₂ ↦ by ext : 1 <;> [exact h₁; exact h₂])⟩ }
  exact IsMinimalFibration.of_isPullback hpb

/-- **Local Triviality over Standard Simplices**: every minimal Kan fibration `p : E ⟶ Δ[n]` is
isomorphic over `Δ[n]` to the trivial fibration `F ⊗ Δ[n] ⟶ Δ[n]`, where `F` is the fiber of
`p` over vertex `0`. -/
theorem exists_iso_fiber_tensor_stdSimplex {E : SSet.{u}} {n : ℕ} (p : E ⟶ Δ[n])
    [IsMinimalFibration p] :
    ∃ e : (fiber p (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))) : SSet.{u}) ⊗ Δ[n] ≅
        E,
      e.hom ≫ p = snd _ _ := by
  let v₀ : Δ[n] _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))
  let F := fiber p v₀
  have hFp : F.ι ≫ p = const v₀ :=
    (range_le_fiber_iff F.ι p v₀).1 (by rintro _ _ ⟨x, rfl⟩; exact x.property)
  -- Step 1: construct `φ : F ⊗ Δ[n] ⟶ E` over `Δ[n]` restricting to `F.ι` over `v₀`
  have hsq_φ : CommSq (fst (F : SSet.{u}) Δ[0] ≫ F.ι)
      ((F : SSet.{u}) ◁ (const v₀ : Δ[0] ⟶ Δ[n])) p (snd (F : SSet.{u}) Δ[n]) :=
    ⟨by rw [Category.assoc, hFp, comp_const, whiskerLeft_snd, comp_const]⟩
  have := anodyneExtensions.whiskerLeft (anodyneExtensions_const_zero n) (F : SSet.{u})
    p (mem_fibrations p)
  let φ : (F : SSet.{u}) ⊗ Δ[n] ⟶ E := hsq_φ.lift
  have hφp : φ ≫ p = snd (F : SSet.{u}) Δ[n] := hsq_φ.fac_right
  have hφ0 : lift (𝟙 (F : SSet.{u})) (const v₀) ≫ φ = F.ι := by
    have hfact : lift (𝟙 (F : SSet.{u})) (const v₀) =
        lift (𝟙 (F : SSet.{u})) (stdSimplex.isTerminalObj₀.from (F : SSet.{u})) ≫
          (F : SSet.{u}) ◁ (const v₀ : Δ[0] ⟶ Δ[n]) := by
      ext : 1 <;> simp [comp_const]
    rw [hfact, Category.assoc, hsq_φ.fac_left, lift_fst_assoc, Category.id_comp]
  -- Step 2: construct `ψ : E ⟶ F ⊗ Δ[n]` over `Δ[n]` extending `lift (𝟙 F) (const v₀)`
  obtain ⟨K, hK₁, hKrel, hKp⟩ := exists_contraction_lift p
  have hK₀_le : Subcomplex.range (ι₀ ≫ K) ≤ F := by
    rw [range_le_fiber_iff, Category.assoc, hKp, ι₀_comp_assoc, (stdSimplex.contraction n).h₀,
      comp_const]
  let rF : E ⟶ F := Subcomplex.lift (ι₀ ≫ K) hK₀_le
  have hFrF : F.ι ≫ rF = 𝟙 (F : SSet.{u}) := by
    rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, ← ι₀_comp_assoc, hKrel,
      ι₀_fst_assoc, Category.id_comp]
  let ψ : E ⟶ (F : SSet.{u}) ⊗ Δ[n] := lift rF p
  have hψp : ψ ≫ snd (F : SSet.{u}) Δ[n] = p := lift_snd _ _
  have hψ0 : F.ι ≫ ψ = lift (𝟙 (F : SSet.{u})) (const v₀) := by
    ext : 1 <;> simp [ψ, hFrF, hFp]
  -- Step 3: show `ψ ≫ φ` and `φ ≫ ψ` are isomorphisms via Goerss–Jardine I.10.4
  have hiso₁ : IsIso (ψ ≫ φ) := by
    obtain ⟨G, hG₀, hG₁, hGp⟩ := exists_fiberwiseHomotopy_id_of_fiber_id p (ψ ≫ φ)
      (by rw [Category.assoc, hφp, hψp]) (by rw [← Category.assoc, hψ0, hφ0])
    exact isIso_of_isMinimalFibration_of_fiberwiseHomotopy_id (ψ ≫ φ)
      (by rw [Category.assoc, hφp, hψp]) G hG₀ hG₁ hGp
  have hiso₂ : IsIso (φ ≫ ψ) := by
    have hF_fib : (fiber (snd (F : SSet.{u}) Δ[n]) v₀).ι ≫ φ ≫ ψ =
        (fiber (snd (F : SSet.{u}) Δ[n]) v₀).ι := by
      have hfactor : (fiber (snd (F : SSet.{u}) Δ[n]) v₀).ι =
          ((fiber (snd (F : SSet.{u}) Δ[n]) v₀).ι ≫ fst _ _) ≫
            lift (𝟙 (F : SSet.{u})) (const v₀) := by
        ext : 1
        · simp
        · simp only [Category.assoc, lift_snd, comp_const]
          exact (range_le_fiber_iff (fiber (snd (F : SSet.{u}) Δ[n]) v₀).ι
            (snd (F : SSet.{u}) Δ[n]) v₀).1 (by rintro _ _ ⟨x, rfl⟩; exact x.property)
      conv_lhs => rw [hfactor]
      rw [Category.assoc, reassoc_of% hφ0, hψ0, ← hfactor]
    obtain ⟨G, hG₀, hG₁, hGp⟩ := exists_fiberwiseHomotopy_id_of_fiber_id
      (snd (F : SSet.{u}) Δ[n]) (φ ≫ ψ) (by rw [Category.assoc, hψp, hφp]) hF_fib
    exact isIso_of_isMinimalFibration_of_fiberwiseHomotopy_id (φ ≫ ψ)
      (by rw [Category.assoc, hψp, hφp]) G hG₀ hG₁ hGp
  have hiso_φ : IsIso φ := by
    refine ⟨⟨ψ ≫ inv (φ ≫ ψ), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩⟩
    have h1 : (inv (ψ ≫ φ) ≫ ψ) ≫ φ = 𝟙 E := by rw [Category.assoc, IsIso.inv_hom_id]
    have h2 : φ ≫ (ψ ≫ inv (φ ≫ ψ)) ≫ φ = φ := by
      rw [← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [← Category.id_comp ((ψ ≫ inv (φ ≫ ψ)) ≫ φ), ← h1, Category.assoc, h2, h1]
  exact ⟨asIso φ, hφp⟩

end LocalTriviality

end SSet
