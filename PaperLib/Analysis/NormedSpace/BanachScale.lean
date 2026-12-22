module

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Banach Scales, Hilbert Scales, Hilbert–Schmidt Scales, and Generalized Lipschitz Maps

Foundations for continuous real-indexed Banach scales (`NormedSpace.BanachScale`), Hilbert
scales (`NormedSpace.HilbertScale`), decreasing Banach scales (`NormedSpace.DecreasingBanachScale`)
with reverse reparametrization, Hilbert–Schmidt operator scales (`NormedSpace.HilbertScale.hsScale`,
reusing `TauCeti.HilbertSchmidtOp`), scale-compatible maps (`NormedSpace.IsScaleCompatible`),
and the generalized Lipschitz classes $\mathcal{GL}_q(\mathfrak{B}_1, \mathfrak{B}_2)$
(`NormedSpace.HasGeneralizedLipschitzConst`, `NormedSpace.IsGeneralizedLipschitz`) with singular
growth rate $|\beta - \alpha|^{-1/q}$ as $\beta - \alpha \to 0^+$.

## Main declarations

- **Hilbert–Schmidt operator space and left composition (`NormedSpace.HilbertSchmidtOperator`)**:
  reuses `TauCeti.HilbertSchmidtOp ℝ U H`, equipped with `HilbertSchmidtOperator.compLeft`,
  `HilbertSchmidtOperator.norm_compLeft_le`, `HilbertSchmidtOperator.norm_compLeft_apply_le`,
  `HilbertSchmidtOperator.compLeft_id`, `HilbertSchmidtOperator.compLeft_comp`, and
  `HilbertSchmidtOperator.compLeft_injective`.
- **Banach scales, Hilbert scales, and scale constructions (`NormedSpace`)**:
  `BanachScale`, `HilbertScale`, `HilbertScale.toBanachScale`, `HilbertScale.hsScale`,
  `HilbertScale.hsHilbertScale`, `BanachScale.restrict`, `HilbertScale.restrict`,
  `BanachScale.const`, `HilbertScale.const`, `DecreasingBanachScale`,
  `DecreasingBanachScale.toBanachScale`, `BanachScale.reverse`, and embedding calculus
  (`BanachScale.embed_apply_refl`, `BanachScale.embed_comp_apply`,
  `BanachScale.norm_embed_opNorm_le`, `BanachScale.embed_zero`, `BanachScale.embed_add`,
  `BanachScale.embed_sub`, `BanachScale.embed_smul`).
- **Scale-compatible maps and $\mathcal{GL}_q$ generalized Lipschitz classes (`NormedSpace`)**:
  `IsScaleCompatible`, `HasGeneralizedLipschitzConst`, `IsGeneralizedLipschitz`, with full `_def`
  and `@[simp, grind =]` `_iff` unfolding API, `HasGeneralizedLipschitzConst.lipschitzWith`,
  `HasGeneralizedLipschitzConst.continuous`, `HasGeneralizedLipschitzConst.measurable`,
  `HasGeneralizedLipschitzConst.norm_apply_le`,
  `HasGeneralizedLipschitzConst.linear_growth_of_zero_bound`,
  `HasGeneralizedLipschitzConst.linear_growth_of_uniform_zero_bound`,
  `HasGeneralizedLipschitzConst.linear_growth_of_anchor`,
  `isGeneralizedLipschitz_of_uniform_lipschitz`,
  `HasGeneralizedLipschitzConst.restrict`, and `HasGeneralizedLipschitzConst.mono_exp`.
- **Concrete non-vacuity and sharpness witnesses**:
  - `exists_isGeneralizedLipschitz_not_linear_growth`: an exponentially weighted $\ell^2$ Hilbert
    scale on $[0, 1]$ and a scale-compatible constant map in $\mathcal{GL}_3(\mathfrak{B})$
    whose norm at $0$ grows like $\beta^{-1/2}$ as $\beta \to 0^+$, refuting the unguarded linear
    growth bound $\|f(u)\|_{B_\beta} \le K |\beta - \alpha|^{-1/q} (1 + \|u\|_{B_\alpha})$.
  - `exists_isGeneralizedLipschitz_euclidean`: positive witness on `EuclideanSpace ℝ (Fin 2)`
    showing nontrivial generalized Lipschitz maps, scale compatibility, and linear growth.
  - `exists_not_isGeneralizedLipschitz_euclidean`: negative witness showing the quadratic map
    $u \mapsto \|u\|^2 e_0$ fails `IsGeneralizedLipschitz` on `EuclideanSpace ℝ (Fin 2)`.

## References

* Georgy Chargaziya, Alexei Daletskii, *Stochastic differential equations in a scale of Hilbert
  spaces 2. Global solutions*, arXiv:2107.11875 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter Set TauCeti
open scoped NNReal ENNReal RealInnerProductSpace lp Topology

namespace NormedSpace

/-! ### 1. Hilbert–Schmidt Operator Space and Left Composition -/

section HilbertSchmidtOperator

/-- The complete Hilbert space of Hilbert–Schmidt operators `U →L[ℝ] H`, reusing
`TauCeti.HilbertSchmidtOp ℝ U H` (whose norm is `ContinuousLinearMap.hilbertSchmidtNorm` and
whose completeness comes from `TauCeti.OperatorIdealFamily.hilbertSchmidt_isComplete`). -/
abbrev HilbertSchmidtOperator (U H : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] : Type _ :=
  TauCeti.HilbertSchmidtOp ℝ U H

namespace HilbertSchmidtOperator

variable {U H H' H'' : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup H''] [InnerProductSpace ℝ H''] [CompleteSpace H'']

/-- Norm characterization: `‖T‖ = T.toContinuousLinearMap.hilbertSchmidtNorm`. -/
theorem norm_eq_hilbertSchmidtNorm (T : HilbertSchmidtOperator U H) :
    ‖T‖ = T.toContinuousLinearMap.hilbertSchmidtNorm :=
  HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm T

/-- Left composition `T ↦ L ∘L T` as a continuous linear map between Hilbert–Schmidt spaces. -/
@[expose] noncomputable def compLeft (L : H →L[ℝ] H') :
    HilbertSchmidtOperator U H →L[ℝ] HilbertSchmidtOperator U H' :=
  HilbertSchmidtOp.postComp L

/-- Definitional formula for `HilbertSchmidtOperator.compLeft`. -/
theorem compLeft_def (L : H →L[ℝ] H') :
    compLeft (U := U) L = HilbertSchmidtOp.postComp L := rfl

@[simp, grind =]
theorem toContinuousLinearMap_compLeft (L : H →L[ℝ] H') (T : HilbertSchmidtOperator U H) :
    (compLeft L T).toContinuousLinearMap = L.comp T.toContinuousLinearMap := rfl

/-- Operator-norm bound `‖compLeft L‖ ≤ ‖L‖`. -/
theorem norm_compLeft_le (L : H →L[ℝ] H') : ‖compLeft (U := U) L‖ ≤ ‖L‖ :=
  HilbertSchmidtOp.norm_postComp_le L

/-- Hilbert–Schmidt norm bound `‖compLeft L T‖ ≤ ‖L‖ * ‖T‖`. -/
theorem norm_compLeft_apply_le (L : H →L[ℝ] H') (T : HilbertSchmidtOperator U H) :
    ‖compLeft L T‖ ≤ ‖L‖ * ‖T‖ :=
  HilbertSchmidtOp.norm_postComp_apply_le L T

/-- Left composition with the identity operator is the identity on `HilbertSchmidtOperator U H`. -/
@[simp]
theorem compLeft_id :
    compLeft (U := U) (ContinuousLinearMap.id ℝ H) =
      ContinuousLinearMap.id ℝ (HilbertSchmidtOperator U H) := by
  ext T x; simp

/-- Functoriality of left composition: `compLeft (L₂ ∘L L₁) = (compLeft L₂) ∘L (compLeft L₁)`. -/
theorem compLeft_comp (L₂ : H' →L[ℝ] H'') (L₁ : H →L[ℝ] H') :
    compLeft (U := U) (L₂.comp L₁) = (compLeft L₂).comp (compLeft L₁) := by
  ext T x; simp

/-- Pointwise functoriality of left composition. -/
theorem compLeft_comp_apply (L₂ : H' →L[ℝ] H'') (L₁ : H →L[ℝ] H')
    (T : HilbertSchmidtOperator U H) :
    compLeft (L₂.comp L₁) T = compLeft L₂ (compLeft L₁ T) := by
  ext x; simp

/-- Left composition with an injective operator is injective. -/
theorem compLeft_injective {L : H →L[ℝ] H'} (hL : Function.Injective L) :
    Function.Injective (compLeft (U := U) L) := fun _ _ hST ↦ by
  ext x
  exact hL <| by
    have h := congrArg (fun A : HilbertSchmidtOperator U H' ↦ A.toContinuousLinearMap x) hST
    simpa only [toContinuousLinearMap_compLeft, ContinuousLinearMap.comp_apply] using h

end HilbertSchmidtOperator

end HilbertSchmidtOperator

/-! ### 2. Banach Scales, Hilbert Scales, and Hilbert–Schmidt Operator Scales -/

section BanachAndHilbertScales

/-- A **Banach scale** on `[a, b]` is a family `(space α)` of real Banach spaces indexed by
`α ∈ Set.Icc a b` equipped with injective contractive continuous linear embeddings
`embed : space α →L[ℝ] space β` (`α ≤ β`) satisfying identity and transitivity coherence. -/
structure BanachScale (a b : ℝ) where
  /-- The Banach space at scale level `α ∈ [a, b]`. -/
  space : Set.Icc a b → Type*
  /-- Normed additive commutative group structure on each scale space. -/
  [normedAddCommGroup : ∀ α, NormedAddCommGroup (space α)]
  /-- Real normed vector space structure on each scale space. -/
  [normedSpace : ∀ α, NormedSpace ℝ (space α)]
  /-- Completeness of each scale space. -/
  [completeSpace : ∀ α, CompleteSpace (space α)]
  /-- Contractive continuous linear embedding `B_α →L[ℝ] B_β` for `α ≤ β`. -/
  embed : ∀ {α β : Set.Icc a b}, α ≤ β → (space α →L[ℝ] space β)
  /-- Self-embedding coherence: `embed le_rfl = id`. -/
  embed_refl : ∀ α, embed le_rfl = ContinuousLinearMap.id ℝ (space α)
  /-- Transitivity coherence: `(embed h₂).comp (embed h₁) = embed (h₁.trans h₂)`. -/
  embed_comp : ∀ {α β γ} (h₁ : α ≤ β) (h₂ : β ≤ γ),
    (embed h₂).comp (embed h₁) = embed (h₁.trans h₂)
  /-- Injectivity of every scale embedding. -/
  embed_injective : ∀ {α β} (h : α ≤ β), Function.Injective (embed h)
  /-- Contractivity of every scale embedding: `‖embed h u‖ ≤ ‖u‖`. -/
  norm_embed_le : ∀ {α β} (h : α ≤ β) (u : space α), ‖embed h u‖ ≤ ‖u‖

attribute [instance] BanachScale.normedAddCommGroup BanachScale.normedSpace
  BanachScale.completeSpace

namespace BanachScale

variable {a b : ℝ} (B : BanachScale a b)

@[simp]
theorem embed_apply_refl (α : Set.Icc a b) (u : B.space α) : B.embed le_rfl u = u := by
  rw [B.embed_refl α, ContinuousLinearMap.id_apply]

@[simp]
theorem embed_comp_apply {α β γ : Set.Icc a b} (h₁ : α ≤ β) (h₂ : β ≤ γ) (u : B.space α) :
    B.embed h₂ (B.embed h₁ u) = B.embed (h₁.trans h₂) u := by
  rw [← ContinuousLinearMap.comp_apply, B.embed_comp h₁ h₂]

/-- Every scale embedding has operator norm at most `1`. -/
theorem norm_embed_opNorm_le {α β : Set.Icc a b} (h : α ≤ β) : ‖B.embed h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact B.norm_embed_le h u

@[simp]
theorem embed_zero {α β : Set.Icc a b} (h : α ≤ β) : B.embed h 0 = 0 := map_zero (B.embed h)

@[simp]
theorem embed_add {α β : Set.Icc a b} (h : α ≤ β) (u v : B.space α) :
    B.embed h (u + v) = B.embed h u + B.embed h v := map_add (B.embed h) u v

@[simp]
theorem embed_sub {α β : Set.Icc a b} (h : α ≤ β) (u v : B.space α) :
    B.embed h (u - v) = B.embed h u - B.embed h v := map_sub (B.embed h) u v

theorem embed_smul {α β : Set.Icc a b} (h : α ≤ β) (c : ℝ) (u : B.space α) :
    B.embed h (c • u) = c • B.embed h u := map_smul (B.embed h) c u

/-- Constant Banach scale with fixed Banach space `E` at every index `α ∈ [a, b]`. -/
@[expose] def const (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    BanachScale a b where
  space _ := E
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed _ := ContinuousLinearMap.id ℝ E
  embed_refl _ := rfl
  embed_comp _ _ := rfl
  embed_injective _ := Function.injective_id
  norm_embed_le _ _ := le_rfl

@[simp]
theorem const_space (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (α : Set.Icc a b) : (const a b E).space α = E := rfl

@[simp]
theorem const_embed (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β : Set.Icc a b} (h : α ≤ β) :
    (const a b E).embed h = ContinuousLinearMap.id ℝ E := rfl

/-- Restriction of a `BanachScale a b` to a subinterval `[a', b'] ⊆ [a, b]`. -/
@[expose] def restrict {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : BanachScale a' b' where
  space α := B.space ⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed h := B.embed h
  embed_refl _ := B.embed_refl _
  embed_comp h₁ h₂ := B.embed_comp h₁ h₂
  embed_injective h := B.embed_injective h
  norm_embed_le h u := B.norm_embed_le h u

@[simp]
theorem restrict_space {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (α : Set.Icc a' b') :
    (B.restrict ha hb).space α = B.space ⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩ := rfl

@[simp]
theorem restrict_embed {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    {α β : Set.Icc a' b'} (h : α ≤ β) :
    (B.restrict ha hb).embed h =
        B.embed (show (⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩ :
      Set.Icc a b) ≤ ⟨β, ⟨ha.trans β.property.1, β.property.2.trans hb⟩⟩ from h) := rfl

end BanachScale

/-- A **Hilbert scale** on `[a, b]` is a family `(space α)` of complete real Hilbert spaces indexed
by `α ∈ Set.Icc a b` with injective contractive coherent embeddings. -/
structure HilbertScale (a b : ℝ) where
  /-- The Hilbert space at scale level `α ∈ [a, b]`. -/
  space : Set.Icc a b → Type*
  /-- Normed additive commutative group structure on each scale space. -/
  [normedAddCommGroup : ∀ α, NormedAddCommGroup (space α)]
  /-- Real inner product space structure on each scale space. -/
  [innerProductSpace : ∀ α, InnerProductSpace ℝ (space α)]
  /-- Completeness of each scale space. -/
  [completeSpace : ∀ α, CompleteSpace (space α)]
  /-- Contractive continuous linear embedding `X_α →L[ℝ] X_β` for `α ≤ β`. -/
  embed : ∀ {α β : Set.Icc a b}, α ≤ β → (space α →L[ℝ] space β)
  /-- Self-embedding coherence: `embed le_rfl = id`. -/
  embed_refl : ∀ α, embed le_rfl = ContinuousLinearMap.id ℝ (space α)
  /-- Transitivity coherence: `(embed h₂).comp (embed h₁) = embed (h₁.trans h₂)`. -/
  embed_comp : ∀ {α β γ} (h₁ : α ≤ β) (h₂ : β ≤ γ),
    (embed h₂).comp (embed h₁) = embed (h₁.trans h₂)
  /-- Injectivity of every scale embedding. -/
  embed_injective : ∀ {α β} (h : α ≤ β), Function.Injective (embed h)
  /-- Contractivity of every scale embedding: `‖embed h u‖ ≤ ‖u‖`. -/
  norm_embed_le : ∀ {α β} (h : α ≤ β) (u : space α), ‖embed h u‖ ≤ ‖u‖

attribute [instance] HilbertScale.normedAddCommGroup HilbertScale.innerProductSpace
  HilbertScale.completeSpace

namespace HilbertScale

variable {a b : ℝ} (X : HilbertScale a b)

/-- View a `HilbertScale a b` as a `BanachScale a b` via `InnerProductSpace.toNormedSpace`. -/
@[expose] def toBanachScale : BanachScale a b where
  space := X.space
  normedAddCommGroup := X.normedAddCommGroup
  normedSpace := fun α ↦ (X.innerProductSpace α).toNormedSpace
  completeSpace := X.completeSpace
  embed := X.embed
  embed_refl := X.embed_refl
  embed_comp := X.embed_comp
  embed_injective := X.embed_injective
  norm_embed_le := X.norm_embed_le

@[simp]
theorem toBanachScale_space (α : Set.Icc a b) : X.toBanachScale.space α = X.space α := rfl

@[simp]
theorem toBanachScale_embed {α β : Set.Icc a b} (h : α ≤ β) :
    X.toBanachScale.embed h = X.embed h := rfl

/-- Constant Hilbert scale with fixed complete real Hilbert space `H` at every `α ∈ [a, b]`. -/
@[expose] def const (a b : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    HilbertScale a b where
  space _ := H
  normedAddCommGroup _ := inferInstance
  innerProductSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed _ := ContinuousLinearMap.id ℝ H
  embed_refl _ := rfl
  embed_comp _ _ := rfl
  embed_injective _ := Function.injective_id
  norm_embed_le _ _ := le_rfl

@[simp]
theorem const_space (a b : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α : Set.Icc a b) : (const a b H).space α = H := rfl

@[simp]
theorem const_embed (a b : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α β : Set.Icc a b} (h : α ≤ β) :
    (const a b H).embed h = ContinuousLinearMap.id ℝ H := rfl

/-- Restriction of a `HilbertScale a b` to a subinterval `[a', b'] ⊆ [a, b]`. -/
@[expose] def restrict {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : HilbertScale a' b' where
  space α := X.space ⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩
  normedAddCommGroup _ := inferInstance
  innerProductSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed h := X.embed h
  embed_refl _ := X.embed_refl _
  embed_comp h₁ h₂ := X.embed_comp h₁ h₂
  embed_injective h := X.embed_injective h
  norm_embed_le h u := X.norm_embed_le h u

@[simp]
theorem restrict_space {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (α : Set.Icc a' b') :
    (X.restrict ha hb).space α = X.space ⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩ := rfl

@[simp]
theorem restrict_embed {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    {α β : Set.Icc a' b'} (h : α ≤ β) :
    (X.restrict ha hb).embed h =
        X.embed (show (⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩ :
      Set.Icc a b) ≤ ⟨β, ⟨ha.trans β.property.1, β.property.2.trans hb⟩⟩ from h) := rfl

/-- The **Hilbert–Schmidt operator Hilbert scale** `α ↦ HilbertSchmidtOperator U (X.space α)`. -/
@[expose] noncomputable def hsHilbertScale (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] : HilbertScale a b where
  space α := HilbertSchmidtOperator U (X.space α)
  normedAddCommGroup _ := inferInstance
  innerProductSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed h := HilbertSchmidtOperator.compLeft (X.embed h)
  embed_refl α := by
    ext T u
    change (X.embed le_rfl) (T.toContinuousLinearMap u) = T.toContinuousLinearMap u
    rw [X.embed_refl α, ContinuousLinearMap.id_apply]
  embed_comp h₁ h₂ := by
    ext T u
    change (X.embed h₂) ((X.embed h₁) (T.toContinuousLinearMap u)) =
      (X.embed (h₁.trans h₂)) (T.toContinuousLinearMap u)
    rw [← ContinuousLinearMap.comp_apply, X.embed_comp h₁ h₂]
  embed_injective h := HilbertSchmidtOperator.compLeft_injective (X.embed_injective h)
  norm_embed_le h T := by
    calc ‖HilbertSchmidtOperator.compLeft (U := U) (X.embed h) T‖
        ≤ ‖X.embed h‖ * ‖T‖ := HilbertSchmidtOperator.norm_compLeft_apply_le _ _
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right
          (X.toBanachScale.norm_embed_opNorm_le h) (norm_nonneg T)
      _ = ‖T‖ := one_mul _

/-- The **Hilbert–Schmidt operator Banach scale** `α ↦ HilbertSchmidtOperator U (X.space α)`. -/
@[expose] noncomputable def hsScale (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] : BanachScale a b :=
  (X.hsHilbertScale U).toBanachScale

@[simp]
theorem hsScale_space (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (α : Set.Icc a b) :
    (X.hsScale U).space α = HilbertSchmidtOperator U (X.space α) := rfl

@[simp]
theorem hsScale_embed (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] {α β : Set.Icc a b} (h : α ≤ β) :
    (X.hsScale U).embed h = HilbertSchmidtOperator.compLeft (X.embed h) := rfl

end HilbertScale

/-- A **decreasing Banach scale** on `[a, b]` has embeddings `space α →L[ℝ] space β` for `β ≤ α`. -/
structure DecreasingBanachScale (a b : ℝ) where
  /-- The Banach space at scale level `α ∈ [a, b]`. -/
  space : Set.Icc a b → Type*
  /-- Normed additive commutative group structure on each scale space. -/
  [normedAddCommGroup : ∀ α, NormedAddCommGroup (space α)]
  /-- Real normed vector space structure on each scale space. -/
  [normedSpace : ∀ α, NormedSpace ℝ (space α)]
  /-- Completeness of each scale space. -/
  [completeSpace : ∀ α, CompleteSpace (space α)]
  /-- Contractive continuous linear embedding `B_α →L[ℝ] B_β` for `β ≤ α`. -/
  embed : ∀ {α β : Set.Icc a b}, β ≤ α → (space α →L[ℝ] space β)
  /-- Self-embedding coherence: `embed le_rfl = id`. -/
  embed_refl : ∀ α, embed le_rfl = ContinuousLinearMap.id ℝ (space α)
  /-- Transitivity coherence: `(embed h₂).comp (embed h₁) = embed (h₂.trans h₁)`. -/
  embed_comp : ∀ {α β γ} (h₁ : β ≤ α) (h₂ : γ ≤ β),
    (embed h₂).comp (embed h₁) = embed (h₂.trans h₁)
  /-- Injectivity of every scale embedding. -/
  embed_injective : ∀ {α β} (h : β ≤ α), Function.Injective (embed h)
  /-- Contractivity of every scale embedding: `‖embed h u‖ ≤ ‖u‖`. -/
  norm_embed_le : ∀ {α β} (h : β ≤ α) (u : space α), ‖embed h u‖ ≤ ‖u‖

attribute [instance] DecreasingBanachScale.normedAddCommGroup DecreasingBanachScale.normedSpace
  DecreasingBanachScale.completeSpace

/-- Reparametrizing a decreasing Banach scale by `α ↦ a + b - α` gives an increasing scale. -/
@[expose] def DecreasingBanachScale.toBanachScale {a b : ℝ} (D : DecreasingBanachScale a b) :
    BanachScale a b where
  space α := D.space ⟨a +
      b - α, ⟨by linarith [α.property.1, α.property.2], by linarith [α.property.1, α.property.2]⟩⟩
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed {α β} h :=
    D.embed (show (⟨a +
        b - β, ⟨by linarith [β.property.1, β.property.2], by linarith [β.property.1,
            β.property.2]⟩⟩ :
      Set.Icc a b) ≤
          ⟨a + b - α, ⟨by linarith [α.property.1, α.property.2], by linarith [α.property.1,
              α.property.2]⟩⟩ by
        change a + b - (β : ℝ) ≤ a + b - (α : ℝ); linarith [Subtype.coe_le_coe.mpr h])
  embed_refl _ := D.embed_refl _
  embed_comp _ _ := D.embed_comp _ _
  embed_injective _ := D.embed_injective _
  norm_embed_le _ u := D.norm_embed_le _ u

/-- Reparametrizing an increasing `BanachScale a b` by `α ↦ a + b - α` gives a decreasing scale. -/
@[expose] def BanachScale.reverse {a b : ℝ} (B : BanachScale a b) : DecreasingBanachScale a b where
  space α := B.space ⟨a +
      b - α, ⟨by linarith [α.property.1, α.property.2], by linarith [α.property.1, α.property.2]⟩⟩
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed {α β} h :=
    B.embed (show (⟨a +
        b - α, ⟨by linarith [α.property.1, α.property.2], by linarith [α.property.1,
            α.property.2]⟩⟩ :
      Set.Icc a b) ≤
          ⟨a + b - β, ⟨by linarith [β.property.1, β.property.2], by linarith [β.property.1,
              β.property.2]⟩⟩ by
        change a + b - (α : ℝ) ≤ a + b - (β : ℝ); linarith [Subtype.coe_le_coe.mpr h])
  embed_refl _ := B.embed_refl _
  embed_comp _ _ := B.embed_comp _ _
  embed_injective _ := B.embed_injective _
  norm_embed_le _ u := B.norm_embed_le _ u

@[simp]
theorem DecreasingBanachScale.toBanachScale_space {a b : ℝ} (D : DecreasingBanachScale a b)
    (α : Set.Icc a b) :
    D.toBanachScale.space α =
      D.space ⟨a + b - α,
        ⟨by linarith [α.property.1, α.property.2],
          by linarith [α.property.1, α.property.2]⟩⟩ := rfl

@[simp]
theorem BanachScale.reverse_space {a b : ℝ} (B : BanachScale a b) (α : Set.Icc a b) :
    B.reverse.space α =
      B.space ⟨a + b - α,
        ⟨by linarith [α.property.1, α.property.2],
          by linarith [α.property.1, α.property.2]⟩⟩ := rfl

end BanachAndHilbertScales

/-! ### 3. Scale-Compatible Maps and Generalized Lipschitz Class $\mathcal{GL}_q$ -/

section GeneralizedLipschitz

variable {a b : ℝ}

/-- A family `f : ∀ {α β}, α < β → B₁.space α → B₂.space β` is **scale-compatible** if
`B₂.embed hβ (f h₁ u) = f h₂ (B₁.embed hα u)` for all `α ≤ α'`, `β ≤ β'`, `α < β`, `α' < β'`. -/
@[expose] def IsScaleCompatible (B₁ B₂ : BanachScale a b)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) : Prop :=
  ∀ {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
    (u : B₁.space α), B₂.embed hβ (f h₁ u) = f h₂ (B₁.embed hα u)

/-- Definitional unfolding of `NormedSpace.IsScaleCompatible`. -/
theorem isScaleCompatible_def (B₁ B₂ : BanachScale a b)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) :
    IsScaleCompatible B₁ B₂ f =
      (∀ {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
        (u : B₁.space α), B₂.embed hβ (f h₁ u) = f h₂ (B₁.embed hα u)) := rfl

@[simp, grind =]
theorem isScaleCompatible_iff (B₁ B₂ : BanachScale a b)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) :
    IsScaleCompatible B₁ B₂ f ↔
      ∀ {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
        (u : B₁.space α), B₂.embed hβ (f h₁ u) = f h₂ (B₁.embed hα u) := Iff.rfl

/-- Quantitative generalized Lipschitz predicate with exponent `q > 0` and constant `L > 0`. -/
@[expose] def HasGeneralizedLipschitzConst (B₁ B₂ : BanachScale a b) (q L : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) : Prop :=
  0 < q ∧ 0 < L ∧ IsScaleCompatible B₁ B₂ f ∧
    ∀ {α β : Set.Icc a b} (h : α < β) (u v : B₁.space α),
      ‖f h u - f h v‖ ≤ (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u - v‖

/-- Definitional unfolding of `NormedSpace.HasGeneralizedLipschitzConst`. -/
theorem hasGeneralizedLipschitzConst_def (B₁ B₂ : BanachScale a b) (q L : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) :
    HasGeneralizedLipschitzConst B₁ B₂ q L f =
      (0 < q ∧ 0 < L ∧ IsScaleCompatible B₁ B₂ f ∧
        ∀ {α β : Set.Icc a b} (h : α < β) (u v : B₁.space α),
          ‖f h u - f h v‖ ≤ (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u - v‖) := rfl

@[simp, grind =]
theorem hasGeneralizedLipschitzConst_iff (B₁ B₂ : BanachScale a b) (q L : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) :
    HasGeneralizedLipschitzConst B₁ B₂ q L f ↔
      0 < q ∧ 0 < L ∧ IsScaleCompatible B₁ B₂ f ∧
        ∀ {α β : Set.Icc a b} (h : α < β) (u v : B₁.space α),
          ‖f h u - f h v‖ ≤ (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u - v‖ := Iff.rfl

/-- Membership in the **generalized Lipschitz class** $\mathcal{GL}_q(\mathfrak{B}_1,
\mathfrak{B}_2)$. -/
@[expose] def IsGeneralizedLipschitz (B₁ B₂ : BanachScale a b) (q : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) : Prop :=
  ∃ L, HasGeneralizedLipschitzConst B₁ B₂ q L f

/-- Definitional unfolding of `NormedSpace.IsGeneralizedLipschitz`. -/
theorem isGeneralizedLipschitz_def (B₁ B₂ : BanachScale a b) (q : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) :
    IsGeneralizedLipschitz B₁ B₂ q f = ∃ L, HasGeneralizedLipschitzConst B₁ B₂ q L f := rfl

@[simp, grind =]
theorem isGeneralizedLipschitz_iff (B₁ B₂ : BanachScale a b) (q : ℝ)
    (f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β) :
    IsGeneralizedLipschitz B₁ B₂ q f ↔ ∃ L, HasGeneralizedLipschitzConst B₁ B₂ q L f := Iff.rfl

namespace HasGeneralizedLipschitzConst

variable {B₁ B₂ : BanachScale a b} {q L : ℝ}
  {f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β}

theorem q_pos (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f) : 0 < q := hf.1

theorem L_pos (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f) : 0 < L := hf.2.1

theorem isScaleCompatible (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f) :
    IsScaleCompatible B₁ B₂ f := hf.2.2.1

theorem norm_sub_le (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f) {α β : Set.Icc a b}
    (h : α < β) (u v : B₁.space α) :
    ‖f h u - f h v‖ ≤ (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u - v‖ := hf.2.2.2 h u v

theorem isGeneralizedLipschitz (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f) :
    IsGeneralizedLipschitz B₁ B₂ q f := ⟨L, hf⟩

/-- Every fixed-level realization `f h : B₁.space α → B₂.space β` (`α < β`) is Lipschitz with
constant `L / (β - α)^(1/q)`. -/
theorem lipschitzWith (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    {α β : Set.Icc a b} (h : α < β) :
    LipschitzWith (Real.toNNReal (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q))) (f h) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hnonneg : 0 ≤ L / ((β : ℝ) - (α : ℝ)) ^ (1 / q) := by
    have hq : 0 < q := hf.q_pos
    have hL : 0 < L := hf.L_pos
    have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
    positivity
  rw [Real.coe_toNNReal _ hnonneg, dist_eq_norm, dist_eq_norm]
  exact hf.norm_sub_le h u v

/-- Every fixed-level realization `f h : B₁.space α → B₂.space β` (`α < β`) is continuous. -/
theorem continuous (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    {α β : Set.Icc a b} (h : α < β) : Continuous (f h) :=
  (hf.lipschitzWith h).continuous

/-- Every fixed-level realization `f h : B₁.space α → B₂.space β` (`α < β`) is Borel
measurable. -/
theorem measurable (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    {α β : Set.Icc a b} (h : α < β)
    [MeasurableSpace (B₁.space α)] [BorelSpace (B₁.space α)]
    [MeasurableSpace (B₂.space β)] [BorelSpace (B₂.space β)] :
    Measurable (f h) :=
  (hf.continuous h).measurable

/-- Triangle-inequality bound relative to `0`:
`‖f h u‖ ≤ ‖f h 0‖ + (L / (β - α)^(1/q)) * ‖u‖`. -/
theorem norm_apply_le (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    {α β : Set.Icc a b} (h : α < β) (u : B₁.space α) :
    ‖f h u‖ ≤ ‖f h 0‖ + (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u‖ := by
  have hsub := hf.norm_sub_le h u 0
  rw [sub_zero] at hsub
  calc ‖f h u‖ = ‖(f h u - f h 0) + f h 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f h u - f h 0‖ + ‖f h 0‖ := norm_add_le _ _
    _ ≤ (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u‖ + ‖f h 0‖ := by linarith
    _ = ‖f h 0‖ + (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u‖ := add_comm _ _

/-- **Linear growth under a singular zero-value bound:** if `‖f h 0‖ ≤ M / (β - α)^(1/q)` for
some `M ≥ 0` and all `α < β`, then `‖f h u‖ ≤ (K / (β - α)^(1/q)) * (1 + ‖u‖)` with
`K = max L M > 0`. -/
theorem linear_growth_of_zero_bound (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    (h0 : ∃ M ≥ 0, ∀ {α β : Set.Icc a b} (h : α < β),
      ‖f h 0‖ ≤ M / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) :
    ∃ K > 0, ∀ {α β : Set.Icc a b} (h : α < β) (u : B₁.space α),
      ‖f h u‖ ≤ (K / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * (1 + ‖u‖) := by
  obtain ⟨M, _, hM⟩ := h0
  let K : ℝ := max L M
  refine ⟨K, lt_of_lt_of_le hf.L_pos (le_max_left _ _), fun {α β} h u ↦ ?_⟩
  have hpow : 0 < ((β : ℝ) - (α : ℝ)) ^ (1 / q) := Real.rpow_pos_of_pos (sub_pos.mpr h) _
  have hLle : L / ((β : ℝ) - (α : ℝ)) ^ (1 / q) ≤ K / ((β : ℝ) - (α : ℝ)) ^ (1 / q) :=
    div_le_div_of_nonneg_right (le_max_left L M) hpow.le
  have hMle : M / ((β : ℝ) - (α : ℝ)) ^ (1 / q) ≤ K / ((β : ℝ) - (α : ℝ)) ^ (1 / q) :=
    div_le_div_of_nonneg_right (le_max_right L M) hpow.le
  have h1 := (hf.norm_apply_le h u).trans (add_le_add (hM h)
    (mul_le_mul_of_nonneg_right hLle (norm_nonneg u)))
  have h2 := add_le_add_left hMle ((K / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u‖)
  linarith [h1.trans h2]

/-- **Linear growth under a uniform zero-value bound:** if `‖f h 0‖ ≤ C` uniformly for all `α < β`,
then `‖f h u‖ ≤ (K / (β - α)^(1/q)) * (1 + ‖u‖)` for some `K > 0`. -/
theorem linear_growth_of_uniform_zero_bound (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    (h0 : ∃ C ≥ 0, ∀ {α β : Set.Icc a b} (h : α < β), ‖f h 0‖ ≤ C) :
    ∃ K > 0, ∀ {α β : Set.Icc a b} (h : α < β) (u : B₁.space α),
      ‖f h u‖ ≤ (K / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * (1 + ‖u‖) := by
  obtain ⟨C, hC0, hC⟩ := h0
  rcases le_or_gt b a with hba | hab
  · refine ⟨1, zero_lt_one, fun {α β} h ↦ ?_⟩
    exfalso; linarith [α.property.1, β.property.2, (show (α : ℝ) < β from h)]
  · have hq : 0 < q := hf.q_pos
    let M : ℝ := C * (b - a) ^ (1 / q)
    refine hf.linear_growth_of_zero_bound ⟨M,
      mul_nonneg hC0 (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _), fun {α β} h ↦ ?_⟩
    have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
    have hβα_le : (β : ℝ) - (α : ℝ) ≤ b - a := by linarith [α.property.1, β.property.2]
    have hpow_le : ((β : ℝ) - (α : ℝ)) ^ (1 / q) ≤ (b - a) ^ (1 / q) :=
      Real.rpow_le_rpow hβα_pos.le hβα_le (by positivity)
    have hpow_pos : 0 < ((β : ℝ) - (α : ℝ)) ^ (1 / q) := Real.rpow_pos_of_pos hβα_pos _
    calc ‖f h 0‖ ≤ C := hC h
      _ = C * ((β : ℝ) - (α : ℝ)) ^ (1 / q) / ((β : ℝ) - (α : ℝ)) ^ (1 / q) := by
          field_simp [hpow_pos.ne']
      _ ≤ M / ((β : ℝ) - (α : ℝ)) ^ (1 / q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC0) hpow_pos.le

/-- **Linear growth when `f · 0` is anchored at the left endpoint `a`:** if `a < b` and
`f h 0 = B₂.embed hβ y₀` for some `y₀ ∈ B₂.space ⟨a, ...⟩`, then linear growth holds. -/
theorem linear_growth_of_anchor (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    {hab : a < b} (y₀ : B₂.space ⟨a, ⟨le_rfl, hab.le⟩⟩)
    (hy₀ : ∀ {α β : Set.Icc a b} (h : α < β),
      f h 0 = B₂.embed (show (⟨a, ⟨le_rfl, hab.le⟩⟩ : Set.Icc a b) ≤ β from β.property.1) y₀) :
    ∃ K > 0, ∀ {α β : Set.Icc a b} (h : α < β) (u : B₁.space α),
      ‖f h u‖ ≤ (K / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * (1 + ‖u‖) :=
  hf.linear_growth_of_uniform_zero_bound ⟨‖y₀‖, norm_nonneg y₀, fun h ↦ by
    rw [hy₀ h]; exact B₂.norm_embed_le _ y₀⟩

/-- Restriction of a `HasGeneralizedLipschitzConst` map to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem restrict (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    HasGeneralizedLipschitzConst (B₁.restrict ha hb) (B₂.restrict ha hb) q L
      (fun {α β} (h : α < β) u ↦ f (show (⟨α, ⟨ha.trans α.property.1, α.property.2.trans hb⟩⟩ :
        Set.Icc a b) < ⟨β, ⟨ha.trans β.property.1, β.property.2.trans hb⟩⟩ from h) u) :=
  ⟨hf.q_pos, hf.L_pos, fun hα hβ h₁ h₂ u ↦ hf.isScaleCompatible hα hβ h₁ h₂ u,
    fun h u v ↦ hf.norm_sub_le h u v⟩

/-- **Exponent monotonicity of $\mathcal{GL}_q$:** if `0 < q' ≤ q` and `a ≤ b` (or any interval
where `α < β` implies `β - α ≤ b - a`), then every map in `HasGeneralizedLipschitzConst B₁ B₂ q L f`
belongs to `HasGeneralizedLipschitzConst B₁ B₂ q' (L * max 1 ((b - a) ^ (1 / q' - 1 / q))) f`. -/
theorem mono_exp (hf : HasGeneralizedLipschitzConst B₁ B₂ q L f)
    {q' : ℝ} (hq' : 0 < q') (hqq' : q' ≤ q) :
    HasGeneralizedLipschitzConst B₁ B₂ q' (L * max 1 ((b - a) ^ (1 / q' - 1 / q))) f := by
  have hmax_pos : 0 < max 1 ((b - a) ^ (1 / q' - 1 / q)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hq', mul_pos hf.L_pos hmax_pos, hf.isScaleCompatible, fun {α β} h u v ↦ ?_⟩
  have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
  have hβα_le : (β : ℝ) - (α : ℝ) ≤ b - a := by linarith [α.property.1, β.property.2]
  have hexp_nonneg : 0 ≤ 1 / q' - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hq' hqq')
  have hpow_le : ((β : ℝ) - (α : ℝ)) ^ (1 / q' - 1 / q) ≤ max 1 ((b - a) ^ (1 / q' - 1 / q)) :=
    (Real.rpow_le_rpow hβα_pos.le hβα_le hexp_nonneg).trans (le_max_right _ _)
  have hsplit : ((β : ℝ) - (α : ℝ)) ^ (1 / q') =
      ((β : ℝ) - (α : ℝ)) ^ (1 / q) * ((β : ℝ) - (α : ℝ)) ^ (1 / q' - 1 / q) := by
    rw [← Real.rpow_add hβα_pos]; congr 1; ring
  have hcoeff : L / ((β : ℝ) - (α : ℝ)) ^ (1 / q) ≤
      L * max 1 ((b - a) ^ (1 / q' - 1 / q)) / ((β : ℝ) - (α : ℝ)) ^ (1 / q') := by
    have h1 : 0 < ((β : ℝ) - (α : ℝ)) ^ (1 / q) := Real.rpow_pos_of_pos hβα_pos _
    have h2 : 0 < ((β : ℝ) - (α : ℝ)) ^ (1 / q' - 1 / q) := Real.rpow_pos_of_pos hβα_pos _
    rw [hsplit, div_le_div_iff₀ h1 (mul_pos h1 h2)]
    have hL : 0 < L := hf.L_pos
    calc L * (((β : ℝ) - (α : ℝ)) ^ (1 / q) * ((β : ℝ) - (α : ℝ)) ^ (1 / q' - 1 / q))
        = (L * ((β : ℝ) - (α : ℝ)) ^ (1 / q' - 1 / q)) * ((β : ℝ) - (α : ℝ)) ^ (1 / q) := by ring
      _ ≤ (L * max 1 ((b - a) ^ (1 / q' - 1 / q))) * ((β : ℝ) - (α : ℝ)) ^ (1 / q) := by gcongr
  exact (hf.norm_sub_le h u v).trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (u - v)))

end HasGeneralizedLipschitzConst

/-- **Uniformly Lipschitz maps belong to $\mathcal{GL}_q(\mathfrak{B}, \mathfrak{B})$:** if a
levelwise family `φ : ∀ α, B.space α → B.space α` commutes with scale embeddings and is uniformly
`M`-Lipschitz (`M > 0`) on every `B.space α`, then `(α < β) ↦ B.embed h.le ∘ φ α` satisfies
`HasGeneralizedLipschitzConst B B q ((b - a)^(1/q) * M)` whenever `a < b` and `q > 0`. -/
theorem isGeneralizedLipschitz_of_uniform_lipschitz {a b q M : ℝ} (hab : a < b) (hq : 0 < q)
    (hM : 0 < M) (B : BanachScale a b) (φ : ∀ α : Set.Icc a b, B.space α → B.space α)
    (hcompat : ∀ {α β : Set.Icc a b} (h : α ≤ β) (u : B.space α),
      B.embed h (φ α u) = φ β (B.embed h u))
    (hlip : ∀ α : Set.Icc a b, ∀ u v : B.space α, ‖φ α u - φ α v‖ ≤ M * ‖u - v‖) :
    HasGeneralizedLipschitzConst B B q ((b - a) ^ (1 / q) * M)
      (fun {α _} h u ↦ B.embed h.le (φ α u)) := by
  refine ⟨hq, mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab) _) hM, ?_, ?_⟩
  · intro α α' β β' hα hβ h₁ h₂ u
    change B.embed hβ (B.embed h₁.le (φ α u)) = B.embed h₂.le (φ α' (B.embed hα u))
    rw [B.embed_comp_apply h₁.le hβ, ← B.embed_comp_apply hα h₂.le, hcompat hα u]
  · intro α β h u v
    have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
    have hβα_le : (β : ℝ) - (α : ℝ) ≤ b - a := by linarith [α.property.1, β.property.2]
    have hpow_pos : 0 < ((β : ℝ) - (α : ℝ)) ^ (1 / q) := Real.rpow_pos_of_pos hβα_pos _
    have hpow_le : ((β : ℝ) - (α : ℝ)) ^ (1 / q) ≤ (b - a) ^ (1 / q) :=
      Real.rpow_le_rpow hβα_pos.le hβα_le (by positivity)
    have hM_le : M ≤ (b - a) ^ (1 / q) * M / ((β : ℝ) - (α : ℝ)) ^ (1 / q) := by
      rw [le_div_iff₀ hpow_pos, mul_comm M]
      exact mul_le_mul_of_nonneg_right hpow_le hM.le
    calc ‖B.embed h.le (φ α u) - B.embed h.le (φ α v)‖
        = ‖B.embed h.le (φ α u - φ α v)‖ := by rw [B.embed_sub]
      _ ≤ ‖φ α u - φ α v‖ := B.norm_embed_le h.le _
      _ ≤ M * ‖u - v‖ := hlip α u v
      _ ≤ ((b - a) ^ (1 / q) * M / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

end GeneralizedLipschitz

/-! ### 4. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

private noncomputable def expWeightSeq (δ : ℝ) (hδ : 0 ≤ δ) : ℓ^∞(ℕ, ℝ) :=
  ⟨fun n ↦ Real.exp (-δ * (n : ℝ)), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩⟩

private lemma expWeightSeq_zero : expWeightSeq 0 le_rfl = 1 := by ext n; simp [expWeightSeq]

private lemma expWeightSeq_add {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    expWeightSeq (δ₂ + δ₁) (add_nonneg h₂ h₁) = expWeightSeq δ₂ h₂ * expWeightSeq δ₁ h₁ := by
  ext n
  change Real.exp (-(δ₂ + δ₁) * (n : ℝ)) = Real.exp (-δ₂ * (n : ℝ)) * Real.exp (-δ₁ * (n : ℝ))
  rw [← Real.exp_add]; congr 1; ring

private lemma norm_expWeightSeq_le_one {δ : ℝ} (hδ : 0 ≤ δ) : ‖expWeightSeq δ hδ‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  simp only [expWeightSeq, lp.coe_mk, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma diagonalCLM_expWeightSeq_injective {δ : ℝ} (hδ : 0 ≤ δ) :
    Function.Injective (lp.diagonalCLM (p := 2) (expWeightSeq δ hδ)) := fun u v huv ↦ by
  ext n
  have h := congrArg (fun w : ℓ^2(ℕ, ℝ) ↦ w n) huv
  simp only [lp.diagonalCLM_apply, expWeightSeq] at h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h

private noncomputable def expWeightedHilbertScale : HilbertScale 0 1 where
  space _ := ℓ^2(ℕ, ℝ)
  normedAddCommGroup _ := inferInstance
  innerProductSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed {α β} h := lp.diagonalCLM (expWeightSeq ((β : ℝ) - (α : ℝ)) (sub_nonneg.mpr h))
  embed_refl α := by
    simp_rw [sub_self (α : ℝ)]; rw [expWeightSeq_zero, lp.diagonalCLM_one]
  embed_comp {α β γ} h₁ h₂ := by
    have hsplit : (γ : ℝ) - (α : ℝ) = ((γ : ℝ) - (β : ℝ)) + ((β : ℝ) - (α : ℝ)) := by ring
    have heq : expWeightSeq ((γ : ℝ) - (α : ℝ)) (sub_nonneg.mpr (h₁.trans h₂)) =
        expWeightSeq ((γ : ℝ) - (β : ℝ)) (sub_nonneg.mpr h₂) *
          expWeightSeq ((β : ℝ) - (α : ℝ)) (sub_nonneg.mpr h₁) := by
      simp_rw [hsplit]; exact expWeightSeq_add (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    rw [← lp.diagonalCLM_mul, ← heq]
  embed_injective h := diagonalCLM_expWeightSeq_injective (sub_nonneg.mpr h)
  norm_embed_le h u := by
    calc ‖lp.diagonalCLM (expWeightSeq _ (sub_nonneg.mpr h)) u‖
        ≤ ‖lp.diagonalCLM (p := 2) (expWeightSeq _ (sub_nonneg.mpr h))‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ = ‖expWeightSeq _ (sub_nonneg.mpr h)‖ * ‖u‖ := by rw [lp.norm_diagonalCLM]
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_expWeightSeq_le_one _) (norm_nonneg u)
      _ = ‖u‖ := one_mul _

private noncomputable def expTailVec (β : ℝ) (hβ : 0 < β) : ℓ^2(ℕ, ℝ) :=
  ⟨fun n ↦ Real.exp (-β * (n : ℝ)), by
    change Memℓp (fun n : ℕ ↦ Real.exp (-β * (n : ℝ))) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hr : ‖Real.exp (-2 * β)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_norm_lt_one hr).congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ←
        Real.exp_natCast_mul]
    congr 1; push_cast; ring⟩

private lemma norm_expTailVec_sq (β : ℝ) (hβ : 0 < β) :
    ‖expTailVec β hβ‖ ^ 2 = (1 - Real.exp (-2 * β))⁻¹ := by
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (expTailVec β hβ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
  rw [hlp]
  have hterm (n : ℕ) : (expTailVec β hβ n) ^ 2 = (Real.exp (-2 * β)) ^ n := by
    change (Real.exp (-β * (n : ℝ))) ^ 2 = (Real.exp (-2 * β)) ^ n
    rw [sq, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
  simp_rw [hterm]
  exact tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

private lemma sqrt_inv_two_mul_le_norm_expTailVec (β : ℝ) (hβ : 0 < β) :
    Real.sqrt (2 * β)⁻¹ ≤ ‖expTailVec β hβ‖ := by
  have hsq : (2 * β)⁻¹ ≤ ‖expTailVec β hβ‖ ^ 2 := by
    rw [norm_expTailVec_sq β hβ]
    have h1 : 1 - Real.exp (-2 * β) ≤ 2 * β := by linarith [Real.add_one_le_exp (-2 * β)]
    have hpos : 0 < 1 - Real.exp (-2 * β) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact (inv_le_inv₀ (by positivity) hpos).mpr h1
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma rpow_contra_witness (K : ℝ) :
    ∃ β ∈ Set.Icc (0 : ℝ) 1, 0 < β ∧ K / β ^ (1 / 3 : ℝ) < Real.sqrt (2 * β)⁻¹ := by
  let M : ℝ := max K 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let t : ℝ := 1 / (4 * M)
  have htpos : 0 < t := by positivity
  have htle : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith [le_max_right K 1]
  let β : ℝ := t ^ 6
  have hβpos : 0 < β := pow_pos htpos 6
  refine ⟨β, ⟨hβpos.le, pow_le_one₀ htpos.le htle⟩, hβpos, ?_⟩
  have hrpow : β ^ (1 / 3 : ℝ) = t ^ 2 := by
    dsimp only [β]; rw [← Real.rpow_natCast t 6, ← Real.rpow_mul htpos.le]; norm_num
  have hsqrt : Real.sqrt (2 * β)⁻¹ = (Real.sqrt 2 * t ^ 3)⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_mul (by positivity)]
    congr 1; dsimp only [β]
    rw [show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg htpos.le 3)]
  rw [hrpow, hsqrt, inv_eq_one_div, lt_div_iff₀ (by positivity)]
  have hsimp : K / t ^ 2 * (Real.sqrt 2 * t ^ 3) = K * Real.sqrt 2 * t := by
    field_simp [htpos.ne']
  rw [hsimp]
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1 : K * (Real.sqrt 2 * t) ≤ M * (Real.sqrt 2 * t) :=
    mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)
  have h2 : M * Real.sqrt 2 * t < M * 2 * t := by nlinarith [mul_pos hMpos htpos]
  have h3 : M * 2 * t = 1 / 2 := by dsimp only [t]; field_simp [hMpos.ne']; ring
  linarith

private noncomputable def uliftBanachScale.{u} {a b : ℝ} (B : BanachScale.{0} a b) :
    BanachScale.{u} a b where
  space α := ULift.{u, 0} (B.space α)
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed h :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ULift.up (B.embed h x.down)
        map_add' := fun x y ↦ congrArg ULift.up ((B.embed h).map_add x.down y.down)
        map_smul' := fun c x ↦ congrArg ULift.up ((B.embed h).map_smul c x.down) }
      1 fun x ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, ULift.norm_up]
        exact (B.norm_embed_le h x.down).trans (by rw [ULift.norm_down])
  embed_refl α := ContinuousLinearMap.ext fun x ↦ by
    change ULift.up (B.embed le_rfl x.down) = x
    rw [B.embed_refl α, ContinuousLinearMap.id_apply]
  embed_comp {α β γ} h₁ h₂ := ContinuousLinearMap.ext fun x ↦ by
    change ULift.up (B.embed h₂ (B.embed h₁ x.down)) = ULift.up (B.embed (h₁.trans h₂) x.down)
    rw [← ContinuousLinearMap.comp_apply, B.embed_comp h₁ h₂]
  embed_injective h x y huv := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    exact congrArg ULift.up (B.embed_injective h (congrArg ULift.down huv))
  norm_embed_le h u := by
    change ‖ULift.up.{u, 0} (B.embed h u.down)‖ ≤ ‖u‖
    rw [ULift.norm_up, ← ULift.norm_down u]
    exact B.norm_embed_le h u.down

private lemma uliftBanachScale_isScaleCompatible.{u} {a b : ℝ} {B : BanachScale.{0} a b}
    {f : ∀ {α β : Set.Icc a b}, α < β → B.space α → B.space β}
    (hf : IsScaleCompatible B B f) :
    IsScaleCompatible (uliftBanachScale.{u} B) (uliftBanachScale.{u} B)
      (fun {_ _} h x ↦ ULift.up.{u, 0} (f h x.down)) := by
  intro α α' β β' hα hβ h₁ h₂ x
  change ULift.up.{u, 0} (B.embed hβ (f h₁ x.down)) = ULift.up.{u, 0} (f h₂ (B.embed hα x.down))
  rw [hf hα hβ h₁ h₂ x.down]

private lemma uliftBanachScale_hasGLC.{u} {a b q L : ℝ} {B : BanachScale.{0} a b}
    {f : ∀ {α β : Set.Icc a b}, α < β → B.space α → B.space β}
    (hf : HasGeneralizedLipschitzConst B B q L f) :
    HasGeneralizedLipschitzConst (uliftBanachScale.{u} B) (uliftBanachScale.{u} B) q L
      (fun {_ _} h x ↦ ULift.up.{u, 0} (f h x.down)) := by
  refine ⟨hf.q_pos, hf.L_pos, uliftBanachScale_isScaleCompatible.{u} hf.isScaleCompatible, ?_⟩
  intro α β h x y
  change ‖f h x.down - f h y.down‖ ≤ (L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖x.down - y.down‖
  exact hf.norm_sub_le h x.down y.down

/-- **Sharpness counterexample for the unguarded linear growth bound:** there exist a Banach
scale `B` on `[0, 1]` (realized as an exponentially weighted `ℓ²(ℕ, ℝ)` Hilbert scale) and a
scale-compatible constant map `f` in $\mathcal{GL}_3(\mathfrak{B}, \mathfrak{B})$ such that for
every `K : ℝ` there exist `α < β` and `u` with
`(K / (β - α)^(1/3)) * (1 + ‖u‖) < ‖f h u‖`. -/
theorem exists_isGeneralizedLipschitz_not_linear_growth.{u} :
    ∃ (B : BanachScale.{u} 0 1)
      (f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β),
      IsGeneralizedLipschitz B B 3 f ∧
        ∀ K : ℝ, ∃ (α β : Set.Icc (0 : ℝ) 1) (h : α < β) (u : B.space α),
          (K / ((β : ℝ) - (α : ℝ)) ^ (1 / 3 : ℝ)) * (1 + ‖u‖) < ‖f h u‖ := by
  let B₀ := expWeightedHilbertScale.toBanachScale
  let f₀ : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B₀.space α → B₀.space β :=
    fun {α β} h _ ↦ expTailVec (β : ℝ) (lt_of_le_of_lt α.property.1 h)
  have hf₀ : HasGeneralizedLipschitzConst B₀ B₀ 3 1 f₀ := by
    refine ⟨by norm_num, zero_lt_one, ?_, ?_⟩
    · intro α α' β β' _ hβ h₁ h₂ u
      change lp.diagonalCLM (expWeightSeq ((β' : ℝ) - (β : ℝ)) (sub_nonneg.mpr hβ))
        (expTailVec (β : ℝ) (lt_of_le_of_lt α.property.1 h₁)) =
        expTailVec (β' : ℝ) (lt_of_le_of_lt α'.property.1 h₂)
      apply lp.ext; ext n
      change lp.diagonalCLM (p := 2) (expWeightSeq ((β' : ℝ) - (β : ℝ)) (sub_nonneg.mpr hβ))
        (expTailVec (β : ℝ) (lt_of_le_of_lt α.property.1 h₁)) n =
        expTailVec (β' : ℝ) (lt_of_le_of_lt α'.property.1 h₂) n
      rw [lp.diagonalCLM_apply]
      change Real.exp (-((β' : ℝ) - (β : ℝ)) * (n : ℝ)) * Real.exp (-(β : ℝ) * (n : ℝ)) =
        Real.exp (-(β' : ℝ) * (n : ℝ))
      rw [← Real.exp_add]; congr 1; ring
    · intro α β h u v
      have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
      rw [show f₀ h u - f₀ h v = 0 from sub_self _, norm_zero]
      exact mul_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hβα.le _)) (norm_nonneg _)
  let B : BanachScale.{u} 0 1 := uliftBanachScale.{u} B₀
  let f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β :=
    fun h x ↦ ULift.up.{u, 0} (f₀ h x.down)
  refine ⟨B, f, ⟨1, uliftBanachScale_hasGLC.{u} hf₀⟩, ?_⟩
  intro K
  obtain ⟨β, hβmem, hβpos, hlt⟩ := rpow_contra_witness K
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let β₀ : Set.Icc (0 : ℝ) 1 := ⟨β, hβmem⟩
  refine ⟨α₀, β₀, hβpos, (0 : B.space α₀), ?_⟩
  change (K / ((β₀ : ℝ) - (α₀ : ℝ)) ^ (1 / 3 : ℝ)) * (1 + ‖(0 : B.space α₀)‖) <
    ‖ULift.up.{u, 0} (f₀ hβpos (0 : B₀.space α₀))‖
  rw [show (β₀ : ℝ) - (α₀ : ℝ) = β from sub_zero β, norm_zero, add_zero, mul_one, ULift.norm_up]
  exact hlt.trans_le (sqrt_inv_two_mul_le_norm_expTailVec β hβpos)

private lemma norm_euclideanSingle_zero_one :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:** there exists a nonconstant
map `f` on the constant `EuclideanSpace ℝ (Fin 2)` scale over `[0, 1]` satisfying
`HasGeneralizedLipschitzConst B B 3 (1 / 2) f` and the linear growth bound. -/
theorem exists_isGeneralizedLipschitz_euclidean.{u} :
    ∃ (B : BanachScale.{u} 0 1)
      (f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β),
      HasGeneralizedLipschitzConst B B 3 (1 / 2) f ∧
        (∃ (α β : Set.Icc (0 : ℝ) 1) (h : α < β) (u v : B.space α), f h u ≠ f h v) ∧
        ∃ K > 0, ∀ {α β : Set.Icc (0 : ℝ) 1} (h : α < β) (u : B.space α),
          ‖f h u‖ ≤ (K / ((β : ℝ) - (α : ℝ)) ^ (1 / 3 : ℝ)) * (1 + ‖u‖) := by
  let B₀ := BanachScale.const 0 1 (EuclideanSpace ℝ (Fin 2))
  let f₀ : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ u ↦ (1 / 2 : ℝ) • u + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hgl₀ : HasGeneralizedLipschitzConst B₀ B₀ 3 (1 / 2) f₀ := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ _ _ ↦ rfl, fun {α β} h u v ↦ ?_⟩
    have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
    have hpow_le : ((β : ℝ) - (α : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hβα_pos.le (by linarith [α.property.1, β.property.2]) (by norm_num)
    have hpow_pos : 0 < ((β : ℝ) - (α : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hβα_pos _
    let u' : EuclideanSpace ℝ (Fin 2) := u
    let v' : EuclideanSpace ℝ (Fin 2) := v
    have heq : f₀ h u - f₀ h v = (1 / 2 : ℝ) • (u' - v') := by
      change ((1 / 2 : ℝ) • u' + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
          ((1 / 2 : ℝ) • v' + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        (1 / 2 : ℝ) • (u' - v')
      rw [add_sub_add_right_eq_sub, ← smul_sub]
    change ‖f₀ h u - f₀ h v‖ ≤ ((1 / 2 : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (1 / 3 : ℝ)) * ‖u' - v'‖
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_right (le_div_self (by norm_num) hpow_pos hpow_le) (norm_nonneg _)
  let B : BanachScale.{u} 0 1 := uliftBanachScale.{u} B₀
  let f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β :=
    fun h x ↦ ULift.up.{u, 0} (f₀ h x.down)
  have hgl : HasGeneralizedLipschitzConst B B 3 (1 / 2) f := uliftBanachScale_hasGLC.{u} hgl₀
  have hne : ∃ (α β : Set.Icc (0 : ℝ) 1) (h : α < β) (u v : B.space α), f h u ≠ f h v := by
    let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let β₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    refine ⟨α₀, β₁, zero_lt_one, ULift.up.{u, 0} e₀, (0 : B.space α₀), fun heq ↦ ?_⟩
    have hdown := congrArg ULift.down heq
    have hdiff : (1 / 2 : ℝ) • e₀ = 0 := by
      have hdown' : (1 / 2 : ℝ) • e₀ + e₀ =
          (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + e₀ := hdown
      rw [smul_zero] at hdown'
      exact add_right_cancel hdown'
    have hn := congrArg (‖·‖) hdiff
    rw [norm_smul, norm_euclideanSingle_zero_one, norm_zero, Real.norm_eq_abs] at hn
    norm_num at hn
  have hlg := hgl.linear_growth_of_uniform_zero_bound ⟨1, zero_le_one, fun _ ↦ by
    have hle : ‖(1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
      rw [smul_zero, zero_add]; exact norm_euclideanSingle_zero_one.le
    exact hle⟩
  exact ⟨B, f, hgl, hne, hlg⟩

/-- **Negative witness on `EuclideanSpace ℝ (Fin 2)`:** there exists a scale-compatible map on
the constant `EuclideanSpace ℝ (Fin 2)` scale (namely `u ↦ ‖u‖^2 • e₀`) that fails
`IsGeneralizedLipschitz` for every `q : ℝ`. -/
theorem exists_not_isGeneralizedLipschitz_euclidean.{u} (q : ℝ) :
    ∃ (B : BanachScale.{u} 0 1)
      (f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β),
      IsScaleCompatible B B f ∧ ¬ IsGeneralizedLipschitz B B q f := by
  let B₀ := BanachScale.const 0 1 (EuclideanSpace ℝ (Fin 2))
  let f₀ : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B₀.space α → B₀.space β :=
    fun _ u ↦ (‖u‖ ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let B : BanachScale.{u} 0 1 := uliftBanachScale.{u} B₀
  let f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β :=
    fun h x ↦ ULift.up.{u, 0} (f₀ h x.down)
  refine ⟨B, f, uliftBanachScale_isScaleCompatible.{u} (fun _ _ _ _ _ ↦ rfl), fun ⟨L, hL⟩ ↦ ?_⟩
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let β₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have h01 : α₀ < β₁ := zero_lt_one
  let R : ℝ := L + 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin 2) := R • e₀
  let u : B.space α₀ := ULift.up.{u, 0} u₀
  have hbound : ‖f h01 u - f h01 (0 : B.space α₀)‖ ≤
      (L / ((β₁ : ℝ) - (α₀ : ℝ)) ^ (1 / q)) * ‖u - (0 : B.space α₀)‖ :=
    hL.norm_sub_le h01 u 0
  have hsub_u₀ : ‖u₀‖ = R := by
    dsimp only [u₀]
    rw [norm_smul, norm_euclideanSingle_zero_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [hL.L_pos])]
  have hsub_u : ‖u‖ = R := by change ‖ULift.up.{u, 0} u₀‖ = R; rw [ULift.norm_up, hsub_u₀]
  have hf0 : f h01 (0 : B.space α₀) = 0 := by
    have hd : (f h01 (0 : B.space α₀)).down = (0 : EuclideanSpace ℝ (Fin 2)) := by
      change (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) • e₀ = 0
      rw [norm_zero, zero_pow two_ne_zero, zero_smul]
    exact congrArg ULift.up.{u, 0} hd
  have hfu : ‖f h01 u‖ = R ^ 2 := by
    change ‖ULift.up.{u, 0} ((‖u₀‖ ^ 2) • e₀)‖ = R ^ 2
    rw [ULift.norm_up, hsub_u₀, norm_smul, norm_euclideanSingle_zero_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg R)]
  rw [hf0, sub_zero, hfu, show ‖u - (0 : B.space α₀)‖ = R by rw [sub_zero, hsub_u],
    show ((β₁ : ℝ) - (α₀ : ℝ)) ^ (1 / q) = 1 by rw [show (β₁ : ℝ) - (α₀ : ℝ) = 1 from sub_zero 1,
      Real.one_rpow],
    div_one] at hbound
  nlinarith [hL.L_pos]

end Witnesses

end NormedSpace
