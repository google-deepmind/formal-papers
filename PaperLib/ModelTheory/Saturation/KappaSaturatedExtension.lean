module

public import PaperLib.ModelTheory.Saturation.KappaOneStep

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Transfinite Elementary Chains and $\kappa$-Saturated Elementary Extensions

This module constructs $\kappa$-saturating transfinite elementary chains over arbitrary
well-ordered index sets via Zorn's lemma, proves colimit $\kappa$-saturation when the index
cofinality is at least $\max(\aleph_0, \kappa)$, and establishes the unconditional existence of
$\kappa$-saturated elementary extensions (including $\aleph_1$, $(\#M)^+$, and
$\max(\aleph_0, |L|)^+$ specializations) as well as $\kappa$-saturated models of satisfiable
first-order theories without any cardinality restriction on the language.

## Main declarations

- `FirstOrder.Language.TransfiniteKappaChain`,
  `FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`,
  `FirstOrder.Language.exists_transfiniteKappaChain`: transfinite $< \kappa$-type realizing
  elementary chains, the $\kappa$-saturating predicate, and existence over well-ordered index sets.
- `FirstOrder.Language.DirectLimit.exists_tuple_ofElementary_of_lt_cof`,
  `FirstOrder.Language.exists_isLambdaSaturated_of_transfiniteKappaChain`: cofinality tuple
  factorization and colimit $\kappa$-saturation for $\kappa$-saturating transfinite chains.
- `FirstOrder.Language.KappaSaturatedExtension`, `FirstOrder.Language.KappaSaturatedExtensionOf`,
  `FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated`: same-universe and
  general-universe $\kappa$-saturated elementary extensions (with specializations to $\aleph_1$,
  $(\#M)^+$, and $\max(\aleph_0, |L|)^+$).
- `FirstOrder.Language.Theory.IsSatisfiable.exists_model_isLambdaSaturated`,
  `FirstOrder.Language.Theory.IsSatisfiable.exists_model_isLambdaSaturated_aleph1`,
  `FirstOrder.Language.Theory.IsSatisfiable.exists_model_isLambdaSaturated_succ_card`: existence of
  $\kappa$-saturated, $\aleph_1$-saturated, and $\max(\aleph_0, |L|)^+$-saturated models of
  satisfiable first-order theories.

## References

* Manuel Bodirsky, Mario Kummer, Andreas Thom, *Spectrahedral Shadows and Completely Positive
  Maps on Real Closed Fields*, arXiv:2206.06312 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section TransfiniteElementaryChains

/- Explicit universes `u`, `v`, `w`, and `w₀` keep all chain stages, index orders, and direct
limits inside `Type (max u v w)` while also supporting general-universe carriers `M₀ : Type w₀`. -/
universe u v w w₀

open Cardinal FirstOrder Order Set

namespace FirstOrder.Language

/-- In a linearly ordered elementary direct limit, any tuple $x : \alpha \to \varinjlim G_i$ whose
index set satisfies $\#\alpha < \mathrm{cof}(\iota)$ factors through a single stage $G_i$. -/
theorem DirectLimit.exists_tuple_ofElementary_of_lt_cof {L : Language.{u, v}}
    {ι : Type (max u v w)} [LinearOrder ι] [Nonempty ι]
    (G : ι → Type (max u v w)) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    {α : Type (max u v w)} (hα : #α < Order.cof ι)
    (x : α → Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding)) :
    ∃ (i : ι) (y : α → G i), DirectLimit.ofElementary L ι G f i ∘ y = x := by
  let f' : ∀ i j, i ≤ j → G i ↪[L] G j := fun i j h ↦ (f i j h).toEmbedding
  have hrep : ∀ a : α, ∃ p : Σ i : ι, G i, DirectLimit.of L ι G f' p.1 p.2 = x a := fun a ↦ by
    obtain ⟨i, y, hy⟩ := DirectLimit.exists_of (L := L) (ι := ι) (G := G) (f := f') (x a)
    exact ⟨⟨i, y⟩, hy⟩
  let pick : α → Σ i : ι, G i := fun a ↦ Classical.choose (hrep a)
  have hpick : ∀ a : α, DirectLimit.of L ι G f' (pick a).1 (pick a).2 = x a :=
    fun a ↦ Classical.choose_spec (hrep a)
  have hnot_cof : ¬ IsCofinal (range fun a : α ↦ (pick a).1) := fun hcof ↦
    not_le_of_gt (Cardinal.mk_range_le.trans_lt hα) (Order.cof_le hcof)
  dsimp only [IsCofinal] at hnot_cof
  push Not at hnot_cof
  obtain ⟨i₀, hi₀⟩ := hnot_cof
  have hle : ∀ a : α, (pick a).1 ≤ i₀ := fun a ↦ (hi₀ _ (mem_range_self a)).le
  refine ⟨i₀, fun a ↦ f (pick a).1 i₀ (hle a) (pick a).2, funext fun a ↦ ?_⟩
  rw [Function.comp_apply, DirectLimit.ofElementary_f G f (hle a),
    DirectLimit.ofElementary_apply, hpick a]

variable {L : Language.{u, v}}

private def structureEquivOfEq {A B : Type (max u v w)} {sA : L.Structure A} {sB : L.Structure B}
    (hAB : A = B) (hs : HEq sA sB) : @Language.Equiv L A B sA sB := by
  subst hAB; cases hs; exact Language.Equiv.refl L A

private def transportElementaryEmbedding {A A' B B' : Type (max u v w)}
    {sA : L.Structure A} {sA' : L.Structure A'} {sB : L.Structure B} {sB' : L.Structure B'}
    (hA : A = A') (hsA : HEq sA sA') (hB : B = B') (hsB : HEq sB sB')
    (f : @ElementaryEmbedding L A B sA sB) : @ElementaryEmbedding L A' B' sA' sB' :=
  @ElementaryEmbedding.comp L A' A B' sA' sA sB'
    (@ElementaryEmbedding.comp L A B B' sA sB sB'
      (@Language.Equiv.toElementaryEmbedding L B B' sB sB' (structureEquivOfEq hB hsB)) f)
    (@Language.Equiv.toElementaryEmbedding L A' A sA' sA
      (structureEquivOfEq hA.symm hsA.symm))

private lemma heq_transportElementaryEmbedding {A A' B B' : Type (max u v w)}
    {sA : L.Structure A} {sA' : L.Structure A'} {sB : L.Structure B} {sB' : L.Structure B'}
    (hA : A = A') (hsA : HEq sA sA') (hB : B = B') (hsB : HEq sB sB')
    (f : @ElementaryEmbedding L A B sA sB) :
    HEq (transportElementaryEmbedding hA hsA hB hsB f) f := by
  subst hA; subst hB; cases hsA; cases hsB; exact heq_of_eq (by ext x; rfl)

private lemma comp_eq_of_heq {A₁ A₂ B₁ B₂ C₁ C₂ : Type (max u v w)}
    {sA₁ : L.Structure A₁} {sA₂ : L.Structure A₂}
    {sB₁ : L.Structure B₁} {sB₂ : L.Structure B₂}
    {sC₁ : L.Structure C₁} {sC₂ : L.Structure C₂}
    {f₁ : @ElementaryEmbedding L A₁ B₁ sA₁ sB₁} {f₂ : @ElementaryEmbedding L A₂ B₂ sA₂ sB₂}
    {g₁ : @ElementaryEmbedding L B₁ C₁ sB₁ sC₁} {g₂ : @ElementaryEmbedding L B₂ C₂ sB₂ sC₂}
    {k₁ : @ElementaryEmbedding L A₁ C₁ sA₁ sC₁} {k₂ : @ElementaryEmbedding L A₂ C₂ sA₂ sC₂}
    (hA : A₁ = A₂) (hsA : HEq sA₁ sA₂) (hB : B₁ = B₂) (hsB : HEq sB₁ sB₂)
    (hC : C₁ = C₂) (hsC : HEq sC₁ sC₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hk : HEq k₁ k₂)
    (h : (@ElementaryEmbedding.comp L A₁ B₁ C₁ sA₁ sB₁ sC₁ g₁ f₁) = k₁) :
    (@ElementaryEmbedding.comp L A₂ B₂ C₂ sA₂ sB₂ sC₂ g₂ f₂) = k₂ := by
  subst hA; subst hB; subst hC; cases hsA; cases hsB; cases hsC; cases hf; cases hg; cases hk
  exact h

private lemma realize_directed_of_heq {I : Type (max u v w)}
    {A₁ A₂ B₁ B₂ : Type (max u v w)} {sA₁ : L.Structure A₁} {sA₂ : L.Structure A₂}
    {sB₁ : L.Structure B₁} {sB₂ : L.Structure B₂}
    {f₁ : @ElementaryEmbedding L A₁ B₁ sA₁ sB₁} {f₂ : @ElementaryEmbedding L A₂ B₂ sA₂ sB₂}
    {p : Set (L.Formula (I ⊕ Unit))}
    (hA : A₁ = A₂) (hsA : HEq sA₁ sA₂) (hB : B₁ = B₂) (hsB : HEq sB₁ sB₂) (hf : HEq f₁ f₂)
    (hr : ∀ (a' : I → A₁), @IsDirectedOneType L A₁ sA₁ I a' p →
      ∃ d : B₁, ∀ φ ∈ p, @Formula.Realize L B₁ sB₁ _ φ (Sum.elim (f₁ ∘ a') (fun _ : Unit ↦ d)))
    (a : I → A₂) (hp : @IsDirectedOneType L A₂ sA₂ I a p) :
    ∃ d : B₂, ∀ φ ∈ p, @Formula.Realize L B₂ sB₂ _ φ (Sum.elim (f₂ ∘ a) (fun _ : Unit ↦ d)) := by
  subst hA; subst hB; cases hsA; cases hsB; cases hf; exact hr a hp

variable (L) in
/-- Data of a transfinite elementary chain over a linearly ordered index type $J$ starting from an
$L$-structure $M$. -/
structure TransfiniteKappaChain (M : Type (max u v w)) [L.Structure M]
    (J : Type*) [LinearOrder J] where
  /-- Stage carrier family $G_j$ in universe $\max(u, v, w)$. -/
  G : J → Type (max u v w)
  /-- First-order $L$-structure on each stage carrier $G_j$. -/
  struc : ∀ j, L.Structure (G j)
  /-- Base elementary embedding $M \hookrightarrow_e G_j$ at each stage $j$. -/
  fromBase : ∀ j, @ElementaryEmbedding L M (G j) _ (struc j)
  /-- Transition elementary embedding $G_i \hookrightarrow_e G_j$ for $i \le j$. -/
  emb : ∀ i j, i ≤ j → @ElementaryEmbedding L (G i) (G j) (struc i) (struc j)

namespace TransfiniteKappaChain

/-- A `FirstOrder.Language.TransfiniteKappaChain` $C$ is *$\kappa$-saturating*
(`FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`) if its transition embeddings are
reflexive and functorial, commute with the base embeddings from $M$, and realize every
$< \kappa$-parameter directed $1$-type over $G_i$ inside $G_j$ whenever $i < j$. -/
def IsKappaSaturating {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    (C : L.TransfiniteKappaChain M J) (κ : Cardinal.{max u v w}) : Prop :=
  (∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl L (C.G i) (C.struc i)) ∧
  (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
    (@ElementaryEmbedding.comp L (C.G i) (C.G j) (C.G k) (C.struc i) (C.struc j) (C.struc k)
      (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
  (∀ {i j : J} (hij : i ≤ j),
    (@ElementaryEmbedding.comp L M (C.G i) (C.G j) _ (C.struc i) (C.struc j)
      (C.emb i j hij) (C.fromBase i)) = C.fromBase j) ∧
  (∀ {i j : J} (hlt : i < j) ⦃I : Type (max u v w)⦄, #I < κ →
    ∀ (a : I → C.G i) (p : Set (L.Formula (I ⊕ Unit))),
      @IsDirectedOneType L (C.G i) (C.struc i) I a p →
      ∃ c : C.G j, ∀ φ ∈ p,
        @Formula.Realize L (C.G j) (C.struc j) _ φ
          (Sum.elim (C.emb i j hlt.le ∘ a) (fun _ : Unit ↦ c)))

/-- Definitional equality for `FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`. -/
lemma isKappaSaturating_def {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    (C : L.TransfiniteKappaChain M J) (κ : Cardinal.{max u v w}) :
    C.IsKappaSaturating κ =
      ((∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl L (C.G i) (C.struc i)) ∧
      (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
        (@ElementaryEmbedding.comp L _ _ _ (C.struc i) (C.struc j) (C.struc k)
          (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
      (∀ {i j : J} (hij : i ≤ j),
        (@ElementaryEmbedding.comp L M _ _ _ (C.struc i) (C.struc j)
          (C.emb i j hij) (C.fromBase i)) = C.fromBase j) ∧
      (∀ {i j : J} (hlt : i < j) ⦃I : Type (max u v w)⦄, #I < κ →
        ∀ (a : I → C.G i) (p : Set (L.Formula (I ⊕ Unit))),
          @IsDirectedOneType L _ (C.struc i) I a p → ∃ c : C.G j, ∀ φ ∈ p,
            @Formula.Realize L _ (C.struc j) _ φ
              (Sum.elim (C.emb i j hlt.le ∘ a) (fun _ : Unit ↦ c)))) := rfl

/-- Unfolding characterization of `FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`. -/
@[grind =]
theorem isKappaSaturating_iff {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} :
    C.IsKappaSaturating κ ↔
      (∀ i : J, C.emb i i le_rfl = @ElementaryEmbedding.refl L (C.G i) (C.struc i)) ∧
      (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
        (@ElementaryEmbedding.comp L (C.G i) (C.G j) (C.G k) (C.struc i) (C.struc j) (C.struc k)
          (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
      (∀ {i j : J} (hij : i ≤ j),
        (@ElementaryEmbedding.comp L M (C.G i) (C.G j) _ (C.struc i) (C.struc j)
          (C.emb i j hij) (C.fromBase i)) = C.fromBase j) ∧
      (∀ {i j : J} (hlt : i < j) ⦃I : Type (max u v w)⦄, #I < κ →
        ∀ (a : I → C.G i) (p : Set (L.Formula (I ⊕ Unit))),
          @IsDirectedOneType L (C.G i) (C.struc i) I a p →
          ∃ c : C.G j, ∀ φ ∈ p,
            @Formula.Realize L (C.G j) (C.struc j) _ φ
              (Sum.elim (C.emb i j hlt.le ∘ a) (fun _ : Unit ↦ c))) :=
  Iff.rfl

/-- Reflexivity $e_{i, i} = \mathrm{id}_{G_i}$ in a $\kappa$-saturating
`FirstOrder.Language.TransfiniteKappaChain`. -/
theorem IsKappaSaturating.emb_self {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ) (i : J) :
    C.emb i i le_rfl = @ElementaryEmbedding.refl L (C.G i) (C.struc i) :=
  hC.1 i

/-- Functoriality $e_{j, k} \circ e_{i, j} = e_{i, k}$ for $i \le j \le k$ in a
$\kappa$-saturating `FirstOrder.Language.TransfiniteKappaChain`. -/
theorem IsKappaSaturating.emb_comp {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ)
    {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) :
    (@ElementaryEmbedding.comp L (C.G i) (C.G j) (C.G k) (C.struc i) (C.struc j) (C.struc k)
      (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk) :=
  hC.2.1 hij hjk

/-- Base compatibility $e_{i, j} \circ f_i = f_j$ for $i \le j$ in a $\kappa$-saturating
`FirstOrder.Language.TransfiniteKappaChain`. -/
theorem IsKappaSaturating.emb_fromBase {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ)
    {i j : J} (hij : i ≤ j) :
    (@ElementaryEmbedding.comp L M (C.G i) (C.G j) _ (C.struc i) (C.struc j)
      (C.emb i j hij) (C.fromBase i)) = C.fromBase j :=
  hC.2.2.1 hij

/-- Strict-step $< \kappa$-parameter directed $1$-type realization between $i < j$ in a
$\kappa$-saturating `FirstOrder.Language.TransfiniteKappaChain`. -/
theorem IsKappaSaturating.realizes {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ)
    {i j : J} (hlt : i < j) ⦃I : Type (max u v w)⦄ (hI : #I < κ)
    (a : I → C.G i) (p : Set (L.Formula (I ⊕ Unit)))
    (hp : @IsDirectedOneType L (C.G i) (C.struc i) I a p) :
    ∃ c : C.G j, ∀ φ ∈ p,
      @Formula.Realize L (C.G j) (C.struc j) _ φ
        (Sum.elim (C.emb i j hlt.le ∘ a) (fun _ : Unit ↦ c)) :=
  hC.2.2.2 hlt hI a p hp

/-- Reindexing a `FirstOrder.Language.TransfiniteKappaChain` along an order isomorphism. -/
def comapOrderIso {M : Type (max u v w)} [L.Structure M]
    {J J' : Type*} [LinearOrder J] [LinearOrder J']
    (C : L.TransfiniteKappaChain M J) (e : J' ≃o J) : L.TransfiniteKappaChain M J' where
  G j := C.G (e j)
  struc j := C.struc (e j)
  fromBase j := C.fromBase (e j)
  emb i j hij := C.emb (e i) (e j) (e.monotone hij)

/-- Stage carrier evaluation of `FirstOrder.Language.TransfiniteKappaChain.comapOrderIso`. -/
@[simp, grind =]
lemma comapOrderIso_G {M : Type (max u v w)} [L.Structure M]
    {J J' : Type*} [LinearOrder J] [LinearOrder J']
    (C : L.TransfiniteKappaChain M J) (e : J' ≃o J) (j : J') :
    (C.comapOrderIso e).G j = C.G (e j) :=
  rfl

/-- Reindexing along an order isomorphism preserves
`FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`. -/
theorem IsKappaSaturating.comapOrderIso {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J J' : Type*} [LinearOrder J] [LinearOrder J']
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ) (e : J' ≃o J) :
    (C.comapOrderIso e).IsKappaSaturating κ :=
  ⟨fun i ↦ hC.emb_self (e i),
   fun hij hjk ↦ hC.emb_comp (e.monotone hij) (e.monotone hjk),
   fun hij ↦ hC.emb_fromBase (e.monotone hij),
   fun hlt _ hI a p hp ↦ hC.realizes (e.strictMono hlt) hI a p hp⟩

/-- Every $\kappa$-saturating `FirstOrder.Language.TransfiniteKappaChain` forms a
`DirectedSystem`. -/
theorem IsKappaSaturating.directedSystem {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {J : Type*} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ) :
    @DirectedSystem J _ C.G
      (fun i j h ↦ ⇑(@ElementaryEmbedding.toEmbedding L (C.G i) (C.G j)
        (C.struc i) (C.struc j) (C.emb i j h))) := by
  let _ : ∀ j, L.Structure (C.G j) := C.struc
  refine ⟨fun i x ↦ ?_, fun k j i hij hjk x ↦ ?_⟩
  · simp only [ElementaryEmbedding.coe_toEmbedding, hC.emb_self i, ElementaryEmbedding.refl_apply]
  · simp only [ElementaryEmbedding.coe_toEmbedding, ← ElementaryEmbedding.comp_apply,
      hC.emb_comp hij hjk]

/-- Auxiliary constructor extending a `FirstOrder.Language.TransfiniteKappaChain` on $J$ to
`WithTop` of $J$ by adjoining a specified top stage and elementary embeddings into it. -/
def snocTopAux {M : Type (max u v w)} [L.Structure M]
    {J : Type (max u v w)} [LinearOrder J] (C : L.TransfiniteKappaChain M J)
    (Top : Type (max u v w)) (sTop : L.Structure Top)
    (bTop : @ElementaryEmbedding L M Top _ sTop)
    (iTop : ∀ x : J, @ElementaryEmbedding L (C.G x) Top (C.struc x) sTop) :
    L.TransfiniteKappaChain M (WithTop J) where
  G u := match u with | none => Top | some x => C.G x
  struc u := match u with | none => sTop | some x => C.struc x
  fromBase u := match u with | none => bTop | some x => C.fromBase x
  emb u v huv := match u, v, huv with
    | some x, some y, hxy => C.emb x y (WithTop.coe_le_coe.mp hxy)
    | some x, none, _ => iTop x
    | none, none, _ => @ElementaryEmbedding.refl L Top sTop
    | none, some y, h => False.elim (WithTop.not_top_le_coe y h)

/-- Adjoining a top stage to a $\kappa$-saturating `FirstOrder.Language.TransfiniteKappaChain` on
$J$ via `FirstOrder.Language.KappaOneStepExtension` of the direct limit over $J$ when $J$ is
nonempty, and $M$ otherwise. -/
noncomputable def snocTop (κ : Cardinal.{max u v w})
    {M : Type (max u v w)} [L.Structure M] {J : Type (max u v w)} [LinearOrder J]
    (C : L.TransfiniteKappaChain M J) (hC : C.IsKappaSaturating κ) :
    L.TransfiniteKappaChain M (WithTop J) := by
  classical
  by_cases hne : Nonempty J
  · let _ : ∀ j : J, L.Structure (C.G j) := C.struc
    have _ : DirectedSystem C.G (fun x y h ↦ (C.emb x y h).toEmbedding) := hC.directedSystem
    let Lim : Type (max u v w) :=
      Language.DirectLimit C.G (fun x y h ↦ (C.emb x y h).toEmbedding)
    let Top : Type (max u v w) := L.KappaOneStepExtension κ Lim
    let eStep : Lim ↪ₑ[L] Top := L.kappaOneStepEmbedding κ Lim
    let x₀ : J := Classical.arbitrary J
    let intoTop : ∀ x : J, C.G x ↪ₑ[L] Top := fun x ↦
      eStep.comp (DirectLimit.ofElementary L J C.G C.emb x)
    exact C.snocTopAux Top inferInstance ((intoTop x₀).comp (C.fromBase x₀)) intoTop
  · exact C.snocTopAux M inferInstance (ElementaryEmbedding.refl L M)
      (fun x ↦ False.elim (hne ⟨x⟩))

/-- `FirstOrder.Language.TransfiniteKappaChain.snocTop` preserves
`FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`. -/
theorem IsKappaSaturating.snocTop (κ : Cardinal.{max u v w})
    {M : Type (max u v w)} [L.Structure M] {J : Type (max u v w)} [LinearOrder J]
    {C : L.TransfiniteKappaChain M J} (hC : C.IsKappaSaturating κ) :
    (C.snocTop κ hC).IsKappaSaturating κ := by
  classical
  dsimp only [TransfiniteKappaChain.snocTop, TransfiniteKappaChain.snocTopAux]
  split_ifs with hne
  · let _ : ∀ j : J, L.Structure (C.G j) := C.struc
    have _ : DirectedSystem C.G (fun x y h ↦ (C.emb x y h).toEmbedding) := hC.directedSystem
    let Lim : Type (max u v w) :=
      Language.DirectLimit C.G (fun x y h ↦ (C.emb x y h).toEmbedding)
    let eStep : Lim ↪ₑ[L] L.KappaOneStepExtension κ Lim := L.kappaOneStepEmbedding κ Lim
    have hinto : ∀ {x y : J} (hxy : x ≤ y),
        (eStep.comp (DirectLimit.ofElementary L J C.G C.emb y)).comp (C.emb x y hxy) =
          eStep.comp (DirectLimit.ofElementary L J C.G C.emb x) := by
      intro x y hxy; ext z
      rw [ElementaryEmbedding.comp_apply, ElementaryEmbedding.comp_apply,
        ElementaryEmbedding.comp_apply, DirectLimit.ofElementary_f C.G C.emb hxy z]
    refine
      ⟨fun u ↦ match u with | none => rfl | some x => hC.emb_self x,
       fun {i j k} hij hjk ↦ match i, j, k, hij, hjk with
         | some x, some y, some z, hij, hjk =>
           hC.emb_comp (WithTop.coe_le_coe.mp hij) (WithTop.coe_le_coe.mp hjk)
         | some x, some y, none, hij, _ => hinto (WithTop.coe_le_coe.mp hij)
         | some _, none, none, _, _ => by ext z; rfl
         | none, none, none, _, _ => by ext z; rfl
         | none, some y, _, hij, _ => False.elim (WithTop.not_top_le_coe y hij)
         | _, none, some z, _, hjk => False.elim (WithTop.not_top_le_coe z hjk),
       fun {i j} hij ↦ match i, j, hij with
         | some x, some y, hij => hC.emb_fromBase (WithTop.coe_le_coe.mp hij)
         | some x, none, _ => by
           let x₀ : J := Classical.arbitrary J
           rcases le_total x x₀ with hxx₀ | hx₀x
           · rw [← hC.emb_fromBase hxx₀, ← ElementaryEmbedding.comp_assoc, hinto hxx₀]
           · rw [← hC.emb_fromBase hx₀x, ← ElementaryEmbedding.comp_assoc, hinto hx₀x]
         | none, none, _ => by ext z; rfl
         | none, some y, hij => False.elim (WithTop.not_top_le_coe y hij),
       fun {i j} hlt I hI a p hp ↦ match i, j, hlt with
         | some x, some y, hlt => hC.realizes (WithTop.coe_lt_coe.mp hlt) hI a p hp
         | some x, none, _ =>
           let ι_x := DirectLimit.ofElementary L J C.G C.emb x
           L.exists_realize_kappaOneStepExtension_directed κ Lim hI (ι_x ∘ a) p
             ((ι_x.isDirectedOneType_comp_iff a p).mpr hp)
         | none, _, hlt => False.elim (not_top_lt hlt)⟩
  · refine
      ⟨fun u ↦ match u with | none => rfl | some x => False.elim (hne ⟨x⟩),
       fun {i j k} hij hjk ↦ match i, j, k, hij, hjk with
         | some x, _, _, _, _ => False.elim (hne ⟨x⟩)
         | none, some y, _, hij, _ => False.elim (WithTop.not_top_le_coe y hij)
         | none, none, some z, _, hjk => False.elim (WithTop.not_top_le_coe z hjk)
         | none, none, none, _, _ => by ext z; rfl,
       fun {i j} hij ↦ match i, j, hij with
         | some x, _, _ => False.elim (hne ⟨x⟩)
         | none, some y, hij => False.elim (WithTop.not_top_le_coe y hij)
         | none, none, _ => by ext z; rfl,
       fun {i j} hlt _ _ _ _ _ ↦ match i, j, hlt with
         | some x, _, _ => False.elim (hne ⟨x⟩)
         | none, _, hlt => False.elim (not_top_lt hlt)⟩

end TransfiniteKappaChain

/-- Order isomorphism between `Set.Iic` of $i_0$ and `WithTop` of `Set.Iio` of $i_0$ in any linear
order $\iota$. -/
noncomputable def iicOrderIsoWithTopIio {ι : Type*} [LinearOrder ι] (i₀ : ι) :
    ↥(Iic i₀) ≃o WithTop ↥(Iio i₀) where
  toFun x :=
    @dite (WithTop ↥(Iio i₀)) (x.val < i₀) (Classical.propDecidable _)
      (fun hx ↦ ((⟨x.val, hx⟩ : ↥(Iio i₀)) : WithTop ↥(Iio i₀))) (fun _ ↦ ⊤)
  invFun u := match u with | none => ⟨i₀, le_rfl⟩ | some x => ⟨x.val, x.property.le⟩
  left_inv x := by
    dsimp only; split_ifs with hx
    · rfl
    · ext; exact le_antisymm (le_of_not_gt hx) x.property
  right_inv u := match u with
    | none => by
      dsimp only; split_ifs with hx
      · exact False.elim (lt_irrefl i₀ hx)
      · rfl
    | some x => by
      dsimp only; split_ifs with hx
      · rfl
      · exact False.elim (hx x.property)
  map_rel_iff' {x y} := by
    dsimp only [_root_.Equiv.coe_fn_mk]
    split_ifs with hx hy hy
    · exact WithTop.coe_le_coe
    · exact ⟨fun _ ↦ hx.le.trans (le_of_not_gt hy), fun _ ↦ le_top⟩
    · exact ⟨fun h ↦ False.elim (WithTop.not_top_le_coe (Subtype.mk y.val hy) h),
        fun h ↦ False.elim (not_le_of_gt (hy.trans_le (le_of_not_gt hx)) h)⟩
    · have hxeq : x.val = i₀ := le_antisymm x.property (le_of_not_gt hx)
      have hyeq : y.val = i₀ := le_antisymm y.property (le_of_not_gt hy)
      exact ⟨fun _ ↦ Subtype.mk_le_mk.mpr (hxeq.trans hyeq.symm).le, fun _ ↦ le_rfl⟩

/-- Evaluation of `FirstOrder.Language.iicOrderIsoWithTopIio` on elements strictly below $i_0$. -/
@[simp, grind =]
theorem iicOrderIsoWithTopIio_of_lt {ι : Type*} [LinearOrder ι] (i₀ : ι) (x : ↥(Iio i₀)) :
    iicOrderIsoWithTopIio i₀ ⟨x.val, x.property.le⟩ = some x :=
  (iicOrderIsoWithTopIio i₀).apply_symm_apply (some x)

private abbrev PartialKappaChain (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] (ι : Type (max u v w)) [LinearOrder ι] :
    Type (max u v w + 1) :=
  Σ S : { S : Set ι // IsLowerSet S },
    { C : L.TransfiniteKappaChain M ↥S.val // C.IsKappaSaturating κ }

private def PartialKappaChain.Rel {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {ι : Type (max u v w)} [LinearOrder ι]
    (P Q : PartialKappaChain L κ M ι) : Prop :=
  ∃ hsub : P.1.val ⊆ Q.1.val,
    (∀ (i : ι) (hi : i ∈ P.1.val), P.2.val.G ⟨i, hi⟩ = Q.2.val.G ⟨i, hsub hi⟩) ∧
    (∀ (i : ι) (hi : i ∈ P.1.val), HEq (P.2.val.struc ⟨i, hi⟩) (Q.2.val.struc ⟨i, hsub hi⟩)) ∧
    (∀ (i : ι) (hi : i ∈ P.1.val),
      HEq (P.2.val.fromBase ⟨i, hi⟩) (Q.2.val.fromBase ⟨i, hsub hi⟩)) ∧
    (∀ (i j : ι) (hi : i ∈ P.1.val) (hj : j ∈ P.1.val) (hij : i ≤ j),
      HEq (P.2.val.emb ⟨i, hi⟩ ⟨j, hj⟩ hij) (Q.2.val.emb ⟨i, hsub hi⟩ ⟨j, hsub hj⟩ hij))

private lemma PartialKappaChain.rel_refl {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {ι : Type (max u v w)} [LinearOrder ι]
    (P : PartialKappaChain L κ M ι) : PartialKappaChain.Rel P P :=
  ⟨Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ HEq.rfl, fun _ _ ↦ HEq.rfl, fun _ _ _ _ _ ↦ HEq.rfl⟩

private lemma PartialKappaChain.rel_trans {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {ι : Type (max u v w)} [LinearOrder ι]
    {P Q R : PartialKappaChain L κ M ι}
    (hPQ : PartialKappaChain.Rel P Q) (hQR : PartialKappaChain.Rel Q R) :
    PartialKappaChain.Rel P R := by
  rcases hPQ with ⟨hsubPQ, hGPQ, hsPQ, hbPQ, hePQ⟩
  rcases hQR with ⟨hsubQR, hGQR, hsQR, hbQR, heQR⟩
  exact ⟨hsubPQ.trans hsubQR,
    fun i hi ↦ (hGPQ i hi).trans (hGQR i (hsubPQ hi)),
    fun i hi ↦ (hsPQ i hi).trans (hsQR i (hsubPQ hi)),
    fun i hi ↦ (hbPQ i hi).trans (hbQR i (hsubPQ hi)),
    fun i j hi hj hij ↦ (hePQ i j hi hj hij).trans (heQR i j (hsubPQ hi) (hsubPQ hj) hij)⟩

private lemma PartialKappaChain.exists_upper_bound_of_isChain {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {ι : Type (max u v w)} [LinearOrder ι]
    (c : Set (PartialKappaChain L κ M ι)) (hc : IsChain PartialKappaChain.Rel c) :
    ∃ ub : PartialKappaChain L κ M ι, ∀ P ∈ c, PartialKappaChain.Rel P ub := by
  classical
  have htot : ∀ {P Q : PartialKappaChain L κ M ι}, P ∈ c → Q ∈ c →
      PartialKappaChain.Rel P Q ∨ PartialKappaChain.Rel Q P := fun {P Q} hP hQ ↦
    if hPQ : P = Q then Or.inl (hPQ ▸ PartialKappaChain.rel_refl P) else hc hP hQ hPQ
  let S_ub : Set ι := ⋃ P ∈ c, P.1.val
  have hS_ub : IsLowerSet S_ub := fun i j hij hi ↦ by
    rcases mem_iUnion₂.mp hi with ⟨P, hPc, hiP⟩
    exact mem_iUnion₂.mpr ⟨P, hPc, P.1.property hij hiP⟩
  have hex : ∀ x : ↥S_ub, ∃ P : PartialKappaChain L κ M ι, P ∈ c ∧ x.val ∈ P.1.val := fun x ↦ by
    rcases mem_iUnion₂.mp x.property with ⟨P, hPc, hxP⟩
    exact ⟨P, hPc, hxP⟩
  let wit : ↥S_ub → PartialKappaChain L κ M ι := fun x ↦ Classical.choose (hex x)
  have hwit_c : ∀ x : ↥S_ub, wit x ∈ c := fun x ↦ (Classical.choose_spec (hex x)).1
  have hwit_mem : ∀ x : ↥S_ub, x.val ∈ (wit x).1.val := fun x ↦ (Classical.choose_spec (hex x)).2
  have hG_xy : ∀ (x y : ↥S_ub) (hxy : x ≤ y),
      (wit y).2.val.G ⟨x.val, (wit y).1.property hxy (hwit_mem y)⟩ =
        (wit x).2.val.G ⟨x.val, hwit_mem x⟩ := by
    intro x y hxy
    rcases htot (hwit_c y) (hwit_c x) with ⟨_, hG, -, -, -⟩ | ⟨_, hG, -, -, -⟩
    · exact hG x.val ((wit y).1.property hxy (hwit_mem y))
    · exact (hG x.val (hwit_mem x)).symm
  have hs_xy : ∀ (x y : ↥S_ub) (hxy : x ≤ y),
      HEq ((wit y).2.val.struc ⟨x.val, (wit y).1.property hxy (hwit_mem y)⟩)
        ((wit x).2.val.struc ⟨x.val, hwit_mem x⟩) := by
    intro x y hxy
    rcases htot (hwit_c y) (hwit_c x) with ⟨_, _, hs, -, -⟩ | ⟨_, _, hs, -, -⟩
    · exact hs x.val ((wit y).1.property hxy (hwit_mem y))
    · exact (hs x.val (hwit_mem x)).symm
  let C_ub : L.TransfiniteKappaChain M ↥S_ub :=
    { G := fun x ↦ (wit x).2.val.G ⟨x.val, hwit_mem x⟩
      struc := fun x ↦ (wit x).2.val.struc ⟨x.val, hwit_mem x⟩
      fromBase := fun x ↦ (wit x).2.val.fromBase ⟨x.val, hwit_mem x⟩
      emb := fun x y hxy ↦
        transportElementaryEmbedding (hG_xy x y hxy) (hs_xy x y hxy) rfl HEq.rfl
          ((wit y).2.val.emb ⟨x.val, (wit y).1.property hxy (hwit_mem y)⟩ ⟨y.val, hwit_mem y⟩ hxy) }
  have hagree : ∀ {P : PartialKappaChain L κ M ι}, P ∈ c → ∀ (x : ↥S_ub) (hxP : x.val ∈ P.1.val),
      P.2.val.G ⟨x.val, hxP⟩ = C_ub.G x ∧ HEq (P.2.val.struc ⟨x.val, hxP⟩) (C_ub.struc x) ∧
      HEq (P.2.val.fromBase ⟨x.val, hxP⟩) (C_ub.fromBase x) := by
    intro P hPc x hxP
    rcases htot hPc (hwit_c x) with ⟨_, hG, hs, hb, -⟩ | ⟨_, hG, hs, hb, -⟩
    · exact ⟨hG x.val hxP, hs x.val hxP, hb x.val hxP⟩
    · exact ⟨(hG x.val (hwit_mem x)).symm, (hs x.val (hwit_mem x)).symm,
        (hb x.val (hwit_mem x)).symm⟩
  have hemb_heq : ∀ {P : PartialKappaChain L κ M ι}, P ∈ c → ∀ (x y : ↥S_ub)
      (hxP : x.val ∈ P.1.val) (hyP : y.val ∈ P.1.val) (hxy : x ≤ y),
      HEq (P.2.val.emb ⟨x.val, hxP⟩ ⟨y.val, hyP⟩ hxy) (C_ub.emb x y hxy) := by
    intro P hPc x y hxP hyP hxy
    have htr : HEq (C_ub.emb x y hxy)
        ((wit y).2.val.emb ⟨x.val, (wit y).1.property hxy (hwit_mem y)⟩ ⟨y.val, hwit_mem y⟩ hxy) :=
      heq_transportElementaryEmbedding (hG_xy x y hxy) (hs_xy x y hxy) rfl HEq.rfl _
    rcases htot hPc (hwit_c y) with ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
    · exact (he x.val y.val hxP hyP hxy).trans htr.symm
    · exact (he x.val y.val ((wit y).1.property hxy (hwit_mem y))
        (hwit_mem y) hxy).symm.trans htr.symm
  have hsat_ub : C_ub.IsKappaSaturating κ :=
    ⟨fun x ↦
       (eq_of_heq (hemb_heq (hwit_c x) x x (hwit_mem x) (hwit_mem x) le_rfl)).symm.trans
         ((wit x).2.property.emb_self ⟨x.val, hwit_mem x⟩),
     fun {x y z} hxy hyz ↦ by
       let P := wit z; have hPc : P ∈ c := hwit_c z; have hzP : z.val ∈ P.1.val := hwit_mem z
       have hyP : y.val ∈ P.1.val := P.1.property hyz hzP; have hxP : x.val ∈ P.1.val :=
           P.1.property hxy hyP
       exact comp_eq_of_heq
         (hagree hPc x hxP).1 (hagree hPc x hxP).2.1
         (hagree hPc y hyP).1 (hagree hPc y hyP).2.1
         (hagree hPc z hzP).1 (hagree hPc z hzP).2.1
         (hemb_heq hPc x y hxP hyP hxy) (hemb_heq hPc y z hyP hzP hyz)
         (hemb_heq hPc x z hxP hzP (hxy.trans hyz)) (P.2.property.emb_comp hxy hyz),
     fun {x y} hxy ↦ by
       let P := wit y; have hPc : P ∈ c := hwit_c y; have hyP : y.val ∈ P.1.val := hwit_mem y
       have hxP : x.val ∈ P.1.val := P.1.property hxy hyP
       exact comp_eq_of_heq rfl HEq.rfl
         (hagree hPc x hxP).1 (hagree hPc x hxP).2.1
         (hagree hPc y hyP).1 (hagree hPc y hyP).2.1
         (hagree hPc x hxP).2.2 (hemb_heq hPc x y hxP hyP hxy)
         (hagree hPc y hyP).2.2 (P.2.property.emb_fromBase hxy),
     fun {x y} hlt I hI a p hp ↦ by
       let P := wit y; have hPc : P ∈ c := hwit_c y; have hyP : y.val ∈ P.1.val := hwit_mem y
       have hxP : x.val ∈ P.1.val := P.1.property hlt.le hyP
       exact realize_directed_of_heq
         (hagree hPc x hxP).1 (hagree hPc x hxP).2.1
         (hagree hPc y hyP).1 (hagree hPc y hyP).2.1
         (hemb_heq hPc x y hxP hyP hlt.le)
         (fun a' hp' ↦ P.2.property.realizes hlt hI a' p hp') a hp⟩
  refine ⟨⟨⟨S_ub, hS_ub⟩, ⟨C_ub, hsat_ub⟩⟩, fun P hPc ↦ ?_⟩
  have hsub : P.1.val ⊆ S_ub := fun i hi ↦ mem_iUnion₂.mpr ⟨P, hPc, hi⟩
  exact ⟨hsub,
    fun i hi ↦ (hagree hPc ⟨i, hsub hi⟩ hi).1,
    fun i hi ↦ (hagree hPc ⟨i, hsub hi⟩ hi).2.1,
    fun i hi ↦ (hagree hPc ⟨i, hsub hi⟩ hi).2.2,
    fun i j hi hj hij ↦ hemb_heq hPc ⟨i, hsub hi⟩ ⟨j, hsub hj⟩ hi hj hij⟩

private lemma PartialKappaChain.eq_univ_of_maximal {κ : Cardinal.{max u v w}}
    {M : Type (max u v w)} [L.Structure M] {ι : Type (max u v w)} [LinearOrder ι] [WellFoundedLT ι]
    {m : PartialKappaChain L κ M ι}
    (hm_max : ∀ a : PartialKappaChain L κ M ι, PartialKappaChain.Rel m a →
      PartialKappaChain.Rel a m) :
    m.1.val = Set.univ := by
  by_contra hne_univ
  have hcompl : (m.1.val)ᶜ.Nonempty := nonempty_compl.mpr hne_univ
  let i₀ : ι := (wellFounded_lt (α := ι)).min (m.1.val)ᶜ hcompl
  have hi₀_not : i₀ ∉ m.1.val := (wellFounded_lt (α := ι)).min_mem (m.1.val)ᶜ hcompl
  have hS_eq : m.1.val = Iio i₀ := by
    ext j; simp only [mem_Iio]
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · by_contra hle; exact hi₀_not (m.1.property (le_of_not_gt hle) hj)
    · by_contra hj_not
      exact (wellFounded_lt (α := ι)).not_lt_min (m.1.val)ᶜ hj_not hj
  let eIio : ↥(Iio i₀) ≃o ↥m.1.val := Set.orderIsoOfEq (Iio i₀) m.1.val hS_eq.symm
  let C₀ := m.2.val.comapOrderIso eIio
  have hC₀ := m.2.property.comapOrderIso eIio
  let m₀ : PartialKappaChain L κ M ι := ⟨⟨Iio i₀, IsLowerSet.Iio i₀⟩, ⟨C₀, hC₀⟩⟩
  have hcomap_agree : ∀ (a b a' b' : ↥m.1.val) (hab : a ≤ b) (hab' : a' ≤ b')
      (ha : a = a') (hb : b = b'),
      m.2.val.G a = m.2.val.G a' ∧ HEq (m.2.val.struc a) (m.2.val.struc a') ∧
      HEq (m.2.val.fromBase a) (m.2.val.fromBase a') ∧
      HEq (m.2.val.emb a b hab) (m.2.val.emb a' b' hab') := by
    intro a b a' b' hab hab' ha hb; subst ha; subst hb
    exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  have hrel_mm₀ : PartialKappaChain.Rel m m₀ := by
    have hsub₀ : m.1.val ⊆ Iio i₀ := hS_eq.subset
    have hpt (i : ι) (hi : i ∈ m.1.val) :=
      hcomap_agree ⟨i, hi⟩ ⟨i, hi⟩ (eIio ⟨i, hsub₀ hi⟩) (eIio ⟨i, hsub₀ hi⟩)
        le_rfl le_rfl (Subtype.ext rfl) (Subtype.ext rfl)
    exact ⟨hsub₀, fun i hi ↦ (hpt i hi).1, fun i hi ↦ (hpt i hi).2.1,
      fun i hi ↦ (hpt i hi).2.2.1, fun i j hi hj hij ↦
        (hcomap_agree ⟨i, hi⟩ ⟨j, hj⟩ (eIio ⟨i, hsub₀ hi⟩) (eIio ⟨j, hsub₀ hj⟩)
          hij (eIio.monotone hij) (Subtype.ext rfl) (Subtype.ext rfl)).2.2.2⟩
  let C_ext := (C₀.snocTop κ hC₀).comapOrderIso (iicOrderIsoWithTopIio i₀)
  have hC_ext := (hC₀.snocTop κ).comapOrderIso (iicOrderIsoWithTopIio i₀)
  let m' : PartialKappaChain L κ M ι := ⟨⟨Iic i₀, IsLowerSet.Iic i₀⟩, ⟨C_ext, hC_ext⟩⟩
  have hsnoc_agree :
      ∀ (u v : WithTop ↥(Iio i₀)) (x y : ↥(Iio i₀))
        (hxy : x ≤ y) (hu : u = some x) (hv : v = some y) (huv : u ≤ v),
        C₀.G x = (C₀.snocTop κ hC₀).G u ∧ HEq (C₀.struc x) ((C₀.snocTop κ hC₀).struc u) ∧
        HEq (C₀.fromBase x) ((C₀.snocTop κ hC₀).fromBase u) ∧
        HEq (C₀.emb x y hxy) ((C₀.snocTop κ hC₀).emb u v huv) := by
    intro u v x y hxy hu hv huv; subst hu; subst hv
    have hsnoc : ∃ (Top : Type (max u v w)) (sTop : L.Structure Top)
        (bTop : @ElementaryEmbedding L M Top _ sTop)
        (iTop : ∀ a : ↥(Iio i₀), @ElementaryEmbedding L (C₀.G a) Top (C₀.struc a) sTop),
        C₀.snocTop κ hC₀ = C₀.snocTopAux Top sTop bTop iTop := by
      dsimp only [TransfiniteKappaChain.snocTop]
      split_ifs <;> exact ⟨_, _, _, _, rfl⟩
    obtain ⟨Top, sTop, bTop, iTop, hsnoc_eq⟩ := hsnoc
    rw [hsnoc_eq]
    exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  have hsnoc_pt (i : ι) (hi : i ∈ Iio i₀) :=
    hsnoc_agree _ _ ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
      (iicOrderIsoWithTopIio_of_lt i₀ ⟨i, hi⟩) (iicOrderIsoWithTopIio_of_lt i₀ ⟨i, hi⟩) le_rfl
  have hrel_m₀m' : PartialKappaChain.Rel m₀ m' :=
    ⟨Iio_subset_Iic_self, fun i hi ↦ (hsnoc_pt i hi).1, fun i hi ↦ (hsnoc_pt i hi).2.1,
      fun i hi ↦ (hsnoc_pt i hi).2.2.1, fun i j hi hj hij ↦
        (hsnoc_agree _ _ ⟨i, hi⟩ ⟨j, hj⟩ hij (iicOrderIsoWithTopIio_of_lt i₀ ⟨i, hi⟩)
          (iicOrderIsoWithTopIio_of_lt i₀ ⟨j, hj⟩)
          ((iicOrderIsoWithTopIio i₀).monotone hij)).2.2.2⟩
  obtain ⟨hsub_back, -⟩ := hm_max m' (PartialKappaChain.rel_trans hrel_mm₀ hrel_m₀m')
  exact hi₀_not (hsub_back (le_rfl : i₀ ∈ Iic i₀))

/-- **Existence of $\kappa$-Saturating Transfinite Elementary Chains**: Over any well-ordered
index type $\iota$ (`LinearOrder` and `WellFoundedLT`) in universe $\max(u, v, w)$, every
$L$-structure $M$ in universe $\max(u, v, w)$ admits a $\kappa$-saturating
`FirstOrder.Language.TransfiniteKappaChain` indexed by $\iota$. -/
theorem exists_transfiniteKappaChain (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M]
    (ι : Type (max u v w)) [LinearOrder ι] [WellFoundedLT ι] :
    ∃ C : L.TransfiniteKappaChain M ι, C.IsKappaSaturating κ := by
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded
    (r := PartialKappaChain.Rel (L := L) (κ := κ) (M := M) (ι := ι))
    PartialKappaChain.exists_upper_bound_of_isChain
    (fun {_ _ _} ↦ PartialKappaChain.rel_trans)
  let eUniv : ι ≃o ↥m.1.val := OrderIso.trans
    { toEquiv := (_root_.Equiv.Set.univ ι).symm, map_rel_iff' := Iff.rfl }
    (Set.orderIsoOfEq m.1.val Set.univ (PartialKappaChain.eq_univ_of_maximal hm_max)).symm
  exact ⟨m.2.val.comapOrderIso eUniv, m.2.property.comapOrderIso eUniv⟩

/-- **Colimit $\kappa$-Saturation of a $\kappa$-Saturating Transfinite Chain**: If $C$ is a
$\kappa$-saturating `FirstOrder.Language.TransfiniteKappaChain` over a linear order $\iota$ with
$\max(\aleph_0, \kappa) \le \mathrm{cof}(\iota)$, then the elementary direct limit of $C$ is
$\kappa$-saturated (`FirstOrder.Language.IsLambdaSaturated`) and receives an elementary embedding
from $M$. -/
theorem exists_isLambdaSaturated_of_transfiniteKappaChain
    {κ : Cardinal.{max u v w}} {M : Type (max u v w)} [L.Structure M]
    {ι : Type (max u v w)} [LinearOrder ι]
    (hcof_inf : ℵ₀ ≤ Order.cof ι) (hcof_κ : κ ≤ Order.cof ι)
    (C : L.TransfiniteKappaChain M ι) (hC : C.IsKappaSaturating κ) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N κ := by
  have hcof_one : 1 < Order.cof ι := Cardinal.one_lt_aleph0.trans_le hcof_inf
  have _ : Nonempty ι := Order.cof_ne_zero_iff.mp (zero_lt_one.trans hcof_one).ne'
  let _ : ∀ i : ι, L.Structure (C.G i) := C.struc
  have _ : DirectedSystem C.G (fun i j h ↦ (C.emb i j h).toEmbedding) := hC.directedSystem
  let Lim : Type (max u v w) :=
    Language.DirectLimit C.G (fun i j h ↦ (C.emb i j h).toEmbedding)
  let i_base : ι := Classical.arbitrary ι
  let eBase : M ↪ₑ[L] Lim :=
    (DirectLimit.ofElementary L ι C.G C.emb i_base).comp (C.fromBase i_base)
  refine ⟨Lim, inferInstance, eBase, ?_⟩
  rw [isLambdaSaturated_iff_forall_isDirectedOneType]
  intro I hI a p hp
  obtain ⟨i₀, a₀, rfl⟩ :=
    DirectLimit.exists_tuple_ofElementary_of_lt_cof C.G C.emb (hI.trans_le hcof_κ) a
  have hnot_cof_i₀ : ¬ IsCofinal ({i₀} : Set ι) := fun hc ↦
    not_lt_of_ge ((Order.cof_le hc).trans_eq (Cardinal.mk_singleton i₀)) hcof_one
  dsimp only [IsCofinal] at hnot_cof_i₀
  push Not at hnot_cof_i₀
  obtain ⟨j₀, hj₀⟩ := hnot_cof_i₀
  have hij₀ : i₀ < j₀ := hj₀ i₀ (mem_singleton i₀)
  have hp₀ : @IsDirectedOneType L (C.G i₀) (C.struc i₀) I a₀ p :=
    ((DirectLimit.ofElementary L ι C.G C.emb i₀).isDirectedOneType_comp_iff a₀ p).mp hp
  obtain ⟨c₀, hc₀⟩ := hC.realizes hij₀ hI a₀ p hp₀
  refine ⟨DirectLimit.ofElementary L ι C.G C.emb j₀ c₀, fun φ hφ ↦ ?_⟩
  have hmap :=
    (DirectLimit.ofElementary L ι C.G C.emb j₀).map_formula φ
      (Sum.elim (C.emb i₀ j₀ hij₀.le ∘ a₀) (fun _ : Unit ↦ c₀))
  have hsum :
      DirectLimit.ofElementary L ι C.G C.emb j₀ ∘
          Sum.elim (C.emb i₀ j₀ hij₀.le ∘ a₀) (fun _ : Unit ↦ c₀) =
        Sum.elim (DirectLimit.ofElementary L ι C.G C.emb i₀ ∘ a₀)
          (fun _ : Unit ↦ DirectLimit.ofElementary L ι C.G C.emb j₀ c₀) := by
    ext (idx | _)
    · simp only [Function.comp_apply, Sum.elim_inl]
      exact DirectLimit.ofElementary_f C.G C.emb hij₀.le (a₀ idx)
    · rfl
  rw [hsum] at hmap
  exact hmap.mpr (hc₀ φ hφ)

/-- **Same-Universe Existence of $\kappa$-Saturated Elementary Extensions**: Every $L$-structure
$M$ in universe $\max(u, v, w)$ admits a same-universe bundled $L$-structure
`CategoryTheory.Bundled L.Structure` and an elementary embedding out of $M$ whose target is
$\kappa$-saturated. -/
theorem exists_bundled_kappaSaturatedExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] :
    ∃ (N : CategoryTheory.Bundled.{max u v w} L.Structure) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N κ := by
  let lam : Cardinal.{max u v w} := Order.succ (max ℵ₀ κ)
  have hreg : lam.IsRegular := Cardinal.isRegular_succ (le_max_left ℵ₀ κ)
  have hκ_le : κ ≤ lam := (le_max_right ℵ₀ κ).trans (Order.le_succ _)
  let ι : Type (max u v w) := lam.ord.ToType
  have hcof_eq : Order.cof ι = lam := by rw [Ordinal.cof_toType, hreg.cof_ord]
  obtain ⟨C, hC⟩ := L.exists_transfiniteKappaChain κ M ι
  obtain ⟨N, sN, e, hsat⟩ := exists_isLambdaSaturated_of_transfiniteKappaChain
    (hcof_eq.symm ▸ hreg.aleph0_le) (hcof_eq.symm ▸ hκ_le) C hC
  exact ⟨⟨N, sN⟩, e, hsat⟩

variable (L) in
/-- Canonical same-universe $\kappa$-saturated elementary extension carrier of an $L$-structure
$M$ in universe $\max(u, v, w)$. -/
def KappaSaturatedExtension (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] : Type (max u v w) :=
  (Classical.choose (L.exists_bundled_kappaSaturatedExtension κ M)).α

/- Global `L.Structure` instance on `KappaSaturatedExtension`, a fresh `def` carrier. -/
/-- Canonical $L$-structure on `FirstOrder.Language.KappaSaturatedExtension`. -/
noncomputable instance instStructureKappaSaturatedExtension (L : Language.{u, v})
    (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M] :
    L.Structure (L.KappaSaturatedExtension κ M) :=
  (Classical.choose (L.exists_bundled_kappaSaturatedExtension κ M)).str

/-- Canonical elementary embedding of $M$ into `FirstOrder.Language.KappaSaturatedExtension`. -/
noncomputable def kappaSaturatedEmbedding (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] :
    M ↪ₑ[L] L.KappaSaturatedExtension κ M :=
  Classical.choose (Classical.choose_spec (L.exists_bundled_kappaSaturatedExtension κ M))

/-- **Same-Universe $\kappa$-Saturated Elementary Extension**: For every cardinal $\kappa$
and structure $M$ in universe $\max(u, v, w)$, `FirstOrder.Language.KappaSaturatedExtension` is
$\kappa$-saturated (`FirstOrder.Language.IsLambdaSaturated`). -/
theorem isLambdaSaturated_kappaSaturatedExtension (L : Language.{u, v})
    (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M] :
    L.IsLambdaSaturated (L.KappaSaturatedExtension κ M) κ :=
  Classical.choose_spec (Classical.choose_spec (L.exists_bundled_kappaSaturatedExtension κ M))

/-- `FirstOrder.Language.KappaSaturatedExtension` is nonempty if and only if $M$ is nonempty. -/
@[simp]
theorem nonempty_kappaSaturatedExtension_iff (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] :
    Nonempty (L.KappaSaturatedExtension κ M) ↔ Nonempty M :=
  (L.kappaSaturatedEmbedding κ M).nonempty_iff

/-- `FirstOrder.Language.KappaSaturatedExtension` inherits `Nonempty` from $M$. -/
instance instNonemptyKappaSaturatedExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Nonempty M] :
    Nonempty (L.KappaSaturatedExtension κ M) :=
  (L.nonempty_kappaSaturatedExtension_iff κ M).mpr ‹Nonempty M›

/-- `FirstOrder.Language.KappaSaturatedExtension` inherits `Nontrivial` from $M$. -/
instance instNontrivialKappaSaturatedExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Nontrivial M] :
    Nontrivial (L.KappaSaturatedExtension κ M) :=
  (L.kappaSaturatedEmbedding κ M).injective.nontrivial

/-- `FirstOrder.Language.KappaSaturatedExtension` inherits `Infinite` from $M$. -/
instance instInfiniteKappaSaturatedExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Infinite M] :
    Infinite (L.KappaSaturatedExtension κ M) :=
  Infinite.of_injective _ (L.kappaSaturatedEmbedding κ M).injective

variable (L) in
/-- General-universe $\kappa$-saturated elementary extension carrier for an $L$-structure $M$ in
any universe $w_0$, living in universe $\max(u, v, w, w_0)$. -/
def KappaSaturatedExtensionOf (κ : Cardinal.{max u v w w₀})
    (M : Type w₀) [L.Structure M] : Type (max u v w w₀) :=
  @KappaSaturatedExtension.{u, v, max w w₀} L κ
    (ULift.{max u v w} M) (L.uliftStructure M)

/-- Canonical $L$-structure on `FirstOrder.Language.KappaSaturatedExtensionOf`. -/
noncomputable instance instStructureKappaSaturatedExtensionOf (L : Language.{u, v})
    (κ : Cardinal.{max u v w w₀}) (M : Type w₀) [L.Structure M] :
    L.Structure (L.KappaSaturatedExtensionOf.{u, v, w, w₀} κ M) :=
  @instStructureKappaSaturatedExtension.{u, v, max w w₀} L κ
    (ULift.{max u v w} M) (L.uliftStructure M)

/-- Canonical elementary embedding of $M$ into
`FirstOrder.Language.KappaSaturatedExtensionOf`. -/
noncomputable def kappaSaturatedEmbeddingOf (L : Language.{u, v})
    (κ : Cardinal.{max u v w w₀}) (M : Type w₀) [L.Structure M] :
    M ↪ₑ[L] L.KappaSaturatedExtensionOf.{u, v, w, w₀} κ M :=
  let _ : L.Structure (ULift.{max u v w} M) := L.uliftStructure M
  (@kappaSaturatedEmbedding.{u, v, max w w₀} L κ (ULift.{max u v w} M) _).comp
    (uliftStructureEquiv.{u, v, w₀, max u v w} L M).toElementaryEmbedding

/-- **General-Universe $\kappa$-Saturated Elementary Extension**: For every language $L$,
structure $M$, and cardinal $\kappa$, `FirstOrder.Language.KappaSaturatedExtensionOf` is
$\kappa$-saturated. -/
theorem isLambdaSaturated_kappaSaturatedExtensionOf (L : Language.{u, v})
    (κ : Cardinal.{max u v w w₀}) (M : Type w₀) [L.Structure M] :
    L.IsLambdaSaturated (L.KappaSaturatedExtensionOf.{u, v, w, w₀} κ M) κ :=
  @isLambdaSaturated_kappaSaturatedExtension.{u, v, max w w₀} L κ
    (ULift.{max u v w} M) (L.uliftStructure M)

/-- Existential form of `FirstOrder.Language.isLambdaSaturated_kappaSaturatedExtensionOf`: every
$L$-structure $M$ in universe $w$ embeds elementarily into a $\kappa$-saturated $L$-structure $N$
in universe $\max(u, v, w)$ for any cardinal $\kappa$ in universe $\max(u, v, w)$. -/
theorem exists_elementaryEmbedding_isLambdaSaturated (L : Language.{u, v})
    (M : Type w) [L.Structure M] (κ : Cardinal.{max u v w}) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N κ :=
  ⟨L.KappaSaturatedExtensionOf.{u, v, w, w} κ M, inferInstance,
    L.kappaSaturatedEmbeddingOf.{u, v, w, w} κ M,
    L.isLambdaSaturated_kappaSaturatedExtensionOf.{u, v, w, w} κ M⟩

/-- **Existence of $\aleph_1$-Saturated Elementary Extensions**: Every $L$-structure $M$ in
universe $w$ admits an $\aleph_1$-saturated elementary extension in universe $\max(u, v, w)$. -/
theorem exists_elementaryEmbedding_isLambdaSaturated_aleph1 (L : Language.{u, v})
    (M : Type w) [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N ℵ₁ :=
  L.exists_elementaryEmbedding_isLambdaSaturated M ℵ₁

/-- **Existence of $(\#M)^+$-Saturated Elementary Extensions**: Every $L$-structure $M$ in universe
$w$ admits an elementary extension $e : M \hookrightarrow_e N$ in universe $\max(u, v, w)$ that is
$(\mathrm{lift}\,\#M)^+$-saturated and satisfies $\#(\mathrm{range}\,e) < (\mathrm{lift}\,\#M)^+$.
-/
theorem exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk (L : Language.{u, v})
    (M : Type w) [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N),
      L.IsLambdaSaturated N (Order.succ (Cardinal.lift.{max u v} #M)) ∧
      #(range e) < Order.succ (Cardinal.lift.{max u v} #M) := by
  let κ : Cardinal.{max u v w} := Order.succ (Cardinal.lift.{max u v} #M)
  obtain ⟨N, sN, e, hsat⟩ := L.exists_elementaryEmbedding_isLambdaSaturated M κ
  refine ⟨N, sN, e, hsat, ?_⟩
  have hcard : #(range e) = Cardinal.lift.{max u v} #M := by
    have heq : ↥(range e) ≃ ULift.{max u v} M :=
      (_root_.Equiv.ofInjective e e.injective).symm.trans _root_.Equiv.ulift.symm
    rw [Cardinal.mk_congr heq, Cardinal.mk_uLift]
  rw [hcard]
  exact Order.lt_succ _

/-- Same-universe specialization of
`FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk` for $M$ in universe
$\max(u, v, w)$, yielding an $(\#M)^+$-saturated elementary extension in the same universe. -/
theorem exists_elementaryEmbedding_isLambdaSaturated_succ_mk (L : Language.{u, v})
    (M : Type (max u v w)) [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N),
      L.IsLambdaSaturated N (Order.succ #M) ∧ #(range e) < Order.succ #M := by
  refine ⟨L.KappaSaturatedExtension (Order.succ #M) M, inferInstance,
    L.kappaSaturatedEmbedding (Order.succ #M) M,
    L.isLambdaSaturated_kappaSaturatedExtension (Order.succ #M) M, ?_⟩
  have hcard :
      #(range (L.kappaSaturatedEmbedding (Order.succ #M) M)) = #M :=
    Cardinal.mk_congr (_root_.Equiv.ofInjective _
      (L.kappaSaturatedEmbedding (Order.succ #M) M).injective).symm
  rw [hcard]
  exact Order.lt_succ #M

/-- **Existence of $|L|^+$-Saturated Elementary Extensions**: Every $L$-structure $M$ in universe
$w$ admits an elementary extension in universe $\max(u, v, w)$ that is
$(\max(\aleph_0, \mathrm{lift}\,|L|))^+$-saturated (and in particular $\aleph_1$-saturated). -/
theorem exists_elementaryEmbedding_isLambdaSaturated_succ_card (L : Language.{u, v})
    (M : Type w) [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : M ↪ₑ[L] N),
      L.IsLambdaSaturated N (Order.succ (max ℵ₀ (Cardinal.lift.{w} L.card))) ∧
      L.IsLambdaSaturated N ℵ₁ := by
  let κ : Cardinal.{max u v w} := Order.succ (max ℵ₀ (Cardinal.lift.{w} L.card))
  obtain ⟨N, sN, e, hsat⟩ := L.exists_elementaryEmbedding_isLambdaSaturated M κ
  have haleph1 : (ℵ₁ : Cardinal.{max u v w}) ≤ κ :=
    Cardinal.succ_aleph0 ▸ Order.succ_le_succ (le_max_left _ _)
  exact ⟨N, sN, e, hsat, hsat.mono haleph1⟩

/-- **Existence of $\kappa$-Saturated Models of Satisfiable Theories**: Every satisfiable theory
$T$ over $L$ admits a nonempty $\kappa$-saturated model in universe $\max(u, v, w)$ for any
cardinal $\kappa$ in universe $\max(u, v, w)$. -/
theorem Theory.IsSatisfiable.exists_model_isLambdaSaturated {T : L.Theory}
    (hT : T.IsSatisfiable) (κ : Cardinal.{max u v w}) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N),
      N ⊨ T ∧ L.IsLambdaSaturated N κ := by
  obtain ⟨M₀⟩ := hT
  let N := L.KappaSaturatedExtensionOf.{u, v, w, max u v} κ M₀
  let e : M₀ ↪ₑ[L] N := L.kappaSaturatedEmbeddingOf.{u, v, w, max u v} κ M₀
  have hne : Nonempty N := e.nonempty_iff.mpr inferInstance
  have hmod : N ⊨ T := by
    rw [Theory.model_iff]
    intro φ hφ
    exact (e.map_sentence φ).mp (M₀.is_model.realize_of_mem φ hφ)
  exact ⟨N, inferInstance, hne, hmod,
    L.isLambdaSaturated_kappaSaturatedExtensionOf.{u, v, w, max u v} κ M₀⟩

/-- **Existence of $\aleph_1$-Saturated Models of Satisfiable Theories**: Every satisfiable theory
$T$ over $L$ admits a nonempty $\aleph_1$-saturated model in universe $\max(u, v, w)$. -/
theorem Theory.IsSatisfiable.exists_model_isLambdaSaturated_aleph1 {T : L.Theory}
    (hT : T.IsSatisfiable) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N),
      N ⊨ T ∧ L.IsLambdaSaturated N ℵ₁ :=
  hT.exists_model_isLambdaSaturated ℵ₁

/-- **Existence of $|L|^+$-Saturated Models of Satisfiable Theories**: Every satisfiable theory
$T$ over $L$ admits a nonempty $(\max(\aleph_0, |L|))^+$-saturated (and $\aleph_1$-saturated)
model in universe $\max(u, v)$. -/
theorem Theory.IsSatisfiable.exists_model_isLambdaSaturated_succ_card {T : L.Theory}
    (hT : T.IsSatisfiable) :
    ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N),
      N ⊨ T ∧ L.IsLambdaSaturated N (Order.succ (max ℵ₀ L.card)) ∧
      L.IsLambdaSaturated N ℵ₁ := by
  let κ : Cardinal.{max u v} := Order.succ (max ℵ₀ L.card)
  obtain ⟨N, sN, hne, hmod, hsat⟩ :=
    Theory.IsSatisfiable.exists_model_isLambdaSaturated.{u, v, 0} hT κ
  have haleph1 : (ℵ₁ : Cardinal.{max u v}) ≤ κ :=
    Cardinal.succ_aleph0 ▸ Order.succ_le_succ (le_max_left _ _)
  exact ⟨N, sN, hne, hmod, hsat, hsat.mono haleph1⟩

end FirstOrder.Language

end TransfiniteElementaryChains

section Witnesses

open Cardinal FirstOrder Set

namespace FirstOrder.Language

/-- Positive `Nontrivial` witness for
`FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`. -/
theorem exists_nontrivial_isKappaSaturating :
    ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Nontrivial M)
      (C : Language.empty.TransfiniteKappaChain M ℕ),
      C.IsKappaSaturating (ℵ₁ : Cardinal.{0}) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  obtain ⟨C, hC⟩ := Language.empty.exists_transfiniteKappaChain (ℵ₁ : Cardinal.{0}) ℕ ℕ
  exact ⟨ℕ, Language.emptyStructure, inferInstance, C, hC⟩

/-- Negative `Nontrivial` witness for
`FirstOrder.Language.TransfiniteKappaChain.IsKappaSaturating`: the constant two-stage chain
$G_0 = G_1 = \mathbb{N}$ over `FirstOrder.Language.empty` fails $< \aleph_1$-realization for
$0 < 1$. -/
theorem exists_nontrivial_not_isKappaSaturating :
    ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Nontrivial M)
      (C : Language.empty.TransfiniteKappaChain M (Fin 2)),
      ¬ C.IsKappaSaturating (ℵ₁ : Cardinal.{0}) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let C : Language.empty.TransfiniteKappaChain ℕ (Fin 2) :=
    { G := fun _ ↦ ℕ
      struc := fun _ ↦ Language.emptyStructure
      fromBase := fun _ ↦ ElementaryEmbedding.refl Language.empty ℕ
      emb := fun _ _ _ ↦ ElementaryEmbedding.refl Language.empty ℕ }
  refine ⟨ℕ, Language.emptyStructure, inferInstance, C, fun hC ↦ ?_⟩
  have hdir : Language.empty.IsDirectedOneType (id : ℕ → ℕ)
      (conjClosure (range natNeOneTypeFormula)) :=
    isFinitelySatisfiableOver_range_natNeOneTypeFormula.isDirectedOneType_conjClosure
  have hlt_card : (#ℕ : Cardinal.{0}) < ℵ₁ := by
    rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨c, hc⟩ := hC.realizes (by decide : (0 : Fin 2) < 1) hlt_card id
    (conjClosure (range natNeOneTypeFormula)) hdir
  have hreal := hc (natNeOneTypeFormula c)
    (subset_conjClosure (range natNeOneTypeFormula) (mem_range_self c))
  exact ((realize_natNeOneTypeFormula c _ c).mp hreal) rfl

/-- Concrete `Nontrivial` witness for `FirstOrder.Language.KappaSaturatedExtension`: starting from
$\mathbb{N}$ over `FirstOrder.Language.empty`, the canonical $\aleph_1$-saturated extension is a
nontrivial, infinite, $\aleph_1$-saturated elementary extension of $\mathbb{N}$. -/
theorem exists_nontrivial_aleph1_saturated_extension_nat :
    ∃ (N : Type) (_ : Language.empty.Structure N) (_ : Nontrivial N) (_ : Infinite N)
      (_ : @ElementaryEmbedding Language.empty ℕ N Language.emptyStructure _),
      Language.empty.IsLambdaSaturated N (ℵ₁ : Cardinal.{0}) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let N := @KappaSaturatedExtension Language.empty (ℵ₁ : Cardinal.{0}) ℕ Language.emptyStructure
  let e := @kappaSaturatedEmbedding Language.empty (ℵ₁ : Cardinal.{0}) ℕ Language.emptyStructure
  exact ⟨N, inferInstance, e.injective.nontrivial, Infinite.of_injective _ e.injective, e,
    @isLambdaSaturated_kappaSaturatedExtension Language.empty (ℵ₁ : Cardinal.{0}) ℕ
      Language.emptyStructure⟩

end FirstOrder.Language

end Witnesses
