/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.GroupTheory.Coxeter.Bruhat

import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Combinatorial Galleries, Foldings, and Trivial Shadows in Coxeter Groups

This module develops combinatorial galleries, panel walls, gallery folding and unfolding operations,
and trivial shadows for an arbitrary Coxeter system `cs : CoxeterSystem M W`, following Ronan
(*Lectures on Buildings*, Proposition 2.6) and Graeber–Schwer (*Shadows in Coxeter Groups*,
*Annals of Combinatorics* 24 (2020), Lemmas 4.16–4.17 and Theorem 7.1). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CoxeterSystem.panelSet`, `CoxeterSystem.panelReflection`, `CoxeterSystem.wall`: panels of a
  Coxeter complex as pairs `{w, w * s_i}`, their wall reflections `w * s_i * w⁻¹`, and walls as
  sets of panels fixed by a reflection.
* `CoxeterSystem.reflectionEquivWall`: bijection between reflections and walls.
* `CoxeterSystem.CombinatorialGallery`: combinatorial galleries `(c₀, p₁, c₁, …, pₙ, cₙ)` of
  length `n`, with `startAlcove`, `endAlcove`, `typeList`, `wordType`, `panelAt`,
  `wallReflectionAt`, `HasFoldAt`, `IsFolded`, `IsUnfolded`, `foldSet`, `IsMinimal`, `leftMul`,
  `ofWord`, `unfoldedSubword`, `footprintWord`, `footprint`, `foldAt`, and `foldSetOp`.
* `CoxeterSystem.ReachesByFold`, `CoxeterSystem.trivialShadow`: the trivial shadow `Sh(w)` as the
  set of endpoints of foldings of any minimal gallery from `1` to `w`.

## Main results

* `CoxeterSystem.wall_injective_on_reflections`: injectivity of `r ↦ cs.wall r` on reflections
  (Ronan, Proposition 2.6).
* `CoxeterSystem.CombinatorialGallery.isMinimal_iff`,
  `CoxeterSystem.CombinatorialGallery.IsMinimal.isUnfolded`,
  `CoxeterSystem.CombinatorialGallery.IsMinimal.isReduced_typeList`: length characterization of
  minimal galleries and reducedness of their type words.
* `CoxeterSystem.CombinatorialGallery.typeList_foldAt`,
  `CoxeterSystem.CombinatorialGallery.wordType_foldAt`,
  `CoxeterSystem.CombinatorialGallery.foldAt_foldAt`,
  `CoxeterSystem.CombinatorialGallery.foldAt_comm`,
  `CoxeterSystem.CombinatorialGallery.exists_foldSetOp_isUnfolded`: invariance of gallery type,
  involution, commutativity of folds, and existence of an unfolding subset (Graeber–Schwer,
  Lemmas 4.16–4.17).
* `CoxeterSystem.mem_trivialShadow_iff_bruhatLE`,
  `CoxeterSystem.mem_trivialShadow_iff_forall_minimal`: identification of the trivial shadow
  `Sh(w)` with the Bruhat interval `[1, w]` and independence of the minimal gallery
  (Graeber–Schwer, Theorem 7.1).
* `CoxeterSystem.trivialShadow_mul_simple`, `CoxeterSystem.simple_mul_mem_trivialShadow_iff`:
  recursive step formula `Sh(w * s_i) = Sh(w) ∪ {u * s_i | u ∈ Sh(w)}` and left-descent symmetry.

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Graduate Texts in
  Mathematics 248, Springer, 2008, Chapter 3, `doi:10.1007/978-0-387-78835-7`,
  ISBN 978-0-387-78834-0.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in
  Mathematics 231, Springer, 2005, Chapter 2, ISBN 978-3-540-44238-7.
* M. W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society
  Monographs 32, Princeton University Press, 2008, `doi:10.1007/978-3-031-91303-7`.
* M. Graeber and P. Schwer, *Shadows in Coxeter Groups*, Annals of Combinatorics 24 (2020),
  Lemmas 4.16–4.17 and Theorem 7.1, `doi:10.1007/s00026-019-00485-0`, `arXiv:1807.08605`.
* M. Ronan, *Lectures on Buildings*, Updated and revised ed., University of Chicago Press, 2009,
  Proposition 2.6, ISBN 978-0-226-72529-1.
* Megan Masters, *Computations of $\tilde{A}_2$ Bruhat intervals via shadows*, arXiv:2607.21054
  (2026) (source licensed under CC BY 4.0).

## Tags

Coxeter group, Coxeter complex, combinatorial gallery, gallery folding, trivial shadow, Bruhat order
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Panels and walls -/

/-- The panel of type `i` incident to an alcove `w`, represented as the pair of alcoves
`{w, w * cs.simple i}` sharing that panel. -/
@[expose] def panelSet (w : W) (i : B) : Set W :=
  {w, w * cs.simple i}

/-- Definitional unfolding of `CoxeterSystem.panelSet`. -/
theorem panelSet_def (w : W) (i : B) :
    cs.panelSet w i = {w, w * cs.simple i} := by rfl

/-- Membership characterization for `CoxeterSystem.panelSet`. -/
@[simp]
theorem mem_panelSet_iff {w x : W} {i : B} :
    x ∈ cs.panelSet w i ↔ x = w ∨ x = w * cs.simple i := by rfl

/-- Crossing the `i`-panel at `w` yields the same pair of alcoves. -/
@[simp]
theorem panelSet_mul_simple (w : W) (i : B) :
    cs.panelSet (w * cs.simple i) i = cs.panelSet w i := by
  ext x
  simp only [mem_panelSet_iff, simple_mul_simple_cancel_right]
  exact or_comm

/-- The unique reflection across the wall containing the panel of type `i` at alcove `w`. -/
@[expose] def panelReflection (w : W) (i : B) : W :=
  w * cs.simple i * w⁻¹

/-- Definitional unfolding of `CoxeterSystem.panelReflection`. -/
theorem panelReflection_def (w : W) (i : B) :
    cs.panelReflection w i = w * cs.simple i * w⁻¹ := by rfl

/-- Every panel reflection is a reflection of `cs`. -/
theorem isReflection_panelReflection (w : W) (i : B) :
    cs.IsReflection (cs.panelReflection w i) :=
  (cs.isReflection_simple i).conj w

/-- A panel reflection squares to `1`. -/
@[simp]
theorem panelReflection_mul_self (w : W) (i : B) :
    cs.panelReflection w i * cs.panelReflection w i = 1 :=
  (cs.isReflection_panelReflection w i).mul_self

/-- A panel reflection is its own inverse. -/
@[simp]
theorem inv_panelReflection (w : W) (i : B) :
    (cs.panelReflection w i)⁻¹ = cs.panelReflection w i :=
  (cs.isReflection_panelReflection w i).inv

/-- Left multiplication by `cs.panelReflection w i` sends `w` to `w * cs.simple i`. -/
@[simp]
theorem panelReflection_mul_left (w : W) (i : B) :
    cs.panelReflection w i * w = w * cs.simple i := by
  simp [panelReflection_def, mul_assoc]

/-- Left multiplication by `cs.panelReflection w i` sends `w * cs.simple i` to `w`. -/
@[simp]
theorem panelReflection_mul_right (w : W) (i : B) :
    cs.panelReflection w i * (w * cs.simple i) = w := by
  simp [panelReflection_def, mul_assoc]

/-- The reflection across a panel is unchanged by stepping across that panel. -/
@[simp]
theorem panelReflection_mul_simple (w : W) (i : B) :
    cs.panelReflection (w * cs.simple i) i = cs.panelReflection w i := by
  simp [panelReflection_def, mul_assoc, inv_simple]

/-- Equivariance of `CoxeterSystem.panelReflection` under left translation. -/
theorem panelReflection_left_mul (g w : W) (i : B) :
    cs.panelReflection (g * w) i = g * cs.panelReflection w i * g⁻¹ := by
  simp [panelReflection_def, mul_assoc]

/-- The wall `H_r` of an element `r ∈ W`, defined as the set of panels whose associated wall
reflection equals `r` (equivalently, panels fixed setwise by left multiplication by `r`). -/
@[expose] def wall (r : W) : Set (Set W) :=
  {p | ∃ (w : W) (i : B), p = cs.panelSet w i ∧ cs.panelReflection w i = r}

/-- Definitional unfolding of `CoxeterSystem.wall`. -/
theorem wall_def (r : W) :
    cs.wall r = {p | ∃ (w : W) (i : B), p = cs.panelSet w i ∧ cs.panelReflection w i = r} := by
  rfl

/-- Membership characterization for `CoxeterSystem.wall`. -/
theorem mem_wall_iff {r : W} {p : Set W} :
    p ∈ cs.wall r ↔ ∃ (w : W) (i : B), p = cs.panelSet w i ∧ cs.panelReflection w i = r := by
  rfl

/-- Every panel lies in the wall of its associated reflection. -/
theorem panelSet_mem_wall (w : W) (i : B) :
    cs.panelSet w i ∈ cs.wall (cs.panelReflection w i) :=
  ⟨w, i, rfl, rfl⟩

/-- Left multiplication by `r` fixes every panel in `cs.wall r` setwise. -/
theorem image_mul_eq_of_mem_wall {r : W} {p : Set W} (hp : p ∈ cs.wall r) :
    (r * ·) '' p = p := by
  rcases hp with ⟨w, i, rfl, rfl⟩
  ext x
  simp only [Set.mem_image, mem_panelSet_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · rw [hy]; exact Or.inr (cs.panelReflection_mul_left w i)
    · rw [hy]; exact Or.inl (cs.panelReflection_mul_right w i)
  · rintro (hx | hx)
    · rw [hx]; exact ⟨w * cs.simple i, Or.inr rfl, cs.panelReflection_mul_right w i⟩
    · rw [hx]; exact ⟨w, Or.inl rfl, cs.panelReflection_mul_left w i⟩

/-- If two panels coincide as sets of alcoves, their wall reflections are equal. -/
theorem panelReflection_eq_of_panelSet_eq {w₁ w₂ : W} {i₁ i₂ : B}
    (h : cs.panelSet w₁ i₁ = cs.panelSet w₂ i₂) :
    cs.panelReflection w₁ i₁ = cs.panelReflection w₂ i₂ := by
  have h1 : w₁ ∈ cs.panelSet w₂ i₂ := h ▸ Or.inl rfl
  have h2 : w₁ * cs.simple i₁ ∈ cs.panelSet w₂ i₂ := h ▸ Or.inr rfl
  have hne : cs.simple i₁ ≠ 1 := cs.simple_ne_one i₁
  -- Step 1: Match the two unordered endpoints `{w₁, w₁ * s_{i₁}}` and `{w₂, w₂ * s_{i₂}}`.
  rcases h1 with rfl | h1
  · rcases h2 with h2 | h2
    · exact absurd (mul_left_cancel (a := w₁) (by simp at h2)) hne
    · have hs : cs.simple i₁ = cs.simple i₂ := mul_left_cancel h2
      simp [panelReflection_def, hs]
  · -- Step 2: When `w₁ = w₂ * s_{i₂}`, the opposite endpoint forces `s_{i₁} = s_{i₂}`.
    rcases h2 with h2 | h2
    · rw [h1, mul_assoc] at h2
      have hmul : cs.simple i₂ * cs.simple i₁ = 1 :=
        mul_left_cancel (a := w₂) (by simpa [mul_assoc] using h2)
      have hs : cs.simple i₁ = cs.simple i₂ := by
        have := congrArg (cs.simple i₂ * ·) hmul
        simpa [← mul_assoc, cs.simple_mul_simple_self] using this
      rw [h1, panelReflection_def, hs, ← panelReflection_def, cs.panelReflection_mul_simple]
    · rw [h1] at h2
      exact absurd (mul_left_cancel (a := w₂ * cs.simple i₂) (by simp at h2)) hne

/-- The map `r ↦ cs.wall r` is injective on the set of reflections (Ronan, Proposition 2.6). -/
theorem wall_injective_on_reflections :
    Set.InjOn cs.wall {r : W | cs.IsReflection r} := by
  intro r₁ hr₁ r₂ _hr₂ heq
  rcases hr₁ with ⟨w, i, rfl⟩
  have hmem : cs.panelSet w i ∈ cs.wall r₂ := heq ▸ cs.panelSet_mem_wall w i
  rcases hmem with ⟨w', i', hset, hr₂'⟩
  have hrefl := cs.panelReflection_eq_of_panelSet_eq hset
  rw [← hr₂']
  exact hrefl

/-- Bijection between the set of reflections of `cs` and the set of walls of `cs`
(Ronan, Proposition 2.6). -/
@[expose] noncomputable def reflectionEquivWall :
    {r : W // cs.IsReflection r} ≃ {H : Set (Set W) // ∃ r, cs.IsReflection r ∧ H = cs.wall r} :=
  Equiv.ofBijective
    (fun r ↦ ⟨cs.wall r.val, r.val, r.property, rfl⟩)
    ⟨fun r₁ r₂ h ↦
        Subtype.ext (cs.wall_injective_on_reflections r₁.property r₂.property
          (congrArg Subtype.val h)),
     fun ⟨_H, r, hr, hH⟩ ↦ ⟨⟨r, hr⟩, Subtype.ext hH.symm⟩⟩

/-- Evaluation of `CoxeterSystem.reflectionEquivWall`. -/
@[simp]
theorem reflectionEquivWall_apply (r : {r : W // cs.IsReflection r}) :
    (cs.reflectionEquivWall r).val = cs.wall r.val := by
  rfl

/-! ### Combinatorial galleries -/

/-- A combinatorial gallery of length `n` in the Coxeter complex of `cs`, consisting of alcoves
`c₀, …, cₙ` and panel types `j₁, …, jₙ` such that each step either folds (`cₖ₊₁ = cₖ`) or crosses
the panel of type `jₖ₊₁` (`cₖ₊₁ = cₖ * s_{jₖ₊₁}`). -/
@[ext]
structure CombinatorialGallery (n : ℕ) where
  /-- The sequence of alcoves visited by the gallery. -/
  alcoves : Fin (n + 1) → W
  /-- The sequence of panel types along the gallery. -/
  panelType : Fin n → B
  /-- Each consecutive pair of alcoves shares the panel of the corresponding type. -/
  step_eq (k : Fin n) :
    alcoves k.succ = alcoves k.castSucc ∨
      alcoves k.succ = alcoves k.castSucc * cs.simple (panelType k)

namespace CombinatorialGallery

variable {cs} {n : ℕ}

/-- The starting alcove `c₀` of a gallery. -/
@[expose] def startAlcove (γ : cs.CombinatorialGallery n) : W :=
  γ.alcoves 0

/-- Definitional unfolding of `CombinatorialGallery.startAlcove`. -/
theorem startAlcove_def (γ : cs.CombinatorialGallery n) :
    γ.startAlcove = γ.alcoves 0 := by rfl

/-- The ending alcove `cₙ` of a gallery. -/
@[expose] def endAlcove (γ : cs.CombinatorialGallery n) : W :=
  γ.alcoves (Fin.last n)

/-- Definitional unfolding of `CombinatorialGallery.endAlcove`. -/
theorem endAlcove_def (γ : cs.CombinatorialGallery n) :
    γ.endAlcove = γ.alcoves (Fin.last n) := by rfl

/-- The type of a gallery as a list of generator indices in `B`. -/
@[expose] def typeList (γ : cs.CombinatorialGallery n) : List B :=
  List.ofFn γ.panelType

/-- Definitional unfolding of `CombinatorialGallery.typeList`. -/
theorem typeList_def (γ : cs.CombinatorialGallery n) :
    γ.typeList = List.ofFn γ.panelType := by rfl

/-- The length of `γ.typeList` equals the length `n` of the gallery `γ`. -/
@[simp]
theorem length_typeList (γ : cs.CombinatorialGallery n) :
    γ.typeList.length = n := by
  simp [typeList_def]

/-- The `(W, S)`-type `τ(γ) = s_{j₁} ⋯ s_{jₙ}` of a gallery. -/
@[expose] def wordType (γ : cs.CombinatorialGallery n) : W :=
  cs.wordProd γ.typeList

/-- Definitional unfolding of `CombinatorialGallery.wordType`. -/
theorem wordType_def (γ : cs.CombinatorialGallery n) :
    γ.wordType = cs.wordProd γ.typeList := by rfl

/-- The `k`-th panel of a gallery, represented as the pair of alcoves sharing it. -/
@[expose] def panelAt (γ : cs.CombinatorialGallery n) (k : Fin n) : Set W :=
  cs.panelSet (γ.alcoves k.castSucc) (γ.panelType k)

/-- Definitional unfolding of `CombinatorialGallery.panelAt`. -/
theorem panelAt_def (γ : cs.CombinatorialGallery n) (k : Fin n) :
    γ.panelAt k = cs.panelSet (γ.alcoves k.castSucc) (γ.panelType k) := by rfl

/-- Both alcoves `cₖ` and `cₖ₊₁` are incident to the `k`-th panel of `γ`. -/
theorem alcoves_mem_panelAt (γ : cs.CombinatorialGallery n) (k : Fin n) :
    γ.alcoves k.castSucc ∈ γ.panelAt k ∧ γ.alcoves k.succ ∈ γ.panelAt k :=
  ⟨Or.inl rfl, γ.step_eq k⟩

/-- The reflection across the wall containing the `k`-th panel of `γ`. -/
@[expose] def wallReflectionAt (γ : cs.CombinatorialGallery n) (k : Fin n) : W :=
  cs.panelReflection (γ.alcoves k.castSucc) (γ.panelType k)

/-- Definitional unfolding of `CombinatorialGallery.wallReflectionAt`. -/
theorem wallReflectionAt_def (γ : cs.CombinatorialGallery n) (k : Fin n) :
    γ.wallReflectionAt k = cs.panelReflection (γ.alcoves k.castSucc) (γ.panelType k) := by rfl

/-- A gallery `γ` has a fold at panel `k` if `cₖ₊₁ = cₖ`. -/
@[expose] def HasFoldAt (γ : cs.CombinatorialGallery n) (k : Fin n) : Prop :=
  γ.alcoves k.succ = γ.alcoves k.castSucc

/-- Characterization of having a fold at index `k`. -/
@[simp]
theorem hasFoldAt_iff (γ : cs.CombinatorialGallery n) (k : Fin n) :
    γ.HasFoldAt k ↔ γ.alcoves k.succ = γ.alcoves k.castSucc := by rfl

/-- A gallery is folded (stammering) if it has a fold at some panel. -/
@[expose] def IsFolded (γ : cs.CombinatorialGallery n) : Prop :=
  ∃ k : Fin n, γ.HasFoldAt k

/-- A gallery is unfolded (non-stammering) if it has no folds. -/
@[expose] def IsUnfolded (γ : cs.CombinatorialGallery n) : Prop :=
  ∀ k : Fin n, ¬γ.HasFoldAt k

/-- A gallery is unfolded if and only if it is not folded. -/
theorem isUnfolded_iff_not_isFolded (γ : cs.CombinatorialGallery n) :
    γ.IsUnfolded ↔ ¬γ.IsFolded := by
  simp [IsUnfolded, IsFolded]

/-- The fold set `F(γ)` of indices where `γ` has a fold. -/
@[expose] def foldSet (γ : cs.CombinatorialGallery n) : Set (Fin n) :=
  {k | γ.HasFoldAt k}

/-- Membership characterization for `CombinatorialGallery.foldSet`. -/
@[simp]
theorem mem_foldSet_iff (γ : cs.CombinatorialGallery n) (k : Fin n) :
    k ∈ γ.foldSet ↔ γ.HasFoldAt k := by rfl

/-- A gallery `γ` is minimal if no strictly shorter gallery has the same start and end alcoves. -/
@[expose] def IsMinimal (γ : cs.CombinatorialGallery n) : Prop :=
  ∀ (m : ℕ) (γ' : cs.CombinatorialGallery m),
    γ'.startAlcove = γ.startAlcove → γ'.endAlcove = γ.endAlcove → n ≤ m

/-- Left translation of a gallery by `g ∈ W`. -/
@[expose] def leftMul (g : W) (γ : cs.CombinatorialGallery n) : cs.CombinatorialGallery n where
  alcoves k := g * γ.alcoves k
  panelType := γ.panelType
  step_eq k := by
    rcases γ.step_eq k with h | h
    · exact Or.inl (congrArg (g * ·) h)
    · exact Or.inr (by rw [h, mul_assoc])

/-- Left translation multiplies each alcove on the left by `g`. -/
@[simp]
theorem leftMul_alcoves (g : W) (γ : cs.CombinatorialGallery n) (k : Fin (n + 1)) :
    (γ.leftMul g).alcoves k = g * γ.alcoves k := by rfl

/-- Left translation preserves the panel-type sequence. -/
@[simp]
theorem leftMul_panelType (g : W) (γ : cs.CombinatorialGallery n) :
    (γ.leftMul g).panelType = γ.panelType := by rfl

/-- Left translation preserves `typeList`. -/
@[simp]
theorem typeList_leftMul (g : W) (γ : cs.CombinatorialGallery n) :
    (γ.leftMul g).typeList = γ.typeList := by rfl

/-- Left translation preserves `wordType`. -/
@[simp]
theorem wordType_leftMul (g : W) (γ : cs.CombinatorialGallery n) :
    (γ.leftMul g).wordType = γ.wordType := by rfl

/-- The unique unfolded gallery starting at `c₀` with panel-type word `ω`. -/
@[expose] def ofWord (c₀ : W) (ω : List B) : cs.CombinatorialGallery ω.length where
  alcoves k := c₀ * cs.wordProd (ω.take k.val)
  panelType k := ω[k.val]
  step_eq k := by
    right
    have htake : ω.take (k.val + 1) = ω.take k.val ++ [ω[k.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem k.isLt, Option.toList_some]
    change c₀ * cs.wordProd (ω.take (k.val + 1)) =
      c₀ * cs.wordProd (ω.take k.val) * cs.simple ω[k.val]
    rw [htake, cs.wordProd_append, cs.wordProd_singleton, mul_assoc]

/-- The starting alcove of `ofWord c₀ ω` is `c₀`. -/
@[simp]
theorem ofWord_startAlcove (c₀ : W) (ω : List B) :
    (ofWord (cs := cs) c₀ ω).startAlcove = c₀ := by
  simp [startAlcove_def, ofWord]

/-- The ending alcove of `ofWord c₀ ω` is `c₀ * cs.wordProd ω`. -/
@[simp]
theorem ofWord_endAlcove (c₀ : W) (ω : List B) :
    (ofWord (cs := cs) c₀ ω).endAlcove = c₀ * cs.wordProd ω := by
  simp [endAlcove_def, ofWord]

/-- The type list of `ofWord c₀ ω` is `ω`. -/
@[simp]
theorem ofWord_typeList (c₀ : W) (ω : List B) :
    (ofWord (cs := cs) c₀ ω).typeList = ω := by
  simp [typeList_def, ofWord]

/-- Every gallery `ofWord c₀ ω` is unfolded. -/
theorem ofWord_isUnfolded (c₀ : W) (ω : List B) :
    (ofWord (cs := cs) c₀ ω).IsUnfolded := by
  intro k hk
  rw [hasFoldAt_iff] at hk
  change c₀ * cs.wordProd (ω.take (k.val + 1)) = c₀ * cs.wordProd (ω.take k.val) at hk
  have htake : ω.take (k.val + 1) = ω.take k.val ++ [ω[k.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem k.isLt, Option.toList_some]
  rw [htake, cs.wordProd_append, cs.wordProd_singleton] at hk
  have h1 := mul_left_cancel hk
  have hs : cs.simple ω[k.val] = 1 :=
    mul_left_cancel (a := cs.wordProd (ω.take k.val)) (by simp at h1)
  exact cs.simple_ne_one ω[k.val] hs

/-! ### Footprint and subword endpoint characterization -/

/-- The list of panel types at unfolded steps among the first `m` steps of `γ`. -/
@[expose] noncomputable def unfoldedSubword (γ : cs.CombinatorialGallery n) :
    (m : ℕ) → m ≤ n → List B
  | 0, _ => []
  | m + 1, hm =>
    let := Classical.dec (γ.HasFoldAt ⟨m, hm⟩)
    if γ.HasFoldAt ⟨m, hm⟩ then
      γ.unfoldedSubword m (Nat.le_of_succ_le hm)
    else
      γ.unfoldedSubword m (Nat.le_of_succ_le hm) ++ [γ.panelType ⟨m, hm⟩]

/-- The footprint word of a gallery, obtained by deleting all folded panels. -/
@[expose] noncomputable def footprintWord (γ : cs.CombinatorialGallery n) : List B :=
  γ.unfoldedSubword n le_rfl

/-- The footprint gallery `ft(γ)`, obtained by deleting all folded pairs `(p_i, c_i)`. -/
@[expose] noncomputable def footprint (γ : cs.CombinatorialGallery n) :
    cs.CombinatorialGallery γ.footprintWord.length :=
  ofWord (cs := cs) γ.startAlcove γ.footprintWord

private theorem typeList_take_succ (γ : cs.CombinatorialGallery n) {m : ℕ} (hm : m < n) :
    γ.typeList.take (m + 1) = γ.typeList.take m ++ [γ.panelType ⟨m, hm⟩] := by
  have hm' : m < γ.typeList.length := by simpa [length_typeList] using hm
  rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some]
  simp [typeList_def]

private theorem unfoldedSubword_sublist (γ : cs.CombinatorialGallery n) :
    ∀ (m : ℕ) (hm : m ≤ n), (γ.unfoldedSubword m hm).Sublist (γ.typeList.take m)
  | 0, _ => by simp [unfoldedSubword]
  | m + 1, hm => by
    rw [γ.typeList_take_succ hm, unfoldedSubword]
    split_ifs
    · exact (γ.unfoldedSubword_sublist m (Nat.le_of_succ_le hm)).trans
        (List.sublist_append_left _ _)
    · exact (γ.unfoldedSubword_sublist m (Nat.le_of_succ_le hm)).append
        (List.Sublist.refl _)

/-- The footprint word of `γ` is a subword of `γ.typeList`. -/
theorem footprintWord_sublist_typeList (γ : cs.CombinatorialGallery n) :
    γ.footprintWord.Sublist γ.typeList := by
  have h := γ.unfoldedSubword_sublist n le_rfl
  have ht : γ.typeList.take n = γ.typeList :=
    List.take_of_length_le (by simp [length_typeList])
  rwa [ht] at h

private theorem alcoves_eq_start_mul_unfoldedSubword (γ : cs.CombinatorialGallery n) :
    ∀ (m : ℕ) (hm : m ≤ n),
      γ.alcoves ⟨m, Nat.lt_succ_of_le hm⟩ = γ.startAlcove * cs.wordProd (γ.unfoldedSubword m hm)
  | 0, _ => by simp [startAlcove_def, unfoldedSubword]
  | m + 1, hm => by
    have ih := γ.alcoves_eq_start_mul_unfoldedSubword m (Nat.le_of_succ_le hm)
    have hstep := γ.step_eq ⟨m, hm⟩
    have hsucc : (⟨m, hm⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
    have hcast : (⟨m, hm⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
    rw [unfoldedSubword]
    split_ifs with hfold
    · rw [hasFoldAt_iff, hsucc, hcast] at hfold
      exact hfold.trans ih
    · rcases hstep with h | h
      · exact absurd h hfold
      · rw [hsucc, hcast] at h
        rw [h, ih, cs.wordProd_append, cs.wordProd_singleton, mul_assoc]

/-- The endpoint of a gallery equals its start alcove times the word product of its footprint. -/
theorem endAlcove_eq_startAlcove_mul_footprintWord (γ : cs.CombinatorialGallery n) :
    γ.endAlcove = γ.startAlcove * cs.wordProd γ.footprintWord := by
  simpa [endAlcove_def, Fin.last, footprintWord] using
    γ.alcoves_eq_start_mul_unfoldedSubword n le_rfl

/-- The footprint gallery starts at the same alcove as `γ`. -/
theorem footprint_startAlcove (γ : cs.CombinatorialGallery n) :
    γ.footprint.startAlcove = γ.startAlcove :=
  ofWord_startAlcove _ _

/-- The footprint gallery ends at the same alcove as `γ`. -/
theorem footprint_endAlcove (γ : cs.CombinatorialGallery n) :
    γ.footprint.endAlcove = γ.endAlcove := by
  rw [footprint, ofWord_endAlcove, ← γ.endAlcove_eq_startAlcove_mul_footprintWord]

/-- The footprint gallery is unfolded. -/
theorem footprint_isUnfolded (γ : cs.CombinatorialGallery n) :
    γ.footprint.IsUnfolded :=
  ofWord_isUnfolded _ _

private theorem unfoldedSubword_eq_take_of_isUnfolded (γ : cs.CombinatorialGallery n)
    (hu : γ.IsUnfolded) :
    ∀ (m : ℕ) (hm : m ≤ n), γ.unfoldedSubword m hm = γ.typeList.take m
  | 0, _ => by simp [unfoldedSubword]
  | m + 1, hm => by
    rw [γ.typeList_take_succ hm, unfoldedSubword]
    split_ifs with hfold
    · exact absurd hfold (hu ⟨m, hm⟩)
    · rw [γ.unfoldedSubword_eq_take_of_isUnfolded hu m (Nat.le_of_succ_le hm)]

/-- For an unfolded gallery `γ`, the footprint word coincides with `γ.typeList`. -/
theorem footprintWord_eq_typeList_of_isUnfolded {γ : cs.CombinatorialGallery n}
    (hu : γ.IsUnfolded) : γ.footprintWord = γ.typeList := by
  have h := γ.unfoldedSubword_eq_take_of_isUnfolded hu n le_rfl
  have ht : γ.typeList.take n = γ.typeList :=
    List.take_of_length_le (by simp [length_typeList])
  rwa [ht] at h

/-- For an unfolded gallery `γ`, `γ.endAlcove = γ.startAlcove * γ.wordType`. -/
theorem endAlcove_eq_of_isUnfolded {γ : cs.CombinatorialGallery n} (hu : γ.IsUnfolded) :
    γ.endAlcove = γ.startAlcove * γ.wordType := by
  rw [γ.endAlcove_eq_startAlcove_mul_footprintWord, γ.footprintWord_eq_typeList_of_isUnfolded hu,
    wordType_def]

/-- The Coxeter distance `ℓ(c₀⁻¹ * cₙ)` is at most the gallery length `n`. -/
theorem length_inv_mul_endAlcove_le (γ : cs.CombinatorialGallery n) :
    cs.length (γ.startAlcove⁻¹ * γ.endAlcove) ≤ n := by
  have h1 : γ.startAlcove⁻¹ * γ.endAlcove = cs.wordProd γ.footprintWord := by
    rw [γ.endAlcove_eq_startAlcove_mul_footprintWord, inv_mul_cancel_left]
  rw [h1]
  exact (cs.length_wordProd_le γ.footprintWord).trans
    (γ.footprintWord_sublist_typeList.length_le.trans (by simp [length_typeList]))

/-- A gallery of length `n` is minimal if and only if `ℓ(c₀⁻¹ * cₙ) = n`. -/
theorem isMinimal_iff (γ : cs.CombinatorialGallery n) :
    γ.IsMinimal ↔ cs.length (γ.startAlcove⁻¹ * γ.endAlcove) = n := by
  constructor
  · intro hmin
    refine le_antisymm γ.length_inv_mul_endAlcove_le ?_
    obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced (γ.startAlcove⁻¹ * γ.endAlcove)
    have hle := hmin ω.length (ofWord (cs := cs) γ.startAlcove ω)
      (ofWord_startAlcove _ _) (by rw [ofWord_endAlcove, ← hprod, mul_inv_cancel_left])
    rw [← hred.eq, ← hprod] at hle
    exact hle
  · intro hlen m γ' hstart hend
    rw [← hlen, ← hstart, ← hend]
    exact γ'.length_inv_mul_endAlcove_le

private theorem unfoldedSubword_length_le_and_lt {γ : cs.CombinatorialGallery n} {k : Fin n}
    (hk : γ.HasFoldAt k) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (k.val < m → (γ.unfoldedSubword m hm).length < m) ∧
      (γ.unfoldedSubword m hm).length ≤ m
  | 0, _ => ⟨fun h ↦ absurd h (Nat.not_lt_zero _), by simp [unfoldedSubword]⟩
  | m + 1, hm => by
    have ⟨ihlt, ihle⟩ := unfoldedSubword_length_le_and_lt hk m (Nat.le_of_succ_le hm)
    rw [unfoldedSubword]
    split_ifs with hf
    · exact ⟨fun _ ↦ Nat.lt_succ_of_le ihle, Nat.le_succ_of_le ihle⟩
    · constructor
      · intro hkm
        have hne : k.val ≠ m := by
          intro heq
          exact hf ((Fin.ext heq.symm : (⟨m, hm⟩ : Fin n) = k) ▸ hk)
        simpa using Nat.succ_lt_succ (ihlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hkm) hne))
      · simpa using Nat.succ_le_succ ihle

/-- Every minimal gallery is unfolded. -/
theorem IsMinimal.isUnfolded {γ : cs.CombinatorialGallery n} (hmin : γ.IsMinimal) :
    γ.IsUnfolded := by
  intro k hk
  have hlt : γ.footprintWord.length < n :=
    (unfoldedSubword_length_le_and_lt hk n le_rfl).1 k.isLt
  have hle := hmin γ.footprintWord.length γ.footprint γ.footprint_startAlcove γ.footprint_endAlcove
  exact absurd hle (Nat.not_le_of_gt hlt)

/-- The type list of a minimal gallery is a reduced word. -/
theorem IsMinimal.isReduced_typeList {γ : cs.CombinatorialGallery n} (hmin : γ.IsMinimal) :
    cs.IsReduced γ.typeList := by
  rw [IsReduced, length_typeList]
  have h := (γ.isMinimal_iff).mp hmin
  rw [γ.endAlcove_eq_of_isUnfolded hmin.isUnfolded, inv_mul_cancel_left, wordType_def] at h
  exact h

/-- A gallery `ofWord c₀ ω` attached to a reduced word `ω` is minimal. -/
theorem ofWord_isMinimal_of_isReduced {c₀ : W} {ω : List B} (hω : cs.IsReduced ω) :
    (ofWord (cs := cs) c₀ ω).IsMinimal := by
  rw [isMinimal_iff, ofWord_startAlcove, ofWord_endAlcove, inv_mul_cancel_left]
  exact hω.eq

/-! ### Folding and unfolding operations -/

/-- The folding (or unfolding) `γⁱ` of a gallery `γ` at panel `i`, reflecting the tail
`cᵢ₊₁, …, cₙ` across the wall containing the `i`-th panel of `γ`. -/
@[expose] def foldAt (γ : cs.CombinatorialGallery n) (i : Fin n) : cs.CombinatorialGallery n where
  alcoves k := if k.val ≤ i.val then γ.alcoves k else γ.wallReflectionAt i * γ.alcoves k
  panelType := γ.panelType
  step_eq k := by
    by_cases hki : k.val < i.val
    · -- Step 1: Before panel `i`, neither `cₖ` nor `cₖ₊₁` is reflected.
      have h1 : k.castSucc.val ≤ i.val := Nat.le_of_lt hki
      have h2 : k.succ.val ≤ i.val := hki
      simp only [h1, h2, ↓reduceIte]
      exact γ.step_eq k
    · by_cases heq : k = i
      · -- Step 2: At panel `i`, folding swaps crossing and staying at `cᵢ`.
        subst heq
        have h1 : k.castSucc.val ≤ k.val := le_rfl
        have h2 : ¬(k.succ.val ≤ k.val) := Nat.not_succ_le_self k.val
        simp only [h1, h2, ↓reduceIte]
        rcases γ.step_eq k with h | h
        · right
          rw [h, wallReflectionAt_def, cs.panelReflection_mul_left]
        · left
          rw [h, wallReflectionAt_def, cs.panelReflection_mul_right]
      · -- Step 3: After panel `i`, both endpoints are multiplied on the left by `rᵢ`.
        have hgt : i.val < k.val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hki) (fun h ↦ heq (Fin.ext h.symm))
        have h1 : ¬(k.castSucc.val ≤ i.val) := Nat.not_le_of_gt hgt
        have h2 : ¬(k.succ.val ≤ i.val) := Nat.not_le_of_gt (Nat.lt_succ_of_lt hgt)
        simp only [h1, h2, ↓reduceIte]
        rcases γ.step_eq k with h | h
        · exact Or.inl (congrArg (γ.wallReflectionAt i * ·) h)
        · exact Or.inr (by rw [h, mul_assoc])

/-- Explicit formula for the alcoves of `γ.foldAt i`. -/
theorem foldAt_alcoves (γ : cs.CombinatorialGallery n) (i : Fin n) (k : Fin (n + 1)) :
    (γ.foldAt i).alcoves k =
      if k.val ≤ i.val then γ.alcoves k else γ.wallReflectionAt i * γ.alcoves k := by rfl

/-- Single-panel folding preserves `panelType`. -/
@[simp]
theorem foldAt_panelType (γ : cs.CombinatorialGallery n) (i : Fin n) :
    (γ.foldAt i).panelType = γ.panelType := by rfl

/-- Folding or unfolding does not change the type of a gallery (Graeber–Schwer, Lemma 4.16). -/
@[simp]
theorem typeList_foldAt (γ : cs.CombinatorialGallery n) (i : Fin n) :
    (γ.foldAt i).typeList = γ.typeList := by rfl

/-- Folding or unfolding does not change the `(W, S)`-type `τ(γ)` (Graeber–Schwer, Lemma 4.16). -/
@[simp]
theorem wordType_foldAt (γ : cs.CombinatorialGallery n) (i : Fin n) :
    (γ.foldAt i).wordType = γ.wordType := by rfl

/-- Single-panel folding preserves the start alcove. -/
@[simp]
theorem startAlcove_foldAt (γ : cs.CombinatorialGallery n) (i : Fin n) :
    (γ.foldAt i).startAlcove = γ.startAlcove := by
  simp [startAlcove_def, foldAt_alcoves]

/-- Folding at panel `i` leaves wall reflections at panels `j ≤ i` unchanged. -/
theorem wallReflectionAt_foldAt_of_le (γ : cs.CombinatorialGallery n) {i j : Fin n}
    (h : j.val ≤ i.val) :
    (γ.foldAt i).wallReflectionAt j = γ.wallReflectionAt j := by
  simp [wallReflectionAt_def, foldAt_alcoves, h]

/-- Folding at panel `i` conjugates wall reflections at panels `j > i` by `rᵢ`. -/
theorem wallReflectionAt_foldAt_of_gt (γ : cs.CombinatorialGallery n) {i j : Fin n}
    (h : i.val < j.val) :
    (γ.foldAt i).wallReflectionAt j =
      γ.wallReflectionAt i * γ.wallReflectionAt j * (γ.wallReflectionAt i)⁻¹ := by
  have hnot : ¬(j.val ≤ i.val) := Nat.not_le_of_gt h
  simp [wallReflectionAt_def, foldAt_alcoves, hnot, cs.panelReflection_left_mul]

/-- Folding at a panel twice returns the original gallery: `(γⁱ)ⁱ = γ`
(Graeber–Schwer, Lemma 4.16). -/
@[simp]
theorem foldAt_foldAt (γ : cs.CombinatorialGallery n) (i : Fin n) :
    (γ.foldAt i).foldAt i = γ := by
  ext k
  · rw [foldAt_alcoves, foldAt_alcoves, wallReflectionAt_foldAt_of_le γ le_rfl]
    split_ifs with h
    · rfl
    · rw [← mul_assoc, wallReflectionAt_def, cs.panelReflection_mul_self, one_mul]
  · rfl

/-- Foldings at any two panels commute: `(γⁱ)ʲ = (γʲ)ⁱ` (Graeber–Schwer, Lemma 4.17). -/
theorem foldAt_comm (γ : cs.CombinatorialGallery n) (i j : Fin n) :
    (γ.foldAt i).foldAt j = (γ.foldAt j).foldAt i := by
  -- Step 1: Reduce by symmetry to the strictly ordered case `a < b`.
  suffices hlt : ∀ {a b : Fin n}, a.val < b.val →
      (γ.foldAt a).foldAt b = (γ.foldAt b).foldAt a by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hlt h
    · rw [Fin.ext h]
    · exact (hlt h).symm
  intro a b hab
  ext k
  · -- Step 2: Compare the `k`-th alcove in the regions `k ≤ a`, `a < k ≤ b`, and `b < k`.
    rw [foldAt_alcoves, foldAt_alcoves, foldAt_alcoves, foldAt_alcoves,
      wallReflectionAt_foldAt_of_gt γ hab, wallReflectionAt_foldAt_of_le γ (Nat.le_of_lt hab)]
    by_cases hka : k.val ≤ a.val
    · have hkb : k.val ≤ b.val := hka.trans (Nat.le_of_lt hab)
      simp [hka, hkb]
    · by_cases hkb : k.val ≤ b.val
      · simp [hka, hkb]
      · simp only [hka, hkb, ↓reduceIte]
        rw [wallReflectionAt_def, cs.inv_panelReflection]
        have hself := cs.panelReflection_mul_self (γ.alcoves a.castSucc) (γ.panelType a)
        calc
          γ.wallReflectionAt a * γ.wallReflectionAt b * γ.wallReflectionAt a *
              (γ.wallReflectionAt a * γ.alcoves k)
              = γ.wallReflectionAt a * γ.wallReflectionAt b *
                  (γ.wallReflectionAt a * γ.wallReflectionAt a) * γ.alcoves k := by
                simp only [mul_assoc]
          _ = γ.wallReflectionAt a * γ.wallReflectionAt b * γ.alcoves k := by
                rw [wallReflectionAt_def, hself, mul_one]
          _ = γ.wallReflectionAt a * (γ.wallReflectionAt b * γ.alcoves k) := by
                simp only [mul_assoc]
  · rfl

/-- Folding at panel `i` toggles whether `γ` has a fold at `i`. -/
theorem hasFoldAt_foldAt_self (γ : cs.CombinatorialGallery n) (i : Fin n) :
    (γ.foldAt i).HasFoldAt i ↔ ¬γ.HasFoldAt i := by
  have h1 : i.castSucc.val ≤ i.val := le_rfl
  have h2 : ¬(i.succ.val ≤ i.val) := Nat.not_succ_le_self i.val
  have hne : cs.simple (γ.panelType i) ≠ 1 := cs.simple_ne_one (γ.panelType i)
  simp only [hasFoldAt_iff, foldAt_alcoves, h1, h2, ↓reduceIte]
  rcases γ.step_eq i with h | h
  · rw [h, wallReflectionAt_def, cs.panelReflection_mul_left]
    constructor
    · intro heq
      exact absurd (mul_left_cancel (a := γ.alcoves i.castSucc) (by simp at heq)) hne
    · intro hn
      exact absurd rfl hn
  · rw [h, wallReflectionAt_def, cs.panelReflection_mul_right]
    constructor
    · intro _ heq
      exact absurd (mul_left_cancel (a := γ.alcoves i.castSucc) (by simp at heq)) hne
    · intro _
      rfl

/-- Folding at panel `i` leaves fold status at every other panel `k ≠ i` unchanged. -/
theorem hasFoldAt_foldAt_of_ne (γ : cs.CombinatorialGallery n) {i k : Fin n} (hne : k ≠ i) :
    (γ.foldAt i).HasFoldAt k ↔ γ.HasFoldAt k := by
  simp only [hasFoldAt_iff, foldAt_alcoves]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have h1 : k.castSucc.val ≤ i.val := Nat.le_of_lt hlt
    have h2 : k.succ.val ≤ i.val := hlt
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬(k.castSucc.val ≤ i.val) := Nat.not_le_of_gt hgt
    have h2 : ¬(k.succ.val ≤ i.val) := Nat.not_le_of_gt (Nat.lt_succ_of_lt hgt)
    simp only [h1, h2, ↓reduceIte]
    exact mul_left_cancel_iff

/-- Simultaneous folding `γ^J` of a gallery `γ` along a finite set of panel indices `J`,
well-defined because single-panel foldings commute pairwise. -/
@[expose] def foldSetOp (γ : cs.CombinatorialGallery n) (J : Finset (Fin n)) :
    cs.CombinatorialGallery n :=
  (J.sort (· ≤ ·)).foldl (fun acc i ↦ acc.foldAt i) γ

private theorem foldl_foldAt_comm_head (γ : cs.CombinatorialGallery n) (a : Fin n)
    (l : List (Fin n)) :
    l.foldl (fun acc i ↦ acc.foldAt i) (γ.foldAt a) =
      (l.foldl (fun acc i ↦ acc.foldAt i) γ).foldAt a := by
  induction l generalizing γ with
  | nil => rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rw [foldAt_comm γ a b, ih]

private theorem foldl_foldAt_perm {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂)
    (γ : cs.CombinatorialGallery n) :
    l₁.foldl (fun acc i ↦ acc.foldAt i) γ = l₂.foldl (fun acc i ↦ acc.foldAt i) γ := by
  induction hp generalizing γ with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih _
  | swap x y l => simp only [List.foldl_cons, foldAt_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ).trans (ih₂ γ)

/-- Folding along the empty set leaves `γ` unchanged. -/
@[simp]
theorem foldSetOp_empty (γ : cs.CombinatorialGallery n) :
    γ.foldSetOp ∅ = γ := by
  simp [foldSetOp]

/-- Inserting an index `i ∉ J` into a fold subset applies `foldAt i` after `foldSetOp J`. -/
theorem foldSetOp_insert (γ : cs.CombinatorialGallery n) {i : Fin n} {J : Finset (Fin n)}
    (hi : i ∉ J) :
    γ.foldSetOp (insert i J) = (γ.foldSetOp J).foldAt i := by
  have hperm : ((insert i J).sort (· ≤ ·)).Perm (i :: J.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr ?_
    · rw [List.nodup_cons]
      exact ⟨by simpa [Finset.mem_sort] using hi, Finset.sort_nodup _ _⟩
    · intro x
      simp [Finset.mem_sort]
  rw [foldSetOp, foldl_foldAt_perm hperm, List.foldl_cons, foldl_foldAt_comm_head, ← foldSetOp]

/-- Simultaneous folding preserves `panelType`. -/
@[simp]
theorem panelType_foldSetOp (γ : cs.CombinatorialGallery n) (J : Finset (Fin n)) :
    (γ.foldSetOp J).panelType = γ.panelType := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [foldSetOp_insert γ ha, foldAt_panelType, ih]

/-- Simultaneous folding preserves `typeList`. -/
@[simp]
theorem typeList_foldSetOp (γ : cs.CombinatorialGallery n) (J : Finset (Fin n)) :
    (γ.foldSetOp J).typeList = γ.typeList := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [foldSetOp_insert γ ha, typeList_foldAt, ih]

/-- Simultaneous folding preserves `wordType`. -/
@[simp]
theorem wordType_foldSetOp (γ : cs.CombinatorialGallery n) (J : Finset (Fin n)) :
    (γ.foldSetOp J).wordType = γ.wordType := by
  simp [wordType_def]

/-- Simultaneous folding preserves `startAlcove`. -/
@[simp]
theorem startAlcove_foldSetOp (γ : cs.CombinatorialGallery n) (J : Finset (Fin n)) :
    (γ.foldSetOp J).startAlcove = γ.startAlcove := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [foldSetOp_insert γ ha, startAlcove_foldAt, ih]

/-- Folding along `J` toggles fold status at precisely the indices `k ∈ J`. -/
theorem hasFoldAt_foldSetOp (γ : cs.CombinatorialGallery n) (J : Finset (Fin n)) (k : Fin n) :
    (γ.foldSetOp J).HasFoldAt k ↔ (k ∈ J ↔ ¬γ.HasFoldAt k) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [foldSetOp_insert γ ha]
    by_cases hka : k = a
    · subst hka
      rw [hasFoldAt_foldAt_self, ih]
      simp [ha]
    · rw [hasFoldAt_foldAt_of_ne _ hka, ih]
      simp [hka]

/-- Every gallery can be unfolded by folding along a subset `J`, preserving its `(W, S)`-type
(Graeber–Schwer, Corollary of Lemmas 4.16–4.17). -/
theorem exists_foldSetOp_isUnfolded (γ : cs.CombinatorialGallery n) :
    ∃ J : Finset (Fin n), (γ.foldSetOp J).IsUnfolded ∧ (γ.foldSetOp J).wordType = γ.wordType := by
  classical
  refine ⟨Finset.univ.filter (fun k ↦ γ.HasFoldAt k), ?_, wordType_foldSetOp γ _⟩
  intro k
  rw [hasFoldAt_foldSetOp]
  simp

private theorem unfoldedSubword_foldSetOp_of_isUnfolded {γ : cs.CombinatorialGallery n}
    (hu : γ.IsUnfolded) (J : Finset (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (γ.foldSetOp J).unfoldedSubword m hm =
        (((List.finRange n).take m).filter (fun k ↦ decide (k ∉ J))).map γ.panelType
  | 0, _ => by simp [unfoldedSubword]
  | m + 1, hm => by
    have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
      have hm' : m < (List.finRange n).length := by simpa using hm
      rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some]
      simp
    have hfold : (γ.foldSetOp J).HasFoldAt ⟨m, hm⟩ ↔ (⟨m, hm⟩ : Fin n) ∈ J := by
      rw [hasFoldAt_foldSetOp]
      exact ⟨fun h ↦ h.mpr (hu ⟨m, hm⟩), fun h ↦ ⟨fun _ ↦ hu ⟨m, hm⟩, fun _ ↦ h⟩⟩
    rw [unfoldedSubword, htake, List.filter_append, List.map_append,
      unfoldedSubword_foldSetOp_of_isUnfolded hu J m (Nat.le_of_succ_le hm)]
    split_ifs with hf
    · have hmem : (⟨m, hm⟩ : Fin n) ∈ J := hfold.mp hf
      simp [hmem]
    · have hmem : (⟨m, hm⟩ : Fin n) ∉ J := mt hfold.mpr hf
      simp [hmem, panelType_foldSetOp]

/-- The footprint word of a folding `γ^J` of an unfolded gallery `γ` is obtained by deleting the
indices in `J` from `γ.typeList`. -/
theorem footprintWord_foldSetOp_of_isUnfolded {γ : cs.CombinatorialGallery n}
    (hu : γ.IsUnfolded) (J : Finset (Fin n)) :
    (γ.foldSetOp J).footprintWord =
      ((List.finRange n).filter (fun k ↦ decide (k ∉ J))).map γ.panelType := by
  have h := unfoldedSubword_foldSetOp_of_isUnfolded hu J n le_rfl
  rw [footprintWord, h]
  have ht : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  rw [ht]

private theorem exists_finset_filter_map_eq {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α) {σ : List α}, σ.Sublist (List.ofFn f) →
      ∃ J : Finset (Fin n), ((List.finRange n).filter (fun k ↦ decide (k ∉ J))).map f = σ
  | 0, f, σ, hσ => by
    rw [List.ofFn_zero] at hσ
    cases hσ
    exact ⟨∅, by simp⟩
  | n + 1, f, σ, hσ => by
    rw [List.ofFn_succ] at hσ
    cases hσ with
    | cons _ hsub =>
      obtain ⟨J, hJ⟩ := exists_finset_filter_map_eq (fun k : Fin n ↦ f k.succ) hsub
      let J' : Finset (Fin (n + 1)) := insert 0 (J.map ⟨Fin.succ, Fin.succ_injective _⟩)
      refine ⟨J', ?_⟩
      rw [List.finRange_succ, List.filter_cons]
      have h0 : decide ((0 : Fin (n + 1)) ∉ J') = false := by simp [J']
      simp only [h0, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
      simpa [J', Function.comp_def] using hJ
    | cons_cons _ hsub =>
      obtain ⟨J, hJ⟩ := exists_finset_filter_map_eq (fun k : Fin n ↦ f k.succ) hsub
      let J' : Finset (Fin (n + 1)) := J.map ⟨Fin.succ, Fin.succ_injective _⟩
      refine ⟨J', ?_⟩
      rw [List.finRange_succ, List.filter_cons]
      have h0 : decide ((0 : Fin (n + 1)) ∉ J') = true := by simp [J']
      simp only [h0, ↓reduceIte, List.map_cons, List.filter_map, List.map_map]
      simpa [J', Function.comp_def] using congrArg (f 0 :: ·) hJ

/-- Every subword of the type of an unfolded gallery `γ` arises as the footprint word of some
folding `γ^J`. -/
theorem exists_foldSetOp_footprintWord_eq_of_isUnfolded {γ : cs.CombinatorialGallery n}
    (hu : γ.IsUnfolded) {σ : List B} (hσ : σ.Sublist γ.typeList) :
    ∃ J : Finset (Fin n), (γ.foldSetOp J).footprintWord = σ := by
  obtain ⟨J, hJ⟩ := exists_finset_filter_map_eq γ.panelType (by simpa [typeList_def] using hσ)
  exact ⟨J, (footprintWord_foldSetOp_of_isUnfolded hu J).trans hJ⟩

end CombinatorialGallery

/-! ### Trivial shadows and Bruhat intervals -/

/-- `cs.ReachesByFold w x` holds if there exists a minimal gallery `γ` from `1` to `w` and a
folding `γ^J` whose end alcove is `x` (written `w ⇀ x`). -/
@[expose] def ReachesByFold (w x : W) : Prop :=
  ∃ (n : ℕ) (γ : cs.CombinatorialGallery n),
    γ.IsMinimal ∧ γ.startAlcove = 1 ∧ γ.endAlcove = w ∧
      ∃ J : Finset (Fin n), (γ.foldSetOp J).endAlcove = x

/-- The (trivial) shadow `Sh(w)` of `w ∈ W`: the set of all alcoves reachable by folding a minimal
gallery from `1` to `w`. -/
@[expose] def trivialShadow (w : W) : Set W :=
  {x | cs.ReachesByFold w x}

/-- Membership characterization for `CoxeterSystem.trivialShadow`. -/
theorem mem_trivialShadow_iff {w x : W} :
    x ∈ cs.trivialShadow w ↔ cs.ReachesByFold w x := by rfl

private theorem wordProd_typeList_eq_of_isMinimal {n : ℕ} {γ : cs.CombinatorialGallery n}
    (hmin : γ.IsMinimal) (hstart : γ.startAlcove = 1) {w : W} (hend : γ.endAlcove = w) :
    cs.wordProd γ.typeList = w := by
  have h := γ.endAlcove_eq_of_isUnfolded hmin.isUnfolded
  rw [hstart, one_mul, CombinatorialGallery.wordType_def] at h
  exact h.symm.trans hend

private theorem exists_foldSetOp_endAlcove_of_bruhatLE {n : ℕ} {γ : cs.CombinatorialGallery n}
    (hmin : γ.IsMinimal) (hstart : γ.startAlcove = 1) {w x : W} (hend : γ.endAlcove = w)
    (hle : cs.BruhatLE x w) :
    ∃ J : Finset (Fin n), (γ.foldSetOp J).endAlcove = x := by
  have hprod := cs.wordProd_typeList_eq_of_isMinimal hmin hstart hend
  rw [← hprod, cs.bruhatLE_iff_exists_sublist_wordProd_eq hmin.isReduced_typeList] at hle
  rcases hle with ⟨σ, hσ, hσx⟩
  obtain ⟨J, hJ⟩ :=
    CombinatorialGallery.exists_foldSetOp_footprintWord_eq_of_isUnfolded hmin.isUnfolded hσ
  refine ⟨J, ?_⟩
  rw [CombinatorialGallery.endAlcove_eq_startAlcove_mul_footprintWord,
    CombinatorialGallery.startAlcove_foldSetOp, hstart, one_mul, hJ, hσx]

/-- An alcove `x` lies in the trivial shadow of `w` if and only if `x ≤ w` in the Bruhat order
(Graeber–Schwer, Chapter 5 / Theorem 7.1). -/
theorem mem_trivialShadow_iff_bruhatLE {w x : W} :
    x ∈ cs.trivialShadow w ↔ cs.BruhatLE x w := by
  constructor
  · -- Step 1: A folding `γ^J` of a minimal gallery from `1` to `w` ends at a subword of
    -- `γ.typeList`.
    rintro ⟨n, γ, hmin, hstart, hend, J, hJ⟩
    have hprod := cs.wordProd_typeList_eq_of_isMinimal hmin hstart hend
    rw [← hprod, cs.bruhatLE_iff_exists_sublist_wordProd_eq hmin.isReduced_typeList]
    refine ⟨(γ.foldSetOp J).footprintWord, ?_, ?_⟩
    · simpa [CombinatorialGallery.typeList_foldSetOp] using
        (γ.foldSetOp J).footprintWord_sublist_typeList
    · have := (γ.foldSetOp J).endAlcove_eq_startAlcove_mul_footprintWord
      rw [CombinatorialGallery.startAlcove_foldSetOp, hstart, one_mul, hJ] at this
      exact this.symm
  · -- Step 2: Realize any `x ≤ w` by folding the canonical minimal gallery of a reduced word.
    intro hle
    obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
    let γ := CombinatorialGallery.ofWord (cs := cs) 1 ω
    have hmin : γ.IsMinimal := CombinatorialGallery.ofWord_isMinimal_of_isReduced hred
    have hstart : γ.startAlcove = 1 := CombinatorialGallery.ofWord_startAlcove _ _
    have hend : γ.endAlcove = w := by rw [CombinatorialGallery.ofWord_endAlcove, one_mul, ← hprod]
    obtain ⟨J, hJ⟩ := cs.exists_foldSetOp_endAlcove_of_bruhatLE hmin hstart hend hle
    exact ⟨ω.length, γ, hmin, hstart, hend, J, hJ⟩

/-- Independence of minimal gallery: `x ∈ Sh(w)` if and only if for *every* minimal gallery `γ`
from `1` to `w`, some folding `γ^J` ends at `x`. -/
theorem mem_trivialShadow_iff_forall_minimal {w x : W} :
    x ∈ cs.trivialShadow w ↔
      ∀ (n : ℕ) (γ : cs.CombinatorialGallery n),
        γ.IsMinimal → γ.startAlcove = 1 → γ.endAlcove = w →
          ∃ J : Finset (Fin n), (γ.foldSetOp J).endAlcove = x := by
  constructor
  · intro hx n γ hmin hstart hend
    exact cs.exists_foldSetOp_endAlcove_of_bruhatLE hmin hstart hend
      (cs.mem_trivialShadow_iff_bruhatLE.mp hx)
  · intro hall
    obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
    let γ := CombinatorialGallery.ofWord (cs := cs) 1 ω
    have hmin : γ.IsMinimal := CombinatorialGallery.ofWord_isMinimal_of_isReduced hred
    have hstart : γ.startAlcove = 1 := CombinatorialGallery.ofWord_startAlcove _ _
    have hend : γ.endAlcove = w := by rw [CombinatorialGallery.ofWord_endAlcove, one_mul, ← hprod]
    obtain ⟨J, hJ⟩ := hall ω.length γ hmin hstart hend
    exact ⟨ω.length, γ, hmin, hstart, hend, J, hJ⟩

/-- The trivial shadow of the identity alcove is `{1}`. -/
@[simp]
theorem trivialShadow_one : cs.trivialShadow 1 = {1} := by
  ext x
  rw [cs.mem_trivialShadow_iff_bruhatLE, cs.bruhatLE_one_iff, Set.mem_singleton_iff]

/-- The trivial shadow of a simple reflection `sᵢ` is `{1, sᵢ}`. -/
theorem trivialShadow_simple (i : B) : cs.trivialShadow (cs.simple i) = {1, cs.simple i} := by
  ext x
  rw [cs.mem_trivialShadow_iff_bruhatLE]
  have hred : cs.IsReduced [i] := by simp [IsReduced, cs.length_simple]
  have hprod : cs.wordProd [i] = cs.simple i := cs.wordProd_singleton i
  rw [← hprod, cs.bruhatLE_iff_exists_sublist_wordProd_eq hred]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [List.sublist_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact Or.inl cs.wordProd_nil
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨[], List.nil_sublist _, cs.wordProd_nil⟩
    · exact ⟨[i], List.Sublist.refl _, rfl⟩

/-- Recursive step formula for trivial shadows (corollary of Graeber–Schwer, Theorem 7.1):
if `¬cs.IsRightDescent w i` (i.e. `ℓ(w * s_i) = ℓ(w) + 1`), then
`Sh(w * s_i) = Sh(w) ∪ {u * s_i | u ∈ Sh(w)}`. -/
theorem trivialShadow_mul_simple {w : W} {i : B} (h : ¬cs.IsRightDescent w i) :
    cs.trivialShadow (w * cs.simple i) =
      cs.trivialShadow w ∪ (· * cs.simple i) '' cs.trivialShadow w := by
  ext x
  simp only [Set.mem_union, Set.mem_image, cs.mem_trivialShadow_iff_bruhatLE]
  -- Step 1: Append `i` to a reduced word `ω` for `w` to obtain a reduced word for `w * sᵢ`.
  obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
  have hred' : cs.IsReduced (ω ++ [i]) := by
    rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hprod, List.length_append,
      List.length_singleton, (cs.not_isRightDescent_iff).mp h, hprod, hred.eq]
  have hprod' : cs.wordProd (ω ++ [i]) = w * cs.simple i := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hprod]
  rw [← hprod', cs.bruhatLE_iff_exists_sublist_wordProd_eq hred']
  simp only [hprod, cs.bruhatLE_iff_exists_sublist_wordProd_eq hred]
  -- Step 2: Classify subwords of `ω ++ [i]` according to whether they retain the trailing `i`.
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [List.sublist_append_iff] at hσ
    rcases hσ with ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩
    rw [List.sublist_singleton] at hσ₂
    rcases hσ₂ with rfl | rfl
    · left
      exact ⟨σ₁, hσ₁, by simp⟩
    · right
      exact ⟨cs.wordProd σ₁, ⟨σ₁, hσ₁, rfl⟩, by rw [cs.wordProd_append, cs.wordProd_singleton]⟩
  · rintro (⟨σ, hσ, rfl⟩ | ⟨u, ⟨σ, hσ, rfl⟩, rfl⟩)
    · exact ⟨σ, hσ.trans (List.sublist_append_left _ _), rfl⟩
    · exact ⟨σ ++ [i], hσ.append (List.Sublist.refl _),
        by rw [cs.wordProd_append, cs.wordProd_singleton]⟩

/-- Left-descent symmetry of trivial shadows: if `s_i` is a left descent of `w`, then
`s_i * x ∈ Sh(w) ↔ x ∈ Sh(w)`. -/
theorem simple_mul_mem_trivialShadow_iff {w x : W} {i : B} (h : cs.IsLeftDescent w i) :
    cs.simple i * x ∈ cs.trivialShadow w ↔ x ∈ cs.trivialShadow w := by
  simp only [cs.mem_trivialShadow_iff_bruhatLE]
  constructor
  · intro hx
    simpa [← mul_assoc, cs.simple_mul_simple_self] using hx.simple_mul_of_isLeftDescent i h
  · intro hx
    exact hx.simple_mul_of_isLeftDescent i h

section NonVacuity

example :
    let cs := TauCeti.permCoxeterSystem 3
    let i₀ : Fin (3 - 1) := 0
    let i₁ : Fin (3 - 1) := 1
    let w := cs.simple i₀ * cs.simple i₁
    let γ := CombinatorialGallery.ofWord (cs := cs) 1 [i₀, i₁]
    cs.panelReflection 1 i₀ ≠ cs.panelReflection 1 i₁ ∧
      cs.wall (cs.panelReflection 1 i₀) ≠ cs.wall (cs.panelReflection 1 i₁) ∧
      γ.IsMinimal ∧
      (γ.foldAt ⟨0, by decide⟩).IsFolded ∧
      ((γ.foldAt ⟨0, by decide⟩).foldAt ⟨0, by decide⟩) = γ ∧
      cs.simple i₁ ∈ cs.trivialShadow w ∧
      w ∈ cs.trivialShadow (w * cs.simple i₀) := by
  let cs := TauCeti.permCoxeterSystem 3
  let i₀ : Fin (3 - 1) := 0
  let i₁ : Fin (3 - 1) := 1
  let w := cs.simple i₀ * cs.simple i₁
  let γ := CombinatorialGallery.ofWord (cs := cs) 1 [i₀, i₁]
  have hs₀ : cs.simple i₀ = Equiv.swap (0 : Fin 3) 1 := by
    rw [TauCeti.permCoxeterSystem_simple]
    have ha : TauCeti.BraidGroup.strand i₀ = 0 := by
      apply Fin.ext
      rw [TauCeti.BraidGroup.val_strand i₀]
      rfl
    have hb : TauCeti.BraidGroup.strandSucc i₀ = 1 := by
      apply Fin.ext
      rw [TauCeti.BraidGroup.val_strandSucc i₀]
      rfl
    rw [TauCeti.BraidGroup.transposition_eq_swap, ha, hb]
  have hs₁ : cs.simple i₁ = Equiv.swap (1 : Fin 3) 2 := by
    rw [TauCeti.permCoxeterSystem_simple]
    have ha : TauCeti.BraidGroup.strand i₁ = 1 := by
      apply Fin.ext
      rw [TauCeti.BraidGroup.val_strand i₁]
      rfl
    have hb : TauCeti.BraidGroup.strandSucc i₁ = 2 := by
      apply Fin.ext
      rw [TauCeti.BraidGroup.val_strandSucc i₁]
      rfl
    rw [TauCeti.BraidGroup.transposition_eq_swap, ha, hb]
  have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hrefl : cs.panelReflection 1 i₀ ≠ cs.panelReflection 1 i₁ := by
    simp only [panelReflection_def, one_mul, inv_one, mul_one, hs₀, hs₁]
    intro heq
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) heq
    simp [h12_0] at h0
  have hwall : cs.wall (cs.panelReflection 1 i₀) ≠ cs.wall (cs.panelReflection 1 i₁) := by
    intro heq
    exact hrefl (cs.wall_injective_on_reflections
      (cs.isReflection_panelReflection 1 i₀) (cs.isReflection_panelReflection 1 i₁) heq)
  have hw0 : w 0 = 1 := by
    simp [w, Equiv.Perm.mul_apply, hs₀, hs₁, h12_0]
  have hw2 : w 2 = 0 := by
    simp [w, Equiv.Perm.mul_apply, hs₀, hs₁]
  have hne1 : w ≠ 1 := by
    intro h1
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h1
    simp [hw0] at h0
  have hnes₀ : w ≠ cs.simple i₀ := by
    intro h0
    have h2 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 2) h0
    simp [hw2, hs₀, h01_2] at h2
  have hnes₁ : w ≠ cs.simple i₁ := by
    intro h1
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h1
    simp [hw0, hs₁, h12_0] at h0
  have hred : cs.IsReduced [i₀, i₁] := by
    rw [IsReduced, List.length_cons, List.length_singleton]
    have hle : cs.length w ≤ 2 := by
      simpa [w, cs.wordProd_cons, cs.wordProd_singleton] using cs.length_wordProd_le [i₀, i₁]
    have hne0 : cs.length w ≠ 0 := by
      intro h0
      exact hne1 (cs.length_eq_zero_iff.mp h0)
    have hnel1 : cs.length w ≠ 1 := by
      intro h1
      obtain ⟨ω, hωred, hωprod⟩ := cs.exists_isReduced w
      have hlenω : ω.length = 1 := hωred.eq.symm.trans (hωprod ▸ h1)
      rcases List.length_eq_one_iff.mp hlenω with ⟨j, rfl⟩
      rw [cs.wordProd_singleton] at hωprod
      have hj : j = i₀ ∨ j = i₁ := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj with rfl | rfl
      · exact hnes₀ hωprod
      · exact hnes₁ hωprod
    change cs.length (cs.wordProd [i₀, i₁]) = 2
    have hlenw : cs.length (cs.wordProd [i₀, i₁]) = cs.length w := by
      rw [cs.wordProd_cons, cs.wordProd_singleton]
    omega
  have hmin : γ.IsMinimal := CombinatorialGallery.ofWord_isMinimal_of_isReduced hred
  have hfold : (γ.foldAt ⟨0, by decide⟩).IsFolded := by
    refine ⟨⟨0, by decide⟩, ?_⟩
    rw [CombinatorialGallery.hasFoldAt_foldAt_self]
    exact CombinatorialGallery.ofWord_isUnfolded 1 [i₀, i₁] _
  have hmem₁ : cs.simple i₁ ∈ cs.trivialShadow w := by
    rw [cs.mem_trivialShadow_iff]
    refine ⟨2, γ, hmin, CombinatorialGallery.ofWord_startAlcove _ _, ?_, {⟨0, by decide⟩}, ?_⟩
    · simp [γ, w, cs.wordProd_cons]
    · have hu := CombinatorialGallery.ofWord_isUnfolded (cs := cs) 1 [i₀, i₁]
      rw [CombinatorialGallery.endAlcove_eq_startAlcove_mul_footprintWord,
        CombinatorialGallery.startAlcove_foldSetOp, CombinatorialGallery.ofWord_startAlcove,
        one_mul, CombinatorialGallery.footprintWord_foldSetOp_of_isUnfolded hu]
      have hfilt :
          ((List.finRange [i₀, i₁].length).filter
            (fun k ↦ decide (k ∉ ({⟨0, by decide⟩} : Finset (Fin [i₀, i₁].length))))).map
              (CombinatorialGallery.ofWord (cs := cs) 1 [i₀, i₁]).panelType = [i₁] := by
        simp [List.finRange, CombinatorialGallery.ofWord]
      rw [hfilt, cs.wordProd_singleton]
  have hnotrd : ¬cs.IsRightDescent w i₀ := by
    rw [cs.not_isRightDescent_iff]
    have hlenw : cs.length w = 2 := by
      simpa [w, cs.wordProd_cons, cs.wordProd_singleton] using hred.eq
    rcases cs.length_mul_simple w i₀ with h | h
    · exact h
    · exfalso
      have hw1 : cs.length (w * cs.simple i₀) = 1 := by omega
      obtain ⟨ω, hωred, hωprod⟩ := cs.exists_isReduced (w * cs.simple i₀)
      have hlenω : ω.length = 1 := hωred.eq.symm.trans (hωprod ▸ hw1)
      rcases List.length_eq_one_iff.mp hlenω with ⟨j, rfl⟩
      rw [cs.wordProd_singleton] at hωprod
      have hm0 : (w * cs.simple i₀) 0 = 2 := by
        simp [w, Equiv.Perm.mul_apply, hs₀, hs₁, h01_2]
      have hj : j = i₀ ∨ j = i₁ := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj with rfl | rfl
      · have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hωprod
        rw [hm0] at h0
        simp [hs₀] at h0
      · have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hωprod
        rw [hm0] at h0
        simp [hs₁, h12_0] at h0
  have hmemw₀ : w ∈ cs.trivialShadow (w * cs.simple i₀) := by
    rw [cs.trivialShadow_mul_simple hnotrd]
    left
    rw [cs.mem_trivialShadow_iff_bruhatLE]
  exact ⟨hrefl, hwall, hmin, hfold, CombinatorialGallery.foldAt_foldAt γ ⟨0, by decide⟩,
    hmem₁, hmemw₀⟩

end NonVacuity

end CoxeterSystem
