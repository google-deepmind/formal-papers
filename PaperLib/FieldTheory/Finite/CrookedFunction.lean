module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Crooked Functions and the Bending--Fon-der-Flaass Characterization

This module develops the theory of crooked functions over finite fields of characteristic $2$,
introduced by Bending and Fon-der-Flaass (1998) in connection with bent functions and
distance-regular graphs:

1. **Directional derivatives, APN functions, and the associated bivariate map
   (`FiniteField.diffMap`, `FiniteField.diffImage`, `FiniteField.IsAPN`,
   `FiniteField.crookedBilin`, `FiniteField.IsBilinearCrookedBilin`,
   `FiniteField.crookedBilinLinearMap`)**:
   the directional derivative $D_a f(x) = f(x + a) + f(x)$, its image $\mathrm{Im}(D_a f)$,
   almost perfect nonlinear (APN) functions whose nonzero directional derivatives have fibers of
   size $0$ or $2$, and the symmetric bivariate map $B_f(x, y) = f(x) + f(y) + f(x + y)$ together
   with its $\mathbb{F}_2$-bilinear bundle when $f$ is quadratic.
2. **Crooked functions, quadratic APN permutations, and the Bending--Fon-der-Flaass
   characterization (`FiniteField.IsCrooked`, `FiniteField.IsQuadraticCrooked`,
   `FiniteField.IsCrooked.isAPN`, `FiniteField.IsCrooked.bijective`,
   `FiniteField.isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin`,
   `FiniteField.isQuadraticCrooked_iff_isAPN_and_bijective_and_isBilinearCrookedBilin`,
   `FiniteField.IsCrooked.diffImage_compl_eq_submodule`, `FiniteField.isCrooked_iff_diffImage`,
   `FiniteField.IsCrooked.odd_finrank`)**:
   every crooked function is APN and bijective, and conversely every quadratic APN permutation in
   characteristic $2$ is crooked; for every $a \neq 0$, the complement
   $\mathrm{Im}(D_a f)^c = \{y \in F \mid \exists x \in F,\, B_f(a, x) = y\}$ is an
   $\mathbb{F}_2$-hyperplane of $F$ of dimension $[F : \mathbb{F}_2] - 1$; a function with
   $f(0) = 0$ is crooked if and only if each $\mathrm{Im}(D_a f)$ ($a \neq 0$) is the complement
   of an $\mathbb{F}_2$-hyperplane (and these hyperplanes are pairwise distinct); and every crooked
   function forces $[F : \mathbb{F}_2]$ to be odd.
3. **Equivalence relations and crooked invariance (`FiniteField.AreAffineEquivalent`,
   `FiniteField.AreLinearlyEquivalent`, `FiniteField.AreEAEquivalent`,
   `FiniteField.IsCrooked.of_areAffineEquivalent`,
   `FiniteField.IsCrooked.of_areLinearlyEquivalent`)**:
   linear, affine, and extended affine (EA) equivalence of functions over $\mathbb{F}_2$ and
   preservation of crookedness under affine and linear equivalence.
4. **Concrete witnesses and even-degree nonexistence**:
   the identity map on $\mathbb{F}_2$ is crooked (`FiniteField.isCrooked_id_zmod_two`), and no
   crooked function exists in even degree (`FiniteField.not_isCrooked_of_even_finrank`). The Gold
   family of quadratic crooked monomials is developed in
   `PaperLib.FieldTheory.Finite.GoldFunction`.

## Main declarations

* `FiniteField.diffMap`, `FiniteField.diffImage`, `FiniteField.IsAPN`,
  `FiniteField.isAPN_iff_forall_ne`: directional derivatives and APN characterization.
* `FiniteField.crookedBilin`, `FiniteField.isAPN_iff_crookedBilin_card`,
  `FiniteField.IsBilinearCrookedBilin`, `FiniteField.crookedBilinLinearMap`: symmetric bivariate
  map $B_f(x, y) = f(x) + f(y) + f(x + y)$ and its bilinear realization.
* `FiniteField.IsCrooked`, `FiniteField.IsQuadraticCrooked`: crooked and quadratic crooked
  functions.
* `FiniteField.IsCrooked.isAPN`, `FiniteField.IsCrooked.injective`,
  `FiniteField.IsCrooked.bijective`, `FiniteField.IsCrooked.surjective`,
  `FiniteField.isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin`,
  `FiniteField.isQuadraticCrooked_iff_isAPN_and_bijective_and_isBilinearCrookedBilin`: APN and
  permutation properties of crooked functions, and equivalence of quadratic crookedness with
  quadratic APN bijectivity.
* `FiniteField.IsCrooked.natCard_diffImage`,
  `FiniteField.IsCrooked.diffImage_compl_eq_crookedBilin`,
  `FiniteField.IsCrooked.diffImage_compl_eq_submodule`, `FiniteField.isCrooked_iff_diffImage`:
  hyperplane-complement structure and the Bending--Fon-der-Flaass characterization.
* `FiniteField.IsCrooked.odd_finrank`: odd-degree theorem for crooked functions.
* `FiniteField.AreAffineEquivalent`, `FiniteField.AreLinearlyEquivalent`,
  `FiniteField.AreEAEquivalent`, `FiniteField.IsCrooked.of_areAffineEquivalent`,
  `FiniteField.IsCrooked.of_areLinearlyEquivalent`: equivalence relations and affine/linear
  invariance of crookedness.
* `FiniteField.isCrooked_id_zmod_two`, `FiniteField.not_isCrooked_of_even_finrank`: base-case
  crooked witness on $\mathbb{F}_2$ and even-degree nonexistence.

## References

* Philipp Heering, Vladislav Taranchuk, *Line-parallelisms of PG$(n, 2)$ from Preparata-like
  codes*, arXiv:2508.19901 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped CharTwo

namespace FiniteField

/-! ### Private Arithmetic and Cardinality Helpers -/

private lemma two_eq_zero' (R : Type*) [NonAssocSemiring R] [CharP R 2] : (2 : R) = 0 :=
  CharTwo.two_eq_zero

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma natCard_bool_eq_two : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma eq_or_eq_of_natCard_eq_two {α : Type*} [Finite α] (h : Nat.card α = 2)
    (a b c : α) (hab : a ≠ b) : c = a ∨ c = b := by
  classical
  let _ := Fintype.ofFinite α
  by_contra! hne
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.symm]
    simp [hab, hne.1.symm]
  have hle := Finset.card_le_univ ({a, b, c} : Finset α)
  rw [← Nat.card_eq_fintype_card, h, hcard3] at hle
  omega

private lemma natCard_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

private lemma natCard_add_natCard_compl {α : Type*} [Finite α] (s : Set α) :
    Nat.card s + Nat.card (sᶜ : Set α) = Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  let s1 : Finset α := Finset.univ.filter (· ∈ s)
  let s2 : Finset α := Finset.univ.filter (· ∈ (sᶜ : Set α))
  have hs1 : s1.card = Nat.card s := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs2 : s2.card = Nat.card (sᶜ : Set α) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : Disjoint s1 s2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hx1 hx2
    exact hx2 hx1
  have hunion : s1 ∪ s2 = Finset.univ := by
    ext x
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, iff_true]
    exact em (x ∈ s)
  have huniv : (Finset.univ : Finset α).card = Nat.card α := (Nat.card_eq_fintype_card).symm
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, hs1, hs2, huniv] at hcard
  exact hcard.symm

private lemma eq_of_subset_of_natCard_eq {α : Type*} [Finite α] {s t : Set α}
    (hst : s ⊆ t) (hcard : Nat.card s = Nat.card t) : s = t := by
  classical
  let _ := Fintype.ofFinite α
  let s1 : Finset α := Finset.univ.filter (· ∈ s)
  let s2 : Finset α := Finset.univ.filter (· ∈ t)
  have hs12 : s1 ⊆ s2 := fun x hx ↦ by
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hst hx
  have hcards : s1.card = s2.card := by
    simpa only [s1, s2, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard
  have hseq : s1 = s2 := Finset.eq_of_subset_of_card_le hs12 hcards.symm.le
  ext x
  simpa only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hseq x

private lemma compl_eq_of_disjoint_of_add_natCard {α : Type*} [Finite α] {A B : Set α}
    (hdisj : Disjoint A B) (hcard : Nat.card A + Nat.card B = Nat.card α) : Aᶜ = B := by
  have hsub : B ⊆ Aᶜ := fun x hxB hxA ↦ Set.disjoint_left.mp hdisj hxA hxB
  have hcompl := natCard_add_natCard_compl A
  exact (eq_of_subset_of_natCard_eq hsub (by omega)).symm

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma bijective_of_surjective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hsurj : Function.Surjective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩

/-! ### 1. Directional Derivatives, APN Functions, and Associated Bivariate Map -/

section DirectionalDerivative

variable {F : Type*} [Field F]

/-- The directional derivative $D_a f(x) = f(x + a) + f(x)$ of a function $f : F \to F$ in
direction $a \in F$ over a field $F$. -/
def diffMap (f : F → F) (a x : F) : F := f (x + a) + f x

/-- Definitional unfolding of `FiniteField.diffMap`. -/
theorem diffMap_def (f : F → F) (a x : F) : diffMap f a x = f (x + a) + f x := rfl

/-- Evaluation of the directional derivative `FiniteField.diffMap f a x` as `f (x + a) + f x`. -/
@[simp]
theorem diffMap_apply (f : F → F) (a x : F) : diffMap f a x = f (x + a) + f x := rfl

/-- Over a field $F$ of characteristic $2$, the directional derivative $D_a f$ is invariant under
translation by $a$: $D_a f(x + a) = D_a f(x)$. -/
theorem diffMap_add_self [CharP F 2] (f : F → F) (a x : F) :
    diffMap f a (x + a) = diffMap f a x := by
  simp only [diffMap_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm]

/-- The image $\mathrm{Im}(D_a f) = \{f(x + a) + f(x) \mid x \in F\}$ of the directional derivative
of $f : F \to F$ in direction $a \in F$. -/
def diffImage (f : F → F) (a : F) : Set F := Set.range (diffMap f a)

/-- Definitional unfolding of `FiniteField.diffImage`. -/
theorem diffImage_def (f : F → F) (a : F) : diffImage f a = Set.range (diffMap f a) := rfl

/-- Membership characterization for `FiniteField.diffImage`: $b \in \mathrm{Im}(D_a f)$ if and only
if $f(x + a) + f(x) = b$ for some $x \in F$. -/
@[simp, grind =]
theorem mem_diffImage_iff (f : F → F) (a b : F) :
    b ∈ diffImage f a ↔ ∃ x : F, f (x + a) + f x = b :=
  Iff.rfl

/-- A function $f : F \to F$ over a finite field $F$ is *almost perfect nonlinear* (APN) if for
every $a \neq 0$ and every $b \in F$, the equation $f(x + a) + f(x) = b$ has either $0$ or $2$
solutions in $F$. -/
def IsAPN (f : F → F) : Prop :=
  ∀ a : F, a ≠ 0 → ∀ b : F,
    Nat.card { x : F // f (x + a) + f x = b } = 0 ∨
      Nat.card { x : F // f (x + a) + f x = b } = 2

/-- Definitional characterization of `FiniteField.IsAPN`. -/
theorem isAPN_def (f : F → F) :
    IsAPN f ↔
      ∀ a : F, a ≠ 0 → ∀ b : F,
        Nat.card { x : F // f (x + a) + f x = b } = 0 ∨
          Nat.card { x : F // f (x + a) + f x = b } = 2 :=
  Iff.rfl

/-- Over a finite field $F$ of characteristic $2$, $f : F \to F$ is APN if and only if for every
nonzero $a \in F$, $f(x + a) + f(x) = f(y + a) + f(y)$ implies $y = x$ or $y = x + a$. -/
theorem isAPN_iff_forall_ne [Finite F] [CharP F 2] (f : F → F) :
    IsAPN f ↔
      ∀ a : F, a ≠ 0 → ∀ x y : F, f (x + a) + f x = f (y + a) + f y → y = x ∨ y = x + a := by
  classical
  refine ⟨fun hf a ha x y hxy ↦ ?_, fun h a ha b ↦ ?_⟩
  · have hxa : x + a ≠ x := fun h0 ↦ ha (add_left_cancel (h0.trans (add_zero x).symm))
    let S := { z : F // f (z + a) + f z = f (x + a) + f x }
    let z₁ : S := ⟨x, rfl⟩
    let z₂ : S := ⟨x + a, diffMap_add_self f a x⟩
    let z₃ : S := ⟨y, hxy.symm⟩
    have hz12 : z₁ ≠ z₂ := fun h0 ↦ hxa (congrArg Subtype.val h0).symm
    have : Nonempty S := ⟨z₁⟩
    have hcard : Nat.card S = 2 := by
      rcases hf a ha (f (x + a) + f x) with h0 | h2
      · exact absurd h0 Nat.card_pos.ne'
      · exact h2
    rcases eq_or_eq_of_natCard_eq_two hcard z₁ z₂ z₃ hz12 with h31 | h32
    · exact Or.inl (congrArg Subtype.val h31)
    · exact Or.inr (congrArg Subtype.val h32)
  · by_cases hex : ∃ x : F, f (x + a) + f x = b
    · obtain ⟨x, hx⟩ := hex
      refine Or.inr ?_
      have hxa : x + a ≠ x := fun h0 ↦ ha (add_left_cancel (h0.trans (add_zero x).symm))
      let e : { z : F // f (z + a) + f z = b } ≃ Bool :=
        { toFun := fun z ↦ decide (z.val = x)
          invFun := fun c ↦
            if c then ⟨x, hx⟩ else ⟨x + a, (diffMap_add_self f a x).trans hx⟩
          left_inv := fun z ↦ by
            by_cases hzx : z.val = x
            · exact Subtype.ext (by simp [hzx])
            · have hzxa : z.val = x + a :=
                (h a ha x z.val (hx.trans z.property.symm)).resolve_left hzx
              exact Subtype.ext (by dsimp; rw [ite_eq_right_iff.mpr fun h0 ↦
                absurd (of_decide_eq_true h0) hzx, hzxa])
          right_inv := fun c ↦ by cases c <;> simp [hxa] }
      rw [Nat.card_congr e, natCard_bool_eq_two]
    · push Not at hex
      have : IsEmpty { z : F // f (z + a) + f z = b } := ⟨fun z ↦ hex z.val z.property⟩
      exact Or.inl Nat.card_of_isEmpty

/-- The symmetric bivariate map $B_f(x, y) = f(x) + f(y) + f(x + y)$ associated with $f : F \to F$
over a field $F$. -/
def crookedBilin (f : F → F) (x y : F) : F := f x + f y + f (x + y)

/-- Definitional unfolding of `FiniteField.crookedBilin`. -/
theorem crookedBilin_def (f : F → F) (x y : F) :
    crookedBilin f x y = f x + f y + f (x + y) := rfl

/-- Evaluation of `FiniteField.crookedBilin f x y` as `f x + f y + f (x + y)`. -/
@[simp]
theorem crookedBilin_apply (f : F → F) (x y : F) :
    crookedBilin f x y = f x + f y + f (x + y) := rfl

/-- Symmetry of `FiniteField.crookedBilin`: $B_f(x, y) = B_f(y, x)$ over any field $F$. -/
theorem crookedBilin_comm (f : F → F) (x y : F) : crookedBilin f x y = crookedBilin f y x := by
  rw [crookedBilin_apply, crookedBilin_apply, add_comm (f x) (f y), add_comm x y]

/-- Left-zero evaluation of `FiniteField.crookedBilin`: $B_f(0, y) = f(0)$ in characteristic
$2$. -/
theorem crookedBilin_zero_left [CharP F 2] (f : F → F) (y : F) : crookedBilin f 0 y = f 0 := by
  rw [crookedBilin_apply, zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Right-zero evaluation of `FiniteField.crookedBilin`: $B_f(x, 0) = f(0)$ in characteristic
$2$. -/
theorem crookedBilin_zero_right [CharP F 2] (f : F → F) (x : F) : crookedBilin f x 0 = f 0 := by
  rw [crookedBilin_comm, crookedBilin_zero_left]

/-- Diagonal evaluation of `FiniteField.crookedBilin`: $B_f(x, x) = f(0)$ in characteristic $2$. -/
theorem crookedBilin_self [CharP F 2] (f : F → F) (x : F) : crookedBilin f x x = f 0 := by
  rw [crookedBilin_apply, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add]

/-- Over a field $F$ of characteristic $2$, $f : F \to F$ is APN if and only if for every
nonzero $a \in F$ and every $b \in F$, the equation $B_f(a, x) = b$ has either $0$ or $2$
solutions in $F$. -/
theorem isAPN_iff_crookedBilin_card [CharP F 2] (f : F → F) :
    IsAPN f ↔
      ∀ a : F, a ≠ 0 → ∀ b : F,
        Nat.card { x : F // crookedBilin f a x = b } = 0 ∨
          Nat.card { x : F // crookedBilin f a x = b } = 2 := by
  have heq : ∀ a b x : F, crookedBilin f a x = b ↔ f (x + a) + f x = b + f a := by
    intro a b x
    rw [crookedBilin_apply, add_comm a x]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · linear_combination h - f a * two_eq_zero' F
    · linear_combination h + f a * two_eq_zero' F
  refine ⟨fun hf a ha b ↦ ?_, fun hf a ha b ↦ ?_⟩
  · have hcongr : { x : F // crookedBilin f a x = b } ≃ { x : F // f (x + a) + f x = b + f a } :=
      Equiv.subtypeEquivRight (heq a b)
    rw [Nat.card_congr hcongr]
    exact hf a ha (b + f a)
  · have hcongr : { x : F // f (x + a) + f x = b } ≃ { x : F // crookedBilin f a x = b + f a } :=
      Equiv.subtypeEquivRight fun x ↦ by
        rw [heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [Nat.card_congr hcongr]
    exact hf a ha (b + f a)

/-- Predicate asserting that the associated bivariate map $B_f(x, y) = f(x) + f(y) + f(x + y)$
is additive in its first argument (hence bilinear over $\mathbb{F}_2$). -/
def IsBilinearCrookedBilin (f : F → F) : Prop :=
  ∀ x y z : F, crookedBilin f (x + y) z = crookedBilin f x z + crookedBilin f y z

/-- Definitional unfolding of `FiniteField.IsBilinearCrookedBilin`. -/
theorem isBilinearCrookedBilin_def (f : F → F) :
    IsBilinearCrookedBilin f ↔
      ∀ x y z : F, crookedBilin f (x + y) z = crookedBilin f x z + crookedBilin f y z :=
  Iff.rfl

/-- If $B_f$ is bilinear over a field $F$ of characteristic $2$, then $f(0) = 0$. -/
theorem IsBilinearCrookedBilin.map_zero [CharP F 2] {f : F → F}
    (hf : IsBilinearCrookedBilin f) : f 0 = 0 := by
  have h := hf 0 0 0
  rw [zero_add, crookedBilin_self, CharTwo.add_self_eq_zero] at h
  exact h

/-- If $B_f$ is additive in its first argument over a field $F$, then it is also additive in its
second argument. -/
theorem IsBilinearCrookedBilin.add_right {f : F → F} (hf : IsBilinearCrookedBilin f)
    (x y z : F) : crookedBilin f x (y + z) = crookedBilin f x y + crookedBilin f x z := by
  rw [crookedBilin_comm f x (y + z), hf y z x, crookedBilin_comm f y x, crookedBilin_comm f z x]

/-- Bundling of $B_f(x, y) = f(x) + f(y) + f(x + y)$ as an $\mathbb{F}_2$-bilinear map
$F \to_{\mathbb{F}_2} F \to_{\mathbb{F}_2} F$ when `FiniteField.IsBilinearCrookedBilin f` holds. -/
def crookedBilinLinearMap [CharP F 2] [Module (ZMod 2) F] (f : F → F)
    (hf : IsBilinearCrookedBilin f) : F →ₗ[ZMod 2] F →ₗ[ZMod 2] F where
  toFun x :=
    { toFun := fun y ↦ crookedBilin f x y
      map_add' := fun y z ↦ hf.add_right x y z
      map_smul' := fun c y ↦ by
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · change crookedBilin f x ((0 : ZMod 2) • y) = (0 : ZMod 2) • crookedBilin f x y
          rw [zero_smul, zero_smul, crookedBilin_zero_right, hf.map_zero]
        · simp }
  map_add' x y := by ext z; exact hf x y z
  map_smul' c x := by
    ext z
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · change crookedBilin f ((0 : ZMod 2) • x) z = (0 : ZMod 2) • crookedBilin f x z
      rw [zero_smul, zero_smul, crookedBilin_zero_left, hf.map_zero]
    · simp

/-- Definitional identification of `FiniteField.crookedBilinLinearMap` with
`FiniteField.crookedBilin`. -/
theorem crookedBilinLinearMap_def [CharP F 2] [Module (ZMod 2) F] (f : F → F)
    (hf : IsBilinearCrookedBilin f) (x y : F) :
    crookedBilinLinearMap f hf x y = crookedBilin f x y := rfl

/-- Evaluation of `FiniteField.crookedBilinLinearMap f hf x y` as `f x + f y + f (x + y)`. -/
@[simp]
theorem crookedBilinLinearMap_apply [CharP F 2] [Module (ZMod 2) F] (f : F → F)
    (hf : IsBilinearCrookedBilin f) (x y : F) :
    crookedBilinLinearMap f hf x y = f x + f y + f (x + y) := rfl

end DirectionalDerivative

/-! ### 2. Crooked Functions and Bending--Fon-der-Flaass Characterization -/

section CrookedCore

variable {F : Type*} [Field F]

/-- A function $f : F \to F$ over a field $F$ is *crooked* if:
1. $f(0) = 0$;
2. $f(x) + f(y) + f(z) + f(x + y + z) \neq 0$ for all pairwise distinct $x, y, z \in F$;
3. $f(x) + f(y) + f(z) + f(x + a) + f(y + a) + f(z + a) \neq 0$ for all $a \neq 0$ and all
   $x, y, z \in F$. -/
structure IsCrooked (f : F → F) : Prop where
  /-- A crooked function maps $0$ to $0$. -/
  map_zero : f 0 = 0
  /-- Four-point condition: $f(x) + f(y) + f(z) + f(x + y + z) \neq 0$ for distinct $x, y, z$. -/
  quad_ne_zero : ∀ ⦃x y z : F⦄, x ≠ y → y ≠ z → x ≠ z → f x + f y + f z + f (x + y + z) ≠ 0
  /-- Triple directional-derivative sum condition:
  $f(x) + f(y) + f(z) + f(x + a) + f(y + a) + f(z + a) \neq 0$ for all $a \neq 0$ and
  $x, y, z \in F$. -/
  triple_diff_ne_zero :
    ∀ ⦃a : F⦄, a ≠ 0 → ∀ x y z : F, f x + f y + f z + f (x + a) + f (y + a) + f (z + a) ≠ 0

/-- Field-by-field characterization of `FiniteField.IsCrooked`. -/
theorem isCrooked_iff (f : F → F) :
    IsCrooked f ↔
      f 0 = 0 ∧
        (∀ ⦃x y z : F⦄, x ≠ y → y ≠ z → x ≠ z → f x + f y + f z + f (x + y + z) ≠ 0) ∧
        (∀ ⦃a : F⦄, a ≠ 0 → ∀ x y z : F, f x + f y + f z + f (x + a) + f (y + a) + f (z + a) ≠ 0) :=
  ⟨fun ⟨h0, hq, ht⟩ ↦ ⟨h0, hq, ht⟩, fun ⟨h0, hq, ht⟩ ↦ ⟨h0, hq, ht⟩⟩

/-- A function $f : F \to F$ is *quadratic crooked* if it is crooked and its associated bivariate
map $B_f(x, y) = f(x) + f(y) + f(x + y)$ is bilinear. -/
def IsQuadraticCrooked (f : F → F) : Prop := IsCrooked f ∧ IsBilinearCrookedBilin f

/-- Definitional unfolding of `FiniteField.IsQuadraticCrooked`. -/
theorem isQuadraticCrooked_def (f : F → F) :
    IsQuadraticCrooked f ↔ IsCrooked f ∧ IsBilinearCrookedBilin f :=
  Iff.rfl

/-- Characterization of `FiniteField.IsQuadraticCrooked` as
`IsCrooked f ∧ IsBilinearCrookedBilin f`. -/
@[simp, grind =]
theorem isQuadraticCrooked_iff (f : F → F) :
    IsQuadraticCrooked f ↔ IsCrooked f ∧ IsBilinearCrookedBilin f :=
  Iff.rfl

/-- Over a finite field $F$ of characteristic $2$, every crooked function is APN. -/
theorem IsCrooked.isAPN [Finite F] [CharP F 2] {f : F → F} (hf : IsCrooked f) : IsAPN f := by
  rw [isAPN_iff_forall_ne]
  intro a ha x y hxy
  by_contra! hne
  have hxa : x ≠ x + a := fun h0 ↦ ha (add_left_cancel (h0.symm.trans (add_zero x).symm))
  have hquad := hf.quad_ne_zero hne.1.symm hne.2 hxa
  have hsum : x + y + (x + a) = y + a := by linear_combination x * two_eq_zero' F
  rw [hsum] at hquad
  apply hquad
  linear_combination hxy + f (y + a) * two_eq_zero' F + f y * two_eq_zero' F

/-- Over a field $F$ of characteristic $2$, every crooked function is injective. -/
theorem IsCrooked.injective [CharP F 2] {f : F → F} (hf : IsCrooked f) :
    Function.Injective f := by
  intro u v huv
  by_contra hne
  have ha : u + v ≠ 0 := fun h0 ↦ hne (CharTwo.add_eq_zero.mp h0)
  have ht := hf.triple_diff_ne_zero ha u u u
  have huuv : u + (u + v) = v := CharTwo.add_cancel_left u v
  rw [huuv] at ht
  apply ht
  linear_combination huv + f u * two_eq_zero' F + f v * (2 * two_eq_zero' F)

/-- Over a finite field $F$ of characteristic $2$, every crooked function is bijective. -/
theorem IsCrooked.bijective [Finite F] [CharP F 2] {f : F → F} (hf : IsCrooked f) :
    Function.Bijective f :=
  Finite.injective_iff_bijective.mp hf.injective

/-- Over a finite field $F$ of characteristic $2$, every crooked function is surjective. -/
theorem IsCrooked.surjective [Finite F] [CharP F 2] {f : F → F} (hf : IsCrooked f) :
    Function.Surjective f :=
  hf.bijective.surjective

/-- Over a finite field $F$ of characteristic $2$, every bijective APN function whose associated
bivariate map $B_f(x, y) = f(x) + f(y) + f(x + y)$ is bilinear over $\mathbb{F}_2$ (i.e., every
quadratic APN permutation) is crooked. -/
theorem isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin [Finite F] [CharP F 2]
    {f : F → F} (hapn : IsAPN f) (hbij : Function.Bijective f)
    (hbilin : IsBilinearCrookedBilin f) : IsCrooked f := by
  refine ⟨hbilin.map_zero, ?_, ?_⟩
  · intro x y z hxy hyz hxz hquad
    have ha : x + y ≠ 0 := fun h0 ↦ hxy (CharTwo.add_eq_zero.mp h0)
    have hdiff : f (x + (x + y)) + f x = f (z + (x + y)) + f z := by
      rw [CharTwo.add_cancel_left, add_comm z (x + y)]
      linear_combination hquad - (f (x + y + z) + f z) * two_eq_zero' F
    rcases (isAPN_iff_forall_ne f).mp hapn (x + y) ha x z hdiff with rfl | hzx
    · exact hxz rfl
    · rw [CharTwo.add_cancel_left] at hzx
      exact hyz hzx.symm
  · intro a ha x y z hsum
    have hcb : ∀ u : F, f u + f (u + a) = crookedBilin f a u + f a := fun u ↦ by
      rw [crookedBilin_apply, add_comm a u]
      linear_combination -f a * two_eq_zero' F
    have hlin : f x + f y + f z + f (x + a) + f (y + a) + f (z + a) =
        crookedBilin f a (x + y + z) + f a := by
      have hxyz : crookedBilin f a (x + y + z) =
          crookedBilin f a x + crookedBilin f a y + crookedBilin f a z := by
        rw [hbilin.add_right a (x + y) z, hbilin.add_right a x y]
      have hx := hcb x
      have hy := hcb y
      have hz := hcb z
      linear_combination hx + hy + hz - hxyz + f a * two_eq_zero' F
    have hfeq : f (x + y + z + a) = f (x + y + z) := by
      have hw := hcb (x + y + z)
      linear_combination hlin - hsum - hw + f (x + y + z + a) * two_eq_zero' F
    exact ha (add_left_cancel ((hbij.injective hfeq).trans (add_zero (x + y + z)).symm))

/-- Over a finite field $F$ of characteristic $2$, a function $f : F \to F$ is quadratic crooked if
and only if it is an APN bijection whose associated bivariate map $B_f$ is bilinear over
$\mathbb{F}_2$. -/
theorem isQuadraticCrooked_iff_isAPN_and_bijective_and_isBilinearCrookedBilin
    [Finite F] [CharP F 2] {f : F → F} :
    IsQuadraticCrooked f ↔ IsAPN f ∧ Function.Bijective f ∧ IsBilinearCrookedBilin f :=
  ⟨fun ⟨hc, hb⟩ ↦ ⟨hc.isAPN, hc.bijective, hb⟩,
    fun ⟨hapn, hbij, hb⟩ ↦
      ⟨isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin hapn hbij hb, hb⟩⟩

end CrookedCore

section CrookedCharacterization

variable {F : Type*} [Field F] [Finite F] [CharP F 2] [Module (ZMod 2) F]

omit [CharP F 2] in
private lemma finrank_pos_field : 0 < Module.finrank (ZMod 2) F :=
  Module.finrank_pos (R := ZMod 2) (M := F)

/-- For a crooked function $f : F \to F$ over a finite field $F$ of characteristic $2$ and any
nonzero $a \in F$, the directional derivative image $\mathrm{Im}(D_a f)$ has cardinality
$2^{[F : \mathbb{F}_2] - 1}$. -/
theorem IsCrooked.natCard_diffImage {f : F → F} (hf : IsCrooked f) {a : F} (ha : a ≠ 0) :
    Nat.card (diffImage f a) = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
  classical
  have hapn := (isAPN_iff_forall_ne f).mp hf.isAPN a ha
  have hxa : ∀ x : F, x + a ≠ x := fun x h0 ↦ ha (add_left_cancel (h0.trans (add_zero x).symm))
  let pick : diffImage f a → F := fun y ↦ Classical.choose y.property
  have hpick : ∀ y : diffImage f a, diffMap f a (pick y) = y.val :=
    fun y ↦ Classical.choose_spec y.property
  let e : F ≃ diffImage f a × Bool :=
    { toFun := fun x ↦
        (⟨diffMap f a x, Set.mem_range_self x⟩,
          decide (x = pick ⟨diffMap f a x, Set.mem_range_self x⟩))
      invFun := fun p ↦ if p.2 then pick p.1 else pick p.1 + a
      left_inv := fun x ↦ by
        dsimp
        split_ifs with h
        · exact (of_decide_eq_true h).symm
        · let y : diffImage f a := ⟨diffMap f a x, Set.mem_range_self x⟩
          have hne : pick y ≠ x := fun heq ↦ h (decide_eq_true heq.symm)
          exact ((hapn _ x (hpick y)).resolve_left hne.symm).symm
      right_inv := fun ⟨y, b⟩ ↦ by
        cases b
        · have hy1 : (⟨diffMap f a (pick y + a), Set.mem_range_self (pick y + a)⟩ :
              diffImage f a) = y := Subtype.ext ((diffMap_add_self f a (pick y)).trans (hpick y))
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not]
          exact ⟨hy1, by rw [hy1]; exact hxa (pick y)⟩
        · have hy1 : (⟨diffMap f a (pick y), Set.mem_range_self (pick y)⟩ : diffImage f a) = y :=
            Subtype.ext (hpick y)
          simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq]
          exact ⟨hy1, by rw [hy1]⟩ }
  have hcard : Nat.card F = Nat.card (diffImage f a) * 2 := by
    rw [Nat.card_congr e, Nat.card_prod, natCard_bool_eq_two]
  have hF : Nat.card F = 2 ^ (Module.finrank (ZMod 2) F - 1) * 2 := by
    rw [natCard_eq_two_pow_finrank F, ← pow_succ, Nat.sub_add_cancel finrank_pos_field]
  exact Nat.eq_of_mul_eq_mul_right (by decide) (hcard.symm.trans hF)

/-- For a crooked function $f : F \to F$ over a finite field $F$ of characteristic $2$ and any
nonzero $a \in F$, the complement $\mathrm{Im}(D_a f)^c$ coincides with
$\{y \in F \mid \exists x \in F,\, B_f(a, x) = y\}$. -/
theorem IsCrooked.diffImage_compl_eq_crookedBilin {f : F → F} (hf : IsCrooked f)
    {a : F} (ha : a ≠ 0) :
    (diffImage f a)ᶜ = { y : F | ∃ x : F, crookedBilin f a x = y } := by
  let S : Set F := { y : F | y + f a ∈ diffImage f a }
  have hS_eq : S = { y : F | ∃ x : F, crookedBilin f a x = y } := by
    ext y
    simp only [S, Set.mem_ofPred_eq, mem_diffImage_iff, crookedBilin_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
    · rw [add_comm a x]
      linear_combination hx + f a * two_eq_zero' F
    · rw [add_comm a x] at hx
      linear_combination hx - f a * two_eq_zero' F
  let e : S ≃ diffImage f a :=
    { toFun := fun y ↦ ⟨y.val + f a, y.property⟩
      invFun := fun y ↦ ⟨y.val + f a, by
        simpa only [S, Set.mem_ofPred_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero] using
            y.property⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hcard : Nat.card (diffImage f a) = Nat.card S := (Nat.card_congr e).symm
  have hpos : 0 < Module.finrank (ZMod 2) F := finrank_pos_field
  have hsum : Nat.card (diffImage f a) + Nat.card S = Nat.card F := by
    rw [← hcard, hf.natCard_diffImage ha, natCard_eq_two_pow_finrank F, ← two_mul, mul_comm,
      ← pow_succ, Nat.sub_add_cancel hpos]
  rw [← hS_eq]
  refine compl_eq_of_disjoint_of_add_natCard ?_ hsum
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  obtain ⟨x₁, hx₁⟩ := (mem_diffImage_iff f a y).mp hy₁
  obtain ⟨x₂, hx₂⟩ := (mem_diffImage_iff f a (y + f a)).mp hy₂
  apply hf.triple_diff_ne_zero ha x₁ x₂ 0
  rw [zero_add]
  linear_combination hx₁ + hx₂ + hf.map_zero +
    y * two_eq_zero' F + f a * two_eq_zero' F

/-- For a crooked function $f : F \to F$ over a finite field $F$ of characteristic $2$ and any
nonzero $a \in F$, the complement $\mathrm{Im}(D_a f)^c$ is an $\mathbb{F}_2$-submodule of $F$
of dimension $[F : \mathbb{F}_2] - 1$. -/
theorem IsCrooked.diffImage_compl_eq_submodule {f : F → F} (hf : IsCrooked f)
    {a : F} (ha : a ≠ 0) :
    ∃ K : Submodule (ZMod 2) F,
      (K : Set F) = (diffImage f a)ᶜ ∧
        Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) F - 1 := by
  have hcompl := hf.diffImage_compl_eq_crookedBilin ha
  have h0_notMem : (0 : F) ∉ diffImage f a := by
    rintro ⟨x, hx⟩
    rw [diffMap_apply, CharTwo.add_eq_zero] at hx
    exact ha (add_left_cancel ((hf.injective hx).trans (add_zero x).symm))
  let K : Submodule (ZMod 2) F :=
    { carrier := (diffImage f a)ᶜ
      zero_mem' := h0_notMem
      add_mem' := by
        intro u v hu hv
        rw [hcompl] at hu hv
        obtain ⟨x₁, hx₁⟩ := hu
        obtain ⟨x₂, hx₂⟩ := hv
        rintro ⟨x₃, hx₃⟩
        apply hf.triple_diff_ne_zero ha x₁ x₂ x₃
        rw [crookedBilin_apply, add_comm a x₁] at hx₁
        rw [crookedBilin_apply, add_comm a x₂] at hx₂
        rw [diffMap_apply] at hx₃
        linear_combination hx₁ + hx₂ + hx₃ + (u + v - f a) * two_eq_zero' F
      smul_mem' := by
        intro c u hu
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul]
          exact h0_notMem
        · simpa using hu }
  refine ⟨K, rfl, ?_⟩
  have hsum : Nat.card (diffImage f a) + Nat.card (K : Set F) = Nat.card F :=
    natCard_add_natCard_compl (diffImage f a)
  have hpos : 0 < Module.finrank (ZMod 2) F := finrank_pos_field
  have hKcard : Nat.card K = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
    have h1 := hf.natCard_diffImage ha
    have h2 := natCard_eq_two_pow_finrank F
    have h3 : 2 ^ Module.finrank (ZMod 2) F = 2 ^ (Module.finrank (ZMod 2) F - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    change Nat.card (K : Set F) = _
    omega
  rw [natCard_eq_two_pow_finrank K] at hKcard
  exact Nat.pow_right_injective (by decide) hKcard

omit [CharP F 2] in
private lemma natCard_quotient_of_finrank_add_one {K : Submodule (ZMod 2) F}
    (hK : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) F) :
    Nat.card (F ⧸ K) = 2 := by
  have : Finite (F ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  have hquot : Module.finrank (ZMod 2) (F ⧸ K) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank K
    omega
  rw [natCard_eq_two_pow_finrank (F ⧸ K), hquot, pow_one]

private lemma add_mem_of_notMem_of_notMem {K : Submodule (ZMod 2) F}
    (hK : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) F)
    {u v : F} (hu : u ∉ K) (hv : v ∉ K) : u + v ∈ K := by
  have : Finite (F ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  have hcard : Nat.card (F ⧸ K) = 2 := natCard_quotient_of_finrank_add_one hK
  have hqu : (0 : F ⧸ K) ≠ Submodule.Quotient.mk u :=
    fun h ↦ hu ((Submodule.Quotient.mk_eq_zero K).mp h.symm)
  have hqv : Submodule.Quotient.mk v ≠ (0 : F ⧸ K) :=
    fun h ↦ hv ((Submodule.Quotient.mk_eq_zero K).mp h)
  rcases eq_or_eq_of_natCard_eq_two hcard 0 (Submodule.Quotient.mk u)
      (Submodule.Quotient.mk v) hqu with h0 | huv
  · exact absurd h0 hqv
  · have hsub0 : (Submodule.Quotient.mk (u - v) : F ⧸ K) = 0 := by
      rw [Submodule.Quotient.mk_sub, huv, sub_self]
    have huv_mem : u - v ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hsub0
    rwa [CharTwo.sub_eq_add] at huv_mem

private lemma add_add_ne_zero_of_notMem {K : Submodule (ZMod 2) F}
    (hK : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) F)
    {u₁ u₂ u₃ : F} (h1 : u₁ ∉ K) (h2 : u₂ ∉ K) (h3 : u₃ ∉ K) : u₁ + u₂ + u₃ ≠ 0 := by
  intro hsum
  have hu3 : u₃ = u₁ + u₂ := (CharTwo.add_eq_zero.mp hsum).symm
  exact h3 (hu3 ▸ add_mem_of_notMem_of_notMem hK h1 h2)

private lemma isCrooked_of_diffImage_eq_compl {f : F → F} (hf0 : f 0 = 0)
    (hsub : ∀ a : F, a ≠ 0 → ∃ K : Submodule (ZMod 2) F,
      Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) F ∧ diffImage f a = (K : Set F)ᶜ) :
    IsCrooked f := by
  refine ⟨hf0, ?_, ?_⟩
  · intro x y z hxy hyz hxz
    set a := x + y
    have ha : a ≠ 0 := fun h0 ↦ hxy (CharTwo.add_eq_zero.mp h0)
    obtain ⟨K, hKdim, hKeq⟩ := hsub a ha
    have hKcard : Nat.card (diffImage f a) = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
      have hsum : Nat.card (diffImage f a) + Nat.card (K : Set F) = Nat.card F := by
        have hc := natCard_add_natCard_compl (K : Set F)
        rw [← hKeq, add_comm] at hc
        exact hc
      have hpos : 0 < Module.finrank (ZMod 2) F := finrank_pos_field
      have hK_pow : Nat.card (K : Set F) = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
        change Nat.card K = _
        rw [natCard_eq_two_pow_finrank K, show Module.finrank (ZMod 2) K =
          Module.finrank (ZMod 2) F - 1 by omega]
      have hF_pow : Nat.card F = 2 ^ (Module.finrank (ZMod 2) F - 1) * 2 := by
        rw [natCard_eq_two_pow_finrank F, ← pow_succ, Nat.sub_add_cancel hpos]
      omega
    let L : Submodule (ZMod 2) F := (ZMod 2) ∙ a
    have hLdim : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton ha
    have : Finite (F ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
    have hQcard : Nat.card (F ⧸ L) = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
      have hquot : Module.finrank (ZMod 2) (F ⧸ L) = Module.finrank (ZMod 2) F - 1 := by
        have h := Submodule.finrank_quotient_add_finrank L
        omega
      rw [natCard_eq_two_pow_finrank (F ⧸ L), hquot]
    let φ : (F ⧸ L) → diffImage f a := Quotient.lift
      (fun u ↦ ⟨diffMap f a u, Set.mem_range_self u⟩)
      (fun u v huv ↦ by
        have hmk_eq : (Submodule.Quotient.mk u : F ⧸ L) = Submodule.Quotient.mk v :=
          Quotient.sound huv
        have hsub0 : (Submodule.Quotient.mk (u - v) : F ⧸ L) = 0 := by
          rw [Submodule.Quotient.mk_sub, hmk_eq, sub_self]
        have hmem : u - v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hsub0
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul, eq_comm, sub_eq_zero] at hc
          subst hc
          rfl
        · rw [one_smul, CharTwo.sub_eq_add] at hc
          have hv : v = u + a := by linear_combination -hc - u * two_eq_zero' F
          subst hv
          exact Subtype.ext (diffMap_add_self f a u).symm)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨y, u, rfl⟩
      exact ⟨Submodule.Quotient.mk u, rfl⟩
    have hφ_inj : Function.Injective φ :=
      (bijective_of_surjective_of_natCard_eq φ hφ_surj (hQcard.trans hKcard.symm)).injective
    intro hquad
    have hdiff_eq : diffMap f a x = diffMap f a z := by
      simp only [diffMap_apply, a]
      have hxa : x + (x + y) = y := CharTwo.add_cancel_left x y
      have hza : z + (x + y) = x + y + z := add_comm z (x + y)
      rw [hxa, hza]
      linear_combination hquad - (f (x + y + z) + f z) * two_eq_zero' F
    have hmk : (Submodule.Quotient.mk x : F ⧸ L) = Submodule.Quotient.mk z :=
      hφ_inj (Subtype.ext hdiff_eq)
    have hsub0 : (Submodule.Quotient.mk (x - z) : F ⧸ L) = 0 := by
      rw [Submodule.Quotient.mk_sub, hmk, sub_self]
    have hmem : x - z ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hsub0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, eq_comm, sub_eq_zero] at hc
      exact hxz hc
    · rw [one_smul, CharTwo.sub_eq_add] at hc
      have hxy_xz : x + y = x + z := hc
      exact hyz (add_left_cancel hxy_xz)
  · intro a ha x y z
    obtain ⟨K, hKdim, hKeq⟩ := hsub a ha
    have hnot : ∀ w : F, diffMap f a w ∉ K := fun w hw ↦
      (hKeq ▸ Set.mem_range_self w : diffMap f a w ∈ (K : Set F)ᶜ) hw
    have hne := add_add_ne_zero_of_notMem hKdim (hnot x) (hnot y) (hnot z)
    convert hne using 1
    simp only [diffMap_apply]
    ring

/-- **Bending--Fon-der-Flaass characterization of crooked functions**: for $f : F \to F$ with
$f(0) = 0$ over a finite field $F$ of characteristic $2$, $f$ is crooked if and only if the
images $\mathrm{Im}(D_a f)$ ($a \neq 0$) are pairwise distinct and each $\mathrm{Im}(D_a f)$ is
the complement of an $\mathbb{F}_2$-submodule $K_a \le F$ of dimension $[F : \mathbb{F}_2] - 1$. -/
theorem isCrooked_iff_diffImage {f : F → F} (hf0 : f 0 = 0) :
    IsCrooked f ↔
      (∀ a b : F, a ≠ 0 → b ≠ 0 → a ≠ b → diffImage f a ≠ diffImage f b) ∧
        ∀ a : F, a ≠ 0 → ∃ K : Submodule (ZMod 2) F,
          Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) F ∧
            diffImage f a = (K : Set F)ᶜ := by
  refine ⟨fun hf ↦ ⟨?_, fun a ha ↦ ?_⟩, fun ⟨_, hsub⟩ ↦ isCrooked_of_diffImage_eq_compl hf0 hsub⟩
  · intro a b ha hb hab heq
    obtain ⟨K, hKeq, hKdim⟩ := hf.diffImage_compl_eq_submodule ha
    have hpos : 0 < Module.finrank (ZMod 2) F := finrank_pos_field
    have hKdim1 : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) F := by omega
    have hsub_ab : diffImage f (a + b) ⊆ (K : Set F) := by
      rintro _ ⟨x, rfl⟩
      have hx_a : diffMap f a x ∉ K := by
        rw [← SetLike.mem_coe, hKeq, Set.mem_compl_iff, not_not]
        exact Set.mem_range_self x
      have hx_b : diffMap f b (x + a) ∉ K := by
        rw [← SetLike.mem_coe, hKeq, Set.mem_compl_iff, not_not, heq]
        exact Set.mem_range_self (x + a)
      have hadd_eq : diffMap f (a + b) x = diffMap f a x + diffMap f b (x + a) := by
        simp only [diffMap_apply, add_assoc]
        linear_combination -f (x + a) * two_eq_zero' F
      rw [SetLike.mem_coe, hadd_eq]
      exact add_mem_of_notMem_of_notMem hKdim1 hx_a hx_b
    have hab0 : a + b ≠ 0 := fun h0 ↦ hab (CharTwo.add_eq_zero.mp h0)
    have hcard_ab : Nat.card (diffImage f (a + b)) = 2 ^ (Module.finrank (ZMod 2) F - 1) :=
      hf.natCard_diffImage hab0
    have hcard_K : Nat.card (K : Set F) = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
      change Nat.card K = _
      rw [natCard_eq_two_pow_finrank K, hKdim]
    have heq_ab_K : diffImage f (a + b) = (K : Set F) :=
      eq_of_subset_of_natCard_eq hsub_ab (hcard_ab.trans hcard_K.symm)
    have h0_mem : (0 : F) ∈ diffImage f (a + b) := heq_ab_K ▸ K.zero_mem
    obtain ⟨x, hx⟩ := (mem_diffImage_iff f (a + b) 0).mp h0_mem
    rw [CharTwo.add_eq_zero] at hx
    exact hab0 (add_left_cancel ((hf.injective hx).trans (add_zero x).symm))
  · obtain ⟨K, hKeq, hKdim⟩ := hf.diffImage_compl_eq_submodule ha
    have hpos : 0 < Module.finrank (ZMod 2) F := finrank_pos_field
    exact ⟨K, by omega, by rw [hKeq, compl_compl]⟩

omit [CharP F 2] in
private lemma natCard_hyperplanes (n : ℕ) (hn : Module.finrank (ZMod 2) F = n) (hpos : 1 ≤ n) :
    Nat.card { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K + 1 = n } = 2 ^ n - 1 := by
  let e : { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K + 1 = n } ≃
      { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K = n - 1 } :=
    Equiv.subtypeEquivRight fun K ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [Nat.card_congr e, Submodule.natCard_finrank_eq (F := ZMod 2) (V := F) (n - 1),
    Nat.card_zmod, hn]
  have hstep := qBinom_succ_self_mul_sub_one 2 (n - 1)
  rw [Nat.sub_add_cancel hpos, (by decide : 2 - 1 = 1), mul_one] at hstep
  exact hstep

omit [CharP F 2] in
private lemma natCard_hyperplanes_mem_one (n : ℕ) (hn : Module.finrank (ZMod 2) F = n)
    (hn2 : 2 ≤ n) :
    Nat.card { K : Submodule (ZMod 2) F //
      (1 : F) ∈ K ∧ Module.finrank (ZMod 2) K + 1 = n } = 2 ^ (n - 1) - 1 := by
  let u : Submodule (ZMod 2) F := (ZMod 2) ∙ (1 : F)
  have hu_dim : Module.finrank (ZMod 2) u = 1 := finrank_span_singleton one_ne_zero
  have htop_dim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) F) = n := by
    rw [finrank_top, hn]
  let e : { K : Submodule (ZMod 2) F // (1 : F) ∈ K ∧ Module.finrank (ZMod 2) K + 1 = n } ≃
      { K : Submodule (ZMod 2) F //
        u ≤ K ∧ K ≤ ⊤ ∧ Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) u + (n - 2) } :=
    Equiv.subtypeEquivRight fun K ↦ by
      rw [hu_dim]
      refine ⟨fun ⟨h1, hdim⟩ ↦ ?_, fun ⟨huK, _, hdim⟩ ↦ ?_⟩
      · exact ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1), le_top, by omega⟩
      · exact ⟨huK (Submodule.subset_span (Set.mem_singleton _)), by omega⟩
  have hle : u ≤ (⊤ : Submodule (ZMod 2) F) := le_top
  rw [Nat.card_congr e,
    Submodule.natCard_le_and_le_and_finrank_eq (F := ZMod 2) (V := F) hle (n - 2),
    Nat.card_zmod, htop_dim, hu_dim]
  have hstep := qBinom_succ_self_mul_sub_one 2 (n - 2)
  rw [(by omega : n - 2 + 1 = n - 1), (by decide : 2 - 1 = 1), mul_one] at hstep
  exact hstep

private lemma natCard_ne_zero_eq {α : Type*} [Zero α] [Finite α] :
    Nat.card { x : α // x ≠ 0 } = Nat.card α - 1 := by
  classical
  let e : α ≃ Option { x : α // x ≠ 0 } :=
    { toFun := fun x ↦ if h : x = 0 then none else some ⟨x, h⟩
      invFun := fun o ↦ match o with | none => 0 | some x => x.val
      left_inv := fun x ↦ by by_cases h : x = 0 <;> simp [h]
      right_inv := fun o ↦ by
        cases o with
        | none => dsimp; split_ifs with h <;> [rfl; exact absurd rfl h]
        | some x => dsimp; split_ifs with h <;> [exact absurd h x.property; rfl] }
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite { x : α // x ≠ 0 }
  have hopt : Nat.card (Option { x : α // x ≠ 0 }) = Nat.card { x : α // x ≠ 0 } + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e, hopt, Nat.add_sub_cancel]

/-- **Odd-degree theorem for crooked functions**: if $f : F \to F$ is a crooked function over a
finite field $F$ of characteristic $2$, then the extension degree $[F : \mathbb{F}_2]$ is odd. -/
theorem IsCrooked.odd_finrank {f : F → F} (hf : IsCrooked f) :
    Odd (Module.finrank (ZMod 2) F) := by
  classical
  set n := Module.finrank (ZMod 2) F with hn_def
  have hn_pos : 0 < n := finrank_pos_field
  rcases eq_or_ne n 1 with hn1 | hn_ne1
  · rw [hn1]; exact odd_one
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hdiff, hsub⟩ := (isCrooked_iff_diffImage hf.map_zero).mp hf
  let ψ : { y : F // y ≠ 0 } →
      { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K + 1 = n } :=
    fun y ↦ ⟨Classical.choose (hsub y.val y.property), (Classical.choose_spec
        (hsub y.val y.property)).1⟩
  have hψ_spec : ∀ y : { y : F // y ≠ 0 }, diffImage f y.val = ((ψ y).val : Set F)ᶜ :=
    fun y ↦ (Classical.choose_spec (hsub y.val y.property)).2
  have hψ_inj : Function.Injective ψ := by
    intro y₁ y₂ hy
    by_contra hne
    have hne1 : y₁.val ≠ y₂.val := fun h ↦ hne (Subtype.ext h)
    apply hdiff y₁.val y₂.val y₁.property y₂.property hne1
    rw [hψ_spec y₁, hψ_spec y₂, hy]
  have hcard_dom : Nat.card { y : F // y ≠ 0 } = 2 ^ n - 1 := by
    rw [natCard_ne_zero_eq, natCard_eq_two_pow_finrank F, hn_def]
  have hcard_cod :
      Nat.card { K : Submodule (ZMod 2) F // Module.finrank (ZMod 2) K + 1 = n } = 2 ^ n - 1 :=
    natCard_hyperplanes n hn_def.symm (by omega)
  have hψ_bij : Function.Bijective ψ :=
    bijective_of_injective_of_natCard_eq ψ hψ_inj (hcard_dom.trans hcard_cod.symm)
  let eψ := Equiv.ofBijective ψ hψ_bij
  let BSet : Set F := { y : F | y ≠ 0 ∧ (1 : F) ∉ diffImage f y }
  let B := { y : F // y ∈ BSet }
  let eB : B ≃ { K : Submodule (ZMod 2) F //
      (1 : F) ∈ K ∧ Module.finrank (ZMod 2) K + 1 = n } :=
    { toFun := fun y ↦ ⟨(eψ ⟨y.val, y.property.1⟩).val, by
        have hmem := y.property.2
        rw [hψ_spec ⟨y.val, y.property.1⟩, Set.mem_compl_iff, not_not] at hmem
        exact hmem, (eψ ⟨y.val, y.property.1⟩).property⟩
      invFun := fun K ↦ ⟨(eψ.symm ⟨K.val, K.property.2⟩).val,
          (eψ.symm ⟨K.val, K.property.2⟩).property, by
        have hspec := hψ_spec (eψ.symm ⟨K.val, K.property.2⟩)
        have happly : eψ (eψ.symm ⟨K.val, K.property.2⟩) = ⟨K.val, K.property.2⟩ :=
            eψ.apply_symm_apply _
        have hsub_eq : (ψ (eψ.symm ⟨K.val, K.property.2⟩)).val = K.val :=
          congrArg (fun p : { M : Submodule (ZMod 2) F // Module.finrank (ZMod 2) M + 1 = n } ↦
            p.val) happly
        rw [hspec, hsub_eq, Set.mem_compl_iff, not_not]
        exact K.property.1⟩
      left_inv := fun y ↦ Subtype.ext (congrArg (fun p : { x : F // x ≠ 0 } ↦ p.val)
        (eψ.symm_apply_apply ⟨y.val, y.property.1⟩))
      right_inv := fun K ↦ Subtype.ext (congrArg
        (fun p : { M : Submodule (ZMod 2) F // Module.finrank (ZMod 2) M + 1 = n } ↦ p.val)
        (eψ.apply_symm_apply ⟨K.val, K.property.2⟩)) }
  have hcard_B : Nat.card B = 2 ^ (n - 1) - 1 := by
    rw [Nat.card_congr eB, natCard_hyperplanes_mem_one n hn_def.symm hn2]
  have hapn := (isAPN_iff_forall_ne f).mp hf.isAPN
  have hcb_not_B : ∀ {y z : F}, z ≠ 0 → crookedBilin f y z = 1 → z ∈ BSet := by
    rintro y z hz0 hyz
    refine ⟨hz0, fun ⟨u, hu⟩ ↦ hf.triple_diff_ne_zero hz0 y 0 u ?_⟩
    rw [crookedBilin_apply] at hyz; rw [diffMap_apply] at hu; rw [zero_add]
    linear_combination hyz + hu + hf.map_zero + two_eq_zero' F
  have hcb_sol : ∀ {y z : F}, y ≠ 0 → crookedBilin f y z = 1 →
      z ≠ 0 ∧ z ≠ y ∧ z ∈ BSet ∧ y + z ∈ BSet ∧
        ∀ w : F, crookedBilin f y w = 1 ↔ w = z ∨ w = y + z := by
    intro y z hy0 hyz
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [crookedBilin_zero_right, hf.map_zero] at hyz; exact zero_ne_one hyz
    have hzy : z ≠ y := by
      rintro rfl; rw [crookedBilin_self, hf.map_zero] at hyz; exact zero_ne_one hyz
    have hzB : z ∈ BSet := hcb_not_B hz0 hyz
    have hyz_cb : crookedBilin f y (y + z) = 1 := by
      rw [crookedBilin_apply] at hyz ⊢; rw [CharTwo.add_cancel_left]; linear_combination hyz
    have hyz0 : y + z ≠ 0 := fun h0 ↦ hzy (CharTwo.add_eq_zero.mp h0).symm
    have hyzB : y + z ∈ BSet := hcb_not_B hyz0 hyz_cb
    refine ⟨hz0, hzy, hzB, hyzB, fun w ↦ ?_⟩
    have heq_diff : ∀ v : F, crookedBilin f y v = 1 ↔ f (v + y) + f v = 1 + f y := fun v ↦ by
      rw [crookedBilin_apply, add_comm y v]
      exact ⟨fun h ↦ by linear_combination h - f y * two_eq_zero' F,
        fun h ↦ by linear_combination h + f y * two_eq_zero' F⟩
    rw [heq_diff w, ← (heq_diff z).mp hyz]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rcases hapn y hy0 z w hw.symm with rfl | hwzy <;>
        [exact Or.inl rfl; exact Or.inr (hwzy.trans (add_comm z y))]
    · rcases hw with rfl | rfl <;> [rfl; (rw [add_comm y z]; exact diffMap_add_self f y z)]
  let rel : B → B → Prop := fun y₁ y₂ ↦ y₁ = y₂ ∨ crookedBilin f y₁.val y₂.val = 1
  have hrel_symm : ∀ {y₁ y₂ : B}, rel y₁ y₂ → rel y₂ y₁ := by
    rintro y₁ y₂ (rfl | h) <;>
      [exact Or.inl rfl; exact Or.inr ((crookedBilin_comm f y₁.val y₂.val).symm.trans h)]
  let S : Setoid B :=
    { r := rel
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ hrel_symm h
          trans := by
            rintro y₁ y₂ y₃ (rfl | h12) h23
            · exact h23
            · rcases h23 with rfl | h23
              · exact Or.inr h12
              · obtain ⟨_, _, _, _, hsol⟩ :=
                  hcb_sol y₂.property.1 ((crookedBilin_comm f y₁.val y₂.val).symm.trans h12)
                rcases (hsol y₃.val).mp h23 with h31 | h321
                · exact Or.inl (Subtype.ext h31.symm)
                · refine Or.inr ?_
                  rw [h321, add_comm y₂.val y₁.val, crookedBilin_apply, CharTwo.add_cancel_left]
                  rw [crookedBilin_apply] at h12; linear_combination h12 } }
  have hfiber_card : ∀ q : Quotient S, Nat.card { w : B // (⟦w⟧ : Quotient S) = q } = 3 := by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    have hy_compl : (1 : F) ∈ (diffImage f y.val)ᶜ := y.property.2
    rw [hf.diffImage_compl_eq_crookedBilin y.property.1] at hy_compl
    obtain ⟨z, hz⟩ := hy_compl
    obtain ⟨hz0, hzy, hzB, hyzB, hsol⟩ := hcb_sol y.property.1 hz
    let zB : B := ⟨z, hzB⟩
    let yzB : B := ⟨y.val + z, hyzB⟩
    have hyz_cb : crookedBilin f y.val (y.val + z) = 1 := by
      rw [crookedBilin_apply] at hz ⊢; rw [CharTwo.add_cancel_left]; linear_combination hz
    have hyz_ne_y : y.val + z ≠ y.val :=
        fun h0 ↦ hz0 (add_left_cancel (h0.trans (add_zero y.val).symm))
    have hyz_ne_z : y.val + z ≠ z :=
        fun h0 ↦ y.property.1 (add_right_cancel (h0.trans (zero_add z).symm))
    have hf3_y : (if y.val = y.val then (0 : Fin 3) else if y.val = z then 1 else 2) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hf3_z : (if z = y.val then (0 : Fin 3) else if z = z then 1 else 2) = 1 := by
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hzy h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hf3_yz :
        (if y.val + z = y.val then (0 : Fin 3) else if y.val + z = z then 1 else 2) = 2 := by
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hyz_ne_y h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hyz_ne_z h)]
    let e3 : { w : B // (⟦w⟧ : Quotient S) = ⟦y⟧ } ≃ Fin 3 :=
      { toFun := fun w ↦ if w.val.val = y.val then 0 else if w.val.val = z then 1 else 2
        invFun := fun i ↦ match i with
          | ⟨0, _⟩ => ⟨y, rfl⟩
          | ⟨1, _⟩ => ⟨zB, Quotient.sound (hrel_symm (Or.inr hz))⟩
          | ⟨2, _⟩ => ⟨yzB, Quotient.sound (hrel_symm (Or.inr hyz_cb))⟩
        left_inv := fun w ↦ by
          apply Subtype.ext; apply Subtype.ext
          rcases Quotient.exact w.property.symm with hyw_eq | hyw
          · have hwy1 : w.val.val = y.val := congrArg (fun b : B ↦ b.val) hyw_eq.symm
            dsimp; rw [hwy1, hf3_y]
          · rcases (hsol w.val.val).mp hyw with hwz | hwyz
            · dsimp; rw [hwz, hf3_z]
            · dsimp; rw [hwyz, hf3_yz]
        right_inv := fun i ↦ by
          fin_cases i
          · dsimp; rw [hf3_y]
          · dsimp; rw [hf3_z]
          · dsimp; rw [hf3_yz] }
    rw [Nat.card_congr e3, Nat.card_fin]
  have hB_mul : Nat.card B = Nat.card (Quotient S) * 3 := by
    let _ := Fintype.ofFinite B
    let _ := Fintype.ofFinite (Quotient S)
    have hsigma : B ≃ Σ q : Quotient S, { w : B // (⟦w⟧ : Quotient S) = q } :=
      (Equiv.sigmaFiberEquiv (fun w : B ↦ (⟦w⟧ : Quotient S))).symm
    rw [Nat.card_congr hsigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : ∑ q : Quotient S, Fintype.card { w : B // (⟦w⟧ : Quotient S) = q } =
        ∑ _q : Quotient S, 3 :=
      Finset.sum_congr rfl fun q _ ↦ by rw [← Nat.card_eq_fintype_card, hfiber_card q]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hdvd : 3 ∣ 2 ^ (n - 1) - 1 := ⟨Nat.card (Quotient S), by rw [← hcard_B, hB_mul, mul_comm]⟩
  have heven_m : Even (n - 1) := by
    by_contra hodd_m
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd_m
    have hpow_ge : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
    have hzmod : ((2 ^ (n - 1) - 1 : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ (n - 1) - 1) 3).mpr hdvd
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hzmod
    have hpow_eval : (2 : ZMod 3) ^ (n - 1) = 2 := by
      rw [hk, pow_add, pow_mul, pow_one, (by decide : ((2 : ZMod 3) ^ 2) = 1), one_pow, one_mul]
    rw [hpow_eval] at hzmod
    exact absurd hzmod (by decide)
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact heven_m.add_one

end CrookedCharacterization

/-! ### 3. Equivalence Relations and Crooked Invariance -/

section Equivalence

variable {F : Type*} [Field F] [Module (ZMod 2) F]

/-- Two functions $f, f' : F \to F$ are *affine equivalent* (preserving the origin) if there exist
$\mathbb{F}_2$-linear automorphisms $L_1, L_2 : F \simeq_{\mathbb{F}_2} F$ and a shift
$\alpha \in F$ such that $f'(x) = L_1(f(L_2 x + \alpha)) + L_1(f(\alpha))$ for all $x \in F$. -/
def AreAffineEquivalent (f f' : F → F) : Prop :=
  ∃ (L₁ L₂ : F ≃ₗ[ZMod 2] F) (α : F), ∀ x : F, f' x = L₁ (f (L₂ x + α)) + L₁ (f α)

/-- Definitional unfolding of `FiniteField.AreAffineEquivalent`. -/
theorem areAffineEquivalent_def (f f' : F → F) :
    AreAffineEquivalent f f' ↔
      ∃ (L₁ L₂ : F ≃ₗ[ZMod 2] F) (α : F), ∀ x : F, f' x = L₁ (f (L₂ x + α)) + L₁ (f α) :=
  Iff.rfl

/-- Reflexivity of `FiniteField.AreAffineEquivalent` for functions fixing $0$. -/
theorem AreAffineEquivalent.refl {f : F → F} (hf0 : f 0 = 0) : AreAffineEquivalent f f :=
  ⟨LinearEquiv.refl (ZMod 2) F, LinearEquiv.refl (ZMod 2) F, 0, fun x ↦ by simp [hf0]⟩

/-- Symmetry of `FiniteField.AreAffineEquivalent` when the source function fixes $0$. -/
theorem AreAffineEquivalent.symm [CharP F 2] {f f' : F → F} (hf0 : f 0 = 0)
    (h : AreAffineEquivalent f f') : AreAffineEquivalent f' f := by
  obtain ⟨L₁, L₂, α, hfx⟩ := h
  refine ⟨L₁.symm, L₂.symm, L₂.symm α, fun x ↦ ?_⟩
  have h1 : f' (L₂.symm x + L₂.symm α) = L₁ (f x) + L₁ (f α) := by
    rw [hfx (L₂.symm x + L₂.symm α), map_add, L₂.apply_symm_apply, L₂.apply_symm_apply,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h2 : f' (L₂.symm α) = L₁ (f α) := by
    rw [hfx (L₂.symm α), L₂.apply_symm_apply, CharTwo.add_self_eq_zero, hf0, map_zero, zero_add]
  rw [h1, h2, map_add, L₁.symm_apply_apply, L₁.symm_apply_apply, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- Transitivity of `FiniteField.AreAffineEquivalent`. -/
theorem AreAffineEquivalent.trans [CharP F 2] {f f' f'' : F → F}
    (h₁ : AreAffineEquivalent f f') (h₂ : AreAffineEquivalent f' f'') :
    AreAffineEquivalent f f'' := by
  obtain ⟨L₁, L₂, α, hfx⟩ := h₁
  obtain ⟨M₁, M₂, β, hfx'⟩ := h₂
  refine ⟨L₁.trans M₁, M₂.trans L₂, L₂ β + α, fun x ↦ ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [hfx' x, hfx (M₂ x + β), hfx β, map_add, map_add, map_add]
  simp only [add_assoc]
  rw [add_comm (M₁ (L₁ (f (L₂ β + α)))) (M₁ (L₁ (f α))), ← add_assoc (M₁ (L₁ (f α))),
    CharTwo.add_self_eq_zero, zero_add]

/-- Two functions $f, f' : F \to F$ are *linearly equivalent* if there exist
$\mathbb{F}_2$-linear automorphisms $L_1, L_2 : F \simeq_{\mathbb{F}_2} F$ such that
$f'(x) = L_1(f(L_2 x))$ for all $x \in F$. -/
def AreLinearlyEquivalent (f f' : F → F) : Prop :=
  ∃ (L₁ L₂ : F ≃ₗ[ZMod 2] F), ∀ x : F, f' x = L₁ (f (L₂ x))

/-- Definitional unfolding of `FiniteField.AreLinearlyEquivalent`. -/
theorem areLinearlyEquivalent_def (f f' : F → F) :
    AreLinearlyEquivalent f f' ↔
      ∃ (L₁ L₂ : F ≃ₗ[ZMod 2] F), ∀ x : F, f' x = L₁ (f (L₂ x)) :=
  Iff.rfl

/-- Reflexivity of `FiniteField.AreLinearlyEquivalent`. -/
theorem AreLinearlyEquivalent.refl (f : F → F) : AreLinearlyEquivalent f f :=
  ⟨LinearEquiv.refl (ZMod 2) F, LinearEquiv.refl (ZMod 2) F, fun _ ↦ rfl⟩

/-- Symmetry of `FiniteField.AreLinearlyEquivalent`. -/
theorem AreLinearlyEquivalent.symm {f f' : F → F} (h : AreLinearlyEquivalent f f') :
    AreLinearlyEquivalent f' f := by
  obtain ⟨L₁, L₂, hfx⟩ := h
  exact ⟨L₁.symm, L₂.symm,
    fun x ↦ by rw [hfx (L₂.symm x), L₂.apply_symm_apply, L₁.symm_apply_apply]⟩

/-- Transitivity of `FiniteField.AreLinearlyEquivalent`. -/
theorem AreLinearlyEquivalent.trans {f f' f'' : F → F}
    (h₁ : AreLinearlyEquivalent f f') (h₂ : AreLinearlyEquivalent f' f'') :
    AreLinearlyEquivalent f f'' := by
  obtain ⟨L₁, L₂, hfx⟩ := h₁
  obtain ⟨M₁, M₂, hfx'⟩ := h₂
  exact ⟨L₁.trans M₁, M₂.trans L₂, fun x ↦ by simp only [LinearEquiv.trans_apply, hfx', hfx]⟩

/-- Linear equivalence implies affine equivalence for functions fixing $0$. -/
theorem AreLinearlyEquivalent.areAffineEquivalent {f f' : F → F} (hf0 : f 0 = 0)
    (h : AreLinearlyEquivalent f f') : AreAffineEquivalent f f' := by
  obtain ⟨L₁, L₂, hfx⟩ := h
  exact ⟨L₁, L₂, 0, fun x ↦ by simp [hfx x, hf0]⟩

/-- Two functions $f, f' : F \to F$ are *extended affine (EA) equivalent* if there exist
$\mathbb{F}_2$-affine automorphisms $A_1, A_2 : F \simeq_{\mathbb{F}_2}^{\mathrm{aff}} F$ and an
$\mathbb{F}_2$-affine map $A_3 : F \to_{\mathbb{F}_2}^{\mathrm{aff}} F$ such that
$f'(x) = A_1(f(A_2 x)) + A_3 x$ for all $x \in F$. -/
def AreEAEquivalent (f f' : F → F) : Prop :=
  ∃ (A₁ A₂ : F ≃ᵃ[ZMod 2] F) (A₃ : F →ᵃ[ZMod 2] F), ∀ x : F, f' x = A₁ (f (A₂ x)) + A₃ x

/-- Definitional unfolding of `FiniteField.AreEAEquivalent`. -/
theorem areEAEquivalent_def (f f' : F → F) :
    AreEAEquivalent f f' ↔
      ∃ (A₁ A₂ : F ≃ᵃ[ZMod 2] F) (A₃ : F →ᵃ[ZMod 2] F), ∀ x : F, f' x = A₁ (f (A₂ x)) + A₃ x :=
  Iff.rfl

/-- Reflexivity of `FiniteField.AreEAEquivalent`. -/
theorem AreEAEquivalent.refl (f : F → F) : AreEAEquivalent f f :=
  ⟨AffineEquiv.refl (ZMod 2) F, AffineEquiv.refl (ZMod 2) F, AffineMap.const (ZMod 2) F 0,
    fun x ↦ by simp⟩

/-- Symmetry of `FiniteField.AreEAEquivalent`. -/
theorem AreEAEquivalent.symm [CharP F 2] {f f' : F → F} (h : AreEAEquivalent f f') :
    AreEAEquivalent f' f := by
  obtain ⟨A₁, A₂, A₃, hfx⟩ := h
  refine ⟨A₁.symm, A₂.symm, A₁.symm.linear.toAffineMap.comp (A₃.comp A₂.symm.toAffineMap),
    fun x ↦ ?_⟩
  simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, LinearMap.coe_toAffineMap]
  have h1 : f' (A₂.symm x) = A₃ (A₂.symm x) + A₁ (f x) := by
    rw [hfx (A₂.symm x), A₂.apply_symm_apply, add_comm]
  have hlin : A₁.symm (A₃ (A₂.symm x) + A₁ (f x)) =
      A₁.symm.linear (A₃ (A₂.symm x)) + A₁.symm (A₁ (f x)) := by
    rw [← vadd_eq_add, AffineEquiv.map_vadd, vadd_eq_add]
  rw [h1, hlin, A₁.symm_apply_apply]
  linear_combination -A₁.symm.linear (A₃ (A₂.symm x)) * two_eq_zero' F

/-- Transitivity of `FiniteField.AreEAEquivalent`. -/
theorem AreEAEquivalent.trans {f f' f'' : F → F}
    (h₁ : AreEAEquivalent f f') (h₂ : AreEAEquivalent f' f'') :
    AreEAEquivalent f f'' := by
  obtain ⟨A₁, A₂, A₃, hfx⟩ := h₁
  obtain ⟨B₁, B₂, B₃, hfx'⟩ := h₂
  refine ⟨A₁.trans B₁, B₂.trans A₂,
    B₁.linear.toAffineMap.comp (A₃.comp B₂.toAffineMap) + B₃, fun x ↦ ?_⟩
  simp only [AffineEquiv.trans_apply]
  rw [hfx' x, hfx (B₂ x), add_comm (A₁ (f (A₂ (B₂ x)))) (A₃ (B₂ x))]
  have hlin : B₁ (A₃ (B₂ x) + A₁ (f (A₂ (B₂ x)))) =
      B₁.linear (A₃ (B₂ x)) + B₁ (A₁ (f (A₂ (B₂ x)))) := by
    rw [← vadd_eq_add, AffineEquiv.map_vadd, vadd_eq_add]
  rw [hlin]
  change B₁.linear (A₃ (B₂ x)) + B₁ (A₁ (f (A₂ (B₂ x)))) + B₃ x =
    B₁ (A₁ (f (A₂ (B₂ x)))) + (B₁.linear (A₃ (B₂ x)) + B₃ x)
  rw [add_comm (B₁.linear (A₃ (B₂ x))), add_assoc]

/-- Affine equivalence implies EA equivalence. -/
theorem AreAffineEquivalent.areEAEquivalent {f f' : F → F} (h : AreAffineEquivalent f f') :
    AreEAEquivalent f f' := by
  obtain ⟨L₁, L₂, α, hfx⟩ := h
  refine ⟨L₁.toAffineEquiv, L₂.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 2) F α),
    AffineMap.const (ZMod 2) F (L₁ (f α)), fun x ↦ ?_⟩
  simp [hfx x, add_comm α]

/-- Linear equivalence implies EA equivalence. -/
theorem AreLinearlyEquivalent.areEAEquivalent {f f' : F → F} (h : AreLinearlyEquivalent f f') :
    AreEAEquivalent f f' := by
  obtain ⟨L₁, L₂, hfx⟩ := h
  exact ⟨L₁.toAffineEquiv, L₂.toAffineEquiv, AffineMap.const (ZMod 2) F 0, fun x ↦ by
    simp [hfx x]⟩

/-- Crookedness is preserved under affine equivalence. -/
theorem IsCrooked.of_areAffineEquivalent [CharP F 2] {f f' : F → F} (hf : IsCrooked f)
    (h : AreAffineEquivalent f f') : IsCrooked f' := by
  obtain ⟨L₁, L₂, α, hfx⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp [hfx 0, CharTwo.add_self_eq_zero]
  · intro x y z hxy hyz hxz
    have hsum : L₂ (x + y + z) + α = (L₂ x + α) + (L₂ y + α) + (L₂ z + α) := by
      rw [map_add, map_add]
      linear_combination -α * two_eq_zero' F
    have hquad := hf.quad_ne_zero
      (fun h ↦ hxy (L₂.injective (add_right_cancel (b := α) h)))
      (fun h ↦ hyz (L₂.injective (add_right_cancel (b := α) h)))
      (fun h ↦ hxz (L₂.injective (add_right_cancel (b := α) h)))
    rw [hfx x, hfx y, hfx z, hfx (x + y + z), hsum]
    intro h0
    apply hquad; apply L₁.injective
    rw [L₁.map_zero, map_add, map_add, map_add]
    linear_combination h0 - 2 * (L₁ (f α) * two_eq_zero' F)
  · intro a ha x y z
    have ha' : L₂ a ≠ 0 := fun h0 ↦ ha (L₂.injective (h0.trans L₂.map_zero.symm))
    have ht := hf.triple_diff_ne_zero ha' (L₂ x + α) (L₂ y + α) (L₂ z + α)
    have hadd : ∀ w : F, L₂ (w + a) + α = (L₂ w + α) + L₂ a := fun w ↦ by rw [map_add]; ring
    rw [hfx x, hfx y, hfx z, hfx (x + a), hfx (y + a), hfx (z + a), hadd x, hadd y, hadd z]
    intro h0
    apply ht; apply L₁.injective
    rw [L₁.map_zero, map_add, map_add, map_add, map_add, map_add]
    linear_combination h0 - 3 * (L₁ (f α) * two_eq_zero' F)

/-- Crookedness is preserved under linear equivalence. -/
theorem IsCrooked.of_areLinearlyEquivalent [CharP F 2] {f f' : F → F} (hf : IsCrooked f)
    (h : AreLinearlyEquivalent f f') : IsCrooked f' :=
  hf.of_areAffineEquivalent (h.areAffineEquivalent hf.map_zero)

end Equivalence

/-! ### 4. Concrete Base-Case Witness and Even-Degree Nonexistence -/

section Witnesses

/-- Positive base-case witness: the identity function $\mathrm{id} : \mathbb{F}_2 \to \mathbb{F}_2$
is crooked. -/
theorem isCrooked_id_zmod_two : IsCrooked (id : ZMod 2 → ZMod 2) := by
  refine ⟨rfl, fun x y z hxy hyz hxz ↦ ?_, fun a ha x y z ↦ ?_⟩
  · revert x y z hxy hyz hxz; decide
  · revert a ha x y z; decide

/-- Negative even-degree witness: over a finite field $F$ of characteristic $2$ whose degree
$[F : \mathbb{F}_2]$ is even, no function $f : F \to F$ is crooked. -/
theorem not_isCrooked_of_even_finrank {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Module (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) (f : F → F) :
    ¬ IsCrooked f :=
  fun hf ↦ Nat.not_odd_iff_even.mpr heven hf.odd_finrank

end Witnesses

end FiniteField
