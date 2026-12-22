/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.SpecialInverseUnits

import Mathlib.GroupTheory.CoprodI

/-!
# Gray's $E$-Unitary Special Inverse Monoid Construction $M_{Q,W}$

This module formalizes Gray's special inverse monoid construction $M_{Q,W}$
(`SpecialInverseMonoid.grayConstructionRelSet`) and its structural properties unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Maximal group quotient `(M1)` and expanded presentation `(M2)`**: the canonical isomorphism
   onto $G_Q = \mathrm{Gp}\langle A, t \mid Q \rangle$ (`grayMaxGroupQuotientEquiv`) and the
   congruence/monoid equivalence (`grayConstructionConEqAlt`, `grayConstructionEquivAlt`) with
   the expanded presentation equating $a_j a_j^{-1} = a_j^{-1} a_j = 1$,
   $t w_l t^{-1} t w_l^{-1} t^{-1} = 1$, and $r_i = 1$.
2. **Invertibility and bicyclic quotient `(M3)`–`(M5)`**: two-sided invertibility of generators
   $a \in A$, right-invertibility of $t w_l t^{-1}$ and (when `W ≠ []`) of $t$, the surjective
   homomorphism onto `Semigroup.BicyclicMonoid`, and non-invertibility of $t$.
3. **Gray's $E$-unitarity theorem and embeddings**: unconditional proof that $M_{Q,W}$ is
   $E$-unitary (`SpecialInverseMonoid.isEUnitary_grayConstruction`) via idempotent-quotient
   reduction modulo $\sigma$ and normal forms in $K_Q \ast F_t$, together with embeddings of
   right units and the unit group into $G_Q$.
4. **Base cases and sharpness**: explicit identifications of the free base case
   `FreeInverseMonoid Unit` and bicyclic base case `Semigroup.BicyclicMonoid`, plus a partial
   bijection witness showing that omitting a generator from $A$ breaks $E$-unitarity.

## Main definitions

* `FreeMonoid.idempotentChainWord`: formal word
  $e(u_1, \dots, u_m) = u_1 \overline{u}_1 \cdots u_m \overline{u}_m$.
* `SpecialInverseMonoid.grayEmbedWord`, `SpecialInverseMonoid.grayPrefixWordList`,
  `SpecialInverseMonoid.grayPrefixFactor`, `SpecialInverseMonoid.grayConstructionRelSet`,
  `SpecialInverseMonoid.grayConstructionAltRelSet`: embedding of signed words, guard prefix
  list, prefix idempotent factor $f$, defining relator set of $M_{Q,W}$, and expanded relators.
* `SpecialInverseMonoid.grayConstructionEquivAlt`,
  `SpecialInverseMonoid.grayMaxGroupQuotientEquiv`, `SpecialInverseMonoid.grayToBicyclicHom`:
  expanded-presentation isomorphism, maximal group quotient equivalence, and bicyclic projection.
* `SpecialInverseMonoid.grayConstructionUnitFreeEquiv`,
  `SpecialInverseMonoid.grayConstructionUnitBicyclicEquiv`: explicit base-case isomorphisms onto
  `FreeInverseMonoid Unit` and `Semigroup.BicyclicMonoid`.

## Main results

* `FreeMonoid.idempotentChainWord_append`, `FreeMonoid.toFreeGroup_idempotentChainWord`,
  `InverseMonoid.evalSigned_eq_one_of_idempotentChainWord_eq_one`,
  `InverseMonoid.evalSigned_eq_one_of_idempotentChainWord_mul_eq_one`: idempotent-chain
  reductions in free groups and inverse monoids.
* `SpecialInverseMonoid.grayConstructionConEqAlt`,
  `SpecialInverseMonoid.isUnit_of_grayConstruction`,
  `SpecialInverseMonoid.mem_rightUnitSubmonoid_t_conj_grayConstruction`,
  `SpecialInverseMonoid.mem_rightUnitSubmonoid_t_grayConstruction`,
  `SpecialInverseMonoid.grayToBicyclicHom_surjective`,
  `SpecialInverseMonoid.not_isUnit_t_grayConstruction`: properties `(M2)`–`(M5)` of $M_{Q,W}$.
* `SpecialInverseMonoid.isEUnitary_grayConstruction`: Gray's $E$-unitarity theorem.
* `SpecialInverseMonoid.toPresentedGroup_injOn_rightUnitSubmonoid_grayConstruction`,
  `SpecialInverseMonoid.toPresentedGroup_units_injective_grayConstruction`: embeddings of right
  units and units into $G_Q$.
* `SpecialInverseMonoid.isEUnitary_grayConstruction_unit_free`,
  `SpecialInverseMonoid.isEUnitary_grayConstruction_unit_bicyclic`,
  `SpecialInverseMonoid.exists_not_isEUnitary_grayConstruction_missing_generator`: base cases and
  sharpness witness.

## References

* Robert D. Gray, *Undecidability of the word problem for one-relator inverse monoids via
  right-angled Artin subgroups of one-relator groups*, Inventiones mathematicae **219** (2020),
  987–1008, `doi:10.1007/s00222-019-00920-2`, `arXiv:1902.03822` (Lemma 3.3 and Theorem 3.8).
* Sergei V. Ivanov, Stuart W. Margolis, and John C. Meakin, *On one-relator inverse monoids and
  one-relator groups*, Journal of Pure and Applied Algebra (2001),
  `doi:10.1016/s0022-4049(00)00075-x`.
* Stuart W. Margolis and John C. Meakin, *E-unitary inverse monoids and the Cayley graph of a group
  presentation*, Journal of Pure and Applied Algebra (1989), `doi:10.1016/0022-4049(89)90052-2`.
* Joseph B. Stephen, *Presentations of inverse monoids*, Journal of Pure and Applied Algebra
  (1990), `doi:10.1016/0022-4049(90)90057-o`.
* Mark V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific
  Publishing Co., Singapore, 1998, ISBN `981-02-3316-7`, `doi:10.1142/3645`.
* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).

## Tags

special inverse monoid, E-unitary inverse monoid, Gray construction, maximal group quotient,
free product of groups
-/

public section

universe u

namespace FreeMonoid

/-- Formal idempotent chain word
$e(u_1, \dots, u_m) = u_1 \overline{u}_1 \cdots u_m \overline{u}_m$ in
`FreeMonoid (β × Bool)`. -/
@[expose] def idempotentChainWord {β : Type u} :
    List (FreeMonoid (β × Bool)) → FreeMonoid (β × Bool)
  | [] => 1
  | u :: us => (u * PaperLib.FreeMonoid.wordInv u) * idempotentChainWord us

@[simp, grind =] theorem idempotentChainWord_nil {β : Type u} :
    idempotentChainWord ([] : List (FreeMonoid (β × Bool))) = 1 := rfl

@[simp, grind =] theorem idempotentChainWord_cons {β : Type u} (u : FreeMonoid (β × Bool))
    (us : List (FreeMonoid (β × Bool))) :
    idempotentChainWord (u :: us) =
      (u * PaperLib.FreeMonoid.wordInv u) * idempotentChainWord us := rfl

/-- `idempotentChainWord` respects list concatenation. -/
theorem idempotentChainWord_append {β : Type u} (L₁ L₂ : List (FreeMonoid (β × Bool))) :
    idempotentChainWord (L₁ ++ L₂) = idempotentChainWord L₁ * idempotentChainWord L₂ := by
  induction L₁ with
  | nil => simp
  | cons u us ih => simp [ih, mul_assoc]

/-- Every formal idempotent chain word freely reduces to `1` in `FreeGroup β`. -/
@[simp] theorem toFreeGroup_idempotentChainWord {β : Type u}
    (L : List (FreeMonoid (β × Bool))) :
    PaperLib.FreeMonoid.toFreeGroup (idempotentChainWord L) = 1 := by
  induction L with
  | nil => simp
  | cons u us ih => simp [ih]

end FreeMonoid

namespace InverseMonoid

section IdempotentChain

private theorem eq_one_and_eq_one_of_isIdempotentElem_mul {M : Type*} [Monoid M] {e y : M}
    (he : IsIdempotentElem e) (hey : e * y = 1) : e = 1 ∧ y = 1 := by
  have he1 : e = 1 := by
    calc e = e * 1 := (mul_one e).symm
      _ = e * (e * y) := by rw [hey]
      _ = (e * e) * y := (mul_assoc e e y).symm
      _ = e * y := by rw [he.eq]
      _ = 1 := hey
  exact ⟨he1, by simpa only [he1, one_mul] using hey⟩

private theorem isIdempotentElem_evalSigned_idempotentChainWord {β M : Type*} [InverseMonoid M]
    (f : β → M) (L : List (FreeMonoid (β × Bool))) :
    IsIdempotentElem (FreeInverseMonoid.evalSignedWord f (FreeMonoid.idempotentChainWord L)) := by
  induction L with
  | nil => simp [IsIdempotentElem]
  | cons u us ih =>
    rw [FreeMonoid.idempotentChainWord_cons, FreeInverseMonoid.evalSignedWord_mul,
      FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_wordInv]
    have hu : FreeInverseMonoid.evalSignedWord f u *
        star (FreeInverseMonoid.evalSignedWord f u) ∈ InverseSemigroup.idempotents M :=
      InverseSemigroup.mul_star_self_mem_idempotents _
    have hus : FreeInverseMonoid.evalSignedWord f (FreeMonoid.idempotentChainWord us) ∈
        InverseSemigroup.idempotents M :=
      InverseSemigroup.mem_idempotents_iff.mpr ih.eq
    exact InverseSemigroup.mem_idempotents_iff.mp (InverseSemigroup.mul_mem_idempotents hu hus)

/-- In any inverse monoid `M`, if `evalSignedWord f (idempotentChainWord L) = 1`, then every factor
`u ∈ L` satisfies `evalSignedWord f (u * wordInv u) = 1`. -/
theorem evalSigned_eq_one_of_idempotentChainWord_eq_one {β M : Type*} [InverseMonoid M]
    (f : β → M) {L : List (FreeMonoid (β × Bool))}
    (hL : FreeInverseMonoid.evalSignedWord f (FreeMonoid.idempotentChainWord L) = 1) :
    ∀ u ∈ L, FreeInverseMonoid.evalSignedWord f (u * PaperLib.FreeMonoid.wordInv u) = 1 := by
  induction L with
  | nil => intro u hu; cases hu
  | cons v vs ih =>
    rw [FreeMonoid.idempotentChainWord_cons, FreeInverseMonoid.evalSignedWord_mul] at hL
    have hv : IsIdempotentElem
        (FreeInverseMonoid.evalSignedWord f (v * PaperLib.FreeMonoid.wordInv v)) := by
      rw [FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_wordInv]
      exact InverseSemigroup.mem_idempotents_iff.mp
        (InverseSemigroup.mul_star_self_mem_idempotents _)
    obtain ⟨hv1, hvs1⟩ := eq_one_and_eq_one_of_isIdempotentElem_mul hv hL
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hv1
    · exact ih hvs1 u hu'

/-- If `evalSignedWord f (idempotentChainWord L * r) = 1` in an inverse monoid `M`, then
`evalSignedWord f r = 1` and `evalSignedWord f (u * wordInv u) = 1` for every `u ∈ L`. -/
theorem evalSigned_eq_one_of_idempotentChainWord_mul_eq_one {β M : Type*} [InverseMonoid M]
    (f : β → M) {L : List (FreeMonoid (β × Bool))} {r : FreeMonoid (β × Bool)}
    (h : FreeInverseMonoid.evalSignedWord f (FreeMonoid.idempotentChainWord L * r) = 1) :
    FreeInverseMonoid.evalSignedWord f r = 1 ∧
      ∀ u ∈ L, FreeInverseMonoid.evalSignedWord f (u * PaperLib.FreeMonoid.wordInv u) = 1 := by
  rw [FreeInverseMonoid.evalSignedWord_mul] at h
  obtain ⟨hL1, hr1⟩ := eq_one_and_eq_one_of_isIdempotentElem_mul
    (isIdempotentElem_evalSigned_idempotentChainWord f L) h
  exact ⟨hr1, evalSigned_eq_one_of_idempotentChainWord_eq_one f hL1⟩

end IdempotentChain

end InverseMonoid

namespace SpecialInverseMonoid

section GrayConstruction

/-- Canonical embedding `FreeMonoid (α × Bool) →* FreeMonoid (Option α × Bool)` mapping `a : α`
to `some a`, leaving `none` as the distinguished stable letter $t$. -/
@[expose] def grayEmbedWord {α : Type u} :
    FreeMonoid (α × Bool) →* FreeMonoid (Option α × Bool) :=
  FreeMonoid.map (Prod.map some id)

/-- Definitional unfolding of `SpecialInverseMonoid.grayEmbedWord`. -/
theorem grayEmbedWord_def {α : Type u} :
    (grayEmbedWord (α := α)) = FreeMonoid.map (Prod.map some id) := rfl

@[simp, grind =] theorem grayEmbedWord_of {α : Type u} (a : α) (b : Bool) :
    grayEmbedWord (FreeMonoid.of (a, b)) = FreeMonoid.of (some a, b) := rfl

@[simp, grind =] theorem grayEmbedWord_wordInv {α : Type u} (w : FreeMonoid (α × Bool)) :
    grayEmbedWord (PaperLib.FreeMonoid.wordInv w) =
      PaperLib.FreeMonoid.wordInv (grayEmbedWord w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul p u ih =>
    rcases p with ⟨a, b⟩
    simp only [map_mul, PaperLib.FreeMonoid.wordInv_mul, grayEmbedWord_of,
      PaperLib.FreeMonoid.wordInv_of, PaperLib.FreeMonoid.signedInv_mk, ih]

/-- Signed words whose `u * u⁻¹` idempotents make up Gray's prefix factor `f`:
$a_1, \dots, a_n$, then $t w_1 t^{-1}, \dots, t w_k t^{-1}$, then $a_1^{-1}, \dots, a_n^{-1}$. -/
@[expose] def grayPrefixWordList {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool))) :
    List (FreeMonoid (Option α × Bool)) :=
  A.map (fun a ↦ FreeMonoid.of (some a, true)) ++
    W.map (fun w ↦ FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) ++
    A.map (fun a ↦ FreeMonoid.of (some a, false))

/-- Definitional unfolding of `SpecialInverseMonoid.grayPrefixWordList`. -/
theorem grayPrefixWordList_def {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool))) :
    grayPrefixWordList A W =
      A.map (fun a ↦ FreeMonoid.of (some a, true)) ++
        W.map
          (fun w ↦ FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) ++
        A.map (fun a ↦ FreeMonoid.of (some a, false)) := rfl

/-- Gray's prefix factor $f = e(a_1, \dots, a_n, t w_1 t^{-1}, \dots, t w_k t^{-1},
a_1^{-1}, \dots, a_n^{-1})$ in `FreeMonoid (Option α × Bool)`. -/
@[expose] def grayPrefixFactor {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool))) :
    FreeMonoid (Option α × Bool) :=
  FreeMonoid.idempotentChainWord (grayPrefixWordList A W)

/-- Definitional unfolding of `SpecialInverseMonoid.grayPrefixFactor`. -/
theorem grayPrefixFactor_def {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool))) :
    grayPrefixFactor A W = FreeMonoid.idempotentChainWord (grayPrefixWordList A W) := rfl

@[simp] theorem toFreeGroup_grayPrefixFactor {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) :
    PaperLib.FreeMonoid.toFreeGroup (grayPrefixFactor A W) = 1 :=
  FreeMonoid.toFreeGroup_idempotentChainWord (grayPrefixWordList A W)

/-- Defining relator set of Gray's inverse monoid construction $M_{Q,W}$ (`Q = insert r₁ Q'`):
$f r_1 = 1$ together with $r = 1$ for $r \in Q'$. When `Q' = ∅`, this is a single relator
`{grayPrefixFactor A W * grayEmbedWord r₁}`. -/
@[expose] def grayConstructionRelSet {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) : Set (FreeMonoid (Option α × Bool)) :=
  insert (grayPrefixFactor A W * grayEmbedWord r₁) (grayEmbedWord '' Q')

/-- Definitional unfolding of `SpecialInverseMonoid.grayConstructionRelSet`. -/
theorem grayConstructionRelSet_def {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    grayConstructionRelSet A W r₁ Q' =
      insert (grayPrefixFactor A W * grayEmbedWord r₁) (grayEmbedWord '' Q') := rfl

/-- Expanded relator set corresponding to presentation `(M2)` of $M_{Q,W}$, equating all
$r \in \{r_1\} \cup Q'$ to $1$ together with $a a^{-1} = 1$, $a^{-1} a = 1$ ($a \in A$), and
$(t w t^{-1})(t w^{-1} t^{-1}) = 1$ ($w \in W$). -/
@[expose] def grayConstructionAltRelSet {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) : Set (FreeMonoid (Option α × Bool)) :=
  (grayEmbedWord '' insert r₁ Q') ∪
    ((fun u ↦ u * PaperLib.FreeMonoid.wordInv u) '' {u | u ∈ grayPrefixWordList A W})

/-- Definitional unfolding of `SpecialInverseMonoid.grayConstructionAltRelSet`. -/
theorem grayConstructionAltRelSet_def {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    grayConstructionAltRelSet A W r₁ Q' =
      (grayEmbedWord '' insert r₁ Q') ∪
        ((fun u ↦ u * PaperLib.FreeMonoid.wordInv u) '' {u | u ∈ grayPrefixWordList A W}) := rfl

private theorem evalSigned_grayPrefixFactor_eq_one_of_alt {α M : Type*} [InverseMonoid M]
    (A : List α) (W : List (FreeMonoid (α × Bool))) (f : Option α → M)
    (hfactors : ∀ u ∈ grayPrefixWordList A W,
      FreeInverseMonoid.evalSignedWord f (u * PaperLib.FreeMonoid.wordInv u) = 1) :
    FreeInverseMonoid.evalSignedWord f (grayPrefixFactor A W) = 1 := by
  rw [grayPrefixFactor_def]
  have hgo : ∀ L : List (FreeMonoid (Option α × Bool)),
      (∀ u ∈ L, FreeInverseMonoid.evalSignedWord f (u * PaperLib.FreeMonoid.wordInv u) = 1) →
      FreeInverseMonoid.evalSignedWord f (FreeMonoid.idempotentChainWord L) = 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons v vs ih =>
      rw [FreeMonoid.idempotentChainWord_cons, FreeInverseMonoid.evalSignedWord_mul,
        hL v (List.mem_cons_self ..), one_mul,
        ih (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu))]
  exact hgo (grayPrefixWordList A W) hfactors

/-- `(M2)`: The defining relator set `grayConstructionRelSet` and the expanded relator set
`grayConstructionAltRelSet` generate the exact same congruence on `FreeInverseMonoid (Option α)`. -/
theorem grayConstructionConEqAlt {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    conGen (specialInverseRel (grayConstructionRelSet A W r₁ Q')) =
      conGen (specialInverseRel (grayConstructionAltRelSet A W r₁ Q')) := by
  let Q₁ := grayConstructionRelSet A W r₁ Q'
  let Q₂ := grayConstructionAltRelSet A W r₁ Q'
  refine conGen_specialInverseRel_eq ?_ ?_
  · intro r hr
    rcases hr with rfl | ⟨q, hq, rfl⟩
    · rw [map_mul, ← evalSignedWord_of Q₂,
        evalSigned_grayPrefixFactor_eq_one_of_alt A W (of Q₂) (fun u hu ↦ by
          rw [evalSignedWord_of]
          exact mkWord_eq_one_of_mem Q₂ (Or.inr ⟨u, hu, rfl⟩)),
        one_mul]
      exact mkWord_eq_one_of_mem Q₂ (Or.inl ⟨r₁, Set.mem_insert _ _, rfl⟩)
    · exact mkWord_eq_one_of_mem Q₂ (Or.inl ⟨q, Set.mem_insert_of_mem _ hq, rfl⟩)
  · intro r hr
    have hfr₁ : mkWord Q₁ (grayPrefixFactor A W * grayEmbedWord r₁) = 1 :=
      mkWord_eq_one_of_mem Q₁ (Set.mem_insert _ _)
    rw [← evalSignedWord_of Q₁, grayPrefixFactor_def] at hfr₁
    obtain ⟨hr₁_one, hfactors⟩ :=
      InverseMonoid.evalSigned_eq_one_of_idempotentChainWord_mul_eq_one (of Q₁) hfr₁
    rcases hr with ⟨q, hq, rfl⟩ | ⟨u, hu, rfl⟩
    · rcases Set.mem_insert_iff.mp hq with rfl | hq'
      · simpa only [evalSignedWord_of] using hr₁_one
      · exact mkWord_eq_one_of_mem Q₁ (Set.mem_insert_of_mem _ ⟨q, hq', rfl⟩)
    · simpa only [evalSignedWord_of] using hfactors u hu

/-- `(M2)`: Canonical isomorphism between `SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')`
and the expanded presentation `SpecialInverseMonoid (grayConstructionAltRelSet A W r₁ Q')`, fixing
every generator word `mkWord _ w`. -/
def grayConstructionEquivAlt {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q') ≃*
      SpecialInverseMonoid (grayConstructionAltRelSet A W r₁ Q') :=
  equivOfConEq (grayConstructionConEqAlt A W r₁ Q')

@[simp] theorem grayConstructionEquivAlt_mk {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (w : FreeMonoid (Option α × Bool)) :
    grayConstructionEquivAlt A W r₁ Q' (mkWord (grayConstructionRelSet A W r₁ Q') w) =
      mkWord (grayConstructionAltRelSet A W r₁ Q') w :=
  equivOfConEq_mkWord (grayConstructionConEqAlt A W r₁ Q') w

@[simp] theorem grayConstructionEquivAlt_symm_mk {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (w : FreeMonoid (Option α × Bool)) :
    (grayConstructionEquivAlt A W r₁ Q').symm (mkWord (grayConstructionAltRelSet A W r₁ Q') w) =
      mkWord (grayConstructionRelSet A W r₁ Q') w :=
  equivOfConEq_symm_mkWord (grayConstructionConEqAlt A W r₁ Q') w

/-- `(M1)`: The maximal group quotient of $M_{Q,W}$ is canonically isomorphic to
$G_Q = \mathrm{Gp}\langle A, t \mid Q \rangle$
(`PresentedGroup (toFreeGroup '' (grayEmbedWord '' insert r₁ Q'))`). -/
noncomputable def grayMaxGroupQuotientEquiv {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    InverseSemigroup.MaxGroupQuotient
        (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')) ≃*
      PresentedGroup
        (PaperLib.FreeMonoid.toFreeGroup '' (grayEmbedWord '' insert r₁ Q')) := by
  refine (maxGroupQuotientMulEquiv (grayConstructionRelSet A W r₁ Q')).trans
    (PresentedGroup.equivOfNormalClosureEq ?_)
  have h1 : PaperLib.FreeMonoid.toFreeGroup '' grayConstructionRelSet A W r₁ Q' =
      PaperLib.FreeMonoid.toFreeGroup '' (grayEmbedWord '' insert r₁ Q') := by
    ext g
    simp only [grayConstructionRelSet_def, Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro ⟨w, rfl | ⟨q, hq, rfl⟩, rfl⟩
      · exact ⟨grayEmbedWord r₁, ⟨r₁, Or.inl rfl, rfl⟩, by
          rw [map_mul, toFreeGroup_grayPrefixFactor, one_mul]⟩
      · exact ⟨grayEmbedWord q, ⟨q, Or.inr hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rcases hq with rfl | hq'
      · exact ⟨grayPrefixFactor A W * grayEmbedWord q, Or.inl rfl, by
          rw [map_mul, toFreeGroup_grayPrefixFactor, one_mul]⟩
      · exact ⟨grayEmbedWord q, Or.inr ⟨q, hq', rfl⟩, rfl⟩
  exact congrArg Subgroup.normalClosure h1

/-- `(M3)` part 1: Every generator `a ∈ A` maps to a two-sided unit in $M_{Q,W}$. -/
theorem isUnit_of_grayConstruction {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) {a : α} (ha : a ∈ A) :
    IsUnit (of (grayConstructionRelSet A W r₁ Q') (some a)) := by
  let Q_alt := grayConstructionAltRelSet A W r₁ Q'
  let e := grayConstructionEquivAlt A W r₁ Q'
  have h1 : mkWord Q_alt
      (FreeMonoid.of (some a, true) * FreeMonoid.of (some a, false)) = 1 :=
    mkWord_eq_one_of_mem Q_alt (Or.inr ⟨FreeMonoid.of (some a, true),
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)), rfl⟩)
  have h2 : mkWord Q_alt
      (FreeMonoid.of (some a, false) * FreeMonoid.of (some a, true)) = 1 :=
    mkWord_eq_one_of_mem Q_alt (Or.inr ⟨FreeMonoid.of (some a, false),
      List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩), rfl⟩)
  rw [map_mul, mkWord_of_true, mkWord_of_false] at h1 h2
  have hu : IsUnit (of Q_alt (some a)) :=
    ⟨⟨of _ (some a), star (of _ (some a)), h1, h2⟩, rfl⟩
  have he : e (of (grayConstructionRelSet A W r₁ Q') (some a)) = of Q_alt (some a) :=
    equivOfConEq_of _ (some a)
  rw [← he] at hu
  exact (MulEquiv.isUnit_map e).mp hu

/-- `(M3)` part 2: For every `w ∈ W`, the conjugate word $t w t^{-1}$ is right-invertible in
$M_{Q,W}$. -/
theorem mem_rightUnitSubmonoid_t_conj_grayConstruction {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) {w : FreeMonoid (α × Bool)} (hw : w ∈ W) :
    mkWord (grayConstructionRelSet A W r₁ Q')
        (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')) := by
  let u := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
  let Q_alt := grayConstructionAltRelSet A W r₁ Q'
  let e := grayConstructionEquivAlt A W r₁ Q'
  have hu_alt : mkWord Q_alt (u * PaperLib.FreeMonoid.wordInv u) = 1 :=
    mkWord_eq_one_of_mem Q_alt (Or.inr ⟨u,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)), rfl⟩)
  have hu_rel :
      mkWord (grayConstructionRelSet A W r₁ Q') (u * PaperLib.FreeMonoid.wordInv u) = 1 := by
    apply e.injective
    dsimp only [e]
    rw [grayConstructionEquivAlt_mk, hu_alt, map_one]
  rw [map_mul, mkWord_wordInv] at hu_rel
  exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨_, hu_rel⟩

/-- `(M3)` part 3: Whenever `W` is nonempty, the stable letter `t = none` is right-invertible in
$M_{Q,W}$. -/
theorem mem_rightUnitSubmonoid_t_grayConstruction {α : Type u} (A : List α)
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    of (grayConstructionRelSet A W r₁ Q') none ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')) := by
  rcases List.exists_mem_of_ne_nil W hW with ⟨w, hw⟩
  have hconj := mem_rightUnitSubmonoid_t_conj_grayConstruction A W r₁ Q' hw
  obtain ⟨y, hy⟩ := Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp hconj
  rw [map_mul, map_mul, mkWord_of_true, mul_assoc, mul_assoc] at hy
  exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨_, hy⟩

/-- `(M4)`: Natural surjective monoid homomorphism from $M_{Q,W}$ onto `Semigroup.BicyclicMonoid`
sending every $a : \alpha$ to `1` and $t = \mathrm{none}$ to `p`. -/
@[expose] def grayToBicyclicHom {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q') →* Semigroup.BicyclicMonoid :=
  lift (grayConstructionRelSet A W r₁ Q')
    (f := fun x : Option α ↦ Option.elim x Semigroup.BicyclicMonoid.p (fun _ ↦ 1))
    fun r hr ↦ by
    let g : Option α → Semigroup.BicyclicMonoid :=
      fun x ↦ Option.elim x Semigroup.BicyclicMonoid.p (fun _ ↦ 1)
    have hemb : ∀ q : FreeMonoid (α × Bool),
        FreeInverseMonoid.evalSignedWord g (grayEmbedWord q) = 1 := by
      intro q
      induction q using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul p u ih =>
        rcases p with ⟨a, b⟩
        cases b <;> simp [g, ih]
    rcases hr with rfl | ⟨q, _, rfl⟩
    · rw [FreeInverseMonoid.evalSignedWord_mul, hemb r₁, mul_one]
      have hfac : ∀ u ∈ grayPrefixWordList A W,
          FreeInverseMonoid.evalSignedWord g (u * PaperLib.FreeMonoid.wordInv u) = 1 := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h3
        · rcases List.mem_append.mp h1 with h1a | h2
          · rcases List.mem_map.mp h1a with ⟨a, _, rfl⟩
            simp [g]
          · rcases List.mem_map.mp h2 with ⟨w, _, rfl⟩
            simp [g, FreeInverseMonoid.evalSignedWord_wordInv, hemb w,
              Semigroup.BicyclicMonoid.star_p, Semigroup.BicyclicMonoid.p_mul_q]
        · rcases List.mem_map.mp h3 with ⟨a, _, rfl⟩
          simp [g]
      exact evalSigned_grayPrefixFactor_eq_one_of_alt A W _ hfac
    · exact hemb q

@[simp, grind =] theorem grayToBicyclicHom_some {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (a : α) :
    grayToBicyclicHom A W r₁ Q' (of _ (some a)) = 1 := rfl

@[simp, grind =] theorem grayToBicyclicHom_none {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    grayToBicyclicHom A W r₁ Q' (of _ none) = Semigroup.BicyclicMonoid.p := rfl

/-- `(M4)` surjectivity: `grayToBicyclicHom` is surjective onto `Semigroup.BicyclicMonoid`. -/
theorem grayToBicyclicHom_surjective {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    Function.Surjective (grayToBicyclicHom A W r₁ Q') := by
  intro x
  have hpow : ∀ (e : SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')) (n : ℕ),
      grayToBicyclicHom A W r₁ Q' (e ^ n) = (grayToBicyclicHom A W r₁ Q' e) ^ n := fun e n ↦
    map_pow _ e n
  let t : SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q') :=
    of (grayConstructionRelSet A W r₁ Q') none
  refine ⟨star t ^ x.left * t ^ x.right, ?_⟩
  have hstar : grayToBicyclicHom A W r₁ Q' (star t) = Semigroup.BicyclicMonoid.q := by
    change grayToBicyclicHom A W r₁ Q' (star (of (grayConstructionRelSet A W r₁ Q') none)) = _
    rw [← mkWord_of_false]
    simp only [grayToBicyclicHom, lift_mkWord, FreeInverseMonoid.evalSignedWord_of_false,
      Option.elim_none, Semigroup.BicyclicMonoid.star_p]
  rw [map_mul, hpow, hpow, hstar, grayToBicyclicHom_none, Semigroup.BicyclicMonoid.q_pow_mul_p_pow]

/-- `(M5)`: The stable letter `t = none` is never a two-sided unit in $M_{Q,W}$. -/
theorem not_isUnit_t_grayConstruction {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    ¬ IsUnit (of (grayConstructionRelSet A W r₁ Q') none) := by
  intro hu
  have hp : IsUnit Semigroup.BicyclicMonoid.p := by
    simpa only [grayToBicyclicHom_none] using hu.map (grayToBicyclicHom A W r₁ Q')
  rcases hp with ⟨u, hup⟩
  have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
    rw [← hup]; exact u.inv_mul
  have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
  have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
    Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
  omega

end GrayConstruction

private theorem isEUnitary_of_mulEquiv_gray {M N : Type*} [InverseMonoid M] [InverseMonoid N]
    (e : M ≃* N) (hN : Semigroup.IsEUnitary N) : Semigroup.IsEUnitary M := by
  rw [Semigroup.isEUnitary_iff] at hN ⊢
  intro a b ha hab
  have ha' : IsIdempotentElem (e a) := ha.map e.toMonoidHom
  have hab' : IsIdempotentElem (e a * e b) := by
    rw [← map_mul]; exact hab.map e.toMonoidHom
  have hb' := hN ha' hab'
  change b * b = b
  apply e.injective
  rw [map_mul]
  exact hb'.eq

section EUnitarity

open Monoid.CoprodI (Word)

private def grayBaseRelSet {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) : Set (FreeMonoid (Option α × Bool)) :=
  (grayEmbedWord '' insert r₁ Q') ∪
    Set.range (fun p : α × Bool ↦
      FreeMonoid.of (some p.1, p.2) *
        PaperLib.FreeMonoid.wordInv (FreeMonoid.of (some p.1, p.2)))

private abbrev grayCoprodFamily {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) : Bool → Type u :=
  Bool.rec (PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q'))
    (ULift.{u} (FreeGroup Unit))

@[instance_reducible]
private noncomputable def instGroupGrayCoprodFamily {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (b : Bool) :
    Group (grayCoprodFamily r₁ Q' b) :=
  Bool.rec (motive := fun b ↦ Group (grayCoprodFamily r₁ Q' b)) inferInstance inferInstance b

attribute [local instance] instGroupGrayCoprodFamily

private def grayTSigned (b : Bool) : ULift.{u} (FreeGroup Unit) :=
  ULift.up (cond b (FreeGroup.of ()) (FreeGroup.of ())⁻¹)

private lemma grayTSigned_mul_not (b : Bool) :
    (grayTSigned b : ULift.{u} (FreeGroup Unit)) * grayTSigned (!b) = 1 := by
  cases b <;> exact ULift.ext (by simp [grayTSigned])

private lemma grayTSigned_pow_succ_ne_one (b : Bool) (m : ℕ) :
    (grayTSigned b : ULift.{u} (FreeGroup Unit)) ^ (m + 1) ≠ 1 := by
  have hdown : ∀ n : ℕ, (grayTSigned b ^ n).down =
      (cond b (FreeGroup.of ()) (FreeGroup.of ())⁻¹) ^ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      change (grayTSigned b ^ k).down * (grayTSigned b).down = _
      rw [ih, pow_succ]; rfl
  intro h
  let zHom : FreeGroup Unit →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hz : zHom ((grayTSigned b ^ (m + 1)).down) = 1 := by rw [h]; rfl
  rw [hdown (m + 1), map_pow] at hz
  cases b
  · simp only [Bool.cond_false, map_inv, zHom, FreeGroup.lift_apply_of, ← ofAdd_neg,
      ← ofAdd_nsmul] at hz
    have h0 := Multiplicative.ofAdd.injective (hz.trans ofAdd_zero.symm)
    simp only [nsmul_eq_mul, mul_neg, mul_one, neg_eq_zero, Nat.cast_eq_zero] at h0
    omega
  · simp only [Bool.cond_true, zHom, FreeGroup.lift_apply_of, ← ofAdd_nsmul] at hz
    have h0 := Multiplicative.ofAdd.injective (hz.trans ofAdd_zero.symm)
    simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h0
    omega

private lemma split_first_none {α : Type u} :
    ∀ R : List (Option α × Bool),
      (∃ u : FreeMonoid (α × Bool), R = (grayEmbedWord u).toList) ∨
      ∃ (u : FreeMonoid (α × Bool)) (b : Bool) (R' : List (Option α × Bool)),
        R = (grayEmbedWord u).toList ++ (none, b) :: R'
  | [] => Or.inl ⟨1, rfl⟩
  | (none, b) :: tl => Or.inr ⟨1, b, tl, rfl⟩
  | (some a, c) :: tl => by
    rcases split_first_none tl with ⟨u, rfl⟩ | ⟨u, b, R', rfl⟩
    · exact Or.inl ⟨FreeMonoid.of (a, c) * u, rfl⟩
    · exact Or.inr ⟨FreeMonoid.of (a, c) * u, b, R', rfl⟩

private lemma countP_isNone_grayEmbedWord {α : Type u} (u : FreeMonoid (α × Bool)) :
    (grayEmbedWord u).toList.countP (fun p : Option α × Bool ↦ p.1.isNone) = 0 := by
  rw [List.countP_eq_zero]
  intro p hp
  rw [grayEmbedWord_def, FreeMonoid.toList_map] at hp
  rcases List.mem_map.mp hp with ⟨⟨a, b⟩, _, rfl⟩
  simp

private lemma mkWord_grayEmbedWord_eq_one_of_presentedGroup_eq_one {α : Type u}
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    (u : FreeMonoid (α × Bool))
    (hu : PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
      (PaperLib.FreeMonoid.toFreeGroup u) = 1) :
    mkWord (grayBaseRelSet r₁ Q') (grayEmbedWord u) = 1 := by
  classical
  let Q_base := grayBaseRelSet r₁ Q'
  let S := SpecialInverseMonoid Q_base
  have hgen_unit : ∀ a : α,
      of Q_base (some a) * star (of Q_base (some a)) = 1 ∧
        star (of Q_base (some a)) * of Q_base (some a) = 1 := fun a ↦ by
    have h1 : mkWord Q_base (FreeMonoid.of (some a, true) * FreeMonoid.of (some a, false)) = 1 :=
      mkWord_eq_one_of_mem Q_base (Or.inr ⟨(a, true), rfl⟩)
    have h2 : mkWord Q_base (FreeMonoid.of (some a, false) * FreeMonoid.of (some a, true)) = 1 :=
      mkWord_eq_one_of_mem Q_base (Or.inr ⟨(a, false), rfl⟩)
    rw [map_mul, mkWord_of_true, mkWord_of_false] at h1 h2
    exact ⟨h1, h2⟩
  let genUnit : α → Sˣ := fun a ↦
    ⟨of Q_base (some a), star (of Q_base (some a)), (hgen_unit a).1, (hgen_unit a).2⟩
  have hlift_unit : ∀ w : FreeMonoid (α × Bool),
      ((FreeGroup.lift genUnit (PaperLib.FreeMonoid.toFreeGroup w) : Sˣ) : S) =
        mkWord Q_base (grayEmbedWord w) := fun w ↦ by
    have hhom :
        ((Units.coeHom S).comp (FreeGroup.lift genUnit)).comp PaperLib.FreeMonoid.toFreeGroup =
          (mkWord Q_base).comp grayEmbedWord := by
      ext ⟨a, b⟩; cases b
      · simp only [MonoidHom.comp_apply, PaperLib.FreeMonoid.toFreeGroup_of_false, map_inv,
          FreeGroup.lift_apply_of, grayEmbedWord_of, mkWord_of_false]
        rfl
      · simp only [MonoidHom.comp_apply, PaperLib.FreeMonoid.toFreeGroup_of_true,
          FreeGroup.lift_apply_of, grayEmbedWord_of, mkWord_of_true]
        rfl
    exact DFunLike.congr_fun hhom w
  have hrel_K :
      ∀ g ∈ PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q', FreeGroup.lift genUnit g = 1 := by
    rintro _ ⟨q, hq, rfl⟩
    apply Units.ext
    rw [hlift_unit, Units.val_one]
    exact mkWord_eq_one_of_mem Q_base (Or.inl ⟨q, hq, rfl⟩)
  let ιK : PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q') →* Sˣ :=
    PresentedGroup.toGroup hrel_K
  have hval : ((ιK (PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u)) : Sˣ) : S) =
      mkWord Q_base (grayEmbedWord u) := by
    change ((PresentedGroup.toGroup hrel_K (PresentedGroup.mk _ _) : Sˣ) : S) = _
    rw [PresentedGroup.toGroup_mk, hlift_unit]
  rw [← hval, hu, map_one, Units.val_one]

private noncomputable def grayBaseGenMap {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) : Option α → Monoid.CoprodI (grayCoprodFamily r₁ Q')
  | some a => Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false) (PresentedGroup.of a)
  | none => Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := true) (grayTSigned true)

private lemma lift_grayBaseGenMap_grayEmbedWord {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (u : FreeMonoid (α × Bool)) :
    FreeGroup.lift (grayBaseGenMap r₁ Q') (grayEmbedWord u).signedToFreeGroup =
      Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false)
        (PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
          (PaperLib.FreeMonoid.toFreeGroup u)) := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul p v ih =>
    rcases p with ⟨a, false | true⟩
    · have hinv : (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false)
          (PresentedGroup.of a))⁻¹ =
          Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false)
            (PresentedGroup.of a)⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by
          rw [← map_mul (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false))
            (PresentedGroup.of a) (PresentedGroup.of a)⁻¹, mul_inv_cancel,
            map_one (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false))])).symm
      rw [map_mul, map_mul, map_mul, grayEmbedWord_of, FreeMonoid.signedToFreeGroup_of,
        Bool.cond_false, map_inv, FreeGroup.lift_apply_of, ih, map_mul,
        PaperLib.FreeMonoid.toFreeGroup_of_false, map_mul, map_inv,
        map_mul (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false))]
      dsimp only [grayBaseGenMap]
      rw [hinv]; rfl
    · rw [map_mul, map_mul, map_mul, grayEmbedWord_of, FreeMonoid.signedToFreeGroup_of,
        Bool.cond_true, FreeGroup.lift_apply_of, ih, map_mul,
        PaperLib.FreeMonoid.toFreeGroup_of_true, map_mul,
        map_mul (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false))]
      rfl

private noncomputable def grayBaseToCoprodI {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    SpecialInverseMonoid (grayBaseRelSet r₁ Q') →* Monoid.CoprodI (grayCoprodFamily r₁ Q') :=
  toGroup (grayBaseRelSet r₁ Q') fun z hz ↦ by
    change z ∈ (grayEmbedWord '' insert r₁ Q') ∪ _ at hz
    rw [Set.mem_union, Set.mem_image, Set.mem_range] at hz
    rcases hz with ⟨q, hq, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
    · rw [lift_grayBaseGenMap_grayEmbedWord,
        PresentedGroup.one_of_mem (Set.mem_image_of_mem PaperLib.FreeMonoid.toFreeGroup hq),
        map_one]
    · dsimp only
      rw [FreeMonoid.signedToFreeGroup_apply, map_mul, PaperLib.FreeMonoid.toFreeGroup_wordInv,
        mul_inv_cancel, map_one]

private noncomputable def grayBaseEvalList {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (L : List (Option α × Bool)) :
    Monoid.CoprodI (grayCoprodFamily r₁ Q') :=
  grayBaseToCoprodI r₁ Q' (mkWord (grayBaseRelSet r₁ Q') (FreeMonoid.ofList L))

private lemma grayBaseEvalList_append {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (L₁ L₂ : List (Option α × Bool)) :
    grayBaseEvalList r₁ Q' (L₁ ++ L₂) =
      grayBaseEvalList r₁ Q' L₁ * grayBaseEvalList r₁ Q' L₂ := by
  simp only [grayBaseEvalList, FreeMonoid.ofList_append, map_mul]

private lemma grayBaseEvalList_embedWord {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (u : FreeMonoid (α × Bool)) :
    grayBaseEvalList r₁ Q' (grayEmbedWord u).toList =
      Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := false)
        (PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
          (PaperLib.FreeMonoid.toFreeGroup u)) := by
  dsimp only [grayBaseEvalList, grayBaseToCoprodI]
  rw [FreeMonoid.ofList_toList, toGroup_mkWord, lift_grayBaseGenMap_grayEmbedWord]

private lemma grayBaseEvalList_singleton_none {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) (b : Bool) :
    grayBaseEvalList r₁ Q' [(none, b)] =
      Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := true) (grayTSigned b) := by
  change grayBaseToCoprodI r₁ Q' (mkWord (grayBaseRelSet r₁ Q') (FreeMonoid.of (none, b))) = _
  dsimp only [grayBaseToCoprodI]
  rw [toGroup_mkWord]
  cases b
  · simp only [FreeMonoid.signedToFreeGroup_of, Bool.cond_false, map_inv,
      FreeGroup.lift_apply_of, grayBaseGenMap]
    exact (inv_eq_of_mul_eq_one_right (by
      rw [← (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := true)).map_mul,
        grayTSigned_mul_not true,
        (Monoid.CoprodI.of (M := grayCoprodFamily r₁ Q') (i := true)).map_one])).symm
  · simp [grayBaseGenMap, grayTSigned]

private lemma word_empty_fstIdx_ne {α : Type u} {r₁ : FreeMonoid (α × Bool)}
    {Q' : Set (FreeMonoid (α × Bool))} (b : Bool) :
    (Word.empty : Word (grayCoprodFamily r₁ Q')).fstIdx ≠ some b :=
  Word.fstIdx_ne_iff.mpr fun l hl ↦ by simp [Word.empty] at hl

private lemma word_cons_fstIdx_ne {α : Type u} {r₁ : FreeMonoid (α × Bool)}
    {Q' : Set (FreeMonoid (α × Bool))} {i j : Bool} (hij : i ≠ j)
    (m : grayCoprodFamily r₁ Q' i) (w : Word (grayCoprodFamily r₁ Q'))
    (hmw : w.fstIdx ≠ some i) (h1 : m ≠ 1) :
    (Word.cons m w hmw h1).fstIdx ≠ some j := fun h ↦
  hij (Option.some.inj ((Word.fstIdx_cons m w hmw h1).symm.trans h))

private lemma grayBaseEvalList_cons_none_of_no_cancel {α : Type u}
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    ∀ (n : ℕ) (b : Bool) (R : List (Option α × Bool)),
      R.length ≤ n →
      (¬ ∃ (L₁ L₂ : List (Option α × Bool)) (c : Bool) (u : FreeMonoid (α × Bool)),
        (none, b) :: R = L₁ ++ [(none, c)] ++ (grayEmbedWord u).toList ++ [(none, !c)] ++ L₂ ∧
          PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
            (PaperLib.FreeMonoid.toFreeGroup u) = 1) →
      ∃ (m : ℕ) (w : Word (grayCoprodFamily r₁ Q')) (hw : w.fstIdx ≠ some true),
        grayBaseEvalList r₁ Q' ((none, b) :: R) =
          (Word.cons (M := grayCoprodFamily r₁ Q') (i := true) (grayTSigned b ^ (m + 1)) w hw
            (grayTSigned_pow_succ_ne_one b m)).prod := by
  classical
  let K := PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
  intro n
  induction n with
  | zero =>
    intro b R hlen _
    have hR : R = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hR
    refine ⟨0, Word.empty, word_empty_fstIdx_ne true, ?_⟩
    rw [grayBaseEvalList_singleton_none, Word.prod_cons, Word.prod_empty, pow_one, mul_one]
  | succ n ih =>
    intro b R hlen hno
    rcases split_first_none R with ⟨u, rfl⟩ | ⟨u, b', R', rfl⟩
    · let k : K := PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u)
      by_cases hk : k = 1
      · refine ⟨0, Word.empty, word_empty_fstIdx_ne true, ?_⟩
        change PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u) = 1 at hk
        rw [show (none, b) :: (grayEmbedWord u).toList = [(none, b)] ++ (grayEmbedWord u).toList
            from rfl, grayBaseEvalList_append, grayBaseEvalList_singleton_none,
          grayBaseEvalList_embedWord, hk, map_one, mul_one, Word.prod_cons, Word.prod_empty,
          pow_one, mul_one]
      · let w₀ := Word.cons (M := grayCoprodFamily r₁ Q') (i := false) k Word.empty
          (word_empty_fstIdx_ne false) hk
        refine ⟨0, w₀, word_cons_fstIdx_ne Bool.false_ne_true k Word.empty
          (word_empty_fstIdx_ne false) hk, ?_⟩
        dsimp only [w₀, k]
        rw [show (none, b) :: (grayEmbedWord u).toList = [(none, b)] ++ (grayEmbedWord u).toList
            from rfl, grayBaseEvalList_append, grayBaseEvalList_singleton_none,
          grayBaseEvalList_embedWord, Word.prod_cons, Word.prod_cons, Word.prod_empty, pow_one,
          mul_one]
    · have hlen' : R'.length ≤ n := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hno' : ¬ ∃ (L₁ L₂ : List (Option α × Bool)) (c : Bool) (v : FreeMonoid (α × Bool)),
          (none, b') :: R' =
            L₁ ++ [(none, c)] ++ (grayEmbedWord v).toList ++ [(none, !c)] ++ L₂ ∧
            PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
              (PaperLib.FreeMonoid.toFreeGroup v) = 1 := by
        rintro ⟨L₁, L₂, c, v, hsplit, hv1⟩
        refine hno ⟨(none, b) :: (grayEmbedWord u).toList ++ L₁, L₂, c, v, ?_, hv1⟩
        simp only [List.cons_append, List.append_assoc] at hsplit ⊢
        rw [hsplit]
      obtain ⟨m', w', hw', heval'⟩ := ih b' R' hlen' hno'
      let k : K := PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u)
      have hsplit_head : (none, b) :: ((grayEmbedWord u).toList ++ (none, b') :: R') =
          [(none, b)] ++ (grayEmbedWord u).toList ++ ((none, b') :: R') := by simp
      by_cases hk : k = 1
      · have hbb' : b' = b := by
          by_contra hne
          have hb_not : b' = !b := by cases b <;> cases b' <;> first | exact absurd rfl hne | rfl
          subst hb_not
          exact hno ⟨[], R', b, u, by simp, hk⟩
        subst hbb'
        refine ⟨m' + 1, w', hw', ?_⟩
        change PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u) = 1 at hk
        rw [hsplit_head, grayBaseEvalList_append, grayBaseEvalList_append,
          grayBaseEvalList_singleton_none, grayBaseEvalList_embedWord, hk, map_one, mul_one,
          heval', Word.prod_cons, Word.prod_cons, ← mul_assoc, ← map_mul, ← pow_succ']
      · let w₁ := Word.cons (M := grayCoprodFamily r₁ Q') (i := true)
          (grayTSigned b' ^ (m' + 1)) w' hw' (grayTSigned_pow_succ_ne_one b' m')
        let hw₁ := word_cons_fstIdx_ne Bool.false_ne_true.symm (grayTSigned b' ^ (m' + 1)) w' hw'
          (grayTSigned_pow_succ_ne_one b' m')
        let w₂ := Word.cons (M := grayCoprodFamily r₁ Q') (i := false) k w₁ hw₁ hk
        refine ⟨0, w₂, word_cons_fstIdx_ne Bool.false_ne_true k w₁ hw₁ hk, ?_⟩
        dsimp only [w₂, w₁, k]
        rw [hsplit_head, grayBaseEvalList_append, grayBaseEvalList_append,
          grayBaseEvalList_singleton_none, grayBaseEvalList_embedWord, heval',
          Word.prod_cons, Word.prod_cons, Word.prod_cons, Word.prod_cons, pow_one]
        simp only [mul_assoc]

private lemma mkWord_mem_idempotents_of_grayBaseEvalList_eq_one {α : Type u}
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    ∀ (n : ℕ) (L : List (Option α × Bool)),
      L.countP (fun p ↦ p.1.isNone) = n →
      grayBaseEvalList r₁ Q' L = 1 →
      mkWord (grayBaseRelSet r₁ Q') (FreeMonoid.ofList L) ∈
        InverseSemigroup.idempotents (SpecialInverseMonoid (grayBaseRelSet r₁ Q')) := by
  classical
  let Q_base := grayBaseRelSet r₁ Q'
  let S := SpecialInverseMonoid Q_base
  let K := PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hcnt heval
    by_cases hn0 : n = 0
    · subst hn0
      rcases split_first_none L with ⟨u, rfl⟩ | ⟨u, b, R', rfl⟩
      · rw [grayBaseEvalList_embedWord] at heval
        let projK : Monoid.CoprodI (grayCoprodFamily r₁ Q') →* K :=
          Monoid.CoprodI.lift (Bool.rec (MonoidHom.id _) 1)
        have hu1 : PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
            (PaperLib.FreeMonoid.toFreeGroup u) = 1 := by
          have hp := congrArg projK heval
          rw [Monoid.CoprodI.lift_of, map_one] at hp
          exact hp
        rw [FreeMonoid.ofList_toList,
          mkWord_grayEmbedWord_eq_one_of_presentedGroup_eq_one r₁ Q' u hu1]
        exact InverseSemigroup.mem_idempotents_iff.mpr (mul_one 1)
      · simp only [List.countP_append, List.countP_cons, Option.isNone_none, ↓reduceIte] at hcnt
        omega
    · by_cases hex : ∃ (L₁ L₂ : List (Option α × Bool)) (b : Bool) (u : FreeMonoid (α × Bool)),
          L = L₁ ++ [(none, b)] ++ (grayEmbedWord u).toList ++ [(none, !b)] ++ L₂ ∧
            PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
              (PaperLib.FreeMonoid.toFreeGroup u) = 1
      · rcases hex with ⟨L₁, L₂, b, u, rfl, hu1⟩
        have hcnt_lt : (L₁ ++ L₂).countP (fun p ↦ p.1.isNone) < n := by
          rw [← hcnt]
          simp only [List.countP_append, List.countP_cons, List.countP_nil,
            countP_isNone_grayEmbedWord, Option.isNone_none, ↓reduceIte]
          omega
        have hmid_eval :
            grayBaseEvalList r₁ Q' ([(none, b)] ++ (grayEmbedWord u).toList ++ [(none, !b)]) =
              1 := by
          rw [grayBaseEvalList_append, grayBaseEvalList_append, grayBaseEvalList_singleton_none,
            grayBaseEvalList_embedWord, hu1, map_one, mul_one, grayBaseEvalList_singleton_none,
            ← map_mul, grayTSigned_mul_not, map_one]
        have heval_rem : grayBaseEvalList r₁ Q' (L₁ ++ L₂) = 1 := by
          have htot : grayBaseEvalList r₁ Q'
              (L₁ ++ ([(none, b)] ++ (grayEmbedWord u).toList ++ [(none, !b)]) ++ L₂) = 1 := by
            simpa only [List.append_assoc] using heval
          rw [grayBaseEvalList_append, grayBaseEvalList_append, hmid_eval, mul_one,
            ← grayBaseEvalList_append] at htot
          exact htot
        have hidem_rem := ih _ hcnt_lt (L₁ ++ L₂) rfl heval_rem
        rw [FreeMonoid.ofList_append, map_mul] at hidem_rem
        have hmid_idem : mkWord Q_base (FreeMonoid.ofList
            ([(none, b)] ++ (grayEmbedWord u).toList ++ [(none, !b)])) ∈
            InverseSemigroup.idempotents S := by
          rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul,
            FreeMonoid.ofList_toList,
            mkWord_grayEmbedWord_eq_one_of_presentedGroup_eq_one r₁ Q' u hu1, mul_one]
          cases b
          · change mkWord Q_base (FreeMonoid.of (none, false)) *
              mkWord Q_base (FreeMonoid.of (none, true)) ∈ _
            rw [mkWord_of_false, mkWord_of_true]
            exact InverseSemigroup.star_mul_self_mem_idempotents (of Q_base none)
          · change mkWord Q_base (FreeMonoid.of (none, true)) *
              mkWord Q_base (FreeMonoid.of (none, false)) ∈ _
            rw [mkWord_of_true, mkWord_of_false]
            exact InverseSemigroup.mul_star_self_mem_idempotents (of Q_base none)
        have hfull : FreeMonoid.ofList
            (L₁ ++ [(none, b)] ++ (grayEmbedWord u).toList ++ [(none, !b)] ++ L₂) =
            FreeMonoid.ofList L₁ *
              FreeMonoid.ofList ([(none, b)] ++ (grayEmbedWord u).toList ++ [(none, !b)]) *
              FreeMonoid.ofList L₂ := FreeMonoid.ext (by simp [List.append_assoc])
        rw [hfull, map_mul, map_mul]
        exact InverseSemigroup.mul_idem_mid_mem_idempotents hmid_idem hidem_rem
      · exfalso
        rcases split_first_none L with ⟨u, rfl⟩ | ⟨u, b, R, rfl⟩
        · rw [countP_isNone_grayEmbedWord] at hcnt
          exact hn0 hcnt.symm
        · have hno_R : ¬ ∃ (L₁ L₂ : List (Option α × Bool)) (c : Bool)
              (v : FreeMonoid (α × Bool)),
              (none, b) :: R =
                L₁ ++ [(none, c)] ++ (grayEmbedWord v).toList ++ [(none, !c)] ++ L₂ ∧
                PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' insert r₁ Q')
                  (PaperLib.FreeMonoid.toFreeGroup v) = 1 := by
            rintro ⟨L₁, L₂, c, v, hsplit, hv1⟩
            refine hex ⟨(grayEmbedWord u).toList ++ L₁, L₂, c, v, ?_, hv1⟩
            simp only [List.append_assoc] at hsplit ⊢
            rw [hsplit]
          obtain ⟨m, w, hw, hevalR⟩ :=
            grayBaseEvalList_cons_none_of_no_cancel r₁ Q' R.length b R le_rfl hno_R
          let w₁ := Word.cons (M := grayCoprodFamily r₁ Q') (i := true)
            (grayTSigned b ^ (m + 1)) w hw (grayTSigned_pow_succ_ne_one b m)
          let k₀ : K := PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u)
          rw [grayBaseEvalList_append, grayBaseEvalList_embedWord, hevalR] at heval
          by_cases hk₀ : k₀ = 1
          · change PresentedGroup.mk _ (PaperLib.FreeMonoid.toFreeGroup u) = 1 at hk₀
            rw [hk₀, map_one, one_mul] at heval
            have hw₁_empty : w₁ = Word.empty := Word.equiv.symm.injective <| by
              change w₁.prod = (Word.empty : Word (grayCoprodFamily r₁ Q')).prod
              rw [heval, Word.prod_empty]
            have hfst : w₁.fstIdx = some true := Word.fstIdx_cons ..
            rw [hw₁_empty] at hfst
            cases hfst
          · let w₂ := Word.cons (M := grayCoprodFamily r₁ Q') (i := false) k₀ w₁
              (by simp [w₁]) hk₀
            have hw₂_prod : w₂.prod = 1 := by
              dsimp only [w₂, w₁, k₀]
              rw [Word.prod_cons, heval]
            have hw₂_empty : w₂ = Word.empty := Word.equiv.symm.injective <| by
              change w₂.prod = (Word.empty : Word (grayCoprodFamily r₁ Q')).prod
              rw [hw₂_prod, Word.prod_empty]
            have hfst : w₂.fstIdx = some false := Word.fstIdx_cons ..
            rw [hw₂_empty] at hfst
            cases hfst

private lemma isEUnitary_grayBase {α : Type u} (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) :
    Semigroup.IsEUnitary (SpecialInverseMonoid (grayBaseRelSet r₁ Q')) := by
  let Q_base := grayBaseRelSet r₁ Q'
  let πS := grayBaseToCoprodI r₁ Q'
  rw [Semigroup.isEUnitary_iff]
  intro e s he hes
  have he1 : πS e = 1 := mul_left_cancel ((map_mul πS e e).symm.trans
    ((congrArg πS he.eq).trans (mul_one _).symm))
  have hes1 : πS (e * s) = 1 := mul_left_cancel ((map_mul πS _ _).symm.trans
    ((congrArg πS hes.eq).trans (mul_one _).symm))
  have hs1 : πS s = 1 := by rwa [map_mul, he1, one_mul] at hes1
  obtain ⟨w, rfl⟩ := surjective_mkWord Q_base s
  have hidem := mkWord_mem_idempotents_of_grayBaseEvalList_eq_one r₁ Q' _ w.toList rfl <| by
    change grayBaseToCoprodI r₁ Q' (mkWord Q_base (FreeMonoid.ofList w.toList)) = 1
    rwa [FreeMonoid.ofList_toList]
  rw [FreeMonoid.ofList_toList] at hidem
  exact InverseSemigroup.mem_idempotents_iff.mp hidem

/-- **Gray's $E$-Unitarity Theorem for $M_{Q,W}$** (Gray 2020, *Invent. Math.* 219, 987–1008,
Theorem 3.8): for any alphabet `α` enumerated by `A : List α` (`∀ a : α, a ∈ A`), any finite word
list `W : List (FreeMonoid (α × Bool))`, and any nonempty relator set
`insert r₁ Q' ⊆ FreeMonoid (α × Bool)`, Gray's special inverse monoid
`SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')` is $E$-unitary. -/
theorem isEUnitary_grayConstruction {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A)
    (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Semigroup.IsEUnitary (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')) := by
  -- Step 1: Pass to the expanded presentation and bound the additional relators by `minGroupCon`.
  refine isEUnitary_of_mulEquiv_gray (grayConstructionEquivAlt A W r₁ Q') ?_
  let Q_alt := grayConstructionAltRelSet A W r₁ Q'
  let Q_base := grayBaseRelSet r₁ Q'
  let S := SpecialInverseMonoid Q_base
  let R_idem : S → S → Prop := fun x y ↦ ∃ w ∈ W,
    x = mkWord Q_base (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) *
      star (mkWord Q_base
        (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) ∧
    y = 1
  let c : Con S := conGen R_idem
  let _ : InverseMonoid c.Quotient :=
    { (inferInstance : Monoid c.Quotient), Con.instInverseSemigroupQuotient c with }
  have hc_le : c ≤ InverseSemigroup.minGroupCon S :=
    Con.conGen_le.mpr fun x y ⟨w, _, hx, hy⟩ ↦ by
      subst hx hy
      exact InverseSemigroup.minGroupCon_of_mem_idempotents
        (InverseSemigroup.mul_star_self_mem_idempotents _)
        (InverseSemigroup.mem_idempotents_iff.mpr (mul_one 1))
  have hc_eunit : Semigroup.IsEUnitary c.Quotient :=
    InverseSemigroup.isEUnitary_quotient_of_le_minGroupCon (isEUnitary_grayBase r₁ Q') hc_le
  -- Step 2: Identify the expanded presentation with `c.Quotient` via inverse lifts.
  have heval_quot : ∀ z : FreeMonoid (Option α × Bool),
      FreeInverseMonoid.evalSignedWord (fun x ↦ (of Q_base x : c.Quotient)) z =
        (mkWord Q_base z : c.Quotient) := fun z ↦ by
    have hhom : FreeInverseMonoid.evalSignedWordHom (fun x ↦ c.mk' (of Q_base x)) =
        c.mk'.comp (mkWord Q_base) := by ext ⟨x, b⟩; cases b <;> rfl
    exact DFunLike.congr_fun hhom z
  let φ : SpecialInverseMonoid Q_alt →* c.Quotient :=
    lift Q_alt (f := fun x ↦ (of Q_base x : c.Quotient)) fun z hz ↦ by
      rw [heval_quot]
      rcases hz with ⟨q, hq, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [mkWord_eq_one_of_mem Q_base (Or.inl ⟨q, hq, rfl⟩)]; rfl
      · rcases List.mem_append.mp hu with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨a, _, rfl⟩
            rw [mkWord_eq_one_of_mem Q_base (Or.inr ⟨(a, true), rfl⟩)]; rfl
          · rcases List.mem_map.mp h2 with ⟨w, hw, rfl⟩
            rw [map_mul, mkWord_wordInv]
            exact c.eq.mpr (ConGen.Rel.of _ _ ⟨w, hw, rfl, rfl⟩)
        · rcases List.mem_map.mp h3 with ⟨a, _, rfl⟩
          rw [mkWord_eq_one_of_mem Q_base (Or.inr ⟨(a, false), rfl⟩)]; rfl
  let ψ₀ : S →* SpecialInverseMonoid Q_alt :=
    lift Q_base (f := of Q_alt) fun z hz ↦ by
      rw [evalSignedWord_of]
      rcases hz with ⟨q, hq, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · exact mkWord_eq_one_of_mem Q_alt (Or.inl ⟨q, hq, rfl⟩)
      · refine mkWord_eq_one_of_mem Q_alt (Or.inr ⟨FreeMonoid.of (some a, b), ?_, rfl⟩)
        cases b
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨a, hA a, rfl⟩)
        · exact List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨a, hA a, rfl⟩))
  let ψ : c.Quotient →* SpecialInverseMonoid Q_alt :=
    c.lift ψ₀ <| Con.conGen_le.mpr fun x y ⟨w, hw, hx, hy⟩ ↦ by
      subst hx hy
      let u := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
      change ψ₀ (mkWord Q_base u * star (mkWord Q_base u)) = ψ₀ 1
      rw [← mkWord_wordInv, ← map_mul, lift_mkWord, evalSignedWord_of, map_one]
      exact mkWord_eq_one_of_mem Q_alt (Or.inr ⟨u,
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)), rfl⟩)
  have hcomp_base : (φ.comp ψ).comp c.mk' = c.mk' :=
    hom_ext Q_base fun _ ↦ rfl
  let eqQuot : SpecialInverseMonoid Q_alt ≃* c.Quotient :=
    MonoidHom.toMulEquiv φ ψ (hom_ext Q_alt fun _ ↦ rfl)
      (MonoidHom.ext fun q ↦ Con.induction_on q fun s ↦ DFunLike.congr_fun hcomp_base s)
  exact isEUnitary_of_mulEquiv_gray eqQuot hc_eunit

/-- Canonical maximal-group-quotient homomorphism from $M_{Q,W}$ onto
`PresentedGroup (toFreeGroup '' grayConstructionRelSet A W r₁ Q')` embeds `rightUnitSubmonoid`. -/
theorem toPresentedGroup_injOn_rightUnitSubmonoid_grayConstruction {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Set.InjOn (toPresentedGroupHom (grayConstructionRelSet A W r₁ Q'))
      (Monoid.rightUnitSubmonoid (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')) :
        Set (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q'))) :=
  toPresentedGroupHom_injOn_rightUnitSubmonoid (isEUnitary_grayConstruction A hA W r₁ Q')

/-- The group of units `(SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q'))ˣ` embeds
injectively into `PresentedGroup (toFreeGroup '' grayConstructionRelSet A W r₁ Q')`. -/
theorem toPresentedGroup_units_injective_grayConstruction {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Function.Injective
      ((toPresentedGroupHom (grayConstructionRelSet A W r₁ Q')).comp
        (Units.coeHom (SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')))) :=
  toPresentedGroupHom_units_injective (isEUnitary_grayConstruction A hA W r₁ Q')

end EUnitarity

section BaseCasesAndSharpness

/-- Unconditional free base case under standard Lean axioms: taking `α = Unit`, `A = [()]`,
`W = []`, `r₁ = a`, and `Q' = ∅` collapses $K_Q$ to `{1}` and yields
$M_{Q,W} \simeq^* \mathrm{FIM}(\mathrm{Unit})$, which is $E$-unitary. -/
def grayConstructionUnitFreeEquiv :
    SpecialInverseMonoid (grayConstructionRelSet [()] [] (FreeMonoid.of ((), true)) ∅) ≃*
      FreeInverseMonoid Unit := by
  let Q := grayConstructionRelSet [()] [] (FreeMonoid.of ((), true)) ∅
  let Qalt := grayConstructionAltRelSet [()] [] (FreeMonoid.of ((), true)) ∅
  have ha_alt : of Qalt (some ()) = 1 :=
    mkWord_eq_one_of_mem Qalt (Or.inl ⟨FreeMonoid.of ((), true), Set.mem_insert _ _, rfl⟩)
  have ha_rel : of Q (some ()) = 1 := by
    apply (grayConstructionEquivAlt [()] [] (FreeMonoid.of ((), true)) ∅).injective
    rw [← mkWord_of_true, grayConstructionEquivAlt_mk, mkWord_of_true, map_one]; exact ha_alt
  let φ : SpecialInverseMonoid Q →* FreeInverseMonoid Unit :=
    lift Q (f := fun x ↦ match x with | some _ => 1 | none => FreeInverseMonoid.of ()) fun r hr ↦ by
      rcases hr with rfl | ⟨q, hq, rfl⟩
      · simp [grayPrefixFactor_def, grayPrefixWordList_def]
      · exact False.elim hq
  let ψ : FreeInverseMonoid Unit →* SpecialInverseMonoid Q :=
    FreeInverseMonoid.lift (fun _ ↦ of Q none)
  refine MonoidHom.toMulEquiv φ ψ ?_ ?_
  · refine hom_ext Q fun x ↦ ?_
    rcases x with _ | a
    · rfl
    · cases a; rw [ha_rel, map_one]; rfl
  · exact FreeInverseMonoid.hom_ext fun _ ↦ rfl

/-- Unconditional free base case under standard Lean axioms: `M_{[a],[],a,∅}` is $E$-unitary. -/
theorem isEUnitary_grayConstruction_unit_free :
    Semigroup.IsEUnitary
      (SpecialInverseMonoid (grayConstructionRelSet [()] [] (FreeMonoid.of ((), true)) ∅)) :=
  isEUnitary_of_mulEquiv_gray grayConstructionUnitFreeEquiv (FreeInverseMonoid.isEUnitary Unit)

/-- Unconditional bicyclic base case under standard Lean axioms: taking `α = Unit`, `A = [()]`,
`W = [1]`, `r₁ = a`, and `Q' = ∅` collapses $a = 1$ and leaves $t t^{-1} = 1$, yielding
$M_{Q,W} \simeq^* \mathcal{B}$, which is $E$-unitary. -/
def grayConstructionUnitBicyclicEquiv :
    SpecialInverseMonoid (grayConstructionRelSet [()] [1] (FreeMonoid.of ((), true)) ∅) ≃*
      Semigroup.BicyclicMonoid := by
  -- Step 1: Collapse `a = 1` and deduce `t * t⁻¹ = 1` via the expanded presentation.
  let Q := grayConstructionRelSet [()] [1] (FreeMonoid.of ((), true)) ∅
  let Qalt := grayConstructionAltRelSet [()] [1] (FreeMonoid.of ((), true)) ∅
  have ha_alt : of Qalt (some ()) = 1 :=
    mkWord_eq_one_of_mem Qalt (Or.inl ⟨FreeMonoid.of ((), true), Set.mem_insert _ _, rfl⟩)
  have ha_rel : of Q (some ()) = 1 := by
    apply (grayConstructionEquivAlt [()] [1] (FreeMonoid.of ((), true)) ∅).injective
    rw [← mkWord_of_true, grayConstructionEquivAlt_mk, mkWord_of_true, map_one]; exact ha_alt
  have htt_alt : of Qalt none * star (of Qalt none) = 1 := by
    let u := FreeMonoid.of (none, true) * grayEmbedWord (1 : FreeMonoid (Unit × Bool)) *
      FreeMonoid.of (none, false)
    have hu_mem : u ∈ grayPrefixWordList [()] [1] :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨1, List.mem_cons_self, rfl⟩))
    have hu_one : mkWord Qalt (u * PaperLib.FreeMonoid.wordInv u) = 1 :=
      mkWord_eq_one_of_mem Qalt (Or.inr ⟨u, hu_mem, rfl⟩)
    have hu_eq : mkWord Qalt u = of Qalt none * star (of Qalt none) := by
      simp only [u, map_mul, map_one, mul_one, mkWord_of_true, mkWord_of_false]
    rw [map_mul, mkWord_wordInv, hu_eq] at hu_one
    exact (InverseMonoid.eq_one_and_eq_one_of_isIdempotentElem_mul
      (InverseSemigroup.mem_idempotents_iff.mp
        (InverseSemigroup.mul_star_self_mem_idempotents (of Qalt none))) hu_one).1
  have htt_rel : of Q none * star (of Q none) = 1 := by
    apply (grayConstructionEquivAlt [()] [1] (FreeMonoid.of ((), true)) ∅).injective
    have h1 : grayConstructionEquivAlt [()] [1] (FreeMonoid.of ((), true)) ∅ (of Q none) =
        of Qalt none := equivOfConEq_of _ none
    have h2 : grayConstructionEquivAlt [()] [1] (FreeMonoid.of ((), true)) ∅
        (star (of Q none)) = star (of Qalt none) := by
      rw [← mkWord_of_false, grayConstructionEquivAlt_mk, mkWord_of_false]
    rw [map_mul, h1, h2, map_one, htt_alt]
  -- Step 2: Construct the inverse homomorphism from `Semigroup.BicyclicMonoid`.
  let φ := grayToBicyclicHom [()] [1] (FreeMonoid.of ((), true)) ∅
  let ψMul : Semigroup.BicyclicMonoid →ₙ* SpecialInverseMonoid Q :=
    Semigroup.bicyclicEvalHom 1 (of Q none) (star (of Q none))
      (one_mul 1) (one_mul _) (mul_one _) (one_mul _) (mul_one _) htt_rel
  let ψ : Semigroup.BicyclicMonoid →* SpecialInverseMonoid Q :=
    { toFun := ψMul, map_one' := one_mul 1, map_mul' := ψMul.map_mul' }
  refine MonoidHom.toMulEquiv φ ψ ?_ ?_
  · refine hom_ext Q fun x ↦ ?_
    rcases x with _ | a
    · change ψMul Semigroup.BicyclicMonoid.p = of Q none
      exact Semigroup.bicyclicEvalHom_p ..
    · cases a
      change ψ (φ (of Q (some ()))) = of Q (some ())
      rw [ha_rel, map_one, map_one]
  · refine MonoidHom.ext fun x ↦ ?_
    have hpow : ∀ (e : SpecialInverseMonoid Q) (n : ℕ),
        φ (Semigroup.relPow 1 e n) = (φ e) ^ n := fun e n ↦ by
      induction n with
      | zero => rw [Semigroup.relPow_zero, pow_zero, map_one]
      | succ n ih => rw [Semigroup.relPow_succ, map_mul, ih, pow_succ]
    change φ (Semigroup.relPow 1 (star (of Q none)) x.left *
      Semigroup.relPow 1 (of Q none) x.right) = x
    have hq_eq : φ (star (of Q none)) = Semigroup.BicyclicMonoid.q := by
      dsimp only [φ, Q, grayToBicyclicHom]
      rw [← mkWord_of_false, lift_mkWord]
      simp [Semigroup.BicyclicMonoid.star_p]
    rw [map_mul, hpow, hpow, hq_eq, grayToBicyclicHom_none,
      Semigroup.BicyclicMonoid.q_pow_mul_p_pow]

/-- Unconditional bicyclic base case under standard Lean axioms: `M_{[a],[1],a,∅}` is
$E$-unitary. -/
theorem isEUnitary_grayConstruction_unit_bicyclic :
    Semigroup.IsEUnitary
      (SpecialInverseMonoid (grayConstructionRelSet [()] [1] (FreeMonoid.of ((), true)) ∅)) :=
  isEUnitary_of_mulEquiv_gray grayConstructionUnitBicyclicEquiv Semigroup.BicyclicMonoid.isEUnitary

private lemma mem_toPEquiv_one_gray {X : Type*} {x y : X} :
    y ∈ (1 : InverseSemigroup.PartialPerm X).toPEquiv x ↔ y = x := by
  rw [Pseudogroup.one_eq_sSup_idempotents,
    InverseSemigroup.PartialPerm.mem_sSup_iff_of_isCompatibleSet
      (InverseSemigroup.isCompatibleSet_idempotents (S := InverseSemigroup.PartialPerm X))]
  exact ⟨fun ⟨_, he, hye⟩ ↦ InverseSemigroup.PartialPerm.mem_idempotents_iff_eq.mp he x y hye,
    fun hyx ↦ ⟨InverseSemigroup.PartialPerm.partialId Set.univ,
      InverseSemigroup.PartialPerm.partialId_mem_idempotents Set.univ,
      InverseSemigroup.PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨Set.mem_univ x, hyx.symm⟩⟩⟩

private def grayDoublePP : InverseSemigroup.PartialPerm ℕ :=
  ⟨{ toFun := fun n ↦ some (2 * n)
     invFun := fun m ↦ if m % 2 = 0 then some (m / 2) else none
     inv := fun n m ↦ by split_ifs <;> simp only [Option.some.injEq, false_iff] <;> omega }⟩

private def graySwap13PP : InverseSemigroup.PartialPerm ℕ :=
  ⟨(Equiv.swap (1 : ℕ) 3).toPEquiv⟩

private lemma graySwap13PP_mul_self : graySwap13PP * graySwap13PP = 1 := by
  apply InverseSemigroup.PartialPerm.ext_mem_iff; intro x y
  rw [mem_toPEquiv_one_gray]
  simp only [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
  constructor
  · rintro ⟨z, hxz, hzy⟩
    change some (Equiv.swap (1 : ℕ) 3 x) = some z at hxz
    change some (Equiv.swap (1 : ℕ) 3 z) = some y at hzy
    have hxz' := Option.some.inj hxz
    have hzy' := Option.some.inj hzy
    subst hxz' hzy'; simp
  · rintro rfl
    refine ⟨Equiv.swap (1 : ℕ) 3 y, rfl, ?_⟩
    change some (Equiv.swap (1 : ℕ) 3 (Equiv.swap (1 : ℕ) 3 y)) = some y
    simp

private lemma star_graySwap13PP : star graySwap13PP = graySwap13PP := by
  apply InverseSemigroup.PartialPerm.ext_mem_iff; intro x y
  simp only [InverseSemigroup.PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem]
  change some (Equiv.swap (1 : ℕ) 3 y) = some x ↔ some (Equiv.swap (1 : ℕ) 3 x) = some y
  simp only [Option.some.injEq]
  constructor <;> rintro rfl <;> simp

private lemma grayDoublePP_mul_graySwap13PP_mul_star :
    grayDoublePP * graySwap13PP * star grayDoublePP = 1 := by
  apply InverseSemigroup.PartialPerm.ext_mem_iff; intro x y
  rw [mem_toPEquiv_one_gray]
  simp only [InverseSemigroup.PartialPerm.toPEquiv_mul,
    InverseSemigroup.PartialPerm.toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem]
  constructor
  · rintro ⟨v, ⟨u, hu, hvu⟩, hyv⟩
    have hu' : u = 2 * x := (Option.some.inj hu).symm
    have hv' : v = Equiv.swap (1 : ℕ) 3 u := (Option.some.inj hvu).symm
    have hsw : Equiv.swap (1 : ℕ) 3 (2 * x) = 2 * x :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have hyv' : v = 2 * y := (Option.some.inj hyv).symm
    have h2eq : 2 * x = 2 * y := by rw [← hsw, ← hu', ← hv', hyv']
    omega
  · rintro rfl
    refine ⟨2 * y, ⟨2 * y, rfl, ?_⟩, rfl⟩
    change some (Equiv.swap (1 : ℕ) 3 (2 * y)) = some (2 * y)
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- Sharpness witness under standard Lean axioms: omitting a generator `true` from `A`
(so `hA : ∀ a, a ∈ A` fails) allows `grayConstructionRelSet [false] [] (b a b⁻¹) ∅` to fail to be
$E$-unitary. -/
theorem exists_not_isEUnitary_grayConstruction_missing_generator :
    ∃ (A : List Bool) (r₁ : FreeMonoid (Bool × Bool)),
      ¬ Semigroup.IsEUnitary
        (SpecialInverseMonoid (grayConstructionRelSet A [] r₁ ∅)) := by
  -- Step 1: Deduce from `b a b⁻¹ = 1` and E-unitarity that `a` would have to be idempotent.
  let r₁ : FreeMonoid (Bool × Bool) :=
    FreeMonoid.of (true, true) * FreeMonoid.of (false, true) * FreeMonoid.of (true, false)
  let Q := grayConstructionRelSet [false] [] r₁ ∅
  refine ⟨[false], r₁, fun hE ↦ ?_⟩
  let Qalt := grayConstructionAltRelSet [false] [] r₁ ∅
  let e := grayConstructionEquivAlt [false] [] r₁ ∅
  have hr_alt : mkWord Qalt (grayEmbedWord r₁) = 1 :=
    mkWord_eq_one_of_mem Qalt (Or.inl ⟨r₁, Set.mem_insert r₁ ∅, rfl⟩)
  have hr_rel : mkWord Q (grayEmbedWord r₁) = 1 := by
    apply e.injective
    dsimp only [e]
    rw [grayConstructionEquivAlt_mk, hr_alt, map_one]
  let aM : SpecialInverseMonoid Q := of Q (some false)
  let bM : SpecialInverseMonoid Q := of Q (some true)
  have hbab : bM * aM * star bM = 1 := by
    simpa only [r₁, map_mul, grayEmbedWord_of, mkWord_of_true, mkWord_of_false] using hr_rel
  have hes : IsIdempotentElem ((star bM * bM) * aM) := by
    change ((star bM * bM) * aM) * ((star bM * bM) * aM) = (star bM * bM) * aM
    calc ((star bM * bM) * aM) * ((star bM * bM) * aM)
        = star bM * (bM * aM * star bM) * (bM * aM) := by simp only [mul_assoc]
      _ = (star bM * bM) * aM := by rw [hbab, mul_one, mul_assoc]
  have ha_idem : IsIdempotentElem aM :=
    hE (InverseSemigroup.star_mul_self_mem_idempotents bM) hes
  -- Step 2: Map `M_{Q,W}` into `PartialPerm ℕ`, sending `a` to `(1 3)` (non-idempotent).
  let f : Option Bool → InverseSemigroup.PartialPerm ℕ
    | none => 1
    | some false => graySwap13PP
    | some true => grayDoublePP
  have hf : ∀ r ∈ Q, FreeInverseMonoid.evalSignedWord f r = 1 := by
    rintro r (rfl | ⟨_, hq, _⟩)
    · have hfac : ∀ u ∈ grayPrefixWordList [false] [],
          FreeInverseMonoid.evalSignedWord f (u * PaperLib.FreeMonoid.wordInv u) = 1 := by
        intro u hu
        simp only [grayPrefixWordList_def, List.map_nil, List.append_nil, List.map_cons,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · simp only [FreeInverseMonoid.evalSignedWord_mul, PaperLib.FreeMonoid.wordInv_of,
            PaperLib.FreeMonoid.signedInv_mk, Bool.not_true,
            FreeInverseMonoid.evalSignedWord_of_true, FreeInverseMonoid.evalSignedWord_of_false, f]
          rw [star_graySwap13PP, graySwap13PP_mul_self]
        · simp only [FreeInverseMonoid.evalSignedWord_mul, PaperLib.FreeMonoid.wordInv_of,
            PaperLib.FreeMonoid.signedInv_mk, Bool.not_false,
            FreeInverseMonoid.evalSignedWord_of_false, FreeInverseMonoid.evalSignedWord_of_true, f]
          rw [star_graySwap13PP, graySwap13PP_mul_self]
      rw [FreeInverseMonoid.evalSignedWord_mul,
        evalSigned_grayPrefixFactor_eq_one_of_alt [false] [] f hfac, one_mul]
      simpa only [r₁, map_mul, FreeInverseMonoid.evalSignedWord_mul, grayEmbedWord_of,
        FreeInverseMonoid.evalSignedWord_of_true, FreeInverseMonoid.evalSignedWord_of_false, f]
        using grayDoublePP_mul_graySwap13PP_mul_star
    · exact False.elim hq
  let φ : SpecialInverseMonoid Q →* InverseSemigroup.PartialPerm ℕ := lift Q (f := f) hf
  have hswap_idem : graySwap13PP ∈
      InverseSemigroup.idempotents (InverseSemigroup.PartialPerm ℕ) := by
    rw [InverseSemigroup.mem_idempotents_iff]
    have hmap : φ aM * φ aM = φ aM := by rw [← map_mul, ha_idem.eq]
    simpa only [φ, aM, lift_of, f] using hmap
  have h13 : (3 : ℕ) ∈ graySwap13PP.toPEquiv 1 := by
    change some (Equiv.swap (1 : ℕ) 3 1) = some 3; rw [Equiv.swap_apply_left]
  exact absurd (InverseSemigroup.PartialPerm.mem_idempotents_iff_eq.mp hswap_idem 1 3 h13)
    (by decide)

end BaseCasesAndSharpness

end SpecialInverseMonoid

end
