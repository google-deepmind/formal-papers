/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Almost Permutations and Trivial Automorphisms of $\mathcal{P}(\alpha)/\mathrm{Fin}$

An *almost permutation* of a type $\alpha$ (canonically $\alpha = \mathbb{N}$) is a bijection
between cofinite subsets of $\alpha$, represented as a `PartialEquiv α α` whose `source` and
`target` have finite complements (`Set.IsAlmostPermutation`). Every almost permutation $f$ induces a
canonical Boolean algebra automorphism $\alpha_f$ of
`(Order.Ideal.finiteIdeal α).BooleanQuotient` ($\mathcal{P}(\alpha)/\mathrm{Fin}$) via
$[A]_{\mathrm{Fin}} \mapsto [f'' A]_{\mathrm{Fin}}$ (`Order.Ideal.almostPermAut`). Automorphisms
arising in this way are called *trivial* (`Order.Ideal.IsTrivialBooleanQuotientAut`). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Set.IsAlmostPermutation`: predicate for partial bijections between cofinite subsets of `α`.
- `Order.Ideal.almostPermAut`: the induced order automorphism of
  `(Order.Ideal.finiteIdeal α).BooleanQuotient` for any `f : PartialEquiv α α` with
  `Set.IsAlmostPermutation f`.
- `Order.Ideal.IsTrivialBooleanQuotientAut`: predicate asserting that an order automorphism of
  `(Order.Ideal.finiteIdeal α).BooleanQuotient` is induced by an almost permutation.
- `Order.Ideal.shiftNatPartialEquiv`: forward shift `n ↦ n + 1` as a `PartialEquiv ℕ ℕ` between
  `Set.univ` and `{n : ℕ | 1 ≤ n}`.

## Main results

- `Set.isAlmostPermutation_refl`, `Set.IsAlmostPermutation.symm`,
  `Set.IsAlmostPermutation.trans`, `Set.isAlmostPermutation_toPartialEquiv`: identity, inverse,
  and composition closure of almost permutations, and embedding of total permutations.
- `Order.Ideal.almostPermAut_mk`, `Order.Ideal.almostPermAut_refl`,
  `Order.Ideal.almostPermAut_symm`, `Order.Ideal.almostPermAut_trans`: evaluation on quotient
  classes and groupoid functoriality of `Order.Ideal.almostPermAut`.
- `Order.Ideal.isTrivialBooleanQuotientAut_refl`, `Order.Ideal.IsTrivialBooleanQuotientAut.symm`,
  `Order.Ideal.IsTrivialBooleanQuotientAut.trans`: identity, inverse, and composition closure of
  trivial automorphisms of `(Order.Ideal.finiteIdeal α).BooleanQuotient`.
- `Order.Ideal.not_exists_perm_restrict_shiftNat`: positive/negative witness showing that the
  shift partial equivalence `n ↦ n + 1` on `ℕ` is an almost permutation that does not extend to
  any total permutation of `ℕ`.

## References

* T. Jech, *Set Theory* (2003), Springer Monographs in Mathematics, Ch. 7, ISBN 978-3-540-44085-7.
* S. Shelah, *Proper and Improper Forcing* (1998), Springer-Verlag, Berlin, ISBN 978-3-540-51700-9.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
* Will Brian, Alan Dow, *Nontrivial automorphisms of $\mathcal P(ω)/\mathrm{Fin}$ in Cohen
  models*, arXiv:2603.07214 (2026) (source licensed under CC BY 4.0).

## Tags

almost permutation, Fréchet ideal, Boolean quotient, trivial automorphism, shift map
-/

public section

namespace Set

/-- A partial bijection `f : PartialEquiv α α` is an *almost permutation* of `α` if both its
domain `f.source` and its codomain `f.target` are cofinite subsets of `α`. -/
@[expose]
def IsAlmostPermutation {α : Type*} (f : PartialEquiv α α) : Prop :=
  (f.source)ᶜ.Finite ∧ (f.target)ᶜ.Finite

/-- Definitional unfolding of `Set.IsAlmostPermutation`. -/
theorem isAlmostPermutation_def {α : Type*} (f : PartialEquiv α α) :
    IsAlmostPermutation f = ((f.source)ᶜ.Finite ∧ (f.target)ᶜ.Finite) := rfl

/-- Characterization of `Set.IsAlmostPermutation f` in terms of cofinite `source` and `target`. -/
@[simp, grind =]
theorem isAlmostPermutation_iff {α : Type*} {f : PartialEquiv α α} :
    IsAlmostPermutation f ↔ (f.source)ᶜ.Finite ∧ (f.target)ᶜ.Finite := Iff.rfl

/-- The identity partial equivalence `PartialEquiv.refl α` is an almost permutation. -/
theorem isAlmostPermutation_refl (α : Type*) :
    IsAlmostPermutation (PartialEquiv.refl α) := by
  simp [IsAlmostPermutation]

/-- The inverse `f.symm` of an almost permutation is an almost permutation. -/
theorem IsAlmostPermutation.symm {α : Type*} {f : PartialEquiv α α}
    (hf : IsAlmostPermutation f) : IsAlmostPermutation f.symm :=
  ⟨hf.2, hf.1⟩

private lemma finite_compl_trans_source {α : Type*} {f g : PartialEquiv α α}
    (hf : (f.source)ᶜ.Finite) (hg : (g.source)ᶜ.Finite) :
    ((f.trans g).source)ᶜ.Finite := by
  have hsub : ((f.trans g).source)ᶜ ⊆ f.sourceᶜ ∪ f.symm '' g.sourceᶜ := by
    intro x hx
    simp only [PartialEquiv.trans_source, Set.mem_compl_iff, Set.mem_inter_iff,
      Set.mem_preimage, not_and] at hx
    by_cases hxs : x ∈ f.source
    · exact Or.inr ⟨f x, hx hxs, f.left_inv hxs⟩
    · exact Or.inl hxs
  exact (hf.union (hg.image _)).subset hsub

/-- The composition `f.trans g` of two almost permutations is an almost permutation. -/
theorem IsAlmostPermutation.trans {α : Type*} {f g : PartialEquiv α α}
    (hf : IsAlmostPermutation f) (hg : IsAlmostPermutation g) :
    IsAlmostPermutation (f.trans g) := by
  refine ⟨finite_compl_trans_source hf.1 hg.1, ?_⟩
  have htgt : ((f.trans g).target)ᶜ = ((g.symm.trans f.symm).source)ᶜ := by
    simp only [PartialEquiv.trans_target, PartialEquiv.trans_source, PartialEquiv.symm_source]
  rw [htgt]
  exact finite_compl_trans_source hg.2 hf.2

/-- Every total permutation `e : Equiv.Perm α` defines an almost permutation via
`Equiv.toPartialEquiv`. -/
theorem isAlmostPermutation_toPartialEquiv {α : Type*} (e : Equiv.Perm α) :
    IsAlmostPermutation e.toPartialEquiv := by
  simp [IsAlmostPermutation]

end Set

namespace Order.Ideal

section AlmostPermAut

variable {α : Type*} {f : PartialEquiv α α}

private lemma finite_sdiff_image_of_sdiff {A B : Set α}
    (hAB : (A \ B).Finite) : ((f '' A) \ (f '' B)).Finite := by
  have hsub : (f '' A) \ (f '' B) ⊆ f '' (A \ B) := by
    rintro y ⟨⟨x, hxA, rfl⟩, hyB⟩
    exact ⟨x, ⟨hxA, fun hxB ↦ hyB ⟨x, hxB, rfl⟩⟩, rfl⟩
  exact (hAB.image f).subset hsub

private lemma finite_sdiff_preimage_image_self (hf : Set.IsAlmostPermutation f) (A : Set α) :
    (A \ (f.symm '' (f '' A))).Finite := by
  have hsub : A \ (f.symm '' (f '' A)) ⊆ f.sourceᶜ := by
    rintro x ⟨hxA, hxnot⟩ hxs
    exact hxnot ⟨f x, ⟨x, hxA, rfl⟩, f.left_inv hxs⟩
  exact hf.1.subset hsub

private lemma finite_image_preimage_sdiff_self (hf : Set.IsAlmostPermutation f) (A : Set α) :
    ((f.symm '' (f '' A)) \ A).Finite := by
  have hsub : (f.symm '' (f '' A)) \ A ⊆ f.symm '' (f '' (f.sourceᶜ)) := by
    rintro x ⟨⟨y, ⟨a, haA, rfl⟩, rfl⟩, hxA⟩
    refine ⟨f a, ⟨a, fun has ↦ ?_, rfl⟩, rfl⟩
    rw [f.left_inv has] at hxA
    exact hxA haA
  exact ((hf.1.image f).image f.symm).subset hsub

private lemma symmDiffSetoid_symm_image_image_self (hf : Set.IsAlmostPermutation f) (A : Set α) :
    (finiteIdeal α).symmDiffSetoid (f.symm '' (f '' A)) A := by
  rw [symmDiffSetoid_rel_iff, mem_finiteIdeal_iff, Set.symmDiff_def, Set.finite_union]
  exact ⟨finite_image_preimage_sdiff_self hf A, finite_sdiff_preimage_image_self hf A⟩

/-- The canonical order automorphism of `(Order.Ideal.finiteIdeal α).BooleanQuotient` induced by
an almost permutation `f : PartialEquiv α α`, acting by `[A]_Fin ↦ [f '' A]_Fin`. -/
@[expose]
def almostPermAut (hf : Set.IsAlmostPermutation f) :
    (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal α).BooleanQuotient where
  toFun := Quotient.map (fun A : Set α ↦ f '' A) (by
    intro _ _ h
    change (finiteIdeal α).symmDiffSetoid _ _ at h ⊢
    rw [symmDiffSetoid_rel_iff, mem_finiteIdeal_iff, Set.symmDiff_def, Set.finite_union] at h ⊢
    exact ⟨finite_sdiff_image_of_sdiff h.1, finite_sdiff_image_of_sdiff h.2⟩)
  invFun := Quotient.map (fun B : Set α ↦ f.symm '' B) (by
    intro _ _ h
    change (finiteIdeal α).symmDiffSetoid _ _ at h ⊢
    rw [symmDiffSetoid_rel_iff, mem_finiteIdeal_iff, Set.symmDiff_def, Set.finite_union] at h ⊢
    exact ⟨finite_sdiff_image_of_sdiff h.1, finite_sdiff_image_of_sdiff h.2⟩)
  left_inv q := by
    induction q using Quotient.ind with
    | _ A => exact Quotient.sound (symmDiffSetoid_symm_image_image_self hf A)
  right_inv q := by
    induction q using Quotient.ind with
    | _ B => exact Quotient.sound (symmDiffSetoid_symm_image_image_self hf.symm B)
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Quotient.ind with
    | _ A =>
      induction q₂ using Quotient.ind with
      | _ B =>
        change ((f '' A) \ (f '' B)).Finite ↔ (A \ B).Finite
        refine ⟨fun h ↦ ?_, fun h ↦ finite_sdiff_image_of_sdiff h⟩
        have h1 : ((f.symm '' (f '' A)) \ (f.symm '' (f '' B))).Finite :=
          finite_sdiff_image_of_sdiff h
        have h2 : (A \ (f.symm '' (f '' A))).Finite := finite_sdiff_preimage_image_self hf A
        have h3 : ((f.symm '' (f '' B)) \ B).Finite := finite_image_preimage_sdiff_self hf B
        have hsub : A \ B ⊆ (A \ (f.symm '' (f '' A))) ∪
            ((f.symm '' (f '' A)) \ (f.symm '' (f '' B))) ∪ ((f.symm '' (f '' B)) \ B) := by
          intro x ⟨hxA, hxB⟩
          by_cases hx1 : x ∈ f.symm '' (f '' A)
          · by_cases hx2 : x ∈ f.symm '' (f '' B)
            · exact Or.inr ⟨hx2, hxB⟩
            · exact Or.inl (Or.inr ⟨hx1, hx2⟩)
          · exact Or.inl (Or.inl ⟨hxA, hx1⟩)
        exact ((h2.union h1).union h3).subset hsub

/-- Evaluation of `Order.Ideal.almostPermAut` on projected classes `[A]_Fin`. -/
@[simp, grind =]
theorem almostPermAut_mk (hf : Set.IsAlmostPermutation f) (A : Set α) :
    almostPermAut hf ((finiteIdeal α).mkBooleanQuotient A) =
      (finiteIdeal α).mkBooleanQuotient (f '' A) := rfl

/-- The almost permutation `PartialEquiv.refl α` induces the identity automorphism. -/
@[simp]
theorem almostPermAut_refl (α : Type*) :
    almostPermAut (Set.isAlmostPermutation_refl α) =
      OrderIso.refl (finiteIdeal α).BooleanQuotient := by
  ext q
  induction q using BooleanQuotient.ind with
  | h A => simp

/-- The inverse almost permutation `f.symm` induces the inverse automorphism. -/
theorem almostPermAut_symm (hf : Set.IsAlmostPermutation f) :
    almostPermAut hf.symm = (almostPermAut hf).symm := rfl

/-- Composition of almost permutations corresponds to composition of induced automorphisms. -/
theorem almostPermAut_trans {g : PartialEquiv α α} (hf : Set.IsAlmostPermutation f)
    (hg : Set.IsAlmostPermutation g) :
    almostPermAut (hf.trans hg) = (almostPermAut hf).trans (almostPermAut hg) := by
  ext q
  induction q using BooleanQuotient.ind with
  | h A =>
    simp only [OrderIso.trans_apply, almostPermAut_mk, mkBooleanQuotient_eq_iff,
      mem_finiteIdeal_iff, Set.symmDiff_def, Set.finite_union]
    refine ⟨?_, ?_⟩
    · have hsub : (f.trans g) '' A ⊆ g '' (f '' A) := by
        rintro _ ⟨x, hxA, rfl⟩
        exact ⟨f x, ⟨x, hxA, rfl⟩, rfl⟩
      rw [Set.sdiff_eq_empty.mpr hsub]
      exact Set.finite_empty
    · have hsub : (g '' (f '' A)) \ ((f.trans g) '' A) ⊆ g '' (f.sourceᶜ) := by
        rintro z ⟨⟨y, ⟨x, hxA, rfl⟩, rfl⟩, hnot⟩
        refine ⟨f x, fun hxs ↦ hnot ⟨x, hxA, rfl⟩, rfl⟩
      exact (hf.1.image g).subset hsub

/-- An order automorphism `Φ` of `(Order.Ideal.finiteIdeal α).BooleanQuotient` is *trivial* if it
is induced by some almost permutation of `α`. -/
@[expose]
def IsTrivialBooleanQuotientAut
    (Φ : (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal α).BooleanQuotient) : Prop :=
  ∃ (f : PartialEquiv α α) (hf : Set.IsAlmostPermutation f), almostPermAut hf = Φ

/-- Definitional unfolding of `Order.Ideal.IsTrivialBooleanQuotientAut`. -/
theorem isTrivialBooleanQuotientAut_def
    (Φ : (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal α).BooleanQuotient) :
    IsTrivialBooleanQuotientAut Φ =
      ∃ (f : PartialEquiv α α) (hf : Set.IsAlmostPermutation f), almostPermAut hf = Φ := rfl

/-- Characterization of trivial automorphisms of `(Order.Ideal.finiteIdeal α).BooleanQuotient`. -/
@[simp, grind =]
theorem isTrivialBooleanQuotientAut_iff
    {Φ : (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal α).BooleanQuotient} :
    IsTrivialBooleanQuotientAut Φ ↔
      ∃ (f : PartialEquiv α α) (hf : Set.IsAlmostPermutation f), almostPermAut hf = Φ := Iff.rfl

/-- The identity automorphism of `(Order.Ideal.finiteIdeal α).BooleanQuotient` is trivial. -/
theorem isTrivialBooleanQuotientAut_refl (α : Type*) :
    IsTrivialBooleanQuotientAut (OrderIso.refl (finiteIdeal α).BooleanQuotient) :=
  ⟨PartialEquiv.refl α, Set.isAlmostPermutation_refl α, almostPermAut_refl α⟩

/-- Trivial automorphisms are closed under inversion. -/
theorem IsTrivialBooleanQuotientAut.symm
    {Φ : (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal α).BooleanQuotient}
    (hΦ : IsTrivialBooleanQuotientAut Φ) : IsTrivialBooleanQuotientAut Φ.symm := by
  obtain ⟨f, hf, rfl⟩ := hΦ
  exact ⟨f.symm, hf.symm, almostPermAut_symm hf⟩

/-- Trivial automorphisms are closed under composition. -/
theorem IsTrivialBooleanQuotientAut.trans
    {Φ Ψ : (finiteIdeal α).BooleanQuotient ≃o (finiteIdeal α).BooleanQuotient}
    (hΦ : IsTrivialBooleanQuotientAut Φ) (hΨ : IsTrivialBooleanQuotientAut Ψ) :
    IsTrivialBooleanQuotientAut (Φ.trans Ψ) := by
  obtain ⟨f, hf, rfl⟩ := hΦ
  obtain ⟨g, hg, rfl⟩ := hΨ
  exact ⟨f.trans g, hf.trans hg, almostPermAut_trans hf hg⟩

/-- The forward shift `n ↦ n + 1` as a `PartialEquiv ℕ ℕ` between `Set.univ` and `{n | 1 ≤ n}`. -/
@[expose]
def shiftNatPartialEquiv : PartialEquiv ℕ ℕ where
  toFun n := n + 1
  invFun n := n - 1
  source := Set.univ
  target := {n : ℕ | 1 ≤ n}
  map_source' _ _ := Nat.succ_pos _
  map_target' _ _ := trivial
  left_inv' _ _ := Nat.add_sub_cancel _ 1
  right_inv' _ hn := Nat.sub_add_cancel hn

/-- Positive witness: `shiftNatPartialEquiv` is an almost permutation of `ℕ` (inducing a nontrivial
shift automorphism of `𝒫(ℕ)/Fin`), yet it is not the restriction of any total permutation of `ℕ`. -/
theorem not_exists_perm_restrict_shiftNat :
    Set.IsAlmostPermutation shiftNatPartialEquiv ∧
      ¬ ∃ e : Equiv.Perm ℕ, ∀ n : ℕ, e n = shiftNatPartialEquiv n := by
  refine ⟨⟨by simp [shiftNatPartialEquiv], ?_⟩, ?_⟩
  · rw [show (shiftNatPartialEquiv.target)ᶜ = ({0} : Set ℕ) by
      ext n
      simp [shiftNatPartialEquiv]]
    exact Set.finite_singleton 0
  · rintro ⟨e, he⟩
    obtain ⟨n, hn⟩ := e.surjective 0
    exact Nat.succ_ne_zero n ((he n).symm.trans hn)

end AlmostPermAut

end Order.Ideal
