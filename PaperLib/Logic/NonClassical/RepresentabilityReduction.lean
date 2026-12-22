/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.RelationAlgebra
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Base-Universe, Downward Skolem, and Finite Feeble Base Reductions

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
universe-transfer reductions (showing every strong, qualitative, or feeble representation of
`A : Type u` over any base `U : Type v` descends to a base in `Type u`), downward
Löwenheim–Skolem reductions to countable base types in `Type 0` when `A` is countable, the
`2 * |At(A)|` finite base bound for feeble representations, and the equivalences between
`RelationAlgebra.IsRepresentable Set.univ A` / `RelationAlgebra.IsSquareRepresentable Set.univ A`
and `IsStronglyRepresentable A` / `IsStronglySquareRepresentable A` for countable associative
relation algebras.

## Main results

* `RelationAlgebra.IsStronglyRepresentable.of_isStrongRepOn`,
  `RelationAlgebra.IsStronglySquareRepresentable.of_isStrongSquareRep`,
  `RelationAlgebra.IsQualitativelyRepresentable.of_isQualRep`,
  `RelationAlgebra.IsFeeblyRepresentable.of_isFeebleRep`: arbitrary-universe representation
  descent to `Type u` via quotienting witness families.
* `RelationAlgebra.exists_countable_strongRepOn_of_countable`,
  `RelationAlgebra.exists_countable_strongSquareRep_of_countable`,
  `RelationAlgebra.exists_countable_qualRep_of_countable`,
  `RelationAlgebra.exists_countable_feebleRep_of_countable`: downward Löwenheim–Skolem
  reductions for countable nonassociative relation algebras.
* `RelationAlgebra.isStronglyRepresentable_iff_exists`,
  `RelationAlgebra.isStronglySquareRepresentable_iff_exists`,
  `RelationAlgebra.isQualitativelyRepresentable_iff_exists`,
  `RelationAlgebra.isFeeblyRepresentable_iff_exists`: universe-decoupled representability
  characterizations for countable algebras.
* `RelationAlgebra.exists_finite_feebleRep_card_le`: linear finite feeble representation bound
  `2 * |At(A)|`.
* `RelationAlgebra.isRepresentable_iff_isStronglyRepresentable`,
  `RelationAlgebra.isSquareRepresentable_iff_isStronglySquareRepresentable`: equivalences between
  upstream `RelationAlgebra.IsRepresentable Set.univ` / `IsSquareRepresentable Set.univ` and
  `IsStronglyRepresentable` / `IsStronglySquareRepresentable` for countable associative relation
  algebras.

## References

* A. Tarski, *On the calculus of relations*, Journal of Symbolic Logic **6** (1941), 73–89,
  `doi:10.2307/2268577`.
* R. Maddux, *Some varieties containing relation algebras*, Transactions of the American
  Mathematical Society **272** (1982), 501–526, `doi:10.1090/s0002-9947-1982-0662049-7`.
* R. Hirsch and I. Hodkinson, *Relation Algebras by Games*, Studies in Logic and the
  Foundations of Mathematics **147**, Elsevier, 2002, ISBN 978-0-444-50932-1.
* R. D. Maddux, *Relation Algebras*, Studies in Logic and the Foundations of Mathematics
  **150**, Elsevier, 2006, ISBN 0-444-52013-9.
* R. Hirsch, M. Jackson, and T. Kowalski, *Algebraic foundations for qualitative calculi and
  networks*, Theoretical Computer Science **768** (2019), 99–116,
  `doi:10.1016/j.tcs.2019.02.033`.
* Badriah Al Juaid, Marcel Jackson, James Koussas, Tomasz Kowalski, *Qualitative representations
  of chromatic algebras*, arXiv:2201.03098 (2022) (source licensed under CC BY 4.0).

## Tags

relation algebra, nonassociative relation algebra, Löwenheim–Skolem, representability,
feeble representation
-/

public section

namespace RelationAlgebra

universe u v

open scoped RelationAlgebra SetRel

section DownwardSkolem

private lemma subsingleton_of_isEmpty_base {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [hU : IsEmpty U] {φ : A → SetRel U U} (hφ : IsHerdMap φ) :
    Subsingleton A :=
  subsingleton_of_bot_eq_top <| hφ.injective <| by
    ext p
    exact hU.elim p.1

private lemma isStrongSquareRep_of_isStrongRepOn_univ {A : Type u} {U : Type v}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U}
    (hφ : IsStrongRepOn φ Set.univ) : IsStrongSquareRep φ :=
  isStrongSquareRep_iff.mpr
    ⟨⟨hφ.injective, hφ.map_bot, by simp [hφ.map_top], hφ.map_relId, hφ.map_sup, hφ.map_inf,
      fun a ↦ by simp [hφ.map_compl, Set.compl_eq_univ_sdiff], hφ.map_conv⟩, hφ.map_comp⟩

private lemma empty_isStrongRepOn {A : Type u} {W : Type*} [BooleanAlgebra A] [NonAssocRelAlg A]
    [hW : IsEmpty W] [Subsingleton A] :
    IsStrongRepOn (fun _ : A ↦ (∅ : SetRel W W)) Set.univ :=
  { equiv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
    injective := fun a b _ ↦ Subsingleton.elim a b
    map_bot := rfl
    map_top := by ext p; exact hW.elim p.1
    map_relId := by ext p; exact hW.elim p.1
    map_sup := fun _ _ ↦ by simp
    map_inf := fun _ _ ↦ by simp
    map_compl := fun _ ↦ by ext p; exact hW.elim p.1
    map_conv := fun _ ↦ rfl
    map_comp := fun _ _ ↦ by ext p; exact hW.elim p.1 }

private lemma empty_isStrongSquareRep {A : Type u} {W : Type*} [BooleanAlgebra A]
    [NonAssocRelAlg A] [IsEmpty W] [Subsingleton A] :
    IsStrongSquareRep (fun _ : A ↦ (∅ : SetRel W W)) :=
  isStrongSquareRep_of_isStrongRepOn_univ empty_isStrongRepOn

private lemma empty_isQualRep {A : Type u} {W : Type*} [BooleanAlgebra A] [NonAssocRelAlg A]
    [IsEmpty W] [Subsingleton A] :
    IsQualRep (fun _ : A ↦ (∅ : SetRel W W)) :=
  empty_isStrongSquareRep.isQualRep

private lemma empty_isFeebleRep {A : Type u} {W : Type*} [BooleanAlgebra A] [NonAssocRelAlg A]
    [IsEmpty W] [Subsingleton A] :
    IsFeebleRep (fun _ : A ↦ (∅ : SetRel W W)) :=
  empty_isQualRep.isFeebleRep

private lemma exists_sep_pair {A : Type u} {U : Type v} [Nonempty U]
    {φ : A → SetRel U U} (hinj : Function.Injective φ) (a b : A) :
    ∃ w : U × U, a ≠ b → (w ∈ φ a ∧ w ∉ φ b) ∨ (w ∈ φ b ∧ w ∉ φ a) := by
  classical
  by_cases hab : a = b
  · exact ⟨(Classical.arbitrary U, Classical.arbitrary U), fun h ↦ absurd hab h⟩
  · have hne : φ a ≠ φ b := fun h ↦ hab (hinj h)
    by_contra hno
    push Not at hno
    apply hne
    ext w
    have hw := (hno w).2
    exact ⟨hw.1, hw.2⟩

private lemma comap_subtype_injective {A : Type u} {U : Type v} {φ : A → SetRel U U} (S : Set U)
    (hsep : ∀ a b : A, a ≠ b → ∃ x y : U, x ∈ S ∧ y ∈ S ∧
      (((x, y) ∈ φ a ∧ (x, y) ∉ φ b) ∨ ((x, y) ∈ φ b ∧ (x, y) ∉ φ a))) :
    Function.Injective (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S) := by
  intro a b hab
  by_contra hne
  obtain ⟨x, y, hx, hy, hxy⟩ := hsep a b hne
  have heq := congrArg (fun T ↦ ((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)) ∈ T) hab
  rcases hxy with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hb (heq.mp ha)
  · exact ha (heq.mpr hb)

private lemma comap_subtype_isHerdMap {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsHerdMap φ) (S : Set U)
    (hsep : ∀ a b : A, a ≠ b → ∃ x y : U, x ∈ S ∧ y ∈ S ∧
      (((x, y) ∈ φ a ∧ (x, y) ∉ φ b) ∨ ((x, y) ∈ φ b ∧ (x, y) ∉ φ a))) :
    IsHerdMap (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S) :=
  { injective := comap_subtype_injective S hsep
    map_bot := by simp [hφ.map_bot]
    map_top := by simp [hφ.map_top]
    map_relId := by ext ⟨x, y⟩; simp [hφ.map_relId, Subtype.ext_iff]
    map_sup := fun a b ↦ by ext ⟨x, y⟩; simp [hφ.map_sup]
    map_inf := fun a b ↦ by ext ⟨x, y⟩; simp [hφ.map_inf]
    map_compl := fun a ↦ by ext ⟨x, y⟩; simp [hφ.map_compl]
    map_conv := fun a ↦ by ext ⟨x, y⟩; simp [hφ.map_conv] }

private lemma comap_subtype_isStrongRepOn {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E)
    (S : Set U)
    (hsep : ∀ a b : A, a ≠ b → ∃ x y : U, x ∈ S ∧ y ∈ S ∧
      (((x, y) ∈ φ a ∧ (x, y) ∉ φ b) ∨ ((x, y) ∈ φ b ∧ (x, y) ∉ φ a)))
    (hcomp : ∀ a b : A, ∀ x y : S, (x.val, y.val) ∈ φ (a ;ᵣ b) →
      ∃ z : S, (x.val, z.val) ∈ φ a ∧ (z.val, y.val) ∈ φ b) :
    IsStrongRepOn (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S)
      (Prod.map Subtype.val Subtype.val ⁻¹' E) :=
  { equiv := ⟨fun x ↦ hφ.equiv.refl x.val, fun h ↦ hφ.equiv.symm h,
      fun h₁ h₂ ↦ hφ.equiv.trans h₁ h₂⟩
    injective := comap_subtype_injective S hsep
    map_bot := by simp [hφ.map_bot]
    map_top := by ext ⟨x, y⟩; simp [hφ.map_top]
    map_relId := by ext ⟨x, y⟩; simp [hφ.map_relId, Subtype.ext_iff]
    map_sup := fun a b ↦ by ext ⟨x, y⟩; simp [hφ.map_sup]
    map_inf := fun a b ↦ by ext ⟨x, y⟩; simp [hφ.map_inf]
    map_compl := fun a ↦ by ext ⟨x, y⟩; simp [hφ.map_compl]
    map_conv := fun a ↦ by ext ⟨x, y⟩; simp [hφ.map_conv]
    map_comp := fun a b ↦ by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Prod.map_apply, SetRel.mem_comp]
      exact ⟨fun hxy ↦ hcomp a b x y hxy, fun ⟨z, hxz, hzy⟩ ↦ hφ.map_comp a b ▸ ⟨z.val, hxz, hzy⟩⟩ }

private def StrongChainIdx (A : Type u) : ℕ → Type u
  | 0 => Bool × A × A
  | n + 1 => StrongChainIdx A n ⊕ ((StrongChainIdx A n × StrongChainIdx A n) × A × A)

private lemma countable_strongChainIdx {A : Type u} [Countable A] :
    ∀ n : ℕ, Countable (StrongChainIdx A n)
  | 0 => by dsimp [StrongChainIdx]; infer_instance
  | n + 1 => by
    have : Countable (StrongChainIdx A n) := countable_strongChainIdx n
    dsimp [StrongChainIdx]; infer_instance

private def liftStrongChainIdx {A : Type u} :
    ∀ {m n : ℕ}, m ≤ n → StrongChainIdx A m → StrongChainIdx A n
  | _, 0, h, x => by
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero h
    exact x
  | m, n + 1, h, x =>
    if hlt : m ≤ n then Sum.inl (liftStrongChainIdx hlt x)
    else by
      obtain rfl : m = n + 1 := by omega
      exact x

private lemma liftStrongChainIdx_refl {A : Type u} {n : ℕ} (x : StrongChainIdx A n) :
    liftStrongChainIdx (le_refl n) x = x := by
  cases n with
  | zero => rfl
  | succ n => simp [liftStrongChainIdx]

private noncomputable def compWitness {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E)
    {x y : U} {a b : A} (h : (x, y) ∈ φ (a ;ᵣ b)) : U :=
  (SetRel.mem_comp.mp (hφ.map_comp a b ▸ h)).choose

private lemma compWitness_spec {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E)
    {x y : U} {a b : A} (h : (x, y) ∈ φ (a ;ᵣ b)) :
    (x, compWitness hφ h) ∈ φ a ∧ (compWitness hφ h, y) ∈ φ b :=
  (SetRel.mem_comp.mp (hφ.map_comp a b ▸ h)).choose_spec

private noncomputable def strongChainVal {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Nonempty U] {φ : A → SetRel U U} {E : SetRel U U}
    (hφ : IsStrongRepOn φ E) : ∀ n : ℕ, StrongChainIdx A n → U
  | 0, (false, a, b) => (exists_sep_pair hφ.injective a b).choose.1
  | 0, (true, a, b) => (exists_sep_pair hφ.injective a b).choose.2
  | n + 1, Sum.inl x => strongChainVal hφ n x
  | n + 1, Sum.inr ((i, j), a, b) => by
    classical
    let ui := strongChainVal hφ n i
    let uj := strongChainVal hφ n j
    exact if h : (ui, uj) ∈ φ (a ;ᵣ b) then compWitness hφ h else ui

private lemma strongChainVal_lift {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Nonempty U] {φ : A → SetRel U U} {E : SetRel U U}
    (hφ : IsStrongRepOn φ E) {m n : ℕ} (h : m ≤ n) (x : StrongChainIdx A m) :
    strongChainVal hφ n (liftStrongChainIdx h x) = strongChainVal hφ m x := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · simp only [liftStrongChainIdx, hmn, ↓reduceDIte, strongChainVal]
      exact ih hmn
    · obtain rfl : m = n + 1 := by omega
      simp [liftStrongChainIdx_refl]

private lemma exists_same_universe_strongRepOn {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E) :
    ∃ (W : Type u) (ψ : A → SetRel W W) (E' : SetRel W W),
      IsStrongRepOn ψ E' ∧ (E = Set.univ → E' = Set.univ) ∧ (Countable A → Countable W) := by
  classical
  rcases isEmpty_or_nonempty U with hU | hU
  · have : Subsingleton A :=
      subsingleton_of_isEmpty_base
        ⟨hφ.injective, hφ.map_bot, by ext p; exact hU.elim p.1, hφ.map_relId,
         hφ.map_sup, hφ.map_inf, fun a ↦ by ext p; exact hU.elim p.1, hφ.map_conv⟩
    exact ⟨ULift.{u} Empty, _, _, empty_isStrongRepOn, fun _ ↦ rfl, fun _ ↦ inferInstance⟩
  · -- Step 1: Form the ω-chain witness range S ⊆ U.
    let f : (Σ n : ℕ, StrongChainIdx A n) → U := fun ⟨n, x⟩ ↦ strongChainVal hφ n x
    let S := Set.range f
    -- Step 2: Verify IsStrongRepOn on the restricted map over S.
    have hS : IsStrongRepOn (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S)
        (Prod.map Subtype.val Subtype.val ⁻¹' E) := by
      refine comap_subtype_isStrongRepOn hφ S (fun a b hne ↦ ?_) (fun a b x y hxy ↦ ?_)
      · exact ⟨(exists_sep_pair hφ.injective a b).choose.1,
          (exists_sep_pair hφ.injective a b).choose.2,
          ⟨⟨0, (false, a, b)⟩, rfl⟩, ⟨⟨0, (true, a, b)⟩, rfl⟩,
          (exists_sep_pair hφ.injective a b).choose_spec hne⟩
      · obtain ⟨⟨n₁, i₁⟩, hx⟩ := x.property
        obtain ⟨⟨n₂, i₂⟩, hy⟩ := y.property
        let N := max n₁ n₂
        let j₁ := liftStrongChainIdx (le_max_left n₁ n₂) i₁
        let j₂ := liftStrongChainIdx (le_max_right n₁ n₂) i₂
        have hj₁ : strongChainVal hφ N j₁ = x.val := (strongChainVal_lift hφ _ _).trans hx
        have hj₂ : strongChainVal hφ N j₂ = y.val := (strongChainVal_lift hφ _ _).trans hy
        have hxy' : (strongChainVal hφ N j₁, strongChainVal hφ N j₂) ∈ φ (a ;ᵣ b) := by
          rw [hj₁, hj₂]; exact hxy
        have hzS : compWitness hφ hxy' ∈ S :=
          ⟨⟨N + 1, Sum.inr ((j₁, j₂), a, b)⟩, by simp [f, strongChainVal, hxy']⟩
        have hz_spec := compWitness_spec hφ hxy'
        exact ⟨⟨compWitness hφ hxy', hzS⟩, hj₁ ▸ hz_spec.1, hj₂ ▸ hz_spec.2⟩
    -- Step 3: Quotient the index type by ker f to descend into Type u.
    let W := Quotient (Setoid.ker f)
    let e : W ≃ S := Setoid.quotientKerEquivRange f
    refine ⟨W, _, _, hS.comap_equiv e, fun hE ↦ by subst hE; rfl, fun _ ↦ ?_⟩
    have : ∀ n : ℕ, Countable (StrongChainIdx A n) := countable_strongChainIdx
    exact Quotient.countable

private lemma exists_same_universe_qualRep {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsQualRep φ) :
    ∃ (W : Type u) (ψ : A → SetRel W W), IsQualRep ψ ∧ (Countable A → Countable W) := by
  classical
  obtain ⟨hherd, hq⟩ := isQualRep_iff.mp hφ
  rcases isEmpty_or_nonempty U with hU | hU
  · have : Subsingleton A := subsingleton_of_isEmpty_base hherd
    exact ⟨ULift.{u} Empty, _, empty_isQualRep, fun _ ↦ inferInstance⟩
  · -- Step 1: Collect separating pairs and failed-composition witness triples into S ⊆ U.
    have htri : ∀ a b c : A, ∃ w : U × U × U, ¬ (a ;ᵣ b ≤ c) →
        (w.1, w.2.2) ∈ φ a ∧ (w.2.2, w.2.1) ∈ φ b ∧ (w.1, w.2.1) ∉ φ c := fun a b c ↦ by
      by_cases hle : a ;ᵣ b ≤ c
      · exact ⟨(Classical.arbitrary U, Classical.arbitrary U, Classical.arbitrary U),
          fun h ↦ absurd hle h⟩
      · have hnsub : ¬ (φ a ○ φ b ⊆ φ c) := mt (hq a b c).mp hle
        rw [Set.not_subset] at hnsub
        obtain ⟨⟨x, y⟩, ⟨z, hxz, hzy⟩, hxy⟩ := hnsub
        exact ⟨(x, y, z), fun _ ↦ ⟨hxz, hzy, hxy⟩⟩
    let Idx := (Bool × A × A) ⊕ (Fin 3 × A × A × A)
    let f : Idx → U
      | Sum.inl (false, a, b) => (exists_sep_pair hherd.injective a b).choose.1
      | Sum.inl (true, a, b) => (exists_sep_pair hherd.injective a b).choose.2
      | Sum.inr (0, a, b, c) => (htri a b c).choose.1
      | Sum.inr (1, a, b, c) => (htri a b c).choose.2.1
      | Sum.inr (2, a, b, c) => (htri a b c).choose.2.2
    let S := Set.range f
    -- Step 2: Verify IsQualRep on the restriction to S and quotient into Type u.
    have hherdS :
        IsHerdMap (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S) :=
      comap_subtype_isHerdMap hherd S fun a b hab ↦
        ⟨(exists_sep_pair hherd.injective a b).choose.1,
         (exists_sep_pair hherd.injective a b).choose.2,
         ⟨Sum.inl (false, a, b), rfl⟩, ⟨Sum.inl (true, a, b), rfl⟩,
         (exists_sep_pair hherd.injective a b).choose_spec hab⟩
    have hqualS :
        IsQualRep (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S) := by
      rw [isQualRep_iff]
      refine ⟨hherdS, fun a b c ↦ ⟨fun hsub ↦ ?_, fun hle ⟨x, y⟩ ⟨z, hxz, hzy⟩ ↦ ?_⟩⟩
      · by_contra hnle
        obtain ⟨hxz, hzy, hxy⟩ := (htri a b c).choose_spec hnle
        exact hxy (@hsub
          (⟨_, ⟨Sum.inr (0, a, b, c), rfl⟩⟩, ⟨_, ⟨Sum.inr (1, a, b, c), rfl⟩⟩)
          ⟨⟨_, ⟨Sum.inr (2, a, b, c), rfl⟩⟩, hxz, hzy⟩)
      · exact (hq a b c).mpr hle ⟨z.val, hxz, hzy⟩
    let W := Quotient (Setoid.ker f)
    let e : W ≃ S := Setoid.quotientKerEquivRange f
    exact ⟨W, _, hqualS.comap_equiv e, fun _ ↦ Quotient.countable⟩

private lemma exists_same_universe_feebleRep {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsFeebleRep φ) :
    ∃ (W : Type u) (ψ : A → SetRel W W), IsFeebleRep ψ ∧ (Countable A → Countable W) := by
  classical
  obtain ⟨hherd, hf⟩ := isFeebleRep_iff.mp hφ
  rcases isEmpty_or_nonempty U with hU | hU
  · have : Subsingleton A := subsingleton_of_isEmpty_base hherd
    exact ⟨ULift.{u} Empty, _, empty_isFeebleRep, fun _ ↦ inferInstance⟩
  · let f : Bool × A × A → U
      | (false, a, b) => (exists_sep_pair hherd.injective a b).choose.1
      | (true, a, b) => (exists_sep_pair hherd.injective a b).choose.2
    let S := Set.range f
    have hherdS : IsHerdMap (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a : A → SetRel S S) :=
      comap_subtype_isHerdMap hherd S fun a b hab ↦
        ⟨(exists_sep_pair hherd.injective a b).choose.1,
         (exists_sep_pair hherd.injective a b).choose.2,
         ⟨(false, a, b), rfl⟩, ⟨(true, a, b), rfl⟩,
         (exists_sep_pair hherd.injective a b).choose_spec hab⟩
    have hfeebleS : IsFeebleRep (fun a ↦ Prod.map Subtype.val Subtype.val ⁻¹' φ a :
        A → SetRel S S) :=
      isFeebleRep_iff.mpr ⟨hherdS, fun a b ⟨x, y⟩ ⟨z, hxz, hzy⟩ ↦ hf a b ⟨z.val, hxz, hzy⟩⟩
    let W := Quotient (Setoid.ker f)
    let e : W ≃ S := Setoid.quotientKerEquivRange f
    exact ⟨W, _, hfeebleS.comap_equiv e, fun _ ↦ Quotient.countable⟩

/-- Any strong representation over an arbitrary base universe `v` yields
`IsStronglyRepresentable A` in the universe `u` of `A`. -/
lemma IsStronglyRepresentable.of_isStrongRepOn {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} {E : SetRel U U} (hφ : IsStrongRepOn φ E) :
    IsStronglyRepresentable A := by
  obtain ⟨W, ψ, E', hψ, _, _⟩ := exists_same_universe_strongRepOn hφ
  exact isStronglyRepresentable_iff.mpr ⟨W, ψ, E', hψ⟩

/-- Any strong square representation over an arbitrary base universe `v` yields
`IsStronglySquareRepresentable A`. -/
lemma IsStronglySquareRepresentable.of_isStrongSquareRep {A : Type u} {U : Type v}
    [BooleanAlgebra A] [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) :
    IsStronglySquareRepresentable A := by
  obtain ⟨W, ψ, E', hψ, hE, _⟩ := exists_same_universe_strongRepOn hφ.toIsStrongRepOn
  have hEu : E' = Set.univ := hE rfl
  subst hEu
  exact isStronglySquareRepresentable_iff.mpr ⟨W, ψ, isStrongSquareRep_of_isStrongRepOn_univ hψ⟩

/-- Any qualitative representation over an arbitrary base universe `v` yields
`IsQualitativelyRepresentable A`. -/
lemma IsQualitativelyRepresentable.of_isQualRep {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsQualRep φ) :
    IsQualitativelyRepresentable A := by
  obtain ⟨W, ψ, hψ, _⟩ := exists_same_universe_qualRep hφ
  exact isQualitativelyRepresentable_iff.mpr ⟨W, ψ, hψ⟩

/-- Any feeble representation over an arbitrary base universe `v` yields
`IsFeeblyRepresentable A`. -/
lemma IsFeeblyRepresentable.of_isFeebleRep {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] {φ : A → SetRel U U} (hφ : IsFeebleRep φ) :
    IsFeeblyRepresentable A := by
  obtain ⟨W, ψ, hψ, _⟩ := exists_same_universe_feebleRep hφ
  exact isFeeblyRepresentable_iff.mpr ⟨W, ψ, hψ⟩

private lemma countable_nat_range_equiv {W : Type u} [Countable W] :
    ∃ (V : Type) (_ : Countable V), Nonempty (V ≃ W) := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat W
  exact ⟨Set.range g, inferInstance, ⟨(Equiv.ofInjective g hg).symm⟩⟩

/-- Downward Löwenheim–Skolem reduction for strong representations of a countable
`NonAssocRelAlg A`. -/
theorem exists_countable_strongRepOn_of_countable {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Countable A] {φ : A → SetRel U U} {E : SetRel U U}
    (hφ : IsStrongRepOn φ E) :
    ∃ (W : Type) (_ : Countable W) (ψ : A → SetRel W W) (E' : SetRel W W),
      IsStrongRepOn ψ E' := by
  obtain ⟨W₀, ψ₀, E₀, hψ₀, _, hcount⟩ := exists_same_universe_strongRepOn hφ
  have : Countable W₀ := hcount ‹Countable A›
  obtain ⟨V, _, ⟨e⟩⟩ := countable_nat_range_equiv (W := W₀)
  exact ⟨V, inferInstance, _, _, hψ₀.comap_equiv e⟩

/-- Downward Löwenheim–Skolem reduction for strong square representations of a countable
`NonAssocRelAlg A`. -/
theorem exists_countable_strongSquareRep_of_countable {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Countable A] {φ : A → SetRel U U} (hφ : IsStrongSquareRep φ) :
    ∃ (W : Type) (_ : Countable W) (ψ : A → SetRel W W), IsStrongSquareRep ψ := by
  obtain ⟨W₀, ψ₀, E₀, hψ₀, hE, hcount⟩ := exists_same_universe_strongRepOn hφ.toIsStrongRepOn
  have hEu : E₀ = Set.univ := hE rfl
  subst hEu
  have : Countable W₀ := hcount ‹Countable A›
  obtain ⟨V, _, ⟨e⟩⟩ := countable_nat_range_equiv (W := W₀)
  exact ⟨V, inferInstance, _, isStrongSquareRep_of_isStrongRepOn_univ (hψ₀.comap_equiv e)⟩

/-- Downward Löwenheim–Skolem reduction for qualitative representations of a countable
`NonAssocRelAlg A`. -/
theorem exists_countable_qualRep_of_countable {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Countable A] {φ : A → SetRel U U} (hφ : IsQualRep φ) :
    ∃ (W : Type) (_ : Countable W) (ψ : A → SetRel W W), IsQualRep ψ := by
  obtain ⟨W₀, ψ₀, hψ₀, hcount⟩ := exists_same_universe_qualRep hφ
  have : Countable W₀ := hcount ‹Countable A›
  obtain ⟨V, _, ⟨e⟩⟩ := countable_nat_range_equiv (W := W₀)
  exact ⟨V, inferInstance, _, hψ₀.comap_equiv e⟩

/-- Downward Löwenheim–Skolem reduction for feeble representations of a countable
`NonAssocRelAlg A`. -/
theorem exists_countable_feebleRep_of_countable {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Countable A] {φ : A → SetRel U U} (hφ : IsFeebleRep φ) :
    ∃ (W : Type) (_ : Countable W) (ψ : A → SetRel W W), IsFeebleRep ψ := by
  obtain ⟨W₀, ψ₀, hψ₀, hcount⟩ := exists_same_universe_feebleRep hφ
  have : Countable W₀ := hcount ‹Countable A›
  obtain ⟨V, _, ⟨e⟩⟩ := countable_nat_range_equiv (W := W₀)
  exact ⟨V, inferInstance, _, hψ₀.comap_equiv e⟩

/-- Every finite feebly representable `NonAssocRelAlg A` admits a feeble representation on a
finite base type `V : Type` of cardinality at most `2 * |At(A)|`. -/
theorem exists_finite_feebleRep_card_le {A : Type u} {U : Type v} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Finite A] {φ : A → SetRel U U} (hφ : IsFeebleRep φ) :
    ∃ (V : Type) (_ : Fintype V) (ψ : A → SetRel V V),
      IsFeebleRep ψ ∧ Fintype.card V ≤ 2 * Nat.card {a : A // IsAtom a} := by
  classical
  obtain ⟨hherd, hf⟩ := isFeebleRep_iff.mp hφ
  -- Step 1: Handle the subsingleton algebra on the empty base.
  by_cases hsub : Subsingleton A
  · exact ⟨Empty, inferInstance, fun _ ↦ ∅, empty_isFeebleRep, by simp⟩
  -- Step 2: Pick one witness pair per atom of `A` and restrict `φ` to their finite union `W`.
  · let : Fintype {a : A // IsAtom a} := Fintype.ofFinite _
    have hnonempty : ∀ a : {x : A // IsAtom x}, ∃ p : U × U, p ∈ φ a.val := fun a ↦ by
      by_contra hno
      push Not at hno
      have hemp : φ a.val = φ ⊥ := by
        rw [hherd.map_bot]
        ext p
        simp [hno p]
      exact a.property.ne_bot (hherd.injective hemp)
    let pick : {x : A // IsAtom x} → Finset U := fun a ↦
      {(hnonempty a).choose.1, (hnonempty a).choose.2}
    let W : Finset U := Finset.univ.biUnion pick
    let e : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let f : Fin W.card → U := fun i ↦ (e i).val
    have hf_inj : Function.Injective f := fun i j hij ↦ e.injective (Subtype.ext hij)
    let ψ : A → SetRel (Fin W.card) (Fin W.card) := fun a ↦ Prod.map f f ⁻¹' φ a
    -- Step 3: Verify injectivity via a separating atom, feeble closure, and `|W| ≤ 2 * |At(A)|`.
    have hψ_herd : IsHerdMap ψ :=
      { injective := fun a b hab ↦ by
          by_contra hne
          have hne_sym : (a ⊓ bᶜ) ⊔ (b ⊓ aᶜ) ≠ ⊥ := by
            intro h0
            have h1 : a ⊓ bᶜ = ⊥ := le_bot_iff.mp (le_sup_left.trans_eq h0)
            have h2 : b ⊓ aᶜ = ⊥ := le_bot_iff.mp (le_sup_right.trans_eq h0)
            exact hne (le_antisymm (disjoint_compl_right_iff.mp (disjoint_iff.mpr h1))
              (disjoint_compl_right_iff.mp (disjoint_iff.mpr h2)))
          obtain ⟨c, hc, hcle⟩ := (IsAtomic.eq_bot_or_exists_atom_le _).resolve_left hne_sym
          let w := (hnonempty ⟨c, hc⟩).choose
          have hw : w ∈ φ c := (hnonempty ⟨c, hc⟩).choose_spec
          have hw1 : w.1 ∈ W :=
            Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, by simp [pick, w]⟩
          have hw2 : w.2 ∈ W :=
            Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, by simp [pick, w]⟩
          obtain ⟨i, hi⟩ := e.surjective ⟨w.1, hw1⟩
          obtain ⟨j, hj⟩ := e.surjective ⟨w.2, hw2⟩
          have hfi : f i = w.1 := congrArg Subtype.val hi
          have hfj : f j = w.2 := congrArg Subtype.val hj
          have hsep : ∀ {x y : A}, c ≤ x ⊓ yᶜ → ψ x ≠ ψ y := fun {x y} hcx heq ↦ by
            have hix : w ∈ φ x := hherd.le_iff.mpr (hcx.trans inf_le_left) hw
            have hiy : w ∈ φ yᶜ := hherd.le_iff.mpr (hcx.trans inf_le_right) hw
            rw [hherd.map_compl, Set.mem_compl_iff] at hiy
            have hij : (i, j) ∈ ψ x := by simpa [ψ, hfi, hfj] using hix
            rw [heq] at hij
            exact hiy (by simpa [ψ, hfi, hfj] using hij)
          rcases (BooleanAlgebra.isAtom_le_sup_iff hc).mp hcle with hca | hcb
          · exact hsep hca hab
          · exact hsep hcb hab.symm
        map_bot := by ext ⟨i, j⟩; simp [ψ, hherd.map_bot]
        map_top := by ext ⟨i, j⟩; simp [ψ, hherd.map_top]
        map_relId := by
          ext ⟨i, j⟩
          simp only [ψ, Set.mem_preimage, Prod.map_apply, hherd.map_relId, SetRel.mem_id]
          exact hf_inj.eq_iff
        map_sup := fun a b ↦ by ext ⟨i, j⟩; simp [ψ, hherd.map_sup]
        map_inf := fun a b ↦ by ext ⟨i, j⟩; simp [ψ, hherd.map_inf]
        map_compl := fun a ↦ by ext ⟨i, j⟩; simp [ψ, hherd.map_compl]
        map_conv := fun a ↦ by ext ⟨i, j⟩; simp [ψ, hherd.map_conv] }
    have hψ_feeble : IsFeebleRep ψ :=
      isFeebleRep_iff.mpr ⟨hψ_herd, fun a b ⟨i, j⟩ ⟨k, hik, hkj⟩ ↦ hf a b ⟨f k, hik, hkj⟩⟩
    refine ⟨Fin W.card, inferInstance, ψ, hψ_feeble, ?_⟩
    calc Fintype.card (Fin W.card) = W.card := Fintype.card_fin W.card
      _ ≤ ∑ a : {x : A // IsAtom x}, (pick a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : {x : A // IsAtom x}, 2 :=
        Finset.sum_le_sum fun a _ ↦ Finset.card_le_two
      _ = 2 * Nat.card {a : A // IsAtom a} := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- Universe-decoupled characterization of `IsStronglyRepresentable` for countable algebras. -/
theorem isStronglyRepresentable_iff_exists {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A]
    [Countable A] :
    IsStronglyRepresentable A ↔
      ∃ (U : Type v) (φ : A → SetRel U U) (E : SetRel U U), IsStrongRepOn φ E := by
  constructor
  · rw [isStronglyRepresentable_iff]
    rintro ⟨U, φ, E, hφ⟩
    obtain ⟨W, _, ψ, E', hψ⟩ := exists_countable_strongRepOn_of_countable hφ
    exact ⟨ULift.{v} W, _, _, hψ.ulift⟩
  · rintro ⟨U, φ, E, hφ⟩
    exact IsStronglyRepresentable.of_isStrongRepOn hφ

/-- Universe-decoupled characterization of `IsStronglySquareRepresentable` for countable
algebras. -/
theorem isStronglySquareRepresentable_iff_exists {A : Type u} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Countable A] :
    IsStronglySquareRepresentable A ↔
      ∃ (U : Type v) (φ : A → SetRel U U), IsStrongSquareRep φ := by
  constructor
  · rw [isStronglySquareRepresentable_iff]
    rintro ⟨U, φ, hφ⟩
    obtain ⟨W, _, ψ, hψ⟩ := exists_countable_strongSquareRep_of_countable hφ
    exact ⟨ULift.{v} W, _, hψ.ulift⟩
  · rintro ⟨U, φ, hφ⟩
    exact IsStronglySquareRepresentable.of_isStrongSquareRep hφ

/-- Universe-decoupled characterization of `IsQualitativelyRepresentable` for countable algebras.
-/
theorem isQualitativelyRepresentable_iff_exists {A : Type u} [BooleanAlgebra A]
    [NonAssocRelAlg A] [Countable A] :
    IsQualitativelyRepresentable A ↔
      ∃ (U : Type v) (φ : A → SetRel U U), IsQualRep φ := by
  constructor
  · rw [isQualitativelyRepresentable_iff]
    rintro ⟨U, φ, hφ⟩
    obtain ⟨W, _, ψ, hψ⟩ := exists_countable_qualRep_of_countable hφ
    exact ⟨ULift.{v} W, _, hψ.ulift⟩
  · rintro ⟨U, φ, hφ⟩
    exact IsQualitativelyRepresentable.of_isQualRep hφ

/-- Universe-decoupled characterization of `IsFeeblyRepresentable` for countable algebras. -/
theorem isFeeblyRepresentable_iff_exists {A : Type u} [BooleanAlgebra A] [NonAssocRelAlg A]
    [Countable A] :
    IsFeeblyRepresentable A ↔ ∃ (U : Type v) (φ : A → SetRel U U), IsFeebleRep φ := by
  constructor
  · rw [isFeeblyRepresentable_iff]
    rintro ⟨U, φ, hφ⟩
    obtain ⟨W, _, ψ, hψ⟩ := exists_countable_feebleRep_of_countable hφ
    exact ⟨ULift.{v} W, _, hψ.ulift⟩
  · rintro ⟨U, φ, hφ⟩
    exact IsFeeblyRepresentable.of_isFeebleRep hφ

/-- For any countable upstream `PaperLib.RelationAlgebra A`,
`PaperLib.RelationAlgebra.IsRepresentable Set.univ A` agrees with `IsStronglyRepresentable A`. -/
theorem isRepresentable_iff_isStronglyRepresentable {A : Type u}
    [R : PaperLib.RelationAlgebra A] [Countable A] :
    PaperLib.RelationAlgebra.IsRepresentable (Set.univ : PaperLib.RelationAlgebra.Signature) A ↔
      @IsStronglyRepresentable A R.toBooleanAlgebra
        (NonAssocRelAlg.ofRelationAlgebra R) := by
  refine ⟨isStronglyRepresentable_of_isRepresentable, fun h ↦ ?_⟩
  let : BooleanAlgebra A := R.toBooleanAlgebra
  let : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  obtain ⟨W, φ, E, hφ⟩ :=
    (isStronglyRepresentable_iff_exists.{u, 0}).mp h
  let s : Setoid W := ⟨fun x y ↦ (x, y) ∈ E, hφ.equiv⟩
  exact ⟨W, s, ⟨IsStrongRepOn.toProperRepresentation (R := R) (s := s) hφ⟩⟩

/-- For any countable upstream `PaperLib.RelationAlgebra A`,
`PaperLib.RelationAlgebra.IsSquareRepresentable Set.univ A` agrees with
`IsStronglySquareRepresentable A`. -/
theorem isSquareRepresentable_iff_isStronglySquareRepresentable {A : Type u}
    [R : PaperLib.RelationAlgebra A] [Countable A] :
    PaperLib.RelationAlgebra.IsSquareRepresentable
        (Set.univ : PaperLib.RelationAlgebra.Signature) A ↔
      @IsStronglySquareRepresentable A R.toBooleanAlgebra
        (NonAssocRelAlg.ofRelationAlgebra R) := by
  refine ⟨isStronglySquareRepresentable_of_isSquareRepresentable, fun h ↦ ?_⟩
  let : BooleanAlgebra A := R.toBooleanAlgebra
  let : NonAssocRelAlg A := NonAssocRelAlg.ofRelationAlgebra R
  obtain ⟨W, φ, hφ⟩ :=
    (isStronglySquareRepresentable_iff_exists.{u, 0}).mp h
  exact ⟨W, ⟨IsStrongSquareRep.toSquareProperRepresentation (R := R) hφ⟩⟩

end DownwardSkolem

end RelationAlgebra
