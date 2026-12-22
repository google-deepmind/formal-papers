module

public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.ModelTheory.Term.Substitution

import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.ModelTheory.Encoding
import Mathlib.Tactic.FinCases

/-!
# Semantic Equational Consequence, Subvariety Lattices, and Term Equivalence

This module develops semantic equational consequence `SemEqConsequence` over classes of bundled
first-order structures, the complete lattice `Subvariety K` of equational subvarieties of a class
`K`, finitary `TermEquivalence` between structure classes across possibly distinct languages, the
induced order isomorphism `TermEquivalence.subvarietyOrderIso` between subvariety posets of
term-equivalent equational varieties, the continuum upper bound `card_subvariety_le_continuum` over
countable algebraic signatures, and genuine ring-theoretic witnesses including the opposite-ring
term equivalence on `ringClass`.

## Main declarations

- `FirstOrder.Language.SemEqConsequence`, `FirstOrder.Language.SemEqConsequence.refl`,
  `FirstOrder.Language.SemEqConsequence.mono`, `FirstOrder.Language.SemEqConsequence.cut`,
  `FirstOrder.Language.SemEqConsequence.anti_class`, `FirstOrder.Language.SemEqConsequence.subst`,
  `FirstOrder.Language.semEqConsequence_empty_iff`,
  `FirstOrder.Language.semEqConsequence_classS_iff`: semantic equational consequence `Δ ⊨_K e` and
  its structural closure and `classS`-invariance properties.
- `FirstOrder.Language.modelsFinEquations_iUnion`,
  `FirstOrder.Language.isEquationalVariety_iInter`,
  `FirstOrder.Language.IsEquationalVariety.inter`,
  `FirstOrder.Language.isEquationalVariety_sInter`: closure of equational varieties under indexed,
  binary, and arbitrary intersections.
- `FirstOrder.Language.Subvariety`, `FirstOrder.Language.Subvariety.instPartialOrder`,
  `FirstOrder.Language.Subvariety.completeLattice`,
  `FirstOrder.Language.card_subvariety_le_continuum`: subvariety poset and complete lattice
  structure on `Subvariety K`, together with the `2 ^ ℵ₀` cardinality upper bound over countable
  function signatures.
- `FirstOrder.Language.TermEquivalence`, `FirstOrder.Language.TermEquivalence.ofSubstFunc`,
  `FirstOrder.Language.TermEquivalence.refl`, `FirstOrder.Language.TermEquivalence.symm`,
  `FirstOrder.Language.TermEquivalence.trans`, `FirstOrder.Language.TermEquivalence.toBundled`,
  `FirstOrder.Language.TermEquivalence.invBundled`,
  `FirstOrder.Language.TermEquivalence.satisfiesEquation_toTerm_iff`,
  `FirstOrder.Language.TermEquivalence.mapClass`,
  `FirstOrder.Language.TermEquivalence.isEquationalVariety_mapClass`,
  `FirstOrder.Language.TermEquivalence.subvarietyOrderIso`,
  `FirstOrder.Language.TermEquivalence.lift_card_subvariety_eq`,
  `FirstOrder.Language.TermEquivalence.card_subvariety_eq`: term equivalence of structure classes
  and isomorphism of subvariety lattices.
- `FirstOrder.Language.commRingSubvariety`, `FirstOrder.Language.instNontrivialSubvarietyRingClass`,
  `FirstOrder.Language.oppRingTermEquivalence`,
  `FirstOrder.Language.oppRingTermEquivalence_fixes_commRingSubvariety`: non-vacuity and opposite
  multiplication term-equivalence witnesses on `ringClass`.

## References

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics 78, Springer, 1981.
- W. J. Blok and D. Pigozzi, *Algebraizable Logics*, Memoirs of the American Mathematical Society
  396, 1989.
- J. M. Font, *Abstract Algebraic Logic: An Introductory Textbook*, Studies in Logic 60, College
  Publications, 2016.
* Juan M. Cornejo, Michael Kinyon, Hanamantagouda P. Sankappanavar, *Regular Double
  $p$-Algebras: A converse to a Katriňák's Theorem, and Applications*, arXiv:2210.10387 (2022)
  (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃ w

open FirstOrder CategoryTheory

namespace FirstOrder.Language

/-! ### Semantic Equational Consequence -/

section EquationalConsequence

variable {L : Language.{u, v}}

/-- The *semantic equational consequence relation* `Δ ⊨_K e` determined by a class `K` of bundled
`L`-structures: for every `A ∈ K` and assignment `v : ℕ → A`, if `p.1.realize v = p.2.realize v`
for all `p ∈ Δ`, then `e.1.realize v = e.2.realize v`. -/
def SemEqConsequence (K : Set (Bundled.{w} L.Structure))
    (Δ : Set (L.Term ℕ × L.Term ℕ)) (e : L.Term ℕ × L.Term ℕ) : Prop :=
  ∀ A ∈ K, ∀ v : ℕ → A, (∀ p ∈ Δ, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v

/-- Definitional equality for `SemEqConsequence`. -/
theorem semEqConsequence_def (K : Set (Bundled.{w} L.Structure))
    (Δ : Set (L.Term ℕ × L.Term ℕ)) (e : L.Term ℕ × L.Term ℕ) : SemEqConsequence K Δ e =
    (∀ A ∈ K, ∀ v : ℕ → A, (∀ p ∈ Δ, p.1.realize v = p.2.realize v) →
      e.1.realize v = e.2.realize v) := by rfl

/-- Characterization of `SemEqConsequence K Δ e` by pointwise term realization across `A ∈ K`. -/
@[simp, grind =] theorem semEqConsequence_iff {K : Set (Bundled.{w} L.Structure)}
    {Δ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    SemEqConsequence K Δ e ↔ ∀ A ∈ K, ∀ v : ℕ → A,
      (∀ p ∈ Δ, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v := by rfl

/-- Reflexivity of semantic equational consequence. -/
theorem SemEqConsequence.refl {K : Set (Bundled.{w} L.Structure)}
    {Δ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} (h : e ∈ Δ) :
    SemEqConsequence K Δ e := fun _ _ _ hv ↦ hv e h

/-- Monotonicity of semantic equational consequence in the premise set `Δ`. -/
theorem SemEqConsequence.mono {K : Set (Bundled.{w} L.Structure)}
    {Δ₁ Δ₂ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (hΔ : Δ₁ ⊆ Δ₂) (h : SemEqConsequence K Δ₁ e) : SemEqConsequence K Δ₂ e :=
  fun A hA v hv ↦ h A hA v fun p hp ↦ hv p (hΔ hp)

/-- Cut (transitivity) of semantic equational consequence. -/
theorem SemEqConsequence.cut {K : Set (Bundled.{w} L.Structure)}
    {Δ₁ Δ₂ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (h₁ : SemEqConsequence K Δ₁ e) (h₂ : ∀ p ∈ Δ₁, SemEqConsequence K Δ₂ p) :
    SemEqConsequence K Δ₂ e := fun A hA v hv ↦ h₁ A hA v fun p hp ↦ h₂ p hp A hA v hv

/-- Antitonicity of semantic equational consequence in the class `K`. -/
theorem SemEqConsequence.anti_class {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    {Δ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (hK : K₁ ⊆ K₂) (h : SemEqConsequence K₂ Δ e) : SemEqConsequence K₁ Δ e :=
  fun A hA ↦ h A (hK hA)

/-- Substitution invariance of semantic equational consequence under `σ : ℕ → L.Term ℕ`. -/
theorem SemEqConsequence.subst {K : Set (Bundled.{w} L.Structure)}
    {Δ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (σ : ℕ → L.Term ℕ) (h : SemEqConsequence K Δ e) :
    SemEqConsequence K ((fun p ↦ (p.1.subst σ, p.2.subst σ)) '' Δ)
      (e.1.subst σ, e.2.subst σ) := by
  intro A hA v hv; simp only [Term.realize_subst]
  exact h A hA (fun n ↦ (σ n).realize v) fun p hp ↦ by
    simpa only [Term.realize_subst] using hv (p.1.subst σ, p.2.subst σ) ⟨p, hp, rfl⟩

/-- Semantic equational consequence from the empty premise set coincides with universal equational
satisfaction `SatisfiesEquation A e.1 e.2` across `A ∈ K`. -/
theorem semEqConsequence_empty_iff {K : Set (Bundled.{w} L.Structure)}
    {e : L.Term ℕ × L.Term ℕ} :
    SemEqConsequence K ∅ e ↔ ∀ A ∈ K, SatisfiesEquation A e.1 e.2 := by
  simp only [semEqConsequence_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true,
    forall_const, satisfiesEquation_iff]

/-- Passing from `K` to its substructure closure `classS K` preserves semantic equational
consequence identically. -/
theorem semEqConsequence_classS_iff {K : Set (Bundled.{w} L.Structure)}
    {Δ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    SemEqConsequence (classS K) Δ e ↔ SemEqConsequence K Δ e := by
  refine ⟨SemEqConsequence.anti_class (subset_classS K), fun h B hB v hv ↦ ?_⟩
  rcases mem_classS_iff.mp hB with ⟨A, hA, ⟨emb⟩⟩; refine emb.injective ?_
  rw [← HomClass.realize_term emb, ← HomClass.realize_term emb]
  exact h A hA (emb ∘ v) fun p hp ↦ by
    rw [HomClass.realize_term emb, HomClass.realize_term emb, hv p hp]

end EquationalConsequence

/-! ### Intersections of Equational Varieties and the Subvariety Complete Lattice -/

section Subvarieties

variable {L : Language.{u, v}}

/-- The model class of an indexed union of finitary equation sets is the intersection of their
model classes. -/
@[simp] theorem modelsFinEquations_iUnion {ι : Sort*} (E : ι → Set L.FinEquation) :
    modelsFinEquations.{u, v, w} (⋃ i, E i) = ⋂ i, modelsFinEquations.{u, v, w} (E i) := by
  ext B
  simp only [mem_modelsFinEquations_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i e he ↦ h e i he, fun h e i he ↦ h i e he⟩

/-- Any indexed intersection of equational varieties is an equational variety, axiomatized by the
union of their finitary equational theories. -/
theorem isEquationalVariety_iInter {ι : Sort*} {V : ι → Set (Bundled.{w} L.Structure)}
    (hV : ∀ i, IsEquationalVariety (V i)) : IsEquationalVariety (⋂ i, V i) := by
  refine ⟨⋃ i, finEquationalTheory (V i), ?_⟩
  rw [modelsFinEquations_iUnion]
  exact Set.iInter_congr fun i ↦
    isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp (hV i)

/-- The intersection of two equational varieties is an equational variety. -/
theorem IsEquationalVariety.inter {V₁ V₂ : Set (Bundled.{w} L.Structure)}
    (h₁ : IsEquationalVariety V₁) (h₂ : IsEquationalVariety V₂) :
    IsEquationalVariety (V₁ ∩ V₂) := by
  rw [Set.inter_eq_iInter]
  exact isEquationalVariety_iInter fun b ↦ by cases b <;> assumption

/-- Any set-indexed intersection of equational varieties is an equational variety. -/
theorem isEquationalVariety_sInter {𝒮 : Set (Set (Bundled.{w} L.Structure))}
    (h𝒮 : ∀ V ∈ 𝒮, IsEquationalVariety V) : IsEquationalVariety (⋂₀ 𝒮) := by
  rw [Set.sInter_eq_biInter]
  exact isEquationalVariety_iInter fun V ↦ isEquationalVariety_iInter fun hV ↦ h𝒮 V hV

/-- The poset `L_V(K)` of equational subvarieties of `K`, ordered by class inclusion `⊆`. -/
@[expose]
def Subvariety (K : Set (Bundled.{w} L.Structure)) : Type (max (w + 1) u v) :=
  {V : Set (Bundled.{w} L.Structure) // IsEquationalVariety V ∧ V ⊆ K}

namespace Subvariety

/-- Two subvarieties of `K` are equal iff their underlying classes coincide. -/
@[ext] theorem ext {K : Set (Bundled.{w} L.Structure)} {V₁ V₂ : Subvariety K} (h : V₁.val =
    V₂.val) :
    V₁ = V₂ := Subtype.ext h

/-- Partial order on `Subvariety K` given by class inclusion `V₁.1 ⊆ V₂.1`. -/
instance instPartialOrder (K : Set (Bundled.{w} L.Structure)) : PartialOrder (Subvariety K) where
  le V₁ V₂ := V₁.val ⊆ V₂.val
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)

/-- Definitional characterization of `≤` on `Subvariety K`. -/
theorem le_def {K : Set (Bundled.{w} L.Structure)} {V₁ V₂ : Subvariety K} :
    V₁ ≤ V₂ ↔ V₁.val ⊆ V₂.val := by rfl

/-- `V₁ ≤ V₂` in `Subvariety K` iff `V₁.1 ⊆ V₂.1`. -/
@[simp, grind =] theorem le_iff_subset {K : Set (Bundled.{w} L.Structure)} {V₁ V₂ : Subvariety K} :
    V₁ ≤ V₂ ↔ V₁.val ⊆ V₂.val := by rfl

/-- Strict inclusion `V₁ < V₂` in `Subvariety K` iff `V₁.1 ⊂ V₂.1`. -/
theorem lt_iff_ssubset {K : Set (Bundled.{w} L.Structure)} {V₁ V₂ : Subvariety K} :
    V₁ < V₂ ↔ V₁.val ⊂ V₂.val := by rfl

/-- Complete lattice structure on `Subvariety K` when `K` is an equational variety, with greatest
element `K`, least element `modelsFinEquations Set.univ`, binary meet given by class intersection,
and arbitrary infima `sInf 𝒮` given by `K ∩ ⋂ V ∈ 𝒮, V.1`. -/
@[instance_reducible]
def completeLattice {K : Set (Bundled.{w} L.Structure)} (hK : IsEquationalVariety K) :
    CompleteLattice (Subvariety K) :=
  let _ : InfSet (Subvariety K) :=
    ⟨fun 𝒮 ↦ ⟨K ∩ ⋂ V ∈ 𝒮, V.val,
      hK.inter (isEquationalVariety_iInter fun V ↦ isEquationalVariety_iInter fun _ ↦ V.property.1),
      Set.inter_subset_left⟩⟩
  { completeLatticeOfInf (Subvariety K) fun 𝒮 ↦
      ⟨fun V hV _ hx ↦ (Set.mem_iInter₂.mp hx.2) V hV,
       fun W hW _ hx ↦ ⟨W.property.2 hx, Set.mem_iInter₂.mpr fun V hV ↦ hW hV hx⟩⟩ with
    top := ⟨K, hK, Set.Subset.rfl⟩
    le_top := fun V ↦ V.property.2
    bot := ⟨modelsFinEquations Set.univ, isEquationalVariety_modelsFinEquations Set.univ, by
      obtain ⟨E, rfl⟩ := isEquationalVariety_iff.mp hK
      exact modelsFinEquations_anti (Set.subset_univ E)⟩
    bot_le := fun V ↦ by
      obtain ⟨E, hE⟩ := isEquationalVariety_iff.mp V.property.1
      change modelsFinEquations Set.univ ⊆ V.val
      rw [hE]
      exact modelsFinEquations_anti (Set.subset_univ E)
    inf := fun V₁ V₂ ↦ ⟨V₁.val ∩ V₂.val, V₁.property.1.inter V₂.property.1,
        Set.inter_subset_left.trans V₁.property.2⟩
    inf_le_left := fun _ _ ↦ Set.inter_subset_left
    inf_le_right := fun _ _ ↦ Set.inter_subset_right
    le_inf := fun _ _ _ ↦ Set.subset_inter }

/-- Underlying class of the top element of `Subvariety.completeLattice hK`. -/
@[simp] theorem completeLattice_top_coe {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationalVariety K) :
    (@Top.top (Subvariety K) (completeLattice hK).toTop).val = K := by rfl

/-- Underlying class of the bottom element of `Subvariety.completeLattice hK`. -/
@[simp] theorem completeLattice_bot_coe {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationalVariety K) :
    (@Bot.bot (Subvariety K) (completeLattice hK).toBot).val = modelsFinEquations Set.univ := by rfl

/-- Underlying class of binary meets in `Subvariety.completeLattice hK`. -/
@[simp] theorem completeLattice_inf_coe {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationalVariety K) (V₁ V₂ : Subvariety K) :
    (@SemilatticeInf.inf (Subvariety K) (completeLattice hK).toSemilatticeInf V₁ V₂).val =
      V₁.val ∩ V₂.val := by rfl

/-- Underlying class of arbitrary infima in `Subvariety.completeLattice hK`. -/
@[simp] theorem completeLattice_sInf_coe {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationalVariety K) (𝒮 : Set (Subvariety K)) :
    (@sInf (Subvariety K) (completeLattice hK).toInfSet 𝒮).val = K ∩ ⋂ V ∈ 𝒮, V.val := by rfl

end Subvariety

/-- Over any first-order language `L : Language.{0, 0}` with countably many function symbols, the
type `Subvariety K` of equational subvarieties of any class `K` has cardinality at most
`Cardinal.continuum` (`2 ^ ℵ₀`). -/
theorem card_subvariety_le_continuum {L : Language.{0, 0}} [Countable (Σ n, L.Functions n)]
    (K : Set (Bundled.{0} L.Structure)) :
    Cardinal.mk (Subvariety K) ≤ Cardinal.continuum := by
  have hInj : Function.Injective
      (fun V : Subvariety K ↦ ULift.up.{1} (finEquationalTheory V.val)) := fun V₁ V₂ hEq ↦ by
    apply Subvariety.ext
    have hTh : finEquationalTheory V₁.val = finEquationalTheory V₂.val := ULift.up.inj hEq
    rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp V₁.property.1,
      isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp V₂.property.1, hTh]
  have hBound0 : Cardinal.mk (Set L.FinEquation) ≤ Cardinal.continuum := by
    calc Cardinal.mk (Set L.FinEquation)
      _ = 2 ^ Cardinal.mk L.FinEquation := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  calc Cardinal.mk (Subvariety K)
    _ ≤ Cardinal.mk (ULift.{1} (Set L.FinEquation)) := Cardinal.mk_le_of_injective hInj
    _ = Cardinal.lift.{1, 0} (Cardinal.mk (Set L.FinEquation)) := Cardinal.mk_uLift _
    _ ≤ Cardinal.lift.{1, 0} Cardinal.continuum := Cardinal.lift_le.mpr hBound0
    _ = Cardinal.continuum := Cardinal.lift_continuum

end Subvarieties

/-! ### Term Equivalence and Isomorphism of Subvariety Lattices -/

section TermEquivalence

/-- A *term equivalence* between classes `K₁` of `L₁`-structures and `K₂` of `L₂`-structures in
universe `w`, given by mutual finitary term translations and mutual structure conversions on the
same underlying carrier `α : Type w` compatible with term realization. -/
structure TermEquivalence {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (K₁ : Set (Bundled.{w} L₁.Structure)) (K₂ : Set (Bundled.{w} L₂.Structure)) where
  /-- Forward translation of finitary `L₁`-terms into `L₂`-terms. -/
  toTerm : ∀ {n : ℕ}, L₁.Term (Fin n) → L₂.Term (Fin n)
  /-- Inverse translation of finitary `L₂`-terms into `L₁`-terms. -/
  invTerm : ∀ {n : ℕ}, L₂.Term (Fin n) → L₁.Term (Fin n)
  /-- Induced `L₂`-structure on the same carrier `α` for any `(α, s) ∈ K₁`. -/
  toStruct : ∀ {α : Type w} [L₁.Structure α], Bundled.of (c := L₁.Structure) α ∈ K₁ → L₂.Structure α
  /-- Membership of the converted `L₂`-structure in `K₂`. -/
  toStruct_mem : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
    @Bundled.of L₂.Structure α (toStruct h) ∈ K₂
  /-- Induced `L₁`-structure on the same carrier `α` for any `(α, s) ∈ K₂`. -/
  invStruct :
    ∀ {α : Type w} [L₂.Structure α], Bundled.of (c := L₂.Structure) α ∈ K₂ → L₁.Structure α
  /-- Membership of the converted `L₁`-structure in `K₁`. -/
  invStruct_mem : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
    @Bundled.of L₁.Structure α (invStruct h) ∈ K₁
  /-- Round-trip identity `invStruct ∘ toStruct = id` on `L₁`-structures in `K₁`. -/
  left_inv : ∀ {α : Type w} [s : L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
    @invStruct α (toStruct h) (toStruct_mem h) = s
  /-- Round-trip identity `toStruct ∘ invStruct = id` on `L₂`-structures in `K₂`. -/
  right_inv : ∀ {α : Type w} [s : L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
    @toStruct α (invStruct h) (invStruct_mem h) = s
  /-- Realizing `toTerm t` in `toStruct h` agrees with realizing `t` in the original structure. -/
  realize_toTerm : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁)
    {n : ℕ} (t : L₁.Term (Fin n)) (v : Fin n → α),
    @Term.realize L₂ α (toStruct h) (Fin n) v (toTerm t) = t.realize v
  /-- Realizing `invTerm t` in `invStruct h` agrees with realizing `t` in the original structure. -/
  realize_invTerm : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂)
    {n : ℕ} (t : L₂.Term (Fin n)) (v : Fin n → α),
    @Term.realize L₁ α (invStruct h) (Fin n) v (invTerm t) = t.realize v

namespace TermEquivalence

/-- Construct a `TermEquivalence` from interpretations `op₁` and `op₂` of fundamental function
symbols via `Term.substFunc` and `Term.realize_substFunc`. -/
def ofSubstFunc {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (op₁ : ∀ {k : ℕ}, L₁.Functions k → L₂.Term (Fin k))
    (op₂ : ∀ {k : ℕ}, L₂.Functions k → L₁.Term (Fin k))
    (toStruct : ∀ {α : Type w} [L₁.Structure α],
      Bundled.of (c := L₁.Structure) α ∈ K₁ → L₂.Structure α)
    (toStruct_mem : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
      @Bundled.of L₂.Structure α (toStruct h) ∈ K₂)
    (invStruct : ∀ {α : Type w} [L₂.Structure α],
      Bundled.of (c := L₂.Structure) α ∈ K₂ → L₁.Structure α)
    (invStruct_mem : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
      @Bundled.of L₁.Structure α (invStruct h) ∈ K₁)
    (left_inv : ∀ {α : Type w} [s : L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
      @invStruct α (toStruct h) (toStruct_mem h) = s)
    (right_inv : ∀ {α : Type w} [s : L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
      @toStruct α (invStruct h) (invStruct_mem h) = s)
    (hop₁ : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁) {k : ℕ}
      (f : L₁.Functions k) (x : Fin k → α),
      Structure.funMap f x = @Term.realize L₂ α (toStruct h) (Fin k) x (op₁ f))
    (hop₂ : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂) {k : ℕ}
      (f : L₂.Functions k) (x : Fin k → α),
      Structure.funMap f x = @Term.realize L₁ α (invStruct h) (Fin k) x (op₂ f)) :
    TermEquivalence K₁ K₂ :=
  ⟨fun t ↦ t.substFunc op₁, fun t ↦ t.substFunc op₂, toStruct, toStruct_mem, invStruct,
    invStruct_mem, left_inv, right_inv,
    fun {α} _ h {_} t v ↦
      @Term.realize_substFunc L₁ L₂ α _ _ (toStruct h) op₁ (fun g y ↦ hop₁ h g y) v t,
    fun {α} _ h {_} t v ↦
      @Term.realize_substFunc L₂ L₁ α _ _ (invStruct h) op₂ (fun g y ↦ hop₂ h g y) v t⟩

/-- Forward term translation of `ofSubstFunc` computes `Term.substFunc op₁`. -/
@[simp] theorem ofSubstFunc_toTerm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (op₁ : ∀ {k : ℕ}, L₁.Functions k → L₂.Term (Fin k))
    (op₂ : ∀ {k : ℕ}, L₂.Functions k → L₁.Term (Fin k))
    (toStruct : ∀ {α : Type w} [L₁.Structure α],
      Bundled.of (c := L₁.Structure) α ∈ K₁ → L₂.Structure α)
    (toStruct_mem : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
      @Bundled.of L₂.Structure α (toStruct h) ∈ K₂)
    (invStruct : ∀ {α : Type w} [L₂.Structure α],
      Bundled.of (c := L₂.Structure) α ∈ K₂ → L₁.Structure α)
    (invStruct_mem : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
      @Bundled.of L₁.Structure α (invStruct h) ∈ K₁)
    (left_inv : ∀ {α : Type w} [s : L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
      @invStruct α (toStruct h) (toStruct_mem h) = s)
    (right_inv : ∀ {α : Type w} [s : L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
      @toStruct α (invStruct h) (invStruct_mem h) = s)
    (hop₁ : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁) {k : ℕ}
      (f : L₁.Functions k) (x : Fin k → α),
      Structure.funMap f x = @Term.realize L₂ α (toStruct h) (Fin k) x (op₁ f))
    (hop₂ : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂) {k : ℕ}
      (f : L₂.Functions k) (x : Fin k → α),
      Structure.funMap f x = @Term.realize L₁ α (invStruct h) (Fin k) x (op₂ f))
    {n : ℕ} (t : L₁.Term (Fin n)) :
    (ofSubstFunc op₁ op₂ toStruct toStruct_mem invStruct invStruct_mem left_inv right_inv
      hop₁ hop₂).toTerm t = t.substFunc op₁ := by rfl

/-- Inverse term translation of `ofSubstFunc` computes `Term.substFunc op₂`. -/
@[simp] theorem ofSubstFunc_invTerm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (op₁ : ∀ {k : ℕ}, L₁.Functions k → L₂.Term (Fin k))
    (op₂ : ∀ {k : ℕ}, L₂.Functions k → L₁.Term (Fin k))
    (toStruct : ∀ {α : Type w} [L₁.Structure α],
      Bundled.of (c := L₁.Structure) α ∈ K₁ → L₂.Structure α)
    (toStruct_mem : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
      @Bundled.of L₂.Structure α (toStruct h) ∈ K₂)
    (invStruct : ∀ {α : Type w} [L₂.Structure α],
      Bundled.of (c := L₂.Structure) α ∈ K₂ → L₁.Structure α)
    (invStruct_mem : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
      @Bundled.of L₁.Structure α (invStruct h) ∈ K₁)
    (left_inv : ∀ {α : Type w} [s : L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁),
      @invStruct α (toStruct h) (toStruct_mem h) = s)
    (right_inv : ∀ {α : Type w} [s : L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂),
      @toStruct α (invStruct h) (invStruct_mem h) = s)
    (hop₁ : ∀ {α : Type w} [L₁.Structure α] (h : Bundled.of (c := L₁.Structure) α ∈ K₁) {k : ℕ}
      (f : L₁.Functions k) (x : Fin k → α),
      Structure.funMap f x = @Term.realize L₂ α (toStruct h) (Fin k) x (op₁ f))
    (hop₂ : ∀ {α : Type w} [L₂.Structure α] (h : Bundled.of (c := L₂.Structure) α ∈ K₂) {k : ℕ}
      (f : L₂.Functions k) (x : Fin k → α),
      Structure.funMap f x = @Term.realize L₁ α (invStruct h) (Fin k) x (op₂ f))
    {n : ℕ} (t : L₂.Term (Fin n)) :
    (ofSubstFunc op₁ op₂ toStruct toStruct_mem invStruct invStruct_mem left_inv right_inv
      hop₁ hop₂).invTerm t = t.substFunc op₂ := by rfl

/-- Identity term equivalence on any class `K`. -/
def refl {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : TermEquivalence K K :=
  ⟨fun t ↦ t, fun t ↦ t, fun {_} s _ ↦ s, fun h ↦ h, fun {_} s _ ↦ s, fun h ↦ h,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Forward term translation of `TermEquivalence.refl K` is the identity. -/
@[simp] theorem refl_toTerm {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    {n : ℕ} (t : L.Term (Fin n)) : (refl K).toTerm t = t := by rfl

/-- Inverse term translation of `TermEquivalence.refl K` is the identity. -/
@[simp] theorem refl_invTerm {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    {n : ℕ} (t : L.Term (Fin n)) : (refl K).invTerm t = t := by rfl

/-- Symmetry of term equivalence. -/
def symm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (T : TermEquivalence K₁ K₂) : TermEquivalence K₂ K₁ :=
  ⟨T.invTerm, T.toTerm, T.invStruct, T.invStruct_mem, T.toStruct, T.toStruct_mem,
    T.right_inv, T.left_inv, T.realize_invTerm, T.realize_toTerm⟩

/-- Forward term translation of `T.symm` is `T.invTerm`. -/
@[simp] theorem symm_toTerm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (T : TermEquivalence K₁ K₂) {n : ℕ} (t : L₂.Term (Fin n)) :
    T.symm.toTerm t = T.invTerm t := by rfl

/-- Inverse term translation of `T.symm` is `T.toTerm`. -/
@[simp] theorem symm_invTerm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (T : TermEquivalence K₁ K₂) {n : ℕ} (t : L₁.Term (Fin n)) :
    T.symm.invTerm t = T.toTerm t := by rfl

/-- `TermEquivalence.symm` is an involution. -/
@[simp] theorem symm_symm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (T : TermEquivalence K₁ K₂) : T.symm.symm = T := by rfl

/-- Transitivity (composition) of term equivalences. -/
def trans {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    {K₃ : Set (Bundled.{w} L₃.Structure)}
    (T₁₂ : TermEquivalence K₁ K₂) (T₂₃ : TermEquivalence K₂ K₃) : TermEquivalence K₁ K₃ where
  toTerm t := T₂₃.toTerm (T₁₂.toTerm t)
  invTerm t := T₁₂.invTerm (T₂₃.invTerm t)
  toStruct h := @T₂₃.toStruct _ (T₁₂.toStruct h) (T₁₂.toStruct_mem h)
  toStruct_mem h := @T₂₃.toStruct_mem _ (T₁₂.toStruct h) (T₁₂.toStruct_mem h)
  invStruct h := @T₁₂.invStruct _ (T₂₃.invStruct h) (T₂₃.invStruct_mem h)
  invStruct_mem h := @T₁₂.invStruct_mem _ (T₂₃.invStruct h) (T₂₃.invStruct_mem h)
  left_inv {α} s h := by
    have haux : ∀ (s₂ : L₂.Structure α) (hm₂ : @Bundled.of L₂.Structure α s₂ ∈ K₂),
        s₂ = @T₁₂.toStruct α s h → @T₁₂.invStruct α s₂ hm₂ = s := by
      rintro _ _ rfl; exact @T₁₂.left_inv α s h
    exact haux _ _ (@T₂₃.left_inv α (T₁₂.toStruct h) (T₁₂.toStruct_mem h))
  right_inv {α} s h := by
    have haux : ∀ (s₂ : L₂.Structure α) (hm₂ : @Bundled.of L₂.Structure α s₂ ∈ K₂),
        s₂ = @T₂₃.invStruct α s h → @T₂₃.toStruct α s₂ hm₂ = s := by
      rintro _ _ rfl; exact @T₂₃.right_inv α s h
    exact haux _ _ (@T₁₂.right_inv α (T₂₃.invStruct h) (T₂₃.invStruct_mem h))
  realize_toTerm {α} _ h {_} t v :=
    (@T₂₃.realize_toTerm α (T₁₂.toStruct h) (T₁₂.toStruct_mem h) _ (T₁₂.toTerm t) v).trans
      (T₁₂.realize_toTerm h t v)
  realize_invTerm {α} _ h {_} t v :=
    (@T₁₂.realize_invTerm α (T₂₃.invStruct h) (T₂₃.invStruct_mem h) _ (T₂₃.invTerm t) v).trans
      (T₂₃.realize_invTerm h t v)

/-- Forward term translation of `T₁₂.trans T₂₃`. -/
@[simp] theorem trans_toTerm
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    {K₃ : Set (Bundled.{w} L₃.Structure)}
    (T₁₂ : TermEquivalence K₁ K₂) (T₂₃ : TermEquivalence K₂ K₃) {n : ℕ} (t : L₁.Term (Fin n)) :
    (T₁₂.trans T₂₃).toTerm t = T₂₃.toTerm (T₁₂.toTerm t) := by rfl

/-- Inverse term translation of `T₁₂.trans T₂₃`. -/
@[simp] theorem trans_invTerm
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    {K₃ : Set (Bundled.{w} L₃.Structure)}
    (T₁₂ : TermEquivalence K₁ K₂) (T₂₃ : TermEquivalence K₂ K₃) {n : ℕ} (t : L₃.Term (Fin n)) :
    (T₁₂.trans T₂₃).invTerm t = T₁₂.invTerm (T₂₃.invTerm t) := by rfl

section BundledAction

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
  {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}

/-- Forward action of `TermEquivalence` on bundled structures in `K₁`. -/
def toBundled (T : TermEquivalence K₁ K₂) (A : Bundled.{w} L₁.Structure) (hA : A ∈ K₁) :
    Bundled.{w} L₂.Structure := @Bundled.of L₂.Structure A.α (@T.toStruct A.α A.str hA)

/-- Definitional equality for `TermEquivalence.toBundled`. -/
theorem toBundled_def (T : TermEquivalence K₁ K₂) (A : Bundled.{w} L₁.Structure) (hA : A ∈ K₁) :
    T.toBundled A hA = @Bundled.of L₂.Structure A.α (@T.toStruct A.α A.str hA) := by rfl

/-- `T.toBundled A hA` belongs to `K₂`. -/
theorem toBundled_mem (T : TermEquivalence K₁ K₂) {A : Bundled.{w} L₁.Structure} (hA : A ∈ K₁) :
    T.toBundled A hA ∈ K₂ := @T.toStruct_mem A.α A.str hA

/-- Inverse action of `TermEquivalence` on bundled structures in `K₂`. -/
def invBundled (T : TermEquivalence K₁ K₂) (B : Bundled.{w} L₂.Structure) (hB : B ∈ K₂) :
    Bundled.{w} L₁.Structure := @Bundled.of L₁.Structure B.α (@T.invStruct B.α B.str hB)

/-- Definitional equality for `TermEquivalence.invBundled`. -/
theorem invBundled_def (T : TermEquivalence K₁ K₂) (B : Bundled.{w} L₂.Structure) (hB : B ∈ K₂) :
    T.invBundled B hB = @Bundled.of L₁.Structure B.α (@T.invStruct B.α B.str hB) := by rfl

/-- `T.invBundled B hB` belongs to `K₁`. -/
theorem invBundled_mem (T : TermEquivalence K₁ K₂) {B : Bundled.{w} L₂.Structure} (hB : B ∈ K₂) :
    T.invBundled B hB ∈ K₁ := @T.invStruct_mem B.α B.str hB

/-- `T.symm.toBundled` coincides with `T.invBundled`. -/
@[simp] theorem symm_toBundled (T : TermEquivalence K₁ K₂) (B : Bundled.{w} L₂.Structure)
    (hB : B ∈ K₂) : T.symm.toBundled B hB = T.invBundled B hB := by rfl

/-- `T.symm.invBundled` coincides with `T.toBundled`. -/
@[simp] theorem symm_invBundled (T : TermEquivalence K₁ K₂) (A : Bundled.{w} L₁.Structure)
    (hA : A ∈ K₁) : T.symm.invBundled A hA = T.toBundled A hA := by rfl

/-- Round-trip identity `T.invBundled (T.toBundled A hA) = A` on `K₁`. -/
@[simp] theorem invBundled_toBundled (T : TermEquivalence K₁ K₂) (A : Bundled.{w} L₁.Structure)
    (hA : A ∈ K₁) (hB : T.toBundled A hA ∈ K₂ := T.toBundled_mem hA) :
    T.invBundled (T.toBundled A hA) hB = A := by
  cases A with | mk α str => exact congrArg (@Bundled.mk L₁.Structure α) (@T.left_inv α str hA)

/-- Round-trip identity `T.toBundled (T.invBundled B hB) = B` on `K₂`. -/
@[simp] theorem toBundled_invBundled (T : TermEquivalence K₁ K₂) (B : Bundled.{w} L₂.Structure)
    (hB : B ∈ K₂) (hA : T.invBundled B hB ∈ K₁ := T.invBundled_mem hB) :
    T.toBundled (T.invBundled B hB) hA = B := by
  cases B with | mk α str => exact congrArg (@Bundled.mk L₂.Structure α) (@T.right_inv α str hB)

/-- Equational satisfaction of `T.toTerm t₁ ≈ T.toTerm t₂` in `B ∈ K₂` agrees with equational
satisfaction of `t₁ ≈ t₂` in `T.invBundled B hB`. -/
theorem satisfiesEquation_toTerm_iff (T : TermEquivalence K₁ K₂) {B : Bundled.{w} L₂.Structure}
    (hB : B ∈ K₂) {n : ℕ} (t₁ t₂ : L₁.Term (Fin n)) :
    SatisfiesEquation B (T.toTerm t₁) (T.toTerm t₂) ↔
      SatisfiesEquation (T.invBundled B hB) t₁ t₂ := by
  cases B with | mk α str =>
    have hA : @Bundled.of L₁.Structure α (@T.invStruct α str hB) ∈ K₁ := @T.invStruct_mem α str hB
    have hstr : @T.toStruct α (@T.invStruct α str hB) hA = str := @T.right_inv α str hB
    simp only [satisfiesEquation_iff]; refine forall_congr' fun v ↦ ?_
    have r₁ := @T.realize_toTerm α (@T.invStruct α str hB) hA n t₁ v
    have r₂ := @T.realize_toTerm α (@T.invStruct α str hB) hA n t₂ v
    rw [hstr] at r₁ r₂
    exact (congrArg₂ Eq r₁ r₂).to_iff

/-- Equational satisfaction of `T.invTerm t₁ ≈ T.invTerm t₂` in `A ∈ K₁` agrees with equational
satisfaction of `t₁ ≈ t₂` in `T.toBundled A hA`. -/
theorem satisfiesEquation_invTerm_iff (T : TermEquivalence K₁ K₂) {A : Bundled.{w} L₁.Structure}
    (hA : A ∈ K₁) {n : ℕ} (t₁ t₂ : L₂.Term (Fin n)) :
    SatisfiesEquation A (T.invTerm t₁) (T.invTerm t₂) ↔
      SatisfiesEquation (T.toBundled A hA) t₁ t₂ :=
  T.symm.satisfiesEquation_toTerm_iff hA t₁ t₂

/-- Forward transport of a subclass `V ⊆ K₁` to a subclass of `K₂` along `T`. -/
def mapClass (T : TermEquivalence K₁ K₂) (V : Set (Bundled.{w} L₁.Structure)) :
    Set (Bundled.{w} L₂.Structure) :=
  {B : Bundled.{w} L₂.Structure | ∃ hB : B ∈ K₂, T.invBundled B hB ∈ V}

/-- Definitional equality for `TermEquivalence.mapClass`. -/
theorem mapClass_def (T : TermEquivalence K₁ K₂) (V : Set (Bundled.{w} L₁.Structure)) :
    T.mapClass V = {B : Bundled.{w} L₂.Structure | ∃ hB : B ∈ K₂, T.invBundled B hB ∈ V} := by rfl

/-- Membership characterization for `T.mapClass V`. -/
@[simp, grind =] theorem mem_mapClass_iff (T : TermEquivalence K₁ K₂)
    {V : Set (Bundled.{w} L₁.Structure)} {B : Bundled.{w} L₂.Structure} :
    B ∈ T.mapClass V ↔ ∃ hB : B ∈ K₂, T.invBundled B hB ∈ V := by rfl

/-- `T.mapClass V` is contained in `K₂`. -/
theorem mapClass_subset (T : TermEquivalence K₁ K₂) (V : Set (Bundled.{w} L₁.Structure)) :
    T.mapClass V ⊆ K₂ := fun _ ⟨hB, _⟩ ↦ hB

/-- `T.mapClass` preserves equational varieties when `K₂` is an equational variety. -/
theorem isEquationalVariety_mapClass (T : TermEquivalence K₁ K₂) (hK₂ : IsEquationalVariety K₂)
    {V : Set (Bundled.{w} L₁.Structure)} (hV : IsEquationalVariety V) :
    IsEquationalVariety (T.mapClass V) := by
  obtain ⟨E₂, hE₂⟩ := isEquationalVariety_iff.mp hK₂
  obtain ⟨E, hE⟩ := isEquationalVariety_iff.mp hV
  refine isEquationalVariety_iff.mpr
    ⟨E₂ ∪ (fun e : L₁.FinEquation ↦ ⟨e.1, T.toTerm e.2.1, T.toTerm e.2.2⟩) '' E, ?_⟩
  ext B; simp only [mem_mapClass_iff, mem_modelsFinEquations_iff, Set.mem_union]
  refine ⟨fun ⟨hB, hinv⟩ e he ↦ ?_, fun hmod ↦ ?_⟩
  · rcases he with he₂ | ⟨e₁, he₁, rfl⟩
    · rw [hE₂, mem_modelsFinEquations_iff] at hB; exact hB e he₂
    · rw [T.satisfiesEquation_toTerm_iff hB]; rw [hE, mem_modelsFinEquations_iff] at hinv
      exact hinv e₁ he₁
  · have hB : B ∈ K₂ := by rw [hE₂, mem_modelsFinEquations_iff]; exact fun e he ↦ hmod e (Or.inl he)
    refine ⟨hB, ?_⟩; rw [hE, mem_modelsFinEquations_iff]; intro e₁ he₁
    exact (T.satisfiesEquation_toTerm_iff hB e₁.2.1 e₁.2.2).mp
      (hmod ⟨e₁.1, T.toTerm e₁.2.1, T.toTerm e₁.2.2⟩ (Or.inr ⟨e₁, he₁, rfl⟩))

/-- **Term-Equivalence Subvariety Isomorphism Theorem**: any term equivalence `T` between equational
varieties `K₁` and `K₂` induces an order isomorphism `Subvariety K₁ ≃o Subvariety K₂`. -/
def subvarietyOrderIso (T : TermEquivalence K₁ K₂)
    (hK₁ : IsEquationalVariety K₁) (hK₂ : IsEquationalVariety K₂) :
    Subvariety K₁ ≃o Subvariety K₂ where
  toFun V := ⟨T.mapClass V.val, T.isEquationalVariety_mapClass hK₂ V.property.1, T.mapClass_subset
      V.val⟩
  invFun W := ⟨T.symm.mapClass W.val,
    T.symm.isEquationalVariety_mapClass hK₁ W.property.1, T.symm.mapClass_subset W.val⟩
  left_inv V := Subvariety.ext <| Set.ext fun A ↦ by
    simp only [mem_mapClass_iff]
    refine ⟨fun ⟨hA, _, hmem⟩ ↦ ?_, fun hAV ↦ ⟨V.property.2 hAV, T.toBundled_mem
        (V.property.2 hAV), ?_⟩⟩
    · change T.invBundled (T.toBundled A hA) _ ∈ V.val at hmem
      rwa [T.invBundled_toBundled A hA] at hmem
    · change T.invBundled (T.toBundled A _) _ ∈ V.val; rwa [T.invBundled_toBundled A
        (V.property.2 hAV)]
  right_inv W := Subvariety.ext <| Set.ext fun B ↦ by
    simp only [mem_mapClass_iff]
    refine ⟨fun ⟨hB, _, hmem⟩ ↦ ?_, fun hBW ↦ ⟨W.property.2 hBW, T.invBundled_mem
        (W.property.2 hBW), ?_⟩⟩
    · change T.toBundled (T.invBundled B hB) _ ∈ W.val at hmem
      rwa [T.toBundled_invBundled B hB] at hmem
    · change T.toBundled (T.invBundled B _) _ ∈ W.val; rwa [T.toBundled_invBundled B
        (W.property.2 hBW)]
  map_rel_iff' {V₁ V₂} := by
    change T.mapClass V₁.val ⊆ T.mapClass V₂.val ↔ V₁.val ⊆ V₂.val
    refine ⟨fun h A hA₁ ↦ ?_, fun h B ⟨hB, hinv⟩ ↦ ⟨hB, h hinv⟩⟩
    have hAK₁ : A ∈ K₁ := V₁.property.2 hA₁
    obtain ⟨_, hinv⟩ := h ⟨T.toBundled_mem hAK₁, by rwa [T.invBundled_toBundled A hAK₁]⟩
    rwa [T.invBundled_toBundled A hAK₁] at hinv

/-- Underlying class of `T.subvarietyOrderIso hK₁ hK₂ V`. -/
@[simp] theorem coe_subvarietyOrderIso_apply (T : TermEquivalence K₁ K₂)
    (hK₁ : IsEquationalVariety K₁) (hK₂ : IsEquationalVariety K₂) (V : Subvariety K₁) :
    (T.subvarietyOrderIso hK₁ hK₂ V).val = T.mapClass V.val := by rfl

/-- Underlying class of `(T.subvarietyOrderIso hK₁ hK₂).symm W`. -/
@[simp] theorem coe_subvarietyOrderIso_symm_apply (T : TermEquivalence K₁ K₂)
    (hK₁ : IsEquationalVariety K₁) (hK₂ : IsEquationalVariety K₂) (W : Subvariety K₂) :
    ((T.subvarietyOrderIso hK₁ hK₂).symm W).val = T.symm.mapClass W.val := by rfl

/-- Universe-lifted subvariety cardinality equality for term-equivalent varieties. -/
theorem lift_card_subvariety_eq (T : TermEquivalence K₁ K₂)
    (hK₁ : IsEquationalVariety K₁) (hK₂ : IsEquationalVariety K₂) :
    Cardinal.lift.{max (w + 1) u₂ v₂} (Cardinal.mk (Subvariety K₁)) =
      Cardinal.lift.{max (w + 1) u₁ v₁} (Cardinal.mk (Subvariety K₂)) :=
  Cardinal.mk_congr_lift (T.subvarietyOrderIso hK₁ hK₂).toEquiv

end BundledAction

/-- Term-equivalent equational varieties over languages in the same universes `(u, v)` have equal
subvariety-lattice cardinalities. -/
theorem card_subvariety_eq {L₁ L₂ : Language.{u, v}}
    {K₁ : Set (Bundled.{w} L₁.Structure)} {K₂ : Set (Bundled.{w} L₂.Structure)}
    (T : TermEquivalence K₁ K₂) (hK₁ : IsEquationalVariety K₁) (hK₂ : IsEquationalVariety K₂) :
    Cardinal.mk (Subvariety K₁) = Cardinal.mk (Subvariety K₂) :=
  Cardinal.mk_congr (T.subvarietyOrderIso hK₁ hK₂).toEquiv

end TermEquivalence

end TermEquivalence

/-! ### Non-Vacuity and Opposite-Ring Term Equivalence on `ringClass` -/

section RingTermEquivalence

/-- Commutative unital rings as a proper equational subvariety of `ringClass`. -/
def commRingSubvariety : Subvariety ringClass.{w} :=
  ⟨commRingClass.{w}, isEquationalVariety_commRingClass, commRingClass_subset_ringClass⟩

/-- Definitional equality for the carrier class of `commRingSubvariety`. -/
@[simp] theorem commRingSubvariety_coe : commRingSubvariety.{w}.val = commRingClass.{w} := by rfl

/-- `Subvariety ringClass` is nontrivial: `commRingSubvariety` is strictly contained in `ringClass`,
witnessed by `2 × 2` integer matrices. -/
instance instNontrivialSubvarietyRingClass : Nontrivial (Subvariety ringClass.{w}) :=
  ⟨⟨commRingSubvariety.{w}, ⟨ringClass.{w}, isEquationalVariety_ringClass, Set.Subset.rfl⟩,
    fun h ↦ by
      have hval : commRingClass.{w} = ringClass.{w} :=
        commRingSubvariety_coe.{w}.symm.trans (congrArg Subtype.val h)
      exact matrixUliftIntBundled_notMem_commRingClass.{w}
        (hval.symm ▸ matrixUliftIntBundled_mem_ringClass.{w})⟩⟩

private def oppRingOp : ∀ {k : ℕ}, Language.ring.Functions k → Language.ring.Term (Fin k)
  | _, .add => Term.func FirstOrder.ringFunc.add ![Term.var 0, Term.var 1]
  | _, .mul => Term.func FirstOrder.ringFunc.mul ![Term.var 1, Term.var 0]
  | _, .neg => Term.func FirstOrder.ringFunc.neg ![Term.var 0]
  | _, .zero => Term.func FirstOrder.ringFunc.zero ![]
  | _, .one => Term.func FirstOrder.ringFunc.one ![]

@[instance_reducible]
private def oppRingStruct {α : Type w} [s : Language.ring.Structure α] :
    Language.ring.Structure α where
  funMap {_} f x :=
    match f with
    | .add => s.funMap .add x
    | .mul => s.funMap .mul ![x 1, x 0]
    | .neg => s.funMap .neg x
    | .zero => s.funMap .zero x
    | .one => s.funMap .one x
  RelMap {_} r := Empty.elim r

private lemma oppRingStruct_involutive {α : Type w} [s : Language.ring.Structure α] :
    @oppRingStruct α (@oppRingStruct α s) = s := by
  apply Language.Structure.ext
  · funext _ f x
    rcases f with _ | _ | _ | _ | _
    · rfl
    · change s.funMap FirstOrder.ringFunc.mul ![![x 1, x 0] 1, ![x 1, x 0] 0] =
        s.funMap FirstOrder.ringFunc.mul x
      congr 1; ext i; fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
  · funext _ r; exact Empty.elim r

private lemma oppRingStruct_funMap_eq_realize {α : Type w} [s : Language.ring.Structure α]
    {k : ℕ} (f : Language.ring.Functions k) (x : Fin k → α) :
    s.funMap f x = @Term.realize Language.ring α (@oppRingStruct α s) (Fin k) x (oppRingOp f) := by
  rcases f with _ | _ | _ | _ | _
  · simp only [oppRingOp]; congr 1; ext i; fin_cases i <;> rfl
  · simp only [oppRingOp]; congr 1; ext i; fin_cases i <;> rfl
  · simp only [oppRingOp]; congr 1; ext i; fin_cases i; rfl
  · simp only [oppRingOp]; congr 1; exact Subsingleton.elim x _
  · simp only [oppRingOp]; congr 1; exact Subsingleton.elim x _

@[instance_reducible]
private def oppRingOfRing {α : Type w} (inst : Ring α) : Ring α :=
  let _ : Add α := inst.toAdd
  let _ : Zero α := inst.toZero
  let _ : Neg α := inst.toNeg
  let _ : One α := inst.toOne
  let _ : Mul α := ⟨fun a b ↦ inst.toMul.mul b a⟩
  Ring.ofMinimalAxioms
    inst.add_assoc
    inst.zero_add
    inst.neg_add_cancel
    (fun a b c ↦ (inst.mul_assoc c b a).symm)
    inst.mul_one
    inst.one_mul
    (fun a b c ↦ inst.right_distrib b c a)
    (fun a b c ↦ inst.left_distrib c a b)

private lemma oppRingStruct_mem_ringClass {α : Type w} [s : Language.ring.Structure α]
    (h : Bundled.of (c := Language.ring.Structure) α ∈ ringClass.{w}) :
    @Bundled.of Language.ring.Structure α (@oppRingStruct α s) ∈ ringClass.{w} := by
  obtain ⟨inst, hstr⟩ := mem_ringClass_iff.mp h
  change Ring α at inst
  change (@FirstOrder.Ring.compatibleRingOfRing α
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = s at hstr
  subst hstr
  let instOpp : Ring α := oppRingOfRing inst
  refine mem_ringClass_iff.mpr ⟨instOpp, ?_⟩
  let c := @FirstOrder.Ring.compatibleRingOfRing α
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero
  let cOpp := @FirstOrder.Ring.compatibleRingOfRing α
    instOpp.toAdd instOpp.toMul instOpp.toNeg instOpp.toOne instOpp.toZero
  apply Language.Structure.ext
  · funext _ f x
    rcases f with _ | _ | _ | _ | _
    · exact (cOpp.funMap_add x).trans (c.funMap_add x).symm
    · exact (cOpp.funMap_mul x).trans (c.funMap_mul ![x 1, x 0]).symm
    · exact (cOpp.funMap_neg x).trans (c.funMap_neg x).symm
    · exact (cOpp.funMap_zero x).trans (c.funMap_zero x).symm
    · exact (cOpp.funMap_one x).trans (c.funMap_one x).symm
  · funext _ r; exact Empty.elim r

private lemma oppRingStruct_eq_of_mem_commRingClass {α : Type w} {str : Language.ring.Structure α}
    (hB : Bundled.mk α str ∈ commRingClass.{w}) :
    @oppRingStruct α str = str := by
  obtain ⟨inst, hstr⟩ := mem_commRingClass_iff.mp hB
  change CommRing α at inst
  change (@FirstOrder.Ring.compatibleRingOfRing α
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str at hstr
  subst hstr
  let c := @FirstOrder.Ring.compatibleRingOfRing α
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero
  apply Language.Structure.ext
  · funext _ f x
    rcases f with _ | _ | _ | _ | _
    · rfl
    · change c.toStructure.funMap FirstOrder.ringFunc.mul ![x 1, x 0] =
        c.toStructure.funMap FirstOrder.ringFunc.mul x
      exact (c.funMap_mul ![x 1, x 0]).trans
        ((@mul_comm α inst.toCommMagma (x 1) (x 0)).trans (c.funMap_mul x).symm)
    · rfl
    · rfl
    · rfl
  · funext _ r; exact Empty.elim r

/-- Non-identity involutive self-term-equivalence on `ringClass` reversing multiplication
(`x * y ↦ y * x`), constructed via `TermEquivalence.ofSubstFunc`. -/
def oppRingTermEquivalence : TermEquivalence ringClass.{w} ringClass.{w} :=
  TermEquivalence.ofSubstFunc oppRingOp oppRingOp
    (fun _ ↦ oppRingStruct) oppRingStruct_mem_ringClass
    (fun _ ↦ oppRingStruct) oppRingStruct_mem_ringClass
    (fun _ ↦ oppRingStruct_involutive) (fun _ ↦ oppRingStruct_involutive)
    (fun _ ↦ oppRingStruct_funMap_eq_realize) (fun _ ↦ oppRingStruct_funMap_eq_realize)

/-- The subvariety order automorphism induced by `oppRingTermEquivalence` fixes the commutative
ring subvariety `commRingSubvariety`. -/
theorem oppRingTermEquivalence_fixes_commRingSubvariety :
    oppRingTermEquivalence.{w}.subvarietyOrderIso
      isEquationalVariety_ringClass isEquationalVariety_ringClass commRingSubvariety.{w} =
      commRingSubvariety.{w} := by
  apply Subvariety.ext
  ext B
  simp only [TermEquivalence.coe_subvarietyOrderIso_apply, TermEquivalence.mem_mapClass_iff,
    commRingSubvariety_coe]
  rcases B with ⟨α, str⟩
  have hinvEq : ∀ hB : Bundled.mk α str ∈ ringClass.{w},
      oppRingTermEquivalence.invBundled (Bundled.mk α str) hB =
        Bundled.mk α (@oppRingStruct α str) := fun _ ↦ rfl
  refine ⟨fun ⟨hB, hinv⟩ ↦ ?_, fun hB ↦ ⟨commRingClass_subset_ringClass hB, ?_⟩⟩
  · rw [hinvEq hB] at hinv
    have hEq := oppRingStruct_eq_of_mem_commRingClass hinv
    have hInv := @oppRingStruct_involutive α str
    rw [hEq] at hInv
    exact hInv ▸ hinv
  · have hB' : Bundled.mk α str ∈ ringClass.{w} := commRingClass_subset_ringClass hB
    rw [hinvEq hB', oppRingStruct_eq_of_mem_commRingClass hB]
    exact hB

end RingTermEquivalence

end FirstOrder.Language
