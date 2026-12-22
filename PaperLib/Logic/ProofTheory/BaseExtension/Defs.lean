module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Union

/-!
# Base-Extension Systems: Atomic Rules, Natural Deduction, and Consistent Bases

Foundational definitions and structural proof theory for proof-theoretic base-extension semantics
over an arbitrary universe-polymorphic carrier `At : Type u` of basic sentences.

## Main definitions

- `PaperLib.BaseExtension.AtomicPremise`, `PaperLib.BaseExtension.AtomicPremise.map`: premises
  `(Δ, p)` of atomic inference rules, carrying a finite set `Δ` of discharged basic hypotheses
  and a premise conclusion `p`.
- `PaperLib.BaseExtension.AtomicRule`, `PaperLib.BaseExtension.AtomicRule.ofAtom`,
  `PaperLib.BaseExtension.AtomicRule.map`: atomic inference rules with a finite list of
  discharged-assumption premises and a conclusion.
- `PaperLib.BaseExtension.AtomicDerives`: natural-deduction derivability `Γ ⊢_S p` over an atomic
  base `S`.
- `PaperLib.BaseExtension.IsConsistent`, `PaperLib.BaseExtension.ConsistentBase`: consistency of
  atomic bases relative to a designated falsity sentence `bot : At`, and the partially ordered type
  `ConsistentBase bot` with least element `⊥`.

## Main results

- `PaperLib.BaseExtension.AtomicDerives.mono_ctx`,
  `PaperLib.BaseExtension.AtomicDerives.mono_base`, `PaperLib.BaseExtension.AtomicDerives.cut`,
  `PaperLib.BaseExtension.AtomicDerives.cut_singleton`: structural weakening and cut rules.
- `PaperLib.BaseExtension.AtomicDerives.of_union_axioms`,
  `PaperLib.BaseExtension.AtomicDerives.to_union_axioms`,
  `PaperLib.BaseExtension.AtomicDerives.union_axioms_iff`,
  `PaperLib.BaseExtension.AtomicDerives.insert_axiom_iff`: axiom-elimination equivalences.
- `PaperLib.BaseExtension.AtomicDerives.exists_finset_rules_subset`,
  `PaperLib.BaseExtension.AtomicDerives.exists_finset_ctx_subset`,
  `PaperLib.BaseExtension.AtomicDerives.map`: finite rule and context compactness, and atom
  substitution.
- `PaperLib.BaseExtension.isConsistent_empty`,
  `PaperLib.BaseExtension.isConsistent_insert_axiom_iff`,
  `PaperLib.BaseExtension.isConsistent_union_axioms_iff`: consistency criteria for atomic bases.

## References

- Peter Schroeder-Heister, *A natural extension of natural deduction*, Journal of Symbolic Logic
  49 (1984), DOI `10.2307/2274279`.
- Dirk van Dalen, *Logic and Structure*, Universitext, Springer (1980),
  DOI `10.1007/978-1-4471-4558-5`.
- Anne S. Troelstra and Dirk van Dalen, *Constructivism in Mathematics - An Introduction*,
  Studies in Logic and the Foundations of Mathematics, North-Holland (1988),
  DOI `10.1016/s0049-237x(09)x7019-9`.
* Victor Barroso-Nascimento, Joaquim T. Waddington, and Elaine Pimentel (2026), Connecting
  Base-Extension Semantics, Beth Semantics, and Ecumenical Logic, arXiv:2610.38871 (CC-BY-4.0) —
  originating paper introducing the consistent-BeS + Flag/Beth-bar synthesis and bridge
  theorems.
* Tor Sandqvist (2015), Base-extension semantics for intuitionistic logic (cited as
  Sandqvist2015-SANBSF in Ecumenical_Pts.tex) — foundational base-extension semantics reference
  omitted from Defs.lean.
* Pimentel et al. (2025) (cited as Pimentel2025-PIMAEV in Ecumenical_Pts.tex) — prior
  formulation of consistent BeS with bot as a basic sentence in bases.
-/

public section

universe u v

namespace PaperLib.BaseExtension

/-- A premise `(Δ, p)` of an atomic inference rule, consisting of a finite set `discharged` of
basic hypotheses discharged at the rule application together with the premise `conclusion`. -/
@[ext]
structure AtomicPremise (At : Type u) where
  /-- The finite set of basic sentences discharged when deriving this premise. -/
  discharged : Set At
  /-- Finiteness of the discharged hypothesis set. -/
  discharged_finite : discharged.Finite
  /-- The basic sentence concluded by the subderivation for this premise. -/
  conclusion : At

namespace AtomicPremise

/-- Image of an `AtomicPremise` along a map `f : At₁ → At₂` of basic sentences. -/
@[expose]
def map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (prem : AtomicPremise At₁) :
    AtomicPremise At₂ where
  discharged := f '' prem.discharged
  discharged_finite := prem.discharged_finite.image f
  conclusion := f prem.conclusion

@[simp, grind =]
theorem discharged_map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (prem : AtomicPremise At₁) :
    (prem.map f).discharged = f '' prem.discharged := rfl

@[simp, grind =]
theorem conclusion_map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (prem : AtomicPremise At₁) :
    (prem.map f).conclusion = f prem.conclusion := rfl

@[simp]
theorem map_id {At : Type u} (prem : AtomicPremise At) : prem.map id = prem := by
  ext <;> simp

theorem map_comp {At₁ : Type u} {At₂ : Type v} {At₃ : Type*}
    (g : At₂ → At₃) (f : At₁ → At₂) (prem : AtomicPremise At₁) :
    (prem.map f).map g = prem.map (g ∘ f) := by
  ext <;> simp [Set.image_image]

end AtomicPremise

/-- An atomic natural-deduction rule with a finite list of discharged-assumption `premises` and
an atomic `conclusion`. -/
@[ext]
structure AtomicRule (At : Type u) where
  /-- The list of discharged-assumption premises of the rule. -/
  premises : List (AtomicPremise At)
  /-- The basic sentence concluded by the rule. -/
  conclusion : At

namespace AtomicRule

/-- An atomic axiom concluding `p` from zero premises. -/
@[expose]
def ofAtom {At : Type u} (p : At) : AtomicRule At where
  premises := []
  conclusion := p

@[simp, grind =]
theorem premises_ofAtom {At : Type u} (p : At) : (AtomicRule.ofAtom p).premises = [] := rfl

@[simp, grind =]
theorem conclusion_ofAtom {At : Type u} (p : At) : (AtomicRule.ofAtom p).conclusion = p := rfl

theorem ofAtom_injective {At : Type u} : Function.Injective (AtomicRule.ofAtom (At := At)) := by
  intro p q h
  exact congrArg AtomicRule.conclusion h

@[simp]
theorem ofAtom_inj {At : Type u} {p q : At} :
    AtomicRule.ofAtom p = AtomicRule.ofAtom q ↔ p = q :=
  ofAtom_injective.eq_iff

/-- Image of an `AtomicRule` along a map `f : At₁ → At₂` of basic sentences. -/
@[expose]
def map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (r : AtomicRule At₁) :
    AtomicRule At₂ where
  premises := r.premises.map (AtomicPremise.map f)
  conclusion := f r.conclusion

@[simp, grind =]
theorem premises_map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (r : AtomicRule At₁) :
    (r.map f).premises = r.premises.map (AtomicPremise.map f) := rfl

@[simp, grind =]
theorem conclusion_map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (r : AtomicRule At₁) :
    (r.map f).conclusion = f r.conclusion := rfl

@[simp]
theorem map_ofAtom {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (p : At₁) :
    (AtomicRule.ofAtom p).map f = AtomicRule.ofAtom (f p) := rfl

@[simp]
theorem map_id {At : Type u} (r : AtomicRule At) : r.map id = r := by
  ext <;> simp

theorem map_comp {At₁ : Type u} {At₂ : Type v} {At₃ : Type*}
    (g : At₂ → At₃) (f : At₁ → At₂) (r : AtomicRule At₁) :
    (r.map f).map g = r.map (g ∘ f) := by
  ext <;> simp [AtomicPremise.map_comp]

end AtomicRule

/-- Natural-deduction derivability `AtomicDerives S Γ p` of basic sentence `p` from open basic
hypotheses `Γ` using atomic rules from the base `S`. -/
inductive AtomicDerives {At : Type u} (S : Set (AtomicRule At)) : Set At → At → Prop
  /-- Hypothesis rule: any assumption in `Γ` is immediately derivable. -/
  | hyp {Γ : Set At} {p : At} : p ∈ Γ → AtomicDerives S Γ p
  /-- Rule application: if `r ∈ S` and every premise `(Δ, q)` of `r` is derivable from `Γ ∪ Δ`,
  then `r.conclusion` is derivable from `Γ`. -/
  | rule {Γ : Set At} {r : AtomicRule At} :
      r ∈ S →
      (∀ prem ∈ r.premises, AtomicDerives S (Γ ∪ prem.discharged) prem.conclusion) →
      AtomicDerives S Γ r.conclusion

namespace AtomicDerives

variable {At : Type u}

/-- Context weakening: enlarging the set of open assumptions preserves derivability. -/
theorem mono_ctx {S : Set (AtomicRule At)} {Γ Γ' : Set At} {p : At}
    (hd : AtomicDerives S Γ p) (hsub : Γ ⊆ Γ') : AtomicDerives S Γ' p := by
  induction hd generalizing Γ' with
  | hyp hp => exact hyp (hsub hp)
  | rule hr _ ih =>
    exact rule hr (fun prem hp ↦ ih prem hp (Set.union_subset_union_left _ hsub))

/-- Base extension monotonicity: enlarging the atomic base `S` preserves derivability. -/
theorem mono_base {S S' : Set (AtomicRule At)} {Γ : Set At} {p : At}
    (hd : AtomicDerives S Γ p) (hsub : S ⊆ S') : AtomicDerives S' Γ p := by
  induction hd with
  | hyp hp => exact hyp hp
  | rule hr _ ih => exact rule (hsub hr) ih

/-- Cut (substitution of derivations for open hypotheses): if `Δ ⊢_S q` and every `x ∈ Δ` is
derivable from `Γ` in `S`, then `Γ ⊢_S q`. -/
theorem cut {S : Set (AtomicRule At)} {Γ Δ : Set At} {q : At}
    (hd : AtomicDerives S Δ q) (hΔ : ∀ x ∈ Δ, AtomicDerives S Γ x) :
    AtomicDerives S Γ q := by
  induction hd generalizing Γ with
  | hyp hx => exact hΔ _ hx
  | rule hr _ ih =>
    refine rule hr (fun prem hp ↦ ih prem hp ?_)
    intro x hx
    rcases hx with hxΔ | hxPrem
    · exact (hΔ x hxΔ).mono_ctx Set.subset_union_left
    · exact hyp (Set.mem_union_right _ hxPrem)

/-- Single-hypothesis cut in an atomic base. -/
theorem cut_singleton {S : Set (AtomicRule At)} {Γ : Set At} {p q : At}
    (hd : AtomicDerives S (insert p Γ) q) (hp : AtomicDerives S Γ p) :
    AtomicDerives S Γ q := by
  refine hd.cut (fun x hx ↦ ?_)
  rcases hx with rfl | hxΓ
  · exact hp
  · exact hyp hxΓ

/-- Replacing atomic axioms for `A` by open hypotheses in `A`. -/
theorem of_union_axioms {S : Set (AtomicRule At)} {A Γ : Set At} {q : At}
    (hd : AtomicDerives (S ∪ AtomicRule.ofAtom '' A) Γ q) :
    AtomicDerives S (Γ ∪ A) q := by
  induction hd with
  | hyp hx => exact hyp (Set.mem_union_left _ hx)
  | rule hr _ ih =>
    rcases hr with hrS | ⟨a, haA, rfl⟩
    · refine rule hrS (fun prem hp ↦ ?_)
      have hprem := ih prem hp
      rwa [Set.union_assoc, Set.union_comm prem.discharged A, ← Set.union_assoc] at hprem
    · exact hyp (Set.mem_union_right _ haA)

/-- Converting open hypotheses in `A` into atomic axioms adjoined to `S`. -/
theorem to_union_axioms {S : Set (AtomicRule At)} {A Γ : Set At} {q : At}
    (hd : AtomicDerives S (Γ ∪ A) q) :
    AtomicDerives (S ∪ AtomicRule.ofAtom '' A) Γ q := by
  refine (hd.mono_base Set.subset_union_left).cut (fun x hx ↦ ?_)
  rcases hx with hxΓ | hxA
  · exact hyp hxΓ
  · exact rule (r := AtomicRule.ofAtom x) (Set.mem_union_right _ ⟨x, hxA, rfl⟩)
      (fun _ hp ↦ absurd hp List.not_mem_nil)

/-- Derivability with adjoined atomic axioms `A` is equivalent to derivability with `A` placed in
the open hypothesis context. -/
theorem union_axioms_iff {S : Set (AtomicRule At)} {A Γ : Set At} {q : At} :
    AtomicDerives (S ∪ AtomicRule.ofAtom '' A) Γ q ↔ AtomicDerives S (Γ ∪ A) q :=
  ⟨of_union_axioms, to_union_axioms⟩

/-- Derivability with a single adjoined atomic axiom `p` is equivalent to derivability with `p`
inserted into the open hypothesis context. -/
theorem insert_axiom_iff {S : Set (AtomicRule At)} {Γ : Set At} {p q : At} :
    AtomicDerives (insert (AtomicRule.ofAtom p) S) Γ q ↔ AtomicDerives S (insert p Γ) q := by
  have hS : insert (AtomicRule.ofAtom p) S = S ∪ AtomicRule.ofAtom '' {p} := by
    ext r
    simp
  have hΓ : insert p Γ = Γ ∪ {p} := by
    ext x
    simp
  rw [hS, hΓ, union_axioms_iff]

/-- Finite rule compactness: every derivation in `S` uses only finitely many rules from `S`. -/
theorem exists_finset_rules_subset {S : Set (AtomicRule At)} {Γ : Set At} {p : At}
    (hd : AtomicDerives S Γ p) :
    ∃ S₀ : Finset (AtomicRule At), (S₀ : Set (AtomicRule At)) ⊆ S ∧
      AtomicDerives (S₀ : Set (AtomicRule At)) Γ p := by
  classical
  induction hd with
  | hyp hp => exact ⟨∅, by simp, hyp hp⟩
  | @rule _ r hr _ ih =>
    choose f hfsub hfder using ih
    let S₀ : Finset (AtomicRule At) :=
      insert r (r.premises.attach.toFinset.biUnion (fun x ↦ f x.val x.property))
    refine ⟨S₀, ?_, rule (Finset.mem_insert_self r _) (fun prem hp ↦ ?_)⟩
    · intro r' hr'
      rcases Finset.mem_insert.mp hr' with rfl | hr'
      · exact hr
      · obtain ⟨⟨prem, hp⟩, _, hmem⟩ := Finset.mem_biUnion.mp hr'
        exact hfsub prem hp hmem
    · refine (hfder prem hp).mono_base (fun r' hr' ↦ Finset.mem_insert_of_mem ?_)
      exact Finset.mem_biUnion.mpr ⟨⟨prem, hp⟩, List.mem_toFinset.mpr (List.mem_attach _ _), hr'⟩

/-- Finite context compactness: every derivation from `Γ` uses only finitely many hypotheses from
`Γ`. -/
theorem exists_finset_ctx_subset {S : Set (AtomicRule At)} {Γ : Set At} {p : At}
    (hd : AtomicDerives S Γ p) :
    ∃ Γ₀ : Finset At, (Γ₀ : Set At) ⊆ Γ ∧ AtomicDerives S (Γ₀ : Set At) p := by
  classical
  induction hd with
  | @hyp Γ p hp =>
    exact ⟨{p}, by simpa using hp, hyp (Finset.mem_singleton_self p)⟩
  | @rule Γ r hr _ ih =>
    choose f hfsub hfder using ih
    let Γ₀ : Finset At :=
      (r.premises.attach.toFinset.biUnion (fun x ↦ f x.val x.property)).filter (· ∈ Γ)
    refine ⟨Γ₀, ?_, rule hr (fun prem hp ↦ (hfder prem hp).mono_ctx ?_)⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      rcases hfsub prem hp hx with hxΓ | hxPrem
      · refine Set.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hxΓ⟩)
        exact Finset.mem_biUnion.mpr ⟨⟨prem, hp⟩, List.mem_toFinset.mpr (List.mem_attach _ _), hx⟩
      · exact Set.mem_union_right _ hxPrem

/-- Forward translation of an atomic derivation along an arbitrary map `f : At₁ → At₂`. -/
theorem map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂)
    {S : Set (AtomicRule At₁)} {Γ : Set At₁} {p : At₁}
    (hd : AtomicDerives S Γ p) :
    AtomicDerives (AtomicRule.map f '' S) (f '' Γ) (f p) := by
  induction hd with
  | hyp hp => exact hyp (Set.mem_image_of_mem f hp)
  | rule hr _ ih =>
    refine rule (Set.mem_image_of_mem _ hr) (fun prem hp ↦ ?_)
    obtain ⟨prem₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have hprem := ih prem₀ hp₀
    simpa [Set.image_union, AtomicPremise.map] using hprem

end AtomicDerives

/-- No basic sentence is derivable in the empty base from empty hypotheses. -/
theorem not_atomicDerives_empty_empty {At : Type u} (p : At) :
    ¬ AtomicDerives (∅ : Set (AtomicRule At)) ∅ p := by
  have aux : ∀ S Γ, AtomicDerives S Γ p → S = ∅ → Γ = ∅ → False := by
    intro S Γ hd
    induction hd with
    | hyp hp =>
      intro _ hΓ
      subst hΓ
      exact hp
    | rule hr _ _ =>
      intro hS _
      subst hS
      exact hr
  exact fun hd ↦ aux ∅ ∅ hd rfl rfl

/-- Consistency of an atomic base `S` relative to a designated falsity sentence `bot : At`:
`bot` is not derivable in `S` from empty hypotheses. -/
@[expose]
def IsConsistent {At : Type u} (bot : At) (S : Set (AtomicRule At)) : Prop :=
  ¬ AtomicDerives S ∅ bot

@[simp]
theorem isConsistent_iff {At : Type u} (bot : At) (S : Set (AtomicRule At)) :
    IsConsistent bot S ↔ ¬ AtomicDerives S ∅ bot := Iff.rfl

/-- Consistency is downward closed under base extension. -/
theorem IsConsistent.mono {At : Type u} {bot : At} {S S' : Set (AtomicRule At)}
    (hS' : IsConsistent bot S') (hsub : S ⊆ S') : IsConsistent bot S :=
  fun hd ↦ hS' (hd.mono_base hsub)

/-- The empty atomic base is consistent for any falsity sentence `bot`. -/
theorem isConsistent_empty {At : Type u} (bot : At) :
    IsConsistent bot (∅ : Set (AtomicRule At)) :=
  not_atomicDerives_empty_empty bot

/-- Adjoining an atomic axiom for `p` preserves consistency iff `p` does not derive `bot` in `S`. -/
theorem isConsistent_insert_axiom_iff {At : Type u} (bot : At) (S : Set (AtomicRule At)) (p : At) :
    IsConsistent bot (insert (AtomicRule.ofAtom p) S) ↔ ¬ AtomicDerives S {p} bot := by
  simp [AtomicDerives.insert_axiom_iff]

/-- Adjoining atomic axioms for `A` preserves consistency iff `A` does not derive `bot` in `S`. -/
theorem isConsistent_union_axioms_iff {At : Type u} (bot : At)
    (S : Set (AtomicRule At)) (A : Set At) :
    IsConsistent bot (S ∪ AtomicRule.ofAtom '' A) ↔ ¬ AtomicDerives S A bot := by
  rw [isConsistent_iff, AtomicDerives.union_axioms_iff, Set.empty_union]

/-- A consistent atomic base relative to a designated falsity sentence `bot : At`. -/
@[ext]
structure ConsistentBase {At : Type u} (bot : At) where
  /-- The underlying set of atomic rules. -/
  rules : Set (AtomicRule At)
  /-- Consistency invariant: `bot` is not derivable from empty assumptions. -/
  consistent : IsConsistent bot rules

namespace ConsistentBase

instance {At : Type u} (bot : At) : PartialOrder (ConsistentBase bot) :=
  PartialOrder.lift ConsistentBase.rules (fun _ _ h ↦ ConsistentBase.ext h)

@[grind =]
theorem le_def {At : Type u} {bot : At} (S T : ConsistentBase bot) :
    S ≤ T ↔ S.rules ⊆ T.rules := Iff.rfl

instance {At : Type u} (bot : At) : OrderBot (ConsistentBase bot) where
  bot := ⟨∅, isConsistent_empty bot⟩
  bot_le S := Set.empty_subset S.rules

@[simp]
theorem bot_rules {At : Type u} (bot : At) :
    (⊥ : ConsistentBase bot).rules = ∅ := rfl

end ConsistentBase

/-- Concrete positive consistency witness on `Bool`: adjoining the axiom `true` to the empty base
remains consistent with respect to `false`. -/
private theorem isConsistent_singleton_true_bool :
    IsConsistent false ({AtomicRule.ofAtom true} : Set (AtomicRule Bool)) := by
  have hsing : ({AtomicRule.ofAtom true} : Set (AtomicRule Bool)) =
      insert (AtomicRule.ofAtom true) ∅ := by simp
  rw [hsing, isConsistent_insert_axiom_iff]
  intro hd
  have aux : ∀ S Γ b, AtomicDerives S Γ b → S = ∅ → Γ = {true} → b = false → False := by
    intro S Γ b hd'
    induction hd' with
    | @hyp _ x hp =>
      intro _ hΓ hb
      subst hΓ hb
      cases hp
    | rule hr _ _ =>
      intro hS _ _
      subst hS
      exact hr
  exact aux ∅ {true} false hd rfl rfl rfl

/-- Concrete negative consistency witness on `Bool`: adjoining the axiom `false` to the empty base
is inconsistent with respect to `false`. -/
private theorem not_isConsistent_singleton_false_bool :
    ¬ IsConsistent false ({AtomicRule.ofAtom false} : Set (AtomicRule Bool)) := by
  rw [isConsistent_iff]
  intro h
  apply h
  exact AtomicDerives.rule (Set.mem_singleton _) (fun _ hp ↦ absurd hp (List.not_mem_nil))

end PaperLib.BaseExtension
