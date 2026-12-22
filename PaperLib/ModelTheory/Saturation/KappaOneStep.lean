module

public import PaperLib.ModelTheory.Saturation.ElementaryChain

/-!
# Finite Satisfiability, Conjunction Closure, and One-Step $\kappa$-Type Extensions

This module defines finite satisfiability of partial types over parameter tuples, constructs the
inductive conjunction closure of a set of formulas, bridges both notions with directed $1$-types
and $\lambda$-saturation, and constructs a same-universe elementary extension realizing all
finitely satisfiable $< \kappa$-parameter partial $1$-types over an arbitrary first-order
structure without any cardinality restriction on the language.

## Main declarations

- `FirstOrder.Language.IsFinitelySatisfiableOver`, `FirstOrder.Language.ConjClosure`,
  `FirstOrder.Language.conjClosure`,
  `FirstOrder.Language.isLambdaSaturated_iff_forall_isFinitelySatisfiableOver`: finite
  satisfiability over parameter tuples, conjunction closure, and the $\lambda$-saturation
  characterization bridge.
- `FirstOrder.Language.KappaOneStepExtension`, `FirstOrder.Language.kappaOneStepEmbedding`,
  `FirstOrder.Language.exists_realize_kappaOneStepExtension`,
  `FirstOrder.Language.exists_realize_kappaOneStepExtension_set`: same-universe one-step
  elementary extension realizing all finitely satisfiable $< \kappa$-parameter $1$-types over $M$.
- `FirstOrder.Language.natNeOneTypeFormula`,
  `FirstOrder.Language.realize_natNeOneTypeFormula`,
  `FirstOrder.Language.exists_nontrivial_isFinitelySatisfiableOver_omitted`: concrete inequality
  $1$-type over $\mathbb{N}$ and nontrivial separation witnesses for finite satisfiability and
  conjunction closure.
-/

@[expose] public section

section FinitelySatisfiableTypesAndClosure

/- Explicit universes `u`, `v`, `w`, and `w'` allow `L : Language.{u, v}` and carriers
`M : Type w`, `N : Type w'` to vary independently across parameter and variable index types. -/
universe u v w w'

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

variable (L) in
/-- A set of formulas $p \subseteq L.\mathrm{Formula}\,(I \oplus J)$ is *finitely satisfiable over*
a parameter tuple $a : I \to M$ in an $L$-structure $M$
(`FirstOrder.Language.IsFinitelySatisfiableOver`) if every finite subset $s \subseteq p$ is
simultaneously realized in $M$ by some variable tuple $x : J \to M$ over $a$. -/
def IsFinitelySatisfiableOver {M : Type w} [L.Structure M] {I J : Type*}
    (a : I → M) (p : Set (L.Formula (I ⊕ J))) : Prop :=
  ∀ s : Finset (L.Formula (I ⊕ J)), (↑s : Set (L.Formula (I ⊕ J))) ⊆ p →
    ∃ x : J → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)

variable (L) in
/-- Definitional unfolding of `FirstOrder.Language.IsFinitelySatisfiableOver`. -/
lemma isFinitelySatisfiableOver_def {M : Type w} [L.Structure M] {I J : Type*}
    (a : I → M) (p : Set (L.Formula (I ⊕ J))) :
    L.IsFinitelySatisfiableOver a p =
      (∀ s : Finset (L.Formula (I ⊕ J)), (↑s : Set (L.Formula (I ⊕ J))) ⊆ p →
        ∃ x : J → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :=
  rfl

/-- Unfolding characterization of `FirstOrder.Language.IsFinitelySatisfiableOver`. -/
@[grind =]
theorem isFinitelySatisfiableOver_iff {M : Type w} [L.Structure M] {I J : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ J))} :
    L.IsFinitelySatisfiableOver a p ↔
      ∀ s : Finset (L.Formula (I ⊕ J)), (↑s : Set (L.Formula (I ⊕ J))) ⊆ p →
        ∃ x : J → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x) :=
  Iff.rfl

/-- If $p$ is finitely satisfiable over $a : I \to M$ with a nonempty variable index type $J$, then
the carrier $M$ is nonempty. -/
theorem IsFinitelySatisfiableOver.nonempty_carrier {M : Type w} [L.Structure M] {I J : Type*}
    [Nonempty J] {a : I → M} {p : Set (L.Formula (I ⊕ J))}
    (hp : L.IsFinitelySatisfiableOver a p) : Nonempty M := by
  obtain ⟨x, -⟩ := hp ∅ (Finset.coe_empty ▸ empty_subset p)
  exact ⟨x (Classical.arbitrary J)⟩

/-- Anti-monotonicity of `FirstOrder.Language.IsFinitelySatisfiableOver` in the formula set $p$. -/
theorem IsFinitelySatisfiableOver.mono {M : Type w} [L.Structure M] {I J : Type*}
    {a : I → M} {p q : Set (L.Formula (I ⊕ J))}
    (hp : L.IsFinitelySatisfiableOver a p) (hqp : q ⊆ p) :
    L.IsFinitelySatisfiableOver a q :=
  fun s hs ↦ hp s (hs.trans hqp)

/-- Pushing forward a finitely satisfiable partial type $p$ along parameter and variable
equivalences $e_I : I \simeq I'$ and $e_J : J \simeq J'$ yields a finitely satisfiable partial type
over $a \circ e_I^{-1}$. -/
theorem IsFinitelySatisfiableOver.image_relabel {M : Type w} [L.Structure M]
    {I I' J J' : Type*} {a : I → M} {p : Set (L.Formula (I ⊕ J))}
    (hp : L.IsFinitelySatisfiableOver a p) (eI : I ≃ I') (eJ : J ≃ J') :
    L.IsFinitelySatisfiableOver (a ∘ eI.symm) (Formula.relabel (Sum.map eI eJ) '' p) := by
  intro s hs
  classical
  have hpre : ∀ ψ : s, ∃ φ ∈ p, Formula.relabel (Sum.map eI eJ) φ = ψ.val := by
    intro ψ
    rcases hs ψ.property with ⟨φ, hφ, h_eq⟩
    exact ⟨φ, hφ, h_eq⟩
  let s₀ : Finset (L.Formula (I ⊕ J)) := s.attach.image (fun ψ ↦ Classical.choose (hpre ψ))
  have hs₀ : (↑s₀ : Set (L.Formula (I ⊕ J))) ⊆ p := by
    intro φ hφ
    rcases Finset.mem_image.mp hφ with ⟨ψ, -, rfl⟩
    exact (Classical.choose_spec (hpre ψ)).1
  obtain ⟨x, hx⟩ := hp s₀ hs₀
  refine ⟨x ∘ eJ.symm, fun ψ hψ ↦ ?_⟩
  let ψ' : s := ⟨ψ, hψ⟩
  have hmem : Classical.choose (hpre ψ') ∈ s₀ :=
    Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩
  have hreal := hx _ hmem
  have heq : Formula.relabel (Sum.map eI eJ) (Classical.choose (hpre ψ')) = ψ :=
    (Classical.choose_spec (hpre ψ')).2
  rw [← heq, Formula.realize_relabel, Sum.elim_comp_map]
  have ha : (a ∘ eI.symm) ∘ eI = a := funext fun i ↦ by simp
  have hx' : (x ∘ eJ.symm) ∘ eJ = x := funext fun j ↦ by simp
  rwa [ha, hx']

/-- Inductive closure of a set of formulas $p \subseteq L.\mathrm{Formula}\,\alpha$ under $\top$
and binary conjunction $\sqcap$. -/
inductive ConjClosure {α : Type*} (p : Set (L.Formula α)) : L.Formula α → Prop
  /-- Every generator formula $\varphi \in p$ belongs to the conjunction closure of $p$. -/
  | mem {φ : L.Formula α} (hφ : φ ∈ p) : ConjClosure p φ
  /-- The tautology formula $\top$ belongs to the conjunction closure of $p$. -/
  | top : ConjClosure p ⊤
  /-- The conjunction closure of $p$ is closed under binary conjunction $\varphi \sqcap \psi$. -/
  | inf {φ ψ : L.Formula α} (hφ : ConjClosure p φ) (hψ : ConjClosure p ψ) :
      ConjClosure p (φ ⊓ ψ)

/-- The finite-conjunction closure $\{\varphi \mid \mathrm{ConjClosure}\,p\,\varphi\}$ of a formula
set $p \subseteq L.\mathrm{Formula}\,\alpha$. -/
def conjClosure {α : Type*} (p : Set (L.Formula α)) : Set (L.Formula α) :=
  { φ | ConjClosure p φ }

/-- Definitional unfolding of `FirstOrder.Language.conjClosure`. -/
lemma conjClosure_def {α : Type*} (p : Set (L.Formula α)) :
    conjClosure p = { φ | ConjClosure p φ } :=
  rfl

/-- Membership in `FirstOrder.Language.conjClosure` unfolds to
`FirstOrder.Language.ConjClosure`. -/
@[simp, grind =]
theorem mem_conjClosure_iff {α : Type*} {p : Set (L.Formula α)} {φ : L.Formula α} :
    φ ∈ conjClosure p ↔ ConjClosure p φ :=
  Iff.rfl

/-- The tautology $\top$ belongs to `FirstOrder.Language.conjClosure` of any formula set $p$. -/
theorem top_mem_conjClosure {α : Type*} (p : Set (L.Formula α)) :
    (⊤ : L.Formula α) ∈ conjClosure p :=
  ConjClosure.top

/-- `FirstOrder.Language.conjClosure` is closed under binary conjunction $\sqcap$. -/
theorem inf_mem_conjClosure {α : Type*} {p : Set (L.Formula α)} {φ ψ : L.Formula α}
    (hφ : φ ∈ conjClosure p) (hψ : ψ ∈ conjClosure p) :
    φ ⊓ ψ ∈ conjClosure p :=
  ConjClosure.inf hφ hψ

/-- Every formula set $p$ is contained in `FirstOrder.Language.conjClosure` of $p$. -/
theorem subset_conjClosure {α : Type*} (p : Set (L.Formula α)) :
    p ⊆ conjClosure p :=
  fun _ hφ ↦ ConjClosure.mem hφ

/-- Minimality of `FirstOrder.Language.conjClosure`: `conjClosure p` is contained in every set of
formulas containing $p$, containing $\top$, and closed under binary conjunction $\sqcap$. -/
theorem conjClosure_minimal {α : Type*} {p q : Set (L.Formula α)}
    (hpq : p ⊆ q) (htop : ⊤ ∈ q)
    (hinf : ∀ ⦃φ : L.Formula α⦄, φ ∈ q → ∀ ⦃ψ : L.Formula α⦄, ψ ∈ q → φ ⊓ ψ ∈ q) :
    conjClosure p ⊆ q := by
  intro φ hφ
  induction hφ with
  | mem hmem => exact hpq hmem
  | top => exact htop
  | inf _ _ ih₁ ih₂ => exact hinf ih₁ ih₂

/-- A variable assignment $v : \alpha \to M$ realizes every formula in
`FirstOrder.Language.conjClosure` of $p$ if and only if it realizes every formula in $p$. -/
theorem forall_realize_conjClosure_iff {M : Type w} [L.Structure M] {α : Type*}
    {p : Set (L.Formula α)} {v : α → M} :
    (∀ φ ∈ conjClosure p, φ.Realize v) ↔ ∀ φ ∈ p, φ.Realize v := by
  refine ⟨fun h φ hφ ↦ h φ (subset_conjClosure p hφ), fun h φ hφ ↦ ?_⟩
  induction hφ with
  | mem hmem => exact h _ hmem
  | top => simp
  | inf _ _ ih₁ ih₂ => exact Formula.realize_inf.mpr ⟨ih₁, ih₂⟩

/-- Every formula $\varphi$ in `FirstOrder.Language.conjClosure` of $p$ is semantically implied
across all $L$-structures by some finite subset $s \subseteq p$. -/
theorem exists_finset_imp_of_mem_conjClosure {α : Type*} {p : Set (L.Formula α)}
    {φ : L.Formula α} (hφ : φ ∈ conjClosure p) :
    ∃ s : Finset (L.Formula α), (↑s : Set (L.Formula α)) ⊆ p ∧
      ∀ {N : Type w'} [L.Structure N] (v : α → N),
        (∀ ψ ∈ s, ψ.Realize v) → φ.Realize v := by
  classical
  induction hφ with
  | @mem χ hχ =>
    exact ⟨{χ}, Finset.coe_singleton χ ▸ singleton_subset_iff.mpr hχ,
      fun v hv ↦ hv χ (Finset.mem_singleton_self χ)⟩
  | top =>
    exact ⟨∅, Finset.coe_empty ▸ empty_subset p, fun _ _ ↦ by simp⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁, himp₁⟩ := ih₁
    obtain ⟨s₂, hs₂, himp₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, ?_, fun v hv ↦ Formula.realize_inf.mpr
      ⟨himp₁ v fun ψ hψ ↦ hv ψ (Finset.mem_union_left s₂ hψ),
       himp₂ v fun ψ hψ ↦ hv ψ (Finset.mem_union_right s₁ hψ)⟩⟩
    rw [Finset.coe_union]
    exact union_subset hs₁ hs₂

/-- The conjunction closure `FirstOrder.Language.conjClosure` of $p$ is finitely satisfiable over
$a : I \to M$ if and only if $p$ is finitely satisfiable over $a$. -/
theorem isFinitelySatisfiableOver_conjClosure_iff {M : Type w} [L.Structure M] {I J : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ J))} :
    L.IsFinitelySatisfiableOver a (conjClosure p) ↔ L.IsFinitelySatisfiableOver a p := by
  refine ⟨fun hp ↦ hp.mono (subset_conjClosure p), fun hp s hs ↦ ?_⟩
  classical
  have hfin : ∀ ψ : s, ∃ t : Finset (L.Formula (I ⊕ J)),
      (↑t : Set (L.Formula (I ⊕ J))) ⊆ p ∧
      ∀ v : I ⊕ J → M, (∀ θ ∈ t, θ.Realize v) → ψ.val.Realize v := fun ψ ↦ by
    obtain ⟨t, ht, himp⟩ := exists_finset_imp_of_mem_conjClosure (hs ψ.property)
    exact ⟨t, ht, fun v hv ↦ himp v hv⟩
  let T : Finset (L.Formula (I ⊕ J)) := s.attach.biUnion (fun ψ ↦ Classical.choose (hfin ψ))
  have hT : (↑T : Set (L.Formula (I ⊕ J))) ⊆ p := by
    intro θ hθ
    rcases Finset.mem_biUnion.mp hθ with ⟨ψ, -, hθψ⟩
    exact (Classical.choose_spec (hfin ψ)).1 hθψ
  obtain ⟨x, hx⟩ := hp T hT
  refine ⟨x, fun ψ hψ ↦ (Classical.choose_spec (hfin ⟨ψ, hψ⟩)).2 _ fun θ hθ ↦ hx θ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, hθ⟩

/-- Every directed $1$-type (`FirstOrder.Language.IsDirectedOneType`) over $a : I \to M$ is
finitely satisfiable over $a$ (`FirstOrder.Language.IsFinitelySatisfiableOver`). -/
theorem IsDirectedOneType.isFinitelySatisfiableOver {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p) :
    L.IsFinitelySatisfiableOver a p := by
  intro s hs
  obtain ⟨m, hm⟩ := hp.exists_realize_finset s hs
  exact ⟨fun _ ↦ m, hm⟩

/-- If $p \subseteq L.\mathrm{Formula}\,(I \oplus \mathrm{Unit})$ is finitely satisfiable over
$a : I \to M$, then `FirstOrder.Language.conjClosure` of $p$ is a directed $1$-type
(`FirstOrder.Language.IsDirectedOneType`) over $a$. -/
theorem IsFinitelySatisfiableOver.isDirectedOneType_conjClosure {M : Type w} [L.Structure M]
    {I : Type*} {a : I → M} {p : Set (L.Formula (I ⊕ Unit))}
    (hp : L.IsFinitelySatisfiableOver a p) :
    L.IsDirectedOneType a (conjClosure p) := by
  refine ⟨ConjClosure.top, fun _ h₁ _ h₂ ↦ ConjClosure.inf h₁ h₂, fun φ hφ ↦ ?_⟩
  obtain ⟨s, hs, himp⟩ := exists_finset_imp_of_mem_conjClosure hφ
  obtain ⟨x, hx⟩ := hp s hs
  have hsub : x = (fun _ : Unit ↦ x ()) := funext fun _ ↦ rfl
  exact ⟨x (), himp (Sum.elim a (fun _ : Unit ↦ x ())) (hsub ▸ hx)⟩

/-- Along an elementary embedding $e : M \hookrightarrow_e N$, a partial $1$-type $p$ is finitely
satisfiable over $e \circ a$ in $N$ if and only if $p$ is finitely satisfiable over $a$ in $M$. -/
theorem ElementaryEmbedding.isFinitelySatisfiableOver_unit_comp_iff
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {I : Type*} (a : I → M) (p : Set (L.Formula (I ⊕ Unit))) :
    L.IsFinitelySatisfiableOver (e ∘ a) p ↔ L.IsFinitelySatisfiableOver a p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hdir : L.IsDirectedOneType a (conjClosure p) :=
      (e.isDirectedOneType_comp_iff a (conjClosure p)).mp hp.isDirectedOneType_conjClosure
    exact hdir.isFinitelySatisfiableOver.mono (subset_conjClosure p)
  · have hdir : L.IsDirectedOneType (e ∘ a) (conjClosure p) :=
      (e.isDirectedOneType_comp_iff a (conjClosure p)).mpr hp.isDirectedOneType_conjClosure
    exact hdir.isFinitelySatisfiableOver.mono (subset_conjClosure p)

/-- An $L$-structure $M$ is $\lambda$-saturated (`FirstOrder.Language.IsLambdaSaturated`) if and
only if every finitely satisfiable partial $1$-type
(`FirstOrder.Language.IsFinitelySatisfiableOver`) over a parameter tuple $a : I \to M$ with
$\#I < \lambda$ is realized in $M$. -/
theorem isLambdaSaturated_iff_forall_isFinitelySatisfiableOver {M : Type w} [L.Structure M]
    {lam : Cardinal.{w}} :
    L.IsLambdaSaturated M lam ↔
      ∀ ⦃I : Type w⦄, #I < lam → ∀ (a : I → M) (p : Set (L.Formula (I ⊕ Unit))),
        L.IsFinitelySatisfiableOver a p →
        ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  rw [isLambdaSaturated_iff_forall_isDirectedOneType]
  refine ⟨fun h I hI a p hp ↦ ?_, fun h I hI a p hp ↦ h hI a p hp.isFinitelySatisfiableOver⟩
  obtain ⟨c, hc⟩ := h hI a (conjClosure p) hp.isDirectedOneType_conjClosure
  exact ⟨c, forall_realize_conjClosure_iff.mp hc⟩

/-- In a $\lambda$-saturated structure $M$, every finitely satisfiable partial $1$-type over a
parameter subset $A \subseteq M$ with $\#A < \lambda$ is realized in $M$. -/
theorem IsLambdaSaturated.exists_realize_one_type_over_set {M : Type w} [L.Structure M]
    {lam : Cardinal.{w}} (hsat : L.IsLambdaSaturated M lam)
    {A : Set M} (hA : #A < lam) (p : Set (L.Formula (↥A ⊕ Unit)))
    (hp : L.IsFinitelySatisfiableOver (Subtype.val : ↥A → M) p) :
    ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ c)) :=
  (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hA Subtype.val p hp

end FirstOrder.Language

end FinitelySatisfiableTypesAndClosure

section KappaSmallIndex

/- Single explicit universe `w` keeps `KappaSmallIdx` free of redundant `max` universes. -/
universe w

open Cardinal Set

namespace FirstOrder.Language

/-- Subsets $S$ of `κ.ord.ToType` of cardinality strictly less than $\kappa$, providing a
small-universe index family in universe $w$ representing every type $I$ in universe $w$ with
$\#I < \kappa$. -/
def KappaSmallIdx (κ : Cardinal.{w}) : Type w :=
  { S : Set κ.ord.ToType // #S < κ }

/-- Every index type $I$ in universe $w$ with $\#I < \kappa$ is equivalent to the carrier of some
element of `FirstOrder.Language.KappaSmallIdx` $\kappa$. -/
theorem exists_equiv_kappaSmallIdx {κ : Cardinal.{w}} {I : Type w} (hI : #I < κ) :
    ∃ S : KappaSmallIdx κ, Nonempty (I ≃ ↥S.val) := by
  have hle : #I ≤ #(κ.ord.ToType) := by simpa using hI.le
  obtain ⟨f⟩ := (Cardinal.le_def I κ.ord.ToType).mp hle
  let eI : I ≃ ↥(range f) := _root_.Equiv.ofInjective f f.injective
  have hcard : #(↥(range f)) < κ := by rwa [← Cardinal.mk_congr eI]
  exact ⟨⟨range f, hcard⟩, ⟨eI⟩⟩

end FirstOrder.Language

end KappaSmallIndex

section KappaOneStepExtension

/- Explicit universes `u`, `v`, `w`, and `w'` place the structure carrier `M : Type (max u v w)`
and target cardinal `κ : Cardinal.{max u v w}` in the single common universe `max u v w` so that
constant-expansion compactness produces a same-universe elementary extension without bumping
carrier universe levels. -/
universe u v w w'

open Cardinal FirstOrder Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

variable (L) in
/-- Bundled directed finitely satisfiable $1$-types over $< \kappa$-indexed parameter tuples in
$M$, living in the same carrier universe $\max(u, v, w)$ as $M$. -/
def KappaDirectedOneType (κ : Cardinal.{max u v w}) (M : Type (max u v w))
    [L.Structure M] : Type (max u v w) :=
  { q : Σ S : KappaSmallIdx.{max u v w} κ,
      (↥S.val → M) × Set (L.Formula (↥S.val ⊕ Unit)) //
    L.IsDirectedOneType q.2.1 q.2.2 }

variable (L) in
/-- Index subtype pairing each bundled $< \kappa$-parameter directed $1$-type in
`FirstOrder.Language.KappaDirectedOneType` with each formula $\varphi$ belonging to it. -/
def KappaOneStepSentenceIdx (κ : Cardinal.{max u v w}) (M : Type (max u v w))
    [L.Structure M] : Type (max u v w) :=
  { r : Σ q : L.KappaDirectedOneType κ M, L.Formula (↥q.val.1.val ⊕ Unit) //
    r.2 ∈ r.1.val.2.2 }

variable (L) in
/-- Term substitution assigning the parameter constants $c_{a_i}$ to indices in $S$ and the witness
constant $d_q$ to `Unit` inside the twice-expanded constant language over $M$ and
`FirstOrder.Language.KappaDirectedOneType`. -/
def kappaOneStepSubst (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    (q : L.KappaDirectedOneType κ M) :
    ↥q.val.1.val ⊕ Unit → (L[[M]][[L.KappaDirectedOneType κ M]]).Term Empty :=
  Sum.elim
    (fun i ↦ ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTerm
      (Constants.term (L.con (q.val.2.1 i))))
    (fun _ ↦ Constants.term ((L[[M]]).con q))

variable (L) in
/-- Definitional unfolding of `FirstOrder.Language.kappaOneStepSubst`. -/
lemma kappaOneStepSubst_def (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    (q : L.KappaDirectedOneType κ M) :
    L.kappaOneStepSubst κ M q =
      Sum.elim
        (fun i ↦ ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTerm
          (Constants.term (L.con (q.val.2.1 i))))
        (fun _ ↦ Constants.term ((L[[M]]).con q)) :=
  rfl

variable (L) in
/-- Evaluation of `FirstOrder.Language.kappaOneStepSubst` on a parameter index `Sum.inl i`. -/
@[simp, grind =]
lemma kappaOneStepSubst_inl (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    (q : L.KappaDirectedOneType κ M) (i : ↥q.val.1.val) :
    L.kappaOneStepSubst κ M q (Sum.inl i) =
      ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTerm
        (Constants.term (L.con (q.val.2.1 i))) :=
  rfl

variable (L) in
/-- Evaluation of `FirstOrder.Language.kappaOneStepSubst` on the witness variable `Sum.inr u`. -/
@[simp, grind =]
lemma kappaOneStepSubst_inr (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    (q : L.KappaDirectedOneType κ M) (u : Unit) :
    L.kappaOneStepSubst κ M q (Sum.inr u) = Constants.term ((L[[M]]).con q) :=
  rfl

variable (L) in
/-- Realization sentence $\varphi((c_{a_i})_{i \in S}, d_q)$ for a $< \kappa$-parameter directed
$1$-type $q$ and formula $\varphi$. -/
def kappaOneStepSentence (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    (q : L.KappaDirectedOneType κ M) (φ : L.Formula (↥q.val.1.val ⊕ Unit)) :
    (L[[M]][[L.KappaDirectedOneType κ M]]).Sentence :=
  (((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onFormula
    ((L.lhomWithConstants M).onFormula φ)).subst (L.kappaOneStepSubst κ M q)

variable (L) in
/-- Definitional unfolding of `FirstOrder.Language.kappaOneStepSentence`. -/
lemma kappaOneStepSentence_def (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    (q : L.KappaDirectedOneType κ M) (φ : L.Formula (↥q.val.1.val ⊕ Unit)) :
    L.kappaOneStepSentence κ M q φ =
      (((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onFormula
        ((L.lhomWithConstants M).onFormula φ)).subst (L.kappaOneStepSubst κ M q) :=
  rfl

/-- Semantic evaluation of `FirstOrder.Language.kappaOneStepSentence` in any compatible constant
expansion over $M$ and `FirstOrder.Language.KappaDirectedOneType`. -/
theorem realize_kappaOneStepSentence_iff (κ : Cardinal.{max u v w}) (M : Type (max u v w))
    [L.Structure M] (N : Type w') [L.Structure N] [FirstOrder.Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N]
    [FirstOrder.Language.Structure (L[[M]][[L.KappaDirectedOneType κ M]]) N]
    [((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).IsExpansionOn N]
    (q : L.KappaDirectedOneType κ M) (φ : L.Formula (↥q.val.1.val ⊕ Unit)) :
    N ⊨ L.kappaOneStepSentence κ M q φ ↔
      φ.Realize (Sum.elim (fun i ↦ (L.con (q.val.2.1 i) : N))
        (fun _ : Unit ↦ ((L[[M]]).con q : N))) := by
  rw [kappaOneStepSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    ← Formula.Realize,
    ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).realize_onFormula,
    (L.lhomWithConstants M).realize_onFormula]
  refine Eq.to_iff (congr_arg φ.Realize ?_)
  ext (i | _)
  · simp [kappaOneStepSubst]
  · simp [kappaOneStepSubst]

variable (L) in
/-- Expanded diagram theory combining `FirstOrder.Language.elementaryDiagram` of $M$ with all
realization sentences `FirstOrder.Language.kappaOneStepSentence`. -/
def kappaOneStepTheory (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M] :
    (L[[M]][[L.KappaDirectedOneType κ M]]).Theory :=
  ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTheory (L.elementaryDiagram M) ∪
    range (fun r : L.KappaOneStepSentenceIdx κ M ↦ L.kappaOneStepSentence κ M r.val.1 r.val.2)

variable (L) in
/-- Definitional unfolding of `FirstOrder.Language.kappaOneStepTheory`. -/
lemma kappaOneStepTheory_def (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M] :
    L.kappaOneStepTheory κ M =
      ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTheory
        (L.elementaryDiagram M) ∪
        range (fun r : L.KappaOneStepSentenceIdx κ M ↦
          L.kappaOneStepSentence κ M r.val.1 r.val.2) :=
  rfl

/-- For any nonempty $L$-structure $M$, `FirstOrder.Language.kappaOneStepTheory` is finitely
satisfiable via interpreting finitely many witness constants simultaneously in $M$. -/
theorem isFinitelySatisfiable_kappaOneStepTheory (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Nonempty M] :
    (L.kappaOneStepTheory κ M).IsFinitelySatisfiable := by
  intro T₀ hT₀
  classical
  let U := T₀.subtype (fun σ ↦
    σ ∈ range (fun r : L.KappaOneStepSentenceIdx κ M ↦
      L.kappaOneStepSentence κ M r.val.1 r.val.2))
  let S : Finset (L.KappaOneStepSentenceIdx κ M) := U.image (fun x ↦ Classical.choose x.property)
  have hfib : ∀ q : L.KappaDirectedOneType κ M,
      ∃ m : M, ∀ r ∈ S, ∀ hq : r.val.1 = q,
        (hq ▸ r.val.2 : L.Formula (↥q.val.1.val ⊕ Unit)).Realize
          (Sum.elim q.val.2.1 (fun _ : Unit ↦ m)) := by
    intro q
    let Sq := S.subtype (fun r ↦ r.val.1 = q)
    let Fq : Finset (L.Formula (↥q.val.1.val ⊕ Unit)) :=
      Sq.image (fun x : { r : L.KappaOneStepSentenceIdx κ M // r.val.1 = q } ↦
        x.property ▸ x.val.val.2)
    have hFq_sub : (↑Fq : Set (L.Formula (↥q.val.1.val ⊕ Unit))) ⊆ q.val.2.2 := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨⟨r, hq⟩, -, rfl⟩
      dsimp only at hq ⊢
      cases hq
      exact r.property
    obtain ⟨m, hm⟩ := q.property.exists_realize_finset Fq hFq_sub
    refine ⟨m, fun r hr hq ↦ hm (hq ▸ r.val.2) ?_⟩
    exact Finset.mem_image.mpr ⟨⟨r, hq⟩, Finset.mem_subtype.mpr hr, rfl⟩
  let wit : L.KappaDirectedOneType κ M → M := fun q ↦ Classical.choose (hfib q)
  let _ : (constantsOn (L.KappaDirectedOneType κ M)).Structure M := constantsOn.structure wit
  have hmod : M ⊨ (T₀ : (L[[M]][[L.KappaDirectedOneType κ M]]).Theory) := by
    rw [Theory.model_iff]
    intro σ hσ
    rcases hT₀ hσ with hdiag | hrange
    · have hM_diag : M ⊨ ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTheory
          (L.elementaryDiagram M) :=
        (LHom.onTheory_model _ _).mpr inferInstance
      exact hM_diag.realize_of_mem σ hdiag
    · let r : L.KappaOneStepSentenceIdx κ M := Classical.choose hrange
      have hr_eq : L.kappaOneStepSentence κ M r.val.1 r.val.2 = σ := Classical.choose_spec hrange
      have hr_mem : r ∈ S :=
        Finset.mem_image.mpr ⟨⟨σ, hrange⟩, Finset.mem_subtype.mpr hσ, rfl⟩
      rw [← hr_eq, L.realize_kappaOneStepSentence_iff κ M M r.val.1 r.val.2]
      exact Classical.choose_spec (hfib r.val.1) r hr_mem rfl
  exact Theory.Model.isSatisfiable M

/-- `FirstOrder.Language.kappaOneStepTheory` is satisfiable whenever $M$ is nonempty. -/
theorem isSatisfiable_kappaOneStepTheory (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Nonempty M] :
    (L.kappaOneStepTheory κ M).IsSatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    (L.isFinitelySatisfiable_kappaOneStepTheory κ M)

variable (L) in
/-- Every $L$-structure $M$ in universe $\max(u, v, w)$ admits a same-universe bundled
$L$-structure `CategoryTheory.Bundled L.Structure` and an elementary embedding out of $M$ realizing
every directed $1$-type over an index set $S \in L.\mathrm{KappaSmallIdx}\,\kappa$. -/
theorem exists_bundled_elementaryEmbedding_realize_kappa (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] :
    ∃ (N : CategoryTheory.Bundled.{max u v w} L.Structure) (e : M ↪ₑ[L] N),
      ∀ (S : KappaSmallIdx.{max u v w} κ) (a : ↥S.val → M)
        (p : Set (L.Formula (↥S.val ⊕ Unit))),
        L.IsDirectedOneType a p →
        ∃ c : N, ∀ φ ∈ p, φ.Realize (Sum.elim (e ∘ a) (fun _ : Unit ↦ c)) := by
  by_cases hM : Nonempty M
  · obtain ⟨N₀⟩ := L.isSatisfiable_kappaOneStepTheory κ M
    let N : Type (max u v w) := N₀.Carrier
    let _ : FirstOrder.Language.Structure L[[M]] N :=
      ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).reduct N
    let sN : L.Structure N := (L.lhomWithConstants M).reduct N
    have _ : ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).IsExpansionOn N :=
      ((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).isExpansionOn_reduct N
    have _ : (L.lhomWithConstants M).IsExpansionOn N :=
      (L.lhomWithConstants M).isExpansionOn_reduct N
    have _ : N ⊨ L.elementaryDiagram M :=
      (((L[[M]]).lhomWithConstants (L.KappaDirectedOneType κ M)).onTheory_model
        (L.elementaryDiagram M)).mp (N₀.is_model.mono subset_union_left)
    let e : M ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram L M N
    refine ⟨⟨N, sN⟩, e, fun S a p hp ↦ ?_⟩
    let q : L.KappaDirectedOneType κ M := ⟨⟨S, a, p⟩, hp⟩
    refine ⟨((L[[M]]).con q : N), fun φ hφ ↦ ?_⟩
    have hmem : L.kappaOneStepSentence κ M q φ ∈ L.kappaOneStepTheory κ M :=
      Or.inr ⟨⟨⟨q, φ⟩, hφ⟩, rfl⟩
    have hreal : N ⊨ L.kappaOneStepSentence κ M q φ := N₀.is_model.realize_of_mem _ hmem
    rw [L.realize_kappaOneStepSentence_iff κ M N q φ] at hreal
    exact hreal
  · refine ⟨⟨M, inferInstance⟩, ElementaryEmbedding.refl L M, fun _ _ _ hp ↦ ?_⟩
    obtain ⟨m, -⟩ := hp.exists_realize hp.top_mem
    exact False.elim (hM ⟨m⟩)

variable (L) in
/-- Same-universe elementary extension carrier of $M$ realizing every finitely satisfiable
$< \kappa$-parameter $1$-type over $M$. -/
def KappaOneStepExtension (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M] :
    Type (max u v w) :=
  (Classical.choose (L.exists_bundled_elementaryEmbedding_realize_kappa κ M)).α

/- Global `L.Structure` instance on `KappaOneStepExtension`, a fresh `def` carrier. -/
/-- Canonical $L$-structure on `FirstOrder.Language.KappaOneStepExtension`. -/
noncomputable instance instStructureKappaOneStepExtension (L : Language.{u, v})
    (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M] :
    L.Structure (L.KappaOneStepExtension κ M) :=
  (Classical.choose (L.exists_bundled_elementaryEmbedding_realize_kappa κ M)).str

/-- Canonical elementary embedding of $M$ into `FirstOrder.Language.KappaOneStepExtension`. -/
noncomputable def kappaOneStepEmbedding (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] :
    M ↪ₑ[L] L.KappaOneStepExtension κ M :=
  Classical.choose
    (Classical.choose_spec (L.exists_bundled_elementaryEmbedding_realize_kappa κ M))

/-- `FirstOrder.Language.KappaOneStepExtension` is nonempty if and only if $M$ is nonempty. -/
@[simp]
theorem nonempty_kappaOneStepExtension_iff (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] :
    Nonempty (L.KappaOneStepExtension κ M) ↔ Nonempty M :=
  (L.kappaOneStepEmbedding κ M).nonempty_iff

/- Global `Nonempty` instance on `KappaOneStepExtension` when $M$ is nonempty. -/
/-- `FirstOrder.Language.KappaOneStepExtension` inherits `Nonempty` from $M$. -/
instance instNonemptyKappaOneStepExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Nonempty M] :
    Nonempty (L.KappaOneStepExtension κ M) :=
  (L.nonempty_kappaOneStepExtension_iff κ M).mpr ‹Nonempty M›

/- Global `Nontrivial` instance on `KappaOneStepExtension` when $M$ is nontrivial. -/
/-- `FirstOrder.Language.KappaOneStepExtension` inherits `Nontrivial` from $M$. -/
instance instNontrivialKappaOneStepExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M] [Nontrivial M] :
    Nontrivial (L.KappaOneStepExtension κ M) :=
  (L.kappaOneStepEmbedding κ M).injective.nontrivial

/-- **One-Step Directed $< \kappa$-Parameter $1$-Type Realization**: For every index type
$I$ in universe $\max(u, v, w)$ with $\#I < \kappa$, every tuple $a : I \to M$, and every directed
$1$-type $p$ over $a$ in $M$, `FirstOrder.Language.KappaOneStepExtension` realizes $p$ over the
image of $a$ under `FirstOrder.Language.kappaOneStepEmbedding`. -/
theorem exists_realize_kappaOneStepExtension_directed (L : Language.{u, v})
    (κ : Cardinal.{max u v w}) (M : Type (max u v w)) [L.Structure M]
    {I : Type (max u v w)} (hI : #I < κ) (a : I → M) (p : Set (L.Formula (I ⊕ Unit)))
    (hp : L.IsDirectedOneType a p) :
    ∃ c : L.KappaOneStepExtension κ M,
      ∀ φ ∈ p, φ.Realize (Sum.elim (L.kappaOneStepEmbedding κ M ∘ a) (fun _ : Unit ↦ c)) := by
  obtain ⟨S, ⟨eI⟩⟩ := exists_equiv_kappaSmallIdx hI
  let p' : Set (L.Formula (↥S.val ⊕ Unit)) := Formula.relabel (Sum.map eI id) '' p
  have hp' : L.IsDirectedOneType (a ∘ eI.symm) p' := hp.image_relabel eI
  obtain ⟨c, hc⟩ :=
    Classical.choose_spec
      (Classical.choose_spec (L.exists_bundled_elementaryEmbedding_realize_kappa κ M))
      S (a ∘ eI.symm) p' hp'
  refine ⟨c, fun φ hφ ↦ ?_⟩
  have hmem : Formula.relabel (Sum.map eI id) φ ∈ p' := ⟨φ, hφ, rfl⟩
  have hreal : (Formula.relabel (Sum.map eI id) φ).Realize
      (Sum.elim (L.kappaOneStepEmbedding κ M ∘ (a ∘ eI.symm)) (fun _ : Unit ↦ c)) :=
    hc _ hmem
  rw [Formula.realize_relabel] at hreal
  have hcomp :
      Sum.elim (L.kappaOneStepEmbedding κ M ∘ (a ∘ eI.symm)) (fun _ : Unit ↦ c) ∘
          Sum.map eI id =
        Sum.elim (L.kappaOneStepEmbedding κ M ∘ a) (fun _ : Unit ↦ c) :=
    funext fun
      | Sum.inl i => congrArg (L.kappaOneStepEmbedding κ M) (congrArg a (eI.symm_apply_apply i))
      | Sum.inr _ => rfl
  rwa [hcomp] at hreal

/-- **One-Step $< \kappa$-Parameter Partial $1$-Type Realization**: For every index type
$I$ in universe $\max(u, v, w)$ with $\#I < \kappa$, every tuple $a : I \to M$, and every finitely
satisfiable partial $1$-type $p$ (`FirstOrder.Language.IsFinitelySatisfiableOver`) over $a$ in $M$,
`FirstOrder.Language.KappaOneStepExtension` realizes $p$ over the image of $a$ under
`FirstOrder.Language.kappaOneStepEmbedding`. -/
theorem exists_realize_kappaOneStepExtension (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M]
    {I : Type (max u v w)} (hI : #I < κ) (a : I → M) (p : Set (L.Formula (I ⊕ Unit)))
    (hp : L.IsFinitelySatisfiableOver a p) :
    ∃ c : L.KappaOneStepExtension κ M,
      ∀ φ ∈ p, φ.Realize (Sum.elim (L.kappaOneStepEmbedding κ M ∘ a) (fun _ : Unit ↦ c)) := by
  obtain ⟨c, hc⟩ := L.exists_realize_kappaOneStepExtension_directed κ M hI a (conjClosure p)
    hp.isDirectedOneType_conjClosure
  exact ⟨c, forall_realize_conjClosure_iff.mp hc⟩

/-- Parameter-subset form of `FirstOrder.Language.exists_realize_kappaOneStepExtension`: every
finitely satisfiable partial $1$-type over a subset $A \subseteq M$ with $\#A < \kappa$ is
simultaneously realized in `FirstOrder.Language.KappaOneStepExtension`. -/
theorem exists_realize_kappaOneStepExtension_set (L : Language.{u, v}) (κ : Cardinal.{max u v w})
    (M : Type (max u v w)) [L.Structure M]
    {A : Set M} (hA : #A < κ) (p : Set (L.Formula (↥A ⊕ Unit)))
    (hp : L.IsFinitelySatisfiableOver (Subtype.val : ↥A → M) p) :
    ∃ c : L.KappaOneStepExtension κ M,
      ∀ φ ∈ p, φ.Realize (Sum.elim (L.kappaOneStepEmbedding κ M ∘ Subtype.val)
        (fun _ : Unit ↦ c)) :=
  L.exists_realize_kappaOneStepExtension κ M hA Subtype.val p hp

end FirstOrder.Language

end KappaOneStepExtension

section Witnesses

open FirstOrder Set

namespace FirstOrder.Language

/-- Formula $v \ne x_n$ in free variables $\mathbb{N} \oplus \mathrm{Unit}$ over
`FirstOrder.Language.empty`. -/
def natNeOneTypeFormula (n : ℕ) : Language.empty.Formula (ℕ ⊕ Unit) :=
  ((Term.var (Sum.inl (Sum.inr ()))) :
    Language.empty.Term ((ℕ ⊕ Unit) ⊕ Fin 0)).bdEqual
    (Term.var (Sum.inl (Sum.inl n))) |>.not

/-- Definitional unfolding of `FirstOrder.Language.natNeOneTypeFormula`. -/
lemma natNeOneTypeFormula_def (n : ℕ) :
    natNeOneTypeFormula n =
      (((Term.var (Sum.inl (Sum.inr ()))) :
        Language.empty.Term ((ℕ ⊕ Unit) ⊕ Fin 0)).bdEqual
        (Term.var (Sum.inl (Sum.inl n))) |>.not) :=
  rfl

/-- Realization of `FirstOrder.Language.natNeOneTypeFormula` $n$ at $(a, c)$ holds if and only if
$c \ne a(n)$. -/
@[simp]
theorem realize_natNeOneTypeFormula (n : ℕ) {M : Type*} [Language.empty.Structure M]
    (a : ℕ → M) (c : M) :
    (natNeOneTypeFormula n).Realize (Sum.elim a (fun _ : Unit ↦ c)) ↔ c ≠ a n := by
  simp [natNeOneTypeFormula, Formula.Realize]

/-- Over $\mathbb{N}$ in `FirstOrder.Language.empty`, the inequality family
$\{v \ne x_n \mid n \in \mathbb{N}\}$ is finitely satisfiable over
$\mathrm{id} : \mathbb{N} \to \mathbb{N}$. -/
theorem isFinitelySatisfiableOver_range_natNeOneTypeFormula :
    @IsFinitelySatisfiableOver Language.empty ℕ Language.emptyStructure ℕ Unit id
      (range natNeOneTypeFormula) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  rw [isFinitelySatisfiableOver_iff]
  intro s hs
  classical
  let idxOf : ∀ φ ∈ s, ℕ := fun φ hφ ↦ Classical.choose (hs hφ)
  let bound : ℕ := s.attach.sup (fun x ↦ idxOf x.val x.property) + 1
  refine ⟨fun _ : Unit ↦ bound, fun φ hφ ↦ ?_⟩
  have hspec : natNeOneTypeFormula (idxOf φ hφ) = φ := Classical.choose_spec (hs hφ)
  rw [← hspec, realize_natNeOneTypeFormula, id_eq]
  have hle : idxOf φ hφ ≤ s.attach.sup (fun x ↦ idxOf x.val x.property) :=
    Finset.le_sup (f := fun x : { ψ // ψ ∈ s } ↦ idxOf x.val x.property)
      (Finset.mem_attach s ⟨φ, hφ⟩)
  omega

/-- Positive `Nontrivial` witness for `FirstOrder.Language.IsFinitelySatisfiableOver`: in
$\mathbb{N}$ over `FirstOrder.Language.empty`, the inequality $1$-type
$\{v \ne x_n \mid n \in \mathbb{N}\}$ over $\mathrm{id} : \mathbb{N} \to \mathbb{N}$ is finitely
satisfiable even though it is omitted in $\mathbb{N}$ itself. -/
theorem exists_nontrivial_isFinitelySatisfiableOver_omitted :
    ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Nontrivial M) (a : ℕ → M)
      (p : Set (Language.empty.Formula (ℕ ⊕ Unit))),
      Language.empty.IsFinitelySatisfiableOver a p ∧
      ¬ ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  refine ⟨ℕ, Language.emptyStructure, inferInstance, id, range natNeOneTypeFormula,
    isFinitelySatisfiableOver_range_natNeOneTypeFormula, ?_⟩
  rintro ⟨c, hc⟩
  have hreal := hc (natNeOneTypeFormula c) (mem_range_self c)
  simp at hreal

/-- Negative `Nontrivial` witness for `FirstOrder.Language.IsFinitelySatisfiableOver`: over
$\mathbb{N}$ in `FirstOrder.Language.empty`, $\{\bot\}$ fails
`FirstOrder.Language.IsFinitelySatisfiableOver` over $\mathrm{id} : \mathbb{N} \to \mathbb{N}$. -/
theorem exists_nontrivial_not_isFinitelySatisfiableOver :
    ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Nontrivial M) (a : ℕ → M)
      (p : Set (Language.empty.Formula (ℕ ⊕ Unit))),
      ¬ Language.empty.IsFinitelySatisfiableOver a p := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  refine ⟨ℕ, Language.emptyStructure, inferInstance, id, {⊥}, ?_⟩
  rw [isFinitelySatisfiableOver_iff]
  intro h
  obtain ⟨x, hx⟩ := h {⊥} (by simp)
  exact hx ⊥ (Finset.mem_singleton_self ⊥)

/-- The formula type over $\mathbb{N} \oplus \mathrm{Unit}$ in `FirstOrder.Language.empty` is
`Nontrivial` since $\top \ne \bot$. -/
theorem nontrivial_emptyFormula_natSumUnit :
    Nontrivial (Language.empty.Formula (ℕ ⊕ Unit)) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  refine ⟨⊤, ⊥, fun h ↦ ?_⟩
  have htop : (⊤ : Language.empty.Formula (ℕ ⊕ Unit)).Realize (fun _ ↦ 0) := by simp
  rw [h] at htop
  exact htop

/-- Positive `Nontrivial` witness for `FirstOrder.Language.ConjClosure`: the binary conjunction
$(v \ne x_0) \sqcap (v \ne x_1)$ does not lie in $\{v \ne x_n \mid n \in \mathbb{N}\}$ yet belongs
to its `FirstOrder.Language.ConjClosure`. -/
theorem exists_nontrivial_conjClosure :
    ∃ (α : Type) (_ : Nontrivial α) (_ : Nontrivial (Language.empty.Formula α))
      (p : Set (Language.empty.Formula α)) (φ : Language.empty.Formula α),
      φ ∉ p ∧ Language.empty.ConjClosure p φ := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have hnontriv : Nontrivial (ℕ ⊕ Unit) :=
    ⟨Sum.inl 0, Sum.inl 1, fun h ↦ by injection h with h'; exact Nat.zero_ne_one h'⟩
  refine ⟨ℕ ⊕ Unit, hnontriv, nontrivial_emptyFormula_natSumUnit,
    range natNeOneTypeFormula, natNeOneTypeFormula 0 ⊓ natNeOneTypeFormula 1, ?_,
    ConjClosure.inf (ConjClosure.mem (mem_range_self 0)) (ConjClosure.mem (mem_range_self 1))⟩
  rintro ⟨n, hn⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hreal : (natNeOneTypeFormula 0).Realize (Sum.elim id (fun _ : Unit ↦ 1)) := by simp
    rw [hn] at hreal
    simp at hreal
  · have hreal : (natNeOneTypeFormula n).Realize (Sum.elim id (fun _ : Unit ↦ 0)) := by
      simp [Ne.symm hn0]
    rw [hn] at hreal
    simp at hreal

/-- Negative `Nontrivial` witness for `FirstOrder.Language.ConjClosure`: $\bot$ does not belong to
the `FirstOrder.Language.ConjClosure` of the nonempty finitely satisfiable set
$\{v \ne x_n \mid n \in \mathbb{N}\}$. -/
theorem exists_nontrivial_not_conjClosure :
    ∃ (α : Type) (_ : Nontrivial α) (_ : Nontrivial (Language.empty.Formula α))
      (p : Set (Language.empty.Formula α)) (φ : Language.empty.Formula α),
      p.Nonempty ∧ ¬ Language.empty.ConjClosure p φ := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have hnontriv : Nontrivial (ℕ ⊕ Unit) :=
    ⟨Sum.inl 0, Sum.inl 1, fun h ↦ by injection h with h'; exact Nat.zero_ne_one h'⟩
  refine ⟨ℕ ⊕ Unit, hnontriv, nontrivial_emptyFormula_natSumUnit,
    range natNeOneTypeFormula, ⊥, ⟨natNeOneTypeFormula 0, mem_range_self 0⟩, fun hbot ↦ ?_⟩
  obtain ⟨m, hm⟩ :=
    isFinitelySatisfiableOver_range_natNeOneTypeFormula.isDirectedOneType_conjClosure.exists_realize
      hbot
  exact hm

end FirstOrder.Language

end Witnesses
