module

public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import Mathlib.ModelTheory.Order

/-!
# Coordinate Interpretations, Variable Relabeling, and Iterated Quantifiers

This module formalizes $d$-dimensional coordinate interpretations and $\Delta$-to-$\Delta'$ formula
pullbacks (`FirstOrder.Language.CoordinateInterpretation`), variable relabeling
(`FirstOrder.Language.BoundedFormula.relabelVars`), closure of positive Boolean $L$-fragments under
finite list conjunctions (`FirstOrder.Language.BoundedFormula.listInf_mem_of_isFragment`), and
closure of the semantic prenex fragments `FirstOrder.Language.BoundedFormula.sigmaFragment` and
`FirstOrder.Language.BoundedFormula.piFragment` under Mathlib's iterated block quantifiers
`FirstOrder.Language.BoundedFormula.exs` and `FirstOrder.Language.BoundedFormula.alls`.

## Main declarations

- `FirstOrder.Language.CoordinateInterpretation`,
  `FirstOrder.Language.CoordinateInterpretation.IsSurjectiveOnDomain`,
  `FirstOrder.Language.CoordinateInterpretation.kernelSetoid`,
  `FirstOrder.Language.CoordinateInterpretation.quotientEquiv`,
  `FirstOrder.Language.CoordinateInterpretation.IsDeltaToDeltaInterpretation`,
  `FirstOrder.Language.CoordinateInterpretation.id`: coordinate interpretations, quotient
  bijections, and $\Delta$-to-$\Delta'$ formula pullbacks.
- `FirstOrder.Language.BoundedFormula.relabelVars`: variable relabeling of $0$-bound-arity bounded
  formulas into arbitrary bound arity.
- `FirstOrder.Language.BoundedFormula.listInf_mem_of_isFragment`,
  `FirstOrder.Language.BoundedFormula.exs_mem_sigmaFragment_succ`,
  `FirstOrder.Language.BoundedFormula.alls_mem_piFragment_succ`: closure of positive Boolean
  fragments under finite list conjunctions and of semantic $\Sigma_{n+1}$ and $\Pi_{n+1}$ fragments
  under iterated block quantifiers.
-/

@[expose] public section

section CoordinateInterpretations

/- Explicit universes `u`, `v`, `u'`, `v'`, `w`, and `w'` allow `L`, `L'`, `M`, and `N` to vary
in independent universe levels. -/
universe u v u' v' w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {M : Type w} {N : Type w'}
variable {α β : Type*} {d : ℕ}

/-- A $d$-dimensional *coordinate interpretation* of a carrier $N$ in an $L$-structure $M$,
consisting of a domain subset $D \subseteq M^d$ and a coordinate projection map $f : M^d \to N$. -/
@[ext]
structure CoordinateInterpretation (L : Language.{u, v}) (M : Type w) (N : Type w') (d : ℕ) where
  /-- The domain subset $D \subseteq M^d$ of the coordinate interpretation. -/
  domain : Set (Fin d → M)
  /-- The coordinate projection map $M^d \to N$. -/
  interpFun : (Fin d → M) → N

namespace CoordinateInterpretation

variable (I : L.CoordinateInterpretation M N d)

/-- A coordinate interpretation `I` is *surjective on its domain* if every element of $N$ is the
image under `I.interpFun` of some tuple in `I.domain`. -/
def IsSurjectiveOnDomain : Prop := ∀ b : N, ∃ x ∈ I.domain, I.interpFun x = b

/-- Unfolds `I.IsSurjectiveOnDomain` into surjectivity of `I.interpFun` on `I.domain`. -/
@[grind =]
lemma isSurjectiveOnDomain_iff :
    I.IsSurjectiveOnDomain ↔ ∀ b : N, ∃ x ∈ I.domain, I.interpFun x = b := Iff.rfl

/-- The kernel `Setoid` induced on `I.domain` by the coordinate map `I.interpFun`. -/
def kernelSetoid : Setoid I.domain := Setoid.ker (fun x : I.domain ↦ I.interpFun x.val)

/-- Definitional unfolding of `I.kernelSetoid`. -/
lemma kernelSetoid_def : I.kernelSetoid = Setoid.ker (fun x : I.domain ↦ I.interpFun x.val) := rfl

/-- Two domain tuples are related by `CoordinateInterpretation.kernelSetoid` if and only if they
have the same `interpFun` image. -/
@[simp, grind =]
lemma kernelSetoid_rel_iff (x y : I.domain) :
    I.kernelSetoid.r x y ↔ I.interpFun x.val = I.interpFun y.val := Iff.rfl

/-- The canonical bijection between `Quotient I.kernelSetoid` and $N$ induced by `I.interpFun`
when `I.IsSurjectiveOnDomain` holds. -/
noncomputable def quotientEquiv (hsurj : I.IsSurjectiveOnDomain) :
    Quotient I.kernelSetoid ≃ N :=
  Equiv.ofBijective (Quotient.lift (fun x : I.domain ↦ I.interpFun x.val) (fun _ _ hxy ↦ hxy))
    ⟨Quotient.ind₂ fun _ _ hxy ↦ Quotient.sound hxy,
     fun b ↦ by obtain ⟨x, hx, rfl⟩ := hsurj b; exact ⟨Quotient.mk I.kernelSetoid ⟨x, hx⟩, rfl⟩⟩

/-- `CoordinateInterpretation.quotientEquiv` maps the equivalence class of `x` to
`I.interpFun x.1`. -/
@[simp, grind =]
lemma quotientEquiv_apply (hsurj : I.IsSurjectiveOnDomain) (x : I.domain) :
    I.quotientEquiv hsurj (Quotient.mk I.kernelSetoid x) = I.interpFun x.val := rfl

/-- The inverse of `CoordinateInterpretation.quotientEquiv` maps `I.interpFun x.1` to the
equivalence class of `x`. -/
@[simp, grind =]
lemma quotientEquiv_symm_apply (hsurj : I.IsSurjectiveOnDomain) (x : I.domain) :
    (I.quotientEquiv hsurj).symm (I.interpFun x.val) = Quotient.mk I.kernelSetoid x :=
  (I.quotientEquiv hsurj).symm_apply_eq.mpr rfl

/-- Lifting `I.interpFun` along `I.kernelSetoid` is left-inverse to
`(I.quotientEquiv hsurj).symm`. -/
@[simp, grind =]
lemma lift_quotientEquiv_symm_apply (hsurj : I.IsSurjectiveOnDomain) (b : N) :
    Quotient.lift (fun x : I.domain ↦ I.interpFun x.val) (fun _ _ hxy ↦ hxy)
      ((I.quotientEquiv hsurj).symm b) = b := (I.quotientEquiv hsurj).apply_symm_apply b

/-- The canonical $1$-dimensional identity coordinate interpretation of an $L$-structure $M$. -/
def id (L : Language.{u, v}) (M : Type w) : L.CoordinateInterpretation M M 1 where
  domain := Set.univ
  interpFun x := x 0

/-- Definitional unfolding of `CoordinateInterpretation.id`. -/
lemma id_def (L : Language.{u, v}) (M : Type w) :
    CoordinateInterpretation.id L M = ⟨Set.univ, fun x ↦ x 0⟩ := rfl

/-- The domain of `CoordinateInterpretation.id` is `Set.univ`. -/
@[simp, grind =]
lemma id_domain (L : Language.{u, v}) (M : Type w) :
    (CoordinateInterpretation.id L M).domain = Set.univ := rfl

/-- `CoordinateInterpretation.id` evaluates a $1$-tuple at coordinate `0`. -/
@[simp, grind =]
lemma id_interpFun (L : Language.{u, v}) (M : Type w) (x : Fin 1 → M) :
    (CoordinateInterpretation.id L M).interpFun x = x 0 := rfl

/-- The identity coordinate interpretation `CoordinateInterpretation.id L M` is surjective on its
domain. -/
theorem isSurjectiveOnDomain_id : (CoordinateInterpretation.id L M).IsSurjectiveOnDomain :=
  fun b ↦ ⟨fun _ ↦ b, Set.mem_univ _, rfl⟩

/-- A coordinate interpretation into a nonempty carrier `N` whose domain is empty is not
surjective on its domain. -/
theorem not_isSurjectiveOnDomain_empty [Nonempty N] (f : (Fin d → M) → N) :
    ¬ (⟨∅, f⟩ : L.CoordinateInterpretation M N d).IsSurjectiveOnDomain := by
  obtain ⟨b⟩ := ‹Nonempty N›; rintro h; obtain ⟨_, hx, _⟩ := h b; exact hx

variable [L.Structure M] [L'.Structure N]

/-- A coordinate interpretation $I$ is a *$\Delta$-to-$\Delta'$ interpretation* between formula
sets `Δ` and `Δ'` if `I` is surjective on its domain and every formula in `Δ'` pulls back on
`I.domain` to a formula in `Δ` under parameter lifting. -/
def IsDeltaToDeltaInterpretation {γ : Type*}
    (Δ : Set (L.Formula ((α × Fin d) ⊕ γ))) (Δ' : Set (L'.Formula (α ⊕ β))) : Prop :=
  I.IsSurjectiveOnDomain ∧ ∀ φ ∈ Δ', ∃ φ_star ∈ Δ, ∀ b : β → N, ∃ c : γ → M,
    ∀ a : α → Fin d → M, (∀ x, a x ∈ I.domain) →
      (φ_star.Realize (Sum.elim (Function.uncurry a) c) ↔
        φ.Realize (Sum.elim (fun x ↦ I.interpFun (a x)) b))

/-- Unfolds `I.IsDeltaToDeltaInterpretation Δ Δ'`. -/
@[grind =]
lemma isDeltaToDeltaInterpretation_iff {γ : Type*}
    (Δ : Set (L.Formula ((α × Fin d) ⊕ γ))) (Δ' : Set (L'.Formula (α ⊕ β))) :
    I.IsDeltaToDeltaInterpretation Δ Δ' ↔
      I.IsSurjectiveOnDomain ∧ ∀ φ ∈ Δ', ∃ φ_star ∈ Δ, ∀ b : β → N, ∃ c : γ → M,
        ∀ a : α → Fin d → M, (∀ x, a x ∈ I.domain) →
          (φ_star.Realize (Sum.elim (Function.uncurry a) c) ↔
            φ.Realize (Sum.elim (fun x ↦ I.interpFun (a x)) b)) := Iff.rfl

/-- Criterion for `CoordinateInterpretation.IsDeltaToDeltaInterpretation` when parameter tuples
`b : β → N` are lifted coordinatewise to `b_lift : β → Fin d → M` in `I.domain`. -/
lemma IsDeltaToDeltaInterpretation.of_coordLift
    {Δ : Set (L.Formula ((α × Fin d) ⊕ (β × Fin d)))} {Δ' : Set (L'.Formula (α ⊕ β))}
    (hsurj : I.IsSurjectiveOnDomain)
    (htrans : ∀ φ ∈ Δ', ∃ φ_star ∈ Δ, ∀ (a : α → Fin d → M) (b : β → Fin d → M),
      (∀ x, a x ∈ I.domain) → (∀ y, b y ∈ I.domain) →
        (φ_star.Realize (Sum.elim (Function.uncurry a) (Function.uncurry b)) ↔
          φ.Realize (Sum.elim (fun x ↦ I.interpFun (a x)) (fun y ↦ I.interpFun (b y))))) :
    I.IsDeltaToDeltaInterpretation Δ Δ' := by
  refine ⟨hsurj, fun φ hφ ↦ ?_⟩
  obtain ⟨φ_star, hφ_star, hφ_iff⟩ := htrans φ hφ
  refine ⟨φ_star, hφ_star, fun b ↦ ?_⟩
  choose b_lift hb_dom hb_eq using fun y : β ↦ hsurj (b y)
  exact ⟨Function.uncurry b_lift, fun a ha ↦ by rw [hφ_iff a b_lift ha hb_dom, funext hb_eq]⟩

/-- The identity coordinate interpretation `CoordinateInterpretation.id L M` is a
$\Delta$-to-$\Delta'$ interpretation along `α ⊕ β → (α × Fin 1) ⊕ β`. -/
theorem isDeltaToDeltaInterpretation_id (Δ' : Set (L.Formula (α ⊕ β))) :
    (CoordinateInterpretation.id L M).IsDeltaToDeltaInterpretation
      {φ : L.Formula ((α × Fin 1) ⊕ β) | ∃ ψ ∈ Δ',
        φ = ψ.relabel (Sum.map (fun x : α ↦ (x, (0 : Fin 1))) (_root_.id : β → β))} Δ' := by
  refine ⟨isSurjectiveOnDomain_id, fun φ hφ ↦
    ⟨φ.relabel (Sum.map (fun x : α ↦ (x, (0 : Fin 1))) (_root_.id : β → β)),
      ⟨φ, hφ, rfl⟩, fun b ↦ ⟨b, fun a _ ↦ ?_⟩⟩⟩
  rw [Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (by ext (_ | _) <;> rfl))

/-- A coordinate interpretation into a nonempty structure `N` whose domain is empty is not a
$\Delta$-to-$\Delta'$ interpretation. -/
theorem not_isDeltaToDeltaInterpretation_empty [Nonempty N] (f : (Fin d → M) → N) {γ : Type*}
    (Δ : Set (L.Formula ((α × Fin d) ⊕ γ))) (Δ' : Set (L'.Formula (α ⊕ β))) :
    ¬ (⟨∅, f⟩ : L.CoordinateInterpretation M N d).IsDeltaToDeltaInterpretation Δ Δ' :=
  fun h ↦ not_isSurjectiveOnDomain_empty f h.1

end CoordinateInterpretation
end FirstOrder.Language
end CoordinateInterpretations

section OrderCoordinateWitnesses

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language.CoordinateInterpretation

attribute [local instance] Language.orderStructure

/-- On `(ℕ, ≤)` over `Language.order`, the two-dimensional coordinate interpretation with domain
`{x : Fin 2 → ℕ | x 0 ≤ x 1}` and first-coordinate projection is surjective on its domain. -/
theorem isSurjectiveOnDomain_nat_le :
    (⟨{x : Fin 2 → ℕ | x 0 ≤ x 1}, fun x ↦ x 0⟩ :
      Language.order.CoordinateInterpretation ℕ ℕ 2).IsSurjectiveOnDomain :=
  fun b ↦ ⟨fun _ ↦ b, Set.mem_ofPred.mpr le_rfl, rfl⟩

/-- On `(ℕ, ≤)` over `Language.order`, the two-dimensional coordinate interpretation with domain
`{x : Fin 2 → ℕ | 1 ≤ x 0}` and first-coordinate projection is not surjective on its domain. -/
theorem not_isSurjectiveOnDomain_nat_one_le :
    ¬ (⟨{x : Fin 2 → ℕ | 1 ≤ x 0}, fun x ↦ x 0⟩ :
      Language.order.CoordinateInterpretation ℕ ℕ 2).IsSurjectiveOnDomain :=
  fun h ↦ by obtain ⟨x, hx, hx0⟩ := h 0; dsimp at hx hx0; omega

/-- On `(ℕ, ≤)` over `Language.order`, the two-dimensional coordinate interpretation with domain
`{x : Fin 2 → ℕ | x 0 ≤ x 1}` and first-coordinate projection is a `Set.univ`-to-`Set.univ`
coordinate interpretation for all free-variable index types `α` and `β`. -/
theorem isDeltaToDeltaInterpretation_nat_le {α β : Type*} :
    (⟨{x : Fin 2 → ℕ | x 0 ≤ x 1}, fun x ↦ x 0⟩ :
      Language.order.CoordinateInterpretation ℕ ℕ 2).IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.order.Formula ((α × Fin 2) ⊕ (β × Fin 2))))
      (Set.univ : Set (Language.order.Formula (α ⊕ β))) := by
  refine IsDeltaToDeltaInterpretation.of_coordLift _ isSurjectiveOnDomain_nat_le fun φ _ ↦ ?_
  refine ⟨φ.relabel (Sum.map (fun x : α ↦ (x, (0 : Fin 2))) (fun y : β ↦ (y, (0 : Fin 2)))),
    Set.mem_univ _, fun a b _ _ ↦ ?_⟩
  rw [Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (by ext (_ | _) <;> rfl))

/-- On `(ℕ, ≤)` over `Language.order`, the two-dimensional coordinate interpretation with domain
`{x : Fin 2 → ℕ | 1 ≤ x 0}` and first-coordinate projection is not a $\Delta$-to-$\Delta'$
interpretation for any formula sets `Δ` and `Δ'`. -/
theorem not_isDeltaToDeltaInterpretation_nat_one_le {α β γ : Type*}
    (Δ : Set (Language.order.Formula ((α × Fin 2) ⊕ γ)))
    (Δ' : Set (Language.order.Formula (α ⊕ β))) :
    ¬ (⟨{x : Fin 2 → ℕ | 1 ≤ x 0}, fun x ↦ x 0⟩ :
      Language.order.CoordinateInterpretation ℕ ℕ 2).IsDeltaToDeltaInterpretation Δ Δ' :=
  fun h ↦ not_isSurjectiveOnDomain_nat_one_le h.1

/-- Positive non-vacuity witness for `CoordinateInterpretation.IsSurjectiveOnDomain` on a
nontrivial carrier. -/
theorem exists_nontrivial_isSurjectiveOnDomain :
    ∃ (M : Type) (_ : Nontrivial M) (I : Language.order.CoordinateInterpretation M M 2),
      I.IsSurjectiveOnDomain :=
  ⟨ℕ, inferInstance, _, isSurjectiveOnDomain_nat_le⟩

/-- Negative non-tautology witness for `CoordinateInterpretation.IsSurjectiveOnDomain` on a
nontrivial carrier. -/
theorem exists_nontrivial_not_isSurjectiveOnDomain :
    ∃ (M : Type) (_ : Nontrivial M) (I : Language.order.CoordinateInterpretation M M 2),
      ¬ I.IsSurjectiveOnDomain :=
  ⟨ℕ, inferInstance, _, not_isSurjectiveOnDomain_nat_one_le⟩

/-- Positive non-vacuity witness for `CoordinateInterpretation.IsDeltaToDeltaInterpretation` on a
nontrivial ordered structure. -/
theorem exists_nontrivial_isDeltaToDeltaInterpretation :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.order.Structure M)
      (I : Language.order.CoordinateInterpretation M M 2)
      (Δ : Set (Language.order.Formula ((ℕ × Fin 2) ⊕ (ℕ × Fin 2))))
      (Δ' : Set (Language.order.Formula (ℕ ⊕ ℕ))),
      I.IsDeltaToDeltaInterpretation Δ Δ' :=
  ⟨ℕ, inferInstance, inferInstance, _, Set.univ, Set.univ, isDeltaToDeltaInterpretation_nat_le⟩

/-- Negative non-tautology witness for `CoordinateInterpretation.IsDeltaToDeltaInterpretation` on
a nontrivial ordered structure. -/
theorem exists_nontrivial_not_isDeltaToDeltaInterpretation :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.order.Structure M)
      (I : Language.order.CoordinateInterpretation M M 2)
      (Δ : Set (Language.order.Formula ((ℕ × Fin 2) ⊕ (ℕ × Fin 2))))
      (Δ' : Set (Language.order.Formula (ℕ ⊕ ℕ))),
      ¬ I.IsDeltaToDeltaInterpretation Δ Δ' :=
  ⟨ℕ, inferInstance, inferInstance, _, Set.univ, Set.univ,
    not_isDeltaToDeltaInterpretation_nat_one_le Set.univ Set.univ⟩

end FirstOrder.Language.CoordinateInterpretation

end OrderCoordinateWitnesses

section RelabelVarsAndIteratedQuantifiersSyntax

/- Explicit universes `u`, `v`, and `u'` allow `L` and `α` to vary independently. -/
universe u v u'

namespace FirstOrder.Language.BoundedFormula

variable {L : Language.{u, v}} {α : Type u'} {δ : Type*} {k n : ℕ}

/-- Relabels an $L$-formula `φ : L.BoundedFormula δ 0` into `L.BoundedFormula α k` along
`g : δ → α ⊕ Fin k`. -/
def relabelVars (g : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0) : L.BoundedFormula α k :=
  (φ.relabel g).castLE (Nat.add_zero k).le

/-- Definitional unfolding of `BoundedFormula.relabelVars`. -/
lemma relabelVars_def (g : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0) :
    relabelVars g φ = (φ.relabel g).castLE (Nat.add_zero k).le := rfl

/-- Relabeling `falsum` via `relabelVars` returns `falsum`. -/
@[simp, grind =]
lemma relabelVars_falsum (g : δ → α ⊕ Fin k) :
    relabelVars g (falsum : L.BoundedFormula δ 0) = falsum := rfl

/-- Relabeling `⊥` via `relabelVars` returns `⊥`. -/
@[simp, grind =]
lemma relabelVars_bot (g : δ → α ⊕ Fin k) :
    relabelVars g (⊥ : L.BoundedFormula δ 0) = ⊥ := rfl

/-- Relabeling `⊤` via `relabelVars` returns `⊤`. -/
@[simp, grind =]
lemma relabelVars_top (g : δ → α ⊕ Fin k) :
    relabelVars g (⊤ : L.BoundedFormula δ 0) = ⊤ := rfl

/-- Relabeling an implication via `relabelVars` distributes over `BoundedFormula.imp`. -/
@[simp, grind =]
lemma relabelVars_imp (g : δ → α ⊕ Fin k) (φ ψ : L.BoundedFormula δ 0) :
    relabelVars g (φ.imp ψ) = (relabelVars g φ).imp (relabelVars g ψ) := rfl

/-- Relabeling a negation via `relabelVars` commutes with `BoundedFormula.not`. -/
@[simp, grind =]
lemma relabelVars_not (g : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0) :
    relabelVars g φ.not = (relabelVars g φ).not := rfl

/-- Relabeling a conjunction via `relabelVars` distributes over `· ⊓ ·`. -/
@[simp, grind =]
lemma relabelVars_inf (g : δ → α ⊕ Fin k) (φ ψ : L.BoundedFormula δ 0) :
    relabelVars g (φ ⊓ ψ) = relabelVars g φ ⊓ relabelVars g ψ := rfl

/-- Relabeling a disjunction via `relabelVars` distributes over `· ⊔ ·`. -/
@[simp, grind =]
lemma relabelVars_sup (g : δ → α ⊕ Fin k) (φ ψ : L.BoundedFormula δ 0) :
    relabelVars g (φ ⊔ ψ) = relabelVars g φ ⊔ relabelVars g ψ := rfl

/-- Relabeling along `Sum.inl : α → α ⊕ Fin 0` is the identity on `L.BoundedFormula α 0`. -/
@[simp, grind =]
lemma relabelVars_inl (φ : L.BoundedFormula α 0) :
    relabelVars (Sum.inl : α → α ⊕ Fin 0) φ = φ := by
  simp [relabelVars]

/-- Variable relabeling via `BoundedFormula.relabelVars` preserves quantifier-free formulas
(`BoundedFormula.IsQF`). -/
lemma IsQF.relabelVars {g : δ → α ⊕ Fin k} {φ : L.BoundedFormula δ 0} (h : φ.IsQF) :
    (relabelVars g φ).IsQF := (h.relabel g).castLE

/-- Variable relabeling via `BoundedFormula.relabelVars` preserves syntactic $\Sigma_n$ formulas
(`BoundedFormula.IsSigma n`). -/
lemma IsSigma.relabelVars {g : δ → α ⊕ Fin k} {φ : L.BoundedFormula δ 0} (h : IsSigma n φ) :
    IsSigma n (relabelVars g φ) := (h.relabel g).castLE

/-- Variable relabeling via `BoundedFormula.relabelVars` preserves syntactic $\Pi_n$ formulas
(`BoundedFormula.IsPi n`). -/
lemma IsPi.relabelVars {g : δ → α ⊕ Fin k} {φ : L.BoundedFormula δ 0} (h : IsPi n φ) :
    IsPi n (relabelVars g φ) := (h.relabel g).castLE

/-- Every positive Boolean $L$-fragment (`BoundedFormula.IsFragment`) is closed under finite list
conjunctions (`BoundedFormula.listInf`). -/
lemma listInf_mem_of_isFragment {Δ : Set (L.BoundedFormula α k)} (hΔ : IsFragment Δ)
    {fs : List (L.BoundedFormula α k)} (hfs : ∀ φ ∈ fs, φ ∈ Δ) : listInf fs ∈ Δ := by
  induction fs with
  | nil => rw [listInf_nil]; exact hΔ.top_mem
  | cons φ fs ih =>
    rw [listInf_cons]
    exact hΔ.inf_mem (hfs φ List.mem_cons_self) (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

end FirstOrder.Language.BoundedFormula
end RelabelVarsAndIteratedQuantifiersSyntax

section RelabelVarsAndIteratedQuantifiersSemantics

/- Explicit universes `u`, `v`, `u'`, and `w` allow `L`, `M`, and `α` to vary independently. -/
universe u v u' w

namespace FirstOrder.Language
namespace BoundedFormula

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {α : Type u'} {δ : Type*} {k n : ℕ}

/-- Realizing `relabelVars g φ` at `(v, xs)` is equivalent to realizing `φ` at
`(Sum.elim v xs ∘ g, default)`. -/
@[simp, grind =]
theorem realize_relabelVars (g : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0)
    (v : α → M) (xs : Fin k → M) :
    (relabelVars g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) default := by
  rw [relabelVars, realize_castLE_of_eq (Nat.add_zero k), realize_relabel,
    Subsingleton.elim ((xs ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.natAdd k) default]
  exact iff_of_eq (congrArg (φ.Realize · default) (by ext x; cases g x <;> rfl))

/-- Iterated existential quantification `BoundedFormula.exs` preserves membership in the semantic
fragment `BoundedFormula.sigmaFragment M α _ (n + 1)`. -/
lemma exs_mem_sigmaFragment_succ {r : ℕ} {φ : L.BoundedFormula α r}
    (h : φ ∈ sigmaFragment M α r (n + 1)) : φ.exs ∈ sigmaFragment M α 0 (n + 1) := by
  induction r with
  | zero => exact h
  | succ _ ih => exact ih (ex_mem_sigmaFragment_succ h)

/-- Iterated universal quantification `BoundedFormula.alls` preserves membership in the semantic
fragment `BoundedFormula.piFragment M α _ (n + 1)`. -/
lemma alls_mem_piFragment_succ {r : ℕ} {φ : L.BoundedFormula α r}
    (h : φ ∈ piFragment M α r (n + 1)) : φ.alls ∈ piFragment M α 0 (n + 1) := by
  induction r with
  | zero => exact h
  | succ _ ih => exact ih (all_mem_piFragment_succ h)

end BoundedFormula
end FirstOrder.Language
end RelabelVarsAndIteratedQuantifiersSemantics
