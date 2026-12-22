module

public import PaperLib.ModelTheory.Interpretation.InterpretationComposition
public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation

import TauCeti.ModelTheory.Syntax

/-!
# Coordinate and Syntactic Interpretation Bridges

This module connects parameterized model-theoretic interpretations
(`FirstOrder.Language.Interpretation`) with coordinate interpretations
(`FirstOrder.Language.CoordinateInterpretation`) and multi-dimensional and one-dimensional
syntactic interpretations (`FirstOrder.Language.SyntacticInterpretationD`,
`FirstOrder.Language.SyntacticInterpretation`). Every parameterized interpretation into a nonempty
target structure projects to a domain-surjective coordinate interpretation with matching kernel
setoid and quotient bijection. Conversely, every semantic syntactic interpretation over a
constant-expanded language `L₂[[A]]` induces a parameterized interpretation via
`FirstOrder.Language.Interpretation.ofAtomic`, with a canonical quotient comparison equivalence in
dimension `1`. Pushing defining formulas along `FirstOrder.Language.lhomWithConstants` lifts
parameter-free syntactic interpretations to `L₂[[A]]`, yielding parameter-free interpretations over
`∅` and ring-quotient interpretability witnesses from `ZMod 9` onto `ZMod 3`.

## Main declarations

- `FirstOrder.Language.Interpretation.toCoordinateInterpretation`,
  `FirstOrder.Language.Interpretation.isSurjectiveOnDomain_toCoordinateInterpretation`,
  `FirstOrder.Language.Interpretation.kernelSetoid_toCoordinateInterpretation_iff`,
  `FirstOrder.Language.Interpretation.quotientEquiv_toCoordinateInterpretation_mk`: projection from
  parameterized interpretations to coordinate interpretations.
- `FirstOrder.Language.SyntacticInterpretationD.toInterpretationEquivFormula`,
  `FirstOrder.Language.SyntacticInterpretationD.toInterpretationFunFormula`,
  `FirstOrder.Language.SyntacticInterpretationD.Interprets.toInterpretation`,
  `FirstOrder.Language.SyntacticInterpretation.interprets_toSyntacticInterpretationD_iff`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.toInterpretation`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.toInterpretationQuotientEquiv`: bridges
  from multi-dimensional and one-dimensional syntactic interpretations to parameterized
  interpretations and quotient equivalences.
- `FirstOrder.Language.LHom.onBoundedFormula_castLE`,
  `FirstOrder.Language.LHom.onBoundedFormula_relabel`,
  `FirstOrder.Language.LHom.onBoundedFormula_relabelVars`: compatibility of language homomorphisms
  with bounded-variable casting and variable relabeling on bounded formulas.
- `FirstOrder.Language.SyntacticInterpretationD.withConstants`,
  `FirstOrder.Language.SyntacticInterpretation.withConstants`,
  `FirstOrder.Language.SyntacticInterpretationD.interprets_withConstants_iff`,
  `FirstOrder.Language.SyntacticInterpretation.interprets_withConstants_iff`,
  `FirstOrder.Language.SyntacticInterpretationD.Interprets.toEmptyInterpretation`,
  `FirstOrder.Language.SyntacticInterpretation.Interprets.toEmptyInterpretation`: constant-expansion
  lifts and induced parameter-free interpretations over `∅`.
- `FirstOrder.Language.not_injective_toEmptyInterpretation_zmod_nine_three`,
  `FirstOrder.Language.emptyInterpretable_zmod_three_zmod_nine`,
  `FirstOrder.Language.isInterpretableIn_empty_zmod_three_zmod_nine`,
  `FirstOrder.Language.interpretable_zmod_three_zmod_nine`: non-injective ring-quotient
  interpretability witnesses of `ZMod 3` in `ZMod 9`.
-/

@[expose] public section

section SyntacticBridgeFormulas

/- Explicit universes `u₁, v₁, u₂, v₂` allow the languages `L₁` and `L₂` to vary in independent
universe levels. -/
universe u₁ v₁ u₂ v₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- Relabeled equality formula on `Fin d ⊕ Fin d` associated to a $d$-dimensional syntactic
interpretation `S : L₂.SyntacticInterpretationD L₁ d`. -/
def SyntacticInterpretationD.toInterpretationEquivFormula {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : L₂.Formula (Fin d ⊕ Fin d) :=
  Formula.relabel
    (fun p : Fin 2 × Fin d ↦
      Fin.cases (motive := fun _ ↦ Fin d ⊕ Fin d) (Sum.inl p.2) (fun _ ↦ Sum.inr p.2) p.1)
    S.eqFormula

/-- Definitional unfolding of `SyntacticInterpretationD.toInterpretationEquivFormula`. -/
theorem SyntacticInterpretationD.toInterpretationEquivFormula_def {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) :
    S.toInterpretationEquivFormula =
      Formula.relabel
        (fun p : Fin 2 × Fin d ↦
          Fin.cases (motive := fun _ ↦ Fin d ⊕ Fin d) (Sum.inl p.2) (fun _ ↦ Sum.inr p.2) p.1)
        S.eqFormula := rfl

/-- Relabeled function-graph formula on `(Fin l × Fin d) ⊕ Fin d` associated to a $d$-dimensional
syntactic interpretation `S : L₂.SyntacticInterpretationD L₁ d`. -/
def SyntacticInterpretationD.toInterpretationFunFormula {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {l : ℕ} (f : L₁.Functions l) :
    L₂.Formula ((Fin l × Fin d) ⊕ Fin d) :=
  Formula.relabel
    (fun p : (Fin l ⊕ Fin 1) × Fin d ↦
      Sum.elim (fun i : Fin l ↦ (Sum.inl (i, p.2) : (Fin l × Fin d) ⊕ Fin d))
        (fun _ : Fin 1 ↦ Sum.inr p.2) p.1)
    (S.funFormula f)

/-- Definitional unfolding of `SyntacticInterpretationD.toInterpretationFunFormula`. -/
theorem SyntacticInterpretationD.toInterpretationFunFormula_def {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {l : ℕ} (f : L₁.Functions l) :
    S.toInterpretationFunFormula f =
      Formula.relabel
        (fun p : (Fin l ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i : Fin l ↦ (Sum.inl (i, p.2) : (Fin l × Fin d) ⊕ Fin d))
            (fun _ : Fin 1 ↦ Sum.inr p.2) p.1)
        (S.funFormula f) := rfl

end FirstOrder.Language

end SyntacticBridgeFormulas

section CoordinateAndSyntacticBridges

/- Explicit universes `u₁, v₁, u₂, v₂, w₁, w₂` allow the languages `L₁` and `L₂` and the structure
carriers `N` and `M` to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ w₁ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M] {A : Set M}

/-- Projects a parameterized first-order interpretation `I : Interpretation L₁ N L₂ M A` into a
nonempty target structure `N` to a $d$-dimensional `CoordinateInterpretation` over the constant
expansion `L₂[[A]]`. -/
noncomputable def Interpretation.toCoordinateInterpretation
    (I : Interpretation L₁ N L₂ M A) [Nonempty N] :
    L₂[[A]].CoordinateInterpretation M N I.dim where
  domain := I.domain
  interpFun x := by
    classical
    exact if hx : I.domainFormula.Realize x then I.coord ⟨x, hx⟩ else Classical.arbitrary N

/-- Definitional unfolding of `Interpretation.toCoordinateInterpretation`. -/
theorem Interpretation.toCoordinateInterpretation_def
    (I : Interpretation L₁ N L₂ M A) [Nonempty N] :
    I.toCoordinateInterpretation =
      { domain := I.domain
        interpFun := fun x ↦ by
          classical
          exact if hx : I.domainFormula.Realize x then I.coord ⟨x, hx⟩
            else Classical.arbitrary N } := rfl

/-- The domain of `I.toCoordinateInterpretation` equals `I.domain`. -/
@[simp, grind =]
theorem Interpretation.toCoordinateInterpretation_domain
    (I : Interpretation L₁ N L₂ M A) [Nonempty N] :
    I.toCoordinateInterpretation.domain = I.domain := rfl

/-- On any tuple `x` realizing `I.domainFormula`, `I.toCoordinateInterpretation.interpFun x` agrees
with `I.coord ⟨x, hx⟩`. -/
@[simp, grind =]
theorem Interpretation.toCoordinateInterpretation_interpFun_of_mem
    (I : Interpretation L₁ N L₂ M A) [Nonempty N] {x : Fin I.dim → M}
    (hx : I.domainFormula.Realize x) :
    I.toCoordinateInterpretation.interpFun x = I.coord ⟨x, hx⟩ := by
  simp [Interpretation.toCoordinateInterpretation, hx]

/-- Outside the domain of `I`, `I.toCoordinateInterpretation.interpFun x` evaluates to
`Classical.arbitrary N`. -/
@[simp, grind =]
theorem Interpretation.toCoordinateInterpretation_interpFun_of_not_mem
    (I : Interpretation L₁ N L₂ M A) [Nonempty N] {x : Fin I.dim → M}
    (hx : ¬ I.domainFormula.Realize x) :
    I.toCoordinateInterpretation.interpFun x = Classical.arbitrary N := by
  simp [Interpretation.toCoordinateInterpretation, hx]

/-- For any `I : Interpretation L₁ N L₂ M A` with `[Nonempty N]`, the projected coordinate
interpretation `I.toCoordinateInterpretation` is surjective on its domain. -/
theorem Interpretation.isSurjectiveOnDomain_toCoordinateInterpretation
    (I : Interpretation L₁ N L₂ M A) [Nonempty N] :
    I.toCoordinateInterpretation.IsSurjectiveOnDomain := by
  rw [CoordinateInterpretation.isSurjectiveOnDomain_iff]
  intro b
  obtain ⟨⟨x, hx⟩, rfl⟩ := I.surjective_coord b
  exact ⟨x, (I.mem_domain_iff x).mpr hx, I.toCoordinateInterpretation_interpFun_of_mem hx⟩

/-- On `I.domain`, the kernel `Setoid` of `I.toCoordinateInterpretation` coincides with
`I.equivSetoid`. -/
@[simp, grind =]
theorem Interpretation.kernelSetoid_toCoordinateInterpretation_iff
    (I : Interpretation L₁ N L₂ M A) [Nonempty N]
    (x y : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    I.toCoordinateInterpretation.kernelSetoid.r ⟨x.val, (I.mem_domain_iff x.val).mpr x.property⟩
        ⟨y.val, (I.mem_domain_iff y.val).mpr y.property⟩ ↔
      I.equivSetoid.r x y := by
  rw [CoordinateInterpretation.kernelSetoid_rel_iff,
    I.toCoordinateInterpretation_interpFun_of_mem x.property,
    I.toCoordinateInterpretation_interpFun_of_mem y.property, I.equivSetoid_rel_iff]

/-- Compatibility of `CoordinateInterpretation.quotientEquiv` on `I.toCoordinateInterpretation`
with `I.quotientEquiv` on any domain representative `x`. -/
@[simp, grind =]
theorem Interpretation.quotientEquiv_toCoordinateInterpretation_mk
    (I : Interpretation L₁ N L₂ M A) [Nonempty N]
    (x : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    I.toCoordinateInterpretation.quotientEquiv I.isSurjectiveOnDomain_toCoordinateInterpretation
      (Quotient.mk I.toCoordinateInterpretation.kernelSetoid
        ⟨x.val, (I.mem_domain_iff x.val).mpr x.property⟩) =
      I.quotientEquiv (Quotient.mk I.equivSetoid x) := by
  rw [CoordinateInterpretation.quotientEquiv_apply,
    I.toCoordinateInterpretation_interpFun_of_mem x.property, I.quotientEquiv_mk]

/-- Surjectivity onto `N` of the coordinate map on `{x // Formula.Realize S.domFormula x}` induced
by a $d$-dimensional semantic syntactic interpretation `hS : S.Interprets M N π`. -/
theorem SyntacticInterpretationD.Interprets.surjective_toInterpretationCoord {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) :
    Function.Surjective (fun x : {x : Fin d → M // Formula.Realize S.domFormula x} ↦ π x.val) := by
  intro b
  obtain ⟨x, hx, rfl⟩ := hS.surjOn_dom b
  exact ⟨⟨x, (S.mem_domSet_iff x).mp hx⟩, rfl⟩

/-- Kernel compatibility of `S.toInterpretationEquivFormula` for a $d$-dimensional semantic
syntactic interpretation `hS : S.Interprets M N π`. -/
theorem SyntacticInterpretationD.Interprets.realize_toInterpretationEquivFormula_iff {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) (x y : {x : Fin d → M // Formula.Realize S.domFormula x}) :
    S.toInterpretationEquivFormula.Realize (Sum.elim x.val y.val) ↔ π x.val = π y.val := by
  rw [SyntacticInterpretationD.toInterpretationEquivFormula_def, Formula.realize_relabel,
    show Sum.elim x.val y.val ∘ (fun p : Fin 2 × Fin d ↦
        Fin.cases (motive := fun _ ↦ Fin d ⊕ Fin d) (Sum.inl p.2) (fun _ ↦ Sum.inr p.2) p.1) =
      Function.uncurry (Fin.cases x.val (fun _ ↦ y.val)) by
      ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i]
  exact hS.eqFormula_iff ((S.mem_domSet_iff x.val).mpr x.property)
      ((S.mem_domSet_iff y.val).mpr y.property)

/-- Function-graph compatibility of `S.toInterpretationFunFormula` for a $d$-dimensional semantic
syntactic interpretation `hS : S.Interprets M N π`. -/
theorem SyntacticInterpretationD.Interprets.realize_toInterpretationFunFormula_iff {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) {l : ℕ} (f : L₁.Functions l)
    (x : Fin l → {v : Fin d → M // Formula.Realize S.domFormula v})
    (y : {v : Fin d → M // Formula.Realize S.domFormula v}) :
    (S.toInterpretationFunFormula f).Realize
      (Sum.elim (fun p : Fin l × Fin d ↦ (x p.1).val p.2) y.val) ↔
      Structure.funMap f (fun i ↦ π (x i).val) = π y.val := by
  rw [SyntacticInterpretationD.toInterpretationFunFormula_def, Formula.realize_relabel,
    show Sum.elim (fun p : Fin l × Fin d ↦ (x p.1).val p.2) y.val ∘
        (fun p : (Fin l ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i : Fin l ↦ (Sum.inl (i, p.2) : (Fin l × Fin d) ⊕ Fin d))
            (fun _ : Fin 1 ↦ Sum.inr p.2) p.1) =
      Function.uncurry (Sum.elim (fun i : Fin l ↦ (x i).val) (fun _ : Fin 1 ↦ y.val)) by
      ext ⟨_ | k, _⟩
      · rfl
      · cases Subsingleton.elim k 0; rfl]
  exact hS.funFormula_iff f (fun i ↦ (x i).val) y.val
    (fun i ↦ (S.mem_domSet_iff (x i).val).mpr (x i).property)
        ((S.mem_domSet_iff y.val).mpr y.property)

/-- Constructs a parameterized `Interpretation L₁ N L₂ M A` directly from a $d$-dimensional
semantic syntactic interpretation `hS : S.Interprets M N π` over `L₂[[A]]` via
`Interpretation.ofAtomic`. -/
noncomputable def SyntacticInterpretationD.Interprets.toInterpretation {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) : Interpretation L₁ N L₂ M A :=
  Interpretation.ofAtomic d S.domFormula S.toInterpretationEquivFormula
    (fun x ↦ π x.val)
    hS.surjective_toInterpretationCoord
    hS.realize_toInterpretationEquivFormula_iff
    (fun f ↦ S.toInterpretationFunFormula f)
    (fun f x y ↦ hS.realize_toInterpretationFunFormula_iff f x y)
    (fun R ↦ S.relFormula R)
    (fun R x ↦ hS.relFormula_iff R (fun i ↦ (x i).val)
      (fun i ↦ (S.mem_domSet_iff (x i).val).mpr (x i).property))

/-- Definitional unfolding of `SyntacticInterpretationD.Interprets.toInterpretation`. -/
theorem SyntacticInterpretationD.Interprets.toInterpretation_def {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) :
    hS.toInterpretation =
      Interpretation.ofAtomic d S.domFormula S.toInterpretationEquivFormula
        (fun x ↦ π x.val)
        hS.surjective_toInterpretationCoord
        hS.realize_toInterpretationEquivFormula_iff
        (fun f ↦ S.toInterpretationFunFormula f)
        (fun f x y ↦ hS.realize_toInterpretationFunFormula_iff f x y)
        (fun R ↦ S.relFormula R)
        (fun R x ↦ hS.relFormula_iff R (fun i ↦ (x i).val)
          (fun i ↦ (S.mem_domSet_iff (x i).val).mpr (x i).property)) := rfl

/-- The tuple dimension of `hS.toInterpretation` is `d`. -/
@[simp, grind =]
theorem SyntacticInterpretationD.Interprets.toInterpretation_dim {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) : hS.toInterpretation.dim = d := rfl

/-- The domain formula of `hS.toInterpretation` is `S.domFormula`. -/
@[simp, grind =]
theorem SyntacticInterpretationD.Interprets.toInterpretation_domainFormula {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) : hS.toInterpretation.domainFormula = S.domFormula := rfl

/-- The coordinate map of `hS.toInterpretation` applies `π` to the underlying tuple. -/
@[simp, grind =]
theorem SyntacticInterpretationD.Interprets.toInterpretation_coord {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) (x : {x : Fin d → M // Formula.Realize S.domFormula x}) :
    hS.toInterpretation.coord x = π x.val := rfl

/-- Membership in `hS.toInterpretation.domain` is equivalent to membership in `S.domSet M`. -/
@[simp, grind =]
theorem SyntacticInterpretationD.Interprets.mem_toInterpretation_domain_iff {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) (x : Fin d → M) :
    x ∈ hS.toInterpretation.domain ↔ x ∈ S.domSet M :=
  (hS.toInterpretation.mem_domain_iff x).trans (S.mem_domSet_iff x).symm

/-- Two domain tuples are related by `hS.toInterpretation.equivSetoid` if and only if they have the
same image under `π`. -/
theorem SyntacticInterpretationD.Interprets.toInterpretation_equivSetoid_rel_iff {d : ℕ}
    {S : L₂[[A]].SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π)
    (x y : {x : Fin d → M // Formula.Realize S.domFormula x}) :
    (hS.toInterpretation.equivSetoid).r x y ↔ π x.val = π y.val :=
  hS.toInterpretation.equivSetoid_rel_iff x y

/-- A $1$-dimensional syntactic interpretation `S` interprets `N` inside `M` along `π` if and only
if its $1$-dimensional multi-dimensional embedding `S.toSyntacticInterpretationD` interprets `N`
inside `M` along `fun x ↦ π (x 0)`. -/
theorem SyntacticInterpretation.interprets_toSyntacticInterpretationD_iff
    (S : L₂.SyntacticInterpretation L₁) (π : M → N) :
    S.toSyntacticInterpretationD.Interprets M N (fun x ↦ π (x 0)) ↔ S.Interprets M N π := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ hS.interprets_toSyntacticInterpretationD⟩
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ?_, fun ha₁ ha₂ ↦ ?_, fun f zs y hzs hy ↦ ?_, fun R zs hzs ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hS.surjOn_dom b
    exact ⟨x 0, (S.mem_toSyntacticInterpretationD_domSet_iff x).mp hx, rfl⟩
  · have h := hS.eqFormula_iff (a₁ := fun _ ↦ _) (a₂ := fun _ ↦ _)
      ((S.mem_toSyntacticInterpretationD_domSet_iff _).mpr ha₁)
      ((S.mem_toSyntacticInterpretationD_domSet_iff _).mpr ha₂)
    rw [SyntacticInterpretation.toSyntacticInterpretationD_eqFormula,
      BoundedFormula.realize_relabelVars] at h
    refine (iff_of_eq (congrArg (fun u ↦ S.eqFormula.Realize u default) ?_)).trans h
    ext i; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
  · have h := hS.funFormula_iff f (fun i _ ↦ zs i) (fun _ ↦ y)
      (fun i ↦ (S.mem_toSyntacticInterpretationD_domSet_iff _).mpr (hzs i))
      ((S.mem_toSyntacticInterpretationD_domSet_iff _).mpr hy)
    rw [SyntacticInterpretation.toSyntacticInterpretationD_funFormula,
      BoundedFormula.realize_relabelVars] at h
    refine (iff_of_eq (congrArg (fun u ↦ (S.funFormula f).Realize u default) ?_)).trans h
    ext (_ | k)
    · rfl
    · cases Subsingleton.elim k 0; rfl
  · have h := hS.relFormula_iff R (fun i _ ↦ zs i)
      (fun i ↦ (S.mem_toSyntacticInterpretationD_domSet_iff _).mpr (hzs i))
    rwa [SyntacticInterpretation.toSyntacticInterpretationD_relFormula,
      BoundedFormula.realize_relabelVars] at h

/-- Constructs a $1$-dimensional parameterized `Interpretation L₁ N L₂ M A` from a $1$-dimensional
semantic syntactic interpretation `hS : S.Interprets M N π` over `L₂[[A]]`. -/
noncomputable def SyntacticInterpretation.Interprets.toInterpretation
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) : Interpretation L₁ N L₂ M A :=
  hS.interprets_toSyntacticInterpretationD.toInterpretation

/-- Definitional unfolding of `SyntacticInterpretation.Interprets.toInterpretation`. -/
theorem SyntacticInterpretation.Interprets.toInterpretation_def
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) :
    hS.toInterpretation = hS.interprets_toSyntacticInterpretationD.toInterpretation := rfl

/-- The tuple dimension of `SyntacticInterpretation.Interprets.toInterpretation` is `1`. -/
@[simp, grind =]
theorem SyntacticInterpretation.Interprets.toInterpretation_dim
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) : hS.toInterpretation.dim = 1 := rfl

/-- The domain formula of `SyntacticInterpretation.Interprets.toInterpretation` is
`S.domFormula`. -/
@[simp, grind =]
theorem SyntacticInterpretation.Interprets.toInterpretation_domainFormula
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) : hS.toInterpretation.domainFormula = S.domFormula := rfl

/-- The coordinate map of `SyntacticInterpretation.Interprets.toInterpretation` evaluates `π` at
the `0`-th coordinate. -/
@[simp, grind =]
theorem SyntacticInterpretation.Interprets.toInterpretation_coord
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) (x : {x : Fin 1 → M // Formula.Realize S.domFormula x}) :
    hS.toInterpretation.coord x = π (x.val 0) := rfl

/-- Membership in `hS.toInterpretation.domain` is equivalent to the `0`-th coordinate belonging to
`S.domSet M`. -/
@[simp, grind =]
theorem SyntacticInterpretation.Interprets.mem_toInterpretation_domain_iff
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) (x : Fin 1 → M) :
    x ∈ hS.toInterpretation.domain ↔ x 0 ∈ S.domSet M :=
  (hS.interprets_toSyntacticInterpretationD.mem_toInterpretation_domain_iff x).trans
    (S.mem_toSyntacticInterpretationD_domSet_iff x)

/-- On `hS.toInterpretation.domain`, `hS.toInterpretation.equivSetoid` agrees with
`S.EquivRel M` on the `0`-th coordinates. -/
theorem SyntacticInterpretation.Interprets.toInterpretation_equivSetoid_rel_iff
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π)
    (x y : {x : Fin 1 → M // Formula.Realize S.domFormula x}) :
    (hS.toInterpretation.equivSetoid).r x y ↔
      S.EquivRel M ⟨x.val 0, (hS.mem_toInterpretation_domain_iff x.val).mp x.property⟩
        ⟨y.val 0, (hS.mem_toInterpretation_domain_iff y.val).mp y.property⟩ :=
  (hS.toInterpretation.equivSetoid_rel_iff x y).trans
    (hS.equivRel_iff ⟨x.val 0, (hS.mem_toInterpretation_domain_iff x.val).mp x.property⟩
      ⟨y.val 0, (hS.mem_toInterpretation_domain_iff y.val).mp y.property⟩).symm

/-- Canonical bijection between the definable quotient `Quotient hS.toInterpretation.equivSetoid`
and the syntactic interpreted quotient `S.InterpretedQuotient M hS.equivalence_equivRel`. -/
noncomputable def SyntacticInterpretation.Interprets.toInterpretationQuotientEquiv
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) :
    Quotient hS.toInterpretation.equivSetoid ≃
      S.InterpretedQuotient M hS.equivalence_equivRel :=
  hS.toInterpretation.quotientEquiv.trans hS.quotientEquiv.symm

/-- Definitional unfolding of `SyntacticInterpretation.Interprets.toInterpretationQuotientEquiv`. -/
theorem SyntacticInterpretation.Interprets.toInterpretationQuotientEquiv_def
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) :
    hS.toInterpretationQuotientEquiv =
      hS.toInterpretation.quotientEquiv.trans hS.quotientEquiv.symm := rfl

/-- `hS.toInterpretationQuotientEquiv` maps the equivalence class of `x` to the syntactic quotient
equivalence class of `x.1 0`. -/
@[simp, grind =]
theorem SyntacticInterpretation.Interprets.toInterpretationQuotientEquiv_mk
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) (x : {x : Fin 1 → M // Formula.Realize S.domFormula x}) :
    hS.toInterpretationQuotientEquiv (Quotient.mk hS.toInterpretation.equivSetoid x) =
      S.quotientMk hS.equivalence_equivRel
        ⟨x.val 0, (hS.mem_toInterpretation_domain_iff x.val).mp x.property⟩ :=
  hS.quotientEquiv_symm_apply ⟨x.val 0, (hS.mem_toInterpretation_domain_iff x.val).mp x.property⟩

/-- `hS.toInterpretationQuotientEquiv.symm` maps the syntactic quotient class of `a` to the
equivalence class of the constant $1$-tuple `fun _ ↦ a.1`. -/
@[simp, grind =]
theorem SyntacticInterpretation.Interprets.toInterpretationQuotientEquiv_symm_mk
    {S : L₂[[A]].SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) (a : S.InterpretedDomain M) :
    hS.toInterpretationQuotientEquiv.symm (S.quotientMk hS.equivalence_equivRel a) =
      Quotient.mk hS.toInterpretation.equivSetoid
        ⟨fun _ ↦ a.val, (hS.mem_toInterpretation_domain_iff _).mpr a.property⟩ :=
  hS.toInterpretationQuotientEquiv.symm_apply_eq.mpr
    (hS.toInterpretationQuotientEquiv_mk
      ⟨fun _ ↦ a.val, (hS.mem_toInterpretation_domain_iff _).mpr a.property⟩).symm

end FirstOrder.Language

end CoordinateAndSyntacticBridges

section WithConstantsSyntax

/- Explicit universes `u₁, v₁, u₂, v₂, w₂` allow the languages `L₁` and `L₂` and the carrier `M`
to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

/-- Pushing bounded formulas forward along a language homomorphism `g : L →ᴸ L'` commutes with
`BoundedFormula.castLE`. -/
theorem LHom.onBoundedFormula_castLE {L L' : Language} {α : Type*} (g : L →ᴸ L')
    {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    g.onBoundedFormula (φ.castLE h) = (g.onBoundedFormula φ).castLE h := by
  induction φ generalizing n with
  | falsum => rfl
  | equal _ _ =>
    simp [BoundedFormula.castLE, LHom.onBoundedFormula, Term.bdEqual, LHom.onTerm_relabel]
  | rel _ _ =>
    simp [BoundedFormula.castLE, LHom.onBoundedFormula, Relations.boundedFormula,
      Function.comp_def, LHom.onTerm_relabel]
  | imp _ _ ih₁ ih₂ =>
    simpa [BoundedFormula.castLE, LHom.onBoundedFormula] using ⟨ih₁ h, ih₂ h⟩
  | all _ ih =>
    simpa [BoundedFormula.castLE, LHom.onBoundedFormula] using ih (Nat.succ_le_succ h)

/-- Pushing bounded formulas forward along a language homomorphism `g : L →ᴸ L'` commutes with
`BoundedFormula.relabel`. -/
theorem LHom.onBoundedFormula_relabel {L L' : Language} {α β : Type*} {n : ℕ} (g : L →ᴸ L')
    (f : α → β ⊕ Fin n) {k : ℕ} (φ : L.BoundedFormula α k) :
    g.onBoundedFormula (φ.relabel f) = (g.onBoundedFormula φ).relabel f := by
  induction φ with
  | falsum => rfl
  | equal _ _ =>
    simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, LHom.onBoundedFormula, Term.bdEqual,
      LHom.onTerm_relabel]
  | rel _ _ =>
    simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, LHom.onBoundedFormula,
      Relations.boundedFormula, Function.comp_def, LHom.onTerm_relabel]
  | imp _ _ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all _ ih =>
    exact congrArg BoundedFormula.all ((LHom.onBoundedFormula_castLE g _ _).trans (congrArg _ ih))

/-- Pushing bounded formulas forward along a language homomorphism `g : L →ᴸ L'` commutes with
free-variable relabeling `BoundedFormula.relabelVars`. -/
theorem LHom.onBoundedFormula_relabelVars {L L' : Language} {α δ : Type*} {k : ℕ}
    (g : L →ᴸ L') (f : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0) :
    g.onBoundedFormula (BoundedFormula.relabelVars f φ) =
      BoundedFormula.relabelVars f (g.onBoundedFormula φ) := by
  rw [BoundedFormula.relabelVars_def, BoundedFormula.relabelVars_def, LHom.onBoundedFormula_castLE,
    LHom.onBoundedFormula_relabel]

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₂}

/-- Lifts a parameter-free $d$-dimensional syntactic interpretation
`S : L₂.SyntacticInterpretationD L₁ d` to the constant expansion `L₂[[A]]` along
`L₂.lhomWithConstants A`. -/
def SyntacticInterpretationD.withConstants {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) :
    L₂[[A]].SyntacticInterpretationD L₁ d where
  domFormula := (L₂.lhomWithConstants A).onBoundedFormula S.domFormula
  eqFormula := (L₂.lhomWithConstants A).onBoundedFormula S.eqFormula
  funFormula f := (L₂.lhomWithConstants A).onBoundedFormula (S.funFormula f)
  relFormula R := (L₂.lhomWithConstants A).onBoundedFormula (S.relFormula R)

/-- Definitional unfolding of `SyntacticInterpretationD.withConstants`. -/
theorem SyntacticInterpretationD.withConstants_def {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) :
    S.withConstants A =
      { domFormula := (L₂.lhomWithConstants A).onBoundedFormula S.domFormula
        eqFormula := (L₂.lhomWithConstants A).onBoundedFormula S.eqFormula
        funFormula := fun f ↦ (L₂.lhomWithConstants A).onBoundedFormula (S.funFormula f)
        relFormula := fun R ↦ (L₂.lhomWithConstants A).onBoundedFormula (S.relFormula R) } := rfl

/-- The domain formula of `S.withConstants A` pushes `S.domFormula` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretationD.withConstants_domFormula {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) :
    (S.withConstants A).domFormula = (L₂.lhomWithConstants A).onBoundedFormula S.domFormula := rfl

/-- The equality formula of `S.withConstants A` pushes `S.eqFormula` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretationD.withConstants_eqFormula {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) :
    (S.withConstants A).eqFormula = (L₂.lhomWithConstants A).onBoundedFormula S.eqFormula := rfl

/-- The function formula of `S.withConstants A` pushes `S.funFormula f` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretationD.withConstants_funFormula {d l : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) (f : L₁.Functions l) :
    (S.withConstants A).funFormula f =
      (L₂.lhomWithConstants A).onBoundedFormula (S.funFormula f) := rfl

/-- The relation formula of `S.withConstants A` pushes `S.relFormula R` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretationD.withConstants_relFormula {d l : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) (R : L₁.Relations l) :
    (S.withConstants A).relFormula R =
      (L₂.lhomWithConstants A).onBoundedFormula (S.relFormula R) := rfl

/-- Lifts a parameter-free $1$-dimensional syntactic interpretation
`S : L₂.SyntacticInterpretation L₁` to the constant expansion `L₂[[A]]` along
`L₂.lhomWithConstants A`. -/
def SyntacticInterpretation.withConstants
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) :
    L₂[[A]].SyntacticInterpretation L₁ where
  domFormula := (L₂.lhomWithConstants A).onBoundedFormula S.domFormula
  eqFormula := (L₂.lhomWithConstants A).onBoundedFormula S.eqFormula
  funFormula f := (L₂.lhomWithConstants A).onBoundedFormula (S.funFormula f)
  relFormula R := (L₂.lhomWithConstants A).onBoundedFormula (S.relFormula R)

/-- Definitional unfolding of `SyntacticInterpretation.withConstants`. -/
theorem SyntacticInterpretation.withConstants_def
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) :
    S.withConstants A =
      { domFormula := (L₂.lhomWithConstants A).onBoundedFormula S.domFormula
        eqFormula := (L₂.lhomWithConstants A).onBoundedFormula S.eqFormula
        funFormula := fun f ↦ (L₂.lhomWithConstants A).onBoundedFormula (S.funFormula f)
        relFormula := fun R ↦ (L₂.lhomWithConstants A).onBoundedFormula (S.relFormula R) } := rfl

/-- The domain formula of `S.withConstants A` pushes `S.domFormula` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretation.withConstants_domFormula
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) :
    (S.withConstants A).domFormula = (L₂.lhomWithConstants A).onBoundedFormula S.domFormula := rfl

/-- The equality formula of `S.withConstants A` pushes `S.eqFormula` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretation.withConstants_eqFormula
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) :
    (S.withConstants A).eqFormula = (L₂.lhomWithConstants A).onBoundedFormula S.eqFormula := rfl

/-- The function formula of `S.withConstants A` pushes `S.funFormula f` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretation.withConstants_funFormula {l : ℕ}
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) (f : L₁.Functions l) :
    (S.withConstants A).funFormula f =
      (L₂.lhomWithConstants A).onBoundedFormula (S.funFormula f) := rfl

/-- The relation formula of `S.withConstants A` pushes `S.relFormula R` to `L₂[[A]]`. -/
@[simp, grind =] theorem SyntacticInterpretation.withConstants_relFormula {l : ℕ}
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) (R : L₁.Relations l) :
    (S.withConstants A).relFormula R =
      (L₂.lhomWithConstants A).onBoundedFormula (S.relFormula R) := rfl

/-- The $1$-dimensional multi-dimensional embedding commutes with constant-expansion lifting
`withConstants`. -/
@[simp, grind =]
theorem SyntacticInterpretation.withConstants_toSyntacticInterpretationD
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) :
    (S.withConstants A).toSyntacticInterpretationD =
      S.toSyntacticInterpretationD.withConstants A := by
  ext <;> simp [LHom.onBoundedFormula_relabelVars]

end FirstOrder.Language

end WithConstantsSyntax

section WithConstantsDomain

/- Explicit universes `u₁, v₁, u₂, v₂, w₂` allow the languages `L₁` and `L₂` and the structure
carrier `M` to vary in independent universe levels without requiring a target structure `N`. -/
universe u₁ v₁ u₂ v₂ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₂} [L₂.Structure M]

/-- The interpreted domain of `S.withConstants A` in `M` coincides with `S.domSet M`. -/
@[simp, grind =] theorem SyntacticInterpretationD.withConstants_domSet {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) :
    (S.withConstants A).domSet M = S.domSet M := by
  ext x; simp

/-- The interpreted domain of `S.withConstants A` in `M` coincides with `S.domSet M`. -/
@[simp, grind =] theorem SyntacticInterpretation.withConstants_domSet
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) :
    (S.withConstants A).domSet M = S.domSet M := by
  ext a
  rw [← mem_toSyntacticInterpretationD_domSet_iff (a := fun _ ↦ a),
    withConstants_toSyntacticInterpretationD, SyntacticInterpretationD.withConstants_domSet,
    mem_toSyntacticInterpretationD_domSet_iff]

end FirstOrder.Language

end WithConstantsDomain

section WithConstantsSemantics

/- Explicit universes `u₁, v₁, u₂, v₂, w₁, w₂` allow the languages `L₁` and `L₂` and the structure
carriers `N` and `M` to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ w₁ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M]

/-- `S.withConstants A` interprets `N` inside `M` along `π` if and only if `S` interprets `N`
inside `M` along `π`. -/
theorem SyntacticInterpretationD.interprets_withConstants_iff {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (A : Set M) (π : (Fin d → M) → N) :
    (S.withConstants A).Interprets M N π ↔ S.Interprets M N π := by
  simp [SyntacticInterpretationD.interprets_iff]

/-- Constructs `Interpretation L₁ N L₂ M ∅` from a $d$-dimensional semantic syntactic
interpretation `hS : S.Interprets M N π`. -/
noncomputable def SyntacticInterpretationD.Interprets.toEmptyInterpretation {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) : Interpretation L₁ N L₂ M (∅ : Set M) :=
  ((S.interprets_withConstants_iff (∅ : Set M) π).mpr hS).toInterpretation

/-- Definitional unfolding of `SyntacticInterpretationD.Interprets.toEmptyInterpretation`. -/
theorem SyntacticInterpretationD.Interprets.toEmptyInterpretation_def {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) :
    hS.toEmptyInterpretation =
      ((S.interprets_withConstants_iff (∅ : Set M) π).mpr hS).toInterpretation := rfl

/-- The tuple dimension of `hS.toEmptyInterpretation` is `d`. -/
@[simp, grind =] theorem SyntacticInterpretationD.Interprets.toEmptyInterpretation_dim {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) : hS.toEmptyInterpretation.dim = d := rfl

/-- The domain formula of `hS.toEmptyInterpretation` is `(S.withConstants ∅).domFormula`. -/
@[simp, grind =]
theorem SyntacticInterpretationD.Interprets.toEmptyInterpretation_domainFormula {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) :
    hS.toEmptyInterpretation.domainFormula = (S.withConstants (∅ : Set M)).domFormula := rfl

/-- The coordinate map of `hS.toEmptyInterpretation` applies `π` to the underlying tuple. -/
@[simp, grind =] theorem SyntacticInterpretationD.Interprets.toEmptyInterpretation_coord {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π)
    (x : {x : Fin d → M // Formula.Realize (S.withConstants (∅ : Set M)).domFormula x}) :
    hS.toEmptyInterpretation.coord x = π x.val := rfl

/-- Membership in `hS.toEmptyInterpretation.domain` agrees with `S.domSet M`. -/
@[simp, grind =] theorem SyntacticInterpretationD.Interprets.mem_toEmptyInterpretation_domain_iff
    {d : ℕ} {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N}
    (hS : S.Interprets M N π) (x : Fin d → M) :
    x ∈ hS.toEmptyInterpretation.domain ↔ x ∈ S.domSet M :=
  (((S.interprets_withConstants_iff (∅ : Set M) π).mpr hS).mem_toInterpretation_domain_iff x).trans
    (Set.ext_iff.mp (S.withConstants_domSet (∅ : Set M)) x)

/-- Any parameter-free $d$-dimensional semantic syntactic interpretation witnesses
`EmptyInterpretable L₁ N L₂ M`. -/
theorem SyntacticInterpretationD.Interprets.emptyInterpretable {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {π : (Fin d → M) → N} (hS : S.Interprets M N π) :
    EmptyInterpretable L₁ N L₂ M := ⟨hS.toEmptyInterpretation⟩

/-- `S.withConstants A` interprets `N` inside `M` along `π` if and only if `S` interprets `N`
inside `M` along `π`. -/
theorem SyntacticInterpretation.interprets_withConstants_iff
    (S : L₂.SyntacticInterpretation L₁) (A : Set M) (π : M → N) :
    (S.withConstants A).Interprets M N π ↔ S.Interprets M N π := by
  rw [← interprets_toSyntacticInterpretationD_iff, withConstants_toSyntacticInterpretationD,
    SyntacticInterpretationD.interprets_withConstants_iff,
    interprets_toSyntacticInterpretationD_iff]

/-- Constructs `Interpretation L₁ N L₂ M ∅` from a $1$-dimensional semantic syntactic
interpretation `hS : S.Interprets M N π`. -/
noncomputable def SyntacticInterpretation.Interprets.toEmptyInterpretation
    {S : L₂.SyntacticInterpretation L₁} {π : M → N} (hS : S.Interprets M N π) :
    Interpretation L₁ N L₂ M (∅ : Set M) :=
  hS.interprets_toSyntacticInterpretationD.toEmptyInterpretation

/-- Definitional unfolding of `SyntacticInterpretation.Interprets.toEmptyInterpretation`. -/
theorem SyntacticInterpretation.Interprets.toEmptyInterpretation_def
    {S : L₂.SyntacticInterpretation L₁} {π : M → N} (hS : S.Interprets M N π) :
    hS.toEmptyInterpretation =
      hS.interprets_toSyntacticInterpretationD.toEmptyInterpretation := rfl

/-- The tuple dimension of `SyntacticInterpretation.Interprets.toEmptyInterpretation` is `1`. -/
@[simp, grind =] theorem SyntacticInterpretation.Interprets.toEmptyInterpretation_dim
    {S : L₂.SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) : hS.toEmptyInterpretation.dim = 1 := rfl

/-- The domain formula of `SyntacticInterpretation.Interprets.toEmptyInterpretation` is
`(S.withConstants ∅).domFormula`. -/
@[simp, grind =] theorem SyntacticInterpretation.Interprets.toEmptyInterpretation_domainFormula
    {S : L₂.SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π) :
    hS.toEmptyInterpretation.domainFormula = (S.withConstants (∅ : Set M)).domFormula := rfl

/-- The coordinate map of `SyntacticInterpretation.Interprets.toEmptyInterpretation` evaluates `π`
at the `0`-th coordinate. -/
@[simp, grind =] theorem SyntacticInterpretation.Interprets.toEmptyInterpretation_coord
    {S : L₂.SyntacticInterpretation L₁} {π : M → N}
    (hS : S.Interprets M N π)
    (x : {x : Fin 1 → M // Formula.Realize (S.withConstants (∅ : Set M)).domFormula x}) :
    hS.toEmptyInterpretation.coord x = π (x.val 0) := rfl

/-- Membership in `hS.toEmptyInterpretation.domain` for a $1$-dimensional syntactic interpretation
is equivalent to the `0`-th coordinate belonging to `S.domSet M`. -/
@[simp, grind =] theorem SyntacticInterpretation.Interprets.mem_toEmptyInterpretation_domain_iff
    {S : L₂.SyntacticInterpretation L₁} {π : M → N} (hS : S.Interprets M N π) (x : Fin 1 → M) :
    x ∈ hS.toEmptyInterpretation.domain ↔ x 0 ∈ S.domSet M :=
  (hS.interprets_toSyntacticInterpretationD.mem_toEmptyInterpretation_domain_iff x).trans
    (S.mem_toSyntacticInterpretationD_domSet_iff x)

/-- Any parameter-free $1$-dimensional semantic syntactic interpretation witnesses
`EmptyInterpretable L₁ N L₂ M`. -/
theorem SyntacticInterpretation.Interprets.emptyInterpretable
    {S : L₂.SyntacticInterpretation L₁} {π : M → N} (hS : S.Interprets M N π) :
    EmptyInterpretable L₁ N L₂ M := ⟨hS.toEmptyInterpretation⟩

end FirstOrder.Language

end WithConstantsSemantics

section InterpretabilityWitnesses

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

open SyntacticInterpretation

attribute [local instance] _root_.FirstOrder.Ring.compatibleRingOfRing

/-- The coordinate map of the canonical $\emptyset$-interpretation of `ZMod 3` in `ZMod 9` is not
injective. -/
theorem not_injective_toEmptyInterpretation_zmod_nine_three :
    ¬ Function.Injective
      interprets_mulNatRingInterp_zmod_nine_three.toEmptyInterpretation.coord := by
  intro hinj
  refine not_injective_castHom_zmod_nine_three fun a₁ a₂ heq ↦ ?_
  let hS := interprets_mulNatRingInterp_zmod_nine_three
  have hmem (a : ZMod 9) :
      (fun _ : Fin 1 ↦ a) ∈ hS.toEmptyInterpretation.domain := by
    rw [hS.mem_toEmptyInterpretation_domain_iff]
    simp
  have hcoord : hS.toEmptyInterpretation.coord ⟨fun _ ↦ a₁, hmem a₁⟩ =
      hS.toEmptyInterpretation.coord ⟨fun _ ↦ a₂, hmem a₂⟩ := heq
  exact congrFun (congrArg Subtype.val (hinj hcoord)) (0 : Fin 1)

/-- In `Language.ring`, `ZMod 3` is $\emptyset$-interpretable in `ZMod 9`. -/
theorem emptyInterpretable_zmod_three_zmod_nine :
    EmptyInterpretable Language.ring (ZMod 3) Language.ring (ZMod 9) :=
  interprets_mulNatRingInterp_zmod_nine_three.emptyInterpretable

/-- In `Language.ring`, `ZMod 3` is interpretable in `ZMod 9` over `∅`. -/
theorem isInterpretableIn_empty_zmod_three_zmod_nine :
    IsInterpretableIn Language.ring (ZMod 3) Language.ring (ZMod 9) (∅ : Set (ZMod 9)) :=
  emptyInterpretable_zmod_three_zmod_nine

/-- In `Language.ring`, `ZMod 3` is interpretable with parameters in `ZMod 9`. -/
theorem interpretable_zmod_three_zmod_nine :
    Interpretable Language.ring (ZMod 3) Language.ring (ZMod 9) :=
  ⟨∅, emptyInterpretable_zmod_three_zmod_nine⟩

/-- In `Language.ring`, there exist nontrivial rings `N` and `M` and a parameter-free
interpretation `I : Interpretation Language.ring N Language.ring M ∅` with non-injective `coord`. -/
theorem Interpretation.exists_nontrivial :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M)
      (I : Interpretation Language.ring N Language.ring M (∅ : Set M)),
      ¬ Function.Injective I.coord :=
  ⟨ZMod 3, ZMod 9, ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance,
    _, not_injective_toEmptyInterpretation_zmod_nine_three⟩

/-- In `Language.ring`, there exist nontrivial rings `N` and `M` with `N` $\emptyset$-interpretable
in `M`. -/
theorem EmptyInterpretable.exists_nontrivial :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M),
      EmptyInterpretable Language.ring N Language.ring M :=
  ⟨ZMod 3, ZMod 9, ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance,
    emptyInterpretable_zmod_three_zmod_nine⟩

/-- In `Language.ring`, there exist nontrivial rings `N` and `M` and `A : Set M` with `N`
interpretable in `M` over `A`. -/
theorem IsInterpretableIn.exists_nontrivial :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M) (A : Set M),
      IsInterpretableIn Language.ring N Language.ring M A :=
  ⟨ZMod 3, ZMod 9, ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance, ∅,
    isInterpretableIn_empty_zmod_three_zmod_nine⟩

/-- In `Language.ring`, there exist nontrivial rings `N` and `M` with `N` interpretable with
parameters in `M`. -/
theorem Interpretable.exists_nontrivial :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M),
      Interpretable Language.ring N Language.ring M :=
  ⟨ZMod 3, ZMod 9, ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance,
    interpretable_zmod_three_zmod_nine⟩

end FirstOrder.Language

end InterpretabilityWitnesses
