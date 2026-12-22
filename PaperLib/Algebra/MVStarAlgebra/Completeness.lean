module

public import PaperLib.Algebra.MVStarAlgebra.Basic

import PaperLib.Algebra.MVAlgebra.Completeness
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
import Mathlib.Algebra.BigOperators.Fin

/-!
# MV*-Algebra Terms, Subdirect Representation, and Equational Standard Completeness

This module introduces syntactic terms (`MVStarTerm`) in the language `(⊕, -, 0, 1)` of
Lewin–Sagastume–Massey MV*-algebras, proves subdirect representation and separation of every
`MVStarAlgebra` into symmetric intervals `[-u, u]` of nontrivial totally ordered abelian groups,
and establishes the Lewin–Sagastume–Massey equational standard completeness theorem via
piecewise-linear Fourier–Motzkin transfer over `ℚ`.

## Main declarations

- `MVStarAlgebra.instFactZeroLeOneRat`, `ULift.mvStarHomUp`, `ULift.mvStarHomDown`: rational unit
  fact `Fact ((0 : ℚ) ≤ 1)` and universe-lifting MV*-homomorphisms.
- `MVStarTerm`, `posPart`, `negPart`, `sup`, `inf`, `iterNeg`, `evalOps`, `eval`, `bind`, `map`:
  first-order MV*-term syntax, raw operation evaluator (reusable by quasi-MV*-algebras), evaluation,
  substitution, and renaming with complete `@[simp, grind =]` APIs.
- `MVStarHom.map_eval`, `MVStarEquiv.map_eval`: morphism compatibility with term evaluation.
- `MVStarAlgebra.exists_subdirect_symmIcc_embedding`,
  `MVStarAlgebra.exists_totalAddCommGroup_hom_ne`,
  `MVStarTerm.exists_totalAddCommGroup_symmIcc_eval_ne`: subdirect representation and separation
  into symmetric intervals `Set.Icc (-u) u` of nontrivial totally ordered abelian groups.
- `MVStarTerm.eval_eq_tfae`, `forall_eval_eq_iff_symmIcc`, `forall_eval_eq_iff_standardMVStar`,
  `forall_eval_eq_iff_ratStandardMVStar`: 4-way universe-polymorphic `List.TFAE` standard
  completeness theorem and iff corollaries, plus witnesses `forall_eval_add_neg_eq_zero`,
  `forall_eval_posPart_add_negPart`, and `not_forall_eval_add_assoc`.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Rational Unit Fact and Universe-Lift Morphisms -/

/-- Nonnegativity witness `0 ≤ (1 : ℚ)` equipping `Set.Icc (-1 : ℚ) 1` with `MVStarAlgebra`. -/
instance MVStarAlgebra.instFactZeroLeOneRat : Fact ((0 : ℚ) ≤ 1) := ⟨zero_le_one⟩

namespace ULift
universe u v
variable {B : Type v} [MVStarAlgebra B]

variable (B) in
/-- Canonical `MVStarHom` embedding `B → ULift.{u} B`. -/
def mvStarHomUp : MVStarHom B (ULift.{u} B) := ⟨ULift.up, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (B) in
/-- Canonical `MVStarHom` projection `ULift.{u} B → B`. -/
def mvStarHomDown : MVStarHom (ULift.{u} B) B := ⟨ULift.down, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma mvStarHomUp_def : ⇑(mvStarHomUp.{u} B) = ULift.up := rfl

lemma mvStarHomDown_def : ⇑(mvStarHomDown.{u} B) = ULift.down := rfl

@[simp, grind =] lemma mvStarHomUp_apply (x : B) : mvStarHomUp.{u} B x = ULift.up x := rfl

@[simp, grind =] lemma mvStarHomDown_apply (x : ULift.{u} B) :
    mvStarHomDown.{u} B x = x.down := rfl
end ULift

/-! ### Section 2: Syntactic `MVStarTerm`, Derived Operations, and Evaluation API -/

/-- First-order term syntax for MV*-algebras in the signature `(⊕, -, 0, 1)` over variables `V`. -/
inductive MVStarTerm (V : Type*) where
  /-- Propositional variable `v : V`. -/
  | var : V → MVStarTerm V
  /-- Additive identity constant `0`. -/
  | zero : MVStarTerm V
  /-- Top positive unit constant `1`. -/
  | one : MVStarTerm V
  /-- Unary additive negation `-t`. -/
  | neg : MVStarTerm V → MVStarTerm V
  /-- Binary truncated addition `t₁ ⊕ t₂`. -/
  | add : MVStarTerm V → MVStarTerm V → MVStarTerm V
  deriving DecidableEq

namespace MVStarTerm

section DerivedTerms
variable {V : Type*}
/-- Syntactic positive part term `t⁺ := 1 ⊕ (-1 ⊕ t)`. -/
def posPart (t : MVStarTerm V) : MVStarTerm V := .add .one (.add (.neg .one) t)

lemma posPart_def (t : MVStarTerm V) : posPart t = .add .one (.add (.neg .one) t) := rfl

/-- Syntactic negative part term `t⁻ := -1 ⊕ (1 ⊕ t)`. -/
def negPart (t : MVStarTerm V) : MVStarTerm V := .add (.neg .one) (.add .one t)

lemma negPart_def (t : MVStarTerm V) : negPart t = .add (.neg .one) (.add .one t) := rfl

/-- Syntactic lattice join `p ∨ q := (p⁺ ⊕ (-p⁺ ⊕ q⁺)⁺) ⊕ (p⁻ ⊕ (-p⁻ ⊕ q⁻)⁺)`. -/
def sup (p q : MVStarTerm V) : MVStarTerm V :=
  .add (.add p.posPart (.posPart (.add (.neg p.posPart) q.posPart)))
    (.add p.negPart (.posPart (.add (.neg p.negPart) q.negPart)))

lemma sup_def (p q : MVStarTerm V) :
    sup p q = .add (.add p.posPart (.posPart (.add (.neg p.posPart) q.posPart)))
      (.add p.negPart (.posPart (.add (.neg p.negPart) q.negPart))) := rfl

/-- Syntactic lattice meet `p ∧ q := -((-p) ∨ (-q))`. -/
def inf (p q : MVStarTerm V) : MVStarTerm V := .neg (sup (.neg p) (.neg q))

lemma inf_def (p q : MVStarTerm V) : inf p q = .neg (sup (.neg p) (.neg q)) := rfl

/-- Iterated syntactic negation `(-)ⁿ t`. -/
def iterNeg : ℕ → MVStarTerm V → MVStarTerm V | 0, t => t | n + 1, t => .neg (iterNeg n t)

lemma iterNeg_def (n : ℕ) (t : MVStarTerm V) :
    iterNeg n t = Nat.rec t (fun _ acc ↦ .neg acc) n := by
  induction n with | zero => rfl | succ _ ih => exact congrArg MVStarTerm.neg ih

@[simp, grind =] theorem iterNeg_zero (t : MVStarTerm V) : iterNeg 0 t = t := rfl

@[simp, grind =] theorem iterNeg_succ (n : ℕ) (t : MVStarTerm V) :
    iterNeg (n + 1) t = .neg (iterNeg n t) := rfl

/-- Additivity of iterated negation: `(-)^(m + n) t = (-)^m ((-)^n t)`. -/
theorem iterNeg_add (m n : ℕ) (t : MVStarTerm V) :
    iterNeg (m + n) t = iterNeg m (iterNeg n t) := by
  induction m with | zero => simp | succ _ ih => simp [Nat.succ_add, ih]
end DerivedTerms

section EvalOps
variable {V α : Type*} (add : α → α → α) (neg : α → α) (zero one : α) (v : V → α)
/-- Generic evaluation of an `MVStarTerm V` using raw operations `(add, neg, zero, one)` on `α`. -/
def evalOps : MVStarTerm V → α
  | .var x => v x | .zero => zero | .one => one
  | .neg t => neg (evalOps t) | .add t₁ t₂ => add (evalOps t₁) (evalOps t₂)

theorem evalOps_def (t : MVStarTerm V) :
    t.evalOps add neg zero one v =
      MVStarTerm.rec v zero one (fun _ a ↦ neg a) (fun _ _ a b ↦ add a b) t := by
  induction t with
  | var _ | zero | one => rfl
  | neg _ h => exact congrArg neg h
  | add _ _ a b => exact congrArg₂ add a b

@[simp, grind =] theorem evalOps_var (x : V) : evalOps add neg zero one v (.var x) = v x := rfl

@[simp, grind =] theorem evalOps_zero : evalOps add neg zero one v .zero = zero := rfl

@[simp, grind =] theorem evalOps_one : evalOps add neg zero one v .one = one := rfl

@[simp, grind =] theorem evalOps_neg (t : MVStarTerm V) :
    evalOps add neg zero one v (.neg t) = neg (evalOps add neg zero one v t) := rfl

@[simp, grind =] theorem evalOps_add (t₁ t₂ : MVStarTerm V) :
    evalOps add neg zero one v (.add t₁ t₂) =
      add (evalOps add neg zero one v t₁) (evalOps add neg zero one v t₂) := rfl
end EvalOps

section Eval
open MVStarAlgebra (msAdd msNeg msZero msOne msSup msInf)
variable {V B : Type*} [MVStarAlgebra B] (v : V → B)
/-- Evaluate an `MVStarTerm V` in an `MVStarAlgebra B` under a variable assignment `v : V → B`. -/
def eval (t : MVStarTerm V) : B := evalOps msAdd msNeg msZero msOne v t

theorem eval_def (t : MVStarTerm V) : t.eval v = evalOps msAdd msNeg msZero msOne v t := rfl
section EvalSimp
variable (p q : MVStarTerm V)
@[simp, grind =] theorem eval_var (x : V) : (var x).eval v = v x := rfl

@[simp, grind =] theorem eval_zero : (zero : MVStarTerm V).eval v = msZero := rfl

@[simp, grind =] theorem eval_one : (one : MVStarTerm V).eval v = msOne := rfl

@[simp, grind =] theorem eval_neg : (neg p).eval v = msNeg (p.eval v) := rfl

@[simp, grind =] theorem eval_add : (add p q).eval v = msAdd (p.eval v) (q.eval v) := rfl

@[simp, grind =] theorem eval_posPart : p.posPart.eval v = MVStarAlgebra.posPart (p.eval v) := rfl

@[simp, grind =] theorem eval_negPart : p.negPart.eval v = MVStarAlgebra.negPart (p.eval v) := rfl

@[simp, grind =] theorem eval_sup : (p.sup q).eval v = msSup (p.eval v) (q.eval v) := rfl

@[simp, grind =] theorem eval_inf : (p.inf q).eval v = msInf (p.eval v) (q.eval v) := rfl
end EvalSimp
/-- Evaluating two extra negations cancels by double-negation involution. -/
theorem eval_iterNeg_add_two (n : ℕ) (t : MVStarTerm V) :
    (iterNeg (n + 2) t).eval v = (iterNeg n t).eval v := by
  simp only [iterNeg_succ, eval_neg, MVStarAlgebra.msNeg_msNeg]
end Eval

section BindAndMap
variable {V W U : Type*}
/-- Simultaneous term substitution along `σ : V → MVStarTerm W`. -/
def bind (σ : V → MVStarTerm W) (t : MVStarTerm V) : MVStarTerm W :=
  evalOps .add .neg .zero .one σ t

theorem bind_def (σ : V → MVStarTerm W) (t : MVStarTerm V) :
    t.bind σ = evalOps .add .neg .zero .one σ t := rfl
section BindSimp
variable (σ : V → MVStarTerm W) (p q : MVStarTerm V)
@[simp, grind =] theorem bind_var (x : V) : (var x).bind σ = σ x := rfl

@[simp, grind =] theorem bind_zero : (zero : MVStarTerm V).bind σ = .zero := rfl

@[simp, grind =] theorem bind_one : (one : MVStarTerm V).bind σ = .one := rfl

@[simp, grind =] theorem bind_neg : (neg p).bind σ = .neg (p.bind σ) := rfl

@[simp, grind =] theorem bind_add : (add p q).bind σ = .add (p.bind σ) (q.bind σ) := rfl

@[simp, grind =] theorem bind_posPart : p.posPart.bind σ = (p.bind σ).posPart := rfl

@[simp, grind =] theorem bind_negPart : p.negPart.bind σ = (p.bind σ).negPart := rfl

@[simp, grind =] theorem bind_sup : (p.sup q).bind σ = (p.bind σ).sup (q.bind σ) := rfl

@[simp, grind =] theorem bind_inf : (p.inf q).bind σ = (p.bind σ).inf (q.bind σ) := rfl
end BindSimp
@[simp, grind =] theorem bind_iterNeg (σ : V → MVStarTerm W) (n : ℕ) (t : MVStarTerm V) :
    (iterNeg n t).bind σ = iterNeg n (t.bind σ) := by
  induction n with | zero => rfl | succ _ ih => simp [iterNeg_succ, ih]

@[simp, grind =] theorem bind_id (t : MVStarTerm V) : t.bind .var = t := by
  induction t with | var _ | zero | one => rfl | neg _ h => simp [h] | add _ _ a b => simp [a, b]

/-- Associativity of simultaneous term substitution. -/
theorem bind_bind (τ : W → MVStarTerm U) (σ : V → MVStarTerm W) (t : MVStarTerm V) :
    (t.bind σ).bind τ = t.bind (fun x ↦ (σ x).bind τ) := by
  induction t with | var _ | zero | one => rfl | neg _ h => simp [h] | add _ _ a b => simp [a, b]

/-- Rename variables in an `MVStarTerm V` along `f : V → W`. -/
def map (f : V → W) (t : MVStarTerm V) : MVStarTerm W := t.bind (fun x ↦ .var (f x))

lemma map_def (f : V → W) (t : MVStarTerm V) : t.map f = t.bind (fun x ↦ .var (f x)) := rfl
section MapSimp
variable (f : V → W) (p q : MVStarTerm V)
@[simp, grind =] theorem map_var (x : V) : (var x).map f = .var (f x) := rfl

@[simp, grind =] theorem map_zero : (zero : MVStarTerm V).map f = .zero := rfl

@[simp, grind =] theorem map_one : (one : MVStarTerm V).map f = .one := rfl

@[simp, grind =] theorem map_neg : (neg p).map f = .neg (p.map f) := rfl

@[simp, grind =] theorem map_add : (add p q).map f = .add (p.map f) (q.map f) := rfl

@[simp, grind =] theorem map_posPart : p.posPart.map f = (p.map f).posPart := rfl

@[simp, grind =] theorem map_negPart : p.negPart.map f = (p.map f).negPart := rfl

@[simp, grind =] theorem map_sup : (p.sup q).map f = (p.map f).sup (q.map f) := rfl

@[simp, grind =] theorem map_inf : (p.inf q).map f = (p.map f).inf (q.map f) := rfl
end MapSimp
@[simp, grind =] theorem map_iterNeg (f : V → W) (n : ℕ) (t : MVStarTerm V) :
    (iterNeg n t).map f = iterNeg n (t.map f) := bind_iterNeg _ n t

@[simp, grind =] theorem map_id (t : MVStarTerm V) : t.map id = t := bind_id t

/-- Functoriality of `MVStarTerm.map` under composition. -/
theorem map_comp (g : W → U) (f : V → W) (t : MVStarTerm V) :
    t.map (g ∘ f) = (t.map f).map g := by rw [map_def, map_def, map_def, bind_bind]; rfl
section EvalBindMap
variable {α : Type*} (add : α → α → α) (neg : α → α) (zero one : α) (v : W → α)
@[simp, grind =] theorem evalOps_bind (σ : V → MVStarTerm W) (t : MVStarTerm V) :
    (t.bind σ).evalOps add neg zero one v =
      t.evalOps add neg zero one (fun x ↦ (σ x).evalOps add neg zero one v) := by
  induction t with | var _ | zero | one => rfl | neg _ h => simp [h] | add _ _ a b => simp [a, b]

@[simp, grind =] theorem evalOps_map (f : V → W) (t : MVStarTerm V) :
    (t.map f).evalOps add neg zero one v = t.evalOps add neg zero one (v ∘ f) :=
  evalOps_bind add neg zero one v (fun x ↦ .var (f x)) t
end EvalBindMap
@[simp, grind =] theorem eval_bind {B : Type*} [MVStarAlgebra B] (σ : V → MVStarTerm W)
    (v : W → B) (t : MVStarTerm V) : (t.bind σ).eval v = t.eval (fun x ↦ (σ x).eval v) :=
  evalOps_bind _ _ _ _ v σ t

@[simp, grind =] theorem eval_map {B : Type*} [MVStarAlgebra B] (f : V → W) (v : W → B)
    (t : MVStarTerm V) : (t.map f).eval v = t.eval (v ∘ f) := evalOps_map _ _ _ _ v f t
end BindAndMap
end MVStarTerm

/-- Every `MVStarHom` commutes with `MVStarTerm.eval`. -/
@[simp, grind =] theorem MVStarHom.map_eval {V B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C]
    (f : MVStarHom B C) (v : V → B) (t : MVStarTerm V) : f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var _ => rfl | zero => exact f.map_msZero | one => exact f.map_msOne
  | neg _ ih => rw [MVStarTerm.eval_neg, f.map_msNeg, ih, MVStarTerm.eval_neg]
  | add _ _ i₁ i₂ => rw [MVStarTerm.eval_add, f.map_msAdd, i₁, i₂, MVStarTerm.eval_add]

/-- Every `MVStarEquiv` commutes with `MVStarTerm.eval`. -/
@[simp, grind =] theorem MVStarEquiv.map_eval {V B C : Type*} [MVStarAlgebra B] [MVStarAlgebra C]
    (e : MVStarEquiv B C) (v : V → B) (t : MVStarTerm V) :
    e (t.eval v) = t.eval (e ∘ v) := e.toMVStarHom.map_eval v t

/-! ### Section 3: Subdirect Representation & Separation into Symmetric Intervals -/

namespace MVStarAlgebra
section SubdirectRepresentation
open MVAlgebra PseudoMVAlgebra

private lemma mapOrthogonalPair_surjective_of_chain {A C : Type*} [MVAlgebra A] [MVAlgebra C]
    {f : MVHom A C} (hf : Function.Surjective f) (hchain : IsMVChain C) :
    Function.Surjective f.mapOrthogonalPair := by
  intro r
  have hsplit : r.val.1 = mvZero ∨ r.val.2 = mvZero := by
    rcases (MVAlgebra.isMVChain_iff.mp hchain).2 r.val.1 r.val.2 with hle | hle
    · left
      exact (mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl _) hle)).symm.trans r.property
    · right
      exact (mvLe_antisymm (mvInf_le_right _ _) (le_mvInf hle (mvLe_refl _))).symm.trans r.property
  rcases hsplit with h1 | h2
  · obtain ⟨y, hy⟩ := hf r.val.2
    exact ⟨⟨(mvZero, y), mvLe_zero_iff.mp (mvInf_le_left mvZero y)⟩,
      Subtype.ext (Prod.ext (by simp [h1]) (by simpa using hy))⟩
  · obtain ⟨x, hx⟩ := hf r.val.1
    exact ⟨⟨(x, mvZero), mvLe_zero_iff.mp (mvInf_le_right x mvZero)⟩,
      Subtype.ext (Prod.ext (by simpa using hx) (by simp [h2]))⟩

private lemma mapOrthogonalPair_surjective_of_equiv {A C : Type*} [MVAlgebra A] [MVAlgebra C]
    {f : MVHom A C} (e : A ≃ C) (hfe : ⇑f = e) : Function.Surjective f.mapOrthogonalPair := fun r ↦
  ⟨⟨(e.symm r.val.1, e.symm r.val.2), e.injective <| by
      have h1 := f.map_mvInf (e.symm r.val.1) (e.symm r.val.2)
      rw [← hfe, h1, f.map_mvZero, hfe, e.apply_symm_apply, e.apply_symm_apply, r.property]⟩,
    Subtype.ext (Prod.ext (by simp [hfe]) (by simp [hfe]))⟩

private lemma primeNormalQuotient_addComm {M : Type*} [PseudoMVAlgebra M]
    (hcomm : ∀ x y : M, x + y = y + x) (P : {P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}) :
    ∀ x y : P.val.Quotient, x + y = y + x := fun x y ↦ by
  obtain ⟨a, rfl⟩ := P.val.quotientMk_surjective x
  obtain ⟨b, rfl⟩ := P.val.quotientMk_surjective y
  rw [← P.val.quotientMk_add, ← P.val.quotientMk_add]; exact congrArg P.val.quotientMk (hcomm a b)

/-- **Subdirect representation theorem for MV*-algebras**: every MV*-algebra `B : Type u` embeds
as a subdirect product into an indexed product of symmetric intervals `Set.Icc (-u i) (u i)` of
nontrivial totally ordered abelian groups `(G i, u i)` in `Type u` (`0 < u i`), with every
coordinate projection surjective. -/
theorem exists_subdirect_symmIcc_embedding.{u} (B : Type u) [MVStarAlgebra B] :
    ∃ (ι : Type u) (G : ι → Type u) (_ : ∀ i, AddCommGroup (G i))
      (_ : ∀ i, LinearOrder (G i)) (_ : ∀ i, IsOrderedAddMonoid (G i))
      (u : ∀ i, G i) (_ : ∀ i, Fact (0 ≤ u i)),
      (∀ i, 0 < u i) ∧
      ∃ φ : MVStarHom B (∀ i : ι, Set.Icc (-u i) (u i)),
        Function.Injective φ ∧ ∀ i : ι, Function.Surjective (fun x ↦ φ x i) := by
  let A := MVStarPosCone B; let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let ι := {P : PseudoMVIdeal A // P.IsPrime ∧ P.IsNormal}
  let G : ι → Type u := fun P ↦ UniversalGroup P.val.Quotient
  let hcomm (P : ι) := primeNormalQuotient_addComm MVAlgebra.mvAdd_comm P
  let hpc (P : ι) := isPseudoMVChain_primeNormalQuotient P
  let iA (P : ι) : AddCommGroup (G P) := UniversalGroup.toAddCommGroup (hcomm P)
  let iL (P : ι) : LinearOrder (G P) := UniversalGroup.toLinearOrder (hpc P)
  let iO (P : ι) : IsOrderedAddMonoid (G P) := UniversalGroup.toIsOrderedAddMonoid (hcomm P) (hpc P)
  let u (P : ι) : G P := universalUnit P.val.Quotient
  have hu (P : ι) : 0 < u P := UniversalGroup.universalUnit_pos_of_isPseudoMVChain (hpc P)
  let hf (P : ι) : Fact (0 ≤ u P) := ⟨(hu P).le⟩
  let _ := iA; let _ := iL; let _ := iO; let _ := hf; let e₀ := equivOrthogonalPairPosCone B
  let instC (P : ι) : MVAlgebra P.val.Quotient := toMVAlgebraOfAddComm P.val.Quotient (hcomm P)
  let qHom (P : ι) : @MVHom A P.val.Quotient _ (instC P) :=
    ⟨P.val.quotientMk, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  let ev (P : ι) := universalUnitIntervalEquiv P.val.Quotient
  let f (P : ι) := UnitIntervalPseudoMV.iccMVHom (G := G P) (u := u P)
  let eEq (P : ι) : P.val.Quotient ≃ Set.Icc (0 : G P) (u P) :=
    (ev P).toEquiv.trans UnitIntervalPseudoMV.iccEquiv
  let eHom (P : ι) : @MVHom P.val.Quotient (Set.Icc (0 : G P) (u P)) (instC P) _ :=
    ⟨eEq P, by change f P (ev P 0) = mvZero; rw [map_zero]; exact (f P).map_mvZero,
     fun x ↦ by change f P (ev P (pNegL x)) = _; rw [map_pNegL]; exact (f P).map_mvNeg _,
     fun x y ↦ by change f P (ev P (x + y)) = _; rw [map_add]; exact (f P).map_mvAdd _ _⟩
  let coord (P : ι) : MVStarHom B (Set.Icc (-u P) (u P)) :=
    ((MVStarOrthogonalPair.equivSymmInterval (u P)).toMVStarHom.comp
      (@MVHom.mapOrthogonalPair P.val.Quotient (Set.Icc (0 : G P) (u P)) (instC P) _
        (eHom P))).comp
      ((@MVHom.mapOrthogonalPair A P.val.Quotient _ (instC P) (qHom P)).comp e₀.toMVStarHom)
  let φ : MVStarHom B (∀ P : ι, Set.Icc (-u P) (u P)) :=
    ⟨fun x P ↦ coord P x, funext fun P ↦ (coord P).map_msZero, funext fun P ↦ (coord P).map_msOne,
     fun x ↦ funext fun P ↦ (coord P).map_msNeg x, fun x y ↦ funext fun P ↦ (coord P).map_msAdd x y⟩
  have hinj_pi : Function.Injective (primeNormalQuotientPi A) :=
    (primeNormalQuotientPi A).injective_iff_ker_eq_bot.mpr
      (by rw [ker_primeNormalQuotientPi]; exact MVAlgebra.isRepresentablePseudoMV A)
  refine ⟨ι, G, iA, iL, iO, u, hf, hu, φ, fun a b hab ↦ ?_, fun P ↦ ?_⟩
  · apply EquivLike.injective e₀
    have hP (P : ι) : P.val.quotientMk (e₀ a).val.1 = P.val.quotientMk (e₀ b).val.1 ∧
        P.val.quotientMk (e₀ a).val.2 = P.val.quotientMk (e₀ b).val.2 := by
      have hp := EquivLike.injective (MVStarOrthogonalPair.equivSymmInterval (u P)) (congrFun hab P)
      exact ⟨(eEq P).injective (congrArg (fun p : MVStarOrthogonalPair _ ↦ p.val.1) hp),
        (eEq P).injective (congrArg (fun p : MVStarOrthogonalPair _ ↦ p.val.2) hp)⟩
    exact Subtype.ext (Prod.ext (hinj_pi (funext fun P ↦ (hP P).1))
      (hinj_pi (funext fun P ↦ (hP P).2)))
  · have hchainC : @IsMVChain P.val.Quotient (instC P) := by
      let _ : MVAlgebra P.val.Quotient := instC P; rw [MVAlgebra.isMVChain_iff]
      exact ⟨(hpc P).nontrivial, fun x y ↦ ((hpc P).le_total x y).imp
        (le_iff_pNegL_add_eq_one x y).mp (le_iff_pNegL_add_eq_one y x).mp⟩
    exact ((MVStarOrthogonalPair.equivSymmInterval (u P)).surjective.comp
      (@mapOrthogonalPair_surjective_of_equiv P.val.Quotient _ (instC P) _
        (eHom P) (eEq P) rfl)).comp
      ((@mapOrthogonalPair_surjective_of_chain A P.val.Quotient _ (instC P) (qHom P)
        P.val.quotientMk_surjective hchainC).comp e₀.surjective)

/-- **Separation by symmetric intervals**: for any two distinct elements `a ≠ b` of an MV*-algebra
`B : Type u`, there exist a nontrivial totally ordered abelian group `(G, u)` in `Type u` with
`0 < u` and a surjective MV*-homomorphism `φ : MVStarHom B (Set.Icc (-u) u)` satisfying
`φ a ≠ φ b`. -/
theorem exists_totalAddCommGroup_hom_ne.{u} {B : Type u} [MVStarAlgebra B] {a b : B}
    (hab : a ≠ b) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (u : G) (_ : Fact (0 ≤ u)), 0 < u ∧
      ∃ φ : MVStarHom B (Set.Icc (-u) u), Function.Surjective φ ∧ φ a ≠ φ b := by
  obtain ⟨ι, G, iA, iL, iO, u, hf, hu, φ, hinj, hsurj⟩ := exists_subdirect_symmIcc_embedding B
  let _ := iA; let _ := iL; let _ := iO; let _ := hf
  have hne : φ a ≠ φ b := fun h ↦ hab (hinj h)
  obtain ⟨i, hi⟩ : ∃ i : ι, φ a i ≠ φ b i := by by_contra! hall; exact hne (funext hall)
  exact ⟨G i, iA i, iL i, iO i, u i, hf i, hu i,
    ⟨fun x ↦ φ x i, congrFun φ.map_msZero i, congrFun φ.map_msOne i,
      fun x ↦ congrFun (φ.map_msNeg x) i, fun x y ↦ congrFun (φ.map_msAdd x y) i⟩, hsurj i, hi⟩

end SubdirectRepresentation
end MVStarAlgebra

/-! ### Section 4: Piecewise-Linear Fourier–Motzkin Transfer & Standard Completeness -/

namespace MVStarTerm

/-- If an equation `t = s` fails in some MV*-algebra `B : Type u`, then it fails in the symmetric
interval `Set.Icc (-u) u` of some nontrivial totally ordered abelian group `(G, u)` in `Type u`
with `0 < u`. -/
theorem exists_totalAddCommGroup_symmIcc_eval_ne.{u, v} {V : Type v} {B : Type u} [MVStarAlgebra B]
    {t s : MVStarTerm V} {v : V → B} (hne : t.eval v ≠ s.eval v) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (u : G) (_ : Fact (0 ≤ u)), 0 < u ∧
      ∃ w : V → Set.Icc (-u) u, t.eval w ≠ s.eval w := by
  obtain ⟨G, iA, iL, iO, u, hf, hu, φ, _, hneφ⟩ :=
    MVStarAlgebra.exists_totalAddCommGroup_hom_ne hne
  let _ : AddCommGroup G := iA; let _ : LinearOrder G := iL
  let _ : IsOrderedAddMonoid G := iO; let _ : Fact (0 ≤ u) := hf
  exact ⟨G, iA, iL, iO, u, hf, hu, φ ∘ v, by rwa [← φ.map_eval v t, ← φ.map_eval v s]⟩

section PiecewiseLinearCone
open List (mem_cons mem_cons_self mem_cons_of_mem mem_append mem_append_left mem_append_right
  mem_dedup mem_ofFn)
open MVStarAlgebra (coe_msZero_symmIcc coe_msOne_symmIcc coe_msNeg_symmIcc coe_msAdd_symmIcc)

private def vars {V : Type*} : MVStarTerm V → List V
  | .var x => [x] | .zero => [] | .one => [] | .neg t => vars t | .add t₁ t₂ => vars t₁ ++ vars t₂

private def basisVec {m : ℕ} (k : Fin m) : Fin m → ℤ := fun i ↦ if i = k then 1 else 0

private lemma sum_basisVec {G : Type*} [AddCommGroup G] {m : ℕ} (k : Fin m) (x : Fin m → G) :
    ∑ i : Fin m, basisVec k i • x i = x k := by simp [basisVec]

private lemma sum_neg {G : Type*} [AddCommGroup G] {m : ℕ} (a : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (-a) i • x i = -(∑ i, a i • x i) := by
  simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib]

private lemma sum_add {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (a + b) i • x i = ∑ i, a i • x i + ∑ i, b i • x i := by
  simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

private lemma sum_sub {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → G) :
    ∑ i : Fin m, (a - b) i • x i = ∑ i, a i • x i - ∑ i, b i • x i := by
  have h (i : Fin m) : (a - b) i • x i = a i • x i - b i • x i := by
    rw [Pi.sub_apply, sub_zsmul]; abel
  simp_rw [h, Finset.sum_sub_distrib]

private lemma clamp_eq_neg_of_le {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u s : G} (hu : 0 ≤ u) (hs : s ≤ -u) : (-u) ⊔ (u ⊓ s) = -u := by
  rw [inf_eq_right.mpr (hs.trans ((neg_nonpos.mpr hu).trans hu)), sup_eq_left.mpr hs]

private lemma clamp_eq_self_of_mem {G : Type*} [AddCommGroup G] [LinearOrder G]
    {u s : G} (hlo : -u ≤ s) (hhi : s ≤ u) : (-u) ⊔ (u ⊓ s) = s := by
  rw [inf_eq_right.mpr hhi, sup_eq_right.mpr hlo]

private lemma clamp_eq_pos_of_le {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u s : G} (hu : 0 ≤ u) (hs : u ≤ s) : (-u) ⊔ (u ⊓ s) = u := by
  rw [inf_eq_left.mpr hs, sup_eq_right.mpr ((neg_nonpos.mpr hu).trans hu)]

private lemma mem_cons_elim {α : Type*} {p : α → Prop} {c : α} {l₁ l₂ : List α}
    (hc : p c) (h₁ : ∀ d ∈ l₁, p d) (h₂ : ∀ d ∈ l₂, p d) {d : α} (hd : d ∈ c :: (l₁ ++ l₂)) :
    p d := (mem_cons.mp hd).elim (fun h ↦ h ▸ hc) fun h ↦ (mem_append.mp h).elim (h₁ d) (h₂ d)

private lemma clamp_rat_lo {a b : ℚ} (h : 0 ≤ -1 - a - b) : (-1 : ℚ) ⊔ (1 ⊓ (a + b)) = -1 :=
  clamp_eq_neg_of_le zero_le_one (by linarith)

private lemma clamp_rat_mid {a b : ℚ} (h₁ : 0 ≤ a + b + 1) (h₂ : 0 ≤ 1 - a - b) :
    (-1 : ℚ) ⊔ (1 ⊓ (a + b)) = a + b := clamp_eq_self_of_mem (by linarith) (by linarith)

private lemma clamp_rat_hi {a b : ℚ} (h : 0 ≤ a + b - 1) : (-1 : ℚ) ⊔ (1 ⊓ (a + b)) = 1 :=
  clamp_eq_pos_of_le zero_le_one (by linarith)

private lemma exists_linear_cone_of_eval {V G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (vs : List V) (v : V → Set.Icc (-u) u)
    (r : MVStarTerm V) (hr : ∀ a ∈ vars r, a ∈ vs) :
    let x : Fin (vs.length + 1) → G := Fin.cons u fun i ↦ (v (vs.get i)).val
    ∃ (c : Fin (vs.length + 1) → ℤ) (ges : List (Fin (vs.length + 1) → ℤ)),
      ∑ i, c i • x i = (r.eval v).val ∧ (∀ b ∈ ges, 0 ≤ ∑ i, b i • x i) ∧
      ∀ (q : Fin (vs.length + 1) → ℚ) (w : V → Set.Icc (-1 : ℚ) 1),
        q 0 = 1 → (∀ i : Fin vs.length, (w (vs.get i)).val = q i.succ) →
        (∀ b ∈ ges, 0 ≤ ∑ i, b i • q i) → (r.eval w).val = ∑ i, c i • q i := by
  intro x; have hu : 0 ≤ u := Fact.out
  induction r with
  | var a =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hr a (by simp [vars]))
    exact ⟨basisVec i.succ, [], by rw [sum_basisVec]; exact congrArg (fun a ↦ (v a).val) hi,
      by simp, fun q w _ hw _ ↦ by rw [sum_basisVec, eval_var, ← hi, hw i]⟩
  | zero => exact ⟨0, [], by simp [coe_msZero_symmIcc], by simp,
      fun _ _ _ _ _ ↦ by simp [coe_msZero_symmIcc]⟩
  | one => exact ⟨basisVec 0, [], by rw [sum_basisVec]; rfl, by simp,
      fun q _ hq0 _ _ ↦ by rw [sum_basisVec, hq0, eval_one, coe_msOne_symmIcc]⟩
  | neg a ih =>
    obtain ⟨ca, gea, hca, hgea, hqa⟩ := ih hr
    exact ⟨-ca, gea, by rw [sum_neg, hca, eval_neg, coe_msNeg_symmIcc], hgea,
      fun q w hq0 hw hge ↦ by rw [sum_neg, eval_neg, coe_msNeg_symmIcc, hqa q w hq0 hw hge]⟩
  | add a b iha ihb =>
    obtain ⟨ca, gea, hca, hgea, hqa⟩ := iha fun _ hz ↦ hr _ (mem_append_left _ hz)
    obtain ⟨cb, geb, hcb, hgeb, hqb⟩ := ihb fun _ hz ↦ hr _ (mem_append_right _ hz)
    by_cases hlo : (a.eval v).val + (b.eval v).val ≤ -u
    · refine ⟨-basisVec 0, (-basisVec 0 - ca - cb) :: (gea ++ geb),
        by rw [sum_neg, sum_basisVec, eval_add, coe_msAdd_symmIcc, clamp_eq_neg_of_le hu hlo]; rfl,
        fun _ hd ↦ mem_cons_elim (by
          rw [sum_sub, sum_sub, sum_neg, sum_basisVec, hca, hcb, sub_sub]; exact sub_nonneg.mpr hlo)
          hgea hgeb hd, fun q w hq0 hw hge ↦ ?_⟩
      have hwa := hqa q w hq0 hw fun d hd ↦ hge d (mem_cons_of_mem _ (mem_append_left _ hd))
      have hwb := hqb q w hq0 hw fun d hd ↦ hge d (mem_cons_of_mem _ (mem_append_right _ hd))
      have hb := hge _ mem_cons_self
      rw [sum_sub, sum_sub, sum_neg, sum_basisVec, hq0, ← hwa, ← hwb] at hb
      rw [eval_add, coe_msAdd_symmIcc, clamp_rat_lo hb, sum_neg, sum_basisVec, hq0]
    · by_cases hhi : (a.eval v).val + (b.eval v).val ≤ u
      · have hlo' : -u ≤ (a.eval v).val + (b.eval v).val := le_of_not_ge hlo
        refine ⟨ca + cb, (ca + cb + basisVec 0) :: (basisVec 0 - ca - cb) :: (gea ++ geb),
          by rw [sum_add, hca, hcb, eval_add, coe_msAdd_symmIcc, clamp_eq_self_of_mem hlo' hhi],
          fun _ hd ↦ (mem_cons.mp hd).elim
            (fun h ↦ h ▸ by
              rw [sum_add, sum_add, sum_basisVec, hca, hcb]; exact neg_le_iff_add_nonneg.mp hlo')
            (fun hd' ↦ mem_cons_elim (by
              rw [sum_sub, sum_sub, sum_basisVec, hca, hcb, sub_sub]; exact sub_nonneg.mpr hhi)
              hgea hgeb hd'), fun q w hq0 hw hge ↦ ?_⟩
        have hwa := hqa q w hq0 hw fun d hd ↦
          hge d (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_append_left _ hd)))
        have hwb := hqb q w hq0 hw fun d hd ↦
          hge d (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_append_right _ hd)))
        have hb₁ := hge _ mem_cons_self; have hb₂ := hge _ (mem_cons_of_mem _ mem_cons_self)
        rw [sum_add, sum_add, sum_basisVec, hq0, ← hwa, ← hwb] at hb₁
        rw [sum_sub, sum_sub, sum_basisVec, hq0, ← hwa, ← hwb] at hb₂
        rw [eval_add, coe_msAdd_symmIcc, clamp_rat_mid hb₁ hb₂, sum_add, hwa, hwb]
      · have hhi' : u ≤ (a.eval v).val + (b.eval v).val := le_of_not_ge hhi
        refine ⟨basisVec 0, (ca + cb - basisVec 0) :: (gea ++ geb),
          by rw [sum_basisVec, eval_add, coe_msAdd_symmIcc, clamp_eq_pos_of_le hu hhi']; rfl,
          fun _ hd ↦ mem_cons_elim (by
            rw [sum_sub, sum_add, sum_basisVec, hca, hcb]; exact sub_nonneg.mpr hhi')
            hgea hgeb hd, fun q w hq0 hw hge ↦ ?_⟩
        have hwa := hqa q w hq0 hw fun d hd ↦ hge d (mem_cons_of_mem _ (mem_append_left _ hd))
        have hwb := hqb q w hq0 hw fun d hd ↦ hge d (mem_cons_of_mem _ (mem_append_right _ hd))
        have hb := hge _ mem_cons_self
        rw [sum_sub, sum_add, sum_basisVec, hq0, ← hwa, ← hwb] at hb
        rw [eval_add, coe_msAdd_symmIcc, clamp_rat_hi hb, sum_basisVec, hq0]

private lemma exists_rat_symmIcc_ne_of_orderedGroup_ne {V G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (hu : 0 < u)
    {t s : MVStarTerm V} {v : V → Set.Icc (-u) u} (hne : t.eval v ≠ s.eval v) :
    ∃ w : V → Set.Icc (-1 : ℚ) 1, t.eval w ≠ s.eval w := by
  classical
  let vs : List V := (vars t ++ vars s).dedup; have hnd : vs.Nodup := List.nodup_dedup _
  obtain ⟨ct, get, hct, hget, hqt⟩ :=
    exists_linear_cone_of_eval vs v t fun _ ha ↦ mem_dedup.mpr (mem_append_left _ ha)
  obtain ⟨cs, ges_, hcs, hges_, hqs⟩ :=
    exists_linear_cone_of_eval vs v s fun _ ha ↦ mem_dedup.mpr (mem_append_right _ ha)
  let x : Fin (vs.length + 1) → G := Fin.cons u fun i ↦ (v (vs.get i)).val
  have hne_val : (t.eval v).val ≠ (s.eval v).val := fun h ↦ hne (Subtype.ext h)
  let sep := if (s.eval v).val < (t.eval v).val then ct - cs else cs - ct
  let bndLo := List.ofFn (fun i : Fin vs.length ↦ basisVec 0 + basisVec i.succ)
  let bndHi := List.ofFn (fun i : Fin vs.length ↦ basisVec 0 - basisVec i.succ)
  obtain ⟨q, hq0, _, hq_ge, hq_gt⟩ :=
    Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup
      [] (bndLo ++ bndHi ++ get ++ ges_) [sep]
      ⟨x, hu, by simp, fun b hb ↦ by
          simp only [mem_append] at hb; rcases hb with ((h | h) | h) | h
          · obtain ⟨_, rfl⟩ := mem_ofFn.mp h
            rw [sum_add, sum_basisVec, sum_basisVec, add_comm]
            exact neg_le_iff_add_nonneg.mp (v _).property.1
          · obtain ⟨_, rfl⟩ := mem_ofFn.mp h
            rw [sum_sub, sum_basisVec, sum_basisVec]; exact sub_nonneg.mpr (v _).property.2
          · exact hget b h
          · exact hges_ b h,
        fun d hd ↦ by
          rw [List.mem_singleton.mp hd]; dsimp only [sep]; split_ifs with hlt
          · rw [sum_sub, hct, hcs]; exact sub_pos.mpr hlt
          · rw [sum_sub, hct, hcs]; exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne_val)⟩
  simp_rw [← zsmul_eq_mul] at hq_ge hq_gt
  have hlo (i : Fin vs.length) : -1 ≤ q i.succ := by
    have h := hq_ge (basisVec 0 + basisVec i.succ) (by simp [bndLo, mem_ofFn])
    rw [sum_add, sum_basisVec, sum_basisVec, hq0] at h; linarith
  have hhi (i : Fin vs.length) : q i.succ ≤ 1 := by
    have h := hq_ge (basisVec 0 - basisVec i.succ) (by simp [bndHi, mem_ofFn])
    rw [sum_sub, sum_basisVec, sum_basisVec, hq0] at h; linarith
  let w : V → Set.Icc (-1 : ℚ) 1 := fun a ↦
    if h : ∃ i : Fin vs.length, vs.get i = a then ⟨q (Classical.choose h).succ, hlo _, hhi _⟩
    else MVStarAlgebra.msZero
  have hw (i : Fin vs.length) : (w (vs.get i)).val = q i.succ := by
    have hex : ∃ j : Fin vs.length, vs.get j = vs.get i := ⟨i, rfl⟩
    simp only [w, hex, ↓reduceDIte]; rw [hnd.get_inj_iff.mp (Classical.choose_spec hex)]
  have hwt := hqt q w hq0 hw fun b hb ↦ hq_ge b (by simp [hb])
  have hws := hqs q w hq0 hw fun b hb ↦ hq_ge b (by simp [hb])
  refine ⟨w, fun heq ↦ ?_⟩
  have hcoe : (t.eval w).val = (s.eval w).val := congrArg Subtype.val heq
  rw [hwt, hws] at hcoe; have hsep := hq_gt sep mem_cons_self; dsimp only [sep] at hsep
  split_ifs at hsep <;> (rw [sum_sub] at hsep; linarith)

end PiecewiseLinearCone

section CompletenessTheorems
private def ratSymmIccToStandard : MVStarHom (Set.Icc (-1 : ℚ) 1) StandardMVStar where
  toFun x := ⟨(x.val : ℝ), by exact_mod_cast x.property.1, by exact_mod_cast x.property.2⟩
  map_msZero' := Subtype.ext (by simp)
  map_msOne' := Subtype.ext (by simp)
  map_msNeg' _ := Subtype.ext (by simp)
  map_msAdd' x y := Subtype.ext (by
    change (((-1 : ℚ) ⊔ ((1 : ℚ) ⊓ (x.val + y.val)) : ℚ) : ℝ) =
      (-1 : ℝ) ⊔ ((1 : ℝ) ⊓ ((x.val : ℝ) + (y.val : ℝ)))
    simp [Rat.cast_max, Rat.cast_min])

@[instance_reducible]
private def uliftRealAddCommGroup.{u} : AddCommGroup (ULift.{u} ℝ) :=
  Function.Injective.addCommGroup ULift.down ULift.down_injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma uliftRealIsOrderedAddMonoid.{u} :
    @IsOrderedAddMonoid (ULift.{u} ℝ) uliftRealAddCommGroup.{u}.toAddCommMonoid inferInstance :=
  @IsOrderedAddMonoid.mk (ULift.{u} ℝ) uliftRealAddCommGroup.{u}.toAddCommMonoid inferInstance
    (fun a b (h : a.down ≤ b.down) c ↦ add_le_add_left (α := ℝ) h c.down)
    (fun a b (h : a.down ≤ b.down) c ↦ add_le_add_right (α := ℝ) h c.down)

/-- **Lewin–Sagastume–Massey Equational Standard Completeness Theorem** (4-way `List.TFAE`,
universe-polymorphic in `Type u` and variable universe `Type v`): an MV*-algebra equation `t = s`
over any variable type `V : Type v` holds identically in all MV*-algebras in `Type u` iff it holds
in all symmetric intervals `Set.Icc (-u) u` of totally ordered abelian groups in `Type u`, iff it
holds in `StandardMVStar` (`Set.Icc (-1 : ℝ) 1`), iff it holds in `Set.Icc (-1 : ℚ) 1`. -/
theorem eval_eq_tfae.{u, v} {V : Type v} (t s : MVStarTerm V) :
    List.TFAE
      [∀ (B : Type u) [MVStarAlgebra B] (v : V → B), t.eval v = s.eval v,
       ∀ (G : Type u) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
         (u : G) [Fact (0 ≤ u)] (v : V → Set.Icc (-u) u), t.eval v = s.eval v,
       ∀ v : V → StandardMVStar, t.eval v = s.eval v,
       ∀ v : V → Set.Icc (-1 : ℚ) 1, t.eval v = s.eval v] := by
  tfae_have 1 → 2 := fun h G _ _ _ u _ v ↦ h (Set.Icc (-u) u) v
  tfae_have 2 → 3 := fun h v ↦ by
    let _ : AddCommGroup (ULift.{u} ℝ) := uliftRealAddCommGroup.{u}
    let _ : IsOrderedAddMonoid (ULift.{u} ℝ) := uliftRealIsOrderedAddMonoid.{u}
    let u₁ : ULift.{u} ℝ := ULift.up (1 : ℝ); let _ : Fact (0 ≤ u₁) := ⟨(zero_le_one : (0 : ℝ) ≤ 1)⟩
    let upHom : MVStarHom StandardMVStar (Set.Icc (-u₁) u₁) :=
      ⟨fun x ↦ ⟨ULift.up x.val, x.property.1, x.property.2⟩,
       Subtype.ext rfl, Subtype.ext rfl, fun _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩
    have hEq : upHom (t.eval v) = upHom (s.eval v) := by
      rw [MVStarHom.map_eval, MVStarHom.map_eval]; exact h (ULift.{u} ℝ) u₁ (upHom ∘ v)
    exact Subtype.ext (ULift.up_injective (congrArg Subtype.val hEq))
  tfae_have 3 → 4 := fun h v ↦ Subtype.ext (Rat.cast_injective (congrArg Subtype.val (by
    rw [MVStarHom.map_eval, MVStarHom.map_eval]; exact h (ratSymmIccToStandard ∘ v) :
      ratSymmIccToStandard (t.eval v) = ratSymmIccToStandard (s.eval v))))
  tfae_have 4 → 1 := by
    intro hQ B _ v; by_contra hne
    obtain ⟨G, iA, iL, iO, u, hf, hu, w, hneG⟩ := exists_totalAddCommGroup_symmIcc_eval_ne hne
    let _ := iA; let _ := iL; let _ := iO; let _ := hf
    obtain ⟨wQ, hwQ⟩ := exists_rat_symmIcc_ne_of_orderedGroup_ne hu hneG; exact hwQ (hQ wQ)
  tfae_finish

/-- An equation holds in all MV*-algebras in `Type u` iff it holds in all symmetric intervals
`Set.Icc (-u) u` of totally ordered abelian groups in `Type u`. -/
theorem forall_eval_eq_iff_symmIcc.{u, v} {V : Type v} (t s : MVStarTerm V) :
    (∀ (B : Type u) [MVStarAlgebra B] (v : V → B), t.eval v = s.eval v) ↔
      (∀ (G : Type u) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
        (u : G) [Fact (0 ≤ u)] (v : V → Set.Icc (-u) u), t.eval v = s.eval v) :=
  (eval_eq_tfae.{u, v} t s).out 1 2

/-- **Equational Standard Completeness Theorem** (`StandardMVStar` form): an equation holds in all
MV*-algebras in `Type u` iff it holds in `StandardMVStar` (`Set.Icc (-1 : ℝ) 1`). -/
theorem forall_eval_eq_iff_standardMVStar.{u, v} {V : Type v} (t s : MVStarTerm V) :
    (∀ (B : Type u) [MVStarAlgebra B] (v : V → B), t.eval v = s.eval v) ↔
      (∀ v : V → StandardMVStar, t.eval v = s.eval v) := (eval_eq_tfae.{u, v} t s).out 1 3

/-- **Equational Standard Completeness Theorem** (rational interval `Set.Icc (-1 : ℚ) 1` form):
an equation holds in all MV*-algebras in `Type u` iff it holds in `Set.Icc (-1 : ℚ) 1`. -/
theorem forall_eval_eq_iff_ratStandardMVStar.{u, v} {V : Type v} (t s : MVStarTerm V) :
    (∀ (B : Type u) [MVStarAlgebra B] (v : V → B), t.eval v = s.eval v) ↔
      (∀ v : V → Set.Icc (-1 : ℚ) 1, t.eval v = s.eval v) := (eval_eq_tfae.{u, v} t s).out 1 4

/-! ### Section 5: Positive and Negative Nontrivial Witnesses -/

/-- Positive witness: `x ⊕ (-x) = 0` holds identically in every MV*-algebra in `Type u`. -/
theorem forall_eval_add_neg_eq_zero.{u} :
    ∀ (B : Type u) [MVStarAlgebra B] (v : ℕ → B),
      (MVStarTerm.add (.var 0) (.neg (.var 0))).eval v =
        (MVStarTerm.zero : MVStarTerm ℕ).eval v := by
  rw [forall_eval_eq_iff_standardMVStar.{u}]; intro v; apply Subtype.ext
  change max (-1) (min 1 ((v 0 : ℝ) + -(v 0 : ℝ))) = 0; rw [add_neg_cancel]; norm_num

/-- Positive witness: Jordan decomposition `x⁺ ⊕ x⁻ = x` holds identically in every MV*-algebra
in `Type u`. -/
theorem forall_eval_posPart_add_negPart.{u} :
    ∀ (B : Type u) [MVStarAlgebra B] (v : ℕ → B),
      (MVStarTerm.add (MVStarTerm.posPart (.var 0)) (MVStarTerm.negPart (.var 0))).eval v =
        (MVStarTerm.var 0).eval v := fun _ _ v ↦ MVStarAlgebra.posPart_add_negPart (v 0)

/-- Negative witness: truncated MV*-addition is not associative in general; in `StandardMVStar`,
`(1 ⊕ 1) ⊕ (-1) = 0 ≠ 1 = 1 ⊕ (1 ⊕ (-1))`. -/
theorem not_forall_eval_add_assoc.{u} :
    ¬ (∀ (B : Type u) [MVStarAlgebra B] (v : ℕ → B),
      (MVStarTerm.add (.add (.var 0) (.var 1)) (.var 2)).eval v =
        (MVStarTerm.add (.var 0) (.add (.var 1) (.var 2))).eval v) := by
  rw [forall_eval_eq_iff_standardMVStar.{u}]; push Not
  refine ⟨fun n ↦ if n ≤ 1 then MVStarAlgebra.msOne else MVStarAlgebra.msNeg MVStarAlgebra.msOne,
    fun h ↦ ?_⟩
  have hval := congrArg Subtype.val h
  change max (-1) (min 1 (max (-1) (min 1 ((1 : ℝ) + 1)) + (-1))) =
    max (-1) (min 1 ((1 : ℝ) + max (-1) (min 1 ((1 : ℝ) + (-1))))) at hval
  norm_num at hval
end CompletenessTheorems
end MVStarTerm
