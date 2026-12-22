/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.SystemT

import Mathlib.Logic.Equiv.Basic

/-!
# Conservative Elimination of Product Types in Gödel's System $\mathrm{T}$

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that the binary-product extension of Gödel's System $\mathrm{T}$
(`SystemT.ProdType`, `SystemT.ProdTerm`, `SystemT.IsProdDefinable`) is a conservative extension of
pure System $\mathrm{T}$ (`SimpleType`, `SystemT.Term`, `SystemT.IsDefinable`) at every finite
simple type $\sigma$ (Troelstra 1973, §1.6; Kohlenbach 2008, §3.3).

Every product-extended finite type $\tau \in \mathrm{ProdType}$ flattens via componentwise
stack-currying to a finite list `ProdType.flatten τ` of pure simple types, accompanied by a
canonical semantic bijection `ProdType.flatEquiv τ : τ.carrier ≃ ProdType.TupleCarrier τ.flatten`.
Every well-typed term of product-extended System $\mathrm{T}$ translates structurally into a tuple
of pure System $\mathrm{T}$ terms (encoding primitive recursion at product-extended types via
continuation-passing primitive recursion at single pure simple types), and mutual reification and
reflection along `ProdType.ofSimple σ` extract for every closed term
`t : ProdClosedTerm (.ofSimple σ)` an explicit closed pure term `t.toPure : ClosedTerm σ` with
identical denotation (`ProdClosedTerm.eval_toPure`).

## Main definitions

- `SystemT.ProdType.curryArrows`, `SystemT.ProdType.flatten`, `SystemT.ProdType.TupleCarrier`,
  `SystemT.ProdType.flatEquiv`: stack-curried type flattening of product-extended finite types into
  lists of pure simple types and the canonical semantic carrier bijection.
- `SystemT.ProdClosedTerm.toPure`: syntactic extraction of a closed pure System $\mathrm{T}$ term
  from any closed $\mathrm{T}^\times$-term at an embedded pure type `ProdType.ofSimple σ`.

## Main results

- `SystemT.ProdClosedTerm.eval_toPure`: denotational soundness of `SystemT.ProdClosedTerm.toPure`.
- `SystemT.isDefinable_of_isProdDefinable`, `SystemT.isProdDefinable_iff_isDefinable`:
  conservativity of product-extended System $\mathrm{T}$ over pure System $\mathrm{T}$ at every
  simple type $\sigma$.
- `SystemT.exists_not_isProdDefinable_nat_fun`: existence of a function $\mathbb{N} \to
  \mathbb{N}$ not definable in product-extended System $\mathrm{T}$.

## References

- Anne Sjerp Troelstra, *Models and computability*, in *Metamathematical Investigation of
  Intuitionistic Arithmetic and Analysis*, Lecture Notes in Mathematics 344, Springer Berlin
  Heidelberg, 1973, pp. 97–174, §1.6, doi:10.1007/bfb0066739.
- Ulrich Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer-Verlag Berlin Heidelberg, 2008, §3.3,
  doi:10.1007/978-3-540-77533-1, ISBN 978-3-540-77532-4.
- Morten Heine Sørensen and Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Studies
  in Logic and the Foundations of Mathematics 149, Elsevier, Amsterdam, 2006,
  ISBN 978-0-444-52077-7.
* Chuangjie Xu, *A syntactic approach to continuity of T-definable functionals*,
  arXiv:1904.09794 (2019) (source licensed under CC BY 4.0).

## Tags

System T, product types, conservative extension, currying, primitive recursion
-/

public section

namespace SystemT

/-- Stack-ordered currying over a prefix context `Δ` of pure simple types:
`curryArrows [] τ = τ` and `curryArrows (σ :: Δ) τ = curryArrows Δ (.arrow σ τ)`. -/
@[expose, reducible] def ProdType.curryArrows : List SimpleType → SimpleType → SimpleType
  | [], τ => τ
  | σ :: Δ, τ => ProdType.curryArrows Δ (.arrow σ τ)

/-- Empty-prefix case of `ProdType.curryArrows`. -/
lemma ProdType.curryArrows_nil (τ : SimpleType) : ProdType.curryArrows [] τ = τ := rfl

/-- Cons-prefix case of `ProdType.curryArrows`. -/
lemma ProdType.curryArrows_cons (σ : SimpleType) (Δ : List SimpleType) (τ : SimpleType) :
    ProdType.curryArrows (σ :: Δ) τ = ProdType.curryArrows Δ (.arrow σ τ) := rfl

/-- List of pure simple types representing a `ProdType` via componentwise currying. -/
@[expose, reducible] def ProdType.flatten : ProdType → List SimpleType
  | .base => [.base]
  | .prod σ τ => σ.flatten ++ τ.flatten
  | .arrow σ τ => τ.flatten.map (ProdType.curryArrows σ.flatten)

/-- Ground-type case of `ProdType.flatten`. -/
lemma ProdType.flatten_base : ProdType.base.flatten = [.base] := rfl

/-- Product-type case of `ProdType.flatten`. -/
lemma ProdType.flatten_prod (σ τ : ProdType) :
    (ProdType.prod σ τ).flatten = σ.flatten ++ τ.flatten := rfl

/-- Arrow-type case of `ProdType.flatten`. -/
lemma ProdType.flatten_arrow (σ τ : ProdType) :
    (ProdType.arrow σ τ).flatten = τ.flatten.map (ProdType.curryArrows σ.flatten) := rfl

/-- Pure simple-type semantic carrier of a finite list of simple types as a right-nested Cartesian
product. -/
@[expose, reducible] def ProdType.TupleCarrier : List SimpleType → Type
  | [] => PUnit
  | σ :: Γ => σ.carrier × ProdType.TupleCarrier Γ

private def curryCarrierEquiv : (Γ : List SimpleType) → (τ : SimpleType) →
    (ProdType.TupleCarrier Γ → τ.carrier) ≃ (ProdType.curryArrows Γ τ).carrier
  | [], _ =>
    { toFun := fun f ↦ f PUnit.unit
      invFun := fun y _ ↦ y
      left_inv := fun _ ↦ funext fun u ↦ by cases u; rfl
      right_inv := fun _ ↦ rfl }
  | σ :: Γ, τ =>
    { toFun := fun f ↦ curryCarrierEquiv Γ (.arrow σ τ) (fun xs x ↦ f (x, xs))
      invFun := fun g p ↦ (curryCarrierEquiv Γ (.arrow σ τ)).symm g p.2 p.1
      left_inv := fun f ↦ funext fun ⟨x, xs⟩ ↦
        congrFun (congrFun ((curryCarrierEquiv Γ (.arrow σ τ)).symm_apply_apply _) xs) x
      right_inv := fun g ↦ (curryCarrierEquiv Γ (.arrow σ τ)).apply_symm_apply g }

private def tupleAppendEquiv : (Γ Δ : List SimpleType) →
    ProdType.TupleCarrier (Γ ++ Δ) ≃ ProdType.TupleCarrier Γ × ProdType.TupleCarrier Δ
  | [], _ =>
    { toFun := fun ys ↦ (PUnit.unit, ys)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, _⟩ ↦ by cases u; rfl }
  | _ :: Γ, Δ =>
    { toFun := fun ⟨x, rest⟩ ↦
        let p := tupleAppendEquiv Γ Δ rest
        ((x, p.1), p.2)
      invFun := fun ⟨⟨x, xs⟩, ys⟩ ↦ (x, (tupleAppendEquiv Γ Δ).symm (xs, ys))
      left_inv := fun ⟨_, rest⟩ ↦
        Prod.ext rfl ((tupleAppendEquiv Γ Δ).symm_apply_apply rest)
      right_inv := fun ⟨⟨x, xs⟩, ys⟩ ↦ by
        simp only [Equiv.apply_symm_apply] }

private def tupleMapCurryEquiv (Γ : List SimpleType) : (Δ : List SimpleType) →
    (ProdType.TupleCarrier Γ → ProdType.TupleCarrier Δ) ≃
      ProdType.TupleCarrier (Δ.map (ProdType.curryArrows Γ))
  | [] =>
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ _ ↦ PUnit.unit
      left_inv := fun _ ↦ funext fun _ ↦ rfl
      right_inv := fun u ↦ by cases u; rfl }
  | τ :: Δ =>
    { toFun := fun f ↦
        (curryCarrierEquiv Γ τ (fun xs ↦ (f xs).1),
         tupleMapCurryEquiv Γ Δ (fun xs ↦ (f xs).2))
      invFun := fun ⟨g, gs⟩ xs ↦
        ((curryCarrierEquiv Γ τ).symm g xs, (tupleMapCurryEquiv Γ Δ).symm gs xs)
      left_inv := fun f ↦ funext fun xs ↦ by
        apply Prod.ext
        · exact congrFun ((curryCarrierEquiv Γ τ).symm_apply_apply _) xs
        · exact congrFun ((tupleMapCurryEquiv Γ Δ).symm_apply_apply _) xs
      right_inv := fun ⟨g, gs⟩ ↦ by
        apply Prod.ext
        · exact (curryCarrierEquiv Γ τ).apply_symm_apply g
        · exact (tupleMapCurryEquiv Γ Δ).apply_symm_apply gs }

/-- Canonical semantic bijection `σ.carrier ≃ ProdType.TupleCarrier σ.flatten` for every
`σ : ProdType`. -/
def ProdType.flatEquiv : (σ : ProdType) → σ.carrier ≃ ProdType.TupleCarrier σ.flatten
  | .base =>
    { toFun := fun n ↦ (n, PUnit.unit)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, u⟩ ↦ by cases u; rfl }
  | .prod σ τ =>
    (Equiv.prodCongr σ.flatEquiv τ.flatEquiv).trans (tupleAppendEquiv σ.flatten τ.flatten).symm
  | .arrow σ τ =>
    (Equiv.arrowCongr σ.flatEquiv τ.flatEquiv).trans (tupleMapCurryEquiv σ.flatten τ.flatten)

private inductive TermTuple (Γ : List SimpleType) : List SimpleType → Type
  | nil : TermTuple Γ []
  | cons {σ : SimpleType} {Δ : List SimpleType} :
      Term Γ σ → TermTuple Γ Δ → TermTuple Γ (σ :: Δ)

private def TermTuple.eval {Γ : List SimpleType} :
    {Δ : List SimpleType} → TermTuple Γ Δ → Env Γ → ProdType.TupleCarrier Δ
  | [], .nil, _ => PUnit.unit
  | _ :: _, .cons t ts, γ => (t.eval γ, ts.eval γ)

private lemma TermTuple.eval_nil {Γ : List SimpleType} (γ : Env Γ) :
    (TermTuple.nil : TermTuple Γ []).eval γ = PUnit.unit := rfl

private lemma TermTuple.eval_cons {Γ : List SimpleType} {σ : SimpleType} {Δ : List SimpleType}
    (t : Term Γ σ) (ts : TermTuple Γ Δ) (γ : Env Γ) :
    (TermTuple.cons t ts).eval γ = (t.eval γ, ts.eval γ) := rfl

private def TermTuple.rename {Γ Γ' : List SimpleType} (r : Ren Γ Γ') :
    {Δ : List SimpleType} → TermTuple Γ Δ → TermTuple Γ' Δ
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (t.rename r) (ts.rename r)

private theorem TermTuple.eval_rename {Γ Γ' : List SimpleType} (r : Ren Γ Γ')
    {Δ : List SimpleType} (ts : TermTuple Γ Δ) (γ : Env Γ) (δ : Env Γ')
    (h : ∀ {τ} (v : Var Γ τ), (r v).eval δ = v.eval γ) :
    (ts.rename r).eval δ = ts.eval γ := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact Prod.ext (Term.eval_rename r t γ δ h) ih

private def TermTuple.append {Γ : List SimpleType} :
    {Δ₁ Δ₂ : List SimpleType} → TermTuple Γ Δ₁ → TermTuple Γ Δ₂ → TermTuple Γ (Δ₁ ++ Δ₂)
  | [], _, .nil, us => us
  | _ :: _, _, .cons t ts, us => .cons t (ts.append us)

private theorem TermTuple.eval_append {Γ : List SimpleType} {Δ₁ Δ₂ : List SimpleType}
    (ts : TermTuple Γ Δ₁) (us : TermTuple Γ Δ₂) (γ : Env Γ) :
    (ts.append us).eval γ = (tupleAppendEquiv Δ₁ Δ₂).symm (ts.eval γ, us.eval γ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact Prod.ext rfl ih

private def TermTuple.split {Γ : List SimpleType} :
    (Δ₁ Δ₂ : List SimpleType) → TermTuple Γ (Δ₁ ++ Δ₂) → TermTuple Γ Δ₁ × TermTuple Γ Δ₂
  | [], _, ts => (.nil, ts)
  | _ :: Δ₁, Δ₂, .cons t ts =>
    let p := TermTuple.split Δ₁ Δ₂ ts
    (.cons t p.1, p.2)

private theorem TermTuple.eval_split {Γ : List SimpleType} (Δ₁ Δ₂ : List SimpleType)
    (ts : TermTuple Γ (Δ₁ ++ Δ₂)) (γ : Env Γ) :
    ((TermTuple.split Δ₁ Δ₂ ts).1.eval γ, (TermTuple.split Δ₁ Δ₂ ts).2.eval γ) =
      tupleAppendEquiv Δ₁ Δ₂ (ts.eval γ) := by
  induction Δ₁ with
  | nil => rfl
  | cons σ Δ₁ ih =>
    cases ts with
    | cons t ts =>
      have ⟨h1, h2⟩ := Prod.ext_iff.mp (ih ts)
      exact Prod.ext (Prod.ext rfl h1) h2

private def envPrepend : {Δ Γ : List SimpleType} → ProdType.TupleCarrier Δ → Env Γ → Env (Δ ++ Γ)
  | [], _, PUnit.unit, γ => γ
  | _ :: _, _, (x, xs), γ => .cons x (envPrepend xs γ)

private def termLams : (Δ : List SimpleType) → {Γ : List SimpleType} → {τ : SimpleType} →
    Term (Δ ++ Γ) τ → Term Γ (ProdType.curryArrows Δ τ)
  | [], _, _, t => t
  | _ :: Δ, _, _, t => termLams Δ (.lam t)

private theorem eval_termLams (Δ : List SimpleType) {Γ : List SimpleType} {τ : SimpleType}
    (t : Term (Δ ++ Γ) τ) (γ : Env Γ) :
    (termLams Δ t).eval γ = curryCarrierEquiv Δ τ (fun xs ↦ t.eval (envPrepend xs γ)) := by
  induction Δ generalizing τ with
  | nil => rfl
  | cons σ Δ ih => exact ih (.lam t)

private def termApps {Γ : List SimpleType} :
    {Δ : List SimpleType} → {τ : SimpleType} →
      Term Γ (ProdType.curryArrows Δ τ) → TermTuple Γ Δ → Term Γ τ
  | [], _, t, .nil => t
  | _ :: _, _, t, .cons u us => .app (termApps t us) u

private theorem eval_termApps {Γ : List SimpleType} {Δ : List SimpleType}
    (us : TermTuple Γ Δ) {τ : SimpleType} (t : Term Γ (ProdType.curryArrows Δ τ)) (γ : Env Γ) :
    (termApps t us).eval γ = (curryCarrierEquiv Δ τ).symm (t.eval γ) (us.eval γ) := by
  induction us generalizing τ with
  | nil => rfl
  | @cons σ Δ u us ih =>
    exact congrFun (ih (τ := .arrow σ τ) t) (u.eval γ)

private def TermTuple.lams (Δ : List SimpleType) {Γ : List SimpleType} :
    {Ξ : List SimpleType} → TermTuple (Δ ++ Γ) Ξ →
      TermTuple Γ (Ξ.map (ProdType.curryArrows Δ))
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (termLams Δ t) (TermTuple.lams Δ ts)

private theorem TermTuple.eval_lams (Δ : List SimpleType) {Γ : List SimpleType}
    {Ξ : List SimpleType} (ts : TermTuple (Δ ++ Γ) Ξ) (γ : Env Γ) :
    (TermTuple.lams Δ ts).eval γ =
      tupleMapCurryEquiv Δ Ξ (fun xs ↦ ts.eval (envPrepend xs γ)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact Prod.ext (eval_termLams Δ t γ) ih

private def TermTuple.apps {Γ : List SimpleType} {Δ : List SimpleType} :
    {Ξ : List SimpleType} → TermTuple Γ (Ξ.map (ProdType.curryArrows Δ)) →
      TermTuple Γ Δ → TermTuple Γ Ξ
  | [], .nil, _ => .nil
  | _ :: _, .cons t ts, us => .cons (termApps t us) (TermTuple.apps ts us)

private theorem TermTuple.eval_apps {Γ : List SimpleType} {Δ Ξ : List SimpleType}
    (ts : TermTuple Γ (Ξ.map (ProdType.curryArrows Δ))) (us : TermTuple Γ Δ) (γ : Env Γ) :
    (TermTuple.apps ts us).eval γ =
      (tupleMapCurryEquiv Δ Ξ).symm (ts.eval γ) (us.eval γ) := by
  induction Ξ with
  | nil =>
    cases ts
    rfl
  | cons τ Ξ ih =>
    cases ts with
    | cons t ts => exact Prod.ext (eval_termApps us t γ) (ih ts)

@[reducible] private def flattenCtx : List ProdType → List SimpleType
  | [] => []
  | σ :: Γ => σ.flatten ++ flattenCtx Γ

private def flattenEnv : {Γ : List ProdType} → ProdEnv Γ → Env (flattenCtx Γ)
  | [], .nil => .nil
  | σ :: _, .cons x γ => envPrepend (σ.flatEquiv x) (flattenEnv γ)

private def headVarTuple : (Δ Γ : List SimpleType) → TermTuple (Δ ++ Γ) Δ
  | [], _ => .nil
  | _ :: Δ, Γ => .cons (.var .here) ((headVarTuple Δ Γ).rename fun v ↦ .there v)

private theorem eval_headVarTuple (Δ Γ : List SimpleType) (xs : ProdType.TupleCarrier Δ)
    (γ : Env Γ) :
    (headVarTuple Δ Γ).eval (envPrepend xs γ) = xs := by
  induction Δ with
  | nil => cases xs; rfl
  | cons σ Δ ih =>
    cases xs with
    | mk x xs =>
      apply Prod.ext
      · rfl
      · change ((headVarTuple Δ Γ).rename fun v ↦ .there v).eval (.cons x (envPrepend xs γ)) = xs
        rw [TermTuple.eval_rename (fun v ↦ .there v) _ (envPrepend xs γ)
          (.cons x (envPrepend xs γ)) (fun _ ↦ rfl)]
        exact ih xs

private def TermTuple.weakenPrefix (Δ : List SimpleType) {Γ Ξ : List SimpleType}
    (ts : TermTuple Γ Ξ) : TermTuple (Δ ++ Γ) Ξ :=
  match Δ with
  | [] => ts
  | _ :: Δ => (TermTuple.weakenPrefix Δ ts).rename fun v ↦ .there v

private theorem TermTuple.eval_weakenPrefix (Δ : List SimpleType) {Γ Ξ : List SimpleType}
    (ts : TermTuple Γ Ξ) (xs : ProdType.TupleCarrier Δ) (γ : Env Γ) :
    (TermTuple.weakenPrefix Δ ts).eval (envPrepend xs γ) = ts.eval γ := by
  induction Δ with
  | nil => cases xs; rfl
  | cons σ Δ ih =>
    cases xs with
    | mk x xs =>
      change ((TermTuple.weakenPrefix Δ ts).rename fun v ↦ .there v).eval
        (.cons x (envPrepend xs γ)) = ts.eval γ
      rw [TermTuple.eval_rename (fun v ↦ .there v) _ (envPrepend xs γ)
        (.cons x (envPrepend xs γ)) (fun _ ↦ rfl)]
      exact ih xs

private def elimVar : {Γ : List ProdType} → {σ : ProdType} →
    ProdVar Γ σ → TermTuple (flattenCtx Γ) σ.flatten
  | σ :: Γ, _, .here => headVarTuple σ.flatten (flattenCtx Γ)
  | τ :: _, _, .there v => TermTuple.weakenPrefix τ.flatten (elimVar v)

private theorem eval_elimVar {Γ : List ProdType} {σ : ProdType} (v : ProdVar Γ σ) (γ : ProdEnv Γ) :
    (elimVar v).eval (flattenEnv γ) = σ.flatEquiv (v.eval γ) := by
  induction v with
  | @here Γ σ =>
    cases γ with
    | cons x γ =>
      exact eval_headVarTuple σ.flatten (flattenCtx Γ) (σ.flatEquiv x) (flattenEnv γ)
  | @there Γ σ τ v ih =>
    cases γ with
    | cons x γ =>
      rw [elimVar, flattenEnv, TermTuple.eval_weakenPrefix]
      exact ih γ

private def termWeakenPrefix (Δ : List SimpleType) {Γ : List SimpleType} {τ : SimpleType}
    (t : Term Γ τ) : Term (Δ ++ Γ) τ :=
  match Δ with
  | [] => t
  | _ :: Δ => (termWeakenPrefix Δ t).weaken

private theorem eval_termWeakenPrefix (Δ : List SimpleType) {Γ : List SimpleType}
    {τ : SimpleType} (t : Term Γ τ) (xs : ProdType.TupleCarrier Δ) (γ : Env Γ) :
    (termWeakenPrefix Δ t).eval (envPrepend xs γ) = t.eval γ := by
  induction Δ with
  | nil => cases xs; rfl
  | cons σ Δ ih =>
    cases xs with
    | mk x xs =>
      change (termWeakenPrefix Δ t).weaken.eval (.cons x (envPrepend xs γ)) = t.eval γ
      rw [Term.eval_weaken]
      exact ih xs

private abbrev contType (Ξ : List SimpleType) (τ : SimpleType) : SimpleType :=
  .arrow (ProdType.curryArrows Ξ τ) τ

private def tupleNatRec {Ξ : List SimpleType} (a : ProdType.TupleCarrier Ξ)
    (f : ℕ → ProdType.TupleCarrier Ξ → ProdType.TupleCarrier Ξ) : ℕ → ProdType.TupleCarrier Ξ
  | 0 => a
  | n + 1 => f n (tupleNatRec a f n)

private theorem tupleNatRec_flatEquiv (ρ : ProdType) (a : ρ.carrier)
    (f : ℕ → ρ.carrier → ρ.carrier) (n : ℕ) :
    tupleNatRec (ρ.flatEquiv a)
      (fun k xs ↦ ρ.flatEquiv (f k (ρ.flatEquiv.symm xs))) n =
      ρ.flatEquiv (ProdType.natRec a f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tupleNatRec, ProdType.natRec_succ, ih, Equiv.symm_apply_apply]

private theorem contNatRec_eq {Ξ : List SimpleType} {τ : SimpleType}
    (a : ProdType.TupleCarrier Ξ)
    (f : ℕ → ProdType.TupleCarrier Ξ → ProdType.TupleCarrier Ξ) (n : ℕ) :
    natRec (ρ := contType Ξ τ)
      (fun k ↦ (curryCarrierEquiv Ξ τ).symm k a)
      (fun m r k ↦ r (curryCarrierEquiv Ξ τ (fun xs ↦ (curryCarrierEquiv Ξ τ).symm k (f m xs))))
      n = fun k ↦ (curryCarrierEquiv Ξ τ).symm k (tupleNatRec a f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := congrArg
      (fun (r : (contType Ξ τ).carrier) ↦ fun (k : (ProdType.curryArrows Ξ τ).carrier) ↦
        r (curryCarrierEquiv Ξ τ (fun xs ↦ (curryCarrierEquiv Ξ τ).symm k (f n xs)))) ih
    exact hstep.trans (funext fun k ↦ by simp only [tupleNatRec, Equiv.symm_apply_apply])

@[reducible] private def unpackRecStep {Ξ : List SimpleType}
    (f : ProdType.TupleCarrier
      ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])))
    (m : ℕ) (xs : ProdType.TupleCarrier Ξ) : ProdType.TupleCarrier Ξ :=
  (tupleMapCurryEquiv Ξ Ξ).symm
    ((tupleMapCurryEquiv [.base] (Ξ.map (ProdType.curryArrows Ξ))).symm f (m, PUnit.unit)) xs

private def contRecBase (Ξ : List SimpleType) (τ : SimpleType) {Γ : List SimpleType}
    (aTuple : TermTuple Γ Ξ) : Term Γ (contType Ξ τ) :=
  .lam (termApps (.var .here) (aTuple.rename fun v ↦ .there v))

private theorem eval_contRecBase (Ξ : List SimpleType) (τ : SimpleType) {Γ : List SimpleType}
    (aTuple : TermTuple Γ Ξ) (γ : Env Γ) :
    (contRecBase Ξ τ aTuple).eval γ = fun k ↦ (curryCarrierEquiv Ξ τ).symm k (aTuple.eval γ) := by
  funext (k : (ProdType.curryArrows Ξ τ).carrier)
  rw [contRecBase, Term.eval_lam]
  change (termApps (.var .here) (aTuple.rename fun v ↦ .there v)).eval (.cons k γ) = _
  rw [eval_termApps, Term.eval_var, Var.eval_here,
    TermTuple.eval_rename (fun v ↦ .there v) aTuple γ (.cons k γ) (fun _ ↦ rfl)]

private def contRecStep (Ξ : List SimpleType) (τ : SimpleType) {Γ : List SimpleType}
    (fTuple : TermTuple Γ
      ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base]))) :
    Term Γ (.arrow .base (.arrow (contType Ξ τ) (contType Ξ τ))) :=
  let ctxInner : List SimpleType := ProdType.curryArrows Ξ τ :: contType Ξ τ :: .base :: Γ
  let kVar : Term (Ξ ++ ctxInner) (ProdType.curryArrows Ξ τ) :=
    termWeakenPrefix Ξ (.var .here)
  let mVar : Term (Ξ ++ ctxInner) .base :=
    termWeakenPrefix Ξ (.var (.there (.there .here)))
  let fWeak : TermTuple (Ξ ++ ctxInner)
      ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])) :=
    TermTuple.weakenPrefix Ξ
      (TermTuple.weakenPrefix [ProdType.curryArrows Ξ τ, contType Ξ τ, .base] fTuple)
  let fAtM : TermTuple (Ξ ++ ctxInner) (Ξ.map (ProdType.curryArrows Ξ)) :=
    TermTuple.apps fWeak (.cons mVar .nil)
  let fApp : TermTuple (Ξ ++ ctxInner) Ξ :=
    TermTuple.apps fAtM (headVarTuple Ξ ctxInner)
  .lam (.lam (.lam (.app (.var (.there .here)) (termLams Ξ (termApps kVar fApp)))))

private theorem eval_contRecStep (Ξ : List SimpleType) (τ : SimpleType) {Γ : List SimpleType}
    (fTuple : TermTuple Γ
      ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])))
    (γ : Env Γ) :
    (contRecStep Ξ τ fTuple).eval γ =
      fun m r k ↦ r (curryCarrierEquiv Ξ τ (fun xs ↦
        (curryCarrierEquiv Ξ τ).symm k (unpackRecStep (fTuple.eval γ) m xs))) := by
  funext (m : SimpleType.base.carrier) (r : (contType Ξ τ).carrier)
    (k : (ProdType.curryArrows Ξ τ).carrier)
  change r ((termLams Ξ _).eval (.cons k (.cons r (.cons m γ)))) = _
  congr 1
  rw [eval_termLams]
  congr 1
  funext xs
  rw [eval_termApps, eval_termWeakenPrefix, TermTuple.eval_apps, TermTuple.eval_apps]
  have hweak :
      (TermTuple.weakenPrefix Ξ
        (TermTuple.weakenPrefix [ProdType.curryArrows Ξ τ, contType Ξ τ, .base] fTuple)).eval
          (envPrepend xs (.cons k (.cons r (.cons m γ)))) = fTuple.eval γ := by
    rw [TermTuple.eval_weakenPrefix]
    exact TermTuple.eval_weakenPrefix [ProdType.curryArrows Ξ τ, contType Ξ τ, .base] fTuple
      (k, r, m, PUnit.unit) γ
  rw [hweak, TermTuple.eval_cons, TermTuple.eval_nil, eval_termWeakenPrefix, eval_headVarTuple]
  rfl

private def contRecAppTerm (Ξ : List SimpleType) (τ : SimpleType) {Γ : List SimpleType}
    (aTuple : TermTuple Γ Ξ)
    (fTuple : TermTuple Γ ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])))
    (nTerm : Term Γ .base) : Term Γ (contType Ξ τ) :=
  .app (.app (.app (.primRec (contType Ξ τ)) (contRecBase Ξ τ aTuple))
    (contRecStep Ξ τ fTuple)) nTerm

private theorem eval_contRecAppTerm (Ξ : List SimpleType) (τ : SimpleType) {Γ : List SimpleType}
    (aTuple : TermTuple Γ Ξ)
    (fTuple : TermTuple Γ ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])))
    (nTerm : Term Γ .base) (γ : Env Γ) :
    (contRecAppTerm Ξ τ aTuple fTuple nTerm).eval γ =
      fun k ↦ (curryCarrierEquiv Ξ τ).symm k
        (tupleNatRec (aTuple.eval γ) (unpackRecStep (fTuple.eval γ)) (nTerm.eval γ)) :=
  (congrArg₂ (fun b s ↦ natRec (ρ := contType Ξ τ) b s (nTerm.eval γ))
    (eval_contRecBase Ξ τ aTuple γ) (eval_contRecStep Ξ τ fTuple γ)).trans
    (contNatRec_eq _ _ _)

private def varAppendRight {Ξ Γ : List SimpleType} {τ : SimpleType} : Var Ξ τ → Var (Ξ ++ Γ) τ
  | .here => .here
  | .there v => .there (varAppendRight v)

private def evalTupleVar {Ξ : List SimpleType} {τ : SimpleType} :
    Var Ξ τ → ProdType.TupleCarrier Ξ → τ.carrier
  | .here, (x, _) => x
  | .there v, (_, xs) => evalTupleVar v xs

private theorem eval_varAppendRight {Ξ Γ : List SimpleType} {τ : SimpleType}
    (v : Var Ξ τ) (xs : ProdType.TupleCarrier Ξ) (γ : Env Γ) :
    (varAppendRight v).eval (envPrepend xs γ) = evalTupleVar v xs := by
  induction v with
  | here => cases xs; rfl
  | there v ih =>
    cases xs with
    | mk _ xs => exact ih xs

private def tupleRecFrom {Γ : List SimpleType} (Ξ : List SimpleType)
    (aTuple : TermTuple Γ Ξ)
    (fTuple : TermTuple Γ ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])))
    (nTerm : Term Γ .base) :
    (Δ : List SimpleType) → (∀ {τ}, Var Δ τ → Var Ξ τ) → TermTuple Γ Δ
  | [], _ => .nil
  | τ :: Δ, emb =>
    let projK : Term Γ (ProdType.curryArrows Ξ τ) :=
      termLams Ξ (.var (varAppendRight (emb .here)))
    .cons (.app (contRecAppTerm Ξ τ aTuple fTuple nTerm) projK)
      (tupleRecFrom Ξ aTuple fTuple nTerm Δ (fun v ↦ emb (.there v)))

private theorem eval_tupleRecFrom {Γ : List SimpleType} (Ξ : List SimpleType)
    (aTuple : TermTuple Γ Ξ)
    (fTuple : TermTuple Γ ((Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])))
    (nTerm : Term Γ .base) (γ : Env Γ) (Δ : List SimpleType)
    (emb : ∀ {τ}, Var Δ τ → Var Ξ τ)
    (sub : ProdType.TupleCarrier Δ)
    (hsub : ∀ {τ} (v : Var Δ τ), evalTupleVar v sub =
      evalTupleVar (emb v)
        (tupleNatRec (aTuple.eval γ) (unpackRecStep (fTuple.eval γ)) (nTerm.eval γ))) :
    (tupleRecFrom Ξ aTuple fTuple nTerm Δ emb).eval γ = sub := by
  induction Δ with
  | nil => cases sub; rfl
  | cons τ Δ ih =>
    cases sub with
    | mk y ys =>
      apply Prod.ext
      · change ((contRecAppTerm Ξ τ aTuple fTuple nTerm).eval γ)
          ((termLams Ξ (.var (varAppendRight (emb .here)))).eval γ) = y
        rw [eval_contRecAppTerm, eval_termLams]
        dsimp only
        have hcancel := congrFun ((curryCarrierEquiv Ξ τ).symm_apply_apply
          (fun xs ↦ (Term.var (varAppendRight (emb .here))).eval (envPrepend xs γ)))
          (tupleNatRec (aTuple.eval γ) (unpackRecStep (fTuple.eval γ)) (nTerm.eval γ))
        rw [hcancel, Term.eval_var, eval_varAppendRight, ← hsub .here]
        rfl
      · exact ih (fun v ↦ emb (.there v)) ys (fun v ↦ hsub (.there v))

private def elimPrimRec (ρ : ProdType) {Γ : List SimpleType} :
    TermTuple Γ (ProdType.arrow ρ (.arrow (.arrow .base (.arrow ρ ρ)) (.arrow .base ρ))).flatten :=
  let Ξ := ρ.flatten
  let fTypes := (Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])
  let ctxA : List SimpleType := Ξ ++ Γ
  let ctxF : List SimpleType := fTypes ++ ctxA
  let ctxN : List SimpleType := .base :: ctxF
  let aTuple : TermTuple ctxN Ξ :=
    TermTuple.weakenPrefix [.base] (TermTuple.weakenPrefix fTypes (headVarTuple Ξ Γ))
  let fTuple : TermTuple ctxN fTypes :=
    TermTuple.weakenPrefix [.base] (headVarTuple fTypes ctxA)
  let nTerm : Term ctxN .base := .var .here
  let body : TermTuple ctxN Ξ :=
    tupleRecFrom Ξ aTuple fTuple nTerm Ξ (fun v ↦ v)
  TermTuple.lams Ξ (TermTuple.lams fTypes (TermTuple.lams [.base] body))

private theorem eval_elimPrimRec (ρ : ProdType) {Γ : List SimpleType} (γ : Env Γ) :
    (elimPrimRec ρ).eval γ =
      (ProdType.arrow ρ (.arrow (.arrow .base (.arrow ρ ρ)) (.arrow .base ρ))).flatEquiv
        (fun a f n ↦ ProdType.natRec a f n) := by
  let Ξ := ρ.flatten
  let fTypes := (Ξ.map (ProdType.curryArrows Ξ)).map (ProdType.curryArrows [.base])
  let outTypes := (Ξ.map (ProdType.curryArrows [.base])).map (ProdType.curryArrows fTypes)
  dsimp only [elimPrimRec]
  rw [TermTuple.eval_lams]
  change tupleMapCurryEquiv Ξ outTypes _ =
    tupleMapCurryEquiv Ξ outTypes (fun a ↦
      tupleMapCurryEquiv fTypes (Ξ.map (ProdType.curryArrows [.base])) (fun f ↦
        tupleMapCurryEquiv [.base] Ξ (fun n ↦
          ρ.flatEquiv (ProdType.natRec (ρ.flatEquiv.symm a)
            (fun m x ↦ ρ.flatEquiv.symm (unpackRecStep f m (ρ.flatEquiv x))) n.1))))
  congr 1; funext a
  rw [TermTuple.eval_lams]
  congr 1; funext f
  rw [TermTuple.eval_lams]
  congr 1; funext n
  rcases n with ⟨n, ⟨⟩⟩
  let nTup : ProdType.TupleCarrier [.base] := (n, PUnit.unit)
  have ha :
      (TermTuple.weakenPrefix [.base] (TermTuple.weakenPrefix fTypes (headVarTuple Ξ Γ))).eval
        (envPrepend nTup (envPrepend f (envPrepend a γ))) = a := by
    rw [TermTuple.eval_weakenPrefix, TermTuple.eval_weakenPrefix, eval_headVarTuple]
  have hf :
      (TermTuple.weakenPrefix [.base] (headVarTuple fTypes (Ξ ++ Γ))).eval
        (envPrepend nTup (envPrepend f (envPrepend a γ))) = f := by
    rw [TermTuple.eval_weakenPrefix, eval_headVarTuple]
  have hrec :
      tupleNatRec a (unpackRecStep f) n =
        ρ.flatEquiv (ProdType.natRec (ρ.flatEquiv.symm a)
          (fun m x ↦ ρ.flatEquiv.symm (unpackRecStep f m (ρ.flatEquiv x))) n) := by
    have htmp := tupleNatRec_flatEquiv ρ (ρ.flatEquiv.symm a)
      (fun m x ↦ ρ.flatEquiv.symm (unpackRecStep f m (ρ.flatEquiv x))) n
    simpa only [Equiv.apply_symm_apply] using htmp
  refine eval_tupleRecFrom Ξ _ _ _ (envPrepend nTup (envPrepend f (envPrepend a γ)))
    Ξ (fun v ↦ v) _ (fun v ↦ ?_)
  rw [ha, hf, ← hrec]
  rfl

private def elimTerm : {Γ : List ProdType} → {σ : ProdType} →
    ProdTerm Γ σ → TermTuple (flattenCtx Γ) σ.flatten
  | _, _, .var v => elimVar v
  | _, _, .lam (σ := σ) t => TermTuple.lams σ.flatten (elimTerm t)
  | _, _, .app t u => TermTuple.apps (elimTerm t) (elimTerm u)
  | _, _, .pair t u => TermTuple.append (elimTerm t) (elimTerm u)
  | _, _, .fst (σ := σ) (τ := τ) t => (TermTuple.split σ.flatten τ.flatten (elimTerm t)).1
  | _, _, .snd (σ := σ) (τ := τ) t => (TermTuple.split σ.flatten τ.flatten (elimTerm t)).2
  | _, _, .zero => .cons .zero .nil
  | _, _, .succ => .cons .succ .nil
  | _, _, .primRec ρ => elimPrimRec ρ

private theorem eval_elimTerm_split {Γ : List ProdType} {σ τ : ProdType}
    (t : ProdTerm Γ (.prod σ τ)) (γ : ProdEnv Γ)
    (ih : (elimTerm t).eval (flattenEnv γ) = (ProdType.prod σ τ).flatEquiv (t.eval γ)) :
    ((TermTuple.split σ.flatten τ.flatten (elimTerm t)).1.eval (flattenEnv γ),
     (TermTuple.split σ.flatten τ.flatten (elimTerm t)).2.eval (flattenEnv γ)) =
      (σ.flatEquiv (t.eval γ).1, τ.flatEquiv (t.eval γ).2) :=
  (TermTuple.eval_split σ.flatten τ.flatten (elimTerm t) (flattenEnv γ)).trans
    ((congrArg (tupleAppendEquiv σ.flatten τ.flatten) ih).trans
      ((tupleAppendEquiv σ.flatten τ.flatten).apply_symm_apply
        (σ.flatEquiv (t.eval γ).1, τ.flatEquiv (t.eval γ).2)))

private theorem eval_elimTerm {Γ : List ProdType} {σ : ProdType} (t : ProdTerm Γ σ)
    (γ : ProdEnv Γ) :
    (elimTerm t).eval (flattenEnv γ) = σ.flatEquiv (t.eval γ) := by
  induction t with
  | var v =>
    dsimp only [elimTerm]
    rw [ProdTerm.eval_var]
    exact eval_elimVar v γ
  | @lam Γ σ τ t ih =>
    dsimp only [elimTerm]
    rw [TermTuple.eval_lams]
    change tupleMapCurryEquiv σ.flatten τ.flatten
        (fun xs ↦ (elimTerm t).eval (envPrepend xs (flattenEnv γ))) =
      tupleMapCurryEquiv σ.flatten τ.flatten
        (fun xs ↦ τ.flatEquiv (t.eval (.cons (σ.flatEquiv.symm xs) γ)))
    congr 1
    funext xs
    have hcons : envPrepend xs (flattenEnv γ) =
        flattenEnv (.cons (σ.flatEquiv.symm xs) γ) := by
      rw [flattenEnv, Equiv.apply_symm_apply]
    rw [hcons, ih]
  | @app Γ σ τ t u iht ihu =>
    dsimp only [elimTerm]
    rw [TermTuple.eval_apps, iht γ, ihu γ]
    change (tupleMapCurryEquiv σ.flatten τ.flatten).symm
        (tupleMapCurryEquiv σ.flatten τ.flatten
          (fun xs ↦ τ.flatEquiv ((t.eval γ) (σ.flatEquiv.symm xs))))
        (σ.flatEquiv (u.eval γ)) =
      τ.flatEquiv ((t.eval γ) (u.eval γ))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  | @pair Γ σ τ t u iht ihu =>
    dsimp only [elimTerm]
    rw [TermTuple.eval_append, iht γ, ihu γ]
    rfl
  | @fst _ _ _ t ih => exact congrArg Prod.fst (eval_elimTerm_split t γ (ih γ))
  | @snd _ _ _ t ih => exact congrArg Prod.snd (eval_elimTerm_split t γ (ih γ))
  | zero => rfl
  | succ => rfl
  | primRec ρ =>
    dsimp only [elimTerm]
    rw [ProdTerm.eval_primRec]
    exact eval_elimPrimRec ρ (flattenEnv γ)

mutual
private def reifySimple : (σ : SimpleType) → (Γ : List SimpleType) →
    TermTuple Γ (ProdType.ofSimple σ).flatten → Term Γ σ
  | .base, _, .cons t .nil => t
  | .arrow σ₁ σ₂, Γ, ts =>
    .lam (reifySimple σ₂ (σ₁ :: Γ)
      (TermTuple.apps (ts.rename fun v ↦ .there v) (reflectSimple σ₁ (σ₁ :: Γ) (.var .here))))

private def reflectSimple : (σ : SimpleType) → (Γ : List SimpleType) →
    Term Γ σ → TermTuple Γ (ProdType.ofSimple σ).flatten
  | .base, _, t => .cons t .nil
  | .arrow σ₁ σ₂, Γ, t =>
    let Δ₁ := (ProdType.ofSimple σ₁).flatten
    TermTuple.lams Δ₁ (reflectSimple σ₂ (Δ₁ ++ Γ)
      (.app (termWeakenPrefix Δ₁ t) (reifySimple σ₁ (Δ₁ ++ Γ) (headVarTuple Δ₁ Γ))))
end

private theorem reify_reflect_eval (σ : SimpleType) :
    (∀ (Γ : List SimpleType) (ts : TermTuple Γ (ProdType.ofSimple σ).flatten) (γ : Env Γ),
      (reifySimple σ Γ ts).eval γ =
        (ProdType.carrierEquivOfSimple σ).symm
          ((ProdType.ofSimple σ).flatEquiv.symm (ts.eval γ))) ∧
    (∀ (Γ : List SimpleType) (t : Term Γ σ) (γ : Env Γ),
      (reflectSimple σ Γ t).eval γ =
        (ProdType.ofSimple σ).flatEquiv
          (ProdType.carrierEquivOfSimple σ (t.eval γ))) := by
  induction σ with
  | base =>
    refine ⟨fun _ ts γ ↦ ?_, fun _ _ _ ↦ rfl⟩
    cases ts with
    | cons t rest =>
      cases rest
      rfl
  | arrow σ₁ σ₂ ih₁ ih₂ =>
    refine ⟨fun Γ ts γ ↦ ?_, fun Γ t γ ↦ ?_⟩
    -- Step 1: evaluate reification at `arrow σ₁ σ₂` by reflecting the bound argument `x`.
    · funext x
      let Δ₁ := (ProdType.ofSimple σ₁).flatten
      let Δ₂ := (ProdType.ofSimple σ₂).flatten
      let ts' : TermTuple (σ₁ :: Γ) (Δ₂.map (ProdType.curryArrows Δ₁)) :=
        ts.rename fun v ↦ .there v
      let us' : TermTuple (σ₁ :: Γ) Δ₁ := reflectSimple σ₁ (σ₁ :: Γ) (.var .here)
      have hbody : (reifySimple (.arrow σ₁ σ₂) Γ ts).eval γ x =
          (reifySimple σ₂ (σ₁ :: Γ) (TermTuple.apps ts' us')).eval (.cons x γ) := rfl
      have hts' : ts'.eval (.cons x γ) = ts.eval γ :=
        TermTuple.eval_rename (fun v ↦ .there v) ts γ (.cons x γ) (fun _ ↦ rfl)
      have hus' : us'.eval (.cons x γ) =
          (ProdType.ofSimple σ₁).flatEquiv (ProdType.carrierEquivOfSimple σ₁ x) :=
        ih₁.2 (σ₁ :: Γ) (.var .here) (.cons x γ)
      have happs : (TermTuple.apps ts' us').eval (.cons x γ) =
          (tupleMapCurryEquiv Δ₁ Δ₂).symm (ts.eval γ)
            ((ProdType.ofSimple σ₁).flatEquiv (ProdType.carrierEquivOfSimple σ₁ x)) := by
        rw [TermTuple.eval_apps, hts', hus']
      exact hbody.trans ((ih₂.1 (σ₁ :: Γ) (TermTuple.apps ts' us') (.cons x γ)).trans
        (congrArg (fun z ↦ (ProdType.carrierEquivOfSimple σ₂).symm
          ((ProdType.ofSimple σ₂).flatEquiv.symm z)) happs))
    -- Step 2: evaluate reflection at `arrow σ₁ σ₂` by reifying the flattened prefix variables.
    · let Δ₁ := (ProdType.ofSimple σ₁).flatten
      let body : Term (Δ₁ ++ Γ) σ₂ :=
        .app (termWeakenPrefix Δ₁ t) (reifySimple σ₁ (Δ₁ ++ Γ) (headVarTuple Δ₁ Γ))
      have hlams : (reflectSimple (.arrow σ₁ σ₂) Γ t).eval γ =
          (TermTuple.lams Δ₁ (reflectSimple σ₂ (Δ₁ ++ Γ) body)).eval γ := rfl
      refine hlams.trans ((TermTuple.eval_lams Δ₁ (reflectSimple σ₂ (Δ₁ ++ Γ) body) γ).trans
        (congrArg (tupleMapCurryEquiv Δ₁ (ProdType.ofSimple σ₂).flatten) (funext fun xs ↦ ?_)))
      refine (ih₂.2 (Δ₁ ++ Γ) body (envPrepend xs γ)).trans
        (congrArg (fun y ↦ (ProdType.ofSimple σ₂).flatEquiv (ProdType.carrierEquivOfSimple σ₂ y))
          ?_)
      have happ : body.eval (envPrepend xs γ) =
          (termWeakenPrefix Δ₁ t).eval (envPrepend xs γ)
            ((reifySimple σ₁ (Δ₁ ++ Γ) (headVarTuple Δ₁ Γ)).eval (envPrepend xs γ)) := rfl
      refine happ.trans ?_
      rw [eval_termWeakenPrefix, ih₁.1 (Δ₁ ++ Γ) (headVarTuple Δ₁ Γ) (envPrepend xs γ),
        eval_headVarTuple]
      rfl

/-- Syntactic extraction of a closed pure System $\mathrm{T}$ term `t.toPure : ClosedTerm σ` from
any closed product-extended System $\mathrm{T}$ term `t : ProdClosedTerm (.ofSimple σ)`. -/
def ProdClosedTerm.toPure {σ : SimpleType} (t : ProdClosedTerm (.ofSimple σ)) : ClosedTerm σ :=
  reifySimple σ [] (elimTerm t)

/-- Denotational soundness of `ProdClosedTerm.toPure`: `t.toPure.eval` equals
`(ProdType.carrierEquivOfSimple σ).symm t.eval` for every `σ : SimpleType` and every closed term
`t : ProdClosedTerm (.ofSimple σ)`. -/
@[simp, grind =]
theorem ProdClosedTerm.eval_toPure {σ : SimpleType} (t : ProdClosedTerm (.ofSimple σ)) :
    t.toPure.eval = (ProdType.carrierEquivOfSimple σ).symm t.eval := by
  rw [ProdClosedTerm.toPure, ClosedTerm.eval_def, (reify_reflect_eval σ).1 [] (elimTerm t) .nil]
  have heval : (elimTerm t).eval .nil = (ProdType.ofSimple σ).flatEquiv t.eval :=
    eval_elimTerm t .nil
  rw [heval, Equiv.symm_apply_apply]

/-- Conservative product elimination for Gödel's System $\mathrm{T}$: for every pure simple type
`σ : SimpleType` and functional `f : σ.carrier`, if `ProdType.carrierEquivOfSimple σ f` is
definable in product-extended System $\mathrm{T}$, then `f` is definable in pure System
$\mathrm{T}$. -/
theorem isDefinable_of_isProdDefinable {σ : SimpleType} {f : σ.carrier}
    (hf : IsProdDefinable (ProdType.carrierEquivOfSimple σ f)) : IsDefinable f := by
  obtain ⟨t, ht⟩ := hf
  refine ⟨t.toPure, ?_⟩
  rw [ProdClosedTerm.eval_toPure, ht, Equiv.symm_apply_apply]

/-- Exact equivalence between definability in product-extended System $\mathrm{T}$ and definability
in pure System $\mathrm{T}$ at every simple type `σ : SimpleType`. -/
theorem isProdDefinable_iff_isDefinable {σ : SimpleType} {f : σ.carrier} :
    IsProdDefinable (ProdType.carrierEquivOfSimple σ f) ↔ IsDefinable f :=
  ⟨isDefinable_of_isProdDefinable, isProdDefinable_of_isDefinable⟩

/-- Non-tautology witness for `IsProdDefinable`: there exists a function $f : \mathbb{N} \to
\mathbb{N}$ that is not definable in product-extended System $\mathrm{T}$. -/
theorem exists_not_isProdDefinable_nat_fun :
    ∃ f : (ProdType.arrow .base .base).carrier, ¬ IsProdDefinable (σ := .arrow .base .base) f := by
  obtain ⟨f, hf⟩ := exists_not_isDefinable_nat_fun
  refine ⟨ProdType.carrierEquivOfSimple (.arrow .base .base) f, fun hprod ↦ ?_⟩
  exact hf (isDefinable_of_isProdDefinable (σ := .arrow .base .base) hprod)

example : IsProdDefinable (ProdType.carrierEquivOfSimple (.arrow .base .base) Nat.succ) :=
  isProdDefinable_iff_isDefinable.mpr ⟨Term.succ, rfl⟩

example :
    (ProdClosedTerm.toPure (σ := .base)
      (.fst (.pair .zero (.app .succ .zero)))).eval = (0 : ℕ) := by
  rw [ProdClosedTerm.eval_toPure, ProdClosedTerm.eval_def]
  rfl

end SystemT

end
