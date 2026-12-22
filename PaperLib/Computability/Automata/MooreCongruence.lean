/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Bisimulation
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Order.Setoid.Basic
public import TauCeti.Computability.DFAO

import Mathlib.Tactic.FinCases

/-!
# Sufficient Congruences, Minimal Refinements, and Autobisimulations for Moore Machines

This module extends the canonical `TauCeti.DFAO` carrier (deterministic transition systems with
state outputs / Moore machines) with general transition-congruence, minimal sufficient refinement,
and autobisimulation theory over arbitrary universes, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Transition structure, strong connectedness, and canonical carriers**: `TauCeti.DFAO.free`
  (free transition system on `List α`), `TauCeti.DFAO.IsStronglyConnected`, `TauCeti.DFAO.toLTS`
  (bridge to `SetRel` labeled transition systems), and `TauCeti.DFAO.freeMonoidAction` (right
  `(FreeMonoid α)ᵐᵒᵖ` action).
- **Transition morphisms (`TauCeti.DFAO.Hom`, `TauCeti.DFAO.Iso`)**: transition-preserving maps,
  epimorphisms, and bijective transition isomorphisms (ignoring start states/outputs, matching
  deterministic transition system homomorphisms).
- **Sufficient congruences and minimal sufficient refinements (`TauCeti.DFAO.IsSufficient`,
  `TauCeti.DFAO.quotient`, `TauCeti.DFAO.msr`)**: right-congruences preserved by steps and word
  evaluation, quotient machines `TauCeti.DFAO.quotient`, pullback isomorphism along epimorphisms
  (`TauCeti.DFAO.quotientComapIso`), existence and uniqueness of the minimal sufficient refinement
  `TauCeti.DFAO.msr`, commutation of `TauCeti.DFAO.msr` with homomorphisms
  (`TauCeti.DFAO.msr_comap`), and union-closure under generated equivalence
  (`TauCeti.DFAO.isSufficient_iSup_eqvGen`).
- **Output invariants and autobisimulations (`TauCeti.DFAO.outputKer`,
  `TauCeti.DFAO.IsOutputInvariant`, `TauCeti.DFAO.IsOutputClosed`,
  `TauCeti.DFAO.quotientOutput`, `TauCeti.DFAO.IsAutobisimulation`)**: output-kernel equivalence
  $E_h$, quotient output descent under $E$-invariance, autobisimulation symmetry characterization
  (`TauCeti.DFAO.exists_nontrivial_autobisimulation_iff_msr_ne_bot`), automorphism corollary
  (`TauCeti.DFAO.msr_ne_bot_of_nontrivial_automorphism`), and strongly connected separation
  witnesses.

## Main definitions

- `TauCeti.DFAO.free`, `TauCeti.DFAO.IsStronglyConnected`, `TauCeti.DFAO.toLTS`,
  `TauCeti.DFAO.freeMonoidAction`: free Moore machine, strong connectedness, relational LTS bridge,
  and right free-monoid action.
- `TauCeti.DFAO.Hom`, `TauCeti.DFAO.Hom.id`, `TauCeti.DFAO.Hom.comp`,
  `TauCeti.DFAO.Hom.IsEpimorphism`, `TauCeti.DFAO.Iso`, `TauCeti.DFAO.Iso.toHom`,
  `TauCeti.DFAO.Iso.refl`, `TauCeti.DFAO.Iso.symm`, `TauCeti.DFAO.Iso.trans`,
  `TauCeti.DFAO.Iso.ofBijective`: transition homomorphisms, epimorphisms, and isomorphisms.
- `TauCeti.DFAO.IsSufficient`, `TauCeti.DFAO.quotient`, `TauCeti.DFAO.quotientMkHom`,
  `TauCeti.DFAO.quotientBotIso`, `TauCeti.DFAO.quotientComapIso`,
  `TauCeti.DFAO.IsMinimalSufficientRefinement`, `TauCeti.DFAO.msr`: sufficient congruences,
  quotient machines, canonical quotient isomorphisms, and minimal sufficient refinements.
- `TauCeti.DFAO.outputKer`, `TauCeti.DFAO.IsOutputInvariant`, `TauCeti.DFAO.IsOutputClosed`,
  `TauCeti.DFAO.quotientOutput`, `TauCeti.DFAO.quotientWithOutput`,
  `TauCeti.DFAO.IsAutobisimulation`: output kernel, output invariance/closure, output-preserving
  quotient machines, and autobisimulations.

## Main results

- `TauCeti.DFAO.evalFrom_free`, `TauCeti.DFAO.eval_free`,
  `TauCeti.DFAO.isSufficient_bot`, `TauCeti.DFAO.isSufficient_top`,
  `TauCeti.DFAO.isSufficient_ker`, `TauCeti.DFAO.isSufficient_comap`,
  `TauCeti.DFAO.quotientMkHom_epimorphism`: free-machine evaluation, canonical sufficient
  congruences, and quotient epimorphisms.
- `TauCeti.DFAO.isMinimalSufficientRefinement_msr`,
  `TauCeti.DFAO.isMinimalSufficientRefinement_unique`,
  `TauCeti.DFAO.existsUnique_isMinimalSufficientRefinement`, `TauCeti.DFAO.msr_idem`,
  `TauCeti.DFAO.msr_mono`, `TauCeti.DFAO.msr_comap`,
  `TauCeti.DFAO.isSufficient_iSup_eqvGen`: existence, uniqueness, idempotence, monotonicity,
  homomorphism commutation, and union-closure for minimal sufficient refinements.
- `TauCeti.DFAO.isAutobisimulation_iff_setRel`, `TauCeti.DFAO.isAutobisimulation_msr`,
  `TauCeti.DFAO.IsAutobisimulation.subset_msr`,
  `TauCeti.DFAO.exists_nontrivial_autobisimulation_iff_msr_ne_bot`,
  `TauCeti.DFAO.msr_ne_bot_of_nontrivial_automorphism`: Kripke bisimulation bridge, symmetry
  characterization, and automorphism theorem.
- `TauCeti.DFAO.exists_nontrivial_stronglyConnected_msr_ne_bot`,
  `TauCeti.DFAO.exists_nontrivial_stronglyConnected_msr_eq_bot`: strongly connected separation
  witnesses distinguishing `msr outputKer ≠ ⊥` from `msr outputKer = ⊥`.

## References

* [S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, *Handbook of logic in computer science. Vol. 3:
  Semantic structures*][abramsky_gabbay_maibaum_1994] (1994), Clarendon Press, Oxford, Labeled
  transition systems, bisimulations, and coinductive equivalence, ISBN 0-19-853762-X, Zbl
  0829.68111.
* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Ch. 1 and Ch. 4 (Congruences, lattice joins, quotient morphisms, and monoid acts),
  ISBN 0-19-851194-9.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts 88, Ch. 2 (Deterministic finite-state automata,
  quotients, and minimization), doi:10.1017/9781316588246, ISBN 978-1-107-15235-9.
* Vadim K. Weinstein, Tamara Alshammari, Kalle G. Timperi, Mehdi Bennis, Steven M. LaValle, *An
  Internal Model Principle For Robots*, arXiv:2406.11237 (2024) (source licensed under CC BY
  4.0).

## Tags

Moore machine, DFAO, sufficient congruence, minimal sufficient refinement, quotient automaton,
autobisimulation
-/

public section

universe u v w x y z

namespace TauCeti.DFAO

section FreeAndBridges

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- The free Moore machine generated by alphabet `α` with state space `List α`, initial state `[]`,
transition `(w, a) ↦ w ++ [a]`, and identity output. -/
@[expose]
def free (α : Type u) : TauCeti.DFAO α (List α) (List α) where
  step w a := w ++ [a]
  start := []
  output w := w

/-- Definitional expansion of `TauCeti.DFAO.free`. -/
lemma free_def (α : Type u) :
    free α = ⟨fun w a ↦ w ++ [a], [], id⟩ := rfl

/-- Single transition step in `TauCeti.DFAO.free`. -/
@[simp]
theorem free_step (w : List α) (a : α) : (free α).step w a = w ++ [a] := rfl

/-- Initial state of `TauCeti.DFAO.free`. -/
@[simp]
theorem free_start : (free α).start = [] := rfl

/-- Output map of `TauCeti.DFAO.free`. -/
@[simp]
theorem free_output (w : List α) : (free α).output w = w := rfl

/-- Extended evaluation in `TauCeti.DFAO.free` concatenates words. -/
@[simp]
theorem evalFrom_free (u v : List α) : (free α).evalFrom u v = u ++ v := by
  induction v using List.reverseRecOn with
  | nil => rw [evalFrom_nil, List.append_nil]
  | append_singleton v a ih =>
    rw [evalFrom_append_singleton, ih, free_step, List.append_assoc]

/-- Root evaluation in `TauCeti.DFAO.free` is the identity on words. -/
@[simp]
theorem eval_free (w : List α) : (free α).eval w = w := by
  simp only [eval_eq_evalFrom, free_start, evalFrom_free, List.nil_append]

/-- A Moore machine `M` is strongly connected if every state is reachable from every other state
by a finite input word. -/
@[expose]
def IsStronglyConnected (M : TauCeti.DFAO α σ Δ) : Prop :=
  ∀ s s' : σ, ∃ w : List α, M.evalFrom s w = s'

/-- Definitional expansion of `TauCeti.DFAO.IsStronglyConnected`. -/
lemma isStronglyConnected_def (M : TauCeti.DFAO α σ Δ) :
    M.IsStronglyConnected = ∀ s s' : σ, ∃ w : List α, M.evalFrom s w = s' := rfl

/-- Characterization of strong connectedness in terms of `evalFrom`. -/
@[simp]
theorem isStronglyConnected_iff (M : TauCeti.DFAO α σ Δ) :
    M.IsStronglyConnected ↔ ∀ s s' : σ, ∃ w : List α, M.evalFrom s w = s' := Iff.rfl

/-- Relational labeled transition system `α → SetRel σ σ` induced by `M.step`. -/
@[expose]
def toLTS (M : TauCeti.DFAO α σ Δ) : α → SetRel σ σ :=
  fun a ↦ Function.graph (fun s ↦ M.step s a)

/-- Definitional expansion of `TauCeti.DFAO.toLTS`. -/
lemma toLTS_def (M : TauCeti.DFAO α σ Δ) :
    M.toLTS = fun a ↦ Function.graph (fun s ↦ M.step s a) := rfl

/-- Membership characterization for `M.toLTS`. -/
@[simp]
theorem mem_toLTS_iff (M : TauCeti.DFAO α σ Δ) (a : α) (s s' : σ) :
    (s, s') ∈ M.toLTS a ↔ M.step s a = s' :=
  Iff.rfl

/-- Right action of `(FreeMonoid α)ᵐᵒᵖ` on the state space `σ` induced by `M.evalFrom`. -/
@[expose, instance_reducible]
def freeMonoidAction (M : TauCeti.DFAO α σ Δ) : MulAction (FreeMonoid α)ᵐᵒᵖ σ where
  smul w s := M.evalFrom s (MulOpposite.unop w).toList
  one_smul s := by
    change M.evalFrom s (MulOpposite.unop (1 : (FreeMonoid α)ᵐᵒᵖ)).toList = s
    rw [MulOpposite.unop_one, FreeMonoid.toList_one, evalFrom_nil]
  mul_smul u v s := by
    change M.evalFrom s (MulOpposite.unop (u * v)).toList =
      M.evalFrom (M.evalFrom s (MulOpposite.unop v).toList) (MulOpposite.unop u).toList
    rw [MulOpposite.unop_mul, FreeMonoid.toList_mul, evalFrom_append]

/-- Characterization of scalar multiplication under `M.freeMonoidAction`. -/
@[simp]
theorem freeMonoidAction_smul (M : TauCeti.DFAO α σ Δ) (w : (FreeMonoid α)ᵐᵒᵖ) (s : σ) :
    @HSMul.hSMul (FreeMonoid α)ᵐᵒᵖ σ σ (@instHSMul _ _ M.freeMonoidAction.toSMul) w s =
      M.evalFrom s (MulOpposite.unop w).toList := rfl

end FreeAndBridges

section Morphisms

variable {α : Type u} {σ₀ : Type v} {σ₁ : Type w} {σ₂ : Type x}
variable {Δ₀ : Type y} {Δ₁ : Type z}

/-- A transition homomorphism from `M₀` to `M₁` is a state map `σ₀ → σ₁` commuting with
single-step transitions. -/
@[ext]
structure Hom (M₀ : TauCeti.DFAO α σ₀ Δ₀) (M₁ : TauCeti.DFAO α σ₁ Δ₁) where
  /-- Underlying map on state spaces. -/
  toFun : σ₀ → σ₁
  /-- Preservation of transition steps. -/
  map_step' : ∀ s : σ₀, ∀ a : α, toFun (M₀.step s a) = M₁.step (toFun s) a

instance {M₀ : TauCeti.DFAO α σ₀ Δ₀} {M₁ : TauCeti.DFAO α σ₁ Δ₁} :
    FunLike (Hom M₀ M₁) σ₀ σ₁ where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace Hom

variable {Δ₂ : Type*} {M₀ : TauCeti.DFAO α σ₀ Δ₀} {M₁ : TauCeti.DFAO α σ₁ Δ₁}
  {M₂ : TauCeti.DFAO α σ₂ Δ₂}

/-- Homomorphisms commute with single-step transitions. -/
@[simp]
theorem map_step (f : Hom M₀ M₁) (s : σ₀) (a : α) :
    f (M₀.step s a) = M₁.step (f s) a :=
  f.map_step' s a

/-- Homomorphisms commute with extended word evaluation `evalFrom`. -/
@[simp]
theorem map_evalFrom (f : Hom M₀ M₁) (s : σ₀) (w : List α) :
    f (M₀.evalFrom s w) = M₁.evalFrom (f s) w := by
  induction w generalizing s with
  | nil => simp only [evalFrom_nil]
  | cons a w ih => simp only [evalFrom_cons, map_step, ih]

/-- Identity transition homomorphism on `M`. -/
@[expose]
def id (M : TauCeti.DFAO α σ₀ Δ₀) : Hom M M where
  toFun s := s
  map_step' _ _ := rfl

/-- Application of `Hom.id`. -/
@[simp]
theorem id_apply (M : TauCeti.DFAO α σ₀ Δ₀) (s : σ₀) : Hom.id M s = s := rfl

/-- Composition of transition homomorphisms. -/
@[expose]
def comp (g : Hom M₁ M₂) (f : Hom M₀ M₁) : Hom M₀ M₂ where
  toFun s := g (f s)
  map_step' s a := by simp only [map_step]

/-- Application of `Hom.comp`. -/
@[simp]
theorem comp_apply (g : Hom M₁ M₂) (f : Hom M₀ M₁) (s : σ₀) :
    (g.comp f) s = g (f s) := rfl

/-- A transition homomorphism is an epimorphism if its underlying state map is surjective. -/
@[expose]
def IsEpimorphism (f : Hom M₀ M₁) : Prop :=
  Function.Surjective f

/-- Definitional expansion of `Hom.IsEpimorphism`. -/
lemma isEpimorphism_def (f : Hom M₀ M₁) :
    f.IsEpimorphism = Function.Surjective f := rfl

/-- Characterization of epimorphisms via surjectivity. -/
@[simp]
theorem isEpimorphism_iff (f : Hom M₀ M₁) :
    f.IsEpimorphism ↔ Function.Surjective f := Iff.rfl

end Hom

/-- A transition isomorphism from `M₀` to `M₁` is a bijection on state spaces commuting with
single-step transitions. -/
@[ext]
structure Iso (M₀ : TauCeti.DFAO α σ₀ Δ₀) (M₁ : TauCeti.DFAO α σ₁ Δ₁) extends σ₀ ≃ σ₁ where
  /-- Preservation of transition steps. -/
  map_step' : ∀ s : σ₀, ∀ a : α, toFun (M₀.step s a) = M₁.step (toFun s) a

instance {M₀ : TauCeti.DFAO α σ₀ Δ₀} {M₁ : TauCeti.DFAO α σ₁ Δ₁} :
    EquivLike (Iso M₀ M₁) σ₀ σ₁ where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g
    have he : _ = _ := DFunLike.coe_injective h
    subst he
    rfl

namespace Iso

variable {Δ₂ : Type*} {M₀ : TauCeti.DFAO α σ₀ Δ₀} {M₁ : TauCeti.DFAO α σ₁ Δ₁}
  {M₂ : TauCeti.DFAO α σ₂ Δ₂}

/-- Coercion of a transition isomorphism to a transition homomorphism. -/
@[expose]
def toHom (e : Iso M₀ M₁) : Hom M₀ M₁ where
  toFun := e
  map_step' s a := e.map_step' s a

/-- Application of `Iso.toHom`. -/
@[simp]
theorem toHom_apply (e : Iso M₀ M₁) (s : σ₀) : e.toHom s = e s := rfl

/-- Transition isomorphisms commute with single-step transitions. -/
@[simp]
theorem map_step (e : Iso M₀ M₁) (s : σ₀) (a : α) :
    e (M₀.step s a) = M₁.step (e s) a :=
  e.map_step' s a

/-- Transition isomorphisms commute with extended word evaluation `evalFrom`. -/
@[simp]
theorem map_evalFrom (e : Iso M₀ M₁) (s : σ₀) (w : List α) :
    e (M₀.evalFrom s w) = M₁.evalFrom (e s) w :=
  e.toHom.map_evalFrom s w

/-- Reflexive transition isomorphism on `M`. -/
@[expose]
def refl (M : TauCeti.DFAO α σ₀ Δ₀) : Iso M M where
  toEquiv := Equiv.refl σ₀
  map_step' _ _ := rfl

/-- Application of `Iso.refl`. -/
@[simp]
theorem refl_apply (M : TauCeti.DFAO α σ₀ Δ₀) (s : σ₀) : Iso.refl M s = s := rfl

/-- Inverse of a transition isomorphism. -/
@[expose]
def symm (e : Iso M₀ M₁) : Iso M₁ M₀ where
  toEquiv := e.toEquiv.symm
  map_step' s₁ a := by
    apply e.injective
    change e (e.toEquiv.symm (M₁.step s₁ a)) = e (M₀.step (e.toEquiv.symm s₁) a)
    rw [e.map_step]
    change e.toEquiv (e.toEquiv.symm (M₁.step s₁ a)) =
      M₁.step (e.toEquiv (e.toEquiv.symm s₁)) a
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]

/-- Application of `Iso.symm`. -/
theorem symm_apply (e : Iso M₀ M₁) (s₁ : σ₁) : e.symm s₁ = e.toEquiv.symm s₁ := rfl

/-- Inverse transition preservation for `Iso`. -/
theorem symm_map_step (e : Iso M₀ M₁) (s₁ : σ₁) (a : α) :
    e.symm (M₁.step s₁ a) = M₀.step (e.symm s₁) a :=
  (Iso.symm e).map_step s₁ a

/-- Composition of transition isomorphisms. -/
@[expose]
def trans (e₁ : Iso M₀ M₁) (e₂ : Iso M₁ M₂) : Iso M₀ M₂ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_step' s a := by
    change e₂ (e₁ (M₀.step s a)) = M₂.step (e₂ (e₁ s)) a
    rw [e₁.map_step, e₂.map_step]

/-- Application of `Iso.trans`. -/
@[simp]
theorem trans_apply (e₁ : Iso M₀ M₁) (e₂ : Iso M₁ M₂) (s : σ₀) :
    (e₁.trans e₂) s = e₂ (e₁ s) := rfl

/-- Construct a transition isomorphism from a bijective homomorphism. -/
@[expose]
noncomputable def ofBijective (f : Hom M₀ M₁) (hf : Function.Bijective f) : Iso M₀ M₁ where
  toEquiv := Equiv.ofBijective f hf
  map_step' s a := by
    change f (M₀.step s a) = M₁.step (f s) a
    exact f.map_step s a

/-- Application of `Iso.ofBijective`. -/
@[simp]
theorem ofBijective_apply (f : Hom M₀ M₁) (hf : Function.Bijective f) (s : σ₀) :
    ofBijective f hf s = f s := rfl

end Iso

end Morphisms

section Congruences

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- An equivalence relation `E` on `σ` is `M`-sufficient (a right congruence for `M.step`) if
`E`-related states remain `E`-related after any single transition step. -/
@[expose]
def IsSufficient (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : Prop :=
  ∀ ⦃s s' : σ⦄, E s s' → ∀ a : α, E (M.step s a) (M.step s' a)

/-- Definitional expansion of `TauCeti.DFAO.IsSufficient`. -/
lemma isSufficient_def (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsSufficient E = ∀ ⦃s s' : σ⦄, E s s' → ∀ a : α, E (M.step s a) (M.step s' a) := rfl

/-- Characterization of sufficiency on pairs and action letters. -/
@[simp, grind =]
theorem isSufficient_iff (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsSufficient E ↔ ∀ ⦃s s' : σ⦄, E s s' → ∀ a : α, E (M.step s a) (M.step s' a) :=
  Iff.rfl

/-- An `M`-sufficient equivalence relation is preserved by extended word transitions
`evalFrom`. -/
theorem IsSufficient.evalFrom {M : TauCeti.DFAO α σ Δ} {E : Setoid σ} (hE : M.IsSufficient E)
    {s s' : σ} (hs : E s s') (w : List α) :
    E (M.evalFrom s w) (M.evalFrom s' w) := by
  induction w generalizing s s' with
  | nil => rw [evalFrom_nil, evalFrom_nil]; exact hs
  | cons a w ih => rw [evalFrom_cons, evalFrom_cons]; exact ih (hE hs a)

/-- The discrete equivalence relation `⊥` (equality) is always `M`-sufficient. -/
theorem isSufficient_bot (M : TauCeti.DFAO α σ Δ) : M.IsSufficient ⊥ := by
  intro s s' h a
  change s = s' at h
  change M.step s a = M.step s' a
  rw [h]

/-- The total equivalence relation `⊤` is always `M`-sufficient. -/
theorem isSufficient_top (M : TauCeti.DFAO α σ Δ) : M.IsSufficient ⊤ := by
  intro _ _ _ _
  trivial

/-- The kernel equivalence relation of any transition homomorphism is sufficient. -/
theorem isSufficient_ker (M : TauCeti.DFAO α σ Δ)
    {σ₁ : Type x} {Δ₁ : Type y} {M₁ : TauCeti.DFAO α σ₁ Δ₁} (f : Hom M M₁) :
    M.IsSufficient (Setoid.ker f) := by
  intro s s' h a
  change f (M.step s a) = f (M.step s' a)
  rw [f.map_step, f.map_step, h]

/-- Pullback of a sufficient equivalence relation along a homomorphism is sufficient. -/
theorem isSufficient_comap (M : TauCeti.DFAO α σ Δ)
    {σ₁ : Type x} {Δ₁ : Type y} {M₁ : TauCeti.DFAO α σ₁ Δ₁}
    (f : Hom M M₁) {E₁ : Setoid σ₁} (hE₁ : M₁.IsSufficient E₁) :
    M.IsSufficient (E₁.comap f) := by
  intro s s' h a
  change E₁ (f (M.step s a)) (f (M.step s' a))
  rw [f.map_step, f.map_step]
  exact hE₁ h a

/-- Quotient Moore machine `M / E` with constant `Unit` output (since `E` is only assumed
sufficient, not output-invariant), having state space `Quotient E`, start `[M.start]_E`, and
well-defined transition `([s]_E, a) ↦ [M.step s a]_E`. -/
@[expose]
def quotient (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E) :
    TauCeti.DFAO α (Quotient E) Unit where
  step q a := Quotient.liftOn q (fun s ↦ Quotient.mk E (M.step s a)) fun _ _ h ↦
    Quotient.sound (hE h a)
  start := Quotient.mk E M.start
  output _ := ()

/-- Transition step on a quotient class `[s]_E` in `M.quotient E hE`. -/
@[simp]
theorem quotient_step (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E)
    (s : σ) (a : α) :
    (M.quotient E hE).step (Quotient.mk E s) a = Quotient.mk E (M.step s a) := rfl

/-- Initial state of `M.quotient E hE`. -/
@[simp]
theorem quotient_start (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E) :
    (M.quotient E hE).start = Quotient.mk E M.start := rfl

/-- Extended word evaluation on `[s]_E` in `M.quotient E hE` equals `[M.evalFrom s w]_E`. -/
@[simp]
theorem quotient_evalFrom (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E)
    (s : σ) (w : List α) :
    (M.quotient E hE).evalFrom (Quotient.mk E s) w = Quotient.mk E (M.evalFrom s w) := by
  induction w generalizing s with
  | nil => rw [evalFrom_nil, evalFrom_nil]
  | cons a w ih => rw [evalFrom_cons, quotient_step, ih, evalFrom_cons]

/-- Root word evaluation in `M.quotient E hE` equals `[M.eval w]_E`. -/
@[simp]
theorem quotient_eval (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E)
    (w : List α) :
    (M.quotient E hE).eval w = Quotient.mk E (M.eval w) := by
  rw [eval_eq_evalFrom, quotient_start, quotient_evalFrom, ← eval_eq_evalFrom]

/-- Canonical quotient homomorphism from `M` onto `M.quotient E hE`. -/
@[expose]
def quotientMkHom (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E) :
    Hom M (M.quotient E hE) where
  toFun := Quotient.mk E
  map_step' _ _ := rfl

/-- Application of `quotientMkHom`. -/
@[simp]
theorem quotientMkHom_apply (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E)
    (s : σ) :
    M.quotientMkHom E hE s = Quotient.mk E s := rfl

/-- The canonical quotient homomorphism is an epimorphism. -/
theorem quotientMkHom_epimorphism (M : TauCeti.DFAO α σ Δ) (E : Setoid σ)
    (hE : M.IsSufficient E) :
    (M.quotientMkHom E hE).IsEpimorphism :=
  Quotient.mk_surjective

/-- Quotienting by the discrete equivalence relation `⊥` yields a machine transition-isomorphic
to `M`. -/
@[expose]
noncomputable def quotientBotIso (M : TauCeti.DFAO α σ Δ) :
    Iso (M.quotient ⊥ (M.isSufficient_bot)) M :=
  Iso.ofBijective
    { toFun := Quotient.lift id fun _ _ h ↦ h
      map_step' := fun q a ↦ by
        induction q using Quotient.inductionOn with
        | h s => rfl }
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with
      | h s₁ =>
        induction q₂ using Quotient.inductionOn with
        | h s₂ => exact Quotient.sound h,
     fun s ↦ ⟨Quotient.mk ⊥ s, rfl⟩⟩

/-- Application of `quotientBotIso` on a quotient class. -/
@[simp]
theorem quotientBotIso_apply_mk (M : TauCeti.DFAO α σ Δ) (s : σ) :
    M.quotientBotIso (Quotient.mk ⊥ s) = s := rfl

/-- Inverse of `quotientBotIso`. -/
@[simp]
theorem quotientBotIso_symm_apply (M : TauCeti.DFAO α σ Δ) (s : σ) :
    M.quotientBotIso.symm s = Quotient.mk ⊥ s := by
  apply M.quotientBotIso.injective
  change M.quotientBotIso.toEquiv (M.quotientBotIso.toEquiv.symm s) =
    M.quotientBotIso (Quotient.mk ⊥ s)
  rw [M.quotientBotIso.toEquiv.apply_symm_apply, quotientBotIso_apply_mk]

/-- Pullback isomorphism: if `f : Hom M M₁` is an epimorphism and `E₁` is `M₁`-sufficient, then
`M / f⁻¹(E₁)` is transition-isomorphic to `M₁ / E₁`. -/
@[expose]
noncomputable def quotientComapIso (M : TauCeti.DFAO α σ Δ)
    {σ₁ : Type x} {Δ₁ : Type y} {M₁ : TauCeti.DFAO α σ₁ Δ₁}
    (f : Hom M M₁) (hf : f.IsEpimorphism) (E₁ : Setoid σ₁) (hE₁ : M₁.IsSufficient E₁) :
    Iso (M.quotient (E₁.comap f) (M.isSufficient_comap f hE₁)) (M₁.quotient E₁ hE₁) :=
  Iso.ofBijective
    { toFun := Quotient.lift (fun s ↦ Quotient.mk E₁ (f s)) fun _ _ h ↦ Quotient.sound h
      map_step' := fun q a ↦ by
        induction q using Quotient.inductionOn with
        | h s => simp only [quotient_step, Quotient.lift_mk, f.map_step] }
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with
      | h s₁ =>
        induction q₂ using Quotient.inductionOn with
        | h s₂ =>
          change Quotient.mk E₁ (f s₁) = Quotient.mk E₁ (f s₂) at hq
          have hrel : E₁ (f s₁) (f s₂) := Quotient.exact hq
          exact Quotient.sound hrel,
     fun q₁ ↦ by
      induction q₁ using Quotient.inductionOn with
      | h s₁ =>
        obtain ⟨s₀, rfl⟩ := hf s₁
        exact ⟨Quotient.mk (E₁.comap f) s₀, rfl⟩⟩

/-- Application of `quotientComapIso` on a quotient class. -/
@[simp]
theorem quotientComapIso_apply_mk (M : TauCeti.DFAO α σ Δ)
    {σ₁ : Type x} {Δ₁ : Type y} {M₁ : TauCeti.DFAO α σ₁ Δ₁}
    (f : Hom M M₁) (hf : f.IsEpimorphism) (E₁ : Setoid σ₁) (hE₁ : M₁.IsSufficient E₁)
    (s : σ) :
    M.quotientComapIso f hf E₁ hE₁ (Quotient.mk (E₁.comap f) s) = Quotient.mk E₁ (f s) := rfl

/-- `E'` is a minimal `M`-sufficient refinement of `E` if `E'` is `M`-sufficient, refines `E`
(`E' ≤ E`), and contains every other `M`-sufficient refinement `E'' ≤ E`. -/
@[expose]
def IsMinimalSufficientRefinement (M : TauCeti.DFAO α σ Δ) (E E' : Setoid σ) : Prop :=
  M.IsSufficient E' ∧ E' ≤ E ∧ ∀ E'' : Setoid σ, M.IsSufficient E'' → E'' ≤ E → E'' ≤ E'

/-- Definitional expansion of `TauCeti.DFAO.IsMinimalSufficientRefinement`. -/
lemma isMinimalSufficientRefinement_def (M : TauCeti.DFAO α σ Δ) (E E' : Setoid σ) :
    M.IsMinimalSufficientRefinement E E' =
      (M.IsSufficient E' ∧ E' ≤ E ∧
        ∀ E'' : Setoid σ, M.IsSufficient E'' → E'' ≤ E → E'' ≤ E') := rfl

/-- Characterization of minimal sufficient refinements. -/
@[simp]
theorem isMinimalSufficientRefinement_iff (M : TauCeti.DFAO α σ Δ) (E E' : Setoid σ) :
    M.IsMinimalSufficientRefinement E E' ↔
      M.IsSufficient E' ∧ E' ≤ E ∧ ∀ E'' : Setoid σ, M.IsSufficient E'' → E'' ≤ E → E'' ≤ E' :=
  Iff.rfl

/-- Explicit construction of the minimal `M`-sufficient refinement `M.msr E` of `E`, equating
states `s` and `s'` iff `E (M.evalFrom s w) (M.evalFrom s' w)` for every input word `w`. -/
@[expose]
def msr (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : Setoid σ where
  r s s' := ∀ w : List α, E (M.evalFrom s w) (M.evalFrom s' w)
  iseqv :=
    { refl := fun s w ↦ E.refl (M.evalFrom s w)
      symm := fun h w ↦ E.symm (h w)
      trans := fun h₁ h₂ w ↦ E.trans (h₁ w) (h₂ w) }

/-- Definitional expansion of `TauCeti.DFAO.msr`. -/
lemma msr_def (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (s s' : σ) :
    M.msr E s s' = ∀ w : List α, E (M.evalFrom s w) (M.evalFrom s' w) := rfl

/-- Pointwise characterization of `M.msr E`. -/
theorem msr_iff (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) {s s' : σ} :
    M.msr E s s' ↔ ∀ w : List α, E (M.evalFrom s w) (M.evalFrom s' w) :=
  Iff.rfl

/-- `M.msr E` is `M`-sufficient. -/
theorem isSufficient_msr (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : M.IsSufficient (M.msr E) := by
  intro s s' h a w
  rw [← evalFrom_cons, ← evalFrom_cons]
  exact h (a :: w)

/-- `M.msr E` is a refinement of `E`. -/
theorem msr_le (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : M.msr E ≤ E := by
  intro s s' h
  have h0 := h []
  rwa [evalFrom_nil, evalFrom_nil] at h0

/-- Every `M`-sufficient refinement of `E` refines `M.msr E`. -/
theorem le_msr_of_isSufficient (M : TauCeti.DFAO α σ Δ) {E E'' : Setoid σ}
    (hSuf : M.IsSufficient E'') (hle : E'' ≤ E) :
    E'' ≤ M.msr E := by
  intro s s' hs w
  exact hle (hSuf.evalFrom hs w)

/-- `M.msr E` is a minimal `M`-sufficient refinement of `E`. -/
theorem isMinimalSufficientRefinement_msr (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsMinimalSufficientRefinement E (M.msr E) :=
  ⟨M.isSufficient_msr E, M.msr_le E, fun _ hSuf hle ↦ M.le_msr_of_isSufficient hSuf hle⟩

/-- Any two minimal `M`-sufficient refinements of `E` coincide. -/
theorem isMinimalSufficientRefinement_unique (M : TauCeti.DFAO α σ Δ) {E E₁ E₂ : Setoid σ}
    (h₁ : M.IsMinimalSufficientRefinement E E₁) (h₂ : M.IsMinimalSufficientRefinement E E₂) :
    E₁ = E₂ :=
  le_antisymm (h₂.2.2 E₁ h₁.1 h₁.2.1) (h₁.2.2 E₂ h₂.1 h₂.2.1)

/-- Existence and uniqueness of the minimal `M`-sufficient refinement of any equivalence relation
`E`. -/
theorem existsUnique_isMinimalSufficientRefinement (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    ∃! E' : Setoid σ, M.IsMinimalSufficientRefinement E E' :=
  ⟨M.msr E, M.isMinimalSufficientRefinement_msr E,
    fun _ h ↦ M.isMinimalSufficientRefinement_unique h (M.isMinimalSufficientRefinement_msr E)⟩

/-- `M.msr` is idempotent. -/
@[simp]
theorem msr_idem (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : M.msr (M.msr E) = M.msr E :=
  le_antisymm (M.msr_le (M.msr E))
    (M.le_msr_of_isSufficient (M.isSufficient_msr E) le_rfl)

/-- `M.msr` is monotone with respect to refinement order. -/
theorem msr_mono (M : TauCeti.DFAO α σ Δ) {E₁ E₂ : Setoid σ} (h : E₁ ≤ E₂) :
    M.msr E₁ ≤ M.msr E₂ :=
  M.le_msr_of_isSufficient (M.isSufficient_msr E₁) ((M.msr_le E₁).trans h)

/-- Commutation of `msr` with arbitrary transition homomorphisms: for any homomorphism
`f : Hom M M₁` and equivalence relation `E₁` on `σ₁`,
`M.msr (E₁.comap f) = (M₁.msr E₁).comap f`. -/
theorem msr_comap (M : TauCeti.DFAO α σ Δ) {σ₁ : Type x} {Δ₁ : Type y}
    {M₁ : TauCeti.DFAO α σ₁ Δ₁} (f : Hom M M₁) (E₁ : Setoid σ₁) :
    M.msr (E₁.comap f) = (M₁.msr E₁).comap f := by
  ext s s'
  simp only [msr_iff, Setoid.comap_rel, f.map_evalFrom]

/-- The equivalence relation generated by the union of an arbitrary family of `M`-sufficient
equivalence relations is `M`-sufficient. -/
theorem isSufficient_iSup_eqvGen (M : TauCeti.DFAO α σ Δ) {ι : Sort*} (E : ι → Setoid σ)
    (hE : ∀ i : ι, M.IsSufficient (E i)) :
    M.IsSufficient (Relation.EqvGen.setoid fun s s' ↦ ∃ i : ι, E i s s') := by
  intro s s' h a
  induction h with
  | rel x y hxy =>
    obtain ⟨i, hi⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨i, hE i hi a⟩
  | refl x => exact Relation.EqvGen.refl (M.step x a)
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Congruences

section OutputAndAutobisimulation

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- Output kernel equivalence relation `E_h` on `σ`, equating states with equal outputs. -/
@[expose]
def outputKer (M : TauCeti.DFAO α σ Δ) : Setoid σ :=
  Setoid.ker M.output

/-- Definitional expansion of `TauCeti.DFAO.outputKer`. -/
lemma outputKer_def (M : TauCeti.DFAO α σ Δ) : M.outputKer = Setoid.ker M.output := rfl

/-- Two states are `outputKer`-equivalent iff they have identical outputs. -/
theorem outputKer_iff (M : TauCeti.DFAO α σ Δ) {s s' : σ} :
    M.outputKer s s' ↔ M.output s = M.output s' :=
  Iff.rfl

/-- An equivalence relation `E` makes `M.output` invariant if `E ≤ M.outputKer`. -/
@[expose]
def IsOutputInvariant (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : Prop :=
  E ≤ M.outputKer

/-- Definitional expansion of `TauCeti.DFAO.IsOutputInvariant`. -/
lemma isOutputInvariant_def (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsOutputInvariant E = (E ≤ M.outputKer) := rfl

/-- Characterization of `M.IsOutputInvariant E`. -/
@[simp, grind =]
theorem isOutputInvariant_iff (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsOutputInvariant E ↔ ∀ ⦃s s' : σ⦄, E s s' → M.output s = M.output s' :=
  Iff.rfl

/-- An equivalence relation `E` is `M.output`-closed if `M.outputKer ≤ E`. -/
@[expose]
def IsOutputClosed (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) : Prop :=
  M.outputKer ≤ E

/-- Definitional expansion of `TauCeti.DFAO.IsOutputClosed`. -/
lemma isOutputClosed_def (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsOutputClosed E = (M.outputKer ≤ E) := rfl

/-- Characterization of `M.IsOutputClosed E`. -/
@[simp, grind =]
theorem isOutputClosed_iff (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) :
    M.IsOutputClosed E ↔ ∀ ⦃s s' : σ⦄, M.output s = M.output s' → E s s' :=
  Iff.rfl

/-- `M.outputKer` is both `M.output`-closed and makes `M.output` invariant. -/
theorem isOutputClosed_and_isOutputInvariant_outputKer (M : TauCeti.DFAO α σ Δ) :
    M.IsOutputClosed M.outputKer ∧ M.IsOutputInvariant M.outputKer :=
  ⟨le_rfl, le_rfl⟩

/-- Descend `M.output` to `Quotient E` whenever `M.IsOutputInvariant E`. -/
@[expose]
def quotientOutput (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsOutputInvariant E) :
    Quotient E → Δ :=
  Quotient.lift M.output hE

/-- Evaluation of `M.quotientOutput` on a quotient class `[s]_E`. -/
@[simp]
theorem quotientOutput_mk (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hE : M.IsOutputInvariant E)
    (s : σ) :
    M.quotientOutput E hE (Quotient.mk E s) = M.output s :=
  rfl

/-- Quotient Moore machine `M / E` with output map `M.quotientOutput` when `E` is both
sufficient and makes `M.output` invariant. -/
@[expose]
def quotientWithOutput (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hSuf : M.IsSufficient E)
    (hInv : M.IsOutputInvariant E) :
    TauCeti.DFAO α (Quotient E) Δ where
  step q a := (M.quotient E hSuf).step q a
  start := Quotient.mk E M.start
  output := M.quotientOutput E hInv

/-- Transition step in `M.quotientWithOutput E hSuf hInv`. -/
@[simp]
theorem quotientWithOutput_step (M : TauCeti.DFAO α σ Δ) (E : Setoid σ) (hSuf : M.IsSufficient E)
    (hInv : M.IsOutputInvariant E) (s : σ) (a : α) :
    (M.quotientWithOutput E hSuf hInv).step (Quotient.mk E s) a = Quotient.mk E (M.step s a) :=
  rfl

/-- Output in `M.quotientWithOutput E hSuf hInv`. -/
@[simp]
theorem quotientWithOutput_output (M : TauCeti.DFAO α σ Δ) (E : Setoid σ)
    (hSuf : M.IsSufficient E) (hInv : M.IsOutputInvariant E) (s : σ) :
    (M.quotientWithOutput E hSuf hInv).output (Quotient.mk E s) = M.output s :=
  rfl

/-- An autobisimulation on a Moore machine `M` is a binary relation `R : SetRel σ σ` with full
left and right projections that preserves both single-step transitions and outputs on all related
pairs. -/
@[expose]
def IsAutobisimulation (M : TauCeti.DFAO α σ Δ) (R : SetRel σ σ) : Prop :=
  (∀ s : σ, ∃ s' : σ, (s, s') ∈ R) ∧
  (∀ s' : σ, ∃ s : σ, (s, s') ∈ R) ∧
  (∀ ⦃s s' : σ⦄, (s, s') ∈ R → ∀ a : α, (M.step s a, M.step s' a) ∈ R) ∧
  (∀ ⦃s s' : σ⦄, (s, s') ∈ R → M.output s = M.output s')

/-- Definitional expansion of `TauCeti.DFAO.IsAutobisimulation`. -/
lemma isAutobisimulation_def (M : TauCeti.DFAO α σ Δ) (R : SetRel σ σ) :
    M.IsAutobisimulation R =
      ((∀ s : σ, ∃ s' : σ, (s, s') ∈ R) ∧
      (∀ s' : σ, ∃ s : σ, (s, s') ∈ R) ∧
      (∀ ⦃s s' : σ⦄, (s, s') ∈ R → ∀ a : α, (M.step s a, M.step s' a) ∈ R) ∧
      (∀ ⦃s s' : σ⦄, (s, s') ∈ R → M.output s = M.output s')) := rfl

/-- Characterization of `TauCeti.DFAO.IsAutobisimulation`. -/
@[simp]
theorem isAutobisimulation_iff (M : TauCeti.DFAO α σ Δ) (R : SetRel σ σ) :
    M.IsAutobisimulation R ↔
      (∀ s : σ, ∃ s' : σ, (s, s') ∈ R) ∧
      (∀ s' : σ, ∃ s : σ, (s, s') ∈ R) ∧
      (∀ ⦃s s' : σ⦄, (s, s') ∈ R → ∀ a : α, (M.step s a, M.step s' a) ∈ R) ∧
      (∀ ⦃s s' : σ⦄, (s, s') ∈ R → M.output s = M.output s') :=
  Iff.rfl

/-- The diagonal relation `SetRel.id` is always an autobisimulation on `M`. -/
theorem isAutobisimulation_id (M : TauCeti.DFAO α σ Δ) : M.IsAutobisimulation SetRel.id := by
  refine ⟨fun s ↦ ⟨s, rfl⟩, fun s' ↦ ⟨s', rfl⟩, ?_, ?_⟩
  · intro s s' h a
    change s = s' at h
    change M.step s a = M.step s' a
    rw [h]
  · intro s s' h
    change s = s' at h
    rw [h]

/-- Bridge between `TauCeti.DFAO.IsAutobisimulation` and two-sided Kripke bisimulation
`SetRel.IsBisimulation` on `M.toLTS` (when `α` is nonempty so the valuation clause is
evaluated). -/
theorem isAutobisimulation_iff_setRel (M : TauCeti.DFAO α σ Δ) [Nonempty α] (R : SetRel σ σ) :
    M.IsAutobisimulation R ↔
      (∀ s : σ, ∃ s' : σ, (s, s') ∈ R) ∧
      (∀ s' : σ, ∃ s : σ, (s, s') ∈ R) ∧
      ∀ a : α, (M.toLTS a).IsBisimulation (fun y ↦ {s | M.output s = y}) R := by
  constructor
  · rintro ⟨hdom, hran, hstep, hlab⟩
    refine ⟨hdom, hran, fun a s s' h ↦ ⟨fun y ↦ ?_, ?_, ?_⟩⟩
    · change M.output s = y ↔ M.output s' = y
      rw [hlab h]
    · rintro t ht
      rw [mem_toLTS_iff] at ht
      subst ht
      exact ⟨M.step s' a, (mem_toLTS_iff M a s' (M.step s' a)).mpr rfl, hstep h a⟩
    · rintro t' ht'
      rw [mem_toLTS_iff] at ht'
      subst ht'
      exact ⟨M.step s a, (mem_toLTS_iff M a s (M.step s a)).mpr rfl, hstep h a⟩
  · rintro ⟨hdom, hran, hbis⟩
    refine ⟨hdom, hran, ?_, ?_⟩
    · intro s s' h a
      obtain ⟨t', ht', hrel⟩ := (hbis a).zig h ((mem_toLTS_iff M a s (M.step s a)).mpr rfl)
      rw [mem_toLTS_iff] at ht'
      rwa [ht']
    · intro s s' h
      obtain ⟨a⟩ := ‹Nonempty α›
      exact ((hbis a).val_iff h (M.output s')).mpr rfl

/-- An autobisimulation `R` is preserved along extended word transitions `evalFrom`. -/
theorem IsAutobisimulation.evalFrom {M : TauCeti.DFAO α σ Δ} {R : SetRel σ σ}
    (hR : M.IsAutobisimulation R) {s s' : σ} (h : (s, s') ∈ R) (w : List α) :
    (M.evalFrom s w, M.evalFrom s' w) ∈ R := by
  induction w generalizing s s' with
  | nil => rw [evalFrom_nil, evalFrom_nil]; exact h
  | cons a w ih => rw [evalFrom_cons, evalFrom_cons]; exact ih (hR.2.2.1 h a)

/-- Any `M`-sufficient refinement of `M.outputKer` defines an autobisimulation. -/
theorem isAutobisimulation_of_isSufficient (M : TauCeti.DFAO α σ Δ) {E : Setoid σ}
    (hSuf : M.IsSufficient E) (hInv : M.IsOutputInvariant E) :
    M.IsAutobisimulation {p : σ × σ | E p.1 p.2} := by
  refine ⟨fun s ↦ ⟨s, E.refl s⟩, fun s' ↦ ⟨s', E.refl s'⟩, ?_, ?_⟩
  · intro s s' h a
    exact hSuf h a
  · intro s s' h
    exact hInv h

/-- In particular, `M.msr M.outputKer` defines an autobisimulation on `M`. -/
theorem isAutobisimulation_msr (M : TauCeti.DFAO α σ Δ) :
    M.IsAutobisimulation {p : σ × σ | M.msr M.outputKer p.1 p.2} :=
  M.isAutobisimulation_of_isSufficient (M.isSufficient_msr M.outputKer) (M.msr_le M.outputKer)

/-- Every autobisimulation on `M` is contained in `M.msr M.outputKer`. -/
theorem IsAutobisimulation.subset_msr {M : TauCeti.DFAO α σ Δ} {R : SetRel σ σ}
    (hR : M.IsAutobisimulation R) {s s' : σ} (h : (s, s') ∈ R) :
    M.msr M.outputKer s s' := by
  intro w
  exact hR.2.2.2 (hR.evalFrom h w)

/-- Symmetry theorem: a Moore machine `M` admits a non-trivial autobisimulation (relating two
distinct states) iff `M.msr M.outputKer ≠ ⊥`. -/
theorem exists_nontrivial_autobisimulation_iff_msr_ne_bot (M : TauCeti.DFAO α σ Δ) :
    (∃ R : SetRel σ σ, M.IsAutobisimulation R ∧ ∃ s s' : σ, s ≠ s' ∧ (s, s') ∈ R) ↔
      M.msr M.outputKer ≠ ⊥ := by
  constructor
  · rintro ⟨R, hR, s, s', hne, hmem⟩ hbot
    have hmsr : M.msr M.outputKer s s' := hR.subset_msr hmem
    rw [hbot] at hmsr
    exact hne hmsr
  · intro hne
    refine ⟨{p : σ × σ | M.msr M.outputKer p.1 p.2}, M.isAutobisimulation_msr, ?_⟩
    by_contra hcon
    push Not at hcon
    apply hne
    ext s s'
    exact ⟨fun h ↦ by_contra fun hne' ↦ hcon s s' hne' h,
      fun h ↦ by subst h; exact (M.msr _).refl _⟩

/-- Every transition automorphism of `M` preserving outputs defines an autobisimulation via its
graph `{p | p.2 = e p.1}`. -/
theorem isAutobisimulation_graph_of_aut (M : TauCeti.DFAO α σ Δ) {e : Iso M M}
    (hlab : ∀ s : σ, M.output (e s) = M.output s) :
    M.IsAutobisimulation {p : σ × σ | p.2 = e p.1} := by
  refine ⟨fun s ↦ ⟨e s, rfl⟩, fun s' ↦ ⟨e.symm s', ?_⟩, ?_, ?_⟩
  · change s' = e.toEquiv (e.toEquiv.symm s')
    exact (e.toEquiv.apply_symm_apply s').symm
  · intro s s' h a
    change s' = e s at h
    change M.step s' a = e (M.step s a)
    rw [h, e.map_step]
  · intro s s' h
    change s' = e s at h
    rw [h, hlab s]

/-- One-sided automorphism theorem: if `M` admits a non-trivial automorphism preserving both
transitions and outputs, then `M.msr M.outputKer ≠ ⊥`. -/
theorem msr_ne_bot_of_nontrivial_automorphism (M : TauCeti.DFAO α σ Δ) (e : Iso M M)
    (hlab : ∀ s : σ, M.output (e s) = M.output s) (hne : ∃ s : σ, e s ≠ s) :
    M.msr M.outputKer ≠ ⊥ := by
  rw [← M.exists_nontrivial_autobisimulation_iff_msr_ne_bot]
  obtain ⟨s, hs⟩ := hne
  exact ⟨{p : σ × σ | p.2 = e p.1}, M.isAutobisimulation_graph_of_aut hlab, s, e s, hs.symm, rfl⟩

end OutputAndAutobisimulation

section NonVacuity

/-- Intended-domain non-vacuity witness: a strongly connected two-state Moore machine with a
non-trivial automorphism swapping its states, hence `msr outputKer ≠ ⊥`. -/
theorem exists_nontrivial_stronglyConnected_msr_ne_bot :
    ∃ (M : TauCeti.DFAO Bool Bool Bool),
      M.IsStronglyConnected ∧ M.msr M.outputKer ≠ ⊥ := by
  let M : TauCeti.DFAO Bool Bool Bool := ⟨fun s b ↦ xor s b, false, fun _ ↦ true⟩
  refine ⟨M, fun s s' ↦ ⟨[xor s s'], ?_⟩, ?_⟩
  · cases s <;> cases s' <;> simp [M]
  · let e : Iso M M :=
      { toEquiv := Equiv.swap false true
        map_step' := fun s b ↦ by cases s <;> cases b <;> rfl }
    refine M.msr_ne_bot_of_nontrivial_automorphism e (fun _ ↦ rfl) ⟨false, ?_⟩
    change Equiv.swap false true false ≠ false
    decide

/-- Intended-domain witness with `msr outputKer = ⊥` despite a non-injective output map on a
three-state strongly connected machine. -/
theorem exists_nontrivial_stronglyConnected_msr_eq_bot :
    ∃ (M : TauCeti.DFAO Bool (Fin 3) Bool),
      M.IsStronglyConnected ∧ M.outputKer ≠ ⊥ ∧ M.msr M.outputKer = ⊥ := by
  let M : TauCeti.DFAO Bool (Fin 3) Bool :=
    ⟨fun s b ↦ if b then s + 1 else s, 0, fun s ↦ s == 0⟩
  refine ⟨M, fun s s' ↦ ⟨List.replicate (s' - s).val true, ?_⟩, ?_, ?_⟩
  · fin_cases s <;> fin_cases s' <;> simp [M]
  · intro hbot
    have h12 : M.outputKer (1 : Fin 3) 2 := rfl
    rw [hbot] at h12
    change (1 : Fin 3) = 2 at h12
    exact absurd h12 (by decide)
  · ext s s'
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact (M.msr _).refl _⟩
    have h0 := h []
    have h1 := h [true]
    have h2 := h [true, true]
    change M.output (M.evalFrom s []) = M.output (M.evalFrom s' []) at h0
    change M.output (M.evalFrom s [true]) = M.output (M.evalFrom s' [true]) at h1
    change M.output (M.evalFrom s [true, true]) = M.output (M.evalFrom s' [true, true]) at h2
    fin_cases s <;> fin_cases s' <;> simp_all [M]

end NonVacuity

end TauCeti.DFAO
