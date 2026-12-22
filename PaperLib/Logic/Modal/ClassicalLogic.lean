module

public import PaperLib.Logic.Modal.ScottMontague
public import Mathlib.Order.Atoms

/-!
# The Complete Lattice of Classical Modal Logics and Canonical Neighborhood Completeness

The complete coatomic lattice $\mathrm{CExt}\mathbf{E}$ of classical modal logics over an arbitrary
propositional variable type $K$, duality of the replacement-of-equivalents rules, Lindenbaum's
coatom theorem, neighborhood frame logics, minimal normal modal logic $\mathbf{K}$, and canonical
Scott–Montague neighborhood completeness.

## Main declarations

- `ModalLogic.ClassicalModalLogic`, `ModalLogic.ClassicalModalLogic.Equiv`,
  `ModalLogic.ClassicalModalLogic.Derivable`, `ModalLogic.ClassicalModalLogic.extend`,
  `ModalLogic.ClassicalModalLogic.ofNbhdFrame`, `ModalLogic.ClassicalModalLogic.normalK`,
  `ModalLogic.ClassicalModalLogic.exists_le_isCoatom_of_ne_top`.
- `ModalLogic.ClassicalModalLogic.LocalDed`, `ModalLogic.ClassicalModalLogic.IsConsistent`,
  `ModalLogic.ClassicalModalLogic.IsMaxConsistent`, `ModalLogic.ClassicalModalLogic.canonNbhd`,
  `ModalLogic.ClassicalModalLogic.canonVal`, `ModalLogic.ClassicalModalLogic.smTruthSet_canon`,
  `ModalLogic.ClassicalModalLogic.mem_iff_smValidInModel_canon`,
  `ModalLogic.ClassicalModalLogic.mem_bot_iff_smValid`.

## References

* Chellas, B. F. (1980), Modal Logic: An Introduction, Cambridge University Press — classical
  modal logic E, congruence rules, neighborhood semantics, and canonical completeness.
* Pacuit, E. (2017), Neighborhood Semantics for Modal Logic, Springer — Scott-Montague
  neighborhood semantics, bounded morphisms, and canonical neighborhood completeness.
* Scott, D. (1970), Advice on Modal Logic & Montague, R. (1970), Universal Grammar —
  foundational papers for Scott-Montague neighborhood semantics.
* Chagrov, A. & Zakharyaschev, M. (1997), Modal Logic, Oxford University Press — lattices of
  modal logic extensions and Lindenbaum/coatom properties.
* Adrian Soncodi, *Automorphisms of the Lattice of Classical Modal Logics*, arXiv:2103.12709
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ModalLogic

section ClassicalModalLogics
universe u u₁ w

/-- A *classical modal logic* over variable type $K$ (an element of $\mathrm{CExt}\mathbf{E}$) is a
set of modal formulas containing all propositional tautologies and $\Box\varphi \leftrightarrow
\neg\Diamond\neg\varphi$, and closed under modus ponens, uniform substitution, and replacement of
equivalents under $\Diamond$. -/
@[ext]
structure ClassicalModalLogic (K : Type u) : Type u where
  /-- Underlying set of theorems of the logic. -/
  carrier : Set (ModalFormula K)
  /-- Every propositional tautology belongs to the logic. -/
  prop_taut' : ∀ ⦃φ : ModalFormula K⦄, φ.IsPropTautology → φ ∈ carrier
  /-- Classical duality schema $\Box\varphi \leftrightarrow \neg\Diamond\neg\varphi$. -/
  box_dual' : ∀ φ : ModalFormula K, φ.box.biff φ.neg.dia.neg ∈ carrier
  /-- Closure under modus ponens: $\varphi \to \psi \in L$ and $\varphi \in L$ imply $\psi \in L$.
-/
  mp' : ∀ ⦃φ ψ : ModalFormula K⦄, φ.imp ψ ∈ carrier → φ ∈ carrier → ψ ∈ carrier
  /-- Closure under uniform substitution along `σ : K → ModalFormula K`. -/
  subst' : ∀ ⦃φ : ModalFormula K⦄ (σ : K → ModalFormula K), φ ∈ carrier → φ.bindVar σ ∈ carrier
  /-- Replacement of equivalents under $\Diamond$: $\varphi \leftrightarrow \psi \in L$ implies
  $\Diamond\varphi \leftrightarrow \Diamond\psi \in L$. -/
  re_dia' : ∀ ⦃φ ψ : ModalFormula K⦄, φ.biff ψ ∈ carrier → φ.dia.biff ψ.dia ∈ carrier

namespace ClassicalModalLogic
variable {K : Type u} {K₁ : Type u₁} {W : Type w}

/-- `SetLike` instance viewing a `ClassicalModalLogic K` as a set of `ModalFormula K`. -/
instance instSetLike (K : Type u) : SetLike (ClassicalModalLogic K) (ModalFormula K) where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

@[simp, grind =] theorem mem_carrier {L : ClassicalModalLogic K} {φ : ModalFormula K} :
    φ ∈ L.carrier ↔ φ ∈ L := Iff.rfl

@[simp, grind =] theorem coe_mk (s : Set (ModalFormula K)) (h₁ h₂ h₃ h₄ h₅) :
    (ClassicalModalLogic.mk s h₁ h₂ h₃ h₄ h₅ : Set (ModalFormula K)) = s := rfl

@[simp, grind =] theorem mem_mk {s : Set (ModalFormula K)} {h₁ h₂ h₃ h₄ h₅} {φ : ModalFormula K} :
    φ ∈ ClassicalModalLogic.mk s h₁ h₂ h₃ h₄ h₅ ↔ φ ∈ s := Iff.rfl

/-- Extensionality of classical modal logics by formula membership. -/
theorem ext_mem {L₁ L₂ : ClassicalModalLogic K} (h : ∀ φ : ModalFormula K, φ ∈ L₁ ↔ φ ∈ L₂) :
    L₁ = L₂ := SetLike.ext h

/-- Every propositional tautology belongs to `L : ClassicalModalLogic K`. -/
theorem prop_taut (L : ClassicalModalLogic K) {φ : ModalFormula K} (hφ : φ.IsPropTautology) :
    φ ∈ L := L.prop_taut' hφ

/-- Classical duality $\Box\varphi \leftrightarrow \neg\Diamond\neg\varphi \in L$. -/
theorem box_dual (L : ClassicalModalLogic K) (φ : ModalFormula K) :
    φ.box.biff φ.neg.dia.neg ∈ L := L.box_dual' φ

/-- Modus ponens in `L : ClassicalModalLogic K`. -/
theorem mp (L : ClassicalModalLogic K) {φ ψ : ModalFormula K} (himp : φ.imp ψ ∈ L) (hφ : φ ∈ L) :
    ψ ∈ L := L.mp' himp hφ

/-- Uniform substitution in `L : ClassicalModalLogic K`. -/
theorem subst (L : ClassicalModalLogic K) (σ : K → ModalFormula K) {φ : ModalFormula K}
    (hφ : φ ∈ L) : φ.bindVar σ ∈ L := L.subst' σ hφ

/-- Replacement of equivalents under $\Diamond$ in `L : ClassicalModalLogic K`. -/
theorem re_dia (L : ClassicalModalLogic K) {φ ψ : ModalFormula K} (h : φ.biff ψ ∈ L) :
    φ.dia.biff ψ.dia ∈ L := L.re_dia' h

private lemma taut_biff_refl (φ : ModalFormula K) : (φ.biff φ).IsPropTautology := fun a b c ↦ by
  rw [ModalFormula.evalProp_biff]; cases φ.evalProp a b c <;> rfl

private lemma taut_biff_symm (φ ψ : ModalFormula K) :
    ((φ.biff ψ).imp (ψ.biff φ)).IsPropTautology := fun a b c ↦ by
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff]
  cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl

private lemma taut_biff_trans (φ ψ χ : ModalFormula K) :
    ((φ.biff ψ).imp ((ψ.biff χ).imp (φ.biff χ))).IsPropTautology := fun a b c ↦ by
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff]
  cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> cases χ.evalProp a b c <;> rfl

private lemma taut_biff_neg (φ ψ : ModalFormula K) :
    ((φ.biff ψ).imp (φ.neg.biff ψ.neg)).IsPropTautology := fun a b c ↦ by
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff, ModalFormula.evalProp_neg]
  cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl

private lemma taut_neg_neg_biff (φ : ModalFormula K) : (φ.neg.neg.biff φ).IsPropTautology :=
  fun a b c ↦ by
    simp only [ModalFormula.evalProp_biff, ModalFormula.evalProp_neg]
    cases φ.evalProp a b c <;> rfl

private lemma taut_biff_mp_left (φ ψ : ModalFormula K) :
    ((φ.biff ψ).imp (φ.imp ψ)).IsPropTautology := fun a b c ↦ by
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff]
  cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl

private lemma taut_biff_mp_right (φ ψ : ModalFormula K) :
    ((φ.biff ψ).imp (ψ.imp φ)).IsPropTautology := fun a b c ↦ by
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff]
  cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl

/-- Over propositional tautologies and modus ponens, holding $\Box$-duality together with
$(\mathrm{RE}\text{-}\Diamond)$ is equivalent to holding $\Diamond$-duality together with
$(\mathrm{RE}\text{-}\Box)$. -/
theorem box_dual_and_re_dia_iff_dia_dual_and_re_box {S : Set (ModalFormula K)}
    (hprop : ∀ ⦃φ : ModalFormula K⦄, φ.IsPropTautology → φ ∈ S)
    (hmp : ∀ ⦃φ ψ : ModalFormula K⦄, φ.imp ψ ∈ S → φ ∈ S → ψ ∈ S) :
    ((∀ φ : ModalFormula K, φ.box.biff φ.neg.dia.neg ∈ S) ∧
      (∀ ⦃φ ψ : ModalFormula K⦄, φ.biff ψ ∈ S → φ.dia.biff ψ.dia ∈ S)) ↔
    ((∀ φ : ModalFormula K, φ.dia.biff φ.neg.box.neg ∈ S) ∧
      (∀ ⦃φ ψ : ModalFormula K⦄, φ.biff ψ ∈ S → φ.box.biff ψ.box ∈ S)) := by
  have hsymm : ∀ {α β : ModalFormula K}, α.biff β ∈ S → β.biff α ∈ S :=
    fun h ↦ hmp (hprop (taut_biff_symm _ _)) h
  have htrans : ∀ {α β γ : ModalFormula K}, α.biff β ∈ S → β.biff γ ∈ S → α.biff γ ∈ S :=
    fun h₁ h₂ ↦ hmp (hmp (hprop (taut_biff_trans _ _ _)) h₁) h₂
  have hneg : ∀ {α β : ModalFormula K}, α.biff β ∈ S → α.neg.biff β.neg ∈ S :=
    fun h ↦ hmp (hprop (taut_biff_neg _ _)) h
  refine ⟨fun ⟨hb, hred⟩ ↦ ⟨fun φ ↦ ?_, fun _ _ h ↦
      htrans (hb _) (htrans (hneg (hred (hneg h))) (hsymm (hb _)))⟩,
    fun ⟨hd, hreb⟩ ↦ ⟨fun φ ↦ ?_, fun _ _ h ↦
      htrans (hd _) (htrans (hneg (hreb (hneg h))) (hsymm (hd _)))⟩⟩
  · exact hsymm (htrans (hneg (hb φ.neg))
      (htrans (hprop (taut_neg_neg_biff _)) (hred (hprop (taut_neg_neg_biff φ)))))
  · exact hsymm (htrans (hneg (hd φ.neg))
      (htrans (hprop (taut_neg_neg_biff _)) (hreb (hprop (taut_neg_neg_biff φ)))))

/-- Over propositional tautologies, both $\Box$/$\Diamond$ duality schemas, and modus ponens,
$(\mathrm{RE}\text{-}\Diamond)$ and $(\mathrm{RE}\text{-}\Box)$ are equivalent. -/
theorem re_dia_iff_re_box {S : Set (ModalFormula K)}
    (hprop : ∀ ⦃φ : ModalFormula K⦄, φ.IsPropTautology → φ ∈ S)
    (hbox : ∀ φ : ModalFormula K, φ.box.biff φ.neg.dia.neg ∈ S)
    (hdia : ∀ φ : ModalFormula K, φ.dia.biff φ.neg.box.neg ∈ S)
    (hmp : ∀ ⦃φ ψ : ModalFormula K⦄, φ.imp ψ ∈ S → φ ∈ S → ψ ∈ S) :
    (∀ ⦃φ ψ : ModalFormula K⦄, φ.biff ψ ∈ S → φ.dia.biff ψ.dia ∈ S) ↔
      (∀ ⦃φ ψ : ModalFormula K⦄, φ.biff ψ ∈ S → φ.box.biff ψ.box ∈ S) := by
  have h := box_dual_and_re_dia_iff_dia_dual_and_re_box hprop hmp
  exact ⟨fun hred ↦ (h.mp ⟨hbox, hred⟩).2, fun hreb ↦ (h.mpr ⟨hdia, hreb⟩).2⟩

/-- Derived duality $\Diamond\varphi \leftrightarrow \neg\Box\neg\varphi \in L$. -/
theorem dia_dual (L : ClassicalModalLogic K) (φ : ModalFormula K) :
    φ.dia.biff φ.neg.box.neg ∈ L :=
  ((box_dual_and_re_dia_iff_dia_dual_and_re_box L.prop_taut' L.mp').mp ⟨L.box_dual', L.re_dia'⟩).1 φ

/-- Derived replacement of equivalents under $\Box$: $\varphi \leftrightarrow \psi \in L$ implies
$\Box\varphi \leftrightarrow \Box\psi \in L$. -/
theorem re_box (L : ClassicalModalLogic K) {φ ψ : ModalFormula K} (h : φ.biff ψ ∈ L) :
    φ.box.biff ψ.box ∈ L :=
  ((box_dual_and_re_dia_iff_dia_dual_and_re_box L.prop_taut' L.mp').mp ⟨L.box_dual', L.re_dia'⟩).2 h

/-- Provable equivalence $\varphi \equiv_L \psi$ (`φ.biff ψ ∈ L`) in `L : ClassicalModalLogic K`. -/
@[expose] def Equiv (L : ClassicalModalLogic K) (φ ψ : ModalFormula K) : Prop := φ.biff ψ ∈ L

lemma equiv_def (L : ClassicalModalLogic K) (φ ψ : ModalFormula K) :
    L.Equiv φ ψ = (φ.biff ψ ∈ L) := rfl

@[simp, grind =] theorem equiv_iff {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} :
    L.Equiv φ ψ ↔ φ.biff ψ ∈ L := Iff.rfl

/-- Reflexivity of `ClassicalModalLogic.Equiv`. -/
theorem Equiv.refl (L : ClassicalModalLogic K) (φ : ModalFormula K) : L.Equiv φ φ :=
  L.prop_taut (taut_biff_refl φ)

/-- Symmetry of `ClassicalModalLogic.Equiv`. -/
theorem Equiv.symm {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} (h : L.Equiv φ ψ) :
    L.Equiv ψ φ := L.mp (L.prop_taut (taut_biff_symm φ ψ)) h

/-- Transitivity of `ClassicalModalLogic.Equiv`. -/
theorem Equiv.trans {L : ClassicalModalLogic K} {φ ψ χ : ModalFormula K} (h₁ : L.Equiv φ ψ)
    (h₂ : L.Equiv ψ χ) : L.Equiv φ χ := L.mp (L.mp (L.prop_taut (taut_biff_trans φ ψ χ)) h₁) h₂

/-- Forward transport of theoremhood across `ClassicalModalLogic.Equiv`. -/
theorem Equiv.mp {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} (h : L.Equiv φ ψ)
    (hφ : φ ∈ L) : ψ ∈ L := L.mp (L.mp (L.prop_taut (taut_biff_mp_left φ ψ)) h) hφ

/-- Backward transport of theoremhood across `ClassicalModalLogic.Equiv`. -/
theorem Equiv.mpr {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} (h : L.Equiv φ ψ)
    (hψ : ψ ∈ L) : φ ∈ L := L.mp (L.mp (L.prop_taut (taut_biff_mp_right φ ψ)) h) hψ

/-- Congruence of `ClassicalModalLogic.Equiv` under negation `ModalFormula.neg`. -/
theorem Equiv.neg {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} (h : L.Equiv φ ψ) :
    L.Equiv φ.neg ψ.neg := L.mp (L.prop_taut (taut_biff_neg φ ψ)) h

/-- Congruence of `ClassicalModalLogic.Equiv` under conjunction `ModalFormula.and`. -/
theorem Equiv.and {L : ClassicalModalLogic K} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula K}
    (h₁ : L.Equiv φ₁ ψ₁) (h₂ : L.Equiv φ₂ ψ₂) : L.Equiv (φ₁.and φ₂) (ψ₁.and ψ₂) := by
  refine L.mp (L.mp (L.prop_taut fun a b c ↦ ?_) h₁) h₂
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff, ModalFormula.evalProp_and]
  cases φ₁.evalProp a b c <;> cases ψ₁.evalProp a b c <;>
    cases φ₂.evalProp a b c <;> cases ψ₂.evalProp a b c <;> rfl

/-- Congruence of `ClassicalModalLogic.Equiv` under disjunction `ModalFormula.or`. -/
theorem Equiv.or {L : ClassicalModalLogic K} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula K}
    (h₁ : L.Equiv φ₁ ψ₁) (h₂ : L.Equiv φ₂ ψ₂) : L.Equiv (φ₁.or φ₂) (ψ₁.or ψ₂) := by
  refine L.mp (L.mp (L.prop_taut fun a b c ↦ ?_) h₁) h₂
  simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff, ModalFormula.evalProp_or]
  cases φ₁.evalProp a b c <;> cases ψ₁.evalProp a b c <;>
    cases φ₂.evalProp a b c <;> cases ψ₂.evalProp a b c <;> rfl

/-- Congruence of `ClassicalModalLogic.Equiv` under material implication `ModalFormula.imp`. -/
theorem Equiv.imp {L : ClassicalModalLogic K} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula K}
    (h₁ : L.Equiv φ₁ ψ₁) (h₂ : L.Equiv φ₂ ψ₂) : L.Equiv (φ₁.imp φ₂) (ψ₁.imp ψ₂) := h₁.neg.or h₂

/-- Congruence of `ClassicalModalLogic.Equiv` under bi-implication `ModalFormula.biff`. -/
theorem Equiv.biff {L : ClassicalModalLogic K} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula K}
    (h₁ : L.Equiv φ₁ ψ₁) (h₂ : L.Equiv φ₂ ψ₂) : L.Equiv (φ₁.biff φ₂) (ψ₁.biff ψ₂) :=
  (h₁.imp h₂).and (h₂.imp h₁)

/-- Congruence of `ClassicalModalLogic.Equiv` under possibility `ModalFormula.dia`. -/
theorem Equiv.dia {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} (h : L.Equiv φ ψ) :
    L.Equiv φ.dia ψ.dia := L.re_dia h

/-- Congruence of `ClassicalModalLogic.Equiv` under necessity `ModalFormula.box`. -/
theorem Equiv.box {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} (h : L.Equiv φ ψ) :
    L.Equiv φ.box ψ.box := L.re_box h

/-- Congruence of `ClassicalModalLogic.Equiv` under `ModalFormula.conjList`. -/
theorem Equiv.conjList {L : ClassicalModalLogic K} {l₁ l₂ : List (ModalFormula K)}
    (h : List.Forall₂ L.Equiv l₁ l₂) :
    L.Equiv (ModalFormula.conjList l₁) (ModalFormula.conjList l₂) := by
  induction h with | nil => exact Equiv.refl L .top | cons hhd _ ih => exact hhd.and ih

/-- Congruence of `ClassicalModalLogic.Equiv` under `ModalFormula.disjList`. -/
theorem Equiv.disjList {L : ClassicalModalLogic K} {l₁ l₂ : List (ModalFormula K)}
    (h : List.Forall₂ L.Equiv l₁ l₂) :
    L.Equiv (ModalFormula.disjList l₁) (ModalFormula.disjList l₂) := by
  induction h with | nil => exact Equiv.refl L .bot | cons hhd _ ih => exact hhd.or ih

/-- Replacement of equivalents under `ModalFormula.bindVar`: if $\sigma_1(k) \equiv_L \sigma_2(k)$
for all $k \in \mathrm{vars}(\theta)$, then $\theta[\sigma_1] \equiv_L \theta[\sigma_2]$. -/
theorem Equiv.bindVar_of_mem_varList {L : ClassicalModalLogic K}
    {σ₁ σ₂ : K₁ → ModalFormula K} {θ : ModalFormula K₁}
    (h : ∀ k ∈ θ.varList, L.Equiv (σ₁ k) (σ₂ k)) : L.Equiv (θ.bindVar σ₁) (θ.bindVar σ₂) := by
  induction θ with
  | var k => exact h k (List.mem_singleton.mpr rfl)
  | top => exact Equiv.refl L .top
  | bot => exact Equiv.refl L .bot
  | and _ _ ih₁ ih₂ =>
    exact (ih₁ fun k hk ↦ h k (List.mem_append_left _ hk)).and
      (ih₂ fun k hk ↦ h k (List.mem_append_right _ hk))
  | or _ _ ih₁ ih₂ =>
    exact (ih₁ fun k hk ↦ h k (List.mem_append_left _ hk)).or
      (ih₂ fun k hk ↦ h k (List.mem_append_right _ hk))
  | neg _ ih => exact (ih h).neg
  | box _ ih => exact (ih h).box
  | dia _ ih => exact (ih h).dia

/-- Replacement of equivalents under simultaneous substitution `ModalFormula.bindVar`. -/
theorem Equiv.bindVar {L : ClassicalModalLogic K} {σ₁ σ₂ : K₁ → ModalFormula K}
    (h : ∀ k : K₁, L.Equiv (σ₁ k) (σ₂ k)) (θ : ModalFormula K₁) :
    L.Equiv (θ.bindVar σ₁) (θ.bindVar σ₂) := Equiv.bindVar_of_mem_varList fun k _ ↦ h k

/-- Inductive Hilbert-style derivability generating the axiomatic extension $\mathbf{E} \oplus A$
of minimal classical modal logic $\mathbf{E}$ by an axiom set $A$. -/
inductive Derivable (A : Set (ModalFormula K)) : ModalFormula K → Prop
  /-- Any formula in $A$ is derivable. -/
  | ax {φ : ModalFormula K} : φ ∈ A → Derivable A φ
  /-- Every propositional tautology is derivable. -/
  | prop_taut {φ : ModalFormula K} : φ.IsPropTautology → Derivable A φ
  /-- Every instance $\Box\varphi \leftrightarrow \neg\Diamond\neg\varphi$ is derivable. -/
  | box_dual (φ : ModalFormula K) : Derivable A (φ.box.biff φ.neg.dia.neg)
  /-- Modus ponens rule. -/
  | mp {φ ψ : ModalFormula K} : Derivable A (φ.imp ψ) → Derivable A φ → Derivable A ψ
  /-- Uniform substitution rule along `σ : K → ModalFormula K`. -/
  | subst {φ : ModalFormula K} (σ : K → ModalFormula K) :
      Derivable A φ → Derivable A (φ.bindVar σ)
  /-- Replacement of equivalents under $\Diamond$. -/
  | re_dia {φ ψ : ModalFormula K} : Derivable A (φ.biff ψ) → Derivable A (φ.dia.biff ψ.dia)

/-- Monotonicity of `ClassicalModalLogic.Derivable` in the axiom set $A$. -/
theorem Derivable.mono {A B : Set (ModalFormula K)} (hAB : A ⊆ B) {φ : ModalFormula K}
    (h : Derivable A φ) : Derivable B φ := by
  induction h with
  | ax hφ => exact .ax (hAB hφ) | prop_taut hφ => exact .prop_taut hφ
  | box_dual ψ => exact .box_dual ψ | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | subst σ _ ih => exact .subst σ ih | re_dia _ ih => exact .re_dia ih

/-- Every formula derivable from $A \subseteq L$ belongs to the classical modal logic $L$. -/
theorem Derivable.mem_of_subset {A : Set (ModalFormula K)} {L : ClassicalModalLogic K}
    (hAL : A ⊆ (L : Set (ModalFormula K))) {φ : ModalFormula K} (h : Derivable A φ) : φ ∈ L := by
  induction h with
  | ax hφ => exact hAL hφ | prop_taut hφ => exact L.prop_taut hφ
  | box_dual ψ => exact L.box_dual ψ | mp _ _ ih₁ ih₂ => exact L.mp ih₁ ih₂
  | subst σ _ ih => exact L.subst σ ih | re_dia _ ih => exact L.re_dia ih

/-- Axiomatic extension $\mathbf{E} \oplus A$ generated by a set of modal formulas $A$. -/
@[expose] def extend (A : Set (ModalFormula K)) : ClassicalModalLogic K where
  carrier := {φ : ModalFormula K | Derivable A φ}
  prop_taut' _ h := .prop_taut h
  box_dual' := .box_dual
  mp' _ _ := .mp
  subst' _ σ := .subst σ
  re_dia' _ _ := .re_dia

lemma extend_def (A : Set (ModalFormula K)) :
    (extend A : Set (ModalFormula K)) = {φ : ModalFormula K | Derivable A φ} := rfl

@[simp, grind =] theorem mem_extend {A : Set (ModalFormula K)} {φ : ModalFormula K} :
    φ ∈ extend A ↔ Derivable A φ := Iff.rfl

/-- Every generating set $A$ is contained in `extend A`. -/
theorem subset_extend (A : Set (ModalFormula K)) : A ⊆ (extend A : Set (ModalFormula K)) :=
  fun _ ↦ Derivable.ax

/-- Partial order on `ClassicalModalLogic K` given by set inclusion of theorem sets. -/
instance instPartialOrder (K : Type u) : PartialOrder (ClassicalModalLogic K) :=
  PartialOrder.ofSetLike (ClassicalModalLogic K)

/-- Galois characterization of `extend`: `extend A ≤ L` iff `A ⊆ L`. -/
@[simp, grind =] theorem extend_le_iff {A : Set (ModalFormula K)} {L : ClassicalModalLogic K} :
    extend A ≤ L ↔ A ⊆ (L : Set (ModalFormula K)) :=
  ⟨fun h _ hφ ↦ h (Derivable.ax hφ), fun h _ hφ ↦ hφ.mem_of_subset h⟩

/-- Complete lattice structure on `ClassicalModalLogic K` ($\mathrm{CExt}\mathbf{E}$), with $\bot$
equal to minimal classical modal logic $\mathbf{E}$, $\top$ equal to `Set.univ`, and infima given
by set-theoretic intersections. -/
instance instCompleteLattice (K : Type u) : CompleteLattice (ClassicalModalLogic K) where
  __ := instPartialOrder K
  top :=
    { carrier := Set.univ, prop_taut' _ _ := trivial, box_dual' _ := trivial,
      mp' _ _ _ _ := trivial, subst' _ _ _ := trivial, re_dia' _ _ _ := trivial }
  le_top _ _ _ := trivial
  bot := extend ∅
  bot_le _ := extend_le_iff.mpr (Set.empty_subset _)
  inf L₁ L₂ :=
    { carrier := (L₁ : Set (ModalFormula K)) ∩ L₂
      prop_taut' _ h := ⟨L₁.prop_taut h, L₂.prop_taut h⟩
      box_dual' φ := ⟨L₁.box_dual φ, L₂.box_dual φ⟩
      mp' _ _ h₁ h₂ := ⟨L₁.mp h₁.1 h₂.1, L₂.mp h₁.2 h₂.2⟩
      subst' _ σ h := ⟨L₁.subst σ h.1, L₂.subst σ h.2⟩
      re_dia' _ _ h := ⟨L₁.re_dia h.1, L₂.re_dia h.2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup L₁ L₂ := extend ((L₁ : Set (ModalFormula K)) ∪ L₂)
  le_sup_left _ _ _ h := Derivable.ax (Or.inl h)
  le_sup_right _ _ _ h := Derivable.ax (Or.inr h)
  sup_le _ _ _ h₁ h₂ := extend_le_iff.mpr (Set.union_subset h₁ h₂)
  sInf S :=
    { carrier := {φ : ModalFormula K | ∀ L ∈ S, φ ∈ L}
      prop_taut' _ h L _ := L.prop_taut h, box_dual' φ L _ := L.box_dual φ
      mp' _ _ h₁ h₂ L hL := L.mp (h₁ L hL) (h₂ L hL)
      subst' _ σ h L hL := L.subst σ (h L hL), re_dia' _ _ h L hL := L.re_dia (h L hL) }
  isGLB_sInf _ := ⟨fun _ hL _ h ↦ h _ hL, fun _ hB _ h _ hL ↦ hB hL h⟩
  sSup S := extend (⋃ L ∈ S, (L : Set (ModalFormula K)))
  isLUB_sSup _ :=
    ⟨fun L hL _ hφ ↦ Derivable.ax (Set.mem_iUnion₂.mpr ⟨L, hL, hφ⟩),
      fun _ hB ↦ extend_le_iff.mpr (Set.iUnion₂_subset fun _ hL ↦ hB hL)⟩

@[simp] theorem coe_top : ((⊤ : ClassicalModalLogic K) : Set (ModalFormula K)) = Set.univ := rfl

@[simp] theorem mem_top (φ : ModalFormula K) : φ ∈ (⊤ : ClassicalModalLogic K) := trivial

@[simp] theorem extend_empty : extend (∅ : Set (ModalFormula K)) = ⊥ := rfl

/-- Membership in $\bot = \mathbf{E}$ holds iff `Derivable ∅ φ`. -/
theorem mem_bot_iff_derivable {φ : ModalFormula K} :
    φ ∈ (⊥ : ClassicalModalLogic K) ↔ Derivable ∅ φ := Iff.rfl

@[simp] theorem coe_inf (L₁ L₂ : ClassicalModalLogic K) :
    ((L₁ ⊓ L₂ : ClassicalModalLogic K) : Set (ModalFormula K)) =
      (L₁ : Set (ModalFormula K)) ∩ L₂ := rfl

@[simp, grind =] theorem mem_inf {L₁ L₂ : ClassicalModalLogic K} {φ : ModalFormula K} :
    φ ∈ L₁ ⊓ L₂ ↔ φ ∈ L₁ ∧ φ ∈ L₂ := Iff.rfl

@[simp] theorem coe_sInf (S : Set (ClassicalModalLogic K)) :
    ((sInf S : ClassicalModalLogic K) : Set (ModalFormula K)) = ⋂ L ∈ S, (L : Set _) := by
  ext φ; simp [sInf]

@[simp, grind =] theorem mem_sInf {S : Set (ClassicalModalLogic K)} {φ : ModalFormula K} :
    φ ∈ sInf S ↔ ∀ L ∈ S, φ ∈ L := Iff.rfl

/-- `extend A` equals the infimum of all classical modal logics containing $A$. -/
theorem extend_eq_sInf (A : Set (ModalFormula K)) :
    extend A = sInf {L : ClassicalModalLogic K | A ⊆ (L : Set (ModalFormula K))} :=
  le_antisymm (le_sInf fun _ hL ↦ extend_le_iff.mpr hL) (sInf_le (subset_extend A))

/-- Binary supremum $L_1 \sqcup L_2$ equals `extend (L₁ ∪ L₂)`. -/
theorem sup_eq_extend (L₁ L₂ : ClassicalModalLogic K) :
    L₁ ⊔ L₂ = extend ((L₁ : Set (ModalFormula K)) ∪ L₂) := rfl

/-- Inconsistency characterization: $\bot \in L$ if and only if $L = \top$. -/
@[simp, grind =] theorem bot_mem_iff_eq_top {L : ClassicalModalLogic K} :
    ModalFormula.bot ∈ L ↔ L = ⊤ :=
  ⟨fun hbot ↦ ext_mem fun _ ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ L.mp (L.prop_taut fun _ _ _ ↦ rfl) hbot⟩, fun h ↦ h ▸ trivial⟩

/-- Directed union lemma: for any nonempty chain $C$ of classical modal logics, membership in
`sSup C` coincides with membership in the set-theoretic union of $C$. -/
theorem mem_sSup_of_isChain {C : Set (ClassicalModalLogic K)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) {φ : ModalFormula K} : φ ∈ sSup C ↔ ∃ L ∈ C, φ ∈ L := by
  obtain ⟨L₀, hL₀⟩ := hne
  let U : ClassicalModalLogic K :=
    { carrier := {ψ : ModalFormula K | ∃ L ∈ C, ψ ∈ L}
      prop_taut' _ h := ⟨L₀, hL₀, L₀.prop_taut h⟩, box_dual' ψ := ⟨L₀, hL₀, L₀.box_dual ψ⟩
      mp' := fun _ _ ⟨L₁, hL₁, h₁⟩ ⟨L₂, hL₂, h₂⟩ ↦
        (hC.total hL₁ hL₂).elim (fun hle ↦ ⟨L₂, hL₂, L₂.mp (hle h₁) h₂⟩)
          (fun hle ↦ ⟨L₁, hL₁, L₁.mp h₁ (hle h₂)⟩)
      subst' := fun _ σ ⟨L, hL, h⟩ ↦ ⟨L, hL, L.subst σ h⟩
      re_dia' := fun _ _ ⟨L, hL, h⟩ ↦ ⟨L, hL, L.re_dia h⟩ }
  have hle : sSup C ≤ U := sSup_le fun L hL _ hψ ↦ ⟨L, hL, hψ⟩
  exact ⟨fun h ↦ hle h, fun ⟨L, hL, h⟩ ↦ le_sSup hL h⟩

/-- Lindenbaum Coatom Theorem: every consistent classical modal logic $L \ne \top$ extends to a
maximal consistent classical modal logic (a coatom $M$ in `ClassicalModalLogic K`). -/
theorem exists_le_isCoatom_of_ne_top {L : ClassicalModalLogic K} (hL : L ≠ ⊤) :
    ∃ M : ClassicalModalLogic K, L ≤ M ∧ IsCoatom M := by
  let S : Set (ClassicalModalLogic K) := {M | L ≤ M ∧ M ≠ ⊤}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∃ ub ∈ S, ∀ M ∈ C, M ≤ ub := by
    intro C hCS hC
    rcases C.eq_empty_or_nonempty with rfl | ⟨M₀, hM₀⟩
    · exact ⟨L, ⟨le_rfl, hL⟩, fun _ h ↦ False.elim h⟩
    · refine ⟨sSup C, ⟨(hCS hM₀).1.trans (le_sSup hM₀), fun htop ↦ ?_⟩, fun _ hM ↦ le_sSup hM⟩
      obtain ⟨M, hM, hbotM⟩ :=
        (mem_sSup_of_isChain hC ⟨M₀, hM₀⟩).mp (bot_mem_iff_eq_top.mpr htop)
      exact (hCS hM).2 (bot_mem_iff_eq_top.mp hbotM)
  obtain ⟨M, hM⟩ := zorn_le₀ S hchain
  refine ⟨M, hM.1.1, hM.1.2, fun M' hlt ↦ ?_⟩
  by_contra hne; exact hlt.not_ge (hM.2 ⟨hM.1.1.trans hlt.le, hne⟩ hlt.le)

/-- The complete lattice `ClassicalModalLogic K` is coatomic. -/
instance instIsCoatomic (K : Type u) : IsCoatomic (ClassicalModalLogic K) :=
  ⟨fun _ ↦ or_iff_not_imp_left.mpr fun hne ↦
    let ⟨M, hLM, hMc⟩ := exists_le_isCoatom_of_ne_top hne; ⟨M, hMc, hLM⟩⟩

/-- Classical modal logic $\mathrm{Log}_{\mathrm{sm}}(N)$ of formulas valid on a neighborhood frame
`N : W → Set (Set W)`. -/
@[expose] def ofNbhdFrame (N : W → Set (Set W)) : ClassicalModalLogic K where
  carrier := {φ : ModalFormula K | φ.SmValidOnFrame N}
  prop_taut' _ hφ V w := ModalFormula.smSatisfies_of_isPropTautology hφ N V w
  box_dual' _ _ _ :=
    ModalFormula.smSatisfies_biff.mpr ModalFormula.smSatisfies_box_iff_neg_dia_neg
  mp' _ _ h₁ h₂ V w := ModalFormula.smSatisfies_imp.mp (h₁ V w) (h₂ V w)
  subst' φ σ hφ V w :=
    (ModalFormula.smSatisfies_bindVar σ φ).mpr (hφ (fun k ↦ (σ k).smTruthSet N V) w)
  re_dia' φ ψ h V _ := by
    have hset : φ.smTruthSet N V = ψ.smTruthSet N V :=
      Set.ext fun u ↦ ModalFormula.smSatisfies_biff.mp (h V u)
    exact ModalFormula.smSatisfies_biff.mpr
      (by simp only [ModalFormula.smSatisfies_dia, hset])

lemma ofNbhdFrame_def (N : W → Set (Set W)) :
    (ofNbhdFrame N : ClassicalModalLogic K).carrier =
      {φ : ModalFormula K | φ.SmValidOnFrame N} := rfl

@[simp, grind =] theorem mem_ofNbhdFrame {N : W → Set (Set W)} {φ : ModalFormula K} :
    φ ∈ (ofNbhdFrame N : ClassicalModalLogic K) ↔ φ.SmValidOnFrame N := Iff.rfl

/-- Soundness of minimal classical modal logic $\mathbf{E}$ on any neighborhood frame $(W, N)$ in
any universe `Type w`. -/
theorem Derivable.smValidOnFrame {φ : ModalFormula K} (h : Derivable ∅ φ)
    (N : W → Set (Set W)) : φ.SmValidOnFrame N :=
  h.mem_of_subset (L := ofNbhdFrame N) (Set.empty_subset _)

/-- Over any nonempty world carrier $W$, `ofNbhdFrame N` is consistent ($\ne \top$). -/
theorem ofNbhdFrame_ne_top [hW : Nonempty W] (N : W → Set (Set W)) :
    (ofNbhdFrame N : ClassicalModalLogic K) ≠ ⊤ := by
  obtain ⟨w₀⟩ := hW; intro htop
  exact ModalFormula.smSatisfies_bot N (fun _ ↦ ∅) w₀
    ((bot_mem_iff_eq_top.mpr htop) (fun _ ↦ ∅) w₀)

/-- A classical modal logic $L$ is bounded by `ofNbhdFrame N` iff every theorem of $L$ is valid on
$(W, N)$. -/
theorem le_ofNbhdFrame_iff {L : ClassicalModalLogic K} {N : W → Set (Set W)} :
    L ≤ ofNbhdFrame N ↔ ∀ φ ∈ L, φ.SmValidOnFrame N := Iff.rfl

/-- Minimal normal modal logic $\mathbf{K}$ inside `ClassicalModalLogic K`, generated over
$\mathbf{E}$ by $\Box\top$ and $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$. -/
@[expose] def normalK (K : Type u) : ClassicalModalLogic K :=
  extend ({ModalFormula.top.box} ∪
    {((φ.imp ψ).box.imp (φ.box.imp ψ.box)) | (φ : ModalFormula K) (ψ : ModalFormula K)})

lemma normalK_def (K : Type u) :
    normalK K = extend ({ModalFormula.top.box} ∪
      {((φ.imp ψ).box.imp (φ.box.imp ψ.box)) | (φ : ModalFormula K) (ψ : ModalFormula K)}) := rfl

/-- Necessitation of $\top$ belongs to `normalK K`. -/
theorem top_box_mem_normalK : ModalFormula.top.box ∈ normalK K := Derivable.ax (Or.inl rfl)

/-- Every normal distribution instance $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$
belongs to `normalK K`. -/
theorem box_imp_dist_mem_normalK (φ ψ : ModalFormula K) :
    ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) ∈ normalK K := Derivable.ax (Or.inr ⟨φ, ψ, rfl⟩)

/-- Necessitation rule in `normalK K`: $\varphi \in \mathbf{K}$ implies $\Box\varphi \in
\mathbf{K}$. -/
theorem box_mem_normalK {φ : ModalFormula K} (hφ : φ ∈ normalK K) : φ.box ∈ normalK K := by
  have heq : (normalK K).Equiv .top φ := by
    refine (normalK K).mp ((normalK K).prop_taut fun a b c ↦ ?_) hφ
    simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_biff, ModalFormula.evalProp_top]
    cases φ.evalProp a b c <;> rfl
  exact heq.box.mp top_box_mem_normalK

/-- Soundness of `normalK K` on every augmented relational Kripke frame `R.toNbhd`. -/
theorem normalK_le_ofNbhdFrame_toNbhd (R : SetRel W W) :
    normalK K ≤ ofNbhdFrame R.toNbhd := by
  refine extend_le_iff.mpr ?_
  rintro χ (rfl | ⟨φ, ψ, rfl⟩)
  · rw [SetLike.mem_coe, mem_ofNbhdFrame, ModalFormula.smValidOnFrame_toNbhd]
    exact ModalFormula.ValidOnFrame.box fun V w ↦ ModalFormula.satisfies_top R V w
  · rw [SetLike.mem_coe, mem_ofNbhdFrame, ModalFormula.smValidOnFrame_toNbhd]
    exact ModalFormula.validOnFrame_box_imp_dist R φ ψ

/-- Minimal classical modal logic $\bot = \mathbf{E}$ is strictly weaker than `normalK K`. -/
theorem bot_lt_normalK (K : Type u) : (⊥ : ClassicalModalLogic K) < normalK K := by
  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
  have hmem : (ModalFormula.top : ModalFormula K).box ∈ (⊥ : ClassicalModalLogic K) :=
    hEq ▸ top_box_mem_normalK
  exact hmem.smValidOnFrame (fun _ : Unit ↦ (∅ : Set (Set Unit))) (fun _ ↦ ∅) ()

/-- Minimal normal modal logic `normalK K` is consistent (strictly below $\top$). -/
theorem normalK_lt_top (K : Type u) : normalK K < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    ofNbhdFrame_ne_top (K := K) (∅ : SetRel Unit Unit).toNbhd
      (top_unique (htop ▸ normalK_le_ofNbhdFrame_toNbhd (∅ : SetRel Unit Unit)))

end ClassicalModalLogic
end ClassicalModalLogics

section CanonicalCompleteness
universe u
namespace ClassicalModalLogic
variable {K : Type u}

/-- Local $L$-deducibility $\Gamma \vdash_L \varphi$ from world assumptions $\Gamma$ and theorems
of $L$ using modus ponens alone. -/
inductive LocalDed (L : ClassicalModalLogic K) (Γ : Set (ModalFormula K)) : ModalFormula K → Prop
  /-- World assumption in $\Gamma$. -/
  | mem {φ : ModalFormula K} : φ ∈ Γ → LocalDed L Γ φ
  /-- Theorem of $L$. -/
  | thm {φ : ModalFormula K} : φ ∈ L → LocalDed L Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : ModalFormula K} : LocalDed L Γ (φ.imp ψ) → LocalDed L Γ φ → LocalDed L Γ ψ

/-- Monotonicity of local $L$-deducibility in the assumption set $\Gamma$. -/
theorem LocalDed.mono {L : ClassicalModalLogic K} {Γ Δ : Set (ModalFormula K)} (h : Γ ⊆ Δ)
    {φ : ModalFormula K} (hd : LocalDed L Γ φ) : LocalDed L Δ φ := by
  induction hd with
  | mem hφ => exact .mem (h hφ) | thm hφ => exact .thm hφ | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Local $L$-deducibility from the empty set coincides with membership in $L$. -/
@[simp, grind =] theorem localDed_empty_iff {L : ClassicalModalLogic K} {φ : ModalFormula K} :
    LocalDed L ∅ φ ↔ φ ∈ L :=
  ⟨fun hd ↦ by
    induction hd with
    | mem h => exact False.elim h | thm h => exact h
    | mp _ _ ih₁ ih₂ => exact L.mp ih₁ ih₂, LocalDed.thm⟩

/-- Deduction theorem for local $L$-deducibility: $\Gamma \cup \{\varphi\} \vdash_L \psi$ iff
$\Gamma \vdash_L \varphi \to \psi$. -/
theorem localDed_insert_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    {φ ψ : ModalFormula K} : LocalDed L (insert φ Γ) ψ ↔ LocalDed L Γ (φ.imp ψ) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ .mp (hd.mono (Set.subset_insert φ Γ)) (.mem (Set.mem_insert φ Γ))⟩
  induction hd with
  | @mem χ h =>
    rcases Set.mem_insert_iff.mp h with rfl | hΓ
    · refine .thm (L.prop_taut fun a b c ↦ ?_)
      rw [ModalFormula.evalProp_imp]; cases χ.evalProp a b c <;> rfl
    · refine .mp (.thm (L.prop_taut fun a b c ↦ ?_)) (.mem hΓ)
      simp only [ModalFormula.evalProp_imp]
      cases χ.evalProp a b c <;> cases φ.evalProp a b c <;> rfl
  | @thm χ h =>
    refine .mp (.thm (L.prop_taut fun a b c ↦ ?_)) (.thm h)
    simp only [ModalFormula.evalProp_imp]
    cases χ.evalProp a b c <;> cases φ.evalProp a b c <;> rfl
  | @mp α β _ _ ih₁ ih₂ =>
    refine .mp (.mp (.thm (L.prop_taut fun a b c ↦ ?_)) ih₁) ih₂
    simp only [ModalFormula.evalProp_imp]
    cases φ.evalProp a b c <;> cases α.evalProp a b c <;> cases β.evalProp a b c <;> rfl

private lemma localDed_sUnion_of_isChain {L : ClassicalModalLogic K}
    {C : Set (Set (ModalFormula K))} (hC : IsChain (· ⊆ ·) C) (hne : C.Nonempty)
    {φ : ModalFormula K} (hd : LocalDed L (⋃₀ C) φ) : ∃ Δ ∈ C, LocalDed L Δ φ := by
  obtain ⟨Δ₀, hΔ₀⟩ := hne
  induction hd with
  | mem h => obtain ⟨Δ, hΔ, hφ⟩ := h; exact ⟨Δ, hΔ, .mem hφ⟩
  | thm h => exact ⟨Δ₀, hΔ₀, .thm h⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hd₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hd₂⟩ := ih₂
    exact (hC.total hΔ₁ hΔ₂).elim (fun h₁₂ ↦ ⟨Δ₂, hΔ₂, .mp (hd₁.mono h₁₂) hd₂⟩)
      (fun h₂₁ ↦ ⟨Δ₁, hΔ₁, .mp hd₁ (hd₂.mono h₂₁)⟩)

/-- A set of formulas $\Gamma$ is *$L$-consistent* if $\bot$ is not locally $L$-deducible from
$\Gamma$. -/
@[expose] def IsConsistent (L : ClassicalModalLogic K) (Γ : Set (ModalFormula K)) : Prop :=
  ¬ LocalDed L Γ .bot

lemma isConsistent_def (L : ClassicalModalLogic K) (Γ : Set (ModalFormula K)) :
    IsConsistent L Γ = ¬ LocalDed L Γ .bot := rfl

@[simp, grind =] theorem isConsistent_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)} :
    IsConsistent L Γ ↔ ¬ LocalDed L Γ .bot := Iff.rfl

/-- Refutation criterion: $\{\neg\varphi\}$ is $L$-consistent if and only if $\varphi \notin L$. -/
theorem isConsistent_singleton_neg_iff {L : ClassicalModalLogic K} {φ : ModalFormula K} :
    IsConsistent L {φ.neg} ↔ φ ∉ L := by
  refine not_congr ?_
  have hset : ({φ.neg} : Set (ModalFormula K)) = insert φ.neg ∅ := by ext; simp
  rw [hset, localDed_insert_iff, localDed_empty_iff]
  have heq : L.Equiv (φ.neg.imp .bot) φ := L.prop_taut fun a b c ↦ by
    simp only [ModalFormula.evalProp_biff, ModalFormula.evalProp_imp, ModalFormula.evalProp_neg,
      ModalFormula.evalProp_bot]
    cases φ.evalProp a b c <;> rfl
  exact ⟨heq.mp, heq.mpr⟩

/-- A set of formulas $\Gamma$ is *maximal $L$-consistent* if it is $L$-consistent and has no
strictly larger $L$-consistent superset. -/
@[expose] def IsMaxConsistent (L : ClassicalModalLogic K) (Γ : Set (ModalFormula K)) : Prop :=
  IsConsistent L Γ ∧ ∀ ⦃Δ : Set (ModalFormula K)⦄, IsConsistent L Δ → Γ ⊆ Δ → Δ ⊆ Γ

lemma isMaxConsistent_def (L : ClassicalModalLogic K) (Γ : Set (ModalFormula K)) :
    IsMaxConsistent L Γ =
      (IsConsistent L Γ ∧ ∀ ⦃Δ : Set (ModalFormula K)⦄, IsConsistent L Δ → Γ ⊆ Δ → Δ ⊆ Γ) := rfl

@[simp, grind =] theorem isMaxConsistent_iff {L : ClassicalModalLogic K}
    {Γ : Set (ModalFormula K)} : IsMaxConsistent L Γ ↔
      IsConsistent L Γ ∧ ∀ ⦃Δ : Set (ModalFormula K)⦄, IsConsistent L Δ → Γ ⊆ Δ → Δ ⊆ Γ := Iff.rfl

/-- Lindenbaum's Lemma: every $L$-consistent set $\Gamma$ extends to a maximal $L$-consistent set.
-/
theorem exists_isMaxConsistent_superset {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsConsistent L Γ) : ∃ M : Set (ModalFormula K), Γ ⊆ M ∧ IsMaxConsistent L M := by
  let S : Set (Set (ModalFormula K)) := {Δ | Γ ⊆ Δ ∧ IsConsistent L Δ}
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → ∃ ub ∈ S, ∀ Δ ∈ C, Δ ⊆ ub := by
    intro C hCS hC
    rcases C.eq_empty_or_nonempty with rfl | ⟨Δ₀, hΔ₀⟩
    · exact ⟨Γ, ⟨Set.Subset.rfl, hΓ⟩, fun _ h ↦ False.elim h⟩
    · refine ⟨⋃₀ C, ⟨(hCS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀), fun hbot ↦ ?_⟩,
        fun _ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
      obtain ⟨Δ, hΔ, hd⟩ := localDed_sUnion_of_isChain hC ⟨Δ₀, hΔ₀⟩ hbot
      exact (hCS hΔ).2 hd
  obtain ⟨M, hM⟩ := zorn_subset S hchain
  exact ⟨M, hM.1.1, hM.1.2, fun _ hΔ hMΔ ↦ hM.2 ⟨hM.1.1.trans hMΔ, hΔ⟩ hMΔ⟩

/-- Every maximal $L$-consistent set is closed under local $L$-deducibility. -/
theorem IsMaxConsistent.mem_of_localDed {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) {φ : ModalFormula K} (hd : LocalDed L Γ φ) : φ ∈ Γ :=
  hΓ.2 (fun hbot ↦ hΓ.1 (.mp (localDed_insert_iff.mp hbot) hd))
    (Set.subset_insert φ Γ) (Set.mem_insert φ Γ)

/-- Every maximal $L$-consistent set contains all theorems of $L$. -/
theorem IsMaxConsistent.mem_of_mem_logic {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) {φ : ModalFormula K} (hφ : φ ∈ L) : φ ∈ Γ :=
  hΓ.mem_of_localDed (.thm hφ)

/-- Modus ponens closure of a maximal $L$-consistent set. -/
theorem IsMaxConsistent.mp {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) {φ ψ : ModalFormula K} (himp : φ.imp ψ ∈ Γ) (hφ : φ ∈ Γ) : ψ ∈ Γ :=
  hΓ.mem_of_localDed (.mp (.mem himp) (.mem hφ))

/-- Negation completeness of a maximal $L$-consistent set: $\neg\varphi \in \Gamma \iff
\varphi \notin \Gamma$. -/
theorem IsMaxConsistent.neg_mem_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) (φ : ModalFormula K) : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  refine ⟨fun hneg hφ ↦ hΓ.1 ?_, fun hnφ ↦ ?_⟩
  · refine .mp (.mp (.thm (L.prop_taut fun a b c ↦ ?_)) (.mem hneg)) (.mem hφ)
    simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_neg, ModalFormula.evalProp_bot]
    cases φ.evalProp a b c <;> rfl
  · have hncons : ¬ IsConsistent L (insert φ Γ) :=
      fun hc ↦ hnφ (hΓ.2 hc (Set.subset_insert φ Γ) (Set.mem_insert φ Γ))
    rw [isConsistent_iff, not_not, localDed_insert_iff] at hncons
    refine hΓ.mem_of_localDed (.mp (.thm (L.prop_taut fun a b c ↦ ?_)) hncons)
    simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_neg, ModalFormula.evalProp_bot]
    cases φ.evalProp a b c <;> rfl

/-- Verum $\top$ belongs to every maximal $L$-consistent set. -/
theorem IsMaxConsistent.top_mem {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) : ModalFormula.top ∈ Γ :=
  hΓ.mem_of_mem_logic (L.prop_taut fun _ _ _ ↦ rfl)

/-- Falsum $\bot$ never belongs to a maximal $L$-consistent set. -/
theorem IsMaxConsistent.bot_notMem {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) : ModalFormula.bot ∉ Γ := fun h ↦ hΓ.1 (.mem h)

theorem IsMaxConsistent.and_mem_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) (φ ψ : ModalFormula K) : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  refine ⟨fun h ↦ ⟨hΓ.mp (hΓ.mem_of_mem_logic (L.prop_taut fun a b c ↦ ?_)) h,
    hΓ.mp (hΓ.mem_of_mem_logic (L.prop_taut fun a b c ↦ ?_)) h⟩,
    fun ⟨h₁, h₂⟩ ↦ hΓ.mp (hΓ.mp (hΓ.mem_of_mem_logic (L.prop_taut fun a b c ↦ ?_)) h₁) h₂⟩
  · simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_and]
    cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl
  · simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_and]
    cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl
  · simp only [ModalFormula.evalProp_imp, ModalFormula.evalProp_and]
    cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl

theorem IsMaxConsistent.or_mem_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) (φ ψ : ModalFormula K) : φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  classical
  rw [← not_iff_not, ← hΓ.neg_mem_iff, not_or, ← hΓ.neg_mem_iff, ← hΓ.neg_mem_iff,
    ← hΓ.and_mem_iff]
  have heq : L.Equiv (φ.or ψ).neg (φ.neg.and ψ.neg) := L.prop_taut fun a b c ↦ by
    simp only [ModalFormula.evalProp_biff, ModalFormula.evalProp_neg, ModalFormula.evalProp_or,
      ModalFormula.evalProp_and]
    cases φ.evalProp a b c <;> cases ψ.evalProp a b c <;> rfl
  exact ⟨fun h ↦ hΓ.mp (hΓ.mem_of_mem_logic (L.mp (L.prop_taut (taut_biff_mp_left _ _)) heq)) h,
    fun h ↦ hΓ.mp (hΓ.mem_of_mem_logic (L.mp (L.prop_taut (taut_biff_mp_right _ _)) heq)) h⟩

theorem IsMaxConsistent.imp_mem_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) (φ ψ : ModalFormula K) : φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  classical rw [ModalFormula.imp_def, hΓ.or_mem_iff, hΓ.neg_mem_iff, imp_iff_not_or]

theorem IsMaxConsistent.biff_mem_iff {L : ClassicalModalLogic K} {Γ : Set (ModalFormula K)}
    (hΓ : IsMaxConsistent L Γ) (φ ψ : ModalFormula K) : φ.biff ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [ModalFormula.biff_def, hΓ.and_mem_iff, hΓ.imp_mem_iff, hΓ.imp_mem_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

/-- Canonical neighborhood system $N^{\mathrm{can}}_L$ on maximal $L$-consistent sets
`{Γ : Set (ModalFormula K) // IsMaxConsistent L Γ}`. -/
@[expose] def canonNbhd (L : ClassicalModalLogic K)
    (w : {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ}) :
    Set (Set {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ}) :=
  {X | ∃ ψ : ModalFormula K, X = {u | ψ ∈ u.val} ∧ ψ.box ∈ w.val}

lemma canonNbhd_def (L : ClassicalModalLogic K)
    (w : {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ}) :
    canonNbhd L w = {X | ∃ ψ : ModalFormula K, X = {u | ψ ∈ u.val} ∧ ψ.box ∈ w.val} := rfl

/-- Canonical atomic valuation $V^{\mathrm{can}}_L$ on maximal $L$-consistent sets. -/
@[expose] def canonVal (L : ClassicalModalLogic K) (k : K) :
    Set {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ} := {u | .var k ∈ u.val}

lemma canonVal_def (L : ClassicalModalLogic K) (k : K) :
    canonVal L k = {u | .var k ∈ u.val} := rfl

/-- Two formulas have equal proof sets across all maximal $L$-consistent sets iff they are
$L$-equivalent ($\varphi \leftrightarrow \psi \in L$). -/
theorem canon_ext_eq_iff {L : ClassicalModalLogic K} {φ ψ : ModalFormula K} :
    ({u : {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ} | φ ∈ u.val} =
      {u | ψ ∈ u.val}) ↔ φ.biff ψ ∈ L := by
  refine ⟨fun hEq ↦ ?_, fun hiff ↦ Set.ext fun u ↦ (u.property.biff_mem_iff φ ψ).mp
    (u.property.mem_of_mem_logic hiff)⟩
  by_contra hnot
  obtain ⟨Γ, hsub, hΓ⟩ :=
    exists_isMaxConsistent_superset (isConsistent_singleton_neg_iff.mpr hnot)
  have hu : φ ∈ Γ ↔ ψ ∈ Γ := by simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq ⟨Γ, hΓ⟩
  exact ((hΓ.neg_mem_iff _).mp (hsub (Set.mem_singleton _))) ((hΓ.biff_mem_iff φ ψ).mpr hu)

/-- Characterization of proof-set membership in `ClassicalModalLogic.canonNbhd`. -/
theorem mem_canonNbhd_proofSet_iff {L : ClassicalModalLogic K}
    {w : {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ}} {φ : ModalFormula K} :
    {u : {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ} | φ ∈ u.val} ∈ canonNbhd L w ↔
      φ.box ∈ w.val :=
  ⟨fun ⟨_, hEq, hbox⟩ ↦ ((w.property.biff_mem_iff _ _).mp
    (w.property.mem_of_mem_logic (L.re_box (canon_ext_eq_iff.mp hEq)))).mpr hbox,
    fun hbox ↦ ⟨φ, rfl, hbox⟩⟩

/-- Canonical Scott–Montague Truth Lemma: the Scott–Montague truth set of $\varphi$ in the
canonical neighborhood model `(canonNbhd L, canonVal L)` equals `{u | φ ∈ u.val}`. -/
theorem smTruthSet_canon (L : ClassicalModalLogic K) (φ : ModalFormula K) :
    φ.smTruthSet (canonNbhd L) (canonVal L) = {u | φ ∈ u.val} := by
  induction φ with
  | var _ => rfl
  | top => ext u; exact ⟨fun _ ↦ u.property.top_mem, fun _ ↦ trivial⟩
  | bot => ext u; exact ⟨False.elim, fun h ↦ u.property.bot_notMem h⟩
  | and _ _ ih₁ ih₂ =>
    ext u; simp only [ModalFormula.smTruthSet_and, ih₁, ih₂, Set.mem_inter_iff,
      Set.mem_ofPred_eq, u.property.and_mem_iff]
  | or _ _ ih₁ ih₂ =>
    ext u; simp only [ModalFormula.smTruthSet_or, ih₁, ih₂, Set.mem_union, Set.mem_ofPred_eq,
      u.property.or_mem_iff]
  | neg _ ih =>
    ext u; simp only [ModalFormula.smTruthSet_neg, ih, Set.mem_compl_iff, Set.mem_ofPred_eq,
      u.property.neg_mem_iff]
  | box _ ih =>
    ext w; simp only [ModalFormula.smTruthSet_box, ih, Set.mem_ofPred_eq,
      mem_canonNbhd_proofSet_iff]
  | dia ψ ih =>
    ext w
    have hcompl : ({u : {Γ // IsMaxConsistent L Γ} | ψ ∈ u.val})ᶜ = {u | ψ.neg ∈ u.val} := by
      ext u; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, u.property.neg_mem_iff]
    simp only [ModalFormula.smTruthSet_dia, ih, hcompl, Set.mem_ofPred_eq,
      mem_canonNbhd_proofSet_iff, ← w.property.neg_mem_iff]
    exact ((w.property.biff_mem_iff _ _).mp (w.property.mem_of_mem_logic (L.dia_dual ψ))).symm

@[simp, grind =] theorem smSatisfies_canon {L : ClassicalModalLogic K}
    {w : {Γ : Set (ModalFormula K) // IsMaxConsistent L Γ}} {φ : ModalFormula K} :
    φ.SmSatisfies (canonNbhd L) (canonVal L) w ↔ φ ∈ w.val := by
  rw [ModalFormula.smSatisfies_iff, smTruthSet_canon, Set.mem_ofPred_eq]

/-- Canonical Scott–Montague Completeness for arbitrary classical modal logics $L \in
\mathrm{CExt}\mathbf{E}$: $\varphi \in L$ iff $\varphi$ is valid in `(canonNbhd L, canonVal L)`. -/
theorem mem_iff_smValidInModel_canon {L : ClassicalModalLogic K} {φ : ModalFormula K} :
    φ ∈ L ↔ φ.SmValidInModel (canonNbhd L) (canonVal L) := by
  refine ⟨fun hφ w ↦ smSatisfies_canon.mpr (w.property.mem_of_mem_logic hφ), fun hval ↦ ?_⟩
  by_contra hnot
  obtain ⟨Γ, hsub, hΓ⟩ :=
    exists_isMaxConsistent_superset (isConsistent_singleton_neg_iff.mpr hnot)
  exact ((hΓ.neg_mem_iff φ).mp (hsub (Set.mem_singleton _)))
    (smSatisfies_canon.mp (hval ⟨Γ, hΓ⟩))

/-- Soundness and Completeness of minimal classical modal logic $\mathbf{E}$ with respect to
Scott–Montague neighborhood semantics: $\varphi \in \bot \iff \varphi.\mathrm{SmValid}$. -/
theorem mem_bot_iff_smValid {φ : ModalFormula K} :
    φ ∈ (⊥ : ClassicalModalLogic K) ↔ φ.SmValid :=
  ⟨fun h _ N ↦ h.smValidOnFrame N,
    fun h ↦ mem_iff_smValidInModel_canon.mpr
      (h {Γ : Set (ModalFormula K) // IsMaxConsistent ⊥ Γ} (canonNbhd ⊥) (canonVal ⊥))⟩

end ClassicalModalLogic
end CanonicalCompleteness

end ModalLogic
