module

public import PaperLib.Logic.AlgebraicLogic.Algebraizability
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Algebra.Polynomial.Laurent

/-!
# Commutative-Ring Separation for Sentential Craig Interpolation vs. Amalgamation

This module constructs the canonical equational sentential logic `commRingLogic` ($S_{\mathrm{CR}}$)
over `FirstOrder.Language.ring`, identifies its consequence relation with ideal membership in the
polynomial ring `MvPolynomial ℕ ℤ`, proves that `commRingLogic` is finitary and finitely
algebraizable with equivalent algebraic semantics `commRingClass`, establishes finitary Craig
interpolation (without side premises) for `commRingLogic`, and refutes both the amalgamation
property for `commRingClass` and Maehara interpolation (with side premises) for `commRingLogic`.

## Main declarations

- `FirstOrder.Language.mvPolyOfTerm`, `FirstOrder.Language.termOfMvPoly`: bidirectional
  translation between `Language.ring.Term α` and `MvPolynomial α ℤ` preserving variable supports
  and realizations in compatible commutative rings.
- `FirstOrder.Language.eqConseq_commRingClass_iff_mem_ideal`,
  `FirstOrder.Language.eqConseq_commRingClass_iff`: ideal-membership characterization and universe
  invariance of equational consequence over `commRingClass`.
- `FirstOrder.Language.commRingLogic`, `FirstOrder.Language.commRingLogic_entails_iff_mem_ideal`,
  `FirstOrder.Language.isFinitary_commRingLogic`: the commutative-ring sentential logic
  `commRingLogic`, its ideal-membership characterization, and finitariness.
- `FirstOrder.Language.hasAlgebraizingPair_commRingLogic`,
  `FirstOrder.Language.isFinitelyAlgebraizableWrt_commRingLogic`,
  `FirstOrder.Language.isFinitelyAlgebraizable_commRingLogic`,
  `FirstOrder.Language.isEquivAlgSemantics_commRingLogic`: finite algebraizability of
  `commRingLogic` via `τ(x) = {(x, 0)}` and `Δ(x, y) = {x + -y}` with equivalent algebraic
  semantics `commRingClass`.
- `FirstOrder.Language.commRingLogic_craig_property`: finitary Craig interpolation (without side
  premises) for `commRingLogic`.
- `FirstOrder.Language.commRingClass_not_amalgamation`,
  `FirstOrder.Language.commRingLogic_not_maehara_property`: counterexamples showing that
  `commRingClass` fails the amalgamation property (via `ℤ[x]`, `ℤ[x, x⁻¹]`, and `ℤ[x, y]/(xy)`)
  and `commRingLogic` fails Maehara interpolation (via `{z * x - 1}` and `{x * y}` entailing `y`).

## References

* Willem J. Blok and Don Pigozzi, *Algebraizable Logics*, Memoirs of the AMS 77(396) (1989).
* Josep Maria Font, *Abstract Algebraic Logic: An Introductory Textbook*, College Publications
  (2016).
* Jonte Deakin and Ian Shillito, *Bi-intuitionistic logics through the abstract algebraic logic
  lens*, arXiv:2503.17159 (2025; CC BY 4.0; prior Rocq mechanization:
  https://github.com/ianshil/algbiint).
-/

@[expose] public section

universe w w₁ w₂

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Polynomial–Term Correspondence over `Language.ring` -/

section PolynomialTranslation

private lemma ring_term_subst_zero {α β : Type*} (σ : α → Language.ring.Term β) :
    (0 : Language.ring.Term α).subst σ = 0 := by
  change (Term.func FirstOrder.Ring.zeroFunc _).subst σ = Term.func FirstOrder.Ring.zeroFunc _
  simp only [Term.subst]
  apply congrArg
  funext i
  exact Fin.elim0 i

private lemma ring_term_subst_add {α β : Type*} (t₁ t₂ : Language.ring.Term α)
    (σ : α → Language.ring.Term β) :
    (t₁ + t₂).subst σ = t₁.subst σ + t₂.subst σ := by
  simp only [FirstOrder.Ring.add_def, Functions.apply₂, Term.subst]
  refine congrArg (Term.func FirstOrder.Ring.addFunc) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

private lemma ring_term_subst_neg {α β : Type*} (t : Language.ring.Term α)
    (σ : α → Language.ring.Term β) :
    (-t).subst σ = -(t.subst σ) := by
  simp only [FirstOrder.Ring.neg_def, Functions.apply₁, Term.subst]
  refine congrArg (Term.func FirstOrder.Ring.negFunc) (funext fun i ↦ ?_)
  fin_cases i; rfl

private lemma varFinset_relabel {L : Language} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (t : L.Term α) : (t.relabel g).varFinset = t.varFinset.image g := by
  induction t with
  | var a => simp [Term.relabel]
  | func f ts ih =>
    ext b
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩

/-- Translate a `Language.ring`-term over `α` into the corresponding integer multivariate polynomial
in `MvPolynomial α ℤ`. -/
noncomputable def mvPolyOfTerm {α : Type*} : Language.ring.Term α → MvPolynomial α ℤ
  | .var a => MvPolynomial.X a
  | .func .add ts => mvPolyOfTerm (ts 0) + mvPolyOfTerm (ts 1)
  | .func .mul ts => mvPolyOfTerm (ts 0) * mvPolyOfTerm (ts 1)
  | .func .neg ts => -mvPolyOfTerm (ts 0)
  | .func .zero _ => 0
  | .func .one _ => 1

/-- Definitional recursion formula for `mvPolyOfTerm`. -/
theorem mvPolyOfTerm_def {α : Type*} (t : Language.ring.Term α) :
    mvPolyOfTerm t = match t with
      | .var a => MvPolynomial.X a
      | .func .add ts => mvPolyOfTerm (ts 0) + mvPolyOfTerm (ts 1)
      | .func .mul ts => mvPolyOfTerm (ts 0) * mvPolyOfTerm (ts 1)
      | .func .neg ts => -mvPolyOfTerm (ts 0)
      | .func .zero _ => 0
      | .func .one _ => 1 := by
  cases t with
  | var _ => rfl
  | func fn _ => cases fn <;> rfl

@[simp, grind =] theorem mvPolyOfTerm_var {α : Type*} (a : α) :
    mvPolyOfTerm (Term.var a : Language.ring.Term α) = MvPolynomial.X a := rfl

@[simp, grind =] theorem mvPolyOfTerm_zero {α : Type*} :
    mvPolyOfTerm (0 : Language.ring.Term α) = 0 := rfl

@[simp, grind =] theorem mvPolyOfTerm_one {α : Type*} :
    mvPolyOfTerm (1 : Language.ring.Term α) = 1 := rfl

@[simp, grind =] theorem mvPolyOfTerm_add {α : Type*} (t₁ t₂ : Language.ring.Term α) :
    mvPolyOfTerm (t₁ + t₂) = mvPolyOfTerm t₁ + mvPolyOfTerm t₂ := rfl

@[simp, grind =] theorem mvPolyOfTerm_mul {α : Type*} (t₁ t₂ : Language.ring.Term α) :
    mvPolyOfTerm (t₁ * t₂) = mvPolyOfTerm t₁ * mvPolyOfTerm t₂ := rfl

@[simp, grind =] theorem mvPolyOfTerm_neg {α : Type*} (t : Language.ring.Term α) :
    mvPolyOfTerm (-t) = -mvPolyOfTerm t := rfl

/-- Evaluating `mvPolyOfTerm t` in any compatible commutative ring `R` agrees with `t.realize`. -/
@[simp, grind =] theorem aeval_mvPolyOfTerm {α R : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] (v : α → R) (t : Language.ring.Term α) :
    MvPolynomial.aeval v (mvPolyOfTerm t) = t.realize v := by
  induction t with
  | var a => simp
  | func fn ts ih =>
    cases fn with
    | add =>
      change MvPolynomial.aeval v (mvPolyOfTerm (ts 0) + mvPolyOfTerm (ts 1)) = _
      simp [Term.realize, FirstOrder.Ring.CompatibleRing.funMap_add, ih]
    | mul =>
      change MvPolynomial.aeval v (mvPolyOfTerm (ts 0) * mvPolyOfTerm (ts 1)) = _
      simp [Term.realize, FirstOrder.Ring.CompatibleRing.funMap_mul, ih]
    | neg =>
      change MvPolynomial.aeval v (-mvPolyOfTerm (ts 0)) = _
      simp [Term.realize, FirstOrder.Ring.CompatibleRing.funMap_neg, ih]
    | zero =>
      change MvPolynomial.aeval v (0 : MvPolynomial α ℤ) = _
      simp [Term.realize, FirstOrder.Ring.CompatibleRing.funMap_zero]
    | one =>
      change MvPolynomial.aeval v (1 : MvPolynomial α ℤ) = _
      simp [Term.realize, FirstOrder.Ring.CompatibleRing.funMap_one]

/-- Relabeling variables in a `Language.ring`-term commutes with `mvPolyOfTerm`. -/
theorem mvPolyOfTerm_relabel {α β : Type*} (g : α → β) (t : Language.ring.Term α) :
    mvPolyOfTerm (t.relabel g) = MvPolynomial.rename g (mvPolyOfTerm t) := by
  induction t with
  | var a => simp
  | func fn ts ih =>
    cases fn with
    | add =>
      change mvPolyOfTerm ((ts 0).relabel g) + mvPolyOfTerm ((ts 1).relabel g) =
        MvPolynomial.rename g (mvPolyOfTerm (ts 0) + mvPolyOfTerm (ts 1))
      simp [ih]
    | mul =>
      change mvPolyOfTerm ((ts 0).relabel g) * mvPolyOfTerm ((ts 1).relabel g) =
        MvPolynomial.rename g (mvPolyOfTerm (ts 0) * mvPolyOfTerm (ts 1))
      simp [ih]
    | neg =>
      change -mvPolyOfTerm ((ts 0).relabel g) = MvPolynomial.rename g (-mvPolyOfTerm (ts 0))
      simp [ih]
    | zero =>
      change (0 : MvPolynomial β ℤ) = MvPolynomial.rename g 0
      simp
    | one =>
      change (1 : MvPolynomial β ℤ) = MvPolynomial.rename g 1
      simp

/-- Every variable occurring in `mvPolyOfTerm t` belongs to `t.varFinset`. -/
theorem vars_mvPolyOfTerm_subset {α : Type*} [DecidableEq α] (t : Language.ring.Term α) :
    ((mvPolyOfTerm t).vars : Set α) ⊆ (t.varFinset : Set α) := by
  induction t with
  | var a => simp
  | func fn ts ih =>
    cases fn with
    | add =>
      change ((mvPolyOfTerm (ts 0) + mvPolyOfTerm (ts 1)).vars : Set α) ⊆ _
      refine (Finset.coe_subset.mpr (MvPolynomial.vars_add_subset _ _)).trans ?_
      simp only [Finset.coe_union, Set.union_subset_iff, Term.varFinset]
      have h0 : (ts 0).varFinset ⊆ Finset.univ.biUnion fun i ↦ (ts i).varFinset :=
        Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset) (Finset.mem_univ 0)
      have h1 : (ts 1).varFinset ⊆ Finset.univ.biUnion fun i ↦ (ts i).varFinset :=
        Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset) (Finset.mem_univ 1)
      exact ⟨(ih 0).trans (Finset.coe_subset.mpr h0), (ih 1).trans (Finset.coe_subset.mpr h1)⟩
    | mul =>
      change ((mvPolyOfTerm (ts 0) * mvPolyOfTerm (ts 1)).vars : Set α) ⊆ _
      refine (Finset.coe_subset.mpr (MvPolynomial.vars_mul _ _)).trans ?_
      simp only [Finset.coe_union, Set.union_subset_iff, Term.varFinset]
      have h0 : (ts 0).varFinset ⊆ Finset.univ.biUnion fun i ↦ (ts i).varFinset :=
        Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset) (Finset.mem_univ 0)
      have h1 : (ts 1).varFinset ⊆ Finset.univ.biUnion fun i ↦ (ts i).varFinset :=
        Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset) (Finset.mem_univ 1)
      exact ⟨(ih 0).trans (Finset.coe_subset.mpr h0), (ih 1).trans (Finset.coe_subset.mpr h1)⟩
    | neg =>
      change ((-mvPolyOfTerm (ts 0)).vars : Set α) ⊆ _
      rw [MvPolynomial.vars_neg]
      simp only [Term.varFinset]
      have h0 : (ts 0).varFinset ⊆ Finset.univ.biUnion fun i ↦ (ts i).varFinset :=
        Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset) (Finset.mem_univ 0)
      exact (ih 0).trans (Finset.coe_subset.mpr h0)
    | zero =>
      change ((0 : MvPolynomial α ℤ).vars : Set α) ⊆ _
      simp
    | one =>
      change ((1 : MvPolynomial α ℤ).vars : Set α) ⊆ _
      simp

/-- Construct a `Language.ring`-term representing `p : MvPolynomial α ℤ` using only variables in
`p.vars`. -/
noncomputable def termOfMvPoly {α : Type*} (p : MvPolynomial α ℤ) : Language.ring.Term α :=
  (FirstOrder.Ring.termOfFreeCommRing
    ((freeCommRingEquivMvPolynomialInt p.vars).symm
      (p.killCompl Subtype.val_injective))).relabel Subtype.val

/-- Definitional formula for `termOfMvPoly`. -/
theorem termOfMvPoly_def {α : Type*} (p : MvPolynomial α ℤ) :
    termOfMvPoly p = (FirstOrder.Ring.termOfFreeCommRing
      ((freeCommRingEquivMvPolynomialInt p.vars).symm
        (p.killCompl Subtype.val_injective))).relabel Subtype.val := rfl

private lemma lift_freeCommRingEquiv_symm {α R : Type*} [CommRing R] (v : α → R)
    (q : MvPolynomial α ℤ) :
    FreeCommRing.lift v ((freeCommRingEquivMvPolynomialInt α).symm q) = MvPolynomial.aeval v q := by
  have hcomp : ((MvPolynomial.aeval (R := ℤ) v).toRingHom.comp
      (freeCommRingEquivMvPolynomialInt α).toRingHom) = FreeCommRing.lift v := by
    ext x
    simp [freeCommRingEquivMvPolynomialInt]
  calc
    FreeCommRing.lift v ((freeCommRingEquivMvPolynomialInt α).symm q)
      = MvPolynomial.aeval v
          ((freeCommRingEquivMvPolynomialInt α)
            ((freeCommRingEquivMvPolynomialInt α).symm q)) := by
        rw [← hcomp]; rfl
    _ = MvPolynomial.aeval v q := by simp

private lemma rename_killCompl_vars {α : Type*} (p : MvPolynomial α ℤ) :
    MvPolynomial.rename (Subtype.val : p.vars → α) (p.killCompl Subtype.val_injective) = p := by
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_coe_vars_eq p
  calc
    MvPolynomial.rename (Subtype.val : p.vars → α) (p.killCompl Subtype.val_injective)
      = MvPolynomial.rename (Subtype.val : p.vars → α)
          ((MvPolynomial.rename (Subtype.val : p.vars → α) q).killCompl Subtype.val_injective) :=
        congrArg (fun r ↦ MvPolynomial.rename (Subtype.val : p.vars → α)
          (r.killCompl Subtype.val_injective)) hq.symm
    _ = MvPolynomial.rename (Subtype.val : p.vars → α) q := by
        rw [MvPolynomial.killCompl_rename_app]
    _ = p := hq

/-- Realizing `termOfMvPoly p` in any compatible commutative ring agrees with `MvPolynomial.aeval`.
-/
theorem realize_termOfMvPoly {α R : Type*} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (p : MvPolynomial α ℤ) (v : α → R) :
    (termOfMvPoly p).realize v = MvPolynomial.aeval v p := by
  rw [termOfMvPoly_def, Term.realize_relabel, FirstOrder.Ring.realize_termOfFreeCommRing,
    lift_freeCommRingEquiv_symm, ← MvPolynomial.aeval_rename]
  congr 1
  exact rename_killCompl_vars p

/-- `mvPolyOfTerm` is a left inverse to `termOfMvPoly`. -/
@[simp, grind =] theorem mvPolyOfTerm_termOfMvPoly {α : Type*} (p : MvPolynomial α ℤ) :
    mvPolyOfTerm (termOfMvPoly p) = p := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (MvPolynomial α ℤ)
  have h := (aeval_mvPolyOfTerm (MvPolynomial.X : α → MvPolynomial α ℤ)
    (termOfMvPoly p)).trans (realize_termOfMvPoly p MvPolynomial.X)
  have hid : ∀ q : MvPolynomial α ℤ, MvPolynomial.aeval MvPolynomial.X q = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X q₁ a h₁ => simp [h₁]
  exact (hid (mvPolyOfTerm (termOfMvPoly p))).symm.trans (h.trans (hid p))

/-- Every variable occurring in `termOfMvPoly p` belongs to `p.vars`. -/
theorem varFinset_termOfMvPoly_subset {α : Type*} [DecidableEq α] (p : MvPolynomial α ℤ) :
    ((termOfMvPoly p).varFinset : Set α) ⊆ (p.vars : Set α) := by
  rw [termOfMvPoly_def, varFinset_relabel, Finset.coe_image]
  rintro _ ⟨⟨x, hx⟩, _, rfl⟩
  exact hx

end PolynomialTranslation

/-! ### 2. `commRingLogic`, Ideal Membership, Finitariness, and Algebraizability -/

section CommRingLogic

private lemma realize_eq_aeval_on_bundled {A : Bundled.{w} Language.ring.Structure}
    (inst : CommRing A) (hstr : (@FirstOrder.Ring.compatibleRingOfRing A
      inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = A.str)
    (v : ℕ → A) (t : Language.ring.Term ℕ) :
    @Term.realize Language.ring A A.str ℕ v t =
      MvPolynomial.aeval v (mvPolyOfTerm t) := by
  let hcomp : FirstOrder.Ring.CompatibleRing A :=
    @FirstOrder.Ring.compatibleRingOfRing A inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero
  have hr := (@aeval_mvPolyOfTerm ℕ A inst hcomp v t).symm
  have hcongr : @Term.realize Language.ring A A.str ℕ v t =
      @Term.realize Language.ring A hcomp.toStructure ℕ v t :=
    congrArg (fun s ↦ @Term.realize Language.ring A s ℕ v t) hstr.symm
  exact hcongr.trans hr

/-- Equational consequence over `commRingClass.{w}` is equivalent to ideal membership in
`MvPolynomial ℕ ℤ`. -/
theorem eqConseq_commRingClass_iff_mem_ideal
    {Θ : Set (Language.ring.Term ℕ × Language.ring.Term ℕ)}
    {e : Language.ring.Term ℕ × Language.ring.Term ℕ} :
    EqConseq commRingClass.{w} Θ e ↔
      mvPolyOfTerm e.1 - mvPolyOfTerm e.2 ∈
        Ideal.span ((fun p : Language.ring.Term ℕ × Language.ring.Term ℕ ↦
          mvPolyOfTerm p.1 - mvPolyOfTerm p.2) '' Θ) := by
  let I : Ideal (MvPolynomial ℕ ℤ) :=
    Ideal.span ((fun p : Language.ring.Term ℕ × Language.ring.Term ℕ ↦
      mvPolyOfTerm p.1 - mvPolyOfTerm p.2) '' Θ)
  constructor
  · intro hEq
    let Q := ULift.{w} ((MvPolynomial ℕ ℤ) ⧸ I)
    let _ := FirstOrder.Ring.compatibleRingOfRing Q
    let QB : Bundled.{w} Language.ring.Structure :=
      Bundled.of (c := Language.ring.Structure) Q
    have hQB : QB ∈ commRingClass.{w} :=
      mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing Q), rfl⟩
    let mkQ : MvPolynomial ℕ ℤ →+* Q :=
      ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk I)
    let v₀ : ℕ → Q := fun n ↦ mkQ (MvPolynomial.X n)
    have haeval : ∀ q : MvPolynomial ℕ ℤ, MvPolynomial.aeval v₀ q = mkQ q := by
      intro q
      change (MvPolynomial.aeval (R := ℤ) v₀).toRingHom q = mkQ q
      have hhom : (MvPolynomial.aeval (R := ℤ) v₀).toRingHom = mkQ := by
        apply MvPolynomial.ringHom_ext
        · intro n
          simp [eq_intCast]
        · intro n
          simp [v₀]
      rw [hhom]
    have hv₀ : ∀ p ∈ Θ, (p.1.realize v₀ : Q) = p.2.realize v₀ := by
      intro p hp
      rw [← aeval_mvPolyOfTerm, ← aeval_mvPolyOfTerm, haeval, haeval]
      apply congrArg (ULift.up : (MvPolynomial ℕ ℤ ⧸ I) → Q)
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact Ideal.subset_span ⟨p, hp, rfl⟩
    have heq := hEq QB hQB v₀ hv₀
    change e.1.realize v₀ = e.2.realize v₀ at heq
    rw [← aeval_mvPolyOfTerm, ← aeval_mvPolyOfTerm, haeval, haeval] at heq
    have heq' := ULift.up.inj heq
    rwa [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  · intro hmem A hA v hv
    rcases mem_commRingClass_iff.mp hA with ⟨inst, hstr⟩
    let φ : MvPolynomial ℕ ℤ →+* A := (MvPolynomial.aeval (R := ℤ) v).toRingHom
    have hker : I ≤ RingHom.ker φ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      change MvPolynomial.aeval v (mvPolyOfTerm p.1 - mvPolyOfTerm p.2) = 0
      rw [map_sub, ← realize_eq_aeval_on_bundled inst hstr v p.1,
        ← realize_eq_aeval_on_bundled inst hstr v p.2, hv p hp, sub_self]
    have hsub0 : MvPolynomial.aeval v (mvPolyOfTerm e.1 - mvPolyOfTerm e.2) = 0 := hker hmem
    rw [map_sub, ← realize_eq_aeval_on_bundled inst hstr v e.1,
      ← realize_eq_aeval_on_bundled inst hstr v e.2, sub_eq_zero] at hsub0
    exact hsub0

/-- Equational consequence over `commRingClass` is invariant across universes `w₁` and `w₂`. -/
theorem eqConseq_commRingClass_iff
    {Θ : Set (Language.ring.Term ℕ × Language.ring.Term ℕ)}
    {e : Language.ring.Term ℕ × Language.ring.Term ℕ} :
    EqConseq commRingClass.{w₁} Θ e ↔ EqConseq commRingClass.{w₂} Θ e :=
  (eqConseq_commRingClass_iff_mem_ideal.{w₁}).trans
    (eqConseq_commRingClass_iff_mem_ideal.{w₂}).symm

/-- The equational sentential logic `commRingLogic` ($S_{\mathrm{CR}}$) of commutative rings,
defined by `Γ ⊢ φ ↔ {γ ≈ 0 | γ ∈ Γ} ⊨_{commRingClass} φ ≈ 0`. -/
def commRingLogic : SententialLogic Language.ring :=
  SententialLogic.mkOfEntails
    (fun Γ φ ↦ EqConseq commRingClass.{0} ((fun γ ↦ (γ, 0)) '' Γ) (φ, 0))
    (fun h ↦ EqConseq.id ⟨_, h, rfl⟩)
    (fun h hsub ↦ h.mono (Set.image_mono hsub))
    (fun h hΓ ↦ h.cut fun p ⟨γ, hγ, hp⟩ ↦ hp ▸ hΓ γ hγ)
    (fun σ h ↦ by
      have hs := h.subst σ
      simpa only [Set.image_image, ring_term_subst_zero] using hs)

/-- Definitional equality for `commRingLogic`. -/
theorem commRingLogic_def :
    commRingLogic = SententialLogic.mkOfEntails
      (fun Γ φ ↦ EqConseq commRingClass.{0} ((fun γ ↦ (γ, 0)) '' Γ) (φ, 0))
      (fun h ↦ EqConseq.id ⟨_, h, rfl⟩)
      (fun h hsub ↦ h.mono (Set.image_mono hsub))
      (fun h hΓ ↦ h.cut fun p ⟨γ, hγ, hp⟩ ↦ hp ▸ hΓ γ hγ)
      (fun σ h ↦ by
        have hs := h.subst σ
        simpa only [Set.image_image, ring_term_subst_zero] using hs) := rfl

@[simp, grind =] theorem commRingLogic_entails_iff {Γ : Set (Language.ring.Term ℕ)}
    {φ : Language.ring.Term ℕ} :
    commRingLogic.entails Γ φ ↔ EqConseq commRingClass.{0} ((fun γ ↦ (γ, 0)) '' Γ) (φ, 0) :=
  Iff.rfl

/-- Entailment in `commRingLogic` agrees with equational consequence over `commRingClass.{w}` in
any universe `w`. -/
theorem commRingLogic_entails_iff_eqConseq {Γ : Set (Language.ring.Term ℕ)}
    {φ : Language.ring.Term ℕ} :
    commRingLogic.entails Γ φ ↔ EqConseq commRingClass.{w} ((fun γ ↦ (γ, 0)) '' Γ) (φ, 0) :=
  commRingLogic_entails_iff.trans eqConseq_commRingClass_iff.{0, w}

/-- Syntactic entailment `commRingLogic.entails Γ φ` holds if and only if `mvPolyOfTerm φ` lies in
the ideal of `MvPolynomial ℕ ℤ` generated by `mvPolyOfTerm '' Γ`. -/
theorem commRingLogic_entails_iff_mem_ideal {Γ : Set (Language.ring.Term ℕ)}
    {φ : Language.ring.Term ℕ} :
    commRingLogic.entails Γ φ ↔ mvPolyOfTerm φ ∈ Ideal.span (mvPolyOfTerm '' Γ) := by
  rw [commRingLogic_entails_iff, eqConseq_commRingClass_iff_mem_ideal]
  simp only [mvPolyOfTerm_zero, sub_zero, Set.image_image]

/-- `commRingLogic` is a finitary sentential logic. -/
theorem isFinitary_commRingLogic : commRingLogic.IsFinitary := by
  classical
  intro Γ φ h
  rw [commRingLogic_entails_iff_mem_ideal] at h
  rcases (Submodule.mem_span_iff_exists_finset_subset
    (R := MvPolynomial ℕ ℤ) (s := mvPolyOfTerm '' Γ) (x := mvPolyOfTerm φ)).mp h with
    ⟨c, s, hs_sub, _, hc_sum⟩
  have hpre : ∀ p ∈ s, ∃ γ ∈ Γ, mvPolyOfTerm γ = p := fun p hp ↦ hs_sub hp
  choose g hg_mem hg_eq using fun p : s ↦ hpre p.val p.property
  let Δ : Finset (Language.ring.Term ℕ) := s.attach.image g
  refine ⟨Δ, ?_, ?_⟩
  · intro γ hγ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hγ) with ⟨p, _, rfl⟩
    exact hg_mem p
  · rw [commRingLogic_entails_iff_mem_ideal]
    have hsub_span : (s : Set (MvPolynomial ℕ ℤ)) ⊆ mvPolyOfTerm '' (Δ : Set _) := by
      intro p hp
      refine ⟨g ⟨p, hp⟩, ?_, hg_eq ⟨p, hp⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
    refine Ideal.span_mono hsub_span ?_
    rw [← hc_sum]
    refine sum_mem fun p hp ↦ ?_
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hp)

/-- `(τ(x) = {(x, 0)}, Δ(x, y) = {x + -y})` is an algebraizing pair for `commRingLogic` over
`commRingClass.{w}` in every universe `w`. -/
theorem hasAlgebraizingPair_commRingLogic :
    HasAlgebraizingPair commRingLogic commRingClass.{w}
      {((Term.var 0 : Language.ring.Term (Fin 1)), 0)}
      {(Term.var 0 + -Term.var 1 : Language.ring.Term (Fin 2))} := by
  let τ : Set (Language.ring.Term (Fin 1) × Language.ring.Term (Fin 1)) :=
    {((Term.var 0 : Language.ring.Term (Fin 1)), 0)}
  let Δ : Set (Language.ring.Term (Fin 2)) :=
    {(Term.var 0 + -Term.var 1 : Language.ring.Term (Fin 2))}
  have hτ_single : ∀ ψ : Language.ring.Term ℕ, applyEqTrans τ ψ = {(ψ, 0)} := by
    intro ψ
    rw [applyEqTrans_singleton]
    congr 1
    exact Prod.ext rfl (ring_term_subst_zero _)
  have hτ_set : ∀ Γ : Set (Language.ring.Term ℕ),
      applyEqTransSet τ Γ = (fun γ ↦ (γ, 0)) '' Γ := by
    intro Γ
    ext p
    simp only [mem_applyEqTransSet_iff, hτ_single, Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun ⟨γ, hγ, hp⟩ ↦ ⟨γ, hγ, hp.symm⟩, fun ⟨γ, hγ, hp⟩ ↦ ⟨γ, hγ, hp.symm⟩⟩
  have hΔ_single : ∀ α β : Language.ring.Term ℕ, applyFormTrans Δ α β = {α + -β} := by
    intro α β
    rw [applyFormTrans_singleton]
    congr 1
    rw [ring_term_subst_add, ring_term_subst_neg]
    rfl
  refine HasAlgebraizingPair.of_alg1_alg4 ?_ ?_
  · intro Γ φ
    rw [hτ_set, hτ_single, eqConseqSet_singleton_right]
    exact commRingLogic_entails_iff_eqConseq.{w}
  · intro e
    rw [hΔ_single, applyEqTransSet_singleton, hτ_single, eqInterderivable_iff,
      eqConseqSet_singleton_right, eqConseqSet_singleton_right]
    constructor
    · intro A hA v hv
      rcases mem_commRingClass_iff.mp hA with ⟨inst, hstr⟩
      have hev := hv e (Set.mem_singleton _)
      dsimp only
      rw [realize_eq_aeval_on_bundled inst hstr, realize_eq_aeval_on_bundled inst hstr,
        mvPolyOfTerm_add, mvPolyOfTerm_neg, mvPolyOfTerm_zero, map_add, map_neg, map_zero,
        add_neg_eq_zero]
      rw [← realize_eq_aeval_on_bundled inst hstr, ← realize_eq_aeval_on_bundled inst hstr]
      exact hev
    · intro A hA v hv
      rcases mem_commRingClass_iff.mp hA with ⟨inst, hstr⟩
      have hev := hv (e.1 + -e.2, 0) (Set.mem_singleton _)
      dsimp only at hev
      rw [realize_eq_aeval_on_bundled inst hstr, realize_eq_aeval_on_bundled inst hstr,
        mvPolyOfTerm_add, mvPolyOfTerm_neg, mvPolyOfTerm_zero, map_add, map_neg, map_zero,
        add_neg_eq_zero] at hev
      rw [realize_eq_aeval_on_bundled inst hstr, realize_eq_aeval_on_bundled inst hstr]
      exact hev

/-- `commRingLogic` is finitely algebraizable with respect to `commRingClass.{w}`. -/
theorem isFinitelyAlgebraizableWrt_commRingLogic :
    IsFinitelyAlgebraizableWrt commRingLogic commRingClass.{w} :=
  ⟨_, _, Set.finite_singleton _, Set.finite_singleton _, hasAlgebraizingPair_commRingLogic⟩

/-- `commRingLogic` is finitely algebraizable in every universe `w`. -/
theorem isFinitelyAlgebraizable_commRingLogic :
    IsFinitelyAlgebraizable.{0, 0, w} commRingLogic :=
  ⟨commRingClass.{w}, isFinitelyAlgebraizableWrt_commRingLogic⟩

/-- `commRingClass.{w}` is the equivalent algebraic semantics of `commRingLogic`. -/
theorem isEquivAlgSemantics_commRingLogic :
    IsEquivAlgSemantics commRingLogic commRingClass.{w} :=
  isEquationalVariety_commRingClass.isEquivAlgSemantics_of_hasAlgebraizingPair
    hasAlgebraizingPair_commRingLogic

end CommRingLogic

/-! ### 3. Finitary Craig Interpolation for `commRingLogic` -/

section CraigInterpolation

private lemma mvPoly_coeff_mul_C {R σ : Type*} [CommSemiring R] (m : σ →₀ ℕ)
    (p : MvPolynomial σ R) (a : R) :
    (p * MvPolynomial.C a).coeff m = p.coeff m * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private noncomputable def splitMvPoly (X₁ : Set ℕ)
    (e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ) :
    MvPolynomial ℕ ℤ ≃ₐ[ℤ]
      MvPolynomial {n : ℕ // n ∉ X₁} (MvPolynomial {n : ℕ // n ∈ X₁} ℤ) :=
  (MvPolynomial.renameEquiv ℤ e.symm).trans (MvPolynomial.sumAlgEquiv ℤ _ _)

private lemma splitMvPoly_C {X₁ : Set ℕ} (e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ)
    (c : ℤ) : splitMvPoly X₁ e (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  dsimp only [splitMvPoly, AlgEquiv.trans_apply]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.sumAlgEquiv_C_inl]

private lemma splitMvPoly_X_inl {X₁ : Set ℕ} (e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ)
    (he_inl : ∀ x : {n : ℕ // n ∉ X₁}, e (.inl x) = x.val) (n : ℕ) (hn : n ∉ X₁) :
    splitMvPoly X₁ e (MvPolynomial.X n) = MvPolynomial.X ⟨n, hn⟩ := by
  have hsym : e.symm n = Sum.inl ⟨n, hn⟩ := e.symm_apply_eq.mpr (he_inl ⟨n, hn⟩).symm
  dsimp only [splitMvPoly, AlgEquiv.trans_apply]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsym, MvPolynomial.sumAlgEquiv_X_inl]

private lemma splitMvPoly_X_inr {X₁ : Set ℕ} (e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ)
    (he_inr : ∀ x : {n : ℕ // n ∈ X₁}, e (.inr x) = x.val) (n : ℕ) (hn : n ∈ X₁) :
    splitMvPoly X₁ e (MvPolynomial.X n) = MvPolynomial.C (MvPolynomial.X ⟨n, hn⟩) := by
  have hsym : e.symm n = Sum.inr ⟨n, hn⟩ := e.symm_apply_eq.mpr (he_inr ⟨n, hn⟩).symm
  dsimp only [splitMvPoly, AlgEquiv.trans_apply]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsym, MvPolynomial.sumAlgEquiv_X_inr]

private lemma splitMvPoly_symm_C {X₁ : Set ℕ} (e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ)
    (he_inr : ∀ x : {n : ℕ // n ∈ X₁}, e (.inr x) = x.val)
    (q : MvPolynomial {n : ℕ // n ∈ X₁} ℤ) :
    (splitMvPoly X₁ e).symm (MvPolynomial.C q) = MvPolynomial.rename Subtype.val q := by
  refine (splitMvPoly X₁ e).symm_apply_eq.mpr ?_
  have hren : MvPolynomial.rename Subtype.val q =
      (MvPolynomial.renameEquiv ℤ e) (MvPolynomial.rename Sum.inr q) := by
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    exact congrArg (fun f ↦ MvPolynomial.rename f q) (funext fun x ↦ (he_inr x).symm)
  have hc := AlgHom.congr_fun
    (MvPolynomial.sumAlgEquiv_comp_rename_inr ℤ {n : ℕ // n ∉ X₁} {n : ℕ // n ∈ X₁}) q
  have hc' : (MvPolynomial.sumAlgEquiv ℤ {n : ℕ // n ∉ X₁} {n : ℕ // n ∈ X₁})
      (MvPolynomial.rename Sum.inr q) = MvPolynomial.C q := by
    simpa [MvPolynomial.algebraMap_eq] using hc
  dsimp only [splitMvPoly, AlgEquiv.trans_apply]
  rw [hren, MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_rename, e.symm_comp_self, MvPolynomial.rename_id_apply, hc']

private lemma vars_rename_coeff_split_aux {X₁ X₂ : Set ℕ}
    (Φ : MvPolynomial ℕ ℤ ≃ₐ[ℤ]
      MvPolynomial {n : ℕ // n ∉ X₁} (MvPolynomial {n : ℕ // n ∈ X₁} ℤ))
    (hC : ∀ c : ℤ, Φ (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c))
    (hX_inl : ∀ (n : ℕ) (hn : n ∉ X₁), Φ (MvPolynomial.X n) = MvPolynomial.X ⟨n, hn⟩)
    (hX_inr : ∀ (n : ℕ) (hn : n ∈ X₁),
      Φ (MvPolynomial.X n) = MvPolynomial.C (MvPolynomial.X ⟨n, hn⟩))
    (q : MvPolynomial X₂ ℤ) (m : {n : ℕ // n ∉ X₁} →₀ ℕ) :
    ((MvPolynomial.rename (Subtype.val : {n : ℕ // n ∈ X₁} → ℕ)
      ((Φ (MvPolynomial.rename Subtype.val q)).coeff m)).vars : Set ℕ) ⊆
      X₁ ∩ X₂ := by
  classical
  induction q using MvPolynomial.induction_on generalizing m with
  | C c =>
    rw [MvPolynomial.rename_C, hC, MvPolynomial.coeff_C]
    split_ifs
    · have hrenC : MvPolynomial.rename (Subtype.val : {n : ℕ // n ∈ X₁} → ℕ)
          (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ _
      rw [hrenC, MvPolynomial.vars_C]
      simp
    · simp
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    have hcoeff : ∀ p₁ p₂ : MvPolynomial {n : ℕ // n ∉ X₁} (MvPolynomial {n : ℕ // n ∈ X₁} ℤ),
        (p₁ + p₂).coeff m = p₁.coeff m + p₂.coeff m :=
      fun p₁ p₂ ↦ map_add (MvPolynomial.coeffAddMonoidHom m) p₁ p₂
    rw [hcoeff, map_add]
    refine (Finset.coe_subset.mpr (MvPolynomial.vars_add_subset _ _)).trans ?_
    rw [Finset.coe_union]
    exact Set.union_subset (ih₁ m) (ih₂ m)
  | mul_X q₁ a ih =>
    rw [map_mul, MvPolynomial.rename_X, map_mul]
    by_cases ha : a.val ∈ X₁
    · rw [hX_inr a.val ha, mvPoly_coeff_mul_C, map_mul, MvPolynomial.rename_X]
      refine (Finset.coe_subset.mpr (MvPolynomial.vars_mul _ _)).trans ?_
      rw [Finset.coe_union]
      refine Set.union_subset (ih m) ?_
      simp [MvPolynomial.vars_X, ha, a.property]
    · rw [hX_inl a.val ha, MvPolynomial.coeff_mul_X']
      split_ifs with hm
      · exact ih _
      · simp

private lemma vars_rename_coeff_splitMvPoly {X₁ X₂ : Set ℕ}
    (e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ)
    (he_inl : ∀ x : {n : ℕ // n ∉ X₁}, e (.inl x) = x.val)
    (he_inr : ∀ x : {n : ℕ // n ∈ X₁}, e (.inr x) = x.val)
    (q : MvPolynomial X₂ ℤ) (m : {n : ℕ // n ∉ X₁} →₀ ℕ) :
    ((MvPolynomial.rename (Subtype.val : {n : ℕ // n ∈ X₁} → ℕ)
      ((splitMvPoly X₁ e (MvPolynomial.rename Subtype.val q)).coeff m)).vars : Set ℕ) ⊆
      X₁ ∩ X₂ :=
  vars_rename_coeff_split_aux (splitMvPoly X₁ e) (splitMvPoly_C e)
    (splitMvPoly_X_inl e he_inl) (splitMvPoly_X_inr e he_inr) q m

/-- **Finitary Craig interpolation** (without side premises) holds for `commRingLogic`:
if `Γ ⊆ Fm(X₁)` and `φ ∈ Fm(X₂)` with `commRingLogic.entails Γ φ`, then there exists a finite
interpolant `P ⊆ Fm(X₁ ∩ X₂)` with `commRingLogic.EntailsSet Γ P` and
`commRingLogic.entails P φ`. -/
theorem commRingLogic_craig_property {X₁ X₂ : Set ℕ} {Γ : Set (Language.ring.Term ℕ)}
    {φ : Language.ring.Term ℕ} (hΓ : ∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁)
    (hφ : (φ.varFinset : Set ℕ) ⊆ X₂) (hent : commRingLogic.entails Γ φ) :
    ∃ P : Set (Language.ring.Term ℕ), P.Finite ∧
      (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
      commRingLogic.EntailsSet Γ P ∧ commRingLogic.entails P φ := by
  classical
  rw [commRingLogic_entails_iff_mem_ideal] at hent
  rcases (Submodule.mem_span_iff_exists_finset_subset
    (R := MvPolynomial ℕ ℤ) (s := mvPolyOfTerm '' Γ) (x := mvPolyOfTerm φ)).mp hent with
    ⟨c, s, hs_sub, _, hc_sum⟩
  let e : {n : ℕ // n ∉ X₁} ⊕ {n : ℕ // n ∈ X₁} ≃ ℕ :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ X₁))
  have he_inl : ∀ x : {n : ℕ // n ∉ X₁}, e (.inl x) = x.val := fun _ ↦ rfl
  have he_inr : ∀ x : {n : ℕ // n ∈ X₁}, e (.inr x) = x.val := fun _ ↦ rfl
  let Φ := splitMvPoly X₁ e
  have hΦ_of_mem : ∀ p ∈ s, ∃ g : MvPolynomial {n : ℕ // n ∈ X₁} ℤ,
      Φ p = MvPolynomial.C g ∧ MvPolynomial.rename Subtype.val g = p := by
    intro p hp
    rcases hs_sub hp with ⟨γ, hγ, rfl⟩
    have hvars : ((mvPolyOfTerm γ).vars : Set ℕ) ⊆ X₁ :=
      (vars_mvPolyOfTerm_subset γ).trans (hΓ γ hγ)
    obtain ⟨g, hg⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range
      (mvPolyOfTerm γ) Subtype.val Subtype.val_injective (by simpa using hvars)
    refine ⟨g, ?_, hg⟩
    exact Φ.eq_symm_apply.mp ((splitMvPoly_symm_C e he_inr g).trans hg).symm
  choose g hg_Φ hg_ren using fun p : s ↦ hΦ_of_mem p.val p.property
  have hφ_vars : ((mvPolyOfTerm φ).vars : Set ℕ) ⊆ X₂ :=
    (vars_mvPolyOfTerm_subset φ).trans hφ
  obtain ⟨qφ, hqφ⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range
    (mvPolyOfTerm φ) Subtype.val Subtype.val_injective (by simpa using hφ_vars)
  let M : Finset ({n : ℕ // n ∉ X₁} →₀ ℕ) := (Φ (mvPolyOfTerm φ)).support
  let b : ({n : ℕ // n ∉ X₁} →₀ ℕ) → MvPolynomial ℕ ℤ :=
    fun m ↦ MvPolynomial.rename Subtype.val ((Φ (mvPolyOfTerm φ)).coeff m)
  let Pfin : Finset (Language.ring.Term ℕ) := M.image fun m ↦ termOfMvPoly (b m)
  refine ⟨(Pfin : Set (Language.ring.Term ℕ)), Pfin.finite_toSet, ?_, ?_, ?_⟩
  · intro π hπ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hπ) with ⟨m, _, rfl⟩
    refine (varFinset_termOfMvPoly_subset (b m)).trans ?_
    dsimp only [b]
    rw [← hqφ]
    exact vars_rename_coeff_splitMvPoly e he_inl he_inr qφ m
  · intro π hπ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hπ) with ⟨m, _, rfl⟩
    rw [commRingLogic_entails_iff_mem_ideal, mvPolyOfTerm_termOfMvPoly]
    have hΦ_sum : Φ (mvPolyOfTerm φ) = ∑ p ∈ s.attach, Φ (c p.val) * MvPolynomial.C (g p) := by
      have hc' : mvPolyOfTerm φ = ∑ p ∈ s.attach, c p.val * p.val := by
        rw [← hc_sum]
        exact (Finset.sum_attach s fun p ↦ c p * p).symm
      conv_lhs => rw [hc', map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, hg_Φ p]
    have hcoeff : (Φ (mvPolyOfTerm φ)).coeff m =
        ∑ p ∈ s.attach, (Φ (c p.val)).coeff m * g p := by
      rw [hΦ_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact mvPoly_coeff_mul_C m (Φ (c p.val)) (g p)
    change MvPolynomial.rename Subtype.val ((Φ (mvPolyOfTerm φ)).coeff m) ∈
      Ideal.span (mvPolyOfTerm '' Γ)
    rw [hcoeff, map_sum]
    refine sum_mem fun p _ ↦ ?_
    rw [map_mul, hg_ren p]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hs_sub p.property))
  · rw [commRingLogic_entails_iff_mem_ideal]
    have hsum_eq : Φ (mvPolyOfTerm φ) =
        ∑ m ∈ M, MvPolynomial.C ((Φ (mvPolyOfTerm φ)).coeff m) * MvPolynomial.monomial m 1 := by
      conv_lhs => rw [(Φ (mvPolyOfTerm φ)).as_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have hφ_eq : mvPolyOfTerm φ =
        ∑ m ∈ M, b m * Φ.symm (MvPolynomial.monomial m 1) := by
      have h0 := congrArg Φ.symm hsum_eq
      rw [AlgEquiv.symm_apply_apply, map_sum] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, splitMvPoly_symm_C e he_inr]
    rw [hφ_eq]
    refine sum_mem fun m hm ↦ ?_
    rw [mul_comm]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    exact ⟨termOfMvPoly (b m), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm),
      mvPolyOfTerm_termOfMvPoly (b m)⟩

end CraigInterpolation

/-! ### 4. Amalgamation Failure in `commRingClass` and Maehara Failure in `commRingLogic` -/

section Counterexamples

private def ringEmbeddingOfRingHom {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [FirstOrder.Ring.CompatibleRing R] [FirstOrder.Ring.CompatibleRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    R ↪[Language.ring] S where
  toFun := f
  inj' := hf
  map_fun' {_} fn x := by cases fn <;> simp
  map_rel' {_} r := Empty.elim r

private lemma bundled_funMap_eq {D : Bundled.{w} Language.ring.Structure}
    (instD : CommRing D) (hstrD : (@FirstOrder.Ring.compatibleRingOfRing D
      instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).toStructure = D.str)
    {n : ℕ} (fn : Language.ring.Functions n) (x : Fin n → D) :
    @Structure.funMap Language.ring D D.str n fn x =
      @Structure.funMap Language.ring D
        (@FirstOrder.Ring.compatibleRingOfRing D
          instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).toStructure n fn x :=
  congrArg (fun s ↦ @Structure.funMap Language.ring D s n fn x) hstrD.symm

private def ringHomOfBundledHom {R : Type*} [NonAssocRing R] [FirstOrder.Ring.CompatibleRing R]
    {D : Bundled.{w} Language.ring.Structure} (instD : CommRing D)
    (hstrD : (@FirstOrder.Ring.compatibleRingOfRing D
      instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).toStructure = D.str)
    (g : R →[Language.ring] D) : R →+* D where
  toFun := g
  map_one' := by
    let _ : CommRing D := instD
    have h1R : (1 : R) = Structure.funMap FirstOrder.Ring.oneFunc ![] :=
      (FirstOrder.Ring.CompatibleRing.funMap_one ![]).symm
    have hmap := g.map_fun FirstOrder.Ring.oneFunc ![]
    have heq := bundled_funMap_eq instD hstrD FirstOrder.Ring.oneFunc (g ∘ ![])
    have hcomp := (@FirstOrder.Ring.compatibleRingOfRing D
      instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).funMap_one (g ∘ ![])
    exact (congrArg g h1R).trans (hmap.trans (heq.trans hcomp))
  map_mul' a b := by
    let _ : CommRing D := instD
    have hmulR : (a * b : R) = Structure.funMap FirstOrder.Ring.mulFunc ![a, b] :=
      (FirstOrder.Ring.CompatibleRing.funMap_mul ![a, b]).symm
    have hmap := g.map_fun FirstOrder.Ring.mulFunc ![a, b]
    have heq := bundled_funMap_eq instD hstrD FirstOrder.Ring.mulFunc (g ∘ ![a, b])
    have hcomp := (@FirstOrder.Ring.compatibleRingOfRing D
      instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).funMap_mul (g ∘ ![a, b])
    exact (congrArg g hmulR).trans (hmap.trans (heq.trans hcomp))
  map_zero' := by
    let _ : CommRing D := instD
    have h0R : (0 : R) = Structure.funMap FirstOrder.Ring.zeroFunc ![] :=
      (FirstOrder.Ring.CompatibleRing.funMap_zero ![]).symm
    have hmap := g.map_fun FirstOrder.Ring.zeroFunc ![]
    have heq := bundled_funMap_eq instD hstrD FirstOrder.Ring.zeroFunc (g ∘ ![])
    have hcomp := (@FirstOrder.Ring.compatibleRingOfRing D
      instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).funMap_zero (g ∘ ![])
    exact (congrArg g h0R).trans (hmap.trans (heq.trans hcomp))
  map_add' a b := by
    let _ : CommRing D := instD
    have haddR : (a + b : R) = Structure.funMap FirstOrder.Ring.addFunc ![a, b] :=
      (FirstOrder.Ring.CompatibleRing.funMap_add ![a, b]).symm
    have hmap := g.map_fun FirstOrder.Ring.addFunc ![a, b]
    have heq := bundled_funMap_eq instD hstrD FirstOrder.Ring.addFunc (g ∘ ![a, b])
    have hcomp := (@FirstOrder.Ring.compatibleRingOfRing D
      instD.toAdd instD.toMul instD.toNeg instD.toOne instD.toZero).funMap_add (g ∘ ![a, b])
    exact (congrArg g haddR).trans (hmap.trans (heq.trans hcomp))

/-- **Failure of the amalgamation property** (`AP`) in `commRingClass.{w}`: the diagram
`ℤ[x] ↪ ℤ[x, x⁻¹]` and `ℤ[x] ↪ ℤ[x, y]/(xy)` (lifted to universe `w`) admits no amalgam in
`commRingClass.{w}`. -/
theorem commRingClass_not_amalgamation : ¬ Amalgamation commRingClass.{w} := by
  let R₀ := ULift.{w} ℤ
  let A₀ := Polynomial R₀
  let A₁ := LaurentPolynomial R₀
  let I : Ideal (MvPolynomial Bool R₀) :=
    Ideal.span {MvPolynomial.X false * MvPolynomial.X true}
  let A₂ := MvPolynomial Bool R₀ ⧸ I
  let _ := FirstOrder.Ring.compatibleRingOfRing A₀
  let _ := FirstOrder.Ring.compatibleRingOfRing A₁
  let _ := FirstOrder.Ring.compatibleRingOfRing A₂
  let B₀ : Bundled.{w} Language.ring.Structure := Bundled.of (c := Language.ring.Structure) A₀
  let B₁ : Bundled.{w} Language.ring.Structure := Bundled.of (c := Language.ring.Structure) A₁
  let B₂ : Bundled.{w} Language.ring.Structure := Bundled.of (c := Language.ring.Structure) A₂
  have hB₀ : B₀ ∈ commRingClass.{w} :=
    mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing A₀), rfl⟩
  have hB₁ : B₁ ∈ commRingClass.{w} :=
    mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing A₁), rfl⟩
  have hB₂ : B₂ ∈ commRingClass.{w} :=
    mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing A₂), rfl⟩
  let f₁Hom : A₀ →+* A₁ := Polynomial.toLaurent
  have hf₁Inj : Function.Injective f₁Hom := Polynomial.toLaurent_injective
  let f₂Hom : A₀ →+* A₂ :=
    (Ideal.Quotient.mk I).comp (Polynomial.toMvPolynomial false).toRingHom
  have hf₂Inj : Function.Injective f₂Hom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hmem : p.toMvPolynomial false ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hp
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    let ev : MvPolynomial Bool R₀ →ₐ[R₀] A₀ :=
      MvPolynomial.aeval fun b ↦ if b then 0 else Polynomial.X
    have hev := congrArg ev hq
    have hlhs : ev (p.toMvPolynomial false) = p := by
      simp only [ev, MvPolynomial.aeval_toMvPolynomial, Bool.false_eq_true, ↓reduceIte]
      exact Polynomial.aeval_X_left_apply p
    have hrhs : ev ((MvPolynomial.X false * MvPolynomial.X true) * q) = 0 := by
      simp [ev]
    rw [hlhs, hrhs] at hev
    exact hev
  let f₁ : B₀ ↪[Language.ring] B₁ := ringEmbeddingOfRingHom f₁Hom hf₁Inj
  let f₂ : B₀ ↪[Language.ring] B₂ := ringEmbeddingOfRingHom f₂Hom hf₂Inj
  intro hAP
  rcases hAP B₀ B₁ B₂ f₁ f₂ hB₀ hB₁ hB₂ with ⟨D, g₁, g₂, hD, hcomm⟩
  rcases mem_commRingClass_iff.mp hD with ⟨instD, hstrD⟩
  let _ : CommRing D := instD
  let g₁Hom : A₁ →+* D := ringHomOfBundledHom instD hstrD g₁.toHom
  let g₂Hom : A₂ →+* D := ringHomOfBundledHom instD hstrD g₂.toHom
  let x : A₀ := Polynomial.X
  let yBar : A₂ := Ideal.Quotient.mk I (MvPolynomial.X true)
  have hx_mul_y : f₂Hom x * yBar = 0 := by
    change Ideal.Quotient.mk I (x.toMvPolynomial false) *
      Ideal.Quotient.mk I (MvPolynomial.X true) = 0
    rw [← map_mul, Polynomial.toMvPolynomial_X, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hy_ne_zero : yBar ≠ 0 := by
    intro hy0
    have hmem : MvPolynomial.X true ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hy0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    let w : Bool → R₀ := fun b ↦ if b then 1 else 0
    have hev := congrArg (MvPolynomial.eval w) hq
    simp only [MvPolynomial.eval_X, map_mul] at hev
    have hev' := congrArg ULift.down hev
    change (1 : ℤ) = 0 * 1 * (MvPolynomial.eval w q).down at hev'
    omega
  have hu_mul : g₁Hom (LaurentPolynomial.T (-1)) * g₁Hom (f₁Hom x) = 1 := by
    rw [← map_mul]
    have hT : (LaurentPolynomial.T (-1) : A₁) * f₁Hom x = 1 := by
      dsimp only [x, f₁Hom]
      rw [Polynomial.toLaurent_X, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero]
    rw [hT, map_one]
  have hcomp_x : g₁Hom (f₁Hom x) = g₂Hom (f₂Hom x) := DFunLike.congr_fun hcomm x
  have hg₂y_zero : g₂Hom yBar = 0 := by
    calc
      g₂Hom yBar = 1 * g₂Hom yBar := (one_mul _).symm
      _ = (g₁Hom (LaurentPolynomial.T (-1)) * g₂Hom (f₂Hom x)) * g₂Hom yBar := by
        rw [← hcomp_x, hu_mul]
      _ = g₁Hom (LaurentPolynomial.T (-1)) * (g₂Hom (f₂Hom x) * g₂Hom yBar) := mul_assoc _ _ _
      _ = g₁Hom (LaurentPolynomial.T (-1)) * g₂Hom (f₂Hom x * yBar) := by rw [map_mul]
      _ = 0 := by rw [hx_mul_y, map_zero, mul_zero]
  have hg₂y_eq : g₂ yBar = g₂ (0 : A₂) := by
    change g₂Hom yBar = g₂Hom (0 : A₂)
    rw [hg₂y_zero, map_zero]
  exact hy_ne_zero (g₂.injective hg₂y_eq)

/-- **Direct failure of Maehara interpolation** (with side premises) for `commRingLogic`:
`Γ = {z * x - 1}` over `{x, z}` and `S = {x * y}` over `{x, y}` entail `y`, yet no set `P` in the
shared variable `{x}` satisfies `Γ ⊢ P` and `P ∪ S ⊢ y`. -/
theorem commRingLogic_not_maehara_property :
    ¬ ∀ (X₁ X₂ : Set ℕ) (Γ S : Set (Language.ring.Term ℕ)) (φ : Language.ring.Term ℕ),
      (X₁ ∩ X₂).Nonempty →
      (∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁) →
      (∀ σ ∈ S, (σ.varFinset : Set ℕ) ⊆ X₂) →
      (φ.varFinset : Set ℕ) ⊆ X₂ →
      commRingLogic.entails (Γ ∪ S) φ →
      ∃ P : Set (Language.ring.Term ℕ),
        (∀ π ∈ P, (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂) ∧
        commRingLogic.EntailsSet Γ P ∧ commRingLogic.entails (P ∪ S) φ := by
  intro hM
  let X₁ : Set ℕ := {0, 2}
  let X₂ : Set ℕ := {0, 1}
  let xTerm : Language.ring.Term ℕ := Term.var 0
  let yTerm : Language.ring.Term ℕ := Term.var 1
  let zTerm : Language.ring.Term ℕ := Term.var 2
  let γ₀ : Language.ring.Term ℕ := zTerm * xTerm + -(1 : Language.ring.Term ℕ)
  let σ₀ : Language.ring.Term ℕ := xTerm * yTerm
  let Γ : Set (Language.ring.Term ℕ) := {γ₀}
  let S : Set (Language.ring.Term ℕ) := {σ₀}
  have hne : (X₁ ∩ X₂).Nonempty := ⟨0, by simp [X₁, X₂]⟩
  have hγ_fin : γ₀.varFinset = {2, 0} := by decide
  have hσ_fin : σ₀.varFinset = {0, 1} := by decide
  have hΓ : ∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X₁ := by
    rintro γ rfl n hn
    rw [hγ_fin] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> simp [X₁]
  have hS : ∀ σ ∈ S, (σ.varFinset : Set ℕ) ⊆ X₂ := by
    rintro σ rfl n hn
    rw [hσ_fin] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> simp [X₂]
  have hφ : (yTerm.varFinset : Set ℕ) ⊆ X₂ := by
    simp [yTerm, X₂]
  have hent : commRingLogic.entails (Γ ∪ S) yTerm := by
    rw [commRingLogic_entails_iff_mem_ideal]
    have hγ_mem : MvPolynomial.X 2 * MvPolynomial.X 0 - 1 ∈
        Ideal.span (mvPolyOfTerm '' (Γ ∪ S)) := by
      refine Ideal.subset_span ⟨γ₀, Or.inl (Set.mem_singleton _), ?_⟩
      simp [γ₀, xTerm, zTerm, sub_eq_add_neg]
    have hσ_mem : MvPolynomial.X 0 * MvPolynomial.X 1 ∈
        Ideal.span (mvPolyOfTerm '' (Γ ∪ S)) :=
      Ideal.subset_span ⟨σ₀, Or.inr (Set.mem_singleton _), by simp [σ₀, xTerm, yTerm]⟩
    have hid : mvPolyOfTerm yTerm =
        (-MvPolynomial.X 1) * (MvPolynomial.X 2 * MvPolynomial.X 0 - 1) +
          MvPolynomial.X 2 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      simp only [yTerm, mvPolyOfTerm_var]
      ring
    rw [hid]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hγ_mem) (Ideal.mul_mem_left _ _ hσ_mem)
  rcases hM X₁ X₂ Γ S yTerm hne hΓ hS hφ hent with ⟨P, hPvar, hΓP, hPS⟩
  have hPzero : ∀ π ∈ P, mvPolyOfTerm π = 0 := by
    intro π hπ
    have hmemΓ : mvPolyOfTerm π ∈ Ideal.span (mvPolyOfTerm '' Γ) :=
      commRingLogic_entails_iff_mem_ideal.mp (hΓP π hπ)
    have hΓeq : mvPolyOfTerm '' Γ = {MvPolynomial.X 2 * MvPolynomial.X 0 - 1} := by
      ext p
      simp [Γ, γ₀, xTerm, zTerm, sub_eq_add_neg]
    rw [hΓeq, Ideal.mem_span_singleton] at hmemΓ
    rcases hmemΓ with ⟨f, hf⟩
    let vL : ℕ → LaurentPolynomial ℤ := fun n ↦
      if n = 0 then LaurentPolynomial.T 1 else if n = 2 then LaurentPolynomial.T (-1) else 0
    have hevL := congrArg (MvPolynomial.aeval vL) hf
    have hkill : MvPolynomial.aeval vL
        ((MvPolynomial.X 2 * MvPolynomial.X 0 - 1 : MvPolynomial ℕ ℤ)) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, map_one]
      have hvL2 : vL 2 = LaurentPolynomial.T (-1) := rfl
      have hvL0 : vL 0 = LaurentPolynomial.T 1 := rfl
      rw [hvL2, hvL0, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, sub_self]
    rw [map_mul, hkill, zero_mul] at hevL
    have hvars : ((mvPolyOfTerm π).vars : Set ℕ) ⊆ {0} := by
      refine (vars_mvPolyOfTerm_subset π).trans ((hPvar π hπ).trans ?_)
      intro n hn
      simp only [X₁, X₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with ⟨rfl | rfl, h2⟩ <;> simp at h2 ⊢
    obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range
      (mvPolyOfTerm π) (fun _ : Unit ↦ 0) (fun _ _ _ ↦ rfl) (by simpa using hvars)
    let p₁ : Polynomial ℤ := (MvPolynomial.uniqueAlgEquiv ℤ Unit) q
    have hp₁ : (Polynomial.toMvPolynomial 0) p₁ = mvPolyOfTerm π := by
      rw [Polynomial.toMvPolynomial_eq_rename_comp, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
        Function.comp_apply]
      dsimp only [p₁]
      rw [AlgEquiv.symm_apply_apply, hq]
    have hL_inj : Polynomial.toLaurent p₁ = 0 := by
      have hpaeval : MvPolynomial.aeval vL ((Polynomial.toMvPolynomial 0) p₁) =
          Polynomial.toLaurent p₁ := by
        rw [MvPolynomial.aeval_toMvPolynomial]
        change Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) p₁ = _
        have hhom : (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).toRingHom =
            Polynomial.toLaurent := by
          ext <;> simp
        exact congrArg (fun h ↦ h p₁) hhom
      rwa [hp₁, hevL, eq_comm] at hpaeval
    have hp₁_zero : p₁ = 0 := Polynomial.toLaurent_injective hL_inj
    rw [← hp₁, hp₁_zero, map_zero]
  rw [commRingLogic_entails_iff_mem_ideal] at hPS
  have hspan_sub : Ideal.span (mvPolyOfTerm '' (P ∪ S)) ≤
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨t, ht | ht, rfl⟩
    · rw [hPzero t ht]
      exact Ideal.zero_mem _
    · rcases Set.mem_singleton_iff.mp ht with rfl
      exact Ideal.subset_span (by simp [σ₀, xTerm, yTerm])
  rcases Ideal.mem_span_singleton.mp (hspan_sub hPS) with ⟨g, hg⟩
  let w : ℕ → ℤ := fun n ↦ if n = 1 then 1 else 0
  have hev := congrArg (MvPolynomial.eval w) hg
  simp only [yTerm, mvPolyOfTerm_var, MvPolynomial.eval_X, map_mul] at hev
  have hw0 : w 0 = 0 := rfl
  have hw1 : w 1 = 1 := rfl
  rw [hw0, hw1, zero_mul, zero_mul] at hev
  omega

end Counterexamples

end FirstOrder.Language
