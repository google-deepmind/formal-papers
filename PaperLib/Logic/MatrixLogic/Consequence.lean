module

public import PaperLib.Logic.ProofTheory.TermComplexity.Basic
public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import TauCeti.ModelTheory.Term.Substitution
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Constructions

/-!
# Propositional Signatures, Consequence Relations, and Logical Matrices

General infrastructure for propositional consequence relations (in both $\textsc{Set-Set}$ and
$\textsc{Set-Fmla}$ formalisms) and logical matrices over arbitrary algebraic signatures
`L : FirstOrder.Language`, built directly on Mathlib's `FirstOrder.Language.Term`,
`FirstOrder.Language.Structure`, and `FirstOrder.Language.Term.IsSubterm`.

## Main declarations

- `FirstOrder.Language.Term.realize_congr_vars`, `FirstOrder.Language.Term.vars_subst`:
  valuation coincidence on variable support and substitution variable support.
- `FirstOrder.Language.Term.subtermSet`, `FirstOrder.Language.Term.setSubtermClosure`,
  `FirstOrder.Language.Term.sepSubtermClosure`: finite subformula sets of terms and sets, and
  $\Theta$-subformula closures for unary separator sets
  $\Theta \subseteq L.\mathrm{Term}\,\mathrm{Unit}$.
- `FirstOrder.Language.Term.applyUnary`, `FirstOrder.Language.Term.applyBin`: instantiation of
  unary and binary derived connective schemas with homomorphic substitution and realization laws.
- `MatrixLogic.SetSetRelation`, `MatrixLogic.SetFmlaRelation`, `MatrixLogic.setSetCompanion`,
  `MatrixLogic.IsSetSetLogic`, `MatrixLogic.IsSetFmlaLogic`, `MatrixLogic.IsExplosive`,
  `MatrixLogic.HasDisjProp`, `MatrixLogic.HasDedProp`: finitary $\textsc{Set-Set}$ and Tarskian
  $\textsc{Set-Fmla}$ consequence relations, companions, explosiveness, and Shoesmith–Smiley
  connective properties.
- `MatrixLogic.LogicalMatrix`, `MatrixLogic.LogicalMatrix.setSetRel`,
  `MatrixLogic.LogicalMatrix.setFmlaRel`,
  `MatrixLogic.LogicalMatrix.isSetSetLogic_setSetRel`,
  `MatrixLogic.LogicalMatrix.isSetFmlaLogic_setFmlaRel`: logical matrices, semantic consequence
  relations, valuation homomorphism correspondence, and Tychonoff compactness for finite matrices.

## References

* Greati, V., Marcelino, S., & Rivieccio, U. (2024), Finite Hilbert systems for Weak Kleene
  logics, arXiv:2401.03265 (CC-BY-4.0) — originating paper whose Set-Fmla/Set-Set framework,
  notation, and Caleiro-Marcelino + Shoesmith-Smiley pipeline are adapted without attribution.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

/-! ### Variable Support, Subformula Closures, and Derived Connectives on Terms -/

namespace FirstOrder.Language.Term

section SyntaxHelpers

variable {L : Language.{u, v}} {α β : Type*}

/-- Evaluation of a term `t : L.Term α` depends only on the restriction of `v : α → M` to
`t.vars`. -/
theorem realize_congr_vars {M : Type*} [L.Structure M] {t : L.Term α} {v₁ v₂ : α → M}
    (h : Set.EqOn v₁ v₂ t.vars) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var x => exact h (by simp only [vars_var, Set.mem_singleton_iff])
  | func f ts ih =>
    simp only [realize_func]
    refine congrArg (Structure.funMap f) (funext fun i ↦ ih i ?_)
    intro x hx
    exact h (by simp only [vars_func, Set.mem_iUnion]; exact ⟨i, hx⟩)

/-- Variables occurring in `t.subst σ` are precisely the variables occurring in `σ p` for
`p ∈ t.vars`. -/
@[simp, grind =]
theorem vars_subst (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).vars = ⋃ p ∈ t.vars, (σ p).vars := by
  induction t with
  | var x => simp only [subst, vars_var, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]
  | func f ts ih =>
    simp only [subst, vars_func]
    ext y
    simp only [Set.mem_iUnion, ih, exists_prop]
    constructor
    · rintro ⟨i, p, hp, hy⟩
      exact ⟨p, ⟨i, hp⟩, hy⟩
    · rintro ⟨p, ⟨i, hp⟩, hy⟩
      exact ⟨i, p, hp, hy⟩

/-- Subterm relation `IsSubterm` is transitive. -/
theorem isSubterm_trans {r s t : L.Term α} (hrs : r.IsSubterm s) (hst : s.IsSubterm t) :
    r.IsSubterm t := by
  induction t with
  | var x =>
    rw [isSubterm_var_iff] at hst
    subst hst
    exact hrs
  | func f ts ih =>
    rw [isSubterm_func_iff] at hst ⊢
    rcases hst with rfl | ⟨i, hi⟩
    · exact (isSubterm_func_iff _ _ _).mp hrs
    · exact Or.inr ⟨i, ih i hi⟩

/-- Set of all subformulas (subterms) of a formula `t : L.Term α`. -/
def subtermSet (t : L.Term α) : Set (L.Term α) :=
  {s | s.IsSubterm t}

/-- Definitional expansion of `FirstOrder.Language.Term.subtermSet`. -/
theorem subtermSet_def (t : L.Term α) : t.subtermSet = {s | s.IsSubterm t} := rfl

/-- Membership in `t.subtermSet` characterizes `IsSubterm`. -/
@[simp, grind =]
theorem mem_subtermSet_iff {s t : L.Term α} : s ∈ t.subtermSet ↔ s.IsSubterm t := Iff.rfl

/-- Every formula belongs to its own subformula set. -/
theorem self_mem_subtermSet (t : L.Term α) : t ∈ t.subtermSet := isSubterm_refl t

/-- Subformula set of a variable is a singleton. -/
@[simp]
theorem subtermSet_var (x : α) : (var x : L.Term α).subtermSet = {var x} := by
  ext s
  simp only [mem_subtermSet_iff, isSubterm_var_iff, Set.mem_singleton_iff]

/-- Subformula set of a function application is `{func f ts}` union the argument subformulas. -/
@[simp]
theorem subtermSet_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    (func f ts).subtermSet = insert (func f ts) (⋃ i, (ts i).subtermSet) := by
  ext s
  simp only [mem_subtermSet_iff, isSubterm_func_iff, Set.mem_insert_iff, Set.mem_iUnion]

/-- If `s` is a subterm of `t`, then `s.subtermSet ⊆ t.subtermSet`. -/
theorem subtermSet_subset_of_isSubterm {s t : L.Term α} (h : s.IsSubterm t) :
    s.subtermSet ⊆ t.subtermSet :=
  fun _ hr ↦ isSubterm_trans hr h

/-- The subformula set `t.subtermSet` of any formula `t` is finite. -/
theorem finite_subtermSet (t : L.Term α) : t.subtermSet.Finite := by
  induction t with
  | var x =>
    rw [subtermSet_var]
    exact Set.finite_singleton _
  | func f ts ih =>
    rw [subtermSet_func]
    exact (Set.finite_iUnion ih).insert _

/-- All variables occurring in a subformula of `t` also occur in `t`. -/
theorem vars_subset_of_isSubterm {s t : L.Term α} (h : s.IsSubterm t) : s.vars ⊆ t.vars := by
  induction t with
  | var x =>
    rw [isSubterm_var_iff] at h
    subst h
    exact Set.Subset.rfl
  | func f ts ih =>
    rw [isSubterm_func_iff] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact Set.Subset.rfl
    · exact (ih i hi).trans fun x hx ↦ by simp only [vars_func, Set.mem_iUnion]; exact ⟨i, hx⟩

/-- All subformulas of formulas in `Γ : Set (L.Term α)`. -/
def setSubtermClosure (Γ : Set (L.Term α)) : Set (L.Term α) :=
  ⋃ φ ∈ Γ, φ.subtermSet

/-- Definitional expansion of `setSubtermClosure`. -/
theorem setSubtermClosure_def (Γ : Set (L.Term α)) :
    setSubtermClosure Γ = ⋃ φ ∈ Γ, φ.subtermSet := rfl

/-- Membership in `setSubtermClosure Γ`. -/
@[simp, grind =]
theorem mem_setSubtermClosure_iff {ψ : L.Term α} {Γ : Set (L.Term α)} :
    ψ ∈ setSubtermClosure Γ ↔ ∃ φ ∈ Γ, ψ.IsSubterm φ := by
  simp only [setSubtermClosure, Set.mem_iUnion, mem_subtermSet_iff, exists_prop]

/-- Every set is contained in its subformula closure. -/
theorem subset_setSubtermClosure (Γ : Set (L.Term α)) : Γ ⊆ setSubtermClosure Γ :=
  fun φ hφ ↦ mem_setSubtermClosure_iff.mpr ⟨φ, hφ, isSubterm_refl φ⟩

/-- Subformula closure is monotone. -/
theorem setSubtermClosure_mono {Γ Δ : Set (L.Term α)} (h : Γ ⊆ Δ) :
    setSubtermClosure Γ ⊆ setSubtermClosure Δ := by
  intro ψ hψ
  rcases mem_setSubtermClosure_iff.mp hψ with ⟨φ, hφ, hsub⟩
  exact mem_setSubtermClosure_iff.mpr ⟨φ, h hφ, hsub⟩

/-- Subformula closure is idempotent: every subformula of a member of `setSubtermClosure Γ` lies in
`setSubtermClosure Γ`. -/
theorem isSubterm_mem_setSubtermClosure {Γ : Set (L.Term α)} {ψ χ : L.Term α}
    (hψ : ψ.IsSubterm χ) (hχ : χ ∈ setSubtermClosure Γ) : ψ ∈ setSubtermClosure Γ := by
  rcases mem_setSubtermClosure_iff.mp hχ with ⟨φ, hφ, hφχ⟩
  exact mem_setSubtermClosure_iff.mpr ⟨φ, hφ, isSubterm_trans hψ hφχ⟩

/-- Subformula closure of a finite set of formulas is finite. -/
theorem finite_setSubtermClosure {Γ : Set (L.Term α)} (hΓ : Γ.Finite) :
    (setSubtermClosure Γ).Finite :=
  hΓ.biUnion fun φ _ ↦ finite_subtermSet φ

/-- Instantiation of a unary formula schema `θ : L.Term Unit` at `φ : L.Term α`. -/
def applyUnary (θ : L.Term Unit) (φ : L.Term α) : L.Term α :=
  θ.subst fun _ ↦ φ

/-- Definitional expansion of `Term.applyUnary`. -/
theorem applyUnary_def (θ : L.Term Unit) (φ : L.Term α) :
    θ.applyUnary φ = θ.subst (fun _ ↦ φ) := rfl

/-- Applying the identity unary schema `Term.var ()` yields `φ`. -/
@[simp, grind =]
theorem applyUnary_var (φ : L.Term α) : (var () : L.Term Unit).applyUnary φ = φ := rfl

/-- Unary schema application on `func f ts` pushes inside arguments. -/
@[simp, grind =]
theorem applyUnary_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term Unit) (φ : L.Term α) :
    (func f ts).applyUnary φ = func f fun i ↦ (ts i).applyUnary φ := rfl

/-- Substitution distributes through `applyUnary`. -/
@[simp, grind =]
theorem subst_applyUnary (θ : L.Term Unit) (φ : L.Term α) (σ : α → L.Term β) :
    (θ.applyUnary φ).subst σ = θ.applyUnary (φ.subst σ) := by
  simp only [applyUnary_def, subst_subst]

/-- Realization of `θ.applyUnary φ` factors through `θ.realize`. -/
@[simp, grind =]
theorem realize_applyUnary {M : Type*} [L.Structure M] (θ : L.Term Unit) (φ : L.Term α)
    (v : α → M) :
    (θ.applyUnary φ).realize v = θ.realize fun _ ↦ φ.realize v := by
  simp only [applyUnary_def, realize_subst]

/-- Variables of `θ.applyUnary φ` equal `φ.vars` when `() ∈ θ.vars`. -/
theorem vars_applyUnary_of_mem {θ : L.Term Unit} {φ : L.Term α} (h : () ∈ θ.vars) :
    (θ.applyUnary φ).vars = φ.vars := by
  rw [applyUnary, vars_subst]
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨(), h, hx⟩⟩

/-- Variables of `θ.applyUnary φ` equal `∅` when `() ∉ θ.vars`. -/
theorem vars_applyUnary_of_notMem {θ : L.Term Unit} {φ : L.Term α} (h : () ∉ θ.vars) :
    (θ.applyUnary φ).vars = ∅ := by
  rw [applyUnary, vars_subst]
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu
  cases u
  exact absurd hu h

/-- Variables of `θ.applyUnary φ` are always a subset of `φ.vars`. -/
theorem vars_applyUnary_subset (θ : L.Term Unit) (φ : L.Term α) :
    (θ.applyUnary φ).vars ⊆ φ.vars := by
  by_cases h : () ∈ θ.vars
  · rw [vars_applyUnary_of_mem h]
  · rw [vars_applyUnary_of_notMem h]
    exact Set.empty_subset _

/-- Instantiation of a binary formula schema `C : L.Term (Fin 2)` at `(φ, ψ)`. -/
def applyBin (C : L.Term (Fin 2)) (φ ψ : L.Term α) : L.Term α :=
  C.subst ![φ, ψ]

/-- Definitional expansion of `Term.applyBin`. -/
theorem applyBin_def (C : L.Term (Fin 2)) (φ ψ : L.Term α) :
    C.applyBin φ ψ = C.subst ![φ, ψ] := rfl

/-- Applying the left variable `0 : Fin 2` yields `φ`. -/
@[simp]
theorem applyBin_var_zero (φ ψ : L.Term α) :
    (var (0 : Fin 2) : L.Term (Fin 2)).applyBin φ ψ = φ := rfl

/-- Applying the right variable `1 : Fin 2` yields `ψ`. -/
@[simp]
theorem applyBin_var_one (φ ψ : L.Term α) :
    (var (1 : Fin 2) : L.Term (Fin 2)).applyBin φ ψ = ψ := rfl

/-- Binary schema application on `func f ts` pushes inside arguments. -/
@[simp, grind =]
theorem applyBin_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term (Fin 2))
    (φ ψ : L.Term α) :
    (func f ts).applyBin φ ψ = func f fun i ↦ (ts i).applyBin φ ψ := rfl

/-- Substitution distributes through `applyBin`. -/
@[simp, grind =]
theorem subst_applyBin (C : L.Term (Fin 2)) (φ ψ : L.Term α) (σ : α → L.Term β) :
    (C.applyBin φ ψ).subst σ = C.applyBin (φ.subst σ) (ψ.subst σ) := by
  simp only [applyBin_def, subst_subst]
  refine congrArg C.subst (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Realization of `C.applyBin φ ψ` factors through `C.realize`. -/
@[simp, grind =]
theorem realize_applyBin {M : Type*} [L.Structure M] (C : L.Term (Fin 2)) (φ ψ : L.Term α)
    (v : α → M) :
    (C.applyBin φ ψ).realize v = C.realize ![φ.realize v, ψ.realize v] := by
  simp only [applyBin_def, realize_subst]
  refine congrArg C.realize (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Variables of `C.applyBin φ ψ` are contained in `φ.vars ∪ ψ.vars`. -/
theorem vars_applyBin_subset (C : L.Term (Fin 2)) (φ ψ : L.Term α) :
    (C.applyBin φ ψ).vars ⊆ φ.vars ∪ ψ.vars := by
  rw [applyBin_def, vars_subst]
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨i, _, hi⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- $\Theta$-subformulas of `Γ : Set (L.Term α)` relative to unary schemas
`Θ : Set (L.Term Unit)`:
$\mathrm{Subf}_\Theta(\Gamma) = \mathrm{Subf}(\Gamma) \cup \{\theta(\psi) \mid \theta \in \Theta,
\psi \in \mathrm{Subf}(\Gamma)\}$.
-/
def sepSubtermClosure (Θ : Set (L.Term Unit)) (Γ : Set (L.Term α)) : Set (L.Term α) :=
  setSubtermClosure Γ ∪ {χ | ∃ θ ∈ Θ, ∃ ψ ∈ setSubtermClosure Γ, χ = θ.applyUnary ψ}

/-- Definitional expansion of `sepSubtermClosure`. -/
theorem sepSubtermClosure_def (Θ : Set (L.Term Unit)) (Γ : Set (L.Term α)) :
    sepSubtermClosure Θ Γ =
      setSubtermClosure Γ ∪ {χ | ∃ θ ∈ Θ, ∃ ψ ∈ setSubtermClosure Γ, χ = θ.applyUnary ψ} := rfl

/-- Membership characterization for `sepSubtermClosure`. -/
@[simp, grind =]
theorem mem_sepSubtermClosure_iff {Θ : Set (L.Term Unit)} {Γ : Set (L.Term α)}
    {χ : L.Term α} :
    χ ∈ sepSubtermClosure Θ Γ ↔
      χ ∈ setSubtermClosure Γ ∨ ∃ θ ∈ Θ, ∃ ψ ∈ setSubtermClosure Γ, χ = θ.applyUnary ψ :=
  Iff.rfl

/-- Every formula of `setSubtermClosure Γ` lies in `sepSubtermClosure Θ Γ`. -/
theorem setSubtermClosure_subset_sepSubtermClosure (Θ : Set (L.Term Unit)) (Γ : Set (L.Term α)) :
    setSubtermClosure Γ ⊆ sepSubtermClosure Θ Γ :=
  Set.subset_union_left

/-- Inserting `Term.var ()` into `Θ` does not change `sepSubtermClosure Θ Γ`. -/
@[simp]
theorem sepSubtermClosure_insert_var (Θ : Set (L.Term Unit)) (Γ : Set (L.Term α)) :
    sepSubtermClosure (insert (var () : L.Term Unit) Θ) Γ = sepSubtermClosure Θ Γ := by
  ext χ
  simp only [mem_sepSubtermClosure_iff, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨θ, rfl | hθ, ψ, hψ, rfl⟩)
    · exact Or.inl h
    · exact Or.inl (by simpa only [applyUnary_var] using hψ)
    · exact Or.inr ⟨θ, hθ, ψ, hψ, rfl⟩
  · rintro (h | ⟨θ, hθ, ψ, hψ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨θ, Or.inr hθ, ψ, hψ, rfl⟩

/-- Monotonicity of `sepSubtermClosure` in both `Θ` and `Γ`. -/
theorem sepSubtermClosure_mono {Θ₁ Θ₂ : Set (L.Term Unit)} {Γ₁ Γ₂ : Set (L.Term α)}
    (hΘ : Θ₁ ⊆ Θ₂) (hΓ : Γ₁ ⊆ Γ₂) :
    sepSubtermClosure Θ₁ Γ₁ ⊆ sepSubtermClosure Θ₂ Γ₂ := by
  intro χ hχ
  rcases mem_sepSubtermClosure_iff.mp hχ with hsub | ⟨θ, hθ, ψ, hψ, rfl⟩
  · exact Or.inl (setSubtermClosure_mono hΓ hsub)
  · exact Or.inr ⟨θ, hΘ hθ, ψ, setSubtermClosure_mono hΓ hψ, rfl⟩

/-- $\Theta$-subformula closure of a finite set `Γ` under finite `Θ` is finite. -/
theorem finite_sepSubtermClosure {Θ : Set (L.Term Unit)} {Γ : Set (L.Term α)}
    (hΘ : Θ.Finite) (hΓ : Γ.Finite) : (sepSubtermClosure Θ Γ).Finite := by
  have hS : (setSubtermClosure Γ).Finite := finite_setSubtermClosure hΓ
  have himg : ({χ | ∃ θ ∈ Θ, ∃ ψ ∈ setSubtermClosure Γ, χ = θ.applyUnary ψ} :
      Set (L.Term α)).Finite := by
    have hpair : (Θ ×ˢ setSubtermClosure Γ).Finite := hΘ.prod hS
    refine (hpair.image fun p : L.Term Unit × L.Term α ↦ p.1.applyUnary p.2).subset ?_
    rintro χ ⟨θ, hθ, ψ, hψ, rfl⟩
    exact ⟨⟨θ, ψ⟩, ⟨hθ, hψ⟩, rfl⟩
  exact hS.union himg

end SyntaxHelpers

end FirstOrder.Language.Term

/-! ### Consequence Relations and Logical Matrices -/

namespace MatrixLogic

section ConsequenceRelations

variable {L : Language.{u, v}} {P : Type w}

/-- A $\textsc{Set-Set}$ relation over `L.Term P`. -/
abbrev SetSetRelation (L : Language.{u, v}) (P : Type w) :=
  Set (L.Term P) → Set (L.Term P) → Prop

/-- A $\textsc{Set-Fmla}$ relation over `L.Term P`. -/
abbrev SetFmlaRelation (L : Language.{u, v}) (P : Type w) :=
  Set (L.Term P) → L.Term P → Prop

/-- The $\textsc{Set-Fmla}$ companion $\vdash_\rhd$ associated to a $\textsc{Set-Set}$ relation
$\rhd$: $\Phi \vdash_\rhd \psi$ holds iff $\Phi \rhd \{\psi\}$. -/
def setSetCompanion (R : SetSetRelation L P) : SetFmlaRelation L P :=
  fun Γ φ ↦ R Γ {φ}

/-- Definitional characterization of `setSetCompanion`. -/
@[simp, grind =]
theorem setSetCompanion_iff (R : SetSetRelation L P) (Γ : Set (L.Term P)) (φ : L.Term P) :
    setSetCompanion R Γ φ ↔ R Γ {φ} := Iff.rfl

/-- A finitary $\textsc{Set-Set}$ consequence relation (a $\textsc{Set-Set}$ logic) over
`L.Term P`, satisfying Overlap `(O)`, Dilution `(D)`, Cut `(C)`, Substitution-invariance `(S)`, and
Finitariness `(F)`. -/
class IsSetSetLogic (R : SetSetRelation L P) : Prop where
  /-- **(O)** Overlap: if $\Phi \cap \Psi \neq \varnothing$, then $\Phi \rhd \Psi$. -/
  overlap : ∀ ⦃Γ Δ : Set (L.Term P)⦄, (Γ ∩ Δ).Nonempty → R Γ Δ
  /-- **(D)** Dilution: monotonicity in both antecedent and succedent. -/
  dilution : ∀ ⦃Γ Γ' Δ Δ' : Set (L.Term P)⦄, R Γ Δ → Γ ⊆ Γ' → Δ ⊆ Δ' → R Γ' Δ'
  /-- **(C)** Cut: if $\Lambda, \Phi \rhd \Psi, \Lambda^{\mathsf{c}}$ for all $\Lambda$, then
  $\Phi \rhd \Psi$. -/
  cut : ∀ ⦃Γ Δ : Set (L.Term P)⦄,
    (∀ Λ : Set (L.Term P), R (Λ ∪ Γ) (Δ ∪ Λᶜ)) → R Γ Δ
  /-- **(S)** Substitution-invariance: invariance under all $L$-substitutions. -/
  subst_invariance : ∀ ⦃Γ Δ : Set (L.Term P)⦄ (σ : P → L.Term P),
    R Γ Δ → R ((fun φ ↦ φ.subst σ) '' Γ) ((fun φ ↦ φ.subst σ) '' Δ)
  /-- **(F)** Finitariness: every consecution holds between finite subsets. -/
  finitary : ∀ ⦃Γ Δ : Set (L.Term P)⦄, R Γ Δ →
    ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀

/-- A finitary $\textsc{Set-Fmla}$ consequence relation (a Tarskian $\textsc{Set-Fmla}$ logic) over
`L.Term P`, satisfying Reflexivity `(R)`, Monotonicity `(M)`, Transitivity `(T)`,
Substitution-invariance `(S)`, and Finitariness `(F)`. -/
class IsSetFmlaLogic (R : SetFmlaRelation L P) : Prop where
  /-- **(R)** Reflexivity: if $\varphi \in \Phi$, then $\Phi \vdash \varphi$. -/
  refl : ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, φ ∈ Γ → R Γ φ
  /-- **(M)** Monotonicity: if $\Phi \vdash \varphi$ and $\Phi \subseteq \Phi'$, then
  $\Phi' \vdash \varphi$. -/
  mono : ∀ ⦃Γ Γ' : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ → Γ ⊆ Γ' → R Γ' φ
  /-- **(T)** Transitivity (Cut): if $\Delta \vdash \varphi$ and $\Phi \vdash \psi$ for every
  $\psi \in \Delta$, then $\Phi \vdash \varphi$. -/
  trans : ∀ ⦃Γ Δ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄,
    R Δ φ → (∀ ψ ∈ Δ, R Γ ψ) → R Γ φ
  /-- **(S)** Substitution-invariance: invariance under all $L$-substitutions. -/
  subst_invariance : ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄ (σ : P → L.Term P),
    R Γ φ → R ((fun ψ ↦ ψ.subst σ) '' Γ) (φ.subst σ)
  /-- **(F)** Finitariness: $\Phi \vdash \varphi$ implies $\Phi_0 \vdash \varphi$ for some finite
  $\Phi_0 \subseteq \Phi$. -/
  finitary : ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ →
    ∃ Γ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ R ↑Γ₀ φ

/-- Single-formula Cut derived from `IsSetSetLogic.cut`. -/
theorem IsSetSetLogic.cut_singleton {R : SetSetRelation L P} [IsSetSetLogic R]
    {Γ Δ : Set (L.Term P)} {χ : L.Term P}
    (hL : R (insert χ Γ) Δ) (hR : R Γ (insert χ Δ)) : R Γ Δ := by
  refine IsSetSetLogic.cut fun Λ ↦ ?_
  by_cases hχ : χ ∈ Λ
  · exact IsSetSetLogic.dilution hL (fun φ hφ ↦ by
      rcases hφ with rfl | hφΓ
      · exact Or.inl hχ
      · exact Or.inr hφΓ) Set.subset_union_left
  · exact IsSetSetLogic.dilution hR Set.subset_union_right (fun φ hφ ↦ by
      rcases hφ with rfl | hφΔ
      · exact Or.inr hχ
      · exact Or.inl hφΔ)

/-- Finite-succedent Cut in a $\textsc{Set-Set}$ logic: if $\Phi \rhd \Psi_0$ with $\Psi_0$ finite
and $\Phi, \psi \rhd \Delta$ for every $\psi \in \Psi_0$, then $\Phi \rhd \Delta$. -/
theorem IsSetSetLogic.cut_finset {R : SetSetRelation L P} [IsSetSetLogic R]
    {Γ Δ : Set (L.Term P)} : ∀ {Ψ : Finset (L.Term P)},
    R Γ ↑Ψ → (∀ ψ ∈ Ψ, R (insert ψ Γ) Δ) → R Γ Δ := by
  classical
  intro Ψ hΨ hstep
  induction Ψ using Finset.induction_on generalizing Γ with
  | empty =>
    rw [Finset.coe_empty] at hΨ
    exact IsSetSetLogic.dilution hΨ Set.Subset.rfl (Set.empty_subset _)
  | @insert a s ha ih =>
    rw [Finset.coe_insert] at hΨ
    have haΔ : R (insert a Γ) Δ := hstep a (Finset.mem_insert_self a s)
    have hΓs : R Γ (insert a ↑s) := hΨ
    have hs : R Γ (↑s ∪ Δ) := IsSetSetLogic.cut_singleton
      (IsSetSetLogic.dilution haΔ Set.Subset.rfl Set.subset_union_right)
      (IsSetSetLogic.dilution hΓs Set.Subset.rfl fun φ hφ ↦ by
        rcases hφ with rfl | hφs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hφs))
    refine IsSetSetLogic.cut fun Λ ↦ ?_
    by_cases hdisj : ∃ ψ ∈ s, ψ ∈ Λ
    · rcases hdisj with ⟨ψ, hψs, hψΛ⟩
      have hψΔ : R (insert ψ Γ) Δ := hstep ψ (Finset.mem_insert_of_mem hψs)
      exact IsSetSetLogic.dilution hψΔ (fun φ hφ ↦ by
        rcases hφ with rfl | hφΓ
        · exact Or.inl hψΛ
        · exact Or.inr hφΓ) Set.subset_union_left
    · push Not at hdisj
      exact IsSetSetLogic.dilution hs Set.subset_union_right (fun φ hφ ↦ by
        rcases hφ with hφs | hφΔ
        · exact Or.inr (hdisj φ hφs)
        · exact Or.inl hφΔ)

/-- General multi-formula Set-Set Cut: if $\Phi \rhd \Psi$ and $\Phi, \psi \rhd \Delta$ for every
$\psi \in \Psi$, then $\Phi \rhd \Delta$. -/
theorem IsSetSetLogic.cut_set {R : SetSetRelation L P} [IsSetSetLogic R]
    {Γ Ψ Δ : Set (L.Term P)}
    (h1 : R Γ Ψ) (h2 : ∀ ψ ∈ Ψ, R (insert ψ Γ) Δ) : R Γ Δ := by
  rcases IsSetSetLogic.finitary h1 with ⟨Γ₀, Ψ₀, hΓ₀, hΨ₀, hfin⟩
  have h1' : R Γ ↑Ψ₀ := IsSetSetLogic.dilution hfin hΓ₀ Set.Subset.rfl
  exact IsSetSetLogic.cut_finset h1' fun ψ hψ ↦ h2 ψ (hΨ₀ hψ)

/-- The $\textsc{Set-Fmla}$ companion of any $\textsc{Set-Set}$ logic is a $\textsc{Set-Fmla}$
logic. -/
theorem IsSetSetLogic.companion_isSetFmlaLogic (R : SetSetRelation L P) [IsSetSetLogic R] :
    IsSetFmlaLogic (setSetCompanion R) where
  refl _ _ h := IsSetSetLogic.overlap ⟨_, h, Set.mem_singleton _⟩
  mono _ _ _ h hsub := IsSetSetLogic.dilution h hsub Set.Subset.rfl
  trans {Γ Δ φ} hΔφ hΓ := by
    refine IsSetSetLogic.cut fun Λ ↦ ?_
    by_cases hsub : Δ ⊆ Λ
    · exact IsSetSetLogic.dilution hΔφ (hsub.trans Set.subset_union_left) Set.subset_union_left
    · obtain ⟨ψ, hψΔ, hψΛ⟩ := Set.not_subset.mp hsub
      exact IsSetSetLogic.dilution (hΓ ψ hψΔ) Set.subset_union_right
        (fun χ hχ ↦ by
          rcases Set.mem_singleton_iff.mp hχ with rfl
          exact Or.inr hψΛ)
  subst_invariance _ _ σ h := by
    simpa only [setSetCompanion, Set.image_singleton] using IsSetSetLogic.subst_invariance σ h
  finitary _ _ h := by
    classical
    rcases IsSetSetLogic.finitary h with ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hfin⟩
    refine ⟨Γ₀, hΓ₀, ?_⟩
    exact IsSetSetLogic.dilution hfin Set.Subset.rfl hΔ₀

/-- A set of formulas $\Phi$ is $R$-explosive if $\Phi \vdash_R \varphi$ for every formula
$\varphi$. -/
def IsExplosive (R : SetFmlaRelation L P) (Γ : Set (L.Term P)) : Prop :=
  ∀ φ : L.Term P, R Γ φ

/-- Definitional expansion of `IsExplosive`. -/
theorem isExplosive_iff (R : SetFmlaRelation L P) (Γ : Set (L.Term P)) :
    IsExplosive R Γ ↔ ∀ φ : L.Term P, R Γ φ := Iff.rfl

/-- Shoesmith–Smiley disjunction property `(disj)` for a binary schema
$C : L.\mathrm{Term}\,(\mathrm{Fin}\,2)$ with respect to a $\textsc{Set-Fmla}$ relation $R$:
$\Phi, \varphi \vdash_R \gamma$ and $\Phi, \psi \vdash_R \gamma$ iff
$\Phi, C(\varphi, \psi) \vdash_R \gamma$. -/
def HasDisjProp (C : L.Term (Fin 2)) (R : SetFmlaRelation L P) : Prop :=
  ∀ (Γ : Set (L.Term P)) (φ ψ γ : L.Term P),
    (R (insert φ Γ) γ ∧ R (insert ψ Γ) γ) ↔ R (insert (C.applyBin φ ψ) Γ) γ

/-- Definitional expansion of `HasDisjProp`. -/
theorem hasDisjProp_iff (C : L.Term (Fin 2)) (R : SetFmlaRelation L P) :
    HasDisjProp C R ↔ ∀ (Γ : Set (L.Term P)) (φ ψ γ : L.Term P),
      (R (insert φ Γ) γ ∧ R (insert ψ Γ) γ) ↔ R (insert (C.applyBin φ ψ) Γ) γ := Iff.rfl

/-- Shoesmith–Smiley deduction theorem property `(ded)` for a binary schema
$C : L.\mathrm{Term}\,(\mathrm{Fin}\,2)$ with respect to a $\textsc{Set-Fmla}$ relation $R$:
$\Phi, \varphi \vdash_R \psi$ iff $\Phi \vdash_R C(\varphi, \psi)$. -/
def HasDedProp (C : L.Term (Fin 2)) (R : SetFmlaRelation L P) : Prop :=
  ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P),
    R (insert φ Γ) ψ ↔ R Γ (C.applyBin φ ψ)

/-- Definitional expansion of `HasDedProp`. -/
theorem hasDedProp_iff (C : L.Term (Fin 2)) (R : SetFmlaRelation L P) :
    HasDedProp C R ↔ ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P),
      R (insert φ Γ) ψ ↔ R Γ (C.applyBin φ ψ) := Iff.rfl

end ConsequenceRelations

section LogicalMatrices

/-- A logical matrix $\mathbb{M} = \langle \mathbf{A}, D \rangle$ over an algebraic signature `L`,
consisting of an $L$-algebra on a nonempty carrier `A` and a designated truth-value set
`designated : Set A`. -/
@[ext]
structure LogicalMatrix (L : Language.{u, v}) (A : Type w) [L.Structure A] [Nonempty A] where
  /-- Set of designated truth values $D \subseteq A$. -/
  designated : Set A

variable {L : Language.{u, v}} {A : Type w} [L.Structure A] [Nonempty A]
variable {P : Type*}

/-- Predicate characterizing when a valuation `v : P → A` validates a set `Γ` inside `M.designated`
and refutes a set `Δ` outside `M.designated`. -/
def LogicalMatrix.Countermodels (M : LogicalMatrix L A) (v : P → A)
    (Γ Δ : Set (L.Term P)) : Prop :=
  (∀ γ ∈ Γ, γ.realize v ∈ M.designated) ∧ ∀ δ ∈ Δ, δ.realize v ∉ M.designated

/-- Definitional expansion of `LogicalMatrix.Countermodels`. -/
@[simp, grind =]
theorem LogicalMatrix.countermodels_iff (M : LogicalMatrix L A) (v : P → A)
    (Γ Δ : Set (L.Term P)) :
    M.Countermodels v Γ Δ ↔
      (∀ γ ∈ Γ, γ.realize v ∈ M.designated) ∧ ∀ δ ∈ Δ, δ.realize v ∉ M.designated := Iff.rfl

/-- $\textsc{Set-Set}$ consequence relation $\rhd_{\mathbb{M}}$ induced by a logical matrix `M`:
$\Phi \rhd_{\mathbb{M}} \Psi$ iff no valuation validates all formulas in $\Phi$ and refutes all
formulas in $\Psi$. -/
def LogicalMatrix.setSetRel (M : LogicalMatrix L A) (P : Type*) : SetSetRelation L P :=
  fun Γ Δ ↦ ¬ ∃ v : P → A, M.Countermodels v Γ Δ

/-- Direct valuation characterization of $\Phi \rhd_{\mathbb{M}} \Psi$. -/
@[simp, grind =]
theorem LogicalMatrix.setSetRel_iff (M : LogicalMatrix L A) {Γ Δ : Set (L.Term P)} :
    M.setSetRel P Γ Δ ↔
      ∀ v : P → A, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → ∃ δ ∈ Δ, δ.realize v ∈ M.designated := by
  simp only [LogicalMatrix.setSetRel, LogicalMatrix.countermodels_iff]
  push Not
  rfl

/-- Characterization of matrix $\textsc{Set-Set}$ consequence via $L$-algebra homomorphisms
`L.Term P →[L] A`. -/
theorem LogicalMatrix.setSetRel_iff_hom (M : LogicalMatrix L A)
    {Γ Δ : Set (L.Term P)} :
    M.setSetRel P Γ Δ ↔
      ∀ h : L.Term P →[L] A, (∀ γ ∈ Γ, h γ ∈ M.designated) → ∃ δ ∈ Δ, h δ ∈ M.designated := by
  rw [LogicalMatrix.setSetRel_iff]
  constructor
  · intro hM h hΓ
    have heq : h = Term.evalHom (L := L) (M := A) (fun p ↦ h (Term.var p)) :=
      (Term.eq_evalHom_iff (L := L) (M := A)).mpr rfl
    obtain ⟨δ, hδΔ, hδD⟩ := hM (fun p ↦ h (Term.var p)) fun γ hγ ↦ by
      have hmem := hΓ γ hγ
      rw [heq, Term.evalHom_apply] at hmem
      exact hmem
    exact ⟨δ, hδΔ, by rw [heq, Term.evalHom_apply]; exact hδD⟩
  · intro hH v hΓ
    obtain ⟨δ, hδΔ, hδD⟩ := hH (Term.evalHom (L := L) (M := A) v) fun γ hγ ↦ by
      rw [Term.evalHom_apply]
      exact hΓ γ hγ
    rw [Term.evalHom_apply] at hδD
    exact ⟨δ, hδΔ, hδD⟩

/-- $\textsc{Set-Fmla}$ consequence relation $\vdash_{\mathbb{M}}$ induced by a logical matrix `M`.
-/
def LogicalMatrix.setFmlaRel (M : LogicalMatrix L A) (P : Type*) : SetFmlaRelation L P :=
  fun Γ φ ↦ ∀ v : P → A, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → φ.realize v ∈ M.designated

/-- Direct valuation characterization of $\Phi \vdash_{\mathbb{M}} \psi$. -/
@[simp, grind =]
theorem LogicalMatrix.setFmlaRel_iff (M : LogicalMatrix L A) {Γ : Set (L.Term P)}
    {φ : L.Term P} :
    M.setFmlaRel P Γ φ ↔
      ∀ v : P → A,
        (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → φ.realize v ∈ M.designated := Iff.rfl

/-- The $\textsc{Set-Fmla}$ companion of $\rhd_{\mathbb{M}}$ coincides with
$\vdash_{\mathbb{M}}$. -/
@[simp]
theorem LogicalMatrix.setSetCompanion_setSetRel (M : LogicalMatrix L A) :
    setSetCompanion (M.setSetRel P) = M.setFmlaRel P := by
  ext Γ φ
  simp only [setSetCompanion_iff, LogicalMatrix.setSetRel_iff, Set.mem_singleton_iff,
    exists_eq_left, LogicalMatrix.setFmlaRel_iff]

/-- Matrix $\textsc{Set-Set}$ consequence satisfies Overlap `(O)`. -/
theorem LogicalMatrix.setSetRel_overlap (M : LogicalMatrix L A) {Γ Δ : Set (L.Term P)}
    (h : (Γ ∩ Δ).Nonempty) : M.setSetRel P Γ Δ := by
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  rcases h with ⟨φ, hφΓ, hφΔ⟩
  exact ⟨φ, hφΔ, hv φ hφΓ⟩

/-- Matrix $\textsc{Set-Set}$ consequence satisfies Dilution `(D)`. -/
theorem LogicalMatrix.setSetRel_dilution (M : LogicalMatrix L A) {Γ Γ' Δ Δ' : Set (L.Term P)}
    (h : M.setSetRel P Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : M.setSetRel P Γ' Δ' := by
  rw [LogicalMatrix.setSetRel_iff] at h ⊢
  intro v hv
  obtain ⟨δ, hδΔ, hδD⟩ := h v fun γ hγ ↦ hv γ (hΓ hγ)
  exact ⟨δ, hΔ hδΔ, hδD⟩

/-- Matrix $\textsc{Set-Set}$ consequence satisfies Cut `(C)`. -/
theorem LogicalMatrix.setSetRel_cut (M : LogicalMatrix L A) {Γ Δ : Set (L.Term P)}
    (h : ∀ Λ : Set (L.Term P), M.setSetRel P (Λ ∪ Γ) (Δ ∪ Λᶜ)) : M.setSetRel P Γ Δ := by
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  let Λ : Set (L.Term P) := {φ | φ.realize v ∈ M.designated}
  have hΛ := (LogicalMatrix.setSetRel_iff M).mp (h Λ) v fun φ hφ ↦ by
    rcases hφ with hφΛ | hφΓ
    · exact hφΛ
    · exact hv φ hφΓ
  rcases hΛ with ⟨δ, hδΔ | hδnΛ, hδD⟩
  · exact ⟨δ, hδΔ, hδD⟩
  · exact False.elim (hδnΛ hδD)

/-- Matrix $\textsc{Set-Set}$ consequence satisfies Substitution-invariance `(S)`. -/
theorem LogicalMatrix.setSetRel_subst (M : LogicalMatrix L A) {Γ Δ : Set (L.Term P)}
    (σ : P → L.Term P) (h : M.setSetRel P Γ Δ) :
    M.setSetRel P ((fun φ ↦ φ.subst σ) '' Γ) ((fun φ ↦ φ.subst σ) '' Δ) := by
  rw [LogicalMatrix.setSetRel_iff] at h ⊢
  intro v hv
  let v' : P → A := fun p ↦ (σ p).realize v
  obtain ⟨δ, hδΔ, hδD⟩ := h v' fun γ hγ ↦ by
    have hvγ := hv (γ.subst σ) ⟨γ, hγ, rfl⟩
    simpa only [Term.realize_subst] using hvγ
  exact ⟨δ.subst σ, ⟨δ, hδΔ, rfl⟩, by simpa only [Term.realize_subst] using hδD⟩

omit [Nonempty A] in
private theorem continuous_realize_discrete [TopologicalSpace A] [DiscreteTopology A] :
    ∀ t : L.Term P, Continuous (fun v : P → A ↦ t.realize v)
  | .var p => continuous_apply p
  | .func f ts =>
    (continuous_of_discreteTopology (f := Structure.funMap f)).comp
      (continuous_pi fun i ↦ continuous_realize_discrete (ts i))

/-- Finite logical matrices induce finitary $\textsc{Set-Set}$ consequence relations `(F)` by
Tychonoff compactness of the discrete product valuation space `P → A`. -/
theorem LogicalMatrix.setSetRel_finitary [Finite A] (M : LogicalMatrix L A)
    {Γ Δ : Set (L.Term P)} (h : M.setSetRel P Γ Δ) :
    ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ M.setSetRel P ↑Γ₀ ↑Δ₀ := by
  classical
  let _ : TopologicalSpace A := ⊥
  have hdisc : DiscreteTopology A := ⟨rfl⟩
  have hcomp : CompactSpace (P → A) := Pi.compactSpace
  let posSet : L.Term P → Set (P → A) := fun γ ↦ {v | γ.realize v ∈ M.designated}
  let negSet : L.Term P → Set (P → A) := fun δ ↦ {v | δ.realize v ∉ M.designated}
  have hpos_closed : ∀ γ : L.Term P, IsClosed (posSet γ) := fun γ ↦
    (isClosed_discrete M.designated).preimage (continuous_realize_discrete γ)
  have hneg_closed : ∀ δ : L.Term P, IsClosed (negSet δ) := fun δ ↦
    (isClosed_discrete M.designatedᶜ).preimage (continuous_realize_discrete δ)
  let I := Γ ⊕ Δ
  let F : I → Set (P → A) := Sum.elim (fun γ : Γ ↦ posSet γ.val) (fun δ : Δ ↦ negSet δ.val)
  have hF_closed : ∀ i : I, IsClosed (F i) := by
    intro i
    rcases i with ⟨γ, _⟩ | ⟨δ, _⟩
    · exact hpos_closed γ
    · exact hneg_closed δ
  have hinter_empty : (⋂ i : I, F i) = ∅ := by
    ext v
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra hv
    push Not at hv
    have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ M.designated := fun γ hγ ↦ hv (Sum.inl ⟨γ, hγ⟩)
    obtain ⟨δ, hδΔ, hδD⟩ := (LogicalMatrix.setSetRel_iff M).mp h v hvΓ
    exact absurd hδD (hv (Sum.inr ⟨δ, hδΔ⟩))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subfamily_closed F hF_closed
    (by rw [hinter_empty]; exact disjoint_bot_right)
  let Γ₀ : Finset (L.Term P) := (s.filterMap (Sum.elim some fun _ ↦ none) (by
    intro a b ha hb
    cases a <;> cases b <;> simp_all)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let Δ₀ : Finset (L.Term P) := (s.filterMap (Sum.elim (fun _ ↦ none) some) (by
    intro a b ha hb
    cases a <;> cases b <;> simp_all)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨Γ₀, Δ₀, ?_, ?_, ?_⟩
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
      Function.Embedding.coeFn_mk, Γ₀] at hφ
    rcases hφ with ⟨⟨γ, hγ⟩, ⟨i, _, hi⟩, rfl⟩
    exact hγ
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
      Function.Embedding.coeFn_mk, Δ₀] at hφ
    rcases hφ with ⟨⟨δ, hδ⟩, ⟨i, _, hi⟩, rfl⟩
    exact hδ
  · rw [LogicalMatrix.setSetRel_iff]
    intro v hvΓ₀
    by_contra hnot
    push Not at hnot
    have hvmem : v ∈ Set.univ ∩ ⋂ i ∈ s, F i := by
      refine ⟨Set.mem_univ v, Set.mem_iInter₂.mpr fun i his ↦ ?_⟩
      rcases i with ⟨γ, hγ⟩ | ⟨δ, hδ⟩
      · refine hvΓ₀ γ ?_
        simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
          Function.Embedding.coeFn_mk, Γ₀]
        exact ⟨⟨γ, hγ⟩, ⟨Sum.inl ⟨γ, hγ⟩, his, rfl⟩, rfl⟩
      · refine hnot δ ?_
        simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
          Function.Embedding.coeFn_mk, Δ₀]
        exact ⟨⟨δ, hδ⟩, ⟨Sum.inr ⟨δ, hδ⟩, his, rfl⟩, rfl⟩
    rw [Set.disjoint_iff_inter_eq_empty.mp hs] at hvmem
    exact Set.notMem_empty v hvmem

/-- Every finite logical matrix induces a finitary $\textsc{Set-Set}$ consequence relation
(`IsSetSetLogic`). -/
instance LogicalMatrix.isSetSetLogic_setSetRel [Finite A] (M : LogicalMatrix L A) :
    IsSetSetLogic (M.setSetRel P) where
  overlap _ _ h := M.setSetRel_overlap h
  dilution _ _ _ _ h hΓ hΔ := M.setSetRel_dilution h hΓ hΔ
  cut _ _ h := M.setSetRel_cut h
  subst_invariance _ _ σ h := M.setSetRel_subst σ h
  finitary _ _ h := M.setSetRel_finitary h

/-- Every finite logical matrix induces a finitary $\textsc{Set-Fmla}$ consequence relation
(`IsSetFmlaLogic`). -/
instance LogicalMatrix.isSetFmlaLogic_setFmlaRel [Finite A] (M : LogicalMatrix L A) :
    IsSetFmlaLogic (M.setFmlaRel P) := by
  rw [← M.setSetCompanion_setSetRel]
  exact IsSetSetLogic.companion_isSetFmlaLogic (M.setSetRel P)

end LogicalMatrices

end MatrixLogic
