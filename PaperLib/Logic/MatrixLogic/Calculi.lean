module

public import PaperLib.Logic.MatrixLogic.Consequence

import Mathlib.Order.Zorn

/-!
# Hilbert-Style Rules, Set-Fmla and Set-Set Calculi, Derivations, and Analyticity

This module formalizes single-conclusion ($\textsc{Set-Fmla}$) and multiple-conclusion
($\textsc{Set-Set}$) Hilbert-style inference rules and calculi over an arbitrary first-order
algebraic signature `L` and variable carrier `P`, together with:

1. **$\textsc{Set-Fmla}$ rules, calculi, inductive derivations, and linear sequence proofs**:
   `SetFmlaRule`, `SetFmlaCalculus`, `SetFmlaDeriv`, `SetFmlaProvable`, `SetFmlaStep`,
   `SetFmlaSeqValid`, finitariness equivalence with sequence derivations, matrix soundness, and the
   proof that every finitary $\textsc{Set-Fmla}$ calculus induces a Tarskian $\textsc{Set-Fmla}$
   logic (`IsSetFmlaLogic`).
2. **$\textsc{Set-Set}$ rules, calculi, branching derivations with `★` discontinuation, and Cut**:
   `SetSetRule`, `SetSetCalculus`, `SetSetDerivIn` (branching derivation trees bounded in a
   formula set `S`, where rules with empty succedent act as discontinuation leaves `★`),
   syntactic single-formula Cut (`SetSetDerivIn.cut`), matrix soundness, $\Theta$-analyticity
   (`SetSetCalculus.IsThetaAnalytic`), and Zorn's-lemma proof that every finitary $\textsc{Set-Set}$
   calculus induces a finitary $\textsc{Set-Set}$ logic (`IsSetSetLogic`).
3. **Embedding of $\textsc{Set-Fmla}$ calculi into $\textsc{Set-Set}$ calculi**:
   `SetFmlaRule.toSetSetRule`, `SetFmlaCalculus.toSetSetCalculus`, and the exact companion
   equivalence `SetFmlaProvable H Γ φ ↔ setSetCompanion (SetSetProvable H.toSetSetCalculus) Γ φ`.

## Main declarations

- `MatrixLogic.SetFmlaRule`, `MatrixLogic.SetFmlaCalculus`, `MatrixLogic.SetFmlaDeriv`,
  `MatrixLogic.SetFmlaProvable`, `MatrixLogic.SetFmlaStep`, `MatrixLogic.SetFmlaSeqValid`,
  `MatrixLogic.setFmlaSeqValid_to_provable`, `MatrixLogic.setFmlaProvable_iff_exists_seq`,
  `MatrixLogic.SetFmlaCalculus.isSetFmlaLogic`.
- `MatrixLogic.SetSetRule`, `MatrixLogic.SetSetCalculus`, `MatrixLogic.SetSetDerivIn`,
  `MatrixLogic.SetSetDerivIn.cut`, `MatrixLogic.SetSetProvableIn`, `MatrixLogic.SetSetProvable`,
  `MatrixLogic.SetSetCalculus.IsThetaAnalytic`, `MatrixLogic.SetSetCalculus.SoundForMatrix`,
  `MatrixLogic.SetSetCalculus.isSetSetLogic`.
- `MatrixLogic.SetFmlaRule.toSetSetRule`, `MatrixLogic.SetFmlaCalculus.toSetSetCalculus`,
  `MatrixLogic.setFmlaProvable_iff_setSetProvable`.

## References

* Greati, V., Marcelino, S., & Rivieccio, U. (2024), Finite Hilbert systems for Weak Kleene
  logics, arXiv:2401.03265 (CC-BY-4.0) — originating paper whose Set-Fmla/Set-Set framework,
  notation, and Caleiro-Marcelino + Shoesmith-Smiley pipeline are adapted without attribution.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### Single-Conclusion (Set-Fmla) Rules, Calculi, and Sequence Derivations -/

section SetFmlaCalculi

/-- A $\textsc{Set-Fmla}$ rule schema $(\Gamma, \delta)$ over `L.Term P`. -/
@[ext]
structure SetFmlaRule (L : Language.{u, v}) (P : Type w) where
  /-- Antecedent (premise) schema set $\Gamma \subseteq L.\mathrm{Term}\,P$. -/
  premises : Set (L.Term P)
  /-- Succedent (conclusion) schema formula $\delta \in L.\mathrm{Term}\,P$. -/
  conclusion : L.Term P

variable {L : Language.{u, v}} {P : Type w}

/-- Substitution instance of a $\textsc{Set-Fmla}$ rule schema along `σ : P → L.Term P`. -/
def SetFmlaRule.subst (σ : P → L.Term P) (r : SetFmlaRule L P) : SetFmlaRule L P where
  premises := (fun φ ↦ φ.subst σ) '' r.premises
  conclusion := r.conclusion.subst σ

/-- Definitional expansion of `SetFmlaRule.subst`. -/
theorem SetFmlaRule.subst_def (σ : P → L.Term P) (r : SetFmlaRule L P) :
    r.subst σ = ⟨(fun φ ↦ φ.subst σ) '' r.premises, r.conclusion.subst σ⟩ := rfl

/-- Premises of a substituted $\textsc{Set-Fmla}$ rule. -/
@[simp, grind =]
theorem SetFmlaRule.subst_premises (σ : P → L.Term P) (r : SetFmlaRule L P) :
    (r.subst σ).premises = (fun φ ↦ φ.subst σ) '' r.premises := rfl

/-- Conclusion of a substituted $\textsc{Set-Fmla}$ rule. -/
@[simp, grind =]
theorem SetFmlaRule.subst_conclusion (σ : P → L.Term P) (r : SetFmlaRule L P) :
    (r.subst σ).conclusion = r.conclusion.subst σ := rfl

/-- Finitariness predicate for a $\textsc{Set-Fmla}$ rule schema: its premise set is finite. -/
def SetFmlaRule.IsFinitary (r : SetFmlaRule L P) : Prop :=
  r.premises.Finite

/-- Definitional expansion of `SetFmlaRule.IsFinitary`. -/
@[simp, grind =]
theorem SetFmlaRule.isFinitary_iff (r : SetFmlaRule L P) :
    r.IsFinitary ↔ r.premises.Finite := Iff.rfl

/-- A $\textsc{Set-Fmla}$ Hilbert-style calculus specified by a collection of rule schemas. -/
@[ext]
structure SetFmlaCalculus (L : Language.{u, v}) (P : Type w) where
  /-- Rule schemas generating the calculus under all $L$-substitutions. -/
  schemas : Set (SetFmlaRule L P)

/-- Removing a single rule schema `r₀` from a $\textsc{Set-Fmla}$ calculus `H`. -/
def SetFmlaCalculus.erase (H : SetFmlaCalculus L P) (r₀ : SetFmlaRule L P) :
    SetFmlaCalculus L P where
  schemas := H.schemas \ {r₀}

/-- Membership characterization for `SetFmlaCalculus.erase`. -/
@[simp, grind =]
theorem SetFmlaCalculus.schemas_erase (H : SetFmlaCalculus L P) (r₀ : SetFmlaRule L P) :
    (H.erase r₀).schemas = H.schemas \ {r₀} := rfl

/-- Finitary-rules condition: every rule schema of `H` has a finite set of premises. -/
def SetFmlaCalculus.IsFinitary (H : SetFmlaCalculus L P) : Prop :=
  ∀ r ∈ H.schemas, r.IsFinitary

/-- Definitional expansion of `SetFmlaCalculus.IsFinitary`. -/
@[simp, grind =]
theorem SetFmlaCalculus.isFinitary_iff (H : SetFmlaCalculus L P) :
    H.IsFinitary ↔ ∀ r ∈ H.schemas, r.premises.Finite := Iff.rfl

/-- Substitution instances of all rule schemas of `H`. -/
def SetFmlaCalculus.instances (H : SetFmlaCalculus L P) : Set (SetFmlaRule L P) :=
  {s | ∃ r ∈ H.schemas, ∃ σ : P → L.Term P, s = r.subst σ}

/-- Membership characterization of `SetFmlaCalculus.instances`. -/
@[simp, grind =]
theorem SetFmlaCalculus.mem_instances_iff {H : SetFmlaCalculus L P} {s : SetFmlaRule L P} :
    s ∈ H.instances ↔ ∃ r ∈ H.schemas, ∃ σ : P → L.Term P, s = r.subst σ := Iff.rfl

/-- A $\textsc{Set-Fmla}$ calculus `H` is sound for a logical matrix `M` when every rule schema
of `H` holds in `M.setFmlaRel P`. -/
def SetFmlaCalculus.SoundForMatrix {A : Type*} [L.Structure A] [Nonempty A]
    (H : SetFmlaCalculus L P) (M : LogicalMatrix L A) : Prop :=
  ∀ r ∈ H.schemas, M.setFmlaRel P r.premises r.conclusion

/-- Definitional expansion of `SetFmlaCalculus.SoundForMatrix`. -/
@[simp, grind =]
theorem SetFmlaCalculus.soundForMatrix_iff {A : Type*} [L.Structure A] [Nonempty A]
    (H : SetFmlaCalculus L P) (M : LogicalMatrix L A) :
    H.SoundForMatrix M ↔ ∀ r ∈ H.schemas, M.setFmlaRel P r.premises r.conclusion := Iff.rfl

/-- Inductive derivability of a formula `φ` from hypotheses `Γ` in a $\textsc{Set-Fmla}$ calculus
`H`. -/
inductive SetFmlaDeriv (H : SetFmlaCalculus L P) (Γ : Set (L.Term P)) : L.Term P → Prop where
  /-- Hypothesis rule: any `φ ∈ Γ` is derivable from `Γ`. -/
  | hyp {φ : L.Term P} : φ ∈ Γ → SetFmlaDeriv H Γ φ
  /-- Rule schema application along an $L$-substitution `σ : P → L.Term P`. -/
  | rule {r : SetFmlaRule L P} (σ : P → L.Term P) :
      r ∈ H.schemas →
      (∀ γ ∈ r.premises, SetFmlaDeriv H Γ (γ.subst σ)) →
      SetFmlaDeriv H Γ (r.conclusion.subst σ)

/-- The $\textsc{Set-Fmla}$ consequence relation $\vdash_H$ induced by a calculus `H`. -/
def SetFmlaProvable (H : SetFmlaCalculus L P) : SetFmlaRelation L P :=
  fun Γ φ ↦ SetFmlaDeriv H Γ φ

/-- Definitional characterization of `SetFmlaProvable`. -/
@[simp, grind =]
theorem setFmlaProvable_iff (H : SetFmlaCalculus L P) (Γ : Set (L.Term P)) (φ : L.Term P) :
    SetFmlaProvable H Γ φ ↔ SetFmlaDeriv H Γ φ := Iff.rfl

/-- Reflexivity `(R)` for `SetFmlaProvable H`. -/
theorem SetFmlaDeriv.refl (H : SetFmlaCalculus L P) {Γ : Set (L.Term P)} {φ : L.Term P}
    (h : φ ∈ Γ) : SetFmlaProvable H Γ φ :=
  SetFmlaDeriv.hyp h

/-- Direct rule application along the identity substitution `Term.var`. -/
theorem SetFmlaDeriv.rule_base {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {r : SetFmlaRule L P} (hr : r ∈ H.schemas)
    (hpre : ∀ γ ∈ r.premises, SetFmlaProvable H Γ γ) :
    SetFmlaProvable H Γ r.conclusion := by
  rw [setFmlaProvable_iff, ← Term.subst_var r.conclusion]
  exact SetFmlaDeriv.rule Term.var hr fun γ hγ ↦ by
    simpa only [Term.subst_var, ← setFmlaProvable_iff] using hpre γ hγ

/-- Monotonicity `(M)` for `SetFmlaProvable H`. -/
theorem SetFmlaDeriv.mono {H : SetFmlaCalculus L P} {Γ Γ' : Set (L.Term P)} {φ : L.Term P}
    (hd : SetFmlaProvable H Γ φ) (hsub : Γ ⊆ Γ') : SetFmlaProvable H Γ' φ := by
  rw [setFmlaProvable_iff] at hd ⊢
  induction hd with
  | hyp h => exact SetFmlaDeriv.hyp (hsub h)
  | rule σ hr _ ih => exact SetFmlaDeriv.rule σ hr ih

/-- Monotonicity of `SetFmlaProvable` with respect to calculus inclusion
`H₁.schemas ⊆ H₂.schemas`. -/
theorem SetFmlaDeriv.mono_calculus {H₁ H₂ : SetFmlaCalculus L P}
    (hsub : H₁.schemas ⊆ H₂.schemas) {Γ : Set (L.Term P)} {φ : L.Term P}
    (hd : SetFmlaProvable H₁ Γ φ) : SetFmlaProvable H₂ Γ φ := by
  rw [setFmlaProvable_iff] at hd ⊢
  induction hd with
  | hyp h => exact SetFmlaDeriv.hyp h
  | rule σ hr _ ih => exact SetFmlaDeriv.rule σ (hsub hr) ih

/-- Transitivity (Cut) `(T)` for `SetFmlaProvable H`. -/
theorem SetFmlaDeriv.cut {H : SetFmlaCalculus L P} {Γ Δ : Set (L.Term P)} {φ : L.Term P}
    (hΔ : SetFmlaProvable H Δ φ) (hΓ : ∀ ψ ∈ Δ, SetFmlaProvable H Γ ψ) :
    SetFmlaProvable H Γ φ := by
  rw [setFmlaProvable_iff] at hΔ
  induction hΔ with
  | hyp h => exact hΓ _ h
  | rule σ hr _ ih => exact SetFmlaDeriv.rule σ hr ih

/-- Single-formula Cut for `SetFmlaProvable H`. -/
theorem SetFmlaDeriv.cut_one {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)} {ψ φ : L.Term P}
    (hψ : SetFmlaProvable H Γ ψ) (hφ : SetFmlaProvable H (insert ψ Γ) φ) :
    SetFmlaProvable H Γ φ :=
  SetFmlaDeriv.cut hφ fun χ hχ ↦ by
    rcases Set.mem_insert_iff.mp hχ with rfl | hχΓ
    · exact hψ
    · exact SetFmlaDeriv.refl H hχΓ

/-- Substitution-invariance `(S)` for `SetFmlaProvable H`. -/
theorem SetFmlaDeriv.subst {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)} {φ : L.Term P}
    (τ : P → L.Term P) (hd : SetFmlaProvable H Γ φ) :
    SetFmlaProvable H ((fun ψ ↦ ψ.subst τ) '' Γ) (φ.subst τ) := by
  rw [setFmlaProvable_iff] at hd ⊢
  induction hd with
  | hyp h => exact SetFmlaDeriv.hyp ⟨_, h, rfl⟩
  | @rule r σ hr _ ih =>
    have heq : (r.conclusion.subst σ).subst τ = r.conclusion.subst (fun p ↦ (σ p).subst τ) :=
      Term.subst_subst r.conclusion σ τ
    rw [heq]
    refine SetFmlaDeriv.rule (fun p ↦ (σ p).subst τ) hr fun γ hγ ↦ ?_
    rw [← Term.subst_subst γ σ τ]
    exact ih γ hγ

/-- Soundness of `SetFmlaProvable H` with respect to any matrix `M` making `H` sound. -/
theorem SetFmlaCalculus.sound {A : Type*} [L.Structure A] [Nonempty A]
    {H : SetFmlaCalculus L P} {M : LogicalMatrix L A} (hsound : H.SoundForMatrix M)
    {Γ : Set (L.Term P)} {φ : L.Term P} (hd : SetFmlaProvable H Γ φ) :
    M.setFmlaRel P Γ φ := by
  rw [setFmlaProvable_iff] at hd
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v hv
  induction hd with
  | hyp h => exact hv _ h
  | @rule r σ hr _ ih =>
    have hM := hsound r hr
    rw [← M.setSetCompanion_setSetRel, setSetCompanion_iff] at hM
    have hMinst := M.setSetRel_subst σ hM
    rw [LogicalMatrix.setSetRel_iff] at hMinst
    simp only [Set.image_singleton, Set.mem_singleton_iff, exists_eq_left] at hMinst
    exact hMinst v fun χ hχ ↦ by
      rcases hχ with ⟨γ, hγ, rfl⟩
      exact ih γ hγ

/-- Finitariness `(F)` for `SetFmlaProvable H` when every rule schema of `H` has finite premises.
-/
theorem SetFmlaDeriv.finitary {H : SetFmlaCalculus L P} (hfin : H.IsFinitary)
    {Γ : Set (L.Term P)} {φ : L.Term P} (hd : SetFmlaProvable H Γ φ) :
    ∃ Γ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ SetFmlaProvable H ↑Γ₀ φ := by
  classical
  rw [setFmlaProvable_iff] at hd
  induction hd with
  | @hyp φ h => exact ⟨{φ}, by simpa using h, SetFmlaDeriv.refl H (Finset.mem_singleton_self φ)⟩
  | @rule r σ hr _ ih =>
    have hrfin : r.premises.Finite := hfin r hr
    let premFin : Finset (L.Term P) := hrfin.toFinset
    choose f hfsub hfprov using fun γ : premFin ↦ ih γ.val (hrfin.mem_toFinset.mp γ.property)
    let Γ₀ : Finset (L.Term P) := Finset.univ.biUnion f
    refine ⟨Γ₀, ?_, ?_⟩
    · intro χ hχ
      simp only [Γ₀, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.mem_iUnion] at hχ
      rcases hχ with ⟨γ, _, hγ⟩
      exact hfsub γ hγ
    · refine SetFmlaDeriv.rule σ hr fun γ hγ ↦ ?_
      have hmem : γ ∈ premFin := hrfin.mem_toFinset.mpr hγ
      exact SetFmlaDeriv.mono (hfprov ⟨γ, hmem⟩)
        (Finset.subset_biUnion_of_mem f (Finset.mem_univ (⟨γ, hmem⟩ : premFin)))

/-- Every finitary $\textsc{Set-Fmla}$ calculus induces a Tarskian $\textsc{Set-Fmla}$ logic. -/
theorem SetFmlaCalculus.isSetFmlaLogic {H : SetFmlaCalculus L P} (hfin : H.IsFinitary) :
    IsSetFmlaLogic (SetFmlaProvable H) where
  refl _ _ h := SetFmlaDeriv.refl H h
  mono _ _ _ h hsub := SetFmlaDeriv.mono h hsub
  trans _ _ _ hΔ hΓ := SetFmlaDeriv.cut hΔ hΓ
  subst_invariance _ _ σ h := SetFmlaDeriv.subst σ h
  finitary _ _ h := SetFmlaDeriv.finitary hfin h

/-- Annotated proof step in a finite linear $\textsc{Set-Fmla}$ derivation sequence: either a
premise lookup (`hyp φ`) or an application of rule schema `r` with substitution `σ`. -/
inductive SetFmlaStep (L : Language.{u, v}) (P : Type w) : Type (max u w) where
  /-- Premise assumption step introducing `φ ∈ Γ`. -/
  | hyp (φ : L.Term P) : SetFmlaStep L P
  /-- Rule application step inferring `r.conclusion.subst σ`. -/
  | rule (r : SetFmlaRule L P) (σ : P → L.Term P) : SetFmlaStep L P

/-- The formula produced by a single `SetFmlaStep`. -/
def SetFmlaStep.formula : SetFmlaStep L P → L.Term P
  | .hyp φ => φ
  | .rule r σ => r.conclusion.subst σ

/-- Definitional expansion of `SetFmlaStep.formula`. -/
theorem SetFmlaStep.formula_def (s : SetFmlaStep L P) :
    s.formula = match s with | .hyp φ => φ | .rule r σ => r.conclusion.subst σ := by
  cases s <;> rfl

/-- Formula of a hypothesis step. -/
@[simp, grind =]
theorem SetFmlaStep.formula_hyp (φ : L.Term P) :
    (SetFmlaStep.hyp (L := L) φ).formula = φ := rfl

/-- Formula of a rule step. -/
@[simp, grind =]
theorem SetFmlaStep.formula_rule (r : SetFmlaRule L P) (σ : P → L.Term P) :
    (SetFmlaStep.rule r σ).formula = r.conclusion.subst σ := rfl

/-- Predicate asserting that `s` applies rule schema `r₀`. -/
def SetFmlaStep.UsesRule (r₀ : SetFmlaRule L P) : SetFmlaStep L P → Prop
  | .hyp _ => False
  | .rule r _ => r = r₀

/-- Characterization of `SetFmlaStep.UsesRule` on hypothesis steps. -/
@[simp, grind =]
theorem SetFmlaStep.usesRule_hyp (r₀ : SetFmlaRule L P) (φ : L.Term P) :
    (SetFmlaStep.hyp φ).UsesRule r₀ ↔ False := Iff.rfl

/-- Characterization of `SetFmlaStep.UsesRule` on rule steps. -/
@[simp, grind =]
theorem SetFmlaStep.usesRule_rule (r₀ r : SetFmlaRule L P) (σ : P → L.Term P) :
    (SetFmlaStep.rule r σ).UsesRule r₀ ↔ r = r₀ := Iff.rfl

/-- Validity of a finite linear sequence of annotated proof steps `seq` from premises `Γ` in a
$\textsc{Set-Fmla}$ calculus `H`. -/
def SetFmlaSeqValid (H : SetFmlaCalculus L P) (Γ : Set (L.Term P))
    (seq : List (SetFmlaStep L P)) : Prop :=
  ∀ (i : ℕ) (hi : i < seq.length), match seq[i] with
    | .hyp φ => φ ∈ Γ
    | .rule r σ =>
        r ∈ H.schemas ∧
          ∀ γ ∈ r.premises, ∃ (j : ℕ) (hj : j < i),
            (seq[j]'(Nat.lt_trans hj hi)).formula = γ.subst σ

/-- Definitional expansion of `SetFmlaSeqValid`. -/
theorem setFmlaSeqValid_def (H : SetFmlaCalculus L P) (Γ : Set (L.Term P))
    (seq : List (SetFmlaStep L P)) :
    SetFmlaSeqValid H Γ seq =
      ∀ (i : ℕ) (hi : i < seq.length), match seq[i] with
        | .hyp φ => φ ∈ Γ
        | .rule r σ =>
            r ∈ H.schemas ∧
              ∀ γ ∈ r.premises, ∃ (j : ℕ) (hj : j < i),
                (seq[j]'(Nat.lt_trans hj hi)).formula = γ.subst σ :=
  rfl

/-- Empty step sequence is valid. -/
@[simp]
theorem setFmlaSeqValid_nil (H : SetFmlaCalculus L P) (Γ : Set (L.Term P)) :
    SetFmlaSeqValid H Γ [] := fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)

/-- Monotonicity of `SetFmlaSeqValid` under hypothesis enlargement. -/
theorem SetFmlaSeqValid.mono {H : SetFmlaCalculus L P} {Γ Γ' : Set (L.Term P)}
    {seq : List (SetFmlaStep L P)} (hsub : Γ ⊆ Γ') (hs : SetFmlaSeqValid H Γ seq) :
    SetFmlaSeqValid H Γ' seq := by
  intro i hi
  have hsi := hs i hi
  cases hstep : seq[i] with
  | hyp φ =>
    rw [hstep] at hsi
    exact hsub hsi
  | rule r σ =>
    rw [hstep] at hsi
    exact hsi

/-- A valid sequence in `H` that never applies rule `r₀` is valid in `H.erase r₀`. -/
theorem SetFmlaSeqValid.erase_of_not_usesRule {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {seq : List (SetFmlaStep L P)} {r₀ : SetFmlaRule L P}
    (hs : SetFmlaSeqValid H Γ seq) (hn : ∀ s ∈ seq, ¬ s.UsesRule r₀) :
    SetFmlaSeqValid (H.erase r₀) Γ seq := by
  intro i hi
  have hsi := hs i hi
  cases hstep : seq[i] with
  | hyp φ =>
    rw [hstep] at hsi
    exact hsi
  | rule r σ =>
    rw [hstep] at hsi
    refine ⟨⟨hsi.1, ?_⟩, hsi.2⟩
    intro heq
    have hmem : SetFmlaStep.rule r σ ∈ seq := hstep ▸ List.getElem_mem hi
    exact hn _ hmem (heq ▸ rfl)

/-- Prefix of a valid `SetFmlaSeqValid` sequence remains valid. -/
theorem SetFmlaSeqValid.take {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {seq : List (SetFmlaStep L P)} (hs : SetFmlaSeqValid H Γ seq) (k : ℕ) :
    SetFmlaSeqValid H Γ (seq.take k) := by
  intro i hi
  have hik : i < seq.length := Nat.lt_of_lt_of_le hi (List.length_take_le' k seq)
  have hlt : i < k := Nat.lt_of_lt_of_le hi (List.length_take_le k seq)
  rw [List.getElem_take]
  have hsi := hs i hik
  cases hstep : seq[i] with
  | hyp φ =>
    rw [hstep] at hsi
    exact hsi
  | rule r σ =>
    rw [hstep] at hsi
    refine ⟨hsi.1, fun γ hγ ↦ ?_⟩
    rcases hsi.2 γ hγ with ⟨j, hji, hj⟩
    refine ⟨j, hji, ?_⟩
    simpa only [List.getElem_take] using hj

/-- Concatenation of two valid `SetFmlaSeqValid` sequences remains valid. -/
theorem SetFmlaSeqValid.append {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {seq₁ seq₂ : List (SetFmlaStep L P)}
    (h₁ : SetFmlaSeqValid H Γ seq₁) (h₂ : SetFmlaSeqValid H Γ seq₂) :
    SetFmlaSeqValid H Γ (seq₁ ++ seq₂) := by
  intro i hi
  by_cases hi1 : i < seq₁.length
  · rw [List.getElem_append_left hi1]
    have hstep₁ := h₁ i hi1
    cases hstep : seq₁[i] with
    | hyp φ =>
      rw [hstep] at hstep₁
      exact hstep₁
    | rule r σ =>
      rw [hstep] at hstep₁
      refine ⟨hstep₁.1, fun γ hγ ↦ ?_⟩
      rcases hstep₁.2 γ hγ with ⟨j, hji, hj⟩
      exact ⟨j, hji, by
        simpa only [List.getElem_append_left (Nat.lt_trans hji hi1)] using hj⟩
  · have hle : seq₁.length ≤ i := Nat.le_of_not_lt hi1
    have hidx : i - seq₁.length < seq₂.length := by
      simp only [List.length_append] at hi
      omega
    rw [List.getElem_append_right hle]
    have hstep₂ := h₂ (i - seq₁.length) hidx
    cases hstep : seq₂[i - seq₁.length] with
    | hyp φ =>
      rw [hstep] at hstep₂
      exact hstep₂
    | rule r σ =>
      rw [hstep] at hstep₂
      refine ⟨hstep₂.1, fun γ hγ ↦ ?_⟩
      rcases hstep₂.2 γ hγ with ⟨j, hji, hj⟩
      refine ⟨seq₁.length + j, by omega, ?_⟩
      simpa only [List.getElem_append_right (Nat.le_add_right seq₁.length j),
        Nat.add_sub_cancel_left] using hj

/-- Appending one justified rule step whose premises already occur in `seq` preserves
`SetFmlaSeqValid`. -/
theorem SetFmlaSeqValid.concat_rule {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {seq : List (SetFmlaStep L P)} (hs : SetFmlaSeqValid H Γ seq)
    {r : SetFmlaRule L P} (hr : r ∈ H.schemas) (σ : P → L.Term P)
    (hpre : ∀ γ ∈ r.premises, ∃ s ∈ seq, s.formula = γ.subst σ) :
    SetFmlaSeqValid H Γ (seq ++ [SetFmlaStep.rule r σ]) := by
  intro i hi
  by_cases hi1 : i < seq.length
  · rw [List.getElem_append_left hi1]
    have hstep₁ := hs i hi1
    cases hstep : seq[i] with
    | hyp φ =>
      rw [hstep] at hstep₁
      exact hstep₁
    | rule r' σ' =>
      rw [hstep] at hstep₁
      refine ⟨hstep₁.1, fun γ hγ ↦ ?_⟩
      rcases hstep₁.2 γ hγ with ⟨j, hji, hj⟩
      exact ⟨j, hji, by
        simpa only [List.getElem_append_left (Nat.lt_trans hji hi1)] using hj⟩
  · have hle : seq.length ≤ i := Nat.le_of_not_lt hi1
    have heq : i = seq.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    have hget : (seq ++ [SetFmlaStep.rule r σ])[i] = SetFmlaStep.rule r σ := by
      rw [List.getElem_append_right hle]
      simp [heq]
    rw [hget]
    refine ⟨hr, fun γ hγ ↦ ?_⟩
    rcases hpre γ hγ with ⟨s, hsseq, hsf⟩
    obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hsseq
    refine ⟨j, by omega, ?_⟩
    rw [List.getElem_append_left hj, hjs, hsf]

/-- Every formula appearing in a valid `SetFmlaSeqValid H Γ seq` is inductively derivable in
`SetFmlaProvable H Γ`. -/
theorem setFmlaSeqValid_to_provable {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {seq : List (SetFmlaStep L P)} (hs : SetFmlaSeqValid H Γ seq) :
    ∀ (i : ℕ) (hi : i < seq.length), SetFmlaProvable H Γ seq[i].formula := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hstep := hs n hn
    cases hcur : seq[n] with
    | hyp φ =>
      rw [hcur] at hstep
      simp only [SetFmlaStep.formula_hyp]
      exact SetFmlaDeriv.refl H hstep
    | rule r σ =>
      rw [hcur] at hstep
      simp only [SetFmlaStep.formula_rule]
      refine SetFmlaDeriv.rule σ hstep.1 fun γ hγ ↦ ?_
      rcases hstep.2 γ hγ with ⟨j, hjn, hj⟩
      rw [← hj]
      exact ih j hjn (Nat.lt_trans hjn hn)

/-- Inductive provability `SetFmlaProvable H Γ φ` agrees with existence of a valid finite
sequence `SetFmlaSeqValid H Γ seq` containing `φ` whenever `H.IsFinitary`. -/
theorem setFmlaProvable_iff_exists_seq {H : SetFmlaCalculus L P} (hfin : H.IsFinitary)
    {Γ : Set (L.Term P)} {φ : L.Term P} :
    SetFmlaProvable H Γ φ ↔
      ∃ seq : List (SetFmlaStep L P),
        SetFmlaSeqValid H Γ seq ∧ ∃ s ∈ seq, s.formula = φ := by
  classical
  constructor
  · intro hd
    rw [setFmlaProvable_iff] at hd
    induction hd with
    | @hyp ψ h =>
      refine ⟨[SetFmlaStep.hyp ψ], ?_, SetFmlaStep.hyp ψ, List.mem_singleton_self _, rfl⟩
      intro i hi
      simp only [List.length_singleton] at hi
      have hzero : i = 0 := Nat.lt_one_iff.mp hi
      subst hzero
      exact h
    | @rule r σ hr _ ih =>
      have hrfin : r.premises.Finite := hfin r hr
      let premList : List (L.Term P) := hrfin.toFinset.toList
      have hlist : ∀ l : List (L.Term P),
          (∀ γ ∈ l, ∃ seq, SetFmlaSeqValid H Γ seq ∧ ∃ s ∈ seq, s.formula = γ.subst σ) →
          ∃ seq, SetFmlaSeqValid H Γ seq ∧
            ∀ γ ∈ l, ∃ s ∈ seq, s.formula = γ.subst σ := by
        intro l hl
        induction l with
        | nil => exact ⟨[], setFmlaSeqValid_nil H Γ, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
        | cons a l ihL =>
          rcases hl a List.mem_cons_self with ⟨sa, hsa, hsa_mem⟩
          rcases ihL (fun γ hγ ↦ hl γ (List.mem_cons_of_mem a hγ)) with ⟨sl, hsl, hsl_mem⟩
          refine ⟨sa ++ sl, hsa.append hsl, fun γ hγ ↦ ?_⟩
          rcases List.mem_cons.mp hγ with rfl | hγl
          · rcases hsa_mem with ⟨s, hs_in, hs_eq⟩
            exact ⟨s, List.mem_append_left sl hs_in, hs_eq⟩
          · rcases hsl_mem γ hγl with ⟨s, hs_in, hs_eq⟩
            exact ⟨s, List.mem_append_right sa hs_in, hs_eq⟩
      obtain ⟨seq₀, hseq₀, hpre⟩ := hlist premList fun γ hγ ↦
        ih γ (hrfin.mem_toFinset.mp (Finset.mem_toList.mp hγ))
      refine ⟨seq₀ ++ [SetFmlaStep.rule r σ],
        hseq₀.concat_rule hr σ fun γ hγ ↦
          hpre γ (Finset.mem_toList.mpr (hrfin.mem_toFinset.mpr hγ)),
        SetFmlaStep.rule r σ, by simp, rfl⟩
  · rintro ⟨seq, hvalid, s, hsmem, rfl⟩
    obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp hsmem
    have hprov := setFmlaSeqValid_to_provable hvalid i hi
    simpa only [his] using hprov

/-- Splitting lemma for the first application of a rule `r₀` in a valid sequence `seq`:
either `seq` never uses `r₀` (and hence is valid in `H.erase r₀`), or there exists a first
step `k` applying `r₀` whose premises are already proved in the `r₀`-free prefix `seq.take k`.
-/
theorem SetFmlaSeqValid.split_first_usesRule {H : SetFmlaCalculus L P} {Γ : Set (L.Term P)}
    {seq : List (SetFmlaStep L P)} (hs : SetFmlaSeqValid H Γ seq) (r₀ : SetFmlaRule L P) :
    (SetFmlaSeqValid (H.erase r₀) Γ seq) ∨
      ∃ (k : Fin seq.length) (σ : P → L.Term P),
        seq[k.val] = SetFmlaStep.rule r₀ σ ∧
        SetFmlaSeqValid (H.erase r₀) Γ (seq.take k.val) ∧
        ∀ γ ∈ r₀.premises, SetFmlaProvable (H.erase r₀) Γ (γ.subst σ) := by
  classical
  by_cases hall : ∀ s ∈ seq, ¬ s.UsesRule r₀
  · exact Or.inl (hs.erase_of_not_usesRule hall)
  · push Not at hall
    have hex : ∃ n, ∃ h : n < seq.length, seq[n].UsesRule r₀ := by
      rcases hall with ⟨s, hsmem, hsuse⟩
      obtain ⟨n, hn, hns⟩ := List.mem_iff_getElem.mp hsmem
      exact ⟨n, hn, hns ▸ hsuse⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hk_lt : k < seq.length := hk_spec.1
    have hk_use : seq[k].UsesRule r₀ := hk_spec.2
    cases hstep : seq[k] with
    | hyp φ =>
      rw [hstep] at hk_use
      exact False.elim hk_use
    | rule r σ =>
      rw [hstep] at hk_use
      subst hk_use
      have hprefix_not : ∀ s ∈ seq.take k, ¬ s.UsesRule r := by
        intro s hsmem huse
        obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hsmem
        have hjlen : j < k := Nat.lt_of_lt_of_le hj (List.length_take_le k seq)
        have hjseq : j < seq.length := lt_trans hjlen hk_lt
        have hget : seq[j] = s := by
          simpa only [List.getElem_take] using hjs
        exact Nat.find_min hex hjlen ⟨hjseq, hget ▸ huse⟩
      have htake_valid : SetFmlaSeqValid (H.erase r) Γ (seq.take k) :=
        (hs.take k).erase_of_not_usesRule hprefix_not
      refine Or.inr ⟨⟨k, hk_lt⟩, σ, hstep, htake_valid, fun γ hγ ↦ ?_⟩
      have hk_step := hs k hk_lt
      rw [hstep] at hk_step
      rcases hk_step.2 γ hγ with ⟨j, hjk, hj⟩
      have hj_take : j < (seq.take k).length := by
        rw [List.length_take]
        exact lt_min hjk (lt_trans hjk hk_lt)
      have hprov := setFmlaSeqValid_to_provable htake_valid j hj_take
      simpa only [List.getElem_take, hj] using hprov

end SetFmlaCalculi

/-! ### Multiple-Conclusion (Set-Set) Rules, Calculi, Branching Trees, and Analyticity -/

section SetSetCalculi

/-- A $\textsc{Set-Set}$ rule schema $(\Gamma, \Delta)$ over `L.Term P`. -/
@[ext]
structure SetSetRule (L : Language.{u, v}) (P : Type w) where
  /-- Antecedent (premise) schema set $\Gamma \subseteq L.\mathrm{Term}\,P$. -/
  premises : Set (L.Term P)
  /-- Succedent (conclusion) schema set $\Delta \subseteq L.\mathrm{Term}\,P$. -/
  conclusions : Set (L.Term P)

variable {L : Language.{u, v}} {P : Type w}

/-- Substitution instance of a $\textsc{Set-Set}$ rule schema along `σ : P → L.Term P`. -/
def SetSetRule.subst (σ : P → L.Term P) (r : SetSetRule L P) : SetSetRule L P where
  premises := (fun φ ↦ φ.subst σ) '' r.premises
  conclusions := (fun φ ↦ φ.subst σ) '' r.conclusions

/-- Definitional expansion of `SetSetRule.subst`. -/
theorem SetSetRule.subst_def (σ : P → L.Term P) (r : SetSetRule L P) :
    r.subst σ =
      ⟨(fun φ ↦ φ.subst σ) '' r.premises, (fun φ ↦ φ.subst σ) '' r.conclusions⟩ := rfl

/-- Premises of a substituted $\textsc{Set-Set}$ rule. -/
@[simp, grind =]
theorem SetSetRule.subst_premises (σ : P → L.Term P) (r : SetSetRule L P) :
    (r.subst σ).premises = (fun φ ↦ φ.subst σ) '' r.premises := rfl

/-- Conclusions of a substituted $\textsc{Set-Set}$ rule. -/
@[simp, grind =]
theorem SetSetRule.subst_conclusions (σ : P → L.Term P) (r : SetSetRule L P) :
    (r.subst σ).conclusions = (fun φ ↦ φ.subst σ) '' r.conclusions := rfl

/-- Finitariness predicate for a $\textsc{Set-Set}$ rule schema: both premise and conclusion sets
are finite. -/
def SetSetRule.IsFinitary (r : SetSetRule L P) : Prop :=
  r.premises.Finite ∧ r.conclusions.Finite

/-- Definitional expansion of `SetSetRule.IsFinitary`. -/
@[simp, grind =]
theorem SetSetRule.isFinitary_iff (r : SetSetRule L P) :
    r.IsFinitary ↔ r.premises.Finite ∧ r.conclusions.Finite := Iff.rfl

/-- A $\textsc{Set-Set}$ Hilbert-style calculus specified by a collection of rule schemas. -/
@[ext]
structure SetSetCalculus (L : Language.{u, v}) (P : Type w) where
  /-- Rule schemas generating the $\textsc{Set-Set}$ calculus under all $L$-substitutions. -/
  schemas : Set (SetSetRule L P)

/-- Finitary-rules condition: every schema in `R` has finite premise and conclusion sets. -/
def SetSetCalculus.IsFinitary (R : SetSetCalculus L P) : Prop :=
  ∀ r ∈ R.schemas, r.IsFinitary

/-- Definitional expansion of `SetSetCalculus.IsFinitary`. -/
@[simp, grind =]
theorem SetSetCalculus.isFinitary_iff (R : SetSetCalculus L P) :
    R.IsFinitary ↔ ∀ r ∈ R.schemas, r.premises.Finite ∧ r.conclusions.Finite := Iff.rfl

/-- A $\textsc{Set-Set}$ calculus `R` is sound for a logical matrix `M` when every rule schema of
`R` holds in `M.setSetRel P`. -/
def SetSetCalculus.SoundForMatrix {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) : Prop :=
  ∀ r ∈ R.schemas, M.setSetRel P r.premises r.conclusions

/-- Definitional expansion of `SetSetCalculus.SoundForMatrix`. -/
@[simp, grind =]
theorem SetSetCalculus.soundForMatrix_iff {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) :
    R.SoundForMatrix M ↔ ∀ r ∈ R.schemas, M.setSetRel P r.premises r.conclusions := Iff.rfl

/-- Rooted branching derivation trees for a $\textsc{Set-Set}$ calculus `R`, whose introduced
conclusion formulas are constrained to lie in a formula set `S : Set (L.Term P)`. Rules with
empty `conclusions` produce discontinuation leaves `★` closing the branch for any goal `Δ`. -/
inductive SetSetDerivIn (R : SetSetCalculus L P) (S : Set (L.Term P)) :
    Set (L.Term P) → Set (L.Term P) → Type (max u w) where
  /-- Leaf closed by overlap: `(Γ ∩ Δ).Nonempty`. -/
  | overlap {Γ Δ : Set (L.Term P)} :
      (Γ ∩ Δ).Nonempty → SetSetDerivIn R S Γ Δ
  /-- Internal rule expansion node (or `★` discontinuation when `r.conclusions = ∅`). -/
  | step {Γ Δ : Set (L.Term P)} (r : SetSetRule L P) (σ : P → L.Term P) :
      r ∈ R.schemas →
      (∀ γ ∈ r.premises, γ.subst σ ∈ Γ) →
      (∀ δ ∈ r.conclusions, δ.subst σ ∈ S) →
      (∀ δ ∈ r.conclusions, SetSetDerivIn R S (insert (δ.subst σ) Γ) Δ) →
      SetSetDerivIn R S Γ Δ

/-- Convenience constructor for a `★` discontinuation leaf applying a schema `r` with empty
succedent. -/
def SetSetDerivIn.discont {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    (r : SetSetRule L P) (σ : P → L.Term P) (hr : r ∈ R.schemas)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ Γ) (hempty : r.conclusions = ∅) :
    SetSetDerivIn R S Γ Δ :=
  SetSetDerivIn.step r σ hr hpre
    (fun _ h ↦ False.elim (by rw [hempty] at h; exact Set.notMem_empty _ h))
    (fun _ h ↦ False.elim (by rw [hempty] at h; exact Set.notMem_empty _ h))

/-- Convenience constructor for applying a $\textsc{Set-Set}$ rule without substitution
(`σ = Term.var`). -/
def SetSetDerivIn.stepBase {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    (r : SetSetRule L P) (hr : r ∈ R.schemas)
    (hpre : ∀ γ ∈ r.premises, γ ∈ Γ)
    (hS : ∀ δ ∈ r.conclusions, δ ∈ S)
    (hchild : ∀ δ ∈ r.conclusions, SetSetDerivIn R S (insert δ Γ) Δ) :
    SetSetDerivIn R S Γ Δ :=
  SetSetDerivIn.step r Term.var hr
    (fun γ hγ ↦ by simpa only [Term.subst_var] using hpre γ hγ)
    (fun δ hδ ↦ by simpa only [Term.subst_var] using hS δ hδ)
    (fun δ hδ ↦ by simpa only [Term.subst_var] using hchild δ hδ)

/-- Weakening of ambient bound `S`, antecedent `Γ`, and succedent `Δ` on `SetSetDerivIn`. -/
def SetSetDerivIn.weaken {R : SetSetCalculus L P} {S S' Γ Γ' Δ Δ' : Set (L.Term P)}
    (hS : S ⊆ S') (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    SetSetDerivIn R S Γ Δ → SetSetDerivIn R S' Γ' Δ'
  | .overlap h =>
    .overlap (let ⟨φ, hφΓ, hφΔ⟩ := h; ⟨φ, hΓ hφΓ, hΔ hφΔ⟩)
  | .step r σ hr hpre hsub children =>
    .step r σ hr (fun γ hγ ↦ hΓ (hpre γ hγ)) (fun δ hδ ↦ hS (hsub δ hδ))
      fun δ hδ ↦ (children δ hδ).weaken hS (Set.insert_subset_insert hΓ) hΔ

/-- Transport of `SetSetDerivIn` along calculus inclusion `R₁.schemas ⊆ R₂.schemas`. -/
def SetSetDerivIn.monoCalculus {R₁ R₂ : SetSetCalculus L P} {S : Set (L.Term P)}
    (hsub : R₁.schemas ⊆ R₂.schemas) :
    ∀ {Γ Δ : Set (L.Term P)}, SetSetDerivIn R₁ S Γ Δ → SetSetDerivIn R₂ S Γ Δ
  | _, _, .overlap h => .overlap h
  | _, _, .step r σ hr hpre hS children =>
    .step r σ (hsub hr) hpre hS fun δ hδ ↦ (children δ hδ).monoCalculus hsub

/-- Auxiliary recursion for `SetSetDerivIn.cut` generalizing `insert χ Δ` to an arbitrary `Δ'`
equal to `insert χ Δ`. -/
noncomputable def SetSetDerivIn.cutAux {R : SetSetCalculus L P} {S : Set (L.Term P)}
    {χ : L.Term P} :
    ∀ {Γ Δ' : Set (L.Term P)}, SetSetDerivIn R S Γ Δ' →
      ∀ {Δ : Set (L.Term P)}, Δ' = insert χ Δ →
        SetSetDerivIn R S (insert χ Γ) Δ → SetSetDerivIn R S Γ Δ
  | Γ, _, .overlap h, Δ, hΔ, dL => by
    classical
    by_cases hov : (Γ ∩ Δ).Nonempty
    · exact .overlap hov
    · have hχΓ : χ ∈ Γ := by
        rcases h with ⟨φ, hφΓ, hφΔ⟩
        rw [hΔ] at hφΔ
        rcases Set.mem_insert_iff.mp hφΔ with rfl | hφΔ'
        · exact hφΓ
        · exact False.elim (hov ⟨φ, hφΓ, hφΔ'⟩)
      exact dL.weaken Set.Subset.rfl (Set.insert_eq_of_mem hχΓ).subset Set.Subset.rfl
  | _, _, .step r σ hr hpre hS children, _, hΔ, dL =>
    .step r σ hr hpre hS fun δ hδ ↦
      (children δ hδ).cutAux hΔ
        (dL.weaken Set.Subset.rfl (Set.insert_subset_insert (Set.subset_insert _ _))
          Set.Subset.rfl)

/-- Constructive tree-grafting single-formula Cut inside `S`: if `Γ ▷^S χ, Δ` and
`Γ, χ ▷^S Δ`, then `Γ ▷^S Δ`. -/
noncomputable def SetSetDerivIn.cut {R : SetSetCalculus L P} {S : Set (L.Term P)} {χ : L.Term P}
    {Γ Δ : Set (L.Term P)}
    (dR : SetSetDerivIn R S Γ (insert χ Δ))
    (dL : SetSetDerivIn R S (insert χ Γ) Δ) :
    SetSetDerivIn R S Γ Δ :=
  dR.cutAux rfl dL

/-- Substitution functoriality for `SetSetDerivIn`. -/
def SetSetDerivIn.subst {R : SetSetCalculus L P} (τ : P → L.Term P)
    {S : Set (L.Term P)} :
    ∀ {Γ Δ : Set (L.Term P)},
      SetSetDerivIn R S Γ Δ →
      SetSetDerivIn R ((fun φ ↦ φ.subst τ) '' S)
        ((fun φ ↦ φ.subst τ) '' Γ) ((fun φ ↦ φ.subst τ) '' Δ)
  | _, _, .overlap h =>
    .overlap (let ⟨φ, hφΓ, hφΔ⟩ := h; ⟨φ.subst τ, ⟨φ, hφΓ, rfl⟩, ⟨φ, hφΔ, rfl⟩⟩)
  | Γ, _, .step r σ hr hpre hS children =>
    .step r (fun p ↦ (σ p).subst τ) hr
      (fun γ hγ ↦ by
        rw [← Term.subst_subst γ σ τ]
        exact ⟨γ.subst σ, hpre γ hγ, rfl⟩)
      (fun δ hδ ↦ by
        rw [← Term.subst_subst δ σ τ]
        exact ⟨δ.subst σ, hS δ hδ, rfl⟩)
      fun δ hδ ↦ by
        have hsub := (children δ hδ).subst τ
        have himg : (fun φ ↦ φ.subst τ) '' insert (δ.subst σ) Γ =
            insert (δ.subst fun p ↦ (σ p).subst τ) ((fun φ ↦ φ.subst τ) '' Γ) := by
          rw [Set.image_insert_eq, Term.subst_subst]
        rw [himg] at hsub
        exact hsub

/-- Bounded derivability relation $\Phi \rhd_R^S \Psi$ inside `S : Set (L.Term P)`. -/
def SetSetProvableIn (R : SetSetCalculus L P) (S : Set (L.Term P)) : SetSetRelation L P :=
  fun Γ Δ ↦ Nonempty (SetSetDerivIn R S Γ Δ)

/-- Definitional expansion of `SetSetProvableIn`. -/
@[simp, grind =]
theorem setSetProvableIn_iff (R : SetSetCalculus L P) (S Γ Δ : Set (L.Term P)) :
    SetSetProvableIn R S Γ Δ ↔ Nonempty (SetSetDerivIn R S Γ Δ) := Iff.rfl

/-- Unbounded $\textsc{Set-Set}$ consequence relation $\rhd_R$ induced by calculus `R`. -/
def SetSetProvable (R : SetSetCalculus L P) : SetSetRelation L P :=
  SetSetProvableIn R Set.univ

/-- Definitional expansion of `SetSetProvable`. -/
@[simp, grind =]
theorem setSetProvable_iff (R : SetSetCalculus L P) (Γ Δ : Set (L.Term P)) :
    SetSetProvable R Γ Δ ↔ Nonempty (SetSetDerivIn R Set.univ Γ Δ) := Iff.rfl

/-- Single-formula Cut on `SetSetProvableIn`. -/
theorem SetSetProvableIn.cut {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    {χ : L.Term P}
    (hL : SetSetProvableIn R S (insert χ Γ) Δ)
    (hR : SetSetProvableIn R S Γ (insert χ Δ)) :
    SetSetProvableIn R S Γ Δ :=
  let ⟨dL⟩ := hL
  let ⟨dR⟩ := hR
  ⟨dR.cut dL⟩

/-- $\Theta$-analyticity of a $\textsc{Set-Set}$ calculus `R` relative to unary separator formulas
`Θ : Set (L.Term Unit)`: every provable consecution `Γ ▷_R Δ` admits a derivation using only
formulas from `sepSubtermClosure Θ (Γ ∪ Δ)`. -/
def SetSetCalculus.IsThetaAnalytic (R : SetSetCalculus L P) (Θ : Set (L.Term Unit)) : Prop :=
  ∀ Γ Δ : Set (L.Term P),
    SetSetProvable R Γ Δ → SetSetProvableIn R (Term.sepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ

/-- Definitional expansion of `SetSetCalculus.IsThetaAnalytic`. -/
theorem SetSetCalculus.isThetaAnalytic_iff (R : SetSetCalculus L P)
    (Θ : Set (L.Term Unit)) :
    R.IsThetaAnalytic Θ ↔
      ∀ Γ Δ : Set (L.Term P),
        SetSetProvable R Γ Δ → SetSetProvableIn R (Term.sepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ :=
  Iff.rfl

/-- Plain analyticity ($\varnothing$-analyticity) of a $\textsc{Set-Set}$ calculus. -/
def SetSetCalculus.IsAnalytic (R : SetSetCalculus L P) : Prop :=
  R.IsThetaAnalytic ∅

/-- Definitional expansion of `SetSetCalculus.IsAnalytic`. -/
theorem SetSetCalculus.isAnalytic_iff (R : SetSetCalculus L P) :
    R.IsAnalytic ↔ R.IsThetaAnalytic ∅ := Iff.rfl

/-- Soundness of `SetSetDerivIn` with respect to any logical matrix making `R` sound. -/
theorem SetSetDerivIn.sound {A : Type*} [L.Structure A] [Nonempty A]
    {R : SetSetCalculus L P} {M : LogicalMatrix L A} (hsound : R.SoundForMatrix M)
    {S Γ Δ : Set (L.Term P)} (d : SetSetDerivIn R S Γ Δ) :
    M.setSetRel P Γ Δ := by
  induction d with
  | overlap h => exact M.setSetRel_overlap h
  | @step Γ Δ r σ hr hpre _ _ ih =>
    have hM := M.setSetRel_subst σ (hsound r hr)
    rw [LogicalMatrix.setSetRel_iff] at hM ⊢
    intro v hv
    obtain ⟨χ, hχ, hχD⟩ := hM v fun ξ hξ ↦ by
      rcases hξ with ⟨γ, hγ, rfl⟩
      exact hv (γ.subst σ) (hpre γ hγ)
    rcases hχ with ⟨δ, hδ, rfl⟩
    exact (LogicalMatrix.setSetRel_iff M).mp (ih δ hδ) v fun ψ hψ ↦ by
      rcases Set.mem_insert_iff.mp hψ with rfl | hψΓ
      · exact hχD
      · exact hv ψ hψΓ

/-- Soundness of `SetSetProvable R` with respect to a matrix `M`. -/
theorem SetSetCalculus.sound {A : Type*} [L.Structure A] [Nonempty A]
    {R : SetSetCalculus L P} {M : LogicalMatrix L A} (hsound : R.SoundForMatrix M)
    {Γ Δ : Set (L.Term P)} (h : SetSetProvable R Γ Δ) :
    M.setSetRel P Γ Δ :=
  let ⟨d⟩ := h
  d.sound hsound

private theorem SetSetDerivIn.nonempty_step {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    (r : SetSetRule L P) (σ : P → L.Term P) (hr : r ∈ R.schemas)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ Γ)
    (hS : ∀ δ ∈ r.conclusions, δ.subst σ ∈ S)
    (hchild : ∀ δ ∈ r.conclusions, Nonempty (SetSetDerivIn R S (insert (δ.subst σ) Γ) Δ)) :
    Nonempty (SetSetDerivIn R S Γ Δ) :=
  ⟨SetSetDerivIn.step r σ hr hpre hS fun δ hδ ↦ Classical.choice (hchild δ hδ)⟩

/-- Every bounded derivation in a finitary $\textsc{Set-Set}$ calculus uses only finite subsets
of its initial antecedent and succedent. -/
theorem SetSetDerivIn.finitary {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {S Γ Δ : Set (L.Term P)} (d : SetSetDerivIn R S Γ Δ) :
    ∃ Γ₀ Δ₀ : Finset (L.Term P),
      ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ Nonempty (SetSetDerivIn R S ↑Γ₀ ↑Δ₀) := by
  classical
  induction d with
  | @overlap Γ Δ h =>
    obtain ⟨φ, hφΓ, hφΔ⟩ := h
    exact ⟨{φ}, {φ}, by simpa using hφΓ, by simpa using hφΔ,
      ⟨SetSetDerivIn.overlap ⟨φ, Finset.mem_singleton_self φ, Finset.mem_singleton_self φ⟩⟩⟩
  | @step Γ Δ r σ hr hpre hS _ ih =>
    have hrfin := hfin r hr
    let premFin : Finset (L.Term P) := hrfin.1.toFinset
    let concFin : Finset (L.Term P) := hrfin.2.toFinset
    choose fΓ fΔ hfΓsub hfΔsub hfderiv using fun δ : concFin ↦
      ih δ.val (hrfin.2.mem_toFinset.mp δ.property)
    let Γ₀ : Finset (L.Term P) :=
      premFin.image (fun γ ↦ γ.subst σ) ∪
        Finset.univ.biUnion fun δ : concFin ↦ (fΓ δ).erase (δ.val.subst σ)
    let Δ₀ : Finset (L.Term P) :=
      Finset.univ.biUnion fun δ : concFin ↦ fΔ δ
    refine ⟨Γ₀, Δ₀, ?_, ?_, ?_⟩
    · intro φ hφ
      simp only [Γ₀, Finset.coe_union, Finset.coe_image, Finset.coe_biUnion,
        Finset.mem_coe, Finset.mem_univ, Set.mem_union, Set.mem_image, Set.mem_iUnion,
        Finset.mem_erase] at hφ
      rcases hφ with ⟨γ, hγ, rfl⟩ | ⟨δ, _, hne, hmem⟩
      · exact hpre γ (hrfin.1.mem_toFinset.mp hγ)
      · have hmem' := hfΓsub δ hmem
        exact (Set.mem_insert_iff.mp hmem').resolve_left hne
    · intro φ hφ
      simp only [Δ₀, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.mem_iUnion] at hφ
      rcases hφ with ⟨δ, _, hmem⟩
      exact hfΔsub δ hmem
    · refine SetSetDerivIn.nonempty_step r σ hr (fun γ hγ ↦ ?_) hS fun δ hδ ↦ ?_
      · simp only [Γ₀, Finset.coe_union, Finset.coe_image, Finset.mem_coe,
          Set.mem_union, Set.mem_image]
        exact Or.inl ⟨γ, hrfin.1.mem_toFinset.mpr hγ, rfl⟩
      · have hmem : δ ∈ concFin := hrfin.2.mem_toFinset.mpr hδ
        obtain ⟨dδ⟩ := hfderiv ⟨δ, hmem⟩
        refine ⟨dδ.weaken Set.Subset.rfl ?_ ?_⟩
        · intro φ hφ
          by_cases heq : φ = δ.subst σ
          · exact heq ▸ Set.mem_insert _ _
          · refine Set.mem_insert_of_mem (δ.subst σ) ?_
            simp only [Γ₀, Finset.coe_union, Finset.coe_biUnion, Finset.mem_coe,
              Finset.mem_univ, Set.mem_union, Set.mem_iUnion, Finset.mem_erase]
            exact Or.inr ⟨⟨δ, hmem⟩, trivial, heq, hφ⟩
        · intro φ hφ
          simp only [Δ₀, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.mem_iUnion]
          exact ⟨⟨δ, hmem⟩, trivial, hφ⟩

/-- Applying a rule schema without substitution (`σ = Term.var`) in `SetSetProvable R`. -/
theorem SetSetProvable.rule_base {R : SetSetCalculus L P} {r : SetSetRule L P}
    (hr : r ∈ R.schemas) : SetSetProvable R r.premises r.conclusions :=
  ⟨SetSetDerivIn.stepBase r hr (fun _ h ↦ h) (fun _ _ ↦ trivial)
    fun δ hδ ↦ SetSetDerivIn.overlap ⟨δ, Set.mem_insert _ _, hδ⟩⟩

/-- Overlap `(O)` for `SetSetProvable R`. -/
theorem SetSetProvable.overlap {R : SetSetCalculus L P} {Γ Δ : Set (L.Term P)}
    (h : (Γ ∩ Δ).Nonempty) : SetSetProvable R Γ Δ :=
  ⟨SetSetDerivIn.overlap h⟩

/-- Dilution `(D)` for `SetSetProvable R`. -/
theorem SetSetProvable.dilution {R : SetSetCalculus L P} {Γ Γ' Δ Δ' : Set (L.Term P)}
    (hd : SetSetProvable R Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    SetSetProvable R Γ' Δ' :=
  let ⟨d⟩ := hd
  ⟨d.weaken Set.Subset.rfl hΓ hΔ⟩

/-- Substitution-invariance `(S)` for `SetSetProvable R`. -/
theorem SetSetProvable.subst {R : SetSetCalculus L P} {Γ Δ : Set (L.Term P)}
    (τ : P → L.Term P) (hd : SetSetProvable R Γ Δ) :
    SetSetProvable R ((fun φ ↦ φ.subst τ) '' Γ) ((fun φ ↦ φ.subst τ) '' Δ) :=
  let ⟨d⟩ := hd
  ⟨(d.subst τ).weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩

/-- Finitariness `(F)` for `SetSetProvable R` when `R.IsFinitary`. -/
theorem SetSetProvable.finitary {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {Γ Δ : Set (L.Term P)} (hd : SetSetProvable R Γ Δ) :
    ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ SetSetProvable R ↑Γ₀ ↑Δ₀ :=
  let ⟨d⟩ := hd
  d.finitary hfin

/-- Cut `(C)` for `SetSetProvable R` via Zorn's Lemma and finitariness whenever `R.IsFinitary`. -/
theorem SetSetProvable.cut {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {Γ Δ : Set (L.Term P)}
    (h : ∀ Λ : Set (L.Term P), SetSetProvable R (Λ ∪ Γ) (Δ ∪ Λᶜ)) :
    SetSetProvable R Γ Δ := by
  classical
  by_contra hnot
  let Pairs := {p : Set (L.Term P) × Set (L.Term P) //
    Γ ⊆ p.1 ∧ Δ ⊆ p.2 ∧ ¬ SetSetProvable R p.1 p.2}
  let rel : Pairs → Pairs → Prop := fun p q ↦ p.val.1 ⊆ q.val.1 ∧ p.val.2 ⊆ q.val.2
  have hrel_trans : ∀ {a b c : Pairs}, rel a b → rel b c → rel a c :=
    fun hab hbc ↦ ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  have hchain : ∀ c : Set Pairs, IsChain rel c → ∃ ub : Pairs, ∀ p ∈ c, rel p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let T : Set (L.Term P) := ⋃ p ∈ c, p.val.1
      let F : Set (L.Term P) := ⋃ p ∈ c, p.val.2
      obtain ⟨p₀, hp₀⟩ := hne
      have hΓT : Γ ⊆ T := p₀.property.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.val.1) hp₀)
      have hΔF : Δ ⊆ F := p₀.property.2.1.trans (Set.subset_biUnion_of_mem (u :=
          fun p ↦ p.val.2) hp₀)
      have hTF : ¬ SetSetProvable R T F := by
        rintro ⟨d⟩
        obtain ⟨T₀, F₀, hT₀, hF₀, ⟨d₀⟩⟩ := d.finitary hfin
        have hex_fin : ∀ (s : Finset (L.Term P)) (f : Pairs → Set (L.Term P)),
            (∀ p q, rel p q → f p ⊆ f q) →
            ↑s ⊆ ⋃ p ∈ c, f p →
            ∃ q ∈ c, ↑s ⊆ f q := by
          intro s f hmono hs
          induction s using Finset.induction_on with
          | empty => exact ⟨p₀, hp₀, by simp⟩
          | @insert a s' _ ih =>
            rw [Finset.coe_insert, Set.insert_subset_iff] at hs
            obtain ⟨q₁, hq₁c, hq₁sub⟩ := ih hs.2
            have ha_mem : a ∈ ⋃ p ∈ c, f p := hs.1
            simp only [Set.mem_iUnion, exists_prop] at ha_mem
            rcases ha_mem with ⟨q₂, hq₂c, haq₂⟩
            rcases hc.total hq₁c hq₂c with h12 | h21
            · refine ⟨q₂, hq₂c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨haq₂, hq₁sub.trans (hmono q₁ q₂ h12)⟩
            · refine ⟨q₁, hq₁c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨hmono q₂ q₁ h21 haq₂, hq₁sub⟩
        obtain ⟨q₁, hq₁c, hq₁sub⟩ := hex_fin T₀ (fun p ↦ p.val.1) (fun _ _ hpq ↦ hpq.1) hT₀
        obtain ⟨q₂, hq₂c, hq₂sub⟩ := hex_fin F₀ (fun p ↦ p.val.2) (fun _ _ hpq ↦ hpq.2) hF₀
        rcases hc.total hq₁c hq₂c with h12 | h21
        · exact q₂.property.2.2 ⟨d₀.weaken Set.Subset.rfl (hq₁sub.trans h12.1) hq₂sub⟩
        · exact q₁.property.2.2 ⟨d₀.weaken Set.Subset.rfl hq₁sub (hq₂sub.trans h21.2)⟩
      exact ⟨⟨(T, F), hΓT, hΔF, hTF⟩, fun p hp ↦
        ⟨Set.subset_biUnion_of_mem (u := fun q ↦ q.val.1) hp,
         Set.subset_biUnion_of_mem (u := fun q ↦ q.val.2) hp⟩⟩
    · refine ⟨⟨(Γ, Δ), Set.Subset.rfl, Set.Subset.rfl, hnot⟩, fun p hp ↦ ?_⟩
      exact False.elim (hne ⟨p, hp⟩)
  obtain ⟨⟨⟨T, F⟩, hΓT, hΔF, hnotTF⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded (r := rel) hchain hrel_trans
  have hcomplete : ∀ φ : L.Term P, φ ∈ T ∨ φ ∈ F := by
    intro φ
    by_cases hT : SetSetProvable R (insert φ T) F
    · by_cases hF : SetSetProvable R T (insert φ F)
      · exact False.elim (hnotTF (SetSetProvableIn.cut hT hF))
      · right
        have hle : rel ⟨(T, F), hΓT, hΔF, hnotTF⟩
            ⟨(T, insert φ F), hΓT, hΔF.trans (Set.subset_insert φ F), hF⟩ :=
          ⟨Set.Subset.rfl, Set.subset_insert φ F⟩
        exact (hmax _ hle).2 (Set.mem_insert φ F)
    · left
      have hle : rel ⟨(T, F), hΓT, hΔF, hnotTF⟩
          ⟨(insert φ T, F), hΓT.trans (Set.subset_insert φ T), hΔF, hT⟩ :=
        ⟨Set.subset_insert φ T, Set.Subset.rfl⟩
      exact (hmax _ hle).1 (Set.mem_insert φ T)
  have hdisj : T ∩ F = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro φ ⟨hφT, hφF⟩
    exact hnotTF ⟨SetSetDerivIn.overlap ⟨φ, hφT, hφF⟩⟩
  have hFc : Tᶜ = F := by
    ext φ
    simp only [Set.mem_compl_iff]
    constructor
    · intro hnT
      exact (hcomplete φ).resolve_left hnT
    · intro hφF hφT
      exact Set.notMem_empty φ (hdisj ▸ ⟨hφT, hφF⟩)
  obtain ⟨dΛ⟩ := h T
  have hTunion : T ∪ Γ = T := Set.union_eq_left.mpr hΓT
  have hΔunion : Δ ∪ Tᶜ = F := by
    rw [hFc]
    exact Set.union_eq_right.mpr hΔF
  rw [hTunion, hΔunion] at dΛ
  exact hnotTF ⟨dΛ⟩

/-- Every finitary $\textsc{Set-Set}$ calculus induces a finitary $\textsc{Set-Set}$ consequence
relation (`IsSetSetLogic`). -/
theorem SetSetCalculus.isSetSetLogic {R : SetSetCalculus L P} (hfin : R.IsFinitary) :
    IsSetSetLogic (SetSetProvable R) where
  overlap _ _ h := SetSetProvable.overlap h
  dilution _ _ _ _ hd hΓ hΔ := SetSetProvable.dilution hd hΓ hΔ
  cut _ _ h := SetSetProvable.cut hfin h
  subst_invariance _ _ τ hd := SetSetProvable.subst τ hd
  finitary _ _ hd := SetSetProvable.finitary hfin hd

end SetSetCalculi

/-! ### Embedding Set-Fmla Calculi into Set-Set Calculi -/

section Embedding

variable {L : Language.{u, v}} {P : Type w}

/-- View a $\textsc{Set-Fmla}$ rule schema $(\Gamma, \delta)$ as the singleton-conclusion
$\textsc{Set-Set}$ rule schema $(\Gamma, \{\delta\})$. -/
def SetFmlaRule.toSetSetRule (r : SetFmlaRule L P) : SetSetRule L P where
  premises := r.premises
  conclusions := {r.conclusion}

/-- Premises of `r.toSetSetRule`. -/
@[simp, grind =]
theorem SetFmlaRule.toSetSetRule_premises (r : SetFmlaRule L P) :
    r.toSetSetRule.premises = r.premises := rfl

/-- Conclusions of `r.toSetSetRule`. -/
@[simp, grind =]
theorem SetFmlaRule.toSetSetRule_conclusions (r : SetFmlaRule L P) :
    r.toSetSetRule.conclusions = {r.conclusion} := rfl

/-- Embed a $\textsc{Set-Fmla}$ calculus `H` as a singleton-conclusion $\textsc{Set-Set}$ calculus
`H.toSetSetCalculus`. -/
def SetFmlaCalculus.toSetSetCalculus (H : SetFmlaCalculus L P) : SetSetCalculus L P where
  schemas := SetFmlaRule.toSetSetRule '' H.schemas

/-- Schemas of `H.toSetSetCalculus`. -/
@[simp, grind =]
theorem SetFmlaCalculus.toSetSetCalculus_schemas (H : SetFmlaCalculus L P) :
    H.toSetSetCalculus.schemas = SetFmlaRule.toSetSetRule '' H.schemas := rfl

/-- Embedding preserves finitariness of rules. -/
theorem SetFmlaCalculus.toSetSetCalculus_isFinitary {H : SetFmlaCalculus L P}
    (hfin : H.IsFinitary) : H.toSetSetCalculus.IsFinitary := by
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨hfin r hr, Set.finite_singleton r.conclusion⟩

private theorem SetSetProvable.elim_finset_antecedents {R : SetSetCalculus L P}
    {Γ Δ : Set (L.Term P)} :
    ∀ s : Finset (L.Term P),
      (∀ χ ∈ s, SetSetProvable R Γ {χ}) →
      SetSetProvable R (↑s ∪ Γ) Δ →
      SetSetProvable R Γ Δ := by
  classical
  intro s
  induction s using Finset.induction_on generalizing Γ with
  | empty =>
    intro _ hd
    simpa only [Finset.coe_empty, Set.empty_union] using hd
  | @insert a s' _ ih =>
    intro hpre hd
    have ha : SetSetProvable R Γ {a} := hpre a (Finset.mem_insert_self a s')
    have hs' : SetSetProvable R (insert a Γ) Δ := by
      refine ih (fun χ hχ ↦ SetSetProvable.dilution
        (hpre χ (Finset.mem_insert_of_mem hχ)) (Set.subset_insert a Γ) Set.Subset.rfl) ?_
      refine SetSetProvable.dilution hd ?_ Set.Subset.rfl
      intro φ hφ
      rw [Finset.coe_insert, Set.insert_union] at hφ
      rcases Set.mem_insert_iff.mp hφ with hφa | hmem
      · exact Set.mem_union_right _ (hφa ▸ Set.mem_insert a Γ)
      · rcases hmem with hφs' | hφΓ
        · exact Set.mem_union_left _ hφs'
        · exact Set.mem_union_right _ (Set.mem_insert_of_mem a hφΓ)
    exact SetSetProvableIn.cut hs'
      (SetSetProvable.dilution ha Set.Subset.rfl
        (Set.singleton_subset_iff.mpr (Set.mem_insert a Δ)))

/-- Any derivation in an embedded $\textsc{Set-Fmla}$ calculus witnesses a single-conclusion
`SetFmlaProvable` derivation of at least one member of the succedent `Δ`. -/
theorem SetSetDerivIn.to_setFmlaDeriv {H : SetFmlaCalculus L P} {S Γ Δ : Set (L.Term P)}
    (d : SetSetDerivIn H.toSetSetCalculus S Γ Δ) :
    ∃ δ ∈ Δ, SetFmlaProvable H Γ δ := by
  induction d with
  | overlap h =>
    obtain ⟨φ, hΓ, hΔ⟩ := h
    exact ⟨φ, hΔ, SetFmlaDeriv.refl H hΓ⟩
  | @step Γ Δ s σ hs hpre _ _ ih =>
    rcases hs with ⟨r, hr, rfl⟩
    obtain ⟨δ, hδΔ, hδ⟩ := ih r.conclusion (Set.mem_singleton _)
    have hconc : SetFmlaProvable H Γ (r.conclusion.subst σ) :=
      SetFmlaDeriv.rule σ hr fun γ hγ ↦ SetFmlaDeriv.refl H (hpre γ hγ)
    exact ⟨δ, hδΔ, SetFmlaDeriv.cut_one hconc hδ⟩

/-- A finitary $\textsc{Set-Fmla}$ calculus induces the exact $\textsc{Set-Fmla}$ companion of its
singleton-conclusion $\textsc{Set-Set}$ embedding. -/
theorem setFmlaProvable_iff_setSetProvable {H : SetFmlaCalculus L P} (hfin : H.IsFinitary)
    {Γ : Set (L.Term P)} {φ : L.Term P} :
    SetFmlaProvable H Γ φ ↔ setSetCompanion (SetSetProvable H.toSetSetCalculus) Γ φ := by
  classical
  rw [setSetCompanion_iff]
  constructor
  · intro hd
    rw [setFmlaProvable_iff] at hd
    induction hd with
    | hyp h => exact SetSetProvable.overlap ⟨_, h, Set.mem_singleton _⟩
    | @rule r σ hr _ ih =>
      let s : Finset (L.Term P) := (hfin r hr).toFinset.image (fun γ ↦ γ.subst σ)
      refine SetSetProvable.elim_finset_antecedents s ?_ ?_
      · intro χ hχ
        simp only [s, Finset.mem_image] at hχ
        rcases hχ with ⟨γ, hγ, rfl⟩
        exact ih γ ((hfin r hr).mem_toFinset.mp hγ)
      · refine ⟨SetSetDerivIn.step r.toSetSetRule σ ⟨r, hr, rfl⟩ ?_
          (fun _ _ ↦ Set.mem_univ _) fun δ hδ ↦ ?_⟩
        · intro γ hγ
          simp only [SetFmlaRule.toSetSetRule_premises] at hγ
          refine Set.mem_union_left _ ?_
          simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨γ, (hfin r hr).mem_toFinset.mpr hγ, rfl⟩
        · simp only [SetFmlaRule.toSetSetRule_conclusions, Set.mem_singleton_iff] at hδ
          subst hδ
          exact SetSetDerivIn.overlap ⟨_, Set.mem_insert _ _, Set.mem_singleton _⟩
  · rintro ⟨d⟩
    obtain ⟨δ, hδ, hprov⟩ := d.to_setFmlaDeriv
    rw [Set.mem_singleton_iff] at hδ
    subst hδ
    exact hprov

end Embedding

end MatrixLogic
