module

public import PaperLib.Logic.Modal.Interpretability

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain

/-!
# Finite Veltman Completeness and Local Tabularity for $\mathbf{ILM}$

Finite converse well-founded Veltman completeness, iterated-falsum characterization, and local
tabularity of the bounded-depth extensions $\mathbf{ILM}_n$ for the interpretability logic
$\mathbf{ILM}$ over an arbitrary universe-polymorphic propositional variable type `P`:
- Additional Hilbert metatheory for `DerivesILM`: embedding from classical propositional calculus,
  undeduction, uniform substitution, box-conjunction distribution, modal congruence, reduction to
  classical derivability over empty-context theorems, and list-conjunction compactness.
- Maximal $\mathbf{ILM}$-consistent sets (`IsConsistentILM`, `IsMaximalConsistentILM`), Lindenbaum
  extension (`exists_isMaximalConsistentILM_superset`), and canonical Boolean and modal membership
  characterizations.
- Critical successor relations (`critRel`) and the two Berarducci / de Jongh–Veltman existence
  lemmas using $\mathrm{J1}$–$\mathrm{J3}$, $\mathrm{J5}$, the de Jongh–Veltman principle, and
  Montagna's principle $\mathrm{M}$.
- Syntactic local tabularity of $\mathbf{ILM}_n = \mathbf{ILM} + \Box^n\bot$ over any finite
  variable type (`exists_finset_equiv_ILMn`).
- Generic tagged canonical Veltman frame construction yielding both a bounded-depth countermodel
  for every non-theorem of $\mathbf{ILM}$ and a finite canonical Veltman countermodel over finite
  variable sets, establishing finite Veltman completeness
  (`exists_fin_countermodel_of_not_derivesILM`, `complete_ILM_finite_veltman`).
- Iterated-falsum characterization of $\mathbf{ILM}$-theoremhood
  (`derivesILM_empty_iff_forall_boxIter_bot_imp`) and irreflexivity separation witness
  (`not_derivesILM_rhd_irrefl`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ModalLogic.InterpretabilityFormula.DerivesILM.of_derivesCL`,
  `ModalLogic.InterpretabilityFormula.DerivesILM.undeduction`,
  `ModalLogic.InterpretabilityFormula.DerivesILM.subst`,
  `ModalLogic.InterpretabilityFormula.DerivesILM.box_and_imp`,
  `ModalLogic.InterpretabilityFormula.DerivesILM.box_congr`,
  `ModalLogic.InterpretabilityFormula.derivesILM_iff_derivesCL_union`,
  `ModalLogic.InterpretabilityFormula.derivesILM_iff_exists_conjList`.
- `ModalLogic.InterpretabilityFormula.IsConsistentILM`,
  `ModalLogic.InterpretabilityFormula.IsMaximalConsistentILM`,
  `ModalLogic.InterpretabilityFormula.exists_isMaximalConsistentILM_superset`,
  `ModalLogic.InterpretabilityFormula.IsMaximalConsistentILM.box_mem_iff`.
- `ModalLogic.InterpretabilityFormula.exists_finset_equiv_ILMn`.
- `ModalLogic.InterpretabilityFormula.exists_fin_countermodel_of_not_derivesILM`,
  `ModalLogic.InterpretabilityFormula.complete_ILM_finite_veltman`.
- `ModalLogic.ValuedVeltmanFrame.satisfies_boxIter_card_bot`,
  `ModalLogic.InterpretabilityFormula.derivesILM_empty_iff_forall_boxIter_bot_imp`,
  `ModalLogic.InterpretabilityFormula.not_derivesILM_rhd_irrefl`.

## References

* Dick de Jongh & Frank Veltman (1990), Provability logics for relative interpretability,
  Mathematical Logic (PP '88), pp. 31–42 — classical source for ILM and Veltman completeness.
* Alessandro Berarducci (1990), The interpretability logic of Peano arithmetic, J. Symbolic
  Logic 55(3):1059–1089 — classical source for ILM / Berarducci completeness.
* Mojtaba Mojtahedi, Borja Sierra Miranda, *Provability Models*, arXiv:2510.06696 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModalLogic

namespace InterpretabilityFormula

/-! ### Additional $\mathbf{ILM}$ metatheory and maximal consistent sets -/

section MetatheoryILM

variable {P : Type*}

private lemma derivesCL_of_propEval {φ : InterpretabilityFormula P}
    (h : ∀ (vVar : P → Bool)
      (vRhd : InterpretabilityFormula P → InterpretabilityFormula P → Bool),
      propEval vVar vRhd φ = true) : IsTautology φ :=
  (isTautology_iff_forall_propEval φ).mpr h

/-- Uniform substitution preserves classical propositional derivability `DerivesCL`. -/
theorem DerivesCL.subst {Q : Type*} {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (σ : P → InterpretabilityFormula Q) (h : DerivesCL Γ φ) :
    DerivesCL (InterpretabilityFormula.subst σ '' Γ) (InterpretabilityFormula.subst σ φ) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | axK α β => exact .axK (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
  | axS α β γ =>
    exact .axS (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | axDNE α => exact .axDNE (InterpretabilityFormula.subst σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every classical propositional derivation embeds into `DerivesILM`. -/
theorem DerivesILM.of_derivesCL {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (h : DerivesCL Γ φ) : DerivesILM Γ φ :=
  h.toILM

/-- Converse deduction rule for `DerivesILM`: from `Γ ⊢ φ → ψ` infer `insert φ Γ ⊢ ψ`. -/
theorem DerivesILM.undeduction {Γ : Set (InterpretabilityFormula P)}
    {φ ψ : InterpretabilityFormula P} (h : DerivesILM Γ (φ.imp ψ)) :
    DerivesILM (insert φ Γ) ψ :=
  (derivesILM_imp_iff Γ φ ψ).mp h

/-- Uniform substitution preserves `DerivesILM` derivability. -/
theorem DerivesILM.subst {Q : Type*} {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (σ : P → InterpretabilityFormula Q) (h : DerivesILM Γ φ) :
    DerivesILM (InterpretabilityFormula.subst σ '' Γ) (InterpretabilityFormula.subst σ φ) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | @taut n α ht =>
    rw [subst_boxIter]
    have ht' : IsTautology (InterpretabilityFormula.subst σ α) := by
      simpa [isTautology_iff] using ht.subst σ
    exact .taut n ht'
  | axK n α β =>
    rw [subst_boxIter]
    exact .axK n (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
  | ax4 α => exact .ax4 (InterpretabilityFormula.subst σ α)
  | axBox4 α => exact .axBox4 (InterpretabilityFormula.subst σ α)
  | axLoeb α => exact .axLoeb (InterpretabilityFormula.subst σ α)
  | axBoxLoeb α => exact .axBoxLoeb (InterpretabilityFormula.subst σ α)
  | axJ1 α β =>
    exact .axJ1 (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
  | axBoxJ1 α β =>
    exact .axBoxJ1 (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
  | axJ2 α β γ =>
    exact .axJ2 (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | axBoxJ2 α β γ =>
    exact .axBoxJ2 (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | axJ3 α β γ =>
    exact .axJ3 (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | axBoxJ3 α β γ =>
    exact .axBoxJ3 (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | axJ5 α => exact .axJ5 (InterpretabilityFormula.subst σ α)
  | axBoxJ5 α => exact .axBoxJ5 (InterpretabilityFormula.subst σ α)
  | axM α β γ =>
    exact .axM (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | axBoxM α β γ =>
    exact .axBoxM (InterpretabilityFormula.subst σ α) (InterpretabilityFormula.subst σ β)
      (InterpretabilityFormula.subst σ γ)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Distribution of necessity over binary conjunction:
$\vdash_{\mathbf{ILM}} (\Box\varphi \land \Box\psi) \to \Box(\varphi \land \psi)$. -/
theorem DerivesILM.box_and_imp (φ ψ : InterpretabilityFormula P) :
    DerivesILM ∅ ((φ.box.and ψ.box).imp (φ.and ψ).box) := by
  have h1 : DerivesILM ∅ (φ.box.imp (ψ.box.imp (φ.and ψ).box)) :=
    (DerivesILM.box_mono (.taut 1 (derivesCL_of_propEval fun v r ↦ by
      simp only [propEval_imp, propEval_and]
      cases propEval v r φ <;> cases propEval v r ψ <;> rfl))).imp_trans (.axK 0 ψ (φ.and ψ))
  exact .mp (.taut 0 (derivesCL_of_propEval fun v r ↦ by
    simp only [propEval_imp, propEval_and]
    cases propEval v r φ.box <;> cases propEval v r ψ.box <;>
      cases propEval v r (φ.and ψ).box <;> rfl)) h1

/-- Modal congruence under provable biconditionals in `DerivesILM`. -/
theorem DerivesILM.box_congr {φ ψ : InterpretabilityFormula P} (h : DerivesILM ∅ (φ.iff ψ)) :
    DerivesILM ∅ (φ.box.iff ψ.box) := by
  have h₁ : DerivesILM ∅ (φ.imp ψ) :=
    .mp (.taut 0 (derivesCL_of_propEval fun v r ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v r φ <;> cases propEval v r ψ <;> rfl)) h
  have h₂ : DerivesILM ∅ (ψ.imp φ) :=
    .mp (.taut 0 (derivesCL_of_propEval fun v r ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v r φ <;> cases propEval v r ψ <;> rfl)) h
  exact (h₁.nec.box_mono).iff_intro (h₂.nec.box_mono)

/-- Characterization of `DerivesILM Γ` as classical propositional derivability from `Γ` together
with all empty-context theorems of `DerivesILM`. -/
theorem derivesILM_iff_derivesCL_union {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} :
    DerivesILM Γ φ ↔ DerivesCL (Γ ∪ {ψ | DerivesILM ∅ ψ}) φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hyp hmem => exact .hyp (Or.inl hmem)
    | taut n ht => exact .hyp (Or.inr (.taut n ht))
    | axK n α β => exact .hyp (Or.inr (.axK n α β))
    | ax4 α => exact .hyp (Or.inr (.ax4 α))
    | axBox4 α => exact .hyp (Or.inr (.axBox4 α))
    | axLoeb α => exact .hyp (Or.inr (.axLoeb α))
    | axBoxLoeb α => exact .hyp (Or.inr (.axBoxLoeb α))
    | axJ1 α β => exact .hyp (Or.inr (.axJ1 α β))
    | axBoxJ1 α β => exact .hyp (Or.inr (.axBoxJ1 α β))
    | axJ2 α β γ => exact .hyp (Or.inr (.axJ2 α β γ))
    | axBoxJ2 α β γ => exact .hyp (Or.inr (.axBoxJ2 α β γ))
    | axJ3 α β γ => exact .hyp (Or.inr (.axJ3 α β γ))
    | axBoxJ3 α β γ => exact .hyp (Or.inr (.axBoxJ3 α β γ))
    | axJ5 α => exact .hyp (Or.inr (.axJ5 α))
    | axBoxJ5 α => exact .hyp (Or.inr (.axBoxJ5 α))
    | axM α β γ => exact .hyp (Or.inr (.axM α β γ))
    | axBoxM α β γ => exact .hyp (Or.inr (.axBoxM α β γ))
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · induction h with
    | hyp hmem =>
      rcases hmem with hΓ | hILM
      · exact .hyp hΓ
      · exact hILM.mono (Set.empty_subset Γ)
    | axK α β => exact .taut 0 (.axK α β)
    | axS α β γ => exact .taut 0 (.axS α β γ)
    | axDNE α => exact .taut 0 (.axDNE α)
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma derivesILM_conjList_imp_iff (l : List (InterpretabilityFormula P))
    (φ : InterpretabilityFormula P) :
    DerivesILM ∅ ((conjList l).imp φ) ↔ DerivesILM {ψ | ψ ∈ l} φ := by
  induction l generalizing φ with
  | nil =>
    have hset : ({ψ : InterpretabilityFormula P | ψ ∈ ([] : List _)} : Set _) = ∅ := by ext; simp
    rw [conjList_nil, hset]
    have htop : DerivesILM (∅ : Set (InterpretabilityFormula P)) top :=
      .taut 0 (DerivesCL.id ∅ .bot)
    exact ⟨fun h ↦ .mp h htop, fun h ↦ .mp (.taut 0 (.axK φ top)) h⟩
  | cons a l ih =>
    have hset : ({ψ : InterpretabilityFormula P | ψ ∈ a :: l} : Set _) =
        insert a {ψ : InterpretabilityFormula P | ψ ∈ l} := by ext; simp
    rw [conjList_cons, hset, ← derivesILM_imp_iff, ← ih (a.imp φ)]
    have h₁ : IsTautology (((a.and (conjList l)).imp φ).imp ((conjList l).imp (a.imp φ))) :=
      derivesCL_of_propEval fun v r ↦ by
        simp only [propEval_imp, propEval_and]
        cases propEval v r a <;> cases propEval v r (conjList l) <;> cases propEval v r φ <;> rfl
    have h₂ : IsTautology (((conjList l).imp (a.imp φ)).imp ((a.and (conjList l)).imp φ)) :=
      derivesCL_of_propEval fun v r ↦ by
        simp only [propEval_imp, propEval_and]
        cases propEval v r a <;> cases propEval v r (conjList l) <;> cases propEval v r φ <;> rfl
    exact ⟨fun h ↦ .mp (.taut 0 h₁) h, fun h ↦ .mp (.taut 0 h₂) h⟩

/-- List-conjunction compactness of `DerivesILM`: `Γ ⊢ φ` iff some finite list `l` of members of
`Γ` satisfies `∅ ⊢ conjList l → φ`. -/
theorem derivesILM_iff_exists_conjList {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} :
    DerivesILM Γ φ ↔
      ∃ l : List (InterpretabilityFormula P),
        (∀ ψ ∈ l, ψ ∈ Γ) ∧ DerivesILM ∅ ((conjList l).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hd⟩ ↦ ?_⟩
  · classical
    obtain ⟨Δ, hΔ, hd⟩ := (derivesILM_iff_exists_finset Γ φ).mp h
    refine ⟨Δ.toList, fun ψ hψ ↦ hΔ (Finset.mem_toList.mp hψ), ?_⟩
    rw [derivesILM_conjList_imp_iff]
    exact hd.mono fun ψ hψ ↦ Finset.mem_toList.mpr hψ
  · exact ((derivesILM_conjList_imp_iff l φ).mp hd).mono fun ψ hψ ↦ hl ψ hψ

/-- $\mathbf{ILM}$-consistency: `Γ` does not derive `bot` in `DerivesILM`. -/
def IsConsistentILM (Γ : Set (InterpretabilityFormula P)) : Prop := ¬ DerivesILM Γ .bot

/-- Definitional unfolding of `IsConsistentILM`. -/
lemma isConsistentILM_def (Γ : Set (InterpretabilityFormula P)) :
    IsConsistentILM Γ = ¬ DerivesILM Γ .bot := rfl

@[simp, grind =] lemma isConsistentILM_iff {Γ : Set (InterpretabilityFormula P)} :
    IsConsistentILM Γ ↔ ¬ DerivesILM Γ .bot := Iff.rfl

/-- Maximal $\mathbf{ILM}$-consistency. -/
def IsMaximalConsistentILM (M : Set (InterpretabilityFormula P)) : Prop :=
  IsConsistentILM M ∧ ∀ φ : InterpretabilityFormula P, IsConsistentILM (insert φ M) → φ ∈ M

/-- Definitional unfolding of `IsMaximalConsistentILM`. -/
lemma isMaximalConsistentILM_def (M : Set (InterpretabilityFormula P)) :
    IsMaximalConsistentILM M =
      (IsConsistentILM M ∧
        ∀ φ : InterpretabilityFormula P, IsConsistentILM (insert φ M) → φ ∈ M) := rfl

@[simp, grind =] lemma isMaximalConsistentILM_iff {M : Set (InterpretabilityFormula P)} :
    IsMaximalConsistentILM M ↔
      IsConsistentILM M ∧
        ∀ φ : InterpretabilityFormula P, IsConsistentILM (insert φ M) → φ ∈ M := Iff.rfl

/-- Lindenbaum's lemma for `DerivesILM`: every $\mathbf{ILM}$-consistent set extends to a
maximal $\mathbf{ILM}$-consistent set. -/
theorem exists_isMaximalConsistentILM_superset {Γ : Set (InterpretabilityFormula P)}
    (hcons : IsConsistentILM Γ) :
    ∃ M : Set (InterpretabilityFormula P), Γ ⊆ M ∧ IsMaximalConsistentILM M := by
  have hconsCL : IsConsistentCL (Γ ∪ {ψ | DerivesILM ∅ ψ}) :=
    fun hbot ↦ hcons (derivesILM_iff_derivesCL_union.mpr hbot)
  obtain ⟨M, hsub, hMCL⟩ := exists_isMaximalConsistentCL_superset hconsCL
  have hthms : {ψ : InterpretabilityFormula P | DerivesILM ∅ ψ} ⊆ M :=
    Set.subset_union_right.trans hsub
  have hMun : M ∪ {ψ | DerivesILM ∅ ψ} = M := Set.union_eq_left.mpr hthms
  refine ⟨M, Set.subset_union_left.trans hsub, ?_, fun φ hconsφ ↦ hMCL.2 φ ?_⟩
  · intro hbot
    exact hMCL.1 (hMun ▸ derivesILM_iff_derivesCL_union.mp hbot)
  · intro hbot
    have hins : insert φ M ∪ {ψ | DerivesILM ∅ ψ} = insert φ M :=
      Set.union_eq_left.mpr (hthms.trans (Set.subset_insert φ M))
    exact hconsφ (derivesILM_iff_derivesCL_union.mpr (hins.symm ▸ hbot))

section MCSILMLemmas
variable {M : Set (InterpretabilityFormula P)}

/-- Every maximal $\mathbf{ILM}$-consistent set is deductively closed under `DerivesILM`. -/
theorem IsMaximalConsistentILM.mem_of_derivesILM (hM : IsMaximalConsistentILM M)
    {φ : InterpretabilityFormula P} (h : DerivesILM M φ) : φ ∈ M :=
  hM.2 φ fun hbot ↦ hM.1 (.mp ((derivesILM_imp_iff M φ .bot).mpr hbot) h)

/-- Every empty-context theorem of `DerivesILM` belongs to every maximal
$\mathbf{ILM}$-consistent set. -/
theorem IsMaximalConsistentILM.theorem_mem (hM : IsMaximalConsistentILM M)
    {φ : InterpretabilityFormula P} (h : DerivesILM ∅ φ) : φ ∈ M :=
  hM.mem_of_derivesILM (h.mono (Set.empty_subset M))

/-- Every maximal $\mathbf{ILM}$-consistent set is maximal classically consistent. -/
theorem IsMaximalConsistentILM.isMaximalConsistentCL (hM : IsMaximalConsistentILM M) :
    IsMaximalConsistentCL M := by
  have hthms : {ψ : InterpretabilityFormula P | DerivesILM ∅ ψ} ⊆ M :=
    fun _ hψ ↦ hM.theorem_mem hψ
  refine ⟨fun hbot ↦ hM.1 hbot.toILM, fun φ hconsφ ↦ hM.2 φ fun hbot ↦ ?_⟩
  have hins : insert φ M ∪ {ψ | DerivesILM ∅ ψ} = insert φ M :=
    Set.union_eq_left.mpr (hthms.trans (Set.subset_insert φ M))
  exact hconsφ (hins ▸ derivesILM_iff_derivesCL_union.mp hbot)

/-- Falsum `bot` never belongs to a maximal $\mathbf{ILM}$-consistent set. -/
theorem IsMaximalConsistentILM.bot_not_mem (hM : IsMaximalConsistentILM M) :
    (bot : InterpretabilityFormula P) ∉ M := hM.isMaximalConsistentCL.not_bot_mem

/-- Verum `top` always belongs to a maximal $\mathbf{ILM}$-consistent set. -/
theorem IsMaximalConsistentILM.top_mem (hM : IsMaximalConsistentILM M) :
    (top : InterpretabilityFormula P) ∈ M := hM.isMaximalConsistentCL.top_mem

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `φ.neg ∈ M` iff `φ ∉ M`. -/
theorem IsMaximalConsistentILM.neg_mem_iff (hM : IsMaximalConsistentILM M)
    (φ : InterpretabilityFormula P) : φ.neg ∈ M ↔ φ ∉ M :=
  hM.isMaximalConsistentCL.neg_mem_iff φ

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `φ.imp ψ ∈ M` iff `φ ∈ M → ψ ∈ M`. -/
theorem IsMaximalConsistentILM.imp_mem_iff (hM : IsMaximalConsistentILM M)
    (φ ψ : InterpretabilityFormula P) : (φ.imp ψ) ∈ M ↔ (φ ∈ M → ψ ∈ M) :=
  hM.isMaximalConsistentCL.imp_mem_iff φ ψ

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `φ.and ψ ∈ M` iff `φ ∈ M ∧ ψ ∈ M`. -/
theorem IsMaximalConsistentILM.and_mem_iff (hM : IsMaximalConsistentILM M)
    (φ ψ : InterpretabilityFormula P) : (φ.and ψ) ∈ M ↔ φ ∈ M ∧ ψ ∈ M :=
  hM.isMaximalConsistentCL.and_mem_iff φ ψ

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `φ.or ψ ∈ M` iff `φ ∈ M ∨ ψ ∈ M`. -/
theorem IsMaximalConsistentILM.or_mem_iff (hM : IsMaximalConsistentILM M)
    (φ ψ : InterpretabilityFormula P) : (φ.or ψ) ∈ M ↔ φ ∈ M ∨ ψ ∈ M :=
  hM.isMaximalConsistentCL.or_mem_iff φ ψ

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `φ.iff ψ ∈ M` iff `φ ∈ M ↔ ψ ∈ M`. -/
theorem IsMaximalConsistentILM.iff_mem_iff (hM : IsMaximalConsistentILM M)
    (φ ψ : InterpretabilityFormula P) : (φ.iff ψ) ∈ M ↔ (φ ∈ M ↔ ψ ∈ M) :=
  hM.isMaximalConsistentCL.iff_mem_iff φ ψ

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `conjList l ∈ M` iff every member of `l`
lies in `M`. -/
theorem IsMaximalConsistentILM.conjList_mem_iff (hM : IsMaximalConsistentILM M)
    (l : List (InterpretabilityFormula P)) : conjList l ∈ M ↔ ∀ φ ∈ l, φ ∈ M :=
  hM.isMaximalConsistentCL.conjList_mem_iff l

/-- In a maximal $\mathbf{ILM}$-consistent set `M`, `disjList l ∈ M` iff some member of `l`
lies in `M`. -/
theorem IsMaximalConsistentILM.disjList_mem_iff (hM : IsMaximalConsistentILM M)
    (l : List (InterpretabilityFormula P)) : disjList l ∈ M ↔ ∃ φ ∈ l, φ ∈ M :=
  hM.isMaximalConsistentCL.disjList_mem_iff l

end MCSILMLemmas

end MetatheoryILM

/-! ### Critical successors and Berarducci–de Jongh–Veltman existence lemmas -/

section CritSuccessors

variable {P : Type*}

private lemma propEval_conjList (vVar : P → Bool)
    (vRhd : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval vVar vRhd (conjList l) = l.all (propEval vVar vRhd) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma propEval_disjList (vVar : P → Bool)
    (vRhd : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval vVar vRhd (disjList l) = l.any (propEval vVar vRhd) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Congruence of $\triangleright$ under boxed biconditionals in an arbitrary context `Γ`. -/
theorem derivesILM_rhd_congr_ctx {Γ : Set (InterpretabilityFormula P)}
    {φ₁ φ₂ ψ₁ ψ₂ : InterpretabilityFormula P}
    (hφ : DerivesILM Γ (box (φ₁.iff φ₂))) (hψ : DerivesILM Γ (box (ψ₁.iff ψ₂))) :
    DerivesILM Γ ((φ₁.rhd ψ₁).iff (φ₂.rhd ψ₂)) := by
  have iff_l (α β : InterpretabilityFormula P) : IsTautology ((α.iff β).imp (α.imp β)) :=
    derivesCL_of_propEval fun v r ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v r α <;> cases propEval v r β <;> rfl
  have iff_r (α β : InterpretabilityFormula P) : IsTautology ((α.iff β).imp (β.imp α)) :=
    derivesCL_of_propEval fun v r ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v r α <;> cases propEval v r β <;> rfl
  have hφ12 : DerivesILM Γ (φ₁.rhd φ₂) := .mp (.axJ1 _ _) (.mp (.box_mono (.taut 1 (iff_l _ _))) hφ)
  have hφ21 : DerivesILM Γ (φ₂.rhd φ₁) := .mp (.axJ1 _ _) (.mp (.box_mono (.taut 1 (iff_r _ _))) hφ)
  have hψ12 : DerivesILM Γ (ψ₁.rhd ψ₂) := .mp (.axJ1 _ _) (.mp (.box_mono (.taut 1 (iff_l _ _))) hψ)
  have hψ21 : DerivesILM Γ (ψ₂.rhd ψ₁) := .mp (.axJ1 _ _) (.mp (.box_mono (.taut 1 (iff_r _ _))) hψ)
  have dir1 : DerivesILM Γ ((φ₁.rhd ψ₁).imp (φ₂.rhd ψ₂)) := (derivesILM_imp_iff _ _ _).mpr
    (((hφ21.mono (Set.subset_insert _ _)).rhd_trans (.hyp (Set.mem_insert _ _))).rhd_trans
      (hψ12.mono (Set.subset_insert _ _)))
  have dir2 : DerivesILM Γ ((φ₂.rhd ψ₂).imp (φ₁.rhd ψ₁)) := (derivesILM_imp_iff _ _ _).mpr
    (((hφ12.mono (Set.subset_insert _ _)).rhd_trans (.hyp (Set.mem_insert _ _))).rhd_trans
      (hψ21.mono (Set.subset_insert _ _)))
  exact dir1.iff_intro dir2

/-- The de Jongh–Veltman `C`-critical successor relation $w \prec_C u$ between sets of
interpretability formulas: every $\Box\psi \in w$ yields $\psi, \Box\psi \in u$, and every
$\gamma \triangleright C \in w$ yields $\neg\gamma \in u$. -/
def critRel (w u : Set (InterpretabilityFormula P)) (C : InterpretabilityFormula P) : Prop :=
  (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w → ψ ∈ u ∧ ψ.box ∈ u) ∧
    (∀ γ : InterpretabilityFormula P, (γ.rhd C) ∈ w → γ.neg ∈ u)

/-- Definitional unfolding of `critRel`. -/
lemma critRel_def (w u : Set (InterpretabilityFormula P)) (C : InterpretabilityFormula P) :
    critRel w u C =
      ((∀ ψ : InterpretabilityFormula P, ψ.box ∈ w → ψ ∈ u ∧ ψ.box ∈ u) ∧
        (∀ γ : InterpretabilityFormula P, (γ.rhd C) ∈ w → γ.neg ∈ u)) := rfl

@[simp, grind =] lemma critRel_iff {w u : Set (InterpretabilityFormula P)}
    {C : InterpretabilityFormula P} :
    critRel w u C ↔
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w → ψ ∈ u ∧ ψ.box ∈ u) ∧
        (∀ γ : InterpretabilityFormula P, (γ.rhd C) ∈ w → γ.neg ∈ u) := Iff.rfl

/-- For a maximal $\mathbf{ILM}$-consistent set `w`, `critRel w u .bot` coincides with the standard
$\mathbf{GL}$ canonical accessibility relation `∀ ψ, ψ.box ∈ w → ψ ∈ u ∧ ψ.box ∈ u`. -/
theorem critRel_bot_iff {w u : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) :
    critRel w u .bot ↔ ∀ ψ : InterpretabilityFormula P, ψ.box ∈ w → ψ ∈ u ∧ ψ.box ∈ u := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun γ hγ ↦ ?_⟩⟩
  have h1 : DerivesILM ∅ (γ.neg.neg.rhd γ) := .mp (.axJ1 _ _) (.taut 1 (.axDNE γ))
  have hbox : γ.neg.box ∈ w := hw.mem_of_derivesILM
    ((h1.mono (Set.empty_subset w)).rhd_trans (.hyp hγ))
  exact (h γ.neg hbox).1

private lemma derivesILM_box_conjList_rhd {lK : List (InterpretabilityFormula P)}
    {α β : InterpretabilityFormula P}
    (h : DerivesILM ∅ ((conjList lK).imp (α.imp β))) :
    DerivesILM ∅ ((conjList (lK.map box)).imp (α.rhd β)) := by
  have hbox : DerivesILM ∅ ((conjList lK).box.imp (α.imp β).box) := h.nec.box_mono
  have hdist : DerivesILM ∅ ((conjList (lK.map box)).imp (conjList lK).box) :=
    .mp (.taut 0 (derivesCL_of_propEval fun v r ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v r (conjList (lK.map box)) <;>
        cases propEval v r (conjList lK).box <;> rfl)) (derivesILM_box_conjList lK)
  exact (hdist.imp_trans hbox).imp_trans (.axJ1 α β)

private lemma rhd_mem_of_crit_box_conj {w : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) {lK lG : List (InterpretabilityFormula P)}
    {α C : InterpretabilityFormula P}
    (hlK : ∀ θ ∈ lK, θ.box ∈ w) (hlG : ∀ γ ∈ lG, (γ.rhd C) ∈ w)
    (h : DerivesILM ∅ ((conjList lK).imp (α.imp (disjList lG)))) :
    (α.rhd C) ∈ w := by
  have hconj : conjList (lK.map box) ∈ w := hw.conjList_mem_iff _ |>.mpr fun η hη ↦ by
    rcases List.mem_map.mp hη with ⟨θ, hθ, rfl⟩; exact hlK θ hθ
  have hrhd1 : (α.rhd (disjList lG)) ∈ w :=
    (hw.imp_mem_iff _ _).mp (hw.theorem_mem (derivesILM_box_conjList_rhd h)) hconj
  have hrhd2 : ((disjList lG).rhd C) ∈ w :=
    hw.mem_of_derivesILM (derivesILM_rhd_disjList lG C fun γ hγ ↦ .hyp (hlG γ hγ))
  exact hw.mem_of_derivesILM ((DerivesILM.hyp hrhd1).rhd_trans (.hyp hrhd2))

private lemma split_list_crit1 {w : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) {A B : InterpretabilityFormula P}
    {l : List (InterpretabilityFormula P)}
    (hl : ∀ φ ∈ l, φ ∈ ({ψ | box ψ ∈ w} ∪ {θ | ∃ ψ, box ψ ∈ w ∧ θ = box ψ} ∪
      {A, A.neg.box} ∪ {θ | ∃ γ, rhd γ B ∈ w ∧ θ = neg γ})) :
    ∃ lK lG : List (InterpretabilityFormula P),
      (∀ θ ∈ lK, θ.box ∈ w) ∧ (∀ γ ∈ lG, (γ.rhd B) ∈ w) ∧
      ∀ φ ∈ l, φ ∈ lK ∨ φ = A ∨ φ = A.neg.box ∨ ∃ γ ∈ lG, φ = γ.neg := by
  classical
  refine ⟨l.filter (fun φ ↦ decide (φ.box ∈ w)),
    l.filterMap (fun φ ↦ if h : ∃ γ, rhd γ B ∈ w ∧ φ = neg γ then some h.choose else none),
    fun θ hθ ↦ by simpa using (List.mem_filter.mp hθ).2,
    fun γ hγ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases List.mem_filterMap.mp hγ with ⟨φ, _, hmap⟩
    split_ifs at hmap with h; · cases hmap; exact h.choose_spec.1
  · rcases hl φ hφ with ((hBox | ⟨ψ, hψ, rfl⟩) | (rfl | rfl)) | ⟨γ, hγ, rfl⟩
    · exact Or.inl (List.mem_filter.mpr ⟨hφ, decide_eq_true hBox⟩)
    · have h4 : (box ψ).box ∈ w := (hw.imp_mem_iff _ _).mp (hw.theorem_mem (.ax4 ψ)) hψ
      exact Or.inl (List.mem_filter.mpr ⟨hφ, decide_eq_true h4⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have hex : ∃ γ', rhd γ' B ∈ w ∧ neg γ = neg γ' := ⟨γ, hγ, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨hex.choose,
        List.mem_filterMap.mpr ⟨neg γ, hφ, by simp [hex]⟩, hex.choose_spec.2⟩))

/-- First Berarducci / de Jongh–Veltman existence lemma: if `(A.rhd B) ∉ w` in a maximal
$\mathbf{ILM}$-consistent set `w`, then there exists a maximal $\mathbf{ILM}$-consistent set `u`
with `critRel w u B`, `A ∈ u`, and `A.neg.box ∈ u`. -/
theorem exists_critRel_of_not_rhd_mem {w : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) {A B : InterpretabilityFormula P} (hnot : (A.rhd B) ∉ w) :
    ∃ u : Set (InterpretabilityFormula P),
      IsMaximalConsistentILM u ∧ critRel w u B ∧ A ∈ u ∧ A.neg.box ∈ u := by
  let Γ : Set (InterpretabilityFormula P) :=
    {ψ | box ψ ∈ w} ∪ {θ | ∃ ψ, box ψ ∈ w ∧ θ = box ψ} ∪
      {A, A.neg.box} ∪ {θ | ∃ γ, rhd γ B ∈ w ∧ θ = neg γ}
  have hcons : IsConsistentILM Γ := by
    intro hbot
    obtain ⟨l, hl, hd⟩ := derivesILM_iff_exists_conjList.mp hbot
    obtain ⟨lK, lG, hlK, hlG, hcov⟩ := split_list_crit1 hw hl
    have htaut : IsTautology (((conjList l).imp .bot).imp
        ((conjList lK).imp ((A.and A.neg.box).imp (disjList lG)))) :=
      derivesCL_of_propEval fun v r ↦ by
        simp only [propEval_imp, propEval_bot, Bool.or_false, propEval_conjList, propEval_and,
          propEval_disjList]
        by_cases h1 : l.all (propEval v r) = true
        · simp [h1]
        · by_cases h2 : lK.all (propEval v r) = true
          · by_cases h3 : (propEval v r A && propEval v r A.neg.box) = true
            · simp only [Bool.and_eq_true] at h3
              have hnotAll : ∃ φ ∈ l, propEval v r φ = false := by
                simpa [List.all_eq_true] using h1
              obtain ⟨φ, hφl, hφf⟩ := hnotAll
              have hdisj : lG.any (propEval v r) = true := by
                rcases hcov φ hφl with hφK | rfl | rfl | ⟨γ, hγG, rfl⟩
                · exact absurd (List.all_eq_true.mp h2 φ hφK) (by simp [hφf])
                · exact absurd h3.1 (by simp [hφf])
                · exact absurd h3.2 (by simp [hφf])
                · simp only [propEval_neg, Bool.not_eq_false'] at hφf
                  exact List.any_eq_true.mpr ⟨γ, hγG, hφf⟩
              simp [h2, h3.1, h3.2, hdisj]
            · simp [h2, h3]
          · simp [h2]
    have hstep : DerivesILM ∅ ((conjList lK).imp ((A.and A.neg.box).imp (disjList lG))) :=
      .mp (.taut 0 htaut) hd
    have hrhd : ((A.and A.neg.box).rhd B) ∈ w := rhd_mem_of_crit_box_conj hw hlK hlG hstep
    exact hnot (hw.mem_of_derivesILM
      (((derivesILM_rhd_and_box_neg A).mono (Set.empty_subset w)).rhd_trans (.hyp hrhd)))
  obtain ⟨u, hsub, hu⟩ := exists_isMaximalConsistentILM_superset hcons
  refine ⟨u, hu, ⟨fun ψ hψ ↦ ⟨hsub (Or.inl (Or.inl (Or.inl hψ))),
      hsub (Or.inl (Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)))⟩,
    fun γ hγ ↦ hsub (Or.inr ⟨γ, hγ, rfl⟩)⟩,
    hsub (Or.inl (Or.inr (Or.inl rfl))), hsub (Or.inl (Or.inr (Or.inr rfl)))⟩

private lemma split_list_crit2 {w u : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) {B C : InterpretabilityFormula P}
    {l : List (InterpretabilityFormula P)}
    (hl : ∀ φ ∈ l, φ ∈ ({ψ | box ψ ∈ w} ∪ {θ | ∃ ψ, box ψ ∈ w ∧ θ = box ψ} ∪
      {θ | ∃ ψ, box ψ ∈ u ∧ θ = box ψ} ∪ {B, B.neg.box} ∪
      {θ | ∃ γ, rhd γ C ∈ w ∧ θ = neg γ})) :
    ∃ lK lU lG : List (InterpretabilityFormula P),
      (∀ θ ∈ lK, θ.box ∈ w) ∧ (∀ ψ ∈ lU, ψ.box ∈ u) ∧ (∀ γ ∈ lG, (γ.rhd C) ∈ w) ∧
      ∀ φ ∈ l, φ ∈ lK ∨ (∃ ψ ∈ lU, φ = ψ.box) ∨ φ = B ∨ φ = B.neg.box ∨
        ∃ γ ∈ lG, φ = γ.neg := by
  classical
  refine ⟨l.filter (fun φ ↦ decide (φ.box ∈ w)),
    l.filterMap (fun φ ↦ if h : ∃ ψ, box ψ ∈ u ∧ φ = box ψ then some h.choose else none),
    l.filterMap (fun φ ↦ if h : ∃ γ, rhd γ C ∈ w ∧ φ = neg γ then some h.choose else none),
    fun θ hθ ↦ by simpa using (List.mem_filter.mp hθ).2,
    fun ψ hψ ↦ ?_, fun γ hγ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases List.mem_filterMap.mp hψ with ⟨φ, _, hmap⟩
    split_ifs at hmap with h; · cases hmap; exact h.choose_spec.1
  · rcases List.mem_filterMap.mp hγ with ⟨φ, _, hmap⟩
    split_ifs at hmap with h; · cases hmap; exact h.choose_spec.1
  · rcases hl φ hφ with (((hBox | ⟨ψ, hψ, rfl⟩) | ⟨ψ, hψu, rfl⟩) | (rfl | rfl)) | ⟨γ, hγ, rfl⟩
    · exact Or.inl (List.mem_filter.mpr ⟨hφ, decide_eq_true hBox⟩)
    · have h4 : (box ψ).box ∈ w := (hw.imp_mem_iff _ _).mp (hw.theorem_mem (.ax4 ψ)) hψ
      exact Or.inl (List.mem_filter.mpr ⟨hφ, decide_eq_true h4⟩)
    · have hex : ∃ ψ', box ψ' ∈ u ∧ box ψ = box ψ' := ⟨ψ, hψu, rfl⟩
      exact Or.inr (Or.inl ⟨hex.choose,
        List.mem_filterMap.mpr ⟨box ψ, hφ, by simp [hex]⟩, hex.choose_spec.2⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have hex : ∃ γ', rhd γ' C ∈ w ∧ neg γ = neg γ' := ⟨γ, hγ, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hex.choose,
        List.mem_filterMap.mpr ⟨neg γ, hφ, by simp [hex]⟩, hex.choose_spec.2⟩)))

/-- Second Berarducci / de Jongh–Veltman existence lemma (Montagna witness): if `(A.rhd B) ∈ w`,
`critRel w u C`, and `A ∈ u`, then there exists a maximal $\mathbf{ILM}$-consistent set `v` with
`critRel w v C`, `B ∈ v`, `B.neg.box ∈ v`, and `∀ ψ, ψ.box ∈ u → ψ.box ∈ v`. -/
theorem exists_critRel_of_rhd_mem {w u : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) (hu : IsMaximalConsistentILM u)
    {A B C : InterpretabilityFormula P}
    (hrhd : (A.rhd B) ∈ w) (hcrit : critRel w u C) (hAu : A ∈ u) :
    ∃ v : Set (InterpretabilityFormula P),
      IsMaximalConsistentILM v ∧ critRel w v C ∧ B ∈ v ∧ B.neg.box ∈ v ∧
        ∀ ψ : InterpretabilityFormula P, ψ.box ∈ u → ψ.box ∈ v := by
  let Γ : Set (InterpretabilityFormula P) :=
    {ψ | box ψ ∈ w} ∪ {θ | ∃ ψ, box ψ ∈ w ∧ θ = box ψ} ∪
      {θ | ∃ ψ, box ψ ∈ u ∧ θ = box ψ} ∪ {B, B.neg.box} ∪
      {θ | ∃ γ, rhd γ C ∈ w ∧ θ = neg γ}
  have hcons : IsConsistentILM Γ := by
    intro hbot
    obtain ⟨l, hl, hd⟩ := derivesILM_iff_exists_conjList.mp hbot
    obtain ⟨lK, lU, lG, hlK, hlU, hlG, hcov⟩ := split_list_crit2 hw hl
    set D : InterpretabilityFormula P := conjList lU
    have htaut : IsTautology (((conjList l).imp .bot).imp
        ((conjList lK).imp (((conjList (lU.map box)).and (B.and B.neg.box)).imp (disjList lG)))) :=
      derivesCL_of_propEval fun v r ↦ by
        simp only [propEval_imp, propEval_bot, Bool.or_false, propEval_conjList, propEval_and,
          propEval_disjList]
        by_cases h1 : l.all (propEval v r) = true
        · simp [h1]
        · by_cases h2 : lK.all (propEval v r) = true
          · by_cases h3 : ((lU.map box).all (propEval v r) &&
                (propEval v r B && propEval v r B.neg.box)) = true
            · simp only [Bool.and_eq_true, List.all_map, List.all_eq_true,
                Function.comp_apply] at h3
              have hnotAll : ∃ φ ∈ l, propEval v r φ = false := by
                simpa [List.all_eq_true] using h1
              obtain ⟨φ, hφl, hφf⟩ := hnotAll
              have hdisj : lG.any (propEval v r) = true := by
                rcases hcov φ hφl with hφK | ⟨ψ, hψU, rfl⟩ | rfl | rfl | ⟨γ, hγG, rfl⟩
                · exact absurd (List.all_eq_true.mp h2 φ hφK) (by simp [hφf])
                · exact absurd (h3.1 ψ hψU) (by simp [hφf])
                · exact absurd h3.2.1 (by simp [hφf])
                · exact absurd h3.2.2 (by simp [hφf])
                · simp only [propEval_neg, Bool.not_eq_false'] at hφf
                  exact List.any_eq_true.mpr ⟨γ, hγG, hφf⟩
              simp [h2, hdisj]
            · simp only [Bool.not_eq_true] at h3
              rw [h3]
              simp [h2]
          · simp [h2]
    have hstep1 : DerivesILM ∅ ((conjList lK).imp
        (((conjList (lU.map box)).and (B.and B.neg.box)).imp (disjList lG))) :=
      .mp (.taut 0 htaut) hd
    have hswap : IsTautology ((((conjList (lU.map box)).iff D.box)).imp
        ((((conjList lK).imp (((conjList (lU.map box)).and (B.and B.neg.box)).imp
          (disjList lG)))).imp
          ((conjList lK).imp ((D.box.and (B.and B.neg.box)).imp (disjList lG))))) :=
      derivesCL_of_propEval fun v r ↦ by
        simp only [propEval_imp, propEval_iff, propEval_and]
        cases propEval v r (conjList (lU.map box)) <;> cases propEval v r D.box <;>
          cases propEval v r (conjList lK) <;> cases propEval v r B <;>
          cases propEval v r B.neg.box <;> cases propEval v r (disjList lG) <;> rfl
    have hstep2 : DerivesILM ∅ ((conjList lK).imp
        ((D.box.and (B.and B.neg.box)).imp (disjList lG))) :=
      .mp (.mp (.taut 0 hswap) (derivesILM_box_conjList lU)) hstep1
    have hrhd2 : ((D.box.and (B.and B.neg.box)).rhd C) ∈ w :=
      rhd_mem_of_crit_box_conj hw hlK hlG hstep2
    have hAB' : (A.rhd (B.and B.neg.box)) ∈ w := hw.mem_of_derivesILM
      ((DerivesILM.hyp hrhd).rhd_trans ((derivesILM_rhd_and_box_neg B).mono (Set.empty_subset w)))
    have hM : ((D.box.and A).rhd (D.box.and (B.and B.neg.box))) ∈ w :=
      (hw.imp_mem_iff _ _).mp (hw.theorem_mem (.axM A (B.and B.neg.box) D)) hAB'
    have hDAC : ((D.box.and A).rhd C) ∈ w :=
      hw.mem_of_derivesILM ((DerivesILM.hyp hM).rhd_trans (.hyp hrhd2))
    have hnegDA : (D.box.and A).neg ∈ u := hcrit.2 (D.box.and A) hDAC
    have hconjU : conjList (lU.map box) ∈ u := (hu.conjList_mem_iff _).mpr fun η hη ↦ by
      rcases List.mem_map.mp hη with ⟨ψ, hψ, rfl⟩; exact hlU ψ hψ
    have hDbox : D.box ∈ u :=
      (hu.iff_mem_iff _ _).mp (hu.theorem_mem (derivesILM_box_conjList lU)) |>.mp hconjU
    exact (hu.neg_mem_iff _).mp hnegDA ((hu.and_mem_iff _ _).mpr ⟨hDbox, hAu⟩)
  obtain ⟨v, hsub, hv⟩ := exists_isMaximalConsistentILM_superset hcons
  refine ⟨v, hv, ⟨fun ψ hψ ↦ ⟨hsub (Or.inl (Or.inl (Or.inl (Or.inl hψ)))),
      hsub (Or.inl (Or.inl (Or.inl (Or.inr ⟨ψ, hψ, rfl⟩))))⟩,
    fun γ hγ ↦ hsub (Or.inr ⟨γ, hγ, rfl⟩)⟩,
    hsub (Or.inl (Or.inr (Or.inl rfl))), hsub (Or.inl (Or.inr (Or.inr rfl))),
    fun ψ hψ ↦ hsub (Or.inl (Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)))⟩

/-- Canonical modal characterization of `box` membership in a maximal $\mathbf{ILM}$-consistent
set `M`. -/
theorem IsMaximalConsistentILM.box_mem_iff {M : Set (InterpretabilityFormula P)}
    (hM : IsMaximalConsistentILM M) (φ : InterpretabilityFormula P) :
    φ.box ∈ M ↔ ∀ u : Set (InterpretabilityFormula P), IsMaximalConsistentILM u →
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ M → ψ ∈ u ∧ ψ.box ∈ u) → φ ∈ u := by
  refine ⟨fun hbox u _ hrel ↦ (hrel φ hbox).1, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨u, hu, hcrit, hneg, _⟩ := exists_critRel_of_not_rhd_mem hM hnot
  exact (hu.neg_mem_iff φ).mp hneg (hall u hu hcrit.1)

end CritSuccessors

/-! ### Syntactic local tabularity of $\mathbf{ILM}_n$ -/

section LocalTabularityILM

variable {P : Type*}

private def minterm {ι : Type*} (l : List ι) (g : ι → InterpretabilityFormula P) (a : ι → Bool) :
    InterpretabilityFormula P :=
  conjList (l.map fun i ↦ if a i then g i else (g i).neg)

private lemma propEval_minterm_eq_true_iff {ι : Type*} [Fintype ι]
    (g : ι → InterpretabilityFormula P) (a : ι → Bool) (vVar : P → Bool)
    (vRhd : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval vVar vRhd (minterm (Finset.univ : Finset ι).toList g a) = true ↔
      (fun i ↦ propEval vVar vRhd (g i)) = a := by
  simp only [minterm, propEval_conjList, List.all_map, List.all_eq_true, Finset.mem_toList,
    Finset.mem_univ, forall_true_left, Function.comp_apply, funext_iff]
  refine forall_congr' fun i ↦ ?_; cases a i <;> simp

private noncomputable def dnfFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → InterpretabilityFormula P) (f : (ι → Bool) → Bool) : InterpretabilityFormula P :=
  disjList (((Finset.univ : Finset (ι → Bool)).toList.filter f).map
    (minterm (Finset.univ : Finset ι).toList g))

private lemma propEval_dnfFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → InterpretabilityFormula P) (f : (ι → Bool) → Bool) (vVar : P → Bool)
    (vRhd : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval vVar vRhd (dnfFormula g f) = f (fun i ↦ propEval vVar vRhd (g i)) := by
  rw [Bool.eq_iff_iff]
  simp only [dnfFormula, propEval_disjList, List.any_map, List.any_eq_true, List.mem_filter,
    Finset.mem_toList, Function.comp_apply, propEval_minterm_eq_true_iff]
  exact ⟨fun ⟨a, ⟨_, hfa⟩, heq⟩ ↦ heq ▸ hfa, fun hf ↦ ⟨_, ⟨Finset.mem_univ _, hf⟩, rfl⟩⟩

private lemma derivesILM_iff_trans {Γ : Set (InterpretabilityFormula P)}
    {φ ψ χ : InterpretabilityFormula P}
    (h₁ : DerivesILM Γ (φ.iff ψ)) (h₂ : DerivesILM Γ (ψ.iff χ)) : DerivesILM Γ (φ.iff χ) := by
  refine .mp (.mp (.taut 0 (derivesCL_of_propEval fun v r ↦ ?_)) h₁) h₂
  simp only [propEval_imp, propEval_iff]
  cases propEval v r φ <;> cases propEval v r ψ <;> cases propEval v r χ <;> rfl

private lemma derivesILM_imp_congr {Γ : Set (InterpretabilityFormula P)}
    {α₁ α₂ β₁ β₂ : InterpretabilityFormula P}
    (hα : DerivesILM Γ (α₁.iff α₂)) (hβ : DerivesILM Γ (β₁.iff β₂)) :
    DerivesILM Γ ((α₁.imp β₁).iff (α₂.imp β₂)) := by
  refine .mp (.mp (.taut 0 (derivesCL_of_propEval fun v r ↦ ?_)) hα) hβ
  simp only [propEval_imp, propEval_iff]
  cases propEval v r α₁ <;> cases propEval v r α₂ <;>
    cases propEval v r β₁ <;> cases propEval v r β₂ <;> rfl

private lemma derivesILM_box_of_singleton {θ χ : InterpretabilityFormula P}
    (h : DerivesILM {θ} χ) : DerivesILM {θ.box} χ.box := by
  have h0 : DerivesILM ∅ (θ.imp χ) := (derivesILM_imp_iff ∅ θ χ).mpr (by simpa using h)
  have h1 : DerivesILM ∅ (θ.box.imp χ.box) := h0.nec.box_mono
  simpa using (derivesILM_imp_iff ∅ θ.box χ.box).mp h1

/-- Syntactic local tabularity of $\mathbf{ILM}_n$: over a finite type `P` of propositional
variables, for every `n : ℕ` there exists a finite set `X` of formulas containing a
`DerivesILM {boxIter n bot}`-equivalent representative for every interpretability formula. -/
theorem exists_finset_equiv_ILMn [Finite P] (n : ℕ) :
    ∃ X : Finset (InterpretabilityFormula P),
      ∀ φ : InterpretabilityFormula P, ∃ ψ ∈ X, DerivesILM {boxIter n bot} (φ.iff ψ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  induction n with
  | zero =>
    exact ⟨{bot}, fun φ ↦ ⟨bot, Finset.mem_singleton_self bot,
      .of_derivesCL (.mp (DerivesCL.efq _ _) (.hyp rfl))⟩⟩
  | succ n ih =>
    obtain ⟨Xn, hXn⟩ := ih
    let ι := P ⊕ ({α // α ∈ Xn} × {β // β ∈ Xn})
    let g : ι → InterpretabilityFormula P := Sum.elim var (fun p ↦ p.1.val.rhd p.2.val)
    refine ⟨(Finset.univ : Finset ((ι → Bool) → Bool)).image (dnfFormula g), fun φ ↦ ?_⟩
    suffices hdnf : ∃ f : (ι → Bool) → Bool,
        DerivesILM {boxIter (n + 1) bot} (φ.iff (dnfFormula g f)) by
      obtain ⟨f, hf⟩ := hdnf
      exact ⟨dnfFormula g f, Finset.mem_image_of_mem _ (Finset.mem_univ f), hf⟩
    induction φ with
    | var p =>
      exact ⟨fun a ↦ a (Sum.inl p), .taut 0 (derivesCL_of_propEval fun _ _ ↦ by
        simp [propEval_dnfFormula, g])⟩
    | bot =>
      exact ⟨fun _ ↦ false, .taut 0 (derivesCL_of_propEval fun _ _ ↦ by
        simp [propEval_dnfFormula])⟩
    | imp α β ihα ihβ =>
      obtain ⟨f₁, hf₁⟩ := ihα; obtain ⟨f₂, hf₂⟩ := ihβ
      have htaut : IsTautology (((dnfFormula g f₁).imp (dnfFormula g f₂)).iff
          (dnfFormula g fun a ↦ !f₁ a || f₂ a)) :=
        derivesCL_of_propEval fun v r ↦ by
          simp only [propEval_iff, propEval_imp, propEval_dnfFormula]
          cases f₁ (fun i ↦ propEval v r (g i)) <;> cases f₂ (fun i ↦ propEval v r (g i)) <;> rfl
      exact ⟨fun a ↦ !f₁ a || f₂ a,
        derivesILM_iff_trans (derivesILM_imp_congr hf₁ hf₂) (.taut 0 htaut)⟩
    | rhd α β _ _ =>
      obtain ⟨α', hα'mem, hα'⟩ := hXn α
      obtain ⟨β', hβ'mem, hβ'⟩ := hXn β
      have hcongr : DerivesILM {boxIter (n + 1) bot} ((α.rhd β).iff (α'.rhd β')) :=
        derivesILM_rhd_congr_ctx (derivesILM_box_of_singleton hα') (derivesILM_box_of_singleton hβ')
      exact ⟨fun a ↦ a (Sum.inr (⟨α', hα'mem⟩, ⟨β', hβ'mem⟩)),
        derivesILM_iff_trans hcongr
          (.taut 0 (derivesCL_of_propEval fun _ _ ↦ by simp [propEval_dnfFormula, g]))⟩

end LocalTabularityILM

/-! ### Generic tagged canonical Veltman model construction -/

section TaggedVeltman

variable {P : Type*}

private def boxCritRel (w u : Set (InterpretabilityFormula P))
    (C : InterpretabilityFormula P) : Prop :=
  (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w → ψ.box ∈ u) ∧
    (∀ γ : InterpretabilityFormula P, (γ.rhd C) ∈ w → γ.neg.box ∈ u)

private lemma critRel_to_boxCritRel {w u : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentILM w) (hu : IsMaximalConsistentILM u)
    {C : InterpretabilityFormula P} (h : critRel w u C) : boxCritRel w u C := by
  refine ⟨fun ψ hψ ↦ (h.1 ψ hψ).2, fun γ hγ ↦ ?_⟩
  have hdiaC : (γ.diamond.rhd C) ∈ w :=
    hw.mem_of_derivesILM ((DerivesILM.axJ5 γ).rhd_trans (.hyp hγ))
  have hneg : γ.diamond.neg ∈ u := h.2 γ.diamond hdiaC
  rw [diamond_def, hu.neg_mem_iff, hu.neg_mem_iff, Classical.not_not] at hneg
  exact hneg

private lemma boxCritRel_mono_box {a u v : Set (InterpretabilityFormula P)}
    {C : InterpretabilityFormula P} (h : boxCritRel a u C)
    (hsub : ∀ ψ : InterpretabilityFormula P, ψ.box ∈ u → ψ.box ∈ v) : boxCritRel a v C :=
  ⟨fun ψ hψ ↦ hsub ψ (h.1 ψ hψ), fun γ hγ ↦ hsub γ.neg (h.2 γ hγ)⟩

private lemma critRel_of_boxCritRel_glRel {a v t : Set (InterpretabilityFormula P)}
    {C : InterpretabilityFormula P} (h : boxCritRel a v C)
    (hgl : ∀ ψ : InterpretabilityFormula P, ψ.box ∈ v → ψ ∈ t ∧ ψ.box ∈ t) : critRel a t C :=
  ⟨fun ψ hψ ↦ hgl ψ (h.1 ψ hψ), fun γ hγ ↦ (hgl γ.neg (h.2 γ hγ)).1⟩

private inductive CritTag (α : Type*)
  | none
  | boxOnly (c : α)
  | full (c : α)

private def CritTag.val {α : Type*} : CritTag α → Option α
  | .none => Option.none
  | .boxOnly c => some c
  | .full c => some c

private lemma finite_critTag {α : Type*} [Finite α] : Finite (CritTag α) := by
  refine Finite.of_injective
    (fun t : CritTag α ↦ match t with
      | .none => (Option.none : Option (α × Bool))
      | .boxOnly c => some (c, false)
      | .full c => some (c, true)) ?_
  rintro (_ | c₁ | c₁) (_ | c₂ | c₂) h <;> cases h <;> rfl

section GenericFrame

variable {M : Set (Set (InterpretabilityFormula P))} {T : Type*}
  (form : T → InterpretabilityFormula P) (rk : {w // w ∈ M} → ℕ)

private def stepRel (w u : {w // w ∈ M}) : Prop :=
  (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w.val → ψ ∈ u.val ∧ ψ.box ∈ u.val) ∧ rk u < rk w

private def tagOk (a w : {w // w ∈ M}) : CritTag T → Prop
  | .none => True
  | .boxOnly c => rk w < rk a ∧ boxCritRel a.val w.val (form c)
  | .full c => stepRel rk a w ∧ critRel a.val w.val (form c)

private lemma tagOk_to_boxCrit {a w : {w // w ∈ M}}
    (ha : IsMaximalConsistentILM a.val) (hw : IsMaximalConsistentILM w.val)
    {t : CritTag T} (ht : tagOk form rk a w t) {c : T} (hc : t.val = some c) :
    rk w < rk a ∧ boxCritRel a.val w.val (form c) := by
  cases t with
  | none => cases hc
  | boxOnly c' => cases hc; exact ht
  | full c' => cases hc; exact ⟨ht.1.2, critRel_to_boxCritRel ha hw ht.2⟩

private abbrev TaggedWorld :=
  { p : {w // w ∈ M} × ({w // w ∈ M} → CritTag T) // ∀ a, tagOk form rk a p.1 (p.2 a) }

private lemma taggedWorld_self_none (x : TaggedWorld form rk) : x.val.2 x.val.1 = .none := by
  have hok := x.property x.val.1
  cases h : x.val.2 x.val.1 with
  | none => rfl
  | boxOnly c => rw [h] at hok; exact absurd hok.1 (Nat.lt_irrefl _)
  | full c => rw [h] at hok; exact absurd hok.1.2 (Nat.lt_irrefl _)

private def taggedRel (x y : TaggedWorld form rk) : Prop :=
  stepRel rk x.val.1 y.val.1 ∧ ∀ a c, (x.val.2 a).val = some c → y.val.2 a = .full c

private def taggedSrel (x y z : TaggedWorld form rk) : Prop :=
  taggedRel form rk x y ∧ taggedRel form rk x z ∧
    (∀ ψ : InterpretabilityFormula P, ψ.box ∈ y.val.1.val → ψ.box ∈ z.val.1.val) ∧
    (∀ c, y.val.2 x.val.1 = .full c → z.val.2 x.val.1 = .full c) ∧
    (∀ a c, (y.val.2 a).val = some c → (z.val.2 a).val = some c)

private def taggedVeltmanModel (hrk_mono : ∀ u v : {w // w ∈ M},
    (∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val) → rk v ≤ rk u)
    (w₀ : {w // w ∈ M}) : ValuedVeltmanFrame (TaggedWorld form rk) P where
  rel := taggedRel form rk
  srel := taggedSrel form rk
  wf_inv := Subrelation.wf (fun h ↦ h.1.2)
    (InvImage.wf (fun x : TaggedWorld form rk ↦ rk x.val.1) wellFounded_lt)
  srel_mem_left h := h.1
  srel_mem_right h := h.2.1
  srel_refl h := ⟨h, h, fun _ hψ ↦ hψ, fun _ hc ↦ hc, fun _ _ hc ↦ hc⟩
  srel_trans h₁ h₂ :=
    ⟨h₁.1, h₂.2.1, fun ψ hψ ↦ h₂.2.2.1 ψ (h₁.2.2.1 ψ hψ),
      fun c hc ↦ h₂.2.2.2.1 c (h₁.2.2.2.1 c hc), fun a c hc ↦ h₂.2.2.2.2 a c (h₁.2.2.2.2 a c hc)⟩
  rel_trans_srel hxy hyz := by
    refine ⟨hxy, ⟨⟨fun ψ hψ ↦ hyz.1.1 ψ (hxy.1.1 ψ hψ).2, Nat.lt_trans hyz.1.2 hxy.1.2⟩,
      fun a c hca ↦ hyz.2 a c (by rw [hxy.2 a c hca]; rfl)⟩,
      fun ψ hψ ↦ (hyz.1.1 ψ hψ).2, fun c hc ↦ hyz.2 _ c (by rw [hc]; rfl),
      fun a c hc ↦ by rw [hyz.2 a c hc]; rfl⟩
  srel_rel_trans hxyz hzt := by
    refine ⟨⟨fun ψ hψ ↦ hzt.1.1 ψ (hxyz.2.2.1 ψ hψ),
      Nat.lt_of_lt_of_le hzt.1.2 (hrk_mono _ _ hxyz.2.2.1)⟩,
      fun a c hc ↦ hzt.2 a c (hxyz.2.2.2.2 a c hc)⟩
  nonempty := ⟨⟨(w₀, fun _ ↦ .none), fun _ ↦ trivial⟩⟩
  val p := {x | var p ∈ x.val.1.val}

private lemma taggedVeltmanModel_satisfies_iff
    (hM : ∀ w : {w // w ∈ M}, IsMaximalConsistentILM w.val)
    (hrk_mono : ∀ u v : {w // w ∈ M},
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val) → rk v ≤ rk u)
    (w₀ : {w // w ∈ M}) (Q : InterpretabilityFormula P → Prop)
    (hQ_imp : ∀ {α β}, Q (α.imp β) → Q α ∧ Q β)
    (hQ_rhd : ∀ {α β}, Q (α.rhd β) → Q α ∧ Q β)
    (hW1 : ∀ (w : {w // w ∈ M}) (A B : InterpretabilityFormula P), Q (A.rhd B) → (A.rhd B) ∉ w.val →
      ∃ (u : {w // w ∈ M}) (c : T), stepRel rk w u ∧ critRel w.val u.val (form c) ∧ A ∈ u.val ∧
        ∀ v : {w // w ∈ M}, critRel w.val v.val (form c) → B ∉ v.val)
    (hW2 : ∀ (w u : {w // w ∈ M}) (A B : InterpretabilityFormula P),
      Q (A.rhd B) → (A.rhd B) ∈ w.val → stepRel rk w u → A ∈ u.val →
      (∀ c : T, critRel w.val u.val (form c) →
        ∃ v : {w // w ∈ M}, stepRel rk w v ∧ critRel w.val v.val (form c) ∧ B ∈ v.val ∧
          ∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val) ∧
      (∃ v : {w // w ∈ M}, stepRel rk w v ∧ B ∈ v.val ∧
        ∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val))
    {ψ : InterpretabilityFormula P} (hψ : Q ψ) (x : TaggedWorld form rk) :
    (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x ψ ↔ ψ ∈ x.val.1.val := by
  classical
  induction ψ generalizing x with
  | var p => rfl
  | bot => exact ⟨False.elim, (hM x.val.1).bot_not_mem⟩
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := hQ_imp hψ
    simp only [ValuedVeltmanFrame.satisfies_imp, ihα hα x, ihβ hβ x, (hM x.val.1).imp_mem_iff]
  | rhd A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hQ_rhd hψ
    simp only [ValuedVeltmanFrame.satisfies_rhd]
    refine ⟨fun hsat ↦ ?_, fun hrhd y hxy hyA ↦ ?_⟩
    · by_contra hnot
      obtain ⟨u, c₀, hwu, hcrit, hAu, hnoB⟩ := hW1 x.val.1 A B hψ hnot
      let g : {w // w ∈ M} → CritTag T := fun a ↦
        if a = x.val.1 then .full c₀
        else match (x.val.2 a).val with | some c => .full c | Option.none => .none
      have hgOk : ∀ a, tagOk form rk a u (g a) := by
        intro a; dsimp only [g]
        split_ifs with hax
        · subst hax; exact ⟨hwu, hcrit⟩
        · cases hval : (x.val.2 a).val with
          | none => trivial
          | some c =>
            obtain ⟨hrka, hbc⟩ := tagOk_to_boxCrit form rk (hM a) (hM x.val.1) (x.property a) hval
            exact ⟨⟨fun ψ hψ ↦ hwu.1 ψ (hbc.1 ψ hψ), Nat.lt_trans hwu.2 hrka⟩,
              critRel_of_boxCritRel_glRel hbc hwu.1⟩
      let y : TaggedWorld form rk := ⟨(u, g), hgOk⟩
      have hxy : taggedRel form rk x y := by
        refine ⟨hwu, fun a c hca ↦ ?_⟩
        have hne : a ≠ x.val.1 := by
          rintro rfl; rw [taggedWorld_self_none form rk x] at hca; cases hca
        simp [y, g, hne, hca]
      obtain ⟨z, hxyz, hzB⟩ := hsat y hxy ((ihA hA y).mpr hAu)
      have hzw : z.val.2 x.val.1 = .full c₀ := hxyz.2.2.2.1 c₀ (by simp [y, g])
      have hcritZ : critRel x.val.1.val z.val.1.val (form c₀) := by
        have hok := z.property x.val.1; rw [hzw] at hok; exact hok.2
      exact hnoB z.val.1 hcritZ ((ihB hB z).mp hzB)
    · have hAu : A ∈ y.val.1.val := (ihA hA y).mp hyA
      obtain ⟨h2a, h2b⟩ := hW2 x.val.1 y.val.1 A B hψ hrhd hxy.1 hAu
      have hvEx : ∃ v : {w // w ∈ M}, stepRel rk x.val.1 v ∧ B ∈ v.val ∧
          (∀ ψ : InterpretabilityFormula P, ψ.box ∈ y.val.1.val → ψ.box ∈ v.val) ∧
          (∀ c, y.val.2 x.val.1 = .full c → critRel x.val.1.val v.val (form c)) := by
        cases hgy : y.val.2 x.val.1 with
        | full c₀ =>
          have hcritY : critRel x.val.1.val y.val.1.val (form c₀) := by
            have hok := y.property x.val.1; rw [hgy] at hok; exact hok.2
          obtain ⟨v, hwv, hcritV, hBv, hbox⟩ := h2a c₀ hcritY
          exact ⟨v, hwv, hBv, hbox, fun c hc ↦ by cases hc; exact hcritV⟩
        | none | boxOnly _ =>
          obtain ⟨v, hwv, hBv, hbox⟩ := h2b
          exact ⟨v, hwv, hBv, hbox, fun _ hc ↦ by cases hc⟩
      obtain ⟨v, hwv, hBv, hbox, hcritFull⟩ := hvEx
      let h : {w // w ∈ M} → CritTag T := fun a ↦
        match (x.val.2 a).val with
        | some c => .full c
        | Option.none =>
          if a = x.val.1 then
            match y.val.2 x.val.1 with
            | .full c => .full c | .boxOnly c => .boxOnly c | .none => .none
          else match (y.val.2 a).val with | some c => .boxOnly c | Option.none => .none
      have hhOk : ∀ a, tagOk form rk a v (h a) := by
        intro a; dsimp only [h]
        cases hxf : (x.val.2 a).val with
        | some c =>
          obtain ⟨hrka, hbc⟩ := tagOk_to_boxCrit form rk (hM a) (hM x.val.1) (x.property a) hxf
          exact ⟨⟨fun ψ hψ ↦ hwv.1 ψ (hbc.1 ψ hψ), Nat.lt_trans hwv.2 hrka⟩,
            critRel_of_boxCritRel_glRel hbc hwv.1⟩
        | none =>
          split_ifs with hax
          · subst hax
            cases hgy : y.val.2 x.val.1 with
            | none => trivial
            | boxOnly c =>
              obtain ⟨hrka, hbc⟩ :=
                  tagOk_to_boxCrit form rk (hM x.val.1) (hM y.val.1) (y.property x.val.1)
                (by rw [hgy]; rfl)
              exact ⟨Nat.lt_of_le_of_lt (hrk_mono _ _ hbox) hrka, boxCritRel_mono_box hbc hbox⟩
            | full c => exact ⟨hwv, hcritFull c hgy⟩
          · cases hyf : (y.val.2 a).val with
            | none => trivial
            | some c =>
              obtain ⟨hrka, hbc⟩ := tagOk_to_boxCrit form rk (hM a) (hM y.val.1) (y.property a) hyf
              exact ⟨Nat.lt_of_le_of_lt (hrk_mono _ _ hbox) hrka, boxCritRel_mono_box hbc hbox⟩
      let z : TaggedWorld form rk := ⟨(v, h), hhOk⟩
      refine ⟨z, ⟨hxy, ⟨hwv, fun a c hca ↦ by simp [z, h, hca]⟩, hbox, fun c hc ↦ ?_,
        fun a c hca ↦ ?_⟩, (ihB hB z).mpr hBv⟩
      · have hxnone : (x.val.2 x.val.1).val = Option.none := by
          rw [taggedWorld_self_none form rk x]; rfl
        simp [z, h, hxnone, hc]
      · dsimp only [z, h]
        cases hxf : (x.val.2 a).val with
        | some c' =>
          have hgy := hxy.2 a c' hxf
          rw [hgy] at hca; cases hca; rfl
        | none =>
          split_ifs with hax
          · subst hax
            cases hgy : y.val.2 x.val.1 <;> rw [hgy] at hca <;> exact hca
          · rw [hca]; rfl

end GenericFrame

/-! ### Bounded-depth reduction and finite Veltman completeness -/

private lemma satisfies_boxIter_of_rk_lt
    {M : Set (Set (InterpretabilityFormula P))} {T : Type*}
    (form : T → InterpretabilityFormula P) (rk : {w // w ∈ M} → ℕ)
    (hrk_mono : ∀ u v : {w // w ∈ M},
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val) → rk v ≤ rk u)
    (w₀ : {w // w ∈ M}) :
    ∀ (k : ℕ) (x : TaggedWorld form rk), rk x.val.1 < k →
      (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x (boxIter k .bot)
  | 0, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | k + 1, x, hlt => by
    rw [boxIter_succ, ValuedVeltmanFrame.satisfies_box]
    intro y hxy
    exact satisfies_boxIter_of_rk_lt form rk hrk_mono w₀ k y
      (Nat.lt_of_lt_of_le hxy.1.2 (Nat.lt_succ_iff.mp hlt))

private lemma exists_not_derivesILM_boxIter_imp {φ : InterpretabilityFormula P}
    (hnot : ¬ DerivesILM ∅ φ) :
    ∃ d : ℕ, ¬ DerivesILM ∅ ((boxIter (d + 1) .bot).imp φ) := by
  classical
  let S : Finset (InterpretabilityFormula P) := subformulas φ
  have hS : IsSubformulaClosed S := isSubformulaClosed_subformulas φ
  let BS : Finset (InterpretabilityFormula P) := S.image fun ψ ↦ ψ.neg.box
  let M : Set (Set (InterpretabilityFormula P)) := {w | IsMaximalConsistentILM w}
  let form : {ψ // ψ ∈ S} → InterpretabilityFormula P := Subtype.val
  let rk : {w // w ∈ M} → ℕ := fun w ↦ (BS.filter (· ∉ w.val)).card
  have hrk_mono : ∀ u v : {w // w ∈ M},
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val) → rk v ≤ rk u := by
    intro u v hsub
    refine Finset.card_le_card fun θ hθ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_image, BS] at hθ ⊢
    rcases hθ with ⟨⟨ψ, hψS, rfl⟩, hnotv⟩
    exact ⟨⟨ψ, hψS, rfl⟩, fun hinu ↦ hnotv (hsub ψ.neg hinu)⟩
  have hrk_lt : ∀ (w u : {w // w ∈ M}) (ψ : InterpretabilityFormula P),
      ψ ∈ S → (∀ χ, χ.box ∈ w.val → χ ∈ u.val ∧ χ.box ∈ u.val) →
      ψ ∈ u.val → ψ.neg.box ∈ u.val → rk u < rk w := by
    intro w u ψ hψS hgl hψu hboxu
    have hnotw : ψ.neg.box ∉ w.val := fun hin ↦
      (u.property.neg_mem_iff ψ).mp (hgl ψ.neg hin).1 hψu
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun θ hθ ↦ ?_, fun hEq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_image, BS] at hθ ⊢
      rcases hθ with ⟨⟨χ, hχS, rfl⟩, hnotu⟩
      exact ⟨⟨χ, hχS, rfl⟩, fun hinw ↦ hnotu (hgl χ.neg hinw).2⟩
    · have hmem : ψ.neg.box ∈ BS.filter (· ∉ w.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ψ, hψS, rfl⟩, hnotw⟩
      rw [← hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2 hboxu
  have hcons0 : IsConsistentILM {φ.neg} := fun hbot ↦
    hnot (.mp (.taut 0 (.axDNE φ)) ((derivesILM_imp_iff ∅ φ.neg .bot).mpr (by simpa using hbot)))
  obtain ⟨w₀Set, hw₀sub, hw₀MCS⟩ := exists_isMaximalConsistentILM_superset hcons0
  let w₀ : {w // w ∈ M} := ⟨w₀Set, hw₀MCS⟩
  let x₀ : TaggedWorld form rk := ⟨(w₀, fun _ ↦ .none), fun _ ↦ trivial⟩
  have htruth : (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x₀ φ ↔ φ ∈ w₀.val := by
    refine taggedVeltmanModel_satisfies_iff form rk (fun w ↦ w.property) hrk_mono w₀
      (fun ψ ↦ ψ ∈ S) (fun h ↦ hS.1 h) (fun h ↦ hS.2 h) ?_ ?_ (self_mem_subformulas φ) x₀
    · intro w A B hAB hnotAB
      obtain ⟨uSet, huMCS, hcrit, hAu, hboxA⟩ := exists_critRel_of_not_rhd_mem w.property hnotAB
      let u : {w // w ∈ M} := ⟨uSet, huMCS⟩
      refine ⟨u, ⟨B, (hS.2 hAB).2⟩, ⟨hcrit.1, hrk_lt w u A (hS.2 hAB).1 hcrit.1 hAu hboxA⟩,
        hcrit, hAu, fun v hcritV ↦ ?_⟩
      exact (v.property.neg_mem_iff B).mp (hcritV.2 B (w.property.theorem_mem
          (derivesILM_rhd_refl B)))
    · intro w u A B hAB hABw hwu hAu
      refine ⟨fun c hcrit ↦ ?_, ?_⟩
      · obtain ⟨vSet, hvMCS, hcritV, hBv, hboxB, hbox⟩ :=
          exists_critRel_of_rhd_mem w.property u.property hABw hcrit hAu
        let v : {w // w ∈ M} := ⟨vSet, hvMCS⟩
        exact ⟨v, ⟨hcritV.1, hrk_lt w v B (hS.2 hAB).2 hcritV.1 hBv hboxB⟩, hcritV, hBv, hbox⟩
      · obtain ⟨vSet, hvMCS, hcritV, hBv, hboxB, hbox⟩ :=
          exists_critRel_of_rhd_mem w.property u.property hABw
              ((critRel_bot_iff w.property).mpr hwu.1) hAu
        let v : {w // w ∈ M} := ⟨vSet, hvMCS⟩
        exact ⟨v, ⟨hcritV.1, hrk_lt w v B (hS.2 hAB).2 hcritV.1 hBv hboxB⟩, hBv, hbox⟩
  have hnsat : ¬ (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x₀ φ := fun hs ↦
    (hw₀MCS.neg_mem_iff φ).mp (hw₀sub rfl) (htruth.mp hs)
  have hboxSat :
      (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x₀ (boxIter (BS.card + 1) .bot) :=
    satisfies_boxIter_of_rk_lt form rk hrk_mono w₀ (BS.card + 1) x₀
      (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  exact ⟨BS.card, fun hder ↦ hnsat (sound_ILM_veltman _ hder x₀ hboxSat)⟩

private def transportValuedVeltmanFrame {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ValuedVeltmanFrame W₁ P) : ValuedVeltmanFrame W₂ P where
  rel x y := M.rel (e.symm x) (e.symm y)
  srel x y z := M.srel (e.symm x) (e.symm y) (e.symm z)
  wf_inv := InvImage.wf e.symm M.wf_inv
  srel_mem_left h := M.srel_mem_left h
  srel_mem_right h := M.srel_mem_right h
  srel_refl h := M.srel_refl h
  srel_trans h₁ h₂ := M.srel_trans h₁ h₂
  rel_trans_srel h₁ h₂ := M.rel_trans_srel h₁ h₂
  srel_rel_trans h₁ h₂ := M.srel_rel_trans h₁ h₂
  nonempty := M.nonempty.map e
  val p := e.symm ⁻¹' M.val p

private lemma satisfies_transport_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ValuedVeltmanFrame W₁ P) (w : W₁) (φ : InterpretabilityFormula P) :
    (transportValuedVeltmanFrame e M).Satisfies (e w) φ ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | var p => simp [transportValuedVeltmanFrame]
  | bot => rfl
  | imp α β ihα ihβ => simp [ihα w, ihβ w]
  | rhd α β ihα ihβ =>
    simp only [ValuedVeltmanFrame.satisfies_rhd]
    refine ⟨fun h v hwv hvα ↦ ?_, fun h v hwv hvα ↦ ?_⟩
    · have hwv' : (transportValuedVeltmanFrame e M).rel (e w) (e v) := by
        simpa [transportValuedVeltmanFrame] using hwv
      obtain ⟨z, hsz, hzβ⟩ := h (e v) hwv' ((ihα v).mpr hvα)
      refine ⟨e.symm z, by simpa [transportValuedVeltmanFrame] using hsz, ?_⟩
      exact (ihβ (e.symm z)).mp (by simpa using hzβ)
    · have hwv' : M.rel w (e.symm v) := by simpa [transportValuedVeltmanFrame] using hwv
      have hvα' : M.Satisfies (e.symm v) α := (ihα (e.symm v)).mp (by simpa using hvα)
      obtain ⟨z, hsz, hzβ⟩ := h (e.symm v) hwv' hvα'
      exact ⟨e z, by simpa [transportValuedVeltmanFrame] using hsz, (ihβ z).mpr hzβ⟩

private lemma exists_fin_countermodel_of_finite_not_derivesILM_boxIter [Finite P]
    {m : ℕ} {φ : InterpretabilityFormula P} (hnot : ¬ DerivesILM ∅ ((boxIter (m + 1) .bot).imp φ)) :
    ∃ (n : ℕ) (M : ValuedVeltmanFrame (Fin (n + 1)) P) (w₀ : Fin (n + 1)),
      ¬ M.Satisfies w₀ φ := by
  classical
  obtain ⟨X, hX⟩ := exists_finset_equiv_ILMn (P := P) (m + 1)
  let M : Set (Set (InterpretabilityFormula P)) :=
    {w | IsMaximalConsistentILM w ∧ boxIter (m + 1) .bot ∈ w}
  have hM_fin : Finite {w // w ∈ M} := by
    let prof : {w // w ∈ M} → ({ψ // ψ ∈ X} → Bool) := fun w ψ ↦ decide (ψ.val ∈ w.val)
    refine Finite.of_injective prof fun w₁ w₂ hEq ↦ Subtype.ext (Set.ext fun ψ ↦ ?_)
    obtain ⟨ψ', hψ'X, hiff⟩ := hX ψ
    have h1 : (ψ.iff ψ') ∈ w₁.val :=
      w₁.property.1.mem_of_derivesILM (hiff.mono (Set.singleton_subset_iff.mpr w₁.property.2))
    have h2 : (ψ.iff ψ') ∈ w₂.val :=
      w₂.property.1.mem_of_derivesILM (hiff.mono (Set.singleton_subset_iff.mpr w₂.property.2))
    have hEq' : ψ' ∈ w₁.val ↔ ψ' ∈ w₂.val := by
      simpa [prof, decide_eq_decide] using congrFun hEq ⟨ψ', hψ'X⟩
    rw [(w₁.property.1.iff_mem_iff ψ ψ').mp h1, (w₂.property.1.iff_mem_iff ψ ψ').mp h2]
    exact hEq'
  let rk : {w // w ∈ M} → ℕ :=
      fun w ↦ Nat.find (⟨m + 1, w.property.2⟩ : ∃ k, boxIter k .bot ∈ w.val)
  have hrk_spec : ∀ w : {w // w ∈ M}, boxIter (rk w) .bot ∈ w.val :=
    fun w ↦ Nat.find_spec (⟨m + 1, w.property.2⟩ : ∃ k, boxIter k .bot ∈ w.val)
  have hrk_pos : ∀ w : {w // w ∈ M}, 0 < rk w := fun w ↦
    Nat.pos_of_ne_zero fun h0 ↦ w.property.1.bot_not_mem (by simpa [h0] using hrk_spec w)
  have hrk_mono : ∀ u v : {w // w ∈ M},
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ u.val → ψ.box ∈ v.val) → rk v ≤ rk u := by
    intro u v hsub
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hrk_pos u).ne'
    have hmem : boxIter (k + 1) .bot ∈ u.val := by simpa [hk] using hrk_spec u
    rw [hk]
    exact Nat.find_min' (⟨m + 1, v.property.2⟩ : ∃ j, boxIter j .bot ∈ v.val) (hsub _ hmem)
  have hrk_lt : ∀ w u : {w // w ∈ M},
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w.val → ψ ∈ u.val ∧ ψ.box ∈ u.val) →
          rk u < rk w := by
    intro w u hgl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hrk_pos w).ne'
    have hmem : boxIter (k + 1) .bot ∈ w.val := by simpa [hk] using hrk_spec w
    have hle : rk u ≤ k :=
      Nat.find_min' (⟨m + 1, u.property.2⟩ : ∃ j, boxIter j .bot ∈ u.val) (hgl _ hmem).1
    omega
  have hcons0 : IsConsistentILM {boxIter (m + 1) .bot, φ.neg} := by
    intro hbot
    have h1 : DerivesILM {boxIter (m + 1) .bot} φ := by
      have hne : DerivesILM (insert φ.neg {boxIter (m + 1) .bot}) .bot := by
        simpa [Set.pair_comm] using hbot
      exact .mp (.taut 0 (.axDNE φ)) ((derivesILM_imp_iff _ φ.neg .bot).mpr hne)
    exact hnot ((derivesILM_imp_iff ∅ (boxIter (m + 1) .bot) φ).mpr (by simpa using h1))
  obtain ⟨w₀Set, hw₀sub, hw₀MCS⟩ := exists_isMaximalConsistentILM_superset hcons0
  let w₀ : {w // w ∈ M} := ⟨w₀Set, hw₀MCS, hw₀sub (Or.inl rfl)⟩
  let form : {ψ // ψ ∈ X} → InterpretabilityFormula P := Subtype.val
  let _ : Finite (CritTag {ψ // ψ ∈ X}) := finite_critTag
  let _ : Fintype (TaggedWorld form rk) := Fintype.ofFinite (TaggedWorld form rk)
  let x₀ : TaggedWorld form rk := ⟨(w₀, fun _ ↦ .none), fun _ ↦ trivial⟩
  have htruth : (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x₀ φ ↔ φ ∈ w₀.val := by
    refine taggedVeltmanModel_satisfies_iff form rk (fun w ↦ w.property.1) hrk_mono w₀
      (fun _ ↦ True) (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ ⟨trivial, trivial⟩) ?_ ?_ trivial x₀
    · intro w A B _ hnotAB
      obtain ⟨B', hB'X, hBiff⟩ := hX B
      have hbox_d : DerivesILM (P := P) {boxIter (m + 1) .bot} (boxIter (m + 1) .bot).box :=
        .mp (.ax4 (boxIter m .bot)) (.hyp rfl)
      have hboxBiff : DerivesILM {boxIter (m + 1) .bot} (B.iff B').box :=
        .mp (((derivesILM_imp_iff ∅ _ _).mpr (by simpa using hBiff)).nec.box_mono.mono
          (Set.empty_subset _)) hbox_d
      have hboxAiff : DerivesILM {boxIter (m + 1) .bot} (A.iff A).box :=
        .taut 1 (derivesCL_of_propEval (φ := A.iff A) fun v r ↦ by
          simp only [propEval_iff]; cases propEval v r A <;> rfl)
      have hrhdIff : DerivesILM {boxIter (m + 1) .bot} ((A.rhd B).iff (A.rhd B')) :=
        derivesILM_rhd_congr_ctx hboxAiff hboxBiff
      have hnotAB' : (A.rhd B') ∉ w.val := fun hin ↦ hnotAB <|
        ((w.property.1.iff_mem_iff _ _).mp (w.property.1.mem_of_derivesILM
          (hrhdIff.mono (Set.singleton_subset_iff.mpr w.property.2)))).mpr hin
      obtain ⟨uSet, huMCS, hcrit, hAu, _⟩ := exists_critRel_of_not_rhd_mem w.property.1 hnotAB'
      let u : {w // w ∈ M} := ⟨uSet, huMCS, (hcrit.1 (boxIter m .bot) w.property.2).2⟩
      refine ⟨u, ⟨B', hB'X⟩, ⟨hcrit.1, hrk_lt w u hcrit.1⟩, hcrit, hAu, fun v hcritV hBv ↦ ?_⟩
      have hB'v : B' ∈ v.val := ((v.property.1.iff_mem_iff B B').mp (v.property.1.mem_of_derivesILM
        (hBiff.mono (Set.singleton_subset_iff.mpr v.property.2)))).mp hBv
      exact (v.property.1.neg_mem_iff B').mp
        (hcritV.2 B' (w.property.1.theorem_mem (derivesILM_rhd_refl B'))) hB'v
    · intro w u A B _ hABw hwu hAu
      refine ⟨fun c hcrit ↦ ?_, ?_⟩
      · obtain ⟨vSet, hvMCS, hcritV, hBv, _, hbox⟩ :=
          exists_critRel_of_rhd_mem w.property.1 u.property.1 hABw hcrit hAu
        let v : {w // w ∈ M} := ⟨vSet, hvMCS, (hcritV.1 (boxIter m .bot) w.property.2).2⟩
        exact ⟨v, ⟨hcritV.1, hrk_lt w v hcritV.1⟩, hcritV, hBv, hbox⟩
      · obtain ⟨vSet, hvMCS, hcritV, hBv, _, hbox⟩ :=
          exists_critRel_of_rhd_mem w.property.1 u.property.1 hABw
              ((critRel_bot_iff w.property.1).mpr hwu.1) hAu
        let v : {w // w ∈ M} := ⟨vSet, hvMCS, (hcritV.1 (boxIter m .bot) w.property.2).2⟩
        exact ⟨v, ⟨hcritV.1, hrk_lt w v hcritV.1⟩, hBv, hbox⟩
  have hnsat : ¬ (taggedVeltmanModel form rk hrk_mono w₀).Satisfies x₀ φ := fun hs ↦
    (hw₀MCS.neg_mem_iff φ).mp (hw₀sub (Or.inr rfl)) (htruth.mp hs)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x₀⟩).ne'
  let e : TaggedWorld form rk ≃ Fin (n + 1) :=
    (Fintype.equivFin (TaggedWorld form rk)).trans (finCongr hn)
  exact ⟨n, transportValuedVeltmanFrame e (taggedVeltmanModel form rk hrk_mono w₀), e x₀,
    fun hs ↦ hnsat ((satisfies_transport_iff e _ x₀ φ).mp hs)⟩

private def restrictVars [DecidableEq P] :
    (φ : InterpretabilityFormula P) → (S : Finset P) → vars φ ⊆ S →
      InterpretabilityFormula {p : P // p ∈ S}
  | .var p, _, h => .var ⟨p, h (by simp)⟩
  | .bot, _, _ => .bot
  | .imp α β, S, h =>
      (restrictVars α S (Finset.union_subset_left h)).imp
        (restrictVars β S (Finset.union_subset_right h))
  | .rhd α β, S, h =>
      (restrictVars α S (Finset.union_subset_left h)).rhd
        (restrictVars β S (Finset.union_subset_right h))

private lemma subst_restrictVars [DecidableEq P] (φ : InterpretabilityFormula P) (S : Finset P)
    (h : vars φ ⊆ S) : subst (fun p : {p // p ∈ S} ↦ var p.val) (restrictVars φ S h) = φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ihα ihβ => simp [restrictVars, ihα, ihβ]
  | rhd α β ihα ihβ => simp [restrictVars, ihα, ihβ]

private lemma satisfies_liftVal_iff [DecidableEq P] {W : Type*} {S : Finset P}
    (M₀ : ValuedVeltmanFrame W {p : P // p ∈ S}) (w : W)
    (ψ : InterpretabilityFormula {p : P // p ∈ S}) :
    ({ M₀ with val := fun p ↦ if hp : p ∈ S then M₀.val ⟨p, hp⟩ else ∅ } :
        ValuedVeltmanFrame W P).Satisfies w (subst (fun p ↦ var p.val) ψ) ↔ M₀.Satisfies w ψ := by
  induction ψ generalizing w with
  | var p => simp [p.property]
  | bot => rfl
  | imp α β ihα ihβ => simp [ihα w, ihβ w]
  | rhd α β ihα ihβ =>
    simp only [subst_rhd, ValuedVeltmanFrame.satisfies_rhd]
    refine forall₂_congr fun v _ ↦
      imp_congr (ihα v) (exists_congr fun z ↦ and_congr_right fun _ ↦ ihβ z)

/-- Finite Veltman countermodel completeness for $\mathbf{ILM}$ on `Fin (n + 1)`: every
non-theorem `φ` of $\mathbf{ILM}$ is refuted at some world of a finite converse well-founded
valued Veltman frame over `Fin (n + 1)`. -/
theorem exists_fin_countermodel_of_not_derivesILM {φ : InterpretabilityFormula P}
    (hnot : ¬ DerivesILM ∅ φ) :
    ∃ (n : ℕ) (M : ValuedVeltmanFrame (Fin (n + 1)) P) (w₀ : Fin (n + 1)),
      ¬ M.Satisfies w₀ φ := by
  classical
  let S : Finset P := vars φ
  let φ₀ : InterpretabilityFormula {p : P // p ∈ S} := restrictVars φ S Finset.Subset.rfl
  have hnot₀ : ¬ DerivesILM ∅ φ₀ := fun hd ↦ by
    have hsub := hd.subst (fun p : {p // p ∈ S} ↦ var p.val)
    rw [Set.image_empty, subst_restrictVars] at hsub
    exact hnot hsub
  obtain ⟨d, hnotd⟩ := exists_not_derivesILM_boxIter_imp hnot₀
  obtain ⟨n, M₀, w₀, hnsat₀⟩ := exists_fin_countermodel_of_finite_not_derivesILM_boxIter hnotd
  let M : ValuedVeltmanFrame (Fin (n + 1)) P :=
    { M₀ with val := fun p ↦ if hp : p ∈ S then M₀.val ⟨p, hp⟩ else ∅ }
  refine ⟨n, M, w₀, fun hsat ↦ hnsat₀ ?_⟩
  have hsat' : M.Satisfies w₀ (subst (fun p : {p // p ∈ S} ↦ var p.val) φ₀) := by
    simpa [φ₀, subst_restrictVars] using hsat
  exact (satisfies_liftVal_iff M₀ w₀ φ₀).mp hsat'

universe u v

/-- Soundness and finite Veltman completeness for $\mathbf{ILM}$ in an arbitrary world universe `v`:
a formula is a theorem of $\mathbf{ILM}$ iff it is valid in every finite valued Veltman frame. -/
theorem complete_ILM_finite_veltman {P : Type u} {φ : InterpretabilityFormula P} :
    DerivesILM ∅ φ ↔ ∀ (W : Type v) [Finite W] (M : ValuedVeltmanFrame W P), M.Valid φ := by
  refine ⟨fun h _ _ M ↦ sound_ILM_veltman M h, fun hval ↦ ?_⟩
  by_contra hnot
  obtain ⟨n, M, w₀, hnsat⟩ := exists_fin_countermodel_of_not_derivesILM hnot
  let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
  exact hnsat ((satisfies_transport_iff e M w₀ φ).mp
    (hval (ULift.{v} (Fin (n + 1))) (transportValuedVeltmanFrame e M) (e w₀)))

end TaggedVeltman

end InterpretabilityFormula

/-! ### Iterated-falsum characterization and non-vacuity separation witness -/

namespace ValuedVeltmanFrame

section BoundedHeight

variable {W P : Type*}

private lemma exists_isChain_of_relIter {R : W → W → Prop} :
    ∀ {k : ℕ} {x y : W}, KripkeFrame.relIter R k x y →
      ∃ l : List W, ∃ hne : l ≠ [], l.head hne = x ∧ l.length = k + 1 ∧ l.IsChain R
  | 0, x, _, hxy => by
    rw [KripkeFrame.relIter_zero] at hxy
    exact ⟨[x], List.cons_ne_nil x [], rfl, rfl, List.isChain_singleton x⟩
  | k + 1, x, _, hxy => by
    rw [KripkeFrame.relIter_succ] at hxy
    rcases hxy with ⟨t, hxt, hty⟩
    obtain ⟨l, hne, hhead, hlen, hchain⟩ := exists_isChain_of_relIter hty
    refine ⟨x :: l, List.cons_ne_nil x l, rfl, by simp [hlen], ?_⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons b l' =>
      simp only [List.head_cons] at hhead; subst hhead
      exact List.isChain_cons_cons.mpr ⟨hxt, hchain⟩

private lemma isChain_nodup_of_veltman (M : ValuedVeltmanFrame W P) {l : List W}
    (hl : l.IsChain M.rel) : l.Nodup := by
  let _ : IsTrans W M.rel := ⟨fun _ _ _ h₁ h₂ ↦ M.rel_trans h₁ h₂⟩
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    refine List.nodup_cons.mpr ⟨fun ha ↦ M.rel_irrefl a (hl.rel_cons ha), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons b l' => exact ih (List.isChain_cons_cons.mp hl).2

/-- On any finite valued Veltman frame `M`, the iterated falsum `boxIter (Fintype.card W) bot`
holds at every world `w`. -/
theorem satisfies_boxIter_card_bot [Fintype W] (M : ValuedVeltmanFrame W P) (w : W) :
    M.Satisfies w (InterpretabilityFormula.boxIter (Fintype.card W) .bot) := by
  rw [satisfies_boxIter]
  intro y hrel
  obtain ⟨l, _, _, hlen, hchain⟩ := exists_isChain_of_relIter hrel
  have hle := (isChain_nodup_of_veltman M hchain).length_le_card
  omega

end BoundedHeight

end ValuedVeltmanFrame

namespace InterpretabilityFormula

section IteratedFalsumAndSeparation

variable {P : Type*}

/-- Iterated-falsum characterization of $\mathbf{ILM}$-theoremhood: `∅ ⊢ φ` iff
`∅ ⊢ boxIter k bot → φ` for every `k : ℕ`. -/
theorem derivesILM_empty_iff_forall_boxIter_bot_imp {φ : InterpretabilityFormula P} :
    DerivesILM ∅ φ ↔ ∀ k : ℕ, DerivesILM ∅ ((boxIter k .bot).imp φ) := by
  refine ⟨fun h k ↦ .mp (.taut 0 (.axK φ (boxIter k .bot))) h, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨n, M, w₀, hnsat⟩ := exists_fin_countermodel_of_not_derivesILM hnot
  have hbot : M.Satisfies w₀ (boxIter (n + 1) .bot) := by
    simpa [Fintype.card_fin] using M.satisfies_boxIter_card_bot w₀
  exact hnsat (sound_ILM_veltman M (h (n + 1)) w₀ hbot)

/-- Separation witness: `var p ▷ ¬(var p)` is not derivable in $\mathbf{ILM}$. -/
theorem not_derivesILM_rhd_irrefl (p : P) :
    ¬ DerivesILM ∅ ((InterpretabilityFormula.var p).rhd (InterpretabilityFormula.var p).neg) := by
  let M : ValuedVeltmanFrame (Fin 2) P :=
    { rel := fun x y ↦ x = 0 ∧ y = 1
      srel := fun w u v ↦ w = 0 ∧ u = 1 ∧ v = 1
      wf_inv := Subrelation.wf (r := InvImage (· < ·) (fun x : Fin 2 ↦ 1 - x.val))
        (by rintro _ _ ⟨rfl, rfl⟩; change 1 - 1 < 1 - 0; omega) (InvImage.wf _ wellFounded_lt)
      srel_mem_left := fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩
      srel_mem_right := fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩
      srel_refl := fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h2⟩
      srel_trans := fun ⟨h1, h2, _⟩ ⟨_, _, h3⟩ ↦ ⟨h1, h2, h3⟩
      rel_trans_srel := fun ⟨_, h2⟩ ⟨h3, _⟩ ↦ absurd (h2.symm.trans h3) (by decide)
      srel_rel_trans := fun ⟨_, _, h3⟩ ⟨h4, _⟩ ↦ absurd (h3.symm.trans h4) (by decide)
      nonempty := ⟨0⟩
      val := fun _ ↦ {1} }
  intro hder
  obtain ⟨z, ⟨_, _, rfl⟩, hneg⟩ :=
    sound_ILM_veltman M hder 0 1 ⟨rfl, rfl⟩ (by simp [M])
  exact hneg (by simp [M])

end IteratedFalsumAndSeparation

end InterpretabilityFormula

end ModalLogic
