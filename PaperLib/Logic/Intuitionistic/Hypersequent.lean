module

public import PaperLib.Logic.Intuitionistic.Intermediate

/-!
# Propositional Hypersequent Calculi (`HLK`, `HLJ`, `HLJ'`, and Communication `(com)`)

Propositional hypersequent calculi and their syntactic, algebraic, and relational metatheory over
`P : Type u` following Avron (1987, 1991, 1996): list sequents and hypersequents (`Sequent`,
`Hypersequent`, `bigAndList`, `bigOrList`, `toFormula`), Gödel–Dummett logic (`GDProvable`,
prelinear Heyting algebras, upward-linear and linear Kripke completeness via
`HeytingSpectrum (IntLindenbaum (dummettSet P))`), parameterized calculi (`PropHyperRules`,
`PropHyperDeriv`, `PropHyperProves`, `mono`, `cutImp`, `mp`), and soundness and completeness
(`HLK` ↔ `CL`, `HLJ`/`HLJ'` ↔ `INT`, `HLJ + (com)`/`HLJ' + (com)` ↔ `GD`).

## Main declarations

- `IntFormula.Sequent`, `IntFormula.Hypersequent`, `IntFormula.bigAndList`,
  `IntFormula.bigOrList`, `IntFormula.Sequent.toFormula`, `IntFormula.Hypersequent.toFormula`.
- `IntFormula.dummettSet`, `IntFormula.GDProvable`,
  `IntFormula.GDProvable.iff_forall_prelinear_eval_eq_top`,
  `IntFormula.GDProvable.iff_forall_upwardLinear_partialOrder_validInKripke`,
  `IntFormula.GDProvable.empty_iff_forall_upwardLinear_kripkeValidOn`,
  `IntFormula.GDProvable.iff_forall_linearOrder_validInKripke`,
  `IntFormula.GDProvable.empty_iff_forall_linearOrder_kripkeValidOn`,
  `IntFormula.GDProvable.kripkeValidOn`.
- `IntFormula.PropHyperRules`, `IntFormula.hlkRules`, `IntFormula.hljRules`,
  `IntFormula.hlj'Rules`, `IntFormula.hljComRules`, `IntFormula.hlj'ComRules`,
  `IntFormula.PropHyperDeriv`, `IntFormula.PropHyperProves`, `IntFormula.PropHyperDeriv.mono`,
  `IntFormula.PropHyperProves.mono`, `IntFormula.PropHyperDeriv.cutImp`,
  `IntFormula.PropHyperDeriv.mp`.
- `IntFormula.intProvable_to_propHyperProves`, `IntFormula.hlkDne`,
  `IntFormula.PropHyperDeriv.finishDummett`, `IntFormula.hljComDummett`,
  `IntFormula.PropHyperDeriv.eval_eq_top`.
- `IntFormula.hlk_sound`, `IntFormula.hlk_sound_bool`, `IntFormula.hlk_complete`,
  `IntFormula.hlk_complete_bool`, `IntFormula.hlk_proves_iff_classicIntProvable`,
  `IntFormula.hlk_proves_iff_heytingValid_bool`, `IntFormula.hlj_sound`, `IntFormula.hlj'_sound`,
  `IntFormula.hlj_complete`, `IntFormula.hlj'_complete`, `IntFormula.hlj_proves_iff_intProvable`,
  `IntFormula.hlj'_proves_iff_intProvable`, `IntFormula.hlj_proves_iff_forall_heytingValid`,
  `IntFormula.hlj_proves_iff_forall_kripkeValidOn`,
  `IntFormula.hlj'_proves_iff_forall_heytingValid`,
  `IntFormula.hlj'_proves_iff_forall_kripkeValidOn`, `IntFormula.hljCom_sound`,
  `IntFormula.hlj'Com_sound`, `IntFormula.hljCom_complete`, `IntFormula.hlj'Com_complete`,
  `IntFormula.hljCom_proves_iff_gdProvable`, `IntFormula.hlj'Com_proves_iff_gdProvable`,
  `IntFormula.hljCom_proves_iff_forall_upwardLinear_kripkeValidOn`,
  `IntFormula.hlj'Com_proves_iff_forall_upwardLinear_kripkeValidOn`.

## References

* M. Dummett (1959), 'A propositional calculus with denumerable matrix', J. Symbolic Logic
  24(2), 97-106 — classical reference for Gödel-Dummett logic (GDProvable) missing in
  Hypersequent.lean.
* Takuma Imamura, Shuya Matsumoto, Shin Quawai, *Hypersequent Calculi for Intermediate Predicate
  Logics*, arXiv:2109.09591 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace IntFormula

/-! ### Sequents, Hypersequents, and Formula Interpretations -/

section SequentHypersequent
/-- Two-sided propositional sequent `Γ ⇒ Δ` over variable carrier `P : Type u`. -/
abbrev Sequent (P : Type u) : Type u := List (IntFormula P) × List (IntFormula P)

/-- Propositional hypersequent `S₁ | ⋯ | Sₙ` represented as a list of sequents. -/
abbrev Hypersequent (P : Type u) : Type u := List (Sequent P)
variable {P : Type u} {Q : Type v}
/-- Conjunction of a list of formulas (`[] ↦ ⊤`, `[φ] ↦ φ`, `φ :: ψ :: Γ ↦ φ ∧ ⋀ (ψ :: Γ)`). -/
def bigAndList : List (IntFormula P) → IntFormula P
  | [] => .top | [φ] => φ | φ :: ψ :: Γ => φ.and (bigAndList (ψ :: Γ))

@[simp, grind =] lemma bigAndList_nil : bigAndList ([] : List (IntFormula P)) = .top := rfl

@[simp, grind =] lemma bigAndList_singleton (φ : IntFormula P) : bigAndList [φ] = φ := rfl

@[simp, grind =] lemma bigAndList_cons_cons (φ ψ : IntFormula P) (Γ : List (IntFormula P)) :
    bigAndList (φ :: ψ :: Γ) = φ.and (bigAndList (ψ :: Γ)) := rfl

/-- Disjunction of a list of formulas (`[] ↦ ⊥`, `[φ] ↦ φ`, `φ :: ψ :: Δ ↦ φ ∨ ⋁ (ψ :: Δ)`). -/
def bigOrList : List (IntFormula P) → IntFormula P
  | [] => .bot | [φ] => φ | φ :: ψ :: Δ => φ.or (bigOrList (ψ :: Δ))

@[simp, grind =] lemma bigOrList_nil : bigOrList ([] : List (IntFormula P)) = .bot := rfl

@[simp, grind =] lemma bigOrList_singleton (φ : IntFormula P) : bigOrList [φ] = φ := rfl

@[simp, grind =] lemma bigOrList_cons_cons (φ ψ : IntFormula P) (Δ : List (IntFormula P)) :
    bigOrList (φ :: ψ :: Δ) = φ.or (bigOrList (ψ :: Δ)) := rfl

/-- Variable renaming commutes with `IntFormula.bigAndList`. -/
@[simp, grind =] theorem map_bigAndList (f : P → Q) (Γ : List (IntFormula P)) :
    (bigAndList Γ).map f = bigAndList (Γ.map (IntFormula.map f)) := by
  match Γ with | [] | [_] => rfl | _ :: ψ :: Γ => simp [map_bigAndList f (ψ :: Γ)]

/-- Variable renaming commutes with `IntFormula.bigOrList`. -/
@[simp, grind =] theorem map_bigOrList (f : P → Q) (Δ : List (IntFormula P)) :
    (bigOrList Δ).map f = bigOrList (Δ.map (IntFormula.map f)) := by
  match Δ with | [] | [_] => rfl | _ :: ψ :: Δ => simp [map_bigOrList f (ψ :: Δ)]

/-- Simultaneous substitution commutes with `IntFormula.bigAndList`. -/
@[simp, grind =] theorem bind_bigAndList (σ : P → IntFormula Q) (Γ : List (IntFormula P)) :
    (bigAndList Γ).bind σ = bigAndList (Γ.map (IntFormula.bind σ)) := by
  match Γ with | [] | [_] => rfl | _ :: ψ :: Γ => simp [bind_bigAndList σ (ψ :: Γ)]

/-- Simultaneous substitution commutes with `IntFormula.bigOrList`. -/
@[simp, grind =] theorem bind_bigOrList (σ : P → IntFormula Q) (Δ : List (IntFormula P)) :
    (bigOrList Δ).bind σ = bigOrList (Δ.map (IntFormula.bind σ)) := by
  match Δ with | [] | [_] => rfl | _ :: ψ :: Δ => simp [bind_bigOrList σ (ψ :: Δ)]

/-- Heyting evaluation of `bigAndList []` equals `⊤`. -/
@[grind =] theorem eval_bigAndList_nil {H : Type*} [HeytingAlgebra H] (v : P → H) :
    (bigAndList ([] : List (IntFormula P))).eval v = ⊤ := eval_top v

@[simp, grind =] theorem eval_bigAndList_cons {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) (Γ : List (IntFormula P)) :
    (bigAndList (φ :: Γ)).eval v = φ.eval v ⊓ (bigAndList Γ).eval v := by cases Γ <;> simp

@[simp, grind =] theorem eval_bigAndList_append {H : Type*} [HeytingAlgebra H] (v : P → H)
    (Γ₁ Γ₂ : List (IntFormula P)) : (bigAndList (Γ₁ ++ Γ₂)).eval v =
      (bigAndList Γ₁).eval v ⊓ (bigAndList Γ₂).eval v := by
  induction Γ₁ with | nil => simp | cons _ _ ih => simp [ih, inf_assoc]

/-- Heyting evaluation of `bigAndList Γ` as a right fold of meets. -/
theorem eval_bigAndList {H : Type*} [HeytingAlgebra H] (v : P → H) (Γ : List (IntFormula P)) :
    (bigAndList Γ).eval v = (Γ.map (IntFormula.eval v)).foldr (· ⊓ ·) ⊤ := by
  induction Γ with | nil => simp | cons _ _ ih => simp [ih]

/-- Heyting evaluation of `bigAndList` is invariant under list permutations. -/
theorem eval_bigAndList_perm {H : Type*} [HeytingAlgebra H] (v : P → H)
    {Γ₁ Γ₂ : List (IntFormula P)} (h : Γ₁.Perm Γ₂) :
    (bigAndList Γ₁).eval v = (bigAndList Γ₂).eval v := by
  induction h with
  | nil => rfl | cons _ _ ih => simp [ih]
  | swap => simp [inf_left_comm] | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp, grind =] theorem eval_bigOrList_nil {H : Type*} [HeytingAlgebra H] (v : P → H) :
    (bigOrList ([] : List (IntFormula P))).eval v = ⊥ := rfl

@[simp, grind =] theorem eval_bigOrList_cons {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) (Δ : List (IntFormula P)) :
    (bigOrList (φ :: Δ)).eval v = φ.eval v ⊔ (bigOrList Δ).eval v := by cases Δ <;> simp

@[simp, grind =] theorem eval_bigOrList_append {H : Type*} [HeytingAlgebra H] (v : P → H)
    (Δ₁ Δ₂ : List (IntFormula P)) : (bigOrList (Δ₁ ++ Δ₂)).eval v =
      (bigOrList Δ₁).eval v ⊔ (bigOrList Δ₂).eval v := by
  induction Δ₁ with | nil => simp | cons _ _ ih => simp [ih, sup_assoc]

/-- Heyting evaluation of `bigOrList Δ` as a right fold of joins. -/
theorem eval_bigOrList {H : Type*} [HeytingAlgebra H] (v : P → H) (Δ : List (IntFormula P)) :
    (bigOrList Δ).eval v = (Δ.map (IntFormula.eval v)).foldr (· ⊔ ·) ⊥ := by
  induction Δ with | nil => simp | cons _ _ ih => simp [ih]

/-- Heyting evaluation of `bigOrList` is invariant under list permutations. -/
theorem eval_bigOrList_perm {H : Type*} [HeytingAlgebra H] (v : P → H)
    {Δ₁ Δ₂ : List (IntFormula P)} (h : Δ₁.Perm Δ₂) :
    (bigOrList Δ₁).eval v = (bigOrList Δ₂).eval v := by
  induction h with
  | nil => rfl | cons _ _ ih => simp [ih]
  | swap => simp [sup_left_comm] | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp, grind =] theorem forces_bigAndList_iff {W : Type*} [Preorder W] (V : P → UpperSet W)
    (w : W) (Γ : List (IntFormula P)) : Forces V w (bigAndList Γ) ↔ ∀ φ ∈ Γ, Forces V w φ := by
  match Γ with | [] | [_] => simp | _ :: ψ :: Γ => simp [forces_bigAndList_iff V w (ψ :: Γ)]

@[simp, grind =] theorem forces_bigOrList_iff {W : Type*} [Preorder W] (V : P → UpperSet W)
    (w : W) (Δ : List (IntFormula P)) : Forces V w (bigOrList Δ) ↔ ∃ φ ∈ Δ, Forces V w φ := by
  match Δ with | [] | [_] => simp | _ :: ψ :: Δ => simp [forces_bigOrList_iff V w (ψ :: Δ)]

private lemma empty_intProvable_biimp_of_eval {φ ψ : IntFormula P}
    (h : ∀ (H : Type u) [HeytingAlgebra H] (v : P → H), φ.eval v = ψ.eval v) :
    IntProvable (∅ : Set (IntFormula P)) (φ.biimp ψ) :=
  IntProvable.iff_forall_eval_eq_top.mpr fun H _ v _ ↦ (eval_biimp_eq_top_iff v _ _).mpr (h H v)

/-- Intuitionistic bi-implication `bigAndList (φ :: Γ) ↔ φ ∧ bigAndList Γ`. -/
theorem bigAndList_cons_biimp (φ : IntFormula P) (Γ : List (IntFormula P)) : IntProvable
    (∅ : Set (IntFormula P)) ((bigAndList (φ :: Γ)).biimp (φ.and (bigAndList Γ))) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ by rw [eval_bigAndList_cons, eval_and]

/-- Intuitionistic bi-implication `bigAndList (Γ₁ ++ Γ₂) ↔ bigAndList Γ₁ ∧ bigAndList Γ₂`. -/
theorem bigAndList_append_biimp (Γ₁ Γ₂ : List (IntFormula P)) :
    IntProvable (∅ : Set (IntFormula P))
      ((bigAndList (Γ₁ ++ Γ₂)).biimp ((bigAndList Γ₁).and (bigAndList Γ₂))) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ by rw [eval_bigAndList_append, eval_and]

/-- Intuitionistic bi-implication between `bigAndList` of permuted lists. -/
theorem bigAndList_perm_biimp {Γ₁ Γ₂ : List (IntFormula P)} (h : Γ₁.Perm Γ₂) :
    IntProvable (∅ : Set (IntFormula P)) ((bigAndList Γ₁).biimp (bigAndList Γ₂)) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ eval_bigAndList_perm v h

/-- Intuitionistic bi-implication `bigOrList (φ :: Δ) ↔ φ ∨ bigOrList Δ`. -/
theorem bigOrList_cons_biimp (φ : IntFormula P) (Δ : List (IntFormula P)) : IntProvable
    (∅ : Set (IntFormula P)) ((bigOrList (φ :: Δ)).biimp (φ.or (bigOrList Δ))) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ by rw [eval_bigOrList_cons, eval_or]

/-- Intuitionistic bi-implication `bigOrList (Δ₁ ++ Δ₂) ↔ bigOrList Δ₁ ∨ bigOrList Δ₂`. -/
theorem bigOrList_append_biimp (Δ₁ Δ₂ : List (IntFormula P)) :
    IntProvable (∅ : Set (IntFormula P))
      ((bigOrList (Δ₁ ++ Δ₂)).biimp ((bigOrList Δ₁).or (bigOrList Δ₂))) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ by rw [eval_bigOrList_append, eval_or]

/-- Intuitionistic bi-implication between `bigOrList` of permuted lists. -/
theorem bigOrList_perm_biimp {Δ₁ Δ₂ : List (IntFormula P)} (h : Δ₁.Perm Δ₂) :
    IntProvable (∅ : Set (IntFormula P)) ((bigOrList Δ₁).biimp (bigOrList Δ₂)) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ eval_bigOrList_perm v h

/-- Formula interpretation `(⋀ Γ) → (⋁ Δ)` of a propositional sequent `S = (Γ, Δ)`. -/
def Sequent.toFormula (S : Sequent P) : IntFormula P := (bigAndList S.1).imp (bigOrList S.2)

lemma Sequent.toFormula_def (S : Sequent P) :
    S.toFormula = (bigAndList S.1).imp (bigOrList S.2) := rfl

@[simp, grind =] lemma Sequent.toFormula_mk (Γ Δ : List (IntFormula P)) :
    Sequent.toFormula (Γ, Δ) = (bigAndList Γ).imp (bigOrList Δ) := rfl

@[simp, grind =] theorem Sequent.eval_toFormula {H : Type*} [HeytingAlgebra H] (v : P → H)
    (S : Sequent P) : S.toFormula.eval v = (bigAndList S.1).eval v ⇨ (bigOrList S.2).eval v := rfl

@[simp, grind =] theorem Sequent.forces_toFormula_iff {W : Type*} [Preorder W]
    (V : P → UpperSet W) (w : W) (S : Sequent P) : Forces V w S.toFormula ↔
      ∀ ⦃u : W⦄, w ≤ u → (∀ φ ∈ S.1, Forces V u φ) → ∃ ψ ∈ S.2, Forces V u ψ := by
  simp [Sequent.toFormula_def]

@[simp, grind =] theorem Sequent.map_toFormula (f : P → Q) (S : Sequent P) :
    S.toFormula.map f =
      Sequent.toFormula (S.1.map (IntFormula.map f), S.2.map (IntFormula.map f)) := by
  simp [Sequent.toFormula_def]

/-- Sequent formula interpretation is invariant up to intuitionistic bi-implication under
permutations of both antecedent and succedent. -/
theorem Sequent.toFormula_perm {S₁ S₂ : Sequent P} (h₁ : S₁.1.Perm S₂.1) (h₂ : S₁.2.Perm S₂.2) :
    IntProvable (∅ : Set (IntFormula P)) (S₁.toFormula.biimp S₂.toFormula) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ by
    rw [Sequent.eval_toFormula, Sequent.eval_toFormula, eval_bigAndList_perm v h₁,
      eval_bigOrList_perm v h₂]

/-- Formula interpretation `⋁ᵢ ((⋀ Γᵢ) → (⋁ Δᵢ))` of a hypersequent `G`. -/
def Hypersequent.toFormula (G : Hypersequent P) : IntFormula P :=
  bigOrList (G.map Sequent.toFormula)

lemma Hypersequent.toFormula_def (G : Hypersequent P) :
    G.toFormula = bigOrList (G.map Sequent.toFormula) := rfl

@[simp, grind =] lemma Hypersequent.toFormula_nil :
    Hypersequent.toFormula ([] : Hypersequent P) = .bot := rfl

@[simp, grind =] lemma Hypersequent.toFormula_singleton (S : Sequent P) :
    Hypersequent.toFormula [S] = S.toFormula := rfl

@[simp, grind =] theorem Hypersequent.eval_toFormula_cons {H : Type*} [HeytingAlgebra H]
    (v : P → H) (S : Sequent P) (G : Hypersequent P) :
    (Hypersequent.toFormula (S :: G)).eval v = S.toFormula.eval v ⊔ G.toFormula.eval v := by
  rw [Hypersequent.toFormula_def, List.map_cons, eval_bigOrList_cons, Hypersequent.toFormula_def]

@[simp, grind =] theorem Hypersequent.eval_toFormula_append {H : Type*} [HeytingAlgebra H]
    (v : P → H) (G₁ G₂ : Hypersequent P) :
    (Hypersequent.toFormula (G₁ ++ G₂)).eval v = G₁.toFormula.eval v ⊔ G₂.toFormula.eval v := by
  rw [Hypersequent.toFormula_def, List.map_append, eval_bigOrList_append,
    Hypersequent.toFormula_def, Hypersequent.toFormula_def]

@[simp, grind =] theorem Hypersequent.forces_toFormula_iff {W : Type*} [Preorder W]
    (V : P → UpperSet W) (w : W) (G : Hypersequent P) :
    Forces V w G.toFormula ↔ ∃ S ∈ G, Forces V w S.toFormula := by
  rw [Hypersequent.toFormula_def, forces_bigOrList_iff]; simp

/-- Hypersequent formula interpretation is invariant up to intuitionistic bi-implication under
permutations of components. -/
theorem Hypersequent.toFormula_perm {G₁ G₂ : Hypersequent P} (h : G₁.Perm G₂) :
    IntProvable (∅ : Set (IntFormula P)) (G₁.toFormula.biimp G₂.toFormula) :=
  empty_intProvable_biimp_of_eval fun _ _ v ↦ by
    rw [Hypersequent.toFormula_def, Hypersequent.toFormula_def]
    exact eval_bigOrList_perm v (h.map Sequent.toFormula)
end SequentHypersequent

/-! ### Gödel–Dummett Propositional Logic (`GDProvable`) -/

section GodelDummett
variable {P : Type u} {Q : Type v}
/-- Set of all Gödel–Dummett prelinearity axiom instances `(α → β) ∨ (β → α)`. -/
def dummettSet (P : Type u) : Set (IntFormula P) :=
  {θ | ∃ α β : IntFormula P, θ = IntFormula.dummett α β}

lemma dummettSet_def (P : Type u) :
    dummettSet P = {θ | ∃ α β : IntFormula P, θ = IntFormula.dummett α β} := rfl

@[simp, grind =] lemma mem_dummettSet_iff {θ : IntFormula P} :
    θ ∈ dummettSet P ↔ ∃ α β : IntFormula P, θ = IntFormula.dummett α β := Iff.rfl

/-- Gödel–Dummett propositional provability `GDProvable Γ φ` (`Γ ⊢_GD φ`), defined as
intuitionistic provability from `Γ ∪ dummettSet P`. -/
def GDProvable (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  IntProvable (Γ ∪ dummettSet P) φ

lemma gdProvable_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    GDProvable Γ φ = IntProvable (Γ ∪ dummettSet P) φ := rfl

@[grind =] theorem gdProvable_iff {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    GDProvable Γ φ ↔ IntProvable (Γ ∪ dummettSet P) φ := Iff.rfl

namespace GDProvable
variable {Γ Δ : Set (IntFormula P)} {φ ψ χ : IntFormula P}
/-- Hypothesis rule for `GDProvable`. -/
theorem hyp (h : φ ∈ Γ) : GDProvable Γ φ := IntProvable.hyp (Set.mem_union_left _ h)

/-- Modus ponens for `GDProvable`. -/
theorem mp (h₁ : GDProvable Γ (φ.imp ψ)) (h₂ : GDProvable Γ φ) : GDProvable Γ ψ :=
  IntProvable.mp h₁ h₂

/-- Prelinearity axiom `(α → β) ∨ (β → α)` in `GDProvable`. -/
theorem axDummett (α β : IntFormula P) : GDProvable Γ (IntFormula.dummett α β) :=
  IntProvable.hyp (Set.mem_union_right _ ⟨α, β, rfl⟩)

/-- Every intuitionistically provable formula is provable in Gödel–Dummett logic. -/
theorem of_intProvable (h : IntProvable Γ φ) : GDProvable Γ φ := h.mono Set.subset_union_left

/-- Every formula provable in Gödel–Dummett logic is classically provable. -/
theorem toClassic (h : GDProvable Γ φ) : ClassicIntProvable Γ φ :=
  ClassicIntProvable.of_forall_provable (IntProvable.toClassic h) fun θ hθ ↦ by
    rcases hθ with hΓ | ⟨α, β, rfl⟩
    · exact .hyp hΓ
    · exact ClassicIntProvable.iff_forall_eval_eq_top.mpr fun B _ v _ ↦ by
        rw [dummett_def, eval_or, eval_imp, eval_imp]
        calc (α.eval v ⇨ β.eval v) ⊔ (β.eval v ⇨ α.eval v)
            = ((α.eval v)ᶜ ⊔ β.eval v) ⊔ ((β.eval v)ᶜ ⊔ α.eval v) := by
              rw [BooleanAlgebra.himp_eq, BooleanAlgebra.himp_eq, sup_comm (β.eval v),
                sup_comm (α.eval v)]
          _ = ((α.eval v)ᶜ ⊔ α.eval v) ⊔ (β.eval v ⊔ (β.eval v)ᶜ) := by ac_rfl
          _ = ⊤ := by rw [compl_sup_eq_top, top_sup_eq]

/-- Monotonicity of `GDProvable` under theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : GDProvable Γ φ) : GDProvable Δ φ :=
  IntProvable.mono (Set.union_subset_union_left _ hsub) h

/-- Deduction theorem for `GDProvable`: `insert φ Γ ⊢_GD ψ ↔ Γ ⊢_GD φ → ψ`. -/
theorem insert_iff : GDProvable (insert φ Γ) ψ ↔ GDProvable Γ (φ.imp ψ) := by
  rw [gdProvable_iff, gdProvable_iff, Set.insert_union, IntProvable.insert_iff]

/-- Verum is provable in `GDProvable`. -/
theorem top : GDProvable Γ IntFormula.top := of_intProvable IntProvable.top

/-- Algebraic soundness of `GDProvable` in prelinear Heyting algebras. -/
theorem eval_eq_top {H : Type*} [HeytingAlgebra H]
    (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) {v : P → H} (h : GDProvable Γ φ)
    (hv : ModelsTheory v Γ) : φ.eval v = ⊤ := IntProvable.eval_eq_top h <| by
  rintro _ (hΓ | ⟨α, β, rfl⟩)
  · exact hv _ hΓ
  · rw [dummett_def, eval_or, eval_imp, eval_imp]; exact hpre _ _

/-- The Lindenbaum algebra `IntLindenbaum (Γ ∪ dummettSet P)` is prelinear. -/
theorem lindenbaum_prelinear (Γ : Set (IntFormula P))
    (a b : IntLindenbaum (Γ ∪ dummettSet P)) : (a ⇨ b) ⊔ (b ⇨ a) = ⊤ :=
  Quotient.inductionOn₂ a b fun α β ↦ by
    change IntLindenbaum.mk (Γ ∪ dummettSet P) (IntFormula.dummett α β) = ⊤
    rw [IntLindenbaum.mk_eq_top_iff]; exact IntProvable.hyp (Set.mem_union_right _ ⟨α, β, rfl⟩)

/-- Strong algebraic soundness and completeness of `GDProvable` with respect to prelinear
Heyting algebras (`∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤`). -/
theorem iff_forall_prelinear_eval_eq_top :
    GDProvable Γ φ ↔
      ∀ (H : Type u) [HeytingAlgebra H], (∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) →
        ∀ (v : P → H), ModelsTheory v Γ → φ.eval v = ⊤ := by
  refine ⟨fun h _ _ hpre _ hv ↦ h.eval_eq_top hpre hv, fun h ↦ ?_⟩
  have hmod : ModelsTheory (fun p ↦ IntLindenbaum.mk (Γ ∪ dummettSet P) (.var p)) Γ :=
    fun _ hψ ↦ by rw [IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff]; exact hyp hψ
  have htop := h (IntLindenbaum (Γ ∪ dummettSet P)) (lindenbaum_prelinear Γ)
    (fun p ↦ IntLindenbaum.mk (Γ ∪ dummettSet P) (.var p)) hmod
  rwa [IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff] at htop

/-- Prelinear Heyting validity characterization of `GDProvable ∅ φ`. -/
theorem empty_iff_forall_prelinear_heytingValid :
    GDProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (H : Type u) [HeytingAlgebra H], (∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) →
        HeytingValid H φ := by rw [iff_forall_prelinear_eval_eq_top]; simp [heytingValid_iff]

/-- Prime filter spectrum of a prelinear Heyting algebra is upward linear. -/
theorem isUpwardLinear_spectrum_of_prelinear {H : Type*} [HeytingAlgebra H]
    (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) : Order.IsUpwardLinear (HeytingSpectrum H) := by
  rw [Order.isUpwardLinear_iff]; intro F G K hFG hFK; by_contra hnot; rw [not_or] at hnot
  have h1 : ∃ a : H, a ∈ G ∧ a ∉ K := by by_contra hall; push Not at hall; exact hnot.1 hall
  have h2 : ∃ b : H, b ∈ K ∧ b ∉ G := by by_contra hall; push Not at hall; exact hnot.2 hall
  obtain ⟨a, haG, haK⟩ := h1; obtain ⟨b, hbK, hbG⟩ := h2
  have htop : (a ⇨ b) ⊔ (b ⇨ a) ∈ F := by rw [hpre a b]; exact F.top_mem
  rcases HeytingSpectrum.sup_mem_iff.mp htop with hab | hba
  · exact hbG (G.mem_of_le himp_inf_le (G.inf_mem_iff.mpr ⟨hFG hab, haG⟩))
  · exact haK (K.mem_of_le himp_inf_le (K.inf_mem_iff.mpr ⟨hFK hba, hbK⟩))

/-- Local Kripke soundness of `GDProvable` on upward-linear preorders. -/
theorem forces_of_forall_forces {W : Type*} [Preorder W] (hlin : Order.IsUpwardLinear W)
    {V : P → UpperSet W} {w₀ : W} (hprov : GDProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, Forces V w₀ ψ) : Forces V w₀ φ := by
  let V₀ : P → UpperSet (Set.Ici w₀) :=
    fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)
  have hlin₀ : Order.IsUpwardLinear (Set.Ici w₀) := fun _ _ _ hwu hwv ↦ hlin hwu hwv
  have hvalid : ∀ θ ∈ Γ ∪ dummettSet P, Forces V₀ ⟨w₀, le_rfl⟩ θ := by
    rintro θ (hθ | ⟨α, β, rfl⟩)
    exacts [(forces_subtype_Ici_iff V w₀ ⟨w₀, le_rfl⟩ θ).mpr (hΓ θ hθ),
      hlin₀.kripkeValidOn_dummett α β V₀ ⟨w₀, le_rfl⟩]
  exact (forces_subtype_Ici_iff V w₀ ⟨w₀, le_rfl⟩ φ).mp
    (IntProvable.forces_of_forall_forces hprov hvalid)

/-- Global Kripke model soundness of `GDProvable` on upward-linear preorders. -/
theorem validInKripke_of_forall_validInKripke {W : Type*} [Preorder W]
    (hlin : Order.IsUpwardLinear W) {V : P → UpperSet W} (hprov : GDProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, ValidInKripke V ψ) : ValidInKripke V φ := fun w ↦
  hprov.forces_of_forall_forces hlin fun ψ hψ ↦ hΓ ψ hψ w

/-- Frame soundness of `GDProvable` on any upward-linear preorder `W`. -/
theorem kripkeValidOn {W : Type*} [Preorder W] (hlin : Order.IsUpwardLinear W)
    (hprov : GDProvable (∅ : Set (IntFormula P)) φ) : KripkeValidOn W φ := fun _ ↦
  validInKripke_of_forall_validInKripke hlin hprov fun _ h ↦ h.elim

/-- Strong global Kripke soundness and completeness of `GDProvable` over upward-linear partial
orders `W : Type u`, using `HeytingSpectrum (IntLindenbaum (Γ ∪ dummettSet P))`. -/
theorem iff_forall_upwardLinear_partialOrder_validInKripke : GDProvable Γ φ ↔
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W →
        ∀ (V : P → UpperSet W), (∀ ψ ∈ Γ, ValidInKripke V ψ) → ValidInKripke V φ := by
  refine ⟨fun h _ _ hlin _ hΓ ↦ h.validInKripke_of_forall_validInKripke hlin hΓ, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨F₀, hP, _, hnotMem⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le (a := ⊤)
    (fun hle ↦ hnot (IntLindenbaum.mk_eq_top_iff.mp (top_unique hle)))
  exact hnotMem <| (IntLindenbaum.forces_spectrumValuation_iff ⟨F₀, hP⟩ φ).mp <|
    h (HeytingSpectrum (IntLindenbaum (Γ ∪ dummettSet P)))
      (isUpwardLinear_spectrum_of_prelinear (lindenbaum_prelinear Γ))
      (IntLindenbaum.spectrumValuation (Γ ∪ dummettSet P))
      (fun _ hψ ↦ IntLindenbaum.validInKripke_spectrumValuation_of_mem (Set.mem_union_left _ hψ))
      ⟨F₀, hP⟩

/-- Strong local Kripke soundness and completeness of `GDProvable` over upward-linear partial
orders `W : Type u`. -/
theorem iff_forall_upwardLinear_partialOrder_forces : GDProvable Γ φ ↔
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W →
        ∀ (V : P → UpperSet W) (w : W), (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ :=
  ⟨fun h _ _ hlin _ _ hΓ ↦ h.forces_of_forall_forces hlin hΓ,
    fun h ↦ iff_forall_upwardLinear_partialOrder_validInKripke.mpr fun W _ hlin V hΓ w ↦
      h W hlin V w fun ψ hψ ↦ hΓ ψ hψ w⟩

/-- Frame completeness of `GDProvable ∅ φ` with respect to upward-linear Kripke frames, via
`HeytingSpectrum (IntLindenbaum (dummettSet P))`. -/
theorem empty_iff_forall_upwardLinear_kripkeValidOn : GDProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W → KripkeValidOn W φ := by
  refine ⟨fun h _ _ hlin ↦ h.kripkeValidOn hlin, fun h ↦ ?_⟩
  by_contra hnot
  have hnot' : ¬ IntProvable (dummettSet P) φ := by rwa [← Set.empty_union (dummettSet P)]
  obtain ⟨F₀, hP, _, hnotMem⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
    (a := (⊤ : IntLindenbaum (dummettSet P)))
    (fun hle ↦ hnot' (IntLindenbaum.mk_eq_top_iff.mp (top_unique hle)))
  have hlin : Order.IsUpwardLinear (HeytingSpectrum (IntLindenbaum (dummettSet P))) :=
    isUpwardLinear_spectrum_of_prelinear fun a b ↦ Quotient.inductionOn₂ a b fun α β ↦ by
      change IntLindenbaum.mk (dummettSet P) (IntFormula.dummett α β) = ⊤
      exact IntLindenbaum.mk_eq_top_iff.mpr (IntProvable.hyp ⟨α, β, rfl⟩)
  exact hnotMem <| (IntLindenbaum.forces_spectrumValuation_iff ⟨F₀, hP⟩ φ).mp <|
    h (HeytingSpectrum (IntLindenbaum (dummettSet P))) hlin
      (IntLindenbaum.spectrumValuation (dummettSet P)) ⟨F₀, hP⟩

/-- Strong global Kripke soundness and completeness of `GDProvable` over linear orders
`W : Type u`. -/
theorem iff_forall_linearOrder_validInKripke : GDProvable Γ φ ↔
      ∀ (W : Type u) [LinearOrder W] (V : P → UpperSet W),
        (∀ ψ ∈ Γ, ValidInKripke V ψ) → ValidInKripke V φ := by
  refine ⟨fun h _ _ _ hΓ ↦ h.validInKripke_of_forall_validInKripke
      Order.isUpwardLinear_of_linearOrder hΓ, fun h ↦ ?_⟩
  refine iff_forall_upwardLinear_partialOrder_validInKripke.mpr fun W _ hlin V hΓ w ↦ ?_
  let instLin : LinearOrder (Set.Ici w) :=
    { (inferInstance : PartialOrder (Set.Ici w)) with
      le_total := fun u v ↦ hlin u.property v.property, toDecidableLE := Classical.decRel _ }
  let V₀ : P → UpperSet (Set.Ici w) :=
    fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)
  exact (forces_subtype_Ici_iff V w ⟨w, le_rfl⟩ φ).mp
    (@h (Set.Ici w) instLin V₀ (fun ψ hψ u ↦ (forces_subtype_Ici_iff V w u ψ).mpr (hΓ ψ hψ u.val))
      ⟨w, le_rfl⟩)

/-- Frame soundness and completeness of `GDProvable ∅ φ` over linear orders `W : Type u`. -/
theorem empty_iff_forall_linearOrder_kripkeValidOn : GDProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type u) [LinearOrder W], KripkeValidOn W φ := by
  rw [iff_forall_linearOrder_validInKripke]; simp [kripkeValidOn_iff]
end GDProvable
end GodelDummett

/-! ### Propositional Hypersequent Calculi (`PropHyperRules`, `PropHyperDeriv`,
`PropHyperProves`) -/

section HypersequentCalculi
/-- Configuration flags selecting a propositional hypersequent calculus subsystem. -/
@[ext]
structure PropHyperRules where
  /-- Restrict sequents to single-conclusion (`Δ.length ≤ 1`). -/
  singleConclusion : Bool
  /-- Restrict `(→-R)` to empty side succedent (`Δ = []`). -/
  restrictedImpR : Bool
  /-- Enable Avron's communication rule `(com)`. -/
  allowCom : Bool := false
  deriving DecidableEq

namespace PropHyperRules
/-- Subsystem ordering on `PropHyperRules`: `r₁ ≤ r₂` iff every rule available in `r₁` is
available in `r₂`. -/
instance instLE : LE PropHyperRules where
  le r₁ r₂ := (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
    (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
    (r₁.allowCom = true → r₂.allowCom = true)

@[simp, grind =] lemma le_iff {r₁ r₂ : PropHyperRules} : r₁ ≤ r₂ ↔
    (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
    (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
    (r₁.allowCom = true → r₂.allowCom = true) := Iff.rfl

/-- Partial order instance on `PropHyperRules`. -/
instance instPartialOrder : PartialOrder PropHyperRules where
  le_refl _ := ⟨id, id, id⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨fun h ↦ h₁₂.1 (h₂₃.1 h), fun h ↦ h₁₂.2.1 (h₂₃.2.1 h), fun h ↦ h₂₃.2.2 (h₁₂.2.2 h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext <;> apply Bool.eq_iff_iff.mpr
    exacts [⟨h₂₁.1, h₁₂.1⟩, ⟨h₂₁.2.1, h₁₂.2.1⟩, ⟨h₁₂.2.2, h₂₁.2.2⟩]
end PropHyperRules

/-- Classical propositional hypersequent calculus `HLK`. -/
def hlkRules : PropHyperRules := ⟨false, false, false⟩

/-- Gentzen-style single-conclusion intuitionistic hypersequent calculus `HLJ`. -/
def hljRules : PropHyperRules := ⟨true, true, false⟩

/-- Maehara-style multi-conclusion intuitionistic hypersequent calculus `HLJ'`. -/
def hlj'Rules : PropHyperRules := ⟨false, true, false⟩

/-- `HLJ + (com)` for Gödel–Dummett propositional logic `GD`. -/
def hljComRules : PropHyperRules := ⟨true, true, true⟩

/-- `HLJ' + (com)` for Gödel–Dummett propositional logic `GD`. -/
def hlj'ComRules : PropHyperRules := ⟨false, true, true⟩

/-- Subsystem inclusion `HLJ ≤ HLJ'`. -/
theorem hljRules_le_hlj'Rules : hljRules ≤ hlj'Rules := by simp [hljRules, hlj'Rules]

/-- Subsystem inclusion `HLJ' ≤ HLK`. -/
theorem hlj'Rules_le_hlkRules : hlj'Rules ≤ hlkRules := by simp [hlj'Rules, hlkRules]

/-- Subsystem inclusion `HLJ ≤ HLK`. -/
theorem hljRules_le_hlkRules : hljRules ≤ hlkRules :=
  hljRules_le_hlj'Rules.trans hlj'Rules_le_hlkRules

/-- Subsystem inclusion `HLJ ≤ HLJ + (com)`. -/
theorem hljRules_le_hljComRules : hljRules ≤ hljComRules := by simp [hljRules, hljComRules]

/-- Subsystem inclusion `HLJ + (com) ≤ HLJ' + (com)`. -/
theorem hljComRules_le_hlj'ComRules : hljComRules ≤ hlj'ComRules := by
  simp [hljComRules, hlj'ComRules]

/-- Subsystem inclusion `HLJ' ≤ HLJ' + (com)`. -/
theorem hlj'Rules_le_hlj'ComRules : hlj'Rules ≤ hlj'ComRules := by simp [hlj'Rules, hlj'ComRules]

variable {P : Type u}
/-- Derivation trees in the propositional hypersequent calculus parameterized by
`r : PropHyperRules`. -/
inductive PropHyperDeriv (r : PropHyperRules) : Hypersequent P → Type u where
  /-- Identity axiom `φ ⇒ φ`. -/
  | id (φ : IntFormula P) : PropHyperDeriv r [([φ], [φ])]
  /-- Falsum axiom `⊥ ⇒ φ`. -/
  | bot (φ : IntFormula P) : PropHyperDeriv r [([.bot], [φ])]
  /-- External weakening `(ew)`. -/
  | ew (S : Sequent P) {G : Hypersequent P} : (r.singleConclusion = true → S.2.length ≤ 1) →
      PropHyperDeriv r G → PropHyperDeriv r (S :: G)
  /-- External contraction `(ec)`. -/
  | ec {S : Sequent P} {G : Hypersequent P} :
      PropHyperDeriv r (S :: S :: G) → PropHyperDeriv r (S :: G)
  /-- External exchange `(ee)`. -/
  | ee (G₁ : Hypersequent P) (S T : Sequent P) (G₂ : Hypersequent P) :
      PropHyperDeriv r (G₁ ++ S :: T :: G₂) → PropHyperDeriv r (G₁ ++ T :: S :: G₂)
  /-- Internal left weakening `(iw-L)`. -/
  | iwL (φ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropHyperDeriv r ((Γ, Δ) :: G) → PropHyperDeriv r ((φ :: Γ, Δ) :: G)
  /-- Internal right weakening `(iw-R)`. -/
  | iwR (ψ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ = []) → PropHyperDeriv r ((Γ, Δ) :: G) →
      PropHyperDeriv r ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left contraction `(ic-L)`. -/
  | icL (φ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropHyperDeriv r ((φ :: φ :: Γ, Δ) :: G) → PropHyperDeriv r ((φ :: Γ, Δ) :: G)
  /-- Internal right contraction `(ic-R)`. -/
  | icR (ψ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      r.singleConclusion = false → PropHyperDeriv r ((Γ, Δ ++ [ψ, ψ]) :: G) →
      PropHyperDeriv r ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left exchange `(ie-L)`. -/
  | ieL (Γ₁ Γ₂ : List (IntFormula P)) (φ ψ : IntFormula P) {Δ : List (IntFormula P)}
      {G : Hypersequent P} : PropHyperDeriv r ((Γ₁ ++ φ :: ψ :: Γ₂, Δ) :: G) →
      PropHyperDeriv r ((Γ₁ ++ ψ :: φ :: Γ₂, Δ) :: G)
  /-- Internal right exchange `(ie-R)`. -/
  | ieR {Γ : List (IntFormula P)} (Δ₁ Δ₂ : List (IntFormula P)) (φ ψ : IntFormula P)
      {G : Hypersequent P} : r.singleConclusion = false →
      PropHyperDeriv r ((Γ, Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      PropHyperDeriv r ((Γ, Δ₁ ++ ψ :: φ :: Δ₂) :: G)
  /-- Cut rule `(cut)`. -/
  | cut (δ : IntFormula P) {Γ₀ Γ₁ Δ₀ Δ₁ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ₀ = []) → PropHyperDeriv r ((Γ₀, Δ₀ ++ [δ]) :: G) →
      PropHyperDeriv r ((δ :: Γ₁, Δ₁) :: G) → PropHyperDeriv r ((Γ₀ ++ Γ₁, Δ₀ ++ Δ₁) :: G)
  /-- Left conjunction rule `(∧₁-L)`. -/
  | andL₁ (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropHyperDeriv r ((φ₁ :: Γ, Δ) :: G) → PropHyperDeriv r ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Left conjunction rule `(∧₂-L)`. -/
  | andL₂ (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropHyperDeriv r ((φ₂ :: Γ, Δ) :: G) → PropHyperDeriv r ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Right conjunction rule `(∧-R)`. -/
  | andR (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ = []) → PropHyperDeriv r ((Γ, Δ ++ [φ₁]) :: G) →
      PropHyperDeriv r ((Γ, Δ ++ [φ₂]) :: G) → PropHyperDeriv r ((Γ, Δ ++ [φ₁.and φ₂]) :: G)
  /-- Left disjunction rule `(∨-L)`. -/
  | orL (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropHyperDeriv r ((φ₁ :: Γ, Δ) :: G) → PropHyperDeriv r ((φ₂ :: Γ, Δ) :: G) →
      PropHyperDeriv r ((φ₁.or φ₂ :: Γ, Δ) :: G)
  /-- Right disjunction rule `(∨₁-R)`. -/
  | orR₁ (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ = []) → PropHyperDeriv r ((Γ, Δ ++ [φ₁]) :: G) →
      PropHyperDeriv r ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Right disjunction rule `(∨₂-R)`. -/
  | orR₂ (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ = []) → PropHyperDeriv r ((Γ, Δ ++ [φ₂]) :: G) →
      PropHyperDeriv r ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Left implication rule `(→-L)`. -/
  | impL (φ ψ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropHyperDeriv r ((Γ, (if r.singleConclusion then [] else Δ) ++ [φ]) :: G) →
      PropHyperDeriv r ((ψ :: Γ, Δ) :: G) → PropHyperDeriv r ((φ.imp ψ :: Γ, Δ) :: G)
  /-- Right implication rule `(→-R)`. -/
  | impR (φ ψ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.restrictedImpR = true ∨ r.singleConclusion = true → Δ = []) →
      PropHyperDeriv r ((φ :: Γ, Δ ++ [ψ]) :: G) → PropHyperDeriv r ((Γ, Δ ++ [φ.imp ψ]) :: G)
  /-- Avron's communication rule `(com)`. -/
  | com (Γ Δ Γ' Δ' Θ Θ' : List (IntFormula P)) {G : Hypersequent P} : r.allowCom = true →
      PropHyperDeriv r ((Γ ++ Δ, Θ) :: G) → PropHyperDeriv r ((Γ' ++ Δ', Θ') :: G) →
      PropHyperDeriv r ((Γ ++ Δ', Θ) :: (Γ' ++ Δ, Θ') :: G)

/-- Provability of a hypersequent `G` in the rule configuration `r`. -/
def PropHyperProves (r : PropHyperRules) (G : Hypersequent P) : Prop :=
  Nonempty (PropHyperDeriv r G)

lemma propHyperProves_def (r : PropHyperRules) (G : Hypersequent P) :
    PropHyperProves r G = Nonempty (PropHyperDeriv r G) := rfl

@[simp, grind =] theorem propHyperProves_iff {r : PropHyperRules} {G : Hypersequent P} :
    PropHyperProves r G ↔ Nonempty (PropHyperDeriv r G) := Iff.rfl

end HypersequentCalculi
end IntFormula
end

public section
universe u v
namespace IntFormula
section HypersequentCalculi
variable {P : Type u}

namespace PropHyperDeriv
/-- Single-conclusion invariant: whenever `r.singleConclusion = true`, every component sequent
of a derivable hypersequent has succedent length at most `1`. -/
theorem singleConclusion_length_le_one {r : PropHyperRules} (hr : r.singleConclusion = true)
    {G : Hypersequent P} (d : PropHyperDeriv r G) : ∀ S ∈ G, S.2.length ≤ 1 := by
  induction d with
  | id _ | bot _ => simp
  | ew _ h _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'; exacts [h hr, ih T hT']
  | ec _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [ih _ List.mem_cons_self, ih T (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hT'))]
  | ee _ _ _ _ _ ih =>
    intro U hU; exact ih U (by simpa [List.mem_append, List.mem_cons, or_left_comm, or_assoc]
      using hU)
  | iwL _ _ ih | icL _ _ ih | ieL _ _ _ _ _ ih | andL₁ _ _ _ ih | andL₂ _ _ _ ih =>
    intro T hT; have hhd := ih _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'; exacts [hhd, ih T (List.mem_cons_of_mem _ hT')]
  | iwR _ h _ ih | andR _ _ h _ _ ih | orR₁ _ _ h _ ih | orR₂ _ _ h _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simp [h hr], ih T (List.mem_cons_of_mem _ hT')]
  | icR _ h _ _ | ieR _ _ _ _ h _ _ => exact False.elim (Bool.false_ne_true (h.symm.trans hr))
  | cut _ h _ _ _ ih₂ =>
    intro T hT; have hhd := ih₂ _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simpa [h hr] using hhd, ih₂ T (List.mem_cons_of_mem _ hT')]
  | orL _ _ _ _ ih₁ _ | impL _ _ _ _ _ ih₁ =>
    intro T hT; have hhd := ih₁ _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'; exacts [hhd, ih₁ T (List.mem_cons_of_mem _ hT')]
  | impR _ _ h _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simp [h (Or.inr hr)], ih T (List.mem_cons_of_mem _ hT')]
  | com _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro T hT; have h₁ := ih₁ _ List.mem_cons_self; have h₂ := ih₂ _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact h₁
    · rcases List.mem_cons.mp hT' with rfl | hT''
      exacts [h₂, ih₁ T (List.mem_cons_of_mem _ hT'')]

/-- Equality transport on `PropHyperDeriv`. -/
def cast {r : PropHyperRules} {G₁ G₂ : Hypersequent P} (h : G₁ = G₂)
    (d : PropHyperDeriv r G₁) : PropHyperDeriv r G₂ := h ▸ d

/-- Antecedent equality transport on the head sequent of `PropHyperDeriv`. -/
def castHeadL {r : PropHyperRules} {Γ₁ Γ₂ Δ : List (IntFormula P)} {G : Hypersequent P}
    (h : Γ₁ = Γ₂) (d : PropHyperDeriv r ((Γ₁, Δ) :: G)) :
    PropHyperDeriv r ((Γ₂, Δ) :: G) := h ▸ d

/-- Succedent equality transport on the head sequent of `PropHyperDeriv`. -/
def castHeadR {r : PropHyperRules} {Γ Δ₁ Δ₂ : List (IntFormula P)} {G : Hypersequent P}
    (h : Δ₁ = Δ₂) (d : PropHyperDeriv r ((Γ, Δ₁) :: G)) :
    PropHyperDeriv r ((Γ, Δ₂) :: G) := h ▸ d

private noncomputable def splitAtMem {α : Type u} : ∀ (l : List α) {x : α}, x ∈ l →
    Σ' (a b : List α), l = a ++ x :: b
  | [], _, h => nomatch h
  | y :: l, x, h => by
    classical
    exact if hxy : x = y then ⟨[], l, congrArg (· :: l) hxy.symm⟩
    else let ⟨a, b, heq⟩ := splitAtMem l (List.mem_of_ne_of_mem hxy h)
         ⟨y :: a, b, congrArg (y :: ·) heq⟩

private def moveLeftGen {α : Type u} {F : List α → Type u}
    (swap : ∀ pre post y x, F (pre ++ y :: x :: post) → F (pre ++ x :: y :: post))
    (pre : List α) : ∀ (a b : List α) (x : α), F (pre ++ (a ++ x :: b)) → F (pre ++ x :: (a ++ b))
  | [], _, _, d => d
  | y :: a, b, x, d =>
    have d1 : F ((pre ++ [y]) ++ x :: (a ++ b)) :=
      moveLeftGen swap (pre ++ [y]) a b x (by simpa [List.append_assoc] using d)
    swap pre (a ++ b) y x (by simpa [List.append_assoc] using d1)

private noncomputable def permTransport {α : Type u} {F : List α → Type u}
    (swap : ∀ pre post y x, F (pre ++ y :: x :: post) → F (pre ++ x :: y :: post)) :
    ∀ (pre : List α) {l₁ l₂ : List α}, l₁.Perm l₂ → F (pre ++ l₁) → F (pre ++ l₂)
  | _, _, [], h, d => (List.perm_nil.mp h) ▸ d
  | pre, l₁, x :: l₂, h, d => by
    obtain ⟨a, b, ha⟩ := splitAtMem l₁ (h.symm.subset List.mem_cons_self)
    have d1 : F (pre ++ x :: (a ++ b)) := moveLeftGen swap pre a b x (ha ▸ d)
    have hperm : (a ++ b).Perm l₂ := (List.perm_cons x).mp (List.perm_middle.symm.trans (ha ▸ h))
    simpa [List.append_assoc] using
      permTransport swap (pre ++ [x]) hperm (by simpa [List.append_assoc] using d1)

/-- Permutes the components of a derivable hypersequent. -/
noncomputable def permHyper {r : PropHyperRules} {G₁ G₂ : Hypersequent P} (h : G₁.Perm G₂)
    (d : PropHyperDeriv r G₁) : PropHyperDeriv r G₂ :=
  permTransport (F := PropHyperDeriv r) (fun pre post y x d' ↦ .ee pre y x post d') [] h d

/-- Permutes the antecedent of the head sequent. -/
noncomputable def permL {r : PropHyperRules} {Γ₁ Γ₂ Δ : List (IntFormula P)} {G : Hypersequent P}
    (h : Γ₁.Perm Γ₂) (d : PropHyperDeriv r ((Γ₁, Δ) :: G)) :
    PropHyperDeriv r ((Γ₂, Δ) :: G) :=
  permTransport (F := fun Γ ↦ PropHyperDeriv r ((Γ, Δ) :: G))
    (fun pre post y x d' ↦ .ieL pre post y x d') [] h d

/-- Permutes the succedent of the head sequent when `r.singleConclusion = false`. -/
noncomputable def permR {r : PropHyperRules} (hr : r.singleConclusion = false)
    {Γ Δ₁ Δ₂ : List (IntFormula P)} {G : Hypersequent P} (h : Δ₁.Perm Δ₂)
    (d : PropHyperDeriv r ((Γ, Δ₁) :: G)) : PropHyperDeriv r ((Γ, Δ₂) :: G) :=
  permTransport (F := fun Δ ↦ PropHyperDeriv r ((Γ, Δ) :: G))
    (fun pre post y x d' ↦ .ieR pre post y x hr d') [] h d

/-- Prepends a list of formulas `Γ₁` to the head antecedent via `iwL`. -/
def weakLList {r : PropHyperRules} (Γ₁ : List (IntFormula P)) {Γ₂ Δ : List (IntFormula P)}
    {G : Hypersequent P} (d : PropHyperDeriv r ((Γ₂, Δ) :: G)) :
    PropHyperDeriv r ((Γ₁ ++ Γ₂, Δ) :: G) :=
  match Γ₁ with | [] => d | φ :: Γ₁ => .iwL φ (weakLList Γ₁ d)

/-- Appends a list of formulas `Γ₂` to the head antecedent via `weakLList` and `permL`. -/
noncomputable def weakLSuffix {r : PropHyperRules} (Γ₂ : List (IntFormula P))
    {Γ₁ Δ : List (IntFormula P)} {G : Hypersequent P} (d : PropHyperDeriv r ((Γ₁, Δ) :: G)) :
    PropHyperDeriv r ((Γ₁ ++ Γ₂, Δ) :: G) := permL List.perm_append_comm (weakLList Γ₂ d)

/-- Appends a list of formulas `Δ₂` to the head succedent when `r.singleConclusion = false`. -/
def weakRSuffix {r : PropHyperRules} (hr : r.singleConclusion = false) {Γ : List (IntFormula P)} :
    ∀ {Δ₁ : List (IntFormula P)} (Δ₂ : List (IntFormula P)) {G : Hypersequent P},
    PropHyperDeriv r ((Γ, Δ₁) :: G) → PropHyperDeriv r ((Γ, Δ₁ ++ Δ₂) :: G)
  | _, [], _, d => castHeadR (by simp) d
  | _, ψ :: Δ₂, _, d => castHeadR (by simp) (weakRSuffix hr Δ₂ (.iwR ψ (by simp [hr]) d))

/-- Prepends a list of formulas `Δ₁` to the head succedent when `r.singleConclusion = false`. -/
noncomputable def weakRList {r : PropHyperRules} (hr : r.singleConclusion = false)
    (Δ₁ : List (IntFormula P)) {Γ Δ₂ : List (IntFormula P)} {G : Hypersequent P}
    (d : PropHyperDeriv r ((Γ, Δ₂) :: G)) : PropHyperDeriv r ((Γ, Δ₁ ++ Δ₂) :: G) :=
  permR hr List.perm_append_comm (weakRSuffix hr Δ₁ d)

/-- External weakening prepending a list of component sequents `H`. -/
def ewList {r : PropHyperRules} (H : Hypersequent P) {G : Hypersequent P}
    (hH : r.singleConclusion = true → ∀ S ∈ H, S.2.length ≤ 1)
    (d : PropHyperDeriv r G) : PropHyperDeriv r (H ++ G) :=
  match H with
  | [] => d
  | S :: H => .ew S (fun hr ↦ hH hr S List.mem_cons_self)
      (ewList H (fun hr T hT ↦ hH hr T (List.mem_cons_of_mem S hT)) d)

/-- External weakening appending a side hypersequent `G` after a singleton `[S]`. -/
noncomputable def ewSingleton {r : PropHyperRules} {S : Sequent P} (G : Hypersequent P)
    (hG : r.singleConclusion = true → ∀ T ∈ G, T.2.length ≤ 1)
    (d : PropHyperDeriv r [S]) : PropHyperDeriv r (S :: G) :=
  permHyper List.perm_append_comm (ewList G hG d)

/-- Subsystem monotonicity: any derivation in `r₁` yields a derivation in `r₂` when `r₁ ≤ r₂`. -/
noncomputable def mono {r₁ r₂ : PropHyperRules} (hle : r₁ ≤ r₂) {G : Hypersequent P} :
    PropHyperDeriv r₁ G → PropHyperDeriv r₂ G
  | .id φ => .id φ | .bot φ => .bot φ
  | .ew S h d => .ew S (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .ec d => .ec (d.mono hle) | .ee G₁ S T G₂ d => .ee G₁ S T G₂ (d.mono hle)
  | .iwL φ d => .iwL φ (d.mono hle) | .iwR ψ h d => .iwR ψ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .icL φ d => .icL φ (d.mono hle)
  | .icR ψ h d => .icR ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact False.elim (Bool.false_ne_true (h.symm.trans (hle.1 hr₂))))
      (d.mono hle)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (d.mono hle)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact False.elim (Bool.false_ne_true (h.symm.trans (hle.1 hr₂))))
      (d.mono hle)
  | .cut δ h d₁ d₂ => .cut δ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (d.mono hle) | .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (d.mono hle)
  | .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (d₁.mono hle) (d₂.mono hle)
  | .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .impL φ ψ (Δ := Δ) d₁ d₂ => by
    have d₁' := d₁.mono hle; have d₂' := d₂.mono hle
    cases hr₁ : r₁.singleConclusion <;> cases hr₂ : r₂.singleConclusion
    · simp only [hr₁, Bool.false_eq_true, ↓reduceIte] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
    · exact False.elim (Bool.false_ne_true (hr₁.symm.trans (hle.1 hr₂)))
    · simp only [hr₁, ↓reduceIte, List.nil_append] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using weakRList hr₂ Δ d₁') d₂'
    · simp only [hr₁, ↓reduceIte] at d₁'; exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
  | .impR φ ψ h d => .impR φ ψ (fun h₂ ↦ h (h₂.elim (fun hr ↦ Or.inl (hle.2.1 hr))
      (fun hs ↦ Or.inr (hle.1 hs)))) (d.mono hle)
  | .com Γ Δ Γ' Δ' Θ Θ' h d₁ d₂ =>
    .com Γ Δ Γ' Δ' Θ Θ' (hle.2.2 h) (d₁.mono hle) (d₂.mono hle)

/-- Implication inversion via cut: `[] ⇒ [φ → ψ]` yields `[φ] ⇒ [ψ]` in any calculus `r`. -/
noncomputable def cutImp {r : PropHyperRules} {φ ψ : IntFormula P}
    (d : PropHyperDeriv r [([], [φ.imp ψ])]) : PropHyperDeriv r [([φ], [ψ])] := by
  have dL : PropHyperDeriv r [([φ], (if r.singleConclusion then [] else [ψ]) ++ [φ])] := by
    cases hr : r.singleConclusion; exacts [weakRList hr [ψ] (.id φ), .id φ]
  exact castHeadL (by simp) (.cut (φ.imp ψ) (Γ₀ := []) (Γ₁ := [φ]) (Δ₀ := []) (Δ₁ := [ψ])
    (fun _ ↦ rfl) d (.impL φ ψ dL (.ieL [] [] φ ψ (.iwL φ (.id ψ)))))

/-- Admissibility of modus ponens in any hypersequent calculus `r`. -/
noncomputable def mp {r : PropHyperRules} {φ ψ : IntFormula P}
    (d₁ : PropHyperDeriv r [([], [φ.imp ψ])]) (d₂ : PropHyperDeriv r [([], [φ])]) :
    PropHyperDeriv r [([], [ψ])] := by
  have d₂' : PropHyperDeriv r [([], (if r.singleConclusion then [] else [ψ]) ++ [φ])] := by
    cases hr : r.singleConclusion; exacts [weakRList hr [ψ] d₂, d₂]
  exact .cut (φ.imp ψ) (Γ₀ := []) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [ψ]) (fun _ ↦ rfl) d₁
    (.impL φ ψ d₂' (.id ψ))

/-- Derived identity `Γ ⇒ [φ]` whenever `φ ∈ Γ`. -/
noncomputable def idMemL {r : PropHyperRules} {φ : IntFormula P} :
    ∀ {Γ : List (IntFormula P)}, φ ∈ Γ → PropHyperDeriv r [(Γ, [φ])]
  | [], h => nomatch h
  | ψ :: Γ, h => by
    classical
    exact if hEq : φ = ψ then castHeadL (congrArg (· :: Γ) hEq) (weakLSuffix Γ (.id φ))
      else .iwL ψ (idMemL (List.mem_of_ne_of_mem hEq h))
end PropHyperDeriv

/-- Monotonicity of `PropHyperProves` under `r₁ ≤ r₂`. -/
theorem PropHyperProves.mono {r₁ r₂ : PropHyperRules} (hle : r₁ ≤ r₂)
    {G : Hypersequent P} (h : PropHyperProves r₁ G) : PropHyperProves r₂ G :=
  h.elim fun d ↦ ⟨d.mono hle⟩
end HypersequentCalculi

/-! ### Completeness via Axiom Derivations -/

section Completeness
variable {P : Type u}
private noncomputable def hljAxI2 (φ ψ χ : IntFormula P) :
    PropHyperDeriv hljRules [([], [(φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))])] := by
  refine .impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl) ?_))
  refine PropHyperDeriv.permL ((List.Perm.swap φ (φ.imp (ψ.imp χ)) [φ.imp ψ]).trans
      (.cons φ (List.Perm.swap (φ.imp ψ) (φ.imp (ψ.imp χ)) []))) (.impL (r := hljRules) φ
      (ψ.imp χ) (PropHyperDeriv.idMemL (φ := φ) (Γ := [φ, φ.imp ψ]) (by simp)) ?_)
  refine PropHyperDeriv.permL ((List.Perm.swap (ψ.imp χ) (φ.imp ψ) [φ]).trans
      (.cons (ψ.imp χ) (List.Perm.swap φ (φ.imp ψ) []))) (.impL (r := hljRules) φ ψ
      (PropHyperDeriv.idMemL (φ := φ) (Γ := [ψ.imp χ, φ]) (by simp)) ?_)
  exact .ieL [] [φ] (ψ.imp χ) ψ (.impL (r := hljRules) ψ χ (PropHyperDeriv.idMemL (φ := ψ)
    (Γ := [ψ, φ]) (by simp)) (PropHyperDeriv.idMemL (φ := χ) (Γ := [χ, ψ, φ]) (by simp)))

private noncomputable def hljAxD3 (φ ψ χ : IntFormula P) :
    PropHyperDeriv hljRules [([], [(φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))])] := by
  refine .impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl) (.impR _ _ (fun _ ↦ rfl)
    (.orL φ ψ ?_ ?_)))
  · exact PropHyperDeriv.permL ((List.Perm.swap φ (φ.imp χ) [ψ.imp χ]).trans
        (.cons φ (List.Perm.swap (ψ.imp χ) (φ.imp χ) []))) (.impL (r := hljRules) φ χ
      (PropHyperDeriv.idMemL (φ := φ) (Γ := [φ, ψ.imp χ]) (by simp))
      (PropHyperDeriv.idMemL (φ := χ) (Γ := [χ, φ, ψ.imp χ]) (by simp)))
  · exact .ieL [] [φ.imp χ] (ψ.imp χ) ψ (.impL (r := hljRules) ψ χ
      (PropHyperDeriv.idMemL (φ := ψ) (Γ := [ψ, φ.imp χ]) (by simp))
      (PropHyperDeriv.idMemL (φ := χ) (Γ := [χ, ψ, φ.imp χ]) (by simp)))

/-- Every intuitionistic Hilbert derivation from `Δ` embeds into any propositional hypersequent
calculus `r ≥ hljRules` that proves every axiom in `Δ`. -/
theorem intProvable_to_propHyperProves {r : PropHyperRules} (hr : hljRules ≤ r)
    {Δ : Set (IntFormula P)} (hΔ : ∀ θ ∈ Δ, PropHyperProves r [([], [θ])])
    {φ : IntFormula P} (h : IntProvable Δ φ) : PropHyperProves r [([], [φ])] := by
  induction h with
  | hyp hm => exact hΔ _ hm
  | mp _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨d₁.mp d₂⟩
  | axI1 a b => exact ⟨(PropHyperDeriv.impR (r := hljRules) a (b.imp a) (fun _ ↦ rfl)
      (.impR b a (fun _ ↦ rfl) (.iwL b (.id a)))).mono hr⟩
  | axI2 a b c => exact ⟨(hljAxI2 a b c).mono hr⟩
  | axC1 a b => exact ⟨(PropHyperDeriv.impR (r := hljRules) _ _ (fun _ ↦ rfl)
      (.andL₁ a b (.id a))).mono hr⟩
  | axC2 a b => exact ⟨(PropHyperDeriv.impR (r := hljRules) _ _ (fun _ ↦ rfl)
      (.andL₂ a b (.id b))).mono hr⟩
  | axC3 a b => exact ⟨(PropHyperDeriv.impR (r := hljRules) _ _ (fun _ ↦ rfl)
      (.impR _ _ (fun _ ↦ rfl) (.andR a b (fun _ ↦ rfl)
        (PropHyperDeriv.idMemL (by simp)) (PropHyperDeriv.idMemL (by simp))))).mono hr⟩
  | axD1 a b => exact ⟨(PropHyperDeriv.impR (r := hljRules) _ _ (fun _ ↦ rfl)
      (.orR₁ a b (fun _ ↦ rfl) (.id a))).mono hr⟩
  | axD2 a b => exact ⟨(PropHyperDeriv.impR (r := hljRules) _ _ (fun _ ↦ rfl)
      (.orR₂ a b (fun _ ↦ rfl) (.id b))).mono hr⟩
  | axD3 a b c => exact ⟨(hljAxD3 a b c).mono hr⟩
  | axEFQ a => exact ⟨(PropHyperDeriv.impR (r := hljRules) _ _ (fun _ ↦ rfl) (.bot a)).mono hr⟩

/-- Explicit derivation of double-negation elimination `¬¬α → α` in `HLK`. -/
def hlkDne (α : IntFormula P) : PropHyperDeriv hlkRules [([], [α.neg.neg.imp α])] :=
  .impR (r := hlkRules) (Δ := []) α.neg.neg α (by rintro (h | h) <;> cases h)
    (.impL (r := hlkRules) (Δ := [α]) α.neg .bot
      (.impR (r := hlkRules) (Δ := [α]) α .bot (by rintro (h | h) <;> cases h)
        (.iwR .bot (fun h ↦ by cases h) (.id α))) (.bot α))

/-- Converts a swapped-component derivation `[([ψ], [φ]), ([φ], [ψ])]` into
`[([], [dummett φ ψ])]`. -/
def PropHyperDeriv.finishDummett {r : PropHyperRules} {φ ψ : IntFormula P}
    (d : PropHyperDeriv r [([ψ], [φ]), ([φ], [ψ])]) :
    PropHyperDeriv r [([], [IntFormula.dummett φ ψ])] :=
  .ec (.orR₂ (φ.imp ψ) (ψ.imp φ) (fun _ ↦ rfl) (.ee [] _ _ [] (.orR₁ (φ.imp ψ) (ψ.imp φ)
    (fun _ ↦ rfl) (.impR φ ψ (fun _ ↦ rfl) (.ee [] _ _ [] (.impR ψ φ (fun _ ↦ rfl) d))))))

/-- Explicit derivation of Dummett's prelinearity axiom `(φ → ψ) ∨ (ψ → φ)` in `HLJ + (com)`. -/
def hljComDummett (φ ψ : IntFormula P) :
    PropHyperDeriv hljComRules [([], [IntFormula.dummett φ ψ])] :=
  PropHyperDeriv.finishDummett (.com [] [φ] [] [ψ] [φ] [ψ] rfl (.id φ) (.id ψ))

/-- Completeness of `HLK` with respect to classical propositional provability. -/
theorem hlk_complete {φ : IntFormula P} (h : ClassicIntProvable (∅ : Set (IntFormula P)) φ) :
    PropHyperProves hlkRules [([], [φ])] := intProvable_to_propHyperProves hljRules_le_hlkRules
    (by rintro _ (hmem | ⟨α, rfl⟩); exacts [False.elim hmem, ⟨hlkDne α⟩]) h

/-- Completeness of `HLK` with respect to algebraic validity in `Bool`. -/
theorem hlk_complete_bool {φ : IntFormula P} (h : HeytingValid Bool φ) :
    PropHyperProves hlkRules [([], [φ])] :=
  hlk_complete ((heytingValid_bool_iff_classicIntProvable φ).mp h)

/-- Completeness of `HLJ` with respect to intuitionistic propositional provability. -/
theorem hlj_complete {φ : IntFormula P} (h : IntProvable (∅ : Set (IntFormula P)) φ) :
    PropHyperProves hljRules [([], [φ])] :=
  intProvable_to_propHyperProves le_rfl (fun _ hm ↦ False.elim hm) h

/-- Completeness of `HLJ'` with respect to intuitionistic propositional provability. -/
theorem hlj'_complete {φ : IntFormula P} (h : IntProvable (∅ : Set (IntFormula P)) φ) :
    PropHyperProves hlj'Rules [([], [φ])] := (hlj_complete h).mono hljRules_le_hlj'Rules

private theorem gd_complete_of_dummett {r : PropHyperRules} (hr : hljRules ≤ r)
    (hdum : ∀ α β : IntFormula P, PropHyperDeriv r [([], [IntFormula.dummett α β])])
    {φ : IntFormula P} (h : GDProvable (∅ : Set (IntFormula P)) φ) :
    PropHyperProves r [([], [φ])] := intProvable_to_propHyperProves hr
    (by rintro _ (hmem | ⟨α, β, rfl⟩); exacts [False.elim hmem, ⟨hdum α β⟩]) h

/-- Completeness of `HLJ + (com)` with respect to `GDProvable`. -/
theorem hljCom_complete {φ : IntFormula P} (h : GDProvable (∅ : Set (IntFormula P)) φ) :
    PropHyperProves hljComRules [([], [φ])] :=
  gd_complete_of_dummett hljRules_le_hljComRules hljComDummett h

/-- Completeness of `HLJ' + (com)` with respect to `GDProvable`. -/
theorem hlj'Com_complete {φ : IntFormula P} (h : GDProvable (∅ : Set (IntFormula P)) φ) :
    PropHyperProves hlj'ComRules [([], [φ])] := (hljCom_complete h).mono hljComRules_le_hlj'ComRules
end Completeness

/-! ### Algebraic Soundness and Soundness Theorems -/

section Soundness
variable {P : Type u}
section SequentInequalities
variable {H : Type*} [HeytingAlgebra H] (v : P → H)
private lemma eval_iwL_le (φ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (Γ, Δ)).eval v ≤ (Sequent.toFormula (φ :: Γ, Δ)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_cons]; exact himp_le_himp_right inf_le_right

private lemma eval_iwR_le (ψ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (Γ, Δ)).eval v ≤ (Sequent.toFormula (Γ, Δ ++ [ψ])).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton]
  exact himp_le_himp_left le_sup_left

private lemma eval_andL₁_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (φ₁ :: Γ, Δ)).eval v ≤ (Sequent.toFormula (φ₁.and φ₂ :: Γ, Δ)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_cons, eval_and]
  exact himp_le_himp_right (inf_le_inf_right _ inf_le_left)

private lemma eval_andL₂_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (φ₂ :: Γ, Δ)).eval v ≤ (Sequent.toFormula (φ₁.and φ₂ :: Γ, Δ)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_cons, eval_and]
  exact himp_le_himp_right (inf_le_inf_right _ inf_le_right)

private lemma eval_orR₁_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (Γ, Δ ++ [φ₁])).eval v ≤
      (Sequent.toFormula (Γ, Δ ++ [φ₁.or φ₂])).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton, eval_or]
  exact himp_le_himp_left (sup_le_sup_left le_sup_left _)

private lemma eval_orR₂_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (Γ, Δ ++ [φ₂])).eval v ≤
      (Sequent.toFormula (Γ, Δ ++ [φ₁.or φ₂])).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton, eval_or]
  exact himp_le_himp_left (sup_le_sup_left le_sup_right _)

private lemma eval_icL_eq (φ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (φ :: φ :: Γ, Δ)).eval v = (Sequent.toFormula (φ :: Γ, Δ)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_cons, ← inf_assoc, inf_idem]

private lemma eval_icR_eq (ψ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (Γ, Δ ++ [ψ, ψ])).eval v = (Sequent.toFormula (Γ, Δ ++ [ψ])).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigOrList_append, eval_bigOrList_cons,
    bigOrList_singleton, sup_idem]

private lemma eval_ieL_eq (Γ₁ Γ₂ : List (IntFormula P)) (φ ψ : IntFormula P)
    (Δ : List (IntFormula P)) : (Sequent.toFormula (Γ₁ ++ φ :: ψ :: Γ₂, Δ)).eval v =
      (Sequent.toFormula (Γ₁ ++ ψ :: φ :: Γ₂, Δ)).eval v := by
  simp only [Sequent.eval_toFormula]
  rw [eval_bigAndList_perm v ((List.Perm.swap φ ψ Γ₂).append_left Γ₁)]

private lemma eval_ieR_eq (Γ Δ₁ Δ₂ : List (IntFormula P)) (φ ψ : IntFormula P) :
    (Sequent.toFormula (Γ, Δ₁ ++ φ :: ψ :: Δ₂)).eval v =
      (Sequent.toFormula (Γ, Δ₁ ++ ψ :: φ :: Δ₂)).eval v := by
  simp only [Sequent.eval_toFormula]
  rw [eval_bigOrList_perm v ((List.Perm.swap φ ψ Δ₂).append_left Δ₁)]

private lemma eval_cut_le (δ : IntFormula P) (Γ₀ Γ₁ Δ₀ Δ₁ : List (IntFormula P)) :
    (Sequent.toFormula (Γ₀, Δ₀ ++ [δ])).eval v ⊓ (Sequent.toFormula (δ :: Γ₁, Δ₁)).eval v ≤
      (Sequent.toFormula (Γ₀ ++ Γ₁, Δ₀ ++ Δ₁)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_append, eval_bigAndList_cons,
    eval_bigOrList_append, bigOrList_singleton, le_himp_iff]
  set g₀ := (bigAndList Γ₀).eval v; set g₁ := (bigAndList Γ₁).eval v
  set d₀ := (bigOrList Δ₀).eval v; set d₁ := (bigOrList Δ₁).eval v; set e := δ.eval v
  calc ((g₀ ⇨ d₀ ⊔ e) ⊓ (e ⊓ g₁ ⇨ d₁)) ⊓ (g₀ ⊓ g₁)
      = ((g₀ ⇨ d₀ ⊔ e) ⊓ g₀) ⊓ g₁ ⊓ (e ⊓ g₁ ⇨ d₁) := by ac_rfl
    _ ≤ (d₀ ⊔ e) ⊓ g₁ ⊓ (e ⊓ g₁ ⇨ d₁) := inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le)
    _ = (d₀ ⊓ g₁ ⊓ (e ⊓ g₁ ⇨ d₁)) ⊔ ((e ⊓ g₁) ⊓ (e ⊓ g₁ ⇨ d₁)) := by
        rw [inf_sup_right, inf_sup_right]
    _ ≤ d₀ ⊔ d₁ := sup_le ((inf_le_left.trans inf_le_left).trans le_sup_left)
        (inf_himp_le.trans le_sup_right)

private lemma eval_andR_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (Γ, Δ ++ [φ₁])).eval v ⊓ (Sequent.toFormula (Γ, Δ ++ [φ₂])).eval v ≤
      (Sequent.toFormula (Γ, Δ ++ [φ₁.and φ₂])).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton,
    eval_and, le_himp_iff]
  set g := (bigAndList Γ).eval v; rw [sup_inf_left]
  exact le_inf ((inf_le_inf_right g inf_le_left).trans himp_inf_le)
    ((inf_le_inf_right g inf_le_right).trans himp_inf_le)

private lemma eval_orL_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    (Sequent.toFormula (φ₁ :: Γ, Δ)).eval v ⊓ (Sequent.toFormula (φ₂ :: Γ, Δ)).eval v ≤
      (Sequent.toFormula (φ₁.or φ₂ :: Γ, Δ)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_cons, eval_or, le_himp_iff,
    inf_sup_right, inf_sup_left]
  set g := (bigAndList Γ).eval v
  exact sup_le ((inf_le_inf_right (φ₁.eval v ⊓ g) inf_le_left).trans himp_inf_le)
    ((inf_le_inf_right (φ₂.eval v ⊓ g) inf_le_right).trans himp_inf_le)

private lemma eval_impL_le (φ ψ : IntFormula P) (Γ Δ Δ' : List (IntFormula P))
    (hΔ : (bigOrList Δ').eval v ≤ (bigOrList Δ).eval v) :
    (Sequent.toFormula (Γ, Δ' ++ [φ])).eval v ⊓ (Sequent.toFormula (ψ :: Γ, Δ)).eval v ≤
      (Sequent.toFormula (φ.imp ψ :: Γ, Δ)).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_cons, eval_bigOrList_append,
    bigOrList_singleton, eval_imp, le_himp_iff]
  set g := (bigAndList Γ).eval v; set d := (bigOrList Δ).eval v
  set d' := (bigOrList Δ').eval v; set a := φ.eval v; set b := ψ.eval v
  calc ((g ⇨ d' ⊔ a) ⊓ (b ⊓ g ⇨ d)) ⊓ ((a ⇨ b) ⊓ g)
      = ((g ⇨ d' ⊔ a) ⊓ g) ⊓ (a ⇨ b) ⊓ g ⊓ (b ⊓ g ⇨ d) := by rw [← inf_idem g]; ac_rfl
    _ ≤ (d' ⊔ a) ⊓ (a ⇨ b) ⊓ g ⊓ (b ⊓ g ⇨ d) :=
        inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le))
    _ = ((d' ⊓ (a ⇨ b)) ⊔ (a ⊓ (a ⇨ b))) ⊓ g ⊓ (b ⊓ g ⇨ d) := by rw [inf_sup_right]
    _ ≤ (d' ⊔ b) ⊓ g ⊓ (b ⊓ g ⇨ d) := inf_le_inf_right _ (inf_le_inf_right _
        (sup_le (inf_le_left.trans le_sup_left) (inf_himp_le.trans le_sup_right)))
    _ = (d' ⊓ g ⊓ (b ⊓ g ⇨ d)) ⊔ ((b ⊓ g) ⊓ (b ⊓ g ⇨ d)) := by rw [inf_sup_right, inf_sup_right]
    _ ≤ d := sup_le (inf_le_left.trans (inf_le_left.trans hΔ)) inf_himp_le

private lemma eval_impR_le (φ ψ : IntFormula P) (Γ Δ : List (IntFormula P))
    (hImp : Δ = [] ∨ ∀ a b c : H, a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c)) :
    (Sequent.toFormula (φ :: Γ, Δ ++ [ψ])).eval v ≤
      (Sequent.toFormula (Γ, Δ ++ [φ.imp ψ])).eval v := by
  rcases hImp with rfl | hBool
  · simp only [Sequent.eval_toFormula, List.nil_append, eval_bigAndList_cons,
      bigOrList_singleton, eval_imp, le_himp_iff]
    rw [show ((φ.eval v ⊓ (bigAndList Γ).eval v ⇨ ψ.eval v) ⊓ (bigAndList Γ).eval v) ⊓
        φ.eval v = (φ.eval v ⊓ (bigAndList Γ).eval v) ⊓
        (φ.eval v ⊓ (bigAndList Γ).eval v ⇨ ψ.eval v) from by ac_rfl]
    exact inf_himp_le
  · simp only [Sequent.eval_toFormula, eval_bigAndList_cons, eval_bigOrList_append,
      bigOrList_singleton, eval_imp, le_himp_iff]
    refine le_trans ?_ (hBool _ _ _); rw [le_himp_iff]
    rw [show ((φ.eval v ⊓ (bigAndList Γ).eval v ⇨ (bigOrList Δ).eval v ⊔ ψ.eval v) ⊓
        (bigAndList Γ).eval v) ⊓ φ.eval v = (φ.eval v ⊓ (bigAndList Γ).eval v) ⊓
        (φ.eval v ⊓ (bigAndList Γ).eval v ⇨ (bigOrList Δ).eval v ⊔ ψ.eval v) from by ac_rfl]
    exact inf_himp_le

private lemma inf_top_split_le {a x y b c : H} (hpre : (x ⇨ y) ⊔ (y ⇨ x) = ⊤)
    (h₁ : a ⊓ (x ⇨ y) ≤ b) (h₂ : a ⊓ (y ⇨ x) ≤ c) : a ≤ b ⊔ c :=
  calc a = (a ⊓ (x ⇨ y)) ⊔ (a ⊓ (y ⇨ x)) := by rw [← inf_sup_left, hpre, inf_top_eq]
    _ ≤ b ⊔ c := sup_le_sup h₁ h₂

private lemma eval_com_le (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤)
    (Γ Δ Γ' Δ' Θ Θ' : List (IntFormula P)) :
    (Sequent.toFormula (Γ ++ Δ, Θ)).eval v ⊓ (Sequent.toFormula (Γ' ++ Δ', Θ')).eval v ≤
      (Sequent.toFormula (Γ ++ Δ', Θ)).eval v ⊔ (Sequent.toFormula (Γ' ++ Δ, Θ')).eval v := by
  simp only [Sequent.eval_toFormula, eval_bigAndList_append]
  set g₁ := (bigAndList Γ).eval v; set d₁ := (bigAndList Δ).eval v
  set g₂ := (bigAndList Γ').eval v; set d₂ := (bigAndList Δ').eval v
  set t₁ := (bigOrList Θ).eval v; set t₂ := (bigOrList Θ').eval v
  refine inf_top_split_le (hpre d₂ d₁) ?_ ?_ <;> rw [le_himp_iff]
  · calc ((g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₂ ⊓ d₂ ⇨ t₂) ⊓ (d₂ ⇨ d₁)) ⊓ (g₁ ⊓ d₂)
      _ = ((g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₁ ⊓ ((d₂ ⇨ d₁) ⊓ d₂))) ⊓ (g₂ ⊓ d₂ ⇨ t₂) := by ac_rfl
      _ ≤ (g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₁ ⊓ d₁) :=
          inf_le_left.trans (inf_le_inf_left _ (inf_le_inf_left _ himp_inf_le))
      _ ≤ t₁ := himp_inf_le
  · calc ((g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₂ ⊓ d₂ ⇨ t₂) ⊓ (d₁ ⇨ d₂)) ⊓ (g₂ ⊓ d₁)
      _ = ((g₂ ⊓ d₂ ⇨ t₂) ⊓ (g₂ ⊓ ((d₁ ⇨ d₂) ⊓ d₁))) ⊓ (g₁ ⊓ d₁ ⇨ t₁) := by ac_rfl
      _ ≤ (g₂ ⊓ d₂ ⇨ t₂) ⊓ (g₂ ⊓ d₂) :=
          inf_le_left.trans (inf_le_inf_left _ (inf_le_inf_left _ himp_inf_le))
      _ ≤ t₂ := himp_inf_le

private lemma eval_step1 {S S' : Sequent P} {G : Hypersequent P}
    (hle : S'.toFormula.eval v ≤ S.toFormula.eval v)
    (h : (Hypersequent.toFormula (S' :: G)).eval v = ⊤) :
    (Hypersequent.toFormula (S :: G)).eval v = ⊤ := by
  simp only [Hypersequent.eval_toFormula_cons] at h ⊢; exact top_unique (h ▸ sup_le_sup_right hle _)

private lemma eval_step2 {S₁ S₂ S : Sequent P} {G : Hypersequent P}
    (hle : S₁.toFormula.eval v ⊓ S₂.toFormula.eval v ≤ S.toFormula.eval v)
    (h₁ : (Hypersequent.toFormula (S₁ :: G)).eval v = ⊤)
    (h₂ : (Hypersequent.toFormula (S₂ :: G)).eval v = ⊤) :
    (Hypersequent.toFormula (S :: G)).eval v = ⊤ := by
  simp only [Hypersequent.eval_toFormula_cons] at h₁ h₂ ⊢
  exact top_unique ((by rw [sup_inf_right, h₁, h₂, top_inf_eq] :
    (S₁.toFormula.eval v ⊓ S₂.toFormula.eval v) ⊔ (Hypersequent.toFormula G).eval v = ⊤) ▸
      sup_le_sup_right hle _)
end SequentInequalities

/-- General algebraic soundness of `PropHyperDeriv r G` in any Heyting algebra `H` satisfying
classical implication exportation (whenever `impR` is unrestricted) and prelinearity (whenever
`com` is enabled). -/
theorem PropHyperDeriv.eval_eq_top {r : PropHyperRules} {G : Hypersequent P}
    (d : PropHyperDeriv r G) {H : Type*} [HeytingAlgebra H] (v : P → H)
    (hImp : r.restrictedImpR = false → r.singleConclusion = false →
      ∀ a b c : H, a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c))
    (hPre : r.allowCom = true → ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) :
    G.toFormula.eval v = ⊤ := by
  induction d with
  | id _ | bot _ => simp [Sequent.toFormula_def]
  | ew _ _ _ ih => simp [ih]
  | ec _ ih =>
    simp only [Hypersequent.eval_toFormula_cons] at ih ⊢; rwa [← sup_assoc, sup_idem] at ih
  | ee G₁ S T G₂ _ ih =>
    rw [Hypersequent.toFormula_def,
      eval_bigOrList_perm v (((List.Perm.swap S T G₂).append_left G₁).map Sequent.toFormula)]
    simpa only [Hypersequent.toFormula_def] using ih
  | iwL φ _ ih => exact eval_step1 v (eval_iwL_le v φ _ _) ih
  | iwR ψ _ _ ih => exact eval_step1 v (eval_iwR_le v ψ _ _) ih
  | icL _ _ ih => exact eval_step1 v (eval_icL_eq v _ _ _).le ih
  | icR _ _ _ ih => exact eval_step1 v (eval_icR_eq v _ _ _).le ih
  | ieL Γ₁ Γ₂ φ ψ _ ih => exact eval_step1 v (eval_ieL_eq v Γ₁ Γ₂ φ ψ _).le ih
  | ieR Δ₁ Δ₂ φ ψ _ _ ih => exact eval_step1 v (eval_ieR_eq v _ Δ₁ Δ₂ φ ψ).le ih
  | cut δ _ _ _ ih₁ ih₂ => exact eval_step2 v (eval_cut_le v δ _ _ _ _) ih₁ ih₂
  | andL₁ φ₁ φ₂ _ ih => exact eval_step1 v (eval_andL₁_le v φ₁ φ₂ _ _) ih
  | andL₂ φ₁ φ₂ _ ih => exact eval_step1 v (eval_andL₂_le v φ₁ φ₂ _ _) ih
  | andR φ₁ φ₂ _ _ _ ih₁ ih₂ => exact eval_step2 v (eval_andR_le v φ₁ φ₂ _ _) ih₁ ih₂
  | orL φ₁ φ₂ _ _ ih₁ ih₂ => exact eval_step2 v (eval_orL_le v φ₁ φ₂ _ _) ih₁ ih₂
  | orR₁ φ₁ φ₂ _ _ ih => exact eval_step1 v (eval_orR₁_le v φ₁ φ₂ _ _) ih
  | orR₂ φ₁ φ₂ _ _ ih => exact eval_step1 v (eval_orR₂_le v φ₁ φ₂ _ _) ih
  | @impL φ ψ Γ Δ _ _ _ ih₁ ih₂ =>
    have hle : (bigOrList (if r.singleConclusion = true then [] else Δ)).eval v ≤
        (bigOrList Δ).eval v := by cases r.singleConclusion <;> simp
    exact eval_step2 v (eval_impL_le v φ ψ Γ Δ _ hle) ih₁ ih₂
  | @impR φ ψ Γ Δ _ h _ ih =>
    refine eval_step1 v (eval_impR_le v φ ψ Γ Δ ?_) ih
    cases hrr : r.restrictedImpR
    · cases hrs : r.singleConclusion
      · exact Or.inr (hImp hrr hrs)
      · exact Or.inl (h (Or.inr hrs))
    · exact Or.inl (h (Or.inl hrr))
  | com Γ Δ Γ' Δ' Θ Θ' hc _ _ ih₁ ih₂ =>
    simp only [Hypersequent.eval_toFormula_cons] at ih₁ ih₂ ⊢; rw [← sup_assoc]
    exact top_unique ((by rw [sup_inf_right, ih₁, ih₂, top_inf_eq] :
      ((Sequent.toFormula (Γ ++ Δ, Θ)).eval v ⊓ (Sequent.toFormula (Γ' ++ Δ', Θ')).eval v) ⊔
        (Hypersequent.toFormula _).eval v = ⊤) ▸
      sup_le_sup_right (eval_com_le v (hPre hc) Γ Δ Γ' Δ' Θ Θ') _)

private lemma propHyperProves_sound_int {r : PropHyperRules}
    (hr : r.restrictedImpR = true ∨ r.singleConclusion = true)
    (hno : r.allowCom = false) {G : Hypersequent P} (h : PropHyperProves r G) :
    IntProvable (∅ : Set (IntFormula P)) G.toFormula := by
  rcases h with ⟨d⟩
  refine IntProvable.iff_forall_eval_eq_top.mpr fun H _ v _ ↦ d.eval_eq_top v ?_ ?_
  · intro h1 h2; rcases hr with h' | h'
    exacts [False.elim (Bool.false_ne_true (h1.symm.trans h')),
      False.elim (Bool.false_ne_true (h2.symm.trans h'))]
  · intro hc; exact False.elim (Bool.false_ne_true (hno.symm.trans hc))

private lemma propHyperProves_sound_gd {r : PropHyperRules}
    (hr : r.restrictedImpR = true ∨ r.singleConclusion = true) {G : Hypersequent P}
    (h : PropHyperProves r G) : GDProvable (∅ : Set (IntFormula P)) G.toFormula := by
  rcases h with ⟨d⟩; refine GDProvable.iff_forall_prelinear_eval_eq_top.mpr fun H _ hpre v _ ↦
    d.eval_eq_top v (fun h1 h2 ↦ ?_) (fun _ ↦ hpre)
  rcases hr with h' | h'; exacts [False.elim (Bool.false_ne_true (h1.symm.trans h')),
    False.elim (Bool.false_ne_true (h2.symm.trans h'))]

private lemma bool_imp_sup_le {B : Type*} [BooleanAlgebra B] (a b c : B) :
    a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c) := by
  rw [BooleanAlgebra.himp_eq, BooleanAlgebra.himp_eq]; exact le_of_eq (by ac_rfl)

/-- Soundness of `HLK` with respect to classical propositional provability. -/
theorem hlk_sound {G : Hypersequent P} (h : PropHyperProves hlkRules G) :
    ClassicIntProvable (∅ : Set (IntFormula P)) G.toFormula := by
  rcases h with ⟨d⟩
  refine ClassicIntProvable.iff_forall_eval_eq_top.mpr fun B _ v _ ↦
    d.eval_eq_top v (fun _ _ ↦ bool_imp_sup_le) fun _ a b ↦ ?_
  calc (a ⇨ b) ⊔ (b ⇨ a) = (aᶜ ⊔ b) ⊔ (bᶜ ⊔ a) := by
        rw [BooleanAlgebra.himp_eq, BooleanAlgebra.himp_eq, sup_comm b, sup_comm a]
    _ = (aᶜ ⊔ a) ⊔ (b ⊔ bᶜ) := by ac_rfl
    _ = ⊤ := by rw [compl_sup_eq_top, top_sup_eq]

/-- Soundness of `HLK` with respect to Boolean validity in `Bool`. -/
theorem hlk_sound_bool {G : Hypersequent P} (h : PropHyperProves hlkRules G) :
    HeytingValid Bool G.toFormula :=
  (heytingValid_bool_iff_classicIntProvable G.toFormula).mpr (hlk_sound h)

/-- Equivalence of `HLK` provability with classical Hilbert provability. -/
theorem hlk_proves_iff_classicIntProvable (φ : IntFormula P) :
    PropHyperProves hlkRules [([], [φ])] ↔ ClassicIntProvable (∅ : Set (IntFormula P)) φ :=
  ⟨fun h ↦ .mp (by simpa only [Hypersequent.toFormula_singleton, Sequent.toFormula_mk,
    bigAndList_nil, bigOrList_singleton] using hlk_sound h) IntProvable.top.toClassic,
    hlk_complete⟩

/-- Equivalence of `HLK` provability with Boolean validity in `Bool`. -/
theorem hlk_proves_iff_heytingValid_bool (φ : IntFormula P) :
    PropHyperProves hlkRules [([], [φ])] ↔ HeytingValid Bool φ :=
  (hlk_proves_iff_classicIntProvable φ).trans (heytingValid_bool_iff_classicIntProvable φ).symm

/-- Soundness of `HLJ` with respect to intuitionistic propositional provability. -/
theorem hlj_sound {G : Hypersequent P} (h : PropHyperProves hljRules G) :
    IntProvable (∅ : Set (IntFormula P)) G.toFormula :=
  propHyperProves_sound_int (Or.inl rfl) rfl h

/-- Soundness of `HLJ'` with respect to intuitionistic propositional provability. -/
theorem hlj'_sound {G : Hypersequent P} (h : PropHyperProves hlj'Rules G) :
    IntProvable (∅ : Set (IntFormula P)) G.toFormula :=
  propHyperProves_sound_int (Or.inl rfl) rfl h

private lemma int_proves_iff_aux {r : PropHyperRules} {φ : IntFormula P}
    (hs : PropHyperProves r [([], [φ])] →
      IntProvable (∅ : Set (IntFormula P)) (Hypersequent.toFormula [([], [φ])]))
    (hc : IntProvable (∅ : Set (IntFormula P)) φ → PropHyperProves r [([], [φ])]) :
    PropHyperProves r [([], [φ])] ↔ IntProvable (∅ : Set (IntFormula P)) φ :=
  ⟨fun h ↦ .mp (by simpa only [Hypersequent.toFormula_singleton, Sequent.toFormula_mk,
    bigAndList_nil, bigOrList_singleton] using hs h) IntProvable.top, hc⟩

/-- Equivalence of `HLJ` provability with intuitionistic Hilbert provability. -/
theorem hlj_proves_iff_intProvable (φ : IntFormula P) : PropHyperProves hljRules [([], [φ])] ↔
    IntProvable (∅ : Set (IntFormula P)) φ := int_proves_iff_aux hlj_sound hlj_complete

/-- Equivalence of `HLJ'` provability with intuitionistic Hilbert provability. -/
theorem hlj'_proves_iff_intProvable (φ : IntFormula P) : PropHyperProves hlj'Rules [([], [φ])] ↔
    IntProvable (∅ : Set (IntFormula P)) φ := int_proves_iff_aux hlj'_sound hlj'_complete

/-- Heyting algebra completeness equivalence for `HLJ`. -/
theorem hlj_proves_iff_forall_heytingValid (φ : IntFormula P) :
    PropHyperProves hljRules [([], [φ])] ↔ ∀ (H : Type u) [HeytingAlgebra H], HeytingValid H φ := by
  rw [hlj_proves_iff_intProvable, IntProvable.iff_forall_eval_eq_top]; simp [heytingValid_iff]

/-- Kripke frame completeness equivalence for `HLJ`. -/
theorem hlj_proves_iff_forall_kripkeValidOn (φ : IntFormula P) :
    PropHyperProves hljRules [([], [φ])] ↔ ∀ (W : Type u) [PartialOrder W], KripkeValidOn W φ := by
  rw [hlj_proves_iff_intProvable, IntProvable.iff_forall_partialOrder_validInKripke]
  simp [kripkeValidOn_iff]

/-- Heyting algebra completeness equivalence for `HLJ'`. -/
theorem hlj'_proves_iff_forall_heytingValid (φ : IntFormula P) :
    PropHyperProves hlj'Rules [([], [φ])] ↔
      ∀ (H : Type u) [HeytingAlgebra H], HeytingValid H φ := by
  rw [hlj'_proves_iff_intProvable, IntProvable.iff_forall_eval_eq_top]; simp [heytingValid_iff]

/-- Kripke frame completeness equivalence for `HLJ'`. -/
theorem hlj'_proves_iff_forall_kripkeValidOn (φ : IntFormula P) :
    PropHyperProves hlj'Rules [([], [φ])] ↔ ∀ (W : Type u) [PartialOrder W], KripkeValidOn W φ := by
  rw [hlj'_proves_iff_intProvable, IntProvable.iff_forall_partialOrder_validInKripke]
  simp [kripkeValidOn_iff]

/-- Soundness of `HLJ + (com)` with respect to `GDProvable`. -/
theorem hljCom_sound {G : Hypersequent P} (h : PropHyperProves hljComRules G) :
    GDProvable (∅ : Set (IntFormula P)) G.toFormula := propHyperProves_sound_gd (Or.inl rfl) h

/-- Soundness of `HLJ' + (com)` with respect to `GDProvable`. -/
theorem hlj'Com_sound {G : Hypersequent P} (h : PropHyperProves hlj'ComRules G) :
    GDProvable (∅ : Set (IntFormula P)) G.toFormula := propHyperProves_sound_gd (Or.inl rfl) h

private lemma gd_proves_iff_aux {r : PropHyperRules} {φ : IntFormula P}
    (hs : PropHyperProves r [([], [φ])] →
      GDProvable (∅ : Set (IntFormula P)) (Hypersequent.toFormula [([], [φ])]))
    (hc : GDProvable (∅ : Set (IntFormula P)) φ → PropHyperProves r [([], [φ])]) :
    PropHyperProves r [([], [φ])] ↔ GDProvable (∅ : Set (IntFormula P)) φ :=
  ⟨fun h ↦ GDProvable.mp (by simpa only [Hypersequent.toFormula_singleton, Sequent.toFormula_mk,
    bigAndList_nil, bigOrList_singleton] using hs h) GDProvable.top, hc⟩

/-- Equivalence of `HLJ + (com)` provability with `GDProvable`. -/
theorem hljCom_proves_iff_gdProvable (φ : IntFormula P) : PropHyperProves hljComRules [([], [φ])] ↔
    GDProvable (∅ : Set (IntFormula P)) φ := gd_proves_iff_aux hljCom_sound hljCom_complete

/-- Equivalence of `HLJ' + (com)` provability with `GDProvable`. -/
theorem hlj'Com_proves_iff_gdProvable (φ : IntFormula P) :
    PropHyperProves hlj'ComRules [([], [φ])] ↔ GDProvable (∅ : Set (IntFormula P)) φ :=
  gd_proves_iff_aux hlj'Com_sound hlj'Com_complete

/-- Upward-linear Kripke frame completeness equivalence for `HLJ + (com)`. -/
theorem hljCom_proves_iff_forall_upwardLinear_kripkeValidOn (φ : IntFormula P) :
    PropHyperProves hljComRules [([], [φ])] ↔
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W → KripkeValidOn W φ :=
  (hljCom_proves_iff_gdProvable φ).trans GDProvable.empty_iff_forall_upwardLinear_kripkeValidOn

/-- Upward-linear Kripke frame completeness equivalence for `HLJ' + (com)`. -/
theorem hlj'Com_proves_iff_forall_upwardLinear_kripkeValidOn (φ : IntFormula P) :
    PropHyperProves hlj'ComRules [([], [φ])] ↔
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W → KripkeValidOn W φ :=
  (hlj'Com_proves_iff_gdProvable φ).trans GDProvable.empty_iff_forall_upwardLinear_kripkeValidOn
end Soundness
end IntFormula
