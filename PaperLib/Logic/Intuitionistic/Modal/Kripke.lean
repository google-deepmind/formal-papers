module

public import PaperLib.Logic.Intuitionistic.Modal.Basic

/-!
# Birelational Fischer Servi and MIPC Kripke Semantics

Birelational domain-indexed Kripke semantics for intuitionistic modal logics $\mathbf{FS}$
(Fischer Servi) and $\mathbf{MIPC}$ (monadic intuitionistic predicate / Prior–Bull modal logic)
over an arbitrary universe-polymorphic propositional variable carrier `P : Type u`:

- **Fischer Servi frames and $\mathbf{MIPC}$ frames**: `PaperLib.IntuitionisticModal.FSFrame W Δ`
  pairing a nonempty intuitionistic world poset `W` with monotone nonempty domains
  `domain : W → Set Δ` and a monotone accessibility relation `rel : W → Δ → Δ → Prop` supported
  in `domain w × domain w`, together with the total domain-relation specialization
  `PaperLib.IntuitionisticModal.FSFrame.IsMIPC`.
- **Persistent valuations**: `PaperLib.IntuitionisticModal.FSValuation F P` assigning monotone
  truth subsets `val w p ⊆ F.domain w`, with renaming precomposition
  (`PaperLib.IntuitionisticModal.FSValuation.comp`), pointwise update
  (`PaperLib.IntuitionisticModal.FSValuation.update`), and substitution pullback
  (`PaperLib.IntuitionisticModal.FSValuation.ofBind`).
- **Birelational forcing and modal iterations**:
  `PaperLib.IntuitionisticModal.IntModalFormula.Forces`, persistence along the world poset
  (`PaperLib.IntuitionisticModal.IntModalFormula.Forces.mono`), variable congruence
  (`PaperLib.IntuitionisticModal.IntModalFormula.forces_congr`), renaming
  (`PaperLib.IntuitionisticModal.IntModalFormula.forces_map`), substitution
  (`PaperLib.IntuitionisticModal.IntModalFormula.forces_ofBind_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_bind`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_subst`), relational composition powers
  (`PaperLib.IntuitionisticModal.relPow`), and exact semantic characterizations of `diaIter`,
  `boxIter`, `diaLe`, and `boxLe`.
- **Validity and semantic logics**: model validity
  (`PaperLib.IntuitionisticModal.IntModalFormula.ValidInModel`), frame validity
  (`PaperLib.IntuitionisticModal.FSFrame.Valid`), normal and Fischer Servi validity principles,
  the semantic logics `PaperLib.IntuitionisticModal.fsLogic` and
  `PaperLib.IntuitionisticModal.mipcLogic` closed under modus ponens, necessitation, renaming,
  simultaneous substitution, and single-variable substitution, and strict separation
  `fsLogic P ⊂ mipcLogic P` witnessed by `◇⊤`, together with non-validity of excluded middle in
  `mipcLogic`.

## Main definitions

- `PaperLib.IntuitionisticModal.FSFrame`, `PaperLib.IntuitionisticModal.FSFrame.IsMIPC`,
  `PaperLib.IntuitionisticModal.FSFrame.ofTotalMIPC`.
- `PaperLib.IntuitionisticModal.FSValuation`, `PaperLib.IntuitionisticModal.FSValuation.empty`,
  `PaperLib.IntuitionisticModal.FSValuation.univ`,
  `PaperLib.IntuitionisticModal.FSValuation.comp`,
  `PaperLib.IntuitionisticModal.FSValuation.update`,
  `PaperLib.IntuitionisticModal.FSValuation.ofBind`,
  `PaperLib.IntuitionisticModal.FSValuation.updateFormula`.
- `PaperLib.IntuitionisticModal.IntModalFormula.Forces`, `PaperLib.IntuitionisticModal.relPow`.
- `PaperLib.IntuitionisticModal.IntModalFormula.ValidInModel`,
  `PaperLib.IntuitionisticModal.FSFrame.Valid`, `PaperLib.IntuitionisticModal.fsLogic`,
  `PaperLib.IntuitionisticModal.mipcLogic`.

## Main results

- `PaperLib.IntuitionisticModal.FSFrame.IsMIPC.rel_iff`,
  `PaperLib.IntuitionisticModal.FSFrame.exists_nontrivial_isMIPC`,
  `PaperLib.IntuitionisticModal.FSFrame.exists_nontrivial_not_isMIPC`.
- `PaperLib.IntuitionisticModal.IntModalFormula.Forces.mono`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_congr`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_map`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_ofBind_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_bind`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_subst`.
- `PaperLib.IntuitionisticModal.relPow_mono`, `PaperLib.IntuitionisticModal.relPow_add`,
  `PaperLib.IntuitionisticModal.FSFrame.relPow_mono`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_diaIter_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_boxIter_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_diaLe_iff`,
  `PaperLib.IntuitionisticModal.IntModalFormula.forces_boxLe_iff`.
- `PaperLib.IntuitionisticModal.FSFrame.Valid.k_box`,
  `PaperLib.IntuitionisticModal.FSFrame.Valid.k_dia`,
  `PaperLib.IntuitionisticModal.FSFrame.Valid.fs_dia_imp`,
  `PaperLib.IntuitionisticModal.FSFrame.Valid.fs_imp_box`,
  `PaperLib.IntuitionisticModal.FSFrame.IsMIPC.valid_dia_top`,
  `PaperLib.IntuitionisticModal.FSFrame.IsMIPC.valid_t_box`,
  `PaperLib.IntuitionisticModal.FSFrame.IsMIPC.valid_t_dia`,
  `PaperLib.IntuitionisticModal.FSFrame.IsMIPC.valid_five_dia`,
  `PaperLib.IntuitionisticModal.FSFrame.IsMIPC.valid_five_box`.
- `PaperLib.IntuitionisticModal.fsLogic_subset_mipcLogic`,
  `PaperLib.IntuitionisticModal.fsLogic.mp`, `PaperLib.IntuitionisticModal.fsLogic.box`,
  `PaperLib.IntuitionisticModal.fsLogic.bind`, `PaperLib.IntuitionisticModal.fsLogic.subst`,
  `PaperLib.IntuitionisticModal.mipcLogic.mp`, `PaperLib.IntuitionisticModal.mipcLogic.box`,
  `PaperLib.IntuitionisticModal.mipcLogic.bind`, `PaperLib.IntuitionisticModal.mipcLogic.subst`.
- `PaperLib.IntuitionisticModal.bot_imp_mem_fsLogic`,
  `PaperLib.IntuitionisticModal.bot_not_mem_mipcLogic`,
  `PaperLib.IntuitionisticModal.em_not_mem_mipcLogic`,
  `PaperLib.IntuitionisticModal.dia_top_mem_mipcLogic`,
  `PaperLib.IntuitionisticModal.dia_top_not_mem_fsLogic`,
  `PaperLib.IntuitionisticModal.fsLogic_ssubset_mipcLogic`.

## References

- R. A. Bull, *MIPC as the formalisation of an intuitionist concept of modality*, J. Symbolic
  Logic (1966), `doi:10.2307/2269696`.
- H. Ono, *On Some Intuitionistic Modal Logics*, Publ. RIMS **13** (1977), 687–722,
  `doi:10.2977/prims/1195189604`.
- G. Bezhanishvili, *Varieties of Monadic Heyting Algebras. Part I*, Studia Logica (1998),
  `doi:10.1023/a:1005073905902`.
- F. Wolter and M. Zakharyaschev, *Intuitionistic Modal Logic*, in *Logic at Work*, Springer, 1999,
  pp. 227–238, `doi:10.1007/978-94-017-2109-7_17`.
* Gordon Plotkin and Colin Stirling, *A framework for intuitionistic modal logics*, TARK 1986,
  399–406.
* Alex K. Simpson, *The Proof Theory and Semantics of Intuitionistic Modal Logic*, PhD thesis,
  University of Edinburgh (1994).
* Ian Shillito and Andrea Corradini, *Completeness and Correspondence for Intuitionistic Modal
  Logics in Rocq*, LICS 2025, doi:10.1109/LICS65433.2025.00059 (arXiv:2408.00262; prior Rocq
  mechanization: https://github.com/ianshil/CK).
* M. Rybakov, D. Shkatov, *On algorithmic expressivity of finite-variable fragments of
  intuitionistic modal logics*, arXiv:2306.15202 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.IntuitionisticModal

universe u v w d

/-! ### Fischer Servi Frames, MIPC Frames, and Persistent Valuations -/

/-- Birelational domain-indexed Fischer Servi frame `(W, ≤, domain, relSet)` with nonempty world
poset `W`, monotone nonempty domains `domain w ⊆ Δ`, and monotone world-indexed modal relation
`relSet w ⊆ Δ × Δ` supported inside `domain w × domain w`. -/
@[ext]
structure FSFrame (W : Type w) (Δ : Type d) [PartialOrder W] where
  /-- The intuitionistic world poset `W` is nonempty. -/
  nonemptyW : Nonempty W
  /-- Individual domain `domain w ⊆ Δ` attached to each world `w : W`. -/
  domain : W → Set Δ
  /-- Every world `w : W` has a nonempty domain `domain w`. -/
  domain_nonempty : ∀ w : W, (domain w).Nonempty
  /-- Domains grow monotonically along `w ≤ v`. -/
  domain_mono : ∀ ⦃w v : W⦄, w ≤ v → domain w ⊆ domain v
  /-- World-indexed modal accessibility relation `relSet w ⊆ Δ × Δ` on `Δ`. -/
  relSet : W → Set (Δ × Δ)
  /-- Left endpoints of `relSet w` belong to `domain w`. -/
  relSet_subset_left : ∀ ⦃w : W⦄ ⦃x y : Δ⦄, (x, y) ∈ relSet w → x ∈ domain w
  /-- Right endpoints of `relSet w` belong to `domain w`. -/
  relSet_subset_right : ∀ ⦃w : W⦄ ⦃x y : Δ⦄, (x, y) ∈ relSet w → y ∈ domain w
  /-- Modal accessibility grows monotonically along `w ≤ v`. -/
  relSet_mono : ∀ ⦃w v : W⦄, w ≤ v → relSet w ⊆ relSet v

namespace FSFrame
section Basic
variable {W : Type w} {Δ : Type d} [PartialOrder W]

/-- World-indexed modal accessibility relation `F.rel w x y` (`(x, y) ∈ F.relSet w`). -/
@[expose] def rel (F : FSFrame W Δ) (w : W) (x y : Δ) : Prop := (x, y) ∈ F.relSet w

/-- Characterization of `F.rel w x y` in terms of `F.relSet w`. -/
@[grind =] theorem rel_iff_mem_relSet (F : FSFrame W Δ) (w : W) (x y : Δ) :
    F.rel w x y ↔ (x, y) ∈ F.relSet w := Iff.rfl

/-- Left endpoints of `F.rel w` belong to `F.domain w`. -/
theorem rel_subset_left (F : FSFrame W Δ) ⦃w : W⦄ ⦃x y : Δ⦄ (h : F.rel w x y) :
    x ∈ F.domain w := F.relSet_subset_left h

/-- Right endpoints of `F.rel w` belong to `F.domain w`. -/
theorem rel_subset_right (F : FSFrame W Δ) ⦃w : W⦄ ⦃x y : Δ⦄ (h : F.rel w x y) :
    y ∈ F.domain w := F.relSet_subset_right h

/-- Modal accessibility grows monotonically along `w ≤ v`. -/
theorem rel_mono (F : FSFrame W Δ) ⦃w v : W⦄ (hwv : w ≤ v) ⦃x y : Δ⦄ (h : F.rel w x y) :
    F.rel v x y := F.relSet_mono hwv h

/-- An `FSFrame W Δ` is an `MIPC` frame (`F.IsMIPC`) when `F.rel w` relates every pair of
elements in `F.domain w`. -/
@[expose] def IsMIPC (F : FSFrame W Δ) : Prop :=
  ∀ ⦃w : W⦄ ⦃x y : Δ⦄, x ∈ F.domain w → y ∈ F.domain w → F.rel w x y

lemma isMIPC_def (F : FSFrame W Δ) :
    F.IsMIPC = ∀ ⦃w : W⦄ ⦃x y : Δ⦄, x ∈ F.domain w → y ∈ F.domain w → F.rel w x y := rfl

@[grind =] theorem isMIPC_iff {F : FSFrame W Δ} :
    F.IsMIPC ↔ ∀ ⦃w : W⦄ ⦃x y : Δ⦄, x ∈ F.domain w → y ∈ F.domain w → F.rel w x y := Iff.rfl

/-- In an `MIPC` frame, `F.rel w x y` holds if and only if both `x` and `y` belong to
`F.domain w`. -/
theorem IsMIPC.rel_iff {F : FSFrame W Δ} (h : F.IsMIPC) {w : W} {x y : Δ} :
    F.rel w x y ↔ x ∈ F.domain w ∧ y ∈ F.domain w :=
  ⟨fun hrel ↦ ⟨F.rel_subset_left hrel, F.rel_subset_right hrel⟩, fun ⟨hx, hy⟩ ↦ h hx hy⟩

/-- Elementwise domain persistence along `w ≤ v`. -/
theorem domain_mem_of_le (F : FSFrame W Δ) {w v : W} (hwv : w ≤ v) {x : Δ}
    (hx : x ∈ F.domain w) : x ∈ F.domain v :=
  F.domain_mono hwv hx

end Basic

section TotalMIPC

/-- Canonical `MIPC` Fischer Servi frame on nonempty `W` and `Δ` with full domain `Set.univ`
and universal modal accessibility relation. -/
@[expose] def ofTotalMIPC (W : Type w) (Δ : Type d) [PartialOrder W] [Nonempty W] [Nonempty Δ] :
    FSFrame W Δ where
  nonemptyW := inferInstance
  domain _ := Set.univ
  domain_nonempty _ := Set.univ_nonempty
  domain_mono _ _ _ := Set.Subset.rfl
  relSet _ := Set.univ
  relSet_subset_left _ _ _ _ := trivial
  relSet_subset_right _ _ _ _ := trivial
  relSet_mono _ _ _ := Set.Subset.rfl

@[simp, grind =] lemma ofTotalMIPC_domain (W : Type w) (Δ : Type d) [PartialOrder W]
    [Nonempty W] [Nonempty Δ] (w : W) : (ofTotalMIPC W Δ).domain w = Set.univ := rfl

@[simp, grind =] lemma ofTotalMIPC_rel (W : Type w) (Δ : Type d) [PartialOrder W]
    [Nonempty W] [Nonempty Δ] (w : W) (x y : Δ) : (ofTotalMIPC W Δ).rel w x y ↔ True := Iff.rfl

/-- Every total frame `FSFrame.ofTotalMIPC W Δ` satisfies `FSFrame.IsMIPC`. -/
theorem isMIPC_ofTotalMIPC (W : Type w) (Δ : Type d) [PartialOrder W] [Nonempty W] [Nonempty Δ] :
    (ofTotalMIPC W Δ).IsMIPC := fun _ _ _ _ _ ↦ trivial

end TotalMIPC

private def twoPointDeadEndFrame : FSFrame Bool Bool where
  nonemptyW := ⟨false⟩
  domain w := if w = true then Set.univ else {false}
  domain_nonempty w := ⟨false, by cases w <;> simp⟩
  domain_mono w v hwv x hx := by
    cases w <;> cases v
    · exact hx
    · simp
    · exact False.elim ((by decide : ¬ (true ≤ false)) hwv)
    · exact hx
  relSet w := {p | w = true ∧ p.1 = true ∧ p.2 = false}
  relSet_subset_left _ _ _ hrel := by simp [hrel.1]
  relSet_subset_right _ _ _ hrel := by simp [hrel.1]
  relSet_mono w v hwv _ hrel := by
    cases w <;> cases v
    · exact hrel
    · simp at hrel
    · exact False.elim ((by decide : ¬ (true ≤ false)) hwv)
    · exact hrel

/-- Non-vacuity witness: there exists a nontrivial `MIPC` Fischer Servi frame over nontrivial
types `W` and `Δ`. -/
theorem exists_nontrivial_isMIPC :
    ∃ (W Δ : Type) (_ : PartialOrder W) (_ : Nontrivial W) (_ : Nontrivial Δ)
      (F : FSFrame W Δ), F.IsMIPC :=
  ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, ofTotalMIPC Bool Bool,
    isMIPC_ofTotalMIPC Bool Bool⟩

/-- Non-tautology witness: there exists a nontrivial non-`MIPC` Fischer Servi frame with nonempty
modal accessibility relation. -/
theorem exists_nontrivial_not_isMIPC :
    ∃ (W Δ : Type) (_ : PartialOrder W) (_ : Nontrivial W) (_ : Nontrivial Δ)
      (F : FSFrame W Δ), ¬ F.IsMIPC ∧ ∃ w x y, F.rel w x y := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, twoPointDeadEndFrame, ?_,
    ⟨true, true, false, rfl, rfl, rfl⟩⟩
  intro hmipc
  have hrel := hmipc (w := false) (x := false) (y := false)
    (by simp [twoPointDeadEndFrame]) (by simp [twoPointDeadEndFrame])
  exact Bool.false_ne_true hrel.1

end FSFrame

/-- Persistent valuation `V : FSValuation F P` on a Fischer Servi frame `F : FSFrame W Δ`,
assigning to each `(w, p)` a subset `V.val w p ⊆ F.domain w` monotone along `w ≤ v`. -/
@[ext]
structure FSValuation {W : Type w} {Δ : Type d} [PartialOrder W] (F : FSFrame W Δ)
    (P : Type u) where
  /-- Atomic truth set `val w p ⊆ F.domain w` at world `w : W` and variable `p : P`. -/
  val : W → P → Set Δ
  /-- Every atomic truth set at `w` lies inside `F.domain w`. -/
  subset_domain : ∀ w p, val w p ⊆ F.domain w
  /-- Persistence (heredity) of atomic truth sets along `w ≤ v`. -/
  mono : ∀ ⦃w v : W⦄, w ≤ v → ∀ p, val w p ⊆ val v p

namespace FSValuation
section Basic
variable {W : Type w} {Δ : Type d} [PartialOrder W] {F : FSFrame W Δ}
variable {P : Type u} {Q : Type v} {R : Type*}

/-- Empty persistent valuation assigning `∅` to every world and variable. -/
@[expose] def empty (F : FSFrame W Δ) (P : Type u) : FSValuation F P where
  val _ _ := ∅
  subset_domain _ _ := Set.empty_subset _
  mono _ _ _ _ := Set.Subset.rfl

lemma empty_def (F : FSFrame W Δ) (P : Type u) :
    empty F P = ⟨fun _ _ ↦ ∅, fun _ _ ↦ Set.empty_subset _, fun _ _ _ _ ↦ Set.Subset.rfl⟩ := rfl

@[simp, grind =] lemma empty_val (F : FSFrame W Δ) (P : Type u) (w : W) (p : P) :
    (empty F P).val w p = ∅ := rfl

/-- Every Fischer Servi frame carries at least the empty persistent valuation. -/
instance instInhabited (F : FSFrame W Δ) (P : Type u) : Inhabited (FSValuation F P) := ⟨empty F P⟩

/-- Universal persistent valuation assigning `F.domain w` to every variable at world `w`. -/
@[expose] def univ (F : FSFrame W Δ) (P : Type u) : FSValuation F P where
  val w _ := F.domain w
  subset_domain _ _ := Set.Subset.rfl
  mono _ _ hwv _ := F.domain_mono hwv

lemma univ_def (F : FSFrame W Δ) (P : Type u) :
    univ F P = ⟨fun w _ ↦ F.domain w, fun _ _ ↦ Set.Subset.rfl,
      fun _ _ hwv _ ↦ F.domain_mono hwv⟩ := rfl

@[simp, grind =] lemma univ_val (F : FSFrame W Δ) (P : Type u) (w : W) (p : P) :
    (univ F P).val w p = F.domain w := rfl

/-- Precompose a persistent valuation `V : FSValuation F Q` along a renaming `f : P → Q`. -/
@[expose] def comp (V : FSValuation F Q) (f : P → Q) : FSValuation F P where
  val w p := V.val w (f p)
  subset_domain w p := V.subset_domain w (f p)
  mono _ _ hwv p := V.mono hwv (f p)

lemma comp_def (V : FSValuation F Q) (f : P → Q) :
    V.comp f = ⟨fun w p ↦ V.val w (f p), fun w p ↦ V.subset_domain w (f p),
      fun _ _ hwv p ↦ V.mono hwv (f p)⟩ := rfl

@[simp, grind =] lemma comp_val (V : FSValuation F Q) (f : P → Q) (w : W) (p : P) :
    (V.comp f).val w p = V.val w (f p) := rfl

@[simp, grind =] theorem comp_id (V : FSValuation F P) : V.comp id = V := by ext; rfl

@[simp, grind =] theorem comp_comp (V : FSValuation F R) (g : Q → R) (f : P → Q) :
    V.comp (g ∘ f) = (V.comp g).comp f := rfl

/-- Update a persistent valuation `V : FSValuation F P` at `p : P` with a persistent family of
subsets `s : W → Set Δ` inside `F.domain`. -/
@[expose] def update [DecidableEq P] (V : FSValuation F P) (p : P) (s : W → Set Δ)
    (hdom : ∀ w, s w ⊆ F.domain w) (hmono : ∀ ⦃w v : W⦄, w ≤ v → s w ⊆ s v) :
    FSValuation F P where
  val w q := if q = p then s w else V.val w q
  subset_domain w q := by split_ifs; exacts [hdom w, V.subset_domain w q]
  mono _ _ hwv q := by split_ifs; exacts [hmono hwv, V.mono hwv q]

lemma update_def [DecidableEq P] (V : FSValuation F P) (p : P) (s : W → Set Δ)
    (hdom : ∀ w, s w ⊆ F.domain w) (hmono : ∀ ⦃w v : W⦄, w ≤ v → s w ⊆ s v) (w : W) (q : P) :
    (V.update p s hdom hmono).val w q = if q = p then s w else V.val w q := rfl

@[simp, grind =] lemma update_val_self [DecidableEq P] (V : FSValuation F P) (p : P)
    (s : W → Set Δ) (hdom : ∀ w, s w ⊆ F.domain w) (hmono : ∀ ⦃w v : W⦄, w ≤ v → s w ⊆ s v)
    (w : W) : (V.update p s hdom hmono).val w p = s w := by
  rw [update_def]; simp

@[simp] lemma update_val_ne [DecidableEq P] (V : FSValuation F P) {p q : P} (hq : q ≠ p)
    (s : W → Set Δ) (hdom : ∀ w, s w ⊆ F.domain w) (hmono : ∀ ⦃w v : W⦄, w ≤ v → s w ⊆ s v)
    (w : W) : (V.update p s hdom hmono).val w q = V.val w q := by
  rw [update_def]; simp [hq]

end Basic
end FSValuation

/-! ### Birelational Forcing, Heredity, and Syntactic Substitution -/

namespace IntModalFormula
section Forcing
variable {P : Type u} {Q : Type v} {W : Type w} {Δ : Type d} [PartialOrder W]

/-- Birelational Fischer Servi Kripke forcing `Forces F V w x φ` (`(w, x) ⊩ φ`) at world `w : W`
and domain element `x : Δ` under valuation `V : FSValuation F P`. -/
@[expose] def Forces (F : FSFrame W Δ) (V : FSValuation F P) : W → Δ → IntModalFormula P → Prop
  | w, x, var p => x ∈ V.val w p
  | _, _, bot => False
  | w, x, and φ ψ => Forces F V w x φ ∧ Forces F V w x ψ
  | w, x, or φ ψ => Forces F V w x φ ∨ Forces F V w x ψ
  | w, x, imp φ ψ => ∀ ⦃v : W⦄, w ≤ v → Forces F V v x φ → Forces F V v x ψ
  | w, x, dia φ => ∃ y : Δ, F.rel w x y ∧ Forces F V w y φ
  | w, x, box φ => ∀ ⦃v : W⦄, w ≤ v → ∀ ⦃y : Δ⦄, F.rel v x y → Forces F V v y φ

lemma forces_def (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ : IntModalFormula P) :
    Forces F V w x φ = match φ with
      | var p => x ∈ V.val w p
      | bot => False
      | and a b => Forces F V w x a ∧ Forces F V w x b
      | or a b => Forces F V w x a ∨ Forces F V w x b
      | imp a b => ∀ ⦃v : W⦄, w ≤ v → Forces F V v x a → Forces F V v x b
      | dia a => ∃ y : Δ, F.rel w x y ∧ Forces F V w y a
      | box a => ∀ ⦃v : W⦄, w ≤ v → ∀ ⦃y : Δ⦄, F.rel v x y → Forces F V v y a := by
  cases φ <;> rfl

@[simp, grind =] lemma forces_var (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (p : P) : Forces F V w x (var p) ↔ x ∈ V.val w p := Iff.rfl

@[simp, grind =] lemma forces_bot (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ) :
    Forces F V w x (bot : IntModalFormula P) ↔ False := Iff.rfl

/-- Falsum `IntModalFormula.bot` is never forced at any world and point. -/
theorem not_forces_bot (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ) :
    ¬ Forces F V w x (bot : IntModalFormula P) := id

@[simp, grind =] lemma forces_and (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ ψ : IntModalFormula P) :
    Forces F V w x (φ.and ψ) ↔ Forces F V w x φ ∧ Forces F V w x ψ := Iff.rfl

@[simp, grind =] lemma forces_or (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ ψ : IntModalFormula P) :
    Forces F V w x (φ.or ψ) ↔ Forces F V w x φ ∨ Forces F V w x ψ := Iff.rfl

@[simp, grind =] lemma forces_imp (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ ψ : IntModalFormula P) :
    Forces F V w x (φ.imp ψ) ↔ ∀ ⦃v : W⦄, w ≤ v → Forces F V v x φ → Forces F V v x ψ :=
  Iff.rfl

@[simp, grind =] lemma forces_dia (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ : IntModalFormula P) :
    Forces F V w x φ.dia ↔ ∃ y : Δ, F.rel w x y ∧ Forces F V w y φ := Iff.rfl

@[simp, grind =] lemma forces_box (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ : IntModalFormula P) :
    Forces F V w x φ.box ↔ ∀ ⦃v : W⦄, w ≤ v → ∀ ⦃y : Δ⦄, F.rel v x y → Forces F V v y φ :=
  Iff.rfl

@[simp, grind =] theorem forces_top (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ) :
    Forces F V w x (top : IntModalFormula P) ↔ True := by
  rw [top_def]; exact iff_true_intro fun _ _ h ↦ h

/-- Direct proof that `IntModalFormula.top` is forced at every world and point. -/
theorem forces_top' (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ) :
    Forces F V w x (top : IntModalFormula P) := (forces_top F V w x).mpr trivial

@[simp, grind =] theorem forces_neg (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ : IntModalFormula P) :
    Forces F V w x φ.neg ↔ ∀ ⦃v : W⦄, w ≤ v → ¬ Forces F V v x φ := by
  rw [neg_def, forces_imp]; simp only [forces_bot]

@[simp, grind =] theorem forces_biimp (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (φ ψ : IntModalFormula P) :
    Forces F V w x (φ.biimp ψ) ↔
      ∀ ⦃v : W⦄, w ≤ v → (Forces F V v x φ ↔ Forces F V v x ψ) := by
  rw [biimp_def]
  exact ⟨fun ⟨h₁, h₂⟩ _ hwv ↦ ⟨h₁ hwv, h₂ hwv⟩,
    fun h ↦ ⟨fun _ hwv ↦ (h hwv).mp, fun _ hwv ↦ (h hwv).mpr⟩⟩

@[simp, grind =] theorem forces_conjList (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (l : List (IntModalFormula P)) :
    Forces F V w x (conjList l) ↔ ∀ φ ∈ l, Forces F V w x φ := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest => simp [ih]

@[simp, grind =] theorem forces_disjList (F : FSFrame W Δ) (V : FSValuation F P) (w : W) (x : Δ)
    (l : List (IntModalFormula P)) :
    Forces F V w x (disjList l) ↔ ∃ φ ∈ l, Forces F V w x φ := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest => simp [ih]

/-- Heredity (intuitionistic persistence) of birelational forcing along `w ≤ v`. -/
theorem Forces.mono {F : FSFrame W Δ} {V : FSValuation F P} {φ : IntModalFormula P} {w v : W}
    (hwv : w ≤ v) {x : Δ} (h : Forces F V w x φ) : Forces F V v x φ := by
  induction φ generalizing w v x with
  | var p => exact V.mono hwv p h
  | bot => exact h.elim
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwv h.1, ih₂ hwv h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwv) (ih₂ hwv)
  | imp _ _ _ _ => exact fun _ hvu hu ↦ h (hwv.trans hvu) hu
  | dia _ ih =>
    rcases h with ⟨y, hrel, hy⟩
    exact ⟨y, F.rel_mono hwv hrel, ih hwv hy⟩
  | box _ _ => exact fun _ hvu _ huy ↦ h (hwv.trans hvu) huy

/-- Forcing of `φ` at `(w, x)` depends only on the values of `V` at worlds `v ≥ w` and variables
`p ∈ φ.varSet`. -/
theorem forces_congr {F : FSFrame W Δ} {V₁ V₂ : FSValuation F P} {w : W} {x : Δ}
    {φ : IntModalFormula P}
    (h : ∀ ⦃v : W⦄, w ≤ v → ∀ p ∈ φ.varSet, V₁.val v p = V₂.val v p) :
    Forces F V₁ w x φ ↔ Forces F V₂ w x φ := by
  induction φ generalizing w x with
  | var p => rw [forces_var, forces_var, h le_rfl p (Set.mem_singleton p)]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ fun _ hv p hp ↦ h hv p (Set.mem_union_left _ hp))
      (ih₂ fun _ hv p hp ↦ h hv p (Set.mem_union_right _ hp))
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ fun _ hv p hp ↦ h hv p (Set.mem_union_left _ hp))
      (ih₂ fun _ hv p hp ↦ h hv p (Set.mem_union_right _ hp))
  | imp _ _ ih₁ ih₂ =>
    refine forall_congr' fun _ ↦ imp_congr_right fun hwv ↦ imp_congr ?_ ?_
    · exact ih₁ fun _ hvu p hp ↦ h (hwv.trans hvu) p (Set.mem_union_left _ hp)
    · exact ih₂ fun _ hvu p hp ↦ h (hwv.trans hvu) p (Set.mem_union_right _ hp)
  | dia _ ih => exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ih h
  | box _ ih =>
    exact forall_congr' fun _ ↦ imp_congr_right fun hwv ↦ forall_congr' fun _ ↦
      imp_congr_right fun _ ↦ ih fun _ hvu p hp ↦ h (hwv.trans hvu) p hp

/-- Forcing a renamed formula `φ.map f` under `V` coincides with forcing `φ` under `V.comp f`. -/
@[simp, grind =] theorem forces_map (F : FSFrame W Δ) (f : P → Q) (V : FSValuation F Q) (w : W)
    (x : Δ) (φ : IntModalFormula P) :
    Forces F V w x (φ.map f) ↔ Forces F (V.comp f) w x φ := by
  induction φ generalizing w x <;> simp [*]

end Forcing
end IntModalFormula

namespace FSValuation
section SubstValuations
variable {P : Type u} {Q : Type v} {W : Type w} {Δ : Type d} [PartialOrder W]
variable {F : FSFrame W Δ}

/-- Pullback valuation `V.ofBind σ` along a simultaneous substitution `σ : P → IntModalFormula Q`,
mapping `(w, p)` to `{x ∈ F.domain w | IntModalFormula.Forces F V w x (σ p)}`. -/
@[expose] def ofBind (V : FSValuation F Q) (σ : P → IntModalFormula Q) : FSValuation F P where
  val w p := {x ∈ F.domain w | IntModalFormula.Forces F V w x (σ p)}
  subset_domain _ _ := Set.sep_subset _ _
  mono _ _ hwv _ _ hx := ⟨F.domain_mem_of_le hwv hx.1, hx.2.mono hwv⟩

lemma ofBind_def (V : FSValuation F Q) (σ : P → IntModalFormula Q) :
    V.ofBind σ = ⟨fun w p ↦ {x ∈ F.domain w | IntModalFormula.Forces F V w x (σ p)},
      fun _ _ ↦ Set.sep_subset _ _,
      fun _ _ hwv _ _ hx ↦ ⟨F.domain_mem_of_le hwv hx.1, hx.2.mono hwv⟩⟩ := rfl

/-- Value of the substitution pullback valuation `V.ofBind σ` at world `w` and variable `p`. -/
lemma ofBind_val (V : FSValuation F Q) (σ : P → IntModalFormula Q) (w : W) (p : P) :
    (V.ofBind σ).val w p = {x ∈ F.domain w | IntModalFormula.Forces F V w x (σ p)} := rfl

@[simp, grind =] lemma mem_ofBind_val_iff {V : FSValuation F Q} {σ : P → IntModalFormula Q}
    {w : W} {p : P} {x : Δ} :
    x ∈ (V.ofBind σ).val w p ↔ x ∈ F.domain w ∧ IntModalFormula.Forces F V w x (σ p) :=
  Iff.rfl

/-- Monotonicity of the domain-restricted forcing truth set of `ψ` along `w ≤ v`. -/
theorem updateFormula_mono (V : FSValuation F P) (ψ : IntModalFormula P) :
    ∀ ⦃w v : W⦄, w ≤ v →
      {x ∈ F.domain w | IntModalFormula.Forces F V w x ψ} ⊆
        {x ∈ F.domain v | IntModalFormula.Forces F V v x ψ} :=
  fun _ _ hwv _ hx ↦ ⟨F.domain_mem_of_le hwv hx.1, hx.2.mono hwv⟩

/-- Update a persistent valuation `V : FSValuation F P` at variable `p : P` with the
domain-restricted forcing truth set of `ψ : IntModalFormula P`. -/
@[expose] def updateFormula [DecidableEq P] (V : FSValuation F P) (p : P)
    (ψ : IntModalFormula P) : FSValuation F P :=
  V.update p (fun w ↦ {x ∈ F.domain w | IntModalFormula.Forces F V w x ψ})
    (fun _ ↦ Set.sep_subset _ _) (updateFormula_mono V ψ)

lemma updateFormula_def [DecidableEq P] (V : FSValuation F P) (p : P) (ψ : IntModalFormula P) :
    V.updateFormula p ψ =
      V.update p (fun w ↦ {x ∈ F.domain w | IntModalFormula.Forces F V w x ψ})
        (fun _ ↦ Set.sep_subset _ _) (updateFormula_mono V ψ) := rfl

@[simp, grind =] lemma mem_updateFormula_val_self [DecidableEq P] (V : FSValuation F P) (p : P)
    (ψ : IntModalFormula P) (w : W) (x : Δ) :
    x ∈ (V.updateFormula p ψ).val w p ↔ x ∈ F.domain w ∧ IntModalFormula.Forces F V w x ψ := by
  simp [updateFormula_def]

@[simp] lemma updateFormula_val_ne [DecidableEq P] (V : FSValuation F P) {p q : P} (hq : q ≠ p)
    (ψ : IntModalFormula P) (w : W) :
    (V.updateFormula p ψ).val w q = V.val w q := by
  simp [updateFormula_def, hq]

end SubstValuations
end FSValuation

namespace IntModalFormula
section SubstitutionForcing
variable {P : Type u} {Q : Type v} {W : Type w} {Δ : Type d} [PartialOrder W]

/-- General substitution forcing congruence: if `V'` agrees with `Forces F V _ _ (σ p)` on
`F.domain v` for all `v ≥ w` and `p ∈ φ.varSet`, then forcing `φ` under `V'` at `(w, x)` with
`x ∈ F.domain w` agrees with forcing `φ.bind σ` under `V`. -/
theorem forces_bind_congr {F : FSFrame W Δ} {V' : FSValuation F P} {V : FSValuation F Q}
    {σ : P → IntModalFormula Q} {w : W} {x : Δ} (hx : x ∈ F.domain w) {φ : IntModalFormula P}
    (hσ : ∀ ⦃v : W⦄, w ≤ v → ∀ ⦃y : Δ⦄, y ∈ F.domain v → ∀ p ∈ φ.varSet,
      y ∈ V'.val v p ↔ Forces F V v y (σ p)) :
    Forces F V' w x φ ↔ Forces F V w x (φ.bind σ) := by
  induction φ generalizing w x with
  | var p => exact hσ le_rfl hx p (Set.mem_singleton p)
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr
      (ih₁ hx fun _ hv _ hy p hp ↦ hσ hv hy p (Set.mem_union_left _ hp))
      (ih₂ hx fun _ hv _ hy p hp ↦ hσ hv hy p (Set.mem_union_right _ hp))
  | or _ _ ih₁ ih₂ =>
    exact or_congr
      (ih₁ hx fun _ hv _ hy p hp ↦ hσ hv hy p (Set.mem_union_left _ hp))
      (ih₂ hx fun _ hv _ hy p hp ↦ hσ hv hy p (Set.mem_union_right _ hp))
  | imp _ _ ih₁ ih₂ =>
    refine forall_congr' fun v ↦ imp_congr_right fun hwv ↦ ?_
    have hvx : x ∈ F.domain v := F.domain_mono hwv hx
    exact imp_congr
      (ih₁ hvx fun _ hvu _ hy p hp ↦ hσ (hwv.trans hvu) hy p (Set.mem_union_left _ hp))
      (ih₂ hvx fun _ hvu _ hy p hp ↦ hσ (hwv.trans hvu) hy p (Set.mem_union_right _ hp))
  | dia _ ih =>
    refine exists_congr fun y ↦ and_congr_right fun hrel ↦ ?_
    exact ih (F.rel_subset_right hrel) hσ
  | box _ ih =>
    refine forall_congr' fun v ↦ imp_congr_right fun hwv ↦ forall_congr' fun y ↦
      imp_congr_right fun hrel ↦ ?_
    exact ih (F.rel_subset_right hrel) fun _ hvu _ hz p hp ↦ hσ (hwv.trans hvu) hz p hp

/-- Substitution pullback truth equivalence on `F.domain w`: for every `x ∈ F.domain w`,
`Forces F (V.ofBind σ) w x φ ↔ Forces F V w x (φ.bind σ)`. -/
theorem forces_ofBind_iff (F : FSFrame W Δ) (V : FSValuation F Q) (σ : P → IntModalFormula Q)
    (w : W) (φ : IntModalFormula P) :
    ∀ x ∈ F.domain w, Forces F (V.ofBind σ) w x φ ↔ Forces F V w x (φ.bind σ) :=
  fun _ hx ↦ forces_bind_congr hx fun _ _ _ hy _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩

/-- Pointwise substitution forcing equivalence: for `x ∈ F.domain w`, forcing `φ.bind σ` under `V`
coincides with forcing `φ` under `V.ofBind σ`. -/
theorem forces_bind {F : FSFrame W Δ} (V : FSValuation F Q) (σ : P → IntModalFormula Q)
    {w : W} {x : Δ} (hx : x ∈ F.domain w) (φ : IntModalFormula P) :
    Forces F V w x (φ.bind σ) ↔ Forces F (V.ofBind σ) w x φ :=
  (forces_ofBind_iff F V σ w φ x hx).symm

/-- Single-variable substitution forcing equivalence: for `x ∈ F.domain w`, forcing `φ.subst ψ p`
under `V` coincides with forcing `φ` under `V.updateFormula p ψ`. -/
theorem forces_subst [DecidableEq P] {F : FSFrame W Δ} (V : FSValuation F P) {w : W} {x : Δ}
    (hx : x ∈ F.domain w) (φ ψ : IntModalFormula P) (p : P) :
    Forces F V w x (φ.subst ψ p) ↔ Forces F (V.updateFormula p ψ) w x φ := by
  rw [subst_def]
  refine (forces_bind_congr hx fun v _ y hy q _ ↦ ?_).symm
  by_cases hqp : q = p
  · subst hqp; simp [hy]
  · simp [hqp]

end SubstitutionForcing
end IntModalFormula

/-! ### Relational Composition Powers and Iterated Modalities -/

section RelPow
variable {Δ : Type d} {W : Type w} [PartialOrder W]

/-- `n`-fold relational composition power `S^n` of a binary relation `S : Δ → Δ → Prop`. -/
@[expose] def relPow (S : Δ → Δ → Prop) : ℕ → Δ → Δ → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : Δ, S x z ∧ relPow S n z y

lemma relPow_def (S : Δ → Δ → Prop) (n : ℕ) (x y : Δ) :
    relPow S n x y = match n with
      | 0 => x = y
      | k + 1 => ∃ z : Δ, S x z ∧ relPow S k z y := by
  cases n <;> rfl

@[simp, grind =] lemma relPow_zero (S : Δ → Δ → Prop) (x y : Δ) :
    relPow S 0 x y ↔ x = y := Iff.rfl

@[simp, grind =] lemma relPow_succ (S : Δ → Δ → Prop) (n : ℕ) (x y : Δ) :
    relPow S (n + 1) x y ↔ ∃ z : Δ, S x z ∧ relPow S n z y := Iff.rfl

/-- Single-step characterization of relational power: `relPow S 1 x y ↔ S x y`. -/
lemma relPow_one (S : Δ → Δ → Prop) (x y : Δ) :
    relPow S 1 x y ↔ S x y :=
  ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨y, h, rfl⟩⟩

/-- Relational powers are monotone with respect to relation inclusion `S₁ ≤ S₂`. -/
theorem relPow_mono {S₁ S₂ : Δ → Δ → Prop} (h : S₁ ≤ S₂) {n : ℕ} {x y : Δ}
    (hr : relPow S₁ n x y) : relPow S₂ n x y := by
  induction n generalizing x with
  | zero => exact hr
  | succ n ih =>
    rcases hr with ⟨z, hxz, hzy⟩
    exact ⟨z, h x z hxz, ih hzy⟩

/-- Relational composition law `S^(m + n) = S^m ; S^n`. -/
theorem relPow_add (S : Δ → Δ → Prop) (m n : ℕ) (x y : Δ) :
    relPow S (m + n) x y ↔ ∃ z : Δ, relPow S m x z ∧ relPow S n z y := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_add, relPow_succ, ih]
    exact ⟨fun ⟨u, hxu, z, huz, hzy⟩ ↦ ⟨z, ⟨u, hxu, huz⟩, hzy⟩,
      fun ⟨z, ⟨u, hxu, huz⟩, hzy⟩ ↦ ⟨u, hxu, z, huz, hzy⟩⟩

/-- Relational powers of `F.rel` are monotone along the world poset `w ≤ v`. -/
theorem FSFrame.relPow_mono (F : FSFrame W Δ) {w v : W} (hwv : w ≤ v) {n : ℕ} {x y : Δ}
    (hr : relPow (F.rel w) n x y) : relPow (F.rel v) n x y :=
  PaperLib.IntuitionisticModal.relPow_mono (fun _ _ hrel ↦ F.rel_mono hwv hrel) hr

/-- If `x ∈ F.domain w` and `relPow (F.rel w) n x y`, then `y ∈ F.domain w`. -/
theorem FSFrame.relPow_mem_domain_right (F : FSFrame W Δ) {w : W} {n : ℕ} {x y : Δ}
    (hx : x ∈ F.domain w) (hr : relPow (F.rel w) n x y) : y ∈ F.domain w := by
  induction n generalizing x with
  | zero => exact hr ▸ hx
  | succ n ih =>
    rcases hr with ⟨z, hxz, hzy⟩
    exact ih (F.rel_subset_right hxz) hzy

end RelPow

namespace IntModalFormula
section IteratedForcing
variable {P : Type u} {W : Type w} {Δ : Type d} [PartialOrder W]

/-- Iterated possibility forcing: `(w, x) ⊩ ◇^n φ` iff there exists `y` reachable from `x` in
`n` steps along `F.rel w` forcing `φ` at `w`. -/
@[grind =] theorem forces_diaIter_iff {F : FSFrame W Δ} (V : FSValuation F P)
    (w : W) (x : Δ) (n : ℕ) (φ : IntModalFormula P) :
    Forces F V w x (diaIter n φ) ↔ ∃ y : Δ, relPow (F.rel w) n x y ∧ Forces F V w y φ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [diaIter_succ, forces_dia, relPow_succ, ih]
    exact ⟨fun ⟨z, hxz, y, hzy, hy⟩ ↦ ⟨y, ⟨z, hxz, hzy⟩, hy⟩,
      fun ⟨y, ⟨z, hxz, hzy⟩, hy⟩ ↦ ⟨z, hxz, y, hzy, hy⟩⟩

/-- Iterated necessity forcing: `(w, x) ⊩ □^n φ` iff for every `v ≥ w` and every `y` reachable
from `x` in `n` steps along `F.rel v`, `(v, y) ⊩ φ`. -/
@[grind =] theorem forces_boxIter_iff {F : FSFrame W Δ} (V : FSValuation F P)
    (w : W) (x : Δ) (n : ℕ) (φ : IntModalFormula P) :
    Forces F V w x (boxIter n φ) ↔
      ∀ ⦃v : W⦄, w ≤ v → ∀ ⦃y : Δ⦄, relPow (F.rel v) n x y → Forces F V v y φ := by
  induction n generalizing w x with
  | zero => exact ⟨fun h v hwv y heq ↦ heq ▸ h.mono hwv, fun h ↦ h le_rfl rfl⟩
  | succ n ih =>
    simp only [boxIter_succ, forces_box, ih]
    exact ⟨fun h v hwv y ⟨z, hxz, hzy⟩ ↦ h hwv hxz le_rfl hzy,
      fun h v hwv z hxz u hvu y hzy ↦ h (hwv.trans hvu) ⟨z, F.rel_mono hvu hxz, hzy⟩⟩

/-- Bounded possibility forcing: `(w, x) ⊩ ◇^{≤ m} φ` iff some `y` is reachable from `x` in at
most `m` steps along `F.rel w` and forces `φ` at `w`. -/
@[grind =] theorem forces_diaLe_iff {F : FSFrame W Δ} (V : FSValuation F P)
    (w : W) (x : Δ) (m : ℕ) (φ : IntModalFormula P) :
    Forces F V w x (diaLe m φ) ↔
      ∃ k ≤ m, ∃ y : Δ, relPow (F.rel w) k x y ∧ Forces F V w y φ := by
  rw [diaLe_def, forces_disjList]
  simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨_, ⟨k, hk, heq⟩, h⟩ ↦ ⟨k, hk, (forces_diaIter_iff V w x k φ).mp (heq ▸ h)⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨diaIter k φ, ⟨k, hk, rfl⟩, (forces_diaIter_iff V w x k φ).mpr h⟩⟩

/-- Bounded necessity forcing: `(w, x) ⊩ □^{≤ m} φ` iff for every `k ≤ m`, every `v ≥ w`, and
every `y` reachable from `x` in `k` steps along `F.rel v`, `(v, y) ⊩ φ`. -/
@[grind =] theorem forces_boxLe_iff {F : FSFrame W Δ} (V : FSValuation F P)
    (w : W) (x : Δ) (m : ℕ) (φ : IntModalFormula P) :
    Forces F V w x (boxLe m φ) ↔
      ∀ k ≤ m, ∀ ⦃v : W⦄, w ≤ v → ∀ ⦃y : Δ⦄, relPow (F.rel v) k x y → Forces F V v y φ := by
  rw [boxLe_def, forces_conjList]
  simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h k hk ↦ (forces_boxIter_iff V w x k φ).mp (h (boxIter k φ) ⟨k, hk, rfl⟩),
    fun h _ ⟨k, hk, heq⟩ ↦ heq ▸ (forces_boxIter_iff V w x k φ).mpr (h k hk)⟩

end IteratedForcing
end IntModalFormula

/-! ### Model Validity, Frame Validity, FS and MIPC Logics, and Separation -/

namespace IntModalFormula
section ModelValidity
variable {P : Type u} {Q : Type v} {W : Type w} {Δ : Type d} [PartialOrder W]

/-- Model validity `(F, V) ⊨ φ`: `φ` is forced at every world `w : W` and every domain element
`x ∈ F.domain w`. -/
@[expose] def ValidInModel (F : FSFrame W Δ) (V : FSValuation F P)
    (φ : IntModalFormula P) : Prop :=
  ∀ (w : W) (x : Δ), x ∈ F.domain w → Forces F V w x φ

lemma validInModel_def (F : FSFrame W Δ) (V : FSValuation F P) (φ : IntModalFormula P) :
    ValidInModel F V φ = ∀ (w : W) (x : Δ), x ∈ F.domain w → Forces F V w x φ := rfl

@[grind =] theorem validInModel_iff {F : FSFrame W Δ} {V : FSValuation F P}
    {φ : IntModalFormula P} :
    ValidInModel F V φ ↔ ∀ (w : W) (x : Δ), x ∈ F.domain w → Forces F V w x φ := Iff.rfl

/-- `IntModalFormula.top` is valid in every Fischer Servi model. -/
theorem ValidInModel.top (F : FSFrame W Δ) (V : FSValuation F P) :
    ValidInModel F V (top : IntModalFormula P) := fun w x _ ↦ forces_top' F V w x

/-- Modus ponens preserves model validity. -/
theorem ValidInModel.mp {F : FSFrame W Δ} {V : FSValuation F P} {φ ψ : IntModalFormula P}
    (himp : ValidInModel F V (φ.imp ψ)) (hφ : ValidInModel F V φ) : ValidInModel F V ψ :=
  fun w x hx ↦ himp w x hx le_rfl (hφ w x hx)

/-- Necessitation preserves model validity. -/
theorem ValidInModel.box {F : FSFrame W Δ} {V : FSValuation F P} {φ : IntModalFormula P}
    (hφ : ValidInModel F V φ) : ValidInModel F V φ.box :=
  fun _ _ _ v _ y hy ↦ hφ v y (F.rel_subset_right hy)

/-- Model validity is preserved under renaming via `FSValuation.comp`. -/
theorem ValidInModel.map {F : FSFrame W Δ} {V : FSValuation F Q} {f : P → Q}
    {φ : IntModalFormula P} (h : ValidInModel F (V.comp f) φ) : ValidInModel F V (φ.map f) :=
  fun w x hx ↦ (forces_map F f V w x φ).mpr (h w x hx)

/-- Model validity is preserved under simultaneous substitution via `FSValuation.ofBind`. -/
theorem ValidInModel.bind {F : FSFrame W Δ} {V : FSValuation F Q} {σ : P → IntModalFormula Q}
    {φ : IntModalFormula P} (h : ValidInModel F (V.ofBind σ) φ) : ValidInModel F V (φ.bind σ) :=
  fun w x hx ↦ (forces_bind V σ hx φ).mpr (h w x hx)

/-- Model validity is preserved under single-variable substitution via
`FSValuation.updateFormula`. -/
theorem ValidInModel.subst [DecidableEq P] {F : FSFrame W Δ} {V : FSValuation F P}
    {φ ψ : IntModalFormula P} {p : P} (h : ValidInModel F (V.updateFormula p ψ) φ) :
    ValidInModel F V (φ.subst ψ p) :=
  fun w x hx ↦ (forces_subst V hx φ ψ p).mpr (h w x hx)

end ModelValidity
end IntModalFormula

namespace FSFrame
section FrameValidity
variable {P : Type u} {Q : Type v} {W : Type w} {Δ : Type d} [PartialOrder W]

/-- Frame validity `F ⊨ φ`: `φ` is valid in `(F, V)` for every persistent valuation
`V : FSValuation F P`. -/
@[expose] def Valid (F : FSFrame W Δ) (φ : IntModalFormula P) : Prop :=
  ∀ V : FSValuation F P, IntModalFormula.ValidInModel F V φ

lemma valid_def (F : FSFrame W Δ) (φ : IntModalFormula P) :
    F.Valid φ = ∀ V : FSValuation F P, IntModalFormula.ValidInModel F V φ := rfl

@[grind =] theorem valid_iff {F : FSFrame W Δ} {φ : IntModalFormula P} :
    F.Valid φ ↔ ∀ V : FSValuation F P, IntModalFormula.ValidInModel F V φ := Iff.rfl

/-- `IntModalFormula.top` is valid on every Fischer Servi frame. -/
theorem Valid.top (F : FSFrame W Δ) : F.Valid (IntModalFormula.top : IntModalFormula P) :=
  fun V ↦ IntModalFormula.ValidInModel.top F V

/-- Modus ponens preserves frame validity. -/
theorem Valid.mp {F : FSFrame W Δ} {φ ψ : IntModalFormula P}
    (himp : F.Valid (φ.imp ψ)) (hφ : F.Valid φ) : F.Valid ψ :=
  fun V ↦ (himp V).mp (hφ V)

/-- Necessitation preserves frame validity. -/
theorem Valid.box {F : FSFrame W Δ} {φ : IntModalFormula P} (hφ : F.Valid φ) : F.Valid φ.box :=
  fun V ↦ (hφ V).box

/-- Frame validity is closed under variable renaming `IntModalFormula.map`. -/
theorem Valid.map {F : FSFrame W Δ} {φ : IntModalFormula P} (hφ : F.Valid φ) (f : P → Q) :
    F.Valid (φ.map f) :=
  fun V ↦ (hφ (V.comp f)).map

/-- Frame validity is closed under simultaneous substitution `IntModalFormula.bind`. -/
theorem Valid.bind {F : FSFrame W Δ} {φ : IntModalFormula P} (hφ : F.Valid φ)
    (σ : P → IntModalFormula Q) : F.Valid (φ.bind σ) :=
  fun V ↦ (hφ (V.ofBind σ)).bind

/-- Frame validity is closed under single-variable substitution `IntModalFormula.subst`. -/
theorem Valid.subst [DecidableEq P] {F : FSFrame W Δ} {φ : IntModalFormula P} (hφ : F.Valid φ)
    (ψ : IntModalFormula P) (p : P) : F.Valid (φ.subst ψ p) :=
  fun V ↦ (hφ (V.updateFormula p ψ)).subst

/-- Normal `□`-distribution axiom `□(φ → ψ) → (□φ → □ψ)` is valid on every Fischer Servi
frame. -/
theorem Valid.k_box (F : FSFrame W Δ) (φ ψ : IntModalFormula P) :
    F.Valid ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) := by
  intro V w x _ v _ hv u hvu hu s hus y hrel
  exact hv (hvu.trans hus) hrel le_rfl (hu hus hrel)

/-- Normal `◇`-monotonicity axiom `□(φ → ψ) → (◇φ → ◇ψ)` is valid on every Fischer Servi
frame. -/
theorem Valid.k_dia (F : FSFrame W Δ) (φ ψ : IntModalFormula P) :
    F.Valid ((φ.imp ψ).box.imp (φ.dia.imp ψ.dia)) := by
  intro V w x _ v _ hv u hvu ⟨y, hrel, hy⟩
  exact ⟨y, hrel, hv hvu hrel le_rfl hy⟩

/-- First Fischer Servi interaction axiom `◇(φ → ψ) → (□φ → ◇ψ)` is valid on every Fischer
Servi frame. -/
theorem Valid.fs_dia_imp (F : FSFrame W Δ) (φ ψ : IntModalFormula P) :
    F.Valid ((φ.imp ψ).dia.imp (φ.box.imp ψ.dia)) := by
  intro V w x _ v _ ⟨y, hrel, hy⟩ u hvu hu
  exact ⟨y, F.rel_mono hvu hrel, hy hvu (hu le_rfl (F.rel_mono hvu hrel))⟩

/-- Second Fischer Servi interaction axiom `(◇φ → □ψ) → □(φ → ψ)` is valid on every Fischer
Servi frame. -/
theorem Valid.fs_imp_box (F : FSFrame W Δ) (φ ψ : IntModalFormula P) :
    F.Valid ((φ.dia.imp ψ.box).imp (φ.imp ψ).box) := by
  intro V w x _ v _ hv u hvu y hrel s hus hs
  have hrel_s : F.rel s x y := F.rel_mono hus hrel
  exact hv (hvu.trans hus) ⟨y, hrel_s, hs⟩ le_rfl hrel_s

/-- Every `MIPC` frame validates `◇⊤`. -/
theorem IsMIPC.valid_dia_top {F : FSFrame W Δ} (h : F.IsMIPC) :
    F.Valid (IntModalFormula.top : IntModalFormula P).dia := by
  intro V w x hx
  obtain ⟨y, hy⟩ := F.domain_nonempty w
  exact ⟨y, h hx hy, IntModalFormula.forces_top' F V w y⟩

/-- Every `MIPC` frame validates the modal `T` axiom `□φ → φ`. -/
theorem IsMIPC.valid_t_box {F : FSFrame W Δ} (h : F.IsMIPC) (φ : IntModalFormula P) :
    F.Valid (φ.box.imp φ) := by
  intro V w x hx v hwv hv
  exact hv le_rfl (h (F.domain_mono hwv hx) (F.domain_mono hwv hx))

/-- Every `MIPC` frame validates the modal dual `T` axiom `φ → ◇φ`. -/
theorem IsMIPC.valid_t_dia {F : FSFrame W Δ} (h : F.IsMIPC) (φ : IntModalFormula P) :
    F.Valid (φ.imp φ.dia) := by
  intro V w x hx v hwv hv
  exact ⟨x, h (F.domain_mono hwv hx) (F.domain_mono hwv hx), hv⟩

/-- Every `MIPC` frame validates the modal `5` axiom `◇φ → □◇φ`. -/
theorem IsMIPC.valid_five_dia {F : FSFrame W Δ} (h : F.IsMIPC) (φ : IntModalFormula P) :
    F.Valid (φ.dia.imp φ.dia.box) := by
  intro V w x _ v _ ⟨y, hrel, hy⟩ u hvu z hrel'
  exact ⟨y, h (F.rel_subset_right hrel') (F.domain_mono hvu (F.rel_subset_right hrel)),
    hy.mono hvu⟩

/-- Every `MIPC` frame validates the dual `5` axiom `◇□φ → □φ`. -/
theorem IsMIPC.valid_five_box {F : FSFrame W Δ} (h : F.IsMIPC) (φ : IntModalFormula P) :
    F.Valid (φ.box.dia.imp φ.box) := by
  intro V w x _ v _ ⟨y, hrel, hy⟩ u hvu z hrel'
  exact hy hvu (h (F.domain_mono hvu (F.rel_subset_right hrel)) (F.rel_subset_right hrel'))

end FrameValidity
end FSFrame

section Logics
variable {P : Type u} {Q : Type v}

/-- The intuitionistic modal logic `fsLogic P` of all formulas valid on every Fischer Servi frame
`FSFrame W Δ` with `W, Δ : Type`. -/
@[expose] def fsLogic (P : Type u) : Set (IntModalFormula P) :=
  {φ : IntModalFormula P |
    ∀ (W Δ : Type) [PartialOrder W] (F : FSFrame W Δ), F.Valid φ}

lemma fsLogic_def (P : Type u) :
    fsLogic P = {φ : IntModalFormula P |
      ∀ (W Δ : Type) [PartialOrder W] (F : FSFrame W Δ), F.Valid φ} := rfl

@[grind =] theorem mem_fsLogic_iff {φ : IntModalFormula P} :
    φ ∈ fsLogic P ↔ ∀ (W Δ : Type) [PartialOrder W] (F : FSFrame W Δ), F.Valid φ := Iff.rfl

/-- The intuitionistic modal logic `mipcLogic P` of all formulas valid on every `MIPC` Fischer
Servi frame `FSFrame W Δ` with `W, Δ : Type`. -/
@[expose] def mipcLogic (P : Type u) : Set (IntModalFormula P) :=
  {φ : IntModalFormula P |
    ∀ (W Δ : Type) [PartialOrder W] (F : FSFrame W Δ), F.IsMIPC → F.Valid φ}

lemma mipcLogic_def (P : Type u) :
    mipcLogic P = {φ : IntModalFormula P |
      ∀ (W Δ : Type) [PartialOrder W] (F : FSFrame W Δ), F.IsMIPC → F.Valid φ} := rfl

@[grind =] theorem mem_mipcLogic_iff {φ : IntModalFormula P} :
    φ ∈ mipcLogic P ↔
      ∀ (W Δ : Type) [PartialOrder W] (F : FSFrame W Δ), F.IsMIPC → F.Valid φ := Iff.rfl

/-- Every formula valid on all Fischer Servi frames is valid on all `MIPC` frames. -/
theorem fsLogic_subset_mipcLogic : fsLogic P ⊆ mipcLogic P :=
  fun _ h W Δ _ F _ ↦ h W Δ F

namespace fsLogic

/-- `IntModalFormula.top` belongs to `fsLogic P`. -/
theorem top : (IntModalFormula.top : IntModalFormula P) ∈ fsLogic P :=
  fun _ _ _ F ↦ FSFrame.Valid.top F

/-- `fsLogic P` is closed under modus ponens. -/
theorem mp {φ ψ : IntModalFormula P} (himp : φ.imp ψ ∈ fsLogic P) (hφ : φ ∈ fsLogic P) :
    ψ ∈ fsLogic P :=
  fun W Δ _ F ↦ (himp W Δ F).mp (hφ W Δ F)

/-- `fsLogic P` is closed under necessitation. -/
theorem box {φ : IntModalFormula P} (hφ : φ ∈ fsLogic P) : φ.box ∈ fsLogic P :=
  fun W Δ _ F ↦ (hφ W Δ F).box

/-- `fsLogic` is closed under variable renaming `IntModalFormula.map`. -/
theorem map {φ : IntModalFormula P} (hφ : φ ∈ fsLogic P) (f : P → Q) :
    φ.map f ∈ fsLogic Q :=
  fun W Δ _ F ↦ (hφ W Δ F).map f

/-- `fsLogic` is closed under simultaneous substitution `IntModalFormula.bind`. -/
theorem bind {φ : IntModalFormula P} (hφ : φ ∈ fsLogic P) (σ : P → IntModalFormula Q) :
    φ.bind σ ∈ fsLogic Q :=
  fun W Δ _ F ↦ (hφ W Δ F).bind σ

/-- `fsLogic P` is closed under single-variable substitution `IntModalFormula.subst`. -/
theorem subst [DecidableEq P] {φ : IntModalFormula P} (hφ : φ ∈ fsLogic P)
    (ψ : IntModalFormula P) (p : P) : φ.subst ψ p ∈ fsLogic P :=
  fun W Δ _ F ↦ (hφ W Δ F).subst ψ p

end fsLogic

namespace mipcLogic

/-- `IntModalFormula.top` belongs to `mipcLogic P`. -/
theorem top : (IntModalFormula.top : IntModalFormula P) ∈ mipcLogic P :=
  fun _ _ _ F _ ↦ FSFrame.Valid.top F

/-- `mipcLogic P` is closed under modus ponens. -/
theorem mp {φ ψ : IntModalFormula P} (himp : φ.imp ψ ∈ mipcLogic P) (hφ : φ ∈ mipcLogic P) :
    ψ ∈ mipcLogic P :=
  fun W Δ _ F hMIPC ↦ (himp W Δ F hMIPC).mp (hφ W Δ F hMIPC)

/-- `mipcLogic P` is closed under necessitation. -/
theorem box {φ : IntModalFormula P} (hφ : φ ∈ mipcLogic P) : φ.box ∈ mipcLogic P :=
  fun W Δ _ F hMIPC ↦ (hφ W Δ F hMIPC).box

/-- `mipcLogic` is closed under variable renaming `IntModalFormula.map`. -/
theorem map {φ : IntModalFormula P} (hφ : φ ∈ mipcLogic P) (f : P → Q) :
    φ.map f ∈ mipcLogic Q :=
  fun W Δ _ F hMIPC ↦ (hφ W Δ F hMIPC).map f

/-- `mipcLogic` is closed under simultaneous substitution `IntModalFormula.bind`. -/
theorem bind {φ : IntModalFormula P} (hφ : φ ∈ mipcLogic P) (σ : P → IntModalFormula Q) :
    φ.bind σ ∈ mipcLogic Q :=
  fun W Δ _ F hMIPC ↦ (hφ W Δ F hMIPC).bind σ

/-- `mipcLogic P` is closed under single-variable substitution `IntModalFormula.subst`. -/
theorem subst [DecidableEq P] {φ : IntModalFormula P} (hφ : φ ∈ mipcLogic P)
    (ψ : IntModalFormula P) (p : P) : φ.subst ψ p ∈ mipcLogic P :=
  fun W Δ _ F hMIPC ↦ (hφ W Δ F hMIPC).subst ψ p

end mipcLogic

/-- Ex falso quodlibet `⊥ → φ` belongs to `fsLogic P`. -/
theorem bot_imp_mem_fsLogic (φ : IntModalFormula P) :
    IntModalFormula.bot.imp φ ∈ fsLogic P :=
  fun _ _ _ _ _ _ _ _ _ _ hbot ↦ hbot.elim

/-- Syntactic falsum `IntModalFormula.bot` does not belong to `mipcLogic P` (and hence not to
`fsLogic P`). -/
theorem bot_not_mem_mipcLogic : (IntModalFormula.bot : IntModalFormula P) ∉ mipcLogic P :=
  fun h ↦ h Bool Unit (FSFrame.ofTotalMIPC Bool Unit) (FSFrame.isMIPC_ofTotalMIPC Bool Unit)
    (FSValuation.empty _ P) false () trivial

/-- Intuitionistic counterexample: excluded middle `p ∨ ¬p` fails in `mipcLogic P` for every
`p : P`, witnessed on the two-element chain `Bool`. -/
theorem em_not_mem_mipcLogic (p : P) :
    (IntModalFormula.var p).or (IntModalFormula.var p).neg ∉ mipcLogic P := by
  intro h
  let F := FSFrame.ofTotalMIPC Bool Unit
  let V : FSValuation F P :=
    { val := fun w _ ↦ if w = true then Set.univ else ∅
      subset_domain := fun _ _ ↦ Set.subset_univ _
      mono := fun w v hwv _ ↦ by
        cases w <;> cases v
        · exact Set.Subset.rfl
        · simp
        · exact False.elim ((by decide : ¬ (true ≤ false)) hwv)
        · exact Set.Subset.rfl }
  rcases h Bool Unit F (FSFrame.isMIPC_ofTotalMIPC Bool Unit) V false () trivial with hpos | hneg
  · exact hpos
  · exact (IntModalFormula.forces_neg F V false () (.var p)).mp hneg
      (show false ≤ true by decide) (by simp [V])

/-- `◇⊤` belongs to `mipcLogic P`. -/
theorem dia_top_mem_mipcLogic : (IntModalFormula.top : IntModalFormula P).dia ∈ mipcLogic P :=
  fun _ _ _ _ hMIPC ↦ hMIPC.valid_dia_top

/-- `◇⊤` does not belong to `fsLogic P`, witnessed by a nontrivial Fischer Servi frame with a
dead-end world-individual pair. -/
theorem dia_top_not_mem_fsLogic :
    (IntModalFormula.top : IntModalFormula P).dia ∉ fsLogic P := by
  intro h
  obtain ⟨y, hy, _⟩ := h Bool Bool FSFrame.twoPointDeadEndFrame
    (FSValuation.empty FSFrame.twoPointDeadEndFrame P) false false
    (by simp [FSFrame.twoPointDeadEndFrame])
  exact Bool.false_ne_true hy.1

/-- Strict inclusion `fsLogic P ⊂ mipcLogic P` over every variable carrier `P : Type u`. -/
theorem fsLogic_ssubset_mipcLogic : fsLogic P ⊂ mipcLogic P :=
  ⟨fsLogic_subset_mipcLogic, fun hsub ↦ dia_top_not_mem_fsLogic (hsub dia_top_mem_mipcLogic)⟩

end Logics
end PaperLib.IntuitionisticModal
