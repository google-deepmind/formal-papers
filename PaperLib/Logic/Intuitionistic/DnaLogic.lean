module

public import PaperLib.Logic.Intuitionistic.Intermediate
public import Mathlib.Order.Antichain

import Mathlib.Data.Nat.Pairing

/-!
# $\mathsf{DNA}$-Logics, $\mathsf{DNA}$-Varieties, Subdirect Generation, and Jankov Formulae

Double-negation-on-atoms ($\mathsf{DNA}$) syntax translation (`IntFormula.dnaTrans`), negative
variants (`IntermediateLogic.negVariant`), complete lattice of $\mathsf{DNA}$-logics (`DnaLogic`),
schematic fragment (`DnaLogic.schematicFragment`, `IntermediateLogic.negVariantGI`), algebraic
$\mathsf{DNA}$-semantics (`IsNegativeValuation`, `HeytingDnaValid`, `HeytingClassDnaValid`),
regular-core extensions (`IsRegularCoreExtension`, `HeytingVariety.dnaUp`), bounded sublattice and
complete lattice of $\mathsf{DNA}$-varieties (`DnaVariety`, `dnaVarietyOrderIsoRegGenVariety`),
Birkhoff–Lindenbaum duality (`dnaLogicDnaVarietyDualIso : DnaLogicᵒᵈ ≃o DnaVariety`), RSI/RFSI
generation (`DnaVariety.eq_closure_rsi`, `DnaVariety.eq_closure_rfsi_of_hasDnaFMP`), and canonical
Jankov $\mathsf{DNA}$-formulae (`HeytingAlgebra.jankovDnaFormula`) without proxy structures, with
antichain separation (`HeytingClass.dnaLogic_ne_of_isAntichain`,
`DnaVariety.closure_ne_of_isAntichain`).

## Main declarations

- `IntFormula.finAnd`, `IntFormula.dnaTrans`, `IntFormula.eval_dnaTrans`, `IsDnaLogic`, `DnaLogic`,
  `IntermediateLogic.negVariant`, `ipcDnaLogic`, `cpcDnaLogic`, `DnaLogic.closure`,
  `DnaLogic.schematicFragment`, `IntermediateLogic.negVariantGI`, `isDnaLogic_iff_closure_axioms`.
- `IsNegativeValuation`, `HeytingDnaValid`, `HeytingClassDnaValid`, `HeytAlg.dnaLogic`,
  `HeytingClass.dnaLogic`, `HeytingHom.restrictRegularClosure`, `IsRegularCoreExtension`,
  `HeytingVariety.dnaUp`, `IsDnaVariety`, `DnaVariety`, `DnaVariety.closure`,
  `dnaVarietyOrderIsoRegGenVariety`, `dnaLogicDnaVarietyDualIso`.
- `HasDnaFMP`, `DnaVariety.rsiClass`, `DnaVariety.rfsiClass`, `DnaVariety.eq_closure_rsi`,
  `DnaVariety.eq_closure_rfsi_of_hasDnaFMP`, `HeytingAlgebra.jankovDnaFormula`,
  `not_heytingDnaValid_jankovDnaFormula_iff`, `HeytingClass.dnaLogic_ne_of_isAntichain`.
-/

@[expose] public section

universe u v

/-! ### Finite Conjunctions and the $\mathsf{DNA}$ Translation -/

namespace IntFormula
section FinAnd
variable {P : Type*}
/-- Right-associated finite conjunction $\bigwedge_{i : \mathrm{Fin}\, n} f(i)$ (empty is `top`). -/
def finAnd : ∀ {n : ℕ}, (Fin n → IntFormula P) → IntFormula P
  | 0, _ => .top
  | _ + 1, f => (f 0).and (finAnd fun i ↦ f i.succ)
@[simp] lemma finAnd_zero (f : Fin 0 → IntFormula P) : finAnd f = .top := rfl
@[simp] lemma finAnd_succ {n : ℕ} (f : Fin (n + 1) → IntFormula P) :
    finAnd f = (f 0).and (finAnd fun i ↦ f i.succ) := rfl
@[simp, grind =] theorem eval_finAnd_eq_top_iff {H : Type*} [HeytingAlgebra H] (v : P → H) :
    ∀ {n : ℕ} (f : Fin n → IntFormula P), (finAnd f).eval v = ⊤ ↔ ∀ i : Fin n, (f i).eval v = ⊤
  | 0, _ => by simp
  | _ + 1, f => by simp [eval_finAnd_eq_top_iff v (fun i ↦ f i.succ), Fin.forall_fin_succ]
end FinAnd

section DnaTranslation
variable {P : Type u} {Q : Type v}
/-- The $\mathsf{DNA}$ translation $\varphi[\neg p / p]$ replacing every atom `p` with `¬p`. -/
def dnaTrans (φ : IntFormula P) : IntFormula P := φ.bind fun p ↦ (var p).neg
lemma dnaTrans_def (φ : IntFormula P) : φ.dnaTrans = φ.bind fun p ↦ (var p).neg := rfl
@[simp, grind =] lemma dnaTrans_var (p : P) : (var p).dnaTrans = (var p).neg := rfl
@[simp, grind =] lemma dnaTrans_bot : (bot : IntFormula P).dnaTrans = bot := rfl
@[simp, grind =] lemma dnaTrans_top : (top : IntFormula P).dnaTrans = top := rfl
section Ops
variable (φ ψ : IntFormula P)
@[simp, grind =] lemma dnaTrans_neg : φ.neg.dnaTrans = φ.dnaTrans.neg := rfl
@[simp, grind =] lemma dnaTrans_and : (φ.and ψ).dnaTrans = φ.dnaTrans.and ψ.dnaTrans := rfl
@[simp, grind =] lemma dnaTrans_or : (φ.or ψ).dnaTrans = φ.dnaTrans.or ψ.dnaTrans := rfl
@[simp, grind =] lemma dnaTrans_imp : (φ.imp ψ).dnaTrans = φ.dnaTrans.imp ψ.dnaTrans := rfl
@[simp, grind =] lemma dnaTrans_biimp : (φ.biimp ψ).dnaTrans = φ.dnaTrans.biimp ψ.dnaTrans := rfl
end Ops
@[simp, grind =] theorem dnaTrans_map (f : P → Q) (φ : IntFormula P) :
    (φ.map f).dnaTrans = φ.dnaTrans.map f := by induction φ <;> simp [*]
@[simp, grind =] theorem varSet_dnaTrans (φ : IntFormula P) : φ.dnaTrans.varSet = φ.varSet := by
  induction φ <;> simp [*]
theorem dnaTrans_bind (τ : P → IntFormula Q) (φ : IntFormula P) :
    φ.dnaTrans.bind τ = φ.bind fun p ↦ (τ p).neg := by rw [dnaTrans_def, bind_bind]; rfl
theorem bind_dnaTrans (σ : P → IntFormula Q) (φ : IntFormula P) :
    (φ.bind σ).dnaTrans = φ.bind fun p ↦ (σ p).dnaTrans := by rw [dnaTrans_def, bind_bind]; rfl
@[simp, grind =] theorem eval_dnaTrans {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) : φ.dnaTrans.eval v = φ.eval fun p ↦ (v p)ᶜ := by simp [dnaTrans_def]
theorem eval_dnaTrans_dnaTrans {H : Type*} [HeytingAlgebra H] (v : P → H) (φ : IntFormula P) :
    φ.dnaTrans.dnaTrans.eval v = φ.eval fun p ↦ (v p)ᶜᶜ := by simp [eval_dnaTrans]
theorem eval_dnaTrans_dnaTrans_dnaTrans {H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) : φ.dnaTrans.dnaTrans.dnaTrans.eval v = φ.dnaTrans.eval v := by
  simp [eval_dnaTrans, compl_compl_compl]
end DnaTranslation
end IntFormula

namespace IntProvable
theorem dnaTrans {P : Type u} {φ : IntFormula P} (h : IntProvable (∅ : Set (IntFormula P)) φ) :
    IntProvable ∅ φ.dnaTrans := by
  simpa [IntFormula.dnaTrans_def] using h.bind fun p ↦ (IntFormula.var p).neg
theorem dnaTrans_dnaTrans_dnaTrans_biimp {P : Type u} (φ : IntFormula P) :
    IntProvable (∅ : Set (IntFormula P)) (φ.dnaTrans.dnaTrans.dnaTrans.biimp φ.dnaTrans) :=
  iff_forall_eval_eq_top.mpr fun _ _ v _ ↦
    (IntFormula.eval_biimp_eq_top_iff v _ _).mpr (IntFormula.eval_dnaTrans_dnaTrans_dnaTrans v φ)
theorem dnaTrans_dnaTrans_biimp_of_dneVar {P : Type u} (φ : IntFormula P) :
    IntProvable {ψ : IntFormula P | ∃ p : P, ψ = (IntFormula.var p).neg.neg.imp (.var p)}
      (φ.dnaTrans.dnaTrans.biimp φ) := by
  refine iff_forall_eval_eq_top.mpr fun _ _ v hv ↦ ?_
  rw [IntFormula.eval_biimp_eq_top_iff, IntFormula.eval_dnaTrans_dnaTrans]
  exact IntFormula.eval_congr fun p _ ↦ le_antisymm
    (by simpa [himp_eq_top_iff] using hv _ ⟨p, rfl⟩) le_compl_compl
end IntProvable
private lemma interleave_eval {H : Type*} [HeytingAlgebra H] (w₁ w₂ : ℕ → H)
    (θ₁ θ₂ : IntFormula ℕ) :
    let w : ℕ → H := fun n ↦ if n % 2 = 0 then w₁ (n / 2) else w₂ (n / 2)
    (θ₁.map (· * 2)).eval w = θ₁.eval w₁ ∧ (θ₂.map (· * 2 + 1)).eval w = θ₂.eval w₂ := by
  refine ⟨?_, ?_⟩
  · rw [IntFormula.eval_map]; exact IntFormula.eval_congr fun k _ ↦ by simp
  · rw [IntFormula.eval_map]; exact IntFormula.eval_congr fun k _ ↦ by
      have h2 : (k * 2 + 1) / 2 = k := by omega
      simp [h2]

/-! ### $\mathsf{DNA}$-Logics, Negative Variants, and the Schematic Fragment -/

/-- `s : Set (IntFormula ℕ)` is a $\mathsf{DNA}$-logic if it is the negative variant of some
intermediate logic. -/
def IsDnaLogic (s : Set (IntFormula ℕ)) : Prop :=
  ∃ L : IntermediateLogic, s = {φ : IntFormula ℕ | φ.dnaTrans ∈ L}
lemma isDnaLogic_def (s : Set (IntFormula ℕ)) :
    IsDnaLogic s = ∃ L : IntermediateLogic, s = {φ : IntFormula ℕ | φ.dnaTrans ∈ L} := rfl
lemma isDnaLogic_iff {s : Set (IntFormula ℕ)} :
    IsDnaLogic s ↔ ∃ L : IntermediateLogic, s = {φ : IntFormula ℕ | φ.dnaTrans ∈ L} := Iff.rfl
/-- A bundled $\mathsf{DNA}$-logic over `IntFormula ℕ`: contains `IPC` and atomic `¬¬p → p`, and is
closed under modus ponens and negative substitutions `p ↦ ¬(σ p)`. Proven equivalent to
`IsDnaLogic` via `DnaLogic.negVariant_schematicFragment`. -/
structure DnaLogic where
  /-- Underlying set of theorems of the $\mathsf{DNA}$-logic. -/
  carrier : Set (IntFormula ℕ)
  /-- Contains every intuitionistically provable formula. -/
  intProvable_mem' : ∀ ⦃φ : IntFormula ℕ⦄, IntProvable ∅ φ → φ ∈ carrier
  /-- Contains atomic double-negation elimination `¬¬p → p` for every variable `p`. -/
  dne_var_mem' : ∀ p : ℕ, ((IntFormula.var p).neg.neg.imp (.var p)) ∈ carrier
  /-- Closed under modus ponens. -/
  mp_mem' : ∀ ⦃φ ψ : IntFormula ℕ⦄, φ.imp ψ ∈ carrier → φ ∈ carrier → ψ ∈ carrier
  /-- Closed under negative substitutions `p ↦ ¬(σ p)`. -/
  negSubst_mem' : ∀ ⦃φ : IntFormula ℕ⦄, φ ∈ carrier → ∀ σ : ℕ → IntFormula ℕ,
    φ.bind (fun p ↦ (σ p).neg) ∈ carrier
namespace DnaLogic
instance instSetLike : SetLike DnaLogic (IntFormula ℕ) where
  coe D := D.carrier; coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr
instance instPartialOrder : PartialOrder DnaLogic := .ofSetLike DnaLogic
section BasicAPI
variable {D D₁ D₂ : DnaLogic} {φ ψ : IntFormula ℕ}
@[ext] lemma ext (h : ∀ χ, χ ∈ D₁ ↔ χ ∈ D₂) : D₁ = D₂ := SetLike.ext h
lemma coe_inj : (D₁ : Set (IntFormula ℕ)) = D₂ ↔ D₁ = D₂ := SetLike.coe_set_eq
lemma intProvable_mem (D : DnaLogic) (h : IntProvable ∅ φ) : φ ∈ D := D.intProvable_mem' h
lemma dne_var_mem (D : DnaLogic) (p : ℕ) : ((IntFormula.var p).neg.neg.imp (.var p)) ∈ D :=
  D.dne_var_mem' p
lemma mp_mem (D : DnaLogic) (h₁ : φ.imp ψ ∈ D) (h₂ : φ ∈ D) : ψ ∈ D := D.mp_mem' h₁ h₂
lemma negSubst_mem (D : DnaLogic) (h : φ ∈ D) (σ : ℕ → IntFormula ℕ) :
    φ.bind (fun p ↦ (σ p).neg) ∈ D := D.negSubst_mem' h σ
lemma dnaTrans_mem (D : DnaLogic) (h : φ ∈ D) : φ.dnaTrans ∈ D := D.negSubst_mem h IntFormula.var
@[simp, grind =] theorem intProvable_iff_mem (D : DnaLogic) :
    IntProvable (D : Set (IntFormula ℕ)) φ ↔ φ ∈ D := by
  refine ⟨fun h ↦ ?_, IntProvable.hyp⟩
  induction h with
  | hyp hm => exact hm
  | mp _ _ ih₁ ih₂ => exact D.mp_mem ih₁ ih₂
  | axI1 a b => exact D.intProvable_mem (.axI1 a b)
  | axI2 a b c => exact D.intProvable_mem (.axI2 a b c)
  | axC1 a b => exact D.intProvable_mem (.axC1 a b)
  | axC2 a b => exact D.intProvable_mem (.axC2 a b)
  | axC3 a b => exact D.intProvable_mem (.axC3 a b)
  | axD1 a b => exact D.intProvable_mem (.axD1 a b)
  | axD2 a b => exact D.intProvable_mem (.axD2 a b)
  | axD3 a b c => exact D.intProvable_mem (.axD3 a b c)
  | axEFQ a => exact D.intProvable_mem (.axEFQ a)
theorem dnaTrans_dnaTrans_biimp_mem (D : DnaLogic) (φ : IntFormula ℕ) :
    (φ.dnaTrans.dnaTrans.biimp φ) ∈ D :=
  D.intProvable_iff_mem.mp <| (IntProvable.dnaTrans_dnaTrans_biimp_of_dneVar φ).mono <| by
    rintro _ ⟨p, rfl⟩; exact D.dne_var_mem p
theorem mem_iff_dnaTrans_dnaTrans_mem (D : DnaLogic) : φ ∈ D ↔ φ.dnaTrans.dnaTrans ∈ D :=
  ⟨fun h ↦ D.dnaTrans_mem (D.dnaTrans_mem h), fun h ↦
    D.mp_mem (D.mp_mem (D.intProvable_mem (.axC1 _ _)) (D.dnaTrans_dnaTrans_biimp_mem φ)) h⟩
end BasicAPI
end DnaLogic
/-- Negative variant $L^\neg = \{\varphi \mid \varphi[\neg p / p] \in L\}$ of `L`. -/
def IntermediateLogic.negVariant (L : IntermediateLogic) : DnaLogic where
  carrier := {φ : IntFormula ℕ | φ.dnaTrans ∈ L}
  intProvable_mem' _ h := L.intProvable_mem h.dnaTrans
  dne_var_mem' p := L.intProvable_mem (IntProvable.triple_neg_imp_neg (.var p))
  mp_mem' _ _ h₁ h₂ := L.mp_mem h₁ h₂
  negSubst_mem' φ h σ := by
    change (φ.bind fun p ↦ (σ p).neg).dnaTrans ∈ L; rw [IntFormula.bind_dnaTrans]
    have heq : (φ.bind fun p ↦ (σ p).neg.dnaTrans) = φ.dnaTrans.bind fun p ↦ (σ p).dnaTrans := by
      rw [IntFormula.dnaTrans_bind]; rfl
    rw [heq]; exact L.bind_mem h _
lemma IntermediateLogic.negVariant_def (L : IntermediateLogic) :
    (L.negVariant : Set (IntFormula ℕ)) = {φ : IntFormula ℕ | φ.dnaTrans ∈ L} := rfl
@[simp, grind =] lemma IntermediateLogic.mem_negVariant_iff {L : IntermediateLogic}
    {φ : IntFormula ℕ} : φ ∈ L.negVariant ↔ φ.dnaTrans ∈ L := Iff.rfl
theorem IntermediateLogic.negVariant_mono : Monotone IntermediateLogic.negVariant :=
  fun _ _ hle _ hφ ↦ hle hφ
theorem neg_neg_imp_var_mem_negVariant (L : IntermediateLogic) (p : ℕ) :
    ((IntFormula.var p).neg.neg.imp (.var p)) ∈ L.negVariant := L.negVariant.dne_var_mem p
/-- The smallest $\mathsf{DNA}$-logic $\mathrm{IPC}^\neg$. -/
def ipcDnaLogic : DnaLogic := ipcLogic.negVariant
lemma ipcDnaLogic_def : ipcDnaLogic = ipcLogic.negVariant := rfl
@[simp, grind =] lemma mem_ipcDnaLogic_iff {φ : IntFormula ℕ} :
    φ ∈ ipcDnaLogic ↔ IntProvable ∅ φ.dnaTrans := Iff.rfl
/-- The negative variant of classical logic $\mathrm{CPC}^\neg$. -/
def cpcDnaLogic : DnaLogic := cpcLogic.negVariant
lemma cpcDnaLogic_def : cpcDnaLogic = cpcLogic.negVariant := rfl
@[simp, grind =] lemma mem_cpcDnaLogic_iff {φ : IntFormula ℕ} :
    φ ∈ cpcDnaLogic ↔ ClassicIntProvable ∅ φ.dnaTrans := Iff.rfl
theorem mem_cpcDnaLogic_iff_mem_cpcLogic {φ : IntFormula ℕ} : φ ∈ cpcDnaLogic ↔ φ ∈ cpcLogic := by
  simp only [mem_cpcDnaLogic_iff, mem_cpcLogic_iff, ← heytingValid_bool_iff_classicIntProvable,
    heytingValid_iff, IntFormula.eval_dnaTrans]
  exact ⟨fun h v ↦ by simpa only [compl_compl] using h (fun p ↦ (v p)ᶜ), fun h v ↦ h _⟩
theorem cpcDnaLogic_coe_eq_cpcLogic :
    (cpcDnaLogic : Set (IntFormula ℕ)) = (cpcLogic : Set (IntFormula ℕ)) :=
  Set.ext fun _ ↦ mem_cpcDnaLogic_iff_mem_cpcLogic
namespace DnaLogic
instance instTop : Top DnaLogic :=
  ⟨⟨Set.univ, fun _ _ ↦ trivial, fun _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩
instance instBot : Bot DnaLogic := ⟨ipcDnaLogic⟩
instance instInf : Min DnaLogic :=
  ⟨fun D₁ D₂ ↦ ⟨(D₁ : Set (IntFormula ℕ)) ∩ D₂,
    fun _ h ↦ ⟨D₁.intProvable_mem h, D₂.intProvable_mem h⟩,
    fun p ↦ ⟨D₁.dne_var_mem p, D₂.dne_var_mem p⟩,
    fun _ _ h₁ h₂ ↦ ⟨D₁.mp_mem h₁.1 h₂.1, D₂.mp_mem h₁.2 h₂.2⟩,
    fun _ h σ ↦ ⟨D₁.negSubst_mem h.1 σ, D₂.negSubst_mem h.2 σ⟩⟩⟩
instance instInfSet : InfSet DnaLogic :=
  ⟨fun 𝒮 ↦ ⟨⋂ D ∈ 𝒮, (D : Set (IntFormula ℕ)),
    fun _ h ↦ Set.mem_iInter₂.mpr fun D _ ↦ D.intProvable_mem h,
    fun p ↦ Set.mem_iInter₂.mpr fun D _ ↦ D.dne_var_mem p,
    fun _ _ h₁ h₂ ↦ Set.mem_iInter₂.mpr fun D hD ↦
      D.mp_mem (Set.mem_iInter₂.mp h₁ D hD) (Set.mem_iInter₂.mp h₂ D hD),
    fun _ h σ ↦ Set.mem_iInter₂.mpr fun D hD ↦ D.negSubst_mem (Set.mem_iInter₂.mp h D hD) σ⟩⟩
instance instInhabited : Inhabited DnaLogic := ⟨⊥⟩
section LatticeAPI
variable {D₁ D₂ : DnaLogic} {𝒮 : Set DnaLogic} {φ : IntFormula ℕ}
@[simp, norm_cast] lemma coe_top : ((⊤ : DnaLogic) : Set (IntFormula ℕ)) = Set.univ := rfl
lemma bot_eq_ipcDnaLogic : (⊥ : DnaLogic) = ipcDnaLogic := rfl
@[simp, norm_cast] lemma coe_inf (D₁ D₂ : DnaLogic) :
    ((D₁ ⊓ D₂ : DnaLogic) : Set (IntFormula ℕ)) = (D₁ : Set (IntFormula ℕ)) ∩ D₂ := rfl
@[simp, norm_cast] lemma coe_sInf (𝒮 : Set DnaLogic) :
    ((sInf 𝒮 : DnaLogic) : Set (IntFormula ℕ)) = ⋂ D ∈ 𝒮, (D : Set (IntFormula ℕ)) := rfl
@[simp] lemma mem_top (φ : IntFormula ℕ) : φ ∈ (⊤ : DnaLogic) := trivial
@[simp] lemma mem_bot : φ ∈ (⊥ : DnaLogic) ↔ IntProvable ∅ φ.dnaTrans := Iff.rfl
@[simp] lemma mem_inf : φ ∈ D₁ ⊓ D₂ ↔ φ ∈ D₁ ∧ φ ∈ D₂ := Iff.rfl
@[simp] lemma mem_sInf : φ ∈ sInf 𝒮 ↔ ∀ D ∈ 𝒮, φ ∈ D := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl
end LatticeAPI
instance instCompleteLattice : CompleteLattice DnaLogic where
  bot := ⊥
  bot_le D _ h := D.mem_iff_dnaTrans_dnaTrans_mem.mpr (D.dnaTrans_mem (D.intProvable_mem h))
  top := ⊤; le_top _ _ _ := trivial; inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf DnaLogic fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf
/-- Consistency of a `DnaLogic`: `IntFormula.bot ∉ D`. -/
def IsConsistent (D : DnaLogic) : Prop := IntFormula.bot ∉ D
lemma isConsistent_def (D : DnaLogic) : D.IsConsistent = (IntFormula.bot ∉ D) := rfl
@[simp, grind =] lemma isConsistent_iff {D : DnaLogic} : D.IsConsistent ↔ IntFormula.bot ∉ D :=
  Iff.rfl
theorem eq_top_of_bot_mem {D : DnaLogic} (h : IntFormula.bot ∈ D) : D = ⊤ :=
  ext fun φ ↦ ⟨fun _ ↦ trivial, fun _ ↦ D.mp_mem (D.intProvable_mem (.axEFQ φ)) h⟩
theorem isConsistent_iff_ne_top {D : DnaLogic} : D.IsConsistent ↔ D ≠ ⊤ :=
  ⟨fun h ht ↦ h (ht ▸ mem_top .bot), fun hne hbot ↦ hne (eq_top_of_bot_mem hbot)⟩
theorem isConsistent_ipcDnaLogic : ipcDnaLogic.IsConsistent := IntProvable.not_intProvable_empty_bot
theorem isConsistent_cpcDnaLogic : cpcDnaLogic.IsConsistent :=
  ClassicIntProvable.not_classicIntProvable_empty_bot
/-- The smallest `DnaLogic` containing `S : Set (IntFormula ℕ)`. -/
def closure (S : Set (IntFormula ℕ)) : DnaLogic := sInf {D : DnaLogic | S ⊆ D}
section ClosureAPI
variable {S T : Set (IntFormula ℕ)} {D : DnaLogic} {φ : IntFormula ℕ}
lemma closure_def (S : Set (IntFormula ℕ)) : closure S = sInf {D : DnaLogic | S ⊆ D} := rfl
lemma mem_closure : φ ∈ closure S ↔ ∀ ⦃D : DnaLogic⦄, S ⊆ D → φ ∈ D := mem_sInf
@[simp] lemma subset_closure (S : Set (IntFormula ℕ)) : S ⊆ closure S :=
  fun _ hφ ↦ mem_closure.mpr fun _ hD ↦ hD hφ
lemma mem_closure_of_mem (hφ : φ ∈ S) : φ ∈ closure S := subset_closure S hφ
@[simp] theorem closure_le : closure S ≤ D ↔ S ⊆ D := ⟨(subset_closure S).trans, fun h ↦ sInf_le h⟩
theorem closure_mono (hST : S ⊆ T) : closure S ≤ closure T :=
  closure_le.mpr (hST.trans (subset_closure T))
@[simp] theorem closure_coe (D : DnaLogic) : closure (D : Set (IntFormula ℕ)) = D :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure D)
end ClosureAPI
/-- Galois insertion between `DnaLogic.closure` and coercion to `Set (IntFormula ℕ)`. -/
def gi : GaloisInsertion closure (↑) where
  choice s hs :=
    let heq : (closure s : Set (IntFormula ℕ)) = s := Set.Subset.antisymm hs (subset_closure s)
    ⟨s, heq ▸ (closure s).intProvable_mem', heq ▸ (closure s).dne_var_mem',
      heq ▸ (closure s).mp_mem', heq ▸ (closure s).negSubst_mem'⟩
  gc _ _ := closure_le; le_l_u D := subset_closure (D : Set (IntFormula ℕ))
  choice_eq s hs := SetLike.coe_injective (Set.Subset.antisymm hs (subset_closure s)).symm
/-- The schematic fragment $S(D) := \{\varphi \mid \forall \sigma,\; \varphi.\mathrm{bind}\,\sigma
\in D\}$ of a $\mathsf{DNA}$-logic `D`, forming an `IntermediateLogic`. -/
def schematicFragment (D : DnaLogic) : IntermediateLogic where
  carrier := {φ : IntFormula ℕ | ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ D}
  intProvable_mem' _ h σ := D.intProvable_mem (by simpa using h.bind σ)
  mp_mem' _ _ h₁ h₂ σ := D.mp_mem (h₁ σ) (h₂ σ)
  bind_mem' _ h _ σ := by rw [IntFormula.bind_bind]; exact h _
lemma schematicFragment_def (D : DnaLogic) : (D.schematicFragment : Set (IntFormula ℕ)) =
    {φ : IntFormula ℕ | ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ D} := rfl
lemma mem_schematicFragment_iff {D : DnaLogic} {φ : IntFormula ℕ} :
    φ ∈ D.schematicFragment ↔ ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ D := Iff.rfl
/-- **Schematic fragment theorem**: `(D.schematicFragment).negVariant = D`. -/
@[simp] theorem negVariant_schematicFragment (D : DnaLogic) :
    D.schematicFragment.negVariant = D := by
  ext φ; simp only [IntermediateLogic.mem_negVariant_iff, mem_schematicFragment_iff]
  refine ⟨fun h ↦ D.mem_iff_dnaTrans_dnaTrans_mem.mpr (h fun p ↦ (IntFormula.var p).neg),
    fun h σ ↦ by rw [IntFormula.dnaTrans_bind]; exact D.negSubst_mem h σ⟩
theorem isDnaLogic (D : DnaLogic) : IsDnaLogic (D : Set (IntFormula ℕ)) :=
  ⟨D.schematicFragment, congrArg ((↑) : DnaLogic → Set (IntFormula ℕ))
    D.negVariant_schematicFragment.symm⟩
end DnaLogic
/-- Galois connection between `IntermediateLogic.negVariant` and `DnaLogic.schematicFragment`. -/
theorem IntermediateLogic.negVariant_le_iff_le_schematicFragment {L : IntermediateLogic}
    {D : DnaLogic} : L.negVariant ≤ D ↔ L ≤ D.schematicFragment := by
  refine ⟨fun h φ hφ σ ↦ h ?_, fun h φ hφ ↦ by rw [← D.negVariant_schematicFragment]; exact h hφ⟩
  change (φ.bind σ).dnaTrans ∈ L; rw [IntFormula.bind_dnaTrans]; exact L.bind_mem hφ _
theorem IntermediateLogic.le_schematicFragment_negVariant (L : IntermediateLogic) :
    L ≤ L.negVariant.schematicFragment := negVariant_le_iff_le_schematicFragment.mp le_rfl
/-- Galois insertion between `IntermediateLogic.negVariant` and `DnaLogic.schematicFragment`. -/
def IntermediateLogic.negVariantGI :
    GaloisInsertion IntermediateLogic.negVariant DnaLogic.schematicFragment where
  choice L _ := L.negVariant; gc _ _ := negVariant_le_iff_le_schematicFragment
  le_l_u D := D.negVariant_schematicFragment.ge; choice_eq _ _ := rfl
theorem IntermediateLogic.negVariant_surjective :
    Function.Surjective IntermediateLogic.negVariant := negVariantGI.l_surjective
theorem DnaLogic.schematicFragment_injective : Function.Injective DnaLogic.schematicFragment :=
  IntermediateLogic.negVariantGI.u_injective
@[simp] theorem IntermediateLogic.negVariant_bot : (⊥ : IntermediateLogic).negVariant = ⊥ := rfl
@[simp] theorem IntermediateLogic.negVariant_top : (⊤ : IntermediateLogic).negVariant = ⊤ :=
  DnaLogic.ext fun _ ↦ Iff.rfl
theorem IntermediateLogic.negVariant_inf (L₁ L₂ : IntermediateLogic) :
    (L₁ ⊓ L₂).negVariant = L₁.negVariant ⊓ L₂.negVariant := DnaLogic.ext fun _ ↦ Iff.rfl
theorem IntermediateLogic.negVariant_sInf (𝒮 : Set IntermediateLogic) :
    (sInf 𝒮).negVariant = sInf (negVariant '' 𝒮) := by ext φ; simp
theorem IntermediateLogic.negVariant_sup (L₁ L₂ : IntermediateLogic) :
    (L₁ ⊔ L₂).negVariant = L₁.negVariant ⊔ L₂.negVariant := negVariantGI.gc.l_sup
theorem IntermediateLogic.negVariant_sSup (𝒮 : Set IntermediateLogic) :
    (sSup 𝒮).negVariant = sSup (negVariant '' 𝒮) := by
  rw [sSup_image]; exact negVariantGI.gc.l_sSup
/-- Intrinsic closure characterization of `IsDnaLogic`. -/
theorem isDnaLogic_iff_closure_axioms {s : Set (IntFormula ℕ)} :
    IsDnaLogic s ↔
      (∀ ⦃φ : IntFormula ℕ⦄, IntProvable ∅ φ → φ ∈ s) ∧
      (∀ p : ℕ, ((IntFormula.var p).neg.neg.imp (.var p)) ∈ s) ∧
      (∀ ⦃φ ψ : IntFormula ℕ⦄, φ.imp ψ ∈ s → φ ∈ s → ψ ∈ s) ∧
      (∀ ⦃φ : IntFormula ℕ⦄, φ ∈ s → ∀ σ : ℕ → IntFormula ℕ,
        φ.bind (fun p ↦ (σ p).neg) ∈ s) :=
  ⟨fun ⟨L, hL⟩ ↦ hL ▸ ⟨L.negVariant.intProvable_mem', L.negVariant.dne_var_mem',
      L.negVariant.mp_mem', L.negVariant.negSubst_mem'⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ (⟨s, h1, h2, h3, h4⟩ : DnaLogic).isDnaLogic⟩
theorem DnaLogic.isConsistent_iff_schematicFragment_isConsistent {D : DnaLogic} :
    D.IsConsistent ↔ D.schematicFragment.IsConsistent :=
  ⟨fun h hbot ↦ h (by rw [← D.negVariant_schematicFragment]; exact hbot),
    fun h hbot ↦ h fun σ ↦ by simpa using hbot⟩
/-- A `DnaLogic` is consistent iff `D ≤ cpcDnaLogic`. -/
theorem DnaLogic.isConsistent_iff_le_cpcDnaLogic {D : DnaLogic} :
    D.IsConsistent ↔ D ≤ cpcDnaLogic :=
  ⟨fun hcons ↦ D.negVariant_schematicFragment ▸ IntermediateLogic.negVariant_mono
      (IntermediateLogic.isConsistent_iff_le_cpcLogic.mp
        (isConsistent_iff_schematicFragment_isConsistent.mp hcons)),
    fun hle hbot ↦ isConsistent_cpcDnaLogic (hle hbot)⟩
/-- `cpcDnaLogic` is the unique coatom of `DnaLogic`. -/
theorem isCoatom_cpcDnaLogic : IsCoatom cpcDnaLogic :=
  ⟨DnaLogic.isConsistent_iff_ne_top.mp DnaLogic.isConsistent_cpcDnaLogic, fun _ hlt ↦ by
    by_contra hne
    exact not_le_of_gt hlt (DnaLogic.isConsistent_iff_le_cpcDnaLogic.mp
      (DnaLogic.isConsistent_iff_ne_top.mpr hne))⟩
theorem isDnaLogic_ipcDnaLogic : IsDnaLogic (ipcDnaLogic : Set (IntFormula ℕ)) :=
  ipcDnaLogic.isDnaLogic
theorem not_isDnaLogic_ipcLogic : ¬ IsDnaLogic (ipcLogic : Set (IntFormula ℕ)) := fun h ↦
  IntProvable.not_intProvable_empty_dne (0 : ℕ) ((isDnaLogic_iff_closure_axioms.mp h).2.1 0)

/-! ### Algebraic $\mathsf{DNA}$-Semantics and Regular-Core Extensions -/

section DnaSemantics
/-- A valuation `v : P → H` is negative if it maps every variable to a regular element. -/
def IsNegativeValuation {P H : Type*} [HeytingAlgebra H] (v : P → H) : Prop :=
  ∀ p : P, Heyting.IsRegular (v p)
lemma isNegativeValuation_def {P H : Type*} [HeytingAlgebra H] (v : P → H) :
    IsNegativeValuation v = ∀ p : P, Heyting.IsRegular (v p) := rfl
lemma isNegativeValuation_iff {P H : Type*} [HeytingAlgebra H] {v : P → H} :
    IsNegativeValuation v ↔ ∀ p : P, Heyting.IsRegular (v p) := Iff.rfl
theorem isNegativeValuation_const_zero_fin_three :
    IsNegativeValuation (fun _ : ℕ ↦ (0 : Fin 3)) := fun _ ↦ Heyting.isRegular_bot
theorem not_isNegativeValuation_const_one_fin_three :
    ¬ IsNegativeValuation (fun _ : ℕ ↦ (1 : Fin 3)) := fun h ↦ absurd (h 0) (by decide)
/-- Algebraic $\mathsf{DNA}$-validity of `φ` in `H`: `φ.eval v = ⊤` for all negative `v`. -/
def HeytingDnaValid (H : Type*) [HeytingAlgebra H] {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ v : P → H, IsNegativeValuation v → φ.eval v = ⊤
lemma heytingDnaValid_def (H : Type*) [HeytingAlgebra H] {P : Type*} (φ : IntFormula P) :
    HeytingDnaValid H φ = ∀ v : P → H, IsNegativeValuation v → φ.eval v = ⊤ := rfl
lemma heytingDnaValid_iff {H : Type*} [HeytingAlgebra H] {P : Type*}
    {φ : IntFormula P} : HeytingDnaValid H φ ↔ ∀ v : P → H, IsNegativeValuation v → φ.eval v = ⊤ :=
  Iff.rfl
/-- Fundamental equivalence: `HeytingDnaValid H φ ↔ HeytingValid H φ.dnaTrans`. -/
theorem heytingDnaValid_iff_heytingValid_dnaTrans {H : Type*} [HeytingAlgebra H] {P : Type*}
    (φ : IntFormula P) : HeytingDnaValid H φ ↔ HeytingValid H φ.dnaTrans := by
  refine ⟨fun h v ↦ by rw [IntFormula.eval_dnaTrans]; exact h _ fun p ↦ Heyting.isRegular_compl _,
    fun h v hv ↦ ?_⟩
  have hv' : v = fun p ↦ ((v p)ᶜ)ᶜ := funext fun p ↦ (hv p).eq.symm
  rw [hv', ← IntFormula.eval_dnaTrans]; exact h fun p ↦ (v p)ᶜ
theorem heytingDnaValid_iff_of_booleanAlgebra {B : Type*} [BooleanAlgebra B] {P : Type*}
    (φ : IntFormula P) : HeytingDnaValid B φ ↔ HeytingValid B φ :=
  ⟨fun h v ↦ h v fun p ↦ Heyting.isRegular_of_boolean (v p), fun h v _ ↦ h v⟩
namespace HeytingDnaValid
variable {P Q H A B : Type*} [HeytingAlgebra H] [HeytingAlgebra A] [HeytingAlgebra B]
theorem of_heytingValid {φ : IntFormula P} (h : HeytingValid H φ) : HeytingDnaValid H φ :=
  fun v _ ↦ h v
theorem of_subsingleton [Subsingleton H] (φ : IntFormula P) : HeytingDnaValid H φ :=
  fun _ _ ↦ Subsingleton.elim _ _
theorem of_intProvable {φ : IntFormula P} (h : IntProvable (∅ : Set (IntFormula P)) φ) :
    HeytingDnaValid H φ := of_heytingValid (HeytingValid.of_intProvable h)
theorem dne_var (p : P) : HeytingDnaValid H ((IntFormula.var p).neg.neg.imp (.var p)) :=
  fun v hv ↦ by simp [(hv p).eq]
theorem mp {φ ψ : IntFormula P} (h₁ : HeytingDnaValid H (φ.imp ψ)) (h₂ : HeytingDnaValid H φ) :
    HeytingDnaValid H ψ := fun v hv ↦ by
  have hi := h₁ v hv; rwa [IntFormula.eval_imp, h₂ v hv, top_himp] at hi
theorem negSubst {φ : IntFormula P} (h : HeytingDnaValid H φ) (σ : P → IntFormula Q) :
    HeytingDnaValid H (φ.bind fun p ↦ (σ p).neg) := fun v _ ↦ by
  rw [IntFormula.eval_bind]
  exact h _ fun p ↦ by rw [IntFormula.eval_neg]; exact Heyting.isRegular_compl _
theorem of_injective {f : HeytingHom A B} (hf : Function.Injective f) {φ : IntFormula P}
    (h : HeytingDnaValid B φ) : HeytingDnaValid A φ :=
  (heytingDnaValid_iff_heytingValid_dnaTrans φ).mpr
    (((heytingDnaValid_iff_heytingValid_dnaTrans φ).mp h).of_injective hf)
theorem of_surjective {f : HeytingHom A B} (hf : Function.Surjective f) {φ : IntFormula P}
    (h : HeytingDnaValid A φ) : HeytingDnaValid B φ :=
  (heytingDnaValid_iff_heytingValid_dnaTrans φ).mpr
    (((heytingDnaValid_iff_heytingValid_dnaTrans φ).mp h).of_surjective hf)
end HeytingDnaValid
theorem OrderIso.heytingDnaValid_iff {A B P : Type*} [HeytingAlgebra A] [HeytingAlgebra B]
    (e : A ≃o B) (φ : IntFormula P) : HeytingDnaValid A φ ↔ HeytingDnaValid B φ := by
  simp only [heytingDnaValid_iff_heytingValid_dnaTrans]; exact e.heytingValid_iff φ.dnaTrans
theorem heytingDnaValid_pi_iff {P ι : Type*} {F : ι → Type*} [∀ i, HeytingAlgebra (F i)]
    (φ : IntFormula P) : HeytingDnaValid (∀ i, F i) φ ↔ ∀ i, HeytingDnaValid (F i) φ := by
  simp only [heytingDnaValid_iff_heytingValid_dnaTrans]; exact heytingValid_pi_iff φ.dnaTrans
theorem HeytingHSLe.heytingDnaValid {A B P : Type*} [HeytingAlgebra A] [HeytingAlgebra B]
    (h : HeytingHSLe A B) {φ : IntFormula P} (hv : HeytingDnaValid B φ) : HeytingDnaValid A φ :=
  (heytingDnaValid_iff_heytingValid_dnaTrans φ).mpr
    (h.heytingValid ((heytingDnaValid_iff_heytingValid_dnaTrans φ).mp hv))
/-- Separation witness: `p₀ ∨ ¬p₀` is $\mathsf{DNA}$-valid in `Fin 3` (unlike `HeytingValid`). -/
theorem heytingDnaValid_fin_three_em :
    HeytingDnaValid (Fin 3) ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) := fun v hv ↦ by
  have h0 := hv 0
  match h : v 0 with
  | 0 => simp only [IntFormula.eval_or, IntFormula.eval_neg, IntFormula.eval_var, h]; decide
  | 1 => rw [h] at h0; exact absurd h0 (by decide)
  | 2 => simp only [IntFormula.eval_or, IntFormula.eval_neg, IntFormula.eval_var, h]; decide
/-- Algebraic $\mathsf{DNA}$-validity of `φ` across a class `C : Set HeytAlg.{0}`. -/
def HeytingClassDnaValid (C : Set HeytAlg.{0}) {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ H ∈ C, HeytingDnaValid H φ
lemma heytingClassDnaValid_def (C : Set HeytAlg.{0}) {P : Type*} (φ : IntFormula P) :
    HeytingClassDnaValid C φ = ∀ H ∈ C, HeytingDnaValid H φ := rfl
lemma heytingClassDnaValid_iff {C : Set HeytAlg.{0}} {P : Type*}
    {φ : IntFormula P} : HeytingClassDnaValid C φ ↔ ∀ H ∈ C, HeytingDnaValid H φ := Iff.rfl
theorem HeytingClassDnaValid.mono {C D : Set HeytAlg.{0}} (hCD : C ⊆ D) {P : Type*}
    {φ : IntFormula P} (h : HeytingClassDnaValid D φ) : HeytingClassDnaValid C φ :=
  fun H hH ↦ h H (hCD hH)
theorem heytingClassDnaValid_iff_heytingClassValid_dnaTrans {C : Set HeytAlg.{0}} {P : Type*}
    (φ : IntFormula P) : HeytingClassDnaValid C φ ↔ HeytingClassValid C φ.dnaTrans :=
  forall₂_congr fun _ _ ↦ heytingDnaValid_iff_heytingValid_dnaTrans φ
/-- The $\mathsf{DNA}$-logic `{φ | HeytingDnaValid H φ}` of `H : HeytAlg.{u}`. -/
def HeytAlg.dnaLogic (H : HeytAlg.{u}) : DnaLogic :=
  ⟨{φ : IntFormula ℕ | HeytingDnaValid H φ}, fun _ h ↦ HeytingDnaValid.of_intProvable h,
    fun p ↦ HeytingDnaValid.dne_var p, fun _ _ h₁ h₂ ↦ h₁.mp h₂, fun _ h σ ↦ h.negSubst σ⟩
lemma HeytAlg.dnaLogic_def (H : HeytAlg.{u}) :
    (H.dnaLogic : Set (IntFormula ℕ)) = {φ : IntFormula ℕ | HeytingDnaValid H φ} := rfl
@[simp, grind =] lemma HeytAlg.mem_dnaLogic_iff {H : HeytAlg.{u}} {φ : IntFormula ℕ} :
    φ ∈ H.dnaLogic ↔ HeytingDnaValid H φ := Iff.rfl
theorem HeytAlg.dnaLogic_eq_negVariant (H : HeytAlg.{u}) : H.dnaLogic = H.logic.negVariant :=
  DnaLogic.ext fun φ ↦ heytingDnaValid_iff_heytingValid_dnaTrans φ
@[simp] theorem HeytAlg.dnaLogic_bool : (HeytAlg.of Bool).dnaLogic = cpcDnaLogic := by
  rw [HeytAlg.dnaLogic_eq_negVariant, HeytAlg.logic_bool]; rfl
namespace HeytingClass
/-- The $\mathsf{DNA}$-logic `{φ | HeytingClassDnaValid C φ}` of a class `C : Set HeytAlg.{0}`. -/
def dnaLogic (C : Set HeytAlg.{0}) : DnaLogic :=
  ⟨{φ : IntFormula ℕ | HeytingClassDnaValid C φ},
    fun _ h _ _ ↦ HeytingDnaValid.of_intProvable h, fun p _ _ ↦ HeytingDnaValid.dne_var p,
    fun _ _ h₁ h₂ H hH ↦ (h₁ H hH).mp (h₂ H hH), fun _ h σ H hH ↦ (h H hH).negSubst σ⟩
lemma dnaLogic_def (C : Set HeytAlg.{0}) :
    (dnaLogic C : Set (IntFormula ℕ)) = {φ : IntFormula ℕ | HeytingClassDnaValid C φ} := rfl
@[simp, grind =] lemma mem_dnaLogic_iff {C : Set HeytAlg.{0}} {φ : IntFormula ℕ} :
    φ ∈ dnaLogic C ↔ HeytingClassDnaValid C φ := Iff.rfl
theorem dnaLogic_eq_negVariant (C : Set HeytAlg.{0}) : dnaLogic C = (logic C).negVariant :=
  DnaLogic.ext fun φ ↦ heytingClassDnaValid_iff_heytingClassValid_dnaTrans φ
end HeytingClass
end DnaSemantics

/-! ### Functoriality of `regularClosure` and Regular-Core Extensions -/

section RegularCore
section Restrict
variable {A B : Type*} [HeytingAlgebra A] [HeytingAlgebra B]
/-- Restriction of `f : HeytingHom A B` to `regularClosure A → regularClosure B`. -/
def HeytingHom.restrictRegularClosure (f : HeytingHom A B) :
    HeytingHom (HeytingSubalgebra.regularClosure A) (HeytingSubalgebra.regularClosure B) where
  toFun x := ⟨f x.val, (HeytingSubalgebra.closure_le.mpr fun _ ha ↦
    HeytingSubalgebra.mem_closure_of_mem (ha.map f) :
      HeytingSubalgebra.regularClosure A ≤ (HeytingSubalgebra.regularClosure B).comap f) x.property⟩
  map_sup' a b := Subtype.ext (map_sup f a.val b.val); map_inf' a b :=
      Subtype.ext (map_inf f a.val b.val)
  map_bot' := Subtype.ext (map_bot f); map_himp' a b := Subtype.ext (map_himp f a.val b.val)
@[simp, norm_cast] lemma HeytingHom.coe_restrictRegularClosure (f : HeytingHom A B)
    (x : HeytingSubalgebra.regularClosure A) : (f.restrictRegularClosure x : B) = f x.val := rfl
theorem HeytingHom.restrictRegularClosure_injective {f : HeytingHom A B}
    (hf : Function.Injective f) : Function.Injective f.restrictRegularClosure :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
theorem HeytingHom.restrictRegularClosure_surjective {f : HeytingHom A B}
    (hf : Function.Surjective f) : Function.Surjective f.restrictRegularClosure := fun ⟨b, hb⟩ ↦ by
  have hmap : (HeytingSubalgebra.regularClosure A).map f = HeytingSubalgebra.regularClosure B := by
    rw [HeytingSubalgebra.regularClosure_def, HeytingSubalgebra.map_closure,
      Heyting.image_setOf_isRegular_of_surjective hf, ← HeytingSubalgebra.regularClosure_def]
  obtain ⟨a, ha, rfl⟩ := HeytingSubalgebra.mem_map.mp (hmap.symm ▸ hb); exact ⟨⟨a, ha⟩, rfl⟩
/-- An order isomorphism `A ≃o B` restricts to `regularClosure A ≃o regularClosure B`. -/
def OrderIso.regularClosureIso (e : A ≃o B) :
    HeytingSubalgebra.regularClosure A ≃o HeytingSubalgebra.regularClosure B :=
  ⟨⟨e.toHeytingHom.restrictRegularClosure, e.symm.toHeytingHom.restrictRegularClosure,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩,
   e.map_rel_iff⟩
end Restrict
/-- `H` is a regular-core extension of `K` ($K \preceq H$ with $K_\neg = H_\neg$) via an injective
`HeytingHom e : K → H` mapping regular elements onto regular elements. -/
def IsRegularCoreExtension (K H : Type*) [HeytingAlgebra K] [HeytingAlgebra H] : Prop :=
  ∃ e : HeytingHom K H, Function.Injective e ∧
    e '' {a : K | Heyting.IsRegular a} = {b : H | Heyting.IsRegular b}
lemma isRegularCoreExtension_def (K H : Type*) [HeytingAlgebra K] [HeytingAlgebra H] :
    IsRegularCoreExtension K H = (∃ e : HeytingHom K H, Function.Injective e ∧
      e '' {a : K | Heyting.IsRegular a} = {b : H | Heyting.IsRegular b}) := rfl
lemma isRegularCoreExtension_iff {K H : Type*} [HeytingAlgebra K]
    [HeytingAlgebra H] : IsRegularCoreExtension K H ↔ ∃ e : HeytingHom K H,
      Function.Injective e ∧ e '' {a : K | Heyting.IsRegular a} = {b : H | Heyting.IsRegular b} :=
  Iff.rfl
theorem isRegularCoreExtension_iff_range_superset {K H : Type*} [HeytingAlgebra K]
    [HeytingAlgebra H] : IsRegularCoreExtension K H ↔
      ∃ e : HeytingHom K H, Function.Injective e ∧ {b : H | Heyting.IsRegular b} ⊆ Set.range e := by
  refine ⟨fun ⟨e, he, himg⟩ ↦ ⟨e, he, himg ▸ Set.image_subset_range _ _⟩,
    fun ⟨e, he, hsub⟩ ↦ ⟨e, he, Set.Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha.map e)
      fun b hb ↦ let ⟨a, ha⟩ := hsub hb; ⟨a, he (by
        rw [HeytingHomClass.map_compl_compl, ha]; exact hb.eq), ha⟩⟩⟩
namespace IsRegularCoreExtension
theorem refl (H : Type*) [HeytingAlgebra H] : IsRegularCoreExtension H H :=
  ⟨HeytingHom.id H, Function.injective_id, Set.image_id _⟩
theorem trans {A B C : Type*} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra C]
    (h₁ : IsRegularCoreExtension A B) (h₂ : IsRegularCoreExtension B C) :
    IsRegularCoreExtension A C := by
  rcases h₁ with ⟨e₁, he₁, himg₁⟩; rcases h₂ with ⟨e₂, he₂, himg₂⟩
  exact ⟨e₂.comp e₁, he₂.comp he₁, by change (e₂ ∘ e₁) '' _ = _; rw [Set.image_comp, himg₁, himg₂]⟩
theorem regularClosure (H : Type*) [HeytingAlgebra H] :
    IsRegularCoreExtension (HeytingSubalgebra.regularClosure H) H :=
  isRegularCoreExtension_iff_range_superset.mpr
    ⟨(HeytingSubalgebra.regularClosure H).subtype,
      (HeytingSubalgebra.regularClosure H).subtype_injective,
      fun b hb ↦ ⟨⟨b, HeytingSubalgebra.mem_closure_of_mem hb⟩, rfl⟩⟩
/-- Regular-core extensions preserve and reflect $\mathsf{DNA}$-validity. -/
theorem heytingDnaValid_iff {K H P : Type*} [HeytingAlgebra K] [HeytingAlgebra H]
    (h : IsRegularCoreExtension K H) (φ : IntFormula P) :
    HeytingDnaValid K φ ↔ HeytingDnaValid H φ := by
  rcases h with ⟨e, he, himg⟩
  refine ⟨fun hK v hv ↦ ?_, fun hH ↦ hH.of_injective he⟩
  have hpre : ∀ p : P, ∃ a : K, Heyting.IsRegular a ∧ e a = v p := fun p ↦ by
    have hp : v p ∈ {b : H | Heyting.IsRegular b} := hv p; rw [← himg] at hp; exact hp
  let u : P → K := fun p ↦ Classical.choose (hpre p)
  have hu_eq : e ∘ u = v := funext fun p ↦ (Classical.choose_spec (hpre p)).2
  rw [← hu_eq, ← HeytingHomClass.map_intFormula_eval,
    hK u fun p ↦ (Classical.choose_spec (hpre p)).1, map_top]
theorem dnaLogic_eq {K H : HeytAlg.{u}} (h : IsRegularCoreExtension K H) :
    K.dnaLogic = H.dnaLogic := DnaLogic.ext fun φ ↦ h.heytingDnaValid_iff φ
end IsRegularCoreExtension
/-- $\mathsf{DNA}$-validity in `H` coincides with that in `regularClosure H`. -/
theorem heytingDnaValid_iff_regularClosure {H P : Type*} [HeytingAlgebra H] (φ : IntFormula P) :
    HeytingDnaValid H φ ↔ HeytingDnaValid (HeytingSubalgebra.regularClosure H) φ :=
  ((IsRegularCoreExtension.regularClosure H).heytingDnaValid_iff φ).symm
theorem isRegularCoreExtension_bool_fin_three : IsRegularCoreExtension Bool (Fin 3) :=
  isRegularCoreExtension_iff_range_superset.mpr
    ⟨{ toFun := fun b ↦ if b then 2 else 0, map_sup' := by decide, map_inf' := by decide,
       map_bot' := rfl, map_himp' := by decide }, by decide, fun b hb ↦ by
      fin_cases b; exacts [⟨false, rfl⟩, absurd hb (by decide), ⟨true, rfl⟩]⟩
@[simp] theorem HeytAlg.dnaLogic_fin_three : (HeytAlg.of (Fin 3)).dnaLogic = cpcDnaLogic := by
  have h : IsRegularCoreExtension (HeytAlg.of Bool) (HeytAlg.of (Fin 3)) :=
    isRegularCoreExtension_bool_fin_three
  rw [← h.dnaLogic_eq, HeytAlg.dnaLogic_bool]
/-- Any element of `regularClosure H` equals `θ.eval w` for a formula `θ` and negative `w`. -/
theorem exists_eval_eq_of_mem_regularClosure {H : Type*} [HeytingAlgebra H] {a : H}
    (ha : a ∈ HeytingSubalgebra.regularClosure H) :
    ∃ (θ : IntFormula ℕ) (w : ℕ → H), IsNegativeValuation w ∧ θ.eval w = a := by
  have hstep : ∀ {x y : H} {θ₁ θ₂ : IntFormula ℕ} {w₁ w₂ : ℕ → H},
      IsNegativeValuation w₁ → IsNegativeValuation w₂ → θ₁.eval w₁ = x → θ₂.eval w₂ = y →
      ∃ w : ℕ → H, IsNegativeValuation w ∧
        (θ₁.map (· * 2)).eval w = x ∧ (θ₂.map (· * 2 + 1)).eval w = y :=
    fun {_ _ θ₁ θ₂ w₁ w₂} hw₁ hw₂ hx hy ↦
      ⟨fun n ↦ if n % 2 = 0 then w₁ (n / 2) else w₂ (n / 2),
        fun n ↦ by dsimp only; split_ifs; exacts [hw₁ _, hw₂ _],
        (interleave_eval w₁ w₂ θ₁ θ₂).1.trans hx, (interleave_eval w₁ w₂ θ₁ θ₂).2.trans hy⟩
  refine HeytingSubalgebra.closure_induction
    (p := fun x _ ↦ ∃ (θ : IntFormula ℕ) (w : ℕ → H), IsNegativeValuation w ∧ θ.eval w = x)
    (fun x hx ↦ ⟨.var 0, fun _ ↦ x, fun _ ↦ hx, rfl⟩)
    ⟨.top, fun _ ↦ ⊥, fun _ ↦ Heyting.isRegular_bot, IntFormula.eval_top _⟩
    ⟨.bot, fun _ ↦ ⊥, fun _ ↦ Heyting.isRegular_bot, rfl⟩
    (fun _ _ _ _ ⟨θ₁, _, hw₁, hx⟩ ⟨θ₂, _, hw₂, hy⟩ ↦ let ⟨w, hw, h1, h2⟩ := hstep hw₁ hw₂ hx hy
      ⟨(θ₁.map (· * 2)).or (θ₂.map (· * 2 + 1)), w, hw, by simp [h1, h2]⟩)
    (fun _ _ _ _ ⟨θ₁, _, hw₁, hx⟩ ⟨θ₂, _, hw₂, hy⟩ ↦ let ⟨w, hw, h1, h2⟩ := hstep hw₁ hw₂ hx hy
      ⟨(θ₁.map (· * 2)).and (θ₂.map (· * 2 + 1)), w, hw, by simp [h1, h2]⟩)
    (fun _ _ _ _ ⟨θ₁, _, hw₁, hx⟩ ⟨θ₂, _, hw₂, hy⟩ ↦ let ⟨w, hw, h1, h2⟩ := hstep hw₁ hw₂ hx hy
      ⟨(θ₁.map (· * 2)).imp (θ₂.map (· * 2 + 1)), w, hw, by simp [h1, h2]⟩) ha
/-- Key bridge for regularly generated algebras: `H` $\mathsf{DNA}$-validates `D` iff `H`
ordinarily validates `D.schematicFragment`. -/
theorem Heyting.IsRegularlyGenerated.heytingValid_schematicFragment_iff {H : Type*}
    [HeytingAlgebra H] (hreg : Heyting.IsRegularlyGenerated H) (D : DnaLogic) :
    (∀ ψ ∈ D.schematicFragment, HeytingValid H ψ) ↔ (∀ φ ∈ D, HeytingDnaValid H φ) := by
  refine ⟨fun h φ hφ ↦ (heytingDnaValid_iff_heytingValid_dnaTrans φ).mpr
      (h φ.dnaTrans (by rw [← IntermediateLogic.mem_negVariant_iff,
        D.negVariant_schematicFragment]; exact hφ)), fun h ψ hψ v ↦ ?_⟩
  have hex : ∀ p : ℕ, ∃ (θ : IntFormula ℕ) (w : ℕ → H), IsNegativeValuation w ∧ θ.eval w = v p :=
    fun p ↦ exists_eval_eq_of_mem_regularClosure
      ((Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg) (v p))
  let θ (p : ℕ) := Classical.choose (hex p)
  let w (p : ℕ) := Classical.choose (Classical.choose_spec (hex p))
  let μ (k : ℕ) := w (Nat.unpair k).1 (Nat.unpair k).2
  have hval : (fun p ↦ ((θ p).map fun m ↦ Nat.pair p m).eval μ) = v := funext fun p ↦ by
    rw [IntFormula.eval_map, (funext fun m ↦ by simp [μ] : (μ ∘ fun m ↦ Nat.pair p m) = w p)]
    exact (Classical.choose_spec (Classical.choose_spec (hex p))).2
  rw [← hval, ← IntFormula.eval_bind]
  exact h (ψ.bind fun p ↦ (θ p).map fun m ↦ Nat.pair p m) (hψ _) μ
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hex _))).1 _
end RegularCore

/-! ### $\mathsf{DNA}$-Varieties, Sublattice Structure, and Duality -/

section DnaVarieties
/-- Upward regular-core closure $\mathcal{V}^\uparrow = \{H \mid \exists K \in \mathcal{V},\;
K \preceq H \text{ and } K_\neg = H_\neg\}$ of a Heyting variety `V`. -/
def HeytingVariety.dnaUp (V : HeytingVariety) : Set HeytAlg.{0} :=
  {H : HeytAlg.{0} | ∃ K ∈ V, IsRegularCoreExtension K H}
lemma HeytingVariety.dnaUp_def (V : HeytingVariety) :
    V.dnaUp = {H : HeytAlg.{0} | ∃ K ∈ V, IsRegularCoreExtension K H} := rfl
lemma HeytingVariety.mem_dnaUp_iff {V : HeytingVariety} {H : HeytAlg.{0}} :
    H ∈ V.dnaUp ↔ ∃ K ∈ V, IsRegularCoreExtension K H := Iff.rfl
/-- `H ∈ V.dnaUp` iff `regularClosure H ∈ V`. -/
theorem HeytingVariety.mem_dnaUp_iff_regularClosure {V : HeytingVariety} {H : HeytAlg.{0}} :
    H ∈ V.dnaUp ↔ HeytAlg.of (HeytingSubalgebra.regularClosure H) ∈ V := by
  refine ⟨?_, fun h ↦ ⟨HeytAlg.of (HeytingSubalgebra.regularClosure H), h,
    IsRegularCoreExtension.regularClosure H⟩⟩
  rintro ⟨K, hKV, e, he, himg⟩
  have hsub : HeytingSubalgebra.regularClosure H ≤ e.range :=
    HeytingSubalgebra.closure_le.mpr fun b hb ↦ by
      have hb' : b ∈ e '' {a : K | Heyting.IsRegular a} := by rw [himg]; exact hb
      obtain ⟨a, _, rfl⟩ := hb'; exact HeytingHom.mem_range.mpr ⟨a, rfl⟩
  let inv (x : HeytingSubalgebra.regularClosure H) : K :=
    Classical.choose (HeytingHom.mem_range.mp (hsub x.property))
  have hinv (x) : e (inv x) = x.val :=
      Classical.choose_spec (HeytingHom.mem_range.mp (hsub x.property))
  let g : HeytingHom (HeytingSubalgebra.regularClosure H) K :=
    { toFun := inv
      map_sup' := fun _ _ ↦ he (by rw [map_sup, hinv, hinv, hinv]; rfl)
      map_inf' := fun _ _ ↦ he (by rw [map_inf, hinv, hinv, hinv]; rfl)
      map_bot' := he (by rw [map_bot, hinv]; rfl)
      map_himp' := fun _ _ ↦ he (by rw [map_himp, hinv, hinv, hinv]; rfl) }
  exact V.sub_mem g (fun x y h ↦ Subtype.ext (by rw [← hinv x, ← hinv y]; exact congrArg e h)) hKV
/-- For every Heyting variety `V`, `V.dnaUp` is again a Heyting variety. -/
theorem HeytingVariety.isHeytingVariety_dnaUp (V : HeytingVariety) :
    IsHeytingVariety V.dnaUp := by
  refine ⟨fun A B hA ⟨e⟩ ↦ mem_dnaUp_iff_regularClosure.mpr
      (V.iso_mem (mem_dnaUp_iff_regularClosure.mp hA) e.regularClosureIso),
    fun A B f hf hB ↦ mem_dnaUp_iff_regularClosure.mpr (V.sub_mem f.restrictRegularClosure
      (f.restrictRegularClosure_injective hf) (mem_dnaUp_iff_regularClosure.mp hB)),
    fun A B f hf hA ↦ mem_dnaUp_iff_regularClosure.mpr (V.hom_mem f.restrictRegularClosure
      (f.restrictRegularClosure_surjective hf) (mem_dnaUp_iff_regularClosure.mp hA)),
    fun {ι} F hF ↦ mem_dnaUp_iff_regularClosure.mpr ?_⟩
  have hmem : ∀ x ∈ HeytingSubalgebra.regularClosure (∀ i : ι, F i),
      ∀ i : ι, x i ∈ HeytingSubalgebra.regularClosure (F i) := fun x hx i ↦
    (HeytingSubalgebra.closure_le.mpr fun _ hy ↦
      HeytingSubalgebra.mem_closure_of_mem (hy.map (HeytingHom.eval (fun j ↦ F j) i)) :
        HeytingSubalgebra.regularClosure (∀ j, F j) ≤
          (HeytingSubalgebra.regularClosure (F i)).comap (HeytingHom.eval (fun j ↦ F j) i)) hx
  let g : HeytingHom (HeytingSubalgebra.regularClosure (∀ i : ι, F i))
      (∀ i : ι, HeytingSubalgebra.regularClosure (F i)) :=
    { toFun := fun x i ↦ ⟨x.val i, hmem x.val x.property i⟩, map_sup' := fun _ _ ↦ rfl,
      map_inf' := fun _ _ ↦ rfl, map_bot' := rfl, map_himp' := fun _ _ ↦ rfl }
  exact V.sub_mem g (fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
    (V.pi_mem (fun i ↦ HeytAlg.of (HeytingSubalgebra.regularClosure (F i)))
      fun i ↦ mem_dnaUp_iff_regularClosure.mp (hF i))
/-- A class `V : Set HeytAlg.{0}` is a $\mathsf{DNA}$-variety if it is a Heyting variety closed
under regular-core extensions. -/
def IsDnaVariety (V : Set HeytAlg.{0}) : Prop :=
  IsHeytingVariety V ∧ ∀ ⦃K H : HeytAlg.{0}⦄, K ∈ V → IsRegularCoreExtension K H → H ∈ V
lemma isDnaVariety_def (V : Set HeytAlg.{0}) :
    IsDnaVariety V = (IsHeytingVariety V ∧
      ∀ ⦃K H : HeytAlg.{0}⦄, K ∈ V → IsRegularCoreExtension K H → H ∈ V) := rfl
lemma isDnaVariety_iff {V : Set HeytAlg.{0}} :
    IsDnaVariety V ↔ IsHeytingVariety V ∧
      ∀ ⦃K H : HeytAlg.{0}⦄, K ∈ V → IsRegularCoreExtension K H → H ∈ V := Iff.rfl
theorem isDnaVariety_univ : IsDnaVariety (Set.univ : Set HeytAlg.{0}) :=
  ⟨isHeytingVariety_univ, fun _ _ _ _ ↦ trivial⟩
theorem not_isDnaVariety_cpcLogic_toVariety :
    ¬ IsDnaVariety (cpcLogic.toVariety : Set HeytAlg.{0}) := fun h ↦ by
  have hbool : HeytAlg.of Bool ∈ cpcLogic.toVariety := mem_toVariety_cpcLogic_iff.mpr compl_compl
  have h3 : HeytAlg.of (Fin 3) ∈ cpcLogic.toVariety :=
    h.2 hbool isRegularCoreExtension_bool_fin_three
  exact (by decide : (1 : Fin 3)ᶜᶜ ≠ 1) (mem_toVariety_cpcLogic_iff.mp h3 (1 : Fin 3))
/-- A bundled $\mathsf{DNA}$-variety: a Heyting variety closed under regular-core extensions. -/
structure DnaVariety extends HeytingVariety where
  /-- Closed under regular-core extensions `IsRegularCoreExtension K H`. -/
  dnaUp_mem' : ∀ ⦃K H : HeytAlg.{0}⦄, K ∈ carrier → IsRegularCoreExtension K H → H ∈ carrier
namespace DnaVariety
/-- Construct a `DnaVariety` from a set of Heyting algebras proved to satisfy `IsDnaVariety`. -/
def ofSet (s : Set HeytAlg.{0}) (hs : IsDnaVariety s) : DnaVariety :=
  { toHeytingVariety := HeytingVariety.ofSet s hs.1, dnaUp_mem' := hs.2 }
instance instSetLike : SetLike DnaVariety HeytAlg.{0} where
  coe X := X.carrier
  coe_injective X₁ X₂ h := by cases X₁; cases X₂; congr; exact SetLike.coe_injective h
instance instPartialOrder : PartialOrder DnaVariety := .ofSetLike DnaVariety
section BasicAPI
variable {X X₁ X₂ : DnaVariety} {H K : HeytAlg.{0}} {s : Set HeytAlg.{0}}
@[ext] lemma ext (h : ∀ H, H ∈ X₁ ↔ H ∈ X₂) : X₁ = X₂ := SetLike.ext h
lemma coe_inj : (X₁ : Set HeytAlg.{0}) = X₂ ↔ X₁ = X₂ := SetLike.coe_set_eq
@[simp, norm_cast] lemma coe_ofSet (hs : IsDnaVariety s) : (ofSet s hs : Set HeytAlg.{0}) = s := rfl
@[simp] lemma mem_ofSet (hs : IsDnaVariety s) : H ∈ ofSet s hs ↔ H ∈ s := Iff.rfl
@[simp] lemma mem_toHeytingVariety {X : DnaVariety} : H ∈ X.toHeytingVariety ↔ H ∈ X := Iff.rfl
theorem toHeytingVariety_injective : Function.Injective DnaVariety.toHeytingVariety :=
  fun _ _ h ↦ coe_inj.mp (congrArg ((↑) : HeytingVariety → Set HeytAlg.{0}) h)
lemma isDnaVariety (X : DnaVariety) : IsDnaVariety (X : Set HeytAlg.{0}) :=
  ⟨X.toHeytingVariety.isHeytingVariety, X.dnaUp_mem'⟩
lemma dnaUp_mem (X : DnaVariety) (hK : K ∈ X) (h : IsRegularCoreExtension K H) : H ∈ X :=
  X.dnaUp_mem' hK h
theorem mem_iff_regularClosure_mem (X : DnaVariety) (H : HeytAlg.{0}) :
    H ∈ X ↔ HeytAlg.of (HeytingSubalgebra.regularClosure H) ∈ X :=
  ⟨fun hH ↦ X.toHeytingVariety.subalgebra_mem _ hH,
    fun hR ↦ X.dnaUp_mem hR (IsRegularCoreExtension.regularClosure H)⟩
end BasicAPI
/-- Lift any `HeytingVariety V` to its upward regular-core closure `V.dnaUp` as a `DnaVariety`. -/
def _root_.HeytingVariety.toDnaVariety (V : HeytingVariety) : DnaVariety :=
  ofSet V.dnaUp ⟨V.isHeytingVariety_dnaUp, fun _ _ ⟨M, hMV, hMK⟩ hKH ↦ ⟨M, hMV, hMK.trans hKH⟩⟩
@[simp] lemma _root_.HeytingVariety.mem_toDnaVariety_iff {V : HeytingVariety} {H : HeytAlg.{0}} :
    H ∈ V.toDnaVariety ↔ HeytAlg.of (HeytingSubalgebra.regularClosure H) ∈ V :=
  V.mem_dnaUp_iff_regularClosure
@[simp] theorem toDnaVariety_toHeytingVariety (X : DnaVariety) :
    X.toHeytingVariety.toDnaVariety = X :=
  ext fun H ↦ (X.toHeytingVariety.mem_toDnaVariety_iff).trans (X.mem_iff_regularClosure_mem H).symm
theorem _root_.HeytingVariety.toDnaVariety_mono : Monotone HeytingVariety.toDnaVariety :=
  fun _ _ hle _ hH ↦ HeytingVariety.mem_toDnaVariety_iff.mpr
    (hle (HeytingVariety.mem_toDnaVariety_iff.mp hH))
instance instTop : Top DnaVariety := ⟨ofSet Set.univ isDnaVariety_univ⟩
instance instBot : Bot DnaVariety where
  bot :=
    { toHeytingVariety := ⊥
      dnaUp_mem' := fun K H hK ⟨e, _, himg⟩ ↦ by
        let _ : Subsingleton K := hK
        have hbot : (⊥ : H) ∈ e '' {a : K | Heyting.IsRegular a} := by
          rw [himg]; exact Heyting.isRegular_bot
        have htop : (⊤ : H) ∈ e '' {a : K | Heyting.IsRegular a} := by
          rw [himg]; exact Heyting.isRegular_top
        obtain ⟨a, _, ha⟩ := hbot; obtain ⟨b, _, hb⟩ := htop
        exact subsingleton_of_bot_eq_top
          (ha.symm.trans ((congrArg e (Subsingleton.elim a b)).trans hb)) }
instance instInf : Min DnaVariety where
  min X₁ X₂ :=
    { toHeytingVariety := X₁.toHeytingVariety ⊓ X₂.toHeytingVariety
      dnaUp_mem' := fun _ _ hK h ↦ ⟨X₁.dnaUp_mem hK.1 h, X₂.dnaUp_mem hK.2 h⟩ }
instance instInfSet : InfSet DnaVariety where
  sInf 𝒮 :=
    { toHeytingVariety := sInf (toHeytingVariety '' 𝒮)
      dnaUp_mem' := fun _ _ hK h ↦ by
        change _ ∈ sInf (toHeytingVariety '' 𝒮); rw [HeytingVariety.mem_sInf]
        rintro _ ⟨X, hX, rfl⟩
        exact X.dnaUp_mem (HeytingVariety.mem_sInf.mp hK _ ⟨X, hX, rfl⟩) h }
instance instInhabited : Inhabited DnaVariety := ⟨⊥⟩
/-- The binary join `X₁.toHeytingVariety ⊔ X₂.toHeytingVariety` in `HeytingVariety` of two
$\mathsf{DNA}$-varieties is already closed under regular-core extensions (sublattice property). -/
theorem sup_dnaUp_mem (X₁ X₂ : DnaVariety) {K H : HeytAlg.{0}}
    (hK : K ∈ X₁.toHeytingVariety ⊔ X₂.toHeytingVariety) (hKH : IsRegularCoreExtension K H) :
    H ∈ X₁.toHeytingVariety ⊔ X₂.toHeytingVariety := by
  let V := X₁.toHeytingVariety ⊔ X₂.toHeytingVariety
  have hregH : HeytAlg.of (HeytingSubalgebra.regularClosure H) ∈ V :=
    HeytingVariety.mem_dnaUp_iff_regularClosure.mp ⟨K, hK, hKH⟩
  obtain ⟨ι, Q, _, e, he, hsi⟩ := HeytingAlgebra.exists_subdirectEmbedding H
  have hV : V = (X₁.toHeytingVariety.toLogic ⊓ X₂.toHeytingVariety.toLogic).toVariety :=
    le_antisymm (sup_le (fun _ hA _ hφ ↦ hφ.1 _ hA) (fun _ hA _ hφ ↦ hφ.2 _ hA)) <| by
      rw [← HeytingVariety.toVariety_toLogic V]
      exact IntermediateLogic.toVariety_antitone
        (le_inf (HeytingVariety.toLogic_antitone le_sup_left)
          (HeytingVariety.toLogic_antitone le_sup_right))
  refine V.sub_mem e he.1 (V.pi_mem (fun i ↦ HeytAlg.of (Q i)) fun i ↦ ?_)
  by_contra hnot
  have hnotR1 : HeytAlg.of (HeytingSubalgebra.regularClosure (Q i)) ∉ X₁.toHeytingVariety :=
    fun h ↦ hnot ((le_sup_left : X₁.toHeytingVariety ≤ V)
      ((X₁.mem_iff_regularClosure_mem (HeytAlg.of (Q i))).mpr h))
  have hnotR2 : HeytAlg.of (HeytingSubalgebra.regularClosure (Q i)) ∉ X₂.toHeytingVariety :=
    fun h ↦ hnot ((le_sup_right : X₂.toHeytingVariety ≤ V)
      ((X₂.mem_iff_regularClosure_mem (HeytAlg.of (Q i))).mpr h))
  rw [HeytingVariety.mem_iff_models_toLogic] at hnotR1 hnotR2; push Not at hnotR1 hnotR2
  obtain ⟨φ₁, hφ₁L, hφ₁⟩ := hnotR1; obtain ⟨φ₂, hφ₂L, hφ₂⟩ := hnotR2
  rw [heytingValid_iff] at hφ₁ hφ₂; push Not at hφ₁ hφ₂
  obtain ⟨v₁, hv₁⟩ := hφ₁; obtain ⟨v₂, hv₂⟩ := hφ₂
  have hQiR : HeytAlg.of (HeytingSubalgebra.regularClosure (Q i)) ∈ V :=
    V.hom_mem ((HeytingHom.eval Q i).comp e).restrictRegularClosure
      (HeytingHom.restrictRegularClosure_surjective (he.2 i)) hregH
  obtain ⟨s, hs⟩ := HeytingAlgebra.isSubdirectlyIrreducible_iff.mp (hsi i)
  have hdisj : (φ₁.map (· * 2)).or (φ₂.map (· * 2 + 1)) ∈ V.toLogic := by
    rw [hV, IntermediateLogic.toLogic_toVariety]
    exact ⟨X₁.toHeytingVariety.toLogic.mp_mem
        (X₁.toHeytingVariety.toLogic.intProvable_mem (.axD1 _ _))
        (X₁.toHeytingVariety.toLogic.map_mem hφ₁L _),
      X₂.toHeytingVariety.toLogic.mp_mem
        (X₂.toHeytingVariety.toLogic.intProvable_mem (.axD2 _ _))
        (X₂.toHeytingVariety.toLogic.map_mem hφ₂L _)⟩
  let v : ℕ → HeytingSubalgebra.regularClosure (Q i) :=
    fun n ↦ if n % 2 = 0 then v₁ (n / 2) else v₂ (n / 2)
  have hval := congrArg Subtype.val
    ((HeytingVariety.mem_iff_models_toLogic _ _).mp hQiR _ hdisj v)
  have ⟨h1, h2⟩ := interleave_eval v₁ v₂ φ₁ φ₂
  rw [IntFormula.eval_or, HeytingSubalgebra.val_sup, h1, h2] at hval
  change _ = (⊤ : Q i) at hval
  exact hs.lt_top.ne <| top_unique <| hval ▸ sup_le
    (hs.le_of_lt_top (lt_top_iff_ne_top.mpr fun h ↦ hv₁ (Subtype.ext h)))
    (hs.le_of_lt_top (lt_top_iff_ne_top.mpr fun h ↦ hv₂ (Subtype.ext h)))
instance instSup : Max DnaVariety where
  max X₁ X₂ := { toHeytingVariety := X₁.toHeytingVariety ⊔ X₂.toHeytingVariety
                 dnaUp_mem' := fun _ _ hK h ↦ sup_dnaUp_mem X₁ X₂ hK h }
section LatticeAPI
variable {X₁ X₂ : DnaVariety} {𝒮 : Set DnaVariety} {H : HeytAlg.{0}}
@[simp, norm_cast] lemma coe_top : ((⊤ : DnaVariety) : Set HeytAlg.{0}) = Set.univ := rfl
@[simp, norm_cast] lemma coe_bot :
    ((⊥ : DnaVariety) : Set HeytAlg.{0}) = {A : HeytAlg.{0} | Subsingleton A} := rfl
@[simp, norm_cast] lemma coe_inf (X₁ X₂ : DnaVariety) :
    ((X₁ ⊓ X₂ : DnaVariety) : Set HeytAlg.{0}) = (X₁ : Set HeytAlg.{0}) ∩ X₂ := rfl
@[simp] lemma toHeytingVariety_top : (⊤ : DnaVariety).toHeytingVariety = ⊤ := rfl
@[simp] lemma toHeytingVariety_bot : (⊥ : DnaVariety).toHeytingVariety = ⊥ := rfl
@[simp] lemma toHeytingVariety_inf (X₁ X₂ : DnaVariety) :
    (X₁ ⊓ X₂).toHeytingVariety = X₁.toHeytingVariety ⊓ X₂.toHeytingVariety := rfl
@[simp] lemma toHeytingVariety_sup (X₁ X₂ : DnaVariety) :
    (X₁ ⊔ X₂).toHeytingVariety = X₁.toHeytingVariety ⊔ X₂.toHeytingVariety := rfl
@[simp] lemma mem_top (H : HeytAlg.{0}) : H ∈ (⊤ : DnaVariety) := trivial
@[simp] lemma mem_bot : H ∈ (⊥ : DnaVariety) ↔ Subsingleton H := Iff.rfl
@[simp] lemma mem_inf : H ∈ X₁ ⊓ X₂ ↔ H ∈ X₁ ∧ H ∈ X₂ := Iff.rfl
@[simp] lemma mem_sInf : H ∈ sInf 𝒮 ↔ ∀ X ∈ 𝒮, H ∈ X := by
  change H ∈ sInf (toHeytingVariety '' 𝒮) ↔ _; rw [HeytingVariety.mem_sInf]
  exact ⟨fun h X hX ↦ h X.toHeytingVariety ⟨X, hX, rfl⟩, fun h _ ⟨X, hX, hEq⟩ ↦ hEq ▸ h X hX⟩
end LatticeAPI
instance instCompleteLattice : CompleteLattice DnaVariety where
  bot := ⊥; bot_le X A hA := @HeytingVariety.subsingleton_mem X.toHeytingVariety A hA
  top := ⊤; le_top _ _ _ := trivial; inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right; sup := (· ⊔ ·)
  le_sup_left X₁ X₂ := (le_sup_left : X₁.toHeytingVariety ≤ (X₁ ⊔ X₂).toHeytingVariety)
  le_sup_right X₁ X₂ := (le_sup_right : X₂.toHeytingVariety ≤ (X₁ ⊔ X₂).toHeytingVariety)
  sup_le X₁ X₂ Z h₁ h₂ := (sup_le h₁ h₂ : (X₁ ⊔ X₂).toHeytingVariety ≤ Z.toHeytingVariety)
  __ := completeLatticeOfInf DnaVariety fun _ ↦
    ⟨fun X hX _ h ↦ (mem_sInf.mp h) X hX, fun _ hZ _ h ↦ mem_sInf.mpr fun _ hX ↦ hZ hX h⟩
/-- The smallest `DnaVariety` containing `C : Set HeytAlg.{0}` ($\mathbb{V}^\neg(C)$). -/
def closure (C : Set HeytAlg.{0}) : DnaVariety := sInf {X : DnaVariety | C ⊆ X}
section ClosureAPI
variable {C D : Set HeytAlg.{0}} {X : DnaVariety} {H : HeytAlg.{0}}
lemma closure_def (C : Set HeytAlg.{0}) : closure C = sInf {X : DnaVariety | C ⊆ X} := rfl
lemma mem_closure : H ∈ closure C ↔ ∀ ⦃X : DnaVariety⦄, C ⊆ X → H ∈ X := mem_sInf
@[simp] lemma subset_closure (C : Set HeytAlg.{0}) : C ⊆ closure C :=
  fun _ hH ↦ mem_closure.mpr fun _ hX ↦ hX hH
lemma mem_closure_of_mem (hH : H ∈ C) : H ∈ closure C := subset_closure C hH
@[simp] theorem closure_le : closure C ≤ X ↔ C ⊆ X := ⟨(subset_closure C).trans, fun h ↦ sInf_le h⟩
theorem closure_mono (hCD : C ⊆ D) : closure C ≤ closure D :=
  closure_le.mpr (hCD.trans (subset_closure D))
@[simp] theorem closure_coe (X : DnaVariety) : closure (X : Set HeytAlg.{0}) = X :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure X)
end ClosureAPI
/-- Galois insertion between `DnaVariety.closure` and coercion to `Set HeytAlg.{0}`. -/
def gi : GaloisInsertion closure (↑) where
  choice s hs :=
    let heq : (closure s : Set HeytAlg.{0}) = s := Set.Subset.antisymm hs (subset_closure s)
    ofSet s (heq ▸ (closure s).isDnaVariety)
  gc _ _ := closure_le; le_l_u X := subset_closure (X : Set HeytAlg.{0})
  choice_eq s hs := SetLike.coe_injective (Set.Subset.antisymm hs (subset_closure s)).symm
theorem closure_eq_toDnaVariety_closure (C : Set HeytAlg.{0}) :
    closure C = (HeytingVariety.closure C).toDnaVariety :=
  le_antisymm
    (closure_le.mpr fun _ hH ↦ HeytingVariety.mem_toDnaVariety_iff.mpr
      ((HeytingVariety.closure C).subalgebra_mem _ (HeytingVariety.mem_closure_of_mem hH)))
    fun H hH ↦ (closure C).dnaUp_mem
      ((HeytingVariety.closure_le.mpr (subset_closure C) :
        HeytingVariety.closure C ≤ (closure C).toHeytingVariety)
        (HeytingVariety.mem_toDnaVariety_iff.mp hH))
      (IsRegularCoreExtension.regularClosure H)
end DnaVariety
/-- A `HeytingVariety V` is regularly generated if it is generated by its regular members. -/
def HeytingVariety.IsRegGen (V : HeytingVariety) : Prop :=
  V = HeytingVariety.closure {H : HeytAlg.{0} | H ∈ V ∧ Heyting.IsRegularlyGenerated H}
lemma HeytingVariety.isRegGen_def (V : HeytingVariety) :
    V.IsRegGen =
      (V = HeytingVariety.closure {H : HeytAlg.{0} | H ∈ V ∧ Heyting.IsRegularlyGenerated H}) := rfl
@[simp, grind =] lemma HeytingVariety.isRegGen_iff {V : HeytingVariety} :
    V.IsRegGen ↔
      V = HeytingVariety.closure {H : HeytAlg.{0} | H ∈ V ∧ Heyting.IsRegularlyGenerated H} :=
  Iff.rfl
theorem HeytingVariety.isRegGen_iff_exists_closure {V : HeytingVariety} :
    V.IsRegGen ↔ ∃ C : Set HeytAlg.{0},
      (∀ H ∈ C, Heyting.IsRegularlyGenerated H) ∧ V = HeytingVariety.closure C :=
  ⟨fun h ↦ ⟨_, by rintro _ ⟨_, hreg⟩; exact hreg, h⟩, fun ⟨C, hC, hV⟩ ↦ le_antisymm
    (hV ▸ HeytingVariety.closure_mono fun H hHC ↦
      ⟨hV ▸ HeytingVariety.mem_closure_of_mem hHC, hC H hHC⟩)
    (HeytingVariety.closure_le.mpr (by rintro _ ⟨h, _⟩; exact h))⟩
/-- Order isomorphism between `DnaVariety` and the subposet of regularly generated varieties. -/
def dnaVarietyOrderIsoRegGenVariety : DnaVariety ≃o {V : HeytingVariety // V.IsRegGen} where
  toFun X :=
    ⟨HeytingVariety.closure {H : HeytAlg.{0} | H ∈ X ∧ Heyting.IsRegularlyGenerated H},
      HeytingVariety.isRegGen_iff_exists_closure.mpr
        ⟨{H : HeytAlg.{0} | H ∈ X ∧ Heyting.IsRegularlyGenerated H}, fun _ h ↦ h.2, rfl⟩⟩
  invFun V := V.val.toDnaVariety
  left_inv X := DnaVariety.ext fun H ↦ by
    rw [HeytingVariety.mem_toDnaVariety_iff]
    refine ⟨fun hR ↦ (X.mem_iff_regularClosure_mem H).mpr
      ((HeytingVariety.closure_le.mpr (by rintro _ ⟨h, _⟩; exact h) : _ ≤ X.toHeytingVariety) hR),
      fun hH ↦ HeytingVariety.mem_closure_of_mem
        ⟨(X.mem_iff_regularClosure_mem H).mp hH, Heyting.isRegularlyGenerated_regularClosure H⟩⟩
  right_inv V := Subtype.ext <| by
    have hsub : {H : HeytAlg.{0} | H ∈ V.val.toDnaVariety ∧ Heyting.IsRegularlyGenerated H} =
        {H : HeytAlg.{0} | H ∈ V.val ∧ Heyting.IsRegularlyGenerated H} := Set.ext fun H ↦
      and_congr_left fun hreg ↦ by
        rw [HeytingVariety.mem_toDnaVariety_iff]
        exact ⟨fun hR ↦ V.val.iso_mem hR ⟨⟨Subtype.val, fun a ↦
            ⟨a, (Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg) a⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩, fun hH ↦ V.val.subalgebra_mem _ hH⟩
    dsimp only; rw [hsub]; exact V.property.symm
  map_rel_iff' {X₁ X₂} :=
    ⟨fun h H hH ↦ (X₂.mem_iff_regularClosure_mem H).mpr <|
        (HeytingVariety.closure_le.mpr (by rintro _ ⟨hK, _⟩; exact hK) : _ ≤ X₂.toHeytingVariety) <|
          h (HeytingVariety.mem_closure_of_mem ⟨(X₁.mem_iff_regularClosure_mem H).mp hH,
            Heyting.isRegularlyGenerated_regularClosure H⟩),
      fun h ↦ HeytingVariety.closure_mono (by rintro _ ⟨hK, hr⟩; exact ⟨h hK, hr⟩)⟩
/-- The $\mathsf{DNA}$-variety $Var^\neg(D)$ of Heyting algebras $\mathsf{DNA}$-validating `D`. -/
def DnaLogic.toVariety (D : DnaLogic) : DnaVariety where
  carrier := {H : HeytAlg.{0} | ∀ φ ∈ D, HeytingDnaValid H φ}
  iso_mem' _ _ hA h φ hφ := let ⟨e⟩ := h; (e.heytingDnaValid_iff φ).mp (hA φ hφ)
  sub_mem' _ _ _ hf hB φ hφ := (hB φ hφ).of_injective hf
  hom_mem' _ _ _ hf hA φ hφ := (hA φ hφ).of_surjective hf
  pi_mem' {_} _ hF φ hφ := (heytingDnaValid_pi_iff φ).mpr fun i ↦ hF i φ hφ
  dnaUp_mem' _ _ hK h φ hφ := (h.heytingDnaValid_iff φ).mp (hK φ hφ)
lemma DnaLogic.toVariety_def (D : DnaLogic) :
    (D.toVariety : Set HeytAlg.{0}) = {H : HeytAlg.{0} | ∀ φ ∈ D, HeytingDnaValid H φ} := rfl
@[simp, grind =] lemma DnaLogic.mem_toVariety_iff {D : DnaLogic} {H : HeytAlg.{0}} :
    H ∈ D.toVariety ↔ ∀ φ ∈ D, HeytingDnaValid H φ := Iff.rfl
theorem DnaLogic.toVariety_antitone : Antitone DnaLogic.toVariety :=
  fun _ _ hle _ hH φ hφ ↦ hH φ (hle hφ)
theorem DnaLogic.toVariety_eq_toDnaVariety_schematicFragment (D : DnaLogic) :
    D.toVariety = D.schematicFragment.toVariety.toDnaVariety := DnaVariety.ext fun H ↦ by
  rw [mem_toVariety_iff, HeytingVariety.mem_toDnaVariety_iff, IntermediateLogic.mem_toVariety_iff,
    (Heyting.isRegularlyGenerated_regularClosure H).heytingValid_schematicFragment_iff D]
  exact forall₂_congr fun φ _ ↦ heytingDnaValid_iff_regularClosure φ
/-- The $\mathsf{DNA}$-logic $Log^\neg(X)$ validated by a $\mathsf{DNA}$-variety `X`. -/
def DnaVariety.toLogic (X : DnaVariety) : DnaLogic := HeytingClass.dnaLogic (X : Set HeytAlg.{0})
lemma DnaVariety.toLogic_def (X : DnaVariety) :
    X.toLogic = HeytingClass.dnaLogic (X : Set HeytAlg.{0}) := rfl
@[simp, grind =] lemma DnaVariety.mem_toLogic_iff {X : DnaVariety} {φ : IntFormula ℕ} :
    φ ∈ X.toLogic ↔ HeytingClassDnaValid X φ := Iff.rfl
theorem DnaVariety.toLogic_eq_negVariant (X : DnaVariety) :
    X.toLogic = X.toHeytingVariety.toLogic.negVariant :=
  HeytingClass.dnaLogic_eq_negVariant (X : Set HeytAlg.{0})
theorem DnaVariety.toLogic_antitone : Antitone DnaVariety.toLogic :=
  fun _ _ hle _ hφ H hH ↦ hφ H (hle hH)
/-- **Algebraic $\mathsf{DNA}$-completeness**: `φ ∈ D ↔ HeytingClassDnaValid D.toVariety φ`. -/
theorem DnaLogic.mem_iff_heytingClassDnaValid_toVariety (D : DnaLogic) (φ : IntFormula ℕ) :
    φ ∈ D ↔ HeytingClassDnaValid D.toVariety φ := by
  refine ⟨fun hφ H hH ↦ hH φ hφ, fun hval ↦ ?_⟩
  rw [← D.negVariant_schematicFragment, IntermediateLogic.mem_negVariant_iff,
    IntermediateLogic.mem_iff_heytingClassValid_toVariety]
  intro H hH
  have hmem : H ∈ D.toVariety := by
    rw [D.toVariety_eq_toDnaVariety_schematicFragment, HeytingVariety.mem_toDnaVariety_iff]
    exact D.schematicFragment.toVariety.subalgebra_mem _ hH
  exact (heytingDnaValid_iff_heytingValid_dnaTrans φ).mp (hval H hmem)
@[simp] theorem DnaLogic.toLogic_toVariety (D : DnaLogic) : D.toVariety.toLogic = D :=
  DnaLogic.ext fun φ ↦ (D.mem_iff_heytingClassDnaValid_toVariety φ).symm
/-- **Birkhoff definability for $\mathsf{DNA}$-varieties**: `H ∈ X ↔ ∀ φ ∈ X.toLogic, ...`. -/
theorem DnaVariety.mem_iff_models_toLogic (X : DnaVariety) (H : HeytAlg.{0}) :
    H ∈ X ↔ ∀ φ ∈ X.toLogic, HeytingDnaValid H φ := by
  refine ⟨fun hH φ hφ ↦ hφ H hH, fun hH ↦ ?_⟩
  rw [X.mem_iff_regularClosure_mem H, ← X.mem_toHeytingVariety,
    HeytingVariety.mem_iff_models_toLogic]
  intro ψ hψ
  have hle : X.toHeytingVariety.toLogic ≤ X.toLogic.schematicFragment := by
    rw [X.toLogic_eq_negVariant]; exact IntermediateLogic.le_schematicFragment_negVariant _
  exact ((Heyting.isRegularlyGenerated_regularClosure H).heytingValid_schematicFragment_iff
    X.toLogic).mpr (fun φ hφ ↦ (heytingDnaValid_iff_regularClosure φ).mp (hH φ hφ)) ψ (hle hψ)
@[simp] theorem DnaVariety.toVariety_toLogic (X : DnaVariety) : X.toLogic.toVariety = X :=
  DnaVariety.ext fun H ↦ (X.mem_iff_models_toLogic H).symm
/-- **Duality theorem**: $\Lambda(\mathrm{IPC}^\neg)^{\mathrm{op}} \simeq_{\mathrm{o}}
\Lambda(\mathrm{HA}^\uparrow)$. -/
def dnaLogicDnaVarietyDualIso : DnaLogicᵒᵈ ≃o DnaVariety where
  toFun D := (OrderDual.ofDual D).toVariety; invFun X := OrderDual.toDual X.toLogic
  left_inv D := by
    change OrderDual.toDual (OrderDual.ofDual D).toVariety.toLogic = D
    rw [DnaLogic.toLogic_toVariety, OrderDual.toDual_ofDual]
  right_inv X := X.toVariety_toLogic
  map_rel_iff' {D₁ D₂} := by
    change (OrderDual.ofDual D₁).toVariety ≤ (OrderDual.ofDual D₂).toVariety ↔
      OrderDual.ofDual D₂ ≤ OrderDual.ofDual D₁
    refine ⟨fun h φ hφ ↦ ?_, fun h ↦ DnaLogic.toVariety_antitone h⟩
    rw [DnaLogic.mem_iff_heytingClassDnaValid_toVariety] at hφ ⊢; exact hφ.mono h
@[simp] lemma dnaLogicDnaVarietyDualIso_apply (D : DnaLogicᵒᵈ) :
    dnaLogicDnaVarietyDualIso D = (OrderDual.ofDual D).toVariety := rfl
@[simp] lemma dnaLogicDnaVarietyDualIso_symm_apply (X : DnaVariety) :
    dnaLogicDnaVarietyDualIso.symm X = OrderDual.toDual X.toLogic := rfl
@[simp] theorem toVariety_ipcDnaLogic : ipcDnaLogic.toVariety = ⊤ :=
  DnaVariety.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ φ hφ ↦
    (heytingDnaValid_iff_heytingValid_dnaTrans φ).mpr (HeytingValid.of_intProvable hφ)⟩
@[simp] theorem toVariety_top_dna : (⊤ : DnaLogic).toVariety = ⊥ :=
  DnaVariety.ext fun _ ↦ ⟨fun hH ↦ subsingleton_of_bot_eq_top
      (hH .bot (DnaLogic.mem_top .bot) (fun _ ↦ ⊥) fun _ ↦ Heyting.isRegular_bot),
    fun hsub φ _ ↦ @HeytingDnaValid.of_subsingleton _ _ _ hsub φ⟩
@[simp] theorem toLogic_top_dna : (⊤ : DnaVariety).toLogic = ipcDnaLogic := by
  rw [← toVariety_ipcDnaLogic, DnaLogic.toLogic_toVariety]
@[simp] theorem toLogic_bot_dna : (⊥ : DnaVariety).toLogic = ⊤ := by
  rw [← toVariety_top_dna, DnaLogic.toLogic_toVariety]
@[simp] theorem DnaVariety.toLogic_closure (C : Set HeytAlg.{0}) :
    (DnaVariety.closure C).toLogic = HeytingClass.dnaLogic C :=
  le_antisymm (fun _ hφ H hHC ↦ hφ H (DnaVariety.subset_closure C hHC)) fun φ hφ _ hH ↦
    (DnaVariety.closure_le.mpr fun K hKC _ hψ ↦ hψ K hKC :
      DnaVariety.closure C ≤ (HeytingClass.dnaLogic C).toVariety) hH φ hφ
theorem DnaVariety.closure_eq_toVariety_dnaLogic (C : Set HeytAlg.{0}) :
    DnaVariety.closure C = (HeytingClass.dnaLogic C).toVariety := by
  rw [← toLogic_closure C, toVariety_toLogic]
end DnaVarieties

/-! ### RSI and RFSI Generation of $\mathsf{DNA}$-Varieties -/

section RsiRfsiGeneration
/-- A class `C : Set HeytAlg.{0}` has the $\mathsf{DNA}$-finite model property (`HasDnaFMP`) if
every formula $\mathsf{DNA}$-valid in all finite algebras of `C` is $\mathsf{DNA}$-valid in `C`. -/
def HasDnaFMP (C : Set HeytAlg.{0}) : Prop :=
  ∀ φ : IntFormula ℕ, (∀ H ∈ C, Finite H → HeytingDnaValid H φ) → HeytingClassDnaValid C φ
lemma hasDnaFMP_def (C : Set HeytAlg.{0}) : HasDnaFMP C =
    ∀ φ : IntFormula ℕ, (∀ H ∈ C, Finite H → HeytingDnaValid H φ) → HeytingClassDnaValid C φ := rfl
@[simp, grind =] lemma hasDnaFMP_iff {C : Set HeytAlg.{0}} : HasDnaFMP C ↔
    ∀ φ : IntFormula ℕ, (∀ H ∈ C, Finite H → HeytingDnaValid H φ) → HeytingClassDnaValid C φ :=
  Iff.rfl
theorem hasDnaFMP_iff_exists_finite_refutation {C : Set HeytAlg.{0}} : HasDnaFMP C ↔
    ∀ φ : IntFormula ℕ, ¬ HeytingClassDnaValid C φ → ∃ H ∈ C, Finite H ∧ ¬ HeytingDnaValid H φ :=
  forall_congr' fun _ ↦ by rw [← not_imp_not]; push Not; rfl
theorem hasDnaFMP_cpcDnaVariety : HasDnaFMP (cpcDnaLogic.toVariety : Set HeytAlg.{0}) := by
  intro φ hfin
  have hbool : HeytAlg.of Bool ∈ cpcDnaLogic.toVariety := fun _ hφ ↦ by
    rwa [← HeytAlg.dnaLogic_bool] at hφ
  exact (DnaLogic.mem_iff_heytingClassDnaValid_toVariety cpcDnaLogic φ).mp
    (by rw [← HeytAlg.dnaLogic_bool]; exact hfin (HeytAlg.of Bool) hbool inferInstance)
namespace DnaVariety
/-- The subclass $\mathcal{X}_{\mathrm{RSI}}$ of regular, subdirectly irreducible members. -/
def rsiClass (X : DnaVariety) : Set HeytAlg.{0} :=
  {H | H ∈ X ∧ Heyting.IsRegularlyGenerated H ∧ HeytingAlgebra.IsSubdirectlyIrreducible H}
lemma rsiClass_def (X : DnaVariety) : X.rsiClass =
    {H | H ∈ X ∧ Heyting.IsRegularlyGenerated H ∧ HeytingAlgebra.IsSubdirectlyIrreducible H} := rfl
@[simp, grind =] lemma mem_rsiClass_iff {X : DnaVariety} {H : HeytAlg.{0}} : H ∈ X.rsiClass ↔
    H ∈ X ∧ Heyting.IsRegularlyGenerated H ∧ HeytingAlgebra.IsSubdirectlyIrreducible H := Iff.rfl
/-- The subclass $\mathcal{X}_{\mathrm{RFSI}}$ of finite, regular, subdirectly irreducible
members. -/
def rfsiClass (X : DnaVariety) : Set HeytAlg.{0} :=
  {H | H ∈ X ∧ Finite H ∧ Heyting.IsRegularlyGenerated H ∧
    HeytingAlgebra.IsSubdirectlyIrreducible H}
lemma rfsiClass_def (X : DnaVariety) : X.rfsiClass =
    {H | H ∈ X ∧ Finite H ∧ Heyting.IsRegularlyGenerated H ∧
      HeytingAlgebra.IsSubdirectlyIrreducible H} := rfl
@[simp, grind =] lemma mem_rfsiClass_iff {X : DnaVariety} {H : HeytAlg.{0}} : H ∈ X.rfsiClass ↔
    H ∈ X ∧ Finite H ∧ Heyting.IsRegularlyGenerated H ∧
      HeytingAlgebra.IsSubdirectlyIrreducible H := Iff.rfl
private lemma mem_of_subdirect_factors {Y : DnaVariety} (H : HeytAlg.{0})
    (hsub : ∀ (Q : HeytAlg.{0}),
      (∃ f : HeytingHom (HeytingSubalgebra.regularClosure H) Q, Function.Surjective f) →
      Heyting.IsRegularlyGenerated Q → HeytingAlgebra.IsSubdirectlyIrreducible Q → Q ∈ Y) :
    H ∈ Y := by
  obtain ⟨ι, Q, _, e, he, hfact⟩ :=
    (Heyting.isRegularlyGenerated_regularClosure H).exists_subdirectEmbedding
  have hQmem : ∀ i : ι, HeytAlg.of (Q i) ∈ Y := fun i ↦
    hsub (HeytAlg.of (Q i)) ⟨(HeytingHom.eval Q i).comp e, he.2 i⟩ (hfact i).1 (hfact i).2
  have hR : HeytAlg.of (HeytingSubalgebra.regularClosure H) ∈ Y :=
    Y.toHeytingVariety.sub_mem e he.1 (Y.toHeytingVariety.pi_mem (fun i ↦ HeytAlg.of (Q i)) hQmem)
  exact Y.dnaUp_mem hR (IsRegularCoreExtension.regularClosure H)
/-- Every $\mathsf{DNA}$-variety equals $\mathbb{V}^\neg(\mathcal{X}_{\mathrm{RSI}})$. -/
theorem eq_closure_rsi (X : DnaVariety) : X = closure X.rsiClass :=
  le_antisymm (fun H hH ↦ mem_of_subdirect_factors (Y := closure X.rsiClass) H fun _ ⟨f, hf⟩
    hreg hsi ↦ mem_closure_of_mem
      ⟨X.toHeytingVariety.hom_mem f hf ((X.mem_iff_regularClosure_mem H).mp hH), hreg, hsi⟩)
    (closure_le.mpr fun _ h ↦ h.1)
/-- If `X` has `HasDnaFMP`, then $\mathcal{X} = \mathbb{V}^\neg(\mathcal{X}_{\mathrm{RFSI}})$. -/
theorem eq_closure_rfsi_of_hasDnaFMP {X : DnaVariety} (hfmp : HasDnaFMP (X : Set HeytAlg.{0})) :
    X = closure X.rfsiClass := by
  refine le_antisymm ?_ (closure_le.mpr fun _ h ↦ h.1)
  let Y := closure X.rfsiClass
  have hlog : Y.toLogic ≤ X.toLogic := fun φ hφ ↦ hfmp φ fun H hHX hfin ↦ by
    have _ : Finite (HeytingSubalgebra.regularClosure H) := Subtype.finite
    exact hφ H (mem_of_subdirect_factors (Y := Y) H fun _ ⟨f, hf⟩ hreg hsi ↦ mem_closure_of_mem
      ⟨X.toHeytingVariety.hom_mem f hf ((X.mem_iff_regularClosure_mem H).mp hHX),
        Finite.of_surjective f hf, hreg, hsi⟩)
  calc X = X.toLogic.toVariety := X.toVariety_toLogic.symm
    _ ≤ Y.toLogic.toVariety := DnaLogic.toVariety_antitone hlog
    _ = Y := Y.toVariety_toLogic
end DnaVariety
end RsiRfsiGeneration

/-! ### Jankov $\mathsf{DNA}$-Formulae Without Proxy Structures and Antichain Separation -/

section JankovDnaFormulae
namespace HeytingAlgebra
section Indexed
variable {A : Type u} [HeytingAlgebra A] {n : ℕ}
/-- Every element in `regularClosure A` is represented by a formula in `IntFormula ℕ` evaluating
to it under any valuation matching `idx` on regular elements. -/
theorem exists_intFormula_eval_eq_of_mem_regularClosure (idx : A → ℕ)
    {a : A} (ha : a ∈ HeytingSubalgebra.regularClosure A) :
    ∃ φ : IntFormula ℕ, ∀ v : ℕ → A, (∀ r : A, Heyting.IsRegular r → v (idx r) = r) →
      φ.eval v = a :=
  HeytingSubalgebra.closure_induction
    (p := fun x _ ↦ ∃ φ : IntFormula ℕ,
      ∀ v : ℕ → A, (∀ r : A, Heyting.IsRegular r → v (idx r) = r) → φ.eval v = x)
    (fun r hr ↦ ⟨.var (idx r), fun v hv ↦ hv r hr⟩)
    ⟨.top, fun _ _ ↦ IntFormula.eval_top _⟩ ⟨.bot, fun _ _ ↦ rfl⟩
    (fun _ _ _ _ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁.or φ₂, fun v hv ↦ by simp [h₁ v hv, h₂ v hv]⟩)
    (fun _ _ _ _ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁.and φ₂, fun v hv ↦ by simp [h₁ v hv, h₂ v hv]⟩)
    (fun _ _ _ _ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₁.imp φ₂, fun v hv ↦ by simp [h₁ v hv, h₂ v hv]⟩) ha
/-- Canonical negative valuation `ℕ → A` associated to `e : A ≃ Fin n`. -/
noncomputable def jankovDnaVal (e : A ≃ Fin n) : ℕ → A := fun k ↦ by
  classical
  exact if hk : k < n then if Heyting.IsRegular (e.symm ⟨k, hk⟩) then e.symm ⟨k, hk⟩ else ⊥ else ⊥
theorem isNegativeValuation_jankovDnaVal (e : A ≃ Fin n) :
    IsNegativeValuation (jankovDnaVal e) := fun k ↦ by
  classical
  dsimp only [jankovDnaVal]; split_ifs with hk hreg
  exacts [hreg, Heyting.isRegular_bot, Heyting.isRegular_bot]
/-- On a regular element `r`, `jankovDnaVal e` recovers `r` at index `(e r).val`. -/
theorem jankovDnaVal_apply_of_isRegular (e : A ≃ Fin n) {r : A}
    (hr : Heyting.IsRegular r) : jankovDnaVal e (e r).val = r := by
  classical
  have hsymm : e.symm ⟨(e r).val, (e r).isLt⟩ = r := e.symm_apply_apply r
  simp [jankovDnaVal, (e r).isLt, hsymm, hr.eq]
/-- Canonical Jankov $\mathsf{DNA}$-representative $\psi_a$ of `a : A` for regularly generated `A`
indexed by `e : A ≃ Fin n`. -/
noncomputable def jankovDnaRep (e : A ≃ Fin n) (hreg : Heyting.IsRegularlyGenerated A) (a : A) :
    IntFormula ℕ := by
  classical
  exact if Heyting.IsRegular a then .var (e a).val
  else Classical.choose (exists_intFormula_eval_eq_of_mem_regularClosure (fun x ↦ (e x).val)
    ((Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg) a))
theorem jankovDnaRep_of_isRegular (e : A ≃ Fin n) (hreg : Heyting.IsRegularlyGenerated A) {a : A}
    (ha : Heyting.IsRegular a) : jankovDnaRep e hreg a = .var (e a).val := by
  classical
  simp [jankovDnaRep, ha.eq]
@[simp] theorem eval_jankovDnaRep (e : A ≃ Fin n) (hreg : Heyting.IsRegularlyGenerated A) (a : A) :
    (jankovDnaRep e hreg a).eval (jankovDnaVal e) = a := by
  classical
  by_cases ha : Heyting.IsRegular a
  · rw [jankovDnaRep_of_isRegular e hreg ha, IntFormula.eval_var,
      jankovDnaVal_apply_of_isRegular e ha]
  · simp only [jankovDnaRep, ha, ↓reduceIte]
    exact Classical.choose_spec (exists_intFormula_eval_eq_of_mem_regularClosure (fun x ↦ (e x).val)
      ((Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg) a))
      (jankovDnaVal e) (fun _ hr ↦ jankovDnaVal_apply_of_isRegular e hr)
/-- Conjunction over `Fin n × Fin n` expressing that `rep` preserves a binary operation. -/
def jankovDnaBinDiag (e : A ≃ Fin n) (rep : A → IntFormula ℕ) (op : A → A → A)
    (fop : IntFormula ℕ → IntFormula ℕ → IntFormula ℕ) : IntFormula ℕ :=
  IntFormula.finAnd fun i : Fin n ↦ IntFormula.finAnd fun j : Fin n ↦
    (fop (rep (e.symm i)) (rep (e.symm j))).biimp (rep (op (e.symm i) (e.symm j)))
/-- The Jankov $\mathsf{DNA}$-diagram formula $\alpha$ encoding `⊥`, `⊓`, `⊔`, and `⇨` of `A`. -/
def jankovDnaDiagramOf (e : A ≃ Fin n) (rep : A → IntFormula ℕ) : IntFormula ℕ :=
  ((rep ⊥).biimp .bot).and <| (jankovDnaBinDiag e rep (· ⊓ ·) IntFormula.and).and <|
    (jankovDnaBinDiag e rep (· ⊔ ·) IntFormula.or).and
      (jankovDnaBinDiag e rep (· ⇨ ·) IntFormula.imp)
lemma jankovDnaDiagramOf_def (e : A ≃ Fin n) (rep : A → IntFormula ℕ) :
    jankovDnaDiagramOf e rep =
      ((rep ⊥).biimp .bot).and ((jankovDnaBinDiag e rep (· ⊓ ·) IntFormula.and).and
        ((jankovDnaBinDiag e rep (· ⊔ ·) IntFormula.or).and
          (jankovDnaBinDiag e rep (· ⇨ ·) IntFormula.imp))) := rfl
/-- The Jankov $\mathsf{DNA}$-formula $\alpha \to \psi_s$ relative to `e`, `rep`, and `s`. -/
def jankovDnaFormulaOf (e : A ≃ Fin n) (rep : A → IntFormula ℕ) (s : A) : IntFormula ℕ :=
  (jankovDnaDiagramOf e rep).imp (rep s)
lemma jankovDnaFormulaOf_def (e : A ≃ Fin n) (rep : A → IntFormula ℕ) (s : A) :
    jankovDnaFormulaOf e rep s = (jankovDnaDiagramOf e rep).imp (rep s) := rfl
/-- Evaluating `jankovDnaDiagramOf e rep` under `v : ℕ → B` yields `⊤` iff `a ↦ (rep a).eval v`
is a Heyting algebra homomorphism `A → B`. -/
theorem eval_jankovDnaDiagramOf_eq_top_iff {B : Type v} [HeytingAlgebra B]
    (e : A ≃ Fin n) (rep : A → IntFormula ℕ) (v : ℕ → B) :
    (jankovDnaDiagramOf e rep).eval v = ⊤ ↔ IsHeytingHom (fun a : A ↦ (rep a).eval v) := by
  simp only [jankovDnaDiagramOf_def, jankovDnaBinDiag, IntFormula.eval_and, inf_eq_top_iff,
    IntFormula.eval_finAnd_eq_top_iff, IntFormula.eval_biimp_eq_top_iff, IntFormula.eval_bot,
    IntFormula.eval_or, IntFormula.eval_imp, isHeytingHom_iff]
  refine ⟨fun ⟨hbot, hinf, hsup, hhimp⟩ ↦ ?_, fun ⟨_, hbot, hinf, hsup, hhimp⟩ ↦
    ⟨hbot, fun _ _ ↦ (hinf _ _).symm, fun _ _ ↦ (hsup _ _).symm, fun _ _ ↦ (hhimp _ _).symm⟩⟩
  have hinf' : ∀ a b : A, (rep (a ⊓ b)).eval v = (rep a).eval v ⊓ (rep b).eval v := fun a b ↦ by
    simpa [e.symm_apply_apply] using (hinf (e a) (e b)).symm
  have hsup' : ∀ a b : A, (rep (a ⊔ b)).eval v = (rep a).eval v ⊔ (rep b).eval v := fun a b ↦ by
    simpa [e.symm_apply_apply] using (hsup (e a) (e b)).symm
  have hhimp' : ∀ a b : A, (rep (a ⇨ b)).eval v = (rep a).eval v ⇨ (rep b).eval v := fun a b ↦ by
    simpa [e.symm_apply_apply] using (hhimp (e a) (e b)).symm
  exact ⟨by have h := hhimp' ⊥ ⊥; rw [himp_self, hbot, himp_self] at h; exact h,
    hbot, hinf', hsup', hhimp'⟩
end Indexed
/-- Canonical Jankov $\mathsf{DNA}$-formula $\chi^{\mathsf{DNA}}(A)$ of a finite, regularly
generated, subdirectly irreducible Heyting algebra `A`, without proxy data structures. -/
noncomputable def jankovDnaFormula (A : Type u) [HeytingAlgebra A] [Fintype A]
    (hreg : Heyting.IsRegularlyGenerated A) (hsi : IsSubdirectlyIrreducible A) : IntFormula ℕ :=
  jankovDnaFormulaOf (Fintype.equivFin A) (jankovDnaRep (Fintype.equivFin A) hreg)
    (Classical.choose hsi)
end HeytingAlgebra
private lemma eval_jankovDnaFormulaOf_ne_top {A : Type u} [HeytingAlgebra A] {n : ℕ}
    (e : A ≃ Fin n) (rep : A → IntFormula ℕ) {v₀ : ℕ → A} (hv₀ : ∀ a : A, (rep a).eval v₀ = a)
    {s : A} (hs : HeytingAlgebra.IsOpremum s) :
    (HeytingAlgebra.jankovDnaFormulaOf e rep s).eval v₀ ≠ ⊤ := fun htop ↦ by
  rw [HeytingAlgebra.jankovDnaFormulaOf_def, IntFormula.eval_imp] at htop
  have hdiag := (HeytingAlgebra.eval_jankovDnaDiagramOf_eq_top_iff e rep v₀).mpr (by simp [hv₀])
  rw [hdiag, top_himp, hv₀ s] at htop; exact hs.lt_top.ne htop
/-- General Jankov $\mathsf{DNA}$-formula refutation equivalence (arbitrary valuation form). -/
theorem not_heytingValid_jankovDnaFormulaOf_iff {A : Type u} {B : Type v}
    [HeytingAlgebra A] [HeytingAlgebra B] {n : ℕ} (e : A ≃ Fin n) (rep : A → IntFormula ℕ)
    {v₀ : ℕ → A} (hv₀ : ∀ a : A, (rep a).eval v₀ = a) {s : A} (hs : HeytingAlgebra.IsOpremum s) :
    ¬ HeytingValid B (HeytingAlgebra.jankovDnaFormulaOf e rep s) ↔ HeytingHSLe A B := by
  refine ⟨fun hnot ↦ ?_, fun hle hval ↦ eval_jankovDnaFormulaOf_ne_top e rep hv₀ hs
    (hle.heytingValid hval v₀)⟩
  rw [heytingValid_iff] at hnot; push Not at hnot; obtain ⟨v, hv⟩ := hnot
  rw [HeytingAlgebra.jankovDnaFormulaOf_def, IntFormula.eval_imp] at hv
  let d : B := (HeytingAlgebra.jankovDnaDiagramOf e rep).eval v
  let F : Order.PFilter B := Order.PFilter.principal d
  let π : HeytingHom B F.HeytingQuotient := F.heytingMk
  have hdiag : (HeytingAlgebra.jankovDnaDiagramOf e rep).eval (π ∘ v) = ⊤ := by
    rw [← HeytingHomClass.map_intFormula_eval, Order.PFilter.heytingMk_eq_top]
    exact (le_rfl : d ≤ d)
  have hhom : HeytingAlgebra.IsHeytingHom (fun a : A ↦ (rep a).eval (π ∘ v)) :=
    (HeytingAlgebra.eval_jankovDnaDiagramOf_eq_top_iff e rep (π ∘ v)).mp hdiag
  have hlt : (rep s).eval (π ∘ v) < ⊤ := by
    rw [lt_top_iff_ne_top, ← HeytingHomClass.map_intFormula_eval]
    exact fun heq ↦ hv (himp_eq_top_iff.mpr (Order.PFilter.heytingMk_eq_top.mp heq))
  exact (HeytingHSLe.of_injective (f := HeytingHom.ofIsHeytingHom hhom)
    ((hs.injective_iff_apply_lt_top hhom).mpr hlt)).trans
    (HeytingHSLe.of_surjective F.heytingMk_surjective)
/-- General Jankov $\mathsf{DNA}$-formula refutation equivalence ($\mathsf{DNA}$-validity form). -/
theorem not_heytingDnaValid_jankovDnaFormulaOf_iff {A : Type u} {B : Type v}
    [HeytingAlgebra A] [HeytingAlgebra B] {n : ℕ} (e : A ≃ Fin n) (rep : A → IntFormula ℕ)
    {v₀ : ℕ → A} (hv₀_neg : IsNegativeValuation v₀) (hv₀ : ∀ a : A, (rep a).eval v₀ = a)
    {s : A} (hs : HeytingAlgebra.IsOpremum s) :
    ¬ HeytingDnaValid B (HeytingAlgebra.jankovDnaFormulaOf e rep s) ↔ HeytingHSLe A B :=
  ⟨fun hnot ↦ (not_heytingValid_jankovDnaFormulaOf_iff e rep hv₀ hs).mp
      fun hval ↦ hnot (HeytingDnaValid.of_heytingValid hval),
    fun hle hval ↦ eval_jankovDnaFormulaOf_ne_top e rep hv₀ hs
      (hle.heytingDnaValid hval v₀ hv₀_neg)⟩
section CanonicalJankov
variable {A : Type u} {B : Type v} [HeytingAlgebra A] [Fintype A] [HeytingAlgebra B]
  (hreg : Heyting.IsRegularlyGenerated A) (hsi : HeytingAlgebra.IsSubdirectlyIrreducible A)
/-- **Jankov $\mathsf{DNA}$-Formula Theorem**: `¬ HeytingDnaValid B χ(A) ↔ HeytingHSLe A B`. -/
theorem not_heytingDnaValid_jankovDnaFormula_iff :
    ¬ HeytingDnaValid B (HeytingAlgebra.jankovDnaFormula A hreg hsi) ↔ HeytingHSLe A B :=
  not_heytingDnaValid_jankovDnaFormulaOf_iff (Fintype.equivFin A)
    (HeytingAlgebra.jankovDnaRep (Fintype.equivFin A) hreg)
    (HeytingAlgebra.isNegativeValuation_jankovDnaVal _)
    (HeytingAlgebra.eval_jankovDnaRep _ hreg) (Classical.choose_spec hsi)
theorem not_heytingValid_jankovDnaFormula_iff :
    ¬ HeytingValid B (HeytingAlgebra.jankovDnaFormula A hreg hsi) ↔ HeytingHSLe A B :=
  not_heytingValid_jankovDnaFormulaOf_iff (Fintype.equivFin A)
    (HeytingAlgebra.jankovDnaRep (Fintype.equivFin A) hreg)
    (HeytingAlgebra.eval_jankovDnaRep _ hreg) (Classical.choose_spec hsi)
theorem heytingDnaValid_jankovDnaFormula_iff :
    HeytingDnaValid B (HeytingAlgebra.jankovDnaFormula A hreg hsi) ↔ ¬ HeytingHSLe A B := by
  rw [← not_heytingDnaValid_jankovDnaFormula_iff hreg hsi, not_not]
end CanonicalJankov

section Antichain
variable {C : Set HeytAlg.{0}}
  (hanti : IsAntichain (fun A B : HeytAlg.{0} ↦ HeytingHSLe A B) C)
  (hRFSI : ∀ H ∈ C, Finite H ∧ Heyting.IsRegularlyGenerated H ∧
    HeytingAlgebra.IsSubdirectlyIrreducible H)
include hanti hRFSI
/-- **Antichain separation for $\mathsf{DNA}$-logics**: distinct subsets of an RFSI
`HeytingHSLe`-antichain `C` have distinct $\mathsf{DNA}$-logics. -/
theorem HeytingClass.dnaLogic_ne_of_isAntichain {I J : Set HeytAlg.{0}}
    (hI : I ⊆ C) (hJ : J ⊆ C) (hne : I ≠ J) :
    HeytingClass.dnaLogic I ≠ HeytingClass.dnaLogic J := by
  have hsep : ∀ {S T : Set HeytAlg.{0}}, S ⊆ C → T ⊆ C → (∃ H ∈ S, H ∉ T) →
      HeytingClass.dnaLogic S ≠ HeytingClass.dnaLogic T := by
    intro S T hSC hTC ⟨H, hHS, hHT⟩ heq
    obtain ⟨hfin, hreg, hsi⟩ := hRFSI H (hSC hHS)
    let _ : Fintype H := Fintype.ofFinite H
    let χ := HeytingAlgebra.jankovDnaFormula H hreg hsi
    have hnotS : χ ∉ HeytingClass.dnaLogic S := fun hmem ↦
      (not_heytingDnaValid_jankovDnaFormula_iff (B := H) hreg hsi).mpr
        (HeytingHSLe.refl H) (hmem H hHS)
    have hinT : χ ∈ HeytingClass.dnaLogic T := fun K hKT ↦
      (heytingDnaValid_jankovDnaFormula_iff (B := K) hreg hsi).mpr
        (hanti (hSC hHS) (hTC hKT) fun hEq ↦ hHT (hEq ▸ hKT))
    exact hnotS (heq.symm ▸ hinT)
  by_contra heq; apply hne; ext H
  exact ⟨fun hHI ↦ by_contra fun hHJ ↦ hsep hI hJ ⟨H, hHI, hHJ⟩ heq,
    fun hHJ ↦ by_contra fun hHI ↦ hsep hJ hI ⟨H, hHJ, hHI⟩ heq.symm⟩
theorem HeytingClass.dnaLogic_injOn_powerset_of_isAntichain :
    Set.InjOn HeytingClass.dnaLogic (Set.powerset C) := fun _ hI _ hJ heq ↦
  by_contra fun hne ↦ HeytingClass.dnaLogic_ne_of_isAntichain hanti hRFSI hI hJ hne heq
theorem HeytingClass.dnaLogic_image_injective_of_isAntichain :
    Function.Injective (fun S : Set C ↦ HeytingClass.dnaLogic (Subtype.val '' S)) :=
  fun _ _ heq ↦ Set.image_injective.mpr Subtype.val_injective <|
    dnaLogic_injOn_powerset_of_isAntichain hanti hRFSI (Subtype.coe_image_subset C _)
      (Subtype.coe_image_subset C _) heq
/-- Distinct subsets of an RFSI `HeytingHSLe`-antichain generate distinct `DnaVariety`s. -/
theorem DnaVariety.closure_ne_of_isAntichain {I J : Set HeytAlg.{0}}
    (hI : I ⊆ C) (hJ : J ⊆ C) (hne : I ≠ J) :
    DnaVariety.closure I ≠ DnaVariety.closure J := fun heq ↦
  HeytingClass.dnaLogic_ne_of_isAntichain hanti hRFSI hI hJ hne <| by
    rw [← DnaVariety.toLogic_closure I, ← DnaVariety.toLogic_closure J, heq]
theorem DnaVariety.closure_injOn_powerset_of_isAntichain :
    Set.InjOn DnaVariety.closure (Set.powerset C) := fun _ hI _ hJ heq ↦
  by_contra fun hne ↦ DnaVariety.closure_ne_of_isAntichain hanti hRFSI hI hJ hne heq
theorem DnaVariety.closure_image_injective_of_isAntichain :
    Function.Injective (fun S : Set C ↦ DnaVariety.closure (Subtype.val '' S)) :=
  fun _ _ heq ↦ Set.image_injective.mpr Subtype.val_injective <|
    closure_injOn_powerset_of_isAntichain hanti hRFSI (Subtype.coe_image_subset C _)
      (Subtype.coe_image_subset C _) heq
end Antichain
end JankovDnaFormulae

/-! ### Concrete Separation Witnesses on `MedvedevFrame 2` -/

section ConcreteWitnesses
private abbrev M2Alg : Type := OrderDual (UpperSet (MedvedevFrame 2))
private def m2Atom (i : Fin 2) : M2Alg :=
  OrderDual.toDual ⟨{s : MedvedevFrame 2 | s = MedvedevFrame.singleton i}, fun _ y hxy hx ↦ by
    subst hx; exact le_antisymm (MedvedevFrame.isMax_singleton i hxy) hxy⟩
private lemma m2_cases (s : MedvedevFrame 2) :
    s = MedvedevFrame.univ (by decide) ∨ s = MedvedevFrame.singleton 0 ∨
      s = MedvedevFrame.singleton 1 := by
  rcases s with ⟨t, ht⟩
  by_cases h0 : (0 : Fin 2) ∈ t <;> by_cases h1 : (1 : Fin 2) ∈ t
  · refine Or.inl (MedvedevFrame.ext ?_); ext k; fin_cases k <;> simp [h0, h1]
  · refine Or.inr (Or.inl (MedvedevFrame.ext ?_)); ext k; fin_cases k <;> simp [h0, h1]
  · refine Or.inr (Or.inr (MedvedevFrame.ext ?_)); ext k; fin_cases k <;> simp [h0, h1]
  · obtain ⟨k, hk⟩ := ht; fin_cases k; exacts [(h0 hk).elim, (h1 hk).elim]
private lemma m2_univ_ne_singleton (i : Fin 2) :
    MedvedevFrame.univ (n := 2) (by decide) ≠ MedvedevFrame.singleton i := by fin_cases i <;> decide
private lemma m2_s0_ne_s1 :
    MedvedevFrame.singleton (0 : Fin 2) ≠ MedvedevFrame.singleton 1 := by decide
private lemma m2Atom_compl (i : Fin 2) : (m2Atom i)ᶜ = m2Atom (1 - i) := by
  ext s
  change s ∈ (OrderDual.ofDual (m2Atom i)ᶜ : UpperSet (MedvedevFrame 2)) ↔
    s = MedvedevFrame.singleton (1 - i)
  rw [UpperSet.mem_ofDual_compl_iff]
  refine ⟨fun h ↦ ?_, fun hs y hsy hy ↦ ?_⟩
  · rcases m2_cases s with rfl | rfl | rfl
    · exact (h (MedvedevFrame.univ_le _ (MedvedevFrame.singleton i)) rfl).elim
    · fin_cases i; exacts [(h le_rfl rfl).elim, rfl]
    · fin_cases i; exacts [rfl, (h le_rfl rfl).elim]
  · subst hs
    have hsi := (le_antisymm (MedvedevFrame.isMax_singleton (1 - i) hsy) hsy).symm.trans hy
    fin_cases i; exacts [m2_s0_ne_s1.symm hsi, m2_s0_ne_s1 hsi]
private lemma m2Atom_zero_compl : (m2Atom 0)ᶜ = m2Atom 1 := m2Atom_compl 0
private lemma m2Atom_one_compl : (m2Atom 1)ᶜ = m2Atom 0 := m2Atom_compl 1
private lemma m2Atom_isRegular (i : Fin 2) : Heyting.IsRegular (m2Atom i) := by
  fin_cases i <;> simp [Heyting.isRegular_iff, m2Atom_zero_compl, m2Atom_one_compl]
private lemma m2Alg_cases (u : M2Alg) :
    u = ⊥ ∨ u = ⊤ ∨ u = m2Atom 0 ∨ u = m2Atom 1 ∨ u = m2Atom 0 ⊔ m2Atom 1 := by
  classical
  set S : UpperSet (MedvedevFrame 2) := OrderDual.ofDual u
  by_cases hr : MedvedevFrame.univ (n := 2) (by decide) ∈ S
  · exact Or.inr (Or.inl (by ext s; exact ⟨fun _ ↦ trivial,
      fun _ ↦ S.upper (MedvedevFrame.univ_le _ s) hr⟩))
  by_cases h0 : MedvedevFrame.singleton 0 ∈ S <;> by_cases h1 : MedvedevFrame.singleton 1 ∈ S
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_))); ext s; rcases m2_cases s with rfl | rfl | rfl
    exacts [⟨fun h ↦ (hr h).elim, fun h ↦ h.elim (fun e ↦ (m2_univ_ne_singleton 0 e).elim)
      (fun e ↦ (m2_univ_ne_singleton 1 e).elim)⟩, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩,
      ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1⟩]
  · refine Or.inr (Or.inr (Or.inl ?_)); ext s; rcases m2_cases s with rfl | rfl | rfl
    exacts [⟨fun h ↦ (hr h).elim, fun e ↦ (m2_univ_ne_singleton 0 e).elim⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ h0⟩, ⟨fun h ↦ (h1 h).elim, fun e ↦ (m2_s0_ne_s1.symm e).elim⟩]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); ext s; rcases m2_cases s with rfl | rfl | rfl
    exacts [⟨fun h ↦ (hr h).elim, fun e ↦ (m2_univ_ne_singleton 1 e).elim⟩,
      ⟨fun h ↦ (h0 h).elim, fun e ↦ (m2_s0_ne_s1 e).elim⟩, ⟨fun _ ↦ rfl, fun _ ↦ h1⟩]
  · refine Or.inl ?_; ext s; rcases m2_cases s with rfl | rfl | rfl
    exacts [⟨fun h ↦ (hr h).elim, False.elim⟩, ⟨fun h ↦ (h0 h).elim, False.elim⟩,
      ⟨fun h ↦ (h1 h).elim, False.elim⟩]
private lemma m2_join_ne_top : m2Atom 0 ⊔ m2Atom 1 ≠ ⊤ := fun htop ↦ by
  have hmem : MedvedevFrame.univ (n := 2) (by decide) ∈
      (OrderDual.ofDual (m2Atom 0 ⊔ m2Atom 1) : UpperSet (MedvedevFrame 2)) := by rw [htop]; trivial
  exact hmem.elim (m2_univ_ne_singleton 0) (m2_univ_ne_singleton 1)
theorem isRegularlyGenerated_medvedev_two :
    Heyting.IsRegularlyGenerated (OrderDual (UpperSet (MedvedevFrame 2))) :=
  Heyting.isRegularlyGenerated_iff_forall_mem_closure.mpr fun u ↦ by
    rcases m2Alg_cases u with rfl | rfl | rfl | rfl | rfl
    exacts [(HeytingSubalgebra.closure _).bot_mem, (HeytingSubalgebra.closure _).top_mem,
      HeytingSubalgebra.mem_closure_of_mem (m2Atom_isRegular 0),
      HeytingSubalgebra.mem_closure_of_mem (m2Atom_isRegular 1),
      (HeytingSubalgebra.closure _).sup_mem
        (HeytingSubalgebra.mem_closure_of_mem (m2Atom_isRegular 0))
        (HeytingSubalgebra.mem_closure_of_mem (m2Atom_isRegular 1))]
theorem isSubdirectlyIrreducible_medvedev_two :
    HeytingAlgebra.IsSubdirectlyIrreducible (OrderDual (UpperSet (MedvedevFrame 2))) :=
  ⟨m2Atom 0 ⊔ m2Atom 1, lt_top_iff_ne_top.mpr m2_join_ne_top, fun x hx ↦ by
    rcases m2Alg_cases x with rfl | rfl | rfl | rfl | rfl
    exacts [bot_le, (hx.ne rfl).elim, le_sup_left, le_sup_right, le_rfl]⟩
theorem finite_medvedev_two : Finite (OrderDual (UpperSet (MedvedevFrame 2))) :=
  Finite.of_injective
    (fun u : M2Alg ↦ ((OrderDual.ofDual u : UpperSet (MedvedevFrame 2)) : Set (MedvedevFrame 2)))
    fun _ _ h ↦ OrderDual.ofDual.injective (SetLike.coe_injective h)
theorem not_heytingDnaValid_medvedev_two_em :
    ¬ HeytingDnaValid (OrderDual (UpperSet (MedvedevFrame 2)))
      ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) := fun h ↦ by
  have htop := h (fun _ ↦ m2Atom 0) fun _ ↦ m2Atom_isRegular 0
  simp only [IntFormula.eval_or, IntFormula.eval_neg, IntFormula.eval_var,
    m2Atom_zero_compl] at htop
  exact m2_join_ne_top htop
/-- Strict separation `ipcDnaLogic < cpcDnaLogic` in `DnaLogic`. -/
theorem ipcDnaLogic_lt_cpcDnaLogic : ipcDnaLogic < cpcDnaLogic := by
  refine lt_of_le_of_ne (DnaLogic.isConsistent_iff_le_cpcDnaLogic.mp
    DnaLogic.isConsistent_ipcDnaLogic) fun heq ↦ not_heytingDnaValid_medvedev_two_em ?_
  have hem : ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) ∈ ipcDnaLogic := by
    rw [heq]; exact mem_cpcDnaLogic_iff_mem_cpcLogic.mpr (ClassicIntProvable.em (.var 0))
  exact (heytingDnaValid_iff_heytingValid_dnaTrans _).mpr
    (HeytingValid.of_intProvable (mem_ipcDnaLogic_iff.mp hem))
/-- `ipcDnaLogic` is not closed under arbitrary uniform substitution. -/
theorem not_bind_closed_ipcDnaLogic :
    ¬ ∀ ⦃φ : IntFormula ℕ⦄, φ ∈ ipcDnaLogic → ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ ipcDnaLogic := by
  intro hclosed
  let em : IntFormula ℕ := (IntFormula.var 0).or (IntFormula.var 0).neg
  have hval : HeytingDnaValid M2Alg (em.neg.neg.imp em) :=
    (heytingDnaValid_iff_heytingValid_dnaTrans _).mpr
      (HeytingValid.of_intProvable (mem_ipcDnaLogic_iff.mp
        (hclosed (ipcDnaLogic.dne_var_mem 0) fun _ ↦ em)))
  have htop := hval (fun _ ↦ m2Atom 0) fun _ ↦ m2Atom_isRegular 0
  simp only [em, IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_or, IntFormula.eval_var,
    m2Atom_zero_compl] at htop
  have hcompl : (m2Atom 0 ⊔ m2Atom 1)ᶜ = ⊥ := by
    rw [compl_sup, m2Atom_zero_compl, m2Atom_one_compl]
    ext s; exact ⟨fun h ↦ m2_s0_ne_s1 (h.2.symm.trans h.1), False.elim⟩
  rw [hcompl, compl_bot, top_himp] at htop; exact m2_join_ne_top htop
/-- Non-vacuity and separation witness for `jankovDnaFormula` on `MedvedevFrame 2` vs `Bool`. -/
theorem jankovDnaFormula_medvedev_two_witness :
    let _ := finite_medvedev_two
    let _ := Fintype.ofFinite (OrderDual (UpperSet (MedvedevFrame 2)))
    let χ := HeytingAlgebra.jankovDnaFormula (OrderDual (UpperSet (MedvedevFrame 2)))
      isRegularlyGenerated_medvedev_two isSubdirectlyIrreducible_medvedev_two
    ¬ HeytingDnaValid (OrderDual (UpperSet (MedvedevFrame 2))) χ ∧ HeytingDnaValid Bool χ := by
  let _ := finite_medvedev_two
  let _ := Fintype.ofFinite (OrderDual (UpperSet (MedvedevFrame 2)))
  exact ⟨(not_heytingDnaValid_jankovDnaFormula_iff isRegularlyGenerated_medvedev_two
      isSubdirectlyIrreducible_medvedev_two).mpr (HeytingHSLe.refl _),
    (heytingDnaValid_jankovDnaFormula_iff isRegularlyGenerated_medvedev_two
      isSubdirectlyIrreducible_medvedev_two).mpr fun hle ↦ not_heytingDnaValid_medvedev_two_em <|
        hle.heytingDnaValid (HeytingDnaValid.of_heytingValid heytingValid_bool_em)⟩
end ConcreteWitnesses
