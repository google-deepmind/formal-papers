module

public import PaperLib.SetTheory.IteratedProperForcing.AtomicForcing

/-!
# General Set-Theoretic Forcing Semantics, Definability, and the Truth Lemma

General weak forcing relation `PfaForces` (under standard Lean axioms) over an arbitrary
transitive $\mathrm{ZF}$-model `M : ZFClass.{u}` and an internal forcing preorder
`(pSet, leSet, one) ∈ M`, extending `AtomicForcing` to arbitrary
`FirstOrder.Language.set.BoundedFormula`s:

- `ZFClass.evalSetTerm`, `ZFClass.PfaForces`: structural recursion on `BoundedFormula`.
- `ZFClass.PfaForces.mem_pSet`, `ZFClass.PfaForces.mono`, `ZFClass.forces_of_dense`.
- Logical connective characterizations: `ZFClass.pfa_not_iff`, `ZFClass.pfa_inf_iff`,
  `ZFClass.pfa_ex_iff`, `ZFClass.pfa_sup_iff`.
- **Definability Lemma**: `ZFClass.mDef_forces` (arbitrary parameter type `α`) and
  `ZFClass.uDef_forces`, `ZFClass.uDef_forces_formula` (parameter-free uniform definability).
- **Truth Lemma**: `ZFClass.pfa_truth_iff`, `ZFClass.forces_formula_truth_iff`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

section GeneralForcing

/-- Evaluates a `Language.set` term under name assignments `v` and `xs`. -/
def evalSetTerm {α : Type*} {n : ℕ} :
    Language.set.Term (α ⊕ Fin n) → (α → ZFSet.{u}) → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | .var (Sum.inl a), v, _ => v a
  | .var (Sum.inr i), _, xs => xs i
  | .func f _, _, _ => Empty.elim f

@[simp]
theorem evalSetTerm_var_inl {α : Type*} {n : ℕ} (a : α) (v : α → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    evalSetTerm (.var (Sum.inl a)) v xs = v a := rfl

@[simp]
theorem evalSetTerm_var_inr {α : Type*} {n : ℕ} (i : Fin n) (v : α → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    evalSetTerm (.var (Sum.inr i)) v xs = xs i := rfl

private def evalSetTermM {M : ZFClass.{u}} {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) : Language.set.Term (α ⊕ Fin n) → M
  | .var (Sum.inl a) => v a
  | .var (Sum.inr i) => xs i
  | .func f _ => Empty.elim f

private lemma evalSetTermM_val {M : ZFClass.{u}} {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t : Language.set.Term (α ⊕ Fin n)) :
    (evalSetTermM v xs t).val = evalSetTerm t (fun a ↦ (v a).val) (fun i ↦ (xs i).val) := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact Empty.elim f

/-- Structurally recursive worker for `ZFClass.PfaForces`, taking the bounded formula before the
varying forcing condition so Lean compiles it by structural recursion. -/
def forcesAux (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) {α : Type*} :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n →
      ZFSet.{u} → (α → ZFSet.{u}) → (Fin n → ZFSet.{u}) → Prop
  | _, .falsum, _, _, _ => False
  | _, .equal t₁ t₂, p, v, xs =>
      ForcesEq pSet leSet p (evalSetTerm t₁ v xs) (evalSetTerm t₂ v xs)
  | _, .rel R ts, p, v, xs =>
      match R with
      | .mem => ForcesMem pSet leSet p (evalSetTerm (ts 0) v xs) (evalSetTerm (ts 1) v xs)
  | _, .imp φ ψ, p, v, xs =>
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        forcesAux M pSet leSet φ q v xs → forcesAux M pSet leSet ψ q v xs
  | _, .all φ, p, v, xs =>
      p ∈ pSet ∧ ∀ τ ∈ M, forcesAux M pSet leSet φ p v (Fin.snoc xs τ)

/-- Weak forcing relation `p ⊩* φ(v, xs)` over a class `M` for an arbitrary first-order
`Language.set` bounded formula `φ`. -/
def PfaForces (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) {α : Type*} {n : ℕ}
    (p : ZFSet.{u}) (φ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) : Prop :=
  forcesAux M pSet leSet φ p v xs

@[simp]
theorem pfa_falsum {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (.falsum : Language.set.BoundedFormula α n) v xs ↔ False := Iff.rfl

@[simp]
theorem pfa_equal {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (.equal t₁ t₂) v xs ↔
      ForcesEq pSet leSet p (evalSetTerm t₁ v xs) (evalSetTerm t₂ v xs) := Iff.rfl

@[simp]
theorem forces_mem {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (.rel Language.memSymb ts) v xs ↔
      ForcesMem pSet leSet p (evalSetTerm (ts 0) v xs) (evalSetTerm (ts 1) v xs) := Iff.rfl

@[simp]
theorem pfa_imp {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (φ ψ : Language.set.BoundedFormula α n) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (.imp φ ψ) v xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        PfaForces M pSet leSet q φ v xs → PfaForces M pSet leSet q ψ v xs := Iff.rfl

@[simp]
theorem pfa_all {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α (n + 1)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (.all φ) v xs ↔
      p ∈ pSet ∧ ∀ τ ∈ M, PfaForces M pSet leSet p φ v (Fin.snoc xs τ) := Iff.rfl

theorem PfaForces.mem_pSet {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    {φ : Language.set.BoundedFormula α n} {v : α → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (h : PfaForces M pSet leSet p φ v xs) : p ∈ pSet := by
  cases φ with
  | falsum => exact h.elim
  | equal _ _ => exact ForcesEq.mem_pSet h
  | rel R _ => cases R; exact ForcesMem.mem_pSet h
  | imp _ _ => exact h.1
  | all _ => exact h.1

theorem PfaForces.mono {M : ZFClass.{u}} {pSet leSet one p q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {α : Type*} {n : ℕ}
    {φ : Language.set.BoundedFormula α n} {v : α → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet)
    (h : PfaForces M pSet leSet p φ v xs) : PfaForces M pSet leSet q φ v xs := by
  induction φ with
  | falsum => exact h.elim
  | equal _ _ => exact ForcesEq.mono hP hq hqp h
  | rel R _ => cases R; exact ForcesMem.mono hP hq hqp h
  | imp φ ψ _ _ =>
    exact ⟨hq, fun r hr hrq hφ ↦ h.2 r hr (hP.2.2.2.1 r hr q hq p h.1 hrq hqp) hφ⟩
  | all φ ih =>
    exact ⟨hq, fun τ hτ ↦ ih (h.2 τ hτ)⟩

theorem forces_of_dense {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {α : Type*} {n : ℕ}
    {φ : Language.set.BoundedFormula α n} {v : α → ZFSet.{u}} {xs : Fin n → ZFSet.{u}}
    (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ PfaForces M pSet leSet r φ v xs) :
    PfaForces M pSet leSet p φ v xs := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_, _, _, hbot⟩ := hd p hp (hP.2.2.1 p hp)
    exact hbot
  | equal _ _ => exact forcesEq_of_dense hP hp hd
  | rel R _ => cases R; exact forcesMem_of_dense hP hp hd
  | imp φ ψ _ ihψ =>
    refine ⟨hp, fun q hq hqp hφ ↦ ihψ hq fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨r, hr, hrq', hfor⟩ := hd q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    exact ⟨r, hr, hrq', hfor.2 r hr (hP.2.2.1 r hr)
      (PfaForces.mono hP hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q) hφ)⟩
  | all φ ih =>
    refine ⟨hp, fun τ hτ ↦ ih hp fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq, hfor⟩ := hd q hq hqp
    exact ⟨r, hr, hrq, hfor.2 τ hτ⟩

theorem pfa_not_iff {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}}
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p φ.not v xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ¬ PfaForces M pSet leSet q φ v xs := Iff.rfl

theorem pfa_inf_iff {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {α : Type*} {n : ℕ}
    (φ ψ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (φ ⊓ ψ) v xs ↔
      PfaForces M pSet leSet p φ v xs ∧ PfaForces M pSet leSet p ψ v xs := by
  change PfaForces M pSet leSet p (φ.imp ψ.not).not v xs ↔ _
  rw [pfa_not_iff]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨forces_of_dense hP hp fun q hq hqp ↦ ?_, forces_of_dense hP hp fun q hq hqp ↦ ?_⟩
    · have h1 := hnot q hq hqp
      rw [pfa_imp] at h1
      push Not at h1
      obtain ⟨r, hr, hrq, hrφ, _⟩ := h1 hq
      exact ⟨r, hr, hrq, hrφ⟩
    · have h1 := hnot q hq hqp
      rw [pfa_imp] at h1
      push Not at h1
      obtain ⟨r, hr, hrq, _, hnotψ⟩ := h1 hq
      rw [pfa_not_iff] at hnotψ
      push Not at hnotψ
      obtain ⟨s, hs, hsr, hsψ⟩ := hnotψ hr
      exact ⟨s, hs, hP.2.2.2.1 s hs r hr q hq hsr hrq, hsψ⟩
  · rintro ⟨hφ, hψ⟩
    refine ⟨hφ.mem_pSet, fun q hq hqp himp ↦ ?_⟩
    exact (himp.2 q hq (hP.2.2.1 q hq) (hφ.mono hP hq hqp)).2 q hq (hP.2.2.1 q hq)
      (hψ.mono hP hq hqp)

theorem pfa_ex_iff {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}}
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p φ.ex v xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ τ ∈ M,
          PfaForces M pSet leSet r φ v (Fin.snoc xs τ) := by
  change PfaForces M pSet leSet p φ.not.all.not v xs ↔ _
  rw [pfa_not_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun q ↦ imp_congr_right fun hq ↦
    imp_congr_right fun _ ↦ ?_
  rw [pfa_all]
  simp only [hq, true_and, pfa_not_iff, not_forall, not_not]
  exact ⟨fun ⟨τ, hτ, r, hr, hrq, hrφ⟩ ↦ ⟨r, hr, hrq, τ, hτ, hrφ⟩,
    fun ⟨r, hr, hrq, τ, hτ, hrφ⟩ ↦ ⟨τ, hτ, r, hr, hrq, hrφ⟩⟩

theorem pfa_sup_iff {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {α : Type*} {n : ℕ}
    (φ ψ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (φ ⊔ ψ) v xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          (PfaForces M pSet leSet r φ v xs ∨ PfaForces M pSet leSet r ψ v xs) := by
  change PfaForces M pSet leSet p (φ.not.imp ψ) v xs ↔ _
  rw [pfa_imp]
  refine and_congr_right fun hp ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp hnotφ ↦ ?_⟩
  · by_cases hex : ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ PfaForces M pSet leSet r φ v xs
    · obtain ⟨r, hr, hrq, hrφ⟩ := hex
      exact ⟨r, hr, hrq, .inl hrφ⟩
    · push Not at hex
      exact ⟨q, hq, hP.2.2.1 q hq, .inr (h q hq hqp ⟨hq, hex⟩)⟩
  · refine forces_of_dense hP hq fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', hφ | hψ⟩ := h q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    · exact (hnotφ.2 r hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q) hφ).elim
    · exact ⟨r, hr, hrq', hψ⟩

private lemma mDef_substTerm {M : ZFClass.{u}} {α : Type*} {n : ℕ} (v : α → M)
    (t : Language.set.Term (α ⊕ Fin n)) {R : (Fin (n + 2) → M) → Prop}
    (hR : ModelDef M (n + 2) R) :
    ModelDef M (n + 1) fun xs ↦
      R (Matrix.vecCons (evalSetTermM v (fun i ↦ xs i.succ) t) xs) := by
  cases t with
  | var x =>
    cases x with
    | inl a => exact hR.fix (v a)
    | inr i =>
      refine ModelDef.congr (fun xs ↦ ?_) (hR.relabel (Fin.cases i.succ id))
      exact iff_of_eq (congrArg R (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
  | func f _ => exact Empty.elim f

private lemma mDef_substPairTerms {M : ZFClass.{u}} {α : Type*} {n : ℕ} (v : α → M)
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n))
    {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : ModelDef M 3 fun zs ↦ P (zs 0).val (zs 1).val (zs 2).val) :
    ModelDef M (n + 1) fun args ↦
      P (args 0).val
        (evalSetTerm t₁ (fun a ↦ (v a).val) (fun i ↦ (args i.succ).val))
        (evalSetTerm t₂ (fun a ↦ (v a).val) (fun i ↦ (args i.succ).val)) := by
  have hswap : ModelDef M (n + 3) fun ys ↦ P (ys 2).val (ys 0).val (ys 1).val :=
    hP.relabel ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
  have h1 := mDef_substTerm (n := n + 1) v (t₁.relabel (Sum.map id Fin.succ)) hswap
  have h2 : ModelDef M (n + 2) fun ys ↦
      P (ys 1).val (evalSetTermM v (fun i ↦ ys i.succ.succ) t₁).val (ys 0).val := by
    refine ModelDef.congr (fun ys ↦ ?_) h1
    have ht : evalSetTermM v (fun i ↦ ys i.succ) (t₁.relabel (Sum.map id Fin.succ)) =
        evalSetTermM v (fun i ↦ ys i.succ.succ) t₁ := by
      cases t₁ with
      | var x => cases x <;> rfl
      | func f _ => exact Empty.elim f
    simp [ht]
  refine ModelDef.congr (fun args ↦ ?_) (mDef_substTerm v t₂ h2)
  simp only [evalSetTermM_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- **Definability Lemma (parameterized)**: for any `M.IsZFModel`, `pSet, leSet ∈ M`, arbitrary
parameter type `α`, name map `v : α → M`, and `φ : Language.set.BoundedFormula α n`, the forcing
relation `PfaForces M pSet leSet` is first-order definable with parameters in `M`. -/
theorem mDef_forces {M : ZFClass.{u}} (hM : M.IsZFModel) {pSet leSet : ZFSet.{u}}
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) {α : Type*} (v : α → M) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula α n),
      ModelDef M (n + 1) fun args ↦
        PfaForces M pSet leSet (args 0).val φ (fun a ↦ (v a).val) (fun i ↦ (args i.succ).val) := by
  let htr := hM.isTransitiveClass
  intro n φ
  induction φ with
  | falsum => exact ModelDef.of_false
  | equal t₁ t₂ =>
    exact mDef_substPairTerms (P := ForcesEq pSet leSet) v t₁ t₂ (ModelDef.congr (fun zs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
      (((uDef_forcesEq.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩))
  | rel R ts =>
    cases R
    exact mDef_substPairTerms (P := ForcesMem pSet leSet) v (ts 0) (ts 1) (ModelDef.congr
      (fun zs ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
      (((uDef_forcesMem.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩))
  | @imp m φ ψ ihφ ihψ =>
    let rQ : Fin (m + 1) → Fin (m + 2) := Fin.cases 0 (fun i ↦ i.succ.succ)
    have hbody : ModelDef M (m + 2) fun ys ↦
        (ys 0).val ∈ pSet → ZFSet.pair (ys 0).val (ys 1).val ∈ leSet →
          PfaForces M pSet leSet (ys 0).val φ (fun a ↦ (v a).val) (fun i ↦ (ys i.succ.succ).val) →
          PfaForces M pSet leSet (ys 0).val ψ (fun a ↦ (v a).val) (fun i ↦ (ys i.succ.succ).val) :=
      (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
      (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 0 1).imp <|
      (ihφ.relabel rQ).imp (ihψ.relabel rQ)
    refine ModelDef.congr (fun args ↦ ?_)
      ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and (ModelDef.all hbody))
    simp only [pfa_imp, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_congr_right fun _ ↦
      ⟨fun h q hq hqp hφ ↦ h q.val hq hqp hφ,
       fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem hpSet hq⟩ hq hqp hφ⟩
  | @all m φ ih =>
    let rAll : Fin (m + 2) → Fin (m + 2) :=
      Fin.cases (1 : Fin (m + 2)) (Fin.lastCases (0 : Fin (m + 2)) (fun i : Fin m ↦ i.succ.succ))
    have hbody : ModelDef M (m + 2) fun ys ↦
        PfaForces M pSet leSet (ys 1).val φ (fun a ↦ (v a).val)
          (Fin.snoc (fun i : Fin m ↦ (ys i.succ.succ).val) (ys 0).val) := by
      refine ModelDef.congr (fun ys ↦ ?_) (ih.relabel rAll)
      refine iff_of_eq (congrArg (PfaForces M pSet leSet (ys 1).val φ (fun a ↦ (v a).val))
        (funext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]
        dsimp only [rAll, Function.comp_apply]
        rw [Fin.cases_succ, Fin.lastCases_last]
      · simp [rAll, Function.comp_apply]
    refine ModelDef.congr (fun args ↦ ?_)
      ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and (ModelDef.all hbody))
    simp only [pfa_all, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_congr_right fun _ ↦
      ⟨fun h τ ↦ h τ.val τ.property, fun h τ hτ ↦ h ⟨τ, hτ⟩⟩

private def termIdx {k m : ℕ} : Language.set.Term (Fin k ⊕ Fin m) → Fin (3 + k + m)
  | .var (Sum.inl i) => ⟨3 + i.val, by omega⟩
  | .var (Sum.inr j) => ⟨3 + k + j.val, by omega⟩
  | .func f _ => Empty.elim f

private lemma evalSetTerm_termIdx {M : ZFClass.{u}} {k m : ℕ}
    (args : Fin (3 + k + m) → M) (t : Language.set.Term (Fin k ⊕ Fin m)) :
    evalSetTerm t (fun i ↦ (args ⟨3 + i.val, by omega⟩).val)
      (fun j ↦ (args ⟨3 + k + j.val, by omega⟩).val) = (args (termIdx t)).val := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact Empty.elim f

private lemma vecCons_val_of_pos {β : Type*} {n : ℕ} (x : β) (xs : Fin n → β)
    {j : ℕ} (hj : j < n + 1) (hpos : 0 < j) :
    Matrix.vecCons x xs ⟨j, hj⟩ = xs ⟨j - 1, by omega⟩ := by
  have h : (⟨j, hj⟩ : Fin (n + 1)) = (⟨j - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
  rw [h, Matrix.cons_val_succ]

private lemma vecCons_val_add4 {β : Type*} {k m : ℕ} (q : β) (args : Fin (3 + k + m) → β)
    (i : Fin k) :
    Matrix.vecCons q args ⟨4 + i.val, by omega⟩ = args ⟨3 + i.val, by omega⟩ := by
  rw [vecCons_val_of_pos q args _ (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma vecCons_val_add4k {β : Type*} {k m : ℕ} (q : β) (args : Fin (3 + k + m) → β)
    (j : Fin m) :
    Matrix.vecCons q args ⟨4 + k + j.val, by omega⟩ = args ⟨3 + k + j.val, by omega⟩ := by
  rw [vecCons_val_of_pos q args _ (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma uDef_forces_relabelQ {k m : ℕ} {φ : Language.set.BoundedFormula (Fin k) m}
    (ih : UniformDef IsZFModel.{u} (3 + k + m) fun M args ↦
      PfaForces M (args ⟨0, by omega⟩).val (args ⟨1, by omega⟩).val (args ⟨2, by omega⟩).val φ
        (fun i ↦ (args ⟨3 + i.val, by omega⟩).val)
        (fun j ↦ (args ⟨3 + k + j.val, by omega⟩).val)) :
    UniformDef IsZFModel.{u} (3 + k + m + 1) fun M ys ↦
      PfaForces M (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys 0).val φ
        (fun i ↦ (ys ⟨4 + i.val, by omega⟩).val)
        (fun j ↦ (ys ⟨4 + k + j.val, by omega⟩).val) := by
  let rQ : Fin (3 + k + m) → Fin (3 + k + m + 1) := fun i ↦ if i.val = 2 then 0 else i.succ
  refine UniformDef.congr (fun _ _ ys ↦ ?_) (ih.relabel rQ)
  simp only [Function.comp_apply, rQ]
  have hv : (fun i : Fin k ↦ (ys (if 3 + i.val = 2 then 0 else
      (⟨3 + i.val, by omega⟩ : Fin _).succ)).val) = fun i ↦ (ys ⟨4 + i.val, by omega⟩).val :=
    funext fun i ↦ by
      have hi : 3 + i.val ≠ 2 := by omega
      simp only [hi, ↓reduceIte]
      exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))
  have hxs : (fun j : Fin m ↦ (ys (if 3 + k + j.val = 2 then 0 else
      (⟨3 + k + j.val, by omega⟩ : Fin _).succ)).val) =
          fun j ↦ (ys ⟨4 + k + j.val, by omega⟩).val :=
    funext fun j ↦ by
      have hj : 3 + k + j.val ≠ 2 := by omega
      simp only [hj, ↓reduceIte]
      exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))
  rw [hv, hxs]; rfl

/-- **Uniform Definability Lemma**: for every fixed `Language.set` bounded formula `φ`, the
forcing relation `PfaForces` (as a predicate of `pSet, leSet, p` and all free/bound name parameters)
is uniformly parameter-free definable across all transitive `ZF`-models. -/
theorem uDef_forces {k m : ℕ} (φ : Language.set.BoundedFormula (Fin k) m) :
    UniformDef IsZFModel.{u} (3 + k + m) fun M args ↦
      PfaForces M (args ⟨0, by omega⟩).val (args ⟨1, by omega⟩).val (args ⟨2, by omega⟩).val φ
        (fun i ↦ (args ⟨3 + i.val, by omega⟩).val)
        (fun j ↦ (args ⟨3 + k + j.val, by omega⟩).val) := by
  induction φ with
  | falsum => exact UniformDef.of_false
  | equal t₁ t₂ =>
    refine UniformDef.congr (fun _ _ args ↦ ?_)
      (uDef_forcesEq.relabel ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        termIdx t₁, termIdx t₂])
    simp only [pfa_equal, evalSetTerm_termIdx, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  | rel R ts =>
    cases R
    refine UniformDef.congr (fun _ _ args ↦ ?_)
      (uDef_forcesMem.relabel ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        termIdx (ts 0), termIdx (ts 1)])
    simp only [forces_mem, evalSetTerm_termIdx, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  | @imp m φ ψ ihφ ihψ =>
    have hbody : UniformDef IsZFModel.{u} (3 + k + m + 1) fun M ys ↦
        (ys 0).val ∈ (ys ⟨1, by omega⟩).val →
        ZFSet.pair (ys 0).val (ys ⟨3, by omega⟩).val ∈ (ys ⟨2, by omega⟩).val →
        PfaForces M (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys 0).val φ
          (fun i ↦ (ys ⟨4 + i.val, by omega⟩).val) (fun j ↦ (ys ⟨4 + k + j.val, by omega⟩).val) →
        PfaForces M (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys 0).val ψ
          (fun i ↦ (ys ⟨4 + i.val, by omega⟩).val) (fun j ↦ (ys ⟨4 + k + j.val, by omega⟩).val) :=
      (UniformDef.of_mem 0 ⟨1, by omega⟩).imp <|
      ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel
        ![0, ⟨3, by omega⟩, ⟨2, by omega⟩]).imp <|
      (uDef_forces_relabelQ ihφ).imp (uDef_forces_relabelQ ihψ)
    refine UniformDef.congr (fun M hM args ↦ ?_)
      ((UniformDef.of_mem ⟨2, by omega⟩ ⟨0, by omega⟩).and (UniformDef.all hbody))
    simp only [pfa_imp, Matrix.cons_val_zero, vecCons_val_add4, vecCons_val_add4k]
    exact and_congr_right fun _ ↦
      ⟨fun h q hq hqp hφ ↦ h q.val hq hqp hφ,
       fun h q hq hqp hφ ↦ h ⟨q, hM.isTransitiveClass.mem_of_mem (args ⟨0, by omega⟩).property hq⟩
         hq hqp hφ⟩
  | @all m φ ih =>
    let rAll : Fin (3 + k + (m + 1)) → Fin (3 + k + m + 1) :=
      fun i ↦ if h : i.val < 3 + k + m then ⟨i.val + 1, by omega⟩ else 0
    have hbody : UniformDef IsZFModel.{u} (3 + k + m + 1) fun M ys ↦
        PfaForces M (ys ⟨1, by omega⟩).val (ys ⟨2, by omega⟩).val (ys ⟨3, by omega⟩).val φ
          (fun i ↦ (ys ⟨4 + i.val, by omega⟩).val)
          (Fin.snoc (fun j : Fin m ↦ (ys ⟨4 + k + j.val, by omega⟩).val) (ys 0).val) := by
      refine UniformDef.congr (fun _ _ ys ↦ ?_) (ih.relabel rAll)
      simp only [Function.comp_apply, rAll]
      have h0 : 0 < 3 + k + m := by omega
      have h1 : 1 < 3 + k + m := by omega
      have h2 : 2 < 3 + k + m := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      have hv : (fun i : Fin k ↦ (ys (if h : 3 + i.val < 3 + k + m then
          ⟨3 + i.val + 1, by omega⟩ else 0)).val) =
              fun i : Fin k ↦ (ys ⟨4 + i.val, by omega⟩).val :=
        funext fun i ↦ by
          have hi : 3 + i.val < 3 + k + m := by omega
          simp only [hi, ↓reduceDIte]
          exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by dsimp only; omega))
      have hxs : (fun j : Fin (m + 1) ↦ (ys (if h : 3 + k + j.val < 3 + k + m then
          ⟨3 + k + j.val + 1, by omega⟩ else 0)).val) =
          Fin.snoc (fun j : Fin m ↦ (ys ⟨4 + k + j.val, by omega⟩).val) (ys 0).val :=
        funext fun j ↦ Fin.lastCases
          (by simp)
          (fun i ↦ by
            have hi : 3 + k + i.castSucc.val < 3 + k + m := by simp
            simp only [hi, ↓reduceDIte, Fin.snoc_castSucc]
            exact congrArg (fun idx ↦ (ys idx).val) (Fin.ext (by simp; omega))) j
      rw [hv, hxs]
    refine UniformDef.congr (fun _ _ args ↦ ?_)
      ((UniformDef.of_mem ⟨2, by omega⟩ ⟨0, by omega⟩).and (UniformDef.all hbody))
    simp only [pfa_all, Matrix.cons_val_zero, vecCons_val_add4, vecCons_val_add4k]
    exact and_congr_right fun _ ↦
      ⟨fun h τ ↦ h τ.val τ.property, fun h τ hτ ↦ h ⟨τ, hτ⟩⟩

/-- Uniform definability of `PfaForces` for a `Language.set.Formula (Fin k)` (`m = 0`). -/
theorem uDef_forces_formula {k : ℕ} (φ : Language.set.Formula (Fin k)) :
    UniformDef IsZFModel.{u} (3 + k) fun M args ↦
      PfaForces M (args ⟨0, by omega⟩).val (args ⟨1, by omega⟩).val (args ⟨2, by omega⟩).val φ
        (fun i ↦ (args ⟨3 + i.val, by omega⟩).val) default :=
  UniformDef.congr (fun _ _ _ ↦ iff_of_eq (congrArg
      (PfaForces _ _ _ _ φ _) (Subsingleton.elim _ _)))
    (uDef_forces (m := 0) φ)

private lemma mDef_fixTail {M : ZFClass.{u}} :
    ∀ {k : ℕ} (f : Fin k → M) {R : (Fin (k + 1) → M) → Prop},
      ModelDef M (k + 1) R → ModelDef M 1 (fun ys ↦ R (Fin.cases (ys 0) f))
  | 0, f, R, hR =>
    ModelDef.congr (fun ys ↦ iff_of_eq (congrArg R (funext fun j ↦
      Fin.cases rfl (fun i ↦ Fin.elim0 i) j))) hR
  | k + 1, f, R, hR => by
    have hstep := mDef_fixTail (fun i : Fin k ↦ f i.succ)
      (R := fun zs ↦ R (Fin.cases (zs 0) (Fin.cases (f 0) (fun i ↦ zs i.succ))))
      (ModelDef.congr (fun zs ↦ iff_of_eq (congrArg R (funext fun j ↦
        Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j)))
        ((hR.relabel (Fin.cases 1 (Fin.cases 0 (fun i ↦ i.succ.succ)))).fix (f 0)))
    exact ModelDef.congr (fun ys ↦ iff_of_eq (congrArg R (funext fun j ↦
      Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j))) hstep

private lemma mDef_fixTailSnoc {M : ZFClass.{u}} :
    ∀ {k : ℕ} (f : Fin k → M) {R : (Fin (k + 2) → M) → Prop},
      ModelDef M (k + 2) R →
      ModelDef M 2 (fun ys ↦ R (Fin.cases (ys 0) (Fin.snoc f (ys 1))))
  | 0, f, R, hR =>
    ModelDef.congr (fun ys ↦ iff_of_eq (congrArg R (funext fun j ↦
      Fin.cases rfl (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl) j))) hR
  | k + 1, f, R, hR => by
    have hstep := mDef_fixTailSnoc (fun i : Fin k ↦ f i.succ)
      (R := fun zs ↦ R (Fin.cases (zs 0) (Fin.cases (f 0) (fun i ↦ zs i.succ))))
      (ModelDef.congr (fun zs ↦ iff_of_eq (congrArg R (funext fun j ↦
        Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j)))
        ((hR.relabel (Fin.cases 1 (Fin.cases 0 (fun i ↦ i.succ.succ)))).fix (f 0)))
    refine ModelDef.congr (fun ys ↦ iff_of_eq (congrArg R (funext fun j ↦ ?_))) hstep
    refine Fin.cases rfl (fun i ↦ ?_) j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · change f 0 = (Fin.snoc (α := fun _ ↦ M) f (ys 1)) (Fin.castSucc 0)
      rw [Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun i'' ↦ ?_) i'
      · simp only [Fin.cases_succ]
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · simp only [Fin.cases_succ]
        have hidx : i''.castSucc.succ = i''.succ.castSucc := rfl
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc]

private noncomputable def nameValExt {M : ZFClass.{u}} (G : Set ZFSet.{u}) (x : M) :
    M.genericExtension G :=
  ⟨ZFSet.nameVal G x.val, ⟨x.val, x.property, rfl⟩⟩

private lemma realize_evalSetTerm {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    {α : Type*} {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t.realize (Sum.elim (fun a ↦ nameValExt G (v a)) (fun i ↦ nameValExt G (xs i)))).val =
    ZFSet.nameVal G (evalSetTerm t (fun a ↦ (v a).val) (fun i ↦ (xs i).val)) := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact Empty.elim f

private lemma nameValExt_snoc {M : ZFClass.{u}} (G : Set ZFSet.{u}) {m : ℕ}
    (xs : Fin m → M) (τ : M) :
    Fin.snoc (α := fun _ ↦ M.genericExtension G) (fun i ↦ nameValExt G (xs i)) (nameValExt G τ) =
      fun i ↦ nameValExt G (Fin.snoc (α := fun _ ↦ M) xs τ i) :=
  funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j

/-- **Truth Lemma** for Cohen forcing over an arbitrary transitive `ZF`-model `M`:
for every `M`-generic filter `G`, every `Language.set` bounded formula `φ`, and all `M`-name
assignments `v, xs`, `M[G] ⊨ φ(val_G(v), val_G(xs))` iff some `p ∈ G` forces `φ(v, xs)`. -/
theorem pfa_truth_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {α : Type*} (v : α → M) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula α n) (xs : Fin n → M),
      φ.Realize
        (fun a ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val,
            (v a).property, rfl⟩⟩ : M.genericExtension G))
        (fun i ↦ (⟨ZFSet.nameVal G (xs i).val, ⟨(xs i).val,
            (xs i).property, rfl⟩⟩ : M.genericExtension G)) ↔
      ∃ p ∈ G, PfaForces M pSet leSet p φ (fun a ↦ (v a).val) (fun i ↦ (xs i).val) := by
  let htr := hM.isTransitiveClass
  intro n φ
  induction φ with
  | falsum =>
    intro xs
    exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | equal t₁ t₂ =>
    intro xs
    change (Term.realize (Sum.elim (fun a ↦ nameValExt G (v a)) (fun i ↦ nameValExt G (xs i)))
      t₁ = Term.realize (Sum.elim (fun a ↦ nameValExt G (v a)) (fun i ↦ nameValExt G (xs i)))
      t₂) ↔ _
    rw [Subtype.ext_iff, realize_evalSetTerm, realize_evalSetTerm,
      pfaEq_truth_iff hM hP hpSet hleSet hG
        (evalSetTermM_val v xs t₁ ▸ (evalSetTermM v xs t₁).property)
        (evalSetTermM_val v xs t₂ ▸ (evalSetTermM v xs t₂).property)]
    rfl
  | rel R ts =>
    intro xs
    cases R
    change (Term.realize (Sum.elim (fun a ↦ nameValExt G (v a)) (fun i ↦ nameValExt G (xs i)))
      (ts 0)).val ∈ (Term.realize (Sum.elim (fun a ↦ nameValExt G (v a))
      (fun i ↦ nameValExt G (xs i))) (ts 1)).val ↔ _
    rw [realize_evalSetTerm, realize_evalSetTerm,
      pfaMem_truth_iff hM hP hpSet hleSet hG
        (evalSetTermM_val v xs (ts 0) ▸ (evalSetTermM v xs (ts 0)).property)
        (evalSetTermM_val v xs (ts 1) ▸ (evalSetTermM v xs (ts 1)).property)]
    rfl
  | @imp m φ ψ ihφ ihψ =>
    intro xs
    rw [BoundedFormula.realize_imp, ihφ xs, ihψ xs]
    constructor
    · intro himp
      let D := pSet.sep fun q ↦
        PfaForces M pSet leSet q (φ.imp ψ) (fun a ↦ (v a).val) (fun i ↦ (xs i).val) ∨
        (PfaForces M pSet leSet q φ (fun a ↦ (v a).val) (fun i ↦ (xs i).val) ∧
          ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
            ¬ PfaForces M pSet leSet r ψ (fun a ↦ (v a).val) (fun i ↦ (xs i).val))
      have hDM : D ∈ M := by
        have hMφ : ModelDef M 1 fun ys ↦
            PfaForces M pSet leSet (ys 0).val φ (fun a ↦ (v a).val) (fun i ↦ (xs i).val) :=
          ModelDef.congr (fun ys ↦ by simp)
            (mDef_fixTail xs (mDef_forces hM hpSet hleSet v φ))
        have hMψ : ModelDef M 1 fun ys ↦
            PfaForces M pSet leSet (ys 0).val ψ (fun a ↦ (v a).val) (fun i ↦ (xs i).val) :=
          ModelDef.congr (fun ys ↦ by simp)
            (mDef_fixTail xs (mDef_forces hM hpSet hleSet v ψ))
        have hMimp : ModelDef M 1 fun ys ↦
            PfaForces M pSet leSet (ys 0).val (φ.imp ψ) (fun a ↦ (v a).val) (fun i ↦ (xs i).val) :=
          ModelDef.congr (fun ys ↦ by
            simp only [pfa_imp, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact and_congr_right fun _ ↦
              ⟨fun h q hq hqp hφ ↦ h q.val hq hqp hφ,
               fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem hpSet hq⟩ hq hqp hφ⟩) <|
            (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
            ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
              (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 0 1).imp <|
              (hMφ.relabel ![0]).imp (hMψ.relabel ![0]))
        have hMnot : ModelDef M 1 fun ys ↦
            ∀ r ∈ pSet, ZFSet.pair r (ys 0).val ∈ leSet →
              ¬ PfaForces M pSet leSet r ψ (fun a ↦ (v a).val) (fun i ↦ (xs i).val) :=
          ModelDef.congr (fun ys ↦ by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨fun h r hr hrq ↦ h r.val hr hrq,
              fun h r hr hrq ↦ h ⟨r, htr.mem_of_mem hpSet hr⟩ hr hrq⟩) <|
            ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
              (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 0 1).imp (hMψ.relabel ![0]).not)
        exact (hMimp.or (hMφ.and hMnot)).sep_mem htr hM.satisfiesComprehension hpSet
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
        by_cases h1 : PfaForces M pSet leSet q (φ.imp ψ) (fun a ↦ (v a).val) (fun i ↦ (xs i).val)
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl h1⟩, hP.2.2.1 q hq⟩
        · rw [pfa_imp] at h1
          push Not at h1
          obtain ⟨q₁, hq₁, hq₁q, hq₁φ, hnotψ⟩ := h1 hq
          have hno : ∃ q₂ ∈ pSet, ZFSet.pair q₂ q₁ ∈ leSet ∧
              ∀ r ∈ pSet, ZFSet.pair r q₂ ∈ leSet →
                ¬ PfaForces M pSet leSet r ψ (fun a ↦ (v a).val) (fun i ↦ (xs i).val) := by
            by_contra! hall
            exact hnotψ (forces_of_dense hP hq₁ hall)
          obtain ⟨q₂, hq₂, hq₂q₁, hq₂no⟩ := hno
          exact ⟨q₂, ZFSet.mem_sep.mpr ⟨hq₂, .inr ⟨hq₁φ.mono hP hq₂ hq₂q₁, hq₂no⟩⟩,
            hP.2.2.2.1 q₂ hq₂ q₁ hq₁ q hq hq₂q₁ hq₁q⟩
      obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      obtain ⟨_, h1 | ⟨hqφ, hqno⟩⟩ := ZFSet.mem_sep.mp hqD
      · exact ⟨q, hqG, h1⟩
      · exfalso
        obtain ⟨s, hsG, hsψ⟩ := himp ⟨q, hqG, hqφ⟩
        obtain ⟨r, hrG, hrq, hrs⟩ := hG.2.2.2.1 q hqG s hsG
        exact hqno r (hG.1 r hrG) hrq (hsψ.mono hP (hG.1 r hrG) hrs)
    · rintro ⟨p, hpG, hpimp⟩ ⟨q, hqG, hqφ⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      have hr : r ∈ pSet := hG.1 r hrG
      exact ⟨r, hrG, hpimp.2 r hr hrp (hqφ.mono hP hr hrq)⟩
  | @all m φ ih =>
    intro xs
    rw [BoundedFormula.realize_all]
    constructor
    · intro hall
      let D := pSet.sep fun q ↦
        PfaForces M pSet leSet q φ.all (fun a ↦ (v a).val) (fun i ↦ (xs i).val) ∨
        ∃ τ ∈ M, ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
          ¬ PfaForces M pSet leSet r φ (fun a ↦ (v a).val) (Fin.snoc (fun i ↦ (xs i).val) τ)
      have hDM : D ∈ M := by
        have hMφ2 : ModelDef M 2 fun ys ↦
            PfaForces M pSet leSet (ys 0).val φ (fun a ↦ (v a).val)
              (Fin.snoc (fun i ↦ (xs i).val) (ys 1).val) := by
          refine ModelDef.congr (fun ys ↦ ?_)
            (mDef_fixTailSnoc xs (mDef_forces hM hpSet hleSet v φ))
          refine iff_of_eq (congrArg (PfaForces M pSet leSet (ys 0).val φ (fun a ↦ (v a).val))
            (funext fun j ↦ ?_))
          simp only [Fin.cases_succ]
          exact Fin.lastCases (by simp) (fun i ↦ by simp) j
        have hMall : ModelDef M 1 fun ys ↦
            PfaForces M pSet leSet (ys 0).val φ.all (fun a ↦ (v a).val) (fun i ↦ (xs i).val) :=
          ModelDef.congr (fun ys ↦ by
            simp only [pfa_all]
            exact and_congr_right fun _ ↦ ⟨fun h τ ↦ h τ.val τ.property, fun h τ hτ ↦ h ⟨τ, hτ⟩⟩) <|
            (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and
              (ModelDef.all (hMφ2.relabel ![1, 0]))
        have hMno : ModelDef M 1 fun ys ↦
            ∃ τ : M, ∀ r : M, r.val ∈ pSet → ZFSet.pair r.val (ys 0).val ∈ leSet →
              ¬ PfaForces M pSet leSet r.val φ (fun a ↦ (v a).val)
                (Fin.snoc (fun i ↦ (xs i).val) τ.val) :=
          ModelDef.congr (fun ys ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            ModelDef.ex (ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
              (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 0 2).imp (hMφ2.relabel ![0, 1]).not))
        refine (ModelDef.congr (fun ys ↦ or_congr_right
          ⟨fun ⟨τ, hτ, hno⟩ ↦ ⟨⟨τ, hτ⟩, fun r hr hrq ↦ hno r.val hr hrq⟩,
           fun ⟨τ, hno⟩ ↦ ⟨τ.val, τ.property, fun r hr hrq ↦
             hno ⟨r, htr.mem_of_mem hpSet hr⟩ hr hrq⟩⟩) (hMall.or hMno)).sep_mem
          htr hM.satisfiesComprehension hpSet
      have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
        by_cases h1 : PfaForces M pSet leSet q φ.all (fun a ↦ (v a).val) (fun i ↦ (xs i).val)
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl h1⟩, hP.2.2.1 q hq⟩
        · rw [pfa_all] at h1
          push Not at h1
          obtain ⟨τ, hτ, hnot⟩ := h1 hq
          have hno : ∃ q₁ ∈ pSet, ZFSet.pair q₁ q ∈ leSet ∧
              ∀ r ∈ pSet, ZFSet.pair r q₁ ∈ leSet →
                ¬ PfaForces M pSet leSet r φ (fun a ↦ (v a).val) (Fin.snoc (fun i ↦
                    (xs i).val) τ) := by
            by_contra! hcont
            exact hnot (forces_of_dense hP hq hcont)
          obtain ⟨q₁, hq₁, hq₁q, hq₁no⟩ := hno
          exact ⟨q₁, ZFSet.mem_sep.mpr ⟨hq₁, .inr ⟨τ, hτ, hq₁no⟩⟩, hq₁q⟩
      obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      obtain ⟨_, h1 | ⟨τ, hτ, hqno⟩⟩ := ZFSet.mem_sep.mp hqD
      · exact ⟨q, hqG, h1⟩
      · exfalso
        have hreal : φ.Realize (fun a ↦ nameValExt G (v a))
            (Fin.snoc (fun i ↦ nameValExt G (xs i)) (nameValExt G ⟨τ, hτ⟩)) :=
          hall (nameValExt G ⟨τ, hτ⟩)
        rw [nameValExt_snoc] at hreal
        obtain ⟨s, hsG, hsφ⟩ := (ih (Fin.snoc xs ⟨τ, hτ⟩)).mp hreal
        obtain ⟨r, hrG, hrq, hrs⟩ := hG.2.2.2.1 q hqG s hsG
        have hsnoc' : (fun i ↦ (Fin.snoc (α := fun _ ↦ M) xs ⟨τ, hτ⟩ i).val) =
            Fin.snoc (fun i ↦ (xs i).val) τ :=
          funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
        exact hqno r (hG.1 r hrG) hrq (hsnoc' ▸ hsφ.mono hP (hG.1 r hrG) hrs)
    · rintro ⟨p, hpG, hpall⟩ y
      obtain ⟨τ, hτ, hyEq⟩ := y.property
      have hy : y = nameValExt G ⟨τ, hτ⟩ := Subtype.ext hyEq.symm
      rw [hy]
      change φ.Realize (fun a ↦ nameValExt G (v a))
        (Fin.snoc (fun i ↦ nameValExt G (xs i)) (nameValExt G ⟨τ, hτ⟩))
      rw [nameValExt_snoc]
      have hsnoc' : (fun i ↦ (Fin.snoc (α := fun _ ↦ M) xs ⟨τ, hτ⟩ i).val) =
          Fin.snoc (fun i ↦ (xs i).val) τ :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
      exact (ih (Fin.snoc xs ⟨τ, hτ⟩)).mpr ⟨p, hpG, hsnoc'.symm ▸ hpall.2 τ hτ⟩

/-- **Truth Lemma for `Formula`**: specialization of `pfa_truth_iff` to `n = 0`. -/
theorem forces_formula_truth_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {α : Type*} (v : α → M) (φ : Language.set.Formula α) :
    φ.Realize (fun a ↦ (⟨ZFSet.nameVal G (v a).val, ⟨(v a).val, (v a).property, rfl⟩⟩ :
        M.genericExtension G)) ↔
      ∃ p ∈ G, PfaForces M pSet leSet p φ (fun a ↦ (v a).val) default := by
  have h := pfa_truth_iff hM hP hpSet hleSet hG v φ default
  have hdef : (fun i : Fin 0 ↦ (⟨ZFSet.nameVal G ((default : Fin 0 → M) i).val,
      ⟨((default : Fin 0 → M) i).val, ((default : Fin 0 →
          M) i).property, rfl⟩⟩ : M.genericExtension G)) =
      default := Subsingleton.elim _ _
  have hdef2 : (fun i : Fin 0 ↦ ((default : Fin 0 → M) i).val) = default := Subsingleton.elim _ _
  rw [hdef, hdef2] at h
  exact h

end GeneralForcing

end ZFClass
