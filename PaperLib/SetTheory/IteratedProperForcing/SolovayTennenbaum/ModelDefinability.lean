module

public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.ForcingAxioms
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Supercompact

/-!
# First-Order Definability and Set Operations in Transitive ZF Models

Metamathematical definability calculus and internal set-theoretic operations (in Lean with standard
axioms) inside arbitrary transitive $\mathrm{ZF}$-model classes `M : ZFClass.{u}` (without assuming
`M` contains all ambient ordinals):

1. **First-order definability (`ZFClass.StDef`)**: closure under Boolean connectives, quantifiers,
   parameter specialization, relabeling, bounded formulas, Comprehension (`StDef.sep_mem`), and
   Replacement (`StDef.replacement`).
2. **Set-theoretic operations and definable relations**: domains, ranges, restrictions,
   compositions, inverses, identity maps, partial functions, internal powersets, and function
   spaces, together with `StDef` witnesses for all basic ZF relations and forcing posets.
3. **Basic `ZF`-model closure**: membership of `ω`, bounded ordinals, domains, ranges,
   restrictions, compositions, inverses, identity maps, internal powersets, and function spaces.

## Main declarations

- `ZFClass.StDef`, `ZFClass.StDef.sep_mem`, `ZFClass.StDef.replacement`,
  `ZFClass.StDef.of_boundedFormula`.
- `ZFSet.dom`, `ZFSet.ran`, `ZFSet.funcRestrict`, `ZFSet.funcComp`, `ZFSet.funcInv`,
  `ZFSet.funcId`, `ZFSet.IsPartialFunc`, `ZFClass.powersetIn`, `ZFClass.funcSpaceIn`.
- `ZFClass.IsZFModel.funcSpaceIn_mem`, `ZFClass.IsZFModel.powersetIn_mem`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### 1. First-Order Definability Calculus (`ZFClass.StDef`) -/

namespace ZFClass

private abbrev fvar {α : Type*} (a : α) : Language.set.Term (α ⊕ Fin 0) := Term.var (Sum.inl a)

private def bindHead {α : Type*} {n : ℕ} (φ : Language.set.Formula (α ⊕ Fin (n + 1))) :
    Language.set.BoundedFormula (α ⊕ Fin n) 1 :=
  BoundedFormula.relabel
    (Sum.elim (Sum.inl ∘ Sum.inl) (Fin.cases (Sum.inr 0) (fun i ↦ Sum.inl (Sum.inr i)))) φ

private lemma realize_bindHead {α M : Type*} [Language.set.Structure M] {n : ℕ}
    (φ : Language.set.Formula (α ⊕ Fin (n + 1))) (env : α → M) (xs : Fin n → M) (a : M) :
    (bindHead φ).Realize (Sum.elim env xs) ![a] ↔
      φ.Realize (Sum.elim env (Matrix.vecCons a xs)) := by
  rw [bindHead, BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
    show (![a] ∘ Fin.natAdd 1 : Fin 0 → M) = default from Subsingleton.elim _ _]
  refine iff_of_eq (congrArg (BoundedFormula.Realize φ · default) (funext fun t ↦ ?_))
  rcases t with _ | i
  · rfl
  · exact Fin.cases rfl (fun _ ↦ rfl) i

/-- `M.StDef n P` asserts that the `n`-ary predicate `P` on `M` is first-order definable over
`(M, ∈)` with parameters from `M`. -/
def StDef (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs)

theorem isDef_def (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) :
    M.StDef n P =
      (∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs)) := rfl

@[simp]
theorem isDef_iff {M : ZFClass.{u}} {n : ℕ} {P : (Fin n → M) → Prop} :
    M.StDef n P ↔
      ∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs) := Iff.rfl

section IsDefOps

variable {M : ZFClass.{u}} {n : ℕ} {P Q : (Fin n → M) → Prop}

theorem StDef.congr (h : ∀ xs, P xs ↔ Q xs) (hQ : M.StDef n Q) : M.StDef n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun xs ↦ (h xs).trans (hφ xs)⟩

theorem StDef.relabel {m : ℕ} (f : Fin m → Fin n) {R : (Fin m → M) → Prop}
    (hR : M.StDef m R) : M.StDef n (fun xs ↦ R (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.relabel (Sum.map id f), fun xs ↦ (hφ (xs ∘ f)).trans <| by
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun t ↦ by rcases t with _ | _ <;> rfl))⟩

theorem StDef.of_true : M.StDef n (fun _ ↦ True) :=
  ⟨⊤, fun _ ↦ by simp⟩

theorem StDef.of_false : M.StDef n (fun _ ↦ False) :=
  ⟨⊥, fun _ ↦ by simp⟩

theorem StDef.of_eq (i j : Fin n) : M.StDef n (fun xs ↦ xs i = xs j) :=
  ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inr j)), fun _ ↦ by simp⟩

theorem StDef.of_mem (i j : Fin n) : M.StDef n (fun xs ↦ (xs i).val ∈ (xs j).val) :=
  ⟨(fvar (Sum.inr i)).bdMem (fvar (Sum.inr j)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem StDef.of_const_eq (i : Fin n) (c : M) : M.StDef n (fun xs ↦ xs i = c) :=
  ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inl c)), fun _ ↦ by simp⟩

theorem StDef.of_mem_const (i : Fin n) (c : M) : M.StDef n (fun xs ↦ (xs i).val ∈ c.val) :=
  ⟨(fvar (Sum.inr i)).bdMem (fvar (Sum.inl c)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem StDef.of_const_mem (c : M) (i : Fin n) : M.StDef n (fun xs ↦ c.val ∈ (xs i).val) :=
  ⟨(fvar (Sum.inl c)).bdMem (fvar (Sum.inr i)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem StDef.not (h : M.StDef n P) : M.StDef n (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ⟩ := h; ⟨φ.not, fun xs ↦ by simp [hφ xs]⟩

theorem StDef.and (hP : M.StDef n P) (hQ : M.StDef n Q) : M.StDef n (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem StDef.or (hP : M.StDef n P) (hQ : M.StDef n Q) : M.StDef n (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem StDef.imp (hP : M.StDef n P) (hQ : M.StDef n Q) : M.StDef n (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem StDef.iff (hP : M.StDef n P) (hQ : M.StDef n Q) : M.StDef n (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem StDef.ex {R : (Fin (n + 1) → M) → Prop} (hR : M.StDef (n + 1) R) :
    M.StDef n (fun xs ↦ ∃ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHead φ).ex, fun xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ (hφ _).trans <| by
      rw [← realize_bindHead]; exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

theorem StDef.all {R : (Fin (n + 1) → M) → Prop} (hR : M.StDef (n + 1) R) :
    M.StDef n (fun xs ↦ ∀ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHead φ).all, fun xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (hφ _).trans <| by
      rw [← realize_bindHead]; exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

theorem StDef.fix {R : (Fin (n + 1) → M) → Prop} (hR : M.StDef (n + 1) R) (c : M) :
    M.StDef n (fun xs ↦ R (Matrix.vecCons c xs)) :=
  StDef.congr (fun _ ↦ ⟨fun h ↦ ⟨c, rfl, h⟩, fun ⟨_, he, h⟩ ↦ he ▸ h⟩)
    (StDef.ex ((StDef.of_const_eq 0 c).and hR))

/-- Every parameter-free bounded formula of `Language.set` defines an `StDef` predicate on `M`. -/
theorem StDef.of_boundedFormula (φ : Language.set.BoundedFormula Empty n) :
    M.StDef n (fun xs ↦ φ.Realize Empty.elim xs) :=
  ⟨φ.toFormula.relabel (Sum.elim Empty.elim Sum.inr), fun xs ↦ by
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    refine iff_of_eq (congrArg (BoundedFormula.Realize φ · xs) (funext fun e ↦ e.elim))⟩

theorem StDef.sep_mem (hM : M.IsTransitiveClass) (hcomp : M.SatisfiesComprehension)
    {a : ZFSet.{u}} (ha : a ∈ M) {P : ZFSet.{u} → Prop}
    (hP : M.StDef 1 (fun xs ↦ P (xs 0).val)) : a.sep P ∈ M := by
  obtain ⟨φ, hφ⟩ := hP
  have hEq : a.sep P = a.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) := by
    ext z; simp only [ZFSet.mem_sep]
    exact and_congr_right fun hza ↦ let hz := hM.mem_of_mem ha hza
      ⟨fun h ↦ ⟨hz, (hφ ![⟨z, hz⟩]).mp h⟩, fun ⟨_, h⟩ ↦ (hφ ![⟨z, hz⟩]).mpr h⟩
  exact hEq ▸ hcomp a ha φ

theorem StDef.replacement (hrep : M.SatisfiesReplacement) {a : ZFSet.{u}} (ha : a ∈ M)
    {P : M → M → Prop} (hP : M.StDef 2 (fun xs ↦ P (xs 0) (xs 1)))
    (huniq : ∀ x : M, x.val ∈ a → ∃! y : M, P x y) :
    ∃ b ∈ M, ∀ z : ZFSet.{u}, z ∈ b ↔ ∃ hz : z ∈ M, ∃ x : M, x.val ∈ a ∧ P x ⟨z, hz⟩ := by
  obtain ⟨φ, hφ⟩ := hP
  have h1 : ∀ x y : M, P x y ↔ φ.Realize (Sum.elim id ![x, y]) := fun x y ↦ hφ ![x, y]
  obtain ⟨b, hbM, hb⟩ := hrep a ha φ (fun x hx ↦ by simpa only [← h1] using huniq x hx)
  exact ⟨b, hbM, fun z ↦ (hb z).trans (exists_congr fun hz ↦ exists_congr fun x ↦
    and_congr_right fun _ ↦ (h1 x ⟨z, hz⟩).symm)⟩

end IsDefOps

end ZFClass

/-! ### 2. Set-Theoretic Pair, Function, and Relativized Powerset Operations -/

namespace ZFSet

/-- Domain `{a ∈ sUnion (sUnion f) | ∃ b, pair a b ∈ f}` of a set of Kuratowski pairs `f`. -/
def dom (f : ZFSet.{u}) : ZFSet.{u} :=
  f.sUnion.sUnion.sep fun a ↦ ∃ b, pair a b ∈ f

theorem dom_def (f : ZFSet.{u}) :
    f.dom = f.sUnion.sUnion.sep fun a ↦ ∃ b, pair a b ∈ f := rfl

@[simp]
theorem mem_dom_iff {f a : ZFSet.{u}} : a ∈ f.dom ↔ ∃ b, pair a b ∈ f := by
  simp only [dom, mem_sep, and_iff_right_iff_imp]
  rintro ⟨b, h⟩
  exact mem_sUnion.mpr ⟨{a}, mem_sUnion.mpr ⟨pair a b, h, mem_insert _ _⟩, mem_singleton.mpr rfl⟩

/-- Range `{b ∈ sUnion (sUnion f) | ∃ a, pair a b ∈ f}` of a set of Kuratowski pairs `f`. -/
def ran (f : ZFSet.{u}) : ZFSet.{u} :=
  f.sUnion.sUnion.sep fun b ↦ ∃ a, pair a b ∈ f

theorem ran_def (f : ZFSet.{u}) :
    f.ran = f.sUnion.sUnion.sep fun b ↦ ∃ a, pair a b ∈ f := rfl

@[simp]
theorem mem_ran_iff {f b : ZFSet.{u}} : b ∈ f.ran ↔ ∃ a, pair a b ∈ f := by
  simp only [ran, mem_sep, and_iff_right_iff_imp]
  rintro ⟨a, h⟩
  exact mem_sUnion.mpr ⟨{a, b}, mem_sUnion.mpr ⟨pair a b, h,
    mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩, mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩

/-- Restriction `f ↾ d = {p ∈ f | ∃ a ∈ d, ∃ b, p = pair a b}` of a relation `f` to domain `d`. -/
def funcRestrict (f d : ZFSet.{u}) : ZFSet.{u} :=
  f.sep fun p ↦ ∃ a ∈ d, ∃ b, p = pair a b

theorem funcRestrict_def (f d : ZFSet.{u}) :
    funcRestrict f d = f.sep fun p ↦ ∃ a ∈ d, ∃ b, p = pair a b := rfl

@[simp]
theorem mem_funcRestrict_iff {f d p : ZFSet.{u}} :
    p ∈ funcRestrict f d ↔ p ∈ f ∧ ∃ a ∈ d, ∃ b, p = pair a b := mem_sep

theorem pair_mem_funcRestrict_iff {f d a b : ZFSet.{u}} :
    pair a b ∈ funcRestrict f d ↔ pair a b ∈ f ∧ a ∈ d := by
  rw [mem_funcRestrict_iff]
  refine ⟨fun ⟨h, a', ha', b', heq⟩ ↦ ⟨h, (pair_injective heq).1 ▸ ha'⟩,
    fun ⟨h, ha⟩ ↦ ⟨h, a, ha, b, rfl⟩⟩

/-- Composition of Kuratowski-pair graphs `f : A → B` and `g : B → C`. -/
def funcComp (A C f g : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod C).sep fun p ↦ ∃ a b c, p = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g

theorem funcComp_def (A C f g : ZFSet.{u}) :
    funcComp A C f g =
      (A.prod C).sep fun p ↦ ∃ a b c, p = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g := rfl

@[simp]
theorem pair_mem_funcComp_iff {A C f g a c : ZFSet.{u}} :
    pair a c ∈ funcComp A C f g ↔ a ∈ A ∧ c ∈ C ∧ ∃ b, pair a b ∈ f ∧ pair b c ∈ g := by
  simp only [funcComp, mem_sep, pair_mem_prod]
  refine ⟨fun ⟨hac, a', b, c', hpeq, h1, h2⟩ ↦ ?_, fun ⟨ha, hc, b, h1, h2⟩ ↦
    ⟨⟨ha, hc⟩, a, b, c, rfl, h1, h2⟩⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hpeq
  exact ⟨hac.1, hac.2, b, h1, h2⟩

/-- Converse / inverse of a Kuratowski-pair graph `f ⊆ A × B`. -/
def funcInv (B A f : ZFSet.{u}) : ZFSet.{u} :=
  (B.prod A).sep fun p ↦ ∃ b a, p = pair b a ∧ pair a b ∈ f

theorem funcInv_def (B A f : ZFSet.{u}) :
    funcInv B A f = (B.prod A).sep fun p ↦ ∃ b a, p = pair b a ∧ pair a b ∈ f := rfl

@[simp]
theorem pair_mem_funcInv_iff {B A f b a : ZFSet.{u}} :
    pair b a ∈ funcInv B A f ↔ b ∈ B ∧ a ∈ A ∧ pair a b ∈ f := by
  simp only [funcInv, mem_sep, pair_mem_prod]
  refine ⟨fun ⟨hba, b', a', hpeq, h⟩ ↦ ?_, fun ⟨hb, ha, h⟩ ↦ ⟨⟨hb, ha⟩, b, a, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hpeq
  exact ⟨hba.1, hba.2, h⟩

/-- Identity bijection graph on a set `A`. -/
def funcId (A : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep fun p ↦ ∃ a ∈ A, p = pair a a

theorem funcId_def (A : ZFSet.{u}) :
    funcId A = (A.prod A).sep fun p ↦ ∃ a ∈ A, p = pair a a := rfl

@[simp]
theorem pair_mem_funcId_iff {A a b : ZFSet.{u}} :
    pair a b ∈ funcId A ↔ a ∈ A ∧ a = b := by
  simp only [funcId, mem_sep, pair_mem_prod]
  refine ⟨fun ⟨hab, u, _, hpeq⟩ ↦ ?_, fun ⟨ha, hEq⟩ ↦ ⟨⟨ha, hEq ▸ ha⟩, a, ha, by rw [hEq]⟩⟩
  obtain ⟨h1, h2⟩ := pair_injective hpeq
  exact ⟨hab.1, h1.trans h2.symm⟩

theorem isZFBijection_funcId (A : ZFSet.{u}) : IsZFBijection A A (funcId A) :=
  ⟨⟨sep_subset, fun a ha ↦ ⟨a, pair_mem_funcId_iff.mpr ⟨ha, rfl⟩,
      fun _ h ↦ (pair_mem_funcId_iff.mp h).2.symm⟩⟩,
   fun _ _ _ _ _ h1 h2 ↦ (pair_mem_funcId_iff.mp h1).2.trans (pair_mem_funcId_iff.mp h2).2.symm,
   fun b hb ↦ ⟨b, hb, pair_mem_funcId_iff.mpr ⟨hb, rfl⟩⟩⟩

theorem isFunc_funcComp {A B C f g : ZFSet.{u}} (hf : IsFunc A B f) (hg : IsFunc B C g) :
    IsFunc A C (funcComp A C f g) := by
  refine ⟨sep_subset, fun a ha ↦ ?_⟩
  obtain ⟨b, hab, _⟩ := hf.2 a ha
  have hbB := (pair_mem_prod.mp (hf.1 hab)).2
  obtain ⟨c, hbc, _⟩ := hg.2 b hbB
  have hcC := (pair_mem_prod.mp (hg.1 hbc)).2
  refine ⟨c, pair_mem_funcComp_iff.mpr ⟨ha, hcC, b, hab, hbc⟩, fun c' hc' ↦ ?_⟩
  obtain ⟨_, _, b', hab', hb'c'⟩ := pair_mem_funcComp_iff.mp hc'
  have hbb' : b' = b := (hf.2 a ha).unique hab' hab
  exact (hg.2 b hbB).unique (hbb' ▸ hb'c') hbc

theorem isZFInjection_funcComp {A B C f g : ZFSet.{u}}
    (hf : IsZFInjection A B f) (hg : IsZFInjection B C g) :
    IsZFInjection A C (funcComp A C f g) := by
  refine ⟨isFunc_funcComp hf.1 hg.1, fun a₁ ha₁ a₂ ha₂ c h1 h2 ↦ ?_⟩
  obtain ⟨_, _, b₁, hf1, hg1⟩ := pair_mem_funcComp_iff.mp h1
  obtain ⟨_, _, b₂, hf2, hg2⟩ := pair_mem_funcComp_iff.mp h2
  have hb₁ : b₁ ∈ B := (pair_mem_prod.mp (hf.1.1 hf1)).2
  have hb₂ : b₂ ∈ B := (pair_mem_prod.mp (hf.1.1 hf2)).2
  exact hf.2 a₁ ha₁ a₂ ha₂ b₁ hf1 ((hg.2 b₁ hb₁ b₂ hb₂ c hg1 hg2) ▸ hf2)

theorem isZFBijection_funcComp {A B C f g : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hg : IsZFBijection B C g) :
    IsZFBijection A C (funcComp A C f g) :=
  let hi := isZFInjection_funcComp hf.isZFInjection hg.isZFInjection
  ⟨hi.1, hi.2, fun c hc ↦ let ⟨b, hb, hbc⟩ := hg.2.2 c hc; let ⟨a, ha, hab⟩ := hf.2.2 b hb
    ⟨a, ha, pair_mem_funcComp_iff.mpr ⟨ha, hc, b, hab, hbc⟩⟩⟩

theorem isZFBijection_funcInv {A B f : ZFSet.{u}} (hf : IsZFBijection A B f) :
    IsZFBijection B A (funcInv B A f) := by
  refine ⟨⟨sep_subset, fun b hb ↦ ?_⟩, fun b₁ _ b₂ _ a h1 h2 ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, ha, hab⟩ := hf.2.2 b hb
    exact ⟨a, pair_mem_funcInv_iff.mpr ⟨hb, ha, hab⟩, fun a' ha' ↦
      let ⟨_, ha', hab'⟩ := pair_mem_funcInv_iff.mp ha'
      hf.2.1 a' ha' a ha b hab' hab⟩
  · obtain ⟨_, ha, hab₁⟩ := pair_mem_funcInv_iff.mp h1
    obtain ⟨_, _, hab₂⟩ := pair_mem_funcInv_iff.mp h2
    exact (hf.1.2 a ha).unique hab₁ hab₂
  · obtain ⟨b, hab, _⟩ := hf.1.2 a ha
    have hb := (pair_mem_prod.mp (hf.1.1 hab)).2
    exact ⟨b, hb, pair_mem_funcInv_iff.mpr ⟨hb, ha, hab⟩⟩

theorem IsFunc.restrict {A B f d : ZFSet.{u}} (hf : IsFunc A B f) (hd : d ⊆ A) :
    IsFunc d B (funcRestrict f d) :=
  ⟨fun p hp ↦ by
      obtain ⟨hpf, a, ha, b, rfl⟩ := mem_funcRestrict_iff.mp hp
      exact pair_mem_prod.mpr ⟨ha, (pair_mem_prod.mp (hf.1 hpf)).2⟩,
   fun a ha ↦ let ⟨b, hpb, hu⟩ := hf.2 a (hd ha)
      ⟨b, pair_mem_funcRestrict_iff.mpr ⟨hpb, ha⟩, fun c hc ↦
        hu c (pair_mem_funcRestrict_iff.mp hc).1⟩⟩

theorem IsZFInjection.mono_codomain {A B B' f : ZFSet.{u}}
    (hf : IsZFInjection A B f) (hB : B ⊆ B') : IsZFInjection A B' f :=
  ⟨⟨fun _ hp ↦ let ⟨_, ha, _, hb, hEq⟩ := mem_prod.mp (hf.1.1 hp)
      hEq ▸ pair_mem_prod.mpr ⟨ha, hB hb⟩, hf.1.2⟩, hf.2⟩

theorem IsZFInjection.restrict {A B f d : ZFSet.{u}} (hf : IsZFInjection A B f) (hd : d ⊆ A) :
    IsZFInjection d B (funcRestrict f d) :=
  ⟨hf.1.restrict hd, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
    hf.2 a₁ (hd ha₁) a₂ (hd ha₂) b (pair_mem_funcRestrict_iff.mp h1).1
      (pair_mem_funcRestrict_iff.mp h2).1⟩

theorem isFunc_iff_dom {A B f : ZFSet.{u}} (hf : IsFunc A B f) : f.dom = A := by
  ext a; rw [mem_dom_iff]
  exact ⟨fun ⟨b, h⟩ ↦ (pair_mem_prod.mp (hf.1 h)).1, fun ha ↦ let ⟨b, h, _⟩ := hf.2 a ha; ⟨b, h⟩⟩

/-- Predicate asserting that `f` is a partial function (a single-valued set of pairs). -/
def IsPartialFunc (f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a b, p = pair a b) ∧
  ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂

theorem isPartialFunc_def (f : ZFSet.{u}) :
    IsPartialFunc f =
      ((∀ p ∈ f, ∃ a b, p = pair a b) ∧
        ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂) := rfl

@[simp]
theorem isPartialFunc_iff {f : ZFSet.{u}} :
    IsPartialFunc f ↔
      (∀ p ∈ f, ∃ a b, p = pair a b) ∧
      ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂ := Iff.rfl

theorem isPartialFunc_empty : IsPartialFunc (∅ : ZFSet.{u}) :=
  ⟨fun _ h ↦ (notMem_empty _ h).elim, fun _ _ _ h ↦ (notMem_empty _ h).elim⟩

theorem IsFunc.isPartialFunc {A B f : ZFSet.{u}} (hf : IsFunc A B f) : IsPartialFunc f :=
  ⟨fun _ hp ↦ let ⟨a, _, b, _, hEq⟩ := mem_prod.mp (hf.1 hp); ⟨a, b, hEq⟩,
   fun a _ _ h1 h2 ↦ (hf.2 a (pair_mem_prod.mp (hf.1 h1)).1).unique h1 h2⟩

theorem IsPartialFunc.isFunc_dom_ran {f : ZFSet.{u}} (hf : IsPartialFunc f) :
    IsFunc f.dom f.ran f :=
  ⟨fun p hp ↦ let ⟨a, b, hEq⟩ := hf.1 p hp
      hEq ▸ pair_mem_prod.mpr ⟨mem_dom_iff.mpr ⟨b, hEq ▸ hp⟩, mem_ran_iff.mpr ⟨a, hEq ▸ hp⟩⟩,
   fun a ha ↦ let ⟨b, hpb⟩ := mem_dom_iff.mp ha
      ⟨b, hpb, fun c hpc ↦ hf.2 a c b hpc hpb⟩⟩

theorem IsPartialFunc.restrict {f d : ZFSet.{u}} (hf : IsPartialFunc f) :
    IsPartialFunc (funcRestrict f d) :=
  ⟨fun p hp ↦ hf.1 p (mem_funcRestrict_iff.mp hp).1,
   fun a b₁ b₂ h1 h2 ↦ hf.2 a b₁ b₂ (pair_mem_funcRestrict_iff.mp h1).1
     (pair_mem_funcRestrict_iff.mp h2).1⟩

theorem IsPartialFunc.dom_funcRestrict {f d : ZFSet.{u}} (hd : d ⊆ f.dom) :
    (funcRestrict f d).dom = d := by
  ext a
  simp only [mem_dom_iff, pair_mem_funcRestrict_iff]
  exact ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ let ⟨b, hb⟩ := mem_dom_iff.mp (hd ha); ⟨b, hb, ha⟩⟩

theorem IsPartialFunc.insert_mem_iff {f a b : ZFSet.{u}} (hf : IsPartialFunc f)
    (ha : a ∉ f.dom) : IsPartialFunc (insert (pair a b) f) := by
  refine ⟨fun p hp ↦ ?_, fun x y₁ y₂ h1 h2 ↦ ?_⟩
  · rcases mem_insert_iff.mp hp with rfl | hpf
    · exact ⟨a, b, rfl⟩
    · exact hf.1 p hpf
  · rcases mem_insert_iff.mp h1 with h1' | h1' <;> rcases mem_insert_iff.mp h2 with h2' | h2'
    · exact (pair_injective h1').2.trans (pair_injective h2').2.symm
    · exact (ha (mem_dom_iff.mpr ⟨y₂, (pair_injective h1').1 ▸ h2'⟩)).elim
    · exact (ha (mem_dom_iff.mpr ⟨y₁, (pair_injective h2').1 ▸ h1'⟩)).elim
    · exact hf.2 x y₁ y₂ h1' h2'

end ZFSet

namespace ZFClass

/-- Relativized powerset $\mathcal{P}^M(x) = \{y \in M \mid y \subseteq x\}$. -/
def powersetIn (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  x.powerset.sep (· ∈ M)

theorem powersetIn_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    M.powersetIn x = x.powerset.sep (· ∈ M) := rfl

@[simp]
theorem mem_powersetIn_iff {M : ZFClass.{u}} {x y : ZFSet.{u}} :
    y ∈ M.powersetIn x ↔ y ⊆ x ∧ y ∈ M := by
  rw [powersetIn, ZFSet.mem_sep, ZFSet.mem_powerset]

/-- Relativized function space $(B^A)^M = \{f \in M \mid \mathrm{IsFunc}\,A\,B\,f\}$. -/
def funcSpaceIn (M : ZFClass.{u}) (A B : ZFSet.{u}) : ZFSet.{u} :=
  (M.powersetIn (A.prod B)).sep (ZFSet.IsFunc A B)

theorem funcSpaceIn_def (M : ZFClass.{u}) (A B : ZFSet.{u}) :
    M.funcSpaceIn A B = (M.powersetIn (A.prod B)).sep (ZFSet.IsFunc A B) := rfl

@[simp]
theorem mem_funcSpaceIn_iff {M : ZFClass.{u}} {A B f : ZFSet.{u}} :
    f ∈ M.funcSpaceIn A B ↔ f ∈ M ∧ ZFSet.IsFunc A B f := by
  rw [funcSpaceIn, ZFSet.mem_sep, mem_powersetIn_iff]
  exact ⟨fun ⟨⟨_, hfM⟩, hf⟩ ↦ ⟨hfM, hf⟩, fun ⟨hfM, hf⟩ ↦ ⟨⟨hf.1, hfM⟩, hf⟩⟩

theorem pair_left_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)

theorem pair_right_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

/-! ### 3. `StDef` Library for Basic ZF Predicates and Operations -/

section DefLibrary

variable {M : ZFClass.{u}}

theorem isDef_sub (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ (xs 0).val ⊆ (xs 1).val) :=
  StDef.congr (fun xs ↦ ⟨fun h _ ha ↦ h ha, fun h z hz ↦ h ⟨z, hM.mem_of_mem
      (xs 0).property hz⟩ hz⟩)
    (StDef.all ((StDef.of_mem 0 1).imp (StDef.of_mem 0 2)))

theorem isDef_isEmpty (hM : M.IsTransitiveClass) :
    M.StDef 1 (fun xs ↦ (xs 0).val = ∅) :=
  StDef.congr (fun xs ↦
    ⟨fun h a ha ↦ ZFSet.notMem_empty a.val (h ▸ ha),
     fun h ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 0).property hz⟩ hz).elim,
       fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩⟩)
    (StDef.all ((StDef.of_mem 0 1).not))

theorem isDef_isUpair (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = {(xs 0).val, (xs 1).val}) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], by simp [h]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ha
        exact ha.imp Subtype.ext Subtype.ext⟩,
      fun ⟨⟨h0, h1⟩, ha⟩ ↦ ZFSet.ext fun z ↦ by
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
        exact ⟨fun hz ↦ (ha ⟨z, hM.mem_of_mem (xs 2).property hz⟩ hz).imp (congrArg Subtype.val)
            (congrArg Subtype.val), fun h ↦ h.elim (· ▸ h0) (· ▸ h1)⟩⟩)
    (((StDef.of_mem 0 2).and (StDef.of_mem 1 2)).and
      (StDef.all ((StDef.of_mem 0 3).imp ((StDef.of_eq 0 1).or (StDef.of_eq 0 2)))))

theorem isDef_isSingleton (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ (xs 1).val = {(xs 0).val}) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact iff_of_eq (congrArg ((xs 1).val = ·) (by ext; simp)))
    ((isDef_isUpair hM).relabel ![0, 0, 1])

theorem isDef_isPair (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = ZFSet.pair (xs 0).val (xs 1).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨{(xs 0).val}, hM.mem_of_mem (xs 2).property (h ▸ ZFSet.mem_insert _ _)⟩,
      ⟨{(xs 0).val, (xs 1).val}, hM.mem_of_mem (xs 2).property
        (h ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩, ⟨by ext; simp, rfl⟩, h⟩,
      fun ⟨_, _, ⟨hs, hq⟩, hp⟩ ↦ by rw [hp, hs, hq, ZFSet.pair]; congr 1; ext; simp⟩)
    (StDef.ex (StDef.ex (((isDef_isUpair hM).relabel ![2, 2, 1]).and
      ((isDef_isUpair hM).relabel ![2, 3, 0]) |>.and ((isDef_isUpair hM).relabel ![1, 0, 4]))))

theorem isDef_pairMem (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ (xs 2).val) :=
  StDef.congr (fun xs ↦ ⟨fun h ↦ ⟨⟨_, hM.mem_of_mem
      (xs 2).property h⟩, h, rfl⟩, fun ⟨_, hp, e⟩ ↦ e ▸ hp⟩)
    (StDef.ex ((StDef.of_mem 0 3).and ((isDef_isPair hM).relabel ![1, 2, 0])))

theorem stDef_pairMem_const (hM : M.IsTransitiveClass) {n : ℕ}
    (c : M) (i j : Fin n) : M.StDef n (fun xs ↦ ZFSet.pair (xs i).val (xs j).val ∈ c.val) :=
  (((isDef_pairMem hM).relabel ![1, 2, 0]).fix c).relabel ![i, j]

theorem isDef_isInsert (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = insert (xs 0).val (xs 1).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], fun a ha ↦ by simp [h, ha]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff] at ha; exact ha.imp Subtype.ext id⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_insert_iff]
        exact ⟨fun hz ↦ (h2 ⟨z, hM.mem_of_mem (xs 2).property hz⟩ hz).imp (congrArg Subtype.val) id,
          fun h ↦ h.elim (· ▸ h0) fun hz ↦ h1 ⟨z, hM.mem_of_mem (xs 1).property hz⟩ hz⟩⟩)
    (((StDef.of_mem 0 2).and (StDef.all ((StDef.of_mem 0 2).imp (StDef.of_mem 0 3)))).and
      (StDef.all ((StDef.of_mem 0 3).imp ((StDef.of_eq 0 1).or (StDef.of_mem 0 2)))))

theorem isDef_isUnion (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = (xs 0).val ∪ (xs 1).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by simp [h, ZFSet.mem_union], fun h ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_union]
      exact ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 2).property hz⟩).mp hz, fun hz ↦ hz.elim
        (fun h0 ↦ (h ⟨z, hM.mem_of_mem (xs 0).property h0⟩).mpr (.inl h0))
        (fun h1 ↦ (h ⟨z, hM.mem_of_mem (xs 1).property h1⟩).mpr (.inr h1))⟩⟩)
    (StDef.all ((StDef.of_mem 0 3).iff ((StDef.of_mem 0 1).or (StDef.of_mem 0 2))))

theorem isDef_isSUnion (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ (xs 1).val = ZFSet.sUnion (xs 0).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by
        rw [h, ZFSet.mem_sUnion]
        exact ⟨fun ⟨w, hw, haw⟩ ↦ ⟨⟨w, hM.mem_of_mem (xs 0).property hw⟩, hw, haw⟩,
          fun ⟨w, hw, haw⟩ ↦ ⟨w.val, hw, haw⟩⟩,
      fun h ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_sUnion]
        exact ⟨fun hz ↦
            let ⟨w, hw, hzw⟩ := (h ⟨z, hM.mem_of_mem (xs 1).property hz⟩).mp hz; ⟨w.val, hw, hzw⟩,
          fun ⟨w, hw, hzw⟩ ↦ (h ⟨z, hM.mem_of_mem (hM.mem_of_mem (xs 0).property hw) hzw⟩).mpr
            ⟨⟨w, hM.mem_of_mem (xs 0).property hw⟩, hw, hzw⟩⟩⟩)
    (StDef.all ((StDef.of_mem 0 2).iff
      (StDef.ex ((StDef.of_mem 0 2).and (StDef.of_mem 1 0)))))

theorem isDef_isSdiff (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = (xs 0).val \ (xs 1).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by simp [h, ZFSet.mem_sdiff], fun h ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sdiff]
      exact ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 2).property hz⟩).mp hz,
        fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 0).property hz.1⟩).mpr hz⟩⟩)
    (StDef.all ((StDef.of_mem 0 3).iff ((StDef.of_mem 0 1).and (StDef.of_mem 0 2).not)))

theorem isDef_isProd (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = (xs 0).val.prod (xs 1).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun a ha b hb ↦ h ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
      fun ⟨hsub, hsup⟩ ↦ ZFSet.ext fun p ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (h ▸ hp)
      exact ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, hM.mem_of_mem
          (xs 1).property hb⟩, hb, hEq⟩
    · rw [ZFSet.mem_prod]
      exact ⟨fun hp ↦ let ⟨a, ha, b, hb, hEq⟩ := hsub ⟨p, hM.mem_of_mem (xs 2).property hp⟩ hp
          ⟨a.val, ha, b.val, hb, hEq⟩,
        fun ⟨a, ha, b, hb, hEq⟩ ↦ hEq ▸ hsup ⟨a, hM.mem_of_mem (xs 0).property ha⟩ ha
          ⟨b, hM.mem_of_mem (xs 1).property hb⟩ hb⟩)
    ((StDef.all ((StDef.of_mem 0 3).imp (StDef.ex ((StDef.of_mem 0 2).and
      (StDef.ex ((StDef.of_mem 0 4).and ((isDef_isPair hM).relabel ![1, 0, 2]))))))).and
      (StDef.all ((StDef.of_mem 0 1).imp (StDef.all ((StDef.of_mem 0 3).imp
        ((isDef_pairMem hM).relabel ![1, 0, 4]))))))

theorem isDef_isFunc (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ ZFSet.IsFunc (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨hsub, hfun⟩ ↦ ⟨fun p hp ↦ let ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (hsub hp)
        ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, hM.mem_of_mem (xs 1).property hb⟩, hb, hEq⟩,
      fun a ha ↦ let ⟨b, hpb, hu⟩ := hfun a.val ha; let hb := (ZFSet.pair_mem_prod.mp (hsub hpb)).2
        ⟨⟨b, hM.mem_of_mem (xs 1).property hb⟩, hb, hpb, fun c _ hpc ↦ Subtype.ext (hu c.val hpc)⟩⟩,
      fun ⟨hsub, hfun⟩ ↦ ⟨fun p hp ↦
        let ⟨a, ha, b, hb, hEq⟩ := hsub ⟨p, hM.mem_of_mem (xs 2).property hp⟩ hp
        (show p = _ from hEq) ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩,
      fun a ha ↦ let ⟨b, _, hpb, hu⟩ := hfun ⟨a, hM.mem_of_mem (xs 0).property ha⟩ ha
        ⟨b.val, hpb, fun c hpc ↦
          let ⟨_, _, c', hc', hEq⟩ := hsub ⟨_, hM.mem_of_mem (xs 2).property hpc⟩ hpc
          (ZFSet.pair_injective hEq).2.trans
            (congrArg Subtype.val (hu c' hc' ((ZFSet.pair_injective hEq).2 ▸ hpc)))⟩⟩⟩)
    ((StDef.all ((StDef.of_mem 0 3).imp (StDef.ex ((StDef.of_mem 0 2).and
      (StDef.ex ((StDef.of_mem 0 4).and ((isDef_isPair hM).relabel ![1, 0, 2]))))))).and
    (StDef.all ((StDef.of_mem 0 1).imp (StDef.ex ((StDef.of_mem 0 3).and
      (((isDef_pairMem hM).relabel ![1, 0, 4]).and (StDef.all ((StDef.of_mem 0 4).imp
        (((isDef_pairMem hM).relabel ![2, 0, 5]).imp (StDef.of_eq 0 1))))))))))

theorem isDef_isPartialFunc (hM : M.IsTransitiveClass) :
    M.StDef 1 (fun xs ↦ ZFSet.IsPartialFunc (xs 0).val) :=
  StDef.congr (fun xs ↦ by
    simp only [ZFSet.isPartialFunc_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr
      ⟨fun h p hp ↦ let ⟨a, b, hEq⟩ := h p.val hp
        ⟨⟨a, pair_left_mem hM (hEq ▸ p.property)⟩, ⟨b, pair_right_mem hM (hEq ▸ p.property)⟩, hEq⟩,
       fun h p hp ↦
         let ⟨a, b, hEq⟩ := h ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp
         ⟨a.val, b.val, hEq⟩⟩
      ⟨fun h a b₁ b₂ h1 h2 ↦ Subtype.ext (h a.val b₁.val b₂.val h1 h2),
       fun h a b₁ b₂ h1 h2 ↦ congrArg Subtype.val
        (h ⟨a, pair_left_mem hM (hM.mem_of_mem (xs 0).property h1)⟩
          ⟨b₁, pair_right_mem hM (hM.mem_of_mem (xs 0).property h1)⟩
          ⟨b₂, pair_right_mem hM (hM.mem_of_mem (xs 0).property h2)⟩ h1 h2)⟩)
    ((StDef.all ((StDef.of_mem 0 1).imp
      (StDef.ex (StDef.ex ((isDef_isPair hM).relabel ![1, 0, 2]))))).and
      (StDef.all (StDef.all (StDef.all (((isDef_pairMem hM).relabel ![2, 1, 3]).imp
        (((isDef_pairMem hM).relabel ![2, 0, 3]).imp (StDef.of_eq 1 0)))))))

theorem isDef_isDom (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ (xs 1).val = (xs 0).val.dom) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by
        rw [h, ZFSet.mem_dom_iff]
        exact ⟨fun ⟨b, hp⟩ ↦ ⟨⟨b, pair_right_mem hM (hM.mem_of_mem (xs 0).property hp)⟩, hp⟩,
          fun ⟨b, hp⟩ ↦ ⟨b.val, hp⟩⟩,
      fun h ↦ ZFSet.ext fun a ↦ by
        rw [ZFSet.mem_dom_iff]
        exact ⟨fun ha ↦ let ⟨b, hp⟩ := (h ⟨a, hM.mem_of_mem (xs 1).property ha⟩).mp ha; ⟨b.val, hp⟩,
          fun ⟨b, hp⟩ ↦ (h ⟨a, pair_left_mem hM (hM.mem_of_mem (xs 0).property hp)⟩).mpr
            ⟨⟨b, pair_right_mem hM (hM.mem_of_mem (xs 0).property hp)⟩, hp⟩⟩⟩)
    (StDef.all ((StDef.of_mem 0 2).iff
      (StDef.ex ((isDef_pairMem hM).relabel ![1, 0, 2]))))

theorem isDef_isRan (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ (xs 1).val = (xs 0).val.ran) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h b ↦ by
        rw [h, ZFSet.mem_ran_iff]
        exact ⟨fun ⟨a, hp⟩ ↦ ⟨⟨a, pair_left_mem hM (hM.mem_of_mem (xs 0).property hp)⟩, hp⟩,
          fun ⟨a, hp⟩ ↦ ⟨a.val, hp⟩⟩,
      fun h ↦ ZFSet.ext fun b ↦ by
        rw [ZFSet.mem_ran_iff]
        exact ⟨fun hb ↦ let ⟨a, hp⟩ := (h ⟨b, hM.mem_of_mem (xs 1).property hb⟩).mp hb; ⟨a.val, hp⟩,
          fun ⟨a, hp⟩ ↦ (h ⟨b, pair_right_mem hM (hM.mem_of_mem (xs 0).property hp)⟩).mpr
            ⟨⟨a, pair_left_mem hM (hM.mem_of_mem (xs 0).property hp)⟩, hp⟩⟩⟩)
    (StDef.all ((StDef.of_mem 0 2).iff
      (StDef.ex ((isDef_pairMem hM).relabel ![0, 1, 2]))))

theorem isDef_isFuncRestrict (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ (xs 2).val = ZFSet.funcRestrict (xs 0).val (xs 1).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h p ↦ by
        rw [h, ZFSet.mem_funcRestrict_iff]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨a, ha, b, hEq⟩ ↦ ⟨⟨a, hM.mem_of_mem (xs 1).property ha⟩, ha,
            ⟨b, pair_right_mem hM (hEq ▸ p.property)⟩, hEq⟩,
           fun ⟨a, ha, b, hEq⟩ ↦ ⟨a.val, ha, b.val, hEq⟩⟩,
      fun h ↦ ZFSet.ext fun p ↦ by
        rw [ZFSet.mem_funcRestrict_iff]
        exact ⟨fun hp ↦ let ⟨hpf, a, ha, b, hEq⟩ := (h ⟨p, hM.mem_of_mem (xs 2).property hp⟩).mp hp
            ⟨hpf, a.val, ha, b.val, hEq⟩,
          fun ⟨hpf, a, ha, b, hEq⟩ ↦ (h ⟨p, hM.mem_of_mem (xs 0).property hpf⟩).mpr
            ⟨hpf, ⟨a, hM.mem_of_mem (xs 1).property ha⟩, ha,
              ⟨b, pair_right_mem hM (hEq ▸ hM.mem_of_mem (xs 0).property hpf)⟩, hEq⟩⟩⟩)
    (StDef.all ((StDef.of_mem 0 3).iff ((StDef.of_mem 0 1).and
      (StDef.ex ((StDef.of_mem 0 3).and (StDef.ex ((isDef_isPair hM).relabel ![1, 0, 2])))))))

theorem isDef_isInj (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ ZFSet.IsZFInjection (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [ZFSet.isZFInjection_iff]
    exact and_congr_right fun _ ↦
      ⟨fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ Subtype.ext (h a₁.val ha₁ a₂.val ha₂ b.val hb₁ hb₂),
       fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ congrArg Subtype.val
        (h ⟨a₁, hM.mem_of_mem (xs 0).property ha₁⟩ ha₁ ⟨a₂, hM.mem_of_mem (xs 0).property ha₂⟩ ha₂
          ⟨b, pair_right_mem hM (hM.mem_of_mem (xs 2).property hb₁)⟩ hb₁ hb₂)⟩)
    ((isDef_isFunc hM).and (StDef.all ((StDef.of_mem 0 1).imp (StDef.all ((StDef.of_mem 0 2).imp
      (StDef.all (((isDef_pairMem hM).relabel ![2, 0, 5]).imp
        (((isDef_pairMem hM).relabel ![1, 0, 5]).imp (StDef.of_eq 2 1)))))))))

theorem isDef_isBij (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ ZFSet.IsZFBijection (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [ZFSet.isZFBijection_iff,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun b hb ↦ let ⟨a, ha, hp⟩ := h3 b.val hb
        ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, hp⟩⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun b hb ↦
        let ⟨a, ha, hp⟩ := h3 ⟨b, hM.mem_of_mem (xs 1).property hb⟩ hb
        ⟨a.val, ha, hp⟩⟩⟩)
    ((isDef_isInj hM).and (StDef.all ((StDef.of_mem 0 2).imp
      (StDef.ex ((StDef.of_mem 0 2).and ((isDef_pairMem hM).relabel ![0, 1, 4]))))))

theorem isDef_isTransitive (hM : M.IsTransitiveClass) :
    M.StDef 1 (fun xs ↦ (xs 0).val.IsTransitive) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h u hu v hv ↦ h.mem_trans hv hu,
      fun h {y} hy {z} hz ↦ h ⟨y, hM.mem_of_mem (xs 0).property hy⟩ hy
        ⟨z, hM.mem_of_mem (hM.mem_of_mem (xs 0).property hy) hz⟩ hz⟩)
    (StDef.all ((StDef.of_mem 0 1).imp (StDef.all ((StDef.of_mem 0 1).imp (StDef.of_mem 0 2)))))

theorem isDef_isOrd (hM : M.IsTransitiveClass) :
    M.StDef 1 (fun xs ↦ (xs 0).val.IsOrdinal) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    exact ⟨fun ⟨htr, hm⟩ ↦ ⟨fun _ hu _ hv ↦ htr.mem_trans hv hu,
        fun u hu _ hv _ hw ↦ (hm u.val hu).mem_trans hw hv⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun {y} hy {z} hz ↦ h1 ⟨y, hM.mem_of_mem (xs 0).property hy⟩ hy
          ⟨z, hM.mem_of_mem (hM.mem_of_mem (xs 0).property hy) hz⟩ hz,
        fun u hu {y} hy {z} hz ↦
          let huM := hM.mem_of_mem (xs 0).property hu; let hyM := hM.mem_of_mem huM hy
          h2 ⟨u, huM⟩ hu ⟨y, hyM⟩ hy ⟨z, hM.mem_of_mem hyM hz⟩ hz⟩⟩)
    ((StDef.all ((StDef.of_mem 0 1).imp
        (StDef.all ((StDef.of_mem 0 1).imp (StDef.of_mem 0 2))))).and
      (StDef.all ((StDef.of_mem 0 1).imp (StDef.all ((StDef.of_mem 0 1).imp
        (StDef.all ((StDef.of_mem 0 1).imp (StDef.of_mem 0 2))))))))

theorem isDef_isOrdRelIso (hM : M.IsTransitiveClass) :
    M.StDef 4 (fun xs ↦ ZFSet.IsZFOrdRelIso (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  StDef.congr (fun xs ↦ by
    simp only [ZFSet.isZFOrdRelIso_iff, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
      ⟨fun h v hv ↦ let ⟨u, hu, hp⟩ := h v.val hv; ⟨⟨u, hM.mem_of_mem (xs 1).property hu⟩, hu, hp⟩,
       fun h v hv ↦ let ⟨u, hu, hp⟩ := h ⟨v, hM.mem_of_mem (xs 2).property hv⟩ hv; ⟨u.val, hu, hp⟩⟩
      ⟨fun h u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂ ↦
        h u₁.val hu₁ u₂.val hu₂ v₁.val hv₁ v₂.val hv₂ hp₁ hp₂,
       fun h u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂ ↦
        h ⟨u₁, hM.mem_of_mem (xs 1).property hu₁⟩ hu₁ ⟨u₂, hM.mem_of_mem (xs 1).property hu₂⟩ hu₂
          ⟨v₁, hM.mem_of_mem (xs 2).property hv₁⟩ hv₁ ⟨v₂, hM.mem_of_mem
              (xs 2).property hv₂⟩ hv₂ hp₁ hp₂⟩)
    ((((isDef_isOrd hM).relabel ![1]).and ((isDef_isFunc hM).relabel ![1, 2, 0])).and
      ((StDef.all ((StDef.of_mem 0 3).imp
          (StDef.ex ((StDef.of_mem 0 3).and ((isDef_pairMem hM).relabel ![0, 1, 2]))))).and
        (StDef.all ((StDef.of_mem 0 2).imp (StDef.all ((StDef.of_mem 0 3).imp
          (StDef.all ((StDef.of_mem 0 5).imp (StDef.all ((StDef.of_mem 0 6).imp
            (((isDef_pairMem hM).relabel ![3, 1, 4]).imp
              (((isDef_pairMem hM).relabel ![2, 0, 4]).imp
                ((StDef.of_mem 3 2).iff ((isDef_pairMem hM).relabel ![1, 0, 7]))))))))))))))

private theorem isZFForcingPoset_iff_aux {pSet leSet one : ZFSet.{u}} :
    ZFSet.IsZFForcingPoset pSet leSet one ↔
      one ∈ pSet ∧
      leSet ⊆ pSet.prod pSet ∧
      (∀ p ∈ pSet, ZFSet.pair p p ∈ leSet) ∧
      (∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet,
        ZFSet.pair p q ∈ leSet → ZFSet.pair q r ∈ leSet → ZFSet.pair p r ∈ leSet) ∧
      (∀ p ∈ pSet, ZFSet.pair p one ∈ leSet) := Iff.rfl

theorem isDef_isZFForcingPoset (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [isZFForcingPoset_iff_aux, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr
      ⟨fun h z hz ↦ let ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (h hz)
        ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, hM.mem_of_mem (xs 0).property hb⟩, hb, hEq⟩,
       fun h z hz ↦ let ⟨a, ha, b, hb, hEq⟩ := h ⟨z, hM.mem_of_mem (xs 1).property hz⟩ hz
        (show z = a.val.pair b.val from hEq) ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩ <| and_congr
      ⟨fun h p hp ↦ h p.val hp, fun h p hp ↦ h ⟨p, hM.mem_of_mem
          (xs 0).property hp⟩ hp⟩ <| and_congr
      ⟨fun h p hp q hq r hr hpq hqr ↦ h p.val hp q.val hq r.val hr hpq hqr,
       fun h p hp q hq r hr hpq hqr ↦ h ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp
        ⟨q, hM.mem_of_mem (xs 0).property hq⟩ hq ⟨r, hM.mem_of_mem (xs 0).property hr⟩ hr hpq hqr⟩
      ⟨fun h p hp ↦ h p.val hp, fun h p hp ↦ h ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp⟩)
    ((StDef.of_mem 2 0).and <|
      (StDef.all ((StDef.of_mem 0 2).imp (StDef.ex ((StDef.of_mem 0 2).and
        (StDef.ex ((StDef.of_mem 0 3).and ((isDef_isPair hM).relabel ![1, 0, 2]))))))).and <|
      (StDef.all ((StDef.of_mem 0 1).imp ((isDef_pairMem hM).relabel ![0, 0, 2]))).and <|
      (StDef.all ((StDef.of_mem 0 1).imp (StDef.all ((StDef.of_mem 0 2).imp
        (StDef.all ((StDef.of_mem 0 3).imp (((isDef_pairMem hM).relabel ![2, 1, 4]).imp
          (((isDef_pairMem hM).relabel ![1, 0, 4]).imp
            ((isDef_pairMem hM).relabel ![2, 0, 4]))))))))).and <|
      (StDef.all ((StDef.of_mem 0 1).imp ((isDef_pairMem hM).relabel ![0, 3, 2]))))

theorem isDef_isModelDenseSubset (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ IsModelDenseSubset (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [isModelDenseSubset_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦
      ⟨fun h p hp ↦
         let ⟨d, hd, hdp⟩ := h p.val hp
         ⟨⟨d, hM.mem_of_mem (xs 2).property hd⟩, hd, hdp⟩,
       fun h p hp ↦
         let ⟨d, hd, hdp⟩ := h ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp
         ⟨d.val, hd, hdp⟩⟩)
    (((isDef_sub hM).relabel ![2, 0]).and (StDef.all ((StDef.of_mem 0 1).imp
      (StDef.ex ((StDef.of_mem 0 4).and ((isDef_pairMem hM).relabel ![0, 1, 3]))))))

theorem isDef_isModelCountable (hM : M.IsTransitiveClass) (hω : Ordinal.omega0.toZFSet ∈ M) :
    M.StDef 1 (fun xs ↦ M.IsModelCountable (xs 0).val) :=
  StDef.congr (fun xs ↦ by
    simp only [isModelCountable_iff, xs 0 |>.property, true_and, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨f, hfM, hf⟩ ↦ ⟨⟨f, hfM⟩, hf⟩, fun ⟨f, hf⟩ ↦ ⟨f.val, f.property, hf⟩⟩)
    (StDef.ex (((isDef_isInj hM).relabel ![1, 0, 2]).fix ⟨_, hω⟩ |>.relabel ![1, 0]))

end DefLibrary

/-! ### 4. Closure, Rank, Collection, Recursion, and Check Names in `IsZFModel` -/

section ZFModelTheorems

variable {M : ZFClass.{u}}

theorem IsZFModel.stOmg0_toZFSet_mem (hZF : M.IsZFModel) : Ordinal.omega0.toZFSet ∈ M :=
  ZFSet.omega_eq_toZFSet_omega0.{u} ▸ hZF.isRudimentaryClosed.omega_mem

theorem IsZFModel.stToZFSet_mm_ofle (hZF : M.IsZFModel) {α β : Ordinal.{u}} (h : α ≤ β)
    (hβ : β.toZFSet ∈ M) : α.toZFSet ∈ M := by
  rcases h.eq_or_lt with rfl | hlt
  · exact hβ
  · exact hZF.isTransitiveClass.mem_of_mem hβ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

theorem IsZFModel.stDmMem (hZF : M.IsZFModel) {f : ZFSet.{u}} (hf : f ∈ M) : f.dom ∈ M :=
  (StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨b, hp⟩ ↦ ⟨⟨b, pair_right_mem hZF.isTransitiveClass
        (hZF.isTransitiveClass.mem_of_mem hf hp)⟩, hp⟩,
      fun ⟨b, hp⟩ ↦ ⟨b.val, hp⟩⟩) <|
    StDef.ex (stDef_pairMem_const hZF.isTransitiveClass ⟨f, hf⟩ 1 0)).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension
    (hZF.isRudimentaryClosed.sUnion_mem (hZF.isRudimentaryClosed.sUnion_mem hf))

theorem IsZFModel.ran_mem (hZF : M.IsZFModel) {f : ZFSet.{u}} (hf : f ∈ M) : f.ran ∈ M :=
  (StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨a, hp⟩ ↦ ⟨⟨a, pair_left_mem hZF.isTransitiveClass
        (hZF.isTransitiveClass.mem_of_mem hf hp)⟩, hp⟩,
      fun ⟨a, hp⟩ ↦ ⟨a.val, hp⟩⟩) <|
    StDef.ex (stDef_pairMem_const hZF.isTransitiveClass ⟨f, hf⟩ 0 1)).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension
    (hZF.isRudimentaryClosed.sUnion_mem (hZF.isRudimentaryClosed.sUnion_mem hf))

theorem IsZFModel.funcRestrict_mem (hZF : M.IsZFModel) {f d : ZFSet.{u}}
    (hf : f ∈ M) (hd : d ∈ M) : ZFSet.funcRestrict f d ∈ M :=
  (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, ha, b, hEq⟩ ↦ ⟨⟨a, hZF.isTransitiveClass.mem_of_mem hd ha⟩, ha,
        ⟨b, pair_right_mem hZF.isTransitiveClass (hEq ▸ (xs 0).property)⟩, hEq⟩,
      fun ⟨a, ha, b, hEq⟩ ↦ ⟨a.val, ha, b.val, hEq⟩⟩) <|
    StDef.ex ((StDef.of_mem_const 0 ⟨d, hd⟩).and
      (StDef.ex ((isDef_isPair hZF.isTransitiveClass).relabel ![1, 0, 2])))).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension hf

theorem IsZFModel.funcComp_mem (hZF : M.IsZFModel) {A B C f g : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M) (hfM : f ∈ M) (hgM : g ∈ M)
    (hf : f ⊆ A.prod B) : ZFSet.funcComp A C f g ∈ M := by
  let htr := hZF.isTransitiveClass
  refine (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, c, hp, h1, h2⟩ ↦ let h1' := ZFSet.pair_mem_prod.mp (hf h1)
      ⟨⟨a, htr.mem_of_mem hAM h1'.1⟩, ⟨b, htr.mem_of_mem hBM h1'.2⟩,
        ⟨c, pair_right_mem htr (hp ▸ (xs 0).property)⟩, hp, h1, h2⟩,
      fun ⟨a, b, c, hp, h1, h2⟩ ↦ ⟨a.val, b.val, c.val, hp, h1, h2⟩⟩) <|
    StDef.ex (StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![2, 0, 3]).and
      ((stDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and
        (stDef_pairMem_const htr ⟨g, hgM⟩ 1 0)))))).sep_mem htr
    hZF.satisfiesComprehension (hZF.isRudimentaryClosed.prod_mem hAM hCM)

theorem IsZFModel.funcInv_mem (hZF : M.IsZFModel) {A B f : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M) : ZFSet.funcInv B A f ∈ M := by
  let htr := hZF.isTransitiveClass
  refine (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨b, a, hp, h1⟩ ↦ ⟨⟨b, pair_left_mem htr (hp ▸ (xs 0).property)⟩,
      ⟨a, pair_right_mem htr (hp ▸ (xs 0).property)⟩, hp, h1⟩,
      fun ⟨b, a, hp, h1⟩ ↦ ⟨b.val, a.val, hp, h1⟩⟩) <|
    StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![1, 0, 2]).and
      (stDef_pairMem_const htr ⟨f, hfM⟩ 0 1)))).sep_mem htr hZF.satisfiesComprehension
    (hZF.isRudimentaryClosed.prod_mem hBM hAM)

theorem IsZFModel.funcId_mem (hZF : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M) :
    ZFSet.funcId A ∈ M := by
  let htr := hZF.isTransitiveClass
  refine (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, hp⟩,
      fun ⟨a, ha, hp⟩ ↦ ⟨a.val, ha, hp⟩⟩) <|
    StDef.ex ((StDef.of_mem_const 0 ⟨A, hAM⟩).and
      ((isDef_isPair htr).relabel ![0, 0, 1]))).sep_mem htr hZF.satisfiesComprehension
    (hZF.isRudimentaryClosed.prod_mem hAM hAM)

theorem IsZFModel.powersetIn_mem (hZF : M.IsZFModel) {x : ZFSet.{u}} (hx : x ∈ M) :
    M.powersetIn x ∈ M :=
  hZF.satisfiesPowerset x hx

theorem IsZFModel.funcSpaceIn_mem (hZF : M.IsZFModel) {A B : ZFSet.{u}}
    (hA : A ∈ M) (hB : B ∈ M) : M.funcSpaceIn A B ∈ M :=
  ((((isDef_isFunc hZF.isTransitiveClass).fix ⟨A, hA⟩).fix ⟨B, hB⟩).congr fun _ ↦ Iff.rfl).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension
    (hZF.powersetIn_mem (hZF.isRudimentaryClosed.prod_mem hA hB))


end ZFModelTheorems

end ZFClass
