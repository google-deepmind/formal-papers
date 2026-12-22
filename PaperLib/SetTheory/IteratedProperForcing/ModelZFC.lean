module

public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.ForcingAxioms
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Supercompact

/-!
# Internal $\mathrm{ZF}$ Definability and Set-Theoretic Operations

Internal definability and set-operation infrastructure (under standard Lean axioms) for arbitrary
transitive $\mathrm{ZF}$ model classes `M : ZFClass.{u}` (including countable and set-sized
transitive models that do not contain all ambient ordinals):

1. **First-order definability (`ModelDef`, `UniformDef`)**:
   parameterized definability `ModelDef M n P` for Comprehension/Replacement in `M`, and uniform
   parameter-free definability `UniformDef C n P` yielding simultaneous `ModelDef` instances and
   automatic preservation under any `ZFClass.IsElementaryEmbedding`.
2. **Internal set-theoretic operations**:
   `powersetM`, `IsZFPartialFunc`, `pfaDm`, `pfaRn`, `zfRestrict`, `zfImage`, `zfApp`, `zfId`,
   `pfaCmp`, `pfaIv`, `funcSpaceM`, `trcl`, `predRel`, `belowRel`, and `epsRel`.
3. **Uniform definability library & closure lemmas**:
   `uDef_*` and `IsZFModel.*_mem` showing closure of every `M.IsZFModel` under these operations.

## Main declarations

- `ZFClass.ModelDef`, `ZFClass.UniformDef`, `ZFClass.UniformDef.toModelDef`,
  `ZFClass.UniformDef.toBoundedFormula`, `ZFClass.UniformDef.iff_of_isElementaryEmbedding`.
- `ZFClass.powersetM`, `ZFClass.funcSpaceM`, `ZFSet.IsZFPartialFunc`, `ZFSet.pfaDm`, `ZFSet.pfaRn`,
  `ZFSet.zfRestrict`, `ZFSet.zfImage`, `ZFSet.zfApp`, `ZFSet.zfId`, `ZFSet.pfaCmp`, `ZFSet.pfaIv`,
  `ZFSet.trcl`, `ZFSet.predRel`, `ZFSet.belowRel`, `ZFSet.epsRel`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. First-Order Definability (`ModelDef` and `UniformDef`) -/

section Definability

private abbrev fvar {α : Type*} (a : α) : Language.set.Term (α ⊕ Fin 0) :=
  Term.var (Sum.inl a)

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

private def bindHeadPure {n : ℕ} (φ : Language.set.Formula (Fin (n + 1))) :
    Language.set.BoundedFormula (Fin n) 1 :=
  BoundedFormula.relabel (Fin.cases (Sum.inr 0) (fun i ↦ Sum.inl i)) φ

private lemma realize_bindHeadPure {M : Type*} [Language.set.Structure M] {n : ℕ}
    (φ : Language.set.Formula (Fin (n + 1))) (xs : Fin n → M) (a : M) :
    (bindHeadPure φ).Realize xs ![a] ↔ φ.Realize (Matrix.vecCons a xs) := by
  rw [bindHeadPure, BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero,
    Fin.cast_refl, show (![a] ∘ Fin.natAdd 1 : Fin 0 → M) = default from Subsingleton.elim _ _]
  refine iff_of_eq (congrArg (BoundedFormula.Realize φ · default) (funext fun i ↦ ?_))
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- First-order definability with parameters in `(M, ∈)`. -/
def ModelDef (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs)

@[simp]
theorem modelDef_iff {M : ZFClass.{u}} {n : ℕ} {P : (Fin n → M) → Prop} :
    ModelDef M n P ↔
      ∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs) :=
  Iff.rfl

/-- Parameter-free uniform first-order definability across all classes satisfying `C`. -/
def UniformDef (C : ZFClass.{u} → Prop) (n : ℕ)
    (P : ∀ M : ZFClass.{u}, (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.Formula (Fin n),
    ∀ (M : ZFClass.{u}), C M → ∀ xs : Fin n → M, P M xs ↔ φ.Realize xs

@[simp]
theorem uniformDef_iff {C : ZFClass.{u} → Prop} {n : ℕ}
    {P : ∀ M : ZFClass.{u}, (Fin n → M) → Prop} :
    UniformDef C n P ↔
      ∃ φ : Language.set.Formula (Fin n),
        ∀ (M : ZFClass.{u}), C M → ∀ xs : Fin n → M, P M xs ↔ φ.Realize xs :=
  Iff.rfl

section ModelDefOps
variable {M : ZFClass.{u}} {n : ℕ} {P Q : (Fin n → M) → Prop}

theorem ModelDef.congr (h : ∀ xs, P xs ↔ Q xs) (hQ : ModelDef M n Q) : ModelDef M n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun xs ↦ (h xs).trans (hφ xs)⟩

theorem ModelDef.relabel {m : ℕ} (f : Fin m → Fin n) {R : (Fin m → M) → Prop}
    (hR : ModelDef M m R) : ModelDef M n (fun xs ↦ R (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.relabel (Sum.map id f), fun xs ↦ (hφ (xs ∘ f)).trans <| by
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun t ↦ by rcases t with _ | _ <;> rfl))⟩

theorem ModelDef.of_eq (i j : Fin n) : ModelDef M n (fun xs ↦ xs i = xs j) :=
  ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inr j)), fun _ ↦ by simp⟩

theorem ModelDef.of_mem (i j : Fin n) : ModelDef M n (fun xs ↦ (xs i).val ∈ (xs j).val) :=
  ⟨(fvar (Sum.inr i)).bdMem (fvar (Sum.inr j)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem ModelDef.of_const_eq (i : Fin n) (c : M) : ModelDef M n (fun xs ↦ xs i = c) :=
  ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inl c)), fun _ ↦ by simp⟩

theorem ModelDef.of_mem_const (i : Fin n) (c : M) : ModelDef M n (fun xs ↦ (xs i).val ∈ c.val) :=
  ⟨(fvar (Sum.inr i)).bdMem (fvar (Sum.inl c)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem ModelDef.of_const_mem (c : M) (i : Fin n) : ModelDef M n (fun xs ↦ c.val ∈ (xs i).val) :=
  ⟨(fvar (Sum.inl c)).bdMem (fvar (Sum.inr i)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem ModelDef.of_true : ModelDef M n (fun _ ↦ True) :=
  ⟨⊤, fun _ ↦ by simp⟩

theorem ModelDef.of_false : ModelDef M n (fun _ ↦ False) :=
  ⟨⊥, fun _ ↦ by simp⟩

theorem ModelDef.not (h : ModelDef M n P) : ModelDef M n (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ⟩ := h; ⟨φ.not, fun xs ↦ by simp [hφ xs]⟩

theorem ModelDef.and (hP : ModelDef M n P) (hQ : ModelDef M n Q) :
    ModelDef M n (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem ModelDef.or (hP : ModelDef M n P) (hQ : ModelDef M n Q) :
    ModelDef M n (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem ModelDef.imp (hP : ModelDef M n P) (hQ : ModelDef M n Q) :
    ModelDef M n (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem ModelDef.iff (hP : ModelDef M n P) (hQ : ModelDef M n Q) :
    ModelDef M n (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem ModelDef.ex {R : (Fin (n + 1) → M) → Prop} (hR : ModelDef M (n + 1) R) :
    ModelDef M n (fun xs ↦ ∃ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHead φ).ex, fun xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ (hφ _).trans <| by
      rw [← realize_bindHead]
      exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

theorem ModelDef.all {R : (Fin (n + 1) → M) → Prop} (hR : ModelDef M (n + 1) R) :
    ModelDef M n (fun xs ↦ ∀ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHead φ).all, fun xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (hφ _).trans <| by
      rw [← realize_bindHead]
      exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

theorem ModelDef.fix {R : (Fin (n + 1) → M) → Prop} (hR : ModelDef M (n + 1) R) (c : M) :
    ModelDef M n (fun xs ↦ R (Matrix.vecCons c xs)) :=
  ModelDef.congr (fun _ ↦ ⟨fun h ↦ ⟨c, rfl, h⟩, fun ⟨_, he, h⟩ ↦ he ▸ h⟩)
    (ModelDef.ex ((ModelDef.of_const_eq 0 c).and hR))

theorem ModelDef.sep_mem (hM : M.IsTransitiveClass) (hcomp : M.SatisfiesComprehension)
    {a : ZFSet.{u}} (ha : a ∈ M) {R : ZFSet.{u} → Prop}
    (hR : ModelDef M 1 (fun xs ↦ R (xs 0).val)) : a.sep R ∈ M := by
  obtain ⟨φ, hφ⟩ := hR
  have hEq : a.sep R = a.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) := by
    ext z; simp only [ZFSet.mem_sep]
    exact and_congr_right fun hza ↦ let hz := hM.mem_of_mem ha hza
      ⟨fun h ↦ ⟨hz, (hφ ![⟨z, hz⟩]).mp h⟩, fun ⟨_, h⟩ ↦ (hφ ![⟨z, hz⟩]).mpr h⟩
  exact hEq ▸ hcomp.sep_mem ha φ

theorem ModelDef.replacement (hrep : M.SatisfiesReplacement) {a : ZFSet.{u}} (ha : a ∈ M)
    {R : M → M → Prop} (hR : ModelDef M 2 (fun xs ↦ R (xs 0) (xs 1)))
    (huniq : ∀ x : M, x.val ∈ a → ∃! y : M, R x y) :
    ∃ b ∈ M, ∀ z : ZFSet.{u}, z ∈ b ↔ ∃ hz : z ∈ M, ∃ x : M, x.val ∈ a ∧ R x ⟨z, hz⟩ := by
  obtain ⟨φ, hφ⟩ := hR
  have h1 : ∀ x y : M, R x y ↔ φ.Realize (Sum.elim id ![x, y]) := fun x y ↦ hφ ![x, y]
  obtain ⟨b, hbM, hb⟩ := hrep a ha φ (fun x hx ↦ by simpa only [← h1] using huniq x hx)
  exact ⟨b, hbM, fun z ↦ (hb z).trans (exists_congr fun hz ↦ exists_congr fun x ↦
    and_congr_right fun _ ↦ (h1 x ⟨z, hz⟩).symm)⟩

end ModelDefOps

section UniformDefOps
variable {C D : ZFClass.{u} → Prop} {n : ℕ}
variable {P Q : ∀ M : ZFClass.{u}, (Fin n → M) → Prop}

theorem UniformDef.congr (h : ∀ M, C M → ∀ xs, P M xs ↔ Q M xs) (hQ : UniformDef C n Q) :
    UniformDef C n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun M hM xs ↦ (h M hM xs).trans (hφ M hM xs)⟩

theorem UniformDef.mono (hCD : ∀ M, D M → C M) (hP : UniformDef C n P) : UniformDef D n P :=
  let ⟨φ, hφ⟩ := hP; ⟨φ, fun M hM xs ↦ hφ M (hCD M hM) xs⟩

theorem UniformDef.relabel {m : ℕ} (f : Fin m → Fin n)
    {R : ∀ M : ZFClass.{u}, (Fin m → M) → Prop} (hR : UniformDef C m R) :
    UniformDef C n (fun M xs ↦ R M (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.relabel f, fun M hM xs ↦ (hφ M hM (xs ∘ f)).trans (Formula.realize_relabel.symm)⟩

theorem UniformDef.of_eq (i j : Fin n) : UniformDef C n (fun _ xs ↦ xs i = xs j) :=
  ⟨(Term.var i).equal (Term.var j), fun _ _ _ ↦ by simp⟩

theorem UniformDef.of_mem (i j : Fin n) : UniformDef C n (fun _ xs ↦ (xs i).val ∈ (xs j).val) :=
  ⟨(fvar i).bdMem (fvar j), fun _ _ _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem UniformDef.of_true : UniformDef C n (fun _ _ ↦ True) :=
  ⟨⊤, fun _ _ _ ↦ by simp⟩

theorem UniformDef.of_false : UniformDef C n (fun _ _ ↦ False) :=
  ⟨⊥, fun _ _ _ ↦ by simp⟩

theorem UniformDef.not (h : UniformDef C n P) : UniformDef C n (fun M xs ↦ ¬ P M xs) :=
  let ⟨φ, hφ⟩ := h; ⟨φ.not, fun M hM xs ↦ by simp [hφ M hM xs]⟩

theorem UniformDef.and (hP : UniformDef C n P) (hQ : UniformDef C n Q) :
    UniformDef C n (fun M xs ↦ P M xs ∧ Q M xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem UniformDef.or (hP : UniformDef C n P) (hQ : UniformDef C n Q) :
    UniformDef C n (fun M xs ↦ P M xs ∨ Q M xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem UniformDef.imp (hP : UniformDef C n P) (hQ : UniformDef C n Q) :
    UniformDef C n (fun M xs ↦ P M xs → Q M xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem UniformDef.iff (hP : UniformDef C n P) (hQ : UniformDef C n Q) :
    UniformDef C n (fun M xs ↦ P M xs ↔ Q M xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem UniformDef.ex {R : ∀ M : ZFClass.{u}, (Fin (n + 1) → M) → Prop}
    (hR : UniformDef C (n + 1) R) :
    UniformDef C n (fun M xs ↦ ∃ a : M, R M (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHeadPure φ).ex, fun M hM xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ (hφ M hM _).trans <| by
      rw [← realize_bindHeadPure]
      exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

theorem UniformDef.all {R : ∀ M : ZFClass.{u}, (Fin (n + 1) → M) → Prop}
    (hR : UniformDef C (n + 1) R) :
    UniformDef C n (fun M xs ↦ ∀ a : M, R M (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHeadPure φ).all, fun M hM xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (hφ M hM _).trans <| by
      rw [← realize_bindHeadPure]
      exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

theorem UniformDef.toModelDef (hP : UniformDef C n P) {M : ZFClass.{u}} (hM : C M) :
    ModelDef M n (P M) :=
  let ⟨φ, hφ⟩ := hP
  ⟨φ.relabel Sum.inr, fun xs ↦ (hφ M hM xs).trans <| by
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun _ ↦ rfl))⟩

theorem UniformDef.toBoundedFormula (hP : UniformDef C n P) :
    ∃ ψ : Language.set.BoundedFormula Empty n,
      ∀ (M : ZFClass.{u}), C M → ∀ xs : Fin n → M, P M xs ↔ ψ.Realize Empty.elim xs := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ, fun M hM xs ↦ ?_⟩
  rw [hφ M hM xs, BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl]
  have h1 : Sum.elim Empty.elim (xs ∘ id) ∘ (Sum.inr : Fin n → Empty ⊕ Fin n) = xs :=
    funext fun _ ↦ rfl
  rw [h1, show (xs ∘ Fin.natAdd n : Fin 0 → M) = default from Subsingleton.elim _ _]

theorem UniformDef.of_boundedFormula (ψ : Language.set.BoundedFormula Empty n) :
    UniformDef C n (fun _ xs ↦ ψ.Realize Empty.elim xs) :=
  ⟨ψ.toFormula.relabel (Sum.elim Empty.elim id), fun _ _ xs ↦ by
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    exact iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) (funext fun e ↦ e.elim)
      (funext fun _ ↦ rfl))⟩

/-- Every uniformly definable predicate is preserved and reflected by any elementary embedding. -/
theorem UniformDef.iff_of_isElementaryEmbedding (hP : UniformDef C n P)
    {M N : ZFClass.{u}} (hM : C M) (hN : C N) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M N j) (xs : Fin n → M) :
    P M xs ↔ P N (fun i ↦ ⟨j (xs i).val, hj.1 (xs i).val (xs i).property⟩) := by
  obtain ⟨ψ, hψ⟩ := hP.toBoundedFormula
  exact (hψ M hM xs).trans ((hj.2 ψ xs).trans (hψ N hN _).symm)

end UniformDefOps

end Definability

/-! ### 2. Set-Theoretic Operations and `UniformDef` Library -/

/-- Relativized powerset $\mathcal{P}^M(x) = \{y \in M \mid y \subseteq x\}$. -/
noncomputable def powersetM (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  x.powerset.sep (· ∈ M)

@[simp]
theorem mem_powersetM_iff {M : ZFClass.{u}} {x y : ZFSet.{u}} :
    y ∈ powersetM M x ↔ y ⊆ x ∧ y ∈ M := by
  rw [powersetM, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem IsZFModel.powersetM_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}} (hx : x ∈ M) :
    powersetM M x ∈ M :=
  hM.satisfiesPowerset x hx

/-- Internal function space $B^A$ inside `M`. -/
noncomputable def funcSpaceM (M : ZFClass.{u}) (A B : ZFSet.{u}) : ZFSet.{u} :=
  (powersetM M (A.prod B)).sep (ZFSet.IsFunc A B)

@[simp]
theorem mem_funcSpaceM_iff {M : ZFClass.{u}} {A B f : ZFSet.{u}} :
    f ∈ funcSpaceM M A B ↔ ZFSet.IsFunc A B f ∧ f ∈ M := by
  rw [funcSpaceM, ZFSet.mem_sep, mem_powersetM_iff]
  exact ⟨fun ⟨⟨_, hfM⟩, hf⟩ ↦ ⟨hf, hfM⟩, fun ⟨hf, hfM⟩ ↦ ⟨⟨hf.1, hfM⟩, hf⟩⟩

end ZFClass

namespace ZFSet

/-- Set-theoretic partial function: a set of Kuratowski pairs that is single-valued. -/
def IsZFPartialFunc (f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂

@[simp]
theorem isZFPartialFunc_iff {f : ZFSet.{u}} :
    IsZFPartialFunc f ↔
      (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b₁ b₂, pair a b₁ ∈ f → pair a b₂ ∈ f → b₁ = b₂ :=
  Iff.rfl

theorem IsFunc.isZFPartialFunc {A B f : ZFSet.{u}} (hf : IsFunc A B f) : IsZFPartialFunc f :=
  ⟨fun _ hp ↦ let ⟨a, _, b, _, hpeq⟩ := mem_prod.mp (hf.1 hp); ⟨a, b, hpeq⟩,
   fun a _ _ h1 h2 ↦ (hf.2 a (pair_mem_prod.mp (hf.1 h1)).1).unique h1 h2⟩

/-- Domain `{a | ∃ b, ⟨a, b⟩ ∈ f}` of a set of pairs `f`. -/
noncomputable def pfaDm (f : ZFSet.{u}) : ZFSet.{u} :=
  f.sUnion.sUnion.sep (fun a ↦ ∃ b, pair a b ∈ f)

@[simp]
theorem pfa_mem_dom_i {f a : ZFSet.{u}} : a ∈ pfaDm f ↔ ∃ b, pair a b ∈ f := by
  rw [pfaDm, mem_sep, and_iff_right_iff_imp]
  rintro ⟨b, hab⟩
  exact mem_sUnion.mpr ⟨{a}, mem_sUnion.mpr ⟨pair a b, hab, mem_insert _ _⟩,
    mem_singleton.mpr rfl⟩

/-- Range `{b | ∃ a, ⟨a, b⟩ ∈ f}` of a set of pairs `f`. -/
noncomputable def pfaRn (f : ZFSet.{u}) : ZFSet.{u} :=
  f.sUnion.sUnion.sep (fun b ↦ ∃ a, pair a b ∈ f)

@[simp]
theorem pfa_mem_ran_i {f b : ZFSet.{u}} : b ∈ pfaRn f ↔ ∃ a, pair a b ∈ f := by
  rw [pfaRn, mem_sep, and_iff_right_iff_imp]
  rintro ⟨a, hab⟩
  exact mem_sUnion.mpr ⟨{a, b}, mem_sUnion.mpr
    ⟨pair a b, hab, mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩,
    mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩

/-- Restriction `f ↾ A = {⟨a, b⟩ ∈ f | a ∈ A}`. -/
noncomputable def zfRestrict (f A : ZFSet.{u}) : ZFSet.{u} :=
  f.sep (fun p ↦ ∃ a ∈ A, ∃ b, p = pair a b)

@[simp]
theorem mem_zfRestrict_iff {f A p : ZFSet.{u}} :
    p ∈ zfRestrict f A ↔ p ∈ f ∧ ∃ a ∈ A, ∃ b, p = pair a b :=
  mem_sep

theorem pair_mem_zfRestrict_iff {f A a b : ZFSet.{u}} :
    pair a b ∈ zfRestrict f A ↔ pair a b ∈ f ∧ a ∈ A := by
  rw [mem_zfRestrict_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a', ha', _, hEq⟩ ↦ (pair_injective hEq).1 ▸ ha',
    fun ha ↦ ⟨a, ha, b, rfl⟩⟩

/-- Image `f '' A = {b | ∃ a ∈ A, ⟨a, b⟩ ∈ f}`. -/
noncomputable def zfImage (f A : ZFSet.{u}) : ZFSet.{u} :=
  (pfaRn f).sep (fun b ↦ ∃ a ∈ A, pair a b ∈ f)

@[simp]
theorem mem_zfImage_iff {f A b : ZFSet.{u}} :
    b ∈ zfImage f A ↔ ∃ a ∈ A, pair a b ∈ f := by
  rw [zfImage, mem_sep, pfa_mem_ran_i]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨a, ha, hab⟩ ↦ ⟨⟨a, hab⟩, a, ha, hab⟩⟩

/-- Value `f(a)` of a single-valued graph `f` at `a` (defaulting to `∅`). -/
noncomputable def zfApp (f a : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ b, pair a b ∈ f then Classical.choose h else ∅

theorem zfApp_eq_of_pair_mem {f a b : ZFSet.{u}} (hf : IsZFPartialFunc f) (hab : pair a b ∈ f) :
    zfApp f a = b := by
  classical
  have hex : ∃ y, pair a y ∈ f := ⟨b, hab⟩
  simp only [zfApp, hex, ↓reduceDIte]
  exact hf.2 a _ b (Classical.choose_spec hex) hab

theorem pair_zfApp_mem {f a : ZFSet.{u}} (ha : a ∈ pfaDm f) : pair a (zfApp f a) ∈ f := by
  classical
  have hex : ∃ y, pair a y ∈ f := pfa_mem_dom_i.mp ha
  simp only [zfApp, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem isFunc_iff_partialFunc {A B f : ZFSet.{u}} :
    IsFunc A B f ↔ IsZFPartialFunc f ∧ pfaDm f = A ∧ pfaRn f ⊆ B := by
  refine ⟨fun hf ↦ ⟨hf.isZFPartialFunc, ext fun a ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hp, hd, hr⟩ ↦ ?_⟩
  · rw [pfa_mem_dom_i]
    exact ⟨fun ⟨b, hab⟩ ↦ (pair_mem_prod.mp (hf.1 hab)).1, fun ha ↦ let ⟨b, hab, _⟩ := hf.2 a ha
      ⟨b, hab⟩⟩
  · obtain ⟨a, hab⟩ := pfa_mem_ran_i.mp hb
    exact (pair_mem_prod.mp (hf.1 hab)).2
  · refine ⟨fun p hp' ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := hp.1 p hp'
      exact pair_mem_prod.mpr ⟨hd ▸ pfa_mem_dom_i.mpr ⟨b, hp'⟩, hr (pfa_mem_ran_i.mpr ⟨a, hp'⟩)⟩
    · obtain ⟨b, hab⟩ := pfa_mem_dom_i.mp (hd.symm ▸ ha)
      exact ⟨b, hab, fun b' hab' ↦ hp.2 a b' b hab' hab⟩

/-- Identity function graph on `A`. -/
noncomputable def zfId (A : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep (fun p ↦ ∃ a ∈ A, p = pair a a)

@[simp]
theorem mem_zfId_iff {A p : ZFSet.{u}} : p ∈ zfId A ↔ ∃ a ∈ A, p = pair a a := by
  rw [zfId, mem_sep, and_iff_right_iff_imp]
  rintro ⟨a, ha, rfl⟩
  exact pair_mem_prod.mpr ⟨ha, ha⟩

theorem zfId_isZFBijection (A : ZFSet.{u}) : IsZFBijection A A (zfId A) := by
  refine ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦ ⟨a, mem_zfId_iff.mpr ⟨a, ha, rfl⟩,
    fun b hb ↦ let ⟨_, _, hEq⟩ := mem_zfId_iff.mp hb
      let ⟨h1, h2⟩ := pair_injective hEq; h2.trans h1.symm⟩⟩,
    fun _ _ _ _ _ h1 h2 ↦ let ⟨_, _, e1⟩ := mem_zfId_iff.mp h1
      let ⟨_, _, e2⟩ := mem_zfId_iff.mp h2
      let ⟨a1, b1⟩ := pair_injective e1; let ⟨a2, b2⟩ := pair_injective e2
      a1.trans (b1.symm.trans (b2.trans a2.symm)),
    fun b hb ↦ ⟨b, hb, mem_zfId_iff.mpr ⟨b, hb, rfl⟩⟩⟩

/-- Composition `g ∘ f` on `A × C`. -/
noncomputable def pfaCmp (A C f g : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod C).sep (fun p ↦ ∃ a b c, p = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g)

@[simp]
theorem pair_mem_zfComp_iff {A C f g a c : ZFSet.{u}} :
    pair a c ∈ pfaCmp A C f g ↔ a ∈ A ∧ c ∈ C ∧ ∃ b, pair a b ∈ f ∧ pair b c ∈ g := by
  rw [pfaCmp, mem_sep, pair_mem_prod, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨_, b, _, hEq, h1, h2⟩ ↦ ?_,
    fun ⟨b, h1, h2⟩ ↦ ⟨a, b, c, rfl, h1, h2⟩⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hEq
  exact ⟨b, h1, h2⟩

theorem zfComp_isFunc {A B C f g : ZFSet.{u}} (hf : IsFunc A B f) (hg : IsFunc B C g) :
    IsFunc A C (pfaCmp A C f g) := by
  refine ⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦ ?_⟩
  obtain ⟨b, hab, _⟩ := hf.2 a ha
  have hb : b ∈ B := (pair_mem_prod.mp (hf.1 hab)).2
  obtain ⟨c, hbc, _⟩ := hg.2 b hb
  have hc : c ∈ C := (pair_mem_prod.mp (hg.1 hbc)).2
  refine ⟨c, pair_mem_zfComp_iff.mpr ⟨ha, hc, b, hab, hbc⟩, fun c' hc' ↦ ?_⟩
  obtain ⟨_, _, b', hab', hb'c'⟩ := pair_mem_zfComp_iff.mp hc'
  have hbEq : b' = b := (hf.2 a ha).unique hab' hab
  exact (hg.2 b hb).unique (hbEq ▸ hb'c') hbc

theorem pfaCmp_isZFInj {A B C f g : ZFSet.{u}}
    (hf : IsZFInjection A B f) (hg : IsZFInjection B C g) :
    IsZFInjection A C (pfaCmp A C f g) := by
  refine ⟨zfComp_isFunc hf.1 hg.1, fun a₁ ha₁ a₂ ha₂ c h1 h2 ↦ ?_⟩
  obtain ⟨_, _, b₁, hf1, hg1⟩ := pair_mem_zfComp_iff.mp h1
  obtain ⟨_, _, b₂, hf2, hg2⟩ := pair_mem_zfComp_iff.mp h2
  have hb1 : b₁ ∈ B := (pair_mem_prod.mp (hf.1.1 hf1)).2
  have hb2 : b₂ ∈ B := (pair_mem_prod.mp (hf.1.1 hf2)).2
  exact hf.2 a₁ ha₁ a₂ ha₂ b₁ hf1 ((hg.2 b₁ hb1 b₂ hb2 c hg1 hg2) ▸ hf2)

theorem pfaCmp_isZFBij {A B C f g : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hg : IsZFBijection B C g) :
    IsZFBijection A C (pfaCmp A C f g) :=
  let hi := pfaCmp_isZFInj hf.isZFInjection hg.isZFInjection
  ⟨hi.1, hi.2, fun c hc ↦ let ⟨b, hb, hbc⟩ := hg.2.2 c hc; let ⟨a, ha, hab⟩ := hf.2.2 b hb
    ⟨a, ha, pair_mem_zfComp_iff.mpr ⟨ha, hc, b, hab, hbc⟩⟩⟩

/-- Converse relation `f⁻¹` on `B × A`. -/
noncomputable def pfaIv (B A f : ZFSet.{u}) : ZFSet.{u} :=
  (B.prod A).sep (fun p ↦ ∃ b a, p = pair b a ∧ pair a b ∈ f)

@[simp]
theorem pair_mem_zfInv_iff {B A f b a : ZFSet.{u}} :
    pair b a ∈ pfaIv B A f ↔ b ∈ B ∧ a ∈ A ∧ pair a b ∈ f := by
  rw [pfaIv, mem_sep, pair_mem_prod, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, _, hEq, h⟩ ↦ ?_, fun h ↦ ⟨b, a, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hEq
  exact h

theorem pfaIv_isZFBij {A B f : ZFSet.{u}} (hf : IsZFBijection A B f) :
    IsZFBijection B A (pfaIv B A f) := by
  refine ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun b hb ↦ ?_⟩, fun b₁ hb₁ b₂ hb₂ a h1 h2 ↦ ?_,
    fun a ha ↦ ?_⟩
  · obtain ⟨a, ha, hab⟩ := hf.2.2 b hb
    refine ⟨a, pair_mem_zfInv_iff.mpr ⟨hb, ha, hab⟩, fun a' ha' ↦ ?_⟩
    obtain ⟨_, ha'A, ha'b⟩ := pair_mem_zfInv_iff.mp ha'
    exact hf.2.1 a' ha'A a ha b ha'b hab
  · obtain ⟨_, haA, h1'⟩ := pair_mem_zfInv_iff.mp h1
    obtain ⟨_, _, h2'⟩ := pair_mem_zfInv_iff.mp h2
    exact (hf.1.2 a haA).unique h1' h2'
  · obtain ⟨b, hab, _⟩ := hf.1.2 a ha
    have hb : b ∈ B := (pair_mem_prod.mp (hf.1.1 hab)).2
    exact ⟨b, hb, pair_mem_zfInv_iff.mpr ⟨hb, ha, hab⟩⟩

/-- Transitive closure $\mathrm{trcl}(x) = \bigcup_{n < \omega} \bigcup^n x$. -/
noncomputable def trcl (x : ZFSet.{u}) : ZFSet.{u} :=
  iUnion fun n : ℕ ↦ Nat.rec x (fun _ s ↦ s ∪ s.sUnion) n

@[simp]
theorem mem_trcl_iff {x z : ZFSet.{u}} :
    z ∈ trcl x ↔ ∃ n : ℕ, z ∈ (Nat.rec x (fun _ s ↦ s ∪ s.sUnion) n : ZFSet.{u}) :=
  mem_iUnion

theorem subset_trcl (x : ZFSet.{u}) : x ⊆ trcl x := fun _ hz ↦
  mem_trcl_iff.mpr ⟨0, hz⟩

theorem isTransitive_trcl (x : ZFSet.{u}) : (trcl x).IsTransitive := by
  intro y hy z hzy
  obtain ⟨n, hyn⟩ := mem_trcl_iff.mp hy
  exact mem_trcl_iff.mpr ⟨n + 1, mem_union.mpr (.inr (mem_sUnion.mpr ⟨y, hyn, hzy⟩))⟩

theorem trcl_subset_of_isTransitive {x T : ZFSet.{u}} (hT : T.IsTransitive) (hxT : x ⊆ T) :
    trcl x ⊆ T := by
  intro z hz
  obtain ⟨n, hzn⟩ := mem_trcl_iff.mp hz
  clear hz
  induction n generalizing z with
  | zero => exact hxT hzn
  | succ k ih =>
    rcases mem_union.mp hzn with hk | hu
    · exact ih hk
    · obtain ⟨y, hyk, hzy⟩ := mem_sUnion.mp hu
      exact hT y (ih hyk) hzy

/-- Immediate `E`-predecessors of `a` inside `A`. -/
noncomputable def predRel (A E a : ZFSet.{u}) : ZFSet.{u} :=
  A.sep (fun b ↦ pair b a ∈ E)

@[simp]
theorem mem_predRel_iff {A E a b : ZFSet.{u}} : b ∈ predRel A E a ↔ b ∈ A ∧ pair b a ∈ E :=
  mem_sep

/-- Transitive `E`-predecessors of `a` inside `A`. -/
noncomputable def belowRel (A E a : ZFSet.{u}) : ZFSet.{u} :=
  iUnion fun n : ℕ ↦
    Nat.rec (predRel A E a) (fun _ s ↦ s ∪ A.sep (fun x ↦ ∃ y ∈ s, pair x y ∈ E)) n

@[simp]
theorem mem_belowRel_iff {A E a z : ZFSet.{u}} :
    z ∈ belowRel A E a ↔
      ∃ n : ℕ, z ∈ (Nat.rec (predRel A E a)
        (fun _ s ↦ s ∪ A.sep (fun x ↦ ∃ y ∈ s, pair x y ∈ E)) n : ZFSet.{u}) :=
  mem_iUnion

theorem predRel_subset_belowRel (A E a : ZFSet.{u}) : predRel A E a ⊆ belowRel A E a :=
  fun _ hz ↦ mem_belowRel_iff.mpr ⟨0, hz⟩

theorem belowRel_subset (A E a : ZFSet.{u}) : belowRel A E a ⊆ A := by
  intro z hz
  obtain ⟨n, hzn⟩ := mem_belowRel_iff.mp hz
  clear hz
  induction n generalizing z with
  | zero => exact (mem_predRel_iff.mp hzn).1
  | succ k ih =>
    rcases mem_union.mp hzn with hk | hu
    · exact ih hk
    · exact (mem_sep.mp hu).1

theorem belowRel_downward_closed {A E a x y : ZFSet.{u}} (hy : y ∈ belowRel A E a)
    (hx : x ∈ A) (hxy : pair x y ∈ E) : x ∈ belowRel A E a := by
  obtain ⟨n, hyn⟩ := mem_belowRel_iff.mp hy
  exact mem_belowRel_iff.mpr ⟨n + 1, mem_union.mpr (.inr (mem_sep.mpr ⟨hx, y, hyn, hxy⟩))⟩

theorem belowRel_subset_of_downward_closed {A E a T : ZFSet.{u}} (hpred : predRel A E a ⊆ T)
    (hdown : ∀ x ∈ A, ∀ y ∈ T, pair x y ∈ E → x ∈ T) : belowRel A E a ⊆ T := by
  intro z hz
  obtain ⟨n, hzn⟩ := mem_belowRel_iff.mp hz
  clear hz
  induction n generalizing z with
  | zero => exact hpred hzn
  | succ k ih =>
    rcases mem_union.mp hzn with hk | hu
    · exact ih hk
    · obtain ⟨hxA, y, hyk, hxy⟩ := mem_sep.mp hu
      exact hdown z hxA y (ih hyk) hxy

/-- Membership relation `{⟨u, v⟩ ∈ A × A | u ∈ v}` restricted to `A`. -/
noncomputable def epsRel (A : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep (fun p ↦ ∃ u ∈ A, ∃ v ∈ A, p = pair u v ∧ u ∈ v)

@[simp]
theorem pair_mem_epsRel_iff {A u v : ZFSet.{u}} :
    pair u v ∈ epsRel A ↔ u ∈ A ∧ v ∈ A ∧ u ∈ v := by
  rw [epsRel, mem_sep, pair_mem_prod, and_assoc]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ⟨fun ⟨_, _, _, _, hp, huv⟩ ↦ ?_,
    fun huv ↦ ⟨u, hu, v, hv, rfl, huv⟩⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hp
  exact huv

theorem wellFounded_epsRel (A : ZFSet.{u}) :
    WellFounded (fun u v : A ↦ pair u.val v.val ∈ epsRel A) :=
  Subrelation.wf (r := InvImage (· < ·) (fun u : A ↦ u.val.rank))
    (fun {_ _} huv ↦ rank_lt_of_mem (pair_mem_epsRel_iff.mp huv).2.2)
    (InvImage.wf _ wellFounded_lt)

end ZFSet

namespace ZFClass

section BasicUniformDef

theorem pfa_pairL_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)

theorem pfa_pairR_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

theorem uDef_sub : UniformDef IsTransitiveClass 2 (fun _ xs ↦ (xs 0).val ⊆ (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦
    ⟨fun h _ ha ↦ h ha, fun h z hz ↦ h ⟨z, hM.mem_of_mem (xs 0).property hz⟩ hz⟩)
    (UniformDef.all ((UniformDef.of_mem 0 1).imp (UniformDef.of_mem 0 2)))

theorem uDef_isEmpty : UniformDef IsTransitiveClass 1 (fun _ xs ↦ (xs 0).val = ∅) :=
  UniformDef.congr (fun _ hM xs ↦
    ⟨fun h a ha ↦ ZFSet.notMem_empty a.val (h ▸ ha),
     fun h ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 0).property hz⟩ hz).elim,
       fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 1).not))

theorem uDef_isUpair :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = {(xs 0).val, (xs 1).val}) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], by simp [h]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ha
        exact ha.imp Subtype.ext Subtype.ext⟩,
      fun ⟨⟨h0, h1⟩, ha⟩ ↦ ZFSet.ext fun z ↦ by
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
        exact ⟨fun hz ↦ (ha ⟨z, hM.mem_of_mem (xs 2).property hz⟩ hz).imp (congrArg Subtype.val)
            (congrArg Subtype.val), fun h ↦ h.elim (· ▸ h0) (· ▸ h1)⟩⟩)
    (((UniformDef.of_mem 0 2).and (UniformDef.of_mem 1 2)).and
      (UniformDef.all ((UniformDef.of_mem 0 3).imp
        ((UniformDef.of_eq 0 1).or (UniformDef.of_eq 0 2)))))

theorem uDef_isPair :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = ZFSet.pair (xs 0).val (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨{(xs 0).val}, hM.mem_of_mem (xs 2).property (h ▸ ZFSet.mem_insert _ _)⟩,
      ⟨{(xs 0).val, (xs 1).val}, hM.mem_of_mem (xs 2).property
        (h ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩, ⟨by ext; simp, rfl⟩, h⟩,
      fun ⟨_, _, ⟨hs, hq⟩, hp⟩ ↦ by rw [hp, hs, hq, ZFSet.pair]; congr 1; ext; simp⟩)
    (UniformDef.ex (UniformDef.ex (((uDef_isUpair.relabel ![2, 2, 1]).and
      (uDef_isUpair.relabel ![2, 3, 0])).and (uDef_isUpair.relabel ![1, 0, 4]))))

theorem uDef_pairMem :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦
    ⟨fun h ↦ ⟨⟨_, hM.mem_of_mem (xs 2).property h⟩, h, rfl⟩, fun ⟨_, hp, e⟩ ↦ e ▸ hp⟩)
    (UniformDef.ex ((UniformDef.of_mem 0 3).and (uDef_isPair.relabel ![1, 2, 0])))

theorem mDef_pairMem_const {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (c : M) (i j : Fin n) : ModelDef M n (fun xs ↦ ZFSet.pair (xs i).val (xs j).val ∈ c.val) :=
  (((uDef_pairMem.toModelDef hM).relabel ![1, 2, 0]).fix c).relabel ![i, j]

theorem uDef_isInsert :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = insert (xs 0).val (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], fun a ha ↦ by simp [h, ha]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff] at ha; exact ha.imp Subtype.ext id⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_insert_iff]
        exact ⟨fun hz ↦ (h2 ⟨z, hM.mem_of_mem (xs 2).property hz⟩ hz).imp (congrArg Subtype.val) id,
          fun h ↦ h.elim (· ▸ h0) fun hz ↦ h1 ⟨z, hM.mem_of_mem (xs 1).property hz⟩ hz⟩⟩)
    (((UniformDef.of_mem 0 2).and
        (UniformDef.all ((UniformDef.of_mem 0 2).imp (UniformDef.of_mem 0 3)))).and
      (UniformDef.all ((UniformDef.of_mem 0 3).imp
        ((UniformDef.of_eq 0 1).or (UniformDef.of_mem 0 2)))))

theorem uDef_isUnion :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = (xs 0).val ∪ (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by simp [h, ZFSet.mem_union], fun h ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_union]
      exact ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 2).property hz⟩).mp hz,
        fun hz ↦ hz.elim (fun h0 ↦ (h ⟨z, hM.mem_of_mem (xs 0).property h0⟩).mpr (.inl h0))
          (fun h1 ↦ (h ⟨z, hM.mem_of_mem (xs 1).property h1⟩).mpr (.inr h1))⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 3).iff
      ((UniformDef.of_mem 0 1).or (UniformDef.of_mem 0 2))))

theorem uDef_isSUnion :
    UniformDef IsTransitiveClass 2 (fun _ xs ↦ (xs 1).val = ZFSet.sUnion (xs 0).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by
        rw [h, ZFSet.mem_sUnion]
        exact ⟨fun ⟨y, hy, hay⟩ ↦ ⟨⟨y, hM.mem_of_mem (xs 0).property hy⟩, hy, hay⟩,
          fun ⟨y, hy, hay⟩ ↦ ⟨y.val, hy, hay⟩⟩,
      fun h ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_sUnion]
        exact ⟨fun hz ↦ let ⟨y, hy, hzy⟩ := (h ⟨z, hM.mem_of_mem (xs 1).property hz⟩).mp hz
            ⟨y.val, hy, hzy⟩,
          fun ⟨y, hy, hzy⟩ ↦ (h ⟨z, hM.mem_of_mem (hM.mem_of_mem (xs 0).property hy) hzy⟩).mpr
            ⟨⟨y, hM.mem_of_mem (xs 0).property hy⟩, hy, hzy⟩⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 2).iff
      (UniformDef.ex ((UniformDef.of_mem 0 2).and (UniformDef.of_mem 1 0)))))

theorem uDef_isSdiff :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = (xs 0).val \ (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by simp [h, ZFSet.mem_sdiff], fun h ↦ ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sdiff]
      exact ⟨fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 2).property hz⟩).mp hz,
        fun hz ↦ (h ⟨z, hM.mem_of_mem (xs 0).property hz.1⟩).mpr hz⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 3).iff
      ((UniformDef.of_mem 0 1).and (UniformDef.of_mem 0 2).not)))

theorem uDef_isProd :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val = (xs 0).val.prod (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨fun p hp ↦ let ⟨a, ha, b, hb, hpeq⟩ := ZFSet.mem_prod.mp (h ▸ hp)
        ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, hM.mem_of_mem
            (xs 1).property hb⟩, hb, hpeq⟩,
      fun a ha b hb ↦ h ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩,
      fun ⟨h1, h2⟩ ↦ ZFSet.ext fun p ↦ by
        rw [ZFSet.mem_prod]
        exact ⟨fun hp ↦ let ⟨a, ha, b, hb, hpeq⟩ := h1 ⟨p, hM.mem_of_mem (xs 2).property hp⟩ hp
            ⟨a.val, ha, b.val, hb, hpeq⟩,
          fun ⟨a, ha, b, hb, hpeq⟩ ↦ hpeq ▸ h2 ⟨a, hM.mem_of_mem (xs 0).property ha⟩ ha
            ⟨b, hM.mem_of_mem (xs 1).property hb⟩ hb⟩⟩)
    ((UniformDef.all ((UniformDef.of_mem 0 3).imp
        (UniformDef.ex ((UniformDef.of_mem 0 2).and
          (UniformDef.ex ((UniformDef.of_mem 0 4).and (uDef_isPair.relabel ![1, 0, 2]))))))).and
      (UniformDef.all ((UniformDef.of_mem 0 1).imp
        (UniformDef.all ((UniformDef.of_mem 0 3).imp (uDef_pairMem.relabel ![1, 0, 4]))))))

theorem uDef_isPowersetM :
    UniformDef IsTransitiveClass 2 (fun M xs ↦ (xs 1).val = powersetM M (xs 0).val) :=
  UniformDef.congr (fun M hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h y ↦ by simp [h, mem_powersetM_iff, y.property], fun h ↦ ZFSet.ext fun y ↦ by
      rw [mem_powersetM_iff]
      exact ⟨fun hy ↦ ⟨(h ⟨y, hM.mem_of_mem (xs 1).property hy⟩).mp hy, hM.mem_of_mem
          (xs 1).property hy⟩,
        fun ⟨hsub, hyM⟩ ↦ (h ⟨y, hyM⟩).mpr hsub⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 2).iff (uDef_sub.relabel ![0, 1])))

theorem uDef_isFunc :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ ZFSet.IsFunc (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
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
    ((UniformDef.all ((UniformDef.of_mem 0 3).imp (UniformDef.ex ((UniformDef.of_mem 0 2).and
      (UniformDef.ex ((UniformDef.of_mem 0 4).and (uDef_isPair.relabel ![1, 0, 2]))))))).and
    (UniformDef.all ((UniformDef.of_mem 0 1).imp (UniformDef.ex ((UniformDef.of_mem 0 3).and
      ((uDef_pairMem.relabel ![1, 0, 4]).and (UniformDef.all ((UniformDef.of_mem 0 4).imp
        ((uDef_pairMem.relabel ![2, 0, 5]).imp (UniformDef.of_eq 0 1))))))))))

theorem uDef_isPartialFunc :
    UniformDef IsTransitiveClass 1 (fun _ xs ↦ ZFSet.IsZFPartialFunc (xs 0).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.isZFPartialFunc_iff]
    refine ⟨fun ⟨hp, hu⟩ ↦ ⟨fun p hpf ↦ let ⟨a, b, hEq⟩ := hp p.val hpf
        ⟨⟨a, pfa_pairL_mem hM (hEq ▸ p.property)⟩, ⟨b, pfa_pairR_mem hM (hEq ▸ p.property)⟩, hEq⟩,
      fun a b₁ b₂ h1 h2 ↦ Subtype.ext (hu a.val b₁.val b₂.val h1 h2)⟩,
      fun ⟨hp, hu⟩ ↦ ⟨fun p hpf ↦ let ⟨a, b, hEq⟩ := hp ⟨p, hM.mem_of_mem (xs 0).property hpf⟩ hpf
        ⟨a.val, b.val, hEq⟩, fun a b₁ b₂ h1 h2 ↦ congrArg Subtype.val
        (hu ⟨a, pfa_pairL_mem hM (hM.mem_of_mem (xs 0).property h1)⟩
          ⟨b₁, pfa_pairR_mem hM (hM.mem_of_mem (xs 0).property h1)⟩
          ⟨b₂, pfa_pairR_mem hM (hM.mem_of_mem (xs 0).property h2)⟩ h1 h2)⟩⟩)
    ((UniformDef.all ((UniformDef.of_mem 0 1).imp
        (UniformDef.ex (UniformDef.ex (uDef_isPair.relabel ![1, 0, 2]))))).and
      (UniformDef.all (UniformDef.all (UniformDef.all
        ((uDef_pairMem.relabel ![2, 1, 3]).imp
          ((uDef_pairMem.relabel ![2, 0, 3]).imp (UniformDef.of_eq 1 0)))))))

theorem uDef_isDom :
    UniformDef IsTransitiveClass 2 (fun _ xs ↦ (xs 1).val = ZFSet.pfaDm (xs 0).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h a ↦ by
        rw [h, ZFSet.pfa_mem_dom_i]
        exact ⟨fun ⟨b, hab⟩ ↦ ⟨⟨b, pfa_pairR_mem hM (hM.mem_of_mem (xs 0).property hab)⟩, hab⟩,
          fun ⟨b, hab⟩ ↦ ⟨b.val, hab⟩⟩,
      fun h ↦ ZFSet.ext fun a ↦ by
        rw [ZFSet.pfa_mem_dom_i]
        exact ⟨fun ha ↦ let ⟨b, hab⟩ :=
            (h ⟨a, hM.mem_of_mem (xs 1).property ha⟩).mp ha; ⟨b.val, hab⟩,
          fun ⟨b, hab⟩ ↦ (h ⟨a, pfa_pairL_mem hM (hM.mem_of_mem (xs 0).property hab)⟩).mpr
            ⟨⟨b, pfa_pairR_mem hM (hM.mem_of_mem (xs 0).property hab)⟩, hab⟩⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 2).iff
      (UniformDef.ex (uDef_pairMem.relabel ![1, 0, 2]))))

theorem uDef_isRan :
    UniformDef IsTransitiveClass 2 (fun _ xs ↦ (xs 1).val = ZFSet.pfaRn (xs 0).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h b ↦ by
        rw [h, ZFSet.pfa_mem_ran_i]
        exact ⟨fun ⟨a, hab⟩ ↦ ⟨⟨a, pfa_pairL_mem hM (hM.mem_of_mem (xs 0).property hab)⟩, hab⟩,
          fun ⟨a, hab⟩ ↦ ⟨a.val, hab⟩⟩,
      fun h ↦ ZFSet.ext fun b ↦ by
        rw [ZFSet.pfa_mem_ran_i]
        exact ⟨fun hb ↦ let ⟨a, hab⟩ :=
            (h ⟨b, hM.mem_of_mem (xs 1).property hb⟩).mp hb; ⟨a.val, hab⟩,
          fun ⟨a, hab⟩ ↦ (h ⟨b, pfa_pairR_mem hM (hM.mem_of_mem (xs 0).property hab)⟩).mpr
            ⟨⟨a, pfa_pairL_mem hM (hM.mem_of_mem (xs 0).property hab)⟩, hab⟩⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 2).iff
      (UniformDef.ex (uDef_pairMem.relabel ![0, 1, 2]))))

theorem uDef_isRestrict :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ (xs 2).val =
        ZFSet.zfRestrict (xs 0).val (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h p ↦ by
        rw [h, ZFSet.mem_zfRestrict_iff]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨a, ha, b, hEq⟩ ↦ ⟨⟨a, hM.mem_of_mem (xs 1).property ha⟩, ha,
            ⟨b, pfa_pairR_mem hM (hEq ▸ p.property)⟩, hEq⟩,
           fun ⟨a, ha, b, hEq⟩ ↦ ⟨a.val, ha, b.val, hEq⟩⟩,
      fun h ↦ ZFSet.ext fun p ↦ by
        rw [ZFSet.mem_zfRestrict_iff]
        exact ⟨fun hp ↦ let ⟨hp0, a, ha, b, hEq⟩ := (h ⟨p, hM.mem_of_mem (xs 2).property hp⟩).mp hp
            ⟨hp0, a.val, ha, b.val, hEq⟩,
          fun ⟨hp0, a, ha, b, hEq⟩ ↦ (h ⟨p, hM.mem_of_mem (xs 0).property hp0⟩).mpr
            ⟨hp0, ⟨a, hM.mem_of_mem (xs 1).property ha⟩, ha,
              ⟨b, pfa_pairR_mem hM (hEq ▸ hM.mem_of_mem (xs 0).property hp0)⟩, hEq⟩⟩⟩)
    (UniformDef.all ((UniformDef.of_mem 0 3).iff
      ((UniformDef.of_mem 0 1).and (UniformDef.ex ((UniformDef.of_mem 0 3).and
        (UniformDef.ex (uDef_isPair.relabel ![1, 0, 2])))))))

theorem uDef_isInj :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ ZFSet.IsZFInjection (xs 0).val (xs 1).val
        (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [ZFSet.isZFInjection_iff]
    exact and_congr_right fun _ ↦
      ⟨fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ Subtype.ext (h a₁.val ha₁ a₂.val ha₂ b.val hb₁ hb₂),
       fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ congrArg Subtype.val
        (h ⟨a₁, hM.mem_of_mem (xs 0).property ha₁⟩ ha₁ ⟨a₂, hM.mem_of_mem (xs 0).property ha₂⟩ ha₂
          ⟨b, pfa_pairR_mem hM (hM.mem_of_mem (xs 2).property hb₁)⟩ hb₁ hb₂)⟩)
    (uDef_isFunc.and (UniformDef.all ((UniformDef.of_mem 0 1).imp
      (UniformDef.all ((UniformDef.of_mem 0 2).imp
        (UniformDef.all ((uDef_pairMem.relabel ![2, 0, 5]).imp
          ((uDef_pairMem.relabel ![1, 0, 5]).imp (UniformDef.of_eq 2 1)))))))))

theorem uDef_isBij :
    UniformDef IsTransitiveClass 3 (fun _ xs ↦ ZFSet.IsZFBijection (xs 0).val (xs 1).val
        (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [ZFSet.isZFBijection_iff, ZFSet.isZFInjection_iff, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h b hb ↦ let ⟨a, ha, hp⟩ := h b.val hb; ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, hp⟩,
       fun h b hb ↦ let ⟨a, ha, hp⟩ := h ⟨b, hM.mem_of_mem (xs 1).property hb⟩ hb; ⟨a.val, ha, hp⟩⟩)
    (uDef_isInj.and (UniformDef.all ((UniformDef.of_mem 0 2).imp
      (UniformDef.ex ((UniformDef.of_mem 0 2).and (uDef_pairMem.relabel ![0, 1, 4]))))))

theorem uDef_isTransitive :
    UniformDef IsTransitiveClass 1 (fun _ xs ↦ (xs 0).val.IsTransitive) :=
  UniformDef.congr (fun _ hM xs ↦
    ⟨fun htr _ hu _ hv ↦ htr.mem_trans hv hu,
     fun h y hy z hz ↦ h ⟨y, hM.mem_of_mem (xs 0).property hy⟩ hy
       ⟨z, hM.mem_of_mem (hM.mem_of_mem (xs 0).property hy) hz⟩ hz⟩)
    (UniformDef.all ((UniformDef.of_mem 0 1).imp
      (UniformDef.all ((UniformDef.of_mem 0 1).imp (UniformDef.of_mem 0 2)))))

theorem uDef_isOrd :
    UniformDef IsTransitiveClass 1 (fun _ xs ↦ (xs 0).val.IsOrdinal) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    exact and_congr_right fun _ ↦
      ⟨fun hm u hu v hv w hw ↦ (hm u.val hu).mem_trans hw hv,
       fun h2 u hu y hy z hz ↦
         let huM := hM.mem_of_mem (xs 0).property hu; let hyM := hM.mem_of_mem huM hy
         h2 ⟨u, huM⟩ hu ⟨y, hyM⟩ hy ⟨z, hM.mem_of_mem hyM hz⟩ hz⟩)
    (uDef_isTransitive.and (UniformDef.all ((UniformDef.of_mem 0 1).imp
      (UniformDef.all ((UniformDef.of_mem 0 1).imp
        (UniformDef.all ((UniformDef.of_mem 0 1).imp (UniformDef.of_mem 0 2))))))))

theorem uDef_isOrdRelIso :
    UniformDef IsTransitiveClass 4
      (fun _ xs ↦ ZFSet.IsZFOrdRelIso (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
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
    (((uDef_isOrd.relabel ![1]).and (uDef_isFunc.relabel ![1, 2, 0])).and
      ((UniformDef.all ((UniformDef.of_mem 0 3).imp
          (UniformDef.ex ((UniformDef.of_mem 0 3).and (uDef_pairMem.relabel ![0, 1, 2]))))).and
        (UniformDef.all ((UniformDef.of_mem 0 2).imp (UniformDef.all ((UniformDef.of_mem 0 3).imp
          (UniformDef.all ((UniformDef.of_mem 0 5).imp (UniformDef.all ((UniformDef.of_mem 0 6).imp
            ((uDef_pairMem.relabel ![3, 1, 4]).imp
              ((uDef_pairMem.relabel ![2, 0, 4]).imp
                ((UniformDef.of_mem 3 2).iff (uDef_pairMem.relabel ![1, 0, 7]))))))))))))))

theorem uDef_isOmega :
    UniformDef IsTransitiveClass.{u} 1 (fun _ xs ↦ (xs 0).val = Ordinal.omega0.toZFSet) := by
  have hchar : ∀ {M : ZFClass.{u}} (hM : M.IsTransitiveClass) (x : M),
      x.val = Ordinal.omega0.toZFSet ↔ x.val.IsOrdinal ∧ (∃ e : M, e.val = ∅ ∧ e.val ∈ x.val) ∧
        (∀ y : M, y.val ∈ x.val → ∃ s : M, s.val = insert y.val y.val ∧ s.val ∈ x.val) ∧
        ∀ y : M, y.val ∈ x.val →
            y.val = ∅ ∨ ∃ z : M, z.val ∈ x.val ∧ y.val = insert z.val z.val := by
    intro M hM x
    constructor
    · rintro hEq
      have h0 : (∅ : ZFSet.{u}) ∈ x.val := by
        rw [hEq, ← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
        exact Ordinal.omega0_pos
      refine ⟨hEq ▸ ZFSet.isOrdinal_toZFSet Ordinal.omega0,
        ⟨⟨∅, hM.mem_of_mem x.property h0⟩, rfl, h0⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hEq] at hy
        obtain ⟨α, hα, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp hy
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        have hs : insert y.val y.val ∈ x.val := by
          rw [← hyEq, ← Ordinal.toZFSet_add_one, hEq, Ordinal.toZFSet_mem_toZFSet_iff]
          exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1)
        exact ⟨⟨_, hM.mem_of_mem x.property hs⟩, rfl, hs⟩
      · rw [hEq] at hy
        obtain ⟨α, hα, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp hy
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        cases n with
        | zero => exact .inl (hyEq.symm.trans Ordinal.toZFSet_zero)
        | succ k =>
          have hk : (k : Ordinal.{u}).toZFSet ∈ x.val := by
            rw [hEq, Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 k
          exact .inr ⟨⟨_, hM.mem_of_mem x.property hk⟩, hk, by
            rw [← hyEq, Nat.cast_add_one, Ordinal.toZFSet_add_one]⟩
    · rintro ⟨hord, ⟨e, he0, hex⟩, hsucc, hpred⟩
      have hnat : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ x.val := by
        intro n; induction n with
        | zero => simpa [Ordinal.toZFSet_zero] using he0 ▸ hex
        | succ k ih =>
          obtain ⟨s, hsEq, hsx⟩ := hsucc ⟨_, hM.mem_of_mem x.property ih⟩ ih
          simpa [Nat.cast_add_one, Ordinal.toZFSet_add_one] using hsEq ▸ hsx
      have hge : Ordinal.omega0 ≤ x.val.rank := by
        rw [← Ordinal.toZFSet_subset_toZFSet_iff, hord.toZFSet_rank_eq]
        intro z hz
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
        exact hnat n
      rcases hge.eq_or_lt with hEq | hlt
      · rw [← hord.toZFSet_rank_eq, hEq]
      · have homx : Ordinal.omega0.toZFSet ∈ x.val :=
          hord.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        rcases hpred ⟨_, hM.mem_of_mem x.property homx⟩ homx with h0 | ⟨z, hzx, hEq⟩
        · exact absurd (Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm))
            Ordinal.omega0_pos.ne'
        · have hzord := hord.mem hzx
          have hsuccEq : Ordinal.omega0 = z.val.rank + 1 := Ordinal.toZFSet_injective <| by
            rw [Ordinal.toZFSet_add_one, hzord.toZFSet_rank_eq]; exact hEq
          have hzlt : z.val.rank < Ordinal.omega0 := hsuccEq ▸ lt_add_one z.val.rank
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hzlt
          have hlt2 : (n : Ordinal.{u}) + 1 < Ordinal.omega0 := by
            exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1)
          exact (hlt2.ne (hn ▸ hsuccEq.symm)).elim
  exact UniformDef.congr (fun _ hM xs ↦ by
    simpa [Function.comp_apply] using hchar hM (xs 0)) <|
    uDef_isOrd.and <|
    (UniformDef.ex ((uDef_isEmpty.relabel ![0]).and (UniformDef.of_mem 0 1))).and <|
    (UniformDef.all ((UniformDef.of_mem 0 1).imp
      (UniformDef.ex ((uDef_isInsert.relabel ![1, 1, 0]).and (UniformDef.of_mem 0 2))))).and <|
    (UniformDef.all ((UniformDef.of_mem 0 1).imp
      ((uDef_isEmpty.relabel ![0]).or
        (UniformDef.ex ((UniformDef.of_mem 0 2).and (uDef_isInsert.relabel ![0, 0, 1]))))))

theorem uDef_isForcingPoset :
    UniformDef IsTransitiveClass 3
      (fun _ xs ↦ ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨hone, hsub, hrefl, htrans, htop⟩
      refine ⟨hone, fun z hz ↦ let ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (hsub hz)
          ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, hM.mem_of_mem
              (xs 0).property hb⟩, hb, hEq⟩,
        fun p hp ↦ hrefl p.val hp,
        fun p hp q hq r hr hpq hqr ↦ htrans p.val hp q.val hq r.val hr hpq hqr,
        fun p hp ↦ htop p.val hp⟩
    · rintro ⟨hone, hsub, hrefl, htrans, htop⟩
      refine ⟨hone, fun z hz ↦ ?_,
        fun p hp ↦ hrefl ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp,
        fun p hp q hq r hr hpq hqr ↦
          htrans ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp ⟨q, hM.mem_of_mem (xs 0).property hq⟩ hq
            ⟨r, hM.mem_of_mem (xs 0).property hr⟩ hr hpq hqr,
        fun p hp ↦ htop ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp⟩
      obtain ⟨a, ha, b, hb, hEq⟩ := hsub ⟨z, hM.mem_of_mem (xs 1).property hz⟩ hz
      change z = ZFSet.pair a.val b.val at hEq
      rw [hEq]
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)
    ((UniformDef.of_mem 2 0).and <|
      (UniformDef.all ((UniformDef.of_mem 0 2).imp (UniformDef.ex ((UniformDef.of_mem 0 2).and
        (UniformDef.ex ((UniformDef.of_mem 0 3).and (uDef_isPair.relabel ![1, 0, 2]))))))).and <|
      (UniformDef.all ((UniformDef.of_mem 0 1).imp (uDef_pairMem.relabel ![0, 0, 2]))).and <|
      (UniformDef.all ((UniformDef.of_mem 0 1).imp (UniformDef.all ((UniformDef.of_mem 0 2).imp
        (UniformDef.all ((UniformDef.of_mem 0 3).imp ((uDef_pairMem.relabel ![2, 1, 4]).imp
          ((uDef_pairMem.relabel ![1, 0, 4]).imp (uDef_pairMem.relabel ![2, 0, 4]))))))))).and <|
      (UniformDef.all ((UniformDef.of_mem 0 1).imp (uDef_pairMem.relabel ![0, 3, 2]))))

theorem uDef_isDense :
    UniformDef IsTransitiveClass 3
      (fun _ xs ↦ IsModelDenseSubset (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [isModelDenseSubset_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦
      ⟨fun h p hp ↦
          let ⟨d, hd, hdp⟩ := h p.val hp
          ⟨⟨d, hM.mem_of_mem (xs 2).property hd⟩, hd, hdp⟩,
       fun h p hp ↦
          let ⟨d, hd, hdp⟩ := h ⟨p, hM.mem_of_mem (xs 0).property hp⟩ hp
          ⟨d.val, hd, hdp⟩⟩)
    ((uDef_sub.relabel ![2, 0]).and (UniformDef.all ((UniformDef.of_mem 0 1).imp
      (UniformDef.ex ((UniformDef.of_mem 0 4).and (uDef_pairMem.relabel ![0, 1, 3]))))))

theorem uDef_isModelFilter :
    UniformDef IsTransitiveClass 4
      (fun _ xs ↦ IsModelFilterIn (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [isModelFilterIn_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact ⟨fun h p hp q hq hpq ↦ h p.val hp q.val hq hpq,
        fun h p hp q hq hpq ↦
          h ⟨p, hM.mem_of_mem (xs 3).property hp⟩ hp ⟨q, hM.mem_of_mem (xs 0).property hq⟩ hq hpq⟩
    · exact ⟨fun h p hp q hq ↦
          let ⟨r, hr, hrp, hrq⟩ := h p.val hp q.val hq
          ⟨⟨r, hM.mem_of_mem (xs 3).property hr⟩, hr, hrp, hrq⟩,
        fun h p hp q hq ↦
          let ⟨r, hr, hrp, hrq⟩ :=
            h ⟨p, hM.mem_of_mem (xs 3).property hp⟩ hp ⟨q, hM.mem_of_mem (xs 3).property hq⟩ hq
          ⟨r.val, hr, hrp, hrq⟩⟩)
    ((uDef_sub.relabel ![3, 0]).and <| (UniformDef.of_mem 2 3).and <|
      (UniformDef.all ((UniformDef.of_mem 0 4).imp (UniformDef.all ((UniformDef.of_mem 0 2).imp
        ((uDef_pairMem.relabel ![1, 0, 3]).imp (UniformDef.of_mem 0 5)))))).and <|
      (UniformDef.all ((UniformDef.of_mem 0 4).imp (UniformDef.all ((UniformDef.of_mem 0 5).imp
        (UniformDef.ex ((UniformDef.of_mem 0 6).and
          ((uDef_pairMem.relabel ![0, 2, 4]).and (uDef_pairMem.relabel ![0, 1, 4])))))))))

end BasicUniformDef

/-! ### 3. Closure of `M.IsZFModel` Under Basic Set Operations -/

section ZFClosure
variable {M : ZFClass.{u}}

theorem IsZFModel.pfa_omega0_mem (hM : M.IsZFModel) : Ordinal.omega0.toZFSet ∈ M :=
  ZFSet.omega_eq_toZFSet_omega0 ▸ hM.isRudimentaryClosed.omega_mem

theorem IsZFModel.ord_mem_of_lt (hM : M.IsZFModel) {α β : Ordinal.{u}}
    (hβα : β < α) (hα : α.toZFSet ∈ M) : β.toZFSet ∈ M :=
  hM.isTransitiveClass.mem_of_mem hα (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα)

theorem IsZFModel.succ_ord_mem (hM : M.IsZFModel) {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) :
    (α + 1).toZFSet ∈ M :=
  Ordinal.toZFSet_add_one α ▸ hM.isRudimentaryClosed.succ_mem hα

theorem IsZFModel.funcSpaceM_mem (hM : M.IsZFModel) {A B : ZFSet.{u}}
    (hA : A ∈ M) (hB : B ∈ M) : funcSpaceM M A B ∈ M := by
  let htr := hM.isTransitiveClass
  have hP : powersetM M (A.prod B) ∈ M :=
    hM.powersetM_mem (hM.isRudimentaryClosed.prod_mem hA hB)
  have hdef : ModelDef M 1 (fun xs ↦ ZFSet.IsFunc A B (xs 0).val) :=
    ModelDef.congr (fun xs ↦ by simp) <|
      (((uDef_isFunc.toModelDef htr).fix ⟨A, hA⟩).fix ⟨B, hB⟩)
  exact hdef.sep_mem htr hM.satisfiesComprehension hP

theorem IsZFModel.zfDom_mem (hM : M.IsZFModel) {f : ZFSet.{u}} (hf : f ∈ M) :
    ZFSet.pfaDm f ∈ M := by
  let htr := hM.isTransitiveClass
  have hU : f.sUnion.sUnion ∈ M :=
    hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem hf)
  have hdef : ModelDef M 1 (fun xs ↦ ∃ b, ZFSet.pair (xs 0).val b ∈ f) :=
    ModelDef.congr (fun xs ↦
      ⟨fun ⟨b, hb⟩ ↦ ⟨⟨b, pfa_pairR_mem htr (htr.mem_of_mem hf hb)⟩, hb⟩,
       fun ⟨b, hb⟩ ↦ ⟨b.val, hb⟩⟩) <|
      ModelDef.ex (mDef_pairMem_const htr ⟨f, hf⟩ 1 0)
  exact hdef.sep_mem htr hM.satisfiesComprehension hU

theorem IsZFModel.zfRan_mem (hM : M.IsZFModel) {f : ZFSet.{u}} (hf : f ∈ M) :
    ZFSet.pfaRn f ∈ M := by
  let htr := hM.isTransitiveClass
  have hU : f.sUnion.sUnion ∈ M :=
    hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem hf)
  have hdef : ModelDef M 1 (fun xs ↦ ∃ a, ZFSet.pair a (xs 0).val ∈ f) :=
    ModelDef.congr (fun xs ↦
      ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, pfa_pairL_mem htr (htr.mem_of_mem hf ha)⟩, ha⟩,
       fun ⟨a, ha⟩ ↦ ⟨a.val, ha⟩⟩) <|
      ModelDef.ex (mDef_pairMem_const htr ⟨f, hf⟩ 0 1)
  exact hdef.sep_mem htr hM.satisfiesComprehension hU

theorem IsZFModel.zfRestrict_mem (hM : M.IsZFModel) {f A : ZFSet.{u}} (hf : f ∈ M) (hA : A ∈ M) :
    ZFSet.zfRestrict f A ∈ M := by
  let htr := hM.isTransitiveClass
  have hdef : ModelDef M 1 (fun xs ↦ ∃ a ∈ A, ∃ b, (xs 0).val = ZFSet.pair a b) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, ha, b, hEq⟩ ↦ ⟨⟨a, htr.mem_of_mem hA ha⟩, ha,
          ⟨b, pfa_pairR_mem htr (hEq ▸ (xs 0).property)⟩, hEq⟩,
        fun ⟨a, ha, b, hEq⟩ ↦ ⟨a.val, ha, b.val, hEq⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and
        (ModelDef.ex ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])))
  exact hdef.sep_mem htr hM.satisfiesComprehension hf

theorem IsZFModel.zfImage_mem (hM : M.IsZFModel) {f A : ZFSet.{u}} (hf : f ∈ M) (hA : A ∈ M) :
    ZFSet.zfImage f A ∈ M := by
  let htr := hM.isTransitiveClass
  have hdef : ModelDef M 1 (fun xs ↦ ∃ a ∈ A, ZFSet.pair a (xs 0).val ∈ f) :=
    ModelDef.congr (fun xs ↦
      ⟨fun ⟨a, ha, hab⟩ ↦ ⟨⟨a, htr.mem_of_mem hA ha⟩, ha, hab⟩,
       fun ⟨a, ha, hab⟩ ↦ ⟨a.val, ha, hab⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and (mDef_pairMem_const htr ⟨f, hf⟩ 0 1))
  exact hdef.sep_mem htr hM.satisfiesComprehension (hM.zfRan_mem hf)

theorem IsZFModel.zfApp_mem (hM : M.IsZFModel) {f a : ZFSet.{u}} (hf : f ∈ M) :
    ZFSet.zfApp f a ∈ M := by
  classical
  by_cases h : ∃ b, ZFSet.pair a b ∈ f
  · simp only [ZFSet.zfApp, h, ↓reduceDIte]
    exact pfa_pairR_mem hM.isTransitiveClass (hM.isTransitiveClass.mem_of_mem hf
      (Classical.choose_spec h))
  · simp only [ZFSet.zfApp, h, ↓reduceDIte]
    exact hM.isRudimentaryClosed.empty_mem

theorem IsZFModel.pfaId_mem (hM : M.IsZFModel) {A : ZFSet.{u}} (hA : A ∈ M) :
    ZFSet.zfId A ∈ M := by
  let htr := hM.isTransitiveClass
  have hdef : ModelDef M 1 (fun xs ↦ ∃ a ∈ A, (xs 0).val = ZFSet.pair a a) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨⟨a, htr.mem_of_mem hA ha⟩, ha, hEq⟩,
        fun ⟨a, ha, hEq⟩ ↦ ⟨a.val, ha, hEq⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and
        ((uDef_isPair.toModelDef htr).relabel ![0, 0, 1]))
  exact hdef.sep_mem htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hA hA)

theorem IsZFModel.pfaComp_mem (hM : M.IsZFModel) {A C f g : ZFSet.{u}}
    (hA : A ∈ M) (hC : C ∈ M) (hf : f ∈ M) (hg : g ∈ M) :
    ZFSet.pfaCmp A C f g ∈ M := by
  let htr := hM.isTransitiveClass
  have hdef : ModelDef M 1 (fun xs ↦ ∃ a b c, (xs 0).val = ZFSet.pair a c ∧
      ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ g) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, b, c, hp, h1, h2⟩ ↦
          ⟨⟨a, pfa_pairL_mem htr (htr.mem_of_mem hf h1)⟩,
           ⟨b, pfa_pairR_mem htr (htr.mem_of_mem hf h1)⟩,
           ⟨c, pfa_pairR_mem htr (htr.mem_of_mem hg h2)⟩, hp, h1, h2⟩,
        fun ⟨a, b, c, hp, h1, h2⟩ ↦ ⟨a.val, b.val, c.val, hp, h1, h2⟩⟩) <|
      ModelDef.ex (ModelDef.ex (ModelDef.ex
        (((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]).and
          ((mDef_pairMem_const htr ⟨f, hf⟩ 2 1).and (mDef_pairMem_const htr ⟨g, hg⟩ 1 0)))))
  exact hdef.sep_mem htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hA hC)

theorem IsZFModel.pfaInv_mem (hM : M.IsZFModel) {B A f : ZFSet.{u}}
    (hB : B ∈ M) (hA : A ∈ M) (hf : f ∈ M) : ZFSet.pfaIv B A f ∈ M := by
  let htr := hM.isTransitiveClass
  have hdef : ModelDef M 1 (fun xs ↦ ∃ b a, (xs 0).val = ZFSet.pair b a ∧ ZFSet.pair a b ∈ f) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨b, a, hp, h1⟩ ↦
          ⟨⟨b, pfa_pairR_mem htr (htr.mem_of_mem hf h1)⟩,
           ⟨a, pfa_pairL_mem htr (htr.mem_of_mem hf h1)⟩, hp, h1⟩,
        fun ⟨b, a, hp, h1⟩ ↦ ⟨b.val, a.val, hp, h1⟩⟩) <|
      ModelDef.ex (ModelDef.ex
        (((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
          (mDef_pairMem_const htr ⟨f, hf⟩ 0 1)))
  exact hdef.sep_mem htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hB hA)

theorem IsZFModel.predRel_mem (hM : M.IsZFModel) {A E a : ZFSet.{u}}
    (hA : A ∈ M) (hE : E ∈ M) (ha : a ∈ M) : ZFSet.predRel A E a ∈ M := by
  let htr := hM.isTransitiveClass
  exact ((mDef_pairMem_const htr ⟨E, hE⟩ 1 0).fix ⟨a, ha⟩).sep_mem htr hM.satisfiesComprehension hA

theorem IsZFModel.epsRel_mem (hM : M.IsZFModel) {A : ZFSet.{u}} (hA : A ∈ M) :
    ZFSet.epsRel A ∈ M := by
  let htr := hM.isTransitiveClass
  exact (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨u, hu, v, hv, hp, huv⟩ ↦ ⟨⟨u, htr.mem_of_mem hA hu⟩, hu,
      ⟨v, htr.mem_of_mem hA hv⟩, hv, hp, huv⟩,
      fun ⟨u, hu, v, hv, hp, huv⟩ ↦ ⟨u.val, hu, v.val, hv, hp, huv⟩⟩) <|
    ModelDef.ex ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and
      (ModelDef.ex ((ModelDef.of_mem_const 0 ⟨A, hA⟩).and
        (((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (ModelDef.of_mem 1 0)))))).sep_mem
      htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hA hA)

end ZFClosure

end ZFClass
