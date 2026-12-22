module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenBasis
public import PaperLib.SetTheory.InnerModel.Constructible

/-!
# $\Delta_0$-Definability and Absoluteness of Jensen's $S$-Hierarchy

Develops a compositional $\Delta_0$ predicate calculus (`ZFSet.IsD0`) over `FirstOrder.Language.set`
and uses it to prove $\Delta_0$-definability of all 17 binary basis operations `basisOp`, the step
operator `basisStep`, the canonical order extension `sNextOrder`, and the cumulative sequence
predicate `IsSOrdSeq`. From this we derive:
* rudimentarity of `sNextOrder` (`ZFSet.isRudimentary_sNextOrder`);
* membership `sOrdSeq ν ∈ jensen α`, `sStage ν ∈ jensen α`, `sOrder ν ∈ jensen α` for `ν < ω * α`.

## Main declarations
* `ZFSet.IsD0`, `ZFSet.IsD0.toBoundedFormula`, `ZFSet.IsD0.isRudimentary_sep`,
  `ZFSet.IsD0.sep_mem_of_comprehension`, `ZFSet.IsD0.replacement_mem`.
* `ZFSet.IsSOrdSeq`, `ZFSet.isSOrdSeq_iff`, `ZFSet.isD0_isSOrdSeq`.
* `ZFSet.isRudimentary_sNextOrder`, `ZFSet.sOrdSeq_mem_jensen`, `ZFSet.sStage_mem_jensen_of_lt`,
  `ZFSet.sOrder_mem_jensen_of_lt`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Compositional $\Delta_0$ Predicate Calculus (`IsD0`) -/

/-- A predicate `P` on `n`-tuples of ZFC sets is $\Delta_0$-definable (`IsD0 n P`) if it is
realized over `(ZFSet.{u}, ∈)` by an `IsDelta0` formula in `Language.set.Formula (Fin n)`. -/
def IsD0 (n : ℕ) (P : (Fin n → ZFSet.{u}) → Prop) : Prop :=
  ∃ φ : Language.set.Formula (Fin n), φ.IsDelta0 ∧ ∀ xs : Fin n → ZFSet.{u}, P xs ↔ φ.Realize xs

/-- Definitional unfolding of `ZFSet.IsD0`. -/
theorem isD0_def (n : ℕ) (P : (Fin n → ZFSet.{u}) → Prop) :
    IsD0 n P =
      (∃ φ : Language.set.Formula (Fin n), φ.IsDelta0 ∧ ∀ xs, P xs ↔ φ.Realize xs) := rfl

@[simp, grind =] theorem isD0_iff {n : ℕ} {P : (Fin n → ZFSet.{u}) → Prop} :
    IsD0 n P ↔ ∃ φ : Language.set.Formula (Fin n), φ.IsDelta0 ∧ ∀ xs, P xs ↔ φ.Realize xs :=
  Iff.rfl

private def bindZero {n : ℕ} (φ : Language.set.Formula (Fin (n + 1))) :
    Language.set.BoundedFormula (Fin n) 1 :=
  BoundedFormula.relabel (Fin.cases (Sum.inr (0 : Fin 1)) (fun i ↦ Sum.inl i)) φ

private lemma bindZero_isDelta0 {n : ℕ} {φ : Language.set.Formula (Fin (n + 1))}
    (hφ : φ.IsDelta0) : (bindZero φ).IsDelta0 :=
  hφ.relabel _

private lemma realize_bindZero {n : ℕ} (φ : Language.set.Formula (Fin (n + 1)))
    (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) :
    (bindZero φ).Realize xs ![a] ↔ φ.Realize (Fin.cons a xs) := by
  rw [bindZero, BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : (Sum.elim xs (![a] ∘ Fin.castAdd 0) ∘
      Fin.cases (Sum.inr (0 : Fin 1)) (fun i : Fin n ↦ Sum.inl i)) = Fin.cons a xs := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ i => rfl
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) h1 (Subsingleton.elim _ _))

theorem IsD0.congr {n : ℕ} {P Q : (Fin n → ZFSet.{u}) → Prop}
    (h : ∀ xs, P xs ↔ Q xs) (hQ : IsD0 n Q) : IsD0 n P :=
  let ⟨φ, hφ, hreal⟩ := hQ; ⟨φ, hφ, fun xs ↦ (h xs).trans (hreal xs)⟩

theorem IsD0.relabel {m n : ℕ} (f : Fin m → Fin n) {R : (Fin m → ZFSet.{u}) → Prop}
    (hR : IsD0 m R) : IsD0 n (fun xs ↦ R (xs ∘ f)) := by
  obtain ⟨φ, hφ, hreal⟩ := hR
  refine ⟨BoundedFormula.relabel (fun i ↦ (Sum.inl (f i) : Fin n ⊕ Fin 0)) φ,
    hφ.relabel _, fun xs ↦ (hreal (xs ∘ f)).trans ?_⟩
  rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_relabel]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) rfl (Subsingleton.elim _ _))

theorem IsD0.of_eq {n : ℕ} (i j : Fin n) : IsD0 n (fun xs ↦ xs i = xs j) :=
  ⟨(Term.var (Sum.inl i)).bdEqual (Term.var (Sum.inl j)),
    BoundedFormula.IsDelta0.equal _ _, fun _ ↦ by simp [Formula.Realize]⟩

theorem IsD0.of_mem {n : ℕ} (i j : Fin n) : IsD0 n (fun xs ↦ xs i ∈ xs j) :=
  ⟨(Term.var (Sum.inl i)).bdMem (Term.var (Sum.inl j)),
    BoundedFormula.IsDelta0.mem _ _,
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

theorem IsD0.bot {n : ℕ} : IsD0 n (fun _ : Fin n → ZFSet.{u} ↦ False) :=
  ⟨⊥, BoundedFormula.isDelta0_bot, fun _ ↦ by simp [Formula.Realize]⟩

theorem IsD0.top {n : ℕ} : IsD0 n (fun _ : Fin n → ZFSet.{u} ↦ True) :=
  ⟨⊤, BoundedFormula.isDelta0_top, fun _ ↦ by simp [Formula.Realize]⟩

theorem IsD0.not {n : ℕ} {P : (Fin n → ZFSet.{u}) → Prop} (hP : IsD0 n P) :
    IsD0 n (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ, hreal⟩ := hP; ⟨φ.not, hφ.not, fun xs ↦ by simp [Formula.Realize, hreal xs]⟩

theorem IsD0.and {n : ℕ} {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsD0 n P) (hQ : IsD0 n Q) :
    IsD0 n (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ, h1⟩ := hP; let ⟨ψ, hψ, h2⟩ := hQ
  ⟨φ ⊓ ψ, hφ.inf hψ, fun xs ↦ by simp [Formula.Realize, h1 xs, h2 xs]⟩

theorem IsD0.or {n : ℕ} {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsD0 n P) (hQ : IsD0 n Q) :
    IsD0 n (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ, h1⟩ := hP; let ⟨ψ, hψ, h2⟩ := hQ
  ⟨φ ⊔ ψ, hφ.sup hψ, fun xs ↦ by simp [Formula.Realize, h1 xs, h2 xs]⟩

theorem IsD0.imp {n : ℕ} {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsD0 n P) (hQ : IsD0 n Q) :
    IsD0 n (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ, h1⟩ := hP; let ⟨ψ, hψ, h2⟩ := hQ
  ⟨φ.imp ψ, hφ.imp hψ, fun xs ↦ by simp [Formula.Realize, h1 xs, h2 xs]⟩

theorem IsD0.iff {n : ℕ} {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsD0 n P) (hQ : IsD0 n Q) :
    IsD0 n (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ, h1⟩ := hP; let ⟨ψ, hψ, h2⟩ := hQ
  ⟨φ.iff ψ, hφ.iff hψ, fun xs ↦ by simp [Formula.Realize, h1 xs, h2 xs]⟩

theorem IsD0.bdAll {n : ℕ} (i : Fin n) {R : (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 1) R) : IsD0 n (fun xs ↦ ∀ a ∈ xs i, R (Fin.cons a xs)) := by
  obtain ⟨φ, hφ, hreal⟩ := hR
  refine ⟨BoundedFormula.bdAll (Term.var (Sum.inl i)) (bindZero φ),
    BoundedFormula.IsDelta0.bdAll _ (bindZero_isDelta0 hφ), fun xs ↦ ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_bdAll]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ (hreal _).trans ?_
  exact (realize_bindZero φ xs a).symm.trans (iff_of_eq (congrArg ((bindZero φ).Realize xs)
    (funext (Fin.forall_fin_one.mpr rfl))))

theorem IsD0.bdEx {n : ℕ} (i : Fin n) {R : (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 1) R) : IsD0 n (fun xs ↦ ∃ a ∈ xs i, R (Fin.cons a xs)) := by
  obtain ⟨φ, hφ, hreal⟩ := hR
  refine ⟨BoundedFormula.bdEx (Term.var (Sum.inl i)) (bindZero φ),
    BoundedFormula.IsDelta0.bdEx _ (bindZero_isDelta0 hφ), fun xs ↦ ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_bdEx]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ (hreal _).trans ?_
  exact (realize_bindZero φ xs a).symm.trans (iff_of_eq (congrArg ((bindZero φ).Realize xs)
    (funext (Fin.forall_fin_one.mpr rfl))))

theorem IsD0.finAll {n k : ℕ} {P : Fin k → (Fin n → ZFSet.{u}) → Prop}
    (hP : ∀ j : Fin k, IsD0 n (P j)) : IsD0 n (fun xs ↦ ∀ j : Fin k, P j xs) := by
  induction k with
  | zero => exact IsD0.top.congr fun _ ↦ ⟨fun _ ↦ trivial, fun _ j ↦ Fin.elim0 j⟩
  | succ k ih =>
    exact ((hP 0).and (ih (fun j ↦ hP j.succ))).congr fun xs ↦ Fin.forall_fin_succ

theorem IsD0.finEx {n k : ℕ} {P : Fin k → (Fin n → ZFSet.{u}) → Prop}
    (hP : ∀ j : Fin k, IsD0 n (P j)) : IsD0 n (fun xs ↦ ∃ j : Fin k, P j xs) := by
  induction k with
  | zero => exact IsD0.bot.congr fun _ ↦ ⟨fun ⟨j, _⟩ ↦ Fin.elim0 j, False.elim⟩
  | succ k ih =>
    exact ((hP 0).or (ih (fun j ↦ hP j.succ))).congr fun xs ↦ Fin.exists_fin_succ

theorem IsD0.constProp {n : ℕ} (p : Prop) : IsD0 n (fun _ : Fin n → ZFSet.{u} ↦ p) := by
  by_cases hp : p
  · exact IsD0.top.congr fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
  · exact IsD0.bot.congr fun _ ↦ ⟨hp, False.elim⟩

/-- Convert an `IsD0 n P` predicate into a `BoundedFormula Empty n` that is `IsDelta0`. -/
theorem IsD0.toBoundedFormula {n : ℕ} {P : (Fin n → ZFSet.{u}) → Prop} (hP : IsD0 n P) :
    ∃ φ : Language.set.BoundedFormula Empty n, φ.IsDelta0 ∧
      ∀ xs : Fin n → ZFSet.{u}, P xs ↔ φ.Realize Empty.elim xs := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  refine ⟨BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ,
    hφ.relabel _, fun xs ↦ (hreal xs).trans ?_⟩
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) rfl (Subsingleton.elim _ _))

/-- Every `IsD0 (m + 1) P` predicate yields a rudimentary separation operator. -/
theorem IsD0.isRudimentary_sep {m : ℕ} {P : (Fin (m + 1) → ZFSet.{u}) → Prop}
    (hP : IsD0 (m + 1) P) :
    IsRudimentary (fun xs : Fin (m + 1) → ZFSet.{u} ↦
      (xs 0).sep (fun z ↦ P (Fin.cons z (xs ∘ Fin.succ)))) := by
  obtain ⟨φ, hφ, hreal⟩ := hP.toBoundedFormula
  refine (isRudimentary_sep_of_isDelta0 hφ).congr fun xs ↦ ?_
  ext z; simp only [mem_sep, hreal]

/-- Relativized separation for `IsD0` predicates in any transitive class with Comprehension. -/
theorem IsD0.sep_mem_of_comprehension {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hcomp : M.SatisfiesComprehension) {m : ℕ} {P : (Fin (m + 1) → ZFSet.{u}) → Prop}
    (hP : IsD0 (m + 1) P) {a : ZFSet.{u}} (ha : a ∈ M) (ps : Fin m → M) :
    a.sep (fun z ↦ P (Fin.cons z (Subtype.val ∘ ps))) ∈ M := by
  obtain ⟨φ, hφ, hreal⟩ := hP.toBoundedFormula
  have hEq : a.sep (fun z ↦ P (Fin.cons z (Subtype.val ∘ ps))) =
      a.sep (fun z ↦ ∃ hz : z ∈ M,
        (φ.toFormula.relabel (Sum.elim Empty.elim
          (Fin.cases (Sum.inr (0 : Fin 1)) (fun i : Fin m ↦ Sum.inl (ps i))))).Realize
          (Sum.elim id ![⟨z, hz⟩])) := by
    ext z; simp only [mem_sep]
    refine and_congr_right fun hza ↦ ?_
    have hz : z ∈ M := hM.mem_of_mem ha hza
    have habs := hφ.realize_subtype_iff hM Empty.elim (Fin.cons ⟨z, hz⟩ ps)
    have hval1 : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hval2 : Subtype.val ∘ Fin.cons (⟨z, hz⟩ : M) ps = Fin.cons z (Subtype.val ∘ ps) :=
      funext (Fin.cases rfl fun _ ↦ rfl)
    rw [hval1, hval2] at habs
    have hrel : (φ.toFormula.relabel (Sum.elim Empty.elim
        (Fin.cases (Sum.inr (0 : Fin 1)) (fun i : Fin m ↦ Sum.inl (ps i))))).Realize
        (Sum.elim id ![⟨z, hz⟩]) ↔ φ.Realize Empty.elim (Fin.cons ⟨z, hz⟩ ps) := by
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      refine iff_of_eq (congrArg₂ φ.Realize (funext fun e ↦ e.elim) ?_)
      funext j; cases j using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rw [hreal, habs]
    exact ⟨fun h ↦ ⟨hz, hrel.mpr h⟩, fun ⟨_, h⟩ ↦ hrel.mp h⟩
  rw [hEq]
  exact hcomp.sep_mem ha _

/-- Relativized replacement for functional `IsD0` predicates in any inner model `M`. -/
theorem IsD0.replacement_mem {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {m : ℕ} {P : (Fin (m + 2) → ZFSet.{u}) → Prop} (hP : IsD0 (m + 2) P)
    {A : ZFSet.{u}} (hA : A ∈ M) (ps : Fin m → M)
    (huniq : ∀ a ∈ A, ∃! b, b ∈ M ∧ P (Fin.cons a (Fin.cons b (Subtype.val ∘ ps)))) :
    ∃ S ∈ M, ∀ y, y ∈ S ↔ y ∈ M ∧ ∃ a ∈ A, P (Fin.cons a (Fin.cons y (Subtype.val ∘ ps))) := by
  obtain ⟨φ, hφ, hreal⟩ := hP
  let g : Fin (m + 2) → M ⊕ Fin 2 :=
    Fin.cases (Sum.inr (0 : Fin 2)) (Fin.cases (Sum.inr (1 : Fin 2)) (fun i ↦ Sum.inl (ps i)))
  let ψ : Language.set.BoundedFormula M 2 := BoundedFormula.relabel g φ
  have hψ : ∀ a b : M,
      ψ.Realize id ![a, b] ↔ P (Fin.cons a.val (Fin.cons b.val (Subtype.val ∘ ps))) := by
    intro a b
    have habs := (hφ.relabel g).realize_subtype_iff hM.isTransitiveClass id ![a, b]
    rw [← habs, BoundedFormula.realize_relabel, hreal, Formula.Realize]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ i => rfl
  have huniq' : ∀ a : M, a.val ∈ A → ∃! b : M, ψ.Realize id ![a, b] := fun a ha ↦ by
    obtain ⟨b, ⟨hbM, hbP⟩, hbU⟩ := huniq a.val ha
    exact ⟨⟨b, hbM⟩, (hψ a ⟨b, hbM⟩).mpr hbP, fun c hc ↦
      Subtype.ext (hbU c.val ⟨c.property, (hψ a c).mp hc⟩)⟩
  obtain ⟨S, hSM, hS⟩ := ZFClass.satisfiesReplacement_iff_boundedFormula.mp
    hM.satisfiesReplacement A hA ψ huniq'
  refine ⟨S, hSM, fun y ↦ (hS y).trans ?_⟩
  constructor
  · rintro ⟨hyM, a, haA, hrel⟩; exact ⟨hyM, a.val, haA, (hψ a ⟨y, hyM⟩).mp hrel⟩
  · rintro ⟨hyM, a, haA, hPa⟩
    have haM : a ∈ M := hM.isTransitiveClass.mem_of_mem hA haA
    exact ⟨hyM, ⟨a, haM⟩, haA, (hψ ⟨a, haM⟩ ⟨y, hyM⟩).mpr hPa⟩

/-! ### 2. Basic Set-Theoretic $\Delta_0$ Predicates -/

theorem isD0_eq_empty : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ xs 0 = ∅) :=
  (IsD0.bdAll 0 (IsD0.bot (n := 2))).congr fun _ ↦ by simp only [eq_empty]

theorem isD0_subset : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ⊆ xs 1) :=
  (IsD0.bdAll 0 (IsD0.of_mem (n := 3) 0 2)).congr fun _ ↦ Iff.rfl

theorem isD0_eq_upair : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = {xs 1, xs 2}) := by
  have h1 : IsD0 3 (fun xs ↦ xs 1 ∈ xs 0 ∧ xs 2 ∈ xs 0 ∧ ∀ w ∈ xs 0, w = xs 1 ∨ w = xs 2) :=
    (IsD0.of_mem 1 0).and <| (IsD0.of_mem 2 0).and <|
      IsD0.bdAll 0 ((IsD0.of_eq (n := 4) 0 2).or (IsD0.of_eq 0 3))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · rintro h
    refine ⟨(h _).mpr (by simp), (h _).mpr (by simp), fun w hw ↦ ?_⟩
    simpa [mem_insert_iff, mem_singleton] using (h w).mp hw
  · rintro ⟨h1, h2, hall⟩ w
    simp only [mem_insert_iff, mem_singleton]
    exact ⟨hall w, fun hw ↦ hw.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2)⟩

theorem isD0_eq_singleton : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = {xs 1}) :=
  (isD0_eq_upair.relabel ![0, 1, 1]).congr fun _ ↦ by simp

theorem isD0_eq_insert : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = insert (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦ xs 1 ∈ xs 0 ∧ (∀ w ∈ xs 2, w ∈ xs 0) ∧
      ∀ w ∈ xs 0, w = xs 1 ∨ w ∈ xs 2) :=
    (IsD0.of_mem 1 0).and <| (IsD0.bdAll 2 (IsD0.of_mem (n := 4) 0 1)).and <|
      IsD0.bdAll 0 ((IsD0.of_eq (n := 4) 0 2).or (IsD0.of_mem 0 3))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨(h _).mpr (mem_insert _ _), fun w hw ↦ (h w).mpr (mem_insert_of_mem _ hw),
      fun w hw ↦ mem_insert_iff.mp ((h w).mp hw)⟩
  · rintro ⟨ha, hb, hall⟩ w
    rw [mem_insert_iff]
    exact ⟨hall w, fun hw ↦ hw.elim (fun e ↦ e ▸ ha) (hb w)⟩

theorem isD0_eq_pair : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = pair (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦ ∃ s₁ ∈ xs 0, ∃ s₂ ∈ xs 0,
      s₁ = {xs 1} ∧ s₂ = {xs 1, xs 2} ∧ xs 0 = {s₁, s₂}) :=
    IsD0.bdEx 0 <| IsD0.bdEx 1 <|
      (isD0_eq_singleton.relabel ![1, 3]).and <|
      (isD0_eq_upair.relabel ![0, 3, 4]).and <|
      (isD0_eq_upair.relabel ![2, 1, 0])
  refine h1.congr fun xs ↦ ?_
  constructor
  · intro h; rw [h, pair]
    exact ⟨{xs 1}, by simp, {xs 1, xs 2}, by simp, rfl, rfl, rfl⟩
  · rintro ⟨s₁, _, s₂, _, rfl, rfl, h0⟩; exact h0

theorem IsD0.bdAll_eq_pair {n : ℕ} (i : Fin n) {R : (Fin (n + 2) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 2) R) :
    IsD0 n (fun xs ↦ ∀ x y : ZFSet.{u}, xs i = pair x y → R (Fin.cons x (Fin.cons y xs))) := by
  have h1 := IsD0.bdAll i <| IsD0.bdAll 0 <| IsD0.bdAll i.succ.succ <| IsD0.bdAll 0 <|
    (isD0_eq_pair.relabel ![i.succ.succ.succ.succ, 2, 0]).imp
      (hR.relabel (Fin.cases 2 (Fin.cases 0 fun j ↦ j.succ.succ.succ.succ)))
  refine h1.congr fun xs ↦ ?_
  constructor
  · intro h s₁ _ x _ s₂ _ y _ hp
    have heq : (Fin.cons y (Fin.cons s₂ (Fin.cons x (Fin.cons s₁ xs))) ∘
        Fin.cases (2 : Fin (n + 4)) (Fin.cases 0 fun j ↦ j.succ.succ.succ.succ)) =
        Fin.cons x (Fin.cons y xs) := by
      funext k; cases k using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases with | zero => rfl | succ j => rfl
    rw [heq]; exact h x y hp
  · intro h x y hp
    have := h {x} (hp ▸ by simp [pair]) x (mem_singleton.mpr rfl)
      {x, y} (show {x, y} ∈ xs i from hp ▸ by simp [pair]) y (by simp) hp
    have heq : (Fin.cons y (Fin.cons {x, y} (Fin.cons x (Fin.cons {x} xs))) ∘
        Fin.cases (2 : Fin (n + 4)) (Fin.cases 0 fun j ↦ j.succ.succ.succ.succ)) =
        Fin.cons x (Fin.cons y xs) := by
      funext k; cases k using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases with | zero => rfl | succ j => rfl
    rwa [heq] at this

theorem IsD0.bdEx_eq_pair {n : ℕ} (i : Fin n) {R : (Fin (n + 2) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 2) R) :
    IsD0 n (fun xs ↦ ∃ x y : ZFSet.{u}, xs i = pair x y ∧ R (Fin.cons x (Fin.cons y xs))) := by
  have h1 := IsD0.bdEx i <| IsD0.bdEx 0 <| IsD0.bdEx i.succ.succ <| IsD0.bdEx 0 <|
    (isD0_eq_pair.relabel ![i.succ.succ.succ.succ, 2, 0]).and
      (hR.relabel (Fin.cases 2 (Fin.cases 0 fun j ↦ j.succ.succ.succ.succ)))
  refine h1.congr fun xs ↦ ?_
  have heq : ∀ s₁ x s₂ y : ZFSet.{u},
      (Fin.cons y (Fin.cons s₂ (Fin.cons x (Fin.cons s₁ xs))) ∘
        Fin.cases (2 : Fin (n + 4)) (Fin.cases 0 fun j ↦ j.succ.succ.succ.succ)) =
      Fin.cons x (Fin.cons y xs) := fun s₁ x s₂ y ↦ by
    funext k; cases k using Fin.cases with
    | zero => rfl
    | succ k => cases k using Fin.cases with | zero => rfl | succ j => rfl
  constructor
  · rintro ⟨x, y, hp, hr⟩
    refine ⟨{x}, hp ▸ by simp [pair], x, mem_singleton.mpr rfl,
      {x, y}, show {x, y} ∈ xs i from hp ▸ by simp [pair], y, by simp, hp, ?_⟩
    rwa [heq]
  · rintro ⟨s₁, _, x, _, s₂, _, y, _, hp, hr⟩
    rw [heq] at hr; exact ⟨x, y, hp, hr⟩

theorem isD0_pair_mem : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ pair (xs 0) (xs 1) ∈ xs 2) :=
  (IsD0.bdEx 2 (isD0_eq_pair.relabel ![0, 1, 2])).congr fun xs ↦
    ⟨fun h ↦ ⟨pair (xs 0) (xs 1), h, rfl⟩, fun ⟨_, hp, heq⟩ ↦ heq ▸ hp⟩

theorem IsD0.bdAll_pair_mem {n : ℕ} (i : Fin n) {R : (Fin (n + 2) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 2) R) :
    IsD0 n (fun xs ↦ ∀ x y : ZFSet.{u}, pair x y ∈ xs i → R (Fin.cons x (Fin.cons y xs))) := by
  have h1 := IsD0.bdAll i <| IsD0.bdAll_eq_pair 0 <|
    hR.relabel (Fin.cases 0 (Fin.cases 1 fun j ↦ j.succ.succ.succ))
  refine h1.congr fun xs ↦ ?_
  have heq : ∀ p x y : ZFSet.{u},
      (Fin.cons x (Fin.cons y (Fin.cons p xs)) ∘
        Fin.cases (0 : Fin (n + 3)) (Fin.cases 1 fun j ↦ j.succ.succ.succ)) =
      Fin.cons x (Fin.cons y xs) := fun p x y ↦ by
    funext k; cases k using Fin.cases with
    | zero => rfl
    | succ k => cases k using Fin.cases with | zero => rfl | succ j => rfl
  constructor
  · intro h p hp x y hpxy; rw [heq]; exact h x y (hpxy ▸ hp)
  · intro h x y hp; have := h (pair x y) hp x y rfl; rwa [heq] at this

theorem IsD0.bdEx_pair_mem {n : ℕ} (i : Fin n) {R : (Fin (n + 2) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 2) R) :
    IsD0 n (fun xs ↦ ∃ x y : ZFSet.{u}, pair x y ∈ xs i ∧ R (Fin.cons x (Fin.cons y xs))) := by
  have h1 := IsD0.bdEx i <| IsD0.bdEx_eq_pair 0 <|
    hR.relabel (Fin.cases 0 (Fin.cases 1 fun j ↦ j.succ.succ.succ))
  refine h1.congr fun xs ↦ ?_
  have heq : ∀ p x y : ZFSet.{u},
      (Fin.cons x (Fin.cons y (Fin.cons p xs)) ∘
        Fin.cases (0 : Fin (n + 3)) (Fin.cases 1 fun j ↦ j.succ.succ.succ)) =
      Fin.cons x (Fin.cons y xs) := fun p x y ↦ by
    funext k; cases k using Fin.cases with
    | zero => rfl
    | succ k => cases k using Fin.cases with | zero => rfl | succ j => rfl
  constructor
  · rintro ⟨x, y, hp, hr⟩; refine ⟨pair x y, hp, x, y, rfl, ?_⟩; rwa [heq]
  · rintro ⟨p, hp, x, y, hpxy, hr⟩; rw [heq] at hr; exact ⟨x, y, hpxy ▸ hp, hr⟩

theorem IsD0.bdAll_insert_self {n : ℕ} (i : Fin n) {R : (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 1) R) :
    IsD0 n (fun xs ↦ ∀ w ∈ insert (xs i) (xs i), R (Fin.cons w xs)) := by
  have h1 := (hR.relabel (Fin.cases i id)).and (IsD0.bdAll i hR)
  refine h1.congr fun xs ↦ ?_
  have heq : xs ∘ Fin.cases i id = Fin.cons (xs i) xs := by
    funext k; cases k using Fin.cases with | zero => rfl | succ j => rfl
  rw [heq]
  exact ⟨fun h ↦ ⟨h _ (mem_insert _ _), fun w hw ↦ h w (mem_insert_of_mem _ hw)⟩,
    fun ⟨hs, hall⟩ w hw ↦ (mem_insert_iff.mp hw).elim (fun e ↦ e ▸ hs) (hall w)⟩

theorem IsD0.bdEx_insert_self {n : ℕ} (i : Fin n) {R : (Fin (n + 1) → ZFSet.{u}) → Prop}
    (hR : IsD0 (n + 1) R) :
    IsD0 n (fun xs ↦ ∃ w ∈ insert (xs i) (xs i), R (Fin.cons w xs)) := by
  have h1 := (hR.relabel (Fin.cases i id)).or (IsD0.bdEx i hR)
  refine h1.congr fun xs ↦ ?_
  have heq : xs ∘ Fin.cases i id = Fin.cons (xs i) xs := by
    funext k; cases k using Fin.cases with | zero => rfl | succ j => rfl
  rw [heq]
  exact ⟨fun ⟨w, hw, hr⟩ ↦ (mem_insert_iff.mp hw).elim (fun e ↦ Or.inl (e ▸ hr))
      (fun hm ↦ Or.inr ⟨w, hm, hr⟩),
    fun h ↦ h.elim (fun hs ↦ ⟨xs i, mem_insert _ _, hs⟩)
      (fun ⟨w, hm, hr⟩ ↦ ⟨w, mem_insert_of_mem _ hm, hr⟩)⟩

theorem isD0_isOrdinal : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ (xs 0).IsOrdinal) := by
  have h1 : IsD0 1 (fun xs ↦ (∀ a ∈ xs 0, ∀ b ∈ a, b ∈ xs 0) ∧
      (∀ a ∈ xs 0, ∀ b ∈ a, ∀ c ∈ b, c ∈ a)) :=
    (IsD0.bdAll 0 (IsD0.bdAll 0 (IsD0.of_mem 0 2))).and
      (IsD0.bdAll 0 (IsD0.bdAll 0 (IsD0.bdAll 0 (IsD0.of_mem 0 2))))
  refine h1.congr fun xs ↦ (realize_thetaOrd_zfSet_iff (xs 0)).symm.trans ?_
  simp [thetaOrd_def, BoundedFormula.realize_bdAll, Term.realize_bdMem]

/-! ### 3. $\Delta_0$-Definability of All 17 Basis Operations, `basisStep`, and `sNextOrder` -/

theorem isD0_eq_sdiff : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = xs 1 \ xs 2) := by
  have h1 : IsD0 3 (fun xs ↦ (∀ w ∈ xs 1, w ∉ xs 2 → w ∈ xs 0) ∧
      ∀ w ∈ xs 0, w ∈ xs 1 ∧ w ∉ xs 2) :=
    (IsD0.bdAll 1 ((IsD0.of_mem (n := 4) 0 3).not.imp (IsD0.of_mem 0 1))).and <|
      IsD0.bdAll 0 ((IsD0.of_mem (n := 4) 0 2).and (IsD0.of_mem 0 3).not)
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun w h1 h2 ↦ (h w).mpr (mem_sdiff.mpr ⟨h1, h2⟩),
      fun w hw ↦ mem_sdiff.mp ((h w).mp hw)⟩,
    fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ mem_sdiff.mpr (h2 w hw),
      fun hw ↦ let ⟨ha, hb⟩ := mem_sdiff.mp hw; h1 w ha hb⟩⟩

theorem isD0_eq_union : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = xs 1 ∪ xs 2) := by
  have h1 : IsD0 3 (fun xs ↦ (∀ w ∈ xs 1, w ∈ xs 0) ∧ (∀ w ∈ xs 2, w ∈ xs 0) ∧
      ∀ w ∈ xs 0, w ∈ xs 1 ∨ w ∈ xs 2) :=
    (IsD0.bdAll 1 (IsD0.of_mem (n := 4) 0 1)).and <|
    (IsD0.bdAll 2 (IsD0.of_mem (n := 4) 0 1)).and <|
      IsD0.bdAll 0 ((IsD0.of_mem (n := 4) 0 2).or (IsD0.of_mem 0 3))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ (h w).mpr (mem_union.mpr (Or.inl hw)),
      fun w hw ↦ (h w).mpr (mem_union.mpr (Or.inr hw)),
      fun w hw ↦ mem_union.mp ((h w).mp hw)⟩,
    fun ⟨h1, h2, h3⟩ w ↦ ⟨fun hw ↦ mem_union.mpr (h3 w hw),
      fun hw ↦ (mem_union.mp hw).elim (h1 w) (h2 w)⟩⟩

theorem isD0_eq_sUnion : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = ⋃₀ xs 1) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ y ∈ xs 1, ∀ w ∈ y, w ∈ xs 0) ∧
      ∀ w ∈ xs 0, ∃ y ∈ xs 1, w ∈ y) :=
    (IsD0.bdAll 1 (IsD0.bdAll 0 (IsD0.of_mem (n := 4) 0 2))).and <|
      IsD0.bdAll 0 (IsD0.bdEx 2 (IsD0.of_mem (n := 4) 1 0))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun y hy w hw ↦ (h w).mpr (mem_sUnion.mpr ⟨y, hy, hw⟩),
      fun w hw ↦ mem_sUnion.mp ((h w).mp hw)⟩,
    fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ mem_sUnion.mpr (h2 w hw),
      fun hw ↦ let ⟨y, hy, hwy⟩ := mem_sUnion.mp hw; h1 y hy w hwy⟩⟩

theorem isD0_eq_prod : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = prod (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦ (∀ w ∈ xs 0, ∃ u ∈ xs 1, ∃ v ∈ xs 2, w = pair u v) ∧
      ∀ u ∈ xs 1, ∀ v ∈ xs 2, pair u v ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx 2 (IsD0.bdEx 4 (isD0_eq_pair.relabel ![2, 1, 0])))).and <|
      IsD0.bdAll 1 (IsD0.bdAll 3 (isD0_pair_mem.relabel ![1, 0, 2]))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ mem_prod.mp ((h w).mp hw),
      fun u hu v hv ↦ (h _).mpr (pair_mem_prod.mpr ⟨hu, hv⟩)⟩,
    fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ mem_prod.mpr (h1 w hw),
      fun hw ↦ let ⟨u, hu, v, hv, e⟩ := mem_prod.mp hw; e ▸ h2 u hu v hv⟩⟩

theorem isD0_eq_zfDom : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = zfDom (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ u ∈ xs 0, ∃ x y, pair x y ∈ xs 1 ∧ u = x) ∧
      ∀ x y, pair x y ∈ xs 1 → x ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx_pair_mem 2 (IsD0.of_eq (n := 5) 2 0))).and <|
      IsD0.bdAll_pair_mem 1 (IsD0.of_mem (n := 4) 0 2)
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun u hu ↦ let ⟨y, hy⟩ := mem_zfDom_iff.mp ((h u).mp hu); ⟨u, y, hy, rfl⟩,
      fun x y hxy ↦ (h x).mpr (mem_zfDom_iff.mpr ⟨y, hxy⟩)⟩,
    fun ⟨h1, h2⟩ u ↦ ⟨fun hu ↦ let ⟨x, y, hxy, e⟩ := h1 u hu; mem_zfDom_iff.mpr ⟨y, e ▸ hxy⟩,
      fun hu ↦ let ⟨y, hxy⟩ := mem_zfDom_iff.mp hu; h2 u y hxy⟩⟩

theorem isD0_eq_zfRan : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = zfRan (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ v ∈ xs 0, ∃ x y, pair x y ∈ xs 1 ∧ v = y) ∧
      ∀ x y, pair x y ∈ xs 1 → y ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx_pair_mem 2 (IsD0.of_eq (n := 5) 2 1))).and <|
      IsD0.bdAll_pair_mem 1 (IsD0.of_mem (n := 4) 1 2)
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun v hv ↦ let ⟨x, hx⟩ := mem_zfRan_iff.mp ((h v).mp hv); ⟨x, v, hx, rfl⟩,
      fun x y hxy ↦ (h y).mpr (mem_zfRan_iff.mpr ⟨x, hxy⟩)⟩,
    fun ⟨h1, h2⟩ v ↦ ⟨fun hv ↦ let ⟨x, y, hxy, e⟩ := h1 v hv; mem_zfRan_iff.mpr ⟨x, e ▸ hxy⟩,
      fun hv ↦ let ⟨x, hxy⟩ := mem_zfRan_iff.mp hv; h2 x v hxy⟩⟩

theorem isD0_eq_zfSwap : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = zfSwap (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ w ∈ xs 0, ∃ x y, pair x y ∈ xs 1 ∧ w = pair y x) ∧
      ∀ x y, pair x y ∈ xs 1 → pair y x ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx_pair_mem 2 (isD0_eq_pair.relabel ![2, 1, 0]))).and <|
      IsD0.bdAll_pair_mem 1 (isD0_pair_mem.relabel ![1, 0, 2])
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ mem_zfSwap_iff.mp ((h w).mp hw),
      fun x y hxy ↦ (h _).mpr (mem_zfSwap_iff.mpr ⟨x, y, hxy, rfl⟩)⟩,
    fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ mem_zfSwap_iff.mpr (h1 w hw),
      fun hw ↦ let ⟨x, y, hxy, e⟩ := mem_zfSwap_iff.mp hw; e ▸ h2 x y hxy⟩⟩

theorem isD0_eq_zfFstRel : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = zfFstRel (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ w ∈ xs 0, ∃ p ∈ xs 1, ∃ x y, p = pair x y ∧ w = pair p x) ∧
      ∀ p ∈ xs 1, ∀ x y, p = pair x y → pair p x ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx 2 (IsD0.bdEx_eq_pair 0 (isD0_eq_pair.relabel ![3, 2, 0])))).and <|
      IsD0.bdAll 1 (IsD0.bdAll_eq_pair 0 (isD0_pair_mem.relabel ![2, 0, 3]))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun w hw ↦ ?_, fun p hp x y heq ↦ ?_⟩
    · obtain ⟨x, y, hxy, rfl⟩ := mem_zfFstRel_iff.mp ((h w).mp hw)
      exact ⟨pair x y, hxy, x, y, rfl, rfl⟩
    · rw [heq]; exact (h _).mpr (mem_zfFstRel_iff.mpr ⟨x, y, heq ▸ hp, rfl⟩)
  · rintro ⟨h1, h2⟩ w
    constructor
    · intro hw
      obtain ⟨p, hp, x, y, rfl, rfl⟩ := h1 w hw
      exact mem_zfFstRel_iff.mpr ⟨x, y, hp, rfl⟩
    · intro hw
      obtain ⟨x, y, hxy, rfl⟩ := mem_zfFstRel_iff.mp hw
      exact h2 (pair x y) hxy x y rfl

theorem isD0_eq_zfSndRel : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = zfSndRel (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ w ∈ xs 0, ∃ p ∈ xs 1, ∃ x y, p = pair x y ∧ w = pair p y) ∧
      ∀ p ∈ xs 1, ∀ x y, p = pair x y → pair p y ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx 2 (IsD0.bdEx_eq_pair 0 (isD0_eq_pair.relabel ![3, 2, 1])))).and <|
      IsD0.bdAll 1 (IsD0.bdAll_eq_pair 0 (isD0_pair_mem.relabel ![2, 1, 3]))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun w hw ↦ ?_, fun p hp x y heq ↦ ?_⟩
    · obtain ⟨x, y, hxy, rfl⟩ := mem_zfSndRel_iff.mp ((h w).mp hw)
      exact ⟨pair x y, hxy, x, y, rfl, rfl⟩
    · rw [heq]; exact (h _).mpr (mem_zfSndRel_iff.mpr ⟨x, y, heq ▸ hp, rfl⟩)
  · rintro ⟨h1, h2⟩ w
    constructor
    · intro hw
      obtain ⟨p, hp, x, y, rfl, rfl⟩ := h1 w hw
      exact mem_zfSndRel_iff.mpr ⟨x, y, hp, rfl⟩
    · intro hw
      obtain ⟨x, y, hxy, rfl⟩ := mem_zfSndRel_iff.mp hw
      exact h2 (pair x y) hxy x y rfl

theorem isD0_eq_zfRelComp :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = zfRelComp (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦
      (∀ w ∈ xs 0, ∃ x y, pair x y ∈ xs 1 ∧ ∃ y' z, pair y' z ∈ xs 2 ∧ y = y' ∧ w = pair x z) ∧
      ∀ x y, pair x y ∈ xs 1 → ∀ y' z, pair y' z ∈ xs 2 → y = y' → pair x z ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx_pair_mem 2 (IsD0.bdEx_pair_mem 5
      ((IsD0.of_eq (n := 8) 3 0).and (isD0_eq_pair.relabel ![4, 2, 1]))))).and <|
    IsD0.bdAll_pair_mem 1 (IsD0.bdAll_pair_mem 4
      ((IsD0.of_eq (n := 7) 3 0).imp (isD0_pair_mem.relabel ![2, 1, 4])))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun w hw ↦ ?_, fun x y hxy y' z hyz heq ↦ ?_⟩
    · obtain ⟨x, y, z, hxy, hyz, rfl⟩ := mem_zfRelComp_iff.mp ((h w).mp hw)
      exact ⟨x, y, hxy, y, z, hyz, rfl, rfl⟩
    · subst heq; exact (h _).mpr (mem_zfRelComp_iff.mpr ⟨x, y, z, hxy, hyz, rfl⟩)
  · rintro ⟨h1, h2⟩ w
    constructor
    · intro hw
      obtain ⟨x, y, hxy, y', z, hyz, rfl, rfl⟩ := h1 w hw
      exact mem_zfRelComp_iff.mpr ⟨x, y, z, hxy, hyz, rfl⟩
    · intro hw
      obtain ⟨x, y, z, hxy, hyz, rfl⟩ := mem_zfRelComp_iff.mp hw
      exact h2 x y hxy y z hyz rfl

theorem isD0_eq_zfFlat : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = zfFlat (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ w ∈ xs 0, ∃ x y, pair x y ∈ xs 1 ∧ ∃ z ∈ y, w = pair x z) ∧
      ∀ x y, pair x y ∈ xs 1 → ∀ z ∈ y, pair x z ∈ xs 0) :=
    (IsD0.bdAll 0 (IsD0.bdEx_pair_mem 2 (IsD0.bdEx 1 (isD0_eq_pair.relabel ![3, 1, 0])))).and <|
      IsD0.bdAll_pair_mem 1 (IsD0.bdAll 1 (isD0_pair_mem.relabel ![1, 0, 3]))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ let ⟨x, y, z, hxy, hzy, e⟩ := mem_zfFlat_iff.mp ((h w).mp hw)
        ⟨x, y, hxy, z, hzy, e⟩,
      fun x y hxy z hzy ↦ (h _).mpr (mem_zfFlat_iff.mpr ⟨x, y, z, hxy, hzy, rfl⟩)⟩,
    fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ let ⟨x, y, hxy, z, hzy, e⟩ := h1 w hw
        mem_zfFlat_iff.mpr ⟨x, y, z, hxy, hzy, e⟩,
      fun hw ↦ let ⟨x, y, z, hxy, hzy, e⟩ := mem_zfFlat_iff.mp hw; e ▸ h2 x y hxy z hzy⟩⟩

theorem isD0_eq_zfImg : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = zfImg (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦ (∀ y ∈ xs 0, pair (xs 2) y ∈ xs 1) ∧
      ∀ u v, pair u v ∈ xs 1 → u = xs 2 → v ∈ xs 0) :=
    (IsD0.bdAll 0 (isD0_pair_mem.relabel ![3, 0, 2])).and <|
      IsD0.bdAll_pair_mem 1 ((IsD0.of_eq (n := 5) 0 4).imp (IsD0.of_mem 1 2))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun y hy ↦ mem_zfImg_iff.mp ((h y).mp hy),
      fun u v huv heq ↦ (h v).mpr (mem_zfImg_iff.mpr (heq ▸ huv))⟩,
    fun ⟨h1, h2⟩ y ↦ ⟨fun hy ↦ mem_zfImg_iff.mpr (h1 y hy),
      fun hy ↦ h2 (xs 2) y (mem_zfImg_iff.mp hy) rfl⟩⟩

theorem isD0_eq_upair_zfImg :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = {xs 2, zfImg (xs 1) (xs 2)}) := by
  have h1 : IsD0 3 (fun xs ↦ xs 2 ∈ xs 0 ∧ (∃ y ∈ xs 0, y = zfImg (xs 1) (xs 2)) ∧
      ∀ w ∈ xs 0, w = xs 2 ∨ w = zfImg (xs 1) (xs 2)) :=
    (IsD0.of_mem 2 0).and <|
    (IsD0.bdEx 0 (isD0_eq_zfImg.relabel ![0, 2, 3])).and <|
      IsD0.bdAll 0 ((IsD0.of_eq (n := 4) 0 3).or (isD0_eq_zfImg.relabel ![0, 2, 3]))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨(h _).mpr (by simp), ⟨zfImg (xs 1) (xs 2), (h _).mpr (by simp), rfl⟩,
      fun w hw ↦ by simpa [mem_insert_iff, mem_singleton] using (h w).mp hw⟩
  · rintro ⟨hb, ⟨y, hy, rfl⟩, hall⟩ w
    simp only [mem_insert_iff, mem_singleton]
    exact ⟨hall w, fun hw ↦ hw.elim (fun e ↦ e ▸ hb) (fun e ↦ e ▸ hy)⟩

theorem isD0_eq_pair_zfImg :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = pair (xs 2) (zfImg (xs 1) (xs 2))) := by
  have h1 : IsD0 3 (fun xs ↦ ∃ s₁ ∈ xs 0, ∃ s₂ ∈ xs 0,
      s₁ = {xs 2} ∧ s₂ = {xs 2, zfImg (xs 1) (xs 2)} ∧ xs 0 = {s₁, s₂}) :=
    IsD0.bdEx 0 <| IsD0.bdEx 1 <|
      (isD0_eq_singleton.relabel ![1, 4]).and <|
      (isD0_eq_upair_zfImg.relabel ![0, 3, 4]).and <|
      (isD0_eq_upair.relabel ![2, 1, 0])
  refine h1.congr fun xs ↦ ?_
  constructor
  · intro h; rw [h, pair]
    exact ⟨{xs 2}, by simp, {xs 2, zfImg (xs 1) (xs 2)}, by simp, rfl, rfl, rfl⟩
  · rintro ⟨s₁, _, s₂, _, rfl, rfl, h0⟩; exact h0

theorem isD0_eq_zfFiberGraph :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = zfFiberGraph (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦ (∀ w ∈ xs 0, ∃ u ∈ xs 1, w = pair u (zfImg (xs 2) u)) ∧
      ∀ u ∈ xs 1, ∃ w ∈ xs 0, w = pair u (zfImg (xs 2) u)) :=
    (IsD0.bdAll 0 (IsD0.bdEx 2 (isD0_eq_pair_zfImg.relabel ![1, 4, 0]))).and <|
      IsD0.bdAll 1 (IsD0.bdEx 1 (isD0_eq_pair_zfImg.relabel ![0, 4, 1]))
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ mem_zfFiberGraph_iff.mp ((h w).mp hw),
      fun u hu ↦ ⟨pair u (zfImg (xs 2) u), (h _).mpr (mem_zfFiberGraph_iff.mpr ⟨u, hu, rfl⟩), rfl⟩⟩,
    fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ mem_zfFiberGraph_iff.mpr (h1 w hw),
      fun hw ↦ let ⟨u, hu, e⟩ := mem_zfFiberGraph_iff.mp hw
        let ⟨w', hw', e'⟩ := h2 u hu; (e.trans e'.symm) ▸ hw'⟩⟩

/-- Each of the 17 binary basis operations has a $\Delta_0$-definable graph `z = basisOp i a b`. -/
theorem isD0_eq_basisOp (i : Fin 17) :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 = basisOp i (xs 1) (xs 2)) := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact isD0_eq_upair.congr fun _ ↦ by simp [basisOp_def]
  | 1 => exact isD0_eq_pair.congr fun _ ↦ by simp [basisOp_def]
  | 2 => exact isD0_eq_sdiff.congr fun _ ↦ by simp [basisOp_def]
  | 3 => exact isD0_eq_union.congr fun _ ↦ by simp [basisOp_def]
  | 4 => exact (isD0_eq_sUnion.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 5 => exact isD0_eq_prod.congr fun _ ↦ by simp [basisOp_def]
  | 6 => exact (isD0_eq_zfDom.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 7 => exact (isD0_eq_zfRan.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 8 => exact (isD0_eq_zfSwap.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 9 => exact (isD0_eq_zfFstRel.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 10 => exact (isD0_eq_zfSndRel.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 11 => exact isD0_eq_zfRelComp.congr fun _ ↦ by simp [basisOp_def]
  | 12 => exact (isD0_eq_zfFlat.relabel ![0, 1]).congr fun _ ↦ by simp [basisOp_def]
  | 13 => exact isD0_eq_zfImg.congr fun _ ↦ by simp [basisOp_def]
  | 14 => exact isD0_eq_upair_zfImg.congr fun _ ↦ by simp [basisOp_def]
  | 15 => exact isD0_eq_pair_zfImg.congr fun _ ↦ by simp [basisOp_def]
  | 16 => exact isD0_eq_zfFiberGraph.congr fun _ ↦ by simp [basisOp_def]
  | _ + 17 => omega

theorem isD0_mem_basisStep : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ∈ basisStep (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ xs 0 ∈ xs 1 ∨
      ∃ i : Fin 17, ∃ a ∈ xs 1, ∃ b ∈ xs 1, xs 0 = basisOp i a b) :=
    (IsD0.of_mem 0 1).or <| IsD0.finEx fun i ↦
      IsD0.bdEx 1 <| IsD0.bdEx 2 <| (isD0_eq_basisOp i).relabel ![2, 1, 0]
  exact h1.congr fun _ ↦ mem_basisStep_iff

theorem isD0_eq_basisStep : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = basisStep (xs 1)) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ w ∈ xs 0, w ∈ basisStep (xs 1)) ∧ (∀ w ∈ xs 1, w ∈ xs 0) ∧
      ∀ i : Fin 17, ∀ a ∈ xs 1, ∀ b ∈ xs 1, ∃ w ∈ xs 0, w = basisOp i a b) :=
    (IsD0.bdAll 0 (isD0_mem_basisStep.relabel ![0, 2])).and <|
    (IsD0.bdAll 1 (IsD0.of_mem (n := 3) 0 1)).and <|
      IsD0.finAll fun i ↦ IsD0.bdAll 1 <| IsD0.bdAll 2 <| IsD0.bdEx 2 <|
        (isD0_eq_basisOp i).relabel ![0, 2, 1]
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun w hw ↦ (h w).mp hw, fun w hw ↦ (h w).mpr (subset_basisStep _ hw),
      fun i a ha b hb ↦ ⟨basisOp i a b, (h _).mpr (basisOp_mem_basisStep i ha hb), rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩ w
    refine ⟨h1 w, fun hw ↦ ?_⟩
    rcases mem_basisStep_iff.mp hw with hwu | ⟨i, a, ha, b, hb, rfl⟩
    · exact h2 w hwu
    · obtain ⟨w', hw', heq⟩ := h3 i a ha b hb; exact heq ▸ hw'

theorem isD0_pair_mem_sNextOrder :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ pair (xs 0) (xs 1) ∈ sNextOrder (xs 2) (xs 3)) := by
  have hcode : IsD0 4 (fun xs ↦
      ∃ i : Fin 17, ∃ a ∈ xs 2, ∃ b ∈ xs 2, xs 0 = basisOp i a b ∧
        ∀ j : Fin 17, ∀ a' ∈ xs 2, ∀ b' ∈ xs 2, xs 1 = basisOp j a' b' →
          i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ xs 3) ∨
            (i.val = j.val ∧ a = a' ∧ pair b b' ∈ xs 3)) :=
    IsD0.finEx fun i ↦ IsD0.bdEx 2 <| IsD0.bdEx 3 <|
      ((isD0_eq_basisOp i).relabel ![2, 1, 0]).and <|
      IsD0.finAll fun j ↦ IsD0.bdAll 4 <| IsD0.bdAll 5 <|
        ((isD0_eq_basisOp j).relabel ![5, 1, 0]).imp <|
          (IsD0.constProp (i.val < j.val)).or <|
          ((IsD0.constProp (i.val = j.val)).and (isD0_pair_mem.relabel ![3, 1, 7])).or <|
          ((IsD0.constProp (i.val = j.val)).and ((IsD0.of_eq 3 1).and
            (isD0_pair_mem.relabel ![2, 0, 7])))
  have h1 : IsD0 4 (fun xs ↦ xs 0 ∈ basisStep (xs 2) ∧ xs 1 ∈ basisStep (xs 2) ∧
      ((xs 0 ∈ xs 2 ∧ xs 1 ∈ xs 2 ∧ pair (xs 0) (xs 1) ∈ xs 3) ∨
       (xs 0 ∈ xs 2 ∧ xs 1 ∉ xs 2) ∨
       (xs 0 ∉ xs 2 ∧ xs 1 ∉ xs 2 ∧
         ∃ i : Fin 17, ∃ a ∈ xs 2, ∃ b ∈ xs 2, xs 0 = basisOp i a b ∧
           ∀ j : Fin 17, ∀ a' ∈ xs 2, ∀ b' ∈ xs 2, xs 1 = basisOp j a' b' →
             i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ xs 3) ∨
               (i.val = j.val ∧ a = a' ∧ pair b b' ∈ xs 3)))) :=
    (isD0_mem_basisStep.relabel ![0, 2]).and <|
    (isD0_mem_basisStep.relabel ![1, 2]).and <|
    (((IsD0.of_mem 0 2).and ((IsD0.of_mem 1 2).and (isD0_pair_mem.relabel ![0, 1, 3]))).or <|
     ((IsD0.of_mem 0 2).and (IsD0.of_mem 1 2).not).or <|
     ((IsD0.of_mem 0 2).not.and ((IsD0.of_mem 1 2).not.and hcode)))
  refine h1.congr fun xs ↦ (pair_mem_sNextOrder_iff).trans ?_
  simp only [eq_comm (a := basisOp _ _ _)]

theorem isD0_mem_sNextOrder :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 0 ∈ sNextOrder (xs 1) (xs 2)) := by
  refine (IsD0.bdEx_eq_pair 0 (isD0_pair_mem_sNextOrder.relabel ![0, 1, 3, 4])).congr fun xs ↦ ?_
  constructor
  · intro h
    obtain ⟨x, _, y, _, hxy⟩ := mem_prod.mp (sep_subset (sNextOrder_def (xs 1) (xs 2) ▸ h))
    exact ⟨x, y, hxy, show pair x y ∈ sNextOrder (xs 1) (xs 2) from hxy ▸ h⟩
  · rintro ⟨x, y, hxy, h⟩
    exact hxy.symm ▸ (h : pair x y ∈ sNextOrder (xs 1) (xs 2))

/-- The canonical step order extension `sNextOrder` is binary rudimentary. -/
theorem isRudimentary_sNextOrder :
    IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦ sNextOrder (xs 0) (xs 1)) := by
  have hsep := isD0_mem_sNextOrder.isRudimentary_sep
  have hB : IsRudimentary (fun xs : Fin 2 → ZFSet.{u} ↦
      (basisStep (xs 0)).prod (basisStep (xs 0))) := by
    have hbs := isRudimentary_basisStep.reindex (![0] : Fin 1 → Fin 2)
    exact (isRudimentary_prod.comp (Hs := ![fun xs ↦ basisStep (xs 0), fun xs ↦ basisStep (xs 0)])
      (Fin.forall_fin_two.mpr ⟨hbs, hbs⟩)).congr fun _ ↦ rfl
  have hcomp := hsep.comp (Hs := ![fun xs ↦ (basisStep (xs 0)).prod (basisStep (xs 0)),
      fun xs ↦ xs 0, fun xs ↦ xs 1])
    (Fin.cases hB (Fin.cases (IsRudimentary.proj 0)
      (Fin.forall_fin_one.mpr (IsRudimentary.proj 1))))
  refine hcomp.congr fun xs ↦ ?_
  ext p
  simp only [mem_sep, Matrix.cons_val_zero]
  change (p ∈ (basisStep (xs 0)).prod (basisStep (xs 0)) ∧
    p ∈ sNextOrder (xs 0) (xs 1)) ↔ p ∈ sNextOrder (xs 0) (xs 1)
  exact and_iff_right_of_imp fun hp ↦ sep_subset (sNextOrder_def (xs 0) (xs 1) ▸ hp)

private lemma isD0_mem_basisStep_succ :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ∈ basisStep (insert (xs 1) (xs 1))) := by
  have h1 : IsD0 2 (fun xs ↦ (xs 0 = xs 1 ∨ xs 0 ∈ xs 1) ∨
      ∃ i : Fin 17, ∃ a ∈ insert (xs 1) (xs 1), ∃ b ∈ insert (xs 1) (xs 1),
        xs 0 = basisOp i a b) :=
    ((IsD0.of_eq 0 1).or (IsD0.of_mem 0 1)).or <| IsD0.finEx fun i ↦
      IsD0.bdEx_insert_self 1 <| IsD0.bdEx_insert_self 2 <| (isD0_eq_basisOp i).relabel ![2, 1, 0]
  exact h1.congr fun xs ↦ by simp only [mem_basisStep_iff, mem_insert_iff]

private lemma isD0_eq_basisStep_succ :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 = basisStep (insert (xs 1) (xs 1))) := by
  have h1 : IsD0 2 (fun xs ↦ (∀ w ∈ xs 0, w ∈ basisStep (insert (xs 1) (xs 1))) ∧
      (∀ w ∈ insert (xs 1) (xs 1), w ∈ xs 0) ∧
      ∀ i : Fin 17, ∀ a ∈ insert (xs 1) (xs 1), ∀ b ∈ insert (xs 1) (xs 1),
        ∃ w ∈ xs 0, w = basisOp i a b) :=
    (IsD0.bdAll 0 (isD0_mem_basisStep_succ.relabel ![0, 2])).and <|
    (IsD0.bdAll_insert_self 1 (IsD0.of_mem (n := 3) 0 1)).and <|
      IsD0.finAll fun i ↦ IsD0.bdAll_insert_self 1 <| IsD0.bdAll_insert_self 2 <|
        IsD0.bdEx 2 <| (isD0_eq_basisOp i).relabel ![0, 2, 1]
  refine h1.congr fun xs ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun w hw ↦ (h w).mp hw, fun w hw ↦ (h w).mpr (subset_basisStep _ hw),
      fun i a ha b hb ↦ ⟨basisOp i a b, (h _).mpr (basisOp_mem_basisStep i ha hb), rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩ w
    refine ⟨h1 w, fun hw ↦ ?_⟩
    rcases mem_basisStep_iff.mp hw with hwu | ⟨i, a, ha, b, hb, rfl⟩
    · exact h2 w hwu
    · obtain ⟨w', hw', heq⟩ := h3 i a ha b hb; exact heq ▸ hw'

theorem isD0_pair_mem_sNextOrder_succ :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      pair (xs 0) (xs 1) ∈
        sNextOrder (insert (xs 2) (xs 2)) (xs 3 ∪ prod (xs 2) {xs 2})) := by
  have hru : IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      pair (xs 0) (xs 1) ∈ xs 3 ∪ prod (xs 2) {xs 2}) :=
    ((isD0_pair_mem.relabel ![0, 1, 3]).or
      ((IsD0.of_mem 0 2).and (IsD0.of_eq 1 2))).congr fun xs ↦ by
      simp [mem_union]
  have hmemU : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 0 ∈ insert (xs 1) (xs 1)) :=
    ((IsD0.of_eq 0 1).or (IsD0.of_mem 0 1)).congr fun _ ↦ mem_insert_iff
  have hcode : IsD0 4 (fun xs ↦
      ∃ i : Fin 17, ∃ a ∈ insert (xs 2) (xs 2), ∃ b ∈ insert (xs 2) (xs 2),
        xs 0 = basisOp i a b ∧
        ∀ j : Fin 17, ∀ a' ∈ insert (xs 2) (xs 2), ∀ b' ∈ insert (xs 2) (xs 2),
          xs 1 = basisOp j a' b' →
          i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ xs 3 ∪ prod (xs 2) {xs 2}) ∨
            (i.val = j.val ∧ a = a' ∧ pair b b' ∈ xs 3 ∪ prod (xs 2) {xs 2})) :=
    IsD0.finEx fun i ↦ IsD0.bdEx_insert_self 2 <| IsD0.bdEx_insert_self 3 <|
      ((isD0_eq_basisOp i).relabel ![2, 1, 0]).and <|
      IsD0.finAll fun j ↦ IsD0.bdAll_insert_self 4 <| IsD0.bdAll_insert_self 5 <|
        ((isD0_eq_basisOp j).relabel ![5, 1, 0]).imp <|
          (IsD0.constProp (i.val < j.val)).or <|
          ((IsD0.constProp (i.val = j.val)).and (hru.relabel ![3, 1, 6, 7])).or <|
          ((IsD0.constProp (i.val = j.val)).and ((IsD0.of_eq 3 1).and
            (hru.relabel ![2, 0, 6, 7])))
  have h1 : IsD0 4 (fun xs ↦ xs 0 ∈ basisStep (insert (xs 2) (xs 2)) ∧
      xs 1 ∈ basisStep (insert (xs 2) (xs 2)) ∧
      ((xs 0 ∈ insert (xs 2) (xs 2) ∧ xs 1 ∈ insert (xs 2) (xs 2) ∧
          pair (xs 0) (xs 1) ∈ xs 3 ∪ prod (xs 2) {xs 2}) ∨
       (xs 0 ∈ insert (xs 2) (xs 2) ∧ xs 1 ∉ insert (xs 2) (xs 2)) ∨
       (xs 0 ∉ insert (xs 2) (xs 2) ∧ xs 1 ∉ insert (xs 2) (xs 2) ∧
         ∃ i : Fin 17, ∃ a ∈ insert (xs 2) (xs 2), ∃ b ∈ insert (xs 2) (xs 2),
           xs 0 = basisOp i a b ∧
           ∀ j : Fin 17, ∀ a' ∈ insert (xs 2) (xs 2), ∀ b' ∈ insert (xs 2) (xs 2),
             xs 1 = basisOp j a' b' →
             i.val < j.val ∨ (i.val = j.val ∧ pair a a' ∈ xs 3 ∪ prod (xs 2) {xs 2}) ∨
               (i.val = j.val ∧ a = a' ∧ pair b b' ∈ xs 3 ∪ prod (xs 2) {xs 2})))) :=
    (isD0_mem_basisStep_succ.relabel ![0, 2]).and <|
    (isD0_mem_basisStep_succ.relabel ![1, 2]).and <|
    (((hmemU.relabel ![0, 2]).and ((hmemU.relabel ![1, 2]).and hru)).or <|
     ((hmemU.relabel ![0, 2]).and (hmemU.relabel ![1, 2]).not).or <|
     ((hmemU.relabel ![0, 2]).not.and ((hmemU.relabel ![1, 2]).not.and hcode)))
  refine h1.congr fun xs ↦ pair_mem_sNextOrder_iff.trans ?_
  simp only [eq_comm (a := basisOp _ _ _)]

private lemma isD0_eq_sNextOrder_succ :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      xs 0 = basisStep (insert (xs 2) (xs 2)) ∧
      xs 1 = sNextOrder (insert (xs 2) (xs 2)) (xs 3 ∪ prod (xs 2) {xs 2})) := by
  have h1 : IsD0 4 (fun xs ↦
      xs 0 = basisStep (insert (xs 2) (xs 2)) ∧
      (∀ p ∈ xs 1, ∃ x y, p = pair x y ∧
        pair x y ∈ sNextOrder (insert (xs 2) (xs 2)) (xs 3 ∪ prod (xs 2) {xs 2})) ∧
      ∀ x ∈ xs 0, ∀ y ∈ xs 0,
        pair x y ∈ sNextOrder (insert (xs 2) (xs 2)) (xs 3 ∪ prod (xs 2) {xs 2}) →
        pair x y ∈ xs 1) :=
    (isD0_eq_basisStep_succ.relabel ![0, 2]).and <|
    (IsD0.bdAll 1 (IsD0.bdEx_eq_pair 0
      (isD0_pair_mem_sNextOrder_succ.relabel ![0, 1, 5, 6]))).and <|
    (IsD0.bdAll 0 (IsD0.bdAll 1
      ((isD0_pair_mem_sNextOrder_succ.relabel ![1, 0, 4, 5]).imp
        (isD0_pair_mem.relabel ![1, 0, 3]))))
  refine h1.congr fun xs ↦ ?_
  refine and_congr_right fun hs0 ↦ ?_
  rw [ZFSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun p hp ↦ ?_, fun x _ y _ hxy ↦ (h _).mpr hxy⟩
    have hmem := (h p).mp hp
    obtain ⟨x, _, y, _, rfl⟩ := mem_prod.mp (sep_subset (sNextOrder_def _ _ ▸ hmem))
    exact ⟨x, y, rfl, hmem⟩
  · rintro ⟨hsub, hsup⟩ p
    constructor
    · intro hp; obtain ⟨x, y, rfl, hxy⟩ := hsub p hp; exact hxy
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (sep_subset (sNextOrder_def _ _ ▸ hp))
      exact hsup x (hs0 ▸ hx) y (hs0 ▸ hy) hp

/-! ### 4. The $\Delta_0$ Sequence Predicate `IsSOrdSeq` -/

/-- $\Delta_0$-definable recursion certificate `IsSOrdSeq ν F` characterizing `F = sOrdSeq α`
when `ν = α.toZFSet`. -/
def IsSOrdSeq (ν F : ZFSet.{u}) : Prop :=
  ν.IsOrdinal ∧
  (∀ p ∈ F, ∃ ξ ∈ insert ν ν, ∃ s r : ZFSet.{u}, p = pair ξ (pair s r)) ∧
  (∀ ξ ∈ insert ν ν, ∃ q, pair ξ q ∈ F) ∧
  (∀ ξ q₁, pair ξ q₁ ∈ F → ∀ ξ' q₂, pair ξ' q₂ ∈ F → ξ = ξ' → q₁ = q₂) ∧
  (pair (∅ : ZFSet.{u}) (pair ∅ ∅) ∈ F) ∧
  (∀ ξ ∈ ν, ∀ ξ' ∈ insert ν ν, ξ' = insert ξ ξ →
    ∀ a q, pair a q ∈ F → a = ξ → ∀ s r, q = pair s r →
    ∀ a' q', pair a' q' ∈ F → a' = ξ' → ∀ s' r', q' = pair s' r' →
      s' = basisStep (insert s s) ∧ r' = sNextOrder (insert s s) (r ∪ prod s {s})) ∧
  (∀ o ∈ insert ν ν, (∃ ξ ∈ o, True) → (∀ ξ ∈ o, ∃ η ∈ o, ξ ∈ η) →
    ∀ a q, pair a q ∈ F → a = o → ∀ s r, q = pair s r →
      (∀ x ∈ s, ∃ ξ ∈ o, ∃ a₁ q₁, pair a₁ q₁ ∈ F ∧ a₁ = ξ ∧
          ∃ s₁ r₁, q₁ = pair s₁ r₁ ∧ x ∈ s₁) ∧
      (∀ ξ ∈ o, ∀ a₁ q₁, pair a₁ q₁ ∈ F → a₁ = ξ →
          ∀ s₁ r₁, q₁ = pair s₁ r₁ → ∀ x ∈ s₁, x ∈ s) ∧
      (∀ x ∈ r, ∃ ξ ∈ o, ∃ a₁ q₁, pair a₁ q₁ ∈ F ∧ a₁ = ξ ∧
          ∃ s₁ r₁, q₁ = pair s₁ r₁ ∧ x ∈ r₁) ∧
      (∀ ξ ∈ o, ∀ a₁ q₁, pair a₁ q₁ ∈ F → a₁ = ξ →
          ∀ s₁ r₁, q₁ = pair s₁ r₁ → ∀ x ∈ r₁, x ∈ r))

/-- Definitional unfolding of `ZFSet.IsSOrdSeq`. -/
theorem isSOrdSeq_def (ν F : ZFSet.{u}) :
    IsSOrdSeq ν F =
      (ν.IsOrdinal ∧
      (∀ p ∈ F, ∃ ξ ∈ insert ν ν, ∃ s r : ZFSet.{u}, p = pair ξ (pair s r)) ∧
      (∀ ξ ∈ insert ν ν, ∃ q, pair ξ q ∈ F) ∧
      (∀ ξ q₁, pair ξ q₁ ∈ F → ∀ ξ' q₂, pair ξ' q₂ ∈ F → ξ = ξ' → q₁ = q₂) ∧
      (pair (∅ : ZFSet.{u}) (pair ∅ ∅) ∈ F) ∧
      (∀ ξ ∈ ν, ∀ ξ' ∈ insert ν ν, ξ' = insert ξ ξ →
        ∀ a q, pair a q ∈ F → a = ξ → ∀ s r, q = pair s r →
        ∀ a' q', pair a' q' ∈ F → a' = ξ' → ∀ s' r', q' = pair s' r' →
          s' = basisStep (insert s s) ∧ r' = sNextOrder (insert s s) (r ∪ prod s {s})) ∧
      (∀ o ∈ insert ν ν, (∃ ξ ∈ o, True) → (∀ ξ ∈ o, ∃ η ∈ o, ξ ∈ η) →
        ∀ a q, pair a q ∈ F → a = o → ∀ s r, q = pair s r →
          (∀ x ∈ s, ∃ ξ ∈ o, ∃ a₁ q₁, pair a₁ q₁ ∈ F ∧ a₁ = ξ ∧
              ∃ s₁ r₁, q₁ = pair s₁ r₁ ∧ x ∈ s₁) ∧
          (∀ ξ ∈ o, ∀ a₁ q₁, pair a₁ q₁ ∈ F → a₁ = ξ →
              ∀ s₁ r₁, q₁ = pair s₁ r₁ → ∀ x ∈ s₁, x ∈ s) ∧
          (∀ x ∈ r, ∃ ξ ∈ o, ∃ a₁ q₁, pair a₁ q₁ ∈ F ∧ a₁ = ξ ∧
              ∃ s₁ r₁, q₁ = pair s₁ r₁ ∧ x ∈ r₁) ∧
          (∀ ξ ∈ o, ∀ a₁ q₁, pair a₁ q₁ ∈ F → a₁ = ξ →
              ∀ s₁ r₁, q₁ = pair s₁ r₁ → ∀ x ∈ r₁, x ∈ r))) := rfl

/-- `IsSOrdSeq ν F` is $\Delta_0$-definable. -/
theorem isD0_isSOrdSeq : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsSOrdSeq (xs 0) (xs 1)) := by
  have hc1 : IsD0 2 (fun xs ↦ (xs 0).IsOrdinal) := isD0_isOrdinal.relabel ![0]
  have hc2 : IsD0 2 (fun xs ↦
      ∀ p ∈ xs 1, ∃ ξ ∈ insert (xs 0) (xs 0), ∃ s r, p = pair ξ (pair s r)) := by
    have h := IsD0.bdAll 1 <| IsD0.bdEx_eq_pair 0 <|
      ((IsD0.of_eq 0 3).or (IsD0.of_mem 0 3)).and <|
      IsD0.bdEx_eq_pair 1 (IsD0.top (n := 7))
    refine h.congr fun xs ↦ forall₂_congr fun p _ ↦ ?_
    constructor
    · rintro ⟨ξ, hξ, s, r, rfl⟩
      exact ⟨ξ, pair s r, rfl, mem_insert_iff.mp hξ, s, r, rfl, trivial⟩
    · rintro ⟨ξ, q, rfl, hξ, s, r, rfl, _⟩
      exact ⟨ξ, mem_insert_iff.mpr hξ, s, r, rfl⟩
  have hc3 : IsD0 2 (fun xs ↦ ∀ ξ ∈ insert (xs 0) (xs 0), ∃ q, pair ξ q ∈ xs 1) := by
    have h := IsD0.bdAll_insert_self 0 <| IsD0.bdEx_pair_mem 2 (IsD0.of_eq (n := 5) 0 2)
    refine h.congr fun xs ↦ forall₂_congr fun ξ _ ↦ ?_
    constructor
    · rintro ⟨q, hq⟩; exact ⟨ξ, q, hq, rfl⟩
    · rintro ⟨w, q, hq, e⟩
      have he : w = ξ := e
      exact ⟨q, he ▸ hq⟩
  have hc4 : IsD0 2 (fun xs ↦
      ∀ ξ q₁, pair ξ q₁ ∈ xs 1 → ∀ ξ' q₂, pair ξ' q₂ ∈ xs 1 → ξ = ξ' → q₁ = q₂) :=
    IsD0.bdAll_pair_mem 1 <| IsD0.bdAll_pair_mem 3 <|
      (IsD0.of_eq (n := 6) 2 0).imp (IsD0.of_eq 3 1)
  have hc5 : IsD0 2 (fun xs ↦ pair (∅ : ZFSet.{u}) (pair ∅ ∅) ∈ xs 1) := by
    have h := IsD0.bdEx_pair_mem (n := 2) 1 <|
      (isD0_eq_empty.relabel ![0]).and <|
      IsD0.bdEx_eq_pair 1 ((isD0_eq_empty.relabel ![0]).and (isD0_eq_empty.relabel ![1]))
    refine h.congr fun xs ↦ ?_
    constructor
    · intro hp; exact ⟨∅, pair ∅ ∅, hp, rfl, ∅, ∅, rfl, rfl, rfl⟩
    · rintro ⟨_, _, hp, rfl, _, _, rfl, rfl, rfl⟩; exact hp
  have hc6 : IsD0 2 (fun xs ↦
      ∀ ξ ∈ xs 0, ∀ ξ' ∈ insert (xs 0) (xs 0), ξ' = insert ξ ξ →
        ∀ a q, pair a q ∈ xs 1 → a = ξ → ∀ s r, q = pair s r →
        ∀ a' q', pair a' q' ∈ xs 1 → a' = ξ' → ∀ s' r', q' = pair s' r' →
          s' = basisStep (insert s s) ∧ r' = sNextOrder (insert s s) (r ∪ prod s {s})) :=
    IsD0.bdAll 0 <| IsD0.bdAll_insert_self 1 <|
      (isD0_eq_insert.relabel ![0, 1, 1]).imp <|
      IsD0.bdAll_pair_mem 3 <| (IsD0.of_eq 0 3).imp <| IsD0.bdAll_eq_pair 1 <|
      IsD0.bdAll_pair_mem 7 <| (IsD0.of_eq 0 6).imp <| IsD0.bdAll_eq_pair 1 <|
      isD0_eq_sNextOrder_succ.relabel ![0, 1, 4, 5]
  have hc7 : IsD0 2 (fun xs ↦
      ∀ o ∈ insert (xs 0) (xs 0), (∃ ξ ∈ o, True) → (∀ ξ ∈ o, ∃ η ∈ o, ξ ∈ η) →
        ∀ a q, pair a q ∈ xs 1 → a = o → ∀ s r, q = pair s r →
          (∀ x ∈ s, ∃ ξ ∈ o, ∃ a₁ q₁, pair a₁ q₁ ∈ xs 1 ∧ a₁ = ξ ∧
              ∃ s₁ r₁, q₁ = pair s₁ r₁ ∧ x ∈ s₁) ∧
          (∀ ξ ∈ o, ∀ a₁ q₁, pair a₁ q₁ ∈ xs 1 → a₁ = ξ →
              ∀ s₁ r₁, q₁ = pair s₁ r₁ → ∀ x ∈ s₁, x ∈ s) ∧
          (∀ x ∈ r, ∃ ξ ∈ o, ∃ a₁ q₁, pair a₁ q₁ ∈ xs 1 ∧ a₁ = ξ ∧
              ∃ s₁ r₁, q₁ = pair s₁ r₁ ∧ x ∈ r₁) ∧
          (∀ ξ ∈ o, ∀ a₁ q₁, pair a₁ q₁ ∈ xs 1 → a₁ = ξ →
              ∀ s₁ r₁, q₁ = pair s₁ r₁ → ∀ x ∈ r₁, x ∈ r)) :=
    IsD0.bdAll_insert_self 0 <|
      (IsD0.bdEx 0 (IsD0.top (n := 4))).imp <|
      (IsD0.bdAll 0 (IsD0.bdEx 1 (IsD0.of_mem (n := 5) 1 0))).imp <|
      IsD0.bdAll_pair_mem 2 <| (IsD0.of_eq 0 2).imp <| IsD0.bdAll_eq_pair 1 <|
      (IsD0.bdAll 0 (IsD0.bdEx 5 (IsD0.bdEx_pair_mem 8
        ((IsD0.of_eq 0 2).and (IsD0.bdEx_eq_pair 1 (IsD0.of_mem 5 0)))))).and <|
      (IsD0.bdAll 4 (IsD0.bdAll_pair_mem 7
        ((IsD0.of_eq 0 2).imp (IsD0.bdAll_eq_pair 1 (IsD0.bdAll 0 (IsD0.of_mem 0 6)))))).and <|
      (IsD0.bdAll 1 (IsD0.bdEx 5 (IsD0.bdEx_pair_mem 8
        ((IsD0.of_eq 0 2).and (IsD0.bdEx_eq_pair 1 (IsD0.of_mem 5 1)))))).and <|
      (IsD0.bdAll 4 (IsD0.bdAll_pair_mem 7
        ((IsD0.of_eq 0 2).imp (IsD0.bdAll_eq_pair 1 (IsD0.bdAll 1 (IsD0.of_mem 0 7))))))
  exact (hc1.and <| hc2.and <| hc3.and <| hc4.and <| hc5.and <| hc6.and hc7).congr fun _ ↦ Iff.rfl

private lemma isOrdinal_exists_toZFSet {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    ∃ α : Ordinal.{u}, x = α.toZFSet :=
  ⟨x.rank, hx.toZFSet_rank_eq.symm⟩

private lemma pair_mem_of_isTransitive {m a b : ZFSet.{u}} (hm : m.IsTransitive)
    (h : pair a b ∈ m) : a ∈ m ∧ b ∈ m := by
  have h1 : ({a} : ZFSet.{u}) ∈ m := hm.mem_trans (by simp [pair]) h
  have h2 : ({a, b} : ZFSet.{u}) ∈ m := hm.mem_trans (by simp [pair]) h
  exact ⟨hm.mem_trans (mem_singleton.mpr rfl) h1, hm.mem_trans (by simp) h2⟩

theorem toZFSet_add_one_eq_insert (ξ : Ordinal.{u}) :
    (ξ + 1).toZFSet = insert ξ.toZFSet ξ.toZFSet := by
  ext z; simp only [Ordinal.mem_toZFSet_iff, mem_insert_iff]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rcases (Order.lt_add_one_iff.mp hη).lt_or_eq with hlt | rfl
    · exact Or.inr ⟨η, hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨η, hη, rfl⟩)
    · exact ⟨ξ, Order.lt_add_one_iff.mpr le_rfl, rfl⟩
    · exact ⟨η, hη.trans (Order.lt_add_one_iff.mpr le_rfl), rfl⟩

/-- `IsSOrdSeq ν F` holds iff `ν = α.toZFSet` and `F = sOrdSeq α` for some ordinal `α`. -/
theorem isSOrdSeq_iff {ν F : ZFSet.{u}} :
    IsSOrdSeq ν F ↔ ∃ α : Ordinal.{u}, ν = α.toZFSet ∧ F = sOrdSeq α := by
  constructor
  · rintro ⟨hord, hdom, htot, hfun, h0, hsucc, hlim⟩
    obtain ⟨α, rfl⟩ := isOrdinal_exists_toZFSet hord
    refine ⟨α, rfl, ?_⟩
    have hval : ∀ ξ : Ordinal.{u}, ξ ≤ α →
        pair ξ.toZFSet (pair (sStage ξ) (sOrder ξ)) ∈ F := by
      intro ξ
      induction ξ using Ordinal.limitRecOn with
      | zero => intro _; simpa using h0
      | add_one ξ ih =>
        intro hξ
        have hlt : ξ < α := Order.add_one_le_iff.mp hξ
        have hξmem : ξ.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        have hξ'mem : (ξ + 1).toZFSet ∈ insert α.toZFSet α.toZFSet := by
          rcases hξ.lt_or_eq with h | rfl
          · exact mem_insert_of_mem _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
          · exact mem_insert _ _
        obtain ⟨q', hq'⟩ := htot _ hξ'mem
        obtain ⟨_, _, s', r', hp'⟩ := hdom _ hq'
        obtain ⟨_, rfl⟩ := pair_injective hp'
        have hstep := hsucc ξ.toZFSet hξmem (ξ + 1).toZFSet hξ'mem
          (toZFSet_add_one_eq_insert ξ) _ _ (ih hlt.le) rfl _ _ rfl _ _ hq' rfl _ _ rfl
        rw [sStage_add_one, sOrder_add_one, ← hstep.1, ← hstep.2]
        exact hq'
      | limit o ho ih =>
        intro hoα
        have hom : o.toZFSet ∈ insert α.toZFSet α.toZFSet := by
          rcases hoα.lt_or_eq with h | rfl
          · exact mem_insert_of_mem _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
          · exact mem_insert _ _
        obtain ⟨q, hq⟩ := htot _ hom
        obtain ⟨_, _, s, r, hp⟩ := hdom _ hq
        obtain ⟨_, rfl⟩ := pair_injective hp
        have hne : ∃ ξ ∈ o.toZFSet, True :=
          ⟨(0 : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ho.pos, trivial⟩
        have hnomax : ∀ ξ ∈ o.toZFSet, ∃ η ∈ o.toZFSet, ξ ∈ η := fun ξ hξ ↦ by
          obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
          exact ⟨(ζ + 1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.add_one_lt hζ),
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr le_rfl)⟩
        obtain ⟨hs1, hs2, hr1, hr2⟩ := hlim o.toZFSet hom hne hnomax _ _ hq rfl _ _ rfl
        have hsEq : s = sStage o := by
          rw [sStage_of_isSuccLimit ho]; ext x; rw [mem_iUnion]
          constructor
          · intro hx
            obtain ⟨ξz, hξz, a₁, q₁, hq₁, rfl, s₁, r₁, rfl, hxs₁⟩ := hs1 x hx
            obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξz
            have hqEq := hfun _ _ hq₁ _ _ (ih ζ hζ (hζ.le.trans hoα)) rfl
            obtain ⟨rfl, _⟩ := pair_injective hqEq
            exact ⟨⟨ζ, hζ⟩, hxs₁⟩
          · rintro ⟨⟨ζ, hζ⟩, hx⟩
            exact hs2 ζ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ) _ _
              (ih ζ hζ (hζ.le.trans hoα)) rfl _ _ rfl x hx
        have hrEq : r = sOrder o := by
          rw [sOrder_of_isSuccLimit ho]; ext x; rw [mem_iUnion]
          constructor
          · intro hx
            obtain ⟨ξz, hξz, a₁, q₁, hq₁, rfl, s₁, r₁, rfl, hxr₁⟩ := hr1 x hx
            obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξz
            have hqEq := hfun _ _ hq₁ _ _ (ih ζ hζ (hζ.le.trans hoα)) rfl
            obtain ⟨_, rfl⟩ := pair_injective hqEq
            exact ⟨⟨ζ, hζ⟩, hxr₁⟩
          · rintro ⟨⟨ζ, hζ⟩, hx⟩
            exact hr2 ζ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ) _ _
              (ih ζ hζ (hζ.le.trans hoα)) rfl _ _ rfl x hx
        rw [← hsEq, ← hrEq]; exact hq
    ext p; rw [mem_sOrdSeq_iff]
    constructor
    · intro hp
      obtain ⟨ξz, hξz, s, r, rfl⟩ := hdom p hp
      have hξle : ∃ ξ ≤ α, ξz = ξ.toZFSet := by
        rcases mem_insert_iff.mp hξz with rfl | hm
        · exact ⟨α, le_rfl, rfl⟩
        · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
          exact ⟨ξ, hξ.le, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := hξle
      have hqEq := hfun _ _ hp _ _ (hval ξ hξ) rfl
      exact ⟨ξ, hξ, by rw [hqEq]⟩
    · rintro ⟨ξ, hξ, rfl⟩; exact hval ξ hξ
  · rintro ⟨α, rfl, rfl⟩
    refine ⟨isOrdinal_toZFSet α, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨ξ, hξ, rfl⟩ := mem_sOrdSeq_iff.mp hp
      refine ⟨ξ.toZFSet, ?_, sStage ξ, sOrder ξ, rfl⟩
      rcases hξ.lt_or_eq with hlt | rfl
      · exact mem_insert_of_mem _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      · exact mem_insert _ _
    · intro ξz hξz
      rcases mem_insert_iff.mp hξz with rfl | hm
      · exact ⟨pair (sStage α) (sOrder α), mem_sOrdSeq_iff.mpr ⟨α, le_rfl, rfl⟩⟩
      · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
        exact ⟨pair (sStage ξ) (sOrder ξ), mem_sOrdSeq_iff.mpr ⟨ξ, hξ.le, rfl⟩⟩
    · intro ξ q₁ h₁ ξ' q₂ h₂ heq; subst heq
      obtain ⟨η₁, _, hp₁⟩ := mem_sOrdSeq_iff.mp h₁
      obtain ⟨η₂, _, hp₂⟩ := mem_sOrdSeq_iff.mp h₂
      obtain ⟨e1, eq1⟩ := pair_injective hp₁
      obtain ⟨e2, eq2⟩ := pair_injective hp₂
      have hη : η₁ = η₂ := Ordinal.toZFSet_injective (e1.symm.trans e2)
      rw [eq1, eq2, hη]
    · exact mem_sOrdSeq_iff.mpr ⟨0, zero_le, by simp⟩
    · intro ξz hξz ξ'z _ hξ' a q hq ha s r hsr a' q' hq' ha' s' r' hsr'
      rw [ha] at hq; rw [ha'] at hq'; subst hsr; subst hsr'
      obtain ⟨ξ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξz
      have hξ'eq : ξ'z = (ξ + 1).toZFSet := hξ'.trans (toZFSet_add_one_eq_insert ξ).symm
      rw [hξ'eq] at hq'
      obtain ⟨_, hp1⟩ := pair_mem_sOrdSeq_iff.mp hq
      obtain ⟨_, hp2⟩ := pair_mem_sOrdSeq_iff.mp hq'
      obtain ⟨rfl, rfl⟩ := pair_injective hp1
      obtain ⟨rfl, rfl⟩ := pair_injective hp2
      exact ⟨sStage_add_one ξ, sOrder_add_one ξ⟩
    · intro oz hoz hne hnomax a q hq ha s r hsr
      rw [ha] at hq; subst hsr
      have ho_ord : oz.IsOrdinal := by
        rcases mem_insert_iff.mp hoz with rfl | hm
        · exact isOrdinal_toZFSet α
        · exact (isOrdinal_toZFSet α).mem hm
      obtain ⟨o, rfl⟩ := isOrdinal_exists_toZFSet ho_ord
      have ho_lim : IsSuccLimit o := by
        refine Ordinal.isSuccLimit_iff.mpr ⟨?_, Order.isSuccPrelimit_iff_succ_lt.mpr fun ζ hζ ↦ ?_⟩
        · rintro rfl; obtain ⟨ξ, hξ, _⟩ := hne
          exact notMem_empty ξ (Ordinal.toZFSet_zero ▸ hξ)
        · obtain ⟨ηz, hηz, hζη⟩ := hnomax ζ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ)
          obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hηz
          exact (Order.succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hζη)).trans_lt hη
      obtain ⟨hoα, hp⟩ := pair_mem_sOrdSeq_iff.mp hq
      obtain ⟨rfl, rfl⟩ := pair_injective hp
      refine ⟨fun x hx ↦ ?_, fun ξz hξz a₁ q₁ hq₁ ha₁ s₁ r₁ hsr₁ x hx ↦ ?_,
        fun x hx ↦ ?_, fun ξz hξz a₁ q₁ hq₁ ha₁ s₁ r₁ hsr₁ x hx ↦ ?_⟩
      · rw [sStage_of_isSuccLimit ho_lim] at hx
        obtain ⟨⟨ζ, hζ⟩, hxζ⟩ := mem_iUnion.mp hx
        exact ⟨ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ, ζ.toZFSet,
          pair (sStage ζ) (sOrder ζ),
          pair_mem_sOrdSeq_iff.mpr ⟨hζ.le.trans hoα, rfl⟩, rfl, sStage ζ, sOrder ζ, rfl, hxζ⟩
      · rw [ha₁] at hq₁; subst hsr₁
        obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξz
        obtain ⟨rfl, rfl⟩ := pair_injective (pair_mem_sOrdSeq_iff.mp hq₁).2
        rw [sStage_of_isSuccLimit ho_lim]; exact mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hx⟩
      · rw [sOrder_of_isSuccLimit ho_lim] at hx
        obtain ⟨⟨ζ, hζ⟩, hxζ⟩ := mem_iUnion.mp hx
        exact ⟨ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ, ζ.toZFSet,
          pair (sStage ζ) (sOrder ζ),
          pair_mem_sOrdSeq_iff.mpr ⟨hζ.le.trans hoα, rfl⟩, rfl, sStage ζ, sOrder ζ, rfl, hxζ⟩
      · rw [ha₁] at hq₁; subst hsr₁
        obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξz
        obtain ⟨rfl, rfl⟩ := pair_injective (pair_mem_sOrdSeq_iff.mp hq₁).2
        rw [sOrder_of_isSuccLimit ho_lim]; exact mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hx⟩

/-! ### 5. Membership of `sOrdSeq` in `jensen α` and Inner Models -/

private lemma sOrdSeq_mem_jensen_add_one_of_step {β : Ordinal.{u}}
    (h0 : sOrdSeq (Ordinal.omega0 * β) ∈ jensen (β + 1)) (n : ℕ) :
    sOrdSeq (Ordinal.omega0 * β + (n : Ordinal.{u})) ∈ jensen (β + 1) := by
  have hpos : (0 : Ordinal.{u}) < β + 1 :=
    (zero_le (a := β)).trans_lt (Order.lt_add_one_iff.mpr le_rfl)
  have hrc : (jensen (β + 1)).IsRudClosedSet := isRudClosedSet_jensen_of_pos hpos
  have htr : (jensen (β + 1)).IsTransitive := isTransitive_jensen (β + 1)
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hEq : Ordinal.omega0 * β + ((n + 1 : ℕ) : Ordinal.{u}) =
        (Ordinal.omega0 * β + (n : Ordinal.{u})) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [hEq, sOrdSeq_add_one]
    set ν := Ordinal.omega0 * β + (n : Ordinal.{u})
    have hpm : pair ν.toZFSet (pair (sStage ν) (sOrder ν)) ∈ jensen (β + 1) :=
      htr.mem_trans (pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩) ih
    obtain ⟨hνz, hsr⟩ := pair_mem_of_isTransitive htr hpm
    obtain ⟨hs, hr⟩ := pair_mem_of_isTransitive htr hsr
    have hν' : (ν + 1).toZFSet ∈ jensen (β + 1) := by
      rw [toZFSet_add_one_eq_insert]; exact hrc.succ_mem hνz
    have hu : insert (sStage ν) (sStage ν) ∈ jensen (β + 1) := hrc.succ_mem hs
    have hru : sOrder ν ∪ prod (sStage ν) {sStage ν} ∈ jensen (β + 1) :=
      hrc.union_mem hr (hrc.prod_mem hs (hrc.singleton_mem hs))
    have hs' : sStage (ν + 1) ∈ jensen (β + 1) := by
      rw [sStage_add_one]
      exact hrc isRudimentary_basisStep ![insert (sStage ν) (sStage ν)]
        (Fin.forall_fin_one.mpr hu)
    have hr' : sOrder (ν + 1) ∈ jensen (β + 1) := by
      rw [sOrder_add_one]
      exact hrc isRudimentary_sNextOrder ![insert (sStage ν) (sStage ν),
        sOrder ν ∪ prod (sStage ν) {sStage ν}] (Fin.forall_fin_two.mpr ⟨hu, hru⟩)
    exact hrc.insert_mem (hrc.pair_mem hν' (hrc.pair_mem hs' hr')) ih

/-- For every ordinal `α` and every `ν < ω * α`, the cumulative sequence `sOrdSeq ν` belongs to
`jensen α`. -/
theorem sOrdSeq_mem_jensen {α ν : Ordinal.{u}} (hν : ν < Ordinal.omega0 * α) :
    sOrdSeq ν ∈ jensen α := by
  induction α using Ordinal.limitRecOn generalizing ν with
  | zero => rw [mul_zero] at hν; exact (not_lt_zero hν).elim
  | add_one β ih =>
    have hpos : (0 : Ordinal.{u}) < β + 1 :=
      (zero_le (a := β)).trans_lt (Order.lt_add_one_iff.mpr le_rfl)
    have hrc : (jensen (β + 1)).IsRudClosedSet := isRudClosedSet_jensen_of_pos hpos
    have hbase : sOrdSeq (Ordinal.omega0 * β) ∈ jensen (β + 1) := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ β) with rfl | hβpos
      · rw [mul_zero, sOrdSeq_zero]
        exact hrc.singleton_mem (hrc.pair_mem hrc.empty_mem
          (hrc.pair_mem hrc.empty_mem hrc.empty_mem))
      · have hJmem : jensen β ∈ jensen (β + 1) := by
          rw [jensen_add_one]; exact subset_rudClosure _ (mem_insert _ _)
        have hOrdEq : (Ordinal.omega0 * β).toZFSet = (jensen β).sep IsOrdinal := by
          ext z; simp only [mem_sep, Ordinal.mem_toZFSet_iff]
          constructor
          · rintro ⟨ξ, hξ, rfl⟩
            exact ⟨toZFSet_mem_jensen_iff.mpr hξ, isOrdinal_toZFSet ξ⟩
          · rintro ⟨hz, hord⟩
            obtain ⟨ξ, rfl⟩ := isOrdinal_exists_toZFSet hord
            exact ⟨ξ, toZFSet_mem_jensen_iff.mp hz, rfl⟩
        have hOrdMem : (Ordinal.omega0 * β).toZFSet ∈ jensen (β + 1) := by
          rw [hOrdEq]
          exact hrc isD0_isOrdinal.isRudimentary_sep ![jensen β] (Fin.forall_fin_one.mpr hJmem)
        let A := (Ordinal.omega0 * β).toZFSet.prod ((jensen β).prod (jensen β))
        have hAm : A ∈ jensen (β + 1) := hrc.prod_mem hOrdMem (hrc.prod_mem hJmem hJmem)
        have hPredD0 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
            ∃ F ∈ xs 1, ∃ ξ q, xs 0 = pair ξ q ∧ IsSOrdSeq ξ F ∧ xs 0 ∈ F) :=
          IsD0.bdEx 1 <| IsD0.bdEx_eq_pair 1 <|
            (isD0_isSOrdSeq.relabel ![0, 2]).and (IsD0.of_mem 3 2)
        have hLtMem : A.sep (fun p ↦ ∃ F ∈ jensen β, ∃ ξ q,
            p = pair ξ q ∧ IsSOrdSeq ξ F ∧ p ∈ F) ∈ jensen (β + 1) :=
          hrc hPredD0.isRudimentary_sep ![A, jensen β] (Fin.forall_fin_two.mpr ⟨hAm, hJmem⟩)
        set L := A.sep (fun p ↦ ∃ F ∈ jensen β, ∃ ξ q, p = pair ξ q ∧ IsSOrdSeq ξ F ∧ p ∈ F)
        have hL_iff : ∀ p, p ∈ L ↔
            ∃ ξ < Ordinal.omega0 * β, p = pair ξ.toZFSet (pair (sStage ξ) (sOrder ξ)) := by
          intro p; simp only [L, mem_sep, A]
          constructor
          · rintro ⟨hpA, F, _, ξz, q, rfl, hseq, hmem⟩
            obtain ⟨ξ, rfl, rfl⟩ := isSOrdSeq_iff.mp hseq
            obtain ⟨_, rfl⟩ := pair_mem_sOrdSeq_iff.mp hmem
            exact ⟨ξ, Ordinal.toZFSet_mem_toZFSet_iff.mp (pair_mem_prod.mp hpA).1, rfl⟩
          · rintro ⟨ξ, hξ, rfl⟩
            have hseqMem : sOrdSeq ξ ∈ jensen β := ih hξ
            have htrβ := isTransitive_jensen β
            have hp1 : pair ξ.toZFSet (pair (sStage ξ) (sOrder ξ)) ∈ jensen β :=
              htrβ.mem_trans (pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩) hseqMem
            obtain ⟨hsMem, hrMem⟩ :=
              pair_mem_of_isTransitive htrβ (pair_mem_of_isTransitive htrβ hp1).2
            exact ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ,
                pair_mem_prod.mpr ⟨hsMem, hrMem⟩⟩,
              sOrdSeq ξ, hseqMem, ξ.toZFSet, pair (sStage ξ) (sOrder ξ), rfl,
              isSOrdSeq_iff.mpr ⟨ξ, rfl, rfl⟩, pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩⟩
        have hlim : IsSuccLimit (Ordinal.omega0 * β) :=
          Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hβpos
        have hrEq : sOrder (Ordinal.omega0 * β) = ⋃₀ (zfRan (zfRan L)) := by
          rw [sOrder_of_isSuccLimit hlim]; ext w
          simp only [mem_iUnion, mem_sUnion, mem_zfRan_iff]
          constructor
          · rintro ⟨⟨ξ, hξ⟩, hw⟩
            exact ⟨sOrder ξ, ⟨sStage ξ, ⟨ξ.toZFSet, (hL_iff _).mpr ⟨ξ, hξ, rfl⟩⟩⟩, hw⟩
          · rintro ⟨r, ⟨s, ⟨ξz, hmem⟩⟩, hw⟩
            obtain ⟨ξ, hξ, hp⟩ := (hL_iff _).mp hmem
            obtain ⟨_, hp2⟩ := pair_injective hp
            obtain ⟨_, rfl⟩ := pair_injective hp2
            exact ⟨⟨ξ, hξ⟩, hw⟩
        have hrMem : sOrder (Ordinal.omega0 * β) ∈ jensen (β + 1) := by
          rw [hrEq]
          have hran : IsRudimentary (fun xs : Fin 1 → ZFSet.{u} ↦ zfRan (xs 0)) :=
            ((isRudimentary_basisOp 7).reindex ![0, 0]).congr fun _ ↦ by simp [basisOp_def]
          have hL1 : zfRan L ∈ jensen (β + 1) := hrc hran ![L] (Fin.forall_fin_one.mpr hLtMem)
          have hL2 : zfRan (zfRan L) ∈ jensen (β + 1) :=
            hrc hran ![zfRan L] (Fin.forall_fin_one.mpr hL1)
          exact hrc.sUnion_mem hL2
        have hSeqEq : sOrdSeq (Ordinal.omega0 * β) =
            insert (pair (Ordinal.omega0 * β).toZFSet
              (pair (sStage (Ordinal.omega0 * β)) (sOrder (Ordinal.omega0 * β)))) L := by
          ext p; rw [mem_sOrdSeq_iff, mem_insert_iff, hL_iff]
          constructor
          · rintro ⟨ξ, hξ, rfl⟩
            rcases hξ.lt_or_eq with hlt | rfl
            · exact Or.inr ⟨ξ, hlt, rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨ξ, hξ, rfl⟩)
            · exact ⟨Ordinal.omega0 * β, le_rfl, rfl⟩
            · exact ⟨ξ, hξ.le, rfl⟩
        rw [hSeqEq, sStage_omega0_mul]
        exact hrc.insert_mem (hrc.pair_mem hOrdMem (hrc.pair_mem hJmem hrMem)) hLtMem
    by_cases hle : ν < Ordinal.omega0 * β
    · exact jensen_subset_of_le le_self_add (ih hle)
    · have hge : Ordinal.omega0 * β ≤ ν := not_lt.mp hle
      have hdiff : ν - Ordinal.omega0 * β < Ordinal.omega0 := by
        rw [← add_lt_add_iff_left (Ordinal.omega0 * β), Ordinal.add_sub_cancel_of_le hge]
        simpa [mul_add, mul_one] using hν
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiff
      have hνEq : ν = Ordinal.omega0 * β + (n : Ordinal.{u}) := by
        rw [← hn, Ordinal.add_sub_cancel_of_le hge]
      rw [hνEq]
      exact sOrdSeq_mem_jensen_add_one_of_step hbase n
  | limit o ho ih =>
    have hdiv : ν / Ordinal.omega0 < o :=
      (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hν
    have hβ : ν / Ordinal.omega0 + 1 < o := ho.add_one_lt hdiv
    have hνlt : ν < Ordinal.omega0 * (ν / Ordinal.omega0 + 1) := by
      have h := Ordinal.lt_mul_succ_div ν Ordinal.omega0_pos.ne'
      simpa [Order.succ_eq_add_one] using h
    exact jensen_subset_of_le hβ.le (ih _ hβ hνlt)

/-- For every `ν < ω * α`, `sStage ν ∈ jensen α`. -/
theorem sStage_mem_jensen_of_lt {α ν : Ordinal.{u}} (hν : ν < Ordinal.omega0 * α) :
    sStage ν ∈ jensen α := by
  rw [← sStage_omega0_mul]; exact sStage_mem_of_lt hν

/-- For every `ν < ω * α`, `sOrder ν ∈ jensen α`. -/
theorem sOrder_mem_jensen_of_lt {α ν : Ordinal.{u}} (hν : ν < Ordinal.omega0 * α) :
    sOrder ν ∈ jensen α := by
  have htr := isTransitive_jensen α
  have h1 : pair ν.toZFSet (pair (sStage ν) (sOrder ν)) ∈ jensen α :=
    htr.mem_trans (pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩) (sOrdSeq_mem_jensen hν)
  exact (pair_mem_of_isTransitive htr (pair_mem_of_isTransitive htr h1).2).2

end ZFSet
