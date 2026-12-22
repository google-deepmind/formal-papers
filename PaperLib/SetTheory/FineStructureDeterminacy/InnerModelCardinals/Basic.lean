module

public import PaperLib.SetTheory.InnerModel.Basic

import PaperLib.SetTheory.InnerModel.LevyReflection

/-!
# First-Order Class Definability, Set-Theoretic Maps, and Inner-Model Cardinals

Foundations (under standard Lean axioms) for first-order $\mathcal{L}_{\in}$-definability over
classes, set-theoretic maps and ordinal order-isomorphisms, inner models of $\mathrm{ZFC}$, and
relativized inner-model cardinals over `ZFSet.{u}`, `ZFClass.{u}`, `Ordinal.{u}`, and
`Cardinal.{u}`:
1. **First-order class definability (`ZFClass.IsClassDefinable`)**:
   parameterized first-order $\mathcal{L}_{\in}$-definability over a class `M : ZFClass.{u}`,
   Boolean/quantifier/relabeling closure combinators, Comprehension and Replacement bridges
   (`sep_mem`, `replacement`), and definability of basic set-theoretic relations (inclusion,
   unordered and Kuratowski pairs, insertion, functions, ordinals, injections, and ordinal
   order-isomorphisms).
2. **Set-theoretic maps and order-isomorphisms (`ZFSet` namespace)**:
   `ZFSet.IsZFInjection`, `ZFSet.IsZFBijection`, `ZFSet.IsZFOrdRelIso`, cardinality transport
   (`ZFSet.card_le_of_isZFInjection`, `ZFSet.card_eq_of_isZFBijection`), uniqueness of ordinal
   order-isomorphisms (`ZFSet.IsZFOrdRelIso.unique`), and composition/inversion graphs
   (`ZFSet.zfComp`, `ZFSet.zfInv`).
3. **Inner models of $\mathrm{ZFC}$ and cardinal arithmetic (`ZFClass` namespace)**:
   `ZFClass.SatisfiesChoice`, `ZFClass.IsZFCModel`, `ZFClass.IsInnerModelZFC`,
   `ZFClass.isInnerModelZFC_iff_isZFCModel_and_forall_ord`, `ZFClass.IsInnerModelCardinal`,
   `ZFClass.IsInnerModelRegularCardinal`, `ZFClass.innerModelOrdSucc`,
   `ZFClass.innerModelCardSucc`, and closure of `zfComp` and `zfInv` inside inner models of
   $\mathrm{ZFC}$.

## Main declarations
* `ZFClass.IsClassDefinable`, `ZFClass.isClassDefinable_def`,
  `ZFClass.IsClassDefinable.sep_mem`, `ZFClass.IsClassDefinable.replacement`,
  `ZFClass.isClassDefinable_sub`, `ZFClass.isClassDefinable_isUpair`,
  `ZFClass.isClassDefinable_isPair`, `ZFClass.isClassDefinable_pairMem`,
  `ZFClass.isClassDefinable_pairMem_const`, `ZFClass.isClassDefinable_isInsert`,
  `ZFClass.isClassDefinable_isFunc`, `ZFClass.isClassDefinable_isOrd`,
  `ZFClass.isClassDefinable_isZFInjection`, `ZFClass.isClassDefinable_isZFOrdRelIso`.
* `ZFSet.pair_left_mem`, `ZFSet.pair_right_mem`, `ZFSet.IsZFInjection`, `ZFSet.IsZFBijection`,
  `ZFSet.IsZFOrdRelIso`, `ZFSet.card_le_of_isZFInjection`, `ZFSet.card_eq_of_isZFBijection`,
  `ZFSet.IsZFOrdRelIso.isZFBijection`, `ZFSet.IsZFOrdRelIso.unique`,
  `ZFSet.zfComp`, `ZFSet.zfComp_isZFInjection`, `ZFSet.zfComp_isZFBijection`,
  `ZFSet.zfInv`, `ZFSet.zfInv_isZFBijection`.
* `ZFClass.SatisfiesChoice`, `ZFClass.IsZFCModel`, `ZFClass.IsInnerModelZFC`,
  `ZFClass.isInnerModelZFC_iff_isZFCModel_and_forall_ord`,
  `ZFClass.IsInnerModelCardinal`, `ZFClass.isInnerModelCardinal_ord`,
  `ZFClass.IsInnerModelRegularCardinal`, `ZFClass.innerModelOrdSucc`,
  `ZFClass.innerModelCardSucc`, `ZFClass.IsInnerModelZFC.zfComp_mem`,
  `ZFClass.IsInnerModelZFC.zfInv_mem`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### 1. First-Order Class Definability -/

namespace ZFSet

/-- If a Kuratowski ordered pair `pair a b` belongs to a transitive class `M`, then its first
coordinate `a` belongs to `M`. -/
theorem pair_left_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (mem_insert _ _)) (mem_singleton.mpr rfl)

/-- If a Kuratowski ordered pair `pair a b` belongs to a transitive class `M`, then its second
coordinate `b` belongs to `M`. -/
theorem pair_right_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {a b : ZFSet.{u}}
    (h : pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (mem_insert_of_mem _ (mem_singleton.mpr rfl)))
    (mem_insert_of_mem _ (mem_singleton.mpr rfl))

end ZFSet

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
  rcases t with _ | i; · rfl
  · exact Fin.cases rfl (fun _ ↦ rfl) i

/-- `IsClassDefinable M n P` asserts that the `n`-ary relation `P` on `M : ZFClass.{u}` is
definable by a first-order $\mathcal{L}_{\in}$-formula with parameters from `M`. -/
def IsClassDefinable (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs)

/-- Definitional unfolding of `ZFClass.IsClassDefinable`. -/
theorem isClassDefinable_def (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) :
    M.IsClassDefinable n P =
      (∃ φ : Language.set.Formula (M ⊕ Fin n), ∀ xs, P xs ↔ φ.Realize (Sum.elim id xs)) := rfl

section IsClassDefinableOps

variable {M : ZFClass.{u}} {n : ℕ} {P Q : (Fin n → M) → Prop}

/-- Class definability is invariant under pointwise equivalence of predicates. -/
theorem IsClassDefinable.congr (h : ∀ xs, P xs ↔ Q xs) (hQ : M.IsClassDefinable n Q) :
    M.IsClassDefinable n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun xs ↦ (h xs).trans (hφ xs)⟩

/-- Class definability is closed under variable reindexing `f : Fin m → Fin n`. -/
theorem IsClassDefinable.relabel {m : ℕ} (f : Fin m → Fin n) {R : (Fin m → M) → Prop}
    (hR : M.IsClassDefinable m R) : M.IsClassDefinable n (fun xs ↦ R (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.relabel (Sum.map id f), fun xs ↦ (hφ (xs ∘ f)).trans <| by
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun t ↦ by rcases t with _ | _ <;> rfl))⟩

/-- Equality between two free variables is class-definable. -/
theorem IsClassDefinable.of_eq (i j : Fin n) : M.IsClassDefinable n (fun xs ↦ xs i = xs j) :=
  ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inr j)), fun _ ↦ by simp⟩

/-- Set membership between two free variables is class-definable. -/
theorem IsClassDefinable.of_mem (i j : Fin n) :
    M.IsClassDefinable n (fun xs ↦ (xs i).val ∈ (xs j).val) :=
  ⟨(fvar (Sum.inr i)).bdMem (fvar (Sum.inr j)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

/-- Equality between a free variable and a class parameter `c : M` is class-definable. -/
theorem IsClassDefinable.of_const_eq (i : Fin n) (c : M) :
    M.IsClassDefinable n (fun xs ↦ xs i = c) :=
  ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inl c)), fun _ ↦ by simp⟩

/-- Membership of a free variable in a class parameter `c : M` is class-definable. -/
theorem IsClassDefinable.of_mem_const (i : Fin n) (c : M) :
    M.IsClassDefinable n (fun xs ↦ (xs i).val ∈ c.val) :=
  ⟨(fvar (Sum.inr i)).bdMem (fvar (Sum.inl c)),
    fun _ ↦ by simp [Formula.Realize, Term.realize_bdMem]⟩

/-- Class definability is closed under negation. -/
theorem IsClassDefinable.not (h : M.IsClassDefinable n P) :
    M.IsClassDefinable n (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ⟩ := h; ⟨φ.not, fun xs ↦ by simp [hφ xs]⟩

/-- Class definability is closed under conjunction. -/
theorem IsClassDefinable.and (hP : M.IsClassDefinable n P) (hQ : M.IsClassDefinable n Q) :
    M.IsClassDefinable n (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

/-- Class definability is closed under disjunction. -/
theorem IsClassDefinable.or (hP : M.IsClassDefinable n P) (hQ : M.IsClassDefinable n Q) :
    M.IsClassDefinable n (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

/-- Class definability is closed under implication. -/
theorem IsClassDefinable.imp (hP : M.IsClassDefinable n P) (hQ : M.IsClassDefinable n Q) :
    M.IsClassDefinable n (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

/-- Class definability is closed under bi-implication. -/
theorem IsClassDefinable.iff (hP : M.IsClassDefinable n P) (hQ : M.IsClassDefinable n Q) :
    M.IsClassDefinable n (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

/-- Class definability is closed under existential quantification over `M`. -/
theorem IsClassDefinable.ex {R : (Fin (n + 1) → M) → Prop} (hR : M.IsClassDefinable (n + 1) R) :
    M.IsClassDefinable n (fun xs ↦ ∃ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHead φ).ex, fun xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ (hφ _).trans <| by
      rw [← realize_bindHead]; exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

/-- Class definability is closed under universal quantification over `M`. -/
theorem IsClassDefinable.all {R : (Fin (n + 1) → M) → Prop} (hR : M.IsClassDefinable (n + 1) R) :
    M.IsClassDefinable n (fun xs ↦ ∀ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨(bindHead φ).all, fun xs ↦ by
    rw [Formula.Realize, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (hφ _).trans <| by
      rw [← realize_bindHead]; exact iff_of_eq (congrArg _ (funext (Fin.forall_fin_one.mpr rfl)))⟩

/-- Fixing the head argument of a class-definable relation to a parameter `c : M` preserves
class definability. -/
theorem IsClassDefinable.fix {R : (Fin (n + 1) → M) → Prop} (hR : M.IsClassDefinable (n + 1) R)
    (c : M) : M.IsClassDefinable n (fun xs ↦ R (Matrix.vecCons c xs)) :=
  IsClassDefinable.congr (fun _ ↦ ⟨fun h ↦ ⟨c, rfl, h⟩, fun ⟨_, he, h⟩ ↦ he ▸ h⟩)
    (IsClassDefinable.ex ((IsClassDefinable.of_const_eq 0 c).and hR))

end IsClassDefinableOps

/-- Separation of a class-definable unary predicate inside a transitive class satisfying
Comprehension remains in `M`. -/
theorem IsClassDefinable.sep_mem {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hcomp : M.SatisfiesComprehension) {a : ZFSet.{u}} (ha : a ∈ M)
    {P : ZFSet.{u} → Prop} (hP : M.IsClassDefinable 1 (fun xs ↦ P (xs 0).val)) : a.sep P ∈ M := by
  obtain ⟨φ, hφ⟩ := hP
  have hEq : a.sep P = a.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) := by
    ext z; simp only [ZFSet.mem_sep]
    exact and_congr_right fun hza ↦ let hz := hM.mem_of_mem ha hza
      ⟨fun h ↦ ⟨hz, (hφ ![⟨z, hz⟩]).mp h⟩, fun ⟨_, h⟩ ↦ (hφ ![⟨z, hz⟩]).mpr h⟩
  exact hEq ▸ hcomp a ha φ

/-- Replacement image of a functional class-definable binary relation inside a class satisfying
Replacement belongs to `M`. -/
theorem IsClassDefinable.replacement {M : ZFClass.{u}} (hrep : M.SatisfiesReplacement)
    {a : ZFSet.{u}} (ha : a ∈ M) {P : M → M → Prop}
    (hP : M.IsClassDefinable 2 (fun xs ↦ P (xs 0) (xs 1)))
    (huniq : ∀ x : M, x.val ∈ a → ∃! y : M, P x y) :
    ∃ b ∈ M, ∀ z : ZFSet.{u}, z ∈ b ↔ ∃ hz : z ∈ M, ∃ x : M, x.val ∈ a ∧ P x ⟨z, hz⟩ := by
  obtain ⟨φ, hφ⟩ := hP
  have h1 : ∀ x y : M, P x y ↔ φ.Realize (Sum.elim id ![x, y]) := fun x y ↦ hφ ![x, y]
  obtain ⟨b, hbM, hb⟩ := hrep a ha φ (fun x hx ↦ by simpa only [← h1] using huniq x hx)
  exact ⟨b, hbM, fun z ↦ (hb z).trans (exists_congr fun hz ↦ exists_congr fun x ↦
    and_congr_right fun _ ↦ (h1 x ⟨z, hz⟩).symm)⟩

/-- Subset inclusion `x ⊆ y` is class-definable over any transitive class `M`. -/
theorem isClassDefinable_sub {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 2 (fun xs ↦ (xs 0).val ⊆ (xs 1).val) :=
  IsClassDefinable.congr
    (fun xs ↦ ⟨fun h _ ha ↦ h ha, fun h z hz ↦ h ⟨z, hM.mem_of_mem (xs 0).property hz⟩ hz⟩)
    (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp (IsClassDefinable.of_mem 0 2)))

/-- The unordered-pair graph `z = {x, y}` is class-definable over any transitive class `M`. -/
theorem isClassDefinable_isUpair {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ (xs 2).val = {(xs 0).val, (xs 1).val}) :=
  IsClassDefinable.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], by simp [h]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ha
        exact ha.imp Subtype.ext Subtype.ext⟩,
      fun ⟨⟨h0, h1⟩, ha⟩ ↦ ZFSet.ext fun z ↦ by
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
        exact ⟨fun hz ↦ (ha ⟨z, hM.mem_of_mem (xs 2).property hz⟩ hz).imp (congrArg Subtype.val)
            (congrArg Subtype.val), fun h ↦ h.elim (· ▸ h0) (· ▸ h1)⟩⟩)
    (((IsClassDefinable.of_mem 0 2).and (IsClassDefinable.of_mem 1 2)).and
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 3).imp
        ((IsClassDefinable.of_eq 0 1).or (IsClassDefinable.of_eq 0 2)))))

/-- The Kuratowski ordered-pair graph `z = pair x y` is class-definable over any transitive
class `M`. -/
theorem isClassDefinable_isPair {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ (xs 2).val = ZFSet.pair (xs 0).val (xs 1).val) :=
  IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨{(xs 0).val}, hM.mem_of_mem (xs 2).property (h ▸ ZFSet.mem_insert _ _)⟩,
      ⟨{(xs 0).val, (xs 1).val}, hM.mem_of_mem (xs 2).property
        (h ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩, ⟨by ext; simp, rfl⟩, h⟩,
      fun ⟨_, _, ⟨hs, hq⟩, hp⟩ ↦ by rw [hp, hs, hq, ZFSet.pair]; congr 1; ext; simp⟩)
    (IsClassDefinable.ex (IsClassDefinable.ex
      ((((isClassDefinable_isUpair hM).relabel ![2, 2, 1]).and
        ((isClassDefinable_isUpair hM).relabel ![2, 3, 0])).and
        ((isClassDefinable_isUpair hM).relabel ![1, 0, 4]))))

/-- Ordered-pair membership `pair x y ∈ z` is class-definable over any transitive class `M`. -/
theorem isClassDefinable_pairMem {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ ZFSet.pair (xs 0).val (xs 1).val ∈ (xs 2).val) :=
  IsClassDefinable.congr
    (fun xs ↦ ⟨fun h ↦ ⟨⟨_, hM.mem_of_mem (xs 2).property h⟩, h, rfl⟩, fun ⟨_, hp, e⟩ ↦ e ▸ hp⟩)
    (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 3).and
      ((isClassDefinable_isPair hM).relabel ![1, 2, 0])))

/-- Ordered-pair membership `pair (xs i) (xs j) ∈ c` for a fixed parameter `c : M` is
class-definable over any transitive class `M`. -/
theorem isClassDefinable_pairMem_const {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (c : M) (i j : Fin n) :
    M.IsClassDefinable n (fun xs ↦ ZFSet.pair (xs i).val (xs j).val ∈ c.val) :=
  (((isClassDefinable_pairMem hM).relabel ![1, 2, 0]).fix c).relabel ![i, j]

/-- The insertion graph `z = insert x y` is class-definable over any transitive class `M`. -/
theorem isClassDefinable_isInsert {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ (xs 2).val = insert (xs 0).val (xs 1).val) :=
  IsClassDefinable.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], fun a ha ↦ by simp [h, ha]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff] at ha; exact ha.imp Subtype.ext id⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ ↦ ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_insert_iff]
        exact ⟨fun hz ↦ (h2 ⟨z, hM.mem_of_mem (xs 2).property hz⟩ hz).imp (congrArg Subtype.val) id,
          fun h ↦ h.elim (· ▸ h0) fun hz ↦ h1 ⟨z, hM.mem_of_mem (xs 1).property hz⟩ hz⟩⟩)
    (((IsClassDefinable.of_mem 0 2).and
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).imp (IsClassDefinable.of_mem 0 3)))).and
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 3).imp
        ((IsClassDefinable.of_eq 0 1).or (IsClassDefinable.of_mem 0 2)))))

/-- The set-theoretic function predicate `ZFSet.IsFunc x y f` is class-definable over any
transitive class `M`. -/
theorem isClassDefinable_isFunc {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ ZFSet.IsFunc (xs 0).val (xs 1).val (xs 2).val) :=
  IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨hsub, hfun⟩ ↦ ⟨fun p hp ↦ let ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (hsub hp)
        ⟨⟨a, hM.mem_of_mem (xs 0).property ha⟩, ha, ⟨b, hM.mem_of_mem (xs 1).property hb⟩, hb, hEq⟩,
      fun a ha ↦ let ⟨b, hpb, hu⟩ := hfun a.val ha
        let hb := (ZFSet.pair_mem_prod.mp (hsub hpb)).2
        ⟨⟨b, hM.mem_of_mem (xs 1).property hb⟩, hb, hpb, fun c _ hpc ↦ Subtype.ext (hu c.val hpc)⟩⟩,
      fun ⟨hsub, hfun⟩ ↦ ⟨fun p hp ↦
        let ⟨a, ha, b, hb, hEq⟩ := hsub ⟨p, hM.mem_of_mem (xs 2).property hp⟩ hp
        (show p = _ from hEq) ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩,
      fun a ha ↦ let ⟨b, _, hpb, hu⟩ := hfun ⟨a, hM.mem_of_mem (xs 0).property ha⟩ ha
        ⟨b.val, hpb, fun c hpc ↦
          let ⟨_, _, c', hc', hEq⟩ := hsub ⟨_, hM.mem_of_mem (xs 2).property hpc⟩ hpc
          (ZFSet.pair_injective hEq).2.trans
            (congrArg Subtype.val (hu c' hc' ((ZFSet.pair_injective hEq).2 ▸ hpc)))⟩⟩⟩)
    ((IsClassDefinable.all ((IsClassDefinable.of_mem 0 3).imp
      (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 2).and
      (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 4).and
        ((isClassDefinable_isPair hM).relabel ![1, 0, 2]))))))).and
    (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
      (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 3).and
      (((isClassDefinable_pairMem hM).relabel ![1, 0, 4]).and
        (IsClassDefinable.all ((IsClassDefinable.of_mem 0 4).imp
        (((isClassDefinable_pairMem hM).relabel ![2, 0, 5]).imp
          (IsClassDefinable.of_eq 0 1))))))))))

/-- The von Neumann ordinal predicate `ZFSet.IsOrdinal` is class-definable over any transitive
class `M`. -/
theorem isClassDefinable_isOrd {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 1 (fun xs ↦ (xs 0).val.IsOrdinal) :=
  IsClassDefinable.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    exact ⟨fun ⟨htr, hm⟩ ↦ ⟨fun _ hu _ hv ↦ htr.mem_trans hv hu,
        fun u hu _ hv _ hw ↦ (hm u.val hu).mem_trans hw hv⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun {y} hy {z} hz ↦ h1 ⟨y, hM.mem_of_mem (xs 0).property hy⟩ hy
          ⟨z, hM.mem_of_mem (hM.mem_of_mem (xs 0).property hy) hz⟩ hz,
        fun u hu {y} hy {z} hz ↦
          let huM := hM.mem_of_mem (xs 0).property hu; let hyM := hM.mem_of_mem huM hy
          h2 ⟨u, huM⟩ hu ⟨y, hyM⟩ hy ⟨z, hM.mem_of_mem hyM hz⟩ hz⟩⟩)
    ((IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
        (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
          (IsClassDefinable.of_mem 0 2))))).and
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
        (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
        (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
          (IsClassDefinable.of_mem 0 2))))))))

end ZFClass

/-! ### 2. Set-Theoretic Maps and Order-Isomorphisms -/

namespace ZFSet

/-- `IsZFInjection x y f` asserts that `f` is the Kuratowski-pair graph of an injection `x → y`. -/
def IsZFInjection (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂

theorem isZFInjection_def (x y f : ZFSet.{u}) : IsZFInjection x y f =
    (IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) := rfl

@[simp, grind =] theorem isZFInjection_iff {x y f : ZFSet.{u}} : IsZFInjection x y f ↔
    IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂ := Iff.rfl

/-- The empty graph `∅` is an injection from `∅` into any set `y`. -/
theorem isZFInjection_empty (y : ZFSet.{u}) : IsZFInjection (∅ : ZFSet.{u}) y ∅ :=
  ⟨⟨empty_subset _, fun _ hz ↦ (notMem_empty _ hz).elim⟩, fun _ hz ↦ (notMem_empty _ hz).elim⟩

/-- No set `f` is an injection from `{∅}` into `∅`. -/
theorem not_isZFInjection_singleton_empty (f : ZFSet.{u}) :
    ¬ IsZFInjection ({∅} : ZFSet.{u}) ∅ f := fun ⟨hf, _⟩ ↦
  let ⟨b, hp, _⟩ := hf.2 ∅ (mem_singleton.mpr rfl)
  notMem_empty b (pair_mem_prod.mp (hf.1 hp)).2

/-- Every set-theoretic injection `IsZFInjection x y f` witnesses `x.card ≤ y.card`. -/
theorem card_le_of_isZFInjection {x y f : ZFSet.{u}} (hf : IsZFInjection x y f) :
    x.card ≤ y.card := by
  classical
  have hex : ∀ a : x, ∃ b : y, pair a.val b.val ∈ f := fun a ↦
    let ⟨b, hp, _⟩ := hf.1.2 a.val a.property; ⟨⟨b, (pair_mem_prod.mp (hf.1.1 hp)).2⟩, hp⟩
  let g : x → y := fun a ↦ Classical.choose (hex a)
  have hg : Function.Injective g :=
      fun a₁ a₂ h ↦ Subtype.ext <| hf.2 a₁.val a₁.property a₂.val a₂.property (g a₁).val
    (Classical.choose_spec (hex a₁)) (h ▸ Classical.choose_spec (hex a₂))
  rw [← Cardinal.lift_le.{u + 1}, ← cardinalMk_coe_sort, ← cardinalMk_coe_sort]
  exact Cardinal.mk_le_of_injective hg

/-- `IsZFBijection x y f` asserts that `f` is the Kuratowski-pair graph of a bijection `x ↔ y`. -/
def IsZFBijection (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
  ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f

theorem isZFBijection_def (x y f : ZFSet.{u}) : IsZFBijection x y f =
    (IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
      ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f) := rfl

@[simp, grind =] theorem isZFBijection_iff {x y f : ZFSet.{u}} : IsZFBijection x y f ↔
    IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
    ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := Iff.rfl

theorem IsZFBijection.isZFInjection {x y f : ZFSet.{u}} (hf : IsZFBijection x y f) :
    IsZFInjection x y f := ⟨hf.1, hf.2.1⟩

/-- The empty graph `∅` is a bijection from `∅` onto `∅`. -/
theorem isZFBijection_empty : IsZFBijection (∅ : ZFSet.{u}) ∅ ∅ :=
  ⟨(isZFInjection_empty ∅).1, (isZFInjection_empty ∅).2, fun _ hz ↦ (notMem_empty _ hz).elim⟩

/-- No set `f` is a bijection from `∅` onto `{∅}`. -/
theorem not_isZFBijection_empty_singleton (f : ZFSet.{u}) :
    ¬ IsZFBijection (∅ : ZFSet.{u}) {∅} f := fun ⟨_, _, hsurj⟩ ↦
  let ⟨a, ha, _⟩ := hsurj ∅ (mem_singleton.mpr rfl); notMem_empty a ha

/-- Every set-theoretic bijection `IsZFBijection x y f` witnesses `x.card = y.card`. -/
theorem card_eq_of_isZFBijection {x y f : ZFSet.{u}} (hf : IsZFBijection x y f) :
    x.card = y.card := by
  classical
  have hex : ∀ a : x, ∃ b : y, pair a.val b.val ∈ f := fun a ↦
    let ⟨b, hp, _⟩ := hf.1.2 a.val a.property; ⟨⟨b, (pair_mem_prod.mp (hf.1.1 hp)).2⟩, hp⟩
  let g : x → y := fun a ↦ Classical.choose (hex a)
  have hbij : Function.Bijective g :=
    ⟨fun a₁ a₂ h ↦ Subtype.ext <| hf.2.1 a₁.val a₁.property a₂.val a₂.property (g a₁).val
        (Classical.choose_spec (hex a₁)) (h ▸ Classical.choose_spec (hex a₂)),
     fun b ↦ let ⟨a, ha, hp⟩ := hf.2.2 b.val b.property
        ⟨⟨a, ha⟩, Subtype.ext ((hf.1.2 a ha).unique (Classical.choose_spec (hex ⟨a, ha⟩)) hp)⟩⟩
  have hmk := Cardinal.mk_congr (Equiv.ofBijective g hbij)
  rw [cardinalMk_coe_sort, cardinalMk_coe_sort] at hmk; exact Cardinal.lift_inj.mp hmk

/-- `IsZFOrdRelIso f ξ B R` asserts that `f` is an order-isomorphism from the von Neumann ordinal
`ξ` onto `(B, R)`. -/
def IsZFOrdRelIso (f ξ B R : ZFSet.{u}) : Prop :=
  ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
  ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
    pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R)

theorem isZFOrdRelIso_def (f ξ B R : ZFSet.{u}) : IsZFOrdRelIso f ξ B R =
    (ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
      ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
        pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R)) := rfl

@[simp, grind =] theorem isZFOrdRelIso_iff {f ξ B R : ZFSet.{u}} : IsZFOrdRelIso f ξ B R ↔
    ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
    ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
      pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R) := Iff.rfl

/-- Every set-theoretic ordinal order-isomorphism is a set-theoretic bijection. -/
theorem IsZFOrdRelIso.isZFBijection {f ξ B R : ZFSet.{u}} (hf : IsZFOrdRelIso f ξ B R) :
    IsZFBijection ξ B f := by
  refine ⟨hf.2.1, fun u₁ hu₁ u₂ hu₂ v hp₁ hp₂ ↦ ?_, hf.2.2.1⟩
  have hv := (pair_mem_prod.mp (hf.2.1.1 hp₁)).2
  have hnot : ∀ {a b}, a ∈ ξ → b ∈ ξ → pair a v ∈ f → pair b v ∈ f → a.rank < b.rank → False :=
    fun ha hb hpa hpb hlt ↦ by
      rw [← Ordinal.toZFSet_mem_toZFSet_iff, (hf.1.mem ha).toZFSet_rank_eq,
        (hf.1.mem hb).toZFSet_rank_eq] at hlt
      exact mem_irrefl _ ((hf.2.2.2 _ ha _ ha _ hv _ hv hpa hpa).mpr
        ((hf.2.2.2 _ ha _ hb _ hv _ hv hpa hpb).mp hlt))
  rcases lt_trichotomy u₁.rank u₂.rank with hlt | hEq | hgt
  · exact (hnot hu₁ hu₂ hp₁ hp₂ hlt).elim
  · rw [← (hf.1.mem hu₁).toZFSet_rank_eq, ← (hf.1.mem hu₂).toZFSet_rank_eq, hEq]
  · exact (hnot hu₂ hu₁ hp₂ hp₁ hgt).elim

/-- Uniqueness of both the ordinal `ξ` and the isomorphism graph `f` for `(B, R)`. -/
theorem IsZFOrdRelIso.unique {f₁ f₂ ξ₁ ξ₂ B R : ZFSet.{u}}
    (h₁ : IsZFOrdRelIso f₁ ξ₁ B R) (h₂ : IsZFOrdRelIso f₂ ξ₂ B R) : ξ₁ = ξ₂ ∧ f₁ = f₂ := by
  have key : ∀ α : Ordinal.{u}, ∀ u₁ ∈ ξ₁, u₁.rank = α → ∀ u₂ ∈ ξ₂, ∀ v ∈ B,
      pair u₁ v ∈ f₁ → pair u₂ v ∈ f₂ → u₁ = u₂ := by
    intro α; induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro a₁ ha₁ hr₁ a₂ ha₂ b hb ha₁b ha₂b
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have hw₁ := h₁.1.isTransitive.mem_trans hw ha₁
        obtain ⟨c, hwc, _⟩ := h₁.2.1.2 w hw₁; have hcB := (pair_mem_prod.mp (h₁.2.1.1 hwc)).2
        obtain ⟨w', hw'₂, hw'c⟩ := h₂.2.2.1 c hcB
        exact (ih w.rank (hr₁ ▸ rank_lt_of_mem hw) w hw₁ rfl w' hw'₂ c hcB hwc hw'c) ▸
          (h₂.2.2.2 _ hw'₂ _ ha₂ _ hcB _ hb hw'c ha₂b).mpr
            ((h₁.2.2.2 _ hw₁ _ ha₁ _ hcB _ hb hwc ha₁b).mp hw)
      · have hw₂ := h₂.1.isTransitive.mem_trans hw ha₂
        obtain ⟨c, hwc, _⟩ := h₂.2.1.2 w hw₂; have hcB := (pair_mem_prod.mp (h₂.2.1.1 hwc)).2
        obtain ⟨w', hw'₁, hw'c⟩ := h₁.2.2.1 c hcB
        have hw'a₁ := (h₁.2.2.2 _ hw'₁ _ ha₁ _ hcB _ hb hw'c ha₁b).mpr
          ((h₂.2.2.2 _ hw₂ _ ha₂ _ hcB _ hb hwc ha₂b).mp hw)
        exact (ih w'.rank (hr₁ ▸ rank_lt_of_mem hw'a₁) w' hw'₁ rfl w hw₂ c hcB hw'c hwc).symm ▸
          hw'a₁
  have hsub : ∀ {g₁ g₂ η₁ η₂}, IsZFOrdRelIso g₁ η₁ B R → IsZFOrdRelIso g₂ η₂ B R →
      (∀ u₁ ∈ η₁, ∀ u₂ ∈ η₂, ∀ v ∈ B, pair u₁ v ∈ g₁ → pair u₂ v ∈ g₂ → u₁ = u₂) →
      η₁ ⊆ η₂ ∧ g₁ ⊆ g₂ := fun hg₁ hg₂ hk ↦
    ⟨fun u hu₁ ↦ let ⟨v, hp₁, _⟩ := hg₁.2.1.2 u hu₁
        let ⟨u₂, hu₂, hp₂⟩ := hg₂.2.2.1 v (pair_mem_prod.mp (hg₁.2.1.1 hp₁)).2
        hk u hu₁ u₂ hu₂ v (pair_mem_prod.mp (hg₁.2.1.1 hp₁)).2 hp₁ hp₂ ▸ hu₂,
     fun p hp₁ ↦ let ⟨u, hu₁, v, hv, hpeq⟩ := mem_prod.mp (hg₁.2.1.1 hp₁)
        let ⟨u₂, hu₂, hp₂⟩ := hg₂.2.2.1 v hv
        hpeq ▸ hk u hu₁ u₂ hu₂ v hv (hpeq ▸ hp₁) hp₂ ▸ hp₂⟩
  have h12 := hsub h₁ h₂ fun u₁ hu₁ ↦ key _ u₁ hu₁ rfl
  have h21 := hsub h₂ h₁ fun u₂ hu₂ u₁ hu₁ v hv hp₂ hp₁ ↦
    (key _ u₁ hu₁ rfl u₂ hu₂ v hv hp₁ hp₂).symm
  exact ⟨subset_antisymm h12.1 h21.1, subset_antisymm h12.2 h21.2⟩

/-- Composition graph of two Kuratowski-pair relations `f` and `g` restricted to `A × C`. -/
def zfComp (A C f g : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod C).sep (fun p ↦ ∃ a b c, p = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g)

/-- Definitional unfolding of `ZFSet.zfComp`. -/
theorem zfComp_def (A C f g : ZFSet.{u}) : zfComp A C f g =
    (A.prod C).sep (fun p ↦ ∃ a b c, p = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g) := rfl

/-- The composition `zfComp A C f g` of two set-theoretic injections is an injection. -/
theorem zfComp_isZFInjection {A B C f g : ZFSet.{u}}
    (hf : IsZFInjection A B f) (hg : IsZFInjection B C g) :
    IsZFInjection A C (zfComp A C f g) := by
  refine ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ c h1 h2 ↦ ?_⟩
  · obtain ⟨b, hab, _⟩ := hf.1.2 a ha; have hbB := (pair_mem_prod.mp (hf.1.1 hab)).2
    obtain ⟨c, hbc, _⟩ := hg.1.2 b hbB; have hcC := (pair_mem_prod.mp (hg.1.1 hbc)).2
    exact ⟨c, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha, hcC⟩, a, b, c, rfl, hab, hbc⟩,
      fun c' hc' ↦ let ⟨_, _, _, _, hp, h1, h2⟩ := mem_sep.mp hc'
        let ⟨haEq, hcEq⟩ := pair_injective hp
        hcEq ▸ (hg.1.2 b hbB).unique ((hf.1.2 a ha).unique (haEq ▸ h1) hab ▸ h2) hbc⟩
  · obtain ⟨_, _, b₁, _, hp1, f1, g1⟩ := mem_sep.mp h1
    obtain ⟨_, _, b₂, _, hp2, f2, g2⟩ := mem_sep.mp h2
    obtain ⟨e1, ec1⟩ := pair_injective hp1; obtain ⟨e2, ec2⟩ := pair_injective hp2
    exact hf.2 a₁ ha₁ a₂ ha₂ b₁ (e1 ▸ f1) ((hg.2 b₁ (pair_mem_prod.mp (hf.1.1 f1)).2 b₂
      (pair_mem_prod.mp (hf.1.1 f2)).2 c (ec1 ▸ g1) (ec2 ▸ g2)) ▸ e2 ▸ f2)

/-- The composition `zfComp A C f g` of two set-theoretic bijections is a bijection. -/
theorem zfComp_isZFBijection {A B C f g : ZFSet.{u}}
    (hf : IsZFBijection A B f) (hg : IsZFBijection B C g) :
    IsZFBijection A C (zfComp A C f g) :=
  let hi := zfComp_isZFInjection hf.isZFInjection hg.isZFInjection
  ⟨hi.1, hi.2, fun c hc ↦ let ⟨b, hb, hbc⟩ := hg.2.2 c hc; let ⟨a, ha, hab⟩ := hf.2.2 b hb
    ⟨a, ha, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha, hc⟩, a, b, c, rfl, hab, hbc⟩⟩⟩

/-- Converse graph of a Kuratowski-pair relation `f` restricted to `B × A`. -/
def zfInv (B A f : ZFSet.{u}) : ZFSet.{u} :=
  (B.prod A).sep (fun p ↦ ∃ b a, p = pair b a ∧ pair a b ∈ f)

/-- Definitional unfolding of `ZFSet.zfInv`. -/
theorem zfInv_def (B A f : ZFSet.{u}) : zfInv B A f =
    (B.prod A).sep (fun p ↦ ∃ b a, p = pair b a ∧ pair a b ∈ f) := rfl

/-- The converse graph `zfInv B A f` of a set-theoretic bijection `A ↔ B` is a bijection `B ↔ A`. -/
theorem zfInv_isZFBijection {A B f : ZFSet.{u}} (hf : IsZFBijection A B f) :
    IsZFBijection B A (zfInv B A f) := by
  refine ⟨⟨fun p hp ↦ (mem_sep.mp hp).1, fun b hb ↦
    let ⟨a, ha, hab⟩ := hf.2.2 b hb
    ⟨a, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hb, ha⟩, b, a, rfl, hab⟩, fun a' ha' ↦
      let ⟨_, _, a'', hp, h1⟩ := mem_sep.mp ha'
      let ⟨hbEq, haEq⟩ := pair_injective hp
      haEq ▸ hf.2.1 a'' (pair_mem_prod.mp (hf.1.1 h1)).1 a ha b (hbEq ▸ h1) hab⟩⟩,
    fun _ _ _ _ _ h1 h2 ↦ ?_, fun a ha ↦ let ⟨b, hab, _⟩ := hf.1.2 a ha
      let hbB := (pair_mem_prod.mp (hf.1.1 hab)).2
      ⟨b, hbB, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hbB, ha⟩, b, a, rfl, hab⟩⟩⟩
  obtain ⟨_, _, a₁, hp1, h1'⟩ := mem_sep.mp h1
  obtain ⟨_, _, _, hp2, h2'⟩ := mem_sep.mp h2
  obtain ⟨eb1, ea1⟩ := pair_injective hp1; obtain ⟨eb2, ea2⟩ := pair_injective hp2
  exact eb1 ▸ eb2 ▸ (hf.1.2 a₁ (pair_mem_prod.mp (hf.1.1 h1')).1).unique h1'
    (ea1.symm.trans ea2 ▸ h2')

end ZFSet

namespace ZFClass

/-- The set-theoretic injection predicate `ZFSet.IsZFInjection` is class-definable over any
transitive class `M`. -/
theorem isClassDefinable_isZFInjection {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ ZFSet.IsZFInjection (xs 0).val (xs 1).val (xs 2).val) :=
  IsClassDefinable.congr (fun xs ↦ by
    simp only [ZFSet.isZFInjection_iff]
    exact and_congr_right fun _ ↦
      ⟨fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ Subtype.ext (h a₁.val ha₁ a₂.val ha₂ b.val hb₁ hb₂),
       fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ congrArg Subtype.val
        (h ⟨a₁, hM.mem_of_mem (xs 0).property ha₁⟩ ha₁ ⟨a₂, hM.mem_of_mem (xs 0).property ha₂⟩ ha₂
          ⟨b, ZFSet.pair_right_mem hM (hM.mem_of_mem (xs 2).property hb₁)⟩ hb₁ hb₂)⟩)
    ((isClassDefinable_isFunc hM).and
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).imp
      (IsClassDefinable.all (((isClassDefinable_pairMem hM).relabel ![2, 0, 5]).imp
        (((isClassDefinable_pairMem hM).relabel ![1, 0, 5]).imp
          (IsClassDefinable.of_eq 2 1)))))))))

/-- The ordinal order-isomorphism predicate `ZFSet.IsZFOrdRelIso` is class-definable over any
transitive class `M`. -/
theorem isClassDefinable_isZFOrdRelIso {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 4 (fun xs ↦ ZFSet.IsZFOrdRelIso (xs 0).val (xs 1).val (xs 2).val
        (xs 3).val) :=
  IsClassDefinable.congr (fun xs ↦ by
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
    ((((isClassDefinable_isOrd hM).relabel ![1]).and
      ((isClassDefinable_isFunc hM).relabel ![1, 2, 0])).and
      ((IsClassDefinable.all ((IsClassDefinable.of_mem 0 3).imp
          (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 3).and
            ((isClassDefinable_pairMem hM).relabel ![0, 1, 2]))))).and
        (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).imp
          (IsClassDefinable.all ((IsClassDefinable.of_mem 0 3).imp
          (IsClassDefinable.all ((IsClassDefinable.of_mem 0 5).imp
          (IsClassDefinable.all ((IsClassDefinable.of_mem 0 6).imp
            (((isClassDefinable_pairMem hM).relabel ![3, 1, 4]).imp
              (((isClassDefinable_pairMem hM).relabel ![2, 0, 4]).imp
                ((IsClassDefinable.of_mem 3 2).iff
                  ((isClassDefinable_pairMem hM).relabel ![1, 0, 7]))))))))))))))

/-! ### 3. Inner Models of $\mathrm{ZFC}$ and Relativized Cardinals -/

section ZFCModelsAndCardinals

/-- A class `M : ZFClass.{u}` satisfies the *Axiom of Choice* (`SatisfiesChoice M`) if every
family `x ∈ M` with `∅ ∉ x` admits a choice function `c ∈ M` on `x`. -/
def SatisfiesChoice (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x →
    ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a

theorem satisfiesChoice_def (M : ZFClass.{u}) : M.SatisfiesChoice =
    (∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x →
      ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a) := rfl

@[grind =] theorem satisfiesChoice_iff {M : ZFClass.{u}} : M.SatisfiesChoice ↔
    ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x →
      ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a :=
  Iff.rfl

/-- A class `M : ZFClass.{u}` is a *transitive $\mathrm{ZFC}$-model class* if it is a transitive
$\mathrm{ZF}$-model class satisfying the Axiom of Choice. -/
def IsZFCModel (M : ZFClass.{u}) : Prop := M.IsZFModel ∧ M.SatisfiesChoice

theorem isZFCModel_def (M : ZFClass.{u}) : M.IsZFCModel = (M.IsZFModel ∧ M.SatisfiesChoice) := rfl

@[grind =] theorem isZFCModel_iff {M : ZFClass.{u}} :
    M.IsZFCModel ↔ M.IsZFModel ∧ M.SatisfiesChoice := Iff.rfl

theorem IsZFCModel.isZFModel {M : ZFClass.{u}} (hM : M.IsZFCModel) : M.IsZFModel := hM.1

theorem IsZFCModel.satisfiesChoice {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.SatisfiesChoice := hM.2

/-- A class `M : ZFClass.{u}` is an *inner model of $\mathrm{ZFC}$* if it is an inner model of
$\mathrm{ZF}$ satisfying the Axiom of Choice. -/
def IsInnerModelZFC (M : ZFClass.{u}) : Prop := M.IsInnerModel ∧ M.SatisfiesChoice

theorem isInnerModelZFC_def (M : ZFClass.{u}) :
    M.IsInnerModelZFC = (M.IsInnerModel ∧ M.SatisfiesChoice) := rfl

@[grind =] theorem isInnerModelZFC_iff {M : ZFClass.{u}} :
    M.IsInnerModelZFC ↔ M.IsInnerModel ∧ M.SatisfiesChoice := Iff.rfl

theorem IsInnerModelZFC.isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModelZFC) :
    M.IsInnerModel := hM.1

theorem IsInnerModelZFC.isZFCModel {M : ZFClass.{u}} (hM : M.IsInnerModelZFC) :
    M.IsZFCModel := ⟨hM.1.isZFModel, hM.2⟩

theorem IsInnerModelZFC.satisfiesChoice {M : ZFClass.{u}} (hM : M.IsInnerModelZFC) :
    M.SatisfiesChoice := hM.2

private lemma rankSlice_add_one_eq {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (α : Ordinal.{u}) : rankSlice M (α + 1) = (rankSlice M α).powerset.sep (· ∈ M) := by
  ext z; simp only [mem_rankSlice_iff, ZFSet.mem_sep, ZFSet.mem_powerset,
    ZFSet.mem_vonNeumann, ← Order.succ_eq_add_one, Order.lt_succ_iff, ← ZFSet.subset_vonNeumann]
  exact ⟨fun ⟨hz, hzM⟩ ↦ ⟨fun w hw ↦ mem_rankSlice_iff.mpr ⟨hz hw, hM.mem_of_mem hzM hw⟩, hzM⟩,
    fun ⟨hz, hzM⟩ ↦ ⟨fun w hw ↦ (mem_rankSlice_iff.mp (hz hw)).1, hzM⟩⟩

private lemma mem_rankSlice_iff_exists_subset {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {β : Ordinal.{u}} {z : ZFSet.{u}} (hzM : z ∈ M) :
    z ∈ rankSlice M β ↔ ∃ γ < β, z ⊆ rankSlice M γ := by
  rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann, and_iff_left hzM]
  refine ⟨fun hlt ↦ ⟨z.rank, hlt, fun u hu ↦ mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hu), hM.mem_of_mem hzM hu⟩⟩,
    fun ⟨γ, hγ, hsub⟩ ↦ (ZFSet.subset_vonNeumann.mp fun u hu ↦
      (mem_rankSlice_iff.mp (hsub hu)).1).trans_lt hγ⟩

private lemma rankSlice_mem_of_isZFModel {M : ZFClass.{u}} (hZF : M.IsZFModel)
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) (α : Ordinal.{u}) : rankSlice M α ∈ M := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let isRSeq : (Fin 2 → M) → Prop := fun xs ↦ (xs 0).val.IsOrdinal ∧
    (∀ p : M, p.val ∈ (xs 1).val → ∃ β v : M, β.val ∈ (xs 0).val ∧ p.val = ZFSet.pair β.val v.val) ∧
    (∀ β : M, β.val ∈ (xs 0).val → ∃ v : M, ZFSet.pair β.val v.val ∈ (xs 1).val ∧
      ∀ w : M, ZFSet.pair β.val w.val ∈ (xs 1).val → w = v) ∧
    (∀ β v : M, β.val ∈ (xs 0).val → ZFSet.pair β.val v.val ∈ (xs 1).val → ∀ z : M, z.val ∈ v.val ↔
      ∃ γ w : M, γ.val ∈ β.val ∧ ZFSet.pair γ.val w.val ∈ (xs 1).val ∧ z.val ⊆ w.val)
  have hdefRSeq : M.IsClassDefinable 2 isRSeq :=
    IsClassDefinable.congr (fun xs ↦ by
      simp only [isRSeq, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    ((isClassDefinable_isOrd htr).relabel ![0]).and <|
    (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).imp
      (IsClassDefinable.ex (IsClassDefinable.ex ((IsClassDefinable.of_mem 1 3).and
      ((isClassDefinable_isPair htr).relabel ![1, 0, 2])))))).and <|
    (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
      (IsClassDefinable.ex (((isClassDefinable_pairMem htr).relabel ![1, 0, 3]).and
      (IsClassDefinable.all (((isClassDefinable_pairMem htr).relabel ![2, 0, 4]).imp
        (IsClassDefinable.of_eq 0 1))))))).and <|
    IsClassDefinable.all (IsClassDefinable.all ((IsClassDefinable.of_mem 1 2).imp
      (((isClassDefinable_pairMem htr).relabel ![1, 0, 3]).imp <|
      IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).iff
        (IsClassDefinable.ex (IsClassDefinable.ex ((IsClassDefinable.of_mem 1 4).and
        (((isClassDefinable_pairMem htr).relabel ![1, 0, 6]).and
          ((isClassDefinable_sub htr).relabel ![2, 0])))))))))
  have hsound : ∀ (δ : Ordinal.{u}) (F : M), isRSeq ![⟨δ.toZFSet, hord δ⟩, F] →
      ∀ β < δ, ∀ v : M, ZFSet.pair β.toZFSet v.val ∈ F.val → v.val = rankSlice M β := by
    intro δ F ⟨_, _, htot, hrec⟩ β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβδ v hp
      have hiff := hrec ⟨_, hord β⟩ v (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβδ) hp
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzM := htr.mem_of_mem v.property hz
        obtain ⟨g, w, hg, hwp, hzw⟩ := (hiff ⟨z, hzM⟩).mp hz
        obtain ⟨γ, hγβ, hgEq⟩ := Ordinal.mem_toZFSet_iff.mp hg
        exact (mem_rankSlice_iff_exists_subset htr hzM).mpr
          ⟨γ, hγβ, ih γ hγβ (hγβ.trans hβδ) w (hgEq ▸ hwp) ▸ hzw⟩
      · have hzM := (mem_rankSlice_iff.mp hz).2
        obtain ⟨γ, hγβ, hzw⟩ := (mem_rankSlice_iff_exists_subset htr hzM).mp hz
        obtain ⟨w, hwp, _⟩ := htot ⟨_, hord γ⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans hβδ))
        exact (hiff ⟨z, hzM⟩).mpr ⟨⟨_, hord γ⟩, w, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ, hwp,
          (ih γ hγβ (hγβ.trans hβδ) w hwp).symm ▸ hzw⟩
  have hmkRSeq : ∀ (δ : Ordinal.{u}) (F : M), (∀ p, p ∈ F.val ↔ ∃ β < δ, p = ZFSet.pair β.toZFSet
      (rankSlice M β)) → (∀ β < δ, rankSlice M β ∈ M) → isRSeq ![⟨δ.toZFSet, hord δ⟩, F] := by
    intro δ F hFm hrm
    refine ⟨ZFSet.isOrdinal_toZFSet δ, fun p hp ↦ let ⟨γ, hγ, hEq⟩ := (hFm p.val).mp hp
        ⟨⟨_, hord γ⟩, ⟨_, hrm γ hγ⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, hEq⟩,
      fun β hβ ↦ let ⟨γ, hγ, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        ⟨⟨_, hrm γ hγ⟩, hγEq ▸ (hFm _).mpr ⟨γ, hγ, rfl⟩, fun w hw ↦ Subtype.ext <|
          let ⟨_, _, hEq⟩ := (hFm _).mp hw; let ⟨h1, h2⟩ := ZFSet.pair_injective hEq
          (show w.val = _ from h2.trans
            (congrArg (rankSlice M) (Ordinal.toZFSet_injective (hγEq.trans h1)).symm))⟩,
      fun β v _ hp z ↦ ?_⟩
    obtain ⟨γ, hγ, hEq⟩ := (hFm _).mp hp; obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    rw [h2, mem_rankSlice_iff_exists_subset htr z.property]
    exact ⟨fun ⟨ξ, hξγ, hsub⟩ ↦ ⟨⟨_, hord ξ⟩, ⟨_, hrm ξ (hξγ.trans hγ)⟩,
        h1.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hξγ, (hFm _).mpr ⟨ξ, hξγ.trans hγ, rfl⟩,
        hsub⟩,
      fun ⟨_, _, hg, hgp, hsub⟩ ↦ let ⟨ξ, _, hξEq⟩ := (hFm _).mp hgp
        let ⟨hξ1, hξ2⟩ := ZFSet.pair_injective hξEq
        ⟨ξ, Ordinal.toZFSet_mem_toZFSet_iff.mp (h1 ▸ hξ1 ▸ hg), hξ2 ▸ hsub⟩⟩
  have hmain : ∀ o : Ordinal.{u}, rankSlice M o ∈ M ∧
      ∃ F ∈ M, ∀ p, p ∈ F ↔ ∃ β < o, p = ZFSet.pair β.toZFSet (rankSlice M β) := fun o ↦ by
    induction o using Ordinal.limitRecOn with
    | zero => exact ⟨by simpa [rankSlice_zero] using hrud.empty_mem, ∅, hrud.empty_mem, by simp⟩
    | add_one β ih =>
      rcases ih with ⟨hrm, F, hFM, hF⟩
      refine ⟨rankSlice_add_one_eq htr β ▸ hZF.satisfiesPowerset _ hrm,
        insert (ZFSet.pair β.toZFSet (rankSlice M β)) F,
        hrud.insert_mem (hrud.pair_mem (hord β) hrm) hFM, fun p ↦ by
        simp only [ZFSet.mem_insert_iff, hF, Order.lt_add_one_iff]
        exact ⟨fun h ↦ h.elim (fun e ↦ ⟨β, le_rfl, e⟩) fun ⟨γ, hγ, e⟩ ↦ ⟨γ, hγ.le, e⟩,
          fun ⟨γ, hγ, e⟩ ↦ (lt_or_eq_of_le hγ).elim (fun h ↦ Or.inr ⟨γ, h, e⟩)
            fun h ↦ Or.inl (h ▸ e)⟩⟩
    | limit η hη ih =>
      have hvec : ∀ (a b c : M) (xs : Fin 2 → M),
          Matrix.vecCons c (Matrix.vecCons b (Matrix.vecCons a xs)) ∘ ![0, 1] = ![c, b] :=
        fun _ _ _ _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      have hdefP : M.IsClassDefinable 2 (fun xs ↦ ∃ v F d : M, (xs 1).val =
          ZFSet.pair (xs 0).val v.val ∧
          d.val = insert (xs 0).val (xs 0).val ∧ isRSeq ![d, F] ∧
              ZFSet.pair (xs 0).val v.val ∈ F.val) :=
        IsClassDefinable.congr (fun xs ↦ by
          simp only [hvec, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]) <|
        IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
          (((isClassDefinable_isPair htr).relabel ![3, 2, 4]).and
          (((isClassDefinable_isInsert htr).relabel ![3, 3, 0]).and
            ((hdefRSeq.relabel ![0, 1]).and
              ((isClassDefinable_pairMem htr).relabel ![3, 2, 1]))))))
      have hstepV : ∀ x : M, x.val ∈ η.toZFSet → ∀ v : M,
          (∃ F d : M, d.val = insert x.val x.val ∧ isRSeq ![d, F] ∧
              ZFSet.pair x.val v.val ∈ F.val) ↔
          ∃ β < η, x.val = β.toZFSet ∧ v.val = rankSlice M β := fun x hx v ↦ by
        obtain ⟨β, hβη, hxEq⟩ := Ordinal.mem_toZFSet_iff.mp hx
        refine ⟨fun ⟨F, d, hd, hF, hp⟩ ↦ ⟨β, hβη, hxEq.symm, hsound (β + 1) F
          ((Subtype.ext (by dsimp only; rw [hd, ← hxEq, Ordinal.toZFSet_add_one]) :
            d = ⟨_, hord (β + 1)⟩) ▸ hF) β (lt_add_one β) v (hxEq ▸ hp)⟩,
          fun ⟨γ, _, hγEq, hv⟩ ↦ ?_⟩
        obtain rfl : β = γ := Ordinal.toZFSet_injective (hxEq.trans hγEq)
        obtain ⟨F, hFM, hF⟩ := (ih (β + 1) (hη.succ_lt hβη)).2
        exact ⟨⟨F, hFM⟩, ⟨_, hord (β + 1)⟩, by dsimp only; rw [← hxEq, Ordinal.toZFSet_add_one],
          hmkRSeq (β + 1) ⟨F, hFM⟩ hF (fun ξ hξ ↦ (ih ξ (hξ.trans (hη.succ_lt hβη))).1),
          (hF _).mpr ⟨β, lt_add_one β, by rw [← hxEq, hv]⟩⟩
      have huniq : ∀ x : M, x.val ∈ η.toZFSet → ∃! y : M, ∃ v F d : M,
          y.val = ZFSet.pair x.val v.val ∧ d.val = insert x.val x.val ∧ isRSeq ![d, F] ∧
          ZFSet.pair x.val v.val ∈ F.val := fun x hx ↦ by
        obtain ⟨β, hβη, hxEq⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨F, d, hd⟩ := (hstepV x hx ⟨_, (ih β hβη).1⟩).mpr ⟨β, hβη, hxEq.symm, rfl⟩
        refine ⟨⟨_, hrud.pair_mem x.property (ih β hβη).1⟩, ⟨⟨_, (ih β hβη).1⟩, F, d, rfl, hd⟩,
          fun y ⟨v, F', d', hy, hd'⟩ ↦ ?_⟩
        obtain ⟨γ, _, hγEq, hvEq⟩ := (hstepV x hx v).mp ⟨F', d', hd'⟩
        exact Subtype.ext (by
          dsimp only; rw [hy, hvEq, Ordinal.toZFSet_injective (hxEq.trans hγEq)])
      obtain ⟨R, hRM, hR⟩ := hdefP.replacement hZF.satisfiesReplacement (hord η) huniq
      have hRiff : ∀ p, p ∈ R ↔ ∃ β < η, p = ZFSet.pair β.toZFSet (rankSlice M β) := fun p ↦ by
        rw [hR]; refine ⟨fun ⟨_, x, hx, v, F, d, hp, hd⟩ ↦
          let ⟨β, hβη, hxEq, hvEq⟩ := (hstepV x hx v).mp ⟨F, d, hd⟩
          ⟨β, hβη, (show p = _ from hp).trans (by rw [hxEq, hvEq])⟩, fun ⟨β, hβη, hp⟩ ↦ ?_⟩
        obtain ⟨F, d, hd⟩ := (hstepV ⟨_, hord β⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβη)
          ⟨_, (ih β hβη).1⟩).mpr ⟨β, hβη, rfl, rfl⟩
        exact ⟨hp ▸ hrud.pair_mem (hord β) (ih β hβη).1, ⟨_, hord β⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hβη, ⟨_, (ih β hβη).1⟩, F, d, hp, hd⟩
      have hrankEq : rankSlice M η = R.sUnion.sUnion.sUnion.sep
          (fun z ↦ ∃ x v : M, ZFSet.pair x.val v.val ∈ R ∧ z ∈ v.val) := by
        ext z; rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann, hη.lt_iff_nonempty_Ioo, ZFSet.mem_sep]
        refine ⟨fun ⟨⟨β, hrz, hβη⟩, hzM⟩ ↦ ?_, fun ⟨_, _, _, hp, hzv⟩ ↦
          let ⟨β, hβη, hEq⟩ := (hRiff _).mp hp
          let hzm := mem_rankSlice_iff.mp ((ZFSet.pair_injective hEq).2 ▸ hzv)
          ⟨⟨β, ZFSet.mem_vonNeumann.mp hzm.1, hβη⟩, hzm.2⟩⟩
        have hzβ : z ∈ rankSlice M β := mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hrz, hzM⟩
        have hpR : ZFSet.pair β.toZFSet (rankSlice M β) ∈ R := (hRiff _).mpr ⟨β, hβη, rfl⟩
        refine ⟨ZFSet.mem_sUnion.mpr ⟨_, ZFSet.mem_sUnion.mpr ⟨_, ZFSet.mem_sUnion.mpr ⟨_, hpR,
            ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩,
          ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩, hzβ⟩,
          ⟨_, hord β⟩, ⟨_, (ih β hβη).1⟩, hpR, hzβ⟩
      exact ⟨hrankEq ▸ (IsClassDefinable.congr (fun xs ↦ by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
          IsClassDefinable.ex (IsClassDefinable.ex
            ((isClassDefinable_pairMem_const htr ⟨R, hRM⟩ 1 0).and
            (IsClassDefinable.of_mem 2 0)))).sep_mem htr hZF.satisfiesComprehension
            (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem hRM))), R, hRM, hRiff⟩
  exact (hmain α).1

/-- A class `M : ZFClass.{u}` is an inner model of $\mathrm{ZFC}$ if and only if it is a
transitive $\mathrm{ZFC}$-model class containing all von Neumann ordinals. -/
theorem isInnerModelZFC_iff_isZFCModel_and_forall_ord {M : ZFClass.{u}} :
    M.IsInnerModelZFC ↔ M.IsZFCModel ∧ ∀ α : Ordinal.{u}, α.toZFSet ∈ M :=
  ⟨fun h ↦ ⟨h.isZFCModel, h.isInnerModel.toZFSet_mem⟩, fun ⟨hZFC, hord⟩ ↦
    ⟨⟨hZFC.isZFModel, fun a ha ↦ ⟨rankSlice M a.rank,
      rankSlice_mem_of_isZFModel hZFC.isZFModel hord a.rank, fun _ hz ↦
        mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hz), ha hz⟩⟩, hord⟩,
      hZFC.satisfiesChoice⟩⟩

/-- `IsInnerModelCardinal M α` asserts that `α` is a cardinal inside `M`. -/
def IsInnerModelCardinal (M : ZFClass.{u}) (α : Ordinal.{u}) : Prop :=
  α.toZFSet ∈ M ∧ ∀ β < α, ¬ ∃ f ∈ M, ZFSet.IsZFBijection β.toZFSet α.toZFSet f

theorem isInnerModelCardinal_def (M : ZFClass.{u}) (α : Ordinal.{u}) :
    M.IsInnerModelCardinal α =
      (α.toZFSet ∈ M ∧ ∀ β < α, ¬ ∃ f ∈ M, ZFSet.IsZFBijection β.toZFSet α.toZFSet f) := rfl

@[simp, grind =] theorem isInnerModelCardinal_iff {M : ZFClass.{u}} {α : Ordinal.{u}} :
    M.IsInnerModelCardinal α ↔
      α.toZFSet ∈ M ∧ ∀ β < α, ¬ ∃ f ∈ M, ZFSet.IsZFBijection β.toZFSet α.toZFSet f := Iff.rfl

/-- Every true $V$-cardinal initial ordinal `μ.ord` lying in `M` is an $M$-cardinal. -/
theorem isInnerModelCardinal_ord {M : ZFClass.{u}} (μ : Cardinal.{u})
    (hmem : μ.ord.toZFSet ∈ M) : M.IsInnerModelCardinal μ.ord := by
  refine ⟨hmem, fun β hβ ⟨f, _, hf⟩ ↦ ?_⟩
  have hEq := ZFSet.card_eq_of_isZFBijection hf
  rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord] at hEq
  exact not_le_of_gt hβ (hEq ▸ Cardinal.ord_card_le β)

/-- `IsInnerModelRegularCardinal M α` asserts that `α` is an infinite regular cardinal in `M`. -/
def IsInnerModelRegularCardinal (M : ZFClass.{u}) (α : Ordinal.{u}) : Prop :=
  Ordinal.omega0 ≤ α ∧ M.IsInnerModelCardinal α ∧
  ∀ γ < α, ¬ ∃ f ∈ M, ZFSet.IsFunc γ.toZFSet α.toZFSet f ∧
    ∀ b ∈ α.toZFSet, ∃ a ∈ γ.toZFSet, ∃ c ∈ α.toZFSet, ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c)

theorem isInnerModelRegularCardinal_def (M : ZFClass.{u}) (α : Ordinal.{u}) :
    M.IsInnerModelRegularCardinal α = (Ordinal.omega0 ≤ α ∧ M.IsInnerModelCardinal α ∧
      ∀ γ < α, ¬ ∃ f ∈ M, ZFSet.IsFunc γ.toZFSet α.toZFSet f ∧ ∀ b ∈ α.toZFSet,
        ∃ a ∈ γ.toZFSet, ∃ c ∈ α.toZFSet, ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c)) := rfl

@[simp, grind =] theorem isInnerModelRegularCardinal_iff {M : ZFClass.{u}} {α : Ordinal.{u}} :
    M.IsInnerModelRegularCardinal α ↔ Ordinal.omega0 ≤ α ∧ M.IsInnerModelCardinal α ∧
      ∀ γ < α, ¬ ∃ f ∈ M, ZFSet.IsFunc γ.toZFSet α.toZFSet f ∧ ∀ b ∈ α.toZFSet,
        ∃ a ∈ γ.toZFSet, ∃ c ∈ α.toZFSet, ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c) := Iff.rfl

/-- The inner-model cardinal successor `(α^+)^M` of an ordinal `α` inside `M`. -/
noncomputable def innerModelOrdSucc (M : ZFClass.{u}) (α : Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if ∃ γ : Ordinal.{u}, α < γ ∧ M.IsInnerModelCardinal γ then
    sInf {γ : Ordinal.{u} | α < γ ∧ M.IsInnerModelCardinal γ} else (Order.succ α.card).ord

/-- `sInf` formula for `innerModelOrdSucc` when an `M`-cardinal above `α` exists. -/
theorem innerModelOrdSucc_eq_sInf {M : ZFClass.{u}} {α : Ordinal.{u}}
    (hex : ∃ γ : Ordinal.{u}, α < γ ∧ M.IsInnerModelCardinal γ) :
    M.innerModelOrdSucc α = sInf {γ : Ordinal.{u} | α < γ ∧ M.IsInnerModelCardinal γ} := by
  simp only [innerModelOrdSucc, hex, ↓reduceIte]

private lemma innerModelOrdSucc_spec {M : ZFClass.{u}} (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M)
    (α : Ordinal.{u}) : α < M.innerModelOrdSucc α ∧
      M.IsInnerModelCardinal (M.innerModelOrdSucc α) ∧
      ∀ γ, α < γ → M.IsInnerModelCardinal γ → M.innerModelOrdSucc α ≤ γ := by
  have hne : {γ : Ordinal.{u} | α < γ ∧ M.IsInnerModelCardinal γ}.Nonempty :=
    ⟨(Order.succ α.card).ord, Cardinal.lt_ord.mpr (Order.lt_succ α.card),
      isInnerModelCardinal_ord (Order.succ α.card) (hord _)⟩
  rw [innerModelOrdSucc_eq_sInf hne]
  exact ⟨(csInf_mem hne).1, (csInf_mem hne).2, fun _ h1 h2 ↦ csInf_le' ⟨h1, h2⟩⟩

theorem lt_innerModelOrdSucc_of_forall_ord {M : ZFClass.{u}}
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) (α : Ordinal.{u}) : α < M.innerModelOrdSucc α :=
  (innerModelOrdSucc_spec hord α).1

theorem isInnerModelCardinal_innerModelOrdSucc_of_forall_ord {M : ZFClass.{u}}
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) (α : Ordinal.{u}) :
    M.IsInnerModelCardinal (M.innerModelOrdSucc α) := (innerModelOrdSucc_spec hord α).2.1

theorem innerModelOrdSucc_le_of_isInnerModelCardinal {M : ZFClass.{u}}
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) {α γ : Ordinal.{u}} (hαγ : α < γ)
    (hγ : M.IsInnerModelCardinal γ) : M.innerModelOrdSucc α ≤ γ :=
  (innerModelOrdSucc_spec hord α).2.2 γ hαγ hγ

theorem innerModelOrdSucc_ord_le_ord_succ {M : ZFClass.{u}}
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) (α : Ordinal.{u}) :
    M.innerModelOrdSucc α ≤ (Order.succ α.card).ord :=
  (innerModelOrdSucc_spec hord α).2.2 _ (Cardinal.lt_ord.mpr (Order.lt_succ α.card))
    (isInnerModelCardinal_ord _ (hord _))

/-- The inner-model cardinal successor `(μ^+)^M` of a cardinal `μ` inside `M`. -/
noncomputable def innerModelCardSucc (M : ZFClass.{u}) (μ : Cardinal.{u}) : Ordinal.{u} :=
  M.innerModelOrdSucc μ.ord

theorem innerModelCardSucc_def (M : ZFClass.{u}) (μ : Cardinal.{u}) :
    M.innerModelCardSucc μ = M.innerModelOrdSucc μ.ord := rfl

/-- Composition graphs `ZFSet.zfComp A C f g` belong to any inner model of $\mathrm{ZFC}$
containing `A`, `B`, `C`, `f`, and `g` with `f ⊆ A.prod B`. -/
theorem IsInnerModelZFC.zfComp_mem {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {A B C f g : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M) (hfM : f ∈ M)
    (hgM : g ∈ M) (hf : f ⊆ A.prod B) : ZFSet.zfComp A C f g ∈ M := by
  let htr := hM.isInnerModel.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, c, hp, h1, h2⟩ ↦ let h1' := ZFSet.pair_mem_prod.mp (hf h1)
      ⟨⟨a, htr.mem_of_mem hAM h1'.1⟩, ⟨b, htr.mem_of_mem hBM h1'.2⟩,
        ⟨c, ZFSet.pair_right_mem htr (hp ▸ (xs 0).property)⟩, hp, h1, h2⟩,
      fun ⟨a, b, c, hp, h1, h2⟩ ↦ ⟨a.val, b.val, c.val, hp, h1, h2⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      (((isClassDefinable_isPair htr).relabel ![2, 0, 3]).and
      ((isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 2 1).and
        (isClassDefinable_pairMem_const htr ⟨g, hgM⟩ 1 0)))))).sep_mem htr
    hM.isInnerModel.satisfiesComprehension (hM.isInnerModel.isRudimentaryClosed.prod_mem hAM hCM)

/-- Converse graphs `ZFSet.zfInv B A f` belong to any inner model of $\mathrm{ZFC}$ containing
`A`, `B`, and `f`. -/
theorem IsInnerModelZFC.zfInv_mem {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M) : ZFSet.zfInv B A f ∈ M := by
  let htr := hM.isInnerModel.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨b, a, hp, h1⟩ ↦ ⟨⟨b, ZFSet.pair_left_mem htr (hp ▸ (xs 0).property)⟩,
      ⟨a, ZFSet.pair_right_mem htr (hp ▸ (xs 0).property)⟩, hp, h1⟩,
      fun ⟨b, a, hp, h1⟩ ↦ ⟨b.val, a.val, hp, h1⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex (((isClassDefinable_isPair htr).relabel ![1, 0, 2]).and
      (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1)))).sep_mem htr
    hM.isInnerModel.satisfiesComprehension (hM.isInnerModel.isRudimentaryClosed.prod_mem hBM hAM)

end ZFCModelsAndCardinals

end ZFClass
