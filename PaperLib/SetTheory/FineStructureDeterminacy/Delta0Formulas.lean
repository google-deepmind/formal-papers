module

public import PaperLib.SetTheory.InnerModel.DefinablePowerset

/-!
# $\Delta_0$ Formula Combinators for `Language.set`

This module provides a composable library of $\Delta_0$ bounded formulas in `Language.set`
for basic set-theoretic constructions (empty set, subset, unordered pair, singleton, Kuratowski
ordered pair, triple, quadruple, union, intersection, difference, insert, ordinal successor,
finite ordinals, `ZFSet.omega`, Cartesian product, functions, and relations), together with
their semantic realizations in `ZFSet.{u}` and (via Lévy $\Delta_0$ absoluteness) in any
transitive class `M : ZFClass.{u}`.

## Main declarations
* `ZFSet.IsFn`, `ZFSet.IsMapInto`, `ZFSet.IsRelOn`, `ZFSet.mkFn`.
* `ZFSet.lastVar`, `ZFSet.liftT`, `ZFSet.bdExSUnion`, `ZFSet.bdAllSUnion`,
  `ZFSet.realize_of_isDelta0`.
* `ZFSet.isEmptyF`, `ZFSet.isSubsetF`, `ZFSet.isUpairF`, `ZFSet.isSingletonF`, `ZFSet.isPairF`,
  `ZFSet.isPairMemF`, `ZFSet.isTripleF`, `ZFSet.isQuadF`, `ZFSet.isInsertF`, `ZFSet.isSuccF`,
  `ZFSet.isUnionF`, `ZFSet.isInterF`, `ZFSet.isSdiffF`, `ZFSet.isSUnionF`, `ZFSet.isCartProdF`.
* `ZFSet.isOrdF`, `ZFSet.isNatLitF`, `ZFSet.isZeroOrSuccF`, `ZFSet.isNatF`, `ZFSet.isOmegaF`.
* `ZFSet.isFnF`, `ZFSet.isMapIntoF`, `ZFSet.isRelOnF`, `ZFSet.bdExApp`, `ZFSet.bdAllApp`,
  `ZFSet.bdExPair`, `ZFSet.bdAllPair`, `ZFSet.isInsertPairF`, `ZFSet.isInsertPairMemF`,
  `ZFSet.isSUnionAppF`.
-/

@[expose] public section

open FirstOrder Language FirstOrder.Language.BoundedFormula

namespace ZFSet

universe u v

/-! ### Semantic predicates for `ZFSet`-encoded functions and relations -/

/-- A `ZFSet` `f` encodes a total function with domain `d` iff every element of `f` is a
Kuratowski ordered pair `(x, y)` with `x ∈ d` and every `x ∈ d` has a unique value `y`. -/
def IsFn (f d : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ x ∈ d, ∃ y : ZFSet.{u}, p = pair x y) ∧
  (∀ x ∈ d, ∃ y : ZFSet.{u}, pair x y ∈ f) ∧
  (∀ x ∈ d, ∀ y₁ y₂ : ZFSet.{u}, pair x y₁ ∈ f → pair x y₂ ∈ f → y₁ = y₂)

/-- A `ZFSet` `f` encodes a function from `d` into `c`. -/
def IsMapInto (f d c : ZFSet.{u}) : Prop :=
  IsFn f d ∧ ∀ x ∈ d, ∀ y : ZFSet.{u}, pair x y ∈ f → y ∈ c

/-- A `ZFSet` `r` encodes a binary relation on `s` (`r ⊆ s × s`). -/
def IsRelOn (r s : ZFSet.{u}) : Prop :=
  ∀ p ∈ r, ∃ x ∈ s, ∃ y ∈ s, p = pair x y

lemma IsFn.ext {f g d : ZFSet.{u}} (hf : IsFn f d) (hg : IsFn g d)
    (h : ∀ x ∈ d, ∀ y : ZFSet.{u}, pair x y ∈ f ↔ pair x y ∈ g) : f = g := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨x, hx, y, rfl⟩ := hf.1 p hp
    exact (h x hx y).mp hp
  · obtain ⟨x, hx, y, rfl⟩ := hg.1 p hp
    exact (h x hx y).mpr hp

lemma IsFn.unique {f d x y₁ y₂ : ZFSet.{u}} (hf : IsFn f d) (hx : x ∈ d)
    (h₁ : pair x y₁ ∈ f) (h₂ : pair x y₂ ∈ f) : y₁ = y₂ :=
  hf.2.2 x hx y₁ y₂ h₁ h₂

lemma mem_sUnion_pair_left (x y : ZFSet.{u}) : x ∈ ⋃₀ (pair x y) :=
  mem_sUnion.mpr ⟨{x, y}, by simp [pair], by simp⟩

lemma mem_sUnion_pair_right (x y : ZFSet.{u}) : y ∈ ⋃₀ (pair x y) :=
  mem_sUnion.mpr ⟨{x, y}, by simp [pair], by simp⟩

lemma exists_mem_pair_mem_left (x y : ZFSet.{u}) : ∃ u ∈ pair x y, x ∈ u :=
  ⟨{x, y}, by simp [pair], by simp⟩

lemma exists_mem_pair_mem_right (x y : ZFSet.{u}) : ∃ u ∈ pair x y, y ∈ u :=
  ⟨{x, y}, by simp [pair], by simp⟩

/-- Build a `ZFSet` function from a Lean map `g : ZFSet → ZFSet` on a domain `d`. -/
noncomputable def mkFn (d : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : d ↦ pair x.val (g x.val)

lemma mem_mkFn_iff {d : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ mkFn d g ↔ ∃ x ∈ d, p = pair x (g x) := by
  simp only [mkFn, mem_range, Subtype.exists, exists_prop, eq_comm]

lemma pair_mem_mkFn_iff {d : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} {x y : ZFSet.{u}} :
    pair x y ∈ mkFn d g ↔ x ∈ d ∧ y = g x := by
  rw [mem_mkFn_iff]
  constructor
  · rintro ⟨x', hx', h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp h
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma isFn_mkFn (d : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) : IsFn (mkFn d g) d := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_mkFn_iff.mp hp
    exact ⟨x, hx, g x, rfl⟩
  · intro x hx
    exact ⟨g x, pair_mem_mkFn_iff.mpr ⟨hx, rfl⟩⟩
  · intro x _ y₁ y₂ h₁ h₂
    rw [(pair_mem_mkFn_iff.mp h₁).2, (pair_mem_mkFn_iff.mp h₂).2]

lemma isMapInto_mkFn {d c : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ x ∈ d, g x ∈ c) : IsMapInto (mkFn d g) d c :=
  ⟨isFn_mkFn d g, fun x hx _ h ↦ (pair_mem_mkFn_iff.mp h).2 ▸ hg x hx⟩

/-! ### Variable lifting and $\Delta_0$ bounded-union quantifiers -/

section Combinators

variable {α : Type v}

/-- The last bound variable `&n` in `Language.set.Term (α ⊕ Fin (n + 1))`. -/
def lastVar (n : ℕ) : Language.set.Term (α ⊕ Fin (n + 1)) :=
  Term.var (Sum.inr (Fin.last n))

/-- Lift a term across one new innermost bound variable. -/
def liftT {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) :
    Language.set.Term (α ⊕ Fin (n + 1)) :=
  t.liftAt 1 n

@[simp] lemma realize_lastVar {n : ℕ} {M : Type*} [Language.set.Structure M]
    (v : α → M) (xs : Fin n → M) (a : M) :
    (lastVar (α := α) n).realize (Sum.elim v (Fin.snoc xs a)) = a := by
  simp [lastVar]

@[simp] lemma realize_liftT {n : ℕ} {M : Type*} [Language.set.Structure M]
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (a : M) :
    (liftT t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) :=
  Term.realize_liftAt_one_self t v xs a

private lemma realize_liftAt_one_last {n : ℕ} {M : Type*} [Language.set.Structure M]
    (ψ : Language.set.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) (u x : M) :
    (ψ.liftAt 1 n).Realize v (Fin.snoc (Fin.snoc xs u) x) ↔
      ψ.Realize v (Fin.snoc xs x) := by
  rw [BoundedFormula.realize_liftAt (Nat.le_succ n)]
  have hcast :
      (fun i : Fin (n + 1) ↦
        (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs u) x)
          (if (i : ℕ) < n then i.castAdd 1 else i.addNat 1)) =
        Fin.snoc (α := fun _ ↦ M) xs x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · have hnot : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < n := by simp
      simp only [hnot, ↓reduceIte]
      have hlast : (Fin.last n).addNat 1 = Fin.last (n + 1) := by ext; simp
      rw [hlast, Fin.snoc_last, Fin.snoc_last]
    · intro j
      have hj : (j.castSucc : ℕ) < n := j.isLt
      simp only [hj, ↓reduceIte]
      have h1 : j.castSucc.castAdd 1 = j.castSucc.castSucc := by ext; simp
      rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  exact (hcast ▸ Iff.rfl)

/-- Bounded existential quantifier over `⋃₀ b`: `∃ x ∈ ⋃₀ b, ψ(x)`. -/
def bdExSUnion {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  bdEx b (bdEx (lastVar n) (ψ.liftAt 1 n))

/-- Bounded universal quantifier over `⋃₀ b`: `∀ x ∈ ⋃₀ b, ψ(x)`. -/
def bdAllSUnion {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  bdAll b (bdAll (lastVar n) (ψ.liftAt 1 n))

lemma isDelta0_bdExSUnion {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : ψ.IsDelta0) :
    (bdExSUnion b ψ).IsDelta0 :=
  IsDelta0.bdEx _ (IsDelta0.bdEx _ (hψ.liftAt_of_le (Nat.le_succ n)))

lemma isDelta0_bdAllSUnion {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : ψ.IsDelta0) :
    (bdAllSUnion b ψ).IsDelta0 :=
  IsDelta0.bdAll _ (IsDelta0.bdAll _ (hψ.liftAt_of_le (Nat.le_succ n)))

lemma realize_bdExSUnion_zfSet {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdExSUnion b ψ).Realize v xs ↔
      ∃ x ∈ ⋃₀ (b.realize (Sum.elim v xs)), ψ.Realize v (Fin.snoc xs x) := by
  simp only [bdExSUnion, realize_bdEx, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftAt_one_last, mem_sUnion]
  exact ⟨fun ⟨u, hu, x, hx, h⟩ ↦ ⟨x, ⟨u, hu, hx⟩, h⟩,
    fun ⟨x, ⟨u, hu, hx⟩, h⟩ ↦ ⟨u, hu, x, hx, h⟩⟩

lemma realize_bdAllSUnion_zfSet {n : ℕ} (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdAllSUnion b ψ).Realize v xs ↔
      ∀ x ∈ ⋃₀ (b.realize (Sum.elim v xs)), ψ.Realize v (Fin.snoc xs x) := by
  simp only [bdAllSUnion, realize_bdAll, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftAt_one_last, mem_sUnion]
  exact ⟨fun h x ⟨u, hu, hx⟩ ↦ h u hu x hx, fun h u hu x hx ↦ h x ⟨u, hu, hx⟩⟩

/-- Transfer a `ZFSet`-realization of a $\Delta_0$ formula to any transitive class `M`. -/
lemma realize_of_isDelta0 {n : ℕ} {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0)
    {M : ZFClass.{u}} (hM : M.IsTransitiveClass) (v : α → M) (xs : Fin n → M) :
    φ.Realize v xs ↔ φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) :=
  (hφ.realize_subtype_iff hM v xs).symm

/-- Term realization on `Subtype.val ∘ v` extracts `.1`. -/
@[simp] lemma realize_term_val {n : ℕ} {M : ZFClass.{u}} (t : Language.set.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    t.realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs)) =
      (t.realize (Sum.elim v xs)).val := by
  cases t with
  | var x => cases x <;> rfl
  | func f _ => exact isEmptyElim f

/-! ### Basic $\Delta_0$ predicates -/

/-- `t = ∅`. -/
def isEmptyF {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  bdAll t ⊥

lemma isDelta0_isEmptyF {n : ℕ} (t : Language.set.Term (α ⊕ Fin n)) : (isEmptyF t).IsDelta0 :=
  IsDelta0.bdAll _ IsDelta0.falsum

lemma realize_isEmptyF_zfSet {n : ℕ} (t : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isEmptyF t).Realize v xs ↔ t.realize (Sum.elim v xs) = ∅ := by
  simp only [isEmptyF, realize_bdAll, realize_bot, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨fun h ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ (h z hz).elim, fun hz ↦ (notMem_empty z hz).elim⟩,
    fun h z hz ↦ notMem_empty z (h ▸ hz)⟩

/-- `t₁ ⊆ t₂`. -/
def isSubsetF {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll t₁ ((lastVar n).bdMem (liftT t₂))

lemma isDelta0_isSubsetF {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    (isSubsetF t₁ t₂).IsDelta0 :=
  IsDelta0.bdAll _ (IsDelta0.mem _ _)

lemma realize_isSubsetF_zfSet {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSubsetF t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ⊆ t₂.realize (Sum.elim v xs) := by
  simp only [isSubsetF, realize_bdAll, Term.realize_bdMem, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT, subset_def]

/-- `p = {a, b}`. -/
def isUpairF {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (a.bdMem p) ⊓ (b.bdMem p) ⊓
    bdAll p (((lastVar n).bdEqual (liftT a)) ⊔ ((lastVar n).bdEqual (liftT b)))

lemma isDelta0_isUpairF {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n)) :
    (isUpairF a b p).IsDelta0 :=
  ((IsDelta0.mem _ _).inf (IsDelta0.mem _ _)).inf
    (IsDelta0.bdAll _ ((IsDelta0.equal _ _).sup (IsDelta0.equal _ _)))

lemma realize_isUpairF_zfSet {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isUpairF a b p).Realize v xs ↔
      p.realize (Sum.elim v xs) =
        ({a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)} : ZFSet.{u}) := by
  simp only [isUpairF, realize_inf, Term.realize_bdMem, realize_bdAll, realize_sup,
    realize_bdEqual, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨ha, hb⟩, hall⟩
    ext z
    simp only [mem_insert_iff, mem_singleton]
    refine ⟨hall z, ?_⟩
    rintro (rfl | rfl)
    exacts [ha, hb]
  · intro hp
    rw [hp]
    refine ⟨⟨by simp, by simp⟩, fun z hz ↦ by simpa using hz⟩

/-- `s = {a}`. -/
def isSingletonF {n : ℕ} (a s : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isUpairF a a s

lemma isDelta0_isSingletonF {n : ℕ} (a s : Language.set.Term (α ⊕ Fin n)) :
    (isSingletonF a s).IsDelta0 :=
  isDelta0_isUpairF a a s

lemma realize_isSingletonF_zfSet {n : ℕ} (a s : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSingletonF a s).Realize v xs ↔
      s.realize (Sum.elim v xs) = ({a.realize (Sum.elim v xs)} : ZFSet.{u}) := by
  rw [isSingletonF, realize_isUpairF_zfSet]
  simp

/-- `p = ZFSet.pair a b = {{a}, {a, b}}`. -/
def isPairF {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx p
    (isSingletonF (liftT a) (lastVar n) ⊓
      bdEx (liftT p)
        (isUpairF (liftT (liftT a)) (liftT (liftT b)) (lastVar (n + 1)) ⊓
          isUpairF (liftT (lastVar n)) (lastVar (n + 1)) (liftT (liftT p))))

lemma isDelta0_isPairF {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n)) :
    (isPairF a b p).IsDelta0 :=
  IsDelta0.bdEx _ ((isDelta0_isSingletonF _ _).inf
    (IsDelta0.bdEx _ ((isDelta0_isUpairF _ _ _).inf (isDelta0_isUpairF _ _ _))))

lemma realize_isPairF_zfSet {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPairF a b p).Realize v xs ↔
      p.realize (Sum.elim v xs) =
        pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [isPairF, realize_bdEx, realize_inf, realize_isSingletonF_zfSet,
    realize_isUpairF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨s, _, rfl, u, _, rfl, hp⟩
    simpa [pair] using hp
  · intro hp
    rw [hp]
    refine ⟨{a.realize (Sum.elim v xs)}, by simp [pair], rfl,
      {a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)}, by simp [pair], rfl, rfl⟩

/-- `ZFSet.pair a b ∈ r`. -/
def isPairMemF {n : ℕ} (a b r : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx r (isPairF (liftT a) (liftT b) (lastVar n))

lemma isDelta0_isPairMemF {n : ℕ} (a b r : Language.set.Term (α ⊕ Fin n)) :
    (isPairMemF a b r).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_isPairF _ _ _)

lemma realize_isPairMemF_zfSet {n : ℕ} (a b r : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isPairMemF a b r).Realize v xs ↔
      pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) ∈
        r.realize (Sum.elim v xs) := by
  simp only [isPairMemF, realize_bdEx, realize_isPairF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  exact ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩

/-- `p = pair (pair a b) c`. -/
def isTripleF {n : ℕ} (a b c p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExSUnion p
    (isPairF (liftT a) (liftT b) (lastVar n) ⊓
      isPairF (lastVar n) (liftT c) (liftT p))

lemma isDelta0_isTripleF {n : ℕ} (a b c p : Language.set.Term (α ⊕ Fin n)) :
    (isTripleF a b c p).IsDelta0 :=
  isDelta0_bdExSUnion _ ((isDelta0_isPairF _ _ _).inf (isDelta0_isPairF _ _ _))

lemma realize_isTripleF_zfSet {n : ℕ} (a b c p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isTripleF a b c p).Realize v xs ↔
      p.realize (Sum.elim v xs) =
        pair (pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)))
          (c.realize (Sum.elim v xs)) := by
  simp only [isTripleF, realize_bdExSUnion_zfSet, realize_inf, realize_isPairF_zfSet,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨q, _, rfl, hp⟩; exact hp
  · intro hp; rw [hp]
    exact ⟨_, mem_sUnion_pair_left _ _, rfl, rfl⟩

/-- `p = pair (pair (pair a b) c) d`. -/
def isQuadF {n : ℕ} (a b c d p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExSUnion p
    (isTripleF (liftT a) (liftT b) (liftT c) (lastVar n) ⊓
      isPairF (lastVar n) (liftT d) (liftT p))

lemma isDelta0_isQuadF {n : ℕ} (a b c d p : Language.set.Term (α ⊕ Fin n)) :
    (isQuadF a b c d p).IsDelta0 :=
  isDelta0_bdExSUnion _ ((isDelta0_isTripleF _ _ _ _).inf (isDelta0_isPairF _ _ _))

lemma realize_isQuadF_zfSet {n : ℕ} (a b c d p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isQuadF a b c d p).Realize v xs ↔
      p.realize (Sum.elim v xs) =
        pair (pair (pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)))
          (c.realize (Sum.elim v xs))) (d.realize (Sum.elim v xs)) := by
  simp only [isQuadF, realize_bdExSUnion_zfSet, realize_inf, realize_isTripleF_zfSet,
    realize_isPairF_zfSet, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨q, _, rfl, hp⟩; exact hp
  · intro hp; rw [hp]
    exact ⟨_, mem_sUnion_pair_left _ _, rfl, rfl⟩

/-- `u = insert a b`. -/
def isInsertF {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (a.bdMem u) ⊓ isSubsetF b u ⊓
    bdAll u (((lastVar n).bdEqual (liftT a)) ⊔ ((lastVar n).bdMem (liftT b)))

lemma isDelta0_isInsertF {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n)) :
    (isInsertF a b u).IsDelta0 :=
  ((IsDelta0.mem _ _).inf (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ ((IsDelta0.equal _ _).sup (IsDelta0.mem _ _)))

lemma realize_isInsertF_zfSet {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isInsertF a b u).Realize v xs ↔
      u.realize (Sum.elim v xs) =
        insert (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [isInsertF, realize_inf, Term.realize_bdMem, realize_isSubsetF_zfSet,
    realize_bdAll, realize_sup, realize_bdEqual, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨ha, hbu⟩, hall⟩
    ext z
    rw [mem_insert_iff]
    refine ⟨hall z, ?_⟩
    rintro (rfl | hz)
    exacts [ha, hbu hz]
  · intro hu
    rw [hu]
    refine ⟨⟨mem_insert_iff.mpr (Or.inl rfl), fun z hz ↦ mem_insert_iff.mpr (Or.inr hz)⟩,
      fun z hz ↦ mem_insert_iff.mp hz⟩

/-- `b = insert a a` (ordinal successor). -/
def isSuccF {n : ℕ} (a b : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isInsertF a a b

lemma isDelta0_isSuccF {n : ℕ} (a b : Language.set.Term (α ⊕ Fin n)) :
    (isSuccF a b).IsDelta0 :=
  isDelta0_isInsertF a a b

lemma realize_isSuccF_zfSet {n : ℕ} (a b : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSuccF a b).Realize v xs ↔
      b.realize (Sum.elim v xs) =
        insert (a.realize (Sum.elim v xs)) (a.realize (Sum.elim v xs)) :=
  realize_isInsertF_zfSet a a b v xs

/-- `u = a ∪ b`. -/
def isUnionF {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isSubsetF a u ⊓ isSubsetF b u ⊓
    bdAll u (((lastVar n).bdMem (liftT a)) ⊔ ((lastVar n).bdMem (liftT b)))

lemma isDelta0_isUnionF {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n)) :
    (isUnionF a b u).IsDelta0 :=
  ((isDelta0_isSubsetF _ _).inf (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ ((IsDelta0.mem _ _).sup (IsDelta0.mem _ _)))

lemma realize_isUnionF_zfSet {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isUnionF a b u).Realize v xs ↔
      u.realize (Sum.elim v xs) =
        a.realize (Sum.elim v xs) ∪ b.realize (Sum.elim v xs) := by
  simp only [isUnionF, realize_inf, realize_isSubsetF_zfSet, realize_bdAll, realize_sup,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨ha, hb⟩, hall⟩
    ext z; rw [mem_union]
    exact ⟨hall z, fun h ↦ h.elim (fun hz ↦ ha hz) (fun hz ↦ hb hz)⟩
  · intro hu; rw [hu]
    exact ⟨⟨fun z hz ↦ mem_union.mpr (Or.inl hz), fun z hz ↦ mem_union.mpr (Or.inr hz)⟩,
      fun z hz ↦ mem_union.mp hz⟩

/-- `u = a ∩ b`. -/
def isInterF {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isSubsetF u a ⊓ isSubsetF u b ⊓
    bdAll a (((lastVar n).bdMem (liftT b)).imp ((lastVar n).bdMem (liftT u)))

lemma isDelta0_isInterF {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n)) :
    (isInterF a b u).IsDelta0 :=
  ((isDelta0_isSubsetF _ _).inf (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ ((IsDelta0.mem _ _).imp (IsDelta0.mem _ _)))

lemma realize_isInterF_zfSet {n : ℕ} (a b u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isInterF a b u).Realize v xs ↔
      u.realize (Sum.elim v xs) =
        a.realize (Sum.elim v xs) ∩ b.realize (Sum.elim v xs) := by
  simp only [isInterF, realize_inf, realize_isSubsetF_zfSet, realize_bdAll, realize_imp,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨ha, hb⟩, hall⟩
    ext z; rw [mem_inter]
    exact ⟨fun hz ↦ ⟨ha hz, hb hz⟩, fun ⟨hza, hzb⟩ ↦ hall z hza hzb⟩
  · intro hu; rw [hu]
    exact ⟨⟨fun z hz ↦ (mem_inter.mp hz).1, fun z hz ↦ (mem_inter.mp hz).2⟩,
      fun z hza hzb ↦ mem_inter.mpr ⟨hza, hzb⟩⟩

/-- `d = a \ b`. -/
def isSdiffF {n : ℕ} (a b d : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isSubsetF d a ⊓
    bdAll d (((lastVar n).bdMem (liftT b)).not) ⊓
    bdAll a ((((lastVar n).bdMem (liftT b)).not).imp ((lastVar n).bdMem (liftT d)))

lemma isDelta0_isSdiffF {n : ℕ} (a b d : Language.set.Term (α ⊕ Fin n)) :
    (isSdiffF a b d).IsDelta0 :=
  ((isDelta0_isSubsetF _ _).inf (IsDelta0.bdAll _ (IsDelta0.mem _ _).not)).inf
    (IsDelta0.bdAll _ ((IsDelta0.mem _ _).not.imp (IsDelta0.mem _ _)))

lemma realize_isSdiffF_zfSet {n : ℕ} (a b d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSdiffF a b d).Realize v xs ↔
      d.realize (Sum.elim v xs) =
        a.realize (Sum.elim v xs) \ b.realize (Sum.elim v xs) := by
  simp only [isSdiffF, realize_inf, realize_isSubsetF_zfSet, realize_bdAll, realize_not,
    realize_imp, Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨hda, hnot⟩, hall⟩
    ext z; rw [mem_sdiff]
    exact ⟨fun hz ↦ ⟨hda hz, hnot z hz⟩, fun ⟨hza, hzb⟩ ↦ hall z hza hzb⟩
  · intro hd; rw [hd]
    exact ⟨⟨fun z hz ↦ (mem_sdiff.mp hz).1, fun z hz ↦ (mem_sdiff.mp hz).2⟩,
      fun z hza hzb ↦ mem_sdiff.mpr ⟨hza, hzb⟩⟩

/-- `u = ⋃₀ x`. -/
def isSUnionF {n : ℕ} (x u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll x (isSubsetF (lastVar n) (liftT u)) ⊓
    bdAll u (bdEx (liftT x) ((liftT (lastVar n)).bdMem (lastVar (n + 1))))

lemma isDelta0_isSUnionF {n : ℕ} (x u : Language.set.Term (α ⊕ Fin n)) :
    (isSUnionF x u).IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ (IsDelta0.bdEx _ (IsDelta0.mem _ _)))

lemma realize_isSUnionF_zfSet {n : ℕ} (x u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSUnionF x u).Realize v xs ↔
      u.realize (Sum.elim v xs) = ⋃₀ (x.realize (Sum.elim v xs)) := by
  simp only [isSUnionF, realize_inf, realize_bdAll, realize_isSubsetF_zfSet, realize_bdEx,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨hsub, hmem⟩
    ext z; rw [mem_sUnion]
    exact ⟨hmem z, fun ⟨y, hyx, hzy⟩ ↦ hsub y hyx hzy⟩
  · intro hu; rw [hu]
    exact ⟨fun y hyx z hzy ↦ mem_sUnion.mpr ⟨y, hyx, hzy⟩,
      fun z hz ↦ mem_sUnion.mp hz⟩

/-- `p = a.prod b`. -/
def isCartProdF {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll p
    (bdEx (liftT a)
      (bdEx (liftT (liftT b))
        (isPairF (liftT (lastVar (n + 1))) (lastVar (n + 2))
          (liftT (liftT (lastVar n)))))) ⊓
  bdAll a
    (bdAll (liftT b)
      (isPairMemF (liftT (lastVar n)) (lastVar (n + 1)) (liftT (liftT p))))

lemma isDelta0_isCartProdF {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n)) :
    (isCartProdF a b p).IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _ (IsDelta0.bdEx _ (isDelta0_isPairF _ _ _)))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (isDelta0_isPairMemF _ _ _)))

lemma realize_isCartProdF_zfSet {n : ℕ} (a b p : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isCartProdF a b p).Realize v xs ↔
      p.realize (Sum.elim v xs) =
        (a.realize (Sum.elim v xs)).prod (b.realize (Sum.elim v xs)) := by
  simp only [isCartProdF, realize_inf, realize_bdAll, realize_bdEx, realize_isPairF_zfSet,
    realize_isPairMemF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨h1, h2⟩
    ext z; rw [mem_prod]
    exact ⟨h1 z, fun ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ h2 x hx y hy⟩
  · intro hp; rw [hp]
    exact ⟨fun z hz ↦ mem_prod.mp hz, fun x hx y hy ↦ mem_prod.mpr ⟨x, hx, y, hy, rfl⟩⟩

/-! ### Ordinals, finite ordinals, and `ZFSet.omega` -/

/-- `x` is a von Neumann ordinal (transitive and every element is transitive). -/
def isOrdF {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  bdAll x (isSubsetF (lastVar n) (liftT x)) ⊓
    bdAll x (bdAll (lastVar n) (isSubsetF (lastVar (n + 1)) (liftT (lastVar n))))

lemma isDelta0_isOrdF {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) : (isOrdF x).IsDelta0 :=
  (IsDelta0.bdAll _ (isDelta0_isSubsetF _ _)).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (isDelta0_isSubsetF _ _)))

lemma realize_isOrdF_zfSet {n : ℕ} (x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isOrdF x).Realize v xs ↔ (x.realize (Sum.elim v xs)).IsOrdinal := by
  simp only [isOrdF, realize_inf, realize_bdAll, realize_isSubsetF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  rw [isOrdinal_iff_forall_mem_isTransitive]
  simp only [IsTransitive, subset_def]

/-- `x = (k : Ordinal).toZFSet` for a concrete `k : ℕ`. -/
def isNatLitF : ℕ → ∀ {n : ℕ}, Language.set.Term (α ⊕ Fin n) → Language.set.BoundedFormula α n
  | 0, _, x => isEmptyF x
  | k + 1, n, x => bdEx x (isNatLitF k (lastVar n) ⊓ isSuccF (lastVar n) (liftT x))

lemma isDelta0_isNatLitF (k : ℕ) {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) :
    (isNatLitF k x).IsDelta0 := by
  induction k generalizing n with
  | zero => exact isDelta0_isEmptyF x
  | succ k ih => exact IsDelta0.bdEx _ ((ih _).inf (isDelta0_isSuccF _ _))

lemma realize_isNatLitF_zfSet (k : ℕ) {n : ℕ} (x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isNatLitF k x).Realize v xs ↔
      x.realize (Sum.elim v xs) = ((k : Ordinal.{u}).toZFSet) := by
  induction k generalizing n with
  | zero =>
    simpa [isNatLitF] using realize_isEmptyF_zfSet x v xs
  | succ k ih =>
    simp only [isNatLitF, realize_bdEx, realize_inf, ih, realize_isSuccF_zfSet,
      ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar,
      realize_liftT, Nat.cast_succ, Ordinal.toZFSet_add_one]
    constructor
    · rintro ⟨y, _, rfl, hx⟩; exact hx
    · intro hx; rw [hx]
      exact ⟨(k : Ordinal.{u}).toZFSet, mem_insert_iff.mpr (Or.inl rfl), rfl, rfl⟩

/-- `x` is either empty or a successor `insert w w` of some `w ∈ x`. -/
def isZeroOrSuccF {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isEmptyF x ⊔ bdEx x (isSuccF (lastVar n) (liftT x))

lemma isDelta0_isZeroOrSuccF {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) :
    (isZeroOrSuccF x).IsDelta0 :=
  (isDelta0_isEmptyF x).sup (IsDelta0.bdEx _ (isDelta0_isSuccF _ _))

lemma realize_isZeroOrSuccF_zfSet {n : ℕ} (x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isZeroOrSuccF x).Realize v xs ↔
      x.realize (Sum.elim v xs) = ∅ ∨
        ∃ w ∈ x.realize (Sum.elim v xs), x.realize (Sum.elim v xs) = insert w w := by
  simp only [isZeroOrSuccF, realize_sup, realize_isEmptyF_zfSet, realize_bdEx,
    realize_isSuccF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]

/-- `x ∈ ZFSet.omega` (finite ordinal). -/
def isNatF {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  isOrdF x ⊓ isZeroOrSuccF x ⊓ bdAll x (isZeroOrSuccF (lastVar n))

lemma isDelta0_isNatF {n : ℕ} (x : Language.set.Term (α ⊕ Fin n)) : (isNatF x).IsDelta0 :=
  ((isDelta0_isOrdF x).inf (isDelta0_isZeroOrSuccF x)).inf
    (IsDelta0.bdAll _ (isDelta0_isZeroOrSuccF _))

lemma realize_isNatF_zfSet {n : ℕ} (x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isNatF x).Realize v xs ↔ x.realize (Sum.elim v xs) ∈ (ZFSet.omega : ZFSet.{u}) := by
  simp only [isNatF, realize_inf, realize_isOrdF_zfSet, realize_isZeroOrSuccF_zfSet,
    realize_bdAll, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar]
  let z := x.realize (Sum.elim v xs)
  change ((z.IsOrdinal ∧ (z = ∅ ∨ ∃ w ∈ z, z = insert w w)) ∧
    ∀ y ∈ z, y = ∅ ∨ ∃ w ∈ y, y = insert w w) ↔ z ∈ (ZFSet.omega : ZFSet.{u})
  rw [omega_eq_toZFSet_omega0]
  constructor
  · rintro ⟨⟨hord, hzs⟩, hall⟩
    have hβeq : z.rank.toZFSet = z := hord.toZFSet_rank_eq
    set β := z.rank
    rw [← hβeq] at hzs hall ⊢
    rw [Ordinal.toZFSet_mem_toZFSet_iff]
    by_contra hge
    have hle : (Ordinal.omega0 : Ordinal.{u}) ≤ β := not_lt.mp hge
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hzs
      rcases hzs with h0 | ⟨w, hw, hins⟩
      · exact notMem_empty (0 : Ordinal.{u}).toZFSet
          (h0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)
      · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
        have heq : (Ordinal.omega0 : Ordinal.{u}) = γ + 1 :=
          Ordinal.toZFSet_injective (hins.trans (Ordinal.toZFSet_add_one γ).symm)
        exact (Ordinal.isSuccLimit_omega0.succ_lt hγ).ne
          (by simpa [Order.succ_eq_add_one] using heq.symm)
    · have hom_mem : (Ordinal.omega0 : Ordinal.{u}).toZFSet ∈ β.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      rcases hall _ hom_mem with h0 | ⟨w, hw, hins⟩
      · exact notMem_empty (0 : Ordinal.{u}).toZFSet
          (h0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)
      · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
        have heq : (Ordinal.omega0 : Ordinal.{u}) = γ + 1 :=
          Ordinal.toZFSet_injective (hins.trans (Ordinal.toZFSet_add_one γ).symm)
        exact (Ordinal.isSuccLimit_omega0.succ_lt hγ).ne
          (by simpa [Order.succ_eq_add_one] using heq.symm)
  · intro hz
    obtain ⟨β, hβ, hzβ⟩ := Ordinal.mem_toZFSet_iff.mp hz
    rw [← hzβ]
    have hzs_of_lt : ∀ γ < (Ordinal.omega0 : Ordinal.{u}),
        γ.toZFSet = ∅ ∨ ∃ w ∈ γ.toZFSet, γ.toZFSet = insert w w := by
      intro γ hγ
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hγ
      cases k with
      | zero => exact Or.inl (by simp)
      | succ k =>
        exact Or.inr ⟨(k : Ordinal.{u}).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simp),
          by rw [Nat.cast_succ, Ordinal.toZFSet_add_one]⟩
    refine ⟨⟨isOrdinal_toZFSet β, hzs_of_lt β hβ⟩, fun y hy ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact hzs_of_lt γ (hγ.trans hβ)

/-- `w = ZFSet.omega`. -/
def isOmegaF {n : ℕ} (w : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  isOrdF w ⊓
    bdEx w (isEmptyF (lastVar n)) ⊓
    bdAll w (bdEx (liftT w) (isSuccF (liftT (lastVar n)) (lastVar (n + 1)))) ⊓
    bdAll w (isNatF (lastVar n))

lemma isDelta0_isOmegaF {n : ℕ} (w : Language.set.Term (α ⊕ Fin n)) : (isOmegaF w).IsDelta0 :=
  (((isDelta0_isOrdF w).inf (IsDelta0.bdEx _ (isDelta0_isEmptyF _))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_isSuccF _ _)))).inf
    (IsDelta0.bdAll _ (isDelta0_isNatF _))

lemma realize_isOmegaF_zfSet {n : ℕ} (w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isOmegaF w).Realize v xs ↔ w.realize (Sum.elim v xs) = (ZFSet.omega : ZFSet.{u}) := by
  simp only [isOmegaF, realize_inf, realize_isOrdF_zfSet, realize_bdEx, realize_isEmptyF_zfSet,
    realize_bdAll, realize_isSuccF_zfSet, realize_isNatF_zfSet, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  let z := w.realize (Sum.elim v xs)
  change (((z.IsOrdinal ∧ ∃ e ∈ z, e = ∅) ∧ ∀ a ∈ z, ∃ b ∈ z, b = insert a a) ∧
    ∀ a ∈ z, a ∈ (ZFSet.omega : ZFSet.{u})) ↔ z = (ZFSet.omega : ZFSet.{u})
  constructor
  · rintro ⟨⟨⟨_, ⟨_, hez, rfl⟩⟩, hsucc⟩, hsub⟩
    have hnat : ∀ k : ℕ, (k : Ordinal.{u}).toZFSet ∈ z := by
      intro k
      induction k with
      | zero => simpa using hez
      | succ k ih =>
        obtain ⟨b, hbz, rfl⟩ := hsucc _ ih
        simpa [Nat.cast_succ, Ordinal.toZFSet_add_one] using hbz
    ext a
    refine ⟨fun ha ↦ hsub a ha, fun ha ↦ ?_⟩
    rw [omega_eq_toZFSet_omega0] at ha
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ
    exact hnat k
  · intro hz; rw [hz, omega_eq_toZFSet_omega0]
    refine ⟨⟨⟨isOrdinal_toZFSet _, ⟨∅, ?_, rfl⟩⟩, fun a ha ↦ ?_⟩,
      fun a ha ↦ by simpa [omega_eq_toZFSet_omega0] using ha⟩
    · exact Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      refine ⟨(β + 1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ?_,
        Ordinal.toZFSet_add_one β⟩
      exact Ordinal.isSuccLimit_omega0.succ_lt hβ

/-! ### Functions and relations -/

/-- `f` encodes a total function with domain `d` (`ZFSet.IsFn f d`). -/
def isFnF {n : ℕ} (f d : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  bdAll f
    (bdEx (liftT d)
      (bdExSUnion (liftT (lastVar n))
        (isPairF (liftT (lastVar (n + 1))) (lastVar (n + 2))
          (liftT (liftT (lastVar n)))))) ⊓
  bdAll d
    (bdEx (liftT f)
      (bdExSUnion (lastVar (n + 1))
        (isPairF (liftT (liftT (lastVar n))) (lastVar (n + 2))
          (liftT (lastVar (n + 1)))))) ⊓
  bdAll d
    (bdAll (liftT f)
      (bdAll (liftT (liftT f))
        (bdAllSUnion (liftT (lastVar (n + 1)))
          (bdAllSUnion (liftT (lastVar (n + 2)))
            ((isPairF (liftT (liftT (liftT (liftT (lastVar n)))))
                (liftT (lastVar (n + 3)))
                (liftT (liftT (liftT (lastVar (n + 1))))) ⊓
              isPairF (liftT (liftT (liftT (liftT (lastVar n)))))
                (lastVar (n + 4))
                (liftT (liftT (lastVar (n + 2))))).imp
              ((liftT (lastVar (n + 3))).bdEqual (lastVar (n + 4))))))))

lemma isDelta0_isFnF {n : ℕ} (f d : Language.set.Term (α ⊕ Fin n)) : (isFnF f d).IsDelta0 :=
  ((IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExSUnion _ (isDelta0_isPairF _ _ _)))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExSUnion _ (isDelta0_isPairF _ _ _))))).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (IsDelta0.bdAll _
      (isDelta0_bdAllSUnion _ (isDelta0_bdAllSUnion _
        (((isDelta0_isPairF _ _ _).inf (isDelta0_isPairF _ _ _)).imp (IsDelta0.equal _ _)))))))

lemma realize_isFnF_zfSet {n : ℕ} (f d : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isFnF f d).Realize v xs ↔
      IsFn (f.realize (Sum.elim v xs)) (d.realize (Sum.elim v xs)) := by
  simp only [isFnF, realize_inf, realize_bdAll, realize_bdEx, realize_bdExSUnion_zfSet,
    realize_bdAllSUnion_zfSet, realize_imp, realize_isPairF_zfSet, realize_bdEqual,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, _, hp'⟩ := h1 p hp
      exact ⟨x, hx, y, hp'⟩
    · intro x hx
      obtain ⟨p, hp, y, _, hp'⟩ := h2 x hx
      exact ⟨y, hp' ▸ hp⟩
    · intro x hx y₁ y₂ h₁ h₂
      exact h3 x hx (pair x y₁) h₁ (pair x y₂) h₂ y₁ (mem_sUnion_pair_right x y₁)
        y₂ (mem_sUnion_pair_right x y₂) ⟨rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, rfl⟩ := h1 p hp
      exact ⟨x, hx, y, mem_sUnion_pair_right x y, rfl⟩
    · intro x hx
      obtain ⟨y, hy⟩ := h2 x hx
      exact ⟨pair x y, hy, y, mem_sUnion_pair_right x y, rfl⟩
    · intro x hx p₁ hp₁ p₂ hp₂ y₁ _ y₂ _ ⟨hp1, hp2⟩
      exact h3 x hx y₁ y₂ (hp1 ▸ hp₁) (hp2 ▸ hp₂)

/-- `f` encodes a function from `d` into `c` (`ZFSet.IsMapInto f d c`). -/
def isMapIntoF {n : ℕ} (f d c : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isFnF f d ⊓
    bdAll f
      (bdAll (liftT d)
        (bdAllSUnion (liftT (lastVar n))
          ((isPairF (liftT (lastVar (n + 1))) (lastVar (n + 2))
              (liftT (liftT (lastVar n)))).imp
            ((lastVar (n + 2)).bdMem (liftT (liftT (liftT c)))))))

lemma isDelta0_isMapIntoF {n : ℕ} (f d c : Language.set.Term (α ⊕ Fin n)) :
    (isMapIntoF f d c).IsDelta0 :=
  (isDelta0_isFnF f d).inf
    (IsDelta0.bdAll _ (IsDelta0.bdAll _ (isDelta0_bdAllSUnion _
      ((isDelta0_isPairF _ _ _).imp (IsDelta0.mem _ _)))))

lemma realize_isMapIntoF_zfSet {n : ℕ} (f d c : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isMapIntoF f d c).Realize v xs ↔
      IsMapInto (f.realize (Sum.elim v xs)) (d.realize (Sum.elim v xs))
        (c.realize (Sum.elim v xs)) := by
  simp only [isMapIntoF, realize_inf, realize_isFnF_zfSet, realize_bdAll,
    realize_bdAllSUnion_zfSet, realize_imp, realize_isPairF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨hfn, hval⟩
    exact ⟨hfn, fun x hx y hxy ↦ hval (pair x y) hxy x hx y (mem_sUnion_pair_right x y) rfl⟩
  · rintro ⟨hfn, hval⟩
    exact ⟨hfn, fun p hp x hx y _ hpeq ↦ hval x hx y (hpeq ▸ hp)⟩

/-- `r` encodes a binary relation on `s` (`ZFSet.IsRelOn r s`). -/
def isRelOnF {n : ℕ} (r s : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll r
    (bdEx (liftT s)
      (bdEx (liftT (liftT s))
        (isPairF (liftT (lastVar (n + 1))) (lastVar (n + 2))
          (liftT (liftT (lastVar n))))))

lemma isDelta0_isRelOnF {n : ℕ} (r s : Language.set.Term (α ⊕ Fin n)) :
    (isRelOnF r s).IsDelta0 :=
  IsDelta0.bdAll _ (IsDelta0.bdEx _ (IsDelta0.bdEx _ (isDelta0_isPairF _ _ _)))

lemma realize_isRelOnF_zfSet {n : ℕ} (r s : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isRelOnF r s).Realize v xs ↔
      IsRelOn (r.realize (Sum.elim v xs)) (s.realize (Sum.elim v xs)) := by
  simp only [isRelOnF, realize_bdAll, realize_bdEx, realize_isPairF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  rfl

/-! ### High-level $\Delta_0$ combinators for function values and pairs -/

/-- Bounded existential over function value: `∃ y, pair x y ∈ f ∧ ψ(y)`. -/
def bdExApp {n : ℕ} (f x : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  bdEx f
    (bdExSUnion (lastVar n)
      (isPairF (liftT (liftT x)) (lastVar (n + 1)) (liftT (lastVar n)) ⊓
        ψ.liftAt 1 n))

/-- Bounded universal over function value: `∀ y, pair x y ∈ f → ψ(y)`. -/
def bdAllApp {n : ℕ} (f x : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) : Language.set.BoundedFormula α n :=
  bdAll f
    (bdAllSUnion (lastVar n)
      ((isPairF (liftT (liftT x)) (lastVar (n + 1)) (liftT (lastVar n))).imp
        (ψ.liftAt 1 n)))

lemma isDelta0_bdExApp {n : ℕ} (f x : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : ψ.IsDelta0) :
    (bdExApp f x ψ).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExSUnion _
    ((isDelta0_isPairF _ _ _).inf (hψ.liftAt_of_le (Nat.le_succ n))))

lemma isDelta0_bdAllApp {n : ℕ} (f x : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 1)} (hψ : ψ.IsDelta0) :
    (bdAllApp f x ψ).IsDelta0 :=
  IsDelta0.bdAll _ (isDelta0_bdAllSUnion _
    ((isDelta0_isPairF _ _ _).imp (hψ.liftAt_of_le (Nat.le_succ n))))

lemma realize_bdExApp_zfSet {n : ℕ} (f x : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdExApp f x ψ).Realize v xs ↔
      ∃ y : ZFSet.{u}, pair (x.realize (Sum.elim v xs)) y ∈ f.realize (Sum.elim v xs) ∧
        ψ.Realize v (Fin.snoc xs y) := by
  simp only [bdExApp, realize_bdEx, realize_bdExSUnion_zfSet, realize_inf,
    realize_isPairF_zfSet, realize_liftAt_one_last, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨p, hp, y, _, rfl, hψ⟩
    exact ⟨y, hp, hψ⟩
  · rintro ⟨y, hy, hψ⟩
    exact ⟨pair (x.realize (Sum.elim v xs)) y, hy, y, mem_sUnion_pair_right _ y, rfl, hψ⟩

lemma realize_bdAllApp_zfSet {n : ℕ} (f x : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdAllApp f x ψ).Realize v xs ↔
      ∀ y : ZFSet.{u}, pair (x.realize (Sum.elim v xs)) y ∈ f.realize (Sum.elim v xs) →
        ψ.Realize v (Fin.snoc xs y) := by
  simp only [bdAllApp, realize_bdAll, realize_bdAllSUnion_zfSet, realize_imp,
    realize_isPairF_zfSet, realize_liftAt_one_last, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · intro h y hy
    exact h (pair (x.realize (Sum.elim v xs)) y) hy y (mem_sUnion_pair_right _ y) rfl
  · intro h p hp y _ hp'
    exact h y (hp' ▸ hp)

/-- Bounded existential destructuring a Kuratowski pair: `∃ a b, p = pair a b ∧ ψ(a, b)`. -/
def bdExPair {n : ℕ} (p : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 2)) : Language.set.BoundedFormula α n :=
  bdExSUnion p
    (bdExSUnion (liftT p)
      (isPairF (liftT (lastVar n)) (lastVar (n + 1)) (liftT (liftT p)) ⊓ ψ))

/-- Bounded universal destructuring a Kuratowski pair: `∀ a b, p = pair a b → ψ(a, b)`. -/
def bdAllPair {n : ℕ} (p : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 2)) : Language.set.BoundedFormula α n :=
  bdAllSUnion p
    (bdAllSUnion (liftT p)
      ((isPairF (liftT (lastVar n)) (lastVar (n + 1)) (liftT (liftT p))).imp ψ))

lemma isDelta0_bdExPair {n : ℕ} (p : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 2)} (hψ : ψ.IsDelta0) :
    (bdExPair p ψ).IsDelta0 :=
  isDelta0_bdExSUnion _ (isDelta0_bdExSUnion _ ((isDelta0_isPairF _ _ _).inf hψ))

lemma isDelta0_bdAllPair {n : ℕ} (p : Language.set.Term (α ⊕ Fin n))
    {ψ : Language.set.BoundedFormula α (n + 2)} (hψ : ψ.IsDelta0) :
    (bdAllPair p ψ).IsDelta0 :=
  isDelta0_bdAllSUnion _ (isDelta0_bdAllSUnion _ ((isDelta0_isPairF _ _ _).imp hψ))

lemma realize_bdExPair_zfSet {n : ℕ} (p : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 2))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdExPair p ψ).Realize v xs ↔
      ∃ a b : ZFSet.{u}, p.realize (Sum.elim v xs) = pair a b ∧
        ψ.Realize v (Fin.snoc (Fin.snoc xs a) b) := by
  simp only [bdExPair, realize_bdExSUnion_zfSet, realize_inf, realize_isPairF_zfSet,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨a, _, b, _, hp, hψ⟩
    exact ⟨a, b, hp, hψ⟩
  · rintro ⟨a, b, hp, hψ⟩
    refine ⟨a, ?_, b, ?_, hp, hψ⟩
    · rw [hp]; exact mem_sUnion_pair_left a b
    · rw [hp]; exact mem_sUnion_pair_right a b

lemma realize_bdAllPair_zfSet {n : ℕ} (p : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 2))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (bdAllPair p ψ).Realize v xs ↔
      ∀ a b : ZFSet.{u}, p.realize (Sum.elim v xs) = pair a b →
        ψ.Realize v (Fin.snoc (Fin.snoc xs a) b) := by
  simp only [bdAllPair, realize_bdAllSUnion_zfSet, realize_imp, realize_isPairF_zfSet,
    realize_lastVar, realize_liftT]
  constructor
  · intro h a b hp
    exact h a (hp ▸ mem_sUnion_pair_left a b) b (hp ▸ mem_sUnion_pair_right a b) hp
  · intro h a _ b _ hp
    exact h a b hp

/-- `u = insert (pair k y) s`. -/
def isInsertPairF {n : ℕ} (k y s u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx u
    (isPairF (liftT k) (liftT y) (lastVar n) ⊓
      isInsertF (lastVar n) (liftT s) (liftT u))

lemma isDelta0_isInsertPairF {n : ℕ} (k y s u : Language.set.Term (α ⊕ Fin n)) :
    (isInsertPairF k y s u).IsDelta0 :=
  IsDelta0.bdEx _ ((isDelta0_isPairF _ _ _).inf (isDelta0_isInsertF _ _ _))

lemma realize_isInsertPairF_zfSet {n : ℕ} (k y s u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isInsertPairF k y s u).Realize v xs ↔
      u.realize (Sum.elim v xs) =
        insert (pair (k.realize (Sum.elim v xs)) (y.realize (Sum.elim v xs)))
          (s.realize (Sum.elim v xs)) := by
  simp only [isInsertPairF, realize_bdEx, realize_inf, realize_isPairF_zfSet,
    realize_isInsertF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨p, _, rfl, hu⟩
    exact hu
  · intro hu
    exact ⟨pair _ _, hu ▸ mem_insert_iff.mpr (Or.inl rfl), rfl, hu⟩

/-- `insert (pair k y) s ∈ r`. -/
def isInsertPairMemF {n : ℕ} (k y s r : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx r (isInsertPairF (liftT k) (liftT y) (liftT s) (lastVar n))

lemma isDelta0_isInsertPairMemF {n : ℕ} (k y s r : Language.set.Term (α ⊕ Fin n)) :
    (isInsertPairMemF k y s r).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_isInsertPairF _ _ _ _)

lemma realize_isInsertPairMemF_zfSet {n : ℕ} (k y s r : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isInsertPairMemF k y s r).Realize v xs ↔
      insert (pair (k.realize (Sum.elim v xs)) (y.realize (Sum.elim v xs)))
        (s.realize (Sum.elim v xs)) ∈ r.realize (Sum.elim v xs) := by
  simp only [isInsertPairMemF, realize_bdEx, realize_isInsertPairF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro h; exact ⟨_, h, rfl⟩

/-- `u = ⋃ { y | ∃ x ∈ d, pair x y ∈ f }`. -/
def isSUnionAppF {n : ℕ} (f d u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll u
    (bdEx (liftT d)
      (bdExApp (liftT (liftT f)) (lastVar (n + 1))
        ((liftT (liftT (lastVar n))).bdMem (lastVar (n + 2))))) ⊓
  bdAll d
    (bdAllApp (liftT f) (lastVar n)
      (isSubsetF (lastVar (n + 1)) (liftT (liftT u))))

lemma isDelta0_isSUnionAppF {n : ℕ} (f d u : Language.set.Term (α ⊕ Fin n)) :
    (isSUnionAppF f d u).IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExApp _ _ (IsDelta0.mem _ _)))).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllApp _ _ (isDelta0_isSubsetF _ _)))

lemma realize_isSUnionAppF_zfSet {n : ℕ} (f d u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSUnionAppF f d u).Realize v xs ↔
      ∀ z : ZFSet.{u}, z ∈ u.realize (Sum.elim v xs) ↔
        ∃ x ∈ d.realize (Sum.elim v xs), ∃ y : ZFSet.{u},
          pair x y ∈ f.realize (Sum.elim v xs) ∧ z ∈ y := by
  simp only [isSUnionAppF, realize_inf, realize_bdAll, realize_bdEx, realize_bdExApp_zfSet,
    realize_bdAllApp_zfSet, realize_isSubsetF_zfSet, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨h1, h2⟩ z
    exact ⟨fun hz ↦ h1 z hz, fun ⟨x, hx, y, hxy, hzy⟩ ↦ h2 x hx y hxy hzy⟩
  · intro h
    exact ⟨fun z hz ↦ (h z).mp hz, fun x hx y hxy z hzy ↦ (h z).mpr ⟨x, hx, y, hxy, hzy⟩⟩

end Combinators

end ZFSet

end
