module

public import PaperLib.Combinatorics.Quiver.Subpath
public import PaperLib.Order.UpperLower.NoetherianPoset

import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Outgoing and Incoming Path Posets, Path Ideals, and Left/Right Noetherian Quivers

This module develops the foundational poset and ideal-theoretic notions for left and right
Noetherian and finite quivers over arbitrary universe-polymorphic quivers (`Quiver.{v} V`),
building on `Quiver.Path.toTotalList` and `Order.PosetIdeal` / `Order.IsNoetherianPoset`:

1. **Opposite path reversal (`Quiver.Path.op`, `Quiver.Path.unop`, `Quiver.Path.opEquiv`)**:
   order-reversing path involutions between `V` and `Vᵒᵖ`.
2. **Outgoing and incoming path posets (`Quiver.OutPath V x`, `Quiver.InPath V x`)**: right- and
   left-extension reverse-divisibility partial orders (`PartialOrder`, `OrderTop`), prefix
   characterizations via `toTotalList`, and canonical opposite-quiver order isomorphisms
   (`Quiver.outPathOpOrderIsoInPath`, `Quiver.inPathOpOrderIsoOutPath`).
3. **One-sided path ideals (`Quiver.OutPath.IsLeftPathIdeal`, `Quiver.InPath.IsRightPathIdeal`)**:
   equivalence with nonempty lower sets and canonical order isomorphisms with Birkhoff poset ideals
   (`Quiver.OutPath.leftPathIdealOrderIsoPosetIdeal`,
   `Quiver.InPath.rightPathIdealOrderIsoPosetIdeal`).
4. **Left and right Noetherian and finite quivers (`Quiver.IsLeftNoetherian`,
   `Quiver.IsRightNoetherian`, `Quiver.IsLeftFinite`, `Quiver.IsRightFinite`)**: opposite-quiver
   dualities and the two-sided chain-condition characterization of left and right finiteness.

## Main declarations

* `Quiver.Path.op`, `Quiver.Path.unop`, `Quiver.Path.opEquiv`.
* `Quiver.OutPath`, `Quiver.OutPath.comp`, `Quiver.OutPath.cons`,
  `Quiver.OutPath.le_iff_isPrefix_toTotalList`, `Quiver.OutPath.IsLeftPathIdeal`,
  `Quiver.OutPath.leftPathIdealOrderIsoPosetIdeal`.
* `Quiver.InPath`, `Quiver.InPath.precomp`, `Quiver.InPath.IsRightPathIdeal`,
  `Quiver.InPath.rightPathIdealOrderIsoPosetIdeal`.
* `Quiver.outPathOpOrderIsoInPath`, `Quiver.inPathOpOrderIsoOutPath`.
* `Quiver.IsLeftNoetherian`, `Quiver.IsRightNoetherian`, `Quiver.IsLeftFinite`,
  `Quiver.IsRightFinite`, `Quiver.isRightNoetherian_iff_isLeftNoetherian_op`,
  `Quiver.isRightFinite_iff_isLeftFinite_op`,
  `Quiver.finite_outPath_iff_wellFoundedGT_and_wellFoundedLT_posetIdeal`,
  `Quiver.isLeftFinite_iff_forall_wellFoundedGT_and_wellFoundedLT`,
  `Quiver.isRightFinite_iff_forall_wellFoundedGT_and_wellFoundedLT`.
-/

@[expose] public section

open Opposite Set

universe u v

namespace Quiver

namespace Path

section Opposite

variable {V : Type u} [Quiver.{v} V]

/-- Reverse a directed path `p : Path a b` in `V` into a path `Path (op b) (op a)` in `Vᵒᵖ`. -/
def op {a b : V} : Path a b → Path (Opposite.op b) (Opposite.op a)
  | .nil => .nil
  | .cons p e => e.op.toPath.comp p.op

/-- Reverse a directed path `p : Path a b` in `Vᵒᵖ` back into a path `Path b.unop a.unop` in `V`. -/
def unop {a b : Vᵒᵖ} : Path a b → Path b.unop a.unop
  | .nil => .nil
  | .cons p e => e.unop.toPath.comp p.unop

@[simp, grind =] theorem op_nil (a : V) : (Path.nil : Path a a).op = Path.nil := rfl

@[simp, grind =] theorem op_cons {a b c : V} (p : Path a b) (e : b ⟶ c) :
    (p.cons e).op = e.op.toPath.comp p.op := rfl

@[simp, grind =] theorem op_toPath {a b : V} (e : a ⟶ b) : e.toPath.op = e.op.toPath := by
  change e.op.toPath.comp Path.nil = e.op.toPath; simp

@[simp, grind =] theorem unop_nil (a : Vᵒᵖ) : (Path.nil : Path a a).unop = Path.nil := rfl

@[simp, grind =] theorem unop_cons {a b c : Vᵒᵖ} (p : Path a b) (e : b ⟶ c) :
    (p.cons e).unop = e.unop.toPath.comp p.unop := rfl

@[simp, grind =] theorem unop_toPath {a b : Vᵒᵖ} (e : a ⟶ b) : e.toPath.unop = e.unop.toPath := by
  change e.unop.toPath.comp Path.nil = e.unop.toPath; simp

@[simp, grind =] theorem op_comp {a b c : V} (p : Path a b) (q : Path b c) :
    (p.comp q).op = q.op.comp p.op := by
  induction q with
  | nil => simp
  | cons q' e ih => rw [comp_cons, op_cons, ih, op_cons, comp_assoc]

@[simp, grind =] theorem unop_comp {a b c : Vᵒᵖ} (p : Path a b) (q : Path b c) :
    (p.comp q).unop = q.unop.comp p.unop := by
  induction q with
  | nil => simp
  | cons q' e ih => rw [comp_cons, unop_cons, ih, unop_cons, comp_assoc]

@[simp, grind =] theorem unop_op {a b : V} (p : Path a b) : p.op.unop = p := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]; rfl

@[simp, grind =] theorem op_unop {a b : Vᵒᵖ} (p : Path a b) : p.unop.op = p := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]; rfl

@[simp, grind =] theorem length_op {a b : V} (p : Path a b) : p.op.length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih, Nat.add_comm]

@[simp, grind =] theorem length_unop {a b : Vᵒᵖ} (p : Path a b) : p.unop.length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih, Nat.add_comm]

/-- Canonical bijection between paths `a ⇝ b` in `V` and paths `op b ⇝ op a` in `Vᵒᵖ`. -/
@[simps] def opEquiv (a b : V) : Path a b ≃ Path (Opposite.op b) (Opposite.op a) where
  toFun := Path.op
  invFun := Path.unop
  left_inv := unop_op
  right_inv := op_unop

end Opposite

end Path

/-- Bundled outgoing path starting at a fixed root vertex `x : V`, recording its terminal vertex
`target : V` and underlying path `path : Quiver.Path x target`. -/
@[ext]
structure OutPath (V : Type u) [Quiver.{v} V] (x : V) : Type (max u v) where
  /-- The terminal vertex of the outgoing path. -/
  target : V
  /-- The underlying directed path starting at `x`. -/
  path : Path x target

namespace OutPath

variable {V : Type u} [Quiver.{v} V] {x : V}

/-- Canonical equivalence between `OutPath V x` and `(y : V) × Path x y`. -/
@[simps] def equivSigma (V : Type u) [Quiver.{v} V] (x : V) : OutPath V x ≃ Σ y : V, Path x y where
  toFun p := ⟨p.target, p.path⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extend an outgoing path `p : OutPath V x` on the right by `r : Path p.target z`. -/
def comp (p : OutPath V x) {z : V} (r : Path p.target z) : OutPath V x := ⟨z, p.path.comp r⟩

lemma comp_def (p : OutPath V x) {z : V} (r : Path p.target z) :
    p.comp r = ⟨z, p.path.comp r⟩ := rfl

@[simp, grind =] lemma comp_target (p : OutPath V x) {z : V} (r : Path p.target z) :
    (p.comp r).target = z := rfl

@[simp, grind =] lemma comp_path (p : OutPath V x) {z : V} (r : Path p.target z) :
    (p.comp r).path = p.path.comp r := rfl

@[simp, grind =] lemma comp_nil (p : OutPath V x) : p.comp Path.nil = p := rfl

@[simp, grind =] lemma comp_comp (p : OutPath V x) {y z : V} (r : Path p.target y) (s : Path y z) :
    (p.comp r).comp s = p.comp (r.comp s) := OutPath.ext rfl (heq_of_eq (Path.comp_assoc _ _ _))

/-- Extend an outgoing path `p : OutPath V x` by a single outgoing arrow `e : p.target ⟶ z`. -/
def cons (p : OutPath V x) {z : V} (e : p.target ⟶ z) : OutPath V x := ⟨z, p.path.cons e⟩

lemma cons_def (p : OutPath V x) {z : V} (e : p.target ⟶ z) : p.cons e = ⟨z, p.path.cons e⟩ := rfl

@[simp, grind =] lemma cons_target (p : OutPath V x) {z : V} (e : p.target ⟶ z) :
    (p.cons e).target = z := rfl

@[simp, grind =] lemma cons_path (p : OutPath V x) {z : V} (e : p.target ⟶ z) :
    (p.cons e).path = p.path.cons e := rfl

lemma comp_toPath (p : OutPath V x) {z : V} (e : p.target ⟶ z) : p.comp e.toPath = p.cons e := rfl

@[grind =] lemma toTotalList_cons (p : OutPath V x) {z : V} (e : p.target ⟶ z) :
    (p.cons e).path.toTotalList = p.path.toTotalList ++ [⟨p.target, z, e⟩] :=
  Path.toTotalList_cons p.path e

/-- Two outgoing paths starting at `x` are equal iff their bundled arrow lists agree. -/
theorem ext_of_toTotalList {p q : OutPath V x}
    (h : p.path.toTotalList = q.path.toTotalList) : p = q := by
  obtain ⟨ht, hpq⟩ := Path.eq_and_heq_of_source_eq_of_toTotalList_eq rfl h
  exact OutPath.ext ht hpq

/-- `p ↦ p.path.toTotalList` is injective on `OutPath V x`. -/
theorem toTotalList_injective : Function.Injective (fun p : OutPath V x ↦ p.path.toTotalList) :=
  fun _ _ ↦ ext_of_toTotalList

@[simp, grind =] theorem toTotalList_inj {p q : OutPath V x} :
    p.path.toTotalList = q.path.toTotalList ↔ p = q := toTotalList_injective.eq_iff

/-- Right-extension reverse-divisibility partial order on `OutPath V x`: `p ≤ q` iff `p.path`
extends `q.path` on the right (`p.path = q.path.comp r` for some `r : Path q.target p.target`). -/
instance instPartialOrder : PartialOrder (OutPath V x) where
  le p q := ∃ r : Path q.target p.target, p.path = q.path.comp r
  le_refl p := ⟨Path.nil, rfl⟩
  le_trans _ _ _ := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₂.comp r₁, by rw [hr₁, hr₂, Path.comp_assoc]⟩
  le_antisymm p q := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ by
    have hlen : p.path.length = p.path.length + r₂.length + r₁.length := by
      have := congrArg Path.length hr₁; rw [hr₂, Path.length_comp, Path.length_comp] at this
      exact this
    have hr₁0 : r₁.length = 0 := by omega
    have ht : q.target = p.target := r₁.eq_of_length_zero hr₁0
    cases p; cases q; dsimp at ht hr₁ hr₁0; subst ht
    obtain rfl := r₁.eq_nil_of_length_zero hr₁0; simpa using hr₁

@[grind =] theorem le_iff {p q : OutPath V x} :
    p ≤ q ↔ ∃ r : Path q.target p.target, p.path = q.path.comp r := Iff.rfl

@[simp] theorem comp_le_self (p : OutPath V x) {z : V} (r : Path p.target z) : p.comp r ≤ p :=
  ⟨r, rfl⟩

@[simp] theorem cons_le_self (p : OutPath V x) {z : V} (e : p.target ⟶ z) : p.cons e ≤ p :=
  ⟨e.toPath, rfl⟩

/-- If `p ≤ q` in `OutPath V x`, then `q.path.length ≤ p.path.length`. -/
theorem length_le_of_le {p q : OutPath V x} (h : p ≤ q) : q.path.length ≤ p.path.length := by
  obtain ⟨r, hr⟩ := h; rw [hr, Path.length_comp]; omega

/-- Equal-length comparable elements in `OutPath V x` are equal. -/
theorem eq_of_le_of_length_eq {p q : OutPath V x} (h : p ≤ q)
    (hlen : p.path.length = q.path.length) : p = q := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r.length = 0 := by
    have := congrArg Path.length hr; rw [Path.length_comp, hlen] at this; omega
  have ht : q.target = p.target := r.eq_of_length_zero hr0
  cases p; cases q; dsimp at ht hr hr0; subst ht
  obtain rfl := r.eq_nil_of_length_zero hr0; simpa using hr

/-- Strict inequality `p < q` in `OutPath V x` holds iff `p ≤ q` and
`q.path.length < p.path.length`. -/
theorem lt_iff_le_and_length_lt {p q : OutPath V x} :
    p < q ↔ p ≤ q ∧ q.path.length < p.path.length := by
  rw [lt_iff_le_and_ne]
  refine and_congr_right fun hle ↦ ⟨fun hne ↦ ?_, fun hlt heq ↦ ?_⟩
  · exact Nat.lt_of_le_of_ne (length_le_of_le hle) fun heq ↦
      hne (eq_of_le_of_length_eq hle heq.symm)
  · rw [heq] at hlt; exact Nat.lt_irrefl _ hlt

/-- Strict inequality `p < q` in `OutPath V x` holds iff `p.path = q.path.comp r` for some path `r`
of positive length. -/
theorem lt_iff_exists_pos {p q : OutPath V x} :
    p < q ↔ ∃ r : Path q.target p.target, 0 < r.length ∧ p.path = q.path.comp r := by
  rw [lt_iff_le_and_length_lt]
  refine ⟨fun ⟨⟨r, hr⟩, hlt⟩ ↦ ⟨r, ?_, hr⟩, fun ⟨r, hrpos, hr⟩ ↦ ⟨⟨r, hr⟩, ?_⟩⟩
  · rw [hr, Path.length_comp] at hlt; omega
  · rw [hr, Path.length_comp]; omega

@[simp] theorem cons_lt_self (p : OutPath V x) {z : V} (e : p.target ⟶ z) : p.cons e < p :=
  lt_iff_exists_pos.mpr ⟨e.toPath, by simp, rfl⟩

/-- `p ≤ q` in `OutPath V x` holds iff `q.path.toTotalList` is a prefix of `p.path.toTotalList`. -/
theorem le_iff_isPrefix_toTotalList {p q : OutPath V x} :
    p ≤ q ↔ q.path.toTotalList <+: p.path.toTotalList := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.toTotalList, by rw [hr, Path.toTotalList_comp]⟩, fun ⟨l, hl⟩ ↦ ?_⟩
  have hlen : q.path.length ≤ p.path.length := by
    have := congrArg List.length hl
    simp only [List.length_append, Path.length_toTotalList] at this; omega
  obtain ⟨v, p₁, r, hp, hp₁len⟩ := p.path.exists_eq_comp_of_le_length hlen
  have hl' : q.path.toTotalList ++ l = p₁.toTotalList ++ r.toTotalList := by
    rwa [hp, Path.toTotalList_comp] at hl
  have heq : q = ⟨v, p₁⟩ := ext_of_toTotalList (List.append_inj_left hl' (by simp [hp₁len]))
  rcases q with ⟨qt, qp⟩; obtain ⟨rfl, hqp⟩ := OutPath.mk.inj heq
  obtain rfl : qp = p₁ := eq_of_heq hqp; exact ⟨r, hp⟩

/-- Two outgoing paths `q₁, q₂` above a common `p` (`p ≤ q₁`, `p ≤ q₂`) are comparable by length. -/
theorem le_of_ge_of_ge_of_length_le {p q₁ q₂ : OutPath V x} (h₁ : p ≤ q₁) (h₂ : p ≤ q₂)
    (hlen : q₁.path.length ≤ q₂.path.length) : q₂ ≤ q₁ := by
  rw [le_iff_isPrefix_toTotalList] at h₁ h₂ ⊢
  rcases h₁ with ⟨t₁, ht₁⟩; rcases h₂ with ⟨t₂, ht₂⟩
  have hlen' : q₁.path.toTotalList.length ≤ q₂.path.toTotalList.length := by simpa using hlen
  have htake := congrArg (List.take q₁.path.toTotalList.length) (ht₁.trans ht₂.symm)
  rw [List.take_left, List.take_append_of_le_length hlen'] at htake
  rw [htake]; exact List.take_prefix _ _

/-- The stationary outgoing path `⟨x, Path.nil⟩` is the greatest element `⊤` of `OutPath V x`. -/
instance instOrderTop : OrderTop (OutPath V x) where
  top := ⟨x, Path.nil⟩
  le_top p := ⟨p.path, (Path.nil_comp p.path).symm⟩

lemma top_def : (⊤ : OutPath V x) = ⟨x, Path.nil⟩ := rfl

@[simp, grind =] lemma top_target : (⊤ : OutPath V x).target = x := rfl

@[simp, grind =] lemma top_path : (⊤ : OutPath V x).path = Path.nil := rfl

@[simp] theorem eq_top_iff_length_eq_zero {p : OutPath V x} : p = ⊤ ↔ p.path.length = 0 := by
  refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  rcases p with ⟨y, path⟩; obtain rfl := path.eq_of_length_zero h
  obtain rfl := path.eq_nil_of_length_zero h; rfl

/-- A subset `I ⊆ OutPath V x` is a *left path ideal* starting at `x` if `I` is nonempty and closed
under right path composition `p ∈ I → p.comp r ∈ I`. -/
def IsLeftPathIdeal (I : Set (OutPath V x)) : Prop :=
  I.Nonempty ∧ ∀ ⦃p : OutPath V x⦄, p ∈ I → ∀ {z : V} (r : Path p.target z), p.comp r ∈ I

lemma isLeftPathIdeal_def (I : Set (OutPath V x)) :
    IsLeftPathIdeal I =
      (I.Nonempty ∧ ∀ ⦃p : OutPath V x⦄, p ∈ I → ∀ {z : V} (r : Path p.target z), p.comp r ∈ I) :=
  rfl

@[simp, grind =] theorem isLeftPathIdeal_iff {I : Set (OutPath V x)} :
    IsLeftPathIdeal I ↔
      I.Nonempty ∧ ∀ ⦃p : OutPath V x⦄, p ∈ I → ∀ {z : V} (r : Path p.target z), p.comp r ∈ I :=
  Iff.rfl

/-- `I ⊆ OutPath V x` is a left path ideal iff `I` is a nonempty lower set in `OutPath V x`. -/
theorem isLeftPathIdeal_iff_nonempty_and_isLowerSet {I : Set (OutPath V x)} :
    IsLeftPathIdeal I ↔ I.Nonempty ∧ IsLowerSet I := by
  refine and_congr_right fun _ ↦ ⟨fun h q p hpq hq ↦ ?_, fun h p hp z r ↦ h (comp_le_self p r) hp⟩
  obtain ⟨r, hr⟩ := hpq
  have hp : p = q.comp r := OutPath.ext rfl (heq_of_eq hr)
  rw [hp]; exact h hq r

/-- Every `Order.PosetIdeal (OutPath V x)` is closed under right path composition `p.comp r`. -/
theorem mem_posetIdeal_comp (I : Order.PosetIdeal (OutPath V x)) {p : OutPath V x} (hp : p ∈ I)
    {z : V} (r : Path p.target z) : p.comp r ∈ I :=
  I.mem_of_le (comp_le_self p r) hp

/-- Canonical order isomorphism between bundled left path ideals in `OutPath V x` and Birkhoff
poset ideals `Order.PosetIdeal (OutPath V x)`. -/
@[simps] def leftPathIdealOrderIsoPosetIdeal (V : Type u) [Quiver.{v} V] (x : V) :
    {I : Set (OutPath V x) // IsLeftPathIdeal I} ≃o Order.PosetIdeal (OutPath V x) where
  toFun I := Order.PosetIdeal.ofSet I.val
    (isLeftPathIdeal_iff_nonempty_and_isLowerSet.mp I.property).2
    (isLeftPathIdeal_iff_nonempty_and_isLowerSet.mp I.property).1
  invFun I := ⟨I, isLeftPathIdeal_iff_nonempty_and_isLowerSet.mpr ⟨I.nonempty, I.isLowerSet⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end OutPath

/-- Bundled incoming path terminating at a fixed vertex `x : V`, recording its initial vertex
`source : V` and underlying path `path : Quiver.Path source x`. -/
@[ext]
structure InPath (V : Type u) [Quiver.{v} V] (x : V) : Type (max u v) where
  /-- The initial vertex of the incoming path. -/
  source : V
  /-- The underlying directed path terminating at `x`. -/
  path : Path source x

namespace InPath

variable {V : Type u} [Quiver.{v} V] {x : V}

/-- Canonical equivalence between `InPath V x` and `(y : V) × Path y x`. -/
@[simps] def equivSigma (V : Type u) [Quiver.{v} V] (x : V) : InPath V x ≃ Σ y : V, Path y x where
  toFun p := ⟨p.source, p.path⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extend an incoming path `p : InPath V x` on the left by `r : Path z p.source`. -/
def precomp (p : InPath V x) {z : V} (r : Path z p.source) : InPath V x := ⟨z, r.comp p.path⟩

lemma precomp_def (p : InPath V x) {z : V} (r : Path z p.source) :
    p.precomp r = ⟨z, r.comp p.path⟩ := rfl

@[simp, grind =] lemma precomp_source (p : InPath V x) {z : V} (r : Path z p.source) :
    (p.precomp r).source = z := rfl

@[simp, grind =] lemma precomp_path (p : InPath V x) {z : V} (r : Path z p.source) :
    (p.precomp r).path = r.comp p.path := rfl

/-- Left-extension reverse-divisibility partial order on `InPath V x`: `p ≤ q` iff
`p.path = r.comp q.path` for some `r : Path p.source q.source`. -/
instance instPartialOrder : PartialOrder (InPath V x) where
  le p q := ∃ r : Path p.source q.source, p.path = r.comp q.path
  le_refl p := ⟨Path.nil, (Path.nil_comp p.path).symm⟩
  le_trans _ _ _ := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁.comp r₂, by rw [hr₁, hr₂, Path.comp_assoc]⟩
  le_antisymm p q := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ by
    have hlen : p.path.length = r₁.length + (r₂.length + p.path.length) := by
      have := congrArg Path.length hr₁; rw [hr₂, Path.length_comp, Path.length_comp] at this
      exact this
    have hr₁0 : r₁.length = 0 := by omega
    have hs : p.source = q.source := r₁.eq_of_length_zero hr₁0
    cases p; cases q; dsimp at hs hr₁ hr₁0; subst hs
    obtain rfl := r₁.eq_nil_of_length_zero hr₁0; simpa using hr₁

@[grind =] theorem le_iff {p q : InPath V x} :
    p ≤ q ↔ ∃ r : Path p.source q.source, p.path = r.comp q.path := Iff.rfl

@[simp] theorem precomp_le_self (p : InPath V x) {z : V} (r : Path z p.source) :
    p.precomp r ≤ p := ⟨r, rfl⟩

/-- The stationary incoming path `⟨x, Path.nil⟩` is the greatest element `⊤` of `InPath V x`. -/
instance instOrderTop : OrderTop (InPath V x) where
  top := ⟨x, Path.nil⟩
  le_top p := ⟨p.path, (Path.comp_nil p.path).symm⟩

lemma top_def : (⊤ : InPath V x) = ⟨x, Path.nil⟩ := rfl

@[simp, grind =] lemma top_source : (⊤ : InPath V x).source = x := rfl

@[simp, grind =] lemma top_path : (⊤ : InPath V x).path = Path.nil := rfl

/-- A subset `I ⊆ InPath V x` is a *right path ideal* terminating at `x` if `I` is nonempty and
closed under left path precomposition `p ∈ I → p.precomp r ∈ I`. -/
def IsRightPathIdeal (I : Set (InPath V x)) : Prop :=
  I.Nonempty ∧ ∀ ⦃p : InPath V x⦄, p ∈ I → ∀ {z : V} (r : Path z p.source), p.precomp r ∈ I

lemma isRightPathIdeal_def (I : Set (InPath V x)) :
    IsRightPathIdeal I =
      (I.Nonempty ∧ ∀ ⦃p : InPath V x⦄, p ∈ I → ∀ {z : V} (r : Path z p.source), p.precomp r ∈ I) :=
  rfl

@[simp, grind =] theorem isRightPathIdeal_iff {I : Set (InPath V x)} :
    IsRightPathIdeal I ↔
      I.Nonempty ∧ ∀ ⦃p : InPath V x⦄, p ∈ I → ∀ {z : V} (r : Path z p.source), p.precomp r ∈ I :=
  Iff.rfl

/-- `I ⊆ InPath V x` is a right path ideal iff `I` is a nonempty lower set in `InPath V x`. -/
theorem isRightPathIdeal_iff_nonempty_and_isLowerSet {I : Set (InPath V x)} :
    IsRightPathIdeal I ↔ I.Nonempty ∧ IsLowerSet I := by
  refine and_congr_right fun _ ↦
    ⟨fun h q p hpq hq ↦ ?_, fun h p hp z r ↦ h (precomp_le_self p r) hp⟩
  obtain ⟨r, hr⟩ := hpq
  have hp : p = q.precomp r := InPath.ext rfl (heq_of_eq hr)
  rw [hp]; exact h hq r

/-- Canonical order isomorphism between bundled right path ideals in `InPath V x` and Birkhoff
poset ideals `Order.PosetIdeal (InPath V x)`. -/
@[simps] def rightPathIdealOrderIsoPosetIdeal (V : Type u) [Quiver.{v} V] (x : V) :
    {I : Set (InPath V x) // IsRightPathIdeal I} ≃o Order.PosetIdeal (InPath V x) where
  toFun I := Order.PosetIdeal.ofSet I.val
    (isRightPathIdeal_iff_nonempty_and_isLowerSet.mp I.property).2
    (isRightPathIdeal_iff_nonempty_and_isLowerSet.mp I.property).1
  invFun I := ⟨I, isRightPathIdeal_iff_nonempty_and_isLowerSet.mpr ⟨I.nonempty, I.isLowerSet⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end InPath

/-- Canonical order isomorphism `OutPath Vᵒᵖ (Opposite.op x) ≃o InPath V x` induced by opposite
path reversal. -/
@[simps] def outPathOpOrderIsoInPath {V : Type u} [Quiver.{v} V] (x : V) :
    OutPath Vᵒᵖ (Opposite.op x) ≃o InPath V x where
  toFun p := ⟨p.target.unop, p.path.unop⟩
  invFun q := ⟨Opposite.op q.source, q.path.op⟩
  left_inv p := by cases p; simp
  right_inv q := by cases q; simp
  map_rel_iff' {p₁ p₂} := by
    constructor <;> rintro ⟨r, hr⟩
    · exact ⟨r.op, by simpa using congrArg Path.op hr⟩
    · exact ⟨r.unop, by simpa using congrArg Path.unop hr⟩

/-- Dual canonical order isomorphism `InPath Vᵒᵖ (Opposite.op x) ≃o OutPath V x`. -/
@[simps] def inPathOpOrderIsoOutPath {V : Type u} [Quiver.{v} V] (x : V) :
    InPath Vᵒᵖ (Opposite.op x) ≃o OutPath V x where
  toFun p := ⟨p.source.unop, p.path.unop⟩
  invFun q := ⟨Opposite.op q.target, q.path.op⟩
  left_inv p := by cases p; simp
  right_inv q := by cases q; simp
  map_rel_iff' {p₁ p₂} := by
    constructor <;> rintro ⟨r, hr⟩
    · exact ⟨r.op, by simpa using congrArg Path.op hr⟩
    · exact ⟨r.unop, by simpa using congrArg Path.unop hr⟩

section LeftRightNoetherian

variable {V : Type u} [Quiver.{v} V]

/-- A quiver `V` is *left Noetherian* if `Order.IsNoetherianPoset (OutPath V x)` holds for every
vertex `x : V`. -/
def IsLeftNoetherian (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ x : V, Order.IsNoetherianPoset (OutPath V x)

lemma isLeftNoetherian_def (V : Type u) [Quiver.{v} V] :
    IsLeftNoetherian V = ∀ x : V, Order.IsNoetherianPoset (OutPath V x) := rfl

@[simp, grind =] theorem isLeftNoetherian_iff :
    IsLeftNoetherian V ↔ ∀ x : V, Order.IsNoetherianPoset (OutPath V x) := Iff.rfl

/-- Extract `Order.IsNoetherianPoset (OutPath V x)` at a vertex `x` from `IsLeftNoetherian V`. -/
theorem IsLeftNoetherian.isNoetherianPoset (h : IsLeftNoetherian V) (x : V) :
    Order.IsNoetherianPoset (OutPath V x) := h x

/-- A quiver `V` is *right Noetherian* if `Order.IsNoetherianPoset (InPath V x)` holds for every
vertex `x : V`. -/
def IsRightNoetherian (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ x : V, Order.IsNoetherianPoset (InPath V x)

lemma isRightNoetherian_def (V : Type u) [Quiver.{v} V] :
    IsRightNoetherian V = ∀ x : V, Order.IsNoetherianPoset (InPath V x) := rfl

@[simp, grind =] theorem isRightNoetherian_iff :
    IsRightNoetherian V ↔ ∀ x : V, Order.IsNoetherianPoset (InPath V x) := Iff.rfl

/-- Extract `Order.IsNoetherianPoset (InPath V x)` at a vertex `x` from `IsRightNoetherian V`. -/
theorem IsRightNoetherian.isNoetherianPoset (h : IsRightNoetherian V) (x : V) :
    Order.IsNoetherianPoset (InPath V x) := h x

/-- A quiver `V` is *left finite* if `OutPath V x` is finite for every vertex `x : V`. -/
def IsLeftFinite (V : Type u) [Quiver.{v} V] : Prop := ∀ x : V, Finite (OutPath V x)

lemma isLeftFinite_def (V : Type u) [Quiver.{v} V] :
    IsLeftFinite V = ∀ x : V, Finite (OutPath V x) := rfl

@[simp, grind =] theorem isLeftFinite_iff :
    IsLeftFinite V ↔ ∀ x : V, Finite (OutPath V x) := Iff.rfl

/-- A quiver `V` is *right finite* if `InPath V x` is finite for every vertex `x : V`. -/
def IsRightFinite (V : Type u) [Quiver.{v} V] : Prop := ∀ x : V, Finite (InPath V x)

lemma isRightFinite_def (V : Type u) [Quiver.{v} V] :
    IsRightFinite V = ∀ x : V, Finite (InPath V x) := rfl

@[simp, grind =] theorem isRightFinite_iff :
    IsRightFinite V ↔ ∀ x : V, Finite (InPath V x) := Iff.rfl

/-- Every left finite quiver is left Noetherian. -/
theorem IsLeftFinite.isLeftNoetherian (h : IsLeftFinite V) : IsLeftNoetherian V :=
  fun x ↦ @Order.IsNoetherianPoset.of_finite (OutPath V x) _ (h x)

/-- Every right finite quiver is right Noetherian. -/
theorem IsRightFinite.isRightNoetherian (h : IsRightFinite V) : IsRightNoetherian V :=
  fun x ↦ @Order.IsNoetherianPoset.of_finite (InPath V x) _ (h x)

/-- Opposite-quiver duality: `V` is right Noetherian if and only if `Vᵒᵖ` is left Noetherian. -/
theorem isRightNoetherian_iff_isLeftNoetherian_op :
    IsRightNoetherian V ↔ IsLeftNoetherian Vᵒᵖ := by
  simp only [isRightNoetherian_iff, isLeftNoetherian_iff]
  exact ⟨fun h x ↦ (outPathOpOrderIsoInPath x.unop).isNoetherianPoset_iff.mpr (h x.unop),
    fun h x ↦ (outPathOpOrderIsoInPath x).isNoetherianPoset_iff.mp (h _)⟩

/-- Opposite-quiver duality: `Vᵒᵖ` is right Noetherian if and only if `V` is left Noetherian. -/
theorem isRightNoetherian_op_iff_isLeftNoetherian :
    IsRightNoetherian Vᵒᵖ ↔ IsLeftNoetherian V := by
  simp only [isRightNoetherian_iff, isLeftNoetherian_iff]
  exact ⟨fun h x ↦ (inPathOpOrderIsoOutPath x).isNoetherianPoset_iff.mp (h _),
    fun h x ↦ (inPathOpOrderIsoOutPath x.unop).isNoetherianPoset_iff.mpr (h x.unop)⟩

/-- Opposite-quiver duality: `V` is right finite if and only if `Vᵒᵖ` is left finite. -/
theorem isRightFinite_iff_isLeftFinite_op : IsRightFinite V ↔ IsLeftFinite Vᵒᵖ := by
  simp only [isRightFinite_iff, isLeftFinite_iff]
  exact ⟨fun h x ↦ @Finite.of_equiv _ _ (h x.unop) (outPathOpOrderIsoInPath x.unop).symm.toEquiv,
    fun h x ↦ @Finite.of_equiv _ _ (h (Opposite.op x)) (outPathOpOrderIsoInPath x).toEquiv⟩

/-- Opposite-quiver duality: `Vᵒᵖ` is right finite if and only if `V` is left finite. -/
theorem isRightFinite_op_iff_isLeftFinite : IsRightFinite Vᵒᵖ ↔ IsLeftFinite V := by
  simp only [isRightFinite_iff, isLeftFinite_iff]
  exact ⟨fun h x ↦ @Finite.of_equiv _ _ (h (Opposite.op x)) (inPathOpOrderIsoOutPath x).toEquiv,
    fun h x ↦ @Finite.of_equiv _ _ (h x.unop) (inPathOpOrderIsoOutPath x.unop).symm.toEquiv⟩

/-- At any vertex `x : V`, `OutPath V x` is finite if and only if both ascending and descending
chain conditions hold on Birkhoff poset ideals `Order.PosetIdeal (OutPath V x)`. -/
theorem finite_outPath_iff_wellFoundedGT_and_wellFoundedLT_posetIdeal {x : V} :
    Finite (OutPath V x) ↔
      WellFoundedGT (Order.PosetIdeal (OutPath V x)) ∧
        WellFoundedLT (Order.PosetIdeal (OutPath V x)) :=
  Order.PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite.symm

/-- `V` is left finite if and only if for every vertex `x : V`, both ascending and descending chain
conditions hold on `Order.PosetIdeal (OutPath V x)`. -/
theorem isLeftFinite_iff_forall_wellFoundedGT_and_wellFoundedLT :
    IsLeftFinite V ↔
      ∀ x : V, WellFoundedGT (Order.PosetIdeal (OutPath V x)) ∧
        WellFoundedLT (Order.PosetIdeal (OutPath V x)) :=
  forall_congr' fun _ ↦ finite_outPath_iff_wellFoundedGT_and_wellFoundedLT_posetIdeal

/-- `V` is right finite if and only if for every vertex `x : V`, both ascending and descending chain
conditions hold on `Order.PosetIdeal (InPath V x)`. -/
theorem isRightFinite_iff_forall_wellFoundedGT_and_wellFoundedLT :
    IsRightFinite V ↔
      ∀ x : V, WellFoundedGT (Order.PosetIdeal (InPath V x)) ∧
        WellFoundedLT (Order.PosetIdeal (InPath V x)) :=
  forall_congr' fun _ ↦ Order.PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite.symm

end LeftRightNoetherian

end Quiver
