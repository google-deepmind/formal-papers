module

public import Mathlib.Combinatorics.Quiver.Subquiver
public import TauCeti.Combinatorics.Quiver.LoopPower
public import TauCeti.Combinatorics.Quiver.TotalPath

import Mathlib.Basic.Finite.Prod
import Mathlib.Combinatorics.Quiver.Path.Vertices
import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Levi Equidivisibility, the Subpath Poset, Arrow Avoidance, and Path Overlaps

This module develops cancellation, divisibility, arrow avoidance, and overlap combinatorics for
directed paths in an arbitrary quiver `V` on `Quiver.Path`, `WideSubquiver`, and
`TauCeti.Quiver.TotalPath`. `Quiver.Path.toTotalList` maps `p : Path a b` to its ordered list of
bundled arrows in `List (Quiver.Total V)`, determining any `TotalPath V` together with either
endpoint (and alone when length is positive). We prove Levi's equidivisibility theorem, two-sided
cancellation for `mul?`, the prefix/suffix/subpath partial orders and reversal dualities, the prime
property of length-one paths, the arrow-avoiding wide subquiver bijection, and common-extension
overlap characterizations with finiteness, propagation, and nontrivial two-vertex witnesses.

## Main declarations

* `Quiver.Path.toTotalList`, `Quiver.Path.levi`: bundled arrow sequence and Levi equidivisibility.
* `TauCeti.Quiver.TotalPath.nil`, `TauCeti.Quiver.TotalPath.ofHom`,
  `TauCeti.Quiver.TotalPath.toTotalList`, `TauCeti.Quiver.TotalPath.levi_right`,
  `TauCeti.Quiver.TotalPath.levi_left`: constructors, extensionality, cancellation, and Levi's
  equidivisibility theorem on `TotalPath V`.
* `TauCeti.Quiver.TotalPath.IsPrefix`, `TauCeti.Quiver.TotalPath.IsSuffix`,
  `TauCeti.Quiver.TotalPath.IsSubpath`, `TauCeti.Quiver.TotalPath.IsProperSubpath`: subpath partial
  orders, infix characterization, and reversal bridges.
* `TauCeti.Quiver.TotalPath.ContainsArrow`, `TauCeti.Quiver.TotalPath.AvoidsArrow`,
  `TauCeti.Quiver.TotalPath.avoidArrowSubquiver`,
  `TauCeti.Quiver.TotalPath.avoidArrowTotalPathEquiv`: prime single-arrow divisibility, loop-power
  arrow containment, and arrow-avoiding wide subquiver equivalence.
* `TauCeti.Quiver.TotalPath.Overlaps`, `TauCeti.Quiver.TotalPath.HasCommonExtension`,
  `TauCeti.Quiver.TotalPath.IsOverlapWitness`,
  `TauCeti.Quiver.TotalPath.finite_setOf_isOverlapWitness`,
  `TauCeti.Quiver.TotalPath.TwoVertexQuiver`: overlap characterizations, finiteness, propagation,
  and nontrivial two-vertex witnesses.

## References

* Henning Krause, *Locally noetherian quiver representations*, arXiv:2408.05405 (2024) (source
  licensed under CC BY 4.0).
-/

public section

universe u v

namespace Quiver.Path

variable {V : Type u} [Quiver.{v} V]

/-- Ordered list of bundled arrows in `Quiver.Total V` traversed from left to right along `p`. -/
def toTotalList {a b : V} : Path a b → List (Quiver.Total V)
  | nil => []
  | cons p e => p.toTotalList ++ [⟨_, _, e⟩]

/-- Structural unfolding equation for `Quiver.Path.toTotalList`. -/
theorem toTotalList_def {a b : V} (p : Path a b) :
    p.toTotalList = match p with | nil => [] | cons q e => q.toTotalList ++ [⟨_, _, e⟩] := by
  cases p <;> rfl

/-- The bundled arrow list of `Path.nil` is empty. -/
@[simp, grind =] theorem toTotalList_nil {a : V} : (nil : Path a a).toTotalList = [] := (rfl)

/-- Appending an arrow `e` to `p` appends `⟨b, c, e⟩` to `p.toTotalList`. -/
@[simp, grind =] theorem toTotalList_cons {a b c : V} (p : Path a b) (e : b ⟶ c) :
    (p.cons e).toTotalList = p.toTotalList ++ [⟨b, c, e⟩] := (rfl)

/-- The bundled arrow list of a single arrow `e.toPath` is `[⟨a, b, e⟩]`. -/
@[simp, grind =] theorem toTotalList_toPath {a b : V} (e : a ⟶ b) :
    e.toPath.toTotalList = [⟨a, b, e⟩] := (rfl)

/-- Diagrammatic concatenation of paths maps to list concatenation under `toTotalList`. -/
@[simp, grind =] theorem toTotalList_comp {a b c : V} (p : Path a b) :
    (q : Path b c) → (p.comp q).toTotalList = p.toTotalList ++ q.toTotalList
  | nil => by simp
  | cons q e => by simp [toTotalList_comp p q, List.append_assoc]

/-- The number of bundled arrows in `p.toTotalList` equals `p.length`. -/
@[simp, grind =] theorem length_toTotalList {a b : V} :
    (p : Path a b) → p.toTotalList.length = p.length
  | nil => rfl
  | cons p e => by simp [length_toTotalList p]

/-- The bundled arrow list of `p : Path a b` is empty if and only if `a = b` and `p` is `nil`. -/
theorem toTotalList_eq_nil_iff {a b : V} {p : Path a b} :
    p.toTotalList = [] ↔ a = b ∧ HEq p (nil : Path a a) := by
  cases p with
  | nil => simp
  | cons p e =>
    simp only [toTotalList_cons, List.append_eq_nil_iff, List.cons_ne_self, and_false, false_iff]
    rintro ⟨rfl, h⟩; exact cons_ne_nil p e (eq_of_heq h)

/-- A closed path `p : Path a a` has empty arrow list iff `p = Path.nil`. -/
@[simp, grind =] theorem toTotalList_eq_nil_iff_eq_nil {a : V} {p : Path a a} :
    p.toTotalList = [] ↔ p = nil := by simp [toTotalList_eq_nil_iff]

private theorem map_right_getLast?_toTotalList {a b : V} {p : Path a b} (hp : 0 < p.length) :
    p.toTotalList.getLast?.map Total.right = some b := by
  cases p with | nil => simp at hp | cons p' e => simp

/-- Two paths with equal target vertices and equal arrow lists have equal sources and are equal. -/
theorem eq_and_heq_of_target_eq_of_toTotalList_eq {a b a' b' : V} {p : Path a b} {q : Path a' b'}
    (hb : b = b') (h : p.toTotalList = q.toTotalList) : a = a' ∧ HEq p q := by
  induction p generalizing b' q with
  | nil => subst hb; obtain ⟨rfl, hq⟩ := toTotalList_eq_nil_iff.mp h.symm; exact ⟨rfl, hq.symm⟩
  | cons p' e ih =>
    have hq_ne : q.length ≠ 0 := by
      have hlen := congrArg List.length h
      simp only [toTotalList_cons, List.length_append, List.length_singleton, length_toTotalList]
        at hlen; omega
    obtain ⟨u', q', e', hq_eq⟩ := (length_ne_zero_iff_eq_cons q).mp hq_ne
    rw [hq_eq, toTotalList_cons, toTotalList_cons] at h
    obtain ⟨hlist, hlast⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true, Total.mk.injEq] at hlast
    obtain ⟨hu, -, he⟩ := hlast
    obtain ⟨ha, hpq⟩ := ih hu hlist
    rw [hq_eq]; clear h hlist hq_ne hq_eq ih
    obtain rfl := ha; obtain rfl := hu; obtain rfl := hb
    obtain rfl := eq_of_heq hpq; obtain rfl := eq_of_heq he; exact ⟨rfl, .rfl⟩

/-- Any path of positive length is uniquely determined (including endpoints) by `toTotalList`. -/
theorem eq_and_heq_of_length_pos_of_toTotalList_eq {a b a' b' : V} {p : Path a b} {q : Path a' b'}
    (hp : 0 < p.length) (h : p.toTotalList = q.toTotalList) : a = a' ∧ b = b' ∧ HEq p q := by
  have hq : 0 < q.length := by
    have hlen := congrArg List.length h; simp only [length_toTotalList] at hlen; omega
  have hb : b = b' := Option.some.inj <|
    (map_right_getLast?_toTotalList hp).symm.trans <|
      (congrArg (fun l ↦ l.getLast?.map Total.right) h).trans (map_right_getLast?_toTotalList hq)
  obtain ⟨ha, hpq⟩ := eq_and_heq_of_target_eq_of_toTotalList_eq hb h
  exact ⟨ha, hb, hpq⟩

/-- Two paths with equal source vertices and equal arrow lists have equal targets and are equal. -/
theorem eq_and_heq_of_source_eq_of_toTotalList_eq {a b a' b' : V} {p : Path a b} {q : Path a' b'}
    (ha : a = a') (h : p.toTotalList = q.toTotalList) : b = b' ∧ HEq p q := by
  cases p with
  | nil => subst ha; obtain ⟨rfl, hq⟩ := toTotalList_eq_nil_iff.mp h.symm; exact ⟨rfl, hq.symm⟩
  | cons p' e =>
    obtain ⟨-, rfl, hpq⟩ := eq_and_heq_of_length_pos_of_toTotalList_eq (by simp) h
    exact ⟨rfl, hpq⟩

/-- At fixed source and target vertices, `Quiver.Path.toTotalList` is injective. -/
theorem toTotalList_injective (a b : V) :
    Function.Injective (toTotalList : Path a b → List (Quiver.Total V)) :=
  fun p q h ↦ eq_of_heq (eq_and_heq_of_source_eq_of_toTotalList_eq (p := p) (q := q) rfl h).2

/-- Two paths with the same endpoints have equal arrow lists iff they are equal. -/
@[simp, grind =] theorem toTotalList_inj {a b : V} {p q : Path a b} :
    p.toTotalList = q.toTotalList ↔ p = q := (toTotalList_injective a b).eq_iff

private theorem exists_comp_of_append_eq_toTotalList {a b : V} {p : Path a b}
    {l₁ l₂ : List (Quiver.Total V)} (h : l₁ ++ l₂ = p.toTotalList) :
    ∃ (c : V) (p₁ : Path a c) (p₂ : Path c b),
      p = p₁.comp p₂ ∧ p₁.toTotalList = l₁ ∧ p₂.toTotalList = l₂ := by
  have hle : l₁.length ≤ p.length := by
    have hlen := congrArg List.length h
    simp only [List.length_append, length_toTotalList] at hlen; omega
  obtain ⟨c, p₁, p₂, rfl, hp₁⟩ := p.exists_eq_comp_of_le_length hle
  rw [toTotalList_comp] at h
  obtain ⟨hl₁, hl₂⟩ := List.append_inj h (by simp [hp₁])
  exact ⟨c, p₁, p₂, rfl, hl₁.symm, hl₂.symm⟩

private theorem mem_toTotalList_loopPow_iff {a : V} {p : Path a a} {m : ℕ} (hm : 0 < m)
    {α : Quiver.Total V} : α ∈ (p.loopPow m).toTotalList ↔ α ∈ p.toTotalList := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction k with
  | zero => simp
  | succ k ih => rw [loopPow_succ, toTotalList_comp, List.mem_append, ih (Nat.succ_pos k), or_self]

/-- **Levi's equidivisibility theorem for quiver paths**: if `p₁.comp p₂ = q₁.comp q₂` and
`p₁.length ≤ q₁.length`, there exists a unique `r : Path b c` such that `q₁ = p₁.comp r` and
`p₂ = r.comp q₂`. -/
theorem levi {a b c d : V} {p₁ : Path a b} {p₂ : Path b d} {q₁ : Path a c} {q₂ : Path c d}
    (h : p₁.comp p₂ = q₁.comp q₂) (hlen : p₁.length ≤ q₁.length) :
    ∃! r : Path b c, q₁ = p₁.comp r ∧ p₂ = r.comp q₂ := by
  suffices hex : ∃ r : Path b c, q₁ = p₁.comp r ∧ p₂ = r.comp q₂ by
    obtain ⟨r, hr₁, hr₂⟩ := hex
    exact ⟨r, ⟨hr₁, hr₂⟩, fun r' hr' ↦ comp_injective_right p₁ (hr'.1.symm.trans hr₁)⟩
  induction q₂ generalizing b with
  | nil => rw [comp_nil] at h; exact ⟨p₂, h.symm, (comp_nil p₂).symm⟩
  | cons q₂' e ih =>
    rw [comp_cons] at h
    cases p₂ with
    | nil =>
      have hlen_eq := congrArg length h
      simp only [comp_nil, length_cons, length_comp] at hlen_eq; omega
    | cons p₂' e' =>
      rw [comp_cons] at h
      obtain rfl := obj_eq_of_cons_eq_cons h
      obtain ⟨hp, he⟩ := (cons.inj h).2
      obtain rfl := eq_of_heq he
      obtain ⟨r, hr₁, hr₂⟩ := ih (eq_of_heq hp) hlen
      exact ⟨r, hr₁, by rw [hr₂, comp_cons]⟩

end Quiver.Path

namespace TauCeti.Quiver.TotalPath

open _root_.Quiver

section BasicAndLevi

variable {V : Type u} [Quiver.{v} V]

/-- The stationary indexed path of length zero at vertex `v`. -/
def nil (v : V) : TotalPath V := ⟨v, v, Path.nil⟩

/-- Defining equation for `TauCeti.Quiver.TotalPath.nil`. -/
theorem nil_def (v : V) : nil v = ⟨v, v, Path.nil⟩ := (rfl)

/-- The source vertex of `nil v` is `v`. -/
@[simp, grind =] theorem nil_fst (v : V) : (nil v).1 = v := (rfl)

/-- The target vertex of `nil v` is `v`. -/
@[simp, grind =] theorem nil_snd_fst (v : V) : (nil v).2.1 = v := (rfl)

/-- The stationary path `nil v` has length `0`. -/
@[simp, grind =] theorem length_nil (v : V) : (nil v).2.2.length = 0 := (rfl)

/-- Left-multiplying `x` by `nil x.2.1` yields `some x`. -/
@[simp, grind =] theorem nil_mul? (x : TotalPath V) : (nil x.2.1).mul? x = some x := mul?_nil_left x

/-- Right-multiplying `x` by `nil x.1` yields `some x`. -/
@[simp, grind =] theorem mul?_nil (x : TotalPath V) : x.mul? (nil x.1) = some x := mul?_nil_right x

/-- An indexed path of length zero equals `nil` at its source vertex. -/
theorem eq_nil_of_length_eq_zero {x : TotalPath V} (hx : x.2.2.length = 0) : x = nil x.1 :=
  eq_nil_iff.mpr ⟨rfl, hx⟩

/-- The single-arrow indexed path associated to an arrow `e : a ⟶ b`. -/
def ofHom {a b : V} (e : a ⟶ b) : TotalPath V := ⟨a, b, e.toPath⟩

/-- Defining equation for `TauCeti.Quiver.TotalPath.ofHom`. -/
theorem ofHom_def {a b : V} (e : a ⟶ b) : ofHom e = ⟨a, b, e.toPath⟩ := (rfl)

/-- The source vertex of `ofHom e` is `a`. -/
@[simp, grind =] theorem ofHom_fst {a b : V} (e : a ⟶ b) : (ofHom e).1 = a := (rfl)

/-- The target vertex of `ofHom e` is `b`. -/
@[simp, grind =] theorem ofHom_snd_fst {a b : V} (e : a ⟶ b) : (ofHom e).2.1 = b := (rfl)

/-- Every single-arrow path `ofHom e` has length `1`. -/
@[simp, grind =] theorem length_ofHom {a b : V} (e : a ⟶ b) : (ofHom e).2.2.length = 1 := (rfl)

/-- Ordered list of bundled arrows traversed along an indexed path `x : TotalPath V`. -/
def toTotalList (x : TotalPath V) : List (_root_.Quiver.Total V) := x.2.2.toTotalList

/-- Defining equation for `TauCeti.Quiver.TotalPath.toTotalList`. -/
theorem toTotalList_def (x : TotalPath V) : x.toTotalList = x.2.2.toTotalList := (rfl)

/-- The bundled arrow list of `⟨a, b, p⟩` is `p.toTotalList`. -/
@[simp, grind =] theorem toTotalList_mk {a b : V} (p : Path a b) :
    toTotalList (⟨a, b, p⟩ : TotalPath V) = p.toTotalList := (rfl)

/-- The bundled arrow list of `nil v` is empty. -/
@[simp, grind =] theorem toTotalList_nil (v : V) : (nil v).toTotalList = [] := (rfl)

/-- The bundled arrow list of `ofHom e` is the singleton `[⟨a, b, e⟩]`. -/
@[simp, grind =] theorem toTotalList_ofHom {a b : V} (e : a ⟶ b) :
    (ofHom e).toTotalList = [⟨a, b, e⟩] := (rfl)

/-- The length of `x.toTotalList` equals `x.2.2.length`. -/
@[simp, grind =] theorem length_toTotalList (x : TotalPath V) :
    x.toTotalList.length = x.2.2.length := x.2.2.length_toTotalList

private theorem isSome_mul?_iff {x y : TotalPath V} : (x.mul? y).isSome ↔ y.2.1 = x.1 := by
  rw [Option.isSome_iff_ne_none, ne_eq, mul?_eq_none_iff, not_not]

/-- Explicit characterization of `x.mul? y = some z` via endpoint equality and concatenation. -/
theorem mul?_eq_some_iff {x y z : TotalPath V} :
    x.mul? y = some z ↔ ∃ h : y.2.1 = x.1, z = ⟨y.1, x.2.1, (h ▸ y.2.2).comp x.2.2⟩ := by
  rcases x, y with ⟨⟨a, b, p⟩, ⟨c, d, q⟩⟩
  by_cases hda : d = a
  · subst hda; simp [eq_comm]
  · rw [mul?_eq_none (x := ⟨a, b, p⟩) (y := ⟨c, d, q⟩) hda]; simp [hda]

private theorem snd_fst_eq_fst_of_mul?_eq_some {x y z : TotalPath V} (h : x.mul? y = some z) :
    y.2.1 = x.1 := (mul?_eq_some_iff.mp h).1

private theorem snd_fst_of_mul?_eq_some {x y z : TotalPath V} (h : x.mul? y = some z) :
    z.2.1 = x.2.1 := by obtain ⟨hyx, rfl⟩ := mul?_eq_some_iff.mp h; rfl

/-- Functional path product `x.mul? y = some z` concatenates `y.toTotalList` and `x.toTotalList`. -/
theorem toTotalList_mul? {x y z : TotalPath V} (h : x.mul? y = some z) :
    z.toTotalList = y.toTotalList ++ x.toTotalList := by
  obtain ⟨hyx, rfl⟩ := mul?_eq_some_iff.mp h
  rcases y, x with ⟨⟨c, d, q⟩, ⟨a, b, p⟩⟩
  obtain rfl : d = a := hyx; simp [toTotalList_def]

/-- Two indexed paths with equal source vertices and equal arrow lists are equal. -/
theorem ext_of_source_toTotalList {x y : TotalPath V} (hs : x.1 = y.1)
    (hl : x.toTotalList = y.toTotalList) : x = y := by
  rcases x, y with ⟨⟨a, b, p⟩, ⟨a', b', q⟩⟩
  obtain ⟨rfl, hpq⟩ := Path.eq_and_heq_of_source_eq_of_toTotalList_eq hs hl
  obtain rfl : a = a' := hs; obtain rfl := eq_of_heq hpq; rfl

/-- Two indexed paths with equal target vertices and equal arrow lists are equal. -/
theorem ext_of_target_toTotalList {x y : TotalPath V} (ht : x.2.1 = y.2.1)
    (hl : x.toTotalList = y.toTotalList) : x = y := by
  rcases x, y with ⟨⟨a, b, p⟩, ⟨a', b', q⟩⟩
  obtain ⟨rfl, hpq⟩ := Path.eq_and_heq_of_target_eq_of_toTotalList_eq ht hl
  obtain rfl : b = b' := ht; obtain rfl := eq_of_heq hpq; rfl

/-- Two indexed paths of positive length with equal arrow lists are equal. -/
theorem ext_of_length_pos_toTotalList {x y : TotalPath V} (hp : 0 < x.2.2.length)
    (hl : x.toTotalList = y.toTotalList) : x = y := by
  rcases x, y with ⟨⟨a, b, p⟩, ⟨a', b', q⟩⟩
  obtain ⟨rfl, rfl, hpq⟩ := Path.eq_and_heq_of_length_pos_of_toTotalList_eq hp hl
  obtain rfl := eq_of_heq hpq; rfl

/-- Left cancellation for `mul?`: if `x.mul? y₁ = some z` and `x.mul? y₂ = some z`, `y₁ = y₂`. -/
theorem mul?_left_cancel {x y₁ y₂ z : TotalPath V} (h₁ : x.mul? y₁ = some z)
    (h₂ : x.mul? y₂ = some z) : y₁ = y₂ :=
  ext_of_target_toTotalList
    ((snd_fst_eq_fst_of_mul?_eq_some h₁).trans (snd_fst_eq_fst_of_mul?_eq_some h₂).symm)
    (List.append_inj_left' ((toTotalList_mul? h₁).symm.trans (toTotalList_mul? h₂)) rfl)

/-- Right cancellation for `mul?`: if `x₁.mul? y = some z` and `x₂.mul? y = some z`, `x₁ = x₂`. -/
theorem mul?_right_cancel {x₁ x₂ y z : TotalPath V} (h₁ : x₁.mul? y = some z)
    (h₂ : x₂.mul? y = some z) : x₁ = x₂ :=
  ext_of_source_toTotalList
    ((snd_fst_eq_fst_of_mul?_eq_some h₁).symm.trans (snd_fst_eq_fst_of_mul?_eq_some h₂))
    ((List.append_right_inj y.toTotalList).mp
      ((toTotalList_mul? h₁).symm.trans (toTotalList_mul? h₂)))

/-- **Right-factor Levi equidivisibility for `mul?`**: if `x₁.mul? x₂ = some z`,
`y₁.mul? y₂ = some z`, and `x₂.2.2.length ≤ y₂.2.2.length`, there exists a unique `r : TotalPath V`
such that `r.mul? x₂ = some y₂` and `y₁.mul? r = some x₁`. -/
theorem levi_right {x₁ x₂ y₁ y₂ z : TotalPath V} (hx : x₁.mul? x₂ = some z)
    (hy : y₁.mul? y₂ = some z) (hlen : x₂.2.2.length ≤ y₂.2.2.length) :
    ∃! r : TotalPath V, r.mul? x₂ = some y₂ ∧ y₁.mul? r = some x₁ := by
  rcases x₁, x₂, y₁, y₂ with ⟨⟨b, d₁, p₂⟩, ⟨a₁, b', p₁⟩, ⟨c, d₂, q₂⟩, ⟨a₂, c', q₁⟩⟩
  obtain rfl : b' = b := snd_fst_eq_fst_of_mul?_eq_some hx
  obtain rfl : c' = c := snd_fst_eq_fst_of_mul?_eq_some hy
  rw [mul?_mk, Option.some.injEq] at hx hy
  have heq : (⟨a₁, d₁, p₁.comp p₂⟩ : TotalPath V) = ⟨a₂, d₂, q₁.comp q₂⟩ := hx.trans hy.symm
  obtain ⟨rfl, heq'⟩ := Sigma.mk.inj heq; obtain ⟨rfl, hpq⟩ := Sigma.mk.inj (eq_of_heq heq')
  obtain ⟨r₀, ⟨hr₁, hr₂⟩, huniq⟩ := Path.levi (eq_of_heq hpq) hlen
  exact ⟨⟨b', c', r₀⟩, ⟨by simp [hr₁], by simp [hr₂]⟩,
    fun r' hr' ↦ mul?_right_cancel hr'.1 (by simp [hr₁])⟩

/-- **Left-factor Levi equidivisibility for `mul?`**: if `x₁.mul? x₂ = some z`,
`y₁.mul? y₂ = some z`, and `x₁.2.2.length ≤ y₁.2.2.length`, there exists a unique `r : TotalPath V`
such that `x₁.mul? r = some y₁` and `r.mul? y₂ = some x₂`. -/
theorem levi_left {x₁ x₂ y₁ y₂ z : TotalPath V} (hx : x₁.mul? x₂ = some z)
    (hy : y₁.mul? y₂ = some z) (hlen : x₁.2.2.length ≤ y₁.2.2.length) :
    ∃! r : TotalPath V, x₁.mul? r = some y₁ ∧ r.mul? y₂ = some x₂ := by
  have hxlen := length_eq_add_of_mul?_eq_some hx
  have hylen := length_eq_add_of_mul?_eq_some hy
  obtain ⟨r, ⟨hr₁, hr₂⟩, huniq⟩ := levi_right hy hx (by omega)
  exact ⟨r, ⟨hr₂, hr₁⟩, fun r' ⟨hr₁', hr₂'⟩ ↦ huniq r' ⟨hr₂', hr₁'⟩⟩

end BasicAndLevi

section SubpathOrders

variable {V : Type u} [Quiver.{v} V]

/-- `IsPrefix r p` holds when `p` begins with `r`, i.e., `u.mul? r = some p` for some `u`. -/
def IsPrefix (r p : TotalPath V) : Prop := ∃ u : TotalPath V, u.mul? r = some p

/-- Defining equation for `TauCeti.Quiver.TotalPath.IsPrefix`. -/
theorem isPrefix_def (r p : TotalPath V) : IsPrefix r p = ∃ u : TotalPath V, u.mul? r = some p :=
  (rfl)

/-- `r` is a prefix of `p` iff `u.mul? r = some p` for some `u`. -/
@[simp, grind =] theorem isPrefix_iff {r p : TotalPath V} :
    IsPrefix r p ↔ ∃ u : TotalPath V, u.mul? r = some p := Iff.rfl

/-- `IsSuffix r p` holds when `p` ends with `r`, i.e., `r.mul? v = some p` for some `v`. -/
def IsSuffix (r p : TotalPath V) : Prop := ∃ v : TotalPath V, r.mul? v = some p

/-- Defining equation for `TauCeti.Quiver.TotalPath.IsSuffix`. -/
theorem isSuffix_def (r p : TotalPath V) : IsSuffix r p = ∃ v : TotalPath V, r.mul? v = some p :=
  (rfl)

/-- `r` is a suffix of `p` iff `r.mul? v = some p` for some `v`. -/
@[simp, grind =] theorem isSuffix_iff {r p : TotalPath V} :
    IsSuffix r p ↔ ∃ v : TotalPath V, r.mul? v = some p := Iff.rfl

/-- `IsSubpath r p` (`r` divides `p`) holds when `(u.mul? r).bind (·.mul? v) = some p` for some
`u, v : TotalPath V`. -/
def IsSubpath (r p : TotalPath V) : Prop :=
  ∃ u v : TotalPath V, (u.mul? r).bind (·.mul? v) = some p

/-- Defining equation for `TauCeti.Quiver.TotalPath.IsSubpath`. -/
theorem isSubpath_def (r p : TotalPath V) :
    IsSubpath r p = ∃ u v : TotalPath V, (u.mul? r).bind (·.mul? v) = some p := (rfl)

/-- `r` is a subpath of `p` iff `(u.mul? r).bind (·.mul? v) = some p` for some `u, v`. -/
@[simp, grind =] theorem isSubpath_iff {r p : TotalPath V} :
    IsSubpath r p ↔ ∃ u v : TotalPath V, (u.mul? r).bind (·.mul? v) = some p := Iff.rfl

/-- `IsProperSubpath r p` holds when `r` is a subpath of `p` and `r ≠ p`. -/
def IsProperSubpath (r p : TotalPath V) : Prop := IsSubpath r p ∧ r ≠ p

/-- Defining equation for `TauCeti.Quiver.TotalPath.IsProperSubpath`. -/
theorem isProperSubpath_def (r p : TotalPath V) :
    IsProperSubpath r p = (IsSubpath r p ∧ r ≠ p) := (rfl)

/-- `r` is a proper subpath of `p` iff `IsSubpath r p` and `r ≠ p`. -/
@[simp, grind =] theorem isProperSubpath_iff {r p : TotalPath V} :
    IsProperSubpath r p ↔ IsSubpath r p ∧ r ≠ p := Iff.rfl

/-- Diagrammatic characterization of `IsSubpath` via a prefix `q₁` and suffix `q₂`. -/
theorem isSubpath_iff_exists_comp {r p : TotalPath V} :
    IsSubpath r p ↔ ∃ (q₁ : Path p.1 r.1) (q₂ : Path r.2.1 p.2.1),
      p = ⟨p.1, p.2.1, (q₁.comp r.2.2).comp q₂⟩ := by
  constructor
  · rintro ⟨u, v, huv⟩
    obtain ⟨w, hur, hwv⟩ := Option.bind_eq_some_iff.mp huv
    obtain ⟨hr, rfl⟩ := mul?_eq_some_iff.mp hur
    obtain ⟨hv, hp⟩ := mul?_eq_some_iff.mp hwv
    rcases r, u, v, p with ⟨⟨br, cr, pr⟩, ⟨cu, du, pu⟩, ⟨av, bv, pv⟩, ⟨ap, dp, pp⟩⟩
    obtain rfl : cr = cu := hr; obtain rfl : bv = br := hv
    obtain ⟨rfl, hp'⟩ := Sigma.mk.inj hp; obtain ⟨rfl, hpp⟩ := Sigma.mk.inj (eq_of_heq hp')
    obtain rfl := eq_of_heq hpp; exact ⟨pv, pu, by simp [Path.comp_assoc]⟩
  · rintro ⟨q₁, q₂, hp⟩
    obtain ⟨br, cr, pr⟩ := r
    refine ⟨⟨cr, p.2.1, q₂⟩, ⟨p.1, br, q₁⟩, ?_⟩
    rw [mul?_mk, Option.bind_some, mul?_mk, Option.some.injEq, ← Path.comp_assoc]; exact hp.symm

/-- If `r` is a subpath of `p`, then `r.toTotalList` is a contiguous infix of `p.toTotalList`. -/
theorem toTotalList_isInfix_of_isSubpath {r p : TotalPath V} (h : IsSubpath r p) :
    r.toTotalList <:+: p.toTotalList := by
  obtain ⟨q₁, q₂, hp⟩ := isSubpath_iff_exists_comp.mp h
  refine ⟨q₁.toTotalList, q₂.toTotalList, ?_⟩
  conv_rhs => rw [hp]
  simp [toTotalList_def, List.append_assoc]

/-- A path `r` of positive length is a subpath of `p` iff `r.toTotalList <:+: p.toTotalList`. -/
theorem isSubpath_iff_isInfix_toTotalList {r p : TotalPath V} (hr : 0 < r.2.2.length) :
    IsSubpath r p ↔ r.toTotalList <:+: p.toTotalList := by
  refine ⟨toTotalList_isInfix_of_isSubpath, fun ⟨l₁, l₂, hl⟩ ↦ ?_⟩
  obtain ⟨a, b, pp⟩ := p
  rw [toTotalList_mk, List.append_assoc] at hl
  obtain ⟨c₁, q₁, q', rfl, -, hq'⟩ := Path.exists_comp_of_append_eq_toTotalList (p := pp) hl
  obtain ⟨c₂, r', q₂, rfl, hr', -⟩ := Path.exists_comp_of_append_eq_toTotalList (p := q') hq'.symm
  obtain rfl : r = ⟨c₁, c₂, r'⟩ := ext_of_length_pos_toTotalList hr hr'.symm
  exact isSubpath_iff_exists_comp.mpr ⟨q₁, q₂, by simp [Path.comp_assoc]⟩

/-- The stationary path at `p.1` is a prefix of `p`. -/
theorem isPrefix_nil (p : TotalPath V) : IsPrefix (nil p.1) p := ⟨p, mul?_nil p⟩

/-- The stationary path at `p.2.1` is a suffix of `p`. -/
theorem isSuffix_nil (p : TotalPath V) : IsSuffix (nil p.2.1) p := ⟨p, nil_mul? p⟩

/-- Every prefix of `p` is a subpath of `p`. -/
theorem isSubpath_of_isPrefix {r p : TotalPath V} : IsPrefix r p → IsSubpath r p :=
  fun ⟨u, hu⟩ ↦ ⟨u, nil r.1, by rw [← fst_of_mul?_eq_some hu, hu, Option.bind_some, mul?_nil]⟩

/-- Every suffix of `p` is a subpath of `p`. -/
theorem isSubpath_of_isSuffix {r p : TotalPath V} : IsSuffix r p → IsSubpath r p :=
  fun ⟨v, hv⟩ ↦ ⟨nil r.2.1, v, by rw [nil_mul?, Option.bind_some, hv]⟩

/-- Reflexivity of `IsPrefix`. -/
@[refl] protected theorem IsPrefix.refl (p : TotalPath V) : IsPrefix p p := ⟨nil p.2.1, nil_mul? p⟩

/-- Transitivity of `IsPrefix`. -/
@[trans] protected theorem IsPrefix.trans {p q s : TotalPath V} (hpq : IsPrefix p q)
    (hqs : IsPrefix q s) : IsPrefix p s := by
  obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := hpq, hqs
  have hcomp := (snd_fst_of_mul?_eq_some hu₁).symm.trans (snd_fst_eq_fst_of_mul?_eq_some hu₂)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (isSome_mul?_iff.mpr hcomp)
  have hassoc := mul?_assoc u₂ u₁ p
  rw [hw, Option.bind_some, hu₁, Option.bind_some] at hassoc; exact ⟨w, hassoc.trans hu₂⟩

/-- Reflexivity of `IsSuffix`. -/
@[refl] protected theorem IsSuffix.refl (p : TotalPath V) : IsSuffix p p := ⟨nil p.1, mul?_nil p⟩

/-- Transitivity of `IsSuffix`. -/
@[trans] protected theorem IsSuffix.trans {p q s : TotalPath V} (hpq : IsSuffix p q)
    (hqs : IsSuffix q s) : IsSuffix p s := by
  obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ := hpq, hqs
  have hcomp := (snd_fst_eq_fst_of_mul?_eq_some hv₂).trans (fst_of_mul?_eq_some hv₁)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (isSome_mul?_iff.mpr hcomp)
  have hassoc := mul?_assoc p v₁ v₂
  rw [hv₁, Option.bind_some, hw, Option.bind_some] at hassoc; exact ⟨w, hassoc.symm.trans hv₂⟩

/-- Reflexivity of `IsSubpath`. -/
@[refl] protected theorem IsSubpath.refl (p : TotalPath V) : IsSubpath p p :=
  isSubpath_of_isPrefix (.refl p)

/-- Transitivity of `IsSubpath`. -/
@[trans] protected theorem IsSubpath.trans {p q s : TotalPath V} (hpq : IsSubpath p q)
    (hqs : IsSubpath q s) : IsSubpath p s := by
  obtain ⟨u₁, u₂, hq⟩ := isSubpath_iff_exists_comp.mp hpq
  obtain ⟨v₁, v₂, hs⟩ := isSubpath_iff_exists_comp.mp hqs
  obtain ⟨aq, bq, pq⟩ := q
  have hpq_eq : pq = (u₁.comp p.2.2).comp u₂ :=
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)).2
  refine isSubpath_iff_exists_comp.mpr ⟨v₁.comp u₁, u₂.comp v₂, ?_⟩
  conv_lhs => rw [hs]
  simp [hpq_eq, Path.comp_assoc]

/-- Subpaths of the left factor in `x.mul? y = some z` remain subpaths of `z`. -/
theorem isSubpath_of_mul?_eq_some_left {r x y z : TotalPath V} (hr : IsSubpath r x)
    (hxy : x.mul? y = some z) : IsSubpath r z := hr.trans (isSubpath_of_isSuffix ⟨y, hxy⟩)

/-- Subpaths of the right factor in `x.mul? y = some z` remain subpaths of `z`. -/
theorem isSubpath_of_mul?_eq_some_right {r x y z : TotalPath V} (hr : IsSubpath r y)
    (hxy : x.mul? y = some z) : IsSubpath r z := hr.trans (isSubpath_of_isPrefix ⟨x, hxy⟩)

/-- Every subpath has length at most that of the ambient path. -/
protected theorem IsSubpath.length_le {r p : TotalPath V} (h : IsSubpath r p) :
    r.2.2.length ≤ p.2.2.length := by
  obtain ⟨q₁, q₂, hp⟩ := isSubpath_iff_exists_comp.mp h
  conv_rhs => rw [hp]
  simp only [Path.length_comp]; omega

/-- A subpath of equal length equals the ambient path. -/
theorem eq_of_isSubpath_of_length_eq {r p : TotalPath V} (h : IsSubpath r p)
    (hlen : r.2.2.length = p.2.2.length) : r = p := by
  rcases r, p with ⟨⟨ar, br, pr⟩, ⟨ap, bp, pp⟩⟩
  obtain ⟨q₁, q₂, hp⟩ := isSubpath_iff_exists_comp.mp h
  dsimp only at q₁ q₂ hp hlen
  have hplen : pp.length = q₁.length + pr.length + q₂.length := by
    have := congrArg (fun x : TotalPath V ↦ x.2.2.length) hp
    simpa only [Path.length_comp] using this
  have hq₁0 : q₁.length = 0 := by omega
  have hq₂0 : q₂.length = 0 := by omega
  obtain rfl := q₁.eq_of_length_zero hq₁0; obtain rfl := q₂.eq_of_length_zero hq₂0
  obtain rfl := q₁.eq_nil_of_length_zero hq₁0; obtain rfl := q₂.eq_nil_of_length_zero hq₂0
  simpa using hp.symm

/-- Antisymmetry of `IsSubpath`. -/
protected theorem IsSubpath.antisymm {r p : TotalPath V} (h₁ : IsSubpath r p)
    (h₂ : IsSubpath p r) : r = p :=
  eq_of_isSubpath_of_length_eq h₁ (Nat.le_antisymm h₁.length_le h₂.length_le)

/-- Antisymmetry of `IsPrefix`. -/
protected theorem IsPrefix.antisymm {r p : TotalPath V} (h₁ : IsPrefix r p)
    (h₂ : IsPrefix p r) : r = p :=
  IsSubpath.antisymm (isSubpath_of_isPrefix h₁) (isSubpath_of_isPrefix h₂)

/-- Antisymmetry of `IsSuffix`. -/
protected theorem IsSuffix.antisymm {r p : TotalPath V} (h₁ : IsSuffix r p)
    (h₂ : IsSuffix p r) : r = p :=
  IsSubpath.antisymm (isSubpath_of_isSuffix h₁) (isSubpath_of_isSuffix h₂)

/-- `IsPrefix` is a partial order on `TotalPath V`. -/
instance instIsPartialOrderIsPrefix : IsPartialOrder (TotalPath V) IsPrefix where
  refl := IsPrefix.refl; trans a b c := IsPrefix.trans (p := a) (q := b) (s := c)
  antisymm a b := IsPrefix.antisymm (r := a) (p := b)

/-- `IsSuffix` is a partial order on `TotalPath V`. -/
instance instIsPartialOrderIsSuffix : IsPartialOrder (TotalPath V) IsSuffix where
  refl := IsSuffix.refl; trans a b c := IsSuffix.trans (p := a) (q := b) (s := c)
  antisymm a b := IsSuffix.antisymm (r := a) (p := b)

/-- `IsSubpath` is a partial order on `TotalPath V`. -/
instance instIsPartialOrderIsSubpath : IsPartialOrder (TotalPath V) IsSubpath where
  refl := IsSubpath.refl; trans a b c := IsSubpath.trans (p := a) (q := b) (s := c)
  antisymm a b := IsSubpath.antisymm (r := a) (p := b)

/-- `r` is a proper subpath of `p` iff `IsSubpath r p` and `r.2.2.length < p.2.2.length`. -/
theorem isProperSubpath_iff_length_lt {r p : TotalPath V} :
    IsProperSubpath r p ↔ IsSubpath r p ∧ r.2.2.length < p.2.2.length :=
  ⟨fun ⟨h, hne⟩ ↦
    ⟨h, Nat.lt_of_le_of_ne h.length_le fun heq ↦ hne (eq_of_isSubpath_of_length_eq h heq)⟩,
    fun ⟨h, hlt⟩ ↦ ⟨h, fun heq ↦ Nat.ne_of_lt hlt (by rw [heq])⟩⟩

end SubpathOrders

section SubpathReverse

variable {V : Type u} [Quiver.{v} V] [HasReverse V]

/-- Reversing the stationary path `nil v` yields `nil v`. -/
@[simp, grind =] theorem reverse_nil (v : V) : (nil v).reverse = nil v := by
  rw [nil_def, reverse_mk]; rfl

/-- Reversing a single-arrow path `ofHom e` yields `ofHom (Quiver.reverse e)`. -/
@[simp, grind =] theorem reverse_ofHom {a b : V} (e : a ⟶ b) :
    (ofHom e).reverse = ofHom (_root_.Quiver.reverse e) := by
  rw [ofHom_def, reverse_mk, Path.reverse_toPath, ofHom_def]

/-- Path reversal maps prefixes to suffixes. -/
protected theorem IsPrefix.reverse {r p : TotalPath V} :
    IsPrefix r p → IsSuffix r.reverse p.reverse :=
  fun ⟨u, hu⟩ ↦ ⟨u.reverse, by rw [← map_reverse_mul?, hu, Option.map_some]⟩

/-- Path reversal maps suffixes to prefixes. -/
protected theorem IsSuffix.reverse {r p : TotalPath V} :
    IsSuffix r p → IsPrefix r.reverse p.reverse :=
  fun ⟨v, hv⟩ ↦ ⟨v.reverse, by rw [← map_reverse_mul?, hv, Option.map_some]⟩

/-- Path reversal preserves two-sided subpath divisibility. -/
protected theorem IsSubpath.reverse {r p : TotalPath V} (h : IsSubpath r p) :
    IsSubpath r.reverse p.reverse := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨w, hur, hwv⟩ := Option.bind_eq_some_iff.mp huv
  refine ⟨v.reverse, u.reverse, ?_⟩
  rw [mul?_assoc, ← map_reverse_mul?, hur, Option.map_some, Option.bind_some, ← map_reverse_mul?,
    hwv, Option.map_some]

end SubpathReverse

section SubpathInvolutiveReverse

variable {V : Type u} [Quiver.{v} V] [HasInvolutiveReverse V]

/-- Under involutive arrow reversal, `IsSubpath r.reverse p.reverse ↔ IsSubpath r p`. -/
theorem isSubpath_reverse_iff {r p : TotalPath V} :
    IsSubpath r.reverse p.reverse ↔ IsSubpath r p :=
  ⟨fun h ↦ by simpa using h.reverse, IsSubpath.reverse⟩

/-- Under involutive arrow reversal, `IsPrefix r.reverse p.reverse ↔ IsSuffix r p`. -/
theorem isPrefix_reverse_iff_isSuffix {r p : TotalPath V} :
    IsPrefix r.reverse p.reverse ↔ IsSuffix r p :=
  ⟨fun h ↦ by simpa using h.reverse, IsSuffix.reverse⟩

/-- Under involutive arrow reversal, `IsSuffix r.reverse p.reverse ↔ IsPrefix r p`. -/
theorem isSuffix_reverse_iff_isPrefix {r p : TotalPath V} :
    IsSuffix r.reverse p.reverse ↔ IsPrefix r p :=
  ⟨fun h ↦ by simpa using h.reverse, IsPrefix.reverse⟩

end SubpathInvolutiveReverse

section ArrowAvoidanceAndSubquiver

variable {V : Type u} [Quiver.{v} V]

/-- `ContainsArrow α p` holds when the single-arrow path `ofHom α.hom` is a subpath of `p`. -/
def ContainsArrow (α : _root_.Quiver.Total V) (p : TotalPath V) : Prop :=
  IsSubpath (ofHom α.hom) p

/-- Defining equation for `TauCeti.Quiver.TotalPath.ContainsArrow`. -/
theorem containsArrow_def (α : _root_.Quiver.Total V) (p : TotalPath V) :
    ContainsArrow α p = IsSubpath (ofHom α.hom) p := (rfl)

/-- `p` contains bundled arrow `α` iff `ofHom α.hom` is a subpath of `p`. -/
@[simp, grind =] theorem containsArrow_iff {α : _root_.Quiver.Total V} {p : TotalPath V} :
    ContainsArrow α p ↔ IsSubpath (ofHom α.hom) p := Iff.rfl

/-- `AvoidsArrow α p` holds when `p` does not contain the bundled arrow `α`. -/
def AvoidsArrow (α : _root_.Quiver.Total V) (p : TotalPath V) : Prop := ¬ ContainsArrow α p

/-- Defining equation for `TauCeti.Quiver.TotalPath.AvoidsArrow`. -/
theorem avoidsArrow_def (α : _root_.Quiver.Total V) (p : TotalPath V) :
    AvoidsArrow α p = ¬ ContainsArrow α p := (rfl)

/-- `p` avoids bundled arrow `α` iff `¬ ContainsArrow α p`. -/
@[simp, grind =] theorem avoidsArrow_iff {α : _root_.Quiver.Total V} {p : TotalPath V} :
    AvoidsArrow α p ↔ ¬ ContainsArrow α p := Iff.rfl

/-- **Prime property of length-one paths**: a path `r` of length `1` is a subpath of a product
`x.mul? y = some z` if and only if `r` is a subpath of `x` or `r` is a subpath of `y`. -/
theorem isSubpath_of_mul?_eq_some_iff_of_length_eq_one {r x y z : TotalPath V}
    (hr : r.2.2.length = 1) (hxy : x.mul? y = some z) :
    IsSubpath r z ↔ IsSubpath r x ∨ IsSubpath r y := by
  refine ⟨fun hrz ↦ ?_, fun h ↦
    h.elim (fun hx ↦ isSubpath_of_mul?_eq_some_left hx hxy)
      (fun hy ↦ isSubpath_of_mul?_eq_some_right hy hxy)⟩
  obtain ⟨u, v, huv⟩ := hrz
  have huv' := huv; rw [mul?_assoc] at huv'
  obtain ⟨w₁, hur, hw₁v⟩ := Option.bind_eq_some_iff.mp huv
  obtain ⟨w₂, hrv, huw₂⟩ := Option.bind_eq_some_iff.mp huv'
  have hw₂_len : w₂.2.2.length = 1 + v.2.2.length := by
    rw [length_eq_add_of_mul?_eq_some hrv, hr]
  by_cases hle : w₂.2.2.length ≤ y.2.2.length
  · obtain ⟨q, ⟨hqw₂, -⟩, -⟩ := levi_right huw₂ hxy hle
    exact Or.inr ⟨q, v, by rw [mul?_assoc, hrv, Option.bind_some, hqw₂]⟩
  · obtain ⟨q, ⟨-, hw₁q⟩, -⟩ := levi_right hxy hw₁v (by omega)
    exact Or.inl ⟨u, q, by rw [hur, Option.bind_some, hw₁q]⟩

/-- A product `x.mul? y = some z` contains `α` if and only if `x` or `y` contains `α`. -/
theorem containsArrow_of_mul?_eq_some_iff {α : _root_.Quiver.Total V} {x y z : TotalPath V}
    (hxy : x.mul? y = some z) : ContainsArrow α z ↔ ContainsArrow α x ∨ ContainsArrow α y :=
  isSubpath_of_mul?_eq_some_iff_of_length_eq_one (length_ofHom α.hom) hxy

/-- A product `x.mul? y = some z` avoids `α` if and only if both `x` and `y` avoid `α`. -/
theorem avoidsArrow_of_mul?_eq_some_iff {α : _root_.Quiver.Total V} {x y z : TotalPath V}
    (hxy : x.mul? y = some z) : AvoidsArrow α z ↔ AvoidsArrow α x ∧ AvoidsArrow α y := by
  rw [avoidsArrow_iff, avoidsArrow_iff, avoidsArrow_iff, containsArrow_of_mul?_eq_some_iff hxy,
    not_or]

/-- An indexed path `p` contains `α` if and only if `α` occurs in `p.toTotalList`. -/
theorem containsArrow_iff_mem_toTotalList {α : _root_.Quiver.Total V} {p : TotalPath V} :
    ContainsArrow α p ↔ α ∈ p.toTotalList := by
  have hpos : 0 < (ofHom α.hom).2.2.length := by rw [length_ofHom]; exact Nat.zero_lt_one
  rw [containsArrow_iff, isSubpath_iff_isInfix_toTotalList hpos, toTotalList_ofHom]
  exact List.singleton_infix_iff α p.toTotalList

/-- An indexed path `p` avoids `α` if and only if `α` does not occur in `p.toTotalList`. -/
theorem avoidsArrow_iff_notMem_toTotalList {α : _root_.Quiver.Total V} {p : TotalPath V} :
    AvoidsArrow α p ↔ α ∉ p.toTotalList := by
  rw [avoidsArrow_iff, containsArrow_iff_mem_toTotalList]

/-- Stationary paths avoid every bundled arrow. -/
theorem avoidsArrow_nil (α : _root_.Quiver.Total V) (v : V) : AvoidsArrow α (nil v) := by
  rw [avoidsArrow_iff_notMem_toTotalList, toTotalList_nil]; exact List.not_mem_nil

/-- A single-arrow path `ofHom e` contains `α` if and only if `α = ⟨a, b, e⟩`. -/
theorem containsArrow_ofHom_iff {α : _root_.Quiver.Total V} {a b : V} {e : a ⟶ b} :
    ContainsArrow α (ofHom e) ↔ α = ⟨a, b, e⟩ := by
  rw [containsArrow_iff_mem_toTotalList, toTotalList_ofHom, List.mem_singleton]

/-- Every indexed path of positive length contains at least one bundled arrow. -/
theorem exists_containsArrow_of_length_pos {p : TotalPath V} (hp : 0 < p.2.2.length) :
    ∃ α : _root_.Quiver.Total V, ContainsArrow α p := by
  obtain ⟨α, hα⟩ := List.exists_mem_of_length_pos (by simpa using hp : 0 < p.toTotalList.length)
  exact ⟨α, containsArrow_iff_mem_toTotalList.mpr hα⟩

/-- For `0 < m`, `⟨a, a, p.loopPow m⟩` contains `α` if and only if `⟨a, a, p⟩` contains `α`. -/
theorem containsArrow_loopPow_iff {α : _root_.Quiver.Total V} {a : V} {p : Path a a} {m : ℕ}
    (hm : 0 < m) : ContainsArrow α ⟨a, a, p.loopPow m⟩ ↔ ContainsArrow α ⟨a, a, p⟩ := by
  rw [containsArrow_iff_mem_toTotalList, containsArrow_iff_mem_toTotalList, toTotalList_mk,
    toTotalList_mk, Path.mem_toTotalList_loopPow_iff hm]

/-- For `0 < m` and `e : a ⟶ a`, `⟨a, a, e.toPath.loopPow m⟩` contains `α` iff `α = ⟨a, a, e⟩`. -/
theorem containsArrow_toPath_loopPow_iff {α : _root_.Quiver.Total V} {a : V} {e : a ⟶ a} {m : ℕ}
    (hm : 0 < m) : ContainsArrow α ⟨a, a, e.toPath.loopPow m⟩ ↔ α = ⟨a, a, e⟩ := by
  rw [containsArrow_loopPow_iff hm, ← ofHom_def, containsArrow_ofHom_iff]

/-- The wide subquiver of `V` obtained by deleting a single bundled arrow `α`. -/
def avoidArrowSubquiver (α : _root_.Quiver.Total V) : WideSubquiver V :=
  fun a b ↦ {e : a ⟶ b | (⟨a, b, e⟩ : _root_.Quiver.Total V) ≠ α}

/-- Defining equation for `TauCeti.Quiver.TotalPath.avoidArrowSubquiver`. -/
theorem avoidArrowSubquiver_def (α : _root_.Quiver.Total V) (a b : V) :
    avoidArrowSubquiver α a b = {e : a ⟶ b | (⟨a, b, e⟩ : _root_.Quiver.Total V) ≠ α} := (rfl)

/-- An arrow `e : a ⟶ b` lies in `avoidArrowSubquiver α` iff `⟨a, b, e⟩ ≠ α`. -/
@[simp, grind =] theorem mem_avoidArrowSubquiver_iff {α : _root_.Quiver.Total V} {a b : V}
    {e : a ⟶ b} : e ∈ avoidArrowSubquiver α a b ↔ (⟨a, b, e⟩ : _root_.Quiver.Total V) ≠ α :=
  Iff.rfl

/-- Inclusion prefunctor of the `α`-avoiding wide subquiver into `V`. -/
@[expose] def avoidArrowIncl (α : _root_.Quiver.Total V) : avoidArrowSubquiver α ⥤q V where
  obj a := a; map f := f.val

/-- The inclusion prefunctor `avoidArrowIncl α` acts on arrows by subtype coercion. -/
@[simp, grind =] theorem avoidArrowIncl_map (α : _root_.Quiver.Total V)
    {a b : avoidArrowSubquiver α} (f : a ⟶ b) : (avoidArrowIncl α).map f = f.val := (rfl)

/-- Lift an indexed path from `avoidArrowSubquiver α` into `TotalPath V`. -/
def liftAvoidArrowTotalPath (α : _root_.Quiver.Total V)
    (x : TotalPath (avoidArrowSubquiver α)) : TotalPath V :=
  ⟨(avoidArrowIncl α).obj x.1, (avoidArrowIncl α).obj x.2.1, (avoidArrowIncl α).mapPath x.2.2⟩

/-- Defining equation for `TauCeti.Quiver.TotalPath.liftAvoidArrowTotalPath`. -/
theorem liftAvoidArrowTotalPath_def (α : _root_.Quiver.Total V)
    (x : TotalPath (avoidArrowSubquiver α)) :
    liftAvoidArrowTotalPath α x =
      ⟨(avoidArrowIncl α).obj x.1, (avoidArrowIncl α).obj x.2.1,
        (avoidArrowIncl α).mapPath x.2.2⟩ := (rfl)

/-- Lifting `⟨a, b, p⟩` from `avoidArrowSubquiver α` maps `p` along `avoidArrowIncl α`. -/
@[simp, grind =] theorem liftAvoidArrowTotalPath_mk (α : _root_.Quiver.Total V)
    {a b : avoidArrowSubquiver α} (p : @Path (avoidArrowSubquiver α) _ a b) :
    liftAvoidArrowTotalPath α ⟨a, b, p⟩ =
      ⟨(avoidArrowIncl α).obj a, (avoidArrowIncl α).obj b, (avoidArrowIncl α).mapPath p⟩ := (rfl)

/-- Every path lifted from `avoidArrowSubquiver α` avoids `α`. -/
theorem avoidsArrow_liftAvoidArrowTotalPath (α : _root_.Quiver.Total V)
    (x : TotalPath (avoidArrowSubquiver α)) :
    AvoidsArrow α (liftAvoidArrowTotalPath α x) := by
  obtain ⟨a, b, p⟩ := x
  rw [liftAvoidArrowTotalPath_mk, avoidsArrow_iff_notMem_toTotalList, toTotalList_mk]
  induction p with
  | nil => simp [Prefunctor.mapPath]
  | cons q e ih =>
    change α ∉ ((avoidArrowIncl α).mapPath q).toTotalList ++ [⟨_, _, e.val⟩]
    simp [ih, Ne.symm e.property]

private def unliftAvoidArrowPath (α : _root_.Quiver.Total V) {a b : V} :
    (p : Path a b) → (∀ β ∈ p.toTotalList, β ≠ α) → @Path (avoidArrowSubquiver α) _ a b
  | .nil => Function.const (∀ β ∈ (Path.nil : Path a a).toTotalList, β ≠ α) .nil
  | .cons q e => fun h ↦
    (unliftAvoidArrowPath α q fun β hβ ↦ h β (by simp [hβ])).cons ⟨e, h ⟨_, _, e⟩ (by simp)⟩

private theorem mapPath_unliftAvoidArrowPath (α : _root_.Quiver.Total V) {a b : V} :
    (p : Path a b) → (h : ∀ β ∈ p.toTotalList, β ≠ α) →
      (avoidArrowIncl α).mapPath (unliftAvoidArrowPath α p h) = p
  | .nil, h => rfl
  | .cons q e, h => congrArg (fun r : Path a _ ↦ r.cons e) (mapPath_unliftAvoidArrowPath α q _)

private theorem unliftAvoidArrowPath_mapPath (α : _root_.Quiver.Total V)
    {a b : avoidArrowSubquiver α} :
    (p : @Path (avoidArrowSubquiver α) _ a b) →
      (h : ∀ β ∈ ((avoidArrowIncl α).mapPath p).toTotalList, β ≠ α) →
      unliftAvoidArrowPath α ((avoidArrowIncl α).mapPath p) h = p
  | .nil, h => rfl
  | .cons q e, h =>
    congrArg (fun r : @Path (avoidArrowSubquiver α) _ a _ ↦ r.cons e)
      (unliftAvoidArrowPath_mapPath α q _)

/-- Explicit equivalence between total paths in `avoidArrowSubquiver α` and `α`-avoiding total
paths in `V`. -/
def avoidArrowTotalPathEquiv (α : _root_.Quiver.Total V) :
    TotalPath (avoidArrowSubquiver α) ≃ {p : TotalPath V // AvoidsArrow α p} where
  toFun x := ⟨liftAvoidArrowTotalPath α x, avoidsArrow_liftAvoidArrowTotalPath α x⟩
  invFun p := ⟨p.val.1, p.val.2.1, unliftAvoidArrowPath α p.val.2.2 fun β hβ hβα ↦
    avoidsArrow_iff_notMem_toTotalList.mp p.property (hβα ▸ hβ)⟩
  left_inv x := by
    obtain ⟨a, b, p⟩ := x
    exact Sigma.ext rfl <| heq_of_eq <| Sigma.ext rfl <| heq_of_eq <|
      unliftAvoidArrowPath_mapPath α p _
  right_inv p := by
    obtain ⟨⟨a, b, q⟩, hq⟩ := p
    exact Subtype.ext <| Sigma.ext rfl <| heq_of_eq <| Sigma.ext rfl <| heq_of_eq <|
      mapPath_unliftAvoidArrowPath α q _

/-- Coercing `avoidArrowTotalPathEquiv α x` yields `liftAvoidArrowTotalPath α x`. -/
@[simp, grind =] theorem coe_avoidArrowTotalPathEquiv_apply (α : _root_.Quiver.Total V)
    (x : TotalPath (avoidArrowSubquiver α)) :
    (avoidArrowTotalPathEquiv α x : TotalPath V) = liftAvoidArrowTotalPath α x := (rfl)

/-- Lifting `(avoidArrowTotalPathEquiv α).symm p` recovers the underlying path `p.1`. -/
@[simp, grind =] theorem liftAvoidArrowTotalPath_avoidArrowTotalPathEquiv_symm
    (α : _root_.Quiver.Total V) (p : {p : TotalPath V // AvoidsArrow α p}) :
    liftAvoidArrowTotalPath α ((avoidArrowTotalPathEquiv α).symm p) = p.val :=
  congrArg Subtype.val ((avoidArrowTotalPathEquiv α).apply_symm_apply p)

/-- Lifting total paths from `avoidArrowSubquiver α` into `TotalPath V` is injective. -/
theorem liftAvoidArrowTotalPath_injective (α : _root_.Quiver.Total V) :
    Function.Injective (liftAvoidArrowTotalPath α) :=
  fun x y h ↦ (avoidArrowTotalPathEquiv α).injective (a₁ := x) (a₂ := y) (Subtype.ext h)

/-- The image of `liftAvoidArrowTotalPath α` is precisely the set of `α`-avoiding total paths. -/
@[simp, grind =] theorem range_liftAvoidArrowTotalPath (α : _root_.Quiver.Total V) :
    Set.range (liftAvoidArrowTotalPath α) = {p : TotalPath V | AvoidsArrow α p} := by
  ext p; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ avoidsArrow_liftAvoidArrowTotalPath α x, fun hp ↦
    ⟨(avoidArrowTotalPathEquiv α).symm ⟨p, hp⟩,
      liftAvoidArrowTotalPath_avoidArrowTotalPathEquiv_symm α ⟨p, hp⟩⟩⟩

end ArrowAvoidanceAndSubquiver

section OverlapsAndWitnesses

variable {V : Type u} [Quiver.{v} V]

/-- Two indexed paths `(x, y)` overlap (in functional order) when there exist `r₁, r₂, r₃` with
`0 < r₂.2.2.length`, `r₁.mul? r₂ = some x`, and `r₂.mul? r₃ = some y`. -/
def Overlaps (x y : TotalPath V) : Prop :=
  ∃ r₁ r₂ r₃ : TotalPath V, 0 < r₂.2.2.length ∧ r₁.mul? r₂ = some x ∧ r₂.mul? r₃ = some y

/-- Defining equation for `TauCeti.Quiver.TotalPath.Overlaps`. -/
theorem overlaps_def (x y : TotalPath V) :
    Overlaps x y =
      ∃ r₁ r₂ r₃ : TotalPath V, 0 < r₂.2.2.length ∧ r₁.mul? r₂ = some x ∧ r₂.mul? r₃ = some y :=
  (rfl)

/-- `(x, y)` overlap iff there is a positive-length common factor `r₂` with `r₁.mul? r₂ = some x`
and `r₂.mul? r₃ = some y`. -/
@[simp, grind =] theorem overlaps_iff {x y : TotalPath V} :
    Overlaps x y ↔
      ∃ r₁ r₂ r₃ : TotalPath V, 0 < r₂.2.2.length ∧ r₁.mul? r₂ = some x ∧ r₂.mul? r₃ = some y :=
  Iff.rfl

/-- `HasCommonExtension x y u v` holds when `x.mul? v` and `u.mul? y` are both `some w`. -/
def HasCommonExtension (x y u v : TotalPath V) : Prop :=
  ∃ w : TotalPath V, x.mul? v = some w ∧ u.mul? y = some w

/-- Defining equation for `TauCeti.Quiver.TotalPath.HasCommonExtension`. -/
theorem hasCommonExtension_def (x y u v : TotalPath V) :
    HasCommonExtension x y u v = ∃ w : TotalPath V, x.mul? v = some w ∧ u.mul? y = some w := (rfl)

/-- `HasCommonExtension x y u v` iff `x.mul? v = some w` and `u.mul? y = some w` for some `w`. -/
@[simp, grind =] theorem hasCommonExtension_iff {x y u v : TotalPath V} :
    HasCommonExtension x y u v ↔ ∃ w : TotalPath V, x.mul? v = some w ∧ u.mul? y = some w :=
  Iff.rfl

/-- `(u, v)` is an overlap witness for `(x, y)` when `HasCommonExtension x y u v`,
`¬ IsSubpath x u`, and `¬ IsSubpath y v`. -/
def IsOverlapWitness (x y u v : TotalPath V) : Prop :=
  HasCommonExtension x y u v ∧ ¬ IsSubpath x u ∧ ¬ IsSubpath y v

/-- Defining equation for `TauCeti.Quiver.TotalPath.IsOverlapWitness`. -/
theorem isOverlapWitness_def (x y u v : TotalPath V) :
    IsOverlapWitness x y u v = (HasCommonExtension x y u v ∧ ¬IsSubpath x u ∧ ¬IsSubpath y v) :=
  (rfl)

/-- `(u, v)` is an overlap witness for `(x, y)` iff `HasCommonExtension x y u v`,
`¬ IsSubpath x u`, and `¬ IsSubpath y v`. -/
@[simp, grind =] theorem isOverlapWitness_iff {x y u v : TotalPath V} :
    IsOverlapWitness x y u v ↔ HasCommonExtension x y u v ∧ ¬IsSubpath x u ∧ ¬IsSubpath y v :=
  Iff.rfl

/-- No stationary path `nil v` overlaps on the left with any total path. -/
theorem not_overlaps_nil_left (v : V) (y : TotalPath V) : ¬ Overlaps (nil v) y := by
  rintro ⟨r₁, r₂, -, hr₂, hx, -⟩
  have hlen := length_eq_add_of_mul?_eq_some hx; rw [length_nil] at hlen; omega

/-- No stationary path `nil v` overlaps on the right with any total path. -/
theorem not_overlaps_nil_right (x : TotalPath V) (v : V) : ¬ Overlaps x (nil v) := by
  rintro ⟨-, r₂, r₃, hr₂, -, hy⟩
  have hlen := length_eq_add_of_mul?_eq_some hy; rw [length_nil] at hlen; omega

/-- `(x, y)` overlap iff there exist `u, v` with `HasCommonExtension x y u v` and
`u.2.2.length < x.2.2.length`. -/
theorem overlaps_iff_exists_commonExtension_length_lt {x y : TotalPath V} :
    Overlaps x y ↔ ∃ u v, HasCommonExtension x y u v ∧ u.2.2.length < x.2.2.length := by
  constructor
  · rintro ⟨r₁, r₂, r₃, hr₂, hx, hy⟩
    have hcomp := (snd_fst_eq_fst_of_mul?_eq_some hy).trans (fst_of_mul?_eq_some hx).symm
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (isSome_mul?_iff.mpr hcomp)
    have hassoc := mul?_assoc r₁ r₂ r₃
    rw [hx, Option.bind_some, hy, Option.bind_some, hw] at hassoc
    have hxlen := length_eq_add_of_mul?_eq_some hx
    exact ⟨r₁, r₃, ⟨w, hw, hassoc.symm⟩, by omega⟩
  · rintro ⟨u, v, ⟨w, hxv, huy⟩, hlt⟩
    obtain ⟨r₂, ⟨hur₂, hr₂v⟩, -⟩ := levi_left huy hxv hlt.le
    have hxlen := length_eq_add_of_mul?_eq_some hur₂
    exact ⟨u, r₂, v, by omega, hur₂, hr₂v⟩

/-- Every overlap witness `(u, v)` for `(x, y)` satisfies `u.2.2.length < x.2.2.length`. -/
protected theorem IsOverlapWitness.length_lt_left {x y u v : TotalPath V}
    (h : IsOverlapWitness x y u v) : u.2.2.length < x.2.2.length := by
  obtain ⟨⟨w, hxv, huy⟩, hnxu, -⟩ := h
  by_contra! hle
  obtain ⟨r, ⟨hxr, -⟩, -⟩ := levi_left hxv huy hle
  exact hnxu (isSubpath_of_isSuffix ⟨r, hxr⟩)

/-- Every overlap witness `(u, v)` for `(x, y)` satisfies `v.2.2.length < y.2.2.length`. -/
protected theorem IsOverlapWitness.length_lt_right {x y u v : TotalPath V}
    (h : IsOverlapWitness x y u v) : v.2.2.length < y.2.2.length := by
  have hu := h.length_lt_left; obtain ⟨⟨w, hxv, huy⟩, -, -⟩ := h
  have h₁ := length_eq_add_of_mul?_eq_some hxv; have h₂ := length_eq_add_of_mul?_eq_some huy; omega

/-- `(x, y)` overlap if and only if `(x, y)` admit an overlap witness `(u, v)`. -/
theorem overlaps_iff_exists_isOverlapWitness {x y : TotalPath V} :
    Overlaps x y ↔ ∃ u v : TotalPath V, IsOverlapWitness x y u v := by
  rw [overlaps_iff_exists_commonExtension_length_lt]
  refine ⟨?_, fun ⟨u, v, h⟩ ↦ ⟨u, v, h.1, h.length_lt_left⟩⟩
  rintro ⟨u, v, ⟨w, hxv, huy⟩, hlt⟩
  have h₁ := length_eq_add_of_mul?_eq_some hxv; have h₂ := length_eq_add_of_mul?_eq_some huy
  exact ⟨u, v, ⟨w, hxv, huy⟩, fun hxu ↦ by have := hxu.length_le; omega,
    fun hyv ↦ by have := hyv.length_le; omega⟩

/-- On a finite quiver with finite hom-sets, the set of overlap witnesses for `(x, y)` is finite. -/
theorem finite_setOf_isOverlapWitness [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (x y : TotalPath V) :
    {p : TotalPath V × TotalPath V | IsOverlapWitness x y p.1 p.2}.Finite :=
  ((TauCeti.Quiver.finite_setOf_length_lt x.2.2.length).prod
      (TauCeti.Quiver.finite_setOf_length_lt y.2.2.length)).subset
    fun p h ↦ ⟨IsOverlapWitness.length_lt_left (u := p.1) (v := p.2) h,
      IsOverlapWitness.length_lt_right (u := p.1) (v := p.2) h⟩

/-- Right non-overlap propagation: if `¬ Overlaps x y`, `¬ IsSubpath y x`, and `y.mul? d = some yd`,
then `¬ Overlaps x yd`. -/
theorem not_overlaps_of_mul?_eq_some_right {x y d yd : TotalPath V} (hno : ¬ Overlaps x y)
    (hnsub : ¬ IsSubpath y x) (hyd : y.mul? d = some yd) : ¬ Overlaps x yd := by
  rintro ⟨r₁, r₂, r₃, hr₂, hx, hryd⟩
  by_cases hle : r₂.2.2.length ≤ y.2.2.length
  · obtain ⟨w, ⟨hr₂w, -⟩, -⟩ := levi_left hryd hyd hle; exact hno ⟨r₁, r₂, w, hr₂, hx, hr₂w⟩
  · obtain ⟨w, ⟨hyw, -⟩, -⟩ := levi_left hyd hryd (by omega)
    exact hnsub ⟨r₁, w, by rw [mul?_assoc, hyw, Option.bind_some, hx]⟩

/-- Left non-overlap propagation: if `¬ Overlaps x y`, `¬ IsSubpath x y`, and `c.mul? x = some cx`,
then `¬ Overlaps cx y`. -/
theorem not_overlaps_of_mul?_eq_some_left {x y c cx : TotalPath V} (hno : ¬ Overlaps x y)
    (hnsub : ¬ IsSubpath x y) (hcx : c.mul? x = some cx) : ¬ Overlaps cx y := by
  rintro ⟨r₁, r₂, r₃, hr₂, hcxr, hy⟩
  by_cases hle : r₂.2.2.length ≤ x.2.2.length
  · obtain ⟨w, ⟨hwr₂, -⟩, -⟩ := levi_right hcxr hcx hle; exact hno ⟨w, r₂, r₃, hr₂, hwr₂, hy⟩
  · obtain ⟨w, ⟨hwx, -⟩, -⟩ := levi_right hcx hcxr (by omega)
    exact hnsub ⟨w, r₃, by rw [hwx, Option.bind_some, hy]⟩

end OverlapsAndWitnesses

section TwoVertexWitnesses

/-- Nontrivial two-vertex quiver carrier `{v₀, v₁}` equipped with a self-loop at `v₀` and cycle
arrows between `v₀` and `v₁`. -/
inductive TwoVertexQuiver : Type
  | /-- Vertex `0`, carrying a self-loop. -/ v₀ : TwoVertexQuiver
  | /-- Vertex `1`. -/ v₁ : TwoVertexQuiver
  deriving DecidableEq

/-- Directed arrows of `TwoVertexQuiver`: `loop₀ : v₀ ⟶ v₀`, `to₁ : v₀ ⟶ v₁`, `to₀ : v₁ ⟶ v₀`. -/
inductive TwoVertexArrow : TwoVertexQuiver → TwoVertexQuiver → Type
  | /-- Self-loop at `v₀`. -/ loop₀ : TwoVertexArrow .v₀ .v₀
  | /-- Arrow from `v₀` to `v₁`. -/ to₁ : TwoVertexArrow .v₀ .v₁
  | /-- Arrow from `v₁` to `v₀`. -/ to₀ : TwoVertexArrow .v₁ .v₀

/-- `TwoVertexQuiver` is nontrivial since `v₀ ≠ v₁`. -/
instance instNontrivialTwoVertexQuiver : Nontrivial TwoVertexQuiver := ⟨⟨.v₀, .v₁, by decide⟩⟩

/-- Canonical quiver structure on `TwoVertexQuiver`. -/
instance instQuiverTwoVertexQuiver : Quiver TwoVertexQuiver := ⟨TwoVertexArrow⟩

/-- The total path space of `TwoVertexQuiver` is nontrivial. -/
instance instNontrivialTotalPathTwoVertexQuiver : Nontrivial (TotalPath TwoVertexQuiver) :=
  ⟨⟨nil .v₀, nil .v₁, fun h ↦ by cases (Sigma.mk.inj h).1⟩⟩

namespace TwoVertexQuiver

private abbrev e₀ : (.v₀ : TwoVertexQuiver) ⟶ .v₀ := TwoVertexArrow.loop₀

private abbrev e₀₁ : (.v₀ : TwoVertexQuiver) ⟶ .v₁ := TwoVertexArrow.to₁

private abbrev e₁₀ : (.v₁ : TwoVertexQuiver) ⟶ .v₀ := TwoVertexArrow.to₀

/-- Bundled self-loop `(v₀, v₀, loop₀)` in `Quiver.Total TwoVertexQuiver`. -/
def loopArrow : _root_.Quiver.Total TwoVertexQuiver := ⟨.v₀, .v₀, e₀⟩

/-- Single-arrow loop path at `v₀` in `TwoVertexQuiver`. -/
def loopPath : TotalPath TwoVertexQuiver := ofHom e₀

/-- Length-two squared loop path at `v₀` in `TwoVertexQuiver`. -/
def loopSqPath : TotalPath TwoVertexQuiver := ⟨.v₀, .v₀, e₀.toPath.loopPow 2⟩

/-- Single-arrow path `v₀ ⟶ v₁` in `TwoVertexQuiver`. -/
def path₀₁ : TotalPath TwoVertexQuiver := ofHom e₀₁

/-- Single-arrow path `v₁ ⟶ v₀` in `TwoVertexQuiver`. -/
def path₁₀ : TotalPath TwoVertexQuiver := ofHom e₁₀

/-- Length-two cycle `path₀₁ * path₁₀` based at `v₁` in `TwoVertexQuiver`. -/
def cycle₁₀₁ : TotalPath TwoVertexQuiver := ⟨.v₁, .v₁, e₁₀.toPath.comp e₀₁.toPath⟩

/-- Length-two cycle `path₁₀ * path₀₁` based at `v₀` in `TwoVertexQuiver`. -/
def cycle₀₁₀ : TotalPath TwoVertexQuiver := ⟨.v₀, .v₀, e₀₁.toPath.comp e₁₀.toPath⟩

/-- The length-two cycles `cycle₁₀₁` and `cycle₀₁₀` are distinct. -/
theorem cycle₁₀₁_ne_cycle₀₁₀ : cycle₁₀₁ ≠ cycle₀₁₀ := fun h ↦ by cases (Sigma.mk.inj h).1

/-- Positive witness for `IsProperSubpath`: `loopPath` is a proper subpath of `loopSqPath`. -/
theorem isProperSubpath_loopPath_loopSqPath : IsProperSubpath loopPath loopSqPath := by
  refine isProperSubpath_iff_length_lt.mpr ⟨isSubpath_of_isPrefix ⟨loopPath, ?_⟩, ?_⟩
  · simp [loopPath, loopSqPath, ofHom_def, Path.loopPow_succ, Hom.toPath]
  · simp [loopPath, loopSqPath]

/-- Negative witness for `IsProperSubpath`: `loopSqPath` is not a proper subpath of `loopPath`. -/
theorem not_isProperSubpath_loopSqPath_loopPath : ¬ IsProperSubpath loopSqPath loopPath := by
  rw [isProperSubpath_iff_length_lt]; rintro ⟨-, hlt⟩; simp [loopPath, loopSqPath] at hlt

/-- Positive witness for `AvoidsArrow`: `path₀₁` avoids `loopArrow`. -/
theorem avoidsArrow_loopArrow_path₀₁ : AvoidsArrow loopArrow path₀₁ := by
  rw [avoidsArrow_iff, path₀₁, containsArrow_ofHom_iff, loopArrow]
  intro h; cases (Total.mk.inj h).2.1

/-- Negative witness for `AvoidsArrow`: `loopPath` does not avoid `loopArrow`. -/
theorem not_avoidsArrow_loopArrow_loopPath : ¬ AvoidsArrow loopArrow loopPath := by
  rw [avoidsArrow_iff, not_not, loopPath, containsArrow_ofHom_iff, loopArrow]

/-- Positive witness for `IsOverlapWitness`: `(path₀₁, path₀₁)` is an overlap witness for
`(cycle₁₀₁, cycle₀₁₀)`. -/
theorem isOverlapWitness_cycle₁₀₁_cycle₀₁₀ :
    IsOverlapWitness cycle₁₀₁ cycle₀₁₀ path₀₁ path₀₁ := by
  refine ⟨⟨⟨.v₀, .v₁, (e₀₁.toPath.comp e₁₀.toPath).comp e₀₁.toPath⟩,
    by simp [cycle₁₀₁, path₀₁, ofHom_def], by simp [cycle₀₁₀, path₀₁, ofHom_def]⟩,
    fun h ↦ by have hle := h.length_le; simp [cycle₁₀₁, path₀₁] at hle,
    fun h ↦ by have hle := h.length_le; simp [cycle₀₁₀, path₀₁] at hle⟩

/-- Positive witness for `Overlaps`: `(cycle₁₀₁, cycle₀₁₀)` overlap. -/
theorem overlaps_cycle₁₀₁_cycle₀₁₀ : Overlaps cycle₁₀₁ cycle₀₁₀ :=
  overlaps_iff_exists_isOverlapWitness.mpr ⟨path₀₁, path₀₁, isOverlapWitness_cycle₁₀₁_cycle₀₁₀⟩

/-- Negative witness for `Overlaps`: `(loopSqPath, path₁₀)` do not overlap. -/
theorem not_overlaps_loopSqPath_path₁₀ : ¬ Overlaps loopSqPath path₁₀ := by
  rintro ⟨r₁, r₂, r₃, hr₂, hx, hy⟩
  obtain ⟨α, hα⟩ := exists_containsArrow_of_length_pos hr₂
  have hα_loop : ContainsArrow α loopSqPath := IsSubpath.trans hα (isSubpath_of_isPrefix ⟨r₁, hx⟩)
  rw [loopSqPath, containsArrow_toPath_loopPow_iff (by decide : 0 < 2)] at hα_loop
  subst hα_loop
  have hα_p₁₀ : ContainsArrow loopArrow path₁₀ :=
    IsSubpath.trans hα (isSubpath_of_isSuffix ⟨r₃, hy⟩)
  rw [path₁₀, containsArrow_ofHom_iff, loopArrow] at hα_p₁₀
  cases (Total.mk.inj hα_p₁₀).1

/-- Negative witness for `IsOverlapWitness`: `(loopSqPath, path₁₀)` admit no overlap witness. -/
theorem not_isOverlapWitness_loopSqPath_path₁₀ (u v : TotalPath TwoVertexQuiver) :
    ¬ IsOverlapWitness loopSqPath path₁₀ u v :=
  fun h ↦ not_overlaps_loopSqPath_path₁₀ (overlaps_iff_exists_isOverlapWitness.mpr ⟨u, v, h⟩)

end TwoVertexQuiver

end TwoVertexWitnesses

end TauCeti.Quiver.TotalPath
