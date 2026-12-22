module

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import PaperLib.Combinatorics.Quiver.Subpath

import Mathlib.Data.Nat.GCD.Basic

/-!
# Primitive Closed Paths and Fine–Wilf Period Reduction

This module develops primitive closed paths (`Quiver.Path.IsPrimitiveClosed`), Euclidean period
reduction for periodic infinite rays (`Quiver.InfinitePath.drop_gcd`), unique primitive root
factorization (`Quiver.Path.existsUnique_isPrimitiveClosed_eq_loopPow`), and prepend-prefix
uniqueness (`Quiver.Path.eq_loopPow_of_prependPath_periodicInfinitePath_eq`) over an arbitrary
universe-polymorphic quiver `V` (`Quiver.{v} V`).

## Main declarations

* `Quiver.Path.loopPow_succ'`, `Quiver.Path.loopPow_loopPow`, `Quiver.Path.IsPrimitiveClosed`,
  `Quiver.Path.isPrimitiveClosed_toPath`, `Quiver.Path.IsReturnPath.isPrimitiveClosed`,
  `Quiver.Path.IsCycle.isPrimitiveClosed`, `Quiver.Path.periodicInfinitePath_cast`.
* `Quiver.InfinitePath.drop_gcd`, `Quiver.InfinitePath.prefixPath_mul_eq_loopPow`,
  `Quiver.InfinitePath.eq_periodicInfinitePath_of_drop_eq`,
  `Quiver.InfinitePath.exists_prefixPath_toTotalList_ne`.
* `Quiver.Path.exists_isPrimitiveClosed_eq_loopPow`,
  `Quiver.Path.eq_of_isPrimitiveClosed_periodicInfinitePath_eq`,
  `Quiver.Path.existsUnique_isPrimitiveClosed_eq_loopPow`,
  `Quiver.Path.eq_loopPow_of_prependPath_periodicInfinitePath_eq`.

## References

* Shigeru Kuroda, Tran Giang Nam, *Anick type automorphisms and new irreducible representations
  of Leavitt path algebras*, arXiv:2103.00698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Quiver

/-! ### 1. Auxiliary `Path` cast, `loopPow`, and `toTotalList` identities -/

namespace Path

section PrefixAndLoopPow

variable {V : Type u} [Quiver.{v} V]

/-- Casting a path along vertex equalities preserves its bundled arrow list `toTotalList`. -/
@[simp]
theorem toTotalList_cast {a a' b b' : V} (ha : a = a') (hb : b = b') (p : Path a b) :
    (p.cast ha hb).toTotalList = p.toTotalList := by
  subst ha hb; rfl

/-- Casting a path along vertex equalities preserves `vertexAt`. -/
@[simp]
theorem vertexAt_cast {a a' b b' : V} (ha : a = a') (hb : b = b') (p : Path a b) (k : ℕ) :
    (p.cast ha hb).vertexAt k = p.vertexAt k := by
  subst ha hb; rfl

private lemma comp_cast_right {a b c c' : V} (p : Path a b) (q : Path b c) (hc : c = c') :
    p.comp (q.cast rfl hc) = (p.comp q).cast rfl hc := by
  subst hc; rfl

/-- Left-factorization of `loopPow (n + 1)`: `c^(n + 1) = c * c^n`. -/
theorem loopPow_succ' {a : V} (c : Path a a) (n : ℕ) :
    c.loopPow (n + 1) = c.comp (c.loopPow n) := by
  rw [Nat.add_comm, loopPow_add, loopPow_succ, loopPow_zero, Path.nil_comp]

/-- Nested loop powers multiply exponents: `(r^k)^m = r^(k * m)`. -/
theorem loopPow_loopPow {a : V} (r : Path a a) (k m : ℕ) :
    (r.loopPow k).loopPow m = r.loopPow (k * m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [loopPow_succ, ih, Nat.mul_succ, loopPow_add]

/-- The bundled arrow list of `c.loopPow n` is the `n`-fold repetition of `c.toTotalList`. -/
theorem toTotalList_loopPow {a : V} (c : Path a a) (n : ℕ) :
    (c.loopPow n).toTotalList = (List.replicate n c.toTotalList).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [loopPow_succ', toTotalList_comp, ih, List.replicate_succ, List.flatten_cons]

/-- Evaluating `vertexAt` at the boundary `p.length` of a concatenation `p.comp q` yields the
midpoint vertex `b`. -/
@[simp, grind =]
theorem vertexAt_comp_left {a b c : V} (p : Path a b) (q : Path b c) :
    (p.comp q).vertexAt p.length = b := by
  induction q with
  | nil => rw [comp_nil, vertexAt_length]
  | cons q' e ih => rw [comp_cons, vertexAt_cons_of_le (p.comp q') e (by simp), ih]

/-- The bundled arrow list of `p : Path u w` at step `i < p.length` is
`⟨p.vertexAt i, p.vertexAt (i + 1), p.arrowAt hi⟩`. -/
theorem toTotalList_getElem_eq {u : V} :
    ∀ {w : V} (p : Path u w) {i : ℕ} (hi : i < p.length),
      p.toTotalList[i]'(by simpa [length_toTotalList] using hi) =
        ⟨p.vertexAt i, p.vertexAt (i + 1), p.arrowAt hi⟩
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, .cons q e, i, hi => by
    have hqlen : (q.cons e).toTotalList = q.toTotalList ++ [⟨_, _, e⟩] := toTotalList_cons q e
    by_cases hlt : i < q.length
    · have hqi : i < q.toTotalList.length := by rw [length_toTotalList]; exact hlt
      have hget : (q.cons e).toTotalList[i]'(by simpa [length_toTotalList] using hi) =
          q.toTotalList[i]'hqi := by
        simpa [hqlen] using List.getElem_append_left hqi
      have har : (q.cons e).arrowAt hi = (q.arrowAt hlt).cast
          (vertexAt_cons_of_le q e (Nat.le_of_lt hlt)).symm
          (vertexAt_cons_of_le q e hlt).symm := dite_eq_left hlt
      rw [hget, toTotalList_getElem_eq q hlt, har]
      exact Total.ext (vertexAt_cons_of_le q e (Nat.le_of_lt hlt)).symm
        (vertexAt_cons_of_le q e hlt).symm (Hom.cast_heq _ _ _).symm
    · have hiq : i = q.length := by simp only [length_cons] at hi; omega
      subst hiq
      have hget : (q.cons e).toTotalList[q.length]'(by simp [length_toTotalList]) =
          ⟨_, _, e⟩ := by
        simp [hqlen, length_toTotalList]
      have har : (q.cons e).arrowAt hi = e.cast
          (by rw [vertexAt_cons_of_le q e (le_refl _), vertexAt_length])
          (by rw [vertexAt_cons_of_gt q e (Nat.lt_succ_self _)]) :=
        dite_eq_right (lt_irrefl q.length)
      rw [hget, har]
      exact Total.ext ((vertexAt_cons_of_le q e (le_refl _)).trans (vertexAt_length q)).symm
        (vertexAt_cons_of_gt q e (Nat.lt_succ_self _)).symm (Hom.cast_heq _ _ _).symm

private lemma arrowAt_index_heq {u w : V} (p : Path u w) {i j : ℕ} (hij : i = j)
    (hi : i < p.length) (hj : j < p.length) : p.arrowAt hi ≍ p.arrowAt hj := by
  subst hij; rfl

private lemma exists_comp_of_append_eq_toTotalList {a b : V} {p : Path a b}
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

end PrefixAndLoopPow

end Path

/-! ### 2. Prefix, prepend, and Euclidean period reduction on `InfinitePath` -/

namespace InfinitePath

section PrefixAndPrepend

variable {V : Type u} [Quiver.{v} V]

private lemma arrow_index_heq (γ : InfinitePath V) {i j : ℕ} (h : i = j) :
    γ.arrow i ≍ γ.arrow j := by
  subst h; rfl

/-- The `0`-th vertex of `γ.drop n` is `γ.vertex n`. -/
theorem drop_vertex_zero (γ : InfinitePath V) (n : ℕ) : (γ.drop n).vertex 0 = γ.vertex n := by
  simp

/-- From `γ.drop d = γ`, the `d`-th vertex of `γ` equals `γ.vertex 0`. -/
theorem vertex_eq_zero_of_drop_eq {γ : InfinitePath V} {d : ℕ} (hd : γ.drop d = γ) :
    γ.vertex d = γ.vertex 0 :=
  (γ.drop_vertex_zero d).symm.trans (congrArg (fun δ : InfinitePath V ↦ δ.vertex 0) hd)

/-- The `0`-th vertex of `γ.prependPath p` is the source vertex `u` of `p`. -/
@[simp]
theorem vertex_zero_prependPath (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) :
    (γ.prependPath p).vertex 0 = u :=
  (head_def _).symm.trans (head_prependPath γ p)

/-- Prepending any zero-length path `p : Path u (γ.vertex 0)` leaves `γ` unchanged. -/
theorem prependPath_of_length_zero (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0))
    (hp : p.length = 0) : γ.prependPath p = γ := by
  have hdrop := drop_length_prependPath γ p
  rw [hp, drop_zero] at hdrop
  exact hdrop

/-- At index `p.length`, `(γ.prependPath p).vertex p.length` equals `γ.vertex 0`. -/
theorem drop_vertex_length_prependPath (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) :
    (γ.prependPath p).vertex p.length = γ.vertex 0 :=
  ((γ.prependPath p).drop_vertex_zero p.length).symm.trans
    (congrArg (fun δ : InfinitePath V ↦ δ.vertex 0) (γ.drop_length_prependPath p))

/-- The `i`-th bundled arrow of `γ.prefixPath n` is `⟨γ.vertex i, γ.vertex (i + 1), γ.arrow i⟩`. -/
theorem toTotalList_prefixPath_getElem (γ : InfinitePath V) (n : ℕ) {i : ℕ} (hi : i < n) :
    (γ.prefixPath n).toTotalList[i]'(by
        simpa [Path.length_toTotalList, length_prefixPath] using hi) =
      ⟨γ.vertex i, γ.vertex (i + 1), γ.arrow i⟩ := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases hin : i < n
    · have hlen : i < (γ.prefixPath n).toTotalList.length := by
        rw [Path.length_toTotalList, length_prefixPath]; exact hin
      have hget : (γ.prefixPath (n + 1)).toTotalList[i]'(by
          simpa [Path.length_toTotalList, length_prefixPath] using hi) =
          (γ.prefixPath n).toTotalList[i]'hlen := by
        simp only [prefixPath_succ, Path.toTotalList_cons]
        exact List.getElem_append_left hlen
      exact hget.trans (ih hin)
    · obtain rfl : i = n := by omega
      simp [prefixPath_succ, Path.toTotalList_cons, Path.length_toTotalList, length_prefixPath]

/-- Splitting `γ.prefixPath (m + n)` into `γ.prefixPath m` and `(γ.drop m).prefixPath n`
at the level of bundled arrow lists. -/
theorem toTotalList_prefixPath_add (γ : InfinitePath V) (m n : ℕ) :
    (γ.prefixPath (m + n)).toTotalList =
      (γ.prefixPath m).toTotalList ++ ((γ.drop m).prefixPath n).toTotalList := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, prefixPath_succ, Path.toTotalList_cons, ih, prefixPath_succ,
      Path.toTotalList_cons, ← List.append_assoc]
    congr 1
    exact congrArg (fun x ↦ [x]) <|
      Total.ext ((congrArg γ.vertex (Nat.add_comm m n)).trans (γ.drop_vertex m n).symm)
        ((congrArg γ.vertex (by omega)).trans (γ.drop_vertex m (n + 1)).symm)
        ((arrow_index_heq γ (Nat.add_comm m n)).trans (γ.drop_arrow_heq m n).symm)

/-- Two infinite rays coincide if all their finite prefix arrow lists coincide. -/
theorem eq_of_forall_toTotalList_prefixPath_eq {γ₁ γ₂ : InfinitePath V}
    (h : ∀ n : ℕ, (γ₁.prefixPath n).toTotalList = (γ₂.prefixPath n).toTotalList) :
    γ₁ = γ₂ := by
  refine ext_of_heq (fun n ↦ ?_) (fun n ↦ ?_) <;>
  · have hlen1 : n < (γ₁.prefixPath (n + 1)).toTotalList.length := by
      rw [Path.length_toTotalList, length_prefixPath]; exact Nat.lt_succ_self n
    have hlen2 : n < (γ₂.prefixPath (n + 1)).toTotalList.length := by
      rw [Path.length_toTotalList, length_prefixPath]; exact Nat.lt_succ_self n
    have hget := congrArg (fun l : List (Total V) ↦ l[n]?) (h (n + 1))
    rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, Option.some.injEq] at hget
    rw [toTotalList_prefixPath_getElem γ₁ (n + 1) (Nat.lt_succ_self n),
      toTotalList_prefixPath_getElem γ₂ (n + 1) (Nat.lt_succ_self n)] at hget
    first | exact (Total.mk.inj hget).1 | exact (Total.mk.inj hget).2.2

/-- **Eventual prefix distinction**: distinct infinite rays have unequal prefix arrow lists for
all sufficiently large prefix lengths. -/
theorem exists_prefixPath_toTotalList_ne {γ₁ γ₂ : InfinitePath V} (hne : γ₁ ≠ γ₂) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      (γ₁.prefixPath m).toTotalList ≠ (γ₂.prefixPath m).toTotalList := by
  have hne_all : ¬ ∀ n : ℕ, (γ₁.prefixPath n).toTotalList = (γ₂.prefixPath n).toTotalList :=
    fun hall ↦ hne (eq_of_forall_toTotalList_prefixPath_eq hall)
  push Not at hne_all
  obtain ⟨n, hn⟩ := hne_all
  refine ⟨n, fun m hnm heq ↦ hn ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [toTotalList_prefixPath_add, toTotalList_prefixPath_add] at heq
  exact (List.append_inj heq (by simp [Path.length_toTotalList])).1

private lemma cons_drop_succ (γ : InfinitePath V) (n : ℕ) :
    (γ.drop (n + 1)).cons ((γ.arrow n).cast rfl (γ.drop_vertex_zero (n + 1)).symm) =
      γ.drop n := by
  refine ext_of_heq (fun k ↦ ?_) (fun k ↦ ?_)
  · cases k with | zero => simp | succ k => simp [Nat.add_assoc, Nat.add_comm 1 n]
  · cases k with
    | zero =>
      rw [cons_arrow_zero]
      exact (Hom.cast_heq _ _ _).trans
        ((arrow_index_heq γ (Nat.zero_add n).symm).trans (γ.drop_arrow_heq n 0).symm)
    | succ k =>
      rw [cons_arrow_succ]
      exact (γ.drop_arrow_heq (n + 1) k).trans <|
        (arrow_index_heq γ (by omega)).trans (γ.drop_arrow_heq n (k + 1)).symm

private lemma cast_cons_right {u x w w' : V} (p : Path u x) (e : x ⟶ w) (h : w = w') :
    (p.cons e).cast rfl h = p.cons (e.cast rfl h) := by
  subst h; rfl

private lemma prependPath_cons_cast (γ : InfinitePath V) {u b : V} (p : Path u b)
    (e : b ⟶ γ.vertex 0) :
    γ.prependPath (p.cons e) =
      (γ.cons e).prependPath (p.cast rfl (cons_vertex_zero γ e).symm) :=
  prependPath_cons γ p e

private lemma prependPath_cast_target {γ₁ γ₂ : InfinitePath V} (hγ : γ₁ = γ₂) {u w : V}
    (p : Path u w) (h₁ : w = γ₁.vertex 0) (h₂ : w = γ₂.vertex 0) :
    γ₁.prependPath (p.cast rfl h₁) = γ₂.prependPath (p.cast rfl h₂) := by
  cases hγ; rfl

private lemma prependPath_cast_source (γ : InfinitePath V) {u u' : V} (ha : u = u')
    (p : Path u (γ.vertex 0)) :
    γ.prependPath (p.cast ha rfl) = γ.prependPath p := by
  subst ha; rfl

private lemma toTotalList_prefixPath_prependPath {u : V} :
    ∀ {w : V} (p : Path u w) (γ : InfinitePath V) (h : w = γ.vertex 0),
      ((γ.prependPath (p.cast rfl h)).prefixPath p.length).toTotalList = p.toTotalList
  | _, .nil, γ, _ => by simp
  | _, .cons p' e, γ, h => by
    have hlen_p : (p'.cast rfl (cons_vertex_zero γ (e.cast rfl h)).symm).length = p'.length :=
      Path.length_cast _ _ _
    rw [cast_cons_right p' e h, prependPath_cons_cast, Path.length_cons,
      toTotalList_prefixPath_add, ← hlen_p, drop_length_prependPath]
    have ih := toTotalList_prefixPath_prependPath p' (γ.cons (e.cast rfl h))
      (cons_vertex_zero γ (e.cast rfl h)).symm
    rw [hlen_p, ih, Path.toTotalList_cons]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi0 : i = 0 := by simpa [Path.length_toTotalList, length_prefixPath] using hi
    subst hi0
    rw [toTotalList_prefixPath_getElem (γ.cons (e.cast rfl h)) 1 Nat.one_pos]
    simp only [List.getElem_singleton, cons_vertex_zero, cons_arrow_zero]
    exact Total.ext rfl (by simp [h]) (Hom.cast_heq rfl h e)

/-- The prefix of length `p.length` along `γ.prependPath p` recovers `p`. -/
@[simp, grind =]
theorem prefixPath_length_prependPath (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) :
    ((γ.prependPath p).prefixPath p.length).cast (vertex_zero_prependPath γ p)
        (drop_vertex_length_prependPath γ p) = p := by
  apply Path.toTotalList_injective
  rw [Path.toTotalList_cast]
  have h := toTotalList_prefixPath_prependPath p γ rfl
  rwa [Path.cast_rfl_rfl] at h

/-- Concatenating `p` and `q` before prepending onto `γ` equals prepending `q` then `p`. -/
theorem prependPath_comp (γ : InfinitePath V) {u w : V} (p : Path u w)
    (q : Path w (γ.vertex 0)) :
    γ.prependPath (p.comp q) =
      (γ.prependPath q).prependPath (p.cast rfl (vertex_zero_prependPath γ q).symm) := by
  suffices hgen : ∀ (γ : InfinitePath V) {z : V} (q : Path w z) (hz : z = γ.vertex 0),
      γ.prependPath ((p.comp q).cast rfl hz) =
        (γ.prependPath (q.cast rfl hz)).prependPath
          (p.cast rfl (vertex_zero_prependPath γ (q.cast rfl hz)).symm) from
    hgen γ q rfl
  intro γ z q hz
  induction q generalizing γ with
  | nil =>
    rw [Path.comp_nil]
    exact (prependPath_cast_target
      (prependPath_of_length_zero γ ((Path.nil : Path w w).cast rfl hz)
        (by simp [Path.length_cast]))
      p _ hz).symm
  | cons q' e ih =>
    have hq_step : γ.prependPath ((q'.cons e).cast rfl hz) =
        (γ.cons (e.cast rfl hz)).prependPath
          (q'.cast rfl (cons_vertex_zero γ (e.cast rfl hz)).symm) := by
      rw [cast_cons_right q' e hz, prependPath_cons_cast]
    have hR := prependPath_cast_target hq_step p
      (vertex_zero_prependPath γ ((q'.cons e).cast rfl hz)).symm
      (vertex_zero_prependPath (γ.cons (e.cast rfl hz))
        (q'.cast rfl (cons_vertex_zero γ (e.cast rfl hz)).symm)).symm
    rw [hR, Path.comp_cons, cast_cons_right (p.comp q') e hz, prependPath_cons_cast]
    have hih := ih (γ.cons (e.cast rfl hz)) (cons_vertex_zero γ (e.cast rfl hz)).symm
    rwa [← Path.comp_cast_right] at hih

/-- Left-cancellation for `prependPath` at equal path lengths. -/
theorem eq_of_prependPath_eq_of_length_eq {γ₁ γ₂ : InfinitePath V} {u : V}
    {p₁ : Path u (γ₁.vertex 0)} {p₂ : Path u (γ₂.vertex 0)}
    (heq : γ₁.prependPath p₁ = γ₂.prependPath p₂) (hlen : p₁.length = p₂.length) :
    γ₁ = γ₂ ∧ HEq p₁ p₂ := by
  have hdrop : γ₁ = γ₂ := by
    have := congrArg (fun δ ↦ δ.drop p₁.length) heq
    rwa [drop_length_prependPath, hlen, drop_length_prependPath] at this
  subst hdrop
  refine ⟨rfl, ?_⟩
  have hpre : ((γ₁.prependPath p₁).prefixPath p₁.length).toTotalList =
      ((γ₁.prependPath p₂).prefixPath p₂.length).toTotalList := by
    rw [heq, hlen]
  have h1 := toTotalList_prefixPath_prependPath p₁ γ₁ rfl
  have h2 := toTotalList_prefixPath_prependPath p₂ γ₁ rfl
  rw [Path.cast_rfl_rfl] at h1 h2
  rw [h1, h2] at hpre
  exact heq_of_eq (Path.toTotalList_injective u (γ₁.vertex 0) hpre)

/-- Reconstructing an infinite ray `γ` from its length-`n` prefix and its `n`-shifted tail. -/
theorem prependPath_prefixPath_drop (γ : InfinitePath V) (n : ℕ) :
    (γ.drop n).prependPath ((γ.prefixPath n).cast rfl (γ.drop_vertex_zero n).symm) = γ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hcast : (γ.prefixPath (n + 1)).cast rfl (γ.drop_vertex_zero (n + 1)).symm =
        (γ.prefixPath n).cons ((γ.arrow n).cast rfl (γ.drop_vertex_zero (n + 1)).symm) :=
      cast_cons_right (γ.prefixPath n) (γ.arrow n) (γ.drop_vertex_zero (n + 1)).symm
    rw [hcast, prependPath_cons_cast]
    exact (prependPath_cast_target (cons_drop_succ γ n) (γ.prefixPath n) _
      (γ.drop_vertex_zero n).symm).trans ih

end PrefixAndPrepend

section FineWilfPeriod

variable {V : Type u} [Quiver.{v} V]

/-- Repeated shifting along a period `p` (`γ.drop p = γ`) preserves `γ` at every multiple
`k * p`. -/
theorem drop_mul_of_drop_eq {γ : InfinitePath V} {p : ℕ} (hp : γ.drop p = γ) (k : ℕ) :
    γ.drop (k * p) = γ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, drop_add, ih, hp]

/-- Modulo period reduction: if both `p` and `q` are periods of `γ`, then `q % p` is also a
period of `γ`. -/
theorem drop_mod_of_drop_eq {γ : InfinitePath V} {p q : ℕ}
    (hp : γ.drop p = γ) (hq : γ.drop q = γ) : γ.drop (q % p) = γ := by
  have hmul := drop_mul_of_drop_eq hp (q / p)
  refine ext_of_heq (fun n ↦ ?_) (fun n ↦ ?_)
  · have h1 : γ.vertex (n + q % p) = γ.vertex ((n + q % p) + (q / p) * p) := by
      have hv := congrArg (fun δ : InfinitePath V ↦ δ.vertex (n + q % p)) hmul
      simpa [drop_vertex] using hv.symm
    have hsum : (n + q % p) + (q / p) * p = n + q := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
    have h2 : γ.vertex (n + q) = γ.vertex n := by
      have hv := congrArg (fun δ : InfinitePath V ↦ δ.vertex n) hq
      simpa [drop_vertex] using hv
    rw [drop_vertex, h1, hsum, h2]
  · refine (drop_arrow_heq γ (q % p) n).trans ?_
    have ha1 : γ.arrow (n + q % p) ≍ γ.arrow (n + q % p + (q / p) * p) := by
      have := drop_arrow_heq γ ((q / p) * p) (n + q % p)
      rwa [hmul] at this
    have hsum : n + q % p + (q / p) * p = n + q := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
    have ha2 : γ.arrow (n + q) ≍ γ.arrow n := by
      have := (drop_arrow_heq γ q n).symm
      rwa [hq] at this
    rw [hsum] at ha1
    exact ha1.trans ha2

/-- **Euclidean period reduction (Fine–Wilf for periodic rays)**: if `γ.drop p = γ` and
`γ.drop q = γ`, then `γ.drop (Nat.gcd p q) = γ`. -/
theorem drop_gcd {γ : InfinitePath V} {p q : ℕ} (hp : γ.drop p = γ) (hq : γ.drop q = γ) :
    γ.drop (Nat.gcd p q) = γ := by
  induction p, q using Nat.gcd.induction with
  | H0 q => simpa [Nat.gcd_zero_left] using hq
  | H1 p q _ ih =>
    rw [Nat.gcd_rec]
    exact ih (drop_mod_of_drop_eq hp hq) hp

/-- Shifting periodicity propagation: if `γ.drop c = γ` with `0 < c` and `γ.drop m` has period
`s`, then `γ` itself has period `s`. -/
theorem drop_eq_of_drop_drop_eq {γ : InfinitePath V} {c m s : ℕ} (hc_pos : 0 < c)
    (hc : γ.drop c = γ) (hs : (γ.drop m).drop s = γ.drop m) : γ.drop s = γ := by
  have hc_mul : γ.drop (m * c) = γ := drop_mul_of_drop_eq hc m
  have hmc_ge : m ≤ m * c := Nat.le_mul_of_pos_right m hc_pos
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hmc_ge
  refine ext_of_heq (fun n ↦ ?_) (fun n ↦ ?_)
  · have h1 : γ.vertex (n + s) = γ.vertex (m * c + n + s) := by
      have hv := congrArg (fun δ : InfinitePath V ↦ δ.vertex (n + s)) hc_mul
      simpa [drop_vertex, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hv.symm
    have h2 : γ.vertex (m * c + n) = γ.vertex n := by
      have hv := congrArg (fun δ : InfinitePath V ↦ δ.vertex n) hc_mul
      simpa [drop_vertex, Nat.add_comm] using hv
    have h3 : (γ.drop m).vertex (n + r + s) = (γ.drop m).vertex (n + r) := by
      have hv := congrArg (fun δ : InfinitePath V ↦ δ.vertex (n + r)) hs
      simpa [drop_vertex, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hv
    simp only [drop_vertex] at h3 ⊢
    rw [h1, hr, show m + r + n + s = n + r + s + m by omega]
    rw [h3, show n + r + m = m * c + n by omega, h2]
  · refine (drop_arrow_heq γ s n).trans ?_
    have ha1 : γ.arrow (n + s) ≍ γ.arrow (n + s + m * c) := by
      have := drop_arrow_heq γ (m * c) (n + s)
      rwa [hc_mul] at this
    have ha2 : γ.arrow (n + r + s + m) ≍ γ.arrow (n + r + m) := by
      have hdm : (γ.drop m).arrow (n + r + s) ≍ (γ.drop m).arrow (n + r) := by
        have := (drop_arrow_heq (γ.drop m) s (n + r)).symm
        rwa [hs] at this
      exact (drop_arrow_heq γ m (n + r + s)).symm.trans (hdm.trans (drop_arrow_heq γ m (n + r)))
    have ha3 : γ.arrow (n + m * c) ≍ γ.arrow n := by
      have := (drop_arrow_heq γ (m * c) n).symm
      rwa [hc_mul] at this
    have heq1 : n + s + m * c = n + r + s + m := by omega
    have heq2 : n + r + m = n + m * c := by omega
    rw [heq1] at ha1
    rw [heq2] at ha2
    exact ha1.trans (ha2.trans ha3)

/-- If `γ.drop d = γ`, then casting `γ.prefixPath d` gives a closed path `r` at `γ.vertex 0`
whose `k`-th power equals `γ.prefixPath (k * d)`. -/
theorem prefixPath_mul_eq_loopPow {γ : InfinitePath V} {d : ℕ} (hd : γ.drop d = γ) (k : ℕ) :
    ((γ.prefixPath d).cast rfl (vertex_eq_zero_of_drop_eq hd)).loopPow k =
      ((γ.prefixPath (k * d)).cast rfl
        (vertex_eq_zero_of_drop_eq (drop_mul_of_drop_eq hd k))) := by
  apply Path.toTotalList_injective
  rw [Path.toTotalList_loopPow, Path.toTotalList_cast, Path.toTotalList_cast]
  induction k with
  | zero => rw [Nat.zero_mul]; simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (k * d) d,
      toTotalList_prefixPath_add, hd]

end FineWilfPeriod

end InfinitePath

/-! ### 3. Primitive closed paths and Fine–Wilf uniqueness -/

namespace Path

section PrimitiveClosed

variable {V : Type u} [Quiver.{v} V]

/-- A closed path `c : Path v v` is *primitive* (often called a *simple closed path* in the
Leavitt path algebra literature) if it has positive length and is not a proper power `r.loopPow n`
with `n ≥ 2`. -/
def IsPrimitiveClosed {v : V} (c : Path v v) : Prop :=
  0 < c.length ∧ ∀ (r : Path v v) (n : ℕ), c = r.loopPow n → n = 1

/-- Definitional equation for `Quiver.Path.IsPrimitiveClosed`. -/
lemma isPrimitiveClosed_def {v : V} (c : Path v v) :
    c.IsPrimitiveClosed = (0 < c.length ∧ ∀ (r : Path v v) (n : ℕ), c = r.loopPow n → n = 1) :=
  rfl

/-- Characterization of `Quiver.Path.IsPrimitiveClosed`. -/
@[grind =]
theorem isPrimitiveClosed_iff {v : V} {c : Path v v} :
    c.IsPrimitiveClosed ↔ 0 < c.length ∧ ∀ (r : Path v v) (n : ℕ), c = r.loopPow n → n = 1 :=
  Iff.rfl

/-- Every primitive closed path has positive length. -/
theorem IsPrimitiveClosed.length_pos {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed) :
    0 < c.length :=
  hc.1

/-- Every primitive closed path is nontrivial (`c ≠ Path.nil`). -/
theorem IsPrimitiveClosed.ne_nil {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed) :
    c ≠ Path.nil := fun h ↦ by
  have hpos := hc.1
  rw [h] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- If `c` is primitive closed and `c = r.loopPow n`, then `n = 1`. -/
theorem IsPrimitiveClosed.eq_one_of_eq_loopPow {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed)
    {r : Path v v} {n : ℕ} (h : c = r.loopPow n) : n = 1 :=
  hc.2 r n h

/-- A primitive closed path cannot equal `r.loopPow n` for `2 ≤ n`. -/
theorem IsPrimitiveClosed.ne_loopPow_of_two_le {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed)
    (r : Path v v) {n : ℕ} (hn : 2 ≤ n) : c ≠ r.loopPow n :=
  fun h ↦ by have h1 := hc.eq_one_of_eq_loopPow h; omega

/-- A stationary closed path is never primitive closed. -/
@[simp]
theorem not_isPrimitiveClosed_nil (v : V) : ¬ (Path.nil : Path v v).IsPrimitiveClosed :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Every single-loop path `e.toPath` is primitive closed. -/
@[simp]
theorem isPrimitiveClosed_toPath {v : V} (e : v ⟶ v) : e.toPath.IsPrimitiveClosed := by
  refine ⟨by simp, fun r n h ↦ ?_⟩
  have hlen := congrArg Path.length h
  simp only [length_toPath, length_loopPow] at hlen
  exact Nat.eq_one_of_dvd_one ⟨r.length, by omega⟩

/-- Casting a closed path along a vertex equality preserves `IsPrimitiveClosed`. -/
@[simp]
theorem isPrimitiveClosed_cast {v v' : V} (hv : v = v') (c : Path v v) :
    (c.cast hv hv).IsPrimitiveClosed ↔ c.IsPrimitiveClosed := by
  subst hv; rfl

private lemma vertices_dropLast_eq_cons {v w : V} {p : Path v w} (hp : 0 < p.length) :
    p.vertices.dropLast = v :: p.vertices.tail.dropLast := by
  have hfull : p.vertices = v :: p.vertices.tail :=
    (List.cons_head_tail (Path.vertices_ne_nil p)).symm.trans
      (congrArg (· :: _) (Path.vertices_head_eq p (Path.vertices_ne_nil p)))
  have htail : p.vertices.tail ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_tail, Path.vertices_length]; omega
  exact (congrArg List.dropLast hfull).trans (List.dropLast_cons_of_ne_nil htail)

private lemma mem_tail_dropLast_of_comp_pos {v : V} {p q : Path v v}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    v ∈ (p.comp q).vertices.tail.dropLast := by
  have hdrop : (p.comp q).vertices.dropLast = p.vertices.dropLast ++ q.vertices.dropLast := by
    rw [Path.vertices_comp, List.dropLast_append_of_ne_nil (Path.vertices_ne_nil q)]
  rw [vertices_dropLast_eq_cons (by simp; omega), vertices_dropLast_eq_cons hp,
    List.cons_append] at hdrop
  rw [(List.cons.inj hdrop).2, List.mem_append, vertices_dropLast_eq_cons hq]
  exact Or.inr List.mem_cons_self

/-- Every return path is primitive closed. -/
theorem IsReturnPath.isPrimitiveClosed {v : V} {c : Path v v} (hc : c.IsReturnPath) :
    c.IsPrimitiveClosed := by
  refine ⟨hc.1, fun r n h ↦ ?_⟩
  have hlen := congrArg Path.length h
  rw [length_loopPow] at hlen
  cases n with
  | zero =>
    rw [Nat.zero_mul] at hlen
    exact absurd hlen (Nat.ne_of_gt hc.1)
  | succ n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hr_pos : 0 < r.length := by
        cases hrl : r.length with
        | zero => rw [hrl, Nat.mul_zero] at hlen; exact absurd hlen (Nat.ne_of_gt hc.1)
        | succ m => exact Nat.succ_pos m
      rw [loopPow_succ'] at h
      have hmem : v ∈ c.vertices.tail.dropLast := by
        rw [h]
        exact mem_tail_dropLast_of_comp_pos hr_pos (by simp [hr_pos])
      exact absurd hmem hc.2

/-- Every vertex-simple cycle is primitive closed. -/
theorem IsCycle.isPrimitiveClosed {v : V} {c : Path v v} (hc : c.IsCycle) :
    c.IsPrimitiveClosed :=
  hc.isReturnPath.isPrimitiveClosed

/-- The `0`-th vertex of `c.periodicInfinitePath hc` is `v`. -/
theorem periodicInfinitePath_vertex_zero {v : V} (c : Path v v) (hc : 0 < c.length) :
    (c.periodicInfinitePath hc).vertex 0 = v := by
  simp [periodicInfinitePath_vertex]

/-- Casting a positive-length closed path along a vertex equality preserves its periodic ray. -/
theorem periodicInfinitePath_cast {u w : V} (huw : u = w) (p : Path u u) (hp : 0 < p.length)
    (hpc : 0 < (p.cast huw huw).length := by simpa [length_cast] using hp) :
    (p.cast huw huw).periodicInfinitePath hpc = p.periodicInfinitePath hp := by
  subst huw; rfl

private lemma periodicInfinitePath_congr {u : V} {p₁ p₂ : Path u u} (h : p₁ = p₂)
    (h₁ : 0 < p₁.length) (h₂ : 0 < p₂.length) :
    p₁.periodicInfinitePath h₁ = p₂.periodicInfinitePath h₂ := by
  subst h; rfl

/-- The length-`c.length` prefix of `c.periodicInfinitePath hc` recovers `c`. -/
@[simp, grind =]
theorem prefixPath_length_periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length) :
    ((c.periodicInfinitePath hc).prefixPath c.length).cast
        (periodicInfinitePath_vertex_zero c hc)
        ((InfinitePath.vertex_eq_zero_of_drop_eq (drop_length_periodicInfinitePath c hc)).trans
          (periodicInfinitePath_vertex_zero c hc)) = c := by
  apply toTotalList_injective
  rw [toTotalList_cast]
  refine List.ext_getElem (by simp [InfinitePath.length_prefixPath]) fun i hi _ ↦ ?_
  have hic : i < c.length := by
    simpa [length_toTotalList, InfinitePath.length_prefixPath] using hi
  rw [InfinitePath.toTotalList_prefixPath_getElem (c.periodicInfinitePath hc) c.length hic,
    toTotalList_getElem_eq c hic]
  have hmod : i % c.length = i := Nat.mod_eq_of_lt hic
  refine Total.ext ((periodicInfinitePath_vertex c hc i).trans (congrArg c.vertexAt hmod))
    ((periodicInfinitePath_vertex c hc (i + 1)).trans
      ((vertexAt_succ_mod c hc i).symm.trans (congrArg c.vertexAt (congrArg (· + 1) hmod)))) ?_
  exact (heq_of_eq (periodicInfinitePath_arrow c hc i)).trans <|
    (Hom.cast_heq rfl (vertexAt_succ_mod c hc i) _).trans
      (arrowAt_index_heq c hmod (Nat.mod_lt i hc) hic)

/-- The bundled arrow list of the length-`c.length` prefix of `c.periodicInfinitePath hc`
equals `c.toTotalList`. -/
theorem toTotalList_prefixPath_periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length) :
    ((c.periodicInfinitePath hc).prefixPath c.length).toTotalList = c.toTotalList := by
  have h0 := congrArg toTotalList (prefixPath_length_periodicInfinitePath c hc)
  rwa [toTotalList_cast] at h0

/-- Prepending `c` onto `c.periodicInfinitePath hc` recovers `c.periodicInfinitePath hc`. -/
@[simp, grind =]
theorem prependPath_periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length) :
    (c.periodicInfinitePath hc).prependPath
        (c.cast rfl (periodicInfinitePath_vertex_zero c hc).symm) =
      c.periodicInfinitePath hc := by
  let γ := c.periodicInfinitePath hc
  have hdrop : γ.drop c.length = γ := drop_length_periodicInfinitePath c hc
  have hrec : γ.prependPath
      ((γ.prefixPath c.length).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hdrop)) = γ :=
    (InfinitePath.prependPath_cast_target hdrop (γ.prefixPath c.length)
      (γ.drop_vertex_zero c.length).symm
      (InfinitePath.vertex_eq_zero_of_drop_eq hdrop)).symm.trans
        (InfinitePath.prependPath_prefixPath_drop γ c.length)
  have hpre : (γ.prefixPath c.length).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hdrop) =
      (c.cast rfl (periodicInfinitePath_vertex_zero c hc).symm).cast
        (periodicInfinitePath_vertex_zero c hc).symm rfl := by
    apply toTotalList_injective
    simpa [γ] using toTotalList_prefixPath_periodicInfinitePath c hc
  rwa [hpre, InfinitePath.prependPath_cast_source] at hrec

/-- Prepending `c.loopPow n` onto `c.periodicInfinitePath hc` leaves `c.periodicInfinitePath hc`
unchanged. -/
@[simp, grind =]
theorem prependPath_loopPow_periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length)
    (n : ℕ) :
    (c.periodicInfinitePath hc).prependPath
        ((c.loopPow n).cast rfl (periodicInfinitePath_vertex_zero c hc).symm) =
      c.periodicInfinitePath hc := by
  induction n with
  | zero => exact InfinitePath.prependPath_of_length_zero _ _ (by simp [length_cast])
  | succ n ih =>
    have hcast : (c.loopPow (n + 1)).cast rfl (periodicInfinitePath_vertex_zero c hc).symm =
        c.comp ((c.loopPow n).cast rfl (periodicInfinitePath_vertex_zero c hc).symm) := by
      rw [loopPow_succ', comp_cast_right]
    rw [hcast, InfinitePath.prependPath_comp]
    exact (InfinitePath.prependPath_cast_target ih c _ _).trans
      (prependPath_periodicInfinitePath c hc)

end PrimitiveClosed

end Path

namespace InfinitePath

section PeriodicRecovery

variable {V : Type u} [Quiver.{v} V]

/-- **Periodic ray recovery**: if an infinite ray `γ` has period `d > 0` (`γ.drop d = γ`), then
`γ` equals the periodic infinite ray generated by its casted length-`d` prefix. -/
theorem eq_periodicInfinitePath_of_drop_eq {γ : InfinitePath V} {d : ℕ}
    (hd : γ.drop d = γ) (hd_pos : 0 < d) :
    let r : Path (γ.vertex 0) (γ.vertex 0) :=
      (γ.prefixPath d).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hd)
    γ = r.periodicInfinitePath (by rw [Path.length_cast, γ.length_prefixPath]; exact hd_pos) := by
  intro r
  have hr_len : r.length = d := (Path.length_cast _ _ _).trans (γ.length_prefixPath d)
  have hmul : ∀ n : ℕ, γ.vertex n = γ.vertex (n % d) := fun n ↦ by
    have hdrop := InfinitePath.drop_mul_of_drop_eq hd (n / d)
    have hv := congrArg (fun δ : InfinitePath V ↦ δ.vertex (n % d)) hdrop
    simp only [InfinitePath.drop_vertex] at hv
    have hdiv : n % d + n / d * d = n := by rw [Nat.mul_comm, Nat.mod_add_div]
    rw [hdiv] at hv
    exact hv
  have hpre_v : ∀ j : ℕ, j ≤ d → r.vertexAt j = γ.vertex j := fun j hj ↦ by
    dsimp [r]
    rw [Path.vertexAt_cast]
    induction hj using Nat.decreasingInduction with
    | self =>
      have hv := Path.vertexAt_length (γ.prefixPath d)
      rwa [InfinitePath.length_prefixPath] at hv
    | of_succ k hk _ =>
      have hklt : k < d := hk
      have htot := InfinitePath.toTotalList_prefixPath_getElem γ d hklt
      have hget := Path.toTotalList_getElem_eq (γ.prefixPath d)
        (by simpa [InfinitePath.length_prefixPath] using hklt)
      exact (Total.mk.inj (hget.symm.trans htot)).1
  refine InfinitePath.ext_of_heq (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [Path.periodicInfinitePath_vertex, hr_len,
      hpre_v (n % d) (Nat.le_of_lt (Nat.mod_lt n hd_pos))]
    exact hmul n
  · rw [Path.periodicInfinitePath_arrow]
    have hr_pos : 0 < r.length := hr_len.symm ▸ hd_pos
    have hlt_d : n % d < d := Nat.mod_lt n hd_pos
    have hlt_r : n % r.length < r.length := Nat.mod_lt n hr_pos
    have hmod_eq : n % d = n % r.length := congrArg (n % ·) hr_len.symm
    have hlt_rd : n % d < r.length := hr_len.symm ▸ hlt_d
    have hget := Path.toTotalList_getElem_eq r hlt_rd
    have htot' := InfinitePath.toTotalList_prefixPath_getElem γ d hlt_d
    have htot : r.toTotalList[n % d]'(by simpa [Path.length_toTotalList] using hlt_rd) =
        ⟨γ.vertex (n % d), γ.vertex (n % d + 1), γ.arrow (n % d)⟩ := by
      simpa [r, Path.toTotalList_cast] using htot'
    have har1 : γ.arrow (n % d) ≍ r.arrowAt hlt_rd := (Total.mk.inj (htot.symm.trans hget)).2.2
    have har2 : γ.arrow n ≍ γ.arrow (n % d) := by
      have hdrop := InfinitePath.drop_mul_of_drop_eq hd (n / d)
      have hda := InfinitePath.drop_arrow_heq γ (n / d * d) (n % d)
      have hdiv : n % d + n / d * d = n := by rw [Nat.mul_comm, Nat.mod_add_div]
      rw [hdrop, hdiv] at hda
      exact hda.symm
    have har3 : r.arrowAt hlt_rd ≍ r.arrowAt hlt_r := Path.arrowAt_index_heq r hmod_eq hlt_rd hlt_r
    exact (har2.trans (har1.trans har3)).trans
      (Hom.cast_heq rfl (Path.vertexAt_succ_mod r hr_pos n) (r.arrowAt hlt_r)).symm

end PeriodicRecovery

end InfinitePath

namespace Path

section PrimitiveClosed

variable {V : Type u} [Quiver.{v} V]

/-- Taking a positive power of a closed path generates the exact same periodic infinite ray. -/
theorem periodicInfinitePath_loopPow {v : V} (c : Path v v) {k : ℕ}
    (hk : 0 < (c.loopPow k).length) (hc : 0 < c.length) :
    (c.loopPow k).periodicInfinitePath hk = c.periodicInfinitePath hc := by
  have hk_pos : 0 < k := by
    cases k with | zero => simp at hk | succ m => exact Nat.succ_pos m
  let γ := c.periodicInfinitePath hc
  have hdrop : γ.drop (k * c.length) = γ :=
    InfinitePath.drop_mul_of_drop_eq (drop_length_periodicInfinitePath c hc) k
  have hrec := InfinitePath.eq_periodicInfinitePath_of_drop_eq hdrop (Nat.mul_pos hk_pos hc)
  have hprefix_eq : (γ.prefixPath (k * c.length)).cast rfl
      (InfinitePath.vertex_eq_zero_of_drop_eq hdrop) =
      (c.loopPow k).cast (periodicInfinitePath_vertex_zero c hc).symm
        (periodicInfinitePath_vertex_zero c hc).symm := by
    have hloop := InfinitePath.prefixPath_mul_eq_loopPow (drop_length_periodicInfinitePath c hc) k
    have h1 := congrArg toTotalList hloop
    rw [toTotalList_loopPow, toTotalList_cast, toTotalList_cast] at h1
    apply toTotalList_injective
    rw [toTotalList_cast, toTotalList_cast, toTotalList_loopPow,
      ← toTotalList_prefixPath_periodicInfinitePath c hc, h1]
  have hkc_pos : 0 < ((γ.prefixPath (k * c.length)).cast rfl
      (InfinitePath.vertex_eq_zero_of_drop_eq hdrop)).length := by
    rw [length_cast, InfinitePath.length_prefixPath]; exact Nat.mul_pos hk_pos hc
  have hk_cast_pos : 0 < ((c.loopPow k).cast (periodicInfinitePath_vertex_zero c hc).symm
      (periodicInfinitePath_vertex_zero c hc).symm).length := by
    rw [length_cast]; exact hk
  calc
    (c.loopPow k).periodicInfinitePath hk
      = ((c.loopPow k).cast (periodicInfinitePath_vertex_zero c hc).symm
          (periodicInfinitePath_vertex_zero c hc).symm).periodicInfinitePath hk_cast_pos :=
        (periodicInfinitePath_cast (periodicInfinitePath_vertex_zero c hc).symm
          (c.loopPow k) hk hk_cast_pos).symm
    _ = ((γ.prefixPath (k * c.length)).cast rfl
          (InfinitePath.vertex_eq_zero_of_drop_eq hdrop)).periodicInfinitePath hkc_pos :=
        periodicInfinitePath_congr hprefix_eq.symm hk_cast_pos hkc_pos
    _ = γ := hrec.symm

/-- **Fine–Wilf uniqueness for periodic rays**: two primitive closed paths based at the same
vertex generate the same periodic infinite ray iff they are equal. -/
theorem eq_of_isPrimitiveClosed_periodicInfinitePath_eq {v : V} {r₁ r₂ : Path v v}
    (hr₁ : r₁.IsPrimitiveClosed) (hr₂ : r₂.IsPrimitiveClosed)
    (heq : r₁.periodicInfinitePath hr₁.1 = r₂.periodicInfinitePath hr₂.1) : r₁ = r₂ := by
  let γ := r₁.periodicInfinitePath hr₁.1
  have hd₁ : γ.drop r₁.length = γ := drop_length_periodicInfinitePath r₁ hr₁.1
  have hd₂ : γ.drop r₂.length = γ := by
    dsimp [γ]
    rw [heq]
    exact drop_length_periodicInfinitePath r₂ hr₂.1
  let g := Nat.gcd r₁.length r₂.length
  have hdg : γ.drop g = γ := InfinitePath.drop_gcd hd₁ hd₂
  have hv0 : γ.vertex 0 = v := periodicInfinitePath_vertex_zero r₁ hr₁.1
  let w : Path v v :=
    ((γ.prefixPath g).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hdg)).cast hv0 hv0
  have hpow : ∀ {r : Path v v} (hr : r.IsPrimitiveClosed)
      (hper : γ = r.periodicInfinitePath hr.1) (hdvd : g ∣ r.length),
      r = w.loopPow (r.length / g) := fun {r} hr hper hdvd ↦ by
    have hmul := InfinitePath.prefixPath_mul_eq_loopPow hdg (r.length / g)
    have h1 := congrArg toTotalList hmul
    rw [toTotalList_loopPow, toTotalList_cast, toTotalList_cast] at h1
    have hw_l : w.toTotalList = (γ.prefixPath g).toTotalList := by simp [w]
    apply toTotalList_injective
    rw [toTotalList_loopPow, hw_l, h1, Nat.div_mul_cancel hdvd, hper,
      toTotalList_prefixPath_periodicInfinitePath r hr.1]
  have hpow₁ := hpow hr₁ rfl (Nat.gcd_dvd_left _ _)
  have hpow₂ := hpow hr₂ heq (Nat.gcd_dvd_right _ _)
  rw [hpow₁, hr₁.eq_one_of_eq_loopPow hpow₁, hpow₂, hr₂.eq_one_of_eq_loopPow hpow₂]

/-- Every positive-length closed path decomposes as `r.loopPow k` for some primitive closed
path `r` and positive exponent `k`. -/
theorem exists_isPrimitiveClosed_eq_loopPow {v : V} {c : Path v v} (hc : 0 < c.length) :
    ∃ (r : Path v v) (k : ℕ), 0 < k ∧ r.IsPrimitiveClosed ∧ c = r.loopPow k := by
  suffices ∀ (n : ℕ) (c : Path v v), c.length = n → 0 < n →
      ∃ (r : Path v v) (k : ℕ), 0 < k ∧ r.IsPrimitiveClosed ∧ c = r.loopPow k from
    this c.length c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hlen hn_pos
    by_cases hcprim : c.IsPrimitiveClosed
    · exact ⟨c, 1, Nat.one_pos, hcprim, (loopPow_one c).symm⟩
    · simp only [isPrimitiveClosed_iff, hlen, hn_pos, true_and, not_forall] at hcprim
      obtain ⟨r₀, k₀, hc_eq, hk₀_ne⟩ := hcprim
      have hlen_eq : c.length = k₀ * r₀.length := by
        simpa [length_loopPow] using congrArg Path.length hc_eq
      have hr₀_pos : 0 < r₀.length := by
        cases hrl : r₀.length with
        | zero => rw [hrl, Nat.mul_zero, hlen] at hlen_eq; omega
        | succ m => exact Nat.succ_pos m
      have hk₀_pos : 0 < k₀ := by
        cases k₀ with
        | zero => rw [Nat.zero_mul, hlen] at hlen_eq; omega
        | succ m => exact Nat.succ_pos m
      have hr₀_lt : r₀.length < n := by
        have hk₀_ge2 : 2 ≤ k₀ := by omega
        calc r₀.length = 1 * r₀.length := (Nat.one_mul _).symm
          _ < k₀ * r₀.length := Nat.mul_lt_mul_of_pos_right (by omega) hr₀_pos
          _ = n := hlen_eq.symm.trans hlen
      obtain ⟨r, k, hk_pos, hr_prim, rfl⟩ := ih r₀.length hr₀_lt r₀ rfl hr₀_pos
      exact ⟨r, k * k₀, Nat.mul_pos hk_pos hk₀_pos, hr_prim, hc_eq.trans (loopPow_loopPow r k k₀)⟩

/-- **Unique primitive root factorization (Fine–Wilf)**: every positive-length closed path
factors uniquely as `r.loopPow k` with `r.IsPrimitiveClosed` and `0 < k`. -/
theorem existsUnique_isPrimitiveClosed_eq_loopPow {v : V} {c : Path v v} (hc : 0 < c.length) :
    ∃! p : Path v v × ℕ, p.1.IsPrimitiveClosed ∧ 0 < p.2 ∧ c = p.1.loopPow p.2 := by
  obtain ⟨r, k, hk_pos, hr_prim, hc_eq⟩ := exists_isPrimitiveClosed_eq_loopPow hc
  refine ⟨⟨r, k⟩, ⟨hr_prim, hk_pos, hc_eq⟩, ?_⟩
  rintro ⟨r', k'⟩ ⟨hr'_prim, hk'_pos, hc'_eq⟩
  have hper_eq : r.periodicInfinitePath hr_prim.1 = r'.periodicInfinitePath hr'_prim.1 := by
    have hlen_c : 0 < (r.loopPow k).length := hc_eq ▸ hc
    have h1 := periodicInfinitePath_loopPow r hlen_c hr_prim.1
    have h2 : (r'.loopPow k').periodicInfinitePath (hc'_eq ▸ hc) =
        r'.periodicInfinitePath hr'_prim.1 :=
      periodicInfinitePath_loopPow r' (hc'_eq ▸ hc) hr'_prim.1
    calc
      r.periodicInfinitePath hr_prim.1 = (r.loopPow k).periodicInfinitePath hlen_c := h1.symm
      _ = c.periodicInfinitePath hc := by subst hc_eq; rfl
      _ = (r'.loopPow k').periodicInfinitePath (hc'_eq ▸ hc) := by subst hc'_eq; rfl
      _ = r'.periodicInfinitePath hr'_prim.1 := h2
  have hrr' : r = r' := eq_of_isPrimitiveClosed_periodicInfinitePath_eq hr_prim hr'_prim hper_eq
  subst hrr'
  have hk_eq : k = k' := by
    have hlen := congrArg Path.length (hc_eq.symm.trans hc'_eq)
    simp only [length_loopPow] at hlen
    exact Nat.eq_of_mul_eq_mul_right hr_prim.1 hlen
  exact Prod.ext rfl hk_eq.symm

/-- **Prepend-prefix uniqueness for primitive closed paths**: if `c : Path v v` is primitive
closed and `(c.periodicInfinitePath hc.length_pos).prependPath α₁ =
(c.periodicInfinitePath hc.length_pos).prependPath α₂`, then one of `α₁, α₂` equals the other
post-composed with a power `c.loopPow k`. -/
theorem eq_loopPow_of_prependPath_periodicInfinitePath_eq {u v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) {α₁ α₂ : Path u v}
    (heq : (c.periodicInfinitePath hc.length_pos).prependPath
        (α₁.cast rfl (periodicInfinitePath_vertex_zero c hc.length_pos).symm) =
      (c.periodicInfinitePath hc.length_pos).prependPath
        (α₂.cast rfl (periodicInfinitePath_vertex_zero c hc.length_pos).symm)) :
    (∃ k : ℕ, α₂ = α₁.comp (c.loopPow k)) ∨ (∃ k : ℕ, α₁ = α₂.comp (c.loopPow k)) := by
  let γ := c.periodicInfinitePath hc.length_pos
  have hv0 : γ.vertex 0 = v := periodicInfinitePath_vertex_zero c hc.length_pos
  suffices hle : ∀ {p₁ p₂ : Path u v}, p₁.length ≤ p₂.length →
      γ.prependPath (p₁.cast rfl hv0.symm) = γ.prependPath (p₂.cast rfl hv0.symm) →
      ∃ k : ℕ, p₂ = p₁.comp (c.loopPow k) by
    rcases le_total α₁.length α₂.length with h12 | h21
    · exact Or.inl (hle h12 heq)
    · exact Or.inr (hle h21 heq.symm)
  intro p₁ p₂ hlen hpre
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlen
  have hpref : ((γ.prependPath (p₂.cast rfl hv0.symm)).prefixPath p₂.length).toTotalList =
      p₂.toTotalList :=
    InfinitePath.toTotalList_prefixPath_prependPath p₂ γ hv0.symm
  have hpref1 : ((γ.prependPath (p₁.cast rfl hv0.symm)).prefixPath (p₁.length + m)).toTotalList =
      p₁.toTotalList ++ (γ.prefixPath m).toTotalList := by
    rw [InfinitePath.toTotalList_prefixPath_add]
    have hlen1 : (p₁.cast rfl hv0.symm).length = p₁.length := Path.length_cast _ _ _
    have hdrop1 : (γ.prependPath (p₁.cast rfl hv0.symm)).drop p₁.length = γ := by
      have := InfinitePath.drop_length_prependPath γ (p₁.cast rfl hv0.symm)
      rwa [hlen1] at this
    rw [hdrop1]
    exact congrArg (· ++ (γ.prefixPath m).toTotalList)
      (InfinitePath.toTotalList_prefixPath_prependPath p₁ γ hv0.symm)
  rw [hpre, ← hm] at hpref1
  have hcomp_list : p₁.toTotalList ++ (γ.prefixPath m).toTotalList = p₂.toTotalList :=
    hpref1.symm.trans hpref
  obtain ⟨w, q₁, β, hq, hq₁, hβ_list⟩ := exists_comp_of_append_eq_toTotalList hcomp_list
  obtain ⟨rfl, hp₁q₁⟩ := eq_and_heq_of_source_eq_of_toTotalList_eq rfl hq₁
  obtain rfl : p₁ = q₁ := eq_of_heq hp₁q₁.symm
  subst hq
  have hpre_β : γ.prependPath (β.cast rfl hv0.symm) = γ := by
    rw [← comp_cast_right, InfinitePath.prependPath_comp] at hpre
    have hcomp_cancel :=
      InfinitePath.eq_of_prependPath_eq_of_length_eq hpre (by simp [length_cast])
    exact hcomp_cancel.1.symm
  let k := m / c.length
  let rem := m % c.length
  have hm_eq : m = k * c.length + rem :=
    (Nat.div_add_mod m c.length).symm.trans (by rw [Nat.mul_comm])
  have hrem_lt : rem < c.length := Nat.mod_lt m hc.1
  have hdrop_k : γ.drop (k * c.length) = γ :=
    InfinitePath.drop_mul_of_drop_eq (drop_length_periodicInfinitePath c hc.1) k
  have hsplit : (c.loopPow k).toTotalList ++ (γ.prefixPath rem).toTotalList = β.toTotalList := by
    rw [hβ_list, hm_eq, InfinitePath.toTotalList_prefixPath_add, hdrop_k]
    have hloop := InfinitePath.prefixPath_mul_eq_loopPow
      (drop_length_periodicInfinitePath c hc.1) k
    have h1 := congrArg toTotalList hloop
    rw [toTotalList_loopPow, toTotalList_cast, toTotalList_cast] at h1
    have hpre_c := toTotalList_prefixPath_periodicInfinitePath c hc.1
    rw [hpre_c] at h1
    rw [toTotalList_loopPow, h1]
  obtain ⟨z, q₂, δ, hβ_eq, hq₂, hδ_list⟩ := exists_comp_of_append_eq_toTotalList hsplit
  obtain ⟨rfl, hck⟩ := eq_and_heq_of_source_eq_of_toTotalList_eq rfl hq₂
  obtain rfl : c.loopPow k = q₂ := eq_of_heq hck.symm
  subst hβ_eq
  have hlen_δ : δ.length = rem := by
    have := congrArg List.length hδ_list
    simpa [length_toTotalList, InfinitePath.length_prefixPath] using this
  have hpre_δ : γ.prependPath (δ.cast rfl hv0.symm) = γ := by
    rw [← comp_cast_right, InfinitePath.prependPath_comp] at hpre_β
    have hdrop_both := congrArg (fun η ↦ η.drop (c.loopPow k).length) hpre_β
    have hlen_c : ((c.loopPow k).cast rfl (InfinitePath.vertex_zero_prependPath γ
        (δ.cast rfl hv0.symm)).symm).length = (c.loopPow k).length := Path.length_cast _ _ _
    have hd1 : ((γ.prependPath (δ.cast rfl hv0.symm)).prependPath ((c.loopPow k).cast rfl
        (InfinitePath.vertex_zero_prependPath γ (δ.cast rfl hv0.symm)).symm)).drop
          (c.loopPow k).length = γ.prependPath (δ.cast rfl hv0.symm) := by
      have := InfinitePath.drop_length_prependPath (γ.prependPath (δ.cast rfl hv0.symm))
        ((c.loopPow k).cast rfl
          (InfinitePath.vertex_zero_prependPath γ (δ.cast rfl hv0.symm)).symm)
      rwa [hlen_c] at this
    rw [hd1, length_loopPow, hdrop_k] at hdrop_both
    exact hdrop_both
  by_cases hδ0 : δ.length = 0
  · obtain rfl := eq_nil_of_length_zero δ hδ0
    exact ⟨k, by simp⟩
  · have hδ_pos : 0 < δ.length := Nat.pos_of_ne_zero hδ0
    have hdrop_δ : γ.drop δ.length = γ := by
      have hdrop := congrArg (fun η ↦ η.drop δ.length) hpre_δ
      have hlen_eq : (δ.cast rfl hv0.symm).length = δ.length := Path.length_cast _ _ _
      have hd2 := InfinitePath.drop_length_prependPath γ (δ.cast rfl hv0.symm)
      rw [hlen_eq] at hd2
      rw [hd2] at hdrop
      exact hdrop.symm
    let g := Nat.gcd δ.length c.length
    have hdg : γ.drop g = γ :=
      InfinitePath.drop_gcd hdrop_δ (drop_length_periodicInfinitePath c hc.1)
    let w : Path _ _ :=
      ((γ.prefixPath g).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hdg)).cast hv0 hv0
    have hmul := InfinitePath.prefixPath_mul_eq_loopPow hdg (c.length / g)
    have hdiv : c.length / g * g = c.length := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hpow : c = w.loopPow (c.length / g) := by
      have h1 := congrArg toTotalList hmul
      rw [toTotalList_loopPow, toTotalList_cast, toTotalList_cast] at h1
      have hw_l : w.toTotalList = (γ.prefixPath g).toTotalList := by simp [w]
      apply toTotalList_injective
      rw [toTotalList_loopPow, hw_l, h1, hdiv]
      exact (toTotalList_prefixPath_periodicInfinitePath c hc.1).symm
    have hk_one : c.length / g = 1 := hc.eq_one_of_eq_loopPow hpow
    have hle_g : g ≤ δ.length := Nat.gcd_le_left c.length hδ_pos
    have hc_eq_g : c.length = g := by rw [← hdiv, hk_one, Nat.one_mul]
    omega

end PrimitiveClosed

end Path

end Quiver
