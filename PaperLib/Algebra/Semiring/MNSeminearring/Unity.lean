module

public import PaperLib.Algebra.Semiring.MNSeminearring.Substructure

/-!
# Unity and Invertible Elements in $(m, n)$-Seminearrings

This module develops $g$-identities (unities) and invertible elements ($g$-inverses) in
$t$-$(m, n)$-seminearrings $(R, f, g)$:
1. Unity insertion invariance: inserting a unity $e$ at any slot of an $(n - 1)$-tuple yields
   the same $n$-ary product (`IsUnity.mul_insertAt_eq`).
2. Ideal absorption of unity: for $n \ge 2$, any $(m, n)$-ideal containing a unity $e$ equals
   the whole carrier (`IsUnity.ideal_eq_univ_of_mem`).
3. Derived binary monoid structure $(R, \star_e, e)$ defined by $u \star_e v = g(u, v, e^{n-2})$
   for $n \ge 2$, showing $g(a_1, \dots, a_n) = a_1 \star_e \dots \star_e a_n$
   (`IsUnity.mul_eq_foldl_binOp`).
4. Invertible elements and $g$-inverses for $n \ge 2$ (`IsInverse`, `IsInvertible`,
   `invertibleSet`), including uniqueness of $g$-inverses (`IsUnity.isInverse_unique`),
   the four boundary cancellation identities (`IsUnity.mul_consTwo_eq_snocTwo_one`), and
   closure of invertible elements under the $n$-ary multiplication (`IsUnity.isInverse_mul_rev`,
   `IsUnity.isInvertible_mul`).

## Main definitions

- `PaperLib.MNSeminearring.IsUnity`, `PaperLib.MNSeminearring.HasUnity`:
  unity ($g$-identity) predicate and existence predicate.
- `PaperLib.MNSeminearring.binOp`:
  the derived binary monoid operation `u ⋆ v = S.mul (pairConst u v e)`.
- `PaperLib.MNSeminearring.IsInverse`, `PaperLib.MNSeminearring.IsInvertible`,
  `PaperLib.MNSeminearring.invertibleSet`:
  $g$-inverse relation, invertibility predicate, and set $\mathcal{I}(R)$ of invertible elements.

## Main results

- `PaperLib.MNSeminearring.IsUnity.mul_insertAt_eq`:
  `S.mul (insertAt a i e) = S.mul (insertAt a j e)` for all `a : Fin (n - 1) → R` and `i j : Fin n`.
- `PaperLib.MNSeminearring.IsUnity.ideal_eq_univ_of_mem`:
  for `2 ≤ n`, if `I` is an $(m, n)$-ideal containing a unity `e`, then `I = Set.univ`.
- `PaperLib.MNSeminearring.IsUnity.binOp_assoc`,
  `PaperLib.MNSeminearring.IsUnity.mul_eq_foldl_binOp`:
  associativity of `binOp` and reduction of `S.mul` to iterated `binOp` when `2 ≤ n`.
- `PaperLib.MNSeminearring.IsUnity.isInverse_unique`:
  uniqueness of $g$-inverses relative to a fixed unity `e` (for `2 ≤ n`).
- `PaperLib.MNSeminearring.IsUnity.mul_consTwo_eq_snocTwo_one`:
  the four cancellation equalities `g(x, y, a) = g(y, x, a) = g(a, x, y) = g(a, y, x) = g(a, e, e)`
  whenever `S.IsInverse e x y`.
- `PaperLib.MNSeminearring.IsUnity.isInverse_mul_rev`,
  `PaperLib.MNSeminearring.IsUnity.isInvertible_mul`:
  if each `a i` has $g$-inverse `b i`, then `g(bₙ, …, b₁)` is the $g$-inverse of `g(a₁, …, aₙ)`,
  so $\mathcal{I}(R)$ is closed under `S.mul`.

## References

- E. L. Post, *Polyadic groups*, Transactions of the American Mathematical Society **48** (1940),
  208–350, DOI:10.1090/s0002-9947-1940-0002894-7.
- H. J. Weinert, *Seminearrings, seminearfields and their semigroup-theoretical background*,
  Semigroup Forum **24** (1982), 231–254, DOI:10.1007/bf02572770.
- U. Hebisch and H. J. Weinert, *Semirings*, World Scientific, 1998, DOI:10.1142/3903.
- J. S. Golan, *Semirings and their Applications*, Springer, 1999,
  DOI:10.1007/978-94-015-9333-5.
- W. A. Dudek, *Idempotents in $n$-ary semigroups*, Southeast Asian Bulletin of Mathematics
  **25** (2001), 97–104, DOI:10.1007/s10012-001-0097-y.
- W. A. Dudek and K. Głazek, *Around the Hosszú–Gluskin theorem for $n$-ary groups*,
  Discrete Mathematics **308** (2008), 4861–4876, DOI:10.1016/j.disc.2007.09.005.
* M. S. L. Liedokto, *Structures of $(m,n)$-seminearring*, arXiv:2501.02678 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace MNSeminearring

universe u

variable {R : Type u} {m n : ℕ} {t : Fin n}

/-- An element `e : R` is a *unity* (or `$g$-identity`) of a $t$-$(m, n)$-seminearring `S` if
`S.mul (constAt e i a) = a` for all `a : R` and every `i : Fin n`. -/
@[expose] def IsUnity (S : MNSeminearring R m n t) (e : R) : Prop :=
  PolyadicOp.IsIdentity S.mul e

theorem isUnity_def (S : MNSeminearring R m n t) (e : R) :
    S.IsUnity e ↔ ∀ (a : R) (i : Fin n), S.mul (PolyadicOp.constAt e i a) = a :=
  Iff.rfl

/-- A $t$-$(m, n)$-seminearring `S` *has a unity* if there exists `e : R` satisfying `S.IsUnity e`.
-/
@[expose] def HasUnity (S : MNSeminearring R m n t) : Prop :=
  ∃ e : R, S.IsUnity e

theorem hasUnity_def (S : MNSeminearring R m n t) :
    S.HasUnity ↔ ∃ e : R, S.IsUnity e :=
  Iff.rfl

/-- The derived binary multiplication `binOp S e u v := S.mul (pairConst u v e)` associated to a
unity `e : R`. -/
@[expose] def binOp (S : MNSeminearring R m n t) (e u v : R) : R :=
  S.mul (PolyadicOp.pairConst u v e)

theorem binOp_def (S : MNSeminearring R m n t) (e u v : R) :
    S.binOp e u v = S.mul (PolyadicOp.pairConst u v e) :=
  rfl

/-- An element `b : R` is a *$g$-inverse* of `a : R` with respect to unity `e : R` if
`g(a, b, e^{n-2}) = e` and `g(b, a, e^{n-2}) = e`. -/
@[expose] def IsInverse (S : MNSeminearring R m n t) (e a b : R) : Prop :=
  S.mul (PolyadicOp.pairConst a b e) = e ∧ S.mul (PolyadicOp.pairConst b a e) = e

theorem isInverse_def (S : MNSeminearring R m n t) (e a b : R) :
    S.IsInverse e a b ↔
      S.mul (PolyadicOp.pairConst a b e) = e ∧ S.mul (PolyadicOp.pairConst b a e) = e :=
  Iff.rfl

/-- `IsInverse` is symmetric in `a` and `b`. -/
theorem IsInverse.symm {S : MNSeminearring R m n t} {e a b : R} (h : S.IsInverse e a b) :
    S.IsInverse e b a :=
  ⟨h.2, h.1⟩

/-- An element `a : R` is *invertible* with respect to unity `e : R` if it admits a $g$-inverse. -/
@[expose] def IsInvertible (S : MNSeminearring R m n t) (e a : R) : Prop :=
  ∃ b : R, S.IsInverse e a b

theorem isInvertible_def (S : MNSeminearring R m n t) (e a : R) :
    S.IsInvertible e a ↔ ∃ b : R, S.IsInverse e a b :=
  Iff.rfl

/-- The set $\mathcal{I}(R)$ of all elements of `R` that are invertible with respect to unity `e`.
-/
@[expose] def invertibleSet (S : MNSeminearring R m n t) (e : R) : Set R :=
  {a : R | S.IsInvertible e a}

@[simp, grind =]
theorem mem_invertibleSet (S : MNSeminearring R m n t) (e a : R) :
    a ∈ S.invertibleSet e ↔ S.IsInvertible e a :=
  Iff.rfl

namespace IsUnity

variable {S : MNSeminearring R m n t} {e : R}

/-- Applying `S.mul` to `constAt e i a` yields `a`. -/
@[simp]
theorem mul_constAt (he : S.IsUnity e) (a : R) (i : Fin n) :
    S.mul (PolyadicOp.constAt e i a) = a :=
  he a i

/-- Applying `S.mul` to the all-`e` tuple yields `e`. -/
@[simp]
theorem mul_const (he : S.IsUnity e) :
    S.mul (fun _ => e) = e := by
  have h := he e t
  have hEq : PolyadicOp.constAt e t e = fun _ => e := by
    ext r
    by_cases hrt : r = t
    · subst hrt; exact PolyadicOp.constAt_self e r e
    · exact PolyadicOp.constAt_of_ne e e hrt
  rwa [hEq] at h

/-- A unity `e` is its own $g$-inverse. -/
theorem isInverse_self (he : S.IsUnity e) : S.IsInverse e e e := by
  have hEq : PolyadicOp.pairConst (k := n) e e e = fun _ => e := by
    ext r
    rw [PolyadicOp.pairConst_apply]
    split_ifs <;> rfl
  exact ⟨by rw [hEq, he.mul_const], by rw [hEq, he.mul_const]⟩

/-- A unity `e` is invertible. -/
theorem isInvertible_self (he : S.IsUnity e) : S.IsInvertible e e :=
  ⟨e, he.isInverse_self⟩

/-- Adjacent unity swap: for any `(n - 1)`-tuple `a` and `i` with `i + 1 < n`, moving the inserted
unity `e` one step to the right preserves `S.mul`. -/
private theorem mul_insertAt_step (he : S.IsUnity e) (a : Fin (n - 1) → R)
    (i : ℕ) (hi : i + 1 < n) :
    S.mul (PolyadicOp.insertAt a ⟨i, by omega⟩ e) =
      S.mul (PolyadicOp.insertAt a ⟨i + 1, hi⟩ e) := by
  let x : Fin (n + n - 1) → R := fun q =>
    if h1 : q.val < i then a ⟨q.val, by omega⟩
    else if q.val = i then e
    else if q.val = i + 1 then a ⟨i, by omega⟩
    else if q.val < i + n + 1 then e
    else a ⟨q.val - n, by omega⟩
  have hslice_i : PolyadicOp.slice x ⟨i, by omega⟩ =
      PolyadicOp.constAt e ⟨1, by omega⟩ (a ⟨i, by omega⟩) := by
    ext r
    simp only [PolyadicOp.slice_apply]
    by_cases hr1 : r.val = 1
    · have hrf : r = ⟨1, by omega⟩ := Fin.ext hr1
      rw [hrf, PolyadicOp.constAt_self]
      dsimp [x]
      split_ifs <;> first | rfl | omega
    · have hne : r ≠ ⟨1, by omega⟩ := fun h => hr1 (congrArg Fin.val h)
      rw [PolyadicOp.constAt_of_ne _ _ hne]
      dsimp [x]
      split_ifs <;> first | rfl | omega
  have hslice_succ : PolyadicOp.slice x ⟨i + 1, hi⟩ =
      PolyadicOp.constAt e ⟨0, by omega⟩ (a ⟨i, by omega⟩) := by
    ext r
    simp only [PolyadicOp.slice_apply]
    by_cases hr0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hrf, PolyadicOp.constAt_self]
      dsimp [x]
      split_ifs <;> first | rfl | omega
    · have hne : r ≠ ⟨0, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
      rw [PolyadicOp.constAt_of_ne _ _ hne]
      dsimp [x]
      split_ifs <;> first | rfl | omega
  have houter_i : PolyadicOp.spliceOuter x ⟨i, by omega⟩ (a ⟨i, by omega⟩) =
      PolyadicOp.insertAt a ⟨i + 1, hi⟩ e := by
    ext r
    by_cases hlt : r.val < i
    · have h1 : r.val < (⟨i, by omega⟩ : Fin n).val := hlt
      have h2 : r.val < (⟨i + 1, hi⟩ : Fin n).val := by dsimp; omega
      rw [PolyadicOp.spliceOuter_apply_lt x ⟨i, by omega⟩ r _ h1,
          PolyadicOp.insertAt_apply_lt a ⟨i + 1, hi⟩ r _ h2]
      dsimp [x]
      split_ifs
      rfl
    · by_cases heq : r.val = i
      · have hrf : r = ⟨i, by omega⟩ := Fin.ext heq
        have h2 : (⟨i, by omega⟩ : Fin n).val < (⟨i + 1, hi⟩ : Fin n).val := by dsimp; omega
        rw [hrf, PolyadicOp.spliceOuter_apply_self,
            PolyadicOp.insertAt_apply_lt a ⟨i + 1, hi⟩ ⟨i, by omega⟩ _ h2]
      · by_cases hsucc : r.val = i + 1
        · have hrf : r = ⟨i + 1, hi⟩ := Fin.ext hsucc
          have h1 : (⟨i, by omega⟩ : Fin n).val < (⟨i + 1, hi⟩ : Fin n).val := by dsimp; omega
          rw [hrf, PolyadicOp.spliceOuter_apply_gt x ⟨i, by omega⟩ ⟨i + 1, hi⟩ _ h1,
              PolyadicOp.insertAt_apply_self]
          dsimp [x]
          split_ifs <;> first | rfl | omega
        · have h1 : (⟨i, by omega⟩ : Fin n).val < r.val := by dsimp; omega
          have h2 : (⟨i + 1, hi⟩ : Fin n).val < r.val := by dsimp; omega
          rw [PolyadicOp.spliceOuter_apply_gt x ⟨i, by omega⟩ r _ h1,
              PolyadicOp.insertAt_apply_gt a ⟨i + 1, hi⟩ r _ h2]
          dsimp [x]
          split_ifs <;> try omega
          congr 1; ext; dsimp; omega
  have houter_succ : PolyadicOp.spliceOuter x ⟨i + 1, hi⟩ (a ⟨i, by omega⟩) =
      PolyadicOp.insertAt a ⟨i, by omega⟩ e := by
    ext r
    by_cases hlt : r.val < i
    · have h1 : r.val < (⟨i + 1, hi⟩ : Fin n).val := by dsimp; omega
      have h2 : r.val < (⟨i, by omega⟩ : Fin n).val := hlt
      rw [PolyadicOp.spliceOuter_apply_lt x ⟨i + 1, hi⟩ r _ h1,
          PolyadicOp.insertAt_apply_lt a ⟨i, by omega⟩ r _ h2]
      dsimp [x]
      split_ifs
      rfl
    · by_cases heq : r.val = i
      · have hrf : r = ⟨i, by omega⟩ := Fin.ext heq
        have h1 : (⟨i, by omega⟩ : Fin n).val < (⟨i + 1, hi⟩ : Fin n).val := by dsimp; omega
        rw [hrf, PolyadicOp.spliceOuter_apply_lt x ⟨i + 1, hi⟩ ⟨i, by omega⟩ _ h1,
            PolyadicOp.insertAt_apply_self]
        dsimp [x]
        split_ifs <;> first | rfl | omega
      · by_cases hsucc : r.val = i + 1
        · have hrf : r = ⟨i + 1, hi⟩ := Fin.ext hsucc
          have h2 : (⟨i, by omega⟩ : Fin n).val < (⟨i + 1, hi⟩ : Fin n).val := by dsimp; omega
          rw [hrf, PolyadicOp.spliceOuter_apply_self,
              PolyadicOp.insertAt_apply_gt a ⟨i, by omega⟩ ⟨i + 1, hi⟩ _ h2]
          rfl
        · have h1 : (⟨i + 1, hi⟩ : Fin n).val < r.val := by dsimp; omega
          have h2 : (⟨i, by omega⟩ : Fin n).val < r.val := by dsimp; omega
          rw [PolyadicOp.spliceOuter_apply_gt x ⟨i + 1, hi⟩ r _ h1,
              PolyadicOp.insertAt_apply_gt a ⟨i, by omega⟩ r _ h2]
          dsimp [x]
          split_ifs <;> try omega
          congr 1; ext; dsimp; omega
  have hassoc := S.mul_assoc x ⟨i + 1, hi⟩ ⟨i, by omega⟩
  rw [hslice_succ, he, hslice_i, he, houter_succ, houter_i] at hassoc
  exact hassoc

/-- **Unity insertion invariance**: in a $t$-$(m, n)$-seminearring with unity `e`, inserting `e` at
any two positions `i, j : Fin n` of an `(n - 1)`-tuple `a` produces the same `S.mul` value. -/
theorem mul_insertAt_eq (he : S.IsUnity e) (a : Fin (n - 1) → R) (i j : Fin n) :
    S.mul (PolyadicOp.insertAt a i e) = S.mul (PolyadicOp.insertAt a j e) := by
  have hzero : ∀ k : ℕ, (hk : k < n) →
      S.mul (PolyadicOp.insertAt a ⟨0, by omega⟩ e) =
        S.mul (PolyadicOp.insertAt a ⟨k, hk⟩ e) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (he.mul_insertAt_step a k hk)
  exact (hzero i.val i.isLt).symm.trans (hzero j.val j.isLt)

/-- **Ideal containing unity equals the whole seminearring**: for `2 ≤ n`, if `I` is an
$(m, n)$-ideal of `S` and `e ∈ I` is a unity of `S`, then `I = Set.univ`. -/
theorem ideal_eq_univ_of_mem (he : S.IsUnity e) (hn : 2 ≤ n) {I : Set R}
    (hI : S.IsIdeal I) (hmem : e ∈ I) :
    I = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  have h1lt : 1 < n := by omega
  have h0lt : 0 < n := Nat.zero_lt_of_lt h1lt
  have hEq : PolyadicOp.constAt e ⟨0, h0lt⟩ a =
      PolyadicOp.replaceAt (PolyadicOp.constAt e ⟨0, h0lt⟩ a) ⟨1, h1lt⟩ e := by
    ext r
    by_cases h1 : r = ⟨1, h1lt⟩
    · subst h1
      have hne : (⟨1, h1lt⟩ : Fin n) ≠ ⟨0, h0lt⟩ := by simp [Fin.ext_iff]
      rw [PolyadicOp.constAt_of_ne _ _ hne, PolyadicOp.replaceAt_self]
    · rw [PolyadicOp.replaceAt_of_ne _ _ h1]
  rw [← he a ⟨0, h0lt⟩, hEq]
  exact hI.mul_replaceAt_mem ⟨1, h1lt⟩ _ hmem

/-- Left identity law for the derived binary operation `binOp`. -/
@[simp]
theorem binOp_left_id (he : S.IsUnity e) (hn : 2 ≤ n) (a : R) :
    S.binOp e e a = a := by
  have hEq : PolyadicOp.pairConst (k := n) e a e = PolyadicOp.constAt e ⟨1, by omega⟩ a := by
    ext r
    by_cases h1 : r = ⟨1, by omega⟩
    · subst h1
      rw [PolyadicOp.pairConst_one hn, PolyadicOp.constAt_self]
    · rw [PolyadicOp.constAt_of_ne _ _ h1, PolyadicOp.pairConst_apply]
      have hne1 : r.val ≠ 1 := fun h => h1 (Fin.ext h)
      by_cases h0 : r.val = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right hne1]
  rw [binOp_def, hEq, he]

/-- Right identity law for the derived binary operation `binOp`. -/
@[simp]
theorem binOp_right_id (he : S.IsUnity e) (hn : 2 ≤ n) (a : R) :
    S.binOp e a e = a := by
  have hEq : PolyadicOp.pairConst (k := n) a e e = PolyadicOp.constAt e ⟨0, by omega⟩ a := by
    ext r
    by_cases h0 : r = ⟨0, by omega⟩
    · subst h0
      rw [PolyadicOp.pairConst_zero hn, PolyadicOp.constAt_self]
    · rw [PolyadicOp.constAt_of_ne _ _ h0, PolyadicOp.pairConst_apply]
      have hne0 : r.val ≠ 0 := fun h => h0 (Fin.ext h)
      by_cases h1 : r.val = 1
      · rw [ite_eq_right hne0, ite_eq_left h1]
      · rw [ite_eq_right hne0, ite_eq_right h1]
  rw [binOp_def, hEq, he]

/-- Binary reduction on the left of a `(n - 2)`-tuple:
`g(u, v, a) = g(binOp S e u v, e, a)` for `2 ≤ n`. -/
theorem mul_consTwo_eq_binOp (he : S.IsUnity e) (hn : 2 ≤ n)
    (u v : R) (a : Fin (n - 2) → R) :
    S.mul (PolyadicOp.consTwo u v a) =
      S.mul (PolyadicOp.consTwo (S.binOp e u v) e a) := by
  let x : Fin (n + n - 1) → R := fun q =>
    if hq0 : q.val = 0 then u
    else if hq1 : q.val = 1 then v
    else if hqn : q.val < n + 1 then e
    else a ⟨q.val - (n + 1), by omega⟩
  have hslice0 : PolyadicOp.slice x ⟨0, by omega⟩ = PolyadicOp.pairConst u v e := by
    ext r
    rw [PolyadicOp.slice_apply, PolyadicOp.pairConst_apply]
    dsimp [x]
    split_ifs <;> first | rfl | omega
  have hslice1 : PolyadicOp.slice x ⟨1, by omega⟩ =
      PolyadicOp.constAt e ⟨0, by omega⟩ v := by
    ext r
    simp only [PolyadicOp.slice_apply]
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      rw [hrf, PolyadicOp.constAt_self]
      rfl
    · have hne : r ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      rw [PolyadicOp.constAt_of_ne _ _ hne]
      dsimp [x]
      split_ifs <;> first | rfl | omega
  have houter0 : PolyadicOp.spliceOuter x ⟨0, by omega⟩ (S.binOp e u v) =
      PolyadicOp.consTwo (S.binOp e u v) e a := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      rw [hrf, PolyadicOp.spliceOuter_apply_self, PolyadicOp.consTwo_zero hn]
    · have hgt : (⟨0, by omega⟩ : Fin n).val < r.val := Nat.pos_of_ne_zero h0
      rw [PolyadicOp.spliceOuter_apply_gt x ⟨0, by omega⟩ r _ hgt]
      by_cases h1 : r.val = 1
      · have hrf : r = ⟨1, by omega⟩ := Fin.ext h1
        rw [hrf, PolyadicOp.consTwo_one hn]
        dsimp [x]
        split_ifs <;> first | rfl | omega
      · have h2 : 2 ≤ r.val := by omega
        rw [PolyadicOp.consTwo_of_two_le _ _ _ _ h2]
        dsimp [x]
        split_ifs <;> try omega
        congr 1; ext; dsimp; omega
  have houter1 : PolyadicOp.spliceOuter x ⟨1, by omega⟩ v =
      PolyadicOp.consTwo u v a := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      have hlt01 : (⟨0, by omega⟩ : Fin n).val < (⟨1, by omega⟩ : Fin n).val := by dsimp; omega
      rw [hrf, PolyadicOp.spliceOuter_apply_lt x ⟨1, by omega⟩ ⟨0, by omega⟩ _ hlt01,
          PolyadicOp.consTwo_zero hn]
      rfl
    · by_cases h1 : r.val = 1
      · have hrf : r = ⟨1, by omega⟩ := Fin.ext h1
        rw [hrf, PolyadicOp.spliceOuter_apply_self, PolyadicOp.consTwo_one hn]
      · have h2 : 2 ≤ r.val := by omega
        have hgt : (⟨1, by omega⟩ : Fin n).val < r.val := by dsimp; omega
        rw [PolyadicOp.spliceOuter_apply_gt x ⟨1, by omega⟩ r _ hgt,
            PolyadicOp.consTwo_of_two_le _ _ _ _ h2]
        dsimp [x]
        split_ifs <;> try omega
        congr 1; ext; dsimp; omega
  have hassoc := S.mul_assoc x ⟨1, by omega⟩ ⟨0, by omega⟩
  rw [hslice1, he, houter1, hslice0, ← binOp_def, houter0] at hassoc
  exact hassoc

/-- Binary reduction on the right of a `(n - 2)`-tuple:
`g(a, u, v) = g(a, binOp S e u v, e)` for `2 ≤ n`. -/
theorem mul_snocTwo_eq_binOp (he : S.IsUnity e) (hn : 2 ≤ n)
    (a : Fin (n - 2) → R) (u v : R) :
    S.mul (PolyadicOp.snocTwo a u v) =
      S.mul (PolyadicOp.snocTwo a (S.binOp e u v) e) := by
  let x : Fin (n + n - 1) → R := fun q =>
    if hlt : q.val < n - 2 then a ⟨q.val, hlt⟩
    else if q.val = n - 2 then u
    else if q.val = n - 1 then v
    else e
  have hslice_penult : PolyadicOp.slice x ⟨n - 2, by omega⟩ = PolyadicOp.pairConst u v e := by
    ext r
    rw [PolyadicOp.slice_apply, PolyadicOp.pairConst_apply]
    dsimp [x]
    split_ifs <;> first | rfl | omega
  have hslice_last : PolyadicOp.slice x ⟨n - 1, by omega⟩ =
      PolyadicOp.constAt e ⟨0, by omega⟩ v := by
    ext r
    simp only [PolyadicOp.slice_apply]
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      rw [hrf, PolyadicOp.constAt_self]
      dsimp [x]
      split_ifs <;> first | rfl | omega
    · have hne : r ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      rw [PolyadicOp.constAt_of_ne _ _ hne]
      dsimp [x]
      split_ifs <;> first | rfl | omega
  have houter_penult :
      PolyadicOp.spliceOuter x ⟨n - 2, by omega⟩ (S.binOp e u v) =
        PolyadicOp.snocTwo a (S.binOp e u v) e := by
    ext r
    by_cases hlt : r.val < n - 2
    · have hlt' : r.val < (⟨n - 2, by omega⟩ : Fin n).val := hlt
      rw [PolyadicOp.spliceOuter_apply_lt x ⟨n - 2, by omega⟩ r _ hlt',
          PolyadicOp.snocTwo_lt _ _ _ _ hlt]
      dsimp [x]
      split_ifs
      rfl
    · by_cases heq : r.val = n - 2
      · have hrf : r = ⟨n - 2, by omega⟩ := Fin.ext heq
        rw [hrf, PolyadicOp.spliceOuter_apply_self, PolyadicOp.snocTwo_penult hn]
      · have hlast_val : r.val = n - 1 := by omega
        have hlast : r = ⟨n - 1, by omega⟩ := Fin.ext hlast_val
        have hLHS : PolyadicOp.spliceOuter x ⟨n - 2, by omega⟩ (S.binOp e u v) r = e := by
          have hgt : (⟨n - 2, by omega⟩ : Fin n).val < r.val := by dsimp; omega
          rw [PolyadicOp.spliceOuter_apply_gt x ⟨n - 2, by omega⟩ r _ hgt]
          dsimp [x]
          split_ifs <;> first | rfl | omega
        have hRHS : PolyadicOp.snocTwo a (S.binOp e u v) e r = e :=
          (congrArg (PolyadicOp.snocTwo a (S.binOp e u v) e) hlast).trans
            (PolyadicOp.snocTwo_last hn _ _ _)
        exact hLHS.trans hRHS.symm
  have houter_last : PolyadicOp.spliceOuter x ⟨n - 1, by omega⟩ v =
      PolyadicOp.snocTwo a u v := by
    ext r
    by_cases hlt : r.val < n - 2
    · have hlt' : r.val < (⟨n - 1, by omega⟩ : Fin n).val := by dsimp; omega
      rw [PolyadicOp.spliceOuter_apply_lt x ⟨n - 1, by omega⟩ r _ hlt',
          PolyadicOp.snocTwo_lt _ _ _ _ hlt]
      dsimp [x]
      split_ifs
      rfl
    · by_cases heq : r.val = n - 2
      · have hrf : r = ⟨n - 2, by omega⟩ := Fin.ext heq
        have hlt' : (⟨n - 2, by omega⟩ : Fin n).val < (⟨n - 1, by omega⟩ : Fin n).val := by
          dsimp; omega
        rw [hrf, PolyadicOp.spliceOuter_apply_lt x ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ _ hlt',
            PolyadicOp.snocTwo_penult hn]
        dsimp [x]
        rw [dite_eq_right (by omega)]
        exact ite_eq_left rfl
      · have hlast_val : r.val = n - 1 := by omega
        have hlast : r = ⟨n - 1, by omega⟩ := Fin.ext hlast_val
        have hLHS : PolyadicOp.spliceOuter x ⟨n - 1, by omega⟩ v r = v :=
          (congrArg (PolyadicOp.spliceOuter x ⟨n - 1, by omega⟩ v) hlast).trans
            (PolyadicOp.spliceOuter_apply_self x ⟨n - 1, by omega⟩ v)
        have hRHS : PolyadicOp.snocTwo a u v r = v :=
          (congrArg (PolyadicOp.snocTwo a u v) hlast).trans
            (PolyadicOp.snocTwo_last hn _ _ _)
        exact hLHS.trans hRHS.symm
  have hassoc := S.mul_assoc x ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
  rw [hslice_last, he, houter_last, hslice_penult, ← binOp_def, houter_penult] at hassoc
  exact hassoc

/-- Sliding two leading unities to the end: `g(e, e, a) = g(a, e, e)` for any `a : Fin (n - 2) → R`
and `2 ≤ n`. -/
theorem mul_consTwo_one_eq_snocTwo_one (he : S.IsUnity e) (hn : 2 ≤ n)
    (a : Fin (n - 2) → R) :
    S.mul (PolyadicOp.consTwo e e a) = S.mul (PolyadicOp.snocTwo a e e) := by
  let b1 : Fin (n - 1) → R := fun r =>
    if h0 : r.val = 0 then e else a ⟨r.val - 1, by omega⟩
  let b2 : Fin (n - 1) → R := fun r =>
    if hlt : r.val < n - 2 then a ⟨r.val, hlt⟩ else e
  have h1 : PolyadicOp.consTwo e e a = PolyadicOp.insertAt b1 ⟨0, by omega⟩ e := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      rw [hrf, PolyadicOp.consTwo_zero hn, PolyadicOp.insertAt_apply_self]
    · have hgt : (⟨0, by omega⟩ : Fin n).val < r.val := Nat.pos_of_ne_zero h0
      rw [PolyadicOp.insertAt_apply_gt b1 ⟨0, by omega⟩ r _ hgt]
      by_cases h1' : r.val = 1
      · have hrf : r = ⟨1, by omega⟩ := Fin.ext h1'
        have hLHS : PolyadicOp.consTwo e e a r = e := by
          rw [hrf]; exact PolyadicOp.consTwo_one hn e e a
        have hRHS : b1 ⟨r.val - 1, by omega⟩ = e := by
          dsimp [b1]; exact dite_eq_left (by omega)
        exact hLHS.trans hRHS.symm
      · have h2 : 2 ≤ r.val := by omega
        rw [PolyadicOp.consTwo_of_two_le _ _ _ _ h2]
        dsimp [b1]
        rw [dite_eq_right (by omega : r.val - 1 ≠ 0)]
        exact congrArg a (Fin.ext (by dsimp; omega))
  have h2 : PolyadicOp.insertAt b1 ⟨n - 1, by omega⟩ e =
      PolyadicOp.insertAt b2 ⟨0, by omega⟩ e := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      have hlt : (⟨0, by omega⟩ : Fin n).val < (⟨n - 1, by omega⟩ : Fin n).val := by
        dsimp; omega
      rw [hrf, PolyadicOp.insertAt_apply_lt b1 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ _ hlt,
          PolyadicOp.insertAt_apply_self]
      rfl
    · have hgt0 : (⟨0, by omega⟩ : Fin n).val < r.val := Nat.pos_of_ne_zero h0
      rw [PolyadicOp.insertAt_apply_gt b2 ⟨0, by omega⟩ r _ hgt0]
      by_cases hlast : r.val = n - 1
      · have hrf : r = ⟨n - 1, by omega⟩ := Fin.ext hlast
        have hLHS : PolyadicOp.insertAt b1 ⟨n - 1, by omega⟩ e r = e := by
          have hsub : PolyadicOp.insertAt b1 ⟨n - 1, by omega⟩ e ⟨n - 1, by omega⟩ = e :=
            PolyadicOp.insertAt_apply_self b1 ⟨n - 1, by omega⟩ e
          exact (congrArg (PolyadicOp.insertAt b1 ⟨n - 1, by omega⟩ e) hrf).trans hsub
        have hRHS : b2 ⟨r.val - 1, by omega⟩ = e := by
          dsimp [b2]; exact dite_eq_right (by omega)
        exact hLHS.trans hRHS.symm
      · have hlt : r.val < (⟨n - 1, by omega⟩ : Fin n).val := by
          dsimp; omega
        rw [PolyadicOp.insertAt_apply_lt b1 ⟨n - 1, by omega⟩ r _ hlt]
        dsimp [b1, b2]
        rw [dite_eq_right h0, dite_eq_left (by omega : r.val - 1 < n - 2)]
  have h3 : PolyadicOp.insertAt b2 ⟨n - 1, by omega⟩ e = PolyadicOp.snocTwo a e e := by
    ext r
    by_cases hlt : r.val < n - 2
    · have hlt' : r.val < (⟨n - 1, by omega⟩ : Fin n).val := by dsimp; omega
      rw [PolyadicOp.insertAt_apply_lt b2 ⟨n - 1, by omega⟩ r _ hlt',
          PolyadicOp.snocTwo_lt _ _ _ _ hlt]
      dsimp [b2]
      exact dite_eq_left hlt
    · by_cases hpen : r.val = n - 2
      · have hrf : r = ⟨n - 2, by omega⟩ := Fin.ext hpen
        have hlt' : (⟨n - 2, by omega⟩ : Fin n).val < (⟨n - 1, by omega⟩ : Fin n).val := by
          dsimp; omega
        rw [hrf, PolyadicOp.insertAt_apply_lt b2 ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ _ hlt',
            PolyadicOp.snocTwo_penult hn]
        dsimp [b2]
        exact dite_eq_right (by omega : ¬ n - 2 < n - 2)
      · have hlast_val : r.val = n - 1 := by omega
        have hlast : r = ⟨n - 1, by omega⟩ := Fin.ext hlast_val
        have hLHS : PolyadicOp.insertAt b2 ⟨n - 1, by omega⟩ e r = e :=
          (congrArg (PolyadicOp.insertAt b2 ⟨n - 1, by omega⟩ e) hlast).trans
            (PolyadicOp.insertAt_apply_self b2 ⟨n - 1, by omega⟩ e)
        have hRHS : PolyadicOp.snocTwo a e e r = e :=
          (congrArg (PolyadicOp.snocTwo a e e) hlast).trans
            (PolyadicOp.snocTwo_last hn _ _ _)
        exact hLHS.trans hRHS.symm
  calc
    S.mul (PolyadicOp.consTwo e e a)
      = S.mul (PolyadicOp.insertAt b1 ⟨0, by omega⟩ e) := by rw [h1]
    _ = S.mul (PolyadicOp.insertAt b1 ⟨n - 1, by omega⟩ e) :=
        he.mul_insertAt_eq b1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    _ = S.mul (PolyadicOp.insertAt b2 ⟨0, by omega⟩ e) := by rw [h2]
    _ = S.mul (PolyadicOp.insertAt b2 ⟨n - 1, by omega⟩ e) :=
        he.mul_insertAt_eq b2 ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    _ = S.mul (PolyadicOp.snocTwo a e e) := by rw [h3]

/-- **Inverse boundary cancellation**: if `y` is a $g$-inverse of `x` with respect to unity `e`
(for `2 ≤ n`), then for every `(n - 2)`-tuple `a`,
`g(x, y, a) = g(y, x, a) = g(a, x, y) = g(a, y, x) = g(a, e, e)`. -/
theorem mul_consTwo_eq_snocTwo_one (he : S.IsUnity e) (hn : 2 ≤ n)
    {x y : R} (hinv : S.IsInverse e x y) (a : Fin (n - 2) → R) :
    S.mul (PolyadicOp.consTwo x y a) = S.mul (PolyadicOp.snocTwo a e e) ∧
    S.mul (PolyadicOp.consTwo y x a) = S.mul (PolyadicOp.snocTwo a e e) ∧
    S.mul (PolyadicOp.snocTwo a x y) = S.mul (PolyadicOp.snocTwo a e e) ∧
    S.mul (PolyadicOp.snocTwo a y x) = S.mul (PolyadicOp.snocTwo a e e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he.mul_consTwo_eq_binOp hn x y a, binOp_def, hinv.1,
      he.mul_consTwo_one_eq_snocTwo_one hn]
  · rw [he.mul_consTwo_eq_binOp hn y x a, binOp_def, hinv.2,
      he.mul_consTwo_one_eq_snocTwo_one hn]
  · rw [he.mul_snocTwo_eq_binOp hn a x y, binOp_def, hinv.1]
  · rw [he.mul_snocTwo_eq_binOp hn a y x, binOp_def, hinv.2]

/-- **Associativity of the derived binary operation**: for `2 ≤ n`,
`binOp S e (binOp S e u v) w = binOp S e u (binOp S e v w)`. -/
theorem binOp_assoc (he : S.IsUnity e) (hn : 2 ≤ n) (u v w : R) :
    S.binOp e (S.binOp e u v) w = S.binOp e u (S.binOp e v w) := by
  have hslide : S.mul (fun r : Fin n =>
      if r.val = 0 then v else if r.val = n - 1 then w else e) = S.binOp e v w := by
    have hpos : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkn : k < n) →
        S.mul (fun r : Fin n => if r.val = 0 then v else if r.val = k then w else e) =
          S.binOp e v w := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hkn
        by_cases hk0 : k = 0
        · subst hk0
          rfl
        · let b' : Fin (n - 1) → R := fun r =>
            if r.val = 0 then v else if r.val = k then w else e
          have hL : (fun r : Fin n => if r.val = 0 then v else if r.val = k + 1 then w else e) =
              PolyadicOp.insertAt b' ⟨k, by omega⟩ e := by
            ext r
            by_cases hlt : r.val < k
            · have hlt' : r.val < (⟨k, by omega⟩ : Fin n).val := hlt
              rw [PolyadicOp.insertAt_apply_lt b' ⟨k, by omega⟩ r _ hlt']
              dsimp [b']
              split_ifs <;> first | rfl | omega
            · by_cases heq : r.val = k
              · have hrf : r = ⟨k, by omega⟩ := Fin.ext heq
                have hLHS : (if r.val = 0 then v else if r.val = k + 1 then w else e) = e := by
                  rw [hrf]; dsimp; split_ifs <;> first | rfl | omega
                have hRHS : PolyadicOp.insertAt b' ⟨k, by omega⟩ e r = e := by
                  exact (congrArg (PolyadicOp.insertAt b' ⟨k, by omega⟩ e) hrf).trans
                    (PolyadicOp.insertAt_apply_self b' ⟨k, by omega⟩ e)
                exact hLHS.trans hRHS.symm
              · have hgt : (⟨k, by omega⟩ : Fin n).val < r.val := by dsimp; omega
                rw [PolyadicOp.insertAt_apply_gt b' ⟨k, by omega⟩ r _ hgt]
                dsimp [b']
                split_ifs <;> first | rfl | omega
          have hR : PolyadicOp.insertAt b' ⟨k + 1, hkn⟩ e =
              (fun r : Fin n => if r.val = 0 then v else if r.val = k then w else e) := by
            ext r
            by_cases hlt : r.val < k + 1
            · have hlt' : r.val < (⟨k + 1, hkn⟩ : Fin n).val := hlt
              rw [PolyadicOp.insertAt_apply_lt b' ⟨k + 1, hkn⟩ r _ hlt']
            · by_cases heq : r.val = k + 1
              · have hrf : r = ⟨k + 1, hkn⟩ := Fin.ext heq
                have hLHS : PolyadicOp.insertAt b' ⟨k + 1, hkn⟩ e r = e := by
                  exact (congrArg (PolyadicOp.insertAt b' ⟨k + 1, hkn⟩ e) hrf).trans
                    (PolyadicOp.insertAt_apply_self b' ⟨k + 1, hkn⟩ e)
                have hRHS : (if r.val = 0 then v else if r.val = k then w else e) = e := by
                  rw [hrf]; dsimp; split_ifs <;> first | rfl | omega
                exact hLHS.trans hRHS.symm
              · have hgt : (⟨k + 1, hkn⟩ : Fin n).val < r.val := by dsimp; omega
                rw [PolyadicOp.insertAt_apply_gt b' ⟨k + 1, hkn⟩ r _ hgt]
                dsimp [b']
                split_ifs <;> first | rfl | omega
          rw [hL, he.mul_insertAt_eq b' ⟨k, by omega⟩ ⟨k + 1, hkn⟩, hR]
          exact ih (by omega) (by omega)
    exact hpos (n - 1) (by omega) (by omega)
  let x : Fin (n + n - 1) → R := fun q =>
    if q.val = 0 then u
    else if q.val = 1 then v
    else if q.val = n then w
    else e
  have hslice0 : PolyadicOp.slice x ⟨0, by omega⟩ = PolyadicOp.pairConst u v e := by
    ext r
    rw [PolyadicOp.slice_apply, PolyadicOp.pairConst_apply]
    dsimp [x]
    split_ifs <;> first | rfl | omega
  have hslice1 : PolyadicOp.slice x ⟨1, by omega⟩ =
      fun r : Fin n => if r.val = 0 then v else if r.val = n - 1 then w else e := by
    ext r
    simp only [PolyadicOp.slice_apply]
    dsimp [x]
    split_ifs <;> first | rfl | omega
  have houter0 : PolyadicOp.spliceOuter x ⟨0, by omega⟩ (S.binOp e u v) =
      PolyadicOp.pairConst (S.binOp e u v) w e := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      rw [hrf, PolyadicOp.spliceOuter_apply_self, PolyadicOp.pairConst_zero hn]
    · have hgt : (⟨0, by omega⟩ : Fin n).val < r.val := Nat.pos_of_ne_zero h0
      rw [PolyadicOp.spliceOuter_apply_gt x ⟨0, by omega⟩ r _ hgt, PolyadicOp.pairConst_apply]
      dsimp [x]
      split_ifs <;> first | rfl | omega
  have houter1 : PolyadicOp.spliceOuter x ⟨1, by omega⟩ (S.binOp e v w) =
      PolyadicOp.pairConst u (S.binOp e v w) e := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      have hlt01 : (⟨0, by omega⟩ : Fin n).val < (⟨1, by omega⟩ : Fin n).val := by dsimp; omega
      rw [hrf, PolyadicOp.spliceOuter_apply_lt x ⟨1, by omega⟩ ⟨0, by omega⟩ _ hlt01,
          PolyadicOp.pairConst_zero hn]
      rfl
    · by_cases h1 : r.val = 1
      · have hrf : r = ⟨1, by omega⟩ := Fin.ext h1
        rw [hrf, PolyadicOp.spliceOuter_apply_self, PolyadicOp.pairConst_one hn]
      · have hgt : (⟨1, by omega⟩ : Fin n).val < r.val := by dsimp; omega
        rw [PolyadicOp.spliceOuter_apply_gt x ⟨1, by omega⟩ r _ hgt, PolyadicOp.pairConst_apply]
        dsimp [x]
        split_ifs <;> first | rfl | omega
  have hassoc := S.mul_assoc x ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [hslice0, ← binOp_def, houter0, hslice1, hslide, houter1] at hassoc
  exact hassoc

/-- Helper for `mul_eq_foldl_binOp`: slides the `k`-th factor left from slot `j` to slot `1`
past already-absorbed unities `e`. -/
private theorem slide_ak_foldl_binOp (he : S.IsUnity e) (hn : 2 ≤ n)
    (a : Fin n → R) (acc : R) (k : ℕ) (hk : k < n) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      S.mul (fun r : Fin n =>
        if r.val = 0 then acc
        else if r.val = j then a ⟨k, hk⟩
        else if r.val < k + 1 then e
        else a r) =
      S.mul (fun r : Fin n =>
        if r.val = 0 then acc
        else if r.val = 1 then a ⟨k, hk⟩
        else if r.val < k + 1 then e
        else a r) := by
  intro j hj1
  induction j with
  | zero => omega
  | succ j ihj =>
    intro hjk
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · let b' : Fin (n - 1) → R := fun r =>
        if r.val = 0 then acc
        else if r.val = j then a ⟨k, hk⟩
        else if r.val < k then e
        else a ⟨r.val + 1, by omega⟩
      have hL : (fun r : Fin n =>
          if r.val = 0 then acc
          else if r.val = j + 1 then a ⟨k, hk⟩
          else if r.val < k + 1 then e
          else a r) = PolyadicOp.insertAt b' ⟨j, by omega⟩ e := by
        ext r
        by_cases hlt : r.val < j
        · have hlt' : r.val < (⟨j, by omega⟩ : Fin n).val := hlt
          rw [PolyadicOp.insertAt_apply_lt b' ⟨j, by omega⟩ r _ hlt']
          dsimp [b']
          split_ifs <;> first | rfl | omega
        · by_cases heq : r.val = j
          · have hrf : r = ⟨j, by omega⟩ := Fin.ext heq
            rw [hrf, PolyadicOp.insertAt_apply_self]
            dsimp
            split_ifs <;> first | rfl | omega
          · have hgt : (⟨j, by omega⟩ : Fin n).val < r.val := by dsimp; omega
            rw [PolyadicOp.insertAt_apply_gt b' ⟨j, by omega⟩ r _ hgt]
            dsimp [b']
            rw [ite_eq_right (by omega : r.val ≠ 0),
                ite_eq_right (by omega : r.val - 1 ≠ 0)]
            by_cases hsucc : r.val = j + 1
            · rw [ite_eq_left hsucc, ite_eq_left (by omega : r.val - 1 = j)]
            · rw [ite_eq_right hsucc, ite_eq_right (by omega : r.val - 1 ≠ j)]
              by_cases hltk1 : r.val < k + 1
              · rw [ite_eq_left hltk1, ite_eq_left (by omega : r.val - 1 < k)]
              · rw [ite_eq_right hltk1, ite_eq_right (by omega : ¬ r.val - 1 < k)]
                exact congrArg a (Fin.ext (by dsimp; omega))
      have hR : PolyadicOp.insertAt b' ⟨j + 1, by omega⟩ e =
          (fun r : Fin n =>
            if r.val = 0 then acc
            else if r.val = j then a ⟨k, hk⟩
            else if r.val < k + 1 then e
            else a r) := by
        ext r
        by_cases hlt : r.val < j + 1
        · have hlt' : r.val < (⟨j + 1, by omega⟩ : Fin n).val := hlt
          rw [PolyadicOp.insertAt_apply_lt b' ⟨j + 1, by omega⟩ r _ hlt']
          dsimp [b']
          split_ifs <;> first | rfl | omega
        · by_cases heq : r.val = j + 1
          · have hrf : r = ⟨j + 1, by omega⟩ := Fin.ext heq
            rw [hrf, PolyadicOp.insertAt_apply_self]
            dsimp
            split_ifs <;> first | rfl | omega
          · have hgt : (⟨j + 1, by omega⟩ : Fin n).val < r.val := by dsimp; omega
            rw [PolyadicOp.insertAt_apply_gt b' ⟨j + 1, by omega⟩ r _ hgt]
            dsimp [b']
            rw [ite_eq_right (by omega : r.val - 1 ≠ 0),
                ite_eq_right (by omega : r.val - 1 ≠ j),
                ite_eq_right (by omega : r.val ≠ 0),
                ite_eq_right (by omega : r.val ≠ j)]
            by_cases hltk1 : r.val < k + 1
            · rw [ite_eq_left (by omega : r.val - 1 < k), ite_eq_left hltk1]
            · rw [ite_eq_right (by omega : ¬ r.val - 1 < k), ite_eq_right hltk1]
              exact congrArg a (Fin.ext (by dsimp; omega))
      rw [hL, he.mul_insertAt_eq b' ⟨j, by omega⟩ ⟨j + 1, by omega⟩, hR]
      exact ihj (by omega) (by omega)

/-- **Reduction of the $n$-ary product to the derived binary monoid** (Post–Hosszú–Gluskin
reduction for $n$-semigroups with unity): for `2 ≤ n` and any `a : Fin n → R`,
`S.mul a = (List.ofFn a).foldl (S.binOp e) e`. -/
theorem mul_eq_foldl_binOp (he : S.IsUnity e) (hn : 2 ≤ n) (a : Fin n → R) :
    S.mul a = (List.ofFn a).foldl (S.binOp e) e := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      S.mul a =
        S.mul (fun r : Fin n =>
          if r.val = 0 then ((List.ofFn a).take k).foldl (S.binOp e) e
          else if r.val < k then e
          else a r) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have htake : (List.ofFn a).take 1 = [a ⟨0, by omega⟩] := by
          refine List.ext_getElem ?_ ?_
          · simp; omega
          · intro r h1 h2
            have hr0 : r = 0 := by simp at h2; omega
            subst hr0
            simp
        rw [htake]
        simp only [List.foldl_cons, List.foldl_nil, he.binOp_left_id hn]
        congr 1
        ext r
        by_cases h0 : r.val = 0
        · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
          rw [hrf]; simp
        · split_ifs <;> first | rfl | omega
      · rw [ih (by omega) (by omega)]
        set acc : R := ((List.ofFn a).take k).foldl (S.binOp e) e
        have htake_succ : (List.ofFn a).take (k + 1) =
            (List.ofFn a).take k ++ [a ⟨k, by omega⟩] := by
          rw [List.take_add_one]
          simp [List.getElem?_eq_getElem (by simp; omega : k < (List.ofFn a).length)]
        have hacc_succ : ((List.ofFn a).take (k + 1)).foldl (S.binOp e) e =
            S.binOp e acc (a ⟨k, by omega⟩) := by
          rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hacc_succ]
        have hEq_lhs :
            (fun r : Fin n => if r.val = 0 then acc else if r.val < k then e else a r) =
            (fun r : Fin n =>
              if r.val = 0 then acc
              else if r.val = k then a ⟨k, by omega⟩
              else if r.val < k + 1 then e
              else a r) := by
          ext r
          by_cases heqk : r.val = k
          · have hrf : r = ⟨k, by omega⟩ := Fin.ext heqk
            rw [hrf]
            dsimp
            split_ifs <;> first | rfl | omega
          · split_ifs <;> first | rfl | omega
        rw [hEq_lhs, he.slide_ak_foldl_binOp hn a acc k (by omega) k (by omega) (le_refl k)]
        let tail : Fin (n - 2) → R := fun r =>
          if r.val + 2 < k + 1 then e else a ⟨r.val + 2, by omega⟩
        have hcons1 :
            (fun r : Fin n =>
              if r.val = 0 then acc
              else if r.val = 1 then a ⟨k, by omega⟩
              else if r.val < k + 1 then e
              else a r) = PolyadicOp.consTwo acc (a ⟨k, by omega⟩) tail := by
          ext r
          by_cases h0 : r.val = 0
          · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
            rw [ite_eq_left h0, hrf, PolyadicOp.consTwo_zero hn]
          · by_cases h1 : r.val = 1
            · have hrf : r = ⟨1, by omega⟩ := Fin.ext h1
              rw [ite_eq_right h0, ite_eq_left h1, hrf, PolyadicOp.consTwo_one hn]
            · have h2 : 2 ≤ r.val := by omega
              rw [PolyadicOp.consTwo_of_two_le _ _ _ _ h2]
              dsimp [tail]
              split_ifs <;> try omega
              · rfl
              · exact congrArg a (Fin.ext (by dsimp; omega))
        have hcons2 :
            PolyadicOp.consTwo (S.binOp e acc (a ⟨k, by omega⟩)) e tail =
            (fun r : Fin n =>
              if r.val = 0 then S.binOp e acc (a ⟨k, by omega⟩)
              else if r.val < k + 1 then e
              else a r) := by
          ext r
          by_cases h0 : r.val = 0
          · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
            rw [ite_eq_left h0, hrf, PolyadicOp.consTwo_zero hn]
          · by_cases h1 : r.val = 1
            · have hlt : r.val < k + 1 := by omega
              have hrf : r = ⟨1, by omega⟩ := Fin.ext h1
              rw [ite_eq_right h0, ite_eq_left hlt, hrf, PolyadicOp.consTwo_one hn]
            · have h2 : 2 ≤ r.val := by omega
              rw [PolyadicOp.consTwo_of_two_le _ _ _ _ h2]
              dsimp [tail]
              split_ifs <;> try omega
              · rfl
              · exact congrArg a (Fin.ext (by dsimp; omega))
        rw [hcons1, he.mul_consTwo_eq_binOp hn acc (a ⟨k, by omega⟩) tail, hcons2]
  have hfull := hstep n (by omega) (le_refl n)
  rw [List.take_of_length_le (by simp)] at hfull
  have hconst :
      (fun r : Fin n =>
        if r.val = 0 then (List.ofFn a).foldl (S.binOp e) e
        else if r.val < n then e
        else a r) =
      PolyadicOp.constAt e ⟨0, by omega⟩ ((List.ofFn a).foldl (S.binOp e) e) := by
    ext r
    by_cases h0 : r.val = 0
    · have hrf : r = ⟨0, by omega⟩ := Fin.ext h0
      rw [hrf, PolyadicOp.constAt_self]
      rfl
    · have hne : r ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      rw [PolyadicOp.constAt_of_ne _ _ hne]
      split_ifs <;> first | rfl | omega
  rw [hfull, hconst, he]

/-- Helper: `List.foldl (S.binOp e) (S.binOp e u v) L = S.binOp e u (L.foldl (S.binOp e) v)`. -/
private theorem foldl_binOp_assoc (he : S.IsUnity e) (hn : 2 ≤ n) (u : R) :
    ∀ (v : R) (L : List R),
      L.foldl (S.binOp e) (S.binOp e u v) = S.binOp e u (L.foldl (S.binOp e) v) := by
  intro v L
  induction L generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, he.binOp_assoc hn]
    exact ih (S.binOp e v x)

/-- Uniqueness of $g$-inverses relative to a fixed unity `e` (for `2 ≤ n`). -/
theorem isInverse_unique (he : S.IsUnity e) (hn : 2 ≤ n) {a b₁ b₂ : R}
    (h₁ : S.IsInverse e a b₁) (h₂ : S.IsInverse e a b₂) :
    b₁ = b₂ := by
  have h21 : S.binOp e a b₂ = e := h₂.1
  have h12 : S.binOp e b₁ a = e := h₁.2
  calc
    b₁ = S.binOp e b₁ e := (he.binOp_right_id hn b₁).symm
    _ = S.binOp e b₁ (S.binOp e a b₂) := by rw [h21]
    _ = S.binOp e (S.binOp e b₁ a) b₂ := (he.binOp_assoc hn b₁ a b₂).symm
    _ = S.binOp e e b₂ := by rw [h12]
    _ = b₂ := he.binOp_left_id hn b₂

/-- Helper: in the derived monoid `(R, binOp S e, e)`, the fold of a list `L` and the fold of a
reversed list of inverses `M` are mutual inverses. -/
private theorem isInverse_foldl_binOp (he : S.IsUnity e) (hn : 2 ≤ n) :
    ∀ (L M : List R), (hlen : L.length = M.length) →
      (∀ (k : ℕ) (hk : k < L.length),
        S.IsInverse e L[k] (M[k]'(by omega))) →
      S.IsInverse e
        (L.foldl (S.binOp e) e)
        (M.reverse.foldl (S.binOp e) e) := by
  intro L
  induction L with
  | nil =>
    intro M hlen _
    have hM : M = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hM
    exact he.isInverse_self
  | cons x xs ih =>
    intro M hlen hinv
    cases M with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hxy : S.IsInverse e x y := hinv 0 (by simp)
      have hrest : S.IsInverse e (xs.foldl (S.binOp e) e) (ys.reverse.foldl (S.binOp e) e) :=
        ih ys hlen' fun k hk => by
          simpa using hinv (k + 1) (Nat.succ_lt_succ hk)
      have hL : (x :: xs).foldl (S.binOp e) e = S.binOp e x (xs.foldl (S.binOp e) e) := by
        simp only [List.foldl_cons, he.binOp_left_id hn]
        have h := he.foldl_binOp_assoc hn x e xs
        rwa [he.binOp_right_id hn x] at h
      have hR : (y :: ys).reverse.foldl (S.binOp e) e =
          S.binOp e (ys.reverse.foldl (S.binOp e) e) y := by
        simp [List.reverse_cons, List.foldl_append]
      rw [hL, hR]
      have hrest1 : S.binOp e (xs.foldl (S.binOp e) e) (ys.reverse.foldl (S.binOp e) e) = e :=
        hrest.1
      have hrest2 : S.binOp e (ys.reverse.foldl (S.binOp e) e) (xs.foldl (S.binOp e) e) = e :=
        hrest.2
      have hxy1 : S.binOp e x y = e := hxy.1
      have hxy2 : S.binOp e y x = e := hxy.2
      constructor
      · change S.binOp e (S.binOp e x (xs.foldl (S.binOp e) e))
            (S.binOp e (ys.reverse.foldl (S.binOp e) e) y) = e
        calc
          S.binOp e (S.binOp e x (xs.foldl (S.binOp e) e))
              (S.binOp e (ys.reverse.foldl (S.binOp e) e) y)
            = S.binOp e x (S.binOp e (xs.foldl (S.binOp e) e)
                (S.binOp e (ys.reverse.foldl (S.binOp e) e) y)) := he.binOp_assoc hn _ _ _
          _ = S.binOp e x (S.binOp e (S.binOp e (xs.foldl (S.binOp e) e)
                (ys.reverse.foldl (S.binOp e) e)) y) := by rw [he.binOp_assoc hn]
          _ = S.binOp e x (S.binOp e e y) := by rw [hrest1]
          _ = S.binOp e x y := by rw [he.binOp_left_id hn]
          _ = e := hxy1
      · change S.binOp e (S.binOp e (ys.reverse.foldl (S.binOp e) e) y)
            (S.binOp e x (xs.foldl (S.binOp e) e)) = e
        calc
          S.binOp e (S.binOp e (ys.reverse.foldl (S.binOp e) e) y)
              (S.binOp e x (xs.foldl (S.binOp e) e))
            = S.binOp e (ys.reverse.foldl (S.binOp e) e)
                (S.binOp e y (S.binOp e x (xs.foldl (S.binOp e) e))) := he.binOp_assoc hn _ _ _
          _ = S.binOp e (ys.reverse.foldl (S.binOp e) e)
                (S.binOp e (S.binOp e y x) (xs.foldl (S.binOp e) e)) := by rw [he.binOp_assoc hn]
          _ = S.binOp e (ys.reverse.foldl (S.binOp e) e)
                (S.binOp e e (xs.foldl (S.binOp e) e)) := by rw [hxy2]
          _ = S.binOp e (ys.reverse.foldl (S.binOp e) e) (xs.foldl (S.binOp e) e) := by
              rw [he.binOp_left_id hn]
          _ = e := hrest2

/-- **Explicit $g$-inverse of an $n$-ary product**: if `b i` is a $g$-inverse of `a i` for each
`i : Fin n` (with `2 ≤ n`), then `g(b_{n-1}, …, b_0)` is a $g$-inverse of `g(a_0, …, a_{n-1})`. -/
theorem isInverse_mul_rev (he : S.IsUnity e) (hn : 2 ≤ n) (a b : Fin n → R)
    (hinv : ∀ i : Fin n, S.IsInverse e (a i) (b i)) :
    S.IsInverse e (S.mul a) (S.mul (fun i => b i.rev)) := by
  rw [he.mul_eq_foldl_binOp hn a, he.mul_eq_foldl_binOp hn (fun i => b i.rev)]
  have hrev : List.ofFn (fun i : Fin n => b i.rev) = (List.ofFn b).reverse := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro k h1 h2
      have hkn : k < n := by simpa using h1
      rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
      congr 1
      ext
      simp only [Fin.val_rev, List.length_ofFn]
      omega
  rw [hrev]
  exact he.isInverse_foldl_binOp hn (List.ofFn a) (List.ofFn b) (by simp) fun k hk => by
    have hkn : k < n := by simpa using hk
    simpa [List.getElem_ofFn] using hinv ⟨k, hkn⟩

/-- **Closure of invertible elements under $n$-ary multiplication**: for `2 ≤ n`, if every entry
of `a : Fin n → R` lies in $\mathcal{I}(R)$, then `S.mul a ∈ \mathcal{I}(R)`. -/
theorem isInvertible_mul (he : S.IsUnity e) (hn : 2 ≤ n) (a : Fin n → R)
    (ha : ∀ i : Fin n, S.IsInvertible e (a i)) :
    S.IsInvertible e (S.mul a) := by
  classical
  let b : Fin n → R := fun i => (ha i).choose
  have hb : ∀ i : Fin n, S.IsInverse e (a i) (b i) := fun i => (ha i).choose_spec
  exact ⟨S.mul (fun i => b i.rev), he.isInverse_mul_rev hn a b hb⟩

end IsUnity

end MNSeminearring

end PaperLib
