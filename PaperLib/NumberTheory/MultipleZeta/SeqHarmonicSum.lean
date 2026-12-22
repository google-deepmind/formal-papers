module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Sequence Multiple Harmonic Sums and Star Sums

This module develops finite multiple harmonic sums $Z_n(f_1, \dots, f_r)$ and multiple harmonic
star sums $Z_n^\star(f_1, \dots, f_r)$ associated to arbitrary finite lists of sequences
$f_1, \dots, f_r : \mathbb{N} \to R$, establishing:
* recursive definitions, boundary and upper-endpoint step recurrences, depth-$1$ reductions,
  pointwise congruence on $\{1, \dots, n\}$, and compatibility with ring homomorphisms over any
  semiring $R$;
* equivalence with sums of products indexed by strictly antitone and antitone tuples
  $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ over any commutative semiring $R$;
* the Sakugawa--Seki antipode identity
  $\sum_{j=0}^{r} (-1)^j Z_n(\mathrm{fs}_{<j}) Z_n^\star((\mathrm{fs}_{\ge j})^{\mathrm{rev}}) = 0$
  for nonempty sequence lists and the translation shift identities for $Z_n(\mathrm{fs}(\cdot + l))$
  and $Z_n^\star(\mathrm{fs}(\cdot + l))$ over any commutative ring $R$, together with concrete
  evaluations over $\mathbb{Z}$.

## Main declarations

- `MultipleZeta.seqHarmonicSum`, `MultipleZeta.seqHarmonicStarSum`: finite multiple harmonic sum
  $Z_n(f_1, \dots, f_r)$ and multiple harmonic star sum $Z_n^\star(f_1, \dots, f_r)$
- `MultipleZeta.seqHarmonicSum_succ`, `MultipleZeta.seqHarmonicStarSum_succ`,
  `MultipleZeta.seqHarmonicSum_congr`, `MultipleZeta.seqHarmonicStarSum_congr`,
  `MultipleZeta.seqHarmonicSum_map_ringHom`, `MultipleZeta.seqHarmonicStarSum_map_ringHom`:
  upper-endpoint recurrences, interval congruence, and ring-homomorphism compatibility
- `MultipleZeta.seqHarmonicSum_eq_sum_strictAnti`,
  `MultipleZeta.seqHarmonicStarSum_eq_sum_antitone`: representations as sums over strictly antitone
  and antitone tuples in $\mathrm{Fin}\,n$
- `MultipleZeta.sum_alternating_seqHarmonicSum_mul_seqHarmonicStarSum`,
  `MultipleZeta.sum_alternating_seqHarmonicStarSum_mul_seqHarmonicSum`: the Sakugawa--Seki
  antipode identities over commutative rings
- `MultipleZeta.seqHarmonicSum_shift`, `MultipleZeta.seqHarmonicStarSum_shift`: translation shift
  identities for sequence harmonic and star sums
- `MultipleZeta.seqHarmonicSum_three_id_sq`, `MultipleZeta.seqHarmonicStarSum_three_id_sq`:
  concrete depth-$2$ witnesses over $\mathbb{Z}$

## References

* Ce Xu, Jianqiang Zhao, *Explicit Relations of Some Variants of Convoluted Multiple Zeta
  Values*, arXiv:2103.01377 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open Finset

section Semiring

variable {R : Type*} [Semiring R]

/-- Finite multiple harmonic sum associated to a list of sequences
$f_1, \dots, f_r : \mathbb{N} \to R$ over a semiring $R$ with upper bound $n$:
$Z_n(f_1, \dots, f_r) = \sum_{n \ge m_1 > \cdots > m_r \ge 1} f_1(m_1) \cdots f_r(m_r)$,
with $Z_n(\varnothing) = 1$. -/
def seqHarmonicSum (n : ℕ) : List (ℕ → R) → R
  | [] => 1
  | f :: fs => ∑ m ∈ Finset.Icc 1 n, f m * seqHarmonicSum (m - 1) fs

/-- Finite multiple harmonic star sum associated to a list of sequences
$f_1, \dots, f_r : \mathbb{N} \to R$ over a semiring $R$ with upper bound $n$:
$Z_n^\star(f_1, \dots, f_r) = \sum_{n \ge m_1 \ge \cdots \ge m_r \ge 1} f_1(m_1) \cdots f_r(m_r)$,
with $Z_n^\star(\varnothing) = 1$. -/
def seqHarmonicStarSum (n : ℕ) : List (ℕ → R) → R
  | [] => 1
  | f :: fs => ∑ m ∈ Finset.Icc 1 n, f m * seqHarmonicStarSum m fs

/-- Explicit recursive definition of `MultipleZeta.seqHarmonicSum`. -/
theorem seqHarmonicSum_def (n : ℕ) (fs : List (ℕ → R)) :
    seqHarmonicSum n fs = match fs with
      | [] => 1
      | f :: fs' => ∑ m ∈ Finset.Icc 1 n, f m * seqHarmonicSum (m - 1) fs' := by
  cases fs <;> rfl

/-- Explicit recursive definition of `MultipleZeta.seqHarmonicStarSum`. -/
theorem seqHarmonicStarSum_def (n : ℕ) (fs : List (ℕ → R)) :
    seqHarmonicStarSum n fs = match fs with
      | [] => 1
      | f :: fs' => ∑ m ∈ Finset.Icc 1 n, f m * seqHarmonicStarSum m fs' := by
  cases fs <;> rfl

/-- The empty-list evaluation $Z_n(\varnothing) = 1$. -/
@[simp, grind =]
theorem seqHarmonicSum_nil (n : ℕ) : seqHarmonicSum n ([] : List (ℕ → R)) = 1 := rfl

/-- The empty-list evaluation $Z_n^\star(\varnothing) = 1$. -/
@[simp, grind =]
theorem seqHarmonicStarSum_nil (n : ℕ) : seqHarmonicStarSum n ([] : List (ℕ → R)) = 1 := rfl

/-- Recursive head-unfolding step for `MultipleZeta.seqHarmonicSum`. -/
@[simp, grind =]
theorem seqHarmonicSum_cons (n : ℕ) (f : ℕ → R) (fs : List (ℕ → R)) :
    seqHarmonicSum n (f :: fs) = ∑ m ∈ Finset.Icc 1 n, f m * seqHarmonicSum (m - 1) fs := rfl

/-- Recursive head-unfolding step for `MultipleZeta.seqHarmonicStarSum`. -/
@[simp, grind =]
theorem seqHarmonicStarSum_cons (n : ℕ) (f : ℕ → R) (fs : List (ℕ → R)) :
    seqHarmonicStarSum n (f :: fs) = ∑ m ∈ Finset.Icc 1 n, f m * seqHarmonicStarSum m fs := rfl

/-- At upper bound $n = 0$, `seqHarmonicSum 0 fs = 0` for every nonempty list `fs`. -/
@[simp, grind =]
theorem seqHarmonicSum_zero_of_ne_nil {fs : List (ℕ → R)} (h : fs ≠ []) :
    seqHarmonicSum 0 fs = 0 := by cases fs with | nil => contradiction | cons _ _ => simp

/-- At upper bound $n = 0$, `seqHarmonicStarSum 0 fs = 0` for every nonempty list `fs`. -/
@[simp, grind =]
theorem seqHarmonicStarSum_zero_of_ne_nil {fs : List (ℕ → R)} (h : fs ≠ []) :
    seqHarmonicStarSum 0 fs = 0 := by cases fs with | nil => contradiction | cons _ _ => simp

/-- When the upper bound $n$ is strictly less than the depth `fs.length`,
`seqHarmonicSum n fs = 0`. -/
@[simp, grind =]
theorem seqHarmonicSum_of_lt_length {n : ℕ} {fs : List (ℕ → R)} (h : n < fs.length) :
    seqHarmonicSum n fs = 0 := by
  induction fs generalizing n with
  | nil => simp at h
  | cons f fs ih =>
    rw [seqHarmonicSum_cons]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨_, _⟩
    rw [ih (by rw [List.length_cons] at h; omega), mul_zero]

/-- Upper-endpoint step recurrence for `seqHarmonicSum`:
$Z_{n+1}(f :: \mathrm{fs}) = Z_n(f :: \mathrm{fs}) + f(n + 1) Z_n(\mathrm{fs})$. -/
@[grind =]
theorem seqHarmonicSum_succ (n : ℕ) (f : ℕ → R) (fs : List (ℕ → R)) :
    seqHarmonicSum (n + 1) (f :: fs) =
      seqHarmonicSum n (f :: fs) + f (n + 1) * seqHarmonicSum n fs := by
  rw [seqHarmonicSum_cons, Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.add_sub_cancel,
    seqHarmonicSum_cons]

/-- Upper-endpoint step recurrence for `seqHarmonicStarSum`:
$Z_{n+1}^\star(f :: \mathrm{fs}) = Z_n^\star(f :: \mathrm{fs}) +
  f(n + 1) Z_{n+1}^\star(\mathrm{fs})$. -/
@[grind =]
theorem seqHarmonicStarSum_succ (n : ℕ) (f : ℕ → R) (fs : List (ℕ → R)) :
    seqHarmonicStarSum (n + 1) (f :: fs) =
      seqHarmonicStarSum n (f :: fs) + f (n + 1) * seqHarmonicStarSum (n + 1) fs := by
  rw [seqHarmonicStarSum_cons, Finset.sum_Icc_succ_top (Nat.succ_pos n), seqHarmonicStarSum_cons]

/-- Depth-$1$ evaluation $Z_n([f]) = \sum_{m=1}^n f(m)$. -/
@[grind =]
theorem seqHarmonicSum_singleton (n : ℕ) (f : ℕ → R) :
    seqHarmonicSum n [f] = ∑ m ∈ Finset.Icc 1 n, f m := by simp

/-- Depth-$1$ evaluation $Z_n^\star([f]) = \sum_{m=1}^n f(m)$. -/
@[grind =]
theorem seqHarmonicStarSum_singleton (n : ℕ) (f : ℕ → R) :
    seqHarmonicStarSum n [f] = ∑ m ∈ Finset.Icc 1 n, f m := by simp

/-- Pointwise congruence for `seqHarmonicSum` on $\{1, \dots, n\}$. -/
theorem seqHarmonicSum_congr {n : ℕ} {fs gs : List (ℕ → R)} (hlen : fs.length = gs.length)
    (hfg : ∀ (i : Fin fs.length) (m : ℕ), 1 ≤ m → m ≤ n → fs[i] m = gs[i.cast hlen] m) :
    seqHarmonicSum n fs = seqHarmonicSum n gs := by
  induction fs generalizing gs n with
  | nil => cases gs with | nil => rfl | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases gs with
    | nil => simp at hlen
    | cons g gs =>
      have hlen' : fs.length = gs.length := Nat.succ.inj hlen
      rw [seqHarmonicSum_cons, seqHarmonicSum_cons]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      have h0 : f m = g m := hfg ⟨0, Nat.succ_pos _⟩ m hm1 hmn
      rw [h0, ih hlen' (fun i k hk1 hkm ↦ hfg i.succ k hk1 (by omega))]

/-- Pointwise congruence for `seqHarmonicStarSum` on $\{1, \dots, n\}$. -/
theorem seqHarmonicStarSum_congr {n : ℕ} {fs gs : List (ℕ → R)} (hlen : fs.length = gs.length)
    (hfg : ∀ (i : Fin fs.length) (m : ℕ), 1 ≤ m → m ≤ n → fs[i] m = gs[i.cast hlen] m) :
    seqHarmonicStarSum n fs = seqHarmonicStarSum n gs := by
  induction fs generalizing gs n with
  | nil => cases gs with | nil => rfl | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases gs with
    | nil => simp at hlen
    | cons g gs =>
      have hlen' : fs.length = gs.length := Nat.succ.inj hlen
      rw [seqHarmonicStarSum_cons, seqHarmonicStarSum_cons]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      have h0 : f m = g m := hfg ⟨0, Nat.succ_pos _⟩ m hm1 hmn
      rw [h0, ih hlen' (fun i k hk1 hkm ↦ hfg i.succ k hk1 (by omega))]

/-- Semiring homomorphisms commute with `seqHarmonicSum`. -/
theorem seqHarmonicSum_map_ringHom {S : Type*} [Semiring S] (φ : R →+* S) (n : ℕ)
    (fs : List (ℕ → R)) :
    φ (seqHarmonicSum n fs) = seqHarmonicSum n (fs.map fun f m ↦ φ (f m)) := by
  induction fs generalizing n with
  | nil => simp
  | cons _ _ ih => simp only [seqHarmonicSum_cons, List.map_cons, map_sum, map_mul, ih]

/-- Semiring homomorphisms commute with `seqHarmonicStarSum`. -/
theorem seqHarmonicStarSum_map_ringHom {S : Type*} [Semiring S] (φ : R →+* S) (n : ℕ)
    (fs : List (ℕ → R)) :
    φ (seqHarmonicStarSum n fs) = seqHarmonicStarSum n (fs.map fun f m ↦ φ (f m)) := by
  induction fs generalizing n with
  | nil => simp
  | cons _ _ ih => simp only [seqHarmonicStarSum_cons, List.map_cons, map_sum, map_mul, ih]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

private lemma strictAnti_fin_cons_aux {α : Type*} [Preorder α] {r : ℕ} {head : α}
    {tail : Fin r → α} (hhead : ∀ i : Fin r, tail i < head) (htail : StrictAnti tail) :
    StrictAnti (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact (lt_irrefl _ hi).elim
  · simpa using hhead i₂'
  · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
  · simpa using htail (Fin.succ_lt_succ_iff.mp hi)

private lemma antitone_fin_cons_aux {α : Type*} [Preorder α] {r : ℕ} {head : α}
    {tail : Fin r → α} (hhead : ∀ i : Fin r, tail i ≤ head) (htail : Antitone tail) :
    Antitone (Fin.cons head tail) := fun i₁ i₂ ↦ by
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · simpa using hhead i₂'
  · exact absurd hi (not_le_of_gt (Fin.succ_pos i₁'))
  · simpa using htail (Fin.succ_le_succ_iff.mp hi)

private def strictAntiFinSuccSplit (n r : ℕ) :
    {k : Fin (r + 1) → Fin (n + 1) // StrictAnti k} ≃
      {k : Fin (r + 1) → Fin n // StrictAnti k} ⊕ {k : Fin r → Fin n // StrictAnti k} where
  toFun k := if h : (k.val 0 : ℕ) < n then
      Sum.inl ⟨fun i ↦ ⟨(k.val i : ℕ), lt_of_le_of_lt (k.property.antitone (Fin.zero_le i)) h⟩,
        fun _ _ hij ↦ k.property hij⟩
    else Sum.inr ⟨fun i ↦ ⟨(k.val i.succ : ℕ), by
        have := (k.val 0).isLt; have := k.property (Fin.succ_pos i); omega⟩,
      fun _ _ hij ↦ k.property (Fin.succ_lt_succ_iff.mpr hij)⟩
  invFun
    | Sum.inl k => ⟨fun i ↦ ⟨(k.val i : ℕ), Nat.lt_succ_of_lt (k.val i).isLt⟩,
      fun _ _ hij ↦ k.property hij⟩
    | Sum.inr k =>
      ⟨Fin.cons ⟨n, Nat.lt_succ_self n⟩ (fun i ↦ ⟨(k.val i : ℕ), Nat.lt_succ_of_lt (k.val i).isLt⟩),
        strictAnti_fin_cons_aux (fun i ↦ (k.val i).isLt) (fun _ _ hij ↦ k.property hij)⟩
  left_inv k := by
    dsimp only; split_ifs with h; · rfl
    · have h0 : (k.val 0 : ℕ) = n := by have := (k.val 0).isLt; omega
      exact Subtype.ext (funext fun i ↦ Fin.cases (Fin.ext h0.symm) (fun _ ↦ rfl) i)
  right_inv | Sum.inl k => by simp only [(k.val 0).isLt, ↓reduceDIte] | Sum.inr _ => by simp

private def antitoneFinSuccSplit (n r : ℕ) :
    {k : Fin (r + 1) → Fin (n + 1) // Antitone k} ≃
      {k : Fin (r + 1) → Fin n // Antitone k} ⊕ {k : Fin r → Fin (n + 1) // Antitone k} where
  toFun k := if h : (k.val 0 : ℕ) < n then
      Sum.inl ⟨fun i ↦ ⟨(k.val i : ℕ), lt_of_le_of_lt (k.property (Fin.zero_le i)) h⟩,
        fun _ _ hij ↦ k.property hij⟩
    else Sum.inr ⟨fun i ↦ k.val i.succ, fun _ _ hij ↦ k.property (Fin.succ_le_succ_iff.mpr hij)⟩
  invFun
    | Sum.inl k => ⟨fun i ↦ ⟨(k.val i : ℕ), Nat.lt_succ_of_lt (k.val i).isLt⟩,
      fun _ _ hij ↦ k.property hij⟩
    | Sum.inr k =>
      ⟨Fin.cons ⟨n, Nat.lt_succ_self n⟩ k.val,
        antitone_fin_cons_aux (fun i ↦ Nat.le_of_lt_succ (k.val i).isLt) k.property⟩
  left_inv k := by
    dsimp only; split_ifs with h; · rfl
    · have h0 : (k.val 0 : ℕ) = n := by have := (k.val 0).isLt; omega
      exact Subtype.ext (funext fun i ↦ Fin.cases (Fin.ext h0.symm) (fun _ ↦ rfl) i)
  right_inv | Sum.inl k => by simp only [(k.val 0).isLt, ↓reduceDIte] | Sum.inr _ => by simp

/-- Equivalence of `seqHarmonicSum` over a commutative semiring $R$ with the sum over strictly
antitone tuples `k : Fin fs.length → Fin n` via $m_i = k(i) + 1$. -/
theorem seqHarmonicSum_eq_sum_strictAnti (n : ℕ) (fs : List (ℕ → R)) :
    seqHarmonicSum n fs =
      ∑ k : {k : Fin fs.length → Fin n // StrictAnti k},
        ∏ i : Fin fs.length, fs[i] ((k.val i : ℕ) + 1) := by
  induction n generalizing fs with
  | zero =>
    cases fs with
    | nil =>
      rw [seqHarmonicSum_nil]; dsimp only [List.length_nil]
      let e : {k : Fin 0 → Fin 0 // StrictAnti k} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩,
          fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ ↦ rfl⟩
      rw [← e.symm.sum_comp]; simp
    | cons f fs =>
      rw [seqHarmonicSum_zero_of_ne_nil (List.cons_ne_nil f fs)]
      have : IsEmpty {k : Fin (f :: fs).length → Fin 0 // StrictAnti k} :=
        ⟨fun k ↦ Fin.elim0 (k.val ⟨0, Nat.succ_pos _⟩)⟩
      simp
  | succ n ih =>
    cases fs with
    | nil =>
      rw [seqHarmonicSum_nil]; dsimp only [List.length_nil]
      let e : {k : Fin 0 → Fin (n + 1) // StrictAnti k} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩,
          fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ ↦ rfl⟩
      rw [← e.symm.sum_comp]; simp
    | cons f fs =>
      rw [seqHarmonicSum_succ, ih (f :: fs), ih fs]; dsimp only [List.length_cons]
      rw [← (strictAntiFinSuccSplit n fs.length).symm.sum_comp, Fintype.sum_sum_type]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.prod_univ_succ]; rfl

/-- Equivalence of `seqHarmonicStarSum` over a commutative semiring $R$ with the sum over antitone
tuples `k : Fin fs.length → Fin n` via $m_i = k(i) + 1$. -/
theorem seqHarmonicStarSum_eq_sum_antitone (n : ℕ) (fs : List (ℕ → R)) :
    seqHarmonicStarSum n fs =
      ∑ k : {k : Fin fs.length → Fin n // Antitone k},
        ∏ i : Fin fs.length, fs[i] ((k.val i : ℕ) + 1) := by
  induction fs generalizing n with
  | nil =>
    rw [seqHarmonicStarSum_nil]; dsimp only [List.length_nil]
    let e : {k : Fin 0 → Fin n // Antitone k} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩,
        fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0), fun _ ↦ rfl⟩
    rw [← e.symm.sum_comp]; simp
  | cons f fs ih =>
    induction n with
    | zero =>
      rw [seqHarmonicStarSum_zero_of_ne_nil (List.cons_ne_nil f fs)]
      have : IsEmpty {k : Fin (f :: fs).length → Fin 0 // Antitone k} :=
        ⟨fun k ↦ Fin.elim0 (k.val ⟨0, Nat.succ_pos _⟩)⟩
      simp
    | succ n ihn =>
      rw [seqHarmonicStarSum_succ, ihn, ih (n + 1)]; dsimp only [List.length_cons]
      rw [← (antitoneFinSuccSplit n fs.length).symm.sum_comp, Fintype.sum_sum_type]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.prod_univ_succ]; rfl

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

private lemma antipode_step_split (n : ℕ) (f g : ℕ → R) (gs : List (ℕ → R)) :
    (∑ j ∈ Finset.range ((f :: (gs ++ [g])).length + 1),
      (-1 : R) ^ j * seqHarmonicSum (n + 1) ((f :: (gs ++ [g])).take j) *
        seqHarmonicStarSum (n + 1) ((f :: (gs ++ [g])).drop j).reverse) =
    (∑ j ∈ Finset.range ((f :: (gs ++ [g])).length + 1),
      (-1 : R) ^ j * seqHarmonicSum n ((f :: (gs ++ [g])).take j) *
        seqHarmonicStarSum n ((f :: (gs ++ [g])).drop j).reverse) -
    f (n + 1) * (∑ k ∈ Finset.range ((gs ++ [g]).length + 1),
      (-1 : R) ^ k * seqHarmonicSum n ((gs ++ [g]).take k) *
        seqHarmonicStarSum n ((gs ++ [g]).drop k).reverse) +
    g (n + 1) * (∑ j ∈ Finset.range ((f :: gs).length + 1),
      (-1 : R) ^ j * seqHarmonicSum (n + 1) ((f :: gs).take j) *
        seqHarmonicStarSum (n + 1) ((f :: gs).drop j).reverse) := by
  have hlen3 : (f :: (gs ++ [g])).length = gs.length + 2 := by simp
  have hgg : (gs ++ [g]).length = gs.length + 1 := by simp
  have hfg : (f :: gs).length = gs.length + 1 := by simp
  rw [hlen3, hgg, hfg,
    Finset.sum_range_succ (n := gs.length + 2), Finset.sum_range_succ' (n := gs.length + 1),
    Finset.sum_range_succ (n := gs.length + 2), Finset.sum_range_succ' (n := gs.length + 1),
    Finset.sum_range_succ (f := fun k ↦ (-1 : R) ^ k * seqHarmonicSum n ((gs ++ [g]).take k) *
      seqHarmonicStarSum n ((gs ++ [g]).drop k).reverse),
    Finset.sum_range_succ' (f := fun j ↦
      (-1 : R) ^ j * seqHarmonicSum (n + 1) ((f :: gs).take j) *
        seqHarmonicStarSum (n + 1) ((f :: gs).drop j).reverse)]
  have hdrop0 : ((f :: (gs ++ [g])).drop 0).reverse = g :: (gs.reverse ++ [f]) := by
    simp [List.reverse_append]
  have hdrop0_fg : ((f :: gs).drop 0).reverse = gs.reverse ++ [f] := by simp
  have htake_top : (f :: (gs ++ [g])).take (gs.length + 2) = f :: (gs ++ [g]) := by
    rw [← hlen3, List.take_length]
  have hdrop_top : ((f :: (gs ++ [g])).drop (gs.length + 2)).reverse = [] := by
    rw [← hlen3, List.drop_length, List.reverse_nil]
  have htake_gg : (gs ++ [g]).take (gs.length + 1) = gs ++ [g] := by rw [← hgg, List.take_length]
  have hdrop_gg : ((gs ++ [g]).drop (gs.length + 1)).reverse = [] := by
    rw [← hgg, List.drop_length, List.reverse_nil]
  simp only [pow_zero, one_mul, List.take_zero, seqHarmonicSum_nil, hdrop0,
    seqHarmonicStarSum_succ, htake_top, hdrop_top, seqHarmonicStarSum_nil, mul_one,
    seqHarmonicSum_succ, htake_gg, hdrop_gg, hdrop0_fg]
  have hsum_step :
      (∑ k ∈ Finset.range (gs.length + 1),
        (-1 : R) ^ (k + 1) * seqHarmonicSum (n + 1) ((f :: (gs ++ [g])).take (k + 1)) *
          seqHarmonicStarSum (n + 1) ((f :: (gs ++ [g])).drop (k + 1)).reverse) =
      (∑ k ∈ Finset.range (gs.length + 1),
        (-1 : R) ^ (k + 1) * seqHarmonicSum n ((f :: (gs ++ [g])).take (k + 1)) *
          seqHarmonicStarSum n ((f :: (gs ++ [g])).drop (k + 1)).reverse) -
      f (n + 1) * (∑ k ∈ Finset.range (gs.length + 1),
        (-1 : R) ^ k * seqHarmonicSum n ((gs ++ [g]).take k) *
          seqHarmonicStarSum n ((gs ++ [g]).drop k).reverse) +
      g (n + 1) * (∑ k ∈ Finset.range (gs.length + 1),
        (-1 : R) ^ (k + 1) * seqHarmonicSum (n + 1) ((f :: gs).take (k + 1)) *
          seqHarmonicStarSum (n + 1) ((f :: gs).drop (k + 1)).reverse) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ gs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ht1 : (f :: (gs ++ [g])).take (k + 1) = f :: gs.take k := by
      rw [List.take_succ_cons, List.take_append_of_le_length hkle]
    have hd1 : ((f :: (gs ++ [g])).drop (k + 1)).reverse = g :: (gs.drop k).reverse := by
      rw [List.drop_succ_cons, List.drop_append_of_le_length hkle, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    have ht2 : (gs ++ [g]).take k = gs.take k := List.take_append_of_le_length hkle
    have hd2 : ((gs ++ [g]).drop k).reverse = g :: (gs.drop k).reverse := by
      rw [List.drop_append_of_le_length hkle, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have ht3 : (f :: gs).take (k + 1) = f :: gs.take k := List.take_succ_cons
    have hd3 : ((f :: gs).drop (k + 1)).reverse = (gs.drop k).reverse := by simp
    rw [ht1, hd1, ht2, hd2, ht3, hd3, seqHarmonicSum_succ, seqHarmonicStarSum_succ,
      pow_succ (-1 : R) k]; ring
  rw [hsum_step, show gs.length + 2 = (gs.length + 1) + 1 by omega,
    pow_succ (-1 : R) (gs.length + 1)]; ring

/-- **Sakugawa--Seki Antipode Identity** over any commutative ring $R$: for every $n \in \mathbb{N}$
and every nonempty sequence list $\mathrm{fs} \ne []$,
$\sum_{j=0}^{|\mathrm{fs}|} (-1)^j Z_n(\mathrm{fs}_{<j})
  Z_n^\star((\mathrm{fs}_{\ge j})^{\mathrm{rev}}) = 0$. -/
theorem sum_alternating_seqHarmonicSum_mul_seqHarmonicStarSum (n : ℕ) {fs : List (ℕ → R)}
    (hfs : fs ≠ []) :
    ∑ j ∈ Finset.range (fs.length + 1),
      (-1 : R) ^ j * seqHarmonicSum n (fs.take j) *
        seqHarmonicStarSum n (fs.drop j).reverse = 0 := by
  have hmain : ∀ L : ℕ, ∀ (fs : List (ℕ → R)), fs.length = L → fs ≠ [] → ∀ n : ℕ,
      ∑ j ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ j * seqHarmonicSum n (fs.take j) *
          seqHarmonicStarSum n (fs.drop j).reverse = 0 := by
    intro L; induction L with
    | zero => intro fs hL hne; exact absurd (List.eq_nil_of_length_eq_zero hL) hne
    | succ L ihL =>
      intro fs hL hne n; induction n with
      | zero =>
        have hrev : fs.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
        rw [hL, Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid :
            ∑ k ∈ Finset.range L, (-1 : R) ^ (k + 1) * seqHarmonicSum 0 (fs.take (k + 1)) *
              seqHarmonicStarSum 0 (fs.drop (k + 1)).reverse = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have htake : fs.take (k + 1) ≠ [] := by cases fs <;> simp_all
            rw [seqHarmonicSum_zero_of_ne_nil htake, mul_zero, zero_mul]
        rw [hmid, zero_add]
        simp only [pow_zero, one_mul, List.take_zero, seqHarmonicSum_nil, List.drop_zero,
          seqHarmonicStarSum_zero_of_ne_nil hrev, ← hL, List.take_length,
          seqHarmonicSum_zero_of_ne_nil hne, mul_zero, zero_mul, add_zero]
      | succ n ihn =>
        cases fs with
        | nil => contradiction
        | cons f fs' =>
          cases hrev : fs'.reverse with
          | nil =>
            have hfs' := List.reverse_eq_nil_iff.mp hrev; subst hfs'
            simp only [List.length_singleton, Finset.sum_range_succ, Finset.range_zero,
              Finset.sum_empty, zero_add, pow_zero, one_mul, List.take_zero, seqHarmonicSum_nil,
              List.drop_zero, List.reverse_singleton, seqHarmonicStarSum_singleton, pow_one,
              List.take_succ_cons, List.drop_succ_cons, List.reverse_nil, seqHarmonicStarSum_nil,
              mul_one, seqHarmonicSum_singleton]; ring
          | cons g gs_rev =>
            let gs : List (ℕ → R) := gs_rev.reverse
            have hfs'_eq : fs' = gs ++ [g] := by simpa [gs] using congrArg List.reverse hrev
            subst hfs'_eq
            have hgs_len : gs.length + 1 = L := by
              simp only [List.length_cons, List.length_append, List.length_nil] at hL
              omega
            rw [antipode_step_split, ihn, ihL (gs ++ [g]) (by simp [hgs_len]) (by simp) n,
              ihL (f :: gs) (by simp [hgs_len]) (by simp) (n + 1)]; ring
  exact hmain fs.length fs rfl hfs n

/-- **Dual Sakugawa--Seki Antipode Identity**: for any commutative ring $R$, $n \in \mathbb{N}$,
and nonempty sequence list $\mathrm{fs}$,
$\sum_{j=0}^{|\mathrm{fs}|} (-1)^j Z_n^\star(\mathrm{fs}_{<j})
  Z_n((\mathrm{fs}_{\ge j})^{\mathrm{rev}}) = 0$. -/
theorem sum_alternating_seqHarmonicStarSum_mul_seqHarmonicSum (n : ℕ) {fs : List (ℕ → R)}
    (hfs : fs ≠ []) :
    ∑ j ∈ Finset.range (fs.length + 1),
      (-1 : R) ^ j * seqHarmonicStarSum n (fs.take j) *
        seqHarmonicSum n (fs.drop j).reverse = 0 := by
  have hantipode_rev := sum_alternating_seqHarmonicSum_mul_seqHarmonicStarSum n
    (List.reverse_ne_nil_iff.mpr hfs)
  have hrefl := (Finset.sum_range_reflect
    (fun i ↦ (-1 : R) ^ i * seqHarmonicSum n (fs.reverse.take i) *
      seqHarmonicStarSum n (fs.reverse.drop i).reverse)
    (fs.length + 1)).symm
  simp only [List.length_reverse] at hantipode_rev
  rw [hantipode_rev] at hrefl
  have hterm_rev : ∀ j ∈ Finset.range (fs.length + 1),
      (-1 : R) ^ (fs.length + 1 - 1 - j) *
          seqHarmonicSum n (fs.reverse.take (fs.length + 1 - 1 - j)) *
        seqHarmonicStarSum n (fs.reverse.drop (fs.length + 1 - 1 - j)).reverse =
      (-1 : R) ^ fs.length *
        ((-1 : R) ^ j * seqHarmonicStarSum n (fs.take j) *
          seqHarmonicSum n (fs.drop j).reverse) := fun j hj ↦ by
    have hjle : j ≤ fs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, List.take_reverse, List.drop_reverse, List.reverse_reverse,
      Nat.sub_sub_self hjle]
    have hsq : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hpow : (-1 : R) ^ (fs.length - j) = (-1 : R) ^ fs.length * (-1 : R) ^ j := by
      calc (-1 : R) ^ (fs.length - j)
          = (-1 : R) ^ (fs.length - j) * ((-1 : R) ^ j * (-1 : R) ^ j) := by rw [hsq, mul_one]
        _ = (-1 : R) ^ (fs.length - j + j) * (-1 : R) ^ j := by rw [pow_add]; ring
        _ = (-1 : R) ^ fs.length * (-1 : R) ^ j := by rw [Nat.sub_add_cancel hjle]
    rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm_rev, ← Finset.mul_sum] at hrefl
  have hsq : (-1 : R) ^ fs.length * (-1 : R) ^ fs.length = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hunit := congrArg ((-1 : R) ^ fs.length * ·) hrefl.symm
  rwa [mul_zero, ← mul_assoc, hsq, one_mul] at hunit

private lemma sum_Icc_shift_sub (n l : ℕ) (g : ℕ → R) :
    ∑ m ∈ Finset.Icc 1 n, g (m + l) =
      ∑ m ∈ Finset.Icc 1 (n + l), g m - ∑ m ∈ Finset.Icc 1 l, g m := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ihn, show n + 1 + l = (n + l) + 1 by omega,
      Finset.sum_Icc_succ_top (Nat.succ_pos (n + l))]; ring

/-- **Shift Identity for `seqHarmonicSum`**: for any commutative ring $R$, $n, l \in \mathbb{N}$,
and sequence list $\mathrm{fs}$,
$Z_n(\mathrm{fs}(\cdot + l)) = (-1)^{|\mathrm{fs}|} \sum_{j=0}^{|\mathrm{fs}|} (-1)^j
  Z_{n+l}(\mathrm{fs}_{<j}) Z_l^\star((\mathrm{fs}_{\ge j})^{\mathrm{rev}})$. -/
theorem seqHarmonicSum_shift (n l : ℕ) (fs : List (ℕ → R)) :
    seqHarmonicSum n (fs.map fun f m ↦ f (m + l)) =
      (-1 : R) ^ fs.length * ∑ j ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ j * seqHarmonicSum (n + l) (fs.take j) *
          seqHarmonicStarSum l (fs.drop j).reverse := by
  induction fs generalizing n with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, seqHarmonicSum_cons]
    have hterm : ∀ m ∈ Finset.Icc 1 n,
        f (m + l) * seqHarmonicSum (m - 1) (fs.map fun g k ↦ g (k + l)) =
          (-1 : R) ^ fs.length * ∑ j ∈ Finset.range (fs.length + 1),
            (-1 : R) ^ j * (f (m + l) * seqHarmonicSum (m + l - 1) (fs.take j)) *
              seqHarmonicStarSum l (fs.drop j).reverse := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [ih (m - 1), show m - 1 + l = m + l - 1 by omega, ← mul_assoc,
        mul_comm (f (m + l)) ((-1 : R) ^ fs.length), mul_assoc, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hsum_inner : ∀ j ∈ Finset.range (fs.length + 1),
        (∑ m ∈ Finset.Icc 1 n,
            (-1 : R) ^ j * (f (m + l) * seqHarmonicSum (m + l - 1) (fs.take j)) *
              seqHarmonicStarSum l (fs.drop j).reverse) =
          (-1 : R) ^ j * (seqHarmonicSum (n + l) (f :: fs.take j) -
            seqHarmonicSum l (f :: fs.take j)) * seqHarmonicStarSum l (fs.drop j).reverse := by
      intro j _
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        sum_Icc_shift_sub n l (fun k ↦ f k * seqHarmonicSum (k - 1) (fs.take j)),
        ← seqHarmonicSum_cons, ← seqHarmonicSum_cons]
    rw [Finset.sum_congr rfl hsum_inner]
    have hantipode := sum_alternating_seqHarmonicSum_mul_seqHarmonicStarSum l
      (List.cons_ne_nil f fs)
    simp only [List.length_cons] at hantipode ⊢
    rw [Finset.sum_range_succ'] at hantipode; conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, List.take_zero, seqHarmonicSum_nil, List.drop_zero,
      List.take_succ_cons, List.drop_succ_cons] at hantipode ⊢
    have hsub : (∑ k ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ k * (seqHarmonicSum (n + l) (f :: fs.take k) -
          seqHarmonicSum l (f :: fs.take k)) * seqHarmonicStarSum l (fs.drop k).reverse) =
        (∑ k ∈ Finset.range (fs.length + 1), (-1 : R) ^ k *
          seqHarmonicSum (n + l) (f :: fs.take k) * seqHarmonicStarSum l (fs.drop k).reverse) -
        (∑ k ∈ Finset.range (fs.length + 1), (-1 : R) ^ k *
          seqHarmonicSum l (f :: fs.take k) * seqHarmonicStarSum l (fs.drop k).reverse) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hneg (m : ℕ) : (∑ k ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ (k + 1) * seqHarmonicSum m (f :: fs.take k) *
          seqHarmonicStarSum l (fs.drop k).reverse) =
        -(∑ k ∈ Finset.range (fs.length + 1), (-1 : R) ^ k * seqHarmonicSum m (f :: fs.take k) *
          seqHarmonicStarSum l (fs.drop k).reverse) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    rw [hneg l] at hantipode; rw [hsub, hneg (n + l), pow_succ (-1 : R) fs.length]
    linear_combination (-1 : R) ^ fs.length * hantipode

/-- **Shift Identity for `seqHarmonicStarSum`**: for any commutative ring $R$,
$n, l \in \mathbb{N}$, and sequence list $\mathrm{fs}$,
$Z_n^\star(\mathrm{fs}(\cdot + l)) = (-1)^{|\mathrm{fs}|} \sum_{j=0}^{|\mathrm{fs}|} (-1)^j
  Z_{n+l}^\star(\mathrm{fs}_{<j}) Z_l((\mathrm{fs}_{\ge j})^{\mathrm{rev}})$. -/
theorem seqHarmonicStarSum_shift (n l : ℕ) (fs : List (ℕ → R)) :
    seqHarmonicStarSum n (fs.map fun f m ↦ f (m + l)) =
      (-1 : R) ^ fs.length * ∑ j ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ j * seqHarmonicStarSum (n + l) (fs.take j) *
          seqHarmonicSum l (fs.drop j).reverse := by
  induction fs generalizing n with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, seqHarmonicStarSum_cons]
    have hterm : ∀ m ∈ Finset.Icc 1 n,
        f (m + l) * seqHarmonicStarSum m (fs.map fun g k ↦ g (k + l)) =
          (-1 : R) ^ fs.length * ∑ j ∈ Finset.range (fs.length + 1),
            (-1 : R) ^ j * (f (m + l) * seqHarmonicStarSum (m + l) (fs.take j)) *
              seqHarmonicSum l (fs.drop j).reverse := fun m _ ↦ by
      rw [ih m, ← mul_assoc, mul_comm (f (m + l)) ((-1 : R) ^ fs.length), mul_assoc,
        Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hsum_inner : ∀ j ∈ Finset.range (fs.length + 1),
        (∑ m ∈ Finset.Icc 1 n,
            (-1 : R) ^ j * (f (m + l) * seqHarmonicStarSum (m + l) (fs.take j)) *
              seqHarmonicSum l (fs.drop j).reverse) =
          (-1 : R) ^ j * (seqHarmonicStarSum (n + l) (f :: fs.take j) -
            seqHarmonicStarSum l (f :: fs.take j)) * seqHarmonicSum l (fs.drop j).reverse := by
      intro j _
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        sum_Icc_shift_sub n l (fun k ↦ f k * seqHarmonicStarSum k (fs.take j)),
        ← seqHarmonicStarSum_cons, ← seqHarmonicStarSum_cons]
    rw [Finset.sum_congr rfl hsum_inner]
    have hantipode := sum_alternating_seqHarmonicStarSum_mul_seqHarmonicSum l
      (List.cons_ne_nil f fs)
    simp only [List.length_cons] at hantipode ⊢
    rw [Finset.sum_range_succ'] at hantipode; conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, List.take_zero, seqHarmonicStarSum_nil, List.drop_zero,
      List.take_succ_cons, List.drop_succ_cons] at hantipode ⊢
    have hsub : (∑ k ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ k * (seqHarmonicStarSum (n + l) (f :: fs.take k) -
          seqHarmonicStarSum l (f :: fs.take k)) * seqHarmonicSum l (fs.drop k).reverse) =
        (∑ k ∈ Finset.range (fs.length + 1), (-1 : R) ^ k *
          seqHarmonicStarSum (n + l) (f :: fs.take k) * seqHarmonicSum l (fs.drop k).reverse) -
        (∑ k ∈ Finset.range (fs.length + 1), (-1 : R) ^ k *
          seqHarmonicStarSum l (f :: fs.take k) * seqHarmonicSum l (fs.drop k).reverse) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hneg (m : ℕ) : (∑ k ∈ Finset.range (fs.length + 1),
        (-1 : R) ^ (k + 1) * seqHarmonicStarSum m (f :: fs.take k) *
          seqHarmonicSum l (fs.drop k).reverse) =
        -(∑ k ∈ Finset.range (fs.length + 1),
          (-1 : R) ^ k * seqHarmonicStarSum m (f :: fs.take k) *
            seqHarmonicSum l (fs.drop k).reverse) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    rw [hneg l] at hantipode; rw [hsub, hneg (n + l), pow_succ (-1 : R) fs.length]
    linear_combination (-1 : R) ^ fs.length * hantipode

end CommRing

section Witnesses

/-- Concrete depth-$2$ witness over $\mathbb{Z}$: for $f_1(m) = m$ and $f_2(m) = m^2$,
$Z_3(f_1, f_2) = 2 \cdot 1^2 + 3 \cdot 1^2 + 3 \cdot 2^2 = 17$. -/
theorem seqHarmonicSum_three_id_sq :
    seqHarmonicSum 3 [fun m : ℕ ↦ (m : ℤ), fun m : ℕ ↦ (m : ℤ) ^ 2] = 17 := by
  rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl]
  simp only [seqHarmonicSum_succ, seqHarmonicSum_zero_of_ne_nil (List.cons_ne_nil _ _),
    seqHarmonicSum_nil]
  rfl

/-- Concrete depth-$2$ star witness over $\mathbb{Z}$: for $f_1(m) = m$ and $f_2(m) = m^2$,
$Z_3^\star(f_1, f_2) = 17 + 1 \cdot 1^2 + 2 \cdot 2^2 + 3 \cdot 3^2 = 53$. -/
theorem seqHarmonicStarSum_three_id_sq :
    seqHarmonicStarSum 3 [fun m : ℕ ↦ (m : ℤ), fun m : ℕ ↦ (m : ℤ) ^ 2] = 53 := by
  rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl]
  simp only [seqHarmonicStarSum_succ, seqHarmonicStarSum_zero_of_ne_nil (List.cons_ne_nil _ _),
    seqHarmonicStarSum_nil]
  rfl

end Witnesses

end MultipleZeta
