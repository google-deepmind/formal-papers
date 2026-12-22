module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Signed Positive Indices and Finite Multiple Harmonic Sums

This module develops signed positive integer indices in
$\mathbb{D} = \mathbb{N}_+ \sqcup \overline{\mathbb{N}_+}$, finite alternating multiple harmonic and
harmonic star sums, unsigned finite and interval harmonic star sums, shifted infinite unsigned
multiple zeta star series, boundary evaluations, nonnegativity, depth-$1$ reductions, and step
recurrences in the upper summation endpoint.

## Main declarations

- `MultipleZeta.SignedIndex`: signed positive integers
  $\mathbb{D} = \mathbb{N}_+ \sqcup \overline{\mathbb{N}_+}$ with `MultipleZeta.SignedIndex.abs`,
  `MultipleZeta.SignedIndex.sgn`, `MultipleZeta.SignedIndex.weight`,
  `MultipleZeta.SignedIndex.ofPos`, `MultipleZeta.SignedIndex.ofNeg`, and
  `MultipleZeta.SignedIndex.ofPosList`
- `MultipleZeta.multipleHarmonic`, `MultipleZeta.multipleHarmonicStar`: finite alternating multiple
  harmonic and multiple harmonic star sums
- `MultipleZeta.unsignedHarmonicStar`, `MultipleZeta.unsignedHarmonicStarIcc`,
  `MultipleZeta.unsignedZetaStarFrom`: unsigned finite, interval, and shifted infinite harmonic star
  sums
- `MultipleZeta.multipleHarmonic_singleton`, `MultipleZeta.multipleHarmonicStar_singleton`:
  depth-$1$ reductions of finite alternating harmonic sums
- `MultipleZeta.unsignedHarmonicStarIcc_cons`, `MultipleZeta.unsignedHarmonicStar_cons`,
  `MultipleZeta.unsignedHarmonicStarIcc_replicate_two`,
  `MultipleZeta.unsignedHarmonicStar_replicate_two`,
  `MultipleZeta.unsignedHarmonicStar_replicate_two_append_cons`: upper-endpoint step recurrences for
  interval and finite unsigned harmonic star sums
-/

@[expose] public section

namespace MultipleZeta

section SignedIndices

/-- A signed positive integer in $\mathbb{D} = \mathbb{N}_+ \sqcup \overline{\mathbb{N}_+}$,
representing either an unsigned positive weight $s \ge 1$ or a barred (alternating) positive
weight $\overline{s}$ with $s \ge 1$. -/
inductive SignedIndex : Type
  /-- Positive (non-alternating) index $s \in \mathbb{N}_+$. -/
  | pos (s : ℕ+) : SignedIndex
  /-- Negative (alternating, barred) index $\overline{s}$ with $s \in \mathbb{N}_+$. -/
  | neg (s : ℕ+) : SignedIndex

namespace SignedIndex

/-- Decidable equality on `MultipleZeta.SignedIndex`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq SignedIndex
  | .pos a, .pos b =>
      if h : a = b then isTrue (congrArg pos h)
      else isFalse (fun h' ↦ h (pos.inj h'))
  | .pos _, .neg _ => isFalse nofun
  | .neg _, .pos _ => isFalse nofun
  | .neg a, .neg b =>
      if h : a = b then isTrue (congrArg neg h)
      else isFalse (fun h' ↦ h (neg.inj h'))

attribute [instance] instDecidableEq

/-- Default element of `MultipleZeta.SignedIndex`, given by the positive index $1$. -/
instance instInhabited : Inhabited SignedIndex := ⟨.pos 1⟩

/-- `MultipleZeta.SignedIndex` has distinct positive and negative elements. -/
instance instNontrivial : Nontrivial SignedIndex := ⟨⟨.pos 1, .neg 1, nofun⟩⟩

/-- The underlying positive integer weight $|x| \in \mathbb{N}$ of a signed index $x$. -/
def abs : SignedIndex → ℕ
  | .pos s => s.val
  | .neg s => s.val

/-- The underlying integer weight of `MultipleZeta.SignedIndex.pos` at $s$ equals $s$. -/
@[simp, grind =] theorem pos_abs (s : ℕ+) : (pos s).abs = (s : ℕ) := rfl

/-- The underlying integer weight of `MultipleZeta.SignedIndex.neg` at $s$ equals $s$. -/
@[simp, grind =] theorem neg_abs (s : ℕ+) : (neg s).abs = (s : ℕ) := rfl

/-- Every signed index has strictly positive integer weight $|x| > 0$. -/
theorem abs_pos (x : SignedIndex) : 0 < x.abs := by
  cases x with
  | pos s => exact s.property
  | neg s => exact s.property

/-- Every signed index has integer weight at least $1$. -/
theorem one_le_abs (x : SignedIndex) : 1 ≤ x.abs := x.abs_pos

/-- No signed index has zero weight. -/
theorem abs_ne_zero (x : SignedIndex) : x.abs ≠ 0 := x.abs_pos.ne'

/-- The real sign $\mathrm{sgn}(x) \in \{1, -1\} \subset \mathbb{R}$ of a signed index $x$. -/
def sgn : SignedIndex → ℝ
  | .pos _ => 1
  | .neg _ => -1

/-- A positive signed index `MultipleZeta.SignedIndex.pos` $s$ has real sign $1$. -/
@[simp, grind =] theorem pos_sgn (s : ℕ+) : (pos s).sgn = 1 := rfl

/-- A negative signed index `MultipleZeta.SignedIndex.neg` $s$ has real sign $-1$. -/
@[simp, grind =] theorem neg_sgn (s : ℕ+) : (neg s).sgn = -1 := rfl

/-- Every signed index has unit absolute sign $|\mathrm{sgn}(x)| = 1$. -/
@[simp]
theorem abs_sgn (x : SignedIndex) : |x.sgn| = 1 := by
  cases x <;> simp only [pos_sgn, neg_sgn, abs_one, abs_neg]

/-- Any natural power of the real sign of a signed index has absolute value $1$:
$|\mathrm{sgn}(x)^k| = 1$. -/
theorem abs_sgn_pow (x : SignedIndex) (k : ℕ) : |x.sgn ^ k| = 1 := by
  rw [abs_pow, abs_sgn, one_pow]

/-- The total weight $|s_1| + \cdots + |s_r|$ of a list of signed indices. -/
def weight (l : List SignedIndex) : ℕ := (l.map SignedIndex.abs).sum

/-- Explicit definition of `MultipleZeta.SignedIndex.weight` as the sum of mapped weights. -/
theorem weight_def (l : List SignedIndex) : weight l = (l.map SignedIndex.abs).sum := rfl

/-- The total weight of the empty signed-index list is $0$. -/
@[simp, grind =] theorem weight_nil : weight [] = 0 := rfl

/-- Prepending a signed index $x$ adds $|x|$ to `MultipleZeta.SignedIndex.weight`. -/
@[simp, grind =]
theorem weight_cons (x : SignedIndex) (l : List SignedIndex) :
    weight (x :: l) = x.abs + weight l := rfl

/-- `MultipleZeta.SignedIndex.weight` is additive under list concatenation. -/
@[simp]
theorem weight_append (l₁ l₂ : List SignedIndex) :
    weight (l₁ ++ l₂) = weight l₁ + weight l₂ := by
  simp only [weight, List.map_append, List.sum_append]

/-- Constructs a positive `MultipleZeta.SignedIndex` from $s \in \mathbb{N}$ with $1 \le s$. -/
def ofPos {s : ℕ} (hs : 1 ≤ s) : SignedIndex := .pos ⟨s, hs⟩

/-- Explicit constructor formula for `MultipleZeta.SignedIndex.ofPos`. -/
theorem ofPos_def {s : ℕ} (hs : 1 ≤ s) : ofPos hs = pos ⟨s, hs⟩ := rfl

/-- Constructs a negative `MultipleZeta.SignedIndex` from $s \in \mathbb{N}$ with $1 \le s$. -/
def ofNeg {s : ℕ} (hs : 1 ≤ s) : SignedIndex := .neg ⟨s, hs⟩

/-- Explicit constructor formula for `MultipleZeta.SignedIndex.ofNeg`. -/
theorem ofNeg_def {s : ℕ} (hs : 1 ≤ s) : ofNeg hs = neg ⟨s, hs⟩ := rfl

/-- The underlying weight of `MultipleZeta.SignedIndex.ofPos` at $s \ge 1$ equals $s$. -/
@[simp, grind =] theorem ofPos_abs {s : ℕ} (hs : 1 ≤ s) : (ofPos hs).abs = s := rfl

/-- The underlying weight of `MultipleZeta.SignedIndex.ofNeg` at $s \ge 1$ equals $s$. -/
@[simp, grind =] theorem ofNeg_abs {s : ℕ} (hs : 1 ≤ s) : (ofNeg hs).abs = s := rfl

/-- The real sign of `MultipleZeta.SignedIndex.ofPos` at $s \ge 1$ equals $1$. -/
@[simp, grind =] theorem ofPos_sgn {s : ℕ} (hs : 1 ≤ s) : (ofPos hs).sgn = 1 := rfl

/-- The real sign of `MultipleZeta.SignedIndex.ofNeg` at $s \ge 1$ equals $-1$. -/
@[simp, grind =] theorem ofNeg_sgn {s : ℕ} (hs : 1 ≤ s) : (ofNeg hs).sgn = -1 := rfl

/-- Lifts a list of positive natural numbers $s$ satisfying $\forall c \in s,\, 1 \le c$ to a list
of positive `MultipleZeta.SignedIndex` entries. -/
def ofPosList (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) : List SignedIndex :=
  s.attachWith (1 ≤ ·) hs |>.map fun x ↦ ofPos x.property

/-- Explicit formula for `MultipleZeta.SignedIndex.ofPosList` via `List.attachWith`. -/
theorem ofPosList_def (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) :
    ofPosList s hs = (s.attachWith (1 ≤ ·) hs).map fun x ↦ ofPos x.property := rfl

/-- Lifting the empty list via `MultipleZeta.SignedIndex.ofPosList` gives the empty list. -/
@[simp] theorem ofPosList_nil (hs : ∀ c ∈ ([] : List ℕ), 1 ≤ c) : ofPosList [] hs = [] := rfl

/-- `MultipleZeta.SignedIndex.ofPosList` commutes with `List.cons`. -/
@[simp]
theorem ofPosList_cons (c : ℕ) (s : List ℕ) (hs : ∀ x ∈ c :: s, 1 ≤ x) :
    ofPosList (c :: s) hs =
      ofPos (hs c List.mem_cons_self) ::
        ofPosList s (fun x hx ↦ hs x (List.mem_cons_of_mem c hx)) := rfl

/-- `MultipleZeta.SignedIndex.ofPosList` preserves list length. -/
@[simp]
theorem length_ofPosList (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) :
    (ofPosList s hs).length = s.length := by
  simp only [ofPosList, List.length_map, List.length_attachWith]

/-- Mapping `MultipleZeta.SignedIndex.abs` over `MultipleZeta.SignedIndex.ofPosList` recovers the
original positive weight list. -/
@[simp]
theorem map_abs_ofPosList (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) :
    (ofPosList s hs).map abs = s := by
  induction s with
  | nil => rfl
  | cons c t ih =>
    simp only [ofPosList_cons, List.map_cons, ofPos_abs,
      ih (fun x hx ↦ hs x (List.mem_cons_of_mem c hx))]

/-- Every entry of `MultipleZeta.SignedIndex.ofPosList` has real sign $1$. -/
theorem getElem_ofPosList_sgn (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) (i : Fin s.length) :
    (ofPosList s hs)[i.cast (length_ofPosList s hs).symm].sgn = 1 := by
  simp [ofPosList]

/-- Every entry of `MultipleZeta.SignedIndex.ofPosList` has absolute weight equal to the
corresponding entry of $s$. -/
theorem getElem_ofPosList_abs (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) (i : Fin s.length) :
    (ofPosList s hs)[i.cast (length_ofPosList s hs).symm].abs = s[i] := by
  induction s with
  | nil => exact i.elim0
  | cons c t ih =>
    exact Fin.cases rfl (fun j ↦ ih (fun x hx ↦ hs x (List.mem_cons_of_mem c hx)) j) i

/-- Mapping `MultipleZeta.SignedIndex.pos` over a list of `PNat` weights agrees with lifting the
underlying natural-number list via `MultipleZeta.SignedIndex.ofPosList`. -/
theorem map_pos_eq_ofPosList (l : List ℕ+) (hs : ∀ c ∈ l.map PNat.val, 1 ≤ c) :
    l.map pos = ofPosList (l.map PNat.val) hs := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg₂ List.cons (congrArg pos (Subtype.ext rfl))
      (ih (fun c hc ↦ hs c (List.mem_cons_of_mem x.val hc)))

end SignedIndex

end SignedIndices

section HarmonicSums

open Finset

/-- The finite alternating multiple harmonic sum
$H_n(s_1, \dots, s_r) = \sum_{n \ge k_1 > \cdots > k_r \ge 1}
  \prod_{j=1}^r \frac{\mathrm{sgn}(s_j)^{k_j}}{k_j^{|s_j|}},$
indexed over strictly antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
noncomputable def multipleHarmonic (n : ℕ) (s : List SignedIndex) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
    ∏ i : Fin s.length, s[i].sgn ^ ((k.val i : ℕ) + 1) / (((k.val i : ℕ) + 1 : ℝ) ^ s[i].abs)

/-- Explicit finite sum formula for the alternating multiple harmonic sum $H_n(s_1, \dots, s_r)$
over strictly antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via $k_j = k(j) + 1$. -/
theorem multipleHarmonic_def (n : ℕ) (s : List SignedIndex) :
    multipleHarmonic n s =
      ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
        ∏ i : Fin s.length,
          s[i].sgn ^ ((k.val i : ℕ) + 1) / (((k.val i : ℕ) + 1 : ℝ) ^ s[i].abs) := rfl

/-- The finite alternating multiple harmonic star sum
$H_n^\star(s_1, \dots, s_r) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge 1}
  \prod_{j=1}^r \frac{\mathrm{sgn}(s_j)^{k_j}}{k_j^{|s_j|}},$
indexed over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via $k_j = k(j) + 1$. -/
noncomputable def multipleHarmonicStar (n : ℕ) (s : List SignedIndex) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // Antitone k},
    ∏ i : Fin s.length, s[i].sgn ^ ((k.val i : ℕ) + 1) / (((k.val i : ℕ) + 1 : ℝ) ^ s[i].abs)

/-- Explicit finite sum formula for the alternating multiple harmonic star sum
$H_n^\star(s_1, \dots, s_r)$ over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
theorem multipleHarmonicStar_def (n : ℕ) (s : List SignedIndex) :
    multipleHarmonicStar n s =
      ∑ k : {k : Fin s.length → Fin n // Antitone k},
        ∏ i : Fin s.length,
          s[i].sgn ^ ((k.val i : ℕ) + 1) / (((k.val i : ℕ) + 1 : ℝ) ^ s[i].abs) := rfl

/-- The finite unsigned multiple harmonic star sum
$H_n^\star(s_1, \dots, s_r) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge 1}
  \prod_{j=1}^r \frac{1}{k_j^{s_j}},$
indexed over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via $k_j = k(j) + 1$. -/
noncomputable def unsignedHarmonicStar (n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // Antitone k},
    ∏ i : Fin s.length, 1 / (((k.val i : ℕ) + 1 : ℝ) ^ s[i])

/-- Explicit finite sum formula for the unsigned multiple harmonic star sum
$H_n^\star(s_1, \dots, s_r)$ over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via
$k_j = k(j) + 1$. -/
theorem unsignedHarmonicStar_def (n : ℕ) (s : List ℕ) :
    unsignedHarmonicStar n s =
      ∑ k : {k : Fin s.length → Fin n // Antitone k},
        ∏ i : Fin s.length, 1 / (((k.val i : ℕ) + 1 : ℝ) ^ s[i]) := rfl

/-- The finite interval unsigned multiple harmonic star sum
$H_{n, m}^\star(s_1, \dots, s_r) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge m}
  \prod_{j=1}^r \frac{1}{k_j^{s_j}},$
indexed over antitone tuples in $\mathrm{Finset.Icc}\,m\,n$. -/
noncomputable def unsignedHarmonicStarIcc (m n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Finset.Icc m n // Antitone k},
    ∏ i : Fin s.length, 1 / (((k.val i : ℕ) : ℝ) ^ s[i])

/-- Explicit finite sum formula for the interval unsigned multiple harmonic star sum
$H_{n, m}^\star(s_1, \dots, s_r)$ over antitone tuples in $\mathrm{Finset.Icc}\,m\,n$. -/
theorem unsignedHarmonicStarIcc_def (m n : ℕ) (s : List ℕ) :
    unsignedHarmonicStarIcc m n s =
      ∑ k : {k : Fin s.length → Finset.Icc m n // Antitone k},
        ∏ i : Fin s.length, 1 / (((k.val i : ℕ) : ℝ) ^ s[i]) := rfl

/-- The shifted infinite unsigned multiple zeta star series
$H_{\infty, m}^\star(s_1, \dots, s_r) = \sum_{k_1 \ge \cdots \ge k_r \ge m}
  \prod_{j=1}^r \frac{1}{k_j^{s_j}},$
parameterized via `tsum` over antitone tuples $k : \mathrm{Fin}\,r \to \mathbb{N}$ by
$k_j = k(j) + m$ (defaulting to $0$ when the series is not summable). -/
noncomputable def unsignedZetaStarFrom (m : ℕ) (s : List ℕ) : ℝ :=
  ∑' k : {k : Fin s.length → ℕ // Antitone k},
    ∏ i : Fin s.length, 1 / (((k.val i + m : ℕ) : ℝ) ^ s[i])

/-- Explicit series definition of the shifted unsigned multiple zeta star value
$H_{\infty, m}^\star(s_1, \dots, s_r)$ over antitone tuples $k : \mathrm{Fin}\,r \to \mathbb{N}$
via $k_j = k(j) + m$. -/
theorem unsignedZetaStarFrom_def (m : ℕ) (s : List ℕ) :
    unsignedZetaStarFrom m s =
      ∑' k : {k : Fin s.length → ℕ // Antitone k},
        ∏ i : Fin s.length, 1 / (((k.val i + m : ℕ) : ℝ) ^ s[i]) := rfl

@[instance_reducible]
private def strictAntiFinZeroUnique (α : Type*) [Preorder α] :
    Unique {k : Fin 0 → α // StrictAnti k} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

@[instance_reducible]
private def antitoneFinZeroUnique (α : Type*) [Preorder α] :
    Unique {k : Fin 0 → α // Antitone k} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

/-- At empty index list, `MultipleZeta.multipleHarmonic` evaluates to $1$. -/
@[simp, grind =]
theorem multipleHarmonic_nil (n : ℕ) : multipleHarmonic n [] = 1 := by
  rw [multipleHarmonic_def]
  let := strictAntiFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `MultipleZeta.multipleHarmonicStar` evaluates to $1$. -/
@[simp, grind =]
theorem multipleHarmonicStar_nil (n : ℕ) : multipleHarmonicStar n [] = 1 := by
  rw [multipleHarmonicStar_def]
  let := antitoneFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `MultipleZeta.unsignedHarmonicStar` evaluates to $1$. -/
@[simp, grind =]
theorem unsignedHarmonicStar_nil (n : ℕ) : unsignedHarmonicStar n [] = 1 := by
  rw [unsignedHarmonicStar_def]
  let := antitoneFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `MultipleZeta.unsignedHarmonicStarIcc` evaluates to $1$. -/
@[simp, grind =]
theorem unsignedHarmonicStarIcc_nil (m n : ℕ) : unsignedHarmonicStarIcc m n [] = 1 := by
  rw [unsignedHarmonicStarIcc_def]
  let := antitoneFinZeroUnique (Finset.Icc m n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `MultipleZeta.unsignedZetaStarFrom` evaluates to $1$. -/
@[simp, grind =]
theorem unsignedZetaStarFrom_nil (m : ℕ) : unsignedZetaStarFrom m [] = 1 := by
  rw [unsignedZetaStarFrom_def]
  dsimp only [List.length_nil]
  let e : Unit ≃ {k : Fin 0 → ℕ // Antitone k} :=
    { toFun := fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  rw [← e.tsum_eq, tsum_fintype]
  simp only [univ_unique, PUnit.default_eq_unit, sum_singleton, univ_eq_empty, prod_empty]

/-- When the summation bound $n$ is strictly less than the depth `s.length`, the strict multiple
harmonic sum $H_n(s)$ vanishes. -/
theorem multipleHarmonic_of_lt_length {n : ℕ} {s : List SignedIndex} (h : n < s.length) :
    multipleHarmonic n s = 0 := by
  rw [multipleHarmonic_def]
  let : IsEmpty {k : Fin s.length → Fin n // StrictAnti k} :=
    ⟨fun k ↦ by
      have hle := Fintype.card_le_of_injective k.val k.property.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega⟩
  exact Fintype.sum_empty _

/-- At $n = 0$, for any nonempty signed index list $s$, $H_0(s) = 0$. -/
theorem multipleHarmonic_zero_of_ne_nil {s : List SignedIndex} (hs : s ≠ []) :
    multipleHarmonic 0 s = 0 :=
  multipleHarmonic_of_lt_length (List.length_pos_of_ne_nil hs)

/-- At $n = 0$, for any nonempty signed index list $s$, $H_0^\star(s) = 0$. -/
theorem multipleHarmonicStar_zero_of_ne_nil {s : List SignedIndex} (hs : s ≠ []) :
    multipleHarmonicStar 0 s = 0 := by
  rw [multipleHarmonicStar_def]
  let : IsEmpty {k : Fin s.length → Fin 0 // Antitone k} :=
    ⟨fun k ↦ (k.val ⟨0, List.length_pos_of_ne_nil hs⟩).elim0⟩
  exact Fintype.sum_empty _

/-- At $n = 0$, for any nonempty weight list $s$, the unsigned harmonic star sum vanishes. -/
theorem unsignedHarmonicStar_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    unsignedHarmonicStar 0 s = 0 := by
  rw [unsignedHarmonicStar_def]
  let : IsEmpty {k : Fin s.length → Fin 0 // Antitone k} :=
    ⟨fun k ↦ (k.val ⟨0, List.length_pos_of_ne_nil hs⟩).elim0⟩
  exact Fintype.sum_empty _

/-- When $n < m$ and $s$ is nonempty, the interval harmonic star sum $H_{n, m}^\star(s)$
vanishes. -/
theorem unsignedHarmonicStarIcc_of_lt_of_ne_nil {m n : ℕ} {s : List ℕ}
    (hmn : n < m) (hs : s ≠ []) :
    unsignedHarmonicStarIcc m n s = 0 := by
  rw [unsignedHarmonicStarIcc_def]
  let : IsEmpty {k : Fin s.length → Finset.Icc m n // Antitone k} :=
    ⟨fun k ↦ by
      have hmem := Finset.mem_Icc.mp (k.val ⟨0, List.length_pos_of_ne_nil hs⟩).property
      omega⟩
  exact Fintype.sum_empty _

/-- At $n = 1$, for every weight list $s$, the unsigned harmonic star sum equals $1$. -/
@[simp, grind =]
theorem unsignedHarmonicStar_one (s : List ℕ) : unsignedHarmonicStar 1 s = 1 := by
  rw [unsignedHarmonicStar_def]
  let : Unique {k : Fin s.length → Fin 1 // Antitone k} :=
    ⟨⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩⟩,
      fun k ↦ Subtype.ext (funext fun i ↦ Fin.eq_zero (k.val i))⟩
  rw [Fintype.sum_unique]
  refine Finset.prod_eq_one (fun i _ ↦ ?_)
  simp

/-- At lower bound $m = 1$, `MultipleZeta.unsignedHarmonicStarIcc` agrees with
`MultipleZeta.unsignedHarmonicStar`. -/
@[simp, grind =]
theorem unsignedHarmonicStarIcc_one_left (n : ℕ) (s : List ℕ) :
    unsignedHarmonicStarIcc 1 n s = unsignedHarmonicStar n s := by
  rw [unsignedHarmonicStarIcc_def, unsignedHarmonicStar_def]
  let e : {k : Fin s.length → Fin n // Antitone k} ≃
      {k : Fin s.length → Finset.Icc 1 n // Antitone k} :=
    { toFun := fun k ↦
        ⟨fun i ↦ ⟨(k.val i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, (k.val i).isLt⟩⟩,
          fun i j hij ↦ Subtype.mk_le_mk.mpr (Nat.add_le_add_right (k.property hij) 1)⟩
      invFun := fun k ↦
        ⟨fun i ↦ ⟨(k.val i : ℕ) - 1, by
            have hmem := Finset.mem_Icc.mp (k.val i).property
            omega⟩,
          fun i j hij ↦ Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (k.property hij) 1)⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ Fin.ext (Nat.add_sub_cancel _ 1))
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦
        Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp (k.val i).property).1)) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun k _ ↦ Finset.prod_congr rfl (fun i _ ↦ ?_))
  simp [e]

/-- Every unsigned finite harmonic star sum is nonnegative. -/
theorem unsignedHarmonicStar_nonneg (n : ℕ) (s : List ℕ) : 0 ≤ unsignedHarmonicStar n s :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ by positivity))

/-- Every unsigned interval harmonic star sum is nonnegative. -/
theorem unsignedHarmonicStarIcc_nonneg (m n : ℕ) (s : List ℕ) : 0 ≤ unsignedHarmonicStarIcc m n s :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ by positivity))

/-- Every shifted unsigned multiple zeta star value is nonnegative. -/
theorem unsignedZetaStarFrom_nonneg (m : ℕ) (s : List ℕ) : 0 ≤ unsignedZetaStarFrom m s :=
  tsum_nonneg (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ by positivity))

/-- On a list of positive signed indices lifted via `MultipleZeta.SignedIndex.ofPosList`,
`MultipleZeta.multipleHarmonicStar` agrees with `MultipleZeta.unsignedHarmonicStar`. -/
theorem multipleHarmonicStar_ofPosList (n : ℕ) (s : List ℕ) (hs : ∀ c ∈ s, 1 ≤ c) :
    multipleHarmonicStar n (SignedIndex.ofPosList s hs) = unsignedHarmonicStar n s := by
  rw [multipleHarmonicStar_def, unsignedHarmonicStar_def]
  have hlen : (SignedIndex.ofPosList s hs).length = s.length :=
    SignedIndex.length_ofPosList s hs
  let e : {k : Fin s.length → Fin n // Antitone k} ≃
      {k : Fin (SignedIndex.ofPosList s hs).length → Fin n // Antitone k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.val (i.cast hlen), fun _ _ hij ↦ k.property hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.val (i.cast hlen.symm), fun _ _ hij ↦ k.property hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [← (finCongr hlen.symm).prod_comp]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  change (SignedIndex.ofPosList s hs)[i.cast hlen.symm].sgn ^ ((k.val i : ℕ) + 1) /
      (((k.val i : ℕ) + 1 : ℝ) ^ (SignedIndex.ofPosList s hs)[i.cast hlen.symm].abs) =
    1 / (((k.val i : ℕ) + 1 : ℝ) ^ s[i])
  rw [SignedIndex.getElem_ofPosList_sgn, SignedIndex.getElem_ofPosList_abs, one_pow]

/-- On a list of `PNat` weights mapped by `MultipleZeta.SignedIndex.pos`,
`MultipleZeta.multipleHarmonicStar` agrees with `MultipleZeta.unsignedHarmonicStar`. -/
theorem multipleHarmonicStar_map_pos (n : ℕ) (l : List ℕ+) :
    multipleHarmonicStar n (l.map SignedIndex.pos) = unsignedHarmonicStar n (l.map PNat.val) := by
  have hs : ∀ c ∈ l.map PNat.val, 1 ≤ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
    exact x.property
  rw [SignedIndex.map_pos_eq_ofPosList l hs, multipleHarmonicStar_ofPosList]

/-- In depth $1$, the finite alternating harmonic sum reduces to the single sum
$H_n(x) = \sum_{k=0}^{n-1} \frac{\mathrm{sgn}(x)^{k+1}}{(k+1)^{|x|}}.$ -/
theorem multipleHarmonic_singleton (n : ℕ) (x : SignedIndex) :
    multipleHarmonic n [x] =
      ∑ k ∈ Finset.range n, x.sgn ^ (k + 1) / ((k + 1 : ℝ) ^ x.abs) := by
  rw [multipleHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : {k : Fin 1 → Fin n // StrictAnti k} ≃ Fin n :=
    { toFun := fun k ↦ k.val 0
      invFun := fun m ↦ ⟨fun _ ↦ m, fun i j hij ↦
        (lt_irrefl (0 : Fin 1) (by rwa [Fin.eq_zero i, Fin.eq_zero j] at hij)).elim⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  refine (Finset.sum_congr rfl (fun k _ ↦ ?_)).trans
    (Fin.sum_univ_eq_sum_range (fun k ↦ x.sgn ^ (k + 1) / ((k + 1 : ℝ) ^ x.abs)) n)
  rw [Fin.prod_univ_one]
  rfl

/-- In depth $1$, the non-strict and strict finite alternating harmonic sums agree:
$H_n^\star(x) = H_n(x)$. -/
theorem multipleHarmonicStar_singleton (n : ℕ) (x : SignedIndex) :
    multipleHarmonicStar n [x] = multipleHarmonic n [x] := by
  rw [multipleHarmonicStar_def, multipleHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : {k : Fin 1 → Fin n // StrictAnti k} ≃ {k : Fin 1 → Fin n // Antitone k} :=
    { toFun := fun k ↦ ⟨k.val, k.property.antitone⟩
      invFun := fun k ↦ ⟨k.val, fun i j hij ↦
        (lt_irrefl (0 : Fin 1) (by rwa [Fin.eq_zero i, Fin.eq_zero j] at hij)).elim⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp]
  rfl

/-- Step recurrence in the upper bound $n$ for `MultipleZeta.unsignedHarmonicStarIcc` when
$1 \le m \le n$: splitting off tuples whose leading index equals $n$. -/
theorem unsignedHarmonicStarIcc_cons {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (c : ℕ) (s : List ℕ) :
    unsignedHarmonicStarIcc m n (c :: s) =
      unsignedHarmonicStarIcc m (n - 1) (c :: s) +
        (1 / (n : ℝ) ^ c) * unsignedHarmonicStarIcc m n s := by
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (hm.trans hmn)).symm⟩
  rw [Nat.add_sub_cancel, unsignedHarmonicStarIcc_def, unsignedHarmonicStarIcc_def,
    unsignedHarmonicStarIcc_def]
  dsimp only [List.length_cons]
  let e : ({k : Fin (s.length + 1) → Finset.Icc m n' // Antitone k} ⊕
      {k : Fin s.length → Finset.Icc m (n' + 1) // Antitone k}) ≃
      {k : Fin (s.length + 1) → Finset.Icc m (n' + 1) // Antitone k} :=
    { toFun := fun x ↦ match x with
        | Sum.inl k =>
          ⟨fun i ↦ ⟨(k.val i).val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (k.val i).property).1,
              Nat.le_succ_of_le (Finset.mem_Icc.mp (k.val i).property).2⟩⟩,
            fun _ _ hij ↦ k.property hij⟩
        | Sum.inr k =>
          ⟨Fin.cons ⟨n' + 1, Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩⟩ k.val, by
            intro i₁ i₂
            refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
              refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
            · exact le_rfl
            · rw [Fin.cons_zero, Fin.cons_succ]
              exact (Finset.mem_Icc.mp (k.val i₂').property).2
            · exact (not_le_of_gt (Fin.succ_pos i₁') hij).elim
            · rw [Fin.cons_succ, Fin.cons_succ]
              exact k.property (Fin.succ_le_succ_iff.mp hij)⟩
      invFun := fun k ↦
        if h : (k.val 0 : ℕ) ≤ n' then
          Sum.inl ⟨fun i ↦ ⟨(k.val i).val, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp (k.val i).property).1, le_trans (k.property (Fin.zero_le i)) h⟩⟩,
            fun _ _ hij ↦ k.property hij⟩
        else
          Sum.inr ⟨fun i ↦ k.val i.succ, fun _ _ hij ↦ k.property (Fin.succ_le_succ_iff.mpr hij)⟩
      left_inv := fun x ↦ by
        rcases x with k | k
        · dsimp only
          split_ifs with h
          · rfl
          · exact (h (Finset.mem_Icc.mp (k.val 0).property).2).elim
        · have h : ¬ (n' + 1 ≤ n') := by omega
          simp [h]
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · dsimp only
          have h0 : (k.val 0 : ℕ) = n' + 1 := by
            have hhi := (Finset.mem_Icc.mp (k.val 0).property).2
            omega
          refine Subtype.ext (funext fun i ↦ ?_)
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact Subtype.ext h0.symm }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Fin.prod_univ_succ]
  simp [e]

/-- Step recurrence in $n \ge 1$ for `MultipleZeta.unsignedHarmonicStar` on a `List.cons` list:
$H_n^\star(c, s) = H_{n-1}^\star(c, s) + \frac{1}{n^c}\, H_n^\star(s).$ -/
theorem unsignedHarmonicStar_cons {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (s : List ℕ) :
    unsignedHarmonicStar n (c :: s) =
      unsignedHarmonicStar (n - 1) (c :: s) + (1 / (n : ℝ) ^ c) * unsignedHarmonicStar n s := by
  rw [← unsignedHarmonicStarIcc_one_left, ← unsignedHarmonicStarIcc_one_left,
    ← unsignedHarmonicStarIcc_one_left]
  exact unsignedHarmonicStarIcc_cons le_rfl hn c s

/-- Step recurrence in $n$ for `MultipleZeta.unsignedHarmonicStarIcc` on a block $\{2\}^a$ when
$1 \le m \le n$:
$H_{n, m}^\star(\{2\}^a) = \sum_{k=0}^a \frac{1}{n^{2(a-k)}}\, H_{n-1, m}^\star(\{2\}^k).$ -/
theorem unsignedHarmonicStarIcc_replicate_two {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : ℕ) :
    unsignedHarmonicStarIcc m n (List.replicate a 2) =
      ∑ k ∈ range (a + 1),
        (1 / (n : ℝ) ^ (2 * (a - k))) *
          unsignedHarmonicStarIcc m (n - 1) (List.replicate k 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, unsignedHarmonicStarIcc_cons hm hmn, ih, Finset.mul_sum,
      Finset.sum_range_succ _ (a + 1), Nat.sub_self, mul_zero, pow_zero, div_one, one_mul,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : 2 + 2 * (a - k) = 2 * (a + 1 - k) := by omega
    rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]

/-- Step recurrence in $n \ge 1$ for `MultipleZeta.unsignedHarmonicStar` on a block $\{2\}^a$:
$H_n^\star(\{2\}^a) = \sum_{k=0}^a \frac{1}{n^{2(a-k)}}\, H_{n-1}^\star(\{2\}^k).$ -/
theorem unsignedHarmonicStar_replicate_two {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    unsignedHarmonicStar n (List.replicate a 2) =
      ∑ k ∈ range (a + 1),
        (1 / (n : ℝ) ^ (2 * (a - k))) * unsignedHarmonicStar (n - 1) (List.replicate k 2) := by
  rw [← unsignedHarmonicStarIcc_one_left, unsignedHarmonicStarIcc_replicate_two le_rfl hn a]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [unsignedHarmonicStarIcc_one_left]

/-- Step recurrence in $n \ge 1$ for `MultipleZeta.unsignedHarmonicStar` on a leading block of
twos $\{2\}^a$ followed by $c :: \mathrm{rest}$:
$H_n^\star(\{2\}^a, c, \mathrm{rest}) = \frac{1}{n^{2a+c}}\,H_n^\star(\mathrm{rest})
  + \sum_{k=0}^a \frac{1}{n^{2(a-k)}}\,H_{n-1}^\star(\{2\}^k, c, \mathrm{rest}).$ -/
theorem unsignedHarmonicStar_replicate_two_append_cons {n : ℕ} (hn : 1 ≤ n) (a c : ℕ)
    (rest : List ℕ) :
    unsignedHarmonicStar n (List.replicate a 2 ++ c :: rest) =
      (1 / (n : ℝ) ^ (2 * a + c)) * unsignedHarmonicStar n rest +
        ∑ k ∈ range (a + 1),
          (1 / (n : ℝ) ^ (2 * (a - k))) *
            unsignedHarmonicStar (n - 1) (List.replicate k 2 ++ c :: rest) := by
  induction a with
  | zero => simp [unsignedHarmonicStar_cons hn, add_comm]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, unsignedHarmonicStar_cons hn, ih, mul_add,
      Finset.mul_sum, Finset.sum_range_succ _ (a + 1), Nat.sub_self, mul_zero, pow_zero, div_one,
      one_mul, ← List.cons_append, ← List.replicate_succ]
    have hfirst : (1 / (n : ℝ) ^ 2) * ((1 / (n : ℝ) ^ (2 * a + c)) * unsignedHarmonicStar n rest) =
        (1 / (n : ℝ) ^ (2 * (a + 1) + c)) * unsignedHarmonicStar n rest := by
      have hexp : 2 + (2 * a + c) = 2 * (a + 1) + c := by omega
      rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
    rw [hfirst]
    have hsum : (∑ x ∈ range (a + 1), (1 / (n : ℝ) ^ 2) *
          ((1 / (n : ℝ) ^ (2 * (a - x))) *
            unsignedHarmonicStar (n - 1) (List.replicate x 2 ++ c :: rest))) =
        ∑ x ∈ range (a + 1), (1 / (n : ℝ) ^ (2 * (a + 1 - x))) *
          unsignedHarmonicStar (n - 1) (List.replicate x 2 ++ c :: rest) := by
      refine Finset.sum_congr rfl (fun x hx ↦ ?_)
      have hxa : x ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hexp : 2 + 2 * (a - x) = 2 * (a + 1 - x) := by omega
      rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
    rw [hsum]
    ring

end HarmonicSums

end MultipleZeta
