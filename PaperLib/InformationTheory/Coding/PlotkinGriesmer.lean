module

public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import TauCeti.InformationTheory.Coding.Tetracode

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# The Plotkin Double-Counting Bound and the Griesmer Residual-Code Bound

This module develops coordinate double-counting identities, nonlinear $q$-ary and binary Plotkin
cardinality bounds, residual linear codes obtained by puncturing to the zero coordinates of a
codeword, and the recursive Griesmer block-length lower bound for linear codes over finite fields.

## Main declarations

* `TauCeti.coordSymbolCount`, `TauCeti.sum_coordSymbolCount`,
  `TauCeti.sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq`,
  `TauCeti.card_mul_sum_hammingDist_le`: symbol multiplicity at each coordinate, exact coordinate
  double-counting identity for total ordered pairwise Hamming distance, and Cauchy–Schwarz
  quadratic upper bound.
* `TauCeti.plotkin_mul_le`, `TauCeti.plotkin_mul_sub_one_le`,
  `TauCeti.plotkin_natCard_mul_sub_le`, `TauCeti.plotkin_natCard_le`: universal division-free
  and large-distance $q$-ary Plotkin bounds on `Nat.card C`.
* `TauCeti.plotkin_binary_even`, `TauCeti.plotkin_binary_odd`,
  `TauCeti.plotkin_binary_natCard_le`: binary (`Fintype.card α = 2`) even/odd parity sharpenings
  and unified binary Plotkin bound `Nat.card C ≤ 2 * (d / (2 * d - n))`.
* `TauCeti.zeroCoords`, `TauCeti.residualCode`, `TauCeti.griesmerBound`: zero-coordinate set
  `{i | c i = 0}`, residual linear code `puncture C (zeroCoords c)`, and Griesmer length sum
  `∑ j ∈ Finset.range k, (d + q ^ j - 1) / q ^ j`.
* `TauCeti.card_zeroCoords_of_hammingNorm_eq`, `TauCeti.finrank_residualCode_add_one`,
  `TauCeti.finrank_residualCode`,
  `TauCeti.hammingMinDist_le_card_mul_hammingNorm_of_mem_residualCode`,
  `TauCeti.ceilDiv_hammingMinDist_le_hammingNorm_of_mem_residualCode`,
  `TauCeti.ceilDiv_hammingMinDist_le_hammingMinDist_residualCode`,
  `TauCeti.griesmerBound_le_card`: residual-code parameter reduction for minimum-weight codewords
  and the Griesmer bound `griesmerBound (Fintype.card F) (Module.finrank F C) d ≤ Fintype.card ι`.
* `TauCeti.griesmerBound_repetitionCode`, `TauCeti.griesmerBound_tetracode`,
  `TauCeti.plotkin_tetracode_eq`, `TauCeti.plotkin_binary_repetitionCode_fin_three`: sharpness and
  non-vacuity witnesses showing that `repetitionCode` attains the Griesmer and binary Plotkin
  bounds with equality and that `tetracode` simultaneously attains both the Griesmer and ternary
  Plotkin bounds with equality.

## References

* Giuseppe Cotardo, Alberto Ravagnani, *Parameters of Codes for the Binary Asymmetric Channel*,
  arXiv:2011.08101 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### Coordinate symbol multiplicities and pairwise-distance double counting -/

section PairwiseDistanceSum

variable {ι α : Type*}

/-- Multiplicity of the symbol `a : α` at coordinate `i : ι` across a finite code
`C : Finset (ι → α)`. -/
def coordSymbolCount [DecidableEq α] (C : Finset (ι → α)) (i : ι) (a : α) : ℕ :=
  (C.filter fun x ↦ x i = a).card

/-- `coordSymbolCount C i a` is the cardinality of the fiber `{x ∈ C | x i = a}`. -/
theorem coordSymbolCount_def [DecidableEq α] (C : Finset (ι → α)) (i : ι) (a : α) :
    coordSymbolCount C i a = (C.filter fun x ↦ x i = a).card := (rfl)

/-- Every symbol multiplicity at any coordinate of the empty code is `0`. -/
@[simp, grind =]
theorem coordSymbolCount_empty [DecidableEq α] (i : ι) (a : α) :
    coordSymbolCount (∅ : Finset (ι → α)) i a = 0 := by
  simp [coordSymbolCount_def]

/-- In a singleton code `{x}`, the multiplicity of `a` at coordinate `i` is `1` if `x i = a` and
`0` otherwise. -/
@[simp, grind =]
theorem coordSymbolCount_singleton [DecidableEq α] (x : ι → α) (i : ι) (a : α) :
    coordSymbolCount ({x} : Finset (ι → α)) i a = if x i = a then 1 else 0 := by
  rw [coordSymbolCount_def, Finset.filter_singleton]
  split_ifs <;> simp

/-- Each symbol multiplicity at coordinate `i` is bounded by `C.card`. -/
theorem coordSymbolCount_le_card [DecidableEq α] (C : Finset (ι → α)) (i : ι) (a : α) :
    coordSymbolCount C i a ≤ C.card :=
  Finset.card_filter_le _ _

/-- Partitioning `C` by the symbol at coordinate `i` sums the symbol multiplicities to `C.card`. -/
@[simp, grind =]
theorem sum_coordSymbolCount [Fintype α] [DecidableEq α] (C : Finset (ι → α)) (i : ι) :
    ∑ a : α, coordSymbolCount C i a = C.card := by
  simp_rw [coordSymbolCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The sum of squared coordinate multiplicities at coordinate `i` never exceeds `C.card ^ 2`. -/
theorem sum_coordSymbolCount_sq_le_sq_card [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (i : ι) :
    ∑ a : α, coordSymbolCount C i a ^ 2 ≤ C.card ^ 2 := by
  rw [← sum_coordSymbolCount C i, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [sq]
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)

/-- Cauchy–Schwarz lower bound on the sum of squared symbol multiplicities at coordinate `i`:
`C.card ^ 2 ≤ Fintype.card α * ∑ a, coordSymbolCount C i a ^ 2`. -/
theorem sq_card_le_card_mul_sum_coordSymbolCount_sq [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (i : ι) :
    C.card ^ 2 ≤ Fintype.card α * ∑ a : α, coordSymbolCount C i a ^ 2 := by
  let f : α → ℤ := fun a ↦ (coordSymbolCount C i a : ℤ)
  have hsum : ∑ a : α, f a = (C.card : ℤ) := by
    simp only [f, ← Nat.cast_sum, sum_coordSymbolCount]
  have hnonneg : (0 : ℤ) ≤ ∑ a : α, ∑ b : α, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ a : α, ∑ b : α, (f a - f b) ^ 2 =
      2 * ((Fintype.card α : ℤ) * ∑ a : α, f a ^ 2 - (C.card : ℤ) ^ 2) := by
    calc
      ∑ a : α, ∑ b : α, (f a - f b) ^ 2
        = ∑ a : α, ∑ b : α, (f a ^ 2 + f b ^ 2 - 2 * (f a * f b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = (∑ a : α, ∑ _b : α, f a ^ 2) + (∑ _a : α, ∑ b : α, f b ^ 2) -
            ∑ a : α, ∑ b : α, 2 * (f a * f b) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((Fintype.card α : ℤ) * ∑ a : α, f a ^ 2 - (C.card : ℤ) ^ 2) := by
          have h1 : (∑ a : α, ∑ _b : α, f a ^ 2) = (Fintype.card α : ℤ) * ∑ a : α, f a ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
          have h2 : (∑ _a : α, ∑ b : α, f b ^ 2) = (Fintype.card α : ℤ) * ∑ a : α, f a ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hmul : ∑ a : α, ∑ b : α, 2 * (f a * f b) = 2 * (C.card : ℤ) ^ 2 := by
            have hstep : ∑ a : α, ∑ b : α, 2 * (f a * f b) =
                2 * ((∑ a : α, f a) * ∑ b : α, f b) := by
              rw [Finset.sum_mul_sum]
              simp only [Finset.mul_sum]
            rw [hstep, hsum, sq]
          rw [h1, h2, hmul]
          ring
  have hle : ((C.card ^ 2 : ℕ) : ℤ) ≤
      ((Fintype.card α * ∑ a : α, coordSymbolCount C i a ^ 2 : ℕ) : ℤ) := by
    push_cast
    change (C.card : ℤ) ^ 2 ≤ (Fintype.card α : ℤ) * ∑ a : α, f a ^ 2
    linarith
  exact Int.ofNat_le.mp hle

private lemma sum_ite_ne_eq_sq_card_sub_sum_coordSymbolCount_sq [Fintype α] [DecidableEq α]
    (C : Finset (ι → α)) (i : ι) :
    (∑ x ∈ C, ∑ y ∈ C, if x i ≠ y i then (1 : ℕ) else 0) =
      C.card ^ 2 - ∑ a : α, coordSymbolCount C i a ^ 2 := by
  have heq : (∑ x ∈ C, ∑ y ∈ C, if x i = y i then (1 : ℕ) else 0) =
      ∑ a : α, coordSymbolCount C i a ^ 2 := by
    have hterm (x y : ι → α) :
        (if x i = y i then (1 : ℕ) else 0) =
          ∑ a : α, (if x i = a then (1 : ℕ) else 0) * (if y i = a then 1 else 0) := by
      by_cases hxy : x i = y i
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases hxa : x i = a
        · subst hxa
          simp [Ne.symm hxy]
        · simp [hxa]
    simp_rw [hterm, coordSymbolCount_def, Finset.card_filter, sq, Finset.sum_mul_sum]
    calc
      (∑ x ∈ C, ∑ y ∈ C, ∑ a : α, (if x i = a then 1 else 0) * (if y i = a then 1 else 0))
        = ∑ x ∈ C, ∑ a : α, ∑ y ∈ C, (if x i = a then 1 else 0) * (if y i = a then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : α, ∑ x ∈ C, ∑ y ∈ C, (if x i = a then 1 else 0) * (if y i = a then 1 else 0) :=
          Finset.sum_comm
  have htot :
      (∑ x ∈ C, ∑ y ∈ C, if x i ≠ y i then (1 : ℕ) else 0) +
        (∑ x ∈ C, ∑ y ∈ C, if x i = y i then (1 : ℕ) else 0) = C.card ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    have h1 (x y : ι → α) :
        (if x i ≠ y i then 1 else 0) + (if x i = y i then 1 else 0) = 1 := by
      by_cases h : x i = y i <;> simp [h]
    simp_rw [h1]
    simp [sq]
  rw [heq] at htot
  omega

/-- Exact coordinate double-counting identity for total ordered pairwise Hamming distance across a
finite code `C : Finset (ι → α)`. -/
theorem sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq
    [Fintype ι] [Fintype α] [DecidableEq α] (C : Finset (ι → α)) :
    ∑ x ∈ C, ∑ y ∈ C, hammingDist x y =
      ∑ i : ι, (C.card ^ 2 - ∑ a : α, coordSymbolCount C i a ^ 2) := by
  simp_rw [hammingDist, Finset.card_filter]
  calc
    (∑ x ∈ C, ∑ y ∈ C, ∑ i : ι, if x i ≠ y i then 1 else 0)
      = ∑ x ∈ C, ∑ i : ι, ∑ y ∈ C, if x i ≠ y i then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ x ∈ C, ∑ y ∈ C, if x i ≠ y i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : ι, (C.card ^ 2 - ∑ a : α, coordSymbolCount C i a ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ sum_ite_ne_eq_sq_card_sub_sum_coordSymbolCount_sq C i

/-- Cauchy–Schwarz quadratic upper bound in `ℕ` on the sum of ordered pairwise Hamming distances
across a finite code `C : Finset (ι → α)`. -/
theorem card_mul_sum_hammingDist_le
    [Fintype ι] [Fintype α] [DecidableEq α] (C : Finset (ι → α)) :
    Fintype.card α * ∑ x ∈ C, ∑ y ∈ C, hammingDist x y ≤
      Fintype.card ι * (Fintype.card α - 1) * C.card ^ 2 := by
  rw [sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq, Finset.mul_sum]
  calc
    ∑ i : ι, Fintype.card α * (C.card ^ 2 - ∑ a : α, coordSymbolCount C i a ^ 2)
      ≤ ∑ _i : ι, (Fintype.card α - 1) * C.card ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Nat.mul_sub, Nat.sub_one_mul]
        exact Nat.sub_le_sub_left (sq_card_le_card_mul_sum_coordSymbolCount_sq C i) _
    _ = Fintype.card ι * (Fintype.card α - 1) * C.card ^ 2 := by
        simp [mul_assoc]

end PairwiseDistanceSum

/-! ### Nonlinear $q$-ary and binary Plotkin bounds -/

section Plotkin

private lemma minDist_mul_card_mul_sub_one_le_sum_hammingDist {ι α : Type*} [Fintype ι]
    [DecidableEq α] (C : Set (ι → α)) [Fintype C] :
    C.hammingMinDist * C.toFinset.card * (C.toFinset.card - 1) ≤
      ∑ x ∈ C.toFinset, ∑ y ∈ C.toFinset, hammingDist x y := by
  have hrow (x : ι → α) (hx : x ∈ C.toFinset) :
      C.hammingMinDist * (C.toFinset.card - 1) ≤ ∑ y ∈ C.toFinset, hammingDist x y := by
    rw [← Finset.add_sum_erase _ _ hx, hammingDist_self, zero_add]
    have hcard : (C.toFinset.erase x).card = C.toFinset.card - 1 := Finset.card_erase_of_mem hx
    rw [mul_comm, ← hcard, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ ?_
    obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
    exact Set.hammingMinDist_le (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hyC) hyx.symm
  calc
    C.hammingMinDist * C.toFinset.card * (C.toFinset.card - 1)
      = C.toFinset.card • (C.hammingMinDist * (C.toFinset.card - 1)) := by
        rw [smul_eq_mul]
        ring
    _ ≤ ∑ x ∈ C.toFinset, ∑ y ∈ C.toFinset, hammingDist x y :=
        Finset.card_nsmul_le_sum _ _ _ hrow

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- Universal division-free $q$-ary Plotkin inequality for any code `C : Set (ι → α)` over a finite
alphabet `α` and finite coordinate set `ι`. -/
theorem plotkin_mul_le (C : Set (ι → α)) :
    Fintype.card α * C.hammingMinDist * Nat.card C * (Nat.card C - 1) ≤
      Fintype.card ι * (Fintype.card α - 1) * Nat.card C ^ 2 := by
  classical
  have hcard : C.toFinset.card = Nat.card C := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [← hcard]
  calc
    Fintype.card α * C.hammingMinDist * C.toFinset.card * (C.toFinset.card - 1)
      = Fintype.card α * (C.hammingMinDist * C.toFinset.card * (C.toFinset.card - 1)) := by
        ring
    _ ≤ Fintype.card α * ∑ x ∈ C.toFinset, ∑ y ∈ C.toFinset, hammingDist x y :=
        Nat.mul_le_mul_left _ (minDist_mul_card_mul_sub_one_le_sum_hammingDist C)
    _ ≤ Fintype.card ι * (Fintype.card α - 1) * C.toFinset.card ^ 2 :=
        card_mul_sum_hammingDist_le C.toFinset

/-- Cancelled division-free $q$-ary Plotkin inequality linear in `Nat.card C`. -/
theorem plotkin_mul_sub_one_le (C : Set (ι → α)) :
    Fintype.card α * C.hammingMinDist * (Nat.card C - 1) ≤
      Fintype.card ι * (Fintype.card α - 1) * Nat.card C := by
  rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
  · simp [h0]
  have h := plotkin_mul_le C
  have h' : Nat.card C * (Fintype.card α * C.hammingMinDist * (Nat.card C - 1)) ≤
      Nat.card C * (Fintype.card ι * (Fintype.card α - 1) * Nat.card C) := by
    calc
      Nat.card C * (Fintype.card α * C.hammingMinDist * (Nat.card C - 1))
        = Fintype.card α * C.hammingMinDist * Nat.card C * (Nat.card C - 1) := by ring
      _ ≤ Fintype.card ι * (Fintype.card α - 1) * Nat.card C ^ 2 := h
      _ = Nat.card C * (Fintype.card ι * (Fintype.card α - 1) * Nat.card C) := by ring
  exact Nat.le_of_mul_le_mul_left h' hpos

/-- Division-free large-distance $q$-ary Plotkin bound in the regime
`(Fintype.card α - 1) * Fintype.card ι < Fintype.card α * C.hammingMinDist`. -/
theorem plotkin_natCard_mul_sub_le {C : Set (ι → α)}
    (h : (Fintype.card α - 1) * Fintype.card ι < Fintype.card α * C.hammingMinDist) :
    Nat.card C * (Fintype.card α * C.hammingMinDist - (Fintype.card α - 1) * Fintype.card ι) ≤
      Fintype.card α * C.hammingMinDist := by
  rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
  · simp [h0]
  have hlin := plotkin_mul_sub_one_le C
  rw [mul_comm (Fintype.card ι) (Fintype.card α - 1)] at hlin
  set A := Fintype.card α * C.hammingMinDist
  set B := (Fintype.card α - 1) * Fintype.card ι
  set M := Nat.card C
  have hsub : A * (M - 1) = A * M - A := Nat.mul_sub_one A M
  rw [hsub] at hlin
  rw [Nat.mul_sub_left_distrib, mul_comm M A, mul_comm M B]
  omega

/-- Large-distance $q$-ary Plotkin cardinality bound: whenever
`(Fintype.card α - 1) * Fintype.card ι < Fintype.card α * C.hammingMinDist`, the number of
codewords satisfies `Nat.card C ≤ (q * d) / (q * d - (q - 1) * n)`. -/
theorem plotkin_natCard_le {C : Set (ι → α)}
    (h : (Fintype.card α - 1) * Fintype.card ι < Fintype.card α * C.hammingMinDist) :
    Nat.card C ≤
      (Fintype.card α * C.hammingMinDist) /
        (Fintype.card α * C.hammingMinDist - (Fintype.card α - 1) * Fintype.card ι) :=
  (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h)).mpr (plotkin_natCard_mul_sub_le h)

/-- Binary even-cardinality Plotkin sharpening: if `Fintype.card α = 2` and `Nat.card C = 2 * m`
with `1 ≤ m`, then `C.hammingMinDist * (2 * m - 1) ≤ Fintype.card ι * m`. -/
theorem plotkin_binary_even {C : Set (ι → α)} {m : ℕ}
    (hα : Fintype.card α = 2) (hC : Nat.card C = 2 * m) (hm : 1 ≤ m) :
    C.hammingMinDist * (2 * m - 1) ≤ Fintype.card ι * m := by
  have h := plotkin_mul_le C
  rw [hα, hC] at h
  have h' : 4 * m * (C.hammingMinDist * (2 * m - 1)) ≤ 4 * m * (Fintype.card ι * m) := by
    calc
      4 * m * (C.hammingMinDist * (2 * m - 1))
        = 2 * C.hammingMinDist * (2 * m) * (2 * m - 1) := by ring
      _ ≤ Fintype.card ι * (2 - 1) * (2 * m) ^ 2 := h
      _ = 4 * m * (Fintype.card ι * m) := by ring
  exact Nat.le_of_mul_le_mul_left h' (by omega)

/-- Binary odd-cardinality Plotkin sharpening: if `Fintype.card α = 2` and
`Nat.card C = 2 * m + 1` with `1 ≤ m`, then
`C.hammingMinDist * (2 * m + 1) ≤ Fintype.card ι * (m + 1)`. -/
theorem plotkin_binary_odd {C : Set (ι → α)} {m : ℕ}
    (hα : Fintype.card α = 2) (hC : Nat.card C = 2 * m + 1) (hm : 1 ≤ m) :
    C.hammingMinDist * (2 * m + 1) ≤ Fintype.card ι * (m + 1) := by
  classical
  have huniv_card : (Finset.univ : Finset α).card = 2 := by simpa using hα
  obtain ⟨a₀, a₁, ha, huniv_eq⟩ := Finset.card_eq_two.mp huniv_card
  have hcard : C.toFinset.card = 2 * m + 1 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hC]
  have hcoord (i : ι) :
      C.toFinset.card ^ 2 - ∑ a : α, coordSymbolCount C.toFinset i a ^ 2 ≤
        2 * m * (m + 1) := by
    have hsum_pair : coordSymbolCount C.toFinset i a₀ + coordSymbolCount C.toFinset i a₁ =
        2 * m + 1 := by
      have hs := sum_coordSymbolCount C.toFinset i
      rw [huniv_eq, Finset.sum_pair ha, hcard] at hs
      exact hs
    have hsq_pair : ∑ a : α, coordSymbolCount C.toFinset i a ^ 2 =
        coordSymbolCount C.toFinset i a₀ ^ 2 + coordSymbolCount C.toFinset i a₁ ^ 2 := by
      rw [huniv_eq, Finset.sum_pair ha]
    set u := coordSymbolCount C.toFinset i a₀
    set v := coordSymbolCount C.toFinset i a₁
    rw [hcard, hsq_pair, ← hsum_pair]
    have hdiff_ne : (u : ℤ) - (v : ℤ) ≠ 0 := by omega
    have hsq_pos : (1 : ℤ) ≤ ((u : ℤ) - (v : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt <;> nlinarith
    have h4 : 4 * (u : ℤ) * (v : ℤ) ≤ 4 * (m : ℤ) * ((m : ℤ) + 1) := by
      have hsumZ : (u : ℤ) + (v : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hsum_pair
      nlinarith
    have h2 : 2 * u * v ≤ 2 * m * (m + 1) := by
      have h2Z : ((2 * u * v : ℕ) : ℤ) ≤ ((2 * m * (m + 1) : ℕ) : ℤ) := by
        push_cast
        linarith
      exact Int.ofNat_le.mp h2Z
    have hexp : (u + v) ^ 2 - (u ^ 2 + v ^ 2) = 2 * u * v := by
      have : (u + v) ^ 2 = (u ^ 2 + v ^ 2) + 2 * u * v := by ring
      omega
    exact hexp.trans_le h2
  have hupper : ∑ x ∈ C.toFinset, ∑ y ∈ C.toFinset, hammingDist x y ≤
      Fintype.card ι * (2 * m * (m + 1)) := by
    rw [sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq]
    calc
      ∑ i : ι, (C.toFinset.card ^ 2 - ∑ a : α, coordSymbolCount C.toFinset i a ^ 2)
        ≤ ∑ _i : ι, 2 * m * (m + 1) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = Fintype.card ι * (2 * m * (m + 1)) := by simp
  have hlower := minDist_mul_card_mul_sub_one_le_sum_hammingDist C
  rw [hcard] at hlower
  have hcomb : 2 * m * (C.hammingMinDist * (2 * m + 1)) ≤ 2 * m * (Fintype.card ι * (m + 1)) := by
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub] at hlower
    calc
      2 * m * (C.hammingMinDist * (2 * m + 1))
        = C.hammingMinDist * (2 * m + 1) * (2 * m) := by ring
      _ ≤ ∑ x ∈ C.toFinset, ∑ y ∈ C.toFinset, hammingDist x y := hlower
      _ ≤ Fintype.card ι * (2 * m * (m + 1)) := hupper
      _ = 2 * m * (Fintype.card ι * (m + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- Unified binary Plotkin bound: whenever `Fintype.card α = 2` and
`Fintype.card ι < 2 * C.hammingMinDist`, the code size satisfies
`Nat.card C ≤ 2 * (C.hammingMinDist / (2 * C.hammingMinDist - Fintype.card ι))`. -/
theorem plotkin_binary_natCard_le {C : Set (ι → α)}
    (hα : Fintype.card α = 2) (hd : Fintype.card ι < 2 * C.hammingMinDist) :
    Nat.card C ≤ 2 * (C.hammingMinDist / (2 * C.hammingMinDist - Fintype.card ι)) := by
  have hM2 : 2 ≤ Nat.card C := by
    by_contra hlt
    have hsub : C.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have hcard2 : 2 ≤ Nat.card C := by
        have hinj : Function.Injective (fun b : Bool ↦ if b then (⟨x, hx⟩ : C) else ⟨y, hy⟩) := by
          intro b₁ b₂ hb
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd (by simpa using congrArg Subtype.val hb) (Ne.symm hxy)
          · exact absurd (by simpa using congrArg Subtype.val hb) hxy
          · rfl
        simpa using Nat.card_le_card_of_injective _ hinj
      omega
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub] at hd
    omega
  set m := Nat.card C / 2
  have hm : 1 ≤ m := by omega
  have hdiv_mod := Nat.div_add_mod (Nat.card C) 2
  have hmod : Nat.card C % 2 = 0 ∨ Nat.card C % 2 = 1 := by omega
  rcases hmod with heven | hodd
  · have hC : Nat.card C = 2 * m := by omega
    have hev := plotkin_binary_even hα hC hm
    have hmul : m * (2 * C.hammingMinDist - Fintype.card ι) ≤ C.hammingMinDist := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : C.hammingMinDist * (2 * m - 1) + C.hammingMinDist =
          m * (2 * C.hammingMinDist) := by
        calc
          C.hammingMinDist * (2 * m - 1) + C.hammingMinDist
            = C.hammingMinDist * (2 * m - 1 + 1) := by ring
          _ = C.hammingMinDist * (2 * m) := by rw [Nat.sub_add_cancel (by omega)]
          _ = m * (2 * C.hammingMinDist) := by ring
      have h2 : Fintype.card ι * m = m * Fintype.card ι := mul_comm _ _
      omega
    have hm_le := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hd)).mpr hmul
    omega
  · have hC : Nat.card C = 2 * m + 1 := by omega
    have hod := plotkin_binary_odd hα hC hm
    have hmul : (m + 1) * (2 * C.hammingMinDist - Fintype.card ι) ≤ C.hammingMinDist := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : C.hammingMinDist * (2 * m + 1) = 2 * m * C.hammingMinDist + C.hammingMinDist := by
        ring
      have h2 : (m + 1) * (2 * C.hammingMinDist) =
          2 * m * C.hammingMinDist + 2 * C.hammingMinDist := by
        ring
      have h3 : Fintype.card ι * (m + 1) = (m + 1) * Fintype.card ι := mul_comm _ _
      omega
    have hm1_le := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hd)).mpr hmul
    omega

end Plotkin

/-! ### Residual codes and the Griesmer length bound -/

section ZeroCoords

variable {ι α : Type*} [Zero α]

/-- The set of coordinates at which a word `c : ι → α` vanishes. -/
def zeroCoords (c : ι → α) : Set ι :=
  {i | c i = 0}

/-- `zeroCoords c` is the vanishing locus `{i | c i = 0}`. -/
theorem zeroCoords_def (c : ι → α) : zeroCoords c = {i | c i = 0} := (rfl)

/-- Membership criterion for `zeroCoords c`: `i ∈ zeroCoords c` if and only if `c i = 0`. -/
@[simp, grind =]
theorem mem_zeroCoords {c : ι → α} {i : ι} : i ∈ zeroCoords c ↔ c i = 0 := Iff.rfl

/-- Decidable equality on the alphabet gives decidable membership in `zeroCoords c`, allowing
`Fintype ↥(zeroCoords c)` to synthesize automatically on finite coordinate sets. -/
instance instDecidableMemZeroCoords [DecidableEq α] (c : ι → α) (i : ι) :
    Decidable (i ∈ zeroCoords c) :=
  decidable_of_iff (c i = 0) mem_zeroCoords.symm

/-- `zeroCoords c` is the complement of `Function.support c`. -/
theorem zeroCoords_eq_compl_support (c : ι → α) :
    zeroCoords c = (Function.support c)ᶜ := by
  ext i
  simp [Function.mem_support]

/-- The complement of `zeroCoords c` is `Function.support c`. -/
@[simp, grind =]
theorem compl_zeroCoords (c : ι → α) :
    (zeroCoords c)ᶜ = Function.support c := by
  rw [zeroCoords_eq_compl_support, compl_compl]

/-- The zero word vanishes on every coordinate: `zeroCoords 0 = Set.univ`. -/
@[simp, grind =]
theorem zeroCoords_zero : zeroCoords (0 : ι → α) = Set.univ := by
  ext i
  simp

/-- On a finite coordinate set, the number of zero coordinates of `c` equals
`Fintype.card ι - hammingNorm c`. -/
theorem card_zeroCoords [Fintype ι] [DecidableEq α] (c : ι → α) :
    Fintype.card ↥(zeroCoords c) = Fintype.card ι - hammingNorm c := by
  have hcompl : Fintype.card ↥(zeroCoords c)ᶜ = hammingNorm c := by
    rw [hammingNorm_eq_ncard_support, ← compl_zeroCoords, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
  have hsum : Fintype.card ↥(zeroCoords c) + Fintype.card ↥(zeroCoords c)ᶜ = Fintype.card ι := by
    rw [Fintype.card_compl_set]
    have := set_fintype_card_le_univ (zeroCoords c)
    omega
  omega

end ZeroCoords

section ResidualCodeDefs

variable {F ι : Type*} [Field F]

/-- The residual code of a linear code `C : LinearCode F ι` with respect to `c : ι → F`, obtained
by puncturing `C` to retain the zero coordinates `zeroCoords c`. -/
noncomputable def residualCode (C : LinearCode F ι) (c : ι → F) :
    LinearCode F ↥(zeroCoords c) :=
  puncture C (zeroCoords c)

/-- `residualCode C c` is `puncture C (zeroCoords c)`. -/
theorem residualCode_def (C : LinearCode F ι) (c : ι → F) :
    residualCode C c = puncture C (zeroCoords c) := (rfl)

/-- A word belongs to `residualCode C c` if and only if it is the restriction to `zeroCoords c` of
some codeword in `C`. -/
@[simp, grind =]
theorem mem_residualCode {C : LinearCode F ι} {c : ι → F} {y : ↥(zeroCoords c) → F} :
    y ∈ residualCode C c ↔ ∃ x ∈ C, ∀ j : ↥(zeroCoords c), x j = y j := by
  rw [residualCode_def, mem_puncture]

/-- The residual code of the zero code `⊥` with respect to any word is `⊥`. -/
@[simp, grind =]
theorem residualCode_bot (c : ι → F) :
    residualCode (⊥ : LinearCode F ι) c = ⊥ := by
  rw [residualCode_def, puncture_bot]

/-- The residual code of the full ambient space `⊤` with respect to any word is `⊤`. -/
@[simp, grind =]
theorem residualCode_top (c : ι → F) :
    residualCode (⊤ : LinearCode F ι) c = ⊤ := by
  rw [residualCode_def, puncture_top]

end ResidualCodeDefs

section GriesmerBoundFunction

/-- The Griesmer length function `g_q(k, d) = ∑_{j = 0}^{k - 1} ⌈d / q^j⌉`, expressed in `ℕ` via
`(d + q ^ j - 1) / q ^ j`. -/
def griesmerBound (q k d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (d + q ^ j - 1) / q ^ j

/-- `griesmerBound q k d` is the sum of `(d + q ^ j - 1) / q ^ j` over `j ∈ Finset.range k`. -/
theorem griesmerBound_def (q k d : ℕ) :
    griesmerBound q k d = ∑ j ∈ Finset.range k, (d + q ^ j - 1) / q ^ j := (rfl)

/-- For dimension `k = 0`, the Griesmer bound function vanishes: `griesmerBound q 0 d = 0`. -/
@[simp, grind =]
theorem griesmerBound_zero_middle (q d : ℕ) : griesmerBound q 0 d = 0 := by
  simp [griesmerBound_def]

/-- For distance `d = 0`, the Griesmer bound function vanishes: `griesmerBound q k 0 = 0`. -/
@[simp, grind =]
theorem griesmerBound_zero_right (q k : ℕ) : griesmerBound q k 0 = 0 := by
  rw [griesmerBound_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (q ^ j) with h0 | hpos
  · simp [h0]
  · simp only [zero_add]
    exact Nat.div_eq_of_lt (by omega)

/-- For dimension `k = 1`, the Griesmer bound function equals `d`: `griesmerBound q 1 d = d`. -/
@[simp, grind =]
theorem griesmerBound_one_middle (q d : ℕ) : griesmerBound q 1 d = d := by
  simp [griesmerBound_def]

private lemma ceilDiv_le_iff {n k m : ℕ} (hk : 0 < k) :
    (n + k - 1) / k ≤ m ↔ n ≤ m * k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (by omega : k - 1 < k)]
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
    omega

private lemma ceilDiv_ceilDiv {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((d + a - 1) / a + b - 1) / b = (d + a * b - 1) / (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  apply le_antisymm
  · rw [ceilDiv_le_iff hb, ceilDiv_le_iff ha, mul_assoc, mul_comm b a, ← ceilDiv_le_iff hab]
  · rw [ceilDiv_le_iff hab, ← mul_comm b a, ← mul_assoc, ← ceilDiv_le_iff ha, ← ceilDiv_le_iff hb]

/-- One-step recursion for the Griesmer bound when `1 ≤ q`:
`griesmerBound q (k + 1) d = d + griesmerBound q k ((d + q - 1) / q)`. -/
theorem griesmerBound_succ {q : ℕ} (hq : 1 ≤ q) (k d : ℕ) :
    griesmerBound q (k + 1) d = d + griesmerBound q k ((d + q - 1) / q) := by
  rw [griesmerBound_def, griesmerBound_def, Finset.sum_range_succ']
  have h0 : (d + q ^ 0 - 1) / q ^ 0 = d := by simp
  rw [h0, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', ← ceilDiv_ceilDiv hq (Nat.pow_pos hq)]

/-- `griesmerBound q k d` is monotone in the dimension parameter `k`. -/
theorem griesmerBound_mono_middle {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q d : ℕ) :
    griesmerBound q k₁ d ≤ griesmerBound q k₂ d := by
  rw [griesmerBound_def, griesmerBound_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)

/-- `griesmerBound q k d` is monotone in the minimum-distance parameter `d`. -/
theorem griesmerBound_mono_right {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (q k : ℕ) :
    griesmerBound q k d₁ ≤ griesmerBound q k d₂ := by
  rw [griesmerBound_def, griesmerBound_def]
  refine Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right ?_
  omega

end GriesmerBoundFunction

section GriesmerTheorem

variable {F : Type*} {ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- For a codeword `c` attaining the minimum distance of `C`, the residual coordinate set
`zeroCoords c` has cardinality `Fintype.card ι - (C : Set (ι → F)).hammingMinDist`. -/
theorem card_zeroCoords_of_hammingNorm_eq {C : LinearCode F ι} {c : ι → F}
    (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    Fintype.card ↥(zeroCoords c) = Fintype.card ι - (C : Set (ι → F)).hammingMinDist := by
  rw [card_zeroCoords, hcw]

private lemma inf_pi_zeroCoords_eq_span_singleton {C : LinearCode F ι} {c : ι → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    ((C : Submodule F (ι → F)) ⊓
      Submodule.pi (zeroCoords c)ᶜᶜ fun _ ↦ (⊥ : Submodule F F)) =
      Submodule.span F {c} := by
  apply le_antisymm
  · intro x ⟨hxC, hx0⟩
    rw [Submodule.mem_span_singleton]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
    refine ⟨x i₀ * (c i₀)⁻¹, ?_⟩
    set z : ι → F := x - (x i₀ * (c i₀)⁻¹) • c
    have hz_eq_zero : z = 0 := by
      by_contra hz0
      have hzC : z ∈ C := C.sub_mem hxC (C.smul_mem _ hc)
      have hmin : hammingNorm c ≤ hammingNorm z := by
        rw [hcw]
        exact Set.hammingMinDist_le_hammingNorm C.zero_mem hzC hz0
      have hsub : Function.support z ⊆ Function.support c := by
        intro i hi
        by_contra hci
        have hci0 : c i = 0 := Function.notMem_support.mp hci
        have hxi0 : x i = 0 := by
          have hmem : i ∈ (zeroCoords c)ᶜᶜ := by simp [hci0]
          simpa using Submodule.mem_pi.mp hx0 i hmem
        exact hi (by simp [z, hxi0, hci0])
      have hi₀_not : i₀ ∉ Function.support z := by
        simp [z, mul_assoc, inv_mul_cancel₀ hi₀]
      have hssub : Function.support z ⊂ Function.support c :=
        Set.ssubset_iff_of_subset hsub |>.mpr ⟨i₀, hi₀, hi₀_not⟩
      have hlt : hammingNorm z < hammingNorm c := by
        rw [hammingNorm_eq_ncard_support, hammingNorm_eq_ncard_support]
        exact Set.ncard_lt_ncard hssub (Set.toFinite _)
      omega
    exact (sub_eq_zero.mp hz_eq_zero).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨hc, Submodule.mem_pi.mpr fun i hi ↦ ?_⟩
    rw [compl_compl, mem_zeroCoords] at hi
    exact (Submodule.mem_bot F).mpr hi

/-- Puncturing a linear code `C` to the zero coordinates of a nonzero minimum-weight codeword `c`
reduces dimension by `1` in additive form:
`Module.finrank F (residualCode C c) + 1 = Module.finrank F C`. -/
theorem finrank_residualCode_add_one {C : LinearCode F ι} {c : ι → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    Module.finrank F (residualCode C c) + 1 = Module.finrank F C := by
  have hrn := finrank_puncture_add_finrank_shorten_compl C (zeroCoords c)
  rw [← residualCode_def, finrank_shorten_eq,
    inf_pi_zeroCoords_eq_span_singleton hc hc0 hcw, finrank_span_singleton hc0] at hrn
  exact hrn

/-- Puncturing a linear code `C` to the zero coordinates of a nonzero minimum-weight codeword `c`
gives a residual code of dimension `Module.finrank F C - 1`. -/
theorem finrank_residualCode {C : LinearCode F ι} {c : ι → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    Module.finrank F (residualCode C c) = Module.finrank F C - 1 := by
  have h := finrank_residualCode_add_one hc hc0 hcw
  omega

/-- Over a finite field `F`, every nonzero word `y ∈ residualCode C c` with respect to a nonzero
minimum-weight codeword `c ∈ C` satisfies
`(C : Set (ι → F)).hammingMinDist ≤ Fintype.card F * hammingNorm y`. -/
theorem hammingMinDist_le_card_mul_hammingNorm_of_mem_residualCode [Fintype F]
    {C : LinearCode F ι} {c : ι → F} {y : ↥(zeroCoords c) → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist)
    (hy : y ∈ residualCode C c) (hy0 : y ≠ 0) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card F * hammingNorm y := by
  obtain ⟨x, hx, hxy⟩ := mem_residualCode.mp hy
  set d := (C : Set (ι → F)).hammingMinDist
  have hdom_eq (a : F) : (zeroCoords c).domRestrict (x - a • c) = y := by
    funext j
    have hcj : c j.val = 0 := j.property
    simp [Set.domRestrict, hxy j, hcj]
  have hweight_bound (a : F) :
      d ≤ hammingNorm y +
        ∑ j : ↥(zeroCoords c)ᶜ, if x j.val - a * c j.val ≠ 0 then 1 else 0 := by
    have hxac_mem : x - a • c ∈ C := C.sub_mem hx (C.smul_mem a hc)
    have hxac_ne : x - a • c ≠ 0 := by
      intro hzero
      apply hy0
      rw [← hdom_eq a, hzero]
      rfl
    calc
      d ≤ hammingNorm (x - a • c) := Set.hammingMinDist_le_hammingNorm C.zero_mem hxac_mem hxac_ne
      _ = hammingNorm ((zeroCoords c).domRestrict (x - a • c)) +
            hammingNorm ((zeroCoords c)ᶜ.domRestrict (x - a • c)) :=
          hammingNorm_eq_domRestrict_add_domRestrict_compl (zeroCoords c) (x - a • c)
      _ = hammingNorm y +
            ∑ j : ↥(zeroCoords c)ᶜ, if x j.val - a * c j.val ≠ 0 then 1 else 0 := by
          rw [hdom_eq a]
          congr 1
          rw [hammingNorm, Finset.card_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : x j.val - a * c j.val = 0 <;> simp [Set.domRestrict, hj]
  have hsum : Fintype.card F * d ≤
      Fintype.card F * hammingNorm y + d * (Fintype.card F - 1) := by
    calc
      Fintype.card F * d = ∑ _a : F, d := by simp
      _ ≤ ∑ a : F,
            (hammingNorm y +
              ∑ j : ↥(zeroCoords c)ᶜ, if x j.val - a * c j.val ≠ 0 then 1 else 0) :=
          Finset.sum_le_sum fun a _ ↦ hweight_bound a
      _ = Fintype.card F * hammingNorm y +
            ∑ j : ↥(zeroCoords c)ᶜ, ∑ a : F, if x j.val - a * c j.val ≠ 0 then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp
      _ = Fintype.card F * hammingNorm y + d * (Fintype.card F - 1) := by
          congr 1
          have hfiber (j : ↥(zeroCoords c)ᶜ) :
              (∑ a : F, if x j.val - a * c j.val ≠ 0 then 1 else 0) = Fintype.card F - 1 := by
            have hcj : c j.val ≠ 0 := by
              simpa [mem_zeroCoords] using j.property
            have hiff (a : F) : x j.val - a * c j.val = 0 ↔ a = x j.val * (c j.val)⁻¹ := by
              rw [sub_eq_zero]
              constructor
              · intro h
                calc
                  a = a * (c j.val * (c j.val)⁻¹) := by rw [mul_inv_cancel₀ hcj, mul_one]
                  _ = (a * c j.val) * (c j.val)⁻¹ := by ring
                  _ = x j.val * (c j.val)⁻¹ := by rw [← h]
              · intro h
                rw [h, mul_assoc, inv_mul_cancel₀ hcj, mul_one]
            have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
              (fun a : F ↦ x j.val - a * c j.val = 0)
            have hfilter_eq : (Finset.univ.filter fun a : F ↦ x j.val - a * c j.val = 0) =
                {x j.val * (c j.val)⁻¹} := by
              ext a
              simp [hiff]
            have hone : (Finset.univ.filter fun a : F ↦ x j.val - a * c j.val = 0).card = 1 := by
              rw [hfilter_eq, Finset.card_singleton]
            rw [Finset.card_univ, hone] at hpart
            have hnot : (∑ a : F, if x j.val - a * c j.val ≠ 0 then 1 else 0) =
                (Finset.univ.filter fun a : F ↦ ¬(x j.val - a * c j.val = 0)).card := by
              rw [Finset.card_filter]
            rw [hnot]
            omega
          simp_rw [hfiber]
          have hcard_compl : Fintype.card ↥(zeroCoords c)ᶜ = d := by
            rw [← hcw, hammingNorm_eq_ncard_support, ← compl_zeroCoords,
              Set.ncard_eq_toFinset_card', Set.toFinset_card]
          simp [hcard_compl]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hd_pos : 1 ≤ d := by
    rw [← hcw]
    exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc0)
  have hd_mul : d * (Fintype.card F - 1) + d = Fintype.card F * d := by
    calc
      d * (Fintype.card F - 1) + d = d * (Fintype.card F - 1 + 1) := by ring
      _ = d * Fintype.card F := by rw [Nat.sub_add_cancel hq]
      _ = Fintype.card F * d := mul_comm _ _
  omega

/-- Ceiling-division weight lower bound for every nonzero word `y ∈ residualCode C c`:
`⌈d / q⌉ ≤ hammingNorm y`. -/
theorem ceilDiv_hammingMinDist_le_hammingNorm_of_mem_residualCode [Fintype F]
    {C : LinearCode F ι} {c : ι → F} {y : ↥(zeroCoords c) → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist)
    (hy : y ∈ residualCode C c) (hy0 : y ≠ 0) :
    ((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F ≤ hammingNorm y := by
  rw [ceilDiv_le_iff Fintype.card_pos, mul_comm]
  exact hammingMinDist_le_card_mul_hammingNorm_of_mem_residualCode hc hc0 hcw hy hy0

/-- When `2 ≤ Module.finrank F C`, the residual code `residualCode C c` with respect to a nonzero
minimum-weight codeword `c ∈ C` is nonzero and has minimum distance at least `⌈d / q⌉`. -/
theorem ceilDiv_hammingMinDist_le_hammingMinDist_residualCode [Fintype F]
    {C : LinearCode F ι} {c : ι → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) (hcw : hammingNorm c = (C : Set (ι → F)).hammingMinDist)
    (hk : 2 ≤ Module.finrank F C) :
    ((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F ≤
      (residualCode C c : Set (↥(zeroCoords c) → F)).hammingMinDist := by
  have hdim := finrank_residualCode hc hc0 hcw
  have hpos : 0 < Module.finrank F (residualCode C c) := by omega
  have hne_bot : (residualCode C c).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hbot' : residualCode C c = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hbot', finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨y, hy, hy0, hyw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_bot
  rw [Submodule.coe_toAddSubgroup] at hyw
  rw [← hyw]
  exact ceilDiv_hammingMinDist_le_hammingNorm_of_mem_residualCode hc hc0 hcw hy hy0

end GriesmerTheorem

section GriesmerBoundUniversal

universe u v

/-- **The Griesmer Bound**: every nonzero linear code `C : LinearCode F ι` over a finite field `F`
satisfies `griesmerBound (Fintype.card F) (Module.finrank F C) d ≤ Fintype.card ι`. -/
theorem griesmerBound_le_card {F : Type u} {ι : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι := by
  suffices ∀ (k : ℕ) {κ : Type v} [Fintype κ] (D : LinearCode F κ),
      D ≠ ⊥ → Module.finrank F D = k →
      griesmerBound (Fintype.card F) k (D : Set (κ → F)).hammingMinDist ≤ Fintype.card κ from
    this (Module.finrank F C) C hC rfl
  intro k
  induction k with
  | zero =>
    intro κ _ D hD hk0
    exact absurd (Submodule.finrank_eq_zero.mp hk0) hD
  | succ k ih =>
    intro κ _ D hD hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [griesmerBound_one_middle]
      exact Set.hammingMinDist_le_card
    · have hD_add : D.toAddSubgroup ≠ ⊥ := fun h ↦ hD (Submodule.toAddSubgroup_injective h)
      obtain ⟨c, hc, hc0, hcw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hD_add
      rw [Submodule.coe_toAddSubgroup] at hcw
      have hk2 : 2 ≤ Module.finrank F D := by omega
      have hdimR : Module.finrank F (residualCode D c) = k := by
        have h := finrank_residualCode hc hc0 hcw
        omega
      have hR_ne : residualCode D c ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdimR
        omega
      have hdR := ceilDiv_hammingMinDist_le_hammingMinDist_residualCode hc hc0 hcw hk2
      have hcardZ := card_zeroCoords_of_hammingNorm_eq hcw
      have hd_le_n : (D : Set (κ → F)).hammingMinDist ≤ Fintype.card κ :=
        Set.hammingMinDist_le_card
      calc
        griesmerBound (Fintype.card F) (k + 1) (D : Set (κ → F)).hammingMinDist
          = (D : Set (κ → F)).hammingMinDist +
              griesmerBound (Fintype.card F) k
                (((D : Set (κ → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F) :=
            griesmerBound_succ Fintype.card_pos k _
        _ ≤ (D : Set (κ → F)).hammingMinDist +
              griesmerBound (Fintype.card F) k
                (residualCode D c : Set (↥(zeroCoords c) → F)).hammingMinDist :=
            Nat.add_le_add_left (griesmerBound_mono_right hdR _ _) _
        _ ≤ (D : Set (κ → F)).hammingMinDist + Fintype.card ↥(zeroCoords c) :=
            Nat.add_le_add_left (ih (residualCode D c) hR_ne hdimR) _
        _ = Fintype.card κ := by
            rw [hcardZ]
            omega

end GriesmerBoundUniversal

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

private lemma finrank_repetitionCode_eq_one {F ι : Type*} [DivisionRing F] [Nonempty ι] :
    Module.finrank F (repetitionCode F ι) = 1 := by
  have hspan : repetitionCode F ι = Submodule.span F {Function.const ι (1 : F)} := by
    ext x
    rw [mem_repetitionCode, Submodule.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
    · rw [← ha]
      ext i
      simp
    · rw [← ha]
      ext i
      simp
  have hne : Function.const ι (1 : F) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h
    exact one_ne_zero (congrFun h i₀)
  rw [hspan, finrank_span_singleton hne]

/-- Every positive-length repetition code `repetitionCode F ι` (`[Nonempty ι]`) over a finite field
is nonzero and attains the Griesmer bound `griesmerBound_le_card` with exact equality. -/
theorem griesmerBound_repetitionCode (F ι : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Nonempty ι] :
    repetitionCode F ι ≠ ⊥ ∧
      griesmerBound (Fintype.card F) (Module.finrank F (repetitionCode F ι))
        (repetitionCode F ι : Set (ι → F)).hammingMinDist = Fintype.card ι := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hdim := finrank_repetitionCode_eq_one (F := F) (ι := ι)
    rw [hbot, finrank_bot] at hdim
    exact Nat.zero_ne_one hdim
  · rw [finrank_repetitionCode_eq_one, hammingMinDist_repetitionCode, griesmerBound_one_middle]

/-- The ternary `[4, 2, 3]_3` `tetracode` attains the Griesmer bound `griesmerBound 3 2 3 = 4`
with exact equality. -/
theorem griesmerBound_tetracode :
    tetracode ≠ ⊥ ∧
      griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) tetracode)
        (tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist = Fintype.card (Fin 4) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hdim := finrank_tetracode
    rw [hbot, finrank_bot] at hdim
    omega
  · rw [finrank_tetracode, hammingMinDist_tetracode, ZMod.card, Fintype.card_fin]
    simp [griesmerBound_def, Finset.sum_range_succ]

/-- The ternary `[4, 2, 3]_3` `tetracode` satisfies the active large-distance Plotkin hypothesis
`(q - 1) * n < q * d` (`8 < 9`) and attains the $q$-ary Plotkin bound `plotkin_natCard_le` with
exact equality `Nat.card tetracode = 9`. -/
theorem plotkin_tetracode_eq :
    (Fintype.card (ZMod 3) - 1) * Fintype.card (Fin 4) <
        Fintype.card (ZMod 3) * (tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist ∧
      Nat.card (tetracode : Set (Fin 4 → ZMod 3)) =
        (Fintype.card (ZMod 3) * (tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist) /
          (Fintype.card (ZMod 3) * (tetracode : Set (Fin 4 → ZMod 3)).hammingMinDist -
            (Fintype.card (ZMod 3) - 1) * Fintype.card (Fin 4)) := by
  rw [hammingMinDist_tetracode, SetLike.coe_sort_coe, natCard_tetracode, ZMod.card,
    Fintype.card_fin]
  norm_num

/-- The binary repetition code `repetitionCode (ZMod 2) (Fin 3)` satisfies the active binary
Plotkin hypothesis `n < 2 * d` (`3 < 6`) and attains the unified binary Plotkin bound
`plotkin_binary_natCard_le` with exact equality `Nat.card = 2`. -/
theorem plotkin_binary_repetitionCode_fin_three :
    Fintype.card (ZMod 2) = 2 ∧
      Fintype.card (Fin 3) <
        2 * (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist ∧
      Nat.card (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) =
        2 * ((repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist /
          (2 * (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist -
            Fintype.card (Fin 3))) := by
  rw [hammingMinDist_repetitionCode, SetLike.coe_sort_coe, natCard_repetitionCode,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  norm_num

end Witnesses

end TauCeti
