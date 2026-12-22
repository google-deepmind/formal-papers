module

public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Trinomial Coefficients, Trinomial Expansions, and Triangle Triples

This module develops elementary trinomial coefficients `PaperLib.Nat.trinomial`, the trinomial
expansion over arbitrary commutative semirings, the triangle-and-parity predicate
`PaperLib.IsTriangleTriple`, the associated symmetric triangle trinomial coefficient
`PaperLib.Nat.triangleCoeff`, and the Clebsch--Gordan factorial-binomial rearrangement formulas,
all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.trinomial`: elementary trinomial coefficient
  `n.choose α * (n - α).choose β`.
- `PaperLib.IsTriangleTriple`, `PaperLib.instDecidableIsTriangleTriple`: parity-and-triangle
  admissibility predicate on triples `(l, m, n) : ℕ × ℕ × ℕ` and its decidability instance.
- `PaperLib.Nat.triangleCoeff`: symmetric triangle trinomial coefficient defined via
  `PaperLib.Nat.trinomial` on triangle triples and `0` otherwise.

## Main results

- `PaperLib.Nat.trinomial_def`, `PaperLib.Nat.trinomial_zero_left`,
  `PaperLib.Nat.trinomial_zero_right`, `PaperLib.Nat.trinomial_zero_top`,
  `PaperLib.Nat.trinomial_self_sub`, `PaperLib.Nat.trinomial_sub_self`,
  `PaperLib.Nat.trinomial_eq_zero_of_lt`, `PaperLib.Nat.trinomial_pos_of_le`,
  `PaperLib.Nat.trinomial_eq_zero_iff`, `PaperLib.Nat.trinomial_pos_iff`,
  `PaperLib.Nat.trinomial_eq_multinomial`, `PaperLib.Nat.trinomial_comm`,
  `PaperLib.Nat.trinomial_symm_sub`, `PaperLib.Nat.trinomial_symm_sub_left`,
  `PaperLib.Nat.trinomial_mul_factorial_eq_factorial`,
  `PaperLib.Nat.trinomial_eq_factorial_div`: trinomial coefficients, boundary evaluations, $S_3$
  symmetry, factorial identities, and the bridge to Mathlib's `Nat.multinomial`.
- `PaperLib.add_add_pow_eq_sum_trinomial`: trinomial expansion of `(a + b + c) ^ n` over any
  commutative semiring.
- `PaperLib.isTriangleTriple_iff`, `PaperLib.isTriangleTriple_iff_exists_add`,
  `PaperLib.IsTriangleTriple.symm_lm`, `PaperLib.IsTriangleTriple.symm_mn`,
  `PaperLib.IsTriangleTriple.symm_ln`, `PaperLib.isTriangleTriple_two_two_two`,
  `PaperLib.not_isTriangleTriple_one_two_four`: parity-and-triangle admissibility characterization,
  $S_3$ closure, and explicit witnesses.
- `PaperLib.Nat.triangleCoeff_def`, `PaperLib.Nat.triangleCoeff_of_isTriangleTriple`,
  `PaperLib.Nat.triangleCoeff_of_not_isTriangleTriple`,
  `PaperLib.Nat.triangleCoeff_eq_multinomial`, `PaperLib.Nat.triangleCoeff_comm_lm`,
  `PaperLib.Nat.triangleCoeff_comm_mn`, `PaperLib.Nat.triangleCoeff_comm_ln`,
  `PaperLib.Nat.triangleCoeff_pos_of_isTriangleTriple`,
  `PaperLib.Nat.triangleCoeff_pos_iff`, `PaperLib.Nat.triangleCoeff_eq_zero_iff`,
  `PaperLib.Nat.triangleCoeff_mul_factorial`, `PaperLib.Nat.triangleCoeff_eq_factorial_div`:
  triangle trinomial coefficients and their $S_3$ and factorial API.
- `PaperLib.Nat.choose_mul_choose_mul_choose_eq_choose_mul_triangleCoeff`,
  `PaperLib.Nat.cast_choose_mul_choose_mul_choose_eq_choose_mul_triangleCoeff`,
  `PaperLib.Nat.cast_choose_mul_choose_eq_choose_mul_triangleCoeff_div`: Clebsch--Gordan binomial
  rearrangements over `ℕ`, arbitrary nonassociative semirings, and characteristic-zero division
  rings.

## References

- Louis Comtet (1974), *Advanced Combinatorics*, Springer, doi:10.1007/978-94-010-2196-8.
- Richard P. Stanley (2011), *Enumerative Combinatorics*, Cambridge University Press,
  doi:10.1017/cbo9781139058520.
- Zhi-Wei Sun (2014), *Congruences involving generalized central trinomial coefficients*,
  Science China Mathematics 57(7), 1375–1400, doi:10.1007/s11425-014-4809-z.
- S. Ole Warnaar (1997), *The Andrews-Gordon Identities and $q$-Multinomial Coefficients*,
  Communications in Mathematical Physics 184(1), 203–232, doi:10.1007/s002200050058.
- Charalambos A. Charalambides (2018), *Enumerative Combinatorics*, Chapman and Hall/CRC,
  doi:10.1201/9781315273112.
* Jishe Feng, *Matrices about the lattice paths*, arXiv:1609.06976 (2016) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Nat

namespace PaperLib

/-! ### Trinomial coefficients -/

namespace Nat

/-- The trinomial coefficient $\binom{n}{\alpha, \beta, n - \alpha - \beta}$, defined by
`n.choose α * (n - α).choose β`. It equals $n! / (\alpha!\, \beta!\, (n - \alpha - \beta)!)$
whenever $\alpha + \beta \le n$, and vanishes whenever $n < \alpha + \beta$. -/
@[expose] def trinomial (n α β : ℕ) : ℕ :=
  n.choose α * (n - α).choose β

/-- Unfolding identity for `PaperLib.Nat.trinomial`. -/
theorem trinomial_def (n α β : ℕ) :
    trinomial n α β = n.choose α * (n - α).choose β :=
  rfl

/-- Setting the first bottom argument to `0` reduces `PaperLib.Nat.trinomial` to `Nat.choose`. -/
@[simp, grind =]
theorem trinomial_zero_left (n β : ℕ) : trinomial n 0 β = n.choose β := by
  simp [trinomial_def]

/-- Setting the second bottom argument to `0` reduces `PaperLib.Nat.trinomial` to `Nat.choose`. -/
@[simp, grind =]
theorem trinomial_zero_right (n α : ℕ) : trinomial n α 0 = n.choose α := by
  simp [trinomial_def]

/-- Evaluation of `PaperLib.Nat.trinomial` at top index `0`. -/
@[simp, grind =]
theorem trinomial_zero_top (α β : ℕ) :
    trinomial 0 α β = if α = 0 ∧ β = 0 then 1 else 0 := by
  cases α <;> cases β <;> simp [trinomial_def]

/-- Evaluating `PaperLib.Nat.trinomial n α (n - α)` gives the binomial coefficient
`n.choose α`. -/
theorem trinomial_self_sub (n α : ℕ) : trinomial n α (n - α) = n.choose α := by
  simp [trinomial_def]

/-- A trinomial coefficient vanishes whenever `n < α + β`. -/
theorem trinomial_eq_zero_of_lt {n α β : ℕ} (h : n < α + β) : trinomial n α β = 0 := by
  rw [trinomial_def]
  rcases lt_or_ge n α with hna | han
  · rw [Nat.choose_eq_zero_of_lt hna, Nat.zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - α < β), Nat.mul_zero]

/-- A trinomial coefficient is strictly positive whenever `α + β ≤ n`. -/
theorem trinomial_pos_of_le {n α β : ℕ} (h : α + β ≤ n) : 0 < trinomial n α β := by
  rw [trinomial_def]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- A trinomial coefficient vanishes if and only if `n < α + β`. -/
theorem trinomial_eq_zero_iff {n α β : ℕ} : trinomial n α β = 0 ↔ n < α + β :=
  ⟨fun h0 ↦ lt_of_not_ge fun hle ↦ (trinomial_pos_of_le hle).ne' h0,
    trinomial_eq_zero_of_lt⟩

/-- A trinomial coefficient is strictly positive if and only if `α + β ≤ n`. -/
theorem trinomial_pos_iff {n α β : ℕ} : 0 < trinomial n α β ↔ α + β ≤ n :=
  ⟨fun hpos ↦ not_lt.mp fun hlt ↦ hpos.ne' (trinomial_eq_zero_of_lt hlt),
    trinomial_pos_of_le⟩

/-- Factorial clearing identity for `PaperLib.Nat.trinomial` when `α + β ≤ n`. -/
theorem trinomial_mul_factorial_eq_factorial {n α β : ℕ} (h : α + β ≤ n) :
    trinomial n α β * α ! * β ! * (n - α - β)! = n ! := by
  rw [trinomial_def]
  have h1 : (n - α).choose β * β ! * (n - α - β)! = (n - α)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : n.choose α * α ! * (n - α)! = n ! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc
    n.choose α * (n - α).choose β * α ! * β ! * (n - α - β)!
        = n.choose α * α ! * ((n - α).choose β * β ! * (n - α - β)!) := by ring
    _ = n.choose α * α ! * (n - α)! := by rw [h1]
    _ = n ! := h2

/-- Factorial quotient formula for `PaperLib.Nat.trinomial` when `α + β ≤ n`. -/
theorem trinomial_eq_factorial_div {n α β : ℕ} (h : α + β ≤ n) :
    trinomial n α β = n ! / (α ! * β ! * (n - α - β)!) := by
  have hpos : 0 < α ! * β ! * (n - α - β)! := by positivity
  rw [← trinomial_mul_factorial_eq_factorial h]
  have hmul : trinomial n α β * α ! * β ! * (n - α - β)! =
      trinomial n α β * (α ! * β ! * (n - α - β)!) := by ring
  rw [hmul, Nat.mul_div_cancel _ hpos]

/-- Bridge from `PaperLib.Nat.trinomial` to Mathlib's `Nat.multinomial` over `Fin 3` when
`α + β ≤ n`. -/
theorem trinomial_eq_multinomial {n α β : ℕ} (h : α + β ≤ n) :
    trinomial n α β = Nat.multinomial Finset.univ ![α, β, n - α - β] := by
  rw [trinomial_eq_factorial_div h, Nat.multinomial_univ_three]
  have hsum : α + β + (n - α - β) = n := by omega
  rw [hsum]

/-- Symmetry of `PaperLib.Nat.trinomial` in its two bottom arguments `α` and `β`. -/
theorem trinomial_comm (n α β : ℕ) : trinomial n α β = trinomial n β α := by
  rcases le_or_gt (α + β) n with h | h
  · have h' : β + α ≤ n := by omega
    rw [trinomial_eq_factorial_div h, trinomial_eq_factorial_div h', Nat.sub_right_comm n β α]
    congr 1
    ring
  · rw [trinomial_eq_zero_of_lt h, trinomial_eq_zero_of_lt (by omega : n < β + α)]

/-- Symmetry of `PaperLib.Nat.trinomial` swapping `β` with the complementary entry `n - α - β`
when `α + β ≤ n`. -/
theorem trinomial_symm_sub {n α β : ℕ} (h : α + β ≤ n) :
    trinomial n α (n - α - β) = trinomial n α β := by
  rw [trinomial_def, trinomial_def, Nat.choose_symm (by omega)]

/-- Symmetry of `PaperLib.Nat.trinomial` swapping `α` with the complementary entry `n - α - β`
when `α + β ≤ n`. -/
theorem trinomial_symm_sub_left {n α β : ℕ} (h : α + β ≤ n) :
    trinomial n (n - α - β) β = trinomial n α β := by
  rw [trinomial_comm, Nat.sub_right_comm, trinomial_symm_sub (by omega), trinomial_comm]

/-- Evaluating `PaperLib.Nat.trinomial n (n - β) β` gives the binomial coefficient
`n.choose β`. -/
theorem trinomial_sub_self (n β : ℕ) : trinomial n (n - β) β = n.choose β := by
  rw [trinomial_comm, trinomial_self_sub]

end Nat

/-! ### Trinomial expansion over commutative semirings -/

/-- The **trinomial theorem** over any commutative semiring `R`: `(a + b + c) ^ n` expands as
the double sum of `(PaperLib.Nat.trinomial n α β : R) * a ^ α * b ^ β * c ^ (n - α - β)` over
`α ≤ n` and `β ≤ n - α`. -/
theorem add_add_pow_eq_sum_trinomial {R : Type*} [CommSemiring R] (a b c : R) (n : ℕ) :
    (a + b + c) ^ n =
      ∑ α ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n + 1 - α),
        (Nat.trinomial n α β : R) * a ^ α * b ^ β * c ^ (n - α - β) := by
  rw [add_assoc, add_pow]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_le : α ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
  rw [add_pow, Finset.mul_sum, Finset.sum_mul, show n - α + 1 = n + 1 - α by omega]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Nat.trinomial_def, Nat.cast_mul]
  ring

/-! ### Triangle triples and triangle trinomial coefficients -/

/-- A triple `(l, m, n)` of natural numbers is a *triangle triple* if `l + m + n` is even and
each component is bounded by the sum of the other two. -/
@[expose] def IsTriangleTriple (l m n : ℕ) : Prop :=
  Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m

/-- Definitional characterization of `PaperLib.IsTriangleTriple`. -/
theorem isTriangleTriple_iff {l m n : ℕ} :
    IsTriangleTriple l m n ↔ Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m :=
  Iff.rfl

/-- Decidability instance for `PaperLib.IsTriangleTriple`. -/
instance instDecidableIsTriangleTriple (l m n : ℕ) :
    Decidable (IsTriangleTriple l m n) :=
  decidable_of_iff (Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m)
    isTriangleTriple_iff.symm

/-- A triple `(l, m, n)` is a triangle triple if and only if there exist `a, b, c : ℕ` with
`l = b + c`, `m = a + c`, and `n = a + b`. -/
theorem isTriangleTriple_iff_exists_add {l m n : ℕ} :
    IsTriangleTriple l m n ↔ ∃ a b c : ℕ, l = b + c ∧ m = a + c ∧ n = a + b := by
  rw [isTriangleTriple_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, hl, hm, hn⟩
    refine ⟨(m + n - l) / 2, (l + n - m) / 2, (l + m - n) / 2, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨a, b, c, rfl, rfl, rfl⟩
    exact ⟨⟨a + b + c, by ring⟩, by omega, by omega, by omega⟩

namespace IsTriangleTriple

/-- The sum `l + m + n` of any triangle triple is even. -/
theorem even_add {l m n : ℕ} (h : IsTriangleTriple l m n) : Even (l + m + n) :=
  (isTriangleTriple_iff.mp h).1

/-- First triangle inequality `l ≤ m + n` for a triangle triple. -/
theorem left_le_add {l m n : ℕ} (h : IsTriangleTriple l m n) : l ≤ m + n :=
  (isTriangleTriple_iff.mp h).2.1

/-- Second triangle inequality `m ≤ l + n` for a triangle triple. -/
theorem middle_le_add {l m n : ℕ} (h : IsTriangleTriple l m n) : m ≤ l + n :=
  (isTriangleTriple_iff.mp h).2.2.1

/-- Third triangle inequality `n ≤ l + m` for a triangle triple. -/
theorem right_le_add {l m n : ℕ} (h : IsTriangleTriple l m n) : n ≤ l + m :=
  (isTriangleTriple_iff.mp h).2.2.2

/-- Symmetry of `PaperLib.IsTriangleTriple` swapping the first two arguments. -/
theorem symm_lm {l m n : ℕ} (h : IsTriangleTriple l m n) : IsTriangleTriple m l n := by
  rcases isTriangleTriple_iff.mp h with ⟨⟨s, hs⟩, hl, hm, hn⟩
  exact isTriangleTriple_iff.mpr ⟨⟨s, by omega⟩, hm, hl, by omega⟩

/-- Symmetry of `PaperLib.IsTriangleTriple` swapping the last two arguments. -/
theorem symm_mn {l m n : ℕ} (h : IsTriangleTriple l m n) : IsTriangleTriple l n m := by
  rcases isTriangleTriple_iff.mp h with ⟨⟨s, hs⟩, hl, hm, hn⟩
  exact isTriangleTriple_iff.mpr ⟨⟨s, by omega⟩, by omega, hn, hm⟩

/-- Symmetry of `PaperLib.IsTriangleTriple` swapping the outer two arguments. -/
theorem symm_ln {l m n : ℕ} (h : IsTriangleTriple l m n) : IsTriangleTriple n m l :=
  h.symm_lm.symm_mn.symm_lm

/-- Cyclic left rotation invariance of `PaperLib.IsTriangleTriple`. -/
theorem rotate_left {l m n : ℕ} (h : IsTriangleTriple l m n) : IsTriangleTriple m n l :=
  h.symm_lm.symm_mn

/-- Cyclic right rotation invariance of `PaperLib.IsTriangleTriple`. -/
theorem rotate_right {l m n : ℕ} (h : IsTriangleTriple l m n) : IsTriangleTriple n l m :=
  h.symm_mn.symm_lm

end IsTriangleTriple

/-- Swapping the first two entries preserves `PaperLib.IsTriangleTriple`. -/
theorem isTriangleTriple_comm_lm (l m n : ℕ) :
    IsTriangleTriple l m n ↔ IsTriangleTriple m l n :=
  ⟨IsTriangleTriple.symm_lm, IsTriangleTriple.symm_lm⟩

/-- Swapping the last two entries preserves `PaperLib.IsTriangleTriple`. -/
theorem isTriangleTriple_comm_mn (l m n : ℕ) :
    IsTriangleTriple l m n ↔ IsTriangleTriple l n m :=
  ⟨IsTriangleTriple.symm_mn, IsTriangleTriple.symm_mn⟩

/-- Swapping the outer two entries preserves `PaperLib.IsTriangleTriple`. -/
theorem isTriangleTriple_comm_ln (l m n : ℕ) :
    IsTriangleTriple l m n ↔ IsTriangleTriple n m l :=
  ⟨IsTriangleTriple.symm_ln, IsTriangleTriple.symm_ln⟩

/-- Positive witness: `(2, 2, 2)` is a triangle triple. -/
theorem isTriangleTriple_two_two_two : IsTriangleTriple 2 2 2 := by
  decide

/-- Negative witness: `(1, 2, 4)` fails both parity and the triangle inequality. -/
theorem not_isTriangleTriple_one_two_four : ¬ IsTriangleTriple 1 2 4 := by
  decide

/-- Sharpness witness: `(1, 2, 2)` satisfies all triangle inequalities yet fails even parity. -/
theorem not_isTriangleTriple_one_two_two : ¬ IsTriangleTriple 1 2 2 := by
  decide

/-- Sharpness witness: `(0, 2, 4)` has even sum yet fails the triangle inequality `4 ≤ 0 + 2`. -/
theorem not_isTriangleTriple_zero_two_four : ¬ IsTriangleTriple 0 2 4 := by
  decide

namespace Nat

/-- The triangle trinomial coefficient associated to `(l, m, n)`, equal to
`PaperLib.Nat.trinomial ((l + m + n) / 2) ((m + n - l) / 2) ((l + n - m) / 2)` when
`PaperLib.IsTriangleTriple l m n`, and `0` otherwise. -/
@[expose] def triangleCoeff (l m n : ℕ) : ℕ :=
  if IsTriangleTriple l m n then
    trinomial ((l + m + n) / 2) ((m + n - l) / 2) ((l + n - m) / 2)
  else 0

/-- Unfolding identity for `PaperLib.Nat.triangleCoeff`. -/
theorem triangleCoeff_def (l m n : ℕ) :
    triangleCoeff l m n =
      if IsTriangleTriple l m n then
        trinomial ((l + m + n) / 2) ((m + n - l) / 2) ((l + n - m) / 2)
      else 0 :=
  rfl

/-- Evaluation of `PaperLib.Nat.triangleCoeff` on a triangle triple. -/
@[simp, grind =]
theorem triangleCoeff_of_isTriangleTriple {l m n : ℕ} (h : IsTriangleTriple l m n) :
    triangleCoeff l m n =
      trinomial ((l + m + n) / 2) ((m + n - l) / 2) ((l + n - m) / 2) := by
  simp [triangleCoeff_def, h]

/-- Vanishing of `PaperLib.Nat.triangleCoeff` outside `PaperLib.IsTriangleTriple`. -/
@[simp, grind =]
theorem triangleCoeff_of_not_isTriangleTriple {l m n : ℕ} (h : ¬ IsTriangleTriple l m n) :
    triangleCoeff l m n = 0 := by
  simp [triangleCoeff_def, h]

private lemma triangle_half_sum_le {l m n : ℕ} (h : IsTriangleTriple l m n) :
    (m + n - l) / 2 + (l + n - m) / 2 ≤ (l + m + n) / 2 ∧
      (l + m + n) / 2 - (m + n - l) / 2 - (l + n - m) / 2 = (l + m - n) / 2 := by
  rcases isTriangleTriple_iff.mp h with ⟨⟨s, hs⟩, hl, hm, hn⟩
  constructor <;> omega

/-- Bridge from `PaperLib.Nat.triangleCoeff` to Mathlib's `Nat.multinomial` over `Fin 3` when
`PaperLib.IsTriangleTriple l m n`. -/
theorem triangleCoeff_eq_multinomial {l m n : ℕ} (h : IsTriangleTriple l m n) :
    triangleCoeff l m n =
      Nat.multinomial Finset.univ ![(m + n - l) / 2, (l + n - m) / 2, (l + m - n) / 2] := by
  have ⟨hle, hsub⟩ := triangle_half_sum_le h
  rw [triangleCoeff_of_isTriangleTriple h, trinomial_eq_multinomial hle, hsub]

/-- Symmetry of `PaperLib.Nat.triangleCoeff` in its first two arguments. -/
theorem triangleCoeff_comm_lm (l m n : ℕ) : triangleCoeff l m n = triangleCoeff m l n := by
  by_cases h : IsTriangleTriple l m n
  · have h' := h.symm_lm
    rw [triangleCoeff_of_isTriangleTriple h, triangleCoeff_of_isTriangleTriple h', trinomial_comm]
    congr 2; omega
  · have h' : ¬ IsTriangleTriple m l n := mt IsTriangleTriple.symm_lm h
    rw [triangleCoeff_of_not_isTriangleTriple h, triangleCoeff_of_not_isTriangleTriple h']

/-- Symmetry of `PaperLib.Nat.triangleCoeff` in its last two arguments. -/
theorem triangleCoeff_comm_mn (l m n : ℕ) : triangleCoeff l m n = triangleCoeff l n m := by
  by_cases h : IsTriangleTriple l m n
  · have h' := h.symm_mn
    have ⟨hle, hsub⟩ := triangle_half_sum_le h
    rw [triangleCoeff_of_isTriangleTriple h, triangleCoeff_of_isTriangleTriple h']
    have h1 : (l + n + m) / 2 = (l + m + n) / 2 := by omega
    have h2 : (n + m - l) / 2 = (m + n - l) / 2 := by omega
    rw [h1, h2, ← hsub, trinomial_symm_sub hle]
  · have h' : ¬ IsTriangleTriple l n m := mt IsTriangleTriple.symm_mn h
    rw [triangleCoeff_of_not_isTriangleTriple h, triangleCoeff_of_not_isTriangleTriple h']

/-- Symmetry of `PaperLib.Nat.triangleCoeff` in its outer two arguments. -/
theorem triangleCoeff_comm_ln (l m n : ℕ) : triangleCoeff l m n = triangleCoeff n m l := by
  rw [triangleCoeff_comm_lm, triangleCoeff_comm_mn, triangleCoeff_comm_lm]

/-- Positivity of `PaperLib.Nat.triangleCoeff` on every triangle triple. -/
theorem triangleCoeff_pos_of_isTriangleTriple {l m n : ℕ} (h : IsTriangleTriple l m n) :
    0 < triangleCoeff l m n := by
  rw [triangleCoeff_of_isTriangleTriple h]
  exact trinomial_pos_of_le (triangle_half_sum_le h).1

/-- `PaperLib.Nat.triangleCoeff l m n` is strictly positive if and only if
`PaperLib.IsTriangleTriple l m n`. -/
theorem triangleCoeff_pos_iff {l m n : ℕ} :
    0 < triangleCoeff l m n ↔ IsTriangleTriple l m n :=
  ⟨fun hpos ↦ by_contra fun hnot ↦ hpos.ne' (triangleCoeff_of_not_isTriangleTriple hnot),
    triangleCoeff_pos_of_isTriangleTriple⟩

/-- `PaperLib.Nat.triangleCoeff l m n` vanishes if and only if
`¬ PaperLib.IsTriangleTriple l m n`. -/
theorem triangleCoeff_eq_zero_iff {l m n : ℕ} :
    triangleCoeff l m n = 0 ↔ ¬ IsTriangleTriple l m n :=
  ⟨fun h0 h ↦ (triangleCoeff_pos_of_isTriangleTriple h).ne' h0,
    triangleCoeff_of_not_isTriangleTriple⟩

/-- Factorial clearing identity for `PaperLib.Nat.triangleCoeff` when
`PaperLib.IsTriangleTriple l m n`. -/
theorem triangleCoeff_mul_factorial {l m n : ℕ} (h : IsTriangleTriple l m n) :
    triangleCoeff l m n * ((m + n - l) / 2)! * ((l + n - m) / 2)! * ((l + m - n) / 2)! =
      ((l + m + n) / 2)! := by
  have ⟨hle, hsub⟩ := triangle_half_sum_le h
  rw [triangleCoeff_of_isTriangleTriple h, ← hsub]
  exact trinomial_mul_factorial_eq_factorial hle

/-- Factorial quotient formula for `PaperLib.Nat.triangleCoeff` when
`PaperLib.IsTriangleTriple l m n`. -/
theorem triangleCoeff_eq_factorial_div {l m n : ℕ} (h : IsTriangleTriple l m n) :
    triangleCoeff l m n =
      ((l + m + n) / 2)! /
        (((m + n - l) / 2)! * ((l + n - m) / 2)! * ((l + m - n) / 2)!) := by
  have ⟨hle, hsub⟩ := triangle_half_sum_le h
  rw [triangleCoeff_of_isTriangleTriple h, ← hsub]
  exact trinomial_eq_factorial_div hle

/-- Concrete evaluation `PaperLib.Nat.triangleCoeff 2 2 2 = 6` on the equilateral witness
`(2, 2, 2)`. -/
theorem triangleCoeff_two_two_two : triangleCoeff 2 2 2 = 6 := by
  rw [triangleCoeff_of_isTriangleTriple isTriangleTriple_two_two_two]
  decide

/-- Concrete vanishing `PaperLib.Nat.triangleCoeff 1 2 4 = 0` on the non-triangle triple
`(1, 2, 4)`. -/
theorem triangleCoeff_one_two_four : triangleCoeff 1 2 4 = 0 :=
  triangleCoeff_of_not_isTriangleTriple not_isTriangleTriple_one_two_four

/-- Clebsch--Gordan binomial rearrangement over `ℕ`: for any triangle triple `(l, m, n)` and any
`N : ℕ`, the product `n.choose ((m + n - l) / 2) * (N - n).choose ((l + m - n) / 2) * N.choose n`
equals `N.choose ((l + m + n) / 2) * PaperLib.Nat.triangleCoeff l m n`. -/
theorem choose_mul_choose_mul_choose_eq_choose_mul_triangleCoeff
    {N l m n : ℕ} (h : IsTriangleTriple l m n) :
    n.choose ((m + n - l) / 2) * (N - n).choose ((l + m - n) / 2) * N.choose n =
      N.choose ((l + m + n) / 2) * triangleCoeff l m n := by
  rcases isTriangleTriple_iff.mp h with ⟨⟨s, hs⟩, hl, hm, hn⟩
  have hns : n ≤ (l + m + n) / 2 := by omega
  have han : (m + n - l) / 2 ≤ n := by omega
  have hsub1 : (l + m + n) / 2 - n = (l + m - n) / 2 := by omega
  have hmul1 : N.choose ((l + m + n) / 2) * ((l + m + n) / 2).choose n =
      N.choose n * (N - n).choose ((l + m - n) / 2) := by
    rw [Nat.choose_mul hns, hsub1]
  have hmul2 : ((l + m + n) / 2).choose n * n.choose ((m + n - l) / 2) =
      triangleCoeff l m n := by
    rw [triangleCoeff_of_isTriangleTriple h, trinomial_def, Nat.choose_mul han,
      show n - (m + n - l) / 2 = (l + n - m) / 2 by omega]
  calc
    n.choose ((m + n - l) / 2) * (N - n).choose ((l + m - n) / 2) * N.choose n
        = (N.choose n * (N - n).choose ((l + m - n) / 2)) * n.choose ((m + n - l) / 2) := by
          ring
    _ = N.choose ((l + m + n) / 2) *
          (((l + m + n) / 2).choose n * n.choose ((m + n - l) / 2)) := by
          rw [← hmul1, mul_assoc]
    _ = N.choose ((l + m + n) / 2) * triangleCoeff l m n := by
          rw [hmul2]

/-- Cast Clebsch--Gordan binomial rearrangement into any unital nonassociative semiring `R`. -/
theorem cast_choose_mul_choose_mul_choose_eq_choose_mul_triangleCoeff
    {R : Type*} [NonAssocSemiring R] {N l m n : ℕ} (h : IsTriangleTriple l m n) :
    (n.choose ((m + n - l) / 2) : R) * ((N - n).choose ((l + m - n) / 2) : R) *
        (N.choose n : R) =
      (N.choose ((l + m + n) / 2) : R) * (triangleCoeff l m n : R) := by
  simpa only [Nat.cast_mul] using
    congrArg (Nat.cast : ℕ → R)
      (choose_mul_choose_mul_choose_eq_choose_mul_triangleCoeff (N := N) h)

/-- Quotient Clebsch--Gordan binomial rearrangement over any division ring `K` of characteristic
zero, with `hn : n ≤ N` guarding against division by `(N.choose n : K) = 0`. -/
theorem cast_choose_mul_choose_eq_choose_mul_triangleCoeff_div
    {K : Type*} [DivisionRing K] [CharZero K] {N l m n : ℕ}
    (h : IsTriangleTriple l m n) (hn : n ≤ N) :
    (n.choose ((m + n - l) / 2) : K) * ((N - n).choose ((l + m - n) / 2) : K) =
      (N.choose ((l + m + n) / 2) : K) * (triangleCoeff l m n : K) / (N.choose n : K) := by
  have hne : (N.choose n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hn)
  exact (eq_div_iff_mul_eq hne).mpr
    (cast_choose_mul_choose_mul_choose_eq_choose_mul_triangleCoeff (R := K) (N := N) h)

/-- Active non-vacuity witness on `ℚ` for the quotient Clebsch--Gordan rearrangement at
`(N, l, m, n) = (4, 2, 2, 2)`, where both sides evaluate to `4`, together with a sharpness
counterexample at `(N, l, m, n) = (1, 1, 1, 2)` showing `hn : n ≤ N` cannot be omitted. -/
private theorem triangleCoeff_rearrangement_rat_witness :
    IsTriangleTriple 2 2 2 ∧ (2 : ℕ) ≤ 4 ∧
      (((2 : ℕ).choose ((2 + 2 - 2) / 2) : ℚ) * ((4 - 2).choose ((2 + 2 - 2) / 2) : ℚ) =
        ((4 : ℕ).choose ((2 + 2 + 2) / 2) : ℚ) * (triangleCoeff 2 2 2 : ℚ) /
          ((4 : ℕ).choose 2 : ℚ)) ∧
      (((2 : ℕ).choose ((2 + 2 - 2) / 2) : ℚ) * ((4 - 2).choose ((2 + 2 - 2) / 2) : ℚ) =
        4) ∧
      IsTriangleTriple 1 1 2 ∧ ¬ (2 : ℕ) ≤ 1 ∧
        (((2 : ℕ).choose ((1 + 2 - 1) / 2) : ℚ) * ((1 - 2).choose ((1 + 1 - 2) / 2) : ℚ) ≠
          ((1 : ℕ).choose ((1 + 1 + 2) / 2) : ℚ) * (triangleCoeff 1 1 2 : ℚ) /
            ((1 : ℕ).choose 2 : ℚ)) := by
  refine ⟨isTriangleTriple_two_two_two, by decide, ?_, ?_, by decide, by decide, ?_⟩
  · exact cast_choose_mul_choose_eq_choose_mul_triangleCoeff_div isTriangleTriple_two_two_two
      (by decide)
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]

end Nat

end PaperLib
