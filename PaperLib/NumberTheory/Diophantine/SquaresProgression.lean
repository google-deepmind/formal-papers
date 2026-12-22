module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors

import PaperLib.NumberTheory.Diophantine.NonnegLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-Term Arithmetic Progressions in Squares and Square Differences

This module develops Diophantine infrastructure for square-difference sets over $\mathbb{Z}$, their
computable parameterization via small same-parity divisors, and Fermat–Euler's theorem that no
four distinct squares form an arithmetic progression.

## Main declarations

- `Int.sqDiffSet`, `Int.sqDiffSet_def`, `Int.mem_sqDiffSet_iff`,
  `Int.mem_sqDiffSet_zero_iff`, `Int.mem_sqDiffSet_neg_iff`, `Int.nonneg_of_mem_sqDiffSet`,
  `Int.four_mul_le_sq_sub_one_of_mem_sqDiffSet`, `Int.four_mul_le_sq_add_one_of_mem_sqDiffSet`:
  the square-difference set $\{a \in \mathbb{Z} : \mathrm{IsSquare}\, a \wedge
  \mathrm{IsSquare}\,(a + d)\}$ with sign/zero symmetries and sharp upper bounds.
- `Finset.sqDiffSmallDivisors`, `Finset.sqDiffSmallDivisors_def`,
  `Finset.mem_sqDiffSmallDivisors_iff`, `Finset.sqDiffSmallDivisors_zero`,
  `Finset.sqDiffSetFinset`, `Finset.sqDiffSetFinset_def`, `Finset.mem_sqDiffSetFinset_iff`,
  `Finset.sqDiffSetFinset_zero`, `Finset.coe_sqDiffSetFinset`,
  `Int.mem_sqDiffSet_iff_exists_dvd`, `Int.mem_sqDiffSet_iff_exists_dvd_of_pos`,
  `Int.mem_sqDiffSet_iff_exists_dvd_of_neg`, `Int.finite_sqDiffSet`,
  `Int.ncard_sqDiffSet_eq_card_sqDiffSmallDivisors`, `Int.ncard_sqDiffSet_le_card_divisors`:
  computable small-divisor finset enumeration, direct root parameterization, finiteness, and
  divisor cardinality bounds for `Int.sqDiffSet d` when `d ≠ 0`.
- `Nat.not_four_ap_sq`, `Nat.four_ap_sq_all_eq`, `Int.not_four_ap_sq`, `Int.four_ap_sq_all_eq`,
  `Nat.not_four_ap_isSquare`, `Nat.four_ap_isSquare_all_eq`, `Int.not_four_ap_isSquare`,
  `Int.four_ap_isSquare_all_eq`, `Int.eq_zero_of_mem_sqDiffSet_triple`:
  Fermat–Euler's theorem by infinite descent (via `Nat.mul_eq_mul_iff_exists_mul`) showing that any
  four-term arithmetic progression of squares is constant.
- `Int.three_ap_isSquare_witness`, `Int.one_mem_sqDiffSet_fifteen_and_finite`,
  `Int.infinite_sqDiffSet_zero`, `Int.zero_mem_sqDiffSet_four`, `Int.sqDiffSet_two_eq_empty`:
  non-vacuity witness `1^2 + 7^2 = 2 * 5^2` for three-term progressions of distinct squares and
  sharpness counterexamples for `d = 0`, `u^2 = |d|`, and odd-parity obstructions.

## References

* Andrew Bremner, Christian Elsholtz, Maciej Ulas, *There are infinitely many Hilbert cubes of
  dimension 3 in the set of squares*, arXiv:2604.05459 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Square-difference sets and computable divisor enumeration -/

namespace Int

/-- The set of integers $a \in \mathbb{Z}$ such that both $a$ and $a + d$ are squares in
$\mathbb{Z}$. -/
def sqDiffSet (d : ℤ) : Set ℤ :=
  {a : ℤ | IsSquare a ∧ IsSquare (a + d)}

/-- Definitional unfolding of `Int.sqDiffSet`. -/
theorem sqDiffSet_def (d : ℤ) :
    sqDiffSet d = {a : ℤ | IsSquare a ∧ IsSquare (a + d)} :=
  rfl

/-- Membership characterization for `Int.sqDiffSet`. -/
theorem mem_sqDiffSet_iff {d a : ℤ} :
    a ∈ sqDiffSet d ↔ IsSquare a ∧ IsSquare (a + d) :=
  Iff.rfl

/-- At $d = 0$, membership in `Int.sqDiffSet 0` reduces to `IsSquare a`. -/
@[simp, grind =]
theorem mem_sqDiffSet_zero_iff {a : ℤ} :
    a ∈ sqDiffSet 0 ↔ IsSquare a := by
  simp [mem_sqDiffSet_iff]

/-- Negating the step $d$ translates `Int.sqDiffSet` by $-d$. -/
theorem mem_sqDiffSet_neg_iff {d a : ℤ} :
    a ∈ sqDiffSet (-d) ↔ a - d ∈ sqDiffSet d := by
  simp only [mem_sqDiffSet_iff, ← sub_eq_add_neg, sub_add_cancel, and_comm]

/-- Every element of `Int.sqDiffSet d` is non-negative. -/
theorem nonneg_of_mem_sqDiffSet {d a : ℤ} (ha : a ∈ sqDiffSet d) : 0 ≤ a :=
  ha.1.nonneg

/-- For $d > 0$, every element $a \in \mathrm{sqDiffSet}(d)$ satisfies $4 a \le (d - 1)^2$. -/
theorem four_mul_le_sq_sub_one_of_mem_sqDiffSet {d a : ℤ} (hd : 0 < d)
    (ha : a ∈ sqDiffSet d) : 4 * a ≤ (d - 1) ^ 2 := by
  rcases ha.1.exists_sq with ⟨x, rfl⟩
  rcases ha.2.exists_sq with ⟨y, hy⟩
  have hxy : |x| ^ 2 + d = |y| ^ 2 := by nlinarith [sq_abs x, sq_abs y]
  have hlt : |x| < |y| := by nlinarith [abs_nonneg x, abs_nonneg y]
  have hle : 2 * |x| + 1 ≤ d := by
    have h1 : |x| + 1 ≤ |y| := by omega
    nlinarith [abs_nonneg x]
  have hnn : 0 ≤ 2 * |x| := by positivity
  nlinarith [sq_abs x]

/-- For every nonzero $d \in \mathbb{Z}$, any $a \in \mathrm{sqDiffSet}(d)$ satisfies
$4 a \le (|d| + 1)^2$. -/
theorem four_mul_le_sq_add_one_of_mem_sqDiffSet {d a : ℤ} (hd : d ≠ 0)
    (ha : a ∈ sqDiffSet d) : 4 * a ≤ (d.natAbs + 1 : ℤ) ^ 2 := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hpos' : 0 < -d := neg_pos.mpr hneg
    have hmem : a + d ∈ sqDiffSet (-d) := by
      rw [mem_sqDiffSet_neg_iff, add_sub_cancel_right]
      exact ha
    have hbd := four_mul_le_sq_sub_one_of_mem_sqDiffSet hpos' hmem
    have hnat : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [hnat]
    linarith
  · have hbd := four_mul_le_sq_sub_one_of_mem_sqDiffSet hpos ha
    have hnat : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    rw [hnat]
    have hd1 : (0 : ℤ) ≤ d := hpos.le
    nlinarith

end Int

namespace Finset

/-- Small same-parity positive divisors of `d.natAbs` parameterizing `Int.sqDiffSet d`:
`u ∣ d.natAbs` (when `d ≠ 0`), `u ^ 2 ≤ d.natAbs`, and `(u + d.natAbs / u) % 2 = 0`. -/
def sqDiffSmallDivisors (d : ℤ) : Finset ℕ :=
  d.natAbs.divisors.filter fun u ↦ u ^ 2 ≤ d.natAbs ∧ (u + d.natAbs / u) % 2 = 0

/-- Definitional unfolding of `Finset.sqDiffSmallDivisors`. -/
theorem sqDiffSmallDivisors_def (d : ℤ) :
    sqDiffSmallDivisors d =
      d.natAbs.divisors.filter fun u ↦ u ^ 2 ≤ d.natAbs ∧ (u + d.natAbs / u) % 2 = 0 :=
  rfl

/-- Membership characterization for `Finset.sqDiffSmallDivisors`. -/
@[simp, grind =]
theorem mem_sqDiffSmallDivisors_iff {d : ℤ} {u : ℕ} :
    u ∈ sqDiffSmallDivisors d ↔
      u ∈ d.natAbs.divisors ∧ u ^ 2 ≤ d.natAbs ∧ (u + d.natAbs / u) % 2 = 0 := by
  rw [sqDiffSmallDivisors_def, mem_filter]

/-- At $d = 0$, `Finset.sqDiffSmallDivisors 0` is empty. -/
@[simp]
theorem sqDiffSmallDivisors_zero : sqDiffSmallDivisors 0 = ∅ := by
  simp [sqDiffSmallDivisors_def]

/-- Computable finset enumerating `Int.sqDiffSet d` for every nonzero $d \in \mathbb{Z}$. -/
def sqDiffSetFinset (d : ℤ) : Finset ℤ :=
  (sqDiffSmallDivisors d).image fun u ↦
    (((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2

/-- Definitional unfolding of `Finset.sqDiffSetFinset`. -/
theorem sqDiffSetFinset_def (d : ℤ) :
    sqDiffSetFinset d = (sqDiffSmallDivisors d).image fun u ↦
      (((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2 :=
  rfl

/-- Membership characterization for `Finset.sqDiffSetFinset`. -/
@[simp, grind =]
theorem mem_sqDiffSetFinset_iff {d a : ℤ} :
    a ∈ sqDiffSetFinset d ↔
      ∃ u ∈ sqDiffSmallDivisors d,
        (((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2 = a := by
  rw [sqDiffSetFinset_def, mem_image]

/-- At $d = 0$, `Finset.sqDiffSetFinset 0` is empty. -/
@[simp]
theorem sqDiffSetFinset_zero : sqDiffSetFinset 0 = ∅ := by
  simp [sqDiffSetFinset_def]

private lemma sqDiffSmallDivisors_spec {d : ℤ} (hd : d ≠ 0) {u : ℕ}
    (hu : u ∈ sqDiffSmallDivisors d) :
    0 < u ∧ u ∣ d.natAbs ∧ u ≤ d.natAbs / u ∧ (u + d.natAbs / u) % 2 = 0 ∧
      (d.natAbs / u - u) % 2 = 0 := by
  rw [mem_sqDiffSmallDivisors_iff, Nat.mem_divisors] at hu
  rcases hu with ⟨⟨hdvd, _⟩, husq, hpar⟩
  have hupos : 0 < u := Nat.pos_of_dvd_of_pos hdvd (Int.natAbs_pos.mpr hd)
  have hmul : u * (d.natAbs / u) = d.natAbs := Nat.mul_div_cancel' hdvd
  have hle : u ≤ d.natAbs / u := by
    have : u * u ≤ u * (d.natAbs / u) := by rw [hmul, ← sq]; exact husq
    exact Nat.le_of_mul_le_mul_left this hupos
  refine ⟨hupos, hdvd, hle, hpar, ?_⟩
  omega

private lemma sqDiffSet_of_mem_sqDiffSmallDivisors {d : ℤ} (hd : d ≠ 0) {u : ℕ}
    (hu : u ∈ sqDiffSmallDivisors d) :
    ((((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2) ∈
      Int.sqDiffSet d := by
  obtain ⟨_, hdvd, hle, hpar, hpar_sub⟩ := sqDiffSmallDivisors_spec hd hu
  set v := d.natAbs / u
  have huv : u * v = d.natAbs := Nat.mul_div_cancel' hdvd
  set p := (v - u) / 2
  set q := (v + u) / 2
  have hp2 : 2 * p = v - u := by omega
  have hq2 : 2 * q = v + u := by omega
  have hdiff : (q : ℤ) ^ 2 - (p : ℤ) ^ 2 = (d.natAbs : ℤ) := by
    have hmulZ : (u : ℤ) * v = (d.natAbs : ℤ) := by exact_mod_cast huv
    have hleZ : (u : ℤ) ≤ v := by exact_mod_cast hle
    have hpZ : 2 * (p : ℤ) + u = v := by exact_mod_cast (by omega : 2 * p + u = v)
    have hqZ : 2 * (q : ℤ) = (v : ℤ) + u := by exact_mod_cast hq2
    nlinarith
  rw [Int.mem_sqDiffSet_iff]
  by_cases hpos : 0 < d
  · simp only [hpos, ↓reduceIte]
    have hnat : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    refine ⟨IsSquare.sq (p : ℤ), ?_⟩
    have had : (p : ℤ) ^ 2 + d = (q : ℤ) ^ 2 := by linarith
    rw [had]
    exact IsSquare.sq (q : ℤ)
  · simp only [hpos, ↓reduceIte]
    have hneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hd
    have hnat : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hneg.le
    have hadd : v + u = u + v := add_comm v u
    refine ⟨IsSquare.sq (q : ℤ), ?_⟩
    have had : (q : ℤ) ^ 2 + d = (p : ℤ) ^ 2 := by linarith
    rw [had]
    exact IsSquare.sq (p : ℤ)

private lemma mem_sqDiffSmallDivisors_of_mul {d : ℤ} (hd : d ≠ 0) {u v : ℕ}
    (huv : u * v = d.natAbs) (hle : u ≤ v) (hpar : (u + v) % 2 = 0) :
    u ∈ sqDiffSmallDivisors d ∧ d.natAbs / u = v := by
  have hupos : 0 < u := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp only [zero_mul] at huv
      exact absurd huv.symm (Int.natAbs_ne_zero.mpr hd)
    · exact Nat.pos_of_ne_zero hu0
  have hv_eq : d.natAbs / u = v := by rw [← huv, Nat.mul_div_cancel_left v hupos]
  have husq : u ^ 2 ≤ d.natAbs := by rw [← huv, sq]; exact Nat.mul_le_mul_left u hle
  refine ⟨?_, hv_eq⟩
  rw [mem_sqDiffSmallDivisors_iff, Nat.mem_divisors]
  exact ⟨⟨⟨v, huv.symm⟩, Int.natAbs_ne_zero.mpr hd⟩, husq, by rw [hv_eq]; exact hpar⟩

private lemma exists_mem_sqDiffSmallDivisors_of_mem_sqDiffSet {d a : ℤ} (hd : d ≠ 0)
    (ha : a ∈ Int.sqDiffSet d) :
    ∃ u ∈ sqDiffSmallDivisors d,
      (((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2 = a := by
  rw [Int.mem_sqDiffSet_iff] at ha
  rcases ha.1.exists_sq with ⟨x₀, hx₀⟩
  rcases ha.2.exists_sq with ⟨y₀, hy₀⟩
  set x : ℕ := x₀.natAbs
  set y : ℕ := y₀.natAbs
  have ha_eq : a = (x : ℤ) ^ 2 := by
    rw [hx₀]; exact_mod_cast (Int.natAbs_sq x₀).symm
  have had_eq : a + d = (y : ℤ) ^ 2 := by
    rw [hy₀]; exact_mod_cast (Int.natAbs_sq y₀).symm
  by_cases hpos : 0 < d
  · have hnat : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    have hdiffZ : (y : ℤ) ^ 2 - (x : ℤ) ^ 2 = (d.natAbs : ℤ) := by linarith
    have hxy : x < y := by nlinarith
    set u : ℕ := y - x
    set v : ℕ := y + x
    have huv : u * v = d.natAbs := by
      have huZ : (u : ℤ) = (y : ℤ) - x := by exact_mod_cast Int.ofNat_sub hxy.le
      have hvZ : (v : ℤ) = (y : ℤ) + x := by push_cast [v]; rfl
      have hmulZ : (u : ℤ) * v = (d.natAbs : ℤ) := by
        calc (u : ℤ) * v = ((y : ℤ) - x) * (y + x) := by rw [huZ, hvZ]
          _ = (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := by ring
          _ = (d.natAbs : ℤ) := hdiffZ
      exact_mod_cast hmulZ
    obtain ⟨hu_mem, hv_eq⟩ :=
      mem_sqDiffSmallDivisors_of_mul hd huv (by omega) (by dsimp [u, v]; omega)
    refine ⟨u, hu_mem, ?_⟩
    simp only [hpos, ↓reduceIte, hv_eq]
    have hsub : (v - u) / 2 = x := by omega
    rw [hsub, ← ha_eq]
  · have hneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hd
    have hnat : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hneg.le
    have hdiffZ : (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = (d.natAbs : ℤ) := by linarith
    have hyx : y < x := by nlinarith
    set u : ℕ := x - y
    set v : ℕ := x + y
    have huv : u * v = d.natAbs := by
      have huZ : (u : ℤ) = (x : ℤ) - y := by exact_mod_cast Int.ofNat_sub hyx.le
      have hvZ : (v : ℤ) = (x : ℤ) + y := by push_cast [v]; rfl
      have hmulZ : (u : ℤ) * v = (d.natAbs : ℤ) := by
        calc (u : ℤ) * v = ((x : ℤ) - y) * (x + y) := by rw [huZ, hvZ]
          _ = (x : ℤ) ^ 2 - (y : ℤ) ^ 2 := by ring
          _ = (d.natAbs : ℤ) := hdiffZ
      exact_mod_cast hmulZ
    obtain ⟨hu_mem, hv_eq⟩ :=
      mem_sqDiffSmallDivisors_of_mul hd huv (by omega) (by dsimp [u, v]; omega)
    refine ⟨u, hu_mem, ?_⟩
    simp only [hpos, ↓reduceIte, hv_eq]
    have hadd : (v + u) / 2 = x := by omega
    rw [hadd, ← ha_eq]

private lemma injOn_sqDiffRoot (d : ℤ) (hd : d ≠ 0) :
    Set.InjOn
      (fun u ↦ (((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2)
      (sqDiffSmallDivisors d : Set ℕ) := by
  intro u₁ hu₁ u₂ hu₂ heq
  obtain ⟨_, hdvd₁, hle₁, hpar₁, hpar₁'⟩ := sqDiffSmallDivisors_spec hd (mem_coe.mp hu₁)
  obtain ⟨_, hdvd₂, hle₂, hpar₂, hpar₂'⟩ := sqDiffSmallDivisors_spec hd (mem_coe.mp hu₂)
  set v₁ := d.natAbs / u₁
  set v₂ := d.natAbs / u₂
  have huv₁ : u₁ * v₁ = d.natAbs := Nat.mul_div_cancel' hdvd₁
  have huv₂ : u₂ * v₂ = d.natAbs := Nat.mul_div_cancel' hdvd₂
  have heqNat : (if 0 < d then v₁ - u₁ else v₁ + u₁) / 2 =
      (if 0 < d then v₂ - u₂ else v₂ + u₂) / 2 := by
    have hsq : (((if 0 < d then v₁ - u₁ else v₁ + u₁) / 2 : ℕ) : ℤ) =
        (((if 0 < d then v₂ - u₂ else v₂ + u₂) / 2 : ℕ) : ℤ) := by
      nlinarith [Int.natCast_nonneg ((if 0 < d then v₁ - u₁ else v₁ + u₁) / 2),
        Int.natCast_nonneg ((if 0 < d then v₂ - u₂ else v₂ + u₂) / 2)]
    exact_mod_cast hsq
  have h1Z : ((v₁ : ℤ) + u₁) ^ 2 - ((v₁ : ℤ) - u₁) ^ 2 = 4 * (d.natAbs : ℤ) := by
    have : (u₁ : ℤ) * v₁ = d.natAbs := by exact_mod_cast huv₁
    linarith
  have h2Z : ((v₂ : ℤ) + u₂) ^ 2 - ((v₂ : ℤ) - u₂) ^ 2 = 4 * (d.natAbs : ℤ) := by
    have : (u₂ : ℤ) * v₂ = d.natAbs := by exact_mod_cast huv₂
    linarith
  by_cases hpos : 0 < d
  · simp only [hpos, ↓reduceIte] at heqNat
    have hsub : v₁ - u₁ = v₂ - u₂ := by omega
    have hsubZ : (v₁ : ℤ) + u₂ = (v₂ : ℤ) + u₁ := by
      exact_mod_cast (by omega : v₁ + u₂ = v₂ + u₁)
    have haddZ : (v₁ : ℤ) + u₁ = (v₂ : ℤ) + u₂ := by nlinarith
    omega
  · simp only [hpos, ↓reduceIte] at heqNat
    have hadd : v₁ + u₁ = v₂ + u₂ := by omega
    have haddZ : (v₁ : ℤ) + u₁ = (v₂ : ℤ) + u₂ := by exact_mod_cast hadd
    have hsubZ : (v₁ : ℤ) - u₁ = (v₂ : ℤ) - u₂ := by nlinarith
    omega

/-- For every nonzero $d \in \mathbb{Z}$, the coerced finite set `Finset.sqDiffSetFinset d`
equals `Int.sqDiffSet d`. -/
theorem coe_sqDiffSetFinset {d : ℤ} (hd : d ≠ 0) :
    (sqDiffSetFinset d : Set ℤ) = Int.sqDiffSet d := by
  ext a
  rw [mem_coe, mem_sqDiffSetFinset_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact sqDiffSet_of_mem_sqDiffSmallDivisors hd hu
  · exact exists_mem_sqDiffSmallDivisors_of_mem_sqDiffSet hd

end Finset

namespace Int

/-- Direct divisor parameterization of `Int.sqDiffSet d` for any nonzero $d \in \mathbb{Z}$. -/
theorem mem_sqDiffSet_iff_exists_dvd {d a : ℤ} (hd : d ≠ 0) :
    a ∈ sqDiffSet d ↔
      ∃ u ∈ Finset.sqDiffSmallDivisors d,
        a = (((if 0 < d then d.natAbs / u - u else d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2 := by
  rw [← Finset.coe_sqDiffSetFinset hd, Finset.mem_coe, Finset.mem_sqDiffSetFinset_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq.symm⟩, fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, heq.symm⟩⟩

/-- Direct divisor parameterization of `Int.sqDiffSet d` for $d > 0$. -/
theorem mem_sqDiffSet_iff_exists_dvd_of_pos {d a : ℤ} (hd : 0 < d) :
    a ∈ sqDiffSet d ↔
      ∃ u ∈ Finset.sqDiffSmallDivisors d, a = (((d.natAbs / u - u) / 2 : ℕ) : ℤ) ^ 2 := by
  simpa [hd] using mem_sqDiffSet_iff_exists_dvd hd.ne'

/-- Direct divisor parameterization of `Int.sqDiffSet d` for $d < 0$. -/
theorem mem_sqDiffSet_iff_exists_dvd_of_neg {d a : ℤ} (hd : d < 0) :
    a ∈ sqDiffSet d ↔
      ∃ u ∈ Finset.sqDiffSmallDivisors d, a = (((d.natAbs / u + u) / 2 : ℕ) : ℤ) ^ 2 := by
  simpa [not_lt.mpr hd.le] using mem_sqDiffSet_iff_exists_dvd hd.ne

/-- For every nonzero $d \in \mathbb{Z}$, the square-difference set `Int.sqDiffSet d` is finite. -/
theorem finite_sqDiffSet {d : ℤ} (hd : d ≠ 0) : (sqDiffSet d).Finite := by
  rw [← Finset.coe_sqDiffSetFinset hd]
  exact Finset.finite_toSet _

/-- For every nonzero $d \in \mathbb{Z}$, the cardinality of `Int.sqDiffSet d` equals the number of
small same-parity divisors in `Finset.sqDiffSmallDivisors d`. -/
theorem ncard_sqDiffSet_eq_card_sqDiffSmallDivisors {d : ℤ} (hd : d ≠ 0) :
    (sqDiffSet d).ncard = (Finset.sqDiffSmallDivisors d).card := by
  rw [← Finset.coe_sqDiffSetFinset hd, Set.ncard_coe_finset, Finset.sqDiffSetFinset_def,
    Finset.card_image_of_injOn (Finset.injOn_sqDiffRoot d hd)]

/-- For every nonzero $d \in \mathbb{Z}$, the cardinality of `Int.sqDiffSet d` is at most the total
divisor count `d.natAbs.divisors.card`. -/
theorem ncard_sqDiffSet_le_card_divisors {d : ℤ} (hd : d ≠ 0) :
    (sqDiffSet d).ncard ≤ d.natAbs.divisors.card := by
  rw [ncard_sqDiffSet_eq_card_sqDiffSmallDivisors hd, Finset.sqDiffSmallDivisors_def]
  exact Finset.card_filter_le _ _

end Int

/-! ### Fermat–Euler theorem: no nontrivial four-term AP of squares -/

namespace Nat

private lemma dvd_three_of_sq_add_sq_mod_three {x y : ℕ} (h : (x ^ 2 + y ^ 2) % 3 = 0) :
    3 ∣ x ∧ 3 ∣ y := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hmod : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
    simpa [Nat.add_mod, Nat.pow_mod] using h
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp [hx, hy] at hmod
  exact ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy⟩

private lemma coprime_mul_sub_sq {a b : ℕ} (hab : a.Coprime b) (hba : b < a) :
    (a * b).Coprime (a ^ 2 - b ^ 2) := by
  have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba.le 2
  have heq : b ^ 2 + (a ^ 2 - b ^ 2) = a ^ 2 := Nat.add_sub_cancel' hle
  have h1 : a.Coprime (a ^ 2 - b ^ 2) := by
    refine Nat.coprime_of_dvd fun p hp hpa hpsub ↦ ?_
    have hpb2 : p ∣ b ^ 2 := (Nat.dvd_add_left hpsub).mp (heq.symm ▸ dvd_pow hpa (by decide))
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb2))
  have h2 : b.Coprime (a ^ 2 - b ^ 2) := by
    refine Nat.coprime_of_dvd fun p hp hpb hpsub ↦ ?_
    have hpa2 : p ∣ a ^ 2 := heq ▸ dvd_add (dvd_pow hpb (by decide)) hpsub
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa2) hpb)
  exact h1.mul_left h2

private lemma four_ap_sq_descent_step
    {Q R S P z : ℕ}
    (ih : ∀ w' x' y' z' : ℕ, max w' z' < z →
      w' ^ 2 + y' ^ 2 = 2 * x' ^ 2 → x' ^ 2 + z' ^ 2 = 2 * y' ^ 2 → w' = x')
    (hR1 : 1 ≤ R) (hRQ : R < Q) (hP1 : 1 ≤ P) (hPS : P < S)
    (hcopPS : P.Coprime S)
    (hQR : Q ^ 2 - R ^ 2 = P * S) (hSP : S ^ 2 - P ^ 2 = 2 * Q * R)
    (hz : max S P < z) : False := by
  have hprod : (Q - R) * (Q + R) = P * S := by
    rw [mul_comm, ← Nat.sq_sub_sq, hQR]
  obtain ⟨a₁, b₁, c₁, d₁, ha₁b₁, hc₁d₁, ha₁c₁, hb₁d₁⟩ := Nat.mul_eq_mul_iff_exists_mul.mp hprod
  have ha₁ : 1 ≤ a₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha₁c₁; omega
  have hb₁ : 1 ≤ b₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb₁d₁; omega
  have hc₁ : 1 ≤ c₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha₁c₁; omega
  have hd₁ : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb₁d₁; omega
  have hcop_prod : (a₁ * c₁).Coprime (b₁ * d₁) := by
    rw [← ha₁c₁, ← hb₁d₁]; exact hcopPS
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right] at hcop_prod
  have ha₁d₁ : a₁.Coprime d₁ := hcop_prod.1.2
  have hb₁c₁ : b₁.Coprime c₁ := hcop_prod.2.1.symm
  have hrelZ : (b₁ : ℤ) ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) = (c₁ : ℤ) ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2) := by
    have h1Nat : Q = a₁ * b₁ + R := by omega
    have h1 : (Q : ℤ) - R = (a₁ : ℤ) * b₁ := by
      have h1Z : (Q : ℤ) = (a₁ : ℤ) * b₁ + R := by exact_mod_cast h1Nat
      linarith
    have h2 : (Q : ℤ) + R = (c₁ : ℤ) * d₁ := by exact_mod_cast hc₁d₁
    have h2Q : 2 * (Q : ℤ) = (c₁ : ℤ) * d₁ + a₁ * b₁ := by linarith
    have h2R : 2 * (R : ℤ) = (c₁ : ℤ) * d₁ - a₁ * b₁ := by linarith
    have hSPNat : S ^ 2 = 2 * Q * R + P ^ 2 := by
      have hle : P ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hPS.le 2
      omega
    have hSPZ : (S : ℤ) ^ 2 - (P : ℤ) ^ 2 = 2 * (Q : ℤ) * R := by
      have hZ : (S : ℤ) ^ 2 = 2 * (Q : ℤ) * R + P ^ 2 := by exact_mod_cast hSPNat
      linarith
    have hPZ : (P : ℤ) = a₁ * c₁ := by exact_mod_cast ha₁c₁
    have hSZ : (S : ℤ) = b₁ * d₁ := by exact_mod_cast hb₁d₁
    have hdiff0 : (b₁ : ℤ) ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) -
        (c₁ : ℤ) ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2) = 0 := by
      calc (b₁ : ℤ) ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) - (c₁ : ℤ) ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2)
          = 2 * (((b₁ : ℤ) * d₁) ^ 2 - (a₁ * c₁) ^ 2) -
              ((c₁ * d₁ + a₁ * b₁) * (c₁ * d₁ - a₁ * b₁)) := by ring
        _ = 2 * ((S : ℤ) ^ 2 - (P : ℤ) ^ 2) - (2 * (Q : ℤ)) * (2 * (R : ℤ)) := by
            rw [← hSZ, ← hPZ, ← h2Q, ← h2R]
        _ = 0 := by linarith only [hSPZ]
    linarith only [hdiff0]
  have hrel : b₁ ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) = c₁ ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2) := by
    exact_mod_cast hrelZ
  let A := 2 * d₁ ^ 2 + a₁ ^ 2
  let B := d₁ ^ 2 + 2 * a₁ ^ 2
  let g₁ := A.gcd B
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (Nat.zero_le _) (pow_pos ha₁ 2)
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left B hA_pos
  have hg₁_dvd_A : g₁ ∣ A := Nat.gcd_dvd_left A B
  have hg₁_dvd_B : g₁ ∣ B := Nat.gcd_dvd_right A B
  have hg₁_dvd_3d : g₁ ∣ 3 * d₁ ^ 2 := by
    have hsum : B + 3 * d₁ ^ 2 = 2 * A := by dsimp [A, B]; ring
    exact (Nat.dvd_add_right hg₁_dvd_B).mp (hsum ▸ dvd_mul_of_dvd_right hg₁_dvd_A 2)
  have hg₁_dvd_3a : g₁ ∣ 3 * a₁ ^ 2 := by
    have hsum : A + 3 * a₁ ^ 2 = 2 * B := by dsimp [A, B]; ring
    exact (Nat.dvd_add_right hg₁_dvd_A).mp (hsum ▸ dvd_mul_of_dvd_right hg₁_dvd_B 2)
  have hg₁_dvd_3 : g₁ ∣ 3 := by
    have h := Nat.dvd_gcd hg₁_dvd_3d hg₁_dvd_3a
    rwa [Nat.gcd_mul_left, (ha₁d₁.pow 2 2).symm.gcd_eq_one, mul_one] at h
  have hg₁_cases : g₁ = 1 ∨ g₁ = 3 := (Nat.dvd_prime Nat.prime_three).mp hg₁_dvd_3
  let u := A / g₁
  let v := B / g₁
  have hA_eq : A = g₁ * u := (Nat.mul_div_cancel' hg₁_dvd_A).symm
  have hB_eq : B = g₁ * v := (Nat.mul_div_cancel' hg₁_dvd_B).symm
  have huv_cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg₁_pos
  have hrel_uv : b₁ ^ 2 * u = c₁ ^ 2 * v := Nat.eq_of_mul_eq_mul_left hg₁_pos <| by
    calc g₁ * (b₁ ^ 2 * u) = b₁ ^ 2 * (g₁ * u) := by ring
      _ = b₁ ^ 2 * A := by rw [← hA_eq]
      _ = c₁ ^ 2 * B := hrel
      _ = c₁ ^ 2 * (g₁ * v) := by rw [hB_eq]
      _ = g₁ * (c₁ ^ 2 * v) := by ring
  have hbc_cop : (b₁ ^ 2).Coprime (c₁ ^ 2) := hb₁c₁.pow 2 2
  have hu_dvd : u ∣ c₁ ^ 2 :=
    huv_cop.dvd_of_dvd_mul_right (by rw [← hrel_uv]; exact dvd_mul_left u (b₁ ^ 2))
  have hc_dvd_u : c₁ ^ 2 ∣ u :=
    hbc_cop.symm.dvd_of_dvd_mul_left ⟨v, hrel_uv⟩
  have hu_eq : u = c₁ ^ 2 := Nat.dvd_antisymm hu_dvd hc_dvd_u
  have hv_dvd : v ∣ b₁ ^ 2 :=
    huv_cop.symm.dvd_of_dvd_mul_right (by rw [hrel_uv]; exact dvd_mul_left v (c₁ ^ 2))
  have hb_dvd_v : b₁ ^ 2 ∣ v :=
    hbc_cop.dvd_of_dvd_mul_left ⟨u, hrel_uv.symm⟩
  have hv_eq : v = b₁ ^ 2 := Nat.dvd_antisymm hv_dvd hb_dvd_v
  rcases hg₁_cases with hg1 | hg3
  · have hA1 : 2 * d₁ ^ 2 + a₁ ^ 2 = c₁ ^ 2 := by simpa [A, u, hg1] using hu_eq
    have hB1 : d₁ ^ 2 + 2 * a₁ ^ 2 = b₁ ^ 2 := by simpa [B, v, hg1] using hv_eq
    have hmod : (b₁ ^ 2 + c₁ ^ 2) % 3 = 0 := by
      have hsum : b₁ ^ 2 + c₁ ^ 2 = 3 * (a₁ ^ 2 + d₁ ^ 2) := by linarith only [hA1, hB1]
      rw [hsum]; omega
    obtain ⟨hb3, hc3⟩ := dvd_three_of_sq_add_sq_mod_three hmod
    have h3 : (3 : ℕ) ∣ 1 := hb₁c₁.gcd_eq_one ▸ Nat.dvd_gcd hb3 hc3
    omega
  · have hA3 : 2 * d₁ ^ 2 + a₁ ^ 2 = 3 * c₁ ^ 2 := by
      calc 2 * d₁ ^ 2 + a₁ ^ 2 = A := rfl
        _ = g₁ * u := hA_eq
        _ = 3 * c₁ ^ 2 := by rw [hg3, hu_eq]
    have hB3 : d₁ ^ 2 + 2 * a₁ ^ 2 = 3 * b₁ ^ 2 := by
      calc d₁ ^ 2 + 2 * a₁ ^ 2 = B := rfl
        _ = g₁ * v := hB_eq
        _ = 3 * b₁ ^ 2 := by rw [hg3, hv_eq]
    have hap1 : a₁ ^ 2 + c₁ ^ 2 = 2 * b₁ ^ 2 := by linarith only [hA3, hB3]
    have hap2 : b₁ ^ 2 + d₁ ^ 2 = 2 * c₁ ^ 2 := by linarith only [hA3, hB3]
    have haP : a₁ ≤ P := by rw [ha₁c₁]; exact Nat.le_mul_of_pos_right a₁ hc₁
    have hdS : d₁ ≤ S := by rw [hb₁d₁]; exact Nat.le_mul_of_pos_left d₁ hb₁
    have hmax : max a₁ d₁ < z := lt_of_le_of_lt (max_le (le_trans haP (le_max_right S P))
      (le_trans hdS (le_max_left S P))) hz
    have ha₁b₁_eq : a₁ = b₁ := ih a₁ b₁ c₁ d₁ hmax hap1 hap2
    have hcb : c₁ = b₁ := by
      have hsq : c₁ ^ 2 = b₁ ^ 2 := by rw [ha₁b₁_eq] at hap1; linarith only [hap1]
      nlinarith only [hsq]
    have hdb : d₁ = b₁ := by
      have hsq : d₁ ^ 2 = b₁ ^ 2 := by rw [hcb] at hap2; linarith only [hap2]
      nlinarith only [hsq]
    have hQR_eq : Q - R = Q + R := by rw [ha₁b₁, hc₁d₁, ha₁b₁_eq, hcb, hdb]
    omega

private lemma coprime_of_sq_add_sq_eq_two_mul
    {u v m n : ℕ} (hu_odd : u % 2 = 1)
    (h1 : u ^ 2 + v ^ 2 = 2 * m ^ 2) (h2 : m ^ 2 + n ^ 2 = 2 * v ^ 2)
    (hprim : ∀ k : ℕ, k ∣ u → k ∣ m → k ∣ v → k ∣ n → k = 1) : u.Coprime v := by
  let k := u.gcd v
  have hku : k ∣ u := Nat.gcd_dvd_left u v
  have hkv : k ∣ v := Nat.gcd_dvd_right u v
  have hk_odd : k % 2 = 1 := by
    by_contra hne
    have hk2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hu2 : 2 ∣ u := dvd_trans hk2 hku
    omega
  have hk2_cop : (k ^ 2).Coprime 2 := by
    refine Nat.Coprime.pow_left 2 ?_
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2k ↦ by omega
  have hk2_2m : k ^ 2 ∣ 2 * m ^ 2 := by
    rw [← h1]
    exact dvd_add (pow_dvd_pow_of_dvd hku 2) (pow_dvd_pow_of_dvd hkv 2)
  have hkm : k ∣ m := (Nat.pow_dvd_pow_iff two_ne_zero).mp (hk2_cop.dvd_of_dvd_mul_left hk2_2m)
  have hkn : k ∣ n := (Nat.pow_dvd_pow_iff two_ne_zero).mp <| by
    have hdvd1 : k ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hkm 2
    have hdvd2 : k ^ 2 ∣ 2 * v ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hkv 2) 2
    exact (Nat.dvd_add_right hdvd1).mp (h2 ▸ hdvd2)
  exact hprim k hku hkm hkv hkn

private lemma not_four_ap_sq_lt
    {w x y z : ℕ} (hwx : w < x) (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2)
    (ih : ∀ w' x' y' z' : ℕ, max w' z' < z →
      w' ^ 2 + y' ^ 2 = 2 * x' ^ 2 → x' ^ 2 + z' ^ 2 = 2 * y' ^ 2 → w' = x') :
    False := by
  have hxy : x < y := by
    have hsq : x ^ 2 < y ^ 2 := by nlinarith only [hwx, h₁]
    nlinarith only [hsq]
  have hyz : y < z := by
    have hsq : y ^ 2 < z ^ 2 := by nlinarith only [hxy, h₂]
    nlinarith only [hsq]
  let g := Nat.gcd w (Nat.gcd x (Nat.gcd y z))
  have hgw : g ∣ w := Nat.gcd_dvd_left _ _
  have hgx : g ∣ x := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgy : g ∣ y := dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgz : g ∣ z := dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hz_pos : 0 < z := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right w
    (Nat.gcd_pos_of_pos_right x (Nat.gcd_pos_of_pos_right y hz_pos))
  have hg_eq_one : g = 1 := by
    by_contra hne
    have hg_gt : 1 < g := by omega
    let w₀ := w / g; let x₀ := x / g; let y₀ := y / g; let z₀ := z / g
    have hw_eq : w = g * w₀ := (Nat.mul_div_cancel' hgw).symm
    have hx_eq : x = g * x₀ := (Nat.mul_div_cancel' hgx).symm
    have hy_eq : y = g * y₀ := (Nat.mul_div_cancel' hgy).symm
    have hz_eq : z = g * z₀ := (Nat.mul_div_cancel' hgz).symm
    have hg2 : 0 < g ^ 2 := pow_pos hg_pos 2
    have h₁₀ : w₀ ^ 2 + y₀ ^ 2 = 2 * x₀ ^ 2 := Nat.eq_of_mul_eq_mul_left hg2 <| by
      calc g ^ 2 * (w₀ ^ 2 + y₀ ^ 2) = (g * w₀) ^ 2 + (g * y₀) ^ 2 := by ring
        _ = w ^ 2 + y ^ 2 := by rw [← hw_eq, ← hy_eq]
        _ = 2 * x ^ 2 := h₁
        _ = 2 * (g * x₀) ^ 2 := by rw [hx_eq]
        _ = g ^ 2 * (2 * x₀ ^ 2) := by ring
    have h₂₀ : x₀ ^ 2 + z₀ ^ 2 = 2 * y₀ ^ 2 := Nat.eq_of_mul_eq_mul_left hg2 <| by
      calc g ^ 2 * (x₀ ^ 2 + z₀ ^ 2) = (g * x₀) ^ 2 + (g * z₀) ^ 2 := by ring
        _ = x ^ 2 + z ^ 2 := by rw [← hx_eq, ← hz_eq]
        _ = 2 * y ^ 2 := h₂
        _ = 2 * (g * y₀) ^ 2 := by rw [hy_eq]
        _ = g ^ 2 * (2 * y₀ ^ 2) := by ring
    have hwz : w < z := by omega
    have hw₀z₀ : w₀ < z₀ := by nlinarith only [hw_eq, hz_eq, hwz, hg_pos]
    have hz₀_lt : max w₀ z₀ < z := by
      rw [max_eq_right hw₀z₀.le]
      exact Nat.div_lt_self hz_pos hg_gt
    have heq₀ : w₀ = x₀ := ih w₀ x₀ y₀ z₀ hz₀_lt h₁₀ h₂₀
    rw [heq₀] at hw_eq
    omega
  have sq_mod2 : ∀ t : ℕ, t ^ 2 % 2 = t % 2 := fun t ↦ by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [sq, Nat.mul_mod, h]
  have hwy_par : w % 2 = y % 2 := by
    have h2 : (w ^ 2 + y ^ 2) % 2 = 0 := by rw [h₁]; omega
    have hw2 := sq_mod2 w; have hy2 := sq_mod2 y; omega
  have hxz_par : x % 2 = z % 2 := by
    have h2 : (x ^ 2 + z ^ 2) % 2 = 0 := by rw [h₂]; omega
    have hx2 := sq_mod2 x; have hz2 := sq_mod2 z; omega
  have hw_odd : w % 2 = 1 := by
    by_contra hne
    have hw_even : w % 2 = 0 := by omega
    have hy_even : y % 2 = 0 := by omega
    obtain ⟨w₁, hw₁⟩ := Nat.dvd_of_mod_eq_zero hw_even
    obtain ⟨y₁, hy₁⟩ := Nat.dvd_of_mod_eq_zero hy_even
    have hx_even : x % 2 = 0 := by
      have : 2 * x ^ 2 = 4 * (w₁ ^ 2 + y₁ ^ 2) := by rw [← h₁, hw₁, hy₁]; ring
      have hx2_even : x ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · exact h
      · simp [sq, Nat.mul_mod, h] at hx2_even
    have hz_even : z % 2 = 0 := by omega
    have h2dvd : 2 ∣ g := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hw_even)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx_even)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hy_even) (Nat.dvd_of_mod_eq_zero hz_even)))
    rw [hg_eq_one] at h2dvd
    omega
  have hy_odd : y % 2 = 1 := by omega
  have hx_odd : x % 2 = 1 := by
    by_contra hne
    have hx_even : x % 2 = 0 := by omega
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w = 2 * w₁ + 1 := ⟨w / 2, by omega⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, y = 2 * y₁ + 1 := ⟨y / 2, by omega⟩
    obtain ⟨x₁, hx₁⟩ := Nat.dvd_of_mod_eq_zero hx_even
    have hmod4 : (2 * w₁ + 1) ^ 2 + (2 * y₁ + 1) ^ 2 = 2 * (2 * x₁) ^ 2 := by
      rw [← hw₁, ← hy₁, ← hx₁]; exact h₁
    have h4 : 4 * (w₁ ^ 2 + w₁ + y₁ ^ 2 + y₁) + 2 = 4 * (2 * x₁ ^ 2) := by linarith
    omega
  have hz_odd : z % 2 = 1 := by omega
  have hcop_wy : w.Coprime y :=
    coprime_of_sq_add_sq_eq_two_mul hw_odd h₁ h₂ fun k hkw hkx hky hkz ↦
      Nat.eq_one_of_dvd_one (hg_eq_one ▸ Nat.dvd_gcd hkw (Nat.dvd_gcd hkx (Nat.dvd_gcd hky hkz)))
  have hcop_xz : x.Coprime z :=
    (coprime_of_sq_add_sq_eq_two_mul hz_odd (by rw [add_comm]; exact h₂)
      (by rw [add_comm]; exact h₁) fun k hkz hky hkx hkw ↦
        Nat.eq_one_of_dvd_one
          (hg_eq_one ▸ Nat.dvd_gcd hkw (Nat.dvd_gcd hkx (Nat.dvd_gcd hky hkz)))).symm
  let a := (y - w) / 2
  let b := (y + w) / 2
  let c := (z - x) / 2
  let d := (z + x) / 2
  have ha_ge : 1 ≤ a := by omega
  have hb_ge : 1 ≤ b := by omega
  have hc_ge : 1 ≤ c := by omega
  have hd_ge : 1 ≤ d := by omega
  have hcop_ab : a.Coprime b := by
    have hdvd_y : a.gcd b ∣ y := by
      have heq : a + b = y := by omega
      exact heq ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    have hdvd_w : a.gcd b ∣ w := by
      have heq : a + w = b := by omega
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left a b)).mp (heq ▸ Nat.gcd_dvd_right a b)
    exact Nat.eq_one_of_dvd_one (hcop_wy.gcd_eq_one ▸ Nat.dvd_gcd hdvd_w hdvd_y)
  have hcop_cd : c.Coprime d := by
    have hdvd_z : c.gcd d ∣ z := by
      have heq : c + d = z := by omega
      exact heq ▸ dvd_add (Nat.gcd_dvd_left c d) (Nat.gcd_dvd_right c d)
    have hdvd_x : c.gcd d ∣ x := by
      have heq : c + x = d := by omega
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left c d)).mp (heq ▸ Nat.gcd_dvd_right c d)
    exact Nat.eq_one_of_dvd_one (hcop_xz.gcd_eq_one ▸ Nat.dvd_gcd hdvd_x hdvd_z)
  have hab_cd : a * b = c * d := by
    have h2a_nat : 2 * a + w = y := by omega
    have h2a : 2 * (a : ℤ) = (y : ℤ) - w := by
      have h : 2 * (a : ℤ) + w = y := by exact_mod_cast h2a_nat
      linarith only [h]
    have h2b : 2 * (b : ℤ) = (y : ℤ) + w := by exact_mod_cast (by omega : 2 * b = y + w)
    have h2c_nat : 2 * c + x = z := by omega
    have h2c : 2 * (c : ℤ) = (z : ℤ) - x := by
      have h : 2 * (c : ℤ) + x = z := by exact_mod_cast h2c_nat
      linarith only [h]
    have h2d : 2 * (d : ℤ) = (z : ℤ) + x := by exact_mod_cast (by omega : 2 * d = z + x)
    have h₁Z : (w : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * (x : ℤ) ^ 2 := by exact_mod_cast h₁
    have h₂Z : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast h₂
    have h4ab : 4 * (a : ℤ) * b = (y : ℤ) ^ 2 - w ^ 2 := by
      calc 4 * (a : ℤ) * b = (2 * a) * (2 * b) := by ring
        _ = ((y : ℤ) - w) * (y + w) := by rw [h2a, h2b]
        _ = (y : ℤ) ^ 2 - w ^ 2 := by ring
    have h4cd : 4 * (c : ℤ) * d = (z : ℤ) ^ 2 - x ^ 2 := by
      calc 4 * (c : ℤ) * d = (2 * c) * (2 * d) := by ring
        _ = ((z : ℤ) - x) * (z + x) := by rw [h2c, h2d]
        _ = (z : ℤ) ^ 2 - x ^ 2 := by ring
    have hZ : (a : ℤ) * b = (c : ℤ) * d := by linarith only [h4ab, h4cd, h₁Z, h₂Z]
    exact_mod_cast hZ
  obtain ⟨p, q, r, s, ha_eq, hb_eq, hc_eq, hd_eq⟩ := Nat.mul_eq_mul_iff_exists_mul.mp hab_cd
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha_eq; omega
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha_eq; omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb_eq; omega
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb_eq; omega
  have hab_cop : (p * q).Coprime (r * s) := by rw [← ha_eq, ← hb_eq]; exact hcop_ab
  have hcd_cop : (p * r).Coprime (q * s) := by rw [← hc_eq, ← hd_eq]; exact hcop_cd
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right] at hab_cop hcd_cop
  have hpr : p.Coprime r := hab_cop.1.1
  have hps : p.Coprime s := hab_cop.1.2
  have hqr : q.Coprime r := hab_cop.2.1
  have hqs : q.Coprime s := hab_cop.2.2
  have hpq : p.Coprime q := hcd_cop.1.1
  have hrs : r.Coprime s := hcd_cop.2.2
  have hwZ : (w : ℤ) = (r : ℤ) * s - p * q := by
    have hnat : a + w = b := by omega
    have h : (a : ℤ) + w = b := by exact_mod_cast hnat
    have haZ : (a : ℤ) = p * q := by exact_mod_cast ha_eq
    have hbZ : (b : ℤ) = r * s := by exact_mod_cast hb_eq
    linarith only [h, haZ, hbZ]
  have hyZ : (y : ℤ) = (r : ℤ) * s + p * q := by
    have hnat : a + b = y := by omega
    have h : (a : ℤ) + b = y := by exact_mod_cast hnat
    have haZ : (a : ℤ) = p * q := by exact_mod_cast ha_eq
    have hbZ : (b : ℤ) = r * s := by exact_mod_cast hb_eq
    linarith only [h, haZ, hbZ]
  have hxZ : (x : ℤ) = (q : ℤ) * s - p * r := by
    have hnat : c + x = d := by omega
    have h : (c : ℤ) + x = d := by exact_mod_cast hnat
    have hcZ : (c : ℤ) = p * r := by exact_mod_cast hc_eq
    have hdZ : (d : ℤ) = q * s := by exact_mod_cast hd_eq
    linarith only [h, hcZ, hdZ]
  have hz_eq : z = q * s + p * r := by
    have : c + d = z := by omega
    omega
  have hrq : r < q := by
    have hprod_qr : ((q : ℤ) - r) * (s + p) = (x : ℤ) - w := by rw [hxZ, hwZ]; ring
    have hsp_pos : (0 : ℤ) < s + p := by positivity
    have hxw_pos : (0 : ℤ) < (x : ℤ) - w := by omega
    have hqr_pos : (0 : ℤ) < (q : ℤ) - r := by nlinarith only [hprod_qr, hsp_pos, hxw_pos]
    omega
  have hmainZ : ((q : ℤ) ^ 2 - (r : ℤ) ^ 2) * ((s : ℤ) ^ 2 - (p : ℤ) ^ 2) =
      2 * (p : ℤ) * q * r * s := by
    have h₁Z : (w : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * (x : ℤ) ^ 2 := by exact_mod_cast h₁
    have h2mainZ : 2 * (((q : ℤ) ^ 2 - (r : ℤ) ^ 2) * ((s : ℤ) ^ 2 - (p : ℤ) ^ 2)) =
        2 * (2 * (p : ℤ) * q * r * s) := by
      calc 2 * (((q : ℤ) ^ 2 - (r : ℤ) ^ 2) * ((s : ℤ) ^ 2 - (p : ℤ) ^ 2))
          = 2 * (q * s - p * r) ^ 2 - (r * s - p * q) ^ 2 - (r * s + p * q) ^ 2 +
              4 * p * q * r * s := by ring
        _ = 2 * (x : ℤ) ^ 2 - (w : ℤ) ^ 2 - (y : ℤ) ^ 2 + 4 * p * q * r * s := by
            rw [← hxZ, ← hwZ, ← hyZ]
        _ = 2 * (2 * (p : ℤ) * q * r * s) := by linarith only [h₁Z]
    linarith only [h2mainZ]
  have hps_lt : p < s := by
    have hqr_pos : (0 : ℤ) < (q : ℤ) ^ 2 - (r : ℤ) ^ 2 := by nlinarith only [hrq]
    have hrhs_pos : (0 : ℤ) < 2 * (p : ℤ) * q * r * s := by positivity
    have hsp_pos : (0 : ℤ) < (s : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
      nlinarith only [hmainZ, hqr_pos, hrhs_pos]
    nlinarith only [hsp_pos]
  have hmain : (q ^ 2 - r ^ 2) * (s ^ 2 - p ^ 2) = 2 * (q * r) * (p * s) := by
    have hqr_le : r ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hrq.le 2
    have hps_le : p ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hps_lt.le 2
    have h1 : (q : ℤ) ^ 2 - (r : ℤ) ^ 2 = ((q ^ 2 - r ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hqr_le]; push_cast; rfl
    have h2 : (s : ℤ) ^ 2 - (p : ℤ) ^ 2 = ((s ^ 2 - p ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hps_le]; push_cast; rfl
    have hZ : ((q ^ 2 - r ^ 2 : ℕ) : ℤ) * ((s ^ 2 - p ^ 2 : ℕ) : ℤ) =
        2 * ((q * r : ℕ) : ℤ) * ((p * s : ℕ) : ℤ) := by
      rw [← h1, ← h2]; push_cast; linarith only [hmainZ]
    exact_mod_cast hZ
  have hcop1 : (q * r).Coprime (q ^ 2 - r ^ 2) := coprime_mul_sub_sq hqr hrq
  have hcop2 : (p * s).Coprime (s ^ 2 - p ^ 2) :=
    mul_comm s p ▸ coprime_mul_sub_sq hps.symm hps_lt
  have hdvd_sp : q * r ∣ s ^ 2 - p ^ 2 := hcop1.dvd_of_dvd_mul_left <| by
    refine ⟨2 * (p * s), ?_⟩; rw [hmain]; ring
  have hdvd_qr : p * s ∣ q ^ 2 - r ^ 2 := hcop2.dvd_of_dvd_mul_right <| by
    refine ⟨2 * (q * r), ?_⟩; rw [hmain]; ring
  obtain ⟨m, hm⟩ := hdvd_qr
  obtain ⟨k, hk⟩ := hdvd_sp
  have hmk : m * k = 2 := by
    have hpos : 0 < (p * s) * (q * r) := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc (m * k) * ((p * s) * (q * r)) = (p * s * m) * (q * r * k) := by ring
      _ = (q ^ 2 - r ^ 2) * (s ^ 2 - p ^ 2) := by rw [← hm, ← hk]
      _ = 2 * ((p * s) * (q * r)) := by rw [hmain]; ring
  have hsplit : (m = 1 ∧ k = 2) ∨ (m = 2 ∧ k = 1) := by
    rcases eq_or_ne m 1 with rfl | hm1
    · left; exact ⟨rfl, by omega⟩
    · have hm_ge : 2 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hmk
        · omega
      have hk1 : k ≤ 1 := by nlinarith only [hmk, hm_ge]
      have hk_ne0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hmk
      have hk_eq : k = 1 := by omega
      right; exact ⟨by nlinarith only [hmk, hk_eq], hk_eq⟩
  have hmax_ps : max s p < z := by
    rw [hz_eq, max_lt_iff]
    exact ⟨by nlinarith only [hq1, hp1, hr1], by nlinarith only [hr1, hq1, hs1]⟩
  have hmax_qr : max q r < z := by
    rw [hz_eq, max_lt_iff]
    exact ⟨by nlinarith only [hs1, hp1, hr1], by nlinarith only [hp1, hq1, hs1]⟩
  rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact four_ap_sq_descent_step ih hr1 hrq hp1 hps_lt hps
      (by simpa [mul_one] using hm) (by rw [hk]; ring) hmax_ps
  · exact four_ap_sq_descent_step ih hp1 hps_lt hr1 hrq hqr.symm
      (by rw [hk, mul_one, mul_comm]) (by rw [hm]; ring) hmax_qr

/-- **Fermat–Euler theorem over $\mathbb{N}$**: there is no nontrivial four-term arithmetic
progression of squares in $\mathbb{N}$. If $w^2 + y^2 = 2 x^2$ and $x^2 + z^2 = 2 y^2$, then
$w = x$. -/
theorem not_four_ap_sq {w x y z : ℕ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) : w = x := by
  suffices h : ∀ M : ℕ, ∀ w x y z : ℕ, max w z ≤ M →
      w ^ 2 + y ^ 2 = 2 * x ^ 2 → x ^ 2 + z ^ 2 = 2 * y ^ 2 → w = x from
    h (max w z) w x y z le_rfl h₁ h₂
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro w' x' y' z' hmax h₁' h₂'
    by_contra hne
    have ih' : ∀ a b c d : ℕ, max a d < M →
        a ^ 2 + c ^ 2 = 2 * b ^ 2 → b ^ 2 + d ^ 2 = 2 * c ^ 2 → a = b :=
      fun a b c d hlt ↦ ih (max a d) hlt a b c d le_rfl
    rcases lt_or_gt_of_ne hne with hwx | hxw
    · have hxy : x' < y' := by
        have hsq : x' ^ 2 < y' ^ 2 := by nlinarith only [hwx, h₁']
        nlinarith only [hsq]
      have hyz : y' < z' := by
        have hsq : y' ^ 2 < z' ^ 2 := by nlinarith only [hxy, h₂']
        nlinarith only [hsq]
      have hz_le : z' ≤ M := (le_max_right w' z').trans hmax
      exact not_four_ap_sq_lt hwx h₁' h₂' fun a b c d hlt ↦ ih' a b c d (lt_of_lt_of_le hlt hz_le)
    · have hzy : z' < y' := by
        have hsq : z' ^ 2 < y' ^ 2 := by
          have hxy : y' ^ 2 < x' ^ 2 := by nlinarith only [hxw, h₁']
          nlinarith only [hxy, h₂']
        nlinarith only [hsq]
      have hyx : y' < x' := by
        have hsq : y' ^ 2 < x' ^ 2 := by nlinarith only [hxw, h₁']
        nlinarith only [hsq]
      have hw_le : w' ≤ M := (le_max_left w' z').trans hmax
      exact not_four_ap_sq_lt hzy (by rw [add_comm]; exact h₂') (by rw [add_comm]; exact h₁')
        fun a b c d hlt ↦ ih' a b c d (lt_of_lt_of_le hlt hw_le)

/-- Every four-term arithmetic progression of squares $w^2, x^2, y^2, z^2$ in $\mathbb{N}$ is
constant ($w = x = y = z$). -/
theorem four_ap_sq_all_eq {w x y z : ℕ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) : w = x ∧ x = y ∧ y = z := by
  have hwx : w = x := not_four_ap_sq h₁ h₂
  have hxy : x = y := by
    have hsq : x ^ 2 = y ^ 2 := by rw [hwx] at h₁; omega
    nlinarith
  have hyz : y = z := by
    have hsq : y ^ 2 = z ^ 2 := by rw [hxy] at h₂; omega
    nlinarith
  exact ⟨hwx, hxy, hyz⟩

/-- Any four natural numbers that are squares and form a four-term arithmetic progression satisfy
$a = b$. -/
theorem not_four_ap_isSquare {a b c d : ℕ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) : a = b := by
  rcases ha.exists_sq with ⟨w, rfl⟩
  rcases hb.exists_sq with ⟨x, rfl⟩
  rcases hc.exists_sq with ⟨y, rfl⟩
  rcases hd.exists_sq with ⟨z, rfl⟩
  rw [not_four_ap_sq h₁ h₂]

/-- Any four natural numbers that are squares and form a four-term arithmetic progression are all
equal ($a = b = c = d$). -/
theorem four_ap_isSquare_all_eq {a b c d : ℕ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) :
    a = b ∧ b = c ∧ c = d := by
  have hab : a = b := not_four_ap_isSquare h₁ h₂ ha hb hc hd
  omega

end Nat

namespace Int

/-- **Fermat–Euler theorem over $\mathbb{Z}$**: if $w^2 + y^2 = 2 x^2$ and $x^2 + z^2 = 2 y^2$ in
$\mathbb{Z}$, then $w^2 = x^2$. -/
theorem not_four_ap_sq {w x y z : ℤ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) : w ^ 2 = x ^ 2 := by
  have hw : (w.natAbs : ℤ) ^ 2 = w ^ 2 := Int.natAbs_sq w
  have hx : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
  have hy : (y.natAbs : ℤ) ^ 2 = y ^ 2 := Int.natAbs_sq y
  have hz : (z.natAbs : ℤ) ^ 2 = z ^ 2 := Int.natAbs_sq z
  have h₁' : w.natAbs ^ 2 + y.natAbs ^ 2 = 2 * x.natAbs ^ 2 := Int.natCast_inj.mp <| by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hw, hy, hx]; exact h₁
  have h₂' : x.natAbs ^ 2 + z.natAbs ^ 2 = 2 * y.natAbs ^ 2 := Int.natCast_inj.mp <| by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hx, hz, hy]; exact h₂
  have heq : w.natAbs = x.natAbs := Nat.not_four_ap_sq h₁' h₂'
  rw [← hw, ← hx, heq]

/-- Every four-term arithmetic progression of squares $w^2, x^2, y^2, z^2$ in $\mathbb{Z}$ has
constant square value ($w^2 = x^2 = y^2 = z^2$). -/
theorem four_ap_sq_all_eq {w x y z : ℤ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    w ^ 2 = x ^ 2 ∧ x ^ 2 = y ^ 2 ∧ y ^ 2 = z ^ 2 := by
  have hwx : w ^ 2 = x ^ 2 := not_four_ap_sq h₁ h₂
  omega

/-- **Fermat–Euler theorem for `IsSquare` over $\mathbb{Z}$**: any four squares $a, b, c, d \in
\mathbb{Z}$ forming an arithmetic progression satisfy $a = b$. -/
theorem not_four_ap_isSquare {a b c d : ℤ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) : a = b := by
  rcases ha.exists_sq with ⟨w, rfl⟩
  rcases hb.exists_sq with ⟨x, rfl⟩
  rcases hc.exists_sq with ⟨y, rfl⟩
  rcases hd.exists_sq with ⟨z, rfl⟩
  exact not_four_ap_sq h₁ h₂

/-- Any four squares $a, b, c, d \in \mathbb{Z}$ forming an arithmetic progression are all equal
($a = b = c = d$). -/
theorem four_ap_isSquare_all_eq {a b c d : ℤ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) :
    a = b ∧ b = c ∧ c = d := by
  have hab : a = b := not_four_ap_isSquare h₁ h₂ ha hb hc hd
  omega

/-- No three consecutive shifts $a, a + d, a + 2 d$ can simultaneously belong to `Int.sqDiffSet d`
for $d \neq 0$. -/
theorem eq_zero_of_mem_sqDiffSet_triple {a d : ℤ} (ha : a ∈ sqDiffSet d)
    (had : a + d ∈ sqDiffSet d) (ha2d : a + 2 * d ∈ sqDiffSet d) : d = 0 := by
  have ha2d_sq : IsSquare (a + 2 * d) := by
    have heq : a + 2 * d = a + d + d := by ring
    rw [heq]
    exact had.2
  have ha3d_sq : IsSquare (a + 3 * d) := by
    have heq : a + 3 * d = a + 2 * d + d := by ring
    rw [heq]
    exact ha2d.2
  have hab : a = a + d := not_four_ap_isSquare (by ring : a + (a + 2 * d) = 2 * (a + d))
    (by ring : (a + d) + (a + 3 * d) = 2 * (a + 2 * d)) ha.1 ha.2 ha2d_sq ha3d_sq
  linarith

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: $1^2, 5^2, 7^2$ form a nontrivial three-term arithmetic
progression of squares ($1 + 49 = 2 \cdot 25$ and $1 \neq 25$). -/
theorem three_ap_isSquare_witness :
    IsSquare (1 : ℤ) ∧ IsSquare (25 : ℤ) ∧ IsSquare (49 : ℤ) ∧
      (1 : ℤ) + 49 = 2 * 25 ∧ (1 : ℤ) ≠ 25 :=
  ⟨⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num, by norm_num⟩

/-- Positive and finiteness witness for `Int.sqDiffSet`: $1 \in \mathrm{sqDiffSet}(15)$ and
`Int.sqDiffSet 15` is finite. -/
theorem one_mem_sqDiffSet_fifteen_and_finite :
    (1 : ℤ) ∈ sqDiffSet 15 ∧ (sqDiffSet 15).Finite :=
  ⟨⟨⟨1, by norm_num⟩, ⟨4, by norm_num⟩⟩, finite_sqDiffSet (by decide)⟩

/-- Sharpness witness for `d ≠ 0`: `Int.sqDiffSet 0` is infinite. -/
theorem infinite_sqDiffSet_zero : (sqDiffSet 0).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (n : ℤ) ^ 2) ?_ fun n ↦ mem_sqDiffSet_zero_iff.mpr (IsSquare.sq (n : ℤ))
  intro m n hmn
  have hnn : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  have hnn' : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have h : (m : ℤ) = (n : ℤ) := by nlinarith
  exact_mod_cast h

/-- Sharpness witness for the bound `u ^ 2 ≤ d.natAbs`: $0 \in \mathrm{sqDiffSet}(4)$ corresponds
to the divisor $u = 2 \in \mathrm{sqDiffSmallDivisors}(4)$ realizing $u^2 = |4|$. -/
theorem zero_mem_sqDiffSet_four :
    (0 : ℤ) ∈ sqDiffSet 4 ∧ 2 ∈ Finset.sqDiffSmallDivisors 4 ∧ (2 : ℕ) ^ 2 = (4 : ℤ).natAbs :=
  ⟨⟨⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩, by decide, by decide⟩

/-- Sharpness witness for the parity filter `(u + d.natAbs / u) % 2 = 0`:
`Int.sqDiffSet 2` is empty. -/
theorem sqDiffSet_two_eq_empty : sqDiffSet 2 = ∅ := by
  have hfin : Finset.sqDiffSetFinset 2 = ∅ := by decide
  rw [← Finset.coe_sqDiffSetFinset (by decide), hfin, Finset.coe_empty]

end Int
