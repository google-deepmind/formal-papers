module

public import PaperLib.AlgebraicTopology.Sphere.HairyBall

/-!
# Radon–Hurwitz Numbers, Adams Clifford Exponents, and Orthogonal Sphere Vector Fields

This module formalizes the classical Radon–Hurwitz function `ψ(n)` (Eckmann 1942, Adams 1962),
its 2-adic arithmetic and Clifford-module exponent `φ(k)`, and the bridge to linearly independent
continuous tangent vector fields on unit spheres via Hurwitz–Radon families of pairwise
anticommuting skew-adjoint complex structures.

## Main declarations

- `TauCeti.radonHurwitzOfVal`: the 2-adic valuation formula `8 * (b / 4) + 2 ^ (b % 4)` for
  `b : ℕ`, with periodicity `radonHurwitzOfVal (b + 4) = radonHurwitzOfVal b + 8`, strict
  monotonicity, and the sharp bound `radonHurwitzOfVal b ≤ 2 ^ b` (equality iff `b ≤ 3`).
- `TauCeti.radonHurwitz`: the Radon–Hurwitz number `ψ(n)` for `n : ℕ` (with totalized default
  `radonHurwitz 0 = 0`), residue laws mod `2, 4, 8, 16`, multiplicative laws
  `radonHurwitz (m * n) = radonHurwitz n` for odd `m` and
  `radonHurwitz (16 * n) = radonHurwitz n + 8`, and the exact characterization
  `radonHurwitz n = n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8` for `n ≠ 0`.
- `TauCeti.adamsCliffordExp`: the Adams Clifford-module count
  `φ(k) = #{j ∈ {1, ..., k} | j ≡ 0, 1, 2, 4 (mod 8)}`, its period-8 recurrence
  `adamsCliffordExp (k + 8) = adamsCliffordExp k + 4`, and the Galois/divisibility equivalences
  `adamsCliffordExp k ≤ b ↔ k < radonHurwitzOfVal b` and
  `2 ^ adamsCliffordExp k ∣ n ↔ k < radonHurwitz n` (`n ≠ 0`).
- `TauCeti.IsLinearlyIndependentSphereTangentFields`: predicate for `k` pointwise linearly
  independent continuous tangent vector fields on `Metric.sphere (0 : E) 1`, with Hairy Ball
  corollaries matching `radonHurwitz n = 1` (odd `n`) and `2 ≤ radonHurwitz n` (even `n`).
- `TauCeti.IsHurwitzRadonFamily`: predicate for `k` pairwise anticommuting skew-adjoint linear
  operators squaring to `-id`, together with the theorem that every Hurwitz–Radon family induces
  orthonormal (hence linearly independent) continuous tangent vector fields on
  `Metric.sphere (0 : E) 1`.
- `TauCeti.complexHurwitzRadonFamily`, `TauCeti.quaternionHurwitzRadonFamily`,
  `TauCeti.octonionHurwitzRadonFamily`: explicit Hurwitz–Radon families realizing
  `radonHurwitz n - 1` linear tangent vector fields for `n = 2, 4, 8` (`k = 1, 3, 7`), alongside
  `[Nontrivial]` negative witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

## References

* Florian Frick, Michael Harrison, *On inscribed trapezoids and affinely 3-regular maps*,
  arXiv:2109.05985 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric Module
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Radon–Hurwitz function on 2-adic valuations -/

section RadonHurwitzOfVal

/-- The Radon–Hurwitz number associated to a 2-adic valuation `b = 4d + c` (`0 ≤ c ≤ 3`), defined
as `8 * d + 2 ^ c`. -/
def radonHurwitzOfVal (b : ℕ) : ℕ :=
  8 * (b / 4) + 2 ^ (b % 4)

/-- Definitional expansion of `TauCeti.radonHurwitzOfVal`. -/
theorem radonHurwitzOfVal_def (b : ℕ) :
    radonHurwitzOfVal b = 8 * (b / 4) + 2 ^ (b % 4) := by rfl

@[simp, grind =]
theorem radonHurwitzOfVal_zero : radonHurwitzOfVal 0 = 1 := by rfl

@[simp, grind =]
theorem radonHurwitzOfVal_one : radonHurwitzOfVal 1 = 2 := by rfl

@[simp, grind =]
theorem radonHurwitzOfVal_two : radonHurwitzOfVal 2 = 4 := by rfl

@[simp, grind =]
theorem radonHurwitzOfVal_three : radonHurwitzOfVal 3 = 8 := by rfl

@[grind =]
theorem radonHurwitzOfVal_four : radonHurwitzOfVal 4 = 9 := by rfl

/-- Bott period-4 recurrence for `TauCeti.radonHurwitzOfVal`: shifting the 2-adic valuation by `4`
increases the Radon–Hurwitz number by `8`. -/
@[simp, grind =]
theorem radonHurwitzOfVal_add_four (b : ℕ) :
    radonHurwitzOfVal (b + 4) = radonHurwitzOfVal b + 8 := by
  rw [radonHurwitzOfVal_def, radonHurwitzOfVal_def, Nat.add_div_right _ (by decide),
    Nat.add_mod_right]
  omega

/-- Explicit evaluation of `TauCeti.radonHurwitzOfVal` at `4 * d + c` for `c < 4`. -/
theorem radonHurwitzOfVal_four_mul_add (d : ℕ) {c : ℕ} (hc : c < 4) :
    radonHurwitzOfVal (4 * d + c) = 8 * d + 2 ^ c := by
  rw [radonHurwitzOfVal_def, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- `TauCeti.radonHurwitzOfVal` is strictly increasing in the 2-adic valuation `b`. -/
theorem strictMono_radonHurwitzOfVal : StrictMono radonHurwitzOfVal := by
  refine strictMono_nat_of_lt_succ fun b ↦ ?_
  rw [radonHurwitzOfVal_def, radonHurwitzOfVal_def]
  have hlt : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hdiv : b = 4 * (b / 4) + b % 4 := (Nat.div_add_mod b 4).symm
  interval_cases hr : b % 4
  · have h1 : (b + 1) / 4 = b / 4 := by omega
    have h2 : (b + 1) % 4 = 1 := by omega
    rw [h1, h2]; norm_num
  · have h1 : (b + 1) / 4 = b / 4 := by omega
    have h2 : (b + 1) % 4 = 2 := by omega
    rw [h1, h2]; norm_num
  · have h1 : (b + 1) / 4 = b / 4 := by omega
    have h2 : (b + 1) % 4 = 3 := by omega
    rw [h1, h2]; norm_num
  · have h1 : (b + 1) / 4 = b / 4 + 1 := by omega
    have h2 : (b + 1) % 4 = 0 := by omega
    rw [h1, h2]; omega

/-- `TauCeti.radonHurwitzOfVal b` is strictly positive for every `b : ℕ`. -/
theorem radonHurwitzOfVal_pos (b : ℕ) : 0 < radonHurwitzOfVal b := by
  rw [radonHurwitzOfVal_def]
  exact Nat.add_pos_right _ (Nat.two_pow_pos _)

/-- `TauCeti.radonHurwitzOfVal b` is bounded above by `2 ^ b` for every `b : ℕ`. -/
theorem radonHurwitzOfVal_le_two_pow (b : ℕ) : radonHurwitzOfVal b ≤ 2 ^ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b < 4
    · interval_cases b <;> decide
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hb)
      rw [Nat.add_comm, radonHurwitzOfVal_add_four, pow_add]
      have hk := ih k (by omega)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      norm_num at *
      omega

/-- `TauCeti.radonHurwitzOfVal b` equals `2 ^ b` if and only if `b ≤ 3`. -/
theorem radonHurwitzOfVal_eq_two_pow_iff (b : ℕ) : radonHurwitzOfVal b = 2 ^ b ↔ b ≤ 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by interval_cases b <;> decide⟩
  by_contra hlt
  have hge : 4 ≤ b := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [Nat.add_comm, radonHurwitzOfVal_add_four, pow_add] at h
  have hk := radonHurwitzOfVal_le_two_pow k
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  norm_num at h
  omega

end RadonHurwitzOfVal

/-! ### The Radon–Hurwitz function on natural numbers -/

section RadonHurwitz

/-- The Radon–Hurwitz number `ψ(n)` for `n : ℕ`: if `n ≠ 0` and `b = v₂(n) = 4d + c` (`0 ≤ c ≤ 3`),
then `ψ(n) = 8d + 2^c`; for `n = 0` it takes the totalized default `0`. -/
def radonHurwitz (n : ℕ) : ℕ :=
  if n = 0 then 0 else radonHurwitzOfVal (padicValNat 2 n)

/-- Definitional expansion of `TauCeti.radonHurwitz`. -/
theorem radonHurwitz_def (n : ℕ) :
    radonHurwitz n = if n = 0 then 0 else radonHurwitzOfVal (padicValNat 2 n) := by rfl

@[simp, grind =]
theorem radonHurwitz_zero : radonHurwitz 0 = 0 := by rfl

/-- Evaluation of `TauCeti.radonHurwitz n` for nonzero `n` via `padicValNat 2 n`. -/
theorem radonHurwitz_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    radonHurwitz n = radonHurwitzOfVal (padicValNat 2 n) := by
  rw [radonHurwitz_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

private lemma padicValNat_two_eq_of_dvd_not_dvd {n b : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ b ∣ n)
    (hndvd : ¬ 2 ^ (b + 1) ∣ n) : padicValNat 2 n = b := by
  rw [Nat.padicValNat_def]
  have hle : b ≤ multiplicity 2 n :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) hn).mp hdvd
  have hlt : ¬ b + 1 ≤ multiplicity 2 n := by
    rwa [← Nat.pow_dvd_iff_le_multiplicity (by decide) hn]
  omega

@[simp, grind =]
theorem radonHurwitz_one : radonHurwitz 1 = 1 := by
  rw [radonHurwitz_of_ne_zero (by decide),
    padicValNat_two_eq_of_dvd_not_dvd (b := 0) (by decide) (by decide) (by decide),
    radonHurwitzOfVal_zero]

@[simp, grind =]
theorem radonHurwitz_two : radonHurwitz 2 = 2 := by
  rw [radonHurwitz_of_ne_zero (by decide),
    padicValNat_two_eq_of_dvd_not_dvd (b := 1) (by decide) (by decide) (by decide),
    radonHurwitzOfVal_one]

@[simp, grind =]
theorem radonHurwitz_four : radonHurwitz 4 = 4 := by
  rw [radonHurwitz_of_ne_zero (by decide),
    padicValNat_two_eq_of_dvd_not_dvd (b := 2) (by decide) (by decide) (by decide),
    radonHurwitzOfVal_two]

@[simp, grind =]
theorem radonHurwitz_eight : radonHurwitz 8 = 8 := by
  rw [radonHurwitz_of_ne_zero (by decide),
    padicValNat_two_eq_of_dvd_not_dvd (b := 3) (by decide) (by decide) (by decide),
    radonHurwitzOfVal_three]

@[simp, grind =]
theorem radonHurwitz_sixteen : radonHurwitz 16 = 9 := by
  rw [radonHurwitz_of_ne_zero (by decide),
    padicValNat_two_eq_of_dvd_not_dvd (b := 4) (by decide) (by decide) (by decide),
    radonHurwitzOfVal_four]

/-- Every odd natural number `n` has `radonHurwitz n = 1`. -/
theorem radonHurwitz_of_odd {n : ℕ} (hn : n % 2 = 1) : radonHurwitz n = 1 := by
  have hne : n ≠ 0 := by omega
  rw [radonHurwitz_of_ne_zero hne,
    padicValNat_two_eq_of_dvd_not_dvd (b := 0) hne (one_dvd n) (by omega),
    radonHurwitzOfVal_zero]

/-- Every natural number `n ≡ 2 (mod 4)` has `radonHurwitz n = 2`. -/
theorem radonHurwitz_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) : radonHurwitz n = 2 := by
  have hne : n ≠ 0 := by omega
  rw [radonHurwitz_of_ne_zero hne,
    padicValNat_two_eq_of_dvd_not_dvd (b := 1) hne (by omega) (by omega),
    radonHurwitzOfVal_one]

/-- Every natural number `n ≡ 4 (mod 8)` has `radonHurwitz n = 4`. -/
theorem radonHurwitz_of_mod_eight_eq_four {n : ℕ} (hn : n % 8 = 4) : radonHurwitz n = 4 := by
  have hne : n ≠ 0 := by omega
  rw [radonHurwitz_of_ne_zero hne,
    padicValNat_two_eq_of_dvd_not_dvd (b := 2) hne (by omega) (by omega),
    radonHurwitzOfVal_two]

/-- Every natural number `n ≡ 8 (mod 16)` has `radonHurwitz n = 8`. -/
theorem radonHurwitz_of_mod_sixteen_eq_eight {n : ℕ} (hn : n % 16 = 8) : radonHurwitz n = 8 := by
  have hne : n ≠ 0 := by omega
  rw [radonHurwitz_of_ne_zero hne,
    padicValNat_two_eq_of_dvd_not_dvd (b := 3) hne (by omega) (by omega),
    radonHurwitzOfVal_three]

/-- Multiplying `n` by an odd natural number `m` preserves `TauCeti.radonHurwitz`. -/
theorem radonHurwitz_mul_odd {m : ℕ} (hm : m % 2 = 1) (n : ℕ) :
    radonHurwitz (m * n) = radonHurwitz n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hm0 : m ≠ 0 := by omega
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn
    rw [radonHurwitz_of_ne_zero hmn, radonHurwitz_of_ne_zero hn]
    congr 1
    have hcop : Nat.Coprime (2 ^ (padicValNat 2 n + 1)) m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
    refine padicValNat_two_eq_of_dvd_not_dvd hmn ?_ ?_
    · exact dvd_mul_of_dvd_right
        ((Nat.pow_dvd_iff_le_multiplicity (by decide) hn).mpr (by rw [← Nat.padicValNat_def])) m
    · intro hdvd
      rw [Nat.mul_comm] at hdvd
      have hdvd' : 2 ^ (padicValNat 2 n + 1) ∣ n := hcop.dvd_of_dvd_mul_right hdvd
      have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide) hn).mp hdvd'
      rw [← Nat.padicValNat_def] at hle
      omega

/-- Multiplying a nonzero `n` by `16` increases `TauCeti.radonHurwitz` by `8`. -/
theorem radonHurwitz_mul_sixteen {n : ℕ} (hn : n ≠ 0) :
    radonHurwitz (16 * n) = radonHurwitz n + 8 := by
  have h16n : 16 * n ≠ 0 := Nat.mul_ne_zero (by decide) hn
  rw [radonHurwitz_of_ne_zero h16n, radonHurwitz_of_ne_zero hn]
  have hval : padicValNat 2 (16 * n) = padicValNat 2 n + 4 := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, show (16 : ℕ) = 2 ^ 4 by decide,
      multiplicity_base_pow_mul (by decide) hn 4]
  rw [hval, radonHurwitzOfVal_add_four]

/-- On powers of `2`, `TauCeti.radonHurwitz (2 ^ b)` equals `TauCeti.radonHurwitzOfVal b`. -/
@[simp, grind =]
theorem radonHurwitz_two_pow (b : ℕ) : radonHurwitz (2 ^ b) = radonHurwitzOfVal b := by
  rw [radonHurwitz_of_ne_zero (pow_ne_zero b (by decide)), Nat.padicValNat_def,
    multiplicity_base_pow (by decide) b]

/-- `TauCeti.radonHurwitz n ≤ n` for every `n : ℕ`. -/
theorem radonHurwitz_le_self (n : ℕ) : radonHurwitz n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [radonHurwitz_of_ne_zero hn]
    have hdvd : 2 ^ padicValNat 2 n ∣ n := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 n
    exact (radonHurwitzOfVal_le_two_pow _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)

/-- For nonzero `n`, `radonHurwitz n = n` holds if and only if `n ∈ {1, 2, 4, 8}`, corresponding
to the four classical real division algebras `ℝ, ℂ, ℍ, 𝕆`. -/
theorem radonHurwitz_eq_self_iff {n : ℕ} (hn : n ≠ 0) :
    radonHurwitz n = n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [radonHurwitz_of_ne_zero hn] at h
    set b := padicValNat 2 n
    have h1 : radonHurwitzOfVal b ≤ 2 ^ b := radonHurwitzOfVal_le_two_pow b
    have h2 : 2 ^ b ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (by rw [show b = multiplicity 2 n from Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 n)
    have heq1 : radonHurwitzOfVal b = 2 ^ b := le_antisymm h1 (h.symm ▸ h2)
    have heq2 : n = 2 ^ b := le_antisymm (h ▸ h1) h2
    have hb : b ≤ 3 := (radonHurwitzOfVal_eq_two_pow_iff b).mp heq1
    rw [heq2]
    interval_cases b <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Every positive natural number `n` has `1 ≤ radonHurwitz n`. -/
theorem one_le_radonHurwitz {n : ℕ} (hn : 0 < n) : 1 ≤ radonHurwitz n := by
  rw [radonHurwitz_of_ne_zero hn.ne']
  exact radonHurwitzOfVal_pos _

/-- For positive `n`, `2 ≤ radonHurwitz n` holds if and only if `n` is even. -/
theorem two_le_radonHurwitz_iff {n : ℕ} (hn : 0 < n) : 2 ≤ radonHurwitz n ↔ Even n := by
  rw [radonHurwitz_of_ne_zero hn.ne']
  have hge : 2 ≤ radonHurwitzOfVal (padicValNat 2 n) ↔ 1 ≤ padicValNat 2 n := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra h0
      have hz : padicValNat 2 n = 0 := by omega
      rw [hz, radonHurwitzOfVal_zero] at h
      omega
    · simpa [radonHurwitzOfVal_one] using strictMono_radonHurwitzOfVal.monotone h
  rw [hge, Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne', pow_one,
    even_iff_two_dvd]

/-- `TauCeti.radonHurwitz` is monotone in the 2-adic valuation for nonzero natural numbers. -/
theorem radonHurwitz_le_of_padicValNat_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : padicValNat 2 m ≤ padicValNat 2 n) : radonHurwitz m ≤ radonHurwitz n := by
  rw [radonHurwitz_of_ne_zero hm, radonHurwitz_of_ne_zero hn]
  exact strictMono_radonHurwitzOfVal.monotone h

end RadonHurwitz

/-! ### Adams Clifford-module exponent and Galois divisibility equivalence -/

section AdamsCliffordExp

/-- The Adams Clifford-module exponent `φ(k) = #{j ∈ {1, ..., k} | j ≡ 0, 1, 2, 4 (mod 8)}`,
giving the minimal `2`-power exponent `b` such that `ℝ^{2^b}` admits a `Cl_k`-module structure. -/
def adamsCliffordExp (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun j ↦ j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 4)).card

/-- Definitional expansion of `TauCeti.adamsCliffordExp`. -/
theorem adamsCliffordExp_def (k : ℕ) :
    adamsCliffordExp k =
      ((Finset.Icc 1 k).filter (fun j ↦ j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 4)).card := by
  rfl

private lemma adamsCliffordExp_succ (k : ℕ) :
    adamsCliffordExp (k + 1) =
      adamsCliffordExp k +
        if (k + 1) % 8 = 0 ∨ (k + 1) % 8 = 1 ∨ (k + 1) % 8 = 2 ∨ (k + 1) % 8 = 4 then 1 else 0 := by
  rw [adamsCliffordExp_def, adamsCliffordExp_def]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · simp

@[simp, grind =]
theorem adamsCliffordExp_zero : adamsCliffordExp 0 = 0 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_one : adamsCliffordExp 1 = 1 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_two : adamsCliffordExp 2 = 2 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_three : adamsCliffordExp 3 = 2 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_four : adamsCliffordExp 4 = 3 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_five : adamsCliffordExp 5 = 3 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_six : adamsCliffordExp 6 = 3 := by
  rw [adamsCliffordExp_def]; decide

@[simp, grind =]
theorem adamsCliffordExp_seven : adamsCliffordExp 7 = 3 := by
  rw [adamsCliffordExp_def]; decide

@[grind =]
theorem adamsCliffordExp_eight : adamsCliffordExp 8 = 4 := by
  rw [adamsCliffordExp_def]; decide

/-- Bott period-8 recurrence for `TauCeti.adamsCliffordExp`: increasing `k` by `8` increases
`φ(k)` by `4`. -/
@[simp, grind =]
theorem adamsCliffordExp_add_eight (k : ℕ) :
    adamsCliffordExp (k + 8) = adamsCliffordExp k + 4 := by
  have hstep : ∀ m, adamsCliffordExp (m + 8) = adamsCliffordExp m + 4 := by
    intro m
    induction m with
    | zero => simp [adamsCliffordExp_eight]
    | succ m ih =>
      rw [show m + 1 + 8 = m + 8 + 1 by omega, adamsCliffordExp_succ, ih, adamsCliffordExp_succ]
      have hmod : (m + 8 + 1) % 8 = (m + 1) % 8 := by omega
      rw [hmod]
      omega
  exact hstep k

/-- Exact Galois connection between `TauCeti.adamsCliffordExp` and `TauCeti.radonHurwitzOfVal`:
`φ(k) ≤ b` if and only if `k < ψ(2^b)`. -/
theorem adamsCliffordExp_le_iff (k b : ℕ) :
    adamsCliffordExp k ≤ b ↔ k < radonHurwitzOfVal b := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    by_cases hk : k < 8
    · by_cases hb : b < 4
      · interval_cases k <;> interval_cases b <;> simp
      · have hle : adamsCliffordExp k ≤ 3 := by interval_cases k <;> simp
        have hlt : 8 < radonHurwitzOfVal b := by
          have := strictMono_radonHurwitzOfVal.monotone (show 4 ≤ b by omega)
          rw [radonHurwitzOfVal_four] at this
          omega
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
      rw [Nat.add_comm 8 m, adamsCliffordExp_add_eight]
      by_cases hb : b < 4
      · have hrh : radonHurwitzOfVal b ≤ 8 := by
          interval_cases b <;> simp
        exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hb)
        rw [Nat.add_comm 4 d, radonHurwitzOfVal_add_four]
        have := ih m (by omega) d
        omega

/-- Divisibility characterization of the Radon–Hurwitz bound: for any nonzero `n`, `2 ^ φ(k)`
divides `n` if and only if `k < radonHurwitz n`. -/
theorem two_pow_adamsCliffordExp_dvd_iff {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    2 ^ adamsCliffordExp k ∣ n ↔ k < radonHurwitz n := by
  rw [radonHurwitz_of_ne_zero hn, Nat.pow_dvd_iff_le_multiplicity (by decide) hn,
    ← Nat.padicValNat_def, adamsCliffordExp_le_iff]

end AdamsCliffordExp

/-! ### Linearly independent tangent vector fields on unit spheres -/

section LinearlyIndependentTangentFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `k`-tuple `V` of maps `sphere (0 : E) 1 → E` is a family of linearly independent continuous
tangent vector fields if each `V i` is a continuous sphere tangent field and for every point
`x : sphere (0 : E) 1`, the vectors `V 0 x, ..., V (k - 1) x` are linearly independent over `ℝ`. -/
def IsLinearlyIndependentSphereTangentFields (k : ℕ) (V : Fin k → sphere (0 : E) 1 → E) : Prop :=
  (∀ i, IsSphereTangentField (V i)) ∧ ∀ x : sphere (0 : E) 1, LinearIndependent ℝ (fun i ↦ V i x)

/-- Characterization of `TauCeti.IsLinearlyIndependentSphereTangentFields`. -/
@[grind =]
theorem isLinearlyIndependentSphereTangentFields_iff {k : ℕ} {V : Fin k → sphere (0 : E) 1 → E} :
    IsLinearlyIndependentSphereTangentFields k V ↔
      (∀ i, IsSphereTangentField (V i)) ∧
        ∀ x : sphere (0 : E) 1, LinearIndependent ℝ (fun i ↦ V i x) := Iff.rfl

/-- Every component of a linearly independent family of sphere tangent fields is a continuous
sphere tangent field. -/
theorem IsLinearlyIndependentSphereTangentFields.isSphereTangentField {k : ℕ}
    {V : Fin k → sphere (0 : E) 1 → E} (hV : IsLinearlyIndependentSphereTangentFields k V)
    (i : Fin k) : IsSphereTangentField (V i) :=
  hV.1 i

/-- At every point `x` of the unit sphere, the values of a linearly independent family of tangent
vector fields are linearly independent over `ℝ`. -/
theorem IsLinearlyIndependentSphereTangentFields.linearIndependent {k : ℕ}
    {V : Fin k → sphere (0 : E) 1 → E} (hV : IsLinearlyIndependentSphereTangentFields k V)
    (x : sphere (0 : E) 1) : LinearIndependent ℝ (fun i ↦ V i x) :=
  hV.2 x

/-- The empty (`k = 0`) tuple of sphere tangent fields is vacuously linearly independent. -/
@[simp]
theorem isLinearlyIndependentSphereTangentFields_zero (V : Fin 0 → sphere (0 : E) 1 → E) :
    IsLinearlyIndependentSphereTangentFields 0 V :=
  ⟨fun i ↦ Fin.elim0 i, fun _ ↦ linearIndependent_empty_type⟩

/-- A `1`-tuple of sphere tangent fields is linearly independent if and only if its unique component
is nowhere-vanishing. -/
theorem isLinearlyIndependentSphereTangentFields_one_iff {V : Fin 1 → sphere (0 : E) 1 → E} :
    IsLinearlyIndependentSphereTangentFields 1 V ↔ IsNowhereVanishingSphereTangentField (V 0) := by
  rw [isLinearlyIndependentSphereTangentFields_iff, isNowhereVanishingSphereTangentField_iff]
  refine ⟨fun ⟨ht, hli⟩ ↦ ⟨ht 0, fun x ↦ (hli x).ne_zero 0⟩,
    fun ⟨ht, hne⟩ ↦ ⟨fun i ↦ ?_, fun x ↦ ?_⟩⟩
  · simpa [Fin.eq_zero i] using ht
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.eq_zero i]
    rw [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.mp hg).resolve_right (hne x)

/-- Existence of `1` linearly independent continuous tangent vector field on `sphere (0 : E) 1`
is equivalent to existence of a nowhere-vanishing continuous tangent vector field. -/
theorem exists_isLinearlyIndependentSphereTangentFields_one_iff :
    (∃ V : Fin 1 → sphere (0 : E) 1 → E, IsLinearlyIndependentSphereTangentFields 1 V) ↔
      ∃ V : sphere (0 : E) 1 → E, IsNowhereVanishingSphereTangentField V := by
  refine ⟨fun ⟨V, hV⟩ ↦ ⟨V 0, isLinearlyIndependentSphereTangentFields_one_iff.mp hV⟩,
    fun ⟨V, hV⟩ ↦ ⟨fun _ ↦ V, isLinearlyIndependentSphereTangentFields_one_iff.mpr hV⟩⟩

/-- Truncating a family of `k` linearly independent sphere tangent fields to the first `m ≤ k`
fields preserves linear independence. -/
theorem IsLinearlyIndependentSphereTangentFields.of_le {m k : ℕ} (hmk : m ≤ k)
    {V : Fin k → sphere (0 : E) 1 → E} (hV : IsLinearlyIndependentSphereTangentFields k V) :
    IsLinearlyIndependentSphereTangentFields m (fun i ↦ V (Fin.castLE hmk i)) :=
  ⟨fun i ↦ hV.isSphereTangentField (Fin.castLE hmk i),
    fun x ↦ (hV.linearIndependent x).comp (Fin.castLE hmk) (Fin.castLE_injective hmk)⟩

/-- Monotonicity in `k` of the existence of `k` linearly independent sphere tangent fields. -/
theorem exists_isLinearlyIndependentSphereTangentFields_of_le {m k : ℕ} (hmk : m ≤ k)
    (h : ∃ V : Fin k → sphere (0 : E) 1 → E, IsLinearlyIndependentSphereTangentFields k V) :
    ∃ V : Fin m → sphere (0 : E) 1 → E, IsLinearlyIndependentSphereTangentFields m V :=
  let ⟨V, hV⟩ := h
  ⟨fun i ↦ V (Fin.castLE hmk i), hV.of_le hmk⟩

end LinearlyIndependentTangentFields

section HairyBallRadonBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- When `radonHurwitz (Module.finrank ℝ E) = 1` (equivalently, `Module.finrank ℝ E` is odd),
`sphere (0 : E) 1` admits no `k ≥ 1` linearly independent continuous tangent vector fields. -/
theorem not_exists_isLinearlyIndependentSphereTangentFields_of_radonHurwitz_eq_one
    (hrh : radonHurwitz (Module.finrank ℝ E) = 1) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ V : Fin k → sphere (0 : E) 1 → E, IsLinearlyIndependentSphereTangentFields k V := by
  intro hex
  have hex1 := exists_isLinearlyIndependentSphereTangentFields_of_le hk hex
  have heven : Even (Module.finrank ℝ E) :=
    exists_isNowhereVanishingSphereTangentField_iff.mp
      (exists_isLinearlyIndependentSphereTangentFields_one_iff.mp hex1)
  have hge : 2 ≤ radonHurwitz (Module.finrank ℝ E) :=
    (two_le_radonHurwitz_iff Module.finrank_pos).mpr heven
  omega

/-- When `2 ≤ radonHurwitz (Module.finrank ℝ E)` (equivalently, `Module.finrank ℝ E` is even),
`sphere (0 : E) 1` admits at least `1` linearly independent continuous tangent vector field. -/
theorem exists_isLinearlyIndependentSphereTangentFields_one_of_two_le_radonHurwitz
    (hrh : 2 ≤ radonHurwitz (Module.finrank ℝ E)) :
    ∃ V : Fin 1 → sphere (0 : E) 1 → E, IsLinearlyIndependentSphereTangentFields 1 V :=
  exists_isLinearlyIndependentSphereTangentFields_one_iff.mpr
    (exists_isNowhereVanishingSphereTangentField_iff.mpr
      ((two_le_radonHurwitz_iff Module.finrank_pos).mp hrh))

end HairyBallRadonBridge

/-! ### Hurwitz–Radon operator families and explicit division-algebra tangent fields -/

section HurwitzRadonFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `k`-tuple `J : Fin k → E →ₗ[ℝ] E` of real linear operators is a *Hurwitz–Radon family* if
each `J i` is skew-adjoint (`⟪J i x, y⟫ = -⟪x, J i y⟫`), squares to `-id` (`J i (J i x) = -x`),
and distinct operators anticommute (`J i (J j x) + J j (J i x) = 0`). -/
def IsHurwitzRadonFamily (k : ℕ) (J : Fin k → E →ₗ[ℝ] E) : Prop :=
  (∀ i x y, ⟪J i x, y⟫ = -⟪x, J i y⟫) ∧
    (∀ i x, J i (J i x) = -x) ∧
    (∀ i j, i ≠ j → ∀ x, J i (J j x) + J j (J i x) = 0)

/-- Characterization of `TauCeti.IsHurwitzRadonFamily`. -/
@[grind =]
theorem isHurwitzRadonFamily_iff {k : ℕ} {J : Fin k → E →ₗ[ℝ] E} :
    IsHurwitzRadonFamily k J ↔
      (∀ i x y, ⟪J i x, y⟫ = -⟪x, J i y⟫) ∧
        (∀ i x, J i (J i x) = -x) ∧
        (∀ i j, i ≠ j → ∀ x, J i (J j x) + J j (J i x) = 0) := Iff.rfl

/-- Every operator in a Hurwitz–Radon family is skew-adjoint. -/
theorem IsHurwitzRadonFamily.skew_adjoint {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) (i : Fin k) (x y : E) : ⟪J i x, y⟫ = -⟪x, J i y⟫ :=
  hJ.1 i x y

/-- Every operator in a Hurwitz–Radon family squares to `-id`. -/
theorem IsHurwitzRadonFamily.sq_eq_neg {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) (i : Fin k) (x : E) : J i (J i x) = -x :=
  hJ.2.1 i x

/-- Distinct operators in a Hurwitz–Radon family anticommute. -/
theorem IsHurwitzRadonFamily.anticomm {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) {i j : Fin k} (hij : i ≠ j) (x : E) :
    J i (J j x) + J j (J i x) = 0 :=
  hJ.2.2 i j hij x

/-- Every operator in a Hurwitz–Radon family maps any vector `x` to a vector orthogonal to `x`. -/
theorem IsHurwitzRadonFamily.inner_self_eq_zero {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) (i : Fin k) (x : E) : ⟪x, J i x⟫ = 0 := by
  have h1 : ⟪J i x, x⟫ = -⟪x, J i x⟫ := hJ.skew_adjoint i x x
  rw [real_inner_comm] at h1
  linarith

/-- Every operator in a Hurwitz–Radon family is an isometry (`‖J i x‖ = ‖x‖`). -/
theorem IsHurwitzRadonFamily.norm_apply {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) (i : Fin k) (x : E) : ‖J i x‖ = ‖x‖ := by
  have hsq : ‖J i x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hJ.skew_adjoint i x (J i x), hJ.sq_eq_neg i x, inner_neg_right, neg_neg]
  nlinarith [norm_nonneg (J i x), norm_nonneg x]

/-- Distinct operators in a Hurwitz–Radon family map any vector `x` to orthogonal vectors. -/
theorem IsHurwitzRadonFamily.inner_apply_eq_zero {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) {i j : Fin k} (hij : i ≠ j) (x : E) :
    ⟪J i x, J j x⟫ = 0 := by
  have h1 : ⟪J i x, J j x⟫ = -⟪x, J i (J j x)⟫ := hJ.skew_adjoint i x (J j x)
  have h2 : ⟪J j x, J i x⟫ = -⟪x, J j (J i x)⟫ := hJ.skew_adjoint j x (J i x)
  have hsum : ⟪x, J i (J j x) + J j (J i x)⟫ = 0 := by
    rw [hJ.anticomm hij x, inner_zero_right]
  rw [inner_add_right] at hsum
  rw [real_inner_comm] at h2
  linarith

/-- At every unit vector `x : sphere (0 : E) 1`, a Hurwitz–Radon family evaluates to an orthonormal
family of tangent vectors. -/
theorem IsHurwitzRadonFamily.orthonormal_on_sphere {k : ℕ} {J : Fin k → E →ₗ[ℝ] E}
    (hJ : IsHurwitzRadonFamily k J) (x : sphere (0 : E) 1) :
    Orthonormal ℝ (fun i ↦ J i (x : E)) := by
  refine ⟨fun i ↦ ?_, fun _ _ hij ↦ hJ.inner_apply_eq_zero hij x⟩
  rw [hJ.norm_apply i (x : E), mem_sphere_zero_iff_norm.mp x.property]

/-- On any finite-dimensional real inner product space `E`, every Hurwitz–Radon family of `k`
linear operators induces `k` linearly independent continuous tangent vector fields on
`sphere (0 : E) 1`. -/
theorem IsHurwitzRadonFamily.isLinearlyIndependentSphereTangentFields [FiniteDimensional ℝ E]
    {k : ℕ} {J : Fin k → E →ₗ[ℝ] E} (hJ : IsHurwitzRadonFamily k J) :
    IsLinearlyIndependentSphereTangentFields k (fun i (x : sphere (0 : E) 1) ↦ J i (x : E)) := by
  refine ⟨fun i ↦ isSphereTangentField_iff.mpr ⟨?_, fun x ↦ hJ.inner_self_eq_zero i (x : E)⟩,
    fun x ↦ (hJ.orthonormal_on_sphere x).linearIndependent⟩
  exact (J i).continuous_of_finiteDimensional.comp continuous_subtypeVal

end HurwitzRadonFamily

section DivisionAlgebraWitnesses

/-- Helper constructing a signed-permutation linear map on `EuclideanSpace ℝ (Fin d)` from a sign
table `s : Fin d → ℝ` and an index map `p : Fin d → Fin d`. -/
private def signedPermLinearMap {d : ℕ} (s : Fin d → ℝ) (p : Fin d → Fin d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun r ↦ s r * x (p r)
  map_add' x y := by
    ext r
    simp only [PiLp.add_apply]
    ring
  map_smul' c x := by
    ext r
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private lemma signedPermLinearMap_apply {d : ℕ} (s : Fin d → ℝ) (p : Fin d → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    signedPermLinearMap s p x r = s r * x (p r) := rfl

/-- Combinatorial sufficient condition for a family of signed-permutation linear maps on
`EuclideanSpace ℝ (Fin d)` to form a Hurwitz–Radon family. -/
private lemma isHurwitzRadonFamily_signedPerm {d k : ℕ} (s : Fin k → Fin d → ℝ)
    (p : Fin k → Fin d → Fin d)
    (hinv : ∀ i r, p i (p i r) = r)
    (hsq : ∀ i r, s i r * s i (p i r) = -1)
    (hskew : ∀ i r, s i (p i r) = -s i r)
    (hcomm : ∀ i j, i ≠ j → ∀ r, p i (p j r) = p j (p i r))
    (hanti : ∀ i j, i ≠ j → ∀ r, s i r * s j (p i r) + s j r * s i (p j r) = 0) :
    IsHurwitzRadonFamily k (fun i ↦ signedPermLinearMap (s i) (p i)) := by
  refine ⟨fun i x y ↦ ?_, fun i x ↦ ?_, fun i j hij x ↦ ?_⟩
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, signedPermLinearMap_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ ↦ p i r) (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ r₂ _ h ↦ by simpa [hinv i] using congrArg (p i) h)
      (fun r _ ↦ ⟨p i r, Finset.mem_univ _, hinv i r⟩) (fun r _ ↦ ?_)
    rw [hinv i r, hskew i r]
    ring
  · ext r
    simp only [signedPermLinearMap_apply, PiLp.neg_apply]
    rw [hinv i r, ← mul_assoc, hsq i r]
    ring
  · ext r
    simp only [PiLp.add_apply, signedPermLinearMap_apply, PiLp.zero_apply]
    rw [hcomm i j hij r]
    have ha := hanti i j hij r
    calc s i r * (s j (p i r) * x (p j (p i r))) + s j r * (s i (p j r) * x (p j (p i r)))
        = (s i r * s j (p i r) + s j r * s i (p j r)) * x (p j (p i r)) := by ring
      _ = 0 := by rw [ha, zero_mul]

/-! #### Complex structure on `ℝ²` (`k = 1 = ψ(2) - 1`) -/

private def complexSign : Fin 1 → Fin 2 → ℝ
  | 0, 0 => -1
  | 0, 1 => 1

private def complexPerm : Fin 1 → Fin 2 → Fin 2
  | 0, 0 => 1
  | 0, 1 => 0

/-- Explicit Hurwitz–Radon family of size `1 = radonHurwitz 2 - 1` on `EuclideanSpace ℝ (Fin 2)`,
induced by multiplication by `i ∈ ℂ`: `(x₀, x₁) ↦ (-x₁, x₀)`. -/
def complexHurwitzRadonFamily :
    Fin 1 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ signedPermLinearMap (complexSign i) (complexPerm i)

/-- Coordinate evaluation of `TauCeti.complexHurwitzRadonFamily`. -/
@[simp, grind =]
theorem complexHurwitzRadonFamily_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    complexHurwitzRadonFamily 0 x 0 = -x 1 := by
  change (-1 : ℝ) * x 1 = -x 1
  ring

/-- Second coordinate evaluation of `TauCeti.complexHurwitzRadonFamily`. -/
@[simp, grind =]
theorem complexHurwitzRadonFamily_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    complexHurwitzRadonFamily 0 x 1 = x 0 := by
  change (1 : ℝ) * x 0 = x 0
  ring

/-- `TauCeti.complexHurwitzRadonFamily` is a Hurwitz–Radon family of size `1` on `ℝ²`. -/
theorem isHurwitzRadonFamily_complex : IsHurwitzRadonFamily 1 complexHurwitzRadonFamily := by
  refine isHurwitzRadonFamily_signedPerm complexSign complexPerm ?_ ?_ ?_ ?_ ?_
  · intro i r; fin_cases i; fin_cases r <;> rfl
  · intro i r; fin_cases i; fin_cases r <;> norm_num [complexSign, complexPerm]
  · intro i r; fin_cases i; fin_cases r <;> norm_num [complexSign, complexPerm]
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

/-- `S¹ = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` admits `1 = radonHurwitz 2 - 1` linearly
independent continuous tangent vector fields. -/
theorem exists_isLinearlyIndependentSphereTangentFields_fin_two :
    ∃ V : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2),
      IsLinearlyIndependentSphereTangentFields 1 V :=
  ⟨_, isHurwitzRadonFamily_complex.isLinearlyIndependentSphereTangentFields⟩

/-! #### Quaternionic structure on `ℝ⁴` (`k = 3 = ψ(4) - 1`) -/

private def quatSignInt : Fin 3 → Fin 4 → Int
  | 0, 0 => -1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => 1
  | 1, 0 => -1 | 1, 1 => 1  | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => 1

private def quatPerm (i : Fin 3) (r : Fin 4) : Fin 4 :=
  ⟨(r.val ^^^ (i.val + 1)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Explicit Hurwitz–Radon family of size `3 = radonHurwitz 4 - 1` on `EuclideanSpace ℝ (Fin 4)`,
induced by left multiplication by the imaginary quaternions `i, j, k ∈ ℍ`. -/
def quaternionHurwitzRadonFamily :
    Fin 3 → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  fun i ↦ signedPermLinearMap (fun r ↦ (quatSignInt i r : ℝ)) (quatPerm i)

/-- Coordinate evaluation of `TauCeti.quaternionHurwitzRadonFamily` at `0` (`i ∈ ℍ`). -/
@[simp, grind =]
theorem quaternionHurwitzRadonFamily_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    quaternionHurwitzRadonFamily 0 x = WithLp.toLp 2 fun
      | 0 => -x 1
      | 1 => x 0
      | 2 => -x 3
      | 3 => x 2 := by
  ext r
  fin_cases r <;> simp [quaternionHurwitzRadonFamily, signedPermLinearMap_apply, quatSignInt,
    quatPerm]

/-- Coordinate evaluation of `TauCeti.quaternionHurwitzRadonFamily` at `1` (`j ∈ ℍ`). -/
@[simp, grind =]
theorem quaternionHurwitzRadonFamily_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    quaternionHurwitzRadonFamily 1 x = WithLp.toLp 2 fun
      | 0 => -x 2
      | 1 => x 3
      | 2 => x 0
      | 3 => -x 1 := by
  ext r
  fin_cases r <;> simp [quaternionHurwitzRadonFamily, signedPermLinearMap_apply, quatSignInt,
    quatPerm]

/-- Coordinate evaluation of `TauCeti.quaternionHurwitzRadonFamily` at `2` (`k ∈ ℍ`). -/
@[simp, grind =]
theorem quaternionHurwitzRadonFamily_apply_two (x : EuclideanSpace ℝ (Fin 4)) :
    quaternionHurwitzRadonFamily 2 x = WithLp.toLp 2 fun
      | 0 => -x 3
      | 1 => -x 2
      | 2 => x 1
      | 3 => x 0 := by
  ext r
  fin_cases r <;> simp [quaternionHurwitzRadonFamily, signedPermLinearMap_apply, quatSignInt,
    quatPerm]

/-- `TauCeti.quaternionHurwitzRadonFamily` is a Hurwitz–Radon family of size `3` on `ℝ⁴`. -/
theorem isHurwitzRadonFamily_quaternion : IsHurwitzRadonFamily 3 quaternionHurwitzRadonFamily := by
  have hinv : ∀ i r, quatPerm i (quatPerm i r) = r := by decide
  have hsq : ∀ i r, quatSignInt i r * quatSignInt i (quatPerm i r) = -1 := by decide
  have hskew : ∀ i r, quatSignInt i (quatPerm i r) = -quatSignInt i r := by decide
  have hcomm : ∀ i j, i ≠ j → ∀ r, quatPerm i (quatPerm j r) = quatPerm j (quatPerm i r) := by
    decide
  have hanti : ∀ i j, i ≠ j → ∀ r,
      quatSignInt i r * quatSignInt j (quatPerm i r) +
        quatSignInt j r * quatSignInt i (quatPerm j r) = 0 := by decide
  refine isHurwitzRadonFamily_signedPerm (fun i r ↦ (quatSignInt i r : ℝ)) quatPerm hinv
    (fun i r ↦ by exact_mod_cast hsq i r) (fun i r ↦ by exact_mod_cast hskew i r) hcomm
    (fun i j hij r ↦ by exact_mod_cast hanti i j hij r)

/-- `S³ = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` admits `3 = radonHurwitz 4 - 1` linearly
independent continuous tangent vector fields. -/
theorem exists_isLinearlyIndependentSphereTangentFields_fin_four :
    ∃ V : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4),
      IsLinearlyIndependentSphereTangentFields 3 V :=
  ⟨_, isHurwitzRadonFamily_quaternion.isLinearlyIndependentSphereTangentFields⟩

/-! #### Octonionic structure on `ℝ⁸` (`k = 7 = ψ(8) - 1`) -/

private def octSignInt : Fin 7 → Fin 8 → Int
  | 0, 0 => -1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => 1
  | 0, 4 => -1 | 0, 5 => 1  | 0, 6 => 1  | 0, 7 => -1
  | 1, 0 => -1 | 1, 1 => 1  | 1, 2 => 1  | 1, 3 => -1
  | 1, 4 => -1 | 1, 5 => -1 | 1, 6 => 1  | 1, 7 => 1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => 1
  | 2, 4 => -1 | 2, 5 => 1  | 2, 6 => -1 | 2, 7 => 1
  | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => 1  | 3, 3 => 1
  | 3, 4 => 1  | 3, 5 => -1 | 3, 6 => -1 | 3, 7 => -1
  | 4, 0 => -1 | 4, 1 => -1 | 4, 2 => 1  | 4, 3 => -1
  | 4, 4 => 1  | 4, 5 => 1  | 4, 6 => 1  | 4, 7 => -1
  | 5, 0 => -1 | 5, 1 => -1 | 5, 2 => -1 | 5, 3 => 1
  | 5, 4 => 1  | 5, 5 => -1 | 5, 6 => 1  | 5, 7 => 1
  | 6, 0 => -1 | 6, 1 => 1  | 6, 2 => -1 | 6, 3 => -1
  | 6, 4 => 1  | 6, 5 => 1  | 6, 6 => -1 | 6, 7 => 1

private def octPerm (i : Fin 7) (r : Fin 8) : Fin 8 :=
  ⟨(r.val ^^^ (i.val + 1)) % 8, Nat.mod_lt _ (by decide)⟩

/-- Explicit Hurwitz–Radon family of size `7 = radonHurwitz 8 - 1` on `EuclideanSpace ℝ (Fin 8)`,
induced by left multiplication by the seven imaginary octonion basis units `e₁, ..., e₇ ∈ 𝕆`
following the Fano plane Cayley multiplication table. -/
def octonionHurwitzRadonFamily :
    Fin 7 → EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
  fun i ↦ signedPermLinearMap (fun r ↦ (octSignInt i r : ℝ)) (octPerm i)

/-- Explicit action of `TauCeti.octonionHurwitzRadonFamily 0` (left multiplication by `e₁ ∈ 𝕆`). -/
@[simp, grind =]
theorem octonionHurwitzRadonFamily_apply_zero (x : EuclideanSpace ℝ (Fin 8)) :
    octonionHurwitzRadonFamily 0 x = WithLp.toLp 2 fun
      | 0 => -x 1
      | 1 => x 0
      | 2 => -x 3
      | 3 => x 2
      | 4 => -x 5
      | 5 => x 4
      | 6 => x 7
      | 7 => -x 6 := by
  ext r
  fin_cases r <;> simp [octonionHurwitzRadonFamily, signedPermLinearMap_apply, octSignInt, octPerm]

/-- `TauCeti.octonionHurwitzRadonFamily` is a Hurwitz–Radon family of size `7` on `ℝ⁸`. -/
theorem isHurwitzRadonFamily_octonion : IsHurwitzRadonFamily 7 octonionHurwitzRadonFamily := by
  have hinv : ∀ i r, octPerm i (octPerm i r) = r := by decide
  have hsq : ∀ i r, octSignInt i r * octSignInt i (octPerm i r) = -1 := by decide
  have hskew : ∀ i r, octSignInt i (octPerm i r) = -octSignInt i r := by decide
  have hcomm : ∀ i j, i ≠ j → ∀ r, octPerm i (octPerm j r) = octPerm j (octPerm i r) := by
    decide
  have hanti : ∀ i j, i ≠ j → ∀ r,
      octSignInt i r * octSignInt j (octPerm i r) +
        octSignInt j r * octSignInt i (octPerm j r) = 0 := by decide
  refine isHurwitzRadonFamily_signedPerm (fun i r ↦ (octSignInt i r : ℝ)) octPerm hinv
    (fun i r ↦ by exact_mod_cast hsq i r) (fun i r ↦ by exact_mod_cast hskew i r) hcomm
    (fun i j hij r ↦ by exact_mod_cast hanti i j hij r)

/-- `S⁷ = sphere (0 : EuclideanSpace ℝ (Fin 8)) 1` admits `7 = radonHurwitz 8 - 1` linearly
independent continuous tangent vector fields. -/
theorem exists_isLinearlyIndependentSphereTangentFields_fin_eight :
    ∃ V : Fin 7 → sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 → EuclideanSpace ℝ (Fin 8),
      IsLinearlyIndependentSphereTangentFields 7 V :=
  ⟨_, isHurwitzRadonFamily_octonion.isLinearlyIndependentSphereTangentFields⟩

/-! #### Negative `[Nontrivial]` witnesses -/

/-- Negative `[Nontrivial]` witness for `TauCeti.IsHurwitzRadonFamily`: the zero operator on
`EuclideanSpace ℝ (Fin 2)` fails to square to `-id`. -/
theorem not_isHurwitzRadonFamily_zero_fin_two :
    ¬ IsHurwitzRadonFamily 1
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h0 := h.sq_eq_neg 0 (EuclideanSpace.single 0 1)
  simp only [LinearMap.zero_apply] at h0
  have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp at h1

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 3)` (`S²`): since
`radonHurwitz 3 = 1`, the 2-sphere admits no `k = 1` linearly independent continuous tangent vector
field. -/
theorem not_exists_isLinearlyIndependentSphereTangentFields_one_fin_three :
    ¬ ∃ V : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
      IsLinearlyIndependentSphereTangentFields 1 V :=
  not_exists_isLinearlyIndependentSphereTangentFields_of_radonHurwitz_eq_one
    (by rw [finrank_euclideanSpace_fin]; exact radonHurwitz_of_odd rfl) le_rfl

end DivisionAlgebraWitnesses

end TauCeti

end
