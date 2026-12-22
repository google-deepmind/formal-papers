module

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Set.Card
public import TauCeti.Computability.AutomaticSequence.Kernel

import TauCeti.Computability.AutomaticSequence.Cobham

/-!
# The Period-Doubling Sequence

This module develops the binary period-doubling automatic sequence
`TauCeti.periodDoubling : ℕ → Bool` in `namespace TauCeti`, establishing:
1. **Binary recurrences and dyadic block laws**: evaluation at `0`, `1`, `2 * n`, `2 * n + 1`,
   `2 ^ m - 1`, and dyadic block repetitions `2 ^ m + r` (`r < 2 ^ m - 1`) together with the
   critical boundary flip `2 ^ m + (2 ^ m - 1)`.
2. **Prolongable `2`-uniform morphism presentation**: `periodDoublingMorphism.fixedPoint false =
   periodDoubling` for the `2`-letter prolongable period-doubling morphism
   `TauCeti.periodDoublingMorphism` (`false ↦ [false, true]`, `true ↦ [false, false]`), together
   with its iterated prefix words `iterWord false m`.
3. **Exact `2`-kernel and `2`-automaticity**:
   `kernel 2 periodDoubling = {periodDoubling, fun _ ↦ false, fun n ↦ !periodDoubling n,
   fun _ ↦ true}` of cardinality `4`, yielding `IsAutomatic 2 periodDoubling` and `2`-automaticity
   of every two-valued coding `fun n ↦ if periodDoubling n then b else a`.
4. **Non-periodicity and Cobham base dependence**: `periodDoubling` is not eventually periodic and
   hence is not `b`-automatic in any base `b ≥ 2` multiplicatively independent of `2` (in
   particular, in any odd base `b ≥ 3`).

## Main declarations

- `TauCeti.periodDoubling`, `TauCeti.periodDoubling_def`: the Boolean period-doubling sequence.
- `TauCeti.periodDoubling_zero`, `TauCeti.periodDoubling_one`, `TauCeti.periodDoubling_two_mul`,
  `TauCeti.periodDoubling_two_mul_add_one`, `TauCeti.periodDoubling_two_pow_sub_one`,
  `TauCeti.periodDoubling_two_pow_add`, `TauCeti.periodDoubling_two_pow_add_sub_one`: binary
  recurrences and dyadic block laws.
- `TauCeti.periodDoublingMorphism`, `TauCeti.periodDoublingMorphism_def`,
  `TauCeti.periodDoublingMorphism_block`, `TauCeti.periodDoublingMorphism_block_zero`,
  `TauCeti.periodDoublingMorphism_block_one`, `TauCeti.isProlongable_periodDoublingMorphism`,
  `TauCeti.fixedPoint_periodDoublingMorphism`, `TauCeti.fixedPoint_periodDoublingMorphism_apply`,
  `TauCeti.iterWord_periodDoublingMorphism_eq_map_range`: prolongable `2`-uniform period-doubling
  morphism and fixed-point presentation.
- `TauCeti.kernel_periodDoubling`, `TauCeti.ncard_kernel_periodDoubling`,
  `TauCeti.isAutomatic_periodDoubling`, `TauCeti.isAutomatic_ite_periodDoubling`: exact `2`-kernel
  and `2`-automaticity.
- `TauCeti.not_eventually_periodic_periodDoubling`,
  `TauCeti.not_isAutomatic_periodDoubling_of_mulIndep`,
  `TauCeti.not_isAutomatic_periodDoubling_of_odd`: non-eventual-periodicity and base dependence.

## References

* Yining Hu, Alain Lasjaunias, *Period-doubling Continued Fractions are Algebraic in
  Characteristic $2$*, arXiv:2204.01068 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### Definition, binary recurrences, and dyadic block laws -/

/-- The **period-doubling sequence** `p_PD : ℕ → Bool`, assigning to each `n : ℕ` the parity
modulo `2` of the `2`-adic valuation `padicValNat 2 (n + 1)`. -/
def periodDoubling (n : ℕ) : Bool :=
  decide (padicValNat 2 (n + 1) % 2 = 1)

/-- Explicit `2`-adic valuation parity formula for `periodDoubling`. -/
theorem periodDoubling_def (n : ℕ) :
    periodDoubling n = decide (padicValNat 2 (n + 1) % 2 = 1) :=
  (rfl)

/-- On every even index `2 * n`, `2 * n + 1` is odd, so `periodDoubling (2 * n) = false`. -/
@[simp, grind =]
theorem periodDoubling_two_mul (n : ℕ) : periodDoubling (2 * n) = false := by
  rw [periodDoubling_def, Nat.padicValNat_def,
    multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * n + 1)]
  rfl

/-- The period-doubling sequence evaluates to `false` at $0$. -/
@[simp, grind =]
theorem periodDoubling_zero : periodDoubling 0 = false := by
  simpa using periodDoubling_two_mul 0

/-- On every odd index `2 * n + 1`, `periodDoubling` negates `periodDoubling n`. -/
@[simp, grind =]
theorem periodDoubling_two_mul_add_one (n : ℕ) :
    periodDoubling (2 * n + 1) = !periodDoubling n := by
  rw [periodDoubling_def, periodDoubling_def,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_base_mul one_lt_two (Nat.succ_ne_zero n)]
  rcases Nat.mod_two_eq_zero_or_one (multiplicity 2 (n + 1)) with hs | hs <;>
    simp [Nat.add_mod, hs]

/-- The period-doubling sequence evaluates to `true` at $1$. -/
@[simp, grind =]
theorem periodDoubling_one : periodDoubling 1 = true := by
  simpa using periodDoubling_two_mul_add_one 0

/-- At `2 ^ m - 1`, `periodDoubling` tests whether `m` is odd. -/
@[simp, grind =]
theorem periodDoubling_two_pow_sub_one (m : ℕ) :
    periodDoubling (2 ^ m - 1) = decide (m % 2 = 1) := by
  rw [periodDoubling_def, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.padicValNat_def,
    multiplicity_base_pow one_lt_two m]

/-- Inside each dyadic block `[2 ^ m, 2 ^ (m + 1) - 1)`, `periodDoubling` repeats the initial
prefix of length `2 ^ m - 1`: `periodDoubling (2 ^ m + r) = periodDoubling r` whenever
`r < 2 ^ m - 1`. -/
theorem periodDoubling_two_pow_add {m r : ℕ} (hr : r < 2 ^ m - 1) :
    periodDoubling (2 ^ m + r) = periodDoubling r := by
  induction m generalizing r with
  | zero => simp at hr
  | succ m ih =>
    have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hr0 : r = 2 * (r / 2) := by omega
      have hsum : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) := by
        rw [pow_succ']
        omega
      rw [hsum, periodDoubling_two_mul]
      conv_rhs => rw [hr0, periodDoubling_two_mul]
    · have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hq : r / 2 < 2 ^ m - 1 := by
        rw [pow_succ'] at hr
        omega
      have hr1 : r = 2 * (r / 2) + 1 := by omega
      have hsum : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) + 1 := by
        rw [pow_succ']
        omega
      rw [hsum, periodDoubling_two_mul_add_one, ih hq]
      conv_rhs => rw [hr1, periodDoubling_two_mul_add_one]

/-- At the upper endpoint `2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1` of the `m`-th dyadic block,
`periodDoubling` negates `periodDoubling (2 ^ m - 1)`. -/
theorem periodDoubling_two_pow_add_sub_one (m : ℕ) :
    periodDoubling (2 ^ m + (2 ^ m - 1)) = !periodDoubling (2 ^ m - 1) := by
  have hpow : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ', two_mul]
    omega
  rw [hpow, periodDoubling_two_pow_sub_one, periodDoubling_two_pow_sub_one]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]

/-! ### Uniform-morphism presentation, exact `2`-kernel, and `2`-automaticity -/

/-- The `2`-uniform **period-doubling morphism** `μ_PD : UniformMorphism 2 Bool` on `Bool`, mapping
each letter `b : Bool` to `false` at digit `0` and `!b` at digit `1` (`false ↦ [false, true]` and
`true ↦ [false, false]`). -/
def periodDoublingMorphism : UniformMorphism 2 Bool where
  block b d := if (d : ℕ) = 0 then false else !b

/-- Explicit constructor formula for `periodDoublingMorphism`. -/
theorem periodDoublingMorphism_def :
    periodDoublingMorphism = ⟨fun b d ↦ if (d : ℕ) = 0 then false else !b⟩ :=
  (rfl)

/-- Explicit block evaluation of `periodDoublingMorphism` on `b : Bool` and `d : Fin 2`. -/
theorem periodDoublingMorphism_block (b : Bool) (d : Fin 2) :
    periodDoublingMorphism.block b d = if (d : ℕ) = 0 then false else !b :=
  (rfl)

/-- On digit `0`, `periodDoublingMorphism` outputs `false` regardless of `b`. -/
@[simp, grind =]
theorem periodDoublingMorphism_block_zero (b : Bool) :
    periodDoublingMorphism.block b 0 = false :=
  (rfl)

/-- On digit `1`, `periodDoublingMorphism` negates the letter `b`. -/
@[simp, grind =]
theorem periodDoublingMorphism_block_one (b : Bool) :
    periodDoublingMorphism.block b 1 = !b :=
  (rfl)

/-- The `2`-uniform period-doubling morphism `periodDoublingMorphism` is prolongable at
`false`. -/
theorem isProlongable_periodDoublingMorphism : periodDoublingMorphism.IsProlongable false := by
  simp

/-- The infinite morphic sequence generated by `periodDoublingMorphism` from `false` equals the
period-doubling sequence `periodDoubling`. -/
@[simp, grind =]
theorem fixedPoint_periodDoublingMorphism :
    periodDoublingMorphism.fixedPoint false = periodDoubling := by
  symm
  refine (isProlongable_periodDoublingMorphism.eq_fixedPoint_iff (by decide : 2 ≤ 2)).mpr
    ⟨periodDoubling_zero, fun n ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp
  · simp

/-- Pointwise evaluation of the fixed point of `periodDoublingMorphism` at `false`. -/
@[grind =]
theorem fixedPoint_periodDoublingMorphism_apply (n : ℕ) :
    periodDoublingMorphism.fixedPoint false n = periodDoubling n :=
  congrFun fixedPoint_periodDoublingMorphism n

/-- The `m`-th iterated prefix word of `periodDoublingMorphism` at `false` is the prefix of length
`2 ^ m` of `periodDoubling`. -/
theorem iterWord_periodDoublingMorphism_eq_map_range (m : ℕ) :
    periodDoublingMorphism.iterWord false m = (List.range (2 ^ m)).map periodDoubling := by
  simpa using isProlongable_periodDoublingMorphism.iterWord_eq_map_range (by decide) m

/-- The `2`-kernel of `periodDoubling` consists precisely of `periodDoubling`, the constant `false`
sequence, the pointwise negation `fun n ↦ !periodDoubling n`, and the constant `true` sequence. -/
theorem kernel_periodDoubling :
    kernel 2 periodDoubling =
      {periodDoubling, (fun _ ↦ false), (fun n ↦ !periodDoubling n), (fun _ ↦ true)} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine kernel_subset_of_mem_of_forall (by simp) ?_
    rintro b (rfl | rfl | rfl | rfl) d hd
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right; left; funext n; simp
      · right; right; left; funext n; simp
    · right; left; rfl
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right; right; right; funext n; simp
      · left; funext n; simp
    · right; right; right; rfl
  · rintro b (rfl | rfl | rfl | rfl)
    · exact self_mem_kernel 2 periodDoubling
    · rw [mem_kernel]
      exact ⟨1, 0, by decide, funext fun n ↦ by simp⟩
    · rw [mem_kernel]
      exact ⟨1, 1, by decide, funext fun n ↦ by simp⟩
    · rw [mem_kernel]
      refine ⟨2, 1, by decide, funext fun n ↦ ?_⟩
      rw [show 2 ^ 2 * n + 1 = 2 * (2 * n) + 1 by ring]
      simp

/-- The `2`-kernel of `periodDoubling` has cardinality `4`. -/
theorem ncard_kernel_periodDoubling : (kernel 2 periodDoubling).ncard = 4 := by
  rw [kernel_periodDoubling]
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · intro h
    have h1 := congrFun (Set.mem_singleton_iff.mp h) 1
    simp at h1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · have h0 := congrFun h 0
      simp at h0
    · have h1 := congrFun h 1
      simp at h1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · have h1 := congrFun h 1
      simp at h1
    · have h0 := congrFun h 0
      simp at h0
    · have h0 := congrFun h 0
      simp at h0

/-- The Boolean period-doubling sequence is `2`-automatic. -/
theorem isAutomatic_periodDoubling : IsAutomatic 2 periodDoubling := by
  refine isAutomatic_of_finite_kernel le_rfl ?_
  rw [kernel_periodDoubling]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- Every two-valued sequence encoded by `periodDoubling` is `2`-automatic. -/
theorem isAutomatic_ite_periodDoubling {Δ : Type*} (a b : Δ) :
    IsAutomatic 2 (fun n ↦ if periodDoubling n then b else a) :=
  isAutomatic_periodDoubling.map fun x ↦ if x then b else a

/-! ### Non-eventual-periodicity and Cobham base dependence -/

/-- The period-doubling sequence is not eventually periodic. -/
theorem not_eventually_periodic_periodDoubling :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → periodDoubling (n + p) = periodDoubling n := by
  rintro ⟨N, p, hp, hper⟩
  let m : ℕ := N + p + 1
  have hm : N + p + 1 < 2 ^ m := Nat.lt_two_pow_self
  obtain ⟨r, hrp⟩ : ∃ r : ℕ, r + p = 2 ^ m - 1 :=
    ⟨2 ^ m - 1 - p, Nat.sub_add_cancel (by omega)⟩
  have hrN : N ≤ r := by omega
  have hrm : r < 2 ^ m - 1 := by omega
  have hrp2 : 2 ^ m + r + p = 2 ^ m + (2 ^ m - 1) := by omega
  have h1 : periodDoubling r = periodDoubling (2 ^ m - 1) := by
    rw [← hper r hrN, hrp]
  have h2 : periodDoubling (2 ^ m + r) = periodDoubling (2 ^ m + (2 ^ m - 1)) := by
    rw [← hper (2 ^ m + r) (hrN.trans (Nat.le_add_left r (2 ^ m))), hrp2]
  rw [periodDoubling_two_pow_add hrm, periodDoubling_two_pow_add_sub_one, h1] at h2
  cases h : periodDoubling (2 ^ m - 1) <;> simp [h] at h2

/-- By Cobham's theorem, `periodDoubling` is not `b`-automatic in any base `b ≥ 2` that is
multiplicatively independent of `2`. -/
theorem not_isAutomatic_periodDoubling_of_mulIndep {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (hind : ∀ m n, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) : ¬ IsAutomatic b periodDoubling :=
  fun hb_auto ↦
    not_eventually_periodic_periodDoubling
      (isAutomatic_periodDoubling.exists_periodic_tail le_rfl hb hind hb_auto)

/-- In particular, `periodDoubling` is not `b`-automatic in any odd base `b ≥ 3`. -/
theorem not_isAutomatic_periodDoubling_of_odd {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ¬ IsAutomatic b periodDoubling := by
  refine not_isAutomatic_periodDoubling_of_mulIndep (Nat.le_of_succ_le hb) fun m n hm _ hpow ↦ ?_
  have heven : Even (2 ^ m) := even_two.pow_of_ne_zero hm.ne'
  have hodd_pow : Odd (b ^ n) := hodd.pow
  rw [hpow] at heven
  exact (Nat.not_even_iff_odd.mpr hodd_pow) heven

end TauCeti
