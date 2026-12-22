/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloosterman

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import PaperLib.NumberTheory.Analytic.RomanoffSumset.TwistedKloosterman

/-!
# Inverse-Shift Diagonal Quaternary Kloosterman Sums

Arithmetic and analytic infrastructure (under standard Lean axioms) for inverse-shift diagonal
quaternary Kloosterman-type sums `S^*(q; a, h, m, u)` associated with an arbitrary nonzero
diagonal quadratic form `a_0 x_0^2 + a_1 x_1^2 + a_2 x_2^2 + a_3 x_3^2`:
$$S^*(q; a, h, m, u) = \sum_{\substack{0 \le c < q \\ \gcd(c, q) = 1}}
  \left(\prod_{j=0}^{3} G(q, c a_j, h_j)\right) e_q(-c m + u \bar{c}).$$

## Main definitions

- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanInvSum`: inverse-shift
  diagonal quaternary Kloosterman-type sum.

## Main results

- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanInvSum_one`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanInvSum_zero_u`: modulus-one
  evaluation and specialization at `u = 0`.
- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanInvSum_mul_of_coprime`:
  Chinese Remainder Theorem multiplicativity.
- `PaperLib.NumberTheory.Analytic.CircleMethod.norm_diagQuadKloostermanInvSum_prime_pow_le`:
  uniform prime-power bound (`C_2 = 64`, `C_p = 4` for odd primes `p`).
- `PaperLib.NumberTheory.Analytic.CircleMethod.exists_norm_diagQuadKloostermanInvSum_le`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.exists_norm_diagQuadKloostermanInvSum_le_abs`:
  global bounds of order `O_ε(q^(11/4 + ε) gcd(q, |m|)^(1/4) ∏_j gcd(q, |a_j|)^(1/2))` and
  `O_ε(q^(11/4 + ε) gcd(q, |m|)^(1/4) ∏_j |a_j|^(1/2))`.

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Mathematica 49 (1926), 407–464.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Analytic.CircleMethod

open Finset
open PaperLib.NumberTheory.RomanoffSumset

/-! ### 1. Internal `ZMod` Bridges -/

private noncomputable def eMod (q : ℕ) (x : ZMod q) : ℂ := addCharZMod q (ZMod.val x : ℤ)

private theorem addCharZMod_eq_of_zmod_eq {q : ℕ} {m n : ℤ} (h : (m : ZMod q) = (n : ZMod q)) :
    addCharZMod q m = addCharZMod q n :=
  addCharZMod_eq_of_dvd_sub ((ZMod.intCast_eq_intCast_iff_dvd_sub n m q).mp h.symm)

private theorem eMod_intCast {q : ℕ} [NeZero q] (n : ℤ) :
    eMod q (n : ZMod q) = addCharZMod q n := addCharZMod_eq_of_zmod_eq (by simp)

private theorem eMod_natCast {q : ℕ} [NeZero q] (n : ℕ) :
    eMod q (n : ZMod q) = addCharZMod q (n : ℤ) := by simpa using eMod_intCast (q := q) (n : ℤ)

private theorem eMod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    eMod q (x + y) = eMod q x * eMod q y := by
  rw [eMod, eMod, eMod, ← addCharZMod_add]; exact addCharZMod_eq_of_zmod_eq (by simp)

private theorem sum_coprime_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q), f (c : ZMod q) =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q) := by
  refine Finset.sum_bij (fun c hc ↦ ZMod.unitOfCoprime c (Finset.mem_filter.mp hc).2)
    (fun _ _ ↦ Finset.mem_univ _) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun u _ ↦ ?_) (fun _ _ ↦ by simp)
  · rw [Finset.mem_filter, Finset.mem_range] at hc₁ hc₂
    have hv : (c₁ : ZMod q) = (c₂ : ZMod q) := by simpa using congrArg Units.val h
    simpa [ZMod.val_natCast_of_lt hc₁.1, ZMod.val_natCast_of_lt hc₂.1] using congrArg ZMod.val hv
  · exact ⟨ZMod.val (u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)⟩,
      Units.ext (by simp)⟩

private theorem sum_eMod_mul {q : ℕ} [NeZero q] (k : ZMod q) :
    ∑ x : ZMod q, eMod q (k * x) = if k = 0 then (q : ℂ) else 0 := by
  rw [← Finset.sum_bij (s := Finset.range q) (fun r _ ↦ (r : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        rw [Finset.mem_range] at hr₁ hr₂
        simpa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] using congrArg ZMod.val h)
      (fun x _ ↦ ⟨ZMod.val x, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
      (fun _ _ ↦ rfl)]
  have h1 : ∑ r ∈ Finset.range q, eMod q (k * (r : ZMod q)) =
      ∑ r ∈ Finset.range q, addCharZMod q ((ZMod.val k : ℤ) * (r : ℤ)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [← eMod_intCast]; congr 1; push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, sum_addCharZMod_range (Nat.pos_of_ne_zero (NeZero.ne q))]
  by_cases hk : k = 0
  · simp [hk]
  · have hnd : ¬ (q : ℤ) ∣ (ZMod.val k : ℤ) := fun hd ↦ hk (by
      rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]; exact Int.ofNat_dvd.mp hd)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h hnd]

private theorem chineseRemainder_fst {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) : (ZMod.chineseRemainder hcop x).fst = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast (dvd_mul_right q₁ q₂)]; rfl

private theorem chineseRemainder_snd {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) : (ZMod.chineseRemainder hcop x).snd = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast (dvd_mul_left q₂ q₁)]; rfl

private theorem eMod_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) :
    eMod (q₁ * q₂) x =
      eMod q₁ ((q₂ : ZMod q₁)⁻¹ * ZMod.cast x) * eMod q₂ ((q₁ : ZMod q₂)⁻¹ * ZMod.cast x) := by
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  set y₁ : ZMod q₁ := (q₂ : ZMod q₁)⁻¹ * ZMod.cast x
  set y₂ : ZMod q₂ := (q₁ : ZMod q₂)⁻¹ * ZMod.cast x
  have hcrt : x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod (q₁ * q₂)) := by
    apply (ZMod.chineseRemainder hcop).injective; apply Prod.ext
    · rw [chineseRemainder_fst, map_natCast]
      change ZMod.cast x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod q₁)
      push_cast; rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [y₁, ← mul_assoc,
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm), one_mul]
    · rw [chineseRemainder_snd, map_natCast]
      change ZMod.cast x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod q₂)
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
      simp only [y₂, ← mul_assoc,
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop), one_mul]
  rw [hcrt, eMod_natCast]; push_cast
  rw [addCharZMod_add, mul_comm q₁ q₂, addCharZMod_mul_left (NeZero.ne q₂) q₁,
    mul_comm q₂ q₁, addCharZMod_mul_left (NeZero.ne q₁) q₂]; rfl

private theorem cast_zmod_castHom_eq {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    (ZMod.cast (ZMod.castHom hbc (ZMod b) x) : ZMod a) = (ZMod.cast x : ZMod a) := by
  change (ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b)) x = _
  rw [ZMod.castHom_comp]; rfl

private theorem sum_range_mul {m n : ℕ} (hm : 0 < m) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (m * n), f x =
      ∑ x₀ ∈ Finset.range m, ∑ y ∈ Finset.range n, f (x₀ + m * y) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x % m, x / m⟩) (fun x hx ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt x hm), Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
        (by rw [mul_comm]; exact Finset.mem_range.mp hx))⟩)
    (fun x _ y _ h ↦ ?_) (fun ⟨r, k⟩ h ↦ ?_) (fun x _ ↦ by congr 1; rw [add_comm, Nat.div_add_mod])
  · have h1 : x % m = y % m := congrArg Sigma.fst h
    have h2 : x / m = y / m := eq_of_heq (Sigma.ext_iff.mp h).2
    have hx := Nat.div_add_mod x m; have hy := Nat.div_add_mod y m; rw [h1, h2] at hx; linarith
  · rcases Finset.mem_sigma.mp h with ⟨hr, hk⟩; rw [Finset.mem_range] at hr hk
    refine ⟨r + m * k, Finset.mem_range.mpr (by nlinarith), Sigma.ext
      (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
      (heq_of_eq (by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add]))⟩

/-! ### 2. Inverse-Shift Diagonal Quaternary Kloosterman Sums and CRT Multiplicativity -/

/-- Inverse-shift diagonal quaternary Kloosterman-type sum over `(ZMod q)ˣ`:
`S^*(q; a, h, m, u) = ∑_{(c, q) = 1} (∏_{j=0}^3 G(q, c a_j, h_j)) e((-c m + u c⁻¹) / q)`. -/
noncomputable def diagQuadKloostermanInvSum (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) : ℂ :=
  ∑ c ∈ (Finset.range q).filter fun c ↦ Nat.Coprime c q,
    (∏ j : Fin 4, quadGaussSum q (c * a j) (h j)) *
      addCharZMod q (-c * m + u * ((ZMod.val ((c : ZMod q)⁻¹) : ℕ) : ℤ))

/-- Definitional equality for `diagQuadKloostermanInvSum`. -/
theorem diagQuadKloostermanInvSum_def (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanInvSum q a h m u =
      ∑ c ∈ (Finset.range q).filter fun c ↦ Nat.Coprime c q,
        (∏ j : Fin 4, quadGaussSum q (c * a j) (h j)) *
          addCharZMod q (-c * m + u * ((ZMod.val ((c : ZMod q)⁻¹) : ℕ) : ℤ)) := by
  rfl

/-- At modulus `1`, `diagQuadKloostermanInvSum` evaluates to `1`. -/
@[simp] theorem diagQuadKloostermanInvSum_one (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanInvSum 1 a h m u = 1 := by
  rw [diagQuadKloostermanInvSum,
    show (Finset.range 1).filter (fun c ↦ Nat.Coprime c 1) = {0} by simp,
    Finset.sum_singleton]; simp only [quadGaussSum_one, Finset.prod_const_one, one_mul]
  exact (addCharZMod_eq_one_iff (le_refl 1) _).mpr (one_dvd _)

/-- Specialization of `diagQuadKloostermanInvSum` at `u = 0`. -/
@[simp] theorem diagQuadKloostermanInvSum_zero_u (q : ℕ) (a h : Fin 4 → ℤ) (m : ℤ) :
    diagQuadKloostermanInvSum q a h m 0 = diagQuadKloostermanSum q a h m 0 := by
  simp [diagQuadKloostermanInvSum_def, diagQuadKloostermanSum_def]

private noncomputable def diagQuadInvTerm (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ)
    (c : (ZMod q)ˣ) : ℂ :=
  (∏ j : Fin 4, quadGaussSum q ((ZMod.val (c : ZMod q) : ℤ) * a j) (h j)) *
    eMod q (-(c : ZMod q) * (m : ZMod q) + (u : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q))

private theorem diagQuadKloostermanInvSum_eq_sum_units {q : ℕ} [NeZero q] (a h : Fin 4 → ℤ)
    (m u : ℤ) :
    diagQuadKloostermanInvSum q a h m u = ∑ c : (ZMod q)ˣ, diagQuadInvTerm q a h m u c := by
  rw [diagQuadKloostermanInvSum]
  let g : ZMod q → ℂ := fun x ↦
    (∏ j : Fin 4, quadGaussSum q ((ZMod.val x : ℤ) * a j) (h j)) *
      eMod q (-x * (m : ZMod q) + (u : ZMod q) * x⁻¹)
  trans (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q), g (c : ZMod q))
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hc; dsimp only [g]; congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [ZMod.val_natCast_of_lt hc.1]
    · rw [← eMod_intCast]; congr 1; simp
  · rw [sum_coprime_zmod g]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [g, diagQuadInvTerm]; congr 2; rw [← ZMod.inv_coe_unit]

/-- General Chinese Remainder Theorem multiplicativity for `diagQuadKloostermanInvSum`. -/
theorem diagQuadKloostermanInvSum_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanInvSum (q₁ * q₂) a h m u =
      diagQuadKloostermanInvSum q₁ a
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ) ^ 2) *
      diagQuadKloostermanInvSum q₂ a
        (fun j ↦ h j * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ) ^ 2) := by
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  set c₁N : ℕ := ZMod.val ((q₂ : ZMod q₁)⁻¹); set c₂N : ℕ := ZMod.val ((q₁ : ZMod q₂)⁻¹)
  have hinv_cop : ∀ {d b : ℕ} [NeZero d], Nat.Coprime b d →
      Nat.Coprime (ZMod.val ((b : ZMod d)⁻¹)) d := fun {d b} _ hc ↦
    (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [ZMod.natCast_zmod_val]; exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod d), by
        rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]⟩)
  rw [diagQuadKloostermanInvSum_eq_sum_units, diagQuadKloostermanInvSum_eq_sum_units,
    diagQuadKloostermanInvSum_eq_sum_units]
  let eUnits : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  let uq2 : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let uq1 : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  let eShift : (ZMod q₁)ˣ × (ZMod q₂)ˣ ≃ (ZMod (q₁ * q₂))ˣ :=
    (Equiv.prodCongr (Equiv.mulLeft uq2) (Equiv.mulLeft uq1)).trans eUnits.symm.toEquiv
  rw [← Equiv.sum_comp eShift, Fintype.sum_prod_type]
  have hhalf_g : ∀ {d b : ℕ} [NeZero d] (hc : Nat.Coprime b d) (x : (ZMod d)ˣ) (A_val : ℕ),
      (A_val : ZMod d) = (b : ZMod d) * (x : ZMod d) → ∀ j : Fin 4,
      quadGaussSum d ((A_val : ℤ) * a j * (b : ℤ)) (h j) =
      quadGaussSum d ((ZMod.val (x : ZMod d) : ℤ) * a j)
        (h j * (ZMod.val ((b : ZMod d)⁻¹) : ℤ)) := fun {d b} _ hc x A_val hA j ↦ by
    rw [← quadGaussSum_mul_sq_of_coprime (hinv_cop hc)]
    apply quadGaussSum_congr_mod _ (by simp); rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hbc : (b : ZMod d) * ((ZMod.val ((b : ZMod d)⁻¹) : ℕ) : ZMod d) = 1 := by
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    push_cast; rw [hA, ZMod.natCast_zmod_val]
    calc (x : ZMod d) * (a j : ZMod d) = (x : ZMod d) * (a j : ZMod d) *
          ((b : ZMod d) * ((ZMod.val ((b : ZMod d)⁻¹) : ℕ) : ZMod d)) ^ 2 := by
            rw [hbc, one_pow, mul_one]
      _ = _ := by ring
  have hhalf_e : ∀ {d b : ℕ} [NeZero d] (hc : Nat.Coprime b d) (x : (ZMod d)ˣ),
      (b : ZMod d)⁻¹ * (-((ZMod.unitOfCoprime b hc * x : (ZMod d)ˣ) : ZMod d) * (m : ZMod d) +
        (u : ZMod d) * (((ZMod.unitOfCoprime b hc * x)⁻¹ : (ZMod d)ˣ) : ZMod d)) =
      -(x : ZMod d) * (m : ZMod d) +
        ((u * (ZMod.val ((b : ZMod d)⁻¹) : ℤ) ^ 2 : ℤ) : ZMod d) *
          ((x⁻¹ : (ZMod d)ˣ) : ZMod d) := fun {d b} _ hc x ↦ by
    have hub_inv : (((ZMod.unitOfCoprime b hc)⁻¹ : (ZMod d)ˣ) : ZMod d) = (b : ZMod d)⁻¹ := by
      rw [← ZMod.inv_coe_unit]; simp
    have h1 : (b : ZMod d)⁻¹ * (b : ZMod d) = 1 := by
      rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
    simp only [Units.val_mul, mul_inv_rev, ZMod.coe_unitOfCoprime, hub_inv,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination -(x : ZMod d) * (m : ZMod d) * h1
  have hterm : ∀ x₁ x₂, diagQuadInvTerm (q₁ * q₂) a h m u (eShift (x₁, x₂)) =
      diagQuadInvTerm q₁ a (fun j ↦ h j * (c₁N : ℤ)) m (u * (c₁N : ℤ) ^ 2) x₁ *
      diagQuadInvTerm q₂ a (fun j ↦ h j * (c₂N : ℤ)) m (u * (c₂N : ℤ) ^ 2) x₂ := fun x₁ x₂ ↦ by
    set C : (ZMod (q₁ * q₂))ˣ := eShift (x₁, x₂)
    have heC : eUnits C = (uq2 * x₁, uq1 * x₂) := eUnits.apply_symm_apply _
    have heCi : eUnits C⁻¹ = ((uq2 * x₁)⁻¹, (uq1 * x₂)⁻¹) := by rw [map_inv, heC]; rfl
    have hC1 : ZMod.cast (C : ZMod (q₁ * q₂)) = ((uq2 * x₁ : (ZMod q₁)ˣ) : ZMod q₁) := by
      rw [← chineseRemainder_fst hcop]; exact congrArg (fun p ↦ (p.fst : ZMod q₁)) heC
    have hC2 : ZMod.cast (C : ZMod (q₁ * q₂)) = ((uq1 * x₂ : (ZMod q₂)ˣ) : ZMod q₂) := by
      rw [← chineseRemainder_snd hcop]; exact congrArg (fun p ↦ (p.snd : ZMod q₂)) heC
    have hCi1 : ZMod.cast ((C⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) =
        (((uq2 * x₁)⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := by
      rw [← chineseRemainder_fst hcop]; exact congrArg (fun p ↦ (p.fst : ZMod q₁)) heCi
    have hCi2 : ZMod.cast ((C⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) =
        (((uq1 * x₂)⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
      rw [← chineseRemainder_snd hcop]; exact congrArg (fun p ↦ (p.snd : ZMod q₂)) heCi
    have hval1 : ((ZMod.val (C : ZMod (q₁ * q₂)) : ℕ) : ZMod q₁) = (q₂ : ZMod q₁) * x₁ := by
      rw [← ZMod.cast_natCast (dvd_mul_right q₁ q₂), ZMod.natCast_zmod_val, hC1]; simp [uq2]
    have hval2 : ((ZMod.val (C : ZMod (q₁ * q₂)) : ℕ) : ZMod q₂) = (q₁ : ZMod q₂) * x₂ := by
      rw [← ZMod.cast_natCast (dvd_mul_left q₂ q₁), ZMod.natCast_zmod_val, hC2]; simp [uq1]
    have hgauss : ∀ j : Fin 4,
        quadGaussSum (q₁ * q₂) ((ZMod.val (C : ZMod (q₁ * q₂)) : ℤ) * a j) (h j) =
        quadGaussSum q₁ ((ZMod.val (x₁ : ZMod q₁) : ℤ) * a j) (h j * (c₁N : ℤ)) *
        quadGaussSum q₂ ((ZMod.val (x₂ : ZMod q₂) : ℤ) * a j) (h j * (c₂N : ℤ)) := fun j ↦ by
      rw [quadGaussSum_mul_of_coprime hq₁ hq₂ hcop, hhalf_g hcop.symm x₁ _ hval1 j,
        hhalf_g hcop x₂ _ hval2 j]
    have hexp :
        eMod (q₁ * q₂) (-(C : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)) +
          (u : ZMod (q₁ * q₂)) * ((C⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) =
        eMod q₁ (-(x₁ : ZMod q₁) * (m : ZMod q₁) +
          ((u * (c₁N : ℤ) ^ 2 : ℤ) : ZMod q₁) * ((x₁⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) *
        eMod q₂ (-(x₂ : ZMod q₂) * (m : ZMod q₂) +
          ((u * (c₂N : ℤ) ^ 2 : ℤ) : ZMod q₂) * ((x₂⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) := by
      rw [eMod_mul_of_coprime hcop]; congr 1 <;> congr 1
      · rw [show ZMod.cast (-(C : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)) +
            (u : ZMod (q₁ * q₂)) * ((C⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) =
            -((uq2 * x₁ : (ZMod q₁)ˣ) : ZMod q₁) * (m : ZMod q₁) +
              (u : ZMod q₁) * (((uq2 * x₁)⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) by
          change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) _ = _
          simp only [map_add, map_mul, map_neg, map_intCast, ZMod.castHom_apply, hC1, hCi1]]
        exact hhalf_e hcop.symm x₁
      · rw [show ZMod.cast (-(C : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)) +
            (u : ZMod (q₁ * q₂)) * ((C⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) =
            -((uq1 * x₂ : (ZMod q₂)ˣ) : ZMod q₂) * (m : ZMod q₂) +
              (u : ZMod q₂) * (((uq1 * x₂)⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) by
          change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) _ = _
          simp only [map_add, map_mul, map_neg, map_intCast, ZMod.castHom_apply, hC2, hCi2]]
        exact hhalf_e hcop x₂
    dsimp only [diagQuadInvTerm]; simp_rw [hgauss, Finset.prod_mul_distrib, hexp]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-! ### 3. Prime-Power Gauss-Sum Scaling and Completing the Square -/

private theorem finset_prod_addCharZMod {ι : Type*} (s : Finset ι) (q : ℕ) (f : ι → ℤ) :
    (∏ i ∈ s, addCharZMod q (f i)) = addCharZMod q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, addCharZMod_add]

private theorem exists_max_pow_dvd {p : ℕ} (r : ℕ) (A B : ℤ) :
    ∃ (t : ℕ) (A' B' : ℤ), t ≤ r ∧ A = ((p ^ t : ℕ) : ℤ) * A' ∧ B = ((p ^ t : ℕ) : ℤ) * B' ∧
      (t < r → ¬ ((p : ℤ) ∣ A' ∧ (p : ℤ) ∣ B')) := by
  induction r generalizing A B with
  | zero => exact ⟨0, A, B, le_refl 0, by simp, by simp, fun h ↦ absurd h (by omega)⟩
  | succ r ih =>
    by_cases hp : (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B
    · rcases hp.1 with ⟨A₁, rfl⟩; rcases hp.2 with ⟨B₁, rfl⟩
      rcases ih A₁ B₁ with ⟨t, A', B', ht, hA, hB, hmax⟩
      exact ⟨t + 1, A', B', Nat.succ_le_succ ht,
        by rw [hA, pow_succ', Nat.cast_mul]; ring,
        by rw [hB, pow_succ', Nat.cast_mul]; ring,
        fun hlt ↦ hmax (Nat.lt_of_succ_lt_succ hlt)⟩
    · exact ⟨0, A, B, Nat.zero_le _, by simp, by simp, fun _ ↦ hp⟩

private theorem gcd_mul_of_coprime {q₁ q₂ n : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    Nat.gcd (q₁ * q₂) n = Nat.gcd q₁ n * Nat.gcd q₂ n := by
  rw [Nat.gcd_comm, hcop.gcd_mul n, Nat.gcd_comm, Nat.gcd_comm q₂]

private theorem gcd_prime_pow_int_natAbs {p r t : ℕ} (hp : p.Prime) (ht : t < r) {b b' : ℤ}
    (hb : b = ((p ^ t : ℕ) : ℤ) * b') (hnd : ¬ (p : ℤ) ∣ b') :
    Nat.gcd (p ^ r) b.natAbs = p ^ t := by
  have h1 : b.natAbs = p ^ t * b'.natAbs := by rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h1, show p ^ r = p ^ t * p ^ (r - t) by rw [← pow_add, Nat.add_sub_cancel' ht.le],
    Nat.gcd_mul_left]
  have hcop : Nat.Coprime (p ^ (r - t)) b'.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hnd (Int.natCast_dvd.mpr hd)).pow_left _
  rw [hcop.gcd_eq_one, mul_one]

private theorem rpow_half_mul_pow {p r r' t : ℕ} (hp : 0 < p) (hr : r = r' + t) :
    ((p ^ t : ℕ) : ℝ) * ((p ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
      ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) t,
    ← Real.rpow_natCast (p : ℝ) r', ← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul hpR.le,
    ← Real.rpow_mul hpR.le, ← Real.rpow_mul hpR.le, ← Real.rpow_add hpR,
    ← Real.rpow_add hpR, hr]
  congr 1; push_cast; ring

private theorem isUnit_int_of_not_dvd_prime_pow {p r' : ℕ} (hp : p.Prime) {b' : ℤ}
    (hb' : ¬ (p : ℤ) ∣ b') : IsUnit (b' : ZMod (p ^ r')) := by
  have hcop : Nat.Coprime b'.natAbs (p ^ r') :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hb' (Int.natCast_dvd.mpr hd)).symm.pow_right r'
  have h1 : IsUnit (b'.natAbs : ZMod (p ^ r')) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq b' with heq | heq
  · rwa [heq, Int.cast_natCast]
  · rw [heq, Int.cast_neg, Int.cast_natCast]; exact h1.neg

private theorem quadGaussSum_prime_pow_mul_pow {p : ℕ} (hp : 1 ≤ p) (r' t : ℕ) (b' h : ℤ) :
    quadGaussSum (p ^ (r' + t)) (b' * ((p ^ t : ℕ) : ℤ)) h = if ((p ^ t : ℕ) : ℤ) ∣ h then
      ((p ^ t : ℕ) : ℂ) * quadGaussSum (p ^ r') b' (h / ((p ^ t : ℕ) : ℤ)) else 0 := by
  have hpr_pos : 0 < p ^ r' := pow_pos hp r'; have hpt_pos : 0 < p ^ t := pow_pos hp t
  rw [quadGaussSum_def, pow_add, sum_range_mul hpr_pos]
  have hterm : ∀ x₀ ∈ Finset.range (p ^ r'),
      (∑ y ∈ Finset.range (p ^ t), addCharZMod (p ^ r' * p ^ t)
        (b' * ((p ^ t : ℕ) : ℤ) * ((x₀ + p ^ r' * y : ℕ) : ℤ) ^ 2 +
          h * ((x₀ + p ^ r' * y : ℕ) : ℤ))) =
      addCharZMod (p ^ r' * p ^ t) (b' * ((p ^ t : ℕ) : ℤ) * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) *
        ∑ y ∈ Finset.range (p ^ t), addCharZMod (p ^ t) (h * (y : ℤ)) := fun x₀ _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← addCharZMod_mul_left hpr_pos.ne' (p ^ t), ← addCharZMod_add]
    refine addCharZMod_eq_of_dvd_sub ⟨b' * (2 * (x₀ : ℤ) * (y : ℤ) +
      ((p ^ r' : ℕ) : ℤ) * (y : ℤ) ^ 2), ?_⟩
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_addCharZMod_range hpt_pos h]
  split_ifs with hdiv
  · rcases hdiv with ⟨h', rfl⟩
    rw [mul_comm _ ((p ^ t : ℕ) : ℂ), quadGaussSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_; congr 1
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hpt_pos.ne'),
      show b' * ((p ^ t : ℕ) : ℤ) * (x₀ : ℤ) ^ 2 + ((p ^ t : ℕ) : ℤ) * h' * (x₀ : ℤ) =
        ((p ^ t : ℕ) : ℤ) * (b' * (x₀ : ℤ) ^ 2 + h' * (x₀ : ℤ)) by ring, mul_comm (p ^ r') (p ^ t)]
    exact addCharZMod_mul_left hpt_pos.ne' (p ^ r') _
  · simp

private theorem quadGaussSum_prime_pow_reduce_unit {p r r' t : ℕ} (hp : p.Prime)
    [NeZero (p ^ r)] [NeZero (p ^ r')] (hr : r = r' + t) {b b' : ℤ}
    (hb : b = ((p ^ t : ℕ) : ℤ) * b') (h : ℤ) (c : (ZMod (p ^ r))ˣ) :
    let π : ZMod (p ^ r) →+* ZMod (p ^ r') :=
      ZMod.castHom (Nat.pow_dvd_pow p (by omega : r' ≤ r)) (ZMod (p ^ r'))
    let c' : (ZMod (p ^ r'))ˣ := Units.map π.toMonoidHom c
    quadGaussSum (p ^ r) ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * b) h = if ((p ^ t : ℕ) : ℤ) ∣ h then
      ((p ^ t : ℕ) : ℂ) *
        quadGaussSum (p ^ r') ((ZMod.val (c' : ZMod (p ^ r')) : ℤ) * b') (h / ((p ^ t : ℕ) : ℤ))
      else 0 := by
  intro π c'; subst hr
  have hred := quadGaussSum_prime_pow_mul_pow hp.one_le r' t
    ((ZMod.val (c : ZMod (p ^ (r' + t))) : ℤ) * b') h
  rw [show (ZMod.val (c : ZMod (p ^ (r' + t))) : ℤ) * b =
      (ZMod.val (c : ZMod (p ^ (r' + t))) : ℤ) * b' * ((p ^ t : ℕ) : ℤ) by rw [hb]; ring, hred]
  split_ifs
  · congr 1
    have hc_mod : ((p ^ r' : ℕ) : ℤ) ∣
        (ZMod.val (c : ZMod (p ^ (r' + t))) : ℤ) - (ZMod.val (c' : ZMod (p ^ r')) : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; rw [ZMod.natCast_zmod_val]
      change π (c : ZMod (p ^ (r' + t))) =
        ((ZMod.val (c : ZMod (p ^ (r' + t))) : ℕ) : ZMod (p ^ r'))
      conv_lhs => rw [← ZMod.natCast_zmod_val (c : ZMod (p ^ (r' + t)))]
      rw [map_natCast]
    exact quadGaussSum_congr_mod (by
      rw [show (ZMod.val (c : ZMod (p ^ (r' + t))) : ℤ) * b' -
          (ZMod.val (c' : ZMod (p ^ r')) : ℤ) * b' =
          b' * ((ZMod.val (c : ZMod (p ^ (r' + t))) : ℤ) -
            (ZMod.val (c' : ZMod (p ^ r')) : ℤ)) by ring]
      exact dvd_mul_of_dvd_right hc_mod _) (by rw [sub_self]; exact dvd_zero _)
  · rfl

private theorem addCharZMod_inv_lift {p r r' t : ℕ} (hp : p.Prime) [NeZero (p ^ r)]
    [NeZero (p ^ r')] (hr : r = r' + t) (w' : ℤ) (c : (ZMod (p ^ r))ˣ) :
    let π : ZMod (p ^ r) →+* ZMod (p ^ r') :=
      ZMod.castHom (Nat.pow_dvd_pow p (by omega : r' ≤ r)) (ZMod (p ^ r'))
    let c' : (ZMod (p ^ r'))ˣ := Units.map π.toMonoidHom c
    addCharZMod (p ^ r') (w' * (ZMod.val ((c'⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ)) =
      addCharZMod (p ^ r)
        (((p ^ t : ℕ) : ℤ) * w' * (ZMod.val ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) : ℤ)) := by
  intro π c'; set y := ZMod.val ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))
  have hy : (ZMod.val ((c'⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ZMod (p ^ r')) =
      (y : ZMod (p ^ r')) := by
    rw [ZMod.natCast_zmod_val]; change π ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = _
    rw [← ZMod.natCast_zmod_val ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)), map_natCast]
  rw [addCharZMod_eq_of_zmod_eq (m := w' * _) (n := w' * (y : ℤ)) (by push_cast; rw [hy]),
    mul_assoc, hr, show p ^ (r' + t) = p ^ t * p ^ r' by rw [← pow_add, add_comm],
    addCharZMod_mul_left (pow_ne_zero t hp.ne_zero)]

private theorem quadGaussSum_congr_mul_unit {q : ℕ} [NeZero q] {b' : ℤ} {uB : (ZMod q)ˣ}
    (huB : (uB : ZMod q) = (b' : ZMod q)) (c : (ZMod q)ˣ) (h' : ℤ) :
    quadGaussSum q ((ZMod.val (c : ZMod q) : ℤ) * b') h' =
      quadGaussSum q (1 * (ZMod.val ((c * uB : (ZMod q)ˣ) : ZMod q) : ℤ) * (1 : ℕ) ^ 2) h' :=
  quadGaussSum_congr_mod (by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huB]; ring)
    (by rw [sub_self]; exact dvd_zero _)

private theorem addCharZMod_mul_inv_unit {q : ℕ} [NeZero q] (w : ℤ) (c uB : (ZMod q)ˣ) :
    addCharZMod q (w * (ZMod.val (((c * uB)⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)) =
      addCharZMod q (w * (ZMod.val ((uB⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ) *
        (ZMod.val ((c⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)) :=
  addCharZMod_eq_of_zmod_eq (by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      mul_inv_rev, Units.val_mul]; ring)

private theorem quadGaussSum_odd_prime_pow_complete_sq_coprime {p r' : ℕ} [Fact p.Prime]
    [NeZero (p ^ r')] (hp2 : p ≠ 2) (hr' : 1 ≤ r') {b' : ℤ} (hb' : ¬ (p : ℤ) ∣ b') (h' : ℤ) :
    (∀ c : (ZMod (p ^ r'))ˣ,
      quadGaussSum (p ^ r') ((ZMod.val (c : ZMod (p ^ r')) : ℤ) * b') h' = 0) ∨
    ∃ (C : ℂ) (w : ℤ) (e : ℕ), ‖C‖ ≤ ((p ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
      ∀ c : (ZMod (p ^ r'))ˣ, quadGaussSum (p ^ r') ((ZMod.val (c : ZMod (p ^ r')) : ℤ) * b') h' =
        C * ((quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ r')) : ZMod p) : ℂ) ^ e) *
          addCharZMod (p ^ r') (w * (ZMod.val ((c⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ)) := by
  have hp : p.Prime := Fact.out
  set uB : (ZMod (p ^ r'))ˣ := (isUnit_int_of_not_dvd_prime_pow hp hb').unit
  rcases quadGaussSum_prime_pow_complete_sq_odd (p := p) (r := r') hp2 hr'
      (show (1 : ℤ) ^ 2 = 1 by norm_num) squarefree_one h' with hzero | ⟨C, w, e, hC, hG⟩
  · exact Or.inl fun c ↦ by rw [quadGaussSum_congr_mul_unit (uB := uB) rfl c h', hzero (c * uB)]
  · right
    have huBp : IsUnit (ZMod.cast (uB : ZMod (p ^ r')) : ZMod p) :=
      uB.isUnit.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
    have hqnorm : ‖(quadraticChar (ZMod p) (ZMod.cast (uB : ZMod (p ^ r')) : ZMod p) : ℂ)‖ = 1 := by
      rcases quadraticChar_dichotomy huBp.ne_zero with hq | hq <;> simp [hq]
    refine ⟨C * ((quadraticChar (ZMod p) (ZMod.cast (uB : ZMod (p ^ r')) : ZMod p) : ℂ) ^ e),
      w * (ZMod.val ((uB⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ), e,
      by rw [norm_mul, norm_pow, hqnorm, one_pow, mul_one]; simpa using hC, fun c ↦ ?_⟩
    rw [quadGaussSum_congr_mul_unit (uB := uB) rfl c h', hG (c * uB)]
    have hcast_mul : (ZMod.cast ((c * uB : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ZMod p) =
        (ZMod.cast (c : ZMod (p ^ r')) : ZMod p) * (ZMod.cast (uB : ZMod (p ^ r')) : ZMod p) := by
      change ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        ((c : ZMod (p ^ r')) * (uB : ZMod (p ^ r'))) = _; rw [map_mul]; rfl
    rw [hcast_mul, map_mul, Int.cast_mul, mul_pow, addCharZMod_mul_inv_unit]; ring

private theorem quadGaussSum_odd_prime_pow_complete_sq {p r : ℕ} [Fact p.Prime]
    [NeZero (p ^ r)] (hp2 : p ≠ 2) (b h : ℤ) :
    (∀ c : (ZMod (p ^ r))ˣ,
      quadGaussSum (p ^ r) ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * b) h = 0) ∨
    ∃ (C : ℂ) (w : ℤ) (e : ℕ), ‖C‖ ≤ ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((Nat.gcd (p ^ r) b.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
      ∀ c : (ZMod (p ^ r))ˣ, quadGaussSum (p ^ r) ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * b) h =
        C * ((quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ r)) : ZMod p) : ℂ) ^ e) *
          addCharZMod (p ^ r) (w * (ZMod.val ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) : ℤ)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, b', b'', ht, hb_eq, hb_eq2, hmax⟩ := exists_max_pow_dvd (p := p) r b b
  rw [show b'' = b' from mul_left_cancel₀ (by exact_mod_cast pow_ne_zero t hp.ne_zero)
    (hb_eq2.symm.trans hb_eq)] at hmax
  by_cases htr : t = r
  · right; have hdiv_b : ((p ^ r : ℕ) : ℤ) ∣ b := ⟨b', by rwa [htr] at hb_eq⟩
    refine ⟨if ((p ^ r : ℕ) : ℤ) ∣ h then ((p ^ r : ℕ) : ℂ) else 0, 0, 0, ?_, fun c ↦ ?_⟩
    · rw [Nat.gcd_eq_left (Int.natCast_dvd.mp hdiv_b),
        ← Real.rpow_add (by exact_mod_cast pow_pos hp.pos r : (0 : ℝ) < (p ^ r : ℕ))]
      norm_num; split_ifs <;> simp
    · rw [quadGaussSum_congr_mod (by
          simpa using dvd_mul_of_dvd_right hdiv_b (ZMod.val (c : ZMod (p ^ r)) : ℤ) :
          ((p ^ r : ℕ) : ℤ) ∣ _ - 0) (by rw [sub_self]; exact dvd_zero _)]
      simp only [quadGaussSum_def, zero_mul, zero_add,
        sum_addCharZMod_range (Nat.one_le_pow r p hp.pos), pow_zero, mul_one, addCharZMod_zero]
  · have hlt : t < r := lt_of_le_of_ne ht htr
    have hnd : ¬ (p : ℤ) ∣ b' := fun h1 ↦ hmax hlt ⟨h1, h1⟩
    have hgcd_eq : Nat.gcd (p ^ r) b.natAbs = p ^ t := gcd_prime_pow_int_natAbs hp hlt hb_eq hnd
    obtain ⟨r', hr'_eq⟩ : ∃ r', r = r' + t := ⟨r - t, (Nat.sub_add_cancel ht).symm⟩
    have : NeZero (p ^ r') := ⟨pow_ne_zero r' hp.ne_zero⟩
    by_cases hht : ((p ^ t : ℕ) : ℤ) ∣ h
    · rcases quadGaussSum_odd_prime_pow_complete_sq_coprime (p := p) (r' := r') hp2 (by omega) hnd
          (h / ((p ^ t : ℕ) : ℤ)) with hzero | ⟨C', w', e', hC', hG'⟩
      · exact Or.inl fun c ↦ by
          rw [quadGaussSum_prime_pow_reduce_unit hp hr'_eq hb_eq h c,
            ite_eq_left_iff.mpr fun hc ↦ absurd hht hc, hzero, mul_zero]
      · right
        refine ⟨((p ^ t : ℕ) : ℂ) * C', ((p ^ t : ℕ) : ℤ) * w', e', ?_, fun c ↦ ?_⟩
        · rw [norm_mul, Complex.norm_natCast, hgcd_eq, ← rpow_half_mul_pow hp.pos hr'_eq]; gcongr
        · rw [quadGaussSum_prime_pow_reduce_unit hp hr'_eq hb_eq h c,
            ite_eq_left_iff.mpr fun hc ↦ absurd hht hc, hG',
            show (ZMod.cast ((Units.map (ZMod.castHom (Nat.pow_dvd_pow p (by omega : r' ≤ r))
              (ZMod (p ^ r'))).toMonoidHom c : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ZMod p) =
              (ZMod.cast (c : ZMod (p ^ r)) : ZMod p) from
              cast_zmod_castHom_eq (dvd_pow_self p (by omega)) _ _,
            addCharZMod_inv_lift hp hr'_eq w' c]; ring
    · exact Or.inl fun c ↦ by
        rw [quadGaussSum_prime_pow_reduce_unit hp hr'_eq hb_eq h c,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hht]

private theorem quadGaussSum_two_pow_complete_sq_gen {r : ℕ} [NeZero (2 ^ r)] (hr : 9 ≤ r)
    (b h : ℤ) :
    ∃ (f : ZMod 256 → ℂ) (w : ℤ),
      (∀ v : ZMod 256, ‖f v‖ ≤ Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((Nat.gcd (2 ^ r) b.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ∧
      ∀ c : (ZMod (2 ^ r))ˣ, quadGaussSum (2 ^ r) ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * b) h =
        f (ZMod.cast (c : ZMod (2 ^ r))) *
          addCharZMod (2 ^ r) (w * (ZMod.val ((c⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) : ℤ)) := by
  obtain ⟨t, b', b'', ht, hb_eq, hb_eq2, hmax⟩ := exists_max_pow_dvd (p := 2) r b b
  rw [show b'' = b' from mul_left_cancel₀
    (by exact_mod_cast pow_ne_zero t (by decide : (2 : ℕ) ≠ 0)) (hb_eq2.symm.trans hb_eq)] at hmax
  have h256r : 256 ∣ 2 ^ r := (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
  by_cases htr : t = r
  · have hdiv_b : ((2 ^ r : ℕ) : ℤ) ∣ b := ⟨b', by rwa [htr] at hb_eq⟩
    refine ⟨fun _ ↦ if ((2 ^ r : ℕ) : ℤ) ∣ h then ((2 ^ r : ℕ) : ℂ) else 0, 0, fun _ ↦ ?_,
      fun c ↦ ?_⟩
    · rw [Nat.gcd_eq_left (Int.natCast_dvd.mp hdiv_b), mul_assoc,
        show ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
          ((2 ^ r : ℕ) : ℝ) by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 ^ r : ℕ))]; norm_num]
      split_ifs
      · rw [Complex.norm_natCast]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))
      · rw [norm_zero]; exact mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg _)
    · rw [quadGaussSum_congr_mod (by
          simpa using dvd_mul_of_dvd_right hdiv_b (ZMod.val (c : ZMod (2 ^ r)) : ℤ) :
          ((2 ^ r : ℕ) : ℤ) ∣ _ - 0) (by rw [sub_self]; exact dvd_zero _)]
      simp only [quadGaussSum_def, zero_mul, zero_add,
        sum_addCharZMod_range (Nat.one_le_pow r 2 (by decide)), addCharZMod_zero, mul_one]
  · have hlt : t < r := lt_of_le_of_ne ht htr
    have hnd : ¬ (2 : ℤ) ∣ b' := fun h1 ↦ hmax hlt ⟨h1, h1⟩
    have hgcd_eq : Nat.gcd (2 ^ r) b.natAbs = 2 ^ t :=
      gcd_prime_pow_int_natAbs Nat.prime_two hlt hb_eq hnd
    obtain ⟨r', hr'_eq⟩ : ∃ r', r = r' + t := ⟨r - t, (Nat.sub_add_cancel ht).symm⟩
    by_cases hr'8 : r' ≤ 8
    · let f : ZMod 256 → ℂ := fun u ↦ if Odd (ZMod.val u) ∧ ((2 ^ t : ℕ) : ℤ) ∣ h then
        ((2 ^ t : ℕ) : ℂ) * quadGaussSum (2 ^ r') ((ZMod.val u : ℤ) * b') (h / ((2 ^ t : ℕ) : ℤ))
        else 0
      refine ⟨f, 0, fun u ↦ ?_, fun c ↦ ?_⟩
      · dsimp only [f]; rw [hgcd_eq]; split_ifs with hu
        · rw [norm_mul, Complex.norm_natCast]
          have hcop : Nat.Coprime (2 ^ r') ((ZMod.val u : ℤ) * b').natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact ((Nat.coprime_two_left.mpr hu.1).pow_left r').mul_right
              ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd2 ↦
                hnd (Int.natCast_dvd.mpr hd2)).pow_left r')
          have hq := norm_quadGaussSum_le (Nat.one_le_pow r' 2 (by decide))
            ((ZMod.val u : ℤ) * b') (h / ((2 ^ t : ℕ) : ℤ))
          rw [hcop.gcd_eq_one, Nat.cast_one, mul_one, Real.sqrt_mul (by norm_num),
            Real.sqrt_eq_rpow ((2 ^ r' : ℕ) : ℝ)] at hq
          calc ((2 ^ t : ℕ) : ℝ) * ‖quadGaussSum (2 ^ r') _ _‖
              ≤ ((2 ^ t : ℕ) : ℝ) * (Real.sqrt 2 * ((2 ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
            _ = Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                  ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [mul_left_comm, rpow_half_mul_pow (by decide : 0 < 2) hr'_eq]; ring
        · rw [norm_zero]; positivity
      · rw [zero_mul, addCharZMod_zero, mul_one]
        have hred := quadGaussSum_prime_pow_mul_pow (by decide : 1 ≤ 2) r' t
          ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * b') h
        rw [← hr'_eq] at hred
        rw [show (ZMod.val (c : ZMod (2 ^ r)) : ℤ) * b =
            (ZMod.val (c : ZMod (2 ^ r)) : ℤ) * b' * ((2 ^ t : ℕ) : ℤ) by rw [hb_eq]; ring, hred]
        have hu256 : Odd (ZMod.val (ZMod.cast (c : ZMod (2 ^ r)) : ZMod 256)) :=
          Nat.coprime_two_right.mp ((Nat.coprime_pow_right_iff (by decide : 0 < 8) _ 2).mp
            ((ZMod.isUnit_iff_coprime _ 256).mp (by
              rw [ZMod.natCast_zmod_val]; exact c.isUnit.map (ZMod.castHom h256r (ZMod 256)))))
        dsimp only [f]; split_ifs with hd1 hd2 hd2
        · congr 1; apply quadGaussSum_congr_mod _ (by rw [sub_self]; exact dvd_zero _)
          have h256 : ((256 : ℕ) : ℤ) ∣ (ZMod.val (c : ZMod (2 ^ r)) : ℤ) -
              (ZMod.val (ZMod.cast (c : ZMod (2 ^ r)) : ZMod 256) : ℤ) := by
            rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast
            rw [ZMod.natCast_zmod_val, ← ZMod.cast_natCast h256r, ZMod.natCast_zmod_val]
          rw [show (ZMod.val (c : ZMod (2 ^ r)) : ℤ) * b' -
              (ZMod.val (ZMod.cast (c : ZMod (2 ^ r)) : ZMod 256) : ℤ) * b' =
              b' * ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) -
                (ZMod.val (ZMod.cast (c : ZMod (2 ^ r)) : ZMod 256) : ℤ)) by ring]
          exact dvd_mul_of_dvd_right ((Int.natCast_dvd_natCast.mpr
            ((show 256 = 2 ^ 8 by decide) ▸ Nat.pow_dvd_pow 2 hr'8)).trans h256) _
        · exact absurd ⟨hu256, hd1⟩ hd2
        · exact absurd hd2.2 hd1
        · rfl
    · have hr'9 : 9 ≤ r' := by omega
      have : NeZero (2 ^ r') := ⟨pow_ne_zero r' (by decide)⟩
      set uB : (ZMod (2 ^ r'))ˣ := (isUnit_int_of_not_dvd_prime_pow Nat.prime_two hnd).unit
      obtain ⟨f₀, w₀, hf₀, hG₀⟩ := quadGaussSum_two_pow_complete_sq (r := r') hr'9
        (ε := 1) (by norm_num) (d := 1) squarefree_one (h / ((2 ^ t : ℕ) : ℤ))
      by_cases hht : ((2 ^ t : ℕ) : ℤ) ∣ h
      · refine ⟨fun v ↦ ((2 ^ t : ℕ) : ℂ) * f₀ (ZMod.cast v * ZMod.cast (uB : ZMod (2 ^ r'))),
          ((2 ^ t : ℕ) : ℤ) * (w₀ * (ZMod.val ((uB⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ℤ)),
          fun v ↦ ?_, fun c ↦ ?_⟩
        · rw [norm_mul, Complex.norm_natCast, hgcd_eq]
          have hfv : ‖f₀ (ZMod.cast v * ZMod.cast (uB : ZMod (2 ^ r')))‖ ≤
              Real.sqrt 2 * ((2 ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by simpa using hf₀ _
          calc ((2 ^ t : ℕ) : ℝ) * ‖f₀ _‖
              ≤ ((2 ^ t : ℕ) : ℝ) * (Real.sqrt 2 * ((2 ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
            _ = Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                  ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [mul_left_comm, rpow_half_mul_pow (by decide : 0 < 2) hr'_eq]; ring
        · rw [quadGaussSum_prime_pow_reduce_unit Nat.prime_two hr'_eq hb_eq h c,
            ite_eq_left_iff.mpr fun hc ↦ absurd hht hc]
          set c' : (ZMod (2 ^ r'))ˣ := Units.map
            (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : r' ≤ r)) (ZMod (2 ^ r'))).toMonoidHom c
          have hcast8 : (ZMod.cast ((c' * uB : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ZMod 8) =
              (ZMod.cast (ZMod.cast (c : ZMod (2 ^ r)) : ZMod 256) : ZMod 8) *
                (ZMod.cast (uB : ZMod (2 ^ r')) : ZMod 8) := by
            have h8r' : 8 ∣ 2 ^ r' := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
            change ZMod.castHom h8r' (ZMod 8) ((c' : ZMod (2 ^ r')) * (uB : ZMod (2 ^ r'))) = _
            rw [map_mul]; congr 1
            change ZMod.castHom h8r' (ZMod 8) (ZMod.castHom
                (Nat.pow_dvd_pow 2 (by omega : r' ≤ r)) (ZMod (2 ^ r')) (c : ZMod (2 ^ r))) =
              ZMod.castHom (by decide : 8 ∣ 256) (ZMod 8)
                (ZMod.castHom h256r (ZMod 256) (c : ZMod (2 ^ r)))
            rw [← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_comp]
          rw [quadGaussSum_congr_mul_unit (uB := uB) rfl c' _, hG₀ (c' * uB), hcast8,
            addCharZMod_mul_inv_unit, addCharZMod_inv_lift Nat.prime_two hr'_eq _ c]; ring
      · refine ⟨fun _ ↦ 0, 0, fun _ ↦ by rw [norm_zero]; positivity, fun c ↦ ?_⟩
        rw [zero_mul, quadGaussSum_prime_pow_reduce_unit Nat.prime_two hr'_eq hb_eq h c,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hht]

/-! ### 4. Prime-Power and Global Bounds for `diagQuadKloostermanInvSum` -/

private theorem finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (x : ℝ) : (∏ i ∈ s, f i) ^ x = ∏ i ∈ s, (f i) ^ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem twistedKloosterman_eq_eMod_local {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ → ℂ)
    (A B : ℤ) :
    twistedKloosterman q χ A B = ∑ c : (ZMod q)ˣ, χ c *
      eMod q ((A : ZMod q) * (c : ZMod q) + (B : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  rw [twistedKloosterman_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_; congr 1
  rw [← eMod_intCast]; congr 1; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem addCharZMod_mul_eMod_inv {q : ℕ} [NeZero q] (W m u : ℤ) (c : (ZMod q)ˣ) :
    addCharZMod q (W * (ZMod.val ((c⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)) *
      eMod q (-(c : ZMod q) * (m : ZMod q) + (u : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) =
    eMod q (((-m : ℤ) : ZMod q) * (c : ZMod q) +
      ((u + W : ℤ) : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  rw [← eMod_intCast (q := q) (W * (ZMod.val ((c⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)), ← eMod_add]
  congr 1; push_cast; rw [ZMod.natCast_zmod_val]; ring

private theorem prod4_sqrt2_rpow_half (q : ℕ) (g : Fin 4 → ℝ) :
    (∏ j : Fin 4, (Real.sqrt 2 * (q : ℝ) ^ ((1 : ℝ) / 2) * g j)) =
      4 * (q : ℝ) ^ 2 * ∏ j : Fin 4, g j := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h2 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hq : ((q : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 = (q : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg q)]; norm_num
  rw [h2, hq]

/-- Uniform prime-power bound for `diagQuadKloostermanInvSum`:
for every prime `p`, `r ≥ 1`, nonzero `a : Fin 4 → ℤ`, arbitrary `h : Fin 4 → ℤ`, and `m u : ℤ`,
`‖S^*(p^r; a, h, m, u)‖ ≤ C_p * (p^r)^(11/4) * gcd(p^r, |m|)^(1/4) * ∏_j gcd(p^r, |a_j|)^(1/2)`
with `C_2 = 64` and `C_p = 4` for odd primes `p`. -/
theorem norm_diagQuadKloostermanInvSum_prime_pow_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (a h : Fin 4 → ℤ) (ha : ∀ j, a j ≠ 0) (m u : ℤ) :
    ‖diagQuadKloostermanInvSum (p ^ r) a h m u‖ ≤
      (if p = 2 then (64 : ℝ) else 4) * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
        ((Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
        (∏ j : Fin 4, (Nat.gcd (p ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨hpr_pos.ne'⟩
  let Gprod : ℝ := ∏ j : Fin 4, (Nat.gcd (p ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)
  have hGprod_nn : 0 ≤ Gprod := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let Mgcd : ℝ := (Nat.gcd (p ^ r) m.natAbs : ℝ)
  have hMgcd_ge1 : 1 ≤ Mgcd := by
    dsimp [Mgcd]; exact_mod_cast Nat.gcd_pos_of_pos_left m.natAbs hpr_pos
  have hpr_posR : (0 : ℝ) < (p ^ r : ℕ) := by exact_mod_cast hpr_pos
  have hq_norm : ∀ x : (ZMod p)ˣ, ‖(quadraticChar (ZMod p) (x : ZMod p) : ℂ)‖ = 1 := fun x ↦ by
    rcases quadraticChar_dichotomy (Units.ne_zero x) with h1 | h1 <;> simp [h1]
  have ht_gcd : ∀ t ≤ r, ∀ {A' : ℤ}, (-m) = ((p ^ t : ℕ) : ℤ) * A' →
      ((p ^ t : ℕ) : ℝ) ≤ Mgcd := fun t ht {A'} hA' ↦ by
    have hpt_m : p ^ t ∣ m.natAbs := Int.natCast_dvd.mp ⟨-A', by linarith [hA']⟩
    dsimp [Mgcd]
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpr_pos)
      (Nat.dvd_gcd (Nat.pow_dvd_pow p ht) hpt_m)
  have hrpow_split : ∀ s t : ℕ, s + t = r →
      ((p ^ t : ℕ) : ℝ) * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
        ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := fun s t hst ↦ by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [← hst, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      ← Real.rpow_natCast (p : ℝ) t, ← Real.rpow_natCast (p : ℝ) s,
      ← Real.rpow_natCast (p : ℝ) (s + t), ← Real.rpow_mul hpR.le,
      ← Real.rpow_mul hpR.le, ← Real.rpow_mul hpR.le,
      ← Real.rpow_add hpR, ← Real.rpow_add hpR]
    congr 1; push_cast; ring
  have hrpow_two_three_fourths :
      ((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
        ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
    rw [← Real.rpow_natCast ((p ^ r : ℕ) : ℝ) 2, ← Real.rpow_add hpr_posR]
    congr 1; norm_num
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hr16 : r ≤ 16
    · rw [diagQuadKloostermanInvSum_eq_sum_units]
      have hterm : ∀ c : (ZMod (2 ^ r))ˣ,
          ‖diagQuadInvTerm (2 ^ r) a h m u c‖ ≤ 4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod := fun c ↦ by
        dsimp only [diagQuadInvTerm]
        rw [norm_mul, show ‖eMod (2 ^ r) _‖ = 1 from norm_addCharZMod _ _, mul_one, norm_prod]
        have hfac : ∀ j : Fin 4,
            ‖quadGaussSum (2 ^ r) ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j) (h j)‖ ≤
              Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                (Nat.gcd (2 ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2) := fun j ↦ by
          have hcop_c : Nat.Coprime (ZMod.val (c : ZMod (2 ^ r))) (2 ^ r) :=
            (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact c.isUnit)
          have hgcd_eq : Nat.gcd (2 ^ r) ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j).natAbs =
              Nat.gcd (2 ^ r) (a j).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_comm, hcop_c.gcd_mul_left_cancel,
              Nat.gcd_comm]
          have hq := norm_quadGaussSum_le hpr_pos
            ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j) (h j)
          rw [hgcd_eq, Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((2 ^ r : ℕ) : ℝ),
            Real.sqrt_eq_rpow (Nat.gcd (2 ^ r) (a j).natAbs : ℝ)] at hq
          exact hq.trans_eq (by ring)
        exact (finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hfac j).trans_eq
          (prod4_sqrt2_rpow_half (2 ^ r) _)
      have hcard : (Fintype.card (ZMod (2 ^ r))ˣ : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        exact_mod_cast (Fintype.card_le_of_injective Units.val Units.val_injective).trans_eq
          (ZMod.card (2 ^ r))
      have h16 : ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 16 := by
        have hle : ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ 16 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hr16
        calc ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
            ≤ ((2 ^ 16 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
          _ = 16 := by rw [show ((2 ^ 16 : ℕ) : ℝ) = 16 ^ (4 : ℕ) by norm_num,
              ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
      have hpow3 : ((2 ^ r : ℕ) : ℝ) ^ 3 =
          ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hpr_posR]; congr 1; norm_num
      have hMg1 : (1 : ℝ) ≤ Mgcd ^ ((1 : ℝ) / 4) := Real.one_le_rpow hMgcd_ge1 (by norm_num)
      calc ‖∑ c : (ZMod (2 ^ r))ˣ, diagQuadInvTerm (2 ^ r) a h m u c‖
          ≤ ∑ _c : (ZMod (2 ^ r))ˣ, 4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ hterm c)
        _ = (Fintype.card (ZMod (2 ^ r))ˣ : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod) := by gcongr
        _ = 4 * ((2 ^ r : ℕ) : ℝ) ^ 3 * Gprod := by ring
        _ = 4 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Gprod := by
            rw [hpow3]; ring
        _ ≤ 4 * 16 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * (Mgcd ^ ((1 : ℝ) / 4)) * Gprod := by
            have hstep : 4 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                  ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Gprod ≤
                4 * 16 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Gprod := by gcongr
            calc 4 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                    ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Gprod
                ≤ 4 * 16 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Gprod := hstep
              _ = 4 * 16 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * 1 * Gprod := by ring
              _ ≤ 4 * 16 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * (Mgcd ^ ((1 : ℝ) / 4)) * Gprod := by
                  gcongr
        _ = (if (2 : ℕ) = 2 then (64 : ℝ) else 4) * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
              Mgcd ^ ((1 : ℝ) / 4) * Gprod := by norm_num
    · have hr17 : 17 ≤ r := by omega
      choose f w hf hG using fun j : Fin 4 ↦ quadGaussSum_two_pow_complete_sq_gen (by omega : 9 ≤ r)
        (a j) (h j)
      let F : ZMod 256 → ℂ := fun v ↦ ∏ j : Fin 4, f j v
      let M : ℝ := 4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod
      have hM_pos : 0 < M := by
        have hGpos : 0 < Gprod := Finset.prod_pos fun j _ ↦
          Real.rpow_pos_of_pos (by exact_mod_cast Nat.gcd_pos_of_pos_left (a j).natAbs hpr_pos) _
        have := ha 0; positivity
      have hF_le : ∀ v : ZMod 256, ‖F v‖ ≤ M := fun v ↦ by
        dsimp only [F, M]; rw [norm_prod]
        exact (finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hf j v).trans_eq
          (prod4_sqrt2_rpow_half (2 ^ r) _)
      let χ : (ZMod (2 ^ r))ˣ → ℂ := fun c ↦ F (ZMod.cast (c : ZMod (2 ^ r))) / (M : ℂ)
      let W : ℤ := ∑ j : Fin 4, w j
      have hS_eq : diagQuadKloostermanInvSum (2 ^ r) a h m u =
          (M : ℂ) * twistedKloosterman (2 ^ r) χ (-m) (u + W) := by
        rw [diagQuadKloostermanInvSum_eq_sum_units, twistedKloosterman_eq_eMod_local,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [diagQuadInvTerm, χ]
        have hprod_eq : (∏ j : Fin 4, quadGaussSum (2 ^ r)
            ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j) (h j)) =
            F (ZMod.cast (c : ZMod (2 ^ r))) * addCharZMod (2 ^ r)
              (W * (ZMod.val ((c⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) : ℤ)) := by
          simp_rw [hG, Finset.prod_mul_distrib, finset_prod_addCharZMod, ← Finset.sum_mul]; rfl
        have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
        rw [hprod_eq, mul_assoc, addCharZMod_mul_eMod_inv, ← mul_assoc,
          mul_div_cancel₀ _ hM_ne]
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := exists_max_pow_dvd (p := 2) r (-m) (u + W)
      obtain ⟨s, hst⟩ : ∃ s, s + t = r := ⟨r - t, Nat.sub_add_cancel ht⟩
      have hK_le : ‖twistedKloosterman (2 ^ r) χ (-m) (u + W)‖ ≤
          16 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        by_cases hs16 : s ≤ 16
        · have htriv : ‖twistedKloosterman (2 ^ r) χ (-m) (u + W)‖ ≤ ((2 ^ r : ℕ) : ℝ) :=
            norm_twistedKloosterman_le_card χ (fun c ↦ by
              dsimp only [χ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
              exact div_le_one_of_le₀ (hF_le _) hM_pos.le) (-m) (u + W)
          have hs16_pow : ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 16 := by
            have hle : ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ 16 : ℕ) : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by decide) hs16
            calc ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
                ≤ ((2 ^ 16 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
              _ = 16 := by rw [show ((2 ^ 16 : ℕ) : ℝ) = 16 ^ (4 : ℕ) by norm_num,
                  ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
          have hr_eq : ((2 ^ r : ℕ) : ℝ) =
              ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                (((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [← hrpow_split s t hst, ← mul_assoc, mul_comm (((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4)),
              mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (2 ^ s : ℕ)),
              show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one, mul_comm,
              ← Nat.cast_mul, ← pow_add, hst]
          calc ‖twistedKloosterman (2 ^ r) χ (-m) (u + W)‖ ≤ ((2 ^ r : ℕ) : ℝ) := htriv
            _ = ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                  (((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := hr_eq
            _ ≤ 16 * (((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
                gcongr
            _ = _ := by ring
        · have hs17 : 17 ≤ s := by omega
          have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by decide)⟩
          have : NeZero (2 ^ (s + t)) := hst ▸ (inferInstance : NeZero (2 ^ r))
          let χs : (ZMod (2 ^ s))ˣ → ℂ := fun c ↦ F (ZMod.cast (c : ZMod (2 ^ s))) / (M : ℂ)
          have hχ_pull : ∀ c : (ZMod (2 ^ (s + t)))ˣ,
              (fun c : (ZMod (2 ^ (s + t)))ˣ ↦
                F (ZMod.cast (c : ZMod (2 ^ (s + t)))) / (M : ℂ)) c =
              χs (Units.map (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right s t))
                (ZMod (2 ^ s))).toMonoidHom c) := fun c ↦ by
            dsimp only [χs]; congr 2
            have hd1 : 256 ∣ 2 ^ s :=
              (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
            have hd2 : 2 ^ s ∣ 2 ^ (s + t) := Nat.pow_dvd_pow 2 (Nat.le_add_right s t)
            change ZMod.castHom (dvd_trans hd1 hd2) (ZMod 256) (c : ZMod (2 ^ (s + t))) =
              ZMod.castHom hd1 (ZMod 256)
                (ZMod.castHom hd2 (ZMod (2 ^ s)) (c : ZMod (2 ^ (s + t))))
            rw [← RingHom.comp_apply, ZMod.castHom_comp]
          have hfac : twistedKloosterman (2 ^ r) χ (-m) (u + W) =
              ((2 ^ t : ℕ) : ℂ) * twistedKloosterman (2 ^ s) χs A' B' := by
            have hrew : twistedKloosterman (2 ^ r) χ (-m) (u + W) =
                twistedKloosterman (2 ^ (s + t))
                  (fun c ↦ F (ZMod.cast (c : ZMod (2 ^ (s + t)))) / (M : ℂ)) (-m) (u + W) := by
              cases hst; rfl
            rw [hrew]
            exact twistedKloosterman_prime_pow_factor Nat.prime_two (by omega) hχ_pull hA' hB'
          have hKs : ‖twistedKloosterman (2 ^ s) χs A' B'‖ ≤
              4 * ((2 ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
            norm_twistedKloosterman_prime_pow_coprime_le Nat.prime_two (by omega) χs (fun c ↦ by
              dsimp only [χs]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
              exact div_le_one_of_le₀ (hF_le _) hM_pos.le) (hmax (by omega)) (fun a b hab ↦ by
              dsimp only [χs]; congr 2
              have hd1 : 256 ∣ 2 ^ (s - s / 2) :=
                (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
              have hd2 : 2 ^ (s - s / 2) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
              change ZMod.castHom (dvd_trans hd1 hd2) (ZMod 256) (a : ZMod (2 ^ s)) =
                ZMod.castHom (dvd_trans hd1 hd2) (ZMod 256) (b : ZMod (2 ^ s))
              rw [← ZMod.castHom_comp hd1 hd2, RingHom.comp_apply, RingHom.comp_apply]
              exact congrArg (ZMod.castHom hd1 (ZMod 256)) hab)
          rw [hfac, norm_mul, Complex.norm_natCast]
          calc ((2 ^ t : ℕ) : ℝ) * ‖twistedKloosterman (2 ^ s) χs A' B'‖
              ≤ ((2 ^ t : ℕ) : ℝ) * (4 * ((2 ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
            _ = 4 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [mul_left_comm, hrpow_split s t hst]; ring
            _ ≤ 16 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                gcongr; norm_num
      have htg := ht_gcd t ht hA'
      rw [hS_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
      calc M * ‖twistedKloosterman (2 ^ r) χ (-m) (u + W)‖
          ≤ (4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod) *
              (16 * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hK_le hM_pos.le
        _ = 64 * (((2 ^ r : ℕ) : ℝ) ^ (2 : ℕ) * ((2 ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Gprod := by ring
        _ = 64 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
              ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Gprod := by rw [hrpow_two_three_fourths]
        _ ≤ 64 * ((2 ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Mgcd ^ ((1 : ℝ) / 4) * Gprod := by gcongr
        _ = _ := by simp [Mgcd, Gprod]
  · by_cases hzero : ∃ j : Fin 4, ∀ c : (ZMod (p ^ r))ˣ,
        quadGaussSum (p ^ r) ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * a j) (h j) = 0
    · rcases hzero with ⟨j₀, hj₀⟩
      rw [show diagQuadKloostermanInvSum (p ^ r) a h m u = 0 by
        rw [diagQuadKloostermanInvSum_eq_sum_units]
        exact Finset.sum_eq_zero fun c _ ↦ by
          dsimp only [diagQuadInvTerm]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (hj₀ c), zero_mul], norm_zero]; positivity
    · choose C w e hC hG using fun j : Fin 4 ↦
        (quadGaussSum_odd_prime_pow_complete_sq hp2 (a j) (h j)).resolve_left
          (fun hzj ↦ hzero ⟨j, hzj⟩)
      set Ctot : ℂ := ∏ j : Fin 4, C j; set E : ℕ := ∑ j : Fin 4, e j
      set W : ℤ := ∑ j : Fin 4, w j
      let χ : (ZMod (p ^ r))ˣ → ℂ := fun c ↦
        (quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ r)) : ZMod p) : ℂ) ^ E
      have hχ_norm : ∀ {k : ℕ} [NeZero (p ^ k)] (hk : 1 ≤ k) (c : (ZMod (p ^ k))ˣ),
          ‖(quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ k)) : ZMod p) : ℂ) ^ E‖ ≤ 1 :=
        fun {k} _ hk c ↦ by
          rw [norm_pow]; have hu : IsUnit (ZMod.cast (c : ZMod (p ^ k)) : ZMod p) :=
            c.isUnit.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
          rcases quadraticChar_dichotomy hu.ne_zero with hq | hq <;> simp [hq]
      have hCtot_le : ‖Ctot‖ ≤ ((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * Gprod := by
        dsimp only [Ctot]; rw [norm_prod]
        calc ∏ j : Fin 4, ‖C j‖
            ≤ ∏ j : Fin 4, (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((Nat.gcd (p ^ r) (a j).natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
              finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hC j
          _ = (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 * Gprod := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * Gprod := by
              rw [← Real.rpow_natCast (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) 4,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p ^ r : ℕ))]; norm_num
      have hS_eq : diagQuadKloostermanInvSum (p ^ r) a h m u =
          Ctot * twistedKloosterman (p ^ r) χ (-m) (u + W) := by
        rw [diagQuadKloostermanInvSum_eq_sum_units, twistedKloosterman_eq_eMod_local,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [diagQuadInvTerm, Ctot, χ]
        have hprod_eq : (∏ j : Fin 4, quadGaussSum (p ^ r)
            ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * a j) (h j)) =
            (∏ j : Fin 4, C j) *
              ((quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ r)) : ZMod p) : ℂ) ^ E) *
              addCharZMod (p ^ r)
                (W * (ZMod.val ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) : ℤ)) := by
          simp_rw [hG, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, finset_prod_addCharZMod,
            ← Finset.sum_mul]; rfl
        rw [hprod_eq, mul_assoc, mul_assoc, addCharZMod_mul_eMod_inv, ← mul_assoc]
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := exists_max_pow_dvd (p := p) r (-m) (u + W)
      obtain ⟨s, hst⟩ : ∃ s, s + t = r := ⟨r - t, Nat.sub_add_cancel ht⟩
      have hK_le : ‖twistedKloosterman (p ^ r) χ (-m) (u + W)‖ ≤
          4 * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        by_cases hs0 : s = 0
        · have htr : t = r := by omega
          subst htr
          calc ‖twistedKloosterman (p ^ t) χ (-m) (u + W)‖ ≤ ((p ^ t : ℕ) : ℝ) :=
                norm_twistedKloosterman_le_card χ (hχ_norm hr) (-m) (u + W)
            _ = ((p ^ t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_add (by exact_mod_cast hpr_pos : (0 : ℝ) < (p ^ t : ℕ))]; norm_num
            _ ≤ 4 * ((p ^ t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (p ^ t : ℕ)) ((3 : ℝ) / 4),
                  Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (p ^ t : ℕ)) ((1 : ℝ) / 4)]
        · have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
          have : NeZero (p ^ (s + t)) := hst ▸ (inferInstance : NeZero (p ^ r))
          let χs : (ZMod (p ^ s))ˣ → ℂ := fun c ↦
            (quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ s)) : ZMod p) : ℂ) ^ E
          have hχ_pull : ∀ c : (ZMod (p ^ (s + t)))ˣ,
              (fun c : (ZMod (p ^ (s + t)))ˣ ↦
                (quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ (s + t))) : ZMod p) : ℂ) ^ E) c =
              χs (Units.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_add_right s t))
                (ZMod (p ^ s))).toMonoidHom c) := fun c ↦ by
            dsimp only [χs]; congr 3
            exact (cast_zmod_castHom_eq (dvd_pow_self p (by omega)) _ _).symm
          have hfac : twistedKloosterman (p ^ r) χ (-m) (u + W) =
              ((p ^ t : ℕ) : ℂ) * twistedKloosterman (p ^ s) χs A' B' := by
            have hrew : twistedKloosterman (p ^ r) χ (-m) (u + W) =
                twistedKloosterman (p ^ (s + t))
                  (fun c ↦ (quadraticChar (ZMod p)
                    (ZMod.cast (c : ZMod (p ^ (s + t))) : ZMod p) : ℂ) ^ E) (-m) (u + W) := by
              cases hst; rfl
            rw [hrew]; exact twistedKloosterman_prime_pow_factor hp (by omega) hχ_pull hA' hB'
          have hKs : ‖twistedKloosterman (p ^ s) χs A' B'‖ ≤
              4 * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
            by_cases hs1 : s = 1
            · subst hs1
              let χ₁ : (ZMod p)ˣ → ℂ := fun c ↦ (quadraticChar (ZMod p) (c : ZMod p) : ℂ) ^ E
              have h1_eq : twistedKloosterman (p ^ 1) χs A' B' = twistedKloosterman p χ₁ A' B' := by
                have hcast : ∀ (n : ℕ) [NeZero n] (hn : n = p),
                    twistedKloosterman n
                      (fun c ↦ (quadraticChar (ZMod p) (ZMod.cast (c : ZMod n) : ZMod p) : ℂ) ^ E)
                      A' B' = twistedKloosterman p χ₁ A' B' := by
                  intro n _ hn; subst hn; rw [twistedKloosterman_def, twistedKloosterman_def]
                  refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [χ₁]; rw [ZMod.cast_id]
                exact hcast (p ^ 1) (pow_one p)
              rw [h1_eq, pow_one]
              have hχ₁_mul : ∀ x y : (ZMod p)ˣ, χ₁ (x * y) = χ₁ x * χ₁ y := fun x y ↦ by
                dsimp only [χ₁]; rw [Units.val_mul, map_mul, Int.cast_mul, mul_pow]
              have hχ₁_norm : ∀ x : (ZMod p)ˣ, ‖χ₁ x‖ = 1 := fun x ↦ by
                dsimp only [χ₁]; rw [norm_pow, hq_norm x, one_pow]
              have hχ₁_inv : ∀ x : (ZMod p)ˣ, χ₁ x⁻¹ = χ₁ x := fun x ↦ by
                dsimp only [χ₁]; congr 2
                have hmul : quadraticChar (ZMod p) (x : ZMod p) *
                    quadraticChar (ZMod p) ((x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
                  rw [← map_mul]; change quadraticChar (ZMod p) ((x * x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
                  simp
                rcases quadraticChar_dichotomy (Units.ne_zero x) with h1 | h1 <;> nlinarith
              have hχ₁_sum : ∀ c : (ZMod p)ˣ,
                  ‖∑ b : (ZMod p)ˣ, χ₁ b * addCharZMod p
                      ((ZMod.val (c : ZMod p) : ℤ) * (ZMod.val (b : ZMod p) : ℤ))‖ ≤
                    Real.sqrt (p : ℝ) := fun c ↦ by
                have hrew_e : ∑ b : (ZMod p)ˣ, χ₁ b * addCharZMod p
                      ((ZMod.val (c : ZMod p) : ℤ) * (ZMod.val (b : ZMod p) : ℤ)) =
                    ∑ b : (ZMod p)ˣ, χ₁ b * eMod p ((c : ZMod p) * (b : ZMod p)) :=
                  Finset.sum_congr rfl fun b _ ↦ by
                    congr 1; rw [← eMod_intCast]; congr 1; push_cast
                    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                rw [hrew_e]
                rcases Nat.mod_two_eq_zero_or_one E with hE | hE
                · have hχ1 : ∀ b : (ZMod p)ˣ, χ₁ b = 1 := fun b ↦ by
                    dsimp only [χ₁]
                    rcases quadraticChar_dichotomy (Units.ne_zero b) with h1 | h1
                    · rw [h1, Int.cast_one, one_pow]
                    · rw [h1, Int.cast_neg, Int.cast_one, show E = 2 * (E / 2) by omega, pow_mul]
                      norm_num
                  have hsum_eq : ∑ b : (ZMod p)ˣ, χ₁ b * eMod p ((c : ZMod p) * (b : ZMod p)) =
                      -1 := by
                    simp_rw [hχ1, one_mul]
                    have h0 : ∑ x : ZMod p, eMod p ((c : ZMod p) * x) = 0 := by
                      rw [sum_eMod_mul]; simp [Units.ne_zero c]
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), mul_zero,
                      show eMod p 0 = 1 by simp [eMod]] at h0
                    have hbij : ∑ b : (ZMod p)ˣ, eMod p ((c : ZMod p) * (b : ZMod p)) =
                        ∑ x ∈ Finset.univ.erase (0 : ZMod p), eMod p ((c : ZMod p) * x) :=
                      Finset.sum_bij (fun b _ ↦ (b : ZMod p))
                        (fun b _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero b, Finset.mem_univ _⟩)
                        (fun _ _ _ _ h ↦ Units.ext h)
                        (fun y hy ↦
                          ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
                        (fun _ _ ↦ rfl)
                    rw [hbij]; linear_combination h0
                  rw [hsum_eq, norm_neg, norm_one]
                  exact Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
                · have hχq : ∀ b : (ZMod p)ˣ, χ₁ b = (quadraticChar (ZMod p) (b : ZMod p) : ℂ) :=
                    fun b ↦ by
                      dsimp only [χ₁]
                      rcases quadraticChar_dichotomy (Units.ne_zero b) with h1 | h1
                      · rw [h1, Int.cast_one, one_pow]
                      · rw [h1, Int.cast_neg, Int.cast_one, show E = 2 * (E / 2) + 1 by omega,
                          pow_succ, pow_mul]; norm_num
                  have hc_ndvd : ¬ (p : ℤ) ∣ (ZMod.val (c : ZMod p) : ℤ) := fun hd ↦ by
                    have h0 : (c : ZMod p) = 0 := by
                      rw [← ZMod.natCast_zmod_val (c : ZMod p), ZMod.natCast_eq_zero_iff]
                      exact Int.ofNat_dvd.mp hd
                    exact Units.ne_zero c h0
                  have hsum_eq : ∑ b : (ZMod p)ˣ, χ₁ b * eMod p ((c : ZMod p) * (b : ZMod p)) =
                      quadGaussSum p (ZMod.val (c : ZMod p) : ℤ) 0 := by
                    rw [quadGaussSum_prime_eq_sum_quadChar hp2 _ hc_ndvd]
                    refine Finset.sum_congr rfl fun b _ ↦ ?_
                    rw [hχq b]; congr 1; rw [← eMod_intCast]; congr 1; push_cast
                    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                  rw [hsum_eq]
                  have hsq := quadGaussSum_zero_linear_prime_pow hp hp2 hc_ndvd (r := 1)
                  rw [pow_one] at hsq
                  exact le_of_eq
                    (((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm)
              exact (norm_twistedKloosterman_prime_le χ₁ hχ₁_mul hχ₁_norm hχ₁_inv hχ₁_sum
                (hmax (by omega))).trans (by gcongr; norm_num)
            · exact norm_twistedKloosterman_prime_pow_coprime_le hp (by omega) χs
                (hχ_norm (by omega)) (hmax (by omega)) (fun x y hxy ↦ by
                  dsimp only [χs]; congr 3
                  have hd1 : p ∣ p ^ (s - s / 2) := dvd_pow_self p (by omega)
                  have hd2 : p ^ (s - s / 2) ∣ p ^ s := Nat.pow_dvd_pow p (by omega)
                  change ZMod.castHom (dvd_trans hd1 hd2) (ZMod p) (x : ZMod (p ^ s)) =
                    ZMod.castHom (dvd_trans hd1 hd2) (ZMod p) (y : ZMod (p ^ s))
                  rw [← ZMod.castHom_comp hd1 hd2, RingHom.comp_apply, RingHom.comp_apply]
                  exact congrArg (ZMod.castHom hd1 (ZMod p)) hxy)
          rw [hfac, norm_mul, Complex.norm_natCast]
          calc ((p ^ t : ℕ) : ℝ) * ‖twistedKloosterman (p ^ s) χs A' B'‖
              ≤ ((p ^ t : ℕ) : ℝ) * (4 * ((p ^ s : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
            _ = 4 * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [mul_left_comm, hrpow_split s t hst]; ring
      have htg := ht_gcd t ht hA'
      rw [hS_eq, norm_mul]
      calc ‖Ctot‖ * ‖twistedKloosterman (p ^ r) χ (-m) (u + W)‖
          ≤ (((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * Gprod) *
              (4 * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hCtot_le hK_le (norm_nonneg _) (by positivity)
        _ = 4 * (((p ^ r : ℕ) : ℝ) ^ (2 : ℕ) * ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Gprod := by ring
        _ = 4 * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Gprod := by
            rw [hrpow_two_three_fourths]
        _ ≤ 4 * ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * Mgcd ^ ((1 : ℝ) / 4) * Gprod := by gcongr
        _ = _ := by simp [hp2, Mgcd, Gprod]

private theorem norm_diagQuadKloostermanInvSum_primeFactors_le :
    ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) → ∀ (m u : ℤ),
      ‖diagQuadKloostermanInvSum q a h m u‖ ≤
        (∏ p ∈ q.primeFactors, (if p = 2 then (64 : ℝ) else 4)) * (q : ℝ) ^ ((11 : ℝ) / 4) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a h ha m u
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hp_pr : q.minFac.Prime := Nat.minFac_prime hq1
      set p := q.minFac; set r := q.factorization p; set q₂ := q / p ^ r
      have hr : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) (Nat.minFac_dvd q)
      have hq_eq : q = p ^ r * q₂ := (Nat.mul_div_cancel' (Nat.ordProj_dvd q p)).symm
      have hcop : Nat.Coprime (p ^ r) q₂ := (Nat.coprime_ordCompl hp_pr (by omega)).pow_left r
      have hq₂_pos : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq_eq; omega
      have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp_pr.pos
      have h1 := norm_diagQuadKloostermanInvSum_prime_pow_le hp_pr hr a
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod (p ^ r))⁻¹) : ℕ) : ℤ)) ha m
        (u * ((ZMod.val ((q₂ : ZMod (p ^ r))⁻¹) : ℕ) : ℤ) ^ 2)
      have h2 := ih q₂ (by
        have hlt : 1 < p ^ r := one_lt_pow₀ hp_pr.one_lt (by omega)
        calc q₂ = 1 * q₂ := (one_mul _).symm
          _ < p ^ r * q₂ := Nat.mul_lt_mul_of_pos_right hlt hq₂_pos
          _ = q := hq_eq.symm) hq₂_pos a
        (fun j ↦ h j * ((ZMod.val (((p ^ r : ℕ) : ZMod q₂)⁻¹) : ℕ) : ℤ)) ha m
        (u * ((ZMod.val (((p ^ r : ℕ) : ZMod q₂)⁻¹) : ℕ) : ℤ) ^ 2)
      rw [hq_eq, diagQuadKloostermanInvSum_mul_of_coprime hpr_pos hq₂_pos hcop, norm_mul]
      have hp_notMem : p ∉ q₂.primeFactors := fun hmem ↦ by
        have h1d : p ∣ Nat.gcd (p ^ r) q₂ :=
          Nat.dvd_gcd (dvd_pow_self p (by omega)) (Nat.dvd_of_mem_primeFactors hmem)
        rw [hcop.gcd_eq_one] at h1d
        exact absurd (Nat.le_of_dvd (by decide) h1d) (not_le.mpr hp_pr.one_lt)
      have hgcd_rpow : ∀ (x : ℝ) (n : ℕ), ((Nat.gcd (p ^ r * q₂) n : ℝ) ^ x) =
          ((Nat.gcd (p ^ r) n : ℝ) ^ x) * ((Nat.gcd q₂ n : ℝ) ^ x) :=
        fun x n ↦ by rw [gcd_mul_of_coprime hcop, Nat.cast_mul, Real.mul_rpow (by positivity)
          (by positivity)]
      rw [show (∏ s ∈ (p ^ r * q₂).primeFactors, (if s = 2 then (64 : ℝ) else 4)) =
            (if p = 2 then (64 : ℝ) else 4) *
              (∏ s ∈ q₂.primeFactors, (if s = 2 then (64 : ℝ) else 4)) by
            rw [Nat.primeFactors_mul (pow_ne_zero r hp_pr.ne_zero) (by omega),
              Nat.primeFactors_pow p (by omega), hp_pr.primeFactors, Finset.singleton_union,
              Finset.prod_insert hp_notMem],
        show ((p ^ r * q₂ : ℕ) : ℝ) ^ ((11 : ℝ) / 4) =
            ((p ^ r : ℕ) : ℝ) ^ ((11 : ℝ) / 4) * (q₂ : ℝ) ^ ((11 : ℝ) / 4) by
            rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)],
        hgcd_rpow ((1 : ℝ) / 4) m.natAbs,
        show (∏ j : Fin 4, (Nat.gcd (p ^ r * q₂) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) =
            (∏ j : Fin 4, (Nat.gcd (p ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
            (∏ j : Fin 4, (Nat.gcd q₂ (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ hgcd_rpow _ _]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- **Global bound for `diagQuadKloostermanInvSum`**: for every `ε > 0`, there is `C > 0`
such that for all `q ≥ 1`, nonzero `a : Fin 4 → ℤ`, arbitrary `h : Fin 4 → ℤ`, and `m u : ℤ`,
`‖S^*(q; a, h, m, u)‖ ≤ C * q^(11/4 + ε) * gcd(q, |m|)^(1/4) * ∏_j gcd(q, |a_j|)^(1/2)`. -/
theorem exists_norm_diagQuadKloostermanInvSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m u : ℤ), ‖diagQuadKloostermanInvSum q a h m u‖ ≤ C * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) *
        ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
        (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ (1 / ε))
  refine ⟨(64 : ℝ) * (4 : ℝ) ^ N, by positivity, fun q hq a h ha m u ↦ ?_⟩
  have hprod_le : (∏ p ∈ q.primeFactors, (if p = 2 then (64 : ℝ) else 4)) ≤
      (64 : ℝ) * (4 : ℝ) ^ N * (q : ℝ) ^ ε := by
    have hsplit : (∏ p ∈ q.primeFactors, (if p = 2 then (64 : ℝ) else 4)) ≤
        (64 : ℝ) * ∏ p ∈ q.primeFactors, (4 : ℝ) := by
      by_cases h2 : 2 ∈ q.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
          Finset.prod_congr rfl fun p hp ↦
            ite_eq_right_iff.mpr fun hpeq ↦ absurd hpeq (Finset.mem_erase.mp hp).1]
        exact mul_le_mul_of_nonneg_left (by
          rw [← Finset.mul_prod_erase _ _ h2]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by norm_num) (by norm_num))
          (by norm_num)
      · rw [Finset.prod_congr rfl fun p hp ↦ by
            rw [ite_eq_right_iff]; intro hp2; exact absurd (hp2 ▸ hp) h2]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by norm_num) (by norm_num)
    set S₁ := q.primeFactors.filter (fun p ↦ p < N)
    set S₂ := q.primeFactors.filter (fun p ↦ ¬ p < N)
    have hS₁_le : (∏ p ∈ S₁, (4 : ℝ)) ≤ (4 : ℝ) ^ N := by
      rw [Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num)
        ((Finset.card_le_card (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
          (by rw [Finset.card_range]))
    have hS₂_le : (∏ p ∈ S₂, (4 : ℝ)) ≤ (q : ℝ) ^ ε := by
      calc (∏ p ∈ S₂, (4 : ℝ)) ≤ ∏ p ∈ S₂, (p : ℝ) ^ ε :=
            finset_prod_le_prod (fun _ _ ↦ by norm_num) fun p hp ↦ by
              have h1 : (4 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
                le_trans hN.le (by exact_mod_cast Nat.le_of_not_lt (Finset.mem_filter.mp hp).2)
              have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
              rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), one_div_mul_cancel hε.ne',
                Real.rpow_one] at h2
        _ = (∏ p ∈ S₂, (p : ℝ)) ^ ε :=
            (finset_prod_rpow S₂ (fun p ↦ (p : ℝ)) (fun _ _ ↦ by positivity) ε).symm
        _ ≤ (q : ℝ) ^ ε := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) (by
            rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega)
              (Finset.prod_primes_dvd q (fun p hp ↦ (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hp).1).prime)
                (fun p hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))) hε.le
    calc (∏ p ∈ q.primeFactors, (if p = 2 then (64 : ℝ) else 4))
        ≤ 64 * ((∏ p ∈ S₁, (4 : ℝ)) * (∏ p ∈ S₂, (4 : ℝ))) := by
            rw [Finset.prod_filter_mul_prod_filter_not]; exact hsplit
      _ ≤ 64 * ((4 : ℝ) ^ N * (q : ℝ) ^ ε) := by gcongr
      _ = 64 * (4 : ℝ) ^ N * (q : ℝ) ^ ε := by ring
  calc ‖diagQuadKloostermanInvSum q a h m u‖
      ≤ (∏ p ∈ q.primeFactors, (if p = 2 then (64 : ℝ) else 4)) * (q : ℝ) ^ ((11 : ℝ) / 4) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) :=
        norm_diagQuadKloostermanInvSum_primeFactors_le q hq a h ha m u
    _ ≤ ((64 : ℝ) * (4 : ℝ) ^ N * (q : ℝ) ^ ε) * (q : ℝ) ^ ((11 : ℝ) / 4) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
          (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = _ := by rw [Real.rpow_add (by exact_mod_cast hq : (0 : ℝ) < q)]; ring

/-- **Coefficient-absolute-value global bound for `diagQuadKloostermanInvSum`**: replacing each
`gcd(q, |a_j|)^(1/2)` by `|a_j|^(1/2)` in `exists_norm_diagQuadKloostermanInvSum_le`. -/
theorem exists_norm_diagQuadKloostermanInvSum_le_abs {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m u : ℤ), ‖diagQuadKloostermanInvSum q a h m u‖ ≤ C * (q : ℝ) ^ ((11 : ℝ) / 4 + ε) *
        ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
        (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_diagQuadKloostermanInvSum_le hε
  refine ⟨C, hC, fun q hq a h ha m u ↦ (hbound q hq a h ha m u).trans ?_⟩
  have hprod : (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) ≤
      ∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2) :=
    finset_prod_le_prod (fun _ _ ↦ by positivity) fun j _ ↦ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (ha j)) (Nat.gcd_dvd_right _ _))
      (by norm_num)
  gcongr

-- Concrete non-vacuity check on `norm_diagQuadKloostermanInvSum_prime_pow_le` at `p = 3, r = 1`.
example : ‖diagQuadKloostermanInvSum (3 ^ 1) (fun _ ↦ 1) 0 1 1‖ ≤
    (if 3 = 2 then (64 : ℝ) else 4) * ((3 ^ 1 : ℕ) : ℝ) ^ ((11 : ℝ) / 4) *
      ((Nat.gcd (3 ^ 1) (1 : ℤ).natAbs : ℝ) ^ ((1 : ℝ) / 4)) *
      (∏ _j : Fin 4, (Nat.gcd (3 ^ 1) (1 : ℤ).natAbs : ℝ) ^ ((1 : ℝ) / 2)) :=
  norm_diagQuadKloostermanInvSum_prime_pow_le Nat.prime_three le_rfl (fun _ ↦ 1) 0
    (fun _ ↦ one_ne_zero) 1 1

end PaperLib.NumberTheory.Analytic.CircleMethod
