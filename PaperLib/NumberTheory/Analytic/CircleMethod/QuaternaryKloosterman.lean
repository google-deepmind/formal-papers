/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.GaussSum

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import PaperLib.NumberTheory.Analytic.RomanoffSumset.TwistedKloosterman
import PaperLib.NumberTheory.Kloosterman.WeilBound.TwistedBound

/-!
# Diagonal Quaternary Kloosterman Sums and Global Weil--Estermann Bounds
Arithmetic and analytic infrastructure (under standard Lean axioms) for diagonal quaternary
Kloosterman-type sums `S(q; a, h, m, u)` associated with a nonzero diagonal quadratic form
`a_0 x_0^2 + a_1 x_1^2 + a_2 x_2^2 + a_3 x_3^2`: CRT multiplicativity, prime-power Gauss-sum
completing the square, sharp prime-power bounds via Weil's bound and stationary phase, and the
global estimate `O_ε(q^(5/2 + ε) gcd(q, |m|)^(1/2) ∏_j gcd(q, |a_j|)^(1/2))`.

## Main definitions

- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanSum`: diagonal quaternary sum.

## Main results

- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanSum_mul_of_coprime`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadKloostermanSum_zero_h_zero_u_mul_of_coprime`:
  CRT multiplicativity of `diagQuadKloostermanSum`.
- `PaperLib.NumberTheory.Analytic.CircleMethod.norm_diagQuadKloostermanSum_prime_pow_le`: uniform
  sharp prime-power bound (`C_2 = 1024`, `C_p = 4` for odd primes `p`).
- `PaperLib.NumberTheory.Analytic.CircleMethod.exists_norm_diagQuadKloostermanSum_le`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.exists_norm_diagQuadKloostermanSum_le_abs`:
  global Weil--Estermann bounds for arbitrary nonzero diagonal coefficients.

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Mathematica 49 (1926), 407–464.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004.
- T. Estermann, *On Kloosterman's sum*, Mathematika 8 (1961), 83–86.
- A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207.
* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (CC BY 4.0). -/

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

/-! ### 2. Diagonal Quaternary Kloosterman Sums and CRT Multiplicativity -/

/-- Complete diagonal quaternary Kloosterman-type sum over `(ZMod q)ˣ`:
`S(q; a, h, m, u) = ∑_{(c, q) = 1} (∏_{j=0}^3 G(q, c a_j, h_j)) e((-c m + u) / q)`. -/
noncomputable def diagQuadKloostermanSum (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) : ℂ :=
  ∑ c ∈ (Finset.range q).filter fun c ↦ Nat.Coprime c q,
    (∏ j : Fin 4, quadGaussSum q (c * a j) (h j)) * addCharZMod q (-c * m + u)

/-- Definitional equality for `diagQuadKloostermanSum`. -/
theorem diagQuadKloostermanSum_def (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanSum q a h m u =
      ∑ c ∈ (Finset.range q).filter fun c ↦ Nat.Coprime c q,
        (∏ j : Fin 4, quadGaussSum q (c * a j) (h j)) * addCharZMod q (-c * m + u) := by
  rfl

/-- At modulus `1`, `diagQuadKloostermanSum` evaluates to `1`. -/
@[simp] theorem diagQuadKloostermanSum_one (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanSum 1 a h m u = 1 := by
  rw [diagQuadKloostermanSum, show (Finset.range 1).filter (fun c ↦ Nat.Coprime c 1) = {0} by simp,
    Finset.sum_singleton]; simp only [quadGaussSum_one, Finset.prod_const_one, one_mul]
  exact (addCharZMod_eq_one_iff (le_refl 1) _).mpr (one_dvd _)

/-- Factoring out the shift parameter `u` from `diagQuadKloostermanSum`. -/
theorem diagQuadKloostermanSum_eq_addCharZMod_mul_zero (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanSum q a h m u = addCharZMod q u * diagQuadKloostermanSum q a h m 0 := by
  rw [diagQuadKloostermanSum, diagQuadKloostermanSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [show -(c : ℤ) * m + u = u + (-(c : ℤ) * m + 0) by ring, addCharZMod_add]; ring

/-- The norm of `diagQuadKloostermanSum` is independent of the shift parameter `u`. -/
theorem norm_diagQuadKloostermanSum_eq_zero_u (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) :
    ‖diagQuadKloostermanSum q a h m u‖ = ‖diagQuadKloostermanSum q a h m 0‖ := by
  rw [diagQuadKloostermanSum_eq_addCharZMod_mul_zero, norm_mul, norm_addCharZMod, one_mul]

private noncomputable def diagQuadTerm (q : ℕ) (a h : Fin 4 → ℤ) (m u : ℤ) (c : (ZMod q)ˣ) : ℂ :=
  (∏ j : Fin 4, quadGaussSum q ((ZMod.val (c : ZMod q) : ℤ) * a j) (h j)) *
    eMod q (-(c : ZMod q) * (m : ZMod q) + (u : ZMod q))

private theorem diagQuadKloostermanSum_eq_sum_units {q : ℕ} [NeZero q] (a h : Fin 4 → ℤ)
    (m u : ℤ) : diagQuadKloostermanSum q a h m u = ∑ c : (ZMod q)ˣ, diagQuadTerm q a h m u c := by
  rw [diagQuadKloostermanSum]
  let g : ZMod q → ℂ := fun x ↦ (∏ j : Fin 4, quadGaussSum q ((ZMod.val x : ℤ) * a j) (h j)) *
    eMod q (-x * (m : ZMod q) + (u : ZMod q))
  trans (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q), g (c : ZMod q))
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hc; dsimp only [g]; congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [ZMod.val_natCast_of_lt hc.1]
    · rw [← eMod_intCast]; congr 1; simp
  · rw [sum_coprime_zmod g]; rfl

/-- General Chinese Remainder Theorem multiplicativity for `diagQuadKloostermanSum`. -/
theorem diagQuadKloostermanSum_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (a h : Fin 4 → ℤ) (m u : ℤ) :
    diagQuadKloostermanSum (q₁ * q₂) a h m u =
      diagQuadKloostermanSum q₁ a
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₂ : ZMod q₁)⁻¹) : ℕ) : ℤ)) *
      diagQuadKloostermanSum q₂ a
        (fun j ↦ h j * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ))
        m (u * ((ZMod.val ((q₁ : ZMod q₂)⁻¹) : ℕ) : ℤ)) := by
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  set c₁N : ℕ := ZMod.val ((q₂ : ZMod q₁)⁻¹); set c₂N : ℕ := ZMod.val ((q₁ : ZMod q₂)⁻¹)
  have hinv_cop : ∀ {d b : ℕ} [NeZero d], Nat.Coprime b d →
      Nat.Coprime (ZMod.val ((b : ZMod d)⁻¹)) d := fun {d b} _ hc ↦
    (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [ZMod.natCast_zmod_val]; exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod d), by
        rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]⟩)
  rw [diagQuadKloostermanSum_eq_sum_units, diagQuadKloostermanSum_eq_sum_units,
    diagQuadKloostermanSum_eq_sum_units]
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
        (u : ZMod d)) =
      -(x : ZMod d) * (m : ZMod d) + ((u * (ZMod.val ((b : ZMod d)⁻¹) : ℤ) : ℤ) : ZMod d) :=
    fun {d b} _ hc x ↦ by
      have h1 : (b : ZMod d)⁻¹ * (b : ZMod d) = 1 := by
        rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
      simp only [Units.val_mul, ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]; linear_combination -(x : ZMod d) * (m : ZMod d) * h1
  have hterm : ∀ x₁ x₂, diagQuadTerm (q₁ * q₂) a h m u (eShift (x₁, x₂)) =
      diagQuadTerm q₁ a (fun j ↦ h j * (c₁N : ℤ)) m (u * (c₁N : ℤ)) x₁ *
      diagQuadTerm q₂ a (fun j ↦ h j * (c₂N : ℤ)) m (u * (c₂N : ℤ)) x₂ := fun x₁ x₂ ↦ by
    set C : (ZMod (q₁ * q₂))ˣ := eShift (x₁, x₂)
    have heC : eUnits C = (uq2 * x₁, uq1 * x₂) := eUnits.apply_symm_apply _
    have hC1 : ZMod.cast (C : ZMod (q₁ * q₂)) = ((uq2 * x₁ : (ZMod q₁)ˣ) : ZMod q₁) := by
      rw [← chineseRemainder_fst hcop]; exact congrArg (fun p ↦ (p.fst : ZMod q₁)) heC
    have hC2 : ZMod.cast (C : ZMod (q₁ * q₂)) = ((uq1 * x₂ : (ZMod q₂)ˣ) : ZMod q₂) := by
      rw [← chineseRemainder_snd hcop]; exact congrArg (fun p ↦ (p.snd : ZMod q₂)) heC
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
        eMod (q₁ * q₂) (-(C : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)) + (u : ZMod (q₁ * q₂))) =
        eMod q₁ (-(x₁ : ZMod q₁) * (m : ZMod q₁) + ((u * (c₁N : ℤ) : ℤ) : ZMod q₁)) *
        eMod q₂ (-(x₂ : ZMod q₂) * (m : ZMod q₂) + ((u * (c₂N : ℤ) : ℤ) : ZMod q₂)) := by
      rw [eMod_mul_of_coprime hcop]; congr 1 <;> congr 1
      · rw [show ZMod.cast (-(C : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)) + (u : ZMod (q₁ * q₂))) =
            -((uq2 * x₁ : (ZMod q₁)ˣ) : ZMod q₁) * (m : ZMod q₁) + (u : ZMod q₁) by
          change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) _ = _
          simp only [map_add, map_mul, map_neg, map_intCast, ZMod.castHom_apply, hC1]]
        exact hhalf_e hcop.symm x₁
      · rw [show ZMod.cast (-(C : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)) + (u : ZMod (q₁ * q₂))) =
            -((uq1 * x₂ : (ZMod q₂)ˣ) : ZMod q₂) * (m : ZMod q₂) + (u : ZMod q₂) by
          change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) _ = _
          simp only [map_add, map_mul, map_neg, map_intCast, ZMod.castHom_apply, hC2]]
        exact hhalf_e hcop x₂
    dsimp only [diagQuadTerm]; simp_rw [hgauss, Finset.prod_mul_distrib, hexp]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact multiplicativity of `diagQuadKloostermanSum` at `h = 0` and `u = 0`. -/
theorem diagQuadKloostermanSum_zero_h_zero_u_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) (a : Fin 4 → ℤ) (m : ℤ) :
    diagQuadKloostermanSum (q₁ * q₂) a 0 m 0 =
      diagQuadKloostermanSum q₁ a 0 m 0 * diagQuadKloostermanSum q₂ a 0 m 0 := by
  simpa [show (fun _ : Fin 4 ↦ (0 : ℤ)) = (0 : Fin 4 → ℤ) from rfl] using
    diagQuadKloostermanSum_mul_of_coprime hq₁ hq₂ hcop a 0 m 0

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
    by_cases hdiv : (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B
    · rcases hdiv with ⟨⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩; obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := ih A₁ B₁
      exact ⟨t + 1, A', B', by omega, by rw [pow_succ', Nat.cast_mul, mul_assoc, ← hA'],
        by rw [pow_succ', Nat.cast_mul, mul_assoc, ← hB'], fun hlt ↦ hmax (by omega)⟩
    · exact ⟨0, A, B, Nat.zero_le _, by simp, by simp, fun _ ↦ hdiv⟩

private theorem gcd_mul_of_coprime {q₁ q₂ n : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    Nat.gcd (q₁ * q₂) n = Nat.gcd q₁ n * Nat.gcd q₂ n := by
  rw [Nat.gcd_comm, hcop.gcd_mul n, Nat.gcd_comm, Nat.gcd_comm q₂]

private theorem gcd_prime_pow_int_natAbs {p r t : ℕ} (hp : p.Prime) (ht : t < r) {b b' : ℤ}
    (hb : b = ((p ^ t : ℕ) : ℤ) * b') (hnd : ¬ (p : ℤ) ∣ b') :
    Nat.gcd (p ^ r) b.natAbs = p ^ t := by
  have hpr : p ^ r = p ^ (r - t) * p ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hba : b.natAbs = b'.natAbs * p ^ t := by
    rw [hb, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  have hcop : Nat.Coprime (p ^ (r - t)) b'.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ hnd (Int.natCast_dvd.mpr h)).pow_left _
  rw [hpr, hba, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

private theorem rpow_half_mul_pow {p r r' t : ℕ} (hp : 0 < p) (hr : r = r' + t) :
    ((p ^ t : ℕ) : ℝ) * ((p ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
      ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [hr, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) t,
    ← Real.rpow_natCast (p : ℝ) r', ← Real.rpow_natCast (p : ℝ) (r' + t),
    ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le,
    ← Real.rpow_add hp0, ← Real.rpow_add hp0]; congr 1; push_cast; ring

private theorem isUnit_int_of_not_dvd_prime_pow {p r' : ℕ} (hp : p.Prime) {b' : ℤ}
    (hb' : ¬ (p : ℤ) ∣ b') : IsUnit (b' : ZMod (p ^ r')) := by
  have h1 : IsUnit (b'.natAbs : ZMod (p ^ r')) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.coprime_iff_not_dvd.mpr fun h ↦ hb' (Int.natCast_dvd.mpr h)).symm.pow_right r')
  rcases Int.natAbs_eq b' with heq | heq
  · rwa [heq, Int.cast_natCast]
  · rw [heq, Int.cast_neg, Int.cast_natCast]; exact h1.neg

private theorem quadGaussSum_prime_pow_mul_pow {p : ℕ} (hp : 1 ≤ p) (r' t : ℕ) (b' h : ℤ) :
    quadGaussSum (p ^ (r' + t)) (b' * ((p ^ t : ℕ) : ℤ)) h = if ((p ^ t : ℕ) : ℤ) ∣ h then
      ((p ^ t : ℕ) : ℂ) * quadGaussSum (p ^ r') b' (h / ((p ^ t : ℕ) : ℤ)) else 0 := by
  have hpr_pos : 0 < p ^ r' := pow_pos (by omega) r'
  have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
  rw [quadGaussSum_def, pow_add, sum_range_mul hpr_pos]
  have hinner : ∀ x₀ ∈ Finset.range (p ^ r'), ∑ y ∈ Finset.range (p ^ t),
      addCharZMod (p ^ r' * p ^ t) (b' * ((p ^ t : ℕ) : ℤ) * ((x₀ + p ^ r' * y : ℕ) : ℤ) ^ 2 +
        h * ((x₀ + p ^ r' * y : ℕ) : ℤ)) =
      addCharZMod (p ^ r' * p ^ t) (b' * ((p ^ t : ℕ) : ℤ) * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) *
        (if ((p ^ t : ℕ) : ℤ) ∣ h then ((p ^ t : ℕ) : ℂ) else 0) := fun x₀ _ ↦ by
    have hterm : ∀ y : ℕ, addCharZMod (p ^ r' * p ^ t)
        (b' * ((p ^ t : ℕ) : ℤ) * ((x₀ + p ^ r' * y : ℕ) : ℤ) ^ 2 +
          h * ((x₀ + p ^ r' * y : ℕ) : ℤ)) =
        addCharZMod (p ^ r' * p ^ t) (b' * ((p ^ t : ℕ) : ℤ) * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) *
          addCharZMod (p ^ t) (h * (y : ℤ)) := fun y ↦ by
      rw [show b' * ((p ^ t : ℕ) : ℤ) * ((x₀ + p ^ r' * y : ℕ) : ℤ) ^ 2 +
            h * ((x₀ + p ^ r' * y : ℕ) : ℤ) =
          (b' * ((p ^ t : ℕ) : ℤ) * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) +
          ((p ^ r' : ℕ) : ℤ) * (h * (y : ℤ)) + ((p ^ r' * p ^ t : ℕ) : ℤ) *
            (b' * (2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r' : ℕ) : ℤ) * (y : ℤ) ^ 2)) by push_cast; ring,
        addCharZMod_add, addCharZMod_mul_self, mul_one, addCharZMod_add,
        addCharZMod_mul_left (ne_of_gt hpr_pos) (p ^ t)]
    simp_rw [hterm, ← Finset.mul_sum, sum_addCharZMod_range hpt_pos]
  rw [Finset.sum_congr rfl hinner]; split_ifs with hd
  · rw [← Finset.sum_mul, mul_comm, quadGaussSum_def]; congr 1
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    conv_lhs => rw [(Int.mul_ediv_cancel' hd).symm]
    rw [show b' * ((p ^ t : ℕ) : ℤ) * (x₀ : ℤ) ^ 2 +
          ((p ^ t : ℕ) : ℤ) * (h / ((p ^ t : ℕ) : ℤ)) * (x₀ : ℤ) =
        ((p ^ t : ℕ) : ℤ) * (b' * (x₀ : ℤ) ^ 2 + (h / ((p ^ t : ℕ) : ℤ)) * (x₀ : ℤ)) by
          push_cast; ring, mul_comm (p ^ r') (p ^ t), addCharZMod_mul_left (by omega) (p ^ r')]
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
  intro π c'
  have hred := quadGaussSum_prime_pow_mul_pow hp.one_le r' t
    ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * b') h
  rw [← hr] at hred
  rw [show (ZMod.val (c : ZMod (p ^ r)) : ℤ) * b =
      (ZMod.val (c : ZMod (p ^ r)) : ℤ) * b' * ((p ^ t : ℕ) : ℤ) by rw [hb]; ring, hred]
  split_ifs with hht
  · congr 1
    have hc_mod : ((p ^ r' : ℕ) : ℤ) ∣
        (ZMod.val (c : ZMod (p ^ r)) : ℤ) - (ZMod.val (c' : ZMod (p ^ r')) : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; rw [ZMod.natCast_zmod_val]
      change π (c : ZMod (p ^ r)) = ((ZMod.val (c : ZMod (p ^ r)) : ℕ) : ZMod (p ^ r'))
      conv_lhs => rw [← ZMod.natCast_zmod_val (c : ZMod (p ^ r))]
      rw [map_natCast]
    exact quadGaussSum_congr_mod (by
      rw [show (ZMod.val (c : ZMod (p ^ r)) : ℤ) * b' -
          (ZMod.val (c' : ZMod (p ^ r')) : ℤ) * b' =
          b' * ((ZMod.val (c : ZMod (p ^ r)) : ℤ) - (ZMod.val (c' : ZMod (p ^ r')) : ℤ)) by ring]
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

/-! ### 4. Sharp Prime-Power Bounds for Twisted Kloosterman Sums -/

private theorem twistedKloosterman_eq_eMod_local {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ → ℂ) (A B : ℤ) :
    twistedKloosterman q χ A B = ∑ c : (ZMod q)ˣ, χ c *
      eMod q ((A : ZMod q) * (c : ZMod q) + (B : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  rw [twistedKloosterman_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1; rw [← eMod_intCast]; congr 1; push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem norm_twistedKloosterman_odd_prime_le_two_sqrt {p : ℕ} [Fact p.Prime] (E : ℕ)
    {A B : ℤ} (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ‖twistedKloosterman p (fun c : (ZMod p)ˣ ↦ (quadraticChar (ZMod p) (c : ZMod p) : ℂ) ^ E) A B‖ ≤
      2 * Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out; let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hψ_eq : ∀ x : ZMod p, ψ x = eMod p x := fun x ↦ by
    dsimp only [ψ]
    rw [← ZMod.stdExpChar_eq_stdAddChar, ZMod.stdExpChar_def, _root_.CircleMethod.stdExp_def,
      eMod, addCharZMod_def]; congr 1; push_cast; ring
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ by
    have hval : ψ (1 : ZMod p) = 1 := by rw [h1]; rfl
    rw [hψ_eq, show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp, eMod_intCast] at hval
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide)
      (Int.ofNat_dvd.mp ((addCharZMod_eq_one_iff hp.one_le 1).mp hval))
    have hgt : 1 < p := hp.one_lt; omega
  let χmc : MulChar (ZMod p) ℂ :=
    if E % 2 = 0 then 1 else (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_eq : ∀ c : (ZMod p)ˣ,
      (quadraticChar (ZMod p) (c : ZMod p) : ℂ) ^ E = χmc (c : ZMod p) := fun c ↦ by
    dsimp only [χmc]; rcases Nat.mod_two_eq_zero_or_one E with hE | hE
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hE hc, MulChar.one_apply c.isUnit]
      rcases quadraticChar_dichotomy (Units.ne_zero c) with hq | hq
      · rw [hq, Int.cast_one, one_pow]
      · rw [hq, Int.cast_neg, Int.cast_one, show E = 2 * (E / 2) by omega, pow_mul]; norm_num
    · rw [ite_eq_right_iff.mpr fun hc ↦ by omega]
      change (quadraticChar (ZMod p) (c : ZMod p) : ℂ) ^ E =
        (quadraticChar (ZMod p) (c : ZMod p) : ℂ)
      rcases quadraticChar_dichotomy (Units.ne_zero c) with hq | hq
      · rw [hq, Int.cast_one, one_pow]
      · rw [hq, Int.cast_neg, Int.cast_one, show E = 2 * (E / 2) + 1 by omega, pow_succ, pow_mul]
        norm_num
  have hsum_eq : twistedKloosterman p
      (fun c : (ZMod p)ˣ ↦ (quadraticChar (ZMod p) (c : ZMod p) : ℂ) ^ E) A B =
      _root_.AddChar.mulCharKloostermanSum ψ χmc (A : ZMod p) (B : ZMod p) := by
    rw [twistedKloosterman_eq_eMod_local, _root_.AddChar.mulCharKloostermanSum_def]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hχ_eq c, hψ_eq]
  have hab : (A : ZMod p) ≠ 0 ∨ (B : ZMod p) ≠ 0 := by
    by_contra h; push Not at h
    exact hAB ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h.left,
      (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h.right⟩
  rw [hsum_eq]
  simpa [ZMod.card] using
    _root_.AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card hψ_ne χmc hab

private theorem card_quad_congr_prime_pow_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {A B : ℤ}
    (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ((Finset.range (p ^ k)).filter
      (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)).card ≤ 4 := by
  set S₀ := (Finset.range (p ^ k)).filter
    (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hA : (p : ℤ) ∣ A
  · have hempty : S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (fun h ↦ hAB ⟨hA, h⟩) ((dvd_sub_right (dvd_mul_of_dvd_left hA _)).mp
        ((Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))).trans
          (Finset.mem_filter.mp hx).2.2))
    simp [hempty]
  by_cases hne : S₀.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  rcases hne with ⟨x₁, hx₁⟩; rcases Finset.mem_filter.mp hx₁ with ⟨hx₁r, hx₁c, hx₁d⟩
  have hcopA : Nat.Coprime (p ^ k) A.natAbs :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hA (Int.natCast_dvd.mpr hd)).pow_left k
  have hprod : ∀ x ∈ S₀, ((p ^ k : ℕ) : ℤ) ∣ ((x : ℤ) - x₁) * ((x : ℤ) + x₁) := fun x hx ↦ by
    have h1 : ((p ^ k : ℕ) : ℤ) ∣ A * (((x : ℤ) - x₁) * ((x : ℤ) + x₁)) := by
      rw [show A * (((x : ℤ) - x₁) * ((x : ℤ) + x₁)) =
          (A * (x : ℤ) ^ 2 - B) - (A * (x₁ : ℤ) ^ 2 - B) by ring]
      exact dvd_sub (Finset.mem_filter.mp hx).2.2 hx₁d
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hcopA.dvd_of_dvd_mul_left h1
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk1 : k = 1
    · subst hk1; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
    set r₁ := x₁ % 2 ^ (k - 1); set r₂ := ZMod.val (-(x₁ : ZMod (2 ^ (k - 1))))
    have hsub : S₀ ⊆ {r₁, r₁ + 2 ^ (k - 1), r₂, r₂ + 2 ^ (k - 1)} := fun x hx ↦ by
      have hxlt : x < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have h4not : ¬ ((4 : ℤ) ∣ (x : ℤ) - x₁ ∧ (4 : ℤ) ∣ (x : ℤ) + x₁) := fun ⟨h1, h2⟩ ↦ by
        rcases dvd_sub h2 h1 with ⟨c, hc⟩
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hx₁c.symm)
          (Int.ofNat_dvd.mp (show (2 : ℤ) ∣ (x₁ : ℤ) from ⟨c, by linarith⟩))
      have haux : ∀ u v : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ u * v → ¬ (4 : ℤ) ∣ u →
          ((2 ^ (k - 1) : ℕ) : ℤ) ∣ v := fun u v huv hu4 ↦ by
        by_cases hu2 : (2 : ℤ) ∣ u
        · rcases hu2 with ⟨u', rfl⟩
          have hu'o : Odd u'.natAbs := Nat.odd_iff.mpr (by
            by_contra h; rcases Int.natCast_dvd.mpr (show 2 ∣ u'.natAbs by omega) with ⟨t, ht⟩
            exact hu4 ⟨t, by rw [ht]; push_cast; ring⟩)
          have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
            exact_mod_cast (show 2 ^ k = 2 * 2 ^ (k - 1) by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)])
          rw [h2k, mul_assoc, mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0),
            ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at huv
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
          exact ((Nat.coprime_two_left.mpr hu'o).pow_left _).dvd_of_dvd_mul_left huv
        · have huo : Odd u.natAbs := Nat.odd_iff.mpr (by
            have : ¬ 2 ∣ u.natAbs := fun h ↦ hu2 (Int.natCast_dvd.mpr h); omega)
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at huv
          exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow 2 (by omega)).trans
            (((Nat.coprime_two_left.mpr huo).pow_left k).dvd_of_dvd_mul_left huv))
      have hor : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x : ℤ) - x₁ ∨
          ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x : ℤ) + x₁ := by
        by_cases h4 : (4 : ℤ) ∣ (x : ℤ) - x₁
        · exact Or.inl (haux _ _ (by rw [mul_comm]; exact hprod x hx) fun h ↦ h4not ⟨h4, h⟩)
        · exact Or.inr (haux _ _ (hprod x hx) h4)
      have hq : x / 2 ^ (k - 1) = 0 ∨ x / 2 ^ (k - 1) = 1 := by
        have hlt2 : x / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr
          (by rw [show 2 * 2 ^ (k - 1) = 2 ^ k by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; exact hxlt)
        generalize x / 2 ^ (k - 1) = q at hlt2 ⊢; omega
      have hxm : x = x % 2 ^ (k - 1) + 2 ^ (k - 1) * (x / 2 ^ (k - 1)) := by
        rw [add_comm, Nat.div_add_mod]
      rcases hor with hm | hp'
      · have hmod : x % 2 ^ (k - 1) = r₁ := by
          simpa [r₁, ZMod.val_natCast] using congrArg ZMod.val
            (show (x : ZMod (2 ^ (k - 1))) = (x₁ : ZMod (2 ^ (k - 1))) by
              simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (x₁ : ℤ) (x : ℤ) _).mpr hm).symm)
        rcases hq with h0 | h1 <;> [rw [hxm, hmod, h0]; rw [hxm, hmod, h1]] <;> simp
      · have hmod : x % 2 ^ (k - 1) = r₂ := by
          simpa [r₂, ZMod.val_natCast] using congrArg ZMod.val
            (show (x : ZMod (2 ^ (k - 1))) = -(x₁ : ZMod (2 ^ (k - 1))) by
              simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (-(x₁ : ℤ)) (x : ℤ) _).mpr
                (by simpa [sub_neg_eq_add] using hp')).symm)
        rcases hq with h0 | h1 <;> [rw [hxm, hmod, h0]; rw [hxm, hmod, h1]] <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp))))))
  · have hsub : S₀ ⊆ {x₁, ZMod.val (-(x₁ : ZMod (p ^ k)))} := fun x hx ↦ by
      have hxlt : x < p ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hpnot : ¬ ((p : ℤ) ∣ (x : ℤ) - x₁ ∧ (p : ℤ) ∣ (x : ℤ) + x₁) := fun ⟨h1, h2⟩ ↦ by
        have h2x : (p : ℤ) ∣ 2 * (x₁ : ℤ) := by
          have := dvd_sub h2 h1
          rwa [show (x : ℤ) + x₁ - ((x : ℤ) - x₁) = 2 * x₁ by ring] at this
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2x with h2' | hx1
        · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2')
          have hge : 2 ≤ p := hp.two_le; omega
        · exact (hp.coprime_iff_not_dvd.mp hx₁c.symm) (Int.ofNat_dvd.mp hx1)
      have hdv := hprod x hx
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at hdv
      have hcop_pow : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → Nat.Coprime (p ^ k) u.natAbs := fun u hu ↦
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ hu (Int.natCast_dvd.mpr hd)).pow_left k
      have hor : ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) - x₁ ∨ ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) + x₁ := by
        by_cases h1 : (p : ℤ) ∣ (x : ℤ) - x₁
        · exact Or.inl (Int.natCast_dvd.mpr
            ((hcop_pow _ fun h2 ↦ hpnot ⟨h1, h2⟩).dvd_of_dvd_mul_right hdv))
        · exact Or.inr (Int.natCast_dvd.mpr ((hcop_pow _ h1).dvd_of_dvd_mul_left hdv))
      rcases hor with hm | hp'
      · have := congrArg ZMod.val (show (x : ZMod (p ^ k)) = (x₁ : ZMod (p ^ k)) by
          simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (x₁ : ℤ) (x : ℤ) _).mpr hm).symm)
        rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₁r)] at this
        simp [this]
      · have := congrArg ZMod.val (show (x : ZMod (p ^ k)) = -(x₁ : ZMod (p ^ k)) by
          simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub (-(x₁ : ℤ)) (x : ℤ) _).mpr
            (by simpa [sub_neg_eq_add] using hp')).symm)
        rw [ZMod.val_natCast_of_lt hxlt] at this; simp [this]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

private theorem twistedKloosterman_eq_sum_range {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ → ℂ) (A B : ℤ) :
    twistedKloosterman q χ A B = ∑ n ∈ Finset.range q, if h : Nat.Coprime n q then
      χ (ZMod.unitOfCoprime n h) * eMod q ((A : ZMod q) * (n : ZMod q) +
        (B : ZMod q) * (((ZMod.unitOfCoprime n h)⁻¹ : (ZMod q)ˣ) : ZMod q)) else 0 := by
  rw [twistedKloosterman_eq_eMod_local]
  let g : ZMod q → ℂ := fun x ↦ if h : IsUnit x then
    χ h.unit * eMod q ((A : ZMod q) * x + (B : ZMod q) * ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) else 0
  trans (∑ a : (ZMod q)ˣ, g (a : ZMod q))
  · exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [g]; simp [a.isUnit]
  · rw [← sum_coprime_zmod g, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [g]; split_ifs with hc hu
    · rw [show hu.unit = ZMod.unitOfCoprime n hc from Units.ext (by simp)]
    · exact absurd ((ZMod.isUnit_iff_coprime n q).mpr hc) hu
    · rfl

private theorem dvd_quad_congr_iff_inv {p s k x : ℕ} [NeZero (p ^ s)] [NeZero (p ^ k)]
    (hks : k ≤ s) (hx : Nat.Coprime x (p ^ s)) (A B : ℤ) :
    let xInv : ZMod (p ^ s) := (((ZMod.unitOfCoprime x hx)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))
    ((p ^ k : ℕ) : ℤ) ∣ A - B * (ZMod.val xInv : ℤ) ^ 2 ↔
      ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B := by
  intro xInv; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hxinvk : (x : ZMod (p ^ k)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ k)) = 1 := by
    let πk : ZMod (p ^ s) →+* ZMod (p ^ k) := ZMod.castHom (Nat.pow_dvd_pow p hks) (ZMod (p ^ k))
    simpa only [map_mul, map_natCast, map_one] using congrArg πk
      (show (x : ZMod (p ^ s)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ s)) = 1 by
        rw [ZMod.natCast_zmod_val]; exact Units.mul_inv (ZMod.unitOfCoprime x hx))
  have hux : IsUnit (x : ZMod (p ^ k)) :=
    isUnit_iff_exists_inv.mpr ⟨((ZMod.val xInv : ℕ) : ZMod (p ^ k)), hxinvk⟩
  push_cast
  have hmul : (x : ZMod (p ^ k)) ^ 2 *
      ((A : ZMod (p ^ k)) - (B : ZMod (p ^ k)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ k)) ^ 2) =
      (A : ZMod (p ^ k)) * (x : ZMod (p ^ k)) ^ 2 - (B : ZMod (p ^ k)) := by
    linear_combination -(B : ZMod (p ^ k)) *
      ((x : ZMod (p ^ k)) * ((ZMod.val xInv : ℕ) : ZMod (p ^ k)) + 1) * hxinvk
  exact ⟨fun h ↦ by rw [← hmul, h, mul_zero],
    fun h ↦ (hux.pow 2).mul_left_eq_zero.mp (by rw [mul_comm, hmul]; exact h)⟩

private theorem norm_twistedKloosterman_prime_pow_sharp_le {p s k δ : ℕ} (hp : p.Prime)
    [NeZero (p ^ s)] (hδ : δ = 0 ∨ δ = 1) (hs : s = 2 * k + δ) (hk : 1 ≤ k)
    (χ : (ZMod (p ^ s))ˣ → ℂ) (hχ_norm : ∀ c, ‖χ c‖ ≤ 1)
    {A B : ℤ} (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B))
    (hχ_mod : ∀ a b : (ZMod (p ^ s))ˣ,
      (ZMod.cast (a : ZMod (p ^ s)) : ZMod (p ^ k)) =
        (ZMod.cast (b : ZMod (p ^ s)) : ZMod (p ^ k)) → χ a = χ b) :
    ‖twistedKloosterman (p ^ s) χ A B‖ ≤
      (if p = 2 then 8 else 4) * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hk_pos : 0 < p ^ k := pow_pos hp.pos k; have hpd_pos : 0 < p ^ δ := pow_pos hp.pos δ
  have : NeZero (p ^ k) := ⟨ne_of_gt hk_pos⟩
  have hcop_iff : ∀ n : ℕ, Nat.Coprime n (p ^ s) ↔ Nat.Coprime n p := fun n ↦
    Nat.coprime_pow_right_iff (by omega) n p
  let f : ℕ → ℂ := fun n ↦ if h : Nat.Coprime n (p ^ s) then χ (ZMod.unitOfCoprime n h) *
    eMod (p ^ s) ((A : ZMod (p ^ s)) * (n : ZMod (p ^ s)) +
      (B : ZMod (p ^ s)) * (((ZMod.unitOfCoprime n h)⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))) else 0
  have hsplit : ∑ n ∈ Finset.range (p ^ s), f n = ∑ x ∈ Finset.range (p ^ k),
      ∑ y₀ ∈ Finset.range (p ^ δ), ∑ y₁ ∈ Finset.range (p ^ k),
        f (x + p ^ k * (y₀ + p ^ δ * y₁)) := by
    rw [show p ^ s = p ^ k * (p ^ δ * p ^ k) by rw [← pow_add, ← pow_add]; congr 1; omega,
      sum_range_mul hk_pos]; exact Finset.sum_congr rfl fun x _ ↦ sum_range_mul hpd_pos _
  rw [twistedKloosterman_eq_sum_range, hsplit]
  set Gcap : ℝ := if δ = 0 then 1 else if p = 2 then 2 else Real.sqrt (p : ℝ)
  have hinner : ∀ x ∈ Finset.range (p ^ k), ‖∑ y₀ ∈ Finset.range (p ^ δ),
      ∑ y₁ ∈ Finset.range (p ^ k), f (x + p ^ k * (y₀ + p ^ δ * y₁))‖ ≤
        if (Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
        then ((p ^ k : ℕ) : ℝ) * Gcap else 0 := fun x _ ↦ by
    have hcop_xy : ∀ y : ℕ, Nat.Coprime (x + p ^ k * y) (p ^ s) ↔ Nat.Coprime x p := fun y ↦ by
      rw [hcop_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.coprime_comm,
        hp.coprime_iff_not_dvd]
      exact not_congr (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) y))
    by_cases hx : Nat.Coprime x p
    · set xU : (ZMod (p ^ s))ˣ := ZMod.unitOfCoprime x ((hcop_iff x).mpr hx)
      set xInv : ZMod (p ^ s) := ((xU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))
      set pk : ZMod (p ^ s) := (p : ZMod (p ^ s)) ^ k
      have hterm : ∀ y₀ y₁ : ℕ, f (x + p ^ k * (y₀ + p ^ δ * y₁)) =
          (χ xU * eMod (p ^ s) ((A : ZMod (p ^ s)) * (xU : ZMod (p ^ s)) +
            (B : ZMod (p ^ s)) * xInv)) *
          addCharZMod (p ^ s) (((p ^ k : ℕ) : ℤ) * (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₀ : ℤ) +
            ((p ^ (2 * k) : ℕ) : ℤ) * (B * (ZMod.val xInv : ℤ) ^ 3 * (y₀ : ℤ) ^ 2)) *
          addCharZMod (p ^ k) ((A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₁ : ℤ)) := fun y₀ y₁ ↦ by
        set y := y₀ + p ^ δ * y₁
        have hxy : Nat.Coprime (x + p ^ k * y) (p ^ s) := (hcop_xy y).mpr hx
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hxy)]
        set aU : (ZMod (p ^ s))ˣ := ZMod.unitOfCoprime (x + p ^ k * y) hxy
        have hχ_eq : χ aU = χ xU := hχ_mod aU xU (by
          simp only [aU, xU, ZMod.coe_unitOfCoprime,
            ZMod.cast_natCast (Nat.pow_dvd_pow p (by omega : k ≤ s))]
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero])
        have hinv_eq : ((aU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) =
            xInv - xInv ^ 2 * pk * (y : ZMod (p ^ s)) +
              xInv ^ 3 * pk ^ 2 * (y : ZMod (p ^ s)) ^ 2 := by
          have hpk3 : pk ^ 3 = 0 := by
            simp only [pk, ← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by omega)
          have hmul1 : (aU : ZMod (p ^ s)) * (xInv - xInv ^ 2 * pk * (y : ZMod (p ^ s)) +
              xInv ^ 3 * pk ^ 2 * (y : ZMod (p ^ s)) ^ 2) = 1 := by
            have hx1 : (xU : ZMod (p ^ s)) * xInv = 1 := Units.mul_inv xU
            rw [show (aU : ZMod (p ^ s)) = (xU : ZMod (p ^ s)) + pk * (y : ZMod (p ^ s)) by
              simp only [aU, xU, pk, ZMod.coe_unitOfCoprime]; push_cast; rfl]
            linear_combination (1 - xInv * pk * (y : ZMod (p ^ s)) +
              xInv ^ 2 * pk ^ 2 * (y : ZMod (p ^ s)) ^ 2) * hx1 +
              xInv ^ 3 * (y : ZMod (p ^ s)) ^ 3 * hpk3
          simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using
            (congrArg (((aU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * ·) hmul1).symm
        have hp2kp : pk ^ 2 * (p : ZMod (p ^ s)) ^ δ = 0 := by
          dsimp only [pk]; rw [← pow_mul, mul_comm k 2, ← pow_add, ← hs, ← Nat.cast_pow,
            ZMod.natCast_self]
        have hy2 : pk ^ 2 * (y : ZMod (p ^ s)) ^ 2 = pk ^ 2 * (y₀ : ZMod (p ^ s)) ^ 2 := by
          simp only [y]; push_cast
          linear_combination (2 * (y₀ : ZMod (p ^ s)) * y₁ +
            (p : ZMod (p ^ s)) ^ δ * y₁ ^ 2) * hp2kp
        have he1 : eMod (p ^ s) ((A : ZMod (p ^ s)) * ((x + p ^ k * y : ℕ) : ZMod (p ^ s)) +
            (B : ZMod (p ^ s)) * (xInv - xInv ^ 2 * pk * (y : ZMod (p ^ s)) +
              xInv ^ 3 * pk ^ 2 * (y : ZMod (p ^ s)) ^ 2)) =
            eMod (p ^ s) ((A : ZMod (p ^ s)) * (xU : ZMod (p ^ s)) + (B : ZMod (p ^ s)) * xInv) *
            eMod (p ^ s) (((((p ^ k : ℕ) : ℤ) * (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₀ : ℤ) +
              ((p ^ (2 * k) : ℕ) : ℤ) * (B * (ZMod.val xInv : ℤ) ^ 3 * (y₀ : ℤ) ^ 2) : ℤ) :
              ZMod (p ^ s))) *
            eMod (p ^ s) (((((p ^ (k + δ) : ℕ) : ℤ) *
              ((A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₁ : ℤ)) : ℤ) : ZMod (p ^ s))) := by
          rw [← eMod_add, ← eMod_add]; congr 1
          simp only [xU, ZMod.coe_unitOfCoprime]; push_cast
          rw [ZMod.natCast_zmod_val, pow_add, show (p : ZMod (p ^ s)) ^ (2 * k) = pk ^ 2 by
            simp only [pk, ← pow_mul, mul_comm]]
          have hy_eq : (y : ZMod (p ^ s)) = (y₀ : ZMod (p ^ s)) + (p : ZMod (p ^ s)) ^ δ * y₁ := by
            simp only [y]; push_cast; rfl
          linear_combination ((B : ZMod (p ^ s)) * xInv ^ 3) * hy2 +
            ((A : ZMod (p ^ s)) - (B : ZMod (p ^ s)) * xInv ^ 2) * pk * hy_eq
        rw [hχ_eq, hinv_eq, he1, ← mul_assoc, ← mul_assoc, eMod_intCast, eMod_intCast]; congr 1
        set z1 : ℤ := (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₁ : ℤ)
        rw [show p ^ s = p ^ (k + δ) * p ^ k by rw [← pow_add]; congr 1; omega,
          addCharZMod_mul_left (pow_ne_zero _ hp.ne_zero)]
      simp_rw [hterm, ← Finset.mul_sum, sum_addCharZMod_range hk_pos, ← Finset.sum_mul,
        ← Finset.mul_sum]
      have hdiv_iff := dvd_quad_congr_iff_inv (p := p) (s := s) (k := k) (by omega)
        ((hcop_iff x).mpr hx) A B
      rw [norm_mul, norm_mul, norm_mul, eMod, norm_addCharZMod, mul_one]
      split_ifs with h1 h2 h2
      · rw [Complex.norm_natCast]
        have hG_le : ‖∑ y₀ ∈ Finset.range (p ^ δ), addCharZMod (p ^ s)
            (((p ^ k : ℕ) : ℤ) * (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₀ : ℤ) +
              ((p ^ (2 * k) : ℕ) : ℤ) * (B * (ZMod.val xInv : ℤ) ^ 3 * (y₀ : ℤ) ^ 2))‖ ≤ Gcap := by
          rcases hδ with rfl | rfl
          · simp [Gcap]
          · rcases h1 with ⟨Cx, hCx⟩
            have hGsum : ∑ y₀ ∈ Finset.range (p ^ 1), addCharZMod (p ^ s)
                (((p ^ k : ℕ) : ℤ) * (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₀ : ℤ) +
                  ((p ^ (2 * k) : ℕ) : ℤ) * (B * (ZMod.val xInv : ℤ) ^ 3 * (y₀ : ℤ) ^ 2)) =
                quadGaussSum p (B * (ZMod.val xInv : ℤ) ^ 3) Cx := by
              rw [pow_one, quadGaussSum_def]; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
              set z0 : ℤ := B * (ZMod.val xInv : ℤ) ^ 3 * (y₀ : ℤ) ^ 2 + Cx * (y₀ : ℤ)
              rw [show ((p ^ k : ℕ) : ℤ) * (A - B * (ZMod.val xInv : ℤ) ^ 2) * (y₀ : ℤ) +
                  ((p ^ (2 * k) : ℕ) : ℤ) * (B * (ZMod.val xInv : ℤ) ^ 3 * (y₀ : ℤ) ^ 2) =
                  ((p ^ (2 * k) : ℕ) : ℤ) * z0 by
                    rw [hCx]; dsimp only [z0]
                    rw [show 2 * k = k + k by omega, pow_add, Nat.cast_mul]; ring,
                show p ^ s = p ^ (2 * k) * p by rw [hs, pow_succ],
                addCharZMod_mul_left (pow_ne_zero _ hp.ne_zero) p]
            rw [hGsum]; dsimp only [Gcap]; simp only [one_ne_zero, ↓reduceIte]
            by_cases hp2 : p = 2
            · subst hp2; simp only [↓reduceIte]; rw [quadGaussSum_def]
              exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
                rw [norm_addCharZMod])).trans (by simp)
            · simp only [hp2, ↓reduceIte]
              have hBnd : ¬ (p : ℤ) ∣ B := fun hB ↦ by
                have hpA : (p : ℤ) ∣ A * (x : ℤ) ^ 2 := by
                  have := dvd_add ((Int.natCast_dvd_natCast.mpr
                    (dvd_pow_self p (by omega))).trans h2.2) hB
                  rwa [sub_add_cancel] at this
                rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpA with hA | hx2
                · exact hAB ⟨hA, hB⟩
                · exact (hp.coprime_iff_not_dvd.mp hx.symm)
                    (Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hx2))
              have hcop_all : Nat.Coprime p (B * (ZMod.val xInv : ℤ) ^ 3).natAbs := by
                rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
                exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hBnd (Int.natCast_dvd.mpr h)).mul_right
                  ((((Nat.coprime_pow_right_iff (by omega : 0 < s) _ p).mp
                    ((ZMod.isUnit_iff_coprime _ _).mp
                      (by rw [ZMod.natCast_zmod_val]; exact xU⁻¹.isUnit))).symm).pow_right 3)
              exact le_of_eq (((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
                (norm_sq_quadGaussSum_of_odd_coprime hp.one_le (hp.odd_of_ne_two hp2)
                  hcop_all Cx).symm).symm)
        calc ‖χ xU‖ * ‖∑ y₀ ∈ Finset.range (p ^ δ), _‖ * ((p ^ k : ℕ) : ℝ)
            ≤ 1 * Gcap * ((p ^ k : ℕ) : ℝ) := by gcongr; exact hχ_norm xU
          _ = ((p ^ k : ℕ) : ℝ) * Gcap := by ring
      · exact absurd ⟨hx, hdiv_iff.mp h1⟩ h2
      · exact absurd (hdiv_iff.mpr h2.2) h1
      · simp
    · rw [Finset.sum_eq_zero fun y₀ _ ↦ Finset.sum_eq_zero fun y₁ _ ↦ by
        dsimp only [f]; simp [mt (hcop_xy (y₀ + p ^ δ * y₁)).mp hx], norm_zero]; simp [hx]
  set S₀ := (Finset.range (p ^ k)).filter
    (fun x : ℕ ↦ Nat.Coprime x p ∧ ((p ^ k : ℕ) : ℤ) ∣ A * (x : ℤ) ^ 2 - B)
  have hGcap_nonneg : 0 ≤ Gcap := by dsimp only [Gcap]; split_ifs <;> positivity
  calc ‖∑ x ∈ Finset.range (p ^ k), ∑ y₀ ∈ Finset.range (p ^ δ), ∑ y₁ ∈ Finset.range (p ^ k),
          f (x + p ^ k * (y₀ + p ^ δ * y₁))‖
      ≤ ∑ x ∈ Finset.range (p ^ k), ‖∑ y₀ ∈ Finset.range (p ^ δ), ∑ y₁ ∈ Finset.range (p ^ k),
          f (x + p ^ k * (y₀ + p ^ δ * y₁))‖ := norm_sum_le _ _
    _ ≤ (S₀.card : ℝ) * (((p ^ k : ℕ) : ℝ) * Gcap) := (Finset.sum_le_sum hinner).trans (le_of_eq
          (by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]))
    _ ≤ 4 * (((p ^ k : ℕ) : ℝ) * Gcap) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_quad_congr_prime_pow_le hp hk hAB) (by positivity)
    _ ≤ (if p = 2 then 8 else 4) * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        dsimp only [Gcap]; rcases hδ with rfl | rfl
        · simp only [↓reduceIte, mul_one]
          rw [show ((p ^ k : ℕ) : ℝ) = ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) by
            rw [hs, add_zero, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]; congr 1; push_cast; ring]
          split_ifs <;> gcongr; norm_num
        · simp only [one_ne_zero, ↓reduceIte]
          by_cases hp2 : p = 2
          · subst hp2; simp only [↓reduceIte]
            have h2k : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [hs, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
                ← Real.rpow_natCast (2 : ℝ) (2 * k + 1),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; push_cast; linarith
            rw [show (4 : ℝ) * (((2 ^ k : ℕ) : ℝ) * 2) = 8 * ((2 ^ k : ℕ) : ℝ) by ring]; gcongr
          · simp only [hp2, ↓reduceIte]; refine le_of_eq ?_
            rw [Real.sqrt_eq_rpow, hs, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k,
              ← Real.rpow_natCast (p : ℝ) (2 * k + 1),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
              ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p)]; congr 2; push_cast; ring

/-! ### 5. Sharp Prime-Power and Global Bounds for `diagQuadKloostermanSum` -/

private theorem finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  have := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (x : ℝ) : (∏ i ∈ s, f i) ^ x = ∏ i ∈ s, (f i) ^ x := by
  have := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem addCharZMod_mul_eMod_zero {q : ℕ} [NeZero q] (m W : ℤ) (c : (ZMod q)ˣ) :
    addCharZMod q (W * (ZMod.val ((c⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)) *
      eMod q (-(c : ZMod q) * (m : ZMod q) + ((0 : ℤ) : ZMod q)) =
    addCharZMod q (-m * (ZMod.val (c : ZMod q) : ℤ) +
      W * (ZMod.val ((c⁻¹ : (ZMod q)ˣ) : ZMod q) : ℤ)) := by
  rw [Int.cast_zero, add_zero, show -(c : ZMod q) * (m : ZMod q) =
      ((-m * (ZMod.val (c : ZMod q) : ℤ) : ℤ) : ZMod q) by
        push_cast; rw [ZMod.natCast_zmod_val]; ring, eMod_intCast, ← addCharZMod_add, add_comm]

private theorem prod4_sqrt2_rpow_half (q : ℕ) (g : Fin 4 → ℝ) :
    (∏ j : Fin 4, (Real.sqrt 2 * (q : ℝ) ^ ((1 : ℝ) / 2) * g j)) =
      4 * (q : ℝ) ^ 2 * ∏ j : Fin 4, g j := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num,
    ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ q)]
  norm_num

private theorem cast_zmod_eq_of_dvd {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) {x y : ZMod c}
    (hxy : (ZMod.cast x : ZMod b) = (ZMod.cast y : ZMod b)) :
    (ZMod.cast x : ZMod a) = (ZMod.cast y : ZMod a) := by
  change ZMod.castHom (hab.trans hbc) (ZMod a) x = ZMod.castHom (hab.trans hbc) (ZMod a) y
  rw [← ZMod.castHom_comp hab hbc, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (ZMod.castHom hab (ZMod a)) hxy

private theorem norm_twistedKloosterman_odd_prime_pow_one {p : ℕ} [Fact p.Prime] [NeZero (p ^ 1)]
    (E : ℕ) {A B : ℤ} (hAB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ‖twistedKloosterman (p ^ 1) (fun c : (ZMod (p ^ 1))ˣ ↦
      (quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ 1)) : ZMod p) : ℂ) ^ E) A B‖ ≤
      4 * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hEq : ∀ (n : ℕ) [NeZero n] (hn : n = p), ‖twistedKloosterman n (fun c : (ZMod n)ˣ ↦
      (quadraticChar (ZMod p) (ZMod.cast (c : ZMod n) : ZMod p) : ℂ) ^ E) A B‖ ≤
      4 * (n : ℝ) ^ ((1 : ℝ) / 2) := fun n _ hn ↦ by
    subst hn
    rw [show (fun c : (ZMod n)ˣ ↦
        (quadraticChar (ZMod n) (ZMod.cast (c : ZMod n) : ZMod n) : ℂ) ^ E) =
        fun c : (ZMod n)ˣ ↦ (quadraticChar (ZMod n) (c : ZMod n) : ℂ) ^ E by ext c; simp,
      ← Real.sqrt_eq_rpow]
    exact (norm_twistedKloosterman_odd_prime_le_two_sqrt E hAB).trans
      (by linarith [Real.sqrt_nonneg (n : ℝ)])
  exact hEq (p ^ 1) (pow_one p)

private theorem two_pow_rpow_half_le {k m : ℕ} (hk : k ≤ 2 * m) :
    ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 ^ m : ℝ) := by
  rw [← Real.sqrt_eq_rpow, show (2 ^ m : ℝ) = Real.sqrt ((2 ^ (2 * m) : ℕ) : ℝ) by
    rw [show ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 ^ m : ℝ)) ^ 2 by push_cast; rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_le_pow_right (by decide) hk)

private theorem norm_twistedKloosterman_factor_sharp {p r s t : ℕ} (hp : p.Prime) [NeZero (p ^ r)]
    [NeZero (p ^ s)] (hrs : r = s + t) (hs : 2 ≤ s) {χ : (ZMod (p ^ r))ˣ → ℂ}
    {χs : (ZMod (p ^ s))ˣ → ℂ} (hχs_norm : ∀ c, ‖χs c‖ ≤ 1)
    (hχ_fac : ∀ c : (ZMod (p ^ r))ˣ, χ c = χs (Units.map
      (ZMod.castHom (Nat.pow_dvd_pow p (by omega : s ≤ r)) (ZMod (p ^ s))).toMonoidHom c))
    (hχs_mod : ∀ a b : (ZMod (p ^ s))ˣ, (ZMod.cast (a : ZMod (p ^ s)) : ZMod (p ^ (s / 2))) =
      (ZMod.cast (b : ZMod (p ^ s)) : ZMod (p ^ (s / 2))) → χs a = χs b)
    {A B A' B' : ℤ} (hA : A = ((p ^ t : ℕ) : ℤ) * A') (hB : B = ((p ^ t : ℕ) : ℤ) * B')
    (hAB : ¬ ((p : ℤ) ∣ A' ∧ (p : ℤ) ∣ B')) :
    ‖twistedKloosterman (p ^ r) χ A B‖ ≤ (if p = 2 then 8 else 4) *
      ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hfac : twistedKloosterman (p ^ r) χ A B =
      ((p ^ t : ℕ) : ℂ) * twistedKloosterman (p ^ s) χs A' B' := by
    subst hrs; exact twistedKloosterman_prime_pow_factor hp (by omega) hχ_fac hA hB
  have hKs := norm_twistedKloosterman_prime_pow_sharp_le (p := p) (s := s) (k := s / 2)
    (δ := s % 2) hp (Nat.mod_two_eq_zero_or_one s) (by omega) (by omega) χs hχs_norm hAB hχs_mod
  rw [hfac, norm_mul, Complex.norm_natCast]
  calc ((p ^ t : ℕ) : ℝ) * ‖twistedKloosterman (p ^ s) χs A' B'‖
      ≤ ((p ^ t : ℕ) : ℝ) * ((if p = 2 then 8 else 4) * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
        gcongr
    _ = (if p = 2 then 8 else 4) * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [mul_left_comm, rpow_half_mul_pow hp.pos hrs]; ring

/-- **Uniform sharp prime-power bound for `diagQuadKloostermanSum`**: for every prime `p`,
exponent `r ≥ 1`, nonzero diagonal coefficients `a : Fin 4 → ℤ`, shifts `h : Fin 4 → ℤ`, and
`m ≠ 0`, `‖S(p^r; a, h, m, u)‖ ≤ C_p * p^(5r/2) * gcd(p^r, |m|)^(1/2) * ∏_j gcd(p^r, |a_j|)^(1/2)`
with `C_2 = 1024` and `C_p = 4` for odd primes `p`. -/
theorem norm_diagQuadKloostermanSum_prime_pow_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (a h : Fin 4 → ℤ) (ha : ∀ j, a j ≠ 0) (m u : ℤ) (hm : m ≠ 0) :
    ‖diagQuadKloostermanSum (p ^ r) a h m u‖ ≤
      (if p = 2 then (1024 : ℝ) else 4) * (p : ℝ) ^ ((5 : ℝ) / 2 * r) *
        ((Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
        (∏ j : Fin 4, (Nat.gcd (p ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  rw [norm_diagQuadKloostermanSum_eq_zero_u]
  have : Fact p.Prime := ⟨hp⟩; have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨ne_of_gt hpr_pos⟩; have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpr52 : ((p ^ r : ℕ) : ℝ) ^ 2 * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
      (p : ℝ) ^ ((5 : ℝ) / 2 * (r : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ r) 2, ← Real.rpow_natCast (p : ℝ) r,
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]; congr 1; push_cast; ring
  have hmg_pos : 1 ≤ (Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hm))
      (by norm_num)
  set Gprod : ℝ := ∏ j : Fin 4, (Nat.gcd (p ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)
  have hGprod_pos : 0 < Gprod := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos
    (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (ha j))) _
  have ht_gcd : ∀ t : ℕ, t ≤ r → ((p ^ t : ℕ) : ℤ) ∣ -m →
      ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2) :=
    fun t ht hdm ↦ Real.rpow_le_rpow (by positivity) (by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hm))
        (Nat.dvd_gcd (Nat.pow_dvd_pow p ht) (Int.natCast_dvd.mp (dvd_neg.mp hdm)))) (by norm_num)
  by_cases hp2 : p = 2
  · subst hp2; simp only [↓reduceIte]
    have hpr52' : ((2 ^ r : ℕ) : ℝ) ^ 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
        (2 : ℝ) ^ ((5 : ℝ) / 2 * (r : ℝ)) := by simpa using hpr52
    by_cases hr16 : r ≤ 16
    · rw [diagQuadKloostermanSum_eq_sum_units]
      have hterm : ∀ c : (ZMod (2 ^ r))ˣ,
          ‖diagQuadTerm (2 ^ r) a h m 0 c‖ ≤ 4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod := fun c ↦ by
        dsimp only [diagQuadTerm]; rw [norm_mul, eMod, norm_addCharZMod, mul_one, norm_prod]
        have hcop_c : Nat.Coprime (ZMod.val (c : ZMod (2 ^ r))) (2 ^ r) :=
          (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact c.isUnit)
        refine (finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_).trans
          (le_of_eq (prod4_sqrt2_rpow_half (2 ^ r) _))
        have hg := norm_quadGaussSum_le hpr_pos ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j) (h j)
        rw [show Nat.gcd (2 ^ r) ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j).natAbs =
            Nat.gcd (2 ^ r) (a j).natAbs by
              rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_comm, hcop_c.gcd_mul_left_cancel,
                Nat.gcd_comm],
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_eq_rpow ((2 ^ r : ℕ) : ℝ),
          Real.sqrt_eq_rpow ((Nat.gcd (2 ^ r) (a j).natAbs : ℕ) : ℝ)] at hg; exact hg
      have hcard : (Fintype.card (ZMod (2 ^ r))ˣ : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        exact_mod_cast (Fintype.card_le_of_injective Units.val Units.val_injective).trans
          (by rw [ZMod.card])
      have h2r_le : ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 256 := by
        simpa [show (2 ^ 8 : ℝ) = 256 by norm_num] using two_pow_rpow_half_le (k := r) (m := 8) hr16
      calc ‖∑ c : (ZMod (2 ^ r))ˣ, diagQuadTerm (2 ^ r) a h m 0 c‖
          ≤ ∑ c : (ZMod (2 ^ r))ˣ, ‖diagQuadTerm (2 ^ r) a h m 0 c‖ := norm_sum_le _ _
        _ ≤ (Fintype.card (ZMod (2 ^ r))ˣ : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod) :=
            (Finset.sum_le_sum fun c _ ↦ hterm c).trans (by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        _ ≤ ((2 ^ r : ℕ) : ℝ) * (4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod) := by gcongr
        _ = 4 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 2 * r) * 1 * Gprod := by
            rw [← hpr52']; have hsq : ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = ((2 ^ r : ℕ) : ℝ) := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 ^ r : ℕ))]; norm_num
            linear_combination -4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod * hsq
        _ ≤ 4 * 256 * (2 : ℝ) ^ ((5 : ℝ) / 2 * r) *
              ((Nat.gcd (2 ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) * Gprod := by gcongr
        _ = 1024 * (2 : ℝ) ^ ((5 : ℝ) / 2 * r) *
              ((Nat.gcd (2 ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) * Gprod := by ring
    · choose f w hf hG using fun j : Fin 4 ↦
        quadGaussSum_two_pow_complete_sq_gen (by omega : 9 ≤ r) (a j) (h j)
      set M : ℝ := 4 * ((2 ^ r : ℕ) : ℝ) ^ 2 * Gprod; have hM_pos : 0 < M := by positivity
      let F : ZMod 256 → ℂ := fun v ↦ ∏ j : Fin 4, f j v
      have hF_le : ∀ v : ZMod 256, ‖F v‖ ≤ M := fun v ↦ by
        dsimp only [F, M]; rw [norm_prod]
        exact (finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hf j v).trans
          (le_of_eq (prod4_sqrt2_rpow_half _ _))
      let χ : (ZMod (2 ^ r))ˣ → ℂ := fun c ↦ F (ZMod.cast (c : ZMod (2 ^ r))) / (M : ℂ)
      have hχ_norm : ∀ c, ‖χ c‖ ≤ 1 := fun c ↦ by
        dsimp only [χ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
        exact (div_le_one hM_pos).mpr (hF_le _)
      set W : ℤ := ∑ j : Fin 4, w j
      have hS_eq : diagQuadKloostermanSum (2 ^ r) a h m 0 =
          (M : ℂ) * twistedKloosterman (2 ^ r) χ (-m) W := by
        rw [diagQuadKloostermanSum_eq_sum_units, twistedKloosterman_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [diagQuadTerm, χ, F]
        have hprod_eq : (∏ j : Fin 4,
            quadGaussSum (2 ^ r) ((ZMod.val (c : ZMod (2 ^ r)) : ℤ) * a j) (h j)) =
            (∏ j : Fin 4, f j (ZMod.cast (c : ZMod (2 ^ r)))) * addCharZMod (2 ^ r)
              (W * (ZMod.val ((c⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) : ℤ)) := by
          simp_rw [hG, Finset.prod_mul_distrib, finset_prod_addCharZMod, ← Finset.sum_mul]; rfl
        rw [hprod_eq, mul_assoc, addCharZMod_mul_eMod_zero, ← mul_assoc,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hM_pos.ne')]
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := exists_max_pow_dvd (p := 2) r (-m) W
      obtain ⟨s, hrs⟩ : ∃ s, r = s + t := ⟨r - t, (Nat.sub_add_cancel ht).symm⟩
      have hK_le : ‖twistedKloosterman (2 ^ r) χ (-m) W‖ ≤
          256 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        by_cases hs16 : s ≤ 16
        · have h2s : ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 256 := by
            simpa [show (2 ^ 8 : ℝ) = 256 by norm_num] using
              two_pow_rpow_half_le (k := s) (m := 8) hs16
          calc ‖twistedKloosterman (2 ^ r) χ (-m) W‖ ≤ ((2 ^ r : ℕ) : ℝ) :=
                norm_twistedKloosterman_le_card (q := 2 ^ r) χ hχ_norm (-m) W
            _ = ((2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                  ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [hrs, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
                  ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_natCast (2 : ℝ) t,
                  ← Real.rpow_natCast (2 : ℝ) (s + t),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
                  ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; congr 1; push_cast; ring
            _ ≤ 256 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                gcongr
        · have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by decide)⟩
          let χs : (ZMod (2 ^ s))ˣ → ℂ := fun c ↦ F (ZMod.cast (c : ZMod (2 ^ s))) / (M : ℂ)
          have h8 : ‖twistedKloosterman (2 ^ r) χ (-m) W‖ ≤
              8 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
            simpa using norm_twistedKloosterman_factor_sharp Nat.prime_two hrs (by omega : 2 ≤ s)
              (χ := χ) (χs := χs) (fun c ↦ by
                dsimp only [χs]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
                exact (div_le_one hM_pos).mpr (hF_le _))
              (fun c ↦ by
                dsimp only [χ, χs]; congr 2
                exact (cast_zmod_castHom_eq
                  ((show 256 = 2 ^ 8 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)) _ _).symm)
              (fun x y hxy ↦ by
                dsimp only [χs]; congr 2
                exact cast_zmod_eq_of_dvd
                  ((show 256 = 2 ^ 8 by decide) ▸ Nat.pow_dvd_pow 2 (by omega))
                  (Nat.pow_dvd_pow 2 (by omega : s / 2 ≤ s)) hxy)
              hA' hB' (hmax (by omega))
          exact h8.trans (by gcongr; norm_num)
      rw [hS_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
      have htg := ht_gcd t ht ⟨A', hA'⟩
      calc M * ‖twistedKloosterman (2 ^ r) χ (-m) W‖
          ≤ M * (256 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
            gcongr
        _ = 1024 * (2 : ℝ) ^ ((5 : ℝ) / 2 * r) * ((2 ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * Gprod := by
            dsimp only [M]; rw [← hpr52']; ring
        _ ≤ 1024 * (2 : ℝ) ^ ((5 : ℝ) / 2 * r) *
              ((Nat.gcd (2 ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) * Gprod := by gcongr
  · simp only [hp2, ↓reduceIte]
    by_cases hzero : ∃ j : Fin 4, ∀ c : (ZMod (p ^ r))ˣ,
        quadGaussSum (p ^ r) ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * a j) (h j) = 0
    · rcases hzero with ⟨j₀, hj₀⟩
      rw [show diagQuadKloostermanSum (p ^ r) a h m 0 = 0 by
        rw [diagQuadKloostermanSum_eq_sum_units]
        exact Finset.sum_eq_zero fun c _ ↦ by
          dsimp only [diagQuadTerm]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (hj₀ c), zero_mul], norm_zero]; positivity
    · choose C w e hC hG using fun j : Fin 4 ↦
        (quadGaussSum_odd_prime_pow_complete_sq hp2 (a j) (h j)).resolve_left
          (fun hzj ↦ hzero ⟨j, hzj⟩)
      set Ctot : ℂ := ∏ j : Fin 4, C j; set E : ℕ := ∑ j : Fin 4, e j; set W : ℤ := ∑ j : Fin 4, w j
      let χ : (ZMod (p ^ r))ˣ → ℂ := fun c ↦
        (quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ r)) : ZMod p) : ℂ) ^ E
      have hχ_norm : ∀ {k : ℕ} [NeZero (p ^ k)] (hk : 1 ≤ k) (c : (ZMod (p ^ k))ˣ),
          ‖(quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ k)) : ZMod p) : ℂ) ^ E‖ ≤ 1 :=
        fun {k} _ hk c ↦ by
          rw [norm_pow]; have hu : IsUnit (ZMod.cast (c : ZMod (p ^ k)) : ZMod p) :=
            c.isUnit.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
          rcases quadraticChar_dichotomy hu.ne_zero with hq | hq <;> simp [hq]
      have hCtot_le : ‖Ctot‖ ≤ ((p ^ r : ℕ) : ℝ) ^ 2 * Gprod := by
        dsimp only [Ctot]; rw [norm_prod]
        calc ∏ j : Fin 4, ‖C j‖
            ≤ ∏ j : Fin 4, (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((Nat.gcd (p ^ r) (a j).natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
              finset_prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hC j
          _ = (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 * Gprod := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ((p ^ r : ℕ) : ℝ) ^ 2 * Gprod := by
              rw [← Real.rpow_natCast (((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) 4,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p ^ r : ℕ))]; norm_num
      have hS_eq : diagQuadKloostermanSum (p ^ r) a h m 0 =
          Ctot * twistedKloosterman (p ^ r) χ (-m) W := by
        rw [diagQuadKloostermanSum_eq_sum_units, twistedKloosterman_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [diagQuadTerm, Ctot, χ]
        have hprod_eq : (∏ j : Fin 4,
            quadGaussSum (p ^ r) ((ZMod.val (c : ZMod (p ^ r)) : ℤ) * a j) (h j)) =
            (∏ j : Fin 4, C j) *
              ((quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ r)) : ZMod p) : ℂ) ^ E) *
              addCharZMod (p ^ r)
                (W * (ZMod.val ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) : ℤ)) := by
          simp_rw [hG, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, finset_prod_addCharZMod,
            ← Finset.sum_mul]; rfl
        rw [hprod_eq, mul_assoc, mul_assoc, addCharZMod_mul_eMod_zero, ← mul_assoc]
      obtain ⟨t, A', B', ht, hA', hB', hmax⟩ := exists_max_pow_dvd (p := p) r (-m) W
      obtain ⟨s, hrs⟩ : ∃ s, r = s + t := ⟨r - t, (Nat.sub_add_cancel ht).symm⟩
      have hK_le : ‖twistedKloosterman (p ^ r) χ (-m) W‖ ≤
          4 * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        by_cases hs0 : s = 0
        · have htr : t = r := by omega
          subst htr
          calc ‖twistedKloosterman (p ^ t) χ (-m) W‖ ≤ ((p ^ t : ℕ) : ℝ) :=
                norm_twistedKloosterman_le_card χ (hχ_norm hr) (-m) W
            _ = ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_add (by exact_mod_cast hpr_pos : (0 : ℝ) < (p ^ t : ℕ))]; norm_num
            _ ≤ 4 * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (p ^ t : ℕ)) ((1 : ℝ) / 2)]
        · have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
          let χs : (ZMod (p ^ s))ˣ → ℂ := fun c ↦
            (quadraticChar (ZMod p) (ZMod.cast (c : ZMod (p ^ s)) : ZMod p) : ℂ) ^ E
          have hχ_fac : ∀ c : (ZMod (p ^ r))ˣ, χ c = χs (Units.map
              (ZMod.castHom (Nat.pow_dvd_pow p (by omega : s ≤ r)) (ZMod (p ^ s))).toMonoidHom c) :=
            fun c ↦ by
              dsimp only [χ, χs]; congr 3
              exact (cast_zmod_castHom_eq (dvd_pow_self p (by omega)) _ _).symm
          by_cases hseq1 : s = 1
          · have hfac : twistedKloosterman (p ^ r) χ (-m) W =
                ((p ^ t : ℕ) : ℂ) * twistedKloosterman (p ^ s) χs A' B' := by
              subst hrs; exact twistedKloosterman_prime_pow_factor hp (by omega) hχ_fac hA' hB'
            have hK1 : ‖twistedKloosterman (p ^ s) χs A' B'‖ ≤
                4 * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
              subst hseq1; exact norm_twistedKloosterman_odd_prime_pow_one E (hmax (by omega))
            rw [hfac, norm_mul, Complex.norm_natCast]
            calc ((p ^ t : ℕ) : ℝ) * ‖twistedKloosterman (p ^ s) χs A' B'‖
                ≤ ((p ^ t : ℕ) : ℝ) * (4 * ((p ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
              _ = 4 * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [mul_left_comm, rpow_half_mul_pow hp.pos hrs]; ring
          · simpa [hp2] using norm_twistedKloosterman_factor_sharp hp hrs (by omega : 2 ≤ s)
              (χ := χ) (χs := χs) (hχ_norm (by omega)) hχ_fac
              (fun x y hxy ↦ by
                dsimp only [χs]; congr 3
                exact cast_zmod_eq_of_dvd (dvd_pow_self p (by omega))
                  (Nat.pow_dvd_pow p (by omega : s / 2 ≤ s)) hxy)
              hA' hB' (hmax (by omega))
      rw [hS_eq, norm_mul]; have htg := ht_gcd t ht ⟨A', hA'⟩
      calc ‖Ctot‖ * ‖twistedKloosterman (p ^ r) χ (-m) W‖
          ≤ (((p ^ r : ℕ) : ℝ) ^ 2 * Gprod) *
              (4 * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul hCtot_le hK_le (norm_nonneg _) (by positivity)
        _ = 4 * (p : ℝ) ^ ((5 : ℝ) / 2 * r) * ((p ^ t : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * Gprod := by
            rw [← hpr52]; ring
        _ ≤ 4 * (p : ℝ) ^ ((5 : ℝ) / 2 * r) *
              ((Nat.gcd (p ^ r) m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) * Gprod := by gcongr

private theorem norm_diagQuadKloostermanSum_primeFactors_le :
    ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) → ∀ (m u : ℤ), m ≠ 0 →
      ‖diagQuadKloostermanSum q a h m u‖ ≤
        (∏ p ∈ q.primeFactors, (if p = 2 then (1024 : ℝ) else 4)) * (q : ℝ) ^ ((5 : ℝ) / 2) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
          (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a h ha m u hm
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hp_pr : q.minFac.Prime := Nat.minFac_prime hq1
      set p := q.minFac; set r := q.factorization p; set q₂ := q / p ^ r
      have hr : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) (Nat.minFac_dvd q)
      have hq_eq : q = p ^ r * q₂ := (Nat.mul_div_cancel' (Nat.ordProj_dvd q p)).symm
      have hcop : Nat.Coprime (p ^ r) q₂ := (Nat.coprime_ordCompl hp_pr (by omega)).pow_left r
      have hq₂_pos : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq_eq; omega
      have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp_pr.pos
      have h1 := norm_diagQuadKloostermanSum_prime_pow_le hp_pr hr a
        (fun j ↦ h j * ((ZMod.val ((q₂ : ZMod (p ^ r))⁻¹) : ℕ) : ℤ)) ha m
        (u * ((ZMod.val ((q₂ : ZMod (p ^ r))⁻¹) : ℕ) : ℤ)) hm
      rw [show (p : ℝ) ^ ((5 : ℝ) / 2 * (r : ℝ)) = ((p ^ r : ℕ) : ℝ) ^ ((5 : ℝ) / 2) by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
        ring_nf] at h1
      have h2 := ih q₂ (by
        have hlt : 1 < p ^ r := one_lt_pow₀ hp_pr.one_lt (by omega)
        calc q₂ = 1 * q₂ := (one_mul _).symm
          _ < p ^ r * q₂ := Nat.mul_lt_mul_of_pos_right hlt hq₂_pos
          _ = q := hq_eq.symm) hq₂_pos a
        (fun j ↦ h j * ((ZMod.val (((p ^ r : ℕ) : ZMod q₂)⁻¹) : ℕ) : ℤ)) ha m
        (u * ((ZMod.val (((p ^ r : ℕ) : ZMod q₂)⁻¹) : ℕ) : ℤ)) hm
      rw [hq_eq, diagQuadKloostermanSum_mul_of_coprime hpr_pos hq₂_pos hcop, norm_mul]
      have hp_notMem : p ∉ q₂.primeFactors := fun hmem ↦ by
        have h1d : p ∣ Nat.gcd (p ^ r) q₂ :=
          Nat.dvd_gcd (dvd_pow_self p (by omega)) (Nat.dvd_of_mem_primeFactors hmem)
        rw [hcop.gcd_eq_one] at h1d
        exact absurd (Nat.le_of_dvd (by decide) h1d) (not_le.mpr hp_pr.one_lt)
      have hgcd_rpow : ∀ n : ℕ, ((Nat.gcd (p ^ r * q₂) n : ℝ) ^ ((1 : ℝ) / 2)) =
          ((Nat.gcd (p ^ r) n : ℝ) ^ ((1 : ℝ) / 2)) * ((Nat.gcd q₂ n : ℝ) ^ ((1 : ℝ) / 2)) :=
        fun n ↦ by rw [gcd_mul_of_coprime hcop, Nat.cast_mul, Real.mul_rpow (by positivity)
          (by positivity)]
      rw [show (∏ s ∈ (p ^ r * q₂).primeFactors, (if s = 2 then (1024 : ℝ) else 4)) =
            (if p = 2 then (1024 : ℝ) else 4) *
              (∏ s ∈ q₂.primeFactors, (if s = 2 then (1024 : ℝ) else 4)) by
            rw [Nat.primeFactors_mul (pow_ne_zero r hp_pr.ne_zero) (by omega),
              Nat.primeFactors_pow p (by omega), hp_pr.primeFactors, Finset.singleton_union,
              Finset.prod_insert hp_notMem],
        show ((p ^ r * q₂ : ℕ) : ℝ) ^ ((5 : ℝ) / 2) =
            ((p ^ r : ℕ) : ℝ) ^ ((5 : ℝ) / 2) * (q₂ : ℝ) ^ ((5 : ℝ) / 2) by
            rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)],
        hgcd_rpow m.natAbs, show (∏ j : Fin 4, (Nat.gcd (p ^ r * q₂) (a j).natAbs : ℝ) ^
            ((1 : ℝ) / 2)) = (∏ j : Fin 4, (Nat.gcd (p ^ r) (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
            (∏ j : Fin 4, (Nat.gcd q₂ (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ hgcd_rpow _]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- **Global Weil--Estermann bound for `diagQuadKloostermanSum`**: for every `ε > 0`, there is
`C > 0` such that for all `q ≥ 1`, nonzero `a : Fin 4 → ℤ`, arbitrary `h : Fin 4 → ℤ`, and
`m ≠ 0`, `‖S(q; a, h, m, 0)‖ ≤ C * q^(5/2 + ε) * gcd(q, |m|)^(1/2) * ∏_j gcd(q, |a_j|)^(1/2)`. -/
theorem exists_norm_diagQuadKloostermanSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m : ℤ), m ≠ 0 → ‖diagQuadKloostermanSum q a h m 0‖ ≤ C * (q : ℝ) ^ ((5 : ℝ) / 2 + ε) *
        ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
        (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ (1 / ε))
  refine ⟨(1024 : ℝ) * (4 : ℝ) ^ N, by positivity, fun q hq a h ha m hm ↦ ?_⟩
  have hprod_le : (∏ p ∈ q.primeFactors, (if p = 2 then (1024 : ℝ) else 4)) ≤
      (1024 : ℝ) * (4 : ℝ) ^ N * (q : ℝ) ^ ε := by
    have hsplit : (∏ p ∈ q.primeFactors, (if p = 2 then (1024 : ℝ) else 4)) ≤
        (1024 : ℝ) * ∏ p ∈ q.primeFactors, (4 : ℝ) := by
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
    calc (∏ p ∈ q.primeFactors, (if p = 2 then (1024 : ℝ) else 4))
        ≤ 1024 * ((∏ p ∈ S₁, (4 : ℝ)) * (∏ p ∈ S₂, (4 : ℝ))) := by
            rw [Finset.prod_filter_mul_prod_filter_not]; exact hsplit
      _ ≤ 1024 * ((4 : ℝ) ^ N * (q : ℝ) ^ ε) := by gcongr
      _ = 1024 * (4 : ℝ) ^ N * (q : ℝ) ^ ε := by ring
  calc ‖diagQuadKloostermanSum q a h m 0‖
      ≤ (∏ p ∈ q.primeFactors, (if p = 2 then (1024 : ℝ) else 4)) * (q : ℝ) ^ ((5 : ℝ) / 2) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
          (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) :=
        norm_diagQuadKloostermanSum_primeFactors_le q hq a h ha m 0 hm
    _ ≤ ((1024 : ℝ) * (4 : ℝ) ^ N * (q : ℝ) ^ ε) * (q : ℝ) ^ ((5 : ℝ) / 2) *
          ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
          (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = _ := by rw [Real.rpow_add (by exact_mod_cast hq : (0 : ℝ) < q)]; ring

/-- **Coefficient-absolute-value global bound for `diagQuadKloostermanSum`**: replacing each
`gcd(q, |a_j|)^(1/2)` by `|a_j|^(1/2)` in `exists_norm_diagQuadKloostermanSum_le`. -/
theorem exists_norm_diagQuadKloostermanSum_le_abs {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m : ℤ), m ≠ 0 → ‖diagQuadKloostermanSum q a h m 0‖ ≤ C * (q : ℝ) ^ ((5 : ℝ) / 2 + ε) *
        ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
        (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_diagQuadKloostermanSum_le hε
  refine ⟨C, hC, fun q hq a h ha m hm ↦ (hbound q hq a h ha m hm).trans ?_⟩
  have hprod : (∏ j : Fin 4, (Nat.gcd q (a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) ≤
      ∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2) :=
    finset_prod_le_prod (fun _ _ ↦ by positivity) fun j _ ↦ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (ha j)) (Nat.gcd_dvd_right _ _))
      (by norm_num)
  gcongr

-- Concrete non-vacuity check on `norm_diagQuadKloostermanSum_prime_pow_le` at `p = 3, r = 1`.
example : ‖diagQuadKloostermanSum (3 ^ 1) (fun _ ↦ 1) 0 1 0‖ ≤
    (if 3 = 2 then (1024 : ℝ) else 4) * (3 : ℝ) ^ ((5 : ℝ) / 2 * (1 : ℕ)) *
      ((Nat.gcd (3 ^ 1) (1 : ℤ).natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
      (∏ _j : Fin 4, (Nat.gcd (3 ^ 1) (1 : ℤ).natAbs : ℝ) ^ ((1 : ℝ) / 2)) :=
  norm_diagQuadKloostermanSum_prime_pow_le Nat.prime_three le_rfl (fun _ ↦ 1) 0
    (fun _ ↦ one_ne_zero) 1 0 one_ne_zero

end PaperLib.NumberTheory.Analytic.CircleMethod
