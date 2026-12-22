module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conductor Descent for Primitive Binary Quadratic Forms

This module establishes elementary conductor-descent and modular-counting results for primitive
integral binary quadratic forms `f : TauCeti.BinaryQuadraticForm ℤ` under standard Lean axioms.

## Main declarations

* `Int.sq_dvd_and_ediv_sq_emod_four_of_dvd_conductorPart`: any divisor `d ∣ D.conductorPart` of
  the conductor of a nonzero quadratic discriminant `D` satisfies `d ^ 2 ∣ D` and
  `(D / d ^ 2) % 4 ∈ {0, 1}`.
* `TauCeti.BinaryQuadraticForm.sq_dvd_discrim_and_ediv_emod_four_of_dvd_conductorPart`:
  discriminant-form specialization for `f : BinaryQuadraticForm ℤ`.
* `TauCeti.BinaryQuadraticForm.exists_smul_coprime_a`: a primitive form can be moved by `SL(2, ℤ)`
  so that its leading coefficient is not divisible by a given prime `p`.
* `TauCeti.BinaryQuadraticForm.exists_smul_coprime_a_nat`: a primitive form can be moved by
  `SL(2, ℤ)` so that its leading coefficient is coprime to any nonzero `M : ℕ`.
* `TauCeti.BinaryQuadraticForm.exists_conductor_descent`: for a primitive positive-definite form
  whose discriminant admits division by `p ^ 2` preserving the discriminant congruence mod `4`,
  there exists a primitive positive-definite form `g` of discriminant `f.discrim / p ^ 2` with
  `f.reprCount (p * m) = 0` for `p ∤ m` and `f.reprCount (p ^ 2 * m) = g.reprCount m` for all `m`.
* `TauCeti.BinaryQuadraticForm.card_zmod_not_dvd_eval_of_dvd_conductor`: for a primitive form and
  a conductor prime `p`, exactly `p * (p - 1)` pairs in `ZMod p × ZMod p` satisfy `f(x, y) ≠ 0`.
* `TauCeti.BinaryQuadraticForm.card_zmod_coprime_eval_of_dvd_conductor`: for a primitive form and
  a squarefree conductor divisor `M`, exactly `∏ p ∈ M.primeFactors, p * (p - 1)` pairs in
  `ZMod M × ZMod M` satisfy `Nat.Coprime (f.eval v.1.val v.2.val).natAbs M`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Finset
open scoped MatrixGroups

namespace Int

/-- If `d` divides the conductor part of a nonzero quadratic discriminant `D`, then `d ^ 2 ∣ D`
and `D / d ^ 2` is again a quadratic discriminant (`0` or `1` modulo `4`). -/
theorem sq_dvd_and_ediv_sq_emod_four_of_dvd_conductorPart {D : ℤ} (hD : D.IsQuadraticDiscr)
    (hD0 : D ≠ 0) {d : ℕ} (hd : d ∣ D.conductorPart) :
    (d : ℤ) ^ 2 ∣ D ∧ ((D / (d : ℤ) ^ 2) % 4 = 0 ∨ (D / (d : ℤ) ^ 2) % 4 = 1) := by
  have hc0 : D.conductorPart ≠ 0 := Int.conductorPart_ne_zero hD hD0
  obtain ⟨k, hk⟩ := hd
  have hd0 : (d : ℤ) ≠ 0 := fun h ↦
    hc0 (by rw [hk, Int.ofNat_eq_zero.mp h, zero_mul])
  have hfac : D = (d : ℤ) ^ 2 * ((k : ℤ) ^ 2 * D.fundamentalDiscrPart) := by
    have heq := Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hD hD0
    rw [hk] at heq
    push_cast at heq
    linear_combination heq
  have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hdiv : D / (d : ℤ) ^ 2 = (k : ℤ) ^ 2 * D.fundamentalDiscrPart := by
    conv_lhs => rw [hfac]
    exact Int.mul_ediv_cancel_left _ hd2_ne
  have hquad : ((k : ℤ) ^ 2 * D.fundamentalDiscrPart).IsQuadraticDiscr :=
    (Int.isFundamentalDiscr_fundamentalDiscrPart hD0).isQuadraticDiscr.sq_mul (k : ℤ)
  exact ⟨⟨(k : ℤ) ^ 2 * D.fundamentalDiscrPart, hfac⟩, by
    rw [hdiv]
    exact Int.isQuadraticDiscr_iff.mp hquad⟩

end Int

namespace TauCeti.BinaryQuadraticForm

/-- If `d` divides the conductor part of a nonzero discriminant `f.discrim`, then
`d ^ 2 ∣ f.discrim` and `(f.discrim / d ^ 2) % 4 ∈ {0, 1}`. -/
theorem sq_dvd_discrim_and_ediv_emod_four_of_dvd_conductorPart {f : BinaryQuadraticForm ℤ}
    (hD0 : f.discrim ≠ 0) {d : ℕ} (hd : d ∣ f.discrim.conductorPart) :
    (d : ℤ) ^ 2 ∣ f.discrim ∧
      ((f.discrim / (d : ℤ) ^ 2) % 4 = 0 ∨ (f.discrim / (d : ℤ) ^ 2) % 4 = 1) :=
  Int.sq_dvd_and_ediv_sq_emod_four_of_dvd_conductorPart
    (Int.isQuadraticDiscr_iff.mpr f.discrim_emod_four_eq_zero_or_one) hD0 hd

private theorem exists_eval_not_dvd_prime {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive) {p : ℕ}
    (hp : p.Prime) : ∃ x y : ℤ, ¬ (p : ℤ) ∣ f.eval x y := by
  by_cases ha : (p : ℤ) ∣ f.a
  · by_cases hc : (p : ℤ) ∣ f.c
    · refine ⟨1, 1, fun h ↦ ?_⟩
      have hb : (p : ℤ) ∣ f.b := by
        rw [eval_def] at h
        have hsub : f.b = (f.a * 1 ^ 2 + f.b * 1 * 1 + f.c * 1 ^ 2) - f.a - f.c := by ring
        rw [hsub]
        exact dvd_sub (dvd_sub h ha) hc
      have hpc : p ∣ f.content := (f.dvd_content_iff p).mpr ⟨ha, hb, hc⟩
      rw [f.isPrimitive_iff.mp hf] at hpc
      exact hp.not_dvd_one hpc
    · exact ⟨0, 1, by simpa [eval_zero_one] using hc⟩
  · exact ⟨1, 0, by simpa [eval_one_zero] using ha⟩

/-- Every primitive integral binary quadratic form is `SL(2, ℤ)`-equivalent to one whose leading
coefficient is not divisible by a given prime `p`. -/
theorem exists_smul_coprime_a {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive) {p : ℕ}
    (hp : p.Prime) : ∃ γ : SL(2, ℤ), ¬ (p : ℤ) ∣ (γ • f).a := by
  by_cases ha : (p : ℤ) ∣ f.a
  · by_cases hc : (p : ℤ) ∣ f.c
    · obtain ⟨γ, hγ⟩ := f.exists_smul_a_eq_eval (x := 1) (y := 1) isCoprime_one_left
      refine ⟨γ, fun h ↦ ?_⟩
      rw [hγ, eval_def] at h
      have hb : (p : ℤ) ∣ f.b := by
        have hsub : f.b = (f.a * 1 ^ 2 + f.b * 1 * 1 + f.c * 1 ^ 2) - f.a - f.c := by ring
        rw [hsub]
        exact dvd_sub (dvd_sub h ha) hc
      have hpc : p ∣ f.content := (f.dvd_content_iff p).mpr ⟨ha, hb, hc⟩
      rw [f.isPrimitive_iff.mp hf] at hpc
      exact hp.not_dvd_one hpc
    · exact ⟨ModularGroup.S, by simpa [S_smul] using hc⟩
  · exact ⟨1, by simpa using ha⟩

private theorem dvd_eval_sub_of_dvd_sub (f : BinaryQuadraticForm ℤ) {d x y x' y' : ℤ}
    (hx : d ∣ x - x') (hy : d ∣ y - y') : d ∣ f.eval x y - f.eval x' y' := by
  obtain ⟨dx, hdx⟩ := hx
  obtain ⟨dy, hdy⟩ := hy
  have hx' : x = x' + d * dx := by linarith
  have hy' : y = y' + d * dy := by linarith
  rw [hx', hy', eval_def, eval_def]
  exact ⟨f.a * (2 * x' * dx + d * dx ^ 2) +
    f.b * (x' * dy + dx * y' + d * dx * dy) + f.c * (2 * y' * dy + d * dy ^ 2), by ring⟩

private theorem exists_eval_not_dvd_finset {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ x y : ℤ, ∀ p ∈ s, ¬ (p : ℤ) ∣ f.eval x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    obtain ⟨x₁, y₁, h₁⟩ := ih hs'
    obtain ⟨x₂, y₂, h₂⟩ := exists_eval_not_dvd_prime hf hp
    set Q : ℕ := ∏ q ∈ s, q
    have hcop_nat : Nat.Coprime p Q := Nat.Coprime.prod_right fun q hq ↦
      hp.coprime_iff_not_dvd.mpr fun hd ↦ hps
        (((Nat.prime_dvd_prime_iff_eq hp (hs' q hq)).mp hd) ▸ hq)
    have hcop_int : IsCoprime (p : ℤ) (Q : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr
        (by simpa [Int.gcd_natCast_natCast] using hcop_nat.gcd_eq_one)
    obtain ⟨u, v, huv⟩ := hcop_int
    refine ⟨u * p * x₁ + v * Q * x₂, u * p * y₁ + v * Q * y₂, fun q hq hdvd ↦ ?_⟩
    rcases mem_insert.mp hq with rfl | hqs
    · have hx_div : (q : ℤ) ∣ (u * q * x₁ + v * Q * x₂) - x₂ :=
        ⟨u * x₁ - u * x₂, by linear_combination x₂ * huv⟩
      have hy_div : (q : ℤ) ∣ (u * q * y₁ + v * Q * y₂) - y₂ :=
        ⟨u * y₁ - u * y₂, by linear_combination y₂ * huv⟩
      have hdiff := dvd_eval_sub_of_dvd_sub f hx_div hy_div
      have hsub : f.eval x₂ y₂ = f.eval (u * q * x₁ + v * Q * x₂) (u * q * y₁ + v * Q * y₂) -
          (f.eval (u * q * x₁ + v * Q * x₂) (u * q * y₁ + v * Q * y₂) - f.eval x₂ y₂) := by ring
      exact h₂ (hsub ▸ dvd_sub hdvd hdiff)
    · obtain ⟨r, hr⟩ : (q : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem _ hqs)
      have hx_div : (q : ℤ) ∣ (u * p * x₁ + v * Q * x₂) - x₁ :=
        ⟨r * (v * x₂ - v * x₁), by linear_combination x₁ * huv + (v * x₂ - v * x₁) * hr⟩
      have hy_div : (q : ℤ) ∣ (u * p * y₁ + v * Q * y₂) - y₁ :=
        ⟨r * (v * y₂ - v * y₁), by linear_combination y₁ * huv + (v * y₂ - v * y₁) * hr⟩
      have hdiff := dvd_eval_sub_of_dvd_sub f hx_div hy_div
      have hsub : f.eval x₁ y₁ = f.eval (u * p * x₁ + v * Q * x₂) (u * p * y₁ + v * Q * y₂) -
          (f.eval (u * p * x₁ + v * Q * x₂) (u * p * y₁ + v * Q * y₂) - f.eval x₁ y₁) := by ring
      exact h₁ q hqs (hsub ▸ dvd_sub hdvd hdiff)

/-- Every primitive integral binary quadratic form is `SL(2, ℤ)`-equivalent to one whose leading
coefficient is coprime to any nonzero `M : ℕ`. -/
theorem exists_smul_coprime_a_nat {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive) {M : ℕ}
    (hM : M ≠ 0) : ∃ γ : SL(2, ℤ), Nat.Coprime (γ • f).a.natAbs M := by
  rcases eq_or_ne M 1 with rfl | hM1
  · exact ⟨1, Nat.coprime_one_right _⟩
  · obtain ⟨x, y, hxy⟩ :=
      exists_eval_not_dvd_finset hf M.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have hp₀ : M.minFac ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hM1, Nat.minFac_dvd M, hM⟩
    have heval_ne : f.eval x y ≠ 0 := fun h0 ↦ hxy M.minFac hp₀ (h0 ▸ dvd_zero _)
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      exact heval_ne (by simp [eval_def, h.1, h.2])
    obtain ⟨u, v, huv, -, -, heq⟩ := f.exists_isCoprime_eval_eq_gcd_sq_mul x y hne
    obtain ⟨γ, hγ⟩ := f.exists_smul_a_eq_eval huv
    refine ⟨γ, ?_⟩
    rw [hγ]
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    exact hxy p (Nat.mem_primeFactors.mpr ⟨hp, hp2, hM⟩)
      (heq ▸ dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hp1) _)

private theorem posDef_smul_a_pos {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    (γ : SL(2, ℤ)) : 0 < (γ • f).a := by
  let D : ℕ := (-f.discrim).toNat
  have : NeZero D := ⟨by omega⟩
  have hmem : f ∈ posDef D := mem_posDef.mpr ⟨by omega, ha⟩
  exact (mem_posDef.mp ((posDef D).smul_mem γ hmem)).2

private theorem exists_smul_reduced_odd {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive) {p : ℕ}
    (hp : p.Prime) (hp2_ne : p ≠ 2) (hp2 : (p : ℤ) ^ 2 ∣ f.discrim) :
    ∃ γ : SL(2, ℤ), ¬ (p : ℤ) ∣ (γ • f).a ∧ (p : ℤ) ∣ (γ • f).b ∧ (p : ℤ) ^ 2 ∣ (γ • f).c := by
  obtain ⟨γ₀, ha₀⟩ := exists_smul_coprime_a hf hp
  set f₀ := γ₀ • f
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd_two : ¬ (p : ℤ) ∣ (2 : ℤ) := fun h ↦
    hp2_ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h))
  have hp_ndvd_2a : ¬ (p : ℤ) ∣ 2 * f₀.a := fun h ↦
    (hp_int.dvd_or_dvd h).elim hp_ndvd_two ha₀
  obtain ⟨u, v, huv⟩ : IsCoprime (2 * f₀.a) (p : ℤ) :=
    (hp_int.coprime_iff_not_dvd.mpr hp_ndvd_2a).symm
  set k : ℤ := u * f₀.b
  refine ⟨ModularGroup.T ^ k * γ₀, ?_, ?_, ?_⟩
  · rw [mul_smul, T_zpow_smul]; exact ha₀
  · rw [mul_smul, T_zpow_smul]
    exact ⟨v * f₀.b, by linear_combination -f₀.b * huv⟩
  · set f₁ := (ModularGroup.T ^ k * γ₀) • f
    have hf₁_eq : f₁ = ModularGroup.T ^ k • f₀ := mul_smul _ _ _
    have hf₁a : f₁.a = f₀.a := by rw [hf₁_eq, T_zpow_smul]
    have hf₁b : (p : ℤ) ∣ f₁.b := by
      rw [hf₁_eq, T_zpow_smul]
      exact ⟨v * f₀.b, by linear_combination -f₀.b * huv⟩
    have h4ac : (p : ℤ) ^ 2 ∣ 4 * f₁.a * f₁.c := by
      have hrel : 4 * f₁.a * f₁.c = f₁.b ^ 2 - f₁.discrim := by
        rw [discrim_def, _root_.discrim]; ring
      rw [hrel, discrim_smul]
      exact dvd_sub (pow_dvd_pow_of_dvd hf₁b 2) hp2
    have hcop_4a : IsCoprime ((p : ℤ) ^ 2) (4 * f₁.a) := by
      have hp_ndvd_4a : ¬ (p : ℤ) ∣ 4 * f₁.a := fun h ↦ by
        rw [show (4 : ℤ) * f₁.a = 2 * (2 * f₀.a) by rw [hf₁a]; ring] at h
        exact (hp_int.dvd_or_dvd h).elim hp_ndvd_two hp_ndvd_2a
      exact (hp_int.coprime_iff_not_dvd.mpr hp_ndvd_4a).pow_left
    exact hcop_4a.dvd_of_dvd_mul_left (by simpa [mul_assoc] using h4ac)

private theorem exists_smul_reduced_two {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    (h4 : (4 : ℤ) ∣ f.discrim) :
    ∃ γ : SL(2, ℤ), ¬ (2 : ℤ) ∣ (γ • f).a ∧ (4 : ℤ) ∣ (γ • f).b := by
  obtain ⟨γ₀, ha₀⟩ := exists_smul_coprime_a hf Nat.prime_two
  set f₀ := γ₀ • f
  have hb_even : (2 : ℤ) ∣ f₀.b := by
    have h4b : (4 : ℤ) ∣ f₀.b ^ 2 := by
      have hrel : f₀.b ^ 2 = f₀.discrim + 4 * f₀.a * f₀.c := by
        rw [discrim_def, _root_.discrim]; ring
      rw [hrel, discrim_smul]
      exact dvd_add h4 ⟨f₀.a * f₀.c, by ring⟩
    obtain ⟨m, hm⟩ := h4b
    exact (Int.prime_two.dvd_or_dvd ⟨2 * m, by linarith [sq f₀.b]⟩).elim id id
  obtain ⟨b₀, hb₀⟩ := hb_even
  refine ⟨ModularGroup.T ^ b₀ * γ₀, ?_, ?_⟩
  · rw [mul_smul, T_zpow_smul]; exact ha₀
  · rw [mul_smul, T_zpow_smul]
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ 1 - f₀.a := by omega
    refine ⟨t * b₀, ?_⟩
    dsimp only; rw [hb₀]; linear_combination 2 * b₀ * ht

/-- Conductor descent for primitive positive-definite integral binary quadratic forms: if a prime
`p` satisfies `p ^ 2 ∣ f.discrim` and `(f.discrim / p ^ 2) % 4 ∈ {0, 1}`, then there exists a
primitive positive-definite form `g` of discriminant `f.discrim / p ^ 2` such that
`f.reprCount (p * m) = 0` whenever `p ∤ m` and `f.reprCount (p ^ 2 * m) = g.reprCount m` for all
`m : ℕ`. -/
theorem exists_conductor_descent {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    (hf : f.IsPrimitive) {p : ℕ} (hp : p.Prime) (hp2 : (p : ℤ) ^ 2 ∣ f.discrim)
    (hD' : (f.discrim / (p : ℤ) ^ 2) % 4 = 0 ∨ (f.discrim / (p : ℤ) ^ 2) % 4 = 1) :
    ∃ g : BinaryQuadraticForm ℤ,
      0 < g.a ∧ g.discrim = f.discrim / (p : ℤ) ^ 2 ∧ g.IsPrimitive ∧
        (∀ m : ℕ, ¬ p ∣ m → f.reprCount (p * m) = 0) ∧
        (∀ m : ℕ, f.reprCount (p ^ 2 * m) = g.reprCount m) := by
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    obtain ⟨γ, ha₁_ndvd, hb₁_dvd⟩ := exists_smul_reduced_two hf (by simpa using hp2)
    set f₁ := γ • f
    have ha₁ : 0 < f₁.a := posDef_smul_a_pos ha hD γ
    have hD₁ : f₁.discrim = f.discrim := discrim_smul γ f
    have hD₁_neg : f₁.discrim < 0 := hD₁.symm ▸ hD
    have hf₁ : f₁.IsPrimitive := (isPrimitive_smul_iff f γ).mpr hf
    have hrepr : ∀ n, f₁.reprCount n = f.reprCount n := fun n ↦ reprCount_smul ha hD γ n
    obtain ⟨b₁, hb₁⟩ := hb₁_dvd
    set D' : ℤ := f.discrim / (2 : ℤ) ^ 2
    have hD'_eq : D' = 4 * b₁ ^ 2 - f₁.a * f₁.c := by
      have hrel : f.discrim = (2 : ℤ) ^ 2 * (4 * b₁ ^ 2 - f₁.a * f₁.c) := by
        rw [← hD₁, discrim_def, _root_.discrim, hb₁]; ring
      rw [show D' = f.discrim / (2 : ℤ) ^ 2 from rfl, hrel, Int.mul_ediv_cancel_left _ (by decide)]
    have hD'_neg : D' < 0 := by
      have hmul : (2 : ℤ) ^ 2 * D' = f.discrim := by
        simpa [D'] using Int.mul_ediv_cancel' hp2
      linarith
    rcases hD' with hD'0 | hD'1
    · have h4c : (4 : ℤ) ∣ f₁.c := by
        have h4ac : (4 : ℤ) ∣ f₁.a * f₁.c := by
          have : f₁.a * f₁.c = 4 * b₁ ^ 2 - D' := by linarith
          rw [this]; exact dvd_sub ⟨b₁ ^ 2, by ring⟩ (Int.dvd_of_emod_eq_zero hD'0)
        have hcop4 : IsCoprime (4 : ℤ) f₁.a := by
          simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using
            (Int.prime_two.coprime_iff_not_dvd.mpr ha₁_ndvd).pow_left (m := 2)
        exact hcop4.dvd_of_dvd_mul_left h4ac
      obtain ⟨c₁, hc₁⟩ := h4c
      let g : BinaryQuadraticForm ℤ := ⟨f₁.a, 2 * b₁, c₁⟩
      have hga : 0 < g.a := ha₁
      have hgD : g.discrim = D' := by
        rw [hD'_eq, discrim_def, _root_.discrim]; dsimp only [g]; rw [hc₁]; ring
      have hgD_neg : g.discrim < 0 := hgD.symm ▸ hD'_neg
      have hgprim : g.IsPrimitive := by
        rw [isPrimitive_iff]
        have hdvd : g.content ∣ f₁.content := (dvd_content_iff _ _).mpr ⟨g.content_dvd_a, by
          rw [hb₁, show (4 : ℤ) * b₁ = 2 * (2 * b₁) by ring]
          exact dvd_mul_of_dvd_right g.content_dvd_b 2,
          hc₁ ▸ dvd_mul_of_dvd_right g.content_dvd_c 4⟩
        exact Nat.dvd_one.mp (f₁.isPrimitive_iff.mp hf₁ ▸ hdvd)
      have heval_eq : ∀ u v : ℤ, f₁.eval (2 * u) v = 4 * g.eval u v := fun u v ↦ by
        rw [eval_def, eval_def]; dsimp only [g]; rw [hb₁, hc₁]; ring
      have h2dvd_x : ∀ x y : ℤ, (2 : ℤ) ∣ f₁.eval x y → (2 : ℤ) ∣ x := fun x y h ↦ by
        have h2ax2 : (2 : ℤ) ∣ f₁.a * x ^ 2 := by
          have hrel : f₁.a * x ^ 2 = f₁.eval x y - 4 * b₁ * x * y - 4 * c₁ * y ^ 2 := by
            rw [eval_def, hb₁, hc₁]; ring
          rw [hrel]
          exact dvd_sub (dvd_sub h ⟨2 * b₁ * x * y, by ring⟩) ⟨2 * c₁ * y ^ 2, by ring⟩
        exact Int.prime_two.dvd_of_dvd_pow
          ((Int.prime_two.dvd_or_dvd h2ax2).elim (fun h' ↦ (ha₁_ndvd h').elim) id)
      refine ⟨g, hga, hgD, hgprim, fun m hm ↦ ?_, fun m ↦ ?_⟩
      · rw [← hrepr, reprCount_eq_zero_iff_of_posDef ha₁ hD₁_neg]
        intro x y hxy
        obtain ⟨u, rfl⟩ := h2dvd_x x y ⟨(m : ℤ), by simpa [Nat.cast_mul] using hxy⟩
        have h4g : 4 * g.eval u y = 2 * (m : ℤ) := by rw [← heval_eq u y, hxy]; push_cast; ring
        exact hm (Int.natCast_dvd_natCast.mp ⟨g.eval u y, by push_cast; linarith⟩)
      · rw [← hrepr, reprCount_def, reprCount_def]
        symm
        refine Finset.card_bij (fun (v : ℤ × ℤ) _ ↦ (2 * v.1, v.2)) ?_ ?_ ?_
        · intro v hv
          rw [mem_reprShell_iff_of_posDef ha₁ hD₁_neg]
          rw [heval_eq, (mem_reprShell_iff_of_posDef hga hgD_neg).mp hv]; push_cast; ring
        · intro v₁ _ v₂ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) heq.2
        · intro w hw
          have hfw := (mem_reprShell_iff_of_posDef ha₁ hD₁_neg).mp hw
          obtain ⟨u, hu⟩ := h2dvd_x w.1 w.2 ⟨2 * (m : ℤ), by rw [hfw]; push_cast; ring⟩
          refine ⟨(u, w.2), ?_, Prod.ext hu.symm rfl⟩
          rw [mem_reprShell_iff_of_posDef hga hgD_neg]
          have h4g : 4 * g.eval u w.2 = 4 * (m : ℤ) := by
            rw [← heval_eq u w.2, ← hu, hfw]; push_cast; ring
          dsimp only; omega
    · have h4sum : (4 : ℤ) ∣ f₁.a + 4 * b₁ + f₁.c := by
        have hmod : (f₁.a * f₁.c) % 4 = 3 := by omega
        have hmod' : (f₁.a % 4 * (f₁.c % 4)) % 4 = 3 := by rw [← Int.mul_emod, hmod]
        have h4ac : (4 : ℤ) ∣ f₁.a + f₁.c := by
          rcases (show f₁.a % 4 = 1 ∨ f₁.a % 4 = 3 by omega) with ha1 | ha3
          · rw [ha1] at hmod'; omega
          · rw [ha3] at hmod'; omega
        obtain ⟨t, ht⟩ := h4ac
        exact ⟨t + b₁, by linarith⟩
      obtain ⟨c₁, hc₁⟩ := h4sum
      have hc₁_odd : ¬ (2 : ℤ) ∣ f₁.c := by omega
      let g : BinaryQuadraticForm ℤ := ⟨f₁.a, f₁.a + 2 * b₁, c₁⟩
      have hga : 0 < g.a := ha₁
      have hgD : g.discrim = D' := by
        rw [hD'_eq, discrim_def, _root_.discrim]; dsimp only [g]
        linear_combination f₁.a * hc₁
      have hgD_neg : g.discrim < 0 := hgD.symm ▸ hD'_neg
      have hgprim : g.IsPrimitive := by
        rw [isPrimitive_iff]
        have hda : (g.content : ℤ) ∣ f₁.a := g.content_dvd_a
        have hdb0 : (g.content : ℤ) ∣ 2 * b₁ := by
          have : 2 * b₁ = (f₁.a + 2 * b₁) - f₁.a := by ring
          rw [this]; exact dvd_sub g.content_dvd_b hda
        have hdb : (g.content : ℤ) ∣ f₁.b := by
          rw [hb₁, show (4 : ℤ) * b₁ = 2 * (2 * b₁) by ring]
          exact dvd_mul_of_dvd_right hdb0 2
        have hdc : (g.content : ℤ) ∣ f₁.c := by
          have : f₁.c = 4 * c₁ - f₁.a - 4 * b₁ := by linarith
          rw [this]
          exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right g.content_dvd_c 4) hda) (hb₁ ▸ hdb)
        have hdvd : g.content ∣ f₁.content := (dvd_content_iff _ _).mpr ⟨hda, hdb, hdc⟩
        exact Nat.dvd_one.mp (f₁.isPrimitive_iff.mp hf₁ ▸ hdvd)
      have heval_eq : ∀ u v : ℤ, f₁.eval (2 * u + v) v = 4 * g.eval u v := fun u v ↦ by
        rw [eval_def, eval_def]; dsimp only [g]; rw [hb₁]; linear_combination v ^ 2 * hc₁
      have h2dvd_sub : ∀ x y : ℤ, (2 : ℤ) ∣ f₁.eval x y → (2 : ℤ) ∣ x - y := fun x y h ↦ by
        rw [eval_def, hb₁] at h
        obtain ⟨ta, hta⟩ : (2 : ℤ) ∣ f₁.a - 1 := by omega
        obtain ⟨tc, htc⟩ : (2 : ℤ) ∣ f₁.c - 1 := by omega
        obtain ⟨m, hm⟩ := h
        have h2xy : (2 : ℤ) ∣ x ^ 2 + y ^ 2 :=
          ⟨m - ta * x ^ 2 - 2 * b₁ * x * y - tc * y ^ 2, by
            linear_combination hm - x ^ 2 * hta - y ^ 2 * htc⟩
        have h2sq : (2 : ℤ) ∣ (x - y) ^ 2 := by
          rw [show (x - y) ^ 2 = (x ^ 2 + y ^ 2) - 2 * x * y by ring]
          exact dvd_sub h2xy ⟨x * y, by ring⟩
        exact Int.prime_two.dvd_of_dvd_pow h2sq
      refine ⟨g, hga, hgD, hgprim, fun m hm ↦ ?_, fun m ↦ ?_⟩
      · rw [← hrepr, reprCount_eq_zero_iff_of_posDef ha₁ hD₁_neg]
        intro x y hxy
        obtain ⟨u, hu⟩ := h2dvd_sub x y ⟨(m : ℤ), by simpa [Nat.cast_mul] using hxy⟩
        have hx : x = 2 * u + y := by linarith
        have h4g : 4 * g.eval u y = 2 * (m : ℤ) := by
          rw [← heval_eq u y, ← hx, hxy]; push_cast; ring
        exact hm (Int.natCast_dvd_natCast.mp ⟨g.eval u y, by push_cast; linarith⟩)
      · rw [← hrepr, reprCount_def, reprCount_def]
        symm
        refine Finset.card_bij (fun (v : ℤ × ℤ) _ ↦ (2 * v.1 + v.2, v.2)) ?_ ?_ ?_
        · intro v hv
          rw [mem_reprShell_iff_of_posDef ha₁ hD₁_neg]
          rw [heval_eq, (mem_reprShell_iff_of_posDef hga hgD_neg).mp hv]; push_cast; ring
        · intro v₁ _ v₂ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) heq.2
        · intro w hw
          have hfw := (mem_reprShell_iff_of_posDef ha₁ hD₁_neg).mp hw
          obtain ⟨u, hu⟩ := h2dvd_sub w.1 w.2 ⟨2 * (m : ℤ), by rw [hfw]; push_cast; ring⟩
          have hw1 : w.1 = 2 * u + w.2 := by linarith
          refine ⟨(u, w.2), ?_, Prod.ext hw1.symm rfl⟩
          rw [mem_reprShell_iff_of_posDef hga hgD_neg]
          have h4g : 4 * g.eval u w.2 = 4 * (m : ℤ) := by
            rw [← heval_eq u w.2, ← hw1, hfw]; push_cast; ring
          dsimp only; omega
  · obtain ⟨γ, ha₁_ndvd, hb₁_dvd, hc₁_dvd⟩ := exists_smul_reduced_odd hf hp hp2_eq hp2
    set f₁ := γ • f
    have ha₁ : 0 < f₁.a := posDef_smul_a_pos ha hD γ
    have hD₁ : f₁.discrim = f.discrim := discrim_smul γ f
    have hD₁_neg : f₁.discrim < 0 := hD₁.symm ▸ hD
    have hf₁ : f₁.IsPrimitive := (isPrimitive_smul_iff f γ).mpr hf
    have hrepr : ∀ n, f₁.reprCount n = f.reprCount n := fun n ↦ reprCount_smul ha hD γ n
    obtain ⟨b₁, hb₁⟩ := hb₁_dvd
    obtain ⟨c₁, hc₁⟩ := hc₁_dvd
    let g : BinaryQuadraticForm ℤ := ⟨f₁.a, b₁, c₁⟩
    have hga : 0 < g.a := ha₁
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
    have hgD_mul : (p : ℤ) ^ 2 * g.discrim = f.discrim := by
      rw [← hD₁, discrim_def, discrim_def, _root_.discrim, _root_.discrim]
      dsimp only [g]; rw [hb₁, hc₁]; ring
    have hgD : g.discrim = f.discrim / (p : ℤ) ^ 2 := by
      rw [← hgD_mul, Int.mul_ediv_cancel_left _ hp2_ne]
    have hgD_neg : g.discrim < 0 := by
      have : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      nlinarith
    have hgprim : g.IsPrimitive := by
      rw [isPrimitive_iff]
      have hdvd : g.content ∣ f₁.content := (dvd_content_iff _ _).mpr ⟨g.content_dvd_a,
        hb₁ ▸ dvd_mul_of_dvd_right g.content_dvd_b (p : ℤ),
        hc₁ ▸ dvd_mul_of_dvd_right g.content_dvd_c ((p : ℤ) ^ 2)⟩
      exact Nat.dvd_one.mp (f₁.isPrimitive_iff.mp hf₁ ▸ hdvd)
    have heval_eq : ∀ u v : ℤ, f₁.eval ((p : ℤ) * u) v = (p : ℤ) ^ 2 * g.eval u v := fun u v ↦ by
      rw [eval_def, eval_def]; dsimp only [g]; rw [hb₁, hc₁]; ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpdvd_x : ∀ x y : ℤ, (p : ℤ) ∣ f₁.eval x y → (p : ℤ) ∣ x := fun x y h ↦ by
      have hpax2 : (p : ℤ) ∣ f₁.a * x ^ 2 := by
        have hrel : f₁.a * x ^ 2 = f₁.eval x y - (p : ℤ) * b₁ * x * y -
            (p : ℤ) ^ 2 * c₁ * y ^ 2 := by rw [eval_def, hb₁, hc₁]; ring
        rw [hrel]
        exact dvd_sub (dvd_sub h ⟨b₁ * x * y, by ring⟩) ⟨(p : ℤ) * c₁ * y ^ 2, by ring⟩
      exact hp_int.dvd_of_dvd_pow
        ((hp_int.dvd_or_dvd hpax2).elim (fun h' ↦ (ha₁_ndvd h').elim) id)
    refine ⟨g, hga, hgD, hgprim, fun m hm ↦ ?_, fun m ↦ ?_⟩
    · rw [← hrepr, reprCount_eq_zero_iff_of_posDef ha₁ hD₁_neg]
      intro x y hxy
      obtain ⟨u, rfl⟩ := hpdvd_x x y ⟨(m : ℤ), by simpa [Nat.cast_mul] using hxy⟩
      have hpg : (p : ℤ) ^ 2 * g.eval u y = (p : ℤ) * (m : ℤ) := by
        rw [← heval_eq u y, hxy]; push_cast; ring
      exact hm (Int.natCast_dvd_natCast.mp ⟨g.eval u y, mul_left_cancel₀ hp_ne (by linarith)⟩)
    · rw [← hrepr, reprCount_def, reprCount_def]
      symm
      refine Finset.card_bij (fun (v : ℤ × ℤ) _ ↦ ((p : ℤ) * v.1, v.2)) ?_ ?_ ?_
      · intro v hv
        rw [mem_reprShell_iff_of_posDef ha₁ hD₁_neg]
        rw [heval_eq, (mem_reprShell_iff_of_posDef hga hgD_neg).mp hv]; push_cast; ring
      · intro v₁ _ v₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (mul_left_cancel₀ hp_ne heq.1) heq.2
      · intro w hw
        have hfw := (mem_reprShell_iff_of_posDef ha₁ hD₁_neg).mp hw
        obtain ⟨u, hu⟩ := hpdvd_x w.1 w.2 ⟨(p : ℤ) * (m : ℤ), by rw [hfw]; push_cast; ring⟩
        refine ⟨(u, w.2), ?_, Prod.ext hu.symm rfl⟩
        rw [mem_reprShell_iff_of_posDef hga hgD_neg]
        have hpg : (p : ℤ) ^ 2 * g.eval u w.2 = (p : ℤ) ^ 2 * (m : ℤ) := by
          rw [← heval_eq u w.2, ← hu, hfw]; push_cast; ring
        exact mul_left_cancel₀ hp2_ne hpg

private theorem card_zmod_ne_zero_smul {N : ℕ} [NeZero N] (γ : SL(2, ℤ))
    (f : BinaryQuadraticForm ℤ) :
    #{v : ZMod N × ZMod N | ((γ • f).map (Int.castRingHom (ZMod N))).eval v.1 v.2 ≠ 0} =
      #{v : ZMod N × ZMod N | (f.map (Int.castRingHom (ZMod N))).eval v.1 v.2 ≠ 0} := by
  let φ := Int.castRingHom (ZMod N)
  let γ' : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map φ γ
  have hdet : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
    have h := γ'.prop; rw [Matrix.det_fin_two] at h; exact h
  let fwd : ZMod N × ZMod N → ZMod N × ZMod N :=
    fun v ↦ (γ' 1 1 * v.1 - γ' 0 1 * v.2, -γ' 1 0 * v.1 + γ' 0 0 * v.2)
  let bwd : ZMod N × ZMod N → ZMod N × ZMod N :=
    fun w ↦ (γ' 0 0 * w.1 + γ' 0 1 * w.2, γ' 1 0 * w.1 + γ' 1 1 * w.2)
  have hleft : ∀ v, bwd (fwd v) = v := fun v ↦ Prod.ext
    (by dsimp only [fwd, bwd]; linear_combination v.1 * hdet)
    (by dsimp only [fwd, bwd]; linear_combination v.2 * hdet)
  have hright : ∀ w, fwd (bwd w) = w := fun w ↦ Prod.ext
    (by dsimp only [fwd, bwd]; linear_combination w.1 * hdet)
    (by dsimp only [fwd, bwd]; linear_combination w.2 * hdet)
  have heval : ∀ v : ZMod N × ZMod N,
      ((γ • f).map φ).eval v.1 v.2 = (f.map φ).eval (fwd v).1 (fwd v).2 := fun v ↦ by
    rw [← smul_map φ γ f, eval_smul]
  refine Finset.card_nbij' fwd bwd ?_ ?_ (fun v _ ↦ hleft v) (fun w _ ↦ hright w)
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
    rwa [← heval v]
  · intro w hw
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    rw [heval (bwd w), hright w]; exact hw

private theorem zmod_two_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

private theorem card_zmod_two_sq_ne_zero :
    #{v : ZMod 2 × ZMod 2 | v.1 ^ 2 ≠ 0} = 2 * (2 - 1) := by decide

private theorem card_zmod_two_sq_add_sq_ne_zero :
    #{v : ZMod 2 × ZMod 2 | v.1 ^ 2 + v.2 ^ 2 ≠ 0} = 2 * (2 - 1) := by decide

/-- For a primitive integral binary quadratic form `f` and a prime `p` dividing its conductor
(meaning `p ^ 2 ∣ f.discrim` and `(f.discrim / p ^ 2) % 4 ∈ {0, 1}`), the number of pairs
`(x, y) ∈ (ZMod p)²` with `f(x, y) ≠ 0` is `p * (p - 1)`. -/
theorem card_zmod_not_dvd_eval_of_dvd_conductor {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : (p : ℤ) ^ 2 ∣ f.discrim)
    (hD' : (f.discrim / (p : ℤ) ^ 2) % 4 = 0 ∨ (f.discrim / (p : ℤ) ^ 2) % 4 = 1) :
    #{v : ZMod p × ZMod p | (f.map (Int.castRingHom (ZMod p))).eval v.1 v.2 ≠ 0} =
      p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    obtain ⟨γ, ha₁_ndvd, hb₁_dvd⟩ := exists_smul_reduced_two hf (by simpa using hp2)
    rw [← card_zmod_ne_zero_smul γ f]
    set f₁ := γ • f
    have hD₁ : f₁.discrim = f.discrim := discrim_smul γ f
    obtain ⟨b₁, hb₁⟩ := hb₁_dvd
    have ha_mod : (f₁.a : ZMod 2) = 1 :=
      zmod_two_eq_one_of_ne_zero _ fun h ↦
        ha₁_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd f₁.a 2).mp h)
    have hb_mod : (f₁.b : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f₁.b 2).mpr ⟨2 * b₁, by push_cast; linarith⟩
    have hD'_eq : f.discrim / (2 : ℤ) ^ 2 = 4 * b₁ ^ 2 - f₁.a * f₁.c := by
      have hrel : f.discrim = (2 : ℤ) ^ 2 * (4 * b₁ ^ 2 - f₁.a * f₁.c) := by
        rw [← hD₁, discrim_def, _root_.discrim, hb₁]; ring
      rw [hrel, Int.mul_ediv_cancel_left _ (by decide)]
    rcases hD' with hD'0 | hD'1
    · push_cast at hD'0
      have h2ac : (2 : ℤ) ∣ f₁.a * f₁.c := by
        have hsub : f₁.a * f₁.c = 4 * b₁ ^ 2 - f.discrim / (2 : ℤ) ^ 2 := by linarith
        rw [hsub]
        exact dvd_sub ⟨2 * b₁ ^ 2, by ring⟩
          (dvd_trans (by decide : (2 : ℤ) ∣ 4) (Int.dvd_of_emod_eq_zero hD'0))
      have h2c : (2 : ℤ) ∣ f₁.c :=
        (Int.prime_two.dvd_or_dvd h2ac).elim (fun h ↦ (ha₁_ndvd h).elim) id
      have hc_mod : (f₁.c : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd f₁.c 2).mpr (by exact_mod_cast h2c)
      have hset : ({v : ZMod 2 × ZMod 2 |
          (f₁.map (Int.castRingHom (ZMod 2))).eval v.1 v.2 ≠ 0} : Finset (ZMod 2 × ZMod 2)) =
          ({v : ZMod 2 × ZMod 2 | v.1 ^ 2 ≠ 0} : Finset (ZMod 2 × ZMod 2)) := by
        ext v; simp [eval_def, map_a, map_b, map_c, ha_mod, hb_mod, hc_mod]
      rw [hset]; exact card_zmod_two_sq_ne_zero
    · push_cast at hD'1
      have hc_mod : (f₁.c : ZMod 2) = 1 := by
        refine zmod_two_eq_one_of_ne_zero _ fun h ↦ ?_
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd f₁.c 2).mp h
        have heven : f.discrim / (2 : ℤ) ^ 2 = 2 * (2 * b₁ ^ 2 - f₁.a * k) := by
          rw [hD'_eq, hk]; push_cast; ring
        omega
      have hset : ({v : ZMod 2 × ZMod 2 |
          (f₁.map (Int.castRingHom (ZMod 2))).eval v.1 v.2 ≠ 0} : Finset (ZMod 2 × ZMod 2)) =
          ({v : ZMod 2 × ZMod 2 | v.1 ^ 2 + v.2 ^ 2 ≠ 0} : Finset (ZMod 2 × ZMod 2)) := by
        ext v; simp [eval_def, map_a, map_b, map_c, ha_mod, hb_mod, hc_mod]
      rw [hset]; exact card_zmod_two_sq_add_sq_ne_zero
  · obtain ⟨γ, ha₁_ndvd, hb₁_dvd, hc₁_dvd⟩ := exists_smul_reduced_odd hf hp hp2_eq hp2
    rw [← card_zmod_ne_zero_smul γ f]
    set f₁ := γ • f
    have ha_ne : (f₁.a : ZMod p) ≠ 0 := fun h ↦
      ha₁_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd f₁.a p).mp h)
    have hb_eq : (f₁.b : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f₁.b p).mpr hb₁_dvd
    have hc_eq : (f₁.c : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f₁.c p).mpr
        (dvd_trans (dvd_pow_self _ (by decide)) hc₁_dvd)
    have hset : ({v : ZMod p × ZMod p |
        (f₁.map (Int.castRingHom (ZMod p))).eval v.1 v.2 ≠ 0} : Finset (ZMod p × ZMod p)) =
        ({u : ZMod p | u ≠ 0} : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      rw [eval_def, map_a, map_b, map_c]
      simp only [Int.coe_castRingHom, hb_eq, hc_eq, zero_mul, add_zero]
      simp [ha_ne]
    rw [hset, card_product, card_univ, ZMod.card p]
    have hcard_nz : #{u : ZMod p | u ≠ 0} = p - 1 := by
      have hsub : ({u : ZMod p | u ≠ 0} : Finset (ZMod p)) = Finset.univ.erase (0 : ZMod p) := by
        ext u; simp
      rw [hsub, card_erase_of_mem (mem_univ _), card_univ, ZMod.card p]
    rw [hcard_nz, mul_comm]

private theorem natAbs_coprime_iff_isUnit_zmod (z : ℤ) (M : ℕ) :
    Nat.Coprime z.natAbs M ↔ IsUnit (z : ZMod M) := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast,
      show IsUnit (-(z.natAbs : ZMod M)) ↔ IsUnit (z.natAbs : ZMod M) from
        ⟨fun hu ↦ by simpa using hu.neg, fun hu ↦ hu.neg⟩,
      ZMod.isUnit_iff_coprime]

private noncomputable def zmodUnitCard (M : ℕ) [NeZero M] (f : BinaryQuadraticForm ℤ) : ℕ :=
  @Finset.card _ (@Finset.filter _
    (fun v : ZMod M × ZMod M ↦ IsUnit ((f.map (Int.castRingHom (ZMod M))).eval v.1 v.2))
    (Classical.decPred _) Finset.univ)

private theorem zmodUnitCard_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
    (f : BinaryQuadraticForm ℤ) : zmodUnitCard a f = zmodUnitCard b f := by
  subst h; congr

private theorem zmodUnitCard_mul {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : Nat.Coprime a b) (f : BinaryQuadraticForm ℤ) :
    zmodUnitCard (a * b) f = zmodUnitCard a f * zmodUnitCard b f := by
  dsimp only [zmodUnitCard]
  rw [← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  let fwd : ZMod (a * b) × ZMod (a * b) → (ZMod a × ZMod a) × (ZMod b × ZMod b) :=
    fun v ↦ (((e v.1).1, (e v.2).1), ((e v.1).2, (e v.2).2))
  let bwd : (ZMod a × ZMod a) × (ZMod b × ZMod b) → ZMod (a * b) × ZMod (a * b) :=
    fun q ↦ (e.symm (q.1.1, q.2.1), e.symm (q.1.2, q.2.2))
  have he_eval : ∀ v : ZMod (a * b) × ZMod (a * b),
      e ((f.map (Int.castRingHom (ZMod (a * b)))).eval v.1 v.2) =
        ((f.map (Int.castRingHom (ZMod a))).eval (e v.1).1 (e v.2).1,
         (f.map (Int.castRingHom (ZMod b))).eval (e v.1).2 (e v.2).2) := fun v ↦ by
    simp only [eval_def, map_a, map_b, map_c, Int.coe_castRingHom, map_add, map_mul, map_pow,
      map_intCast]
    ext <;> simp
  have he_unit : ∀ x : ZMod (a * b), IsUnit x ↔ IsUnit (e x) := fun x ↦
    ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa using h.map e.symm.toRingHom⟩
  have hunit_iff : ∀ v : ZMod (a * b) × ZMod (a * b),
      IsUnit ((f.map (Int.castRingHom (ZMod (a * b)))).eval v.1 v.2) ↔
        IsUnit ((f.map (Int.castRingHom (ZMod a))).eval (e v.1).1 (e v.2).1) ∧
          IsUnit ((f.map (Int.castRingHom (ZMod b))).eval (e v.1).2 (e v.2).2) := fun v ↦ by
    rw [he_unit, he_eval v, Prod.isUnit_iff]
  refine Finset.card_nbij' fwd bwd ?_ ?_
    (fun v _ ↦ Prod.ext (by simp [fwd, bwd]) (by simp [fwd, bwd]))
    (fun q _ ↦ Prod.ext (by simp [fwd, bwd]) (by simp [fwd, bwd]))
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hv ⊢
    exact (hunit_iff v).mp hv
  · intro q hq
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hq ⊢
    rw [hunit_iff (bwd q)]
    simpa [bwd] using hq

private theorem card_zmod_coprime_eq_zmodUnitCard {M : ℕ} [NeZero M] (f : BinaryQuadraticForm ℤ) :
    #{v : ZMod M × ZMod M | Nat.Coprime (f.eval v.1.val v.2.val).natAbs M} =
      zmodUnitCard M f := by
  dsimp only [zmodUnitCard]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  rw [natAbs_coprime_iff_isUnit_zmod]
  have hev : ((f.eval (v.1.val : ℤ) (v.2.val : ℤ) : ℤ) : ZMod M) =
      (f.map (Int.castRingHom (ZMod M))).eval v.1 v.2 := by
    have h := f.eval_map (Int.castRingHom (ZMod M)) (v.1.val : ℤ) (v.2.val : ℤ)
    simpa [ZMod.natCast_zmod_val] using h.symm
  rw [hev]

/-- For a primitive integral binary quadratic form `f` and a squarefree positive integer `M` every
prime factor of which divides the conductor of `f.discrim`, the number of pairs
`(x, y) ∈ (ZMod M)²` with `f(x, y)` coprime to `M` equals `∏ p ∈ M.primeFactors, p * (p - 1)`. -/
theorem card_zmod_coprime_eval_of_dvd_conductor {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    {M : ℕ} [NeZero M] (hM : Squarefree M)
    (hcond : ∀ p ∈ M.primeFactors,
      (p : ℤ) ^ 2 ∣ f.discrim ∧
        ((f.discrim / (p : ℤ) ^ 2) % 4 = 0 ∨ (f.discrim / (p : ℤ) ^ 2) % 4 = 1)) :
    #{v : ZMod M × ZMod M | Nat.Coprime (f.eval v.1.val v.2.val).natAbs M} =
      ∏ p ∈ M.primeFactors, p * (p - 1) := by
  rw [card_zmod_coprime_eq_zmodUnitCard]
  suffices ∀ (N : ℕ) [NeZero N], Squarefree N →
      (∀ p ∈ N.primeFactors,
        (p : ℤ) ^ 2 ∣ f.discrim ∧
          ((f.discrim / (p : ℤ) ^ 2) % 4 = 0 ∨ (f.discrim / (p : ℤ) ^ 2) % 4 = 1)) →
      zmodUnitCard N f = ∏ p ∈ N.primeFactors, p * (p - 1) from this M hM hcond
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 1 with rfl | hN1
    · intro _ _ _
      dsimp only [zmodUnitCard]
      have huniv : @Finset.filter _
          (fun v : ZMod 1 × ZMod 1 ↦ IsUnit ((f.map (Int.castRingHom (ZMod 1))).eval v.1 v.2))
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext v
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact isUnit_of_subsingleton _
      rw [huniv, card_univ, Fintype.card_prod, ZMod.card 1]
      simp
    · intro hNne hN hcondN
      set p := N.minFac
      have hN0 : N ≠ 0 := NeZero.ne N
      have hp : p.Prime := Nat.minFac_prime hN1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      set K := N / p
      have hN_eq : p * K = N := Nat.mul_div_cancel' hp_dvd
      have hK0 : K ≠ 0 := fun h ↦ hN0 (by rw [← hN_eq, h, mul_zero])
      have hp_ndvd_K : ¬ p ∣ K := fun h ↦ by
        obtain ⟨t, ht⟩ := h
        exact hp.not_isUnit (hN p ⟨t, by rw [← hN_eq, ht]; ring⟩)
      have hcop : Nat.Coprime p K := hp.coprime_iff_not_dvd.mpr hp_ndvd_K
      have hK_sqf : Squarefree K := hN.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have hK_lt : K < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hp.one_lt
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero K := ⟨hK0⟩
      have : NeZero (p * K) := ⟨mul_ne_zero hp.ne_zero hK0⟩
      have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hN0⟩
      have hK_sub : K.primeFactors ⊆ N.primeFactors :=
        Nat.primeFactors_mono (Nat.div_dvd_of_dvd hp_dvd) hN0
      have hpf : N.primeFactors = insert p K.primeFactors := by
        rw [← hN_eq, hcop.primeFactors_mul, hp.primeFactors]
        ext q; simp
      have hp_not_K : p ∉ K.primeFactors := fun h ↦ hp_ndvd_K (Nat.dvd_of_mem_primeFactors h)
      rw [zmodUnitCard_congr hN_eq.symm f, zmodUnitCard_mul hcop f]
      have hIH := ih K hK_lt hK_sqf (fun q hq ↦ hcondN q (hK_sub hq))
      have hp_card : zmodUnitCard p f = p * (p - 1) := by
        have : Fact p.Prime := ⟨hp⟩
        rw [← card_zmod_not_dvd_eval_of_dvd_conductor hf hp
          (hcondN p hp_mem).1 (hcondN p hp_mem).2]
        dsimp only [zmodUnitCard]
        congr 1
        ext v
        simp [isUnit_iff_ne_zero]
      rw [hp_card, hIH, hpf, Finset.prod_insert hp_not_K]

end TauCeti.BinaryQuadraticForm
