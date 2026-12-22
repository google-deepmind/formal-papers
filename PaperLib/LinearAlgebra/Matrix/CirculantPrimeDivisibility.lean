/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Sburlati's Prime-Divisibility Criterion for Prime-Order Circulant Determinants

This module formalizes Sburlati's prime-divisibility theorem for determinants of prime-order
integer row-circulant matrices (G. Sburlati, "On prime factors of determinants of circulant
matrices", *Linear Algebra Appl.* **432** (2010), 100–106) under standard Lean axioms.

When $n$ and $p$ are distinct primes such that the residue class $p \bmod n$ generates the
multiplicative group $(\mathbb{Z}/n\mathbb{Z})^\times$, the $n$-th cyclotomic polynomial
$\Phi_n(X) = \sum_{j=0}^{n-1} X^j$ is irreducible over $\mathbb{F}_p$, so
$X^n - 1 = (X - 1)\Phi_n(X)$ splits into two irreducible factors over $\mathbb{F}_p$. Combining this
factorization with the coprimality singularity criterion for row-circulant matrices over
$\mathbb{F}_p$ yields:
$$p \mid \det(\mathrm{rowCirculant}\, z) \iff p \mid \sum_{i=0}^{n-1} z_i \ \text{or}\
\forall i, j,\, z_i \equiv z_j \pmod p.$$

## Main declarations

1. **Primitive root generation modulo `n`**:
   - `Nat.GeneratesUnitsMod`: predicate asserting that `(p : ZMod n)` lifts to a generator of
     `(ZMod n)ˣ`.
   - `Nat.generatesUnitsMod_iff`: `@[simp, grind =]` characterization of `Nat.GeneratesUnitsMod`.
   - `Nat.generatesUnitsMod_iff_orderOf_eq_totient`: equivalence with `orderOf = Nat.totient n`
     when `Nat.Coprime p n` and `n ≠ 0`.
2. **Prime divisibility criteria for integer row-circulant determinants**:
   - `Matrix.det_rowCirculant_dvd_prime_iff_not_isCoprime`: divisibility of
     `(rowCirculant x).det` by a prime `p` via non-coprimality of the reduced representer
     polynomial and `X ^ n - 1` over `ZMod p`.
   - `Matrix.det_rowCirculant_dvd_prime_iff_common_root`: divisibility by a prime `p ∤ n` via
     a common `n`-th root of unity in `AlgebraicClosure (ZMod p)`.
   - `Matrix.prime_dvd_det_rowCirculant_iff`: Sburlati's prime-divisibility theorem for distinct
     primes `n, p` with `Nat.GeneratesUnitsMod p n`.
   - `Matrix.prime_not_dvd_det_rowCirculant_iff`: contrapositive non-divisibility criterion.
   - `Matrix.sburlati_rowCirculant_fin3_mod5_witness`: concrete non-vacuity witness for `n = 3`,
     `p = 5`, and `z = (2, 32, 8)`.

## References

* Benjamin Bairrington, *Bonded Trajectories of the $3x+\gamma$ Problem*, arXiv:2310.07071
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Nat

/-- Predicate asserting that the residue class $p \bmod n$ lifts to a unit in
$(\mathbb{Z}/n\mathbb{Z})^\times$ generating the entire multiplicative group. -/
def GeneratesUnitsMod (p n : ℕ) : Prop :=
  ∃ u : (ZMod n)ˣ, (u : ZMod n) = (p : ZMod n) ∧ Subgroup.zpowers u = ⊤

/-- Characterization of `Nat.GeneratesUnitsMod p n` in terms of a unit generator of `(ZMod n)ˣ`. -/
@[simp, grind =]
theorem generatesUnitsMod_iff (p n : ℕ) :
    GeneratesUnitsMod p n ↔
      ∃ u : (ZMod n)ˣ, (u : ZMod n) = (p : ZMod n) ∧ Subgroup.zpowers u = ⊤ := by
  rfl

/-- When $\gcd(p, n) = 1$ and $n \ne 0$, `Nat.GeneratesUnitsMod p n` holds if and only if the
multiplicative order of `ZMod.unitOfCoprime p hcop` in $(\mathbb{Z}/n\mathbb{Z})^\times$ equals
$\varphi(n)$. -/
theorem generatesUnitsMod_iff_orderOf_eq_totient {p n : ℕ} [NeZero n] (hcop : Nat.Coprime p n) :
    GeneratesUnitsMod p n ↔ orderOf (ZMod.unitOfCoprime p hcop) = Nat.totient n := by
  rw [generatesUnitsMod_iff]
  set u₀ : (ZMod n)ˣ := ZMod.unitOfCoprime p hcop
  have hcard : Nat.card (ZMod n)ˣ = Nat.totient n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  refine ⟨?_, fun hord ↦ ⟨u₀, ZMod.coe_unitOfCoprime p hcop, ?_⟩⟩
  · rintro ⟨u, hu_coe, hu_top⟩
    have hu_eq : u = u₀ := Units.ext (hu_coe.trans (ZMod.coe_unitOfCoprime p hcop).symm)
    rw [← hu_eq, ← hcard]
    exact orderOf_eq_card_of_zpowers_eq_top hu_top
  · apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard]

end Nat

namespace Matrix

private lemma intCast_det_rowCirculant_zmod (n p : ℕ) (x : Fin n → ℤ) :
    ((rowCirculant x).det : ZMod p) =
      (rowCirculant (fun i ↦ (x i : ZMod p))).det := by
  simpa [map_rowCirculant] using (Int.castRingHom (ZMod p)).map_det (rowCirculant x)

/-- For $n > 0$, a prime $p$, and $x : \mathrm{Fin}\, n \to \mathbb{Z}$, $p$ divides
$\det(\mathrm{rowCirculant}\, x)$ if and only if the reduced representer polynomial over
$\mathbb{Z}/p\mathbb{Z}$ is not coprime to $X^n - 1$. -/
theorem det_rowCirculant_dvd_prime_iff_not_isCoprime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (x : Fin n → ℤ) :
    (p : ℤ) ∣ (rowCirculant x).det ↔
      ¬ IsCoprime (circulantPoly (fun i ↦ (x i : ZMod p))) (Polynomial.X ^ n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_det_rowCirculant_zmod]
  exact det_rowCirculant_eq_zero_iff_not_isCoprime (fun i ↦ (x i : ZMod p))

/-- For $n > 0$ and a prime $p \nmid n$, $p$ divides $\det(\mathrm{rowCirculant}\, x)$ for
$x : \mathrm{Fin}\, n \to \mathbb{Z}$ if and only if the reduced representer polynomial and
$X^n - 1$ share a common root in $\overline{\mathbb{F}}_p$. -/
theorem det_rowCirculant_dvd_prime_iff_common_root {n p : ℕ} (hn : 0 < n) [Fact p.Prime]
    (hpn : ¬ p ∣ n) (x : Fin n → ℤ) :
    (p : ℤ) ∣ (rowCirculant x).det ↔
      ∃ ζ : AlgebraicClosure (ZMod p),
        ζ ^ n = 1 ∧
          Polynomial.aeval ζ (circulantPoly (fun i ↦ (x i : ZMod p))) = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : ZMod p) := ⟨by rwa [ne_eq, ZMod.natCast_eq_zero_iff]⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_det_rowCirculant_zmod,
    det_rowCirculant_eq_zero_iff_exists_isPrimitiveRoot_algebraicClosure
      (fun i ↦ (x i : ZMod p))]
  refine ⟨fun ⟨d, hd, ζ, hζ, haeval⟩ ↦ ?_, fun ⟨ζ, hζ_pow, haeval⟩ ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_divisors hd
    exact ⟨ζ, by rw [pow_mul, hζ.pow_eq_one, one_pow], haeval⟩
  · exact ⟨orderOf ζ, Nat.mem_divisors.mpr ⟨orderOf_dvd_iff_pow_eq_one.mpr hζ_pow, hn.ne'⟩,
      ζ, IsPrimitiveRoot.orderOf ζ, haeval⟩

/-- **Sburlati's prime-divisibility theorem**: if $n$ and $p$ are distinct primes such that
$p \bmod n$ generates $(\mathbb{Z}/n\mathbb{Z})^\times$, then for any integer vector
$z : \mathrm{Fin}\, n \to \mathbb{Z}$, $p \mid \det(\mathrm{rowCirculant}\, z)$ if and only if
either $p \mid \sum_{i=0}^{n-1} z_i$ or $z_i \equiv z_j \pmod p$ for all $i, j$. -/
theorem prime_dvd_det_rowCirculant_iff {n p : ℕ} (hn : n.Prime) (hp : p.Prime) (hnp : n ≠ p)
    (hgen : Nat.GeneratesUnitsMod p n) (z : Fin n → ℤ) :
    (p : ℤ) ∣ (rowCirculant z).det ↔
      ((p : ℤ) ∣ ∑ i : Fin n, z i) ∨ (∀ i j : Fin n, z i ≡ z j [ZMOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact n.Prime := ⟨hn⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  have hpn : ¬ p ∣ n := fun hdvd ↦
    ((Nat.dvd_prime hn).mp hdvd).elim hp.ne_one (fun heq ↦ hnp heq.symm)
  set zMod : Fin n → ZMod p := fun i ↦ (z i : ZMod p)
  set f : (ZMod p)[X] := circulantPoly zMod
  set Φ : (ZMod p)[X] := Polynomial.cyclotomic n (ZMod p)
  rw [det_rowCirculant_dvd_prime_iff_not_isCoprime hn.pos hp z]
  change ¬ IsCoprime f (Polynomial.X ^ n - 1) ↔ _
  have hfac : (Polynomial.X ^ n - 1 : (ZMod p)[X]) = (Polynomial.X - 1) * Φ := by
    dsimp only [Φ]
    rw [mul_comm, Polynomial.cyclotomic_prime_mul_X_sub_one (ZMod p) n]
  have hX1_irr : Irreducible (Polynomial.X - 1 : (ZMod p)[X]) := by
    simpa [map_one] using Polynomial.irreducible_X_sub_C (1 : ZMod p)
  have hΦ_irr : Irreducible Φ := ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hpn dvd_rfl
    (by
      rw [Polynomial.natDegree_cyclotomic,
        (Nat.generatesUnitsMod_iff_orderOf_eq_totient
          (hp.coprime_iff_not_dvd.mpr hpn)).mp hgen])
  rw [hfac, IsCoprime.mul_right_iff, not_and_or, isCoprime_comm, hX1_irr.coprime_iff_not_dvd,
    not_not, isCoprime_comm, hΦ_irr.coprime_iff_not_dvd, not_not]
  have hdvd_X1 : (Polynomial.X - 1 : (ZMod p)[X]) ∣ f ↔ (p : ℤ) ∣ ∑ i : Fin n, z i := by
    rw [← map_one Polynomial.C, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
      circulantPoly_eval_one,
      show ∑ i : Fin n, zMod i = ((∑ i : Fin n, z i : ℤ) : ZMod p) by
        dsimp only [zMod]; rw [Int.cast_sum],
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hΦ_eq_ones : Φ = circulantPoly (fun _ : Fin n ↦ (1 : ZMod p)) := by
    dsimp only [Φ]
    rw [Polynomial.cyclotomic_prime (ZMod p) n, circulantPoly_const_one]
  have hdvd_Φ : Φ ∣ f ↔ ∀ i j : Fin n, z i ≡ z j [ZMOD p] := by
    simp_rw [← ZMod.intCast_eq_intCast_iff]
    change Φ ∣ f ↔ ∀ i j : Fin n, zMod i = zMod j
    refine ⟨?_, fun hall ↦ ⟨Polynomial.C (zMod 0), ?_⟩⟩
    · rintro ⟨q, hq⟩
      by_cases hq0 : q = 0
      · have hz0 : zMod = 0 :=
          circulantPoly_eq_zero_iff.mp (show f = 0 by rw [hq, hq0, mul_zero])
        exact fun i j ↦ by simp [hz0]
      · have hΦ_ne : Φ ≠ 0 := (Polynomial.cyclotomic.monic n (ZMod p)).ne_zero
        have hdeg_mul : f.natDegree = n - 1 + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hΦ_ne hq0, Polynomial.natDegree_cyclotomic,
            Nat.totient_prime hn]
        have hf_lt : f.natDegree < n := natDegree_circulantPoly_lt hn.pos zMod
        have hn_pos : 0 < n := hn.pos
        have hq_C : q = Polynomial.C (q.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hcoeff : ∀ i : Fin n, zMod i = q.coeff 0 := fun i ↦ by
          have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff i.val) hq
          rw [hq_C, mul_comm, Polynomial.coeff_C_mul, hΦ_eq_ones] at hc
          simpa [f, coeff_circulantPoly, i.isLt] using hc
        exact fun i j ↦ (hcoeff i).trans (hcoeff j).symm
    · rw [mul_comm]
      ext k
      dsimp only [f]
      rw [Polynomial.coeff_C_mul, hΦ_eq_ones, coeff_circulantPoly, coeff_circulantPoly]
      split_ifs with hk
      · simpa using hall ⟨k, hk⟩ 0
      · simp
  rw [hdvd_X1, hdvd_Φ]

/-- Contrapositive form of Sburlati's prime-divisibility theorem: under the same hypotheses,
$p \nmid \det(\mathrm{rowCirculant}\, z)$ if and only if $p \nmid \sum_{i=0}^{n-1} z_i$ and there
exist $i, j$ with $z_i \not\equiv z_j \pmod p$. -/
theorem prime_not_dvd_det_rowCirculant_iff {n p : ℕ} (hn : n.Prime) (hp : p.Prime)
    (hnp : n ≠ p) (hgen : Nat.GeneratesUnitsMod p n) (z : Fin n → ℤ) :
    ¬ (p : ℤ) ∣ (rowCirculant z).det ↔
      ¬ ((p : ℤ) ∣ ∑ i : Fin n, z i) ∧ ∃ i j : Fin n, ¬ z i ≡ z j [ZMOD p] := by
  rw [prime_dvd_det_rowCirculant_iff hn hp hnp hgen z, not_or]
  push Not
  rfl

/-- Concrete non-vacuity witness for Sburlati's criterion (`n = 3`, `p = 5`, `z = (2, 32, 8)`):
$5 \bmod 3 = 2$ generates $(\mathbb{Z}/3\mathbb{Z})^\times$, $5 \nmid (2 + 32 + 8)$, and
$2 \not\equiv 8 \pmod 5$, so $5 \nmid \det(\mathrm{rowCirculant}\, (2, 32, 8))$. -/
theorem sburlati_rowCirculant_fin3_mod5_witness :
    Nat.GeneratesUnitsMod 5 3 ∧
      ¬ (5 : ℤ) ∣ (rowCirculant (![2, 32, 8] : Fin 3 → ℤ)).det := by
  have hgen : Nat.GeneratesUnitsMod 5 3 := by
    rw [Nat.generatesUnitsMod_iff]
    let u : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
    refine ⟨u, by decide, ?_⟩
    rw [Subgroup.eq_top_iff']
    intro v
    rcases (show v = 1 ∨ v = u by revert v; decide) with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers u
  refine ⟨hgen, ?_⟩
  change ¬ ((5 : ℕ) : ℤ) ∣ (rowCirculant (![2, 32, 8] : Fin 3 → ℤ)).det
  rw [prime_not_dvd_det_rowCirculant_iff (by decide) (by decide) (by decide) hgen ![2, 32, 8]]
  exact ⟨by decide, ⟨0, 2, by decide⟩⟩

end Matrix
