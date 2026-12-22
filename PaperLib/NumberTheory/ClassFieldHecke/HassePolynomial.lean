/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Algebra.Polynomial.Expand
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
public import PaperLib.NumberTheory.ClassFieldHecke.BurnsideMass
public import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity
public import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Deuring–Igusa Hasse Polynomial and Ordinary Burnside Mass for Even Degree

For prime `p ≥ 5` and a finite field `F` with `|F| = p ^ r` (`r` even, `r ≥ 2`), this module
proves via Deuring's criterion, Igusa's hypergeometric differential equation, and the fibers of
the Legendre `j`-map that the ordinary Burnside mass over `F` equals `ordHurwitzSum p r`.
-/

open WeierstrassCurve TauCeti TauCeti.BurnsideMass TauCeti.SupersingularMass Polynomial
open scoped BigOperators Polynomial

namespace TauCeti.HassePolynomial

/-! ### Deuring–Igusa Hasse Polynomial and Ordinary Burnside Mass for Even Degree (`p ≥ 5`) -/

section DeuringIgusa

/-- Over a finite field `K`, the sum of `i`-th powers over `K` is `-1` when `i > 0` and
`(|K| - 1) ∣ i`, and `0` otherwise. -/
private lemma sum_pow_eq_ite {K : Type*} [Field K] [Fintype K] {p : ℕ}
    [CharP K p] (i : ℕ) :
    ∑ x : K, x ^ i = if i ≠ 0 ∧ (Fintype.card K - 1) ∣ i then (-1 : K) else 0 := by
  classical
  have hcardK : ((Fintype.card K : ℕ) : K) = 0 := by
    obtain ⟨d, -, hd⟩ := FiniteField.card K p
    rw [hd, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow (PNat.ne_zero d)]
  by_cases hi0 : i = 0
  · subst hi0
    simp [hcardK]
  · simp only [hi0, ne_eq, not_false_eq_true, true_and]
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hsum : ∑ x : K, x ^ i = ∑ x ∈ Finset.univ.erase (0 : K), (1 : K) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_pow hi0, zero_add]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
        rw [hk, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx0, one_pow]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero),
        hcardK, Nat.cast_one, zero_sub]
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hgi : (g : K) ^ i ≠ 1 := by
        intro h1
        have hgu : g ^ i = 1 := Units.ext (by simpa using h1)
        have hord : orderOf g ∣ i := orderOf_dvd_of_pow_eq_one hgu
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units] at hord
        exact hdvd hord
      have hmul : (g : K) ^ i * ∑ x : K, x ^ i = ∑ x : K, x ^ i := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) g.ne_zero) _ _ fun x ↦ ?_
        simp [mul_pow]
      have hsub : ((g : K) ^ i - 1) * ∑ x : K, x ^ i = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgi)

/-- Over a finite field `K` of odd characteristic, the number of square roots of `c` modulo `char K`
is `1 + c ^ ((|K| - 1) / 2)`. -/
private lemma card_sq_eq_cast {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) (c : K) :
    ((Finset.univ.filter (fun y : K ↦ y ^ 2 = c)).card : K) =
      1 + c ^ ((Fintype.card K - 1) / 2) := by
  have h2ne : (2 : K) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  have hcard_odd : Odd (Fintype.card K) := by
    obtain ⟨d, -, hd⟩ := FiniteField.card K p
    rw [hd]
    exact (hp.odd_of_ne_two hp2).pow
  have hdiv : 2 * ((Fintype.card K - 1) / 2) = Fintype.card K - 1 := by
    obtain ⟨m, hm⟩ := hcard_odd; omega
  have hpos : 0 < (Fintype.card K - 1) / 2 := by
    have : 3 ≤ Fintype.card K := by
      obtain ⟨d, -, hd⟩ := FiniteField.card K p
      have : 3 ≤ p := by have := hp.two_le; omega
      have hd1 : 1 ≤ (d : ℕ) := d.pos
      calc 3 ≤ p := this
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (d : ℕ) := Nat.pow_le_pow_right hp.pos hd1
        _ = Fintype.card K := hd.symm
    omega
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_pow (by omega), add_zero]
    have hset : Finset.univ.filter (fun y : K ↦ y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hset, Finset.card_singleton, Nat.cast_one]
  · by_cases hsq : IsSquare c
    · obtain ⟨y₀, hy₀⟩ := hsq
      have hy₀0 : y₀ ≠ 0 := fun h ↦ hc0 (by simp [hy₀, h])
      have hset : Finset.univ.filter (fun y : K ↦ y ^ 2 = c) = {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hy₀, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      have hne : y₀ ≠ -y₀ := by
        intro heq
        have h2y : (2 : K) * y₀ = 0 := by linear_combination heq
        exact hy₀0 ((mul_eq_zero.mp h2y).resolve_left h2ne)
      rw [hset, Finset.card_pair hne, Nat.cast_two, hy₀, ← sq, ← pow_mul, hdiv,
        FiniteField.pow_card_sub_one_eq_one y₀ hy₀0]
      ring
    · have hset : Finset.univ.filter (fun y : K ↦ y ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hset, Finset.card_empty, Nat.cast_zero]
      have hsq1 : (c ^ ((Fintype.card K - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, hdiv, FiniteField.pow_card_sub_one_eq_one c hc0]
      rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
      · exfalso
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
        have hcu : Units.mk0 c hc0 ∈ Subgroup.zpowers g := hg _
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hcu
        have hgm : g ^ (m * (((Fintype.card K - 1) / 2 : ℕ) : ℤ)) = 1 := by
          rw [zpow_mul, hm, zpow_natCast]
          exact Units.ext (by simpa using h1)
        have hord : (orderOf g : ℤ) ∣ m * (((Fintype.card K - 1) / 2 : ℕ) : ℤ) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hgm
        set half := (Fintype.card K - 1) / 2
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, ← hdiv, Nat.cast_mul, Nat.cast_ofNat] at hord
        have h2m : (2 : ℤ) ∣ m := by
          obtain ⟨q, hq⟩ := hord
          refine ⟨q, ?_⟩
          have hposZ : (half : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
          exact mul_right_cancel₀ hposZ (by linear_combination hq)
        obtain ⟨k, rfl⟩ := h2m
        apply hsq
        refine ⟨((g ^ k : Kˣ) : K), ?_⟩
        have : (g ^ k : Kˣ) * (g ^ k : Kˣ) = Units.mk0 c hc0 := by
          rw [← zpow_add, ← two_mul, hm]
        simpa using (congrArg Units.val this).symm
      · rw [hm1, add_neg_cancel]

/-- Universal mod-`p` point count for `y² = f(x)` (`a₁ = a₃ = 0`) over any finite field `K` of
odd characteristic `p`. -/
private lemma pointCount_cast_eq_one_sub_coeff {K : Type*} [Field K] [Fintype K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) (W : WeierstrassCurve K)
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    let f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
    (W.pointCount : K) = 1 - (f ^ ((Fintype.card K - 1) / 2)).coeff (Fintype.card K - 1) := by
  classical
  intro f
  set q := Fintype.card K
  have hcardK : (q : K) = 0 := by
    obtain ⟨d, -, hd⟩ := FiniteField.card K p
    rw [show q = p ^ (d : ℕ) from hd, Nat.cast_pow, CharP.cast_eq_zero K p,
      zero_pow (PNat.ne_zero d)]
  have hcard_aff : Nat.card {P : K × K // W.toAffine.Equation P.fst P.snd} =
      ∑ x : K, (Finset.univ.filter (fun y : K ↦ y ^ 2 = f.eval x)).card := by
    rw [Nat.card_eq_fintype_card]
    have heq : Fintype.card {P : K × K // W.toAffine.Equation P.fst P.snd} =
        Fintype.card (Σ x : K, {y : K // y ^ 2 = f.eval x}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, ?_⟩⟩
          invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, ?_⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      · rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₃] at h
        simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C]
        linear_combination h
      · rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₃]
        simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
        linear_combination h
    rw [heq, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_subtype]
  rw [WeierstrassCurve.pointCount_def, hcard_aff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hsum1 : ∑ x : K, ((Finset.univ.filter (fun y : K ↦ y ^ 2 = f.eval x)).card : K) =
      ∑ x : K, (f ^ ((q - 1) / 2)).eval x := by
    have hstep : ∑ x : K, ((Finset.univ.filter (fun y : K ↦ y ^ 2 = f.eval x)).card : K) =
        ∑ x : K, (1 + (f.eval x) ^ ((q - 1) / 2)) :=
      Finset.sum_congr rfl fun x _ ↦ card_sq_eq_cast hp hp2 (f.eval x)
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcardK, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_pow]
  rw [hsum1]
  set g := f ^ ((q - 1) / 2)
  have hfdeg : f.natDegree ≤ 3 := by
    dsimp only [f]
    compute_degree!
  have hgdeg : g.natDegree < 2 * (q - 1) := by
    have hq3 : 3 ≤ q := by
      obtain ⟨d, -, hd⟩ := FiniteField.card K p
      have : 3 ≤ p := by have := hp.two_le; omega
      calc 3 ≤ p := this
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (d : ℕ) := Nat.pow_le_pow_right hp.pos d.pos
        _ = q := hd.symm
    have hle : g.natDegree ≤ 3 * ((q - 1) / 2) := by
      calc g.natDegree ≤ ((q - 1) / 2) * f.natDegree := natDegree_pow_le
        _ ≤ ((q - 1) / 2) * 3 := Nat.mul_le_mul_left _ hfdeg
        _ = 3 * ((q - 1) / 2) := mul_comm _ _
    omega
  have hsumg : ∑ x : K, g.eval x = -g.coeff (q - 1) := by
    calc ∑ x : K, g.eval x
        = ∑ x : K, ∑ i ∈ Finset.range (2 * (q - 1)), g.coeff i * x ^ i := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [eval_eq_sum_range' hgdeg]
      _ = ∑ i ∈ Finset.range (2 * (q - 1)), g.coeff i * ∑ x : K, x ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ Finset.range (2 * (q - 1)),
            if i = q - 1 then g.coeff i * (-1 : K) else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [sum_pow_eq_ite (p := p)]
          change g.coeff i * (if i ≠ 0 ∧ (q - 1) ∣ i then (-1 : K) else 0) = _
          have hq1pos : 0 < q - 1 := by
            have := Fintype.one_lt_card (α := K); omega
          have hiff : (i ≠ 0 ∧ (q - 1) ∣ i) ↔ i = q - 1 := by
            constructor
            · rintro ⟨hi0, ⟨k, hk⟩⟩
              have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ hi0 (by simp [hk, h])
              have hk2 : k < 2 := by nlinarith
              have hk1 : k = 1 := by omega
              rw [hk, hk1, mul_one]
            · rintro rfl
              exact ⟨hq1pos.ne', dvd_rfl⟩
          by_cases hiq : i = q - 1
          · simp [hiq, hq1pos.ne']
          · have hnot : ¬ (i ≠ 0 ∧ (q - 1) ∣ i) := fun h ↦ hiq (hiff.mp h)
            simp [hiq, hnot]
      _ = -g.coeff (q - 1) := by
          have hmem : q - 1 ∈ Finset.range (2 * (q - 1)) := by
            rw [Finset.mem_range]
            have := Fintype.one_lt_card (α := K); omega
          rw [Finset.sum_ite_eq' _ _ (fun i ↦ g.coeff i * (-1 : K))]
          simp [hmem]
  rw [hsumg]
  ring

/-- In characteristic `p`, `B ^ p = expand K p (B.map (frobenius K p))`. -/
private lemma pow_prime_eq_expand_map_frobenius {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) [CharP K p] [ExpChar K p] (B : K[X]) :
    B ^ p = expand K p (B.map (frobenius K p)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine Polynomial.induction_on' B ?_ ?_
  · intro P Q hP hQ
    rw [add_pow_char, Polynomial.map_add, map_add, hP, hQ]
  · intro n a
    rw [monomial_pow, Polynomial.map_monomial, expand_monomial, frobenius_def]

/-- No-carry coefficient extraction for `A * expand K p B` when `A.natDegree < 2 * p - 1`. -/
private lemma coeff_mul_expand_of_natDegree_lt {K : Type*} [CommRing K] {p : ℕ} (hp : p.Prime)
    {A B : K[X]} (hA : A.natDegree < 2 * p - 1) (k : ℕ) :
    (A * expand K p B).coeff (p * k + (p - 1)) = A.coeff (p - 1) * B.coeff k := by
  rw [coeff_mul]
  have hmem : (p - 1, p * k) ∈ Finset.antidiagonal (p * k + (p - 1)) := by
    rw [Finset.mem_antidiagonal]; omega
  rw [Finset.sum_eq_single (p - 1, p * k)]
  · rw [coeff_expand_mul' hp.pos]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hdvd : p ∣ x.snd
    · obtain ⟨j, hj⟩ := hdvd
      by_cases h1 : x.fst ≤ A.natDegree
      · have hx1 : x.fst = p - 1 := by
          have hmod : (x.fst + p * j) % p = (p * k + (p - 1)) % p := by rw [← hj, hx]
          have hltp : p - 1 < p := by have := hp.two_le; omega
          rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hltp] at hmod
          have hlt : x.fst < 2 * p - 1 := lt_of_le_of_lt h1 hA
          have hdiv := Nat.div_add_mod x.fst p
          have hq0 : x.fst / p = 0 := by
            by_contra hne0
            have h1q : 1 ≤ x.fst / p := Nat.pos_of_ne_zero hne0
            have : p ≤ p * (x.fst / p) := Nat.le_mul_of_pos_right p h1q
            omega
          rw [hq0, mul_zero, zero_add, hmod] at hdiv
          exact hdiv.symm
        have hx2 : x.snd = p * k := by omega
        exact absurd (Prod.ext hx1 hx2) hne
      · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp h1), zero_mul]
    · rw [coeff_expand hp.pos]; simp [hdvd]
  · intro h; exact absurd hmem h

/-- Base-`p` power-tower identity for the `(p ^ d - 1)`-th coefficient of
`f ^ ((p ^ d - 1) / 2)` when `f.natDegree ≤ 3`. -/
private lemma coeff_pow_prime_pow_sub_one_div_two {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) {f : K[X]} (hf : f.natDegree ≤ 3) (d : ℕ)
    (hd : 1 ≤ d) :
    (f ^ ((p ^ d - 1) / 2)).coeff (p ^ d - 1) =
      ((f ^ ((p - 1) / 2)).coeff (p - 1)) ^ ((p ^ d - 1) / (p - 1)) := by
  have : ExpChar K p := ExpChar.prime hp
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨m, hm⟩ := hp_odd; omega
  have hAdeg : (f ^ ((p - 1) / 2)).natDegree < 2 * p - 1 := by
    have h1 : (f ^ ((p - 1) / 2)).natDegree ≤ ((p - 1) / 2) * f.natDegree := natDegree_pow_le
    have h2 : ((p - 1) / 2) * f.natDegree ≤ ((p - 1) / 2) * 3 := Nat.mul_le_mul_left _ hf
    have := hp.two_le
    omega
  have hdvd_pow : ∀ n : ℕ, (p - 1) ∣ (p ^ n - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      have hstep : p ^ (n + 1) - 1 = p * (p ^ n - 1) + (p - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have : p ≤ p * p ^ n := Nat.le_mul_of_pos_right p h1
        have := hp.two_le; omega
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ihn p) dvd_rfl
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [Nat.div_self (show 0 < p - 1 by have := hp.two_le; omega)]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have h1le : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
      have hple : p ≤ p * p ^ d := Nat.le_mul_of_pos_right p h1le
      have hidx : p ^ (d + 1) - 1 = p * (p ^ d - 1) + (p - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have := hp.two_le; omega
      have hgeom : (p ^ (d + 1) - 1) / (p - 1) = 1 + p * ((p ^ d - 1) / (p - 1)) := by
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        have hpd1 : (p - 1) ∣ (p ^ d - 1) := hdvd_pow d
        have hpd1' : (p - 1) ∣ (p ^ (d + 1) - 1) := hdvd_pow (d + 1)
        have hmul : (p - 1) * (1 + p * ((p ^ d - 1) / (p - 1))) = p ^ (d + 1) - 1 := by
          rw [mul_add, mul_one, ← mul_assoc, mul_comm (p - 1) p, mul_assoc,
            Nat.mul_div_cancel' hpd1, hidx, add_comm]
        exact (Nat.div_eq_iff_eq_mul_right hp1 hpd1').mpr hmul.symm
      have hexp : (p ^ (d + 1) - 1) / 2 = (p - 1) / 2 + p * ((p ^ d - 1) / 2) := by
        have hpd_odd : Odd (p ^ d) := hp_odd.pow
        have hpd1_odd : Odd (p ^ (d + 1)) := hp_odd.pow
        have h1 : 2 * ((p ^ d - 1) / 2) = p ^ d - 1 := by obtain ⟨m, hm⟩ := hpd_odd; omega
        have h2 : 2 * ((p ^ (d + 1) - 1) / 2) = p ^ (d + 1) - 1 := by
          obtain ⟨m, hm⟩ := hpd1_odd; omega
        have hmul2 : 2 * ((p - 1) / 2 + p * ((p ^ d - 1) / 2)) = p ^ (d + 1) - 1 := by
          rw [mul_add, h2m, ← mul_assoc, mul_comm 2 p, mul_assoc, h1, hidx, add_comm]
        omega
      rw [hexp, pow_add, pow_mul', pow_prime_eq_expand_map_frobenius hp, hgeom, hidx,
        coeff_mul_expand_of_natDegree_lt hp hAdeg, coeff_map, frobenius_def, ih hd1,
        pow_add, pow_one, ← pow_mul, mul_comm ((p ^ d - 1) / (p - 1)) p]

/-- **Deuring's criterion for `y² = f(x)` (`a₁ = a₃ = 0`) over any finite field `K` of odd
characteristic `p`**: `W` is supersingular iff `(f ^ ((p - 1) / 2)).coeff (p - 1) = 0`. -/
private theorem isSupersingular_iff_coeff_eq_zero {K : Type*} [Field K] [Finite K]
    {p : ℕ} (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) (W : WeierstrassCurve K) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    W.IsSupersingular p ↔
      ((X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have : ExpChar K p := ExpChar.prime hp
  set f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  obtain ⟨d, -, hd⟩ := FiniteField.card K p
  have hf : f.natDegree ≤ 3 := by dsimp only [f]; compute_degree!
  have hpc := pointCount_cast_eq_one_sub_coeff hp hp2 W ha₁ ha₃
  rw [hd] at hpc
  have hpow := coeff_pow_prime_pow_sub_one_div_two hp hp2 hf d d.pos
  have hexp_pos : 0 < (p ^ (d : ℕ) - 1) / (p - 1) := by
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hle : p - 1 ≤ p ^ (d : ℕ) - 1 :=
      Nat.sub_le_sub_right (Nat.le_self_pow (PNat.ne_zero d) p) 1
    exact Nat.div_pos hle hp1
  have hss : W.IsSupersingular p ↔ (W.pointCount : K) = 1 := by
    rw [isSupersingular_iff_dvd_frobeniusTrace, WeierstrassCurve.frobeniusTrace_def,
      Nat.card_eq_fintype_card, hd]
    rw [← CharP.intCast_eq_zero_iff K p]
    push_cast
    rw [CharP.cast_eq_zero K p, zero_pow (PNat.ne_zero d), zero_add, sub_eq_zero, eq_comm]
  rw [hss, hpc, hpow, sub_eq_self]
  exact pow_eq_zero_iff hexp_pos.ne'

/-- The Deuring–Hasse polynomial `H_p(X) = ∑_{i=0}^{(p-1)/2} C((p-1)/2, i)² Xⁱ`. -/
private noncomputable def hassePoly (K : Type*) [Semiring K] (p : ℕ) : K[X] :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
    C (((((p - 1) / 2).choose i) ^ 2 : ℕ) : K) * X ^ i

private lemma hassePoly_coeff {K : Type*} [Semiring K] (p i : ℕ) :
    (hassePoly K p).coeff i =
      if i ≤ (p - 1) / 2 then (((((p - 1) / 2).choose i) ^ 2 : ℕ) : K) else 0 := by
  change (Polynomial.lcoeff K i) (hassePoly K p) = _
  rw [hassePoly, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private lemma hassePoly_map {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) (p : ℕ) :
    (hassePoly K p).map φ = hassePoly L p := by
  ext i
  rw [coeff_map, hassePoly_coeff, hassePoly_coeff]
  split_ifs <;> simp

private lemma hassePoly_natDegree {K : Type*} [Field K] {p : ℕ} :
    (hassePoly K p).natDegree = (p - 1) / 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact (natDegree_C_mul_X_pow_le _ _).trans hi
  · rw [hassePoly_coeff]
    simp

private lemma hassePoly_monic {K : Type*} [Field K] {p : ℕ} :
    (hassePoly K p).Monic := by
  rw [Monic, leadingCoeff, hassePoly_natDegree, hassePoly_coeff]
  simp

private lemma hassePoly_eval_zero {K : Type*} [Field K] (p : ℕ) :
    (hassePoly K p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, hassePoly_coeff]
  simp

private lemma hassePoly_eval_one_ne_zero {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) :
    (hassePoly K p).eval 1 ≠ 0 := by
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hvand : ∑ i ∈ Finset.range (m + 1), (m.choose i) ^ 2 = (2 * m).choose m := by
    have h := Nat.add_choose_eq m m m
    rw [← two_mul] at h
    rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ m.choose a * m.choose b)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [Nat.choose_symm hi, sq]
  have heval : (hassePoly K p).eval 1 = (((2 * m).choose m : ℕ) : K) := by
    change (Polynomial.evalRingHom (1 : K)) (hassePoly K p) = _
    rw [← hvand, hassePoly, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [m]
  rw [heval]
  intro h0
  have hdvd : p ∣ (2 * m).choose m := (CharP.cast_eq_zero_iff K p _).mp h0
  have hfac : m.factorial * m.factorial * (2 * m).choose m = (p - 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, h2m] at h
    rw [h2m]
    linarith
  have hdvd_fac : p ∣ (p - 1).factorial := by
    rw [← hfac]; exact dvd_mul_of_dvd_right hdvd _
  have hlt : p - 1 < p := by have := hp.pos; omega
  exact (hp.dvd_factorial.mp hdvd_fac).not_gt hlt

/-- **Igusa's hypergeometric ODE** for `H_p` in characteristic `p`:
`4 X (1 - X) H_p'' + 4 (1 - 2 X) H_p' - H_p = 0`. -/
private lemma hassePoly_ode {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) :
    4 * X * (1 - X) * derivative (derivative (hassePoly K p)) +
      4 * (1 - 2 * X) * derivative (hassePoly K p) - hassePoly K p = 0 := by
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have h2mK : ((2 * m : ℕ) : K) = -1 := by
    have h : ((2 * m + 1 : ℕ) : K) = 0 := by
      rw [h2m, Nat.sub_add_cancel hp.pos, CharP.cast_eq_zero]
    push_cast at h ⊢
    linear_combination h
  set H := hassePoly K p
  have hcoeff_H : ∀ n, H.coeff n = if n ≤ m then (((m.choose n) ^ 2 : ℕ) : K) else 0 :=
    hassePoly_coeff p
  have hrec : ∀ n, 4 * ((n + 1 : ℕ) : K) ^ 2 * H.coeff (n + 1) =
      (2 * (n : K) + 1) ^ 2 * H.coeff n := by
    intro n
    by_cases hnm : n + 1 ≤ m
    · have hnm0 : n ≤ m := by omega
      rw [hcoeff_H (n + 1), hcoeff_H n]
      simp only [hnm, hnm0, ↓reduceIte]
      have habs : (n + 1) * m.choose (n + 1) = (m - n) * m.choose n := by
        have h := Nat.choose_succ_right_eq m n
        linarith
      have hsq : ((n + 1 : ℕ) : K) ^ 2 * ((m.choose (n + 1) ^ 2 : ℕ) : K) =
          (((m - n : ℕ) : K)) ^ 2 * ((m.choose n ^ 2 : ℕ) : K) := by
        have hnat : ((n + 1) * m.choose (n + 1)) ^ 2 = ((m - n) * m.choose n) ^ 2 :=
          congrArg (· ^ 2) habs
        have hcast : ((((n + 1) * m.choose (n + 1)) ^ 2 : ℕ) : K) =
            ((((m - n) * m.choose n) ^ 2 : ℕ) : K) := by rw [hnat]
        simpa [mul_pow, Nat.cast_mul, Nat.cast_pow] using hcast
      have hsub : (2 : K) * ((m - n : ℕ) : K) = -(2 * (n : K) + 1) := by
        rw [Nat.cast_sub (by omega : n ≤ m)]
        push_cast at h2mK
        linear_combination h2mK
      calc 4 * ((n + 1 : ℕ) : K) ^ 2 * ((m.choose (n + 1) ^ 2 : ℕ) : K)
          = 4 * (((m - n : ℕ) : K) ^ 2 * ((m.choose n ^ 2 : ℕ) : K)) := by rw [mul_assoc, hsq]
        _ = (2 * ((m - n : ℕ) : K)) ^ 2 * ((m.choose n ^ 2 : ℕ) : K) := by ring
        _ = (-(2 * (n : K) + 1)) ^ 2 * ((m.choose n ^ 2 : ℕ) : K) := by rw [hsub]
        _ = (2 * (n : K) + 1) ^ 2 * ((m.choose n ^ 2 : ℕ) : K) := by ring
    · by_cases hnm' : n = m
      · subst hnm'
        have hnot : ¬ (m + 1 ≤ m) := by omega
        rw [hcoeff_H (m + 1)]
        simp only [hnot, ↓reduceIte, mul_zero]
        have hzero : 2 * (m : K) + 1 = 0 := by
          push_cast at h2mK; linear_combination h2mK
        rw [hzero, zero_pow two_ne_zero, zero_mul]
      · have hnot1 : ¬ (n + 1 ≤ m) := hnm
        have hnot2 : ¬ (n ≤ m) := by omega
        rw [hcoeff_H (n + 1), hcoeff_H n]
        simp only [hnot1, hnot2, ↓reduceIte, mul_zero]
  ext n
  have hrewrite :
      4 * X * (1 - X) * derivative (derivative H) + 4 * (1 - 2 * X) * derivative H - H =
      C 4 * (X * derivative (derivative H)) - C 4 * (X ^ 2 * derivative (derivative H)) +
        C 4 * derivative H - C 8 * (X * derivative H) - H := by
    simp only [map_ofNat]; ring
  rw [hrewrite, coeff_zero]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_derivative]
  cases n with
  | zero =>
    have hX2_0 : (X ^ 2 * derivative (derivative H)).coeff 0 = 0 := by
      rw [sq, mul_assoc, coeff_X_mul_zero]
    simp only [Nat.cast_zero, zero_add, coeff_X_mul_zero, hX2_0]
    have h0 := hrec 0
    simp only [zero_add, Nat.cast_one, one_pow, mul_one, Nat.cast_zero, mul_zero] at h0
    linear_combination h0
  | succ k =>
    cases k with
    | zero =>
      have hX2_1 : (X ^ 2 * derivative (derivative H)).coeff 1 = 0 := by
        rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
      simp only [Nat.zero_add, coeff_X_mul, hX2_1, coeff_derivative]
      have h1 := hrec 1
      push_cast at h1 ⊢
      linear_combination h1
    | succ j =>
      have hX2 : (X ^ 2 * derivative (derivative H)).coeff (j + 2) =
          (derivative (derivative H)).coeff j := by
        rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul]
      rw [coeff_X_mul, coeff_X_mul, hX2, coeff_derivative, coeff_derivative,
        coeff_derivative, coeff_derivative]
      have hj := hrec (j + 2)
      push_cast at hj ⊢
      linear_combination hj

/-- **Igusa's theorem**: over any field `K` of odd prime characteristic `p`, every root of
`hassePoly K p` has multiplicity at most `1`. -/
private lemma hassePoly_rootMultiplicity_le_one {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (hp2 : p ≠ 2) (α : K) :
    (hassePoly K p).rootMultiplicity α ≤ 1 := by
  set H := hassePoly K p
  have hH0 : H ≠ 0 := hassePoly_monic.ne_zero
  by_contra hgt
  set d := H.rootMultiplicity α
  have hd2 : 2 ≤ d := by omega
  have hdm : d ≤ (p - 1) / 2 := by
    rw [← hassePoly_natDegree (K := K)]
    have hle := Polynomial.natDegree_le_of_dvd (pow_rootMultiplicity_dvd H α) hH0
    rwa [(monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, mul_one] at hle
  have hα0 : α ≠ 0 := by
    intro h0; subst h0
    have hroot : H.IsRoot 0 := (rootMultiplicity_pos hH0).mp (by omega)
    exact one_ne_zero (hassePoly_eval_zero (K := K) p ▸ hroot.eq_zero)
  have hα1 : α ≠ 1 := by
    intro h1; subst h1
    have hroot : H.IsRoot 1 := (rootMultiplicity_pos hH0).mp (by omega)
    exact hassePoly_eval_one_ne_zero hp hp2 hroot.eq_zero
  obtain ⟨Q, hHQ⟩ := pow_rootMultiplicity_dvd H α
  have hQα : Q.eval α ≠ 0 := by
    intro hQ0
    obtain ⟨R, hQR⟩ := dvd_iff_isRoot.mpr hQ0
    have hdvd : (X - C α) ^ (d + 1) ∣ H := by
      refine ⟨R, ?_⟩
      rw [hHQ, hQR, pow_succ]
      ring
    have := (le_rootMultiplicity_iff hH0).mpr hdvd
    omega
  set P := X - C α
  have hHQ' : H = P ^ d * Q := hHQ
  have hP' : derivative P = 1 := by simp [P]
  have hH' : derivative H =
      C (d : K) * P ^ (d - 1) * Q + P ^ d * derivative Q := by
    rw [hHQ', derivative_mul, derivative_pow, hP', mul_one, C_eq_natCast]
  have hH'' : derivative (derivative H) =
      C ((d * (d - 1) : ℕ) : K) * P ^ (d - 2) * Q +
        C ((2 * d : ℕ) : K) * P ^ (d - 1) * derivative Q +
        P ^ d * derivative (derivative Q) := by
    rw [hH', derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, hP', mul_one, derivative_mul, derivative_pow, hP', mul_one]
    have hd1 : d - 1 - 1 = d - 2 := by omega
    rw [hd1]
    simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, C_eq_natCast]
    ring
  have hPd1 : P ^ (d - 1) = P ^ (d - 2) * P := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have hPd : P ^ d = P ^ (d - 2) * P ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by omega]
  have hode := hassePoly_ode (K := K) hp hp2
  have hfact : P ^ (d - 2) * (4 * X * (1 - X) *
      (C ((d * (d - 1) : ℕ) : K) * Q + C ((2 * d : ℕ) : K) * P * derivative Q +
        P ^ 2 * derivative (derivative Q)) +
      4 * (1 - 2 * X) * (C (d : K) * P * Q + P ^ 2 * derivative Q) - P ^ 2 * Q) = 0 := by
    have heq : P ^ (d - 2) * (4 * X * (1 - X) *
        (C ((d * (d - 1) : ℕ) : K) * Q + C ((2 * d : ℕ) : K) * P * derivative Q +
          P ^ 2 * derivative (derivative Q)) +
        4 * (1 - 2 * X) * (C (d : K) * P * Q + P ^ 2 * derivative Q) - P ^ 2 * Q) =
        4 * X * (1 - X) * derivative (derivative H) + 4 * (1 - 2 * X) * derivative H - H := by
      conv_rhs => rw [hH'', hH', hHQ']
      rw [hPd1, hPd]
      ring
    rw [heq]
    exact hode
  have hPne : P ^ (d - 2) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero α)
  have hinner := (mul_eq_zero.mp hfact).resolve_left hPne
  have heval := congrArg (Polynomial.eval α) hinner
  simp only [eval_zero, eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one,
    eval_X, eval_C, P, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero]
    at heval
  have h4 : (4 : K) ≠ 0 := by
    intro h40
    have hdvd4 : p ∣ 4 := (CharP.cast_eq_zero_iff K p 4).mp (by simpa using h40)
    have : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    have := hp.two_le; rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hdd1 : ((d * (d - 1) : ℕ) : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d * (d - 1) := (CharP.cast_eq_zero_iff K p _).mp h0
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact (Nat.le_of_dvd (by omega) h1).not_gt (by omega)
    · exact (Nat.le_of_dvd (by omega) h2).not_gt (by omega)
  have hprod_ne : 4 * α * (1 - α) * ((d * (d - 1) : ℕ) : K) * Q.eval α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hα0) (sub_ne_zero.mpr hα1.symm)) hdd1)
      hQα
  exact hprod_ne (by linear_combination heval)

/-- Over `AlgebraicClosure F` (where `F` is finite of odd prime char `p`), the Legendre curve
`freyCurve 1 (-l)` (`l ≠ 0, 1`) is supersingular iff `hassePoly (AlgebraicClosure F) p`
vanishes at `l`. -/
private theorem isSupersingular_freyCurve_iff_hassePoly_eval {F : Type*} [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) [CharP F p] (hp2 : p ≠ 2) {l : AlgebraicClosure F}
    [(freyCurve 1 (-l)).IsElliptic] (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    (freyCurve 1 (-l)).IsSupersingular p ↔ (hassePoly (AlgebraicClosure F) p).eval l = 0 := by
  classical
  have hcharA : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have h2A : (2 : AlgebraicClosure F) ≠ 0 := by
    intro h20
    have := Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (AlgebraicClosure F) p 2).mp (by simpa using h20))
    have := hp.two_le; omega
  -- Descend `l` to the finite intermediate field `L = F(l) ⊆ AlgebraicClosure F`.
  set L : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F ({l} : Set _)
  have hfinL : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact Algebra.IsIntegral.isIntegral (R := F) x
  have hFinL : Finite L := Module.finite_of_finite F
  have hcharL : CharP L p :=
    charP_of_injective_algebraMap (algebraMap F L).injective p
  let lL : L := ⟨l, IntermediateField.subset_adjoin F {l} rfl⟩
  have hlL0 : lL ≠ 0 := fun h ↦ hl0 (by simpa [lL] using congrArg Subtype.val h)
  have hlL1 : lL ≠ 1 := fun h ↦ hl1 (by simpa [lL] using congrArg Subtype.val h)
  have h2L : (2 : L) ≠ 0 := fun h ↦ h2A (by
    have h' := congrArg (algebraMap L (AlgebraicClosure F)) h
    simpa [map_ofNat] using h')
  have hEllL : (freyCurve 1 (-lL)).IsElliptic := by
    rw [isElliptic_freyCurve_iff_ne_zero h2L]
    exact ⟨one_ne_zero, neg_ne_zero.mpr hlL0, fun h ↦ hlL1 (by linear_combination -h)⟩
  have hmap : (freyCurve 1 (-lL)).baseChange (AlgebraicClosure F) = freyCurve 1 (-l) := by
    ext
    · simp [freyCurve_a₁]
    · simp [freyCurve_a₂, lL]
    · simp [freyCurve_a₃]
    · simp [freyCurve_a₄, lL]
    · simp [freyCurve_a₆]
  rw [← hmap, isSupersingular_baseChange_iff (AlgebraicClosure F),
    isSupersingular_iff_coeff_eq_zero hp hp2 (freyCurve 1 (-lL)) (freyCurve_a₁ _ _)
      (freyCurve_a₃ _ _)]
  -- Compute the `(p - 1)`-th coefficient of `(X * (X - 1) * (X - lL)) ^ ((p - 1) / 2)`.
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hf_eq : (X ^ 3 + C (freyCurve 1 (-lL)).a₂ * X ^ 2 + C (freyCurve 1 (-lL)).a₄ * X +
      C (freyCurve 1 (-lL)).a₆ : L[X]) = X * (X - 1) * (X - C lL) := by
    simp only [freyCurve_a₂, freyCurve_a₄, freyCurve_a₆, one_mul, map_neg, map_sub, map_one,
      map_zero, add_zero]
    ring
  rw [hf_eq, mul_pow, mul_pow, mul_assoc, ← h2m, two_mul, coeff_X_pow_mul, coeff_mul]
  have hcoeff_eq :
      ∑ x ∈ Finset.antidiagonal m, ((X - 1 : L[X]) ^ m).coeff x.fst *
        ((X - C lL : L[X]) ^ m).coeff x.snd = (-1 : L) ^ m * (hassePoly L p).eval lL := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ ((X - 1 : L[X]) ^ m).coeff a * ((X - C lL : L[X]) ^ m).coeff b)]
    have hev : (hassePoly L p).eval lL = ∑ i ∈ Finset.range (m + 1),
        (((m.choose i) ^ 2 : ℕ) : L) * lL ^ i := by
      change (Polynomial.evalRingHom lL) (hassePoly L p) = _
      rw [hassePoly, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [m]
    rw [hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have h1 : ((X - 1 : L[X]) ^ m).coeff i = (-1 : L) ^ (m - i) * (m.choose i : L) := by
      change (Polynomial.lcoeff L i) ((X - 1 : L[X]) ^ m) = _
      rw [sub_eq_add_neg, add_pow, map_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (Polynomial.lcoeff L i) (X ^ j * (-1 : L[X]) ^ (m - j) * (m.choose j : L[X])) =
            if i = j then (-1 : L) ^ (m - j) * (m.choose j : L) else 0 := fun j _ ↦ by
        simp only [Polynomial.lcoeff_apply]
        rw [← C_1, ← C_neg, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul,
          mul_comm (X ^ j), coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      simp [hi]
    have h2 : ((X - C lL : L[X]) ^ m).coeff (m - i) =
        (-lL) ^ i * (m.choose (m - i) : L) := by
      change (Polynomial.lcoeff L (m - i)) ((X - C lL : L[X]) ^ m) = _
      rw [sub_eq_add_neg, add_pow, map_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (Polynomial.lcoeff L (m - i))
              (X ^ j * (-C lL : L[X]) ^ (m - j) * (m.choose j : L[X])) =
            if m - i = j then (-lL) ^ (m - j) * (m.choose j : L) else 0 := fun j _ ↦ by
        simp only [Polynomial.lcoeff_apply]
        rw [← C_neg, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul,
          mul_comm (X ^ j), coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hmem : m - i ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      simp [hmem, show m - (m - i) = i by omega]
    rw [h1, h2, Nat.choose_symm hi, neg_pow]
    have hpowm : (-1 : L) ^ (m - i) * (-1 : L) ^ i = (-1 : L) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    push_cast
    linear_combination (m.choose i : L) ^ 2 * lL ^ i * hpowm
  rw [hcoeff_eq, mul_eq_zero, or_iff_right (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))]
  have heval_map : (hassePoly (AlgebraicClosure F) p).eval l =
      (algebraMap L (AlgebraicClosure F)) ((hassePoly L p).eval lL) := by
    change (hassePoly (AlgebraicClosure F) p).eval (algebraMap L (AlgebraicClosure F) lL) = _
    rw [← hassePoly_map (algebraMap L (AlgebraicClosure F)) p, eval_map_apply]
  rw [heval_map, map_eq_zero_iff (algebraMap L (AlgebraicClosure F))
    (algebraMap L (AlgebraicClosure F)).injective]

/-- The degree-6 polynomial `256 (X² - X + 1)³ - j₀ X² (X - 1)²` whose roots away from `0, 1`
are the Legendre parameters `λ` with `j(E_λ) = j₀`. -/
private noncomputable def jFiberPoly {K : Type*} [CommRing K] (j₀ : K) : K[X] :=
  C 256 * (X ^ 2 - X + 1) ^ 3 - C j₀ * X ^ 2 * (X - 1) ^ 2

private lemma jFiberPoly_natDegree {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (hp5 : 5 ≤ p) (j₀ : K) :
    (jFiberPoly j₀).natDegree = 6 ∧ (jFiberPoly j₀).leadingCoeff = 256 := by
  have h256 : (256 : K) ≠ 0 := by
    intro h0
    have hd : p ∣ 256 := (CharP.cast_eq_zero_iff K p 256).mp (by simpa using h0)
    have h2 : p ∣ 2 ^ 8 := by simpa using hd
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2)
    omega
  have hQdeg : (X ^ 2 - X + 1 : K[X]).natDegree = 2 := by compute_degree!
  have hQmon : (X ^ 2 - X + 1 : K[X]).Monic := by
    rw [Monic, leadingCoeff, hQdeg]
    simp [coeff_X_pow, coeff_X, coeff_one]
  have hmon3 : ((X ^ 2 - X + 1 : K[X]) ^ 3).Monic := hQmon.pow 3
  have hdeg3 : ((X ^ 2 - X + 1 : K[X]) ^ 3).natDegree = 6 := by
    rw [hQmon.natDegree_pow, hQdeg]
  have hP1 : (C (256 : K) * (X ^ 2 - X + 1) ^ 3).natDegree = 6 := by
    rw [natDegree_C_mul h256, hdeg3]
  have hP2 : (C j₀ * X ^ 2 * (X - 1) ^ 2).natDegree < 6 := by
    have : (C j₀ * X ^ 2 * (X - 1) ^ 2).natDegree ≤ 4 := by compute_degree!
    omega
  refine ⟨?_, ?_⟩
  · rw [jFiberPoly, natDegree_sub_eq_left_of_natDegree_lt (by rw [hP1]; exact hP2), hP1]
  · rw [jFiberPoly, leadingCoeff_sub_of_degree_lt]
    · exact hmon3.leadingCoeff_C_mul 256
    · exact Polynomial.degree_lt_degree (by rw [hP1]; exact hP2)

private lemma jFiberPoly_eval_zero {K : Type*} [CommRing K] (j₀ : K) :
    (jFiberPoly j₀).eval 0 = 256 := by
  simp [jFiberPoly]

private lemma jFiberPoly_eval_one {K : Type*} [CommRing K] (j₀ : K) :
    (jFiberPoly j₀).eval 1 = 256 := by
  simp [jFiberPoly]

/-- Exact distinct root count of `jFiberPoly j₀` over an algebraically closed field `Kbar` of
characteristic `p ≥ 5`: `2` if `j₀ = 0`, `3` if `j₀ = 1728`, and `6` otherwise. -/
private lemma card_roots_jFiberPoly {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [DecidableEq Kbar] {p : ℕ} (hp : p.Prime) [CharP Kbar p] (hp5 : 5 ≤ p) (j₀ : Kbar) :
    ((jFiberPoly j₀).roots.toFinset).card =
      if j₀ = 0 then 2 else if j₀ = 1728 then 3 else 6 := by
  have hne_char : ∀ n : ℕ, 0 < n → n < p → (n : Kbar) ≠ 0 := fun n hn0 hnp h0 ↦ by
    exact (Nat.le_of_dvd hn0 ((CharP.cast_eq_zero_iff Kbar p n).mp h0)).not_gt hnp
  have h2 : (2 : Kbar) ≠ 0 := by simpa using hne_char 2 (by omega) (by omega)
  have h3 : (3 : Kbar) ≠ 0 := by simpa using hne_char 3 (by omega) (by omega)
  have h256 : (256 : Kbar) ≠ 0 := by
    have : (256 : Kbar) = (2 : Kbar) ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero 8 h2
  have h1728 : (1728 : Kbar) ≠ 0 := by
    have : (1728 : Kbar) = (2 : Kbar) ^ 6 * (3 : Kbar) ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have hPne : jFiberPoly j₀ ≠ 0 := by
    intro h0
    have := (jFiberPoly_natDegree hp hp5 j₀).right
    rw [h0, leadingCoeff_zero] at this
    exact h256 this.symm
  by_cases hj0 : j₀ = 0
  · subst hj0
    simp only [↓reduceIte]
    have hP0 : jFiberPoly (0 : Kbar) = C 256 * (X ^ 2 - X + 1) ^ 3 := by
      simp [jFiberPoly]
    set Q : Kbar[X] := X ^ 2 - X + 1
    have hQdeg : Q.natDegree = 2 := by dsimp only [Q]; compute_degree!
    have hQmon : Q.Monic := by
      rw [Monic, leadingCoeff, hQdeg]
      simp [Q, coeff_X_pow, coeff_X, coeff_one]
    have hQnodup : Q.roots.Nodup := by
      refine Polynomial.nodup_roots ?_
      have hderivQ : (2 * X - 1 : Kbar[X]) = derivative Q := by
        simp [Q, derivative_sub, derivative_add, derivative_pow, map_ofNat]
      rw [Separable, ← hderivQ]
      have hpoly : C (3 : Kbar)⁻¹ * (-2 * X + 1) * (2 * X - 1) +
          C (3 : Kbar)⁻¹ * (4 * Q) = 1 := by
        have h1 : (-2 * X + 1) * (2 * X - 1) + 4 * Q = C (3 : Kbar) := by
          simp only [Q, map_ofNat]; ring
        calc C (3 : Kbar)⁻¹ * (-2 * X + 1) * (2 * X - 1) + C (3 : Kbar)⁻¹ * (4 * Q)
            = C (3 : Kbar)⁻¹ * ((-2 * X + 1) * (2 * X - 1) + 4 * Q) := by ring
          _ = C (3 : Kbar)⁻¹ * C (3 : Kbar) := by rw [h1]
          _ = 1 := by rw [← C_mul, inv_mul_cancel₀ h3, C_1]
      exact ⟨C (3 : Kbar)⁻¹ * 4, C (3 : Kbar)⁻¹ * (-2 * X + 1),
        by linear_combination hpoly⟩
    have hsame : (jFiberPoly (0 : Kbar)).roots.toFinset = Q.roots.toFinset := by
      ext α
      rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hPne, mem_roots hQmon.ne_zero,
        IsRoot.def, IsRoot.def, hP0]
      simp [h256]
    rw [hsame, Multiset.toFinset_card_of_nodup hQnodup,
      IsAlgClosed.card_roots_eq_natDegree, hQdeg]
  · simp only [hj0, ↓reduceIte]
    by_cases hj1728 : j₀ = 1728
    · subst hj1728
      simp only [↓reduceIte]
      have hfac : jFiberPoly (1728 : Kbar) =
          C 64 * (X + 1) ^ 2 * (X - 2) ^ 2 * (2 * X - 1) ^ 2 := by
        simp only [jFiberPoly, map_ofNat]; ring
      have hset : (jFiberPoly (1728 : Kbar)).roots.toFinset = {-1, 2, (2 : Kbar)⁻¹} := by
        ext α
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def, hfac]
        simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one,
          eval_ofNat, Finset.mem_insert, Finset.mem_singleton]
        have h64 : (64 : Kbar) ≠ 0 := by
          have : (64 : Kbar) = (2 : Kbar) ^ 6 := by norm_num
          rw [this]; exact pow_ne_zero 6 h2
        simp only [mul_eq_zero, h64, false_or, pow_eq_zero_iff two_ne_zero, or_assoc]
        constructor
        · rintro (h | h | h)
          · left; linear_combination h
          · right; left; linear_combination h
          · right; right; exact eq_inv_of_mul_eq_one_right (by linear_combination h)
        · rintro (rfl | rfl | rfl)
          · left; ring
          · right; left; ring
          · right; right; rw [mul_inv_cancel₀ h2, sub_self]
      rw [hset]
      have h12 : (-1 : Kbar) ≠ 2 := fun h ↦ h3 (by linear_combination -h)
      have h13 : (-1 : Kbar) ≠ (2 : Kbar)⁻¹ := fun h ↦
        h3 (by
          have h' := congrArg (· * 2) h
          rw [inv_mul_cancel₀ h2] at h'
          linear_combination -h')
      have h23 : (2 : Kbar) ≠ (2 : Kbar)⁻¹ := fun h ↦
        h3 (by
          have h' := congrArg (· * 2) h
          rw [inv_mul_cancel₀ h2] at h'
          linear_combination h')
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    · simp only [hj1728, ↓reduceIte]
      have hnodup : (jFiberPoly j₀).roots.Nodup := by
        refine Polynomial.nodup_roots ?_
        rw [Separable]
        by_contra hncop
        set P := jFiberPoly j₀
        set g := EuclideanDomain.gcd P (derivative P)
        have hg_not_unit : ¬ IsUnit g := fun ⟨u, hu⟩ ↦ by
          have hab := EuclideanDomain.gcd_eq_gcd_ab P (derivative P)
          refine hncop ⟨EuclideanDomain.gcdA P (derivative P) * ↑u⁻¹,
            EuclideanDomain.gcdB P (derivative P) * ↑u⁻¹, ?_⟩
          have hmul : (P * EuclideanDomain.gcdA P (derivative P) +
              derivative P * EuclideanDomain.gcdB P (derivative P)) * (↑u⁻¹ : Kbar[X]) =
              g * ↑u⁻¹ := congrArg (· * (↑u⁻¹ : Kbar[X])) hab.symm
          rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hmul
          linear_combination hmul
        have hg_deg : g.degree ≠ 0 := fun h0 ↦ hg_not_unit (isUnit_iff_degree_eq_zero.mpr h0)
        obtain ⟨α, hαg⟩ := IsAlgClosed.exists_root g hg_deg
        have hα : (jFiberPoly j₀).eval α = 0 := by
          obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left P (derivative P)
          change P.eval α = 0
          rw [hq, eval_mul, hαg, zero_mul]
        have hα' : (derivative (jFiberPoly j₀)).eval α = 0 := by
          obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right P (derivative P)
          change (derivative P).eval α = 0
          rw [hq, eval_mul, hαg, zero_mul]
        have hα0 : α ≠ 0 := fun h0 ↦ h256 (by simpa [h0, jFiberPoly_eval_zero] using hα)
        have hα1 : α ≠ 1 := fun h1 ↦ h256 (by simpa [h1, jFiberPoly_eval_one] using hα)
        have hderiv : derivative (jFiberPoly j₀) =
            (2 * X - 1) * (C 768 * (X ^ 2 - X + 1) ^ 2 - C (2 * j₀) * X * (X - 1)) := by
          simp only [jFiberPoly, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_pow, derivative_add, derivative_X, derivative_one]
          simp only [map_ofNat, map_mul, Nat.cast_ofNat]
          ring
        rw [hderiv, eval_mul] at hα'
        have hqα : 256 * (α ^ 2 - α + 1) ^ 3 = j₀ * α ^ 2 * (α - 1) ^ 2 := by
          simp only [jFiberPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X,
            eval_one] at hα
          linear_combination hα
        have hquad_ne : α ^ 2 - α + 1 ≠ 0 := by
          intro hq0
          rw [hq0, zero_pow three_ne_zero, mul_zero] at hqα
          exact mul_ne_zero (mul_ne_zero hj0 (pow_ne_zero 2 hα0))
            (pow_ne_zero 2 (sub_ne_zero.mpr hα1)) hqα.symm
        rcases mul_eq_zero.mp hα' with hlin | hsec
        · have h2α : 2 * α = 1 := by
            simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one] at hlin
            linear_combination hlin
          have h4 : (4 : Kbar) ≠ 0 := by
            have : (4 : Kbar) = (2 : Kbar) ^ 2 := by norm_num
            rw [this]; exact pow_ne_zero 2 h2
          have hsub : 4 * (j₀ - 1728) = 0 := by
            have hA : 4 * (α ^ 2 - α + 1) = 3 := by linear_combination (2 * α - 1) * h2α
            have hB : 4 * α * (α - 1) = -1 := by linear_combination (2 * α - 1) * h2α
            have hC : 64 * (256 * (α ^ 2 - α + 1) ^ 3 - j₀ * α ^ 2 * (α - 1) ^ 2) = 0 := by
              rw [hqα, sub_self, mul_zero]
            linear_combination -hC + 256 * ((4 * (α ^ 2 - α + 1)) ^ 2 +
              3 * (4 * (α ^ 2 - α + 1)) + 9) * hA -
              4 * j₀ * (4 * α * (α - 1) - 1) * hB
          exact hj1728 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h4))
        · simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one] at hsec
          have hcomb : 256 * (α ^ 2 - α + 1) ^ 2 * ((α + 1) * (α - 2)) = 0 := by
            linear_combination α * (α - 1) * hsec - 2 * hqα
          have hfac0 := (mul_eq_zero.mp hcomb).resolve_left
            (mul_ne_zero h256 (pow_ne_zero 2 hquad_ne))
          have h4 : (4 : Kbar) ≠ 0 := by
            have : (4 : Kbar) = (2 : Kbar) ^ 2 := by norm_num
            rw [this]; exact pow_ne_zero 2 h2
          rcases mul_eq_zero.mp hfac0 with hneg1 | htwo
          · have hαv : α = -1 := by linear_combination hneg1
            rw [hαv] at hqα
            have : 4 * (j₀ - 1728) = 0 := by linear_combination -hqα
            exact hj1728 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4))
          · have hαv : α = 2 := by linear_combination htwo
            rw [hαv] at hqα
            have : 4 * (j₀ - 1728) = 0 := by linear_combination -hqα
            exact hj1728 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4))
      rw [Multiset.toFinset_card_of_nodup hnodup,
        IsAlgClosed.card_roots_eq_natDegree,
        (jFiberPoly_natDegree hp hp5 j₀).left]

/-- For prime `p ≥ 5`, `j = 0` is supersingular iff `p % 3 = 2`, equivalently
`jacobiSym (-3) p = -1`. -/
private lemma isSupersingular_zero_iff_jacobiSym {F : Type*} [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p) :
    (∃ W : EllipticCurveF F, (let _ := W.property; W.val.j = 0 ∧ W.val.IsSupersingular p)) ↔
      jacobiSym (-3) p = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h3F : (3 : F) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 3).mp (by simpa using h0))
    omega
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0))
    omega
  let W₀ : WeierstrassCurve F := ⟨0, 0, 0, 0, 1⟩
  have hEll : W₀.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W₀.Δ = -432 := by
      simp [W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hΔ]
    have : (-432 : F) = -((2 : F) ^ 4 * (3 : F) ^ 3) := by norm_num
    rw [this]
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2F) (pow_ne_zero 3 h3F))).isUnit
  have hj0 : W₀.j = 0 := by
    simp [W₀, WeierstrassCurve.j, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have hiff1 : (∃ W : EllipticCurveF F, (let _ :=
      W.property; W.val.j = 0 ∧ W.val.IsSupersingular p)) ↔
      W₀.IsSupersingular p := by
    constructor
    · rintro ⟨W, hWj, hWss⟩
      let _ := W.property
      exact (isSupersingular_iff_of_j_eq (hWj.trans hj0.symm)).mp hWss
    · intro hss
      exact ⟨⟨W₀, hEll⟩, hj0, hss⟩
  rw [hiff1, isSupersingular_iff_coeff_eq_zero hp hp2 W₀ rfl rfl]
  have hf : (X ^ 3 + C W₀.a₂ * X ^ 2 + C W₀.a₄ * X + C W₀.a₆ : F[X]) = X ^ 3 + 1 := by
    simp [W₀]
  rw [hf]
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd ↦ by
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hjac : jacobiSym (-3) p = -1 ↔ p % 3 = 2 := by
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    rw [jacobiSym.neg 3 hp_odd]
    have hqr : jacobiSym 3 p = ZMod.χ₄ p * jacobiSym p 3 := by
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
      rcases h4 with h4 | h4
      · rw [ZMod.χ₄_nat_mod_four, h4]
        simpa using jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) h4
      · rw [ZMod.χ₄_nat_mod_four, h4]
        simpa using jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) h4
    rw [hqr, ← mul_assoc, ← sq, show (ZMod.χ₄ p : ℤ) ^ 2 = 1 from by
      rw [ZMod.χ₄_nat_mod_four]
      have : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
      rcases this with h4 | h4 <;> simp [h4], one_mul,
      jacobiSym.mod_left p 3]
    rcases hmod3 with h1 | h2
    · rw [show (p : ℤ) % ((3 : ℕ) : ℤ) = 1 by omega, h1, jacobiSym.one_left]; norm_num
    · rw [show (p : ℤ) % ((3 : ℕ) : ℤ) = 2 by omega, h2,
        jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_mod_eight]
      norm_num
  rw [hjac]
  have hcoeff : ((X ^ 3 + 1 : F[X]) ^ m).coeff (p - 1) =
      if 3 ∣ (p - 1) then ((m.choose ((p - 1) / 3) : ℕ) : F) else 0 := by
    change (Polynomial.lcoeff F (p - 1)) ((X ^ 3 + 1 : F[X]) ^ m) = _
    rw [add_pow, map_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (Polynomial.lcoeff F (p - 1))
          ((X ^ 3 : F[X]) ^ j * 1 ^ (m - j) * (m.choose j : F[X])) =
          if 3 * j = p - 1 then (m.choose j : F) else 0 := fun j _ ↦ by
      simp only [Polynomial.lcoeff_apply]
      rw [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, mul_comm, coeff_C_mul, coeff_X_pow]
      by_cases h : 3 * j = p - 1
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with h3d
    · obtain ⟨k, hk⟩ := h3d
      have hk_eq : (p - 1) / 3 = k := by omega
      have hkm : k ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
      rw [hk_eq, Finset.sum_eq_single k]
      · simp [hk.symm]
      · intro j _ hjk; simp [show 3 * j ≠ p - 1 by omega]
      · intro h; exact absurd hkm h
    · refine Finset.sum_eq_zero fun j _ ↦ by
        simp [show 3 * j ≠ p - 1 from fun heq ↦ h3d ⟨j, heq.symm⟩]
  rw [hcoeff]
  rcases hmod3 with h1 | h2
  · have h3d : 3 ∣ (p - 1) := by omega
    simp only [h3d, ↓reduceIte]
    have hne : ((m.choose ((p - 1) / 3) : ℕ) : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ m.choose ((p - 1) / 3) := (CharP.cast_eq_zero_iff F p _).mp h0
      have hle : (p - 1) / 3 ≤ m := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial hle
      have hdvd_fac : p ∣ m.factorial := by
        rw [← hfac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      exact (hp.dvd_factorial.mp hdvd_fac).not_gt (by omega)
    simp [hne, h1]
  · have h3nd : ¬ 3 ∣ (p - 1) := by omega
    simp [h3nd, h2]

/-- For prime `p ≥ 5`, `j = 1728` is supersingular iff `p % 4 = 3`, equivalently
`jacobiSym (-4) p = -1`. -/
private lemma isSupersingular_1728_iff_jacobiSym {F : Type*} [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p) :
    (∃ W : EllipticCurveF F, (let _ := W.property; W.val.j = 1728 ∧ W.val.IsSupersingular p)) ↔
      jacobiSym (-4) p = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0))
    omega
  let W₁ : WeierstrassCurve F := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W₁.Δ = 64 := by
    simp [W₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hEll : W₁.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ]
    have : (64 : F) = (2 : F) ^ 6 := by norm_num
    rw [this]; exact (pow_ne_zero 6 h2F).isUnit
  have hj1728 : W₁.j = 1728 := by
    have hc4 : W₁.c₄ = 48 := by
      simp [W₁, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      norm_num
    have h64 : (64 : F) ≠ 0 := by
      have : (64 : F) = (2 : F) ^ 6 := by norm_num
      rw [this]; exact pow_ne_zero 6 h2F
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ, hc4]
    field_simp [h64]
    norm_num
  have hiff1 :
      (∃ W : EllipticCurveF F, (let _ := W.property; W.val.j = 1728 ∧ W.val.IsSupersingular p)) ↔
      W₁.IsSupersingular p := by
    constructor
    · rintro ⟨W, hWj, hWss⟩
      let _ := W.property
      exact (isSupersingular_iff_of_j_eq (hWj.trans hj1728.symm)).mp hWss
    · intro hss
      exact ⟨⟨W₁, hEll⟩, hj1728, hss⟩
  rw [hiff1, isSupersingular_iff_coeff_eq_zero hp hp2 W₁ rfl rfl]
  have hf : (X ^ 3 + C W₁.a₂ * X ^ 2 + C W₁.a₄ * X + C W₁.a₆ : F[X]) =
      X * (X ^ 2 - 1) := by
    simp [W₁]; ring
  rw [hf]
  set m := (p - 1) / 2
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h2m : 2 * m = p - 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hjac : jacobiSym (-4) p = -1 ↔ p % 4 = 3 := by
    rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by norm_num, jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd,
      jacobiSym.sq_one' (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := Nat.le_of_dvd (by decide) h; omega)), mul_one, ZMod.χ₄_nat_mod_four]
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
    rcases h4 with h | h <;> simp [h]
  rw [hjac, mul_pow, ← h2m, two_mul, coeff_X_pow_mul]
  have hcoeff : ((X ^ 2 - 1 : F[X]) ^ m).coeff m =
      if 2 ∣ m then (-1 : F) ^ (m - m / 2) * ((m.choose (m / 2) : ℕ) : F) else 0 := by
    change (Polynomial.lcoeff F m) ((X ^ 2 - 1 : F[X]) ^ m) = _
    rw [sub_eq_add_neg, add_pow, map_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (Polynomial.lcoeff F m)
          ((X ^ 2 : F[X]) ^ j * (-1 : F[X]) ^ (m - j) * (m.choose j : F[X])) =
          if 2 * j = m then (-1 : F) ^ (m - j) * (m.choose j : F) else 0 := fun j _ ↦ by
      simp only [Polynomial.lcoeff_apply]
      rw [← pow_mul, ← C_1, ← C_neg, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul,
        mul_comm (X ^ (2 * j)), coeff_C_mul, coeff_X_pow]
      by_cases h : 2 * j = m
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with h2d
    · obtain ⟨k, hk⟩ := h2d
      have hkm : k ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
      rw [show m / 2 = k by omega, Finset.sum_eq_single k]
      · simp [hk.symm]
      · intro j _ hjk; simp [show 2 * j ≠ m by omega]
      · intro h; exact absurd hkm h
    · refine Finset.sum_eq_zero fun j _ ↦ by
        simp [show 2 * j ≠ m from fun heq ↦ h2d ⟨j, heq.symm⟩]
  rw [hcoeff]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
  rcases h4 with h1 | h3
  · have h2d : 2 ∣ m := by omega
    simp only [h2d, ↓reduceIte]
    have hne : ((m.choose (m / 2) : ℕ) : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ m.choose (m / 2) := (CharP.cast_eq_zero_iff F p _).mp h0
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self m 2)
      have hdvd_fac : p ∣ m.factorial := by
        rw [← hfac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      exact (hp.dvd_factorial.mp hdvd_fac).not_gt (by omega)
    have hprod : (-1 : F) ^ (m - m / 2) * ((m.choose (m / 2) : ℕ) : F) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne
    simp [hprod, h1]
  · have h2nd : ¬ 2 ∣ m := by omega
    simp [h2nd, h3]

/-- **Ordinary Burnside mass for prime `p ≥ 5` and even degree `r ≥ 2`**:
over a finite field `F` with `|F| = p ^ r`, the ordinary Burnside mass equals `ordHurwitzSum p r`.
-/
public theorem sum_two_div_autCard_ordinary_eq_of_even {F : Type*} [Field F] [Fintype F]
    [Fintype (IsoClass F)] {p r : ℕ} [DecidablePred fun c : IsoClass F ↦ c.IsSupersingular p]
    (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p) (hr : Even r) (hr0 : 0 < r)
    (hq : Fintype.card F = p ^ r) :
    ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
      (2 : ℚ) / (c.autCard : ℚ) = ordHurwitzSum p r := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  let Kbar := AlgebraicClosure F
  have hcharA : CharP Kbar p :=
    charP_of_injective_algebraMap (algebraMap F Kbar).injective p
  have h2A : (2 : Kbar) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff Kbar p 2).mp (by simpa using h0))
    omega
  have h3A : (3 : Kbar) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff Kbar p 3).mp (by simpa using h0))
    omega
  have h1728F : (1728 : F) ≠ 0 := by
    intro h0
    have h0' : (1728 : Kbar) = 0 := by
      rw [← map_ofNat (algebraMap F Kbar) 1728, h0, map_zero]
    have hfac : (1728 : Kbar) = (2 : Kbar) ^ 6 * (3 : Kbar) ^ 3 := by norm_num
    rw [hfac] at h0'
    exact mul_ne_zero (pow_ne_zero 6 h2A) (pow_ne_zero 3 h3A) h0'
  -- Supersingular `j`-invariants in `F`.
  let S_ss : Finset F := Finset.univ.filter fun j₀ : F ↦
    ∃ W : EllipticCurveF F, (let _ := W.property; W.val.j = j₀ ∧ W.val.IsSupersingular p)
  -- Express supersingular mass as `2 * S_ss.card`.
  have hss_mass :
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ) = 2 * (S_ss.card : ℚ) := by
    have hfib :
        ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p),
          (2 : ℚ) / (c.autCard : ℚ) =
        ∑ j₀ ∈ S_ss,
          ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.j = j₀),
            (2 : ℚ) / (c.autCard : ℚ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_ss]
        refine Quotient.inductionOn c fun E ↦ ?_
        let _ := E.property
        simp only [IsoClass.isSupersingular_mk, IsoClass.j_mk]
        constructor
        · intro hss
          exact ⟨E.val.j, ⟨E, rfl, hss⟩, rfl⟩
        · rintro ⟨j₀, ⟨W, hWj, hWss⟩, hEj⟩
          let _ := W.property
          exact (isSupersingular_iff_of_j_eq (hEj.trans hWj.symm)).mpr hWss
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.right.symm.trans h2.right)
    rw [hfib]
    have hconst : ∀ j₀ ∈ S_ss,
        ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.j = j₀),
          (2 : ℚ) / (c.autCard : ℚ) = 2 := fun j₀ _ ↦ sum_two_div_autCard_j_eq j₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Count `S_ss.card` via roots of `hassePoly Kbar p` fibered over `S_ss`.
  set R_H : Finset Kbar := (hassePoly Kbar p).roots.toFinset
  have hRH_card : R_H.card = (p - 1) / 2 := by
    have hnodup : (hassePoly Kbar p).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro α
      rw [Polynomial.count_roots]
      exact hassePoly_rootMultiplicity_le_one hp hp2 α
    rw [Multiset.toFinset_card_of_nodup hnodup,
      IsAlgClosed.card_roots_eq_natDegree, hassePoly_natDegree]
  -- Every root of `hassePoly Kbar p` has `j`-invariant in `F` (`j ^ (p ^ 2) = j` and `2 ∣ r`).
  have hpow_r : ∀ x : Kbar, x ^ (p ^ 2) = x → ∃ a : F, algebraMap F Kbar a = x := by
    intro x hx
    obtain ⟨k, rfl⟩ := hr
    have hxr : x ^ (p ^ (k + k)) = x := by
      rw [← two_mul]
      clear hr0 hq
      induction k with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]
    have hcardF : (Fintype.card F : ℕ) = p ^ (k + k) := hq
    set Q : Kbar[X] := X ^ Fintype.card F - X
    have hQne : Q ≠ 0 := by
      intro h0
      have h1 := congrArg (fun P : Kbar[X] ↦ P.coeff 1) h0
      simp only [Q, coeff_sub, coeff_X_pow, coeff_X_one, coeff_zero] at h1
      have hne1 : (1 : ℕ) ≠ Fintype.card F := (Fintype.one_lt_card (α := F)).ne
      simp [hne1] at h1
    have hQdeg : Q.natDegree ≤ Fintype.card F := by
      dsimp only [Q]
      have h1lt : 1 ≤ Fintype.card F := (Fintype.one_lt_card (α := F)).le
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (by simpa using h1lt))
    let imgF : Finset Kbar := Finset.univ.image (algebraMap F Kbar)
    have himg_card : imgF.card = Fintype.card F :=
      (Finset.card_image_of_injective _ (algebraMap F Kbar).injective).trans Finset.card_univ
    have himg_sub : imgF ⊆ Q.roots.toFinset := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, -, rfl⟩ := hy
      rw [Multiset.mem_toFinset, mem_roots hQne, IsRoot.def]
      simp only [Q, eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
    have hroots_le : Q.roots.toFinset.card ≤ Fintype.card F :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg)
    have hroots_eq : imgF = Q.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card]; exact hroots_le)
    have hx_mem : x ∈ imgF := by
      rw [hroots_eq, Multiset.mem_toFinset, mem_roots hQne, IsRoot.def]
      simp [Q, hcardF, hxr]
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hx_mem
    exact ⟨a, ha⟩
  -- Partition `R_H` by fibers `(jFiberPoly (algebraMap F Kbar j₀)).roots.toFinset`.
  have hRH_eq_biUnion :
      R_H = S_ss.biUnion (fun j₀ ↦ (jFiberPoly (algebraMap F Kbar j₀)).roots.toFinset) := by
    ext l
    simp only [R_H, Finset.mem_biUnion, Multiset.mem_toFinset]
    have hHne : hassePoly Kbar p ≠ 0 := hassePoly_monic.ne_zero
    constructor
    · intro hl
      rw [mem_roots hHne, IsRoot.def] at hl
      have hl0 : l ≠ 0 := fun h ↦ by simp [h, hassePoly_eval_zero] at hl
      have hl1 : l ≠ 1 := fun h ↦ hassePoly_eval_one_ne_zero hp hp2 (by simpa [h] using hl)
      have hEll : (freyCurve 1 (-l)).IsElliptic := by
        rw [isElliptic_freyCurve_iff_ne_zero h2A]
        exact ⟨one_ne_zero, neg_ne_zero.mpr hl0, fun h ↦ hl1 (by linear_combination -h)⟩
      have hss : (freyCurve 1 (-l)).IsSupersingular p :=
        (isSupersingular_freyCurve_iff_hassePoly_eval hp hp2 hl0 hl1).mpr hl
      have hjpow : (freyCurve 1 (-l)).j ^ (p ^ 2) = (freyCurve 1 (-l)).j := by
        have : ExpChar Kbar p := ExpChar.prime hp
        exact isSupersingular_j_pow_sq (freyCurve 1 (-l)) hss
      obtain ⟨j₀, hj₀⟩ := hpow_r _ hjpow
      have hj₀_mem : j₀ ∈ S_ss := by
        simp only [S_ss, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨W, hEll, hW⟩ := exists_curve_with_j j₀
        refine ⟨⟨W, hEll⟩, hW, ?_⟩
        rw [← W.isSupersingular_baseChange_iff Kbar]
        have hEqj : (W.baseChange Kbar).j = (freyCurve 1 (-l)).j := by
          change (W.map (algebraMap F Kbar)).j = _
          rw [WeierstrassCurve.map_j, hW, hj₀]
        exact (isSupersingular_iff_of_j_eq hEqj).mpr hss
      refine ⟨j₀, hj₀_mem, ?_⟩
      have hPne : jFiberPoly (algebraMap F Kbar j₀) ≠ 0 := by
        intro h0
        have := (jFiberPoly_natDegree hp hp5 (algebraMap F Kbar j₀)).right
        rw [h0, leadingCoeff_zero] at this
        have h256 : (256 : Kbar) ≠ 0 := by
          have : (256 : Kbar) = (2 : Kbar) ^ 8 := by norm_num
          rw [this]; exact pow_ne_zero 8 h2A
        exact h256 this.symm
      rw [mem_roots hPne, IsRoot.def, jFiberPoly]
      have hj_form : (freyCurve 1 (-l)).j =
          256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
        rw [freyCurve_j]
        have hd1 : (-l) ^ 2 * (1 + -l) ^ 2 = l ^ 2 * (l - 1) ^ 2 := by ring
        have hd2 : 1 + -l + (-l) ^ 2 = l ^ 2 - l + 1 := by ring
        simp only [one_pow, one_mul]
        rw [hd1, hd2]
      have hdenom : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hl0) (pow_ne_zero 2 (sub_ne_zero.mpr hl1))
      have hEq := hj₀.trans hj_form
      have hmul : algebraMap F Kbar j₀ * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3 := by
        rw [hEq, div_mul_cancel₀ _ hdenom]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
      linear_combination -hmul
    · rintro ⟨j₀, hj₀_mem, hlP⟩
      have hPne : jFiberPoly (algebraMap F Kbar j₀) ≠ 0 := by
        intro h0
        have := (jFiberPoly_natDegree hp hp5 (algebraMap F Kbar j₀)).right
        rw [h0, leadingCoeff_zero] at this
        have h256 : (256 : Kbar) ≠ 0 := by
          have : (256 : Kbar) = (2 : Kbar) ^ 8 := by norm_num
          rw [this]; exact pow_ne_zero 8 h2A
        exact h256 this.symm
      rw [mem_roots hPne, IsRoot.def] at hlP
      have h256 : (256 : Kbar) ≠ 0 := by
        have : (256 : Kbar) = (2 : Kbar) ^ 8 := by norm_num
        rw [this]; exact pow_ne_zero 8 h2A
      have hl0 : l ≠ 0 := fun h ↦ h256 (by simpa [h, jFiberPoly_eval_zero] using hlP)
      have hl1 : l ≠ 1 := fun h ↦ h256 (by simpa [h, jFiberPoly_eval_one] using hlP)
      have hEll : (freyCurve 1 (-l)).IsElliptic := by
        rw [isElliptic_freyCurve_iff_ne_zero h2A]
        exact ⟨one_ne_zero, neg_ne_zero.mpr hl0, fun h ↦ hl1 (by linear_combination -h)⟩
      have hj_eq : (freyCurve 1 (-l)).j = algebraMap F Kbar j₀ := by
        rw [freyCurve_j]
        have hdenom : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hl0) (pow_ne_zero 2 (sub_ne_zero.mpr hl1))
        simp only [jFiberPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X,
          eval_one] at hlP
        have hmul : 256 * (l ^ 2 - l + 1) ^ 3 = algebraMap F Kbar j₀ * (l ^ 2 * (l - 1) ^ 2) := by
          linear_combination hlP
        have hd1 : (-l) ^ 2 * (1 + -l) ^ 2 = l ^ 2 * (l - 1) ^ 2 := by ring
        have hd2 : 1 + -l + (-l) ^ 2 = l ^ 2 - l + 1 := by ring
        simp only [one_pow, one_mul]
        rw [hd1, hd2, div_eq_iff hdenom]
        linear_combination hmul
      simp only [S_ss, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
      obtain ⟨W, hWj, hWss⟩ := hj₀_mem
      let _ := W.property
      have hssA : (freyCurve 1 (-l)).IsSupersingular p := by
        have hEqj : (freyCurve 1 (-l)).j = (W.val.baseChange Kbar).j := by
          change _ = (W.val.map (algebraMap F Kbar)).j
          rw [WeierstrassCurve.map_j, hWj, hj_eq]
        exact (isSupersingular_iff_of_j_eq hEqj).mpr
          ((W.val.isSupersingular_baseChange_iff Kbar).mpr hWss)
      rw [mem_roots hHne, IsRoot.def]
      exact (isSupersingular_freyCurve_iff_hassePoly_eval hp hp2 hl0 hl1).mp hssA
  have hdisj : Set.PairwiseDisjoint (S_ss : Set F)
      (fun j₀ ↦ (jFiberPoly (algebraMap F Kbar j₀)).roots.toFinset) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    have h256 : (256 : Kbar) ≠ 0 := by
      have : (256 : Kbar) = (2 : Kbar) ^ 8 := by norm_num
      rw [this]; exact pow_ne_zero 8 h2A
    have hPne : ∀ a : Kbar, jFiberPoly a ≠ 0 := fun a h0 ↦ by
      have := (jFiberPoly_natDegree hp hp5 a).right
      rw [h0, leadingCoeff_zero] at this; exact h256 this.symm
    rw [Multiset.mem_toFinset, mem_roots (hPne _), IsRoot.def] at h1 h2
    have hl0 : l ≠ 0 := fun h ↦ h256 (by simpa [h, jFiberPoly_eval_zero] using h1)
    have hl1 : l ≠ 1 := fun h ↦ h256 (by simpa [h, jFiberPoly_eval_one] using h1)
    simp only [jFiberPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X,
      eval_one] at h1 h2
    have hdiff : (algebraMap F Kbar j₁ - algebraMap F Kbar j₂) * (l ^ 2 * (l - 1) ^ 2) = 0 := by
      linear_combination h2 - h1
    have hdenom : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hl0) (pow_ne_zero 2 (sub_ne_zero.mpr hl1))
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hdenom)
    exact hne ((algebraMap F Kbar).injective heq)
  have hsum_card : ((p - 1) / 2 : ℕ) =
      ∑ j₀ ∈ S_ss, (if j₀ = 0 then 2 else if j₀ = 1728 then 3 else 6) := by
    rw [← hRH_card, hRH_eq_biUnion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [card_roots_jFiberPoly hp hp5 (algebraMap F Kbar j₀)]
    have h0 : algebraMap F Kbar j₀ = 0 ↔ j₀ = 0 :=
      map_eq_zero_iff _ (algebraMap F Kbar).injective
    have h1728 : algebraMap F Kbar j₀ = 1728 ↔ j₀ = 1728 := by
      rw [show (1728 : Kbar) = algebraMap F Kbar 1728 from (map_ofNat _ 1728).symm]
      exact (algebraMap F Kbar).injective.eq_iff
    simp [h0, h1728]
  -- Evaluate the sum over `S_ss` using `0 ≠ 1728`.
  have hsum_Q : (((p - 1) / 2 : ℕ) : ℚ) =
      6 * (S_ss.card : ℚ) - (if (0 : F) ∈ S_ss then 4 else 0) -
        (if (1728 : F) ∈ S_ss then 3 else 0) := by
    have hcast : (((p - 1) / 2 : ℕ) : ℚ) =
        ∑ j₀ ∈ S_ss, (6 - (if j₀ = 0 then (4 : ℚ) else 0) -
          (if j₀ = 1728 then (3 : ℚ) else 0)) := by
      rw [hsum_card, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      by_cases hj0 : j₀ = 0
      · subst hj0; simp [h1728F.symm]; norm_num
      · by_cases hj1 : j₀ = 1728
        · subst hj1; simp [h1728F]; norm_num
        · simp [hj0, hj1]
    rw [hcast, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hhalf : (((p - 1) / 2 : ℕ) : ℚ) = ((p : ℚ) - 1) / 2 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have h1 : (p - 1) / 2 = k := by omega
    rw [h1, hk]; push_cast; ring
  have h0_val : (if (0 : F) ∈ S_ss then (4 : ℚ) else 0) =
      2 * (1 - (jacobiSym (-3) p : ℚ)) := by
    have hmem : (0 : F) ∈ S_ss ↔ jacobiSym (-3) p = -1 := by
      simp only [S_ss, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isSupersingular_zero_iff_jacobiSym hp hp5
    have hpm : jacobiSym (-3) p = 1 ∨ jacobiSym (-3) p = -1 := by
      have hne0 : jacobiSym (-3) p ≠ 0 := by
        rw [ne_eq, jacobiSym.eq_zero_iff]
        rintro ⟨-, hgcd⟩
        have : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := Nat.le_of_dvd (by decide) hd; omega
        exact hgcd (by simpa [Int.gcd, Nat.coprime_comm] using this)
      rcases jacobiSym.trichotomy (-3) p with h | h | h
      · exact absurd h hne0
      · left; exact h
      · right; exact h
    rcases hpm with h1 | hm1
    · have hnot : (0 : F) ∉ S_ss := by rw [hmem, h1]; decide
      simp [hnot, h1]
    · have hyes : (0 : F) ∈ S_ss := hmem.mpr hm1
      simp [hyes, hm1]; norm_num
  have h1728_val : (if (1728 : F) ∈ S_ss then (3 : ℚ) else 0) =
      (3 / 2 : ℚ) * (1 - (jacobiSym (-4) p : ℚ)) := by
    have hmem : (1728 : F) ∈ S_ss ↔ jacobiSym (-4) p = -1 := by
      simp only [S_ss, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isSupersingular_1728_iff_jacobiSym hp hp5
    have hpm : jacobiSym (-4) p = 1 ∨ jacobiSym (-4) p = -1 := by
      have hne0 : jacobiSym (-4) p ≠ 0 := by
        rw [ne_eq, jacobiSym.eq_zero_iff]
        rintro ⟨-, hgcd⟩
        have : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := Nat.le_of_dvd (by decide) hd; omega
        exact hgcd (by simpa [Int.gcd, Nat.coprime_comm] using this)
      rcases jacobiSym.trichotomy (-4) p with h | h | h
      · exact absurd h hne0
      · left; exact h
      · right; exact h
    rcases hpm with h1 | hm1
    · have hnot : (1728 : F) ∉ S_ss := by rw [hmem, h1]; decide
      simp [hnot, h1]
    · have hyes : (1728 : F) ∈ S_ss := hmem.mpr hm1
      simp [hyes, hm1]; norm_num
  have hord := two_mul_pow_sub_ordHurwitzSum_eq_of_even hp hr hr0
  simp only [hp5, ↓reduceIte] at hord
  have hsplit :
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ)) +
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ)) =
      2 * ((p ^ r : ℕ) : ℚ) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not, sum_two_div_autCard_eq, hq]
  rw [hss_mass] at hsplit
  rw [hhalf, h0_val, h1728_val] at hsum_Q
  linarith

end DeuringIgusa

end TauCeti.HassePolynomial
