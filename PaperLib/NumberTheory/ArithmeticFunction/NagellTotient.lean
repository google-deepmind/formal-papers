/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Data.ZMod.Units

/-!
# Nagell's Totient Function

This module develops **Nagell's totient function** $\theta(n, k)$ (Nagell 1923; Cohen 1960): for
$n \in \mathbb{Z}$ and $k \ge 1$, $\theta(n, k)$ counts residue classes
$x \in \mathbb{Z}/k\mathbb{Z}$ such that both $x$ and $n - x$ are coprime to $k$ (equivalently,
ordered unit pairs $(x, y) \in (\mathbb{Z}/k\mathbb{Z})^\times \times
(\mathbb{Z}/k\mathbb{Z})^\times$ with $x + y = n$ in $\mathbb{Z}/k\mathbb{Z}$), with
$\theta(n, 0) = 0$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Nat.nagellTotient`: computable definition of $\theta(n, k)$.
* `PaperLib.ArithmeticFunction.nagellTotient`: arithmetic-function wrapper
  $k \mapsto \theta(n, k)$ in `ArithmeticFunction ℕ`.

## Main results

* `PaperLib.Nat.nagellTotient_def`, `PaperLib.Nat.nagellTotient_zero_right`,
  `PaperLib.Nat.nagellTotient_one_right`: unfolding and boundary values at $k = 0, 1$.
* `PaperLib.Nat.nagellTotient_eq_card_filter`, `PaperLib.Nat.nagellTotient_eq_card_pairs`,
  `PaperLib.Nat.nagellTotient_eq_natCard_isUnit`, `PaperLib.Nat.nagellTotient_eq_natCard_sum_eq`:
  unit and ordered-pair counting characterizations for `[NeZero k]`.
* `PaperLib.Nat.nagellTotient_modEq`, `PaperLib.Nat.nagellTotient_neg`,
  `PaperLib.Nat.nagellTotient_zero_left`, `PaperLib.Nat.nagellTotient_le_totient`,
  `PaperLib.Nat.sum_range_nagellTotient`: congruence invariance, evenness, Euler-totient
  specialization and upper bound, and complete-residue sum identity $\sum_{a < k} \theta(a, k) =
  \varphi(k)^2$.
* `PaperLib.Nat.nagellTotient_mul`, `PaperLib.ArithmeticFunction.nagellTotient_def`,
  `PaperLib.ArithmeticFunction.nagellTotient_apply`,
  `PaperLib.ArithmeticFunction.isMultiplicative_nagellTotient`: coprime multiplicativity via
  `ZMod.chineseRemainder` and arithmetic-function API.
* `PaperLib.Nat.nagellTotient_prime_pow`, `PaperLib.Nat.nagellTotient_prime`: prime-power and
  prime closed-form evaluations.
* `PaperLib.Nat.nagellTotient_eq_prod_factorization`, `PaperLib.Nat.nagellTotient_of_squarefree`:
  prime-factorization Euler product and squarefree specialization.
* `PaperLib.Nat.nagellTotient_eq_of_gcd_eq`, `PaperLib.Nat.nagellTotient_gcd`,
  `PaperLib.Nat.nagellTotient_eq_totient_of_dvd`, `PaperLib.Nat.nagellTotient_eq_totient_iff`:
  Cohen evenness modulo $k$ (dependence through $\gcd(n, k)$) and equality with Euler's totient.
* `PaperLib.Nat.nagellTotient_pos_iff`, `PaperLib.Nat.nagellTotient_eq_zero_iff`: sharp parity
  criterion for positivity and vanishing.

## References

* T. Nagell, *Verallgemeinerung eines Fermatschen Satzes*, Arch. Math. Naturvidensk. **38** (1923),
  no. 2, 1–27.
* E. Cohen, *Nagell's totient function*, Math. Scand. **8** (1960), 55–58,
  `doi:10.7146/math.scand.a-10591`.
* H. L. Alder, *A generalization of the Euler $\varphi$-function*, Amer. Math. Monthly **65**
  (1958), no. 9, 690–692, `doi:10.2307/2308710`.
* G. K. White, *Iterations of generalized Euler functions*, Pacific J. Math. **12** (1962), no. 2,
  777–783, `doi:10.2140/pjm.1962.12.777`.
* P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, New York, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, Berlin–Heidelberg, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* L. Tóth, *Menon's identity and arithmetical sums representing functions of several variables*,
  Rend. Semin. Mat. Univ. Politec. Torino **69** (2011), 97–110, `arXiv:1103.5861`.
* Steven Brown, *Distance between consecutive elements of the multiplicative group of integers
  modulo $n$*, arXiv:2311.06873 (2023) (source licensed under CC BY 4.0).

## Tags

Nagell totient, Euler totient, arithmetic functions, multiplicative functions, modular units
-/

public section

namespace PaperLib

namespace Nat

section Basic

/-- Nagell's totient function $\theta(n, k)$: for $k = 0$ it takes the value $0$, and for $k \neq 0$
it counts residue classes $x \in \mathbb{Z}/k\mathbb{Z}$ such that both $x$ and $n - x$ are coprime
to $k$. -/
def nagellTotient (n : ℤ) (k : ℕ) : ℕ :=
  if hk : k = 0 then 0
  else
    let _ : NeZero k := ⟨hk⟩
    (Finset.univ.filter fun x : ZMod k ↦
      _root_.Nat.Coprime x.val k ∧ _root_.Nat.Coprime ((n : ZMod k) - x).val k).card

/-- Definitional unfolding of `PaperLib.Nat.nagellTotient`. -/
theorem nagellTotient_def (n : ℤ) (k : ℕ) :
    nagellTotient n k =
      if hk : k = 0 then 0
      else
        let _ : NeZero k := ⟨hk⟩
        (Finset.univ.filter fun x : ZMod k ↦
          _root_.Nat.Coprime x.val k ∧ _root_.Nat.Coprime ((n : ZMod k) - x).val k).card := by
  rfl

/-- At modulus $0$, Nagell's totient vanishes: `nagellTotient n 0 = 0`. -/
@[simp, grind =]
theorem nagellTotient_zero_right (n : ℤ) : nagellTotient n 0 = 0 := by
  rw [nagellTotient_def, dite_eq_left rfl]

/-- For a nonzero modulus `k`, `nagellTotient n k` equals the cardinality of the filtered `Finset`
of residue classes `x : ZMod k` with both `x.val` and `((n : ZMod k) - x).val` coprime to `k`. -/
theorem nagellTotient_eq_card_filter (n : ℤ) {k : ℕ} [NeZero k] :
    nagellTotient n k =
      (Finset.univ.filter fun x : ZMod k ↦
        _root_.Nat.Coprime x.val k ∧ _root_.Nat.Coprime ((n : ZMod k) - x).val k).card := by
  rw [nagellTotient_def, dite_eq_right (NeZero.ne k)]

/-- At modulus $1$, the unique residue class $0 \in \mathbb{Z}/1\mathbb{Z}$ satisfies both
coprimality conditions, so `nagellTotient n 1 = 1`. -/
@[simp, grind =]
theorem nagellTotient_one_right (n : ℤ) : nagellTotient n 1 = 1 := by
  rw [nagellTotient_eq_card_filter]
  have hfilt :
      (Finset.univ.filter fun x : ZMod 1 ↦
        _root_.Nat.Coprime x.val 1 ∧ _root_.Nat.Coprime ((n : ZMod 1) - x).val 1) =
        Finset.univ := by
    ext x
    simp
  rw [hfilt, Finset.card_univ, ZMod.card]

private lemma zmod_isUnit_iff_coprime_val {k : ℕ} [NeZero k] (x : ZMod k) :
    IsUnit x ↔ _root_.Nat.Coprime x.val k := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_iff_coprime x.val k

/-- For a nonzero modulus `k`, `nagellTotient n k` counts ordered pairs `(x, y) : ZMod k × ZMod k`
summing to `(n : ZMod k)` with both representatives coprime to `k`. -/
theorem nagellTotient_eq_card_pairs (n : ℤ) {k : ℕ} [NeZero k] :
    nagellTotient n k =
      (Finset.univ.filter fun p : ZMod k × ZMod k ↦
        p.1 + p.2 = (n : ZMod k) ∧ _root_.Nat.Coprime p.1.val k ∧
          _root_.Nat.Coprime p.2.val k).card := by
  rw [nagellTotient_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ (x, (n : ZMod k) - x)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨add_sub_cancel _ _, hx.1, hx.2⟩
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp2 : p.2 = (n : ZMod k) - p.1 := eq_sub_of_add_eq' hp.1
    refine ⟨p.1, ?_, Prod.ext rfl hp2.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.1, hp2 ▸ hp.2.2⟩

/-- For a nonzero modulus `k`, `nagellTotient n k` equals the `Nat.card` of the subtype of elements
`x : ZMod k` such that both `x` and `(n : ZMod k) - x` are units. -/
theorem nagellTotient_eq_natCard_isUnit (n : ℤ) {k : ℕ} [NeZero k] :
    nagellTotient n k = _root_.Nat.card {x : ZMod k // IsUnit x ∧ IsUnit ((n : ZMod k) - x)} := by
  classical
  rw [nagellTotient_eq_card_filter, _root_.Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp [zmod_isUnit_iff_coprime_val]

/-- For a nonzero modulus `k`, `nagellTotient n k` equals the `Nat.card` of the subtype of ordered
unit pairs `(x, y) : ZMod k × ZMod k` with `x + y = (n : ZMod k)`. -/
theorem nagellTotient_eq_natCard_sum_eq (n : ℤ) {k : ℕ} [NeZero k] :
    nagellTotient n k =
      _root_.Nat.card
        {p : ZMod k × ZMod k // p.1 + p.2 = (n : ZMod k) ∧ IsUnit p.1 ∧ IsUnit p.2} := by
  rw [nagellTotient_eq_natCard_isUnit]
  refine _root_.Nat.card_congr
    { toFun := fun ⟨x, hx, hnx⟩ ↦ ⟨(x, (n : ZMod k) - x), add_sub_cancel _ _, hx, hnx⟩
      invFun := fun ⟨p, hsum, hp1, hp2⟩ ↦ ⟨p.1, hp1, eq_sub_of_add_eq' hsum ▸ hp2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨p, hsum, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (eq_sub_of_add_eq' hsum).symm) }

/-- Congruence invariance of `PaperLib.Nat.nagellTotient` in its first argument: if
`n₁ ≡ n₂ [ZMOD (k : ℤ)]`, then `nagellTotient n₁ k = nagellTotient n₂ k`. -/
theorem nagellTotient_modEq {n₁ n₂ : ℤ} {k : ℕ} (h : n₁ ≡ n₂ [ZMOD (k : ℤ)]) :
    nagellTotient n₁ k = nagellTotient n₂ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · let _ : NeZero k := ⟨hk⟩
    have hcast : (n₁ : ZMod k) = (n₂ : ZMod k) := (ZMod.intCast_eq_intCast_iff n₁ n₂ k).mpr h
    rw [nagellTotient_eq_card_filter, nagellTotient_eq_card_filter, hcast]

/-- Evenness of `PaperLib.Nat.nagellTotient` in its first argument:
`nagellTotient (-n) k = nagellTotient n k`. -/
@[simp]
theorem nagellTotient_neg (n : ℤ) (k : ℕ) : nagellTotient (-n) k = nagellTotient n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · let _ : NeZero k := ⟨hk⟩
    rw [nagellTotient_eq_natCard_isUnit, nagellTotient_eq_natCard_isUnit]
    refine _root_.Nat.card_congr
      { toFun := fun ⟨x, hx, hnx⟩ ↦
          ⟨-x, hx.neg, by
            have hsub : (n : ZMod k) - (-x) = -(((-n : ℤ) : ZMod k) - x) := by push_cast; ring
            exact hsub ▸ hnx.neg⟩
        invFun := fun ⟨x, hx, hnx⟩ ↦
          ⟨-x, hx.neg, by
            have hsub : (((-n : ℤ) : ZMod k) - (-x)) = -((n : ZMod k) - x) := by push_cast; ring
            exact hsub ▸ hnx.neg⟩
        left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (neg_neg x)
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (neg_neg x) }

/-- At $n = 0$, Nagell's totient coincides with Euler's totient: `nagellTotient 0 k = k.totient`. -/
@[simp, grind =]
theorem nagellTotient_zero_left (k : ℕ) : nagellTotient 0 k = k.totient := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · let _ : NeZero k := ⟨hk⟩
    rw [nagellTotient_eq_natCard_isUnit, ← ZMod.card_units_eq_totient,
      ← _root_.Nat.card_eq_fintype_card]
    refine _root_.Nat.card_congr
      { toFun := fun ⟨x, hx, _⟩ ↦ hx.unit
        invFun := fun u ↦ ⟨(u : ZMod k), u.isUnit, by simp [u.isUnit.neg]⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Units.ext rfl }

/-- Nagell's totient is bounded above by Euler's totient: `nagellTotient n k ≤ k.totient`. -/
theorem nagellTotient_le_totient (n : ℤ) (k : ℕ) : nagellTotient n k ≤ k.totient := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · let _ : NeZero k := ⟨hk⟩
    rw [nagellTotient_eq_natCard_isUnit, ← ZMod.card_units_eq_totient,
      ← _root_.Nat.card_eq_fintype_card]
    exact _root_.Nat.card_le_card_of_injective (fun x ↦ x.property.1.unit) fun _ _ h ↦
      Subtype.ext (congrArg Units.val h)

/-- Summing Nagell's totient over a complete residue system modulo `k` yields `k.totient ^ 2`. -/
theorem sum_range_nagellTotient (k : ℕ) :
    ∑ a ∈ Finset.range k, nagellTotient (a : ℤ) k = k.totient ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · let _ : NeZero k := ⟨hk⟩
    have hsum_zmod :
        ∑ a ∈ Finset.range k, nagellTotient (a : ℤ) k =
          ∑ a : ZMod k, nagellTotient (a.val : ℤ) k := by
      refine Finset.sum_nbij (fun a : ℕ ↦ (a : ZMod k)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ ha₁ a₂ ha₂ h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at hv
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
      · intro a ha
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
    rw [hsum_zmod]
    let U : Finset (ZMod k) := Finset.univ.filter fun x : ZMod k ↦ _root_.Nat.Coprime x.val k
    have hU : U.card = k.totient := by
      rw [← ZMod.card_units_eq_totient]
      refine Finset.card_bij
        (fun x hx ↦ ((zmod_isUnit_iff_coprime_val x).mpr (Finset.mem_filter.mp hx).2).unit)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h) fun u _ ↦
        ⟨(u : ZMod k), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (zmod_isUnit_iff_coprime_val _).mp u.isUnit⟩, Units.ext rfl⟩
    have hfiber :
        ∀ a : ZMod k, nagellTotient (a.val : ℤ) k =
          ((U ×ˢ U).filter fun p : ZMod k × ZMod k ↦ p.1 + p.2 = a).card := by
      intro a
      rw [nagellTotient_eq_card_pairs]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, U,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      tauto
    simp_rw [hfiber]
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : ZMod k × ZMod k ↦ p.1 + p.2)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_product, hU, sq]

end Basic

section MultiplicativeAndPrimePow

/-- Coprime multiplicativity of `PaperLib.Nat.nagellTotient` in its modulus: if `k₁.Coprime k₂`,
then `nagellTotient n (k₁ * k₂) = nagellTotient n k₁ * nagellTotient n k₂`. -/
theorem nagellTotient_mul (n : ℤ) {k₁ k₂ : ℕ} (h : _root_.Nat.Coprime k₁ k₂) :
    nagellTotient n (k₁ * k₂) = nagellTotient n k₁ * nagellTotient n k₂ := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simp
  rcases eq_or_ne k₂ 0 with rfl | hk₂
  · simp
  let _ : NeZero k₁ := ⟨hk₁⟩
  let _ : NeZero k₂ := ⟨hk₂⟩
  let _ : NeZero (k₁ * k₂) := ⟨mul_ne_zero hk₁ hk₂⟩
  rw [nagellTotient_eq_natCard_isUnit, nagellTotient_eq_natCard_isUnit,
    nagellTotient_eq_natCard_isUnit, ← _root_.Nat.card_prod]
  let e : ZMod (k₁ * k₂) ≃+* ZMod k₁ × ZMod k₂ := ZMod.chineseRemainder h
  have he_isUnit : ∀ z : ZMod (k₁ * k₂), IsUnit (e z) ↔ IsUnit z := fun z ↦
    ⟨fun hz ↦ e.symm_apply_apply z ▸ e.symm.toRingHom.isUnit_map hz, e.toRingHom.isUnit_map⟩
  have he_intCast : e (n : ZMod (k₁ * k₂)) = ((n : ZMod k₁), (n : ZMod k₂)) := by
    rw [map_intCast]
    rfl
  refine _root_.Nat.card_congr
    { toFun := fun ⟨x, hx, hnx⟩ ↦
        have h1 : IsUnit (e x).1 ∧ IsUnit (e x).2 := Prod.isUnit_iff.mp ((he_isUnit x).mpr hx)
        have h2 : IsUnit ((n : ZMod k₁) - (e x).1) ∧ IsUnit ((n : ZMod k₂) - (e x).2) := by
          have hsub : IsUnit (e ((n : ZMod (k₁ * k₂)) - x)) := (he_isUnit _).mpr hnx
          rwa [map_sub, he_intCast, Prod.isUnit_iff] at hsub
        ⟨⟨(e x).1, h1.1, h2.1⟩, ⟨(e x).2, h1.2, h2.2⟩⟩
      invFun := fun ⟨⟨x₁, hx₁, hnx₁⟩, ⟨x₂, hx₂, hnx₂⟩⟩ ↦
        ⟨e.symm (x₁, x₂),
          (he_isUnit _).mp (by rw [e.apply_symm_apply, Prod.isUnit_iff]; exact ⟨hx₁, hx₂⟩),
          (he_isUnit _).mp (by
            rw [map_sub, he_intCast, e.apply_symm_apply, Prod.isUnit_iff]
            exact ⟨hnx₁, hnx₂⟩)⟩
      left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> simp }

/-- Closed-form prime-power evaluation of `PaperLib.Nat.nagellTotient`: for a prime `p` and
`1 ≤ e`, `nagellTotient n (p ^ e) = p ^ (e - 1) * (if (p : ℤ) ∣ n then p - 1 else p - 2)`. -/
theorem nagellTotient_prime_pow (n : ℤ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    nagellTotient n (p ^ e) = p ^ (e - 1) * (if (p : ℤ) ∣ n then p - 1 else p - 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let _ : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp.ne_zero⟩
  have hpe : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← _root_.Nat.sub_add_cancel he, pow_succ']
  let π : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hpi_cast : ∀ x : ZMod (p ^ e), π x = (x.val : ZMod p) := fun x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hisUnit_iff : ∀ x : ZMod (p ^ e), IsUnit x ↔ π x ≠ 0 := fun x ↦ by
    rw [zmod_isUnit_iff_coprime_val, _root_.Nat.coprime_pow_right_iff (by omega),
      _root_.Nat.coprime_comm, hp.coprime_iff_not_dvd, hpi_cast, ne_eq, ZMod.natCast_eq_zero_iff]
  have e1 :
      {x : ZMod (p ^ e) // IsUnit x ∧ IsUnit ((n : ZMod (p ^ e)) - x)} ≃
        {x : ZMod (p ^ e) // π x ≠ 0 ∧ π x ≠ (n : ZMod p)} :=
    { toFun := fun ⟨x, hx, hnx⟩ ↦
        ⟨x, (hisUnit_iff x).mp hx, fun hEq ↦ by
          have hsub : π ((n : ZMod (p ^ e)) - x) = 0 := by
            rw [map_sub, map_intCast, hEq, sub_self]
          exact (hisUnit_iff _).mp hnx hsub⟩
      invFun := fun ⟨x, hx0, hxn⟩ ↦
        ⟨x, (hisUnit_iff x).mpr hx0, (hisUnit_iff _).mpr (by
          rw [map_sub, map_intCast, sub_ne_zero]
          exact hxn.symm)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl }
  let S := {u : ZMod p // u ≠ 0 ∧ u ≠ (n : ZMod p)}
  have hpi_lift : ∀ (u : ZMod p) (q : ZMod (p ^ (e - 1))),
      π ((u.val + p * q.val : ℕ) : ZMod (p ^ e)) = u := fun u q ↦ by
    rw [map_natCast, _root_.Nat.cast_add, _root_.Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]
  have hlt_sum : ∀ (u : ZMod p) (q : ZMod (p ^ (e - 1))), u.val + p * q.val < p ^ e :=
    fun u q ↦ by
      have h1 : u.val < p := ZMod.val_lt u
      have h2 : q.val < p ^ (e - 1) := ZMod.val_lt q
      calc u.val + p * q.val < p + p * q.val := _root_.Nat.add_lt_add_right h1 _
      _ = p * (q.val + 1) := by ring
      _ ≤ p * p ^ (e - 1) := _root_.Nat.mul_le_mul_left p h2
      _ = p ^ e := hpe.symm
  have e2 : {x : ZMod (p ^ e) // π x ≠ 0 ∧ π x ≠ (n : ZMod p)} ≃ ZMod (p ^ (e - 1)) × S :=
    { toFun := fun ⟨x, hx0, hxn⟩ ↦
        ⟨((x.val / p : ℕ) : ZMod (p ^ (e - 1))), ⟨π x, hx0, hxn⟩⟩
      invFun := fun ⟨q, ⟨u, hu0, hun⟩⟩ ↦
        ⟨((u.val + p * q.val : ℕ) : ZMod (p ^ e)), by rwa [hpi_lift], by rwa [hpi_lift]⟩
      left_inv := fun ⟨x, _, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hlt_q : x.val / p < p ^ (e - 1) := by
          rw [_root_.Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← hpe]
          exact ZMod.val_lt x
        have hu_val : (π x).val = x.val % p := by rw [hpi_cast, ZMod.val_natCast]
        rw [ZMod.val_natCast_of_lt hlt_q, hu_val, _root_.Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun ⟨q, ⟨u, _, _⟩⟩ ↦ by
        apply Prod.ext
        · dsimp only
          rw [ZMod.val_natCast_of_lt (hlt_sum u q), _root_.Nat.add_mul_div_left _ _ hp.pos,
            _root_.Nat.div_eq_of_lt (ZMod.val_lt u), zero_add, ZMod.natCast_zmod_val]
        · exact Subtype.ext (hpi_lift u q) }
  have hS : _root_.Nat.card S = if (p : ℤ) ∣ n then p - 1 else p - 2 := by
    rw [_root_.Nat.card_eq_fintype_card, Fintype.card_subtype]
    split_ifs with hdvd
    · have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd
      have hfilt : (Finset.univ.filter fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ (n : ZMod p)) =
          Finset.univ \ {0} := by ext u; simp [hn0]
      rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        Finset.card_singleton]
    · have hn0 : (n : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hdvd
      have hfilt : (Finset.univ.filter fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ (n : ZMod p)) =
          Finset.univ \ {0, (n : ZMod p)} := by ext u; simp
      rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        Finset.card_pair hn0.symm]
  rw [nagellTotient_eq_natCard_isUnit, _root_.Nat.card_congr (e1.trans e2), _root_.Nat.card_prod,
    _root_.Nat.card_zmod, hS]

/-- Closed-form prime evaluation of `PaperLib.Nat.nagellTotient`: for a prime `p`,
`nagellTotient n p = if (p : ℤ) ∣ n then p - 1 else p - 2`. -/
theorem nagellTotient_prime (n : ℤ) {p : ℕ} (hp : p.Prime) :
    nagellTotient n p = if (p : ℤ) ∣ n then p - 1 else p - 2 := by
  simpa using nagellTotient_prime_pow n hp le_rfl

end MultiplicativeAndPrimePow

end Nat

namespace ArithmeticFunction

/-- Nagell's totient function $k \mapsto \theta(n, k)$ packaged as an element of
`ArithmeticFunction ℕ`. -/
def nagellTotient (n : ℤ) : _root_.ArithmeticFunction ℕ where
  toFun := PaperLib.Nat.nagellTotient n
  map_zero' := PaperLib.Nat.nagellTotient_zero_right n

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.nagellTotient`. -/
theorem nagellTotient_def (n : ℤ) :
    nagellTotient n = ⟨PaperLib.Nat.nagellTotient n, PaperLib.Nat.nagellTotient_zero_right n⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.ArithmeticFunction.nagellTotient` at `k : ℕ`. -/
@[simp, grind =]
theorem nagellTotient_apply (n : ℤ) (k : ℕ) :
    nagellTotient n k = PaperLib.Nat.nagellTotient n k := by
  rfl

/-- For every integer `n`, `PaperLib.ArithmeticFunction.nagellTotient n` is a multiplicative
arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_nagellTotient (n : ℤ) : (nagellTotient n).IsMultiplicative :=
  ⟨PaperLib.Nat.nagellTotient_one_right n, fun h ↦ PaperLib.Nat.nagellTotient_mul n h⟩

end ArithmeticFunction

namespace Nat

section EulerProductAndPositivity

/-- Prime-factorization Euler product for `PaperLib.Nat.nagellTotient`: for `k ≠ 0`,
`nagellTotient n k` factors over `k.primeFactors` as the product of its prime-power values. -/
theorem nagellTotient_eq_prod_factorization (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    nagellTotient n k =
      ∏ p ∈ k.primeFactors,
        p ^ (k.factorization p - 1) * (if (p : ℤ) ∣ n then p - 1 else p - 2) := by
  rw [← PaperLib.ArithmeticFunction.nagellTotient_apply,
    (PaperLib.ArithmeticFunction.isMultiplicative_nagellTotient n).multiplicative_factorization
      _ hk,
    Finsupp.prod, _root_.Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp
  have hpos : 1 ≤ k.factorization p := by
    have hne : k.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (_root_.Nat.support_factorization k ▸ hp)
    omega
  rw [PaperLib.ArithmeticFunction.nagellTotient_apply, nagellTotient_prime_pow n hprime hpos]

/-- Specialization of `PaperLib.Nat.nagellTotient_eq_prod_factorization` to squarefree moduli
`k`: `nagellTotient n k = ∏ p ∈ k.primeFactors, (if (p : ℤ) ∣ n then p - 1 else p - 2)`. -/
theorem nagellTotient_of_squarefree (n : ℤ) {k : ℕ} (hk : Squarefree k) :
    nagellTotient n k =
      ∏ p ∈ k.primeFactors, (if (p : ℤ) ∣ n then p - 1 else p - 2) := by
  rw [nagellTotient_eq_prod_factorization n hk.ne_zero]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hle : k.factorization p ≤ 1 := hk.natFactorization_le_one p
  have hne : k.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (_root_.Nat.support_factorization k ▸ hp)
  have hfac : k.factorization p = 1 := by omega
  simp [hfac]

/-- Nagell's totient is an even function modulo `k` in Cohen's sense: it depends on `n` only
through `Int.gcd n k`. -/
theorem nagellTotient_eq_of_gcd_eq {n₁ n₂ : ℤ} {k : ℕ} (h : Int.gcd n₁ k = Int.gcd n₂ k) :
    nagellTotient n₁ k = nagellTotient n₂ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [nagellTotient_eq_prod_factorization n₁ hk, nagellTotient_eq_prod_factorization n₂ hk]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpk : (p : ℤ) ∣ (k : ℤ) :=
      Int.natCast_dvd_natCast.mpr (_root_.Nat.dvd_of_mem_primeFactors hp)
    have hiff : (p : ℤ) ∣ n₁ ↔ (p : ℤ) ∣ n₂ := by
      have h1 : (p : ℤ) ∣ n₁ ↔ p ∣ Int.gcd n₁ k :=
        (Int.dvd_gcd_iff.trans (and_iff_left hpk)).symm
      have h2 : (p : ℤ) ∣ n₂ ↔ p ∣ Int.gcd n₂ k :=
        (Int.dvd_gcd_iff.trans (and_iff_left hpk)).symm
      rw [h1, h2, h]
    simp [hiff]

/-- Reduction of the first argument to its greatest common divisor with the modulus:
`nagellTotient (Int.gcd n k : ℤ) k = nagellTotient n k`. -/
theorem nagellTotient_gcd (n : ℤ) (k : ℕ) :
    nagellTotient (Int.gcd n k : ℤ) k = nagellTotient n k := by
  refine nagellTotient_eq_of_gcd_eq ?_
  rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast,
    _root_.Nat.gcd_eq_left (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n k))]

/-- If `(k : ℤ) ∣ n`, then Nagell's totient equals Euler's totient:
`nagellTotient n k = k.totient`. -/
theorem nagellTotient_eq_totient_of_dvd {n : ℤ} {k : ℕ} (h : (k : ℤ) ∣ n) :
    nagellTotient n k = k.totient := by
  rw [nagellTotient_modEq (Int.modEq_zero_iff_dvd.mpr h), nagellTotient_zero_left]

/-- Characterization of equality between Nagell's totient and Euler's totient for `k ≠ 0`:
`nagellTotient n k = k.totient` if and only if every prime factor of `k` divides `n`. -/
theorem nagellTotient_eq_totient_iff (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    nagellTotient n k = k.totient ↔ ∀ p ∈ k.primeFactors, (p : ℤ) ∣ n := by
  rw [nagellTotient_eq_prod_factorization n hk]
  have htot : k.totient = ∏ p ∈ k.primeFactors, p ^ (k.factorization p - 1) * (p - 1) := by
    rw [← nagellTotient_zero_left, nagellTotient_eq_prod_factorization 0 hk]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [htot]
  constructor
  · intro heq p hp
    by_contra hndvd
    have hprime : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp
    have hlt :
        ∏ q ∈ k.primeFactors,
            q ^ (k.factorization q - 1) * (if (q : ℤ) ∣ n then q - 1 else q - 2) <
          ∏ q ∈ k.primeFactors, q ^ (k.factorization q - 1) * (q - 1) := by
      rw [← Finset.mul_prod_erase k.primeFactors
          (fun q ↦ q ^ (k.factorization q - 1) * (if (q : ℤ) ∣ n then q - 1 else q - 2)) hp,
        ← Finset.mul_prod_erase k.primeFactors
          (fun q ↦ q ^ (k.factorization q - 1) * (q - 1)) hp]
      have hp_lt :
          p ^ (k.factorization p - 1) * (if (p : ℤ) ∣ n then p - 1 else p - 2) <
            p ^ (k.factorization p - 1) * (p - 1) := by
        rw [ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim]
        have h2 : 2 ≤ p := hprime.two_le
        exact _root_.Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hprime.pos _)
      have hrest_le :
          ∏ q ∈ k.primeFactors.erase p,
              q ^ (k.factorization q - 1) * (if (q : ℤ) ∣ n then q - 1 else q - 2) ≤
            ∏ q ∈ k.primeFactors.erase p, q ^ (k.factorization q - 1) * (q - 1) := by
        refine Finset.prod_le_prod fun q _ ↦ _root_.Nat.mul_le_mul_left _ ?_
        split_ifs <;> omega
      have hrest_pos :
          0 < ∏ q ∈ k.primeFactors.erase p, q ^ (k.factorization q - 1) * (q - 1) := by
        refine Finset.prod_pos fun q hq ↦ ?_
        have hqp : q.Prime := _root_.Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
        have h2 : 2 ≤ q := hqp.two_le
        exact _root_.Nat.mul_pos (pow_pos hqp.pos _) (by omega)
      calc
        _ ≤ p ^ (k.factorization p - 1) * (if (p : ℤ) ∣ n then p - 1 else p - 2) *
              ∏ q ∈ k.primeFactors.erase p, q ^ (k.factorization q - 1) * (q - 1) :=
            _root_.Nat.mul_le_mul_left _ hrest_le
        _ < _ := _root_.Nat.mul_lt_mul_of_pos_right hp_lt hrest_pos
    exact hlt.ne heq
  · intro hall
    exact Finset.prod_congr rfl fun p hp ↦ by simp [hall p hp]

/-- Sharp positivity criterion for `PaperLib.Nat.nagellTotient`: for `k ≠ 0`, `nagellTotient n k`
is strictly positive if and only if whenever `2 ∣ k`, `n` is even. -/
theorem nagellTotient_pos_iff (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    0 < nagellTotient n k ↔ (2 ∣ k → (2 : ℤ) ∣ n) := by
  rw [nagellTotient_eq_prod_factorization n hk]
  constructor
  · intro hpos h2k
    have h2mem : 2 ∈ k.primeFactors :=
      _root_.Nat.mem_primeFactors.mpr ⟨_root_.Nat.prime_two, h2k, hk⟩
    by_contra hndvd
    have hzero :
        2 ^ (k.factorization 2 - 1) * (if (2 : ℤ) ∣ n then 2 - 1 else 2 - 2) = 0 := by
      simp [hndvd]
    have hprod0 := Finset.prod_eq_zero
      (f := fun p ↦ p ^ (k.factorization p - 1) * (if (p : ℤ) ∣ n then p - 1 else p - 2))
      h2mem hzero
    omega
  · intro h2
    refine Finset.prod_pos fun p hp ↦ ?_
    have hprime : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp
    refine _root_.Nat.mul_pos (pow_pos hprime.pos _) ?_
    split_ifs with hdvd
    · have := hprime.two_le; omega
    · have hp2 : p ≠ 2 := by
        rintro rfl
        exact hdvd (h2 (_root_.Nat.dvd_of_mem_primeFactors hp))
      have := hprime.two_le; omega

/-- Sharp vanishing criterion for `PaperLib.Nat.nagellTotient`: for `k ≠ 0`,
`nagellTotient n k = 0` if and only if `k` is even and `n` is odd. -/
theorem nagellTotient_eq_zero_iff (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    nagellTotient n k = 0 ↔ 2 ∣ k ∧ ¬ (2 : ℤ) ∣ n := by
  rw [← not_iff_not, ← ne_eq, ← _root_.Nat.pos_iff_ne_zero, nagellTotient_pos_iff n hk]
  tauto

end EulerProductAndPositivity

section Examples

example :
    nagellTotient 0 6 = 2 ∧
    nagellTotient 2 6 = 1 ∧
    nagellTotient 1 6 = 0 ∧
    nagellTotient 2 12 = 2 ∧
    nagellTotient 2 15 = 3 ∧
    nagellTotient 3 15 = 6 ∧
    nagellTotient 2 30 = 3 := by
  have h06 : nagellTotient 0 6 = 2 := by rw [nagellTotient_zero_left]; decide
  have h26 : nagellTotient 2 6 = 1 := by
    have h := nagellTotient_mul 2 (show _root_.Nat.Coprime 2 3 by decide)
    rw [nagellTotient_prime 2 _root_.Nat.prime_two,
      nagellTotient_prime 2 _root_.Nat.prime_three] at h
    simpa using h
  have h16 : nagellTotient 1 6 = 0 :=
    (nagellTotient_eq_zero_iff 1 (by decide)).mpr ⟨by decide, by decide⟩
  have h212 : nagellTotient 2 12 = 2 := by
    have h := nagellTotient_mul 2 (show _root_.Nat.Coprime (2 ^ 2) 3 by decide)
    rw [nagellTotient_prime_pow 2 _root_.Nat.prime_two (by decide),
      nagellTotient_prime 2 _root_.Nat.prime_three] at h
    simpa using h
  have h215 : nagellTotient 2 15 = 3 := by
    have h := nagellTotient_mul 2 (show _root_.Nat.Coprime 3 5 by decide)
    rw [nagellTotient_prime 2 _root_.Nat.prime_three,
      nagellTotient_prime 2 _root_.Nat.prime_five] at h
    simpa using h
  have h315 : nagellTotient 3 15 = 6 := by
    have h := nagellTotient_mul 3 (show _root_.Nat.Coprime 3 5 by decide)
    rw [nagellTotient_prime 3 _root_.Nat.prime_three,
      nagellTotient_prime 3 _root_.Nat.prime_five] at h
    simpa using h
  have h230 : nagellTotient 2 30 = 3 := by
    have h := nagellTotient_mul 2 (show _root_.Nat.Coprime 2 15 by decide)
    rw [nagellTotient_prime 2 _root_.Nat.prime_two, h215] at h
    simpa using h
  exact ⟨h06, h26, h16, h212, h215, h315, h230⟩

end Examples

end Nat

end PaperLib
