/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PaperLib.FieldTheory.Finite.DiagonalPowerSum
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import PaperLib.NumberTheory.MulChar.DavenportHasse

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import PaperLib.FieldTheory.Finite.SubfieldLattice
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# $(p, r)$-Admissible Gauss Sums, Unit Diagonal Zero Loci, and Odd Dirichlet $L(1, \psi)$

This module evaluates pure Gauss sums associated with $(p, r)$-admissible exponents over finite
fields (Davenport–Hasse 1935; Wolfmann 1992; Lidl–Niederreiter 1997, Chapter 5; Oliveira 2021),
derives the closed integer formula for unit solutions to homogeneous diagonal equations
$\sum_{i=1}^k x_i^d = 0$ in $(F^\times)^k$, and proves the finite character-sum formula for
$L(1, \psi)$ of an odd primitive Dirichlet character via Abel's radial limit theorem (Washington
1997, Theorem 4.9):

1. **Subfield trace compatibility and skew-Frobenius units**:
   lifting `FiniteField.traceAddChar p K` along `Algebra.trace K F` for an intermediate field
   $K / \mathbb{F}_p$ recovers `FiniteField.traceAddChar p F`, and any finite field $K$ of
   characteristic $p$ and cardinality $p^{2r}$ ($r > 0$) admits a unit $w \in K^\times$ with
   $w^{p^r} = -w$.
2. **Pure $(p, r)$-admissible Gauss sums and Davenport–Hasse lifting**:
   for $d$ $(p, r)$-admissible, any nontrivial $d$-torsion character $\chi$ on $K$ ($|K| = p^{2r}$)
   satisfies $g(\chi, \psi_K) = p^r \chi(w)$; lifting to $F$ ($|F| = p^s$, $d > 2$,
   $d \mid |F| - 1$) via Davenport–Hasse yields $\chi_0$ of order $d$ and $\varepsilon$
   ($\varepsilon^d = 1$) with $g(\chi_0^j, \psi_F) = -(-1)^{s / (2r)} p^{s / 2} \varepsilon^j$ for
   all $1 \le j < d$.
3. **Unit zero-locus formula for $(p, r)$-admissible diagonal equations**:
   character orthogonality and fiber counting over $F^\times \to \mu_d(\mathbb{C})$ yield the exact
   identity $|F| \cdot N^* = (|F| - 1)^k + \frac{|F| - 1}{d} A^k + \frac{(|F| - 1)(d - 1)}{d} B^k$
   in $\mathbb{Z}$, instantiated on `GaloisField 3 2` ($d = 4, k = 2 \implies N^* = 32$) and
   `GaloisField 2 2` ($d = 3 \implies N^* = 9$ at $k = 2$ and $N^* = 0$ at $k = 3$).
4. **Finite evaluation of $L(1, \psi)$ for odd primitive Dirichlet characters**:
   bounded partial sums, summation by parts with uniform Tannery domination as $\delta \to 0^+$,
   Fourier inversion on $\mathbb{Z}/f\mathbb{Z}$, and Abel's radial limit theorem on
   $\sum_{n \ge 0} (\psi(n) / n) r^n$ evaluate $L(1, \psi)$ as a finite sum over $0 \le c < f$.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `FiniteField.traceLift_traceAddChar`,
  `FiniteField.exists_unit_pow_eq_neg_of_card_eq_pow_two_mul`: relative trace-lift compatibility for
  `FiniteField.traceAddChar` and existence of skew-Frobenius units $w^{p^r} = -w$.
- `FiniteField.gaussSum_of_isPAdmissible_sub`, `FiniteField.gaussSum_pow_of_isPAdmissible`:
  quadratic-extension evaluation $g(\chi, \psi_K) = p^r \chi(w)$ and Davenport–Hasse lift
  $g(\chi_0^j, \psi_F) = -(-1)^{s / (2r)} p^{s / 2} \varepsilon^j$.
- `FiniteField.card_units_diagPowerSum_eq_zero_of_isPAdmissible`,
  `FiniteField.card_units_diagPowerSum_eq_zero_galoisField_nine`,
  `FiniteField.card_units_diagPowerSum_eq_zero_galoisField_four`: unit zero-locus formula for
  $(p, r)$-admissible diagonal equations and concrete evaluations over $\mathbb{F}_9$ and
  $\mathbb{F}_4$.
- `DirichletCharacter.norm_sum_range_le`, `DirichletCharacter.tendsto_sum_range_div`,
  `DirichletCharacter.LFunction_apply_one_eq_of_isPrimitive_of_odd`: partial-sum bound, conditional
  convergence of $\sum \psi(n)/n$ to $L(1, \psi)$, and finite sum evaluation for odd primitive
  Dirichlet characters.

## References

- H. Davenport and H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen
  Fällen*, J. Reine Angew. Math. **172** (1935), 151–182, doi:10.1515/crll.1935.172.151.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990, doi:10.1007/978-1-4757-2103-4,
  ISBN 0-387-97329-X.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, Ch. 5, doi:10.1017/cbo9780511525926.
- J. A. Oliveira, *On diagonal equations over finite fields*, Finite Fields Appl. **76** (2021),
  101927, doi:10.1016/j.ffa.2021.101927.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York, 1997, Theorem 4.9, doi:10.1007/978-1-4612-1934-7,
  ISBN 978-1-4612-7346-2.
- J. Wolfmann, *The number of solutions of certain diagonal equations over finite fields*,
  J. Number Theory **42** (1992), no. 3, 247–257, doi:10.1016/0022-314x(92)90091-3.
* Neranga Fernando, Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite
  fields*, arXiv:2606.01037 (2026) (source licensed under CC BY 4.0).

## Tags

finite field, Gauss sum, Davenport-Hasse, diagonal equation, Dirichlet L-function
-/

public section

open Finset
open scoped Topology

/-! ### 1. Subfield Trace Compatibility and Pure $(p, r)$-Admissible Gauss Sums -/

namespace FiniteField

private lemma traceAddChar_apply_of_algebra (p : ℕ) [NeZero p] {L : Type*} [Field L] [CharP L p]
    [alg : Algebra (ZMod p) L] (x : L) :
    traceAddChar p L x = ZMod.stdAddChar (Algebra.trace (ZMod p) L x) := by
  rw [traceAddChar_apply]
  have halg : ZMod.algebra L p = alg :=
    Algebra.algebra_ext _ _ fun c ↦ by
      rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast]
  subst halg
  rfl

private lemma finrank_zmod_eq_of_card_eq_pow {K : Type*} [Field K] [Fintype K] {p n : ℕ}
    [hp : Fact p.Prime] [Algebra (ZMod p) K] (hcard : Fintype.card K = p ^ n) :
    Module.finrank (ZMod p) K = n := by
  have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
  rw [ZMod.card p, hcard] at h1
  exact (Nat.pow_right_injective hp.out.two_le h1).symm

private lemma sum_units_eq_sum_erase_zero {K M : Type*} [DivisionRing K] [Fintype K]
    [DecidableEq K] [AddCommMonoid M] (f : K → M) :
    (∑ a : Kˣ, f (a : K)) = ∑ a ∈ Finset.univ.erase (0 : K), f a :=
  Finset.sum_bij' (fun (a : Kˣ) _ ↦ (a : K))
    (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
    (fun a _ ↦ Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Units.ext rfl)
    (fun _ ha ↦ Units.val_mk0 (Finset.mem_erase.mp ha).1) (fun _ _ ↦ rfl)

/-- Lifting `FiniteField.traceAddChar p K` along `Algebra.trace K F` for any intermediate field `K`
of `F / ZMod p` recovers `FiniteField.traceAddChar p F`. -/
theorem traceLift_traceAddChar (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [CharP F p]
    [Algebra (ZMod p) F] (K : IntermediateField (ZMod p) F) [CharP K p] :
    (traceAddChar p K).traceLift F = traceAddChar p F := by
  classical
  ext x
  rw [AddChar.traceLift_apply, traceAddChar_apply_of_algebra p, traceAddChar_apply_of_algebra p,
    Algebra.trace_trace (R := ZMod p) (S := K) (T := F)]

/-- Every finite field `K` of characteristic `p` and cardinality `p ^ (2 * r)` (`r > 0`) contains a
unit `w : Kˣ` satisfying `w ^ (p ^ r) = -w`. -/
theorem exists_unit_pow_eq_neg_of_card_eq_pow_two_mul {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [CharP K p] (hr : 0 < r) (hcard : Fintype.card K = p ^ (2 * r)) :
    ∃ w : Kˣ, (w : K) ^ p ^ r = -(w : K) := by
  classical
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  by_cases hp2 : p = 2
  · refine ⟨1, ?_⟩
    subst hp2
    simp [CharTwo.neg_eq]
  · let _ : Algebra (ZMod p) K := ZMod.algebra K p
    have hfinK : Module.finrank (ZMod p) K = 2 * r := finrank_zmod_eq_of_card_eq_pow hcard
    let K₀ := IntermediateField.frobeniusPow (ZMod p) K r
    have hfinK₀ : Module.finrank (ZMod p) K₀ = r :=
      IntermediateField.finrank_frobeniusPow_of_dvd (hfinK ▸ dvd_mul_left r 2)
    have hcardK₀ : Fintype.card K₀ = p ^ r := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K₀), ZMod.card p, hfinK₀]
    have hfin_ext : Module.finrank K₀ K = 2 := by
      have hmul := Module.finrank_mul_finrank (ZMod p) K₀ K
      rw [hfinK₀, hfinK, mul_comm 2 r] at hmul
      exact Nat.eq_of_mul_eq_mul_left hr hmul
    have hker_pos : 0 < Module.finrank K₀ (LinearMap.ker (Algebra.trace K₀ K)) := by
      rw [FiniteField.finrank_ker_trace, hfin_ext]
      omega
    have hker_ne : LinearMap.ker (Algebra.trace K₀ K) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨Units.mk0 w₀ hw₀_ne, ?_⟩
    have htr0 : algebraMap K₀ K (Algebra.trace K₀ K w₀) = 0 := by
      rw [LinearMap.mem_ker.mp hw₀_mem, map_zero]
    rw [FiniteField.algebraMap_trace_eq_sum_pow K₀ K w₀, hfin_ext, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card, hcardK₀] at htr0
    exact eq_neg_of_add_eq_zero_right htr0

private lemma inner_traceAddChar_sum_units {K : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (K₀ : IntermediateField (ZMod p) K) [Fintype K₀] [DecidableEq K₀] [CharP K₀ p] (x : K) :
    (∑ a : K₀ˣ, traceAddChar p K ((a : K) * x)) =
      -1 + if Algebra.trace K₀ K x = 0 then (Fintype.card K₀ : ℂ) else 0 := by
  classical
  have hterm : ∀ a : K₀, traceAddChar p K ((a : K) * x) =
      traceAddChar p K₀ (a * Algebra.trace K₀ K x) := fun a ↦ by
    rw [traceAddChar_apply_of_algebra p, traceAddChar_apply_of_algebra p,
      ← Algebra.trace_trace (R := ZMod p) (S := K₀) (T := K),
      show (a : K) * x = a • x from rfl, LinearMap.map_smul, smul_eq_mul]
  have hsplit : (∑ a : K₀ˣ, traceAddChar p K ((a : K) * x)) =
      (∑ a : K₀, traceAddChar p K₀ (a * Algebra.trace K₀ K x)) - 1 := by
    have htot := Finset.add_sum_erase Finset.univ
      (fun a : K₀ ↦ traceAddChar p K₀ (a * Algebra.trace K₀ K x)) (Finset.mem_univ (0 : K₀))
    rw [zero_mul, (traceAddChar p K₀).map_zero_eq_one] at htot
    have hbij : (∑ a : K₀ˣ, traceAddChar p K ((a : K) * x)) =
        ∑ a ∈ Finset.univ.erase (0 : K₀), traceAddChar p K₀ (a * Algebra.trace K₀ K x) := by
      simp_rw [hterm]
      exact sum_units_eq_sum_erase_zero (fun a : K₀ ↦ traceAddChar p K₀ (a * Algebra.trace K₀ K x))
    rw [hbij]
    exact eq_sub_of_add_eq' htot
  rw [hsplit]
  split_ifs with htx
  · simp only [htx, mul_zero, (traceAddChar p K₀).map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  · have hprim := isPrimitive_traceAddChar p K₀
    have hsum0 : ∑ a : K₀, traceAddChar p K₀ (a * Algebra.trace K₀ K x) = 0 := by
      simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (hprim htx)
    rw [hsum0]
    ring

/-- **Pure `(p, r)`-admissible Gauss sum over the quadratic base field `K` (`|K| = p ^ (2 * r)`)**:
for `d` `(p, r)`-admissible, `χ ≠ 1` with `χ ^ d = 1`, and `w : Kˣ` satisfying `w ^ (p ^ r) = -w`,
`gaussSum χ (traceAddChar p K) = (p : ℂ) ^ r * χ w`. -/
theorem gaussSum_of_isPAdmissible_sub {K : Type*} [Field K] [Fintype K] {p r d : ℕ} [NeZero p]
    [CharP K p] (hcard : Fintype.card K = p ^ (2 * r)) (hadm : Nat.IsPAdmissible p r d)
    {χ : MulChar K ℂ} (hχ_ne : χ ≠ 1) (hχ_d : χ ^ d = 1)
    {w : Kˣ} (hw : (w : K) ^ p ^ r = -(w : K)) :
    gaussSum χ (traceAddChar p K) = (p : ℂ) ^ r * χ (w : K) := by
  classical
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hfinK : Module.finrank (ZMod p) K = 2 * r := finrank_zmod_eq_of_card_eq_pow hcard
  let K₀ := IntermediateField.frobeniusPow (ZMod p) K r
  have : CharP K₀ p := (RingHom.charP_iff_charP (algebraMap K₀ K) p).mpr ‹_›
  have hfinK₀ : Module.finrank (ZMod p) K₀ = r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (hfinK ▸ dvd_mul_left r 2)
  set q₀ := p ^ r
  have hcardK₀ : Fintype.card K₀ = q₀ := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K₀), ZMod.card p, hfinK₀]
  have hq₀_gt : 1 < q₀ := hcardK₀ ▸ Fintype.one_lt_card
  have hfin_ext : Module.finrank K₀ K = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K₀ K
    rw [hfinK₀, hfinK, mul_comm 2 r] at hmul
    exact Nat.eq_of_mul_eq_mul_left hadm.pos hmul
  -- Step 1: `χ` is trivial on `K₀ˣ` because `N_{K/K₀}(x) = x^(q₀+1)` and `d ∣ q₀ + 1`.
  have hχ_K₀ : ∀ a : K₀ˣ, χ (a : K) = 1 := by
    intro a
    obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective K₀ K a
    have ha_norm : (a : K) = algebraMap K₀ K (Algebra.norm K₀ (x : K)) := by
      rw [← hx]
      rfl
    have hdiv : (Nat.card K - 1) / (Nat.card K₀ - 1) = q₀ + 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hcardK₀,
        show p ^ (2 * r) - 1 = (q₀ + 1) * (q₀ - 1) by
          dsimp only [q₀]
          rw [mul_comm 2 r, pow_mul]
          simpa only [one_pow] using Nat.sq_sub_sq (p ^ r) 1,
        Nat.mul_div_cancel _ (by omega)]
    rw [ha_norm, FiniteField.algebraMap_norm_eq_pow, hdiv]
    obtain ⟨m, hm⟩ := hadm.dvd
    rw [hm, map_pow, pow_mul, ← MulChar.pow_apply_coe, hχ_d, MulChar.one_apply_coe, one_pow]
  -- Step 2: `ker(Tr_{K/K₀}) = K₀ · w`.
  have htr_w : Algebra.trace K₀ K (w : K) = 0 := by
    apply (algebraMap K₀ K).injective
    rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow K₀ K (w : K), hfin_ext,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one,
      Nat.card_eq_fintype_card, hcardK₀, hw, add_neg_cancel]
  have hker_eq : LinearMap.ker (Algebra.trace K₀ K) = Submodule.span K₀ {(w : K)} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact htr_w
    · rw [finrank_span_singleton w.ne_zero, FiniteField.finrank_ker_trace, hfin_ext]
  have htr_zero_iff : ∀ x : K, Algebra.trace K₀ K x = 0 ↔ ∃ c : K₀, (c : K) * (w : K) = x :=
    fun x ↦ by rw [← LinearMap.mem_ker, hker_eq, Submodule.mem_span_singleton]; rfl
  -- Step 3: Average `g(χ, ψ_K)` over `K₀ˣ` and evaluate the trace-zero kernel sum.
  have hcard_u : (Fintype.card K₀ˣ : ℂ) = (q₀ : ℂ) - 1 := by
    rw [Fintype.card_units, hcardK₀, Nat.cast_sub (by omega), Nat.cast_one]
  have hmain : ((q₀ : ℂ) - 1) * gaussSum χ (traceAddChar p K) =
      (q₀ : ℂ) * ((q₀ : ℂ) - 1) * χ (w : K) := by
    calc ((q₀ : ℂ) - 1) * gaussSum χ (traceAddChar p K)
        = ∑ _ : K₀ˣ, gaussSum χ (traceAddChar p K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_u]
      _ = ∑ a : K₀ˣ, ∑ x : K, χ ((a : K) * x) * traceAddChar p K ((a : K) * x) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [gaussSum]
          exact (Fintype.sum_bijective _
            (mulLeft_bijective₀ ((a : K₀) : K) (Subtype.coe_ne_coe.mpr a.ne_zero))
            (fun x ↦ χ (((a : K₀) : K) * x) * traceAddChar p K (((a : K₀) : K) * x))
            (fun y ↦ χ y * traceAddChar p K y) (fun _ ↦ rfl)).symm
      _ = ∑ x : K, χ x * ∑ a : K₀ˣ, traceAddChar p K ((a : K) * x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, hχ_K₀ a, one_mul]
      _ = ∑ x : K, χ x * (-1 + if Algebra.trace K₀ K x = 0 then (q₀ : ℂ) else 0) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [inner_traceAddChar_sum_units K₀ x, hcardK₀]
      _ = (q₀ : ℂ) * ∑ x ∈ Finset.univ.filter (fun x : K ↦ Algebra.trace K₀ K x = 0), χ x := by
          have h1 : ∀ x : K,
              χ x * (-1 + if Algebra.trace K₀ K x = 0 then (q₀ : ℂ) else 0) =
                -χ x + if Algebra.trace K₀ K x = 0 then (q₀ : ℂ) * χ x else 0 := fun x ↦ by
            split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_filter]
          rw [MulChar.sum_eq_zero_of_ne_one hχ_ne, neg_zero, zero_add, ← Finset.mul_sum]
      _ = (q₀ : ℂ) * ∑ c : K₀, χ ((c : K) * (w : K)) := by
          congr 1
          refine (Finset.sum_bij' (fun (c : K₀) _ ↦ (c : K) * (w : K))
            (fun x hx ↦ Classical.choose ((htr_zero_iff x).mp (Finset.mem_filter.mp hx).2))
            (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htr_zero_iff _).mpr ⟨c, rfl⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun c _ ↦ Subtype.ext (mul_right_cancel₀ w.ne_zero (Classical.choose_spec
              ((htr_zero_iff ((c : K) * (w : K))).mp ((htr_zero_iff _).mpr ⟨c, rfl⟩)))))
            (fun x hx ↦ Classical.choose_spec ((htr_zero_iff x).mp (Finset.mem_filter.mp hx).2))
            (fun _ _ ↦ rfl)).symm
      _ = (q₀ : ℂ) * ((q₀ : ℂ) - 1) * χ (w : K) := by
          have htot := Finset.add_sum_erase Finset.univ (fun c : K₀ ↦ χ ((c : K) * (w : K)))
            (Finset.mem_univ (0 : K₀))
          rw [ZeroMemClass.coe_zero, zero_mul, χ.map_zero, zero_add] at htot
          rw [← htot, ← sum_units_eq_sum_erase_zero (fun c : K₀ ↦ χ ((c : K) * (w : K)))]
          have hsum_w : ∑ c : K₀ˣ, χ ((c : K) * (w : K)) = ((q₀ : ℂ) - 1) * χ (w : K) := by
            simp_rw [map_mul, hχ_K₀, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              hcard_u]
          rw [hsum_w]
          ring
  have hq₀_ne : (q₀ : ℂ) - 1 ≠ 0 := by exact_mod_cast (by omega : (q₀ : ℤ) - 1 ≠ 0)
  have hres := mul_left_cancel₀ hq₀_ne (by linear_combination hmain :
    ((q₀ : ℂ) - 1) * gaussSum χ (traceAddChar p K) = ((q₀ : ℂ) - 1) * ((q₀ : ℂ) * χ (w : K)))
  simpa [q₀] using hres

/-- **Davenport–Hasse lift of `(p, r)`-admissible Gauss sums**:
for `Fintype.card F = p ^ s`, `2 < d`, `d ∣ Fintype.card F - 1`, and `Nat.IsPAdmissible p r d`,
there exist `χ₀ : MulChar F ℂ` of order `d` and `ε : ℂ` with `ε ^ d = 1` such that for all
`1 ≤ j < d`,
`gaussSum (χ₀ ^ j) (traceAddChar p F) = -(-1) ^ (s / (2 * r)) * (p : ℂ) ^ (s / 2) * ε ^ j`. -/
theorem gaussSum_pow_of_isPAdmissible {F : Type*} [Field F] [Fintype F] {p s r d : ℕ} [NeZero p]
    [CharP F p] (hcard : Fintype.card F = p ^ s) (hadm : Nat.IsPAdmissible p r d) (hd : 2 < d)
    (hdQ : d ∣ Fintype.card F - 1) :
    ∃ (χ₀ : MulChar F ℂ) (ε : ℂ), orderOf χ₀ = d ∧ ε ^ d = 1 ∧
      ∀ j : ℕ, 1 ≤ j → j < d →
        gaussSum (χ₀ ^ j) (traceAddChar p F) =
          -(-1 : ℂ) ^ (s / (2 * r)) * (p : ℂ) ^ (s / 2) * ε ^ j := by
  classical
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinF : Module.finrank (ZMod p) F = s := finrank_zmod_eq_of_card_eq_pow hcard
  have hdvd_s : 2 * r ∣ s := (hadm.dvd_pow_sub_one_iff hd s).mp (hcard ▸ hdQ)
  let K := IntermediateField.frobeniusPow (ZMod p) F (2 * r)
  have : CharP K p := (RingHom.charP_iff_charP (algebraMap K F) p).mpr ‹_›
  have hfinK : Module.finrank (ZMod p) K = 2 * r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (hfinF ▸ hdvd_s)
  have hcardK : Fintype.card K = p ^ (2 * r) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card p, hfinK]
  have hfin_ext : Module.finrank K F = s / (2 * r) := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K F
    rw [hfinK, hfinF, mul_comm (2 * r)] at hmul
    exact Nat.eq_div_of_mul_eq_left (Nat.mul_pos two_pos hadm.pos).ne' hmul
  have hd_K : d ∣ Fintype.card K - 1 := by
    rw [hcardK, mul_comm 2 r, pow_mul,
      show (p ^ r) ^ 2 - 1 = (p ^ r + 1) * (p ^ r - 1) by
        simpa only [one_pow] using Nat.sq_sub_sq (p ^ r) 1]
    exact dvd_mul_of_dvd_left hadm.dvd _
  obtain ⟨χK, hordK_gcd⟩ := exists_mulChar_orderOf_eq_gcd (F := K) (by omega : 0 < d)
  have hordK : orderOf χK = d := by rw [hordK_gcd, Nat.gcd_eq_left hd_K]
  obtain ⟨w, hw⟩ := exists_unit_pow_eq_neg_of_card_eq_pow_two_mul hadm.pos hcardK
  let χ₀ := χK.normLift F
  let ε₀ := χK (w : K)
  let ε := ε₀ ^ (s / (2 * r))
  refine ⟨χ₀, ε, ?_, ?_, fun j hj1 hjd ↦ ?_⟩
  · rw [MulChar.orderOf_normLift, hordK]
  · have hε₀ : ε₀ ^ d = 1 := by
      dsimp only [ε₀]
      rw [← MulChar.pow_apply_coe, ← hordK, pow_orderOf_eq_one, MulChar.one_apply_coe]
    dsimp only [ε]
    rw [← pow_mul, mul_comm (s / (2 * r)) d, pow_mul, hε₀, one_pow]
  · have hχKj_ne : χK ^ j ≠ 1 :=
      pow_ne_one_of_lt_orderOf (by omega) (by rw [hordK]; exact hjd)
    have hχKj_d : (χK ^ j) ^ d = 1 := by
      rw [← pow_mul, mul_comm j d, pow_mul, ← hordK, pow_orderOf_eq_one, one_pow]
    have hgK := gaussSum_of_isPAdmissible_sub hcardK hadm hχKj_ne hχKj_d hw
    have hdh := MulChar.neg_gaussSum_normLift_traceLift (E := F) (χ := χK ^ j)
      (ψ := traceAddChar p K) (Or.inl hχKj_ne)
    rw [MulChar.normLift_pow, traceLift_traceAddChar p K, hgK, hfin_ext,
      MulChar.pow_apply_coe] at hdh
    have hpow_p : ((p : ℂ) ^ r) ^ (s / (2 * r)) = (p : ℂ) ^ (s / 2) := by
      rw [← pow_mul]
      congr 1
      obtain ⟨t, rfl⟩ := hdvd_s
      rw [Nat.mul_div_cancel_left t (Nat.mul_pos two_pos hadm.pos),
        show 2 * r * t = 2 * (r * t) by ring, Nat.mul_div_cancel_left _ two_pos]
    have hcalc : -gaussSum (χ₀ ^ j) (traceAddChar p F) =
        (-1 : ℂ) ^ (s / (2 * r)) * (p : ℂ) ^ (s / 2) * ε ^ j := by
      dsimp only [χ₀, ε, ε₀] at hdh ⊢
      calc -gaussSum (χK.normLift F ^ j) (traceAddChar p F)
          = (-((p : ℂ) ^ r * χK (w : K) ^ j)) ^ (s / (2 * r)) := hdh
        _ = (-1 : ℂ) ^ (s / (2 * r)) * ((p : ℂ) ^ r) ^ (s / (2 * r)) *
              (χK (w : K) ^ (s / (2 * r))) ^ j := by ring
        _ = (-1 : ℂ) ^ (s / (2 * r)) * (p : ℂ) ^ (s / 2) *
              (χK (w : K) ^ (s / (2 * r))) ^ j := by rw [hpow_p]
    linear_combination -hcalc

/-! ### 2. Unit Diagonal Zero Loci for $(p, r)$-Admissible Exponents -/

private lemma card_units_diagPowerSum_eq_add_sum_gauss {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} [Fact p.Prime] [CharP F p] (d k : ℕ) :
    (Fintype.card F : ℂ) *
      (Nat.card {x : Fin k → F // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ d = 0} : ℂ) =
      ((Fintype.card F - 1 : ℕ) : ℂ) ^ k +
        ∑ c ∈ Finset.univ.erase (0 : F),
          (∑ u ∈ Finset.univ.erase (0 : F), traceAddChar p F (c * u ^ d)) ^ k := by
  set Q := Fintype.card F
  set ψ := traceAddChar p F
  set U := Fintype.piFinset (fun _ : Fin k ↦ Finset.univ.erase (0 : F))
  have hN_card : (Nat.card {x : Fin k → F // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ d = 0} : ℂ) =
      (U.filter (fun x : Fin k → F ↦ ∑ i, x i ^ d = 0)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    exact Finset.card_bij' (fun x _ ↦ x) (fun x _ ↦ x)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Fintype.mem_piFinset,
          Finset.mem_erase, and_true] at hx ⊢
        exact hx)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Fintype.mem_piFinset,
          Finset.mem_erase, and_true] at hx ⊢
        exact hx)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have horth : ∀ y : F, (Q : ℂ) * ((if y = 0 then 1 else 0 : ℕ) : ℂ) = ∑ c : F, ψ (c * y) :=
    fun y ↦ by
      simp_rw [mul_comm _ y]
      dsimp only [ψ]
      rw [sum_traceAddChar_mul p y]
      split_ifs
      · simp [Q]
      · simp
  rw [hN_card, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  simp_rw [horth]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  congr 1
  · simp [U, Q]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hprod : ∀ x : Fin k → F, ψ (c * ∑ i, x i ^ d) = ∏ i : Fin k, ψ (c * x i ^ d) :=
      fun x ↦ by
        rw [Finset.mul_sum]
        induction (Finset.univ : Finset (Fin k)) using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ.map_add_eq_mul, ih]
    simp_rw [hprod]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin k ↦ Finset.univ.erase (0 : F))
      (f := fun _ u ↦ ψ (c * u ^ d)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_erase_zero_traceAddChar_mul_pow_eq_ite {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p d : ℕ} [Fact p.Prime] [CharP F p] (hd : 0 < d) (hdQ : d ∣ Fintype.card F - 1)
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = d) {ε α : ℂ} (hεd : ε ^ d = 1)
    (hgauss : ∀ j : ℕ, 1 ≤ j → j < d →
      gaussSum (χ₀ ^ j) (traceAddChar p F) = -α * ε ^ j)
    {c : F} (hc0 : c ≠ 0) :
    (∑ u ∈ Finset.univ.erase (0 : F), traceAddChar p F (c * u ^ d)) =
      if χ₀ c = ε then -1 - α * ((d : ℂ) - 1) else -1 + α := by
  classical
  set ψ := traceAddChar p F
  have hψ_prim : ψ.IsPrimitive := isPrimitive_traceAddChar p F
  have hord_gcd : orderOf χ₀ = Nat.gcd d (Fintype.card F - 1) := by
    rw [hord, Nat.gcd_eq_left hdQ]
  have hinj : Set.InjOn (fun j ↦ χ₀ ^ j) (Finset.Ico 1 d) := fun _ hj₁ _ hj₂ heq ↦
    pow_injOn_Iio_orderOf (hord.symm ▸ (Finset.mem_Ico.mp hj₁).2)
      (hord.symm ▸ (Finset.mem_Ico.mp hj₂).2) heq
  have hfib : ∀ y : F, (Nat.card {u : F // u ^ d = y} : ℂ) =
      1 + ∑ j ∈ Finset.Ico 1 d, (χ₀ ^ j) y := fun y ↦ by
    rw [natCard_pow_eq_sum_nontrivialTorsionFinset (F := F) hd y,
      nontrivialTorsionFinset_eq_image hd hord_gcd, Nat.gcd_eq_left hdQ, Finset.sum_image hinj]
  have hχc_ne : χ₀ c ≠ 0 := fun h0 ↦ by
    have h1 : χ₀ c ^ d = 1 := by
      rw [← Units.val_mk0 hc0, ← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one,
        MulChar.one_apply_coe]
    rw [h0, zero_pow hd.ne'] at h1
    exact zero_ne_one h1
  have hsplit : (∑ u ∈ Finset.univ.erase (0 : F), ψ (c * u ^ d)) =
      (∑ u : F, ψ (c * u ^ d)) - 1 := by
    have htot := Finset.add_sum_erase Finset.univ (fun u : F ↦ ψ (c * u ^ d))
      (Finset.mem_univ (0 : F))
    rw [zero_pow hd.ne', mul_zero, ψ.map_zero_eq_one] at htot
    exact eq_sub_of_add_eq' htot
  have hsum_u : (∑ u : F, ψ (c * u ^ d)) =
      ∑ y : F, (Nat.card {u : F // u ^ d = y} : ℂ) * ψ (c * y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : F ↦ u ^ d) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsplit, hsum_u]
  simp_rw [hfib, add_mul, Finset.sum_add_distrib, one_mul, Finset.sum_mul]
  have hsum_y0 : (∑ y : F, ψ (c * y)) = 0 := by
    simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (hψ_prim hc0)
  rw [hsum_y0, zero_add, Finset.sum_comm]
  have hgauss_term : ∀ j ∈ Finset.Ico 1 d,
      (∑ y : F, (χ₀ ^ j) y * ψ (c * y)) = -α * ((χ₀ c)⁻¹ * ε) ^ j := fun j hj ↦ by
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
    have hshift : (∑ y : F, (χ₀ ^ j) y * ψ (c * y)) = (χ₀ ^ j)⁻¹ c * gaussSum (χ₀ ^ j) ψ := by
      simpa [gaussSum, AddChar.mulShift_apply] using
        gaussSum_mulShift_eq (χ₀ ^ j) ψ (Units.mk0 c hc0)
    rw [hshift, hgauss j hj1 hjd, MulChar.inv_apply_eq_inv',
      MulChar.pow_apply' _ (by omega : j ≠ 0), ← inv_pow]
    ring
  rw [Finset.sum_congr rfl hgauss_term, ← Finset.mul_sum]
  set ζ := (χ₀ c)⁻¹ * ε
  have hζd : ζ ^ d = 1 := by
    dsimp only [ζ]
    rw [mul_pow, hεd, mul_one, inv_pow, ← MulChar.pow_apply' _ hd.ne',
      ← hord, pow_orderOf_eq_one, MulChar.one_apply (IsUnit.mk0 c hc0), inv_one]
  by_cases hceq : χ₀ c = ε
  · rw [ite_eq_left hceq]
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [hceq, inv_mul_cancel₀ fun h0 ↦ by rw [h0, zero_pow hd.ne'] at hεd; exact zero_ne_one hεd]
    simp_rw [hζ1, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  · rw [ite_eq_right hceq]
    have hζ_ne1 : ζ ≠ 1 := fun h1 ↦
      hceq (mul_left_cancel₀ (inv_ne_zero hχc_ne) ((inv_mul_cancel₀ hχc_ne).trans h1.symm))
    have hgeom : (∑ j ∈ Finset.range d, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζd, sub_self]
    rw [Finset.sum_range_eq_add_Ico _ hd, pow_zero] at hgeom
    have hsum_ζ : ∑ j ∈ Finset.Ico 1 d, ζ ^ j = -1 :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1))
    rw [hsum_ζ]
    ring

private lemma card_filter_mulChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d q' : ℕ} (hd : 0 < d) (hq' : Fintype.card F - 1 = d * q')
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = d) {ε : ℂ} (hεd : ε ^ d = 1) :
    (Finset.univ.erase (0 : F) |>.filter fun c ↦ χ₀ c = ε).card = q' := by
  have hχ_ne : ∀ {x : F}, x ≠ 0 → χ₀ x ≠ 0 := fun {x} hx h0 ↦ by
    have h1 : χ₀ x ^ d = 1 := by
      rw [← Units.val_mk0 hx, ← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one,
        MulChar.one_apply_coe]
    rw [h0, zero_pow hd.ne'] at h1
    exact zero_ne_one h1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have : NeZero d := ⟨hd.ne'⟩
  have hprim_g : IsPrimitiveRoot (χ₀ (g : F)) d :=
    (orderOf_apply_gen_eq_of_orderOf hd hord hg) ▸ IsPrimitiveRoot.orderOf (χ₀ (g : F))
  let φ : Fˣ →* rootsOfUnity d ℂ :=
    { toFun := fun u ↦ ⟨Units.mk0 (χ₀ (u : F)) (hχ_ne u.ne_zero), by
        rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0,
          Units.val_one, ← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one,
          MulChar.one_apply_coe]⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp }
  have hφ_surj : Function.Surjective φ := by
    intro z
    have hzd : (((z : ℂˣ) : ℂ)) ^ d = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity d (z : ℂˣ)).mp z.property, Units.val_one]
    obtain ⟨m, _, hm⟩ := hprim_g.eq_pow_of_pow_eq_one hzd
    exact ⟨g ^ m, by ext; simpa [φ] using hm⟩
  have hker_card : Nat.card φ.ker = q' := by
    have hmul := Subgroup.card_ker_mul_card_range φ
    rw [MonoidHom.range_eq_top.mpr hφ_surj, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Complex.card_rootsOfUnity, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at hmul
    rw [hq', mul_comm d q'] at hmul
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  let ε' : rootsOfUnity d ℂ :=
    ⟨Units.mk0 ε (fun h0 ↦ by rw [h0, zero_pow hd.ne'] at hεd; exact zero_ne_one hεd),
      by rw [mem_rootsOfUnity]; ext; simpa using hεd⟩
  obtain ⟨u₀, hu₀⟩ := hφ_surj ε'
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← hker_card]
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
        ⟨Units.mk0 c hc0 * u₀⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hu₀]
          ext; simp [φ, ε', (Finset.mem_filter.mp hc).2]⟩
      invFun := fun ⟨z, hz⟩ ↦
        ⟨((z * u₀ : Fˣ) : F), Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨Units.ne_zero _, Finset.mem_univ _⟩, by
            have h1 : φ (z * u₀) = ε' := by
              rw [map_mul, MonoidHom.mem_ker.mp hz, one_mul, hu₀]
            simpa [φ, ε', Units.ext_iff] using h1⟩⟩
      left_inv := fun ⟨c, _⟩ ↦ by ext; simp
      right_inv := fun ⟨z, _⟩ ↦ by ext; simp }

/-- **Unit zero-locus formula for `(p, r)`-admissible diagonal equations**:
for `Q = Fintype.card F = p ^ s`, `3 ≤ d`, `d ∣ Q - 1`, `Nat.IsPAdmissible p r d`, and any `k : ℕ`,
letting `N*` be the number of unit tuples `x : Fin k → F` with `∀ i, x i ≠ 0` and
`∑ i, x i ^ d = 0`, we have in `ℤ`:
`Q * N* = (Q - 1)^k + ((Q - 1) / d) * A^k + ((Q - 1) * (d - 1) / d) * B^k`,
where `A = -1 - (-1)^(s / (2*r)) * (d - 1) * p^(s/2)` and `B = -1 + (-1)^(s / (2*r)) * p^(s/2)`. -/
theorem card_units_diagPowerSum_eq_zero_of_isPAdmissible {F : Type*} [Field F] [Fintype F]
    {p s r d : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s) (hd : 3 ≤ d)
    (hdQ : d ∣ Fintype.card F - 1) (hadm : Nat.IsPAdmissible p r d) (k : ℕ) :
    (Fintype.card F : ℤ) *
      (Nat.card {x : Fin k → F // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ d = 0} : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ k +
        (((Fintype.card F : ℤ) - 1) / (d : ℤ)) *
          (-1 - (-1 : ℤ) ^ (s / (2 * r)) * ((d : ℤ) - 1) * (p : ℤ) ^ (s / 2)) ^ k +
        (((Fintype.card F : ℤ) - 1) * ((d : ℤ) - 1) / (d : ℤ)) *
          (-1 + (-1 : ℤ) ^ (s / (2 * r)) * (p : ℤ) ^ (s / 2)) ^ k := by
  classical
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero p := ⟨hp_prime.out.ne_zero⟩
  set Q := Fintype.card F
  have hQ_gt : 1 < Q := Fintype.one_lt_card
  obtain ⟨χ₀, ε, hord, hεd, hgauss⟩ :=
    gaussSum_pow_of_isPAdmissible hcard hadm (by omega : 2 < d) hdQ
  have hQN := card_units_diagPowerSum_eq_add_sum_gauss (F := F) (p := p) d k
  set α : ℂ := (-1 : ℂ) ^ (s / (2 * r)) * (p : ℂ) ^ (s / 2)
  set A_c : ℂ := -1 - α * ((d : ℂ) - 1)
  set B_c : ℂ := -1 + α
  have hgauss' : ∀ j : ℕ, 1 ≤ j → j < d →
      gaussSum (χ₀ ^ j) (traceAddChar p F) = -α * ε ^ j := fun j hj1 hjd ↦ by
    rw [hgauss j hj1 hjd]
    dsimp only [α]
    ring
  obtain ⟨q', hq'⟩ := id hdQ
  have hS_card : (Finset.univ.erase (0 : F) |>.filter fun c ↦ χ₀ c = ε).card = q' :=
    card_filter_mulChar_eq (by omega : 0 < d) hq' hord hεd
  have hnot_card : (Finset.univ.erase (0 : F) |>.filter fun c ↦ ¬ χ₀ c = ε).card =
      q' * (d - 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase (0 : F))
      (fun c : F ↦ χ₀ c = ε)
    rw [hS_card, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ] at htot
    change q' + (Finset.univ.erase (0 : F) |>.filter fun c ↦ ¬ χ₀ c = ε).card = Q - 1 at htot
    have hd_mul : d * q' = q' + q' * (d - 1) := by
      cases d with
      | zero => omega
      | succ d' => rw [Nat.add_sub_cancel]; ring
    rw [hq', hd_mul] at htot
    omega
  have hsum_c : (∑ c ∈ Finset.univ.erase (0 : F),
      (∑ u ∈ Finset.univ.erase (0 : F), traceAddChar p F (c * u ^ d)) ^ k) =
      (q' : ℂ) * A_c ^ k + ((q' * (d - 1) : ℕ) : ℂ) * B_c ^ k := by
    rw [Finset.sum_congr rfl (fun c hc ↦ by
        rw [sum_erase_zero_traceAddChar_mul_pow_eq_ite (by omega : 0 < d) hdQ hord hεd hgauss'
          (Finset.mem_erase.mp hc).1]),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : F)) (fun c ↦ χ₀ c = ε)]
    have h1 : (∑ c ∈ Finset.univ.erase (0 : F) |>.filter (fun c ↦ χ₀ c = ε),
        (if χ₀ c = ε then A_c else B_c) ^ k) = (q' : ℂ) * A_c ^ k := by
      rw [Finset.sum_congr rfl (fun c hc ↦ by rw [ite_eq_left (Finset.mem_filter.mp hc).2]),
        Finset.sum_const, hS_card, nsmul_eq_mul]
    have h2 : (∑ c ∈ Finset.univ.erase (0 : F) |>.filter (fun c ↦ ¬ χ₀ c = ε),
        (if χ₀ c = ε then A_c else B_c) ^ k) = ((q' * (d - 1) : ℕ) : ℂ) * B_c ^ k := by
      rw [Finset.sum_congr rfl (fun c hc ↦ by rw [ite_eq_right (Finset.mem_filter.mp hc).2]),
        Finset.sum_const, hnot_card, nsmul_eq_mul]
    rw [h1, h2]
  rw [hsum_c] at hQN
  have hQ1 : (Q : ℤ) - 1 = (d : ℤ) * (q' : ℤ) := by omega
  have hdiv1 : ((Q : ℤ) - 1) / (d : ℤ) = (q' : ℤ) := by
    rw [hQ1, Int.mul_ediv_cancel_left _ (by omega)]
  have hdiv2 : ((Q : ℤ) - 1) * ((d : ℤ) - 1) / (d : ℤ) = ((q' * (d - 1) : ℕ) : ℤ) := by
    rw [hQ1, mul_assoc, Int.mul_ediv_cancel_left _ (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hdiv1, hdiv2]
  refine Int.cast_injective (α := ℂ) ?_
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hQN
  dsimp only [A_c, B_c, α] at hQN
  linear_combination hQN

local instance instFactPrimeTwoAdmGauss : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeAdmGauss : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete evaluation on `GaloisField 3 2` (`p = 3`, `s = 2`, `r = 1`, `d = 4`, `k = 2`):
`4` is `(3, 1)`-admissible and the unit zero locus `x_0^4 + x_1^4 = 0` in `(𝔽_9ˣ)^2` has exact
cardinality `32`. -/
theorem card_units_diagPowerSum_eq_zero_galoisField_nine :
    Nat.card {x : Fin 2 → GaloisField 3 2 // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ 4 = 0} = 32 := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  have hadm : Nat.IsPAdmissible 3 1 4 := ⟨by decide, by decide, fun _ hr _ ↦ hr⟩
  have h := card_units_diagPowerSum_eq_zero_of_isPAdmissible (F := GaloisField 3 2)
    (p := 3) (s := 2) (r := 1) (d := 4) hcard (by decide)
    (by rw [hcard]; decide) hadm 2
  rw [hcard] at h
  omega

/-- Concrete evaluation on `GaloisField 2 2` (`p = 2`, `s = 2`, `r = 1`, `d = 3`):
`3` is `(2, 1)`-admissible, `x_0^3 + x_1^3 = 0` has `9` unit solutions in `(𝔽_4ˣ)^2`, and
`x_0^3 + x_1^3 + x_2^3 = 0` has `0` unit solutions in `(𝔽_4ˣ)^3`. -/
theorem card_units_diagPowerSum_eq_zero_galoisField_four :
    Nat.card {x : Fin 2 → GaloisField 2 2 // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ 3 = 0} = 9 ∧
      Nat.card {x : Fin 3 → GaloisField 2 2 // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ 3 = 0} = 0 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  have hadm : Nat.IsPAdmissible 2 1 3 := ⟨by decide, by decide, fun _ hr _ ↦ hr⟩
  have h2 := card_units_diagPowerSum_eq_zero_of_isPAdmissible (F := GaloisField 2 2)
    (p := 2) (s := 2) (r := 1) (d := 3) hcard (by decide)
    (by rw [hcard]; decide) hadm 2
  have h3 := card_units_diagPowerSum_eq_zero_of_isPAdmissible (F := GaloisField 2 2)
    (p := 2) (s := 2) (r := 1) (d := 3) hcard (by decide)
    (by rw [hcard]; decide) hadm 3
  rw [hcard] at h2 h3
  exact ⟨by omega, by omega⟩

end FiniteField

/-! ### 3. Finite Evaluation of $L(1, \psi)$ for Odd Primitive Dirichlet Characters -/

namespace DirichletCharacter

private lemma sum_range_zmod {M : Type*} [AddCommMonoid M] (f : ℕ) [NeZero f] (g : ZMod f → M) :
    (∑ i ∈ Finset.range f, g i) = ∑ x : ZMod f, g x :=
  Finset.sum_bij' (fun i _ ↦ (i : ZMod f)) (fun x _ ↦ x.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
    (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)

/-- For any nontrivial Dirichlet character `ψ` modulo `f` (`[NeZero f]`), every partial sum
`∑ i ∈ Finset.range n, ψ i` has norm at most `f`. -/
theorem norm_sum_range_le {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, ψ i‖ ≤ f := by
  have hf_pos : 0 < f := NeZero.pos f
  set q := n / f
  set r := n % f
  have hblock : ∀ m : ℕ, (∑ i ∈ Finset.range (m * f), ψ i) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (m * f) f), ih,
        zero_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      simp_rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      rw [sum_range_zmod, ψ.sum_eq_zero_of_ne_one hψ]
  have hn_eq : n = q * f + r := by
    dsimp only [q, r]
    rw [mul_comm, Nat.div_add_mod]
  rw [hn_eq, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (q * f) r), hblock q, zero_add]
  calc ‖∑ i ∈ Finset.Ico (q * f) (q * f + r), ψ i‖
      ≤ ∑ i ∈ Finset.Ico (q * f) (q * f + r), ‖ψ i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Ico (q * f) (q * f + r), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ ψ.norm_le_one i
    _ = r := by simp
    _ ≤ f := by exact_mod_cast (Nat.mod_lt n hf_pos).le

private lemma rpow_sub_rpow_le_two_div_sq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) ≤ 2 / (i : ℝ) ^ 2 := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ (-1 - δ))) (Set.Icc (i : ℝ) (i + 1)) :=
    (ContinuousOn.rpow_const continuousOn_id
      (fun x hx ↦ Or.inl (by dsimp only [id_eq]; linarith [hx.1]))).neg
  have hderiv : ∀ x ∈ Set.Ioo (i : ℝ) (i + 1),
      HasDerivAt (fun t : ℝ ↦ -(t ^ (-1 - δ))) ((1 + δ) * x ^ (-2 - δ)) x := fun x hx ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := -1 - δ)
      (Or.inl (by linarith [hx.1] : x ≠ 0))).neg
    convert h1 using 1
    rw [show (-1 - δ - 1 : ℝ) = -2 - δ by ring]
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ -(t ^ (-1 - δ)))
    (fun t : ℝ ↦ (1 + δ) * t ^ (-2 - δ)) (by linarith : (i : ℝ) < i + 1) hcont hderiv
  have hc_ge : (1 : ℝ) ≤ c := by linarith [hc_mem.1, (by exact_mod_cast hi : (1 : ℝ) ≤ i)]
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hc_ge (by linarith : -2 - δ ≤ -2)
  have hpow2 := Real.rpow_le_rpow_of_nonpos hi_pos hc_mem.1.le (by norm_num : (-2 : ℝ) ≤ 0)
  have hi_inv : (i : ℝ) ^ (-2 : ℝ) = 1 / (i : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hi_pos.le,
      Real.rpow_natCast, one_div]
  have hslope : (1 + δ) * c ^ (-2 - δ) = (i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) := by
    rw [hc_eq]
    ring
  calc (i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ)
      = (1 + δ) * c ^ (-2 - δ) := hslope.symm
    _ ≤ 2 * (1 / (i : ℝ) ^ 2) := mul_le_mul (by linarith)
        (hpow1.trans (hpow2.trans_eq hi_inv)) (by positivity) (by norm_num)
    _ = 2 / (i : ℝ) ^ 2 := by ring

/-- Conditional convergence of the Dirichlet series at `s = 1`: for `1 < f` and `ψ ≠ 1`,
`∑ i ∈ Finset.range n, ψ i / i` converges to `DirichletCharacter.LFunction ψ 1` as `n → ∞`. -/
theorem tendsto_sum_range_div {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1)
    (hf_gt : 1 < f) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ψ i / (i : ℂ)) Filter.atTop
      (𝓝 (DirichletCharacter.LFunction ψ 1)) := by
  have hψ0 : ψ 0 = 0 := ψ.map_zero' hf_gt.ne'
  set S : ℕ → ℂ := fun n ↦ ∑ i ∈ Finset.range n, ψ i
  let g : ℝ → ℕ → ℂ := fun δ i ↦ if i = 0 then 1 else (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ)
  have hg_pos : ∀ δ {i : ℕ}, 1 ≤ i → g δ i = (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ) :=
    fun δ {i} hi ↦ ite_eq_right (by omega)
  have hterm_eq : ∀ (δ : ℝ) (n : ℕ), ψ n * g δ n = ψ n / (n : ℂ) ^ (1 + (δ : ℂ)) := fun δ n ↦ by
    rcases n with _ | n
    · rw [Nat.cast_zero, hψ0, zero_mul, zero_div]
    · rw [hg_pos δ (by omega : 1 ≤ n + 1),
        Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)), Complex.ofReal_natCast]
      push_cast
      rw [show (-(1 : ℂ) - (δ : ℂ)) = -(1 + (δ : ℂ)) by ring, Complex.cpow_neg, div_eq_mul_inv]
  -- Step 1: Abel summation by parts and uniform Tannery majorant for `δ ∈ [0, 1]`.
  have hbyparts : ∀ (δ : ℝ) (n : ℕ), 1 ≤ n →
      (∑ i ∈ Finset.range n, ψ i * g δ i) =
        S n * g δ (n - 1) -
          ∑ i ∈ Finset.Ico 1 (n - 1), S (i + 1) * (g δ (i + 1) - g δ i) := by
    intro δ n hn
    have hbp := Finset.sum_range_by_parts' (fun i ↦ ψ i) (fun i ↦ g δ i) n
    simp only [smul_eq_mul] at hbp
    change (∑ i ∈ Finset.range n, ψ i * g δ i) =
      S n * g δ (n - 1) - ∑ i ∈ Finset.range (n - 1), S (i + 1) * (g δ (i + 1) - g δ i) at hbp
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [S, hψ0]
    · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n - 1), Finset.sum_range_one,
        show S 1 = 0 by simp [S, hψ0], zero_mul, zero_add] at hbp
      exact hbp
  let Fterm : ℝ → ℕ → ℂ := fun δ i ↦ if 1 ≤ i then S (i + 1) * (g δ (i + 1) - g δ i) else 0
  have hdom_bound : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ i : ℕ,
      ‖Fterm δ i‖ ≤ if 1 ≤ i then (f : ℝ) * (2 / (i : ℝ) ^ 2) else 0 := by
    intro δ hδ0 hδ1 i
    dsimp only [Fterm]
    split_ifs with hi
    · rw [norm_mul, hg_pos δ (by omega : 1 ≤ i + 1), hg_pos δ hi]
      have hdiff_eq : ((((i + 1 : ℕ) : ℝ) ^ (-1 - δ) : ℝ) : ℂ) -
          (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ) =
          -((((i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) : ℝ)) : ℂ) := by push_cast; ring
      have hnonneg : 0 ≤ (i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hi)
          (by linarith) (by linarith))
      rw [hdiff_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      exact mul_le_mul (norm_sum_range_le hψ (i + 1))
        (rpow_sub_rpow_le_two_div_sq hδ0 hδ1 hi) hnonneg (Nat.cast_nonneg f)
    · simp
  have hsumm_dom : Summable (fun i : ℕ ↦ if 1 ≤ i then (f : ℝ) * (2 / (i : ℝ) ^ 2) else 0) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) (fun i ↦ ?_)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left ((f : ℝ) * 2))
    split_ifs
    · rw [div_eq_mul_inv]; ring_nf; rfl
    · positivity
  -- Step 2: Convergence of partial sums for every `δ ∈ [0, 1]` and identification with `L(1 + δ,
  -- ψ)`.
  have htend_Ico : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Ico 1 (n - 1), S (i + 1) * (g δ (i + 1) - g δ i))
        Filter.atTop (𝓝 (∑' i : ℕ, Fterm δ i)) := by
    intro δ hδ0 hδ1
    refine ((Summable.of_norm_bounded hsumm_dom
      (hdom_bound δ hδ0 hδ1)).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    dsimp only [Function.comp_def]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n - 1), Finset.sum_range_one]
    simp only [Fterm, show ¬ (1 ≤ 0) by decide, ite_false, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_Ico.mp hi).1
  have htend_Sn : ∀ δ : ℝ, 0 ≤ δ →
      Filter.Tendsto (fun n : ℕ ↦ S n * g δ (n - 1)) Filter.atTop (𝓝 0) := by
    intro δ hδ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 2 * (f : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [norm_mul, hg_pos δ (by omega : 1 ≤ n - 1), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle1 := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n - 1) : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ))
      (by linarith : -1 - δ ≤ -1)
    rw [Real.rpow_neg_one, inv_eq_one_div] at hle1
    have hinv_le : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
      have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hn1_eq, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc ‖S n‖ * ((n - 1 : ℕ) : ℝ) ^ (-1 - δ)
        ≤ (f : ℝ) * (2 / (n : ℝ)) :=
          mul_le_mul (norm_sum_range_le hψ n) (hle1.trans hinv_le)
            (by positivity) (Nat.cast_nonneg f)
      _ = 2 * (f : ℝ) / (n : ℝ) := by ring
  have htend_sum : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ψ i * g δ i) Filter.atTop
        (𝓝 (-∑' i : ℕ, Fterm δ i)) := fun δ hδ0 hδ1 ↦
    Filter.Tendsto.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hbyparts δ n hn).symm)
      (by simpa only [zero_sub] using (htend_Sn δ hδ0).sub (htend_Ico δ hδ0 hδ1))
  have hL_eq : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      DirichletCharacter.LFunction ψ (1 + (δ : ℂ)) = -∑' i : ℕ, Fterm δ i := by
    intro δ hδ0 hδ1
    have hre : 1 < (1 + (δ : ℂ)).re := by simp [hδ0]
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hre]
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ψ i * g δ i)
        Filter.atTop (𝓝 (LSeries (ψ ·) (1 + (δ : ℂ)))) := by
      refine (ZMod.LSeriesSummable_of_one_lt_re ψ hre).hasSum.tendsto_sum_nat.congr fun n ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      rcases i with _ | i
      · rw [LSeries.term_zero, hterm_eq, Nat.cast_zero, hψ0, zero_div]
      · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i), hterm_eq]
    exact tendsto_nhds_unique ht1 (htend_sum δ hδ0.le hδ1)
  -- Step 3: Take `δ → 0⁺` via dominated convergence and continuity of `L(s, ψ)` at `s = 1`.
  have htend_Fterm : Filter.Tendsto (fun δ : ℝ ↦ ∑' i : ℕ, Fterm δ i) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : ℕ, Fterm 0 i)) := by
    refine tendsto_tsum_of_dominated_convergence hsumm_dom (fun i ↦ ?_) ?_
    · dsimp only [Fterm]
      split_ifs with hi
      · simp_rw [hg_pos _ (by omega : 1 ≤ i + 1), hg_pos _ hi]
        have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
        have hi1_pos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
        have hcont1 : Continuous (fun δ : ℝ ↦ ((((i + 1 : ℕ) : ℝ) ^ (-1 - δ) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            ((continuous_const (y := ((i + 1 : ℕ) : ℝ))).rpow
              ((continuous_const (y := (-1 : ℝ))).sub continuous_id)
              (fun _ ↦ Or.inl hi1_pos.ne'))
        have hcont2 : Continuous (fun δ : ℝ ↦ (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            ((continuous_const (y := (i : ℝ))).rpow
              ((continuous_const (y := (-1 : ℝ))).sub continuous_id)
              (fun _ ↦ Or.inl hi_pos.ne'))
        exact ((continuous_const.mul (hcont1.sub hcont2)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
      exact hdom_bound δ hδ.1.le hδ.2.le
  have htend_L1 : Filter.Tendsto (fun δ : ℝ ↦ DirichletCharacter.LFunction ψ (1 + (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-∑' i : ℕ, Fterm 0 i)) :=
    htend_Fterm.neg.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
      exact (hL_eq δ hδ.1 hδ.2.le).symm)
  have htend_L2 : Filter.Tendsto (fun δ : ℝ ↦ DirichletCharacter.LFunction ψ (1 + (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (DirichletCharacter.LFunction ψ 1)) := by
    have hcont : Continuous (fun δ : ℝ ↦ (1 : ℂ) + (δ : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have hmap : Filter.Tendsto (fun δ : ℝ ↦ (1 : ℂ) + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (DirichletCharacter.differentiableAt_LFunction ψ 1
      (Or.inr hψ)).continuousAt.tendsto.comp hmap
  rw [← tendsto_nhds_unique htend_L1 htend_L2]
  refine (htend_sum 0 le_rfl zero_le_one).congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hterm_eq]
  simp

private lemma stdAddChar_natCast_eq_exp (f a : ℕ) [NeZero f] :
    ZMod.stdAddChar (a : ZMod f) = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (f : ℂ)) := by
  simpa using ZMod.stdAddChar_coe (N := f) (a : ℤ)

private lemma one_sub_stdAddChar_mem_slitPlane {f a : ℕ} [NeZero f] (ha1 : 1 ≤ a) (haf : a < f) :
    1 - ZMod.stdAddChar (a : ZMod f) ∈ Complex.slitPlane := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast NeZero.pos f
  rw [Complex.mem_slitPlane_iff]
  left
  have hre_eq : (1 - ZMod.stdAddChar (a : ZMod f)).re = 2 * Real.sin (Real.pi * a / f) ^ 2 := by
    rw [stdAddChar_natCast_eq_exp f a,
      show (2 : ℂ) * Real.pi * Complex.I * (a : ℂ) / (f : ℂ) =
        (((2 * Real.pi * a / f : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos2 : Real.cos (2 * Real.pi * a / f) = 1 - 2 * Real.sin (Real.pi * a / f) ^ 2 := by
      rw [show 2 * Real.pi * (a : ℝ) / f = 2 * (Real.pi * a / f) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * a / f)]
    have hval : (1 : ℂ) - (↑(Real.cos (2 * Real.pi * a / f)) +
        ↑(Real.sin (2 * Real.pi * a / f)) * Complex.I) =
        ((2 * Real.sin (Real.pi * a / f) ^ 2 : ℝ) : ℂ) -
          ((Real.sin (2 * Real.pi * a / f) : ℝ) : ℂ) * Complex.I := by
      push_cast [hcos2]
      ring
    rw [hval]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
  rw [hre_eq]
  have hsin_pos : 0 < Real.sin (Real.pi * a / f) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos ha_pos) hf_pos) ?_
    rw [div_lt_iff₀ hf_pos]
    have : (a : ℝ) < f := by exact_mod_cast haf
    nlinarith [Real.pi_pos]
  positivity

private lemma log_one_sub_stdAddChar_eq {f a : ℕ} [NeZero f] (ha1 : 1 ≤ a) (haf : a < f) :
    Complex.log (1 - ZMod.stdAddChar (a : ZMod f)) =
      ((Real.log (2 * Real.sin (Real.pi * a / f)) : ℝ) : ℂ) +
        ((Real.pi * ((a : ℝ) / f - 1 / 2) : ℝ) : ℂ) * Complex.I := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast NeZero.pos f
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * a / f) := by
    refine mul_pos two_pos
      (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos ha_pos) hf_pos) ?_)
    rw [div_lt_iff₀ hf_pos]
    have : (a : ℝ) < f := by exact_mod_cast haf
    nlinarith [Real.pi_pos]
  have hexp_eq : Complex.exp (((Real.log (2 * Real.sin (Real.pi * a / f)) : ℝ) : ℂ) +
      ((Real.pi * ((a : ℝ) / f - 1 / 2) : ℝ) : ℂ) * Complex.I) =
      1 - ZMod.stdAddChar (a : ZMod f) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (Real.pi * ((a : ℝ) / f - 1 / 2) : ℝ) = Real.pi * a / f - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    rw [stdAddChar_natCast_eq_exp f a,
      show (2 : ℂ) * Real.pi * Complex.I * (a : ℂ) / (f : ℂ) =
        (((2 * Real.pi * a / f : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos2 : Real.cos (2 * Real.pi * a / f) = 1 - 2 * Real.sin (Real.pi * a / f) ^ 2 := by
      rw [show 2 * Real.pi * (a : ℝ) / f = 2 * (Real.pi * a / f) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * a / f)]
    have hsin2 : Real.sin (2 * Real.pi * a / f) =
        2 * Real.sin (Real.pi * a / f) * Real.cos (Real.pi * a / f) := by
      rw [show 2 * Real.pi * (a : ℝ) / f = 2 * (Real.pi * a / f) by ring, Real.sin_two_mul]
    push_cast [hcos2, hsin2]
    ring
  have hdiv_gt : (0 : ℝ) < (a : ℝ) / f := div_pos ha_pos hf_pos
  have hdiv_lt : (a : ℝ) / f < 1 := (div_lt_one hf_pos).mpr (by exact_mod_cast haf)
  rw [← hexp_eq, Complex.log_exp]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    nlinarith [Real.pi_pos]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    nlinarith [Real.pi_pos]

private lemma LFunction_apply_one_eq_neg_inv_gaussSum_mul_sum_log {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hprim : ψ.IsPrimitive) (hψ_ne : ψ ≠ 1) (hf_gt : 1 < f) :
    DirichletCharacter.LFunction ψ 1 =
      -(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)) := by
  have hg_ne : gaussSum ψ⁻¹ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim.inv (ZMod.isPrimitive_stdAddChar f)
  have hfourier : ∀ n : ℕ, ψ n =
      (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * ZMod.stdAddChar (a : ZMod f) ^ n := by
    intro n
    have hft := hprim.inv.fourierTransform_eq_inv_mul_gaussSum (-n : ZMod f)
    rw [inv_inv, neg_neg, ZMod.dft_apply] at hft
    simp_rw [smul_eq_mul, mul_comm (ZMod.stdAddChar _)] at hft
    have hsum_zmod : (∑ j : ZMod f, ψ⁻¹ j * ZMod.stdAddChar (-(j * (-n : ZMod f)))) =
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * ZMod.stdAddChar (a : ZMod f) ^ n := by
      rw [← sum_range_zmod, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f),
        Finset.sum_range_one, Nat.cast_zero, ψ⁻¹.map_zero' hf_gt.ne', zero_mul, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      rw [mul_neg, neg_neg, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rw [hsum_zmod] at hft
    field_simp [hg_ne]
    linear_combination -hft
  have hpow_series : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n : ℕ, (ψ n / (n : ℂ)) * (r : ℂ) ^ n) =
        -(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
          ∑ a ∈ Finset.Ico 1 f,
            ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) := by
    intro r hr0 hr1
    have hhas : ∀ a ∈ Finset.Ico 1 f,
        HasSum (fun n : ℕ ↦ (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
          (ψ⁻¹ a * ((ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) ^ n / (n : ℂ))))
          ((1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
            (ψ⁻¹ a * (-Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ))))) := by
      intro a _
      have hnorm : ‖ZMod.stdAddChar (a : ZMod f) * (r : ℂ)‖ < 1 := by
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]
        exact hr1
      exact ((Complex.hasSum_taylorSeries_neg_log hnorm).mul_left (ψ⁻¹ a)).mul_left _
    have hsum := (hasSum_sum hhas).tsum_eq
    have hterm_eq : ∀ n : ℕ,
        (∑ a ∈ Finset.Ico 1 f, (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
          (ψ⁻¹ a * ((ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) ^ n / (n : ℂ)))) =
          (ψ n / (n : ℂ)) * (r : ℂ) ^ n := by
      intro n
      have h1 : ∀ a : ℕ, (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
          (ψ⁻¹ a * ((ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) ^ n / (n : ℂ))) =
          (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
            (ψ⁻¹ a * ZMod.stdAddChar (a : ZMod f) ^ n) * ((r : ℂ) ^ n / (n : ℂ)) := fun a ↦ by
        rw [mul_pow]
        ring
      rw [Finset.sum_congr rfl (fun a _ ↦ h1 a), ← Finset.sum_mul, ← Finset.mul_sum,
        ← hfourier n]
      ring
    simp_rw [hterm_eq] at hsum
    rw [hsum, ← Finset.mul_sum]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring
  have habel : Filter.Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (ψ n / (n : ℂ)) * (r : ℂ) ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction ψ 1)) :=
    Filter.tendsto_map'_iff.mp
      (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (tendsto_sum_range_div hψ_ne hf_gt))
  have hterm_lim : ∀ a ∈ Finset.Ico 1 f,
      Filter.Tendsto (fun r : ℝ ↦ ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 (ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)))) := by
    intro a ha
    obtain ⟨ha1, haf⟩ := Finset.mem_Ico.mp ha
    have hslit := one_sub_stdAddChar_mem_slitPlane ha1 haf
    have hinner_cont :
        Continuous (fun r : ℝ ↦ (1 : ℂ) - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    have hcont : ContinuousAt
        (fun r : ℝ ↦ Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ))) 1 :=
      hinner_cont.continuousAt.clog (by rw [Complex.ofReal_one, mul_one]; exact hslit)
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simp only [Complex.ofReal_one, mul_one] at ht
    exact tendsto_const_nhds.mul ht
  have hsum_lim : ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 f →
      Filter.Tendsto
        (fun r : ℝ ↦ ∑ a ∈ S, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ a ∈ S, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert b T hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hterm_lim b (hS (Finset.mem_insert_self b T))).add
        (ih (Finset.Subset.trans (Finset.subset_insert b T) hS))
  have hlog_lim : Filter.Tendsto
      (fun r : ℝ ↦ -(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (-(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)))) :=
    tendsto_const_nhds.mul (hsum_lim _ Finset.Subset.rfl)
  exact tendsto_nhds_unique (habel.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact hpow_series r hr.1 hr.2)) hlog_lim

private lemma sum_Ico_mul_log_one_sub_stdAddChar {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hodd : ψ.Odd) (hψ_ne : ψ ≠ 1) (hf_gt : 1 < f) :
    (∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f))) =
      (Real.pi * Complex.I / (f : ℂ)) * ∑ c ∈ Finset.range f, ψ⁻¹ c * (c : ℂ) := by
  have hf_pos : 0 < f := NeZero.pos f
  have hψinv_ne : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ_ne
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hodd_inv : ψ⁻¹.Odd := by
    rw [Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]
  set Slog := ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f))
  have hSlog_pair : 2 * Slog =
      ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * (2 * Real.pi * ((a : ℝ) / f - 1 / 2) * Complex.I) := by
    have hrefl : Slog = ∑ a ∈ Finset.Ico 1 f,
        ψ⁻¹ ((f - a : ℕ) : ZMod f) * Complex.log (1 - ZMod.stdAddChar ((f - a : ℕ) : ZMod f)) :=
      (Finset.sum_bij' (fun a _ ↦ f - a) (fun a _ ↦ f - a)
        (fun a ha ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Ico.mp ha
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun a ha ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Ico.mp ha
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun a ha ↦ by have := (Finset.mem_Ico.mp ha).2; omega)
        (fun a ha ↦ by have := (Finset.mem_Ico.mp ha).2; omega) (fun _ _ ↦ rfl)).symm
    have h2 : 2 * Slog = Slog + Slog := two_mul Slog
    nth_rw 2 [hrefl] at h2
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha1, haf⟩ := Finset.mem_Ico.mp ha
    rw [log_one_sub_stdAddChar_eq ha1 haf, log_one_sub_stdAddChar_eq (by omega) (by omega)]
    have hψ_neg : ψ⁻¹ ((f - a : ℕ) : ZMod f) = -ψ⁻¹ (a : ZMod f) := by
      have hcast : ((f - a : ℕ) : ZMod f) = -(a : ZMod f) := by
        rw [Nat.cast_sub haf.le, ZMod.natCast_self, zero_sub]
      rw [hcast, hodd_inv.to_fun (a : ZMod f)]
    have hsin_eq : Real.sin (Real.pi * ((f - a : ℕ) : ℝ) / f) = Real.sin (Real.pi * a / f) := by
      have hf_ne_r : (f : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub haf.le, show Real.pi * ((f : ℝ) - a) / f = Real.pi - Real.pi * a / f by
        field_simp [hf_ne_r], Real.sin_pi_sub]
    have hfrac_eq : (((f - a : ℕ) : ℝ) / f - 1 / 2) = -((a : ℝ) / f - 1 / 2) := by
      have hf_ne_r : (f : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub haf.le]
      field_simp [hf_ne_r]
      ring
    rw [hψ_neg, hsin_eq, hfrac_eq]
    push_cast
    ring
  have hsum_char0 : (∑ a ∈ Finset.Ico 1 f, ψ⁻¹ (a : ZMod f)) = 0 := by
    have htot := ψ⁻¹.sum_eq_zero_of_ne_one hψinv_ne
    rw [← sum_range_zmod, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f),
      Finset.sum_range_one, Nat.cast_zero, ψ⁻¹.map_zero' hf_gt.ne', zero_add] at htot
    exact htot
  have hrhs : (∑ a ∈ Finset.Ico 1 f,
        ψ⁻¹ a * (2 * Real.pi * ((a : ℝ) / f - 1 / 2) * Complex.I)) =
      2 * ((Real.pi * Complex.I / (f : ℂ)) * ∑ c ∈ Finset.range f, ψ⁻¹ c * (c : ℂ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f), Finset.sum_range_one, Nat.cast_zero,
      ψ⁻¹.map_zero' hf_gt.ne', zero_mul, zero_add]
    have hzero : (∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * (Real.pi * Complex.I)) = 0 := by
      rw [← Finset.sum_mul, hsum_char0, zero_mul]
    calc ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * (2 * Real.pi * ((a : ℝ) / f - 1 / 2) * Complex.I)
        = (∑ a ∈ Finset.Ico 1 f, 2 * (Real.pi * Complex.I / (f : ℂ) * (ψ⁻¹ a * (a : ℂ)))) -
            ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * (Real.pi * Complex.I) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          push_cast
          field_simp [hf_ne]
      _ = 2 * ((Real.pi * Complex.I / (f : ℂ)) * ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * (a : ℂ)) := by
          rw [hzero, sub_zero, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrhs] at hSlog_pair
  exact mul_left_cancel₀ two_ne_zero hSlog_pair

/-- **Finite character-sum evaluation of `L(1, ψ)` for an odd primitive Dirichlet character**:
for `f : ℕ` (`[NeZero f]`) and `ψ : DirichletCharacter ℂ f` primitive and odd,
`LFunction ψ 1 = -(π * I / (f * gaussSum ψ⁻¹ ZMod.stdAddChar)) * ∑ c ∈ range f, ψ⁻¹ c * c`. -/
theorem LFunction_apply_one_eq_of_isPrimitive_of_odd {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hprim : ψ.IsPrimitive) (hodd : ψ.Odd) :
    DirichletCharacter.LFunction ψ 1 =
      -(Real.pi * Complex.I / ((f : ℂ) * gaussSum ψ⁻¹ ZMod.stdAddChar)) *
        ∑ c ∈ Finset.range f, ψ⁻¹ c * (c : ℂ) := by
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ by
    have h : ψ (-1) = -1 := hodd
    rw [h1, MulChar.one_apply isUnit_one.neg] at h
    norm_num at h
  have hf_gt : 1 < f := by
    by_contra hle
    have hf1 : f = 1 := by have := NeZero.pos f; omega
    subst hf1
    exact hψ_ne (DirichletCharacter.level_one ψ)
  rw [LFunction_apply_one_eq_neg_inv_gaussSum_mul_sum_log hprim hψ_ne hf_gt,
    sum_Ico_mul_log_one_sub_stdAddChar hodd hψ_ne hf_gt]
  ring

end DirichletCharacter
