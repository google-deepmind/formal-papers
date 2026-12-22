/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Algebra.Algebra.ZMod
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Basic

/-!
# Power Residues and Discriminants of Number Field Orders

This module establishes a criterion relating $p$-th power residues and $p$-divisibility in an
order $\mathcal{O}$ of an algebraic number field $K$ to coprimality of the prime $p$ with the
order discriminant $\mathrm{disc}(\mathcal{O})$. All results are proved under standard Lean
axioms.

Specifically, for any order $\mathcal{O}$ in a number field $K$ and any rational prime $p$, the
following three conditions are equivalent:
1. Every element $x \in \mathcal{O}$ is congruent to a $p$-th power modulo $p\mathcal{O}$
   (i.e., $x = y^p + p z$ for some $y, z \in \mathcal{O}$).
2. Whenever $x^p \in p\mathcal{O}$ for $x \in \mathcal{O}$, we have $x \in p\mathcal{O}$
   (i.e., the quotient ring $\mathcal{O}/p\mathcal{O}$ is reduced).
3. The prime $p$ does not divide the discriminant $\mathrm{disc}(\mathcal{O})$, i.e.,
   $\gcd(p, \mathrm{disc}(\mathcal{O})) = 1$.

## Main results

- `PaperLib.NumberFieldOrder.tfae_isCoprime_prime_discr`: three-way equivalence between $p$-th
  power surjectivity modulo $p\mathcal{O}$, reducedness of $\mathcal{O}/p\mathcal{O}$, and
  `IsCoprime (p : ℤ) O.discr`.
- `PaperLib.NumberFieldOrder.exists_pow_add_prime_mul_of_isCoprime_discr`: every element of
  $\mathcal{O}$ has the form $y^p + p z$ when $p \nmid \mathrm{disc}(\mathcal{O})$.
- `PaperLib.NumberFieldOrder.isCoprime_prime_discr_of_forall_pow_add_mul`: converse deducing
  `IsCoprime (p : ℤ) O.discr` from $p$-th power surjectivity modulo $p\mathcal{O}$.
- `PaperLib.NumberFieldOrder.forall_pow_add_prime_mul_iff_isCoprime_discr`: biconditional
  equivalence for $p$-th power residues modulo $p\mathcal{O}$.
- `PaperLib.NumberFieldOrder.forall_prime_mul_of_pow_eq_prime_mul_iff`: biconditional equivalence
  for reducedness modulo $p\mathcal{O}$.
- `PaperLib.NumberFieldOrder.isCoprime_prime_discr_intAddMulOrder_iff`: explicit coprimality
  criterion for the orders $\mathbb{Z} + f\mathcal{O}_K$.
- `PaperLib.NumberFieldOrder.forall_pow_add_prime_mul_maximalNumberFieldOrder_rat`,
  `PaperLib.NumberFieldOrder.exists_pow_eq_prime_mul_not_prime_mul_intAddMulOrder_gaussianRat`,
  `PaperLib.NumberFieldOrder.forall_pow_add_prime_mul_intAddMulOrder_gaussianRat`: concrete
  specializations to $\mathbb{Z} \subset \mathbb{Q}$ and $\mathbb{Z} + f\mathbb{Z}[i] \subset
  \mathbb{Q}(i)$.

## References

- A. Schinzel, *Abelian binomials, power residues and exponential congruences*, Acta Arithmetica
  (1977), doi:10.4064/aa-32-3-245-274.
- M. Pohst and H. Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University Press
  (1989), doi:10.1017/cbo9780511661952.
- P. Ribenboim, *Classical Theory of Algebraic Numbers*, Universitext, Springer New York (2001),
  doi:10.1007/978-0-387-21690-4.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin (1999), doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  138, Springer-Verlag, Berlin (1993), doi:10.1007/978-3-662-02945-9.
- W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Springer Monographs in
  Mathematics, Springer (2004), doi:10.1007/978-3-662-07001-7.
* Rakesh Barai, Anuradha S. Garge, *Trace and discriminant criteria for a matrix to be a sum of
  sixth and eighth powers of matrices*, arXiv:2012.13855 (2020) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

namespace PaperLib.NumberFieldOrder

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped Matrix

section Helpers

private theorem charP_quotient_span_prime {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p) :
    CharP (O.toSubalgebra ⧸ Ideal.span {(p : O.toSubalgebra)}) p := by
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : O.toSubalgebra)})),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hrK : (r : K) = algebraMap ℚ K ((n : ℚ) / p) := by
      have hK : (n : K) = (p : K) * (r : K) := by
        simpa using congrArg (fun x : O.toSubalgebra ↦ (x : K)) hr
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [map_div₀, map_natCast, map_natCast]
      exact (eq_div_iff_mul_eq hpK).mpr (by rw [mul_comm]; exact hK.symm)
    have hint : IsIntegral ℤ ((n : ℚ) / p) := by
      rw [← isIntegral_algebraMap_iff (A := ℚ) (B := K), ← hrK]
      exact O.isIntegral r
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hZ : (n : ℤ) = (p : ℤ) * m := by
      apply Int.cast_injective (α := ℚ)
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hm' : (m : ℚ) = (n : ℚ) / p := by simpa using hm
      rw [Int.cast_mul, Int.cast_natCast, hm']
      exact (mul_div_cancel₀ (n : ℚ) hpQ).symm
    exact Int.ofNat_dvd.mp ⟨m, hZ⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; rfl⟩

private theorem mk_zsmul_eq_of_ringHom {R Q : Type*} [CommRing R] [CommRing Q] (p : ℕ)
    [Algebra (ZMod p) Q] (π : R →+* Q) (k : ℤ) (x : R) :
    π (k • x) = (k : ZMod p) • π x := by
  rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]

private noncomputable def quotientBasis {R Q : Type*} [CommRing R] [CommRing Q] (p : ℕ)
    [Algebra (ZMod p) Q] (π : R →+* Q) (hsurj : Function.Surjective π)
    (hker : ∀ x : R, π x = 0 ↔ ∃ z : R, x = (p : R) * z)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ R) :
    Module.Basis ι (ZMod p) Q := by
  have hli : LinearIndependent (ZMod p) (fun i ↦ π (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose c hc_eq using fun j ↦ ZMod.intCast_surjective (g j)
    have hsum : π (∑ j, c j • b j) = 0 := by
      rw [map_sum π]
      simp_rw [mk_zsmul_eq_of_ringHom p π, hc_eq]
      exact hg
    obtain ⟨z, hz⟩ := (hker _).mp hsum
    have hpz : (p : R) * z = (p : ℤ) • z := by simp [zsmul_eq_mul]
    have hz' : ∑ j, c j • b j = ∑ j, ((p : ℤ) * b.repr z j) • b j := by
      rw [hz, hpz]
      conv_lhs => rw [← b.sum_repr z]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    have hcoeff : c i = (p : ℤ) * b.repr z i := by
      have hc := congrFun (b.repr_sum_self c) i
      have hd := congrFun (b.repr_sum_self (fun j ↦ (p : ℤ) * b.repr z j)) i
      rw [← hc, hz', hd]
    rw [← hc_eq i, hcoeff, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range fun i ↦ π (b i)) := by
    intro q _
    obtain ⟨x, rfl⟩ := hsurj q
    have hx : π x = ∑ j, (b.repr x j : ZMod p) • π (b j) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum π]
      refine Finset.sum_congr rfl fun j _ ↦ mk_zsmul_eq_of_ringHom p π (b.repr x j) (b j)
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Basis.mk hli hsp

private theorem quotientBasis_apply {R Q : Type*} [CommRing R] [CommRing Q] (p : ℕ)
    [Algebra (ZMod p) Q] (π : R →+* Q) (hsurj : Function.Surjective π)
    (hker : ∀ x : R, π x = 0 ↔ ∃ z : R, x = (p : R) * z)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ R) (i : ι) :
    quotientBasis p π hsurj hker b i = π (b i) := by
  dsimp [quotientBasis]
  rw [Module.Basis.coe_mk]

private theorem quotientBasis_repr_mk {R Q : Type*} [CommRing R] [CommRing Q] (p : ℕ)
    [Algebra (ZMod p) Q] (π : R →+* Q) (hsurj : Function.Surjective π)
    (hker : ∀ x : R, π x = 0 ↔ ∃ z : R, x = (p : R) * z)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ R) (x : R) (i : ι) :
    (quotientBasis p π hsurj hker b).repr (π x) i = (b.repr x i : ZMod p) := by
  let bQ := quotientBasis p π hsurj hker b
  have hx : π x = ∑ j, (b.repr x j : ZMod p) • bQ j := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum π]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [bQ]
    rw [quotientBasis_apply, mk_zsmul_eq_of_ringHom p π]
  change bQ.repr (π x) i = (b.repr x i : ZMod p)
  rw [hx]
  exact congrFun (bQ.repr_sum_self (fun j ↦ (b.repr x j : ZMod p))) i

private theorem discr_quotientBasis {R Q : Type*} [CommRing R] [CommRing Q] (p : ℕ)
    [Algebra (ZMod p) Q] (π : R →+* Q) (hsurj : Function.Surjective π)
    (hker : ∀ x : R, π x = 0 ↔ ∃ z : R, x = (p : R) * z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ R) :
    Algebra.discr (ZMod p) (quotientBasis p π hsurj hker b) =
      (Algebra.discr ℤ b : ZMod p) := by
  let bQ := quotientBasis p π hsurj hker b
  have htrace : ∀ x : R, Algebra.trace (ZMod p) Q (π x) = (Algebra.trace ℤ R x : ZMod p) := by
    intro x
    rw [Algebra.trace_eq_matrix_trace bQ, Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul]
    dsimp [bQ]
    rw [quotientBasis_apply, ← map_mul π, quotientBasis_repr_mk]
  have hmat : Algebra.traceMatrix (ZMod p) bQ =
      (Algebra.traceMatrix ℤ b).map (Int.castRingHom (ZMod p)) := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.map_apply,
      Int.coe_castRingHom, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    dsimp [bQ]
    rw [quotientBasis_apply, quotientBasis_apply, ← map_mul π, htrace (b i * b j)]
  rw [Algebra.discr_def, hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def]
  rfl

private theorem exists_idempotent_of_ne_zero {Q : Type*} [CommRing Q] [Finite Q] {p : ℕ}
    (hp : Nat.Prime p) (hred : ∀ q : Q, q ^ p = 0 → q = 0) {w : Q} (hw : w ≠ 0) :
    ∃ e : Q, e ≠ 0 ∧ e * e = e ∧ e ∈ Ideal.span {w} := by
  have hpow_prime : ∀ (m : ℕ) (q : Q), q ^ (p ^ m) = 0 → q = 0 := by
    intro m
    induction m with
    | zero => intro q hq; simpa using hq
    | succ m ih =>
      intro q hq
      rw [pow_succ, pow_mul] at hq
      exact ih q (hred _ hq)
  have hpow_ne : ∀ (n : ℕ) (q : Q), q ≠ 0 → q ^ n ≠ 0 := by
    intro n q hq hqn
    have hle : n ≤ p ^ n := (Nat.lt_pow_self hp.one_lt).le
    have hpn : q ^ (p ^ n) = 0 := by
      rw [← Nat.add_sub_of_le hle, pow_add, hqn, zero_mul]
    exact hq (hpow_prime n q hpn)
  obtain ⟨a, b, hab, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ w ^ (n + 1))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hpow.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  let d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hstep : w ^ (a + 1) = w ^ (a + 1) * w ^ d := by
    rw [← pow_add, show a + 1 + d = b + 1 by omega]
    exact hpow
  have hmul : ∀ t : ℕ, w ^ (a + 1) = w ^ (a + 1) * w ^ (t * d) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        w ^ (a + 1) = w ^ (a + 1) * w ^ d := hstep
        _ = (w ^ (a + 1) * w ^ (t * d)) * w ^ d := by rw [← ih]
        _ = w ^ (a + 1) * w ^ ((t + 1) * d) := by
          rw [mul_assoc, ← pow_add, add_mul, one_mul]
  let m := (a + 1) * d
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos a) hd_pos
  have hm_ge : a + 1 ≤ m := Nat.le_mul_of_pos_right (a + 1) hd_pos
  refine ⟨w ^ m, hpow_ne m w hw, ?_, ?_⟩
  · calc
      w ^ m * w ^ m = w ^ (m + m) := (pow_add w m m).symm
      _ = w ^ (a + 1) * w ^ m * w ^ (m - (a + 1)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      _ = w ^ (a + 1) * w ^ (m - (a + 1)) := by rw [← hmul (a + 1)]
      _ = w ^ m := by
        rw [← pow_add]
        congr 1
        omega
  · rw [Ideal.mem_span_singleton]
    refine ⟨w ^ (m - 1), ?_⟩
    rw [← pow_succ']
    congr 1
    omega

private theorem trace_idempotentField_ne_zero {Q : Type*} [CommRing Q] [Finite Q]
    {p : ℕ} (hp : Nat.Prime p) [Algebra (ZMod p) Q]
    (e : Q) (he_ne : e ≠ 0) (he_sq : e * e = e)
    (hdom : ∀ a b : (Ideal.span {e} : Ideal Q), a.val * b.val = 0 → a = 0 ∨ b = 0) :
    ∃ z ∈ (Ideal.span {e} : Ideal Q), Algebra.trace (ZMod p) Q z ≠ 0 := by
  classical
  let J : Ideal Q := Ideal.span {e}
  have he_mul : ∀ y ∈ J, e * y = y := by
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [← mul_assoc, he_sq]
  let instCR : CommRing J :=
    { __ := (inferInstance : AddCommGroup J)
      one := ⟨e, Ideal.subset_span (Set.mem_singleton e)⟩
      mul := fun a b ↦ ⟨a.val * b.val, J.mul_mem_right b.val a.property⟩
      mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.val b.val c.val)
      one_mul := fun a ↦ Subtype.ext (by change e * a.val = a.val; exact he_mul a.val a.property)
      mul_one := fun a ↦ Subtype.ext (by
        change a.val * e = a.val
        rw [mul_comm]
        exact he_mul a.val a.property)
      left_distrib := fun a b c ↦ Subtype.ext (left_distrib a.val b.val c.val)
      right_distrib := fun a b c ↦ Subtype.ext (right_distrib a.val b.val c.val)
      zero_mul := fun a ↦ Subtype.ext (zero_mul a.val)
      mul_zero := fun a ↦ Subtype.ext (mul_zero a.val)
      mul_comm := fun a b ↦ Subtype.ext (mul_comm a.val b.val) }
  have instNontriv : Nontrivial J :=
    ⟨⟨⟨e, Ideal.subset_span (Set.mem_singleton e)⟩, 0, fun h ↦ he_ne (Subtype.ext_iff.mp h)⟩⟩
  have instDom : IsDomain J :=
    { mul_left_cancel_of_ne_zero := fun {a} ha {b c} hab ↦ by
        have h0 : a.val * (b.val - c.val) = 0 := by
          have := Subtype.ext_iff.mp hab
          change a.val * b.val = a.val * c.val at this
          linear_combination this
        rcases hdom a (b - c) h0 with h | h
        · exact absurd h ha
        · exact sub_eq_zero.mp h
      mul_right_cancel_of_ne_zero := fun {b} hb {a c} hab ↦ by
        have h0 : (a.val - c.val) * b.val = 0 := by
          have := Subtype.ext_iff.mp hab
          change a.val * b.val = c.val * b.val at this
          linear_combination this
        rcases hdom (a - c) b h0 with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hb }
  let instFin : Fintype J := Fintype.ofFinite J
  let instF : Field J := Fintype.fieldOfDomain J
  let instAlg : Algebra (ZMod p) J :=
    { algebraMap :=
        { toFun := fun r ↦
            ⟨r • e, (J.restrictScalars (ZMod p)).smul_mem r
              (Ideal.subset_span (Set.mem_singleton e))⟩
          map_one' := Subtype.ext (one_smul (ZMod p) e)
          map_mul' := fun r s ↦ Subtype.ext <| by
            change (r * s) • e = (r • e) * (s • e)
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
            calc
              (algebraMap (ZMod p) Q r * algebraMap (ZMod p) Q s) * e
                  = (algebraMap (ZMod p) Q r * algebraMap (ZMod p) Q s) * (e * e) := by rw [he_sq]
              _ = (algebraMap (ZMod p) Q r * e) * (algebraMap (ZMod p) Q s * e) := by ring
          map_zero' := Subtype.ext (zero_smul (ZMod p) e)
          map_add' := fun r s ↦ Subtype.ext (add_smul r s e) }
      smul := (· • ·)
      commutes' := fun r x ↦ mul_comm _ _
      smul_def' := fun r x ↦ Subtype.ext <| by
        change r • x.val = (r • e) * x.val
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc, he_mul x.val x.property] }
  have : Fact p.Prime := ⟨hp⟩
  have : Module.Finite (ZMod p) Q := Module.Finite.of_finite
  have : Module.Finite (ZMod p) J := Module.Finite.of_finite
  have : Algebra.IsSeparable (ZMod p) J := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hz_ex : ∃ z : J, Algebra.trace (ZMod p) J z ≠ 0 := by
    by_contra h
    push Not at h
    exact Algebra.trace_ne_zero (ZMod p) J (LinearMap.ext h)
  obtain ⟨z, hz⟩ := hz_ex
  refine ⟨z.val, z.property, ?_⟩
  let πe : Q →ₗ[ZMod p] J :=
    { toFun := fun q ↦ ⟨e * q, J.mul_mem_right q (Ideal.subset_span (Set.mem_singleton e))⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (mul_add e q₁ q₂)
      map_smul' := fun r q ↦ Subtype.ext (mul_smul_comm r e q) }
  let ιe : J →ₗ[ZMod p] Q :=
    { toFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpi_iota : πe ∘ₗ ιe = LinearMap.id := by
    ext x
    dsimp [πe, ιe]
    exact he_mul x.val x.property
  have hmul_eq : LinearMap.mul (ZMod p) Q z.val = ιe ∘ₗ (LinearMap.mul (ZMod p) J z ∘ₗ πe) := by
    ext q
    change z.val * q = z.val * (e * q)
    rw [← mul_assoc, mul_comm z.val e, he_mul z.val z.property]
  have htr : Algebra.trace (ZMod p) Q z.val = Algebra.trace (ZMod p) J z := by
    rw [Algebra.trace_apply, Algebra.trace_apply]
    change LinearMap.trace (ZMod p) Q (LinearMap.mul (ZMod p) Q z.val) =
      LinearMap.trace (ZMod p) J (LinearMap.mul (ZMod p) J z)
    rw [hmul_eq, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hpi_iota, LinearMap.comp_id]
  rwa [htr]

private theorem tfae_quotient_prime_discr {R Q : Type*} [CommRing R] [CommRing Q] (p : ℕ)
    (hp : Nat.Prime p) (π : R →+* Q) (hsurj : Function.Surjective π)
    (hker : ∀ x : R, π x = 0 ↔ ∃ z : R, x = (p : R) * z) [CharP Q p]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ R) :
    [∀ x : R, ∃ y z : R, x = y ^ p + (p : R) * z,
     ∀ x : R, (∃ z : R, x ^ p = (p : R) * z) → ∃ w : R, x = (p : R) * w,
     IsCoprime (p : ℤ) (Algebra.discr ℤ b)].TFAE := by
  classical
  -- Step 1: Equip `Q` with its `ZMod p`-basis and translate the three statements to `Q`.
  let instAlgQ : Algebra (ZMod p) Q := ZMod.algebra Q p
  let bQ := quotientBasis p π hsurj hker b
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfinQ : Finite Q := Finite.of_equiv _ bQ.equivFun.symm.toEquiv
  have hdiscr_eq : Algebra.discr (ZMod p) bQ = (Algebra.discr ℤ b : ZMod p) :=
    discr_quotientBasis p π hsurj hker b
  have hpQ : (p : Q) = 0 := by
    rw [← map_natCast π p]
    exact (hker (p : R)).mpr ⟨1, (mul_one (p : R)).symm⟩
  have h1_iff_surj :
      (∀ x : R, ∃ y z : R, x = y ^ p + (p : R) * z) ↔ ∀ q : Q, ∃ r : Q, r ^ p = q := by
    constructor
    · intro h q
      obtain ⟨x, rfl⟩ := hsurj q
      obtain ⟨y, z, rfl⟩ := h x
      refine ⟨π y, ?_⟩
      rw [map_add π, map_pow π, map_mul π, map_natCast π, hpQ, zero_mul, add_zero]
    · intro h x
      obtain ⟨r, hr⟩ := h (π x)
      obtain ⟨y, rfl⟩ := hsurj r
      have hsub : π (x - y ^ p) = 0 := by
        rw [map_sub π, map_pow π, hr, sub_self]
      obtain ⟨z, hz⟩ := (hker _).mp hsub
      exact ⟨y, z, eq_add_of_sub_eq' hz⟩
  have h2_iff_red :
      (∀ x : R, (∃ z : R, x ^ p = (p : R) * z) → ∃ w : R, x = (p : R) * w) ↔
        ∀ q : Q, q ^ p = 0 → q = 0 := by
    constructor
    · intro h q hq
      obtain ⟨x, rfl⟩ := hsurj q
      rw [← map_pow π] at hq
      exact (hker x).mpr (h x ((hker (x ^ p)).mp hq))
    · intro h x hx
      apply (hker x).mp
      apply h (π x)
      rw [← map_pow π]
      exact (hker (x ^ p)).mpr hx
  have h3_iff_discr : IsCoprime (p : ℤ) (Algebra.discr ℤ b) ↔ Algebra.discr (ZMod p) bQ ≠ 0 := by
    rw [hdiscr_eq, (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd,
      not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd (Algebra.discr ℤ b) p).symm]
  tfae_have 1 ↔ 2 := by
    rw [h1_iff_surj, h2_iff_red]
    have : Fact p.Prime := ⟨hp⟩
    have : ExpChar Q p := ExpChar.prime hp
    have hinj : Function.Injective (frobenius Q p) ↔ ∀ q : Q, q ^ p = 0 → q = 0 := by
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      rfl
    rw [← hinj]
    exact Finite.injective_iff_surjective.symm
  tfae_have 3 → 2 := by
    intro h3
    rw [h2_iff_red]
    have hdet : (Algebra.traceMatrix (ZMod p) bQ).det ≠ 0 := by
      rw [← Algebra.discr_def]
      exact h3_iff_discr.mp h3
    intro q hq
    have : Fact p.Prime := ⟨hp⟩
    have htr : Algebra.traceMatrix (ZMod p) bQ *ᵥ bQ.equivFun q = 0 := by
      ext j
      rw [Algebra.traceMatrix_of_basis_mulVec]
      have hnil : IsNilpotent (q * bQ j) := ⟨p, by rw [mul_pow, hq, zero_mul]⟩
      exact (Algebra.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    exact bQ.equivFun.injective
      ((Matrix.eq_zero_of_mulVec_eq_zero hdet htr).trans (map_zero _).symm)
  tfae_have 2 → 3 := by
    intro h2
    rw [h3_iff_discr]
    rw [h2_iff_red] at h2
    intro hdiscr
    have : Fact p.Prime := ⟨hp⟩
    have hdet : (Algebra.traceMatrix (ZMod p) bQ).det = 0 := by
      rw [← Algebra.discr_def]
      exact hdiscr
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x := bQ.equivFun.symm c
    have hx_ne : x ≠ 0 := fun hx ↦ hc_ne ((bQ.equivFun.symm_apply_eq.mp hx).trans (map_zero _))
    have hx_tr : ∀ y : Q, Algebra.trace (ZMod p) Q (x * y) = 0 := by
      intro y
      rw [← bQ.sum_repr y, Finset.mul_sum, map_sum (Algebra.trace (ZMod p) Q)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      have hj : Algebra.trace (ZMod p) Q (x * bQ j) = 0 := by
        have h := congrFun (Algebra.traceMatrix_of_basis_mulVec bQ x) j
        dsimp [x] at h
        rw [← Module.Basis.equivFun_apply, bQ.equivFun.apply_symm_apply, hc_mul, Pi.zero_apply] at h
        exact h.symm
      rw [hj, mul_zero]
    let P : ℕ → Prop := fun n ↦
      ∃ e : Q, e ≠ 0 ∧ e * e = e ∧ e ∈ Ideal.span {x} ∧
        Module.finrank (ZMod p) ((Ideal.span {e} : Ideal Q).restrictScalars (ZMod p)) = n
    have hP : ∃ n, P n := by
      obtain ⟨e₀, he₀_ne, he₀_sq, he₀_mem⟩ := exists_idempotent_of_ne_zero hp h2 hx_ne
      exact ⟨_, e₀, he₀_ne, he₀_sq, he₀_mem, rfl⟩
    obtain ⟨e, he_ne, he_sq, he_mem, he_rank⟩ := Nat.find_spec hP
    have hdom : ∀ a b : (Ideal.span {e} : Ideal Q), a.val * b.val = 0 → a = 0 ∨ b = 0 := by
      intro a b hab
      by_contra hnot
      push Not at hnot
      obtain ⟨ha, hb⟩ := hnot
      have ha' : a.val ≠ 0 := fun h ↦ ha (Subtype.ext h)
      have hb' : b.val ≠ 0 := fun h ↦ hb (Subtype.ext h)
      obtain ⟨e₁, he₁_ne, he₁_sq, he₁_mem⟩ := exists_idempotent_of_ne_zero hp h2 ha'
      have hle_e : (Ideal.span {e₁} : Ideal Q) ≤ Ideal.span {e} :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((Ideal.span_le.mpr
          (Set.singleton_subset_iff.mpr a.property)) he₁_mem))
      have he₁_x : e₁ ∈ Ideal.span {x} :=
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he_mem))
          (hle_e (Ideal.subset_span (Set.mem_singleton e₁)))
      have hb_not : b.val ∉ (Ideal.span {e₁} : Ideal Q) := by
        intro hb_mem
        obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb_mem
        have he₁_b : e₁ * b.val = b.val := by
          rw [hs, ← mul_assoc, he₁_sq]
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp he₁_mem
        have hzero : e₁ * b.val = 0 := by
          rw [hr, mul_assoc, mul_comm r b.val, ← mul_assoc, hab, zero_mul]
        exact hb' (he₁_b.symm.trans hzero)
      have hlt_sub : (Ideal.span {e₁} : Ideal Q).restrictScalars (ZMod p) <
          (Ideal.span {e} : Ideal Q).restrictScalars (ZMod p) := by
        refine lt_of_le_of_ne hle_e fun h ↦ ?_
        have hb_sub : b.val ∈ (Ideal.span {e} : Ideal Q).restrictScalars (ZMod p) := b.property
        rw [← h] at hb_sub
        exact hb_not hb_sub
      have : Module.Finite (ZMod p) Q := Module.Finite.of_finite
      have hlt_rank := Submodule.finrank_lt_finrank_of_lt hlt_sub
      rw [he_rank] at hlt_rank
      exact Nat.find_min hP hlt_rank ⟨e₁, he₁_ne, he₁_sq, he₁_x, rfl⟩
    obtain ⟨z, hz_mem, hz_tr⟩ := trace_idempotentField_ne_zero hp e he_ne he_sq hdom
    have hz_x : z ∈ Ideal.span {x} :=
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he_mem)) hz_mem
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hz_x
    exact hz_tr (hx_tr y)
  tfae_finish

end Helpers

/-- **Power-residue criterion for number field orders.** For an order `O` in a number field `K`
and a rational prime `p`, the following are equivalent:
1. Every element of `O` is congruent to a `p`-th power modulo `p * O`.
2. Whenever `x ^ p ∈ p * O` for `x ∈ O`, we have `x ∈ p * O` (i.e., `O / p * O` is reduced).
3. `p` is coprime to the discriminant `O.discr`. -/
theorem tfae_isCoprime_prime_discr {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p) :
    [∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z,
     ∀ x : O.toSubalgebra, (∃ z : O.toSubalgebra, x ^ p = (p : O.toSubalgebra) * z) →
       ∃ w : O.toSubalgebra, x = (p : O.toSubalgebra) * w,
     IsCoprime (p : ℤ) O.discr].TFAE := by
  classical
  have : CharP (O.toSubalgebra ⧸ Ideal.span {(p : O.toSubalgebra)}) p :=
    charP_quotient_span_prime O hp
  let b := Module.Free.chooseBasis ℤ O.toSubalgebra
  have hker : ∀ x : O.toSubalgebra,
      Ideal.Quotient.mk (Ideal.span {(p : O.toSubalgebra)}) x = 0 ↔
        ∃ z : O.toSubalgebra, x = (p : O.toSubalgebra) * z := fun x ↦
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have htfae := tfae_quotient_prime_discr p hp
    (Ideal.Quotient.mk (Ideal.span {(p : O.toSubalgebra)})) Ideal.Quotient.mk_surjective hker b
  rwa [O.discr_eq_discr b] at htfae

/-- If `p` is coprime to `O.discr`, then every element of `O` is congruent to a `p`-th power
modulo `p * O`. -/
theorem exists_pow_add_prime_mul_of_isCoprime_discr {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p) (h : IsCoprime (p : ℤ) O.discr)
    (x : O.toSubalgebra) :
    ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z := by
  have hiff := (tfae_isCoprime_prime_discr O hp).out 3 1
  exact hiff.mp h x

/-- If every element of `O` is congruent to a `p`-th power modulo `p * O`, then `p` is coprime
to `O.discr`. -/
theorem isCoprime_prime_discr_of_forall_pow_add_mul {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p)
    (h : ∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z) :
    IsCoprime (p : ℤ) O.discr :=
  ((tfae_isCoprime_prime_discr O hp).out 1 3).mp h

/-- Every element of `O` is congruent to a `p`-th power modulo `p * O` if and only if `p` is
coprime to `O.discr`. -/
theorem forall_pow_add_prime_mul_iff_isCoprime_discr {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p) :
    (∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z) ↔
      IsCoprime (p : ℤ) O.discr :=
  (tfae_isCoprime_prime_discr O hp).out 1 3

/-- The quotient `O / p * O` is reduced if and only if `p` is coprime to `O.discr`. -/
theorem forall_prime_mul_of_pow_eq_prime_mul_iff {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {p : ℕ} (hp : Nat.Prime p) :
    (∀ x : O.toSubalgebra, (∃ z : O.toSubalgebra, x ^ p = (p : O.toSubalgebra) * z) →
      ∃ w : O.toSubalgebra, x = (p : O.toSubalgebra) * w) ↔
      IsCoprime (p : ℤ) O.discr :=
  (tfae_isCoprime_prime_discr O hp).out 2 3

/-- For the order `ℤ + f 𝓞 K` in a number field `K` of degree at least `2`, a prime `p` is coprime
to the order discriminant if and only if `p` divides neither `f` nor `NumberField.discr K`. -/
theorem isCoprime_prime_discr_intAddMulOrder_iff {K : Type*} [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) (f : ℕ) [NeZero f] {p : ℕ} (hp : Nat.Prime p) :
    IsCoprime (p : ℤ) (intAddMulOrder K f).discr ↔
      ¬ p ∣ f ∧ IsCoprime (p : ℤ) (NumberField.discr K) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [discr_intAddMulOrder, IsCoprime.mul_right_iff, hpZ.coprime_iff_not_dvd,
    hpZ.dvd_pow_iff_dvd (by omega), Int.ofNat_dvd]

section Examples

/-- On the maximal order of `ℚ` (discriminant `1`), every element is congruent to a `p`-th power
modulo `p` for every rational prime `p`. -/
theorem forall_pow_add_prime_mul_maximalNumberFieldOrder_rat {p : ℕ} (hp : Nat.Prime p)
    (x : (maximalNumberFieldOrder ℚ).toSubalgebra) :
    ∃ y z : (maximalNumberFieldOrder ℚ).toSubalgebra,
      x = y ^ p + (p : (maximalNumberFieldOrder ℚ).toSubalgebra) * z := by
  apply exists_pow_add_prime_mul_of_isCoprime_discr (maximalNumberFieldOrder ℚ) hp
  rw [discr_maximal, NumberField.discr_rat]
  exact isCoprime_one_right

private theorem finrank_gaussianRat_eq_two :
    Module.finrank ℚ (QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0) = 2 := by
  have hmin : minpoly ℤ (NumberField.integralSqrt
      (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -(1 : ℕ)))) =
      Polynomial.X ^ 2 + 1 := by
    rw [QuadraticAlgebra.minpoly_integralSqrt_omega]
    simp
  exact TauCeti.NumberField.GaussianRationals.finrank_eq_two
    hmin QuadraticAlgebra.adjoin_integralSqrt_omega

/-- On the order `ℤ + f ℤ[i]` in `ℚ(i)`, if a prime `p` divides `f`, then `p` divides the
discriminant `-4 f²`, so there exists an element whose `p`-th power is divisible by `p` in the
order while the element itself is not divisible by `p` in the order. -/
theorem exists_pow_eq_prime_mul_not_prime_mul_intAddMulOrder_gaussianRat
    (f : ℕ) [NeZero f] {p : ℕ} (hp : Nat.Prime p) (hpf : p ∣ f) :
    let K := QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0
    let O := intAddMulOrder K f
    ∃ x : O.toSubalgebra, (∃ z : O.toSubalgebra, x ^ p = (p : O.toSubalgebra) * z) ∧
      ¬ ∃ w : O.toSubalgebra, x = (p : O.toSubalgebra) * w := by
  let K := QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0
  let O := intAddMulOrder K f
  have hK : 1 < Module.finrank ℚ K := by rw [finrank_gaussianRat_eq_two]; decide
  have hnot : ¬ IsCoprime (p : ℤ) O.discr := by
    rw [isCoprime_prime_discr_intAddMulOrder_iff hK f hp]
    exact fun h ↦ h.1 hpf
  have hnot2 : ¬ ∀ x : O.toSubalgebra, (∃ z : O.toSubalgebra, x ^ p = (p : O.toSubalgebra) * z) →
      ∃ w : O.toSubalgebra, x = (p : O.toSubalgebra) * w :=
    fun h ↦ hnot ((forall_prime_mul_of_pow_eq_prime_mul_iff O hp).mp h)
  obtain ⟨x, hx⟩ := not_forall.mp hnot2
  exact ⟨x, not_imp.mp hx⟩

/-- On the order `ℤ + f ℤ[i]` in `ℚ(i)` (discriminant `-4 f²`), if an odd prime `p` does not
divide `f`, then every element of the order is congruent to a `p`-th power modulo `p`. -/
theorem forall_pow_add_prime_mul_intAddMulOrder_gaussianRat
    (f : ℕ) [NeZero f] {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpf : ¬ p ∣ f) :
    let K := QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0
    let O := intAddMulOrder K f
    ∀ x : O.toSubalgebra, ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z := by
  let K := QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0
  let O := intAddMulOrder K f
  have hK : 1 < Module.finrank ℚ K := by rw [finrank_gaussianRat_eq_two]; decide
  have hdiscrK : NumberField.discr K = -4 :=
    QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -(1 : ℕ))
      isUnit_one.neg.squarefree (by decide)
  have hcopK : IsCoprime (p : ℤ) (NumberField.discr K) := by
    rw [hdiscrK, (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd]
    intro hdvd
    have hp_dvd : p ∣ 4 := Int.natCast_dvd.mp (dvd_neg.mp hdvd)
    have hp_ge : 2 ≤ p := hp.two_le
    have hp_le : p ≤ 4 := Nat.le_of_dvd (by decide) hp_dvd
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
    · exact hp2 rfl
    · exact absurd hp_dvd (by decide)
    · exact absurd hp (by decide)
  apply exists_pow_add_prime_mul_of_isCoprime_discr O hp
  exact (isCoprime_prime_discr_intAddMulOrder_iff hK f hp).mpr ⟨hpf, hcopK⟩

end Examples

end PaperLib.NumberFieldOrder
