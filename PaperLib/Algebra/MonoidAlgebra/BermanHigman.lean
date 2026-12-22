module

public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import PaperLib.NumberTheory.TwoPowerCyclotomic.GroupRingUnit

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Berman–Higman Theorem for Torsion Units of Integral Group Rings

This module establishes unit-conjugation invariance of the universal conjugacy-class trace
`MonoidAlgebra.classTraceLinearMap` and proves the **Berman–Higman theorem** for torsion units in
integral group rings `ℤ[G]` of finite groups `G` via an elementary Fourier-projection trace
argument over `ℂ`:

1. **Unit-conjugation invariance (`prop:bh-class-trace-units-conj`)**: for any commutative ring `R`,
   group `G`, and unit `w : (MonoidAlgebra R G)ˣ`, conjugating `x : MonoidAlgebra R G` by `w`
   preserves `MonoidAlgebra.classTraceLinearMap R G`.
2. **Berman–Higman theorem (`thm:bh-units`, `cor:bh-normalized`)**: if `G` is a finite group and
   `u : (MonoidAlgebra ℤ G)ˣ` is a torsion unit with `u ≠ 1` and `u ≠ -1` (in particular, if
   `u ∈ normalizedUnits ℤ G` is nontrivial and has finite order), then its identity coefficient
   `(u : MonoidAlgebra ℤ G).coeff 1` vanishes, and hence
   `MonoidAlgebra.classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk 1) = 0`.
3. **Non-vacuity witness (`ex:bh-zmod-two`)**: in `ℤ[Multiplicative (ZMod 2)]`, the nontrivial
   group element `Multiplicative.ofAdd 1` gives a normalized unit of order `2` with vanishing
   identity coefficient and identity-class trace.

## Main declarations

* `MonoidAlgebra.classTraceLinearMap_units_conj`: invariance of `classTraceLinearMap` under
  conjugation by units of `MonoidAlgebra R G`.
* `MonoidAlgebra.coeff_one_eq_zero_of_isOfFinOrder_units`: Berman–Higman vanishing of the
  identity coefficient for finite-order units `u ≠ ±1` in `ℤ[G]`.
* `MonoidAlgebra.coeff_one_eq_zero_of_isOfFinOrder`: Berman–Higman vanishing of the identity
  coefficient for nontrivial torsion normalized units in `ℤ[G]`.
* `MonoidAlgebra.classTraceLinearMap_mk_one_eq_zero_of_isOfFinOrder`: Berman–Higman vanishing
  of `classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk 1)`.
* `MonoidAlgebra.exists_normalizedUnits_isOfFinOrder_zmod_two`: concrete non-vacuity witness
  for `G = Multiplicative (ZMod 2)`.

## References

* Brecht F. Verbeken, *The N-Prime Graph Question is equivalent to the Prime Graph Question*,
  arXiv:2607.29105 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MonoidAlgebra

/-! ### 1. Unit-Conjugation Invariance of `classTraceLinearMap` -/

section UnitsConj

/-- Conjugating `x : MonoidAlgebra R G` by any group-ring unit `w : (MonoidAlgebra R G)ˣ`
leaves `classTraceLinearMap R G x` unchanged. -/
theorem classTraceLinearMap_units_conj {R G : Type*} [CommRing R] [Group G]
    (w : (MonoidAlgebra R G)ˣ) (x : MonoidAlgebra R G) :
    classTraceLinearMap R G ((w⁻¹ : (MonoidAlgebra R G)ˣ) * x * w) =
      classTraceLinearMap R G x := by
  rw [classTraceLinearMap_mul_comm ((↑w⁻¹ : MonoidAlgebra R G) * x) (w : MonoidAlgebra R G),
    ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end UnitsConj

/-! ### 2. Trace of Left Multiplication and Fourier Projections -/

section FourierProjections

private lemma trace_mulLeft_eq {G : Type*} [Group G] [Finite G] (x : MonoidAlgebra ℂ G) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ G) (LinearMap.mulLeft ℂ x) =
      (Nat.card G : ℂ) * x.coeff 1 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype G
  let b : Module.Basis G ℂ (MonoidAlgebra ℂ G) := MonoidAlgebra.basis G ℂ
  have hdiag (g : G) :
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℂ x)) g g = x.coeff 1 := by
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, MonoidAlgebra.basis_apply]
    change (x * single g (1 : ℂ)).coeff g = x.coeff 1
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
    | single h r =>
      rw [single_mul_single, mul_one, coeff_single, coeff_single]
      by_cases h1 : h = 1
      · rw [h1, one_mul, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : h * g ≠ g := fun heq ↦ h1 (mul_eq_right.mp heq)
        rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm h1)]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  calc
    ∑ g : G, (LinearMap.toMatrix b b (LinearMap.mulLeft ℂ x)) g g
        = ∑ _g : G, x.coeff 1 := Finset.sum_congr rfl fun g _ ↦ hdiag g
    _ = (Nat.card G : ℂ) * x.coeff 1 := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul,
          Nat.card_eq_fintype_card]

private noncomputable def fourierProj {E : Type*} [Ring E] [Algebra ℂ E]
    {n : ℕ} (ζ : ℂ) (A : E) (k : Fin n) : E :=
  (n : ℂ)⁻¹ • ∑ j : Fin n, (ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val

private lemma sum_fin_pow_eq_zero_of_ne_one {n : ℕ} {w : ℂ}
    (hwn : w ^ n = 1) (hw : w ≠ 1) :
    ∑ k : Fin n, w ^ k.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ w ^ k)]
  have hmul : (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = 0 := by
    rw [geom_sum_mul, hwn, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw)

private lemma fourierProj_sum_eq_one {E : Type*} [Ring E] [Algebra ℂ E]
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (A : E) :
    ∑ k : Fin n, fourierProj ζ A k = 1 := by
  simp only [fourierProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (j : Fin n) :
      (∑ k : Fin n, (ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val) =
        if j.val = 0 then (n : ℂ) • (1 : E) else 0 := by
    have hpull : (∑ k : Fin n, (ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val) =
        (∑ k : Fin n, (ζ⁻¹ ^ j.val) ^ k.val) • A ^ j.val := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm k.val j.val, pow_mul]
    rw [hpull]
    by_cases hj : j.val = 0
    · simp [hj]
    · have hw1 : ζ⁻¹ ^ j.val ≠ 1 := by
        rw [inv_pow, inv_ne_one]
        exact hζ.pow_ne_one_of_pos_of_lt hj j.isLt
      have hwn : (ζ⁻¹ ^ j.val) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
      rw [sum_fin_pow_eq_zero_of_ne_one hwn hw1, zero_smul]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hj).symm
  simp_rw [hinner]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let k0 : Fin n := ⟨0, hn⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0, smul_smul, hn0]
  · intro j _ hj0
    have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [hjval]
  · intro hmem
    exact absurd (Finset.mem_univ k0) hmem

private lemma mul_fourierProj_eq {E : Type*} [Ring E] [Algebra ℂ E]
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {A : E} (hAn : A ^ n = 1)
    (k : Fin n) :
    A * fourierProj ζ A k = (ζ ^ k.val) • fourierProj ζ A k := by
  have : NeZero n := ⟨hn.ne'⟩
  have hζinv_n : ζ⁻¹ ^ n = 1 := by rw [inv_pow, hζ.pow_eq_one, inv_one]
  have hζk_inv_n : (ζ⁻¹ ^ k.val) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζinv_n, one_pow]
  have hval_add (j : Fin n) : (j + 1 : Fin n).val = (j.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one']
    exact Nat.add_mod_mod j.val 1 n
  have hlhs : A * fourierProj ζ A k =
      (n : ℂ)⁻¹ • ∑ j : Fin n, (ζ⁻¹ ^ (k.val * j.val)) • A ^ (j.val + 1) := by
    simp only [fourierProj, Algebra.mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_succ']
  have hrhs : (ζ ^ k.val) • fourierProj ζ A k =
      (n : ℂ)⁻¹ • ∑ j : Fin n, (ζ ^ k.val * ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val := by
    rw [fourierProj, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hlhs, hrhs]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun j ↦ ?_
  change (ζ⁻¹ ^ (k.val * j.val)) • A ^ (j.val + 1) =
    (ζ ^ k.val * ζ⁻¹ ^ (k.val * (j + 1 : Fin n).val)) • A ^ (j + 1 : Fin n).val
  have hApow : A ^ (j + 1 : Fin n).val = A ^ (j.val + 1) := by
    rw [hval_add, ← pow_eq_pow_mod _ hAn]
  have hζpow : ζ⁻¹ ^ (k.val * (j + 1 : Fin n).val) = ζ⁻¹ ^ (k.val * (j.val + 1)) := by
    rw [hval_add, pow_mul, ← pow_eq_pow_mod _ hζk_inv_n, ← pow_mul]
  have hcoeff : ζ ^ k.val * ζ⁻¹ ^ (k.val * (j.val + 1)) = ζ⁻¹ ^ (k.val * j.val) := by
    rw [mul_add, mul_one, pow_add, ← mul_assoc]
    have h1 : ζ ^ k.val * ζ⁻¹ ^ (k.val * j.val) * ζ⁻¹ ^ k.val =
        (ζ * ζ⁻¹) ^ k.val * ζ⁻¹ ^ (k.val * j.val) := by
      rw [mul_pow, mul_right_comm]
    rw [h1, mul_inv_cancel₀ (hζ.ne_zero hn.ne'), one_pow, one_mul]
  rw [hApow, hζpow, hcoeff]

private lemma pow_mul_fourierProj_eq {E : Type*} [Ring E] [Algebra ℂ E]
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {A : E} (hAn : A ^ n = 1)
    (k : Fin n) (m : ℕ) :
    A ^ m * fourierProj ζ A k = ((ζ ^ k.val) ^ m) • fourierProj ζ A k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, mul_fourierProj_eq hn hζ hAn k, Algebra.mul_smul_comm, ih,
      smul_smul, ← pow_succ']

private lemma fourierProj_isIdempotentElem {E : Type*} [Ring E] [Algebra ℂ E]
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {A : E} (hAn : A ^ n = 1)
    (k : Fin n) :
    IsIdempotentElem (fourierProj ζ A k) := by
  rw [IsIdempotentElem]
  nth_rw 1 [fourierProj]
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm (j : Fin n) :
      ((ζ⁻¹ ^ (k.val * j.val)) • A ^ j.val) * fourierProj ζ A k = fourierProj ζ A k := by
    rw [Algebra.smul_mul_assoc, pow_mul_fourierProj_eq hn hζ hAn k j.val, smul_smul, pow_mul,
      ← mul_pow, ← mul_pow, inv_mul_cancel₀ (hζ.ne_zero hn.ne'), one_pow, one_pow, one_smul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul]
  rw [inv_mul_cancel₀ hn0, one_smul]

private lemma eq_sum_smul_fourierProj {E : Type*} [Ring E] [Algebra ℂ E]
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {A : E} (hAn : A ^ n = 1) :
    A = ∑ k : Fin n, (ζ ^ k.val) • fourierProj ζ A k := by
  calc
    A = A * 1 := (mul_one A).symm
    _ = A * ∑ k : Fin n, fourierProj ζ A k := by rw [fourierProj_sum_eq_one hn hζ A]
    _ = ∑ k : Fin n, A * fourierProj ζ A k := Finset.mul_sum _ _ _
    _ = ∑ k : Fin n, (ζ ^ k.val) • fourierProj ζ A k := by
      refine Finset.sum_congr rfl fun k _ ↦ mul_fourierProj_eq hn hζ hAn k

private lemma complex_eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ}
    (hn : ‖z‖ = 1) (hre : z.re = 1) : z = 1 := by
  have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre, abs_one, hn])
  exact Complex.ext hre him

private lemma complex_eq_neg_one_of_norm_eq_one_of_re_eq_neg_one {z : ℂ}
    (hn : ‖z‖ = 1) (hre : z.re = -1) : z = -1 := by
  have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre, abs_neg, abs_one, hn])
  exact Complex.ext hre (by simp [him])

end FourierProjections

/-! ### 3. The Berman–Higman Theorem -/

section BermanHigman

/-- **Berman–Higman theorem (general finite-order units)**: for any finite group `G` and any
finite-order unit `u : (MonoidAlgebra ℤ G)ˣ` with `u ≠ 1` and `u ≠ -1`, the identity
coefficient `(u : MonoidAlgebra ℤ G).coeff 1` is `0`. -/
theorem coeff_one_eq_zero_of_isOfFinOrder_units {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hfin : IsOfFinOrder u) (hne1 : u ≠ 1) (hneNeg : u ≠ -1) :
    (u : MonoidAlgebra ℤ G).coeff 1 = 0 := by
  let n : ℕ := orderOf u
  have hn : 0 < n := hfin.orderOf_pos
  have hun : (u : MonoidAlgebra ℤ G) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℂ G := mapRingHom G (Int.castRingHom ℂ)
  have hφ_inj : Function.Injective φ :=
    MonoidAlgebra.map_injective (Int.castRingHom ℂ : ℤ →+ ℂ) Int.cast_injective
  let uC : MonoidAlgebra ℂ G := φ (u : MonoidAlgebra ℤ G)
  have huC_n : uC ^ n = 1 := by
    change φ (u : MonoidAlgebra ℤ G) ^ n = 1
    rw [← map_pow, hun, map_one]
  let V := MonoidAlgebra ℂ G
  let A : Module.End ℂ V := LinearMap.mulLeft ℂ uC
  have hAn : A ^ n = 1 := LinearMap.ext fun x ↦ by
    change (LinearMap.mulLeft ℂ uC ^ n) x = x
    rw [LinearMap.pow_mulLeft, huC_n, LinearMap.mulLeft_one, LinearMap.id_apply]
  obtain ⟨_⟩ := nonempty_fintype G
  have : Module.Finite ℂ V := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  have hfinrankV : Module.finrank ℂ V = Nat.card G := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Nat.card_eq_fintype_card]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  let P : Fin n → Module.End ℂ V := fourierProj ζ A
  let m : Fin n → ℕ := fun k ↦ Module.finrank ℂ (LinearMap.range (P k))
  have hPid (k : Fin n) : IsIdempotentElem (P k) :=
    fourierProj_isIdempotentElem hn hζ hAn k
  have hP_trace (k : Fin n) : LinearMap.trace ℂ V (P k) = (m k : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range (P k) (hPid k)).trace
  have hsum_P : ∑ k : Fin n, P k = 1 := fourierProj_sum_eq_one hn hζ A
  have hA_eq : A = ∑ k : Fin n, (ζ ^ k.val) • P k := eq_sum_smul_fourierProj hn hζ hAn
  have hsum_m : ∑ k : Fin n, m k = Nat.card G := by
    have htr := congrArg (LinearMap.trace ℂ V) hsum_P
    rw [map_sum, LinearMap.trace_one, hfinrankV] at htr
    simp_rw [hP_trace] at htr
    exact_mod_cast htr
  let u1 : ℤ := (u : MonoidAlgebra ℤ G).coeff 1
  have huC_1 : uC.coeff 1 = (u1 : ℂ) := by
    simp [uC, φ, u1]
  have htr_A : (Nat.card G : ℂ) * (u1 : ℂ) = ∑ k : Fin n, (m k : ℂ) * ζ ^ k.val := by
    have htr := congrArg (LinearMap.trace ℂ V) hA_eq
    rw [trace_mulLeft_eq, huC_1, map_sum] at htr
    refine htr.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [LinearMap.map_smul, hP_trace, smul_eq_mul, mul_comm]
  have hnorm_ζ (k : Fin n) : ‖ζ ^ k.val‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
      one_pow]) hn.ne'
  have hu1_bound : |u1| ≤ 1 := by
    have hnorm : ‖(Nat.card G : ℂ) * (u1 : ℂ)‖ ≤ (Nat.card G : ℝ) := by
      rw [htr_A]
      calc
        ‖∑ k : Fin n, (m k : ℂ) * ζ ^ k.val‖
            ≤ ∑ k : Fin n, ‖(m k : ℂ) * ζ ^ k.val‖ := norm_sum_le _ _
        _ = ∑ k : Fin n, (m k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_mul, hnorm_ζ k, mul_one, Complex.norm_natCast]
        _ = (Nat.card G : ℝ) := by exact_mod_cast hsum_m
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at hnorm
    have hGpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hr : |(u1 : ℝ)| ≤ 1 := by nlinarith
    exact_mod_cast hr
  rw [abs_le] at hu1_bound
  have hcases : u1 = -1 ∨ u1 = 0 ∨ u1 = 1 := by
    have hge : -1 ≤ u1 := hu1_bound.1
    have hle : u1 ≤ 1 := hu1_bound.2
    omega
  rcases hcases with hneg1 | hzero | hone
  · exfalso
    have hre : -(Nat.card G : ℝ) = ∑ k : Fin n, (m k : ℝ) * (ζ ^ k.val).re := by
      have := congrArg Complex.re htr_A
      simp only [hneg1, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.neg_re,
        Complex.natCast_re, Complex.re_sum, Complex.mul_re, Complex.natCast_im, zero_mul,
        sub_zero] at this
      exact this
    have hsum_nonneg : ∑ k : Fin n, (m k : ℝ) * (1 + (ζ ^ k.val).re) = 0 := by
      have hmR : (Nat.card G : ℝ) = ∑ k : Fin n, (m k : ℝ) := by exact_mod_cast hsum_m.symm
      calc
        ∑ k : Fin n, (m k : ℝ) * (1 + (ζ ^ k.val).re)
            = ∑ k : Fin n, ((m k : ℝ) + (m k : ℝ) * (ζ ^ k.val).re) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k : Fin n, (m k : ℝ)) + ∑ k : Fin n, (m k : ℝ) * (ζ ^ k.val).re :=
            Finset.sum_add_distrib
        _ = (Nat.card G : ℝ) + -(Nat.card G : ℝ) := by rw [← hmR, ← hre]
        _ = 0 := add_neg_cancel _
    have hterm_zero : ∀ k : Fin n, (m k : ℝ) * (1 + (ζ ^ k.val).re) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_nonneg
      · exact fun k ↦ hsum_nonneg k (Finset.mem_univ k)
      · intro k _
        have hre_ge : -1 ≤ (ζ ^ k.val).re := by
          have := (abs_le.mp (Complex.abs_re_le_norm (ζ ^ k.val))).1
          linarith [hnorm_ζ k]
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hA_neg_one : A = -1 := by
      rw [hA_eq]
      have hterm (k : Fin n) : (ζ ^ k.val) • P k = (-1 : ℂ) • P k := by
        by_cases hmk : m k = 0
        · have hPk0 : P k = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
            (hPid k) (by rw [hP_trace, hmk, Nat.cast_zero])
          simp [hPk0]
        · have hre_eq : (ζ ^ k.val).re = -1 := by
            have hk := hterm_zero k
            have hmkR : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk
            have h1 : 1 + (ζ ^ k.val).re = 0 := (mul_eq_zero.mp hk).resolve_left hmkR
            linarith
          rw [complex_eq_neg_one_of_norm_eq_one_of_re_eq_neg_one (hnorm_ζ k) hre_eq]
      simp_rw [hterm, ← Finset.smul_sum, hsum_P, neg_smul, one_smul]
    have huC_neg_one : uC = -1 := by
      have h1 := congrArg (fun L : Module.End ℂ V ↦ L 1) hA_neg_one
      change uC * 1 = -(1 : V) at h1
      rwa [mul_one] at h1
    have hu_neg_one : (u : MonoidAlgebra ℤ G) = -1 := by
      apply hφ_inj
      change uC = φ (-1)
      rw [huC_neg_one, map_neg, map_one]
    exact hneNeg (Units.ext hu_neg_one)
  · exact hzero
  · exfalso
    have hre : (Nat.card G : ℝ) = ∑ k : Fin n, (m k : ℝ) * (ζ ^ k.val).re := by
      have := congrArg Complex.re htr_A
      simp only [hone, Int.cast_one, mul_one, Complex.natCast_re, Complex.re_sum,
        Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero] at this
      exact this
    have hsum_nonneg : ∑ k : Fin n, (m k : ℝ) * (1 - (ζ ^ k.val).re) = 0 := by
      have hmR : (Nat.card G : ℝ) = ∑ k : Fin n, (m k : ℝ) := by exact_mod_cast hsum_m.symm
      calc
        ∑ k : Fin n, (m k : ℝ) * (1 - (ζ ^ k.val).re)
            = ∑ k : Fin n, ((m k : ℝ) - (m k : ℝ) * (ζ ^ k.val).re) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k : Fin n, (m k : ℝ)) - ∑ k : Fin n, (m k : ℝ) * (ζ ^ k.val).re :=
            Finset.sum_sub_distrib (fun k ↦ (m k : ℝ)) (fun k ↦ (m k : ℝ) * (ζ ^ k.val).re)
        _ = (Nat.card G : ℝ) - (Nat.card G : ℝ) := by rw [← hmR, ← hre]
        _ = 0 := sub_self _
    have hterm_zero : ∀ k : Fin n, (m k : ℝ) * (1 - (ζ ^ k.val).re) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_nonneg
      · exact fun k ↦ hsum_nonneg k (Finset.mem_univ k)
      · intro k _
        have hre_le : (ζ ^ k.val).re ≤ 1 := by
          linarith [Complex.re_le_norm (ζ ^ k.val), hnorm_ζ k]
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hPk_zero : ∀ k : Fin n, k.val ≠ 0 → P k = 0 := by
      intro k hk0
      have hζk_ne : ζ ^ k.val ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk0 k.isLt
      have hre_ne : (ζ ^ k.val).re ≠ 1 := fun h ↦
        hζk_ne (complex_eq_one_of_norm_eq_one_of_re_eq_one (hnorm_ζ k) h)
      have hmkR : (m k : ℝ) = 0 :=
        (mul_eq_zero.mp (hterm_zero k)).resolve_right (sub_ne_zero.mpr (Ne.symm hre_ne))
      have hmk : m k = 0 := Nat.cast_eq_zero.mp hmkR
      exact LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hPid k)
        (by rw [hP_trace, hmk, Nat.cast_zero])
    let k0 : Fin n := ⟨0, hn⟩
    have hPk0 : P k0 = 1 := by
      have hsum := hsum_P
      rw [Finset.sum_eq_single k0] at hsum
      · exact hsum
      · intro k _ hkne
        exact hPk_zero k (fun h ↦ hkne (Fin.ext h))
      · intro hmem
        exact absurd (Finset.mem_univ k0) hmem
    have hA_one : A = 1 := by
      rw [hA_eq, Finset.sum_eq_single k0]
      · simp [k0, hPk0]
      · intro k _ hkne
        rw [hPk_zero k (fun h ↦ hkne (Fin.ext h)), smul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ k0) hmem
    have huC_one : uC = 1 := by
      have h1 := congrArg (fun L : Module.End ℂ V ↦ L 1) hA_one
      change uC * 1 = (1 : V) at h1
      rwa [mul_one] at h1
    have hu_one : (u : MonoidAlgebra ℤ G) = 1 := by
      apply hφ_inj
      change uC = φ 1
      rw [huC_one, map_one]
    exact hne1 (Units.ext hu_one)

/-- **Berman–Higman theorem (normalized torsion units)**: for any finite group `G` and any
nontrivial torsion normalized unit `u ∈ normalizedUnits ℤ G`, the identity coefficient
`(u : MonoidAlgebra ℤ G).coeff 1` is `0`. -/
theorem coeff_one_eq_zero_of_isOfFinOrder {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits ℤ G)
    (hfin : IsOfFinOrder u) (hne : u ≠ 1) :
    (u : MonoidAlgebra ℤ G).coeff 1 = 0 :=
  coeff_one_eq_zero_of_isOfFinOrder_units hfin hne fun hneg ↦
    neg_one_notMem_normalizedUnits (hneg ▸ hu)

/-- **Berman–Higman trace vanishing**: for any finite group `G` and any nontrivial torsion
normalized unit `u ∈ normalizedUnits ℤ G`, the universal class trace at `ConjClasses.mk 1`
vanishes: `classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk 1) = 0`. -/
theorem classTraceLinearMap_mk_one_eq_zero_of_isOfFinOrder {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits ℤ G)
    (hfin : IsOfFinOrder u) (hne : u ≠ 1) :
    classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk 1) = 0 := by
  rw [classTraceLinearMap_mk_one, coeff_one_eq_zero_of_isOfFinOrder hu hfin hne]

end BermanHigman

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for `G = Multiplicative (ZMod 2)`: the nontrivial group element
`Multiplicative.ofAdd 1` embeds as a normalized unit `u` of order `2` with `u ≠ 1`,
`(u : MonoidAlgebra ℤ G).coeff 1 = 0`, and
`classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk 1) = 0`. -/
theorem exists_normalizedUnits_isOfFinOrder_zmod_two :
    ∃ u : (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))ˣ,
      u ∈ normalizedUnits ℤ (Multiplicative (ZMod 2)) ∧
      IsOfFinOrder u ∧ orderOf u = 2 ∧ u ≠ 1 ∧
      (u : MonoidAlgebra ℤ (Multiplicative (ZMod 2))).coeff 1 = 0 ∧
      classTraceLinearMap ℤ (Multiplicative (ZMod 2))
        (u : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (ConjClasses.mk 1) = 0 := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let u : (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))ˣ :=
    (of ℤ (Multiplicative (ZMod 2))).toHomUnits g
  have hu : u ∈ normalizedUnits ℤ (Multiplicative (ZMod 2)) :=
    of_mem_normalizedUnits g
  have hg2 : g ^ 2 = 1 := by decide
  have hu2 : u ^ 2 = 1 := by
    rw [← map_pow, hg2, map_one]
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hu2⟩
  have hne : u ≠ 1 := by
    intro h1
    have hcoeff := congrArg (fun v : (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))ˣ ↦
      (v : MonoidAlgebra ℤ (Multiplicative (ZMod 2))).coeff g) h1
    have hg1 : g ≠ 1 := by decide
    simp [u, of_apply, one_def, coeff_single, hg1.symm] at hcoeff
  have hord : orderOf u = 2 := by
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hu2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h2
  exact ⟨u, hu, hfin, hord, hne, coeff_one_eq_zero_of_isOfFinOrder hu hfin hne,
    classTraceLinearMap_mk_one_eq_zero_of_isOfFinOrder hu hfin hne⟩

end Witness

end MonoidAlgebra
