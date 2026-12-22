/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction

/-!
# Periodic Continued Fractions, Infinite Series, and Frobenius Linearity in $K((z^{-1}))$

This module develops periodic continued fractions, valuation-topology infinite sums, and
characteristic-$p$ Frobenius linearity over formal Laurent series at infinity $K((z^{-1}))$
under standard Lean axioms:

1. **Continuant-matrix bridges and characteristic-$2$ palindrome symmetry**: identification of
   `cfStepMat`, `cfMat`, `cfNum`, and `cfDen` with `GenContFract.simpStepMatrix`,
   `GenContFract.continuantMatrix`, and `GenContFract.continuant`, together with the
   characteristic-$2$ palindromic transfer-matrix formula `cfMat_palindrome_step_charTwo`.
2. **Convergence, infinite sums, and Frobenius linearity**: valuation convergence
   `cfConv a → cfLimit a`, leading order and nonvanishing of `cfLimit a` when $a_0 \ne 0$,
   convergence of partial sums to `HasSum`, Frobenius $p$-th power preservation on `HasSum` and
   iterated $2^i$-th power preservation on `tsum` in characteristic $2$, power-series `HasSum`
   representations, and geometric series `(1 - X^d)⁻¹`.
3. **Möbius shifts and quadraticity of periodic continued fractions**: exact Möbius transformation
   `cfLimit_eq_mobius_shift`, the quadratic relation for purely periodic continued fractions, and
   degree-$2$ algebraic equations over $K[z]$ for all purely and eventually periodic continued
   fractions (`isQuadratic_cfLimit_of_purelyPeriodic`,
   `isQuadratic_cfLimit_of_eventuallyPeriodic`).
4. **Concrete periodic witnesses**: purely periodic $[z; z, z, \dots]$ over any field $K$,
   eventually periodic `cfSeqZModTwoX` over $\mathbb{F}_2$, and eventually periodic
   $[0; z, z^2, z, z^2, \dots]$ (`cfSeqAltXSq`) over any field $K$.

## Main definitions

- `LaurentSeries.cfSeqAltXSq`: alternating $[0; z, z^2, z, z^2, \dots]$ partial-quotient
  sequence over any semiring.

## Main results

- `LaurentSeries.cfStepMat_eq_simpStepMatrix`, `LaurentSeries.cfMat_eq_continuantMatrix`,
  `LaurentSeries.cfNum_eq_continuant`, `LaurentSeries.cfDen_eq_continuant`,
  `LaurentSeries.cfMat_palindrome_step_charTwo`
- `LaurentSeries.tendsto_cfConv_cfLimit`, `LaurentSeries.order_cfLimit`,
  `LaurentSeries.cfLimit_ne_zero`, `LaurentSeries.tendsto_inv_cfConv_inv_cfLimit`,
  `LaurentSeries.hasSum_of_tendsto_partialSum`, `LaurentSeries.hasSum_pow_char`,
  `LaurentSeries.tsum_pow_two_pow`, `LaurentSeries.hasSum_single_ofPowerSeries`,
  `LaurentSeries.hasSum_geom_single_pow`
- `LaurentSeries.cfLimit_eq_mobius_shift`,
  `LaurentSeries.cfLimit_quadratic_eq_of_purelyPeriodic`,
  `LaurentSeries.isQuadratic_cfLimit_of_purelyPeriodic`,
  `LaurentSeries.isQuadratic_cfLimit_of_eventuallyPeriodic`
- `LaurentSeries.isQuadratic_cfLimit_const_X`, `LaurentSeries.isQuadratic_cfLimit_zmodTwo_X`,
  `LaurentSeries.isQuadratic_cfLimit_altXSq`

## References

* A. Bultheel, *Laurent Series and their Padé Approximations*, Operator Theory: Advances and
  Applications, Vol. 27, Birkhäuser, Basel, 1987, `doi:10.1007/978-3-0348-9306-0`,
  `ISBN 978-3-7643-1940-3`.
* J. W. S. Cassels, *Local Fields*, London Mathematical Society Student Texts, Vol. 3,
  Cambridge University Press, 1986, `doi:10.1017/cbo9781139171885`.
* G. Larcher and H. Niederreiter, *Generalized $(t, s)$-sequences, Kronecker-type sequences, and
  Diophantine approximations of formal Laurent series*, Trans. Amer. Math. Soc. **347** (1995),
  no. 6, 2051–2073, `doi:10.1090/s0002-9947-1995-1290724-1`.
* W. M. Schmidt, *On continued fractions and diophantine approximation in power series fields*,
  Acta Arith. **95** (2000), no. 2, 139–166, `doi:10.4064/aa-95-2-139-166`.
* Alain Lasjaunias, *On A Family Of 2-Automatic Sequences Derived From Ultimately Periodic
  Sequences And Generating Algebraic Continued Fractions In F2((1/T))*, arXiv:2212.00516 (2022)
  (source licensed under CC0 1.0).
-/

public section

open Filter HahnSeries Topology
open scoped LaurentSeries Polynomial Matrix

namespace LaurentSeries

/-! ### Continuant-Matrix Bridges and Characteristic-2 Palindrome Symmetry -/

section ContinuantBridges

variable {K : Type*} [Field K]

/-- The step matrix `cfStepMat p` coincides with `GenContFract.simpStepMatrix p`. -/
theorem cfStepMat_eq_simpStepMatrix (p : Polynomial K) :
    cfStepMat p = GenContFract.simpStepMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The cumulative convergent matrix `cfMat a n` equals the list continuant matrix of the
prefix `[a 0, ..., a n]`. -/
theorem cfMat_eq_continuantMatrix (a : ℕ → Polynomial K) (n : ℕ) :
    cfMat a n = GenContFract.continuantMatrix ((List.range (n + 1)).map a) := by
  induction n with
  | zero =>
    simp [cfStepMat_eq_simpStepMatrix]
  | succ n ih =>
    rw [cfMat_succ, ih,
      show List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] from List.range_succ,
      List.map_append, List.map_singleton, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_singleton, cfStepMat_eq_simpStepMatrix]

/-- The `n`-th convergent numerator `cfNum a n` equals the Euler continuant of
`[a 0, ..., a n]`. -/
theorem cfNum_eq_continuant (a : ℕ → Polynomial K) (n : ℕ) :
    cfNum a n = GenContFract.continuant ((List.range (n + 1)).map a) := by
  rw [cfNum_def, cfMat_eq_continuantMatrix, GenContFract.continuantMatrix_zero_zero]

/-- The `n`-th convergent denominator `cfDen a n` equals the Euler continuant of
`[a 1, ..., a n]`. -/
theorem cfDen_eq_continuant (a : ℕ → Polynomial K) (n : ℕ) :
    cfDen a n = GenContFract.continuant ((List.range n).map fun k ↦ a (k + 1)) := by
  rw [cfDen_def, cfMat_eq_continuantMatrix, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  exact GenContFract.continuantMatrix_one_zero (a 0) ((List.range n).map fun k ↦ a (k + 1))

/-- Palindromic doubling identity for continuant transfer matrices over any commutative ring `R`
of characteristic `2`: if `w.reverse = w` and `M = continuantMatrix w`, then
`continuantMatrix (w ++ [c] ++ w)` has `(0, 0)`-entry `c * M 0 0 ^ 2` and `(1, 0)`-entry
`c * M 0 0 * M 1 0 + 1`. -/
theorem cfMat_palindrome_step_charTwo {R : Type*} [CommRing R] [CharP R 2] {w : List R}
    (hrev : w.reverse = w) (c : R) :
    let M := GenContFract.continuantMatrix w
    GenContFract.continuantMatrix (w ++ [c] ++ w) 0 0 = c * M 0 0 ^ 2 ∧
      GenContFract.continuantMatrix (w ++ [c] ++ w) 1 0 = c * M 0 0 * M 1 0 + 1 := by
  dsimp only
  set M := GenContFract.continuantMatrix w
  have htr : M.transpose = M := by
    dsimp only [M]
    rw [GenContFract.transpose_continuantMatrix, hrev]
  have h01 : M 0 1 = M 1 0 := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) R ↦ N 1 0) htr
    simpa [Matrix.transpose_apply] using h
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (-1 : R) ^ w.length := by
    have h := GenContFract.det_continuantMatrix w
    simpa [M, Matrix.det_fin_two] using h
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hneg1 : (-1 : R) = 1 := by
    calc
      (-1 : R) = -1 + 2 := by rw [h2, add_zero]
      _ = 1 := by ring
  have hprod : M 0 0 * M 1 1 + M 1 0 * M 1 0 = 1 := by
    rw [h01, hneg1, one_pow] at hdet
    have hsub_add : ∀ x y : R, x + y = x - y + 2 * y := fun x y ↦ by ring
    rw [hsub_add, hdet, h2, zero_mul, add_zero]
  have hmul :
      GenContFract.continuantMatrix (w ++ [c] ++ w) =
        M * GenContFract.simpStepMatrix c * M := by
    rw [GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_singleton]
  constructor
  · rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, h01]
    simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
      GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one]
    calc
      (M 0 0 * c + M 1 0 * 1) * M 0 0 + (M 0 0 * 1 + M 1 0 * 0) * M 1 0
          = c * M 0 0 ^ 2 + 2 * (M 0 0 * M 1 0) := by ring
      _ = c * M 0 0 ^ 2 := by rw [h2, zero_mul, add_zero]
  · rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
      GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one]
    calc
      (M 1 0 * c + M 1 1 * 1) * M 0 0 + (M 1 0 * 1 + M 1 1 * 0) * M 1 0
          = c * M 0 0 * M 1 0 + (M 0 0 * M 1 1 + M 1 0 * M 1 0) := by ring
      _ = c * M 0 0 * M 1 0 + 1 := by rw [hprod]

end ContinuantBridges

/-! ### Convergence, Infinite Sums, and Frobenius Linearity -/

section ConvergenceAndHasSum

variable {K : Type*} [Field K]

/-- The convergents `cfConv a n` converge to `cfLimit a` in the valuation topology on
`LaurentSeries K` whenever `1 ≤ (a n).natDegree` for all `n ≥ 1`. -/
theorem tendsto_cfConv_cfLimit {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) :
    Filter.Tendsto (cfConv a) Filter.atTop (nhds (cfLimit a)) := by
  rw [TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro D
  filter_upwards [Filter.eventually_ge_atTop D.toNat] with n hn
  have hord : (cfConv a n - cfLimit a).orderTop =
      (((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ) : ℤ) := by
    rw [← neg_sub (cfLimit a) (cfConv a n), HahnSeries.orderTop_neg,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (cfLimit_sub_cfConv_ne_zero ha n),
      order_cfLimit_sub_cfConv ha n]
  rw [hord, WithTop.coe_le_coe]
  have h1 := natDegree_cfDen_ge ha n
  have h2 := natDegree_cfDen_ge ha (n + 1)
  omega

private lemma coeff_cfLimit_neg_natDegree_ne_zero {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (ha0 : a 0 ≠ 0) :
    (cfLimit a).coeff (-((a 0).natDegree : ℤ)) ≠ 0 := by
  have hk_lt : -((a 0).natDegree : ℤ) <
      ((cfDen a 0).natDegree : ℤ) + ((cfDen a 1).natDegree : ℤ) := by
    have h1 := ha 1 le_rfl
    simp only [cfDen_zero, Polynomial.natDegree_one, cfDen_one]
    omega
  rw [coeff_cfLimit_eq_coeff_cfConv ha 0 hk_lt, cfConv_zero, coeff_polyAtInf,
    ite_eq_left (by omega), show (-(-(a 0).natDegree : ℤ)).toNat = (a 0).natDegree by omega]
  exact Polynomial.leadingCoeff_ne_zero.mpr ha0

/-- When `a 0 ≠ 0` and `1 ≤ (a n).natDegree` for all `n ≥ 1`, `cfLimit a ≠ 0`. -/
theorem cfLimit_ne_zero {a : ℕ → Polynomial K} (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree)
    (ha0 : a 0 ≠ 0) :
    cfLimit a ≠ 0 :=
  fun h0 ↦ coeff_cfLimit_neg_natDegree_ne_zero ha ha0 (by rw [h0, HahnSeries.coeff_zero])

/-- When `a 0 ≠ 0` and `1 ≤ (a n).natDegree` for all `n ≥ 1`, the limit `cfLimit a` has
order `-(a 0).natDegree`. -/
theorem order_cfLimit {a : ℕ → Polynomial K} (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree)
    (ha0 : a 0 ≠ 0) :
    (cfLimit a).order = -((a 0).natDegree : ℤ) := by
  have hlead := coeff_cfLimit_neg_natDegree_ne_zero ha ha0
  have hne : cfLimit a ≠ 0 := cfLimit_ne_zero ha ha0
  have htop : (cfLimit a).orderTop = (-((a 0).natDegree : ℤ) : ℤ) := by
    refine HahnSeries.orderTop_eq_of_le ?_ fun k hk ↦ ?_
    · rwa [HahnSeries.mem_support]
    · by_contra hlt
      rw [HahnSeries.mem_support, coeff_cfLimit_def, ite_eq_left (not_le.mp hlt)] at hk
      exact hk rfl
  exact WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)

/-- The reciprocal convergents `(cfConv a n)⁻¹` converge to `(cfLimit a)⁻¹` whenever
`a 0 ≠ 0` and `1 ≤ (a n).natDegree` for all `n ≥ 1`. -/
theorem tendsto_inv_cfConv_inv_cfLimit {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (ha0 : a 0 ≠ 0) :
    Filter.Tendsto (fun n ↦ (cfConv a n)⁻¹) Filter.atTop (nhds (cfLimit a)⁻¹) :=
  (tendsto_cfConv_cfLimit ha).inv₀ (cfLimit_ne_zero ha ha0)

/-- In `LaurentSeries K`, convergence of partial sums `∑ k ∈ Finset.range n, f k` to `s`
implies unconditional summability `HasSum f s` (by ultrametricity). -/
theorem hasSum_of_tendsto_partialSum {f : ℕ → LaurentSeries K} {s : LaurentSeries K}
    (hf : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k) Filter.atTop (nhds s)) :
    HasSum f s := by
  rw [HasSum, SummationFilter.unconditional_filter, TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro D
  have hD := (TauCeti.tendsto_laurentSeries_iff_orderTop_sub _ _).mp hf D
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hD
  have hterm : ∀ k ≥ N, ∀ z : ℤ, (z : WithTop ℤ) < D → (f k).coeff z = 0 := by
    intro k hk z hz
    have hk1 := HahnSeries.le_orderTop_iff_forall.mp (hN (k + 1) (by omega)) z hz
    have hk0 := HahnSeries.le_orderTop_iff_forall.mp (hN k hk) z hz
    have hfk : f k =
        (∑ j ∈ Finset.range (k + 1), f j - s) - (∑ j ∈ Finset.range k, f j - s) := by
      rw [Finset.sum_range_succ]; ring
    rw [hfk, HahnSeries.coeff_sub, hk1, hk0, sub_self]
  rw [Filter.eventually_atTop]
  refine ⟨Finset.range N, fun S hS ↦ ?_⟩
  rw [HahnSeries.le_orderTop_iff_forall]
  intro z hz
  have hdecomp : ∑ k ∈ S, f k - s =
      (∑ k ∈ Finset.range N, f k - s) + ∑ k ∈ S \ Finset.range N, f k := by
    have hsplit := Finset.sum_sdiff hS (f := f)
    rw [add_comm] at hsplit
    rw [← hsplit]; ring
  rw [hdecomp, HahnSeries.coeff_add,
    HahnSeries.le_orderTop_iff_forall.mp (hN N le_rfl) z hz, zero_add, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_ge : N ≤ k := by
    by_contra hlt
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  exact hterm k hk_ge z hz

/-- In characteristic `p`, the Frobenius `p`-th power map preserves `HasSum` on
`LaurentSeries K`. -/
theorem hasSum_pow_char {ι : Type*} (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : ι → LaurentSeries K} {s : LaurentSeries K} (hf : HasSum f s) :
    HasSum (fun i ↦ f i ^ p) (s ^ p) := by
  have hchar : CharP (LaurentSeries K) p :=
    (RingHom.charP_iff (HahnSeries.C : K →+* LaurentSeries K)
      (RingHom.injective _) p).mp inferInstance
  have hexp : ExpChar (LaurentSeries K) p := expChar_prime (LaurentSeries K) p
  have hpow : Tendsto (fun x : LaurentSeries K ↦ x ^ p) (nhds s) (nhds (s ^ p)) :=
    (continuous_pow p).continuousAt.tendsto
  have hcomp := hpow.comp hf
  rw [HasSum]
  simpa only [Function.comp_def, sum_pow_char] using hcomp

/-- In characteristic `2`, iterated squaring commutes with `tsum` on any summable family
in `LaurentSeries K`: `(∑' m, f m) ^ 2 ^ i = ∑' m, f m ^ 2 ^ i`. -/
theorem tsum_pow_two_pow [CharP K 2] {ι : Type*} {f : ι → LaurentSeries K}
    (hf : Summable f) (i : ℕ) :
    (∑' m, f m) ^ 2 ^ i = ∑' m, f m ^ 2 ^ i := by
  have hhas : ∀ k : ℕ, HasSum (fun m ↦ f m ^ 2 ^ k) ((∑' m, f m) ^ 2 ^ k) := by
    intro k
    induction k with
    | zero => simpa using hf.hasSum
    | succ k ih =>
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have ih2 := hasSum_pow_char 2 ih
      simpa only [← pow_mul, ← pow_succ] using ih2
  exact (hhas i).tsum_eq.symm

/-- Every formal power series `PowerSeries.mk s` embedded into `LaurentSeries K` via
`HahnSeries.ofPowerSeries` equals the unconditional sum of its monomials `single n (s n)`. -/
theorem hasSum_single_ofPowerSeries (s : ℕ → K) :
    HasSum (fun n : ℕ ↦ (HahnSeries.single (n : ℤ) (s n) : LaurentSeries K))
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s)) := by
  apply hasSum_of_tendsto_partialSum
  rw [TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro D
  filter_upwards [Filter.eventually_ge_atTop D.toNat] with n hn
  rw [HahnSeries.le_orderTop_iff_forall]
  intro z hz
  have hzd : z < D := WithTop.coe_lt_coe.mp hz
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases hz0 : z < 0
  · have h1 : ∑ k ∈ Finset.range n,
        (HahnSeries.single (k : ℤ) (s k) : LaurentSeries K).coeff z = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    have h2 : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s)).coeff z = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      refine HahnSeries.embDomain_of_notMem_range ?_
      rintro ⟨k, hk⟩
      simp only [Nat.castOrderEmbedding_apply] at hk
      omega
    rw [h1, h2, sub_zero]
  · have hz_nonneg : 0 ≤ z := not_lt.mp hz0
    have hzn : z.toNat < n := by omega
    have h1 : ∑ k ∈ Finset.range n,
        (HahnSeries.single (k : ℤ) (s k) : LaurentSeries K).coeff z = s z.toNat := by
      rw [Finset.sum_eq_single z.toNat]
      · rw [HahnSeries.coeff_single, ite_eq_left (by omega)]
      · intro k _ hkne
        rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hzn)).elim
    have h2 : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk s)).coeff z = s z.toNat := by
      rw [HahnSeries.ofPowerSeries_apply,
        show z = (Nat.castOrderEmbedding : ℕ ↪o ℤ) z.toNat from
          (Int.toNat_of_nonneg hz_nonneg).symm,
        HahnSeries.embDomain_coeff, HahnSeries.coeff_toPowerSeries_symm, PowerSeries.coeff_mk]
      congr 1
    rw [h1, h2, sub_self]

private lemma one_sub_single_ne_zero_and_orderTop_inv {d : ℕ} (hd : 1 ≤ d) :
    let r : LaurentSeries K := HahnSeries.single (d : ℤ) (1 : K)
    (1 : LaurentSeries K) - r ≠ 0 ∧ ((1 : LaurentSeries K) - r)⁻¹.orderTop = (0 : ℤ) := by
  intro r
  have h1r_ne : (1 : LaurentSeries K) - r ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LaurentSeries K ↦ f.coeff 0) h0
    have hrc : r.coeff 0 = 0 := by
      dsimp only [r]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl, hrc, sub_zero,
      HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  have h1r_ord : ((1 : LaurentSeries K) - r).orderTop = (0 : ℤ) := by
    refine HahnSeries.orderTop_eq_of_le ?_ fun k hk ↦ ?_
    · have hrc : r.coeff 0 = 0 := by
        dsimp only [r]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
      rw [HahnSeries.mem_support, HahnSeries.coeff_sub, HahnSeries.coeff_one,
        ite_eq_left rfl, hrc, sub_zero]
      exact one_ne_zero
    · by_contra hlt
      have hk0 : k < 0 := not_le.mp hlt
      have hrc : r.coeff k = 0 := by
        dsimp only [r]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
      rw [HahnSeries.mem_support, HahnSeries.coeff_sub, HahnSeries.coeff_one,
        ite_eq_right (by omega), hrc, sub_zero] at hk
      exact hk rfl
  refine ⟨h1r_ne, ?_⟩
  have hmul : ((1 : LaurentSeries K) - r) * ((1 : LaurentSeries K) - r)⁻¹ = 1 :=
    mul_inv_cancel₀ h1r_ne
  have hord_mul := congrArg HahnSeries.orderTop hmul
  rw [HahnSeries.orderTop_mul, h1r_ord, HahnSeries.orderTop_one] at hord_mul
  cases h : ((1 : LaurentSeries K) - r)⁻¹.orderTop with
  | top =>
    rw [h, add_top] at hord_mul
    exact absurd hord_mul (by decide)
  | coe z =>
    rw [h, ← WithTop.coe_add, zero_add] at hord_mul
    exact hord_mul ▸ rfl

/-- Geometric series identity in `LaurentSeries K`: for `d ≥ 1`, the monomials `X ^ (d * m)`
sum unconditionally to `(1 - X ^ d)⁻¹`. -/
theorem hasSum_geom_single_pow {d : ℕ} (hd : 1 ≤ d) :
    HasSum (fun m : ℕ ↦ (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K))
      (1 - HahnSeries.single (d : ℤ) (1 : K))⁻¹ := by
  set r : LaurentSeries K := HahnSeries.single (d : ℤ) (1 : K)
  obtain ⟨h1r_ne, hinv_ord⟩ := one_sub_single_ne_zero_and_orderTop_inv (K := K) hd
  apply hasSum_of_tendsto_partialSum
  rw [TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro D
  filter_upwards [Filter.eventually_ge_atTop D.toNat] with n hn
  have htele : (1 - r) *
      ∑ m ∈ Finset.range n, (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) =
      1 - HahnSeries.single ((d * n : ℕ) : ℤ) (1 : K) := by
    have hmul_sum :
        (1 - r) * ∑ m ∈ Finset.range n,
          (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) =
        ∑ m ∈ Finset.range n,
          ((HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) -
            HahnSeries.single ((d * (m + 1) : ℕ) : ℤ) (1 : K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sub_mul, one_mul]
      congr 1
      dsimp only [r]
      rw [HahnSeries.single_mul_single, one_mul, Nat.mul_add, Nat.mul_one, Nat.cast_add, add_comm]
    rw [hmul_sum, Finset.sum_range_sub'
      (fun m ↦ (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K)) n]
    simp
  have hdiff : ∑ m ∈ Finset.range n,
      (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) - (1 - r)⁻¹ =
      -((1 - r)⁻¹ * HahnSeries.single ((d * n : ℕ) : ℤ) (1 : K)) := by
    calc
      ∑ m ∈ Finset.range n,
          (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) - (1 - r)⁻¹
          = (1 - r)⁻¹ * ((1 - r) * ∑ m ∈ Finset.range n,
              (HahnSeries.single ((d * m : ℕ) : ℤ) (1 : K) : LaurentSeries K) - 1) := by
            rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ h1r_ne, one_mul]
      _ = (1 - r)⁻¹ * ((1 - HahnSeries.single ((d * n : ℕ) : ℤ) (1 : K)) - 1) := by
            rw [htele]
      _ = -((1 - r)⁻¹ * HahnSeries.single ((d * n : ℕ) : ℤ) (1 : K)) := by ring
  rw [hdiff, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, hinv_ord, WithTop.coe_zero,
    zero_add, HahnSeries.orderTop_single (one_ne_zero : (1 : K) ≠ 0), WithTop.coe_le_coe]
  have hmul_le : n ≤ d * n := Nat.le_mul_of_pos_left n hd
  omega

end ConvergenceAndHasSum

/-! ### Möbius Shift and Quadraticity of Periodic Continued Fractions -/

section PeriodicContinuedFractions

variable {K : Type*} [Field K]

private lemma shift_head_ne_zero {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) : a 1 ≠ 0 := by
  have h1 := ha 1 le_rfl
  intro h0
  rw [h0, Polynomial.natDegree_zero] at h1
  omega

/-- Iterated Möbius shift identity for regular continued fractions: for every `d ≥ 1`,
`cfLimit a = (p * η + p') / (q * η + q')` with `q * η + q' ≠ 0`, where
`[[p, p'], [q, q']] = cfMat a (d - 1)` and `η = cfLimit (fun n ↦ a (n + d))`. -/
theorem cfLimit_eq_mobius_shift {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (d : ℕ) (hd : 1 ≤ d) :
    polyAtInf (cfMat a (d - 1) 1 0) * cfLimit (fun n ↦ a (n + d)) +
        polyAtInf (cfMat a (d - 1) 1 1) ≠ 0 ∧
      cfLimit a =
        (polyAtInf (cfMat a (d - 1) 0 0) * cfLimit (fun n ↦ a (n + d)) +
          polyAtInf (cfMat a (d - 1) 0 1)) /
        (polyAtInf (cfMat a (d - 1) 1 0) * cfLimit (fun n ↦ a (n + d)) +
          polyAtInf (cfMat a (d - 1) 1 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  induction k generalizing a with
  | zero =>
    have hb : ∀ n ≥ 1, 1 ≤ (a (n + 1)).natDegree := fun n hn ↦ ha (n + 1) (by omega)
    have hne : cfLimit (fun n ↦ a (n + 1)) ≠ 0 :=
      cfLimit_ne_zero hb (shift_head_ne_zero ha)
    refine ⟨?_, ?_⟩
    · simpa [cfMat_zero, cfStepMat_10, cfStepMat_11] using hne
    · rw [Nat.add_sub_cancel, cfMat_zero, cfStepMat_00, cfStepMat_01, cfStepMat_10,
        cfStepMat_11, map_one, map_zero, one_mul, add_zero, add_div,
        mul_div_cancel_right₀ _ hne, one_div]
      exact cfLimit_eq_add_inv_shift ha
  | succ k ih =>
    set b : ℕ → Polynomial K := fun n ↦ a (n + 1)
    have hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree := fun n hn ↦ ha (n + 1) (by omega)
    have hb_ne : cfLimit b ≠ 0 := cfLimit_ne_zero hb (shift_head_ne_zero ha)
    obtain ⟨hden_b, hlim_b⟩ := ih hb (by omega)
    rw [Nat.add_sub_cancel] at hden_b hlim_b
    have hshift_eq : (fun n ↦ b (n + (k + 1))) = (fun n ↦ a (n + (k + 1 + 1))) := by
      funext n
      dsimp only [b]
      rw [Nat.add_assoc]
    rw [hshift_eq] at hden_b hlim_b
    set η := cfLimit (fun n ↦ a (n + (k + 1 + 1)))
    set num_b := polyAtInf (cfMat b k 0 0) * η + polyAtInf (cfMat b k 0 1)
    set den_b := polyAtInf (cfMat b k 1 0) * η + polyAtInf (cfMat b k 1 1)
    have hnum_b_ne : num_b ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hlim_b
      exact hb_ne hlim_b
    have hM00 : cfMat a (k + 1) 0 0 = a 0 * cfMat b k 0 0 + cfMat b k 1 0 := by
      rw [cfMat_shift, Matrix.mul_apply, Fin.sum_univ_two, cfStepMat_00, cfStepMat_01, one_mul]
    have hM01 : cfMat a (k + 1) 0 1 = a 0 * cfMat b k 0 1 + cfMat b k 1 1 := by
      rw [cfMat_shift, Matrix.mul_apply, Fin.sum_univ_two, cfStepMat_00, cfStepMat_01, one_mul]
    have hM10 : cfMat a (k + 1) 1 0 = cfMat b k 0 0 := by
      rw [cfMat_shift, Matrix.mul_apply, Fin.sum_univ_two, cfStepMat_10, cfStepMat_11,
        one_mul, zero_mul, add_zero]
    have hM11 : cfMat a (k + 1) 1 1 = cfMat b k 0 1 := by
      rw [cfMat_shift, Matrix.mul_apply, Fin.sum_univ_two, cfStepMat_10, cfStepMat_11,
        one_mul, zero_mul, add_zero]
    rw [Nat.add_sub_cancel, hM00, hM01, hM10, hM11]
    refine ⟨hnum_b_ne, ?_⟩
    have hnum_a : polyAtInf (a 0 * cfMat b k 0 0 + cfMat b k 1 0) * η +
        polyAtInf (a 0 * cfMat b k 0 1 + cfMat b k 1 1) =
        polyAtInf (a 0) * num_b + den_b := by
      simp only [map_add, map_mul, num_b, den_b]
      ring
    rw [hnum_a, add_div, mul_div_cancel_right₀ _ hnum_b_ne, cfLimit_eq_add_inv_shift ha, hlim_b,
      inv_div]

/-- Purely periodic continued fractions satisfy an explicit quadratic equation over `K[z]`:
if `a (n + d) = a n` for all `n`, with `M = cfMat a (d - 1)`, then
`M_{1,0} ξ^2 + (M_{1,1} - M_{0,0}) ξ - M_{0,1} = 0`. -/
theorem cfLimit_quadratic_eq_of_purelyPeriodic {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) {d : ℕ} (hd : 1 ≤ d)
    (hper : ∀ n, a (n + d) = a n) :
    polyAtInf (cfMat a (d - 1) 1 0) * (cfLimit a) ^ 2 +
      polyAtInf (cfMat a (d - 1) 1 1 - cfMat a (d - 1) 0 0) * (cfLimit a) -
      polyAtInf (cfMat a (d - 1) 0 1) = 0 := by
  obtain ⟨hden, hmob⟩ := cfLimit_eq_mobius_shift ha d hd
  have hshift : (fun n ↦ a (n + d)) = a := funext hper
  rw [hshift] at hden hmob
  set α := cfLimit a
  set p := polyAtInf (cfMat a (d - 1) 0 0)
  set p' := polyAtInf (cfMat a (d - 1) 0 1)
  set q := polyAtInf (cfMat a (d - 1) 1 0)
  set q' := polyAtInf (cfMat a (d - 1) 1 1)
  have hmul : α * (q * α + q') = p * α + p' := by
    calc
      α * (q * α + q') = ((p * α + p') / (q * α + q')) * (q * α + q') :=
        congrArg (· * (q * α + q')) hmob
      _ = p * α + p' := div_mul_cancel₀ _ hden
  rw [map_sub, ← sub_eq_zero]
  calc
    q * α ^ 2 + (q' - p) * α - p' - 0
        = α * (q * α + q') - (p * α + p') := by ring
    _ = 0 := sub_eq_zero.mpr hmul

private theorem natDegree_quadratic_eq_two {R : Type*} [Semiring R] {A B C : R} (hA : A ≠ 0) :
    (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C).natDegree =
      2 := by
  have hA2 : (Polynomial.C A * Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul_X_pow 2 A hA]
  have hlt : (Polynomial.C B * Polynomial.X + Polynomial.C C).natDegree <
      (Polynomial.C A * Polynomial.X ^ 2).natDegree := by
    rw [hA2]
    have h1 : (Polynomial.C B * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le B Polynomial.X).trans Polynomial.natDegree_X_le
    have h0 : (Polynomial.C C).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hA2]

private theorem quadratic_eq_of_natDegree_eq_two {R : Type*} [CommRing R]
    {Q : Polynomial R} (hQ : Q.natDegree = 2) :
    Q = Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (Q.coeff 1) * Polynomial.X +
      Polynomial.C (Q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · have hzero : Q.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hzero]

/-- Every purely periodic regular continued fraction `[a_0; a_1, ...]` with `deg a_n ≥ 1`
(`n ≥ 1`) satisfies a polynomial equation of exact degree `2` over `K[z]`. -/
theorem isQuadratic_cfLimit_of_purelyPeriodic {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) {d : ℕ} (hd : 1 ≤ d)
    (hper : ∀ n, a (n + d) = a n) :
    ∃ P : Polynomial (Polynomial K), P.natDegree = 2 ∧
      Polynomial.eval₂ (polyAtInf (K := K)).toRingHom (cfLimit a) P = 0 := by
  set A : Polynomial K := cfMat a (d - 1) 1 0
  set B : Polynomial K := cfMat a (d - 1) 1 1 - cfMat a (d - 1) 0 0
  set C : Polynomial K := -cfMat a (d - 1) 0 1
  have hA : A ≠ 0 := by
    change cfDen a (d - 1) ≠ 0
    exact cfDen_ne_zero ha (d - 1)
  refine ⟨Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C,
    natDegree_quadratic_eq_two hA, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  dsimp only [C]
  rw [map_neg, ← sub_eq_add_neg]
  exact cfLimit_quadratic_eq_of_purelyPeriodic ha hd hper

private lemma eventuallyPeriodic_leadCoeff_ne_zero {b : ℕ → Polynomial K}
    (hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree) {A B C q q' : Polynomial K} (hA_ne : A ≠ 0)
    (hq_ne : q ≠ 0)
    (hη_quad : polyAtInf A * cfLimit b ^ 2 + polyAtInf B * cfLimit b + polyAtInf C = 0) :
    A * q' ^ 2 - B * q * q' + C * q ^ 2 ≠ 0 := by
  intro hA2_zero
  set η := cfLimit b
  have hpq_ne : polyAtInf q ≠ 0 := mt polyAtInf_eq_zero_iff.mp hq_ne
  have hpA_ne : polyAtInf A ≠ 0 := mt polyAtInf_eq_zero_iff.mp hA_ne
  set r : LaurentSeries K := polyAtInf q' / polyAtInf q
  have hr_quad : polyAtInf A * (-r) ^ 2 + polyAtInf B * (-r) + polyAtInf C = 0 := by
    have hmap := congrArg (polyAtInf (K := K)) hA2_zero
    rw [map_zero] at hmap
    have hcalc : polyAtInf A * (-r) ^ 2 + polyAtInf B * (-r) + polyAtInf C =
        polyAtInf (A * q' ^ 2 - B * q * q' + C * q ^ 2) / (polyAtInf q) ^ 2 := by
      dsimp only [r]
      simp only [map_add, map_sub, map_mul, map_pow]
      field_simp [hpq_ne]
      ring
    rw [hcalc, hmap, zero_div]
  have hfact : (η + r) * (polyAtInf A * (η - r) + polyAtInf B) = 0 := by
    calc
      (η + r) * (polyAtInf A * (η - r) + polyAtInf B)
          = (polyAtInf A * η ^ 2 + polyAtInf B * η + polyAtInf C) -
            (polyAtInf A * (-r) ^ 2 + polyAtInf B * (-r) + polyAtInf C) := by ring
      _ = 0 - 0 := by rw [hη_quad, hr_quad]
      _ = 0 := sub_zero 0
  rcases mul_eq_zero.mp hfact with h1 | h2
  · have hη_eq : η = ratFuncAtInf
        (-(algebraMap (Polynomial K) (RatFunc K) q' /
          algebraMap (Polynomial K) (RatFunc K) q)) := by
      rw [map_neg, ratFuncAtInf_div]
      exact eq_neg_of_add_eq_zero_left h1
    exact cfLimit_not_mem_range_ratFuncAtInf hb ⟨_, hη_eq.symm⟩
  · have hη_eq : η = ratFuncAtInf
        (algebraMap (Polynomial K) (RatFunc K) q' /
          algebraMap (Polynomial K) (RatFunc K) q -
          algebraMap (Polynomial K) (RatFunc K) B /
          algebraMap (Polynomial K) (RatFunc K) A) := by
      rw [map_sub, ratFuncAtInf_div, ratFuncAtInf_div]
      have hsub : η - r = -(polyAtInf B / polyAtInf A) := by
        apply eq_neg_of_add_eq_zero_left
        have hmul0 : polyAtInf A * (η - r + polyAtInf B / polyAtInf A) = 0 := by
          rw [mul_add, mul_div_cancel₀ _ hpA_ne, h2]
        exact (mul_eq_zero.mp hmul0).resolve_left hpA_ne
      linear_combination hsub
    exact cfLimit_not_mem_range_ratFuncAtInf hb ⟨_, hη_eq.symm⟩

/-- Every eventually periodic regular continued fraction `[a_0; a_1, ...]` with `deg a_n ≥ 1`
(`n ≥ 1`) satisfies a polynomial equation of exact degree `2` over `K[z]`. -/
theorem isQuadratic_cfLimit_of_eventuallyPeriodic {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) {l d : ℕ} (hd : 1 ≤ d)
    (hper : ∀ n, l ≤ n → a (n + d) = a n) :
    ∃ P : Polynomial (Polynomial K), P.natDegree = 2 ∧
      Polynomial.eval₂ (polyAtInf (K := K)).toRingHom (cfLimit a) P = 0 := by
  cases l with
  | zero =>
    exact isQuadratic_cfLimit_of_purelyPeriodic ha hd fun n ↦ hper n (Nat.zero_le n)
  | succ l =>
    -- Step 1: Extract the quadratic equation for the purely periodic tail `b n = a (n + l + 1)`.
    set b : ℕ → Polynomial K := fun n ↦ a (n + (l + 1))
    have hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree := fun n hn ↦ ha (n + (l + 1)) (by omega)
    have hper_b : ∀ n, b (n + d) = b n := fun n ↦ by
      dsimp only [b]
      rw [Nat.add_right_comm]
      exact hper (n + (l + 1)) (by omega)
    obtain ⟨Q, hQdeg, hQeval⟩ := isQuadratic_cfLimit_of_purelyPeriodic hb hd hper_b
    set A := Q.coeff 2
    set B := Q.coeff 1
    set C := Q.coeff 0
    have hA_ne : A ≠ 0 := by
      have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hQdeg; omega)
      rwa [Polynomial.leadingCoeff, hQdeg] at hlead
    have hQeq := quadratic_eq_of_natDegree_eq_two hQdeg
    set η := cfLimit b
    have hη_quad : polyAtInf A * η ^ 2 + polyAtInf B * η + polyAtInf C = 0 := by
      rw [hQeq] at hQeval
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] using hQeval
    -- Step 2: Express `α = cfLimit a` as a Möbius image of `η` and clear denominators.
    obtain ⟨hden, hmob⟩ := cfLimit_eq_mobius_shift ha (l + 1) (by omega)
    change polyAtInf (cfMat a l 1 0) * η + polyAtInf (cfMat a l 1 1) ≠ 0 at hden
    change cfLimit a = (polyAtInf (cfMat a l 0 0) * η + polyAtInf (cfMat a l 0 1)) /
      (polyAtInf (cfMat a l 1 0) * η + polyAtInf (cfMat a l 1 1)) at hmob
    set p := cfMat a l 0 0
    set p' := cfMat a l 0 1
    set q := cfMat a l 1 0
    set q' := cfMat a l 1 1
    set α := cfLimit a
    have hmul_mob : α * (polyAtInf q * η + polyAtInf q') = polyAtInf p * η + polyAtInf p' := by
      conv_lhs => rw [hmob]
      exact div_mul_cancel₀ _ hden
    have hDη : (polyAtInf q * α - polyAtInf p) * η = -polyAtInf q' * α + polyAtInf p' := by
      rw [← sub_eq_zero]
      calc
        (polyAtInf q * α - polyAtInf p) * η - (-polyAtInf q' * α + polyAtInf p')
            = α * (polyAtInf q * η + polyAtInf q') - (polyAtInf p * η + polyAtInf p') := by ring
        _ = 0 := sub_eq_zero.mpr hmul_mob
    -- Step 3: Build the transformed quadratic polynomial and show its leading coeff `A2 ≠ 0`.
    set A2 : Polynomial K := A * q' ^ 2 - B * q * q' + C * q ^ 2
    set A1 : Polynomial K := B * (p * q' + p' * q) - 2 * A * p' * q' - 2 * C * p * q
    set A0 : Polynomial K := A * p' ^ 2 - B * p * p' + C * p ^ 2
    have hq_ne : q ≠ 0 := by
      change cfDen a l ≠ 0
      exact cfDen_ne_zero ha l
    have hA2_ne : A2 ≠ 0 :=
      eventuallyPeriodic_leadCoeff_ne_zero hb hA_ne hq_ne hη_quad
    refine ⟨Polynomial.C A2 * Polynomial.X ^ 2 + Polynomial.C A1 * Polynomial.X +
        Polynomial.C A0,
      natDegree_quadratic_eq_two hA2_ne, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hpoly_id :
        polyAtInf A2 * α ^ 2 + polyAtInf A1 * α + polyAtInf A0 =
          polyAtInf A * (-polyAtInf q' * α + polyAtInf p') ^ 2 +
            polyAtInf B * (-polyAtInf q' * α + polyAtInf p') * (polyAtInf q * α - polyAtInf p) +
            polyAtInf C * (polyAtInf q * α - polyAtInf p) ^ 2 := by
      dsimp only [A2, A1, A0]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly_id, ← hDη]
    calc
      polyAtInf A * ((polyAtInf q * α - polyAtInf p) * η) ^ 2 +
          polyAtInf B * ((polyAtInf q * α - polyAtInf p) * η) * (polyAtInf q * α - polyAtInf p) +
          polyAtInf C * (polyAtInf q * α - polyAtInf p) ^ 2
          = (polyAtInf q * α - polyAtInf p) ^ 2 *
              (polyAtInf A * η ^ 2 + polyAtInf B * η + polyAtInf C) := by ring
      _ = 0 := by rw [hη_quad, mul_zero]

end PeriodicContinuedFractions

/-! ### Non-Vacuity Concrete Witnesses -/

section NonVacuityWitnesses

/-- Partial-quotient sequence `[0; z, z^2, z, z^2, ...]` over an arbitrary semiring `K`:
`a 0 = 0`, `a (2k + 1) = z`, and `a (2k + 2) = z^2`. -/
@[expose] noncomputable def cfSeqAltXSq (K : Type*) [Semiring K] : ℕ → Polynomial K
  | 0 => 0
  | n + 1 => if n % 2 = 0 then Polynomial.X else Polynomial.X ^ 2

/-- Definitional unfolding of `cfSeqAltXSq`. -/
lemma cfSeqAltXSq_def (K : Type*) [Semiring K] :
    cfSeqAltXSq K = fun n ↦ match n with
      | 0 => 0
      | m + 1 => if m % 2 = 0 then Polynomial.X else Polynomial.X ^ 2 := by
  funext n
  cases n <;> rfl

/-- Purely periodic witness over an arbitrary field `K`: the continued fraction
`[z; z, z, ...]` satisfies a quadratic equation of exact degree `2` over `K[z]`. -/
theorem isQuadratic_cfLimit_const_X {K : Type*} [Field K] :
    ∃ P : Polynomial (Polynomial K), P.natDegree = 2 ∧
      Polynomial.eval₂ (polyAtInf (K := K)).toRingHom
        (cfLimit (fun _ : ℕ ↦ (Polynomial.X : Polynomial K))) P = 0 :=
  isQuadratic_cfLimit_of_purelyPeriodic (d := 1) (fun _ _ ↦ by simp) le_rfl (fun _ ↦ rfl)

/-- Eventually periodic witness over `ZMod 2`: `cfLimit cfSeqZModTwoX` satisfies a quadratic
equation of exact degree `2` over `(ZMod 2)[z]`. -/
theorem isQuadratic_cfLimit_zmodTwo_X :
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.natDegree = 2 ∧
      Polynomial.eval₂ (polyAtInf (K := ZMod 2)).toRingHom (cfLimit cfSeqZModTwoX) P = 0 := by
  refine isQuadratic_cfLimit_of_eventuallyPeriodic (l := 1) (d := 1) ?_ le_rfl ?_
  · rintro (_ | n) hn
    · omega
    · rw [show cfSeqZModTwoX (n + 1) = Polynomial.X from rfl, Polynomial.natDegree_X]
  · rintro (_ | n) hn
    · omega
    · rfl

/-- Eventually periodic non-purely-periodic witness over an arbitrary field `K`:
`cfLimit (cfSeqAltXSq K)` satisfies a quadratic equation of exact degree `2` over `K[z]`. -/
theorem isQuadratic_cfLimit_altXSq {K : Type*} [Field K] :
    ∃ P : Polynomial (Polynomial K), P.natDegree = 2 ∧
      Polynomial.eval₂ (polyAtInf (K := K)).toRingHom (cfLimit (cfSeqAltXSq K)) P = 0 := by
  refine isQuadratic_cfLimit_of_eventuallyPeriodic (l := 1) (d := 2) ?_ (by omega) ?_
  · rintro (_ | n) hn
    · omega
    · dsimp only [cfSeqAltXSq]
      split_ifs <;> simp
  · rintro (_ | n) hn
    · omega
    · dsimp only [cfSeqAltXSq]
      simp [Nat.add_mod_right]

end NonVacuityWitnesses

end LaurentSeries
