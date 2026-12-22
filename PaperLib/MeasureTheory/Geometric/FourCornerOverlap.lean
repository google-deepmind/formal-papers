/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.FourCornerCantor

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Odd-Digit Projections and Exact Overlaps for the Four-Corner Cantor Set

This module proves the odd-quaternary-digit side of the Kenyon–Mattila dichotomy for rational slant
projections $\pi_{p/q}(C)$ of the planar four-corner Cantor set $C = C_{1/4} \times C_{1/4}$
(`PaperLib.Real.fourCornerCantorSet`), together with the non-coprime even-digit counterexamples
showing that coprimality is indispensable in the positive-interior theorem of
`PaperLib.MeasureTheory.Geometric.FourCornerCantor`. All results in this module are proved
unconditionally under standard Lean axioms.

For positive naturals $p, q$ whose last nonzero quaternary digits $p^*, q^*$
(`PaperLib.Nat.lastNonzeroQuatDigit`) are both odd:

1. **Exact quaternary overlaps via discrete Parseval energy**: the quaternary digit sums
   `PaperLib.Real.quatWordSum p q k u` ($u \in \{0, 1, 2, 3\}^k$) exhibit a collision
   $S_{p,q,k}(u) = S_{p,q,k}(v)$ with $u \ne v$ for some $k \ge 1$
   (`PaperLib.Real.exists_exactOverlap_quaternary_of_odd_lastNonzeroQuatDigit`).
2. **Dimension drop and zero Lebesgue measure**: block elimination in
   `PaperLib.Real.quatProjSet p q` bounds the covering number at scale $4^{-kn}$ by $(4^k - 1)^n$,
   yielding $\dim_{\mathrm{H}}(\pi_{p/q}(C)) < 1$
   (`PaperLib.Real.dimH_slantProj_fourCornerCantorSet_lt_one`) and
   $\mathcal{L}^1(\pi_{p/q}(C)) = 0$
   (`PaperLib.Real.volume_slantProj_fourCornerCantorSet_eq_zero`).
3. **Coprimality counterexamples**: for $p = q = 2$, both $p^* = 2$ and $q^* = 2$ are even, yet
   $\mathcal{L}^1(\pi_{2/2}(C)) = 0$
   (`PaperLib.Real.slantProj_one_fourCornerCantorSet_volume_eq_zero`) and
   $\mathrm{int}(\pi_{2/2}(C)) = \emptyset$
   (`PaperLib.Real.interior_slantProj_one_fourCornerCantorSet_eq_empty`).

## Main results

- `PaperLib.Real.exists_exactOverlap_quaternary_of_odd_lastNonzeroQuatDigit`: existence of
  distinct words $u \ne v$ in $\{0, 1, 2, 3\}^k$ ($k \ge 1$) with equal base-4 digit sums
  $S_{p,q,k}(u) = S_{p,q,k}(v)$ when $p^*$ and $q^*$ are odd.
- `PaperLib.Real.dimH_slantProj_fourCornerCantorSet_lt_one`: Hausdorff dimension drop
  $\dim_{\mathrm{H}}(\pi_{p/q}(C)) < 1$ via block elimination.
- `PaperLib.Real.volume_slantProj_fourCornerCantorSet_eq_zero`: zero $1$-dimensional Lebesgue
  measure $\mathcal{L}^1(\pi_{p/q}(C)) = 0$.
- `PaperLib.Real.slantProj_one_fourCornerCantorSet_volume_eq_zero`,
  `PaperLib.Real.interior_slantProj_one_fourCornerCantorSet_eq_empty`: coprimality
  counterexamples at $p = q = 2$ showing zero Lebesgue measure and empty interior despite even
  $p^*, q^*$.

## References

- R. Kenyon, *Projecting the one-dimensional Sierpinski gasket*, Israel J. Math. **97** (1997),
  221–238, `doi:10.1007/bf02774038`.
- P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Studies in Advanced
  Mathematics **150**, Cambridge Univ. Press, 2015, Theorem 10.5,
  `doi:10.1017/cbo9781316227619`.
- F. Nazarov, Y. Peres, and A. Volberg, *The power law for the Buffon needle probability of the
  four-corner Cantor set*, St. Petersburg Math. J. **22** (2011), 81–99,
  `doi:10.1090/s1061-0022-2010-01133-6`.
- M. Bateman and A. Volberg, *An estimate from below for the Buffon needle probability of the
  four-corner Cantor set*, Math. Res. Lett. **17** (2010), no. 5, 959–967,
  `doi:10.4310/mrl.2010.v17.n5.a12`.
* Natalia Jurga, Dmytro Karvatskyi, *From Dimension Drop to Aperiodic Order*, arXiv:2609.24623
  (2026) (source licensed under CC BY 4.0).

## Tags

four-corner Cantor set, Hausdorff dimension, rational projection, Parseval energy, exact overlap
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Real

private lemma summable_bit_div_pow_four {c : ℝ} (hc : 0 ≤ c) (ε : ℕ → Bool) :
    Summable fun n : ℕ ↦ if ε n then c / 4 ^ (n + 1) else 0 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (c / 4))
  have h4 : c / 4 ^ (n + 1) = (c / 4) * (1 / 4 : ℝ) ^ n := by
    rw [pow_succ', one_div, inv_pow]; ring
  split_ifs <;> [exact h4.le; positivity]

private lemma tsum_div_pow_four_shift (c : ℝ) (n : ℕ) :
    ∑' k : ℕ, c / 4 ^ (n + k + 1) = (c / 3) * (1 / 4 : ℝ) ^ n := by
  have heq : (fun k : ℕ ↦ c / 4 ^ (n + k + 1)) =
      fun k : ℕ ↦ (c / 4 ^ (n + 1)) * (1 / 4 : ℝ) ^ k := by
    ext k; rw [show n + k + 1 = (n + 1) + k by omega, pow_add, one_div, inv_pow]; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    pow_succ', one_div, inv_pow]; ring

/-! ### Section 2A: Exact overlap for odd quaternary digits -/

private def quatFst (d : Fin 4) : Bool := d = 1 ∨ d = 3

private def quatSnd (d : Fin 4) : Bool := d = 2 ∨ d = 3

private def quatEncode (a b : Bool) : Fin 4 :=
  if b then (if a then 3 else 2) else (if a then 1 else 0)

private lemma quatEncode_quatFst_quatSnd (d : Fin 4) :
    quatEncode (quatFst d) (quatSnd d) = d := by fin_cases d <;> decide

private lemma quatFst_quatEncode (a b : Bool) : quatFst (quatEncode a b) = a := by
  cases a <;> cases b <;> decide

private lemma quatSnd_quatEncode (a b : Bool) : quatSnd (quatEncode a b) = b := by
  cases a <;> cases b <;> decide

private lemma quatDigit_eq_ite (a b : ℕ) (d : Fin 4) :
    (![0, a, b, a + b] d : ℕ) = (if quatFst d then a else 0) + (if quatSnd d then b else 0) := by
  fin_cases d <;> simp [quatFst, quatSnd]

private def quatWordBitSum (k : ℕ) (g : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, (if g j then 1 else 0) * 4 ^ (j : ℕ)

private lemma quatWordSum_eq_bitSum (a b k : ℕ) (w : Fin k → Fin 4) :
    quatWordSum a b k w =
      a * quatWordBitSum k (fun j ↦ quatFst (w j)) +
        b * quatWordBitSum k (fun j ↦ quatSnd (w j)) := by
  rw [quatWordSum_def]; dsimp [quatWordBitSum]
  simp_rw [quatDigit_eq_ite, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : quatFst (w j) = true <;> simp [h]
  · exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : quatSnd (w j) = true <;> simp [h]

private lemma quatWordSum_add {p q m k : ℕ} (u : Fin (m + k) → Fin 4) :
    quatWordSum p q (m + k) u = quatWordSum p q m (fun j ↦ u (Fin.castAdd k j)) +
      4 ^ m * quatWordSum p q k (fun j ↦ u (Fin.natAdd m j)) := by
  simp_rw [quatWordSum_def]; rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_natAdd, pow_add]; ring

private def shiftBit (k₀ k s : ℕ) (g : Fin k₀ → Bool) (i : Fin k) : Bool :=
  if h : s ≤ i.val ∧ i.val < k₀ + s then g ⟨i.val - s, by omega⟩ else false

private lemma quatWordBitSum_shiftBit {k₀ k s : ℕ} (hs : k₀ + s ≤ k) (g : Fin k₀ → Bool) :
    quatWordBitSum k (shiftBit k₀ k s g) = 4 ^ s * quatWordBitSum k₀ g := by
  let p (i : Fin k) : Prop := s ≤ i.val ∧ i.val < k₀ + s
  dsimp [quatWordBitSum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) p]
  have h0 : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i),
      (if shiftBit k₀ k s g i then 1 else 0) * 4 ^ i.val) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnp : ¬ (s ≤ i.val ∧ i.val < k₀ + s) := (Finset.mem_filter.mp hi).2
      simp [shiftBit, hnp]
  rw [h0, add_zero, Finset.mul_sum]
  refine Finset.sum_bij
    (fun i hi ↦ ⟨i.val - s, by have hpi := (Finset.mem_filter.mp hi).2; dsimp [p] at hpi; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ h1 i₂ h2 h ↦ Fin.ext (by
      have hp1 := (Finset.mem_filter.mp h1).2; have hp2 := (Finset.mem_filter.mp h2).2
      have hv := congrArg Fin.val h; simp only at hv; dsimp [p] at hp1 hp2; omega))
    (fun j _ ↦ ⟨⟨s + j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega⟩, Fin.ext (by simp)⟩)
    (fun i hi ↦ by
      have hpi : s ≤ i.val ∧ i.val < k₀ + s := (Finset.mem_filter.mp hi).2
      have htrue : shiftBit k₀ k s g i = g ⟨i.val - s, by omega⟩ := by
        simp [shiftBit, hpi]
      have hexp : (4 : ℕ) ^ i.val = 4 ^ s * 4 ^ (i.val - s) := by
        rw [← pow_add, show s + (i.val - s) = i.val by omega]
      rw [htrue, hexp]; simp [mul_left_comm])

private lemma exists_exactOverlap_shift {p q p₀ q₀ ℓ m : ℕ}
    (hp : p = 4 ^ ℓ * p₀) (hq : q = 4 ^ m * q₀)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {u₀ v₀ : Fin k₀ → Fin 4} (hne : u₀ ≠ v₀)
    (heq : quatWordSum p₀ q₀ k₀ u₀ = quatWordSum p₀ q₀ k₀ v₀) :
    ∃ (k : ℕ) (u v : Fin k → Fin 4),
      1 ≤ k ∧ u ≠ v ∧ quatWordSum p q k u = quatWordSum p q k v := by
  let k := k₀ + ℓ + m
  let shift (w : Fin k₀ → Fin 4) (i : Fin k) : Fin 4 :=
    quatEncode (shiftBit k₀ k m (fun j ↦ quatFst (w j)) i)
      (shiftBit k₀ k ℓ (fun j ↦ quatSnd (w j)) i)
  have hsum_eq (w : Fin k₀ → Fin 4) :
      quatWordSum p q k (shift w) = 4 ^ (ℓ + m) * quatWordSum p₀ q₀ k₀ w := by
    rw [quatWordSum_eq_bitSum p q k (shift w), quatWordSum_eq_bitSum p₀ q₀ k₀ w]
    simp_rw [shift, quatFst_quatEncode, quatSnd_quatEncode]
    rw [quatWordBitSum_shiftBit (by omega), quatWordBitSum_shiftBit (by omega), hp, hq, pow_add]
    ring
  have hne_shift : shift u₀ ≠ shift v₀ := by
    intro heq_s; apply hne; ext j
    have hfst := congrArg quatFst (congrFun heq_s ⟨j.val + m, by omega⟩)
    have hsnd := congrArg quatSnd (congrFun heq_s ⟨j.val + ℓ, by omega⟩)
    simp only [shift, quatFst_quatEncode, quatSnd_quatEncode, shiftBit] at hfst hsnd
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hfst hsnd
    rw [show (⟨j.val + m - m, by omega⟩ : Fin k₀) = j from Fin.ext (by simp)] at hfst
    rw [show (⟨j.val + ℓ - ℓ, by omega⟩ : Fin k₀) = j from Fin.ext (by simp)] at hsnd
    rw [← quatEncode_quatFst_quatSnd (u₀ j), ← quatEncode_quatFst_quatSnd (v₀ j), hfst, hsnd]
  exact ⟨k, shift u₀, shift v₀, by omega, hne_shift,
    (hsum_eq u₀).trans ((congrArg (4 ^ (ℓ + m) * ·) heq).trans (hsum_eq v₀).symm)⟩

private noncomputable def parsevalCount (p q k : ℕ) (r : Fin (4 ^ k)) : ℕ :=
  (Finset.univ.filter fun u : Fin k → Fin 4 ↦ quatWordSum p q k u % 4 ^ k = r.val).card

private noncomputable def parsevalSupport (p q k : ℕ) : Finset (Fin (4 ^ k)) :=
  Finset.univ.filter fun r ↦ 0 < parsevalCount p q k r

private noncomputable def parsevalEnergy (p q k : ℕ) : ℕ :=
  ∑ r : Fin (4 ^ k), (parsevalCount p q k r) ^ 2

private lemma sum_mod_fiber {M : Type*} [AddCommMonoid M] (p q k : ℕ) (g : (Fin k → Fin 4) → M) :
    (∑ u : Fin k → Fin 4, g u) =
      ∑ r : Fin (4 ^ k), ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin 4 ↦
        quatWordSum p q k u % 4 ^ k = r.val), g u := by
  have huniv : (Finset.univ : Finset (Fin k → Fin 4)) =
      Finset.univ.biUnion fun r : Fin (4 ^ k) ↦
        Finset.univ.filter fun u : Fin k → Fin 4 ↦ quatWordSum p q k u % 4 ^ k = r.val := by
    ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨⟨quatWordSum p q k u % 4 ^ k, Nat.mod_lt _ (by positivity)⟩, rfl⟩
  conv_lhs => rw [huniv]
  exact Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun u h1 h2 ↦
    hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

private lemma sum_parsevalCount (p q k : ℕ) :
    ∑ r : Fin (4 ^ k), parsevalCount p q k r = 4 ^ k := by
  have h := sum_mod_fiber (M := ℕ) p q k (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, smul_eq_mul, mul_one] at h
  simpa [parsevalCount] using h.symm

private lemma sum_ite_mod_eq_parsevalEnergy (p q k : ℕ) :
    (∑ u : Fin k → Fin 4, ∑ v : Fin k → Fin 4,
      if quatWordSum p q k u % 4 ^ k = quatWordSum p q k v % 4 ^ k
      then (4 : ℂ) ^ k else 0) = (4 : ℂ) ^ k * (parsevalEnergy p q k : ℂ) := by
  let modF (u : Fin k → Fin 4) : Fin (4 ^ k) :=
    ⟨quatWordSum p q k u % 4 ^ k, Nat.mod_lt _ (by positivity)⟩
  have hrow (u : Fin k → Fin 4) :
      (∑ v : Fin k → Fin 4, if quatWordSum p q k u % 4 ^ k = quatWordSum p q k v % 4 ^ k
        then (4 : ℂ) ^ k else 0) = (4 : ℂ) ^ k * (parsevalCount p q k (modF u) : ℂ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; dsimp [parsevalCount, modF]; congr 1; ext v; simp [eq_comm]
  simp_rw [hrow, ← Finset.mul_sum]
  rw [sum_mod_fiber (M := ℂ) p q k (fun u ↦ (parsevalCount p q k (modF u) : ℂ))]
  congr 1; dsimp [parsevalEnergy]; push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcon : (∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin 4 ↦
        quatWordSum p q k u % 4 ^ k = r.val), (parsevalCount p q k (modF u) : ℂ)) =
      ∑ _u ∈ Finset.univ.filter (fun u : Fin k → Fin 4 ↦ quatWordSum p q k u % 4 ^ k = r.val),
        (parsevalCount p q k r : ℂ) :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [show modF u = r from Fin.ext (Finset.mem_filter.mp hu).2]
  rw [hcon, Finset.sum_const, nsmul_eq_mul, sq]; rfl

private lemma sum_roots_of_unity (N : ℕ) (hN : 0 < N) (a b : ℕ) :
    (∑ t ∈ Finset.range N,
      Complex.exp (2 * π * Complex.I * (t : ℂ) * ((a : ℂ) - (b : ℂ)) / (N : ℂ))) =
      if a % N = b % N then (N : ℂ) else 0 := by
  set z : ℂ := Complex.exp (2 * π * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ))
  have hterm (t : ℕ) :
      Complex.exp (2 * π * Complex.I * (t : ℂ) * ((a : ℂ) - (b : ℂ)) / (N : ℂ)) = z ^ t := by
    dsimp [z]; rw [← Complex.exp_natCast_mul]; congr 1; ring
  simp_rw [hterm]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hmod : a % N = b % N
  · rw [ite_eq_left hmod]
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm : (b : ℤ) ≡ a [ZMOD N])
    have hz1 : z = 1 := by
      dsimp [z]; rw [show ((a : ℂ) - (b : ℂ)) = (N : ℂ) * (m : ℂ) by exact_mod_cast hm,
        show 2 * π * Complex.I * ((N : ℂ) * (m : ℂ)) / (N : ℂ) =
          (m : ℂ) * (2 * π * Complex.I) by field_simp [hN0], Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1]
  · rw [ite_eq_right hmod]
    have hzp : z ^ N = 1 := by
      dsimp [z]; rw [← Complex.exp_natCast_mul,
        show (N : ℂ) * (2 * π * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ)) =
          ((a : ℤ) - (b : ℤ) : ℤ) * (2 * π * Complex.I) by push_cast; field_simp [hN0],
        Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z ≠ 1 := by
      intro hz1; rw [Complex.exp_eq_one_iff] at hz1; obtain ⟨m, hm⟩ := hz1
      have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heqC : ((a : ℂ) - (b : ℂ)) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀ h2pi
        (by calc (2 * π * Complex.I : ℂ) * (((a : ℂ) - (b : ℂ)) / (N : ℂ))
              = 2 * π * Complex.I * ((a : ℂ) - (b : ℂ)) / (N : ℂ) := by ring
            _ = (m : ℂ) * (2 * π * Complex.I) := hm
            _ = (2 * π * Complex.I) * (m : ℂ) := by ring)
      have hdiv : (a : ℤ) - (b : ℤ) = (N : ℤ) * m := by
        exact_mod_cast ((div_eq_iff hN0).mp heqC).trans (mul_comm _ _)
      exact hmod (by exact_mod_cast (Int.modEq_iff_dvd.mpr ⟨m, hdiv⟩ : (b : ℤ) ≡ a [ZMOD N]).symm)
    rw [geom_sum_eq hz_ne, hzp, sub_self, zero_div]

private lemma complex_one_add_exp_mul_neg (x : ℝ) :
    (1 + Complex.exp (2 * (x : ℂ) * Complex.I)) * (1 + Complex.exp (-2 * (x : ℂ) * Complex.I)) =
      ((4 * (Real.cos x) ^ 2 : ℝ) : ℂ) := by
  have hcos : Complex.exp (2 * (x : ℂ) * Complex.I) + Complex.exp (-2 * (x : ℂ) * Complex.I) =
      ((2 * Real.cos (2 * x) : ℝ) : ℂ) := by
    rw [show 2 * (x : ℂ) * Complex.I = (2 * (x : ℂ)) * Complex.I by ring,
      show -2 * (x : ℂ) * Complex.I = (-(2 * (x : ℂ))) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hmul :
      Complex.exp (2 * (x : ℂ) * Complex.I) * Complex.exp (-2 * (x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  calc _ = 1 + (Complex.exp (2 * (x : ℂ) * Complex.I) + Complex.exp (-2 * (x : ℂ) * Complex.I)) +
          Complex.exp (2 * (x : ℂ) * Complex.I) *
            Complex.exp (-2 * (x : ℂ) * Complex.I) := by ring
    _ = ((2 + 2 * Real.cos (2 * x) : ℝ) : ℂ) := by rw [hcos, hmul]; push_cast; ring
    _ = ((4 * (Real.cos x) ^ 2 : ℝ) : ℂ) := by rw [Real.cos_two_mul]; congr 1; ring

private noncomputable def cosPairSq (p q t j : ℕ) : ℝ :=
  (Real.cos (π * t * p / 4 ^ (j + 1))) ^ 2 * (Real.cos (π * t * q / 4 ^ (j + 1))) ^ 2

private lemma prod_sum_quat_exp (c : ℂ) (p q k : ℕ) :
    (∑ u : Fin k → Fin 4, Complex.exp (c * (quatWordSum p q k u : ℂ))) =
      ∏ j : Fin k, ∑ d : Fin 4,
        Complex.exp (c * ((![0, p, q, p + q] d : ℕ) : ℂ) * (4 : ℂ) ^ j.val) := by
  have hfac (u : Fin k → Fin 4) :
      Complex.exp (c * (quatWordSum p q k u : ℂ)) =
        ∏ j : Fin k,
          Complex.exp (c * ((![0, p, q, p + q] (u j) : ℕ) : ℂ) * (4 : ℂ) ^ j.val) := by
    rw [quatWordSum_def]; push_cast; simp_rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  simp_rw [hfac]
  exact (Fintype.prod_sum fun (j : Fin k) (d : Fin 4) ↦
    Complex.exp (c * ((![0, p, q, p + q] d : ℕ) : ℂ) * (4 : ℂ) ^ j.val)).symm

private lemma sum_fin4_quat_exp_mul (a b : ℝ) :
    (1 + Complex.exp (2 * (a : ℂ) * Complex.I) + Complex.exp (2 * (b : ℂ) * Complex.I) +
        Complex.exp (2 * (a : ℂ) * Complex.I + 2 * (b : ℂ) * Complex.I)) *
      (1 + Complex.exp (-2 * (a : ℂ) * Complex.I) + Complex.exp (-2 * (b : ℂ) * Complex.I) +
        Complex.exp (-2 * (a : ℂ) * Complex.I + -2 * (b : ℂ) * Complex.I)) =
      16 * (((Real.cos a) ^ 2 * (Real.cos b) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.exp_add, Complex.exp_add]
  calc _ = ((1 + Complex.exp (2 * (a : ℂ) * Complex.I)) *
          (1 + Complex.exp (-2 * (a : ℂ) * Complex.I))) *
        ((1 + Complex.exp (2 * (b : ℂ) * Complex.I)) *
          (1 + Complex.exp (-2 * (b : ℂ) * Complex.I))) := by ring
    _ = 16 * (((Real.cos a) ^ 2 * (Real.cos b) ^ 2 : ℝ) : ℂ) := by
        rw [complex_one_add_exp_mul_neg a, complex_one_add_exp_mul_neg b]; push_cast; ring

private lemma sum_quat_exp_mul_conj_eq_parsevalEnergy (p q k : ℕ) :
    (∑ t : Fin (4 ^ k),
      (∑ u : Fin k → Fin 4,
        Complex.exp ((2 * π * Complex.I * (t.val : ℂ) / (4 : ℂ) ^ k) * quatWordSum p q k u)) *
      (∑ v : Fin k → Fin 4,
        Complex.exp (-(2 * π * Complex.I * (t.val : ℂ) / (4 : ℂ) ^ k) * quatWordSum p q k v))) =
      (4 : ℂ) ^ k * (parsevalEnergy p q k : ℂ) := by
  let c (t : Fin (4 ^ k)) : ℂ := 2 * π * Complex.I * (t.val : ℂ) / (4 : ℂ) ^ k
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (4 ^ k))))]
  have hprod_uv (u v : Fin k → Fin 4) :
      (∑ t : Fin (4 ^ k), Complex.exp (c t * quatWordSum p q k u) *
        Complex.exp (-c t * quatWordSum p q k v)) =
      if quatWordSum p q k u % 4 ^ k = quatWordSum p q k v % 4 ^ k
      then (4 : ℂ) ^ k else 0 := by
    have hterm (t : Fin (4 ^ k)) :
        Complex.exp (c t * quatWordSum p q k u) * Complex.exp (-c t * quatWordSum p q k v) =
        Complex.exp (2 * π * Complex.I * (t.val : ℂ) *
          ((quatWordSum p q k u : ℂ) - (quatWordSum p q k v : ℂ)) / ((4 ^ k : ℕ) : ℂ)) := by
      dsimp [c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun t ↦ Complex.exp (2 * π * Complex.I *
      (t : ℂ) * ((quatWordSum p q k u : ℂ) - (quatWordSum p q k v : ℂ)) /
        ((4 ^ k : ℕ) : ℂ))) (4 ^ k)]
    simpa using sum_roots_of_unity (4 ^ k) (by positivity)
      (quatWordSum p q k u) (quatWordSum p q k v)
  change (∑ u : Fin k → Fin 4, ∑ v : Fin k → Fin 4,
      ∑ t : Fin (4 ^ k), Complex.exp (c t * quatWordSum p q k u) *
        Complex.exp (-c t * quatWordSum p q k v)) = _
  simp_rw [hprod_uv]
  exact sum_ite_mod_eq_parsevalEnergy p q k

private lemma prod_quat_exp_mul_conj_eq_cosPairSq (p q k : ℕ) (t : Fin (4 ^ k)) :
    let c : ℂ := 2 * π * Complex.I * (t.val : ℂ) / (4 : ℂ) ^ k
    (∑ u : Fin k → Fin 4, Complex.exp (c * quatWordSum p q k u)) *
      (∑ v : Fin k → Fin 4, Complex.exp (-c * quatWordSum p q k v)) =
      (16 : ℂ) ^ k * ∏ j : Fin k, (cosPairSq p q t.val j.val : ℂ) := by
  intro c
  rw [prod_sum_quat_exp c p q k, prod_sum_quat_exp (-c) p q k, ← Finset.prod_mul_distrib]
  have hfactor_j (j : Fin k) :
      (∑ d : Fin 4, Complex.exp (c * ((![0, p, q, p + q] d : ℕ) : ℂ) * (4 : ℂ) ^ j.val)) *
      (∑ d : Fin 4, Complex.exp (-c * ((![0, p, q, p + q] d : ℕ) : ℂ) * (4 : ℂ) ^ j.val)) =
      16 * (cosPairSq p q t.val (k - 1 - j.val) : ℂ) := by
    set m : ℕ := k - 1 - j.val
    set ap : ℝ := π * t.val * p / 4 ^ (m + 1)
    set aq : ℝ := π * t.val * q / 4 ^ (m + 1)
    have hpow_eq : (4 : ℂ) ^ (m + 1) * (4 : ℂ) ^ j.val = (4 : ℂ) ^ k := by
      rw [← pow_add, show m + 1 + j.val = k by omega]
    have h4ne : (4 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4jne : (4 : ℂ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
    have hap : c * (p : ℂ) * (4 : ℂ) ^ j.val = 2 * (ap : ℂ) * Complex.I := by
      dsimp [c, ap]; push_cast; rw [← hpow_eq]; field_simp [h4ne, h4jne]
    have haq : c * (q : ℂ) * (4 : ℂ) ^ j.val = 2 * (aq : ℂ) * Complex.I := by
      dsimp [c, aq]; push_cast; rw [← hpow_eq]; field_simp [h4ne, h4jne]
    have hneg (x : ℂ) : (-c) * x * (4 : ℂ) ^ j.val = -(c * x * (4 : ℂ) ^ j.val) := by ring
    have hadd1 : c * ((p + q : ℕ) : ℂ) * (4 : ℂ) ^ j.val =
        2 * (ap : ℂ) * Complex.I + 2 * (aq : ℂ) * Complex.I := by
      push_cast; rw [mul_add, add_mul, hap, haq]
    have hneg1 : (-c) * (p : ℂ) * (4 : ℂ) ^ j.val = -2 * (ap : ℂ) * Complex.I := by
      rw [hneg, hap]; ring
    have hneg2 : (-c) * (q : ℂ) * (4 : ℂ) ^ j.val = -2 * (aq : ℂ) * Complex.I := by
      rw [hneg, haq]; ring
    have hneg3 : (-c) * ((p + q : ℕ) : ℂ) * (4 : ℂ) ^ j.val =
        -2 * (ap : ℂ) * Complex.I + -2 * (aq : ℂ) * Complex.I := by
      rw [hneg, hadd1]; ring
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have hd0 : (![0, p, q, p + q] (0 : Fin 4) : ℕ) = 0 := rfl
    have hd1 : (![0, p, q, p + q] (1 : Fin 4) : ℕ) = p := rfl
    have hd2 : (![0, p, q, p + q] (2 : Fin 4) : ℕ) = q := rfl
    have hd3 : (![0, p, q, p + q] (3 : Fin 4) : ℕ) = p + q := rfl
    simp only [hd0, hd1, hd2, hd3, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      hap, haq, hadd1, hneg1, hneg2, hneg3]
    exact sum_fin4_quat_exp_mul ap aq
  simp_rw [hfactor_j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
  rw [show k - 1 - j.val = (Fin.revPerm j).val by simp only [Fin.revPerm_apply, Fin.val_rev]; omega]

private lemma parsevalEnergy_div_eq_sum_cos_sq (p q k : ℕ) :
    (parsevalEnergy p q k : ℝ) / (4 ^ k : ℝ) =
      ∑ t : Fin (4 ^ k), ∏ j : Fin k, cosPairSq p q t.val j.val := by
  have heqC : (4 : ℂ) ^ k * (parsevalEnergy p q k : ℂ) =
      (16 : ℂ) ^ k * ∑ t : Fin (4 ^ k), ∏ j : Fin k, (cosPairSq p q t.val j.val : ℂ) := by
    rw [← sum_quat_exp_mul_conj_eq_parsevalEnergy p q k]
    simp_rw [prod_quat_exp_mul_conj_eq_cosPairSq p q k, ← Finset.mul_sum]
  have heqR := congrArg Complex.re heqC
  have hpow16 : (16 : ℂ) ^ k = ((4 ^ k * 4 ^ k : ℝ) : ℂ) := by
    push_cast; rw [← mul_pow]; norm_num
  rw [show (4 : ℂ) ^ k = ((4 ^ k : ℝ) : ℂ) by push_cast; rfl, hpow16,
    show (∑ t : Fin (4 ^ k), ∏ j : Fin k, (cosPairSq p q t.val j.val : ℂ)) =
      ((∑ t : Fin (4 ^ k), ∏ j : Fin k, cosPairSq p q t.val j.val : ℝ) : ℂ) by push_cast; rfl,
    show (parsevalEnergy p q k : ℂ) = ((parsevalEnergy p q k : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
    mul_assoc] at heqR
  have hne : (4 ^ k : ℝ) ≠ 0 := by positivity
  exact (div_eq_iff hne).mpr ((mul_left_cancel₀ hne heqR).trans (mul_comm _ _))

private lemma cos_pi_odd_div_pow_four_ne_zero {a : ℕ} (ha : Odd a) (j : ℕ) :
    Real.cos (π * a / 4 ^ (j + 1)) ≠ 0 := by
  intro hcos; rw [Real.cos_eq_zero_iff] at hcos; obtain ⟨k, hk⟩ := hcos
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hZ : (2 * k + 1 : ℤ) * 4 ^ (j + 1) = 2 * (a : ℤ) := by
    exact_mod_cast (by
      push_cast; have hmul := congrArg (fun x ↦ x * (2 * 4 ^ (j + 1)) / π) hk
      field_simp [hpi] at hmul; linarith :
      ((2 * k + 1 : ℤ) : ℝ) * ((4 ^ (j + 1) : ℕ) : ℝ) = 2 * ((a : ℕ) : ℝ))
  have h4 : (4 : ℤ) ∣ 2 * (a : ℤ) := by
    rw [← hZ, pow_succ']; exact dvd_mul_of_dvd_right ⟨4 ^ j, by ring⟩ _
  obtain ⟨m, hm⟩ := h4; have ha_odd : a % 2 = 1 := Nat.odd_iff.mp ha; omega

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx_le := ha x (Finset.mem_insert_self x s)
    have hs_le : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ (hs_le i hi).1
    exact (by nlinarith [hx_le.1] :
      1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i)).trans
        (mul_le_mul_of_nonneg_left (ih hs_le) (sub_nonneg.mpr hx_le.2))

private lemma prod_Ico_cosPairSq_tail_ge_half {p q M₀ K : ℕ}
    (hM₀ : 2 * (p ^ 2 + q ^ 2) ≤ 16 ^ M₀) :
    (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico M₀ K, cosPairSq p q 1 j := by
  let a (j : ℕ) : ℝ := π ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / 16 ^ (j + 1)
  have hpi2 : π ^ 2 < 10 := by
    have hpi := Real.pi_lt_d2; have hpi0 := Real.pi_pos; nlinarith
  have hM₀R : (2 : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ (16 : ℝ) ^ M₀ := by exact_mod_cast hM₀
  -- Step 1: Bound `a j ∈ [0, 1]` and `1 - a j ≤ cosPairSq p q 1 j` for `j ≥ M₀`.
  have ha_bounds (j : ℕ) (hj : j ∈ Finset.Ico M₀ K) : 0 ≤ a j ∧ a j ≤ 1 := by
    rw [Finset.mem_Ico] at hj
    have h16j : (16 : ℝ) ^ M₀ * 16 ≤ 16 ^ (j + 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨by dsimp [a]; positivity, by dsimp [a]; rw [div_le_one (by positivity)]; nlinarith⟩
  have hfactor_le (j : ℕ) (hj : j ∈ Finset.Ico M₀ K) : 1 - a j ≤ cosPairSq p q 1 j := by
    set xp : ℝ := π * p / 4 ^ (j + 1); set xq : ℝ := π * q / 4 ^ (j + 1)
    have h16_4 : (16 : ℝ) ^ (j + 1) = (4 ^ (j + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have ha_eq : a j = xp ^ 2 + xq ^ 2 := by dsimp [a, xp, xq]; rw [h16_4]; ring
    have hxp : 1 - xp ^ 2 ≤ (Real.cos xp) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq xp, Real.sin_sq_le_sq (x := xp)]
    have hxq : 1 - xq ^ 2 ≤ (Real.cos xq) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq xq, Real.sin_sq_le_sq (x := xq)]
    dsimp [cosPairSq]; simp only [Nat.cast_one, mul_one]
    calc 1 - a j = 1 - (xp ^ 2 + xq ^ 2) := by rw [ha_eq]
      _ ≤ (1 - xp ^ 2) * (1 - xq ^ 2) := by nlinarith [sq_nonneg xp, sq_nonneg xq]
      _ ≤ (Real.cos xp) ^ 2 * (Real.cos xq) ^ 2 :=
          mul_le_mul hxp hxq (by nlinarith [(ha_bounds j hj).2, ha_eq, sq_nonneg xp])
            (sq_nonneg _)
  -- Step 2: Apply the Weierstrass product bound and bound the geometric tail sum by `1 / 2`.
  have hprod_ge := (one_sub_sum_le_prod_one_sub _ a ha_bounds).trans
    (Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (ha_bounds j hj).2) hfactor_le)
  have hsum_le : ∑ j ∈ Finset.Ico M₀ K, a j ≤ 1 / 2 := by
    have hsum_eq : ∑ j ∈ Finset.Ico M₀ K, a j =
        π ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / 16 ^ (M₀ + 1) *
          ∑ r ∈ Finset.range (K - M₀), (1 / 16 : ℝ) ^ r := by
      rw [Finset.mul_sum]; symm
      refine Finset.sum_bij (s := Finset.range (K - M₀)) (t := Finset.Ico M₀ K)
        (fun r _ ↦ M₀ + r)
        (fun r hr ↦ by
          rw [Finset.mem_range] at hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact ⟨j - M₀, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun r _ ↦ by
          dsimp [a]
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add,
            show M₀ + 1 + r = M₀ + r + 1 by omega])
    have hgeom_le : ∑ r ∈ Finset.range (K - M₀), (1 / 16 : ℝ) ^ r ≤ 16 / 15 := by
      have h1 := (summable_geometric_of_lt_one (r := (1 / 16 : ℝ))
        (by norm_num) (by norm_num)).sum_le_tsum (Finset.range (K - M₀))
        (fun _ _ ↦ by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1; linarith
    have h16 : (16 : ℝ) ^ (M₀ + 1) = 16 ^ M₀ * 16 := pow_succ _ M₀
    have h16ne : (16 : ℝ) ^ M₀ ≠ 0 := by positivity
    rw [hsum_eq]
    calc _ ≤ π ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / (16 : ℝ) ^ (M₀ + 1) * (16 / 15) :=
          mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ ≤ 15 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / (16 : ℝ) ^ (M₀ + 1) * (16 / 15) := by
          gcongr; linarith
      _ = ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / (16 : ℝ) ^ M₀ := by rw [h16]; field_simp [h16ne]
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma exists_pos_const_le_prod_cos_sq {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ∃ c > 0, ∀ K : ℕ, c ≤ ∏ j ∈ Finset.range K, cosPairSq p q 1 j := by
  have hf_pos (j : ℕ) : 0 < cosPairSq p q 1 j := by
    dsimp [cosPairSq]; simp only [Nat.cast_one, mul_one]
    exact mul_pos (sq_pos_of_ne_zero (cos_pi_odd_div_pow_four_ne_zero hp j))
      (sq_pos_of_ne_zero (cos_pi_odd_div_pow_four_ne_zero hq j))
  have hf_le_one (j : ℕ) : cosPairSq p q 1 j ≤ 1 := by
    dsimp [cosPairSq]
    exact (mul_le_mul_of_nonneg_right (Real.cos_sq_le_one _) (sq_nonneg _)).trans
      (by simpa using Real.cos_sq_le_one _)
  let M₀ : ℕ := p ^ 2 + q ^ 2 + 1
  have h16_pow (n : ℕ) : 2 * (n + 1) ≤ 16 ^ (n + 1) := by
    induction n with | zero => norm_num | succ n ih => rw [pow_succ']; omega
  have hM₀ : 2 * (p ^ 2 + q ^ 2) ≤ 16 ^ M₀ :=
    (by omega : 2 * (p ^ 2 + q ^ 2) ≤ 2 * M₀).trans (h16_pow (p ^ 2 + q ^ 2))
  let P₀ : ℝ := ∏ j ∈ Finset.range M₀, cosPairSq p q 1 j
  have hP₀_pos : 0 < P₀ := Finset.prod_pos fun j _ ↦ hf_pos j
  refine ⟨P₀ / 2, half_pos hP₀_pos, fun K ↦ ?_⟩
  rcases le_or_gt K M₀ with hKM | hMK
  · have hle_P₀ : P₀ ≤ ∏ j ∈ Finset.range K, cosPairSq p q 1 j := by
      dsimp [P₀]; rw [← Finset.prod_sdiff (Finset.range_mono hKM)]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ ↦ (hf_pos j).le)
        ((Finset.prod_le_prod₀ (fun j _ ↦ (hf_pos j).le) (fun j _ ↦ hf_le_one j)).trans_eq
          Finset.prod_const_one)
    linarith
  · rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le M₀) hMK.le,
      Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 M₀ K), ← Finset.range_eq_Ico]
    change P₀ / 2 ≤ P₀ * ∏ j ∈ Finset.Ico M₀ K, cosPairSq p q 1 j
    nlinarith [hP₀_pos, prod_Ico_cosPairSq_tail_ge_half (K := K) hM₀]

private lemma mul_le_parsevalEnergy_div_of_le_prod {p q k : ℕ} {c : ℝ}
    (hc_le : ∀ K : ℕ, c ≤ ∏ j ∈ Finset.range K, cosPairSq p q 1 j) :
    (k : ℝ) * c ≤ (parsevalEnergy p q k : ℝ) / (4 ^ k : ℝ) := by
  rw [parsevalEnergy_div_eq_sum_cos_sq]
  let g : Fin k → Fin (4 ^ k) := fun s ↦ ⟨4 ^ s.val, Nat.pow_lt_pow_right (by norm_num) s.isLt⟩
  have hg_inj : Injective g := fun s₁ s₂ h ↦
    Fin.ext (Nat.pow_right_injective (by norm_num) (Fin.ext_iff.mp h))
  have hterm_s (s : Fin k) : c ≤ ∏ j : Fin k, cosPairSq p q (g s).val j.val := by
    have hlt (j : Fin k) (hjs : j.val < s.val) : cosPairSq p q (g s).val j.val = 1 := by
      have hcos1 (a : ℕ) : (Real.cos (π * ((4 ^ s.val : ℕ) : ℝ) * a / 4 ^ (j.val + 1))) ^ 2 =
          1 := by
        have h4s : (4 ^ s.val : ℝ) / 4 ^ (j.val + 1) = (4 ^ (s.val - (j.val + 1)) : ℕ) := by
          conv_lhs => rw [show s.val = (j.val + 1) + (s.val - (j.val + 1)) by omega, pow_add]
          push_cast; field_simp
        have harg : π * ((4 ^ s.val : ℕ) : ℝ) * (a : ℝ) / 4 ^ (j.val + 1) =
            ((4 ^ (s.val - (j.val + 1)) * a : ℕ) : ℝ) * π := by
          push_cast; rw [mul_assoc, mul_comm (4 ^ s.val : ℝ) a, ← mul_assoc, mul_div_assoc, h4s]
          push_cast; ring
        rw [harg, Real.cos_nat_mul_pi, sq, ← pow_add, ← two_mul, pow_mul]; norm_num
      dsimp [cosPairSq, g]; rw [hcos1 p, hcos1 q, mul_one]
    have hge (j : Fin k) (hsj : s.val ≤ j.val) :
        cosPairSq p q (g s).val j.val = cosPairSq p q 1 (j.val - s.val) := by
      have harg (a : ℕ) :
          π * (g s).val * a / 4 ^ (j.val + 1) =
              π * ((1 : ℕ) : ℝ) * a / 4 ^ (j.val - s.val + 1) := by
        dsimp [g]; conv_lhs => rw [show j.val + 1 = s.val + (j.val - s.val + 1) by omega, pow_add]
        rw [Nat.cast_one, mul_one]; push_cast; field_simp
      dsimp [cosPairSq]; rw [harg p, harg q]
    have hsplit : (∏ j : Fin k, cosPairSq p q (g s).val j.val) =
        ∏ j' ∈ Finset.range (k - s.val), cosPairSq p q 1 j' := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ s.val ≤ j.val),
        Finset.prod_eq_one fun j hj ↦ hlt j (Nat.lt_of_not_le (Finset.mem_filter.mp hj).2),
        mul_one]
      refine Finset.prod_bij (fun j _ ↦ j.val - s.val)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_filter] at hj; omega))
        (fun j₁ h1 j₂ h2 h ↦ Fin.ext (by rw [Finset.mem_filter] at h1 h2; omega))
        (fun j' hj' ↦ ⟨⟨s.val + j', by rw [Finset.mem_range] at hj'; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
        (fun j hj ↦ hge j (Finset.mem_filter.mp hj).2)
    rw [hsplit]; exact hc_le (k - s.val)
  calc (k : ℝ) * c = ∑ _s : Fin k, c := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s : Fin k, ∏ j : Fin k, cosPairSq p q (g s).val j.val :=
        Finset.sum_le_sum fun s _ ↦ hterm_s s
    _ = ∑ t ∈ Finset.univ.image g, ∏ j : Fin k, cosPairSq p q t.val j.val :=
        (Finset.sum_image (f := fun t : Fin (4 ^ k) ↦ ∏ j : Fin k, cosPairSq p q t.val j.val)
          fun _ _ _ _ h ↦ hg_inj h).symm
    _ ≤ ∑ t : Fin (4 ^ k), ∏ j : Fin k, cosPairSq p q t.val j.val :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ by dsimp [cosPairSq]; positivity

private lemma exists_max_parsevalCount_gt {p q : ℕ} (hp : Odd p) (hq : Odd q) (B : ℝ) :
    ∃ (k : ℕ) (r₀ : Fin (4 ^ k)), 1 ≤ k ∧ B < (parsevalCount p q k r₀ : ℝ) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_const_le_prod_cos_sq hp hq
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (B / c))
  have hk1 : 1 ≤ k := by exact_mod_cast ((le_max_left 1 (B / c)).trans_lt hk).le
  have hkB : B < (k : ℝ) * c := (div_lt_iff₀ hc_pos).mp ((le_max_right 1 (B / c)).trans_lt hk)
  have hE_ge : (k : ℝ) * c ≤ (parsevalEnergy p q k : ℝ) / (4 ^ k : ℝ) :=
    mul_le_parsevalEnergy_div_of_le_prod hc_le
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (4 ^ k)))
    (parsevalCount p q k) ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  have hE_le : (parsevalEnergy p q k : ℝ) ≤ (parsevalCount p q k r₀ : ℝ) * (4 ^ k : ℝ) := by
    dsimp [parsevalEnergy]; push_cast
    calc (∑ r : Fin (4 ^ k), (parsevalCount p q k r : ℝ) ^ 2)
        ≤ ∑ r : Fin (4 ^ k), (parsevalCount p q k r₀ : ℝ) * (parsevalCount p q k r : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast hr₀_max r (Finset.mem_univ r)) (Nat.cast_nonneg _)
      _ = (parsevalCount p q k r₀ : ℝ) * (4 ^ k : ℝ) := by
          rw [← Finset.mul_sum, show (∑ r : Fin (4 ^ k), (parsevalCount p q k r : ℝ)) =
            (4 ^ k : ℝ) by exact_mod_cast sum_parsevalCount p q k]
  exact ⟨k, r₀, hk1, hkB.trans_le (hE_ge.trans
    ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mpr hE_le))⟩

private lemma mod_pow_four_add_mul {m k a b : ℕ} :
    (a + 4 ^ m * b) % 4 ^ (m + k) = a % 4 ^ m + 4 ^ m * ((a / 4 ^ m + b) % 4 ^ k) := by
  have h1 : a % 4 ^ m < 4 ^ m := Nat.mod_lt a (by positivity)
  have h2 : (a / 4 ^ m + b) % 4 ^ k + 1 ≤ 4 ^ k := Nat.mod_lt _ (by positivity)
  have hlt : a % 4 ^ m + 4 ^ m * ((a / 4 ^ m + b) % 4 ^ k) < 4 ^ (m + k) := by
    have h3 : 4 ^ m * ((a / 4 ^ m + b) % 4 ^ k + 1) ≤ 4 ^ m * 4 ^ k := Nat.mul_le_mul_left _ h2
    rw [pow_add]; linarith
  have hdiv_eq : a + 4 ^ m * b = (4 ^ (m + k)) * ((a / 4 ^ m + b) / 4 ^ k) +
      (a % 4 ^ m + 4 ^ m * ((a / 4 ^ m + b) % 4 ^ k)) := by
    have ha_eq := Nat.div_add_mod a (4 ^ m)
    have hdm := Nat.div_add_mod (a / 4 ^ m + b) (4 ^ k)
    rw [pow_add]
    calc a + 4 ^ m * b
        = (4 ^ m * (a / 4 ^ m) + a % 4 ^ m) + 4 ^ m * b := by rw [ha_eq]
      _ = a % 4 ^ m + 4 ^ m * (a / 4 ^ m + b) := by ring
      _ = a % 4 ^ m + 4 ^ m *
            (4 ^ k * ((a / 4 ^ m + b) / 4 ^ k) + (a / 4 ^ m + b) % 4 ^ k) := by rw [hdm]
      _ = (4 ^ m * 4 ^ k) * ((a / 4 ^ m + b) / 4 ^ k) +
            (a % 4 ^ m + 4 ^ m * ((a / 4 ^ m + b) % 4 ^ k)) := by ring
  rw [hdiv_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

private noncomputable def supportRatio (p q k : ℕ) : ℝ :=
  ((parsevalSupport p q k).card : ℝ) / (4 ^ k : ℝ)

private lemma supportRatio_pos (p q k : ℕ) : 0 < supportRatio p q k := by
  dsimp [supportRatio]; refine div_pos (Nat.cast_pos.mpr ?_) (by positivity)
  by_contra hemp; rw [not_lt, Nat.le_zero, Finset.card_eq_zero] at hemp
  have h0 (r : Fin (4 ^ k)) : parsevalCount p q k r = 0 := by
    by_contra hpos
    have hmem : r ∈ parsevalSupport p q k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hpos⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty r hmem
  have hsum := sum_parsevalCount p q k; simp_rw [h0, Finset.sum_const_zero] at hsum
  have h4 : 0 < 4 ^ k := by positivity
  omega

private lemma supportRatio_add_le (p q m k : ℕ) :
    supportRatio p q (m + k) ≤
      ∑ r : Fin (4 ^ m), min ((parsevalCount p q m r : ℝ) / 4 ^ m * supportRatio p q k)
        (1 / (4 ^ m : ℝ)) := by
  -- Step 1: Partition `parsevalSupport p q (m + k)` into fibers modulo `4 ^ m`.
  let fiber (r : Fin (4 ^ m)) : Finset (Fin (4 ^ (m + k))) :=
    (parsevalSupport p q (m + k)).filter fun z ↦ z.val % 4 ^ m = r.val
  have hpart : (parsevalSupport p q (m + k)).card = ∑ r : Fin (4 ^ m), (fiber r).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp only [fiber, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun hz ↦ ⟨⟨z.val % 4 ^ m, Nat.mod_lt _ (by positivity)⟩, hz, rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z h1 h2
      simp only [fiber, Finset.mem_filter] at h1 h2; exact hne (Fin.ext (h1.2.symm.trans h2.2))
  -- Step 2: Bound each fiber trivially by `4 ^ k` and by shifted `parsevalSupport p q k` fibers.
  have hfiber_le1 (r : Fin (4 ^ m)) : (fiber r).card ≤ 4 ^ k := by
    let divM (z : Fin (4 ^ (m + k))) : Fin (4 ^ k) :=
      ⟨z.val / 4 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact z.isLt)⟩
    have hinj : ∀ z₁ ∈ fiber r, ∀ z₂ ∈ fiber r, divM z₁ = divM z₂ → z₁ = z₂ := by
      intro z₁ h1 z₂ h2 heq; simp only [fiber, Finset.mem_filter] at h1 h2
      have hv : z₁.val / 4 ^ m = z₂.val / 4 ^ m := congrArg Fin.val heq
      apply Fin.ext
      rw [← Nat.div_add_mod z₁.val (4 ^ m), ← Nat.div_add_mod z₂.val (4 ^ m),
        h1.2, h2.2, hv]
    simpa using Finset.card_le_card_of_injOn divM
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  have hfiber_le2 (r : Fin (4 ^ m)) :
      (fiber r).card ≤ parsevalCount p q m r * (parsevalSupport p q k).card := by
    let S₁ : Finset (Fin m → Fin 4) :=
      Finset.univ.filter fun u₁ ↦ quatWordSum p q m u₁ % 4 ^ m = r.val
    let Φ (x : (Fin m → Fin 4) × Fin (4 ^ k)) : Fin (4 ^ (m + k)) :=
      ⟨r.val + 4 ^ m * ((quatWordSum p q m x.1 / 4 ^ m + x.2.val) % 4 ^ k), by
        have hlt1 := r.isLt
        have hlt2 : (quatWordSum p q m x.1 / 4 ^ m + x.2.val) % 4 ^ k + 1 ≤ 4 ^ k :=
          Nat.mod_lt _ (by positivity)
        rw [pow_add]; nlinarith [hlt1, hlt2]⟩
    have hsub : fiber r ⊆ (S₁ ×ˢ parsevalSupport p q k).image Φ := by
      intro z hz; rw [Finset.mem_image]
      simp only [fiber, Finset.mem_filter, parsevalSupport, Finset.mem_univ,
        true_and, parsevalCount, Finset.card_pos] at hz
      obtain ⟨u, hu⟩ := hz.1; rw [Finset.mem_filter] at hu
      let u₁ : Fin m → Fin 4 := fun j ↦ u (Fin.castAdd k j)
      let u₂ : Fin k → Fin 4 := fun j ↦ u (Fin.natAdd m j)
      have hu₁_mod : quatWordSum p q m u₁ % 4 ^ m = r.val := by
        have hmod1 : quatWordSum p q (m + k) u % 4 ^ m = quatWordSum p q m u₁ % 4 ^ m := by
          rw [quatWordSum_add u, Nat.add_mul_mod_self_left]
        have hmod2 : (quatWordSum p q (m + k) u % 4 ^ (m + k)) % 4 ^ m =
            quatWordSum p q (m + k) u % 4 ^ m := by
          rw [pow_add]; exact Nat.mod_mod_of_dvd _ ⟨4 ^ k, rfl⟩
        rw [← hmod1, ← hmod2, hu.2, hz.2]
      let s : Fin (4 ^ k) := ⟨quatWordSum p q k u₂ % 4 ^ k, Nat.mod_lt _ (by positivity)⟩
      refine ⟨(u₁, s), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu₁_mod⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mpr ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩, ?_⟩
      apply Fin.ext; dsimp [Φ, s]
      rw [← hu.2, quatWordSum_add u, mod_pow_four_add_mul, hu₁_mod, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod]
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_product]; rfl))
  -- Step 3: Sum the fiber minima and normalize by `4 ^ (m + k)`.
  have hsum_real : ((parsevalSupport p q (m + k)).card : ℝ) ≤
      ∑ r : Fin (4 ^ m), min ((parsevalCount p q m r : ℝ) * ((parsevalSupport p q k).card : ℝ))
        (4 ^ k : ℝ) := by
    exact_mod_cast (hpart ▸ Finset.sum_le_sum fun r _ ↦ le_min (hfiber_le2 r) (hfiber_le1 r))
  dsimp [supportRatio]; rw [div_le_iff₀ (by positivity), Finset.sum_mul]
  refine hsum_real.trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [show (4 ^ (m + k) : ℝ) = (4 ^ m : ℝ) * (4 ^ k : ℝ) by rw [pow_add],
    min_mul_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

private lemma supportRatio_antitone (p q : ℕ) : Antitone (supportRatio p q) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_; rw [add_comm k 1]
  refine (supportRatio_add_le p q 1 k).trans ?_
  calc _ ≤ ∑ r : Fin (4 ^ 1), (parsevalCount p q 1 r : ℝ) / 4 ^ 1 * supportRatio p q k :=
        Finset.sum_le_sum fun r _ ↦ min_le_left _ _
    _ = ((∑ r : Fin (4 ^ 1), (parsevalCount p q 1 r : ℝ)) / 4 ^ 1) * supportRatio p q k := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = supportRatio p q k := by
        rw [show (∑ r : Fin (4 ^ 1), (parsevalCount p q 1 r : ℝ)) = 4 ^ 1 by
          exact_mod_cast sum_parsevalCount p q 1, div_self (by positivity), one_mul]

private lemma tendsto_supportRatio_zero {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    Tendsto (supportRatio p q) atTop (𝓝 0) := by
  have htend := tendsto_atTop_ciInf (supportRatio_antitone p q)
    ⟨0, Set.forall_mem_range.mpr fun k ↦ (supportRatio_pos p q k).le⟩
  set θ₀ : ℝ := ⨅ k, supportRatio p q k
  have hθ₀_nn : 0 ≤ θ₀ := le_ciInf fun k ↦ (supportRatio_pos p q k).le
  rcases eq_or_lt_of_le hθ₀_nn with h0 | hpos
  · exact h0 ▸ htend
  · exfalso; obtain ⟨m, r₀, _, hr₀⟩ := exists_max_parsevalCount_gt hp hq (1 / θ₀)
    have hlt_RHS : (∑ r : Fin (4 ^ m),
        min ((parsevalCount p q m r : ℝ) / 4 ^ m * θ₀) (1 / (4 ^ m : ℝ))) < θ₀ := by
      have hterm_lt : min ((parsevalCount p q m r₀ : ℝ) / 4 ^ m * θ₀) (1 / (4 ^ m : ℝ)) <
          (parsevalCount p q m r₀ : ℝ) / 4 ^ m * θ₀ := by
        rw [min_lt_iff]; right
        have h1 : 1 < (parsevalCount p q m r₀ : ℝ) * θ₀ := (div_lt_iff₀ hpos).mp hr₀
        calc 1 / (4 ^ m : ℝ) < ((parsevalCount p q m r₀ : ℝ) * θ₀) / (4 ^ m : ℝ) := by gcongr
          _ = (parsevalCount p q m r₀ : ℝ) / 4 ^ m * θ₀ := by ring
      have hsum_eq : (∑ r : Fin (4 ^ m), (parsevalCount p q m r : ℝ) / 4 ^ m * θ₀) = θ₀ := by
        rw [← Finset.sum_mul, ← Finset.sum_div,
          show (∑ r : Fin (4 ^ m), (parsevalCount p q m r : ℝ)) = 4 ^ m by
            exact_mod_cast sum_parsevalCount p q m, div_self (by positivity), one_mul]
      exact (Finset.sum_lt_sum (f := fun r : Fin (4 ^ m) ↦
        min ((parsevalCount p q m r : ℝ) / 4 ^ m * θ₀) (1 / (4 ^ m : ℝ)))
        (fun r _ ↦ min_le_left _ _) ⟨r₀, Finset.mem_univ _, hterm_lt⟩).trans_eq hsum_eq
    have hlim_le : Tendsto (fun k : ℕ ↦
        ∑ r : Fin (4 ^ m), min ((parsevalCount p q m r : ℝ) / 4 ^ m * supportRatio p q k)
          (1 / (4 ^ m : ℝ)))
        atTop (𝓝 (∑ r : Fin (4 ^ m),
          min ((parsevalCount p q m r : ℝ) / 4 ^ m * θ₀) (1 / (4 ^ m : ℝ)))) :=
      tendsto_finsetSum Finset.univ fun r _ ↦ (htend.const_mul _).min tendsto_const_nhds
    have hle_θ₀ := le_of_tendsto_of_tendsto' (htend.comp (tendsto_add_atTop_nat m)) hlim_le
      fun k ↦ by simpa only [Function.comp_apply, add_comm k m] using supportRatio_add_le p q m k
    linarith

private lemma exists_exactOverlap_odd {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ∃ (k : ℕ) (u v : Fin k → Fin 4),
      1 ≤ k ∧ u ≠ v ∧ quatWordSum p q k u = quatWordSum p q k v := by
  have hpq_pos : 0 < p + q := by have := hp.pos; have := hq.pos; omega
  have hpqR : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast hpq_pos
  obtain ⟨K, hK⟩ := ((tendsto_supportRatio_zero hp hq).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((p : ℝ) + (q : ℝ))))).exists
  let k := max K 1
  have hk_lt : supportRatio p q k < 1 / ((p : ℝ) + (q : ℝ)) :=
    (supportRatio_antitone p q (le_max_left K 1)).trans_lt hK
  dsimp [supportRatio] at hk_lt; rw [div_lt_div_iff₀ (by positivity) hpqR, one_mul] at hk_lt
  have hcard_lt : (parsevalSupport p q k).card * (p + q) < 4 ^ k := by exact_mod_cast hk_lt
  let f : (Fin k → Fin 4) → ↥(parsevalSupport p q k) × Fin (p + q) := fun u ↦
    (⟨⟨quatWordSum p q k u % 4 ^ k, Nat.mod_lt _ (by positivity)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩,
     ⟨quatWordSum p q k u / 4 ^ k,
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact quatWordSum_lt p q k hpq_pos u)⟩)
  have hcard_prod : Fintype.card (↥(parsevalSupport p q k) × Fin (p + q)) <
      Fintype.card (Fin k → Fin 4) := by
    simpa [Fintype.card_prod, Fintype.card_coe] using hcard_lt
  obtain ⟨u, v, huv_ne, huv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_prod
  have hmod : quatWordSum p q k u % 4 ^ k = quatWordSum p q k v % 4 ^ k := by
    simpa [f] using congrArg (fun x ↦ x.1.val.val) huv_eq
  have hdiv : quatWordSum p q k u / 4 ^ k = quatWordSum p q k v / 4 ^ k := by
    simpa [f] using congrArg (fun x ↦ x.2.val) huv_eq
  exact ⟨k, u, v, le_max_right K 1, huv_ne, by
    rw [← Nat.div_add_mod (quatWordSum p q k u) (4 ^ k),
      ← Nat.div_add_mod (quatWordSum p q k v) (4 ^ k), hdiv, hmod]⟩

/-- **Exact quaternary overlap**: whenever $p, q > 0$ both have odd last nonzero quaternary
digits, there exist $k \ge 1$ and distinct words $u \ne v$ in $\{0, 1, 2, 3\}^k$ with identical
quaternary digit sums $\sum_{j=0}^{k-1} D_{p,q}(u_j)\, 4^j = \sum_{j=0}^{k-1} D_{p,q}(v_j)\, 4^j$.
-/
theorem exists_exactOverlap_quaternary_of_odd_lastNonzeroQuatDigit
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp_odd : Odd (PaperLib.Nat.lastNonzeroQuatDigit p))
    (hq_odd : Odd (PaperLib.Nat.lastNonzeroQuatDigit q)) :
    ∃ (k : ℕ) (u v : Fin k → Fin 4), 1 ≤ k ∧ u ≠ v ∧
      (∑ j : Fin k, ![0, p, q, p + q] (u j) * 4 ^ (j : ℕ)) =
        ∑ j : Fin k, ![0, p, q, p + q] (v j) * 4 ^ (j : ℕ) := by
  have hvp := (PaperLib.Nat.odd_lastNonzeroQuatDigit_iff_even_multiplicity hp).mp hp_odd
  have hvq := (PaperLib.Nat.odd_lastNonzeroQuatDigit_iff_even_multiplicity hq).mp hq_odd
  rw [Nat.padicValNat_def] at hvp hvq; obtain ⟨ℓ, hℓ⟩ := hvp; obtain ⟨m, hm⟩ := hvq
  let p₀ := p.divMaxPow 2; let q₀ := q.divMaxPow 2
  have hp_eq : p = 4 ^ ℓ * p₀ := by
    have hmul := Nat.pow_multiplicity_mul_divMaxPow 2 p
    rw [hℓ, ← two_mul, pow_mul] at hmul; simpa [p₀] using hmul.symm
  have hq_eq : q = 4 ^ m * q₀ := by
    have hmul := Nat.pow_multiplicity_mul_divMaxPow 2 q
    rw [hm, ← two_mul, pow_mul] at hmul; simpa [q₀] using hmul.symm
  have hp₀_odd : Odd p₀ := by
    have := Nat.not_dvd_divMaxPow (p := 2) (by norm_num) hp.ne'; exact Nat.odd_iff.mpr (by omega)
  have hq₀_odd : Odd q₀ := by
    have := Nat.not_dvd_divMaxPow (p := 2) (by norm_num) hq.ne'; exact Nat.odd_iff.mpr (by omega)
  obtain ⟨k₀, u₀, v₀, hk₀, hne, heq⟩ := exists_exactOverlap_odd hp₀_odd hq₀_odd
  obtain ⟨k, u, v, hk, huv, heq_sum⟩ := exists_exactOverlap_shift hp_eq hq_eq hk₀ hne heq
  rw [quatWordSum_def, quatWordSum_def] at heq_sum
  exact ⟨k, u, v, hk, huv, heq_sum⟩

/-! ### Section 2B: Dimension drop, zero Lebesgue measure, and coprimality counterexamples -/

private lemma summable_quatProjMap (p q : ℕ) (w : ℕ → Fin 4) :
    Summable fun n : ℕ ↦ ((![0, p, q, p + q] (w n) : ℕ) : ℝ) / 4 ^ (n + 1) := by
  have hmaj := summable_bit_div_pow_four (c := ((p + q : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun _ ↦ true)
  simp only [ite_true] at hmaj
  have hle (n : ℕ) : ![0, p, q, p + q] (w n) ≤ p + q :=
    (fun d : Fin 4 ↦ by fin_cases d <;> simp : ∀ d : Fin 4, ![0, p, q, p + q] d ≤ p + q) (w n)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast hle n) (by positivity)) hmaj

private noncomputable def quatBlockSum (p q k : ℕ) (w : Fin k → Fin 4) : ℝ :=
  ∑ j : Fin k, ((![0, p, q, p + q] (w j) : ℕ) : ℝ) / 4 ^ (j.val + 1)

private lemma quatBlockSum_eq_quatWordSum_div (p q k : ℕ) (w : Fin k → Fin 4) :
    quatBlockSum p q k (w ∘ Fin.rev) = (quatWordSum p q k w : ℝ) / 4 ^ k := by
  dsimp [quatBlockSum]; rw [quatWordSum_def]; push_cast; conv_rhs => rw [Finset.sum_div]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_).symm
  have hsub : (j : ℕ) + ((Fin.revPerm j).val + 1) = k := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hpow : (4 : ℝ) ^ k = (4 : ℝ) ^ (j : ℕ) * 4 ^ ((Fin.revPerm j).val + 1) := by
    rw [← pow_add, hsub]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [Fin.revPerm_apply] at hpow; rw [hpow]; field_simp

private def natProdFinEquiv (k : ℕ) (hk : 0 < k) : ℕ × Fin k ≃ ℕ where
  toFun p := p.1 * k + p.2.val
  invFun n := (n / k, ⟨n % k, Nat.mod_lt n hk⟩)
  left_inv p := Prod.ext
    (by dsimp; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left p.2.val p.1 hk,
        Nat.div_eq_of_lt p.2.isLt, zero_add])
    (Fin.ext (by dsimp; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt p.2.isLt]))
  right_inv n := Nat.div_add_mod' n k

private lemma quatProjMap_eq_tsum_block (p q k : ℕ) (hk : 0 < k) (w : ℕ → Fin 4) :
    quatProjMap p q w =
      ∑' b : ℕ, (1 / 4 ^ (b * k) : ℝ) * quatBlockSum p q k (fun j ↦ w (b * k + j.val)) := by
  let e := natProdFinEquiv k hk
  let f : ℕ → ℝ := fun n ↦ ((![0, p, q, p + q] (w n) : ℕ) : ℝ) / 4 ^ (n + 1)
  have hf_sum : Summable (f ∘ e) := (summable_quatProjMap p q w).comp_injective e.injective
  rw [quatProjMap_def, ← e.tsum_eq f]
  change (∑' p : ℕ × Fin k, (f ∘ e) p) = _
  rw [hf_sum.tsum_prod' (fun _ ↦ Summable.of_finite)]
  congr 1 with b; rw [tsum_fintype]
  dsimp [f, quatBlockSum, e, natProdFinEquiv]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show b * k + j.val + 1 = b * k + (j.val + 1) by omega, pow_add]; ring

private lemma quatProjMap_block_elim {p q k : ℕ} (hk : 1 ≤ k) {u₁ v₁ : Fin k → Fin 4}
    (hne : u₁ ≠ v₁) (heq : quatBlockSum p q k u₁ = quatBlockSum p q k v₁) (w : ℕ → Fin 4) :
    ∃ w' : ℕ → Fin 4,
      (∀ b : ℕ, (fun j : Fin k ↦ w' (b * k + j.val)) ≠ v₁) ∧
      quatProjMap p q w' = quatProjMap p q w := by
  classical
  let w' : ℕ → Fin 4 := fun n ↦
    if (fun j : Fin k ↦ w ((n / k) * k + j.val)) = v₁ then u₁ ⟨n % k, Nat.mod_lt n hk⟩ else w n
  have hblock (b : ℕ) :
      (fun j : Fin k ↦ w' (b * k + j.val)) =
        if (fun i : Fin k ↦ w (b * k + i.val)) = v₁
        then u₁ else fun j : Fin k ↦ w (b * k + j.val) := by
    ext j
    have hdiv : (b * k + j.val) / k = b := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left j.val b hk,
        Nat.div_eq_of_lt j.isLt, zero_add]
    have hmod : (b * k + j.val) % k = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    dsimp [w']; rw [hdiv]; split_ifs
    · rw [show (⟨(b * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j from Fin.ext hmod]
    · rfl
  refine ⟨w', fun b ↦ ?_, ?_⟩
  · rw [hblock b]; split_ifs with hb <;> [exact hne; exact hb]
  · rw [quatProjMap_eq_tsum_block p q k hk w', quatProjMap_eq_tsum_block p q k hk w]
    congr 1 with b; rw [hblock b]; split_ifs with hb <;> [rw [heq, hb]; rfl]

private noncomputable def quatPrefix (p q k n : ℕ) (σ : Fin n → Fin k → Fin 4) : ℝ :=
  ∑ b : Fin n, (1 / 4 ^ (b.val * k) : ℝ) * quatBlockSum p q k (σ b)

private lemma quatProjMap_mem_Icc_prefix (p q k : ℕ) (w : ℕ → Fin 4) (n : ℕ) :
    let σ : Fin n → Fin k → Fin 4 := fun b j ↦ w (b.val * k + j.val)
    quatProjMap p q w ∈ Set.Icc (quatPrefix p q k n σ)
      (quatPrefix p q k n σ + ((p + q : ℕ) : ℝ) / 3 * (1 / 4 : ℝ) ^ (k * n)) := by
  intro σ; have hsum := summable_quatProjMap p q w
  rw [quatProjMap_def, ← hsum.sum_add_tsum_nat_add (n * k)]
  have hpre : (∑ t ∈ Finset.range (n * k),
      ((![0, p, q, p + q] (w t) : ℕ) : ℝ) / 4 ^ (t + 1)) = quatPrefix p q k n σ := by
    rw [← Fin.sum_univ_eq_sum_range,
      ← (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)).sum_comp
        (fun t : Fin (n * k) ↦ ((![0, p, q, p + q] (w t.val) : ℕ) : ℝ) / 4 ^ (t.val + 1)),
      Fintype.sum_prod_type]
    dsimp [quatPrefix, quatBlockSum, σ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : (finProdFinEquiv (b, j)).val = b.val * k + j.val := by dsimp [finProdFinEquiv]; ring
    rw [hidx, show b.val * k + j.val + 1 = b.val * k + (j.val + 1) by omega, pow_add]; ring
  rw [hpre]
  have htail_nn : 0 ≤ ∑' m : ℕ, ((![0, p, q, p + q] (w (m + n * k)) : ℕ) : ℝ) /
      4 ^ (m + n * k + 1) := tsum_nonneg fun _ ↦ by positivity
  have htail_sum : Summable fun m : ℕ ↦ ((![0, p, q, p + q] (w (m + n * k)) : ℕ) : ℝ) /
      4 ^ (m + n * k + 1) := (_root_.summable_nat_add_iff (n * k)).mpr hsum
  have hmaj_sum : Summable fun m : ℕ ↦ ((p + q : ℕ) : ℝ) / 4 ^ (k * n + m + 1) :=
    (summable_bit_div_pow_four (c := ((p + q : ℕ) : ℝ) / 4 ^ (k * n))
      (by positivity) (fun _ ↦ true)).congr fun m ↦ by
        simp only [ite_true, div_div, show k * n + m + 1 = k * n + (m + 1) by omega, pow_add]
  have htail_ub : (∑' m : ℕ, ((![0, p, q, p + q] (w (m + n * k)) : ℕ) : ℝ) /
      4 ^ (m + n * k + 1)) ≤ ((p + q : ℕ) : ℝ) / 3 * (1 / 4 : ℝ) ^ (k * n) := by
    have hle_pt (m : ℕ) : ((![0, p, q, p + q] (w (m + n * k)) : ℕ) : ℝ) / 4 ^ (m + n * k + 1) ≤
        ((p + q : ℕ) : ℝ) / 4 ^ (k * n + m + 1) := by
      have h : ∀ d : Fin 4, ![0, p, q, p + q] d ≤ p + q := fun d ↦ by fin_cases d <;> simp
      rw [show m + n * k + 1 = k * n + m + 1 by rw [mul_comm k n]; omega]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h _) (by positivity)
    exact (htail_sum.tsum_le_tsum hle_pt hmaj_sum).trans_eq
      (tsum_div_pow_four_shift ((p + q : ℕ) : ℝ) (k * n))
  exact ⟨le_add_of_nonneg_right htail_nn, add_le_add_right htail_ub _⟩

private lemma quatProjSet_dimH_lt_one_of_exactOverlap {p q k : ℕ} (hpq : 0 < p + q) (hk : 1 ≤ k)
    {u v : Fin k → Fin 4} (huv : u ≠ v) (heq_word : quatWordSum p q k u = quatWordSum p q k v) :
    dimH (quatProjSet p q) < 1 := by
  classical
  -- Step 1: Reverse the overlapping words and eliminate block `v₁` from quaternary expansions.
  let u₁ : Fin k → Fin 4 := u ∘ Fin.rev
  let v₁ : Fin k → Fin 4 := v ∘ Fin.rev
  have hne₁ : u₁ ≠ v₁ := fun h ↦ huv (funext fun j ↦ by
    have := congrFun h (Fin.rev j); simpa [u₁, v₁] using this)
  have heq₁ : quatBlockSum p q k u₁ = quatBlockSum p q k v₁ := by
    rw [quatBlockSum_eq_quatWordSum_div, quatBlockSum_eq_quatWordSum_div]
    exact congrArg (fun m : ℕ ↦ (m : ℝ) / 4 ^ k) heq_word
  let A := ↥(Finset.univ.erase v₁)
  have hA_card : Fintype.card A = 4 ^ k - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  -- Step 2: Cover `quatProjSet p q` at level `n` by `(4 ^ k - 1) ^ n` intervals of length
  -- `L * 4 ^ (-k * n)`.
  let L : ℝ := ((p + q : ℕ) : ℝ) / 3
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let t (n : ℕ) (σ : Fin n → A) : Set ℝ :=
    Set.Icc (quatPrefix p q k n (fun b ↦ (σ b).val))
      (quatPrefix p q k n (fun b ↦ (σ b).val) + L * (1 / 4 : ℝ) ^ (k * n))
  let r (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (L * (1 / 4 : ℝ) ^ (k * n))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ L * ((1 / 4 : ℝ) ^ k) ^ n) atTop (𝓝 (L * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))).const_mul L
    rw [mul_zero] at h0
    rw [show r = fun n ↦ ENNReal.ofReal (L * ((1 / 4 : ℝ) ^ k) ^ n) by
      ext n; dsimp [r]; rw [← pow_mul], ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  have hediam (n : ℕ) (σ : Fin n → A) : Metric.ediam (t n σ) = r n := by
    dsimp [t, r]; rw [Real.ediam_Icc, add_sub_cancel_left]
  have hcov : ∀ n, quatProjSet p q ⊆ ⋃ σ : Fin n → A, t n σ := by
    intro n x hx; rw [mem_quatProjSet_iff] at hx; obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', hw'_avoid, hw'_eq⟩ := quatProjMap_block_elim hk hne₁ heq₁ w
    let σ : Fin n → A := fun b ↦
      ⟨fun j ↦ w' (b.val * k + j.val), Finset.mem_erase.mpr ⟨hw'_avoid b.val, Finset.mem_univ _⟩⟩
    exact Set.mem_iUnion.mpr ⟨σ, hw'_eq ▸ quatProjMap_mem_Icc_prefix p q k w' n⟩
  -- Step 3: Apply the countable-cover dimension upper bound at exponent
  -- `s = log (4 ^ k - 1) / log (4 ^ k) < 1`.
  let N : ℕ := 4 ^ k
  have hN4 : 4 ≤ N := (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  have hN1_ge3 : (3 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ N - 1)
  have hN1_lt : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N - 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog1_pos : 0 < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  let s : ℝ := Real.log ((N - 1 : ℕ) : ℝ) / Real.log (N : ℝ)
  have hs_pos : 0 < s := div_pos hlog1_pos hlog_pos
  have hs_lt : s < 1 := (div_lt_one hlog_pos).mpr (Real.log_lt_log (by linarith) hN1_lt)
  have hpow_s : ((N - 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ k) ^ s = 1 := by
    have hNs : (N : ℝ) ^ s = ((N - 1 : ℕ) : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      dsimp [s]; rw [mul_div_cancel₀ _ hlog_pos.ne', Real.exp_log (by linarith)]
    rw [show (1 / 4 : ℝ) ^ k = (N : ℝ)⁻¹ by dsimp [N]; rw [one_div, inv_pow]; norm_cast,
      Real.inv_rpow (by positivity), hNs, mul_inv_cancel₀ (by linarith)]
  have hsum (n : ℕ) : (∑' σ : Fin n → A, Metric.ediam (t n σ) ^ s) ≤ ENNReal.ofReal (L ^ s) := by
    rw [tsum_fintype]
    have hediam_pow (σ : Fin n → A) : Metric.ediam (t n σ) ^ s =
        ENNReal.ofReal (L ^ s) * ENNReal.ofReal ((((1 / 4 : ℝ) ^ k) ^ s) ^ n) := by
      have hrn : r n = ENNReal.ofReal (L * ((1 / 4 : ℝ) ^ k) ^ n) := by dsimp [r]; rw [← pow_mul]
      rw [hediam, hrn, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_pos.le,
        Real.mul_rpow hL_pos.le (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le _),
        ← Real.rpow_natCast ((1 / 4 : ℝ) ^ k) n, ← Real.rpow_mul (by positivity),
        mul_comm (n : ℝ) s, Real.rpow_mul (by positivity), Real.rpow_natCast]
    simp_rw [hediam_pow, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hA_card, nsmul_eq_mul]
    rw [show (((N - 1 : ℕ) ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((N - 1 : ℕ) : ℝ) ^ n) by
        rw [Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast],
      mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, hpow_s, one_pow,
      ENNReal.ofReal_one, mul_one]
  exact (Dynamics.dimH_le_of_forall_ediam_le_tsum hs_pos.le hr t ENNReal.ofReal_ne_top
    (fun n σ ↦ (hediam n σ).le) hcov hsum).trans_lt (ENNReal.ofReal_lt_one.mpr hs_lt)

/-- **Dimension drop for odd quaternary digits**: whenever $p, q > 0$ both have odd last nonzero
quaternary digits, $\dim_{\mathrm{H}}(\pi_{p/q}(C)) < 1$. -/
theorem dimH_slantProj_fourCornerCantorSet_lt_one
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp_odd : Odd (PaperLib.Nat.lastNonzeroQuatDigit p))
    (hq_odd : Odd (PaperLib.Nat.lastNonzeroQuatDigit q)) :
    dimH (slantProj ((p : ℝ) / q) '' fourCornerCantorSet) < 1 := by
  obtain ⟨k, u, v, hk, huv, heq_word⟩ :=
    exists_exactOverlap_quaternary_of_odd_lastNonzeroQuatDigit hp hq hp_odd hq_odd
  have hdim_q : dimH (quatProjSet p q) < 1 :=
    quatProjSet_dimH_lt_one_of_exactOverlap (by omega) hk huv
      (by simpa [quatWordSum_def] using heq_word)
  have hlip : LipschitzWith ‖(3 / (q : ℝ))‖₊ (fun z : ℝ ↦ (3 / (q : ℝ)) * z) :=
    lipschitzWith_smul (3 / (q : ℝ))
  rw [slantProj_fourCornerCantorSet_eq_image_quatProjSet hq]
  exact (hlip.dimH_image_le (quatProjSet p q)).trans_lt hdim_q

/-- **Zero Lebesgue measure for odd quaternary digits**: whenever $p, q > 0$ both have odd last
nonzero quaternary digits, $\mathcal{L}^1(\pi_{p/q}(C)) = 0$. -/
theorem volume_slantProj_fourCornerCantorSet_eq_zero
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp_odd : Odd (PaperLib.Nat.lastNonzeroQuatDigit p))
    (hq_odd : Odd (PaperLib.Nat.lastNonzeroQuatDigit q)) :
    MeasureTheory.volume (slantProj ((p : ℝ) / q) '' fourCornerCantorSet) = 0 := by
  have hdim := dimH_slantProj_fourCornerCantorSet_lt_one hp hq hp_odd hq_odd
  have hμ : (MeasureTheory.Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ) : MeasureTheory.Measure ℝ)
      (slantProj ((p : ℝ) / q) '' fourCornerCantorSet) = 0 :=
    hausdorffMeasure_of_dimH_lt (d := (1 : ℝ≥0)) (by simpa using hdim)
  simpa [MeasureTheory.hausdorffMeasure_real] using hμ

/-- **Coprimality is indispensable (measure zero)**: for $p = q = 2$, both $p^*$ and $q^*$ are
even, yet $\mathcal{L}^1(\pi_{2/2}(C)) = 0$. -/
theorem slantProj_one_fourCornerCantorSet_volume_eq_zero :
    MeasureTheory.volume (slantProj ((2 : ℝ) / 2) '' fourCornerCantorSet) = 0 := by
  rw [show ((2 : ℝ) / 2) = ((1 : ℕ) : ℝ) / (1 : ℕ) by norm_num]
  exact volume_slantProj_fourCornerCantorSet_eq_zero one_pos one_pos
    (by rw [PaperLib.Nat.lastNonzeroQuatDigit_eq_mod_four (by decide)]; exact odd_one)
    (by rw [PaperLib.Nat.lastNonzeroQuatDigit_eq_mod_four (by decide)]; exact odd_one)

/-- **Coprimality is indispensable (empty interior)**: for $p = q = 2$,
$\mathrm{int}(\pi_{2/2}(C)) = \emptyset$. -/
theorem interior_slantProj_one_fourCornerCantorSet_eq_empty :
    interior (slantProj ((2 : ℝ) / 2) '' fourCornerCantorSet) = ∅ := by
  by_contra hne
  have hdim1 : dimH (slantProj ((2 : ℝ) / 2) '' fourCornerCantorSet) = 1 := by
    simpa using Real.dimH_of_nonempty_interior (Set.ne_empty_iff_nonempty.mp hne)
  have hlt := dimH_slantProj_fourCornerCantorSet_lt_one one_pos one_pos
    (by rw [PaperLib.Nat.lastNonzeroQuatDigit_eq_mod_four (by decide)]; exact odd_one)
    (by rw [PaperLib.Nat.lastNonzeroQuatDigit_eq_mod_four (by decide)]; exact odd_one)
  rw [← show ((2 : ℝ) / 2) = ((1 : ℕ) : ℝ) / (1 : ℕ) by norm_num, hdim1] at hlt
  exact lt_irrefl 1 hlt

end PaperLib.Real
