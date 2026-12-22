module

public import PaperLib.Analysis.Approximation.TransfiniteDiameter.HewittZuckerman

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Order.Round
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Ferguson's Algebraic Kernel Theorem and Integer-Polynomial Interpolation

This module completes the theory of Ferguson's algebraic kernel on compact subsets `K : Set ℝ`
with `Real.transfiniteDiameter K < 1`: Fekete's existence of a nonzero monic small integer
polynomial, Ferguson's theorem identifying `Polynomial.algebraicKernel K` with
`Polynomial.conjugateClosedIntegers K`, finiteness of the algebraic kernel, and the interpolation
characterization of uniform approximation by `ℤ[X]` together with concrete examples on
`[0, 1]`, `[0, 1 / 2]`, and `[1 / 4, 3 / 4]`.

## Main declarations

* `Polynomial.exists_monic_mem_smallIntPolys_of_transfiniteDiameter_lt_one`: Fekete's existence of
  a monic small integer polynomial of degree at least `1` when `Real.transfiniteDiameter K < 1`.
* `Polynomial.ferguson_algebraicKernel_eq_conjugateClosedIntegers`: Ferguson's theorem
  `Polynomial.algebraicKernel K = Polynomial.conjugateClosedIntegers K` when `d(K) < 1`.
* `Polynomial.finite_algebraicKernel_of_transfiniteDiameter_lt_one`,
  `Polynomial.finite_conjugateClosedIntegers_of_transfiniteDiameter_lt_one`: finiteness of the
  algebraic kernel when `d(K) < 1`.
* `Polynomial.exists_intPoly_near_of_vanish_conjugateClosedIntegers`,
  `Polynomial.exists_intPoly_tendsto_of_vanish_conjugateClosedIntegers`,
  `Polynomial.mem_closure_intPolys_of_vanish_conjugateClosedIntegers`: uniform approximation by
  `ℤ[X]` for continuous functions vanishing on `J(K, ℤ)`.
* `Polynomial.exists_intPoly_near_iff_exists_eqOn_conjugateClosedIntegers`,
  `Polynomial.exists_intPoly_tendsto_iff_exists_eqOn_conjugateClosedIntegers`,
  `Polynomial.mem_closure_intPolys_iff_exists_eqOn_conjugateClosedIntegers`: necessary and
  sufficient interpolation characterization of uniform approximation by `ℤ[X]`.
* `Polynomial.algebraicKernel_Icc_zero_one`, `Polynomial.exists_intPoly_near_Icc_zero_one_iff`,
  `Polynomial.algebraicKernel_Icc_zero_half`, `Polynomial.exists_intPoly_near_Icc_zero_half_iff`,
  `Polynomial.algebraicKernel_Icc_quarter_three_quarters`: concrete interval witnesses.

## References

* John M. Campbell, *Pinch's conjecture on $a$-convexity*, arXiv:2609.30771 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Polynomial

/-! ### 1. Fekete Existence and Ferguson's Algebraic Kernel Theorem -/

section FergusonTheorem

private lemma weightedSupNorm_one_add_le {K : Set ℝ} (hK : IsCompact K) (p q : ℝ[X]) :
    weightedSupNorm (fun _ ↦ 1) K (p + q) ≤
      weightedSupNorm (fun _ ↦ 1) K p + weightedSupNorm (fun _ ↦ 1) K q :=
  weightedSupNorm_add_le p q
    (Polynomial.bddAbove_weightedSupNorm hK continuousOn_const p)
    (Polynomial.bddAbove_weightedSupNorm hK continuousOn_const q)

private lemma weightedSupNorm_one_sub_le {K : Set ℝ} (hK : IsCompact K) (p q : ℝ[X]) :
    weightedSupNorm (fun _ ↦ 1) K (p - q) ≤
      weightedSupNorm (fun _ ↦ 1) K p + weightedSupNorm (fun _ ↦ 1) K q := by
  rw [sub_eq_add_neg, ← weightedSupNorm_neg (fun _ ↦ 1) K q]
  exact weightedSupNorm_one_add_le hK p (-q)

private lemma weightedSupNorm_one_finset_sum_le {K : Set ℝ} (hK : IsCompact K) {ι : Type*}
    (s : Finset ι) (f : ι → ℝ[X]) :
    weightedSupNorm (fun _ ↦ 1) K (∑ i ∈ s, f i) ≤
      ∑ i ∈ s, weightedSupNorm (fun _ ↦ 1) K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (weightedSupNorm_one_add_le hK (f a) _).trans (add_le_add le_rfl ih)

private lemma weightedSupNorm_one_mul_le {K : Set ℝ} (hK : IsCompact K) (p q : ℝ[X]) :
    weightedSupNorm (fun _ ↦ 1) K (p * q) ≤
      weightedSupNorm (fun _ ↦ 1) K p * weightedSupNorm (fun _ ↦ 1) K q := by
  refine weightedSupNorm_le
    (mul_nonneg (weightedSupNorm_nonneg _ _ _) (weightedSupNorm_nonneg _ _ _)) fun x hx ↦ ?_
  have hp := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const p hx
  have hq := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const q hx
  simp only [one_mul, eval_mul, abs_mul] at hp hq ⊢
  exact mul_le_mul hp hq (abs_nonneg _) (weightedSupNorm_nonneg _ _ _)

private lemma exists_chebyshev_geom_bound {K : Set ℝ} (hK : IsCompact K)
    (hd : Real.transfiniteDiameter K < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k → weightedChebyshevNorm (fun _ ↦ 1) K k < r ^ k := by
  let d : ℝ := Real.transfiniteDiameter K
  have hd_nn : 0 ≤ d := Real.transfiniteDiameter_nonneg K
  have hd_lt : d < 1 := hd
  let r : ℝ := (d + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hdr : d < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hlim := Real.tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hdr))
  refine ⟨r, hr_pos, hr_lt, max N 1, le_max_right N 1, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlt := hN k hkN
  have hτ_nn : 0 ≤ weightedChebyshevNorm (fun _ ↦ 1) K k := weightedChebyshevNorm_nonneg _ _ _
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hτ_nn _) hlt hk_pos
  have hexp : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_pos.ne'
  rw [← Real.rpow_mul hτ_nn, hexp, Real.rpow_one, Real.rpow_natCast] at hpow
  exact hpow

private lemma geom_Ico_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k₀ N : ℕ} (hk₀ : k₀ ≤ N) :
    ∑ m ∈ Finset.Ico k₀ N, r ^ m ≤ r ^ k₀ / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbij : ∑ m ∈ Finset.Ico k₀ N, r ^ m =
      r ^ k₀ * ∑ j ∈ Finset.range (N - k₀), r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - k₀)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := Finset.mem_Ico.mp hm₁
        have := Finset.mem_Ico.mp hm₂
        omega)
      (fun j hj ↦ ⟨k₀ + j, Finset.mem_Ico.mpr
        ⟨Nat.le_add_right k₀ j, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun m hm ↦ by
        have hm' := Finset.mem_Ico.mp hm
        rw [← pow_add, Nat.add_sub_of_le hm'.1])
  rw [hbij, geom_sum_eq hr1.ne (N - k₀)]
  have hfrac : (r ^ (N - k₀) - 1) / (r - 1) = (1 - r ^ (N - k₀)) / (1 - r) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have hnum : 1 - r ^ (N - k₀) ≤ 1 := by linarith [pow_nonneg hr0 (N - k₀)]
  have hdiv : (1 - r ^ (N - k₀)) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right hnum h1r.le
  rw [hfrac]
  calc r ^ k₀ * ((1 - r ^ (N - k₀)) / (1 - r))
      ≤ r ^ k₀ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hdiv (pow_nonneg hr0 k₀)
    _ = r ^ k₀ / (1 - r) := by ring

private lemma round_descent {k₁ : ℕ} (V : ℕ → ℝ[X])
    (hV_mon : ∀ k : ℕ, k₁ ≤ k → (V k).Monic)
    (hV_deg : ∀ k : ℕ, k₁ ≤ k → (V k).natDegree = k) :
    ∀ (d : ℕ) (F : ℝ[X]), (∀ k : ℕ, k₁ + d ≤ k → ∃ z : ℤ, F.coeff k = z) →
      ∃ (R : ℝ[X]) (δ : ℕ → ℝ),
        (∀ k : ℕ, |δ k| ≤ 1 / 2) ∧
        (∀ k : ℕ, k₁ ≤ k → ∃ z : ℤ, R.coeff k = z) ∧
        (∀ k : ℕ, k₁ + d ≤ k → R.coeff k = F.coeff k) ∧
        R = F - ∑ k ∈ Finset.Ico k₁ (k₁ + d), C (δ k) * V k := by
  intro d
  induction d with
  | zero =>
      intro F hF
      refine ⟨F, fun _ ↦ 0, fun _ ↦ by norm_num, fun k hk ↦ hF k (by simpa using hk),
        fun _ _ ↦ rfl, by simp⟩
  | succ d ih =>
      intro F hF
      let m : ℕ := k₁ + d
      let c : ℝ := F.coeff m
      let z : ℤ := round c
      let δ₀ : ℝ := c - (z : ℝ)
      have hδ₀ : |δ₀| ≤ 1 / 2 := abs_sub_round c
      let F' : ℝ[X] := F - C δ₀ * V m
      have hm_ge : k₁ ≤ m := Nat.le_add_right k₁ d
      have hVm_mon : (V m).Monic := hV_mon m hm_ge
      have hVm_deg : (V m).natDegree = m := hV_deg m hm_ge
      have hF'_int : ∀ k : ℕ, k₁ + d ≤ k → ∃ z' : ℤ, F'.coeff k = z' := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hgt
        · have hVmm : (V m).coeff m = 1 := by simpa [hVm_deg] using hVm_mon.coeff_natDegree
          refine ⟨z, ?_⟩
          simp only [F', coeff_sub, coeff_C_mul, hVmm, mul_one, δ₀, c, m]
          ring
        · have hVmk : (V m).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          have hFk : F'.coeff k = F.coeff k := by simp [F', hVmk]
          rw [hFk]
          exact hF k (by omega)
      obtain ⟨R, δ', hδ', hR_int, hR_eq, hR_form⟩ := ih F' hF'_int
      let δ : ℕ → ℝ := fun k ↦ if k = m then δ₀ else δ' k
      have hδ_le : ∀ k : ℕ, |δ k| ≤ 1 / 2 := fun k ↦ by
        dsimp [δ]
        split_ifs
        · exact hδ₀
        · exact hδ' k
      have hR_high : ∀ k : ℕ, k₁ + (d + 1) ≤ k → R.coeff k = F.coeff k := fun k hk ↦ by
        have hk' : k₁ + d ≤ k := by omega
        have hVmk : (V m).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hR_eq k hk']
        simp [F', hVmk]
      have hsum_split : ∑ k ∈ Finset.Ico k₁ (k₁ + (d + 1)), C (δ k) * V k =
          C δ₀ * V m + ∑ k ∈ Finset.Ico k₁ (k₁ + d), C (δ' k) * V k := by
        have hIco : Finset.Ico k₁ (k₁ + (d + 1)) = insert m (Finset.Ico k₁ (k₁ + d)) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert, m]
          omega
        have hm_not : m ∉ Finset.Ico k₁ (k₁ + d) := by simp [m]
        rw [hIco, Finset.sum_insert hm_not]
        congr 1
        · simp [δ]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≠ m := by
            have := (Finset.mem_Ico.mp hk).2
            omega
          simp [δ, hkm]
      have hR_sub : R = F - ∑ k ∈ Finset.Ico k₁ (k₁ + (d + 1)), C (δ k) * V k := by
        rw [hsum_split, hR_form]
        dsimp [F']
        ring
      exact ⟨R, δ, hδ_le, hR_int, hR_high, hR_sub⟩

private lemma finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has]

private lemma coeff_C_mul_X_pow_eq_zero {R : Type*} [Semiring R] {a : R} {i k : ℕ}
    (hik : i ≠ k) : (C a * X ^ i).coeff k = 0 := by
  rw [coeff_C_mul_X_pow, ite_eq_right_iff]
  exact fun h ↦ absurd h hik.symm

private lemma pigeonhole_intPoly {k₁ q : ℕ} (hq : 0 < q) (R : Fin (q ^ k₁ + 1) → ℝ[X])
    (hR : ∀ m : Fin (q ^ k₁ + 1), ∀ k : ℕ, k₁ ≤ k → ∃ z : ℤ, (R m).coeff k = z) :
    ∃ (m₁ m₂ : Fin (q ^ k₁ + 1)) (P : ℤ[X]) (δ : Fin k₁ → ℝ),
      m₁ < m₂ ∧
      (∀ j : Fin k₁, |δ j| < 1 / (q : ℝ)) ∧
      P.map (Int.castRingHom ℝ) =
        R m₂ - R m₁ - ∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  let φ : Fin (q ^ k₁ + 1) → (Fin k₁ → Fin q) := fun m j ↦
    ⟨Int.toNat ⌊(q : ℝ) * Int.fract ((R m).coeff j)⌋, by
      have h0 : 0 ≤ (q : ℝ) * Int.fract ((R m).coeff j) :=
        mul_nonneg hq_pos.le (Int.fract_nonneg _)
      have hlt : (q : ℝ) * Int.fract ((R m).coeff j) < (q : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hq_pos
      have hfl0 : 0 ≤ ⌊(q : ℝ) * Int.fract ((R m).coeff j)⌋ := Int.floor_nonneg.mpr h0
      have hfl_lt : ⌊(q : ℝ) * Int.fract ((R m).coeff j)⌋ < q :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega⟩
  have hcard : Fintype.card (Fin k₁ → Fin q) < Fintype.card (Fin (q ^ k₁ + 1)) := by
    simp
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hpair : ∃ m₁ m₂ : Fin (q ^ k₁ + 1), m₁ < m₂ ∧ φ m₁ = φ m₂ := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · exact ⟨a, b, h, hab_eq⟩
    · exact ⟨b, a, h, hab_eq.symm⟩
  obtain ⟨m₁, m₂, hm₁₂, hφ⟩ := hpair
  let δ : Fin k₁ → ℝ := fun j ↦
    Int.fract ((R m₂).coeff j) - Int.fract ((R m₁).coeff j)
  have hδ_lt : ∀ j : Fin k₁, |δ j| < 1 / (q : ℝ) := fun j ↦ by
    have hj := congrFun hφ j
    have hval := congrArg Fin.val hj
    dsimp [φ] at hval
    have hfl1 : 0 ≤ ⌊(q : ℝ) * Int.fract ((R m₁).coeff j)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hq_pos.le (Int.fract_nonneg _))
    have hfl2 : 0 ≤ ⌊(q : ℝ) * Int.fract ((R m₂).coeff j)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hq_pos.le (Int.fract_nonneg _))
    have hfl_eq :
        ⌊(q : ℝ) * Int.fract ((R m₁).coeff j)⌋ = ⌊(q : ℝ) * Int.fract ((R m₂).coeff j)⌋ := by
      omega
    have h1a : (⌊(q : ℝ) * Int.fract ((R m₁).coeff j)⌋ : ℝ) ≤
        (q : ℝ) * Int.fract ((R m₁).coeff j) := Int.floor_le _
    have h1b : (q : ℝ) * Int.fract ((R m₁).coeff j) <
        (⌊(q : ℝ) * Int.fract ((R m₁).coeff j)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2a : (⌊(q : ℝ) * Int.fract ((R m₁).coeff j)⌋ : ℝ) ≤
        (q : ℝ) * Int.fract ((R m₂).coeff j) := hfl_eq ▸ Int.floor_le _
    have h2b : (q : ℝ) * Int.fract ((R m₂).coeff j) <
        (⌊(q : ℝ) * Int.fract ((R m₁).coeff j)⌋ : ℝ) + 1 := hfl_eq ▸ Int.lt_floor_add_one _
    have hq_diff : |(q : ℝ) * δ j| < 1 := by
      rw [abs_lt]
      constructor <;> dsimp [δ] <;> nlinarith
    rw [abs_mul, abs_of_pos hq_pos] at hq_diff
    exact (lt_div_iff₀' hq_pos).mpr hq_diff
  let P_real : ℝ[X] := R m₂ - R m₁ - ∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)
  have hP_int : ∀ k : ℕ, ∃ z : ℤ, P_real.coeff k = z := fun k ↦ by
    by_cases hk : k < k₁
    · have hsum_k : (∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)).coeff k = δ ⟨k, hk⟩ := by
        rw [finset_sum_coeff, Finset.sum_eq_single (⟨k, hk⟩ : Fin k₁)]
        · simp
        · intro j _ hj
          exact coeff_C_mul_X_pow_eq_zero fun heq ↦ hj (Fin.ext heq)
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      refine ⟨⌊(R m₂).coeff k⌋ - ⌊(R m₁).coeff k⌋, ?_⟩
      simp only [P_real, coeff_sub, hsum_k, δ]
      have hf1 : Int.fract ((R m₁).coeff k) = (R m₁).coeff k - ⌊(R m₁).coeff k⌋ := rfl
      have hf2 : Int.fract ((R m₂).coeff k) = (R m₂).coeff k - ⌊(R m₂).coeff k⌋ := rfl
      rw [hf1, hf2]
      push_cast
      ring
    · have hk_ge : k₁ ≤ k := Nat.le_of_not_lt hk
      have hsum_k : (∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)).coeff k = 0 := by
        rw [finset_sum_coeff]
        refine Finset.sum_eq_zero fun j _ ↦ coeff_C_mul_X_pow_eq_zero (by omega)
      obtain ⟨z₂, hz₂⟩ := hR m₂ k hk_ge
      obtain ⟨z₁, hz₁⟩ := hR m₁ k hk_ge
      refine ⟨z₂ - z₁, ?_⟩
      simp only [P_real, coeff_sub, hsum_k, hz₂, hz₁, sub_zero, Int.cast_sub]
  let P : ℤ[X] := ∑ k ∈ Finset.range (P_real.natDegree + 1), C ⌊P_real.coeff k⌋ * X ^ k
  have hP_map : P.map (Int.castRingHom ℝ) = P_real := by
    ext k
    rw [coeff_map]
    dsimp [P]
    rw [finset_sum_coeff]
    by_cases hk : k < P_real.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [coeff_C_mul_X_pow, ↓reduceIte]
        obtain ⟨z, hz⟩ := hP_int k
        rw [hz, Int.floor_intCast]
      · intro i _ hik
        exact coeff_C_mul_X_pow_eq_zero hik
      · intro h
        exact False.elim (h (Finset.mem_range.mpr hk))
    · have hzero : (∑ x ∈ Finset.range (P_real.natDegree + 1),
          (C ⌊P_real.coeff x⌋ * X ^ x).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        exact coeff_C_mul_X_pow_eq_zero (by omega)
      rw [hzero, Int.cast_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  exact ⟨m₁, m₂, P, δ, hm₁₂, hδ_lt, hP_map⟩

/-- **Existence of a monic small integer polynomial**: for any compact set `K : Set ℝ` with
`Real.transfiniteDiameter K < 1`, there exists a monic integer polynomial `P₀ ∈ smallIntPolys K`
with `1 ≤ P₀.natDegree`. -/
theorem exists_monic_mem_smallIntPolys_of_transfiniteDiameter_lt_one {K : Set ℝ}
    (hK : IsCompact K) (hd : Real.transfiniteDiameter K < 1) :
    ∃ P₀ : ℤ[X], P₀.Monic ∧ 1 ≤ P₀.natDegree ∧ P₀ ∈ smallIntPolys K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨X, monic_X, by simp, by simp⟩
  obtain ⟨r, hr_pos, hr_lt, k₀, hk₀, hcheb⟩ := exists_chebyshev_geom_bound hK hd
  have hlim0 : Tendsto (fun k : ℕ ↦ r ^ k * (1 + 1 / (2 * (1 - r)))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const
      (1 + 1 / (2 * (1 - r)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let k₁ : ℕ := max k₀ N₀
  have hk₁_ge_k₀ : k₀ ≤ k₁ := le_max_left k₀ N₀
  have hk₁_ge_1 : 1 ≤ k₁ := le_trans hk₀ hk₁_ge_k₀
  have hgeom_lt : r ^ k₁ * (1 + 1 / (2 * (1 - r))) < 1 / 4 := hN₀ k₁ (le_max_right k₀ N₀)
  let T : ℕ → ℝ[X] := fun k ↦ weightedChebyshev (fun _ ↦ 1) K k
  have hT_mon : ∀ k : ℕ, (T k).Monic := fun k ↦ weightedChebyshev_monic _ _ k
  have hT_deg : ∀ k : ℕ, (T k).natDegree = k := fun k ↦ weightedChebyshev_natDegree _ _ k
  have hT_norm : ∀ k : ℕ, k₁ ≤ k → weightedSupNorm (fun _ ↦ 1) K (T k) < r ^ k := fun k hk ↦ by
    rw [weightedSupNorm_weightedChebyshev hK continuousOn_const k]
    exact hcheb k (le_trans hk₁_ge_k₀ hk)
  let M : ℝ := weightedSupNorm (fun _ ↦ 1) K X
  have hM_nn : 0 ≤ M := weightedSupNorm_nonneg _ _ _
  let S_M : ℝ := ∑ j : Fin k₁, (max 1 M) ^ (j : ℕ)
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (4 * S_M)
  let q : ℕ := max q₀ 1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq_bound : (1 / (q : ℝ)) * S_M < 1 / 4 := by
    have h1 : 4 * S_M < (q : ℝ) := lt_of_lt_of_le hq₀ (Nat.cast_le.mpr (le_max_left _ _))
    have hq_r : (0 : ℝ) < q := by positivity
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ hq_r (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hR_step : ∀ m : Fin (q ^ k₁ + 1), ∃ R : ℝ[X],
      R.Monic ∧ R.natDegree = k₁ + 1 + m.val ∧
      (∀ k : ℕ, k₁ ≤ k → ∃ z : ℤ, R.coeff k = z) ∧
      weightedSupNorm (fun _ ↦ 1) K R < 1 / 4 := by
    intro m
    let N : ℕ := k₁ + 1 + m.val
    have hTN_int : ∀ k : ℕ, k₁ + (m.val + 1) ≤ k → ∃ z : ℤ, (T N).coeff k = z := by
      intro k hk
      have hNk : N ≤ k := by omega
      rcases eq_or_lt_of_le hNk with rfl | hgt
      · have hTNN : (T N).coeff N = 1 := by simpa [hT_deg N] using (hT_mon N).coeff_natDegree
        exact ⟨1, by simp [hTNN]⟩
      · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hT_deg N]; omega)]; simp⟩
    obtain ⟨R, δ, hδ, hR_int, hR_high, hR_sub⟩ :=
      round_descent T (fun k _ ↦ hT_mon k) (fun k _ ↦ hT_deg k) (m.val + 1) (T N) hTN_int
    have hR_deg : R.natDegree = N := by
      refine le_antisymm ?_ ?_
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hR_high k (by omega), coeff_eq_zero_of_natDegree_lt (by rw [hT_deg N]; omega)]
      · refine le_natDegree_of_ne_zero ?_
        have hTNN : (T N).coeff N = 1 := by simpa [hT_deg N] using (hT_mon N).coeff_natDegree
        rw [hR_high N (by omega), hTNN]
        exact one_ne_zero
    have hR_mon : R.Monic := by
      have hTNN : (T N).coeff N = 1 := by simpa [hT_deg N] using (hT_mon N).coeff_natDegree
      rw [Monic, leadingCoeff, hR_deg, hR_high N (by omega), hTNN]
    have hR_norm : weightedSupNorm (fun _ ↦ 1) K R < 1 / 4 := by
      have hterm : ∀ k ∈ Finset.Ico k₁ (k₁ + (m.val + 1)),
          weightedSupNorm (fun _ ↦ 1) K (C (δ k) * T k) ≤ (1 / 2) * r ^ k := fun k hk ↦ by
        have hk_ge : k₁ ≤ k := (Finset.mem_Ico.mp hk).1
        rw [← smul_eq_C_mul, weightedSupNorm_smul]
        exact mul_le_mul (hδ k) (hT_norm k hk_ge).le (weightedSupNorm_nonneg _ _ _) (by norm_num)
      have hsub_le : weightedSupNorm (fun _ ↦ 1) K R ≤
          weightedSupNorm (fun _ ↦ 1) K (T N) +
            ∑ k ∈ Finset.Ico k₁ (k₁ + (m.val + 1)), (1 / 2) * r ^ k := by
        rw [hR_sub]
        refine (weightedSupNorm_one_sub_le hK _ _).trans ?_
        exact add_le_add le_rfl ((weightedSupNorm_one_finset_sum_le hK _ _).trans
          (Finset.sum_le_sum hterm))
      have hTN_le : weightedSupNorm (fun _ ↦ 1) K (T N) < r ^ k₁ :=
        (hT_norm N (by omega)).trans_le (pow_le_pow_of_le_one hr_pos.le hr_lt.le (by omega))
      have hsum_le : ∑ k ∈ Finset.Ico k₁ (k₁ + (m.val + 1)), (1 / 2) * r ^ k ≤
          (1 / 2) * (r ^ k₁ / (1 - r)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_Ico_sum_le hr_pos.le hr_lt (by omega)) (by norm_num)
      calc weightedSupNorm (fun _ ↦ 1) K R
          ≤ weightedSupNorm (fun _ ↦ 1) K (T N) +
              ∑ k ∈ Finset.Ico k₁ (k₁ + (m.val + 1)), (1 / 2) * r ^ k := hsub_le
        _ < r ^ k₁ + (1 / 2) * (r ^ k₁ / (1 - r)) := add_lt_add_of_lt_of_le hTN_le hsum_le
        _ = r ^ k₁ * (1 + 1 / (2 * (1 - r))) := by
            have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
            field_simp [h1r]
        _ < 1 / 4 := hgeom_lt
    exact ⟨R, hR_mon, hR_deg, hR_int, hR_norm⟩
  choose R hR_mon hR_deg hR_int hR_norm using hR_step
  obtain ⟨m₁, m₂, P, δ, hm₁₂, hδ, hP_map⟩ := pigeonhole_intPoly hq_pos R hR_int
  have hdeg_lt₁ : (R m₁).natDegree < (R m₂).natDegree := by
    rw [hR_deg m₁, hR_deg m₂]
    omega
  have hdeg_lt₂ :
      (∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)).degree < ((R m₂).natDegree : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine (degree_mul_le _ _).trans_lt ?_
    refine (add_le_add (degree_C_le (a := δ j)) (degree_X_pow_le j.val)).trans_lt ?_
    have hjk : (j : ℕ) < (R m₂).natDegree := by
      rw [hR_deg m₂]
      omega
    simpa using hjk
  have hP_real_mon : (P.map (Int.castRingHom ℝ)).Monic := by
    rw [hP_map]
    have hdiff_mon : (R m₂ - R m₁).Monic :=
      (hR_mon m₂).sub_of_left (degree_lt_degree hdeg_lt₁)
    have hdiff_deg : (R m₂ - R m₁).degree = ((R m₂).natDegree : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt (degree_lt_degree hdeg_lt₁),
        degree_eq_natDegree (hR_mon m₂).ne_zero]
    exact hdiff_mon.sub_of_left (hdiff_deg ▸ hdeg_lt₂)
  have hP_mon : P.Monic :=
    (Function.Injective.monic_map_iff (RingHom.injective_int (Int.castRingHom ℝ))).mpr hP_real_mon
  have hP_deg : 1 ≤ P.natDegree := by
    have hdeg_eq : (P.map (Int.castRingHom ℝ)).natDegree = P.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)) P
    have hpos : 0 < (P.map (Int.castRingHom ℝ)).natDegree := by
      rw [hP_map]
      have hdiff_deg : (R m₂ - R m₁).degree = ((R m₂).natDegree : WithBot ℕ) := by
        rw [degree_sub_eq_left_of_degree_lt (degree_lt_degree hdeg_lt₁),
          degree_eq_natDegree (hR_mon m₂).ne_zero]
      have hfull_deg : (R m₂ - R m₁ - ∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)).degree =
          ((R m₂).natDegree : WithBot ℕ) := by
        rw [degree_sub_eq_left_of_degree_lt (hdiff_deg ▸ hdeg_lt₂), hdiff_deg]
      have hnat : (R m₂ - R m₁ - ∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)).natDegree =
          (R m₂).natDegree := natDegree_eq_of_degree_eq_some hfull_deg
      rw [hnat, hR_deg m₂]
      omega
    omega
  have hX_le : ∀ j : Fin k₁,
      weightedSupNorm (fun _ ↦ 1) K (X ^ (j : ℕ)) ≤ (max 1 M) ^ (j : ℕ) := fun j ↦ by
    refine weightedSupNorm_le (pow_nonneg (by positivity) _) fun x hx ↦ ?_
    have h1 := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const X hx
    have hxM : |x| ≤ max 1 M := by
      simpa [M] using h1.trans (le_max_right 1 M)
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hxM j.val
  have hsum_norm : weightedSupNorm (fun _ ↦ 1) K (∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)) ≤
      (1 / (q : ℝ)) * S_M := by
    refine (weightedSupNorm_one_finset_sum_le hK _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← smul_eq_C_mul, weightedSupNorm_smul]
    exact mul_le_mul (hδ j).le (hX_le j) (weightedSupNorm_nonneg _ _ _) (by positivity)
  have hP_small : P ∈ smallIntPolys K := by
    rw [mem_smallIntPolys_iff, hP_map]
    refine (weightedSupNorm_one_sub_le hK _ _).trans_lt ?_
    have hdiff_le := weightedSupNorm_one_sub_le hK (R m₂) (R m₁)
    linarith [hR_norm m₁, hR_norm m₂, hsum_norm, hq_bound]
  exact ⟨P, hP_mon, hP_deg, hP_small⟩

private lemma exists_poly_approx_alpha_real {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {r₀ : ℝ} (hr₀ : r₀ ∉ K) (c : ℝ) (hc : 0 < c) :
    ∃ F : ℝ[X], weightedSupNorm (fun _ ↦ 1) K F < 1 / 8 ∧ F.eval r₀ = c := by
  let S : Set ℝ := K ∪ {r₀}
  have hS_closed : IsClosed S := hK.isClosed.union isClosed_singleton
  let φ : S → ℝ := fun x ↦ if (x : ℝ) = r₀ then 1 else 0
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hx : (x : ℝ) = r₀
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl r₀ hr₀
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hy_not : (y : ℝ) ∉ K := hball (by simpa [Subtype.dist_eq, hx] using hy)
      have hy_eq : (y : ℝ) = r₀ := by
        rcases y.property with hyK | hyr
        · exact False.elim (hy_not hyK)
        · exact mem_singleton_iff.mp hyr
      simpa [φ, hx, hy_eq] using hε
    · refine ⟨|(x : ℝ) - r₀|, abs_pos.mpr (sub_ne_zero.mpr hx), fun y hy ↦ ?_⟩
      have hy_ne : (y : ℝ) ≠ r₀ := by
        intro heq
        have hd : dist y x < |(x : ℝ) - r₀| := hy
        rw [Subtype.dist_eq, Real.dist_eq, heq, abs_sub_comm] at hd
        exact lt_irrefl _ hd
      simpa [φ, hx, hy_ne] using hε
  let M : ℝ := weightedSupNorm (fun _ ↦ 1) K X
  let R : ℝ := max (max 1 M) |r₀| + 1
  have hR_pos : 0 < R := by positivity
  have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hxM : |x| ≤ M := by
      simpa [M] using le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const X hx
    have hxR : |x| ≤ R :=
      hxM.trans (le_trans (le_max_right 1 M) (le_trans (le_max_left _ _) (by linarith)))
    exact abs_le.mp hxR
  have hr₀_mem : r₀ ∈ Set.Icc (-R) R := by
    have : |r₀| ≤ R := le_trans (le_max_right _ _) (by linarith)
    exact abs_le.mp this
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq hS_closed ⟨φ, hφ_cont⟩
  have hΦ_r₀ : Φ r₀ = 1 := by
    have := congrArg (fun f : C(S, ℝ) ↦ f ⟨r₀, Set.mem_union_right K (mem_singleton r₀)⟩) hΦ
    simpa [φ] using this
  have hΦ_K : ∀ x ∈ K, Φ x = 0 := fun x hx ↦ by
    have hx_ne : x ≠ r₀ := fun heq ↦ hr₀ (heq ▸ hx)
    have := congrArg (fun f : C(S, ℝ) ↦ f ⟨x, Set.mem_union_left {r₀} hx⟩) hΦ
    simpa [φ, hx_ne] using this
  let ε : ℝ := min (1 / 2) (1 / (16 * c))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨G, hG⟩ :=
    exists_polynomial_near_of_continuousOn (-R) R Φ Φ.continuous.continuousOn ε hε_pos
  have hGr₀ : 1 / 2 < G.eval r₀ := by
    have h1 := hG r₀ hr₀_mem
    rw [hΦ_r₀, abs_lt] at h1
    linarith [min_le_left (1 / 2) (1 / (16 * c))]
  have hGK : ∀ x ∈ K, |G.eval x| < 1 / (16 * c) := fun x hx ↦ by
    have h1 := hG x (hK_sub hx)
    rw [hΦ_K x hx, sub_zero] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  let F : ℝ[X] := C (c / G.eval r₀) * G
  refine ⟨F, ?_, ?_⟩
  · obtain ⟨x_max, hx_max, heq_max⟩ := exists_mem_weightedSupNorm_eq hK hne continuousOn_const F
    rw [heq_max]
    have hGx := hGK x_max hx_max
    have hpos : 0 < G.eval r₀ := by linarith
    have hev : |(1 : ℝ) * F.eval x_max| = c / G.eval r₀ * |G.eval x_max| := by
      simp [F, abs_mul, abs_div, abs_of_pos hc, abs_of_pos hpos]
    rw [hev]
    calc c / G.eval r₀ * |G.eval x_max|
        ≤ c / (1 / 2) * |G.eval x_max| := by gcongr
      _ < c / (1 / 2) * (1 / (16 * c)) := mul_lt_mul_of_pos_left hGx (by positivity)
      _ = 1 / 8 := by
          field_simp [hc.ne']
          norm_num
  · have hpos : G.eval r₀ ≠ 0 := by linarith
    simp [F, div_mul_cancel₀ _ hpos]

private lemma exists_poly_approx_alpha_complex {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {α : ℂ} (hα : α.im ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ F : ℝ[X], weightedSupNorm (fun _ ↦ 1) K F < 1 / 8 ∧ Polynomial.aeval α F = (c : ℂ) := by
  let u : ℝ[X] := X ^ 2 - C (2 * α.re) * X + C (Complex.normSq α)
  have hu_pos : ∀ x : ℝ, 0 < u.eval x := fun x ↦ by
    have hev : u.eval x = (x - α.re) ^ 2 + α.im ^ 2 := by
      simp only [u, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, Complex.normSq_apply]
      ring
    rw [hev]
    have him_pos : 0 < α.im ^ 2 := sq_pos_of_ne_zero hα
    linarith [sq_nonneg (x - α.re)]
  have hu_root : Polynomial.aeval α u = 0 := by
    simp only [u, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
    apply Complex.ext
    · simp [Complex.normSq_apply, sq]
      ring
    · simp [sq, Complex.mul_im]
      ring
  let U : ℝ := weightedSupNorm (fun _ ↦ 1) K u
  have hU_pos : 0 < U := by
    have h1 :=
      le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const u hne.some_mem
    have h2 : 0 < |(1 : ℝ) * u.eval hne.some| := by
      simpa [abs_of_pos (hu_pos hne.some)] using hu_pos hne.some
    exact lt_of_lt_of_le h2 h1
  let M : ℝ := weightedSupNorm (fun _ ↦ 1) K X
  let R : ℝ := max 1 M
  have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hxM : |x| ≤ M := by
      simpa [M] using le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const X hx
    exact abs_le.mp (hxM.trans (le_max_right 1 M))
  have hinv_cont : Continuous (fun x : ℝ ↦ (u.eval x)⁻¹) :=
    u.continuous.inv₀ fun x ↦ (hu_pos x).ne'
  let ε : ℝ := 1 / (8 * c * U)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨W, hW⟩ := exists_polynomial_near_of_continuousOn (-R) R (fun x : ℝ ↦ (u.eval x)⁻¹)
    hinv_cont.continuousOn ε hε_pos
  let F : ℝ[X] := C c * (1 - u * W)
  refine ⟨F, ?_, ?_⟩
  · obtain ⟨x_max, hx_max, heq_max⟩ := exists_mem_weightedSupNorm_eq hK hne continuousOn_const F
    rw [heq_max]
    have hux : 0 < u.eval x_max := hu_pos x_max
    have hux_le : u.eval x_max ≤ U := by
      have := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const u hx_max
      simpa [U, abs_of_pos hux] using this
    have hWx := hW x_max (hK_sub hx_max)
    have hdiff :
        |(1 : ℝ) * F.eval x_max| = c * u.eval x_max * |W.eval x_max - (u.eval x_max)⁻¹| := by
      have h1 : F.eval x_max = c * u.eval x_max * ((u.eval x_max)⁻¹ - W.eval x_max) := by
        simp only [F, eval_mul, eval_C, eval_sub, eval_one]
        field_simp [hux.ne']
      rw [one_mul, h1, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hux, abs_sub_comm]
    rw [hdiff]
    calc c * u.eval x_max * |W.eval x_max - (u.eval x_max)⁻¹|
        ≤ c * U * |W.eval x_max - (u.eval x_max)⁻¹| := by gcongr
      _ < c * U * ε := mul_lt_mul_of_pos_left hWx (by positivity)
      _ = 1 / 8 := by
          simp only [ε]
          field_simp [hc.ne', hU_pos.ne']
  · simp [F, hu_root]

/-- **Ferguson's algebraic kernel theorem**: on any compact set `K : Set ℝ` with
`Real.transfiniteDiameter K < 1`, the small-polynomial zero kernel equals the algebraic kernel of
conjugate-closed algebraic integers: `algebraicKernel K = conjugateClosedIntegers K`. -/
theorem ferguson_algebraicKernel_eq_conjugateClosedIntegers {K : Set ℝ} (hK : IsCompact K)
    (hd : Real.transfiniteDiameter K < 1) :
    algebraicKernel K = conjugateClosedIntegers K := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  refine Set.Subset.antisymm ?_ (conjugateClosedIntegers_subset_algebraicKernel hK)
  intro x₀ hx₀
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact False.elim hx₀.1
  obtain ⟨P₀, hP₀_mon, _, hP₀_mem⟩ :=
    exists_monic_mem_smallIntPolys_of_transfiniteDiameter_lt_one hK hd
  have hx₀_P₀ : Polynomial.aeval x₀ P₀ = 0 := hx₀.2 P₀ hP₀_mem
  have hx₀_int : IsIntegral ℤ x₀ := ⟨P₀, hP₀_mon, hx₀_P₀⟩
  refine ⟨hx₀.1, hx₀_int, fun α hα ↦ ?_⟩
  by_contra hnot
  obtain ⟨r, hr_pos, hr_lt, k₀, _, hcheb⟩ := exists_chebyshev_geom_bound hK hd
  let T : ℕ → ℝ[X] := fun k ↦ weightedChebyshev (fun _ ↦ 1) K k
  have hT_mon : ∀ k : ℕ, (T k).Monic := fun k ↦ weightedChebyshev_monic _ _ k
  have hT_deg : ∀ k : ℕ, (T k).natDegree = k := fun k ↦ weightedChebyshev_natDegree _ _ k
  have hT_norm : ∀ k : ℕ, k₀ ≤ k → weightedSupNorm (fun _ ↦ 1) K (T k) < r ^ k := fun k hk ↦ by
    rw [weightedSupNorm_weightedChebyshev hK continuousOn_const k]
    exact hcheb k hk
  let u : ℝ[X] :=
    if α.im = 0 then X - C α.re else X ^ 2 - C (2 * α.re) * X + C (Complex.normSq α)
  have hu_mon : u.Monic := by
    by_cases him : α.im = 0
    · simp [u, him, monic_X_sub_C]
    · simp only [u, him, ↓reduceIte]
      have hdeg_lt : ((-C (2 * α.re) * X + C (Complex.normSq α)) : ℝ[X]).degree <
          ((X ^ 2 : ℝ[X]).degree) := by
        rw [degree_X_pow]
        refine (degree_add_le _ _).trans_lt ?_
        have h1 : (-C (2 * α.re) * X : ℝ[X]).degree ≤ 1 := by
          rw [neg_mul, degree_neg]
          refine (degree_mul_le _ _).trans ?_
          simpa using add_le_add (degree_C_le (a := 2 * α.re)) (degree_X_le (R := ℝ))
        have h2 : (C (Complex.normSq α) : ℝ[X]).degree ≤ 0 := degree_C_le
        exact max_lt (h1.trans_lt (by norm_num)) (h2.trans_lt (by norm_num))
      have heq : X ^ 2 - C (2 * α.re) * X + C (Complex.normSq α) =
          X ^ 2 + (-C (2 * α.re) * X + C (Complex.normSq α)) := by ring
      rw [heq]
      exact (monic_X_pow 2).add_of_left hdeg_lt
  have hu_root : Polynomial.aeval α u = 0 := by
    by_cases him : α.im = 0
    · have hα_eq : (α.re : ℂ) = α := Complex.ext rfl him.symm
      simp [u, him, hα_eq]
    · simp only [u, him, ↓reduceIte, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
      apply Complex.ext
      · simp [Complex.normSq_apply, sq]
        ring
      · simp [sq, Complex.mul_im]
        ring
  let d : ℕ := u.natDegree
  let U : ℝ := weightedSupNorm (fun _ ↦ 1) K u
  have hU_nn : 0 ≤ U := weightedSupNorm_nonneg _ _ _
  have hlim0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * U * (r ^ m / (1 - r))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).div_const (1 - r)
    simpa using h1.const_mul ((1 / 2 : ℝ) * U)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let k₁ : ℕ := max k₀ N₀ + d
  have hgeom_lt : (1 / 2 : ℝ) * U * (r ^ (k₁ - d) / (1 - r)) < 1 / 8 :=
    hN₀ (k₁ - d) (by omega)
  let V : ℕ → ℝ[X] := fun k ↦ u * T (k - d)
  have hV_mon : ∀ k : ℕ, k₁ ≤ k → (V k).Monic := fun k _ ↦ hu_mon.mul (hT_mon (k - d))
  have hV_deg : ∀ k : ℕ, k₁ ≤ k → (V k).natDegree = k := fun k hk ↦ by
    dsimp [V]
    rw [natDegree_mul' (by simp [hu_mon.leadingCoeff, (hT_mon (k - d)).leadingCoeff]), hT_deg]
    change d + (k - d) = k
    omega
  have hV_root : ∀ k : ℕ, Polynomial.aeval α (V k) = 0 := fun k ↦ by simp [V, hu_root]
  have hV_norm : ∀ k : ℕ, k₁ ≤ k → weightedSupNorm (fun _ ↦ 1) K (V k) ≤ U * r ^ (k - d) :=
    fun k hk ↦ by
      have hk' : k₀ ≤ k - d := by omega
      exact (weightedSupNorm_one_mul_le hK u (T (k - d))).trans
        (mul_le_mul_of_nonneg_left (hT_norm (k - d) hk').le hU_nn)
  let M : ℝ := weightedSupNorm (fun _ ↦ 1) K X
  let S_M : ℝ := ∑ j : Fin k₁, (max 1 M) ^ (j : ℕ)
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (4 * S_M)
  let q : ℕ := max q₀ 1
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq_bound : (1 / (q : ℝ)) * S_M < 1 / 4 := by
    have h1 : 4 * S_M < (q : ℝ) := lt_of_lt_of_le hq₀ (Nat.cast_le.mpr (le_max_left _ _))
    have hq_r : (0 : ℝ) < q := by positivity
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ hq_r (by norm_num : (0 : ℝ) < 4)]
    linarith
  let S_α : ℝ := ∑ j : Fin k₁, ‖α‖ ^ (j : ℕ)
  let B : ℝ := (1 / (q : ℝ)) * S_α + 1
  have hB_pos : 0 < B := by positivity
  have hB_gt : (1 / (q : ℝ)) * S_α < B := by linarith
  have hF_step : ∀ m : Fin (q ^ k₁ + 1), ∃ F : ℝ[X],
      weightedSupNorm (fun _ ↦ 1) K F < 1 / 8 ∧
      Polynomial.aeval α F = (((m.val : ℝ) + 1) * B : ℂ) := by
    intro m
    let c : ℝ := ((m.val : ℝ) + 1) * B
    have hc : 0 < c := by positivity
    by_cases him : α.im = 0
    · have hr₀_not : α.re ∉ K := fun hy ↦ hnot ⟨α.re, hy, Complex.ext rfl him.symm⟩
      obtain ⟨F, hF_norm, hF_eval⟩ := exists_poly_approx_alpha_real hK hne hr₀_not c hc
      refine ⟨F, hF_norm, ?_⟩
      have hα_eq : α = (α.re : ℂ) := Complex.ext rfl him
      rw [hα_eq]
      have haev : Polynomial.aeval (α.re : ℂ) F = ((F.eval α.re : ℝ) : ℂ) := by
        rw [aeval_def]
        exact (Polynomial.hom_eval₂ F (RingHom.id ℝ) Complex.ofRealHom α.re).symm
      rw [haev, hF_eval]
      dsimp [c]
      push_cast
      rfl
    · obtain ⟨F, hF_norm, hF_eval⟩ := exists_poly_approx_alpha_complex hK hne him c hc
      exact ⟨F, hF_norm, by simpa [c] using hF_eval⟩
  choose F hF_norm hF_eval using hF_step
  have hR_step : ∀ m : Fin (q ^ k₁ + 1), ∃ R : ℝ[X],
      (∀ k : ℕ, k₁ ≤ k → ∃ z : ℤ, R.coeff k = z) ∧
      Polynomial.aeval α R = (((m.val : ℝ) + 1) * B : ℂ) ∧
      weightedSupNorm (fun _ ↦ 1) K R < 1 / 4 := by
    intro m
    let d_m : ℕ := (F m).natDegree + 1
    have hFm_int : ∀ k : ℕ, k₁ + d_m ≤ k → ∃ z : ℤ, (F m).coeff k = z := fun k hk ↦
      ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
    obtain ⟨R, δ, hδ, hR_int, _, hR_sub⟩ := round_descent V hV_mon hV_deg d_m (F m) hFm_int
    have hR_alpha : Polynomial.aeval α R = (((m.val : ℝ) + 1) * B : ℂ) := by
      rw [hR_sub, map_sub, map_sum]
      have hsum0 : ∑ k ∈ Finset.Ico k₁ (k₁ + d_m),
          Polynomial.aeval α (C (δ k) * V k) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hV_root k]
      rw [hsum0, sub_zero, hF_eval m]
    have hR_norm : weightedSupNorm (fun _ ↦ 1) K R < 1 / 4 := by
      have hterm : ∀ k ∈ Finset.Ico k₁ (k₁ + d_m),
          weightedSupNorm (fun _ ↦ 1) K (C (δ k) * V k) ≤ (1 / 2) * (U * r ^ (k - d)) :=
        fun k hk ↦ by
          have hk_ge : k₁ ≤ k := (Finset.mem_Ico.mp hk).1
          rw [← smul_eq_C_mul, weightedSupNorm_smul]
          exact mul_le_mul (hδ k) (hV_norm k hk_ge) (weightedSupNorm_nonneg _ _ _) (by norm_num)
      have hsum_le :
          ∑ k ∈ Finset.Ico k₁ (k₁ + d_m), weightedSupNorm (fun _ ↦ 1) K (C (δ k) * V k) ≤
            (1 / 2) * U * (r ^ (k₁ - d) / (1 - r)) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        have hrew : ∑ k ∈ Finset.Ico k₁ (k₁ + d_m), (1 / 2 : ℝ) * (U * r ^ (k - d)) =
            (1 / 2) * U * ∑ m ∈ Finset.Ico (k₁ - d) (k₁ - d + d_m), r ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ ↦ k - d)
            (fun k hk ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hk; omega))
            (fun k₁' hk₁' k₂' hk₂' h ↦ by
              have := Finset.mem_Ico.mp hk₁'
              have := Finset.mem_Ico.mp hk₂'
              omega)
            (fun m hm ↦ ⟨m + d, Finset.mem_Ico.mpr
              (by have := Finset.mem_Ico.mp hm; omega), by omega⟩)
            (fun k _ ↦ by ring)
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (geom_Ico_sum_le hr_pos.le hr_lt (by omega))
          (by positivity)
      rw [hR_sub]
      refine (weightedSupNorm_one_sub_le hK _ _).trans_lt ?_
      have hs := (weightedSupNorm_one_finset_sum_le hK _ _).trans hsum_le
      linarith [hF_norm m, hgeom_lt]
    exact ⟨R, hR_int, hR_alpha, hR_norm⟩
  choose R hR_int hR_alpha hR_norm using hR_step
  obtain ⟨m₁, m₂, P, δ, hm₁₂, hδ, hP_map⟩ := pigeonhole_intPoly hq_pos R hR_int
  have hX_le : ∀ j : Fin k₁,
      weightedSupNorm (fun _ ↦ 1) K (X ^ (j : ℕ)) ≤ (max 1 M) ^ (j : ℕ) := fun j ↦ by
    refine weightedSupNorm_le (pow_nonneg (by positivity) _) fun x hx ↦ ?_
    have h1 := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const X hx
    have hxM : |x| ≤ max 1 M := by simpa [M] using h1.trans (le_max_right 1 M)
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hxM j.val
  have hsum_norm : weightedSupNorm (fun _ ↦ 1) K (∑ j : Fin k₁, C (δ j) * X ^ (j : ℕ)) ≤
      (1 / (q : ℝ)) * S_M := by
    refine (weightedSupNorm_one_finset_sum_le hK _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← smul_eq_C_mul, weightedSupNorm_smul]
    exact mul_le_mul (hδ j).le (hX_le j) (weightedSupNorm_nonneg _ _ _) (by positivity)
  have hP_small : P ∈ smallIntPolys K := by
    rw [mem_smallIntPolys_iff, hP_map]
    refine (weightedSupNorm_one_sub_le hK _ _).trans_lt ?_
    have hdiff_le := weightedSupNorm_one_sub_le hK (R m₂) (R m₁)
    linarith [hR_norm m₁, hR_norm m₂, hsum_norm, hq_bound]
  have hP_alpha_ne : Polynomial.aeval α P ≠ 0 := by
    have hreal_cast : Polynomial.aeval α (P.map (Int.castRingHom ℝ)) = Polynomial.aeval α P := by
      rw [aeval_def, aeval_def, eval₂_map]
      congr 1
    have haev_eq : Polynomial.aeval α P =
        (((((m₂.val : ℝ) + 1) * B : ℂ) - (((m₁.val : ℝ) + 1) * B : ℂ))) -
          ∑ j : Fin k₁, (δ j : ℂ) * α ^ (j : ℕ) := by
      rw [← hreal_cast, hP_map, map_sub, map_sub, hR_alpha m₂, hR_alpha m₁, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [aeval_C]
    have hdiff_norm :
        ‖((((m₂.val : ℝ) + 1) * B : ℂ) - (((m₁.val : ℝ) + 1) * B : ℂ))‖ =
          ((m₂.val : ℝ) - (m₁.val : ℝ)) * B := by
      have heq : ((((m₂.val : ℝ) + 1) * B : ℂ) - (((m₁.val : ℝ) + 1) * B : ℂ)) =
          ((((m₂.val : ℝ) - (m₁.val : ℝ)) * B : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      have hm_le : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hm₁₂
      nlinarith [hB_pos]
    have hsum_norm_c : ‖∑ j : Fin k₁, (δ j : ℂ) * α ^ (j : ℕ)‖ ≤ (1 / (q : ℝ)) * S_α := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_mul_of_nonneg_right (hδ j).le (pow_nonneg (norm_nonneg _) _)
    have hm_diff_ge : (1 : ℝ) ≤ (m₂.val : ℝ) - (m₁.val : ℝ) := by
      have hm_nat : m₁.val + 1 ≤ m₂.val := hm₁₂
      have : (m₁.val : ℝ) + 1 ≤ (m₂.val : ℝ) := by exact_mod_cast hm_nat
      linarith
    have hnorm_pos : 0 < ‖Polynomial.aeval α P‖ := by
      rw [haev_eq]
      have htri' :
          ‖((((m₂.val : ℝ) + 1) * B : ℂ) - (((m₁.val : ℝ) + 1) * B : ℂ))‖ -
            ‖∑ j : Fin k₁, (δ j : ℂ) * α ^ (j : ℕ)‖ ≤
          ‖((((m₂.val : ℝ) + 1) * B : ℂ) - (((m₁.val : ℝ) + 1) * B : ℂ)) -
            ∑ j : Fin k₁, (δ j : ℂ) * α ^ (j : ℕ)‖ := by
        have := norm_sub_le
          (((((m₂.val : ℝ) + 1) * B : ℂ) - (((m₁.val : ℝ) + 1) * B : ℂ)) -
            ∑ j : Fin k₁, (δ j : ℂ) * α ^ (j : ℕ))
          (-(∑ j : Fin k₁, (δ j : ℂ) * α ^ (j : ℕ)))
        simpa [sub_neg_eq_add] using this
      nlinarith [hdiff_norm, hsum_norm_c, hm_diff_ge, hB_gt]
    exact norm_pos_iff.mp hnorm_pos
  let Q : ℤ[X] := minpoly ℤ x₀
  have hQ_mon : Q.Monic := minpoly.monic hx₀_int
  have hQ_rat : Q.map (algebraMap ℤ ℚ) = minpoly ℚ x₀ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx₀_int).symm
  have hx₀_rat : IsIntegral ℚ x₀ := hx₀_int.tower_top
  have hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    have hcast_q : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
    rw [hcast_q, hQ_rat]
    exact minpoly.irreducible hx₀_rat
  have hx₀_Q : Polynomial.aeval (x₀ : ℂ) Q = 0 := by
    have h0 := congrArg (algebraMap ℝ ℂ) (minpoly.aeval ℤ x₀)
    have hcast : (algebraMap ℝ ℂ) (Polynomial.aeval x₀ Q) = Polynomial.aeval (x₀ : ℂ) Q := by
      rw [aeval_def, aeval_def]
      change (algebraMap ℝ ℂ) (Q.eval₂ (Int.castRingHom ℝ) x₀) =
        Q.eval₂ (Int.castRingHom ℂ) (x₀ : ℂ)
      rw [Polynomial.hom_eval₂ Q (Int.castRingHom ℝ) (algebraMap ℝ ℂ) x₀,
        RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
      rfl
    rw [← hcast, h0, map_zero]
  have hx₀_P : Polynomial.aeval (x₀ : ℂ) P = 0 := by
    have h0 := congrArg (algebraMap ℝ ℂ) (hx₀.2 P hP_small)
    have hcast : (algebraMap ℝ ℂ) (Polynomial.aeval x₀ P) = Polynomial.aeval (x₀ : ℂ) P := by
      rw [aeval_def, aeval_def]
      change (algebraMap ℝ ℂ) (P.eval₂ (Int.castRingHom ℝ) x₀) =
        P.eval₂ (Int.castRingHom ℂ) (x₀ : ℂ)
      rw [Polynomial.hom_eval₂ P (Int.castRingHom ℝ) (algebraMap ℝ ℂ) x₀,
        RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
      rfl
    rw [← hcast, h0, map_zero]
  have hQ_alpha : Polynomial.aeval α Q = 0 := by
    rw [← hQ_rat, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at hα
    simpa [aeval_def] using hα
  exact hP_alpha_ne
    ((dvd_of_irreducible_of_aeval_eq_zero hQ_mon hQ_irr hx₀_Q hx₀_P).2 α hQ_alpha)

/-- When `Real.transfiniteDiameter K < 1` on compact `K : Set ℝ`, the small-polynomial zero
kernel `algebraicKernel K` is finite. -/
theorem finite_algebraicKernel_of_transfiniteDiameter_lt_one {K : Set ℝ} (hK : IsCompact K)
    (hd : Real.transfiniteDiameter K < 1) : (algebraicKernel K).Finite := by
  obtain ⟨P₀, hP₀_mon, _, hP₀_mem⟩ :=
    exists_monic_mem_smallIntPolys_of_transfiniteDiameter_lt_one hK hd
  have hP₀_ne : P₀.map (Int.castRingHom ℝ) ≠ 0 := (hP₀_mon.map (Int.castRingHom ℝ)).ne_zero
  have hsub : algebraicKernel K ⊆ (P₀.map (Int.castRingHom ℝ)).roots.toFinset := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP₀_ne]
    simpa [aeval_def, eval₂_eq_eval_map] using hx.2 P₀ hP₀_mem
  exact (P₀.map (Int.castRingHom ℝ)).roots.toFinset.finite_toSet.subset hsub

/-- When `Real.transfiniteDiameter K < 1` on compact `K : Set ℝ`, the algebraic kernel
`conjugateClosedIntegers K` is finite. -/
theorem finite_conjugateClosedIntegers_of_transfiniteDiameter_lt_one {K : Set ℝ}
    (hK : IsCompact K) (hd : Real.transfiniteDiameter K < 1) :
    (conjugateClosedIntegers K).Finite := by
  rw [← ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd]
  exact finite_algebraicKernel_of_transfiniteDiameter_lt_one hK hd

/-- When `Real.transfiniteDiameter K < 1` on compact `K : Set ℝ`, every continuous function
vanishing on `conjugateClosedIntegers K` can be uniformly approximated on `K` by `ℤ[X]`. -/
theorem exists_intPoly_near_of_vanish_conjugateClosedIntegers {K : Set ℝ} (hK : IsCompact K)
    (hd : Real.transfiniteDiameter K < 1) {f : ℝ → ℝ} (hf : ContinuousOn f K)
    (hf0 : ∀ x ∈ conjugateClosedIntegers K, f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℤ[X], ∀ x ∈ K, |Polynomial.aeval x P - f x| < ε :=
  exists_intPoly_near_of_vanish_algebraicKernel hK hf
    (fun x hx ↦ hf0 x ((ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd) ▸ hx)) hε

/-- Sequence form of uniform approximation on `conjugateClosedIntegers K` when `d(K) < 1`. -/
theorem exists_intPoly_tendsto_of_vanish_conjugateClosedIntegers {K : Set ℝ} (hK : IsCompact K)
    (hd : Real.transfiniteDiameter K < 1) {f : ℝ → ℝ} (hf : ContinuousOn f K)
    (hf0 : ∀ x ∈ conjugateClosedIntegers K, f x = 0) :
    ∃ P : ℕ → ℤ[X],
      TendstoUniformlyOn (fun n x ↦ Polynomial.aeval x (P n)) f atTop K :=
  exists_intPoly_tendsto_of_vanish_algebraicKernel hK hf
    (fun x hx ↦ hf0 x ((ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd) ▸ hx))

/-- Bundled continuous-map closure form of Ferguson's theorem for functions vanishing on
`conjugateClosedIntegers K`. -/
theorem mem_closure_intPolys_of_vanish_conjugateClosedIntegers {K : Set ℝ} (hK : IsCompact K)
    (hd : Real.transfiniteDiameter K < 1) (f : C(K, ℝ))
    (hf0 : ∀ x : K, (x : ℝ) ∈ conjugateClosedIntegers K → f x = 0) :
    f ∈ closure (intPolyFunctions K : Set C(K, ℝ)) :=
  mem_closure_intPolys_of_vanish_algebraicKernel hK f
    (fun x hx ↦ hf0 x ((ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd) ▸ hx))

end FergusonTheorem

/-! ### 2. Interpolation Characterization and Concrete Witnesses -/

section InterpolationAndWitnesses

/-- If `f` agrees with an integer polynomial `P₀` on `algebraicKernel K`, then `f` is uniformly
approximable on `K` by a sequence of integer polynomials. -/
theorem exists_intPoly_tendsto_of_eqOn_algebraicKernel {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : ContinuousOn f K) {P₀ : ℤ[X]}
    (heq : Set.EqOn f (fun x ↦ Polynomial.aeval x P₀) (algebraicKernel K)) :
    ∃ P : ℕ → ℤ[X],
      TendstoUniformlyOn (fun n x ↦ Polynomial.aeval x (P n)) f atTop K := by
  have hP₀_cont : Continuous (fun x : ℝ ↦ Polynomial.aeval x P₀) := by
    simpa [aeval_def, eval₂_eq_eval_map] using (P₀.map (Int.castRingHom ℝ)).continuous
  have hg_cont : ContinuousOn (fun x ↦ f x - Polynomial.aeval x P₀) K :=
    hf.sub hP₀_cont.continuousOn
  have hg0 : ∀ x ∈ algebraicKernel K, f x - Polynomial.aeval x P₀ = 0 := fun x hx ↦
    sub_eq_zero.mpr (heq hx)
  obtain ⟨Q, hQ⟩ := exists_intPoly_tendsto_of_vanish_algebraicKernel hK hg_cont hg0
  refine ⟨fun n ↦ P₀ + Q n, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hQ ⊢
  intro ε hε
  filter_upwards [hQ ε hε] with n hn x hx
  have h := hn x hx
  rw [Real.dist_eq] at h ⊢
  calc |f x - Polynomial.aeval x (P₀ + Q n)|
      = |(f x - Polynomial.aeval x P₀) - Polynomial.aeval x (Q n)| := by
        rw [map_add]
        ring_nf
    _ < ε := h

/-- **Interpolation characterization of uniform integer polynomial approximation**: for compact
`K : Set ℝ` with `Real.transfiniteDiameter K < 1`, a continuous function `f` on `K` is uniformly
approximable by `ℤ[X]` if and only if there exists `P ∈ ℤ[X]` agreeing with `f` on
`conjugateClosedIntegers K`. -/
theorem exists_intPoly_near_iff_exists_eqOn_conjugateClosedIntegers {K : Set ℝ}
    (hK : IsCompact K) (hd : Real.transfiniteDiameter K < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) :
    (∀ ε : ℝ, 0 < ε → ∃ P : ℤ[X], ∀ x ∈ K, |Polynomial.aeval x P - f x| < ε) ↔
      ∃ P : ℤ[X], Set.EqOn f (fun x ↦ Polynomial.aeval x P) (conjugateClosedIntegers K) := by
  constructor
  · intro happrox
    obtain ⟨P, hP⟩ := happrox (1 / 2) (by norm_num)
    refine ⟨P, fun x hx ↦ ?_⟩
    have hx_alg : x ∈ algebraicKernel K :=
      (ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd).symm ▸ hx
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    obtain ⟨Q, hQ⟩ := happrox (min δ (1 / 2)) (lt_min hδ (by norm_num))
    have hQP_small : Q - P ∈ smallIntPolys K := by
      rw [mem_smallIntPolys_iff_forall_abs_eval_lt hK]
      intro y hy
      have h1 := lt_of_lt_of_le (hQ y hy) (min_le_right δ (1 / 2))
      have h2 := hP y hy
      rw [map_sub]
      calc |Polynomial.aeval y Q - Polynomial.aeval y P|
          ≤ |Polynomial.aeval y Q - f y| + |f y - Polynomial.aeval y P| := abs_sub_le _ _ _
        _ < 1 / 2 + 1 / 2 := by
            rw [abs_sub_comm (f y)]
            exact add_lt_add h1 h2
        _ = 1 := by norm_num
    have hQP_zero : Polynomial.aeval x (Q - P) = 0 := hx_alg.2 (Q - P) hQP_small
    have hQP_eq : Polynomial.aeval x Q = Polynomial.aeval x P := by
      rw [map_sub, sub_eq_zero] at hQP_zero
      exact hQP_zero
    have h1 := lt_of_lt_of_le (hQ x hx_alg.1) (min_le_left δ (1 / 2))
    rw [hQP_eq] at h1
    rw [Real.dist_eq, abs_sub_comm]
    exact h1.le
  · rintro ⟨P₀, heq⟩ ε hε
    have heq' : Set.EqOn f (fun x ↦ Polynomial.aeval x P₀) (algebraicKernel K) := by
      rw [ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd]
      exact heq
    obtain ⟨P, hP⟩ := exists_intPoly_tendsto_of_eqOn_algebraicKernel hK hf heq'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hP ε hε)
    refine ⟨P N, fun x hx ↦ ?_⟩
    have h1 := hN N le_rfl x hx
    rwa [Real.dist_eq, abs_sub_comm] at h1

/-- Sequence form of the interpolation characterization when `Real.transfiniteDiameter K < 1`. -/
theorem exists_intPoly_tendsto_iff_exists_eqOn_conjugateClosedIntegers {K : Set ℝ}
    (hK : IsCompact K) (hd : Real.transfiniteDiameter K < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) :
    (∃ P : ℕ → ℤ[X], TendstoUniformlyOn (fun n x ↦ Polynomial.aeval x (P n)) f atTop K) ↔
      ∃ P : ℤ[X], Set.EqOn f (fun x ↦ Polynomial.aeval x P) (conjugateClosedIntegers K) := by
  constructor
  · rintro ⟨P, hP⟩
    rw [← exists_intPoly_near_iff_exists_eqOn_conjugateClosedIntegers hK hd hf]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hP ε hε)
    refine ⟨P N, fun x hx ↦ ?_⟩
    have h1 := hN N le_rfl x hx
    rwa [Real.dist_eq, abs_sub_comm] at h1
  · rintro ⟨P₀, heq⟩
    have heq' : Set.EqOn f (fun x ↦ Polynomial.aeval x P₀) (algebraicKernel K) := by
      rw [ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd]
      exact heq
    exact exists_intPoly_tendsto_of_eqOn_algebraicKernel hK hf heq'

/-- Bundled continuous-map closure form for functions agreeing with an integer polynomial on
`algebraicKernel K`. -/
theorem mem_closure_intPolys_of_eqOn_algebraicKernel {K : Set ℝ} (hK : IsCompact K)
    (f : C(K, ℝ)) {P₀ : ℤ[X]}
    (heq : ∀ x : K, (x : ℝ) ∈ algebraicKernel K → f x = Polynomial.aeval (x : ℝ) P₀) :
    f ∈ closure (intPolyFunctions K : Set C(K, ℝ)) := by
  classical
  rw [mem_closure_intPolyFunctions_iff_forall_near hK]
  let extf : ℝ → ℝ := fun x ↦ if h : x ∈ K then f ⟨x, h⟩ else 0
  have hextf : ContinuousOn extf K :=
    continuousOn_iff_continuous_domRestrict.mpr
      (f.continuous.congr fun x ↦ by simp [Set.domRestrict_apply, extf, x.property])
  have hext_eq : Set.EqOn extf (fun x ↦ Polynomial.aeval x P₀) (algebraicKernel K) := by
    intro x hx
    have hxK : x ∈ K := algebraicKernel_subset K hx
    simpa [extf, hxK] using heq ⟨x, hxK⟩ hx
  obtain ⟨P, hP⟩ := exists_intPoly_tendsto_of_eqOn_algebraicKernel hK hextf hext_eq
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hP ε hε)
  refine ⟨P N, fun x hx ↦ ?_⟩
  have h1 := hN N le_rfl x hx
  have hext_x : extf x = f ⟨x, hx⟩ := by simp [extf, hx]
  rwa [Real.dist_eq, hext_x, abs_sub_comm] at h1

/-- Bundled continuous-map interpolation characterization when `Real.transfiniteDiameter K < 1`. -/
theorem mem_closure_intPolys_iff_exists_eqOn_conjugateClosedIntegers {K : Set ℝ}
    (hK : IsCompact K) (hd : Real.transfiniteDiameter K < 1) (f : C(K, ℝ)) :
    f ∈ closure (intPolyFunctions K : Set C(K, ℝ)) ↔
      ∃ P : ℤ[X], ∀ x : K, (x : ℝ) ∈ conjugateClosedIntegers K →
        f x = Polynomial.aeval (x : ℝ) P := by
  classical
  constructor
  · intro hf_cl
    have hf_approx := (mem_closure_intPolyFunctions_iff_forall_near hK f).mp hf_cl
    let extf : ℝ → ℝ := fun x ↦ if h : x ∈ K then f ⟨x, h⟩ else 0
    have hextf : ContinuousOn extf K :=
      continuousOn_iff_continuous_domRestrict.mpr
        (f.continuous.congr fun x ↦ by simp [Set.domRestrict_apply, extf, x.property])
    have hext_approx :
        ∀ ε : ℝ, 0 < ε → ∃ P : ℤ[X], ∀ x ∈ K, |Polynomial.aeval x P - extf x| < ε := by
      intro ε hε
      obtain ⟨P, hP⟩ := hf_approx ε hε
      refine ⟨P, fun x hx ↦ ?_⟩
      simpa [extf, hx] using hP x hx
    obtain ⟨P, hP⟩ :=
      (exists_intPoly_near_iff_exists_eqOn_conjugateClosedIntegers hK hd hextf).mp hext_approx
    refine ⟨P, fun x hx ↦ ?_⟩
    simpa [extf, x.property] using hP hx
  · rintro ⟨P₀, heq⟩
    exact mem_closure_intPolys_of_eqOn_algebraicKernel hK f fun x hx ↦
      heq x ((ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd) ▸ hx)

/-- On `[0, 1]`, the polynomial `X * (X - 1)` has uniform supremum norm `1 / 4`. -/
theorem weightedSupNorm_X_mul_X_sub_one_Icc_zero_one :
    weightedSupNorm (fun _ ↦ 1) (Set.Icc (0 : ℝ) 1)
      ((X * (X - 1) : ℤ[X]).map (Int.castRingHom ℝ)) = 1 / 4 := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine le_antisymm ?_ ?_
  · refine weightedSupNorm_le (by norm_num) fun x hx ↦ ?_
    have hnonpos : x * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr hx.2)
    have hev : |(1 : ℝ) * ((X * (X - 1) : ℤ[X]).map (Int.castRingHom ℝ)).eval x| =
        1 / 4 - (x - 1 / 2) ^ 2 := by
      simp only [one_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, eval_mul, eval_X, eval_sub, eval_one, abs_of_nonpos hnonpos]
      ring
    rw [hev]
    linarith [sq_nonneg (x - 1 / 2)]
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hle := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const
      ((X * (X - 1) : ℤ[X]).map (Int.castRingHom ℝ)) hhalf
    have hval : |(1 : ℝ) * ((X * (X - 1) : ℤ[X]).map (Int.castRingHom ℝ)).eval (1 / 2)| =
        1 / 4 := by
      simp only [one_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, eval_mul, eval_X, eval_sub, eval_one]
      norm_num
    rwa [hval] at hle

theorem X_mul_X_sub_one_mem_smallIntPolys_Icc_zero_one :
    (X * (X - 1) : ℤ[X]) ∈ smallIntPolys (Set.Icc (0 : ℝ) 1) := by
  rw [mem_smallIntPolys_iff, weightedSupNorm_X_mul_X_sub_one_Icc_zero_one]
  norm_num

/-- `algebraicKernel (Set.Icc 0 1) = {0, 1}`. -/
theorem algebraicKernel_Icc_zero_one : algebraicKernel (Set.Icc (0 : ℝ) 1) = ({0, 1} : Set ℝ) := by
  have hd : Real.transfiniteDiameter (Set.Icc (0 : ℝ) 1) < 1 := by
    rw [Real.transfiniteDiameter_Icc zero_le_one]
    norm_num
  have h0 : (0 : ℝ) ∈ algebraicKernel (Set.Icc (0 : ℝ) 1) :=
    conjugateClosedIntegers_subset_algebraicKernel isCompact_Icc
      (zero_mem_conjugateClosedIntegers_of_mem (left_mem_Icc.mpr zero_le_one))
  have h1 : (1 : ℝ) ∈ algebraicKernel (Set.Icc (0 : ℝ) 1) :=
    conjugateClosedIntegers_subset_algebraicKernel isCompact_Icc
      (one_mem_conjugateClosedIntegers_of_mem (right_mem_Icc.mpr zero_le_one))
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hroot : Polynomial.aeval x (X * (X - 1) : ℤ[X]) = 0 :=
      hx.2 _ X_mul_X_sub_one_mem_smallIntPolys_Icc_zero_one
    have hmul : x * (x - 1) = 0 := by simpa using hroot
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hsub)
  · rintro x (rfl | rfl)
    exacts [h0, h1]

/-- `conjugateClosedIntegers (Set.Icc 0 1) = {0, 1}`. -/
theorem conjugateClosedIntegers_Icc_zero_one :
    conjugateClosedIntegers (Set.Icc (0 : ℝ) 1) = ({0, 1} : Set ℝ) := by
  have hd : Real.transfiniteDiameter (Set.Icc (0 : ℝ) 1) < 1 := by
    rw [Real.transfiniteDiameter_Icc zero_le_one]
    norm_num
  rw [← ferguson_algebraicKernel_eq_conjugateClosedIntegers isCompact_Icc hd]
  exact algebraicKernel_Icc_zero_one

/-- On `[0, 1]`, a continuous function is uniformly approximable by integer polynomials if and
only if its values at `0` and `1` are integers. -/
theorem exists_intPoly_near_Icc_zero_one_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    (∀ ε : ℝ, 0 < ε → ∃ P : ℤ[X], ∀ x ∈ Set.Icc (0 : ℝ) 1, |Polynomial.aeval x P - f x| < ε) ↔
      (∃ a : ℤ, f 0 = a) ∧ (∃ b : ℤ, f 1 = b) := by
  have hd : Real.transfiniteDiameter (Set.Icc (0 : ℝ) 1) < 1 := by
    rw [Real.transfiniteDiameter_Icc zero_le_one]
    norm_num
  rw [exists_intPoly_near_iff_exists_eqOn_conjugateClosedIntegers isCompact_Icc hd hf,
    conjugateClosedIntegers_Icc_zero_one]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P.eval 0, ?_⟩, ⟨P.eval 1, ?_⟩⟩
    · have h0 := hP (Or.inl rfl)
      have hev : Polynomial.aeval (0 : ℝ) P = ((P.eval 0 : ℤ) : ℝ) := by
        rw [aeval_def, ← Int.cast_zero]
        exact (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) 0).symm
      rwa [← hev]
    · have h1 := hP (Or.inr rfl)
      have hev : Polynomial.aeval (1 : ℝ) P = ((P.eval 1 : ℤ) : ℝ) := by
        rw [aeval_def, ← Int.cast_one]
        exact (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) 1).symm
      rwa [← hev]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨C a + C (b - a) * X, ?_⟩
    rintro x (rfl | rfl)
    · simp [ha]
    · simp [hb]

/-- On `[0, 1 / 2]`, the polynomial `X` has uniform supremum norm `1 / 2`. -/
theorem weightedSupNorm_X_Icc_zero_half :
    weightedSupNorm (fun _ ↦ 1) (Set.Icc (0 : ℝ) (1 / 2))
      ((X : ℤ[X]).map (Int.castRingHom ℝ)) = 1 / 2 := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (1 / 2)) := isCompact_Icc
  refine le_antisymm ?_ ?_
  · refine weightedSupNorm_le (by norm_num) fun x hx ↦ ?_
    simp only [one_mul, Polynomial.map_X, eval_X, abs_of_nonneg hx.1]
    exact hx.2
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have hle := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const
      ((X : ℤ[X]).map (Int.castRingHom ℝ)) hhalf
    have hval : |(1 : ℝ) * ((X : ℤ[X]).map (Int.castRingHom ℝ)).eval (1 / 2)| = 1 / 2 := by
      simp only [one_mul, Polynomial.map_X, eval_X]
      norm_num
    rwa [hval] at hle

theorem X_mem_smallIntPolys_Icc_zero_half :
    (X : ℤ[X]) ∈ smallIntPolys (Set.Icc (0 : ℝ) (1 / 2)) := by
  rw [mem_smallIntPolys_iff, weightedSupNorm_X_Icc_zero_half]
  norm_num

/-- `algebraicKernel (Set.Icc 0 (1 / 2)) = {0}`. -/
theorem algebraicKernel_Icc_zero_half :
    algebraicKernel (Set.Icc (0 : ℝ) (1 / 2)) = ({0} : Set ℝ) := by
  have h0 : (0 : ℝ) ∈ algebraicKernel (Set.Icc (0 : ℝ) (1 / 2)) :=
    conjugateClosedIntegers_subset_algebraicKernel isCompact_Icc
      (zero_mem_conjugateClosedIntegers_of_mem (left_mem_Icc.mpr (by norm_num)))
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hroot : Polynomial.aeval x (X : ℤ[X]) = 0 := hx.2 X X_mem_smallIntPolys_Icc_zero_half
    simpa using hroot
  · rintro x rfl
    exact h0

/-- `conjugateClosedIntegers (Set.Icc 0 (1 / 2)) = {0}`. -/
theorem conjugateClosedIntegers_Icc_zero_half :
    conjugateClosedIntegers (Set.Icc (0 : ℝ) (1 / 2)) = ({0} : Set ℝ) := by
  have hd : Real.transfiniteDiameter (Set.Icc (0 : ℝ) (1 / 2)) < 1 := by
    rw [Real.transfiniteDiameter_Icc (by norm_num)]
    norm_num
  rw [← ferguson_algebraicKernel_eq_conjugateClosedIntegers isCompact_Icc hd]
  exact algebraicKernel_Icc_zero_half

/-- On `[0, 1 / 2]`, a continuous function is uniformly approximable by integer polynomials if
and only if `f 0 ∈ ℤ`. -/
theorem exists_intPoly_near_Icc_zero_half_iff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2))) :
    (∀ ε : ℝ, 0 < ε →
        ∃ P : ℤ[X], ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), |Polynomial.aeval x P - f x| < ε) ↔
      ∃ a : ℤ, f 0 = a := by
  have hd : Real.transfiniteDiameter (Set.Icc (0 : ℝ) (1 / 2)) < 1 := by
    rw [Real.transfiniteDiameter_Icc (by norm_num)]
    norm_num
  rw [exists_intPoly_near_iff_exists_eqOn_conjugateClosedIntegers isCompact_Icc hd hf,
    conjugateClosedIntegers_Icc_zero_half]
  constructor
  · rintro ⟨P, hP⟩
    have h0 := hP rfl
    have hev : Polynomial.aeval (0 : ℝ) P = ((P.eval 0 : ℤ) : ℝ) := by
      rw [aeval_def, ← Int.cast_zero]
      exact (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) 0).symm
    exact ⟨P.eval 0, hev ▸ h0⟩
  · rintro ⟨a, ha⟩
    refine ⟨C a, ?_⟩
    rintro x rfl
    simpa using ha

/-- On `[1 / 4, 3 / 4]`, the algebraic kernel is empty. -/
theorem algebraicKernel_Icc_quarter_three_quarters :
    algebraicKernel (Set.Icc (1 / 4 : ℝ) (3 / 4)) = ∅ := by
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hsmall : (X * (X - 1) : ℤ[X]) ∈ smallIntPolys (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
    smallIntPolys_antitone hsub isCompact_Icc X_mul_X_sub_one_mem_smallIntPolys_Icc_zero_one
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hroot : x * (x - 1) = 0 := by simpa using hx.2 _ hsmall
  rcases mul_eq_zero.mp hroot with rfl | h1
  · norm_num at hx
  · have : x = 1 := sub_eq_zero.mp h1
    subst this
    norm_num at hx

/-- On `[1 / 4, 3 / 4]`, `conjugateClosedIntegers` is empty. -/
theorem conjugateClosedIntegers_Icc_quarter_three_quarters :
    conjugateClosedIntegers (Set.Icc (1 / 4 : ℝ) (3 / 4)) = ∅ := by
  have hd : Real.transfiniteDiameter (Set.Icc (1 / 4 : ℝ) (3 / 4)) < 1 := by
    rw [Real.transfiniteDiameter_Icc (by norm_num)]
    norm_num
  rw [← ferguson_algebraicKernel_eq_conjugateClosedIntegers isCompact_Icc hd]
  exact algebraicKernel_Icc_quarter_three_quarters

/-- Every continuous function on `[1 / 4, 3 / 4]` can be uniformly approximated by integer
polynomials. -/
theorem exists_intPoly_near_Icc_quarter_three_quarters {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (1 / 4 : ℝ) (3 / 4))) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℤ[X], ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), |Polynomial.aeval x P - f x| < ε :=
  exists_intPoly_near_of_vanish_algebraicKernel isCompact_Icc hf
    (fun x hx ↦ by
      rw [algebraicKernel_Icc_quarter_three_quarters] at hx
      exact False.elim hx) hε

end InterpolationAndWitnesses

end Polynomial
