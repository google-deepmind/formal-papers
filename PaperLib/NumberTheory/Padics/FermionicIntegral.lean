/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.Measure.Basic
public import TauCeti.NumberTheory.Padics.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Kim's Fermionic $p$-adic $q$-Integral, Bounded Measure, and Continuous $q$-Powers

For an odd prime $p$, an ultrametric normed field extension $K / \mathbb{Q}_p$, a complete
ultrametric normed $K$-vector space $E$, and $q \in K$ with $\lVert q - 1 \rVert < 1$, T. Kim's
fermionic $p$-adic $q$-integral is the limit of the normalized alternating finite sums
$I_{-q, N}(f) = \frac{1 + q}{1 + q^{p^N}} \sum_{\xi = 0}^{p^N - 1} (-q)^\xi f(\xi)$.
Because $p \ne 2$ forces $\lVert 2 \rVert = 1$ and $\lVert q^m - 1 \rVert \le \lVert q - 1 \rVert$,
every denominator $1 + q^m$ satisfies $\lVert 1 + q^m \rVert = 1$. Projective compatibility makes
$(I_{-q, N}(f))_{N \ge 0}$ Cauchy for every $f \in C(\mathbb{Z}_p, E)$ without tighter radius or
differentiability hypotheses, yielding a continuous $K$-linear functional of norm $\le 1$ and an
abstract measure $\mu_{-q} \in \mathscr{D}(\mathbb{Z}_p, K)$ when $K$ is complete. Mahler binomial
series (via `TauCeti.padicIntAlgebraMap`) define continuous $p$-adic $q$-powers $x \mapsto u^x$ and
$q$-brackets $x \mapsto [x]_u$ on $\mathbb{Z}_p$ for $\lVert u - 1 \rVert < 1$, extending
finite geometric sums $\sum_{i=0}^{n-1} u^i$.

## Main declarations

* `PadicInt.fermionicQSum`, `PadicInt.fermionicQIntegral`: normalized finite sums and Kim's
  continuous fermionic $p$-adic $q$-integral `C(ℤ_[p], E) →L[K] E` of norm $\le 1$.
* `PadicInt.fermionicQIntegral_shift_eq`, `PadicInt.fermionicQIntegral_add_natCast`,
  `PadicInt.fermionicQIntegral_inv`: $q$-difference, iterated shift, and $q \leftrightarrow q^{-1}$
  reflection identities on all of `C(ℤ_[p], E)`.
* `PadicInt.fermionicQMeasure`: bundled `AbstractMeasure` $\mu_{-q} \in D(\mathbb{Z}_p, K)$.
* `PadicInt.padicQPow`, `PadicInt.padicQBracket`: continuous Mahler $q$-powers and $q$-brackets in
  `C(ℤ_[p], K)` for $\lVert u - 1 \rVert < 1$.
* `PadicInt.fermionicQIntegral_padicQPow`, `PadicInt.fermionicQIntegral_padicQBracket`: closed-form
  geometric evaluations $(1 + q) / (1 + q c)$ and $-q / (1 + q c)$.

## References

* Serkan Araci, Elif Cetin, Mehmet Acikgoz, Ismail Naci Cangul, *Some New Identities on the
  (h,q)-Genocchi numbers and polynomials with weight alpha*, arXiv:1206.5461 (2012) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology
open scoped AbstractMeasure

namespace PadicInt

/-! ### 1. Ultrametric norm bounds and prime-power limits around `1` -/

section UltrametricUnitBall
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Every element in the open unit ball around `1` has norm `1`. -/
theorem norm_eq_one_of_norm_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 :=
  TauCeti.norm_eq_one_of_norm_one_sub_lt_one (by simpa only [norm_sub_rev] using hu)

/-- Every element in the open unit ball around `1` is nonzero. -/
theorem ne_zero_of_norm_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_one_of_norm_sub_one_lt_one hu]; exact one_ne_zero)

/-- Inversion preserves distance to `1` on the open unit ball around `1`. -/
theorem norm_inv_sub_one_eq {u : K} (hu : ‖u - 1‖ < 1) : ‖u⁻¹ - 1‖ = ‖u - 1‖ := by
  rw [show u⁻¹ - 1 = -u⁻¹ * (u - 1) by
      rw [neg_mul, mul_sub, inv_mul_cancel₀ (ne_zero_of_norm_sub_one_lt_one hu), mul_one, neg_sub],
    norm_mul, norm_neg, norm_inv, norm_eq_one_of_norm_sub_one_lt_one hu, inv_one, one_mul]

/-- The open unit ball around `1` is closed under inversion. -/
theorem norm_inv_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) : ‖u⁻¹ - 1‖ < 1 := by
  rwa [norm_inv_sub_one_eq hu]

/-- Integer powers satisfy `‖u ^ m - 1‖ ≤ ‖u - 1‖` on the open unit ball around `1`. -/
theorem norm_zpow_sub_one_le {u : K} (hu : ‖u - 1‖ < 1) (m : ℤ) : ‖u ^ m - 1‖ ≤ ‖u - 1‖ := by
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one hu
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      TauCeti.norm_pow_sub_one_le_norm_sub_one hu1.le n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, ← norm_inv_sub_one_eq hu]
    exact TauCeti.norm_pow_sub_one_le_norm_sub_one (by rw [norm_inv, hu1, inv_one]) (n + 1)

/-- The open unit ball around `1` is closed under multiplication. -/
theorem norm_mul_sub_one_lt_one {u v : K} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    ‖u * v - 1‖ < 1 := TauCeti.norm_mul_sub_one_lt le_rfl hu hv

/-- The open unit ball around `1` is closed under integer powers. -/
theorem norm_zpow_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) (m : ℤ) : ‖u ^ m - 1‖ < 1 :=
  (norm_zpow_sub_one_le hu m).trans_lt hu

end UltrametricUnitBall

section PadicUnitBall
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- In any normed field extension of `ℚ_[p]` with `p ≠ 2`, `‖(2 : K)‖ = 1`. -/
theorem norm_two_eq_one_of_ne_two (hp2 : p ≠ 2) : ‖(2 : K)‖ = 1 := by
  rw [← map_ofNat (TauCeti.padicIntAlgebraMap p K) 2, TauCeti.norm_padicIntAlgebraMap]
  exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp2)

variable [IsUltrametricDist K]

/-- For an odd prime `p` and `‖u - 1‖ < 1`, `‖1 + u ^ m‖ = 1` for every `m : ℤ`. -/
theorem norm_one_add_zpow_eq_one (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (m : ℤ) :
    ‖1 + u ^ m‖ = 1 := by
  have hlt : ‖u ^ m - 1‖ < ‖(2 : K)‖ :=
    (norm_zpow_sub_one_lt_one hu m).trans_eq (norm_two_eq_one_of_ne_two hp2).symm
  rw [show 1 + u ^ m = (2 : K) + (u ^ m - 1) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
    norm_two_eq_one_of_ne_two hp2]

/-- For an odd prime `p` and `‖u - 1‖ < 1`, `1 + u ^ m ≠ 0` for every `m : ℤ`. -/
theorem one_add_zpow_ne_zero (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (m : ℤ) : 1 + u ^ m ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_one_add_zpow_eq_one hp2 hu m]; exact one_ne_zero)

private lemma one_add_pow_ne_zero (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    1 + u ^ n ≠ 0 := by simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hu n

private lemma norm_div_one_add_pow_eq_one (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    ‖(1 + u) / (1 + u ^ n)‖ = 1 := by
  rw [norm_div, show ‖1 + u‖ = 1 by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ n‖ = 1 by simpa only [zpow_natCast] using norm_one_add_zpow_eq_one hp2 hu n,
    div_one]

private lemma norm_pow_prime_sub_one_le {v : K} (hv : ‖v - 1‖ < 1) :
    ‖v ^ p - 1‖ ≤ max ((p : ℝ)⁻¹) (‖v - 1‖ ^ (p - 1)) * ‖v - 1‖ := by
  set δ : K := v - 1; have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hexp : v ^ p - 1 =
      δ ^ p + ∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : K) * δ ^ (k + 1) := by
    have hpow : v ^ p = ∑ k ∈ Finset.range ((p - 1) + 2), (p.choose k : K) * δ ^ k := by
      rw [← sub_add_cancel v 1, add_pow, show p + 1 = (p - 1) + 2 by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [hpow, Finset.sum_range_succ, Finset.sum_range_succ', hp_eq]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]; ring
  rw [hexp]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_pow, ← hp_eq, pow_succ]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (le_max_of_le_left (by positivity)) (norm_nonneg _)) fun k hk ↦ ?_
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k)
      (by have := Finset.mem_range.mp hk; omega)
    rw [norm_mul]; refine (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [hm, Nat.cast_mul, norm_mul, TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one K m)
    · rw [norm_pow, pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv.le)

/-- If `‖u - 1‖ < 1` in an ultrametric normed `ℚ_[p]`-extension, then `u ^ (p ^ N) → 1`. -/
theorem tendsto_pow_pow_prime {u : K} (hu : ‖u - 1‖ < 1) :
    Tendsto (fun N : ℕ ↦ u ^ (p ^ N)) atTop (𝓝 1) := by
  set r : ℝ := max ((p : ℝ)⁻¹) (‖u - 1‖ ^ (p - 1))
  have hr0 : 0 ≤ r := le_max_of_le_left (by positivity)
  have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    (pow_lt_one₀ (norm_nonneg _) hu (Nat.sub_ne_zero_of_lt hp.out.one_lt))
  have hbound : ∀ N : ℕ, ‖u ^ (p ^ N) - 1‖ ≤ r ^ N * ‖u - 1‖ := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hle : ‖u ^ (p ^ N) - 1‖ ≤ ‖u - 1‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0 hr1.le))
      calc ‖u ^ (p ^ (N + 1)) - 1‖ = ‖(u ^ (p ^ N)) ^ p - 1‖ := by rw [pow_succ, pow_mul]
        _ ≤ max ((p : ℝ)⁻¹) (‖u ^ (p ^ N) - 1‖ ^ (p - 1)) * ‖u ^ (p ^ N) - 1‖ :=
          norm_pow_prime_sub_one_le (hle.trans_lt hu)
        _ ≤ r * (r ^ N * ‖u - 1‖) := mul_le_mul
          (max_le_max_left _ (pow_le_pow_left₀ (norm_nonneg _) hle _)) ih (norm_nonneg _) hr0
        _ = r ^ (N + 1) * ‖u - 1‖ := by rw [pow_succ', mul_assoc]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _)
    (fun _ ↦ norm_nonneg _) hbound

end PadicUnitBall

/-! ### 2. Finite fermionic $p$-adic $q$-approximation sums and projective compatibility -/

section FermionicSum
variable {K E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]

/-- Normalized $N$-th fermionic $p$-adic $q$-approximation sum of `f` at scale `p ^ N`. -/
noncomputable def fermionicQSum (p : ℕ) [Fact p.Prime] (q : K) (f : C(ℤ_[p], E)) (N : ℕ) : E :=
  ((1 + q) / (1 + q ^ (p ^ N))) • ∑ ξ ∈ Finset.range (p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p])

/-- Definitional unfolding of `PadicInt.fermionicQSum`. -/
theorem fermionicQSum_def (p : ℕ) [Fact p.Prime] (q : K) (f : C(ℤ_[p], E)) (N : ℕ) :
    fermionicQSum p q f N =
      ((1 + q) / (1 + q ^ (p ^ N))) • ∑ ξ ∈ Finset.range (p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p]) := rfl

/-- Additivity of `PadicInt.fermionicQSum` in the integrand `f`. -/
@[simp] theorem fermionicQSum_add {p : ℕ} [Fact p.Prime] (q : K) (f g : C(ℤ_[p], E)) (N : ℕ) :
    fermionicQSum p q (f + g) N = fermionicQSum p q f N + fermionicQSum p q g N := by
  simp [fermionicQSum_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PadicInt.fermionicQSum` in the integrand `f`. -/
@[simp] theorem fermionicQSum_smul {p : ℕ} [Fact p.Prime] (q c : K) (f : C(ℤ_[p], E)) (N : ℕ) :
    fermionicQSum p q (c • f) N = c • fermionicQSum p q f N := by
  simp only [fermionicQSum_def, smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun ξ _ ↦ congrArg (· • f (ξ : ℤ_[p])) (by ring)

private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 + a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

/-- On constant functions, `fermionicQSum` equals `c` whenever `1 + q ^ (p ^ N) ≠ 0`. -/
theorem fermionicQSum_const {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {q : K} {N : ℕ}
    (hqN : 1 + q ^ (p ^ N) ≠ 0) (c : E) :
    fermionicQSum p q (ContinuousMap.const ℤ_[p] c) N = c := by
  rw [fermionicQSum_def]; simp only [ContinuousMap.const_apply]
  rw [← Finset.sum_smul, smul_smul, div_mul_eq_mul_div,
    sum_range_neg_pow_odd q (hp.out.odd_of_ne_two hp2).pow, div_self hqN, one_smul]

/-- Exact finite-level $q$-difference identity for `PadicInt.fermionicQSum`. -/
theorem fermionicQSum_shift_relation {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {q : K} {N : ℕ}
    (hqN : 1 + q ^ (p ^ N) ≠ 0) (f : C(ℤ_[p], E)) :
    q • fermionicQSum p q (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) N + fermionicQSum p q f N =
      (1 + q) • f 0 +
        ((1 + q) * q ^ (p ^ N) / (1 + q ^ (p ^ N))) • (f ((p ^ N : ℕ) : ℤ_[p]) - f 0) := by
  set M := p ^ N; have hodd : Odd M := (hp.out.odd_of_ne_two hp2).pow
  have hsum : ∑ ξ ∈ Finset.range M, (q • ((-q) ^ ξ • f ((ξ : ℤ_[p]) + 1)) + (-q) ^ ξ • f ξ) =
      (1 + q ^ M) • f 0 + q ^ M • (f (M : ℤ_[p]) - f 0) := by
    rw [show ∑ ξ ∈ Finset.range M, (q • ((-q) ^ ξ • f ((ξ : ℤ_[p]) + 1)) + (-q) ^ ξ • f ξ) =
        ∑ ξ ∈ Finset.range M, ((-q) ^ ξ • f ξ - (-q) ^ (ξ + 1) • f ((ξ + 1 : ℕ) : ℤ_[p])) from
        Finset.sum_congr rfl fun ξ _ ↦ by
          rw [Nat.cast_succ, smul_smul, pow_succ', neg_mul, neg_smul, sub_neg_eq_add, add_comm],
      Finset.sum_range_sub' (fun ξ ↦ (-q) ^ ξ • f (ξ : ℤ_[p])) M, pow_zero, one_smul,
      Nat.cast_zero, hodd.neg_pow, neg_smul, sub_neg_eq_add, add_smul, one_smul, smul_sub]; abel
  simp only [fermionicQSum_def, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [smul_smul, mul_comm q, ← smul_smul, Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib,
    hsum, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hqN, div_mul_eq_mul_div]

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M p : ℕ) :
    ∑ ξ ∈ Finset.range (M * p), g ξ =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p, g (r + M * j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * p) r]

section FermionicSumNorm
variable {p : ℕ} [hp : Fact p.Prime] [IsUltrametricDist K]

private lemma fermionicQSum_inv_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E))
    (N : ℕ) :
    fermionicQSum p q⁻¹ f N = ((1 + q) / (1 + q ^ (p ^ N))) •
      ∑ η ∈ Finset.range (p ^ N), (-q) ^ η • f ((p ^ N - 1 - η : ℕ) : ℤ_[p]) := by
  set M := p ^ N; have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have heven : Even (M - 1) := by
    rcases (hp.out.odd_of_ne_two hp2).pow (n := N) with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hrev : ∑ ξ ∈ Finset.range M, (-q⁻¹) ^ ξ • f (ξ : ℤ_[p]) =
      q ^ (1 - (M : ℤ)) • ∑ η ∈ Finset.range M, (-q) ^ η • f ((M - 1 - η : ℕ) : ℤ_[p]) := by
    rw [← Finset.sum_range_reflect (fun ξ ↦ (-q⁻¹) ^ ξ • f (ξ : ℤ_[p])) M, Finset.smul_sum]
    refine Finset.sum_congr rfl fun η hη ↦ ?_; have hηlt : η < M := Finset.mem_range.mp hη
    have hneg : (-1 : K) ^ (M - 1 - η) = (-1 : K) ^ η :=
      mul_right_cancel₀ (pow_ne_zero η (neg_ne_zero.mpr one_ne_zero)) <| by
        rw [← pow_add, ← pow_add, (by omega : M - 1 - η + η = M - 1), heven.neg_one_pow,
          ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hqp : q⁻¹ ^ (M - 1 - η) = q ^ (1 - (M : ℤ)) * q ^ η := by
      rw [← zpow_natCast q⁻¹, inv_zpow, ← zpow_neg, ← zpow_natCast q η, ← zpow_add₀ hq0]
      congr 1; omega
    rw [neg_eq_neg_one_mul q⁻¹, mul_pow, hneg, hqp, neg_eq_neg_one_mul q, mul_pow,
      show (-1 : K) ^ η * (q ^ (1 - (M : ℤ)) * q ^ η) = q ^ (1 - (M : ℤ)) * ((-1 : K) ^ η * q ^ η)
        by ring, mul_smul]
  have hqM0 : q ^ M ≠ 0 := pow_ne_zero M hq0
  have hpref : ((1 + q⁻¹) / (1 + (q⁻¹) ^ M)) * q ^ (1 - (M : ℤ)) = (1 + q) / (1 + q ^ M) := by
    rw [inv_pow, zpow_sub₀ hq0, zpow_one, zpow_natCast,
      show 1 + (q ^ M)⁻¹ = (1 + q ^ M) * (q ^ M)⁻¹ by rw [add_mul, one_mul, mul_inv_cancel₀ hqM0,
        add_comm], show 1 + q⁻¹ = (1 + q) * q⁻¹ by rw [add_mul, one_mul, mul_inv_cancel₀ hq0,
        add_comm], div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
    calc ((1 + q) * q⁻¹) * (q ^ M * (1 + q ^ M)⁻¹) * (q * (q ^ M)⁻¹)
      _ = (1 + q) * (1 + q ^ M)⁻¹ * ((q⁻¹ * q) * (q ^ M * (q ^ M)⁻¹)) := by ring
      _ = (1 + q) / (1 + q ^ M) := by
        rw [inv_mul_cancel₀ hq0, mul_inv_cancel₀ hqM0, mul_one, mul_one, div_eq_mul_inv]
  rw [fermionicQSum_def, hrev, smul_smul, hpref]

variable [NormedAlgebra ℚ_[p] K]

private lemma fermionicQSum_succ_sub (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E))
    (N : ℕ) :
    fermionicQSum p q f (N + 1) - fermionicQSum p q f N =
      ((1 + q) / (1 + q ^ (p ^ (N + 1)))) • ∑ r ∈ Finset.range (p ^ N),
        ∑ j ∈ Finset.range p, (-q) ^ (r + p ^ N * j) • (f ((r + p ^ N * j : ℕ) : ℤ_[p]) - f r) := by
  set M := p ^ N; have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
  have hinner : ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p, (-q) ^ (r + M * j) • f (r : ℤ_[p]) =
      (∑ j ∈ Finset.range p, (-(q ^ M)) ^ j) • ∑ r ∈ Finset.range M, (-q) ^ r • f (r : ℤ_[p]) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul]
  have hcoeff : ((1 + q) / (1 + q ^ (p ^ (N + 1)))) * ∑ j ∈ Finset.range p, (-(q ^ M)) ^ j =
      (1 + q) / (1 + q ^ M) := by
    rw [show ∑ j ∈ Finset.range p, (-(q ^ M)) ^ j = (1 + q ^ (p ^ (N + 1))) / (1 + q ^ M) from
        (eq_div_iff (one_add_pow_ne_zero hp2 hq M)).mpr (by
          rw [mul_comm, sum_range_neg_pow_odd (q ^ M) (hp.out.odd_of_ne_two hp2), ← pow_mul,
            show M * p = p ^ (N + 1) from (pow_succ p N).symm]),
      div_mul_div_cancel₀ (one_add_pow_ne_zero hp2 hq (p ^ (N + 1)))]
  rw [fermionicQSum_def, fermionicQSum_def, ← hcoeff, ← smul_smul, ← hinner,
    show ∑ ξ ∈ Finset.range (p ^ (N + 1)), (-q) ^ ξ • f (ξ : ℤ_[p]) = ∑ r ∈ Finset.range M,
        ∑ j ∈ Finset.range p, (-q) ^ (r + M * j) • f ((r + M * j : ℕ) : ℤ_[p]) by
      rw [pow_succ p N, sum_range_mul_split _ M p], ← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_); rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm

variable [IsUltrametricDist E]

/-- Every finite fermionic approximation sum satisfies `‖fermionicQSum p q f N‖ ≤ ‖f‖`. -/
theorem norm_fermionicQSum_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) (N : ℕ) :
    ‖fermionicQSum p q f N‖ ≤ ‖f‖ := by
  rw [fermionicQSum_def, norm_smul, norm_div_one_add_pow_eq_one hp2 hq (p ^ N), one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg f) fun ξ _ ↦ ?_
  rw [norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq, one_pow, one_mul]
  exact f.norm_coe_le_norm _

/-- For every `f : C(ℤ_[p], E)`, `fermionicQSum p q f` is a Cauchy sequence in `E`. -/
theorem cauchySeq_fermionicQSum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    CauchySeq (fermionicQSum p q f) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
  have hstep : ∀ N ≥ N₀, ‖fermionicQSum p q f (N + 1) - fermionicQSum p q f N‖ ≤ ε / 2 := fun N hN ↦
    by
    rw [fermionicQSum_succ_sub hp2 hq f N, norm_smul, norm_div_one_add_pow_eq_one hp2 hq _, one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j _ ↦ ?_
    rw [norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq, one_pow, one_mul,
      ← dist_eq_norm]
    refine (hδf ?_).le
    rw [dist_eq_norm, show ((r + p ^ N * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) = (p : ℤ_[p]) ^ N *
        (j : ℤ_[p]) by push_cast; ring, norm_mul, PadicInt.norm_p_pow]
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
      (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega))).trans_lt hN₀
  have hmono : ∀ a b, N₀ ≤ a → a ≤ b →
      dist (fermionicQSum p q f b) (fermionicQSum p q f a) ≤ ε / 2 := fun a b ha hab ↦ by
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simpa using (half_pos hε).le
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simpa using (half_pos hε).le
      · exact (dist_triangle_max _ (fermionicQSum p q f b) _).trans (max_le
          (by rw [dist_eq_norm]; exact hstep b (ha.trans (Nat.lt_succ_iff.mp hlt)))
          (ih (Nat.lt_succ_iff.mp hlt)))
  exact ⟨N₀, fun m hm n hn ↦ by
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact (hmono m n hm hmn).trans_lt (half_lt_self hε)
    · exact (hmono n m hn hnm).trans_lt (half_lt_self hε)⟩

end FermionicSumNorm

end FermionicSum

/-! ### 3. Continuous Kim fermionic $p$-adic $q$-integral and bounded measure -/

section FermionicIntegralDef

/-- **Kim's fermionic $p$-adic $q$-integral** on `C(ℤ_[p], E)` for odd `p` and `‖q - 1‖ < 1`. -/
noncomputable def fermionicQIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (q : K) (hq : ‖q - 1‖ < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
    [CompleteSpace E] : C(ℤ_[p], E) →L[K] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ limUnder atTop (fermionicQSum p q f)
      map_add' := fun f g ↦ tendsto_nhds_unique (cauchySeq_fermionicQSum hp2 hq _).tendsto_limUnder
        (((cauchySeq_fermionicQSum hp2 hq f).tendsto_limUnder.add
          (cauchySeq_fermionicQSum hp2 hq g).tendsto_limUnder).congr
          fun N ↦ (fermionicQSum_add q f g N).symm)
      map_smul' := fun c f ↦ tendsto_nhds_unique (cauchySeq_fermionicQSum hp2 hq _).tendsto_limUnder
        (((cauchySeq_fermionicQSum hp2 hq f).tendsto_limUnder.const_smul c).congr
          fun N ↦ (fermionicQSum_smul q c f N).symm) }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact le_of_tendsto (cauchySeq_fermionicQSum hp2 hq f).tendsto_limUnder.norm
        (Eventually.of_forall fun N ↦ norm_fermionicQSum_le hp2 hq f N)

/-- Bundled `AbstractMeasure` representation `D(ℤ_[p], K)` of `PadicInt.fermionicQIntegral`. -/
noncomputable def fermionicQMeasure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) : D(ℤ_[p], K) :=
  AbstractMeasure.toCLMEquiv.symm (fermionicQIntegral p hp2 q hq)

end FermionicIntegralDef

section FermionicIntegralAPI
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The finite fermionic sums converge to `PadicInt.fermionicQIntegral p hp2 q hq f`. -/
theorem tendsto_fermionicQSum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    Tendsto (fun N ↦ fermionicQSum p q f N) atTop (𝓝 (fermionicQIntegral p hp2 q hq f)) := by
  simpa only [fermionicQIntegral, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    using (cauchySeq_fermionicQSum hp2 hq f).tendsto_limUnder

/-- Kim's fermionic $p$-adic $q$-integral maps constants to themselves. -/
@[simp] theorem fermionicQIntegral_const (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (c : E) :
    fermionicQIntegral p hp2 q hq (ContinuousMap.const ℤ_[p] c) = c :=
  tendsto_nhds_unique (tendsto_fermionicQSum hp2 hq _) (tendsto_const_nhds.congr
    fun N ↦ (fermionicQSum_const hp2 (one_add_pow_ne_zero hp2 hq (p ^ N)) c).symm)

/-- Kim's fermionic $p$-adic $q$-integral satisfies `‖fermionicQIntegral p hp2 q hq f‖ ≤ ‖f‖`. -/
theorem norm_fermionicQIntegral_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    ‖fermionicQIntegral p hp2 q hq f‖ ≤ ‖f‖ :=
  le_of_tendsto (tendsto_fermionicQSum hp2 hq f).norm
    (Eventually.of_forall fun N ↦ norm_fermionicQSum_le hp2 hq f N)

/-- **Kim's $q$-difference equation**: `q • I_{-q}(f(· + 1)) + I_{-q}(f) = (1 + q) • f 0`. -/
theorem fermionicQIntegral_shift_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    q • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      fermionicQIntegral p hp2 q hq f = (1 + q) • f 0 := by
  have hp0 : Tendsto (fun N : ℕ ↦ ((p ^ N : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Nat.cast_pow, norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) ((PadicInt.norm_lt_one_iff_dvd _).mpr dvd_rfl)
  have htwo : (1 + 1 : K) ≠ 0 := by
    simpa only [one_add_one_eq_two] using
      norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hcoeff := ((tendsto_const_nhds (x := 1 + q)).mul (tendsto_pow_pow_prime (p := p) hq)).div
    ((tendsto_const_nhds (x := (1 : K))).add (tendsto_pow_pow_prime (p := p) hq)) htwo
  have hrhs : Tendsto (fun N ↦ (1 + q) • f 0 + ((1 + q) * q ^ (p ^ N) / (1 + q ^ (p ^ N))) •
      (f ((p ^ N : ℕ) : ℤ_[p]) - f 0)) atTop (𝓝 ((1 + q) • f 0)) := by
    simpa only [Pi.div_apply, Function.comp_def, sub_self, smul_zero, add_zero] using
      tendsto_const_nhds.add (hcoeff.smul
        (((f.continuous.tendsto 0).comp hp0).sub (tendsto_const_nhds (x := f 0))))
  exact tendsto_nhds_unique (((tendsto_fermionicQSum hp2 hq _).const_smul q).add
    (tendsto_fermionicQSum hp2 hq f)) (hrhs.congr
      fun N ↦ (fermionicQSum_shift_relation hp2 (one_add_pow_ne_zero hp2 hq (p ^ N)) f).symm)

/-- Iterated $m$-step $q$-shift relation for Kim's fermionic $p$-adic $q$-integral. -/
theorem fermionicQIntegral_add_natCast (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) (m : ℕ) :
    (-q) ^ m • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + m, by fun_prop⟩) +
      (1 + q) • ∑ j ∈ Finset.range m, (-q) ^ j • f (j : ℤ_[p]) =
      fermionicQIntegral p hp2 q hq f := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero,
      show f.comp ⟨fun x ↦ x + ((0 : ℕ) : ℤ_[p]), by fun_prop⟩ = f by ext x; simp]
  | succ m ih =>
    let gm : C(ℤ_[p], E) := f.comp ⟨fun x ↦ x + m, by fun_prop⟩
    have hstep : (-q) ^ (m + 1) • fermionicQIntegral p hp2 q hq
          (f.comp ⟨fun x ↦ x + ((m + 1 : ℕ) : ℤ_[p]), by fun_prop⟩) +
        (-q) ^ m • ((1 + q) • f (m : ℤ_[p])) = (-q) ^ m • fermionicQIntegral p hp2 q hq gm := by
      rw [pow_succ', neg_mul, neg_smul, ← smul_smul q ((-q) ^ m), smul_comm q ((-q) ^ m),
        ← show gm.comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
            f.comp ⟨fun x ↦ x + ((m + 1 : ℕ) : ℤ_[p]), by fun_prop⟩ by
          ext x; simp [gm, add_assoc, add_comm (1 : ℤ_[p])],
        show f (m : ℤ_[p]) = gm 0 by simp [gm], ← fermionicQIntegral_shift_eq hp2 hq gm, smul_add]
      abel
    rw [Finset.sum_range_succ, smul_add, smul_comm (1 + q) ((-q) ^ m), ← add_assoc,
      add_right_comm _ ((1 + q) • _), hstep]; exact ih

/-- Exact $q \leftrightarrow q^{-1}$ reflection identity `I_{-q⁻¹}(f) = I_{-q}(f(-1 - ·))`. -/
theorem fermionicQIntegral_inv (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) f =
      fermionicQIntegral p hp2 q hq (f.comp ⟨fun ξ ↦ -1 - ξ, by fun_prop⟩) := by
  let g : C(ℤ_[p], E) := f.comp ⟨fun ξ ↦ -1 - ξ, by fun_prop⟩
  refine sub_eq_zero.mp (tendsto_nhds_unique ((tendsto_fermionicQSum hp2
    (norm_inv_sub_one_lt_one hq) f).sub (tendsto_fermionicQSum hp2 hq g)) ?_)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
  refine ⟨N₀, fun N hN ↦ ?_⟩; set M := p ^ N
  rw [fermionicQSum_inv_eq hp2 hq f N, fermionicQSum_def, dist_zero_right, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, norm_div_one_add_pow_eq_one hp2 hq M, one_mul]
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun η hη ↦ ?_
    ).trans_lt (half_lt_self hε)
  have hηlt : η < M := Finset.mem_range.mp hη
  rw [← smul_sub, norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq,
    one_pow, one_mul, ← dist_eq_norm]
  simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  refine (hδf ?_).le
  have hcast : ((M - 1 - η : ℕ) : ℤ_[p]) - (-1 - (η : ℤ_[p])) = (p : ℤ_[p]) ^ N := by
    have hsub : ((M - 1 - η : ℕ) : ℤ_[p]) + ((1 + η : ℕ) : ℤ_[p]) = ((p ^ N : ℕ) : ℤ_[p]) :=
      by exact_mod_cast (by omega : (M - 1 - η : ℕ) + (1 + η) = p ^ N)
    push_cast at hsub ⊢; linear_combination hsub
  rw [dist_eq_norm, hcast, PadicInt.norm_p_pow]
  exact (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le)
    (by omega : (-N : ℤ) ≤ -N₀)).trans_lt hN₀

/-- Definitional unfolding of `PadicInt.fermionicQMeasure`. -/
theorem fermionicQMeasure_def (hp2 : p ≠ 2) [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1) :
    fermionicQMeasure p hp2 q hq =
      AbstractMeasure.toCLMEquiv.symm (fermionicQIntegral p hp2 q hq) := rfl

/-- Evaluating `PadicInt.fermionicQMeasure` on `f` agrees with `PadicInt.fermionicQIntegral`. -/
@[simp, grind =] theorem fermionicQMeasure_apply (hp2 : p ≠ 2) [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], K)) :
    fermionicQMeasure p hp2 q hq f = fermionicQIntegral p hp2 q hq f :=
  AbstractMeasure.coe_symm_toCLMEquiv _ f

/-- Norm bound `‖fermionicQMeasure p hp2 q hq f‖ ≤ ‖f‖`. -/
theorem norm_fermionicQMeasure_apply_le (hp2 : p ≠ 2) [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], K)) : ‖fermionicQMeasure p hp2 q hq f‖ ≤ ‖f‖ := by
  rw [fermionicQMeasure_apply]; exact norm_fermionicQIntegral_le hp2 hq f

end FermionicIntegralAPI

/-! ### 4. Continuous Mahler $p$-adic $q$-powers, $q$-brackets, and geometric Kim integrals -/

section PadicQDefs

private lemma norm_mahler_mul_pow_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (u : K) (m k : ℕ) (x : ℤ_[p]) :
    ‖TauCeti.padicIntAlgebraMap p K (mahler m x) * (u - 1) ^ k‖ ≤ ‖u - 1‖ ^ k := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity)
    (TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le _)

private lemma continuous_mahler_series {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (s : ℕ) :
    Continuous fun x : ℤ_[p] ↦
      ∑' k : ℕ, TauCeti.padicIntAlgebraMap p K (mahler (k + s) x) * (u - 1) ^ k :=
  continuous_tsum (fun k ↦ ((TauCeti.continuous_padicIntAlgebraMap
    (continuous_algebraMap ℚ_[p] K)).comp (mahler (k + s)).continuous
    ).mul continuous_const) (summable_geometric_of_lt_one (norm_nonneg _) hu) fun k x ↦
    norm_mahler_mul_pow_le u (k + s) k x

/-- Continuous $p$-adic $q$-power $x \mapsto u^x = \sum_{k=0}^\infty \binom{x}{k}(u - 1)^k$ in
`C(ℤ_[p], K)` for `‖u - 1‖ < 1`. -/
noncomputable def padicQPow (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) :
    C(ℤ_[p], K) :=
  ⟨fun x ↦ ∑' k : ℕ, TauCeti.padicIntAlgebraMap p K (mahler k x) * (u - 1) ^ k,
    by exact continuous_mahler_series u hu 0⟩

/-- Continuous $p$-adic $q$-bracket $x \mapsto [x]_u = \sum_{k=0}^\infty \binom{x}{k+1}(u - 1)^k$
in `C(ℤ_[p], K)` for `‖u - 1‖ < 1`. -/
noncomputable def padicQBracket (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) :
    C(ℤ_[p], K) :=
  ⟨fun x ↦ ∑' k : ℕ, TauCeti.padicIntAlgebraMap p K (mahler (k + 1) x) * (u - 1) ^ k,
    by exact continuous_mahler_series u hu 1⟩

end PadicQDefs

section PadicQPowerAndBracket

private lemma sum_choose_succ_mul_sub_one_pow {A : Type*} [CommRing A] (u : A) (n : ℕ) :
    ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * (u - 1) ^ k =
      ∑ i ∈ Finset.range n, u ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : A) * (u - 1) ^ k =
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * (u - 1) ^ k := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, zero_mul, add_zero]
    have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : A) * (u - 1) ^ k = u ^ n := by
      rw [← sub_add_cancel u 1, add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm, sub_add_cancel]
    rw [Finset.sum_range_succ (f := fun i ↦ u ^ i), ← ih, ← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]

private lemma eq_of_eq_natCast {f g : ℤ_[p] → K} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n : ℕ, f n = g n) (x : ℤ_[p]) : f x = g x :=
  congrFun (PadicInt.denseRange_natCast.equalizer hf hg (funext h)) x

private lemma eq_of_eq_natCast₂ {f g : ℤ_[p] × ℤ_[p] → K} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ m n : ℕ, f (m, n) = g (m, n)) (x y : ℤ_[p]) : f (x, y) = g (x, y) :=
  congrFun ((PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast).equalizer
    hf hg (funext fun ⟨m, n⟩ ↦ h m n)) (x, y)

variable [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Pointwise evaluation of `PadicInt.padicQPow` as a convergent Mahler binomial series. -/
theorem padicQPow_apply (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    padicQPow p u hu x = ∑' k : ℕ, TauCeti.padicIntAlgebraMap p K (mahler k x) * (u - 1) ^ k := rfl

/-- Uniform convergence of partial sums of the Mahler series defining `PadicInt.padicQPow`. -/
theorem tendstoUniformly_padicQPow (u : K) (hu : ‖u - 1‖ < 1) :
    TendstoUniformly
      (fun N x ↦ ∑ k ∈ Finset.range N, TauCeti.padicIntAlgebraMap p K (mahler k x) * (u - 1) ^ k)
      (padicQPow p u hu) atTop :=
  tendstoUniformly_tsum_nat (summable_geometric_of_lt_one (norm_nonneg _) hu) fun k x ↦
    norm_mahler_mul_pow_le u k k x

/-- Specialization of `PadicInt.padicQPow` at a natural number `n : ℕ` equals `u ^ n`. -/
@[simp, grind =]
theorem padicQPow_natCast (u : K) (hu : ‖u - 1‖ < 1) (n : ℕ) :
    padicQPow p u hu (n : ℤ_[p]) = u ^ n := by
  rw [padicQPow_apply, tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [← sub_add_cancel u 1, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mahler_natCast_eq, map_natCast, one_pow, mul_one, mul_comm, sub_add_cancel]
  · intro k hk
    rw [mahler_natCast_eq, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk),
      Nat.cast_zero, map_zero, zero_mul]

/-- Base evaluation `padicQPow p u hu 0 = 1`. -/
@[simp, grind =] theorem padicQPow_zero (u : K) (hu : ‖u - 1‖ < 1) : padicQPow p u hu 0 = 1 := by
  simpa only [Nat.cast_zero, pow_zero] using padicQPow_natCast (p := p) u hu 0

/-- Evaluation `padicQPow p u hu 1 = u`. -/
@[simp, grind =] theorem padicQPow_one_right (u : K) (hu : ‖u - 1‖ < 1) :
    padicQPow p u hu 1 = u := by
  simpa only [Nat.cast_one, pow_one] using padicQPow_natCast (p := p) u hu 1

/-- Specialization `padicQPow p 1 hu x = 1` at `u = 1`. -/
@[simp, grind =] theorem padicQPow_one_left {hu : ‖(1 : K) - 1‖ < 1} (x : ℤ_[p]) :
    padicQPow p (1 : K) hu x = 1 := by
  rw [padicQPow_apply, tsum_eq_single 0 (fun k hk ↦ by simp [sub_self, zero_pow hk])]
  simp [mahler_apply]

/-- Additive-to-multiplicative law for `PadicInt.padicQPow`. -/
theorem padicQPow_add (u : K) (hu : ‖u - 1‖ < 1) (x y : ℤ_[p]) :
    padicQPow p u hu (x + y) = padicQPow p u hu x * padicQPow p u hu y :=
  eq_of_eq_natCast₂ (f := fun z ↦ padicQPow p u hu (z.1 + z.2))
    (g := fun z ↦ padicQPow p u hu z.1 * padicQPow p u hu z.2) (by fun_prop) (by fun_prop)
    (fun m n ↦ by simp [← Nat.cast_add, pow_add]) x y

/-- Negation law `padicQPow p u hu (-x) = (padicQPow p u hu x)⁻¹`. -/
@[simp] theorem padicQPow_neg (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    padicQPow p u hu (-x) = (padicQPow p u hu x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← padicQPow_add, neg_add_cancel, padicQPow_zero])

/-- Nonvanishing of `padicQPow p u hu x` for every `x : ℤ_[p]`. -/
theorem padicQPow_ne_zero (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) : padicQPow p u hu x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← padicQPow_add, add_neg_cancel, padicQPow_zero])

/-- Specialization of `PadicInt.padicQPow` at any integer `m : ℤ` equals `u ^ m`. -/
@[simp, grind =] theorem padicQPow_intCast (u : K) (hu : ‖u - 1‖ < 1) (m : ℤ) :
    padicQPow p u hu (m : ℤ_[p]) = u ^ m := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using
      padicQPow_natCast (p := p) u hu n
  | negSucc n => simp only [Int.cast_negSucc, zpow_negSucc]; rw [padicQPow_neg, padicQPow_natCast]

/-- Natural-power base law `padicQPow p (u ^ n) hn x = (padicQPow p u hu x) ^ n`. -/
theorem padicQPow_mul_exp {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) {hn : ‖u ^ n - 1‖ < 1} (x : ℤ_[p]) :
    padicQPow p (u ^ n) hn x = (padicQPow p u hu x) ^ n :=
  eq_of_eq_natCast (f := padicQPow p (u ^ n) hn) (g := fun z ↦ (padicQPow p u hu z) ^ n)
    (by fun_prop) (by fun_prop) (fun m ↦ by simp [← pow_mul, mul_comm n m]) x

/-- Base-inversion law `padicQPow p u⁻¹ hu' x = (padicQPow p u hu x)⁻¹`. -/
theorem padicQPow_inv {u : K} (hu : ‖u - 1‖ < 1) {hu' : ‖u⁻¹ - 1‖ < 1} (x : ℤ_[p]) :
    padicQPow p u⁻¹ hu' x = (padicQPow p u hu x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| eq_of_eq_natCast (f := fun z ↦ padicQPow p u⁻¹ hu' z *
    padicQPow p u hu z) (g := fun _ ↦ 1) (by fun_prop) continuous_const
    (fun m ↦ by
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      simp [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hu0)])
    x

/-- Integer-power base scaling law `padicQPow p (u ^ m) hm x = padicQPow p u hu (m * x)`. -/
theorem padicQPow_zpow_left {u : K} (hu : ‖u - 1‖ < 1) (m : ℤ) {hm : ‖u ^ m - 1‖ < 1} (x : ℤ_[p]) :
    padicQPow p (u ^ m) hm x = padicQPow p u hu (m * x) :=
  eq_of_eq_natCast (f := padicQPow p (u ^ m) hm) (g := fun z ↦ padicQPow p u hu (m * z))
    (by fun_prop) (by fun_prop) (fun n ↦ by
      rw [padicQPow_natCast, ← Int.cast_natCast n, ← Int.cast_mul, padicQPow_intCast,
        zpow_mul, zpow_natCast]) x

/-- Pointwise evaluation of `PadicInt.padicQBracket` as a convergent shifted Mahler series. -/
theorem padicQBracket_apply (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    padicQBracket p u hu x =
      ∑' k : ℕ, TauCeti.padicIntAlgebraMap p K (mahler (k + 1) x) * (u - 1) ^ k := rfl

/-- Uniform convergence of partial sums of the Mahler series defining `PadicInt.padicQBracket`. -/
theorem tendstoUniformly_padicQBracket (u : K) (hu : ‖u - 1‖ < 1) :
    TendstoUniformly (fun N x ↦
        ∑ k ∈ Finset.range N, TauCeti.padicIntAlgebraMap p K (mahler (k + 1) x) * (u - 1) ^ k)
      (padicQBracket p u hu) atTop :=
  tendstoUniformly_tsum_nat (summable_geometric_of_lt_one (norm_nonneg _) hu) fun k x ↦
    norm_mahler_mul_pow_le u (k + 1) k x

/-- Specialization of `PadicInt.padicQBracket` at `n : ℕ` equals `∑ i ∈ Finset.range n, u ^ i`. -/
@[simp, grind =] theorem padicQBracket_natCast (u : K) (hu : ‖u - 1‖ < 1) (n : ℕ) :
    padicQBracket p u hu (n : ℤ_[p]) = ∑ i ∈ Finset.range n, u ^ i := by
  rw [padicQBracket_apply, tsum_eq_sum (s := Finset.range n)]
  · simpa only [mahler_natCast_eq, map_natCast] using sum_choose_succ_mul_sub_one_pow u n
  · intro k hk
    rw [mahler_natCast_eq, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega),
      Nat.cast_zero, map_zero, zero_mul]

/-- Base evaluation `padicQBracket p u hu 0 = 0`. -/
@[simp, grind =] theorem padicQBracket_zero (u : K) (hu : ‖u - 1‖ < 1) :
    padicQBracket p u hu 0 = 0 := by
  simpa only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty] using
    padicQBracket_natCast (p := p) u hu 0

/-- Evaluation `padicQBracket p u hu 1 = 1`. -/
@[simp, grind =] theorem padicQBracket_one_right (u : K) (hu : ‖u - 1‖ < 1) :
    padicQBracket p u hu 1 = 1 := by
  simpa only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, pow_zero] using
    padicQBracket_natCast (p := p) u hu 1

/-- Specialization `padicQBracket p 1 hu x = TauCeti.padicIntAlgebraMap p K x` at `u = 1`. -/
@[simp, grind =] theorem padicQBracket_one_left {hu : ‖(1 : K) - 1‖ < 1} (x : ℤ_[p]) :
    padicQBracket p (1 : K) hu x = TauCeti.padicIntAlgebraMap p K x := by
  rw [padicQBracket_apply, tsum_eq_single 0 (fun k hk ↦ by simp [sub_self, zero_pow hk])]
  simp [mahler_apply]

/-- Telescoping identity `(1 - u) * padicQBracket p u hu x = 1 - padicQPow p u hu x`. -/
theorem one_sub_mul_padicQBracket (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    (1 - u) * padicQBracket p u hu x = 1 - padicQPow p u hu x :=
  eq_of_eq_natCast (f := fun z ↦ (1 - u) * padicQBracket p u hu z)
    (g := fun z ↦ 1 - padicQPow p u hu z) (by fun_prop) (by fun_prop)
    (fun n ↦ by simp only [padicQBracket_natCast, padicQPow_natCast, mul_neg_geom_sum]) x

/-- Addition law for `PadicInt.padicQBracket`. -/
theorem padicQBracket_add (u : K) (hu : ‖u - 1‖ < 1) (x y : ℤ_[p]) :
    padicQBracket p u hu (x + y) =
      padicQBracket p u hu x + padicQPow p u hu x * padicQBracket p u hu y :=
  eq_of_eq_natCast₂ (f := fun z ↦ padicQBracket p u hu (z.1 + z.2))
    (g := fun z ↦ padicQBracket p u hu z.1 + padicQPow p u hu z.1 * padicQBracket p u hu z.2)
    (by fun_prop) (by fun_prop) (fun m n ↦ by
      simp only [← Nat.cast_add, padicQBracket_natCast, padicQPow_natCast,
        Finset.sum_range_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ pow_add u m i) x y

/-- Unit-shift recurrence `padicQBracket p u hu (x + 1) = 1 + u * padicQBracket p u hu x`. -/
theorem padicQBracket_succ (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    padicQBracket p u hu (x + 1) = 1 + u * padicQBracket p u hu x := by
  rw [add_comm, padicQBracket_add, padicQBracket_one_right, padicQPow_one_right]

/-- Negation law for `PadicInt.padicQBracket`. -/
theorem padicQBracket_neg (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    padicQBracket p u hu (-x) = -(padicQPow p u hu (-x) * padicQBracket p u hu x) := by
  have h := padicQBracket_add (p := p) u hu (-x) x
  rw [neg_add_cancel, padicQBracket_zero] at h; exact eq_neg_of_add_eq_zero_left h.symm

/-- Specialization of `PadicInt.padicQBracket` at `m : ℤ`. -/
@[simp, grind =] theorem padicQBracket_intCast (u : K) (hu : ‖u - 1‖ < 1) (m : ℤ) :
    padicQBracket p u hu (m : ℤ_[p]) =
      if 0 ≤ m then ∑ i ∈ Finset.range m.toNat, u ^ i
      else -(u ^ m * ∑ i ∈ Finset.range (-m).toNat, u ^ i) := by
  split_ifs with hm
  · rw [show (m : ℤ_[p]) = (m.toNat : ℤ_[p]) by exact_mod_cast (Int.toNat_of_nonneg hm).symm,
      padicQBracket_natCast]
  · have hcast : (m : ℤ_[p]) = -(((-m).toNat : ℕ) : ℤ_[p]) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [hcast, padicQBracket_neg, padicQBracket_natCast, ← hcast, padicQPow_intCast]

/-- Inversion-base identity `padicQBracket p u⁻¹ hu' x = -u * padicQBracket p u hu (-x)`. -/
theorem padicQBracket_inv {u : K} (hu : ‖u - 1‖ < 1) {hu' : ‖u⁻¹ - 1‖ < 1} (x : ℤ_[p]) :
    padicQBracket p u⁻¹ hu' x = -u * padicQBracket p u hu (-x) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  by_cases hu1 : u = 1
  · subst hu1; simp only [inv_one, padicQBracket_one_left, map_neg, neg_mul, one_mul, neg_neg]
  · refine mul_left_cancel₀ (sub_ne_zero.mpr (inv_ne_one.mpr hu1).symm) ?_
    rw [one_sub_mul_padicQBracket, padicQPow_inv hu x, ← padicQPow_neg,
      ← one_sub_mul_padicQBracket u hu (-x), ← mul_assoc]
    congr 1; rw [sub_mul, one_mul, mul_neg, inv_mul_cancel₀ hu0,
      sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- Reflection identity `padicQBracket p u⁻¹ hu' (1 - x) = -u * padicQBracket p u hu (x - 1)`. -/
theorem padicQBracket_inv_one_sub {u : K} (hu : ‖u - 1‖ < 1) {hu' : ‖u⁻¹ - 1‖ < 1} (x : ℤ_[p]) :
    padicQBracket p u⁻¹ hu' (1 - x) = -u * padicQBracket p u hu (x - 1) := by
  rw [padicQBracket_inv hu (1 - x), neg_sub]

/-- Complementary reflection identity
`padicQBracket p u⁻¹ hu' (1 - x) = 1 - padicQBracket p u hu x`. -/
theorem padicQBracket_one_sub_inv {u : K} (hu : ‖u - 1‖ < 1) {hu' : ‖u⁻¹ - 1‖ < 1} (x : ℤ_[p]) :
    padicQBracket p u⁻¹ hu' (1 - x) = 1 - padicQBracket p u hu x := by
  have h := padicQBracket_succ (p := p) u hu (x - 1)
  rw [sub_add_cancel] at h
  rw [padicQBracket_inv_one_sub hu x]
  linear_combination h

variable [IsUltrametricDist K]

/-- **Geometric Kim integral**: `fermionicQIntegral p hp2 q hq (padicQPow p c hc) = (1+q)/(1+qc)`.
-/
theorem fermionicQIntegral_padicQPow (hp2 : p ≠ 2) {q c : K} (hq : ‖q - 1‖ < 1) (hc : ‖c - 1‖ < 1) :
    fermionicQIntegral p hp2 q hq (padicQPow p c hc) = (1 + q) / (1 + q * c) := by
  have hdiff := fermionicQIntegral_shift_eq hp2 hq (padicQPow p c hc)
  rw [show (padicQPow p c hc).comp ⟨fun x ↦ x + 1, by fun_prop⟩ = c • padicQPow p c hc by
      ext x; simp [padicQPow_add, mul_comm], map_smul, padicQPow_zero] at hdiff
  refine eq_div_of_mul_eq (by
    simpa only [zpow_one] using one_add_zpow_ne_zero hp2 (norm_mul_sub_one_lt_one hq hc) 1) ?_
  rw [mul_comm]; simp only [smul_eq_mul, mul_one] at hdiff; linear_combination hdiff

/-- Closed-form Kim fermionic $p$-adic $q$-integral of `padicQBracket`: `-q / (1 + q * c)`. -/
theorem fermionicQIntegral_padicQBracket (hp2 : p ≠ 2) {q c : K} (hq : ‖q - 1‖ < 1)
    (hc : ‖c - 1‖ < 1) :
    fermionicQIntegral p hp2 q hq (padicQBracket p c hc) = -q / (1 + q * c) := by
  have hdiff := fermionicQIntegral_shift_eq hp2 hq (padicQBracket p c hc)
  rw [show (padicQBracket p c hc).comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
        ContinuousMap.const ℤ_[p] (1 : K) + c • padicQBracket p c hc by
      ext x; simp [padicQBracket_succ],
    map_add, map_smul, fermionicQIntegral_const, padicQBracket_zero] at hdiff
  refine eq_div_of_mul_eq (by
    simpa only [zpow_one] using one_add_zpow_ne_zero hp2 (norm_mul_sub_one_lt_one hq hc) 1) ?_
  rw [mul_comm]; simp only [smul_eq_mul, mul_zero] at hdiff; linear_combination hdiff

end PadicQPowerAndBracket

/-! ### 5. Nontrivial $3$-adic witnesses and the $p = 2$ obstruction -/

section Witnesses

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- Nontrivial `ℚ_[3]` witness: at `q = c = 4`, `I_{-4}(4^·) = 5 / 17 ≠ 1`. -/
theorem fermionicQIntegral_padicQPow_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (padicQPow 3 (4 : ℚ_[3]) hq) = 5 / 17 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (padicQPow 3 (4 : ℚ_[3]) hq) ≠ 1 := by
  have h := (fermionicQIntegral_padicQPow (p := 3) (by decide) norm_four_sub_one_padic_three
    norm_four_sub_one_padic_three).trans (by norm_num : (1 + (4 : ℚ_[3])) / (1 + 4 * 4) = 5 / 17)
  exact ⟨norm_four_sub_one_padic_three, h, by rw [h]; norm_num⟩

/-- Normalization witness in `ℚ_[3]`: at `q = 4`, `c = 1`, `I_{-4}(1^·) = 1`. -/
theorem fermionicQIntegral_padicQPow_three_four_one :
    ∃ (hq : ‖(4 : ℚ_[3]) - 1‖ < 1) (hc : ‖(1 : ℚ_[3]) - 1‖ < 1),
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (padicQPow 3 (1 : ℚ_[3]) hc) = 1 :=
  ⟨norm_four_sub_one_padic_three, by simp,
    (fermionicQIntegral_padicQPow (p := 3) (by decide) norm_four_sub_one_padic_three _).trans
      (by norm_num)⟩

/-- Sharpness at `p = 2`: `‖(3 : ℚ_[2]) - 1‖ < 1`, yet `‖1 + 3‖ = 1 / 4 < 1`. -/
theorem norm_one_add_three_padic_two : ‖(3 : ℚ_[2]) - 1‖ < 1 ∧ ‖1 + (3 : ℚ_[2])‖ = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [show (3 : ℚ_[2]) - 1 = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num
  · rw [show 1 + (3 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 2 by norm_num, norm_pow, Padic.norm_p]; norm_num

/-- Sharpness at `p = 2`: `‖(-1 : ℚ_[2]) - 1‖ < 1`, yet `1 + (-1 : ℚ_[2]) = 0`. -/
theorem one_add_neg_one_padic_two : ‖(-1 : ℚ_[2]) - 1‖ < 1 ∧ 1 + (-1 : ℚ_[2]) = 0 := by
  refine ⟨?_, add_neg_cancel 1⟩
  rw [show (-1 : ℚ_[2]) - 1 = -((2 : ℕ) : ℚ_[2]) by norm_num, norm_neg, Padic.norm_p]; norm_num

end Witnesses

end PadicInt
