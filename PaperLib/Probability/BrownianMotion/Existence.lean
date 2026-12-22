module

public import Mathlib.Probability.BrownianMotion.Basic
public import PaperLib.Probability.BrownianMotion.Multivariate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Probability.BrownianMotion.Countable
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Process.Kolmogorov.Edges

/-!
# Existence of continuous one-dimensional and multivariate Brownian motion

This module constructs an everywhere-continuous standard one-dimensional Brownian motion starting
identically at `0` from the countable Gaussian skeleton on nonnegative dyadic rationals via
Kolmogorov–Chentsov dyadic chaining, and takes finite products of independent copies to obtain an
everywhere-continuous standard `ι`-dimensional filtered Brownian motion.

## Main results

* `PaperLib.Probability.exists_continuous_isBrownianReal`: existence of a probability space
  carrying an everywhere-continuous standard one-dimensional Brownian motion with `W 0 ω = 0` for
  every sample point `ω`.
* `PaperLib.Probability.exists_continuous_isFilteredBrownian_standard`: existence of a filtered
  probability space carrying an everywhere-continuous standard `ι`-dimensional filtered Brownian
  motion (`K = 1`) with `B 0 ω = 0` for every sample point `ω`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd edition, Springer,
  1991, Chapter 2, §2.2, doi:10.1007/978-1-4612-0949-2.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd edition, Springer, 1999,
  Chapter I, §2, doi:10.1007/978-3-662-06400-9.
* Xinyu Wu, *A Stochastic Calculus Approach to the Oracle Separation of BQP and PH*,
  doi:10.4086/toc.2022.v018a017 (2022) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal Nat

namespace PaperLib.Probability

/-! ### Dyadic skeleton and deterministic dyadic chaining -/

/-- Nonnegative dyadic rationals in `ℝ≥0`. -/
private def dyadicSet : Set ℝ≥0 :=
  {t | ∃ (m n : ℕ), t = (m : ℝ≥0) / (2 : ℝ≥0) ^ n}

private lemma countable_dyadicSet : dyadicSet.Countable := by
  have heq : dyadicSet = Set.range (fun p : ℕ × ℕ ↦ (p.1 : ℝ≥0) / (2 : ℝ≥0) ^ p.2) := by
    ext t
    simp [dyadicSet, eq_comm]
  rw [heq]
  exact Set.countable_range _

private lemma zero_mem_dyadicSet : (0 : ℝ≥0) ∈ dyadicSet :=
  ⟨0, 0, by simp⟩

private lemma dyadicPoint_mem (m n : ℕ) : ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ dyadicSet :=
  ⟨m, n, rfl⟩

private def dyadicPt (m n : ℕ) : dyadicSet :=
  ⟨(m : ℝ≥0) / (2 : ℝ≥0) ^ n, dyadicPoint_mem m n⟩

private lemma dyadicPt_mul_two (m n : ℕ) : dyadicPt (2 * m) (n + 1) = dyadicPt m n := by
  ext
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  rw [mul_div_mul_left _ _ (two_ne_zero)]

private lemma dyadicPt_mul_pow_two (m n k : ℕ) :
    dyadicPt (m * 2 ^ k) (n + k) = dyadicPt m n := by
  ext
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [mul_div_mul_right _ _ (pow_ne_zero k two_ne_zero)]

/-- Floor dyadic approximation `⌊t · 2^n⌋ / 2^n` of `t : ℝ≥0`. -/
private def dyadicFloor (n : ℕ) (t : ℝ≥0) : dyadicSet :=
  dyadicPt ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ n

private lemma dyadicFloor_zero (n : ℕ) : dyadicFloor n 0 = dyadicPt 0 0 := by
  ext
  simp [dyadicFloor, dyadicPt]

private lemma dyadicFloor_coe_le (n : ℕ) (t : ℝ≥0) : ((dyadicFloor n t).val : ℝ) ≤ t := by
  simp only [dyadicFloor, dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat]
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private lemma sub_dyadicFloor_lt (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - ((dyadicFloor n t).val : ℝ) < (1 / 2 : ℝ) ^ n := by
  simp only [dyadicFloor, dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, one_div, inv_pow]
  have h := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ n)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← lt_div_iff₀ h2] at h
  rw [add_div, one_div] at h
  linarith

private lemma tendsto_dyadicFloor (t : ℝ≥0) :
    Tendsto (fun n ↦ ((dyadicFloor n t).val : ℝ)) atTop (𝓝 (t : ℝ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (dyadicFloor_coe_le n t))]
  exact (sub_dyadicFloor_lt n t).le

private lemma dyadicFloor_eventually_eq (d : dyadicSet) :
    ∀ᶠ n in atTop, dyadicFloor n d.val = d := by
  rcases d with ⟨t, m, k, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  ext
  simp only [dyadicFloor, dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  have hmul : ((m : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ n = ((m * 2 ^ (n - k) : ℕ) : ℝ) := by
    rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    push_cast
    ring
  rw [hmul, Nat.floor_natCast]
  have hpowN : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := hpow
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpowN,
    mul_div_mul_right _ _ (by positivity)]

/-- Chaining step: if adjacent dyadic increments at level `j` up to `M` are bounded by `C * θ ^ j`,
then any two dyadic points `k / 2^(N + L)` and `m / 2^(N + L)` in `[0, M]` with `k ≤ m ≤ k + 2^L`
differ by at most `2 * C * ∑_{j=N}^{N+L} θ^j`. -/
private lemma dyadic_chaining_aux {f : dyadicSet → ℝ} {M : ℕ} {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hedge : ∀ n (i : ℕ), i < M * 2 ^ n →
      |f (dyadicPt (i + 1) n) - f (dyadicPt i n)| ≤ C * θ ^ n) :
    ∀ (L N k m : ℕ), k ≤ m → m ≤ k + 2 ^ L → m ≤ M * 2 ^ (N + L) →
      |f (dyadicPt m (N + L)) - f (dyadicPt k (N + L))| ≤
        2 * C * ∑ j ∈ Finset.Icc N (N + L), θ ^ j := by
  intro L
  induction L with
  | zero =>
    intro N k m hkm hmk hmM
    simp only [Nat.add_zero, pow_zero, Finset.Icc_self, Finset.sum_singleton] at *
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp only [sub_self, abs_zero]
      positivity
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      have h1 := hedge N k (by omega)
      have hnn : 0 ≤ C * θ ^ N := by positivity
      linarith
  | succ L ih =>
    intro N k m hkm hmk hmM
    have hsum : ∑ j ∈ Finset.Icc N (N + (L + 1)), θ ^ j =
        (∑ j ∈ Finset.Icc N (N + L), θ ^ j) + θ ^ (N + L + 1) := by
      have h1 : Finset.Icc N (N + (L + 1)) = insert (N + L + 1) (Finset.Icc N (N + L)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp), add_comm]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc N (N + L), θ ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hθ _
    by_cases hshort : m ≤ k + 1
    · rcases eq_or_lt_of_le hkm with rfl | hlt
      · simp only [sub_self, abs_zero]
        rw [hsum]
        positivity
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        have h1 := hedge (N + L + 1) k (by rw [← Nat.add_assoc] at hmM; omega)
        rw [hsum, show N + (L + 1) = N + L + 1 by omega]
        have hnn : 0 ≤ C * θ ^ (N + L + 1) := by positivity
        nlinarith
    · -- General step: round `k` up to even `2 * k'` and `m` down to even `2 * m'`.
      set k' := (k + 1) / 2
      set m' := m / 2
      have hk'_lo : k ≤ 2 * k' := by omega
      have hk'_hi : 2 * k' ≤ k + 1 := by omega
      have hm'_lo : 2 * m' ≤ m := by omega
      have hm'_hi : m ≤ 2 * m' + 1 := by omega
      have hkm' : k' ≤ m' := by omega
      have hmk' : m' ≤ k' + 2 ^ L := by
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        omega
      have hm'M : m' ≤ M * 2 ^ (N + L) := by
        have h2 : M * 2 ^ (N + (L + 1)) = 2 * (M * 2 ^ (N + L)) := by
          rw [show N + (L + 1) = (N + L) + 1 by omega, pow_succ']
          ring
        omega
      have hmid := ih N k' m' hkm' hmk' hm'M
      have hleft : |f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1))| ≤
          C * θ ^ (N + L + 1) := by
        by_cases heq : 2 * k' = k
        · simp only [heq, sub_self, abs_zero]
          positivity
        · have hstep : 2 * k' = k + 1 := by omega
          rw [hstep]
          exact hedge (N + L + 1) k (by rw [← Nat.add_assoc] at hmM; omega)
      have hright : |f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))| ≤
          C * θ ^ (N + L + 1) := by
        by_cases heq : m = 2 * m'
        · simp only [heq, sub_self, abs_zero]
          positivity
        · have hstep : m = 2 * m' + 1 := by omega
          rw [hstep]
          exact hedge (N + L + 1) (2 * m') (by rw [← Nat.add_assoc] at hmM; omega)
      have htri : |f (dyadicPt m (N + L + 1)) - f (dyadicPt k (N + L + 1))| ≤
          |f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))| +
          |f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1))| +
          |f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1))| := by
        calc |f (dyadicPt m (N + L + 1)) - f (dyadicPt k (N + L + 1))|
            = |(f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))) +
                ((f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1))) +
                (f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1))))| := by
              congr 1; ring
          _ ≤ |f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))| +
                |(f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1))) +
                (f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1)))| :=
              abs_add_le _ _
          _ ≤ _ := by
              have h2 := abs_add_le
                (f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1)))
                (f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1)))
              linarith
      rw [dyadicPt_mul_two m' (N + L), dyadicPt_mul_two k' (N + L)] at htri
      rw [dyadicPt_mul_two k' (N + L)] at hleft
      rw [dyadicPt_mul_two m' (N + L)] at hright
      rw [hsum, show N + (L + 1) = N + L + 1 by omega]
      linarith

private lemma dyadic_chaining_dist {f : dyadicSet → ℝ} {M : ℕ} {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hedge : ∀ n (i : ℕ), i < M * 2 ^ n →
      |f (dyadicPt (i + 1) n) - f (dyadicPt i n)| ≤ C * θ ^ n)
    {u v : dyadicSet} (huM : (u.val : ℝ) ≤ M) (hvM : (v.val : ℝ) ≤ M)
    {N : ℕ} (hdist : |(u.val : ℝ) - (v.val : ℝ)| ≤ (1 / 2 : ℝ) ^ N) :
    |f u - f v| ≤ (2 * C / (1 - θ)) * θ ^ N := by
  have hsum_bound (L : ℕ) :
      ∑ j ∈ Finset.Icc N (N + L), θ ^ j ≤ θ ^ N / (1 - θ) := by
    have hshift : ∑ j ∈ Finset.Icc N (N + L), θ ^ j =
        θ ^ N * ∑ r ∈ Finset.range (L + 1), θ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - N) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨N + r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [← pow_add, Nat.add_sub_cancel' hj.1]
    rw [hshift, geom_sum_eq hθ1.ne]
    have h1 : (θ ^ (L + 1) - 1) / (θ - 1) = (1 - θ ^ (L + 1)) / (1 - θ) := by
      field_simp [sub_ne_zero.2 hθ1.ne, sub_ne_zero.2 hθ1.ne']
      ring
    rw [h1, mul_div_assoc', mul_div_right_comm]
    have hpos : 0 < 1 - θ := sub_pos.2 hθ1
    have hle : 1 - θ ^ (L + 1) ≤ 1 := by
      have : 0 ≤ θ ^ (L + 1) := pow_nonneg hθ0 _
      linarith
    have hθN : 0 ≤ θ ^ N / (1 - θ) := div_nonneg (pow_nonneg hθ0 _) hpos.le
    calc θ ^ N / (1 - θ) * (1 - θ ^ (L + 1)) ≤ θ ^ N / (1 - θ) * 1 :=
          mul_le_mul_of_nonneg_left hle hθN
      _ = θ ^ N / (1 - θ) := mul_one _
  -- Represent `u` and `v` at a common dyadic level `N + L`.
  rcases u with ⟨u, mu, nu, rfl⟩
  rcases v with ⟨v, mv, nv, rfl⟩
  set L := max nu nv
  set ku := mu * 2 ^ (N + L - nu)
  set kv := mv * 2 ^ (N + L - nv)
  have hu_eq : (⟨(mu : ℝ≥0) / (2 : ℝ≥0) ^ nu, dyadicPoint_mem mu nu⟩ : dyadicSet) =
      dyadicPt ku (N + L) := by
    have h := dyadicPt_mul_pow_two mu nu (N + L - nu)
    rw [Nat.add_sub_cancel' (by omega : nu ≤ N + L)] at h
    exact h.symm
  have hv_eq : (⟨(mv : ℝ≥0) / (2 : ℝ≥0) ^ nv, dyadicPoint_mem mv nv⟩ : dyadicSet) =
      dyadicPt kv (N + L) := by
    have h := dyadicPt_mul_pow_two mv nv (N + L - nv)
    rw [Nat.add_sub_cancel' (by omega : nv ≤ N + L)] at h
    exact h.symm
  rw [hu_eq] at huM hdist
  rw [hv_eq] at hvM hdist
  have hkuM : ku ≤ M * 2 ^ (N + L) := by
    have huR : (ku : ℝ) / (2 : ℝ) ^ (N + L) ≤ M := by
      simpa [dyadicPt] using huM
    have h' : (ku : ℝ) ≤ (M * 2 ^ (N + L) : ℕ) := by
      push_cast
      exact (div_le_iff₀ (by positivity)).1 huR
    exact_mod_cast h'
  have hkvM : kv ≤ M * 2 ^ (N + L) := by
    have hvR : (kv : ℝ) / (2 : ℝ) ^ (N + L) ≤ M := by
      simpa [dyadicPt] using hvM
    have h' : (kv : ℝ) ≤ (M * 2 ^ (N + L) : ℕ) := by
      push_cast
      exact (div_le_iff₀ (by positivity)).1 hvR
    exact_mod_cast h'
  have hdiff_nat : |(ku : ℝ) - (kv : ℝ)| ≤ (2 ^ L : ℕ) := by
    simp only [dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat] at hdist
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (N + L)),
      div_le_iff₀ (by positivity)] at hdist
    have hpow : (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (N + L) = (2 : ℝ) ^ L := by
      rw [one_div, inv_pow, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hpow] at hdist
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdist
  rw [hu_eq, hv_eq]
  rcases le_total ku kv with hle | hle
  · have hbound : kv ≤ ku + 2 ^ L := by
      have h' : (kv : ℝ) - (ku : ℝ) ≤ (2 ^ L : ℕ) := by linarith [(abs_le.1 hdiff_nat).1]
      have h'' : (kv : ℝ) ≤ ((ku + 2 ^ L : ℕ) : ℝ) := by push_cast at h' ⊢; linarith
      exact_mod_cast h''
    rw [abs_sub_comm]
    calc |f (dyadicPt kv (N + L)) - f (dyadicPt ku (N + L))|
        ≤ 2 * C * ∑ j ∈ Finset.Icc N (N + L), θ ^ j :=
          dyadic_chaining_aux hC hθ0 hedge L N ku kv hle hbound hkvM
      _ ≤ 2 * C * (θ ^ N / (1 - θ)) := by gcongr; exact hsum_bound L
      _ = (2 * C / (1 - θ)) * θ ^ N := by ring
  · have hbound : ku ≤ kv + 2 ^ L := by
      have h' : (ku : ℝ) - (kv : ℝ) ≤ (2 ^ L : ℕ) := by linarith [(abs_le.1 hdiff_nat).2]
      have h'' : (ku : ℝ) ≤ ((kv + 2 ^ L : ℕ) : ℝ) := by push_cast at h' ⊢; linarith
      exact_mod_cast h''
    calc |f (dyadicPt ku (N + L)) - f (dyadicPt kv (N + L))|
        ≤ 2 * C * ∑ j ∈ Finset.Icc N (N + L), θ ^ j :=
          dyadic_chaining_aux hC hθ0 hedge L N kv ku hle hbound hkuM
      _ ≤ 2 * C * (θ ^ N / (1 - θ)) := by gcongr; exact hsum_bound L
      _ = (2 * C / (1 - θ)) * θ ^ N := by ring

/-! ### Existence of everywhere-continuous 1D Brownian motion -/

/-- Decay rate `2^(-1/8)` used in the dyadic chaining construction. -/
private def chainingTheta : ℝ := (1 / 2 : ℝ) ^ (1 / 8 : ℝ)

private lemma chainingTheta_pos : 0 < chainingTheta := by
  unfold chainingTheta
  positivity

private lemma chainingTheta_lt_one : chainingTheta < 1 := by
  unfold chainingTheta
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- The good path event on `dyadicSet → ℝ`: starts at `0` and satisfies a dyadic Hölder edge
bound on `[0, M]` for every `M : ℕ`. -/
private def goodPathSet : Set (dyadicSet → ℝ) :=
  {ω | ω (dyadicPt 0 0) = 0 ∧
    ∀ M : ℕ, ∃ K : ℕ, ∀ n (i : ℕ), i < M * 2 ^ n →
      |ω (dyadicPt (i + 1) n) - ω (dyadicPt i n)| ≤ (K : ℝ) * chainingTheta ^ n}

private lemma measurableSet_goodPathSet : MeasurableSet goodPathSet := by
  have heq : goodPathSet =
      {ω : dyadicSet → ℝ | ω (dyadicPt 0 0) = 0} ∩
      ⋂ M : ℕ, ⋃ K : ℕ, ⋂ n : ℕ, ⋂ i : Fin (M * 2 ^ n),
        {ω : dyadicSet → ℝ |
          |ω (dyadicPt (i.val + 1) n) - ω (dyadicPt i.val n)| ≤ (K : ℝ) * chainingTheta ^ n} := by
    ext ω
    simp only [goodPathSet, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨h0, hM⟩
      refine ⟨h0, fun M ↦ ?_⟩
      obtain ⟨K, hK⟩ := hM M
      exact ⟨K, fun n i ↦ hK n i.val i.isLt⟩
    · rintro ⟨h0, hM⟩
      refine ⟨h0, fun M ↦ ?_⟩
      obtain ⟨K, hK⟩ := hM M
      exact ⟨K, fun n i hi ↦ hK n ⟨i, hi⟩⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_pi_apply (dyadicPt 0 0)) (measurableSet_singleton 0)
  · refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun K ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun i ↦ ?_
    have hm : Measurable (fun ω : dyadicSet → ℝ ↦
        |ω (dyadicPt (i.val + 1) n) - ω (dyadicPt i.val n)|) :=
      continuous_abs.measurable.comp
        ((measurable_pi_apply (dyadicPt (i.val +
            1) n)).sub (measurable_pi_apply (dyadicPt i.val n)))
    exact hm measurableSet_Iic

private lemma cauchySeq_dyadicFloor_of_mem_goodPathSet {ω : dyadicSet → ℝ}
    (hω : ω ∈ goodPathSet) (t : ℝ≥0) :
    CauchySeq (fun n ↦ ω (dyadicFloor n t)) := by
  set M : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have htM : (t : ℝ) ≤ M := by
    push_cast [M]
    exact (Nat.lt_floor_add_one (t : ℝ)).le
  obtain ⟨K, hK⟩ := hω.2 M
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ (2 * (K : ℝ) / (1 - chainingTheta)) * chainingTheta ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one chainingTheta_pos.le chainingTheta_lt_one).const_mul
        (2 * (K : ℝ) / (1 - chainingTheta))
  obtain ⟨N, hN⟩ := (tendsto_order.1 hlim).2 ε hε |>.exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have huM : ((dyadicFloor m t).val : ℝ) ≤ M := (dyadicFloor_coe_le m t).trans htM
  have hvM : ((dyadicFloor n t).val : ℝ) ≤ M := (dyadicFloor_coe_le n t).trans htM
  have hdist : |((dyadicFloor m t).val : ℝ) - ((dyadicFloor n t).val : ℝ)| ≤ (1 / 2 : ℝ) ^ N := by
    have hm1 := dyadicFloor_coe_le m t
    have hm2 := sub_dyadicFloor_lt m t
    have hn1 := dyadicFloor_coe_le n t
    have hn2 := sub_dyadicFloor_lt n t
    have hmN : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hnN : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [abs_le]
    constructor <;> linarith
  exact (dyadic_chaining_dist (Nat.cast_nonneg K) chainingTheta_pos.le chainingTheta_lt_one
    hK huM hvM hdist).trans_lt hN

/-- Continuous extension of a path in `goodPathSet`, extended by `0` outside `goodPathSet`. -/
private def extendGoodPath (t : ℝ≥0) (ω : dyadicSet → ℝ) : ℝ :=
  @ite ℝ (ω ∈ goodPathSet) (Classical.propDecidable _)
    (limUnder atTop (fun n ↦ ω (dyadicFloor n t))) 0

private lemma tendsto_extendGoodPath {ω : dyadicSet → ℝ} (hω : ω ∈ goodPathSet) (t : ℝ≥0) :
    Tendsto (fun n ↦ ω (dyadicFloor n t)) atTop (𝓝 (extendGoodPath t ω)) := by
  have hc := cauchySeq_dyadicFloor_of_mem_goodPathSet hω t
  simpa [extendGoodPath, hω] using hc.tendsto_limUnder

private lemma extendGoodPath_zero (ω : dyadicSet → ℝ) : extendGoodPath 0 ω = 0 := by
  by_cases hω : ω ∈ goodPathSet
  · have ht := tendsto_extendGoodPath hω 0
    have hconst : (fun n ↦ ω (dyadicFloor n 0)) = fun _ ↦ 0 := by
      ext n
      rw [dyadicFloor_zero, hω.1]
    rw [hconst] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  · simp [extendGoodPath, hω]

private lemma extendGoodPath_continuous (ω : dyadicSet → ℝ) :
    Continuous (extendGoodPath · ω) := by
  by_cases hω : ω ∈ goodPathSet
  · rw [continuous_iff_continuousAt]
    intro t
    set M : ℕ := ⌊(t : ℝ)⌋₊ + 2
    obtain ⟨K, hK⟩ := hω.2 M
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ (2 * (K : ℝ) / (1 - chainingTheta)) * chainingTheta ^ N)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one chainingTheta_pos.le chainingTheta_lt_one).const_mul
          (2 * (K : ℝ) / (1 - chainingTheta))
    obtain ⟨N, hN⟩ := (tendsto_order.1 hlim).2 ε hε |>.exists
    refine ⟨min 1 ((1 / 2 : ℝ) ^ (N + 1)), by positivity, fun s hs ↦ ?_⟩
    have hs1 : dist s t < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : dist s t < (1 / 2 : ℝ) ^ (N + 1) := lt_of_lt_of_le hs (min_le_right _ _)
    have hsR : |(s : ℝ) - (t : ℝ)| < (1 / 2 : ℝ) ^ (N + 1) := by
      simpa [NNReal.dist_eq, Real.dist_eq] using hs2
    have htM : (t : ℝ) ≤ M := by
      have := Nat.lt_floor_add_one (t : ℝ)
      have hM : (M : ℝ) = (⌊(t : ℝ)⌋₊ : ℝ) + 2 := by push_cast [M]; ring
      linarith
    have hsM : (s : ℝ) ≤ M := by
      have hs1' : |(s : ℝ) - (t : ℝ)| < 1 := by
        simpa [NNReal.dist_eq, Real.dist_eq] using hs1
      have h1 := (abs_lt.1 hs1').2
      have := Nat.lt_floor_add_one (t : ℝ)
      have hM : (M : ℝ) = (⌊(t : ℝ)⌋₊ : ℝ) + 2 := by push_cast [M]; ring
      linarith
    have hbound : ∀ᶠ n in atTop,
        |ω (dyadicFloor n s) - ω (dyadicFloor n t)| ≤
          (2 * (K : ℝ) / (1 - chainingTheta)) * chainingTheta ^ N := by
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      have h1 : ((dyadicFloor n s).val : ℝ) ≤ M := (dyadicFloor_coe_le n s).trans hsM
      have h2 : ((dyadicFloor n t).val : ℝ) ≤ M := (dyadicFloor_coe_le n t).trans htM
      have hdist : |((dyadicFloor n s).val : ℝ) - ((dyadicFloor n t).val : ℝ)| ≤
          (1 / 2 : ℝ) ^ N := by
        have hns1 := dyadicFloor_coe_le n s
        have hns2 := sub_dyadicFloor_lt n s
        have hnt1 := dyadicFloor_coe_le n t
        have hnt2 := sub_dyadicFloor_lt n t
        have hnN : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (N + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have hhalf : (1 / 2 : ℝ) ^ (N + 1) + (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N := by
          rw [pow_succ]; ring
        have habs := abs_lt.1 hsR
        rw [abs_le]
        constructor <;> linarith
      exact dyadic_chaining_dist (Nat.cast_nonneg K) chainingTheta_pos.le chainingTheta_lt_one
        hK h1 h2 hdist
    have hlim_diff : Tendsto (fun n ↦ |ω (dyadicFloor n s) - ω (dyadicFloor n t)|) atTop
        (𝓝 |extendGoodPath s ω - extendGoodPath t ω|) :=
      ((tendsto_extendGoodPath hω s).sub (tendsto_extendGoodPath hω t)).abs
    rw [Real.dist_eq]
    exact (le_of_tendsto hlim_diff hbound).trans_lt hN
  · have hzero : (extendGoodPath · ω) = fun _ ↦ 0 := by
      ext t
      simp [extendGoodPath, hω]
    rw [hzero]
    exact continuous_const

private lemma measurable_extendGoodPath (t : ℝ≥0) : Measurable (extendGoodPath t) := by
  have hlim : ∀ ω, Tendsto (fun n ↦ goodPathSet.indicator (fun ω' ↦ ω' (dyadicFloor n t)) ω)
      atTop (𝓝 (extendGoodPath t ω)) := by
    intro ω
    by_cases hω : ω ∈ goodPathSet
    · simpa [Set.indicator_of_mem hω] using tendsto_extendGoodPath hω t
    · simp [extendGoodPath, hω]
  exact measurable_of_tendsto_metrizable
    (fun n ↦ (measurable_pi_apply (dyadicFloor n t)).indicator measurableSet_goodPathSet)
    (tendsto_pi_nhds.2 hlim)

/-- **Existence of an everywhere-continuous standard one-dimensional Brownian motion** starting
identically at `0` on a probability space. -/
theorem exists_continuous_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal W P ∧
      (∀ t, Measurable (W t)) ∧ (∀ ω, W 0 ω = 0) ∧ (∀ ω, Continuous (W · ω)) := by
  have : Countable dyadicSet := countable_dyadicSet.to_subtype
  obtain ⟨P, hprob, hmp, hkol⟩ :=
    TauCeti.exists_measurePreserving_brownianRealProjectiveFamily_isKolmogorovProcess_of_countable
      dyadicSet
  have hkol2 := hkol (n := 2) (by norm_num)
  have hlaw_proj : ∀ (I : Finset ℝ≥0) (hI : (I : Set ℝ≥0) ⊆ dyadicSet),
      HasLaw (fun (ω : dyadicSet → ℝ) (i : I) ↦ ω ⟨i.val, hI i.property⟩)
        (BrownianReal.projectiveFamily I) P :=
    fun I hI ↦ (hmp I hI).hasLaw
  have hgauss_skel : IsGaussianProcess (fun (t : dyadicSet) (ω : dyadicSet → ℝ) ↦ ω t) P :=
    TauCeti.isGaussianProcess_of_hasLaw_brownianRealProjectiveFamily hlaw_proj
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodPathSet := by
    have hzero_ae : ∀ᵐ ω ∂P, ω (dyadicPt 0 0) = 0 := by
      have h0 : HasLaw (fun ω : dyadicSet → ℝ ↦ ω (dyadicPt 0 0)) (gaussianReal 0 0) P := by
        simpa [dyadicPt] using TauCeti.hasLaw_gaussianReal_of_hasLaw_brownianRealProjectiveFamily
          (X := fun (d : dyadicSet) (ω : dyadicSet → ℝ) ↦ ω d) hlaw_proj (dyadicPt 0 0)
      have hdirac : P.map (fun ω : dyadicSet → ℝ ↦ ω (dyadicPt 0 0)) = Measure.dirac 0 := by
        rw [h0.map_eq, gaussianReal_zero_var]
      have hmeas : Measurable (fun ω : dyadicSet → ℝ ↦ ω (dyadicPt 0 0)) := measurable_pi_apply _
      have h1 : P {ω | ω (dyadicPt 0 0) ≠ 0} = 0 := by
        have hmap := Measure.map_apply (μ := P) hmeas (measurableSet_singleton (0 : ℝ)).compl
        rw [hdirac] at hmap
        simpa [Set.preimage, Set.compl_ofPred] using hmap.symm
      exact ae_iff.2 h1
    have hedge_ae : ∀ M : ℕ, ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n (i : ℕ), i < M * 2 ^ n →
        |ω (dyadicPt (i + 1) n) - ω (dyadicPt i n)| ≤ (K : ℝ) * chainingTheta ^ n := by
      intro M
      let s : (n : ℕ) → Fin (M * 2 ^ n) → dyadicSet := fun n i ↦ dyadicPt i.val n
      let t : (n : ℕ) → Fin (M * 2 ^ n) → dyadicSet := fun n i ↦ dyadicPt (i.val + 1) n
      have hcard : ∀ n, ((M * 2 ^ n : ℕ) : ℝ≥0) ≤
          (M : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ (-1 : ℝ)) ^ n := by
        intro n
        have hinv : (1 / 2 : ℝ≥0) ^ (-1 : ℝ) = 2 := by
          rw [one_div, NNReal.inv_rpow, NNReal.rpow_neg_one, inv_inv]
        rw [hinv]
        push_cast
        exact le_rfl
      have hedge : ∀ n (i : Fin (M * 2 ^ n)), edist (s n i) (t n i) ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n := by
        intro n i
        rw [edist_dist, Subtype.dist_eq, NNReal.dist_eq]
        simp only [s, t, dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_ofNat]
        have hsub : |(i.val : ℝ) / 2 ^ n - (((i.val + 1 : ℕ) : ℝ)) / 2 ^ n| = (1 / 2 : ℝ) ^ n := by
          rw [← sub_div, show (i.val : ℝ) - ((i.val + 1 : ℕ) : ℝ) = -1 by push_cast; ring,
            abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
          simp [one_div, inv_pow]
        have hcoe : (((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num)]
          congr 1
          rw [← ENNReal.ofReal_coe_nnreal]
          norm_num
        rw [hsub, hcoe]
      have hae := hkol2.IsAEKolmogorovProcess.ae_exists_edist_le_mul_pow_rpow
        (C := (M : ℝ≥0)) (r := (1 / 2 : ℝ≥0)) (d := 1) (γ := 1 / 8)
        (by norm_num) (by norm_num) hcard hedge (by norm_num)
      filter_upwards [hae] with ω hω
      obtain ⟨K, hK⟩ := hω
      refine ⟨⌈(K : ℝ)⌉₊, fun n i hi ↦ ?_⟩
      have h1 := hK n ⟨i, hi⟩
      rw [edist_dist, Real.dist_eq, abs_sub_comm] at h1
      have hrhs : ((K : ℝ≥0∞) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n) ^ (1 / 8 : ℝ)) =
          ENNReal.ofReal ((K : ℝ) * chainingTheta ^ n) := by
        have hpow_comm : ((((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n) ^ (1 / 8 : ℝ)) =
            ((((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (1 / 8 : ℝ)) ^ n) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
            ENNReal.rpow_natCast]
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_pow chainingTheta_pos.le, hpow_comm]
        congr 2
        unfold chainingTheta
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          ← ENNReal.ofReal_coe_nnreal]
        norm_num
      rw [hrhs] at h1
      have hreal : |ω (dyadicPt (i + 1) n) - ω (dyadicPt i n)| ≤ (K : ℝ) * chainingTheta ^ n :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg
          (pow_nonneg chainingTheta_pos.le n))).1 h1
      exact hreal.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
        (pow_nonneg chainingTheta_pos.le _))
    filter_upwards [hzero_ae, ae_all_iff.2 hedge_ae] with ω h0 hM
    exact ⟨h0, hM⟩
  -- Identify finite-dimensional laws of `extendGoodPath` via `charFunDual` + DCT.
  have hpre : IsPreBrownianReal extendGoodPath P := by
    refine ⟨fun I ↦ ?_⟩
    have hmeas_I : Measurable (fun ω : dyadicSet → ℝ ↦ I.restrict (extendGoodPath · ω)) :=
      measurable_pi_iff.2 fun i ↦ measurable_extendGoodPath i.val
    refine ⟨hmeas_I.aemeasurable, ?_⟩
    apply Measure.ext_of_charFunDual
    ext L
    -- Decompose `L : StrongDual ℝ (I → ℝ)` as `∑ i : I, c i * x i`.
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_apply (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- Approximate `L (I.restrict (extendGoodPath · ω))` by `X n ω = ∑ i : I, c i * ω (dyadicFloor n
    -- i)`.
    let X : ℕ → (dyadicSet → ℝ) → ℝ := fun n ω ↦ ∑ i : I, c i * ω (dyadicFloor n i.val)
    have htendsto_sum : ∀ (s : Finset I) (f : I → ℕ → ℝ) (l : I → ℝ),
        (∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) →
        Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, l a)) := by
      intro s f l hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hX_tendsto : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ Complex.exp ((X n ω : ℂ) * Complex.I)) atTop
          (𝓝 (Complex.exp ((L (I.restrict (extendGoodPath · ω)) : ℂ) * Complex.I))) := by
      filter_upwards [hgood_ae] with ω hω
      have h1 : Tendsto (fun n ↦ X n ω) atTop (𝓝 (L (I.restrict (extendGoodPath · ω)))) := by
        rw [hL_apply]
        exact htendsto_sum Finset.univ (fun i n ↦ c i * ω (dyadicFloor n i.val))
          (fun i ↦ c i * extendGoodPath i.val ω) fun i _ ↦
          (tendsto_extendGoodPath hω i.val).const_mul (c i)
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
    have hchar_lhs : Tendsto (fun n ↦ ∫ ω, Complex.exp ((X n ω : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (charFunDual (P.map (fun ω ↦ I.restrict (extendGoodPath · ω))) L)) := by
      have htarget : charFunDual (P.map (fun ω ↦ I.restrict (extendGoodPath · ω))) L =
          ∫ ω, Complex.exp ((L (I.restrict (extendGoodPath · ω)) : ℂ) * Complex.I) ∂P := by
        rw [charFunDual_apply, integral_map hmeas_I.aemeasurable
          (by fun_prop : Continuous (fun x : I →
            ℝ ↦ Complex.exp ((L x : ℂ) * Complex.I))).aestronglyMeasurable]
      rw [htarget]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
        ?_ hX_tendsto
      · intro n
        have hmX : Measurable (X n) :=
          Finset.measurable_sum _ fun i _ ↦
            measurable_const.mul (measurable_pi_apply (dyadicFloor n i.val))
        exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp hmX).mul
            measurable_const)).aestronglyMeasurable
      · intro n
        exact Filter.Eventually.of_forall fun ω ↦ by
          rw [Complex.norm_exp_ofReal_mul_I]
    -- Compute each `∫ exp (I * X n)` using Gaussianity of the dyadic skeleton.
    have hX_char (n : ℕ) : ∫ ω, Complex.exp ((X n ω : ℂ) * Complex.I) ∂P =
        Complex.exp (-((∑ i : I, ∑ j : I,
          c i * c j * min ((dyadicFloor n i.val).val : ℝ)
              ((dyadicFloor n j.val).val : ℝ)) / 2 : ℂ)) := by
      classical
      let J : Finset dyadicSet := I.attach.image (fun i ↦ dyadicFloor n i.val)
      have hgauss_J : HasGaussianLaw (fun ω (d : J) ↦ ω d.val) P := hgauss_skel.hasGaussianLaw J
      let L_J : StrongDual ℝ (J → ℝ) :=
        ∑ i : I, c i • ContinuousLinearMap.proj (R := ℝ)
          (⟨dyadicFloor n i.val, Finset.mem_image.2 ⟨i, Finset.mem_attach _ _, rfl⟩⟩ : J)
      have hX_eq : X n = fun ω ↦ L_J (fun d : J ↦ ω d.val) := by
        ext ω
        simp [X, L_J, smul_eq_mul]
      have hgauss_Xn : HasGaussianLaw (X n) P := by
        rw [hX_eq]
        exact hgauss_J.map L_J
      have hmean_Xn : ∫ ω, X n ω ∂P = 0 := by
        have hint : ∀ i : I, Integrable (fun ω : dyadicSet → ℝ ↦ c i * ω (dyadicFloor n i.val)) P :=
          fun i ↦ ((TauCeti.hasLaw_gaussianReal_of_hasLaw_brownianRealProjectiveFamily
            (X := fun (d : dyadicSet) (ω : dyadicSet → ℝ) ↦ ω d) hlaw_proj
            (dyadicFloor n i.val)).integrable_comp IsGaussian.integrable_id).const_mul (c i)
        rw [integral_finsetSum _ fun i _ ↦ hint i]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [integral_const_mul,
          (TauCeti.hasLaw_gaussianReal_of_hasLaw_brownianRealProjectiveFamily
            (X := fun (d : dyadicSet) (ω : dyadicSet → ℝ) ↦ ω d) hlaw_proj
            (dyadicFloor n i.val)).integral_eq,
          integral_id_gaussianReal, mul_zero]
      have hvar_Xn : Var[X n; P] = ∑ i : I, ∑ j : I,
          c i * c j * min ((dyadicFloor n i.val).val : ℝ) ((dyadicFloor n j.val).val : ℝ) := by
        have hmem2 : ∀ i : I, MemLp (fun ω : dyadicSet → ℝ ↦ c i * ω (dyadicFloor n i.val)) 2 P :=
          fun i ↦ ((TauCeti.hasLaw_gaussianReal_of_hasLaw_brownianRealProjectiveFamily
            (X := fun (d : dyadicSet) (ω : dyadicSet → ℝ) ↦ ω d) hlaw_proj
            (dyadicFloor n i.val)).memLp (memLp_id_gaussianReal' 2 (by simp))).const_mul (c i)
        rw [show X n = ∑ i : I, fun ω ↦ c i * ω (dyadicFloor n i.val) by ext ω; simp [X],
          variance_sum hmem2]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right,
          TauCeti.covariance_eq_min_of_hasLaw_brownianRealProjectiveFamily
            (X := fun (d : dyadicSet) (ω : dyadicSet → ℝ) ↦ ω d) hlaw_proj,
          mul_assoc]
      have hc := hgauss_Xn.isGaussian_map.charFunDual_eq (ContinuousLinearMap.id ℝ ℝ)
      rw [charFunDual_apply] at hc
      simp only [ContinuousLinearMap.id_apply] at hc
      rw [integral_map hgauss_Xn.aemeasurable
        (by fun_prop :
          Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))).aestronglyMeasurable,
        integral_complex_ofReal] at hc
      have hmean_map : ∫ x : ℝ, x ∂(P.map (X n)) = 0 := by
        change ∫ x : ℝ, id x ∂(P.map (X n)) = 0
        rw [integral_map hgauss_Xn.aemeasurable aestronglyMeasurable_id]
        exact hmean_Xn
      have hvar_map : Var[ContinuousLinearMap.id ℝ ℝ; P.map (X n)] = Var[X n; P] := by
        change Var[id; P.map (X n)] = Var[X n; P]
        rw [variance_map aemeasurable_id hgauss_Xn.aemeasurable]; rfl
      rw [hmean_map, hvar_map, hvar_Xn] at hc
      simpa using hc
    have hchar_rhs : Tendsto (fun n ↦ ∫ ω, Complex.exp ((X n ω : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (charFunDual (BrownianReal.projectiveFamily I) L)) := by
      -- Compute `charFunDual (BrownianReal.projectiveFamily I) L` directly from Gaussianity.
      have hmean_I : (BrownianReal.projectiveFamily I)[L] = 0 := by
        have h1 : ∀ i : I, Integrable (fun x : I → ℝ ↦ c i * x i)
            (BrownianReal.projectiveFamily I) := fun i ↦
          ((BrownianReal.measurePreserving_eval_projectiveFamily i).hasLaw.integrable_comp
            IsGaussian.integrable_id).const_mul (c i)
        have hL_fn : (⇑L : (I → ℝ) → ℝ) = fun x ↦ ∑ i : I, c i * x i := funext hL_apply
        rw [hL_fn, integral_finsetSum _ fun i _ ↦ h1 i]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [integral_const_mul, BrownianReal.integral_eval_projectiveFamily, mul_zero]
      have hvar_I : Var[L; BrownianReal.projectiveFamily I] =
          ∑ i : I, ∑ j : I, c i * c j * min (i.val : ℝ) (j.val : ℝ) := by
        have hmem2 : ∀ i : I, MemLp (fun x : I → ℝ ↦ c i * x i) 2
            (BrownianReal.projectiveFamily I) := fun i ↦
          ((BrownianReal.measurePreserving_eval_projectiveFamily i).hasLaw.memLp
            (memLp_id_gaussianReal' 2 (by simp))).const_mul (c i)
        have hL_fn : (fun x : I → ℝ ↦ L x) = ∑ i : I, fun x : I → ℝ ↦ c i * x i := by
          ext x; simp [hL_apply]
        change Var[fun x : I → ℝ ↦ L x; BrownianReal.projectiveFamily I] = _
        rw [hL_fn, variance_sum hmem2]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right,
          BrownianReal.covariance_eval_projectiveFamily, NNReal.coe_min, mul_assoc]
      have hpf : charFunDual (BrownianReal.projectiveFamily I) L =
          Complex.exp (-((∑ i : I, ∑ j : I, c i * c j * min (i.val : ℝ) (j.val : ℝ)) / 2 : ℂ)) := by
        rw [IsGaussian.charFunDual_eq, integral_complex_ofReal, hmean_I, hvar_I]
        simp
      rw [hpf]
      simp_rw [hX_char]
      have hlim_var : Tendsto (fun n ↦ ∑ i : I, ∑ j : I,
          c i * c j * min ((dyadicFloor n i.val).val : ℝ) ((dyadicFloor n j.val).val : ℝ)) atTop
          (𝓝 (∑ i : I, ∑ j : I, c i * c j * min (i.val : ℝ) (j.val : ℝ))) :=
        htendsto_sum Finset.univ
          (fun i n ↦ ∑ j : I, c i * c j *
            min ((dyadicFloor n i.val).val : ℝ) ((dyadicFloor n j.val).val : ℝ))
          (fun i ↦ ∑ j : I, c i * c j * min (i.val : ℝ) (j.val : ℝ))
          fun i _ ↦ htendsto_sum Finset.univ
            (fun j n ↦ c i * c j *
              min ((dyadicFloor n i.val).val : ℝ) ((dyadicFloor n j.val).val : ℝ))
            (fun j ↦ c i * c j * min (i.val : ℝ) (j.val : ℝ))
            fun j _ ↦ ((tendsto_dyadicFloor i.val).min (tendsto_dyadicFloor j.val)).const_mul
              (c i * c j)
      have hlim_c : Tendsto (fun n ↦ -(((∑ i : I, ∑ j : I,
          c i * c j * min ((dyadicFloor n i.val).val : ℝ)
              ((dyadicFloor n j.val).val : ℝ) : ℝ) : ℂ) / 2))
          atTop (𝓝 (-(((∑ i : I, ∑ j : I,
            c i * c j * min (i.val : ℝ) (j.val : ℝ) : ℝ) : ℂ) / 2))) :=
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_var).div_const 2).neg
      exact Complex.continuous_exp.continuousAt.tendsto.comp hlim_c
    exact tendsto_nhds_unique hchar_lhs hchar_rhs
  refine ⟨dyadicSet → ℝ, inferInstance, P, extendGoodPath, hprob, ?_,
    measurable_extendGoodPath, extendGoodPath_zero, extendGoodPath_continuous⟩
  exact ⟨hpre, Filter.Eventually.of_forall extendGoodPath_continuous⟩

/-! ### Independence of product sigma-algebras and multivariate Brownian existence -/

/-- If `m₁` and `m₂` are independent sub-sigma-algebras on `(Ω, P)`, then their finite product
sigma-algebras `⨆ i, comap (eval i) m₁` and `⨆ i, comap (eval i) m₂` are independent under
`Measure.pi (fun _ : ι ↦ P)`. -/
private lemma indep_pi_of_indep {ι Ω : Type*} [Fintype ι]
    {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ P) :
    Indep (⨆ i : ι, m₁.comap (fun ω : ι → Ω ↦ ω i))
      (⨆ i : ι, m₂.comap (fun ω : ι → Ω ↦ ω i)) (Measure.pi fun _ : ι ↦ P) := by
  classical
  let S₁ : Set (Set (ι → Ω)) :=
    {A | ∃ s : ι → Set Ω, (∀ i, MeasurableSet[m₁] (s i)) ∧ A = Set.univ.pi s}
  let S₂ : Set (Set (ι → Ω)) :=
    {B | ∃ t : ι → Set Ω, (∀ i, MeasurableSet[m₂] (t i)) ∧ B = Set.univ.pi t}
  have hpi₁ : IsPiSystem S₁ := by
    rintro A ⟨s, hs, rfl⟩ B ⟨t, ht, rfl⟩ _
    refine ⟨fun i ↦ s i ∩ t i, fun i ↦ (hs i).inter (ht i), ?_⟩
    rw [Set.pi_inter_distrib]
  have hpi₂ : IsPiSystem S₂ := by
    rintro A ⟨s, hs, rfl⟩ B ⟨t, ht, rfl⟩ _
    refine ⟨fun i ↦ s i ∩ t i, fun i ↦ (hs i).inter (ht i), ?_⟩
    rw [Set.pi_inter_distrib]
  have hgen₁ : (⨆ i : ι, m₁.comap (fun ω : ι → Ω ↦ ω i)) = MeasurableSpace.generateFrom S₁ := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i s hs ↦ ?_
      rcases hs with ⟨u, hu, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) i u,
        fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using hu
        · simp [hji]
      · ext ω
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro h j
          by_cases hji : j = i
          · subst hji; simpa using h
          · simp [hji]
        · intro h
          simpa using h i
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨s, hs, rfl⟩
      have heq : Set.univ.pi s = ⋂ i : ι, (fun ω : ι → Ω ↦ ω i) ⁻¹' (s i) := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (le_iSup (fun j : ι ↦ m₁.comap (fun ω : ι → Ω ↦ ω j)) i) _ ⟨s i, hs i, rfl⟩
  have hgen₂ : (⨆ i : ι, m₂.comap (fun ω : ι → Ω ↦ ω i)) = MeasurableSpace.generateFrom S₂ := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i s hs ↦ ?_
      rcases hs with ⟨u, hu, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) i u,
        fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa using hu
        · simp [hji]
      · ext ω
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro h j
          by_cases hji : j = i
          · subst hji; simpa using h
          · simp [hji]
        · intro h
          simpa using h i
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨s, hs, rfl⟩
      have heq : Set.univ.pi s = ⋂ i : ι, (fun ω : ι → Ω ↦ ω i) ⁻¹' (s i) := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (le_iSup (fun j : ι ↦ m₂.comap (fun ω : ι → Ω ↦ ω j)) i) _ ⟨s i, hs i, rfl⟩
  have hle₁ : (⨆ i : ι, m₁.comap (fun ω : ι → Ω ↦ ω i)) ≤ MeasurableSpace.pi :=
    iSup_le fun i ↦ (MeasurableSpace.comap_mono hm₁).trans (measurable_pi_apply i).comap_le
  have hle₂ : (⨆ i : ι, m₂.comap (fun ω : ι → Ω ↦ ω i)) ≤ MeasurableSpace.pi :=
    iSup_le fun i ↦ (MeasurableSpace.comap_mono hm₂).trans (measurable_pi_apply i).comap_le
  have hsets : IndepSets S₁ S₂ (Measure.pi fun _ : ι ↦ P) := by
    rw [IndepSets_iff]
    rintro A B ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ((Indep_iff _ _ _).1 hind) _ _ (hs i) (ht i)
  exact hsets.indep hle₁ hle₂ hpi₁ hpi₂ hgen₁ hgen₂

universe u in
/-- **Existence of an everywhere-continuous standard `ι`-dimensional filtered Brownian motion**:
for any finite index type `ι`, there exists a filtered probability space carrying a filtered
Brownian motion `B` with identity covariance matrix `K = 1` such that `B 0 ω = 0` and
`Continuous (B · ω)` for every sample point `ω`. -/
theorem exists_continuous_isFilteredBrownian_standard (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι),
      IsProbabilityMeasure P ∧ IsFilteredBrownian ℱ B 1 P ∧
      (∀ ω, B 0 ω = 0) ∧ (∀ ω, Continuous (B · ω)) := by
  obtain ⟨Ω₁, mΩ₁, P₁, W, hP₁, hW, hWmeas, hW0, hWcont⟩ := exists_continuous_isBrownianReal
  let Ω := ι → Ω₁
  let mΩ : MeasurableSpace Ω := MeasurableSpace.pi
  let P : Measure Ω := Measure.pi (α := fun _ : ι ↦ Ω₁) (fun _ : ι ↦ P₁)
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦ WithLp.toLp 2 (fun i ↦ W t (ω i))
  have hBmeas : ∀ t, StronglyMeasurable (B t) := fun t ↦
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i ↦ (hWmeas t).comp (measurable_pi_apply i))).stronglyMeasurable
  let ℱ₁ : Filtration ℝ≥0 mΩ₁ := Filtration.natural W (fun t ↦ (hWmeas t).stronglyMeasurable)
  have hWfilt : TauCeti.Probability.IsFilteredPreBrownianReal ℱ₁ W P₁ :=
    hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural (fun t ↦ (hWmeas t).stronglyMeasurable)
  let ℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun s ↦ ⨆ i : ι, (ℱ₁ s).comap (fun ω : Ω ↦ ω i)
      mono' := fun s t hst ↦ iSup_mono fun i ↦ MeasurableSpace.comap_mono (ℱ₁.mono hst)
      le' := fun s ↦ iSup_le fun i ↦ (MeasurableSpace.comap_mono (ℱ₁.le s)).trans
        (measurable_pi_apply i).comap_le }
  refine ⟨Ω, mΩ, ℱ, P, B, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨Matrix.PosSemidef.one, ?_, ?_, ?_, ?_, ?_⟩
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      ext i
      exact hW0 (ω i)
    · intro t
      let : MeasurableSpace Ω := ℱ t
      refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
        (measurable_pi_iff.2 fun i ↦ ?_)
      have hcoord : @Measurable Ω Ω₁ (ℱ t) (ℱ₁ t) (fun ω ↦ ω i) :=
        (comap_measurable (fun ω : Ω ↦ ω i)).mono
          (le_iSup (fun j : ι ↦ (ℱ₁ t).comap (fun ω : Ω ↦ ω j)) i) le_rfl
      exact (hWfilt.adapted t).comp hcoord
    · intro s t hst
      have hind1 : Indep (.comap (W t - W s) inferInstance) (ℱ₁ s) P₁ := hWfilt.indep_sub hst
      have hm1 : MeasurableSpace.comap (W t - W s) inferInstance ≤ mΩ₁ :=
        ((hWmeas t).sub (hWmeas s)).comap_le
      have hind_pi := indep_pi_of_indep (ι := ι) hm1 (ℱ₁.le s) hind1
      have hleft : MeasurableSpace.comap (B t - B s) inferInstance ≤
          ⨆ i : ι, (MeasurableSpace.comap (W t - W s) inferInstance).comap (fun ω : Ω ↦ ω i) := by
        have hcomp : B t - B s = (WithLp.toLp 2) ∘ fun (ω : Ω) (i : ι) ↦ (W t - W s) (ω i) := by
          ext ω i
          rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        refine (MeasurableSpace.comap_mono
          (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comap_le).trans ?_
        have hpi : MeasurableSpace.comap (fun (ω : Ω) (i : ι) ↦ (W t - W s) (ω i))
            MeasurableSpace.pi =
            ⨆ i : ι, (MeasurableSpace.comap (W t - W s) inferInstance).comap
              (fun ω : Ω ↦ ω i) := by
          rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          refine iSup_congr fun i ↦ ?_
          rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
          rfl
        exact hpi.le
      exact indep_of_indep_of_le_left hind_pi hleft
    · intro s t hst
      have hsub_law : ∀ _ : ι, HasLaw (W t - W s) (gaussianReal 0 (t - s)) P₁ :=
        fun _ ↦ hW.toIsPreBrownianReal.hasLaw_sub_of_le hst
      have hmeas_sub : Measurable (B t - B s) := (hBmeas t).measurable.sub (hBmeas s).measurable
      refine ⟨hmeas_sub.aemeasurable, ?_⟩
      have hcomp : B t - B s = (WithLp.toLp 2) ∘ fun (ω : Ω) (i : ι) ↦ (W t - W s) (ω i) := by
        ext ω i
        rfl
      have hmap_pi : P.map (fun (ω : Ω) (i : ι) ↦ (W t - W s) (ω i)) =
          Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s)) := by
        rw [show P = Measure.pi (α := fun _ : ι ↦ Ω₁) (fun _ : ι ↦ P₁) from rfl,
          Measure.pi_map_pi (μ := fun _ : ι ↦ P₁)
            (f := fun (_ : ι) (x : Ω₁) ↦ (W t - W s) x)
            (fun _ ↦ ((hWmeas t).sub (hWmeas s)).aemeasurable)]
        congr 1
        funext i
        exact (hsub_law i).map_eq
      have hmeas_fn : Measurable (fun (ω : Ω) (i : ι) ↦ (W t - W s) (ω i)) :=
        measurable_pi_iff.2 fun i ↦ ((hWmeas t).sub (hWmeas s)).comp (measurable_pi_apply i)
      have hmap_eq : P.map (B t - B s) =
          (Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))).map (WithLp.toLp 2) := by
        rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable hmeas_fn,
          hmap_pi]
      rw [hmap_eq]
      let ν : Measure (EuclideanSpace ℝ ι) :=
        (Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))).map (WithLp.toLp 2)
      let eL : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
      have hν_eq : ν = (Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))).map eL := rfl
      have hgauss : IsGaussian ν := by
        rw [hν_eq]
        infer_instance
      have hmean : ∫ x, x ∂ν = 0 := by
        ext i
        have h1 : (∫ x, x ∂ν) i = ∫ x, x i ∂ν := by
          simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
            (IsGaussian.integrable_id (μ := ν))).symm
        rw [h1, hν_eq, integral_map eL.measurable.aemeasurable (by fun_prop)]
        simpa [eL] using (integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 (t - s))
          (i := i) (f := id) (by fun_prop)).trans (by simp [integral_id_gaussianReal])
      have hcov : TauCeti.covMatrix ν = ((t : ℝ) - s) • (1 : Matrix ι ι ℝ) := by
        ext i j
        rw [TauCeti.covMatrix_apply, hν_eq, covariance_map (by fun_prop) (by fun_prop)
          eL.measurable.aemeasurable]
        change cov[fun x : ι → ℝ ↦ x i, fun x : ι → ℝ ↦ x j;
          Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))] =
          (((t : ℝ) - s) • (1 : Matrix ι ι ℝ)) i j
        by_cases hij : i = j
        · subst hij
          rw [covariance_self (measurable_pi_apply i).aemeasurable]
          have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 (t - s)) i
          have hvar_eq : Var[fun x : ι → ℝ ↦ x i;
              Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))] =
              Var[id; gaussianReal 0 (t - s)] := hmp.hasLaw.variance_eq
          rw [hvar_eq, variance_id_gaussianReal]
          simp [NNReal.coe_sub hst]
        · have hind_ij : IndepFun (fun x : ι → ℝ ↦ x i) (fun x : ι → ℝ ↦ x j)
              (Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))) :=
            (iIndepFun_pi (X := fun (_ : ι) (x : ℝ) ↦ x)
              (fun _ ↦ measurable_id.aemeasurable)).indepFun hij
          have hmem : ∀ k : ι, MemLp (fun x : ι → ℝ ↦ x k) 2
              (Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s))) := fun k ↦
            (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 (t - s)) k).hasLaw.memLp
              (memLp_id_gaussianReal' 2 (by simp))
          rw [hind_ij.covariance_eq_zero (hmem i) (hmem j)]
          simp [Matrix.one_apply_ne hij]
      change ν = _
      rw [TauCeti.Probability.eq_multivariateGaussian_covMatrix ν, hmean, hcov]
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ hWcont (ω i))
  · intro ω
    ext i
    exact hW0 (ω i)
  · intro ω
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ hWcont (ω i))

end PaperLib.Probability
