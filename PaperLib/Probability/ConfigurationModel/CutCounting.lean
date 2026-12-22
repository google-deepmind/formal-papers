module

public import PaperLib.Probability.ConfigurationModel.Analytic
public import PaperLib.Probability.ConfigurationModel.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Model Cut Counting and Entropy-Divergence Bounds

Stub volume, multigraph cut counts, binary entropy and Stirling pairing-ratio estimates, exact
trinomial cut distribution, and uniform KL small-cut decay for $\mathbb{CM}(\mathbf{d})$.

## Main declarations

- **Stub volume and multigraph cuts**: `stubVolume`, `stubVolume_def`, `stubVolume_empty`,
  `stubVolume_univ`, `stubVolume_singleton`, `stubVolume_add_compl`, `stubVolume_compl`,
  `stubVolume_le_degreeSequenceSum`, `stubVolume_mono`, `stubVolume_sdiff`,
  `cutStubCount`, `cutStubCount_def`, `cutStubCount_empty`, `cutStubCount_univ`,
  `cutStubCount_compl`, `cutStubCount_le_stubVolume`, `cutStubCount_le_stubVolume_compl`.
- **Binary entropy and Stirling ratio estimates**: `binaryEntropy`, `binaryEntropy_def`,
  `binaryEntropy_zero`, `binaryEntropy_one`, `binaryEntropy_one_half`, `binaryEntropy_symm`,
  `binaryEntropy_nonneg`, `binaryEntropy_eq_neg_log_factor`, `exp_neg_binaryEntropy`,
  `neg_mul_log_le_binaryEntropy`, `binaryEntropy_mono_on`, `antitoneOn_binaryEntropy_div`,
  `two_mul_log_two_mul_le_binaryEntropy`, `choose_le_exp_binaryEntropy`,
  `div_three_sqrt_mul_exp_binaryEntropy_le_choose`, `volume_binaryEntropy_domination`,
  `choose_le_exp_volume_binaryEntropy`, `pairingCount_ratio_eq_choose_div`,
  `pairingCount_ratio_antitone`, `pairingCount_ratio_le_sqrt_two_mul_exp`.
- **Exact cut distribution and uniform small-cut decay**:
  `card_filter_cutStubCount_eq`, `cutStubCount_parity`,
  `configProb_cutStubCount_eq_trinomial`, `configProb_cutStubCount_eq_zero`,
  `configProb_cutStubCount_eq_zero_le`, `cutRateExponent`, `cutRateExponent_def`,
  `configProb_cutStubCount_eq_le`, `cutRateExponent_le_neg_nine_twentieths_binaryEntropy`,
  `configProb_cutStubCount_le_eps_le`.
-/

@[expose] public section

namespace ProbabilityTheory.ConfigurationModel

open Finset
open scoped Nat

/-! ### 1. Stub Volume and Multigraph Cut Counts -/

section CutStubCounts

/-- Stub volume $\mathrm{vol}_d(A) = \sum_{v \in A} d(v)$ of a vertex subset $A \subseteq V$. -/
def stubVolume {V : Type*} (d : V → ℕ) (A : Finset V) : ℕ := ∑ v ∈ A, d v

theorem stubVolume_def {V : Type*} (d : V → ℕ) (A : Finset V) :
    stubVolume d A = ∑ v ∈ A, d v := rfl

@[simp] theorem stubVolume_empty {V : Type*} (d : V → ℕ) :
    stubVolume d (∅ : Finset V) = 0 := by simp [stubVolume]

@[simp] theorem stubVolume_univ {V : Type*} [Fintype V] (d : V → ℕ) :
    stubVolume d (Finset.univ : Finset V) = degreeSequenceSum d := rfl

@[simp] theorem stubVolume_singleton {V : Type*} (d : V → ℕ) (v : V) :
    stubVolume d ({v} : Finset V) = d v := by simp [stubVolume]

theorem stubVolume_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (A : Finset V) : stubVolume d A + stubVolume d Aᶜ = degreeSequenceSum d := by
  rw [stubVolume_def, stubVolume_def, degreeSequenceSum_def]; exact Finset.sum_add_sum_compl A d

theorem stubVolume_compl {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (A : Finset V) :
    stubVolume d Aᶜ = degreeSequenceSum d - stubVolume d A := by
  have := stubVolume_add_compl d A; omega

theorem stubVolume_le_degreeSequenceSum {V : Type*} [Fintype V] (d : V → ℕ) (A : Finset V) :
    stubVolume d A ≤ degreeSequenceSum d := by
  classical have := stubVolume_add_compl d A; omega

theorem stubVolume_mono {V : Type*} {d : V → ℕ} {A B : Finset V} (hAB : A ⊆ B) :
    stubVolume d A ≤ stubVolume d B := Finset.sum_le_sum_of_subset hAB

theorem stubVolume_sdiff {V : Type*} [DecidableEq V] {d : V → ℕ} {A B : Finset V}
    (hAB : A ⊆ B) : stubVolume d (B \ A) = stubVolume d B - stubVolume d A := by
  rw [stubVolume_def, stubVolume_def, stubVolume_def]
  have := Finset.sum_sdiff hAB (f := d); omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of crossing multiedges $e^{\mathrm{full}}_C(A, A^c)$ across $(A, A^c)$ in $C$. -/
def cutStubCount {d : V → ℕ} (C : Configuration d) (A : Finset V) : ℕ :=
  #(Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A))

theorem cutStubCount_def {d : V → ℕ} (C : Configuration d) (A : Finset V) :
    cutStubCount C A = #(Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A)) := rfl

@[simp] theorem cutStubCount_empty {d : V → ℕ} (C : Configuration d) :
    cutStubCount C (∅ : Finset V) = 0 := by simp [cutStubCount]

@[simp] theorem cutStubCount_univ {d : V → ℕ} (C : Configuration d) :
    cutStubCount C (Finset.univ : Finset V) = 0 := by simp [cutStubCount]

/-- Cut symmetry: $e^{\mathrm{full}}_C(A^c, A) = e^{\mathrm{full}}_C(A, A^c)$. -/
@[simp] theorem cutStubCount_compl {d : V → ℕ} (C : Configuration d) (A : Finset V) :
    cutStubCount C Aᶜ = cutStubCount C A := by
  rw [cutStubCount_def, cutStubCount_def]
  refine Finset.card_bij (fun x _ ↦ C x) ?_ (fun _ _ _ _ h ↦ C.injective h) ?_
  · intro x hx; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h2, by simpa using h1⟩
  · intro y hy; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨C y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_compl.mpr h2, by rw [C.apply_apply]; simpa using h1⟩,
      C.apply_apply y⟩

theorem cutStubCount_le_stubVolume {d : V → ℕ} (C : Configuration d) (A : Finset V) :
    cutStubCount C A ≤ stubVolume d A := by
  rw [cutStubCount_def, stubVolume_def, ← card_filter_stub_fst_mem]
  exact Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩

theorem cutStubCount_le_stubVolume_compl {d : V → ℕ} (C : Configuration d) (A : Finset V) :
    cutStubCount C A ≤ stubVolume d Aᶜ := by
  rw [← cutStubCount_compl]; exact cutStubCount_le_stubVolume C Aᶜ

end CutStubCounts

/-! ### 2. Binary Entropy and Pairing-Count Ratio Bounds -/

section EntropyAndStirling

private lemma cast_choose_eq_div_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  rw [eq_div_iff (by positivity)]
  have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk
  exact_mod_cast hnat

/-- The binary entropy function $H(p) = -p \log p - (1 - p) \log(1 - p)$. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ := -(p * Real.log p + (1 - p) * Real.log (1 - p))

theorem binaryEntropy_def (p : ℝ) :
    binaryEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := rfl

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy]

@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by simp [binaryEntropy]

theorem binaryEntropy_one_half : binaryEntropy (1 / 2) = Real.log 2 := by
  rw [binaryEntropy_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring

theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  rw [binaryEntropy_def, binaryEntropy_def, sub_sub_cancel]; ring

theorem binaryEntropy_eq_neg_log_factor {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    binaryEntropy p = -Real.log (binaryEntropyFactor p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · rw [binaryEntropy_def, binaryEntropyFactor_def]
    have h1 : 0 < 1 - p := sub_pos.mpr hp1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp_pos, Real.log_rpow h1]

theorem exp_neg_binaryEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-binaryEntropy p) = binaryEntropyFactor p := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · rw [binaryEntropy_one, neg_zero, Real.exp_zero, binaryEntropyFactor_def]; simp
  · rw [binaryEntropy_eq_neg_log_factor hp0 hp1', neg_neg,
      Real.exp_log (binaryEntropyFactor_pos hp0 hp1')]

private lemma mul_log_nonpos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t * Real.log t ≤ 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos ht0 ht1)

theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p := by
  rw [binaryEntropy_def]
  linarith [mul_log_nonpos hp0 hp1, mul_log_nonpos (sub_nonneg.mpr hp1) (by linarith)]

theorem neg_mul_log_le_binaryEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -(p * Real.log p) ≤ binaryEntropy p := by
  rw [binaryEntropy_def]; linarith [mul_log_nonpos (sub_nonneg.mpr hp1) (by linarith)]

/-- Binary entropy is monotone increasing on $[0, 1/2]$. -/
theorem binaryEntropy_mono_on : MonotoneOn binaryEntropy (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [binaryEntropy_zero]; exact binaryEntropy_nonneg hy.1 (by linarith [hy.2])
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hanti :=
        strictAntiOn_binaryEntropyFactor ⟨hx_pos, hx.2⟩ ⟨lt_trans hx_pos hlt, hy.2⟩ hlt
      rw [binaryEntropy_eq_neg_log_factor hx.1 (by linarith [hx.2]),
        binaryEntropy_eq_neg_log_factor hy.1 (by linarith [hy.2]), neg_le_neg_iff]
      exact (Real.log_lt_log (binaryEntropyFactor_pos hy.1 (by linarith [hy.2])) hanti).le

private lemma hasDerivAt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - p) / p)) p := by
  have h1 : 0 < 1 - p := sub_pos.mpr hp1
  have hd2 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s)) ((Real.log (1 - p) + 1) * -1) p :=
    HasDerivAt.comp p (Real.hasDerivAt_mul_log h1.ne') ((hasDerivAt_id p).const_sub (1 : ℝ))
  refine (((Real.hasDerivAt_mul_log hp0.ne').fun_add hd2).fun_neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [Real.log_div h1.ne' hp0.ne']; ring

/-- The secant slope $p \mapsto H(p) / p$ is antitone on $(0, 1]$. -/
theorem antitoneOn_binaryEntropy_div :
    AntitoneOn (fun p ↦ binaryEntropy p / p) (Set.Ioc 0 1) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun p ↦ binaryEntropy p / p) (Real.log (1 - t) / t ^ 2) t := fun t ht ↦ by
    have h1 : 0 < 1 - t := sub_pos.mpr ht.2
    refine ((hasDerivAt_binaryEntropy ht.1 ht.2).div (hasDerivAt_id t) ht.1.ne').congr_deriv ?_
    change (Real.log ((1 - t) / t) * t - binaryEntropy t * 1) / t ^ 2 = Real.log (1 - t) / t ^ 2
    rw [binaryEntropy_def, Real.log_div h1.ne' ht.1.ne']; field_simp; ring
  have hanti_open : AntitoneOn (fun p ↦ binaryEntropy p / p) (Set.Ioo 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
    · refine ContinuousOn.div ?_ continuousOn_id (fun t ht ↦ ht.1.ne')
      exact ContinuousOn.neg (ContinuousOn.add
        (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦ ht.1.ne'))
        ((continuousOn_const.sub continuousOn_id).mul
          (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun t ht ↦ ne_of_gt (sub_pos.mpr ht.2))))
    · intro t ht; rw [interior_Ioo] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioo] at ht; rw [(hderiv t ht).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1])) (sq_nonneg t)
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · dsimp only; rw [binaryEntropy_one, zero_div]
    exact div_nonneg (binaryEntropy_nonneg hx.1.le hx.2) hx.1.le
  · exact hanti_open ⟨hx.1, lt_of_le_of_lt hxy hy1⟩ ⟨hy.1, hy1⟩ hxy

/-- Linear lower bound on binary entropy: $(2 \log 2) p \le H(p)$ for $p \in [0, 1/2]$. -/
theorem two_mul_log_two_mul_le_binaryEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (2 * Real.log 2) * p ≤ binaryEntropy p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · have h := antitoneOn_binaryEntropy_div ⟨hp_pos, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp1
    dsimp only at h
    rw [binaryEntropy_one_half, div_div_eq_mul_div, div_one, mul_comm] at h
    exact (le_div_iff₀ hp_pos).mp h

/-- Entropy upper bound on binomial coefficients: for $n \ge 1$ and $0 \le k \le n$,
$\binom{n}{k} \le \exp(n H(k / n))$. -/
theorem choose_le_exp_binaryEntropy {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp ((n : ℝ) * binaryEntropy ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k n with rfl | hkn
    · rw [div_self hn_pos.ne', binaryEntropy_one, mul_zero, Real.exp_zero, Nat.choose_self,
        Nat.cast_one]
    · have hp0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
      have hp1 : (k : ℝ) / (n : ℝ) < 1 :=
        (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n))
      refine (choose_le_inv_binaryEntropyFactor_pow (by omega) (by omega)).trans_eq ?_
      rw [binaryEntropy_eq_neg_log_factor hp0 hp1, mul_neg, Real.exp_neg, Real.exp_natCast_mul,
        Real.exp_log (binaryEntropyFactor_pos hp0 hp1), one_div]

/-- Volume-to-cardinality entropy domination: for $n \ge 1$, $L \ge 3n$, $1 \le k \le n$, and
$3k \le s \le L / 2$, $n H(k / n) \le \frac{L}{3} H(s / L)$. -/
theorem volume_binaryEntropy_domination {n L k s : ℕ} (hn : 1 ≤ n) (hL : 3 * n ≤ L)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hks : 3 * k ≤ s) (hsL : 2 * s ≤ L) :
    (n : ℝ) * binaryEntropy ((k : ℝ) / (n : ℝ)) ≤
      ((L : ℝ) / 3) * binaryEntropy ((s : ℝ) / (L : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (s : ℝ) / (L : ℝ); set y : ℝ := (k : ℝ) / (n : ℝ)
  have hx0 : 0 < x := div_pos hs_pos hL_pos
  have hx12 : x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL_pos two_pos]; exact_mod_cast (by omega : s * 2 ≤ 1 * L)
  have hy0 : 0 < y := div_pos hk_pos hn_pos
  have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)
  by_cases hyx : y ≤ x
  · have hnL : (n : ℝ) ≤ (L : ℝ) / 3 := by
      linarith [show (3 : ℝ) * (n : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
    exact mul_le_mul hnL (binaryEntropy_mono_on ⟨hy0.le, hyx.trans hx12⟩ ⟨hx0.le, hx12⟩ hyx)
      (binaryEntropy_nonneg hy0.le hy1) (by positivity)
  · push Not at hyx
    have hsec : binaryEntropy y / y ≤ binaryEntropy x / x :=
      antitoneOn_binaryEntropy_div ⟨hx0, by linarith⟩ ⟨hy0, hy1⟩ hyx.le
    have hks' : (k : ℝ) / (s : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [show (3 : ℝ) * (k : ℝ) ≤ (s : ℝ) by exact_mod_cast hks]
    have hL_H : 0 ≤ (L : ℝ) * binaryEntropy x :=
      mul_nonneg hL_pos.le (binaryEntropy_nonneg hx0.le (by linarith))
    calc (n : ℝ) * binaryEntropy y
        = (k : ℝ) * (binaryEntropy y / y) := by simp only [y]; field_simp
      _ ≤ (k : ℝ) * (binaryEntropy x / x) := mul_le_mul_of_nonneg_left hsec hk_pos.le
      _ = ((k : ℝ) / (s : ℝ)) * ((L : ℝ) * binaryEntropy x) := by simp only [x]; field_simp
      _ ≤ (1 / 3 : ℝ) * ((L : ℝ) * binaryEntropy x) := mul_le_mul_of_nonneg_right hks' hL_H
      _ = ((L : ℝ) / 3) * binaryEntropy x := by ring

/-- Binomial domination by stub-volume entropy: $\binom{n}{k} \le \exp(\frac{L}{3} H(s / L))$. -/
theorem choose_le_exp_volume_binaryEntropy {n L k s : ℕ} (hn : 1 ≤ n) (hL : 3 * n ≤ L)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hks : 3 * k ≤ s) (hsL : 2 * s ≤ L) :
    (n.choose k : ℝ) ≤ Real.exp (((L : ℝ) / 3) * binaryEntropy ((s : ℝ) / (L : ℝ))) :=
  (choose_le_exp_binaryEntropy hn hkn).trans
    (Real.exp_le_exp.mpr (volume_binaryEntropy_domination hn hL hk1 hkn hks hsL))

private lemma exp_mul_binaryEntropy_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Real.exp ((n : ℝ) * binaryEntropy ((k : ℝ) / (n : ℝ))) =
      (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hp1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hq : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := sub_nonneg.mpr hp1.le
  have hcast_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  rw [binaryEntropy_eq_neg_log_factor hp0 hp1, mul_neg, Real.exp_neg, Real.exp_natCast_mul,
    Real.exp_log (binaryEntropyFactor_pos hp0 hp1), binaryEntropyFactor_def, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_mul hq,
    div_mul_cancel₀ _ hn_pos.ne',
    show (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = ((n - k : ℕ) : ℝ) by
      rw [hcast_sub, sub_mul, one_mul, div_mul_cancel₀ _ hn_pos.ne'],
    Real.rpow_natCast, Real.rpow_natCast,
    show 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) by rw [hcast_sub]; field_simp,
    div_pow, div_pow]
  have hpow : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have : (k : ℝ) ^ k ≠ 0 := by positivity
  have : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by
    have : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega); positivity
  field_simp; rw [hpow]

private lemma log_stirlingSeq_sub_double_bounds {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ) / (48 * (j : ℝ)) ≤
      Real.log (Stirling.stirlingSeq j) - Real.log (Stirling.stirlingSeq (2 * j)) ∧
    Real.log (Stirling.stirlingSeq j) - Real.log (Stirling.stirlingSeq (2 * j)) ≤
      1 / (24 * (j : ℝ)) := by
  have htel : ∑ i ∈ Finset.range j, (Real.log (Stirling.stirlingSeq (j + i)) -
      Real.log (Stirling.stirlingSeq (j + i + 1))) =
      Real.log (Stirling.stirlingSeq j) - Real.log (Stirling.stirlingSeq (2 * j)) := by
    have := Finset.sum_range_sub' (fun i ↦ Real.log (Stirling.stirlingSeq (j + i))) j
    simpa [Nat.add_assoc, two_mul] using this
  constructor
  · have hlow_step : ∀ r : ℕ, 1 ≤ r → (1 : ℝ) / (3 * (2 * (r : ℝ) + 1) ^ 2) ≤
        Real.log (Stirling.stirlingSeq r) - Real.log (Stirling.stirlingSeq (r + 1)) := by
      intro r hr; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hhs := Stirling.log_stirlingSeq_sdiff_hasSum r'
      have h0 := hhs.summable.le_tsum 0 (fun l _ ↦ by positivity)
      rw [hhs.tsum_eq] at h0; refine le_trans (le_of_eq ?_) h0; push_cast; field_simp; ring
    rw [← htel]
    have : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    calc (1 : ℝ) / (48 * (j : ℝ))
        = ∑ _i ∈ Finset.range j, (1 : ℝ) / (48 * (j : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      _ ≤ ∑ i ∈ Finset.range j, (1 : ℝ) / (3 * (2 * ((j + i : ℕ) : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun i hi ↦ one_div_le_one_div_of_le (by positivity) ?_
          have hle : 2 * ((j + i : ℕ) : ℝ) + 1 ≤ 4 * (j : ℝ) := by
            exact_mod_cast (show 2 * (j + i) + 1 ≤ 4 * j by have := Finset.mem_range.mp hi; omega)
          nlinarith [show (0 : ℝ) ≤ 2 * ((j + i : ℕ) : ℝ) + 1 by positivity]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hlow_step (j + i) (by omega)
  · rw [← htel]
    have hsum := Finset.sum_le_sum (s := Finset.range j) fun i _ ↦
      Stirling.log_stirlingSeq_sdiff_le (j + i)
    have hR : ∑ i ∈ Finset.range j,
        (1 : ℝ) / (12 * ((j + i : ℕ) : ℝ) * (((j + i : ℕ) : ℝ) + 1)) =
        1 / (12 * (j : ℝ)) - 1 / (12 * ((2 * j : ℕ) : ℝ)) := by
      have hcongr : ∀ i ∈ Finset.range j,
          (1 : ℝ) / (12 * ((j + i : ℕ) : ℝ) * (((j + i : ℕ) : ℝ) + 1)) =
          1 / (12 * ((j + i : ℕ) : ℝ)) - 1 / (12 * ((j + i + 1 : ℕ) : ℝ)) := fun i _ ↦ by
        have : ((j + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have : ((j + i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [Finset.sum_congr rfl hcongr]
      have := Finset.sum_range_sub' (fun i ↦ (1 : ℝ) / (12 * ((j + i : ℕ) : ℝ))) j
      simpa [Nat.add_assoc, two_mul] using this
    rw [hR] at hsum; refine hsum.trans_eq ?_; push_cast; field_simp; ring

private lemma factorial_le_stirling_exp {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.exp (1 / (12 * (n : ℝ))) := by
  have htel : ∀ N : ℕ, Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + N)) ≤ 1 / (12 * (n : ℝ)) := fun N ↦ by
    have hstep : ∀ k : ℕ, Real.log (Stirling.stirlingSeq (n + k)) -
        Real.log (Stirling.stirlingSeq (n + k + 1)) ≤
        1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (12 * ((n + k + 1 : ℕ) : ℝ)) := fun k ↦ by
      refine (Stirling.log_stirlingSeq_sdiff_le (n + k)).trans_eq ?_
      have : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : ((n + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hstep k
    have hL := Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (n + k))) N
    have hR := Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ))) N
    simp only [Nat.add_zero, ← Nat.add_assoc] at hL hR
    rw [hL, hR] at hsum
    linarith [show (0 : ℝ) ≤ 1 / (12 * ((n + N : ℕ) : ℝ)) by positivity]
  have hlog : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) := by
    have htend : Filter.Tendsto (fun N ↦ Real.log (Stirling.stirlingSeq (n + N)))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
        ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp
          (Filter.tendsto_add_atTop_nat n)).congr fun k ↦ by simp [Nat.add_comm])
    exact le_of_tendsto (Filter.Tendsto.const_sub _ htend) (Filter.Eventually.of_forall htel)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hst_pos : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hdiv : Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi ≤
      Real.exp (1 / (12 * ((k + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_log (div_pos hst_pos (by positivity)),
      Real.log_div hst_pos.ne' (by positivity), Real.exp_le_exp]
    exact hlog
  have hfac : ((k + 1).factorial : ℝ) = Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi *
      (Real.sqrt (2 * Real.pi * (k + 1 : ℕ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := by
    have hpi : Real.sqrt (2 * Real.pi * (k + 1 : ℕ)) =
        Real.sqrt Real.pi * Real.sqrt (2 * (k + 1 : ℕ)) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    rw [Stirling.stirlingSeq, hpi]
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    have : Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) ≠ 0 := by positivity
    field_simp
  rw [hfac, mul_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hdiv (by positivity)

/-- Stirling lower bound on binomial coefficients: for $1 \le k \le n / 2$,
$\frac{1}{3 \sqrt{k}} \exp(n H(k / n)) \le \binom{n}{k}$. -/
theorem div_three_sqrt_mul_exp_binaryEntropy_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    1 / (3 * Real.sqrt k) * Real.exp ((n : ℝ) * binaryEntropy ((k : ℝ) / (n : ℝ))) ≤
      (n.choose k : ℝ) := by
  have hnk : 1 ≤ n - k := by omega
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr hnk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hchoose_ge :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
          Real.exp (1 / (12 * (k : ℝ)))) *
         (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
          Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) ≤ (n.choose k : ℝ) := by
    rw [cast_choose_eq_div_factorial (by omega)]
    exact div_le_div₀ (by positivity) (Stirling.le_factorial_stirling n) (by positivity)
      (mul_le_mul (factorial_le_stirling_exp hk) (factorial_le_stirling_exp hnk)
        (by positivity) (by positivity))
  have hexp_H : Real.exp ((n : ℝ) * binaryEntropy ((k : ℝ) / (n : ℝ))) =
      ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by
    rw [exp_mul_binaryEntropy_eq hk (by omega), div_pow, div_pow, div_pow]
    have hpow_e : (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) = (Real.exp 1) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by positivity
    field_simp; exact hpow_e.symm
  have hsqrt_le : Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ)) /
      Real.sqrt (2 * Real.pi * n) ≤ Real.sqrt (2 * Real.pi) * Real.sqrt k := by
    rw [div_le_iff₀ (by positivity), Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have hsub : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n k)
    nlinarith [Real.pi_pos]
  have hexp_err : Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))) ≤
      Real.exp (1 / 6) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hnk_r : (1 : ℝ) ≤ (n - k : ℕ) := Nat.one_le_cast.mpr hnk
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12)
      (by linarith : (12 : ℝ) ≤ 12 * (k : ℝ))
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12)
      (by linarith : (12 : ℝ) ≤ 12 * ((n - k : ℕ) : ℝ))
    linarith
  have hconst : Real.sqrt (2 * Real.pi) * Real.exp (1 / 6) ≤ 3 := by
    have hexp_bd : Real.exp (1 / 6 : ℝ) ≤ 1185 / 1000 := by
      have h6 := Real.exp_bound (x := (1 / 6 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h6
      norm_num [Nat.factorial] at h6; linarith [(abs_le.mp h6).2]
    have hsq : Real.sqrt (2 * Real.pi) ≤ 251 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_d2]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (1 / 6 : ℝ)]
  set D : ℝ := (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ)) /
      Real.sqrt (2 * Real.pi * n)) *
    (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))
  have hD_pos : 0 < D := by positivity
  have hD_le : D ≤ 3 * Real.sqrt k := calc
    D ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt k) * Real.exp (1 / 6) :=
        mul_le_mul hsqrt_le hexp_err (by positivity) (by positivity)
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / 6)) * Real.sqrt k := by ring
    _ ≤ 3 * Real.sqrt k := mul_le_mul_of_nonneg_right hconst (by positivity)
  refine le_trans ?_ hchoose_ge; rw [hexp_H, one_div]
  have hrew : (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
      ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
        Real.exp (1 / (12 * (k : ℝ)))) *
       (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
        Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) =
      D⁻¹ * (((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
    simp only [D]
    have : Real.sqrt (2 * Real.pi * n) ≠ 0 := by positivity
    have : Real.sqrt (2 * Real.pi * k) ≠ 0 := by positivity
    have : Real.sqrt (2 * Real.pi * (n - k : ℕ)) ≠ 0 := by positivity
    have : Real.exp (1 / (12 * (k : ℝ))) ≠ 0 := by positivity
    have : Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))) ≠ 0 := by positivity
    have : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    have : (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) ≠ 0 := by positivity
    field_simp
  rw [hrew]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hD_pos hD_le) (by positivity)

/-- Pairing-count ratio identity: for $k \le m$,
$\frac{\mathcal{F}(2k) \mathcal{F}(2(m - k))}{\mathcal{F}(2m)} =
\frac{\binom{m}{k}}{\binom{2m}{2k}}$. -/
theorem pairingCount_ratio_eq_choose_div {m k : ℕ} (hk : k ≤ m) :
    (pairingCount k : ℝ) * (pairingCount (m - k) : ℝ) / (pairingCount m : ℝ) =
      (m.choose k : ℝ) / ((2 * m).choose (2 * k) : ℝ) := by
  rw [cast_pairingCount, cast_pairingCount, cast_pairingCount,
    cast_choose_eq_div_factorial hk, cast_choose_eq_div_factorial (by omega : 2 * k ≤ 2 * m),
    show 2 * m - 2 * k = 2 * (m - k) by omega]
  have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  have : (2 : ℝ) ^ (m - k) ≠ 0 := by positivity
  have : (2 : ℝ) ^ m ≠ 0 := by positivity
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * (m - k)).factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  field_simp; exact hpow.symm

/-- Monotonicity of the pairing-count ratio $\binom{m}{k} / \binom{2m}{2k}$ on
$0 \le k \le \lfloor m / 2 \rfloor$. -/
theorem pairingCount_ratio_antitone {m a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ m) :
    (m.choose b : ℝ) / ((2 * m).choose (2 * b) : ℝ) ≤
      (m.choose a : ℝ) / ((2 * m).choose (2 * a) : ℝ) := by
  have hstep : ∀ k : ℕ, 2 * (k + 1) ≤ m →
      (m.choose (k + 1) : ℝ) / ((2 * m).choose (2 * (k + 1)) : ℝ) ≤
        (m.choose k : ℝ) / ((2 * m).choose (2 * k) : ℝ) := fun k hk ↦ by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    have hm1 : (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
      linarith [Nat.choose_succ_right_eq m k]
    have hm2 : (2 * k + 1) * (2 * k + 2) * (2 * m).choose (2 * (k + 1)) =
        (2 * m - 2 * k) * (2 * m - 2 * k - 1) * (2 * m).choose (2 * k) := by
      have ha := Nat.choose_succ_right_eq (2 * m) (2 * k)
      have hb' := Nat.choose_succ_right_eq (2 * m) (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show 2 * m - (2 * k + 1) = 2 * m - 2 * k - 1 by omega] at hb'
      nlinarith
    have hnat : m.choose (k + 1) * (2 * m).choose (2 * k) ≤
        m.choose k * (2 * m).choose (2 * (k + 1)) := by
      refine Nat.le_of_mul_le_mul_left ?_
        (show 0 < (2 * k + 1) * (2 * k + 2) * (k + 1) by positivity)
      have hL : (2 * k + 1) * (2 * k + 2) * (k + 1) *
          (m.choose (k + 1) * (2 * m).choose (2 * k)) =
          (2 * k + 1) * (2 * k + 2) * (m - k) * (m.choose k * (2 * m).choose (2 * k)) := by
        calc _ = (2 * k + 1) * (2 * k + 2) * ((k + 1) * m.choose (k + 1)) *
                (2 * m).choose (2 * k) := by ring
          _ = _ := by rw [hm1]; ring
      have hR : (2 * k + 1) * (2 * k + 2) * (k + 1) *
          (m.choose k * (2 * m).choose (2 * (k + 1))) =
          (k + 1) * (2 * m - 2 * k) * (2 * m - 2 * k - 1) *
            (m.choose k * (2 * m).choose (2 * k)) := by
        calc _ = (k + 1) * m.choose k *
                ((2 * k + 1) * (2 * k + 2) * (2 * m).choose (2 * (k + 1))) := by ring
          _ = _ := by rw [hm2]; ring
      rw [hL, hR]; refine Nat.mul_le_mul_right _ ?_
      have hlt : 2 * k + 1 ≤ 2 * (m - k) - 1 := by omega
      rw [show 2 * m - 2 * k = 2 * (m - k) by omega, show 2 * k + 2 = 2 * (k + 1) by omega]
      calc (2 * k + 1) * (2 * (k + 1)) * (m - k)
          = (k + 1) * (2 * (m - k)) * (2 * k + 1) := by ring
        _ ≤ (k + 1) * (2 * (m - k)) * (2 * (m - k) - 1) := Nat.mul_le_mul_left _ hlt
    exact_mod_cast hnat
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    exact if h : a = b + 1 then h ▸ le_rfl else (hstep b hb).trans (ih (by omega) (by omega))

private lemma pairingCount_eq_stirling_mul {j : ℕ} (hj : 1 ≤ j) :
    (pairingCount j : ℝ) = Real.sqrt 2 * (Stirling.stirlingSeq (2 * j) / Stirling.stirlingSeq j) *
      (2 * (j : ℝ) / Real.exp 1) ^ j := by
  rw [cast_pairingCount]
  have hfac : ∀ r : ℕ, r ≠ 0 → (r.factorial : ℝ) =
      Stirling.stirlingSeq r * (Real.sqrt (2 * r) * ((r : ℝ) / Real.exp 1) ^ r) := fun r hr ↦ by
    rw [Stirling.stirlingSeq]
    have : Real.sqrt (2 * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by
      have : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr); positivity
    field_simp
  rw [hfac (2 * j) (by omega), hfac j (by omega)]
  have hsq : Real.sqrt (2 * ((2 * j : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * j) := by
    push_cast; rw [← Real.sqrt_mul (by positivity), ← mul_assoc]
  have hpow : (((2 * j : ℕ) : ℝ) / Real.exp 1) ^ (2 * j) =
      (2 : ℝ) ^ j * (2 * (j : ℝ) / Real.exp 1) ^ j * ((j : ℝ) / Real.exp 1) ^ j := by
    push_cast; rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp
  rw [hsq, hpow]
  have : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have : Real.sqrt (2 * (j : ℝ)) ≠ 0 := by positivity
  have : ((j : ℝ) / Real.exp 1) ^ j ≠ 0 := by positivity
  have : (2 : ℝ) ^ j ≠ 0 := by positivity
  have : Stirling.stirlingSeq j ≠ 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (Stirling.stirlingSeq'_pos r).ne'
  field_simp

/-- Sharp entropy bound on the pairing-count ratio: for $m \ge 1$ and $0 \le k \le m$,
$\frac{\binom{m}{k}}{\binom{2m}{2k}} \le \sqrt{2} \exp(-m H(k / m))$. -/
theorem pairingCount_ratio_le_sqrt_two_mul_exp {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    (m.choose k : ℝ) / ((2 * m).choose (2 * k) : ℝ) ≤
      Real.sqrt 2 * Real.exp (-(m : ℝ) * binaryEntropy ((k : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  · rcases eq_or_ne k m with rfl | hkm
    · rw [div_self hm_pos.ne', binaryEntropy_one, mul_zero, Real.exp_zero, mul_one,
        Nat.choose_self, Nat.choose_self, Nat.cast_one, div_one]
      exact Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)
    · rw [← pairingCount_ratio_eq_choose_div hk]
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hmk_pos : 1 ≤ m - k := by omega
      have hexp_H : Real.exp (-(m : ℝ) * binaryEntropy ((k : ℝ) / (m : ℝ))) =
          ((2 * (k : ℝ) / Real.exp 1) ^ k * (2 * ((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k)) /
            (2 * (m : ℝ) / Real.exp 1) ^ m := by
        rw [neg_mul, Real.exp_neg, exp_mul_binaryEntropy_eq hk_pos (by omega), inv_div,
          div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
        have hadd : k + (m - k) = m := Nat.add_sub_of_le hk
        have hpow2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ m := by rw [← pow_add, hadd]
        have hpowe : (Real.exp 1) ^ k * (Real.exp 1) ^ (m - k) = (Real.exp 1) ^ m := by
          rw [← pow_add, hadd]
        have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp; rw [hpowe, ← hpow2]; ring
      have hpos : ∀ j : ℕ, 1 ≤ j → 0 < Stirling.stirlingSeq j := fun j hj ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        exact Stirling.stirlingSeq'_pos r
      set R : ℝ := (Stirling.stirlingSeq (2 * k) / Stirling.stirlingSeq k) *
        (Stirling.stirlingSeq (2 * (m - k)) / Stirling.stirlingSeq (m - k)) /
        (Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m)
      have hst_ratio :
          (pairingCount k : ℝ) * (pairingCount (m - k) : ℝ) / (pairingCount m : ℝ) =
            Real.sqrt 2 * R * Real.exp (-(m : ℝ) * binaryEntropy ((k : ℝ) / (m : ℝ))) := by
        rw [pairingCount_eq_stirling_mul hk_pos, pairingCount_eq_stirling_mul hmk_pos,
          pairingCount_eq_stirling_mul hm, hexp_H]; simp only [R]
        have : Real.sqrt 2 ≠ 0 := by positivity
        have : (2 * (m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
        have : Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ≠ 0 :=
          div_ne_zero (hpos _ (by omega)).ne' (hpos _ hm).ne'
        field_simp
      have hR_pos : 0 < R := div_pos (mul_pos (div_pos (hpos _ (by omega)) (hpos _ hk_pos))
        (div_pos (hpos _ (by omega)) (hpos _ hmk_pos))) (div_pos (hpos _ (by omega)) (hpos _ hm))
      have hR_le : R ≤ 1 := by
        rw [← Real.exp_log hR_pos, ← Real.exp_zero, Real.exp_le_exp]; simp only [R]
        rw [Real.log_div (mul_pos (div_pos (hpos _ (by omega)) (hpos _ hk_pos))
            (div_pos (hpos _ (by omega)) (hpos _ hmk_pos))).ne'
            (div_pos (hpos _ (by omega)) (hpos _ hm)).ne',
          Real.log_mul (div_pos (hpos _ (by omega)) (hpos _ hk_pos)).ne'
            (div_pos (hpos _ (by omega)) (hpos _ hmk_pos)).ne',
          Real.log_div (hpos _ (by omega)).ne' (hpos _ hk_pos).ne',
          Real.log_div (hpos _ (by omega)).ne' (hpos _ hmk_pos).ne',
          Real.log_div (hpos _ (by omega)).ne' (hpos _ hm).ne']
        have h1 := (log_stirlingSeq_sub_double_bounds hk_pos).1
        have h2 := (log_stirlingSeq_sub_double_bounds hmk_pos).1
        have h3 := (log_stirlingSeq_sub_double_bounds hm).2
        have ham : (1 : ℝ) / (24 * (m : ℝ)) ≤
            1 / (48 * (k : ℝ)) + 1 / (48 * ((m - k : ℕ) : ℝ)) := by
          have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
          have hmk_r : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr hmk_pos
          have hsum_km : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast Nat.add_sub_of_le hk
          have h4 : 4 * (k : ℝ) * ((m - k : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((k : ℝ) - ((m - k : ℕ) : ℝ))]
          rw [div_add_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      rw [hst_ratio]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR_le (by positivity)) (by positivity)).trans_eq (by ring)

end EntropyAndStirling

/-! ### 3. Exact Configuration Cut Distribution -/

section ExactCutCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev stubSide (d : V → ℕ) (A : Finset V) (inA : Bool) : Finset (Stub d) :=
  Finset.univ.filter (fun x : Stub d ↦ decide (x.1 ∈ A) = inA)

private def cutDecompInvFun {d : V → ℕ} (A : Finset V) (CA CB : Finset (Stub d))
    (eCross : (CA : Type _) ≃ (CB : Type _))
    (invA : FixedPointFreeInvolution {x : Stub d // x ∈ stubSide d A true \ CA})
    (invB : FixedPointFreeInvolution {x : Stub d // x ∈ stubSide d A false \ CB})
    (x : Stub d) : Stub d :=
  if hx1 : x ∈ CA then (eCross ⟨x, hx1⟩).val
  else if hx2 : x ∈ CB then (eCross.symm ⟨x, hx2⟩).val
  else if hx3 : x ∈ stubSide d A true \ CA then (invA ⟨x, hx3⟩).val
  else if hx4 : x ∈ stubSide d A false \ CB then (invB ⟨x, hx4⟩).val
  else x

private lemma cutDecompInvFun_eq1 {d : V → ℕ} (A : Finset V) {CA CB : Finset (Stub d)}
    (eCross : (CA : Type _) ≃ (CB : Type _)) (invA : _) (invB : _) {x : Stub d} (hx : x ∈ CA) :
    cutDecompInvFun A CA CB eCross invA invB x = (eCross ⟨x, hx⟩).val := by
  simp [cutDecompInvFun, hx]

private lemma cutDecompInvFun_eq2 {d : V → ℕ} (A : Finset V) {CA CB : Finset (Stub d)}
    (hCA : CA ⊆ stubSide d A true) (hCB : CB ⊆ stubSide d A false)
    (eCross : (CA : Type _) ≃ (CB : Type _)) (invA : _) (invB : _) {x : Stub d} (hx : x ∈ CB) :
    cutDecompInvFun A CA CB eCross invA invB x = (eCross.symm ⟨x, hx⟩).val := by
  have hx1 : x ∉ CA := fun h ↦
    (by simpa [stubSide] using hCB hx : x.1 ∉ A) (by simpa [stubSide] using hCA h)
  simp [cutDecompInvFun, hx1, hx]

private lemma cutDecompInvFun_eq3 {d : V → ℕ} (A : Finset V) {CA CB : Finset (Stub d)}
    (hCB : CB ⊆ stubSide d A false) (eCross : (CA : Type _) ≃ (CB : Type _)) (invA : _)
    (invB : _) {x : Stub d} (hx : x ∈ stubSide d A true \ CA) :
    cutDecompInvFun A CA CB eCross invA invB x = (invA ⟨x, hx⟩).val := by
  obtain ⟨hxSA, hx1⟩ := Finset.mem_sdiff.mp hx
  have hx2 : x ∉ CB := fun h ↦
    (by simpa [stubSide] using hCB h : x.1 ∉ A) (by simpa [stubSide] using hxSA)
  simp [cutDecompInvFun, hx1, hx2, hx]

private lemma cutDecompInvFun_eq4 {d : V → ℕ} (A : Finset V) {CA CB : Finset (Stub d)}
    (hCA : CA ⊆ stubSide d A true) (eCross : (CA : Type _) ≃ (CB : Type _)) (invA : _)
    (invB : _) {x : Stub d} (hx : x ∈ stubSide d A false \ CB) :
    cutDecompInvFun A CA CB eCross invA invB x = (invB ⟨x, hx⟩).val := by
  obtain ⟨hxSB, hx2⟩ := Finset.mem_sdiff.mp hx
  have hxB : x.1 ∉ A := by simpa [stubSide] using hxSB
  have hx1 : x ∉ CA := fun h ↦ hxB (by simpa [stubSide] using hCA h)
  have hx3 : x ∉ stubSide d A true \ CA := fun h ↦
    hxB (by simpa [stubSide] using (Finset.mem_sdiff.mp h).1)
  simp [cutDecompInvFun, hx1, hx2, hx3, hx]

private abbrev cutPair {d : V → ℕ} (A : Finset V) (C : Configuration d) :
    Finset (Stub d) × Finset (Stub d) :=
  (Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A),
   Finset.univ.filter (fun x : Stub d ↦ x.1 ∉ A ∧ (C x).1 ∈ A))

private def cutFiberEquiv {d : V → ℕ} (A : Finset V) {CA CB : Finset (Stub d)}
    (hCA : CA ⊆ stubSide d A true) (hCB : CB ⊆ stubSide d A false) :
    {C : Configuration d // cutPair A C = (CA, CB)} ≃
      ((CA : Type _) ≃ (CB : Type _)) ×
      FixedPointFreeInvolution {x : Stub d // x ∈ stubSide d A true \ CA} ×
      FixedPointFreeInvolution {x : Stub d // x ∈ stubSide d A false \ CB} where
  toFun := fun ⟨C, hP⟩ ↦
    have h1 : Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A) = CA :=
      (Prod.mk.inj hP).1
    have h2 : Finset.univ.filter (fun x : Stub d ↦ x.1 ∉ A ∧ (C x).1 ∈ A) = CB :=
      (Prod.mk.inj hP).2
    ({ toFun := fun ⟨x, hx⟩ ↦ ⟨C x, h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (h1.symm ▸ hx)).2.2,
        by rw [C.apply_apply]; exact (Finset.mem_filter.mp (h1.symm ▸ hx)).2.1⟩⟩
       invFun := fun ⟨y, hy⟩ ↦ ⟨C y, h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (h2.symm ▸ hy)).2.2,
        by rw [C.apply_apply]; exact (Finset.mem_filter.mp (h2.symm ▸ hy)).2.1⟩⟩
       left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (C.apply_apply x)
       right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (C.apply_apply y) },
     FixedPointFreeInvolution.ofFun
       (fun ⟨x, hx⟩ ↦ ⟨C x, by
         obtain ⟨hxSA, hxnotCA⟩ := Finset.mem_sdiff.mp hx
         have hxA : x.1 ∈ A := by simpa [stubSide] using hxSA
         have hCxA : (C x).1 ∈ A := by
           by_contra hnot
           exact hxnotCA (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hnot⟩)
         refine Finset.mem_sdiff.mpr ⟨by simp [stubSide, hCxA], fun h ↦ ?_⟩
         exact (Finset.mem_filter.mp (h1.symm ▸ h)).2.2 (by rw [C.apply_apply]; exact hxA)⟩)
       (fun ⟨x, _⟩ ↦ Subtype.ext (C.apply_apply x))
       (fun ⟨x, _⟩ h ↦ C.apply_ne_self x (congrArg Subtype.val h)),
     FixedPointFreeInvolution.ofFun
       (fun ⟨x, hx⟩ ↦ ⟨C x, by
         obtain ⟨hxSB, hxnotCB⟩ := Finset.mem_sdiff.mp hx
         have hxB : x.1 ∉ A := by simpa [stubSide] using hxSB
         have hCxB : (C x).1 ∉ A := fun h ↦
           hxnotCB (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, h⟩)
         refine Finset.mem_sdiff.mpr ⟨by simp [stubSide, hCxB], fun h ↦ hxB ?_⟩
         have hmem := (Finset.mem_filter.mp (h2.symm ▸ h)).2.2
         rwa [C.apply_apply] at hmem⟩)
       (fun ⟨x, _⟩ ↦ Subtype.ext (C.apply_apply x))
       (fun ⟨x, _⟩ h ↦ C.apply_ne_self x (congrArg Subtype.val h)))
  invFun := fun ⟨eCross, invA, invB⟩ ↦
    have hpart : ∀ x : Stub d, x ∈ CA ∨ x ∈ CB ∨
        x ∈ stubSide d A true \ CA ∨ x ∈ stubSide d A false \ CB := fun x ↦ by
      by_cases hxA : x.1 ∈ A
      · exact if hxC : x ∈ CA then Or.inl hxC else
          Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨by simp [stubSide, hxA], hxC⟩)))
      · exact if hxC : x ∈ CB then Or.inr (Or.inl hxC) else
          Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨by simp [stubSide, hxA], hxC⟩)))
    let C : Configuration d := FixedPointFreeInvolution.ofFun
      (cutDecompInvFun A CA CB eCross invA invB)
      (fun x ↦ by
        rcases hpart x with hx | hx | hx | hx
        · rw [cutDecompInvFun_eq1 A eCross invA invB hx,
            cutDecompInvFun_eq2 A hCA hCB eCross invA invB (eCross ⟨x, hx⟩).property]
          exact congrArg Subtype.val (eCross.symm_apply_apply ⟨x, hx⟩)
        · rw [cutDecompInvFun_eq2 A hCA hCB eCross invA invB hx,
            cutDecompInvFun_eq1 A eCross invA invB (eCross.symm ⟨x, hx⟩).property]
          exact congrArg Subtype.val (eCross.apply_symm_apply ⟨x, hx⟩)
        · rw [cutDecompInvFun_eq3 A hCB eCross invA invB hx,
            cutDecompInvFun_eq3 A hCB eCross invA invB (invA ⟨x, hx⟩).property]
          exact congrArg Subtype.val (invA.apply_apply ⟨x, hx⟩)
        · rw [cutDecompInvFun_eq4 A hCA eCross invA invB hx,
            cutDecompInvFun_eq4 A hCA eCross invA invB (invB ⟨x, hx⟩).property]
          exact congrArg Subtype.val (invB.apply_apply ⟨x, hx⟩))
      (fun x ↦ by
        rcases hpart x with hx | hx | hx | hx
        · rw [cutDecompInvFun_eq1 A eCross invA invB hx]; intro heq
          have hA : x.1 ∈ A := by simpa [stubSide] using hCA hx
          have hB : (eCross ⟨x, hx⟩).val.1 ∉ A := by
              simpa [stubSide] using hCB (eCross ⟨x, hx⟩).property
          exact hB (congrArg Sigma.fst heq ▸ hA)
        · rw [cutDecompInvFun_eq2 A hCA hCB eCross invA invB hx]; intro heq
          have hB : x.1 ∉ A := by simpa [stubSide] using hCB hx
          have hA : (eCross.symm ⟨x, hx⟩).val.1 ∈ A := by
            simpa [stubSide] using hCA (eCross.symm ⟨x, hx⟩).property
          exact hB (congrArg Sigma.fst heq ▸ hA)
        · rw [cutDecompInvFun_eq3 A hCB eCross invA invB hx]
          exact fun heq ↦ invA.apply_ne_self ⟨x, hx⟩ (Subtype.ext heq)
        · rw [cutDecompInvFun_eq4 A hCA eCross invA invB hx]
          exact fun heq ↦ invB.apply_ne_self ⟨x, hx⟩ (Subtype.ext heq))
    ⟨C, Prod.ext
      (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hxA, hCx⟩ ↦ ?_, fun hx ↦ ⟨by simpa [stubSide] using hCA hx, ?_⟩⟩
          · by_contra hnot
            have hx3 : x ∈ stubSide d A true \ CA :=
              Finset.mem_sdiff.mpr ⟨by simp [stubSide, hxA], hnot⟩
            have hmem : (invA ⟨x, hx3⟩).val.1 ∈ A := by
              simpa [stubSide] using (Finset.mem_sdiff.mp (invA ⟨x, hx3⟩).property).1
            have hCx_eq : C x = (invA ⟨x, hx3⟩).val :=
              cutDecompInvFun_eq3 A hCB eCross invA invB hx3
            exact hCx (hCx_eq ▸ hmem)
          · rw [show C x = (eCross ⟨x, hx⟩).val from cutDecompInvFun_eq1 A eCross invA invB hx]
            simpa [stubSide] using hCB (eCross ⟨x, hx⟩).property)
      (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hxB, hCx⟩ ↦ ?_, fun hx ↦ ⟨by simpa [stubSide] using hCB hx, ?_⟩⟩
          · by_contra hnot
            have hx4 : x ∈ stubSide d A false \ CB :=
              Finset.mem_sdiff.mpr ⟨by simp [stubSide, hxB], hnot⟩
            have hmem : (invB ⟨x, hx4⟩).val.1 ∉ A := by
              simpa [stubSide] using (Finset.mem_sdiff.mp (invB ⟨x, hx4⟩).property).1
            have hCx_eq : C x = (invB ⟨x, hx4⟩).val :=
              cutDecompInvFun_eq4 A hCA eCross invA invB hx4
            exact hmem (hCx_eq ▸ hCx)
          · rw [show C x = (eCross.symm ⟨x, hx⟩).val from
              cutDecompInvFun_eq2 A hCA hCB eCross invA invB hx]
            simpa [stubSide] using hCA (eCross.symm ⟨x, hx⟩).property)⟩
  left_inv := fun ⟨C, hP⟩ ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hP
    apply Subtype.ext; apply FixedPointFreeInvolution.ext; intro x
    dsimp only [FixedPointFreeInvolution.ofFun_apply]
    by_cases hxA : x.1 ∈ A
    · exact if hCxA : (C x).1 ∉ A then
        cutDecompInvFun_eq1 A _ _ _ (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hCxA⟩)
      else cutDecompInvFun_eq3 A hCB _ _ _
        (Finset.mem_sdiff.mpr ⟨by simp [stubSide, hxA], by rw [← h1]; simp [hCxA]⟩)
    · exact if hCxA : (C x).1 ∈ A then
        cutDecompInvFun_eq2 A hCA hCB _ _ _
          (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hCxA⟩)
      else cutDecompInvFun_eq4 A hCA _ _ _
        (Finset.mem_sdiff.mpr ⟨by simp [stubSide, hxA], by rw [← h2]; simp [hCxA]⟩)
  right_inv := fun ⟨eCross, invA, invB⟩ ↦
    Prod.ext
      (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (cutDecompInvFun_eq1 A eCross invA invB hx))
      (Prod.ext
        (FixedPointFreeInvolution.ext fun ⟨x, hx⟩ ↦
          Subtype.ext (cutDecompInvFun_eq3 A hCB eCross invA invB hx))
        (FixedPointFreeInvolution.ext fun ⟨x, hx⟩ ↦
          Subtype.ext (cutDecompInvFun_eq4 A hCA eCross invA invB hx)))

/-- Exact count of configurations $C \in \mathbb{CM}(\mathbf{d})$ with
$e^{\mathrm{full}}_C(A, A^c) = r$ when $\mathrm{vol}_d(A) = r + 2a$ and
$\mathrm{vol}_d(A^c) = r + 2b$. -/
theorem card_filter_cutStubCount_eq {d : V → ℕ} (A : Finset V) {r a b : ℕ}
    (ha : stubVolume d A = r + 2 * a) (hb : stubVolume d Aᶜ = r + 2 * b) :
    #(Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = r)) =
      (stubVolume d A).choose r * (stubVolume d Aᶜ).choose r * r.factorial *
        pairingCount a * pairingCount b := by
  classical
  have hcard_SA : #(stubSide d A true) = stubVolume d A := by
    rw [stubVolume_def, ← card_filter_stub_fst_mem d A]
    exact congrArg Finset.card (by ext x; simp [stubSide])
  have hcard_SB : #(stubSide d A false) = stubVolume d Aᶜ := by
    rw [stubVolume_def, ← card_filter_stub_fst_mem d Aᶜ]
    exact congrArg Finset.card (by ext x; simp [stubSide])
  let S := Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = r)
  let T := (stubSide d A true).powersetCard r ×ˢ (stubSide d A false).powersetCard r
  have hmaps : ∀ C ∈ S, cutPair A C ∈ T := fun C hC ↦ by
    have hr : cutStubCount C A = r := (Finset.mem_filter.mp hC).2
    have hCB_card : #(cutPair A C).2 = r := by
      have : (cutPair A C).2 = Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ Aᶜ ∧ (C x).1 ∉ Aᶜ) := by
        ext x; simp
      rw [this, ← cutStubCount_def, cutStubCount_compl, hr]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr
         ⟨fun _ hx ↦ by simp [stubSide, (Finset.mem_filter.mp hx).2.1], hr⟩,
       Finset.mem_powersetCard.mpr
         ⟨fun _ hx ↦ by simp [stubSide, (Finset.mem_filter.mp hx).2.1], hCB_card⟩⟩
  rw [show #(Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = r)) = #S from rfl,
    Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ P ∈ T, #(S.filter (fun C ↦ cutPair A C = P)) =
      r.factorial * pairingCount a * pairingCount b := fun ⟨CA, CB⟩ hP ↦ by
    obtain ⟨hCA_mem, hCB_mem⟩ := Finset.mem_product.mp hP
    obtain ⟨hCA_sub, hCA_card⟩ := Finset.mem_powersetCard.mp hCA_mem
    obtain ⟨hCB_sub, hCB_card⟩ := Finset.mem_powersetCard.mp hCB_mem
    have hS_eq : S.filter (fun C ↦ cutPair A C = (CA, CB)) =
        Finset.univ.filter (fun C : Configuration d ↦ cutPair A C = (CA, CB)) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [cutStubCount_def, (Prod.mk.inj h).1, hCA_card], h⟩⟩
    rw [hS_eq, ← Fintype.card_subtype, Fintype.card_congr (cutFiberEquiv A hCA_sub hCB_sub),
      Fintype.card_prod, Fintype.card_prod]
    have h1 : Fintype.card (CA : Type _) = r := by rw [Fintype.card_coe, hCA_card]
    have h2 : Fintype.card (CB : Type _) = r := by rw [Fintype.card_coe, hCB_card]
    have hcard_e : Fintype.card ((CA : Type _) ≃ (CB : Type _)) = r.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans h2.symm)), h1]
    have hcard_iA :
        Fintype.card (FixedPointFreeInvolution {x : Stub d // x ∈ stubSide d A true \ CA}) =
          pairingCount a :=
      FixedPointFreeInvolution.card_of_card_eq_two_mul a (by
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset hCA_sub, hcard_SA, hCA_card, ha]; omega)
    have hcard_iB :
        Fintype.card (FixedPointFreeInvolution {x : Stub d // x ∈ stubSide d A false \ CB}) =
          pairingCount b :=
      FixedPointFreeInvolution.card_of_card_eq_two_mul b (by
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset hCB_sub, hcard_SB, hCB_card, hb]; omega)
    rw [hcard_e, hcard_iA, hcard_iB]; ring
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard, hcard_SA, hcard_SB]; ring

/-- If `stubVolume d A - r` is odd, no configuration can have `cutStubCount C A = r`. -/
theorem cutStubCount_parity {d : V → ℕ} (C : Configuration d) (A : Finset V) :
    Even (stubVolume d A - cutStubCount C A) := by
  classical
  let intA := Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∈ A)
  let crossA := Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A)
  have hcard_sum : #intA + #crossA = stubVolume d A := by
    rw [stubVolume_def, ← card_filter_stub_fst_mem d A]
    have hdisj : Disjoint intA crossA := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    refine congrArg Finset.card (by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, intA,
        crossA]; tauto)
  have hsub : stubVolume d A - cutStubCount C A = #intA := by
    change stubVolume d A - #crossA = #intA; omega
  rw [hsub]
  let invA : FixedPointFreeInvolution {x : Stub d // x ∈ intA} :=
    FixedPointFreeInvolution.ofFun
      (fun ⟨x, hx⟩ ↦ ⟨C x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2.2, by rw [C.apply_apply]; exact (Finset.mem_filter.mp hx).2.1⟩⟩)
      (fun ⟨x, _⟩ ↦ Subtype.ext (C.apply_apply x))
      (fun ⟨x, _⟩ h ↦ C.apply_ne_self x (congrArg Subtype.val h))
  simpa [Fintype.card_coe] using invA.even_card

/-- Exact trinomial cut distribution:
$\Pr_d(e^{\mathrm{full}}_C(A, A^c) = r) = \frac{2^r m! / (r! a! b!)}{\binom{2m}{s}}$. -/
theorem configProb_cutStubCount_eq_trinomial {d : V → ℕ} {m : ℕ}
    (hd : degreeSequenceSum d = 2 * m) (A : Finset V) {r a b : ℕ}
    (ha : stubVolume d A = r + 2 * a) (hb : stubVolume d Aᶜ = r + 2 * b) :
    configProb d (fun C ↦ cutStubCount C A = r) =
      ((2 : ℝ) ^ r * ((m.factorial : ℝ) /
        ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)))) /
      ((2 * m).choose (stubVolume d A) : ℝ) := by
  rw [configProb_def, card_filter_cutStubCount_eq A ha hb,
    card_configuration_eq_pairingCount hd]
  have hsum : r + a + b = m := by have := stubVolume_add_compl d A; omega
  have hs_le : stubVolume d A ≤ 2 * m := hd ▸ stubVolume_le_degreeSequenceSum d A
  have hs_sub : 2 * m - stubVolume d A = stubVolume d Aᶜ := by rw [← hd, stubVolume_compl]
  push_cast
  rw [cast_choose_eq_div_factorial (by omega : r ≤ stubVolume d A),
    cast_choose_eq_div_factorial (by omega : r ≤ stubVolume d Aᶜ),
    cast_choose_eq_div_factorial hs_le, hs_sub,
    show stubVolume d A - r = 2 * a by omega, show stubVolume d Aᶜ - r = 2 * b by omega,
    cast_pairingCount, cast_pairingCount, cast_pairingCount]
  have hpow2 : (2 : ℝ) ^ r * (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ m := by
    rw [← pow_add, ← pow_add, hsum]
  have : ((stubVolume d A).factorial : ℝ) ≠ 0 := by positivity
  have : ((stubVolume d Aᶜ).factorial : ℝ) ≠ 0 := by positivity
  have : (r.factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * a).factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * b).factorial : ℝ) ≠ 0 := by positivity
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  have : (b.factorial : ℝ) ≠ 0 := by positivity
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  have : (2 : ℝ) ^ a ≠ 0 := by positivity
  have : (2 : ℝ) ^ b ≠ 0 := by positivity
  have : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp; rw [← hpow2]; ring

/-- Exact zero-cut probability when $\mathrm{vol}_d(A) = 2a$:
$\Pr_d(e^{\mathrm{full}}_C(A, A^c) = 0) = \frac{\binom{m}{a}}{\binom{2m}{2a}}$. -/
theorem configProb_cutStubCount_eq_zero {d : V → ℕ} {m a : ℕ}
    (hd : degreeSequenceSum d = 2 * m) (A : Finset V) (ha : stubVolume d A = 2 * a) :
    configProb d (fun C ↦ cutStubCount C A = 0) =
      (m.choose a : ℝ) / ((2 * m).choose (2 * a) : ℝ) := by
  have ham : a ≤ m := by have := stubVolume_le_degreeSequenceSum d A; omega
  have hb : stubVolume d Aᶜ = 0 + 2 * (m - a) := by rw [stubVolume_compl, hd, ha]; omega
  rw [configProb_def, card_filter_cutStubCount_eq A (by omega : stubVolume d A = 0 + 2 * a) hb,
    card_configuration_eq_pairingCount hd]
  simp only [Nat.choose_zero_right, Nat.factorial_zero, one_mul, mul_one, Nat.cast_mul]
  exact pairingCount_ratio_eq_choose_div ham

/-- Zero-cut probability upper bound for any subset $A$ (even or odd volume):
$\Pr_d(e^{\mathrm{full}}_C(A, A^c) = 0) \le \sqrt{2} \exp(-\frac{L}{2} H(s / L))$ for $m \ge 1$. -/
theorem configProb_cutStubCount_eq_zero_le {d : V → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hd : degreeSequenceSum d = 2 * m) (A : Finset V) :
    configProb d (fun C ↦ cutStubCount C A = 0) ≤
      Real.sqrt 2 * Real.exp (-((degreeSequenceSum d : ℝ) / 2) *
        binaryEntropy ((stubVolume d A : ℝ) / (degreeSequenceSum d : ℝ))) := by
  by_cases heven : Even (stubVolume d A)
  · obtain ⟨a, ha⟩ := heven
    have ha' : stubVolume d A = 2 * a := by omega
    have ham : a ≤ m := by have := stubVolume_le_degreeSequenceSum d A; omega
    rw [configProb_cutStubCount_eq_zero hd A ha']
    refine (pairingCount_ratio_le_sqrt_two_mul_exp hm ham).trans_eq ?_
    rw [hd, ha']; congr 2; push_cast; field_simp
  · have hemp : Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro C _ h0
      have := cutStubCount_parity C A; rw [h0, Nat.sub_zero] at this; exact heven this
    rw [configProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

/-! ### 4. KL Rate Exponent and Uniform Small-Cut Decay -/

/-- Rate exponent $F(x, \alpha)$ in the configuration-model cut bound. -/
noncomputable def cutRateExponent (x α : ℝ) : ℝ :=
  -(α * x) * Real.log (α * x) - ((1 - α) * x / 2) * Real.log ((1 - α) * x) -
    ((1 - (1 + α) * x) / 2) * Real.log (1 - (1 + α) * x) - binaryEntropy x

theorem cutRateExponent_def (x α : ℝ) :
    cutRateExponent x α =
      -(α * x) * Real.log (α * x) - ((1 - α) * x / 2) * Real.log ((1 - α) * x) -
        ((1 - (1 + α) * x) / 2) * Real.log (1 - (1 + α) * x) - binaryEntropy x := rfl

private lemma trinomial_mul_pow_le_one {m r a b : ℕ} (hsum : r + a + b = m)
    {p₁ p₂ p₃ : ℝ} (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hp3 : 0 ≤ p₃) (hp : p₁ + p₂ + p₃ = 1) :
    ((m.factorial : ℝ) / ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))) *
      (p₁ ^ r * p₂ ^ a * p₃ ^ b) ≤ 1 := by
  have hbin : ∀ (N k : ℕ) (u v : ℝ), k ≤ N → 0 ≤ u → 0 ≤ v →
      (N.choose k : ℝ) * u ^ k * v ^ (N - k) ≤ (u + v) ^ N := fun N k u v hk hu hv ↦ by
    rw [add_pow, show (N.choose k : ℝ) * u ^ k * v ^ (N - k) =
      u ^ k * v ^ (N - k) * (N.choose k : ℝ) by ring]
    exact Finset.single_le_sum (f := fun j ↦ u ^ j * v ^ (N - j) * (N.choose j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h1 : (m.choose r : ℝ) * p₁ ^ r * (p₂ + p₃) ^ (a + b) ≤ (p₁ + (p₂ + p₃)) ^ m := by
    simpa [show m - r = a + b by omega] using
      hbin m r p₁ (p₂ + p₃) (by omega) hp1 (by positivity)
  have h2 : ((a + b).choose a : ℝ) * p₂ ^ a * p₃ ^ b ≤ (p₂ + p₃) ^ (a + b) := by
    simpa using hbin (a + b) a p₂ p₃ (Nat.le_add_right a b) hp2 hp3
  have hch : (m.choose r : ℝ) * ((a + b).choose a : ℝ) =
      (m.factorial : ℝ) / ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)) := by
    rw [cast_choose_eq_div_factorial (by omega : r ≤ m), show m - r = a + b by omega,
      cast_choose_eq_div_factorial (Nat.le_add_right a b), Nat.add_sub_cancel_left]
    have : ((a + b).factorial : ℝ) ≠ 0 := by positivity
    have : (r.factorial : ℝ) ≠ 0 := by positivity
    have : (a.factorial : ℝ) ≠ 0 := by positivity
    have : (b.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  calc ((m.factorial : ℝ) / ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))) *
        (p₁ ^ r * p₂ ^ a * p₃ ^ b)
      = (m.choose r : ℝ) * p₁ ^ r * (((a + b).choose a : ℝ) * p₂ ^ a * p₃ ^ b) := by
        rw [← hch]; ring
    _ ≤ (m.choose r : ℝ) * p₁ ^ r * (p₂ + p₃) ^ (a + b) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (p₁ + (p₂ + p₃)) ^ m := h1
    _ = 1 := by rw [← add_assoc, hp, one_pow]

/-- Exact-value upper bound via the KL rate exponent:
$\Pr_d(e^{\mathrm{full}}_C(A, A^c) = r) \le 3 \sqrt{s} \exp(2m F(s / (2m), r / s))$. -/
theorem configProb_cutStubCount_eq_le {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m)
    (A : Finset V) (hs1 : 1 ≤ stubVolume d A) (hs2 : 2 * stubVolume d A ≤ degreeSequenceSum d)
    {r : ℕ} (hr : r ≤ stubVolume d A) :
    configProb d (fun C ↦ cutStubCount C A = r) ≤
      3 * Real.sqrt (stubVolume d A) * Real.exp ((degreeSequenceSum d : ℝ) *
        cutRateExponent ((stubVolume d A : ℝ) / (degreeSequenceSum d : ℝ))
          ((r : ℝ) / (stubVolume d A : ℝ))) := by
  by_cases heven : Even (stubVolume d A - r)
  · obtain ⟨a, ha⟩ := heven
    have ha' : stubVolume d A = r + 2 * a := by omega
    have hb' : stubVolume d Aᶜ = r + 2 * (m - r - a) := by rw [stubVolume_compl, hd]; omega
    have hsum : r + a + (m - r - a) = m := by omega
    let b : ℕ := m - r - a; let s : ℕ := stubVolume d A; let L : ℕ := degreeSequenceSum d
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    let x : ℝ := (s : ℝ) / (L : ℝ); let α : ℝ := (r : ℝ) / (s : ℝ)
    have hL2m : (L : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd
    have hp1_eq : (r : ℝ) / (m : ℝ) = 2 * (α * x) := by dsimp only [α, x]; rw [hL2m]; field_simp
    have hp2_eq : (a : ℝ) / (m : ℝ) = (1 - α) * x := by
      have : (2 : ℝ) * (a : ℝ) + (r : ℝ) = (s : ℝ) := by
        exact_mod_cast (by omega : 2 * a + r = s)
      dsimp only [α, x]; rw [hL2m]; field_simp; linarith
    have hp3_eq : (b : ℝ) / (m : ℝ) = 1 - (1 + α) * x := by
      have : (2 : ℝ) * (b : ℝ) + (s : ℝ) + (r : ℝ) = (2 : ℝ) * (m : ℝ) := by
        exact_mod_cast (by omega : 2 * b + s + r = 2 * m)
      dsimp only [α, x]; rw [hL2m]; field_simp; linarith
    have hp_sum : (r : ℝ) / (m : ℝ) + (a : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ) = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hm_pos.ne']; exact_mod_cast hsum
    have htri := trinomial_mul_pow_le_one hsum (by positivity : 0 ≤ (r : ℝ) / (m : ℝ))
      (by positivity : 0 ≤ (a : ℝ) / (m : ℝ)) (by positivity : 0 ≤ (b : ℝ) / (m : ℝ)) hp_sum
    have hdiv_zero : ∀ k : ℕ, (k : ℝ) / (m : ℝ) = 0 → k = 0 := fun k hk ↦ by
      rcases div_eq_zero_iff.mp hk with h' | h'
      · exact Nat.cast_eq_zero.mp h'
      · exact absurd h' hm_pos.ne'
    have hpos_pow : ∀ (k : ℕ) (p : ℝ), 0 ≤ p → (p = 0 → k = 0) → 0 < p ^ k := fun k p hp h0 ↦ by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · exact pow_pos (lt_of_le_of_ne hp (fun h ↦ hk (h0 h.symm))) k
    have hpow_exp : ∀ (k : ℕ) (p : ℝ), 0 ≤ p → (p = 0 → k = 0) →
        p ^ k = Real.exp ((k : ℝ) * Real.log p) := fun k p hp h0 ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [Real.exp_natCast_mul, Real.exp_log (lt_of_le_of_ne hp (fun h ↦ hk0 (h0 h.symm)))]
    let E : ℝ := -(α * x) * Real.log (α * x) - ((1 - α) * x / 2) * Real.log ((1 - α) * x) -
      ((1 - (1 + α) * x) / 2) * Real.log (1 - (1 + α) * x)
    have hnum_le : (2 : ℝ) ^ r *
        ((m.factorial : ℝ) / ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))) ≤
        Real.exp ((L : ℝ) * E) := by
      have hp_pos : 0 < ((r : ℝ) / (m : ℝ)) ^ r * ((a : ℝ) / (m : ℝ)) ^ a *
          ((b : ℝ) / (m : ℝ)) ^ b :=
        mul_pos (mul_pos (hpos_pow r _ (by positivity) (hdiv_zero r))
          (hpos_pow a _ (by positivity) (hdiv_zero a)))
          (hpos_pow b _ (by positivity) (hdiv_zero b))
      have hle_inv : (m.factorial : ℝ) /
          ((r.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ)) ≤
          (((r : ℝ) / (m : ℝ)) ^ r * ((a : ℝ) / (m : ℝ)) ^ a *
            ((b : ℝ) / (m : ℝ)) ^ b)⁻¹ := by
        rw [← one_div]; exact (le_div_iff₀ hp_pos).mpr htri
      have h2r_eq : (2 : ℝ) ^ r *
          (((r : ℝ) / (m : ℝ)) ^ r * ((a : ℝ) / (m : ℝ)) ^ a *
            ((b : ℝ) / (m : ℝ)) ^ b)⁻¹ = Real.exp ((L : ℝ) * E) := by
        have h2r_comb : (2 : ℝ) ^ r * (((r : ℝ) / (m : ℝ)) ^ r)⁻¹ = ((α * x) ^ r)⁻¹ := by
          rw [hp1_eq, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, h2r_comb, hp2_eq, hp3_eq,
          hpow_exp r (α * x) (by positivity)
            (fun h ↦ hdiv_zero r (by rw [hp1_eq, h, mul_zero])),
          hpow_exp a ((1 - α) * x) (by rw [← hp2_eq]; positivity)
            (fun h ↦ hdiv_zero a (hp2_eq.trans h)),
          hpow_exp b (1 - (1 + α) * x) (by rw [← hp3_eq]; positivity)
            (fun h ↦ hdiv_zero b (hp3_eq.trans h)),
          ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have hr_eq : (r : ℝ) = (L : ℝ) * (α * x) := by dsimp only [α, x]; field_simp
        have ha_eq : (a : ℝ) = (L : ℝ) * ((1 - α) * x / 2) := by rw [← hp2_eq, hL2m]; field_simp
        have hb_eq : (b : ℝ) = (L : ℝ) * ((1 - (1 + α) * x) / 2) := by
          rw [← hp3_eq, hL2m]; field_simp
        dsimp only [E]; rw [hr_eq, ha_eq, hb_eq]; ring
      rw [← h2r_eq]; exact mul_le_mul_of_nonneg_left hle_inv (by positivity)
    have hch_low' : 1 / (3 * Real.sqrt s) * Real.exp ((L : ℝ) * binaryEntropy x) ≤
        ((2 * m).choose s : ℝ) := by
      rw [← hd]; exact div_three_sqrt_mul_exp_binaryEntropy_le_choose hs1 hs2
    rw [configProb_cutStubCount_eq_trinomial hd A ha' hb']
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hch_low').trans_eq ?_
    have hexp_div : ∀ u v : ℝ, Real.exp u / (1 / (3 * Real.sqrt s) * Real.exp v) =
        3 * Real.sqrt s * Real.exp (u - v) := fun u v ↦ by
      rw [Real.exp_sub]
      have : Real.exp v ≠ 0 := by positivity
      have : Real.sqrt (s : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hexp_div]; congr 2; rw [cutRateExponent_def]; dsimp only [E, L, x, α, s]; ring
  · have hemp : Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro C _ hC
      have := cutStubCount_parity C A; rw [hC] at this; exact heven this
    rw [configProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

private lemma neg_mul_log_sub_le {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    -(t₂ * Real.log t₂) - -(t₁ * Real.log t₁) ≤ (-1 - Real.log t₁) * (t₂ - t₁) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht₁ ht₂)
  rw [Real.log_div ht₁.ne' ht₂.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ht₂.le
  have hdiv : t₂ * (t₁ / t₂ - 1) = t₁ - t₂ := by field_simp
  linarith

/-- Uniform rate-exponent bound for $\alpha \in [0, 1/100]$ and $x \in (0, 1/2]$:
$F(x, \alpha) \le -\frac{9}{20} H(x)$. -/
theorem cutRateExponent_le_neg_nine_twentieths_binaryEntropy {x α : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 100) :
    cutRateExponent x α ≤ -(9 / 20 : ℝ) * binaryEntropy x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1mα : 0 < 1 - α := by linarith
  have h1m1αx : 0 < 1 - (1 + α) * x := by nlinarith
  have h2F : 2 * cutRateExponent x α + binaryEntropy x =
      -(α * x * Real.log x) + x * (-(2 * α * Real.log α) - (1 - α) * Real.log (1 - α)) +
        (-(1 - (1 + α) * x) * Real.log (1 - (1 + α) * x) - (-(1 - x) * Real.log (1 - x))) := by
    rw [cutRateExponent_def, binaryEntropy_def]
    have hlog1 : α * x * Real.log (α * x) = α * x * Real.log α + α * x * Real.log x := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simp
      · rw [Real.log_mul hα_pos.ne' hx0.ne']; ring
    have hlog2 : (1 - α) * x * Real.log ((1 - α) * x) =
        (1 - α) * x * Real.log (1 - α) + (1 - α) * x * Real.log x := by
      rw [Real.log_mul h1mα.ne' hx0.ne']; ring
    linarith
  have hconc : -(1 - (1 + α) * x) * Real.log (1 - (1 + α) * x) -
      (-(1 - x) * Real.log (1 - x)) ≤ α * x := by
    have h := neg_mul_log_sub_le h1mx h1m1αx
    have : (-1 - Real.log (1 - x)) * ((1 - (1 + α) * x) - (1 - x)) =
        α * x + α * x * Real.log (1 - x) := by ring
    have : α * x * Real.log (1 - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos h1mx.le (by linarith))
    linarith
  have hg_bound : α - 2 * α * Real.log α - (1 - α) * Real.log (1 - α) ≤ 115 / 1000 := by
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 100),
        HasDerivAt (fun s : ℝ ↦ s - 2 * s * Real.log s - (1 - s) * Real.log (1 - s))
          (Real.log ((1 - t) / t ^ 2)) t := fun t ht ↦ by
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s ↦ 2 * (s * Real.log s)) (2 * (Real.log t + 1)) t :=
        (Real.hasDerivAt_mul_log ht.1.ne').const_mul 2
      have hd2 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s))
          ((Real.log (1 - t) + 1) * -1) t :=
        HasDerivAt.comp t (Real.hasDerivAt_mul_log h1t.ne') ((hasDerivAt_id t).const_sub (1 : ℝ))
      have hd := ((hasDerivAt_id t).fun_sub hd1).fun_sub hd2
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [id]; ring
      · rw [Real.log_div h1t.ne' (pow_ne_zero 2 ht.1.ne'), Real.log_pow]; push_cast; ring
    have hmono_open : MonotoneOn
        (fun t : ℝ ↦ t - 2 * t * Real.log t - (1 - t) * Real.log (1 - t))
        (Set.Ioc 0 (1 / 100)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 100)) ?_ ?_ ?_
      · exact ContinuousOn.sub (ContinuousOn.sub continuousOn_id
          ((continuousOn_const.mul continuousOn_id).mul
            (Real.continuousOn_log.mono fun t ht ↦ ht.1.ne')))
          ((continuousOn_const.sub continuousOn_id).mul
            (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
              fun t ht ↦ ne_of_gt (by linarith [ht.2])))
      · intro t ht; rw [interior_Ioc] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ioc] at ht; rw [(hderiv t ht).deriv]
        exact Real.log_nonneg ((one_le_div (sq_pos_of_pos ht.1)).mpr (by nlinarith [ht.1, ht.2]))
    have hle : α - 2 * α * Real.log α - (1 - α) * Real.log (1 - α) ≤
        (1 / 100 : ℝ) - 2 * (1 / 100) * Real.log (1 / 100) -
          (1 - 1 / 100) * Real.log (1 - 1 / 100) := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simp only [zero_sub, mul_zero, sub_zero, Real.log_one]
        linarith [mul_log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num),
          mul_log_nonpos (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100) (by norm_num)]
      · exact hmono_open ⟨hα_pos, hα1⟩ ⟨by norm_num, le_rfl⟩ hα1
    refine hle.trans ?_
    have hlog10 : Real.log 10 < 2.3027 := by
      have hlog := congr_arg Real.log
        (show (10 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (10 : ℕ) * (125 / 128) by norm_num)
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by positivity)
      push_cast at hlog; linarith [Real.log_two_lt_d9]
    have hlog_inv100 : Real.log (1 / 100 : ℝ) = -2 * Real.log 10 := by
      rw [show (1 / 100 : ℝ) = ((10 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    have hlog99 : -(1 / 99 : ℝ) ≤ Real.log (1 - 1 / 100 : ℝ) := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - 1 / 100 by norm_num)]
    rw [hlog_inv100]; linarith
  have hxH : x ≤ binaryEntropy x / (2 * Real.log 2) := by
    rw [le_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two)), mul_comm]
    exact two_mul_log_two_mul_le_binaryEntropy hx0.le hx1
  have hneglog : -(x * Real.log x) ≤ binaryEntropy x :=
    neg_mul_log_le_binaryEntropy hx0.le (by linarith)
  have hH_nonneg : 0 ≤ binaryEntropy x := binaryEntropy_nonneg hx0.le (by linarith)
  have hc_le : α + (115 / 1000 : ℝ) / (2 * Real.log 2) ≤ 1 / 10 := by
    have hdiv : (115 / 1000 : ℝ) / (2 * Real.log 2) ≤ (115 / 1000 : ℝ) / (138 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.log_two_gt_d9])
    linarith
  have hterm1 : -(α * x * Real.log x) ≤ α * binaryEntropy x := by
    linarith [mul_le_mul_of_nonneg_left hneglog hα0]
  have hterm2 : x * (α - 2 * α * Real.log α - (1 - α) * Real.log (1 - α)) ≤
      ((115 / 1000 : ℝ) / (2 * Real.log 2)) * binaryEntropy x := calc
    _ ≤ x * (115 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hg_bound hx0.le
    _ ≤ (binaryEntropy x / (2 * Real.log 2)) * (115 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hxH (by norm_num)
    _ = ((115 / 1000 : ℝ) / (2 * Real.log 2)) * binaryEntropy x := by ring
  have hcomb : 2 * cutRateExponent x α + binaryEntropy x ≤
      (1 / 10 : ℝ) * binaryEntropy x := calc
    _ ≤ -(α * x * Real.log x) +
          x * (α - 2 * α * Real.log α - (1 - α) * Real.log (1 - α)) := by linarith
    _ ≤ α * binaryEntropy x + ((115 / 1000 : ℝ) / (2 * Real.log 2)) * binaryEntropy x :=
        add_le_add hterm1 hterm2
    _ = (α + (115 / 1000 : ℝ) / (2 * Real.log 2)) * binaryEntropy x := by ring
    _ ≤ (1 / 10 : ℝ) * binaryEntropy x := mul_le_mul_of_nonneg_right hc_le hH_nonneg
  linarith

/-- Uniform small-cut decay: for every subset $A \subseteq V$ with
$1 \le s = \mathrm{vol}_d(A) \le L / 2$ and even $L = \sum d(v)$,
$\Pr_d(e^{\mathrm{full}}_C(A, A^c) \le s / 100) \le \sqrt{2} \exp(-\frac{2}{5} L H(s / L))$. -/
theorem configProb_cutStubCount_le_eps_le {d : V → ℕ} {m : ℕ}
    (hd : degreeSequenceSum d = 2 * m) (A : Finset V)
    (hs1 : 1 ≤ stubVolume d A) (hs2 : 2 * stubVolume d A ≤ degreeSequenceSum d) :
    configProb d (fun C ↦ (cutStubCount C A : ℝ) ≤ conductanceEps * (stubVolume d A : ℝ)) ≤
      Real.sqrt 2 * Real.exp (-(2 / 5 : ℝ) * (degreeSequenceSum d : ℝ) *
        binaryEntropy ((stubVolume d A : ℝ) / (degreeSequenceSum d : ℝ))) := by
  let s : ℕ := stubVolume d A; let L : ℕ := degreeSequenceSum d
  have hm1 : 1 ≤ m := by omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  let x : ℝ := (s : ℝ) / (L : ℝ)
  have hx0 : 0 < x := div_pos hs_pos hL_pos
  have hx12 : x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL_pos two_pos]; exact_mod_cast (by omega : s * 2 ≤ 1 * L)
  have hH_nonneg : 0 ≤ binaryEntropy x := binaryEntropy_nonneg hx0.le (by linarith)
  by_cases hs100 : s < 100
  · have hle : configProb d
        (fun C ↦ (cutStubCount C A : ℝ) ≤ conductanceEps * (stubVolume d A : ℝ)) ≤
        configProb d (fun C ↦ cutStubCount C A = 0) := by
      refine configProb_mono fun C hC ↦ ?_
      rw [conductanceEps_def] at hC
      have hs_r : (stubVolume d A : ℝ) < 100 := Nat.cast_lt.mpr hs100
      have hc_lt : cutStubCount C A < 1 := by
        exact_mod_cast (show (cutStubCount C A : ℝ) < 1 by linarith)
      omega
    refine hle.trans ((configProb_cutStubCount_eq_zero_le hm1 hd A).trans ?_)
    gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · push Not at hs100
    have hsub : configProb d
        (fun C ↦ (cutStubCount C A : ℝ) ≤ conductanceEps * (stubVolume d A : ℝ)) ≤
        ∑ r ∈ Finset.range (s / 100 + 1), configProb d (fun C ↦ cutStubCount C A = r) := by
      rw [configProb_def]; simp_rw [configProb_def, div_eq_mul_inv, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      norm_cast
      refine (Finset.card_le_card (t := (Finset.range (s / 100 + 1)).biUnion fun r ↦
        Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = r)) ?_).trans
        Finset.card_biUnion_le
      intro C hC; rw [Finset.mem_biUnion]
      refine ⟨cutStubCount C A, Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ C, rfl⟩⟩
      have hC' := (Finset.mem_filter.mp hC).2; rw [conductanceEps_def] at hC'
      have hnat : 100 * cutStubCount C A ≤ s := by
        exact_mod_cast (show (100 : ℝ) * (cutStubCount C A : ℝ) ≤ (stubVolume d A : ℝ) by linarith)
      omega
    have hterm : ∀ r ∈ Finset.range (s / 100 + 1),
        configProb d (fun C ↦ cutStubCount C A = r) ≤
          3 * Real.sqrt s * Real.exp (-(9 / 20 : ℝ) * (L : ℝ) * binaryEntropy x) := fun r hr ↦ by
      have hr_le : r ≤ s / 100 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hα1 : (r : ℝ) / (s : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 100)]
        exact_mod_cast (by omega : r * 100 ≤ 1 * s)
      refine (configProb_cutStubCount_eq_le hd A hs1 hs2 (by omega)).trans ?_
      have hrate := cutRateExponent_le_neg_nine_twentieths_binaryEntropy hx0 hx12
        (by positivity) hα1
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hrate hL_pos.le
      change (L : ℝ) * cutRateExponent x ((r : ℝ) / (s : ℝ)) ≤
        -(9 / 20 : ℝ) * (L : ℝ) * binaryEntropy x
      linarith
    have hsum_le : ∑ r ∈ Finset.range (s / 100 + 1),
        configProb d (fun C ↦ cutStubCount C A = r) ≤
        ((s / 100 + 1 : ℕ) : ℝ) * (3 * Real.sqrt s *
          Real.exp (-(9 / 20 : ℝ) * (L : ℝ) * binaryEntropy x)) :=
      (Finset.sum_le_sum hterm).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hcnt : ((s / 100 + 1 : ℕ) : ℝ) ≤ (s : ℝ) / 50 := by
      linarith [show (50 : ℝ) * ((s / 100 + 1 : ℕ) : ℝ) ≤ (s : ℝ) by
        exact_mod_cast (show 50 * (s / 100 + 1) ≤ s by omega)]
    have hLH : (2 * Real.log 2) * (s : ℝ) ≤ (L : ℝ) * binaryEntropy x := by
      have hmul := mul_le_mul_of_nonneg_left
        (two_mul_log_two_mul_le_binaryEntropy hx0.le hx12) hL_pos.le
      have : (L : ℝ) * (2 * Real.log 2 * x) = (2 * Real.log 2) * (s : ℝ) := by
        dsimp only [x]; field_simp
      linarith
    have hsplit : Real.exp (-(9 / 20 : ℝ) * (L : ℝ) * binaryEntropy x) ≤
        Real.exp (-(Real.log 2 / 10) * (s : ℝ)) *
          Real.exp (-(2 / 5 : ℝ) * (L : ℝ) * binaryEntropy x) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    have hpref : (3 / 50 : ℝ) * (s : ℝ) * Real.sqrt s *
        Real.exp (-(Real.log 2 / 10) * (s : ℝ)) ≤ Real.sqrt 2 := by
      have hderiv : ∀ t ∈ Set.Ioi (100 : ℝ),
          HasDerivAt (fun u : ℝ ↦ u * Real.sqrt u * Real.exp (-(Real.log 2 / 10) * u))
            (Real.sqrt t * Real.exp (-(Real.log 2 / 10) * t) *
              (3 / 2 - (Real.log 2 / 10) * t)) t := fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 100) ht
        have hd_sq : HasDerivAt (fun u : ℝ ↦ u * Real.sqrt u) ((3 / 2 : ℝ) * Real.sqrt t) t := by
          refine ((hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht_pos.ne')).congr_deriv ?_
          have hsq2 : Real.sqrt t ^ 2 = t := by simpa [sq] using Real.mul_self_sqrt ht_pos.le
          have : Real.sqrt t ≠ 0 := by positivity
          change 1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t)) = (3 / 2 : ℝ) * Real.sqrt t
          field_simp; rw [hsq2]; ring
        have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(Real.log 2 / 10) * u))
            (Real.exp (-(Real.log 2 / 10) * t) * -(Real.log 2 / 10)) t :=
          ((hasDerivAt_id t).const_mul (-(Real.log 2 / 10))).exp.congr_deriv (by
            change Real.exp (-(Real.log 2 / 10) * t) * (-(Real.log 2 / 10) * 1) =
              Real.exp (-(Real.log 2 / 10) * t) * -(Real.log 2 / 10); ring)
        exact (hd_sq.mul hd_exp).congr_deriv (by ring)
      have hanti : AntitoneOn
          (fun t : ℝ ↦ t * Real.sqrt t * Real.exp (-(Real.log 2 / 10) * t)) (Set.Ici 100) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 100)
          ((continuousOn_id.mul Real.continuous_sqrt.continuousOn).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
        · intro t ht; rw [interior_Ici] at ht
          exact (hderiv t ht).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Ici] at ht; rw [(hderiv t ht).deriv]
          have ht' : (100 : ℝ) < t := ht
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [Real.log_two_gt_d9])
      have hle100 := hanti Set.self_mem_Ici (Nat.cast_le.mpr hs100) (Nat.cast_le.mpr hs100)
      have hval100 : (100 : ℝ) * Real.sqrt 100 * Real.exp (-(Real.log 2 / 10) * 100) =
          1000 / 1024 := by
        rw [show Real.sqrt 100 = 10 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
          show -(Real.log 2 / 10) * 100 = -((10 : ℕ) * Real.log 2) by push_cast; ring,
          Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]
        norm_num
      have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have hmul : (3 / 50 : ℝ) *
          ((s : ℝ) * Real.sqrt s * Real.exp (-(Real.log 2 / 10) * (s : ℝ))) ≤
          (3 / 50 : ℝ) * (1000 / 1024) := by
        rw [← hval100]; exact mul_le_mul_of_nonneg_left hle100 (by norm_num)
      linarith
    refine hsub.trans (hsum_le.trans ?_)
    change ((s / 100 + 1 : ℕ) : ℝ) *
        (3 * Real.sqrt s * Real.exp (-(9 / 20 : ℝ) * (L : ℝ) * binaryEntropy x)) ≤
      Real.sqrt 2 * Real.exp (-(2 / 5 : ℝ) * (L : ℝ) * binaryEntropy x)
    calc ((s / 100 + 1 : ℕ) : ℝ) * (3 * Real.sqrt s *
            Real.exp (-(9 / 20 : ℝ) * (L : ℝ) * binaryEntropy x))
        ≤ ((s : ℝ) / 50) * (3 * Real.sqrt s *
            (Real.exp (-(Real.log 2 / 10) * (s : ℝ)) *
              Real.exp (-(2 / 5 : ℝ) * (L : ℝ) * binaryEntropy x))) := by gcongr
      _ = ((3 / 50 : ℝ) * (s : ℝ) * Real.sqrt s * Real.exp (-(Real.log 2 / 10) * (s : ℝ))) *
            Real.exp (-(2 / 5 : ℝ) * (L : ℝ) * binaryEntropy x) := by ring
      _ ≤ Real.sqrt 2 * Real.exp (-(2 / 5 : ℝ) * (L : ℝ) * binaryEntropy x) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)

end ExactCutCounting

end ProbabilityTheory.ConfigurationModel
