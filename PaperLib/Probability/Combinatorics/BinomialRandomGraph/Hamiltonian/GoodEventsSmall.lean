module

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian.BlockMarginals
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Small-Set and Low-Degree Good-Event Tail Bounds in `G(n, p)`

Foundational module in `PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian`
establishing generalized small-scale structural tail bounds on `G(V, p₁)` near the logarithmic
connectivity threshold under standard Lean axioms: minimum degree `≥ 2`, separation of vertices
of degree `≤ d`, and sparsity of small vertex sets `1 ≤ #X ≤ A * √(log n)` and their external
neighborhoods.

## Main definitions

* `smallSetPairEdgeSet`: unordered pairs of distinct vertices inside `X ∪ N`.
* `smallSetBadEvent`: dense small-set non-expander bad event of surplus `m` on a pair `(X, N)`.

## Main results

* `binomialRandom_real_minDegree_lt_two_le`: upper bound on
  `(G(V, p₁)).real {G | ∃ v, (G.neighborSet v).ncard < 2}`.
* `binomialRandom_real_close_lowDegree_le`: upper bound on the probability of two vertices of
  degree `≤ d` at graph distance `≤ 2`.
* `smallSet_dense_of_not_expander`: deterministic deduction of
  `smallSetBadEvent m X (G.externalNeighborFinset X)` from a high-degree vertex in a small
  non-expander `X`.
* `binomialRandom_real_smallSet_nonExpander_le`: upper bound on the union of
  `smallSetBadEvent m X N` for `1 ≤ #X ≤ A * √(log n)`.

## References

* L. Pósa, *Hamiltonian circuits in random graphs*, Discrete Math. **14** (1976), 359–364,
  `doi:10.1016/0012-365x(76)90068-6`.
* J. Komlós and E. Szemerédi, *Limit distribution for the existence of hamiltonian cycles in a
  random graph*, Discrete Math. **43** (1983), 55–63, `doi:10.1016/0012-365x(83)90021-3`.
* B. Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press, 2001,
  `doi:10.1017/cbo9780511814068`.
* S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, John Wiley & Sons, 2000,
  `doi:10.1002/9781118032718`.
* A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781316339831`.
* Guorui Ma, Zhifei Yan, *Sharp threshold for Hamilton cycles in randomly perturbed sparse
  graphs*, arXiv:2605.29553 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph
open SimpleGraph.PosaThresholdDetail
open scoped ENNReal Finset ProbabilityTheory

namespace PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian

/-- Unordered pairs of distinct vertices inside `X ∪ N`. -/
@[expose] def smallSetPairEdgeSet {V : Type*} [DecidableEq V] (X N : Finset V) :
    Set (Sym2 V) :=
  {e : Sym2 V | ∃ a ∈ X ∪ N, ∃ b ∈ X ∪ N, a ≠ b ∧ e = s(a, b)}

/-- Dense small-set non-expander bad event of surplus `m` on `(X, N)`: at least `#N + m` edges
lie inside `X ∪ N`, while no edges cross between `X` and `(X ∪ N)ᶜ`. -/
@[expose] def smallSetBadEvent {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (X N : Finset V) : Set (SimpleGraph V) :=
  {G : SimpleGraph V |
    #N + m ≤ (G.edgeSet ∩ smallSetPairEdgeSet X N).ncard ∧
      ∀ a ∈ X, ∀ b ∈ Finset.univ \ (X ∪ N), ¬ G.Adj a b}

private lemma card_pos_of_one_le_log {n : ℕ} (hL1 : 1 ≤ Real.log (n : ℝ)) :
    (0 : ℝ) < (n : ℝ) := by
  have hL0 : 0 < Real.log (n : ℝ) := by linarith
  by_contra! h
  have hle0 : n ≤ 0 := by exact_mod_cast h
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle0
  simp [hn0] at hL0

private lemma binomial_real_Iic_le (n m d r : ℕ) (c_hi : ℝ) (p₁ : unitInterval)
    (hmn : m ≤ n) (hnm : n - r ≤ m) (hp_half : (p₁ : ℝ) ≤ 1 / 2)
    (hp_hi : (n : ℝ) * (p₁ : ℝ) ≤ c_hi * Real.log (n : ℝ))
    (hp_lo : Real.log (n : ℝ) ≤ (n : ℝ) * (p₁ : ℝ))
    (hL1 : 1 ≤ Real.log (n : ℝ)) :
    Bin(m, p₁).real (Set.Iic d) ≤
      (((d + 1 : ℕ) : ℝ) * c_hi ^ d * (2 : ℝ) ^ (d + r)) *
        (Real.log (n : ℝ)) ^ d * (n : ℝ)⁻¹ := by
  set L : ℝ := Real.log (n : ℝ)
  have hp0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have h1p0 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.property.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := card_pos_of_one_le_log hL1
  have hcL1 : 1 ≤ c_hi * L := by linarith
  have hc_nn : 0 ≤ c_hi := nonneg_of_mul_nonneg_left (by linarith) (by linarith)
  rw [binomial_real_Iic_eq_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (m.choose k : ℝ) * (p₁ : ℝ) ^ k * (1 - (p₁ : ℝ)) ^ (m - k) ≤
        c_hi ^ d * (2 : ℝ) ^ (d + r) * L ^ d * (n : ℝ)⁻¹ := by
    intro k hk
    by_cases hkm : k ≤ m
    · have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : (m.choose k : ℝ) ≤ (n : ℝ) ^ k := by
        have h1 : m.choose k ≤ m ^ k := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow m k)
        have h2 : (m : ℝ) ^ k ≤ (n : ℝ) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmn) k
        exact (by exact_mod_cast h1 : (m.choose k : ℝ) ≤ (m : ℝ) ^ k).trans h2
      have hkp : (m.choose k : ℝ) * (p₁ : ℝ) ^ k ≤ c_hi ^ d * L ^ d := by
        calc (m.choose k : ℝ) * (p₁ : ℝ) ^ k
          _ ≤ (n : ℝ) ^ k * (p₁ : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 k)
          _ = ((n : ℝ) * (p₁ : ℝ)) ^ k := (mul_pow _ _ k).symm
          _ ≤ (c_hi * L) ^ k := pow_le_pow_left₀ (mul_nonneg hn_pos.le hp0) hp_hi k
          _ ≤ (c_hi * L) ^ d := pow_le_pow_right₀ hcL1 hk_le
          _ = c_hi ^ d * L ^ d := mul_pow c_hi L d
      have hmk_le : m - k ≤ n := Nat.le_trans (Nat.sub_le m k) hmn
      have hnmk_le : n - (m - k) ≤ d + r := by omega
      have hpow : (1 - (p₁ : ℝ)) ^ (m - k) ≤ (2 : ℝ) ^ (d + r) * (n : ℝ)⁻¹ := by
        have h1 := one_sub_inv_pow_le_of_le_half hp_half hmk_le
        have h2 : (2 : ℝ) ^ (n - (m - k)) ≤ (2 : ℝ) ^ (d + r) :=
          pow_le_pow_right₀ (by norm_num) hnmk_le
        have hexp : Real.exp (-(p₁ : ℝ) * (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
          calc Real.exp (-(p₁ : ℝ) * (n : ℝ))
            _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
            _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos]
        calc (1 - (p₁ : ℝ)) ^ (m - k)
          _ ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (n - (m - k)) := h1
          _ ≤ (n : ℝ)⁻¹ * (2 : ℝ) ^ (d + r) :=
              mul_le_mul hexp h2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (d + r) * (n : ℝ)⁻¹ := by ring
      calc (m.choose k : ℝ) * (p₁ : ℝ) ^ k * (1 - (p₁ : ℝ)) ^ (m - k)
        _ ≤ (c_hi ^ d * L ^ d) * ((2 : ℝ) ^ (d + r) * (n : ℝ)⁻¹) :=
            mul_le_mul hkp hpow (pow_nonneg h1p0 _) (by positivity)
        _ = c_hi ^ d * (2 : ℝ) ^ (d + r) * L ^ d * (n : ℝ)⁻¹ := by ring
    · have hch0 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)
      rw [hch0, Nat.cast_zero, zero_mul, zero_mul]
      positivity
  calc ∑ k ∈ Finset.range (d + 1), (m.choose k : ℝ) * (p₁ : ℝ) ^ k * (1 - (p₁ : ℝ)) ^ (m - k)
    _ ≤ ∑ _k ∈ Finset.range (d + 1), (c_hi ^ d * (2 : ℝ) ^ (d + r) * L ^ d * (n : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = (((d + 1 : ℕ) : ℝ) * c_hi ^ d * (2 : ℝ) ^ (d + r)) * L ^ d * (n : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Upper bound on `(G(V, p₁)).real {G | ∃ v, (G.neighborSet v).ncard < 2}` near
`log n / n`. -/
lemma binomialRandom_real_minDegree_lt_two_le {V : Type*} [Fintype V]
    (p₁ : unitInterval) (α c_hi : ℝ) (hn2 : 2 ≤ Fintype.card V)
    (hp_half : (p₁ : ℝ) ≤ 1 / 2)
    (hp_hi : (Fintype.card V : ℝ) * (p₁ : ℝ) ≤ c_hi * Real.log (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) +
        α * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      (Fintype.card V : ℝ) * (p₁ : ℝ))
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ)) :
    (G(V, p₁)).real {G : SimpleGraph V | ∃ v : V, (G.neighborSet v).ncard < 2} ≤
      (2 + 4 * c_hi) * (Real.log (Fintype.card V : ℝ)) ^ (1 - α) := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hp0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := by linarith
  have hc_nn : 0 ≤ c_hi :=
    nonneg_of_mul_nonneg_left ((mul_nonneg hn_pos.le hp0).trans hp_hi) hL_pos
  have hsub_union : {G : SimpleGraph V | ∃ v : V, (G.neighborSet v).ncard < 2} =
      ⋃ v ∈ (Finset.univ : Finset V), {G : SimpleGraph V | G.degree v ≤ 1} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      SimpleGraph.ncard_neighborSet]
    exact exists_congr fun v ↦ Nat.lt_succ_iff
  have hv_bound : ∀ v : V,
      (G(V, p₁)).real {G : SimpleGraph V | G.degree v ≤ 1} ≤
        (2 + 4 * c_hi) * L * (n : ℝ)⁻¹ * L ^ (-α) := by
    intro v
    have hlaw := hasLaw_card_neighborFinset_sdiff_binomialRandom p₁ (Finset.mem_singleton_self v)
    simp only [Finset.card_singleton] at hlaw
    have hdeg_eq : (fun G : SimpleGraph V ↦ G.degree v) =
        fun G : SimpleGraph V ↦ #(G.neighborFinset v \ {v}) := by
      funext G
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset]
      exact ⟨fun h ↦ ⟨h, (G.ne_of_adj h).symm⟩, fun h ↦ h.1⟩
    rw [← hdeg_eq] at hlaw
    rw [measureReal_le_eq_sum_of_hasLaw_binomial hlaw 1, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
      Nat.choose_one_right, pow_one, one_mul]
    have hpow1 : (1 - (p₁ : ℝ)) ^ (n - 1) ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) * 2 := by
      simpa [show n - (n - 1) = 1 by omega] using
        one_sub_inv_pow_le_of_le_half hp_half (show n - 1 ≤ n by omega)
    have hpow2 : (1 - (p₁ : ℝ)) ^ (n - 1 - 1) ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) * 4 := by
      have h := one_sub_inv_pow_le_of_le_half hp_half (show n - 1 - 1 ≤ n by omega)
      have hexp2 : n - (n - 1 - 1) = 2 := by omega
      rw [hexp2] at h
      norm_num at h
      rw [← neg_mul] at h
      exact h
    have hnp_le : ((n - 1 : ℕ) : ℝ) * (p₁ : ℝ) ≤ c_hi * L := by
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
      exact (mul_le_mul_of_nonneg_right hle hp0).trans hp_hi
    have hexp_le : Real.exp (-(p₁ : ℝ) * (n : ℝ)) ≤ (n : ℝ)⁻¹ * L ^ (-α) := by
      have harg : -(p₁ : ℝ) * (n : ℝ) ≤ -L + (-α) * LL := by linarith
      calc Real.exp (-(p₁ : ℝ) * (n : ℝ))
        _ ≤ Real.exp (-L + (-α) * LL) := Real.exp_le_exp.mpr harg
        _ = Real.exp (-L) * Real.exp (LL * (-α)) := by
            rw [Real.exp_add]
            ring_nf
        _ = (n : ℝ)⁻¹ * L ^ (-α) := by
            rw [Real.exp_neg, Real.exp_log hn_pos, ← Real.rpow_def_of_pos hL_pos]
    have hexp_nn : 0 ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) := (Real.exp_pos _).le
    have hnp_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * (p₁ : ℝ) := mul_nonneg (Nat.cast_nonneg _) hp0
    have hcomb : (1 - (p₁ : ℝ)) ^ (n - 1) +
        ((n - 1 : ℕ) : ℝ) * (p₁ : ℝ) * (1 - (p₁ : ℝ)) ^ (n - 1 - 1) ≤
        (2 + 4 * (c_hi * L)) * Real.exp (-(p₁ : ℝ) * (n : ℝ)) := by
      calc (1 - (p₁ : ℝ)) ^ (n - 1) +
          ((n - 1 : ℕ) : ℝ) * (p₁ : ℝ) * (1 - (p₁ : ℝ)) ^ (n - 1 - 1)
        _ ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) * 2 +
              ((n - 1 : ℕ) : ℝ) * (p₁ : ℝ) * (Real.exp (-(p₁ : ℝ) * (n : ℝ)) * 4) := by
            gcongr
        _ ≤ Real.exp (-(p₁ : ℝ) * (n : ℝ)) * 2 +
              (c_hi * L) * (Real.exp (-(p₁ : ℝ) * (n : ℝ)) * 4) := by
            gcongr
        _ = (2 + 4 * (c_hi * L)) * Real.exp (-(p₁ : ℝ) * (n : ℝ)) := by ring
    have hcoeff : 2 + 4 * (c_hi * L) ≤ (2 + 4 * c_hi) * L := by
      calc 2 + 4 * (c_hi * L)
        _ ≤ 2 * L + 4 * (c_hi * L) := by linarith
        _ = (2 + 4 * c_hi) * L := by ring
    calc (1 - (p₁ : ℝ)) ^ (n - 1) +
        ((n - 1 : ℕ) : ℝ) * (p₁ : ℝ) * (1 - (p₁ : ℝ)) ^ (n - 1 - 1)
      _ ≤ (2 + 4 * (c_hi * L)) * Real.exp (-(p₁ : ℝ) * (n : ℝ)) := hcomb
      _ ≤ ((2 + 4 * c_hi) * L) * ((n : ℝ)⁻¹ * L ^ (-α)) :=
          mul_le_mul hcoeff hexp_le hexp_nn (by positivity)
      _ = (2 + 4 * c_hi) * L * (n : ℝ)⁻¹ * L ^ (-α) := by ring
  let S_bad : Set (SimpleGraph V) :=
    ⋃ v ∈ (Finset.univ : Finset V), {G : SimpleGraph V | G.degree v ≤ 1}
  calc (G(V, p₁)).real {G : SimpleGraph V | ∃ v : V, (G.neighborSet v).ncard < 2}
    _ = (G(V, p₁)).real S_bad := by rw [hsub_union]
    _ ≤ ∑ v ∈ (Finset.univ : Finset V),
          (G(V, p₁)).real {G : SimpleGraph V | G.degree v ≤ 1} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _v : V, ((2 + 4 * c_hi) * L * (n : ℝ)⁻¹ * L ^ (-α)) :=
        Finset.sum_le_sum fun v _ ↦ hv_bound v
    _ = (n : ℝ) * ((2 + 4 * c_hi) * L * (n : ℝ)⁻¹ * L ^ (-α)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 + 4 * c_hi) * (L ^ (1 : ℝ) * L ^ (-α)) := by
        rw [Real.rpow_one]
        field_simp [hn_pos.ne']
    _ = (2 + 4 * c_hi) * L ^ (1 - α) := by
        rw [← Real.rpow_add hL_pos, sub_eq_add_neg]

/-- Upper bound on the probability of two vertices of degree `≤ d` at graph distance `≤ 2`. -/
lemma binomialRandom_real_close_lowDegree_le {V : Type*} [Fintype V]
    (p₁ : unitInterval) (d : ℕ) (c_hi : ℝ) (hn3 : 3 ≤ Fintype.card V)
    (hp_half : (p₁ : ℝ) ≤ 1 / 2)
    (hp_hi : (Fintype.card V : ℝ) * (p₁ : ℝ) ≤ c_hi * Real.log (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p₁ : ℝ))
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ)) :
    (G(V, p₁)).real {G : SimpleGraph V |
        ∃ u v : V, u ≠ v ∧ ((G.neighborSet u).ncard ≤ d ∧ (G.neighborSet v).ncard ≤ d) ∧
          (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj v w)} ≤
      (c_hi * (((d + 1 : ℕ) : ℝ) * c_hi ^ d * (2 : ℝ) ^ (d + 3)) ^ 2 *
          (Real.log (Fintype.card V : ℝ)) ^ (2 * d + 1) +
        c_hi ^ 2 * (((d + 1 : ℕ) : ℝ) * c_hi ^ d * (2 : ℝ) ^ (d + 3)) ^ 2 *
          (Real.log (Fintype.card V : ℝ)) ^ (2 * d + 2)) *
        (Fintype.card V : ℝ)⁻¹ := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  have hp0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := by linarith
  have hc_nn : 0 ≤ c_hi :=
    nonneg_of_mul_nonneg_left ((mul_nonneg hn_pos.le hp0).trans hp_hi) hL_pos
  have hp_le : (p₁ : ℝ) ≤ c_hi * L * (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hn_pos]
    linarith
  let C_bin : ℝ := ((d + 1 : ℕ) : ℝ) * c_hi ^ d * (2 : ℝ) ^ (d + 3)
  have hC_bin_nn : 0 ≤ C_bin := by positivity
  have hbin2 : Bin(n - 2, p₁).real (Set.Iic d) ≤ C_bin * L ^ d * (n : ℝ)⁻¹ :=
    binomial_real_Iic_le n (n - 2) d 3 c_hi p₁ (by omega) (by omega) hp_half hp_hi hp_lo hL1
  have hbin3 : Bin(n - 3, p₁).real (Set.Iic d) ≤ C_bin * L ^ d * (n : ℝ)⁻¹ :=
    binomial_real_Iic_le n (n - 3) d 3 c_hi p₁ (by omega) (by omega) hp_half hp_hi hp_lo hL1
  let P₂ : Finset (V × V) := Finset.univ.filter fun x : V × V ↦ x.1 ≠ x.2
  let P₃ : Finset (V × V × V) :=
    Finset.univ.filter fun x : V × V × V ↦ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2
  let BadPair : Set (SimpleGraph V) :=
    ⋃ x ∈ P₂, {G : SimpleGraph V | G.Adj x.1 x.2 ∧ G.degree x.1 ≤ d ∧ G.degree x.2 ≤ d}
  let BadTriple : Set (SimpleGraph V) :=
    ⋃ x ∈ P₃, {G : SimpleGraph V |
      G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2 ∧ G.degree x.1 ≤ d ∧ G.degree x.2.1 ≤ d}
  have hsub : {G : SimpleGraph V |
      ∃ u v : V, u ≠ v ∧ ((G.neighborSet u).ncard ≤ d ∧ (G.neighborSet v).ncard ≤ d) ∧
        (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj v w)} ⊆ BadPair ∪ BadTriple := by
    intro G hG
    simp only [Set.mem_ofPred_eq, SimpleGraph.ncard_neighborSet] at hG
    obtain ⟨u, v, huv, ⟨hdu, hdv⟩, hadj | ⟨w, huw, hvw⟩⟩ := hG
    · refine Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) ?_)
      exact ⟨hadj, hdu, hdv⟩
    · have huw_ne : u ≠ w := G.ne_of_adj huw
      have hvw_ne : v ≠ w := G.ne_of_adj hvw
      refine Or.inr (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v, w), huv, huw_ne, hvw_ne⟩) ?_)
      exact ⟨huw, hvw, hdu, hdv⟩
  have hpair_term : ∀ x ∈ P₂,
      (G(V, p₁)).real
          {G : SimpleGraph V | G.Adj x.1 x.2 ∧ G.degree x.1 ≤ d ∧ G.degree x.2 ≤ d} ≤
        (c_hi * L * (n : ℝ)⁻¹) * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2 := by
    rintro ⟨u, v⟩ hx
    have huv : u ≠ v := (Finset.mem_filter.mp hx).2
    let S : Finset V := {u, v}
    have hScard : #S = 2 := Finset.card_pair huv
    let E : Fin 3 → Set (Sym2 V) :=
      ![{s(u, v)},
        {e : Sym2 V | ∃ z : V, z ≠ u ∧ z ≠ v ∧ e = s(u, z)},
        {e : Sym2 V | ∃ z : V, z ≠ u ∧ z ≠ v ∧ e = s(v, z)}]
    have hE_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (E i) (E j) := by
      have h01 : Disjoint (E 0) (E 1) := by
        rw [Set.disjoint_left]
        rintro _ rfl ⟨z, hzu, hzv, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzv h2.symm
        · exact hzu h1.symm
      have h02 : Disjoint (E 0) (E 2) := by
        rw [Set.disjoint_left]
        rintro _ rfl ⟨z, hzu, hzv, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact hzu h1.symm
      have h12 : Disjoint (E 1) (E 2) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, h1u, h1v, rfl⟩ ⟨z₂, h2u, h2v, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact h2u h1.symm
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact h01 | exact h02 | exact h12 |
          exact h01.symm | exact h02.symm | exact h12.symm
    let A : Fin 3 → Set (SimpleGraph V) :=
      ![{G : SimpleGraph V | G.Adj u v},
        {G : SimpleGraph V | #(G.neighborFinset u \ S) ≤ d},
        {G : SimpleGraph V | #(G.neighborFinset v \ S) ≤ d}]
    have hA_dep : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ G₁ G₂ : SimpleGraph V,
        (∀ e ∈ E i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A i ↔ G₂ ∈ A i) := by
      intro i _ G₁ G₂ hG
      fin_cases i
      · exact hG s(u, v) rfl
      · have hset : G₁.neighborFinset u \ S = G₂.neighborFinset u \ S := by
          ext z
          simp only [Finset.mem_sdiff, G₁.mem_neighborFinset, G₂.mem_neighborFinset,
            Finset.mem_insert, Finset.mem_singleton, not_or, S]
          exact and_congr_left fun ⟨hzu, hzv⟩ ↦ hG s(u, z) ⟨z, hzu, hzv, rfl⟩
        simp [A, hset]
      · have hset : G₁.neighborFinset v \ S = G₂.neighborFinset v \ S := by
          ext z
          simp only [Finset.mem_sdiff, G₁.mem_neighborFinset, G₂.mem_neighborFinset,
            Finset.mem_insert, Finset.mem_singleton, not_or, S]
          exact and_congr_left fun ⟨hzu, hzv⟩ ↦ hG s(v, z) ⟨z, hzu, hzv, rfl⟩
        simp [A, hset]
    have hsubA : {G : SimpleGraph V | G.Adj u v ∧ G.degree u ≤ d ∧ G.degree v ≤ d} ⊆
        ⋂ i ∈ (Finset.univ : Finset (Fin 3)), A i := by
      intro G ⟨hadj, hdu, hdv⟩
      rw [Set.mem_iInter₂]
      intro i _
      fin_cases i
      · exact hadj
      · exact (Finset.card_le_card Finset.sdiff_subset).trans hdu
      · exact (Finset.card_le_card Finset.sdiff_subset).trans hdv
    have hind := measureReal_biInter_of_dependsOn p₁ Finset.univ E hE_disj A hA_dep
    rw [Fin.prod_univ_three] at hind
    have hA0 : (G(V, p₁)).real (A 0) = (p₁ : ℝ) := binomialRandom_real_adj_eq p₁ huv
    have hA1 : (G(V, p₁)).real (A 1) = Bin(n - 2, p₁).real (Set.Iic d) := by
      have hlaw := hasLaw_card_neighborFinset_sdiff_binomialRandom p₁ (S := S)
        (Finset.mem_insert_self u {v})
      rw [hScard] at hlaw
      simpa [A, Set.Iic_def] using (measureReal_le_eq_sum_of_hasLaw_binomial hlaw d).trans
        (binomial_real_Iic_eq_sum (n - 2) d p₁).symm
    have hA2 : (G(V, p₁)).real (A 2) = Bin(n - 2, p₁).real (Set.Iic d) := by
      have hlaw := hasLaw_card_neighborFinset_sdiff_binomialRandom p₁ (S := S)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rw [hScard] at hlaw
      simpa [A, Set.Iic_def] using (measureReal_le_eq_sum_of_hasLaw_binomial hlaw d).trans
        (binomial_real_Iic_eq_sum (n - 2) d p₁).symm
    calc (G(V, p₁)).real {G : SimpleGraph V | G.Adj u v ∧ G.degree u ≤ d ∧ G.degree v ≤ d}
      _ ≤ (G(V, p₁)).real (⋂ i ∈ (Finset.univ : Finset (Fin 3)), A i) :=
          measureReal_mono hsubA (measure_ne_top _ _)
      _ = (p₁ : ℝ) * Bin(n - 2, p₁).real (Set.Iic d) *
            Bin(n - 2, p₁).real (Set.Iic d) := by
          rw [hind, hA0, hA1, hA2]
      _ ≤ (c_hi * L * (n : ℝ)⁻¹) * (C_bin * L ^ d * (n : ℝ)⁻¹) *
            (C_bin * L ^ d * (n : ℝ)⁻¹) := by
          gcongr
      _ = (c_hi * L * (n : ℝ)⁻¹) * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2 := by ring
  have htriple_term : ∀ x ∈ P₃,
      (G(V, p₁)).real {G : SimpleGraph V |
          G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2 ∧ G.degree x.1 ≤ d ∧ G.degree x.2.1 ≤ d} ≤
        (c_hi * L * (n : ℝ)⁻¹) ^ 2 * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2 := by
    rintro ⟨u, v, w⟩ hx
    obtain ⟨huv, huw, hvw⟩ := (Finset.mem_filter.mp hx).2
    let S : Finset V := {u, v, w}
    have hScard : #S = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
    let E : Fin 3 → Set (Sym2 V) :=
      ![{s(u, w), s(v, w)},
        {e : Sym2 V | ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ e = s(u, z)},
        {e : Sym2 V | ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ e = s(v, z)}]
    have hE_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (E i) (E j) := by
      have h01 : Disjoint (E 0) (E 1) := by
        rw [Set.disjoint_left]
        rintro _ (rfl | rfl) ⟨z, hzu, hzv, hzw, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzw h2.symm
          · exact hzu h1.symm
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv h1.symm
          · exact huw h2.symm
      have h02 : Disjoint (E 0) (E 2) := by
        rw [Set.disjoint_left]
        rintro _ (rfl | rfl) ⟨z, hzu, hzv, hzw, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv h1
          · exact hvw h2.symm
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzw h2.symm
          · exact hzv h1.symm
      have h12 : Disjoint (E 1) (E 2) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, h1u, h1v, h1w, rfl⟩ ⟨z₂, h2u, h2v, h2w, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact h2u h1.symm
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact h01 | exact h02 | exact h12 |
          exact h01.symm | exact h02.symm | exact h12.symm
    let A : Fin 3 → Set (SimpleGraph V) :=
      ![{G : SimpleGraph V | G.Adj u w ∧ G.Adj v w},
        {G : SimpleGraph V | #(G.neighborFinset u \ S) ≤ d},
        {G : SimpleGraph V | #(G.neighborFinset v \ S) ≤ d}]
    have hA_dep : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ G₁ G₂ : SimpleGraph V,
        (∀ e ∈ E i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) → (G₁ ∈ A i ↔ G₂ ∈ A i) := by
      intro i _ G₁ G₂ hG
      fin_cases i
      · exact and_congr (hG s(u, w) (Or.inl rfl)) (hG s(v, w) (Or.inr rfl))
      · have hset : G₁.neighborFinset u \ S = G₂.neighborFinset u \ S := by
          ext z
          simp only [Finset.mem_sdiff, G₁.mem_neighborFinset, G₂.mem_neighborFinset,
            Finset.mem_insert, Finset.mem_singleton, not_or, S]
          exact and_congr_left fun ⟨hzu, hzv, hzw⟩ ↦ hG s(u, z) ⟨z, hzu, hzv, hzw, rfl⟩
        simp [A, hset]
      · have hset : G₁.neighborFinset v \ S = G₂.neighborFinset v \ S := by
          ext z
          simp only [Finset.mem_sdiff, G₁.mem_neighborFinset, G₂.mem_neighborFinset,
            Finset.mem_insert, Finset.mem_singleton, not_or, S]
          exact and_congr_left fun ⟨hzu, hzv, hzw⟩ ↦ hG s(v, z) ⟨z, hzu, hzv, hzw, rfl⟩
        simp [A, hset]
    have hsubA : {G : SimpleGraph V |
        G.Adj u w ∧ G.Adj v w ∧ G.degree u ≤ d ∧ G.degree v ≤ d} ⊆
        ⋂ i ∈ (Finset.univ : Finset (Fin 3)), A i := by
      intro G ⟨huw_adj, hvw_adj, hdu, hdv⟩
      rw [Set.mem_iInter₂]
      intro i _
      fin_cases i
      · exact ⟨huw_adj, hvw_adj⟩
      · exact (Finset.card_le_card Finset.sdiff_subset).trans hdu
      · exact (Finset.card_le_card Finset.sdiff_subset).trans hdv
    have hind := measureReal_biInter_of_dependsOn p₁ Finset.univ E hE_disj A hA_dep
    rw [Fin.prod_univ_three] at hind
    have hA0 : (G(V, p₁)).real (A 0) = (p₁ : ℝ) ^ 2 := by
      have hdisj : ({s(u, w), s(v, w)} : Set (Sym2 V)) \ Sym2.diagSet =
          {s(u, w), s(v, w)} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet,
          and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · exact huw
        · exact hvw
      have hle : A 0 = {G : SimpleGraph V | fromEdgeSet {s(u, w), s(v, w)} ≤ G} := by
        ext G
        simp [A, fromEdgeSet_le, hdisj, Set.insert_subset_iff]
      have hfin : (fromEdgeSet ({s(u, w), s(v, w)} : Set (Sym2 V))).edgeSet.Finite := by
        rw [edgeSet_fromEdgeSet]
        exact Set.toFinite _
      have hne_edge : s(u, w) ≠ s(v, w) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact huw h1
      rw [hle, binomialRandom_real_le p₁ hfin, edgeSet_fromEdgeSet, hdisj, Set.ncard_pair hne_edge]
    have hA1 : (G(V, p₁)).real (A 1) = Bin(n - 3, p₁).real (Set.Iic d) := by
      have hlaw := hasLaw_card_neighborFinset_sdiff_binomialRandom p₁ (S := S)
        (Finset.mem_insert_self u {v, w})
      rw [hScard] at hlaw
      simpa [A, Set.Iic_def] using (measureReal_le_eq_sum_of_hasLaw_binomial hlaw d).trans
        (binomial_real_Iic_eq_sum (n - 3) d p₁).symm
    have hA2 : (G(V, p₁)).real (A 2) = Bin(n - 3, p₁).real (Set.Iic d) := by
      have hlaw := hasLaw_card_neighborFinset_sdiff_binomialRandom p₁ (S := S)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v {w}))
      rw [hScard] at hlaw
      simpa [A, Set.Iic_def] using (measureReal_le_eq_sum_of_hasLaw_binomial hlaw d).trans
        (binomial_real_Iic_eq_sum (n - 3) d p₁).symm
    calc (G(V, p₁)).real {G : SimpleGraph V |
        G.Adj u w ∧ G.Adj v w ∧ G.degree u ≤ d ∧ G.degree v ≤ d}
      _ ≤ (G(V, p₁)).real (⋂ i ∈ (Finset.univ : Finset (Fin 3)), A i) :=
          measureReal_mono hsubA (measure_ne_top _ _)
      _ = (p₁ : ℝ) ^ 2 * Bin(n - 3, p₁).real (Set.Iic d) *
            Bin(n - 3, p₁).real (Set.Iic d) := by
          rw [hind, hA0, hA1, hA2]
      _ ≤ (c_hi * L * (n : ℝ)⁻¹) ^ 2 * (C_bin * L ^ d * (n : ℝ)⁻¹) *
            (C_bin * L ^ d * (n : ℝ)⁻¹) := by
          gcongr
      _ = (c_hi * L * (n : ℝ)⁻¹) ^ 2 * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2 := by ring
  have hL_pow1 : L * (L ^ d) ^ 2 = L ^ (2 * d + 1) := by
    rw [← pow_mul, mul_comm d 2, mul_comm L (L ^ (2 * d)), ← pow_succ]
  have hL_pow2 : L ^ 2 * (L ^ d) ^ 2 = L ^ (2 * d + 2) := by
    rw [← pow_mul, mul_comm d 2, mul_comm (L ^ 2) (L ^ (2 * d)), ← pow_add]
  have hBadPair : (G(V, p₁)).real BadPair ≤ c_hi * C_bin ^ 2 * L ^ (2 * d + 1) * (n : ℝ)⁻¹ := by
    have hcardP2 : (#P₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : #P₂ ≤ #(Finset.univ : Finset (V × V)) := Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_prod] at h1
      exact_mod_cast (by simpa [sq] using h1 : #P₂ ≤ n ^ 2)
    calc (G(V, p₁)).real BadPair
      _ ≤ ∑ x ∈ P₂, (G(V, p₁)).real
            {G : SimpleGraph V | G.Adj x.1 x.2 ∧ G.degree x.1 ≤ d ∧ G.degree x.2 ≤ d} :=
          measureReal_biUnion_finset_le P₂ _
      _ ≤ ∑ _x ∈ P₂, (c_hi * L * (n : ℝ)⁻¹) * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum hpair_term
      _ = (#P₂ : ℝ) * ((c_hi * L * (n : ℝ)⁻¹) * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((c_hi * L * (n : ℝ)⁻¹) * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2) := by
          gcongr
      _ = c_hi * C_bin ^ 2 * (L * (L ^ d) ^ 2) * (n : ℝ)⁻¹ := by
          field_simp [hn_pos.ne']
      _ = c_hi * C_bin ^ 2 * L ^ (2 * d + 1) * (n : ℝ)⁻¹ := by rw [hL_pow1]
  have hBadTriple :
      (G(V, p₁)).real BadTriple ≤ c_hi ^ 2 * C_bin ^ 2 * L ^ (2 * d + 2) * (n : ℝ)⁻¹ := by
    have hcardP3 : (#P₃ : ℝ) ≤ (n : ℝ) ^ 3 := by
      have h1 : #P₃ ≤ #(Finset.univ : Finset (V × V × V)) := Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_prod] at h1
      exact_mod_cast (by
        calc #P₃ ≤ n * (n * n) := h1
          _ = n ^ 3 := by ring : #P₃ ≤ n ^ 3)
    calc (G(V, p₁)).real BadTriple
      _ ≤ ∑ x ∈ P₃, (G(V, p₁)).real {G : SimpleGraph V |
            G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2 ∧
              G.degree x.1 ≤ d ∧ G.degree x.2.1 ≤ d} :=
          measureReal_biUnion_finset_le P₃ _
      _ ≤ ∑ _x ∈ P₃, (c_hi * L * (n : ℝ)⁻¹) ^ 2 * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum htriple_term
      _ = (#P₃ : ℝ) * ((c_hi * L * (n : ℝ)⁻¹) ^ 2 * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 3 * ((c_hi * L * (n : ℝ)⁻¹) ^ 2 * (C_bin * L ^ d * (n : ℝ)⁻¹) ^ 2) := by
          gcongr
      _ = c_hi ^ 2 * C_bin ^ 2 * (L ^ 2 * (L ^ d) ^ 2) * (n : ℝ)⁻¹ := by
          field_simp [hn_pos.ne']
      _ = c_hi ^ 2 * C_bin ^ 2 * L ^ (2 * d + 2) * (n : ℝ)⁻¹ := by rw [hL_pow2]
  calc (G(V, p₁)).real {G : SimpleGraph V |
      ∃ u v : V, u ≠ v ∧ ((G.neighborSet u).ncard ≤ d ∧ (G.neighborSet v).ncard ≤ d) ∧
        (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj v w)}
    _ ≤ (G(V, p₁)).real (BadPair ∪ BadTriple) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (G(V, p₁)).real BadPair + (G(V, p₁)).real BadTriple :=
        measureReal_union_le BadPair BadTriple
    _ ≤ c_hi * C_bin ^ 2 * L ^ (2 * d + 1) * (n : ℝ)⁻¹ +
          c_hi ^ 2 * C_bin ^ 2 * L ^ (2 * d + 2) * (n : ℝ)⁻¹ :=
        add_le_add hBadPair hBadTriple
    _ = (c_hi * C_bin ^ 2 * L ^ (2 * d + 1) +
          c_hi ^ 2 * C_bin ^ 2 * L ^ (2 * d + 2)) * (n : ℝ)⁻¹ := by ring

/-- Deterministic deduction of `smallSetBadEvent m X (G.externalNeighborFinset X)` when
`2 * m + c ≤ d + 1`, `δ(G) ≥ c`, `X` has a vertex of degree `≥ d`, and
`#(G.externalNeighborFinset X) < c * #X`. -/
lemma smallSet_dense_of_not_expander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) {d c : ℕ}
    (hm : 2 * m + c ≤ d + 1) (hdeg : ∀ v : V, c ≤ G.degree v)
    {X : Finset V} {v₀ : V} (hv₀ : v₀ ∈ X) (hdeg₀ : d ≤ G.degree v₀)
    (hnot : #(G.externalNeighborFinset X) < c * #X) :
    G ∈ smallSetBadEvent m X (G.externalNeighborFinset X) := by
  classical
  set N := G.externalNeighborFinset X
  have hdisj : Disjoint X N := Finset.disjoint_left.mpr fun v hvX hvN ↦
    (G.mem_externalNeighborFinset_iff.mp hvN).1 hvX
  refine ⟨?_, fun a ha b hb hadj ↦ ?_⟩
  · let G' : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ u ∈ X ∪ N ∧ v ∈ X ∪ N
        symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
    have hedge_eq : G'.edgeSet = G.edgeSet ∩ smallSetPairEdgeSet X N := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeSet, G', Set.mem_inter_iff, smallSetPairEdgeSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hadj, hu, hv⟩
        exact ⟨hadj, u, hu, v, hv, G.ne_of_adj hadj, rfl⟩
      · rintro ⟨hadj, a, ha, b, hb, _, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, ha, hb⟩
        · exact ⟨hadj, hb, ha⟩
    have hdeg_X : ∀ v ∈ X, G'.degree v = G.degree v := by
      intro v hv
      rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp only [G'.mem_neighborFinset, G.mem_neighborFinset, G']
      refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, Finset.mem_union_left N hv, ?_⟩⟩
      by_cases hw : w ∈ X
      · exact Finset.mem_union_left N hw
      · exact Finset.mem_union_right X
          (G.mem_externalNeighborFinset_iff.mpr ⟨hw, ⟨v, hv, hadj⟩⟩)
    have hdeg_N : ∀ w ∈ N, 1 ≤ G'.degree w := by
      intro w hw
      obtain ⟨hwX, v, hvX, hadj⟩ := G.mem_externalNeighborFinset_iff.mp hw
      have hadj' : G'.Adj w v :=
        ⟨hadj.symm, Finset.mem_union_right X hw, Finset.mem_union_left N hvX⟩
      exact Finset.card_pos.mpr ⟨v, (G'.mem_neighborFinset w v).mpr hadj'⟩
    have hsum_X : d + c * (#X - 1) ≤ ∑ v ∈ X, G'.degree v := by
      have h1 : ∑ v ∈ X, G'.degree v = ∑ v ∈ X, G.degree v :=
        Finset.sum_congr rfl hdeg_X
      have h2 : ∑ v ∈ X, G.degree v = G.degree v₀ + ∑ v ∈ X.erase v₀, G.degree v :=
        (Finset.add_sum_erase X (fun v ↦ G.degree v) hv₀).symm
      have h3 : c * (#X - 1) ≤ ∑ v ∈ X.erase v₀, G.degree v := by
        calc c * (#X - 1)
          _ = ∑ _v ∈ X.erase v₀, c := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hv₀, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ X.erase v₀, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
      omega
    have hsum_N : #N ≤ ∑ w ∈ N, G'.degree w := by
      calc #N = ∑ _w ∈ N, 1 := by simp
        _ ≤ ∑ w ∈ N, G'.degree w := Finset.sum_le_sum hdeg_N
    have htwice : 2 * #G'.edgeFinset = ∑ z : V, G'.degree z :=
      G'.sum_degrees_eq_twice_card_edges.symm
    have hunion_le : ∑ z ∈ X ∪ N, G'.degree z ≤ ∑ z : V, G'.degree z :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [Finset.sum_union hdisj] at hunion_le
    have hfin_eq : (G'.edgeFinset : Set (Sym2 V)) = G'.edgeSet := by
      ext e
      simp
    have hcard_eq : (G.edgeSet ∩ smallSetPairEdgeSet X N).ncard = #G'.edgeFinset := by
      rw [← hedge_eq, ← hfin_eq, Set.ncard_coe_finset]
    rw [hcard_eq]
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnot
    have hX_pos : 1 ≤ #X := Finset.one_le_card.mpr ⟨v₀, hv₀⟩
    have hN_lt : #N + 1 ≤ c * #X := hnot
    have hc_split : c * (#X - 1) + c = c * #X := by
      calc c * (#X - 1) + c
        _ = c * (#X - 1 + 1) := (Nat.mul_succ c (#X - 1)).symm
        _ = c * #X := by rw [Nat.sub_add_cancel hX_pos]
    omega
  · have hbX : b ∉ X := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left N h)
    have hbN : b ∉ N := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right X h)
    exact hbN (G.mem_externalNeighborFinset_iff.mpr ⟨hbX, a, ha, hadj⟩)

private lemma binomialRandom_real_smallSetBadEvent_le {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ : unitInterval) (m c : ℕ) (A c_hi s : ℝ) (hA : 0 < A) (hs0 : 0 ≤ s)
    {X N : Finset V} (hdisj : Disjoint X N)
    (hx_hi : (#X : ℝ) ≤ A * Real.sqrt (Real.log (Fintype.card V : ℝ)))
    (hy_hi : #N ≤ c * #X)
    (hp_hi : (p₁ : ℝ) ≤ c_hi * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p₁ : ℝ))
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hL_quad : c_hi * ((c : ℝ) + 1) * A ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 2 /
        (Fintype.card V : ℝ) ≤ Real.log 2)
    (hL_log : ((c : ℝ) * A + (m : ℝ)) * Real.sqrt (Real.log (Fintype.card V : ℝ)) *
        Real.log (c_hi * ((c : ℝ) + 1) ^ 2 * A ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 2) ≤
      s * Real.log (Fintype.card V : ℝ)) :
    (G(V, p₁)).real (smallSetBadEvent m X N) ≤
      2 * ((Fintype.card V : ℝ)⁻¹) ^ #X * ((Fintype.card V : ℝ)⁻¹) ^ #N *
        (Fintype.card V : ℝ) ^ (s - (m : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  set x : ℕ := #X
  set y : ℕ := #N
  have hp0 : 0 ≤ (p₁ : ℝ) := p₁.property.1
  have h1p0 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.property.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := card_pos_of_one_le_log hL1
  have hL_pos : 0 < L := by linarith
  have hc_pos : 0 < c_hi := by
    have hp_hi' : (n : ℝ) * (p₁ : ℝ) ≤ c_hi * L := by rwa [le_div_iff₀ hn_pos, mul_comm] at hp_hi
    exact pos_of_mul_pos_left (by linarith) hL_pos.le
  have hc_nn : 0 ≤ c_hi := hc_pos.le
  let E₁ : Set (Sym2 V) := smallSetPairEdgeSet X N
  let E₂ : Set (Sym2 V) :=
    {e : Sym2 V | ∃ a ∈ X, ∃ b ∈ Finset.univ \ (X ∪ N), e = s(a, b)}
  have hE_disj : Pairwise fun i j : Fin 2 ↦ Disjoint (![E₁, E₂] i) (![E₁, E₂] j) := by
    have h01 : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, b, hb, _, rfl⟩ ⟨u, _, v, hv, heq⟩
      have hv_not : v ∉ X ∪ N := (Finset.mem_sdiff.mp hv).2
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hv_not (h2 ▸ hb)
      · exact hv_not (h1 ▸ ha)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact h01 | exact h01.symm
  let A_ev : Fin 2 → Set (SimpleGraph V) :=
    ![{G : SimpleGraph V | y + m ≤ (G.edgeSet ∩ E₁).ncard},
      {G : SimpleGraph V | ∀ a ∈ X, ∀ b ∈ Finset.univ \ (X ∪ N), ¬ G.Adj a b}]
  have hA_dep : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ (![E₁, E₂] : Fin 2 → Set (Sym2 V)) i, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet)) →
      (G₁ ∈ A_ev i ↔ G₂ ∈ A_ev i) := by
    intro i _ G₁ G₂ hG
    fin_cases i
    · have hinter : G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ := by
        ext e
        exact and_congr_left (fun he ↦ hG e he)
      simp [A_ev, hinter]
    · refine forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ not_congr ?_
      exact hG s(a, b) ⟨a, ha, b, hb, rfl⟩
  have hsubA : smallSetBadEvent m X N ⊆
      ⋂ i ∈ (Finset.univ : Finset (Fin 2)), A_ev i := by
    intro G ⟨h1, h2⟩
    rw [Set.mem_iInter₂]
    intro i _
    fin_cases i
    · exact h1
    · exact h2
  have hind := measureReal_biInter_of_dependsOn p₁ Finset.univ ![E₁, E₂] hE_disj A_ev hA_dep
  rw [Fin.prod_univ_two] at hind
  let K : Finset (Sym2 V) := (X ∪ N).offDiag.image Sym2.mk.uncurry
  have hK_eq : (K : Set (Sym2 V)) = E₁ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [K, E₁, smallSetPairEdgeSet, Finset.mem_coe, Finset.mem_image,
      Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, ha, b, hb, hab, rfl⟩
      · exact ⟨b, hb, a, ha, hab.symm, rfl⟩
    · rintro ⟨a, ha, b, hb, hab, heq⟩
      exact ⟨a, b, ⟨ha, hb, hab⟩, heq.symm⟩
  have hK_disj : Disjoint (K : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_offDiag.mp hab).2.2
  have hA0_sub : A_ev 0 ⊆ ⋃ T ∈ K.powersetCard (y + m),
      {G : SimpleGraph V | fromEdgeSet (T : Set (Sym2 V)) ≤ G} := by
    intro G hG
    change y + m ≤ (G.edgeSet ∩ E₁).ncard at hG
    let F_G : Finset (Sym2 V) := K.filter (· ∈ G.edgeSet)
    have hF_eq : (F_G : Set (Sym2 V)) = G.edgeSet ∩ E₁ := by
      ext e
      simp only [F_G, Finset.coe_filter, Set.mem_ofPred_eq, ← hK_eq]
      exact and_comm
    have hF_card : y + m ≤ #F_G := by
      rw [← Set.ncard_coe_finset, hF_eq]
      exact hG
    obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hF_card
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr
      ⟨hTF.trans (Finset.filter_subset _ _), hTcard⟩) ?_
    change fromEdgeSet (T : Set (Sym2 V)) ≤ G
    rw [fromEdgeSet_le]
    intro e he
    have heF : e ∈ F_G := hTF (Finset.mem_coe.mp (Set.sdiff_subset he))
    exact (Finset.mem_filter.mp heF).2
  have hK_card_le : (#K : ℝ) ≤ ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 := by
    have hK_nat : #K = (#(X ∪ N)).choose 2 := Sym2.card_image_offDiag (X ∪ N)
    have hunion_le : #(X ∪ N) ≤ (c + 1) * x := by
      rw [Finset.card_union_of_disjoint hdisj]
      calc x + y ≤ x + c * x := Nat.add_le_add_left hy_hi x
        _ = (c + 1) * x := by ring
    have h1 : (#(X ∪ N)).choose 2 ≤ ((c + 1) * x).choose 2 := Nat.choose_le_choose 2 hunion_le
    have h2 : ((c + 1) * x).choose 2 ≤ ((c + 1) * x) ^ 2 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow ((c + 1) * x) 2)
    have h3 : (#K : ℝ) ≤ (((c + 1) * x : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (hK_nat.symm ▸ h1.trans h2)
    push_cast at h3
    linarith
  have hA0_le : (G(V, p₁)).real (A_ev 0) ≤
      (c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) ^ (y + m) * ((n : ℝ)⁻¹) ^ (y + m) := by
    have hT_prob : ∀ T ∈ K.powersetCard (y + m),
        (G(V, p₁)).real {G : SimpleGraph V | fromEdgeSet (T : Set (Sym2 V)) ≤ G} =
          (p₁ : ℝ) ^ (y + m) := by
      intro T hT
      have hT_sub : (T : Set (Sym2 V)) ⊆ (K : Set (Sym2 V)) :=
        Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hT).1
      have hT_disj : Disjoint (T : Set (Sym2 V)) Sym2.diagSet :=
        hK_disj.mono_left hT_sub
      have hedge : (fromEdgeSet (T : Set (Sym2 V))).edgeSet = (T : Set (Sym2 V)) := by
        rw [edgeSet_fromEdgeSet, hT_disj.sdiff_eq_left]
      rw [binomialRandom_real_le p₁ (by rw [hedge]; exact T.finite_toSet), hedge,
        Set.ncard_coe_finset, (Finset.mem_powersetCard.mp hT).2]
    have hchoose : ((#K).choose (y + m) : ℝ) ≤ (#K : ℝ) ^ (y + m) := by
      have h1 : (#K).choose (y + m) ≤ (#K) ^ (y + m) := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow (#K) (y + m))
      exact_mod_cast h1
    calc (G(V, p₁)).real (A_ev 0)
      _ ≤ (G(V, p₁)).real (⋃ T ∈ K.powersetCard (y + m),
            {G : SimpleGraph V | fromEdgeSet (T : Set (Sym2 V)) ≤ G}) :=
          measureReal_mono hA0_sub (measure_ne_top _ _)
      _ ≤ ∑ T ∈ K.powersetCard (y + m),
            (G(V, p₁)).real {G : SimpleGraph V | fromEdgeSet (T : Set (Sym2 V)) ≤ G} :=
          measureReal_biUnion_finset_le (K.powersetCard (y + m)) _
      _ = ∑ _T ∈ K.powersetCard (y + m), (p₁ : ℝ) ^ (y + m) :=
          Finset.sum_congr rfl hT_prob
      _ = ((#K).choose (y + m) : ℝ) * (p₁ : ℝ) ^ (y + m) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      _ ≤ (#K : ℝ) ^ (y + m) * (p₁ : ℝ) ^ (y + m) :=
          mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp0 _)
      _ = ((#K : ℝ) * (p₁ : ℝ)) ^ (y + m) := (mul_pow _ _ _).symm
      _ ≤ ((((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2) * (c_hi * L / (n : ℝ))) ^ (y + m) :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0)
            (mul_le_mul hK_card_le hp_hi hp0 (by positivity)) (y + m)
      _ = ((c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) * (n : ℝ)⁻¹) ^ (y + m) := by
          congr 1
          ring
      _ = (c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) ^ (y + m) * ((n : ℝ)⁻¹) ^ (y + m) :=
          mul_pow _ _ _
  have hx_sq : (x : ℝ) ^ 2 ≤ A ^ 2 * L := by
    calc (x : ℝ) ^ 2 ≤ (A * Real.sqrt L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg x) hx_hi 2
      _ = A ^ 2 * (Real.sqrt L) ^ 2 := by ring
      _ = A ^ 2 * L := by rw [Real.sq_sqrt (by linarith)]
  have hA1_le : (G(V, p₁)).real (A_ev 1) ≤ 2 * ((n : ℝ)⁻¹) ^ x := by
    have hdisj_compl : Disjoint X (Finset.univ \ (X ∪ N)) :=
      Finset.disjoint_left.mpr fun a ha hb ↦
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left N ha)
    have hcard_compl : #(Finset.univ \ (X ∪ N)) = n - (x + y) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj]
    have hxy_le_n : x + y ≤ n := by
      have h := Finset.card_le_univ (X ∪ N)
      rw [Finset.card_union_of_disjoint hdisj] at h
      exact h
    have hexp_bound : (1 - (p₁ : ℝ)) ^ (x * (n - (x + y))) ≤
        Real.exp (-(x : ℝ) * (n : ℝ) * (p₁ : ℝ) + (x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ)) := by
      have h1 : (1 - (p₁ : ℝ)) ^ (x * (n - (x + y))) ≤
          Real.exp (-((x * (n - (x + y)) : ℕ) : ℝ) * (p₁ : ℝ)) := by
        calc (1 - (p₁ : ℝ)) ^ (x * (n - (x + y)))
          _ ≤ (Real.exp (-(p₁ : ℝ))) ^ (x * (n - (x + y))) :=
              pow_le_pow_left₀ h1p0 (by linarith [Real.add_one_le_exp (-(p₁ : ℝ))]) _
          _ = Real.exp (((x * (n - (x + y)) : ℕ) : ℝ) * (-(p₁ : ℝ))) :=
              (Real.exp_natCast_mul _ (-(p₁ : ℝ))).symm
          _ = Real.exp (-((x * (n - (x + y)) : ℕ) : ℝ) * (p₁ : ℝ)) := by ring_nf
      have hcast : -((x * (n - (x + y)) : ℕ) : ℝ) * (p₁ : ℝ) =
          -(x : ℝ) * (n : ℝ) * (p₁ : ℝ) + (x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ) := by
        push_cast [hxy_le_n]
        ring
      rwa [hcast] at h1
    have hterm1 : Real.exp (-(x : ℝ) * (n : ℝ) * (p₁ : ℝ)) ≤ ((n : ℝ)⁻¹) ^ x := by
      have harg : -(x : ℝ) * (n : ℝ) * (p₁ : ℝ) ≤ -(x : ℝ) * L := by
        have hnp : (x : ℝ) * L ≤ (x : ℝ) * ((n : ℝ) * (p₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_lo (Nat.cast_nonneg x)
        linarith
      calc Real.exp (-(x : ℝ) * (n : ℝ) * (p₁ : ℝ))
        _ ≤ Real.exp (-(x : ℝ) * L) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-L)) ^ x := by
            rw [← Real.exp_natCast_mul]
            ring_nf
        _ = ((n : ℝ)⁻¹) ^ x := by rw [Real.exp_neg, Real.exp_log hn_pos]
    have hterm2 : Real.exp ((x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ)) ≤ 2 := by
      have hxy_r : ((x + y : ℕ) : ℝ) ≤ ((c : ℝ) + 1) * (x : ℝ) := by
        have hxy_nat : x + y ≤ (c + 1) * x := by
          calc x + y ≤ x + c * x := Nat.add_le_add_left hy_hi x
            _ = (c + 1) * x := by ring
        exact_mod_cast hxy_nat
      have harg : (x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ) ≤ Real.log 2 := by
        calc (x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ)
          _ ≤ (x : ℝ) * (((c : ℝ) + 1) * (x : ℝ)) * (c_hi * L / (n : ℝ)) := by gcongr
          _ = c_hi * ((c : ℝ) + 1) * (x : ℝ) ^ 2 * L / (n : ℝ) := by ring
          _ ≤ c_hi * ((c : ℝ) + 1) * (A ^ 2 * L) * L / (n : ℝ) := by gcongr
          _ = c_hi * ((c : ℝ) + 1) * A ^ 2 * L ^ 2 / (n : ℝ) := by ring
          _ ≤ Real.log 2 := hL_quad
      calc Real.exp ((x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ))
        _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr harg
        _ = 2 := Real.exp_log (by norm_num)
    calc (G(V, p₁)).real (A_ev 1)
      _ = (1 - (p₁ : ℝ)) ^ (x * (n - (x + y))) := by
          simpa [A_ev, hcard_compl] using binomialRandom_real_forall_not_adj_finset hdisj_compl p₁
      _ ≤ Real.exp (-(x : ℝ) * (n : ℝ) * (p₁ : ℝ) + (x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ)) :=
          hexp_bound
      _ = Real.exp (-(x : ℝ) * (n : ℝ) * (p₁ : ℝ)) *
            Real.exp ((x : ℝ) * ((x + y : ℕ) : ℝ) * (p₁ : ℝ)) := Real.exp_add _ _
      _ ≤ ((n : ℝ)⁻¹) ^ x * 2 := mul_le_mul hterm1 hterm2 (by positivity) (by positivity)
      _ = 2 * ((n : ℝ)⁻¹) ^ x := by ring
  have hbase_le : (c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) ^ (y + m) ≤ (n : ℝ) ^ s := by
    let B : ℝ := c_hi * ((c : ℝ) + 1) ^ 2 * A ^ 2 * L ^ 2
    have hB_pos : 0 < B := by positivity
    have hbase_L : c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L ≤ B := by
      calc c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L
        _ ≤ c_hi * ((c : ℝ) + 1) ^ 2 * (A ^ 2 * L) * L := by gcongr
        _ = B := by ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      rw [← Real.exp_log hn_pos]
      exact Real.one_le_exp (by linarith)
    by_cases hB1 : 1 ≤ B
    · have hsqrt_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1
      have hy_r : ((y + m : ℕ) : ℝ) ≤ ((c : ℝ) * A + (m : ℝ)) * Real.sqrt L := by
        have hy2 : (y : ℝ) ≤ (c : ℝ) * (x : ℝ) := by exact_mod_cast hy_hi
        have hy3 : (y : ℝ) ≤ (c : ℝ) * A * Real.sqrt L := by
          calc (y : ℝ) ≤ (c : ℝ) * (x : ℝ) := hy2
            _ ≤ (c : ℝ) * (A * Real.sqrt L) := by gcongr
            _ = (c : ℝ) * A * Real.sqrt L := by ring
        have hm3 : (m : ℝ) ≤ (m : ℝ) * Real.sqrt L := by nlinarith
        push_cast
        linarith
      calc (c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) ^ (y + m)
        _ ≤ B ^ (y + m) := pow_le_pow_left₀ (by positivity) hbase_L (y + m)
        _ = B ^ ((y + m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ B ^ (((c : ℝ) * A + (m : ℝ)) * Real.sqrt L) :=
            Real.rpow_le_rpow_of_exponent_le hB1 hy_r
        _ = Real.exp (((c : ℝ) * A + (m : ℝ)) * Real.sqrt L * Real.log B) := by
            rw [Real.rpow_def_of_pos hB_pos, mul_comm]
        _ ≤ Real.exp (s * L) := Real.exp_le_exp.mpr hL_log
        _ = (n : ℝ) ^ s := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    · calc (c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) ^ (y + m)
        _ ≤ (1 : ℝ) ^ (y + m) := pow_le_pow_left₀ (by positivity) (by linarith) (y + m)
        _ = 1 := one_pow _
        _ ≤ (n : ℝ) ^ s := Real.one_le_rpow hn1 hs0
  calc (G(V, p₁)).real (smallSetBadEvent m X N)
    _ ≤ (G(V, p₁)).real (⋂ i ∈ (Finset.univ : Finset (Fin 2)), A_ev i) :=
        measureReal_mono hsubA (measure_ne_top _ _)
    _ = (G(V, p₁)).real (A_ev 0) * (G(V, p₁)).real (A_ev 1) := hind
    _ ≤ ((c_hi * ((c : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 * L) ^ (y + m) *
          ((n : ℝ)⁻¹) ^ (y + m)) * (2 * ((n : ℝ)⁻¹) ^ x) :=
        mul_le_mul hA0_le hA1_le measureReal_nonneg (by positivity)
    _ ≤ ((n : ℝ) ^ s * ((n : ℝ)⁻¹) ^ (y + m)) * (2 * ((n : ℝ)⁻¹) ^ x) := by
        gcongr
    _ = 2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ)) := by
        have hpowm : ((n : ℝ)⁻¹) ^ (y + m) = ((n : ℝ)⁻¹) ^ y * ((n : ℝ)⁻¹) ^ m := pow_add _ y m
        have hrpow : (n : ℝ) ^ (s - (m : ℝ)) = (n : ℝ) ^ s * ((n : ℝ)⁻¹) ^ m := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos s (-(m : ℝ)), Real.rpow_neg hn_pos.le,
            Real.rpow_natCast, inv_pow]
        rw [hpowm, hrpow]
        ring

/-- Upper bound on the union of `smallSetBadEvent m X N` over `1 ≤ #X ≤ A * √(log n)` and
`#N < c * #X`. -/
lemma binomialRandom_real_smallSet_nonExpander_le {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ : unitInterval) (m c : ℕ) (A c_hi s : ℝ) (hA : 0 < A) (hs0 : 0 ≤ s)
    (hp_hi : (p₁ : ℝ) ≤ c_hi * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ))
    (hp_lo : Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p₁ : ℝ))
    (hL1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    (hL_quad : c_hi * ((c : ℝ) + 1) * A ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 2 /
        (Fintype.card V : ℝ) ≤ Real.log 2)
    (hL_log : ((c : ℝ) * A + (m : ℝ)) * Real.sqrt (Real.log (Fintype.card V : ℝ)) *
        Real.log (c_hi * ((c : ℝ) + 1) ^ 2 * A ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 2) ≤
      s * Real.log (Fintype.card V : ℝ)) :
    (G(V, p₁)).real
        (⋃ x ∈ Finset.Icc 1 (Nat.floor (A * Real.sqrt (Real.log (Fintype.card V : ℝ)))),
          ⋃ y ∈ Finset.range (c * x),
            ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
              ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
                smallSetBadEvent m X N) ≤
      2 * (c : ℝ) * A ^ 2 * Real.log (Fintype.card V : ℝ) *
        (Fintype.card V : ℝ) ^ (s - (m : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  set xmax : ℕ := Nat.floor (A * Real.sqrt L)
  have hn_pos : (0 : ℝ) < (n : ℝ) := card_pos_of_one_le_log hL1
  have hxy_bound : ∀ x ∈ Finset.Icc 1 xmax, ∀ y ∈ Finset.range (c * x),
      (G(V, p₁)).real
          (⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
            ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
              smallSetBadEvent m X N) ≤
        2 * (n : ℝ) ^ (s - (m : ℝ)) := by
    intro x hx y hy
    have hx_le_floor : x ≤ xmax := (Finset.mem_Icc.mp hx).2
    have hx_hi : (x : ℝ) ≤ A * Real.sqrt L :=
      (Nat.cast_le.mpr hx_le_floor).trans (Nat.floor_le (by positivity))
    have hy_hi : y ≤ c * x := (Finset.mem_range.mp hy).le
    have hX_bound : ∀ X ∈ (Finset.univ : Finset V).powersetCard x,
        (G(V, p₁)).real
            (⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
              smallSetBadEvent m X N) ≤
          2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ)) * (n.choose y : ℝ) := by
      intro X hX
      have hXcard : #X = x := (Finset.mem_powersetCard.mp hX).2
      let FN := ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X)
      have hFN_card : (#FN : ℝ) ≤ (n.choose y : ℝ) := by
        have h1 : #FN ≤ #((Finset.univ : Finset V).powersetCard y) := Finset.card_filter_le _ _
        rw [Finset.card_powersetCard, Finset.card_univ] at h1
        exact_mod_cast h1
      have hN_term : ∀ N ∈ FN,
          (G(V, p₁)).real (smallSetBadEvent m X N) ≤
            2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ)) := by
        intro N hN
        obtain ⟨hNpow, hdisj⟩ := Finset.mem_filter.mp hN
        have hNcard : #N = y := (Finset.mem_powersetCard.mp hNpow).2
        have hy_hi' : #N ≤ c * #X := by
          rw [hNcard, hXcard]
          exact hy_hi
        have hb := binomialRandom_real_smallSetBadEvent_le p₁ m c A c_hi s hA hs0 hdisj
          (hXcard ▸ hx_hi) hy_hi' hp_hi hp_lo hL1 hL_quad hL_log
        simpa [hXcard, hNcard] using hb
      calc (G(V, p₁)).real (⋃ N ∈ FN, smallSetBadEvent m X N)
        _ ≤ ∑ N ∈ FN, (G(V, p₁)).real (smallSetBadEvent m X N) :=
            measureReal_biUnion_finset_le FN _
        _ ≤ ∑ _N ∈ FN, (2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ))) :=
            Finset.sum_le_sum hN_term
        _ = (#FN : ℝ) * (2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n.choose y : ℝ) *
              (2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hFN_card (by positivity)
        _ = 2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y *
              (n : ℝ) ^ (s - (m : ℝ)) * (n.choose y : ℝ) := by
            ring
    have hch_x : (n.choose x : ℝ) ≤ (n : ℝ) ^ x := by
      have h1 : n.choose x ≤ n ^ x := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n x)
      exact_mod_cast h1
    have hch_y : (n.choose y : ℝ) ≤ (n : ℝ) ^ y := by
      have h1 : n.choose y ≤ n ^ y := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n y)
      exact_mod_cast h1
    let S_y : Set (SimpleGraph V) :=
      ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
        ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
          smallSetBadEvent m X N
    calc (G(V, p₁)).real S_y
      _ ≤ ∑ X ∈ (Finset.univ : Finset V).powersetCard x,
            (G(V, p₁)).real
              (⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
                smallSetBadEvent m X N) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _X ∈ (Finset.univ : Finset V).powersetCard x,
            (2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ)) *
              (n.choose y : ℝ)) :=
          Finset.sum_le_sum hX_bound
      _ = (n.choose x : ℝ) * (n.choose y : ℝ) *
            (2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (n : ℝ) ^ x * (n : ℝ) ^ y *
            (2 * ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * (n : ℝ) ^ (s - (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hch_x hch_y (by positivity) (by positivity))
            (by positivity)
      _ = 2 * ((n : ℝ) ^ x * ((n : ℝ)⁻¹) ^ x) * ((n : ℝ) ^ y * ((n : ℝ)⁻¹) ^ y) *
            (n : ℝ) ^ (s - (m : ℝ)) := by ring
      _ = 2 * (n : ℝ) ^ (s - (m : ℝ)) := by
          rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow, one_pow, mul_one, mul_one]
  have hx_bound : ∀ x ∈ Finset.Icc 1 xmax,
      (G(V, p₁)).real
          (⋃ y ∈ Finset.range (c * x),
            ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
              ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
                smallSetBadEvent m X N) ≤
        2 * ((c : ℝ) * (x : ℝ)) * (n : ℝ) ^ (s - (m : ℝ)) := by
    intro x hx
    let S_x : Set (SimpleGraph V) :=
      ⋃ y ∈ Finset.range (c * x),
        ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
          ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
            smallSetBadEvent m X N
    calc (G(V, p₁)).real S_x
      _ ≤ ∑ y ∈ Finset.range (c * x),
            (G(V, p₁)).real
              (⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
                ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
                  smallSetBadEvent m X N) :=
          measureReal_biUnion_finset_le (Finset.range (c * x)) _
      _ ≤ ∑ _y ∈ Finset.range (c * x), (2 * (n : ℝ) ^ (s - (m : ℝ))) :=
          Finset.sum_le_sum (hxy_bound x hx)
      _ = 2 * ((c : ℝ) * (x : ℝ)) * (n : ℝ) ^ (s - (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hxmax_le : (xmax : ℝ) ≤ A * Real.sqrt L := Nat.floor_le (by positivity)
  have hIcc_card : (#(Finset.Icc 1 xmax) : ℝ) ≤ A * Real.sqrt L := by
    have h1 : #(Finset.Icc 1 xmax) ≤ xmax := by
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr h1).trans hxmax_le
  let S_all : Set (SimpleGraph V) :=
    ⋃ x ∈ Finset.Icc 1 xmax,
      ⋃ y ∈ Finset.range (c * x),
        ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
          ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
            smallSetBadEvent m X N
  calc (G(V, p₁)).real S_all
    _ ≤ ∑ x ∈ Finset.Icc 1 xmax,
          (G(V, p₁)).real
            (⋃ y ∈ Finset.range (c * x),
              ⋃ X ∈ (Finset.univ : Finset V).powersetCard x,
                ⋃ N ∈ ((Finset.univ : Finset V).powersetCard y).filter (Disjoint X),
                  smallSetBadEvent m X N) :=
        measureReal_biUnion_finset_le (Finset.Icc 1 xmax) _
    _ ≤ ∑ x ∈ Finset.Icc 1 xmax, (2 * ((c : ℝ) * (x : ℝ)) * (n : ℝ) ^ (s - (m : ℝ))) :=
        Finset.sum_le_sum hx_bound
    _ ≤ ∑ _x ∈ Finset.Icc 1 xmax,
          (2 * ((c : ℝ) * (A * Real.sqrt L)) * (n : ℝ) ^ (s - (m : ℝ))) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hx_r : (x : ℝ) ≤ A * Real.sqrt L :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hx).2).trans hxmax_le
        gcongr
    _ = (#(Finset.Icc 1 xmax) : ℝ) *
          (2 * (c : ℝ) * A * Real.sqrt L * (n : ℝ) ^ (s - (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (A * Real.sqrt L) * (2 * (c : ℝ) * A * Real.sqrt L * (n : ℝ) ^ (s - (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hIcc_card (by positivity)
    _ = 2 * (c : ℝ) * A ^ 2 * (Real.sqrt L) ^ 2 * (n : ℝ) ^ (s - (m : ℝ)) := by ring
    _ = 2 * (c : ℝ) * A ^ 2 * L * (n : ℝ) ^ (s - (m : ℝ)) := by
        rw [Real.sq_sqrt (by linarith)]

end PaperLib.Probability.Combinatorics.BinomialRandomGraph.Hamiltonian
