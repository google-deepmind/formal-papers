module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Density of Finite Subsums of Divergent Null Sequences

If $(x_n)_{n \in \mathbb{N}}$ is a nonnegative sequence of real numbers converging to $0$ whose
series $\sum_{n=0}^\infty x_n$ diverges, then for every cutoff $N \in \mathbb{N}$ the set of
nonempty finite tail subsums $\sum_{n \in I} x_n$ ($I \subseteq \mathbb{N}_{\ge N}$ finite and
nonempty) is dense in $[0, \infty)$, with closure equal to $[0, \infty)$. In particular, the set
of all finite subsums and the set of finite positive-index subsums are both dense in $[0, \infty)$.
Includes concrete harmonic verification and sharpness counterexamples for both the null-limit and
divergence hypotheses.

## Main declarations

* `Real.closure_finset_sum_ge_eq_Ici`, `Real.closure_finset_sum_ge_one_eq_Ici`,
  `Real.closure_finset_sum_eq_Ici`: closure equalities $\overline{S} = [0, \infty)$ for
  tail-restricted nonempty, positive-index nonempty, and unrestricted finite subsums.
* `Real.dense_finset_sum_ge_Ici`, `Real.dense_finset_sum_Ici`: subspace density in
  `Set.Ici (0 : ℝ)`.
* `Real.closure_finset_sum_harmonic_eq_Ici`, `Real.not_dense_finset_sum_const_one`,
  `Real.not_dense_finset_sum_geom_half`: harmonic series witness and sharpness counterexamples
  showing both $x_n \to 0$ and $\sum x_n = \infty$ are necessary.

## References

* Mihai-Silviu Lazorec, *Some density results involving the average order of a finite group*,
  arXiv:2303.04886 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Real

/-! ### Finite Subsum Density in `[0, ∞)` -/

section SubsumDensity

private lemma tendsto_tail_sum_Ico_atTop {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hdiv : ¬ Summable x) (M : ℕ) :
    Tendsto (fun k ↦ ∑ n ∈ Ico M (M + k), x n) atTop atTop := by
  have htot := (not_summable_iff_tendsto_nat_atTop_of_nonneg hx).mp hdiv
  have hshift : Tendsto (fun k ↦ ∑ n ∈ range (M + k), x n) atTop atTop := by
    simpa only [Function.comp_def, add_comm M] using htot.comp (tendsto_add_atTop_nat M)
  have hsplit : ∀ k : ℕ,
      ∑ n ∈ Ico M (M + k), x n = ∑ n ∈ range (M + k), x n - ∑ n ∈ range M, x n := fun k ↦ by
    rw [← Finset.sum_range_add_sum_Ico x (Nat.le_add_right M k), add_sub_cancel_left]
  simp_rw [hsplit]
  simpa only [sub_eq_add_neg] using hshift.atTop_add tendsto_const_nhds

/-- If $x : \mathbb{N} \to \mathbb{R}$ is nonnegative, converges to $0$, and $\sum_n x_n$
diverges, then for every cutoff $N$ the set of nonempty finite subsums with indices $\ge N$ has
closure $[0, \infty)$. -/
theorem closure_finset_sum_ge_eq_Ici {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) (N : ℕ) :
    closure { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, x n = s } =
      Set.Ici (0 : ℝ) := by
  classical
  let S : Set ℝ :=
    { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, x n = s }
  have hsub : S ⊆ Set.Ici (0 : ℝ) := by
    rintro s ⟨I, _, _, rfl⟩
    exact Finset.sum_nonneg fun n _ ↦ hx_nonneg n
  refine Set.Subset.antisymm (closure_minimal hsub isClosed_Ici) ?_
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hx_lim ε hε
  set M := max N M₀
  have hx_lt : ∀ n, M ≤ n → x n < ε := fun n hn ↦ by
    have hdist := hM₀ n (le_trans (le_max_right N M₀) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg n)] at hdist
    exact hdist
  have hNM : N ≤ M := le_max_left N M₀
  by_cases ha_lt : a < x M
  · refine ⟨x M, ⟨{M}, Finset.singleton_nonempty M, fun n hn ↦ by
      rw [Finset.mem_singleton.mp hn]; exact hNM, Finset.sum_singleton _ _⟩, ?_⟩
    have hxM_lt : x M < ε := hx_lt M le_rfl
    have ha0 : 0 ≤ a := ha
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have ha_ge : x M ≤ a := le_of_not_gt ha_lt
    have htail := tendsto_tail_sum_Ico_atTop hx_nonneg hx_div M
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp htail (a + 1)).exists
    have hex : ∃ k : ℕ, a < ∑ n ∈ Ico M (M + k), x n := ⟨K, by linarith⟩
    let k₀ := Nat.find hex
    have hk₀_gt : a < ∑ n ∈ Ico M (M + k₀), x n := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, add_zero, Finset.Ico_self, Finset.sum_empty] at hk₀_gt
      have : 0 ≤ a := ha
      linarith
    have hk₀_ge2 : 2 ≤ k₀ ∨ k₀ = 1 := by omega
    rcases hk₀_ge2 with hk2 | hk1
    · set k := k₀ - 1
      have hk_pos : 0 < k := by omega
      have hk_lt : k < k₀ := by omega
      have hk_le : ∑ n ∈ Ico M (M + k), x n ≤ a :=
        le_of_not_gt (Nat.find_min hex hk_lt)
      have hsucc : M + k₀ = (M + k) + 1 := by omega
      have hstep :
          ∑ n ∈ Ico M (M + k₀), x n =
            ∑ n ∈ Ico M (M + k), x n + x (M + k) := by
        rw [hsucc, Finset.sum_Ico_succ_top (Nat.le_add_right M k)]
      have hxMk_lt : x (M + k) < ε := hx_lt (M + k) (Nat.le_add_right M k)
      refine ⟨∑ n ∈ Ico M (M + k), x n,
        ⟨Ico M (M + k), Finset.nonempty_Ico.mpr (by omega), fun n hn ↦ by
          exact le_trans hNM (Finset.mem_Ico.mp hn).1, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have hk_eq : ∑ n ∈ Ico M (M + 1), x n = x M := by
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      rw [hk1, hk_eq] at hk₀_gt
      linarith

/-- Positive-index variant of `Real.closure_finset_sum_ge_eq_Ici` ($I \subset \mathbb{N}^*$
nonempty and finite). -/
theorem closure_finset_sum_ge_one_eq_Ici {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    closure { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, 1 ≤ n) ∧ ∑ n ∈ I, x n = s } =
      Set.Ici (0 : ℝ) :=
  closure_finset_sum_ge_eq_Ici hx_nonneg hx_lim hx_div 1

/-- Unrestricted variant of `Real.closure_finset_sum_ge_eq_Ici` for all finite subsums. -/
theorem closure_finset_sum_eq_Ici {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    closure { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, x n = s } = Set.Ici (0 : ℝ) := by
  let S₀ : Set ℝ :=
    { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, 0 ≤ n) ∧ ∑ n ∈ I, x n = s }
  let S : Set ℝ := { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, x n = s }
  have hsub₁ : S₀ ⊆ S := by
    rintro s ⟨I, _, _, hI⟩
    exact ⟨I, hI⟩
  have hsub₂ : S ⊆ Set.Ici (0 : ℝ) := by
    rintro s ⟨I, rfl⟩
    exact Finset.sum_nonneg fun n _ ↦ hx_nonneg n
  have hcl := closure_finset_sum_ge_eq_Ici hx_nonneg hx_lim hx_div 0
  exact Set.Subset.antisymm (closure_minimal hsub₂ isClosed_Ici)
    (hcl ▸ closure_mono hsub₁)

/-- Subspace density of nonempty finite tail subsums in `[0, ∞)`. -/
theorem dense_finset_sum_ge_Ici {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) (N : ℕ) :
    Dense ((↑) ⁻¹'
      { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, x n = s } :
      Set (Set.Ici (0 : ℝ))) := by
  rw [dense_iff_closure_eq]
  ext ⟨a, ha⟩
  simp only [Set.mem_univ, iff_true]
  have hsub :
      (Set.Ici (0 : ℝ)) ⊆
        closure { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, x n = s } :=
    (closure_finset_sum_ge_eq_Ici hx_nonneg hx_lim hx_div N).ge
  have ha_cl := hsub ha
  rw [Metric.mem_closure_iff] at ha_cl ⊢
  intro ε hε
  obtain ⟨y, hy, hdist⟩ := ha_cl ε hε
  have hy_nonneg : 0 ≤ y := by
    rcases hy with ⟨I, _, _, rfl⟩
    exact Finset.sum_nonneg fun n _ ↦ hx_nonneg n
  exact ⟨⟨y, hy_nonneg⟩, hy, hdist⟩

/-- Subspace density of all finite subsums in `[0, ∞)`. -/
theorem dense_finset_sum_Ici {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_lim : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    Dense ((↑) ⁻¹' { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, x n = s } : Set (Set.Ici (0 : ℝ))) := by
  refine (dense_finset_sum_ge_Ici hx_nonneg hx_lim hx_div 0).mono ?_
  rintro ⟨y, _⟩ ⟨I, _, _, hI⟩
  exact ⟨I, hI⟩

end SubsumDensity

/-! ### Harmonic Witness and Sharpness Counterexamples -/

section Witnesses

/-- Concrete witness: finite subsums of the harmonic sequence $1 / (n + 1)$ are dense in
$[0, \infty)$. -/
private theorem closure_finset_sum_harmonic_eq_Ici :
    closure { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, (1 : ℝ) / (n + 1 : ℝ) = s } =
      Set.Ici (0 : ℝ) := by
  refine closure_finset_sum_eq_Ici (fun n ↦ by positivity) ?_ ?_
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · intro hsum
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum)
    exact Real.not_summable_one_div_natCast h0

/-- Sharpness counterexample 1: the null-limit hypothesis `Tendsto x atTop (𝓝 0)` cannot be
omitted, as shown by the constant sequence $x_n = 1$. -/
theorem not_dense_finset_sum_const_one :
    closure { s : ℝ | ∃ I : Finset ℕ, ∑ _n ∈ I, (1 : ℝ) = s } ≠ Set.Ici (0 : ℝ) := by
  intro heq
  have hmem : (1 / 2 : ℝ) ∈ closure { s : ℝ | ∃ I : Finset ℕ, ∑ _n ∈ I, (1 : ℝ) = s } := by
    rw [heq]; norm_num
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨y, ⟨I, rfl⟩, hdist⟩ := hmem (1 / 4) (by norm_num)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.dist_eq, abs_lt] at hdist
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0] at hdist; norm_num at hdist
  · have h1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hpos
    linarith

/-- Sharpness counterexample 2: the divergence hypothesis `¬ Summable x` cannot be omitted, as
shown by $x_n = (1 / 2)^{n + 1}$. -/
theorem not_dense_finset_sum_geom_half :
    closure { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, ((1 / 2 : ℝ) ^ (n + 1)) = s } ≠
      Set.Ici (0 : ℝ) := by
  intro heq
  have hsub :
      { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, ((1 / 2 : ℝ) ^ (n + 1)) = s } ⊆ Set.Iic (1 : ℝ) := by
    rintro s ⟨I, rfl⟩
    let N := I.sup id + 1
    have hI_sub : I ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    calc
      ∑ n ∈ I, (1 / 2 : ℝ) ^ (n + 1)
          ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun _ _ _ ↦ by positivity
      _ = (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [pow_succ']
      _ ≤ 1 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
            have hsimp :
                (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ N := by
              ring
            linarith
  have hcl :
      closure { s : ℝ | ∃ I : Finset ℕ, ∑ n ∈ I, ((1 / 2 : ℝ) ^ (n + 1)) = s } ⊆
        Set.Iic (1 : ℝ) :=
    closure_minimal hsub isClosed_Iic
  have h2 : (2 : ℝ) ∈ Set.Iic (1 : ℝ) := hcl (by rw [heq]; norm_num)
  norm_num at h2

end Witnesses

end Real
