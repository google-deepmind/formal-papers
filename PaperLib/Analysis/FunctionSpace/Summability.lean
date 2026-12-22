module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Silverman–Toeplitz Matrix Summability Theorem and Classical Methods

This module formalizes the Silverman–Toeplitz characterization of regular infinite complex
summability matrices together with the classical Cesàro and Abel summability methods (Rudin,
*Real and Complex Analysis*, Ch. 5; Hardy, *Divergent Series*, Ch. III).

Given an infinite matrix $A = (a_{ij})_{i,j \in \mathbb{N}}$ with complex entries, $A$ is
*regular* (`PaperLib.Summability.IsRegularSummabilityMatrix a`) if for every convergent complex
sequence $s_j \to L$, every row series $\sigma_i = \sum_{j=0}^\infty a_{ij} s_j$ converges and
$\sigma_i \to L$. The Silverman–Toeplitz theorem
(`PaperLib.Summability.isRegularSummabilityMatrix_iff`) proves via the Banach–Steinhaus uniform
boundedness principle on $c_0 \subset \ell^\infty(\mathbb{N}, \mathbb{C})$ that $A$ is regular
if and only if:

1. $\lim_{i \to \infty} a_{ij} = 0$ for every column $j \in \mathbb{N}$;
2. $\sup_i \sum_{j=0}^\infty |a_{ij}| < \infty$ (uniform absolute row summability);
3. $\lim_{i \to \infty} \sum_{j=0}^\infty a_{ij} = 1$.

We verify regularity and exhibit explicit unbounded sequences summed by both the Cesàro matrix
(`PaperLib.Summability.cesaroMatrix`) and Abel radial-limit matrices
(`PaperLib.Summability.abelMatrix`), and show that the zero matrix is not regular
(`PaperLib.Summability.not_isRegularSummabilityMatrix_zero`). Unlike the triangular real weight
kernels in `PaperLib.Analysis.SpecificLimits.StolzCesaro`,
`PaperLib.Summability.IsRegularSummabilityMatrix` treats full infinite-row complex matrices,
which is required for non-triangular methods such as Abel summability.

## Main definitions

* `PaperLib.Summability.IsRegularSummabilityMatrix`: regularity predicate for an infinite complex
  matrix `a : ℕ → ℕ → ℂ`.
* `PaperLib.Summability.cesaroMatrix`: the Cesàro arithmetic-mean summability matrix.
* `PaperLib.Summability.abelMatrix`: the Abel radial-limit summability matrix associated to a
  sequence of radii `r : ℕ → ℝ`.

## Main results

* `PaperLib.Summability.isRegularSummabilityMatrix_def`: definitional unfolding lemma.
* `PaperLib.Summability.isRegularSummabilityMatrix_iff`: the Silverman–Toeplitz theorem.
* `PaperLib.Summability.isRegularSummabilityMatrix_cesaroMatrix`,
  `PaperLib.Summability.exists_unbounded_cesaroMatrix_summable`: Cesàro means are regular and sum
  an unbounded sequence.
* `PaperLib.Summability.isRegularSummabilityMatrix_abelMatrix`,
  `PaperLib.Summability.exists_unbounded_abelMatrix_summable`: Abel means are regular and sum an
  unbounded sequence.
* `PaperLib.Summability.not_isRegularSummabilityMatrix_zero`: the zero matrix is not regular.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Ch. 5.
* G. H. Hardy, *Divergent Series*, Oxford University Press, 1949, Ch. III.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press,
  2000, DOI `10.1093/oso/9780198501657.001.0001`.
* A. Wilansky, *Summability through Functional Analysis*, North-Holland Mathematics Studies,
  vol. 85, Elsevier, 1984, DOI `10.1016/s0304-0208(08)x7133-6`.
* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press, 2002,
  DOI `10.1017/cbo9781316036587`.
* Fernando León-Saavedra, M. del Carmen Listán-García, María Pilar Romero de la Rosa, *Classical
  theorems through convergence methods*, arXiv:2307.02237 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Topology

namespace PaperLib.Summability

/-- An infinite complex matrix `a : ℕ → ℕ → ℂ` is a *regular summability matrix* (Toeplitz matrix)
if for every convergent sequence `s : ℕ → ℂ` with limit `L`, each row series `∑' j, a i j * s j`
converges to some `σ i` and `σ i → L` as `i → ∞`. -/
def IsRegularSummabilityMatrix (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ (s : ℕ → ℂ) (L : ℂ), Tendsto s atTop (𝓝 L) →
    ∃ σ : ℕ → ℂ, (∀ i : ℕ, HasSum (fun j ↦ a i j * s j) (σ i)) ∧ Tendsto σ atTop (𝓝 L)

/-- Definitional unfolding of `IsRegularSummabilityMatrix`. -/
theorem isRegularSummabilityMatrix_def (a : ℕ → ℕ → ℂ) :
    IsRegularSummabilityMatrix a ↔
      ∀ (s : ℕ → ℂ) (L : ℂ), Tendsto s atTop (𝓝 L) →
        ∃ σ : ℕ → ℂ, (∀ i : ℕ, HasSum (fun j ↦ a i j * s j) (σ i)) ∧ Tendsto σ atTop (𝓝 L) :=
  Iff.rfl

private noncomputable def complexSign (c : ℂ) : ℂ := by
  classical
  exact if c = 0 then 0 else star c / (‖c‖ : ℂ)

private lemma norm_complexSign_le_one (c : ℂ) : ‖complexSign c‖ ≤ 1 := by
  classical
  by_cases hc : c = 0
  · simp only [complexSign, hc, ↓reduceIte, norm_zero, zero_le_one]
  · simp only [complexSign, RCLike.star_def, hc, ↓reduceIte, Complex.norm_div, RCLike.norm_conj,
      Complex.norm_real, norm_norm, ne_eq, norm_eq_zero, not_false_eq_true, div_self, le_rfl]

private lemma mul_complexSign (c : ℂ) : c * complexSign c = (‖c‖ : ℂ) := by
  classical
  by_cases hc : c = 0
  · simp only [complexSign, hc, ↓reduceIte, mul_zero, norm_zero, Complex.ofReal_zero]
  · have hnorm : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
    have hconj : c * star c = (‖c‖ : ℂ) ^ 2 := by
      change c * starRingEnd ℂ c = (‖c‖ : ℂ) ^ 2
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc
      c * complexSign c = c * (star c / (‖c‖ : ℂ)) := by
        simp only [complexSign, RCLike.star_def, hc, ↓reduceIte]
      _ = (c * star c) / (‖c‖ : ℂ) := by ring
      _ = (‖c‖ : ℂ) ^ 2 / (‖c‖ : ℂ) := by rw [hconj]
      _ = (‖c‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hnorm]

private lemma summable_norm_row_of_isRegular {a : ℕ → ℕ → ℂ}
    (h_reg : IsRegularSummabilityMatrix a) (i : ℕ) :
    Summable (fun j ↦ ‖a i j‖) := by
  classical
  by_contra h_not_sum
  have h_unbdd : ∀ B : ℝ, ∃ n : ℕ, B ≤ ∑ j ∈ Finset.range n, ‖a i j‖ := by
    intro B
    by_contra h_all
    push Not at h_all
    exact h_not_sum
      (summable_of_sum_range_le (fun j ↦ norm_nonneg _) fun n ↦ (h_all n).le)
  have h_step : ∀ (m k : ℕ),
      ∃ n : ℕ, m < n ∧ (k + 1 : ℝ) ≤ ∑ j ∈ Finset.Ico m n, ‖a i j‖ := by
    intro m k
    obtain ⟨n, hn⟩ := h_unbdd ((k + 1 : ℝ) + ∑ j ∈ Finset.range (m + 1), ‖a i j‖)
    have hmn : m < n := by
      by_contra hle
      push Not at hle
      have hsub : ∑ j ∈ Finset.range n, ‖a i j‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖a i j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ_of_le hle)) (fun _ _ _ ↦ norm_nonneg _)
      linarith
    refine ⟨n, hmn, ?_⟩
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ ‖a i j‖) (Nat.le_of_lt hmn)
    have hsub : ∑ j ∈ Finset.range m, ‖a i j‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖a i j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ m)) (fun _ _ _ ↦ norm_nonneg _)
    linarith
  let N : ℕ → ℕ := Nat.rec 0 (fun k m ↦ Classical.choose (h_step m k))
  have hN_lt : ∀ k : ℕ, N k < N (k + 1) := fun k ↦ (Classical.choose_spec (h_step (N k) k)).1
  have hN_sum : ∀ k : ℕ, (k + 1 : ℝ) ≤ ∑ j ∈ Finset.Ico (N k) (N (k + 1)), ‖a i j‖ :=
    fun k ↦ (Classical.choose_spec (h_step (N k) k)).2
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hex_k : ∀ j : ℕ, ∃ k : ℕ, j < N (k + 1) :=
    fun j ↦ ⟨j, lt_of_le_of_lt (hN_mono.id_le j) (hN_lt j)⟩
  let kf : ℕ → ℕ := fun j ↦ Nat.find (hex_k j)
  have hkf_lt : ∀ j : ℕ, j < N (kf j + 1) := fun j ↦ Nat.find_spec (hex_k j)
  have hkf_le : ∀ j : ℕ, N (kf j) ≤ j := by
    intro j
    by_contra hlt
    push Not at hlt
    cases hkj : kf j with
    | zero => simp [hkj, N] at hlt
    | succ k' =>
      rw [hkj] at hlt
      exact Nat.find_min (hex_k j) (show k' < kf j by rw [hkj]; exact Nat.lt_succ_self k') hlt
  have hkf_eq : ∀ (m j : ℕ), j ∈ Finset.Ico (N m) (N (m + 1)) → kf j = m := by
    intro m j hj
    rw [Finset.mem_Ico] at hj
    have h1 : kf j < m + 1 := hN_mono.lt_iff_lt.mp (lt_of_le_of_lt (hkf_le j) hj.2)
    have h2 : m < kf j + 1 := hN_mono.lt_iff_lt.mp (lt_of_le_of_lt hj.1 (hkf_lt j))
    omega
  let s : ℕ → ℂ := fun j ↦ ((1 : ℂ) / (kf j + 1)) * complexSign (a i j)
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨N K, fun j hj ↦ ?_⟩
    rw [dist_zero_right]
    have hK_le : K ≤ kf j :=
      Nat.lt_succ_iff.mp (hN_mono.lt_iff_lt.mp (lt_of_le_of_lt hj (hkf_lt j)))
    have hpos : (0 : ℝ) < kf j + 1 := by positivity
    have hnorm_inv : ‖((1 : ℂ) / (kf j + 1))‖ = 1 / (kf j + 1 : ℝ) := by
      rw [norm_div, norm_one]
      congr 1
      exact_mod_cast Complex.norm_natCast (kf j + 1)
    have h1 : ‖s j‖ ≤ 1 / (kf j + 1 : ℝ) := by
      rw [show s j = ((1 : ℂ) / (kf j + 1)) * complexSign (a i j) from rfl, norm_mul, hnorm_inv]
      exact mul_le_of_le_one_right (by positivity) (norm_complexSign_le_one (a i j))
    have h2 : 1 / (kf j + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hε] at hK
      have hK_cast : (K : ℝ) ≤ kf j := Nat.cast_le.mpr hK_le
      nlinarith
    linarith
  obtain ⟨σ, hσ_sum, _⟩ := h_reg s 0 hs_tendsto
  have h_tendsto_part := Metric.tendsto_atTop.mp (hσ_sum i).tendsto_sum_nat
  obtain ⟨M_idx, hM_idx⟩ := h_tendsto_part (1 / 2) (by norm_num)
  have hNm1 : M_idx ≤ N M_idx := hN_mono.id_le M_idx
  have hNm2 : M_idx ≤ N (M_idx + 1) := le_trans hNm1 (Nat.le_of_lt (hN_lt M_idx))
  have hdiff_lt : ‖(∑ j ∈ Finset.range (N (M_idx + 1)), a i j * s j) -
      (∑ j ∈ Finset.range (N M_idx), a i j * s j)‖ < 1 := by
    have htr := dist_triangle (∑ j ∈ Finset.range (N (M_idx + 1)), a i j * s j)
      (σ i) (∑ j ∈ Finset.range (N M_idx), a i j * s j)
    rw [dist_comm (σ i)] at htr
    rw [← dist_eq_norm]
    linarith [hM_idx (N (M_idx + 1)) hNm2, hM_idx (N M_idx) hNm1]
  have hdiff_eq : (∑ j ∈ Finset.range (N (M_idx + 1)), a i j * s j) -
      (∑ j ∈ Finset.range (N M_idx), a i j * s j) =
      ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), a i j * s j := by
    linear_combination -(Finset.sum_range_add_sum_Ico (fun j ↦ a i j * s j)
      (Nat.le_of_lt (hN_lt M_idx)))
  have hblock : ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), a i j * s j =
      ((1 : ℂ) / (M_idx + 1)) *
        ((∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), ‖a i j‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : kf j = M_idx := hkf_eq M_idx j hj
    calc
      a i j * s j = a i j * (((1 : ℂ) / (kf j + 1)) * complexSign (a i j)) := rfl
      _ = ((1 : ℂ) / (kf j + 1)) * (a i j * complexSign (a i j)) := by ring
      _ = ((1 : ℂ) / (M_idx + 1)) * (‖a i j‖ : ℂ) := by rw [hkj, mul_complexSign]
  rw [hdiff_eq, hblock] at hdiff_lt
  have hnorm_block : 1 ≤ ‖((1 : ℂ) / (M_idx + 1)) *
      ((∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), ‖a i j‖ : ℝ) : ℂ)‖ := by
    have hpos : (0 : ℝ) < M_idx + 1 := by positivity
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), ‖a i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
    have h1 : ‖(1 : ℂ) / (M_idx + 1)‖ = 1 / (M_idx + 1 : ℝ) := by
      rw [norm_div, norm_one]
      congr 1
      exact_mod_cast Complex.norm_natCast (M_idx + 1)
    rw [h1, one_div_mul_eq_div, le_div_iff₀ hpos, one_mul]
    exact hN_sum M_idx
  linarith

private lemma exists_uniform_row_l1_bound_of_isRegular {a : ℕ → ℕ → ℂ}
    (h_reg : IsRegularSummabilityMatrix a) :
    ∃ M : ℝ, ∀ i : ℕ, Summable (fun j ↦ ‖a i j‖) ∧ (∑' j, ‖a i j‖) ≤ M := by
  classical
  have h_summable_row : ∀ i : ℕ, Summable (fun j ↦ ‖a i j‖) :=
    summable_norm_row_of_isRegular h_reg
  have : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
  have htop_ne_zero : (⊤ : ENNReal) ≠ 0 := ENNReal.top_ne_zero
  let c0 : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) ⊤) :=
    { carrier := {x | Tendsto (fun j ↦ (x : ℕ → ℂ) j) atTop (𝓝 0)}
      add_mem' := fun {x y} hx hy ↦ by simpa using hx.add hy
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by simpa using hx.const_smul c }
  have hc0_closed : IsClosed (c0 : Set (lp (fun _ : ℕ ↦ ℂ) ⊤)) := by
    rw [← closure_eq_iff_isClosed, Set.eq_of_subset_of_subset (fun y hy ↦ ?_) subset_closure]
    rw [Metric.mem_closure_iff] at hy
    change Tendsto (fun j ↦ (y : ℕ → ℂ) j) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨x, hx_mem, hx_dist⟩ := hy (ε / 2) (half_pos hε)
    change Tendsto (fun j ↦ (x : ℕ → ℂ) j) atTop (𝓝 0) at hx_mem
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_mem (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_zero_right]
    have h1 : ‖(y : ℕ → ℂ) j - (x : ℕ → ℂ) j‖ ≤ ‖y - x‖ :=
      lp.norm_apply_le_norm htop_ne_zero (y - x) j
    have h2 : ‖y - x‖ < ε / 2 := by simpa [dist_eq_norm] using hx_dist
    have h3 : ‖(x : ℕ → ℂ) j‖ < ε / 2 := by simpa [dist_zero_right] using hN j hj
    have h4 : ‖(y : ℕ → ℂ) j‖ ≤ ‖(x : ℕ → ℂ) j‖ + ‖(y : ℕ → ℂ) j - (x : ℕ → ℂ) j‖ :=
      norm_le_insert' (y j) (x j)
    linarith
  have : CompleteSpace c0 := hc0_closed.completeSpace_coe
  have h_summable_apply_norm :
      ∀ (i : ℕ) (x : c0), Summable (fun j ↦ ‖a i j * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j‖) := by
    intro i x
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((h_summable_row i).mul_right ‖x‖)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm htop_ne_zero (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j) (norm_nonneg _)
  have h_summable_apply :
      ∀ (i : ℕ) (x : c0), Summable (fun j ↦ a i j * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j) :=
    fun i x ↦ (h_summable_apply_norm i x).of_norm
  let f : ℕ → c0 →L[ℂ] ℂ := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' j, a i j * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j
        map_add' := fun x y ↦ by
          simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, mul_add]
          exact (h_summable_apply i x).tsum_add (h_summable_apply i y)
        map_smul' := fun c x ↦ by
          simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          have h_eq : (fun j ↦ a i j * (c * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j)) =
              (fun j ↦ c * (a i j * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j)) := by
            ext j; ring
          rw [h_eq, tsum_mul_left] }
      (∑' j, ‖a i j‖)
      (fun x ↦ by
        calc
          ‖∑' j, a i j * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j‖
              ≤ ∑' j, ‖a i j * (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j‖ :=
                norm_tsum_le_tsum_norm (h_summable_apply_norm i x)
          _ ≤ ∑' j, ‖a i j‖ * ‖x‖ := by
                refine (h_summable_apply_norm i x).tsum_le_tsum (fun j ↦ ?_)
                  ((h_summable_row i).mul_right ‖x‖)
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (lp.norm_apply_le_norm htop_ne_zero (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j)
                  (norm_nonneg _)
          _ = (∑' j, ‖a i j‖) * ‖x‖ := tsum_mul_right)
  have h_ptwise : ∀ x : c0, ∃ C : ℝ, ∀ i : ℕ, ‖f i x‖ ≤ C := by
    intro x
    obtain ⟨σ, hσ_sum, hσ_tendsto⟩ := h_reg (fun j ↦ (x : lp (fun _ : ℕ ↦ ℂ) ⊤) j) 0 x.property
    have hfeq : ∀ i : ℕ, f i x = σ i := fun i ↦ (hσ_sum i).tsum_eq
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto σ hσ_tendsto).exists_norm_le
    exact ⟨C, fun i ↦ by simpa [hfeq] using hC (σ i) (Set.mem_range_self i)⟩
  obtain ⟨M, hM⟩ := banach_steinhaus h_ptwise
  refine ⟨M, fun i ↦ ⟨h_summable_row i, ?_⟩⟩
  refine (h_summable_row i).tsum_le_of_sum_range_le fun N ↦ ?_
  let seq : ℕ → ℂ := fun j ↦ if j < N then complexSign (a i j) else 0
  have hseq_norm : ∀ j, ‖seq j‖ ≤ 1 := fun j ↦ by
    by_cases hj : j < N
    · simp only [hj, ↓reduceIte, norm_complexSign_le_one, seq]
    · simp only [hj, ↓reduceIte, norm_zero, zero_le_one, seq]
  have hseq_bdd : Memℓp seq ⊤ := memℓp_infty ⟨1, by rintro _ ⟨j, rfl⟩; exact hseq_norm j⟩
  have hseq_c0 : Tendsto seq atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := N) fun j hj ↦ by
      simp only [Nat.not_lt.mpr hj, ↓reduceIte, seq]
  let x : c0 := ⟨⟨seq, hseq_bdd⟩, hseq_c0⟩
  have hx_norm : ‖x‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hseq_norm
  have hfx : f i x = ((∑ j ∈ Finset.range N, ‖a i j‖ : ℝ) : ℂ) := by
    change (∑' j, a i j * seq j) = ((∑ j ∈ Finset.range N, ‖a i j‖ : ℝ) : ℂ)
    rw [tsum_eq_sum (s := Finset.range N)]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_range.mp hj, ↓reduceIte, mul_complexSign, seq]
    · intro j hj
      simp only [Nat.not_lt.mpr (not_lt.mp (Finset.mem_range.not.mp hj)), ↓reduceIte, mul_zero, seq]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖a i j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle1 : ∑ j ∈ Finset.range N, ‖a i j‖ = ‖f i x‖ := by
    rw [hfx, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
  have hle2 : ‖f i x‖ ≤ ‖f i‖ * ‖x‖ := ContinuousLinearMap.le_opNorm (f i) x
  have hle3 : 0 ≤ ‖f i‖ := norm_nonneg (f i)
  have hle4 : ‖f i‖ ≤ M := hM i
  nlinarith

private lemma isRegularSummabilityMatrix_of_conditions {a : ℕ → ℕ → ℂ}
    (ha_col : ∀ j : ℕ, Tendsto (fun i ↦ a i j) atTop (𝓝 0))
    (ha_row_ex : ∃ M : ℝ, ∀ i : ℕ, Summable (fun j ↦ ‖a i j‖) ∧ (∑' j, ‖a i j‖) ≤ M)
    (ha_sum : Tendsto (fun i ↦ ∑' j, a i j) atTop (𝓝 1)) :
    IsRegularSummabilityMatrix a := by
  obtain ⟨M₀, ha_row⟩ := ha_row_ex
  intro s L hs
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ i : ℕ, (∑' j, ‖a i j‖) ≤ M :=
    fun i ↦ le_trans (ha_row i).2 (le_max_left M₀ 1)
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto s hs).exists_norm_le
  have hs_le : ∀ j : ℕ, ‖s j‖ ≤ B := fun j ↦ hB (s j) (Set.mem_range_self j)
  have h_summable : ∀ i : ℕ, Summable (fun j ↦ a i j * s j) := fun i ↦
    Summable.of_norm_bounded ((ha_row i).1.mul_right B) fun j ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hs_le j) (norm_nonneg _)
  refine ⟨fun i ↦ ∑' j, a i j * s j, fun i ↦ (h_summable i).hasSum, ?_⟩
  let t : ℕ → ℂ := fun j ↦ s j - L
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using hs.sub_const L
  have h_summable_t : ∀ i : ℕ, Summable (fun j ↦ a i j * t j) := fun i ↦
    Summable.of_norm_bounded ((ha_row i).1.mul_right (B + ‖L‖)) fun j ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le (s j) L).trans (by linarith [hs_le j])) (norm_nonneg _)
  have h_summable_L : ∀ i : ℕ, Summable (fun j ↦ a i j * L) := fun i ↦
    Summable.of_norm_bounded ((ha_row i).1.mul_right ‖L‖) fun j ↦ by rw [norm_mul]
  have h_decomp :
      ∀ i : ℕ, (∑' j, a i j * s j) = (∑' j, a i j) * L + ∑' j, a i j * t j := by
    intro i
    have h1 : (fun j ↦ a i j * s j) = (fun j ↦ a i j * L + a i j * t j) := by
      ext j; simp only [t]; ring
    rw [h1, (h_summable_L i).tsum_add (h_summable_t i), tsum_mul_right]
  have h_tendsto_t : Tendsto (fun i ↦ ∑' j, a i j * t j) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / (2 * M)) (by positivity)
    have ht_tail : ∀ j : ℕ, ‖t (j + N)‖ ≤ ε / (2 * M) :=
      fun j ↦ by simpa [dist_zero_right] using (hN (j + N) (Nat.le_add_left N j)).le
    have h_fin_tendsto :
        Tendsto (fun i ↦ ∑ j ∈ Finset.range N, a i j * t j) atTop (𝓝 0) := by
      clear hN ht_tail
      induction N with
      | zero => simp
      | succ k ih =>
        have hterm : Tendsto (fun i ↦ a i k * t k) atTop (𝓝 0) := by
          simpa using (ha_col k).mul_const (t k)
        simpa only [Finset.sum_range_succ, add_zero] using ih.add hterm
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp h_fin_tendsto (ε / 2) (half_pos hε)
    refine ⟨I, fun i hi ↦ ?_⟩
    rw [dist_zero_right, ((h_summable_t i).sum_add_tsum_nat_add N).symm]
    have hfin_lt : ‖∑ j ∈ Finset.range N, a i j * t j‖ < ε / 2 := by
      simpa [dist_zero_right] using hI i hi
    have htail_le : ‖∑' j, a i (j + N) * t (j + N)‖ ≤ ε / 2 := by
      have h_sub_row : Summable (fun j ↦ ‖a i (j + N)‖) :=
        (ha_row i).1.comp_injective (add_left_injective N)
      have h_sub_sum : Summable (fun j ↦ ‖a i (j + N) * t (j + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun j ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ht_tail j) (norm_nonneg _))
          (h_sub_row.mul_right (ε / (2 * M)))
      have hrow_tail : (∑' j, ‖a i (j + N)‖) ≤ M := by
        have hsplit_row := (ha_row i).1.sum_add_tsum_nat_add N
        have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖a i j‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith [hM_bound i]
      calc
        ‖∑' j, a i (j + N) * t (j + N)‖
            ≤ ∑' j, ‖a i (j + N) * t (j + N)‖ := norm_tsum_le_tsum_norm h_sub_sum
        _ ≤ ∑' j, ‖a i (j + N)‖ * (ε / (2 * M)) :=
              h_sub_sum.tsum_le_tsum
                (fun j ↦ by
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ht_tail j) (norm_nonneg _))
                (h_sub_row.mul_right (ε / (2 * M)))
        _ = (∑' j, ‖a i (j + N)‖) * (ε / (2 * M)) := tsum_mul_right
        _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hrow_tail (by positivity)
        _ = ε / 2 := by field_simp
    calc
      ‖(∑ j ∈ Finset.range N, a i j * t j) + ∑' j, a i (j + N) * t (j + N)‖
          ≤ ‖∑ j ∈ Finset.range N, a i j * t j‖ +
            ‖∑' j, a i (j + N) * t (j + N)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have h_main :
      Tendsto (fun i ↦ (∑' j, a i j) * L + ∑' j, a i j * t j) atTop (𝓝 (1 * L + 0)) :=
    (ha_sum.mul_const L).add h_tendsto_t
  rw [funext h_decomp]
  simpa using h_main

/-- **Silverman–Toeplitz theorem.** An infinite complex matrix `a : ℕ → ℕ → ℂ` transforms every
convergent sequence into a sequence converging to the same limit if and only if each column tends
to `0`, the row `ℓ¹`-norms are uniformly bounded, and the row sums tend to `1`. -/
theorem isRegularSummabilityMatrix_iff (a : ℕ → ℕ → ℂ) :
    IsRegularSummabilityMatrix a ↔
      (∀ j : ℕ, Tendsto (fun i ↦ a i j) atTop (𝓝 0)) ∧
      (∃ M : ℝ, ∀ i : ℕ, Summable (fun j ↦ ‖a i j‖) ∧ (∑' j, ‖a i j‖) ≤ M) ∧
      Tendsto (fun i ↦ ∑' j, a i j) atTop (𝓝 1) := by
  constructor
  · intro h_reg
    have h_col : ∀ j : ℕ, Tendsto (fun i ↦ a i j) atTop (𝓝 0) := by
      intro k
      let s : ℕ → ℂ := fun j ↦ if j = k then 1 else 0
      have hs : Tendsto s atTop (𝓝 0) :=
        tendsto_atTop_of_eventually_const (i₀ := k + 1) fun j hj ↦ by
          simp only [Nat.ne_of_gt (Nat.lt_of_succ_le hj), ↓reduceIte, s]
      obtain ⟨σ, hσ_sum, hσ_tendsto⟩ := h_reg s 0 hs
      have hσ_eq : σ = fun i ↦ a i k := by
        ext i
        have h1 : HasSum (fun j ↦ if j = k then a i k else 0) (a i k) := hasSum_ite_eq k (a i k)
        have h2 : (fun j ↦ a i j * s j) = (fun j ↦ if j = k then a i k else 0) := by
          ext j
          by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte, mul_one, s, mul_zero]
        have h3 : HasSum (fun j ↦ a i j * s j) (σ i) := hσ_sum i
        rw [h2] at h3
        exact h3.unique h1
      rwa [hσ_eq] at hσ_tendsto
    have h_sum : Tendsto (fun i ↦ ∑' j, a i j) atTop (𝓝 1) := by
      obtain ⟨σ, hσ_sum, hσ_tendsto⟩ := h_reg (fun _ ↦ 1) 1 tendsto_const_nhds
      have hσ_eq : σ = fun i ↦ ∑' j, a i j := by
        ext i
        simpa using (hσ_sum i).tsum_eq.symm
      rwa [hσ_eq] at hσ_tendsto
    exact ⟨h_col, exists_uniform_row_l1_bound_of_isRegular h_reg, h_sum⟩
  · rintro ⟨ha_col, ha_row, ha_sum⟩
    exact isRegularSummabilityMatrix_of_conditions ha_col ha_row ha_sum

/-- The zero matrix is not a regular summability matrix. -/
theorem not_isRegularSummabilityMatrix_zero :
    ¬ IsRegularSummabilityMatrix (0 : ℕ → ℕ → ℂ) := by
  intro h
  have hsum := ((isRegularSummabilityMatrix_iff _).mp h).2.2
  simp only [Pi.zero_apply, tsum_zero] at hsum
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hsum)

/-! ### Classical summability matrices: Cesàro and Abel means -/

/-- The Cesàro arithmetic-mean summability matrix `a_{i,j} = 1 / (i + 1)` for `j ≤ i` and `0`
otherwise. -/
noncomputable def cesaroMatrix (i j : ℕ) : ℂ :=
  if j ≤ i then (1 : ℂ) / (i + 1) else 0

/-- Definitional unfolding of `cesaroMatrix`. -/
theorem cesaroMatrix_def (i j : ℕ) :
    cesaroMatrix i j = if j ≤ i then (1 : ℂ) / (i + 1) else 0 := by rfl

/-- Evaluation of `cesaroMatrix` on or below the diagonal. -/
@[simp, grind =]
theorem cesaroMatrix_of_le {i j : ℕ} (h : j ≤ i) :
    cesaroMatrix i j = (1 : ℂ) / (i + 1) := by
  simp [cesaroMatrix, h]

/-- Evaluation of `cesaroMatrix` strictly above the diagonal. -/
@[simp, grind =]
theorem cesaroMatrix_of_gt {i j : ℕ} (h : i < j) :
    cesaroMatrix i j = 0 := by
  simp [cesaroMatrix, Nat.not_le.mpr h]

/-- The Cesàro matrix is a regular summability matrix. -/
theorem isRegularSummabilityMatrix_cesaroMatrix :
    IsRegularSummabilityMatrix cesaroMatrix := by
  rw [isRegularSummabilityMatrix_iff]
  refine ⟨?_, ⟨1, ?_⟩, ?_⟩
  · intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max j N, fun i hi ↦ ?_⟩
    rw [dist_zero_right, cesaroMatrix_of_le (le_trans (le_max_left j N) hi)]
    have hnorm : ‖(1 : ℂ) / (i + 1)‖ = 1 / (i + 1 : ℝ) := by
      rw [norm_div, norm_one]
      congr 1
      exact_mod_cast Complex.norm_natCast (i + 1)
    rw [hnorm, div_lt_iff₀ (by positivity : (0 : ℝ) < i + 1)]
    have hN_lt : 1 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN
      linarith
    have hi_ge : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right j N) hi)
    nlinarith
  · intro i
    have hfin : ∀ j ∉ Finset.range (i + 1), ‖cesaroMatrix i j‖ = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
      rw [cesaroMatrix_of_gt hj, norm_zero]
    refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
    rw [tsum_eq_sum hfin]
    have hterm : ∑ j ∈ Finset.range (i + 1), ‖cesaroMatrix i j‖ = 1 := by
      have hcongr : ∑ j ∈ Finset.range (i + 1), ‖cesaroMatrix i j‖ =
          ∑ _j ∈ Finset.range (i + 1), (1 / (i + 1 : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [cesaroMatrix_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), norm_div, norm_one]
        congr 1
        exact_mod_cast Complex.norm_natCast (i + 1)
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hterm]
  · have hrow : ∀ i : ℕ, ∑' j, cesaroMatrix i j = 1 := by
      intro i
      have hfin : ∀ j ∉ Finset.range (i + 1), cesaroMatrix i j = 0 := by
        intro j hj
        rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
        exact cesaroMatrix_of_gt hj
      rw [tsum_eq_sum hfin]
      have hcongr : ∑ j ∈ Finset.range (i + 1), cesaroMatrix i j =
          ∑ _j ∈ Finset.range (i + 1), ((1 : ℂ) / (i + 1)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact cesaroMatrix_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hne : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      push_cast
      field_simp
    simp only [hrow]
    exact tendsto_const_nhds

/-- The Cesàro matrix strictly extends ordinary convergence: it transforms an unbounded complex
sequence into a convergent sequence (converging to `0`). -/
theorem exists_unbounded_cesaroMatrix_summable :
    ∃ (s σ : ℕ → ℂ) (L : ℂ),
      ¬ Bornology.IsBounded (Set.range s) ∧
      (∀ i : ℕ, HasSum (fun j ↦ cesaroMatrix i j * s j) (σ i)) ∧
      Tendsto σ atTop (𝓝 L) := by
  let S_real : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Real.sqrt k
  let S : ℕ → ℂ := fun k ↦ (S_real k : ℂ)
  let s : ℕ → ℂ := fun j ↦ match j with | 0 => 0 | k + 1 => S (k + 1) - S k
  let σ : ℕ → ℂ := fun i ↦ ((1 : ℂ) / (i + 1)) * S i
  refine ⟨s, σ, 0, ?_, ?_, ?_⟩
  · intro h_bdd
    obtain ⟨R, hR⟩ := h_bdd.exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt ((max R 0) ^ 2)
    have hnorm : Real.sqrt (k + 1) ≤ ‖s (k + 1)‖ := by
      have h1 : s (k + 1) =
          (((-1 : ℝ) ^ (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
          pow_succ, mul_neg, mul_one, Nat.cast_add, Nat.cast_one, neg_mul, Complex.ofReal_add, s,
          S, S_real]
        ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity)]
      linarith [Real.sqrt_nonneg k]
    have hle : ‖s (k + 1)‖ ≤ R := hR (s (k + 1)) (Set.mem_range_self (k + 1))
    have hlt : max R 0 < Real.sqrt (k + 1) := by
      rw [← Real.sqrt_sq (le_max_right R 0)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_trans hk (by exact_mod_cast Nat.lt_succ_self k))
    linarith [le_max_left R 0]
  · intro i
    have h_tel : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), s j = S n := by
      intro n
      induction n with
      | zero =>
        simp only [zero_add, Finset.range_one, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_add, Nat.cast_one,
          Finset.sum_singleton, pow_zero, CharP.cast_eq_zero, Real.sqrt_zero,
          Complex.ofReal_zero, mul_zero, s, S, S_real]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [add_sub_cancel, s]
    have h_eq : ∑ j ∈ Finset.range (i + 1), cesaroMatrix i j * s j = σ i := by
      calc
        ∑ j ∈ Finset.range (i + 1), cesaroMatrix i j * s j
            = ∑ j ∈ Finset.range (i + 1), ((1 : ℂ) / (i + 1)) * s j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [cesaroMatrix_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        _ = ((1 : ℂ) / (i + 1)) * ∑ j ∈ Finset.range (i + 1), s j := (Finset.mul_sum _ _ _).symm
        _ = σ i := by rw [h_tel i]
    rw [← h_eq]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
    rw [cesaroMatrix_of_gt hj, zero_mul]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨I, hI⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨I, fun i hi ↦ ?_⟩
    rw [dist_zero_right]
    have hnorm : ‖σ i‖ = Real.sqrt i / (i + 1 : ℝ) := by
      have h1 : ‖(1 : ℂ) / (i + 1)‖ = 1 / (i + 1 : ℝ) := by
        rw [norm_div, norm_one]
        congr 1
        exact_mod_cast Complex.norm_natCast (i + 1)
      have h2 : ‖S i‖ = Real.sqrt i := by
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
          Complex.norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg i), one_mul, S, S_real]
      rw [show σ i = ((1 : ℂ) / (i + 1)) * S i from rfl, norm_mul, h1, h2, one_div_mul_eq_div]
    rw [hnorm]
    have hpos : (0 : ℝ) < i + 1 := by positivity
    have hnonneg : 0 ≤ Real.sqrt i / (i + 1 : ℝ) := by positivity
    have hsq : (Real.sqrt i / (i + 1 : ℝ)) ^ 2 ≤ 1 / (i + 1 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg i)]
      have h1 : (i : ℝ) ≤ i + 1 := by linarith
      calc
        (i : ℝ) / (i + 1 : ℝ) ^ 2 ≤ (i + 1 : ℝ) / (i + 1 : ℝ) ^ 2 := by gcongr
        _ = 1 / (i + 1 : ℝ) := by field_simp
    have hlt : 1 / (i + 1 : ℝ) < ε ^ 2 := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hε2] at hI
      have hi_cast : (I : ℝ) < i + 1 := by exact_mod_cast Nat.lt_succ_of_le hi
      nlinarith
    nlinarith [lt_of_le_of_lt hsq hlt]

/-- The Abel radial-limit summability matrix associated to a sequence of radii `r : ℕ → ℝ`,
given by `a_{i,j} = (1 - r_i) r_i ^ j`. -/
def abelMatrix (r : ℕ → ℝ) (i j : ℕ) : ℂ :=
  ((1 - r i : ℝ) : ℂ) * (r i : ℂ) ^ j

/-- Definitional unfolding of `abelMatrix`. -/
theorem abelMatrix_def (r : ℕ → ℝ) (i j : ℕ) :
    abelMatrix r i j = ((1 - r i : ℝ) : ℂ) * (r i : ℂ) ^ j := by rfl

/-- Zero-column evaluation of `abelMatrix`. -/
@[simp, grind =]
theorem abelMatrix_zero_col (r : ℕ → ℝ) (i : ℕ) :
    abelMatrix r i 0 = ((1 - r i : ℝ) : ℂ) := by
  simp [abelMatrix_def]

/-- For any sequence `r : ℕ → ℝ` in `[0, 1)` tending to `1`, the Abel matrix `abelMatrix r` is a
regular summability matrix. -/
theorem isRegularSummabilityMatrix_abelMatrix {r : ℕ → ℝ}
    (hr : ∀ i : ℕ, 0 ≤ r i ∧ r i < 1) (hr_tendsto : Tendsto r atTop (𝓝 1)) :
    IsRegularSummabilityMatrix (abelMatrix r) := by
  rw [isRegularSummabilityMatrix_iff]
  refine ⟨?_, ⟨1, ?_⟩, ?_⟩
  · intro j
    have h1 : Tendsto (fun i ↦ ((1 - r i : ℝ) : ℂ)) atTop (𝓝 ((1 - 1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hr_tendsto)
    have h2 : Tendsto (fun i ↦ (r i : ℂ) ^ j) atTop (𝓝 ((1 : ℂ) ^ j)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hr_tendsto).pow j
    simpa [abelMatrix] using h1.mul h2
  · intro i
    have hnorm : ∀ j : ℕ, ‖abelMatrix r i j‖ = (1 - r i) * (r i) ^ j := fun j ↦ by
      rw [abelMatrix_def, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(hr i).2]),
        Real.norm_of_nonneg (hr i).1]
    have hgeom : HasSum (fun j : ℕ ↦ (1 - r i) * (r i) ^ j) ((1 - r i) * (1 - r i)⁻¹) :=
      (hasSum_geometric_of_lt_one (hr i).1 (hr i).2).mul_left (1 - r i)
    have hsum1 : HasSum (fun j : ℕ ↦ ‖abelMatrix r i j‖) 1 := by
      have hne : 1 - r i ≠ 0 := by linarith [(hr i).2]
      simpa only [hnorm, mul_inv_cancel₀ hne] using hgeom
    exact ⟨hsum1.summable, hsum1.tsum_eq.le⟩
  · have hrow : ∀ i : ℕ, ∑' j, abelMatrix r i j = 1 := by
      intro i
      have hr_norm : ‖(r i : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hr i).1]
        exact (hr i).2
      have hgeom := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left ((1 - r i : ℝ) : ℂ)
      have hne : (1 - (r i : ℂ)) ≠ 0 := by
        have : (1 - r i : ℝ) ≠ 0 := by linarith [(hr i).2]
        exact_mod_cast this
      have hval : ((1 - r i : ℝ) : ℂ) * (1 - (r i : ℂ))⁻¹ = 1 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, mul_inv_cancel₀ hne]
      simpa only [abelMatrix, hval] using hgeom.tsum_eq
    simp only [hrow]
    exact tendsto_const_nhds

/-- For any sequence `r : ℕ → ℝ` in `[0, 1)` tending to `1`, the Abel matrix `abelMatrix r`
transforms the unbounded alternating sequence `s_j = (-1)^j (j + 1)` into a sequence converging
to `0`. -/
theorem exists_unbounded_abelMatrix_summable {r : ℕ → ℝ}
    (hr_bounds : ∀ i : ℕ, 0 ≤ r i ∧ r i < 1) (hr_tendsto : Tendsto r atTop (𝓝 1)) :
    ∃ (s σ : ℕ → ℂ) (L : ℂ),
      ¬ Bornology.IsBounded (Set.range s) ∧
      (∀ i : ℕ, HasSum (fun j ↦ abelMatrix r i j * s j) (σ i)) ∧
      Tendsto σ atTop (𝓝 L) := by
  let s : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j * (j + 1 : ℂ)
  let σ : ℕ → ℂ := fun i ↦ ((1 - r i : ℝ) : ℂ) * ((1 + (r i : ℂ)) ^ 2)⁻¹
  refine ⟨s, σ, 0, ?_, ?_, ?_⟩
  · intro h_bdd
    obtain ⟨R, hR⟩ := h_bdd.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt R
    have hle : ‖s j‖ ≤ R := hR (s j) (Set.mem_range_self j)
    have hnorm : ‖s j‖ = (j + 1 : ℝ) := by
      have h1 : s j = (((-1 : ℝ) ^ j * (j + 1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity)]
    linarith
  · intro i
    let x : ℂ := -(r i : ℂ)
    have hx_norm : ‖x‖ < 1 := by
      simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr_bounds i).1,
        (hr_bounds i).2, x]
    have h1x_ne : (1 - x) ^ 2 ≠ 0 := by
      have hpos : 0 < 1 + r i := by linarith [(hr_bounds i).1]
      have hne : (1 + (r i : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      simpa [x, sub_neg_eq_add] using pow_ne_zero 2 hne
    have h_summable : Summable (fun j : ℕ ↦ (j + 1 : ℂ) * x ^ j) := by
      have h1 : Summable (fun j : ℕ ↦ (j : ℂ) ^ 1 * x ^ j) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 hx_norm
      have h2 : Summable (fun j : ℕ ↦ x ^ j) := summable_geometric_of_norm_lt_one hx_norm
      simpa [add_mul] using h1.add h2
    have h_id : ∀ n : ℕ, (1 - x) ^ 2 * (∑ j ∈ Finset.range n, (j + 1 : ℂ) * x ^ j) =
        1 - (n + 1 : ℂ) * x ^ n + (n : ℂ) * x ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, CharP.cast_eq_zero, zero_add,
          pow_zero, mul_one, sub_self, pow_one, zero_mul, add_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    have h_tendsto_prod :
        Tendsto (fun n : ℕ ↦ (1 - x) ^ 2 * (∑ j ∈ Finset.range n, (j + 1 : ℂ) * x ^ j))
          atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℂ) * x ^ n) atTop (𝓝 0) :=
        h_summable.tendsto_atTop_zero
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℂ) * x ^ n) * x) atTop (𝓝 (0 * x)) := by
        have hs1 : Summable (fun j : ℕ ↦ (j : ℂ) ^ 1 * x ^ j) :=
          summable_pow_mul_geometric_of_norm_lt_one 1 hx_norm
        have ht1 : Tendsto (fun n : ℕ ↦ (n : ℂ) * x ^ n) atTop (𝓝 0) := by
          simpa using hs1.tendsto_atTop_zero
        exact ht1.mul_const x
      have h2 : Tendsto (fun n : ℕ ↦ 1 - (n + 1 : ℂ) * x ^ n + (n : ℂ) * x ^ (n + 1))
          atTop (𝓝 (1 - 0 + 0 * x)) := by
        refine (tendsto_const_nhds.sub h0).add ?_
        simpa [pow_succ, mul_assoc] using h1
      simpa [h_id] using h2
    have h_tendsto_sum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (j + 1 : ℂ) * x ^ j)
        atTop (𝓝 (((1 - x) ^ 2)⁻¹)) := by
      have hm := h_tendsto_prod.const_mul (((1 - x) ^ 2)⁻¹)
      simpa [inv_mul_cancel_left₀ h1x_ne] using hm
    have h_hasSum_core : HasSum (fun j : ℕ ↦ (j + 1 : ℂ) * x ^ j) (((1 - x) ^ 2)⁻¹) := by
      have h_tsum := h_summable.hasSum
      have h_eq := tendsto_nhds_unique h_tsum.tendsto_sum_nat h_tendsto_sum
      rwa [h_eq] at h_tsum
    have h_term_eq : (fun j : ℕ ↦ abelMatrix r i j * s j) =
        (fun j : ℕ ↦ ((1 - r i : ℝ) : ℂ) * ((j + 1 : ℂ) * x ^ j)) := by
      ext j
      simp only [abelMatrix_def, Complex.ofReal_sub, Complex.ofReal_one, s, x]
      ring
    rw [h_term_eq]
    simpa [σ, x, sub_neg_eq_add] using h_hasSum_core.mul_left ((1 - r i : ℝ) : ℂ)
  · have h1 : Tendsto (fun i ↦ ((1 - r i : ℝ) : ℂ)) atTop (𝓝 ((1 - 1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hr_tendsto)
    have h2 :
        Tendsto (fun i ↦ ((1 + (r i : ℂ)) ^ 2)⁻¹) atTop (𝓝 (((1 + (1 : ℂ)) ^ 2)⁻¹)) := by
      have hne : (1 + (1 : ℂ)) ^ 2 ≠ 0 := by norm_num
      exact ((tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto _).comp hr_tendsto)).pow 2).inv₀ hne
    simpa [σ] using h1.mul h2

end PaperLib.Summability

end
